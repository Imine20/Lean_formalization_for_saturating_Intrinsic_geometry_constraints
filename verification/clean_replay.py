#!/usr/bin/env python3
"""Freeze, rebuild and replay all project modules in explicit phases.
Prepare the pinned Lake dependencies first. Runtime discovery uses Lake; the
compile and replay phases invoke Lean directly with isolated search paths.
Python-only plan/self-test never invoke Lean. Receipts record observations;
formal checking and manuscript semantic fidelity remain separate questions.
"""
import argparse
import concurrent.futures
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

TOOLS = Path(__file__).resolve().parent
REPO = TOOLS.parent
RUNTIME = None  # Selected and checked by main(), never guessed from a user path.
LEAN_VERSION = '4.35.0'
LEAN_COMMIT = 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
ROOTS = {'main': REPO / 'src', 'capacity': REPO / 'capacity-no-gate/src'}
NOTATION_INFRASTRUCTURE = ['QuantumInformation.Pauli.Qubit.Notation', 'QuantumInformation.States.KetNotation']
PINS = {
 'plausible': 'dfa4f38190d07c37e315953e08b90fe2d95b3c24',
 'LeanSearchClient': 'd6b4c7be5be75ec4917c873ac50c756dc1436372',
 'importGraph': 'a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93',
 'proofwidgets': 'df72b022e558978a1c50264cfc4d7fec86fa8e04',
 'aesop': '4a174c490d8707121c4a9290800489f105d85e07',
 'Qq': 'dce0ad79c486cb1fb504af04f953c3466b0c6db8',
 'batteries': '66e469188fe07963e5cf666c7d4433f45b8131c5',
 'Cli': 'c24fe6078c630e89b489bffe59b3e20ac30d12c8',
 'mathlib': '56a005855ea17e0b0958f73ec801ae140b0a1679',
}
MODULE = r'[A-Za-z_][A-Za-z_0-9\']*(?:\.[A-Za-z_][A-Za-z_0-9\']*)*'


def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for data in iter(lambda: f.read(1024 * 1024), b''):
            h.update(data)
    return h.hexdigest()


def emit(path, value, exclusive=False):
    path = confined(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('x' if exclusive else 'w', encoding='utf-8') as f:
        json.dump(value, f, indent=2, ensure_ascii=False)
        f.write('\n')


def confined(path):
    path = Path(path).resolve()
    if not path.is_relative_to(TOOLS):
        raise ValueError(f'Output must be inside {TOOLS}: {path}')
    return path


def skip(text, i):
    # Only header lexing: nested comments are discarded, never source rewriting.
    while i < len(text):
        if text[i].isspace():
            i += 1
        elif text.startswith('--', i):
            j = text.find('\n', i)
            i = len(text) if j < 0 else j + 1
        elif text.startswith('/-', i):
            level = 1
            i += 2
            while level and i < len(text):
                if text.startswith('/-', i):
                    level += 1
                    i += 2
                elif text.startswith('-/', i):
                    level -= 1
                    i += 2
                else:
                    i += 1
            if level:
                raise ValueError('Unclosed header comment')
        else:
            break
    return i


def word(text, i):
    i = skip(text, i)
    m = re.match(MODULE, text[i:])
    return (m.group(), i + m.end()) if m else ('', i)


def imports(text):
    # Deliberately handles current conventional module identifiers only;
    # exotic quoted headers fail closed instead of being guessed.
    i = 1 if text.startswith('\ufeff') else 0
    tok, j = word(text, i)
    module_mode = tok == 'module'
    if module_mode:
        i = j
    tok, j = word(text, i)
    prelude = tok == 'prelude'
    if prelude:
        i = j
    result = [] if prelude else ['Init']
    while True:
        tok, j = word(text, i)
        public = tok == 'public'
        if public:
            tok, j = word(text, j)
        meta = tok == 'meta'
        if meta:
            tok, j = word(text, j)
        if tok != 'import':
            break
        if (public or meta) and not module_mode:
            raise ValueError('Header modifiers without module')
        tok, j = word(text, j)
        if tok == 'all':
            if not module_mode:
                raise ValueError('import all without module')
            tok, j = word(text, j)
        if not re.fullmatch(MODULE, tok):
            raise ValueError('Unsupported/empty module name in import header')
        result.append(tok)
        i = j
    return list(dict.fromkeys(result))


def topo(rows):
    deps = {m: set(r['imports']) & rows.keys() for m, r in rows.items()}
    reverse = {m: [] for m in rows}
    for m, ds in deps.items():
        for d in ds:
            reverse[d].append(m)
    ready = [m for m, ds in deps.items() if not ds]
    heapq.heapify(ready)
    order = []
    while ready:
        m = heapq.heappop(ready)
        order.append(m)
        for other in reverse[m]:
            deps[other].remove(m)
            if not deps[other]:
                heapq.heappush(ready, other)
    if len(order) != len(rows):
        raise ValueError('Project import cycle: ' + repr([m for m in rows if deps[m]][:20]))
    return order


def source_plan():
    rows = {}
    for group, root in ROOTS.items():
        if not root.is_dir():
            raise ValueError(f'Missing required source root: {root}')
        for path in sorted(root.rglob('*.lean')):
            if path.is_symlink():
                raise ValueError(f'Source symlink unsupported: {path}')
            rel = path.relative_to(root)
            name = '.'.join(rel.with_suffix('').parts)
            if not re.fullmatch(MODULE, name) or name in rows:
                raise ValueError(f'Invalid or duplicate project module: {name}')
            text = path.read_bytes().decode('utf-8', errors='strict')
            rows[name] = {'path': str(path), 'group': group, 'relative_path': str(rel),
                          'sha256': sha(path), 'imports': imports(text)}
    if not rows:
        raise ValueError('Empty source inventory')
    return {'schema': 'clean-replay-source-plan-v1', 'modules': rows,
            'topological_order': topo(rows), 'counts': {g: sum(r['group'] == g for r in rows.values()) for g in ROOTS},
            'scope': 'every .lean file under both source roots, including zero-declaration and vendor modules',
            'notation_infrastructure_modules': NOTATION_INFRASTRUCTURE,
            'build_executed': False, 'replay_executed': False}


def select_runtime(explicit):
    if explicit:
        runtime = Path(explicit).expanduser().resolve()
    else:
        lake = shutil.which('lake')
        if lake is None:
            raise ValueError('Lake is not on PATH. Install elan or pass --runtime PATH before the action.')
        prefix = subprocess.check_output(
            [lake, 'env', 'lean', '--print-prefix'], cwd=REPO, text=True).strip()
        runtime = Path(prefix).resolve()
    lean = runtime / 'bin/lean'
    if not lean.is_file():
        raise ValueError(f'Missing Lean executable: {lean}')
    version = subprocess.check_output([str(lean), '--short-version'], text=True).strip()
    commit = subprocess.check_output([str(lean), '--githash'], text=True).strip()
    if version != LEAN_VERSION or commit != LEAN_COMMIT:
        raise ValueError(f'Required Lean {LEAN_VERSION} ({LEAN_COMMIT}); found {version} ({commit})')
    return runtime


def external_paths():
    lock = REPO / 'lake-manifest.json'
    declared = {p['name']: p['rev'] for p in json.loads(lock.read_text())['packages']}
    if declared != PINS:
        raise ValueError('External dependency lock revisions differ from expected pins')
    paths = []
    for name, rev in PINS.items():
        package = REPO / '.lake/packages' / name
        head = subprocess.check_output(['git', '-C', str(package), 'rev-parse', 'HEAD'], text=True).strip()
        if head != rev:
            raise ValueError(f'External package HEAD mismatch: {name}: {head}')
        lib = package / '.lake/build/lib/lean'
        if lib.is_dir():
            paths.append(lib.resolve())
        elif name != 'Cli':
            raise ValueError(f'Missing external artifact root: {lib}')
    return paths


def pin_files(paths):
    records = {}
    for root in paths:
        candidates = sorted(root.rglob('*')) if root.is_dir() else [root]
        for path in candidates:
            if path.is_file():
                records[str(path)] = {'sha256': sha(path), 'bytes': path.stat().st_size,
                                      'realpath': str(path.resolve())}
    return records


def tool_files():
    return [Path(__file__), TOOLS/'helper-provenance.json'] + sorted((TOOLS/'lean').glob('*.lean'))


def freeze(target):
    target = confined(target)
    if target.exists():
        raise ValueError('Freeze manifest already exists; choose a new file')
    plan = source_plan()
    libs = external_paths()
    for name in plan['modules']:
        rel = Path(*name.split('.')).with_suffix('.olean')
        for lib in libs + [RUNTIME/'lib/lean']:
            if (lib/rel).exists():
                raise ValueError(f'Project module shadowed by external artifact: {name}: {lib}')
    external = {d for row in plan['modules'].values() for d in row['imports']} - plan['modules'].keys()
    for name in sorted(external):
        rel = Path(*name.split('.')).with_suffix('.olean')
        if not any((lib/rel).is_file() for lib in libs + [RUNTIME/'lib/lean']):
            raise ValueError(f'Missing direct external import artifact: {name}')
    binaries = [RUNTIME/'bin/lean']
    # Pin every external artifact byte, not only package Git revisions.
    artifact_roots = libs + [RUNTIME/'lib', *binaries, REPO/'lake-manifest.json']
    pinned = pin_files(artifact_roots)
    plan.update({'external_roots': [str(p) for p in libs], 'runtime': str(RUNTIME),
                 'package_revisions': PINS, 'artifact_pins': pinned,
                 'artifact_roots': [str(p) for p in artifact_roots],
                 'tool_pins': pin_files(tool_files()), 'created_unix': time.time(),
                 'independent_kernel_implementation': False,
                 'kernel': 'official Lean kernel, initially empty environment, trust level zero',
                 'lean_version': LEAN_VERSION, 'lean_commit': LEAN_COMMIT,
                 'configuration_pins': pin_files([REPO/'lean-toolchain', REPO/'lakefile.lean'])})
    emit(target, plan, exclusive=True)
    print(json.dumps({'manifest': str(target), 'modules': len(plan['modules']), 'artifact_files_pinned': len(pinned)}))


def verify_pins(records):
    for text, record in records.items():
        path = Path(text)
        if not path.is_file() or str(path.resolve()) != record['realpath'] or path.stat().st_size != record['bytes'] or sha(path) != record['sha256']:
            raise ValueError(f'Pinned input changed: {path}')


def verify_manifest(path):
    frozen = json.loads(Path(path).read_text(encoding='utf-8'))
    if str(RUNTIME) != frozen['runtime']:
        raise ValueError('Runtime path changed; create a new freeze and clean run')
    verify_pins(frozen['configuration_pins'])
    current = source_plan()
    if current['modules'] != frozen['modules'] or current['topological_order'] != frozen['topological_order'] or current['notation_infrastructure_modules'] != frozen['notation_infrastructure_modules']:
        raise ValueError('Current source inventory/hash/imports differ from freeze; no build or replay started')
    if [str(p) for p in external_paths()] != frozen['external_roots']:
        raise ValueError('External search roots changed')
    verify_pins(frozen['tool_pins'])
    actual_paths = set()
    for text in frozen['artifact_roots']:
        root = Path(text)
        candidates = root.rglob('*') if root.is_dir() else [root]
        actual_paths.update(str(p) for p in candidates if p.is_file())
    if actual_paths != set(frozen['artifact_pins']):
        raise ValueError('External artifact inventory changed, including newly added files')
    verify_pins(frozen['artifact_pins'])
    return frozen


def clean_env(run, frozen, audit=False):
    env = os.environ.copy()
    for key in list(env):
        if key.startswith(('LEAN', 'LAKE', 'ELAN', 'DYLD_')):
            env.pop(key)
    libs = ([run/'audit-lib'] if audit else []) + [run/'project-lib']
    libs += [Path(p) for p in frozen['external_roots']]
    env['LEAN_PATH'] = os.pathsep.join(map(str, libs))
    env['LEAN_SYSROOT'] = str(RUNTIME)
    env['PATH'] = str(RUNTIME/'bin') + ':/usr/bin:/bin:/usr/sbin:/sbin'
    env['TMPDIR'] = str(run/'tmp')
    env['XDG_CACHE_HOME'] = str(run/'cache')
    env['OMP_NUM_THREADS'] = '1'
    env['OPENBLAS_NUM_THREADS'] = '1'
    for p in [run/'tmp', run/'cache']:
        p.mkdir(exist_ok=True)
    return env


def command(run, label, argv, env):
    logfile = run/'logs'/f'{label}.log'
    logfile.parent.mkdir(parents=True, exist_ok=True)
    started = time.time()
    with logfile.open('wb') as f:
        proc = subprocess.run(argv, cwd=run, env=env, stdout=f, stderr=subprocess.STDOUT)
    receipt = {'argv': argv, 'cwd': str(run), 'lean_path': env['LEAN_PATH'], 'returncode': proc.returncode,
               'started_unix': started, 'elapsed_seconds': time.time()-started,
               'log': str(logfile), 'log_sha256': sha(logfile)}
    emit(run/'commands'/f'{label}.json', receipt)
    if proc.returncode:
        raise RuntimeError(f'Command failed ({proc.returncode}): {label}; see {logfile}')
    return receipt


def build(manifest, run, workers, memory):
    if workers < 1 or workers > 18 or workers * memory > 15000:
        raise ValueError('Resource budget: 1..18 workers, aggregate Lean memory <=15000 MiB')
    run = confined(run)
    if run.exists():
        raise ValueError('Clean build requires a nonexistent output directory')
    frozen = verify_manifest(manifest)
    run.mkdir()
    emit(run/'frozen-inputs.json', frozen, exclusive=True)
    (run/'project-lib').mkdir()
    env = clean_env(run, frozen)
    emit(run/'scope.json', {'topological_order': frozen['topological_order'], 'notation_infrastructure_modules': frozen['notation_infrastructure_modules']}, exclusive=True)
    copied = {}
    for m, row in frozen['modules'].items():
        path = run/'sources'/row['group']/row['relative_path']
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(row['path'], path)
        if sha(path) != row['sha256']:
            raise ValueError('Source changed during snapshot copy: '+m)
        copied[m] = path
    done, remaining, futures = set(), set(copied), {}
    def compile_one(m):
        out = run/'project-lib'/Path(*m.split('.')).with_suffix('.olean')
        out.parent.mkdir(parents=True, exist_ok=True)
        row = frozen['modules'][m]
        return command(run, 'compile-'+m, [str(RUNTIME/'bin/lean'), '--trust=0', '-j1', '-M'+str(memory),
            '-DmaxHeartbeats=4000000', '--root='+str(run/'sources'/row['group']), '-o', str(out), str(copied[m])], env)
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
            while remaining or futures:
                ready = sorted(m for m in remaining if set(frozen['modules'][m]['imports']) & set(copied) <= done)
                for m in ready[:workers-len(futures)]:
                    remaining.remove(m)
                    futures[pool.submit(compile_one,m)] = m
                if not futures:
                    raise RuntimeError('No schedulable modules')
                completed, _ = concurrent.futures.wait(futures, return_when=concurrent.futures.FIRST_COMPLETED)
                for future in completed:
                    m = futures.pop(future)
                    future.result()
                    done.add(m)
                    print(f'COMPILED {len(done)}/{len(copied)} {m}', flush=True)
        verify_manifest(manifest)
        objects = pin_files([run/'project-lib'])
        if sum(p.endswith('.olean') for p in objects) != len(copied):
            raise ValueError('Fresh output ordinary .olean count differs from full source module count')
        emit(run/'build-result.json', {'status': 'all_source_compiler_commands_returned_zero',
             'module_count': len(done), 'source_manifest_sha256': sha(manifest), 'objects': objects,
             'replay_executed': False, 'semantic_review_executed': False})
    except BaseException as e:
        emit(run/'build-error.json', {'status': 'failed_or_interrupted', 'message': str(e), 'completed_modules': sorted(done)})
        raise


def audit(run, phase, memory):
    run = confined(run)
    if phase not in ('inspect', 'kernel'):
        raise ValueError('Unsupported audit phase')
    frozen = verify_manifest(run/'frozen-inputs.json')
    built = json.loads((run/'build-result.json').read_text())
    if json.loads((run/'scope.json').read_text()) != {'topological_order': frozen['topological_order'], 'notation_infrastructure_modules': frozen['notation_infrastructure_modules']}:
        raise ValueError('Dynamic audit scope changed after the clean source build')
    if set(str(p) for p in (run/'project-lib').rglob('*') if p.is_file()) != set(built['objects']):
        raise ValueError('Project output artifact inventory changed')
    verify_pins(built['objects'])
    result = run/(phase+'-result.json')
    if result.exists() or (run/'commands'/('audit-'+phase+'.json')).exists():
        raise ValueError('Audit phase already attempted; retain evidence and use a new clean run')
    tool_pins_file = run/'audit-tool-artifacts.json'
    audit_lib = run/'audit-lib'
    if tool_pins_file.exists():
        pins = json.loads(tool_pins_file.read_text())
        if set(str(p) for p in audit_lib.rglob('*') if p.is_file()) != set(pins):
            raise ValueError('Audit helper output inventory changed')
        verify_pins(pins)
    elif audit_lib.exists() and any(audit_lib.iterdir()):
        raise ValueError('Unqualified partial audit helper output; use a new clean run')
    audit_lib.mkdir(exist_ok=True)
    env = clean_env(run, frozen, audit=True)
    helpers = ['RawOLeanReconciliation', 'RawOLeanClosure', 'ReplayControlsAndAxioms753', 'ReplayAxiomsGraph']
    for helper in helpers:
        out = run/'audit-lib'/(helper+'.olean')
        if not out.exists():
            command(run, 'audit-tool-'+helper, [str(RUNTIME/'bin/lean'), '--trust=0', '-j1', '-M'+str(memory),
                '--root='+str(TOOLS/'lean'), '-o', str(out), str(TOOLS/'lean'/(helper+'.lean'))], env)
    if not tool_pins_file.exists():
        emit(tool_pins_file, pin_files([audit_lib]), exclusive=True)
    command(run, 'audit-'+phase, [str(RUNTIME/'bin/lean'), '--trust=0', '-j1', '-M'+str(memory),
            '-DmaxHeartbeats=0', '-DmaxRecDepth=100000', '--run', str(TOOLS/'lean/DynamicRawReplay.lean'),
            phase, str(run/'scope.json'), str(run/'project-lib'), str(result)], env)
    verify_manifest(run/'frozen-inputs.json')
    verify_pins(built['objects'])
    verify_pins(json.loads(tool_pins_file.read_text()))
    emit(run/(phase+'-integrity.json'), {'status': 'post_execution_input_hashes_unchanged',
          'result_sha256': sha(result), 'result': str(result),
          'not_a_semantic_acceptance': True, 'separately_implemented_kernel': False})


def self_test():
    assert imports('/- nested /- x -/ -/\nimport A\n-- hi\nimport B.C\ntheorem t : True := by trivial') == ['Init','A','B.C']
    assert imports('module\nprelude\npublic import A\nmeta import B\nimport all C\nnamespace X') == ['A','B','C']
    assert topo({'A': {'imports':['B']}, 'B': {'imports':['Init']}}) == ['B','A']
    try:
        topo({'A': {'imports':['B']}, 'B': {'imports':['A']}})
        raise AssertionError('Cycle was not rejected')
    except ValueError:
        pass
    print('Python header/topology self-tests completed; no Lean command executed')


def main():
    global RUNTIME
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--runtime', metavar='PREFIX', help='Lean installation prefix (default: lake env lean --print-prefix)')
    sub = ap.add_subparsers(dest='action', required=True)
    sub.add_parser('plan')
    sub.add_parser('self-test')
    f = sub.add_parser('freeze'); f.add_argument('manifest')
    b = sub.add_parser('build'); b.add_argument('manifest'); b.add_argument('run_directory')
    b.add_argument('--execute', action='store_true', required=True)
    b.add_argument('--workers', type=int, default=2); b.add_argument('--memory-mib', type=int, default=6000)
    a = sub.add_parser('audit'); a.add_argument('run_directory'); a.add_argument('phase', choices=['inspect','kernel'])
    a.add_argument('--execute', action='store_true', required=True); a.add_argument('--memory-mib',type=int,default=12000)
    args = ap.parse_args()
    if args.action not in ('plan', 'self-test'):
        RUNTIME = select_runtime(args.runtime)
    if args.action == 'plan':
        p = source_plan(); print(json.dumps({'counts': p['counts'], 'total_modules': len(p['modules']),
            'roots': {k: str(v) for k,v in ROOTS.items()}, 'build_executed': False, 'replay_executed': False}, indent=2))
    elif args.action == 'self-test': self_test()
    elif args.action == 'freeze': freeze(args.manifest)
    elif args.action == 'build': build(args.manifest, args.run_directory, args.workers, args.memory_mib)
    elif args.action == 'audit': audit(args.run_directory, args.phase, args.memory_mib)


if __name__ == '__main__':
    main()
