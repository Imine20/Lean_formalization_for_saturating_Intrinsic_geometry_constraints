# Independent Lean verification

Run all commands from the repository root. The primary procedure below builds every included project source into a new directory, then replays the complete stored proof dependency closure in an initially empty official Lean kernel at trust level zero. It uses no precompiled project proof objects. The independent step is a fresh environment and replay; it is **not a separately implemented kernel**.

## Environment

- Git and Python 3.9 or later, with Python's standard library only.
- [elan](https://github.com/leanprover/elan), which selects the exact toolchain from `lean-toolchain`: **Lean 4.35.0**, source commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- The nine exact dependency revisions in [`lake-manifest.json`](lake-manifest.json). Mathlib is pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- A supported Lean platform and sufficient disk space for the Lean toolchain, Mathlib cache, and fresh project outputs. The publication replay was performed on macOS arm64. The scripts use portable Python and Linux/macOS command conventions; other platforms have not been separately tested here.
- Enough available memory for the configured workers. The example reserves at most 12,000 MiB for concurrent Lean compiler processes and 12,000 MiB for the single kernel process, plus operating-system/Python overhead. A 24 GiB machine is a practical configuration. Do not run the build and replay concurrently. Reduce build workers if needed; these flags are resource limits, not mathematical assumptions.

Prepare the pinned external dependencies:

```sh
lake --version
lake exe cache get
```

Keep `lake-manifest.json` unchanged; do not run an unqualified dependency update. The cache command obtains external package artifacts, not this repository's project proof objects. The replay driver verifies each package Git revision, records the exact bytes of all external artifact files, and checks that they remain unchanged throughout the run. It also checks the Lean version and source commit.

## Fresh build and full replay

Use new manifest and run-directory names for every attempt. The driver deliberately refuses to overwrite an existing freeze or resume a partly attempted audit.

```sh
python3 -B verification/clean_replay.py self-test
python3 -B verification/clean_replay.py plan
python3 -B verification/clean_replay.py freeze verification/work/frozen.json
python3 -B verification/clean_replay.py build verification/work/frozen.json verification/work/run --execute --workers 2 --memory-mib 6000
python3 -B verification/clean_replay.py audit verification/work/run inspect --execute --memory-mib 12000
python3 -B verification/clean_replay.py audit verification/work/run kernel --execute --memory-mib 12000
```

All generated artifacts remain under the ignored `verification/work/` directory. The `plan` and `self-test` actions only print results and do not invoke Lean. Runtime discovery for the other actions uses `lake env lean --print-prefix`. If Lake is not on `PATH`, pass `--runtime /path/to/lean/toolchain` **before** the action name; external packages must still be present under this checkout's `.lake/packages` at the locked revisions. No personal directory layout is required.

The freeze binds every project source byte, its parsed imports and topological order, the replay helper sources, the package lock, the Lake configuration, the toolchain selector, the Lean executable and runtime libraries, and all external package library artifacts. Moving the checkout or changing any pinned input requires a new freeze and clean run.

The build invokes Lean directly with `--trust=0`, isolated search paths, one Lean thread per compiler process, and a dependency-aware worker pool. It snapshots each source and builds every module under `src/` and `capacity-no-gate/src/`; `.lake/build` is not on its project search path. Inspect and kernel phases recheck all source, tool and artifact hashes before and after execution.

Successful execution produces:

| File under `verification/work/run/` | Evidence |
| --- | --- |
| `build-result.json` | Every included source compiler command returned zero; fresh object inventory and hashes. |
| `inspect-result.json` | Serialized project records reconciled literally with the imported environment; full stored proof closure constructed. |
| `kernel-result.json` | Closure accepted by the empty trust-zero kernel, returned records compared literally, kernel controls and all-root axiom audit passed. |
| `inspect-integrity.json`, `kernel-integrity.json` | Pinned inputs remained unchanged after the respective phase. |
| `commands/`, `logs/` | Exact subprocess commands, exit statuses and compiler/replay output. |

An interrupted run, a missing result, or a nonzero command is not a pass. Inspect the result and integrity files in addition to the process exit status. The main theorem roots are:

```text
FractionalDimension.CapacityMain.theorem_1_1
FractionalDimension.SaturationMain.theorem_1_2
```

## Axioms and exact replay scope

Both main theorem roots depend only on Lean's standard axioms:

```text
propext
Classical.choice
Quot.sound
```

The replay rejects project axioms, `sorryAx`, and unsafe or partial declarations in the proof closure. It selects every project theorem and mathematical definition as a root. The only records not selected as roots are non-theorem parser/printer infrastructure in `QuantumInformation.Pauli.Qubit.Notation` and `QuantumInformation.States.KetNotation`; every theorem in these modules is included, and any infrastructure record reached by a proof is still checked. All serialized project records, including private/complete parts, are reconciled even when not selected as roots.

The axiom audit implements the official dependency cases with cycle-safe reverse reachability and compares both main roots with fresh official `collectAxioms` calls in the replayed environment. Positive and negative kernel controls are checked. External package sources are not all rebuilt by this procedure: fixed artifacts supply the records, and their entire reachable stored proof closure is rechecked. See the Lean helper source files under [`verification/lean/`](verification/lean/) for the exact procedure.

## Optional ordinary Lake workflow

For normal browsing, editor support, and direct display of the two theorem types and axiom lists, an ordinary Lake build is also available:

```sh
lake build
lake env lean --trust=0 verification/CheckMain.lean
```

This command uses Lake's ordinary build outputs. It is separate from the fresh replay directory above; running the replay driver alone does not populate `.lake/build`, so run `lake build` before `CheckMain.lean`. The latter contains `#check` and `#print axioms` commands for both roots. The primary acceptance procedure is the complete fresh build and replay above.

Lean checking certifies the formal statements. Their correspondence to the manuscript is described in the README, including the distinction between an isolated low-energy band of rank `2^k` and exact degeneracy of one perturbed eigenvalue.
