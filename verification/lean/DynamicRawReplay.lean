import RawOLeanReconciliation
import RawOLeanClosure
import ReplayControlsAndAxioms753
import ReplayAxiomsGraph
import Lean.Replay

open Lean

namespace DynamicRawReplay

/-- Build a kernel input from all stored fields, not only theorem proof values.
The imported external cache supplies the records; each reachable record is
submitted anew to the same official Lean kernel. This is not lean4lean. -/
def storedClosure (env : Environment) (roots : Std.HashMap Name ConstantInfo) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots.toList.map Prod.fst |>.toArray
  let mut result : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if result.contains name then continue
    let some ci := env.toKernelEnv.find? name |
      throw <| IO.userError s!"Missing stored dependency: {name}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe or partial stored dependency: {name}"
    if ci.isAxiom && !IndependentRawOLeanClosure.allowedAxioms.contains name then
      throw <| IO.userError s!"Nonstandard stored axiom: {name}"
    result := result.insert name ci
    for dep in (IndependentRawOLeanClosure.fullStoredDependencies ci).toList do
      if !result.contains dep then todo := todo.push dep
  return result

def compareReturned (checked : Environment) (expected : Std.HashMap Name ConstantInfo) : IO Unit := do
  unless checked.header.trustLevel == 0 do
    throw <| IO.userError "Returned environment has nonzero trust"
  for (name, ci) in expected.toList do
    let some actual := checked.toKernelEnv.find? name |
      throw <| IO.userError s!"Replayed record absent: {name}"
    unless IndependentRawOLean.sameConstantInfo ci actual do
      throw <| IO.userError s!"Replayed complete literal ConstantInfo differs: {name}"

unsafe def run (phase scopePath objectRoot resultPath : String) : IO Unit := do
  unless phase == "inspect" || phase == "kernel" do
    throw <| IO.userError "Expected inspect or kernel phase"
  let scopeJson <- IO.ofExcept (Json.parse (<- IO.FS.readFile scopePath))
  let names <- IO.ofExcept (scopeJson.getObjValAs? (Array String) "topological_order")
  unless !names.isEmpty do throw <| IO.userError "Empty dynamic source module set"
  let modules := names.map String.toName
  let imports := modules.map (fun m => ({module := m} : Import))
  -- Default private level loads complete 4.35 module-system bodies.
  let original <- importModules imports {} 0 (loadExts := false) (level := .private)
  unless original.header.trustLevel == 0 do throw <| IO.userError "Original trust is nonzero"
  let notationNames <- IO.ofExcept
    (scopeJson.getObjValAs? (Array String) "notation_infrastructure_modules")
  let syntaxModules := notationNames.map String.toName
  for m in syntaxModules do
    unless modules.contains m do
      throw <| IO.userError s!"Notation module absent from complete inventory: {m}"
  let raw <- IndependentRawOLean.reconcile original modules objectRoot syntaxModules
  -- Every serialized record is reconciled above. Parser/printer infrastructure
  -- is inventoried separately, and every theorem in it remains a proof root.
  -- No mathematical source module is exempt. A reachable unsafe declaration
  -- still fails the full stored proof-dependency closure below.
  let mut roots : Std.HashMap Name ConstantInfo := {}
  for frozen in raw.modules do
    for ci in frozen.data.constants do
      if !syntaxModules.contains frozen.moduleName || ci.isTheorem then
        roots := roots.insert ci.name ci
  let mut infrastructure : Array Json := #[]
  for (name, ci) in raw.raw.toList do
    if !roots.contains name then
      infrastructure := infrastructure.push (Json.mkObj [
        ("name", toJson name.toString),
        ("kind", toJson (IndependentRawOLean.kind ci)),
        ("unsafe", toJson ci.isUnsafe), ("partial", toJson ci.isPartial)])
  let originalClosure <- IndependentRawOLeanClosure.auditClosure original roots
  let closure <- storedClosure original roots
  unless closure.size == originalClosure.constants do
    throw <| IO.userError "Independent stored closure traversal count differs"
  for (name, ci) in roots.toList do
    let some actual := closure[name]? | throw <| IO.userError "Raw root omitted from replay closure"
    unless IndependentRawOLean.sameConstantInfo ci actual do
      throw <| IO.userError "Raw root changed in replay closure"
  let mut replayed := false
  if phase == "kernel" then
    let empty <- mkEmptyEnvironment 0
    unless empty.toKernelEnv.constants.toList.isEmpty do
      throw <| IO.userError "Fresh kernel contains constants before submission"
    -- quotDecl generates the other three quotient records. Compare all four
    -- complete original records afterwards, as the official export checker does.
    let input := #[`Quot.mk, `Quot.lift, `Quot.ind].foldl (fun m n => m.erase n) closure
    let checked := Environment.ofKernelEnv (<- empty.toKernelEnv.replay input)
    compareReturned checked closure
    for mainName in #[`FractionalDimension.CapacityMain.theorem_1_1,
        `FractionalDimension.SaturationMain.theorem_1_2] do
      unless roots.contains mainName do
        throw <| IO.userError s!"Main theorem absent from complete raw roots: {mainName}"
    IndependentReplayAxiomsGraph.auditReplayedAxioms checked roots
      #[`FractionalDimension.CapacityMain.theorem_1_1,
        `FractionalDimension.SaturationMain.theorem_1_2,
        `propext, `Classical.choice, `Quot.sound]
    let after <- IndependentRawOLeanClosure.auditClosure checked roots
    unless after.constants == originalClosure.constants do
      throw <| IO.userError "Returned stored closure differs"
    IndependentReplayControlsAndAxioms753.kernelControls checked
    replayed := true
  IndependentRawOLean.retainRegions raw
  let report := Json.mkObj [
    ("schema", toJson "dynamic-raw-replay-v2"),
    ("phase", toJson phase),
    ("modules", toJson names),
    ("raw_occurrences", toJson raw.rawOccurrences),
    ("raw_unique", toJson raw.raw.size),
    ("identical_duplicate_occurrences", toJson raw.duplicateOccurrences),
    ("externally_owned_raw", toJson raw.maskedNames.size),
    ("stored_closure_records", toJson closure.size),
    ("mathematical_roots", toJson roots.size),
    ("notation_infrastructure_modules", toJson notationNames),
    ("notation_infrastructure_records_not_selected_as_roots", Json.arr infrastructure),
    ("all_project_theorems_submitted", toJson true),
    ("complete_project_raw_reconciled", toJson true),
    ("official_kernel_empty_environment_replay", toJson replayed),
    ("returned_literal_full_CI_compared", toJson replayed),
    ("separately_implemented_kernel", toJson false),
    ("semantic_manuscript_review", toJson false)]
  IO.FS.writeFile resultPath (report.pretty ++ "\n")
end DynamicRawReplay

unsafe def main (args : List String) : IO UInt32 := do
  try
    let [phase, scope, objects, result] := args |
      throw <| IO.userError "Usage: DynamicRawReplay inspect|kernel scope.json fresh-object-root result.json"
    initSearchPath (<- getBuildDir)
    DynamicRawReplay.run phase scope objects result
    return 0
  catch e =>
    IO.eprintln s!"DYNAMIC_RAW_REPLAY_ERROR {e}"
    return 1
