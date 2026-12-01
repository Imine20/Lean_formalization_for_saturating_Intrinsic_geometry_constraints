import Lean
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import RawOLeanReconciliation

open Lean

namespace IndependentReplayAxiomsGraph

/-- Match the *official collectAxioms* edges, not the stronger stored-CI closure.
In particular quotient records have no edges; constructor/recursor records use
only their types; an inductive also points to all its constructors. -/
def officialDependencies (ci : ConstantInfo) : NameSet := Id.run do
  match ci with
  | .axiomInfo v => return v.type.getUsedConstantsAsSet
  | .defnInfo v => return v.type.getUsedConstantsAsSet ++ v.value.getUsedConstantsAsSet
  | .thmInfo v => return v.type.getUsedConstantsAsSet ++ v.value.getUsedConstantsAsSet
  | .opaqueInfo v => return v.type.getUsedConstantsAsSet ++ v.value.getUsedConstantsAsSet
  | .quotInfo _ => return {}
  | .ctorInfo v => return v.type.getUsedConstantsAsSet
  | .recInfo v => return v.type.getUsedConstantsAsSet
  | .inductInfo v => return v.type.getUsedConstantsAsSet ++ NameSet.ofList v.ctors

structure Graph where
  nodes : NameSet := {}
  predecessors : Std.HashMap Name (Array Name) := {}
  axioms : Array Name := #[]
  edgeCount : Nat := 0

/-- Build from the actual returned kernel environment. No imported extension
cache, unfinished DFS sentinel, or source-side axiom metadata is consumed. -/
def buildGraph (checked : Environment) (rootNames : Array Name) : IO Graph := do
  unless checked.header.trustLevel == 0 do
    throw <| IO.userError "Graph axiom environment is not trust zero"
  if rootNames.isEmpty then throw <| IO.userError "Empty graph root set"
  let mut graph : Graph := {}
  let mut todo := rootNames
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if graph.nodes.contains name then continue
    let some ci := checked.toKernelEnv.find? name |
      throw <| IO.userError s!"Missing graph dependency: {name}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe/partial graph dependency: {name}"
    graph := { graph with nodes := graph.nodes.insert name }
    if ci.isAxiom then
      unless #[`propext, `Classical.choice, `Quot.sound].contains name do
        throw <| IO.userError s!"Nonstandard graph axiom: {name}"
      graph := { graph with axioms := graph.axioms.push name }
    for dep in (officialDependencies ci).toArray do
      let predecessors := (graph.predecessors[dep]?).getD #[]
      graph := { graph with
        predecessors := graph.predecessors.insert dep (predecessors.push name)
        edgeCount := graph.edgeCount + 1 }
      if !graph.nodes.contains dep then todo := todo.push dep
  return { graph with axioms := graph.axioms.qsort Name.lt }

/-- Reverse reachability is exact even in strongly connected components. -/
def reverseReachable (predecessors : Std.HashMap Name (Array Name))
    (seed : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[seed]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    for parent in (predecessors[name]?).getD #[] do
      if !seen.contains parent then todo := todo.push parent
  return seen

/-- Each actual axiom is propagated to exactly the records that can reach it.
A sorted axiom pass makes every per-record array canonical. -/
def computeSets (graph : Graph) : Std.HashMap Name (Array Name) := Id.run do
  let mut result : Std.HashMap Name (Array Name) := {}
  for axiomName in graph.axioms.qsort Name.lt do
    for name in (reverseReachable graph.predecessors axiomName).toArray do
      let previous := (result[name]?).getD #[]
      result := result.insert name (previous.push axiomName)
  return result

/-- Compare independently with separate, fresh calls to the official API.
Callers must supply the intended manuscript roots as well as structural controls. -/
def verifyFresh (checked : Environment) (graph : Graph)
    (sets : Std.HashMap Name (Array Name)) (names : Array Name) : IO Unit := do
  let ctx : Core.Context := { fileName := "IndependentReplayAxiomGraphFreshCheck", fileMap := FileMap.ofString "" }
  for name in names do
    unless graph.nodes.contains name do
      throw <| IO.userError s!"Fresh comparison outside computed graph: {name}"
    let (official, _) ← Core.CoreM.toIO (collectAxioms name) ctx { env := checked }
    let actual := (sets[name]?).getD #[]
    unless official == actual do
      throw <| IO.userError s!"Fresh official axiom mismatch {name}: official {official}, graph {actual}"
    IO.println s!"AXIOM_GRAPH_FRESH_OFFICIAL_MATCH {name} {actual.toList}"

/-- This replaces only repeated axiom-set traversal. The caller must keep its
full raw reconciliation, stronger stored closure, empty-environment replay,
literal CI comparison, and positive/negative kernel controls unchanged. -/
def auditReplayedAxioms (checked : Environment)
    (raw : Std.HashMap Name ConstantInfo) (referenceNames : Array Name) : IO Unit := do
  unless checked.header.trustLevel == 0 do
    throw <| IO.userError "Replayed graph axiom environment is not trust zero"
  if raw.isEmpty then throw <| IO.userError "Empty actual replayed raw root set"
  let mut roots : Array Name := #[]
  for (name, ci) in raw.toList do
    let some actual := checked.toKernelEnv.find? name |
      throw <| IO.userError s!"Actual replayed graph axiom root missing {name}"
    unless IndependentRawOLean.sameConstantInfo ci actual do
      throw <| IO.userError s!"Actual replayed graph axiom root full CI differs {name}"
    if actual.isAxiom || actual.isUnsafe || actual.isPartial then
      throw <| IO.userError s!"Unsafe/partial/axiom actual replayed root {name}"
    roots := roots.push name
  let graph ← buildGraph checked roots
  let sets := computeSets graph
  verifyFresh checked graph sets referenceNames
  for name in roots do
    IO.println s!"ACTUALLY_REPLAYED_AXIOMS {name} {((sets[name]?).getD #[]).toList}"
  IO.println s!"AXIOM_GRAPH_RECORDS {graph.nodes.toArray.size} EDGES {graph.edgeCount}"
  IO.println s!"AXIOM_GRAPH_ACTUAL_STANDARD_AXIOMS {graph.axioms.toList}"
  IO.println s!"ACTUALLY_REPLAYED_RAW_STD3_DECLARATIONS {raw.size}"
  IO.println "ACTUALLY_REPLAYED_ALL_RAW_STANDARD3_PASS"

end IndependentReplayAxiomsGraph
