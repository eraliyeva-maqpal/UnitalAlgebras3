import UnitalAlgebras3
import Lean

/-!
Audit of the whole project. Goes through *every* constant (theorems, definitions, instances and
auxiliary declarations) defined in the modules `UnitalAlgebras3.*`, collects its axioms and fails
if an axiom other than `propext`, `Classical.choice`, `Quot.sound` occurs.

Run: `lake env lean Audit/AllAxioms.lean`
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mods := env.header.moduleNames
  let mut total := 0
  let mut thms := 0
  let mut none := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut own : Array Name := #[]
  let mut perMod : Std.HashMap Name (Nat × Nat) := {}
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := mods[i.toNat]!
    unless (`UnitalAlgebras3).isPrefixOf m do continue
    total := total + 1
    if ci matches .thmInfo _ then thms := thms + 1
    if ci matches .axiomInfo _ then own := own.push n
    let user := !n.isInternalDetail
    let (a, b) := perMod.getD m (0, 0)
    perMod := perMod.insert m (a + 1, if user && (ci matches .thmInfo _) then b + 1 else b)
    let axs ← liftCoreM (collectAxioms n)
    if axs.isEmpty then none := none + 1
    if axs.any (fun a => !std.contains a) then bad := bad.push (n, axs)
  for m in mods do
    if (`UnitalAlgebras3).isPrefixOf m then
      let (a, b) := perMod.getD m (0, 0)
      logInfo m!"{m}: constants {a}, of them named theorems {b}"
  logInfo m!"TOTAL constants {total}, theorems {thms}, without any axioms {none}"
  logInfo m!"declared as axiom in the project: {own.size}; nonstandard axioms used by: {bad.size}"
  unless own.isEmpty && bad.isEmpty do
    throwError "AUDIT FAILED: {own} {bad.map (·.1)}"
  logInfo "AUDIT OK"
