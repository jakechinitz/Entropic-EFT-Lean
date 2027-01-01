import Lean.Replay
import Entropic.Foundations

/-! Replay Foundations into a kernel environment containing only
its external dependencies. Lean's replay checks safe, total declarations.
The axiom and ledger checks live in FoundationsAudit.lean. -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut deps : Array Import := #[]
  let mut modules := 0
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`Entropic.Foundations).isPrefixOf m do continue
    modules := modules + 1
    for dep in data.imports do
      unless (`Entropic.Foundations).isPrefixOf dep.module || deps.any (·.module == dep.module) do
        deps := deps.push dep
    for ci in data.constants do
      let some idx := env.getModuleIdxFor? ci.name | continue
      if env.header.moduleNames[idx.toNat]! == m then
        cs := cs.insert ci.name ci
  if modules == 0 || cs.isEmpty then throwError "Empty replay"
  let before ← importModules deps {} 0
  for m in before.header.moduleNames do
    if (`Entropic.Foundations).isPrefixOf m then throwError "Circular dependency on {m}"
  let after ← before.toKernelEnv.replay cs
  for (n, ci) in cs.toList do
    if ci matches .thmInfo _ then
      if (after.find? n).isNone then throwError "Missing theorem {n}"
  logInfo m!"Foundations kernel replay passed for {modules} modules"
