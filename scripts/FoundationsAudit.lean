import Entropic.Foundations
open Lean Elab Command

/-! Check the Foundations modules independently of the complete project.
The top-level audit and CiteCheck also cover them via Entropic. -/
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut total := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Entropic.Foundations).isPrefixOf mod do continue
    for info in data.constants do
      unless info matches .thmInfo _ do continue
      let name := info.name
      if name.isInternal then continue
      -- Two modules can request the same generated equation lemma.
      let some mid := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[mid.toNat]! == mod do continue
      let extra := (← liftCoreM (collectAxioms name)).toList.filter (!allowed.contains ·)
      unless extra.isEmpty do throwError "{name} uses {extra}"
      total := total + 1
  if total == 0 then throwError "No theorems in the Foundations modules"
  logInfo m!"Entropic.Foundations: {total} theorems; 0 with nonstandard axioms"

run_cmd do
  let env ← getEnv
  let rows := (← IO.FS.readFile "ledger/LEDGER.md").splitOn "\n"
  let mut names : List String := []
  for row in rows do
    for tok in row.splitOn " " do
      if tok.startsWith "Foundations." then
        let key := (tok.takeWhile fun c => c.isAlphanum || c == '.' || c == '_').toString
        let key := if key.endsWith "." then (key.dropEnd 1).toString else key
        unless names.contains key do names := key :: names
  if names.isEmpty then throwError "Missing Foundations citations"
  for key in names do
    unless env.contains ("Entropic." ++ key).toName do throwError "Unresolved {key}"
  logInfo m!"Foundations ledger citations: {names.length} names; unresolved 0"
