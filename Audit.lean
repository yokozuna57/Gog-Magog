import GogMagog
import Lean.DeclarationRange
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! From the project root, run `lake env lean Audit.lean`. Check the
axioms of both conclusions and the reachability of every user-written
theorem or lemma in the imported project sources. -/

#print axioms GogMagog.krattenthaler
#print axioms GogMagog.gog_magog_card

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [`GogMagog.krattenthaler, `GogMagog.gog_magog_card]
  for root in roots do
    for ax in ← collectAxioms root do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {root}"
  let inProject := fun (n : Name) =>
    (env.getModuleIdxFor? n).any (fun i => (`GogMagog).isPrefixOf env.header.moduleNames[i]!)
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n || !inProject n then continue
    let some decl := env.find? n | throwError "Missing declaration {n}"
    seen := seen.insert n
    todo := decl.getUsedConstantsAsSet.toList ++ todo
  let mut modules := 0
  let mut expected : Std.HashSet (Name × Nat) := {}
  for entry in ← System.FilePath.readDir "GogMagog" do
    unless entry.path.extension == some "lean" do continue
    let some stem := entry.path.fileStem | throwError "Bad source path {entry.path}"
    let mod := Name.str `GogMagog stem
    unless env.header.moduleNames.contains mod do throwError "Unimported source {mod}"
    modules := modules + 1
    let lines := (← IO.FS.readFile entry.path).splitOn "\n"
    for (line, i) in lines.zipIdx do
      let tokens := (line.trimLeft.splitOn " ").filter (fun s => !s.isEmpty)
      let command := tokens.dropWhile fun t =>
        t.startsWith "@[" || ["private", "protected", "noncomputable"].contains t
      if command.head? == some "theorem" || command.head? == some "lemma" then
        expected := expected.insert (mod, i + 1)
  let mut checked : Std.HashSet (Name × Nat) := {}
  for (n, decl) in env.constants.toList do
    unless inProject n && decl.isTheorem do continue
    let some r ← findDeclarationRangesCore? n | continue
    let mod := env.header.moduleNames[(env.getModuleIdxFor? n).get!]!
    let site := (mod, r.selectionRange.pos.line)
    unless expected.contains site do continue
    unless seen.contains n do throwError "Unreachable source theorem {n}"
    checked := checked.insert site
  for (mod, line) in expected do
    unless checked.contains (mod, line) do
      throwError "No matching checked declaration for {mod}, line {line}"
  logInfo m!"Checked {modules} source modules. All {checked.size} explicitly declared theorems and lemmas occur in the project dependency closure of the two public results."
