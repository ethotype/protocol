import Ethotype

/-! Asks the definition.

- Without arguments each line of the input is `KIND TAB HEX`, and the answer is `yes` or `no`. A proof is unpacked. With `names`
  comes a third field, the table of the rule in hex.
- With `check FOLDER` each line is a JSON object with a `name` and a question: `contracts` in hex, `values` and `proofs`, as in
  tests/questions.json. The folder has the blocks as files named by their CIDs, and what a stream unpacks to in `CID.unpacked`. The
  answers follow the name.
- With `seal FOLDER` each line is the CID of a rule. The answer is the names of Lean for bytes that the rule uses, a tab, and the
  names of its model through which it handles code, with `-` for none.
- With `bytes` the answer is every name of `Init` and `Std` that a rule on a model with parts cannot use, one in each line.
- With `aliases` it is what `Init` and `Std` have of bytes under another name: after `type` a definition that makes a type out
  of `ByteArray`, after `name` a name with such a type in its own type and without `ByteArray` there. -/
open Ethotype
open Lean (Json)

def unhex (s : String) : Option Bytes :=
  let digit (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - 48) else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87) else none
  let rec go : List Char → Bytes → Option Bytes
    | [], all => some all.reverse
    | a :: b :: rest, all => do go rest ((16 * (← digit a) + (← digit b)).toUInt8 :: all)
    | _, _ => none
  go s.toList []

def form : List String → Option Bool
  | [kind, block] => do
    let block ← unhex block
    match kind with
    | "document" => return isDocument block
    | "page" => return isPage block
    | "rule" => return (readRule block).isSome
    | "table" => return (readRuleTable block).isSome
    | "model" => return (readModel block).isSome
    | "library" => return (readLibrary block).isSome
    | "proof" => return (readProof block).isSome
    | "names" => return (readNames block).isSome
    | _ => none
  | ["names", block, table] => return fit (← unhex block) (← unhex table)
  | _ => none

/-- All files of a folder. The definition takes blocks from a function, and a function cannot read files. -/
def files (folder : String) : IO Source := do
  let mut all : Std.HashMap String ByteArray := {}
  for file in ← System.FilePath.readDir folder do all := all.insert file.fileName (← IO.FS.readBinFile file.path)
  return { find := fun id => (all[id]?).map (·.toList), unpack := fun b => all[cidText (cid raw b) ++ ".unpacked"]? }

def question (source : Source) (lean : Env) (j : Json) : Except String String := do
  let contracts ← (← j.getObjValAs? (List String) "contracts").mapM fun s => (unhex s).elim (throw "hex") pure
  let values ← (← j.getObjValAs? (List (List String)) "values").mapM (·.mapM fun s => s.toNat?.elim (throw "value") pure)
  let brought ← (← j.getObjValAs? (List Json) "proofs").mapM fun p => return {
    rule := ← p.getObjValAs? String "rule", proof := ← p.getObjValAs? String "proof"
    contracts := ← p.getObjValAs? (List Nat) "contracts", premises := ← p.getObjValAs? (List Nat) "premises" }
  let said : Answer → String := fun | .pass => "PASS" | .fail => "FAIL" | .unknown => "UNKNOWN"
  let all := answers source lean contracts values brought
  -- A reader comes to the same, also if others before the good source deliver nothing, the wrong blocks or no proofs
  let from' (find : String → Option Bytes) (brought : List Brings) : Delivery := { find, brought }
  let wrong id := (source.find id).map fun b => b.map (· ^^^ 1)
  let sources := [from' (fun _ => none) brought, from' wrong brought, from' source.find [], from' source.find brought]
  let rule := (brought.getLast?.map (·.rule)).getD ""
  for (row, i) in values.zipIdx do
    let verdict := Question.verdict { rule, contracts, values := row } { unpack := source.unpack, lean } sources
    -- A reader asks about one row. Where the rows together are refused, for example more than 100 of them, each row counts by itself
    let alone := match answers source lean contracts [row] brought with | some [a] => a | _ => .unknown
    unless verdict == (all.elim alone (·[i]?.getD .unknown)) do throw s!"The reader says {said verdict} about row {i}"
  return (all.map fun all => " ".intercalate (all.map said)).getD "refused"

/-- What the sealed box says about a rule: the names of Lean for bytes that it uses, and the names of its model through which
it handles code. -/
def box (source : Source) (lean : Env) (id : String) : Option String := do
  let block ← source.block dag id
  let (model, table) ← readRule block
  let rule ← Rule.read block (← source.block raw (cidText table))
  let env ← source.model lean (cidText model)
  guard (rule.isStatement env)
  let names (all : List Lean.Name) := if all.isEmpty then "-" else " ".intercalate (all.map (·.toString false))
  return names (rule.opens lean) ++ "\t" ++ names (rule.hands lean env)

partial def eachLine (work : String → IO Unit) : IO Unit := do
  let input ← IO.getStdin
  let line ← input.getLine
  unless line.isEmpty do
    work (if line.endsWith "\n" then (line.dropEnd 1).toString else line)
    eachLine work

def main (args : List String) : IO UInt32 := do
  if args = ["bytes"] ∨ args = ["aliases"] then
    Lean.initSearchPath (← Lean.findSysroot)
    let lean := (← Lean.importModules #[{ module := `Init }, { module := `Std }] {}).toKernelEnv
    let which (name : Lean.Name) : Option String :=
      if args = ["bytes"] then (if handlesBytes lean name then some "" else none)
      else if name != `ByteArray && isBytes lean name then some "type " else if underAnotherName lean name then some "name " else none
    let all := lean.constants.fold (init := #[]) fun all name _ => (which name).elim all fun kind => all.push (kind ++ name.toString false)
    for name in all.qsort (· < ·) do IO.println name
  else if let [kind, folder] := args then
    let source ← files folder
    Lean.initSearchPath (← Lean.findSysroot)
    let lean := (← Lean.importModules #[{ module := `Init }, { module := `Std }] {}).toKernelEnv
    eachLine fun line => do
      if kind = "seal" then return ← IO.println ((box source lean line).getD "no rule")
      let j ← IO.ofExcept (Json.parse line)
      IO.println s!"{← IO.ofExcept (j.getObjValAs? String "name")}\t{← IO.ofExcept (question source lean j)}"
  else
    eachLine fun line => match form (line.splitOn "\t") with
      | some yes => IO.println (if yes then "yes" else "no")
      | none => throw <| IO.userError "Expected KIND TAB HEX"
  return 0
