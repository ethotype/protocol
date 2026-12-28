import Ethotype.Table

/-! # Rules

A rule is a statement about the bytecode of a contract. The CID of its block is its name. The block links the model, which
has the definitions that the rule uses, and the table of the rule. -/
namespace Ethotype

/-- The block of a rule: the CIDs of the model and of the table. Each rule has 99 bytes. -/
def readRule (b : Bytes) : Option (Bytes × Bytes) := do
  let .map [("model", model), ("predicate", table)] ← decode b | none
  guard (link dag model && link raw table)
  let (.link model, .link table) := (model, table) | none
  return (model, table)

/-- What a rule gets after the contract itself. -/
inductive Input where
  /-- The bytecode of another contract. Its address is the word in this storage slot, and a longer path goes on from there. -/
  | code (slots : List Nat)
  /-- The word in this storage slot of the contract. -/
  | storage (slot : Nat)
  /-- A number that whoever asks supplies. -/
  | wallet (name : String)
  /-- The address of the contract. -/
  | address
  /-- The number of the chain. -/
  | chainid
deriving BEq

def slot? (s : String) : Option Nat := do
  let n ← number? s
  guard (n < 2 ^ 256)
  return n

def Input.read (word : String) : Option Input :=
  match word.splitOn ":" with
  | ["code", path] => do
    let slots ← (path.splitOn "/").mapM slot?
    guard (slots.length ≤ 8)
    return .code slots
  | ["storage", slot] => return .storage (← slot? slot)
  | ["wallet", name] => do
    guard (isName name)
    return .wallet name
  | ["address"] => some .address
  | ["chainid"] => some .chainid
  | _ => none

/-- Contracts come before values. -/
def Input.isCode : Input → Bool
  | .code _ => true
  | _ => false

/-- The head of a rule is the name of the format and at most 8 inputs, all different. A longer path needs the shorter one
before it. -/
def readInputs (head : String) : Option (List Input) := do
  let format :: words := head.splitOn " " | none
  guard (format = ruleFormat && words.length ≤ 8)
  let inputs ← words.mapM Input.read
  guard (inputs.eraseDups.length = inputs.length)
  guard ((inputs.dropWhile Input.isCode).all (!·.isCode))
  guard (inputs.zipIdx.all fun
    | (.code slots, i) => slots.length = 1 || (inputs.take i).contains (.code slots.dropLast)
    | _ => true)
  return inputs

/-- The table of a rule: its inputs and its rows. There is one table for each rule on its model, so two CIDs never stand
for the same rule. -/
def readRuleTable (b : Bytes) : Option (List Input × Array Row) := do
  let (head, rows) ← lines 262144 b
  let inputs ← readInputs head
  let table ← readRows 2048 rows
  guard (table.all fun | .contract | .member _ => false | _ => true)
  guard ((typeRows table).length ≤ 64)
  guard (oneTable table (table.size - 1) == some table)
  guard (table.all (isNamedByShape table) && bringsWhatItUses table)
  return (inputs, table)

end Ethotype
