import Ethotype.Document

/-! # What a verdict is worth today

A proof stays true for ever. But an author can find that a rule asks the wrong thing, a model can have a mistake, and a chain
gets forks. Documents say so in `replaced` and `places`, and this is how a reader uses these lists. -/
namespace Ethotype

/-- The rows of a list in a document. -/
def rowsIn (document : Bytes) (key : String) : List Entry :=
  match decode document with
  | some (.map doc) => match get doc key with
    | some (.list rows) => rows.filterMap fun | .map row => some row | _ => none
    | _ => []
  | _ => []

def textOf (row : Entry) (key : String) : Option String :=
  match get row key with
  | some (.text s) => some s
  | some (.link cid) => some (cidText cid)
  | _ => none

inductive Standing where
  | stands
  /-- The verdict stands, and the reader hears what came after, if there is something. -/
  | outdated (by' : Option String)
  /-- The answer is UNKNOWN. -/
  | wrong
deriving BEq, Repr

/-- What the lists say about a verdict. `author` are the rows of the domain that the rule was taken from, and `common` are
those of ethotype.eth.

- Only the author can replace a rule.
- A model can be replaced by the author, for his rules, and by ethotype.eth, for all.
- Only ethotype.eth can replace a program that has checked, such as `lean:4.37.1` and `checker:3d42af42ff2d`.

`outdated` is the only kind that leaves a verdict as it is. -/
def standing (author common : List Entry) (rule model : String) (programs : List String) : Standing :=
  let about (rows : List Entry) (ids : List String) := rows.filter fun row => (textOf row "old").any ids.contains
  let found := about author [rule, model] ++ about common (model :: programs)
  match found.find? (textOf · "kind" ≠ some "outdated"), found.head? with
  | some _, _ => .wrong
  | none, some row => .outdated (textOf row "by")
  | none, none => .stands

def fromOf (row : Entry) : Nat :=
  match get row "from" with
  | some (.number n) => n
  | _ => 0

/-- Whether a list says that a model describes a chain at a time. Of all rows for the chain that have begun, the latest ones
count. A row without a model says that a fork began which nobody has described yet. If a node reports its fork, it has to be
the one of the row. -/
def describes (places : List Entry) (chain model : String) (time : Nat) (fork : Option String) : Bool :=
  let begun := places.filter fun row => textOf row "chain" = some chain && fromOf row ≤ time
  let latest := (begun.map fromOf).foldl max 0
  (begun.filter (fromOf · = latest)).any fun row => textOf row "model" = some model &&
    match fork, textOf row "fork" with
    | some there, some here => there = here
    | _, _ => true

/-- Every list that knows the model on this chain has to agree, and at least one has to know it. These are the list of the
domain that the rule was taken from and the list of ethotype.eth. -/
def isDescribed (lists : List (List Entry)) (chain model : String) (time : Nat) (fork : Option String) : Bool :=
  let known := lists.filter (·.any fun row => textOf row "chain" = some chain && textOf row "model" = some model)
  !known.isEmpty && known.all (describes · chain model time fork)

/-! ## Examples -/

private def place (start : Nat) (model fork : Option String) : Entry :=
  [("chain", .text "eip155:1"), ("from", .number start)] ++ (model.map fun m => ("model", .text m)).toList
    ++ (fork.map fun f => ("fork", .text f)).toList
private def one := [place 0 (some "old") none, place 100 (some "new") (some "0x07c9462e"), place 200 none none]

#guard describes one "eip155:1" "old" 99 none
#guard !describes one "eip155:1" "old" 100 none
#guard describes one "eip155:1" "new" 199 (some "0x07c9462e")
#guard !describes one "eip155:1" "new" 199 (some "0x5167e2a6")
#guard !describes one "eip155:1" "new" 200 none
#guard !describes one "eip155:10" "new" 150 none
#guard isDescribed [one, []] "eip155:1" "new" 150 none
#guard !isDescribed [one, [place 0 (some "new") none, place 120 none none]] "eip155:1" "new" 150 none
#guard !isDescribed [[], []] "eip155:1" "new" 150 none

private def change (old kind : String) : Entry := [("old", .text old), ("by", .text "next"), ("kind", .text kind)]

#guard standing [change "rule" "outdated"] [] "rule" "model" [] == .outdated (some "next")
#guard standing [change "rule" "wrong"] [] "rule" "model" [] == .wrong
#guard standing [change "rule" "anything else"] [] "rule" "model" [] == .wrong
#guard standing [] [change "rule" "wrong"] "rule" "model" [] == .stands
#guard standing [] [change "model" "wrong"] "rule" "model" [] == .wrong
#guard standing [change "lean:4.37.1" "wrong"] [] "rule" "model" ["lean:4.37.1"] == .stands
#guard standing [] [change "lean:4.37.1" "wrong"] "rule" "model" ["lean:4.37.1"] == .wrong

end Ethotype
