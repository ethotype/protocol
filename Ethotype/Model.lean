import Ethotype.Blocks

/-! # Models and libraries

A model has the definitions that rules use, such as the EVM. A library has theorems for proofs. It rests on a model or on
another library, and it can never change what a rule means.

Both are a text in the format 3.1 of lean4export (https://github.com/leanprover/lean4export). The text is cut into parts, and
each part is one zlib stream (RFC 1950) in a raw block of its own. No name in the text has a control character or a line
separator, so nobody prints a line that the author of the text made up. -/
namespace Ethotype

/-- The version of Lean whose modules `Init` and `Std` are under every model. A model with another one needs another
checker. -/
def leanVersion := "4.37.1"

/-- The links to the parts, in the order of the text. -/
def readParts (least : Nat) : Value → Option (List Bytes)
  | .list parts => do
    guard (least ≤ parts.length && parts.length ≤ 16 && parts.all (link raw))
    parts.mapM fun | .link cid => some cid | _ => none
  | _ => none

/-- The block of a model: the version of Lean and the parts. A model without parts has nothing but `Init` and `Std`. -/
def readModel (b : Bytes) : Option (String × List Bytes) := do
  let .map [("lean", .text lean), ("parts", parts), ("encoding", .text encoding)] ← decode b | none
  guard (encoding = textFormat && isVersion lean)
  return (lean, ← readParts 0 parts)

/-- A model without parts describes no machine. A rule on it has nothing but the code and reads its bytes itself. -/
def isBare (b : Bytes) : Bool := (readModel b).any (·.2.isEmpty)

/-- What every reader calls a model without parts. No document has to name it. -/
def bareName := "code-alone"

/-- The block of a library: what it rests on and the parts. -/
def readLibrary (b : Bytes) : Option (Bytes × List Bytes) := do
  let .map [("base", base), ("parts", parts), ("encoding", .text encoding)] ← decode b | none
  guard (encoding = textFormat && link dag base)
  let .link base := base | none
  return (base, ← readParts 1 parts)

/-- The most bytes of a text, before it is compressed. -/
def modelText := 67108864
/-- The same for a library that rests on another library. -/
def upperText := 16777216
/-- The most libraries of a proof, each one resting on the next. -/
def libraries := 4

/-- The sizes of the parts of a text with lines of these sizes. A part takes whole lines up to `most` bytes, and a longer
line is a part of its own. -/
def cutAt (most : Nat) (lines : List Nat) : List Nat :=
  (lines.foldl (init := []) fun
    | part :: before, line => if part + line ≤ most then (part + line) :: before else line :: part :: before
    | [], line => [line]).reverse

/-- Where a text is cut. If parts of 1 MiB are more than 16, a part takes twice as much, and so on up to five times. -/
def cut (lines : List Nat) : Option (List Nat) :=
  ((List.range 5).map fun k => cutAt ((k + 1) * limit) lines).find? (·.length ≤ 16)

end Ethotype
