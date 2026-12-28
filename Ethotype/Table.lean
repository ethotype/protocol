import Ethotype.Blocks
import Std.Data.HashMap

/-! # Tables

A rule and a proof are terms of Lean, written as a table. Each row makes one term out of earlier rows, which it names by
their numbers. The first row is number 0, and the last one is the rule or the proof. -/
namespace Ethotype

/-- A type that a rule brings: the rows of its own type and of the types of its constructors. The type has no name but the
SHA-256 of its shape. -/
structure Brought where
  digits : String
  type : Nat
  constructors : List Nat
deriving BEq, Hashable, Repr

def Brought.name (t : Brought) : String := "Rule.t" ++ t.digits

inductive Row where
  | app (function argument : Nat)              -- `a F X`     F applied to X
  | lam (type body : Nat)                      -- `l T B`     fun _ : T => B
  | all (type body : Nat)                      -- `p T B`     (_ : T) → B
  | set (type value body : Nat)                -- `d T V B`   let _ : T := V; B
  | var (up : Nat)                             -- `b I`       the variable that is bound I binders further out
  | const (name : String) (levels : List Nat)  -- `c NAME U…` a constant with these universe levels
  | field (type : String) (i of : Nat)         -- `j NAME I X` field I of X, which has the structure type NAME
  | number (n : Nat)                           -- `n N`       a number
  | sort (level : Nat)                         -- `s U`       Sort U, so 0 is Prop
  | contract                                   -- `r`         the bytes of the contract. Only a proof has this row
  | types (parameters : Nat) (family : List Brought)  -- `t …`  types that are defined together. Only a rule has this row
  | member (i : Nat)                           -- `m I`       the I-th type of those whose shape this is. Only a shape has it
deriving BEq, Hashable, Repr

/-! ## From text to rows -/

/-- A name of Lean: parts with a point between them. A part of digits is a number. -/
def isLeanName (s : String) : Bool :=
  (s.splitOn ".").all fun part => (number? part).isSome || match part.toList with
    | first :: rest => Lean.isIdFirst first && rest.all Lean.isIdRest
    | [] => false

/-- A number up to `most`. -/
def upTo (most : Nat) (s : String) : Option Nat := do
  let n ← number? s
  guard (n ≤ most)
  return n

def isDigits (s : String) : Bool := s.length = 64 && s.toList.all fun c => digit c || ('a' ≤ c && c ≤ 'f')

/-- `DIGITS TYPE CONSTRUCTOR…` -/
def Brought.read : List String → Option Brought
  | digits :: type :: constructors => do
    guard (isDigits digits)
    return { digits, type := ← number? type, constructors := ← constructors.mapM number? }
  | _ => none

/-- Words are separated by exactly one space. -/
def Row.read (line : String) : Option Row := do
  guard (line.utf8ByteSize ≤ 1300)
  match line.splitOn " " with
  | ["a", f, x] => return .app (← number? f) (← number? x)
  | ["l", t, b] => return .lam (← number? t) (← number? b)
  | ["p", t, b] => return .all (← number? t) (← number? b)
  | ["d", t, v, b] => return .set (← number? t) (← number? v) (← number? b)
  | ["b", i] => return .var (← upTo 16384 i)
  | "c" :: name :: levels =>
    guard (isLeanName name && levels.length ≤ 8)
    return .const name (← levels.mapM (upTo 8))
  | ["j", name, i, x] =>
    guard (isLeanName name)
    return .field name (← upTo 255 i) (← number? x)
  | ["n", n] => return .number (← number? n)
  | ["s", u] => return .sort (← upTo 8 u)
  | ["r"] => return .contract
  | "t" :: parameters :: family => return .types (← upTo 255 parameters) (← (family.splitOn "/").mapM Brought.read)
  | _ => none

def Row.text : Row → String
  | .app f x => s!"a {f} {x}"
  | .lam t b => s!"l {t} {b}"
  | .all t b => s!"p {t} {b}"
  | .set t v b => s!"d {t} {v} {b}"
  | .var i => s!"b {i}"
  | .const name levels => " ".intercalate ("c" :: name :: levels.map toString)
  | .field name i x => s!"j {name} {i} {x}"
  | .number n => s!"n {n}"
  | .sort u => s!"s {u}"
  | .contract => "r"
  | .types n family => s!"t {n} " ++ " / ".intercalate (family.map fun t => " ".intercalate (t.digits :: (t.type :: t.constructors).map toString))
  | .member i => s!"m {i}"

/-- The rows that a row is made of, from left to right. -/
def Row.parts : Row → List Nat
  | .app a b | .lam a b | .all a b => [a, b]
  | .set a b c => [a, b, c]
  | .field _ _ x => [x]
  | .types _ family => family.flatMap fun t => t.type :: t.constructors
  | _ => []

/-- The name that a row mentions. -/
def Row.name? : Row → Option String
  | .const name _ | .field name _ _ => some name
  | _ => none

/-- A table is UTF-8, and every line ends with a line feed. The first line is the head. -/
def lines (most : Nat) (b : Bytes) : Option (String × List String) := do
  guard (b.length ≤ most)
  let text ← String.fromUTF8? ⟨b.toArray⟩
  let (head :: rows) := text.splitOn "\n" | none
  guard (rows.getLast? = some "")
  return (head, rows.dropLast)

/-- At least one row, and each one uses only rows before it. -/
def readRows (most : Nat) (rows : List String) : Option (Array Row) := do
  guard (1 ≤ rows.length && rows.length ≤ most)
  let rows ← rows.mapM Row.read
  guard (rows.zipIdx.all fun (row, i) => row.parts.all (· < i))
  return rows.toArray

/-! ## The one spelling of a term -/

/-- What has been written, and where each row of the first table went. -/
structure Writing where
  rows : Array Row := #[]
  known : Std.HashMap Row Nat := {}
  place : Std.HashMap Nat Nat := {}

abbrev Write := StateT Writing Option

/-- Write this row, or take the one that is there already. -/
def put (row : Row) : Write Nat := do
  if let some i := (← get).known[row]? then return i
  modifyGet fun w => (w.rows.size, { w with rows := w.rows.push row, known := w.known.insert row w.rows.size })

/-- The same row with its parts written before it, from left to right. -/
def Row.after (write : Nat → Write Nat) : Row → Write Row
  | .app f x => return .app (← write f) (← write x)
  | .lam t b => return .lam (← write t) (← write b)
  | .all t b => return .all (← write t) (← write b)
  | .set t v b => return .set (← write t) (← write v) (← write b)
  | .field name i x => return .field name i (← write x)
  | .types n family => return .types n (← family.mapM fun t =>
      return { t with type := ← write t.type, constructors := ← t.constructors.mapM write })
  | row => return row

/-- Write the term of row `i` of a table, and return its new number. `call` can give a constant another row. No term is
deeper than the table is long, so `depth` can be its length. -/
def write (table : Array Row) (call : Row → Row := id) : (depth : Nat) → (i : Nat) → Write Nat
  | 0, _ => failure
  | depth + 1, i => do
    if let some new := (← get).place[i]? then return new
    let row ← match ← table[i]? with
      | .types _ family => return ← put (.const (← family.head?).name [])  -- as a term it stands for its first type
      | row => row.after (write table call depth)
    let new ← put (call row)
    modify fun w => { w with place := w.place.insert i new }
    return new

/-- The rows of a table that declare types. -/
def typeRows (table : Array Row) : List Nat :=
  (List.range table.size).filter fun i => table[i]? matches some (.types ..)

/-- The one table of a rule: first the types that it brings in their order, each after its parts, and then the term. Its
last row is new. So no row is there twice, and none is there that nothing uses. -/
def oneTable (table : Array Row) (last : Nat) : Option (Array Row) := do
  let all : Write Unit := do
    for i in typeRows table do
      discard <| put (← (← table[i]?).after (write table id table.size))
    let before := (← get).rows.size
    guard (before ≤ (← write table id table.size last))
  return (← all.run {}).2.rows

/-! ## The name of a type is its shape -/

/-- How many arguments the type in this row takes. -/
def arrows (table : Array Row) : (depth : Nat) → (i : Nat) → Nat
  | 0, _ => 0
  | depth + 1, i => match table[i]? with
    | some (.all _ body) => 1 + arrows table depth body
    | _ => 0

/-- Everything that types mean which are defined together: their parameters, the rows of all their terms in one table, and
for each type the number of its indices, its row and those of its constructors. No name that the author chose is in it,
and a type that refers to one of them has the row `m`. The last line says which of the types is named. -/
def shape (table : Array Row) (parameters : Nat) (family : List Brought) (which : Nat) : Option String := do
  let call : Row → Row := fun
    | .const name [] => (family.findIdx? (·.name = name)).elim (.const name []) .member
    | row => row
  let all : Write (List String) := family.mapM fun t => do
    let rows ← (t.type :: t.constructors).mapM (write table call table.size)
    let indices := arrows table table.size t.type - parameters
    return " ".intercalate ((indices :: rows).map toString)
  let (ends, written) ← all.run {}
  let first := s!"type-v1 {parameters} {family.length}"
  return String.join ((first :: written.rows.toList.map Row.text ++ ends ++ [toString which]).map (· ++ "\n"))

/-- Every type is called by the SHA-256 of its shape. -/
def isNamedByShape (table : Array Row) : Row → Bool
  | .types parameters family => family.zipIdx.all fun (t, which) =>
      (shape table parameters family which).any fun text => hex (sha256 (utf8 text)) = t.digits
  | _ => true

/-- `Rule.t` and 64 digits, if the name is that of a type by its shape or lies under one. -/
def shapeName? (name : String) : Option String := do
  let "Rule" :: type :: _ := name.splitOn "." | none
  guard (type.startsWith "t" && isDigits (type.drop 1).toString)
  return "Rule." ++ type

/-- The shape names that the terms of these rows mention. -/
def shapesIn (table : Array Row) (rows : List Nat) : List String :=
  let reached := (List.range table.size).foldr (init := Std.HashSet.ofList rows) fun i reached =>
    if reached.contains i then (((table[i]?).map Row.parts).getD []).foldl (·.insert ·) reached else reached
  (reached.toList.filterMap fun i => (table[i]?).bind (·.name?) |>.bind shapeName?).eraseDups

/-- A rule brings every type that it mentions, before it uses it, and it uses every type that it brings. -/
def bringsWhatItUses (table : Array Row) : Bool :=
  let brought := (typeRows table).map fun i => match table[i]? with
    | some (.types _ family) => (family.map (·.name), shapesIn table (family.flatMap fun t => t.type :: t.constructors))
    | _ => ([], [])
  let steps := brought ++ [([], shapesIn table [table.size - 1])]
  let names := steps.flatMap (·.1)
  names.eraseDups.length = names.length && (List.range steps.length).all fun k =>
    let there := (steps.take (k + 1)).flatMap (·.1)
    let later := (steps.drop (k + 1)).flatMap (·.2)
    ((steps[k]?).any fun (own, uses) => uses.all there.contains && (own.isEmpty || own.any later.contains))

end Ethotype
