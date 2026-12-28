import Ethotype.Rule

/-! # Names for a rule

A table has no names for definitions, types and variables. A publisher can give them in a raw block, which only his
document links. It is a table of the same rule with names in it. **It is no part of the rule**: the names count only if the
table of the rule comes out when all of them are left out. -/
namespace Ethotype

/-- A part of a name to show. It is ASCII, so no name looks like another one because of a letter of another script. -/
def isPart (s : String) : Bool :=
  let letter (c : Char) := lower c || upper c || c = '_'
  s.toList.head?.any letter && s.toList.all fun c => letter c || digit c || c = '\'' || c = '!' || c = '?'

/-- The name of a variable or of a constructor. -/
def isShort (s : String) : Bool := isPart s && s.length ≤ 128

/-- The name of a definition or of a type. -/
def isShown (s : String) : Bool :=
  (s.splitOn ".").all isPart && s.length ≤ 128 && !s.startsWith "_" && (shapeName? s).isNone

/-- `-` gives no name. -/
def orNone (good : String → Bool) (s : String) : Bool := s = "-" || good s

/-- What has been read of a block of names. A definition is no row of its own: it stands for the row of its term. -/
structure Reading where
  /-- The table without names. -/
  rows : Array Row := #[]
  /-- For each row of the block its row in the table, the rows of the block that it uses, and the number of binders around
  it that it needs. -/
  lines : Array (Nat × List Nat × Nat) := #[]
  /-- The names of definitions, types and constructors, and those of variables. -/
  declared : List String := []
  variables : List String := []

/-- How many binders a row needs around it, if its parts need so many. -/
def needs (of : Nat → Nat) : Row → Nat
  | .var i => i + 1
  | .lam t b | .all t b => max (of t) (of b - 1)
  | .set t v b => max (max (of t) (of v)) (of b - 1)
  | row => (row.parts.map of).foldl max 0

/-- `NAME DIGITS TYPE CTOR ROW …`: the words of a type without its names, and the names that it gives. Only a type with a
name has constructors with one. -/
def readShown : List String → Option (List String × List String)
  | own :: digits :: type :: constructors => do
    guard (orNone isShown own)
    let rec pairs : List String → Option (List (String × String))
      | [] => some []
      | name :: row :: rest => return (name, row) :: (← pairs rest)
      | _ => none
    let constructors ← pairs constructors
    guard (constructors.all fun (name, _) => name = "-" || (own ≠ "-" && isShort name))
    let shown := if own = "-" then [] else own :: constructors.zipIdx.map fun ((name, _), k) =>
      own ++ "." ++ if name = "-" then s!"c{k}" else name
    return (digits :: type :: constructors.map (·.2), shown)
  | _ => none

/-- Take the names out of a line. What is left are the words of a row, or the row that a definition stands for. -/
def unname : List String → Option ((List String ⊕ String) × List String × List String)
  | ["l", x, t, b] => binder x ["l", t, b]
  | ["p", x, t, b] => binder x ["p", t, b]
  | ["d", x, t, v, b] => binder x ["d", t, v, b]
  | ["e", name, of] => do
    guard (isShown name)
    return (.inr of, [name], [])
  | "t" :: parameters :: family => do
    let family ← (family.splitOn "/").mapM readShown
    return (.inl ("t" :: parameters :: ["/"].intercalate (family.map (·.1))), family.flatMap (·.2), [])
  | "l" :: _ | "p" :: _ | "d" :: _ => none
  | words => some (.inl words, [], [])
where binder (x : String) (words : List String) := do
  guard (orNone isShort x)
  return (.inl words, [], [x].filter (· ≠ "-"))

def Reading.next (r : Reading) (line : String) : Option Reading := do
  guard (line.utf8ByteSize ≤ 1300)
  let (what, declared, variables) ← unname (line.splitOn " ")
  let r := { r with declared := r.declared ++ declared, variables := r.variables ++ variables }
  match what with
  | .inr of =>
    let of ← number? of
    let (row, _, needed) ← r.lines[of]?
    guard (needed = 0)  -- a definition stands by itself
    return { r with lines := r.lines.push (row, [of], 0) }
  | .inl words =>
    let row ← Row.read (" ".intercalate words)
    guard (row != .contract && row.parts.all (· < r.lines.size))
    let to (i : Nat) := ((r.lines[i]?).map (·.1)).getD 0
    let (new, _) ← (row.after fun i => pure (to i)).run {}
    let needed := needs (fun i => ((r.lines[i]?).map (·.2.2)).getD 0) row
    return { r with rows := r.rows.push new, lines := r.lines.push (r.rows.size, row.parts, needed) }

/-- The last line and the lines with types need every other one. -/
def Reading.isNeeded (r : Reading) : Bool :=
  let types := (List.range r.lines.size).filter fun i => (r.lines[i]?).any fun (row, _) => r.rows[row]? matches some (.types ..)
  let all := (List.range r.lines.size).foldr (init := Std.HashSet.ofList ((r.lines.size - 1) :: types)) fun i all =>
    if all.contains i then (((r.lines[i]?).map (·.2.1)).getD []).foldl (·.insert ·) all else all
  all.size = r.lines.size

/-- The table that is left without the names, if this is a block of names. Lean also declares everything in it on the model
of the rule, and refuses a name that is there already or that hides another one. -/
def readNames (b : Bytes) : Option (Array Row) := do
  let (head, rows) ← lines 262144 b
  guard (head = namesFormat && 1 ≤ rows.length && rows.length ≤ 4096)
  let read ← rows.foldlM Reading.next {}
  guard (read.isNeeded && read.declared.eraseDups.length = read.declared.length)
  let firsts := read.declared.map fun name => (name.splitOn ".").headD ""
  guard (read.variables.all (!firsts.contains ·))
  oneTable read.rows (← read.lines.back?).1

/-- Whether these are names for the rule with this table. -/
def fit (names rule : Bytes) : Bool := Option.isSome do
  let (_, table) ← readRuleTable rule
  guard ((← readNames names) == table)

end Ethotype
