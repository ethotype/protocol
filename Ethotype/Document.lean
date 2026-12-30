import Ethotype.Blocks
import Ethotype.Model

/-! # The document of a publisher

Whoever publishes rules or proofs has one document, and the domain names its CID. `isDocument` says for any bytes whether
they are a document, and `isPage` whether they are a page of older proofs. -/
namespace Ethotype

/-! ## What a field can hold -/

/-- Control characters, spaces that are not the usual one, and what nobody sees. -/
def hidden : List (Nat × Nat) := [
  (0, 0x1f), (0x7f, 0xa0), (0xad, 0xad), (0x600, 0x605), (0x61c, 0x61c), (0x6dd, 0x6dd), (0x70f, 0x70f),
  (0x890, 0x891), (0x8e2, 0x8e2), (0x1680, 0x1680), (0x180e, 0x180e), (0x2000, 0x200f), (0x2028, 0x202f),
  (0x205f, 0x2064), (0x2066, 0x206f), (0x3000, 0x3000), (0xe000, 0xf8ff), (0xfeff, 0xfeff), (0xfff9, 0xfffb),
  (0x110bd, 0x110bd), (0x110cd, 0x110cd), (0x13430, 0x1343f), (0x1bca0, 0x1bca3), (0x1d173, 0x1d17a),
  (0xe0001, 0xe0001), (0xe0020, 0xe007f), (0xf0000, 0xffffd), (0x100000, 0x10fffd)]

/-- One line of text for people. -/
def line (most : Nat) : Value → Bool :=
  text (made 1 most fun c => hidden.all fun (first, last) => c.toNat < first || last < c.toNat)

/-- A program and its version, such as `lean:4.37.1`. -/
def isProgram (s : String) : Bool :=
  match s.splitOn ":" with
  | [program, version] => made 1 16 lower program && isVersion version
  | _ => false

/-- A number that is not 0. -/
def isCount (s : String) : Bool := made 1 32 digit s && !s.startsWith "0"

/-- A chain as in CAIP-2. -/
def isChain (s : String) : Bool :=
  match s.splitOn ":" with
  | [space, chain] =>
    made 3 8 (fun c => lower c || digit c || c = '-') space
      && made 1 32 (fun c => lower c || upper c || digit c || c = '-' || c = '_') chain
      && (space ≠ "eip155" || isCount chain)
  | _ => false

def isFork (s : String) : Bool := made 1 32 (fun c => digit c || lower c || c = '.' || c = '-') s

/-- The fork ID of EIP-2124. -/
def isEthereumFork (s : String) : Bool :=
  s.length = 10 && s.startsWith "0x" && (s.toList.drop 2).all fun c => digit c || ('a' ≤ c && c ≤ 'f')

/-- An HTTPS address without a path, with a port or without one. -/
def isAddress (s : String) : Bool :=
  s.length ≤ 255 && s.startsWith "https://" &&
    let host := made 1 255 fun c => lower c || digit c || c = '.' || c = '-'
    match (s.toList.drop 8 |> String.ofList).splitOn ":" with
    | [name] => host name
    | [name, port] => host name && isCount port && (port.toNat?.any (· ≤ 65535))
    | _ => false

/-! ## Lists of rows -/

abbrev Entry := List (String × Value)

def get (row : Entry) (key : String) : Option Value := row.lookup key

structure Field where
  key : String
  good : Value → Bool
  needed : Bool := true

def Field.accepts (f : Field) (row : Entry) : Bool :=
  match get row f.key with
  | some v => f.good v
  | none => !f.needed

/-- A field for the order of rows. What is missing comes first. -/
def sortKey : Option Value → Bytes
  | some (.text s) => utf8 s
  | some (.link b) | some (.bytes b) => b
  | some (.number n) => spread 8 n
  | _ => []

/-- A list of the document: the fields of a row, those that give the order, and what else has to be true. -/
structure Listing where
  fields : List Field
  sorted : List String
  row : Entry → Bool := fun _ => true
  rows : List Entry → Bool := fun _ => true

def Listing.accepts (t : Listing) (v : Value) : Bool := Option.isSome do
  let .list items := v | failure
  guard (1 ≤ items.length && items.length ≤ 8192)
  let rows ← items.mapM fun | .map entries => some entries | _ => none
  guard (rows.all fun row => t.fields.all (·.accepts row) && t.row row)
  let before (a b : Entry) : Bool := (t.sorted.foldl (init := Ordering.eq) fun first key =>
    first.then (order (sortKey (get a key)) (sortKey (get b key)))) == .lt
  guard (increasing before rows)
  guard (t.rows rows)

/-- What an author asks of a contract, by name. -/
def rules : Listing where
  fields := [⟨"name", text isName, true⟩, ⟨"rule", link dag, true⟩, ⟨"model", link dag, true⟩,
    ⟨"summary", line 160, false⟩, ⟨"fail", line 160, false⟩, ⟨"details", line 1200, false⟩, ⟨"names", link raw, false⟩]
  sorted := ["name"]

/-- What no longer counts, and what came after it. -/
def replaced : Listing where
  fields := [⟨"old", text fun s => isId s || isProgram s, true⟩, ⟨"by", link dag, false⟩,
    ⟨"kind", text fun s => isName s && s.length ≤ 32, true⟩, ⟨"reason", line 160, true⟩]
  sorted := ["old"]
  row r := (get r "by").isNone || (get r "old").any (text isId)  -- a program has no successor here

/-- Which model describes a chain from a time on. -/
def places : Listing where
  fields := [⟨"chain", text isChain, true⟩, ⟨"from", fun | .number n => n < 253402300800 | _ => false, true⟩,
    ⟨"fork", text isFork, false⟩, ⟨"model", link dag, false⟩, ⟨"reason", line 160, false⟩]
  sorted := ["chain", "from", "model"]
  row r := !(get r "chain").any (text (·.startsWith "eip155:")) || (get r "fork").all (text isEthereumFork)
  rows rs := (rs.zip (rs.drop 1)).all fun (a, b) =>  -- one time has one fork
    let of (key : String) (r : Entry) := sortKey (get r key)
    of "chain" a ≠ of "chain" b || of "from" a ≠ of "from" b || of "fork" a = of "fork" b

/-- What a publisher calls a model, what the model describes and what it leaves out. Each publisher speaks for itself
here, and a document has one row for a model, so it cannot say two things about it. No row uses the name that
every reader has for the model without parts: nobody can dress a machine as the code alone. -/
def models : Listing where
  fields := [⟨"model", link dag, true⟩, ⟨"name", text isName, true⟩, ⟨"summary", line 160, false⟩,
    ⟨"gaps", line 160, false⟩, ⟨"details", line 1200, false⟩]
  sorted := ["model"]
  row r := match get r "name" with  -- the name of the model without parts is the readers' own
    | some (.text name) => name != bareName
    | _ => true

/-- Where a proof is. What came out of a check is not here. -/
def proofs : Listing where
  fields := [⟨"rule", link dag, true⟩, ⟨"contract", fun | .bytes b => b.length = 32 | _ => false, true⟩,
    ⟨"proof", link raw, true⟩, ⟨"library", link dag, false⟩, ⟨"code", link raw, false⟩]
  sorted := ["rule", "contract", "proof"]
  row r := (get r "code").all fun code => (sortKey code).drop 4 = sortKey (get r "contract")
  rows rs := (rs.zip (rs.drop 4)).all fun (a, b) =>  -- at most four for one question
    let question (r : Entry) := (sortKey (get r "rule"), sortKey (get r "contract"))
    question a ≠ question b

/-- A list of at most `most` things that are no rows. -/
def listOf (most : Nat) (good : Value → Bool) (once : Bool) : Value → Bool
  | .list items => 1 ≤ items.length && items.length ≤ most && items.all good
      && (!once || (items.map (sortKey ∘ some)).eraseDups.length = items.length)
  | _ => false

/-! ## The document -/

/-- Every key but `format` is optional, and a key that is not here is ignored. -/
def keys : List (String × (Value → Bool)) := [
  ("rules", rules.accepts), ("replaced", replaced.accepts), ("places", places.accepts), ("models", models.accepts),
  ("proofs", proofs.accepts),
  ("older", listOf 16 (link dag) true), ("indexers", listOf 8 (text isAddress) true),
  ("blocks", listOf 8192 (fun | .bytes b => !b.isEmpty | _ => false) false)]

def hasFormat (format : String) (doc : Entry) : Bool := (get doc "format").any (text (· == format))

def isDocument (b : Bytes) : Bool :=
  b.length ≤ limit && match decode b with
    | some (.map doc) => hasFormat documentFormat doc && keys.all fun (key, good) => (get doc key).all good
    | _ => false

def isPage (b : Bytes) : Bool :=
  b.length ≤ limit && match decode b with
    | some (.map page) => hasFormat pageFormat page && (get page "proofs").any proofs.accepts
    | _ => false

end Ethotype
