/-! # Blocks

Everything that Ethotype publishes is a block: a string of 1 to 1,048,576 bytes that is named by its CID. This file has
what all of them share: the names of the formats, SHA-256, CIDs, and the values in a block that links others. -/
namespace Ethotype

/-! ## The names of the formats

A block says in its first words which format it has. A change to a format gets a new number here. -/

def documentFormat := "ethotype-document-v1"
def pageFormat := "ethotype-page-v1"
def ruleFormat := "ethotype-rule-v1"
def proofFormat := "ethotype-proof-v1"
def namesFormat := "ethotype-names-v1"
/-- How the text of a model or a library is written, cut and compressed. -/
def textFormat := "ethotype-ndjson-zlib-v1"

/-- The most bytes of a block. -/
def limit := 1048576

abbrev Bytes := List UInt8

/-! ## SHA-256, as in FIPS 180-4 -/

/-- The largest number below 2^40 whose `k`-th power is at most `n`. -/
def root (k n : Nat) : Nat := (List.range 40).foldr (fun i r => if (r + 2 ^ i) ^ k ≤ n then r + 2 ^ i else r) 0

def primes : List Nat := (List.range 312).filter fun n => 2 ≤ n && (List.range n).all fun d => d < 2 || n % d ≠ 0

/-- The first 32 bits behind the point of the cube roots of the first 64 primes, and of the square roots of the first 8. -/
def roundWords : Array UInt32 := (primes.map fun p => (root 3 (p * 2 ^ 96)).toUInt32).toArray
def startWords : Array UInt32 := ((primes.take 8).map fun p => (root 2 (p * 2 ^ 64)).toUInt32).toArray

def turn (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- One step for 64 bytes from the place `at` on. -/
def sha256Step (message : Array UInt8) (h : Array UInt32) (start : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := #[]
  for t in [0:16] do
    w := w.push ((List.range 4).foldl (fun x i => x <<< 8 ||| message[start + 4 * t + i]!.toUInt32) 0)
  for t in [16:64] do
    let (x, y) := (w[t - 15]!, w[t - 2]!)
    w := w.push (w[t - 16]! + (turn x 7 ^^^ turn x 18 ^^^ x >>> 3) + w[t - 7]! + (turn y 17 ^^^ turn y 19 ^^^ y >>> 10))
  let mut v := h
  for t in [0:64] do
    let (a, b, c, e, f, g) := (v[0]!, v[1]!, v[2]!, v[4]!, v[5]!, v[6]!)
    let x := v[7]! + (turn e 6 ^^^ turn e 11 ^^^ turn e 25) + (e &&& f ^^^ ~~~e &&& g) + roundWords[t]! + w[t]!
    let y := (turn a 2 ^^^ turn a 13 ^^^ turn a 22) + (a &&& b ^^^ a &&& c ^^^ b &&& c)
    v := #[x + y, a, b, c, v[3]! + x, e, f, g]
  return (h.zip v).map fun (x, y) => x + y

/-- A number in so many bytes, the highest first. -/
def spread (size n : Nat) : Bytes := (List.range size).reverse.map fun i => (n / 256 ^ i % 256).toUInt8

def sha256 (b : Bytes) : Bytes :=
  let zeros := (119 - b.length % 64) % 64
  let message := (b ++ 0x80 :: List.replicate zeros 0 ++ spread 8 (8 * b.length)).toArray
  let h := (List.range (message.size / 64)).foldl (fun h i => sha256Step message h (64 * i)) startWords
  h.toList.flatMap fun x => spread 4 x.toNat

def hex (b : Bytes) : String :=
  String.ofList (b.flatMap fun x => [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)])

/-- Bytes as a number, the highest first. -/
def big (b : Bytes) : Nat := b.foldl (fun n x => n * 256 + x.toNat) 0

/-! ## CIDs

Every CID here is one of version 1 with SHA-256. Its codec is raw or DAG-CBOR. -/

def raw : UInt8 := 0x55
def dag : UInt8 := 0x71

def cid (codec : UInt8) (block : Bytes) : Bytes := [1, codec, 0x12, 0x20] ++ sha256 block

def base32 := "abcdefghijklmnopqrstuvwxyz234567".toList

/-- The one spelling of a CID in text: `b`, and 58 characters for its 288 bits and two bits that are 0. -/
def cidText (cid : Bytes) : String :=
  String.ofList ('b' :: (List.range 58).reverse.map fun i => base32.getD (big cid * 4 / 32 ^ i % 32) ' ')

/-! ## Values: DAG-CBOR in its only spelling -/

inductive Value where
  | number (n : Nat)
  | bytes (b : Bytes)
  | text (s : String)
  | link (cid : Bytes)
  | list (items : List Value)
  | map (entries : List (String × Value))
  | other  -- a negative number, a fraction, true, false or null. No known key has one of these

abbrev Read := StateT Bytes Option

def byte : Read Nat := fun
  | [] => none
  | b :: rest => some (b.toNat, rest)

def take (n : Nat) : Read Bytes := fun s =>
  let front := s.take n
  if front.length = n then some (front, s.drop n) else none

def many (item : Read α) : Nat → Read (List α)
  | 0 => pure []
  | n + 1 => do return (← item) :: (← many item n)

/-- The number that follows from the low five bits of a head. It takes as few bytes as possible. -/
def count (low : Nat) : Read Nat := do
  if low < 24 then return low
  guard (low ≤ 27)
  let size := 2 ^ (low - 24)
  let n := big (← take size)
  guard (n ≥ if size = 1 then 24 else 256 ^ (size / 2))
  return n

/-- A number of a CID, seven bits in each byte, the lowest first, in at most nine bytes and no more than needed. -/
def varint : (most : Nat) → Bytes → Option (Nat × Bytes)
  | 0, _ | _, [] => none
  | most + 1, b :: rest => do
    if b < 128 then return (b.toNat, rest)
    let (n, rest) ← varint most rest
    guard (n ≠ 0)
    return (b.toNat - 128 + 128 * n, rest)

/-- An unknown key can link anything: any codec and any hash, or a CID of version 0. -/
def isAnyCid (b : Bytes) : Bool :=
  let one := do
    let (version, b) ← varint 9 b
    guard (version = 1)
    let (_codec, b) ← varint 9 b
    let (_hash, b) ← varint 9 b
    let (size, b) ← varint 9 b
    guard (size = b.length)
  one.isSome || (b.length = 34 && b.take 2 = [0x12, 0x20])

/-- Smaller at the first difference, or shorter if there is none. -/
def order : Bytes → Bytes → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs => (compare a b).then (order as bs)

def utf8 (s : String) : Bytes := s.toUTF8.toList

/-- Every item comes before the next one, so no two are the same. -/
def increasing (before : α → α → Bool) (items : List α) : Bool :=
  (items.zip (items.drop 1)).all fun (a, b) => before a b

/-- Shorter keys come first. -/
def keyBefore (a b : String) : Bool :=
  ((compare (utf8 a).length (utf8 b).length).then (order (utf8 a) (utf8 b))) == .lt

/-- The next value. `levels` is how many more may lie inside each other. -/
def value : (levels : Nat) → Read Value
  | 0 => failure
  | levels + 1 => do
    let head ← byte
    if head = 0xfb then
      guard (big (← take 8) / 2 ^ 52 % 2048 ≠ 2047)  -- neither infinite nor NaN
      return .other
    if head = 0xf4 || head = 0xf5 || head = 0xf6 then return .other
    let n ← count (head % 32)
    match head / 32 with
    | 0 => return .number n
    | 1 => return .other
    | 2 => return .bytes (← take n)
    | 3 => return .text (← String.fromUTF8? ⟨(← take n).toArray⟩)
    | 4 => return .list (← many (value levels) n)
    | 5 =>
      let entry : Read (String × Value) := do
        let .text key ← value levels | failure
        return (key, ← value levels)
      let entries ← many entry n
      guard (increasing (fun a b => keyBefore a.1 b.1) entries)
      return .map entries
    | 6 =>
      guard (n = 42)
      let inner ← byte
      guard (inner / 32 = 2)
      let 0 :: cid ← take (← count (inner % 32)) | failure
      guard (isAnyCid cid)
      return .link cid
    | _ => failure

/-- The document is level 0 and level 16 is the last one. Nothing follows the value. -/
def decode (b : Bytes) : Option Value := do
  let (v, []) ← value 17 b | failure
  return v

/-! ## What a field can hold -/

/-- A link to a block with this codec: CID version 1 with SHA-256. -/
def link (codec : UInt8) : Value → Bool
  | .link cid => cid.take 4 = [1, codec, 0x12, 0x20]
  | _ => false

def text (good : String → Bool) : Value → Bool
  | .text s => good s
  | _ => false

def digit (c : Char) := '0' ≤ c && c ≤ '9'
def lower (c : Char) := 'a' ≤ c && c ≤ 'z'
def upper (c : Char) := 'A' ≤ c && c ≤ 'Z'

/-- Only these characters, at least `least` and at most `most` of them. -/
def made (least most : Nat) (of : Char → Bool) (s : String) : Bool :=
  least ≤ s.length && s.length ≤ most && s.toList.all of

/-- The ID of a block in its 59 characters. The last one has two bits that are 0. -/
def isIdOf (start s : String) : Bool :=
  s.length = 59 && s.startsWith start && s.toList.all base32.contains
    && (s.toList.getLast?.any fun c => base32.idxOf c % 4 = 0)

def isId := isIdOf "bafyrei"

/-- Words of small letters and digits with a hyphen between them, a letter first, and not the ID of a block. -/
def isName (s : String) : Bool :=
  s.length ≤ 63 && s.toList.head?.any lower && (s.splitOn "-").all (made 1 63 fun c => lower c || digit c)
    && !isId s && !isIdOf "bafkrei" s

/-- A version, such as `4.37.1`. -/
def isVersion (s : String) : Bool := made 1 64 (fun c => digit c || lower c || c = '.' || c = '-') s

/-- A number in text is decimal, without a sign and without zeros before it. -/
def number? (s : String) : Option Nat := do
  guard (made 1 1300 digit s && (s = "0" || !s.startsWith "0"))
  s.toNat?

end Ethotype
