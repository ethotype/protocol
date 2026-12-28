import Ethotype.Rule

/-! # Proofs

A proof is about one rule and one contract. Its block is a raw one, a table in one zlib stream (RFC 1950). The head says what the
proof is about, so that it can come from a stranger. It decides nothing: the statement is written from the rule and
the contract that somebody asks about. -/
namespace Ethotype

/-- What a proof shows about its rule. -/
inductive Claim where
  | pass  -- the contract has the property
  | fail  -- it does not have it
  | iff   -- it has it for exactly those values for which a test is true
  | «if»  -- it has it for all values for which a test is true
deriving BEq, Repr

def Claim.read : String → Option Claim
  | "PASS" => some .pass
  | "FAIL" => some .fail
  | "IFF" => some .iff
  | "IF" => some .if
  | _ => none

/-- Whether the claim has a test. It has one exactly if its rule has values as inputs. -/
def Claim.tests (c : Claim) : Bool := c == .iff || c == .if

/-- A rule that a proof takes as a fact, so somebody has to prove it as well. Its contracts are those of the proof by their
number: 0 is the contract itself, and the others are the `code:` inputs. -/
structure Premise where
  contracts : List Nat
  rule : String
deriving BEq, Repr

/-- `CONTRACTS:RULE` with commas between the contracts. -/
def Premise.read (word : String) : Option Premise := do
  let [contracts, rule] := word.splitOn ":" | none
  let contracts ← (contracts.splitOn ",").mapM (upTo 8)
  guard (contracts.eraseDups.length = contracts.length && isId rule)
  return { contracts, rule }

structure Head where
  claim : Claim
  rule : String
  /-- The number of bytes of the contract, and their SHA-256. -/
  size : Nat
  sha256 : String
  library : Option String
  /-- The row of the test. -/
  test : Option Nat
  premises : List Premise
deriving BEq, Repr

/-- `FORMAT CLAIM RULE SIZE SHA256 LIBRARY TEST PREMISE…`, with `-` for no library and for no test. -/
def Head.read (line : String) : Option Head := do
  let format :: claim :: rule :: size :: sha256 :: library :: test :: premises := line.splitOn " " | none
  guard (format = proofFormat && isId rule && isDigits sha256 && (library = "-" || isId library) && premises.length ≤ 8)
  let claim ← Claim.read claim
  guard (claim.tests = (test ≠ "-"))
  return {
    claim, rule, sha256
    size := ← upTo 24576 size
    library := if library = "-" then none else some library
    test := ← if test = "-" then some none else some <$> number? test
    premises := ← premises.mapM Premise.read }

/-- The table of a proof, unpacked. It can have any rows that make sense, because its CID means nothing beyond itself. -/
def readProof (b : Bytes) : Option (Head × Array Row) := do
  let (head, rows) ← lines limit b
  let head ← Head.read head
  let table ← readRows 65536 rows
  guard (table.all fun | .types .. | .member _ => false | _ => true)
  guard (head.test.all (· < table.size))
  return (head, table)

/-- Whether a proof is about this rule and this contract. -/
def Head.isAbout (head : Head) (rule : Bytes) (inputs : List Input) (contract : Bytes) : Bool :=
  let codes := (inputs.filter Input.isCode).length
  head.rule = cidText rule && head.size = contract.length && head.sha256 = hex (Ethotype.sha256 contract)
    && head.claim.tests = (codes < inputs.length)
    && head.premises.all fun premise => premise.contracts.all (· ≤ codes)

end Ethotype
