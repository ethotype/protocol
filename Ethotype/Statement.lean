import Lean.Expr
import Ethotype.Proof

/-! # What a proof has to prove

No proof says what it proves. Whoever checks it writes this statement from the rule and the contract that he asks about, and
the kernel of Lean decides whether the last row of the proof is a proof of it. -/
namespace Ethotype
open Lean (Expr mkConst mkApp mkApp2 mkApp3 mkAppN mkRawNatLit Level)

/-- The name of a constant in a row. -/
def leanName (s : String) : Lean.Name :=
  (s.splitOn ".").foldl (init := .anonymous) fun name part => match number? part with
    | some n => .num name n
    | none => .str name part

/-- The term of every row. `contract` is what the row `r` stands for. -/
def terms (table : Array Row) (contract : Option Expr) : Option (Array Expr) :=
  table.foldlM (init := #[]) fun terms row => do
    let term ← match row with
      | .app f x => return terms.push (.app (← terms[f]?) (← terms[x]?))
      | .lam t b => return terms.push (.lam .anonymous (← terms[t]?) (← terms[b]?) .default)
      | .all t b => return terms.push (.forallE .anonymous (← terms[t]?) (← terms[b]?) .default)
      | .set t v b => return terms.push (.letE .anonymous (← terms[t]?) (← terms[v]?) (← terms[b]?) false)
      | .var i => some (.bvar i)
      | .const name levels => some (mkConst (leanName name) (levels.map Level.ofNat))
      | .field name i x => return terms.push (.proj (leanName name) i (← terms[x]?))
      | .number n => some (mkRawNatLit n)
      | .sort u => some (.sort (.ofNat u))
      | .contract => contract
      | .types _ family => return terms.push (mkConst (leanName (← family.head?).name))
      | .member _ => none
    return terms.push term

/-- The bytes of a contract as a term: `ByteArray.mk [b₀, b₁, …].toArray`, with a literal for each byte. -/
def contractTerm (contract : Bytes) : Expr :=
  let byte := mkConst `UInt8
  let one (b : UInt8) := let n := mkRawNatLit b.toNat
    mkApp3 (mkConst `OfNat.ofNat [.zero]) byte n (mkApp (mkConst `UInt8.instOfNat) n)
  let list := contract.foldr (fun b rest => mkApp3 (mkConst `List.cons [.zero]) byte (one b) rest)
    (mkApp (mkConst `List.nil [.zero]) byte)
  mkApp (mkConst `ByteArray.mk) (mkApp2 (mkConst `List.toArray [.zero]) byte list)

/-- `∀ (x₁ … xₙ : type), body [x₁, …, xₙ]` -/
def forAll (kind : Lean.Name) (type : Expr) (n : Nat) (body : List Expr → Expr) : Expr :=
  let xs := (List.range n).map fun i => Expr.fvar ⟨.num kind i⟩
  xs.foldr (fun x body => .forallE .anonymous type (body.abstract #[x]) .default) (body xs)

def implies (a b : Expr) : Expr := .forallE .anonymous a b .default

/-- The type of a rule: the contract, then its `code:` inputs, then its values, and a proposition. -/
def ruleType (inputs : List Input) : Expr :=
  let codes := (inputs.filter Input.isCode).length
  forAll `code (mkConst `ByteArray) (1 + codes) fun _ =>
    forAll `value (mkConst `Nat) (inputs.length - codes) fun _ => .sort .zero

/-- The type of a test: the values, and true or false. -/
def testType (inputs : List Input) : Expr :=
  forAll `value (mkConst `Nat) (inputs.filter (!·.isCode)).length fun _ => mkConst `Bool

/-- What the claim says about a rule `R` with all its contracts, where `T` is the test and `x₁ … xₙ` are the values:

- `PASS`: `R`
- `FAIL`: `¬ R`
- `IFF`: `∀ x₁ … xₙ, R x₁ … xₙ ↔ T x₁ … xₙ = true`
- `IF`: `∀ x₁ … xₙ, T x₁ … xₙ = true → R x₁ … xₙ` -/
def claimed (claim : Claim) (rule : Expr) (test : Option Expr) (values : Nat) : Option Expr :=
  let forValues (body : Expr → Expr → Expr) : Option Expr := do
    let test ← test
    return forAll `value (mkConst `Nat) values fun xs =>
      body (mkAppN rule xs.toArray) (mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Bool) (mkAppN test xs.toArray) (mkConst `Bool.true))
  match claim with
  | .pass => some rule
  | .fail => some (mkApp (mkConst `Not) rule)
  | .iff => forValues fun holds accepted => mkApp2 (mkConst `Iff) holds accepted
  | .if => forValues fun holds accepted => implies accepted holds

/-- The statement: `∀ (c₁ … cₖ : ByteArray), P₁ → … → Pₘ → claimed (R contract c₁ … cₖ)`

`c₁ … cₖ` are the `code:` inputs of the rule. Each `P` is the rule of a premise for the contracts that the head names. -/
def statement (inputs : List Input) (rule : Expr) (contract : Bytes) (head : Head) (premises : List Expr) (test : Option Expr) :
    Option Expr := do
  guard (premises.length = head.premises.length)
  let codes := (inputs.filter Input.isCode).length
  let whole (c : List Expr) : Option Expr := do
    let contracts := contractTerm contract :: c
    let facts ← (premises.zip head.premises).mapM fun (rule, premise) =>
      return mkAppN rule (← premise.contracts.mapM (contracts[·]?)).toArray
    return facts.foldr implies (← claimed head.claim (mkAppN rule contracts.toArray) test (inputs.length - codes))
  guard (whole (List.replicate codes default)).isSome
  return forAll `code (mkConst `ByteArray) codes fun c => (whole c).getD default

/-- The axioms that a proof and everything under it may use. -/
def axioms : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]

end Ethotype
