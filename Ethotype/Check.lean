import Ethotype.Text

/-! # When a proof is a proof

This is the whole meaning of the formats. A question is a rule, a contract with those that its `code:` inputs find, and
values. `answers` says what the proofs that somebody brings show about it. Whatever is missing or wrong gives `none`, and a
wallet reads that as UNKNOWN. -/
namespace Ethotype
open Lean (Name Expr Declaration mkConst mkApp mkApp2 mkApp3 mkAppN mkRawNatLit)

/-- A rule with its CID, the CID of its model, its inputs and its table. -/
structure Rule where
  id : Bytes
  model : Bytes
  inputs : List Input
  table : Array Row

def Rule.read (block table : Bytes) : Option Rule := do
  let (model, link) ← readRule block
  guard (link = cid raw table)
  let (inputs, rows) ← readRuleTable table
  return { id := cid dag block, model, inputs, table := rows }

/-- The slots of the `code:` inputs. Contract 0 is the contract itself, and contract i is found by the i-th of them. -/
def Rule.paths (r : Rule) : List (List Nat) :=
  [] :: r.inputs.filterMap fun | .code slots => some slots | _ => none

/-- One proof with what it is about: its rule, some contracts of the question, and the earlier proofs that show its premises. -/
structure Step where
  rule : Rule
  contracts : List Nat
  head : Head
  table : Array Row
  premises : List Nat

/-- A premise is about the contract that its place says and about those that its own inputs find from there. -/
def Rule.contractsFrom (parent child : Rule) (place : Nat) : Option (List Nat) := do
  let start ← parent.paths[place]?
  child.paths.mapM fun path => parent.paths.idxOf? (start ++ path)

/-- Whether the heads of the proofs fit the question and each other. Every proof but the last one is a premise. -/
def fitTogether (contracts : List Bytes) (steps : List Step) : Bool := Option.isSome do
  guard (1 ≤ steps.length && steps.length ≤ 32)
  let last ← steps.getLast?
  guard (last.contracts = List.range last.rule.paths.length && contracts.length = last.contracts.length)
  guard ((steps.map fun s => (s.rule.id, s.contracts)).eraseDups.length = steps.length)
  guard ((List.range (steps.length - 1)).all fun i => steps.any (·.premises.contains i))
  for (step, i) in steps.zipIdx do
    let first ← contracts[← step.contracts.head?]?
    guard (step.rule.model = last.rule.model && step.head.isAbout step.rule.id step.rule.inputs first)
    guard (step.premises.length = step.head.premises.length)
    for (premise, place) in step.head.premises.zip step.premises do
      guard (place < i)
      let shown ← steps[place]?
      guard (premise.rule = cidText shown.rule.id && shown.head.claim == .pass)
      guard (step.rule.contractsFrom shown.rule (← premise.contracts.head?) = some premise.contracts)
      guard ((← premise.contracts.mapM (step.contracts[·]?)) = shown.contracts)

/-- Add the types that a rule brings, if they are not there from another rule or from a library. -/
def bring (env : Env) (r : Rule) : Option Env := do
  let terms ← terms r.table none
  (typeRows r.table).foldlM (init := env) fun env i => do
    let .types parameters family ← r.table[i]? | none
    if (env.find? (leanName (← family.head?).name)).isSome then return env
    let types ← family.mapM fun t => do
      let name := leanName t.name
      let constructors ← t.constructors.zipIdx.mapM fun (c, k) => return ⟨.str name s!"c{k}", ← terms[c]?⟩
      return { name, type := ← terms[t.type]?, ctors := constructors }
    add env (.inductDecl [] parameters types false)

/-- Everything that these names rest on is there, and no axiom is under it but the three of Lean. -/
partial def isSound (env : Env) (names : List Name) (seen : Std.HashSet Name := {}) : Bool :=
  match names with
  | [] => true
  | name :: rest =>
    if seen.contains name then isSound env rest seen else
      match env.find? name with
      | none => false
      | some it => !it.isUnsafe && !it.isPartial && (!(it matches .axiomInfo _) || axioms.contains name)
          && isSound env (it.getUsedConstantsAsSet.toList ++ rest) (seen.insert name)

/-- The names that a table mentions are all there. -/
def isKnown (env : Env) (table : Array Row) : Bool :=
  table.all fun row => row.name?.all fun name => (env.find? (leanName name)).isSome

def define (env : Env) (name : String) (type value : Expr) : Option Env :=
  add env (.defnDecl { name := .str `_ethotype name, levelParams := [], type, value, hints := .abbrev, safety := .safe })

/-- A rule means something on its model alone: the kernel accepts its term under the type of its inputs. -/
def Rule.isStatement (r : Rule) (model : Env) : Bool := Option.isSome do
  let env ← bring model r
  guard (isKnown env r.table)
  let own := r.table.toList.flatMap fun
    | .types _ family => family.map (leanName ·.name)
    | _ => []
  let env ← define env "rule" (ruleType r.inputs) (← (← terms r.table none).back?)
  guard (isSound env (`_ethotype.rule :: own))

/-! ## The sealed box

On a model with parts, only names of the model read code. A rule there compares code and hands it to names of its model. It
uses none of the names that Lean itself has for bytes, so it cannot take the code apart beside the model. -/

/-- Whether a type ends in a sort after its arrows. A definition with such a type makes a type. -/
def makesType : Expr → Bool
  | .forallE _ _ body _ => makesType body
  | .sort _ => true
  | _ => false

/-- Whether a name stands for bytes: `ByteArray`, or a definition that makes a type out of it, such as
`abbrev Code := ByteArray`, or out of such a definition, and so on. What is found for a name is kept in `known`, so no
definition is read twice. -/
partial def findBytes (env : Env) (name : Name) (known : Std.HashMap Name Bool) : Bool × Std.HashMap Name Bool :=
  if name == `ByteArray then (true, known) else match known[name]?, env.find? name with
    | some found, _ => (found, known)
    | none, some (.defnInfo d) =>
      if !makesType d.type then (false, known) else
        -- A definition that is not safe can use itself, so it counts as read before its value is
        let (found, known) := d.value.getUsedConstants.foldl (init := (false, known.insert name false)) fun (found, known) used =>
          if found then (found, known) else findBytes env used known
        (found, known.insert name found)
    | none, _ => (false, known)

def isBytes (env : Env) (name : Name) : Bool := (findBytes env name {}).1

/-- Whether bytes are anywhere in the type of a name, under whatever name. -/
def hasBytes (env : Env) (name : Name) : Bool :=
  (env.find? name).any fun it => (it.type.getUsedConstants.foldl (init := (false, {})) fun (found, known) used =>
    if found then (found, known) else findBytes env used known).1

/-- Whether a name of `Init` or `Std` has `ByteArray` anywhere in its type. Such a name can take bytes apart, or make code
out of other data. `ByteArray` itself is only the type. `Eq` has no `ByteArray` in its type, so to compare stays free, and
an instance for `ByteArray` has it, so `==` and `if code = x` do not.

This is enough as long as Lean has no other name for the type through which bytes can be had. `underAnotherName` lists
what there is, and tests/aliases.txt pins it for the version of Lean in Model.lean. -/
def handlesBytes (lean : Env) (name : Name) : Bool :=
  name != `ByteArray && (lean.find? name).any fun it => (it.type.find? (·.isConstOf `ByteArray)).isSome

/-- Whether a name has bytes in its type only under another name. In `Init` and `Std` of the Lean in Model.lean these
are a few names that take a value apart which only a name with `ByteArray` in its type can make, so none of them opens
the box. Another version of Lean needs this looked at again. -/
def underAnotherName (lean : Env) (name : Name) : Bool := hasBytes lean name && !handlesBytes lean name && name != `ByteArray

/-- The names that a row uses. A field out of a structure is a use of its constructor: `String` is a structure over a
`ByteArray`, and a field of it gives the bytes without any name. -/
def Row.uses (env : Env) : Row → List Name
  | .const name _ => [leanName name]
  | .field name _ _ => match env.find? (leanName name) with
    | some (.inductInfo type) => type.ctors
    | _ => []
  | _ => []

/-- The names of Lean itself for bytes that a rule uses. The types that a rule brings are rows of its table, so their types
and those of their constructors are read like its term. -/
def Rule.opens (r : Rule) (lean : Env) : List Name :=
  (r.table.toList.flatMap (Row.uses lean)).eraseDups.filter (handlesBytes lean)

/-- A rule on a model with parts is sealed. This says nothing about the names of the model: one of them can hand out bytes,
and `Rule.hands` lists them. -/
def Rule.isSealed (r : Rule) (lean : Env) : Bool := (r.opens lean).isEmpty

/-- The name of field `i` of a structure, as the name of its constructor's argument says. -/
def fieldName? (env : Env) (type : Name) (i : Nat) : Option Name := do
  let .inductInfo t ← env.find? type | none
  let rec argument : Expr → Nat → Option Name
    | .forallE name _ _ _, 0 => some (type ++ name)
    | .forallE _ _ body _, k + 1 => argument body k
    | _, _ => none
  argument (← env.find? (← t.ctors.head?)).type (t.numParams + i)

/-- The names of the model through which a rule handles code: those that it uses and that have bytes in their type, also
where the model has a name of its own for `ByteArray`. A field counts by its own name, so a field that is no code is not listed. If the model has no name for it, the field counts
as the constructor. Whoever shows a rule shows these, because no reader can tell from a type what such a name does with the
bytes. -/
def Rule.hands (r : Rule) (lean model : Env) : List Name :=
  let used := r.table.toList.flatMap fun
    | .const name _ => [leanName name]
    | .field name i _ => match (fieldName? model (leanName name) i).filter (model.find? · |>.isSome) with
      | some field => [field]
      | none => Row.uses model (.field name i 0)
    | _ => []
  used.eraseDups.filter fun name => (lean.find? name).isNone && hasBytes model name

/-- Whether the kernel accepts a proof. `env` is the model with the libraries that the proof names. -/
def Step.isProof (s : Step) (env : Env) (contract : Bytes) (premises : List Rule) : Bool := Option.isSome do
  let env ← (s.rule :: premises).foldlM bring env
  guard (isKnown env s.table)
  let rows ← terms s.table (some (contractTerm contract))
  let test ← match s.head.test with
    | some i => some <$> rows[i]?
    | none => some none
  let env ← match test with
    | some test => define env "test" (testType s.rule.inputs) test
    | none => some env
  let premises ← premises.mapM fun p => do (← terms p.table none).back?
  let goal ← statement s.rule.inputs (← (← terms s.rule.table none).back?) contract s.head premises test
  let env ← add env (.thmDecl { name := `_ethotype.proof, levelParams := [], type := goal, value := ← rows.back? })
  guard (isSound env (`_ethotype.proof :: if test.isSome then [`_ethotype.test] else []))

inductive Answer where
  | pass
  | fail
  | unknown
deriving BEq, Repr

/-- Whether the kernel computes this for a test and values. -/
def computes (env : Env) (test : Expr) (values : List Nat) (result : Name) : Bool :=
  let (bool, result) := (mkConst `Bool, mkConst result)
  let goal := mkApp3 (mkConst `Eq [.succ .zero]) bool (mkAppN test (values.map mkRawNatLit).toArray) result
  let proof := mkApp2 (mkConst `Eq.refl [.succ .zero]) bool result
  (add env (.thmDecl { name := `_ethotype.value, levelParams := [], type := goal, value := proof })).isSome

/-- The answer for one row of values, if every step is a proof. A value of 2^256 or more has none. The claim `IF` says nothing
about values for which its test is false. -/
def Step.answer (last : Step) (env : Env) (contract : Bytes) (values : List Nat) : Answer :=
  if values.any (2 ^ 256 ≤ ·) then .unknown else match last.head.claim, last.head.test.bind fun i => (terms last.table (some (contractTerm contract))).bind (·[i]?) with
  | .pass, _ => .pass
  | .fail, _ => .fail
  | claim, some test =>
    if computes env test values `Bool.true then .pass
    else if claim == .iff && computes env test values `Bool.false then .fail
    else .unknown
  | _, none => .unknown

/-! ## From CIDs to an answer -/

/-- Where blocks come from, and how a zlib stream (RFC 1950) is unpacked. The block can come from anybody, because its CID
is computed. Nothing may follow the stream, and it is not empty. -/
structure Source where
  find : (cid : String) → Option Bytes
  unpack : Bytes → Option ByteArray

def Source.block (source : Source) (codec : UInt8) (id : String) : Option Bytes := do
  let b ← source.find id
  guard (1 ≤ b.length && b.length ≤ limit && cidText (cid codec b) = id)
  return b

/-- The lines of a text from its parts, if it is cut where it has to be. -/
def Source.text (source : Source) (most : Nat) (parts : List Bytes) : Option (List String) := do
  let parts ← parts.mapM fun p => do source.unpack (← source.block raw (cidText p))
  let text ← String.fromUTF8? (parts.foldl (· ++ ·) .empty)
  guard (text.utf8ByteSize ≤ most && text.endsWith "\n")
  let lines := (text.splitOn "\n").dropLast
  guard (cut (lines.map (·.utf8ByteSize + 1)) = some (parts.map (·.size)))
  return lines

/-- A model on `Init` and `Std` of its Lean. -/
def Source.model (source : Source) (lean : Env) (id : String) : Option Env := do
  let (version, parts) ← readModel (← source.block dag id)
  guard (version = leanVersion)
  if parts.isEmpty then return lean
  layer false lean (← source.text modelText parts)

/-- A library with everything under it, down to the model, and the CIDs of all these libraries. -/
def Source.library (source : Source) (model : String × Env) : (most : Nat) → (id : String) → Option (Env × List String)
  | 0, id => if id = model.1 then some (model.2, []) else none
  | most + 1, id => do
    if id = model.1 then return (model.2, [])
    let (base, parts) ← readLibrary (← source.block dag id)
    let (env, below) ← source.library model most (cidText base)
    return (← layer true env (← source.text (if below.isEmpty then modelText else upperText) parts), id :: below)

/-- A proof that somebody brings: the CIDs of its rule and of its block, the contracts of the question that it is about, and
the places of the proofs that show its premises. -/
structure Brings where
  rule : String
  proof : String
  contracts : List Nat
  premises : List Nat

/-- The answers to a question, one for each row of values. `lean` has the modules `Init` and `Std`, and nothing else. The
last proof is about the question, and its rule is the one that was asked about. -/
def answers (source : Source) (lean : Env) (contracts : List Bytes) (values : List (List Nat)) (brought : List Brings) :
    Option (List Answer) := do
  let steps ← brought.mapM fun b => do
    let block ← source.block dag b.rule
    let (_, table) ← readRule block
    let rule ← Rule.read block (← source.block raw (cidText table))
    let (head, rows) ← readProof (← source.unpack (← source.block raw b.proof)).toList
    return ({ rule, contracts := b.contracts, head, table := rows, premises := b.premises } : Step)
  guard (contracts.all (·.length ≤ 24576) && fitTogether contracts steps)
  let last ← steps.getLast?
  let count := (last.rule.inputs.filter (!·.isCode)).length
  guard (1 ≤ values.length && values.length ≤ 100 && values.all (·.length = count))
  let id := cidText last.rule.model
  let model ← source.model lean id
  let block ← source.block dag id
  let named := (steps.filterMap (·.head.library)).eraseDups
  let loaded ← named.mapM fun l => do
    guard (l ≠ id)
    return (l, ← source.library (id, model) libraries l)
  -- All libraries of a check are on one chain.
  guard (named.isEmpty || loaded.any fun (_, _, chain) => named.all chain.contains)
  let env (s : Step) := (s.head.library.bind fun l => loaded.lookup l).elim model (·.1)
  for step in steps do
    guard (step.rule.isStatement model && (isBare block || step.rule.isSealed lean))
    let premises ← step.premises.mapM fun i => return (← steps[i]?).rule
    guard (step.isProof (env step) (← contracts[← step.contracts.head?]?) premises)
  return values.map (last.answer (← bring (env last) last.rule) (← contracts.head?))

end Ethotype
