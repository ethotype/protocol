import Lean.Environment
import Lean.Data.Json
import Ethotype.Model
import Ethotype.Statement

/-! # The text of a model or a library

Each line is a JSON object, as lean4export writes it. It declares a name, a universe level, a term or a constant. The kernel of
Lean checks every constant, on top of everything that the text rests on. -/
namespace Ethotype
open Lean (Name Level Expr Json Declaration ConstantInfo)

abbrev Env := Lean.Kernel.Environment

/-- Whether the kernel accepts a declaration. It gets the most steps here. How many a checker has is no part of the format. -/
def add (env : Env) (declaration : Declaration) : Option Env :=
  (env.addDeclCore 0 8192 declaration none).toOption

/-- What the lines before have given. A number stands for what the last one gave it. -/
structure Known where
  names : Std.HashMap Nat Name := .ofList [(0, .anonymous)]
  levels : Std.HashMap Nat Level := .ofList [(0, .zero)]
  terms : Std.HashMap Nat Expr := {}
  /-- The constants that the terms name. -/
  used : Std.HashSet Name := {}

/-- What a line declares. -/
inductive Line where
  | constant (declaration : Declaration)
  /-- Types that are defined together, and the recursors that the text lists for them. -/
  | types (levels : List Name) (parameters : Nat) (types : List Lean.InductiveType) (recursors : List (Name × Expr))

/-- No part of a name has a control character or a line separator. Lean takes such a name between `«` and `»`, and whoever
prints it would print a line that the author of the text made up. -/
def isPrinted (part : String) : Bool :=
  part.toList.all fun c => !(c.val < 0x20 || (0x7F ≤ c.val && c.val ≤ 0x9F) || c.val == 0x2028 || c.val == 0x2029)

#guard isPrinted "term_∘_" && !isPrinted "n\nNotice" && !isPrinted "a\u2028b" && !isPrinted "tab\there"

namespace Known
variable (k : Known)

def nat (j : Json) (key : String) : Option Nat := (j.getObjValAs? Nat key).toOption
def value (j : Json) (key : String) : Option Json := (j.getObjVal? key).toOption
def text (j : Json) (key : String) : Option String := (j.getObjValAs? String key).toOption
def list (j : Json) (key : String) : Option (List Json) := do return (← (← value j key).getArr?.toOption).toList

def name (j : Json) (key : String) : Option Name := do k.names[← nat j key]?
def term (j : Json) (key : String) : Option Expr := do k.terms[← nat j key]?
def names' (j : Json) (key : String) : Option (List Name) := do (← list j key).mapM fun n => do k.names[← n.getNat?.toOption]?
def levels' (j : Json) (key : String) : Option (List Level) := do (← list j key).mapM fun n => do k.levels[← n.getNat?.toOption]?

def readLevel (j : Json) : Option Level :=
  let two (key : String) (make : Level → Level → Level) := do
    let [a, b] ← k.levels' j key | none
    return make a b
  (do return .succ (← k.levels[← nat j "succ"]?)) <|> two "max" .max <|> two "imax" .imax <|> (do return .param (← k.name j "param"))

def readKind (j : Json) : Option Lean.BinderInfo := do
  [("default", .default), ("implicit", .implicit), ("strictImplicit", .strictImplicit), ("instImplicit", .instImplicit)].lookup (← text j "binderInfo")

def readTerm (j : Json) : Option Expr :=
  let binder (key : String) (make : Name → Expr → Expr → Lean.BinderInfo → Expr) := do
    let b ← value j key
    return make (← k.name b "name") (← k.term b "type") (← k.term b "body") (← readKind b)
  (do return .bvar (← nat j "bvar"))
    <|> (do return .sort (← k.levels[← nat j "sort"]?))
    <|> (do let c ← value j "const"; return .const (← k.name c "name") (← k.levels' c "us"))
    <|> (do let a ← value j "app"; return .app (← k.term a "fn") (← k.term a "arg"))
    <|> binder "lam" .lam <|> binder "forallE" .forallE
    <|> (do let l ← value j "letE"; return .letE (← k.name l "name") (← k.term l "type") (← k.term l "value") (← k.term l "body") false)
    <|> (do let p ← value j "proj"; return .proj (← k.name p "typeName") (← nat p "idx") (← k.term p "struct"))
    <|> (do return .lit (.natVal (← number? (← text j "natVal"))))
    <|> (do return .lit (.strVal (← text j "strVal")))

def readHint (j : Json) : Option Lean.ReducibilityHints :=
  match text j "hints" with
  | some "abbrev" => some .abbrev
  | some "opaque" => some .opaque
  | _ => do return .regular (← nat (← value j "hints") "regular").toUInt32

/-- Only definitions, theorems and types. No text has an axiom. -/
def readConstant (j : Json) : Option Line :=
  (do let d ← value j "def"
      guard (text d "safety" = some "safe")
      return .constant (.defnDecl { name := ← k.name d "name", levelParams := ← k.names' d "levelParams", type := ← k.term d "type"
                                    value := ← k.term d "value", hints := ← readHint d, safety := .safe }))
  <|> (do let t ← value j "thm"
          return .constant (.thmDecl { name := ← k.name t "name", levelParams := ← k.names' t "levelParams", type := ← k.term t "type"
                                       value := ← k.term t "value" }))
  <|> (do let i ← value j "inductive"
          let entry (j : Json) := do
            guard ((j.getObjValAs? Bool "isUnsafe").toOption = some false)
            return (← k.name j "name", ← k.term j "type")
          let types ← list i "types"
          let constructors ← (← list i "ctors").mapM entry
          let first ← types.head?
          let named ← types.mapM fun t => do
            let (name, type) ← entry t
            let of ← (← k.names' t "ctors").mapM fun c => return ⟨c, ← constructors.lookup c⟩
            return { name, type, ctors := of }
          guard ((named.map (·.ctors.length)).sum = constructors.length)
          return .types (← k.names' first "levelParams") (← nat first "numParams") named (← (← list i "recs").mapM entry))

/-- What is known after a line, and what it declares if it does not only give something a number. -/
def readLine (line : String) : Option (Known × Option Line) := do
  let j ← (Json.parse line).toOption
  if let some i := nat j "in" then
    let name ← (do let s ← value j "str"; return .str (← k.name s "pre") (← (text s "str").filter isPrinted))
      <|> (do let n ← value j "num"; return .num (← k.name n "pre") (← nat n "i"))
    return ({ k with names := k.names.insert i name }, none)
  if let some i := nat j "il" then
    let level ← k.readLevel j
    return ({ k with levels := k.levels.insert i level }, none)
  if let some i := nat j "ie" then
    let term ← k.readTerm j
    let k := { k with terms := k.terms.insert i term }
    match term with
    | .const n _ | .proj n _ _ => return ({ k with used := k.used.insert n }, none)
    | _ => return (k, none)
  let line ← k.readConstant j
  return (k, some line)

end Known

/-- The rows of a term, so that a type of a library can be compared with its shape. -/
partial def rowsOf (e : Expr) : Write Nat := do
  match e with
  | .app f x => put (.app (← rowsOf f) (← rowsOf x))
  | .lam _ t b _ => put (.lam (← rowsOf t) (← rowsOf b))
  | .forallE _ t b _ => put (.all (← rowsOf t) (← rowsOf b))
  | .letE _ t v b _ => put (.set (← rowsOf t) (← rowsOf v) (← rowsOf b))
  | .bvar i => put (.var i)
  | .const name levels => put (.const (name.toString false) (← levels.mapM (·.toNat)))
  | .proj name i x => put (.field (name.toString false) i (← rowsOf x))
  | .lit (.natVal n) => put (.number n)
  | .sort u => put (.sort (← u.toNat))
  | _ => failure

/-- Whether types have the names of their shapes, with the constructors `c0`, `c1` and so on. -/
def areNamedByShape (parameters : Nat) (types : List Lean.InductiveType) : Bool := Option.isSome do
  let all : Write (List Brought) := types.mapM fun t => do
    let name ← shapeName? (t.name.toString false)
    guard (t.name = leanName name && t.ctors.zipIdx.all fun (c, i) => c.name = .str t.name s!"c{i}")
    return { digits := (name.drop 6).toString, type := ← rowsOf t.type, constructors := ← t.ctors.mapM (rowsOf ·.type) }
  let (family, written) ← all.run {}
  guard (isNamedByShape written.rows (.types parameters family))

def isUnderShape (name : Name) : Bool := (shapeName? (name.toString false)).isSome

/-- One line on top of all lines before it. A name that is there already is never declared again. -/
def layerLine (library : Bool) (env : Env) : Line → Option Env
  | .constant declaration => do
    let names := declaration.getNames
    guard (names.all fun n => !n.isAnonymous && !isUnderShape n && (n.getRoot.toString false) ≠ "_ethotype")
    add env declaration
  | .types levels parameters types recursors => do
    let own := types.flatMap fun t => t.name :: t.ctors.map (·.name)
    guard (own.all fun n => !n.isAnonymous && (n.getRoot.toString false) ≠ "_ethotype")
    guard (own.all (!isUnderShape ·) || library && levels.isEmpty && areNamedByShape parameters types)
    let new ← add env (.inductDecl levels parameters types false)
    -- The text lists every recursor that the kernel derives, and no other one.
    let isDerived (n : Name) := (env.find? n).isNone && (new.find? n) matches some (.recInfo _)
    guard (recursors.all fun (n, type) => isDerived n && (new.find? n).any (·.type == type))
    let nested := (types.map (·.name)).flatMap fun n => .str n "rec" :: (List.range recursors.length).map fun i => .str n s!"rec_{i + 1}"
    guard (nested.all fun n => !isDerived n || (recursors.lookup n).isSome)
    guard ((recursors.map (·.1)).eraseDups.length = recursors.length)
    return new

/-- A model or a library on what it rests on. The text begins with the version of its format, and it declares something. -/
def layer (library : Bool) (env : Env) (text : List String) : Option Env := do
  let first :: rest := text | none
  let version ← (do Known.text (← Known.value (← Known.value (← (Json.parse first).toOption) "meta") "format") "version")
  guard (version = "3.1.0")
  let (known, new, count) ← rest.foldlM (init := (({} : Known), env, 0)) fun (known, env, count) line => do
    match ← known.readLine line with
    | (known, none) => return (known, env, count)
    | (known, some line) => return (known, ← layerLine library env line, count + 1)
  guard (0 < count && known.used.toList.all fun n => (new.find? n).isSome)
  return new

end Ethotype
