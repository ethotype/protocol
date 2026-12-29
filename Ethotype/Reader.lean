import Ethotype.Check
import Ethotype.Standing

/-! # The reader

A wallet or a command line that asks a question. It settles the question first, then takes blocks and proofs from anybody:
IPFS, a gateway, an indexer, a folder. This file says what it answers. At the end it proves what those who deliver can and
cannot do. -/
namespace Ethotype

/-- What is settled before anybody is asked. The rule is named by its CID. The code of the contracts and the values come from
the chain, from a file or from the user. -/
structure Question where
  rule : String
  contracts : List Bytes
  values : List Nat

/-- What somebody delivers: blocks under CIDs, and proofs to try. Nobody vouches for either. -/
structure Delivery where
  find : (cid : String) → Option Bytes
  brought : List Brings

/-- What the reader has of its own: how a stream is unpacked, and `Init` and `Std` of its Lean. -/
structure Tools where
  unpack : Bytes → Option ByteArray
  lean : Env

/-- The verdict from one delivery. Its last proof has to be about the rule of the question. A proof that says nothing about
these values gives none, even if Lean accepts it. -/
def Question.attempt (q : Question) (own : Tools) (d : Delivery) : Option Answer := do
  guard (d.brought.getLast?.any (·.rule = q.rule))
  match ← answers ⟨d.find, own.unpack⟩ own.lean q.contracts [q.values] d.brought with
  | [.pass] => some .pass
  | [.fail] => some .fail
  | _ => none

/-- The first verdict that comes out of a delivery, or UNKNOWN. In which order a reader asks, and how it finds the proofs to
try, is its own choice. A proof that fails does not end the search. -/
def Question.verdict (q : Question) (own : Tools) (all : List Delivery) : Answer :=
  (all.findSome? (q.attempt own)).getD .unknown

/-- Whether the lists let a verdict about a contract at an address count. Each list that knows the model on this chain has to
agree. If the model says more than `Init` and `Std`, at least one has to know it. -/
def isPlaced (lists : List (List Entry)) (hasParts : Bool) (chain model : String) (time : Nat) (fork : Option String) : Bool :=
  isDescribed lists chain model time fork || !hasParts &&
    lists.all fun rows => !rows.any fun row => textOf row "chain" = some chain && textOf row "model" = some model

private def place (start : Nat) (model : Option String) : Entry :=
  [("chain", .text "eip155:1"), ("from", .number start)] ++ (model.map fun m => ("model", .text m)).toList
#guard isPlaced [[], []] false "eip155:1" "model" 5 none
#guard !isPlaced [[], []] true "eip155:1" "model" 5 none
#guard isPlaced [[place 0 (some "model")], []] false "eip155:1" "model" 5 none
#guard !isPlaced [[place 0 (some "model"), place 3 none], []] false "eip155:1" "model" 5 none
#guard isPlaced [[place 0 (some "another")], []] false "eip155:1" "model" 5 none

/-- What speaks for or against a verdict: the documents of the name that the rule was taken from and of ethotype.eth, as the
records of these names say. A rule that was named by its CID alone has no author here, and a document that was never read is
none. `hasParts` says whether the model says more than `Init` and `Std`, and `chain` is there for a contract at an address. -/
structure Notices where
  author : Option Bytes
  common : Option Bytes
  model : String
  hasParts : Bool
  programs : List String
  chain : Option (String × Nat × Option String)

/-- Whether a verdict counts now. -/
def Notices.allow (n : Notices) (rule : String) : Bool :=
  let rows (document : Option Bytes) (key : String) := (document.map (rowsIn · key)).getD []
  standing (rows n.author "replaced") (rows n.common "replaced") rule n.model n.programs != .wrong &&
    n.chain.all fun (chain, time, fork) =>
      isPlaced [rows n.author "places", rows n.common "places"] n.hasParts chain n.model time fork

/-- What the reader says. -/
def Question.read (q : Question) (own : Tools) (all : List Delivery) (n : Notices) : Answer :=
  if n.allow q.rule then q.verdict own all else .unknown

/-! ## What the network can do -/

/-- Two results do not contradict each other: if both are there, they are equal. -/
def Agree (x y : Option α) : Prop := ∀ a b, x = some a → y = some b → a = b

namespace Agree

theorem refl (x : Option α) : Agree x x := fun _ _ h g => Option.some.inj (h.symm.trans g)

theorem bind {x y : Option α} {f g : α → Option β} (h : Agree x y) (next : ∀ a, Agree (f a) (g a)) :
    Agree (x >>= f) (y >>= g) := by
  intro a b ha hb
  cases x with
  | none => simp at ha
  | some p => cases y with
    | none => simp at hb
    | some r =>
      cases h p r rfl rfl
      exact next p a b ha hb

theorem mapM {f g : α → Option β} (h : ∀ a, Agree (f a) (g a)) : (l : List α) → Agree (l.mapM f) (l.mapM g)
  | [] => by simpa using refl _
  | a :: l => by
    simp only [List.mapM_cons]
    exact bind (h a) fun _ => bind (mapM h l) fun _ => refl _

end Agree

/-- Two deliverers have no two different blocks under one CID. If they had, somebody has found a collision of SHA-256. -/
def OneBlockForEachCid (f g : String → Option Bytes) : Prop :=
  ∀ codec id a b, f id = some a → g id = some b → cidText (cid codec a) = id → cidText (cid codec b) = id → a = b

section
variable {f g : String → Option Bytes} (one : OneBlockForEachCid f g) (unpack : Bytes → Option ByteArray)
include one

theorem same_block (codec : UInt8) (id : String) :
    Agree (Source.block ⟨f, unpack⟩ codec id) (Source.block ⟨g, unpack⟩ codec id) := by
  intro a b ha hb
  simp only [Source.block, Option.bind_eq_bind, Option.bind_eq_some_iff, guard] at ha hb
  obtain ⟨a', fa, _, ca, ea⟩ := ha
  obtain ⟨b', gb, _, cb, eb⟩ := hb
  split at ca <;> simp at ca
  split at cb <;> simp at cb
  simp at ea eb
  subst ea eb
  rename_i h₁ h₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
  exact one codec id _ _ fa gb h₁.2 h₂.2

theorem same_text (most : Nat) (parts : List Bytes) :
    Agree (Source.text ⟨f, unpack⟩ most parts) (Source.text ⟨g, unpack⟩ most parts) := by
  unfold Source.text
  exact .bind (.mapM (fun p => .bind (same_block one unpack raw _) fun _ => .refl _) _) fun _ => .refl _

theorem same_model (lean : Env) (id : String) :
    Agree (Source.model ⟨f, unpack⟩ lean id) (Source.model ⟨g, unpack⟩ lean id) := by
  unfold Source.model
  refine .bind (same_block one unpack dag id) fun b => .bind (.refl _) fun (version, parts) => .bind (.refl _) fun _ => ?_
  split
  · exact .refl _
  · exact .bind (same_text one unpack _ _) fun _ => .refl _

theorem same_library (model : String × Env) : (most : Nat) → (id : String) →
    Agree (Source.library ⟨f, unpack⟩ model most id) (Source.library ⟨g, unpack⟩ model most id)
  | 0, _ => .refl _
  | most + 1, id => by
    unfold Source.library
    split
    · exact .refl _
    · refine .bind (same_block one unpack dag id) fun b => .bind (.refl _) fun (base, parts) =>
        .bind (same_library model most _) fun (env, below) => .bind (same_text one unpack _ _) fun _ => .refl _

/-- **Who delivers makes no difference.** The same proofs on the same question never get two different answers, wherever the
blocks came from. So a source can leave a check without an answer, and that is all that it can do. -/
theorem delivery_makes_no_difference (lean : Env) (contracts : List Bytes) (values : List (List Nat)) (brought : List Brings) :
    Agree (answers ⟨f, unpack⟩ lean contracts values brought) (answers ⟨g, unpack⟩ lean contracts values brought) := by
  unfold answers
  refine .bind (.mapM (fun b => ?_) _) fun steps => .bind (.refl _) fun _ => .bind (.refl _) fun last =>
    .bind (.refl _) fun _ => .bind (same_model one unpack _ _) fun model => .bind (same_block one unpack dag _) fun _ =>
    .bind (.mapM (fun l => ?_) _) fun _ => .refl _
  · exact .bind (same_block one unpack _ _) fun _ => .bind (.refl _) fun _ => .bind (same_block one unpack _ _) fun _ =>
      .bind (.refl _) fun _ => .bind (same_block one unpack _ _) fun _ => .refl _
  · exact .bind (.refl _) fun _ => .bind (same_library one unpack _ _ _) fun _ => .refl _
end

/-! ## What stands behind a verdict -/

theorem of_guard {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  unfold guard at h; split at h
  · assumption
  · simp at h

theorem of_forIn {l : List α} {f : α → PUnit → Option (ForInStep PUnit)} (go : ∀ a r, f a ⟨⟩ = some r → r = .yield ⟨⟩)
    (h : (forIn l PUnit.unit f).isSome) : ∀ a ∈ l, f a ⟨⟩ = some (.yield ⟨⟩) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons] at h
    cases hf : f a ⟨⟩ with
    | none => simp [hf] at h
    | some r =>
      cases go a r hf
      simp [hf] at h
      intro b hb
      cases hb with
      | head => exact hf
      | tail _ hb => exact ih h b hb

theorem getLast_of_mapM {f : α → Option β} : {l : List α} → {r : List β} → {b : β} → l.mapM f = some r → r.getLast? = some b →
    ∃ a, l.getLast? = some a ∧ f a = some b
  | [], r, b, h, hb => by simp at h; subst h; simp at hb
  | a :: l, r, b, h, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, rest, hr, rfl⟩ := h
    cases rest with
    | nil =>
      cases l with
      | nil => simp at hb; subst hb; exact ⟨a, rfl, hx⟩
      | cons c l => simp [Option.bind_eq_some_iff] at hr
    | cons y rest =>
      obtain ⟨c, hc, fc⟩ := getLast_of_mapM hr (by simpa using hb)
      cases l with
      | nil => simp at hc
      | cons d l => exact ⟨c, by simpa using hc, fc⟩

/-- What has to be true before there is a verdict about a rule. `steps` are the proofs, and the last one is about the question.
Everything here is on the model that the rule itself names, with blocks that have the right CID. `isProof` lets the kernel of
Lean compare a proof with the sentence that the reader has written from the rule and the contract. -/
structure Proved (source : Source) (lean : Env) (rule : String) (contracts : List Bytes) (steps : List Step) (last : Step)
    (model : Env) : Prop where
  isLast : steps.getLast? = some last
  isTheRule : cidText last.rule.id = rule
  isTheModel : source.model lean (cidText last.rule.model) = some model
  fits : fitTogether contracts steps = true
  means : ∀ step ∈ steps, step.rule.isStatement model = true
  sealed : ∀ block, source.block dag (cidText last.rule.model) = some block → isBare block = false →
    ∀ step ∈ steps, step.rule.isSealed lean = true
  holds : ∀ step ∈ steps, ∃ env premises place contract,
    (env = model ∨ ∃ library under, source.library (cidText last.rule.model, model) libraries library = some (env, under)) ∧
    step.premises.mapM (fun i => steps[i]?.map (·.rule)) = some premises ∧
    step.contracts.head? = some place ∧ contracts[place]? = some contract ∧ step.isProof env contract premises = true

theorem lookup_mapM {f : α → Option (α × β)} [BEq α] [LawfulBEq α] (key : ∀ a r, f a = some r → r.1 = a) :
    {l : List α} → {r : List (α × β)} → l.mapM f = some r → ∀ a b, r.lookup a = some b → f a = some (a, b)
  | [], r, h, a, b, hb => by simp at h; subst h; simp at hb
  | c :: l, r, h, a, b, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨x, y⟩, hx, rest, hr, rfl⟩ := h
    cases key c _ hx
    rw [List.lookup_cons] at hb
    split at hb
    · rename_i e; cases eq_of_beq e; cases hb; exact hx
    · exact lookup_mapM key hr a b hb

theorem answers_are_proved {source : Source} {lean : Env} {contracts : List Bytes} {values : List (List Nat)}
    {brought : List Brings} {all : List Answer} (h : answers source lean contracts values brought = some all) :
    ∃ b steps last model, brought.getLast? = some b ∧ Proved source lean b.rule contracts steps last model ∧
      ∃ env contract, contracts.head? = some contract ∧ all = values.map (last.answer env contract) := by
  unfold answers at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨steps, read, _, fits, last, isLast, _, _, model, isModel, block, isBlock, loaded, load, _, _, _, loop, env, _, contract, isContract, said⟩ := h
  have fits : fitTogether contracts steps = true := (Bool.and_eq_true _ _ ▸ of_guard fits).2
  obtain ⟨b, isB, readB⟩ := getLast_of_mapM read isLast
  have isTheRule : cidText last.rule.id = b.rule := by
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at readB
    obtain ⟨block, found, _, _, _, _, rule, isRule, _, _, _, _, _, _, rfl⟩ := readB
    have id : rule.id = cid dag block := by
      simp only [Rule.read, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at isRule
      obtain ⟨_, _, _, _, _, _, rfl⟩ := isRule; rfl
    simp only [Source.block, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
    obtain ⟨_, _, _, ok, rfl⟩ := found
    have ok := of_guard ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    simpa [id] using ok.2
  have each := of_forIn (fun step r hr => by
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hr; rfl) (Option.isSome_iff_exists.mpr ⟨_, loop⟩)
  refine ⟨b, steps, last, model, isB, ⟨isLast, isTheRule, isModel, fits, ?_, ?_, ?_⟩, env, contract, isContract, ?_⟩
  · intro step hs
    have := each step hs
    simp only [Option.bind_eq_some_iff] at this
    obtain ⟨_, ok, _⟩ := this
    exact (Bool.and_eq_true _ _ ▸ of_guard ok).1
  · intro block' isBlock' parts step hs
    have := each step hs
    simp only [Option.bind_eq_some_iff] at this
    obtain ⟨_, ok, _⟩ := this
    have ok := (Bool.and_eq_true _ _ ▸ of_guard ok).2
    cases isBlock.symm.trans isBlock'
    simpa [parts] using ok
  · intro step hs
    have := each step hs
    simp only [Option.bind_eq_some_iff] at this
    obtain ⟨_, _, premises, hp, place, hc, code, hk, _, ok, _⟩ := this
    refine ⟨_, premises, place, code, ?_, ?_, hc, hk, of_guard ok⟩
    · cases found : step.head.library.bind fun l => loaded.lookup l with
      | none => exact .inl rfl
      | some e =>
        obtain ⟨l, _, look⟩ := Option.bind_eq_some_iff.mp found
        have := lookup_mapM (by
          intro a r hr
          simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
          obtain ⟨_, _, _, _, rfl⟩ := hr; rfl) load l e look
        simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at this
        obtain ⟨_, _, _, this, _, rfl⟩ := this
        exact .inr ⟨l, _, this⟩
    · rw [← hp]; congr 1; funext i; cases steps[i]? <;> rfl
  · simpa using said.symm

theorem attempt_is_proved {q : Question} {own : Tools} {d : Delivery} {a : Answer} (h : q.attempt own d = some a) :
    a ≠ .unknown ∧ ∃ steps last model, Proved ⟨d.find, own.unpack⟩ own.lean q.rule q.contracts steps last model ∧
      ∃ env contract, q.contracts.head? = some contract ∧ last.answer env contract q.values = a := by
  simp only [Question.attempt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, isRule, all, said, h⟩ := h
  obtain ⟨b, steps, last, model, isB, proved, env, contract, isContract, rfl⟩ := answers_are_proved said
  have isRule := of_guard isRule
  simp only [isB, Option.any_some, decide_eq_true_eq] at isRule
  refine ⟨?_, steps, last, model, isRule ▸ proved, env, contract, isContract, ?_⟩
  · split at h <;> simp at h <;> subst h <;> simp
  · simp only [List.map_cons, List.map_nil] at h
    split at h <;> simp at h <;> subst h <;> simp_all

/-! ## The promises

They hold for every reader that answers like `Question.read`, whatever is delivered and by whom. -/

/-- **No verdict without a proof.** If a reader says PASS or FAIL, somebody has delivered proofs that the kernel of Lean accepts
for the rule and the contract of the question. -/
theorem no_verdict_without_a_proof (q : Question) (own : Tools) (all : List Delivery) (n : Notices)
    (h : q.read own all n ≠ .unknown) : ∃ d ∈ all, ∃ steps last model,
      Proved ⟨d.find, own.unpack⟩ own.lean q.rule q.contracts steps last model ∧
      ∃ env contract, q.contracts.head? = some contract ∧ last.answer env contract q.values = q.read own all n := by
  unfold Question.read at h ⊢
  split
  · rename_i allowed
    simp only [allowed, ite_true, Question.verdict] at h ⊢
    cases found : all.findSome? (q.attempt own) with
    | none => simp [found] at h
    | some a =>
      obtain ⟨d, hd, ha⟩ := List.exists_of_findSome?_eq_some found
      exact ⟨d, hd, (attempt_is_proved ha).2⟩
  · rename_i no; simp [no] at h

/-- **Only the model reads code.** If a reader says PASS or FAIL about a rule on a model with parts, neither this rule nor the
rule of a premise uses a name that Lean itself has for bytes. This says nothing about the names of the model. -/
theorem only_the_model_reads_code (q : Question) (own : Tools) (all : List Delivery) (n : Notices)
    (h : q.read own all n ≠ .unknown) : ∃ d ∈ all, ∃ (steps : List Step) (last : Step), steps.getLast? = some last ∧
      cidText last.rule.id = q.rule ∧
      ∀ block, Source.block ⟨d.find, own.unpack⟩ dag (cidText last.rule.model) = some block → isBare block = false →
        ∀ step ∈ steps, step.rule.isSealed own.lean = true := by
  obtain ⟨d, hd, steps, last, model, proved, _⟩ := no_verdict_without_a_proof q own all n h
  exact ⟨d, hd, steps, last, proved.isLast, proved.isTheRule, proved.sealed⟩

theorem one_good_delivery_is_enough (q : Question) (own : Tools) (all : List Delivery) (d : Delivery) (there : d ∈ all)
    (good : (q.attempt own d).isSome) : q.verdict own all ≠ .unknown := by
  unfold Question.verdict
  cases found : all.findSome? (q.attempt own) with
  | none => simp [List.findSome?_eq_none_iff.mp found d there] at good
  | some a =>
    obtain ⟨_, _, ha⟩ := List.exists_of_findSome?_eq_some found
    exact (attempt_is_proved ha).1

/-- A reader does not try without end. One try is a proof with all that show its premises. It takes the first ones of each source, and each source has its own number. -/
def firstOfEach (most : Nat) (sources : List (List Delivery)) : List Delivery := sources.flatMap (·.take most)

/-- **One good source is enough.** If a good proof is among the first ones that the reader takes from a source, no other source
can prevent that there is a verdict, whatever it delivers and however much. -/
theorem one_good_source_is_enough (q : Question) (own : Tools) (most : Nat) (sources : List (List Delivery))
    (source : List Delivery) (asked : source ∈ sources) (d : Delivery) (first : d ∈ source.take most)
    (good : (q.attempt own d).isSome) : q.verdict own (firstOfEach most sources) ≠ .unknown :=
  one_good_delivery_is_enough q own _ d (List.mem_flatMap.mpr ⟨source, asked, first⟩) good

/-- **Who delivers makes no difference.** The same proofs on the same question never get two different verdicts, wherever
their blocks came from. -/
theorem who_delivers_makes_no_difference (q : Question) (own : Tools) (f g : String → Option Bytes)
    (one : OneBlockForEachCid f g) (brought : List Brings) : Agree (q.attempt own ⟨f, brought⟩) (q.attempt own ⟨g, brought⟩) := by
  unfold Question.attempt
  exact .bind (.refl _) fun _ => .bind (delivery_makes_no_difference one _ _ _ _ _) fun _ => .refl _

/-- **A list never turns a verdict into another one.** Whatever the documents say, the answer is the verdict or UNKNOWN. This
is also all that the holder of ethotype.eth can do. -/
theorem a_list_never_turns_a_verdict (q : Question) (own : Tools) (all : List Delivery) (n : Notices) :
    q.read own all n = q.verdict own all ∨ q.read own all n = .unknown := by
  unfold Question.read; split <;> simp

/-- **Silence is UNKNOWN.** -/
theorem silence_is_unknown (q : Question) (own : Tools) (n : Notices) : q.read own [] n = .unknown := by
  simp [Question.read, Question.verdict]

end Ethotype
