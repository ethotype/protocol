import Ethotype.Document

/-! # Facts about the formats

These are proved, so they hold for every document and not only for those that somebody has tried. -/
namespace Ethotype

/-- A key that this version does not know never changes the answer about a document. So a later version can add keys. -/
theorem unknown_key_is_ignored (doc : Entry) (k : String) (v : Value) (new : ∀ known ∈ keys, known.1 ≠ k) :
    (keys.all fun (key, good) => (get ((k, v) :: doc) key).all good)
      = keys.all fun (key, good) => (get doc key).all good := by
  have same : ∀ x ∈ keys, get ((k, v) :: doc) x.1 = get doc x.1 := by
    intro x hx
    have h : (x.1 == k) = false := by simpa using new x hx
    simp [get, List.lookup, h]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  constructor <;> intro h x hx <;> have := h x hx <;> simpa [same x hx] using this

/-- What is accepted as a document fits into one block. -/
theorem fits_into_a_block (b : Bytes) (h : isDocument b = true) : b.length ≤ 1048576 := by
  simp only [isDocument, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- No bytes are a document and a page at once. -/
theorem no_page_is_a_document (b : Bytes) (h : isDocument b = true) : isPage b = false := by
  cases hp : isPage b with
  | false => rfl
  | true =>
    simp only [isDocument, isPage, Bool.and_eq_true] at h hp
    obtain ⟨_, h⟩ := h
    obtain ⟨_, hp⟩ := hp
    cases hd : decode b with
    | none => simp [hd] at h
    | some v =>
      cases v <;> simp [hd] at h hp
      rename_i doc
      obtain ⟨h, _⟩ := h
      obtain ⟨hp, _⟩ := hp
      unfold hasFormat at h hp
      cases hg : get doc "format" with
      | none => simp [hg] at h
      | some f => cases f <;> simp_all [text, documentFormat, pageFormat]

end Ethotype
