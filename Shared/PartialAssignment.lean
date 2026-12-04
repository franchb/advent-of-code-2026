import Std

namespace Shared.PartialAssignment

/-- A total assignment respects every value already entered in a partial table. -/
def Extends (word : Fin n → α) (slots : Vector (Option α) n) : Prop :=
  ∀ i : Fin n, ∀ c, slots[i.val] = some c → word i = c

/-- Enter each observation in its slot, stopping at the first conflict. -/
def collect [DecidableEq α] (slots : Vector (Option α) n) :
    List (Fin n × α) → Option (Vector (Option α) n)
  | [] => some slots
  | (i, c) :: rest =>
    if (slots[i.val]).getD c = c then
      collect (slots.set i.val (some c)) rest
    else none

/-- The final table represents exactly the assignments satisfying all observations. -/
theorem collect_spec [DecidableEq α] (word : Fin n → α)
    (slots : Vector (Option α) n) (readings : List (Fin n × α)) :
    (∃ final, collect slots readings = some final ∧ Extends word final) ↔
      Extends word slots ∧ ∀ entry ∈ readings, word entry.1 = entry.2 := by
  induction readings generalizing slots with
  | nil => simp [collect]
  | cons entry rest ih =>
    obtain ⟨i, c⟩ := entry
    simp only [collect, List.forall_mem_cons]
    split
    next h =>
      rw [ih]
      suffices Extends word (slots.set i.val (some c)) ↔ Extends word slots ∧ word i = c by
        rw [this, and_assoc]
      constructor
      · intro ext
        have hi := ext i c (by simp)
        refine ⟨?_, hi⟩
        intro j d hj
        by_cases eq : i = j
        · subst j
          simpa [hj] using hi.trans h.symm
        · exact ext j d (by simpa [Vector.getElem_set, Fin.val_ne_of_ne eq] using hj)
      · rintro ⟨ext, hi⟩ j d hj
        by_cases eq : i = j
        · subst j
          exact hi.trans (by simpa using hj)
        · exact ext j d (by simpa [Vector.getElem_set, Fin.val_ne_of_ne eq] using hj)
    next h =>
      simp only [reduceCtorEq, false_and, exists_false, false_iff]
      rintro ⟨ext, hi, _⟩
      cases hs : slots[i.val] with
      | none => simp [hs] at h
      | some d => exact h (by simpa [hs] using (ext i d hs).symm.trans hi)

/-- Any consistent table over an inhabited alphabet can be completed. -/
theorem collect_isSome_iff [DecidableEq α] (defaultValue : α)
    (readings : List (Fin n × α)) :
    (collect (Vector.replicate n none) readings).isSome ↔
      ∃ word : Fin n → α, ∀ entry ∈ readings, word entry.1 = entry.2 := by
  constructor
  · intro h
    obtain ⟨final, hf⟩ := Option.isSome_iff_exists.mp h
    let word := fun i : Fin n => final[i.val].getD defaultValue
    have he : Extends word final := by
      intro i c hc
      simp [word, hc]
    exact ⟨word, ((collect_spec word _ readings).mp ⟨final, hf, he⟩).2⟩
  · rintro ⟨word, hw⟩
    obtain ⟨final, hf, _⟩ := (collect_spec word (Vector.replicate n none) readings).mpr
      ⟨by simp [Extends], hw⟩
    exact Option.isSome_iff_exists.mpr ⟨final, hf⟩

end Shared.PartialAssignment
