import Std

namespace Shared

/-- List each choice together with the index at which it was available. -/
def indexedChoices (n : Nat) (choices : Nat → List α) : List (Nat × α) :=
  (List.range n).flatMap fun i ↦ (choices i).map (i, ·)

@[simp] theorem mem_indexedChoices {n i : Nat} {choices : Nat → List α} {a : α} :
    (i, a) ∈ indexedChoices n choices ↔ i < n ∧ a ∈ choices i := by
  simp [indexedChoices]

theorem nodup_indexedChoices {n : Nat} {choices : Nat → List α}
    (h : ∀ i, (choices i).Nodup) : (indexedChoices n choices).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    exact (h i).map (i, ·) (by simp)
  · apply List.nodup_range.imp
    intro i j different x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact fun eq ↦ different (congrArg Prod.fst eq)

end Shared
