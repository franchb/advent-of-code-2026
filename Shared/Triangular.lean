import Std

namespace Shared.Triangular

/-- Number of entries in complete rows of sizes 1 through k. -/
def total (k : Nat) : Nat := k * (k + 1) / 2

@[simp] theorem total_zero : total 0 = 0 := rfl

theorem total_succ (k : Nat) : total (k + 1) = total k + (k + 1) := by
  unfold total
  have : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by grind
  omega

theorem le_total (k : Nat) : k ≤ total k := by
  induction k with
  | zero => simp
  | succ k ih => rw [total_succ]; omega

theorem total_mono {j k : Nat} (h : j ≤ k) : total j ≤ total k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total_succ]; omega

/-- Binary search for the complete rows before a zero-based position d. -/
private def bisect (d lo hi : Nat) (order : lo < hi) (left : total lo ≤ d) (right : d < total hi) :
    { k : Nat // total k ≤ d ∧ d < total (k + 1) } :=
  if gap : lo + 1 < hi then
    let mid := (lo + hi) / 2
    if below : total mid ≤ d then bisect d mid hi (by dsimp [mid]; omega) below right
    else bisect d lo mid (by dsimp [mid]; omega) left (by omega)
  else ⟨lo, left, by rwa [show lo + 1 = hi by omega]⟩
termination_by hi - lo
decreasing_by all_goals omega

def locate (d : Nat) : { k : Nat // total k ≤ d ∧ d < total (k + 1) } :=
  bisect d 0 (d + 1) (by omega) (by simp) (by have := le_total (d + 1); omega)

/-- The half-open intervals between consecutive triangular numbers are disjoint. -/
theorem locate_eq (lo : total k ≤ d) (hi : d < total (k + 1)) : (locate d).val = k := by
  obtain ⟨a, ha, hb⟩ := locate d
  change a = k
  rcases Nat.lt_trichotomy a k with lt | eq | gt
  · have := total_mono (show a + 1 ≤ k by omega)
    omega
  · exact eq
  · have := total_mono (show k + 1 ≤ a by omega)
    omega

end Shared.Triangular
