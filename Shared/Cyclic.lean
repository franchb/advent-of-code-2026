import Std

namespace Shared.Cyclic

/-- Position `q` is the first occurrence of phase `c` strictly after `p`. -/
def IsNext {n : Nat} (p : Nat) (c : Fin n) (q : Nat) : Prop :=
  p < q ∧ q % n = c.val ∧ ∀ k, p < k → k % n = c.val → q ≤ k

/-- Pick the current lap if its target is still ahead, and the next lap otherwise. -/
def next {n : Nat} (p : Nat) (c : Fin n) : Nat :=
  n * (if p % n < c.val then p / n else p / n + 1) + c.val

theorem next_spec {n : Nat} (p : Nat) (c : Fin n) : IsNext p c (next p c) := by
  have hp := Nat.div_add_mod p n
  have hr := Nat.mod_lt p (Nat.zero_lt_of_lt c.isLt)
  refine ⟨?_, ?_, ?_⟩
  · unfold next
    split
    · omega
    · rw [Nat.mul_add_one]
      omega
  · simp [next, Nat.mod_eq_of_lt c.isLt]
  · intro k hpk hkc
    have hk := Nat.div_add_mod k n
    have hdiv : p / n ≤ k / n := Nat.div_le_div_right (Nat.le_of_lt hpk)
    suffices (if p % n < c.val then p / n else p / n + 1) ≤ k / n by
      calc
        next p c ≤ n * (k / n) + c.val := Nat.add_le_add_right (Nat.mul_le_mul_left n this) _
        _ = k := hkc ▸ hk
    split
    · exact hdiv
    · apply Nat.lt_of_le_of_ne hdiv
      intro heq
      rw [heq] at hp
      omega

end Shared.Cyclic
