import Shared.Cyclic

namespace Day02

open Shared.Cyclic

/-- Phases 0 through 5 are red, orange, yellow, green, blue and violet. -/
abbrev Color := Fin 6

/-- A legal run stops after the final instruction and visits the first eligible
waypoint at every step. -/
inductive Route : Nat → List Color → Nat → Prop where
  | done (p : Nat) : Route p [] p
  | step {p q r : Nat} {c : Color} {cs : List Color} :
      IsNext p c q → Route q cs r → Route p (c :: cs) r

/-- Absolute endpoint after following the instructions from position `p`. -/
def endpoint (p : Nat) (program : List Color) : Nat :=
  program.foldl next p

theorem route_iff_endpoint (p : Nat) (program : List Color) (r : Nat) :
    Route p program r ↔ r = endpoint p program := by
  induction program generalizing p with
  | nil =>
    constructor
    · intro h
      cases h
      rfl
    · intro h
      rw [h]
      exact .done p
  | cons c cs ih =>
    have hnext := next_spec p c
    constructor
    · intro h
      cases h with
      | step hq tail =>
        have heq := Nat.le_antisymm (hq.2.2 _ hnext.1 hnext.2.1) (hnext.2.2 _ hq.1 hq.2.1)
        rw [heq] at tail
        exact (ih _).mp tail
    · intro h
      exact .step hnext ((ih _).mpr h)

/-- The six possible step lengths from red, in the range 1 to 6. -/
def rank (c : Color) : Nat := if c.val = 0 then 6 else c.val

private def phase (p : Nat) : Color := ⟨p % 6, Nat.mod_lt _ (by decide)⟩

/-- While ranks descend, a step loses exactly the decrease in rank from a full lap. -/
private theorem next_add_rank (p : Nat) (c : Color) (h : rank c ≤ rank (phase p)) :
    next p c + rank (phase p) = p + 6 + rank c := by
  have hc := c.isLt
  have hp := Nat.div_add_mod p 6
  simp only [next, rank, phase] at *
  grind

/-- Each next instruction gives at least as long a step as any instruction still available. -/
def Greedy (p : Nat) : List Color → Prop
  | [] => True
  | c :: cs => (∀ d ∈ cs, next p d ≤ next p c) ∧ Greedy (next p c) cs

def rearrange (program : List Color) : List Color :=
  program.mergeSort (fun c d ↦ decide (rank d ≤ rank c))

private theorem greedy_of_descending (p : Nat) (cs : List Color)
    (sorted : cs.Pairwise (fun c d ↦ rank d ≤ rank c))
    (bound : ∀ c ∈ cs, rank c ≤ rank (phase p)) : Greedy p cs := by
  induction cs generalizing p with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    constructor
    · intro d hd
      have hc := next_add_rank p c (bound c (by simp))
      have hd' := next_add_rank p d (bound d (by simp [hd]))
      have := head d hd
      omega
    · have landing : phase (next p c) = c := Fin.ext (next_spec p c).2.1
      apply ih _ tail
      rwa [landing]

/-- Sorting consumes exactly the supplied colors and realizes every greedy choice. -/
theorem rearrange_spec (program : List Color) :
    (rearrange program).Perm program ∧ Greedy 0 (rearrange program) := by
  refine ⟨List.mergeSort_perm .., greedy_of_descending _ _ ?_ ?_⟩
  · have sorted := List.pairwise_mergeSort (le := fun c d ↦ decide (rank d ≤ rank c))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ h₁ h₂ ↦ Nat.le_trans h₂ h₁)
      (by intro c d; simp [Nat.le_total]) program
    simpa [rearrange] using sorted
  · intro c _
    have := c.isLt
    change rank c ≤ 6
    unfold rank
    split <;> omega

end Day02
