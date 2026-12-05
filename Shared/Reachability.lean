import Std

namespace Shared.Reachability

/-- A witness is an allowed word, read from left to right from the initial state. -/
def Within (step : σ → α → σ) (keys : List α) (start : σ) (n : Nat) (target : σ) : Prop :=
  ∃ word : List α, word.length ≤ n ∧ word ⊆ keys ∧ word.foldl step start = target

private theorem within_succ :
    Within step keys start (n + 1) target ↔ Within step keys start n target ∨
      ∃ s, Within step keys start n s ∧ ∃ a ∈ keys, step s a = target := by
  constructor
  · rintro ⟨word, bound, allowed, rfl⟩
    obtain empty | ⟨initial, a, last⟩ := word.eq_nil_or_concat
    · subst word
      exact Or.inl ⟨[], by simp, allowed, rfl⟩
    · rw [List.concat_eq_append] at last
      subst word
      simp at bound
      obtain ⟨hp, ha⟩ := List.append_subset.mp allowed
      exact Or.inr ⟨_, ⟨initial, bound, hp, rfl⟩, a, ha (by simp), by simp⟩
  · rintro (⟨word, h, allowed, rfl⟩ | ⟨_, ⟨word, h, allowed, rfl⟩, a, ha, rfl⟩)
    · exact ⟨word, by omega, allowed, rfl⟩
    · exact ⟨word ++ [a], by simpa using h, List.append_subset.mpr ⟨allowed, by simpa⟩, by simp⟩

variable [BEq σ] [Hashable σ]

/-- Keep previous endpoints and add each one-button successor. -/
def ball (step : σ → α → σ) (keys : List α) (start : σ) : Nat → Std.HashSet σ
  | 0 => Std.HashSet.ofList [start]
  | n + 1 =>
    let prev := (ball step keys start n).toList
    Std.HashSet.ofList (prev ++ prev.flatMap fun s ↦ keys.map (step s))

variable [LawfulBEq σ] [LawfulHashable σ]

theorem mem_ball {step : σ → α → σ} {keys : List α} {start target : σ} {n : Nat} :
    target ∈ ball step keys start n ↔ Within step keys start n target := by
  induction n generalizing target with
  | zero => simp [ball, Within]
  | succ n ih => simp [ball, within_succ, ih]

end Shared.Reachability
