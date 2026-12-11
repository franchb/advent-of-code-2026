import Std

/-! Minimum-cost assignment with optional costs and one use per target slot. -/
namespace Shared.Assignment

variable {α β : Type} [DecidableEq β]
variable (cost : α → β → Option Nat)

/-- An assignment pairs each source with one available target, paying a finite cost. -/
inductive Feasible : List α → List β → Nat → Prop where
  | nil (targets) : Feasible [] targets 0
  | cons {a as b bs d k} : b ∈ bs → cost a b = some d →
      Feasible as (bs.erase b) k → Feasible (a :: as) bs (d + k)

private def extensions (a : α) (bs : List β) (remaining : List β → Option (Nat × List β)) :=
  bs.filterMap fun b ↦ do
    let d ← cost a b
    let (k, rest) ← remaining (bs.erase b)
    return (d + k, b :: rest)

/-- Ties use the first minimizing assignment in target order. -/
def best : List α → List β → Option (Nat × List β)
  | [], _ => some (0, [])
  | a :: as, bs => (extensions cost a bs (best as)).minOn? Prod.fst

/-- Each feasible assignment has a computed competitor at least as cheap. -/
theorem best_le {as bs k} (h : Feasible cost as bs k) :
    ∃ ans, best cost as bs = some ans ∧ ans.1 ≤ k := by
  induction h with
  | nil => exact ⟨_, rfl, Nat.le_refl _⟩
  | @cons a as b bs d k mem hc _ ih =>
    obtain ⟨⟨price, rest⟩, hbest, bound⟩ := ih
    let candidates := extensions cost a bs (best cost as)
    have included : (d + price, b :: rest) ∈ candidates := by
      exact List.mem_filterMap.mpr ⟨b, mem, by simp [hc, hbest]⟩
    have hne := List.ne_nil_of_mem included
    refine ⟨candidates.minOn Prod.fst hne, List.minOn?_eq_some_minOn hne, ?_⟩
    exact Nat.le_trans (List.apply_minOn_le_of_mem (f := Prod.fst) included)
      (Nat.add_le_add_left bound d)

end Shared.Assignment
