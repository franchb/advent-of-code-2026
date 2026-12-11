import Std

/-! Finite domain filtering. A round tests each candidate against a snapshot of all domains. -/
namespace Shared.DomainFilter

abbrev Domains (α : Type) (n : Nat) := Vector (List α) n

def Below (x y : Domains α n) : Prop := ∀ i : Fin n, x[i] ⊆ y[i]

variable (keep : Domains α n → Fin n → α → Bool)

def sweep (x : Domains α n) : Domains α n :=
  Vector.ofFn fun i ↦ x[i].filter (keep x i)

@[simp] theorem mem_sweep {x : Domains α n} {i : Fin n} {a : α} :
    a ∈ (sweep keep x)[i] ↔ a ∈ x[i] ∧ keep x i a = true := by
  simp [sweep]

private def massOn (x : Domains α n) (indices : List (Fin n)) : Nat :=
  (indices.map fun i ↦ x[i].length).sum

private theorem massOn_spec (x : Domains α n) (indices : List (Fin n)) :
    massOn (sweep keep x) indices ≤ massOn x indices ∧
    (massOn (sweep keep x) indices = massOn x indices →
      ∀ i ∈ indices, (sweep keep x)[i] = x[i]) := by
  induction indices with
  | nil => simp [massOn]
  | cons i rest ih =>
    have sub : (sweep keep x)[i].Sublist x[i] := by simp [sweep, List.filter_sublist]
    have small := sub.length_le
    rcases ih with ⟨le, same⟩
    simp only [massOn, List.map_cons, List.sum_cons] at *
    refine ⟨by omega, ?_⟩
    intro eq j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact sub.eq_of_length (by omega)
    · exact same (by omega) _ h

/-- A changed round removes at least one candidate from the finite board. -/
private theorem mass_drop (x : Domains α n) (h : sweep keep x ≠ x) :
    massOn (sweep keep x) (List.finRange n) < massOn x (List.finRange n) := by
  obtain ⟨le, same⟩ := massOn_spec keep x (List.finRange n)
  apply Nat.lt_of_le_of_ne le
  intro eq
  exact h (Vector.ext fun i hi ↦ same eq ⟨i, hi⟩ (List.mem_finRange _))

/-- Repeat simultaneous deletions until every surviving candidate passes its test. -/
def stabilize [DecidableEq α] (x : Domains α n) : Domains α n :=
  let next := sweep keep x
  if _h : next = x then x else stabilize next
termination_by massOn x (List.finRange n)
decreasing_by exact mass_drop keep x _h

/-- Membership-monotonic tests yield the greatest fixed point below the initial domains. -/
theorem stabilize_spec [DecidableEq α]
    (mono : ∀ {x y : Domains α n}, Below x y → ∀ i a, keep x i a → keep y i a)
    (x : Domains α n) :
    let out := stabilize keep x
    sweep keep out = out ∧ Below out x ∧
      ∀ z, Below z x → sweep keep z = z → Below z out := by
  fun_induction stabilize keep x with
  | case1 x next heq =>
    exact ⟨heq, fun _ _ h ↦ h, fun _ h _ ↦ h⟩
  | case2 x next _ ih =>
    obtain ⟨fixed, sub, greatest⟩ := ih
    refine ⟨fixed, fun i a ha ↦ ((mem_sweep keep).mp (sub i ha)).1, ?_⟩
    intro z hz hfixed
    apply greatest z _ hfixed
    intro i a ha
    have hin : a ∈ (sweep keep z)[i] := by simpa only [hfixed] using ha
    exact (mem_sweep keep).mpr ⟨hz i ha, mono hz i a ((mem_sweep keep).mp hin).2⟩

section
variable [DecidableEq α]
variable (mono : ∀ {x y : Domains α n}, Below x y → ∀ i a, keep x i a → keep y i a)
include mono

/-- The inclusion of stable families is left adjoint to stabilization under pointwise inclusion. -/
theorem below_stabilize_iff {e : Domains α n} (stable : sweep keep e = e) (x : Domains α n) :
    Below e (stabilize keep x) ↔ Below e x := by
  obtain ⟨_, sub, greatest⟩ := stabilize_spec keep mono x
  exact ⟨fun h i _ ha ↦ sub i (h i ha), fun h ↦ greatest e h stable⟩

theorem stabilize_mono {x y : Domains α n} (h : Below x y) :
    Below (stabilize keep x) (stabilize keep y) := by
  obtain ⟨stable, sub, _⟩ := stabilize_spec keep mono x
  exact (below_stabilize_iff keep mono stable y).mpr (fun i _ ha ↦ h i (sub i ha))

theorem stabilize_idem (x : Domains α n) :
    stabilize keep (stabilize keep x) = stabilize keep x := by
  have fixed := (stabilize_spec keep mono x).1
  conv => lhs; rw [stabilize.eq_1]
  simp [fixed]

end
end Shared.DomainFilter
