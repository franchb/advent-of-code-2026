import Shared.Reachability

namespace Shared.Reachability

/-- The least predicate containing the start and preserved by each allowed action. -/
inductive Reached (step : σ → α → σ) (keys : List α) (start : σ) : σ → Prop
  | initial : Reached step keys start start
  | move {s a} : Reached step keys start s → a ∈ keys → Reached step keys start (step s a)

private theorem size_le_capacity (seen : Std.HashSet (Fin n)) : seen.size ≤ n := by
  have distinct : seen.toList.Nodup := by simpa [List.Nodup] using seen.distinct_toList
  have sub : seen.toList ⊆ List.finRange n := fun _ _ ↦ List.mem_finRange _
  simpa using distinct.length_le_of_subset sub

/-- Explore pending states, expanding each state only on its first visit. -/
private def visit (step : Fin n → α → Fin n) (keys : List α) (seen : Std.HashSet (Fin n)) :
    (todo : List (Fin n)) → Std.HashSet (Fin n)
  | [] => seen
  | s :: rest =>
    if s ∈ seen then visit step keys seen rest
    else visit step keys (seen.insert s) (keys.map (step s) ++ rest)
termination_by todo => (n - seen.size, todo.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · apply Prod.Lex.left
    have bound := size_le_capacity (seen.insert s)
    simp_all [Std.HashSet.size_insert]
    omega

private theorem visit_spec (step : Fin n → α → Fin n) (keys : List α)
    (seen : Std.HashSet (Fin n)) (todo : List (Fin n)) :
    let out := visit step keys seen todo
    (∀ x, x ∈ seen ∨ x ∈ todo → x ∈ out) ∧
    (∀ x ∈ out, x ∉ seen → ∀ a ∈ keys, step x a ∈ out) ∧
    (∀ p : Fin n → Prop, (∀ x, p x → ∀ a ∈ keys, p (step x a)) →
      (∀ x, x ∈ seen ∨ x ∈ todo → p x) → ∀ x ∈ out, p x) := by
  fun_induction visit step keys seen todo with
  | case1 seen => simp; grind
  | case2 seen s rest hs ih =>
    obtain ⟨includes, closed, least⟩ := ih
    refine ⟨?_, closed, ?_⟩
    · intro x hx
      apply includes
      simp at hx
      grind
    · intro p hp hinit
      apply least p hp
      grind
  | case3 seen s rest hs ih =>
    simp only [List.attach_map_val] at ih
    obtain ⟨includes, closed, least⟩ := ih
    constructor
    · intro x hx
      apply includes
      grind
    constructor
    · intro x hx fresh a ha
      by_cases eq : x = s
      · subst x
        exact includes _ (.inr (List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩)))
      · exact closed x hx (by simp [fresh, Ne.symm eq]) a ha
    · intro p hp hinit
      apply least p hp
      intro x hx
      simp at hx
      grind

def closure (step : Fin n → α → Fin n) (keys : List α) (start : Fin n) : Std.HashSet (Fin n) :=
  visit step keys ∅ [start]

theorem mem_closure {step : Fin n → α → Fin n} {keys : List α} {start x : Fin n} :
    x ∈ closure step keys start ↔ Reached step keys start x := by
  obtain ⟨includes, closed, least⟩ := visit_spec step keys ∅ [start]
  constructor
  · apply least (Reached step keys start) (fun _ hs _ ha ↦ .move hs ha)
    intro s hs
    have eq : s = start := by simpa using hs
    subst s
    exact .initial
  · intro h
    induction h with
    | initial => exact includes _ (by simp)
    | move _ ha ih => exact closed _ ih (by simp) _ ha

end Shared.Reachability
