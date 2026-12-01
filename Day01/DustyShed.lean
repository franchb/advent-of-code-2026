import Shared.Histogram
import Std.Data.HashMap.Lemmas

namespace Day01

export Shared (histogram histogram_nil histogram_singleton histogram_append histogram_unique
  histogram_eq_iff_perm)

/-- Smaller scores rank first. Strict separation allows ties among the three winners. -/
def IsExtremeTriple (score : Nat → Int) (ids chosen : List Nat) : Prop :=
  chosen.length = 3 ∧ chosen.Nodup ∧ chosen ⊆ ids ∧
  ∀ i ∈ chosen, ∀ j ∈ ids, j ∉ chosen → score (histogram ids i) < score (histogram ids j)

theorem isExtremeTriple_perm (score : Nat → Int) {xs ys : List Nat} (p : xs.Perm ys)
    (chosen : List Nat) : IsExtremeTriple score xs chosen ↔ IsExtremeTriple score ys chosen := by
  simp only [IsExtremeTriple, List.subset_def, p.mem_iff, (histogram_eq_iff_perm xs ys).mpr p]

private abbrev Counts := Std.HashMap Nat Nat

private def increment (counts : Counts) (id : Nat) : Counts :=
  counts.insert id (counts.getD id 0 + 1)

private theorem count_fold (ids : List Nat) (counts : Counts) (i : Nat) :
    (ids.foldl increment counts).getD i 0 = counts.getD i 0 + histogram ids i := by
  induction ids generalizing counts with
  | nil => simp [histogram]
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, increment, Std.HashMap.getD_insert, histogram, List.count_cons]
    split <;> simp_all <;> omega

private theorem mem_fold (ids : List Nat) (counts : Counts) (i : Nat) :
    i ∈ ids.foldl increment counts ↔ i ∈ ids ∨ i ∈ counts := by
  induction ids generalizing counts with
  | nil => simp
  | cons x xs ih =>
    simp [ih, increment, Std.HashMap.mem_insert]
    grind

/-- Select three observed IDs and return a proof that they satisfy the puzzle specification. -/
def extremeTriple (score : Nat → Int) (ids : List Nat) :
    Except String {chosen : List Nat // IsExtremeTriple score ids chosen} := do
  let counts := ids.foldl increment (∅ : Counts)
  let rank := fun i ↦ score (counts.getD i 0)
  let ranked := counts.keys.mergeSort (fun a b ↦ rank a ≤ rank b)
  match shape : ranked with
  | a :: b :: c :: rest =>
    if gap : ∀ d ∈ rest, rank c < rank d then
      return ⟨[a, b, c], by
        have freq (i) : counts.getD i 0 = histogram ids i := by simp [counts, count_fold]
        have observed (i) : i ∈ a :: b :: c :: rest ↔ i ∈ ids := by
          rw [← shape]
          simp [ranked, counts, Std.HashMap.mem_keys, mem_fold]
        have distinct : ranked.Nodup :=
          (List.mergeSort_perm _ _).nodup_iff.mpr Std.HashMap.nodup_keys
        have sorted := List.pairwise_mergeSort (le := fun i j ↦ decide (rank i ≤ rank j))
          (by simp only [decide_eq_true_eq]; exact fun _ _ _ ↦ Int.le_trans)
          (by intro i j; simp [Int.le_total]) counts.keys
        change ranked.Pairwise _ at sorted
        rw [shape] at distinct sorted
        simp only [List.pairwise_cons, decide_eq_true_eq] at sorted
        refine ⟨rfl, ?_, ?_, ?_⟩
        · simp_all [List.nodup_cons]
        · intro i hi
          apply (observed i).mp
          exact List.mem_append_left rest hi
        · intro i hi j hj outside
          have hj' := (observed j).mpr hj
          rw [← freq i, ← freq j]
          change rank i < rank j
          simp_all
          grind⟩
    else throw "multiple IDs tie for the third spot"
  | _ => throw "expected at least three distinct container IDs"

end Day01
