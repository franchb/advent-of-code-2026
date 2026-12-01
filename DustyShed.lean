import Std.Data.HashMap.Lemmas

namespace Day01

/-- The histogram of an inventory, viewed as a function on all possible IDs. -/
def histogram {α : Type} [DecidableEq α] (xs : List α) (i : α) : Nat :=
  xs.count i

@[simp] theorem histogram_nil [DecidableEq α] (i : α) : histogram [] i = 0 := rfl

@[simp] theorem histogram_singleton [DecidableEq α] (x i : α) :
    histogram [x] i = if x = i then 1 else 0 := by
  simp [histogram, List.count_cons]

theorem histogram_append [DecidableEq α] (xs ys : List α) (i : α) :
    histogram (xs ++ ys) i = histogram xs i + histogram ys i :=
  List.count_append

/-- An additive count is uniquely determined by its values on single containers. -/
theorem histogram_unique [DecidableEq α] (F : List α → α → Nat)
    (empty : ∀ i, F [] i = 0)
    (single : ∀ x i, F [x] i = if x = i then 1 else 0)
    (append : ∀ xs ys i, F (xs ++ ys) i = F xs i + F ys i) :
    F = histogram := by
  funext xs i
  induction xs with
  | nil => exact empty i
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs from rfl, append, single, ih, histogram_append]
    simp

/-- Counting forgets exactly the order of the containers. -/
theorem histogram_eq_iff_perm [DecidableEq α] (xs ys : List α) :
    histogram xs = histogram ys ↔ xs.Perm ys := by
  rw [funext_iff, List.perm_iff_count]
  rfl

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
