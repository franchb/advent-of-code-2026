import Shared.Triangular
import WordPass

namespace Day08

open Shared.Triangular

/-- With a seed of length at least two, the last source index precedes the new block. -/
private theorem source_before (k : Nat) : 2 * k ≤ total k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [total_succ]
    cases k with
    | zero => decide
    | succ k => omega

/-- Trace one zero-based index backwards through the reversed copies to a seed letter. -/
def seedIndex (size : Nat) (two : 2 ≤ size) (i : Nat) : Fin size :=
  if inside : i < size then ⟨i, inside⟩ else
    let d := i - size
    let k := locate d
    let r := d - total k.val
    seedIndex size two (2 * k.val - r)
termination_by i
decreasing_by
  have lower := k.property.1
  have bound := source_before k.val
  change total k.val ≤ i - size at lower
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (show 2 * k.val < i by omega)

/-- Random access agrees with every legal stage containing the requested letter. -/
theorem Stage.get_eq_seedIndex (stage : Stage seed n w) (two : 2 ≤ seed.length)
    (hi : i < w.length) : w[i] = seed.get (seedIndex seed.length two i) := by
  induction stage generalizing i with
  | initial => rw [seedIndex.eq_1, dite_eq_left hi]; rfl
  | @extend k prev stage full ih =>
    by_cases old : i < prev.length
    · rw [List.getElem_append_left old]
      exact ih old
    · have len : prev.length = seed.length + total k := by
        have := stage.length_formula
        unfold total
        omega
      have enough : k + 1 ≤ prev.length - k := by omega
      have count : ((prev.drop k).take (k + 1)).length = k + 1 := by
        simp [Nat.min_eq_left enough]
      have upper : i < prev.length + (k + 1) := by simpa [block, count] using hi
      have found : (locate (i - seed.length)).val = k := by
        apply locate_eq
        · omega
        · rw [total_succ]; omega
      rw [seedIndex.eq_1, dite_eq_right (by omega)]
      dsimp only
      rw [found]
      rw [List.getElem_append_right (by omega)]
      simp only [block, List.getElem_reverse, List.getElem_take, List.getElem_drop, count]
      have idx : k + (k + 1 - 1 - (i - prev.length)) =
          2 * k - (i - seed.length - total k) := by omega
      simpa only [idx] using ih (i := k + (k + 1 - 1 - (i - prev.length))) (by omega)

/-- Read just the requested letters. For short seeds, the stage generator detects exhaustion. -/
def readWindow (seed : List α) (start width : Nat) : Option (List α) :=
  if start = 0 then none
  else if two : 2 ≤ seed.length then
    some ((List.range' (start - 1) width).map (fun i ↦ seed.get (seedIndex seed.length two i)))
  else part1 seed start width

/-- Both readers compute the same window, including requests crossing a block boundary. -/
theorem readWindow_eq_part1 (seed : List α) (start width : Nat) :
    readWindow seed start width = part1 seed start width := by
  unfold readWindow
  split
  next zero => simp [part1, zero]
  next positive =>
    split
    next two =>
      obtain ⟨answer, h⟩ := Option.isSome_iff_exists.mp
        (part1_total (width := width) two (Nat.pos_of_ne_zero positive))
      obtain ⟨_, _, ⟨n, w, stage, fits⟩, agrees⟩ := part1_spec h
      rw [h, ← agrees n w stage fits]
      apply congrArg some
      apply List.ext_getElem
      · simp only [List.length_map, List.length_range', List.length_take, List.length_drop]
        omega
      · intro j hj _
        simp only [List.length_map, List.length_range'] at hj
        simp only [List.getElem_map, List.getElem_range', Nat.one_mul,
          List.getElem_take, List.getElem_drop]
        exact (stage.get_eq_seedIndex two (by omega)).symm
    next => rfl

def passwordShift : Nat := 100_000_000_000_000

/-- The puzzle shifts the one-based password start, leaving the seed and width unchanged. -/
def part2 (seed : List α) (start width : Nat) : Option (List α) :=
  if start = 0 then none else readWindow seed (start + passwordShift) width

theorem part2_spec (positive : 0 < start) :
    part2 seed start width = part1 seed (start + passwordShift) width := by
  simp [part2, Nat.ne_of_gt positive, readWindow_eq_part1]

end Day08
