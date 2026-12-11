import Shared.ListWindow

namespace Day08

/-- After k completed steps the next block begins at offset k and has length k + 1. -/
def block (k : Nat) (w : List α) : List α :=
  ((w.drop k).take (k + 1)).reverse

/-- A legal stage copies the entire specified block from the preceding word. -/
inductive Stage (seed : List α) : Nat → List α → Prop where
  | initial : Stage seed 0 seed
  | extend : Stage seed k w → k + (k + 1) ≤ w.length → Stage seed (k + 1) (w ++ block k w)

/-- Each full copy adds one more letter than the preceding copy. -/
theorem Stage.length_formula (h : Stage seed n w) :
    2 * w.length = 2 * seed.length + n * (n + 1) := by
  induction h with
  | initial => simp
  | @extend k prev _ full ih =>
    have enough : k + 1 ≤ prev.length - k := by omega
    simp only [List.length_append, block, List.length_reverse, List.length_take, List.length_drop,
      Nat.min_eq_left enough]
    grind

theorem Stage.deterministic (hu : Stage seed n u) (hv : Stage seed n v) : u = v := by
  induction hu generalizing v with
  | initial => cases hv; rfl
  | extend _ _ ih =>
    cases hv with
    | extend prev _ => rw [ih prev]

/-- An earlier legal stage is a prefix of every later one. -/
theorem Stage.prefix_of_le (hu : Stage seed i u) (hv : Stage seed j v) (h : i ≤ j) : u <+: v := by
  induction hv generalizing i u with
  | initial =>
    have e : i = 0 := by omega
    subst i
    cases hu
    exact List.prefix_rfl
  | extend prev full ih =>
    rcases Nat.eq_or_lt_of_le h with eq | lt
    · subst i
      rw [hu.deterministic (.extend prev full)]
      exact List.prefix_rfl
    · exact List.prefix_append_of_prefix (ih hu (by omega))

/-- Two initial letters suffice to supply the source block at every legal stage. -/
theorem Stage.has_block (h : Stage seed k w) (two : 2 ≤ seed.length) : k + (k + 1) ≤ w.length := by
  cases h with
  | initial => omega
  | @extend i prev stage full =>
    have base : seed.length ≤ prev.length :=
      ((Stage.initial (seed := seed)).prefix_of_le stage (Nat.zero_le i)).length_le
    have enough : i + 1 ≤ prev.length - i := by omega
    simp only [List.length_append, block, List.length_reverse, List.length_take, List.length_drop,
      Nat.min_eq_left enough]
    omega

/-- Two stages that contain a window give the same letters, even across a block boundary. -/
theorem Stage.window_eq (hu : Stage seed i u) (hv : Stage seed j v)
    (uf : offset + width ≤ u.length) (vf : offset + width ≤ v.length) :
    (u.drop offset).take width = (v.drop offset).take width := by
  rcases Nat.le_total i j with h | h
  · exact (Shared.window_of_prefix (hu.prefix_of_le hv h) uf).symm
  · exact Shared.window_of_prefix (hv.prefix_of_le hu h) vf

private def advance (k : Nat) (w : Array α) : Array α :=
  w ++ (w.extract k (k + (k + 1))).reverse

/-- Generate up to the first stage covering stop; carry its legality and length bound. -/
private def fill (seed : List α) (stop k : Nat) (w : Array α) (hw : Stage seed k w.toList) :
    Option { out : Array α // stop ≤ out.size ∧ ∃ n, Stage seed n out.toList } :=
  if done : stop ≤ w.size then some ⟨w, done, k, hw⟩
  else if full : k + (k + 1) ≤ w.size then
    fill seed stop (k + 1) (advance k w) (by
      simpa [advance, block] using hw.extend (by simpa using full))
  else none
termination_by stop - w.size
decreasing_by
  have size : (advance k w).size = w.size + (k + 1) := by
    simp [advance, Array.size_extract_of_le full]
  omega

/-- Read width letters starting at the one-based position start. -/
def part1 (seed : List α) (start width : Nat) : Option (List α) := do
  if start = 0 then none else
    let offset := start - 1
    let stop := offset + width
    let out ← fill seed stop 0 seed.toArray (by simpa using Stage.initial (seed := seed))
    return (out.val.extract offset stop).toList

private theorem fill_total (hw : Stage seed k w.toList) (two : 2 ≤ seed.length) :
    (fill seed stop k w hw).isSome := by
  fun_induction fill with
  | case1 => rfl
  | case2 => assumption
  | case3 k w stage _ short =>
    exact (short (by simpa using stage.has_block two)).elim

/-- With at least two seed letters, every one-based finite window can be read. -/
theorem part1_total (two : 2 ≤ seed.length) (positive : 0 < start) :
    (part1 seed start width).isSome := by
  have hw : Stage seed 0 seed.toArray.toList := by simpa using Stage.initial (seed := seed)
  have existsOut := Option.isSome_iff_exists.mp
    (fill_total (stop := start - 1 + width) hw two)
  obtain ⟨out, hout⟩ := existsOut
  simp [part1, Nat.ne_of_gt positive, hout]

/-- A successful answer has the requested width and is the window in every covering stage. -/
theorem part1_spec (h : part1 seed start width = some answer) :
    0 < start ∧ answer.length = width ∧
    (∃ n w, Stage seed n w ∧ start - 1 + width ≤ w.length) ∧
    ∀ n w, Stage seed n w → start - 1 + width ≤ w.length →
      (w.drop (start - 1)).take width = answer := by
  unfold part1 at h
  split at h
  · contradiction
  next positive =>
    dsimp only at h
    cases hs : fill seed (start - 1 + width) 0 seed.toArray
        (by simpa using Stage.initial (seed := seed)) with
    | none => simp [hs] at h
    | some out =>
      obtain ⟨fits, n, stage⟩ := out.property
      have bound : start - 1 + width ≤ out.val.toList.length := by simpa using fits
      have eq : (out.val.toList.drop (start - 1)).take width = answer := by simpa [hs] using h
      rw [← eq]
      refine ⟨by omega, ?_, ⟨n, _, stage, bound⟩, fun _ _ hw hf ↦ hw.window_eq stage hf bound⟩
      simp only [List.length_take, List.length_drop]
      omega

end Day08
