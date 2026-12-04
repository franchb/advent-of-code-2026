import Shared.PartialAssignment
import Shared.Factorization

namespace Day04

inductive Color where
  | red | orange | yellow | green | blue | violet
  deriving DecidableEq, Repr

abbrev Barcode := Array (Option Color)

/-- Which instruction prints the color at a zero-based output position? -/
def slot {p : Nat} (hp : 0 < p) (i : Nat) : Fin p :=
  ⟨i % p, Nat.mod_lt _ hp⟩

/-- The printer may stop anywhere in the last repetition of a nonempty word. -/
def Fits (b : Barcode) {p : Nat} (hp : 0 < p) (word : Fin p → Color) : Prop :=
  ∀ (i : Fin b.size) (c : Color),
    b[i.val] = some c → word (slot hp i.val) = c

def CanPrint (b : Barcode) (p : Nat) : Prop :=
  ∃ (hp : 0 < p) (word : Fin p → Color), Fits b hp word

/-- The cyclic word seen after the printer has produced `offset` marks. -/
def shiftWord {p : Nat} (hp : 0 < p) (offset : Nat) (word : Fin p → Color) :
    Fin p → Color :=
  fun r => word (slot hp (offset + r.val))

/-- Continuing through a line break advances the second fragment by the
length of the first, including all its illegible marks. -/
theorem fits_append_iff (a b : Barcode) {p : Nat} (hp : 0 < p) (word : Fin p → Color) :
    Fits (a ++ b) hp word ↔ Fits a hp word ∧ Fits b hp (shiftWord hp a.size word) := by
  constructor
  · intro whole
    constructor
    · intro i c hc
      exact whole ⟨i.val, by simp; omega⟩ c (by simpa [i.isLt] using hc)
    · intro j c hc
      have hj := whole ⟨j.val + a.size, by simp; omega⟩ c
        ((Array.getElem_append_right' a j.isLt).symm.trans hc)
      simpa [shiftWord, slot, Nat.add_comm a.size j.val] using hj
  · rintro ⟨left, right⟩ i c hc
    by_cases hi : i.val < a.size
    · exact left ⟨i.val, hi⟩ c (by simpa [hi] using hc)
    · have hb : i.val < a.size + b.size := by simpa using i.isLt
      have hj := right ⟨i.val - a.size, by omega⟩ c
        (by simpa [Array.getElem_append_right (Nat.le_of_not_gt hi)] using hc)
      simpa [shiftWord, slot, Nat.add_sub_of_le (Nat.le_of_not_gt hi)] using hj

/-- On the image of the visible positions, every completion is the same. -/
theorem agree_at_visible {b : Barcode} {p : Nat} {hp : 0 < p} {u v : Fin p → Color}
    (hu : Fits b hp u) (hv : Fits b hp v) (i : Fin b.size) {c : Color}
    (hc : b[i.val] = some c) : u (slot hp i.val) = v (slot hp i.val) :=
  (hu i c hc).trans (hv i c hc).symm

private def readings (b : Barcode) {p : Nat} (hp : 0 < p) : List (Fin p × Color) :=
  (List.finRange b.size).filterMap fun i => b[i.val].map (slot hp i.val, ·)

private theorem mem_readings {b : Barcode} {p : Nat} (hp : 0 < p) (entry : Fin p × Color) :
    entry ∈ readings b hp ↔ ∃ i : Fin b.size, slot hp i.val = entry.1 ∧ b[i.val] = some entry.2 := by
  obtain ⟨r, c⟩ := entry
  simp only [readings, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, d, hd, eq⟩
    cases eq
    exact ⟨i, rfl, hd⟩
  · rintro ⟨i, eq, hc⟩
    exact ⟨i, c, hc, Prod.ext eq rfl⟩

/-- Test a single period by filling the slots forced by legible positions. -/
def accepts (b : Barcode) (p : Nat) : Bool :=
  if hp : 0 < p then
    (Shared.PartialAssignment.collect (Vector.replicate p none) (readings b hp)).isSome
  else false

theorem accepts_iff (b : Barcode) (p : Nat) : accepts b p ↔ CanPrint b p := by
  unfold accepts CanPrint
  split
  next hp =>
    rw [Shared.PartialAssignment.collect_isSome_iff Color.red]
    constructor
    · rintro ⟨word, hw⟩
      exact ⟨hp, word, fun i c hc => hw (_, c) ((mem_readings hp _).mpr ⟨i, rfl, hc⟩)⟩
    · rintro ⟨_, word, hw⟩
      refine ⟨word, fun entry h => ?_⟩
      obtain ⟨i, hi, hc⟩ := (mem_readings hp entry).mp h
      exact hi ▸ hw i entry.2 hc
  next hp => simp [hp]

/-- A partial coloring descends to the observed residues exactly when it is
constant on each fiber. Unobserved residues admit an arbitrary fill color. -/
theorem canPrint_iff_agree (b : Barcode) {p : Nat} (hp : 0 < p) :
    CanPrint b p ↔ ∀ (i j : Fin b.size) (c d : Color),
      slot hp i.val = slot hp j.val → b[i.val] = some c → b[j.val] = some d → c = d := by
  constructor
  · rintro ⟨_, word, hw⟩ i j c d eq hc hd
    exact (hw i c hc).symm.trans (eq ▸ hw j d hd)
  · intro agrees
    let Visible := {ic : Fin b.size × Color // b[ic.1.val] = some ic.2}
    let q := fun d : Visible => slot hp d.val.1.val
    let color := fun d : Visible => d.val.2
    obtain ⟨word, hw⟩ := Shared.Factorization.factor_total q color Color.red
      (fun x y eq => agrees _ _ _ _ eq x.property y.property)
    exact ⟨hp, word, fun i c hc => hw ⟨(i, c), hc⟩⟩

private theorem bound_prints (b : Barcode) : CanPrint b (max 1 b.size) := by
  have hp : 0 < max 1 b.size := by omega
  refine ⟨hp, fun r => b[r.val]?.join.getD Color.red, fun i c hc => ?_⟩
  have hi : i.val < max 1 b.size := by omega
  simp [slot, Nat.mod_eq_of_lt hi, i.isLt, hc]

/-- Index zero tests period one. The full length always suffices. -/
def minimumCost (b : Barcode) : Nat :=
  (List.range (max 1 b.size)).findIdx (fun k => accepts b (k + 1)) + 1

theorem minimumCost_spec (b : Barcode) :
    CanPrint b (minimumCost b) ∧ ∀ p, CanPrint b p → minimumCost b ≤ p := by
  let bound := max 1 b.size
  let test := fun k => accepts b (k + 1)
  have hb : 0 < bound := by dsimp [bound]; omega
  have last : bound - 1 + 1 = bound := by omega
  have hex : ∃ k ∈ List.range bound, test k := by
    refine ⟨bound - 1, List.mem_range.mpr (by omega), ?_⟩
    simpa [test, last] using (accepts_iff b bound).mpr (bound_prints b)
  have found := List.findIdx_lt_length_of_exists hex
  constructor
  · apply (accepts_iff b _).mp
    simpa [minimumCost, bound, test] using List.findIdx_getElem (w := found)
  · intro p printable
    have positive := printable.1
    change (List.range bound).findIdx test + 1 ≤ p
    apply Nat.le_of_not_gt
    intro smaller
    have bad := List.not_of_lt_findIdx (p := test) (xs := List.range bound) (i := p - 1) (by omega)
    have hp : p - 1 + 1 = p := by omega
    simp [test, hp, (accepts_iff b p).mpr printable] at bad

def totalCost (barcodes : List Barcode) : Nat := (barcodes.map minimumCost).sum

/-- Every print job is independent. Any feasible plan costs at least the sum
of the individually attainable minima. -/
theorem totalCost_le (plans : List (Barcode × Nat))
    (valid : ∀ plan ∈ plans, CanPrint plan.1 plan.2) :
    totalCost (plans.map Prod.fst) ≤ (plans.map Prod.snd).sum := by
  induction plans with
  | nil => simp [totalCost]
  | cons plan rest ih =>
    exact Nat.add_le_add ((minimumCost_spec _).2 _ (valid plan (by simp)))
      (ih fun job hj => valid job (by simp [hj]))

end Day04
