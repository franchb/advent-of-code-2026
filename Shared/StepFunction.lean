import Std

/-! Integer step functions represented by a constant left tail and finitely many signed jumps. -/
namespace Shared

structure Jump where
  cut : Int
  delta : Int
  deriving Repr

structure StepFunction where
  base : Int
  jumps : List Jump
  deriving Repr

namespace StepFunction

private def weight (js : List Jump) (x : Int) : Int :=
  (js.map fun j ↦ if j.cut ≤ x then j.delta else 0).sum

def eval (f : StepFunction) (x : Int) : Int := f.base + weight f.jumps x

def const (k : Int) : StepFunction := ⟨k, []⟩

@[simp] theorem eval_const (k x : Int) : (const k).eval x = k := by
  simp [const, eval, weight]

def add (f g : StepFunction) : StepFunction := ⟨f.base + g.base, f.jumps ++ g.jumps⟩

@[simp] theorem eval_add (f g : StepFunction) (x : Int) :
    (f.add g).eval x = f.eval x + g.eval x := by
  simp [add, eval, weight]; omega

def translate (f : StepFunction) (a : Int) : StepFunction :=
  ⟨f.base, f.jumps.map fun j ↦ ⟨j.cut + a, j.delta⟩⟩

@[simp] theorem eval_translate (f : StepFunction) (a x : Int) :
    (f.translate a).eval x = f.eval (x - a) := by
  simp only [translate, eval, weight, List.map_map]
  congr 2
  apply List.map_congr_left
  intro j _
  simp [Int.add_le_iff_le_sub]

/-- A jump at c, reflected by x ↦ b - x, becomes a downward jump at b - c + 1. -/
def reflect (f : StepFunction) (b : Int) : StepFunction :=
  ⟨f.base + (f.jumps.map Jump.delta).sum,
   f.jumps.map fun j ↦ ⟨b - j.cut + 1, -j.delta⟩⟩

@[simp] theorem eval_reflect (f : StepFunction) (b x : Int) :
    (f.reflect b).eval x = f.eval (b - x) := by
  obtain ⟨base, js⟩ := f
  simp only [reflect, eval, weight, List.map_map]
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply]
    split <;> split <;> omega

/-- Cut the function into its restrictions to x < c and c ≤ x, zero outside each half. -/
def splitAt (f : StepFunction) (c : Int) : StepFunction × StepFunction :=
  let h := f.eval (c - 1)
  let (lo, hi) := f.jumps.partition (fun j ↦ j.cut < c)
  (⟨f.base, ⟨c, -h⟩ :: lo⟩, ⟨0, ⟨c, h⟩ :: hi⟩)

theorem splitAt_length (f : StepFunction) (c : Int) :
    (f.splitAt c).1.jumps.length + (f.splitAt c).2.jumps.length = f.jumps.length + 2 := by
  simp only [splitAt, List.partition_eq_filter_filter, List.length_cons]
  induction f.jumps with
  | nil => rfl
  | cons j js ih =>
    by_cases h : j.cut < c <;> simp [Function.comp_def, h] at * <;> omega

private theorem weight_lower (js : List Jump) (c x : Int) :
    weight (js.filter (fun j ↦ j.cut < c)) x = weight js (min x (c - 1)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases h : j.cut < c <;>
      simp [h, weight, Int.le_min, show j.cut ≤ c - 1 ↔ j.cut < c by omega] at *
    all_goals omega

private theorem weight_partition (js : List Jump) (c x : Int) :
    weight (js.filter (fun j ↦ j.cut < c)) x +
      weight (js.filter (fun j ↦ !(decide (j.cut < c)))) x = weight js x := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases h : j.cut < c <;> simp [weight, h] at * <;> omega

theorem eval_splitAt (f : StepFunction) (c x : Int) :
    (f.splitAt c).1.eval x = (if x < c then f.eval x else 0) ∧
    (f.splitAt c).2.eval x = (if x < c then 0 else f.eval x) := by
  have lo := weight_lower f.jumps c x
  have both := weight_partition f.jumps c x
  simp only [splitAt, List.partition_eq_filter_filter, eval, weight, List.map_cons,
    List.sum_cons, Int.zero_add, Function.comp_def] at *
  by_cases h : x < c
  · simp [h, show ¬ c ≤ x by omega, Int.min_eq_left (show x ≤ c - 1 by omega)] at *
    omega
  · simp [h, show c ≤ x by omega, Int.min_eq_right (show c - 1 ≤ x by omega)] at *
    omega

end StepFunction
end Shared
