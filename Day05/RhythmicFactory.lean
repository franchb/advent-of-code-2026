import Shared.Reachability.Closure

namespace Day05

/-- Keep the spelling of an operand when it operates on digits. -/
abbrev Decimal := {s : String // s.isNat = true}

inductive Button where
  | append (digits : Decimal)
  | multiply (factor : Nat)
  | divide (divisor : {n : Nat // 0 < n})
  | replace (before after : Decimal)
  | oct
  | bksp
  deriving DecidableEq

/-- Each press leaves a canonical natural-number display for the next press. -/
def press (value : Nat) : Button → Nat
  | .append digits => Nat.ofDigitChars 10 digits.val.toList value
  | .multiply factor => value * factor
  | .divide divisor => value / divisor.val
  | .replace before after =>
    Nat.ofDigitChars 10 ((toString value).replace before.val after.val).toList 0
  | .oct => Nat.ofDigitChars 10 (Nat.toDigits 8 value) 0
  | .bksp => value / 10

def boundedSum (keys : List Button) : Nat :=
  (Shared.Reachability.ball press keys 0 3).toList.sum

/-- Any duplicate-free enumeration of precisely the allowed endpoints has the printed sum. -/
theorem boundedSum_spec (keys : List Button) (values : List Nat) (distinct : values.Nodup)
    (covers : ∀ x, x ∈ values ↔ Shared.Reachability.Within press keys 0 3 x) :
    boundedSum keys = values.sum := by
  let states := Shared.Reachability.ball press keys 0 3
  have hd : states.toList.Nodup := by
    simpa [List.Nodup] using states.distinct_toList
  apply List.Perm.sum_nat
  apply (List.perm_ext_iff_of_nodup hd distinct).mpr
  intro x
  simp [states, covers, Shared.Reachability.mem_ball]

abbrev Display := Fin 10000

/-- Overflow leaves the previous display intact. -/
def guardedPress (display : Display) (key : Button) : Display :=
  let next := press display.val key
  if h : next < 10000 then ⟨next, h⟩ else display

def closureSum (keys : List Button) : Nat :=
  ((Shared.Reachability.closure guardedPress keys 0).toList.map Fin.val).sum

theorem closureSum_spec (keys : List Button) (values : List Display) (distinct : values.Nodup)
    (covers : ∀ x, x ∈ values ↔ Shared.Reachability.Reached guardedPress keys 0 x) :
    closureSum keys = (values.map Fin.val).sum := by
  let states := Shared.Reachability.closure guardedPress keys 0
  have hd : states.toList.Nodup := by simpa [List.Nodup] using states.distinct_toList
  apply List.Perm.sum_nat
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup hd distinct).mpr
  intro x
  simp [states, covers, Shared.Reachability.mem_closure]

end Day05
