import DustyShed

namespace Day01

private def productByFrequency (input : String) (score : Nat → Int) : Except String Nat := do
  let mut ids := #[]
  for line in input.splitOn "\n" do
    let token := line.trimAscii
    if token.isEmpty then continue
    let some id := token.toNat? | throw s!"invalid container ID '{token}'"
    ids := ids.push id
  let chosen ← extremeTriple score ids.toList
  return chosen.val.prod

/-- Multiply the three most frequent container IDs. -/
def part1 (input : String) : Except String Nat :=
  productByFrequency input (fun n ↦ -(n : Int))

/-- Multiply the three least frequent container IDs. -/
def part2 (input : String) : Except String Nat :=
  productByFrequency input Int.ofNat

end Day01

def main (args : List String) : IO Unit := do
  let solve : String → Except String Nat ← match args with
    | [] | ["1"] => pure Day01.part1
    | ["2"] => pure Day01.part2
    | _ => throw (IO.userError "usage: day01 [1|2]")
  let input ← (← IO.getStdin).readToEnd
  match solve input with
  | .ok product => IO.println product
  | .error message => throw (IO.userError message)
