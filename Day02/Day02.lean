import FulminatingFarmland

namespace Day02

private def parseColor (c : Char) : Except String Color :=
  match c with
  | 'r' => .ok 0
  | 'o' => .ok 1
  | 'y' => .ok 2
  | 'g' => .ok 3
  | 'b' => .ok 4
  | 'v' => .ok 5
  | _ => .error s!"invalid waypoint color '{c}'"

private def parseProgram (input : String) : Except String (List Color) :=
  input.trimAscii.toString.toList.mapM parseColor

def part1 (input : String) : Except String Nat := do
  return endpoint 0 (← parseProgram input)

def part2 (input : String) : Except String Nat := do
  return endpoint 0 (rearrange (← parseProgram input))

end Day02

def main (args : List String) : IO Unit := do
  let solve : String → Except String Nat ← match args with
    | [] | ["1"] => pure Day02.part1
    | ["2"] => pure Day02.part2
    | _ => throw (IO.userError "usage: day02 [1|2]")
  let input ← (← IO.getStdin).readToEnd
  match solve input with
  | .ok distance => IO.println distance
  | .error message => throw (IO.userError message)
