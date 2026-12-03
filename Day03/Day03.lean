import FoggyForest.Rotation

namespace Day03

private def parseCell : Char → Except String Bool
  | '#' => .ok true
  | '.' => .ok false
  | c => .error s!"invalid map character '{c}'"

private def parseForest (input : String) : Except String Forest := do
  let text := (input.replace "\r\n" "\n").dropSuffix "\n"
  if text.isEmpty then throw "expected a nonempty forest map"
  let mut rows := #[]
  for line in text.toString.splitOn "\n" do
    let row := (← line.toList.mapM parseCell).toArray
    if let some first := rows[0]? then
      if row.size != first.size then throw s!"inconsistent width in row {rows.size + 1}"
    rows := rows.push row
  return rows

def part1 (input : String) : Except String Nat := do
  return countSquares (← parseForest input)

def part2 (input : String) : Except String Nat := do
  return countAllSquares (← parseForest input)

end Day03

def main (args : List String) : IO Unit := do
  let solve : String → Except String Nat ← match args with
    | [] | ["1"] => pure Day03.part1
    | ["2"] => pure Day03.part2
    | _ => throw (IO.userError "usage: day03 [1|2]")
  match solve (← (← IO.getStdin).readToEnd) with
  | .ok answer => IO.println answer
  | .error message => throw (IO.userError message)
