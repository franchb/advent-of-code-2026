import PerilousPier

namespace Day04

private def parseMark : Char → Except String (Option Color)
  | '?' => .ok none
  | 'r' => .ok (some .red)
  | 'o' => .ok (some .orange)
  | 'y' => .ok (some .yellow)
  | 'g' => .ok (some .green)
  | 'b' => .ok (some .blue)
  | 'v' => .ok (some .violet)
  | c => .error s!"invalid barcode character '{c}'"

private def parseBarcodes (input : String) : Except String (List Barcode) := do
  if input.isEmpty then return []
  let text := (input.replace "\r\n" "\n").dropSuffix "\n"
  (text.toString.splitOn "\n").mapM fun line => do
    if line.isEmpty then throw "expected a barcode on each line"
    return (← line.toList.mapM parseMark).toArray

def part1 (input : String) : Except String Nat := do
  return totalCost (← parseBarcodes input)

def part2 (input : String) : Except String Nat := do
  let marks := input.toList.filter fun c => c != '\n' && c != '\r'
  return minimumCost (← marks.mapM parseMark).toArray

end Day04

def main (args : List String) : IO Unit := do
  let solve : String → Except String Nat ← match args with
    | [] | ["1"] => pure Day04.part1
    | ["2"] => pure Day04.part2
    | _ => throw (IO.userError "usage: day04 [1|2]")
  match solve (← (← IO.getStdin).readToEnd) with
  | .ok answer => IO.println answer
  | .error msg => throw (IO.userError msg)
