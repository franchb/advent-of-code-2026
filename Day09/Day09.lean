import PeacefulParlor.Circuit

namespace Day09

private def parseCell : Char → Except String (Option Tile)
  | '.' => .ok none
  | '#' => .ok (some .block)
  | '|' => .ok (some .vertical)
  | '-' => .ok (some .horizontal)
  | 'F' => .ok (some .f)
  | '7' => .ok (some .seven)
  | 'L' => .ok (some .l)
  | 'J' => .ok (some .j)
  | c => .error s!"unexpected tile '{c}'"

def parseBoard (input : String) : Except String Board := do
  let rows := input.lines.toList
  let first :: _ := rows | throw "expected a nonempty board"
  let width := first.toString.length
  if width = 0 then throw "expected a nonempty first row"
  let mut cells := #[]
  for row in rows do
    let chars := row.toString.toList
    if chars.length ≠ width then throw "expected a rectangular board"
    for c in chars do cells := cells.push (← parseCell c)
  if h : cells.size = width * rows.length then
    return ⟨width, rows.length, ⟨cells, h⟩⟩
  throw "board dimensions do not match its cells"

end Day09

def main (args : List String) : IO Unit := do
  let board ← IO.ofExcept (Day09.parseBoard (← (← IO.getStdin).readToEnd))
  match args with
  | [] | ["1"] =>
    let some time := Day09.part1 board | throw (IO.userError "incompatible trace clues")
    IO.println time
  | ["2"] =>
    let some time := Day09.part2 board | throw (IO.userError "no single circuit fits the sketch")
    IO.println time
  | _ => throw (IO.userError "usage: day09 [1|2]")
