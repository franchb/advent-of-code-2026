import IcyExpanse.Broadcast

namespace Day10

private def parseRegion (rows : Array String) : Except String Region := do
  let some first := rows[0]? | throw "expected a region"
  let width := first.length
  let mut floor := ∅
  let mut robots := #[]
  let mut shelters := #[]
  for (row, y) in rows.zipIdx do
    unless row.length == width do throw s!"ragged region at row {y + 1}"
    for (tile, x) in row.toList.zipIdx do
      let p : Cell := (y, x)
      match tile with
      | '#' => continue
      | '@' => robots := robots.push p
      | 'S' => shelters := shelters.push p
      | '.' => pure ()
      | c => throw s!"unexpected tile '{c}' at row {y + 1}, column {x + 1}"
      floor := floor.insert p
  return ⟨floor, robots.toList, shelters.toList⟩

def parseRegions (input : String) : Except String (List Region) := do
  let mut regions := #[]
  let mut rows := #[]
  for line in input.lines do
    if line.isEmpty then
      unless rows.isEmpty do
        regions := regions.push (← parseRegion rows)
        rows := #[]
    else
      rows := rows.push line.toString
  unless rows.isEmpty do regions := regions.push (← parseRegion rows)
  if regions.isEmpty then throw "expected at least one region"
  return regions.toList

end Day10

def main (args : List String) : IO Unit := do
  let (solver, failure) ← match args with
    | [] | ["1"] => pure (Day10.part1, "no collision-free shelter assignment found")
    | ["2"] => pure (Day10.part2, "no broadcast sequence reaches simultaneous shelter")
    | _ => throw (IO.userError "usage: day10 [1|2]")
  let regions ← IO.ofExcept (Day10.parseRegions (← (← IO.getStdin).readToEnd))
  let some product := solver regions | throw (IO.userError failure)
  IO.println product
