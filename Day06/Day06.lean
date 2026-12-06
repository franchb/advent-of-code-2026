import ObscuredAirfield

namespace Day06

private def lightID (s : String) : Except String Nat :=
  s.toNat?.elim (.error s!"expected a light ID, got '{s}'") .ok

private def addNeighbor (g : Graph) (a b : Nat) : Graph :=
  g.alter a fun old ↦ some ((old.getD []).insert b)

/-- Both ends of each wire name lights, even if an ID never occurs before a dash. -/
def parseManual (input : String) : Except String Graph := do
  let mut g : Graph := ∅
  for token in input.split Char.isWhitespace do
    if token.isEmpty then continue
    match token.toString.splitOn "-" with
    | [source, targets] =>
      let a ← lightID source
      if targets.isEmpty then
        g := g.insertIfNew a []
      else
        for target in targets.splitOn "," do
          let b ← lightID target
          g := addNeighbor (addNeighbor g a b) b a
    | _ => throw s!"expected ID-ID,ID,..., got '{token}'"
  return g

end Day06

def main (args : List String) : IO Unit := do
  let g ← IO.ofExcept (Day06.parseManual (← (← IO.getStdin).readToEnd))
  match args with
  | [] | ["1"] =>
    let some id := Day06.part1 g | throw (IO.userError "expected an odd square grid")
    IO.println id
  | ["2"] | ["2", "--example"] =>
    let survey := if args == ["2", "--example"] then Day06.exampleSurvey else Day06.personal
    let some (x, y) := Day06.part2 g survey
      | throw (IO.userError "expected a square grid with a unique target position under the survey")
    IO.println s!"{x},{y}"
  | _ => throw (IO.userError "usage: day06 [1|2 [--example]]")
