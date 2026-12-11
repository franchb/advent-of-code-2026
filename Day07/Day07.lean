import LavaFlows.Equations

namespace Day07

private def placeName (s : String) : Except String String :=
  if !s.isEmpty && s.toList.all Char.isUpper then .ok s
  else .error s!"expected a location name, got '{s}'"

private def coordinate (s : String) : Except String Rat := do
  let n? := if s.startsWith "+" then
    (s.drop 1).toString.toNat?.map Int.ofNat
  else s.toInt?
  let some n := n? | throw s!"expected an integer, got '{s}'"
  return (n : Rat)

private def point (s : String) : Except String Point := do
  let [x, y] := s.splitOn "," | throw s!"expected two comma-separated coordinates, got '{s}'"
  return (← coordinate x, ← coordinate y)

private def parseRules (acc : List Rule) : List String → Except String (List Rule)
  | [] => .ok acc.reverse
  | name :: "is" :: "at" :: p :: rest => do
    parseRules (⟨← placeName name, .fixed (← point p)⟩ :: acc) rest
  | name :: "is" :: "between" :: a :: "and" :: b :: rest => do
    parseRules (⟨← placeName name, .between (← placeName a) (← placeName b)⟩ :: acc) rest
  | name :: "is" :: d :: "from" :: base :: rest => do
    parseRules (⟨← placeName name, .offset (← placeName base) (← point d)⟩ :: acc) rest
  | token :: _ => .error s!"invalid location instruction starting at '{token}'"

/-- Instructions have fixed arity and can be separated by any whitespace. -/
def parseManual (input : String) : Except String (List Rule) :=
  parseRules [] ((input.split Char.isWhitespace).filterMap
    (fun word ↦ if word.isEmpty then none else some word.toString)).toList

end Day07

def main (args : List String) : IO Unit := do
  let (solve, failure) ← match args with
    | [] | ["1"] => pure (Day07.part1, "SHOVEL has no unique forward-derived position")
    | ["2"] => pure (Day07.part2, "the instructions do not determine a unique position for X")
    | _ => throw (IO.userError "usage: day07 [1|2]")
  let rules ← IO.ofExcept (Day07.parseManual (← (← IO.getStdin).readToEnd))
  let some (x, y) := solve rules | throw (IO.userError failure)
  IO.println s!"{x},{y}"
