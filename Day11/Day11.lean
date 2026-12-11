import SprawlingWarehouse.Fibres

namespace Day11

private def integer (s : String) : Except String Int :=
  s.toInt?.elim (.error s!"expected an integer, got '{s}'") .ok

private def parseGuard : List String → Except String Guard
  | [] => .ok .always
  | ["if", "acc", "<", t] => Guard.below <$> integer t
  | ["if", "acc", ">", t] => Guard.above <$> integer t
  | _ => .error "expected 'if acc < Y' or 'if acc > Y'"

private def parseInstruction : List String → Except String Instruction
  | "acc" :: "=" :: "acc" :: "+" :: n :: cond => do
    return ⟨.add (← integer n), ← parseGuard cond⟩
  | "acc" :: "=" :: n :: "-" :: "acc" :: cond => do
    return ⟨.reflect (← integer n), ← parseGuard cond⟩
  | _ => .error "expected 'acc = acc + X' or 'acc = X - acc'"

def parseProgram (input : String) : Except String (List Instruction) := do
  let mut program := #[]
  for (line, index) in input.lines.toList.zipIdx do
    let tokens := (line.split Char.isWhitespace).filterMap
      (fun token ↦ if token.isEmpty then none else some token.toString) |>.toList
    unless tokens.isEmpty do
      match parseInstruction tokens with
      | .ok i => program := program.push i
      | .error msg => throw s!"line {index + 1}: {msg}"
  return program.toList

end Day11

def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["1"] || args == ["2"] do
    throw (IO.userError "usage: day11 [1|2]")
  let program ← IO.ofExcept (Day11.parseProgram (← (← IO.getStdin).readToEnd))
  if args == ["2"] then IO.println (Day11.part2 program)
  else IO.println (Day11.part1 program)
