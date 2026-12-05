import RhythmicFactory

namespace Day05

private def decimal (s : String) : Except String Decimal :=
  if h : s.isNat then .ok ⟨s, h⟩ else .error s!"expected decimal digits, got '{s}'"

private def natural (s : String) : Except String Nat :=
  s.toNat?.elim (.error s!"expected a natural number, got '{s}'") .ok

private def parseButton (token : String) : Except String Button := do
  unless token.startsWith "[" && token.endsWith "]" do
    throw s!"expected a bracketed button, got '{token}'"
  let label := ((token.drop 1).dropEnd 1).toString
  if label == "oct" then return .oct
  if label == "bksp" then return .bksp
  if label.startsWith "*" then return .multiply (← natural (label.drop 1).toString)
  if label.startsWith "/" then
    let n ← natural (label.drop 1).toString
    if h : 0 < n then return .divide ⟨n, h⟩ else throw "division by zero"
  match label.splitOn "->" with
  | [a, b] => return .replace (← decimal a) (← decimal b)
  | [a] => return .append (← decimal a)
  | _ => throw s!"invalid replacement '{token}'"

def parseKeys (input : String) : Except String (List Button) := do
  let tokens := (input.split Char.isWhitespace).toList.filter (!·.isEmpty)
  tokens.mapM fun token ↦ parseButton token.toString

end Day05

def main (args : List String) : IO Unit := do
  let solve : List Day05.Button → Nat ← match args with
    | [] | ["1"] => pure Day05.boundedSum
    | ["2"] => pure Day05.closureSum
    | _ => throw (IO.userError "usage: day05 [1|2]")
  match Day05.parseKeys (← (← IO.getStdin).readToEnd) with
  | .ok keys => IO.println (solve keys)
  | .error msg => throw (IO.userError msg)
