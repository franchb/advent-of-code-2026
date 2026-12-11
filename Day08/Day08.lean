import WordPass.RandomAccess

namespace Day08

structure Request where
  seed : String
  start : Nat
  width : Nat

private def parseNat (field token : String) : Except String Nat :=
  token.toNat?.elim (.error s!"expected a natural number for {field}, got '{token}'") .ok

def parseRequest (input : String) : Except String Request := do
  let words := ((input.split Char.isWhitespace).filterMap
    (fun word ↦ if word.isEmpty then none else some word.toString)).toList
  let ["Seed:", seed, "Password", "start:", start, "Password", "length:", width] := words
    | throw "expected Seed: WORD, Password start: N, and Password length: N"
  unless seed.toList.all Char.isAlpha do throw "expected a seed of letters"
  let start ← parseNat "Password start" start
  if start = 0 then throw "Password start is one-based"
  return ⟨seed, start, ← parseNat "Password length" width⟩

end Day08

def main (args : List String) : IO Unit := do
  let solve : List Char → Nat → Nat → Option (List Char) ← match args with
    | [] | ["1"] => pure Day08.part1
    | ["2"] => pure Day08.part2
    | _ => throw (IO.userError "usage: day08 [1|2]")
  let req ← IO.ofExcept (Day08.parseRequest (← (← IO.getStdin).readToEnd))
  let some letters := solve req.seed.toList req.start req.width
    | throw (IO.userError "the seed runs out before a complete source block can be copied")
  IO.println (String.ofList letters)
