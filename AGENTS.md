# Repository guidelines

This repository pairs Advent of Code solutions in Lean 4 with articles explaining
their specifications, proofs, and worked examples. These conventions apply across
the repository. Day 1 is a working example of the layout.

## Adding or changing a day

- Keep the executable, puzzle-specific proofs, public example, Typst source,
  bibliography, and rendered PDF together in a zero-padded day folder such as
  `Day01/`. Add the executable to [lakefile.toml](lakefile.toml) so a root
  `lake build` checks the new day alongside the existing ones.
- Keep parsing and printing in the executable. Define the mathematical
  specification in terms of parsed values and prove the result the solver
  actually returns. State how the solver handles cases where the puzzle has
  no unique answer, when relevant.
- Put general definitions and lemmas that other days can use in [Shared](Shared/).
  Keep assumptions explicit and close each proof that the article presents as
  machine-checked. Use the toolchain pinned in [lean-toolchain](lean-toolchain).
- Follow the existing command-line convention. Read from standard input, select
  Part 1 by default, accept `1` or `2` for the requested part, and print the answer.
  Store personal inputs under the Git-ignored `inputs/` directory. Use the
  public example for reproducible commands in the article and README.

## Writing and checking the article

Use [Day 1's article](Day01/article.typ) as the authoring example. Import the
[shared Typst style](typesetting/article.typ) for page layout, formal statements,
proofs, and cross-references. Keep the exposition and references with the day.
Explain the problem using a worked example, state the theorem and its assumptions,
and walk through the proof using the names readers can find in the Lean source.
Distinguish the theorem's general guarantee from results of individual runs.

Run the commands below from the repository root, substituting the day being
changed. Compare both outputs with the worked example. Day 1 should produce
`186276` and `193050`, respectively.

```sh
lake build
lake exe day01 1 < Day01/example.txt
lake exe day01 2 < Day01/example.txt
typst compile --root . Day01/article.typ
```

Inspect the rendered pages for equation breaks, table readability, and working
references. Include the regenerated PDF with its source and add the day to the
[README](README.md). When changing a shared module or template, rebuild the
days that import it.
