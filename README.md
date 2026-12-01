# Advent of Code 2026 in Lean 4

Each day pairs an executable Lean solution with a mathematical specification
and a typeset article that explains the proof. From the repository root, run
`lake build` to check the proofs and build the solvers with the
[pinned Lean toolchain](lean-toolchain).

## Day 1 · Dusty Shed

Both parts count how often each container ID occurs. Part 1 multiplies the three
most common IDs. Part 2 multiplies the three least common IDs.

Read the [illustrated proof and worked example](Day01/article.pdf) or edit the
[Typst source](Day01/article.typ). The [executable](Day01/Day01.lean),
[selection proof](Day01/DustyShed.lean), and [example input](Day01/example.txt)
live together in the day folder. The [shared histogram library](Shared/Histogram.lean)
contains the laws for counting and permutation.

Run the example with Lean 4 and Lake installed.

```sh
lake exe day01 < Day01/example.txt     # Part 1: 186276
lake exe day01 2 < Day01/example.txt   # Part 2: 193050
```

To run either part on your personal input, replace `Day01/example.txt` with `inputs/day01.txt`.

### Typesetting the article

From the repository root, run `typst compile --root . Day01/article.typ`.
Typst writes `Day01/article.pdf`. For a live rebuild while editing, use
`typst watch --root . Day01/article.typ`.

Each day supplies its title, abstract, text, and bibliography. The
[shared Typst style](typesetting/article.typ) sets the page, typography, and
theorem numbering. To apply it to another day, reuse the import and
`#show: article.with(...)` at the top of [Day 1](Day01/article.typ).
Bibliographic citations resolve against the day's [BibTeX file](Day01/references.bib).

### What Lean proves

For an inventory `xs`, `histogram xs i` counts the containers labeled `i`.
An empty inventory has count zero, a single container contributes one to its own ID,
and concatenating inventories adds their counts. The theorem `histogram_unique` proves
that these laws determine the histogram. Two lists have equal histograms exactly when
one is a permutation of the other.

The solver returns three IDs together with a proof of `IsExtremeTriple` before it
multiplies them. For Part 2, every chosen ID must occur strictly fewer times than
every unchosen ID in the input. Part 1 reverses that comparison. This permits a tie
between two winners and rules out a tie across the cutoff.

## Adding another day

Follow the [repository guidelines](AGENTS.md) for the day folder, Lake target,
shared code, and article. Include a public example so readers can reproduce the
solution from a fresh checkout.
