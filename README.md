# advent-of-code-2026

## Day 1 · Dusty Shed

Both parts count how often each container ID occurs. Part 1 multiplies the three
most common IDs. Part 2 multiplies the three least common IDs.

Run the example with Lean 4 and Lake installed.

```sh
lake exe day01 < examples/day01.txt     # Part 1: 186276
lake exe day01 2 < examples/day01.txt   # Part 2: 193050
```

To run either part on your personal input, replace `examples/day01.txt` with `inputs/day01.txt`.

### What Lean proves

For an inventory `xs`, `histogram xs i` counts the containers labeled `i`.
An empty inventory has count zero, a single container contributes one to its own ID,
and concatenating inventories adds their counts. The theorem `histogram_unique` proves
that these laws determine the histogram. Two lists have equal histograms exactly when
one is a permutation of the other.

The solver returns three IDs together with a proof of `IsExtremeTriple` before it
multiplies them. For Part 2, every chosen ID must occur strictly fewer times than
every unchosen ID in the input. Part 1 reverses that comparison. This permits a tie
between two winners and rules out a tie across the cutoff. [Lean definitions and proofs](DustyShed.lean)
