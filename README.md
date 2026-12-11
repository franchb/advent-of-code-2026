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

## Day 2 · Fulminating Farmland

Part 1 follows a program on a track of six repeating colors. Asking for the
current color advances a full lap. Starting at red, the public program
`obbvb` visits positions 1, 4, 10, 11, and 16.

Part 2 rearranges the same instructions, choosing the longest available step
at each turn. Starting from red, this groups the colors in the order red,
violet, blue, green, yellow, orange. The public program `rybryb` becomes
`rrbbyy` and travels 32. The Lean theorem `rearrange_spec` proves that the
rearrangement preserves every instruction and obeys the greedy rule.

The [worked example and proof](Day02/article.pdf) derives the next waypoint
from its lap and phase. The [shared cyclic-track lemma](Shared/Cyclic.lean)
proves that this is the first eligible waypoint. The [route theorem](Day02/FulminatingFarmland.lean)
proves that the [executable](Day02/Day02.lean) computes the unique legal endpoint.

```sh
lake exe day02 1 < Day02/example.txt   # 16
lake exe day02 2 < Day02/example-part2.txt   # 32
typst compile --root . Day02/article.typ
```

## Day 3 · Foggy Forest

Part 1 counts axis-aligned squares with a tree at each corner. Each square is
identified by its top-left row, column, and positive side length. The
[public example](Day03/example.txt) has four squares of side two and one of
side four. Trees between the corners are allowed.

The [illustrated article](Day03/article.pdf) follows the five squares through
the enumeration. The [Part 1 proof](Day03/FoggyForest.lean) shows that the
[solver](Day03/Day03.lean) counts each valid square exactly once.

Part 2 includes every rotation. In the [seven-by-seven example](Day03/example-part2.txt),
the four side midpoints of the outer square form a sixth square. The
[rotation proof](Day03/FoggyForest/Rotation.lean) shows how the four corners
uniquely determine a bounding box and two offsets, including the axis-aligned case.
The [quotient proof](Day03/FoggyForest/Quotient.lean) identifies all orderings
of those corners, proves the universal property for permutation-invariant
functions, and gives each resulting square exactly one index below the solver's answer.

```sh
lake exe day03 1 < Day03/example.txt   # 5
lake exe day03 2 < Day03/example-part2.txt   # 6
typst compile --root . Day03/article.typ
```

## Day 4 · Perilous Pier

Part 1 finds the shortest repeating instruction word consistent with the
visible colors of each barcode. A candidate period works exactly when
positions sharing a printer slot agree wherever both colors are known.
The six rows in the [public example](Day04/example.txt) individually cost
3, 2, 5, 4, 1, and 1 instructions.

The [article](Day04/article.pdf) illustrates a slot conflict and proves
why the first feasible length is optimal. The [Lean specification and
proofs](Day04/PerilousPier.lean) connect the [executable](Day04/Day04.lean)
to the [shared partial-assignment proof](Shared/PartialAssignment.lean).

Part 2 removes the line breaks and prints one continuous barcode. The
[second example](Day04/example-part2.txt) has 70 marks and needs 16
instructions. The article gives five pairs of visible marks that exclude
every shorter word. In Lean, `fits_append_iff` proves how the printer's
position carries across a fragment boundary.

Two universal properties connect these results. The [image factorization
proof](Shared/Factorization.lean) shows why the observed slots have a unique
coloring. The [free-monoid extension](Shared/Kleisli.lean) shows why the
action of one mark determines how every fragment acts. The [printer
semantics](Day04/PerilousPier/Semantics.lean) proves that a period passes
the executable's test exactly when some word of that length can read the
entire barcode from slot zero.

```sh
lake exe day04 1 < Day04/example.txt   # 16
lake exe day04 2 < Day04/example-part2.txt   # 16
typst compile --root . Day04/article.typ
```

## Day 5 · Rhythmic Factory

Two sequences of microwave button presses can produce the same display. Part 1
sums the distinct displays reachable from zero in at most three presses. Part 2
permits any number of presses on a four-digit screen. An overflowing press
leaves the display unchanged.

The [article](Day05/article.pdf) works through the [public keypad](Day05/example.txt)
and explains why the two sums count each reachable value once. The
[button semantics and sum theorems](Day05/RhythmicFactory.lean) use shared proofs
for [bounded words](Shared/Reachability.lean) and
[finite reachability](Shared/Reachability/Closure.lean).

```sh
lake exe day05 1 < Day05/example.txt   # 4268
lake exe day05 2 < Day05/example.txt   # 35332647
typst compile --root . Day05/article.typ
```

## Day 6 · Obscured Airfield

Two breadth-first searches from adjacent corners recover a coordinate chart for
the wire grid. Part 1 looks up its center. Part 2 fits the chart to three survey
points and finds the position of light 2026. The [article](Day06/article.pdf)
derives the distance formulas and works through the [public example](Day06/example.txt).
The [Lean proofs](Day06/ObscuredAirfield.lean) connect both answers to a chart
checked against every wire. The [Typst source](Day06/article.typ) includes the
diagram and bibliography.

```sh
lake exe day06 1 < Day06/example.txt             # 6
lake exe day06 2 --example < Day06/example.txt   # 12,22
lake exe day06 2 < inputs/day06.txt
typst compile --root . Day06/article.typ
```

The example flag selects the public survey and light 7. Plain `2` uses the
three coordinates from the puzzle and selects light 2026.

## Day 7 · Lava Flows

Part 1 follows [forward derivations](Day07/LavaFlows.lean) to find the shovel.
Part 2 treats the same clues as simultaneous rational equations. The
[elimination proof](Day07/LavaFlows/Equations.lean) shows that the returned
position of X agrees with every layout satisfying the clues, even when other
locations can move. The [article](Day07/article.pdf) works through the
[public shovel example](Day07/example.txt) and a
[constructed barrel example](Day07/example-part2.txt) with a cyclic dependency.

```sh
lake exe day07 1 < Day07/example.txt         # 10185,13797
lake exe day07 2 < Day07/example-part2.txt   # 8,6
typst compile --root . Day07/article.typ
```

## Day 8 · Word Pass

Part 1 extends a seed by appending reversed blocks. The [public example](Day08/example.txt)
starts its password on the final letter of step 10 and ends it in step 11.
The [Lean proof](Day08/WordPass.lean) shows that all stages covering the window
give the same answer and that two seed letters suffice for every finite request.
Part 2 adds $10^{14}$ to the start. The [random-access solver](Day08/WordPass/RandomAccess.lean)
finds each letter by tracing reversed copies back to the seed. Lean proves this
agrees with building the word at the shifted start. The [article](Day08/article.pdf)
works through both methods.

```sh
lake exe day08 1 < Day08/example.txt   # dceacbed
lake exe day08 2 < Day08/example.txt   # edebcaac
typst compile --root . Day08/article.typ
```

## Day 9 · Peaceful Parlor

Which traces on a damaged board can the printer already draw? The
[Lean solver](Day09/PeacefulParlor.lean) removes shapes whose ports disagree
with every candidate across an edge. The [fixed-point proof](Shared/DomainFilter.lean)
shows that filtering terminates. Every valid completion contains each trace
that contributes to the print time. The [article](Day09/article.pdf) compares
two complete repairs of the [public sketch](Day09/example.txt) and works
through the bill row by row. Part 2 rules out any choice that closes a loop
while traces remain outside it. The [single-circuit solver and proof](Day09/PeacefulParlor/Circuit.lean)
check the complete layout against the sketch and certify that every trace is
reachable from one starting cell.

```sh
lake exe day09 1 < Day09/example.txt   # 290521
lake exe day09 2 < Day09/example.txt   # 662985
typst compile --root . Day09/article.typ
```

## Day 10 · Icy Expanse

In Part 1, each instruction moves one robot into an empty neighboring cell. The
[Lean solver](Day10/IcyExpanse.lean) pairs robots with distinct shelters
using a [minimum-cost assignment](Shared/Assignment.lean), then certifies
a collision-free schedule that attains its cost. The [article](Day10/article.pdf)
derives the lower bound and works through a corridor where one robot initially
blocks another. In Part 2, all robots receive the same direction, even after
they enter a shelter. The [broadcast solver](Day10/IcyExpanse/Broadcast.lean)
searches the joint positions and [proves the shortest accepted word length](Shared/ShortestWord.lean).
The three [public regions](Day10/example.txt) need 28, 36, and 48 individual moves,
or 21, 16, and 34 broadcasts.

```sh
lake exe day10 1 < Day10/example.txt   # 48384
lake exe day10 2 < Day10/example.txt   # 11424
typst compile --root . Day10/article.typ
```

## Day 11 · Sprawling Warehouse

The [Lean interpreter](Day11/SprawlingWarehouse.lean) starts the accumulator at
2026 in Part 1. Each line tests its guard against the incoming value before
adding an offset or subtracting the accumulator from a constant. The [article](Day11/article.pdf)
traces the [public example](Day11/example.txt) to output 3545. Part 2 counts
all integer inputs that produce item 2026. The [counting solver and proof](Day11/SprawlingWarehouse/Fibres.lean)
transport multiplicities as [step functions](Shared/StepFunction.lean).
The public program has 40 such inputs.

```sh
lake exe day11 1 < Day11/example.txt   # 3545
lake exe day11 2 < Day11/example.txt   # 40
typst compile --root . Day11/article.typ
```

## Adding another day

Follow the [repository guidelines](AGENTS.md) for the day folder, Lake target,
shared code, and article. Include a public example so readers can reproduce the
solution from a fresh checkout.
