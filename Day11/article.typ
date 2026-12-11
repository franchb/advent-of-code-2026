#import "../typesetting/article.typ": article, statement, proof, listing

#show: article.with(
  title: "Where is item 2026?",
  subtitle: "Forward weights and backward tests for integer programs in Lean 4",
  short-title: "Where is item 2026?",
  series: "Advent of Code 2026 · Day 11 · Sprawling Warehouse",
  keywords: ("finite fibres", "pushforward", "pullback", "step functions", "Lean 4"),
  abstract: [
    The warehouse asks where input 2026 goes and how many inputs end at 2026.
    Both questions concern one map with finite fibres. Weights travel forward
    by summation along its fibres, while a test on the output travels backward
    by composition. We prove that the two operations give the same count at
    any cut in the program. In the public example, four intermediate values
    account for all forty locations. Lean verifies the cut formula for weights
    represented by finitely many jumps and proves the executable's count exact.
  ],
)

= Twelve lines in the forward direction

The warehouse keeps its hard copy of $pi$ under item number 2026. The
manager first asks us to load 2026 into the accumulator and read the program
from top to bottom.
On each line, test the optional condition against the current value. If it
passes, perform the assignment. With no condition, always perform it @warehouse.

#let lines = read("example.txt").trim().split("\n")
#let trace = (2026, -488, -488, 25, 25, 3912, 861, 861, 3904, 3904, 3904, 3545)
#figure(table(
  columns: (auto, auto, auto), align: (right, left, right),
  stroke: none, inset: (x: 8pt, y: 3.2pt),
  table.hline(stroke: 0.7pt),
  table.header([*Line*], [*Instruction*], [*Accumulator after*]),
  table.hline(stroke: 0.4pt),
  ..lines.enumerate().map(((i, line)) => (
    str(i + 1), raw(line), $#trace.at(i)$,
  )).flatten(),
  table.hline(stroke: 0.7pt),
), caption: [The public program, starting at 2026. Repeated values mark skipped assignments.]) <trace>

The second line of @trace computes $1538 - 2026 = -488$. The third line
then tests whether $-488 > 1055$, so it leaves the
register alone. Lines 6 and 7 both execute. Their two reflections take
$25$ to $3912$ and then to $861$. The last line subtracts 359 from 3904,
giving the Part 1 output *3545*.

Equality also matters. Starting at 90, `acc = acc + 10 if acc < 100`
produces 100. A second copy of the same line leaves 100 in the register. In
Lean, `Guard.Holds` uses the strict order on `Int` for both comparisons.

#pagebreak()
= A program as a map

Write $x$ for the incoming integer. The two unconditional updates are
the translation $x ↦ x+a$ and the reflection $x ↦ b-x$.
A guard $G$ selects between the update $u$ and the identity. The result
is $u(x)$ when $G(x)$ holds and $x$ otherwise. The distinction matters
when interpreting a whole program. For example, reflecting about 5 only
when $x>5$ sends both 3 and 7 to 3. Once those inputs coincide, every
subsequent instruction sees the same value.

The executable folds `step` over the parsed list of instructions.
In the relational description, `Step` permits addition or
reflection if the guard holds, and a skip if it fails. The relation
`Executes` joins these single-line transitions in program order.

#statement([Theorem], name: [Agreement of the two semantics])[
  For every parsed program $P$ and integers $x,y$, `Executes P x y` holds
  exactly when `run P x = y`. In particular, input 2026 has one final value.
]
#proof[
  For one instruction, split on its guard. A true guard determines the
  result from the operation. A false guard forces the outgoing value to equal
  the incoming one. This is `step_iff`. For the empty program, both
  descriptions return $x$. For a nonempty program, the single-line lemma
  fixes the intermediate value. Apply the induction hypothesis to the
  remaining program at that value. Lean proves both directions in
  `executes_iff` and specializes the result to 2026 in `part1_spec`.
]

== Why program order survives composition

Let $F_P$ send an initial integer to its value after program $P$. If $P Q$
means “read $P$, then $Q$,” the empty program and concatenation obey
$ F_epsilon = "id", quad F_(P Q) = F_Q compose F_P. $
The rightmost function acts first. Starting from 25 in @trace, lines 6 and 7
give $4773 - (3937 - 25) = 861$. In reverse order, line 7 tests 25 and
skips its reflection. Line 6 then gives $3937 - 25 = 3912$.

Instruction lists form a free monoid under concatenation. Their action on
the integers is determined by the empty program, single lines, and the
composition law. To see uniqueness, split any nonempty list into its first
line and its suffix and apply the law recursively. The theorem
`run_append` proves the composition law, and `run_unique` specializes
the repository's `Shared.Kleisli.foldlM_unique` to the identity monad.
In categorical terms, take one object for the accumulator type and one
generating arrow for each possible instruction. The paths in this category
are programs. The interpreter is the functor that sends the object to $ZZ$,
each instruction to its guarded map, and each path to its composite @leinster.

For the supplied 154-line program, 111 assignments execute. The final
addition takes 74,045,431 to *74,046,096*. To reproduce the public run, use

#listing("lake exe day11 1 < Day11/example.txt")

#pagebreak()
= How many inputs lead to 2026?

The warehouse manual identifies the input as a location ID and the output
as an item number. Locations range over all integers. The _fibre_ of a
program $P$ over $y$ is the set of inputs $x$ for which $F_P (x) = y$.
Part 2 asks for the size of the fibre over 2026 @warehouse.

One instruction already shows why a fibre can have several members.
For a guarded update $u$, the executed branch has one candidate predecessor,
$u^(-1)(y)$, and the skipped branch has candidate $y$. Test the guard at
each candidate. The executed branch needs its guard true and the skipped
branch needs its guard false, so they cannot both contribute the same
input. A translation by $a$ has inverse $y ↦ y-a$. A reflection about
$b/2$ is its own inverse, $y ↦ b-y$. Thus each line has at most two
predecessors per output. Working backward for $n$ lines gives at most $2^n$
inputs in any fibre, even though the set of location IDs is infinite.

In @trace, line 12 subtracts 359. Its input must be 2385 to finish at 2026.
Line 11 could have arrived there in two ways. At 2384 its guard holds and
the reflection gives $4769-2384=2385$. At 2385 the strict guard fails and
the accumulator stays put. Continuing backwards gives the following sets.

#figure(table(
  columns: (auto, auto, auto), align: (left, left, right),
  stroke: none, inset: (x: 9pt, y: 3pt), table.hline(stroke: 0.7pt),
  table.header([*Lines still to execute*], [*Possible incoming values*], [*Count*]),
  table.hline(stroke: 0.4pt),
  [12], [2385], [1],
  [11–12], [2384, 2385], [2],
  [10–12], [2384, 2385], [2],
  [9–12], [2380, 2381, 2384, 2385], [4],
  [8–12], [2380, 2383, 2384], [3],
  table.hline(stroke: 0.7pt)), caption: [Backward evaluation of the public example for target 2026.])

Line 8 explains the decrease from four possibilities to three. It increments
only values strictly above 2380. The output 2381 has no predecessor because
2380 stays at 2380 and 2381 advances to 2382. Reversing all twelve lines
leaves *40* distinct starting locations, the smallest 412 and the largest 507.
Can we recover forty without tracing all the way back to those locations?

== Push the counts forward

Let $m(y)$ count how many starting locations reach $y$ after a prefix.
Initially $m(y)=1$ everywhere. Write $[Q]$ for 1 when $Q$ holds and 0
otherwise. An instruction with guard $G$ and update $u$ transports the counts
by the rule
$ m'(y) = [G(u^(-1)(y))] m(u^(-1)(y)) + [not G(y)] m(y). $
This is the pushforward of counting measure evaluated at a singleton.
It uses the same two candidates as the backward calculation. For the first
public line, inputs less than 460 move right by 48 and the others stay.
Outputs from 460 through 507 have two origins each. Everywhere else the
multiplicity is one.

#pagebreak()
= Counting at a cut in the program

Consider the category of sets and maps with finite fibres. Identities have
singleton fibres. The fibre of $g compose f$ over $z$ is the disjoint union
of the fibres of $f$ over the finitely many $y$ with $g(y)=z$. This proves
closure under composition and explains how to count by intermediate values.

For an arrow $f : X -> Y$, give each $x$ an integer weight $m(x)$. A _test_
$phi$ assigns an integer to each $y$ and vanishes outside a finite set. Define
the _pushforward_ of a weight and the _pullback_ of a test by
$ (f_"!" m)(y) = sum_(x : f(x)=y) m(x), quad
  (f^* phi)(x) = phi(f(x)). $
Adding weights or tests pointwise commutes with these operations.
Disjoint union gives $(g compose f)_"!" = g_"!" compose f_"!"$.
Substitution gives $(g compose f)^* = f^* compose g^*$. Identities act
as identities in both cases. Thus weights and tests define functors to
abelian groups, one covariant and the other contravariant.

The pairing $⟨m, phi⟩_X$ sums $m(x) phi(x)$ over the support of $phi$.

#statement([Theorem], name: [Pairing weights with tests])[
  For any map $f : X -> Y$ with finite fibres, any integer weight $m$ on
  $X$, and any finitely supported test $phi$ on $Y$,
  $ ⟨f_"!" m, phi⟩_Y = ⟨m, f^* phi⟩_X . $
] <pairing>
#proof[
  Expand the left side. Each $y$ in the support of $phi$ contributes
  $m(x) phi(y)$ once for each $x$ with $f(x)=y$. Together these fibres
  form the finite support of $f^* phi$. Replacing $y$ by $f(x)$ in each
  summand gives the right side. Finiteness of these sums allows the
  initial weight to be one everywhere on $ZZ$.
]

== Four intermediate states account for forty locations

Let $delta_a$ be one at $a$ and zero elsewhere. Part 1 transports a single
unit of weight, $(F_P)_"!" delta_a = delta_(F_P (a))$, with $a=2026$.
For Part 2, start from the constant weight $bold(1)$ and test for output $t=2026$.
If $H$ runs the prefix and $G$ runs the suffix, @pairing gives
$ ((G compose H)_"!" bold(1))(t)
   = ⟨H_"!" bold(1), G^* delta_t⟩ . $
At the cut after line 8 of @trace, the backward test selects four states.
The prefix supplies the number of starting locations that reach each one.

#figure(table(
  columns: (auto, auto, auto, auto, auto), align: (left, right, right, right, right),
  stroke: none, inset: (x: 8pt, y: 3pt), table.hline(stroke: 0.7pt),
  [*State after line 8*], [2380], [2381], [2384], [2385],
  [*Starting locations*], [8], [0], [16], [16],
  table.hline(stroke: 0.7pt)), caption: [Prefix weights where the suffix test equals one.])

State 2381 passes the suffix test but line 8 can never produce it. The
four weights sum to $8+0+16+16=40$. Move the cut one line later. Line 9
sends the eight origins at 2380 to 2385, joining the sixteen already
there. The same count is now $16+24=40$.

The Lean lemma `eval_append_at_cut` proves the cut formula for every
prefix, suffix, target, and initial weight represented by a step function.
It splits the fold at the cut and applies `eval_program` to the suffix.

#pagebreak()
= Counting by the jumps

The first public instruction changes a constant multiplicity into the function
$ m(y) = 1 + [y >= 460] - [y >= 508]. $
Two thresholds describe the entire integer line. More generally,
`Shared.StepFunction` stores a left-tail value $B$ and a finite list of
jumps $(c,delta)$. Its value at $y$ is
$ B + sum_((c,delta) in J) delta [y >= c]. $
Adding functions concatenates the lists and adds the left-tail values.
Repeated thresholds are allowed because their contributions add.

A translation by $a$ moves a jump at $c$ to $c+a$. For a reflection
$x ↦ b-x$, the condition $b-y >= c$ holds through $y=b-c$ inclusive.
Thus the reflected contribution is $delta - delta [y >= b-c+1]$. The
$+1$ marks the first integer _after_ the reflected boundary.

A guard splits the old function at a cut $c$. For $x<t$ take $c=t$,
and for $x>t$ take $c=t+1$. Let $h=m(c-1)$. The lower piece keeps the
left tail and jumps below $c$, then inserts a jump of $-h$ at $c$ to
reach zero. The upper piece starts at zero, inserts $+h$ at $c$, and
keeps the old jumps at or above the cut. Transport the enabled piece
and add back the skipped piece. Every old jump goes to just one side.

#statement([Theorem], name: [Exact fibre count])[
  For every parsed program, the number printed by Part 2 is the length of a
  list of distinct integers containing exactly the locations that produce 2026.
]
#proof[
  In `SprawlingWarehouse.Fibres`, `mem_locations` identifies the recursive
  predecessor list with the fibre. Distinct intermediate outputs have disjoint
  predecessor sets because execution is deterministic. Together with the
  disjoint guard branches, this proves `locations_nodup`.
  Let $E$ evaluate a jump representation and $J_P$ update it by folding
  `push` over $P$. The theorem `eval_program` proves pointwise that
  $ E(J_P (j)) = (F_P)_"!" (E(j)). $
  Its induction step sums over the predecessors of each intermediate value.
  Thus folding the compact representation implements the pushforward in
  @pairing. Giving every integer weight one makes the sum at 2026 the
  fibre's length, as stated by `countLocations_eq_length` and `part2_spec`.
]

The executable uses the jump representation. The theorem `jump_bound`
bounds its growth by two entries per instruction. Each line takes a constant
number of passes over the current entries, giving $O(n^2)$ integer operations
for $n$ lines. On the supplied program, 86 guarded instructions produce 172
entries after 154 lines. Evaluating
them at 2026 yields *211,809,317,128,816* locations. To reproduce the public count, run

#listing("lake exe day11 2 < Day11/example.txt")
#set text(size: 9.5pt)
#bibliography("references.bib", title: [References], style: "springer-lecture-notes-in-computer-science")
