#import "../typesetting/article.typ": article, statement, proof, numbered, listing

#show: article.with(
  title: "When blue follows blue",
  subtitle: "Following and rearranging a program on a periodic track",
  short-title: "The first strictly later waypoint",
  series: "Advent of Code 2026 · Day 2 · Fulminating Farmland",
  keywords: ("modular arithmetic", "induction", "Lean 4"),
  abstract: [
    A robot follows a word of color instructions on a track with six repeating
    waypoints. A repeated instruction sends it forward one full lap. We derive
    a formula for the first eligible waypoint on a track of any positive period,
    then prove in Lean that folding this formula over the program gives the
    unique endpoint permitted by the movement rule. When the instructions may
    be reordered, ranking each color by its distance from red gives a single
    ordering that realizes the longest available step at every turn.
  ],
)

= Reading one lap

Number the waypoints from zero, starting at red. Orange, yellow, green, blue
and violet occupy positions one through five, and red reappears at six.
At each instruction the robot moves forward to the first waypoint of the
requested color @farmland. Consider the two consecutive blue instructions
in the public program `obbvb`. The first takes the robot to position four.
The second takes it to ten, because the blue waypoint at four is already
under its wheels.

#figure(
  table(columns: (1.6fr,) + (1fr,) * 6, align: (left,) + (center,) * 6,
    stroke: none, inset: (x: 3pt, y: 5pt),
    table.hline(stroke: 0.7pt),
    table.header([*Instruction*], [Start], [`o`], [`b`], [`b`], [`v`], [`b`]),
    table.hline(stroke: 0.35pt),
    [Position], [0], [1], [4], [10], [11], [16],
    [Step length], [—], [1], [3], [6], [1], [5],
    table.hline(stroke: 0.7pt),
  ),
  kind: table, caption: [The five forward steps sum to the final position, 16.],
) <trace>

= Which lap contains the target?

Let $n>0$ be the period. Divide the current position $p$ by $n$ to obtain its
lap number $a$ and its phase $s$, so $p=n a+s$ with $0 ≤ s < n$.
An instruction names a phase $c$ with $0 ≤ c < n$. Each lap has exactly one
waypoint of phase $c$. On the current lap it lies ahead precisely when $s<c$.
Writing $N(p,c)$ for the next position gives

#numbered[$ N(p,c) = cases(n a + c & "if" s < c, n(a+1) + c & "if" c ≤ s). $ <next>]

Equality in the second branch accounts for the six-unit step in @trace. It
also explains why a first instruction of `r` takes the robot from zero to six.

#pagebreak()

= From one instruction to the whole program

#statement([Lemma], name: [First eligible waypoint])[
  The value $N(p,c)$ in @next is the least natural number $q>p$ whose
  remainder modulo $n$ is $c$.
] <first>

#proof[Every waypoint of phase $c$ has the form $n j+c$ for a lap number $j$.
Laps before $a$ end before $p$. If #box[$s<c$], lap $a$ itself supplies an eligible
waypoint. If #box[$c≤s$], that waypoint has already been reached or passed, and lap
#box[$a+1$] supplies the first eligible one. Forward motion, the requested phase and
minimality are precisely the three clauses of `IsNext` in `Shared/Cyclic.lean`.
The Lean proof is `next_spec`.]

For a list of instructions $w$, write $E(p,w)$ for the result of starting at
$p$ and applying $N$ once per instruction from left to right. This is the
definition of `endpoint` in `Day02/FulminatingFarmland.lean`. The independent
relation `Route` describes legal runs. An empty program stays put. For a
nonempty program, the first step must satisfy `IsNext` and the remaining run
must follow the remaining instructions.

#statement([Theorem], name: [Unique endpoint])[
  For every starting position $p$, finite six-color program $w$ and position
  $r$, a legal run from $p$ following $w$ ends at $r$ if and only if $r=E(p,w)$.
] <route>

#proof[Induct on $w$, allowing the starting position to vary. For the empty
list both definitions give $p$. For a first instruction $c$, @first supplies a
legal step to $N(p,c)$. Any legal first step ends there as well, since two
least eligible positions must be equal. The induction hypothesis then
identifies the endpoint of the remaining instructions. Conversely, the step
to $N(p,c)$ followed by that legal remaining run realizes the computed
endpoint. Lean checks both directions in `route_iff_endpoint`.]

== Reproducing Part 1

Since every step is forward and the start is zero, final position equals total
distance. The following commands build the proof and reproduce @trace.
#listing("lake build\nlake exe day02 1 < Day02/example.txt")
The example prints 16. On the supplied 1,078-instruction program, the robot
enters 661 new laps and ends on green, phase three. These two observations
give #box[$6 times 661 + 3 = 3969$], in agreement with the executable.

#pagebreak()

= Choosing the longest remaining step

Part 2 allows the robot to rearrange its instructions. At each turn it must
choose the color that takes it farthest from its current waypoint @farmland.
From red the distances to red, violet, blue, green, yellow and orange are
$6,5,4,3,2,1$, respectively. Call this initial distance the *rank* of a color.
In the public program `rybryb`, red has the highest available rank. After
one red instruction, the next red is again six steps away.

#figure(
  table(columns: (1.6fr,) + (1fr,) * 6, align: (left,) + (center,) * 6,
    stroke: none, inset: (x: 3pt, y: 5pt),
    table.hline(stroke: 0.7pt),
    table.header([*Instruction*], [`r`], [`r`], [`b`], [`b`], [`y`], [`y`]),
    table.hline(stroke: 0.35pt),
    [Step length], [6], [6], [4], [6], [4], [6],
    [Position], [6], [12], [16], [22], [26], [32],
    table.hline(stroke: 0.7pt),
  ),
  kind: table, caption: [Reordering `rybryb` consumes both copies of each color.],
) <greedy-trace>

#statement([Theorem], name: [Greedy rearrangement])[
  Sorting the instructions by decreasing rank preserves their multiplicities
  and takes the longest available step at every turn from red.
] <greedy>

#proof[Suppose the current color has rank $a$ and every remaining rank is at
most $a$. This holds initially because red has rank six. For a candidate of
rank $b≤a$, a full lap would return to the current color. The target occurs
$a-b$ steps before that return, so its forward distance is $6-a+b$. This
also covers equality, which gives six steps. The distance increases strictly
with $b$, so the first color in descending order makes the longest step.
On landing, its rank bounds every rank still left. Induction exhausts the
sorted program, and sorting is a permutation of the original instructions.
Lean proves the distance identity in `next_add_rank` and both claims of the
theorem in `rearrange_spec`.]

== Checking the total distance

For a nonempty program of length $m$, let $a_i$ be the rank of instruction
$i$ in greedy order and set $a_0=6$ for the starting color. Summing the steps
cancels every intermediate rank.
#numbered[$ sum_(i=1)^m (6-a_(i-1)+a_i) = 6m - 6 + a_m. $ <sum>]
In @greedy-trace the final rank is two, giving #box[$6 times 5 + 2 = 32$].
Run the example with the same executable as Part 1.
#listing("lake exe day02 2 < Day02/example-part2.txt")
The supplied program ends its greedy run on orange, rank one. Its 1,078
instructions therefore give #box[$6 times 1077 + 1 = 6463$].

#set text(size: 9.5pt)
Manuscript preparation used the scientific-writing workflow in @skills.
#bibliography("references.bib", title: [References], style: "springer-lecture-notes-in-computer-science")
