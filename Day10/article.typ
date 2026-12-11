#import "../typesetting/article.typ": article, statement, proof, listing

#show: article.with(
  title: "How far to shelter?",
  subtitle: "Transport costs, monoid actions, and shortest words in Lean 4",
  short-title: "How far to shelter?",
  series: "Advent of Code 2026 · Day 10 · Icy Expanse",
  keywords: ("token graphs", "monoid actions", "synchronous products", "Lean 4"),
  abstract: [
    Three robots can reach shelter separately in 8, 8, and 12 moves. Why do
    they need 21 commands when each command reaches all three? Individual
    commands add the costs of paths. Broadcasting the same word to robots in
    separate corridors restricts their actions along a diagonal map. A word
    succeeds precisely when every robot accepts it. Projecting onto two robots
    explains the bound of 21. Lean checks optimality in both command models.
  ],
)

= Three robots under the ice

In the first public region, three robots (`@`) must reach three shelters (`S`).
A move crosses one horizontal or vertical edge onto an empty floor tile.
Crystals (`#`) are walls, and a shelter can hold one robot. The goal is a
single configuration in which every robot is sheltered @icy.

#figure(raw(read("example.txt").split("\n\n").first(), block: true),
  caption: [The first public region. Each robot can reach exactly one shelter.]) <map>

Trace the left robot down four cells and right four cells. Its endpoint is
four rows and four columns from its start, so eight instructions are also
necessary. The middle robot can take four steps right and four down. For the
last robot, the vertical wall near the shelter forces a detour. A
breadth-first search from that shelter reaches the robot in layer twelve.

#figure(table(
  columns: (auto, auto, auto), align: (left, left, right), stroke: none,
  inset: (x: 9pt, y: 3pt), table.hline(stroke: 0.65pt),
  table.header([*Robot*], [*One shortest route*], [*Instructions*]),
  table.hline(stroke: 0.4pt),
  [Left], [`DDDDRRRR`], [8],
  [Middle], [`RRRRDDDD`], [8],
  [Right], [`DDDDRRUURRDD`], [12],
  table.hline(stroke: 0.65pt)),
  caption: [Directions are listed in execution order. The three routes occupy disjoint corridors.])

The robot routes in @map can be executed one after another. Each instruction
advances just one robot, so the region costs $8+8+12=28$. The other two
public regions require 36 and 48 instructions. The puzzle requests the
product across regions. Multiplying $28 dot 36 dot 48$ gives *48,384*.

For a broadcast, all three robots hear the same direction, including any
robot already in shelter. The longest individual trip gives a lower bound
of 12 broadcasts. Why is even that bound nine commands short? We first
account for the cost of individual moves, then use projections to find the
pair of robots responsible for the difference.

#pagebreak()
= Individual moves as transport

Take the walkable cells as vertices of a graph $G$. A configuration of $m$
robots is an $m$-element subset of its vertices. Two configurations are
adjacent when one occupied vertex moves along an edge to an empty vertex.
This is the _token graph_ of $G$ @tokens. Lean records the positions as a list
so that a proof of `Step` can identify the robot that moved. Any injection
from robots into shelters is permitted as the final placement.

For a shelter $g$, a breadth-first wave marks $g$ with zero, its unvisited
neighbors with one, and so on. Write $d(p, g)$ for the resulting distance
from cell $p$, taking value $infinity$ outside the component of $g$. Given
starting cells $p_1, ..., p_m$, the assignment cost is
$ C = min_sigma sum_(i=1)^m d(p_i, sigma(i)), $
where $sigma$ ranges over injections into the shelters. In this discrete
transport problem each robot supplies one unit, each shelter can receive
one unit, and shipping a unit across one edge costs one move. In Lean,
`Shared.Assignment.best` tries each reachable shelter for the first robot,
removes it from the available list, and solves for the remaining robots.
Equal minimum costs use the first assignment in input order.

#statement([Proposition], name: [Every schedule pays the assignment bound])[
  If a legal schedule ends with all robots in distinct shelters after $n$
  instructions, the search finds an assignment of cost at most $n$.
] <lower>
#proof[
  At the end, assign each robot its occupied shelter. This costs zero.
  Read the schedule backwards, keeping those particular shelters assigned.
  Undoing one move from $p$ to $q$ changes only one summand. For its
  assigned shelter $g$, the distance labels satisfy
  $ d(p, g) <= 1 + d(q, g). $
  Whenever the right side is finite, the predecessor also has a finite
  label. Thus undoing $n$ moves produces an assignment at the start
  whose cost is at most $n$. Taking the cheapest assignment can only
  lower that cost.
]

Lean checks the zero labels and the displayed edge inequality on the parsed
floor graph. `zero_assignment` covers the terminal case. `step_bound` takes
one step backwards and `run_bound` iterates it. The shared lemma `best_le`
bounds the result of minimizing over assignments. Each feasible first choice
occurs in the search, and induction bounds the cost of its remaining choices.

== A corridor where order matters

Consider the constructed one-row map `@@SS`, with cells numbered 0 through 3.
Pairing the robots with shelters 2 and 3 costs four moves. The robot at 0
cannot immediately follow the edge to 1. One legal schedule visits the
following occupied sets.
$ {0,1} → {0,2} → {1,2} → {1,3} → {2,3}. $
It pays exactly four, so @lower also proves this schedule optimal.

#pagebreak()
= Executing the bound

For each assigned pair, `pathTo` follows neighbors one step closer to the
shelter. Keep every directed edge in these paths with its multiplicity.
A robot can consume a copy when it occupies the source and the destination
is empty. In the corridor example, two different robots consume the edge
from 1 to 2.

At each cell, outgoing minus incoming flow equals current minus target
occupancy. Executing an edge preserves this balance. Suppose the paths of a
minimum assignment contained a directed cycle. Removing it would preserve
the balances, and decomposing the remaining flow into paths from excess to
deficit cells would yield a cheaper assignment. Robots already at targets
can stay there.
In an acyclic flow, any nonempty remainder contains a path from an excess
cell to a deficit cell. It starts occupied and ends empty, so some edge on
it is a legal next move.

#statement([Theorem], name: [Certified minimum])[
  When `regionMinimum` returns $k$, a legal schedule of length $k$ reaches a safe
  configuration, and every schedule reaching such a configuration has length
  at least $k$.
] <minimum>
#proof[
  Each successful `slide` extends a `Run` by one legal move. After $k$ moves,
  the solver checks that the final cells are distinct shelters. This witnesses
  attainability. By @lower, every competing run costs at least $k$. Together
  these facts give `Minimum`.
]

The Lean proof of @minimum uses the schedule actually constructed.
Across regions, `part1_spec` certifies the product of their minima. In the
last supplied region the two paths have lengths 408 and 368, for a total of 776.

= The free monoid of directions

Let $M = A^*$ be the set of finite words on $A = {U, D, L, R}$, with
concatenation as multiplication and the empty word $epsilon$ as identity.
Write $s dot w$ for the state after broadcasting $w$ from $s$. The two laws
$ s dot epsilon = s, quad s dot (u v) = (s dot u) dot v $
make the state set a _right action_ of $M$. In Lean the action is
`List.foldl` applied to `Broadcast.step`. The empty list leaves the state
alone, and `List.foldl_append` gives the second law. The related lemma
`List.foldl_hom` says that a map commuting with each letter also commutes
with every word. This is the property we will use to forget a robot.

A wall stops the robot facing it. In a shared corridor, adjacent robots
can advance together when the cell beyond the front of the line is free.
This always defines an action on joint configurations. A factorization
into individual robot actions requires that each robot's next position
depend only on its own position and the letter. Distinct connected
components ensure this condition on every public and supplied region.

In the first region, the word `RRRRDLLLLDDDDRRUURRDD` succeeds. Command 12 puts the
middle robot in shelter, command 16 sends it back out, and command 21
brings it back as the right robot arrives. Acceptance tests the endpoint
of a word. An earlier visit places no restriction on the remaining letters.

#pagebreak()
= Broadcasting along the diagonal

Suppose the $m$ robots occupy distinct connected components, with state
sets $X_i$, starts $s_i$, and shelter sets $F_i$. Let
$L_i = {w in M : s_i dot w in F_i}$ be the words that shelter robot $i$.
Individual control permits a tuple $(w_1, ..., w_m) in M^m$ at cost
$sum_i abs(w_i)$. Projecting a schedule onto each robot splits its cost.
Conversely, the local routes can be run in succession. A letter blocked
by a wall can be deleted from a local route. The individual minimum is
therefore the sum of the local minimum lengths.

Broadcast control uses the monoid homomorphism
$ Delta : M → M^m, quad w ↦ (w, ..., w). $
Restricting the independent action along $Delta$ gives
$(x_i)_i dot w = (x_i dot w)_i$. The transmitter pays $abs(w)$ once.
In the category of right $M$-sets, a map is _equivariant_ when it commutes
with reading each word. The projections of the diagonal action are
equivariant. Given equivariant maps $f_i : Y → X_i$, the tuple
$y ↦ (f_i (y))_i$ is equivariant coordinate by coordinate, and its
projections uniquely determine it. This is the universal property of the
product of right $M$-sets @actions[exercise 4].

#statement([Proposition], name: [The language of the group])[
  For robots in distinct components, the successful broadcasts form
  $Delta^(-1) (product_i L_i) = inter.big_i L_i$. Keeping any subset of the
  robots gives a lower bound on the shortest successful broadcast.
] <language>
#proof[
  Write $s = (s_i)_i$ for the initial tuple. Equivariance gives
  $pi_i (s dot w) = s_i dot w$, so coordinate $i$ is sheltered exactly when
  $w in L_i$. All robots are sheltered exactly when every coordinate passes
  its test. Dropping tests enlarges the language, so the minimum length
  can only decrease. An empty language has minimum length $infinity$ by convention.
]

#figure(table(
  columns: (auto, auto, auto, auto), align: (left, center, center, center),
  inset: (x: 8pt, y: 3pt), stroke: none, table.hline(stroke: 0.65pt),
  table.header([*Pair retained*], [Left, middle], [Left, right], [Middle, right]),
  table.hline(stroke: 0.4pt),
  [Shortest broadcast], [12], [12], [21], table.hline(stroke: 0.65pt)),
  caption: [Part 2 on the first public region with the omitted robot replaced by a floor tile.])

The middle and right robots alone require 21 commands. By @language,
every word for all three costs at least 21. The word on the previous page
attains that bound. Even solvability can depend on the common word. On
`@S#S@`, a right command shelters only the left robot, and a left command
shelters only the right. Vertical commands leave both still. Each robot
needs one individual move, yet their broadcast languages have empty intersection.

== A lower bound at every state

Let $d(p)$ be the distance from cell $p$ to its nearest shelter. On
independent components, the strongest bound from a single robot is
$ h(s) = max_(p in s) d(p). $
Set $h = 0$ for the empty group. The middle–right projection improves this
bound from 12 to 21 at the start of @map.

#pagebreak()
= Certifying the shortest broadcast

The Lean solver uses $h$ on the full joint state. Even in a shared corridor,
one broadcast decreases each robot's distance by at most one. At a safe
state all distances are zero. The lemma `admissible` applies induction on
the word to obtain $h(s) <= abs(w)$ for every successful continuation $w$.

A#super[\*] explores configurations in order of $g + h(s)$, where $g$ is
the number of commands already sent @astar. The search supplies a candidate
word of length $k$ and a table of prefix lengths.

#statement([Theorem], name: [Shortest accepted broadcast])[
  If the solver returns $k$ for a group, some word of length $k$ shelters
  that group, and every word that shelters it has at least $k$ letters.
]
#proof[
  Replay the candidate to check its endpoint. To exclude shorter words, start
  with prefix length zero. If $g+h(s) >= k$, any successful continuation is
  already long enough. Otherwise the checker requires a table entry for $s$
  of length $j <= g$. At each such entry with $j+h(s)<k$, it checks that $s$
  is unsafe and that every next letter meets the bound or has a successor
  entry of length at most $j+1$. Induction along any competing word rules
  out an earlier safe endpoint. This is the lemma `covered_bound` in
  `Shared.ShortestWord`.
]

#figure(table(
  columns: (auto, auto, auto, auto, auto), align: (right, center, right, right, right),
  stroke: none, inset: (x: 9pt, y: 2pt), table.hline(stroke: 0.65pt),
  table.header([*Region*], [*Rows × columns*], [*Robots*], [*Individual*], [*Broadcast*]),
  table.hline(stroke: 0.4pt),
  [1], [9 × 33], [4], [64], [31],
  [2], [7 × 73], [12], [112], [25],
  [3], [9 × 41], [5], [80], [32],
  [4], [17 × 49], [3], [128], [79],
  [5], [49 × 97], [2], [776], [542],
  table.hline(stroke: 0.65pt)), caption: [Minimum commands for each supplied region.])

The broadcast minima on the public regions are 21, 16, and 34, giving
*11,424*. On the supplied regions, `part1_spec` and `part2_spec` certify
the products *56,958,648,320* and *1,061,886,400*. To run the public example,
use

#listing("lake exe day10 1 < Day10/example.txt\nlake exe day10 2 < Day10/example.txt")

#set text(size: 9.5pt)
Manuscript preparation used the scientific-writing workflow in @skills.
#bibliography("references.bib", title: [References], style: "springer-lecture-notes-in-computer-science")
