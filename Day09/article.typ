#import "../typesetting/article.typ": article, statement, proof, listing

#show: article.with(
  title: "Which traces can we print?",
  subtitle: "A coreflection for local repair and a quotient for connectivity",
  short-title: "Which traces can we print?",
  series: "Advent of Code 2026 · Day 9 · Peaceful Parlor",
  keywords: ("arc consistency", "coreflection", "coequalizer", "connected components", "Lean 4"),
  abstract: [
    Two repairs can agree with every visible clue and disagree on whether a
    particular trace runs straight or turns. We characterize the information obtained by
    local deduction through a right adjoint on families of candidate shapes.
    For a completed repair, we identify the components as a coequalizer of the
    edge endpoints. The first construction explains which traces we can charge
    for. The second explains how one additional requirement rules out a locally
    valid repair. Both universal properties are checked in Lean 4.
  ],
)

= Reading a broken trace

A working trace on the mainboard has exactly two ports. The six possible shapes are
the six ways to choose two of the four compass directions. A dot in the sketch
can take any of these shapes. An obstruction (`#`) has no ports, and no trace
can leave the board @parlor.

Consider the first three cells in the top row of @repairs. The top-left cell has
only two neighbors, so its ports must point east and south (`F`). The third cell
has the outer boundary above it and an obstruction on its right, leaving only
west and south (`7`). Both corners open toward the cell between them. Its two
ports are therefore accounted for, and its shape is horizontal (`-`).

#figure(table(
  columns: (auto, auto, auto, auto, auto), align: (center, center, center, center, right),
  stroke: none, inset: (x: 6pt, y: 3pt),
  table.hline(stroke: 0.65pt),
  table.header([*Sketch*], [*Deduced*], [*Repair A*], [*Repair B*], [*Part 1 (µs)*]),
  table.hline(stroke: 0.4pt),
  [`...#..`], [`F-7#F7`], [`F-7#F7`], [`F-7#F7`], [72,027],
  [`......`], [`L.....`], [`L-JFJ|`], [`L7|FJ|`], [22],
  [`F...F.`], [`F..JF.`], [`F--JFJ`], [`FJLJFJ`], [59,069],
  [`L..7..`], [`L..7..`], [`L--7L7`], [`L7F7L7`], [21,072],
  [`......`], [`F.....`], [`F-7L7|`], [`FJ|L7|`], [25],
  [`...#..`], [`L-J#LJ`], [`L-J#LJ`], [`L-J#LJ`], [138,306],
  table.hline(stroke: 0.65pt),
), caption: [The six rows of the public sketch and two ways to complete them.
  The last column prices the deduced traces. Repair B connects all 34 traces in one loop.]) <repairs>

At row two, column two, Repair A runs a trace straight through (`-`).
Repair B turns it down and left (`7`). Both satisfy every clue. Choosing
either shape here would charge the printer for a guess.

The base costs of `|`, `-`, `F`, `7`, `L`, and `J` are respectively
2, 3, 5, 7, 11, and 13 microseconds. With row $r$ and column $c$ counted
from zero, the position factor is #box[$1+r+1000c$]. For instance, the only
known trace in the second row is an `L` in column zero. It costs
$11(1+1+1000 dot 0)=22$ microseconds. Summing the six row times gives
*290,521 microseconds*.

#pagebreak()
= Local repair as a coreflection

Fix the cells of a board. At each cell $i$ let $D_i$ be a set of candidate
tiles, and let $D$ denote the family of all those sets. Families are ordered by pointwise inclusion,
$ E ⊑ D quad ⟺ quad E_i subset.eq D_i thin "for every cell" i. $
A smaller family makes a stronger assertion about the board. Regard this
order as a _thin category_ $cal(P)$. There is exactly one arrow $E → D$
when $E ⊑ D$, and none otherwise. Composition is transitivity of inclusion.
Lean stores each set as a list and defines `Below` by membership. Lists with
the same members represent the same object of this mathematical poset.

A candidate has _support_ on one side if some tile across the edge agrees
about the presence or absence of a port. Beyond the boundary the only
candidate is an obstruction. One sweep $S$ keeps candidates supported on
all four sides, the arc-consistency test for this board @mackworth.
A sweep only deletes candidates, so $S(D) ⊑ D$. Enlarging the domains
preserves each witness of support, so $S$ is monotone.

Write $cal(F)$ for the full subcategory of _stable_ families, those with
$S(E)=E$. Let $I$ include these families in $cal(P)$ and let $R(D)$ be the
result of sweeping until stable.

#statement([Theorem], name: [The right adjoint to inclusion])[
  Stabilization terminates. For every stable family $E$ and every family $D$,
  $ I(E) ⊑ D quad ⟺ quad E ⊑ R(D). $
] <coreflection>
#proof[
  Each changing sweep strictly decreases the natural number $sum_i |D_i|$.
  At termination $R(D)$ is stable and $R(D) ⊑ D$. Now suppose $E ⊑ D$.
  Since $E=S(E)$, monotonicity gives $E ⊑ S(D)$. Induction keeps $E$
  inside every subsequent sweep. Conversely, inclusion in $R(D)$ implies
  inclusion in $D$ by transitivity. Lean proves termination in `stabilize`
  and the displayed equivalence in `below_stabilize_iff`.
]

In arrow notation, every map $I(E) → D$ factors uniquely through the inclusion
$I(R(D)) → D$. Existence is @coreflection, and uniqueness follows because
there is at most one arrow with those endpoints. This is the adjunction
$I ⊣ R$, called a _coreflection_ @adjoints. Stabilization is monotone and
a second application gives the same family (`stabilize_mono` and
`stabilize_idem`).

== Why a singleton can be printed

A complete repair selects one tile per cell. Its singleton family $E$
is stable because the selected neighbor witnesses agreement on each edge.
For the original sketch $B$, @coreflection says that the same complete
repairs fit $B$ and $R(B)$. If $R(B)_i$ contains only one tile, every
complete repair must use it. This is `completion_survives`, and `part1_spec`
applies it to the weighted sum. A cell with several survivors can have
different witnesses on different edges. Their local support alone supplies
no complete layout.

#pagebreak()
= Components as a coequalizer

Now fix a complete repair and take its trace cells as the vertex set $V$.
An obstruction contributes no vertex. Each trace has two ports and adjacent
ports agree, so the resulting finite undirected graph $G$ is a disjoint
union of cycles. Let $A$ contain both orientations of each edge, with $s$
and $t$ sending an oriented edge to its start and end. The component map
$q$ sends a vertex to the cycle containing it. Its target $pi_0(G)$ is the
set of connected components. Identifying the two ends of each edge gives the diagram
$ A limits(⇉)^s_t V limits(→)^q pi_0(G). $

#statement([Theorem], name: [Descent of edge-invariant labels])[
  Let $X$ be any set. A labeling $f : V → X$ satisfies $f ∘ s = f ∘ t$
  exactly when there exists a unique $g : pi_0(G) → X$ with $f = g ∘ q$.
] <descent>
#proof[
  Agreement at the two ends of one edge propagates along a finite walk.
  Define $g([v]) = f(v)$. Every representative of the component $[v]$
  gives the same value, so the definition is independent of the choice of
  vertex. It is unique because every component has a representative.
  Conversely, $q ∘ s = q ∘ t$, so any composite $g ∘ q$ agrees across
  every edge. In Lean, `TraceComponent` takes the quotient generated by
  single steps, and `component_descent` constructs the unique factor.
  A direction with no port gives a stationary step and identifies a vertex
  only with itself.
]

The map $q$ with this property is the _coequalizer_ of $s$ and $t$ in
the category of sets @coequalizers. For a single circuit, choose a root trace.
Every trace is reachable from it, and taking a step preserves the component
class. Consequently the quotient has exactly one element
(`SingleCircuit.one_component`). A board of
obstructions has an empty component set.

== Two repairs under the component map

Trace the cycles in @repairs starting at the first unvisited trace in row
order. Their lengths give the sizes of the fibers of $q$.

#figure(table(
  columns: (auto, auto, auto), align: (left, center, center),
  inset: (x: 9pt, y: 3pt), stroke: none, table.hline(stroke: 0.65pt),
  table.header([*Repair*], [*Traces in each component*], [*Number of components*]),
  table.hline(stroke: 0.4pt), [A], [6, 22, 6], [3], [B], [34], [1],
  table.hline(stroke: 0.65pt),
), caption: [The two repairs cover the same 34 trace cells. Only B covers them in one walk.])

In Repair A, color the six traces in the upper-left cycle blue and every
other trace white. This is an edge-invariant labeling. By @descent it
assigns blue to one component and white to the other two. In Repair B,
every edge-invariant labeling is constant because it factors through a
one-element set. The executable uses this same consequence to rule out
a loop that closes too soon.

#pagebreak()
= From a six-trace obstruction to a print time

Return to the ambiguous cell in row two, column two. Choosing the horizontal
shape used in Repair A forces a `J` to its right. The upper-left two rows
then contain `F-7` above `L-J`. These six traces have used both ports, so
every way to finish the board would preserve the blue and white labeling
from the previous page. Since there are another 28 traces, that labeling
takes both values. This contradicts the one-component condition while other cells are still undecided.

The solver alternates local stabilization with this test. It groups cells
joined by forced edges and records the size of each group. Adding an edge
between the endpoints of a forced path closes a cycle. When a proposed tile
does this, the solver checks how many trace vertices the cycle contains.
It discards the candidate if any trace lies outside. If deductions leave a
choice, the solver tries the candidates at the first unresolved cell in row
order and returns the first certified circuit.

== What the certificate establishes

For each proposed layout, `certify` checks the clues, the boundary, and
agreement across every edge. It then follows trace ports from one root.
The Lean theorem `mem_closure` identifies the computed visited set with
the vertices reachable by a finite walk. The certificate requires every
trace to appear in that set.

#statement([Corollary], name: [Meaning of a returned time])[
  If the Part 2 executable returns $T$, there exists a complete repair
  with a single circuit whose position-weighted print time is $T$.
] <bill>
#proof[
  `part2_spec` supplies the certified layout and the equality to its print time.
  Its live vertices form one component by `SingleCircuit.one_component`.
  Each vertex contributes the cost of its tile at its own row and column.
]

For Repair B, the second row costs 88,080 µs, up from 22 µs when only
its first tile could be printed. All six rows together cost *662,985 µs*.
The larger public board gives 1,853,455 µs for the partial repair and
2,663,193 µs for a single circuit. The fully specified tiny board costs
50,104 µs in both parts.

#listing("lake exe day09 1 < Day09/example.txt
lake exe day09 2 < Day09/example.txt")

On the supplied $140 times 140$ board, 564 obstructions leave 19,036
traces. Local stabilization identifies 17,380, including 11,539 recovered
shapes, for *8,049,128,194 µs*. The single-circuit deductions resolve
the remaining 1,656 without branching. They add 647,622,625 µs, bringing
the full print time to *8,696,750,819 µs*.

#set text(size: 9.5pt)
Manuscript preparation used the scientific-writing workflow in @skills.
#bibliography("references.bib", title: [References], style: "springer-lecture-notes-in-computer-science")
