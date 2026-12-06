#import "../typesetting/article.typ": article, statement, proof, listing

#show: article.with(
  title: "A grid from two corners",
  subtitle: "From wire distances to surveyed coordinates in Lean 4",
  short-title: "A grid from two corners",
  series: "Advent of Code 2026 · Day 6 · Obscured Airfield",
  keywords: ("grid graphs", "graph distance", "square symmetries", "Lean 4"),
  abstract: [
    An airfield instruction manual records which pairs of lights share a wire.
    We show how distances from two adjacent corners assign coordinates to every
    light. The center follows directly. Three surveyed lights then fix the grid
    on the airfield. Our Lean solver checks its reconstructed coordinates
    against every wire and returns a surveyed position precisely when all
    compatible square symmetries agree on the target.
  ],
)

= Reading a grid from its wires
Each light is a vertex. An entry such as `5-7,6,2` contributes three
undirected edges. A light can appear only to the right of a dash, and
listing a wire twice leaves the graph unchanged @airfield. In the public
example, lights 4 and 2 each have two neighbors. These are corners.
A square whose sides have $w$ edges has four corners for $w >= 1$.
From one corner the other three lie at distances $w, w, 2w$. Either
corner at distance $w$ can serve as the far end of a horizontal axis.

#let node(id) = circle(radius: 9pt, stroke: 0.6pt, inset: 0pt, align(center + horizon, str(id)))
#let hwire = line(length: 18pt, stroke: 0.6pt)
#let vwire = rect(width: 0.6pt, height: 12pt, stroke: none, fill: black)
#figure(
  grid(columns: (auto, 25pt, auto), align: center + horizon,
    grid(columns: (18pt, 18pt, 18pt, 18pt, 18pt), align: center + horizon,
      node(4), hwire, node(9), hwire, node(2),
      vwire, [], vwire, [], vwire,
      node(1), hwire, node(6), hwire, node(5),
      vwire, [], vwire, [], vwire,
      node(3), hwire, node(8), hwire, node(7)),
    [],
    table(columns: 4, align: center + horizon, inset: (x: 5pt, y: 3pt), stroke: none,
      table.hline(stroke: 0.6pt),
      table.header([*Light*], [$a$], [$b$], [$(x,y)$]),
      table.hline(stroke: 0.35pt),
      [4], [0], [2], [$(0,0)$],
      [1], [1], [3], [$(0,1)$],
      [6], [2], [2], [$(1,1)$],
      [7], [4], [2], [$(2,2)$],
      table.hline(stroke: 0.6pt))),
  alt: "Three rows of lights: 4, 9, 2; 1, 6, 5; 3, 8, 7. Light 6 is two wires from both top corners.",
  caption: [The public grid with corners 4 and 2 as landmarks. Columns $a$ and $b$
    count wires on shortest paths from those corners.],
) <grid>

#statement([Theorem], name: [Two-corner coordinates])[
  Let the chosen corners be $(0,0)$ and $(w,0)$. If a light is at
  distances $a$ and $b$ from those corners, its local coordinates are
  $ x = (a - b + w)/2, quad y = (a + b - w)/2. $
] <coordinates>
#proof[
  Each wire changes one coordinate by one unit. A path to $(x,y)$ from the
  first corner therefore needs at least $x+y$ wires, and moving $x$ steps
  right and $y$ down attains that bound. From the second corner the same
  argument gives $w-x+y$. Subtracting and adding the two distances yields
  the formulas. Lean checks this algebra in `recover_corner_distances`.
]

On a grid of odd side length $2r+1$, the center is $(r,r)$. Every choice
of an axis or origin among adjacent corners gives that same light. In
@grid the lookup at $(1,1)$ returns light *6*. An even side length puts
the geometric center between four lights.

#pagebreak()
= Registering the grid to the survey
In @grid the local coordinates of lights 1, 2, and 3 are $(0,1)$,
$(2,0)$, and $(0,2)$. The example survey assigns them $(11,20)$, $(10,22)$,
and $(12,20)$. Swapping the local axes and adding $(10,20)$ fits all
three observations. Light 7 at $(2,2)$ consequently lands at *$(12,22)$*.

There are eight ways to orient the coordinate axes of a unit square on the
coordinate grid. A signed permutation $F$ chooses which axis comes first and
a sign for each axis. These are the eight elements of the square's dihedral
group. If light 1 has local position $u_1$ and surveyed position $s_1$, its
measurement determines the translation for each $F$. The resulting placement is
$ T_(F) (u) = s_1 + F(u - u_1). $
Lean's `Frame.place_origin` proves that this sends $u_1$ to $s_1$.
The readings for lights 2 and 3 select the frames that fit.

#statement([Theorem], name: [Agreement on the target])[
  Given a reconstructed chart, the Part 2 solver returns a point $p$ exactly
  when at least one compatible frame sends the target to $p$ and every
  compatible frame sends it there.
] <agreement>
#proof[
  Enumerating the axis swap and both signs covers every frame. Filtering on
  the two remaining readings and mapping each survivor over the target gives
  all possible positions. On a nonempty list, agreement is equivalent to
  equality of each entry with the first. An empty list has no witness.
  These steps are `mem_predictions`, `consensus_eq_some_iff`, and `part2_spec`.
]

== What the executable checks
Two breadth-first searches supply the distances in @coordinates. Before
returning a chart, `reconstruct` checks both directions of the light-to-cell
lookup and compares each light's wire list with the orthogonal neighbors
of its cell. The returned chart carries this certificate, `Chart.Valid`.
The theorem `part1_spec` uses it to prove that the returned ID is the unique
occupant of the middle cell. The formal guarantees concern accepted charts.
The shortest-path argument on the preceding page explains why a square
manual yields such a chart.

#listing("lake exe day06 1 < Day06/example.txt\nlake exe day06 2 --example < Day06/example.txt")

For the supplied 41-by-41 grid, the center ID is *1365*. Using the actual
survey puts light 2026 at *$(35,51)$*. Its distances to lights 1, 2, and 3
are 33, 14, and 37 wires. The point $(34,50)$ has those same three Manhattan
distances. Matching the orientation of the whole grid resolves an ambiguity
that measuring only the target would leave.

#set text(size: 9.5pt)
Manuscript preparation used the scientific-writing workflow in @skills.
#bibliography("references.bib", title: [References], style: "springer-lecture-notes-in-computer-science")
