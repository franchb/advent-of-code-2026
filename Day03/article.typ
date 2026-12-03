#import "../typesetting/article.typ": article, statement, proof, numbered, listing

#show: article.with(
  title: "Four trees, one square",
  subtitle: "A quotient of labelled lattice squares and its finite enumeration",
  short-title: "A quotient of labelled lattice squares",
  series: "Advent of Code 2026 · Day 3 · Foggy Forest",
  keywords: ("lattice squares", "coequalizers", "finite enumeration", "Lean 4"),
  abstract: [
    Four trees at the vertices of a square admit 24 orderings. We model the
    square as the class of these orderings and characterize the quotient by a
    universal property in the category of sets. A bounding box and two
    offsets give each class a unique address at any rotation. For every
    forest, Lean proves that the indices below the executable's answer are
    in bijection with the quotient. Axis-aligned squares arise by setting one
    offset to zero.
  ],
)

= What does the forest count?

In the public example in @example, nine trees occupy alternate rows and
columns of a five-by-five map @forest. Choose two neighboring occupied rows
and two neighboring occupied columns. Their intersections form a square of
side two. The four outermost trees also form a square of
side four. The tree at its center and the trees along its edges are permitted
by the corner rule. Part 1 counts five squares on this map.

#let panel(side, anchors) = {
  let step = 13pt
  let pad = 4pt
  let ink = rgb("#344f66")
  block(width: 4 * step + 2 * pad, height: 4 * step + 2 * pad, {
    for (r, c) in anchors {
      place(top + left, dx: pad + c * step, dy: pad + r * step,
        rect(width: side * step, height: side * step, stroke: 0.85pt + ink))
    }
    for r in range(5) {
      for c in range(5) {
        let tree = calc.rem(r, 2) == 0 and calc.rem(c, 2) == 0
        let radius = if tree { 2.4pt } else { 0.85pt }
        place(top + left, dx: pad + c * step - radius, dy: pad + r * step - radius,
          circle(radius: radius, stroke: none, fill: if tree { black } else { luma(68%) }))
      }
    }
  })
}

#figure(
  grid(columns: (auto, auto), column-gutter: 40pt, row-gutter: 5pt, align: center,
    panel(2, ((0, 0), (0, 2), (2, 0), (2, 2))), panel(4, ((0, 0),)),
    [Side two], [Side four]),
  caption: [The same forest at two scales. Black dots mark trees. Each outline joins four corner trees.],
) <example>

Name the corners of the outer square $A,B,C,D$ in clockwise order. A reader
who records $(A,B,C,D)$ and one who records $(C,A,D,B)$ have identified the
same four trees. The second list even joins opposite corners if read as a
walk. As an inventory of vertices, either list specifies the square.

For a forest $F$, let $P_F$ consist of ordered lists of the four corners of
occupied squares at any rotation. The symmetric group $S_4$ permutes their
four positions. Coordinates stay fixed, so two squares at different places
in the forest belong to different classes. Write $Q_F=P_F slash S_4$ for
the set of classes. If the executable prints $N(F)$, our main claim is a
bijection

#numbered[$ op("Fin")(N(F)) ≅ Q_F. $ <main-claim>]

Here $op("Fin")(n)$ is the set of natural numbers less than $n$. The map in
@main-claim sends an index to the square listed there. Its surjectivity
means that every square is found, and its injectivity means that each is
counted once. We prove these two statements together in @quotient-count.

#pagebreak()

= Giving each square an address

Number rows downward and columns to the right, starting at zero. Write $H$
for the height, $W$ for the width, and $T(r,c)$ when a tree occupies row $r$
and column $c$. Choose a top-left tree at $(r,c)$ and a positive side length
$d$. The horizontal side fixes the right column at #box[$c+d$]. Equal side lengths
then fix the bottom row at #box[$r+d$]. Thus the addresses of the four corners are

#numbered[$ (r,c), quad (r,c+d), quad (r+d,c), quad (r+d,c+d). $ <corners>]

The allowed lengths satisfy $1 ≤ d ≤ min(H-1-r, W-1-c)$ for an in-bounds
anchor. On the last row or column the upper bound is zero, so the range is
empty. Lean's predicate `IsSquare` expresses the same boundary condition as
$r+d<H$ and $c+d<W$, and requires $T$ at all four positions in @corners.

At each tree, `sidesAt` retains the allowed lengths with trees at the other
three corners. The top-left tree of @example contributes lengths two and
four. The next tree to its right contributes only length two.

#statement([Theorem], name: [Axis-aligned count])[
  Let $L$ be any duplicate-free list of triples $(r,c,d)$ that contains a
  triple exactly when it satisfies `IsSquare` on the given forest. Then
  `countSquares` returns the length of $L$.
] <count>

#proof[Fix an anchor $(r,c)$. The bounds on $d$ put the bottom and right
edges inside the map. Filtering the allowed lengths tests the three other
trees, so a length survives exactly when the four corners form a square.
This equivalence is `mem_sidesAt`. Attaching the row and column to each
surviving length yields all valid triples, as `mem_squares` proves.

For uniqueness, the increasing range visits each length once and filtering
preserves this property. Triples from different columns differ in their
column coordinate, and triples from different rows differ in their row
coordinate. The lemma `nodup_squares` combines these facts. The enumerated
list and $L$ now have the same members and neither has duplicates. They
are permutations of each other and hence have equal lengths. This last
step is the Lean theorem `countSquares_spec`.]

== Checking a result by rows

A second count uses pairs of rows separated by $d>0$. If $C$ is the set of
occupied columns common to both rows, each $c ∈ C$ with $c+d ∈ C$ supplies
one square. In @example, the row pairs $(0,2)$, $(2,4)$, and $(0,4)$
contribute two, two, and one. On the supplied $141 times 141$ map this
check and the executable both give *329*. Run the public example with
#listing("lake build\nlake exe day03 1 < Day03/example.txt")
The example prints 5. Lean checks @count in `Day03/FoggyForest.lean`.

#pagebreak()

= Turning a side through a right angle

In Part 2 the trees may form a square at any rotation @forest. In the first
map in @rotations, the nine trees form five axis-aligned squares. The four
trees halfway along the sides of the outer square form a sixth. The second
map also contains a tilted square, with one edge going down one row and
right three columns. Restricting the search to 45-degree tilts would miss it.

#let rotation-panel(span, u, v, trees) = {
  let unit = 72pt / span
  let pad = 4pt
  let xy(r, c) = (c * unit, r * unit)
  let ink = rgb("#344f66")
  block(width: 72pt + 2 * pad, height: 72pt + 2 * pad, {
    place(top + left, dx: pad, dy: pad, rect(width: 72pt, height: 72pt,
      stroke: (paint: luma(50%), thickness: 0.6pt, dash: "dashed")))
    place(top + left, dx: pad, dy: pad, polygon(xy(0,u), xy(u,span),
      xy(span,v), xy(v,0), fill: none, stroke: 1.1pt + ink))
    for r in range(span + 1) {
      for c in range(span + 1) {
        let tree = (r,c) in trees
        let radius = if tree { 2.4pt } else { 0.7pt }
        place(top + left, dx: pad + c * unit - radius, dy: pad + r * unit - radius,
          circle(radius: radius, stroke: none, fill: if tree { black } else { luma(72%) }))
      }
    }
  })
}

#figure(
  grid(columns: (auto, auto), column-gutter: 42pt, row-gutter: 4pt, align: center,
    rotation-panel(6, 3, 3, ((0,0), (0,3), (0,6), (3,0), (3,3), (3,6), (6,0), (6,3), (6,6))),
    rotation-panel(4, 1, 3, ((0,1), (1,4), (4,3), (3,0))),
    [$u=3, quad v=3$], [$u=1, quad v=3$]),
  caption: [Solid lines trace one tilted square on each public map.
    The dashed lines show its smallest axis-aligned bounding box.],
) <rotations>

Take the topmost vertex of a square, choosing the leftmost in a tie. Of its
two neighbors, exactly one lies strictly to its right. The step to this
neighbor goes down $u ≥ 0$ rows and right $v > 0$ columns. A clockwise
quarter-turn sends that step $(u,v)$ to $(v,-u)$ in row-column coordinates.
The two steps have the same squared length $u^2+v^2$ and dot product zero.

Let $(r,c)$ be the top-left *corner of the box*, which may be bare ground,
and put $s=u+v$. The four vertices, starting at the chosen top vertex, are

#numbered[$
  A &= (r, c+u),     quad & B &= (r+u, c+s), \
  C &= (r+s, c+v),   quad & D &= (r+v, c).
$ <rotated-corners>]

Going from $A$ to $B$ takes the step $(u,v)$, and going from $B$ to $C$
takes its quarter-turn. The remaining two sides use their negatives. Conversely, every
grid square admits the chosen top vertex and rightward step, so @rotated-corners
covers all orientations. A horizontal first side gives $u=0$. Lean's
`zero_offset_iff` identifies this case with the Part 1 predicate.

#statement([Theorem], name: [Unique address])[
  For $u ≥ 0$ and $v > 0$, the unordered four corners in @rotated-corners
  determine $(r,c,u,v)$ uniquely.
] <unique-address>

#proof[Read the smallest row and column among the four trees to recover
$r$ and $c$. The leftmost of the four corners on row $r$ has column $c+u$, which recovers
$u$ even when two trees share that row. The largest row is $r+u+v$, so
subtracting $r+u$ recovers $v$. The Lean proof `corners_unique` compares these
extrema for two addresses with the same corner set.]

To enumerate the addresses, let $m=min(H-1-r,W-1-c)$ be the available
span at $(r,c)$. Try each $u$ from zero through $m-1$. If $(r,c+u)$ is
occupied, try $v$ from one through $m-u$ and check the other three corners.
For $m=0$ there are no choices. Lean proves in `mem_orientedSquares` that
this enumerates precisely the valid addresses and in `nodup_orientedSquares`
that each occurs once.

#pagebreak()

= Forgetting the vertex labels

A presentation in $P_F$ is a list whose entries are a permutation of the
four corners in @rotated-corners for some valid address. Lean's
`Presentation` carries the list and a proof that such an address exists.
All four corners are distinct since $v>0$ (`Presentation.nodup`). Thus a square admits $4! = 24$
presentations. Eight of these trace the boundary in order, from any of its
four vertices in either direction. On the six-square map in @rotations
there are 144 ordered lists, grouped into six classes.

Let $R_F$ be the set of pairs $(p,p')$ in $P_F times P_F$ related by
permutation. Its projections $pi_1$ and $pi_2$ select the first and second
list. Let $q(p)=[p]$ be the map that forgets the ordering. Then
#box[$q compose pi_1=q compose pi_2$]. Conversely, $q(p)=q(p')$ implies
that the two lists are permutations. Lean proves the equivalence
in `forgetOrder_eq_iff`. For a measurement $g$ with values in a set $X$,
the triangle below asks whether $g$ can be read from a class alone.

#numbered[$
  mat(delim: #none, column-gap: #0.25em, row-gap: #0.08em,
    R_F, attach(⇉, t:pi_1, b:pi_2), P_F, attach(⟶, t:q), Q_F;
    , , , attach(↘, bl:g), attach(↓, tr:h);
    , , , , X)
$ <coeq-diagram>]

#statement([Theorem], name: [Coequalizer in the category of sets])[
  For any set $X$ and function $g:P_F→X$ with
  #box[$g compose pi_1=g compose pi_2$], there is a unique function
  #box[$h:Q_F→X$] such that $h compose q=g$.
] <descent>

#proof[Set $h([p])=g(p)$. Choosing a different list for the same class
gives the same value by the assumption on $g$, so this defines a function.
If $k$ also satisfies the equation, take any class $[p]$. Its value must
be $k([p])=g(p)=h([p])$. Thus $k=h$. In `square_descent`, Lean implements
the first step with `Quotient.lift` and the second by quotient induction.
These are the introduction and uniqueness steps for a function on classes
@lean-quotients.]

This factorization is the universal property that makes $q$ the
*coequalizer* of the parallel arrows in @coeq-diagram @coequalizers. It
gives a practical test for which questions make sense about an unlabelled
square. Fix a particular tree $t$, and let $g(p)$ mean that $t$ occurs
in $p$. Membership survives every permutation, so @descent gives a unique
predicate on classes. Lean calls it `hasCorner`. Asking whether $t$ occurs
*first* gives different answers on two lists of the same square whenever
$t$ is one of its vertices.

#pagebreak()

= A finite model of the quotient

The solver returns the length $N(F)$ of its list of valid addresses.
For an index $i<N(F)$, read the address at $i$, write its four corners
in clockwise order, and take their class. This defines the map
`classAt` in @main-claim.

#statement([Theorem], name: [The solver indexes the quotient])[
  For each class $z ∈ Q_F$, exactly one $i ∈ op("Fin")(N(F))$ satisfies
  #box[$op("classAt")(i)=z$].
] <quotient-count>

#proof[Choose a list representing $z$. Its validity supplies a square
address whose corners it permutes. The enumeration contains that address,
so its index maps to $z$ under `classAt`. Now suppose two indices yield the
same class. Their corner lists are permutations and hence have the same
members. By @unique-address their addresses agree. The enumerated list has
no duplicate addresses, so the two indices agree. Lean checks both steps in
`unique_index`. This proves @main-claim for every forest, including one
with no squares.]

The address recovered in this proof gives a class a well-defined value of
$u$. The classes with $u=0$ form the axis-aligned subset by
`zero_offset_iff`. Thus Part 1 counts a subset of the same quotient.

== Two ways to check the total

On a fully occupied seven-by-seven map, fix a box span $s$. It has
$(7-s)^2$ possible origins. Each origin admits $s$ orientations because
$u$ ranges from zero to $s-1$ and each choice fixes $v=s-u$. The total
is therefore

#numbered[$ sum_(s=1)^6 s(7-s)^2 = 36+50+48+36+20+6 = 196. $]

On the supplied forest map, an independent check starts from each unordered
pair of trees as a possible diagonal. Rotate its endpoints by a quarter-turn
about their midpoint and test whether both new endpoints are lattice points
occupied by trees. Exactly 3,244 pairs pass. Each square contributes its two
diagonals, giving #box[$3244/2=1622$] squares. The Lean run gives the same
total, including 329 axis-aligned squares and 1,293 tilted ones.

#listing("lake exe day03 2 < Day03/example-part2.txt")
This prints 6 for the first map in @rotations. The geometry and quotient
proofs are in `Rotation.lean` and `Quotient.lean` under `Day03/FoggyForest/`.

#set text(size: 9.5pt)
Manuscript preparation used the scientific-writing workflow in @skills.
#bibliography("references.bib", title: [References], style: "springer-lecture-notes-in-computer-science")
