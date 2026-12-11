#import "../typesetting/article.typ": article, statement, proof, listing

#show: article.with(
  title: "From the shovel to X",
  subtitle: "Forward derivations and affine elimination in Lean 4",
  short-title: "From the shovel to X",
  series: "Advent of Code 2026 · Day 7 · Lava Flows",
  keywords: ("affine coordinates", "inference rules", "linear equations", "Lean 4"),
  abstract: [
    A location can be given outright, translated from another location, or
    placed halfway between two others. A finite tree of these instructions
    locates the shovel. Locating the barrel requires treating the same
    instructions as simultaneous equations. We show how to certify one
    location even when other coordinates remain free. Lean checks both
    a layout satisfying the instructions and a proof that every such layout
    agrees on the barrel.
  ],
)

= Following the shovel's dependencies
In the public document, the shovel lies halfway between F and C. The first
point is given. The second depends on D, which in turn depends on B and E.
A separate clue places G at the same point as H, but neither has a given
position. We can locate the shovel while leaving both of them unresolved
@lava.

Write $X ⇓ p$ when the instructions derive point $p$ for name $X$. A line
giving an absolute coordinate supplies a leaf of a derivation. An offset
extends one branch, and a midpoint joins two branches. For points
$p,q$ and displacement $d$, the two operations are
$ T_(d) (p) = p + d, quad M(p,q) = (p+q)/2. $
Both act coordinatewise. We use exact rational arithmetic so that successive
midpoints preserve halves and quarters.

#figure(
  table(columns: (auto, auto, auto), align: (left, left, right), stroke: none,
    inset: (x: 10pt, y: 3pt),
    table.hline(stroke: 0.65pt),
    table.header([*Name*], [*Construction*], [*Derived point*]),
    table.hline(stroke: 0.4pt),
    [A], [given], [$(10606,13707)$],
    [E], [given], [$(10379,13888)$],
    [F], [given], [$(9960,13817)$],
    [B], [$A + (17,-161)$], [$(10623,13546)$],
    [D], [$M(E,B)$], [$(10501,13717)$],
    [C], [$D + (-91,60)$], [$(10410,13777)$],
    [SHOVEL], [$M(F,C)$], [$(10185,13797)$],
    table.hline(stroke: 0.65pt)),
  caption: [A derivation of the public answer. Each row uses only the given
    data or points already obtained above it.],
) <example>

#statement([Proposition], name: [Agreement with a layout])[
  Let $L$ assign a point to each name and satisfy every instruction as an
  equation. If $X ⇓ p$, then $L(X)=p$.
] <geometry>
#proof[
  Induct on the finite derivation. At a leaf, the instruction fixes $L(X)$.
  At an offset, substitute the base point supplied by the induction
  hypothesis. At a midpoint, substitute both parent points in $M$.
  Lean checks these three cases in `Derives.in_layout`.
]

#pagebreak()
= When a coordinate is determined
An absolute position starts a derivation even if other instructions mention
the same name. The solver therefore keeps every instruction. A table entry
begins as *unknown*, becomes a *known* point after a first observation, and
becomes *conflict* if another observation gives a different point. Repeated
observations of the same point leave the entry unchanged.

To process a midpoint, first check that both parents have observations.
If one is unknown, the rule supplies no point yet. If both are known, take
their exact midpoint. If one parent has conflicting points and the other
has an observation, the midpoint rule propagates conflict. Indeed, holding
$q$ fixed, any two distinct choices of $p$ give distinct values of
$(p+q)/2$. The same reasoning applies to translation.

#statement([Theorem], name: [The shovel has one derivable position])[
  If the Part 1 executable's solver returns $p$, then
  $ "SHOVEL" ⇓ p quad "and" quad ∀ q, thick ("SHOVEL" ⇓ q) ⇒ q = p. $
] <unique>
#proof[
  Two invariants give the two assertions. A *supported* table carries a
  derivation for each known point. The empty table is supported. When a rule
  yields a new known point, attach its premises' derivations beneath that
  rule. Merging equal observations preserves a witness. Thus a succession
  of scans preserves support.

  A table is *closed* when every rule's output already fits its destination.
  By induction on a derivation, a closed table allows its conclusion. Unknown
  entries allow no point, known entries allow exactly their point, and conflict
  entries allow every point as an upper bound. At a known shovel entry $p$,
  support gives a derivation of $p$, and closure forces every derivable $q$
  to equal $p$. These are `Supported`, `Closed.allows`, and `part1_spec` in Lean.
]

== Termination of the forward solver
The executable checks for closure before each scan. If a table is open,
a full scan must change at least one entry. Otherwise the rule that failed
the closure check would encounter the same table and change it. Each name can
advance at most twice. For $n$ instructions there are at most $n$ destination
names, so $2n$ scans suffice. This counting argument explains the executable's
fuel bound. The Lean proof of @unique checks support and closure on success.

#listing("lake exe day07 1 < Day07/example.txt")

The example prints `10185,13797`, as in @example. In the personal document,
SPPQVR is at $(19849,11010)$. The shovel's last offset, $(110,175)$,
gives *$(19959,11185)$*.

#pagebreak()
= A location fixed by simultaneous equations
Part 2 asks for the point named X. A forward rule can stall even when its
geometric equation determines the answer. In the following constructed example,
B is an offset from X, and X is a midpoint.
$ A = (2,10), quad B = X + (6,-4), quad 2X = A+B. $
Only A has an initial value. Substitute the expression for B in the last
equation and cancel one copy of X. This gives $X=A+(6,-4)=(8,6)$.
The example file also contains $G=H$. These two names can move together
without changing X. In this example, a unique barrel position coexists
with infinitely many layouts.

== A test for one coordinate pair
Write the clues as a system $K P = D$. Each column of $K$ names a location.
The two columns of $P$ hold its horizontal and vertical coordinates. An
offset and a midpoint contribute the respective rows
$ P_Y-P_Z=d, quad 2P_Y-P_Z-P_W=0. $
Both axes therefore use the same rational row operations.

Elimination gives a list of pivot equations. To construct one layout, set
each free location to the origin and solve the pivot equations in reverse
order. Check this layout against every original clue. If it passes, write
$p$ for its value at X. To test whether a different choice of free locations
could move X, reduce the additional equation $P_X=p$ against the pivots.
A remainder of $0=0$ certifies that the original clues already imply it.

#statement([Theorem], name: [Uniqueness across layouts])[
  If the Part 2 solver returns $p$, some satisfying layout places X at $p$,
  and every satisfying layout places X there.
] <all-layouts>
#proof[
  The checked layout witnesses existence. For uniqueness, fix any satisfying
  layout $L$. Each original row holds in $L$. Adding a multiple of a true
  pivot to another row preserves the latter's truth in both directions
  (`addScaled_iff`). Consequently every pivot holds in $L$
  (`echelon_holds`), and the target equation is equivalent in $L$ to its
  remainder (`reduce_iff`). The checked remainder is the identity. Reading
  the equivalences backward gives $L(X)=p$. This is `part2_spec`.
]

== The barrel in the supplied document
The 811 clues mention 920 names. Exact elimination gives 811 pivots, leaving
109 free locations. Nevertheless, DNNBJ is fixed at $(17621,13888)$.
The final clue places X at the offset $(-84,-101)$ from DNNBJ, so the
barrel is at *$(17537,13787)$*. This is the value certified by @all-layouts.

#listing("lake exe day07 2 < Day07/example-part2.txt   # 8,6")

#set text(size: 9.5pt)
Manuscript preparation used the scientific-writing workflow in @skills.
#bibliography("references.bib", title: [References], style: "springer-lecture-notes-in-computer-science")
