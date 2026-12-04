#import "../typesetting/article.typ": article, statement, proof, numbered, listing

#show: article.with(
  title: "The shortest word behind a damaged barcode",
  subtitle: "Two universal properties of periodic completion",
  short-title: "Periodic completion of damaged barcodes",
  series: "Advent of Code 2026 · Day 4 · Perilous Pier",
  keywords: ("partial words", "coequalizers", "free monoids", "Lean 4"),
  abstract: [
    A damaged barcode specifies colors at some positions and leaves the
    others free. A printer repeats a finite word and stops at the requested
    length. Two questions arise. Which colors does a candidate period force?
    A coequalizer identifies positions that read the same slot and gives a
    unique coloring on the occupied slots. How do pieces of one barcode
    compose? Reading one mark determines a unique action of finite strings
    by partial functions on printer positions. Lean 4 connects both
    constructions to the executable test for the shortest printing word.
  ],
)

= How many instructions does a printer need?

The printer in Perilous Pier charges once for each instruction in its memory.
It cycles through that memory for as long as the barcode requires, then clears
it for the next job @pier. Thus `rgb` prints the ten marks `rgbrgbrgbr` for
a cost of three. The tenth mark uses the first instruction again, so the
program length need not divide the barcode length.

A question mark accepts any of the six colors, independently of all other
question marks. Consider `?rv`. One instruction would force the last two
marks to agree. Two instructions suffice because `vr` produces `vrv`.
To establish a minimum for each row, we must both exhibit a printing word
and exclude every shorter length.

#figure(
  table(
    columns: (auto, auto, auto, auto), align: (left, center, left, left),
    inset: (x: 0.75em, y: 0.31em), stroke: none,
    table.hline(stroke: 0.65pt),
    table.header([*Damaged input*], [*Cost*], [*One word*], [*Printed barcode*]),
    table.hline(stroke: 0.35pt),
    [`rgbrgbrgbr`], [3], [`rgb`], [`rgbrgbrgbr`],
    [`?rv`], [2], [`vr`], [`vrv`],
    [`o??v???y`], [5], [`ovyvo`], [`ovyvoovy`],
    [`??bg?v??`], [4], [`bvbg`], [`bvbgbvbg`],
    [`??b?????`], [1], [`b`], [`bbbbbbbb`],
    [`???`], [1], [`r`], [`rrr`],
    table.hline(stroke: 0.65pt),
  ),
  caption: [The six public barcodes. Each word reproduces the visible colors.
    The six minimum costs sum to 16.],
) <examples>

Even an entirely unreadable barcode requires one instruction to start the
printer. Its minimum cost is unique, although all six one-color words
attain it. A visible mark removes this freedom from the slot that prints it.

#pagebreak()

= Which colors can share a slot?

Index the $n$ marks from zero. Write $D$ for the set of visible positions,
$C$ for the six colors, and $c : D → C$ for the observed coloring. A proposed
program of length #box[$p>0$] assigns a color to each slot in
$R_p = {0, …, p-1}$. Position $i$ reads the slot #box[$q_p (i) = i mod p$].
A word $w : R_p → C$ prints the barcode precisely when $c = w ∘ q_p$ on $D$.

#statement([Theorem], name: [Agreement on fibers])[
  A length $p>0$ is feasible if and only if $c(i)=c(j)$ whenever
  $i,j ∈ D$ and $q_p (i)=q_p (j)$. All feasible words agree on $q_p (D)$.
] <fiber>

#proof[If a word exists, both colors at a shared slot equal the instruction
stored there. Conversely, at each occupied slot choose the color of any
visible mark that reads it. The hypothesis makes the choice independent
of the mark. Fill each unused slot with red. This word reproduces every
visible mark. Each occupied slot has a witness in $D$, so any two feasible
words coincide there. Lean proves these claims in `canPrint_iff_agree` and
`agree_at_visible`.]

#figure(
  table(
    columns: (auto,) + (1fr,) * 8, align: (x, y) => if x == 0 { left } else { center },
    inset: (x: 0.33em, y: 0.3em), stroke: none,
    fill: (x, y) => if y == 2 and (x == 4 or x == 8) { luma(89%) },
    table.hline(stroke: 0.6pt),
    table.header([*Position*], [0], [1], [2], [3], [4], [5], [6], [7]),
    [Visible mark], [`o`], [`?`], [`?`], [`v`], [`?`], [`?`], [`?`], [`y`],
    [Slot at $p=4$], [0], [1], [2], [3], [0], [1], [2], [3],
    [Slot at $p=5$], [0], [1], [2], [3], [4], [0], [1], [2],
    table.hline(stroke: 0.6pt),
  ),
  caption: [At period four, violet and yellow both demand slot 3 (shaded).
    At period five, orange, violet, and yellow occupy three distinct slots.],
) <slots>

In @slots the unequal colors at positions 0 and 3 exclude periods 1 and 3.
Those at positions 3 and 7 exclude periods 2 and 4. Five is therefore the
first feasible period. Slots 1 and 4 remain free, giving $6^2=36$
different shortest words for this row of @examples.

== Why the image matters

In the category of sets, write $I=q_p (D)$ for the occupied slots. The
residue map splits into a surjection $pi$ onto $I$ followed by the inclusion
$iota$ of $I$ in the set of all slots.

#numbered[$ D arrow.r.long^(pi) I arrow.r.long^(iota) R_p,
  quad c = g ∘ pi, quad w ∘ iota = g. $]

The *kernel pair* consists of pairs $(i,j)$ with $q_p (i)=q_p (j)$, with
one projection to $D$ for each coordinate. The surjection $pi$ is their
*coequalizer*. For any target set $X$, every $f : D → X$ that agrees on
these pairs has a unique factor $g : I → X$ satisfying $g ∘ pi = f$
@coequalizers. Existence follows by taking the value at a representative.
Uniqueness follows because each element of $I$ has a representative.

Lean proves this for arbitrary maps and target types in `descend_unique`.
Specialize $X$ to the six colors and $f$ to the visible marks. Choosing red
as a default extends $g$ to a total printer word by `factor_total`.
For period five in @slots, the uniqueness theorem determines slots 0, 2,
and 3. Exactly the other two slots account for the 36 completions.

#pagebreak()

= Certifying the minimum

For a trial length $p$, the executable allocates $p$ empty slots. Each
legible mark either fills an empty slot, confirms its recorded color, or
contradicts it. In the last case the trial stops. The invariant in
`Shared.PartialAssignment.collect_spec` states that a word
extends the final table exactly when it extends the initial table and
satisfies every reading. An empty table admits all words. A consistent
final table admits at least one, obtained by filling its empty slots.
In Lean, `accepts_iff` connects this test to the printer specification.

#statement([Theorem], name: [Optimal instruction count])[
  For each barcode $b$, the solver returns a positive integer $m(b)$ for
  which a printing word exists. Every word that prints $b$ has length at
  least $m(b)$. For a batch, the minimum is $sum_b m(b)$, counting repeated
  rows with their multiplicities.
] <minimum>

#proof[For a nonempty barcode of length $n$, a word of length $n$ can copy
every visible mark to its own slot. For the empty mathematical barcode,
one instruction suffices. The search therefore has a successful candidate
by $max(1,n)$. It tries each positive length in order. By @fiber and
`accepts_iff`, the first success supplies a printing word and excludes
every shorter one. Lean states both conclusions in `minimumCost_spec`.
For a batch, any plan pays at least this minimum on each row.
Adding the inequalities gives `totalCost_le`. Choosing a shortest word
independently for each job attains the sum.]

== Checking the computation

The following command prints 16. Its six summands are listed in @examples.

#listing("lake exe day04 1 < Day04/example.txt")

On the supplied input, 3,945 barcodes require *7,862 instructions*.
An independent calculation collected the positive distances $j-i$ between
unequal visible colors on each row. Period $p$ is forbidden precisely when
it divides one of those distances, since that places both colors in the
same slot. The first surviving length matched the Lean output on every row.
As a smaller exhaustive check, all $3^1+⋯+3^6=1092$ nonempty barcodes of
length at most six over `r`, `b`, and `?` were compared with direct
enumeration of red/blue printer words. On this restricted alphabet red
suffices for every unconstrained slot. Each comparison agreed.

#pagebreak()

= One barcode across many lines

In Part 2 the line breaks are accidental. The first fragment of the public
example, `rro??`, occupies positions 0 through 4. The next fragment, `?g`,
puts its green mark at position 6. Both unreadable marks at the end of
the first fragment advance the printer by one slot each. The line break
advances it by zero.

#statement([Proposition], name: [Continuing a print job])[
  Let $a$ and $b$ be barcode fragments, $p>0$ a period, and $w$ a word of
  length $p$. Then $w$ fits their concatenation $a b$ if and only if it fits
  $a$ and the shifted word $r ↦ w((|a|+r) mod p)$ fits $b$.
] <continuation>

#proof[Positions in the first fragment retain their indices. Position $j$
of the second fragment has index $|a|+j$ in the joined barcode. Shifting
the word by $|a|$ makes it read that same slot because
$(|a| + (j mod p)) mod p = (|a| + j) mod p$. These two cases cover all
positions and prove both directions. Lean checks this in `fits_append_iff`.]

== What does a fragment do to the printer?

Fix a candidate word $w$ of length $p$. A state $r ∈ R_p$ records which
instruction comes next. Each input mark gives a *partial function* on these
states. A question mark advances every state. A visible color advances
only states where the instruction carries that color.

#numbered[$ T_x (r) = cases(
  (r+1) mod p & "if " x = "?" " or " x = w(r),
  "undefined" & "otherwise".) $ <letter-action>]

Take the two-slot word `vr` and start at slot 0. Reading `?r` moves to
slot 1, verifies red there, and returns to slot 0. Reading `r?` fails on
its first mark. The order matters even though the two strings contain
the same marks. The empty string leaves both slots fixed.

#statement([Theorem], name: [Free extension of the letter transitions])[
  Write $f ⋆ g$ for running $f$ and then $g$, with failure propagated.
  There is exactly one assignment $b ↦ T_b$ of partial functions to strings
  that agrees with @letter-action on each mark and obeys
  #box[$T_epsilon = op("id")$] and #box[$T_(a b) = T_a ⋆ T_b$].
] <free-extension>

#proof[Compose the letter transitions from left to right. The empty
composition is the identity, and associativity gives the concatenation
law. For uniqueness, any other assignment must give the same value on
the empty string. On a string $x b$ it must first use the prescribed map for
the letter $x$, then its map for the shorter string $b$. Induction forces
equality on every string. This is the universal property of the free monoid
on the marks @free-monoid.]

#pagebreak()

= From partial functions to the minimum

In Lean a partial function from $S$ to $S$ has type `S → Option S`.
The operation $⋆$ is Kleisli composition for `Option`. It passes a
successful result to the next function and propagates `none` @kleisli.
Lean's `List.foldlM` performs the composition. Our `foldlM_unique` proves
the uniqueness in @free-extension for any state type and any lawful monad.

There is a second way to construct the map for a whole string $b$. Keep
those starting states $r$ for which every visible mark agrees with the
shifted word. On that domain, send $r$ to $(r+|b|) mod p$. This partial
rotation acts as the identity on the empty string and gives @letter-action
on single marks. By @continuation it also respects concatenation. The
uniqueness in @free-extension now identifies the two constructions, including
their domains of failure. Lean records the equality in `fragmentMap_eq_fold`.

In particular, the executable accepts $p>0$ exactly when some word $w$ of
length $p$ gives a partial map defined at slot zero (`accepts_iff_run`).
Minimizing over those periods gives the same cost as @minimum. Part 1 makes
this choice for each row. Part 2 composes all fragments before making it.

== A certificate for the public example

The 14 fragments join to give 70 marks. Repeating the public example word
`rrovbrgogryybvro` reproduces all 23 visible marks. To prove that its
length 16 is minimal, it suffices to examine five pairs of positions.

#figure(
  table(
    columns: (auto, auto, auto, auto), align: (left, center, right, left),
    inset: (x: 0.65em, y: 0.17em), stroke: none, table.hline(stroke: 0.6pt),
    table.header([*Positions*], [*Colors*], [*Gap*], [*Periods excluded below 16*]),
    table.hline(stroke: 0.35pt),
    [27, 38], [`y`, `g`], [11], [1, 11],
    [14, 27], [`r`, `y`], [13], [1, 13],
    [1, 31], [`r`, `o`], [30], [1, 2, 3, 5, 6, 10, 15],
    [0, 36], [`r`, `b`], [36], [1, 2, 3, 4, 6, 9, 12],
    [8, 64], [`g`, `r`], [56], [1, 2, 4, 7, 8, 14],
    table.hline(stroke: 0.6pt),
  ),
  caption: [A period dividing any listed gap would assign two colors to one
    slot. Together the rows exclude every period from 1 through 15.],
) <excluded>

#listing("lake exe day04 2 < Day04/example-part2.txt")

This command prints 16. On the supplied input, concatenating 3,945 lines gives
20,000 marks, of which 6,584 are legible. The minimum is *1,749 instructions*.
An independent check found, for each smaller positive length $p$, two
unequal visible colors exactly $p$ positions apart. At length 1,749 all
observations sharing a slot agree. They determine 1,733 slots and leave 16 free.

#set text(size: 9.5pt)
Manuscript preparation used the scientific-writing workflow in @skills.
#bibliography("references.bib", title: [References], style: "springer-lecture-notes-in-computer-science")
