#import "../typesetting/article.typ": article, statement, proof, numbered, listing

#show: article.with(
  title: "When do three counts determine an answer?",
  subtitle: "A worked proof of frequency selection in Lean 4",
  short-title: "Frequency selection in Lean 4",
  series: "Advent of Code 2026 · Day 1 · Dusty Shed",
  keywords: ("formal verification", "frequency selection", "free monoids", "Lean 4"),
  abstract: [
    Given a list of container IDs, we seek the product of the three
  most frequent IDs and the analogous product for the three least frequent.
  A histogram determines both selections. We characterize that histogram by
  three equations and prove why a strict gap at third place certifies the
  answer. A Lean program turns these arguments into a proof about the IDs it
  actually returns.
  ],
)

= Reading the inventory
Each line of the puzzle input records one container. Repeated IDs indicate
different containers of the same type. An ID therefore plays two roles. During
selection it is a label whose occurrences we count. Only after selection do we
use its numerical value as a factor in the product @dustyshed.

The published example contains 21 records and six distinct IDs. Arrange the
IDs by increasing frequency and the two selections can be read from opposite
ends of @counts.

#let ids = read("example.txt").trim().split("\n").map(x => int(x.trim()))
#let by-count = ids.dedup().sorted(key: x => ids.filter(y => x == y).len())
#let counts = by-count.map(x => ids.filter(y => x == y).len())
#figure(
  table(columns: (1.6fr,) + (1fr,) * by-count.len(),
    align: (left,) + (center,) * by-count.len(), inset: (x: 3pt, y: 6pt),
    stroke: none,
    table.hline(stroke: 0.7pt),
    table.vline(x: 4, stroke: 0.35pt + luma(65%)),
    table.header([*Container ID*], ..by-count.map(x => strong(str(x)))),
    table.hline(stroke: 0.35pt),
    [Occurrences], ..counts.map(str),
    table.hline(stroke: 0.7pt),
  ),
  caption: [The divider separates the three least frequent IDs from the three most frequent.],
  kind: table,
) <counts>
For Part 1 the factors are $57, 43, 76$, giving $57 times 43 times 76 = 186276$.
For Part 2 they are $55, 45, 78$, giving $55 times 45 times 78 = 193050$.
The counts in the second row decide which *IDs* to multiply. A proof must also
explain what would happen if two of those counts were equal.

== Removing one container
Remove one occurrence of ID 76 from the example. Its count falls from four
to three, tying ID 78. In Part 1 the first two choices, 57 and 43, still
outrank all other IDs, yet either 76 or 78 could now fill the third place.
Part 2 encounters the same ambiguity from the other end of the table.
The change affects a single record. It destroys the uniqueness of both
products, which is why the boundary between columns matters.

#pagebreak()

= The three laws of counting
Let $A$ be a type of IDs with decidable equality. For a finite list $X$ of
elements of $A$, write $H(X)(i)$ for the number of occurrences of $i$ in $X$.
Thus $H(X)$ is a function from IDs to natural numbers. Write $X ⧺ Y$ for
concatenation and $delta(x,i)$ for the indicator equal to one when $x=i$ and
zero otherwise. A histogram satisfies the following laws.
#numbered[
$ H([ ])(i) &= 0, \
  H([x])(i) &= delta(x,i), \
  H(X ⧺ Y)(i) &= H(X)(i) + H(Y)(i). $ <laws>
]

#statement([Theorem], name: [Uniqueness of the histogram])[If $F$ obeys the laws in @laws,
then $F(X)(i) = H(X)(i)$ for every finite inventory $X$ and every ID $i$.] <uniqueness>

#proof[Fix an ID $i$ and induct on the inventory. For the empty list both
functions return zero. Suppose $F(T)(i)=H(T)(i)$ for a tail $T$. A nonempty list
with first element $x$ can be written as $[x] ⧺ T$. Applying the concatenation
law, then the singleton law and the induction hypothesis, yields
$ F([x] ⧺ T)(i)
  &= F([x])(i) + F(T)(i) \
  &= delta(x,i) + H(T)(i) \
  &= H([x] ⧺ T)(i). $
This covers every finite list. Since the equality holds for each $i$, the
functions agree.]

The proof of `histogram_unique` in `Shared/Histogram.lean`
follows these steps. Its opening tactic, `funext xs i`, turns equality of
functions into equality at an arbitrary list and ID.

== What the categorical description contributes
Lists form the *free monoid* on the IDs. The operation is concatenation and its
identity is the empty list. A monoid homomorphism preserves the operation and
the identity. Here the target is the set of functions $A -> NN$, with addition
defined one ID at a time. Choosing the indicator function $i mapsto delta(x,i)$ for each generator $x$
determines a unique homomorphism on lists. The uniqueness proved in @uniqueness is this instance
of the universal property of a free monoid @freemonoid.
$ A &arrow.r.long "List"(A) &arrow.r.long (A -> NN) \
  x &mapsto [x] &mapsto (i mapsto delta(x,i)). $
The first arrow inserts a single label into a list. The second is $H$. Their
composite assigns to each label its one-container histogram.

== What information survives counting?
The order disappears because addition of counts commutes. The converse also
holds. If two lists have equal counts and the first starts with $x$, the second
contains an $x$. Remove one copy from each. The remaining counts still agree,
so induction matches the remaining elements. This yields a permutation.
Lean proves the equivalence `histogram_eq_iff_perm` using the library theorem
`List.perm_iff_count`. A histogram therefore identifies exactly those inventories
that differ only by rearrangement @permutation.

#pagebreak()

= Certifying the cut at third place
Let $S$ be the set of IDs observed in $X$. We compare only elements of $S$. Otherwise every absent ID would have count zero and would compete for least
frequent. Define a score $r(i)=s(H(X)(i))$. Smaller scores rank first.
Part 2 uses $s(n)=n$ and Part 1 uses $s(n)=-n$ in the integers, so one
specification covers both directions.

#statement([Definition], name: [Extreme triple])[A list $W$ is an extreme triple when it has length three,
its entries are distinct, each belongs to $S$, and
$ forall i in W, quad forall j in S without W, quad r(i) < r(j). $
Here membership in $W$ refers to its IDs, independently of their order.] <extreme>

The strict inequality crosses the cutoff. For least-frequency counts
$1, 1, 2, 3$, both IDs with count one belong to the triple. For counts
$1, 1, 2, 2$, either ID of count two could occupy the third place and neither
outranks the other. The strict comparison detects this ambiguity.

== From a hash table to a mathematical count
The executable processes each ID $x$ by adding one to its entry in a hash
table. A missing entry reads as zero. Why does the resulting number equal
$H(X)(i)$? The lemma `count_fold` proves a stronger claim for *any* starting
table $M$. After scanning $X$, the entry for $i$ is
$ M(i) + H(X)(i). $
For an empty list the table is unchanged. For a first ID $x$, the update adds
one exactly when $x=i$. Applying the induction hypothesis to the remaining
list with this updated table gives the formula. Allowing an arbitrary starting
table makes that induction step possible. The companion lemma `mem_fold`
shows that the final keys from an empty table are exactly $S$.

#statement([Theorem], name: [Soundness])[Whenever `extremeTriple` succeeds, its
returned list satisfies `IsExtremeTriple` for the given score and input.] <soundness>

#proof[Sorting the table keys preserves their membership and distinctness.
Write the first three sorted keys as $a,b,c$. The program checks that
$r(c)<r(d)$ for every remaining key $d$. Sortedness gives
$r(a) <= r(b) <= r(c)$, so all three beat every remaining key. The count
invariant identifies these scores with the mathematical scores in the
definition. The three keys thus satisfy every clause. With exactly three keys
the comparison is vacuously true. With fewer than three keys the program
returns an error.]

_Why the winning set is unique._ If two valid triples had different sets of
IDs, their equal size would give an ID $i$ in the first alone and an ID $j$
in the second alone. Applying @extreme twice would give both $r(i)<r(j)$
and $r(j)<r(i)$. Thus every valid triple has the same three factors. Their
order in the returned list does not affect the product.

#pagebreak()

= Reading the result and reproducing it
In Lean, @soundness appears directly in the function’s return type.
The following excerpt is the result type of `Day01.extremeTriple`.

#listing("Except String {chosen : List Nat // IsExtremeTriple score ids chosen}")
The outer type allows an error message. A successful value pairs a list with
a proof of the proposition following `//`. The command-line program then
multiplies the IDs in that list. This proof applies to parsed lists of natural
numbers. The command-line runs below also exercise text parsing and printing.

== Results on a second inventory
The local puzzle input has 2,015 records and 500 distinct IDs. For Part 1,
ID 198 occurs seven times and IDs 245 and 857 occur six times each.
The largest count among the remaining IDs is five. For Part 2, IDs 294 and 928
occur once each and ID 628 occurs twice. Every remaining ID occurs at least
three times. The two strict gaps certify the reported products.
$ 198 times 245 times 857 &= 41573070, \
  294 times 928 times 628 &= 171338496. $
These values describe this particular inventory. The bundled example in @counts supplies a public input for repeating both computations.

== Reproducing the example
From the repository root, the following commands build the Lean 4.36.0 proofs,
run each part on the public example, and render this article with Typst.
#listing("lake build\nlake exe day01 < Day01/example.txt\nlake exe day01 2 < Day01/example.txt\ntypst compile --root . Day01/article.typ")
The shared histogram laws live in `Shared/Histogram.lean`. The selection
specification and proof are in `Day01/DustyShed.lean`, and `Day01/Day01.lean`
parses the input and prints the product.

Manuscript preparation used the scientific-writing workflow in _Scientific Agent Skills_ @skills.

#bibliography("references.bib", title: [References], style: "springer-lecture-notes-in-computer-science")
