#import "../typesetting/article.typ": article, statement, proof, listing

#show: article.with(
  title: "Reading a word as it grows",
  subtitle: "Stable windows and random access in Lean 4",
  short-title: "Reading a word as it grows",
  series: "Advent of Code 2026 · Day 8 · Word Pass",
  keywords: ("words", "prefix order", "triangular numbers", "Lean 4"),
  abstract: [
    Each step copies a longer block from a word, reverses it, and appends it.
    A password can straddle the join between the old word and the new block.
    We prove that any stage containing the entire requested window gives the
    same answer. For a window shifted by $10^14$ positions, we trace each
    letter back to the seed and prove that this gives exactly the result of
    extending the word.
  ],
)

= Which letters does a step copy?
Start with the public seed `abcde`. The first step copies its first letter.
The second reads positions 2 and 3 of `abcdea`. Those letters are `bc`,
so the new suffix is `cb`. The third reads positions 3 through 5 of the
eight-letter word and appends `edc`. The puzzle numbers both steps and
letter positions from one @wordpass.

#figure(table(
  columns: (auto, auto, auto, auto), align: (right, center, center, left),
  stroke: none, inset: (x: 7pt, y: 3pt), table.hline(stroke: 0.65pt),
  table.header([*Step*], [*Read*], [*Append*], [*Resulting word*]),
  table.hline(stroke: 0.4pt),
  [1], [`a`], [`a`], [`abcdea`],
  [2], [`bc`], [`cb`], [`abcdeacb`],
  [3], [`cde`], [`edc`], [`abcdeacbedc`],
  [4], [`deac`], [`caed`], [`abcdeacbedccaed`],
  table.hline(stroke: 0.65pt)),
  caption: [The source block is read in full before its reversal is appended.],
) <steps>

Let $W_k$ denote the word after $k$ completed steps, with $W_0$ equal to
the seed. Index the stored letters from zero and let $W[a:b]$ contain the
letters from $a$ up to, but excluding, $b$. Step $k+1$ begins at offset
$k$ and reads $k+1$ letters. Writing $dot.op$ for concatenation gives
$ W_(k+1) = W_k dot.op "reverse"(W_k [k : 2k+1]). $
The step is legal precisely when $2k+1 <= |W_k|$. In Lean, `Stage.extend`
requires this bound, so a shorter source cannot silently supply a partial block.

#statement([Proposition], name: [Length of a legal stage])[
  If the seed has length $s$, the length after $k$ legal steps is
  $ L_k = s + k(k+1)/2. $
] <length>
#proof[
  The initial length is $s$. A legal step $k+1$ appends exactly $k+1$
  letters. Adding this to $L_k$ gives $s+(k+1)(k+2)/2$. In Lean,
  `Stage.length_formula` proves the identity with both sides doubled.
]

#pagebreak()
= When to stop extending the word
A request for $m$ letters starting at one-based position $p$ occupies the
zero-based window $[p-1,p-1+m)$. The right endpoint can equal the word
length. In the public example $p=60$ and $m=8$. By @length the word has
length 60 after step 10 and 71 after step 11. Its 60th letter is the
last letter of step 10, `d`. The first seven letters appended at step 11
are `ceacbed`. Together they give *`dceacbed`*.

#statement([Theorem], name: [Agreement on a window])[
  For a positive start and a seed of at least two letters, the solver
  returns a word of the requested length. Every legal stage that covers
  the window gives that word.
] <agreement>
#proof[
  Each extension preserves its input as a prefix. Two legal words at the
  same stage agree by induction because the seed and the block to copy are
  fixed. It follows that the earlier of any two stages is a prefix of the
  later one (`Stage.prefix_of_le`). Taking a window wholly inside a prefix
  reads exactly the same letters in the longer word. This is
  `Shared.window_of_prefix`, applied to the two stages by `Stage.window_eq`.

  For existence, the first step needs one letter and the second needs
  three. Two seed letters give at least three after the first step.
  Thereafter the required source endpoint increases by two at each step,
  while each extension adds at least two letters. Thus each next block is
  available (`Stage.has_block`). Every extension decreases the number of
  letters missing from the requested window, so the scan reaches a covering
  stage. Lean proves existence in `part1_total` and the length and agreement
  of any returned answer in `part1_spec`.
]

== Reading the supplied window
For the eight-letter personal seed, the request covers positions 1529 through
1544. From @length, step 54 ends at 1493 and step 55 ends at 1548. The new
block starts at position 1494 and reads the old positions 109 down to 55.
Consequently positions 1529 through 1544 read old positions 74 down to 59.
The resulting password is *`gvcnrpvcfwrngvcn`*.

The Part 1 executable uses an array to copy and reverse each block and stops as
soon as the whole window is present. A one-letter seed can supply the first
step. If a request reaches beyond the resulting two letters, the solver
reports the incomplete source block. The public run can be reproduced with

#listing("lake exe day08 1 < Day08/example.txt")

#pagebreak()
= Finding a letter without building the word
Part 2 adds $10^14$ to the one-based start and keeps the same seed and width.
Consider a single requested letter at zero-based index $i$. If $i<s$, we
can read it directly from the seed. Otherwise it first appeared in a copied
block. With $T_k=k(k+1)/2$, its block is the unique one satisfying
$ T_k <= i-s < T_(k+1). $
The strict upper bound assigns the first letter at a join to the new block.
The search starts with bounds 0 and $i-s+1$. Lean’s `Shared.Triangular.locate`
returns $k$ by bisection, together with proofs of both inequalities.

The block starts at $L_k=s+T_k$. At offset $r=i-L_k$, the reversal reads
back from the last source index, $2k$. The original letter therefore lies at
$ j = 2k-r. $
For instance, in @steps the last block starts at index 11. Its second letter
has $k=3$ and $r=1$, so it came from index 5, the letter `a`. The same
calculation works when a word is too long to store.

#statement([Theorem], name: [Random access agrees with extension])[
  On a positive start $p$ and width $m$, the fast Part 2 reader returns
  the same result as the Part 1 generator at start $p+10^14$ and width $m$.
] <random>
#proof[
  Induct on a legal stage containing $i$. The seed case is a direct lookup.
  An index in the old prefix retains its letter. In the appended block,
  @length identifies the binary search interval. Reversal takes offset $r$
  to the earlier index $j$. That index is in the preceding word, where
  the induction hypothesis applies. For seeds of length at least two,
  $2k <= T_k+1 < L_k$, so each reflection strictly decreases the index.
  This is the termination argument for `seedIndex`. The letterwise result
  is `Stage.get_eq_seedIndex`. Applying it at every index of the window
  proves `readWindow_eq_part1`. Shorter seeds use the existing finite
  generator. Substituting the shifted start gives `part2_spec`.
]

== Six reflections to the public seed
The public request starts at one-based position $100000000000060$. Its
first letter follows the sequence of *zero-based* indices below.
$ 100000000000059 arrow.r 26534396 arrow.r 12147 arrow.r 258 arrow.r 44 arrow.r 13 arrow.r 4. $
At index 4 the seed `abcde` gives `e`. Tracing the other seven letters
gives *`edebcaac`*. For the personal input the adjusted start is
$100000000001529$, and the 16 letters are *`gnfwrrncvgnfrpvg`*.

#listing("lake exe day08 2 < Day08/example.txt")

#set text(size: 9.5pt)
Manuscript preparation used the scientific-writing workflow in @skills.
#bibliography("references.bib", title: [References], style: "springer-lecture-notes-in-computer-science")
