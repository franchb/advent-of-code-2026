#import "../typesetting/article.typ": article, statement, proof, listing

#show: article.with(
  title: "Which displays can a microwave reach?",
  subtitle: "Bounded words and finite reachability in Lean 4",
  short-title: "Reachable microwave displays",
  series: "Advent of Code 2026 · Day 5 · Rhythmic Factory",
  keywords: ("reachability", "finite-state systems", "fixed points", "Lean 4"),
  abstract: [
    Two people press different sequences of buttons and arrive at the same
    display. From that moment they have exactly the same options. This
    observation lets us sum the displays reachable on a microwave by exploring
    states. We derive a recurrence for a three-press budget and characterize
    unlimited operation on a four-digit screen by a least fixed point.
    For each problem a Lean theorem connects the executable sum to a
    specification of the legal button presses.
  ],
)

= A collision on the keypad
The example microwave starts at zero and has six buttons @factory.
The button `[9]` appends a decimal digit, `[*9]` multiplies, and `[/2]`
divides with rounding down. The button `[1->9]` simultaneously replaces
each occurrence of `1` with `9`. Backspace discards the last digit, leaving
zero when the display had only one. The most unusual button is `[oct]`.
Press it at 9 and the display reads 11, the octal spelling of nine. The
next operation reads that display as decimal eleven. A second press of
`[oct]` therefore gives 13.

Pressing `[9]` twice produces 99. Pressing `[9]`, `[oct]`, and `[1->9]`
also produces 99. We owe the sum one contribution of 99. We must also
preserve the shorter route's allowance for one more press. Grouping by
the *first* depth at which a display appears accounts for both facts.

#figure(
  table(
    columns: (auto, 1fr, auto, auto), align: (center, left, right, right),
    inset: (x: 5pt, y: 5pt), stroke: none,
    table.hline(stroke: 0.7pt),
    table.header([*Presses*], [*New displays*], [*Count*], [*Sum*]),
    table.hline(stroke: 0.35pt),
    [0], [0], [1], [0],
    [1], [9], [1], [9],
    [2], [4, 11, 81, 99], [4], [195],
    [3], [1, 2, 5, 8, 13, 36, 40, 49, 89, 119, 121, 143, 729, 819, 891, 999], [16], [4,064],
    table.hline(stroke: 0.7pt),
  ),
  kind: table, caption: [First appearances on the public keypad. The 22 displays contribute 4,268 in total.],
) <layers>

#pagebreak()
= From button words to sets of displays
Let $K$ be a finite keypad and $D$ a set of displays. Each button $a in K$
acts by a function $f_a : D arrow.r D$. Reading a word means applying
its functions from left to right. For a set $S$ of displays write
$f_a[S] = {f_a(s) bar.v s in S}$. The operation that permits one additional
press is
$ T(S) = S union union.big_(a in K) f_a[S]. $
The first term lets an operator stop early. For a keypad with only `[2]`,
exactly three presses give 222, while at most three give 0, 2, 22, and 222.

#statement([Theorem], name: [Bounded reachability])[
  Starting with $B_0 = {0}$ and taking $B_(k+1) = T(B_k)$, a display $x$
  lies in $B_k$ exactly when some word in $K$ of length at most $k$ ends at $x$.
] <bounded>
#proof[
  The empty word witnesses the claim at depth zero. Suppose the claim
  holds at depth $k$. An old endpoint keeps its witness. An endpoint in
  $f_a[B_k]$ gains a witness by appending $a$ to one for its predecessor.
  Conversely, removing the last button of any nonempty word of length
  at most $k+1$ leaves a word of length at most $k$. The empty word
  continues to witness the initial state.
]

In Lean, `Within` expresses the word condition by a left fold.
The hash set computed by `ball` implements $T$ without requiring an
ordering of the displays. The equivalence in @bounded is `mem_ball`.

== The four-digit rule changes the functions
Part 2 uses the same keypad and permits arbitrarily many presses.
Now $D = {0, 1, dots, 9999}$. Compute a tentative result in the natural
numbers. If it is at least 10,000, keep the current display. For instance,
starting at 4,096, two presses of `[*2]` produce 8,192 and then 8,192 again.
Rejecting overflow at each press matters, since a later division or backspace
could otherwise bring an illegal intermediate value back onto the screen.

With these guarded functions the increasing sequence $B_0, B_1, dots$
must stabilize. Every strict inclusion adds at least one of the 10,000
available displays. Once $T(B_k)=B_k$, every subsequent iteration gives
the same set. Thus unlimited pressing poses a finite question.

#pagebreak()
= Why the worklist can stop
#statement([Theorem], name: [Least closed set])[
  The reachable displays form the smallest subset of $D$ that contains zero
  and is closed under every guarded button.
] <closure>
#proof[
  Zero is reachable by the empty word. Appending one button to a witness
  proves closure. Conversely, take any closed set containing zero. An
  induction along the buttons of a witness keeps every intermediate
  display in that set, including the endpoint. Thus every such set
  contains all the reachable displays.
]

The distinction between *closed* and *smallest closed* is essential. On
a keypad with only `[bksp]`, the full screen range is closed. Starting
at zero, however, the reachable set is the singleton containing zero.

The executable keeps a set of visited displays and a list of displays
awaiting inspection, initially just zero. On the first visit to a display,
it records the display and puts all its button successors on the list.
On later visits it discards the entry. A first visit reduces the number
of unvisited displays. A repeated visit leaves that number unchanged
and shortens the list. This ordered pair decreases lexicographically,
which is the termination argument Lean checks for `visit`.

Every entry comes from zero by legal presses. When the list empties, every
successor of a visited display has itself been visited. By @closure the
visited set is precisely the reachable set. Lean calls the inductive
predicate `Reached` and the membership theorem `mem_closure`.
In both parts the final hash set lists each endpoint once. Any other
duplicate-free list with the same members is a permutation and has the
same sum. These last steps are `boundedSum_spec` and `closureSum_spec`.

== Reproducing the sums
#listing("lake exe day05 1 < Day05/example.txt\nlake exe day05 2 < Day05/example.txt")
The example yields *4,268* and *35,332,647*, with 8,040 displays reachable
in Part 2. On the supplied keypad the corresponding sums are *17,816*
for 86 displays and *39,998,223* for 8,591. An independent breadth-first
enumeration first reached the last new display at depth 12 on that keypad.

#set text(size: 9.5pt)
Manuscript preparation used the scientific-writing workflow in @skills.
#bibliography("references.bib", title: [References], style: "springer-lecture-notes-in-computer-science")
