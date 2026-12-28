# Lean files: the wiring, the switch and the gap

The combinatorial parts of the reduction from the exact cover problem: the wiring of the switches (number of closed curves of the template) and the table of the switch (for exactly two of the 10395 pairings of its twelve rays the crossing graph is a tree). A third file holds the arithmetic and the plane geometry of Section 9 that do not refer to drawings. The column Paper names the statement of the paper.

## Files

- `Wiring.lean`: the strands, the connections, the switches, and the number of closed curves.
- `Switch.lean`: the twelve rays, the crossing graph of a pairing, and the search through all pairings.
- `Gap.lean`: the discs of the copies in Proposition 9.1 (no line meets three of them), and the inequalities with the exponents in the proof of Theorem B.
- `gen/table.py`: computes the numbers and lists of `Switch.lean` from the rays in exact arithmetic and prints them.
- `gen/mutate.py`: the mutation tests.

The Lean files are written by hand, with the number `farTable`, the codes of the two pairings and the two spanning trees taken from the output of `gen/table.py`. Each file imports Mathlib only and compiles on its own.

## The wiring: definitions

- "The elements and the triples are ordered": the elements are a finite type `X`, the triples are numbered by a finite type tau, both with a linear order; `T : tau -> Finset X` gives the triples. The size 3 of the triples is not used, and neither is that they are different: the theorems hold for every finite family of finite sets. "The triples cover X" is the hypothesis `hT`: every x is in T t for some t.
- "The pairs (x,T) with x in T, in the order of the triples": `At T x` is the type of the triples that contain x, with the order of the triples; its elements are I_1, ..., I_n. `Inc T` is the type of all pairs, ordered by the element first and by the triple second, so that the block of an element is followed by the block of the next element.
- "Each pair has a root strand and a loop strand": `Strand T`, a pair together with `Kind.root` or `Kind.loop`. A strand stands for its in-end, and for its out-end in the state OFF.
- "Next in the cyclic order": `cyc alpha` is the permutation of a finite linear order that sends every element to the next one and the greatest to the least. `idx_cyc` proves this in terms of positions, and `cyc_pair` proves that the pair after I_p is I_(p+1) in the same block, or the first pair of a block if I_p is the last one of its block.
- "Root connections": `connect T` sends the root out-end of a pair to the root in-end of the next pair in the cyclic order of all pairs. This contains the cut connection from the last pair of the last element to the first pair of the first element.
- "Loop connections": `connect T` sends the loop out-end of (x,t) to the loop in-end of the pair before it in the cyclic order of the pairs of x, so I_(p+1) goes to I_p and I_1 goes to I_n; if n = 1 the two ends of the loop strand are joined.
- "In the state ON the two out-ends of every position are exchanged": `switch T on`, where `on : tau -> Prop` is an arbitrary choice of ON triples. All positions of a triple have the same state.
- "The closed curves": the cycles, fixed points included, of the permutation `next T on` that follows a strand from an in-end through the switch to an out-end and along the connection to the next in-end. `numCurves T on` is their number, the number of classes of the relation "in the same cycle".
- "j_x": `numOn T on x`, the number of ON triples that contain x.

There must be at least one element (`Nonempty X`): without strands there is no cycle.

## The switch: definitions

- "The base points and the outward directions": `base`, `dir`. "The point b_i + s w_i": `pt i s`, a point of the real plane.
- "The common point of two lines": `par i j` is its parameter on the line of i; `common_point` proves that the lines of i and j meet exactly at the parameters `par i j` and `par j i`, for all pairs i, j. `no_three` proves that no three lines have a common point.
- "A pairing": `IsPairing f`, where `f i` is the partner of i: f is an involution without fixed point.
- "We cut the two rays of each pair at the common point of their lines": what remains of the ray i are the points `pt i s` with `s >= par i (f i)`. `Cross f i j` says that the remaining rays i and j have a common point behind their cuts.
- "The union of the wedges": `endGraph f` is the graph on the twelve rays in which partners are joined (they share the tip of their wedge) and rays that cross. If each of the six pairs is contracted to one vertex, the crossing graph of the paper is obtained, whose vertices are the wedges and whose edges are the crossings; contracting the six disjoint edges of the pairs, with parallel edges kept, does not change whether a graph is a tree. `isTree_iff` proves that `endGraph f` is a tree if and only if it is connected and there are exactly five crossings, which is the form used in the proof of the paper.
- "The crossing graph, whose vertices are the wedges and whose edges are the crossings": `Wedge f` is the type of the six pairs, each named by the smaller of its two rays, and `wedgeGraph f` joins two different wedges if a ray of one crosses a ray of the other. The number of the edges of the crossing graph, with parallel edges counted, is the number of crossings `(crossSet f).card`. So "the crossing graph is a tree" is the statement that `wedgeGraph f` is connected and `(crossSet f).card = 5`. `connected_iff_wedges` proves that `endGraph f` is connected if and only if `wedgeGraph f` is.
- "Valid": the faces of the union of the wedges and the far sectors are not defined in Lean. In `valid_iff_isTree` and `switch_valid` they are given from outside: a finite type `F` for the faces and a map `sector : Fin 12 -> F` for the face that contains each far sector; "every face contains exactly one far sector" is `∀ φ : F, ∃! k, sector k = φ`.

## The gap: definitions

- "The centres `γ_k = (x_k, 2 - x_k^2)` with `x_k = (2k - t - 1)/(8t)`" (Section 7): `cx t k` is `x_k`, for natural numbers `t` and `k`; the theorems use `1 ≤ k ≤ t`.
- "A line meets the disc `D'_k`": `Meets a b c t k` says that some point `(u, v)` with `a u + b v = c` has distance at most `1/(49 t^2)` from `γ_k`. A line is given by `a`, `b`, `c` with `(a, b) ≠ (0, 0)`.

## Theorems

`Wiring.lean`

| Lean name | Paper | Meaning |
|---|---|---|
| `idx_cyc` | Section 6 | `cyc` goes to the next element, and from the last one to the first one |
| `cyc_pair` | Section 6 | where the root connection of the last pair of a block leads |
| `sameCycle_iff` | proof of Lemma 6.1 | two strands are on one closed curve if and only if they have the same label: the path through all blocks, or the number of a curve inside one block |
| `wiring_count` | Lemma 6.1 | the number of closed curves is 1 + sum over x of abs(j_x - 1) |
| `wiring_single_iff` | Lemma 6.1 | there is one closed curve if and only if every element is in exactly one ON triple |
| `wiring_single_iff_exactCover` | Lemma 6.1 | the same with the words: the ON triples are pairwise disjoint and cover all elements |
| `wiring_lower` | Lemma 6.1 | the number of closed curves is at least 1 + the number of the elements that are not in exactly one ON triple |
| `wiring_two_le_iff` | Lemma 6.1 | there are at least two closed curves if and only if some element is not in exactly one ON triple |
| `wiring_all_off` | Lemma 6.1 | if all switches are OFF, there are 1 + (number of elements) closed curves |
| `wiring_one_triple` | Example 8.1 | for one triple with three elements there are four closed curves in the state OFF and one in the state ON |
| `inner_curve` | proof of Proposition 9.1, Step 5 | if the element x is not in exactly one ON triple, there is a closed curve all of whose strands belong to pairs of x, and some strand is not on this curve |

`Switch.lean`

| Lean name | Paper | Meaning |
|---|---|---|
| `common_point`, `no_three` | Section 5 | the twelve lines are in general position, and `par` gives their common points |
| `isTree_iff` | proof of Lemma 5.1 | tree means connected with five crossings |
| `search_sound` | Lemma 5.1 | a successful run of the search on a partial pairing covers every pairing that extends it |
| `switch_table` | Lemma 5.1 | for a pairing f the graph is a tree if and only if f is OFF or ON |
| `switch_two` | Lemma 5.1 | the set of these pairings is {OFF, ON}, and the two are different |
| `card_pairings` | Lemma 5.1 | there are 10395 pairings |
| `switch_strands` | Section 5 | the table of the strands: in the state ON the out-ends of the root strand and the loop strand of every position are exchanged |
| `crossSet_off`, `crossSet_on` | proof of Lemma 5.1 | the five crossings of OFF are those of the rays 2,4; 4,10; 1,6; 5,8; 10,11, and those of ON are 1,6; 3,6; 0,7; 5,8; 5,9 |
| `valid_iff_isTree` | proof of Lemma 5.1 | under the hypotheses `euler` and `conn` (below): every face contains exactly one far sector if and only if the graph is a tree |
| `switch_valid` | Lemma 5.1 | under the same two hypotheses: a pairing is valid if and only if it is OFF or ON |
| `connected_iff_wedges` | proof of Lemma 5.1 | the graph on the twelve rays is connected if and only if the crossing graph of the six wedges is |
| `switch_table_wedges` | Lemma 5.1 | the crossing graph of the wedges is connected and there are five crossings if and only if the pairing is OFF or ON |

`Gap.lean`

| Lean name | Paper | Meaning |
|---|---|---|
| `no_line_three_discs` | proof of Proposition 9.1, "No line meets three of the discs" | for 1 ≤ k1 < k2 < k3 ≤ t, no line a x + b y = c with a^2 + b^2 = 1 meets the three discs of radius 1/(49 t^2) around the centres with these numbers |
| `no_line_three_discs'` | the same | the same for every line, (a, b) ≠ (0, 0) |
| `card_meets_le_two` | proof of Proposition 9.1, Step 3 | a set of numbers k between 1 and t whose discs a line meets has at most two elements |
| `exists_clean_disc` | proof of Proposition 9.1, Step 3 | if 2r < t, then for any r lines there is a k between 1 and t such that none of them meets the disc of k |
| `exists_exponent` | proof of Theorem B | for 0 < c < 1/74 there is an integer a ≥ 1 with a (1 - 74c) > 24c |
| `gap_exponent`, `gap_exponent_74` | proof of Theorem B | if C > 0, c > 0, a ≥ 1 and E c < a (for E = 74a + 24: if a (1 - 74c) > 24c), there is an m0 such that for all m ≥ m0 and all real s with 0 ≤ s ≤ C m^E: s^c ≤ m^a / 2 and m^a ≥ 3 |
| `approx_decides` | proof of Theorem B, second statement | for c < c' there is an s0 such that for all s > s0 and all real K, L, v with abs(v - L) ≤ s^c: if L = K then v ≤ K + s^c, and if L ≥ K + s^c' then v > K + s^c |
| `scale_eps` | proof of Theorem B | 1000 t (144 (832000 t^2 (t m))^4)^3 = 1000 * 144^3 * 832000^12 * t^37 m^12, the value of 1/ε |

Two theorems have hypotheses that stand for steps not proved in Lean: `valid_iff_isTree` and `switch_valid` assume `euler`, that the number of faces is 7 + (number of crossings), and `conn`, that `endGraph f` is connected if and only if the map `sector` is injective, that is, no face contains two far sectors. The paper obtains the first from Euler's formula and the second from the plane. No other theorem has such a hypothesis. Finite checks are evaluated by the kernel (`decide +kernel`).

In `gap_exponent` the bound `s ≤ C m^E` is a hypothesis as well: that the constructed set has at most `C m^(74a+24)` points is the estimate of the paper and is not formalized.

## The proof of `switch_table`

`search` goes through the pairings by giving the first ray without a partner every possible partner, and leaves a branch as soon as more than five crossings are present. A complete pairing with five crossings is OFF, or ON, or there is a set of rays that no edge of the graph leaves. The kernel evaluates the search once for every partner of the ray 0 (`search_1` to `search_11`). It works on numbers: `farTable` holds one bit for every statement "on the ray i the line of j is met farther out than the line of a", and `farB_iff` proves all these bits from the coordinates.

## Not formalized

The geometric part:

- Lemma 5.1: the faces of the union of the six wedges and the far sectors, and with them the two facts that `valid_iff_isTree` assumes: that the union has 7 + (number of crossings) faces (Euler's formula), and that it is connected if and only if no face contains two far sectors. So "valid if and only if tree" is proved in Lean only from these two hypotheses.
- That a connected graph with parallel edges on six vertices is a tree if and only if it has five edges; `switch_table_wedges` states the tree property of the crossing graph in this form.
- Lemma 6.1: that the links on the lines of the frame form a path from A to B that replaces the cut connection and does not change the number of closed curves. The Lean theorems count the closed curves formed by the strands and the connections.
- That the drawn template follows these strands and connections, and everything else on points and drawings: the forcing of the links, the star mesh, the criterion, the placement, and Theorems A and B.
- Proposition 9.1 apart from the statements on the discs in `Gap.lean` and the closed curve of `inner_curve`; that a link or a segment meets at most the discs that its line meets is not stated.
- Theorem B apart from the inequalities in `Gap.lean`: the bound for the number of points, the choice of the scales and the reduction itself.

## Versions and re-check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In a Lake project with these versions copy this folder to a folder `<folder>` and run from the project root `lake env lean <folder>/Wiring.lean`, `lake env lean <folder>/Switch.lean` and `lake env lean <folder>/Gap.lean`. A file passes if the exit status is 0 and the output consists of one line for each of these names, in this order, and nothing else. The line is `'<namespace>.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`, with the namespace that stands at the top of the file; for `switch_strands` the list is `[propext]`.

| File | Expected names | Run time |
|---|---|---|
| `Wiring.lean` | `idx_cyc`, `cyc_pair`, `sameCycle_iff`, `wiring_count`, `wiring_single_iff`, `wiring_single_iff_exactCover`, `wiring_lower`, `wiring_two_le_iff`, `wiring_all_off`, `wiring_one_triple`, `inner_curve` | 75 to 280 s |
| `Switch.lean` | `common_point`, `no_three`, `isTree_iff`, `search_sound`, `switch_table`, `switch_two`, `card_pairings`, `switch_strands`, `crossSet_off`, `crossSet_on`, `valid_iff_isTree`, `switch_valid`, `connected_iff_wedges`, `switch_table_wedges` | 110 to 240 s |
| `Gap.lean` | `no_line_three_discs`, `no_line_three_discs'`, `card_meets_le_two`, `exists_clean_disc`, `exists_exponent`, `gap_exponent`, `gap_exponent_74`, `approx_decides`, `scale_eps` | 35 to 40 s |

Run times on a laptop, one or two threads, other programs running; `Gap.lean` was timed in a container with 6.5 GB, where `Wiring.lean` took 34 to 73 s and `Switch.lean` 46 to 83 s. `Switch.lean` needs up to 3.6 GB of memory.

Table: `python <folder>/gen/table.py` prints the numbers and lists of `Switch.lean`; its assertions check the common points and that no three lines meet.

Mutation tests: `python <folder>/gen/mutate.py <empty folder>` from the project root; names such as `Switch_A` behind the folder select copies. It compiles 5 changed copies, and all were refused. The script needs Python and Lean in the same place. A theorem breaks if its proof, or the proof of something it uses, is no longer accepted. For the two changed switches the search is not run again: the proofs stop where the table `farTable` no longer fits the coordinates (`farB_iff`), and for `Switch_A` already at `no_three`. The statements are false for the changed rays (three lines through one point for `Switch_A`, nine tree pairings for `Switch_B`).

| Copy | Change | Theorems that break |
|---|---|---|
| `Wiring_A` | loop strands closed up in the order of the triples, not in the reverse order | `sameCycle_iff`, `wiring_count`, `wiring_single_iff`, `wiring_single_iff_exactCover`, `wiring_lower`, `wiring_two_le_iff`, `wiring_all_off`, `wiring_one_triple`, `inner_curve` |
| `Wiring_B` | no exchange in the state ON | the same nine |
| `Wiring_C` | j in place of j - 1 in the count | `wiring_count`, `wiring_single_iff`, `wiring_single_iff_exactCover`, `wiring_lower`, `wiring_two_le_iff`, `wiring_all_off`, `wiring_one_triple` |
| `Switch_A` | one direction reflected | `no_three`, `search_sound`, `switch_table`, `switch_two`, `crossSet_off`, `crossSet_on`, `switch_valid`, `switch_table_wedges` |
| `Switch_B` | one base point moved | `search_sound`, `switch_table`, `switch_two`, `crossSet_off`, `crossSet_on`, `switch_valid`, `switch_table_wedges` |
