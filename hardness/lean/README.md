# Lean files: the wiring and the switch

The combinatorial parts of the reduction from the exact cover problem: the wiring of the switches (number of closed curves of the template) and the table of the switch (exactly two of the 10395 pairings of its twelve rays). The column Paper names the statement of the paper.

## Files

- `Wiring.lean`: the strands, the connections, the switches, and the number of closed curves.
- `Switch.lean`: the twelve rays, the crossing graph of a pairing, and the search through all pairings.
- `gen/table.py`: computes the numbers and lists of `Switch.lean` from the rays in exact arithmetic and prints them.
- `gen/mutate.py`: the mutation tests.

Both Lean files are written by hand, with the number `farTable`, the codes of the two pairings and the two spanning trees taken from the output of `gen/table.py`. Each file imports Mathlib only and compiles on its own.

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

No theorem has a hypothesis that stands for an unproved step. Finite checks are evaluated by the kernel (`decide +kernel`).

## The proof of `switch_table`

`search` goes through the pairings by giving the first ray without a partner every possible partner, and leaves a branch as soon as more than five crossings are present. A complete pairing with five crossings is OFF, or ON, or there is a set of rays that no edge of the graph leaves. The kernel evaluates the search once for every partner of the ray 0 (`search_1` to `search_11`). It works on numbers: `farTable` holds one bit for every statement "on the ray i the line of j is met farther out than the line of a", and `farB_iff` proves all these bits from the coordinates.

## Not formalized

The geometric part:

- Lemma 5.1: that a pairing is valid (every face of the union of the six wedges contains exactly one far sector) if and only if the union is connected and has five crossings. The paper proves this by Euler's formula.
- That contracting the pairs of `endGraph f` gives the crossing graph of the wedges; this is an explanation of the definition, no theorem uses it.
- Lemma 6.1: that the links on the lines of the frame form a path from A to B that replaces the cut connection and does not change the number of closed curves. The Lean theorems count the closed curves formed by the strands and the connections.
- That the drawn template follows these strands and connections, and everything else on points and drawings: the forcing of the links, the star mesh, the criterion, the placement, and Theorems A and B.

## Versions and re-check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In a Lake project with these versions copy this folder to a folder `<folder>` and run from the project root `lake env lean <folder>/Wiring.lean` and `lake env lean <folder>/Switch.lean`. A file passes if the exit status is 0 and the output consists of one line for each of these names, in this order, and nothing else. The line is `'<namespace>.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`, with the namespace that stands at the top of the file; for `switch_strands` the list is `[propext]`.

| File | Expected names | Run time |
|---|---|---|
| `Wiring.lean` | `idx_cyc`, `cyc_pair`, `sameCycle_iff`, `wiring_count`, `wiring_single_iff`, `wiring_single_iff_exactCover` | 75 to 280 s |
| `Switch.lean` | `common_point`, `no_three`, `isTree_iff`, `search_sound`, `switch_table`, `switch_two`, `card_pairings`, `switch_strands` | 110 to 240 s |

Run times on a laptop, one or two threads, other programs running. `Switch.lean` needs up to 3.6 GB of memory.

Table: `python <folder>/gen/table.py` prints the numbers and lists of `Switch.lean`; its assertions check the common points and that no three lines meet.

Mutation tests: `python <folder>/gen/mutate.py <empty folder>` from the project root; names such as `Switch_A` behind the folder select copies. It compiles 5 changed copies, and all were refused:

| Copy | Change | Theorems that break |
|---|---|---|
| `Wiring_A` | loop strands closed up in the order of the triples, not in the reverse order | `sameCycle_iff`, `wiring_count`, `wiring_single_iff`, `wiring_single_iff_exactCover` |
| `Wiring_B` | no exchange in the state ON | the same four |
| `Wiring_C` | j in place of j - 1 in the count | `wiring_count`, `wiring_single_iff`, `wiring_single_iff_exactCover` |
| `Switch_A` | one direction reflected | `no_three`, `search_sound`, `switch_table`, `switch_two` |
| `Switch_B` | one base point moved | `search_sound`, `switch_table`, `switch_two` |
