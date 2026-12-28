# Lean 4 formalization: eight points, the count for points on a line, and the arithmetic

Three parts of the paper on straight-line sona drawings with few links: the lemma on eight points, the count behind the lower bound for points on a line, and the arithmetic of the proofs. The column Paper names the statement of the paper.

## Files

- `EightPoints.lean`: eight points with increasing abscissae, no three on a line.
- `LowerCount.lean`: a closed polygon that meets every gap between points on a line.
- `Counts.lean`: the counts and the final inequalities in the proofs of Theorems A, C and D, of Theorem 5.2 and of Corollary 4.3, as statements on numbers.
- `gen/mutate.py`: the mutation tests.

The Lean files are written by hand. Each imports Mathlib only and compiles on its own.

## How the definitions match the paper

`EightPoints.lean`. The points are `q 0, ..., q 7` in the real plane (`Real` times `Real`), so `q i` is the point q_(i+1) of the paper.

- "Points with increasing abscissae": `StrictMono fun i => (q i).1`.
- "No three of them on a line": `NoThreeOnLine q`, no three different indices give points that are `Collinear` in the sense of Mathlib; vertical lines are included.
- "A line that contains none of the eight points": numbers `m`, `k` with `Avoids m k q`; the line is y = m x + k, so it is not vertical. The paper says only "a line"; since the theorem gives a line that is not vertical, it gives the paper's statement and a little more.
- "Separates p from r": `Separates m k p r`, one of the points is strictly above the line and the other strictly below it.
- Alternative (a), "for some i in {1,2,3} a line separates q_i from q_(i+1), q_(i+2) from q_(i+3), and q_(i+4) from q_(i+5)": the three cases are written out as `OneLine q 0 1 2 3 4 5`, `OneLine q 1 2 3 4 5 6`, `OneLine q 2 3 4 5 6 7`.
- Alternative (b), "a polygonal path with two links and increasing abscissae": `TwoLinks q` gives the lines l: y = m x + k and l': y = m' x + k' that carry the links. They are different, contain none of the eight points and meet at an abscissa `X` strictly between those of q_4 and q_5. l separates q_1 from q_2 and q_3 from q_4; l' separates q_5 from q_6 and q_7 from q_8. The path of the paper is the part of l up to `X` followed by the part of l' from `X` on. As q_1, ..., q_4 lie left of `X` and q_5, ..., q_8 right of it, the path has the same points above and below as l and l' at these abscissae. `TwoLinks q` asks that the two whole lines contain none of the eight points; this is more than (b) asks, and it is what the block lemma (Lemma 7.4) uses.
- The path as an object: `bend m k m' k' X` is the function that equals m x + k for x up to `X` and m' x + k' from there on; its graph is the path, continued to both sides. `SeparatesGraph f p r` says that one of p, r is strictly above the graph of f and the other strictly below. `TwoLinkPath q` says: m and m' are different, `X` is strictly between the abscissae of q_4 and q_5, the function is continuous and equal to the two linear functions on the two sides of `X`, its graph contains none of the eight points and separates the four pairs. This is alternative (b) as printed.
- Lines of any direction: `SeparatesGen A B C p r` and `OneLineGen q a b c d e f` are the analogues of `Separates` and `OneLine` for the line A x + B y = C with A, B not both 0.

`LowerCount.lean`. The line is the first coordinate axis.

- "A closed polygon with m links": the vertices `v` in cyclic order, a map from `ZMod m` to the real plane; `link v i` is the closed segment from vertex `i` to vertex `i + 1`. Nothing is asked about self-crossings.
- "The line contains no vertex": `(v i).2` is not 0, for all `i`.
- "The points cut the line into c + 1 intervals, two of them unbounded": `gap x j` for `j = 0, ..., c`, the numbers right of the first `j` points and left of the others.
- "The polygon meets each interval": the hypothesis `hgap`. In the paper it follows from the faces of the drawing: the two ends of each interval lie in different faces.
- The numbers `x` need not increase. If they do not, some gap is empty and `hgap` cannot hold. For `m = 1` and `m = 2` the vertices do not form a polygon; the theorems hold for them as well. `m = 0` is excluded by `NeZero m`.
- `ev c`: the even one of c + 1 and c + 2, defined as c + 2 if c mod 2 = 0 and c + 1 otherwise.

`Counts.lean`. No geometric object occurs. `ev` is as above. `Lval n` is the value that Theorem A gives for L(n). `crossOK m n` is the condition of Corollary 4.3 on m and n, multiplied by 2 and with the subtractions moved to the other side: 2 n ≤ m (m - 4) + 4 for even m, and 2 n ≤ m (m - 3) + 2 and 2 n ≠ m (m - 3) for odd m.

## Theorems

`EightPoints.lean`

| Lean name | Paper | Meaning |
|---|---|---|
| `three_of_area` | Lemma 7.5, first paragraph of the proof | if the line through two of the points has two further points on different sides, then some line contains none of the eight points, separates these two, and separates each of the first two from a prescribed further point |
| `twoLinks_of_area` | Lemma 7.5, last paragraph of the proof | if q_5 is below the line q_1q_4 and q_4 is below the line q_5q_7, or both are above, then alternative (b) holds |
| `eight_points` | Lemma 7.5 | alternative (a) or alternative (b) holds |
| `example8_spec` | Figure 6 | the eight points of the figure satisfy the hypotheses of `eight_points`, and no line y = m x + k is as in (a) for them |
| `twoLinkPath_of_twoLinks` | Lemma 7.5 (b) | for increasing abscissae, `TwoLinks q` gives `TwoLinkPath q` |
| `eight_points_path` | Lemma 7.5 | alternative (a) holds or there is a path as in `TwoLinkPath q`; this is the lemma with (b) as printed |
| `oneLine_of_gen`, `gen_of_oneLine` | Lemma 7.5 (a) | for increasing abscissae, a line of any direction that separates three pairs with increasing indices is not vertical; so `OneLineGen` and `OneLine` agree for the three cases of (a) |
| `example8_no_line` | Figure 6 | no line of any direction is as in (a) for the eight points of the figure |
| `example8_path` | Figure 6 | the eight points of the figure have a path as in `TwoLinkPath` |
| `convex_two_pairs`, `convex_two_pairs_gen` | Section 10, the sentence on points on the graph of a convex function | for six points with increasing abscissae on the graph of a convex function, no line separates the first from the second, the third from the fourth, and the fifth from the sixth |

`LowerCount.lean`

| Lean name | Paper | Meaning |
|---|---|---|
| `even_sign_changes` | Lemma 2.2, last sentence of the proof | a cyclic sequence of nonzero real numbers changes its sign an even number of times |
| `crossing_count` | Lemma 2.2, counting step | if the polygon meets each of the c + 1 gaps, the number of links that cross the line is even and at least c + 1 |
| `parity_lower` | Lemma 2.2, counting step | so the polygon has at least c + 1 links, and at least c + 2 links if c is even |
| `links_ge_ev` | Lemma 2.2, counting step | so the polygon has at least `ev c` links |
| `all_links_cross` | Proposition 4.1, proof of (i) | if moreover the polygon has exactly c + 1 links, every link has its ends on different sides of the line |
| `four_crossings` | Theorem A, lower bound for n = 3 | for c = 3 and at most five links, exactly four links cross the line |
| `fig1_spec` | Figure 1 | the six vertices of Figure 1 and the points (1/2, 0), ..., (9/2, 0) satisfy the hypotheses of `crossing_count` with m = 6, c = 5: no vertex is on the line, and for j = 0, ..., 5 a link meets the line at the abscissa j. So the hypotheses can hold, and c + 1 is attained |

`Counts.lean`

| Lean name | Paper | Meaning |
|---|---|---|
| `ev_even` | Section 1.2 | `ev c` is even |
| `Lval_spec` | Theorem A and the sentence after it | `Lval n = ev n` for n other than 1 and 3; `Lval 1 = ev 1 + 1`, `Lval 3 = ev 3 + 2`; `Lval n ≤ n + 3`, with equality only for n = 3 |
| `chain_items` | Theorem A, upper bounds | every odd n ≥ 5 is 4 j + 1 with j ≥ 1, and then 6 + 4 (j - 1) = n + 1, or 4 j + 7, and then 8 + 4 j = n + 1 |
| `min_links_five_six` | Corollary 4.3, last sentence | the least m ≥ 3 with `crossOK m n` is 6 for n = 5 and 5 for n = 6 |
| `even_four_six` | Theorem 5.2, proof | every even number other than 2 is 4 r + 6 s with s ≤ 1 |
| `near_items` | Theorem 5.2, proof | under the hypothesis on c and d there are r and s ≤ 1, with d + r + s ≥ 1, such that the number K of items is `ev c` |
| `thmC_small`, `thmC_blocks`, `thmC_count`, `thmC_second` | Theorem C, proof | n + 3 ≤ 4n/5 + 24 for n ≤ 16; N ≥ (n - 16)/10; the last display of the first statement; the count of the second statement |
| `thmD_remark` | the paragraph after Theorem D | `ev (6 d + 4)` = 6n/7 + 18/7 for n = 7 d + 4 |
| `thmD_last` | Theorem D, last statement | c ≥ 6 (n - c) + 5 gives c > 6n/7 |
| `thmD_case1_small`, `thmD_case1`, `thmD_case1_final` | Theorem D(ii), Case 1 | the case c ≤ 10; 1 ≤ d' < d, c ≥ 6 d' + 5 and the display; the bound 118n/119 + 18 |
| `loose_places`, `loose_many`, `loose_few` | Theorem D(ii), loose groups | the k-th place is at most a - 4 if 112 k ≤ a + 3; the two estimates |
| `block_end`, `block_size` | Theorem D(ii), blocks | c' ≤ 6 d' + 10; d' ≥ 17, at least 124 points, and the display |
| `pair_cost` | Theorem D(ii), a loose group and the block behind it | the display and the two numerical facts given as its reason |
| `T_least` | Theorem D(ii), the choice T = 107 | for a block of the least size T + ⌈(T - 10)/6⌉ the estimate holds for T = 107 and fails for every smaller T |
| `rest_small`, `thmD_case2_final` | Theorem D(ii), the end | the rest has fewer than n/17 points; the last display and the bound of (ii) |

In `Counts.lean` the hypotheses of each theorem are the numerical facts that the paper derives from drawings at that step. For example `thmC_blocks` assumes that the blocks use at most 10 N points and that at most 14 points are left. That these facts hold for the drawings is not formalized.

## The proof of `eight_points`

It follows the paper with its high and low middle segments, but uses the orientations of triangles in place of the connected family of lines through two segments. If no line separates the three pairs {a,b}, {c,d}, {e,f}, then by `three_of_area` every line through a point of one pair and a point of another has the third pair on one side. So the eight triangles with one vertex from each pair have the same orientation; this is "high" or "low" for the middle pair. The first three pairs and the pairs that begin with q_2 share the triangle q_2q_4q_6, the latter and the last three pairs share the triangle q_3q_5q_7. So if (a) fails, all these triangles have the same orientation, the mixed cases do not occur, and `twoLinks_of_area` applies to q_1q_4q_5 and q_4q_5q_7.

## Hypotheses that stand for unformalized steps

- `EightPoints.lean`: none.
- `LowerCount.lean`: `hgap` (the polygon meets each gap), in `crossing_count`, `parity_lower`, `links_ge_ev`, `all_links_cross` and `four_crossings`. In `fig1_spec` it is proved for the polygon of Figure 1.
- `Counts.lean`: none; see the remark below the table.

## Not formalized

- Everything about polygons as drawings and about their faces: the definition of a sona drawing and of L(S), Euler's formula and the number of crossings, and that points in different faces force the polygon to meet each gap (`hgap`).
- In the proof of Lemma 2.2: that the line can be moved off the vertices with the points staying in their faces.
- The lower bound 6 for three points on a line except for the count `four_crossings`, and all upper bounds.
- That the polygon of Figure 1 is a drawing of the five points; `fig1_spec` is only about its crossings with the line.
- In Corollary 4.3: that the minimum is given by the condition, and that it is asymptotic to the square root of 2n.
- The use of Lemma 7.5 in Theorem C: the block lemma, the count of links, the joining of curves, and that the lines can also avoid the other points of S.
- The remark in the proof of Lemma 7.5 that a line as in (a) exists if and only if some line meets the three closed segments; the Lean proof does not need it.
- All other statements of the paper.

## Versions and re-check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In a Lake project with these versions copy this folder to `R/gj61` and run from the project root `lake env lean R/gj61/EightPoints.lean`, `lake env lean R/gj61/LowerCount.lean` and `lake env lean R/gj61/Counts.lean`. A file passes if the exit status is 0 and the output consists of the lines `'GJ61.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`, one for each of these names in this order, and nothing else. For the five names of `Counts.lean` marked with a star the list is `[propext, Quot.sound]`.

| File | Expected names | Run time |
|---|---|---|
| `EightPoints.lean` | `three_of_area`, `twoLinks_of_area`, `eight_points`, `example8_spec`, `twoLinkPath_of_twoLinks`, `eight_points_path`, `oneLine_of_gen`, `gen_of_oneLine`, `example8_no_line`, `example8_path`, `convex_two_pairs`, `convex_two_pairs_gen` | 45 to 95 s |
| `LowerCount.lean` | `even_sign_changes`, `crossing_count`, `parity_lower`, `links_ge_ev`, `all_links_cross`, `four_crossings`, `fig1_spec` | 90 s |
| `Counts.lean` | `ev_even`, `Lval_spec`, `chain_items`\*, `min_links_five_six`, `even_four_six`\*, `near_items`\*, `thmC_small`, `thmC_blocks`, `thmC_count`, `thmC_second`, `thmD_remark`, `thmD_last`, `thmD_case1_small`, `thmD_case1`, `thmD_case1_final`, `loose_places`\*, `loose_many`, `loose_few`, `block_end`\*, `block_size`, `pair_cost`, `T_least`, `rest_small`, `thmD_case2_final` | 35 to 100 s |

Run times in a container on a laptop with other programs running; they vary with the load.

Mutation tests: `python R/gj61/gen/mutate.py` from the project root. It compiles nine changed copies, one after the other, and each must be refused; the last line of the output is `all mutations broke the proofs`. In six of the nine the changed statement is false. In the other three (the last pair of `TwoLinks` replaced, the bend of the path moved, a vertex of Figure 1 moved) the changed theorem may still be true, and the test shows only that the proof depends on the changed place; in the test with Figure 1 the auxiliary lemma `fig1_point` becomes false.
