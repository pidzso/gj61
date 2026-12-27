# Lean 4 formalization: eight points, and the count for points on a line

Two parts of the paper on straight-line sona drawings with few links: the lemma on eight points, and the count behind the lower bound for points on a line. The column Paper names the statement of the paper.

## Files

- `EightPoints.lean`: eight points with increasing abscissae, no three on a line.
- `LowerCount.lean`: a closed polygon that meets every gap between points on a line.
- `gen/mutate.py`: the mutation tests.

Both Lean files are written by hand. Each imports Mathlib only and compiles on its own.

## How the definitions match the paper

`EightPoints.lean`. The points are `q 0, ..., q 7` in the real plane (`Real` times `Real`), so `q i` is the point q_(i+1) of the paper.

- "Points with increasing abscissae": `StrictMono fun i => (q i).1`.
- "No three of them on a line": `NoThreeOnLine q`, no three different indices give points that are `Collinear` in the sense of Mathlib; vertical lines are included.
- "A line that contains none of the eight points": numbers `m`, `k` with `Avoids m k q`; the line is y = m x + k, so it is not vertical. The paper says only "a line"; since the theorem gives a line that is not vertical, it gives the paper's statement and a little more.
- "Separates p from r": `Separates m k p r`, one of the points is strictly above the line and the other strictly below it.
- Alternative (a), "for some i in {1,2,3} a line separates q_i from q_(i+1), q_(i+2) from q_(i+3), and q_(i+4) from q_(i+5)": the three cases are written out as `OneLine q 0 1 2 3 4 5`, `OneLine q 1 2 3 4 5 6`, `OneLine q 2 3 4 5 6 7`.
- Alternative (b), "a polygonal path with two links and increasing abscissae": `TwoLinks q` gives the lines l: y = m x + k and l': y = m' x + k' that carry the links. They are different, contain none of the eight points and meet at an abscissa `X` strictly between those of q_4 and q_5. l separates q_1 from q_2 and q_3 from q_4; l' separates q_5 from q_6 and q_7 from q_8. The path of the paper is the part of l up to `X` followed by the part of l' from `X` on. As q_1, ..., q_4 lie left of `X` and q_5, ..., q_8 right of it, the path has the same points above and below as l and l' at these abscissae. The path itself is not an object of the Lean file.

`LowerCount.lean`. The line is the first coordinate axis.

- "A closed polygon with m links": the vertices `v` in cyclic order, a map from `ZMod m` to the real plane; `link v i` is the closed segment from vertex `i` to vertex `i + 1`. Nothing is asked about self-crossings.
- "The line contains no vertex": `(v i).2` is not 0, for all `i`.
- "The points cut the line into c + 1 intervals, two of them unbounded": `gap x j` for `j = 0, ..., c`, the numbers right of the first `j` points and left of the others.
- "The polygon meets each interval": the hypothesis `hgap`. In the paper it follows from the faces of the drawing: the two ends of each interval lie in different faces.

## Theorems

`EightPoints.lean`

| Lean name | Paper | Meaning |
|---|---|---|
| `three_of_area` | Lemma 7.5, first paragraph of the proof | if the line through two of the points has two further points on different sides, then some line contains none of the eight points, separates these two, and separates each of the first two from a prescribed further point |
| `twoLinks_of_area` | Lemma 7.5, last paragraph of the proof | if q_5 is below the line q_1q_4 and q_4 is below the line q_5q_7, or both are above, then alternative (b) holds |
| `eight_points` | Lemma 7.5 | alternative (a) or alternative (b) holds |
| `example8_spec` | Figure 6 | the eight points of the figure satisfy the hypotheses of `eight_points`, and alternative (a) fails for them |

`LowerCount.lean`

| Lean name | Paper | Meaning |
|---|---|---|
| `even_sign_changes` | Lemma 2.2, last sentence of the proof | a cyclic sequence of nonzero real numbers changes its sign an even number of times |
| `crossing_count` | Lemma 2.2, counting step | if the polygon meets each of the c + 1 gaps, the number of links that cross the line is even and at least c + 1 |
| `parity_lower` | Lemma 2.2, counting step | so the polygon has at least c + 1 links, and at least c + 2 links if c is even |

## The proof of `eight_points`

It follows the paper with its high and low middle segments, but uses the orientations of triangles in place of the connected family of lines through two segments. If no line separates the three pairs {a,b}, {c,d}, {e,f}, then by `three_of_area` every line through a point of one pair and a point of another has the third pair on one side. So the eight triangles with one vertex from each pair have the same orientation; this is "high" or "low" for the middle pair. The first three pairs and the pairs that begin with q_2 share the triangle q_2q_4q_6, the latter and the last three pairs share the triangle q_3q_5q_7. So if (a) fails, all these triangles have the same orientation, the mixed cases do not occur, and `twoLinks_of_area` applies to q_1q_4q_5 and q_4q_5q_7.

## Hypotheses that stand for unformalized steps

- `EightPoints.lean`: none.
- `LowerCount.lean`: `hgap` (the polygon meets each gap), in `crossing_count` and `parity_lower`.

## Not formalized

- Everything about polygons as drawings and about their faces: the definition of a sona drawing and of L(S), Euler's formula and the number of crossings, and that points in different faces force the polygon to meet each gap (`hgap`).
- In the proof of Lemma 2.2: that the line can be moved off the vertices with the points staying in their faces.
- The lower bound 6 for three points on a line, and all upper bounds.
- The use of Lemma 7.5 in Theorem C: the block lemma, the count of links, the joining of curves, and that the lines can also avoid the other points of S.
- The remark in the proof of Lemma 7.5 that a line as in (a) exists if and only if some line meets the three closed segments; the Lean proof does not need it.
- All other statements of the paper.

## Versions and re-check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In a Lake project with these versions copy this folder to `R/gj61` and run from the project root `lake env lean R/gj61/EightPoints.lean` and `lake env lean R/gj61/LowerCount.lean`. A file passes if the exit status is 0 and the output consists of the lines `'GJ61.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`, one for each of these names in this order, and nothing else.

| File | Expected names | Run time |
|---|---|---|
| `EightPoints.lean` | `three_of_area`, `twoLinks_of_area`, `eight_points`, `example8_spec` | 100 s |
| `LowerCount.lean` | `even_sign_changes`, `crossing_count`, `parity_lower` | 79 s |

Run times on a laptop with other programs running.

Mutation tests: `python R/gj61/gen/mutate.py` from the project root. It compiles five changed copies, one after the other, and each must be refused; the last line of the output is `all mutations broke the proofs`.
