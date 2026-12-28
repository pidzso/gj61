# Supplementary programs for "Links of straight-line sona drawings: the worst case, convex position, and stability"

This folder belongs to the paper `gj61-links.tex`, `gj61-links.pdf`; the companion paper is in the folder `hardness` of the same repository. A drawing of a finite set S of points in the plane is a closed polygon that crosses itself only properly, avoids S, and has exactly one point of S in every bounded face and none in the unbounded face; L(S) is the least number of its links, and L(n) is the largest L(S) for n points. The paper proves that L(1) = 3, L(3) = 6, L(n) = n+1 for odd n >= 5 and L(n) = n+2 for even n, and that every n points on a line attain L(n) (Theorem A). For n points in convex position L(S) >= n/2, and for n >= 25 L(S) is at most (n+1)/2+3 (n odd) or n/2+6 (n even); for the regular n-gon L(S) = (n+1)/2 for odd n >= 13 and L(S) <= n/2+3 for even n >= 20 (Theorem B). If no three points are on a line, then L(S) <= 4n/5+24, and r groups of ten consecutive points of this kind give L(S) <= n-2r+24 (Theorem C). If c points are on a line and d are not, with c >= 6d+5, or d >= 1 and c = 6d+1 or 6d+2, then L(S) is the even one of c+1 and c+2; if no line has c >= 6(n-c)+5 points, then L(S) <= (118/119)n+18 (Theorem D). The least L(S) for n points is given by Corollary 4.3. For even n from 16 to 60 the regular n-gon has a drawing with n/2+1 links (Proposition 6.9). Two statements rest on a computation: Proposition 6.4, which is the case n = 13 of Theorem B, and Proposition 6.9. Everything else is proved by hand in the paper or cited there; the other programs check tables, carry out the constructions of the proofs on examples, and confirm Lemma 7.5.

Requirements: Python 3 (the runs below used 3.14.11). `eight_points_sat.py` needs the package python-sat (1.9.dev25) and `second_verifier.py` the package mpmath (1.3.0); all other programs need the standard library only. Run every command from this folder. Every program computes in one process and one thread. The last line of the output is `PASS` (exit status 0) or `FAIL` (exit status 1). A command passes if its output has the expected text. The commands marked "control" must end with `FAIL`. Run times are processor times on a laptop.

"Verified" means: the verifier in `drawing.py` has read the polygon and the points, checked that all crossings are proper and that no three links pass through a point, traced all faces, and located every point in its face, in exact arithmetic; it also compares the number of links with the number that the paper states. The point sets are pseudorandom with fixed seeds, so the outputs repeat.

## Layouts (Section 3 and Table 2)

The layouts are read from the two tables in `gj61-links.tex`.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Tables 1 and 2, Lemma 3.5 | conditions (L1) to (L4), (E), the printed signs, the upright items and the crossing graphs, from the matchings and the order of the sizes; the 36 products of two layouts of Lemma 3.5 | `python layouts.py tables` | `all conditions hold` for G, P2, P4, P5, P7; `Table 2: 24 layouts, ... all conditions hold for 24`; `36 of 36`; `PASS` | 1 s |
| Tables 1 and 2, Lemma 3.2 | the same layouts and their mirror images realized with random feet and large slopes: exact intersection of all wedges; Lemma 3.2 on random pairs of wedges | `python layouts.py wedges` | `290 realizations, 3640 pairs of wedges, all crossing numbers as in Lemma 3.2: True`; `5028 random pairs ..., violations 0`; `PASS` | 4 s |
| control: a wrong order of the sizes | P5 with two sizes exchanged | `python layouts.py control` | `(L1) fails at item 0`; `all crossing numbers as in Lemma 3.2: False`; `FAIL` | 1 s |

## Theorem A

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem A, upper bounds (Lemmas 2.3, 3.3, 3.4) | drawings with L(n) links for n = 1 to 25, built by the proof for points on a line and for points with arbitrary ordinates, verified | `python line_drawings.py worst` | `Theorem A: 102 point sets, n = 1 to 25, half of them on a line; rejected 0`; `PASS` | 19 s |
| control: spoiled points | a point moved into the face of another one; a point off the line moved beyond its needle; also all 120 orders of the sizes of P5: the 104 that violate (L1) are found, the other 16 give drawings | `python line_drawings.py control` | `ok` for the two drawings, `rejected` for the two changed point sets, `(L1) fails: 104; all conditions hold, drawing ok: 16`; `FAIL` | 1 s |
| Section 1.3 and Corollary 4.3 | the links that Lemmas 6 and 7 of Damian et al. give for n = 9 to 12, and the numbers printed in their Theorem 9; the least link number for small n | `python numbers_in_text.py` | `the lemmas give [12, 14, 13, 15], the theorem states [11, 13, 12, 14]`; `n = 5: 6, n = 6: 5`; `PASS` | 1 s |

## Theorem B

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 6.4 (Theorem B, n = 13) | the polygon with 7 links, as printed in the paper, for rational points within 10^-13 of the vertices of the 13-gon; the least distance of a point from the polygon | `python regular_polygons.py thirteen` | `vertices as printed in the paper: True`; `ok, 12 crossings`; `more than 0.00516; larger than 0.005: True`; `PASS` | 1 s |
| Proposition 6.4, second program | the same with `second_verifier.py` | `python second_verifier.py thirteen` | `7 links, 13 points: ok; all distances larger than 0.005: True`; `PASS` | 1 s |
| Proposition 6.9 | for every even n from 16 to 60 the polygon with n/2+1 links is constructed from `chord_lists.txt`, compared with `polygons.txt` and verified; the distances; the number of chords that are not chords of the snake | `python regular_polygons.py even 16 60` | 23 lines, each with `ok`, `larger than 0.0001: True`, at most 5 chords between edges that are not three apart, `equal to polygons.txt: True`; `23 of 23 values of n`; `PASS` | 48 s |
| Proposition 6.9, second program | the polygons constructed again from `chord_lists.txt`, and the polygons of `polygons.txt`, checked by `second_verifier.py` | `python second_verifier.py even 16 60` | 23 lines, each with `own polygon ok; polygon of polygons.txt ok; all distances larger than 0.0001: True`; `23 of 23 values of n`; `PASS` | 67 s |
| Proposition 6.9 | `polygons.txt` is written again from `chord_lists.txt` | `python regular_polygons.py write` | `polygons.txt written: 24 polygons`; `PASS` | 40 s |
| control: spoiled polygons | a vertex of the 13-gon drawing moved; the last link for n = 28 too far away; the polygon for n = 30 used for n = 28 | `python regular_polygons.py control` | three times `rejected`; `FAIL` | 1 s |
| control: spoiled polygons, second program | the first two of these | `python second_verifier.py control` | `a face with 2 points`; `a face with 0 points`; `FAIL` | 1 s |
| Proposition 6.3 and the last sentence of Proposition 6.8 | the snake with plain joints for regular n-gons, built by the proof and verified: n = 15, 16, 17 (n = 16 is below the range n >= 20 of Proposition 6.8; n = 18 is not run: there only J4 gives one curve, and its plain joints do not exist, so `regular 18 18` ends with `FAIL`) | `python convex_position.py regular 15 17` | two lines `version J4: rejected (no plain joint ...)`, for versions that the proof does not use; `15:8 16:11 17:9`; `values of n without a drawing: 0`; `PASS` | 1 s |
| the same | n = 19 to 41, every version of the junction joints that gives one curve | `python convex_position.py regular 19 41` | `23 values of n, 31 drawings; values of n without a drawing: 0`; `PASS` | 7 s |
| Theorem B, general bound (Lemmas 6.2, 6.5 to 6.7, Proposition 6.8) | the snake with three tents for convex polygons with 25 to 40 vertices of five kinds, built by the proof and verified | `python convex_position.py general 1 150` | `150 convex polygons ...; without a verified drawing 0`; `PASS` | 32 s |
| the same | 150 more polygons | `python convex_position.py general 151 300` | `150 convex polygons ...; without a verified drawing 0`; `PASS` | 32 s |
| control: spoiled inputs, and turns that are too large | a vertex of the convex polygon and a vertex of the drawing moved; plain joints for n = 13 and 14, which do not exist | `python convex_position.py control` | twice `rejected (points ... in one face)`, twice `rejected (no plain joint ...)`, `values of n without a drawing: 2`; `FAIL` | 1 s |

`second_verifier.py` shares no code with the other programs: it imports none of them. `drawing.py` finds the face of a point from the first link that a ray from the point meets; `second_verifier.py` traces every bounded face as a closed walk and decides for every face and every point by a parity test whether the point is inside. The constructions differ too: `regular_polygons.py` writes down the chords for n at once, `second_verifier.py` inserts three chords at a time; the approximation of the regular polygon uses power series in the first and interval arithmetic in the second. Both read the same lists of chords.

## Theorem C

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Lemma 7.5 | satisfiability solver: is there a system of signs of the 56 triples, with the conditions for every four points, for which (a) and (b) both fail? | `python eight_points_sat.py` | `systems of signs for which (a) and (b) both fail: 0`; `PASS` | 2 s |
| control: (b) is needed | the same without the clauses for (b) | `python eight_points_sat.py control` | `systems of signs for which (a) fails: 1330`; `FAIL` | 1 s |
| Lemma 7.5 | all systems of signs listed one by one; where (a) fails, the path of the proof is tested; ten parts, each with its line | `python eight_points_enum.py all` | `total: 1232944 systems on 8 points; (a) fails for 1330; (a) and (b) both fail for 0`; `PASS` | 11 min |
| the same, one part of ten | part K alone, K = 1, ..., 10 | `python eight_points_enum.py part 1` | `part 1 of 10: 123511 systems on 8 points; (a) fails for 139; (a) and (b) both fail for 0`, a line of the command above; `PASS` | 64 s |
| control: i = 2 left out in (a) | 1/200 of the systems with only i = 1 and i = 3 in (a) | `python eight_points_enum.py control` | `(a) and (b) both fail for 573`; `FAIL` | 10 s |
| Lemma 7.5 on points | random sets of eight points: the lines of (a) or the path of (b) constructed and tested | `python general_position.py eight` | `3963 random sets of eight points, (a) in 2867, only (b) in 1096, failures 0`; `PASS` | 10 s |
| Theorem C (Lemmas 7.3 to 7.5) | the diagrams of the proof for sets of 17 to 60 points, closed to unions of at most three polygons with the number of links of equation (2), verified; both statements of the theorem | `python general_position.py sets 1 120` | `90 point sets for the first statement, 30 for the second; rejected 0`; `PASS` | 45 s |
| the same | 120 more sets | `python general_position.py sets 121 240` | `90 point sets for the first statement, 30 for the second; rejected 0`; `PASS` | 37 s |
| Theorem C (Lemmas 7.1 and 7.2) | the first 20 of these sets carried to one polygon, verified; its links against the bound of the theorem | `python general_position.py one 1 20` | `rejected 0`; `links minus the bound of the theorem: at most -36/5`; `PASS` | 3 min |
| control: spoiled inputs | two points moved, one vertex moved | `python general_position.py control` | three times `rejected`; `FAIL` | 2 s |

The two programs for Lemma 7.5 share no code and differ in method: the first hands the conditions and all ways to separate the pairs to a solver, the second lists the systems and tests lines through two of the points and the path of the proof.

## Theorem D

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem D(i) = Theorem 5.2, upper bound (Lemma 5.1) | chains with needles, built by the proof for d = 0 to 4 points off the line and verified | `python line_drawings.py near` | `Theorem D(i): 98 point sets, ...; rejected 0`; `PASS` (control: `python line_drawings.py control`, see Theorem A) | 10 s |
| Proposition 8.2 | strands and verticals for sets with r = 2 to 5 windows, with and without P2, built by the proof and verified | `python stability.py windows 1 120` | `120 point sets ...; rejected 0`; `PASS` | 27 s |
| the same | 120 more sets | `python stability.py windows 121 240` | `120 point sets ...; rejected 0`; `PASS` | 30 s |
| Lemma 8.1; Case 1 of the proof of Theorem D(ii) | chains of three drawings joined; a block joined to the points before and behind it, for one set of 23 points | `python stability.py joins` | `12 chains of three drawings, ...; rejected 0`; `n = 23, 34 links, bound (c+2)+(d-d'+6)+8 = 38: ok`; `PASS` | 4 s |
| control: spoiled inputs | a point moved, a vertex reflected | `python stability.py control` | `ok`, then twice `rejected`; `FAIL` | 2 s |
| the estimates in the proofs of Theorems C and D(ii) | the inequalities for finite ranges of n, c and d, and that T = 107 is the least T | `python numbers_in_text.py` (as for Theorem A) | `T = 107: smallest block 124 points, estimate for a group and a block holds: True; smaller T from 20 on for which it holds: []`; `block estimate True, estimate (3) for loose groups True, Case 1 True`; `PASS` | 1 s |
| control: T = 106 | the estimate for a loose group and a block | `python numbers_in_text.py control` | `T = 106: smallest block 122 points, ... holds: False`; `FAIL` | 1 s |

Case 2 of the proof of Theorem D(ii) as a whole is not run by the programs above: only its parts, Theorem 5.2, Proposition 8.2 and Lemma 8.1.

## Figures

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Figures 1 to 4 and 6 | the polygons of Figures 1, 2, 3 (right) and 4, with the coordinates in `gj61-links.tex`, verified; for the points of Figure 6 no line as in (a) exists, and the path separates four pairs | `python figures.py` | six lines with `ok`; `a line as in (a) for i = 1, 2, 3: [False, False, False]; the path separates the four pairs: True`; `PASS` | 1 s |
| control: one vertex of every polygon moved | the same polygons | `python figures.py control` | six lines with `rejected`; `FAIL` | 1 s |

## Folders and files

`gj61-links.tex`, `gj61-links.pdf`: the paper. `drawing.py`: module with the verifier and the approximation of regular polygons. `surgery.py`: module with the changes of drawings in Lemmas 7.1, 7.2 and 8.1, used by `general_position.py` and `stability.py`. `layouts.py` and `line_drawings.py` are programs and are also used as modules. `convex_position.py`, `regular_polygons.py`, `second_verifier.py`, `general_position.py`, `eight_points_sat.py`, `eight_points_enum.py`, `stability.py`, `figures.py`, `numbers_in_text.py`: the other programs above. `chord_lists.txt`: the chords for Proposition 6.9. `polygons.txt`: the polygons of Propositions 6.4 and 6.9. `lean/`: the Lean files.

## Lean formalization

`lean/EightPoints.lean` contains a Lean 4 proof, with Mathlib, of Lemma 7.5 (`eight_points`; `eight_points_path` with the path of (b) as a function) and of the statement that the points of Figure 6 satisfy its hypotheses and not (a) (`example8_spec`, and `example8_no_line` for lines of any direction). It also contains the statement of Section 10 that a line separates at most two disjoint consecutive pairs of points on the graph of a convex function (`convex_two_pairs`). `lean/LowerCount.lean` contains the count in the proof of Lemma 2.2 (`crossing_count`, `parity_lower`, `links_ge_ev`), where the fact that the polygon meets each interval is a hypothesis, and the statement that the polygon of Figure 1 satisfies this hypothesis (`fig1_spec`). `lean/Counts.lean` contains the arithmetic in the proofs of Theorems A, C and D, of Theorem 5.2 and of Corollary 4.3, as statements on numbers; the facts on drawings from which the paper takes these numbers are hypotheses there. No theorem of the paper is formalized as a whole. `lean/README.md` explains the definitions, lists the theorems, says what is not formalized and how to check the files, and describes the mutation tests in `lean/gen/`.

## Exact arithmetic

All polygons, points and signs are computed and checked with integers and fractions. Floating point is used in the following places, and it decides no result: `convex_position.py` orders the edge vectors of its random polygons by floating-point angles, and the exact hull decides whether the polygon is kept; it chooses the vertex v and the direction of the line l of Lemmas 6.5 and 6.6 by floating-point angles, takes a rational direction close to it, and the verifier decides; the two programs for Proposition 6.9 compute the ends of the last link from floating-point lengths and round them to fractions, and the verifiers decide; printed distances and quotients are rounded, while the comparisons with 0.005 and 0.0001 are exact; `regular_polygons.py write` prints the coordinates, which are fractions with denominator 10^9, with nine decimals through floating point, reads the line back and stops if the fractions differ; `second_verifier.py` takes each coordinate of the approximate regular polygon from a rounded value, and interval arithmetic proves the bound 10^-14 for it; `line_drawings.py near` chooses between P5 and its mirror image by a pseudorandom floating-point number.
