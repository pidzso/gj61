# Supplementary programs for "Finding the fewest links of a sona drawing is NP-hard"

This folder belongs to the paper `gj61-hardness.tex`, `gj61-hardness.pdf`; the companion paper is in the folder `links` of the same repository. A straight-line sona drawing of a finite point set S is a closed polygon that crosses itself only properly, avoids S, and has exactly one point of S in every bounded face and none in the unbounded face; L(S) is the smallest number of its edges, called links. The paper proves that it is NP-hard to decide whether L(S) <= K, also for sets without three points on a line and for inputs with L(S) >= K (Theorem A); that for every constant c with 0 < c < 1/74 it is NP-hard to distinguish sets with L(S) = K from sets with L(S) >= K + |S|^c (Theorem B, from the gap in Proposition 9.1); that the problem lies in the existential theory of the reals (Proposition 10.1); and that an explicit set of 10708 points has L(S) = 160 (Example 8.1). Theorems A and B use one computation, Lemma 5.1: exactly two of the 10395 pairings of the twelve rays of the switch are valid. The programs here do this computation, confirm the formula of Lemma 6.1 on small instances, and construct and check the set of Example 8.1. All other statements are proved by hand in the paper or cited there, and there is no program for them.

Requirements: Python 3 (the runs below used 3.14.11); `build_points.py` and `verify_drawing.py` need numpy and scipy, `spots_modular.py` and `spots_width.py` need numpy (the runs used numpy 2.5.5 and scipy 1.18.1), the other programs only the standard library. Run every command from this folder, without the option `-O` of Python. Every program computes in one thread and needs less than 200 MB of memory. The last line of the output is `PASS` (exit status 0) or `FAIL` (exit status 1). A command passes if its output has the expected text. The commands marked "control" must end with `FAIL`.

## Lemma 5.1, the switch (used in Theorems A and B)

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Lemma 5.1 and its proof; Section 11, The switch | all pairings of the twelve rays: the cells of the arrangement are united along the removed parts of the lines, faces and far sectors are counted; for each pairing it is also tested whether the crossing graph is a tree | `python switch_cells.py` | `pairings 10395 valid 2`, the two pairings with their five crossings each, `the crossing graph is a tree for exactly the valid pairings: True`, `the valid pairings are OFF and ON: True`, `PASS` | 5 s |
| control: another switch | the same with the base point b_10 changed to (-3,2) | `python switch_cells.py moved` | `pairings 10395 valid 4`, `the valid pairings are OFF and ON: False`, `FAIL` | 5 s |
| Lemma 5.1; Section 11, The switch | all pairings: the faces of the union of the six wedges, closed off by a large circle, are traced along their borders | `python switch_faces.py` | `pairings 10395 valid 2`, the two pairings, `the valid pairings are OFF and ON: True`, `PASS` | 15 s |
| control: another switch | the same with b_10 changed to (-3,2) | `python switch_faces.py moved` | `pairings 10395 valid 4`, `the valid pairings are OFF and ON: False`, `FAIL` | 15 s |

`switch_cells.py` and `switch_faces.py` share no code. The first one works with the cells of the arrangement of the twelve lines and unites cells; the second one builds the graph drawn by the six wedges and the circle and follows the borders of its faces.

## Lemma 6.1, the wiring (used in Theorems A and B)

Lemma 6.1 is proved by hand; the programs confirm it on small instances. An instance is a set of different triples that cover the elements.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Lemma 6.1; Section 11, The wiring | the number of closed curves is 1 + sum over x of abs(j_x - 1), and it is 1 if and only if every element is in exactly one ON triple: all states of all instances with at most 6 elements and at most 5 triples, and of 400 random larger ones | `python wiring_trace.py` | `together: instances 18666, states 521502, failures 0`, `random: 400 instances ... failures 0`, `one triple: closed curves OFF 4, ON 1`, `PASS` | 45 s |
| control: two connections exchanged | the same after two connections are exchanged in every instance | `python wiring_trace.py exchanged` | `together: instances 18666, states 521502, failures 521502`, `FAIL` | 45 s |
| Lemma 6.1 | the formula for all states of all instances with at most 6 elements and at most 4 triples, and for random states of 217 random instances, some with two or three disjoint copies | `python wiring_union.py` | `instances 4422 states 65694 instances with a failure 0`, `random instances (with 1 to 3 copies) 217 instances with a failure 0`, `PASS` | 16 s |
| control: two connections exchanged | the same after two connections are exchanged in every instance | `python wiring_union.py exchanged` | `instances 4422 states 65694 instances with a failure 4422`, `FAIL` | 2 s |

`wiring_trace.py` and `wiring_union.py` share no code, only the table of the strands. The first one follows every curve from end to end; the second one unites the ends that are joined and counts the classes.

## Example 8.1, the explicit set (Proposition 4.1, Lemma 2.1)

`lines_and_points.json` holds the 160 lines in the cyclic order of the links and the 10708 points. By Proposition 4.1 the conditions (H1) to (H5) and the drawing give L(S) = 160.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Example 8.1; Section 11, The explicit set | constructs the lines and points; general position, the type of the twelve gadget lines, (H1) to (H4), the number of closed curves in both states | `python build_points.py` | `frame lines 141 gadget lines 12 connectors 7 lines K 160`, the lines on H1 to H4 with `ok`, `points 10708 of them at spots 960 in zones 40`, `state OFF : closed curves 4 bounded faces 10708`, `state ON : closed curves 1 bounded faces 10708`, `the same lines and points as in lines_and_points.json: True`, `PASS` | 20 s |
| control: too few frame lines | the same with 131 frame lines | `python build_points.py 131` | `condition not satisfied: ('zone met by others', 'A')`, `FAIL` | 5 s |
| Example 8.1, the drawing with 160 links | the polygon is a straight-line sona drawing of the points | `python verify_drawing.py` | `closed curves 1 links 160 proper crossings 10707 faces 10709 points 10708`, `one point in every bounded face and none in the unbounded face: True`, `straight-line sona drawing of the points: True`, `PASS` | 10 s |
| Example 8.1, the state OFF | the template of the state OFF on the same lines: one point in every bounded face, but four closed curves | `python verify_drawing.py off` | `closed curves 4 links 160 ...`, `one point in every bounded face and none in the unbounded face: True`, `one closed polygon: False`, `PASS` | 10 s |
| control: a point moved into another face | the drawing with one point moved | `python verify_drawing.py moved` | `bounded faces with 0,1,2,.. points [1, 10706, 1]`, `straight-line sona drawing of the points: False`, `FAIL` | 10 s |
| Example 8.1; Section 11, The explicit set | the drawing; (H1) to (H4); the number of points in every mesh face; lower bounds for the determinants of the lines and for the distances of the points from the lines, as needed in Lemma 2.1 with r = 0; the valid pairings of the actual twelve gadget lines | `python verify_conditions.py` | `drawing: links 160 proper crossings 10707 faces 10709`, `DRAWING one point per bounded face, none outside: True`, the lines on H1 to H4 with `ok`, `smallest normalised 2x2 det 1.30e-05, 3x3 det 2.91e-07, distance point-foreign line 2.86e-07`, `valid pairings of the instance's zone: 2`, `PASS` | 30 s |
| control: a point moved into another face | the same with one point moved | `python verify_conditions.py moved` | `DRAWING one point per bounded face, none outside: False`, `condition not satisfied: ('points in mesh face', 3002, 2, 1)`, `FAIL` | 10 s |
| control: a line shifted | the same with one line shifted by 1/50 | `python verify_conditions.py shifted` | `DRAWING one point per bounded face, none outside: False`, `condition not satisfied: ('spot pair', 60, [])`, `FAIL` | 10 s |
| Example 8.1, (H5) | the determinants of all triples of spots modulo two primes | `python spots_modular.py` | `spots 480 triples 18316960 with determinant 0 modulo both primes 160 of them on a common line 160`, `(H5): True`, `PASS` | 30 to 75 s |
| control: a planted collinear triple | the same after one spot is replaced by the midpoint of two others | `python spots_modular.py planted` | `triples not on a common line that remain [(0, 200, 300)]`, `(H5): False`, `FAIL` | 30 to 75 s |
| Example 8.1, position of the spots; Lemma 2.1 | the triangle of any three spots not on a common line has width more than 10^-7, two spots on the same line have distance more than 1/25, the points of a pair have distance about 10^-40 from their spot | `python spots_width.py` | `every triangle of three spots not on a common line has width > 1e-7: True`, `two spots on the same line have distance > 1/25: True`, `the two points of a pair have distance between 0.99e-40 and 1.01e-40 from their spot: True`, `PASS` | 3 s |
| control: a planted collinear triple | the same after one spot is replaced by the midpoint of two others | `python spots_width.py planted` | `every triangle of three spots not on a common line has width > 1e-7: False`, `FAIL` | 3 s |

`verify_drawing.py` and `verify_conditions.py` share no code with each other or with `build_points.py`, and they read only `lines_and_points.json`. `verify_drawing.py` labels the faces by uniting the sides of the edges; `verify_conditions.py` traces the borders of the faces and walks every inner line through the mesh. `build_points.py` takes the switch from `switch_cells.py`, and `verify_conditions.py` finds the valid pairings with `switch_faces.py`. The two programs on the spots find the spots in the same way; the first one then computes with residues, the second one with rounded integers and an error bound, and with fractions for the triples that this does not settle.

`build_points.py` chooses the starting positions with floating-point numbers and random numbers with a fixed seed. With other versions of Python or numpy it may choose other points; then its last comparison is `False`, while the lines on H1 to H4 still hold for the points that it chose. If `lines_and_points.json` is missing, the program writes it.

## Folders and files

`gj61-hardness.tex` and `gj61-hardness.pdf`: the paper. The programs: `switch_cells.py`, `switch_faces.py`, `wiring_trace.py`, `wiring_union.py`, `build_points.py`, `verify_drawing.py`, `verify_conditions.py`, `spots_modular.py`, `spots_width.py`. `lines_and_points.json`: the explicit set; a line (a,b,c) is a X + b Y = c, a point is (X,Y), all numbers are integers, X and Y are in units of 1/`unit`; `lines` is the cyclic list for the state ON, `off` the four cyclic lists for the state OFF, and the first 960 entries of `points` are the pairs at the 480 spots. `layout.json`: approximate positions of the switch and of the 14 turn points from which `build_points.py` starts; no statement rests on them. `lean/`: the Lean files.

## Lean formalization

`lean/Wiring.lean` contains Lean 4 proofs, with Mathlib, of the count in Lemma 6.1 (`wiring_count`, `wiring_single_iff`). `lean/Switch.lean` contains a proof that there are 10395 pairings (`card_pairings`) and that the graph formed by the rays, their pairs and their crossings is a tree if and only if the pairing is OFF or ON (`switch_table`). `lean/README.md` explains the definitions, lists every theorem with its statement in the paper, says what is not formalized and how to check the files, and describes the two scripts in `lean/gen/`.

## Exact arithmetic

Every condition is decided with integers, fractions or residues. Floating-point numbers occur in the following places, and none of them decides a result. `build_points.py` uses them to choose candidates, to sort the crossings on a line before the order is confirmed exactly, and to choose the position of a point inside its face; everything it reports is tested exactly on the integers it chose. `verify_drawing.py` uses them to find the first link that a ray from a point meets: all signs come from integers, and if the two nearest candidates differ by less than one part in 10^9, which is far above the rounding error, they are compared as fractions. `switch_cells.py` uses them for the printed cyclic order of the rays, which enters no check. All programs use them to print rounded values.
