# Two papers on the links of straight-line sona drawings

A straight-line sona drawing of a finite set S of points in the plane is a closed polygon that crosses itself only properly, avoids S, and has exactly one point of S in every bounded face and none in the unbounded face. Its edges are called links, and L(S) is the least number of links of such a drawing.

| Folder | Paper | Content |
|---|---|---|
| `links` | `gj61-links.pdf`: "Links of straight-line sona drawings: the worst case, convex position, and stability" | The largest value of L(S) over all sets of n points, for every n, which answers a question of Damian et al. (CCCG 2006); bounds for points in convex position and for sets without three points on a line; sets that need almost n links have most of their points on one line. |
| `hardness` | `gj61-hardness.pdf`: "Finding the fewest links of a sona drawing is NP-hard" | It is NP-hard to decide whether L(S) <= K, also without three points on a line, and even to know L(S) up to an additive error of a small power of the number of points. |

Each folder holds the source and the PDF of its paper, the programs and data, the Lean files, and its own `README.md`, which lists for every computed statement the command that checks it. The two folders do not depend on each other; run the commands of a folder from inside it.

## License

The programs and the Lean files are under the MIT license (`LICENSE`). The papers are not covered by it.
