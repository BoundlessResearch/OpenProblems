# Does Euclidean Cable Steiner Tree in the plane admit a PTAS, or is it APX-hard?

## Question

An instance of Euclidean Cable Steiner Tree in $\mathbb R^2$ is a finite collection of at least two pairwise disjoint cables, each a connected union of finitely many line segments (with integer endpoints). A feasible solution is a finite set of added line segments, possibly meeting at Steiner points, that together with the cables forms a connected network; the cost is the total Euclidean length of the added segments. Does the problem admit a polynomial-time approximation scheme, i.e. for every $\varepsilon>0$ a polynomial-time algorithm returning a feasible solution of cost at most $(1+\varepsilon)\mathrm{OPT}$? (The alternative is APX-hardness.)

## Known

Bartlmae (Inapproximability of Euclidean Steiner Tree, arXiv:2611.24611v1, Definition 5 and Sec. 6.1) proves that Euclidean Cable Steiner Tree is APX-hard in $\mathbb R^d$ for every fixed $d\ge3$ (Corollary 20), answering negatively for $d\ge3$ a question of Bartlmae, Jünger and Langetepe, who gave a planar PTAS when the terminals are one line and points and asked whether it extends to segment terminals. He writes: "It remains open whether Euclidean Cable Steiner Tree is APX-hard in the plane or admits a PTAS." For point terminals, Euclidean Steiner tree has a PTAS in every fixed dimension (Arora). This record and its Lean statement take the PTAS side of the dichotomy; APX-hardness in the plane would refute it. Alternative field: algorithms. Related entries (different problems): uniqueness of Euclidean Steiner trees (CS-B-ROUT-0023), metric Steiner tree below $\ln 4$ (CS-F-ALG-0058).

## Sources

- [Inapproximability of Euclidean Steiner Tree](https://arxiv.org/abs/2611.24611)
