# Fixed-size distributed storage recovery through eight nodes

Bin Huang (ORCID 0009-0003-6759-8393), assisted by OpenAI Codex.

For [CS-A-SYS-0018](https://boundlessresearch.github.io/OpenProblems/data/p/CS-A-SYS-0018.json),
the fixed-size sampling conjecture of [Leong, Dimakis and Ho, Section I.B](https://arxiv.org/abs/1011.5287),
we obtain a computer-assisted result for every real budget and every
1 ≤ r ≤ n ≤ 8. The unrestricted conjecture remains open here.
Only the minimum-coordinate reduction is verified in Lean.

## From arbitrary real weights to bounded integers

If rT ≥ n, store 1/r everywhere. Otherwise let F be the family of
successful r-subsets of the input allocation. If F is empty use zero.
Minimize total storage subject to nonnegativity and the covering
inequality for each set in F. An optimum exists by compactness below
the input cost. The optimal face is compact, so choose a vertex of it,
which is also a vertex of the covering polyhedron.

At least one coordinate is zero. Indeed if the smallest coordinate is a,
then ra < 1 since na ≤ total ≤ T. Subtract a everywhere and divide
by 1-ra. Every r-subset retains its success status and if a > 0 the
cost strictly decreases because r times the old cost is below n.
Storage.reduce proves this transformation for the official definitions.

On the k positive coordinates, tight covering rows have rank k.
Otherwise perturb in both directions in their nullspace, preserving
positive coordinates and the finitely many slack inequalities for
small enough steps, contradicting extremality. Select a nonsingular
binary k by k matrix A of tight rows. The positive vector is A inverse
times the all-ones vector. With d = |det A|, multiplying by d yields
positive integer weights. Each is at most d since its column appears
in a tight row. Their sum b is at least d since F is nonempty.

By the Schur complement b is the absolute determinant of the binary
matrix obtained by bordering A with ones and a zero corner. Its order
s = k+1 is at most n. To bound it, border once more by an all-ones
row and column, replacing the inner block B by 1-2B entrywise.
Subtract the new first row from all others. The new absolute determinant
is 2^s b. Hadamard's inequality gives b ≤ (s+1)^((s+1)/2)/2^s.
For 2 ≤ s ≤ 8 this is at most 19683/256 < 77. Thus b ≤ 76.

## Exact construction and checks

Sort the integer weights and append zeros. For each candidate support
size j from 1 to n, store b/(dj) on j nodes. Its success count is the
sum of choose(j,l) choose(n-j,r-l) over feasible l satisfying bl ≥ dj.
Pick a maximizing j. Both checks below found that this count always
dominates the integer allocation. Its cost b/d is at most T and the
vertex covered every original success. In practice one can simply
maximize the symmetric count at the original budget T instead.

Run both C++17 programs from the [reference code directory](https://github.com/benny108/OpenProblems/tree/3ce3be58e2f9e94e57b4f206610b2d81f2b3c070/research/CS-A-SYS-0018).

```sh
c++ -std=c++17 -O3 search.cpp -o search
./search 8 76
c++ -std=c++17 -O3 independent.cpp -o independent
./independent
```

The first program enumerates descending partitions, maintaining subset
counts by size and sum. It checks 6,807,760 nonsymmetric profiles including
full supports. Thresholds with nd ≤ rb can be skipped by the uniform
construction. The second enumerates ascending padded weights with an
empty node and directly counts all subset masks for both the candidate
and each symmetric competitor, covering 3,102,971 profiles beyond the
trivially symmetric cases. Both include every d from the largest weight
to b in the relevant regime. Counts are bounded by 2^8 at these settings.
In search.cpp a printed counterexample ends the run early. Successful
completion prints total=76 cumulative=6807760.
