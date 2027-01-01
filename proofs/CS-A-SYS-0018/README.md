# Fixed-size distributed storage recovery through nine nodes

Bin Huang (ORCID 0009-0003-6759-8393), assisted by OpenAI Codex.

For [CS-A-SYS-0018](https://boundlessresearch.github.io/OpenProblems/data/p/CS-A-SYS-0018.json),
the fixed-size sampling conjecture of [Leong, Dimakis and Ho, Section I.B](https://arxiv.org/abs/1011.5287),
we obtain a computer-assisted result for every real budget and every
1 ≤ r ≤ n ≤ 9. The unrestricted conjecture remains open here.
Lean covers the minimum-coordinate reduction and the complement determinant argument.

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
For n ≤ 8, with 2 ≤ s ≤ 8, this is at most 19683/256 < 77. Thus b ≤ 76.

## Exact construction and checks

Sort the integer weights and append zeros. For each candidate support
size j from 1 to n, store b/(dj) on j nodes. Its success count is the
sum of choose(j,l) choose(n-j,r-l) over feasible l satisfying bl ≥ dj.
Pick a maximizing j. Both checks below found that this count always
dominates the integer allocation. Its cost b/d is at most T and the
vertex covered every original success. In practice one can simply
maximize the symmetric count at the original budget T instead.

Run both C++17 programs from the [reference code directory](https://github.com/benny108/OpenProblems/tree/9ed4e54d2be6ed808615e8fda982ca1aada6fa34/research/CS-A-SYS-0018).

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

## Extension to nine nodes

If k ≤ 7, the same bordered argument applies. Run the support-limited
version for exactly nine nodes with all nine symmetric competitors.

```sh
./search 9 76 7
c++ -std=c++17 -O3 nine.cpp -o nine
./nine
```

For k = 8, apply the binary determinant bound of order eight separately
to A and its entrywise complement. With J the all-ones matrix,
A-J = A(I-x 1ᵀ), since Ax = 1. Thus |det(A-J)| = |d-b|.
Each absolute determinant is at most 76, giving b ≤ 152. Storage.complement
and Storage.massBound verify the identity and the factor-two deduction
given the determinant bounds. The Hadamard estimate, vertex argument and
enumeration are outside the Lean proof.

In nine.cpp the first seven entries are positive and sorted. Write s
for their sum and z for the largest eighth entry. Node nine is empty.
The last column of A must contain both bits. An all-zero column makes A
singular, and an all-one column would make the last unit vector the
unique solution, contradicting positivity of all eight entries.
Consequently the first seven entries have subset sums d and d-z.
At least eight distinct masks across these two groups are necessary,
one for each independent tight constraint. Also z ≤ d and s+z-d ≤ 76.
These are necessary filters, without any assumption of sufficiency.
Finally there must be at least eight tight r-subsets of the nine nodes.
All scores and symmetric benchmarks here use direct enumeration of
the 512 masks, with exact integer comparisons.

The support-limited run checked 1,898,695 nonsymmetric profiles. The
eight-positive run covered 14,214,458 prefixes representing 293,689,831
profiles before filtering. It retained 118,101,101 profile-threshold
pairs and compared 44,196,920 surviving triples. No counterexample
occurred. The unfiltered profile count independently equals the sum
of coefficients through degree 144 of the product of (1-x^i)^(-1)
for i from 1 to 8, by removing one unit from each positive entry.
