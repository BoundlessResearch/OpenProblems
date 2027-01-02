# Fixed-size distributed storage recovery for arbitrary n in selected regimes and through fourteen nodes in general

Bin Huang (ORCID 0009-0003-6759-8393), assisted by OpenAI Codex.

For [CS-A-SYS-0018](https://boundlessresearch.github.io/OpenProblems/data/p/CS-A-SYS-0018.json),
the fixed-size sampling conjecture of [Leong, Dimakis and Ho, Section I.B](https://arxiv.org/abs/1011.5287),
we obtain a computer-assisted result for every real budget and every
1 ≤ r ≤ n ≤ 14. The unrestricted conjecture remains open here.
The Lean lemmas and the standalone certificate checker have distinct roles below.

## Whole copies for sparse reads

`Storage.sparseCopies` gives a sufficient test for the following rule.
For r ≥ 2, let k = floor(T) ≥ 1 and L = (k+1)r. If L ≤ n and

    C(L−k, 2) C(n−2, r−2) ≤ C(n−L, r−1),

store a whole copy on each of any k nodes and leave the others empty.
The optimal successful-read count is C(n,r) − C(n−k,r). Here C denotes
the binomial coefficient. For fixed k and r the right side of the test
has degree r−1 in n, versus r−2 on the left. For n = 64, r = 3 and
2 ≤ T < 3, the test is 21 × 62 = 1302 ≤ 1485. Two copies recover
C(64,3) − C(62,3) = 3844 triples. Failure of the test is inconclusive.

**Comparison proof.** In a competitor, take the k largest entries H,
extend to the L largest entries A, and choose a lightest node a in H.
Copying onto H already wins if every success meets H. Otherwise fix
a successful read S disjoint from H. For each j outside A, at least
k(r−1) entries in A outside H and S weigh at least x[j]. Hence

    1 + k x[a] + k(r−1) x[j] ≤ T < k+1.

A successful read missing H therefore contains at least two nodes
from A minus H. Counting pairs and their possible completions gives
the left side of the test as an upper bound on losses. Every read
containing a and r−1 nodes outside A fails under the competitor and
succeeds with the copies. These gains give the right side. The Lean
construction uses H for comparison. Relabeling does not affect the
uniform success count.

This gives a direct formal proof in a restricted range. For context,
successful reads cannot contain k+1 disjoint members. Stronger bounds
in the matching literature apply in many regimes, see [Frankl and
Kupavskii](https://arxiv.org/abs/1806.08855). The Lean proof does not
assume a matching conjecture or claim a new extremal threshold.

## Direct Lean proofs for arbitrary n

For 1 ≤ r ≤ n, `Storage.regimes` constructs a symmetric allocation at
least as good as any given feasible allocation in each case below.
These arguments use no external certificates.

* T < 1. No read succeeds. Store zero everywhere.
* rT ≥ n. Store 1/r everywhere, so every read succeeds, including at equality.
* 1 ≤ T < 2 and 2r ≤ n. Two disjoint successful reads would cost at least
  two units. Mathlib's `Finset.erdos_ko_rado` bounds the intersecting
  family by the number of reads containing one fixed node. Placing one
  unit there attains this bound.
* T ≥ 1 and r(T−1) < 1. A successful read missing a maximum-weight node
  would leave at most T−1 there, so its own r entries would sum to less
  than one. A single unit on that node preserves every success.

Thus `Storage.boundaryReads` covers every feasible budget for r = 1,
2r = n, r = n−1 or r = n. For singleton reads, round each entry to the
indicator that it reaches one. For half reads the transition occurs at
T = 2. For n ≤ r+1, rT < n implies r(T−1) < 1.
These are formalized special cases of the cited problem, with no
priority claim for the mathematical arguments.

## Two reads for arbitrary n and budget

`Storage.pairReads` proves the original comparison with r = 2 in Lean.
At 2T ≥ n use halves everywhere. Otherwise set k = floor(2T) and
m = floor(k/2). Compare the following counts and use the larger.

| Allocation | Successful unordered pairs |
|---|---|
| Half a unit on k nodes | C(k,2) |
| One unit on m nodes | C(n,2) − C(n−m,2) |

Here C denotes the binomial coefficient. Node identities are arbitrary.
For example, at n = 9 and T = 3.5 both schemes recover 21 pairs.
At n = 10 with the same budget the whole units win 24 to 21.

**Why this works.** Sort any competitor in descending order, indexed
from zero. Among indices 0 through k, some mirrored entries at a and
k−a with a ≤ k−a sum to less than one. Otherwise summing all k+1
mirrored inequalities would give 2T ≥ k+1. The middle entry may be
paired with itself for this averaging step only. Every successful pair
must touch the first a nodes or lie entirely in the next k−2a nodes
(`pairCut`). The count is bounded by

    F(a) = C(n,2) − C(n−a,2) + C(k−2a,2).

The quadratic coefficient is 3/2, so on [0,m] the maximum occurs at
an endpoint. Lean proves this discrete comparison in `endpoints`.
The endpoints are exactly the two counts above, including odd k.
This is a direct formal argument for the pair case. It does not rely
on the finite search or claim priority for the underlying graph bound.

## Omitting two nodes for arbitrary n and budget

`Storage.omitTwo` proves the original comparison whenever n = r+2.
The proof uses the **actual** mass S of the input. If S ≤ 1 or rS ≥ n,
apply the preceding regimes. Otherwise write D = S−1. If any node holds
more than D, every successful read includes it, so one full copy there
suffices. In the remaining case define

    z_i = 1 − x_i/D,     B = n − S/D.

These entries are nonnegative, sum to B and satisfy 2B < n by rS < n.
A read succeeds precisely when the omitted pair has total z at least
one. The complement map is injective, so the two alternatives from
`pairBound` give explicit constructions in the original coordinates.

* At most C(k,2) successes for k < n. One full copy achieves C(n−1,2).
* At most C(n,2) − C(n−m,2) successes for an integer m ≤ B. Leave m
  nodes empty and store S/(n−m) on each remaining node. Each share
  is at most D. Omitting any pair touching an empty node thus leaves
  at least one unit available, attaining the required count or better.

For a budget-only rule when 1 < T < n/r, compare one full copy with
equal shares on ceil(T/(T−1)) nodes if this number is at most n.
Indeed S ≤ T implies n−m ≥ S/(S−1) ≥ T/(T−1) in the second case.
Reducing the support to the indicated ceiling and using the full
budget therefore preserves the counting guarantee. The Lean theorem
uses the input-dependent construction above.

## Equal omission blocks with a remainder

Write q = n−r > 0 and n = kq + l, with k ≥ 1 and l ≥ 0.
`Storage.blockRemainder` proves that for T ≥ 1 one whole copy on a
single node is optimal whenever

    (k + l − 1)(T − 1) < 1.

If some node stores more than T−1, every successful read contains it.
Otherwise partition the nodes into k disjoint blocks of size q and
l leftover nodes. For each block read its complement. If all k reads
succeed, their combined mass is at least k. But it is exactly k−1
times the total stored mass plus the mass of the leftovers, hence at
most (k−1)T + l(T−1) < k. Thus at least one read fails. A whole copy
succeeds on at least k−1 of these reads. The comparison holds for every
permutation. In `orbitCompare`, every r-set occurs equally often with
positive multiplicity, by composing permutations carrying one set to
another. Cancelling this multiplicity gives the claim for uniform reads.

For l = 0 the inequality holds exactly below the full-recovery threshold
n/r. Together with the trivial low and high regimes, `equalBlocks`
formalizes the all-budget case of [Leong, Dimakis and Ho, Corollary 3
and the following paragraph](https://arxiv.org/pdf/1011.5287#page=8).
The leftover-mass argument also applies when q does not divide n.
For example at n = 17 and r = 13, take k = 4 and l = 1. This proves
optimality of one copy on [1, 5/4). The block argument alone does
not decide [5/4, 17/13). No novelty claim is made for the bound.

## Exact prefix certificates for n through 14

In the [certificate directory](https://github.com/benny108/OpenProblems/tree/2d888a2af8f6734762861e04c0c5b0cd37c9d1b1/research/CS-A-SYS-0018), run `python3 verify.py` alongside `cuts.json.gz` with no third-party
packages. The last line should be `14 273 65959 12516` (maximum n,
threshold cases, search nodes and integer certificates). All r and
all nonnegative real budgets are covered. This check is independent
of the vertex argument and the C++ programs below.

**Breakpoints.** Zero total storage is trivial. Otherwise normalize by
the actual total B, and order the weights decreasingly. For each j from
1 through choose(n,r), let q(j) be the largest j-th highest subset sum
among all unit-total symmetric profiles, one for each possible support
size. These fractions are computed by sorting exact intersection counts.
If a normalized allocation has j-th highest sum at most q(j) and the
original allocation has j successes, then the maximizing symmetric
profile scaled by B has at least j successes. It suffices to rule out
j strictly larger sums than q(j), checking only the first j of each
plateau. The value 1 cannot be exceeded. When n=2r, singleton storage
attains half the subsets at 1, and uniform storage attains all at 1/2.
Complementary subsets cannot both exceed 1/2.

**Search.** Let q=a/b and let g_i denote the nonnegative difference
between sorted weight i and the next weight, with a final zero appended.
For S the strict test is positivity of the dot product of g with
the integer row whose i-th entry is b times the number of S elements
in the first i positions minus ai. This follows by interchanging the
finite sums. Storage.expansion checks the real-valued identity in Lean.
A row without positive entries can be dropped.

At each node the checker maintains forced winners and undecided rows.
A winning pivot forces every coordinatewise larger row to win. Every
row whose sum with the pivot is coordinatewise nonpositive must then
lose. A losing pivot forces every smaller row to lose. Exploring both
branches covers all nonnegative gap vectors. A node closes if too few
possible winners remain, or if a positive integer combination of forced
winners is coordinatewise nonpositive. The latter contradicts strict
positivity by Storage.prefixCut. verify.py checks every coefficient,
membership, coordinate and branch using exact arithmetic. It rejects
an uncovered leaf. The search traversal and finite certificate checks
are Python computations, not a kernel proof of the unrestricted Goal.

Storage.thresholdReduction verifies the implication from the order-statistic
bounds to the original recovery comparison, including threshold ties.
The envelope inputs are checked by the separate Python traversal.

**The motivating 14-node example.** For r = 5 and T = 8/3, store 1/3
on eight nodes. At least three of them must be sampled. The count is
56 × 15 + 70 × 6 + 56 = 1316 out of 2002. Case 14-5-1317 at q = 4/11
excludes 1317 strict wins. Every successful subset is a strict win
because (4/11)(8/3) = 32/33 < 1. Storage.fourteen proves the upper
bound 94/143 given this cut. Thus the symmetric example in the source
is optimal even against arbitrary feasible allocations by this
computer-assisted argument.

**Regeneration.** In a scratch directory copy find.py, pack.py and
verify.py. With NumPy and SciPy installed, run
`for n in $(seq 2 14); do python3 find.py "$n"; done`, then
`python3 pack.py` and `python3 verify.py`. Floating-point optimization
only proposes certificates. The independent checker uses integer and
rational arithmetic throughout and does not load the optimizer.

## Earlier independent verification through nine nodes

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

Run both C++17 programs from the [reference code directory](https://github.com/benny108/OpenProblems/tree/2d888a2af8f6734762861e04c0c5b0cd37c9d1b1/research/CS-A-SYS-0018).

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
