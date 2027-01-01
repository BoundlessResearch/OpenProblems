# A 9/8 approximation barrier for synchronous Split-KV waves

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.

Partial result for [CS-A-ARCH-0053](https://boundlessresearch.github.io/OpenProblems/data/p/CS-A-ARCH-0053.json),
parts 1 and 2. The GPU motivation is [Lai and Hsu, WaveFit](https://arxiv.org/abs/2612.48034).
The theorem concerns the mathematical model in the question, without
hardware measurements. Use binary integer lengths and capacity, positive
rational coefficients, synchronous waves of at most W blocks, and a single
maximum reduction charge (zero for no splits). The scheduler can sort
blocks in descending duration. Sequence labels can always be permuted to
sort lengths.

**Claim.** Unless P = NP, for any fixed ratio 1 ≤ ρ < 9/8 there is no
deterministic polynomial-time ρ-approximation. This excludes a PTAS and
an FPTAS for variable binary W. The reduction does not establish strong
NP-hardness, address dynamic LPT or other reduction scheduling, or settle
the profiling question by itself.

## Wave cost as a capacity certificate

Set α = 1 and β = 2. For splits k let N(t) be the sum of k_i over
sequences satisfying t k_i < L_i. These are precisely the blocks of
height above the nonnegative integer t. At least ceil(N(t)/W) waves
meet this threshold. Sorting attains all these minima simultaneously
because each such set of blocks is a prefix. Summing layers, minimum
attention cost equals

    c(0) + 2 Σ_{t≥0} c(t),   c(t) = ceil(N(t)/W).

The first term counts launches and the sum counts wave maximum heights.
All terms beyond total tile count vanish. In Lean, Budget8 asks for
upper bounds c(t) meeting the capacities and cost at most eight, with
four extra layers included. This is equivalent by monotonicity and the
simultaneous attainment above.

## Reduction

Use [Karp's PARTITION problem](https://doi.org/10.1007/978-1-4684-2001-2_9)
on positive integers a_i summing to 2A. Odd totals are immediate no
instances and can be mapped to the even-total no instance (1,3).
Set W = 6A+2. Create lengths 6a_i and two extra lengths 2 and 6A+4.
All are even and their total is exactly 3W.

At cost at most eight, three waves are impossible since each costs at
least three. One wave would require all heights at most three. Then
3W = Σ L_i ≤ 3 Σ k_i ≤ 3W, forcing every length to be divisible by
three, contrary to the length two. Two waves can have maxima at most
two and one respectively. Let D index sequences above height one.
Then

    3W = Σ L_i ≤ Σ k_i + Σ_{i∈D} k_i ≤ 2W + W.

Equality forces the height-one sequences to have total length W.
Conversely, given such a subset, split its sequences into unit tiles
and the rest into two-tile blocks. Both waves fill exactly and cost
five plus three. A subset of length W must exclude 6A+4 and include
2 by reduction modulo six. Thus the original selected integers sum to
A. This proves the equivalence in both directions.

For example a = (1,1) gives W = 8 and lengths (10,6,6,2). Splits
(5,3,6,2) produce eight height-two blocks and eight height-one blocks.
For a = (1,3) the lengths are (16,6,18,2) and no subset totals W = 14.

## Positive reduction charge and bit complexity

Choose a fixed positive integer D₀ large enough that ρ(8+1/D₀) < 9.
Take γ₀ = γ₁ = 1/(D₀(3W+1)). Since every split count is at most 3W,
the maximum reduction is at most 1/D₀. A yes instance has total cost
at most 8+1/D₀. A no instance has integer attention cost at least nine,
so its total is at least nine. Comparing an approximate solution to
nine decides PARTITION. All numbers have polynomial bit length. Given
splits, sort the sequence heights, grouping equal heights. For each
distinct height h with preceding and ending cumulative block counts
u and v, add (1+2h)(ceil(v/W)−ceil(u/W)). This evaluates the schedule
in polynomial bit time without expanding blocks or layers.

**Verification scope.** Proof.lean proves SplitWave.partitionIff,
including the full capacity-certificate equivalence to the input
partition on the constructed instances. The scheduling interpretation,
bit complexity, reduction-charge estimate and approximation consequence
are proved in prose. This is an auxiliary theorem for an unstated problem.

## Three exact scalar probes are necessary and sufficient at small error

For part 2, fix the synchronous sorted-wave model, maximum reduction,
known capacity and known positive γ₀. The three unknown coefficients
α, β, γ₁ are arbitrary positive rationals. A probe chooses a legal
batch and split vector and returns **one exact total time** at the
same hardware parameters. Choices may be adaptive. The policy is
deterministic and computation between probes is unrestricted.
This specifies an oracle where the question leaves the interface open.

For 0 ≤ ε ≤ 1/240, the worst-case minimum number of probes for a
(1+ε)-optimal plan is **three**. The lower bound uses a single target
batch and holds even with off-batch probes. Larger tolerances, noise,
randomized guarantees and an unknown γ₀ are outside this claim.

### Reconstruction

Time a single sequence of length one unsplit, length two unsplit, then
length two split into two blocks. Denote the times by t₁,t₂,t₃. With
w = ceil(2/W), the answers are α+β, α+2β and w(α+β)+γ₀+2γ₁.
Recover α = 2t₁−t₂, β = t₂−t₁, γ₁ = (t₃−wt₁−γ₀)/2. Evaluate
the finite plan set and take a minimum. This bounds information cost,
not computational time. If probes must use the target batch, subtract
the known fixed charge for each split plan and probe any basis of the
span of the plan feature rows (wave count, sum of maximum heights,
charged maximum fan-in). At most three rows determine every plan cost
by linear combination, even at deficient rank.

### Two adaptive probes cannot suffice

Use lengths (19,4), W = 3 and γ₀ = 16. At the center (α,β,γ₁) =
(1,2,1), the minimum is 39. The table gives four tied plans. The last
column is zero for no split. The fixed charge is applied once whenever
that column is positive.

| Splits | Waves | Sum of heights | Charged fan-in |
|---|---:|---:|---:|
| (1,1) | 1 | 19 | 0 |
| (2,1) | 1 | 10 | 2 |
| (5,1) | 2 | 8 | 5 |
| (3,3) | 2 | 9 | 3 |

For two sequence types the taller blocks occupy the first ceil(count/W)
wave maxima. Remaining maxima have the shorter height. Lean verifies
the minimum over all 76 plans by this formula. Rescaling all coefficients
by γ₀/16 transfers the example to any specified positive rational γ₀.

Follow the two probes on the center transcript. Each time is affine in
the displacement from the center. The two rows share a rational null
direction d = (x,y,z), normalized to maximum absolute coordinate 1/2.
Both center ± d are positive and give identical answers, including to
the adaptively chosen second probe. Hence the output plan is the same.
Its two costs sum to at least 78, twice its center cost lower bound.

If the plan were within 241/240 of optimum at both points, compare
it at the plus point against any tied row and at the minus point
against any other tied row. Adding shows that the absolute difference
between their directional slopes is at most 78/241. Relative to the
first row, the three differences are

    a = −9y + 2z,   b = x − 11y + 5z,   c = x − 10y + 3z.

Write R = 78/241. Since y = (b−c−a)/8, we have |y| ≤ R/4.
From 2z = b−c+y we get |z| ≤ 5R/8. Also
16x = 17(c−a) + 6(c−b) − b,
giving |x| ≤ 24R/16 < 1/2. This contradicts normalization.
Policies stopping earlier can pad with unused probes.

SplitProbe.twoInsufficient checks the adaptive lower bound for even
arbitrary rational affine queries with positive first coefficient.
SplitProbe.threeSuffice verifies the reconstruction identities. The
model interpretation, scaling and same-batch basis argument are in prose.
