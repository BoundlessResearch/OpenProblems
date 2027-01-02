# A random-slot auction verifier for heterogeneous drafts

Bin Huang ([@benny108](https://github.com/benny108), [ORCID](https://orcid.org/0009-0003-6759-8393)).
AI assistance by OpenAI Codex for derivation, implementation and checks.

[CS-A-ARCH-0027](https://boundlessresearch.github.io/OpenProblems/data/p/CS-A-ARCH-0027.json)
asks for a scalable single-step verifier in the heterogeneous setting of
[Global Resolution, Appendix S](https://arxiv.org/abs/2511.15898).
We use the membership reward of [SpecTr](https://arxiv.org/abs/2310.15141)
and an integer-price version of the classical assignment auction
([Bertsekas](https://doi.org/10.1007/BF02186476)).
This is a mathematical argument and reference implementation, with selected lemmas formally verified.

## Guarantee

Let V be the vocabulary size, p the target law, and Q the product of n
possibly distinct draft laws. For positive integer batch size M and price
limit L, the returned token has law p exactly. Against **any** joint law D
with marginals Q and p, the acceptance shortfall is at most

    1/(L+1) + sqrt((V-1)/(2M)).

For 0 < ε ≤ 1 take L = ceil(2/ε) and M = max(1,ceil(2(V-1)/ε²)).
This gives additive error at most ε. All random choices for rational laws
have finite rational probabilities, hence the induced joint law is rational.

## Construction and proof

Insert the observed row into a uniformly random slot I among M rows.
Fill all other rows independently from Q. Independently sample M target
tokens from p. Allocate the entire target multiset to the rows without
revealing I to the allocator. Return the token assigned to I.

**Marginals.** For every I the completed array has distribution Q to the
Mth product power. Thus I remains uniform given both arrays. The assigned
token at I has the empirical target law conditional on these arrays, so
averaging yields p. The observed row at I has marginal Q. This argument
requires the observed row to be drawn from Q. It does not assert that the
conditional output law given that row equals p.

**Finite allocation.** Each target occurrence is a slot at price zero.
Keep a FIFO queue per token. A free row takes the cheapest front slot
among its draft tokens if the price is below L, raises its price by one
and moves it to the back. Requeue the evicted owner if present.
If no slot qualifies, retire the row. Finally pair retired rows with
unused slots arbitrarily. Every queue stays sorted with spread at most one
by induction on the pop and increment operation. Every bid raises total
price by one, so there are at most ML bids. Unused slots have price zero.

Write P(a) for the final front price, using L for absent tokens. Give row
x weight u(x) = L minus the minimum P on its draft tokens. For every hit
on a slot of token a, u(x)+P(a) ≥ L. By summing over any matching, L times
its hit count is at most the sum of all row weights and all slot weights
P(a), counted with multiplicities. Retired rows have zero weight since
prices never decrease. For a final owner whose last bid was at price b
before increment, all eligible front prices at that bid were at least b.
Thus its row weight is at most L-b and its assigned token's final front
price is at most b+1 because the owned slot is still present at b+1.
Unused slots contribute zero. Consequently the weight sum is at most
(L+1) times the number of owners, all of whom hit. The hit fraction loses
at most 1/(L+1) from the best permutation.

**Comparison to a population coupling.** For analysis only, independently
generate M pairs from D and a separate M-token target sample. The paired
draft rows and separate sample have exactly the allocator's input law.
Let A and B count paired outputs and separate tokens. Keep paired outputs
where possible and replace excess occurrences with missing tokens. This
produces a permutation losing at most half the L1 distance of A and B in
hits. Each difference A(a)-B(a) has mean zero and variance
2M p(a)(1-p(a)). Cauchy–Schwarz bounds the expected fractional loss by

    sum_a sqrt(p(a)(1-p(a))) / sqrt(2M) ≤ sqrt((V-1)/(2M)).

The best permutation does at least as well. Combining both losses and
uniform slot selection proves the claim without evaluating D.

## Cost and checks

With integer weights and unit-cost word arithmetic, cumulative tables
cost O(nV) to build. Binary searches and the auction take
O(nM(log(V+1)+L)) expected time with hash queues, or deterministic
queue access with a V-entry array. Space is O(nV+nM). Integer sampling
assumes uniform bounded integers, with bit cost dependent on weight sums.
No tuple table is needed. The worst-case batch size can be expensive at
small ε. No accelerator speedup is claimed.

In the [reference implementation](https://github.com/benny108/OpenProblems/tree/f4eda70e0933e38c59e8fab32ffb6602851d0276/research/CS-A-ARCH-0027), run `python3 check.py` with Python 3. It checks 27,783 tiny allocations
against exhaustive permutation optima and verifies both marginals by
exact enumeration at M=2, L=3 for three Bernoulli drafts with probabilities
1/2, 1/3, 1/4 and target 2/5. Acceptance is 2231/2400 in this example.

## Lean scope

Proof.lean imports the official reserve module hydrated from leanSources
by tools/prepare_comparator.py. The portal target NearOptimalVerifier
takes arguments and does not by itself state a closed theorem.

For a finite array sample space Ω, w(b) is the probability of array pair b
divided by M. X and Y are the two arrays. The input marginal hypotheses are
the laws of uniform draws from the unassigned arrays. The independent
construction above supplies these laws. The assignment σ may depend on
the full arrays. slotLossless proves preservation of both marginals and
slotAcceptance computes the hit probability. Auction.compare verifies
the deterministic certificate for any competing permutation, with reward
equal to the membership indicator and price set to the final token front
price for each slot. The queue invariants, sampling construction, permutation-based population
comparison and complexity analysis are proved in prose only.

## Direct population comparison in Lean

Auction.population gives a second route that avoids constructing the
replacement permutation. Use the paired outputs A and independent targets
B from the population argument. Divide all auction prices and utilities
by L. The cover inequality holds even for absent tokens because their
normalized price is one. The final-owner estimate gives the additive
slack δ = 1/L per row, including the zero-price leftover slots.

Auction.priceGap subtracts the two price sums. The extra term is the dot
product of normalized prices P and frequency differences d. Their
dependence on the same batch causes no independence assumption on P.
The differences sum to zero, so subtract 1/2 from each price. For any
positive rational t, the centered product is bounded by
t d² + 1/(16t) per token. Auction.variance expands the square of the
empirical mean. For each token j the difference of the two indicators
has second moment 2 p(j)(1-p(j)), and different rows have zero cross
moment by independence and zero means. These two moment identities
are explicit hypotheses of the Lean result.

Combining these facts gives the checked additive bound

    δ + (2t/M) sum_j p(j)(1-p(j)) + V/(16t).

For example, t = V/(4ε), M ≥ 2V/ε² and L ≥ 2/ε suffice by bounding
the sum by one. This sufficient batch size differs slightly from the
permutation argument. The Lean result is conditional on the certificate
and moment identities. It does not verify the Python implementation.

### Independent batches

Auction.sampledBound discharges both moment hypotheses of Auction.population.
Take R to be the space of paired draft rows and comparator outputs with
law w. The comparator output A has marginal p. Each row receives a fresh
independent token from p. The theorem builds the product weights, derives
the two moments, and compares the single-row comparator acceptance to the
batch mean under the price certificate. Auction.forget separately proves
that projecting each row and evaluating any function of the visible batch
has the same expectation as drawing the projected rows directly.

### From visible batches to the verifier contract

Auction.exactLaw proves both marginals for every permutation rule on
visible arrays. Auction.certified uses Auction.forget to eliminate the
reference coupling's hidden outputs. It compares the resulting law to
every lossless coupling in the reserve definition. Auction.verifier
then proves NearOptimalVerifier for positive rational ε whenever
M ε² ≥ 2V and L ε ≥ 2, given the normalized price certificate on
each visible batch. These sufficient sizes apply to the direct proof,
which uses additive slack 1/L.

### Bounded auctions and the final theorem

Auction.Run starts with the identity permutation and all prices zero.
A zero-price slot is a placeholder for a free row. A bid swaps that
placeholder with a cheapest eligible slot below L and raises the latter
price by one. The displaced row now holds the placeholder. Each bid
increases total price by one. Auction.invariant bounds total price by ML
and shows that every positive-price owner hits and pays at most one
more than every eligible slot. Auction.finish extends a longest reachable
run to a contradiction if any bid is still possible. Auction.prices
converts the terminal invariant to the normalized certificate above.

Auction.allRuns works for every terminal schedule. BR.solution uses
classical choice of one such schedule per visible batch and instantiates
the reserve predicate at the resulting law for every positive rational
tolerance. It requires no price assumptions. The bid bound is formal.
The Python FIFO implementation realizes a particular tie-breaking rule:
a retired row can never bid again since prices only rise, and unused
zero-price placeholders can be permuted freely at completion. The FIFO
refinement and word-operation cost are argued in prose, with no claim
of mechanized Python equivalence.

## Closed target

BR.solution quantifies the dimensions, laws and positive rational
tolerance and returns existence of a coupling satisfying the imported
predicate. Auction.explicitLaw supplies its witness. Auction.stability
bounds the signed acceptance difference of two certified outputs between
the negative first tolerance and the second tolerance.
