# Worst-case one-layer attention head complexity

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted with the construction, formalization and checks.

[Catalogue](https://boundlessresearch.github.io/OpenProblems/brief/CS-H-AI-0027.txt) · [Rajaraman, Sundaram and Tesfaye, arXiv:2609.04046v1](https://arxiv.org/abs/2609.04046v1), Definition 1, §2.3, Theorems 5 and 7 and §6.

The source gives a universal bound of 2^n and a counting lower bound of order 2^n/n². The target here proposes Θ(2^n/n) for the unrestricted joint model. This is our candidate answer. The following argument supports only the upper direction. The matching lower bound remains open. Refuting this candidate would not by itself determine the tight order.

## Equivalence of the scalar formulation

Use shared basis vectors for the 2n position-bit pairs and the query. Each head can write arbitrary log masses in its query row and arbitrary scalar values in its single value column. A common two-logit readout sends the resulting scalar sum to logit zero and zero to logit one. Conversely equation (1) folds every unrestricted model into these parameters. Strict negativity predicts one. Padding with zero values shows that universality at k means the worst minimum is at most k.

## A shell interpolation construction

Fix n≥1. Let m be the largest power of two at most n. Number the first m coordinates from 0 to m−1. For a word x define its label i(x) by the bitwise exclusive-or of the indices of its active first m bits, taking the empty sum as zero. Let c(x) be x with coordinate i(x) toggled. Then c(x) has label zero. Every zero-label center c has exactly m preimages, namely c with any one of those m coordinates toggled. This includes index zero. Thus there are 2^n/m centers, fewer than 2·2^n/n.

Choose a prime p>n and write D(x,c) for Hamming distance on all n positions. For each center c take m columns indexed by i<m with entries

    A[x,(c,i)] = p · 1[x_i differs from c_i] / (p−1+D(x,c)).

Index columns by their preimages. A diagonal entry is one. A nonzero entry at distance one forces x to be the preimage of that column. Every other nonzero entry therefore has distance from 2 through n and denominator strictly between p and 2p. Multiply the entire matrix by the product of these possible denominators, which is coprime to p. The integer matrix obtained has zero off-diagonal entries modulo p and one common nonzero diagonal residue. Its determinant is nonzero modulo p, hence nonzero over the reals. This also covers n=1 with an empty denominator product.

Solve A w = 1−2f exactly. For center c use a single head with query mass b=(p−1)/(n+1) and query value zero. At position i put mass b plus the mismatch indicator. For i<m choose the value to be p times the corresponding coefficient w[c,i] times the indicator divided by this mass. Other values vanish. The denominator is p−1+D(x,c), so summing over heads realizes the required gap simultaneously at every input. The construction uses unrestricted joint embeddings. Solving the truth-table system can be exponential in n.

This is a mathematical argument supporting the statement, not a Lean proof submission.
