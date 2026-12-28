# Necessity of Konieczny's Structural Condition for Noncorrelated Binary Pattern Sequences

## Question

For a natural number $n \ge 0$, let $(n)_2 \in \{0, 1\}^*$ be its base-$2$ expansion without leading zeros (with $(0)_2$ the empty word). For binary words $v, w \in \{0, 1\}^*$, let $\#(v, w)$ count the (possibly overlapping) occurrences of $v$ as a contiguous factor of $w$, and for a finite admissible set $A \subseteq \{0, 1\}^* \setminus \{0\}^*$, set
$$\#(A, n) := \sum_{v \in A} \#\bigl(v,\, 0^{|v|-1}(n)_2\bigr), \qquad a_A(n) := (-1)^{\#(A, n)}.$$
A sequence $a : \mathbb{N}_0 \to \{+1, -1\}$ is *noncorrelated* if all of its $2$-point self-correlation coefficients vanish:
$$\gamma_a(m) := \lim_{N \to \infty} \frac{1}{N} \sum_{n=0}^{N-1} a(n)\, a(n + m) = 0 \qquad \text{for every } m \ge 1.$$

Suppose $A$ is a nonempty finite set of binary words over $\{0, 1\}$ all of which both begin and end with $1$ (equivalently, $a_A$ is dilation-invariant: $a_A(2n) = a_A(n)$), and let $\ell := \max_{v \in A} |v|$ be the maximum word length in $A$. If $a_A$ is noncorrelated, must $\ell \ge 2$ and $1\{0, 1\}^{\ell - 2} 1 \subseteq A$?

## Known

In *Algorithmic classification of noncorrelated binary pattern sequences* (arXiv:1905.03283v3, August 2021, Section 1, Theorem C & Conjecture 1.1), Jakub Konieczny builds on the classification for lengths $\le 3$ of Zheng, Peng, and Kamae (`[ZPK18]`) and Allouche–Liardet (`[AL91]`) to show that binary pattern sequences are $2$-automatic, their correlation sequences are $2$-regular, and noncorrelation is algorithmically decidable in time $2^{O(\ell)}$ (Theorem B), enumerating all $2{,}272$ noncorrelated binary pattern sequences of length $\le 4$ (Theorem A).

In the dilation-invariant case where every pattern in $A$ starts and ends with $1$, Konieczny proves in Theorem C (via Section 5, Proposition 5.3) that if $\ell \ge 2$ and $1\{0, 1\}^{\ell-2} 1 \subseteq A$ then $a_A$ is always noncorrelated, and verifies the converse computationally for all $2 \le \ell \le 5$. For general $\ell \ge 6$, Conjecture 1.1 remains open: *"We conjecture that this condition is also necessary, and verify this conjecture for lengths $\le 5$."*

## Lean statement

Re-formalized faithfully from the primary source in `Statement.lean` as `DriveCurated.Batch180.FM556.KoniecznyNoncorrelatedPatternConjecture` (replacing the free-field structure in the batch submission). Defines big-endian `binaryDigits`, zero-padded `paddedBinary`, overlapping factor count `countFactor`, `patternParity`, `patternSeq`, `IsCoreBinaryWord`, `maxPatternLen`, and exact $2$-point self-correlation `IsNoncorrelated` matching Eq. (2) of `arXiv:1905.03283v3`, together with five proved sanity theorems (`binaryDigits_three`, `countFactor_overlap_example` verifying `#(010, 01010) = 2`, `patternSeq_abs_one`, `coreWord_len2`, `patternSeq_rudinShapiro_three`). Formalized for Lean 4 / Mathlib `v4.36.0`.

## Sources

- [Algorithmic classification of noncorrelated binary pattern sequences (Konieczny, 2019/2021)](https://arxiv.org/abs/1905.03283)
