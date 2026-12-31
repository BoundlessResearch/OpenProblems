# Two Ramanujan-Type Series for 1/pi Involving the Sun Polynomials S_k^(2)

## Question

For integers $m, n \ge 0$, Zhi-Wei Sun defines the polynomial family
$$S_n^{(m)}(x) := \sum_{i=0}^{n} \sum_{j=0}^{n} \binom{n}{i}^m \binom{n}{j}^m \binom{i+j}{i} x^{i+j}.$$
Do the following two Ramanujan-type infinite series identities hold?
$$\sum_{k=0}^{\infty} (7k + 1)\,\frac{S_k^{(2)}(1/11)}{9^k} = \frac{5445}{104\sqrt{39}\,\pi}, \qquad
  \sum_{k=0}^{\infty} (1365k + 181)\,\frac{S_k^{(2)}(1/18)}{16^k} = \frac{1377}{\sqrt{2}\,\pi}.$$

## Known

From the source abstract (arXiv:2505.02767):

> "We also formulate some open conjectures on related congruences and series for $1/\pi$."


In *A family of polynomials and related congruences and series* (`arXiv:2505.02767v4`, Feb 2026; published in *Frontiers in Combinatorics and Number Theory* **2** (2026), 1–22), Zhi-Wei Sun establishes $S_n^{(2)}(1) = A_n$ (the Apéry numbers, previously conjectured by A. Labelle and proved by Rosengren, Alekseyev, and Labelle) alongside prime congruences modulo $p$ and $p^2$ for $S_k^{(0)}(x)$ and $S_k^{(1)}(x)$. Based on his general framework for series for $1/\pi$ and related congruences in Conjectures 4.20 and 4.21, Sun formulates the two explicit series identities above as **Conjecture 1.2** (equations (1.14) and (1.15)), noting in Remark 1.2 that both identities have been checked numerically via Mathematica while remaining open to proof.

## Lean statement

Re-formalized constructively in [`FM571.lean`](../../Boundless/Problems/Curated/FM571.lean) under [`DriveCurated.Batch187.FM571.SunPolynomialSeriesConjecture`](../../Boundless/Problems/Curated/FM571.lean#L34-L38) (replacing the ungrounded free-field stub from `B187fm`). The file defines [`sunPolyS2`](../../Boundless/Problems/Curated/FM571.lean#L28-L30) directly using `Finset.sum` and `Nat.choose`, states both identities via `HasSum`, and proves sanity theorems [`sunPolyS2_zero`](../../Boundless/Problems/Curated/FM571.lean#L41-L42) ($S_0^{(2)}(x) = 1$) and [`sunPolyS2_one_one`](../../Boundless/Problems/Curated/FM571.lean#L45-L47) ($S_1^{(2)}(1) = 5 = A_1$).

## Sources

- [A family of polynomials and related congruences and series (Zhi-Wei Sun, 2025/2026, arXiv:2505.02767v4 / FCNT 2 (2026), 1–22)](https://arxiv.org/abs/2505.02767)
