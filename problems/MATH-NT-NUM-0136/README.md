# Restricted Sums of Two Squares, a Power of 3, and a Power of 5

## Question

Does every integer $n > 1$ admit a representation of the form
$$n = a^2 + b^2 + 3^c + 5^d$$
with nonnegative integers $a, b, c, d \in \mathbb{N} = \{0, 1, 2, \dots\}$?

Note that the threshold $n > 1$ is sharp: since $3^c \ge 1$ and $5^d \ge 1$ for all $c, d \ge 0$, any representable integer satisfies $a^2 + b^2 + 3^c + 5^d \ge 2$, leaving $n = 0$ and $n = 1$ unrepresentable.

## Known

This problem was posed by Zhi-Wei Sun in *Restricted sums of four squares* (`arXiv:1701.05868v10`, *International Journal of Number Theory* **15** (2019), no. 9, 1863–1893) as **Conjecture 4.1(i)**. In Remark 4.1 of that paper, Sun notes that Conjecture 4.1(i) has been verified numerically for all $1 < n \le 2 \times 10^{10}$ (also tracked in OEIS `A303656`), and offered a prize of USD 3,500 for its resolution.

From the abstract of arXiv:1701.05868: "In addition, we pose some open conjectures for further research; for example, we conjecture that any integer $n>1$ can be written as $a^2+b^2+3^c+5^d$ with $a,b,c,d\in\mathbb N$."

## Lean statement

Formalized as a standalone zero-import Lean 4 definition in [`FM568.lean`](../../Boundless/Problems/Curated/FM568.lean) under [`DriveCurated.Batch186.FM568.SunSquaresPow3Pow5Conjecture`](../../Boundless/Problems/Curated/FM568.lean#L30-L31). The file defines [`IsSunSquaresPow3Pow5`](../../Boundless/Problems/Curated/FM568.lean#L21-L22) and proves the sharp lower-bound lemma [`sunRep_ge_two`](../../Boundless/Problems/Curated/FM568.lean#L40-L44), impossibility for `0` and `1` ([`not_sunRep_zero`](../../Boundless/Problems/Curated/FM568.lean#L47-L50), [`not_sunRep_one`](../../Boundless/Problems/Curated/FM568.lean#L53-L56)), and explicit verified representations [`sunRep_2`](../../Boundless/Problems/Curated/FM568.lean#L58)–[`sunRep_12`](../../Boundless/Problems/Curated/FM568.lean#L68) combined in [`sunRep_le_twelve`](../../Boundless/Problems/Curated/FM568.lean#L71-L86).

## Sources

- [Restricted sums of four squares (Zhi-Wei Sun, 2017/2019, arXiv:1701.05868v10)](https://arxiv.org/abs/1701.05868)
- [OEIS A303656: Number of ways to write n as a^2 + b^2 + 3^c + 5^d](https://oeis.org/A303656)
