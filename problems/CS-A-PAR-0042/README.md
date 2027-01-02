# Asymptotic Thresholds for k-Comparator Deletion Steps in Selection Networks

## Question

For each integer $k \ge 1$, define the **$k$-comparator deletion-step threshold** $t^{*}(k)$ as the smallest positive integer $t_{0}$ such that for every $n \ge 2t_{0}$ and every $t$ satisfying $t_{0} \le t \le n - t_{0}$, every $(t, n)$-selector contains an input line whose minimum path or maximum path meets at least $k$ comparators (setting $t^{*}(k) = \infty$ if no such $t_{0}$ exists). Known exact values are $t^{*}(1) = 1$, $t^{*}(2) = 2$, and $t^{*}(3) = 4$ (Theorem 1 and Remark 12 of `arXiv:2612.27521v1`).
1. Is $t^{*}(k)$ finite for every integer $k \ge 4$, and in particular does $t^{*}(4) = 8$ hold (or does $t^{*}(k) = 2^{k - 1}$ hold for all $k \ge 1$, matching the binary-tree fan-in bound of comparator depth)?
2. More generally, determine the exact asymptotic growth rate of $t^{*}(k)$ as $k \to \infty$ (e.g., $2^{\Theta(k)}$ versus super-exponential growth or $t^{*}(k) = \infty$ for some finite $k \ge 4$), and characterize the resulting optimal deletion step $k^{*}(t) = \max\{k : t^{*}(k) \le t\}$ in the inductive inequality $U_{t}(n) \ge \min\{U_{t}(n - 1), U_{t - 1}(n - 1)\} + k^{*}(t)$ for $t \le n - t$.

## Known

A **comparator network** on $n$ lines is a fixed data-oblivious parallel-circuit sequence of compare-exchange operations $i{:}j$, and its **size** is the total number of comparators. For $1 \le t \le n - 1$, a **$(t, n)$-selector** moves the $t$ largest of $n$ inputs to $t$ designated output lines (in any order), with minimum size $U_{t}(n)$ satisfying symmetry $U_{t}(n) = U_{n-t}(n)$, exact small-$t$ formulas $U_{1}(n) = n - 1$ and $U_{2}(n) = 2n - 4$, and the Alekseev bound $U_{t}(n) \ge (n - t)\lceil \lg(t + 1) \rceil$. More generally, a **$(t_{1}, t_{2}, n)$-selector** is simultaneously a $(t_{1}, n)$-selector and a $(t_{2}, n)$-selector, with minimum size $g(n; t_{1}, t_{2})$ (by Proposition 8, median networks have minimum size $g(2m+1; m, m+1)$ for odd $n$ and $g(2m; m-1, m+1)$ for even $n$).

For an input line $x \in [n]$, its **minimum path** (respectively, **maximum path**) is the set of comparators encountered by an input entering on line $x$ whose value is strictly smaller (respectively, strictly larger) than all other $n - 1$ inputs. By **Lemma 9 (deletion reduction)**, whenever a $(t, n)$-selector has an input line whose minimum path or maximum path meets at least $k$ comparators, deleting that extremal input and collapsing its path yields the inductive lower bound
$$U_{t}(n) \ge \min\big\{U_{t}(n - 1),\, U_{t - 1}(n - 1)\big\} + k.$$

In `arXiv:2612.27521v1`, Oliveira proves the **Three-Comparator Lemma (Theorem 1 / Theorem 10)**: for every $1 \le t_{1} \le t_{2} \le n - 1$ with $t_{1} \le n - 4$ and $t_{2} \ge 4$ (specializing to $4 \le t \le n - 4$ for $(t, n)$-selectors), every $(t_{1}, t_{2}, n)$-selector has an input line whose minimum path or maximum path meets at least $3$ comparators. This single deletion step yields:
- **Corollary 2 / 11**: $U_{t}(n) \ge \min\{U_{t}(n - 1), U_{t - 1}(n - 1)\} + 3$ for all $4 \le t \le n - 4$;
- **Theorem 3**: exact optimal median network sizes $22, 25, 29$ for $n = 10, 11, 12$ (and $31$ or $32$ for $n = 13$);
- **Theorem 4**: exact selection network sizes $U_{5}(10) = 20$, $U_{5}(11) = 23$, $U_{5}(12) = U_{6}(12) = 26$, $U_{5}(13) = 29$, $U_{4}(13) = 29$, and $U_{4}(14) = 32$;
- **Corollary 5**: $U_{t}(n) \ge 3n - 11$ for all $t \ge 4$ and $n \ge 2t$.

In **Remark 12**, Oliveira shows that the threshold $t \ge 4$ for $k = 3$ is tight -- there exists an optimal $8$-comparator $(3, 6)$-selector in which every minimum path and every maximum path has length at most $2$ -- and notes that whether an analogous $4$-comparator lemma holds for $8 \le t \le n - 8$ remains open.

## Sources

- [A three-comparator step for selection networks and the optimality of the median networks on 10, 11 and 12 inputs (arXiv:2612.27521)](https://arxiv.org/abs/2612.27521)
