# Pure Periodicity and Sink-Wall Duality for Three-Move Additive Subtraction Games

## Question

Consider an additive three-move subtraction game with move set $S(m, \delta) = \{m, m + \delta, 2m + \delta\}$ ($m, \delta \ge 1$), and let $d := \delta \bmod 2m$ ($0 \le d < 2m$) and
$$p(m, \delta) = \begin{cases} 3m + 2\delta - d & \text{if } d \le m,\\ \dfrac{m(m + 2\delta + d)}{\gcd(m, d)} & \text{if } d > m. \end{cases}$$

Under the classical *wall* convention, moves to negative heaps are forbidden, so $v_{\mathrm{wall}}(0) = 0$ and $v_{\mathrm{wall}}(x) = \operatorname{mex}\{v_{\mathrm{wall}}(x - s) : s \in S,\, s \le x\}$ for $x \ge 1$. Under the dual *sink* convention, moving to any non-positive integer terminates in a winning terminal sink ($v_{\mathrm{sink}}(y) = 0$ for all $y \le 0$), and $v_{\mathrm{sink}}(x) = \operatorname{mex}\{v_{\mathrm{sink}}(x - s) : s \in S\}$ for $x \ge 1$.

Is $v_{\mathrm{wall}}(x)$ purely periodic from $x = 0$ with period $p(m,\delta)$ for **all** $m, \delta \ge 1$, and does it satisfy the Bhagat–Larsson–Manabe–Yamashita sink–wall nimber duality (`arXiv:2601.18715v3`, Section 1, Eq. 3):
$$v_{\mathrm{wall}}(x) = \sigma\!\Big(v_{\mathrm{sink}}\big(p(m,\delta) - ((m + \delta + x) \bmod p(m,\delta))\big)\Big) \qquad (\forall x \ge 0),$$
where $\sigma : \{0, 1, 2, 3\} \to \{0, 1, 2, 3\}$ swaps $0 \leftrightarrow 2$ and fixes $1, 3$?

## Known

From the source abstract (arXiv:2601.18715):

> "Subtraction games are a classical topic in Combinatorial Game Theory."


- **Complete sink solution (`arXiv:2601.18715v3`, Theorem 3 & Corollary 4):** Anjali Bhagat, Urban Larsson, Hikaru Manabe, and Takahiro Yamashita proved that additive *sink* subtraction admits a complete solution: $v_{\mathrm{sink}}(x)$ ($x \ge 1$) is purely periodic with exact period $p(m, \delta)$ for all $m, \delta \ge 1$, and the wall *outcome* sequence ($\mathcal{P}$/$\mathcal{N}$ positions) is purely periodic with the same period $p(m, \delta)$.
- **Experimental duality & partial progress (`arXiv:2601.18715v3`, §3 & `arXiv:2603.10414v2`):** Eq. (3) is verified numerically for all $1 \le m \le 9$ and $1 \le \delta \le 19$ (including non-coprime $\gcd(m, \delta) > 1$). Follow-up work by Larsson and Manabe (`arXiv:2603.10414v2`, March 2026) determines the wall nim-value structure in the *primitive quadratic* regime ($m < \delta < 2m$, $\gcd(m, \delta) = 1$), leaving the general additive case and Eq. (3) sink–wall duality open.
- **Distinct from Flammenkamp's subtraction conjecture:** Whereas Flammenkamp's conjecture asks whether minimal eventual periods of general finite subtraction sets can grow exponentially in $\max(S)$, `FM583` asks for pure linear/quadratic periodicity and exact sink–wall nimber duality for three-move additive sets $S = \{a, b, a+b\}$.

## Lean statement

Formalized in [FM583.lean](../../Boundless/Problems/Curated/FM583.lean) via:

- Minimal excludant [`mex`](../../Boundless/Problems/Curated/FM583.lean#L51-L52), duality involution [`dualSigma`](../../Boundless/Problems/Curated/FM583.lean#L55-L60), and closed-form period [`periodFormula`](../../Boundless/Problems/Curated/FM583.lean#L63-L66);
- Total structural-fuel definitions [`wallNimber`](../../Boundless/Problems/Curated/FM583.lean#L83-L84) and [`sinkNimber`](../../Boundless/Problems/Curated/FM583.lean#L100-L101) avoiding arbitrary coprimality assumptions or ungrounded bounds;
- Target proposition [`AdditiveSinkWallDualityConjecture`](../../Boundless/Problems/Curated/FM583.lean#L112-L118) asserting pure periodicity with period `p` and Eq. (3) duality for all $m, \delta \ge 1$ and $x \ge 0$, together with sanity check [`example_duality_check`](../../Boundless/Problems/Curated/FM583.lean#L122-L133).

## Sources

- Anjali Bhagat, Urban Larsson, Hikaru Manabe, and Takahiro Yamashita, *Additive sink subtraction*, [arXiv:2601.18715](https://arxiv.org/abs/2601.18715) (v3, March 2026, Abstract, Section 1 Theorem 3, Eq. 3 & Section 3).
- Urban Larsson and Hikaru Manabe, *Additive Subtraction Games*, [arXiv:2603.10414](https://arxiv.org/abs/2603.10414) (v2, March 2026).
