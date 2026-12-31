# Strong Nonfinite-Basis Property of the Four Compatible Six-Element Semirings R_{01}, R_{02}, R_{11}, R_{12}

## Question

Let $M = \{0, c, p, q, a, b\}$ be the six-element commutative semigroup in which the only nonzero products are $pb = bp = ab = ba = aq = qa = c$ and all other products (including all squares) equal $0$. Up to isomorphism, there are six compatible additively idempotent semiring (ai-semiring) additions $R_{ij}$ ($0 \le i \le j \le 2$) on $M$: $SR_6 = R_{00}$, $TR_6 = R_{22}$, and the four remaining types $R_{01}, R_{02}, R_{11}, R_{12}$, where $a < p < 0$, $b < q < 0$, $c < 0$, and the first $i$ elements of $a < p$ and first $j$ elements of $b < q$ lie below $c$. Are the four nonfinitely based finite ai-semirings $R_{01}, R_{02}, R_{11}, R_{12}$ **strongly nonfinitely based** (SNFB)—that is, does every finite ai-semiring $T$ whose generated variety $\mathsf{V}(T)$ contains $R_{ij}$ fail to admit a finite equational basis? (More broadly, determine the SNFB status of each of $R_{01}, R_{02}, R_{11}, R_{12}$.)

## Known

From the source abstract (arXiv:2609.22667):

> "Let $M$ be the six-element commutative semigroup occurring as the common multiplicative reduct of the semirings $SR_6$ and $TR_6$."


- An additively idempotent semiring (ai-semiring) $(S, +, \cdot)$ in the signature $(+, \cdot)$ without constants has a commutative idempotent semigroup addition $+$ and an associative multiplication $\cdot$ distributing over $+$ on both sides. A finite ai-semiring $S$ is **strongly nonfinitely based** (SNFB) within the class of ai-semirings if every finitely generated ai-semiring variety $\mathsf{V}(T)$ containing $S$ is nonfinitely based (`arXiv:2609.09220v1`, Section 1; `arXiv:2610.14068v1`).
- Lyu, Ren, and Yue (`arXiv:2604.18588v2`) proved that $\mathsf{V}(SR_6)$ is a limit variety of ai-semirings, and Shao, Ren, and Gao (`arXiv:2609.09220v1`, September 2026) proved that both $SR_6 = R_{00}$ and $TR_6 = R_{22}$ generate limit varieties and are nonfinitely based, **yet neither $SR_6$ nor $TR_6$ is SNFB**: specifically, $SR_6 \in \mathsf{V}(S_{(4,413)})$ and $TR_6 \in \mathsf{V}(S_{53})$, where $S_{(4,413)}$ (order $4$) and $S_{53}$ (order $3$) are finitely based finite ai-semirings.
- Wang, Wu, and Wang (*Compatible additions on a six-element commutative semigroup: equational bases and subvariety lattices*, `arXiv:2609.22667v1`, September 2026) classified all nine labelled compatible additions (six isomorphism classes $R_{ij}$, $0 \le i \le j \le 2$) on $M$, gave explicit infinite equational bases and nonfinite-basability proofs for each of $R_{01}, R_{02}, R_{11}, R_{12}$, and proved that their subvariety lattices have sizes $11$, $11$, $66$, and $\aleph_0$ respectively (with $\mathsf{V}(SR_6)$ as the unique limit subvariety in $\mathsf{V}(R_{12})$).
- Because $R_{01}, R_{02}, R_{11}, R_{12}$ all lie outside $\mathsf{V}(S_{(4,413)})$ (violating $x + xy \approx x^2 + xy$) and outside $\mathsf{V}(S_{53})$ (violating $x \preceq xy$), the counterexamples resolving $SR_6$ and $TR_6$ do not apply to them, and the SNFB status of all four semirings remains open (`arXiv:2609.22667v1`, Abstract and Section 10).

## Sources

- Lili Wang, Jinjing Wu, and Aifa Wang (2026), *Compatible additions on a six-element commutative semigroup: equational bases and subvariety lattices* ([arXiv:2609.22667v1](https://arxiv.org/abs/2609.22667)), Abstract and Section 10.
- Xiaolei Shao, Miaomiao Ren, and Zidong Gao (2026), *A nonfinitely based additively idempotent semiring that is not strongly nonfinitely based and generates a limit variety* ([arXiv:2609.09220v1](https://arxiv.org/abs/2609.09220)), Section 1.
- Mengya Yue and Xiaolei Shao (2026), *Strong nonfinite basability of the three-element flat semiring $S_7$* ([arXiv:2610.14068v1](https://arxiv.org/abs/2610.14068)).
