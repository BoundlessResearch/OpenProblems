# Sharp Place-and-Register Decidability Frontier for Zero-to-Zero Reachability in Equality-Data VASS and Iterated Data-Word Shuffles

## Question

Determine the **exact decidability frontier in $(|P|, r)$** for zero-to-zero reachability in equality-data VASS (and equivalently emptiness of $L(\mathbf{A}) \cap K_{P}^{\mathrm{sh}*}$ for deterministic non-guessing $r$-register automata) strictly below Danieli's $(3, 3)$ undecidability threshold:
1. **Low-Register Regime ($r \in \{1, 2\}$)**: Settle whether zero-to-zero reachability is decidable or undecidable for **1-register** and **2-register** equality-data VASS with arbitrary $|P|$ (or fixed $|P| = 3$). In particular, determine whether $r = 1$ or $r = 2$ permits enforcing unboundedly many pairwise distinct atoms via iterated shuffles, or yields a well-structured / Presburger-definable reachability set.
2. **Low-Place Regime ($|P| \in \{1, 2\}$)**: Settle whether zero-to-zero reachability is decidable or undecidable for **1-place** and **2-place** equality-data VASS with arbitrary $r$ (or fixed $r = 3$), determining whether the credit place $C$ in Danieli's supply gadget $L_{\mathrm{sup}}$ is structurally indispensable or can be eliminated by folding credit accounting into two places or additional registers.

## Known

**Background Reference**: Yoav Danieli (Technion -- Israel Institute of Technology), *Shuffles of Data Words and Reachability of Data VASS*, arXiv:2612.20758v1 [cs.FL], December 13, 2026 (`https://arxiv.org/html/2612.20758v1`).

**Technical Context and Formal Statement**:
Let $\mathrm{Atoms}$ be a countably infinite set of equality data values, $P$ a finite set of places, $H = \{+_{p}, -_{p} \mid p \in P\}$, $\Sigma = H \times \mathrm{Atoms}$, and $\Gamma = P \times \mathrm{Atoms}$. Define the matched-pair data language $K_{P} = \{+_{p}(a) -_{p}(a) \mid p \in P,\, a \in \mathrm{Atoms}\}$ and its iterated shuffle $K_{P}^{\mathrm{sh}*}$. By Lemma 2 of Danieli (`arXiv:2612.20758v1`), a data word $w \in \Sigma^{*}$ lies in $K_{P}^{\mathrm{sh}*}$ if and only if $w$ is admissible (every prefix satisfies $v_{\gamma}^{-} \le v_{\gamma}^{+}$ for all $\gamma \in \Gamma$) and balanced ($v_{\gamma}^{+} = v_{\gamma}^{-}$ for all $\gamma \in \Gamma$). By Proposition 9, for every $r$-register finite-memory automaton $\mathbf{A}$ over $\Sigma$, there is an effective **equality-data VASS** over place set $P$ with $r$ registers and control states $q_{0}, q_{f}$ such that $(q_{f}, \mathbf{0})$ is reachable from $(q_{0}, \mathbf{0})$ if and only if $L(\mathbf{A}) \cap K_{P}^{\mathrm{sh}*} \neq \emptyset$.

In `arXiv:2612.20758v1`, Danieli resolves the long-standing general reachability problem for equality-data VASS (Lasota 2016) by proving **Theorem 7** and **Theorem 8**: zero-to-zero reachability in equality-data VASS (and emptiness of $L(\mathbf{A}) \cap K_{P}^{\mathrm{sh}*}$ for deterministic non-guessing $r$-register automata) is **undecidable already for $|P| = 3$ places and $r = 3$ registers**. The proof builds a quasi-regular distinct-atom supply language $L_{\mathrm{sup}}$ (Lemma 12, Proposition 18) using two alternating bins $B_{0}, B_{1}$ plus one credit place $C$ ($P = \{B_{0}, B_{1}, C\}$) and three registers (current-round atom, next-round atom, and transferred atom) to force pairwise distinct atoms across rounds and simulate Minsky two-counter machines (Lemmas 21-25). On the decidable side, $r = 0$ (symmetric VASS, Kaminski and Lasota, MFCS 2025) is decidable, integer-semantics data VASS reachability (Guttenberg, Kaminski, and Lasota 2026) is decidable, and coverability is decidable.

## Sources

- [Shuffles of Data Words and Reachability of Data VASS (arXiv:2612.20758)](https://arxiv.org/abs/2612.20758)
