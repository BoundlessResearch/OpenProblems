# Energy Conditions over Totally Ordered Groups for Bi-Positional Winning Conditions

## Question

Let $C$ be a non-empty finite set of edge colors. A winning condition $W \subseteq C^\omega$ is **prefix-independent** if $uv \in W \iff v \in W$ for all $u \in C^*$ and $v \in C^\omega$, and **bi-positional over finite arenas** if both players have positional optimal strategies in every finite turn-based game arena with winning condition $W$.

Given a totally ordered (bi-ordered) group $(G, +, \le)$—a group equipped with a total order invariant under both left and right translations—and a color valuation $\mathrm{val} : C \to G$, the associated **energy condition** consists of all infinite color sequences whose partial-sum sequence contains an infinite strictly decreasing subsequence. On periodic sequences $w^\omega$ ($w \in C^+$), this holds if and only if $\mathrm{val}(w) < 0$.

**Open Problem (Kozachinskiy, CSL 2024, Conjecture 1):** Does every prefix-independent winning condition $W \subseteq C^\omega$ that is bi-positional over finite arenas coincide on periodic sequences with some energy condition over a totally ordered group?

By Proposition 7 and Theorem 8 of Kozachinskiy (2024), this is equivalent to **Conjecture 9**: for every non-empty finite set $C$ and every language $P \subseteq C^+$ such that both $P$ and $C^+ \setminus P$ are closed under concatenation and cyclic shifts, do there exist a totally ordered group $(G, +, \le)$ and a valuation $\mathrm{val} : C \to G$ such that
$$P = \{ w \in C^+ : \mathrm{val}(w) < 0 \}?$$

## Known

- **Refutation of Kopczyński's finite-union conjecture:** Kozachinskiy (CSL 2024) introduced energy conditions over totally ordered groups to prove that every such condition is prefix-independent and bi-positional over finite arenas, and exhibited two energy conditions over totally ordered groups whose union is not half-positional, refuting Kopczyński's (ICALP 2006) conjecture over finite arenas.
- **Combinatorial characterization on periodic sequences:** By Proposition 7 of Kozachinskiy (2024), a subset $P \subseteq C^+$ equals the set of winning periods $\mathrm{per}(W)$ of a prefix-independent bi-positional winning condition $W$ over finite arenas if and only if both $P$ and $C^+ \setminus P$ are closed under concatenation and cyclic shifts.
- **Reduction to free groups:** Section 6 of Kozachinskiy (2024) reduces Conjecture 9 to a question on invariant sub-semigroups of free groups (whether every suitable partition of non-empty words extends to a bi-ordering of a quotient of the free group on $C$).
- **Lean 4 formalization:** Formalized constructively in `SE1131.lean` via the equivalent Conjecture 9 statement (`se1131_energy_conditions_totally_ordered_groups`) with zero external axioms and verified on AXLE (`lean-4.36.0`).

In the primary source ([arXiv:2205.04508](https://arxiv.org/abs/2205.04508)), the authors state verbatim: "Kopczyński (ICALP 2006) conjectured that prefix-independent half-positional winning conditions are closed under finite unions."

## Sources

- Alexander Kozachinskiy, *Energy Games over Totally Ordered Groups*, 32nd EACSL Annual Conference on Computer Science Logic (CSL 2024), LIPIcs Vol. 288, Article 34, pp. 34:1–34:18, [`LIPIcs.CSL.2024.34`](https://drops.dagstuhl.de/storage/00lipics/lipics-vol288-csl2024/LIPIcs.CSL.2024.34/LIPIcs.CSL.2024.34.pdf) (Abstract, p. 34:1; Conjecture 1, p. 34:3; Proposition 7 & Conjecture 9, pp. 34:13–34:15; also [`arXiv:2205.04508`](https://arxiv.org/abs/2205.04508)).
- Eryk Kopczyński, *Half-Positional Determinacy of Infinite Games*, ICALP 2006, LNCS 4052, pp. 336–347, [`doi:10.1007/11787006_29`](https://doi.org/10.1007/11787006_29).
