# Complexity of Hamiltonian Cycle on Relatively Closest Graphs

## Question

What is the computational complexity of deciding whether a **relatively closest graph (RCG)** in the Euclidean plane has a **Hamiltonian cycle**? In particular, does Hamiltonian Cycle restricted to RCGs belong to deterministic polynomial time ($\mathsf{P}$), or is it $\mathsf{NP}$-hard?

## Known

- Kunz, Fluschnik, Niedermeier, and Renken (*SWAT 2022*, `arXiv:2107.04321`, Section 2) define proximity graphs via empty regions of influence in $\mathbb{R}^2$. For two distinct points $p_1, p_2 \in P$, the closed-lune region for **RCGs** is $R_{\mathrm{RCG}}(p_1, p_2) = \{p_3 \in \mathbb{R}^2 \mid \max\{d(p_1, p_3), d(p_2, p_3)\} \le d(p_1, p_2)\}$, whereas the open-lune region for **relative neighborhood graphs (RNGs)** uses strict inequality ($<$), and **Gabriel graphs (GGs)** use the closed disk with diameter $p_1 p_2$. Thus $E_{\mathrm{RCG}}(P) \subseteq E_{\mathrm{RNG}}(P) \subseteq E_{\mathrm{GG}}(P) \subseteq \mathrm{DT}(P)$, and RCGs are planar and triangle-free ($C_3$-free).
- Kunz et al. (Table 1 and Theorems 2–6) proved that 3-Colorability, Dominating Set, Feedback Vertex Set, Hamiltonian Cycle, and Independent Set are all $\mathsf{NP}$-hard (with $2^{o(n^{1/4})}$ ETH lower bounds) on both RNGs and GGs, and that Dominating Set, Feedback Vertex Set, and Independent Set remain $\mathsf{NP}$-hard on RCGs (all with maximum degree $\Delta \le 4$, except 3-Colorability with $\Delta = 7$).
- On RCGs, 3-Colorability is trivial (every RCG is planar and triangle-free, hence 3-colorable by Grötzsch's theorem), leaving **Hamiltonian Cycle on RCGs** as the lone open problem in Table 1 (Abstract and Section 5).

From the abstract of arXiv:2107.04321: "However, the computational complexity of classic graph problems on proximity graphs mostly remained open."

## Lean statement

Formalized in [TC1147.lean](../../Boundless/Problems/Curated/TC1147.lean) via:

- [`TM`](../../Boundless/Problems/Curated/TC1147.lean#L101-L107), [`run`](../../Boundless/Problems/Curated/TC1147.lean#L110-L117), and [`initTape`](../../Boundless/Problems/Curated/TC1147.lean#L120-L123) for standalone deterministic one-tape Turing machines over binary strings;
- [`BinGraph`](../../Boundless/Problems/Curated/TC1147.lean#L128-L132) and self-delimiting binary encoding [`encodeGraphBin`](../../Boundless/Problems/Curated/TC1147.lean#L217-L218) proved injective in [`encodeGraphBin_injective`](../../Boundless/Problems/Curated/TC1147.lean#L220-L236);
- [`distSq`](../../Boundless/Problems/Curated/TC1147.lean#L241-L242), [`InClosedLune`](../../Boundless/Problems/Curated/TC1147.lean#L246-L247), [`IsRCG`](../../Boundless/Problems/Curated/TC1147.lean#L257-L262), [`InOpenLune`](../../Boundless/Problems/Curated/TC1147.lean#L251-L252), and [`IsRNG`](../../Boundless/Problems/Curated/TC1147.lean#L265-L270) modeling injective planar embeddings under closed-lune (`≤`) RCG and open-lune (`<`) RNG rules (§2);
- [`HasHamiltonianCycle`](../../Boundless/Problems/Curated/TC1147.lean#L275-L280) and [`HamiltonianCycleOnRCGInP`](../../Boundless/Problems/Curated/TC1147.lean#L287-L293) formalizing promise polynomial-time decidability on `IsRCG` graphs.
- Sanity theorems verify that $[(0,0), (5,0), (3,4)]$ yields only edge $\{1, 2\}$ under closed-lune `RCG` ([`pts3_rcg_edges`](../../Boundless/Problems/Curated/TC1147.lean#L372-L380), [`edge12Graph_isRCG`](../../Boundless/Problems/Curated/TC1147.lean#L383-L384), [`edge12Graph_not_hamiltonian`](../../Boundless/Problems/Curated/TC1147.lean#L397-L409)) whereas open-lune `RNG` yields $K_3$ ([`k3Graph_isRNG`](../../Boundless/Problems/Curated/TC1147.lean#L387-L394)), and that $[(0,0), (2,0), (0,1), (2,1)]$ induces $C_4$ as an `RCG` with an explicit Hamiltonian cycle ([`c4Graph_isRCG`](../../Boundless/Problems/Curated/TC1147.lean#L448-L455), [`c4Graph_hasHamiltonianCycle`](../../Boundless/Problems/Curated/TC1147.lean#L466-L470)).

## Sources

- Pascal Kunz, Till Fluschnik, Rolf Niedermeier, and Malte Renken, *Most Classic Problems Remain NP-hard on Relative Neighborhood Graphs and their Relatives*, SWAT 2022, [arXiv:2107.04321](https://arxiv.org/abs/2107.04321) (Abstract, Section 1 Table 1, Section 2, and Section 5).
