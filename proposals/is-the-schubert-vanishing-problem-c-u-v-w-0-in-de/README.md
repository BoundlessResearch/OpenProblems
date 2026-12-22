# Is the Schubert vanishing problem ($c_{u,v}^w = 0$) in deterministic polynomial time?

## Question

Let $\mathfrak{S}_w \in \mathbb{Z}[x_1, \dots, x_n]$ be the type-$A$ Schubert polynomials, defined recursively from the top staircase monomial $\mathfrak{S}_{w_0} = x_1^{n-1} x_2^{n-2} \cdots x_{n-1}$ by divided-difference recursion $\mathfrak{S}_{w s_i} = \partial_i \mathfrak{S}_w$, where $\partial_i f = (f - s_i f)/(x_i - x_{i+1})$, whenever $w(i) > w(i+1)$. The Schubert structure constants $c_{u,v}^w \in \mathbb{Z}_{\ge 0}$ are the expansion coefficients in $\mathfrak{S}_u \cdot \mathfrak{S}_v = \sum_{w \in S_\infty} c_{u,v}^w\,\mathfrak{S}_w$ in the polynomial ring (equivalently $\sum_{w \in S_{2n}}$ for $u, v \in S_n$; note that restricting to $w \in S_n$ corresponds to the cohomology/coinvariant ring $H^*(\mathsf{Fl}_n) \cong \mathbb{Z}[x_1, \dots, x_n]/\langle e_1, \dots, e_n \rangle$).

Given permutations $u, v, w \in S_n$ encoded in one-line notation, the type-$A$ triple-product Schubert vanishing problem asks whether $c_{u,v}^w = 0$. (Pak and Robichaux also consider the generalization to $k$-fold products $c(u_1, \dots, u_k)$ across all classical types $Y \in \{A, B, C, D\}$.) Does the Schubert vanishing decision problem belong to deterministic polynomial time $\mathsf{P}$?

## Known

Igor Pak and Colleen Robichaux ("Vanishing of Schubert coefficients in probabilistic polynomial time", arXiv:2509.16467, v1 September 2025, v2 December 3, 2026; FPSAC 2026, SLC 52, Theorem 1.1 / eq. `(∗∗)`) prove unconditionally that $\mathsf{SchubertVanishing}(Y) \in \mathsf{coRP}$ ($\subseteq \mathsf{BPP} \cap \mathsf{coNP}$) for all classical types $Y \in \{A, B, C, D\}$ and $k$-fold products $c(u_1, \dots, u_k)$ (in $O(n^{4.5+\delta}\log(1/\varepsilon))$ arithmetic operations), refining their earlier $\mathsf{coAM}$ / $\mathsf{AM} \cap \mathsf{coAM}$ results under GRH. Membership in deterministic $\mathsf{P}$ follows under standard derandomization ($\mathsf{P} = \mathsf{RP} = \mathsf{coRP} = \mathsf{BPP}$ via Impagliazzo–Wigderson 1997), and at the end of Section 1.3 of **v2** (immediately before Section 2, Preliminaries), Pak and Robichaux write verbatim: *"It remains open whether our approach can be used to show that Schubert vanishing is in P."*

Earlier vanishing results include polynomial-time vanishing for Littlewood–Richardson coefficients (Knutson–Tao, De Loera–McAllister, Mulmuley–Narayanan–Sohoni), Purbhoo (2006), and Belkale / Knutson–Tao (surveyed in arXiv:2509.16467 §§1.2–1.3), while Adve, Robichaux, and Yong (*Comput. Complexity* 28(2), 2019, *"Vanishing of Littlewood–Richardson polynomials is in P"*) proved strongly polynomial-time vanishing for equivariant Littlewood–Richardson polynomials $C^\nu_{\lambda,\mu}$ (arXiv:1708.04228) and posed Questions 4.2–4.3 on 2-step flags and $\mathsf{NP}$-hardness of $\mathsf{SchubertVanishing}(A)$.

**December 2026 unrefereed preprint note**: On December 15, 2026, Oliver Pechenik deposited `hexagon:2612.02413v1` (*"Deterministic polynomial-time vanishing for Schubert structure constants"*), claiming an unconditional deterministic polynomial bit-time algorithm for type-$A$ complete flags. Because that note is unrefereed, not formalized in Lean, and explicitly tagged *"Primarily AI-generated text / Human understanding: no parts"* (with the depositor stating he did not verify or understand the proofs), the problem remains `open`. Distinct from and cross-referenced with site entry CS-F-ALGC-0050 (Stanley's Problem 11: whether $c_{u,v}^w \in \#\mathsf{P}$).

## Sources

- [Vanishing of Schubert coefficients in probabilistic polynomial time (arXiv:2509.16467)](https://arxiv.org/abs/2509.16467)
- [Adve, Robichaux & Yong, Comput. Complexity 28(2), 2019 (arXiv:1708.04228)](https://arxiv.org/abs/1708.04228)
- [Pechenik, unrefereed AI-generated note hexagon:2612.02413v1 (15 Dec 2026)](https://hexagonmath.org/2612.02413v1)
