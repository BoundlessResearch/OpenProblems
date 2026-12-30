# Optimal Dynamic Pricing for Gross-Substitutes Combinatorial Markets

## Question

Consider a combinatorial market with a finite set $M$ of $m$ indivisible items and $n$ buyers. Each buyer $i \in \{1, \dots, n\}$ has a normalized, monotone valuation $v_i : 2^M \to \mathbb{R}_{\ge 0}$ ($v_i(\emptyset) = 0$, and $S \subseteq T \implies v_i(S) \le v_i(T)$). Given nonnegative item prices $\mathbf{p} \in \mathbb{R}_{\ge 0}^M$, buyer $i$'s quasi-linear utility for bundle $S \subseteq M$ is $u_i(S, \mathbf{p}) = v_i(S) - \sum_{x \in S} p_x$, and its demand correspondence is $D_{\mathbf{p}}(v_i) = \arg\max_{S \subseteq M} u_i(S, \mathbf{p})$.

In the dynamic pricing model, buyers arrive sequentially in an arbitrary, unknown order. Before each arrival, a central seller posts anonymous nonnegative prices $\mathbf{p}$ on the still-available items $R \subseteq M$, depending only on $R$ and the set of remaining buyers; the arriving buyer then purchases any utility-maximizing bundle $S \in D_{\mathbf{p}}(v_i|_R)$ (breaking ties adversarially). A market admits an **optimal dynamic pricing** if there exists an adaptive pricing strategy guaranteeing total social welfare $\sum_{i=1}^n v_i(S_i)$ equal to the offline optimum $\max_{(A_1, \dots, A_n)} \sum_{i=1}^n v_i(A_i)$ under every arrival order and tie-breaking rule.

A valuation $v$ satisfies Kelso–Crawford **gross substitutes** if for any $\mathbf{p}, \mathbf{q} \in \mathbb{R}_{\ge 0}^M$ with $\mathbf{p} \le \mathbf{q}$ pointwise and any $A \in D_{\mathbf{p}}(v)$, there exists $B \in D_{\mathbf{q}}(v)$ such that $A \cap \{x \in M : p_x = q_x\} \subseteq B$. Berger, Eden, and Feldman (`arXiv:2002.06863v3`, Section 1, "Open problems.") ask:

> **Does every combinatorial market with gross-substitutes buyer valuations admit an optimal dynamic pricing?**

## Known

- **Unit-demand and unique-optimum gross substitutes:** Cohen-Addad, Eden, Feldman, and Fiat (EC 2016) proved that every unit-demand market admits an optimal dynamic pricing, and every gross-substitutes market with a unique welfare-maximizing allocation admits one. They also showed that coverage (hence submodular) markets need not admit optimal dynamic prices even when Walrasian equilibria exist with a unique optimum.
- **Multi-demand buyers ($n \le 3$) and maximal domain:** Berger, Eden, and Feldman (`arXiv:2002.06863v3`, WINE 2020) proved that every market with up to $n = 3$ multi-demand buyers ($k_i$-demand valuations) admits polynomial-time optimal dynamic pricing, proved a maximal-domain converse showing that beyond gross substitutes one can add unit-demand buyers to destroy optimal dynamic pricing, and exhibited a $4$-buyer budget-additive instance that admits optimal dynamic pricing despite having no Walrasian equilibrium (establishing incomparability of dynamic pricing and Walrasian equilibria).
- **Bi-demand and tri-demand extensions:** Bérczi, Bérczi-Kovács, and Szögi (`arXiv:2107.05131v3`, SIDMA 2024) solved arbitrary numbers of bi-demand ($k_i \le 2$) buyers; Pashkovich and Xie (`arXiv:2201.12869v1`, 2022) solved up to $n = 4$ multi-demand buyers and arbitrary numbers of tri-demand ($k_i \le 3$) buyers. Bérczi, Codazzi, Golak, and Grigoriev (`arXiv:2301.01529v1`, Oper. Res. 2025) studied envy-free dynamic pricing schemes for unit-demand buyers.
- **General status:** Recent work by Bérczi, Mendoza-Cadena, and Soto (`arXiv:2507.00930v3`, July 2026) confirms that whether arbitrary gross-substitutes (and even general multi-demand or weighted matroid-rank) markets always admit optimal dynamic pricing remains open.

In the primary source ([arXiv:2002.06863](https://arxiv.org/abs/2002.06863)), the authors state verbatim: "However, finding the frontier of markets (i.e., valuation functions) that admit optimal dynamic prices remains an open problem."

## Sources

- Ben Berger, Alon Eden, and Michal Feldman, *On the Power and Limits of Dynamic Pricing in Combinatorial Markets*, WINE 2020, https://arxiv.org/abs/2002.06863
- Kristóf Bérczi, Erika R. Bérczi-Kovács, and Evelin Szögi, *A dual approach for dynamic pricing in multi-demand markets*, SIDMA 2024, https://arxiv.org/abs/2107.05131
- Kanstantsin Pashkovich and Xinyue Xie, *A Two-Step Approach to Optimal Dynamic Pricing in Multi-Demand Combinatorial Markets*, 2022, https://arxiv.org/abs/2201.12869
- Kristóf Bérczi, Laura Codazzi, Julian Golak, and Alexander Grigoriev, *Envy-free dynamic pricing schemes*, Operations Research 2025, https://arxiv.org/abs/2301.01529
