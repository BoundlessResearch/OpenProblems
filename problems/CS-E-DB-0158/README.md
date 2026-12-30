# Polynomial Unique Characterisability of Path-Shaped Propositional LTL-Until Queries

## Question

Over a finite signature $\sigma$ of atomic propositions, a $\sigma$-data instance is a finite sequence $\mathcal{D} = (\delta_0, \dots, \delta_n)$ of subsets $\delta_i \subseteq \sigma$ (identified with $\delta_0, \dots, \delta_n, \emptyset, \emptyset, \dots$), and $\mathcal{Q}_p^\sigma[\mathbf{U}]$ is the class of path-shaped conjunctive $\mathrm{LTL}$-until queries of the form
$$q = \rho_0 \land \bigl(\lambda_1 \mathbf{U} (\rho_1 \land (\lambda_2 \mathbf{U} (\dots (\lambda_k \mathbf{U} \rho_k) \dots )))\bigr),$$
where each $\rho_i$ is a conjunction of atoms in $\sigma$ and each $\lambda_i$ is either a conjunction of atoms or $\bot$ (giving $\bigcirc$ via $\bot \mathbf{U} \psi$). An example set $E = (E^+, E^-)$ *uniquely characterises* $q$ within $\mathcal{Q}_p^\sigma[\mathbf{U}]$ if $q$ fits $E$ ($\mathcal{D}^+, 0 \models q$ for all $\mathcal{D}^+ \in E^+$ and $\mathcal{D}^-, 0 \not\models q$ for all $\mathcal{D}^- \in E^-$) and every $q' \in \mathcal{Q}_p^\sigma[\mathbf{U}]$ fitting $E$ is semantically equivalent to $q$.

**Open Problem (`arXiv:2205.01651v1`, Section 1 and Section 6):** For every finite signature $\sigma$, is every query $q \in \mathcal{Q}_p^\sigma[\mathbf{U}]$ uniquely characterisable within $\mathcal{Q}_p^\sigma[\mathbf{U}]$ by an example set $E = (E^+, E^-)$ of size polynomial in $|q|$?

## Known

- Fortin et al. (`arXiv:2205.01651v1`, KR 2022) proved that all $\mathcal{Q}_p^\sigma[\mathbf{U}]$-queries are *exponentially* characterisable within $\mathcal{Q}_p^\sigma[\mathbf{U}]$ (by showing that any inequivalent $q, q' \in \mathcal{Q}_p^\sigma[\mathbf{U}]$ can be separated by a data instance of length $O((\min\{\mathrm{dep}(q), \mathrm{dep}(q')\})^2)$).
- Moreover, the subclass $\mathcal{Q}_{p,\mathrm{peerless}}^\sigma[\mathbf{U}]$ of queries in which $\lambda_i$ and $\rho_i$ are $\subseteq$-incomparable (or $\lambda_i = \bot$) for every $i$ is polynomially characterisable within $\mathcal{Q}_p^\sigma[\mathbf{U}]$.
- In contrast, dropping the fixed-signature assumption breaks even finite unique characterisability (e.g., $\bot \mathbf{U} A$ cannot be separated from $C \mathbf{U} A$ for fresh $C$), and combining temporal until with description logic constructors ($\mathcal{E}\mathcal{L}$ or $\mathcal{E}\mathcal{L}\mathcal{I}$) can cause exponential lower bounds in the 2D setting; whether full propositional $\mathcal{Q}_p^\sigma[\mathbf{U}]$ admits polynomial-size unique characterisations remains open.

In the primary source ([arXiv:2205.01651](https://arxiv.org/abs/2205.01651)), the authors state verbatim: "We aim to determine which temporal instance queries can be uniquely characterised by a (polynomial-size) set of positive and negative temporal data examples."

## Sources

- Marie Fortin, Boris Konev, Vladislav Ryzhikov, Yury Savateev, Frank Wolter, and Michael Zakharyaschev, "Unique Characterisability and Learnability of Temporal Instance Queries", [arXiv:2205.01651v1](https://arxiv.org/abs/2205.01651), May 2022 (KR 2022), Sections 1, 2, 4, and 6.
- Jean Christoph Jung, Vladislav Ryzhikov, Frank Wolter, and Michael Zakharyaschev, "Temporalising Unique Characterisability and Learnability of Ontology-Mediated Queries", [arXiv:2306.07662v3](https://arxiv.org/abs/2306.07662), Jul 2024 (KR 2024).
