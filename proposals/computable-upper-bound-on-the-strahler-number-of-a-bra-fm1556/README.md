# Computable Upper Bound on the Strahler Number of a Branching Vector Addition System with States

## Question

Determine whether there exists a computable function $U$ mapping every finite-dimensional BVASS $\mathcal{B} = (Q, \Delta)$ to a natural number $U(\mathcal{B}) \in \mathbb{N}$ such that every reachable configuration in $\mathrm{Reach}(\mathcal{B})$ is reached by a run of $\mathcal{B}$ whose Strahler number is at most $U(\mathcal{B})$ (i.e., $s(\mathcal{B}) \le U(\mathcal{B})$), or prove that no such computable upper bound exists.

## Known

A $d$-dimensional **Branching Vector Addition System with States** ($d$-BVASS) is a pair $\mathcal{B} = (Q, \Delta)$ where $Q$ is a finite set of control states and $\Delta \subseteq Q^{*} \times \mathbb{Z}^{d} \times Q$ is a finite set of transition rules. Configurations are pairs $q(\mathbf{x}) \in Q \times \mathbb{N}^{d}$. Runs of $\mathcal{B}$ are finite rooted ordered trees $\alpha = q(\mathbf{x})\langle \alpha_{1}, \dots, \alpha_{k} \rangle$ labelled by $Q \times \mathbb{N}^{d}$ such that each child $\alpha_{i}$ is a run with target $p_{i}(\mathbf{x}_{i})$ and $(p_{1} \cdots p_{k}, \mathbf{x} - \sum_{i=1}^{k} \mathbf{x}_{i}, q) \in \Delta$. The **Strahler number** $\mathrm{sn}(\alpha)$ of a rooted tree $\alpha$ is defined recursively by $\mathrm{sn}(\alpha) = 0$ if $\alpha$ is a leaf, and otherwise, setting $s = \max_{1 \le i \le k} \mathrm{sn}(\alpha_{i})$, $\mathrm{sn}(\alpha) = s + 1$ if $s$ occurs at least twice among $\mathrm{sn}(\alpha_{1}), \dots, \mathrm{sn}(\alpha_{k})$ and $\mathrm{sn}(\alpha) = s$ otherwise.

In `arXiv:2609.15869v1`, Biziere, Leroux, and Sutre introduce a well-quasi-order $\trianglelefteq$ on $\mathrm{Runs}(\mathcal{B})$ satisfying an amalgamation property (Lemma 3.4) and deduce Corollary 4.4: for every BVASS $\mathcal{B}$, there exists a finite minimal integer $s(\mathcal{B}) \in \mathbb{N}$ -- called the **Strahler number of $\mathcal{B}$** -- such that every reachable configuration $q(\mathbf{x}) \in \mathrm{Reach}(\mathcal{B})$ is reachable by a run $\alpha$ with $\mathrm{sn}(\alpha) \le s(\mathcal{B})$. Using a compilation into VASS with nested zero tests ($\mathcal{Z}_{s}$), Section 6 proves that the **Strahler-Bounded Reachability** problem (given $\mathcal{B}$, $q(\mathbf{x})$, and $s \in \mathbb{N}$, decide whether $q(\mathbf{x})$ is reachable by a run of Strahler number at most $s$) is decidable. Proposition 6.3 proves by reduction from VASS reachability-set inclusion that computing the exact value $s(\mathcal{B})$ (or even deciding $s(\mathcal{B}) \le s$) is undecidable. However, whether there exists a computable upper bound $U(\mathcal{B}) \ge s(\mathcal{B})$ remains open, and a positive answer would immediately resolve the long-standing decidability problem for general BVASS reachability.

Primary source open-problem quote: > "Observe that the existence of a computable upper bound on the Strahler number of a BVASS would imply decidability of the reachability problem for BVASS. It is still open whether such a bound exists."

## Sources

- [Bridging the Gap Between Plain VASS and Branching VASS (arXiv:2609.15869)](https://arxiv.org/abs/2609.15869)
