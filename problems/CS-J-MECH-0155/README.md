# Is there an FPTAS for earning-restricted chore equilibria with unequal earning requirements?

## Question

For divisible chores let $d_{ij}>0$ be additive unit disutilities, $e_i>0$ required earnings and $c_j>0$ chore payout caps, all binary-encoded rationals, with $\sum_j c_j\ge E=\sum_i e_i$. Given rational $0<\delta<1$, seek positive prices $p_j$ and fractions $x_{ij}\ge0$ such that each earning $\sum_j p_jx_{ij}$ lies in $[(1-\delta)e_i,(1+\delta)e_i]$ and earnings sum to exactly $E$.

Require $\sum_i x_{ij}=\min(1,c_j/p_j)$ for every chore and permit $x_{ij}>0$ only when $d_{ij}/p_j=\min_h d_{ih}/p_h$. Can such an outcome be computed in time polynomial in the binary input length and $1/\delta$?

## Known

Theorem 3 handles equal earnings after rescaling. Remark 2 explains why a direct extension incurs an iteration bound proportional to $E/\min_i e_i$, potentially exponential in the input length.

The algorithm must resolve relative error even for agents with tiny entitlements while enforcing aggregate payout and individual minimum disutility per dollar exactly. Merely meeting an additive error measured against total earnings would leave those agents unprotected.

## Sources

- [A Polynomial-Time Algorithm for Constant-Factor EFX Allocations of Chores](https://arxiv.org/abs/2611.21387), arXiv:2611.21387 (2026), Definition 2, Remark 2 after Theorem 3 and Section 5.
