# Expressiveness Equivalence Between Immediate-Observation and General Mediated Population Protocols

## Question

A *mediated population protocol* (MPP), introduced by Michail, Chatzigiannakis, and Spirakis (2011), equips a standard finite-state population protocol $(Q, \Sigma, S, s_0, \mathrm{in}, \mathrm{out}, \delta)$ with an edge state from a finite set $S$ for every ordered pair of interacting agents $(i, j)$ (recording $C_{i,j}$ and $C_{j,i}$ in the pairwise configuration matrix). General MPPs allow arbitrary two-way transitions $(p, s, q, r) \to_\delta (p', s', q', r')$ updating both participants and both directed edge states.

An *immediate observation mediated population protocol* (IOMPP), defined by Prehn and Rotter (`arXiv:1908.08637v1`, EXPRESS/SOS 2019), restricts every transition $(p, s, q, r) \to_\delta (p', s', q', r')$ to be one-way on the initiator side: $p' = p$ and $s' = s$, while the observer reads $(p, s, q, r)$ and may update $q'$ and its own edge entry $r'$.

Prehn and Rotter (`arXiv:1908.08637v1`, Abstract, Section 4.4 Conjecture 1, and Section 5) ask:
Does the IOMPP model compute the exact same class of symmetric predicates as the full two-way MPP model (in particular via Simulation 2)?

## Known

- **Standard PP vs. IO-PP collapse**: Without edge memory, ordinary population protocols compute all semilinear predicates, whereas immediate-observation population protocols (IO-PP) strictly collapse to threshold-counting predicates $\mathsf{COUNT}^*$ (Angluin et al., 2007).
- **Power of general MPPs**: Adding pairwise edge memory raises computational power from semilinear predicates to all symmetric predicates decidable in $\mathrm{NSPACE}(n^2)$ (Michail et al., 2011).
- **IOMPP contains PP**: Prehn and Rotter (`arXiv:1908.08637v1`, Theorem 1 & Corollary 1) proved that IOMPP can simulate every standard population protocol via a lock/unlock edge-handshake simulation (Simulation 1), hence IOMPP computes all semilinear predicates and strictly exceeds IO-PP.
- **Status through December 2026**: Prehn and Rotter also gave Simulation 2 lifting general MPPs to IOMPPs, leaving full expressiveness equivalence ($\mathrm{IOMPP} = \mathrm{MPP}$) as Conjecture 1. Literature searches on arXiv (queries `ti:"Immediate Observation" AND all:"Population Protocols"` and `all:"Mediated Population Protocols" AND (all:"immediate observation" OR all:IOMPP OR all:Prehn)`) and web searches through December 2026 show subsequent immediate-observation verification papers (e.g., Esparza, Raskin, Weil-Kennedy, `arXiv:2001.09966v3`, `arXiv:2007.09189v3`) focus on immediate-observation Petri nets/population protocols without edge memory; whether $\mathrm{IOMPP} = \mathrm{MPP}$ remains open.

## Sources

- Tobias Prehn and Myron Rotter, *Immediate Observation in Mediated Population Protocols*, EXPRESS/SOS 2019, *EPTCS* 300 (2019), pp. 102–113, [`arXiv:1908.08637v1`](https://arxiv.org/abs/1908.08637) (Abstract, Section 4.4 Conjecture 1, Section 5).
- Othon Michail, Ioannis Chatzigiannakis, and Paul G. Spirakis, *Mediated population protocols*, *Theoretical Computer Science* 412(22), 2011, 2434–2450.
- Javier Esparza, Pierre Ganty, Rupak Majumdar, and Chana Weil-Kennedy, *Verification of Immediate Observation Population Protocols*, CONCUR 2018, [`arXiv:1807.06071v2`](https://arxiv.org/abs/1807.06071).
