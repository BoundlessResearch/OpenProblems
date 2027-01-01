# Tight Competitive Ratio Bounds for Multi-Model Online Replica Placement Over Revocable GPU Leases With Contract-Dependent Loading Costs and Partial Reclaim Notice

## Question

Consider a networked serving platform operating across $S$ geo-distributed sites and hosting $K$ distinct LLM models $m \in \{1, \dots, K\}$ with weight footprints $W_m$. At each discrete time step $t \in \{1, \dots, T\}$, requests for model $m$ arrive with site-dependent network latency budgets $\tau_{t, m}$ and on-demand fallback unit cost $f_{t, m}$. Each site $s \in \{1, \dots, S\}$ offers revocable GPU lease contracts $c \in \mathcal{C}_s$ characterized by:
- hourly lease price $p_{s, c} > 0$,
- guaranteed non-reclaim window $g_{s, c} \ge 0$,
- reclaim notice lead time $\nu_{s, c} \ge 0$, and
- contract- and site-dependent replica loading cost $L_{m, s, c} > 0$ (capturing WAN model-weight transfer plus cold-start initialization).

An adversarial lender (either oblivious or adaptive to the borrower's placements) selects reclaim times $r_{s, c} \ge t_{\mathrm{start}} + g_{s, c}$ and notifies the platform at time $r_{s, c} - \nu_{s, c}$. Let $\mathrm{ALG}(\sigma, \mathcal{L})$ denote the total serving cost (lease fees + loading costs + on-demand fallback) of an online multi-model placement and routing algorithm, and let $\mathrm{OPT}_{\mathrm{rob}}(\sigma)$ denote the lender-robust offline optimum.

**Open Questions:**
1. **Tight Competitive Ratio With Contract-Dependent Loading Costs Across $K$ Models:** When loading costs $L_{m, s, c}$ depend jointly on the model $m$, site $s$, and contract $c$ (violating the contract-independent assumption of arXiv:2612.32187) and sites share bounded GPU slots, determine whether a $\mathrm{polylog}(S, K)$ competitive ratio against oblivious lenders remains achievable, or prove a polynomial lower bound $\Omega(\min(S, K)^\alpha)$ for some $\alpha > 0$.
2. **Exact Notice-Threshold Phase Transition on Multi-Site Networks Without Guaranteed Windows:** Generalizing the single-site notice threshold of arXiv:2612.32187 to $S \ge 2$ coupled sites with zero guaranteed windows ($g_{s, c} = 0$) and heterogeneous WAN migration delays $d(s, s')$, characterize the exact minimum reclaim notice vector $\boldsymbol{\nu}^*$ required to recover the optimal non-revocable competitive ratio, and determine the tight randomized competitive ratio when $\nu_{s, c} < \nu_{s, c}^*$.

## Known

Geo-distributed LLM serving platforms increasingly lease spot/revocable GPU capacity across multiple network sites to host model replicas and route latency-constrained inference requests, falling back to expensive on-demand endpoints when leased replicas are reclaimed. In *Sublet* (arXiv:2612.32187), Feng et al. model revocable multi-site leasing where lenders may adversarially reclaim GPUs after a guaranteed window with a reclaim notice period $\nu$. They prove that counting on leases only inside guaranteed windows reduces revocable to non-revocable leasing at a tight factor $\max(2, \text{revocation exposure})$, that public reclaim information cuts the competitive ratio against oblivious lenders for a *single* language model from linear to logarithmic in the site count $S$, and that *Sublet* achieves a polylogarithmic competitive ratio on the multi-site core under **contract-independent loading costs** and honored guaranteed windows.

Two central theoretical barriers remain open beyond arXiv:2612.32187: (i) extending the multi-site competitive analysis from contract-independent loading costs and single-model public-reclaim regimes to **heterogeneous multi-model replica placement** with contract- and network-link-dependent model-loading costs $L_{m, s, c}$ (reflecting cross-site WAN weight transfer latency and tensor-parallel bandwidth), and (ii) closing the gap between oblivious and adaptive adversarial lenders when reclaim notice $\nu$ is partial/uncertain or guaranteed windows are absent across multiple coupled sites.

## Sources

- [Sublet: Online LLM Replica Placement over Revocable GPU Leases (arXiv:2612.32187)](https://arxiv.org/abs/2612.32187)
