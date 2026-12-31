# Bid Monotonicity (MID <= 1) for Vickrey-Nearest Core-Selecting Auctions

## Question

Consider a combinatorial auction with single-minded (or general combinatorial) bidders using a Vickrey-nearest core-selecting payment rule: given bids $b$, an efficient allocation is chosen, and the payment vector $p(b)$ is the $\ell_2$-projection of the VCG payment vector onto the core polytope (equivalently, minimizing $\|p - p^{\mathrm{VCG}}\|_2^2$ subject to buyer-submodular/core constraints and individual rationality).

Fix all other bidders' bids $b_{-i}$ and let a winning bidder $i$ increase their bid from $b_i$ to $b_i' > b_i$ (remaining a winner under the efficient allocation). Does the resulting Vickrey-nearest core payment satisfy the 1-Lipschitz upper bound $\mathrm{MID} \le 1$, meaning that the buyer's payment increases by at most the increase in bid, i.e. $p_i(b_i', b_{-i}) - p_i(b_i, b_{-i}) \le b_i' - b_i$?

## Known

From the source abstract (arXiv:1209.2131):

> "Recent spectrum auctions in the United Kingdom, and some proposals for future auctions of spectrum in the United States, are based on preliminary price discovery rounds, followed by calculation of final prices for the winning buyers."


- Abhishek and Hajek (`arXiv:1209.2131v1`, September 2012) proposed this conjecture ($\mathrm{MID} \le 1$) and observed that if true, no winning bidder ever gains by raising their bid above true value solely to lower marginal payment or manipulate the core constraint slope faster than a first-price auction.
- The companion *lower bound* conjecture (non-decreasingness, $p_i(b_i', b_{-i}) \ge p_i(b_i, b_{-i})$) was **refuted** by Bosshard, Wang, and Seuken (IJCAI 2018; `arXiv:2206.03857` and corrigendum): in their corrected counterexample, when bidder 3 raises their bid from $4$ to $5$, their payment *decreases* from $37/12$ to $36/12$.
- Fritsch et al. (`arXiv:2204.11708v2`) proved non-decreasingness under restricted regimes (at most 3 winners or under SECC), and Prasad, Balcan, and Sandholm (`arXiv:2505.13680v1`) studied weakest-type core-selecting auctions.
- The upper slope bound $p_i(b_i', b_{-i}) - p_i(b_i, b_{-i}) \le b_i' - b_i$ ($\mathrm{MID} \le 1$) for general Vickrey-nearest core-selecting combinatorial auctions remains open as of December 2026.

## Sources

- [On the Incentive to Deviate in Core Selecting Combinatorial Auctions (Vineet Abhishek and Bruce Hajek, arXiv:1209.2131v1, September 2012)](https://arxiv.org/abs/1209.2131)
- [Non-monotonicity in Vickrey-nearest core-selecting combinatorial auctions (Vitor Bosshard, Yichuan Wang, and Sven Seuken, IJCAI 2018; arXiv:2206.03857)](https://arxiv.org/abs/2206.03857)
