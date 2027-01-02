# Removing the Logarithmic Factor in Ex-Post Monotone Adversarial Multi-Armed Bandits

## Question

Does there exist an ex-post monotone policy $\pi$ for adversarial multi-armed bandits with worst-case regret $\operatorname{Reg}_{T}(\pi) = O(\min\{T, \sqrt{kT}\})$, completely removing the $\sqrt{\log(2k)}$ factor of `MonoFTRL` and matching the minimax rate of unconstrained adversarial bandits, or does ex-post monotonicity force an unavoidable super-$\sqrt{kT}$ regret penalty?

## Known

Consider an oblivious adversarial multi-armed bandit with $k \ge 2$ arms and time horizon $T \ge 1$. Before interaction starts, a fixed bid profile $b = (b_{1}, \dots, b_{k}) \in [0, 1]^{k}$ is revealed to the learner, while an oblivious adversary fixes a raw reward table $r = (r_{t,i}) \in [0, 1]^{T \times k}$. In each round $t \in [T]$, a randomized policy $\pi$ selects an arm $I_{t} \sim \pi_{t}(\cdot \mid b, H_{t-1})$ based on $b$ and the observed history $H_{t-1}$, observes only the bandit feedback $r_{t, I_{t}}$, and collects bid-weighted reward $b_{I_{t}} r_{t, I_{t}}$.

Define the expected cumulative raw allocation to arm $i \in [k]$ through round $n \in [T]$ by
$$R_{i,n}(\pi; b, r) = \mathbb{E}_{\pi}\!\left[\sum_{t=1}^{n} r_{t,i}\,\mathbf{1}\{I_{t} = i\}\right].$$
A policy $\pi$ is **ex-post monotone** (Definition 3.5 of `arXiv:2612.32604v1`) if for every arm $i \in [k]$, every raw reward table $r \in [0, 1]^{T \times k}$, and every pair of bid profiles $b, b' \in [0, 1]^{k}$ with $b_{-i} = b'_{-i}$ and $b_{i} \le b'_{i}$,
$$R_{i,T}(\pi; b, r) \le R_{i,T}(\pi; b', r).$$
By Propositions 3.3 and 3.4, ex-post monotonicity is necessary for truthful pay-per-click multi-armed bandit ad auctions and sufficient up to $\epsilon$ welfare loss via the transformation of Babaioff et al. (2015). The worst-case bid-weighted regret of $\pi$ is
$$\operatorname{Reg}_{T}(\pi) = \sup_{b \in [0, 1]^{k},\; r \in [0, 1]^{T \times k}} \left(\max_{i \in [k]} \sum_{t=1}^{T} b_{i} r_{t,i} - \mathbb{E}_{\pi}\!\left[\sum_{t=1}^{T} b_{I_{t}} r_{t, I_{t}}\right]\right).$$

Hu and Simchi-Levi introduce `MonoFTRL` ($\pi^{\dagger}$), which pairs a randomized importance-weighted loss estimator $\widehat{g}_{t,i} = \frac{2 V_{t} b_{i} r_{t,i}}{q_{t,i}}\mathbf{1}\{I_{t} = i\}$ (with independent $V_{t} \sim \operatorname{Unif}[0, 1]$) with a piecewise modified Tsallis regularizer $\phi(v)$ switching behavior at threshold $1/k$. Theorems 5.1 and 5.2 prove that `MonoFTRL` is ex-post monotone over every prefix $n \in [T]$ and satisfies
$$\operatorname{Reg}_{T}(\pi^{\dagger}) \le C \min\!\left\{T,\; \sqrt{k T \log(2k)}\right\}$$
for a universal constant $C > 0$, resolving Slivkins (2011) for adversarial rewards and matching the classical adversarial bandit minimax lower bound $\Omega(\min\{T, \sqrt{kT}\})$ (Auer et al., 2002b) up to the $\sqrt{\log(2k)}$ factor.

Primary source open-problem quote: > "A natural open question is whether the factor $\sqrt{\log(2k)}$ can be removed while preserving ex-post monotonicity, thereby matching the minimax regret rate of classical adversarial bandits."

## Sources

- [Optimal Ex-Post Monotone Allocation in Adversarial Multi-Armed Bandits (arXiv:2612.32604)](https://arxiv.org/abs/2612.32604)
