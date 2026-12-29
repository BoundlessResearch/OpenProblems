# Safety-Player Winning Policy Construction in Quantitative Reachability Bidding Games on MDPs

## Question

Let $M = \langle V, V_{\mathsf{c}}, V_{\mathsf{r}}, E, \delta \rangle$ be a finite Markov decision process (MDP) whose vertices are partitioned into control states $V_{\mathsf{c}}$ and random states $V_{\mathsf{r}}$ with rational transition probabilities $\delta : V_{\mathsf{r}} \to \Delta(V)$. In a continuous Richman bidding game with quantitative reachability objective $T \subseteq V$, the Reachability and Safety players begin at vertex $v_0 \in V$ with budgets $B_0 \in \mathbb{Q} \cap [0, 1]$ and $1 - B_0$, respectively. At each control state $v \in V_{\mathsf{c}}$, the players simultaneously submit real-valued bids $b_{\mathsf{R}} \le B'$ and $b_{\mathsf{S}} \le 1 - B'$: the higher bidder moves the token to a successor of $v$ and transfers the bid amount to the opponent (ties awarded to the Reachability player), while at random states $v \in V_{\mathsf{r}}$ nature advances according to $\delta(v)$ without changing budgets.

Given a problem instance $\langle M, v_0, T, B_0, p \rangle$ with rational threshold $p \in \mathbb{Q} \cap [0, 1]$ such that the pair $(B_0, p)$ lies in the interior $\langle \mathsf{s\text{-}val}^*_{v_0} \rangle$ of the safety-winning value-iteration limit set (hence $\Pi_{\mathsf{S}}(B_0, p, v_0, \mathit{Reach}^M(T)) \neq \emptyset$), does there exist an effective algorithm (Turing machine) that constructs a computable winning policy $\tau$ for the Safety player guaranteeing $\sup_{\sigma} \mathbb{P}_{v_0, B_0}^{\sigma, \tau}(\mathit{Reach}^M(T)) \le p$?

## Known

In *Bidding Games on Markov Decision Processes with Quantitative Reachability Objectives* (`arXiv:2412.19609`, AAMAS 2025), Guy Avni, Martin Kurečka, Kaushik Mallik, Petr Novotný, and Suman Sadhukhan establish determinacy via 2-dimensional value iteration ($\mathsf{r\text{-}val}^i_v$ and $\mathsf{s\text{-}val}^i_v$), prove that the limit sets $\mathsf{r\text{-}val}^*_v$ and $\mathsf{s\text{-}val}^*_v$ yield completely separating threshold relations $\mathit{Th}_v = \mathsf{r\text{-}val}^*_v \cap \mathsf{s\text{-}val}^*_v$, and give a doubly exponential (and grid-abstracted EXPTIME) decision procedure whenever $(B_0, p) \notin \mathit{Th}_{v_0}$ (Assumption 1), showing hardness at least that of Simple Stochastic Games.

For the Reachability player, winning in the interior $\langle \mathsf{r\text{-}val}^*_{v_0} \rangle$ occurs already at some finite horizon $i$, allowing effective policy extraction from $\mathsf{r\text{-}val}^i$. In contrast, the Safety player's winning policy in Theorem 5.1 queries exact limit sets $\mathsf{s\text{-}val}^*_w = \bigcap_{i \ge 0} \mathsf{s\text{-}val}^i_w$ and is non-constructive on cyclic MDPs; while acyclic and tree-shaped MDPs are solved in Section 6, effective construction of a winning safety policy on general MDPs remains open: *"Our proof also constructs the winning policy for the reachability player, if one exists; the construction of the safety player's winning policy remains open."* (Section 5; see also Problem 1 in Section 3).

## Lean statement

Formalized in `Statement.lean` as `DriveCurated.Batch213.TC1109.SafetyWinningPolicyConstruction`. Models continuous real-valued budgets $B' \in [0, 1]$, rational MDP transitions `transProb`, general history-dependent policies `Policy M`, exact finite-horizon reachability probabilities `reachProb` (`sup_h P_h ≤ p`) with ties awarded to Reachability, exact 2D safety value iteration `sVal` and its limit interior `InSafetyInterior`, and TM-computable adaptive-precision safety policies `IsValidPolicyTM` compiled into `Policy M` (`toPolicy`), with proved sanity theorems on a sink-safe MDP (`safeSinkInst_valid_and_interior`, `constZeroPolicyTM_valid`, and `constZeroPolicyTM_winning`).

## Sources

- [Bidding Games on Markov Decision Processes with Quantitative Reachability Objectives (Avni, Kurečka, Mallik, Novotný, and Sadhukhan, 2025)](https://arxiv.org/abs/2412.19609)
