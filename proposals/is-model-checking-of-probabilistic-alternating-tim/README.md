# Is model checking of probabilistic alternating-time temporal logic (PATL) decidable on concurrent stochastic games?

## Question

A finite concurrent stochastic game has players $1,\dots,k$, finitely many states labelled by atomic propositions, finitely many actions per player and state, and rational transition probabilities $\delta(s,\vec a,s')$ for every joint action profile $\vec a$. PATL state formulas are built from atoms with $\neg$, $\wedge$ and $\langle\!\langle C\rangle\!\rangle_{\bowtie q}\psi$, where $C$ is a coalition, ${\bowtie}\in\{<,\le,>,\ge\}$, $q\in\mathbb{Q}\cap[0,1]$ and $\psi$ is $\mathsf X\varphi$, $\varphi_1\mathbin{\mathsf U}\varphi_2$ or $\mathsf G\varphi$. The formula $\langle\!\langle C\rangle\!\rangle_{\bowtie q}\psi$ holds at $s$ if the coalition $C$, playing as one player with a randomised history-dependent strategy over its joint action profiles, can ensure against every strategy of the other players that the probability of $\psi$ from $s$ is $\bowtie q$. Is it decidable, given a game, a state $s_0$ and a PATL formula $\varphi$, whether $s_0\models\varphi$?

## Known

Asadi, Brice and Henzinger (arXiv:2611.39856v1, Nov 2026, Sec. 1.2) say that their threshold problem "is one of the problems that must be resolved to prove the decidability of model-checking for the Probabilistic ATL logic on concurrent games [Chen, Forejt, Kwiatkowska, Parker and Simaitis, TACAS 2012], and of its extension Individually Randomised ATL [Brice, Henzinger, Montaseri, Shafiee and Thejaswini, CAV 2026], a currently open question to which this paper contributes." They decide the strict threshold problem ($\exists\sigma_C\forall\sigma_{\bar C}$: probability $>q$) for absorbing games (in P) and for negative recursive games (in $\exists\mathbb R$, square-root-sum hard), via hyperoptimal strategies. The difficulty on concurrent games is that optimal strategies need not exist (Big Match, Purgatory), so values alone do not settle strict thresholds. In PATL a coalition randomises jointly; IRATL, where each member randomises privately, is the extension studied by Brice et al. arXiv and web searches in December 2026 found no decidability result. The nearest site entry, CS-D-VER-0042, concerns Nash equilibria in concurrent reachability games.

## Sources

- [Beyond Optimality: Hyperoptimal Strategies in Concurrent Games](https://arxiv.org/abs/2611.39856)
