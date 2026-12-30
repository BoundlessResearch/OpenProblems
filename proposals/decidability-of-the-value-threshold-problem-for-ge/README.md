# Decidability of the Value-Threshold Problem for Generalized-Reachability Stochastic Games

## Question

Is the value-threshold decision problem for finite turn-based $2\frac{1}{2}$-player simple stochastic games with generalized-reachability objectives decidable? Specifically, given a finite rational stochastic game $G$ with vertex ownership partitioned into Maximizer, Minimizer, and stochastic (`Prob`) vertices, a non-empty list of target state sets $(T_1, \dots, T_m)$, an initial vertex $s_0$, and a rational threshold $q \in \mathbb{Q}$, can a Turing machine decide whether the lower value
$$\mathrm{val}(s_0) = \sup_{\sigma} \inf_{\tau} \sup_{T \in \mathbb{N}} \min_{1 \le i \le m} \mathbb{P}_{s_0, T}^{\sigma, \tau}(\Diamond T_i) \ge q,$$
where $\sigma$ and $\tau$ range over randomized history-dependent behavioral strategies?

## Known

- For single-objective simple stochastic games ($m = 1$), Condon (1992) showed that deterministic memoryless strategies suffice and the threshold problem lies in $\mathsf{NP} \cap \mathsf{coNP}$, while whether it belongs to $\mathsf{P}$ remains a classic open problem.
- For one-player generalized-reachability MDPs ($S_{\bigcirc} = \emptyset$), the problem is $\mathsf{PSPACE}$-hard and solvable in exponential time (Randour, Raskin, and Sankur, 2015). For two-player stochastic games, Brenguier and Forejt (2016) established decidability in the special case of *stopping* stochastic games with $m = 2$ objectives.
- Ashok, Chatterjee, Křetínský, Weininger, and Winkler (*LICS 2020*, `arXiv:1908.05106v2`) proved that the Pareto frontier of achievable probability vectors in arbitrary (not necessarily stopping) generalized-reachability stochastic games of any dimension can be $\varepsilon$-approximated for every $\varepsilon > 0$ via bounded value iteration, while highlighting that the **exact decidability** of generalized-reachability stochastic games remains open even for $m = 2$ (noting also that strategies may require randomization and infinite memory with no positive lower bound on transition probabilities).

From the abstract of arXiv:1908.05106: "Despite a plethora of recent results on the analysis of systems with multiple objectives, the decidability of this basic problem remains open."

## Lean statement

Formalized in [SE955.lean](../../Boundless/Problems/Curated/SE955.lean) via:

- [`TM`](../../Boundless/Problems/Curated/SE955.lean#L107-L113), [`run`](../../Boundless/Problems/Curated/SE955.lean#L117-L124), and [`DecidableLang`](../../Boundless/Problems/Curated/SE955.lean#L134-L137) for standalone deterministic halting Turing machines over binary strings;
- [`Owner`](../../Boundless/Problems/Curated/SE955.lean#L318-L322) and [`GenReachSSG`](../../Boundless/Problems/Curated/SE955.lean#L328-L342) modeling finite stochastic games with `.max` / `.min` / `.prob` vertex ownership, positive action counts `acts s`, outgoing transitions `edges s a`, rational probabilities `probNum s a / probDen s a` summing to $1$ at `.prob` vertices, and non-empty `targets : List (Finset (Fin numStates))`;
- [`encodeGenReachSSGBin`](../../Boundless/Problems/Curated/SE955.lean#L378-L388) providing a complete self-delimiting binary encoding of `(owner, acts, edges, probNum, probDen, targets, thresh)` proved injective in [`encodeGenReachSSGBin_injective`](../../Boundless/Problems/Curated/SE955.lean#L425-L433);
- [`MaxStrategy`](../../Boundless/Problems/Curated/SE955.lean#L442-L445), [`MinStrategy`](../../Boundless/Problems/Curated/SE955.lean#L449-L452), [`stepActionProb`](../../Boundless/Problems/Curated/SE955.lean#L455-L460), [`reachTargetProbFrom`](../../Boundless/Problems/Curated/SE955.lean#L482-L491), [`reachAllProb`](../../Boundless/Problems/Curated/SE955.lean#L555-L557), [`stratValue`](../../Boundless/Problems/Curated/SE955.lean#L607-L609), and [`gameValue`](../../Boundless/Problems/Curated/SE955.lean#L612-L613) formalizing randomized history-dependent behavioral strategies, exact $T$-step cylinder reachability measures, and the lower value (`arXiv:1908.05106v2` §2.1–2.5);
- [`GenReachSSGValueLang`](../../Boundless/Problems/Curated/SE955.lean#L650-L652) and [`DecidableGenReachSSGValue`](../../Boundless/Problems/Curated/SE955.lean#L660-L661) stating decidability of `gameValue G ≥ (thresh : ℝ)`.
- Sanity theorems verify [`twoStateGame_val_eq_one`](../../Boundless/Problems/Curated/SE955.lean#L699-L721) (concrete 2-state game value check) as well as [`randHelpsGame_det_eq_zero`](../../Boundless/Problems/Curated/SE955.lean#L831-L867) and [`randHelpsGame_val_eq_half`](../../Boundless/Problems/Curated/SE955.lean#L871-L929) on the minimal 3-state, 2-target-sink game where every deterministic strategy achieves $0$ while a $50/50$ randomized strategy achieves $1/2$.

## Sources

- Pranav Ashok, Krishnendu Chatterjee, Jan Křetínský, Maximilian Weininger, and Tobias Winkler, *Approximating Values of Generalized-Reachability Stochastic Games*, LICS 2020, [arXiv:1908.05106](https://arxiv.org/abs/1908.05106) (Abstract, Sections 1–2).
