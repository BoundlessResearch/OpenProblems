# Optimality of the Fourth-Root Exponent for Complete Minimum Quartet Inconsistency

## Question

Does the complete, unweighted **Minimum Quartet Inconsistency (MQI)** problem admit a deterministic algorithm running in time $2^{o(k^{1/4})} \cdot n^{O(1)}$, where $n \ge 4$ is the number of taxa and $k$ is the allowed number of quartet disagreements? Equivalently, is the $k^{1/4}$ exponent in the $2^{O(k^{1/4})} + n^{O(1)}$ algorithm of Lin (2026) optimal?

## Known

- Given a taxon set $S$ of size $n \ge 4$ and a full quartet system $Q$ assigning a unique resolved quartet topology ($ab \mid cd$, $ac \mid bd$, or $ad \mid bc$) to every 4-element subset $X \in \binom{S}{4}$, complete unweighted MQI asks whether there exists an unrooted binary phylogenetic tree $T$ leaf-labeled bijectively by $S$ that disagrees with $Q$ on at most $k$ four-taxon subsets (`arXiv:2611.01569`, §1).
- Gramm and Niedermeier (*JCSS* 2003) proved fixed-parameter tractability in $O(4^k n + n^4)$ time, improved to $O^*((1+\varepsilon)^k)$ by Chang, Lin, and Rossmanith (*ToCS* 2010), while Alon, Lokshtanov, and Saurabh's chromatic coding (*ICALP* 2009 / Saurabh 2009, 2011) yielded an announced $2^{O(k^{1/4}\log k)} n^{O(1)}$ algorithm.
- Lin (`arXiv:2611.01569v1`, November 2026, Theorem 1.1) removed the $\log k$ factor from the exponent, achieving deterministic time and space $2^{O(k^{1/4})} + n^{O(1)}$ via low-error anchoring, binomial repair-set counting, and size-sensitive dynamic programming.
- Under the Exponential-Time Hypothesis (ETH), Section 5 rules out $2^{o((k+2)^\eta)} n^{O(1)}$ algorithms holding for every $\eta > 0$, but because the reduction degree $d$ is not quantitatively bounded for complete inputs, obtaining a tight $2^{o(k^{1/4})} n^{O(1)}$ ETH lower bound—or improving the algorithm to $2^{o(k^{1/4})} n^{O(1)}$—remains open (Abstract, Section 5, and Section 6).

From the abstract of arXiv:2611.01569: "The optimality of the fourth-root exponent remains open."

## Lean statement

Formalized in [DB956.lean](../../Boundless/Problems/Curated/DB956.lean) via:

- [`TM`](../../Boundless/Problems/Curated/DB956.lean#L99-L105), [`run`](../../Boundless/Problems/Curated/DB956.lean#L108-L115), and [`initTape`](../../Boundless/Problems/Curated/DB956.lean#L118-L121) for standalone deterministic one-tape Turing machines over `{false, true}*`;
- [`QuartetTopo`](../../Boundless/Problems/Curated/DB956.lean#L126-L130) and [`CompleteMQIInstance`](../../Boundless/Problems/Curated/DB956.lean#L134-L138) representing complete unweighted MQI inputs `(n, k, Q)` on `n ≥ 4` taxa assigning a unique topology to every ordered 4-subset $a < b < c < d$;
- [`RootedBinTree`](../../Boundless/Problems/Curated/DB956.lean#L143-L146), [`IsValidTree`](../../Boundless/Problems/Curated/DB956.lean#L155-L156), [`treeDisplaysQuartet`](../../Boundless/Problems/Curated/DB956.lean#L175-L178), [`disagreementCount`](../../Boundless/Problems/Curated/DB956.lean#L181-L193), and [`CompleteMQIYes`](../../Boundless/Problems/Curated/DB956.lean#L197-L198) representing unrooted binary phylogenetic trees on `Fin n` via permanent outgroup `0` paired with a full rooted binary tree whose leaves permute `(List.finRange n).tail` (§2.1);
- [`encodeMQIBin`](../../Boundless/Problems/Curated/DB956.lean#L348-L349) proved injective in [`encodeMQIBin_injective`](../../Boundless/Problems/Curated/DB956.lean#L351-L367);
- [`CompleteMQISubFourthRootTM`](../../Boundless/Problems/Curated/DB956.lean#L379-L389) formalizing existence of a deterministic TM deciding `CompleteMQIYes` in time $c \cdot 2^{g(k)} \cdot (|x| + 1)^d + c$ where $(\varepsilon \cdot g(k))^4 \le k$ eventually for every $\varepsilon \ge 1$ (i.e., $g(k) = o(k^{1/4})$) and rejecting malformed strings in polynomial time.
- Sanity theorems verify [`run_mono`](../../Boundless/Problems/Curated/DB956.lean#L394-L407) and concrete $n = 4$ witnesses ([`t4_ab_valid`](../../Boundless/Problems/Curated/DB956.lean#L424-L425), [`t4_ad_valid`](../../Boundless/Problems/Curated/DB956.lean#L427-L428), [`sampleInst4_ab_yes`](../../Boundless/Problems/Curated/DB956.lean#L451-L452), [`sampleInst4_ad_yes`](../../Boundless/Problems/Curated/DB956.lean#L455-L456), and [`sampleInst4_t4_ab_disagrees_ad`](../../Boundless/Problems/Curated/DB956.lean#L459-L461)).

## Sources

- Chuang-Chieh Lin, *A logarithm-free subexponential algorithm for minimum quartet inconsistency*, *Information Processing Letters* / [arXiv:2611.01569](https://arxiv.org/abs/2611.01569) (Nov 2026; Abstract, Sections 1, 2.1, 5, and 6).
