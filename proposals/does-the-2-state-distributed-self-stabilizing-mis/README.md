# Does the 2-State Distributed Self-Stabilizing MIS Process Stabilize in Polylogarithmic Rounds on Every Graph?

## Question

Consider the following 2-state self-stabilizing Maximal Independent Set (MIS) Markov chain on an arbitrary $n$-vertex simple graph $G = (V, E)$. Every vertex maintains a single bit in $\{\text{white}, \text{black}\}$. In each synchronous round, a vertex $u$ is *inconsistent* (active) if either:
- $u$ is black and has at least one black neighbor, or
- $u$ is white and has no black neighbor.

Simultaneously, every inconsistent vertex independently flips its state with probability $1/2$ (equivalently, redraws uniformly from $\{\text{white}, \text{black}\}$), while every consistent vertex keeps its state. Once no vertex is inconsistent, the black vertices form an MIS and the process remains fixed forever.

Does this 2-state process stabilize from every initial configuration on every $n$-vertex graph $G$ in $\mathrm{poly}(\log n)$ rounds with high probability ($1 - 1/n$)?

> "We conjecture that this improved bound holds for the original process as well. In fact, we believe that the original process stabilizes in $\mathrm{poly}(\log n)$ rounds on any given $n$-vertex graph w.h.p. Both processes readily translate into distributed/parallel MIS algorithms, which are self-stabilizing, use constant space (and constant random bits per round), and assume restricted communication as in the beeping or the synchronous stone age models."
> — George Giakkoupis and Isabella Ziccardi, *Distributed Self-Stabilizing MIS with Few States and Weak Communication* (PODC 2023, `arXiv:2301.05059v1`, Abstract and Section 1.1).

The formalization in [SE978.lean](../../Boundless/Problems/Curated/SE978.lean) defines vertex inconsistency [`isActive`](../../Boundless/Problems/Curated/SE978.lean#L37), stabilized MIS configurations [`isStabilizedMIS`](../../Boundless/Problems/Curated/SE978.lean#L45), the synchronous transition [`stepMIS`](../../Boundless/Problems/Curated/SE978.lean#L51) and multi-round execution [`runMIS`](../../Boundless/Problems/Curated/SE978.lean#L64), exact stabilizing schedule count [`stabCount`](../../Boundless/Problems/Curated/SE978.lean#L70), the open conjecture [`TwoStateSelfStabilizingMISPolyLog`](../../Boundless/Problems/Curated/SE978.lean#L81), and sanity theorems [`sanity_isStabilizedMIS_fixed`](../../Boundless/Problems/Curated/SE978.lean#L89), [`sanity_stabCount_le_total`](../../Boundless/Problems/Curated/SE978.lean#L99), and [`sanity_K2_one_round`](../../Boundless/Problems/Curated/SE978.lean#L110).

## Known

- Giakkoupis and Ziccardi (PODC 2023, `arXiv:2301.05059v1`) proved that the 2-state process stabilizes in $O(\mathrm{poly}(\log n))$ rounds w.h.p. on Erdős–Rényi random graphs $G_{n,p}$ for $p \ge 1/\mathrm{poly}(\log n)$, and introduced a constant-state extension that stabilizes in $\mathrm{poly}(\log n)$ rounds w.h.p. on $G_{n,p}$ for all $0 \le p \le 1$.
- On the complete graph $K_n$, the 2-state process requires $\Theta(\log^2 n)$ rounds w.h.p., so $O(\log^2 n)$ is the sharpest general upper bound one can hope for.
- Subsequent beeping-model self-stabilizing MIS work (`arXiv:2405.04266v2`, related to site entry `CS-A-DIST-0073`) uses super-constant state or degree knowledge and does not resolve the polylogarithmic stabilization time of this fixed 2-state Markov chain on general graphs.

From the abstract of arXiv:2301.05059: "We conjecture that this improved bound holds for the original process as well."

## Sources

- George Giakkoupis and Isabella Ziccardi, *Distributed Self-Stabilizing MIS with Few States and Weak Communication*, PODC 2023, `arXiv:2301.05059v1` [cs.DC], Jan 2023, https://arxiv.org/abs/2301.05059.
