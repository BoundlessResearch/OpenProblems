# Necessity of Decomposition Cycles for Infinitely Unifiable Semiloops

## Question

Consider a first-order signature $\Sigma$, a recursion variable $\hat{a}$, and two disjoint countably infinite indexed variable classes $V^x = \{x_i \mid i \in \mathbb{N}\}$ and $V^y = \{y_j \mid j \in \mathbb{N}\}$, equipped with the $x$-shift operator $S$ given by $S(x_i) = x_{i+1}$, $S(y_j) = y_j$, $S(\hat{a}) = \hat{a}$, and homomorphic extension on function symbols. A *left semiloop* is a pair $\langle s, t|$ where $s \in \mathcal{T}(\Sigma, \{\hat{a}\}, V^x)$ contains $\hat{a}$ (and no $y$-variables), while $t \in \mathcal{T}(\Sigma, \emptyset, V^y)$ contains neither $\hat{a}$ nor $x$-variables.

For each $k \in \mathbb{N}$, the $k$-extension $\langle s, t|_k$ is the first-order unification problem $s_k \stackrel{?}{=} t$, where $s_0 = \hat{a}$ and $s_{k+1} = \mathrm{ex}_{\hat{a}}^{s}(S(s_k))$ substitutes $s$ for $\hat{a}$ inside $S(s_k)$. A semiloop extension $\langle s, t|_k$ is *extendably unifiable* if its first-order most general unifier $\sigma$ (with ordinary variables $V^x \cup V^y$ given higher precedence than $\hat{a}$) satisfies $\hat{a} \in \mathrm{Dom}(\sigma)$, and $\langle s, t|$ is *infinitely loop unifiable* if $\langle s, t|_k$ is extendably unifiable for all $k \in \mathbb{N}$.

Let $\Delta(s) = \max_{x_i \in \mathrm{var}(s)} i - \min_{x_i \in \mathrm{var}(s)} i$ denote the index span of $x$-variables in $s$ (or $0$ if none occur). The restricted decomposition operator $D'$ iteratively extracts steps $(\sigma_k^\Delta, t_k)$ starting from $(\mathrm{Id}, t)$: at each step from $(\sigma_k, t_k)$, one forms an idempotent m.g.u. $\theta \{\hat{a} \mapsto t'\}$ of $s\sigma_k \stackrel{?}{=} t_k$ (with $\hat{a} \notin \mathrm{Dom}(\theta)$ and $t' \neq \hat{a}$), sets $t_{k+1} = S^V(t')$, and lets $\sigma_{k+1}^\Delta$ agree with $S^V(\sigma_k \theta)$ on $\{x_i \mid \min_{x \in \mathrm{var}(s)} i \le i \le \min_{x \in \mathrm{var}(s)} i + \Delta(s)\}$ and act as the identity elsewhere.

If a left semiloop $\langle s, t|$ is infinitely loop unifiable, must there necessarily exist an extension bound $r > 2 \cdot \Delta(s)$ and a $D'$-decomposition up to $r + 1$ exhibiting a cycle at sufficient depth $2 \cdot \Delta(s) \le j < i \le r$ with $t_{r-i} = t_{r-j}$ and $\sigma_{r-i}^\Delta = \sigma_{r-j}^\Delta$?

## Known

David M. Cerna (*A Special Case of Schematic Syntactic Unification*, `arXiv:2201.10298`, January 2022) proved (Theorem 2) that the existence of such a decomposition cycle above threshold $2 \cdot \Delta(s)$ is *sufficient* for a two-class left semiloop $\langle s, t|$ to be infinitely loop unifiable, and conjectured in Section V-B (supported by experiments on roughly three million semiloops) that the condition is also *necessary*:

> *"We provide a sufficient condition for unifiability of the entire sequence based on the structure of a sufficiently long initial segment. It remains an open question whether this condition is also necessary for semiloop unification and how it may be extended to loop unification."*

(Note: the printed statement of Theorem 2 in `arXiv:2201.10298` contains a typographical index inequality $j \le i \le 2 \cdot \Delta(s)$, whereas Lemma 7 and Definition 10 show that the intended cycle occurs within the segment of depth at least $2 \cdot \Delta(s)$, i.e., $2 \cdot \Delta(s) \le j < i \le r$; even $\Delta(s) = 0$ periodic examples such as Examples 6, 7, and 10 require $i > 2 \cdot \Delta(s)$.) Subsequent work by Cerna (*Schematic Unification*, `arXiv:2306.09152`, 2023) extends schematic unification to general indexed variable mappings and achieves completeness only under an $\infty$-stability hypothesis, leaving the necessity of Theorem 2's cycle criterion open.

## Lean statement

Formalized cleanly in [`SE929.lean`](../../Boundless/Problems/Curated/SE929.lean) as [`DriveCurated.Batch212.SE929.SemiloopCycleNecessity`](../../Boundless/Problems/Curated/SE929.lean). Defines `SLVar`, `SLTerm` (with recursion variable `hole`, indexed variables `varX` / `varY`, and function applications `app`), substitution application `applySub`, idempotent most general unifier `IsIdempotentMGU` (enforcing variable-over-`hole` precedence), $x$-shift operators `shiftX` / `shiftXSub`, left semiloop extension `leftExt`, `IsLeftSemiloop`, `extendablyUnifiable`, `infinitelyLoopUnifiable`, span `spanX`, restricted state transition `IsDPrimeStep` / `IsDPrimeTrace`, and the necessity conjecture. Proved sanity theorems `sampleNonExtendable_step1` (a unifiable $1$-extension whose unique m.g.u. fails `hole ↦ t' ≠ hole`), `sampleExtendable_step1` (an explicit extendably unifiable $1$-extension witness), and `sample_spanX_eq` verify the term, MGU, and span mechanics.

## Sources

- [A Special Case of Schematic Syntactic Unification (Cerna, 2022)](https://arxiv.org/abs/2201.10298)
- [Schematic Unification (Cerna, 2023)](https://arxiv.org/abs/2306.09152)
