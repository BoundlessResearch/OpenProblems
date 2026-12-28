# Complexity of Existential Zero Verification for Width-3 ReLU Networks over the Unit Interval

## Question

Following Definition 2.1 of Bournez, Cohen, Cohen, and Wurm, let $\mathcal{NN}^{\mathrm{ReLU}}_{1, 1, 3}$ be the class of scalar-input, scalar-output feedforward rational $\mathrm{ReLU}$ neural networks of constant width $3$ and arbitrary depth $L \ge 0$, computing maps $\mathcal{N} : \mathbb{R} \to \mathbb{R}$ of the form
$$\mathcal{N} = A_{\mathrm{out}} \circ R_L \circ \cdots \circ R_1 \circ A_{\mathrm{in}},$$
where $A_{\mathrm{in}} : \mathbb{R} \to \mathbb{R}^3$ and $A_{\mathrm{out}} : \mathbb{R}^3 \to \mathbb{R}$ are rational affine maps, and each hidden layer $R_\ell : \mathbb{R}^3 \to \mathbb{R}^3$ applies $v \mapsto \bigl(\max(0, (W_\ell v)_i + b_{\ell, i})\bigr)_{i=1}^3$ for rational weights $W_\ell \in \mathbb{Q}^{3 \times 3}$ and biases $b_\ell \in \mathbb{Q}^3$.

Consider the existential zero-verification decision problem over the unit interval $[0, 1]$:
$$\mathrm{Verify}^3_{[0,1]} = \bigl\{ \mathcal{N} \in \mathcal{NN}^{\mathrm{ReLU}}_{1,1,3} \;\big|\; \exists x \in [0, 1],\; \mathcal{N}(x) = 0 \bigr\}.$$
Is $\mathrm{Verify}^3_{[0,1]}$ $\mathsf{NP}$-complete (lifting $\mathsf{NP}$-completeness from discrete $\{1,3\}$-quadradic encoding sets to all of $[0, 1]$ at width $3$)?

## Known

In *Fractal Gadgets for Neural Networks: The Complexity of the Narrow Regime* (`arXiv:2610.06092v1`, October 2026), **Olivier Bournez, Johanne Cohen, Laura Cohen, and Adrian Wurm** classified the verification complexity of narrow deep $\mathrm{ReLU}$ networks $\mathcal{NN}^{\mathrm{ReLU}}_{1,1,k}$:

- **Width $1$ is in $\mathsf{P}$ (Proposition 5.16 & Theorem 5.17):** Every width-$1$ $\mathrm{ReLU}$ network computes a monotone piecewise-affine function with $O(L)$ rational breakpoints, so existential zero verification on $[0, 1]$ (and even unary-time iterated reachability) is decidable in polynomial time.
- **Width $3$ on the discrete encoding set $\mathbb{DD}_{1,3}^{(n)}$ is $\mathsf{NP}$-complete (Theorem 4.2):** When inputs are restricted to the $2^n$-point $\{1, 3\}$-quadradic Cantor-level subset $\mathbb{DD}_{1,3}^{(n)} \subset [0, 1]$, zero verification is already $\mathsf{NP}$-complete at width $3$ (with $\mathsf{coNP}$-, $\#\mathsf{P}$-, $\mathsf{PP}$-completeness and $\mathrm{Max\text{-}3Sat}$-gap hardness).
- **Width $4$ on all of $[0, 1]$ is $\mathsf{NP}$-complete (Theorem 5.8 & Corollary 5.12):** Using a width-$2$ fractal preprocessing gadget $F_\varepsilon^{[n]}$ together with a third register carrying the fractal error alongside the two-register clause-evaluation state, the $\mathsf{NP}$-, $\mathsf{coNP}$-, and gap-inapproximability hardness results lift to arbitrary real inputs $x \in [0, 1]$ at width $4$. (The follow-up *Iterated Narrow Networks: Turing Completeness at Width 4 on Convex Input Spaces and the Complexity of Verification*, Bournez, Cohen, and Wurm, `arXiv:2611.02840`, November 2026, similarly uses width $4$ over $[0,1]^4$.)
- **Open gap at width $3$ on $[0, 1]$ (Remark 5.15 & Section 6(iii)):** Lifting $\mathsf{NP}$-completeness from $\mathbb{DD}_{1,3}^{(n)}$ to all of $[0, 1]$ at width $3$ remains open:
  > *"Whether the lifting above can be carried out at width $3$ remains open. The difficulty is genuine: at width $3$, there is no room to carry the fractal error $p_1$ through the clause stages, and using $p_1$ as the initial flag of the first clause stage (which preserves width $3$) breaks correctness on inputs whose $F_\varepsilon$-orbit enters the repair region $J_\varepsilon$ from the side yielding digit-$2$ prefixes."*
  > *"Several concrete open problems remain: (i) the complexity of width-$2$ verification (conjectured $\operatorname{NP}$-hard); (ii) whether the $\#\operatorname{P}$- and $\operatorname{PP}$-completeness results extend from the encoding set to $[0,1]$, which would require an injective filter; and (iii) whether the lifting to $[0,1]$ can be carried out at width $3$."*

Note on catalogue scope: live site entry `CS-H-CR-0016` covers subproblem `(i)` (whether width-$2$ zero verification on $[0, 1]$ is $\mathsf{NP}$-hard), whereas `TC1129` strictly formalizes subproblem `(iii)` (width-$3$ existential zero verification over $[0, 1]$).

## Lean statement

Re-formalized faithfully in [`TC1129.lean`](../../Boundless/Problems/Curated/TC1129.lean) as [`DriveCurated.Batch218.TC1129.Width3UnitIntervalReLUZeroNPComplete`](../../Boundless/Problems/Curated/TC1129.lean) against Lean `v4.36.0` / Mathlib `v4.36.0` (replacing the batch submission's misframed `isTrainableOnUnit` stub over `[width, depth, numSamples]`). Models `Width3ReLUNet` over exact rational weights and biases (`aIn`, `bIn`, `layers`, `aOut`, `bOut` over `ℚ`) with exact real evaluation `Width3ReLUNet.eval : Width3ReLUNet → ℝ → ℝ`, constructs a self-delimiting binary encoding `encodeWidth3Net : Width3ReLUNet → List Bool` with a full machine-checked injectivity proof (`encodeWidth3Net_injective`), defines `InP`, `InNP`, `PolyTimeManyOneReducible`, and `NPComplete` on a standalone one-tape Turing machine and transducer model, and states `NPComplete Width3UnitIntervalZeroLang`. Includes five proved sanity theorems: `encodeWidth3Net_injective`, `inP_subset_inNP`, `tentZeroNet_eval_half`, `tentZeroNet_in_lang` (verifying a concrete 1-hidden-layer width-$3$ network with a zero at $x = 1/2 \in [0, 1]$), and `posShiftNet_not_in_lang` (proving a concrete width-$3$ network with $\mathcal{N}(x) \ge 1$ on $[0, 1]$ is outside `Width3UnitIntervalZeroLang`).

## Sources

- [Fractal Gadgets for Neural Networks: The Complexity of the Narrow Regime (Bournez, Cohen, Cohen, and Wurm, 2026)](https://arxiv.org/abs/2610.06092)
- [Iterated Narrow Networks: Turing Completeness at Width 4 on Convex Input Spaces and the Complexity of Verification (Bournez, Cohen, and Wurm, 2026)](https://arxiv.org/abs/2611.02840)
