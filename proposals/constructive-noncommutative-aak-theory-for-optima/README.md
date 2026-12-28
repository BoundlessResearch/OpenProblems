# Constructive Noncommutative AAK Theory for Optimal Approximate Minimization of Multi-Letter Weighted Finite Automata

## Question

Fix a finite alphabet $\Sigma$ of size $\sigma = |\Sigma| \ge 2$ and consider a weighted finite automaton (WFA) $A = \langle \boldsymbol{\alpha}, \{\mathbf{A}_a\}_{a \in \Sigma}, \boldsymbol{\beta} \rangle$ with $n$ states and rational weights computing $f_A : \Sigma^* \to \mathbb{R}$, $f_A(w_1 \cdots w_t) = \boldsymbol{\alpha}^\top \mathbf{A}_{w_1} \cdots \mathbf{A}_{w_t} \boldsymbol{\beta}$, whose Hankel matrix $\mathbf{H}_{f_A}(u, v) = f_A(uv)$ induces a bounded noncommutative Hankel operator $H_A : F^2(\Sigma^*) \to F^2(\Sigma^*)$ on the full Fock space $F^2(\Sigma^*) \cong \ell^2(\Sigma^*)$ (for instance, when $\sum_{a \in \Sigma} \|\mathbf{A}_a\|_F^2 < 1$).

Given $A$, target state count $1 \le r < n$, and accuracy $\varepsilon > 0$, let
$$\mathrm{opt}_r(A) = \inf_{B \in \mathrm{WFA}_r} \|H_A - H_B\|_{\mathrm{op}}$$
be the optimal spectral-norm Hankel approximation error over all real $r$-state WFAs $B$ with bounded Hankel operator $H_B$. Does there exist a polynomial-time algorithm (running in time $\operatorname{poly}(|A|, 1/\varepsilon)$, via a constructive noncommutative Adamyan–Arov–Krein theorem) that computes a rational $r$-state WFA $B$ achieving
$$\|H_A - H_B\|_{\mathrm{op}} \le \mathrm{opt}_r(A) + \varepsilon?$$

## Known

For one-letter alphabets ($|\Sigma| = 1$), Balle, Lacroce, Panangaden, Precup, and Rabusseau (*Optimal Spectral-Norm Approximate Minimization of Weighted Finite Automata*, `LIPIcs.ICALP.2021.118`) used classical constructive Adamyan–Arov–Krein (AAK) theory to compute optimal rank-$r$ Hankel approximations in polynomial time; Lacroce, Balle, Panangaden, and Rabusseau (*Math. Struct. Comput. Sci.* 34(8):807–833, Nov 2024) extended this commutative constructive approach to black-box models.

In *Towards an AAK Theory Approach to Approximate Minimization in the Multi-Letter Case* (LearnAut 2022, `arXiv:2206.00172v1`), Clara Lacroce, Prakash Panangaden, and Guillaume Rabusseau extended the operator-theoretic formulation to multi-letter alphabets ($|\Sigma| \ge 2$) using noncommutative Fock spaces $F^2(\Sigma^*)$, left/right creation shifts, and noncommutative Hardy symbols (rephrasing approximate minimization via noncommutative AAK theory, where existence follows from Popescu's noncommutative AAK theorem), while noting that constructivity remains open: *"First, we need to reformulate the approximation problem in terms of noncommutative Hankel operators and noncommutative functions, in order to apply results from multivariable operator theory. Secondly, to obtain the optimal approximation we need a version of noncommutative AAK theory that is constructive. In this paper, we successfully tackle the first step, while the second challenge remains open."* (And in Section 4: *"Unfortunately, in the noncommutative setting AAK theorem is not constructive, so the problem of finding the best approximation remains open."*)

## Lean statement

Re-formalized faithfully in [`TC1100.lean`](../../Boundless/Problems/Curated/TC1100.lean) as [`DriveCurated.Batch210.TC1100.ConstructiveNoncommutativeAAK`](../../Boundless/Problems/Curated/TC1100.lean) (fixing the batch submission's provably false `maxLen` quantifier reversal, disconnected `prog`, and wrong finite-horizon $\ell_\infty$ error). Models the Fock space $F^2(\Sigma^*)$ via Mathlib's `lp (fun _ : List (Fin σ) => ℝ) 2`, rational and real multi-letter WFAs (`RatWFA`, `RealWFA`), contractive rational WFAs (`ContractiveRatWFA` with Frobenius contraction `frobeniusSqSum < 1`), and constructs the genuine bounded Hankel operator `hankelOp : FockSpace σ →L[ℝ] FockSpace σ` by proving square-summability of left/right state embeddings (`memℓp_vecLeft`, `memℓp_vecRight`) and verifying `HasSum (fun v => wfaEval A (u ++ v) * x v) ((hankelOp A x) u)` (`hankelOp_spec`). Uses the genuine continuous-linear-map operator norm `‖hankelOp A - B.hankelOp‖`, optimal rank-`r` error `optRankErr`, and polynomial-time Turing-machine computability `FP` over binary-encoded `(A, r, ε)` (with unary `1/ε` step padding). Includes four proved sanity theorems: `wfaEval_append`, `hankelOp_zero_states` (0-state WFA has `hankelOp = 0`), `optRankErr_nonneg`, and `optRankErr_le_norm`.

## Sources

- [Towards an AAK Theory Approach to Approximate Minimization in the Multi-Letter Case (Lacroce, Panangaden, and Rabusseau, LearnAut 2022)](https://arxiv.org/abs/2206.00172)
