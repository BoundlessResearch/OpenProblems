# Refuting finite proxy bridges

Bin Huang · ORCID 0009-0003-6759-8393 · OpenAI Codex assisted with derivation and verification.

[CS-H-CI-0074](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0074.json) asks for testable restrictions on proxy choices. Following the outcome bridge formulation in [Cui et al.](https://arxiv.org/abs/2011.08411), fix treatment and baseline covariates. Let P be the conditional probability matrix of outcome proxy W given treatment proxy Z, and b the vector of corresponding outcome means. A candidate must admit a bridge h with Ph=b when the outcome bridge assumptions hold.

For nonnegative residual tolerances r and magnitude bounds B, such a bridge with |Ph−b|≤r and |h|≤B exists precisely when every contrast c satisfies

    |cᵀb| ≤ Σ_z r_z |c_z| + Σ_w B_w |(Pᵀc)_w|.

The unbounded version restricts contrasts to Pᵀc=0 and drops the last term. The Lean file proves both equivalences by finite elimination. In the bounded case, add identity rows with zero targets and tolerance B. The extra contrast coordinates are then forced to equal −Pᵀc.

For observed Q,y and simultaneous error bounds |Q−P|≤D, |y−b|≤d, use r=d+DB. Proxy.safe proves that no contrast can reject a genuine B-bounded bridge on this event. Candidate comparisons require the event to hold simultaneously across all candidates. A positive score rejects the specified bridge model. Zero violations cannot establish causal exclusions or completeness. Statistical calibration and hidden-variable implications are separate tasks.

## Latent model and statistical screening

Let L be the conditional law of U given Z in the fixed treatment and baseline stratum. Suppose the conditional distribution R of W given U and Z depends only on U, and the conditional mean m of Y given U and Z depends only on U. If m=Rh, then b=Lm and P=LR imply b=Ph (Proxy.observable). Existence of a latent bridge is an assumption. A violation excludes this combined model within the proposed bounds.

For a candidate k and row z, observe n pairs of proxy labels and outcomes. Calculate the row frequencies Q and the mean outcome y. Discard a candidate when some contrast gives a positive score with common tolerance t>0. This can be implemented by checking feasibility of the bounded linear inequalities, without knowing h. The proof uses the unknown population bridges only to analyze the rule.

Index the genuinely compatible candidates by K. Assume |h_k|≤B_k. In each row the residuals Y−h_k(W) have second moments at most V_kz and zero cross moments for distinct observations. These conditions hold under independent within-row sampling with a true bridge and the stated moment bound. Dependence across candidates or rows is unrestricted. For a finite sampling probability space, Proxy.screen gives

    Pr(any compatible candidate rejected) ≤ Σ_k Σ_z V_kz / (n t²).

Indeed rejection implies a sample mean residual with magnitude above t. Its second moment is at most V_kz/n by expanding the square. Summing the squared residuals bounds the union event, even if the offending contrast is chosen from the data. To set t without knowing K, use upper bounds summed over the entire candidate list. For |Y|≤C and a common bridge bound H one may take V=(C+H)². With J candidate pairs and d rows, t=(C+H)√(Jd/(nα)) suffices for familywise error α when C+H>0. The guarantee concerns false exclusions only. There is no guarantee that surviving proxies are valid.

## Why a surviving pair cannot be certified

Take binary U, Z, W, Y. Let K have diagonal 3/4 and off-diagonal 1/4. Given Z=z the first law assigns (u,w,y) mass K(z,u)K(u,w)/2. In the second law, only for z=1, add 1/64 when u=y and subtract 1/64 otherwise. The smallest initial mass is 1/32, so all cells remain positive.

Summing over y cancels the perturbation, preserving the latent proxy mechanism. Summing over u cancels it as well, preserving the entire observable law of (W,Y) given Z. Both pass the observable bridge equation with constant h=1/2. Yet at U=0 the conditional outcome mean changes from 1/2 at Z=0 to 3/8 at Z=1 in the second law. Thus even an observer with exact population frequencies cannot decide the latent outcome exclusion restriction. The last clause of `OpenProblem` requires positivity, normalization, both cancellations, and the impossibility of a universally correct rule on these two laws.

## Scope and related work

This submission proposes a formal statement for the [Boundless Research F5 catalog question](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0074.json). The criterion applies to arbitrary finite proxy alphabets. A bounded test refutes the joint assumptions including the chosen cap. A rejected cap alone cannot rule out an unbounded bridge. The catalog's weak-confounding detection rate concerns a distinct testing task. [Adaptive Proximal Causal Inference with Some Invalid Proxies](https://arxiv.org/abs/2507.19623) studies selection under linear structural assumptions. Here the output is a set of compatible pairs and no linear structural model is imposed.
