# Completeness of the Unboundedness Type System for Unsafe Higher-Order Recursion Schemes

## Question

Let $\mathcal{G}$ be a well-sorted higher-order recursion scheme (HORS) of start sort $\mathsf{o}$ generating an infinitary simply typed $\lambda$-term $\Lambda(\mathcal{G})$ over the signature $\Sigma = \{\mathsf{a} : \mathsf{o} \to \mathsf{o},\ \mathsf{b} : \mathsf{o} \to \mathsf{o} \to \mathsf{o},\ \mathsf{c} : \mathsf{o},\ \omega : \mathsf{o}\}$. Say that $\mathcal{G}$ is *unbounded* in the important constant $\mathsf{a}$ if for every $k \in \mathbb{N}$ there exists a finite $\beta\delta$-reduct of $\mathcal{G}$ whose Böhm-tree prefix contains a $\mathsf{c}$-terminated branch (free of $\omega$) with at least $k$ occurrences of $\mathsf{a}$.

Consider the Barozzini–Parys–Wróblewski flag-annotated intersection type system deriving finite judgments $\Gamma \vdash M : (v, \tau)$ with $v \in \mathbb{N}$ and intersection types built from $\mathsf{r}$ and $\bigwedge_{i \in I} (f_i, \tau_i) \to \tau$ ($f_i \in \{\mathsf{pr}, \mathsf{np}\}$), where rule $(@)$ enforces $(f_i = \mathsf{pr}) \iff (v_i > 0 \lor \Gamma_i{\restriction}_{\mathsf{pr}} \neq \emptyset)$ and adds the duplication factor $\mathit{dupl}((\Gamma_i)_{i \in \{0\}\cup I}) = \sum_i |\Gamma_i{\restriction}_{\mathsf{pr}}| - |\bigcup_i \Gamma_i{\restriction}_{\mathsf{pr}}|$.

If an arbitrary (not necessarily safe) well-typed HORS $\mathcal{G}$ is $\mathsf{a}$-unbounded, must there exist for every $k \in \mathbb{N}$ a finite $\delta$-unfolding $T$ of $\mathcal{G}$ (with cutoff nonterminals replaced by $\eta$-expanded $\omega$ and no $\beta$-reductions applied) and a finite derivation of $\emptyset \vdash T : (v, \mathsf{r})$ with $v \ge k$?

## Known

In *Unboundedness for Recursion Schemes: A Simpler Type System* (`arXiv:2204.11023`, ICALP 2022), David Barozzini, Paweł Parys, and Jan Wróblewski introduce this simplified 4-rule productivity-flag intersection type system (building on Parys's 2017 survey) to decide the unboundedness problem for safe higher-order recursion schemes. They prove:

- **Soundness for all schemes** (Section 4 / Lemma 2): if $\emptyset \vdash M : (v, \mathsf{r})$ is derivable for arbitrarily large $v$ on finite unfoldings of $\Lambda(\mathcal{G})$, then $\mathcal{G}$ is $\mathsf{a}$-unbounded, regardless of whether $\mathcal{G}$ satisfies the safety syntactic restriction.
- **Completeness for safe schemes** (Theorem 1 and Section 5, Lemma 5): if $\mathcal{G}$ is safe and $\mathsf{a}$-unbounded, then $\emptyset \vdash \Lambda(\mathcal{G}) : (v, \mathsf{r})$ is derivable for every $k$ with some $v \ge k$, yielding decidability via saturation and productive cycle detection in the derivation graph (Theorem 8).

For general (unsafe) recursion schemes and general $\lambda$-terms, completeness remains open (`arXiv:2204.11023`, Abstract, Introduction, and Section 5): *"Completeness of the type system for unsafe recursion schemes is left as an open problem."*

## Lean statement

Formalized in [`TC1119.lean`](../../Boundless/Problems/Curated/TC1119.lean) as [`DriveCurated.Batch215.TC1119.UnsafeHORSUnboundednessCompleteness`](../../Boundless/Problems/Curated/TC1119.lean). Defines finite simple sorts `SortTy`, capture-free de Bruijn $\lambda$-terms `Term`, well-sorted higher-order recursion schemes `HORS`, $\beta\delta$-reduction `BetaDeltaStar` and finite Böhm-tree branch counting `IsAUnbounded` (ignoring $\omega$), pure $\delta$-plus-$\eta(\omega)$-cutoff finite unfoldings `IsFiniteUnfolding` (strictly disallowing $\beta$-reductions), and the exact Section 3 flag-annotated intersection type system `HasProdType` over `Flag := pr | np`, `IType`, and `Env := Finset (ℕ × Flag × IType)` with exact `dupl` and productive-binding check in `app`. The sanity theorem `example2_hasProdType` proves the exact Section 3 worked example `HasProdType ∅ (λy. λz. y (y (a z))) 2 ((pr, r → r) → (pr, r) → r)` (including `dupl = 1` at the outer application).

## Sources

- [Unboundedness for Recursion Schemes: A Simpler Type System (Barozzini, Parys, and Wróblewski, 2022)](https://arxiv.org/abs/2204.11023)
