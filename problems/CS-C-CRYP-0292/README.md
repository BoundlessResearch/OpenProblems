# Field-Transfer Criteria for Generalizing Information-Theoretic MPC Security Verification from F2 to Arbitrary Prime Fields

## Question

Let $\mathcal{L}_{\text{MPC}}$ be a low-level field-polymorphic MPC core language (modeling Prelude/Overture) whose programs $P$ are parameterized by a prime field $\mathbb{F}_p$ ($p$ prime), supporting:
1. Party-indexed local variables, uniform random field sampling $r \leftarrow \$ \mathbb{F}_p$, field addition ($+$), negation ($-$), multiplication ($\cdot$), and constant literals drawn from $\mathbb{Z}$ (interpreted modulo $p$).
2. Point-to-point message passing and broadcast among $n$ parties under a corruption threshold $t < n$ (passive or malicious adversary set $\mathcal{A} \subseteq \{1, \dots, n\}$ with $|\mathcal{A}| \le t$).

For any prime $p$, let $\llbracket P \rrbracket_p$ denote the probabilistic execution semantics of $P$ over $\mathbb{F}_p$. Let:
- $\text{Conf}(P, p, \mathcal{A})$ hold if the joint distribution of the corrupted parties' views $\text{View}_{\mathcal{A}}(\llbracket P \rrbracket_p(x))$ is perfectly (information-theoretically) simulatable from the corrupted inputs $x_{\mathcal{A}}$ and corrupted outputs $y_{\mathcal{A}}$ alone (equivalently, satisfies the hyperproperty probabilistic non-interference judgment in the security type system of Skalka et al. 2026).
- $\text{Corr}(P, p, \phi)$ hold if $\llbracket P \rrbracket_p$ satisfies the polynomial input-output specification $\phi$ over $\mathbb{F}_p$ with probability $1$.

Note that naive transfer from $\mathbb{F}_2$ to $\mathbb{F}_p$ fails in general (for instance, because $x + x = 0$ and $x^2 = x$ hold identically in $\mathbb{F}_2$ but fail in $\mathbb{F}_p$ for $p > 2$, and because Shamir interpolation over $n$ distinct non-zero evaluation points requires $p > n$).

**Open Problem (SC2171):**
1. **Necessary and Sufficient Transfer Conditions**: Characterize a non-trivial, syntactically or type-theoretically checkable class $\mathcal{C}_{\text{xfer}} \subseteq \mathcal{L}_{\text{MPC}}$ of field-polymorphic protocols (and associated algebraic preconditions on field-independent linear/bilinear expressions and secret-sharing reconstructions) such that for every $P \in \mathcal{C}_{\text{xfer}}$:
$$\text{Conf}(P, 2, \mathcal{A}) \wedge \text{Corr}(P, 2, \phi) \iff \forall \text{ prime } p \ge p_0(P),\; \text{Conf}(P, p, \mathcal{A}) \wedge \text{Corr}(P, p, \phi),$$
where $p_0(P)$ is an explicitly computable characteristic threshold depending only on the syntax of $P$ (e.g., party count $n$ and maximum polynomial degree).
2. **Decidability and Completeness**: Determine whether membership $P \in \mathcal{C}_{\text{xfer}}$ is decidable in polynomial time via static type checking (or finite-field Groebner/polynomial-identity checks), and establish whether the characterization is tight against counterexamples exploiting characteristic-$2$ identities ($2 = 0$, Frobenius $x^2 = x$) or conditional branching on field equality.

## Known

Automated verification of low-level Secure Multiparty Computation (MPC) protocols combines language-based security type systems, hyperproperty semantics, and SMT solvers with finite-field theories. Skalka et al. (2026) introduce a Hoare logic and security type theory for the Prelude/Overture low-level MPC language framework that enforces functional correctness, confidentiality (information-theoretic simulator security), and integrity over arbitrary prime fields $\mathbb{F}_p$ and linear secret-sharing schemes.

In practice, however, SMT solving over large prime fields $\mathbb{F}_p$ (such as $64$-bit or $128$-bit primes used in arithmetic MPC) is dramatically slower than bit-level verification over $\mathbb{F}_2$. Because many MPC protocols (such as Beaver-triple multiplication, additive/Shamir linear sharing, and GMW/BGW-style subprotocols) are written parametrically over the underlying field $\mathbb{F}_p$, Section 10.1 of Skalka et al. (2026) highlights the fundamental theoretical question of articulating necessary and sufficient conditions under which verifying a field-polymorphic protocol in $\mathbb{F}_2$ automatically guarantees soundness over all prime fields $\mathbb{F}_p$.

The exact verbatim quote appears in Section 10.1 (Future Work, page 41) of Skalka et al. (arXiv:2610.22047, 2026-10-15) and is dual-verified in both `pdftotext -raw` and `pypdf` extractions. The authors explicitly state that it is not clear how to articulate necessary conditions for generalizing protocol verification from $\mathbb{F}_2$ to arbitrary prime fields.

Primary source open-problem statement: "More deeply, an interesting theoretical question is whether there are conditions under which verification of a protocol in F2 generalizes to arbitrary prime fields."

## Sources

- [SMT-Boosted Security Types and Correctness for Low-Level MPC (arXiv:2610.22047)](https://arxiv.org/abs/2610.22047)
