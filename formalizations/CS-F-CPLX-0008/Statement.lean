import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# CS-F-CPLX-0008 — Does graph connectivity need $\Omega(N \log N)$ bits of randomized two-party communication?

Let $\mathrm{Conn}_N$ be the two-party communication problem in which Alice holds an edge
set $E_A$ and Bob holds an edge set $E_B$ on the vertex set $[N]$, and they must decide
whether the union graph $([N], E_A \cup E_B)$ is connected. Let $R(\mathrm{Conn}_N)$ be
the public-coin randomized two-party communication complexity of $\mathrm{Conn}_N$ with
worst-case error probability at most $1/3$ on every input and an unbounded number of
rounds. Is $R(\mathrm{Conn}_N) = \Omega(N \log N)$?

## References
- László Babai, Peter Frankl, and Janos Simon,
  *Complexity classes in communication complexity theory*,
  FOCS 1986, pp. 337–347.
- Zhijun Zhang,
  *Settling Nondeterministic Communication Complexity of Graph Connectivity*,
  arXiv:2610.32346 (2026).
-/

namespace Boundless.Curated.CS_F_CPLX_0008

/-- A deterministic two-party communication protocol tree on pairs of graphs
$(G_A, G_B)$ on `Fin N` with worst-case communication cost at most `d` bits and
unbounded number of rounds. -/
inductive DetProtocol (N : ℕ) : ℕ → Type where
  | output : Bool → DetProtocol N 0
  | aliceSend {d : ℕ} :
      (SimpleGraph (Fin N) → Bool) →
      (Bool → DetProtocol N d) →
      DetProtocol N (d + 1)
  | bobSend {d : ℕ} :
      (SimpleGraph (Fin N) → Bool) →
      (Bool → DetProtocol N d) →
      DetProtocol N (d + 1)

/-- Execute a deterministic two-party communication protocol on `(G_A, G_B)`. -/
def DetProtocol.eval {N : ℕ} :
    {d : ℕ} → DetProtocol N d → SimpleGraph (Fin N) → SimpleGraph (Fin N) → Bool
  | 0, .output b, _, _ => b
  | _ + 1, .aliceSend msg next, G_A, G_B => (next (msg G_A)).eval G_A G_B
  | _ + 1, .bobSend msg next, G_A, G_B => (next (msg G_B)).eval G_A G_B

/-- A public-coin randomized two-party communication protocol of worst-case communication
cost `d`, represented as a finite positive-weight probability distribution over
deterministic protocols `DetProtocol N d`. -/
structure PubCoinProtocol (N d : ℕ) where
  entries : List (ℕ × DetProtocol N d)
  hNonempty : entries ≠ []
  hPos : ∀ e ∈ entries, 0 < e.1

/-- Total weight of all outcomes in `P`. -/
def PubCoinProtocol.totalWeight {N d : ℕ} (P : PubCoinProtocol N d) : ℕ :=
  (P.entries.map Prod.fst).sum

/-- Total weight of outcomes in `P` that output `target` on `(G_A, G_B)`. -/
def PubCoinProtocol.weightOf {N d : ℕ} (P : PubCoinProtocol N d)
    (G_A G_B : SimpleGraph (Fin N)) (target : Bool) : ℕ :=
  ((P.entries.filter fun e => e.2.eval G_A G_B == target).map Prod.fst).sum

/-- Predicate asserting that `P` computes graph connectivity on `Fin N` with worst-case
error probability at most $1/3$ (i.e., success probability at least $2/3$) on every
input pair `(G_A, G_B)`. -/
def PubCoinProtocol.computesConn {N d : ℕ} (P : PubCoinProtocol N d) : Prop :=
  ∀ G_A G_B : SimpleGraph (Fin N),
    let target : Bool := by
      classical
      exact decide (G_A ⊔ G_B).Connected
    2 * P.totalWeight ≤ 3 * P.weightOf G_A G_B target

/--
Does graph connectivity need $\Omega(N \log N)$ bits of randomized two-party communication?
There exist a constant $c > 0$ and a threshold $N_0 \in \mathbb{N}$ such that, for every
$N \ge \max(N_0, 2)$ and every public-coin randomized two-party protocol `P` of
communication cost `d` computing connectivity of $G_A \cup G_B$ on `Fin N` with error at
most $1/3$ on every input, $d \ge c \cdot N \log N$.
-/
def OpenProblem : Prop :=
  ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (d : ℕ) (P : PubCoinProtocol N d),
        P.computesConn →
        c * (N : ℝ) * Real.log (N : ℝ) ≤ (d : ℝ)

end Boundless.Curated.CS_F_CPLX_0008
