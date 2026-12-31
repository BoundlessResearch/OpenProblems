import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Ring.Parity

/-!
# Mizzi's odd-cycle conjecture for TF-cousin graph pairs

Source: R. Mizzi, "Lifting and Folding: A Framework for Unstable Graphs and TF-Cousins",
arXiv:2603.27559 (v5, 28 Nov 2026), Conjecture in Section 7 (first statement).

`Goal` states: for every pair of connected, non-isomorphic graphs `G, H` on `Fin n` (`n ≥ 3`) with
isomorphic canonical double covers (a "TF-cousin pair"), there is an odd `k ≥ 3` such that one of
the two graphs contains two vertex-disjoint cycles of length `k` and the other contains a cycle of
length `2k` (all as subgraphs, not necessarily induced; `k` is chosen per pair).

Modelling choices: cycles are injective maps `Fin m → Fin n` with consecutive vertices adjacent
(cyclically, via `finRotate`). The companion conjecture on unstable asymmetric graphs is omitted
(it was refuted by Srivastava, arXiv:2608.15281). The source file's `by omega` proofs for the
successor index are replaced by `finRotate`, which has the same meaning.
-/

namespace Boundless.Problems.Curated.TFCousinOddCycle

/-- `G` contains a simple cycle of length `m ≥ 3`. -/
def ContainsCycle {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : Prop :=
  3 ≤ m ∧ ∃ v : Fin m → Fin n, Function.Injective v ∧ ∀ i : Fin m, G.Adj (v i) (v (finRotate m i))

/-- `G` contains two vertex-disjoint simple cycles of length `m ≥ 3`. -/
def ContainsTwoDisjointCycles {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : Prop :=
  3 ≤ m ∧ ∃ v w : Fin m → Fin n, Function.Injective v ∧ Function.Injective w ∧
    (∀ i j : Fin m, v i ≠ w j) ∧
    (∀ i : Fin m, G.Adj (v i) (v (finRotate m i))) ∧
    (∀ i : Fin m, G.Adj (w i) (w (finRotate m i)))

/-- The canonical double cover `G × K₂` on `Fin n × Bool`. -/
def canonicalDoubleCover {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n × Bool) where
  Adj x y := x.2 ≠ y.2 ∧ G.Adj x.1 y.1
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ => h1 rfl⟩

/-- TF-cousins: connected, non-isomorphic graphs with isomorphic canonical double covers. -/
def AreTFCousins {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ H.Connected ∧ IsEmpty (G ≃g H) ∧
    Nonempty (canonicalDoubleCover G ≃g canonicalDoubleCover H)

/-- Mizzi's conjecture on TF-cousin pairs. -/
def Goal : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)), 3 ≤ n → AreTFCousins G H →
    ∃ k : ℕ, 3 ≤ k ∧ Odd k ∧
      ((ContainsTwoDisjointCycles G k ∧ ContainsCycle H (2 * k)) ∨
       (ContainsTwoDisjointCycles H k ∧ ContainsCycle G (2 * k)))

end Boundless.Problems.Curated.TFCousinOddCycle
