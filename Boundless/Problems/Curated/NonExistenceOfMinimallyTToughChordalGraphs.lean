import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# FM578: Non-Existence of Minimally `t`-Tough Chordal Graphs for `t > 1/2`

Primary source:
  Clément Dallard, Blas Fernández, Gyula Y. Katona, Martin Milanič, and Kitti Varga,
  "On minimally tough chordal graphs",
  arXiv:2210.00383v4 [math.CO] (8 Jul 2025), Abstract & Section 1 (Conjecture 1.2).
  URL: https://arxiv.org/abs/2210.00383

Follow-up context:
  J. Pascal Gollin, Martin Milanič, and Laura Ogrin,
  "Minimal toughness in subclasses of weakly chordal graphs",
  arXiv:2603.05100v1 [math.CO] (5 Mar 2026), confirms that the existence of minimally
  `t`-tough noncomplete chordal graphs with `t > 1` remains open.
  URL: https://arxiv.org/abs/2603.05100

Verbatim open quote (arXiv:2210.00383v4, Section 1, Conjecture 1.2):
  "Conjecture 1.2. For any rational number t > 1/2, there exists no minimally t-tough,
  chordal graph."

Formalization notes:
  - `IsChordal G` forbids any induced cycle `cycleGraph k` of length `k ≥ 4` (`hole-free`,
    Section 2 of `arXiv:2210.00383v4`).
  - `compCount G S` counts the connected components `ω(G - S)` of the induced subgraph on `Sᶜ`.
  - `IsTTough t G` requires `t * ω(G - S) ≤ |S|` for every separating vertex set `S` (`ω(G - S) ≥ 2`).
  - `HasToughness t G` holds when `G` is noncomplete (admits a separating set `S`) and its
    maximum toughness is `t` (`τ(G) = t`, excluding complete graphs where `τ(Kₙ) = ∞`).
  - `IsMinimallyTTough t G` states `τ(G) = t` and deleting any single edge decreases toughness
    below `t` (`¬ IsTTough t (G.deleteEdges {e})`, Definition 2.1 of `arXiv:2210.00383v4`).
  - `NoMinimallyToughChordalGraph` formalizes Conjecture 1.2 for all rational `t > 1/2`
    (equivalently `t > 1` by Theorem 1.1 of Katona and Varga).
  - Sanity theorems prove `completeGraph_isChordal` and `completeGraph_not_hasToughness`.
-/

namespace DriveCurated.Batch191.FM578

open Classical

/-- A finite simple graph `G` is chordal if it contains no induced cycle (`cycleGraph k`)
of length `k ≥ 4`. -/
def IsChordal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ¬ ∃ (k : ℕ) (f : Fin k ↪ Fin n), 4 ≤ k ∧
    ∀ i j : Fin k, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph k).Adj i j

/-- Number of connected components `ω(G - S)` of `G` after deleting vertex subset `S`. -/
noncomputable def compCount {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  Nat.card (G.induce ((↑S : Set (Fin n))ᶜ)).ConnectedComponent

/-- `G` is `t`-tough if `|S| ≥ t · ω(G - S)` for every separating set `S`
(`ω(G - S) ≥ 2`). -/
def IsTTough {n : ℕ} (t : ℚ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), 2 ≤ compCount G S → t * (compCount G S : ℚ) ≤ (S.card : ℚ)

/-- `G` has exact toughness `τ(G) = t`: `G` is noncomplete (has a separating set), `t`-tough,
and not `r`-tough for any `r > t`. -/
def HasToughness {n : ℕ} (t : ℚ) (G : SimpleGraph (Fin n)) : Prop :=
  (∃ S : Finset (Fin n), 2 ≤ compCount G S) ∧
    IsTTough t G ∧
    ∀ r : ℚ, t < r → ¬ IsTTough r G

/-- `G` is minimally `t`-tough if `τ(G) = t` and removing any edge `e ∈ E(G)` yields a graph
that is no longer `t`-tough (`τ(G - e) < t`). -/
def IsMinimallyTTough {n : ℕ} (t : ℚ) (G : SimpleGraph (Fin n)) : Prop :=
  HasToughness t G ∧ ∀ e ∈ G.edgeSet, ¬ IsTTough t (G.deleteEdges {e})

/--
**Open Conjecture (`arXiv:2210.00383v4`, Section 1, Conjecture 1.2):**
For every rational number `t > 1/2`, there exists no minimally `t`-tough chordal graph.
-/
def NoMinimallyToughChordalGraph : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (t : ℚ),
    (1 / 2 : ℚ) < t → IsChordal G → ¬ IsMinimallyTTough t G

/-! ### Sanity Theorems -/

/-- Complete graphs `⊤` are chordal (contain no induced cycle of length `≥ 4`). -/
theorem completeGraph_isChordal (n : ℕ) : IsChordal (⊤ : SimpleGraph (Fin n)) := by
  rintro ⟨k, f, hk4, hadj⟩
  let u : Fin k := ⟨0, by omega⟩
  let v : Fin k := ⟨2, by omega⟩
  have huv : u ≠ v := by
    intro h
    have hv := congrArg Fin.val h
    simp [u, v] at hv
  have hfuv : f u ≠ f v := fun h => huv (f.injective h)
  have htop : (⊤ : SimpleGraph (Fin n)).Adj (f u) (f v) := hfuv
  have hcyc : (SimpleGraph.cycleGraph k).Adj u v := (hadj u v).mp htop
  rw [SimpleGraph.cycleGraph_adj'] at hcyc
  have hsub1 : (u - v).val = k - 2 := by
    change ((k - 2 + 0) % k) = k - 2
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have hsub2 : (v - u).val = 2 := by
    change ((k - 0 + 2) % k) = 2
    rw [Nat.sub_zero]
    have hk2 : k + 2 = 2 + k := Nat.add_comm k 2
    rw [hk2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rcases hcyc with h1 | h2 <;> omega

/-- Complete graphs `⊤` have no finite toughness `τ(Kₙ)` (no separating vertex set `S`). -/
theorem completeGraph_not_hasToughness (n : ℕ) (t : ℚ) :
    ¬ HasToughness t (⊤ : SimpleGraph (Fin n)) := by
  rintro ⟨⟨S, hS⟩, _⟩
  have hpre : ((⊤ : SimpleGraph (Fin n)).induce ((↑S : Set (Fin n))ᶜ)).Preconnected := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      exact SimpleGraph.Reachable.refl _
    · have hxne : (x.val : Fin n) ≠ y.val := fun h => hxy (Subtype.ext h)
      exact SimpleGraph.Adj.reachable hxne
  let V' : Set (Fin n) := (↑S : Set (Fin n))ᶜ
  by_cases hne : Nonempty V'
  · have hconn : ((⊤ : SimpleGraph (Fin n)).induce V').Connected :=
      @SimpleGraph.Connected.mk _ _ hpre hne
    have h1 : compCount (⊤ : SimpleGraph (Fin n)) S = 1 :=
      SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
    omega
  · have hEmpty : IsEmpty V' := not_nonempty_iff.mp hne
    have : IsEmpty ((⊤ : SimpleGraph (Fin n)).induce V').ConnectedComponent :=
      SimpleGraph.isEmpty_connectedComponent_iff.mpr hEmpty
    have h0 : compCount (⊤ : SimpleGraph (Fin n)) S = 0 := Nat.card_of_isEmpty
    omega

end DriveCurated.Batch191.FM578
