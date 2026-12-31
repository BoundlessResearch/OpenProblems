import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# TC1173: Abelian Cayley Realizability of Triangle-Regular Graphs

Source: Nathan S. Sheffield and Zoe Xi,
"Graphs With the Same Edge Count in Each Neighborhood",
arXiv:2507.14473v1 [math.CO] (19 Jul 2025), Abstract, Section 1.1 (Conjecture 1), and Section 4.

A finite simple graph `G` is *(r, c)-triangle-regular* (also called *r-regular with
c edges in every open neighborhood*) if `G` is nonempty, every vertex `u` has degree `r`,
and the subgraph induced on the open neighborhood `N(u)` contains exactly `c` edges
(equivalently, every vertex lies in `c` triangles).

Sheffield and Xi strengthened the nonexistence bound of Caro, Lauri, Mifsud, Yuster, and Zarb
from `C(r,2) - ⌊r/3⌋` to `C(r,2) - ⌊(r-2)/2⌋`, gave a fine-grained characterization of
achievable `(r, c)` in the range `C(r,2) - 5 r^(3/2) ≤ c ≤ C(r,2) - ⌊(r-2)/2⌋` for
abelian Cayley graphs, and conjectured (Conjecture 1) that every achievable pair `(r, c)`
for general finite simple graphs is already achieved by an abelian Cayley graph.
-/

namespace DriveCurated.Batch229.TC1173

/-- A finite simple graph `G` is `(r, c)`-triangle-regular if it is nonempty, every vertex has
    degree `r`, and the open neighborhood `N(u)` of every vertex `u` induces exactly `c`
    undirected edges (equivalently `2 * c` ordered adjacent pairs in `N(u).offDiag`). -/
def IsTriangleRegular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r c : ℕ) : Prop :=
  Nonempty V ∧
  ∀ u : V,
    (G.neighborFinset u).card = r ∧
    ((G.neighborFinset u).offDiag.filter (fun p => G.Adj p.1 p.2)).card = 2 * c

/-- A simple graph `G` on `V` is an abelian Cayley graph if `V` carries an `AddCommGroup`
    structure with a symmetric generating set `S` not containing `0` such that
    `G.Adj u v ↔ u - v ∈ S`. -/
def IsAbelianCayley {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (_ : AddCommGroup V) (S : Set V),
    (0 : V) ∉ S ∧
    (∀ x : V, -x ∈ S ↔ x ∈ S) ∧
    (∀ u v : V, G.Adj u v ↔ u - v ∈ S)

/-- **Open Problem TC1173** (Sheffield & Xi `arXiv:2507.14473v1`, Conjecture 1):
    Whenever there exists a finite `(r, c)`-triangle-regular simple graph, there exists a
    finite `(r, c)`-triangle-regular abelian Cayley graph. -/
def TriangleRegularAbelianCayleyConjecture : Prop :=
  ∀ r c : ℕ,
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsTriangleRegular G r c) →
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsAbelianCayley G ∧ IsTriangleRegular G r c)

/-- Sanity check 1: The complete graph `⊤` on `Fin (r + 1)` is an abelian Cayley graph
    (under the cyclic group structure on `ZMod (r + 1)`). -/
theorem sanity_top_isAbelianCayley (r : ℕ) :
    IsAbelianCayley (⊤ : SimpleGraph (Fin (r + 1))) := by
  let inst : AddCommGroup (Fin (r + 1)) := inferInstanceAs (AddCommGroup (ZMod (r + 1)))
  refine ⟨inst, {x : Fin (r + 1) | x ≠ @OfNat.ofNat _ 0 inst.toZero.toOfNat0}, ?_, ?_, ?_⟩
  · simp
  · intro x
    let _ := inst
    show (-x ≠ 0) ↔ (x ≠ 0)
    simp
  · intro u v
    let _ := inst
    show u ≠ v ↔ u - v ≠ 0
    exact sub_ne_zero.symm

/-- Sanity check 2: Every vertex of `⊤` on `Fin (r + 1)` has degree `r` and `r * (r - 1) / 2`
    edges in its open neighborhood, so `K_{r+1}` is `(r, r * (r - 1) / 2)`-triangle-regular. -/
theorem sanity_top_isTriangleRegular (r : ℕ) :
    IsTriangleRegular (⊤ : SimpleGraph (Fin (r + 1))) r (r * (r - 1) / 2) := by
  refine ⟨⟨⟨0, Nat.succ_pos r⟩⟩, fun u => ?_⟩
  have hnbr : (⊤ : SimpleGraph (Fin (r + 1))).neighborFinset u = Finset.univ.erase u := by
    ext v
    simp [ne_comm]
  have hcard : ((⊤ : SimpleGraph (Fin (r + 1))).neighborFinset u).card = r := by
    rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
    omega
  refine ⟨hcard, ?_⟩
  have hfilt :
      (((⊤ : SimpleGraph (Fin (r + 1))).neighborFinset u).offDiag.filter
        (fun p => (⊤ : SimpleGraph (Fin (r + 1))).Adj p.1 p.2)) =
      ((⊤ : SimpleGraph (Fin (r + 1))).neighborFinset u).offDiag := by
    apply Finset.filter_true_of_mem
    intro p hp
    exact (Finset.mem_offDiag.mp hp).2.2
  rw [hfilt, Finset.offDiag_card, hcard]
  have heven : 2 ∣ r * (r - 1) := by
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]
      ring
  have hmul : 2 * (r * (r - 1) / 2) = r * (r - 1) := Nat.mul_div_cancel' heven
  rw [hmul, Nat.mul_sub_left_distrib, mul_one]

end DriveCurated.Batch229.TC1173
