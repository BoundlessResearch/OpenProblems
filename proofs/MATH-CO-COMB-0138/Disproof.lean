import Boundless.Problems.Curated.CycleIsolationEdgeBound
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Counterexample to the C_k-isolation edge bound for k = 9.
G is K_4 with every edge replaced by a path of length 3 (16 vertices, 18 edges).
Kernel vertices 0,1,2,3; the four 9-cycles are the subdivided triangles of K_4.
Every closed neighbourhood N[x] misses one of them, so no single vertex isolates
all 9-cycles, while (18+1)/(9+2) < 2.
-/

namespace BR.CycleIsoCE

open Boundless.Problems.Curated.CycleIsolationEdgeBound

def edgeList : List (ℕ × ℕ) :=
  [(0,4),(4,5),(5,1),(2,6),(6,7),(7,3),(0,8),(8,9),(9,2),
   (1,10),(10,11),(11,3),(0,12),(12,13),(13,3),(1,14),(14,15),(15,2)]

def adjB (i j : Fin 16) : Bool :=
  edgeList.contains (i.val, j.val) || edgeList.contains (j.val, i.val)

theorem adjB_irrefl : ∀ i : Fin 16, ¬ adjB i i = true := by decide

def G : SimpleGraph (Fin 16) where
  Adj i j := adjB i j = true
  symm := ⟨fun i j h => by
    simp only [adjB] at h ⊢
    rw [Bool.or_comm]
    exact h⟩
  loopless := ⟨fun i h => adjB_irrefl i h⟩

instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (adjB i j = true))

def cyc : Fin 4 → Fin 9 → Fin 16 :=
  ![![0,4,5,1,14,15,2,9,8], ![0,4,5,1,10,11,3,13,12],
    ![0,8,9,2,6,7,3,13,12], ![1,14,15,2,6,7,3,11,10]]

def sel : Fin 16 → Fin 4 := ![3, 2, 1, 0, 3, 2, 1, 0, 3, 1, 2, 0, 3, 0, 2, 1]

theorem cyc_inj : ∀ j, Function.Injective (cyc j) := by decide

theorem cyc_adj : ∀ j : Fin 4, ∀ i : Fin 9, G.Adj (cyc j i) (cyc j (i + 1)) := by decide

theorem avoid : ∀ x : Fin 16, ∀ i : Fin 9,
    ¬ (cyc (sel x) i = x ∨ G.Adj x (cyc (sel x) i)) := by decide

theorem single (x : Fin 16) : HasCycleAvoiding G {x} 9 := by
  refine ⟨cyc (sel x), cyc_inj _, fun i h => avoid x i ?_, fun i => ?_⟩
  · simpa [InClosedNbhd] using h
  · rw [finRotate_apply]
    exact cyc_adj _ i

theorem small (D : Finset (Fin 16)) (hD : D.card ≤ 1) : HasCycleAvoiding G D 9 := by
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp hD
  obtain ⟨f, hf, hav, hadj⟩ := single x
  refine ⟨f, hf, fun i h => hav i ?_, hadj⟩
  rcases h with h | ⟨u, hu, h⟩
  · exact Or.inl (hx h)
  · exact Or.inr ⟨u, hx hu, h⟩

theorem deg_sum : ∑ v, G.degree v = 36 := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  decide

theorem card_edges : Nat.card G.edgeSet = 18 := by
  have h := G.sum_degrees_eq_twice_card_edges
  rw [deg_sum] at h
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  omega

theorem conn : G.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  have hr : ∀ i j : Fin 16, G.Adj i j → G.Reachable 0 i → G.Reachable 0 j :=
    fun i j h r => r.trans h.reachable
  have r0 : G.Reachable 0 0 := SimpleGraph.Reachable.refl 0
  have r4 := hr 0 4 (by decide) r0
  have r8 := hr 0 8 (by decide) r0
  have r12 := hr 0 12 (by decide) r0
  have r5 := hr 4 5 (by decide) r4
  have r1 := hr 5 1 (by decide) r5
  have r9 := hr 8 9 (by decide) r8
  have r2 := hr 9 2 (by decide) r9
  have r13 := hr 12 13 (by decide) r12
  have r3 := hr 13 3 (by decide) r13
  have r10 := hr 1 10 (by decide) r1
  have r14 := hr 1 14 (by decide) r1
  have r6 := hr 2 6 (by decide) r2
  have r15 := hr 2 15 (by decide) r2
  have r7 := hr 6 7 (by decide) r6
  have r11 := hr 10 11 (by decide) r10
  intro w
  fin_cases w <;> assumption

theorem not_iso : ¬ IsoToCycle G 9 := by
  rintro ⟨e, -⟩
  have := Fintype.card_congr e
  simp at this

end BR.CycleIsoCE

open Boundless.Problems.Curated.CycleIsolationEdgeBound BR.CycleIsoCE in
theorem BR.solution : ¬ Goal := by
  intro h
  obtain ⟨D, hD, hc⟩ := h 9 16 (by norm_num) G conn not_iso
  rw [card_edges] at hc
  have h2 : (D.card : ℝ) < 2 := lt_of_le_of_lt hc (by norm_num)
  have h3 : D.card < 2 := by exact_mod_cast h2
  exact hD (small D (by omega))
