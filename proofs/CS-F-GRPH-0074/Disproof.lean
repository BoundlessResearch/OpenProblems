import Boundless.Problems.Curated.TriangleDegreeSumAboveTuran
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

namespace TriDegCex

open SimpleGraph

def w : Fin 17 → ℕ := ![107, 107, 107, 107, 107, 18, 18, 18, 18, 18, 49, 49, 49, 49, 49, 49, 329]

def adjLe (i j : ℕ) : Bool :=
  if i < 5 then (if j < 5 then false else if j < 10 then decide ((j - 5 + 5 - i) % 5 < 2) else true)
  else if i < 10 then j == 16
  else if i < 13 then j == i + 3
  else false

def adjB (i j : Fin 17) : Bool :=
  if i.val ≤ j.val then adjLe i.val j.val else adjLe j.val i.val

def Dtab : Fin 17 → ℕ :=
  ![659, 659, 659, 659, 659, 543, 543, 543, 543, 543, 584, 584, 584, 584, 584, 584, 625]

theorem adjB_symm : ∀ i j : Fin 17, adjB i j = adjB j i := by decide

theorem adjB_irrefl : ∀ i : Fin 17, adjB i i = false := by decide

theorem D_eq : ∀ i : Fin 17, (∑ j, if adjB i j then w j else 0) = Dtab i := by decide

theorem tri_le : ∀ i j l : Fin 17, adjB i j = true → adjB j l = true → adjB i l = true →
    Dtab i + Dtab j + Dtab l ≤ 1827 := by decide

theorem sum_w : (∑ i, w i) = 1248 := by decide

theorem sum_wD : (∑ i, w i * Dtab i) = 778756 := by decide

def H : SimpleGraph (Fin 17) where
  Adj i j := adjB i j = true
  symm := ⟨fun i j h => by rw [adjB_symm]; exact h⟩
  loopless := ⟨fun i h => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel H.Adj := fun i j => inferInstanceAs (Decidable (adjB i j = true))

abbrev V (t : ℕ) := Σ i : Fin 17, Fin (w i * t)

def B (t : ℕ) : SimpleGraph (V t) := H.comap Sigma.fst

instance (t : ℕ) : DecidableRel (B t).Adj := fun u v => inferInstanceAs (Decidable (H.Adj u.1 v.1))

theorem card_V (t : ℕ) : Fintype.card (V t) = 1248 * t := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_mul, sum_w]

theorem deg_B (t : ℕ) (v : V t) [Fintype ((B t).neighborSet v)] :
    (B t).degree v = t * Dtab v.1 := by
  classical
  rw [← card_neighborSet_eq_degree, ← D_eq, Finset.mul_sum]
  have e : (B t).neighborSet v ≃ Σ j : {j : Fin 17 // H.Adj v.1 j}, Fin (w j * t) :=
    { toFun := fun u => ⟨⟨u.1.1, u.2⟩, u.1.2⟩
      invFun := fun u => ⟨⟨u.1.1, u.2⟩, u.1.2⟩
      left_inv := fun u => rfl
      right_inv := fun u => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun j => H.Adj v.1 j)) (by simp)
    (fun j => w j * t), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : adjB v.1 j = true
  · have h2 : H.Adj v.1 j := h
    simp [h, h2, Nat.mul_comm]
  · have h2 : ¬ H.Adj v.1 j := h
    simp [h, h2]

theorem edges_B (t : ℕ) : 2 * (B t).edgeFinset.card = 778756 * t ^ 2 := by
  rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_sigma]
  simp only [deg_B, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  calc (∑ i, w i * t * (t * Dtab i)) = (∑ i, w i * Dtab i) * t ^ 2 := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    _ = 778756 * t ^ 2 := by rw [sum_wD]

theorem sqrt3_gt : (34641 / 20000 : ℝ) < Real.sqrt 3 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

end TriDegCex

open TriDegCex Boundless.Problems.Curated.TriangleDegreeSumAboveTuran in
theorem BR.solution : ¬ Boundless.Problems.Curated.TriangleDegreeSumAboveTuran.Goal := by
  intro hG
  obtain ⟨N, hN⟩ := hG (1 / 10000) (by norm_num)
  have ht : 1 ≤ N + 1 := Nat.le_add_left 1 N
  have hH := hN (1248 * (N + 1)) (by omega)
  let e := Fintype.equivFinOfCardEq (card_V (N + 1))
  let G : SimpleGraph (Fin (1248 * (N + 1))) := (B (N + 1)).comap e.symm
  let iso : G ≃g B (N + 1) := SimpleGraph.Iso.comap e.symm (B (N + 1))
  have hE : ∀ inst : Fintype G.edgeSet, 2 * (@SimpleGraph.edgeFinset _ G inst).card =
      778756 * (N + 1) ^ 2 := by
    intro inst
    classical
    rw [← edges_B (N + 1)]
    congr 1
    exact iso.card_edgeFinset_eq
  have hc : ∀ inst : Fintype G.edgeSet, (@SimpleGraph.edgeFinset _ G inst).card =
      389378 * (N + 1) ^ 2 := by
    intro inst; have := hE inst; omega
  obtain ⟨a, b, c, hab, hbc, hac, hle⟩ := hH G (by
    rw [hc _]
    push_cast
    have hpos : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
    nlinarith)
  have hdeg : ∀ (x : Fin (1248 * (N + 1))) (inst : Fintype (G.neighborSet x)),
      @SimpleGraph.degree _ G x inst = (N + 1) * Dtab (e.symm x).1 := by
    intro x inst
    have h := iso.degree_eq x
    rw [deg_B] at h
    have hx : iso x = e.symm x := rfl
    rw [hx] at h
    convert h.symm using 2
  have htri : Dtab (e.symm a).1 + Dtab (e.symm b).1 + Dtab (e.symm c).1 ≤ 1827 :=
    tri_le _ _ _ hab hbc hac
  rw [hdeg a _, hdeg b _, hdeg c _] at hle
  have h1 : ((N + 1) * Dtab (e.symm a).1 + (N + 1) * Dtab (e.symm b).1 +
      (N + 1) * Dtab (e.symm c).1 : ℕ) ≤ 1827 * (N + 1) := by
    rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ htri
  have h2 : (((N + 1) * Dtab (e.symm a).1 + (N + 1) * Dtab (e.symm b).1 +
      (N + 1) * Dtab (e.symm c).1 : ℕ) : ℝ) ≤ 1827 * ((N : ℝ) + 1) := by
    exact_mod_cast h1
  have hs := sqrt3_gt
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  push_cast at hle h2
  nlinarith
