import Boundless.Problems.Curated.IsEveryLaplacian11DiagonalizableGraphRegul
import Mathlib.Tactic
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace BR.CS_F_GRPH_0630
open Boundless.Problems.Curated.PmOneLaplacianRegular
open Matrix
open scoped BigOperators
def adjB (i j : Fin 16) : Bool :=
  if i = j then false else
  if i.val / 8 ≠ j.val / 8 then true else
  if i.val < 8 then !([2,3,4].contains ((i.val % 8) ^^^ (j.val % 8)))
  else !([1,2,3,4].contains ((i.val % 8) ^^^ (j.val % 8)))
theorem adj_sym : ∀ i j : Fin 16, adjB i j = adjB j i := by decide
theorem adj_irrefl : ∀ i : Fin 16, adjB i i = false := by decide
def G : SimpleGraph (Fin 16) where
  Adj i j := adjB i j = true
  symm := ⟨by intro i j h; rw [←adj_sym i j]; exact h⟩
  loopless := ⟨by intro i h; rw [adj_irrefl] at h; contradiction⟩
instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (adjB i j = true))
theorem cross : ∀ i j : Fin 16, i.val / 8 ≠ j.val / 8 → G.Adj i j := by decide
theorem G_connected : G.Connected := by
  constructor
  · intro u v
    by_cases h:u.val/8 ≠ v.val/8
    · exact (cross u v h).reachable
    · by_cases hu:u.val < 8
      · have huv : v.val < 8 := by omega
        exact (cross u 8 (by omega)).reachable.trans (cross 8 v (by omega)).reachable
      · have huv : ¬ v.val < 8 := by omega
        exact (cross u 0 (by omega)).reachable.trans (cross 0 v (by omega)).reachable
def degB (i:Fin 16):Nat := (Finset.univ.filter (fun j=>adjB i j=true)).card
theorem degB_exact : ∀ i : Fin 16, degB i = if i.val < 8 then 12 else 11 := by decide
theorem deg_exact (i:Fin 16):deg G i = if i.val < 8 then 12 else 11 := by
  rw [←degB_exact i]
  unfold deg degB
  apply congrArg Finset.card
  exact @Finset.filter_congr (Fin 16) (fun j=>G.Adj i j) (fun j=>adjB i j = true)
    (fun j=>Classical.propDecidable (G.Adj i j)) (fun j=>inferInstanceAs (Decidable (adjB i j=true)))
    Finset.univ (fun j _=>Iff.rfl)
def L0 : Matrix (Fin 16) (Fin 16) ℤ := fun i j =>
  if i=j then if i.val<8 then 12 else 11
  else if adjB i j then -1 else 0
def P0 : Matrix (Fin 16) (Fin 16) ℤ := fun i j =>
  (([
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1],
    [1, 1, -1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1],
    [1, 1, 1, 1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, -1, -1],
    [1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1],
    [1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1],
    [1, 1, -1, -1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1],
    [1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1],
    [1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, -1],
    [1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1],
    [1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1],
    [1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1],
    [1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, -1, -1, 1],
    [1, -1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1],
    [1, -1, -1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1]] : List (List ℤ)).getD i.val []).getD j.val 0
def Q0 : Matrix (Fin 16) (Fin 16) ℤ := fun i j =>
  (([
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1],
    [-1, -1, 1, -3, 1, 1, 3, -1, 1, 1, 1, 1, -1, -1, -1, -1],
    [3, -1, 1, 1, 1, -3, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1],
    [2, -2, -2, 2, 2, -2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, 2, 2, -2, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 3, -1, -1, 3, -1, -1, -1, -1, -1, 3, -1, -1, -1, 3, -1],
    [3, -1, -1, -1, -1, 3, -1, -1, -3, 1, 1, 1, -3, 1, 1, 1],
    [2, -2, 2, -2, -2, 2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, -2, -2, 2, -2, 2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -2, -2, 2, 2, -2, -2],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, 2, 2, -2, -2, 2],
    [1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 3, -1, 1, 1, -3, 1],
    [1, 1, -1, -1, -1, -1, 1, 1, -3, 1, 1, 1, 3, -1, -1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -2, -2, -2, -2, 2, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, 2, -2, 2, 2, -2]] : List (List ℤ)).getD i.val []).getD j.val 0
def scale : ℤ := 16
def eig0 (j:Fin 16):ℤ := ([0, 16, 14, 14, 14, 14, 12, 12, 12, 12, 12, 12, 10, 10, 10, 10] : List ℤ).getD j.val 0
theorem signsB : ∀ i j : Fin 16, ((P0 i j == -1) || (P0 i j == 1)) = true := by decide
theorem signs : ∀ i j : Fin 16, P0 i j = -1 ∨ P0 i j = 1 := by
  intro i j
  simpa using signsB i j
theorem lp_certificate : ∀ i j : Fin 16,
    (L0 * P0) i j = (P0 * diagonal eig0) i j := by decide
theorem inv_certificate : ∀ i j : Fin 16,
    (P0 * Q0) i j = (scale • (1 : Matrix (Fin 16) (Fin 16) ℤ)) i j := by decide

def PR : Matrix (Fin 16) (Fin 16) ℝ := P0.map (Int.castRingHom ℝ)
def QR : Matrix (Fin 16) (Fin 16) ℝ := Q0.map (Int.castRingHom ℝ)
def eigR (j:Fin 16):ℝ := eig0 j

theorem lap_eq : laplacian G = L0.map (Int.castRingHom ℝ) := by
  ext i j
  by_cases h:i=j
  · subst j
    simp [laplacian,L0,deg_exact]
  · cases hh:adjB i j <;> simp [laplacian,L0,G,h,hh]

theorem eig_eq : laplacian G * PR = PR * diagonal eigR := by
  rw [lap_eq]
  have hh : L0 * P0 = P0 * diagonal eig0 := Matrix.ext lp_certificate
  calc
    _ = (L0 * P0).map (Int.castRingHom ℝ) := (Matrix.map_mul (f:=Int.castRingHom ℝ)).symm
    _ = (P0 * diagonal eig0).map (Int.castRingHom ℝ) := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℤ => M.map (Int.castRingHom ℝ)) hh
    _ = _ := by
      rw [Matrix.map_mul (f:=Int.castRingHom ℝ), Matrix.diagonal_map (map_zero (Int.castRingHom ℝ))]
      rfl

theorem inv_eq : PR * QR = (scale : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
  have hh : P0 * Q0 = scale • (1 : Matrix (Fin 16) (Fin 16) ℤ) := Matrix.ext inv_certificate
  calc
    _ = (P0 * Q0).map (Int.castRingHom ℝ) := (Matrix.map_mul (f:=Int.castRingHom ℝ)).symm
    _ = (scale • (1 : Matrix (Fin 16) (Fin 16) ℤ)).map (Int.castRingHom ℝ) := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℤ => M.map (Int.castRingHom ℝ)) hh
    _ = _ := by
      rw [Matrix.map_smul' (Int.castRingHom ℝ) scale (1 : Matrix (Fin 16) (Fin 16) ℤ)
        (fun a b => map_mul (Int.castRingHom ℝ) a b)]
      rw [Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)]
      rfl

theorem det_PR : PR.det ≠ 0 := by
  intro hz
  have h := congrArg Matrix.det inv_eq
  rw [Matrix.det_mul,hz,zero_mul,Matrix.det_smul,Matrix.det_one,mul_one] at h
  norm_num [scale] at h

theorem diagG : IsPmOneLaplacianDiag G := by
  refine ⟨PR,eigR,?_,det_PR,eig_eq⟩
  intro i j
  rcases signs i j with h|h
  · left; simp [PR,h]
  · right; simp [PR,h]

theorem refutation : ¬ Goal := by
  intro h
  have he := h 16 G G_connected diagG 0 8
  rw [deg_exact,deg_exact] at he
  norm_num at he
end BR.CS_F_GRPH_0630
theorem BR.solution : ¬ Boundless.Problems.Curated.PmOneLaplacianRegular.Goal := BR.CS_F_GRPH_0630.refutation
