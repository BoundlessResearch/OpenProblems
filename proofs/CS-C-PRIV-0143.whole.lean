import Boundless.Problems.Curated.MatrixMechanismRankReduction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
open Finset Boundless.Problems.Curated.MatrixMechanismRankReduction
namespace EdgeRepresentation
noncomputable section

variable {n r : ℕ}
def edges (e : Fin n ≃ Fin 64 × Fin 64) (i : Fin 64) (k : Fin n) : ℝ :=
  (if i = (e k).1 then 1 else 0) - (if i = (e k).2 then 1 else 0)

theorem cost (e : Fin n ≃ Fin 64 × Fin 64) (k : Fin n) : colL1 (edges e) k ≤ 2 := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    abs_sub (if i = (e k).1 then (1 : ℝ) else 0) (if i = (e k).2 then (1 : ℝ) else 0))
  apply le_trans h
  rw [sum_add_distrib]
  simp [abs_ite]
  norm_num

theorem diff_norm {m : ℕ} (A : Fin m → Fin n → ℝ) (u v w : Fin n) :
    ∑ i, (A i u - A i v + A i w)^2 =
    gram A u u + gram A v v + gram A w w - 2*gram A u v + 2*gram A u w - 2*gram A v w := by
  unfold gram
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib,
    ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem transfer {m : ℕ} (A : Fin m → Fin n → ℝ) (B : Fin r → Fin n → ℝ)
    (h : gram B = gram A) (u v w : Fin n) (hl : ∀ i, A i u = A i v - A i w) :
    ∀ i, B i u = B i v - B i w := by
  have hh : ∑ i, (B i u - B i v + B i w)^2 = 0 := by
    rw [diff_norm, h, ← diff_norm]
    exact sum_eq_zero fun i _ => by rw [hl]; ring
  intro i
  have h' := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (B j u - B j v + B j w))).mp hh i
    (mem_univ i)
  linarith [sq_eq_zero_iff.mp h']

def centered (e : Fin n ≃ Fin 64 × Fin 64) (B : Fin r → Fin n → ℝ)
    (i : Fin r) (a : Fin 64) : ℝ :=
  B i (e.symm (a,0)) - (∑ j : Fin 64, B i (e.symm (j,0)))/64

theorem centered_sum (e : Fin n ≃ Fin 64 × Fin 64) (B : Fin r → Fin n → ℝ) (i : Fin r) :
    ∑ a, centered e B i a = 0 := by
  unfold centered
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  norm_num
  ring

theorem represent (e : Fin n ≃ Fin 64 × Fin 64) (B : Fin r → Fin n → ℝ)
    (h : gram B = gram (edges e)) (i : Fin r) (a b : Fin 64) :
    B i (e.symm (a,b)) = centered e B i a - centered e B i b := by
  have he : ∀ j, edges e j (e.symm (a,b)) =
      edges e j (e.symm (a,0)) - edges e j (e.symm (b,0)) := by
    intro j
    simp only [edges, Equiv.apply_symm_apply]
    ring
  rw [transfer _ _ h _ _ _ he i]
  unfold centered
  ring

theorem pairBound (e : Fin n ≃ Fin 64 × Fin 64) (B : Fin r → Fin n → ℝ)
    (h : gram B = gram (edges e))
    (hc : ∀ k, ∃ k', colL1 B k ≤ colL1 (edges e) k') (a b : Fin 64) :
    ∑ i, |centered e B i a - centered e B i b| ≤ 2 := by
  obtain ⟨k,hk⟩ := hc (e.symm (a,b))
  have hu := hk.trans (cost e k)
  unfold colL1 at hu
  simp_rw [represent e B h] at hu
  exact hu

theorem rank_bound (e : Fin n ≃ Fin 64 × Fin 64) : HasRankLe (edges e) 63 := by
  let U : Fin 64 → Fin 63 → ℝ := fun i k =>
    if i = k.castSucc then 1 else if i = Fin.last 63 then -1 else 0
  let V : Fin 63 → Fin n → ℝ := fun k j => edges e k.castSucc j
  refine ⟨U, V, ?_⟩
  funext i j
  have hsum : ∑ k, edges e k j = 0 := by
    unfold edges
    rw [sum_sub_distrib]
    simp
  change (∑ k : Fin (63+1), edges e k j) = 0 at hsum
  rw [Fin.sum_univ_castSucc] at hsum
  refine Fin.lastCases ?_ (fun k => ?_) i
  · have hn : ∀ k : Fin 63, Fin.last 63 ≠ k.castSucc :=
      fun k => Ne.symm (Fin.castSucc_ne_last k)
    simp only [matMul, U, V, hn, ↓reduceIte, neg_one_mul, sum_neg_distrib]
    linarith
  · simp only [matMul, U, V, Fin.castSucc_inj, Fin.castSucc_ne_last,
      ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

theorem consequence (e : Fin n ≃ Fin 64 × Fin 64) (h : Goal) :
    ∃ r : ℕ, r ≤ 63 ∧ ∃ B : Fin r → Fin n → ℝ,
    gram B = gram (edges e) ∧
    ∀ a b, (∑ i, |centered e B i a - centered e B i b|) ≤ 2 := by
  classical
  have he : ∃ r, HasRankLe (edges e) r := ⟨63,rank_bound e⟩
  let r := Nat.find he
  have hr : HasRank (edges e) r := ⟨Nat.find_spec he, fun _ => Nat.find_min' he⟩
  obtain ⟨B, hg, hc⟩ := h _ _ r _ hr
  exact ⟨r,hr.2 _ (rank_bound e),B,hg,pairBound e B hg hc⟩

def coeff (a k : Fin 64) : ℝ := (if a=k then 1 else 0) - 1/64

theorem centered_lin (e : Fin n ≃ Fin 64 × Fin 64) (B : Fin r → Fin n → ℝ)
    (i : Fin r) (a : Fin 64) :
    centered e B i a = ∑ k, coeff a k * B i (e.symm (k,0)) := by
  simp only [centered, coeff, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum]
  ring

theorem averagedGram (e : Fin n ≃ Fin 64 × Fin 64) (B : Fin r → Fin n → ℝ)
    (a b : Fin 64) :
    (∑ i, centered e B i a * centered e B i b) =
    ∑ k : Fin 64, ∑ l : Fin 64, (coeff a k * coeff b l) * gram B (e.symm (k,0)) (e.symm (l,0)) := by
  simp_rw [centered_lin, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun k _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun l _ => ?_)
  unfold gram
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem centered_edge (e : Fin n ≃ Fin 64 × Fin 64) (i a : Fin 64) :
    centered e (edges e) i a = (if i=a then 1 else 0) - 1/64 := by
  simp only [centered, edges, Equiv.apply_symm_apply, sum_sub_distrib, sum_ite_eq,
    mem_univ, ↓reduceIte, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  push_cast
  ring

theorem centered_gram (e : Fin n ≃ Fin 64 × Fin 64) (B : Fin r → Fin n → ℝ)
    (h : gram B = gram (edges e)) (a b : Fin 64) :
    (∑ i, centered e B i a * centered e B i b) = (if a=b then 1 else 0) - 1/64 := by
  rw [averagedGram, h, ← averagedGram e (edges e) a b]
  simp_rw [centered_edge, sub_mul, mul_sub, sum_sub_distrib]
  simp [ite_mul, mul_ite, eq_comm]

end
end EdgeRepresentation
open Finset
namespace EdgeOrtho
noncomputable section
variable {r : ℕ}

def dot (x y : Fin 64 → ℝ) := ∑ a, x a*y a

theorem trace (q : Fin r → Fin 64 → ℝ)
    (hg : ∀ a b, ∑ i, q i a*q i b = (if a=b then 1 else 0) - 1/64) :
    ∑ i, dot (q i) (q i) = 63 := by
  unfold dot
  rw [sum_comm]
  simp_rw [hg]
  norm_num

theorem square (q : Fin r → Fin 64 → ℝ) (x : Fin 64 → ℝ)
    (hg : ∀ a b, ∑ i, q i a*q i b = (if a=b then 1 else 0) - 1/64)
    (hx : ∑ a, x a = 0) :
    ∑ i, (dot x (q i))^2 = dot x x := by
  have h : ∀ a, ∑ i, q i a * dot x (q i) = x a := by
    intro a
    unfold dot
    simp_rw [mul_sum]
    rw [sum_comm]
    have he : ∀ b, ∑ i, q i a * (x b * q i b) = x b * ((if a=b then 1 else 0) - 1/64) := by
      intro b
      rw [← hg a b, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    simp_rw [he, mul_sub, sum_sub_distrib, ← sum_mul]
    simp [hx, mul_ite]
  simp_rw [sq, show ∀ i, dot x (q i)*dot x (q i) =
      ∑ a, x a*(q i a*dot x (q i)) from fun i => by
        conv => lhs; lhs; unfold dot
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => mul_assoc _ _ _]
  rw [sum_comm]
  simp_rw [← mul_sum,h]
  rfl

theorem ortho (q : Fin r → Fin 64 → ℝ) (hr : r ≤ 63)
    (hg : ∀ a b, ∑ i, q i a*q i b = (if a=b then 1 else 0) - 1/64)
    (hz : ∀ i, ∑ a, q i a = 0) :
    r = 63 ∧ ∀ i j, dot (q i) (q j) = if i=j then 1 else 0 := by
  let F := fun i j => (dot (q i) (q j) - (if i=j then 1 else 0))^2
  have hsum : ∀ i, ∑ j, F i j = 1 - dot (q i) (q i) := by
    intro i
    simp only [F, sub_sq, sum_add_distrib, sum_sub_distrib, square q (q i) hg (hz i)]
    simp [mul_ite, ite_pow]
    ring
  have he : ∑ i, ∑ j, F i j = (r : ℝ)-63 := by
    simp_rw [hsum]
    rw [sum_sub_distrib, trace q hg]
    simp
  have hn : ∀ i j, 0 ≤ F i j := fun i j => sq_nonneg _
  have hp : ∀ i, 0 ≤ ∑ j, F i j := fun i => sum_nonneg (fun j _ => hn i j)
  have hle : (63 : ℝ) ≤ r := sub_nonneg.mp (he ▸ (sum_nonneg (s := univ) (fun i _ => hp i)))
  have hrr : r = 63 := le_antisymm hr (by exact_mod_cast hle)
  refine ⟨hrr, ?_⟩
  have hh : ∑ i, ∑ j, F i j = 0 := by rw [he,hrr]; norm_num
  intro i j
  have hi := (sum_eq_zero_iff_of_nonneg (fun k _ => hp k)).mp hh i (mem_univ i)
  have hj := (sum_eq_zero_iff_of_nonneg (fun k _ => hn i k)).mp hi j (mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
end
end EdgeOrtho
open Finset
namespace RankGeometry
variable {ι : Type} [DecidableEq ι]
noncomputable def row (s : Finset ι) (q : ι → ℝ) (i : ι) := ∑ j ∈ s, |q i - q j|
noncomputable def D (s : Finset ι) (q : ι → ℝ) := (∑ i ∈ s, row s q i) / 2

theorem range_bound (s : Finset ι) (q : ι → ℝ) {a b : ι} (ha : a ∈ s) (hb : b ∈ s) :
    ((s.card : ℝ)-1)*|q a-q b| ≤ D s q := by
  have hn : ∀ i, 0 ≤ row s q i := fun i => sum_nonneg fun j _ => abs_nonneg _
  have hd : 0 ≤ ∑ i ∈ s, row s q i := sum_nonneg fun i _ => hn i
  by_cases he : a = b
  · subst b
    simp only [sub_self, abs_zero, mul_zero, D]
    linarith
  let l := |q a-q b|
  have tri : ∀ i, l ≤ |q i-q a| + |q i-q b| := by
    intro i
    rw [abs_sub_comm (q i) (q a)]
    exact abs_sub_le _ _ _
  have hr : ∀ i, l ≤ row s q i := by
    intro i
    apply (tri i).trans
    have hs : ({a,b} : Finset ι) ⊆ s := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ha
      · exact hb
    have h := sum_le_sum_of_subset_of_nonneg (f := fun j => |q i-q j|) hs
      (fun j _ _ => abs_nonneg _)
    simpa [he, row] using h
  have hab : (s.card : ℝ)*l ≤ row s q a + row s q b := by
    have h := sum_le_sum (s := s) (fun i _ => tri i)
    rw [sum_const, nsmul_eq_mul, sum_add_distrib] at h
    unfold row
    simpa only [abs_sub_comm (q a), abs_sub_comm (q b)] using h
  have h1 : ∀ i, l + (if i = a then row s q a-l else 0) +
      (if i = b then row s q b-l else 0) ≤ row s q i := by
    intro i
    by_cases h : i = a
    · subst i
      simp [he]
    by_cases h' : i = b
    · subst i
      simp [Ne.symm he]
    simpa [h,h'] using hr i
  have h2 := sum_le_sum (s := s) (fun i _ => h1 i)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', ha, hb, ite_true] at h2
  change ((s.card : ℝ)-1)*l ≤ (∑ i ∈ s, row s q i) / 2
  linarith

omit [DecidableEq ι] in
theorem energy (s : Finset ι) (q : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, (q i - q j)^2 =
    2*((s.card : ℝ)*(∑ i ∈ s, q i^2) - (∑ i ∈ s, q i)^2) := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul, ← mul_sum]
  ring

theorem variance_bound (s : Finset ι) (q : ι → ℝ) :
    ((s.card : ℝ)-1)*((s.card : ℝ)*(∑ i ∈ s, q i^2) - (∑ i ∈ s, q i)^2) ≤ (D s q)^2 := by
  have h := sum_le_sum (s := s) (fun i hi => sum_le_sum (s := s) (fun j hj =>
    mul_le_mul_of_nonneg_right (range_bound s q hi hj) (abs_nonneg (q i-q j))))
  simp only [mul_assoc, ← sq, sq_abs, ← mul_sum] at h
  rw [energy] at h
  have e : (∑ i ∈ s, ∑ j ∈ s, |q i-q j|) = 2 * D s q := by
    unfold D row
    ring
  rw [e] at h
  linarith

theorem eraseD (s : Finset ι) (q : ι → ℝ) (a : ι) (ha : a ∈ s) :
    D s q = row s q a + D (s.erase a) q := by
  have h1 : ∀ i, row s q i = |q i-q a| + row (s.erase a) q i := fun i =>
    (add_sum_erase s (fun j => |q i-q j|) ha).symm
  have h2 : ∑ i ∈ s.erase a, |q i-q a| = row s q a := by
    rw [h1 a, sub_self, abs_zero, zero_add]
    exact sum_congr rfl (fun i _ => abs_sub_comm _ _)
  unfold D
  rw [← add_sum_erase s (row s q) ha, sum_congr (s₁ := s.erase a) rfl (fun i _ => h1 i),
    sum_add_distrib, h2]
  ring

theorem rowMax {q : Fin 64 → ℝ} (hcent : ∑ i, q i = 0)
    {a : Fin 64} (hmax : ∀ i, |q i| ≤ q a) : row univ q a = 64*q a := by
  unfold row
  rw [sum_congr rfl (fun i _ => abs_of_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (hmax i)))),
    sum_sub_distrib, hcent]
  norm_num

theorem peak {q : Fin 64 → ℝ} (hcent : ∑ i, q i = 0) (hunit : ∑ i, q i^2 = 1)
    {a : Fin 64} (hmax : ∀ i, |q i| ≤ q a) :
    64 ≤ 2*q a*D univ q := by
  have hor : ∀ i j, (q i-q j)^2 ≤ (2*q a)*|q i-q j| := by
    intro i j
    have h : |q i-q j| ≤ 2*q a := by linarith [abs_sub (q i) (q j), hmax i, hmax j]
    simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right h (abs_nonneg (q i-q j))
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => hor i j))
  rw [energy, hcent, hunit] at h
  simp only [← mul_sum, card_univ, Fintype.card_fin] at h
  unfold D row
  push_cast at h
  linarith

theorem residual {q : Fin 64 → ℝ} (hcent : ∑ i, q i = 0) (hunit : ∑ i, q i^2 = 1)
    {a : Fin 64} (hmax : ∀ i, |q i| ≤ q a) :
    62*(63 - 64*(q a)^2) ≤ (D univ q - 64*q a)^2 := by
  have h := variance_bound (univ.erase a) q
  have h0 : ∑ i ∈ univ.erase a, q i = -q a := by
    linarith [add_sum_erase univ q (mem_univ a)]
  have h1 : ∑ i ∈ univ.erase a, (q i)^2 = 1-(q a)^2 := by
    linarith [add_sum_erase univ (fun i => (q i)^2) (mem_univ a)]
  rw [h0, h1, card_erase_of_mem (mem_univ a)] at h
  norm_num at h
  rw [eraseD univ q a (mem_univ a), rowMax hcent hmax, add_sub_cancel_left]
  linarith

end RankGeometry

open Finset RankGeometry EdgeRepresentation EdgeOrtho
open Boundless.Problems.Curated.MatrixMechanismRankReduction
namespace EdgeEnd
noncomputable section
abbrev I := Fin 63
abbrev J := Fin 64

theorem dmin {x : J → ℝ} (hc : ∑ i, x i = 0) (hu : ∑ i, x i ^ 2 = 1) :
    12699/200 ≤ D univ x := by
  have hv := variance_bound univ x
  rw [hc,hu] at hv
  norm_num at hv
  have hn : 0 ≤ D univ x :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  nlinarith

theorem close {x : J → ℝ} (hc : ∑ i, x i = 0) (hu : ∑ i, x i ^ 2 = 1)
    {a : J} (hm : ∀ i, |x i| ≤ x a) (hd : D univ x ≤ 96)
    {b : ℝ} (hb : 0 ≤ b) (hs : b^2 = 63/64 - (x a)^2) :
    12699/200 + 16*b ≤ D univ x ∧ 12699/12800 - b ≤ x a := by
  have ht := le_trans (abs_nonneg _) (hm a)
  have ht' : 1/3 ≤ x a := by nlinarith [peak hc hu hm,mul_le_mul_of_nonneg_left hd ht]
  have hr : 0 ≤ D univ x - 64*x a := by
    rw [eraseD univ x a (mem_univ a),rowMax hc hm,add_sub_cancel_left]
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have h1 : 62*b ≤ D univ x - 64*x a := by
    nlinarith [residual hc hu hm, sq_nonneg b]
  have h2 : 12699/200 - 64*x a ≤ 46*b := by
    by_cases h : 12699/12800 ≤ x a
    · linarith
    have hp := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (le_of_not_ge h))
    have hsq : (12699/200-64*x a)^2 ≤ 2048*b^2 := by nlinarith
    nlinarith [sq_nonneg b]
  constructor <;> linarith

theorem totalD (q : I → J → ℝ) (hh : ∀ a b, (∑ i, |q i a - q i b|) ≤ 2) :
    (∑ i, D univ (q i)) ≤ 4032 := by
  have h : ∀ a : J, ∑ b : J, ∑ i : I, |q i a - q i b| ≤ 126 := by
    intro a
    have h' := sum_le_sum (s := univ) (fun b _ =>
      show (∑ i, |q i a-q i b|) ≤ (if a=b then (0 : ℝ) else 2) by
        by_cases e : a=b
        · simp [e]
        simpa [e] using hh a b)
    have he : ∀ b : J, (if a=b then (0 : ℝ) else 2) = 2-(if a=b then 2 else 0) := by
      intro b; split <;> norm_num
    simp_rw [he] at h'
    norm_num [sum_sub_distrib] at h'
    exact h'
  unfold D row
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_comm]
  have g : ∀ a : J, ∑ i : I, ∑ j : J, |q i a - q i j| ≤ 126 := by
    intro a; rw [sum_comm]; exact h a
  have t := sum_le_sum (s := univ) (fun a _ => g a)
  norm_num at t
  linarith

theorem closeness (q : I → J → ℝ) (a : I → J)
    (hc : ∀ i, ∑ j, q i j = 0) (hu : ∀ i, ∑ j, q i j ^ 2 = 1)
    (hm : ∀ i j, |q i j| ≤ q i (a i)) (hd : (∑ i, D univ (q i)) ≤ 4032)
    (hg : ∀ j, ∑ i, q i j ^ 2 = 63/64) :
    ∃ b : I → ℝ, (∑ i, b i) < 2 ∧ ∀ i, 0 ≤ b i ∧
      b i ^ 2 = 63/64 - (q i (a i))^2 ∧ 12699/12800 - b i ≤ q i (a i) := by
  let b := fun i => Real.sqrt (63/64 - (q i (a i))^2)
  have hs : ∀ i, b i ^ 2 = 63/64 - (q i (a i))^2 := by
    intro i
    apply Real.sq_sqrt
    rw [sub_nonneg, ← hg (a i)]
    exact single_le_sum (f := fun k => (q k (a i))^2) (fun k _ => sq_nonneg _) (mem_univ i)
  have h96 : ∀ i, D univ (q i) ≤ 96 := by
    intro i
    have h := sum_le_sum (s := univ.erase i) (fun j _ => dmin (hc j) (hu j))
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i)] at h
    norm_num at h
    linarith [add_sum_erase univ (fun j => D univ (q j)) (mem_univ i)]
  have hr := fun i => close (hc i) (hu i) (hm i) (h96 i) (Real.sqrt_nonneg _) (hs i)
  refine ⟨b, ?_, fun i => ⟨Real.sqrt_nonneg _,hs i,(hr i).2⟩⟩
  have ht := sum_le_sum (s := univ) (fun i _ => (hr i).1)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at ht
  norm_num at ht
  linarith

end
end EdgeEnd
open Finset
namespace Finish
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
abbrev I := Fin 63
abbrev J := Fin 64

theorem cs (s : Finset I) (x : I → ℝ) :
    (∑ i ∈ s, x i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, x i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) x

theorem impossible (q : I → J → ℝ) (a : I → J) (b : I → ℝ)
    (hc : ∀ i, ∑ j, q i j = 0)
    (hg : ∀ j, ∑ i, q i j ^ 2 = 63/64)
    (ht : ∑ i, b i < 2) (hb : ∀ i, 0 ≤ b i ∧ b i ^ 2 = 63/64 - (q i (a i))^2 ∧
      12699/12800 - b i ≤ q i (a i)) : False := by
  let s := univ.filter (fun i => b i ≤ 1/2)
  let t := univ.filter (fun i => ¬ b i ≤ 1/2)
  have hsize : s.card + t.card = 63 := by
    exact (card_filter_add_card_filter_not (s := univ) (fun i => b i ≤ 1/2)).trans
      (by simp)
  have hbt : (t.card : ℝ)*(1/2) < 2 := by
    have h := sum_le_sum (s := t) (fun i hi =>
      (le_of_not_ge (mem_filter.mp hi).2 : (1:ℝ)/2 ≤ b i))
    rw [sum_const,nsmul_eq_mul] at h
    exact lt_of_le_of_lt (h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => (hb i).1))) ht
  have hct : t.card < 4 := by exact_mod_cast (show (t.card : ℝ) < 4 by linarith)
  have hcs : 60 ≤ s.card := by omega
  have hsep : ∀ i ∈ s, (q i (a i))^2 ≥ 47/64 := by
    intro i hi
    have h := (mem_filter.mp hi).2
    nlinarith [(hb i).1,(hb i).2.1]
  have hinj : Set.InjOn a ↑s := by
    intro i hi j hj hij
    by_contra hne
    have h := sum_le_sum_of_subset_of_nonneg (s := ({i,j} : Finset I))
      (t := univ) (f := fun k => (q k (a j))^2) (subset_univ _) (fun k _ _ => sq_nonneg _)
    rw [hg] at h
    simp only [sum_insert (notMem_singleton.mpr hne), sum_singleton] at h
    have h' := hsep i hi
    rw [hij] at h'
    linarith [hsep j hj]
  let y := fun j => ∑ i, q i j
  have hy : ∑ j, y j = 0 := by
    unfold y; rw [sum_comm]; simp [hc]
  have hy8 : ∀ j, -8 ≤ y j := by
    intro j
    have h := cs univ (fun i => q i j)
    rw [hg] at h
    norm_num at h
    unfold y
    nlinarith only [h]
  have hp : ∀ i, 12699/12800 - 9*b i ≤ y (a i) := by
    intro i
    have h := cs (univ.erase i) (fun k => q k (a i))
    have he : ∑ k ∈ univ.erase i, (q k (a i))^2 = b i^2 := by
      rw [(hb i).2.1, ← hg]
      exact eq_sub_of_add_eq' (add_sum_erase univ (fun k => (q k (a i))^2) (mem_univ i))
    rw [he,card_erase_of_mem (mem_univ i)] at h
    norm_num only [card_univ, Fintype.card_fin, Nat.reduceSub, Nat.cast_ofNat] at h
    have hlo : -8*b i ≤ ∑ k ∈ univ.erase i, q k (a i) := by
      nlinarith only [h,(hb i).1,sq_nonneg (b i)]
    unfold y
    linarith [add_sum_erase univ (fun k => q k (a i)) (mem_univ i),(hb i).2.2]
  have hsub := sum_le_sum_of_subset_of_nonneg (s := s) (t := univ)
      (f := b) (subset_univ _) (fun i _ _ => (hb i).1)
  have hlow := sum_le_sum (s := s) (fun i _ => hp i)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_image hinj] at hlow
  have hhigh := sum_le_sum (s := (s.image a)ᶜ) (fun j _ => hy8 j)
  rw [sum_const,nsmul_eq_mul,card_compl,card_image_of_injOn hinj,Fintype.card_fin] at hhigh
  have h4 : ((64 - s.card : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show 64 - s.card ≤ 4 by omega)
  have h60 : (60 : ℝ) ≤ s.card := by exact_mod_cast hcs
  linarith [sum_add_sum_compl (s.image a) y]

end
end Finish
open Finset EdgeRepresentation EdgeOrtho
open Boundless.Problems.Curated.MatrixMechanismRankReduction
namespace Setup
abbrev I := Fin 63
abbrev J := Fin 64

theorem orient (f : J → ℝ) :
    ∃ (q : J → ℝ) (a : J), (∀ i, |q i| ≤ q a) ∧ (q = f ∨ q = -f) := by
  obtain ⟨a,_,h⟩ := exists_max_image (univ : Finset J) (fun i => |f i|) univ_nonempty
  by_cases hc : 0 ≤ f a
  · refine ⟨f,a,fun i => ?_,Or.inl rfl⟩
    simpa only [abs_of_nonneg hc] using h i (mem_univ i)
  · refine ⟨-f,a,fun i => ?_,Or.inr rfl⟩
    simp only [Pi.neg_apply,abs_neg]
    simpa only [abs_of_neg (lt_of_not_ge hc)] using h i (mem_univ i)

theorem extractQ (h : Goal) :
    ∃ (q : I → J → ℝ) (a : I → J), (∀ i j, |q i j| ≤ q i (a i)) ∧
    (∀ i, ∑ j, q i j = 0) ∧ (∀ i, ∑ j, q i j ^ 2 = 1) ∧
    (∀ j, ∑ i, q i j ^ 2 = 63/64) ∧ (∀ j k, (∑ i, |q i j - q i k|) ≤ 2) := by
  classical
  let e := (Fintype.equivFin (J × J)).symm
  obtain ⟨r, hr, B, hg, hp⟩ := consequence e h
  obtain ⟨hr',ho⟩ := ortho (centered e B) hr (centered_gram e B hg) (centered_sum e B)
  subst r
  choose q a hm hsign using (fun i => orient (centered e B i))
  have hsq : ∀ i j, q i j^2 = centered e B i j * centered e B i j := by
    intro i j
    rcases hsign i with hq|hq <;> simp [hq,sq]
  refine ⟨q,a,hm,?_,?_,?_,?_⟩
  · intro i
    rcases hsign i with hq|hq <;> simp [hq,centered_sum]
  · intro i
    simp_rw [hsq]
    simpa only [dot, ↓reduceIte] using ho i i
  · intro j
    simp_rw [hsq]
    have hu := centered_gram e B hg j j
    norm_num at hu
    exact hu
  · intro j k
    have hh : ∀ i, |q i j - q i k| = |centered e B i j - centered e B i k| := by
      intro i
      rcases hsign i with hq|hq
      · rw [hq]
      · rw [hq,Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
    simp_rw [hh]
    exact hp j k
end Setup
theorem BR.solution : ¬ Boundless.Problems.Curated.MatrixMechanismRankReduction.Goal := by
  intro h
  obtain ⟨q,a,hm,hc,hu,hg,hp⟩ := Setup.extractQ h
  obtain ⟨b,ht,hb⟩ := EdgeEnd.closeness q a hc hu hm (EdgeEnd.totalD q hp) hg
  exact Finish.impossible q a b hc hg ht hb
