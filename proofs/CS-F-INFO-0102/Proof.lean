import Boundless.Problems.Curated.MDSArrayRepairBandwidthVsIO
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

open Boundless.Problems.Curated.MDSArrayRepairBandwidthVsIO Matrix

namespace BR.INFO0102

abbrev K := ZMod 3

def F3 : FinField 3 where
  zero := 0
  one := 1
  add := fun a b => a + b
  mul := fun a b => a * b
  neg := fun a => -a
  inv := fun a => a
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

/-- The identification `Fin 3 = ZMod 3`, kept opaque so that `simp` treats it as an atom. -/
def k (a : Fin 3) : K := a
/-- Its inverse. -/
def kinv (a : K) : Fin 3 := a

theorem k_add (a b : Fin 3) : k (F3.add a b) = k a + k b := by revert a b; decide
theorem k_mul (a b : Fin 3) : k (F3.mul a b) = k a * k b := by revert a b; decide
theorem k_zero : k F3.zero = 0 := by decide
theorem k_kinv (a : K) : k (kinv a) = a := by revert a; decide
theorem k_inj {a b : Fin 3} (h : k a = k b) : a = b := by revert a b; decide

theorem finSum_eq (d : ℕ) (f : Fin d → Fin 3) :
    k (finSum F3 d f) = ∑ i, k (f i) := by
  induction d with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]; exact k_zero
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, ← ih (fun i => f i.castSucc), finSum, k_add]
    rfl

theorem matVecMul_eq {m n : ℕ} (A : Fin m → Fin n → Fin 3) (v : Fin n → Fin 3) (i : Fin m) :
    k (matVecMul F3 A v i) =
      ((Matrix.of fun a b => k (A a b)) *ᵥ (fun t => k (v t))) i := by
  rw [matVecMul, finSum_eq]
  simp [k_mul, Matrix.mulVec, dotProduct]

theorem matMul_eq {m p n : ℕ} (A : Fin m → Fin p → Fin 3) (B : Fin p → Fin n → Fin 3)
    (i : Fin m) (j : Fin n) :
    k (matMul F3 A B i j) =
      ((Matrix.of fun a b => k (A a b)) * (Matrix.of fun a b => k (B a b))) i j := by
  rw [matMul, finSum_eq]
  simp [k_mul, Matrix.mul_apply]

variable (H : Fin 5 → Fin (2 * 2) → Fin 2 → Fin 3)

def Hm (j : Fin 5) : Matrix (Fin (2 * 2)) (Fin 2) K := Matrix.of fun r c => k (H j r c)

def col (j : Fin 5) (c : Fin 2) : Fin (2 * 2) → K := fun r => k (H j r c)

def Mm (M : Fin 2 → Fin (2 * 2) → Fin 3) : Matrix (Fin 2) (Fin (2 * 2)) K :=
  Matrix.of fun a s => k (M a s)

theorem Hm_mulVec (j : Fin 5) (x : Fin 2 → K) :
    Hm H j *ᵥ x = x 0 • col H j 0 + x 1 • col H j 1 := by
  ext r
  simp [Hm, col, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem mds_sum (a b : Fin 5) (hab : a ≠ b) (v : Fin 5 → Fin 2 → Fin 3) (row : Fin (2 * 2)) :
    k (finSum F3 5 (fun j => if j ∈ ({a, b} : Finset (Fin 5)) then
        matVecMul F3 (H j) (v j) row else F3.zero))
      = (Hm H a *ᵥ (fun t => k (v a t))) row + (Hm H b *ᵥ (fun t => k (v b t))) row := by
  rw [finSum_eq]
  have : ∀ j, k (if j ∈ ({a, b} : Finset (Fin 5)) then matVecMul F3 (H j) (v j) row
      else F3.zero) = if j ∈ ({a, b} : Finset (Fin 5)) then k (matVecMul F3 (H j) (v j) row)
      else 0 := by
    intro j; split_ifs <;> simp [k_zero]
  simp only [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hab, matVecMul_eq, matVecMul_eq]
  rfl

theorem indep (hH : IsMDSArrayCode F3 2 2 5 H) {a b : Fin 5} (hab : a ≠ b) (x y : Fin 2 → K)
    (h : Hm H a *ᵥ x + Hm H b *ᵥ y = 0) : x = 0 ∧ y = 0 := by
  classical
  let v : Fin 5 → Fin 2 → Fin 3 := fun j => if j = a then (fun t => kinv (x t))
    else if j = b then (fun t => kinv (y t)) else fun _ => F3.zero
  have hva : (fun t => k (v a t)) = x := by funext t; simp [v, k_kinv]
  have hvb : (fun t => k (v b t)) = y := by funext t; simp [v, hab.symm, k_kinv]
  have hv : ∀ row : Fin (2 * 2), finSum F3 5 (fun j => if j ∈ ({a, b} : Finset (Fin 5)) then
      matVecMul F3 (H j) (v j) row else F3.zero) = F3.zero := by
    intro row
    apply k_inj
    rw [mds_sum H a b hab v row, hva, hvb, k_zero]
    have h1 := congrFun h row
    simpa only [Pi.add_apply, Pi.zero_apply] using h1
  have := hH {a, b} (Finset.card_pair hab) v hv
  constructor
  · funext t
    have h2 := congrArg k (this a (by simp) t)
    rw [k_zero] at h2
    rw [← hva]; exact h2
  · funext t
    have h2 := congrArg k (this b (by simp) t)
    rw [k_zero] at h2
    rw [← hvb]; exact h2

theorem indep4 (hH : IsMDSArrayCode F3 2 2 5 H) {a b : Fin 5} (hab : a ≠ b) (x0 x1 y0 y1 : K)
    (h : x0 • col H a 0 + x1 • col H a 1 + y0 • col H b 0 + y1 • col H b 1 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ y0 = 0 ∧ y1 = 0 := by
  have := indep H hH hab ![x0, x1] ![y0, y1] (by
    rw [Hm_mulVec, Hm_mulVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← h]; abel)
  obtain ⟨h1, h2⟩ := this
  have a0 := congrFun h1 0
  have a1 := congrFun h1 1
  have b0 := congrFun h2 0
  have b1 := congrFun h2 1
  simp at a0 a1 b0 b1
  exact ⟨a0, a1, b0, b1⟩

theorem indep2 (hH : IsMDSArrayCode F3 2 2 5 H) {a b : Fin 5} (hab : a ≠ b) (c d : Fin 2)
    (s t : K) (h : s • col H a c + t • col H b d = 0) : s = 0 ∧ t = 0 := by
  fin_cases c <;> fin_cases d
  · have := indep4 H hH hab s 0 t 0 (by simpa using h); tauto
  · have := indep4 H hH hab s 0 0 t (by simpa using h); tauto
  · have := indep4 H hH hab 0 s t 0 (by simpa using h); tauto
  · have := indep4 H hH hab 0 s 0 t (by simpa using h); tauto

theorem indep4' (hH : IsMDSArrayCode F3 2 2 5 H) {a b : Fin 5} (hab : a ≠ b)
    (α α' β β' : Fin 2) (hα : α ≠ α') (hβ : β ≠ β') (s t u w : K)
    (h : s • col H a α + t • col H a α' + u • col H b β + w • col H b β' = 0) :
    s = 0 ∧ t = 0 ∧ u = 0 ∧ w = 0 := by
  fin_cases α <;> fin_cases α' <;> fin_cases β <;> fin_cases β' <;> simp at hα hβ
  · exact indep4 H hH hab s t u w h
  · have := indep4 H hH hab s t w u (by rw [← h]; simp; abel); tauto
  · have := indep4 H hH hab t s u w (by rw [← h]; simp; abel); tauto
  · have := indep4 H hH hab t s w u (by rw [← h]; simp; abel); tauto

theorem inv_inj {i : Fin 5} {Mi : Fin 2 → Fin (2 * 2) → Fin 3} (hR : RepairsNode F3 H i Mi)
    (g : Fin 2 → K) (hg : Mm Mi *ᵥ (Hm H i *ᵥ g) = 0) : g = 0 := by
  have e2 : (Matrix.of fun a b => k (matMul F3 Mi (H i) a b)) = Mm Mi * Hm H i := by
    ext a b; exact matMul_eq Mi (H i) a b
  have key : ∀ r : Fin 2, matVecMul F3 (matMul F3 Mi (H i)) (fun t => kinv (g t)) r
      = F3.zero := by
    intro r
    apply k_inj
    rw [matVecMul_eq, e2, k_zero]
    simp only [k_kinv]
    rw [← Matrix.mulVec_mulVec]
    exact congrFun hg r
  funext t
  have := congrArg k (hR _ key t)
  rwa [k_kinv, k_zero] at this

theorem own_col {i : Fin 5} {Mi : Fin 2 → Fin (2 * 2) → Fin 3} (hR : RepairsNode F3 H i Mi)
    (γ : Fin 2) : Mm Mi *ᵥ col H i γ ≠ 0 := by
  intro h
  have := inv_inj H hR (Pi.single γ 1) (by
    rw [Hm_mulVec]
    fin_cases γ <;> simpa using h)
  have := congrFun this γ
  simp at this

theorem dep3 {i : Fin 5} {Mi : Fin 2 → Fin (2 * 2) → Fin 3} (hR : RepairsNode F3 H i Mi)
    (u v w : Fin (2 * 2) → K) (hu : Mm Mi *ᵥ u = 0) (hv : Mm Mi *ᵥ v = 0)
    (hw : Mm Mi *ᵥ w = 0) :
    ∃ a b e : K, ¬ (a = 0 ∧ b = 0 ∧ e = 0) ∧ a • u + b • v + e • w = 0 := by
  let x : Fin 5 → (Fin (2 * 2) → K) := ![u, v, w, col H i 0, col H i 1]
  have hni : ¬ LinearIndependent K x := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fin_fun] at this
    simp at this
  obtain ⟨g, hg, t, ht⟩ := Fintype.not_linearIndependent_iff.mp hni
  rw [Fin.sum_univ_five] at hg
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons] at hg
  have e : g 3 • col H i 0 + g 4 • col H i 1 = -(g 0 • u + g 1 • v + g 2 • w) := by
    rw [eq_neg_iff_add_eq_zero, ← hg]; abel
  have h34 := inv_inj H hR ![g 3, g 4] (by
    rw [Hm_mulVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv, hw]
    simp)
  have g3 : g 3 = 0 := by simpa using congrFun h34 0
  have g4 : g 4 = 0 := by simpa using congrFun h34 1
  refine ⟨g 0, g 1, g 2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    fin_cases t <;> simp_all
  · rw [g3, g4] at hg; simpa using hg


variable (M : Fin 5 → Fin 2 → Fin (2 * 2) → Fin 3)

theorem caseA (hH : IsMDSArrayCode F3 2 2 5 H) {i k j m : Fin 5}
    (hRi : RepairsNode F3 H i (M i)) (hRk : RepairsNode F3 H k (M k)) (hjm : j ≠ m)
    (c α γ : Fin 2) (hi : Mm (M i) *ᵥ col H j c = 0) (hk : Mm (M k) *ᵥ col H j c = 0)
    (hiα : Mm (M i) *ᵥ col H m α = 0) (hkα : Mm (M k) *ᵥ col H m α = 0)
    (hkγ : Mm (M k) *ᵥ col H i γ = 0) : False := by
  obtain ⟨a, b, e, hne, h⟩ := dep3 H hRk _ _ _ hk hkα hkγ
  by_cases he : e = 0
  · subst he
    simp only [zero_smul, add_zero] at h
    have := indep2 H hH hjm c α a b h
    tauto
  · have h3 : Mm (M i) *ᵥ (a • col H j c + b • col H m α + e • col H i γ) = 0 := by
      rw [h]; simp
    rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, hi, hiα] at h3
    simp only [smul_zero, zero_add, smul_eq_zero] at h3
    rcases h3 with h3 | h3
    · exact he h3
    · exact own_col H hRi γ h3

theorem caseC (hH : IsMDSArrayCode F3 2 2 5 H) {i k j m1 m2 : Fin 5}
    (hRi : RepairsNode F3 H i (M i)) (hRk : RepairsNode F3 H k (M k))
    (hj1 : j ≠ m1) (h12 : m1 ≠ m2)
    (c α α' β β' : Fin 2) (hα : α ≠ α') (hβ : β ≠ β')
    (hi : Mm (M i) *ᵥ col H j c = 0) (hk : Mm (M k) *ᵥ col H j c = 0)
    (hi1 : Mm (M i) *ᵥ col H m1 α = 0) (hk1 : Mm (M k) *ᵥ col H m1 α' = 0)
    (hi2 : Mm (M i) *ᵥ col H m2 β = 0) (hk2 : Mm (M k) *ᵥ col H m2 β' = 0) : False := by
  obtain ⟨a, b, e, hne, h1⟩ := dep3 H hRi _ _ _ hi hi1 hi2
  obtain ⟨a', b', e', hne', h2⟩ := dep3 H hRk _ _ _ hk hk1 hk2
  have hc : (a' * b) • col H m1 α + (-(a * b')) • col H m1 α' + (a' * e) • col H m2 β
      + (-(a * e')) • col H m2 β' = 0 := by
    linear_combination (norm := module) a' • h1 - a • h2
  obtain ⟨s1, s2, s3, s4⟩ := indep4' H hH h12 α α' β β' hα hβ _ _ _ _ hc
  by_cases ha : a = 0
  · subst ha
    simp only [zero_smul, zero_add] at h1
    have := indep2 H hH h12 α β b e h1
    tauto
  · have hb' : b' = 0 := by
      simpa [ha] using s2
    have he' : e' = 0 := by
      simpa [ha] using s4
    subst hb' he'
    simp only [zero_smul, add_zero] at h2
    have := indep2 H hH hj1 c α a' 0 (by simpa using h2)
    tauto

theorem core (hH : IsMDSArrayCode F3 2 2 5 H) (hR : ∀ i, RepairsNode F3 H i (M i))
    (hex : ∀ a b : Fin 5, a ≠ b → ∃ c, Mm (M a) *ᵥ col H b c = 0)
    {i k j m1 m2 : Fin 5} (hik : i ≠ k) (hj1 : j ≠ m1) (hj2 : j ≠ m2) (h12 : m1 ≠ m2)
    (him1 : i ≠ m1) (him2 : i ≠ m2) (hkm1 : k ≠ m1) (hkm2 : k ≠ m2)
    (c : Fin 2) (hi : Mm (M i) *ᵥ col H j c = 0) (hk : Mm (M k) *ᵥ col H j c = 0) : False := by
  obtain ⟨α, hα⟩ := hex i m1 him1
  obtain ⟨α', hα'⟩ := hex k m1 hkm1
  obtain ⟨β, hβ⟩ := hex i m2 him2
  obtain ⟨β', hβ'⟩ := hex k m2 hkm2
  obtain ⟨γ, hγ⟩ := hex k i hik.symm
  by_cases e1 : α = α'
  · subst e1
    exact caseA H M hH (hR i) (hR k) hj1 c α γ hi hk hα hα' hγ
  by_cases e2 : β = β'
  · subst e2
    exact caseA H M hH (hR i) (hR k) hj2 c β γ hi hk hβ hβ' hγ
  exact caseC H M hH (hR i) (hR k) hj1 h12 c α α' β β' e1 e2 hi hk hα hα' hβ hβ'

theorem nzCols_two (A : Fin 2 → Fin 2 → Fin 3) :
    nzCols F3 A = (if A 0 0 = 0 ∧ A 1 0 = 0 then 0 else 1)
      + (if A 0 1 = 0 ∧ A 1 1 = 0 then 0 else 1) := by
  have key : ∀ a b c d : Fin 3, nzCols F3 (fun r s => ![![a, b], ![c, d]] r s)
      = (if a = 0 ∧ c = 0 then 0 else 1) + (if b = 0 ∧ d = 0 then 0 else 1) := by decide
  have hA : A = fun r s => ![![A 0 0, A 0 1], ![A 1 0, A 1 1]] r s := by
    funext r s; fin_cases r <;> fin_cases s <;> rfl
  conv_lhs => rw [hA]
  exact key _ _ _ _

theorem k_eq_zero (a : Fin 3) : k a = 0 ↔ a = 0 := by revert a; decide

theorem colkill (i j : Fin 5) (c : Fin 2) :
    (matMul F3 (M i) (H j) 0 c = 0 ∧ matMul F3 (M i) (H j) 1 c = 0)
      ↔ Mm (M i) *ᵥ col H j c = 0 := by
  have e : ∀ r, k (matMul F3 (M i) (H j) r c) = (Mm (M i) *ᵥ col H j c) r := by
    intro r
    rw [matMul_eq]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Mm, col]
  constructor
  · rintro ⟨h0, h1⟩
    funext r
    rw [← e]
    fin_cases r
    · show k (matMul F3 (M i) (H j) 0 c) = 0
      rw [h0]; rfl
    · show k (matMul F3 (M i) (H j) 1 c) = 0
      rw [h1]; rfl
  · intro h
    constructor
    · rw [← k_eq_zero, e, h]; rfl
    · rw [← k_eq_zero, e, h]; rfl

theorem four (a b c d : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2)
    (h1 : a = 0 → b = 2 ∧ c = 2 ∧ d = 2) (h2 : b = 0 → a = 2 ∧ c = 2 ∧ d = 2)
    (h3 : c = 0 → a = 2 ∧ b = 2 ∧ d = 2) (h4 : d = 0 → a = 2 ∧ b = 2 ∧ c = 2) :
    4 ≤ a + b + c + d ∧ (a + b + c + d = 4 → a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) := by
  omega

theorem list_sum5 (f : Fin 5 → ℕ) : ((List.finRange 5).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [List.finRange_succ]
  ring

theorem io_eq (f : Fin 5 → ℕ) (i : Fin 5) :
    (((List.finRange 5).filter (fun j => decide (j ≠ i))).map f).sum + f i
      = f 0 + f 1 + f 2 + f 3 + f 4 := by
  fin_cases i <;> simp [List.finRange_succ] <;> ring

theorem partB : ∀ H : Fin 5 → Fin (2 * 2) → Fin 2 → Fin 3,
    IsMDSArrayCode F3 2 2 5 H → ¬ AttainsIMBoundIO F3 2 2 5 H := by
  intro H hH ⟨M, hR, hsum⟩
  obtain ⟨nz, hnzdef⟩ : ∃ f : Fin 5 → Fin 5 → ℕ,
      f = fun i j => nzCols F3 (matMul F3 (M i) (H j)) := ⟨_, rfl⟩
  have hnz : ∀ i j, nz i j = (if Mm (M i) *ᵥ col H j 0 = 0 then 0 else 1)
      + (if Mm (M i) *ᵥ col H j 1 = 0 then 0 else 1) := by
    intro i j
    rw [hnzdef]
    show nzCols F3 (matMul F3 (M i) (H j)) = _
    rw [nzCols_two]
    simp only [colkill]
  have hle : ∀ i j, nz i j ≤ 2 := by
    intro i j; rw [hnz]; split_ifs <;> omega
  have hS1 : ∀ i j l : Fin 5, i ≠ j → i ≠ l → j ≠ l → nz i j = 0 → nz i l = 2 := by
    intro i j l hij hil hjl h0
    rw [hnz] at h0
    have k0 : Mm (M i) *ᵥ col H j 0 = 0 := by by_contra hc; simp [hc] at h0
    have k1 : Mm (M i) *ᵥ col H j 1 = 0 := by by_contra hc; simp [hc] at h0
    have nk : ∀ c, Mm (M i) *ᵥ col H l c ≠ 0 := by
      intro c hc
      obtain ⟨a, b, e, hne, h⟩ := dep3 H (hR i) _ _ _ k0 k1 hc
      fin_cases c
      · have := indep4 H hH hjl a b e 0 (by simpa using h); tauto
      · have := indep4 H hH hjl a b 0 e (by simpa using h); tauto
    rw [hnz]
    simp [nk]
  have hIO : ∀ i, repairIO F3 H i (M i) + nz i i = nz i 0 + nz i 1 + nz i 2 + nz i 3 + nz i 4 :=
    fun i => by rw [hnzdef]; exact io_eq _ i
  have hs : ((List.finRange 5).map (fun i => repairIO F3 H i (M i))).sum = 20 := by
    have : imBound 3 2 2 5 = 4 := by decide
    have h20 : (((List.finRange 5).map (fun i => repairIO F3 H i (M i))).sum : ℤ) = 20 := by
      rw [hsum, this]; norm_num
    exact_mod_cast h20
  rw [list_sum5] at hs
  have q0 := four (nz 0 1) (nz 0 2) (nz 0 3) (nz 0 4) (hle 0 1) (hle 0 2) (hle 0 3) (hle 0 4)
      (fun h => ⟨hS1 0 1 2 (by decide) (by decide) (by decide) h, hS1 0 1 3 (by decide) (by decide) (by decide) h, hS1 0 1 4 (by decide) (by decide) (by decide) h⟩)
      (fun h => ⟨hS1 0 2 1 (by decide) (by decide) (by decide) h, hS1 0 2 3 (by decide) (by decide) (by decide) h, hS1 0 2 4 (by decide) (by decide) (by decide) h⟩)
      (fun h => ⟨hS1 0 3 1 (by decide) (by decide) (by decide) h, hS1 0 3 2 (by decide) (by decide) (by decide) h, hS1 0 3 4 (by decide) (by decide) (by decide) h⟩)
      (fun h => ⟨hS1 0 4 1 (by decide) (by decide) (by decide) h, hS1 0 4 2 (by decide) (by decide) (by decide) h, hS1 0 4 3 (by decide) (by decide) (by decide) h⟩)
  have q1 := four (nz 1 0) (nz 1 2) (nz 1 3) (nz 1 4) (hle 1 0) (hle 1 2) (hle 1 3) (hle 1 4)
      (fun h => ⟨hS1 1 0 2 (by decide) (by decide) (by decide) h, hS1 1 0 3 (by decide) (by decide) (by decide) h, hS1 1 0 4 (by decide) (by decide) (by decide) h⟩)
      (fun h => ⟨hS1 1 2 0 (by decide) (by decide) (by decide) h, hS1 1 2 3 (by decide) (by decide) (by decide) h, hS1 1 2 4 (by decide) (by decide) (by decide) h⟩)
      (fun h => ⟨hS1 1 3 0 (by decide) (by decide) (by decide) h, hS1 1 3 2 (by decide) (by decide) (by decide) h, hS1 1 3 4 (by decide) (by decide) (by decide) h⟩)
      (fun h => ⟨hS1 1 4 0 (by decide) (by decide) (by decide) h, hS1 1 4 2 (by decide) (by decide) (by decide) h, hS1 1 4 3 (by decide) (by decide) (by decide) h⟩)
  have q2 := four (nz 2 0) (nz 2 1) (nz 2 3) (nz 2 4) (hle 2 0) (hle 2 1) (hle 2 3) (hle 2 4)
      (fun h => ⟨hS1 2 0 1 (by decide) (by decide) (by decide) h, hS1 2 0 3 (by decide) (by decide) (by decide) h, hS1 2 0 4 (by decide) (by decide) (by decide) h⟩)
      (fun h => ⟨hS1 2 1 0 (by decide) (by decide) (by decide) h, hS1 2 1 3 (by decide) (by decide) (by decide) h, hS1 2 1 4 (by decide) (by decide) (by decide) h⟩)
      (fun h => ⟨hS1 2 3 0 (by decide) (by decide) (by decide) h, hS1 2 3 1 (by decide) (by decide) (by decide) h, hS1 2 3 4 (by decide) (by decide) (by decide) h⟩)
      (fun h => ⟨hS1 2 4 0 (by decide) (by decide) (by decide) h, hS1 2 4 1 (by decide) (by decide) (by decide) h, hS1 2 4 3 (by decide) (by decide) (by decide) h⟩)
  have q3 := four (nz 3 0) (nz 3 1) (nz 3 2) (nz 3 4) (hle 3 0) (hle 3 1) (hle 3 2) (hle 3 4)
      (fun h => ⟨hS1 3 0 1 (by decide) (by decide) (by decide) h, hS1 3 0 2 (by decide) (by decide) (by decide) h, hS1 3 0 4 (by decide) (by decide) (by decide) h⟩)
      (fun h => ⟨hS1 3 1 0 (by decide) (by decide) (by decide) h, hS1 3 1 2 (by decide) (by decide) (by decide) h, hS1 3 1 4 (by decide) (by decide) (by decide) h⟩)
      (fun h => ⟨hS1 3 2 0 (by decide) (by decide) (by decide) h, hS1 3 2 1 (by decide) (by decide) (by decide) h, hS1 3 2 4 (by decide) (by decide) (by decide) h⟩)
      (fun h => ⟨hS1 3 4 0 (by decide) (by decide) (by decide) h, hS1 3 4 1 (by decide) (by decide) (by decide) h, hS1 3 4 2 (by decide) (by decide) (by decide) h⟩)
  have q4 := four (nz 4 0) (nz 4 1) (nz 4 2) (nz 4 3) (hle 4 0) (hle 4 1) (hle 4 2) (hle 4 3)
      (fun h => ⟨hS1 4 0 1 (by decide) (by decide) (by decide) h, hS1 4 0 2 (by decide) (by decide) (by decide) h, hS1 4 0 3 (by decide) (by decide) (by decide) h⟩)
      (fun h => ⟨hS1 4 1 0 (by decide) (by decide) (by decide) h, hS1 4 1 2 (by decide) (by decide) (by decide) h, hS1 4 1 3 (by decide) (by decide) (by decide) h⟩)
      (fun h => ⟨hS1 4 2 0 (by decide) (by decide) (by decide) h, hS1 4 2 1 (by decide) (by decide) (by decide) h, hS1 4 2 3 (by decide) (by decide) (by decide) h⟩)
      (fun h => ⟨hS1 4 3 0 (by decide) (by decide) (by decide) h, hS1 4 3 1 (by decide) (by decide) (by decide) h, hS1 4 3 2 (by decide) (by decide) (by decide) h⟩)
  have i0 := hIO 0
  have i1 := hIO 1
  have i2 := hIO 2
  have i3 := hIO 3
  have i4 := hIO 4
  have all1 : ∀ a b : Fin 5, a ≠ b → nz a b = 1 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega
  have hex : ∀ a b : Fin 5, a ≠ b → ∃ c, Mm (M a) *ᵥ col H b c = 0 := by
    intro a b hab
    have := all1 a b hab
    rw [hnz] at this
    by_cases h0 : Mm (M a) *ᵥ col H b 0 = 0
    · exact ⟨0, h0⟩
    · by_cases h1 : Mm (M a) *ᵥ col H b 1 = 0
      · exact ⟨1, h1⟩
      · simp [h0, h1] at this
  obtain ⟨c1, h1⟩ := hex 1 0 (by decide)
  obtain ⟨c2, h2⟩ := hex 2 0 (by decide)
  obtain ⟨c3, h3⟩ := hex 3 0 (by decide)
  fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;>
    first
    | exact core H M hH hR hex (i := 1) (k := 2) (j := 0) (m1 := 3) (m2 := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) _ h1 h2
    | exact core H M hH hR hex (i := 1) (k := 3) (j := 0) (m1 := 2) (m2 := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) _ h1 h3
    | exact core H M hH hR hex (i := 2) (k := 3) (j := 0) (m1 := 1) (m2 := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) _ h2 h3


/-! Part A: an explicit code attaining the bound for repair bandwidth. -/

def H0 : Fin 5 → Fin (2 * 2) → Fin 2 → Fin 3 := ![
  ![![1, 0], ![0, 1], ![0, 0], ![0, 0]],
  ![![0, 0], ![0, 0], ![1, 0], ![0, 1]],
  ![![0, 1], ![1, 0], ![1, 0], ![0, 1]],
  ![![0, 2], ![2, 1], ![1, 0], ![0, 1]],
  ![![1, 0], ![1, 2], ![1, 0], ![0, 1]]]

def M0 : Fin 5 → Fin 2 → Fin (2 * 2) → Fin 3 := ![
  ![![0, 1, 2, 0], ![1, 0, 2, 0]],
  ![![0, 0, 1, 0], ![1, 2, 0, 2]],
  ![![0, 0, 1, 2], ![0, 1, 0, 0]],
  ![![0, 0, 1, 1], ![1, 1, 0, 0]],
  ![![0, 0, 0, 1], ![1, 0, 0, 0]]]

theorem mds_of (H : Fin 5 → Fin (2 * 2) → Fin 2 → Fin 3)
    (h : ∀ a b : Fin 5, a ≠ b → ∀ x y : Fin 2 → K,
      Hm H a *ᵥ x + Hm H b *ᵥ y = 0 → x = 0 ∧ y = 0) : IsMDSArrayCode F3 2 2 5 H := by
  intro J hJ v hv
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hJ
  have hxy := h a b hab (fun t => k (v a t)) (fun t => k (v b t)) (by
    funext row
    have := congrArg k (hv row)
    rw [mds_sum H a b hab v row, k_zero] at this
    simpa using this)
  intro j hj t
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact (k_eq_zero _).mp (congrFun hxy.1 t)
  · exact (k_eq_zero _).mp (congrFun hxy.2 t)

theorem H0_pairs : ∀ a b : Fin 5, a ≠ b → ∀ x y : Fin 2 → K,
    Hm H0 a *ᵥ x + Hm H0 b *ᵥ y = 0 → x = 0 ∧ y = 0 := by
  intro a b hab x y h
  rw [Hm_mulVec, Hm_mulVec] at h
  have key : ∀ x0 x1 y0 y1 : Fin 3, (∀ r : Fin (2 * 2),
      k x0 * k (H0 a r 0) + k x1 * k (H0 a r 1) + (k y0 * k (H0 b r 0) + k y1 * k (H0 b r 1))
        = 0) → x0 = 0 ∧ x1 = 0 ∧ y0 = 0 ∧ y1 = 0 := by
    fin_cases a <;> fin_cases b <;> simp only [ne_eq, not_true_eq_false] at hab <;> decide
  have hr : ∀ r : Fin (2 * 2), k (kinv (x 0)) * k (H0 a r 0) + k (kinv (x 1)) * k (H0 a r 1)
      + (k (kinv (y 0)) * k (H0 b r 0) + k (kinv (y 1)) * k (H0 b r 1)) = 0 := by
    intro r
    have := congrFun h r
    simpa [col, k_kinv] using this
  obtain ⟨h1, h2, h3, h4⟩ := key _ _ _ _ hr
  have e : ∀ z : K, kinv z = 0 → z = 0 := fun z hz => by rw [← k_kinv z, hz]; rfl
  constructor <;> funext t <;> fin_cases t
  · exact e _ h1
  · exact e _ h2
  · exact e _ h3
  · exact e _ h4

theorem H0_mds : IsMDSArrayCode F3 2 2 5 H0 := mds_of H0 H0_pairs

theorem inv_of_scalars (A : Fin 2 → Fin 2 → Fin 3)
    (h : ∀ x0 x1 : Fin 3, matVecMul F3 A ![x0, x1] 0 = F3.zero →
      matVecMul F3 A ![x0, x1] 1 = F3.zero → x0 = F3.zero ∧ x1 = F3.zero) :
    IsInvertibleMat F3 A := by
  intro v hv j
  have hv' : v = ![v 0, v 1] := by funext t; fin_cases t <;> rfl
  have := h (v 0) (v 1) (by rw [← hv']; exact hv 0) (by rw [← hv']; exact hv 1)
  fin_cases j
  · exact this.1
  · exact this.2

theorem rep0 : ∀ i, RepairsNode F3 H0 i (M0 i) := by
  intro i
  apply inv_of_scalars
  fin_cases i <;> decide

def rkU (A : Fin 2 → Fin 2 → Fin 3) : Fin 2 → Fin 1 → Fin 3 :=
  fun r _ => if A 0 0 = 0 ∧ A 1 0 = 0 then A r 1 else A r 0

def rkV (A : Fin 2 → Fin 2 → Fin 3) : Fin 1 → Fin 2 → Fin 3 :=
  fun _ c => if A 0 0 = 0 ∧ A 1 0 = 0 then (if c = 0 then 0 else 1)
    else (if c = 0 then 1 else (if A 0 0 = 0 then A 1 1 * A 1 0 else A 0 1 * A 0 0))

theorem factor0 : ∀ i j : Fin 5, i ≠ j → ∀ r c : Fin 2,
    matMul F3 (M0 i) (H0 j) r c =
      matMul F3 (rkU (matMul F3 (M0 i) (H0 j))) (rkV (matMul F3 (M0 i) (H0 j))) r c := by
  decide

theorem nonzero0 : ∀ i j : Fin 5, i ≠ j → ∃ r c : Fin 2, matMul F3 (M0 i) (H0 j) r c ≠ 0 := by
  decide

theorem rank0 (i j : Fin 5) (hij : i ≠ j) : IsMatRank F3 (matMul F3 (M0 i) (H0 j)) 1 := by
  refine ⟨⟨_, _, factor0 i j hij⟩, ?_⟩
  intro d' ⟨U, V, hUV⟩
  rcases Nat.eq_zero_or_pos d' with rfl | hpos
  · obtain ⟨r, c, hrc⟩ := nonzero0 i j hij
    exact absurd ((hUV r c).trans rfl) hrc
  · exact hpos

theorem bw0 (i : Fin 5) : HasRepairBW F3 H0 i (M0 i) 4 := by
  refine ⟨rep0 i, fun _ => 1, fun j hj => rank0 i j (Ne.symm hj), ?_⟩
  fin_cases i <;> decide

theorem partA : AttainsIMBoundBW F3 2 2 5 H0 :=
  ⟨M0, fun _ => 4, bw0, by decide⟩

end BR.INFO0102

theorem BR.solution : Boundless.Problems.Curated.MDSArrayRepairBandwidthVsIO.Goal :=
  ⟨3, 2, 2, 5, BR.INFO0102.F3, by norm_num, le_refl 2, le_refl 2, by norm_num,
    ⟨BR.INFO0102.H0, BR.INFO0102.H0_mds, BR.INFO0102.partA⟩, BR.INFO0102.partB⟩
