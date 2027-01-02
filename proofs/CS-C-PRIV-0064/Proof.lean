import Boundless.Problems.Curated.CS_C_PRIV_0064
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real


namespace Boundless.Curated.CS_C_PRIV_0064
noncomputable section

theorem pmf_ext {X : Type*} [Fintype X] {P Q : FinPMF X}
    (h : ∀ x, P.prob x=Q.prob x) : P=Q := by
  cases P; cases Q
  congr
  funext x
  exact h x

def bestTest {X : Type*} [Fintype X] (P Q : FinPMF X) (x : X) : ℝ :=
  if P.prob x≤Q.prob x then 1 else 0

theorem bestTest_bounds {X : Type*} [Fintype X] (P Q : FinPMF X) :
    ∀ x, 0≤bestTest P Q x ∧ bestTest P Q x≤1 := by
  intro x; unfold bestTest; split <;> norm_num

theorem term_min {a b z : ℝ} (hz : 0≤z) (hz' : z≤1) :
    min a b ≤ a*z+b*(1-z) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz')]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hz]

theorem min_sum {X : Type*} [Fintype X] (P Q : FinPMF X) :
    (∑ x, min (P.prob x) (Q.prob x))=1-tvDist P Q := by
  have h (x : X) : min (P.prob x) (Q.prob x) =
      (P.prob x+Q.prob x-|P.prob x-Q.prob x|)/2 := by
    rcases le_total (P.prob x) (Q.prob x) with he|he
    · rw [min_eq_left he,abs_of_nonpos (sub_nonpos.mpr he)]
      ring
    · rw [min_eq_right he,abs_of_nonneg (sub_nonneg.mpr he)]
      ring
  simp_rw [h]
  simp_rw [div_eq_mul_inv]
  rw [←Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,P.sum_one,Q.sum_one]
  unfold tvDist
  ring

theorem bayes_lower {X : Type*} [Fintype X] (P Q : FinPMF X)
    (φ : X→ℝ) (hφ : ∀ x, 0≤φ x ∧ φ x≤1) :
    (1/2:ℝ)*(1-tvDist P Q)≤testError P Q φ := by
  have h := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => term_min (a:=P.prob x) (b:=Q.prob x) (hφ x).1 (hφ x).2)
  rw [min_sum P Q,Finset.sum_add_distrib] at h
  unfold testError
  linarith

theorem bayes_exact {X : Type*} [Fintype X] (P Q : FinPMF X) :
    testError P Q (bestTest P Q)=(1/2:ℝ)*(1-tvDist P Q) := by
  have h (x : X) : P.prob x*bestTest P Q x+Q.prob x*(1-bestTest P Q x)=min (P.prob x) (Q.prob x) := by
    by_cases h : P.prob x≤Q.prob x
    · simp [bestTest,h]
    · simp [bestTest,h,min_eq_right (by linarith : Q.prob x≤P.prob x)]
  unfold testError
  rw [←Finset.sum_add_distrib]
  simp_rw [h]
  rw [min_sum P Q]

def pullTest {X Y : Type*} [Fintype X] [Fintype Y] (K : MarkovKernel X Y) (φ : Y→ℝ) (x : X) : ℝ :=
  ∑ y, K.k x y*φ y

theorem pullTest_bounds {X Y : Type*} [Fintype X] [Fintype Y] (K : MarkovKernel X Y)
    (φ : Y→ℝ) (hφ : ∀ y,0≤φ y ∧ φ y≤1) :
    ∀ x,0≤pullTest K φ x ∧ pullTest K φ x≤1 := by
  intro x
  constructor
  · exact Finset.sum_nonneg (fun y _ => mul_nonneg (K.nonneg x y) (hφ y).1)
  · calc
      pullTest K φ x≤∑ y, K.k x y*1 :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hφ y).2 (K.nonneg x y))
      _ = 1 := by simp [K.sum_one]

theorem pull_complement {X Y : Type*} [Fintype X] [Fintype Y] (K : MarkovKernel X Y)
    (φ : Y→ℝ) (x : X) :
    (∑ y, K.k x y*(1-φ y))=1-pullTest K φ x := by
  simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,K.sum_one,pullTest]

theorem push_test {X Y : Type*} [Fintype X] [Fintype Y] (K : MarkovKernel X Y)
    (P : FinPMF X) (φ : Y→ℝ) :
    (∑ y, (pushforward K P).prob y*φ y) = ∑ x, P.prob x*pullTest K φ x := by
  simp only [pushforward,pullTest]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

theorem test_push {X Y : Type*} [Fintype X] [Fintype Y] (K : MarkovKernel X Y)
    (P Q : FinPMF X) (φ : Y→ℝ) :
    testError (pushforward K P) (pushforward K Q) φ =
      testError P Q (pullTest K φ) := by
  unfold testError
  rw [push_test K P φ]
  have hh := push_test K Q (fun y=>1-φ y)
  rw [hh]
  have hp (x : X) : pullTest K (fun y=>1-φ y) x=1-pullTest K φ x := pull_complement K φ x
  simp_rw [hp]

end
end Boundless.Curated.CS_C_PRIV_0064


namespace Boundless.Curated.CS_C_PRIV_0064
noncomputable section

theorem exp_gt_one {ε : ℝ} (hε : 0<ε) : 1<Real.exp ε := by
  simpa using Real.exp_lt_exp.mpr hε

theorem rr_nonneg (ε : ℝ) : 0≤rrKeep ε := by unfold rrKeep; positivity
theorem rr_one_sub (ε : ℝ) : 1-rrKeep ε=1/(Real.exp ε+1) := by
  unfold rrKeep
  have h : Real.exp ε+1≠0 := by positivity
  field_simp
  ring
theorem rr_le_one (ε : ℝ) : rrKeep ε≤1 := by
  have h : 0≤1/(Real.exp ε+1) := by positivity
  rw [←rr_one_sub] at h
  linarith
theorem rr_balance (ε : ℝ) : rrKeep ε=Real.exp ε*(1-rrKeep ε) := by
  rw [rr_one_sub]
  unfold rrKeep
  ring

theorem rr_param_bounds (ε p : ℝ) (hp : 0≤p) (hp' : p≤1) :
    0≤rrBernParam ε p ∧ rrBernParam ε p≤1 := by
  unfold rrBernParam
  have hq := rr_nonneg ε
  have hq' := rr_le_one ε
  constructor <;> nlinarith [mul_nonneg hq hp,mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hp'),
    mul_nonneg hq (sub_nonneg.mpr hp'),mul_nonneg (sub_nonneg.mpr hq') hp]

def rrBern (ε p : ℝ) (hp : 0≤p) (hp' : p≤1) : FinPMF Bool :=
  bernPMF (rrBernParam ε p) (rr_param_bounds ε p hp hp').1 (rr_param_bounds ε p hp hp').2

def B0 {X : Type*} [Fintype X] (H : TwoClassHypotheses X) (n : Nat) (ε : ℝ) : FinPMF (Fin n → Bool) :=
  prodPMF n (fun _=>rrBern ε H.p0 H.p0_nonneg H.p0_le_one)
def B1 {X : Type*} [Fintype X] (H : TwoClassHypotheses X) (n : Nat) (ε : ℝ) : FinPMF (Fin n → Bool) :=
  prodPMF n (fun _=>rrBern ε H.p1 H.p1_nonneg H.p1_le_one)

theorem rr_ldp {X : Type*} [Fintype X] (ε : ℝ) (hε : 0<ε) (inA : X→Bool) :
    IsLDP ε (rrChannel ε inA) := by
  intro x x' b
  have he : 1≤Real.exp ε := (exp_gt_one hε).le
  have hq := rr_nonneg ε
  have hq' : 0≤1-rrKeep ε := sub_nonneg.mpr (rr_le_one ε)
  have hbal := rr_balance ε
  change (if b=inA x then rrKeep ε else 1-rrKeep ε)≤
    Real.exp ε*(if b=inA x' then rrKeep ε else 1-rrKeep ε)
  split_ifs with h h' <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr he) hq,mul_nonneg (sub_nonneg.mpr he) hq']

theorem rr_avgA {X : Type*} [Fintype X] (H : TwoClassHypotheses X) (ε : ℝ) (b : Bool) :
    (pushforward (rrChannel ε H.inA) H.P_A).prob b =
      if b then rrKeep ε else 1-rrKeep ε := by
  change (∑ x, H.P_A.prob x * (rrChannel ε H.inA).k x b) = _
  have h (x : X) : H.P_A.prob x*(rrChannel ε H.inA).k x b =
      H.P_A.prob x*(if b then rrKeep ε else 1-rrKeep ε) := by
    cases he : H.inA x
    · rw [H.supp_A x he]; simp
    · cases b <;> simp [rrChannel,he]
  simp_rw [h]
  rw [←Finset.sum_mul,H.P_A.sum_one,one_mul]

theorem rr_avgB {X : Type*} [Fintype X] (H : TwoClassHypotheses X) (ε : ℝ) (b : Bool) :
    (pushforward (rrChannel ε H.inA) H.P_B).prob b =
      if b then 1-rrKeep ε else rrKeep ε := by
  change (∑ x, H.P_B.prob x * (rrChannel ε H.inA).k x b) = _
  have h (x : X) : H.P_B.prob x*(rrChannel ε H.inA).k x b =
      H.P_B.prob x*(if b then 1-rrKeep ε else rrKeep ε) := by
    cases he : H.inA x
    · cases b <;> simp [rrChannel,he]
    · rw [H.supp_B x he]; simp
  simp_rw [h]
  rw [←Finset.sum_mul,H.P_B.sum_one,one_mul]

theorem push_mixture {X Y : Type*} [Fintype X] [Fintype Y] (H : TwoClassHypotheses X)
    (K : MarkovKernel X Y) (p : ℝ) (hp : 0≤p) (hp' : p≤1) (y : Y) :
    (pushforward K (mixturePMF H p hp hp')).prob y =
      p*(pushforward K H.P_A).prob y+(1-p)*(pushforward K H.P_B).prob y := by
  simp only [pushforward,mixturePMF,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem rr_push {X : Type*} [Fintype X] (H : TwoClassHypotheses X) (ε p : ℝ) (hp : 0≤p) (hp' : p≤1) :
    pushforward (rrChannel ε H.inA) (mixturePMF H p hp hp')=rrBern ε p hp hp' := by
  apply pmf_ext
  intro b
  rw [push_mixture,rr_avgA,rr_avgB]
  cases b <;> simp [rrBern,bernPMF,rrBernParam] <;> ring

theorem rr_prod0 {X : Type*} [Fintype X] (H : TwoClassHypotheses X) (n : Nat) (ε : ℝ) :
    prodPMF n (fun _=>pushforward (rrChannel ε H.inA) (H0 H))=B0 H n ε := by
  unfold B0 H0
  simp_rw [rr_push]

theorem rr_prod1 {X : Type*} [Fintype X] (H : TwoClassHypotheses X) (n : Nat) (ε : ℝ) :
    prodPMF n (fun _=>pushforward (rrChannel ε H.inA) (H1 H))=B1 H n ε := by
  unfold B1 H1
  simp_rw [rr_push]

theorem avg_ldp {X Y : Type*} [Fintype X] [Fintype Y] (Q : MarkovKernel X Y)
    (ε : ℝ) (h : IsLDP ε Q) (P P' : FinPMF X) (y : Y) :
    (pushforward Q P).prob y≤Real.exp ε*(pushforward Q P').prob y := by
  have h0 (x' : X) : (pushforward Q P).prob y≤Real.exp ε*Q.k x' y := by
    calc
      _ ≤ ∑ x, P.prob x*(Real.exp ε*Q.k x' y) :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x x' y) (P.nonneg x))
      _ = _ := by rw [←Finset.sum_mul,P.sum_one,one_mul]
  have h1 := Finset.sum_le_sum (fun x' (_ : x' ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (h0 x') (P'.nonneg x'))
  rw [←Finset.sum_mul,P'.sum_one,one_mul] at h1
  change _≤Real.exp ε * (∑ x, P'.prob x*Q.k x y)
  simpa only [Finset.mul_sum,mul_left_comm] using h1

def factorKernel {X Y : Type*} [Fintype X] [Fintype Y] (H : TwoClassHypotheses X)
    (ε : ℝ) (hε : 0<ε) (Q : MarkovKernel X Y) (hQ : IsLDP ε Q) : MarkovKernel Bool Y where
  k b y := if b then
      (Real.exp ε*(pushforward Q H.P_A).prob y-(pushforward Q H.P_B).prob y)/(Real.exp ε-1)
    else
      (Real.exp ε*(pushforward Q H.P_B).prob y-(pushforward Q H.P_A).prob y)/(Real.exp ε-1)
  nonneg b y := by
    have hden : 0≤Real.exp ε-1 := by have h:=exp_gt_one hε; linarith
    cases b
    · simp only [Bool.false_eq_true,ite_false]
      exact div_nonneg (sub_nonneg.mpr (avg_ldp Q ε hQ H.P_A H.P_B y)) hden
    · simp only [ite_true]
      exact div_nonneg (sub_nonneg.mpr (avg_ldp Q ε hQ H.P_B H.P_A y)) hden
  sum_one b := by
    have hden : Real.exp ε-1≠0 := by have h:=exp_gt_one hε; linarith
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,div_eq_mul_inv]
    all_goals rw [←Finset.sum_mul,Finset.sum_sub_distrib,←Finset.mul_sum,(pushforward Q H.P_A).sum_one,(pushforward Q H.P_B).sum_one,mul_one]
    all_goals exact mul_inv_cancel₀ hden

theorem factor_exact {X Y : Type*} [Fintype X] [Fintype Y] (H : TwoClassHypotheses X)
    (ε : ℝ) (hε : 0<ε) (Q : MarkovKernel X Y) (hQ : IsLDP ε Q)
    (p : ℝ) (hp : 0≤p) (hp' : p≤1) :
    pushforward (factorKernel H ε hε Q hQ) (rrBern ε p hp hp') =
      pushforward Q (mixturePMF H p hp hp') := by
  apply pmf_ext
  intro y
  rw [push_mixture]
  simp only [pushforward,Fintype.sum_bool,rrBern,bernPMF,factorKernel,ite_true,Bool.false_eq_true,ite_false]
  let a := ∑ x, H.P_A.prob x*Q.k x y
  let b := ∑ x, H.P_B.prob x*Q.k x y
  change _ = p*a+(1-p)*b
  unfold rrBernParam rrKeep
  have h1 : Real.exp ε+1≠0 := by positivity
  have h2 : Real.exp ε-1≠0 := by have h:=exp_gt_one hε; linarith
  field_simp
  ring

end
end Boundless.Curated.CS_C_PRIV_0064


namespace Boundless.Curated.CS_C_PRIV_0064
noncomputable section

def snocEquiv (n : Nat) (Y : Type*) : (Fin (n+1) → Y) ≃ ((Fin n → Y) × Y) where
  toFun ys := (fun j=>ys j.castSucc,ys (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv ys := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext i
    · simp
    · simp

def prevProtocol {X Y : Type*} [Fintype X] [Fintype Y] {n : Nat} (P : SeqProtocol X Y (n+1)) :
    SeqProtocol X Y n := ⟨fun i hist=>P.channel i.castSucc hist⟩

theorem prev_ldp {X Y : Type*} [Fintype X] [Fintype Y] {n : Nat} (ε : ℝ)
    (P : SeqProtocol X Y (n+1)) (h : IsSeqLDP ε P) : IsSeqLDP ε (prevProtocol P) :=
  fun i hist=>h i.castSucc hist

/-- A classical postprocessing kernel on the complete randomized-response
transcript. It simulates each adaptive released message with the factor
kernel for its already simulated history. -/
def seqFactor {X Y : Type*} [Fintype X] [Fintype Y] (H : TwoClassHypotheses X) (ε : ℝ) (hε : 0<ε) :
    (n : Nat) → (P : SeqProtocol X Y n) → IsSeqLDP ε P →
      MarkovKernel (Fin n→Bool) (Fin n→Y)
  | 0, _, _ =>
    {k := fun _ _=>1
     nonneg := fun _ _=>zero_le_one
     sum_one := by intro x; simp}
  | n+1, P, hP =>
    let K := seqFactor H ε hε n (prevProtocol P) (prev_ldp ε P hP)
    let F := fun hist : Fin n→Y => factorKernel H ε hε (P.channel (Fin.last n) hist) (hP (Fin.last n) hist)
    { k := fun xs ys => K.k (fun i=>xs i.castSucc) (fun i=>ys i.castSucc) *
        (F (fun i=>ys i.castSucc)).k (xs (Fin.last n)) (ys (Fin.last n))
      nonneg := fun xs ys=>mul_nonneg (K.nonneg _ _) ((F _).nonneg _ _)
      sum_one := by
        intro xs
        rw [←Equiv.sum_comp (snocEquiv n Y).symm,Fintype.sum_prod_type]
        simp_rw [snocEquiv,Equiv.coe_fn_symm_mk,Fin.snoc_castSucc,Fin.snoc_last]
        simp_rw [←Finset.mul_sum]
        have hs (hist : Fin n→Y) : ∑ y : Y, (F hist).k (xs (Fin.last n)) y=1 := (F hist).sum_one _
        simp_rw [hs,mul_one]
        exact K.sum_one _ }

theorem product_snoc {A : Type*} [Fintype A] (D : FinPMF A) (n : Nat) (xs : Fin n→A) (b : A) :
    (prodPMF (n+1) (fun _=>D)).prob (Fin.snoc xs b)=
      (prodPMF n (fun _=>D)).prob xs*D.prob b := by
  simp only [prodPMF,Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]

theorem simulate {X Y : Type*} [Fintype X] [Fintype Y]
    (H : TwoClassHypotheses X) (ε : ℝ) (hε : 0<ε)
    (p : ℝ) (hp : 0≤p) (hp' : p≤1) (n : Nat) (P : SeqProtocol X Y n) (hP : IsSeqLDP ε P) :
    pushforward (seqFactor H ε hε n P hP) (prodPMF n (fun _=>rrBern ε p hp hp')) =
      seqTranscriptPMF P (mixturePMF H p hp hp') := by
  induction n with
  | zero =>
    apply pmf_ext
    intro ys
    simp [pushforward,seqFactor,prodPMF,seqTranscriptPMF,seqProb]
  | succ n ih =>
    let D := mixturePMF H p hp hp'
    let R := rrBern ε p hp hp'
    let K := seqFactor H ε hε n (prevProtocol P) (prev_ldp ε P hP)
    apply pmf_ext
    intro ys
    let hist : Fin n→Y := fun j=>ys j.castSucc
    let F := factorKernel H ε hε (P.channel (Fin.last n) hist) (hP (Fin.last n) hist)
    let last := ys (Fin.last n)
    have hF := congrArg (fun S : FinPMF Y=>S.prob last) (factor_exact H ε hε (P.channel (Fin.last n) hist) (hP (Fin.last n) hist) p hp hp')
    change (∑ x : Bool, R.prob x*F.k x last)=(pushforward (P.channel (Fin.last n) hist) D).prob last at hF
    have hK := congrArg (fun S : FinPMF (Fin n→Y)=>S.prob hist) (ih (prevProtocol P) (prev_ldp ε P hP))
    change (∑ x : Fin n→Bool, (prodPMF n (fun _=>R)).prob x*K.k x hist)=
      seqProb n (prevProtocol P) D hist at hK
    change (∑ xs : Fin (n+1)→Bool,
      (prodPMF (n+1) (fun _=>R)).prob xs *
        (K.k (fun j=>xs j.castSucc) hist * F.k (xs (Fin.last n)) last)) =
      seqProb n (prevProtocol P) D hist * (pushforward (P.channel (Fin.last n) hist) D).prob last
    rw [←Equiv.sum_comp (snocEquiv n Bool).symm,Fintype.sum_prod_type]
    simp_rw [snocEquiv,Equiv.coe_fn_symm_mk,product_snoc,Fin.snoc_castSucc,Fin.snoc_last]
    calc
      _ = ∑ x : Fin n→Bool, ∑ b : Bool,
          ((prodPMF n (fun _=>R)).prob x*K.k x hist)*(R.prob b*F.k b last) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = (∑ x : Fin n→Bool, (prodPMF n (fun _=>R)).prob x*K.k x hist)*
          (∑ b : Bool, R.prob b*F.k b last) := by simp_rw [←Finset.mul_sum,←Finset.sum_mul]
      _ = _ := by rw [hK,hF]

theorem seq_lower {X Y : Type*} [Fintype X] [Fintype Y]
    (H : TwoClassHypotheses X) (n : Nat) (ε : ℝ) (hε : 0<ε)
    (P : SeqProtocol X Y n) (hP : IsSeqLDP ε P) (φ : (Fin n→Y)→ℝ)
    (hφ : ∀ y,0≤φ y ∧ φ y≤1) :
    (1/2:ℝ)*(1-tvDist (B0 H n ε) (B1 H n ε))≤
      testError (seqTranscriptPMF P (H0 H)) (seqTranscriptPMF P (H1 H)) φ := by
  let K:=seqFactor H ε hε n P hP
  have h0 : pushforward K (B0 H n ε)=seqTranscriptPMF P (H0 H) :=
    simulate H ε hε H.p0 H.p0_nonneg H.p0_le_one n P hP
  have h1 : pushforward K (B1 H n ε)=seqTranscriptPMF P (H1 H) :=
    simulate H ε hε H.p1 H.p1_nonneg H.p1_le_one n P hP
  rw [←h0,←h1,test_push]
  exact bayes_lower _ _ _ (pullTest_bounds K φ hφ)

theorem exact_part {X : Type} [Fintype X] (H : TwoClassHypotheses X) (n : Nat) (ε : ℝ) (hε : 0<ε) :
    (IsLDP ε (rrChannel ε H.inA) ∧
      ∃ φ : (Fin n→Bool)→ℝ, (∀ y,0≤φ y ∧ φ y≤1) ∧
        testError (prodPMF n (fun _=>pushforward (rrChannel ε H.inA) (H0 H)))
          (prodPMF n (fun _=>pushforward (rrChannel ε H.inA) (H1 H))) φ=
          (1/2:ℝ)*(1-tvDist (B0 H n ε) (B1 H n ε))) ∧
    (∀ {Y : Type} [Fintype Y] (P : SeqProtocol X Y n), IsSeqLDP ε P →
      ∀ φ : (Fin n→Y)→ℝ, (∀ y,0≤φ y ∧ φ y≤1) →
        (1/2:ℝ)*(1-tvDist (B0 H n ε) (B1 H n ε))≤
          testError (seqTranscriptPMF P (H0 H)) (seqTranscriptPMF P (H1 H)) φ) := by
  refine ⟨⟨rr_ldp ε hε H.inA,bestTest (B0 H n ε) (B1 H n ε),bestTest_bounds _ _,?_⟩,?_⟩
  · rw [rr_prod0,rr_prod1]
    exact bayes_exact _ _
  · intro Y _ P hP φ hφ
    exact seq_lower H n ε hε P hP φ hφ

end
end Boundless.Curated.CS_C_PRIV_0064


namespace Boundless.Curated.CS_C_PRIV_0064
noncomputable section

def affinity {X : Type*} [Fintype X] (P Q : FinPMF X) : ℝ :=
  ∑ x, Real.sqrt (P.prob x)*Real.sqrt (Q.prob x)

theorem affinity_nonneg {X : Type*} [Fintype X] (P Q : FinPMF X) : 0≤affinity P Q :=
  Finset.sum_nonneg (fun _x _=>mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem diff_sq_sum {X : Type*} [Fintype X] (P Q : FinPMF X) :
    (∑ x, (Real.sqrt (P.prob x)-Real.sqrt (Q.prob x))^2)=2-2*affinity P Q := by
  have h (x : X) : (Real.sqrt (P.prob x)-Real.sqrt (Q.prob x))^2 =
      P.prob x+Q.prob x-2*(Real.sqrt (P.prob x)*Real.sqrt (Q.prob x)) := by
    nlinarith [Real.sq_sqrt (P.nonneg x),Real.sq_sqrt (Q.nonneg x)]
  simp_rw [h]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,P.sum_one,Q.sum_one,←Finset.mul_sum]
  unfold affinity
  ring

theorem plus_sq_sum {X : Type*} [Fintype X] (P Q : FinPMF X) :
    (∑ x, (Real.sqrt (P.prob x)+Real.sqrt (Q.prob x))^2)=2+2*affinity P Q := by
  have h (x : X) : (Real.sqrt (P.prob x)+Real.sqrt (Q.prob x))^2 =
      P.prob x+Q.prob x+2*(Real.sqrt (P.prob x)*Real.sqrt (Q.prob x)) := by
    nlinarith [Real.sq_sqrt (P.nonneg x),Real.sq_sqrt (Q.nonneg x)]
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,P.sum_one,Q.sum_one,←Finset.mul_sum]
  unfold affinity
  ring

theorem affinity_le_one {X : Type*} [Fintype X] (P Q : FinPMF X) : affinity P Q≤1 := by
  have h : 0≤∑ x, (Real.sqrt (P.prob x)-Real.sqrt (Q.prob x))^2 :=
    Finset.sum_nonneg (fun x _=>sq_nonneg _)
  rw [diff_sq_sum P Q] at h
  linarith

theorem tv_nonnegative {X : Type*} [Fintype X] (P Q : FinPMF X) : 0≤tvDist P Q := by
  unfold tvDist
  positivity

theorem tv_affinity_lower {X : Type*} [Fintype X] (P Q : FinPMF X) :
    1-affinity P Q≤tvDist P Q := by
  have h (x : X) : min (P.prob x) (Q.prob x) ≤ Real.sqrt (P.prob x)*Real.sqrt (Q.prob x) := by
    rcases le_total (P.prob x) (Q.prob x) with h|h
    · rw [min_eq_left h]
      calc
        P.prob x=Real.sqrt (P.prob x)*Real.sqrt (P.prob x) := (Real.mul_self_sqrt (P.nonneg x)).symm
        _≤_ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)
    · rw [min_eq_right h]
      calc
        Q.prob x=Real.sqrt (Q.prob x)*Real.sqrt (Q.prob x) := (Real.mul_self_sqrt (Q.nonneg x)).symm
        _≤_ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)
  have hh := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ)=>h x)
  rw [min_sum] at hh
  change 1-tvDist P Q≤affinity P Q at hh
  linarith

theorem tv_affinity_upper {X : Type*} [Fintype X] (P Q : FinPMF X) :
    (tvDist P Q)^2≤2*(1-affinity P Q) := by
  let f := fun x=>|Real.sqrt (P.prob x)-Real.sqrt (Q.prob x)|
  let g := fun x=>Real.sqrt (P.prob x)+Real.sqrt (Q.prob x)
  have hf (x : X) : f x * g x=|P.prob x-Q.prob x| := by
    have hg : 0≤g x := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    dsimp [f,g] at *
    rw [←abs_of_nonneg hg,←abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt (P.nonneg x),Real.sq_sqrt (Q.nonneg x)]
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simp_rw [hf] at hh
  have hf2 : (∑ x, (f x)^2)=2-2*affinity P Q := by
    simp only [f,sq_abs,diff_sq_sum]
  have hg2 : (∑ x, (g x)^2)=2+2*affinity P Q := plus_sq_sum P Q
  rw [hf2,hg2] at hh
  unfold tvDist
  nlinarith [sq_nonneg (1-affinity P Q)]

theorem product_affinity {A : Type*} [Fintype A] (P Q : FinPMF A) (n : Nat) :
    affinity (prodPMF n (fun _=>P)) (prodPMF n (fun _=>Q))=(affinity P Q)^n := by
  induction n with
  | zero => simp [affinity,prodPMF]
  | succ n ih =>
    unfold affinity at *
    rw [←Equiv.sum_comp (snocEquiv n A).symm,Fintype.sum_prod_type]
    simp_rw [snocEquiv,Equiv.coe_fn_symm_mk,product_snoc]
    simp_rw [Real.sqrt_mul ((prodPMF n (fun _=>P)).nonneg _),
      Real.sqrt_mul ((prodPMF n (fun _=>Q)).nonneg _)]
    calc
      _ = ∑ x : Fin n→A, ∑ b : A,
          (Real.sqrt ((prodPMF n (fun _=>P)).prob x)*Real.sqrt ((prodPMF n (fun _=>Q)).prob x))*
            (Real.sqrt (P.prob b)*Real.sqrt (Q.prob b)) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = (∑ x : Fin n→A,Real.sqrt ((prodPMF n (fun _=>P)).prob x)*Real.sqrt ((prodPMF n (fun _=>Q)).prob x))*
          (∑ b : A,Real.sqrt (P.prob b)*Real.sqrt (Q.prob b)) := by
        simp_rw [←Finset.mul_sum,←Finset.sum_mul]
      _ = _ := by rw [ih,pow_succ]

theorem one_sub_pow_le (a : ℝ) (ha : 0≤a) (ha' : a≤1) (n : Nat) :
    1-a^n≤(n:ℝ)*(1-a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : a^n≤1 := pow_le_one₀ ha ha'
    have hmul : a^n*(1-a)≤1*(1-a) :=
      mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr ha')
    rw [pow_succ,Nat.cast_succ]
    linarith

theorem pow_linear_bound (a : ℝ) (ha : 0≤a) (_ha' : a≤1) (n : Nat) :
    a^n*(1+(n:ℝ)*(1-a))≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : a*(1+((n:ℝ)+1)*(1-a))≤1+(n:ℝ)*(1-a) := by
      have hh : 0≤((n:ℝ)+1)*(1-a)^2 := by positivity
      nlinarith
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs (pow_nonneg ha _)).trans ih

end
end Boundless.Curated.CS_C_PRIV_0064


namespace Boundless.Curated.CS_C_PRIV_0064
noncomputable section

def noiseQ (ε : ℝ) : ℝ := 1/(Real.exp ε+1)
def lam (ε : ℝ) : ℝ := (Real.exp ε-1)/(Real.exp ε+1)

theorem lam_eq (ε : ℝ) : lam ε=1-2*noiseQ ε := by
  unfold lam noiseQ
  have h : Real.exp ε+1≠0 := by positivity
  field_simp
  ring

theorem lam_pos (ε : ℝ) (he : 0<ε) : 0<lam ε := by
  unfold lam
  have h:=exp_gt_one he
  exact div_pos (by linarith) (by positivity)

theorem noise_pos (ε : ℝ) : 0<noiseQ ε := by unfold noiseQ; positivity

theorem rr_param_eq (ε p : ℝ) : rrBernParam ε p=noiseQ ε+lam ε*p := by
  unfold rrBernParam
  rw [rr_one_sub,lam_eq]
  change rrKeep ε*p+noiseQ ε*(1-p)=noiseQ ε+(1-2*noiseQ ε)*p
  have h : rrKeep ε=1-noiseQ ε := by
    have h:=rr_one_sub ε
    change 1-rrKeep ε=noiseQ ε at h
    linarith
  rw [h]
  ring

/-- Hellinger deficit for Bernoulli q and s, expressed as sum of squared
differences of the two square-root coordinates. -/
theorem bern_deficit_bounds (q s : ℝ) (hq : 0<q) (hqs : q<s) (hs : s≤1/2)
    (hq' : q≤1) (hs' : 0≤s) (hs'' : s≤1) :
    let P := bernPMF q hq.le hq'
    let Q := bernPMF s hs' hs''
    let h := 1-affinity P Q
    (s-q)^2≤8*s*h ∧ s*h≤(s-q)^2 := by
  dsimp only
  let P:=bernPMF q hq.le hq'
  let Q:=bernPMF s hs' hs''
  let A:=Real.sqrt q
  let B:=Real.sqrt s
  let C:=Real.sqrt (1-q)
  let D:=Real.sqrt (1-s)
  let h:=1-affinity P Q
  have hA : A^2=q := Real.sq_sqrt hq.le
  have hB : B^2=s := Real.sq_sqrt hs'
  have hC : C^2=1-q := Real.sq_sqrt (by linarith)
  have hD : D^2=1-s := Real.sq_sqrt (by linarith)
  have hAn : 0≤A := Real.sqrt_nonneg _
  have hBn : 0≤B := Real.sqrt_nonneg _
  have hCn : 0≤C := Real.sqrt_nonneg _
  have hDn : 0≤D := Real.sqrt_nonneg _
  have hAB : A≤B := Real.sqrt_le_sqrt hqs.le
  have hCD : D≤C := Real.sqrt_le_sqrt (by linarith)
  have hh : (B-A)^2+(C-D)^2=2*h := by
    have e := diff_sq_sum P Q
    rw [Fintype.sum_bool] at e
    change (A-B)^2+(C-D)^2=2-2*affinity P Q at e
    dsimp only [h]
    nlinarith
  have he1 : (s-q)=(B-A)*(B+A) := by nlinarith
  have he2 : (s-q)=(C-D)*(C+D) := by nlinarith
  have hupper : (B+A)^2≤4*s := by
    have hg : 0≤(B-A)*(3*B+A) := mul_nonneg (sub_nonneg.mpr hAB) (by linarith)
    nlinarith
  have hlower : s≤(B+A)^2 := by nlinarith [mul_nonneg hAn hBn,sq_nonneg A]
  have hlower2 : s≤(C+D)^2 := by nlinarith [mul_nonneg hCn hDn,sq_nonneg C]
  have hd1 : (s-q)^2=(B-A)^2*(B+A)^2 := by rw [he1]; ring
  have hd2 : (s-q)^2=(C-D)^2*(C+D)^2 := by rw [he2]; ring
  have hcap : (s-q)^2≤4*s*(B-A)^2 := by
    rw [hd1]
    have h := mul_le_mul_of_nonneg_left hupper (sq_nonneg (B-A))
    nlinarith
  have hmin : s*(B-A)^2≤(s-q)^2 := by
    rw [hd1]
    have h := mul_le_mul_of_nonneg_left hlower (sq_nonneg (B-A))
    nlinarith
  have hmin' : s*(C-D)^2≤(s-q)^2 := by
    rw [hd2]
    have h := mul_le_mul_of_nonneg_left hlower2 (sq_nonneg (C-D))
    nlinarith
  change (s-q)^2≤8*s*h ∧ s*h≤(s-q)^2
  constructor
  · have hm := congrArg (fun x:ℝ=>4*s*x) hh
    nlinarith [mul_nonneg (show 0≤4*s by positivity) (sq_nonneg (C-D))]
  · have hm := congrArg (fun x:ℝ=>s*x) hh
    nlinarith

/-- Scalar all-budget sample complexity with concrete constants 1/18 and 8. -/
theorem bern_rate (q s : ℝ) (hq : 0<q) (hqs : q<s) (hs : s≤1/2)
    (hq' : q≤1) (hs' : 0≤s) (hs'' : s≤1) (n : Nat) :
    let P := bernPMF q hq.le hq'
    let Q := bernPMF s hs' hs''
    let Nstar := s/(s-q)^2
    ((n:ℝ)≤(1/18)*Nstar →
      tvDist (prodPMF n (fun _=>P)) (prodPMF n (fun _=>Q))≤1/3) ∧
    (8*Nstar≤(n:ℝ) →
      1/2≤tvDist (prodPMF n (fun _=>P)) (prodPMF n (fun _=>Q))) := by
  dsimp only
  let P:=bernPMF q hq.le hq'
  let Q:=bernPMF s hs' hs''
  let a:=affinity P Q
  let h:=1-a
  have ha : 0≤a := affinity_nonneg P Q
  have ha' : a≤1 := affinity_le_one P Q
  have hh : 0≤h := by dsimp [h]; linarith
  have hs0 : 0<s := lt_trans hq hqs
  have hdpos : 0<(s-q)^2 := by positivity
  have hbounds := bern_deficit_bounds q s hq hqs hs hq' hs' hs''
  change (s-q)^2≤8*s*h ∧ s*h≤(s-q)^2 at hbounds
  let b := tvDist (prodPMF n (fun _=>P)) (prodPMF n (fun _=>Q))
  have htv : 0≤b := tv_nonnegative _ _
  have hlo := tv_affinity_lower (prodPMF n (fun _=>P)) (prodPMF n (fun _=>Q))
  have hhi := tv_affinity_upper (prodPMF n (fun _=>P)) (prodPMF n (fun _=>Q))
  rw [product_affinity] at hlo hhi
  change 1-a^n≤b at hlo
  change b^2≤2*(1-a^n) at hhi
  change ((n:ℝ)≤1/18*(s/(s-q)^2) → b≤1/3) ∧
    (8*(s/(s-q)^2)≤(n:ℝ) → 1/2≤b)
  constructor
  · intro hn
    have hn' : (n:ℝ)*(s-q)^2≤s/18 := by
      apply (le_div_iff₀ hdpos).mp
      convert hn using 1; ring
    have hm := mul_le_mul_of_nonneg_left hbounds.2 (Nat.cast_nonneg n)
    have hh' : (n:ℝ)*h≤1/18 := by
      apply le_of_mul_le_mul_right _ hs0
      nlinarith
    have hpow := one_sub_pow_le a ha ha' n
    change 1-a^n≤(n:ℝ)*h at hpow
    nlinarith
  · intro hn
    have hn' : 8*s≤(n:ℝ)*(s-q)^2 := by
      apply (div_le_iff₀ hdpos).mp
      rw [mul_div_assoc]
      exact hn
    have hm := mul_le_mul_of_nonneg_left hbounds.1 (Nat.cast_nonneg n)
    have hh' : 1≤(n:ℝ)*h := by
      apply le_of_mul_le_mul_right _ (by positivity : 0<8*s)
      nlinarith
    have hpow := pow_linear_bound a ha ha' n
    change a^n*(1+(n:ℝ)*h)≤1 at hpow
    have hx : 0≤a^n := pow_nonneg ha _
    have hz := mul_le_mul_of_nonneg_left (show (2:ℝ)≤1+(n:ℝ)*h by linarith) hx
    linarith

end
end Boundless.Curated.CS_C_PRIV_0064


namespace Boundless.Curated.CS_C_PRIV_0064
noncomputable section

theorem rare_tv {X : Type} [Fintype X]
    (H : TwoClassHypotheses X) (ε : ℝ) (he : 0<ε)
    (h0 : H.p0=0) (ht : 0<H.p1) (ht' : H.p1≤1/2) (n : Nat) :
    let Nstar := (noiseQ ε+lam ε*H.p1)/(lam ε^2*H.p1^2)
    ((n:ℝ)≤(1/18)*Nstar → tvDist (B0 H n ε) (B1 H n ε)≤1/3) ∧
    (8*Nstar≤(n:ℝ) → 1/2≤tvDist (B0 H n ε) (B1 H n ε)) := by
  dsimp only
  let q:=noiseQ ε
  let s:=q+lam ε*H.p1
  have hq : 0<q := noise_pos ε
  have hlam : 0<lam ε := lam_pos ε he
  have hqs : q<s := by dsimp [s]; linarith [mul_pos hlam ht]
  have hs : s≤1/2 := by
    dsimp [s,q]
    have hm := mul_le_mul_of_nonneg_left ht' hlam.le
    rw [lam_eq] at hm
    have h_eq : lam ε = 1-2*noiseQ ε := lam_eq ε
    rw [h_eq]
    linarith
  have hq' : q≤1 := by linarith
  have hs' : 0≤s := by linarith
  have hs'' : s≤1 := by linarith
  have e0 : B0 H n ε=prodPMF n (fun _=>bernPMF q hq.le hq') := by
    unfold B0
    apply congrArg (prodPMF n)
    funext j
    apply pmf_ext
    intro b
    have hh : rrBernParam ε H.p0=q := by rw [rr_param_eq,h0]; simp [q]
    cases b <;> simp [rrBern,bernPMF,hh]
  have e1 : B1 H n ε=prodPMF n (fun _=>bernPMF s hs' hs'') := by
    unfold B1
    apply congrArg (prodPMF n)
    funext j
    apply pmf_ext
    intro b
    have hh : rrBernParam ε H.p1=s := rr_param_eq ε H.p1
    cases b <;> simp [rrBern,bernPMF,hh]
  rw [e0,e1]
  have hh := bern_rate q s hq hqs hs hq' hs' hs'' n
  have hN : s/(s-q)^2=(noiseQ ε+lam ε*H.p1)/(lam ε^2*H.p1^2) := by
    have hdiff : s-q=lam ε*H.p1 := by dsimp [s]; ring
    rw [hdiff,mul_pow]
  dsimp only at hh
  rw [hN] at hh
  exact hh

/-- Exact original statement, with explicit universal constants. -/
theorem complete : OpenProblem := by
  constructor
  · intro X _ H n ε he
    simpa [B0,B1,rrBern] using exact_part H n ε he
  · refine ⟨(1/18:ℝ),8,by norm_num,by norm_num,?_⟩
    intro X _ H ε he h0 ht ht'
    dsimp only
    constructor
    · intro n hn
      have htv := (rare_tv H ε he h0 ht ht' n).2 hn
      refine ⟨bestTest (B0 H n ε) (B1 H n ε),bestTest_bounds _ _,?_⟩
      rw [rr_prod0,rr_prod1,bayes_exact]
      linarith
    · intro n hn Y _ P hP φ hφ
      have htv := (rare_tv H ε he h0 ht ht' n).1 hn
      have h := seq_lower H n ε he P hP φ hφ
      linarith

end
end Boundless.Curated.CS_C_PRIV_0064


theorem BR.solution : Boundless.Curated.CS_C_PRIV_0064.OpenProblem :=
  Boundless.Curated.CS_C_PRIV_0064.complete

