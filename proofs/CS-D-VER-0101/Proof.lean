import Boundless.Problems.Curated.ExistenceOfATerminatingYetUnboundedSinglePa
import Mathlib.Tactic
import Mathlib.NumberTheory.Real.Irrational

namespace VER0101
open DriveCurated.Batch236.SE999

def ineq (a b : Fin 3 → Int) (c : Int) : LinearInequality 3 := ⟨a,b,c⟩

-- Wang–Tan (arXiv:2612.23692v1, §9.2), after clearing denominators.
def loop : SLCLoop 3 :=
 [ineq ![-1,0,0] ![0,0,0] (-1),
  ineq ![0,-1,0] ![1,0,0] 0,
  ineq ![0,1,0] ![-1,0,0] 0,
  ineq ![0,0,0] ![0,0,1] 0,
  ineq ![0,0,0] ![0,0,-1] 0,
  ineq ![0,0,-1] ![0,0,0] 0,
  ineq ![0,0,1] ![0,0,0] 1,
  ineq ![4,-1,0] ![0,-1,0] 0,
  ineq ![-4,1,-2] ![0,1,0] 0]

theorem step_iff (u v : Fin 3 → Rat) :
    SLCStepOn Rat loop u v ↔
    1 ≤ u 0 ∧ v 0=u 1 ∧ v 2=0 ∧ 0≤u 2 ∧ u 2≤1 ∧
    0≤v 1-4*u 0+u 1 ∧ v 1-4*u 0+u 1≤2*u 2 := by
  simp [SLCStepOn,loop,ineq,LinearInequality.holdsOn,sumFin,List.finRange]
  intro hu
  constructor
  · intro h
    rcases h with ⟨h2,h3,h4,h5,h6,h7,h8,h9⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · intro h
    rcases h with ⟨h2,h3,h4,h5,h6,h7⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

noncomputable def r : ℝ := (Real.sqrt 17-1)/2
noncomputable def s : ℝ := -1-r

theorem rBounds : (3/2:ℝ)<r ∧ r<7/4 := by
  have h:=Real.sq_sqrt (by norm_num : 0≤(17:ℝ))
  have hn:=Real.sqrt_nonneg 17
  unfold r
  constructor <;> nlinarith

theorem rEquation : r*r+r=4 := by
  have h:=Real.sq_sqrt (by norm_num : 0≤(17:ℝ))
  unfold r
  nlinarith

theorem sEquation : s*s+s=4 := by
  unfold s
  nlinarith [rEquation]

theorem rIrrational : Irrational r := by
  intro H
  rcases H with ⟨q,hq⟩
  have h17 : Irrational (Real.sqrt 17) := (by decide : Nat.Prime 17).irrational_sqrt
  apply h17
  refine ⟨2*q+1,?_⟩
  push_cast
  change (q:ℝ)=r at hq
  rw [hq]
  unfold r
  ring

theorem noPositiveRationalRecurrence
    (x : Nat → Rat) (hp : ∀ n, (1:Rat)≤x n)
    (hrec : ∀ n,x (n+2)=4*x n-x (n+1)) : False := by
  let X : Nat → ℝ := fun n=>x n
  have Hpos (n:Nat) : 0<X n := by
    have h : (1:ℝ)≤X n := by dsimp [X];exact_mod_cast hp n
    linarith
  have Hrec (n:Nat) : X (n+2)=4*X n-X (n+1) := by
    dsimp [X];exact_mod_cast hrec n
  let z : Nat → ℝ := fun n=>X (n+1)-r*X n
  let w : Nat → ℝ := fun n=>X (n+1)-s*X n
  have hz (n:Nat) : z (n+1)=s*z n := by
    dsimp [z]
    rw [Hrec]
    unfold s
    nlinarith [congrArg (fun a=>a*X n) rEquation]
  have hw (n:Nat) : w (n+1)=r*w n := by
    dsimp [w]
    rw [Hrec]
    unfold s
    nlinarith [congrArg (fun a=>a*X n) rEquation]
  have hzp (n:Nat) : z n=s^n*z 0 := by
    induction n with
    | zero=>simp
    | succ n ih=>rw [hz,ih,pow_succ];ring
  have hwp (n:Nat) : w n=r^n*w 0 := by
    induction n with
    | zero=>simp
    | succ n ih=>rw [hw,ih,pow_succ];ring
  have hr:0<r:=by have h:=rBounds.1;linarith
  have hs:s<0:=by unfold s;linarith
  have hsw (n:Nat) : |z n|≤w n := by
    dsimp [z,w]
    rw [abs_le]
    constructor
    · unfold s;nlinarith [Hpos n,Hpos (n+1),mul_nonneg hr.le (Hpos n).le]
    · unfold s;nlinarith [Hpos n,mul_nonneg hr.le (Hpos n).le]
  have Hzero : z 0=0 := by
    by_contra hne
    have hza : 0 < |z 0| :=abs_pos.mpr hne
    have Hratio (n:Nat) : (1+1/r)^n*|z 0|≤w 0 := by
      have h:=hsw n
      rw [hzp,hwp,abs_mul,abs_pow,abs_of_neg hs] at h
      have hR : -s/r=1+1/r := by unfold s;field_simp;ring
      rw [←hR,div_pow,div_mul_eq_mul_div]
      exact (div_le_iff₀ (pow_pos hr n)).mpr (by simpa [mul_comm,mul_left_comm,mul_assoc] using h)
    obtain ⟨n,hn⟩:=exists_nat_gt (w 0*r/|z 0|)
    have hbern:=one_add_mul_le_pow (show -2≤1/r by linarith [show 0≤1/r by positivity]) n
    have hb:=mul_le_mul_of_nonneg_right hbern hza.le
    have H:=Hratio n
    have Hn:= (div_lt_iff₀ hza).mp hn
    have Hn' : w 0 < (n:ℝ)/r*|z 0| := by
      have hmul : w 0*r < (n:ℝ)*|z 0| := Hn
      have hmul2 := (lt_div_iff₀ hr).mpr hmul
      have heq : (n:ℝ)*|z 0|/r=(n:ℝ)/r*|z 0| := by ring
      simpa [heq] using hmul2
    rw [div_eq_mul_inv] at Hn'
    simp only [one_div,add_mul] at hb H
    linarith
  have hxeq : (x 1:ℝ)=r*(x 0:ℝ) := by dsimp [z,X] at Hzero;linarith
  apply rIrrational
  refine ⟨x 1/x 0,?_⟩
  push_cast
  exact (div_eq_iff (ne_of_gt (Hpos 0))).2 hxeq

theorem terminating : SLCTerminatingOn Rat loop := by
  intro H
  obtain ⟨u,hu⟩:=H
  have hstep (n:Nat) := (step_iff (u n) (u (n+1))).1 (hu n)
  let x : Nat → Rat := fun n=>u (n+1) 0
  apply noPositiveRationalRecurrence x
  · intro n;exact (hstep (n+1)).1
  · intro n
    have h0:=hstep n
    have h1:=hstep (n+1)
    have h2:=hstep (n+2)
    dsimp [x]
    linarith [h0.2.2.1,h1.2.1,h2.2.1,h1.2.2.2.2.2.1,h1.2.2.2.2.2.2]

-- Trajectory pairs after the one free transition, polymorphic in a ring.
def pairSeq {K : Type} [Ring K] (a : K) : Nat → K × K
  | 0 => (2,a)
  | n+1 => let p:=pairSeq a n; (p.2,4*p.1-p.2)

theorem pair_cast (a:Rat) (n:Nat) :
    ((pairSeq a n).1:ℝ)=(pairSeq (a:ℝ) n).1 ∧
    ((pairSeq a n).2:ℝ)=(pairSeq (a:ℝ) n).2 := by
  induction n with
  | zero=>simp [pairSeq]
  | succ n ih=>simp [pairSeq,ih.1,ih.2]

theorem ideal (n:Nat) :
    (pairSeq (2*r) n).1=2*r^n ∧ (pairSeq (2*r) n).2=2*r^(n+1) := by
  induction n with
  | zero=>simp [pairSeq]
  | succ n ih=>
    simp only [pairSeq,ih.1,ih.2,true_and]
    simp only [pow_succ]
    nlinarith [congrArg (fun a=>a*(2*r^n)) rEquation]

theorem error_sum (a:ℝ) (n:Nat) :
    |(pairSeq a n).1-(pairSeq (2*r) n).1|+
      |(pairSeq a n).2-(pairSeq (2*r) n).2|≤4^n*|a-2*r| := by
  induction n with
  | zero=>simp [pairSeq]
  | succ n ih=>
    simp only [pairSeq]
    let A := (pairSeq a n).1-(pairSeq (2*r) n).1
    let B := (pairSeq a n).2-(pairSeq (2*r) n).2
    have h : 4*(pairSeq a n).1-(pairSeq a n).2-
        (4*(pairSeq (2*r) n).1-(pairSeq (2*r) n).2)=4*A-B := by dsimp [A,B];ring
    rw [h]
    have hB : |4*A-B|≤4*|A|+|B| := by simpa [abs_mul] using abs_sub (4*A) B
    have hi : |A|+|B|≤4^n*|a-2*r| := ih
    rw [pow_succ]
    nlinarith [abs_nonneg A,abs_nonneg B]

theorem finite_runs (k:Nat) : SLCHasRunOfLengthOn Rat loop (![1,2,1]) k := by
  let eps:ℝ := 1/(10*4^k)
  have heps:0<eps:=by dsimp [eps];positivity
  have heps1:eps≤1/10:=by dsimp [eps];apply (div_le_iff₀ (by positivity : 0<10*(4:ℝ)^k)).mpr; nlinarith [(one_le_pow₀ (by norm_num : (1:ℝ)≤4) : 1 ≤ (4:ℝ)^k)]
  obtain ⟨a,hal,har⟩:=exists_rat_btwn (show 2*r-eps<2*r+eps by linarith)
  have herr : |(a:ℝ)-2*r|<eps := abs_lt.mpr ⟨by linarith,by linarith⟩
  have ha : (2:Rat)≤a ∧ a≤4 := by
    have hrr:=rBounds
    have H : (2:ℝ)≤(a:ℝ) ∧ (a:ℝ)≤4 := ⟨by linarith,by linarith⟩
    exact ⟨by exact_mod_cast H.1,by exact_mod_cast H.2⟩
  let seq : Nat→Fin 3→Rat := fun n=>
    match n with
    | 0 => ![1,2,1]
    | t+1=> ![(pairSeq a t).1,(pairSeq a t).2,0]
  have hpos (n:Nat) (hn:n≤k) : (1:Rat)≤(pairSeq a n).1 := by
    have he:=error_sum (a:ℝ) n
    have hi:=ideal n
    rw [hi.1,hi.2] at he
    have hn4 : (4:ℝ)^n≤4^k := pow_le_pow_right₀ (by norm_num) hn
    have hh: |(pairSeq (a:ℝ) n).1-2*r^n|≤1/10 := by
      have hp:=mul_le_mul_of_nonneg_left herr.le (show 0≤(4:ℝ)^n by positivity)
      have hq:=mul_le_mul_of_nonneg_right hn4 heps.le
      have heq:(4:ℝ)^k*eps=1/10:=by dsimp [eps];field_simp
      linarith [abs_nonneg ((pairSeq (a:ℝ) n).2-2*r^(n+1))]
    have hpow : 1≤r^n:=one_le_pow₀ (by have h:=rBounds.1;linarith)
    rw [abs_le] at hh
    have H:(1:ℝ)≤(pairSeq (a:ℝ) n).1:=by linarith
    rw [←(pair_cast a n).1] at H
    exact_mod_cast H
  refine ⟨fun i=>seq i.val,rfl,?_⟩
  intro i hi
  apply (step_iff _ _).2
  cases i with
  | zero =>
    simp [seq,pairSeq]
    constructor <;> linarith [ha.1,ha.2]
  | succ n =>
    have Hp:=hpos n (by omega)
    simp only [seq,pairSeq,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    refine ⟨Hp,?_⟩
    simp <;> ring_nf <;> norm_num

theorem solution : TerminatingUnboundedSLCLoop := by
  right;left
  exact ⟨3,by decide,loop,terminating,⟨![1,2,1],finite_runs⟩⟩

end VER0101

theorem BR.solution : DriveCurated.Batch236.SE999.TerminatingUnboundedSLCLoop :=
  VER0101.solution
