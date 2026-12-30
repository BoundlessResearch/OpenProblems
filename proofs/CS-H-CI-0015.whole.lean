import Boundless.Problems.Curated.CS_H_CI_0015
/- CS-H-CI-0015. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0015
open Finset
variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

abbrev Decoder (I R : Type) := (I → Block R) → (I → Bool) → ℝ

def valid (D : Decoder I R) :=
  (∀ y θ, 0 ≤ D y θ) ∧ ∀ y, ∑ θ, D y θ = 1

def success (p : I → R × Bool → ℝ) (D : Decoder I R) (θ : I → Bool) :=
  ∑ x : I → Noise R, (∏ i, law (p i) (x i)) * D (data θ x) θ

def blank : Noise R := fun _ => none

theorem massSum (p : ℝ) : ∑ z, mass p z = 1 := by
  rw [Fintype.sum_option]
  simp [mass]
  ring

theorem total (p : R × Bool → ℝ) : ∑ x, law p x = 1 := by
  unfold law
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun j _ => massSum (p j)

omit [DecidableEq R] in
theorem lawPos {p : R × Bool → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (x : Noise R) :
    0 ≤ law p x := by
  apply prod_nonneg
  intro j _
  cases x j
  · exact sub_nonneg.mpr (hp j).2
  exact div_nonneg (hp j).1 (by norm_num)

def pay (x : Noise R) : ℝ := if x = blank then 1/2 else 1

theorem avePay (p : R × Bool → ℝ) :
    ∑ x, law p x * pay x = 1 - (∏ j, (1-p j))/2 := by
  have eq (x : Noise R) : law p x * pay x =
      law p x - (if x = blank then law p x/2 else 0) := by
    unfold pay
    split <;> ring
  simp_rw [eq]
  rw [sum_sub_distrib,total]
  simp [law,blank,mass]

theorem average (p : I → R × Bool → ℝ) :
    ∑ x : I → Noise R, (∏ i, law (p i) (x i)) * (∏ i, pay (x i)) = limit p := by
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : I => Noise R) (fun i z => law (p i) z * pay z)]
  simp_rw [avePay]
  rfl

def gate (x : Noise R) (b : Bool) : ℝ :=
  if x = blank ∧ b = true then 0 else 1

def tag (x : I → Noise R) (θ : I → Bool) (i : I) :=
  if x i = blank then false else θ i

omit [DecidableEq R] in
theorem cap {D : Decoder I R} (hd : valid D) (x : I → Noise R) :
    ∑ θ, D (data θ x) θ ≤ (Fintype.card (I → Bool) : ℝ) * ∏ i, pay (x i) := by
  let w := fun z : I → Bool => ∏ i, gate (x i) (z i)
  have hw (z) : 0 ≤ w z := prod_nonneg fun _ _ => by unfold gate; split <;> norm_num
  have hit (θ : I → Bool) : w (tag x θ) = 1 := by
    apply prod_eq_one
    intro i _
    by_cases e : x i = blank <;> simp [gate,tag,e]
  have same (θ : I → Bool) : data (tag x θ) x = data θ x := by
    funext i r
    by_cases e : x i = blank
    · cases h : θ i <;> simp [data,tag,e,see,blank,val,rotate,h]
    simp [data,tag,e]
  calc
    _ ≤ ∑ θ, ∑ z, w z * D (data z x) θ := by
      apply sum_le_sum
      intro θ _
      have h := single_le_sum (f := fun z => w z * D (data z x) θ)
        (fun z _ => mul_nonneg (hw z) (hd.1 _ _)) (mem_univ (tag x θ))
      simpa only [hit,same,one_mul] using h
    _ = ∑ z, w z := by
      rw [sum_comm]
      simp_rw [← mul_sum,hd.2,mul_one]
    _ = _ := by
      unfold w
      rw [← Fintype.prod_sum,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
        ← card_univ, ← prod_const, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      by_cases e : x i = blank <;> norm_num [gate,pay,e]

theorem converse (p : I → R × Bool → ℝ) (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1)
    {D : Decoder I R} (hd : valid D) {a : ℝ} (ha : ∀ θ, a ≤ success p D θ) :
    a ≤ limit p := by
  let N := (Fintype.card (I → Bool) : ℝ)
  have hn : 0 < N := by unfold N; positivity
  apply le_of_mul_le_mul_left _ hn
  calc
    _ = ∑ _θ : I → Bool, a := by simp [N]
    _ ≤ ∑ θ, success p D θ := sum_le_sum fun θ _ => ha θ
    _ = ∑ x : I → Noise R, (∏ i, law (p i) (x i)) * ∑ θ, D (data θ x) θ := by
      unfold success
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ x : I → Noise R, (∏ i, law (p i) (x i)) * (N * ∏ i, pay (x i)) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (cap hd x)
        (prod_nonneg fun i _ => lawPos (hp i) _)
    _ = _ := by
      rw [← average p,mul_sum]
      exact sum_congr rfl fun x _ => by ring

omit [Fintype R] [DecidableEq R] in
theorem overlap (x z : Noise R) (h : see true x = see false z) : x = blank ∧ z = blank := by
  have e (r : R) : x (r,false) = none ∧ x (r,true) = none ∧
      z (r,false) = none ∧ z (r,true) = none := by
    have a := congrArg Prod.fst (congrFun h r)
    have b := congrArg Prod.snd (congrFun h r)
    simp only [see,rotate,ite_true, Bool.false_eq_true,ite_false] at a b
    generalize x (r,false) = u at a b ⊢
    generalize x (r,true) = v at a b ⊢
    generalize z (r,false) = l at a ⊢
    generalize z (r,true) = k at b ⊢
    have m (d : Option Bool) : d = none ∨ d = some true ∨ d = some false := by
      cases d with
      | none => simp
      | some d => cases d <;> simp
    rcases m u with rfl|rfl|rfl <;> rcases m v with rfl|rfl|rfl <;>
      rcases m l with rfl|rfl|rfl <;> norm_num [val] at a
    rcases m k with rfl|rfl|rfl <;> norm_num [val] at b ; simp
  constructor
  · funext ⟨r,b⟩
    cases b
    · exact (e r).1
    exact (e r).2.1
  funext ⟨r,b⟩
  cases b
  · exact (e r).2.2.1
  exact (e r).2.2.2

open scoped Classical in
def guess (y : Block R) (b : Bool) : ℝ :=
  if y = see false blank then 1/2 else
    if (∃ z, see false z = y) then (if b then 0 else 1) else (if b then 1 else 0)

def decode (y : I → Block R) (θ : I → Bool) := ∏ i, guess (y i) (θ i)

theorem ok : valid (decode : Decoder I R) := by
  constructor
  · intro y θ
    apply prod_nonneg
    intro i _
    unfold guess
    split_ifs <;> norm_num
  intro y
  unfold decode
  rw [← Fintype.prod_sum]
  apply prod_eq_one
  intro i _
  simp only [Fintype.sum_bool,guess,ite_true,Bool.false_eq_true,ite_false]
  split_ifs <;> norm_num

theorem right (x : Noise R) (b : Bool) : guess (see b x) b = pay x := by
  have zero : see true (blank : Noise R) = see false blank := by
    funext r
    simp [see,rotate,blank,val]
  by_cases hx : x = blank
  · subst x
    cases b <;> simp [guess,pay,zero]
  have ne : see b x ≠ see false blank := by
    cases b
    · intro e
      exact hx (overlap blank x (zero.trans e.symm)).2
    exact fun e => hx (overlap x blank e).1
  cases b
  · have et : ∃ z, see false z = see false x := ⟨x,rfl⟩
    simp [guess,pay,ne,hx,et]
  have et : ¬ ∃ z, see false z = see true x := by
    rintro ⟨z,h⟩
    exact hx (overlap x z h.symm).1
  simp [guess,pay,ne,hx,et]

theorem attain (p : I → R × Bool → ℝ) (θ : I → Bool) :
    success p decode θ = limit p := by
  unfold success decode data
  simp_rw [right]
  exact average p

theorem threshold (p : I → R × Bool → ℝ) (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1) (a : ℝ) :
    (∃ D, valid D ∧ ∀ θ, a ≤ success p D θ) ↔ a ≤ limit p := by
  constructor
  · rintro ⟨D,hd,h⟩
    exact converse p hp hd h
  intro ha
  exact ⟨decode,ok,fun θ => by rw [attain]; exact ha⟩

open scoped Classical in
def readBit (M : Mat I) (i : I) : Bool :=
  if ∃ j, 9/10 < |M (i,false) j| then false else true

theorem recover {M : Mat I} {θ : I → Bool} (hm : near M θ) : readBit M = θ := by
  obtain ⟨σ,s,hs,h⟩ := hm
  funext i
  unfold readBit
  cases he : θ i
  · apply ite_eq_left
    let j := σ.symm (i,false)
    refine ⟨j,?_⟩
    have hv : mixing θ (i,false) (σ j) = 1 := by simp [j,mixing,he,rotate]
    have a := abs_sub_abs_le_abs_sub (s j * mixing θ (i,false) (σ j)) (M (i,false) j)
    rw [abs_sub_comm,abs_mul,hs,hv,abs_one] at a
    have hz := h (i,false) j
    rw [hv] at hz
    linarith
  apply ite_eq_right
  rintro ⟨j,hj⟩
  have bound (k : I × Bool) : |mixing θ (i,false) k| ≤ 4/5 := by
    obtain ⟨k,b⟩ := k
    by_cases e : i = k
    · subst k
      cases b <;> norm_num [mixing,rotate,he]
    norm_num [mixing,e]
  have a := abs_sub_abs_le_abs_sub (M (i,false) j) (s j * mixing θ (i,false) (σ j))
  rw [abs_mul,hs,one_mul] at a
  linarith [h (i,false) j,bound (σ j)]

theorem optimal (p : I → R × Bool → ℝ) (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1) (a : ℝ) :
    possible p a ↔ a ≤ limit p := by
  classical
  rw [← threshold p hp]
  constructor
  · rintro ⟨K,inst,w,out,hw,hs,ha⟩
    let D : Decoder I R := fun y θ => ∑ k, if readBit (out y k) = θ then w y k else 0
    refine ⟨D,⟨?_,?_⟩,fun θ => (ha θ).trans ?_⟩
    · intro y θ
      apply sum_nonneg
      intro k _
      split
      · exact hw _ _
      exact le_rfl
    · intro y
      unfold D
      rw [sum_comm]
      simp [hs]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => lawPos (hp i) (x i))
    apply sum_le_sum
    intro k _
    split
    · next h => rw [ite_eq_left (recover h)]
    split
    · exact hw _ _
    exact le_rfl
  rintro ⟨D,hd,ha⟩
  refine ⟨I → Bool,inferInstance,D,fun _ z => mixing z,hd.1,hd.2,fun θ => (ha θ).trans ?_⟩
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => lawPos (hp i) (x i))
  have hn : near (mixing θ) θ := ⟨Equiv.refl _,fun _ => 1,by simp,by intros; norm_num⟩
  have h := single_le_sum (f := fun z => if near (mixing z) θ then D (data θ x) z else 0)
    (fun z _ => by split; exact hd.1 _ _; exact le_rfl) (mem_univ θ)
  rw [ite_eq_left hn] at h
  exact h

omit [Fintype R] [DecidableEq R] in
theorem matrixData (θ : I → Bool) (x : I → Noise R) (i : I) (r : R) (b : Bool) :
    (∑ j : I × Bool, mixing θ (i,b) j * val (x j.1 (r,j.2))) =
    (if b then (data θ x i r).2 else (data θ x i r).1) := by
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · cases b <;> cases h : θ i <;> simp [mixing,rotate,data,see,h] <;> ring
  · intro j _ h
    simp [mixing,Ne.symm h]
  simp

theorem balanced (d n : ℕ) (p a : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    possible (fun (_ : Fin d) (_ : Fin n × Bool) => p) a ↔
      a ≤ (1 - (1-p)^(n*2)/2)^d := by
  rw [optimal _ (fun _ _ => hp)]
  simp [limit]

theorem necessity (d n : ℕ) (p δ : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (h : possible (fun (_ : Fin d) (_ : Fin n × Bool) => p) (1-δ)) :
    d * (1-p)^(n*2) * (1-δ) ≤ 2*δ := by
  let u := (1-p)^(n*2)/2
  have hu : 0 ≤ u := div_nonneg (pow_nonneg (by linarith [hp.2]) _) (by norm_num)
  have hv : u ≤ 1 := by
    have hb : (1-p)^(n*2) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1] : 1-p ≤ 1)
    unfold u
    linarith
  have hh : 1-δ ≤ (1-u)^d := (balanced d n p _ hp).mp h
  have he : 1+(d:ℝ)*u ≤ (1+u)^d := by
    exact one_add_mul_le_pow (by linarith) d
  have ht : (1+(d:ℝ)*u)*(1-δ) ≤ 1 := by
    calc
      _ ≤ (1+(d:ℝ)*u)*(1-u)^d := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ (1+u)^d*(1-u)^d := mul_le_mul_of_nonneg_right he (pow_nonneg (by linarith) _)
      _ ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hv)) (by nlinarith [sq_nonneg u])
  unfold u at ht
  linarith


end Boundless.Curated.CS_H_CI_0015

open Boundless.Curated.CS_H_CI_0015 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0015.OpenProblem := by
  intro I R fi di fr dr p hp
  exact optimal p hp

#print axioms BR.solution
