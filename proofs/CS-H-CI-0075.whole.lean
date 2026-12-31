import Boundless.Problems.Curated.CS_H_CI_0075
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Boundless.Curated.CS_H_CI_0075

-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
-- Nonnegative feasibility alternative for finite screening LPs.
namespace FiniteElimination
variable {I D : Type} [Fintype I]

lemma extend (a b : I → ℝ) (neg : ∀ i, a i ≤ 0 → b i ≤ 0)
    (pair : ∀ i j, 0 < a i → a j < 0 → (-a j)*b i + a i*b j ≤ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, b i ≤ a i*t := by
  classical
  let S := (Finset.univ.filter fun i => 0 < a i).image fun i => b i / a i
  let T := insert (0 : ℝ) S
  have ht : T.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨T.max' ht, Finset.le_max' _ _ (Finset.mem_insert_self _ _), ?_⟩
  intro j
  rcases lt_trichotomy (a j) 0 with hj|hj|hj
  · rw [mul_comm, ← le_div_iff_of_neg hj]
    apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact div_nonneg_of_nonpos (neg j hj.le) hj.le
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have h := (Finset.mem_filter.mp hi).2
    rw [le_div_iff_of_neg hj, div_mul_eq_mul_div, le_div_iff₀ h]
    nlinarith [pair i j h hj]
  · rw [hj, zero_mul]
    exact neg j hj.le
  · rw [mul_comm, ← div_le_iff₀ hj]
    have hm : b j / a j ∈ S :=
      (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
    exact Finset.le_max' T _ (Finset.mem_insert_of_mem hm)


lemma transfer {R : Type} [Fintype R] (u : R → ℝ) (B : R → I → ℝ) (v : I → ℝ) :
    dot (fun i => ∑ r, u r * B r i) v = dot u (fun r => dot (B r) v) := by
  unfold dot
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem alternative (s : Finset D) :
    ∀ {J : Type} [Fintype J] (A : D → J → ℝ) (b : J → ℝ),
    (∀ w : J → ℝ, (∀ j, 0 ≤ w j) → (∀ d ∈ s, dot w (A d) ≤ 0) →
      dot w b ≤ 0) →
    ∃ x : D → ℝ, (∀ d, 0 ≤ x d) ∧ ∀ j, b j ≤ ∑ d ∈ s, A d j * x d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro J inst A b h
    refine ⟨fun _ => 0, fun _ => le_rfl, fun i => ?_⟩
    have g := h (fun j => if j = i then 1 else 0)
      (by intro j; split <;> simp) (by simp)
    simpa [dot] using g
  | @insert d s hd ih =>
    intro J inst A b h
    let a := A d
    let e (i : J) (j : J) : ℝ := if j = i then 1 else 0
    let B : J ⊕ (J × J) → J → ℝ := Sum.elim
      (fun i j => if a i ≤ 0 then e i j else 0)
      (fun p j => if 0 < a p.1 ∧ a p.2 < 0 then
        (-a p.2)*e p.1 j + a p.1*e p.2 j else 0)
    have pos (r) (j) : 0 ≤ B r j := by
      have he (i) : 0 ≤ e i j := by unfold e; split <;> simp
      rcases r with i|⟨i,k⟩
      · simp only [B, Sum.elim_inl]; split; exact he _; exact le_rfl
      · simp only [B, Sum.elim_inr]; split
        · rename_i hh
          exact add_nonneg (mul_nonneg (neg_nonneg.mpr hh.2.le) (he _))
            (mul_nonneg hh.1.le (he _))
        · exact le_rfl
    have single (v : J → ℝ) (i) (hi : a i ≤ 0) :
        dot (B (.inl i)) v = v i := by simp [dot, B, hi, e]
    have two (v : J → ℝ) (i k) (hi : 0 < a i) (hk : a k < 0) :
        dot (B (.inr (i,k))) v = -a k*v i + a i*v k := by
      simp [dot, B, hi, hk, e, add_mul, Finset.sum_add_distrib]
    have non (r) : dot (B r) a ≤ 0 := by
      rcases r with i|⟨i,k⟩
      · by_cases hi : a i ≤ 0
        · rw [single a i hi]; exact hi
        · simp [dot, B, hi]
      · by_cases hh : 0 < a i ∧ a k < 0
        · rw [two a i k hh.1 hh.2]; linarith
        · simp [dot, B, hh]
    obtain ⟨x,hx,hs⟩ := ih (fun l r => dot (B r) (A l)) (fun r => dot (B r) b)
      (by
        intro u hu hc
        rw [← transfer]
        apply h
        · intro j; exact Finset.sum_nonneg fun r _ => mul_nonneg (hu r) (pos r j)
        intro l hl
        rw [transfer]
        rcases Finset.mem_insert.mp hl with rfl|hl
        · exact Finset.sum_nonpos fun r _ => mul_nonpos_of_nonneg_of_nonpos (hu r) (non r)
        · exact hc l hl)
    let rem (j) := b j - ∑ l ∈ s, A l j * x l
    obtain ⟨t,ht,hh⟩ := extend a rem (by
      intro i hi
      have g := hs (.inl i)
      simp only [single _ i hi] at g
      exact sub_nonpos.mpr g) (by
      intro i k hi hk
      have g := hs (.inr (i,k))
      simp only [two _ i k hi hk, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum] at g
      unfold rem
      linarith)
    refine ⟨fun l => if l = d then t else x l, ?_, ?_⟩
    · intro l; dsimp only; split; exact ht; exact hx l
    intro j
    dsimp only
    rw [Finset.sum_insert hd, ite_eq_left rfl]
    have g : (∑ l ∈ s, A l j * (if l = d then t else x l)) =
        ∑ l ∈ s, A l j * x l := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [ite_eq_right (show l ≠ d from fun eq => hd (eq ▸ hl))]
    rw [g]
    exact sub_le_iff_le_add.mp (hh j)
end FiniteElimination
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Mediation
open FiniteElimination
variable {D R : Type} [Fintype D] [Fintype R]

def fits (A : R → D → ℝ) (b : R → ℝ) (p : D → ℝ) :=
  (∀ d, 0 ≤ p d) ∧ ∀ i, dot p (A i) ≤ b i

theorem certificate (A : R → D → ℝ) (b : R → ℝ) (f : D → ℝ) (t : ℝ)
    (mass : ∃ i, ∀ d, A i d = 1) :
    (∀ p, fits A b p → dot p f ≤ t) ↔
    ∃ v : R → ℝ, (∀ i, 0 ≤ v i) ∧ (∀ d, f d ≤ ∑ i, A i d * v i) ∧
      dot v b ≤ t := by
  constructor
  · intro h
    let M (i : R) (d : Option D) := d.elim (-b i) (A i)
    let B (d : Option D) := d.elim (-t) f
    obtain ⟨v,hv,g⟩ := alternative Finset.univ M B (by
      intro u hu hc
      have scale (i : R) : ∑ d, u (some d) * A i d ≤ u none * b i := by
        have k := hc i (Finset.mem_univ _)
        simp [dot, M, Fintype.sum_option] at k
        linarith
      simp [dot, B, Fintype.sum_option]
      rcases (hu none).eq_or_lt with he|hp
      · obtain ⟨i,hi⟩ := mass
        have k := scale i
        simp [hi, ← he] at k
        have hz (d : D) : u (some d) = 0 := by
          exact le_antisymm ((Finset.single_le_sum (f := fun l => u (some l))
            (fun _ _ => hu _) (Finset.mem_univ d)).trans k) (hu _)
        simp [hz, ← he]
      · have eq (z : D → ℝ) :
            dot (fun d => u (some d) / u none) z =
            (∑ d, u (some d)*z d) / u none := by
          simp only [dot,div_eq_mul_inv,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intros
          ring
        have k := h (fun d => u (some d) / u none) (by
          refine ⟨fun d => div_nonneg (hu _) hp.le, fun i => ?_⟩
          rw [eq,div_le_iff₀ hp,mul_comm (b i)]
          exact scale i)
        rw [eq,div_le_iff₀ hp] at k
        linarith)
    exact ⟨v,hv,fun d => g (some d), by
      simpa [B,M,dot,mul_comm,Finset.sum_neg_distrib] using g none⟩
  · rintro ⟨v,hv,hg,ht⟩ p ⟨hp,hb⟩
    calc
      _ ≤ ∑ d, p d * ∑ i, A i d * v i :=
        Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hg d) (hp d)
      _ = ∑ i, dot p (A i) * v i := by
        simp_rw [dot,Finset.mul_sum,Finset.sum_mul,mul_assoc]
        rw [Finset.sum_comm]
      _ ≤ ∑ i, b i * v i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (hv i)
      _ = dot v b := by simp [dot,mul_comm]
      _ ≤ _ := ht
end Mediation

namespace Mediation
open FiniteElimination
variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq M]
variable {R : Type} [Fintype R]
theorem negligible (A : R → Atom X M → ℝ) (b : R → ℝ)
    (q : X → M → ℝ) (ε : ℝ) (mass : ∃ i, ∀ d, A i d = 1) :
    (∀ p, fits A b p → |dot p natural - dot p (randomDraw q)| ≤ ε) ↔
    ∀ s : Bool, ∃ v : R → ℝ, (∀ i, 0 ≤ v i) ∧
      (∀ d, (if s then discrepancy q d else -discrepancy q d) ≤ ∑ i, A i d * v i) ∧
      dot v b ≤ ε := by
  have eq (p : Atom X M → ℝ) : dot p natural - dot p (randomDraw q) = dot p (discrepancy q) := by
    simp [dot,discrepancy,mul_sub,Finset.sum_sub_distrib]
  have neg (p : Atom X M → ℝ) : dot p (fun d => -discrepancy q d) = -dot p (discrepancy q) := by
    simp [dot,Finset.sum_neg_distrib]
  constructor
  · intro h s
    apply (certificate A b (fun d => if s then discrepancy q d else -discrepancy q d) ε mass).mp
    intro p hp
    have g := h p hp
    rw [eq, abs_le] at g
    cases s
    · change dot p (fun d => -discrepancy q d) ≤ ε
      rw [neg]; linarith
    · exact g.2
  · intro h p hp
    have l := (certificate A b (fun d => -discrepancy q d) ε mass).mpr (h false) p hp
    have u := (certificate A b (discrepancy q) ε mass).mpr (h true) p hp
    rw [neg] at l
    rw [eq, abs_le]
    exact ⟨by linarith,u⟩
end Mediation

namespace Mediation
open FiniteElimination
variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq M] [DecidableEq X]
theorem cost (z : Data X M) (ε : ℝ) :
    (∀ p : Atom X M → ℝ, (∀ d, 0 ≤ p d) → (∀ i, dot p (feature i) = datum z i) →
      |dot p natural - dot p (randomDraw z.q)| ≤ ε) ↔
    ∀ s : Bool, ∃ v : Bool × Moment X M → ℝ, (∀ i, 0 ≤ v i) ∧
      (∀ d, (if s then discrepancy z.q d else -discrepancy z.q d) ≤ ∑ i, rows i d * v i) ∧
      dot v (levels z) ≤ ε := by
  rw [← negligible rows (levels z) z.q ε ⟨(true,.inl ()),fun _ => rfl⟩]
  constructor
  · intro h p hp
    apply h p hp.1
    intro i
    have g := hp.2 (false,i)
    simp [rows,levels,dot,Finset.sum_neg_distrib] at g
    exact le_antisymm (hp.2 (true,i)) g
  · intro h p hp eq
    apply h p
    refine ⟨hp, ?_⟩
    rintro ⟨s,i⟩
    cases s
    · have g := eq i
      simp [dot] at g
      simp [dot,rows,levels,Finset.sum_neg_distrib,g]
    · exact (eq i).le
end Mediation
-- Bin Huang (@benny108), assisted by OpenAI Codex.
namespace Mediation
open FiniteElimination
section
variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]
def law (p : I → Y → ℝ) (f : I → Y) := ∏ i, p i (f i)
lemma totalLaw (p : I → Y → ℝ) (h : ∀ i, ∑ y, p i y = 1) :
    ∑ f, law p f = 1 := by
  unfold law
  rw [← Fintype.prod_sum (κ := fun _ => Y) p]
  simp [h]

lemma marginal (p : I → Y → ℝ) (h : ∀ i, ∑ y, p i y = 1)
    (j : I) (g : Y → ℝ) :
    ∑ f, law p f * g (f j) = ∑ y, p j y * g y := by
  let u (i : I) (y : Y) := p i y * (if j = i then g y else 1)
  have a (f : I → Y) : (∏ i, u i (f i)) = law p f * g (f j) := by
    simp only [u, Finset.prod_mul_distrib,law]; rw [Fintype.prod_ite_eq j (fun i => g (f i))]
  have b (i : I) : (∑ y, u i y) = if j = i then ∑ y, p i y * g y else 1 := by
    by_cases e : j = i
    · subst i; simp [u]
    · simp [u,e,h]
  have t := Fintype.prod_sum (κ := fun _ => Y) u
  simp_rw [a,b] at t
  simpa using t.symm
end

variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq M]
def coin (p : ℝ) (b : Bool) := if b then p else 1-p
lemma normCoin (p : ℝ) : ∑ b, coin p b = 1 := by simp [coin]
def arm (z : Data X M) (x : X) (a : Bool) := law (fun m => coin (z.y x a m))
def resp (z : Data X M) (x : X) := law (arm z x)
def joint (z : Data X M) (d : Atom X M) :=
  z.weight d.1 * (z.q d.1 d.2.1 * resp z d.1 d.2.2)

lemma normArm (z : Data X M) (x : X) (a : Bool) : ∑ f, arm z x a f = 1 :=
  totalLaw _ (fun _ => normCoin _)
lemma normResp (z : Data X M) (x : X) : ∑ f, resp z x f = 1 :=
  totalLaw _ (normArm z x)
lemma margResp (z : Data X M) (x : X) (a : Bool) (m : M) :
    ∑ f, resp z x f * (if f a m then 1 else 0) = z.y x a m := by
  unfold resp
  rw [marginal _ (normArm z x) a (fun r => if r m then 1 else 0)]
  unfold arm
  rw [marginal _ (fun _ => normCoin _) m (fun b => if b then 1 else 0)]
  simp [coin]

omit [DecidableEq M] in
lemma positiveJoint (z : Data X M) (d : Atom X M) : 0 ≤ joint z d := by
  apply mul_nonneg (z.positive _).le
  apply mul_nonneg (z.prob _ _)
  unfold resp law
  apply Finset.prod_nonneg
  intro a _
  unfold arm law
  apply Finset.prod_nonneg
  intro m _
  unfold coin
  dsimp only
  split
  · exact (z.unit _ _ _).1
  · exact sub_nonneg.mpr (z.unit _ _ _).2

variable [DecidableEq X]
lemma jointMoment (z : Data X M) (i : Moment X M) :
    dot (joint z) (feature i) = datum z i := by
  rcases i with _|⟨x,m⟩|⟨x,a,m⟩
  · simp only [dot, joint, feature, datum, mul_one, Fintype.sum_prod_type,
      ← Finset.mul_sum, normResp,z.norm,z.total]
  · simp only [dot, joint, feature, datum, Fintype.sum_prod_type, ite_and,
      ← mul_assoc, mul_ite, mul_zero, mul_one, Finset.sum_ite_irrel,
      Finset.sum_const_zero, ← Finset.mul_sum, normResp]
    simp
  · simp only [dot, joint, feature, datum, Fintype.sum_prod_type, ite_and,
      mul_assoc, ← Finset.mul_sum]
    have g (u : X) : (∑ i, resp z u i * (if u = x then (if i a m then 1 else 0) else 0)) = if u = x then z.y u a m else 0 := by
      by_cases h : u = x
      · simpa only [ite_eq_left h] using margResp z u a m
      · simp [h]
    simp only [g, ← Finset.sum_mul, z.norm, one_mul]
    simp
end Mediation
namespace Mediation
open FiniteElimination
lemma closedLP {D R : Type} [Fintype D] [Fintype R]
    (M : D → R → ℝ) (b : R → ℝ) (f : D → ℝ)
    (S : Set ℝ) (ne : S.Nonempty)
    (repr : ∀ c ∈ S, ∃ u : D → ℝ, (∀ d, 0 ≤ u d) ∧
      (∀ r, b r ≤ ∑ d, M d r * u d) ∧ dot u f = c) :
    ∃ u : D → ℝ, (∀ d, 0 ≤ u d) ∧ (∀ r, b r ≤ ∑ d, M d r * u d) ∧
      dot u f ≤ sInf S := by
  let N (d : D) : Option R → ℝ := fun o => Option.elim o (-f d) (M d)
  let B (c : ℝ) : Option R → ℝ := fun o => Option.elim o (-c) b
  obtain ⟨u,hu,g⟩ := alternative Finset.univ N (B (sInf S)) (by
    intro w hw hc
    have aux (c) (h : c ∈ S) : dot w (B c) ≤ 0 := by
      obtain ⟨v,hv,hm,rfl⟩ := repr c h
      have l (r : Option R) : B (dot v f) r ≤ ∑ d, N d r * v d := by
        cases r with
        | some i => exact hm i
        | none => simp [N,B,dot,Finset.sum_neg_distrib,mul_comm]
      calc
        _ ≤ ∑ r, w r * ∑ d, N d r * v d :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (l r) (hw r)
        _ = ∑ d, dot w (N d) * v d := by
          simp_rw [dot, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
        _ ≤ 0 := Finset.sum_nonpos fun d hd => mul_nonpos_of_nonpos_of_nonneg (hc d hd) (hv d)
    simp [dot, Fintype.sum_option, B] at aux ⊢
    rcases (hw none).eq_or_lt with he|hp
    · obtain ⟨c,hc'⟩ := ne
      simpa [← he] using aux c hc'
    have lb : (∑ r, w (some r) * b r) / w none ≤ sInf S := by
      apply le_csInf ne
      intro c h
      rw [div_le_iff₀ hp]
      linarith [aux c h]
    rw [div_le_iff₀ hp] at lb
    linarith)
  refine ⟨u,hu,fun r => g (some r), ?_⟩
  simpa [B,N,dot,Finset.sum_neg_distrib,mul_comm] using g none
variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq M] [DecidableEq X]
lemma massOne {z : Data X M} {p : Atom X M → ℝ} (h : consistent z p) :
    ∑ d, p d = 1 := by
  simpa [dot,feature,datum] using h.2 (.inl ())

lemma extreme (z : Data X M) (f : Atom X M → ℝ) :
    ∃ p, consistent z p ∧ ∀ q, consistent z q → dot q f ≤ dot p f := by
  let A (d : Atom X M) (i : Bool × Moment X M) := -rows i d
  let B (i : Bool × Moment X M) := -levels z i
  let g (d : Atom X M) := -f d
  let S : Set ℝ := {t | ∃ p, consistent z p ∧ dot p g = t}
  have ne : S.Nonempty := ⟨_,joint z,⟨positiveJoint z,jointMoment z⟩,rfl⟩
  have conv (u : Atom X M → ℝ) :
      (∀ i, B i ≤ ∑ d, A d i * u d) ↔ ∀ i, dot u (feature i) = datum z i := by
    constructor
    · intro h i
      have a := h (true,i)
      have b := h (false,i)
      simp [B,A,levels,rows,Finset.sum_neg_distrib,mul_comm] at a b
      unfold dot
      exact le_antisymm a b
    · intro h
      rintro ⟨s,i⟩
      have k := h i
      unfold dot at k
      cases s <;> simp [A,B,levels,rows,Finset.sum_neg_distrib,mul_comm (feature i _),k]
  obtain ⟨p,hp,hA,hg⟩ := closedLP A B g S ne (by
    rintro _ ⟨u,h,rfl⟩
    exact ⟨u,h.1,(conv u).mpr h.2,rfl⟩)
  have bd : BddBelow S := by
    refine ⟨-(∑ d, |g d|), ?_⟩
    rintro _ ⟨u,h,rfl⟩
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro d _
    have le : u d ≤ 1 := (Finset.single_le_sum (f := u) (fun i _ => h.1 i)
      (Finset.mem_univ d)).trans_eq (massOne h)
    have k := mul_le_mul_of_nonneg_left (neg_abs_le (g d)) (h.1 d)
    linarith [mul_le_of_le_one_left (abs_nonneg (g d)) le]
  refine ⟨p,⟨hp,(conv p).mp hA⟩, ?_⟩
  intro q hq
  have k := hg.trans (csInf_le bd (show dot q g ∈ S from ⟨q,hq,rfl⟩))
  simpa [dot,g,Finset.sum_neg_distrib] using k
end Mediation

namespace Mediation
open FiniteElimination
variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq M] [DecidableEq X]
theorem worst (z : Data X M) :
    ∃ p, consistent z p ∧ ∀ q, consistent z q → gap z q ≤ gap z p := by
  let f := discrepancy z.q
  obtain ⟨u,hu,hi⟩ := extreme z f
  obtain ⟨l,hl,lo⟩ := extreme z (fun d => -f d)
  have g (p) : gap z p = |dot p f| := by
    simp [gap,f,dot,discrepancy,mul_sub,Finset.sum_sub_distrib]
  have b (q) (h : consistent z q) : gap z q ≤ max (gap z l) (gap z u) := by
    simp only [g]
    have k := lo q h
    have m : dot l f ≤ dot q f := by simpa [dot,Finset.sum_neg_distrib] using k
    apply abs_le.mpr
    constructor
    · have r := (neg_le_abs (dot l f)).trans (le_max_left |dot l f| |dot u f|)
      linarith
    · exact (hi q h).trans ((le_abs_self _).trans (le_max_right _ _))
  rcases le_total (gap z l) (gap z u) with h|h
  · exact ⟨u,hu,fun q hq => (b q hq).trans_eq (max_eq_right h)⟩
  · exact ⟨l,hl,fun q hq => (b q hq).trans_eq (max_eq_left h)⟩
end Mediation
-- Bin Huang (@benny108), assisted by OpenAI Codex.
namespace Mediation
open FiniteElimination
variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq M]

lemma frechet (up : Bool) (q y : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hy : 0 ≤ y) (hv : y ≤ 1) :
    0 ≤ edge up q y ∧ edge up q y ≤ q ∧
    0 ≤ y-edge up q y ∧ y-edge up q y ≤ 1-q := by
  cases up <;> simp only [edge,ite_true,Bool.false_eq_true,ite_false]
  · rcases le_total 0 (q+y-1) with h|h
    · rw [max_eq_right h]; refine ⟨?_,?_,?_,?_⟩ <;> linarith
    · rw [max_eq_left h]; refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · rcases le_total q y with h|h
    · rw [min_eq_left h]; refine ⟨?_,?_,?_,?_⟩ <;> linarith
    · rw [min_eq_right h]; refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma splitMass (x t : ℝ) (h : 0 ≤ x) (g : x ≤ t) : t*(x/t) = x := by
  by_cases e : t = 0
  · rw [e,zero_mul]; linarith
  exact mul_div_cancel₀ _ e
lemma unitRatio (x t : ℝ) (h : 0 ≤ x) (g : x ≤ t) :
    0 ≤ x/t ∧ x/t ≤ 1 := by
  have ht := h.trans g
  refine ⟨div_nonneg h ht, ?_⟩
  rcases ht.eq_or_lt with e|e
  · simp [← e]
  exact (div_le_one e).mpr g

omit [DecidableEq M] in
lemma qle (z : Data X M) (x : X) (m : M) : z.q x m ≤ 1 :=
  (Finset.single_le_sum (f := z.q x) (fun i _ => z.prob x i)
    (Finset.mem_univ m)).trans_eq (z.norm x)

noncomputable def modified (z : Data X M) (s : Bool) (j : M) : Data X M :=
  { z with
    y := fun x a m => if j = m then target z s x a m / z.q x m
      else (z.y x a m - target z s x a m)/(1-z.q x m)
    unit := by
      intro x a m
      have h := frechet (decide (s = a)) _ _ (z.prob x m) (qle z x m)
        (z.unit x a m).1 (z.unit x a m).2
      split
      · exact unitRatio _ _ h.1 h.2.1
      · exact unitRatio _ _ h.2.2.1 h.2.2.2 }

lemma diagMass (z : Data X M) (s : Bool) (x : X) (a : Bool) (m : M) :
    z.q x m * (modified z s m).y x a m = target z s x a m := by
  have h := frechet (decide (s = a)) _ _ (z.prob x m) (qle z x m)
    (z.unit x a m).1 (z.unit x a m).2
  simp only [modified,ite_true]
  exact splitMass _ _ h.1 h.2.1

lemma mixMass (z : Data X M) (s : Bool) (x : X) (a : Bool) (m : M) :
    ∑ j, z.q x j * (modified z s j).y x a m = z.y x a m := by
  let v := (z.y x a m - target z s x a m)/(1-z.q x m)
  have h := frechet (decide (s = a)) _ _ (z.prob x m) (qle z x m)
    (z.unit x a m).1 (z.unit x a m).2
  have hv : (1-z.q x m)*v = z.y x a m - target z s x a m :=
    splitMass _ _ h.2.2.1 h.2.2.2
  have eq (j) : z.q x j * (modified z s j).y x a m =
      z.q x j * v + if j = m then target z s x a m - z.q x m*v else 0 := by
    by_cases e : j = m
    · subst j; rw [diagMass]; simp
    · simp [modified,e,v]
  simp only [eq, Finset.sum_add_distrib, ← Finset.sum_mul,z.norm]
  simp
  linarith

noncomputable def coupling (z : Data X M) (s : Bool) (d : Atom X M) :=
  joint (modified z s d.2.1) d
variable [DecidableEq X]
theorem simultaneous (z : Data X M) (s : Bool) : consistent z (coupling z s) := by
  refine ⟨fun d => positiveJoint (modified z s d.2.1) d, ?_⟩
  intro i
  rcases i with _|⟨x,m⟩|⟨x,a,m⟩
  · simp only [dot,coupling,joint,feature,datum,mul_one,Fintype.sum_prod_type,
      ← Finset.mul_sum,normResp]
    change (∑ x, ∑ m, z.weight x * z.q x m) = 1
    simp [← Finset.mul_sum,z.norm,z.total]
  · simp only [dot,coupling,joint,feature,datum,Fintype.sum_prod_type,ite_and,
      ← mul_assoc,mul_ite,mul_zero,mul_one,Finset.sum_ite_irrel,
      Finset.sum_const_zero,← Finset.mul_sum,normResp]
    simp [modified]
  · have eq (u : X) (j : M) :
        (∑ f, resp (modified z s j) u f *
         (if u = x then (if f a m then 1 else 0) else 0)) =
          if u = x then (modified z s j).y u a m else 0 := by
      by_cases h : u = x
      · simpa only [ite_eq_left h] using margResp (modified z s j) u a m
      · simp [h]
    simp only [dot,coupling,joint,feature,datum,Fintype.sum_prod_type,ite_and,
      mul_assoc,← Finset.mul_sum,eq]
    change (∑ u, ∑ j, z.weight u * (z.q u j *
      (if u = x then (modified z s j).y u a m else 0))) = _
    simp only [mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero]
    simp [← Finset.mul_sum,mixMass]

def cell (p : Atom X M → ℝ) (x : X) (a : Bool) (m : M) :=
  ∑ d, p d * (if d.1 = x ∧ d.2.1 = m ∧ d.2.2 a m = true then 1 else 0)

theorem atEdge (z : Data X M) (s : Bool) (x : X) (a : Bool) (m : M) :
    cell (coupling z s) x a m = z.weight x * target z s x a m := by
  simp only [cell,coupling,joint,Fintype.sum_prod_type,ite_and,mul_assoc]
  have eq (u : X) (j : M) :
      (∑ f, resp (modified z s j) u f *
        (if u = x then (if j = m then (if f a m then 1 else 0) else 0) else 0)) =
      if u = x then (if j = m then (modified z s j).y u a m else 0) else 0 := by
    by_cases h : u = x
    · by_cases k : j = m
      · simpa only [ite_eq_left h,ite_eq_left k] using margResp (modified z s j) u a m
      · simp [k]
    · simp [h]
  simp only [← Finset.mul_sum,eq]
  simp only [mul_ite,mul_zero,Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp
  exact congrArg (fun y => z.weight x * y) (diagMass z s x a m)
end Mediation
namespace Mediation
open FiniteElimination
variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq M] [DecidableEq X]
lemma groupMass (z : Data X M) (p : Atom X M → ℝ) (h : consistent z p) (x : X) :
    ∑ d, p d * (if d.1 = x then 1 else 0) = z.weight x := by
  have g : (∑ m : M, dot p (feature (.inr (.inl (x,m))))) =
      ∑ m, z.weight x * z.q x m := Finset.sum_congr rfl fun m _ => h.2 _
  rw [← Finset.mul_sum,z.norm,mul_one] at g
  unfold dot at g
  rw [Finset.sum_comm] at g
  refine Eq.trans ?_ g
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.mul_sum]
  by_cases e : d.1 = x <;> simp [feature,e]

theorem bounds (z : Data X M) (p : Atom X M → ℝ) (h : consistent z p)
    (x : X) (a : Bool) (m : M) :
    z.weight x * edge false (z.q x m) (z.y x a m) ≤ cell p x a m ∧
    cell p x a m ≤ z.weight x * edge true (z.q x m) (z.y x a m) := by
  let u := feature (X := X) (M := M) (.inr (.inl (x,m)))
  let v := feature (X := X) (M := M) (.inr (.inr (x,a,m)))
  have hu : dot p u = z.weight x * z.q x m := h.2 _
  have hv : dot p v = z.weight x * z.y x a m := h.2 _
  have h0 : 0 ≤ cell p x a m := by
    apply Finset.sum_nonneg
    intro d _
    apply mul_nonneg (h.1 _)
    split <;> simp
  have left : cell p x a m ≤ dot p u := by
    apply Finset.sum_le_sum
    intro d _
    apply mul_le_mul_of_nonneg_left _ (h.1 _)
    simp only [u,feature]
    by_cases ex : d.1 = x <;> by_cases em : d.2.1 = m <;> by_cases ey : d.2.2 a m = true <;> norm_num [ex,em,ey]
  have right : cell p x a m ≤ dot p v := by
    apply Finset.sum_le_sum
    intro d _
    apply mul_le_mul_of_nonneg_left _ (h.1 _)
    simp only [v,feature]
    by_cases ex : d.1 = x <;> by_cases em : d.2.1 = m <;> by_cases ey : d.2.2 a m = true <;> norm_num [ex,em,ey]
  have lower : dot p u + dot p v - z.weight x ≤ cell p x a m := by
    rw [← groupMass z p h x]
    unfold dot
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro d _
    simp only [u,v,feature,← mul_add,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (h.1 _)
    by_cases ex : d.1 = x <;> by_cases em : d.2.1 = m <;>
      by_cases ey : d.2.2 a m = true <;> norm_num [ex,em,ey]
  rw [hu] at left lower
  rw [hv] at right lower
  simp only [edge,Bool.false_eq_true,ite_false,ite_true]
  constructor
  · rcases le_total 0 (z.q x m + z.y x a m - 1) with hi|hi
    · rw [max_eq_right hi]; linarith
    · rw [max_eq_left hi,mul_zero]; exact h0
  · rcases le_total (z.q x m) (z.y x a m) with hi|hi
    · rw [min_eq_left hi]; exact left
    · rw [min_eq_right hi]; exact right
end Mediation
namespace Mediation
open FiniteElimination
variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq M] [DecidableEq X]
lemma decompose (p : Atom X M → ℝ) :
    dot p natural = ∑ x, ∑ m, (cell p x true m - cell p x false m) := by
  simp only [cell,← Finset.sum_sub_distrib]
  conv_rhs =>
    enter [2,x]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp only [ite_and,← mul_sub,← Finset.mul_sum]
  congr 1
  have g (x : X) : (∑ m : M, ((if d.1 = x then (if d.2.1 = m then
      (if d.2.2 true m then (1:ℝ) else 0) else 0) else 0) -
      (if d.1 = x then (if d.2.1 = m then (if d.2.2 false m then 1 else 0)
        else 0) else 0))) = if d.1 = x then natural d else 0 := by
    by_cases e : d.1 = x
    · simp [e,Finset.sum_sub_distrib,natural,contrast]
    · simp [e]
  simp_rw [g]
  simp

theorem exactNatural (z : Data X M) :
    (∀ p, consistent z p → endpoint z false ≤ dot p natural ∧ dot p natural ≤ endpoint z true) ∧
    ∀ s, ∃ p, consistent z p ∧ dot p natural = endpoint z s := by
  constructor
  · intro p hp
    rw [decompose]
    constructor
    · exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun m _ =>
        sub_le_sub (bounds z p hp x true m).1 (bounds z p hp x false m).2
    · exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun m _ =>
        sub_le_sub (bounds z p hp x true m).2 (bounds z p hp x false m).1
  · intro s
    refine ⟨coupling z s,simultaneous z s,?_⟩
    rw [decompose]
    simp only [atEdge,endpoint]
end Mediation
namespace Mediation
open FiniteElimination
variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq M] [DecidableEq X]
lemma identified (z : Data X M) (p : Atom X M → ℝ) (hp : consistent z p) :
    dot p (randomDraw z.q) = substitute z := by
  have h (x : X) (m : M) (a : Bool) :
      z.weight x * z.y x a m = dot p (feature (.inr (.inr (x,a,m)))) := (hp.2 (.inr (.inr (x,a,m)))).symm
  unfold substitute
  simp_rw [h]
  simp only [dot,← Finset.sum_sub_distrib, Finset.mul_sum, randomDraw]
  conv_rhs =>
    enter [2,x]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_eq_single d.1]
  · cases h1 : d.2.2 true m <;> cases h0 : d.2.2 false m <;> simp [feature,contrast,h1,h0] <;> ring
  · intro x _ hx; simp [feature,Ne.symm hx]
  · simp

theorem formula (z : Data X M) :
    IsGreatest {r | ∃ p, consistent z p ∧ gap z p = r} (price z) := by
  have bound (p) (hp : consistent z p) : gap z p ≤ price z := by
    obtain ⟨l,u⟩ := (exactNatural z).1 p hp
    rw [gap,identified z p hp,abs_le]
    unfold price
    constructor
    · linarith [le_max_left (substitute z - endpoint z false) (endpoint z true - substitute z)]
    · linarith [le_max_right (substitute z - endpoint z false) (endpoint z true - substitute z)]
  constructor
  · obtain ⟨p,hp,e⟩ := (exactNatural z).2 false
    obtain ⟨q,hq,f⟩ := (exactNatural z).2 true
    rcases le_total (substitute z - endpoint z false) (endpoint z true - substitute z) with h|h
    · refine ⟨q,hq,le_antisymm (bound q hq) ?_⟩
      rw [gap,identified z q hq,f,price,max_eq_right h]
      exact le_abs_self _
    · refine ⟨p,hp,le_antisymm (bound p hp) ?_⟩
      rw [gap,identified z p hp,e,price,max_eq_left h,abs_sub_comm]
      exact le_abs_self _
  · rintro _ ⟨p,hp,rfl⟩
    exact bound p hp
end Mediation
theorem BR.solution : Boundless.Curated.CS_H_CI_0075.OpenProblem := by
  intro X M _ _ _ _ z
  refine ⟨Mediation.identified z, Mediation.exactNatural z, Mediation.formula z, ?_⟩
  intro ε _
  rw [← Mediation.cost z ε]
  exact ⟨fun h p hp he => h p ⟨hp,he⟩,fun h p hp => h p hp.1 hp.2⟩
#print axioms BR.solution
