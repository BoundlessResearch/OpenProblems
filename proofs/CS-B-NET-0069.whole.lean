import Boundless.Problems.Curated.RingAllToAllCodedComputingTightness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Boundless.Problems.Curated.RingAllToAllCodedComputingTightness Finset
namespace TwoReceivers
abbrev Node := Fin 6

-- Huang et al., arXiv:2507.00091v2, Remark 8.
theorem pick (P : Node → Finset Node) (load : (∑ k, (P k).card) ≤ 3 * 6) :
    ∃ i j : Node, i ≠ j ∧ 5 ≤ (P i)ᶜ.card + ((P i)ᶜ ∩ (P j)ᶜ).card := by
  let A (i f : Node) : ℕ := if f ∈ (P i)ᶜ then 1 else 0
  let r (f : Node) := ∑ i, A i f
  have row (i : Node) : ∑ f, A i f = (P i)ᶜ.card := by
    unfold A
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]; simp
  have common (i j : Node) :
      ∑ f, A i f * A j f = ((P i)ᶜ ∩ (P j)ᶜ).card := by
    rw [← filter_mem_eq_inter,card_filter]
    calc
      _ = ∑ f : Node, if f ∈ (P i)ᶜ then (if f ∈ (P j)ᶜ then 1 else 0) else 0 := by
        apply sum_congr rfl
        intro f _
        unfold A; split_ifs <;> simp
      _ = _ := by rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  have all : 18 ≤ ∑ i, (P i)ᶜ.card := by
    have eq : ∑ i, ((P i)ᶜ.card + (P i).card) = 36 := by
      have t (i : Node) : (P i)ᶜ.card + (P i).card = 6 := by
        rw [card_compl,Nat.sub_add_cancel (card_le_univ _),Fintype.card_fin]
      simp [t,Node]
    rw [sum_add_distrib] at eq
    omega
  have rr : ∑ f, r f = ∑ i, (P i)ᶜ.card := by
    unfold r
    rw [sum_comm]
    simp_rw [row]
  have sq : ∑ i, ∑ j, ((P i)ᶜ ∩ (P j)ᶜ).card = ∑ f, r f * r f := by
    simp_rw [← common]
    simp_rw [show ∀ i, (∑ j, ∑ f, A i f * A j f) = ∑ f, A i f * r f by
      intro i; rw [sum_comm]; simp [r,mul_sum]]
    rw [sum_comm]
    simp [r,sum_mul]
  have lo : 6 * (∑ i, (P i)ᶜ.card) ≤ (∑ f, r f * r f) + 54 := by
    have t (f : Node) : 6 * r f ≤ r f * r f + 9 := by
      have e : 6 * (r f : ℤ) ≤ r f * (r f : ℤ) + 9 := by nlinarith [sq_nonneg ((r f : ℤ)-3)]
      exact_mod_cast e
    have a := sum_le_sum (s := univ) (fun f _ => t f)
    rw [← mul_sum,rr,sum_add_distrib] at a
    simpa [Node] using a
  by_contra! no
  have hi (i : Node) : 6 * (P i)ᶜ.card + (∑ j, ((P i)ᶜ ∩ (P j)ᶜ).card) ≤
      20 + 2 * (P i)ᶜ.card := by
    have h (j : Node) : (P i)ᶜ.card + ((P i)ᶜ ∩ (P j)ᶜ).card + (if j=i then 4 else 0) ≤
        4 + (if j=i then 2 * (P i)ᶜ.card else 0) := by
      by_cases e : j = i
      · subst j; simp; omega
      · have z := no i j (Ne.symm e)
        simp [e]; omega
    have t := sum_le_sum (s := univ) (fun j _ => h j)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      sum_ite_eq',mem_univ,ite_true] at t
    omega
  have ub := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_add_distrib,← mul_sum,sq,sum_add_distrib,← mul_sum] at ub
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ub
  omega

variable {q B T : ℕ} (S : Scheme 6 3 2 q B T)
abbrev IV (q B : ℕ) := Node → Node → Fin B → Fin q
abbrev Log := (t : Fin T) → (k : Node) → Fin (S.msgLen t.val k) → Fin q

def record (x : IV q B) : Log S := fun t u => transcript S x t.val u

theorem recover (valid : IsValid S) {x y : IV q B} (e : record S x = record S y)
    (i : Node) (side : ∀ f ∈ S.placement i, x f = y f) (f : Node) (b : Fin B) :
    x f i b = y f i b := by
  have loc : (fun f (_ : f ∈ S.placement i) j b => x f j b) =
      (fun f (_ : f ∈ S.placement i) j b => y f j b) := by
    funext g hg
    exact side g hg
  have R := congrArg (fun a : Log S =>
    S.decode i (fun g _ j c => y g j c) (fun t u _ _ => a t u) f b) e
  have h := valid x i f b
  rw [loc] at h
  exact h.symm.trans (R.trans (valid y i f b))

abbrev Data (i j : Node) :=
  (↥((S.placement i)ᶜ) → Fin B → Fin q) ×
  (↥((S.placement i)ᶜ ∩ (S.placement j)ᶜ : Finset Node) → Fin B → Fin q)

def fill (i j : Node) (z : Data S i j) : IV q B := fun f k b =>
  if h : f ∈ (S.placement i)ᶜ then
    if k = i then z.1 ⟨f,h⟩ b
    else if g : f ∈ (S.placement j)ᶜ ∧ k = j then
      z.2 ⟨f,mem_inter.mpr ⟨h,g.1⟩⟩ b
    else ⟨0,by have := S.hq; omega⟩
  else ⟨0,by have := S.hq; omega⟩

theorem inj (valid : IsValid S) (i j : Node) (ne : i ≠ j) :
    Function.Injective (fun z : Data S i j => record S (fill S i j z)) := by
  intro x y e
  have si : ∀ f ∈ S.placement i, fill S i j x f = fill S i j y f := by
    intro f hf
    funext k b
    simp [fill,hf]
  have a : x.1 = y.1 := by
    funext f b
    have r := recover S valid e i si f.val b
    simpa only [fill,dite_eq_left f.property,ite_true] using r
  have sj : ∀ f ∈ S.placement j, fill S i j x f = fill S i j y f := by
    intro f hf
    funext k b
    simp [fill,hf,a]
  refine Prod.ext a ?_
  funext f b
  obtain ⟨p,r⟩ := mem_inter.mp f.property
  have z := recover S valid e j sj f.val b
  simpa only [fill,dite_eq_left p,ite_eq_right (Ne.symm ne),r,and_self,dite_true] using z

def length := ∑ t ∈ range T, ∑ k : Node, S.msgLen t k

theorem logCard : Fintype.card (Log S) = q ^ length S := by
  unfold Log length
  rw [Fintype.card_pi]
  simp only [Fintype.card_pi,Fintype.card_fin,prod_const,card_univ,prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun t => ∑ k : Node, S.msgLen t k)]

theorem bound (valid : IsValid S) : 5 * B ≤ length S := by
  obtain ⟨i,j,ne,c⟩ := pick S.placement S.compLoad
  have t := Fintype.card_le_of_injective _ (inj S valid i j ne)
  rw [logCard] at t
  unfold Data at t
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
    ← pow_add,← pow_mul] at t
  have w := (Nat.pow_le_pow_iff_right S.hq).mp t
  calc
    _ ≤ ((S.placement i)ᶜ.card + ((S.placement i)ᶜ ∩ (S.placement j)ᶜ).card) * B :=
      Nat.mul_le_mul_right B c
    _ ≤ _ := by rw [Nat.mul_comm,Nat.mul_add]; exact w

end TwoReceivers

theorem BR.solution : ¬ (Boundless.Problems.Curated.RingAllToAllCodedComputingTightness.Goal) := by
  intro all
  obtain ⟨q,B,T,S,hvalid,hcost⟩ :=
    all 6 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (1 / 24) (by norm_num)
  have lb : 5 * (B : ℝ) ≤ (TwoReceivers.length S : ℝ) := by
    exact_mod_cast TwoReceivers.bound S hvalid
  have b : (0 : ℝ) < B := by exact_mod_cast S.hB2
  change (TwoReceivers.length S : ℝ) / ((6 * B : ℕ) : ℝ) ≤ _ at hcost
  norm_num at hcost
  have hc := (div_le_iff₀ (show (0 : ℝ) < 6 * B by positivity)).mp hcost
  linarith
