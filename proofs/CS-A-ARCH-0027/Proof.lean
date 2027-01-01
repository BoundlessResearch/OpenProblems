import Mathlib.Analysis.Real.Sqrt
-- Reserve definitions copied from site/data/p/CS-A-ARCH-0027.json leanSources.
namespace BoundlessResearch.Round49.MultiDraft

open scoped BigOperators

/-- Exact finite rational probability distributions. -/
structure Distribution (v : Nat) where
  mass : Fin v → ℚ
  nonnegative : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

abbrev Draft (v n : Nat) := Fin n → Fin v

def draftMass {v n : Nat} (q : Fin n → Distribution v) (x : Draft v n) : ℚ :=
  ∏ j, (q j).mass (x j)

/-- A verifier's joint law: draft tuple and its returned token. -/
def Lossless {v n : Nat} (p : Distribution v) (q : Fin n → Distribution v)
    (C : Draft v n → Fin v → ℚ) : Prop :=
  (∀ x a, 0 ≤ C x a) ∧
  (∀ x, ∑ a, C x a = draftMass q x) ∧
  (∀ a, ∑ x, C x a = p.mass a)

def acceptance {v n : Nat} (C : Draft v n → Fin v → ℚ) : ℚ :=
  ∑ x, ∑ a, if (∃ j, x j = a) then C x a else 0

/-- Concrete optimization contract, not an algorithm or an open existence claim. -/
def NearOptimalVerifier {v n : Nat} (p : Distribution v)
    (q : Fin n → Distribution v) (epsilon : ℚ)
    (C : Draft v n → Fin v → ℚ) : Prop :=
  0 ≤ epsilon ∧ Lossless p q C ∧
    ∀ D : Draft v n → Fin v → ℚ,
      Lossless p q D → acceptance D ≤ acceptance C + epsilon

/-- The remaining general heterogeneous-draft regime singled out by the source. -/
def HeterogeneousRegime {v n : Nat} (q : Fin n → Distribution v) : Prop :=
  3 ≤ n ∧ ∃ i j a, (q i).mass a ≠ (q j).mass a

-- Bin Huang (@benny108), assisted by OpenAI Codex.
open Finset
variable {Ω : Type} [Fintype Ω] {m v n : ℕ}
variable (w : Ω → ℚ) (X : Ω → Fin m → Draft v n)
  (Y : Ω → Fin m → Fin v) (σ : Ω → Equiv.Perm (Fin m))

def slotLaw (x : Draft v n) (a : Fin v) : ℚ :=
  ∑ b, ∑ i, if X b i = x ∧ Y b (σ b i) = a then w b else 0

theorem slotLossless (p : Distribution v) (q : Fin n → Distribution v)
    (hw : ∀ b, 0 ≤ w b)
    (hx : ∀ x, (∑ b, ∑ i, if X b i = x then w b else 0) = draftMass q x)
    (hy : ∀ a, (∑ b, ∑ i, if Y b i = a then w b else 0) = p.mass a) :
    Lossless p q (slotLaw w X Y σ) := by
  refine ⟨fun x a => sum_nonneg fun b _ => sum_nonneg fun i _ => ?_, ?_, ?_⟩
  · split
    · exact hw b
    · exact le_rfl
  · intro x
    unfold slotLaw
    rw [sum_comm, ← hx x]
    apply sum_congr rfl
    intro b _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases h : X b i = x <;> simp [h]
  · intro a
    unfold slotLaw
    rw [sum_comm, ← hy a]
    apply sum_congr rfl
    intro b _
    rw [sum_comm, ← Equiv.sum_comp (σ b) (fun i => if Y b i = a then w b else 0)]
    apply sum_congr rfl
    intro i _
    by_cases h : Y b (σ b i) = a <;> simp [h]

theorem slotAcceptance :
    acceptance (slotLaw w X Y σ) =
      ∑ b, ∑ i, if (∃ j, X b i j = Y b (σ b i)) then w b else 0 := by
  unfold acceptance slotLaw
  have push (P : Prop) [Decidable P] {α : Type} [Fintype α] (g : α → ℚ) :
      (if P then ∑ t, g t else 0) = ∑ t, if P then g t else 0 := by
    by_cases h : P <;> simp [h]
  simp_rw [push]
  have swap {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      (f : A → B → C → D → ℚ) :
      (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
    let g : A × B → C × D → ℚ := fun x y => f x.1 x.2 y.1 y.2
    simpa only [Fintype.sum_prod_type,g] using
      (sum_comm (s := univ) (t := univ) (f := g))
  rw [swap]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (X b i)]
  · rw [sum_eq_single (Y b (σ b i))]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  · intro x _ hx; simp [Ne.symm hx]
  · simp
end BoundlessResearch.Round49.MultiDraft

namespace Auction
open Finset
variable {m : ℕ}
theorem compare (L : ℚ) (reward : Fin m → Fin m → ℚ)
    (u price : Fin m → ℚ) (chosen alternative : Equiv.Perm (Fin m))
    (cover : ∀ i j, L * reward i j ≤ u i + price j)
    (tight : ∀ i, u i + price (chosen i) ≤ (L+1)*reward i (chosen i)) :
    L * (∑ i, reward i (alternative i)) ≤ (L+1) * ∑ i, reward i (chosen i) := by
  rw [mul_sum,mul_sum]
  calc
    _ ≤ ∑ i, (u i + price (alternative i)) := sum_le_sum fun i _ => cover i _
    _ = ∑ i, (u i + price (chosen i)) := by
      rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp alternative price,
        Equiv.sum_comp chosen price]
    _ ≤ _ := sum_le_sum fun i _ => tight i
end Auction

namespace Auction
open Finset
variable {Ω : Type} [Fintype Ω] {v : ℕ}

theorem centered (t x p : ℚ) (ht : 0 < t) (hp : 0 ≤ p) (hq : p ≤ 1) :
    x*p ≤ x/2 + t*x^2 + 1/(16*t) := by
  have h := sq_nonneg (4*t*x - (2*p-1))
  have k := mul_nonneg hp (sub_nonneg.mpr hq)
  field_simp
  nlinarith

theorem batchBound (w a b : Ω → ℚ) (d price : Ω → Fin v → ℚ)
    (t δ S : ℚ) (ht : 0 < t)
    (hw : ∀ r, 0 ≤ w r) (hn : ∑ r, w r = 1)
    (hp : ∀ r j, 0 ≤ price r j ∧ price r j ≤ 1)
    (hz : ∀ r, ∑ j, d r j = 0)
    (hs : ∑ r, w r * (∑ j, (d r j)^2) ≤ S)
    (h : ∀ r, a r ≤ b r + δ + ∑ j, d r j * price r j) :
    ∑ r, w r * a r ≤ (∑ r, w r * b r) + δ + t*S + v*(1/(16*t)) := by
  have row (r : Ω) : a r ≤ b r + δ + t*(∑ j, (d r j)^2) + v*(1/(16*t)) := by
    have c := sum_le_sum (s := univ) fun j _ =>
      centered t (d r j) (price r j) ht (hp r j).1 (hp r j).2
    rw [sum_add_distrib,sum_add_distrib,← mul_sum] at c
    have half : ∑ j, d r j / 2 = 0 := by simp_rw [div_eq_mul_inv]; rw [← sum_mul,hz,zero_mul]
    rw [half] at c
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at c
    linarith [h r]
  have u := sum_le_sum (s := univ) fun r _ => mul_le_mul_of_nonneg_left (row r) (hw r)
  simp only [mul_add,sum_add_distrib] at u
  simp_rw [mul_left_comm (w _) t, ← mul_sum] at u
  rw [← sum_mul,← sum_mul,hn] at u
  linarith [mul_le_mul_of_nonneg_left hs ht.le]
end Auction

namespace Auction
open Finset
variable {Ω : Type} [Fintype Ω] {v m : ℕ}

theorem variance (w : Ω → ℚ) (z : Ω → Fin m → Fin v → ℚ) (p : Fin v → ℚ)
    (cross : ∀ i k j, i ≠ k → ∑ r, w r * (z r i j * z r k j) = 0)
    (diag : ∀ i j, ∑ r, w r * (z r i j * z r i j) = 2*p j*(1-p j)) :
    ∑ r, w r * (∑ j, ((∑ i, z r i j)/(m:ℚ))^2) =
      (m:ℚ) * (∑ j, 2*p j*(1-p j)) / (m:ℚ)^2 := by
  have col (j : Fin v) :
      ∑ r, w r * (∑ i, z r i j)^2 = (m:ℚ)*(2*p j*(1-p j)) := by
    simp_rw [sq,sum_mul,mul_sum]
    rw [sum_comm]
    conv => rhs; rw [← Fintype.card_fin m,← card_univ,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i _
    rw [sum_comm,sum_eq_single i]
    · exact diag i j
    · intro k _ h; exact cross i k j (Ne.symm h)
    · simp
  simp_rw [mul_sum,div_pow,← mul_div_assoc]
  rw [sum_comm]
  simp_rw [div_eq_mul_inv,← sum_mul,col]
end Auction

namespace Auction
open Finset
variable {v m : ℕ}
def freq (Y : Fin m → Fin v) (j : Fin v) : ℚ :=
  (∑ i, if Y i = j then (1:ℚ) else 0) / (m:ℚ)

theorem cost (Y : Fin m → Fin v) (P : Fin v → ℚ) :
    ∑ j, freq Y j * P j = (∑ i, P (Y i))/(m:ℚ) := by
  unfold freq
  simp_rw [div_mul_eq_mul_div,sum_mul,div_eq_mul_inv]
  rw [← sum_mul,sum_comm]
  simp

theorem priceGap (hm : 0 < m) (A B : Fin m → Fin v) (σ : Equiv.Perm (Fin m))
    (P : Fin v → ℚ) (u a b : Fin m → ℚ) (δ : ℚ)
    (cover : ∀ i, a i ≤ u i + P (A i))
    (tight : ∀ i, u i + P (B (σ i)) ≤ b i + δ) :
    (∑ i, a i)/(m:ℚ) ≤ (∑ i, b i)/(m:ℚ) + δ +
      ∑ j, (freq A j - freq B j) * P j := by
  have h := sum_le_sum (s := univ) fun i _ => cover i
  have g := sum_le_sum (s := univ) fun i _ => tight i
  rw [sum_add_distrib] at h
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ (fun i => P (B i))] at g
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at g
  simp_rw [sub_mul,sum_sub_distrib,cost]
  field_simp
  linarith
end Auction

namespace Auction
open Finset BoundlessResearch.Round49.MultiDraft
variable {Ω : Type} [Fintype Ω] {v m n : ℕ}
def hit (x : Draft v n) (a : Fin v) : ℚ := if ∃ j, x j = a then 1 else 0

theorem population (hm : 0 < m) (w : Ω → ℚ) (X : Ω → Fin m → Draft v n)
    (A B : Ω → Fin m → Fin v) (σ : Ω → Equiv.Perm (Fin m))
    (P : Ω → Fin v → ℚ) (u : Ω → Fin m → ℚ) (p : Distribution v)
    (t δ : ℚ) (ht : 0 < t) (hw : ∀ r, 0 ≤ w r) (hn : ∑ r, w r = 1)
    (hp : ∀ r j, 0 ≤ P r j ∧ P r j ≤ 1)
    (cover : ∀ r i j, hit (X r i) j ≤ u r i + P r j)
    (tight : ∀ r i, u r i + P r (B r (σ r i)) ≤ hit (X r i) (B r (σ r i)) + δ)
    (z : Ω → Fin m → Fin v → ℚ)
    (hz : ∀ r i j, z r i j = (if A r i = j then 1 else 0) - (if B r i = j then 1 else 0))
    (cross : ∀ i k j, i ≠ k → ∑ r, w r * (z r i j * z r k j) = 0)
    (diag : ∀ i j, ∑ r, w r * (z r i j * z r i j) = 2*p.mass j*(1-p.mass j)) :
    ∑ r, w r * ((∑ i, hit (X r i) (A r i))/(m:ℚ)) ≤
      (∑ r, w r * ((∑ i, hit (X r i) (B r (σ r i)))/(m:ℚ))) + δ +
      t*((m:ℚ)*(∑ j, 2*p.mass j*(1-p.mass j))/(m:ℚ)^2) + v*(1/(16*t)) := by
  let d := fun r j => freq (A r) j - freq (B r) j
  have eq (r : Ω) (j : Fin v) : d r j = (∑ i, z r i j)/(m:ℚ) := by
    simp_rw [d,freq,hz,sum_sub_distrib,sub_div]
  have zero (r : Ω) : ∑ j, d r j = 0 := by
    have one (Y : Fin m → Fin v) : ∑ j, freq Y j = (m:ℚ)/m := by
      simpa using cost Y (fun _ => 1)
    simp only [d,sum_sub_distrib,one,sub_self]
  refine batchBound w _ _ d P t δ _ ht hw hn hp zero ?_ ?_
  · simp_rw [eq]
    exact (variance w z p.mass cross diag).le
  · intro r
    exact priceGap hm (A r) (B r) (σ r) (P r) (u r) _ _ δ
      (fun i => cover r i (A r i)) (tight r)
end Auction

namespace Auction
open Finset BoundlessResearch.Round49.MultiDraft
variable {R : Type} [Fintype R] {m v : ℕ}

def iid (w : R → ℚ) (r : Fin m → R) := ∏ i, w (r i)

theorem factor (w : R → ℚ) (f : Fin m → R → ℚ) :
    ∑ r : Fin m → R, iid w r * ∏ i, f i (r i) =
      ∏ i, ∑ a, w a * f i a := by
  rw [Fintype.prod_sum (κ := fun _ : Fin m => R)]
  simp [iid,prod_mul_distrib]

theorem singleMean (w g : R → ℚ) (hw : ∑ a, w a = 1) (i : Fin m) :
    ∑ r : Fin m → R, iid w r * g (r i) = ∑ a, w a * g a := by
  have h := factor w (fun l : Fin m => fun a => if i = l then g a else 1)
  simp only [prod_ite_eq,mem_univ,ite_true] at h
  rw [h,prod_eq_single i]
  · simp
  · intro l _ hl; simp [Ne.symm hl,hw]
  · simp

theorem zeroCross (w g : R → ℚ) (hg : ∑ a, w a * g a = 0)
    (i k : Fin m) (hik : i ≠ k) :
    ∑ r : Fin m → R, iid w r * (g (r i) * g (r k)) = 0 := by
  have h := factor w (fun l : Fin m => fun a =>
    (if i = l then g a else 1) * (if k = l then g a else 1))
  simp only [prod_mul_distrib,prod_ite_eq,mem_univ,ite_true] at h
  rw [h]
  apply prod_eq_zero (mem_univ i)
  simp [hik.symm,hg]

def pairWeight (w : R → ℚ) (p : Distribution v) (x : R × Fin v) :=
  w x.1 * p.mass x.2

def diff (A : R → Fin v) (j : Fin v) (x : R × Fin v) : ℚ :=
  (if A x.1 = j then 1 else 0) - (if x.2 = j then 1 else 0)

omit [Fintype R] in
theorem first (w : R → ℚ) (p : Distribution v) (A : R → Fin v) (j : Fin v) (a : R) : ∑ b, pairWeight w p (a,b) * diff A j (a,b) =
      (if A a = j then w a else 0) - w a * p.mass j := by
    simp only [pairWeight,diff,mul_sub,sum_sub_distrib]
    by_cases e : A a = j <;> simp [e,mul_ite,← mul_sum,p.total]
omit [Fintype R] in
theorem second (w : R → ℚ) (p : Distribution v) (A : R → Fin v) (j : Fin v) (a : R) : ∑ b, pairWeight w p (a,b) * (diff A j (a,b)*diff A j (a,b)) =
      (if A a = j then w a else 0)*(1-2*p.mass j) + w a * p.mass j := by
    by_cases e : A a = j
    · have eq (b : Fin v) : diff A j (a,b)*diff A j (a,b) =
          1 - (if j = b then (1:ℚ) else 0) := by
        by_cases h : j = b <;> simp [diff,e,h,Ne.symm]
      simp_rw [eq,pairWeight,mul_sub,sum_sub_distrib]
      simp [e,mul_ite,← mul_sum,p.total]
      ring
    · simp [diff,e,pairWeight,mul_ite]
theorem moments (w : R → ℚ) (p : Distribution v) (A : R → Fin v)
    (hw : ∑ a, w a = 1) (ha : ∀ j, ∑ a, (if A a = j then w a else 0) = p.mass j)
    (j : Fin v) :
    (∑ x, pairWeight w p x * diff A j x = 0) ∧
    (∑ x, pairWeight w p x * (diff A j x * diff A j x) = 2*p.mass j*(1-p.mass j)) := by
  constructor
  · rw [Fintype.sum_prod_type]
    simp_rw [first,sum_sub_distrib,← sum_mul,hw,ha];ring
  · rw [Fintype.sum_prod_type]
    simp_rw [second,sum_add_distrib,← sum_mul,hw,ha];ring
end Auction

namespace Auction
open Finset BoundlessResearch.Round49.MultiDraft
variable {R : Type} [Fintype R] {m v n : ℕ}

theorem sampledBound (hm : 0 < m) (w : R → ℚ) (p : Distribution v)
    (X : R → Draft v n) (A : R → Fin v)
    (hw : ∀ a, 0 ≤ w a) (hn : ∑ a, w a = 1)
    (ha : ∀ j, ∑ a, (if A a = j then w a else 0) = p.mass j)
    (σ : (Fin m → R × Fin v) → Equiv.Perm (Fin m))
    (P : (Fin m → R × Fin v) → Fin v → ℚ)
    (u : (Fin m → R × Fin v) → Fin m → ℚ)
    (t δ : ℚ) (ht : 0 < t)
    (hp : ∀ r j, 0 ≤ P r j ∧ P r j ≤ 1)
    (cover : ∀ r i j, hit (X (r i).1) j ≤ u r i + P r j)
    (tight : ∀ r i, u r i + P r (r (σ r i)).2 ≤ hit (X (r i).1) (r (σ r i)).2 + δ) :
    ∑ a, w a * hit (X a) (A a) ≤
      (∑ r, iid (pairWeight w p) r *
        ((∑ i, hit (X (r i).1) (r (σ r i)).2)/(m:ℚ))) + δ +
      t*((m:ℚ)*(∑ j, 2*p.mass j*(1-p.mass j))/(m:ℚ)^2) + v*(1/(16*t)) := by
  have total : ∑ x, pairWeight w p x = 1 := by
    simp [Fintype.sum_prod_type,pairWeight,← mul_sum,p.total,hn]
  have norm : ∑ r : Fin m → R × Fin v, iid (pairWeight w p) r = 1 := by
    unfold iid
    rw [← Fintype.prod_sum (κ := fun _ : Fin m => R × Fin v)
      (fun _ => pairWeight w p)]
    simp [total]
  have mean (i : Fin m) :
      ∑ r : Fin m → R × Fin v, iid (pairWeight w p) r * hit (X (r i).1) (A (r i).1) =
        ∑ a, w a * hit (X a) (A a) := by
    rw [singleMean _ (fun x => hit (X x.1) (A x.1)) total i,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    simp only [pairWeight,← sum_mul,← mul_sum,p.total,mul_one]
  have h := population hm (iid (pairWeight w p)) (fun r i => X (r i).1)
    (fun r i => A (r i).1) (fun r i => (r i).2) σ P u p t δ ht
    (fun r => prod_nonneg fun i _ => mul_nonneg (hw (r i).1) (p.nonnegative (r i).2))
    norm hp cover tight (fun r i j => diff A j (r i)) (fun _ _ _ => rfl)
    (fun i k j hik => zeroCross _ _ (moments w p A hn ha j).1 i k hik)
    (fun i j => (singleMean _ (fun x => diff A j x * diff A j x) total i).trans
      (moments w p A hn ha j).2)
  apply le_trans _ h
  simp_rw [← mul_div_assoc,mul_sum,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  simp_rw [mean]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by field_simp)
end Auction

namespace Auction
open Finset
variable {R S : Type} [Fintype R] [Fintype S] {m : ℕ}

theorem forget [DecidableEq S] (w : R → ℚ) (π : R → S) (p : S → ℚ)
    (marg : ∀ y, ∑ x, (if π x = y then w x else 0) = p y)
    (g : (Fin m → S) → ℚ) :
    ∑ r : Fin m → R, iid w r * g (π ∘ r) = ∑ y, iid p y * g y := by
  classical
  have h (y : Fin m → S) : iid p y =
      ∑ r : Fin m → R, if π ∘ r = y then iid w r else 0 := by
    unfold iid
    simp_rw [← marg]
    rw [Fintype.prod_sum (κ := fun _ : Fin m => R)]
    apply sum_congr rfl
    intro r _
    split
    · rename_i e
      subst y
      simp
    · rename_i e
      obtain ⟨i,hi⟩ := Function.ne_iff.mp e
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp_rw [h,sum_mul]
  rw [sum_comm]
  simp [ite_mul]
end Auction

namespace Auction
open Finset BoundlessResearch.Round49.MultiDraft
variable {m v n : ℕ}
abbrev Batch (m v n : ℕ) := Fin m → Draft v n × Fin v

theorem slotMean {R S : Type} [Fintype R] [DecidableEq S]
    (hm : 0 < m) (w : R → ℚ) (hw : ∑ r, w r = 1) (f : R → S) (s : S) :
    (∑ r : Fin m → R, ∑ i, if f (r i) = s then iid w r / (m:ℚ) else 0) =
      ∑ a, if f a = s then w a else 0 := by
  have h (i : Fin m) :
      (∑ r : Fin m → R, if f (r i) = s then iid w r / (m:ℚ) else 0) =
        (∑ a, if f a = s then w a else 0) / (m:ℚ) := by
    have e := singleMean w (fun a => if f a = s then 1 else 0) hw i
    simpa [mul_ite,div_eq_mul_inv,ite_mul,sum_mul] using
      congrArg (fun x => x / (m:ℚ)) e
  rw [sum_comm]
  simp_rw [h]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

def law (p : Distribution v) (q : Fin n → Distribution v)
    (σ : Batch m v n → Equiv.Perm (Fin m)) :=
  slotLaw (fun r => iid (pairWeight (draftMass q) p) r / (m:ℚ))
    (fun r i => (r i).1) (fun r i => (r i).2) σ

theorem exactLaw (hm : 0 < m) (p : Distribution v) (q : Fin n → Distribution v)
    (σ : Batch m v n → Equiv.Perm (Fin m)) : Lossless p q (law p q σ) := by
  have d : ∑ x, draftMass q x = 1 := by
    unfold draftMass
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin v) (fun i => (q i).mass)]
    simp [Distribution.total]
  have norm : ∑ r, pairWeight (draftMass q) p r = 1 := by
    simp [Fintype.sum_prod_type,pairWeight,← mul_sum,p.total,d]
  apply slotLossless
  · intro r
    exact div_nonneg (prod_nonneg fun i _ =>
      mul_nonneg (prod_nonneg fun j _ => (q j).nonnegative _) (p.nonnegative _))
      (Nat.cast_nonneg _)
  · intro x
    rw [slotMean hm _ norm Prod.fst x]
    simp [Fintype.sum_prod_type,pairWeight,← mul_sum,p.total]
  · intro a
    rw [slotMean hm _ norm Prod.snd a]
    simp [Fintype.sum_prod_type,pairWeight,← sum_mul,d]

def score (σ : Batch m v n → Equiv.Perm (Fin m)) (r : Batch m v n) :=
  (∑ i, hit (r i).1 (r (σ r i)).2) / (m:ℚ)

theorem scoreLaw (p : Distribution v) (q : Fin n → Distribution v)
    (σ : Batch m v n → Equiv.Perm (Fin m)) :
    acceptance (law p q σ) = ∑ r, iid (pairWeight (draftMass q) p) r * score σ r := by
  unfold law score
  rw [slotAcceptance]
  apply sum_congr rfl
  intro r _
  rw [← mul_div_assoc,mul_sum,div_eq_mul_inv,div_eq_mul_inv,sum_mul]
  simp [hit,mul_ite,ite_mul]
end Auction

namespace Auction
open Finset BoundlessResearch.Round49.MultiDraft
variable {m v n : ℕ}
theorem certified (hm : 0 < m) (p : Distribution v) (q : Fin n → Distribution v)
    (σ : Batch m v n → Equiv.Perm (Fin m))
    (P : Batch m v n → Fin v → ℚ) (u : Batch m v n → Fin m → ℚ)
    (t δ ε : ℚ) (ht : 0 < t) (he : 0 ≤ ε)
    (budget : δ + t*((m:ℚ)*(∑ j, 2*p.mass j*(1-p.mass j))/(m:ℚ)^2) +
      v*(1/(16*t)) ≤ ε)
    (hp : ∀ r j, 0 ≤ P r j ∧ P r j ≤ 1)
    (cover : ∀ r i j, hit (r i).1 j ≤ u r i + P r j)
    (tight : ∀ r i, u r i + P r (r (σ r i)).2 ≤ hit (r i).1 (r (σ r i)).2 + δ) :
    NearOptimalVerifier p q ε (law p q σ) := by
  refine ⟨he,exactLaw hm p q σ,?_⟩
  intro D hD
  let w : Draft v n × Fin v → ℚ := fun x => D x.1 x.2
  let π : (Draft v n × Fin v) × Fin v → Draft v n × Fin v :=
    fun x => (x.1.1,x.2)
  have hn : ∑ x, w x = 1 := by
    rw [Fintype.sum_prod_type]
    unfold w
    rw [sum_comm]
    simp_rw [hD.2.2,p.total]
  have ha (j : Fin v) : ∑ a, (if a.2 = j then w a else 0) = p.mass j := by
    simp [Fintype.sum_prod_type,w,hD.2.2]
  have proj (y : Draft v n × Fin v) :
      ∑ x, (if π x = y then pairWeight w p x else 0) =
        pairWeight (draftMass q) p y := by
    rcases y with ⟨x,b⟩
    simp [Fintype.sum_prod_type,π,pairWeight,w,ite_and,← sum_mul,hD.2.1]
  have e := forget (pairWeight w p) π _ proj (score σ)
  have h := sampledBound hm w p Prod.fst Prod.snd (fun a => hD.1 _ _) hn ha
    (fun r => σ (π ∘ r)) (fun r => P (π ∘ r)) (fun r => u (π ∘ r)) t δ ht
    (fun r => hp _) (fun r => cover _) (fun r => tight _)
  have lhs : acceptance D = ∑ a, w a * hit a.1 a.2 := by
    simp [acceptance,Fintype.sum_prod_type,w,hit,mul_ite]
  rw [lhs,scoreLaw,← e]
  apply h.trans
  simp only [score,Function.comp_apply,π]
  linarith
end Auction

namespace Auction
open Finset BoundlessResearch.Round49.MultiDraft
variable {m v n : ℕ}
theorem verifier (p : Distribution v) (q : Fin n → Distribution v)
    (σ : Batch m v n → Equiv.Perm (Fin m))
    (P : Batch m v n → Fin v → ℚ) (u : Batch m v n → Fin m → ℚ)
    (L : ℕ) (ε : ℚ) (he : 0 < ε)
    (size : 2*(v:ℚ) ≤ m*ε^2) (levels : 2 ≤ L*ε)
    (hp : ∀ r j, 0 ≤ P r j ∧ P r j ≤ 1)
    (cover : ∀ r i j, hit (r i).1 j ≤ u r i + P r j)
    (tight : ∀ r i, u r i + P r (r (σ r i)).2 ≤ hit (r i).1 (r (σ r i)).2 + 1/L) :
    NearOptimalVerifier p q ε (law p q σ) := by
  have hv : 0 < v := by
    by_contra! bad
    have : IsEmpty (Fin v) := ⟨fun i => (Nat.not_lt_of_ge (bad.trans (Nat.zero_le i.val))) i.isLt⟩
    have := p.total
    simp at this
  have hm : 0 < m := by
    by_contra! bad
    have h : 0 < (v:ℚ) := by positivity
    rw [show m = 0 by omega] at size
    push_cast at size
    linarith
  have hl : 0 < L := by
    by_contra! bad
    rw [show L = 0 by omega] at levels
    norm_num at levels
  let t : ℚ := v/(4*ε)
  have ht : 0 < t := by unfold t; positivity
  refine certified hm p q σ P u t (1/L) ε ht he.le ?_ hp cover tight
  have h1 : (1:ℚ)/L ≤ ε/2 := by field_simp; linarith
  have h2 : (∑ j, 2*p.mass j*(1-p.mass j)) ≤ 2 := by
    calc
      _ ≤ ∑ j, 2*p.mass j := sum_le_sum fun j _ => by nlinarith [sq_nonneg (p.mass j)]
      _ = 2 := by rw [← mul_sum,p.total,mul_one]
  have h3 : (v:ℚ)*(1/(16*t)) = ε/4 := by unfold t; field_simp; ring
  have h4 : t*((m:ℚ)*(∑ j, 2*p.mass j*(1-p.mass j))/(m:ℚ)^2) ≤ ε/4 := by
    unfold t
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℚ) v)]
  linarith
end Auction

namespace Auction
open Finset
variable {m v n : ℕ}
def edge (r : Batch m v n) (i j : Fin m) := ∃ k, (r i).1 k = (r j).2

def Good (r : Batch m v n) (L : ℕ) (s : Equiv.Perm (Fin m)) (c : Fin m → ℕ) :=
  (∀ j, c j ≤ L) ∧ ∀ i, 0 < c (s i) →
    edge r i (s i) ∧ ∀ j, edge r i j → c (s i) ≤ c j + 1

def Stop (r : Batch m v n) (L : ℕ) (s : Equiv.Perm (Fin m)) (c : Fin m → ℕ) :=
  ∀ i, c (s i) = 0 → ∀ j, edge r i j → L ≤ c j

def bid (s : Equiv.Perm (Fin m)) (i j : Fin m) :=
  s.trans (Equiv.swap (s i) j)

def inc (c : Fin m → ℕ) (j l : Fin m) := c l + if l = j then 1 else 0

theorem step {r : Batch m v n} {L : ℕ} {s : Equiv.Perm (Fin m)} {c : Fin m → ℕ}
    (h : Good r L s c) (i j : Fin m) (free : c (s i) = 0) (cheap : c j < L)
    (ok : edge r i j) (best : ∀ l, edge r i l → c j ≤ c l) :
    Good r L (bid s i j) (inc c j) := by
  constructor
  · intro l
    have := h.1 l
    unfold inc
    split <;> grind
  intro a
  simp only [bid,Equiv.trans_apply]
  by_cases e : a = i
  · subst a
    rw [Equiv.swap_apply_left]
    intro _
    refine ⟨ok,fun l hl => ?_⟩
    have := best l hl
    unfold inc
    rw [ite_eq_left rfl]
    omega
  by_cases f : s a = j
  · rw [f,Equiv.swap_apply_right]
    have ne : s i ≠ j := fun g => e (s.injective (f.trans g.symm))
    simp [inc,free,ne]
  rw [Equiv.swap_apply_of_ne_of_ne (s.injective.ne e) f]
  have same : inc c j (s a) = c (s a) := by simp [inc,f]
  rw [same]
  intro ha
  obtain ⟨he,hh⟩ := h.2 a ha
  refine ⟨he,fun l hl => ?_⟩
  have := hh l hl
  unfold inc
  omega

inductive Run (r : Batch m v n) (L : ℕ) :
    ℕ → Equiv.Perm (Fin m) → (Fin m → ℕ) → Prop where
  | start : Run r L 0 (Equiv.refl _) (fun _ => 0)
  | next {d s c} (prev : Run r L d s c) (i j : Fin m)
      (free : c (s i) = 0) (cheap : c j < L) (ok : edge r i j)
      (best : ∀ l, edge r i l → c j ≤ c l) :
      Run r L (d+1) (bid s i j) (inc c j)

theorem invariant {r : Batch m v n} {L d : ℕ} {s : Equiv.Perm (Fin m)} {c : Fin m → ℕ}
    (h : Run r L d s c) : Good r L s c ∧ ∑ j, c j = d ∧ d ≤ m*L := by
  have aux : Good r L s c ∧ ∑ j, c j = d := by
    induction h with
    | start => simp [Good]
    | next prev i j free cheap ok best ih =>
      exact ⟨step ih.1 i j free cheap ok best,by simp [inc,sum_add_distrib,ih.2]⟩
  refine ⟨aux.1,aux.2,?_⟩
  rw [← aux.2]
  simpa using sum_le_sum (s := univ) (fun j _ => aux.1.1 j)

theorem finish (r : Batch m v n) (L : ℕ) :
    ∃ d s c, Run r L d s c ∧ Stop r L s c := by
  classical
  let T := (range (m*L+1)).filter fun d => ∃ s c, Run r L d s c
  have h0 : 0 ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),_,_,Run.start⟩
  obtain ⟨d,hd,maxd⟩ := exists_max_image T id ⟨0,h0⟩
  obtain ⟨s,c,h⟩ := (mem_filter.mp hd).2
  refine ⟨d,s,c,h,?_⟩
  intro i free j ok
  by_contra! cheap
  let E := univ.filter (edge r i)
  obtain ⟨l,hl,best⟩ := exists_min_image E c ⟨j,by simp [E,ok]⟩
  have low := (best j (by simp [E,ok])).trans_lt cheap
  have g := Run.next h i l free low (mem_filter.mp hl).2
    (fun t ht => best t (by simp [E,ht]))
  have le := (invariant g).2.2
  have bad : d+1 ≤ d := maxd _ (mem_filter.mpr ⟨mem_range.mpr (by omega),_,_,g⟩)
  omega
end Auction

namespace Auction
open Finset BoundlessResearch.Round49.MultiDraft
variable {m v n : ℕ}
theorem minimum (c : Fin m → ℕ) (L : ℕ) (E : Fin m → Prop) :
    ∃ b, b ≤ L ∧ (∀ j, E j → b ≤ c j) ∧ (b = L ∨ ∃ j, E j ∧ b = c j) := by
  classical
  by_cases e : ∃ j, E j ∧ c j < L
  · obtain ⟨j,hj,lt⟩ := e
    obtain ⟨k,hk,best⟩ := exists_min_image (univ.filter E) c ⟨j,by simp [hj]⟩
    exact ⟨c k,(best j (by simp [hj])).trans lt.le,
      fun x hx => best x (by simp [hx]),Or.inr ⟨k,(mem_filter.mp hk).2,rfl⟩⟩
  exact ⟨L,le_rfl,fun j hj => not_lt.mp (fun h => e ⟨j,hj,h⟩),Or.inl rfl⟩

theorem prices {r : Batch m v n} {L : ℕ} {s : Equiv.Perm (Fin m)} {c : Fin m → ℕ}
    (hl : 0 < L) (h : Good r L s c) (stop : Stop r L s c) :
    ∃ (P : Fin v → ℚ) (u : Fin m → ℚ),
      (∀ j, 0 ≤ P j ∧ P j ≤ 1) ∧
      (∀ i j, hit (r i).1 j ≤ u i + P j) ∧
      (∀ i, u i + P (r (s i)).2 ≤ hit (r i).1 (r (s i)).2 + 1/L) := by
  choose p hp lo atp using fun a : Fin v => minimum c L (fun j => (r j).2 = a)
  choose b hb low atb using fun i => minimum c L (edge r i)
  have pos : (0:ℚ) < L := by positivity
  have le (x : ℕ) (hx : x ≤ L) : (x:ℚ)/L ≤ 1 := by
    rw [div_le_iff₀ pos,one_mul];exact_mod_cast hx
  refine ⟨fun a => p a / (L:ℚ),fun i => 1 - b i / (L:ℚ),
    fun j => ⟨by positivity,le _ (hp j)⟩,?_,?_⟩
  · intro i a
    unfold hit
    split
    · rename_i e
      have g : b i ≤ p a := by
        rcases atp a with t|⟨j,hj,t⟩
        · rw [t];exact hb i
        rw [t]
        apply low i j
        unfold edge
        rwa [hj]
      have g' : (b i:ℚ)/L ≤ (p a:ℚ)/L :=
        div_le_div_of_nonneg_right (by exact_mod_cast g) pos.le
      linarith
    · exact add_nonneg (sub_nonneg.mpr (le _ (hb i))) (by positivity)
  intro i
  dsimp only
  have pc := lo (r (s i)).2 (s i) rfl
  by_cases z : c (s i) = 0
  · have eq : b i = L := by
      rcases atb i with e|⟨j,hj,e⟩
      · exact e
      exact le_antisymm (hb i) (e.symm ▸ stop i z j hj)
    have pp : p (r (s i)).2 = 0 := by omega
    rw [eq,pp,Nat.cast_zero,zero_div,div_self pos.ne']
    unfold hit
    split <;> simp; positivity
  have g := h.2 i (by omega)
  have rel : p (r (s i)).2 ≤ b i + 1 := by
    rcases atb i with e|⟨j,hj,e⟩
    · rw [e];exact (hp _).trans (by omega)
    rw [e];exact pc.trans (g.2 j hj)
  have rr : (p (r (s i)).2:ℚ) ≤ b i + 1 := by exact_mod_cast rel
  unfold hit
  unfold edge at g
  rw [ite_eq_left g.1]
  field_simp
  linarith
end Auction

namespace Auction
open BoundlessResearch.Round49.MultiDraft
variable {m v n : ℕ}
def Terminal (L : ℕ) (r : Batch m v n) (s : Equiv.Perm (Fin m)) :=
  ∃ d c, Run r L d s c ∧ Stop r L s c ∧ d ≤ m*L

theorem available (L : ℕ) (r : Batch m v n) : ∃ s, Terminal L r s := by
  obtain ⟨d,s,c,h,g⟩ := finish r L
  exact ⟨s,d,c,h,g,(invariant h).2.2⟩

noncomputable def select (L : ℕ) (r : Batch m v n) := (available L r).choose

theorem allRuns (p : Distribution v) (q : Fin n → Distribution v)
    (L : ℕ) (ε : ℚ) (he : 0 < ε)
    (size : 2*(v:ℚ) ≤ m*ε^2) (levels : 2 ≤ L*ε)
    (s : Batch m v n → Equiv.Perm (Fin m)) (hs : ∀ r, Terminal L r (s r)) :
    NearOptimalVerifier p q ε (law p q s) := by
  have hl : 0 < L := by
    by_contra! bad
    rw [show L = 0 by omega] at levels
    norm_num at levels
  choose d c h using hs
  choose P u hp using fun r => prices hl (invariant (h r).1).1 (h r).2.1
  exact verifier p q s P u L ε he size levels (fun r => (hp r).1)
    (fun r => (hp r).2.1) (fun r => (hp r).2.2)
end Auction

open BoundlessResearch.Round49.MultiDraft

theorem BR.solution {v n : ℕ} (p : Distribution v) (q : Fin n → Distribution v)
    (ε : ℚ) (he : 0 < ε) :
    NearOptimalVerifier p q ε
      (Auction.law p q (m := ⌈2*(v:ℚ)/ε^2⌉₊) (Auction.select ⌈2/ε⌉₊)) := by
  apply Auction.allRuns p q _ ε he
  · exact (div_le_iff₀ (by positivity : 0 < ε^2)).mp (Nat.le_ceil _)
  · exact (div_le_iff₀ he).mp (Nat.le_ceil _)
  · intro r
    exact (Auction.available _ r).choose_spec
