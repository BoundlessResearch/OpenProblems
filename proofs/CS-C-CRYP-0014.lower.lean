import Boundless.Problems.Zip.BalancedNonlinearityEven
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Boundless.Problems.Zip.BalancedNonlinearityEven
open Finset

namespace BalancedNonlinearityProof

def sgn (b : Bool) : ℤ :=
  if b then -1 else 1

lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> rfl

lemma abs_sgn_mul (b : Bool) (z : ℤ) : |sgn b * z| = |z| := by
  cases b <;> simp [sgn]

lemma sgn_decide_mod_two (n : ℕ) : sgn (decide (n % 2 = 1)) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k % 2 = 1
    · have hk1 : ¬ ((k + 1) % 2 = 1) := by omega
      simp [sgn, hk, hk1] at ih ⊢
      rw [pow_succ, ← ih]
      ring
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp [sgn, hk, hk1] at ih ⊢
      rw [pow_succ, ← ih]
      ring

lemma prod_sgn_bool {ι : Type*} (s : Finset ι) (p : ι → Bool) :
    ∏ i ∈ s, sgn (p i) = (-1 : ℤ) ^ (s.filter fun i => p i = true).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.filter_insert]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change sgn false * ∏ i ∈ s, sgn (p i) = _
      change (1 : ℤ) * ∏ i ∈ s, sgn (p i) = _
      rw [one_mul, ih]
    · have hnot : a ∉ s.filter (fun i => p i = true) := fun h => ha (Finset.mem_filter.mp h).1
      simp only [↓reduceIte]
      change sgn true * ∏ i ∈ s, sgn (p i) = _
      change (-1 : ℤ) * ∏ i ∈ s, sgn (p i) = _
      rw [ih, Finset.card_insert_of_notMem hnot, pow_succ]
      ring

lemma sgn_dot {m : ℕ} (a x : Fin m → Bool) :
    sgn (dot a x) = ∏ i : Fin m, sgn (a i && x i) := by
  unfold dot
  rw [sgn_decide_mod_two, prod_sgn_bool]

def splitVec (z : Fin 8 → Bool) : (Fin 4 → Bool) × (Fin 4 → Bool) :=
  (fun i => z ⟨i.1, by omega⟩, fun i => z ⟨i.1 + 4, by omega⟩)

def joinVec (p : (Fin 4 → Bool) × (Fin 4 → Bool)) : Fin 8 → Bool :=
  fun i => if h : i.1 < 4 then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - 4, by omega⟩

def splitEquiv : (Fin 8 → Bool) ≃ (Fin 4 → Bool) × (Fin 4 → Bool) where
  toFun := splitVec
  invFun := joinVec
  left_inv z := by
    funext i
    simp only [splitVec, joinVec]
    split_ifs with h
    · rfl
    · congr 1
      apply Fin.ext
      dsimp
      omega
  right_inv p := by
    cases p with
    | mk x y =>
      ext i
      · simp [splitVec, joinVec]
      · simp only [splitVec, joinVec]
        have h : ¬ (i.1 + 4 < 4) := by omega
        simp only [h, ↓reduceDIte]
        congr 1

lemma sgn_dot8_split (a z : Fin 8 → Bool) :
    sgn (dot a z) = sgn (dot (splitVec a).1 (splitVec z).1) *
      sgn (dot (splitVec a).2 (splitVec z).2) := by
  rw [sgn_dot, sgn_dot, sgn_dot]
  have h8 : (∏ i : Fin 8, sgn (a i && z i)) =
      (∏ i : Fin 4, sgn (a ⟨i.1, by omega⟩ && z ⟨i.1, by omega⟩)) *
      (∏ i : Fin 4, sgn (a ⟨i.1 + 4, by omega⟩ && z ⟨i.1 + 4, by omega⟩)) := by
    simp only [Fin.prod_univ_eight, Fin.prod_univ_four]
    change _ = (sgn (a 0 && z 0) * sgn (a 1 && z 1) * sgn (a 2 && z 2) * sgn (a 3 && z 3)) *
      (sgn (a 4 && z 4) * sgn (a 5 && z 5) * sgn (a 6 && z 6) * sgn (a 7 && z 7))
    ring
  simpa [splitVec] using h8

def h4 (x : Fin 4 → Bool) : Bool :=
  xor (x 0 && x 1) (x 2)

def isZero4 (y : Fin 4 → Bool) : Bool :=
  !y 0 && !y 1 && !y 2 && !y 3

lemma isZero4_eq_true_iff (y : Fin 4 → Bool) :
    isZero4 y = true ↔ y = fun _ => false := by
  unfold isZero4
  constructor
  · intro h
    funext i
    fin_cases i <;> simp_all
  · intro h
    subst h
    rfl

def f4 (x y : Fin 4 → Bool) : Bool :=
  if isZero4 y then h4 x else dot x y

def f8 (z : Fin 8 → Bool) : Bool :=
  f4 (splitVec z).1 (splitVec z).2

lemma dot4_comm (x y : Fin 4 → Bool) : dot x y = dot y x := by
  unfold dot
  congr 1
  congr 1
  congr 1
  congr 1
  ext i
  simp [Bool.and_comm]

lemma sgn_dot4_mul (u v x : Fin 4 → Bool) :
    sgn (dot u x) * sgn (dot v x) = sgn (dot (fun i => xor (u i) (v i)) x) := by
  rw [sgn_dot, sgn_dot, sgn_dot, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  cases u i <;> cases v i <;> cases x i <;> rfl

lemma sum_sgn_dot4 (u : Fin 4 → Bool) :
    (∑ x : Fin 4 → Bool, sgn (dot u x)) = if u = fun _ => false then 16 else 0 := by
  have h1 : (∑ x : Fin 4 → Bool, sgn (dot u x)) =
      ∏ i : Fin 4, ∑ b : Bool, sgn (u i && b) := by
    simp_rw [sgn_dot]
    exact (Fintype.prod_sum (fun i b => sgn (u i && b))).symm
  rw [h1]
  have h2 : ∀ i : Fin 4, (∑ b : Bool, sgn (u i && b)) = if u i = false then 2 else 0 := by
    intro i
    cases u i <;> decide
  simp_rw [h2]
  by_cases hu : u = fun _ => false
  · subst hu
    decide
  · have hex : ∃ i : Fin 4, u i ≠ false := by
      by_contra hall
      push Not at hall
      exact hu (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    simp only [hu, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])

def vec4Equiv : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2, x 3)
  invFun p i := match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2.1
    | ⟨3, _⟩ => p.2.2.2
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b, c, d⟩
    rfl

lemma sum_sgn_h4_zero :
    (∑ x : Fin 4 → Bool, sgn (h4 x)) = 0 := by
  have heq : (∑ x : Fin 4 → Bool, sgn (h4 x)) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        sgn (xor (b0 && b1) b2) := by
    refine (Fintype.sum_equiv vec4Equiv _
      (fun p => sgn (xor (p.1 && p.2.1) p.2.2.1)) (fun _ => rfl)).trans ?_
    simp [Fintype.sum_prod_type]
  rw [heq]
  decide

lemma sum_sgn_h4_dot_abs_le (a : Fin 4 → Bool) :
    |∑ x : Fin 4 → Bool, sgn (h4 x) * sgn (dot a x)| ≤ 8 := by
  have heq : (∑ x : Fin 4 → Bool, sgn (h4 x) * sgn (dot a x)) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        sgn (xor (b0 && b1) b2) *
          (sgn (a 0 && b0) * sgn (a 1 && b1) * sgn (a 2 && b2) * sgn (a 3 && b3)) := by
    refine (Fintype.sum_equiv vec4Equiv _
      (fun p => sgn (xor (p.1 && p.2.1) p.2.2.1) *
        (sgn (a 0 && p.1) * sgn (a 1 && p.2.1) * sgn (a 2 && p.2.2.1) * sgn (a 3 && p.2.2.2)))
      (fun x => ?_)).trans (by simp [Fintype.sum_prod_type])
    simp only [vec4Equiv, Equiv.coe_fn_mk, h4, sgn_dot, Fin.prod_univ_four]
  rw [heq]
  generalize a 0 = c0
  generalize a 1 = c1
  generalize a 2 = c2
  generalize a 3 = c3
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> decide

lemma walsh_f4_zero :
    (∑ p : (Fin 4 → Bool) × (Fin 4 → Bool), sgn (f4 p.1 p.2)) = 0 := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero (fun y _ => ?_)
  unfold f4
  by_cases hy : isZero4 y = true
  · simp [hy, sum_sgn_h4_zero]
  · have hyf : isZero4 y = false := Bool.eq_false_iff.mpr hy
    have hynz : y ≠ fun _ => false := fun h => hy ((isZero4_eq_true_iff y).mpr h)
    simp only [hyf, Bool.false_eq_true, ↓reduceIte]
    simp_rw [dot4_comm _ y]
    rw [sum_sgn_dot4 y]
    simp [hynz]

lemma walsh_f8_abs_le (a : Fin 8 → Bool) :
    |∑ z : Fin 8 → Bool, sgn (f8 z) * sgn (dot a z)| ≤ 24 := by
  let a1 := (splitVec a).1
  let a2 := (splitVec a).2
  have hsplit : (∑ z : Fin 8 → Bool, sgn (f8 z) * sgn (dot a z)) =
      ∑ y : Fin 4 → Bool, sgn (dot a2 y) *
        (∑ x : Fin 4 → Bool, sgn (f4 x y) * sgn (dot a1 x)) := by
    rw [Fintype.sum_equiv splitEquiv _
      (fun p => sgn (f4 p.1 p.2) * (sgn (dot a1 p.1) * sgn (dot a2 p.2)))
      (fun z => by
        simp only [splitEquiv, Equiv.coe_fn_mk, f8, a1, a2]
        rw [sgn_dot8_split])]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [hsplit]
  have hzero : (∑ x : Fin 4 → Bool, sgn (f4 x (fun _ => false)) * sgn (dot a1 x)) =
      ∑ x : Fin 4 → Bool, sgn (h4 x) * sgn (dot a1 x) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp [f4, (isZero4_eq_true_iff _).mpr rfl]
  have hnz : ∀ y : Fin 4 → Bool, y ≠ (fun _ => false) →
      (∑ x : Fin 4 → Bool, sgn (f4 x y) * sgn (dot a1 x)) = if y = a1 then 16 else 0 := by
    intro y hy
    have hyf : isZero4 y = false :=
      Bool.eq_false_iff.mpr (fun h => hy ((isZero4_eq_true_iff y).mp h))
    have hstep : (∑ x : Fin 4 → Bool, sgn (f4 x y) * sgn (dot a1 x)) =
        ∑ x : Fin 4 → Bool, sgn (dot (fun i => xor (y i) (a1 i)) x) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [f4, hyf, Bool.false_eq_true, ↓reduceIte]
      rw [dot4_comm x y, sgn_dot4_mul]
    rw [hstep, sum_sgn_dot4]
    have hiff : (fun i => xor (y i) (a1 i)) = (fun _ => false) ↔ y = a1 := by
      constructor
      · intro h
        funext i
        have hi := congrFun h i
        cases hyi : y i <;> cases hai : a1 i <;> simp_all
      · intro h
        subst h
        funext i
        cases a1 i <;> rfl
    simp [hiff]
  have hsum_split :
      (∑ y : Fin 4 → Bool, sgn (dot a2 y) *
        (∑ x : Fin 4 → Bool, sgn (f4 x y) * sgn (dot a1 x))) =
      sgn (dot a2 (fun _ => false)) * (∑ x : Fin 4 → Bool, sgn (h4 x) * sgn (dot a1 x)) +
      ∑ y ∈ univ.erase (fun _ => false), sgn (dot a2 y) * (if y = a1 then 16 else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ => false)), hzero]
    congr 1
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [hnz y (Finset.ne_of_mem_erase hy)]
  rw [hsum_split]
  have hterm1 : |sgn (dot a2 (fun _ => false)) *
      (∑ x : Fin 4 → Bool, sgn (h4 x) * sgn (dot a1 x))| ≤ 8 := by
    rw [abs_sgn_mul]
    exact sum_sgn_h4_dot_abs_le a1
  have hterm2 : |∑ y ∈ univ.erase (fun _ => false),
      sgn (dot a2 y) * (if y = a1 then 16 else 0)| ≤ 16 := by
    by_cases ha1 : a1 = fun _ => false
    · have h0 : (∑ y ∈ univ.erase (fun _ => false),
          sgn (dot a2 y) * (if y = a1 then 16 else 0)) = 0 := by
        refine Finset.sum_eq_zero (fun y hy => ?_)
        have hne : y ≠ a1 := by
          rw [ha1]
          exact Finset.ne_of_mem_erase hy
        simp [hne]
      rw [h0]
      norm_num
    · have hmem : a1 ∈ univ.erase (fun _ => false) :=
        Finset.mem_erase.mpr ⟨ha1, Finset.mem_univ a1⟩
      rw [Finset.sum_eq_single a1]
      · simp only [↓reduceIte, abs_sgn_mul]
        norm_num
      · intro y _ hne
        simp [hne]
      · intro hnot
        exact absurd hmem hnot
  calc
    |sgn (dot a2 (fun _ => false)) * (∑ x : Fin 4 → Bool, sgn (h4 x) * sgn (dot a1 x)) +
        ∑ y ∈ univ.erase (fun _ => false), sgn (dot a2 y) * (if y = a1 then 16 else 0)|
      ≤ |sgn (dot a2 (fun _ => false)) * (∑ x : Fin 4 → Bool, sgn (h4 x) * sgn (dot a1 x))| +
        |∑ y ∈ univ.erase (fun _ => false), sgn (dot a2 y) * (if y = a1 then 16 else 0)| :=
      abs_add_le _ _
    _ ≤ 8 + 16 := add_le_add hterm1 hterm2
    _ = 24 := by norm_num

lemma sum_sgn_eq_card_sub {α : Type*} [Fintype α] [DecidableEq α] (g : α → Bool) :
    (∑ x : α, sgn (g x)) =
      (Fintype.card α : ℤ) - 2 * ((univ.filter fun x => g x = true).card : ℤ) := by
  have h1 : ∀ x : α, sgn (g x) = 1 - 2 * (if g x = true then (1 : ℤ) else 0) := by
    intro x
    cases g x <;> rfl
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, Finset.sum_boole]

lemma f8_balanced : Balanced f8 := by
  unfold Balanced
  have hsum : (∑ z : Fin 8 → Bool, sgn (f8 z)) = 0 := by
    have heq : (∑ z : Fin 8 → Bool, sgn (f8 z)) =
        ∑ p : (Fin 4 → Bool) × (Fin 4 → Bool), sgn (f4 p.1 p.2) :=
      Fintype.sum_equiv splitEquiv _ (fun p => sgn (f4 p.1 p.2)) (fun _ => rfl)
    rw [heq]
    exact walsh_f4_zero
  have hcard := sum_sgn_eq_card_sub f8
  rw [hsum] at hcard
  have htot : Fintype.card (Fin 8 → Bool) = 2 ^ 8 := by simp
  rw [htot] at hcard
  omega

lemma f8_nonlinearity : NonlinearityAtLeast f8 116 := by
  intro a c
  let g : (Fin 8 → Bool) → Bool := fun z => xor (f8 z) (xor (dot a z) c)
  have hfilt : (univ.filter fun z => f8 z ≠ xor (dot a z) c) =
      (univ.filter fun z => g z = true) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    cases f8 z <;> cases dot a z <;> cases c <;> decide
  rw [hfilt]
  have hcard := sum_sgn_eq_card_sub g
  have htot : Fintype.card (Fin 8 → Bool) = 2 ^ 8 := by simp
  rw [htot] at hcard
  have hwalsh : (∑ z : Fin 8 → Bool, sgn (g z)) =
      sgn c * (∑ z : Fin 8 → Bool, sgn (f8 z) * sgn (dot a z)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    simp only [g, sgn_xor]
    ring
  have habs : |∑ z : Fin 8 → Bool, sgn (g z)| ≤ 24 := by
    rw [hwalsh, abs_sgn_mul]
    exact walsh_f8_abs_le a
  have hle : (∑ z : Fin 8 → Bool, sgn (g z)) ≤ 24 := (abs_le.mp habs).2
  omega

end BalancedNonlinearityProof

theorem BR.solution : Boundless.Problems.Zip.BalancedNonlinearityEven.Lower := by
  exact ⟨BalancedNonlinearityProof.f8,
    BalancedNonlinearityProof.f8_balanced,
    BalancedNonlinearityProof.f8_nonlinearity⟩
