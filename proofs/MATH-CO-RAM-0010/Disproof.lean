import Boundless.Problems.Curated.SchurNumbersExponential
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.ZMod

set_option linter.unusedSectionVars false

open Boundless.Problems.Curated.SchurNumbersExponential

namespace SchurKorsky

/-- Sum-free colouring of the nonzero vectors of `I → 𝔽₂`. -/
def SF {I K : Type*} (f : (I → ZMod 2) → K) : Prop :=
  ∀ a b c : I → ZMod 2, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 0 → f a = f b → f b = f c → False

section digits

variable (B D : ℤ)

def dig (n : ℤ) : ℤ := (n + (B - 1)) % D - (B - 1)
def sh (n : ℤ) : ℤ := (n + (B - 1)) / D
def dgt (n : ℤ) (i : ℕ) : ℤ := dig B D ((sh B D)^[i] n)

lemma dig_add_sh (n : ℤ) : dig B D n + D * sh B D n = n := by
  unfold dig sh
  have := Int.emod_add_mul_ediv (n + (B - 1)) D
  linarith

variable {B D}

lemma dig_lo (hD : 0 < D) (n : ℤ) : 1 - B ≤ dig B D n := by
  unfold dig
  have := Int.emod_nonneg (n + (B - 1)) hD.ne'
  linarith

lemma dig_hi (hD : 0 < D) (n : ℤ) : dig B D n ≤ D - B := by
  unfold dig
  have := Int.emod_lt_of_pos (n + (B - 1)) hD
  linarith

lemma sh_add (hD : 0 < D) {x y z : ℤ} (h : x + y = z)
    (hd : dig B D x + dig B D y = dig B D z) : sh B D x + sh B D y = sh B D z := by
  have hx := dig_add_sh B D x
  have hy := dig_add_sh B D y
  have hz := dig_add_sh B D z
  have e : D * (sh B D x + sh B D y - sh B D z) = 0 := by
    have : D * (sh B D x + sh B D y - sh B D z)
        = D * sh B D x + D * sh B D y - D * sh B D z := by ring
    rw [this]; linarith
  rcases mul_eq_zero.1 e with h1 | h1
  · exact absurd h1 hD.ne'
  · linarith

lemma dig_dvd {x y z : ℤ} (h : x + y = z) :
    D ∣ dig B D x + dig B D y - dig B D z := by
  have hx := dig_add_sh B D x
  have hy := dig_add_sh B D y
  have hz := dig_add_sh B D z
  refine ⟨sh B D z - sh B D x - sh B D y, ?_⟩
  have : D * (sh B D z - sh B D x - sh B D y)
      = D * sh B D z - D * sh B D x - D * sh B D y := by ring
  rw [this]; linarith

lemma iter_add (hD : 0 < D) {x y z : ℤ} (h : x + y = z) :
    ∀ i : ℕ, (∀ l < i, dgt B D x l + dgt B D y l = dgt B D z l) →
      (sh B D)^[i] x + (sh B D)^[i] y = (sh B D)^[i] z := by
  intro i
  induction i with
  | zero => intro _; simpa using h
  | succ i ih =>
    intro hl
    have h1 := ih (fun l hl' => hl l (by omega))
    have h2 := hl i (by omega)
    simp only [Function.iterate_succ_apply']
    exact sh_add hD h1 h2

lemma digits_add (hB : 1 ≤ B) (hD : D = 3 * B - 1) {x y z : ℤ} (h : x + y = z) :
    ∀ i : ℕ, (∀ l < i, dgt B D x l < B ∧ dgt B D y l < B ∧ dgt B D z l < B) →
      ∀ l < i, dgt B D x l + dgt B D y l = dgt B D z l := by
  have hD0 : 0 < D := by omega
  intro i
  induction i with
  | zero => intro _ l hl; omega
  | succ i ih =>
    intro hs l hl
    have ih' := ih (fun l hl' => hs l (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | hl
    · exact ih' l hl
    · subst hl
      have hi := iter_add hD0 h l ih'
      have hdv := dig_dvd (B := B) (D := D) hi
      have ha := dig_lo (B := B) hD0 ((sh B D)^[l] x)
      have hb := dig_lo (B := B) hD0 ((sh B D)^[l] y)
      have hc := dig_lo (B := B) hD0 ((sh B D)^[l] z)
      obtain ⟨sa, sb, sc⟩ := hs l (by omega)
      unfold dgt at sa sb sc ⊢
      have := Int.eq_zero_of_abs_lt_dvd hdv (abs_lt.mpr ⟨by linarith, by linarith⟩)
      linarith

lemma zero_digits (x : ℤ) : ∀ m : ℕ, (∀ l < m, dgt B D x l = 0) →
    x = D ^ m * (sh B D)^[m] x := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hz
    have h1 := ih (fun l hl => hz l (by omega))
    have h2 := hz m (by omega)
    have h3 := dig_add_sh B D ((sh B D)^[m] x)
    unfold dgt at h2
    rw [h2, zero_add] at h3
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, h3]
    exact h1

lemma exists_nonzero_digit (hD : 1 < D) {x : ℤ} (m : ℕ) (hx0 : 0 < x) (hx1 : x < D ^ m) :
    ∃ l < m, dgt B D x l ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have e := zero_digits (B := B) (D := D) x m hcon
  have hp : 0 < D ^ m := pow_pos (by omega) m
  rcases le_or_gt ((sh B D)^[m] x) 0 with hs | hs
  · have : D ^ m * (sh B D)^[m] x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le hs
    linarith
  · have : D ^ m * 1 ≤ D ^ m * (sh B D)^[m] x := mul_le_mul_of_nonneg_left (by omega) hp.le
    linarith

end digits

section transfer

open Classical in
/-- The digit colouring of the integers. -/
noncomputable def tcol {K : Type*} (m h : ℕ) (hh : 0 < h) (B D : ℤ)
    (f : (Fin m → ZMod 2) → K) (x : ℕ) : Fin m ⊕ (Fin h × K) :=
  if hp : ∃ i, i < m ∧ B ≤ dgt B D (x : ℤ) i then Sum.inl ⟨Nat.find hp, (Nat.find_spec hp).1⟩
  else if hj : ∃ j, ∃ i, i < m ∧ ¬ (2 : ℤ) ^ (j + 1) ∣ dgt B D (x : ℤ) i then
    Sum.inr (⟨Nat.find hj % h, Nat.mod_lt _ hh⟩,
      f (fun l => (((dgt B D (x : ℤ) l) / 2 ^ (Nat.find hj) : ℤ) : ZMod 2)))
  else Sum.inr (⟨0, hh⟩, f 0)

lemma tcol_inl {K : Type*} {m h : ℕ} {hh : 0 < h} {B D : ℤ}
    {f : (Fin m → ZMod 2) → K} {x : ℕ} {i : Fin m} (H : tcol m h hh B D f x = Sum.inl i) :
    B ≤ dgt B D (x : ℤ) i ∧ ∀ l < (i : ℕ), dgt B D (x : ℤ) l < B := by
  classical
  unfold tcol at H
  split_ifs at H with hp hj
  · cases H
    refine ⟨(Nat.find_spec hp).2, fun l hl => ?_⟩
    have hl' : l < Nat.find hp := hl
    have := Nat.find_min hp hl'
    push Not at this
    exact this (by have := (Nat.find_spec hp).1; omega)

lemma tcol_inr {K : Type*} {m h : ℕ} {hh : 0 < h} {B D : ℤ} (hB : B = 2 ^ h)
    (hD : D = 3 * B - 1)
    {f : (Fin m → ZMod 2) → K} {x : ℕ} (hx0 : 0 < x) (hx1 : (x : ℤ) < D ^ m)
    {jj : Fin h} {col : K} (H : tcol m h hh B D f x = Sum.inr (jj, col)) :
    (∀ l < m, dgt B D (x : ℤ) l < B) ∧ ∃ j : ℕ, j < h ∧ (jj : ℕ) = j ∧
      (∀ l < m, (2 : ℤ) ^ j ∣ dgt B D (x : ℤ) l) ∧
      (∃ l < m, ¬ (2 : ℤ) ^ (j + 1) ∣ dgt B D (x : ℤ) l) ∧
      col = f (fun l => (((dgt B D (x : ℤ) l) / 2 ^ j : ℤ) : ZMod 2)) := by
  classical
  have hB1 : 1 ≤ B := by rw [hB]; exact one_le_pow₀ (by norm_num)
  have hD1 : 1 < D := by omega
  unfold tcol at H
  split_ifs at H with hp hj
  · push Not at hp
    have small : ∀ l < m, dgt B D (x : ℤ) l < B := hp
    -- the least j
    have hjlt : Nat.find hj < h := by
      obtain ⟨l, hl, hne⟩ := exists_nonzero_digit (B := B) hD1 m (by exact_mod_cast hx0) hx1
      refine Nat.lt_of_le_of_lt (Nat.find_min' hj ⟨l, hl, ?_⟩) (by omega : h - 1 < h)
      rw [show h - 1 + 1 = h by omega, ← hB]
      intro hdv
      apply hne
      have hlo := dig_lo (B := B) (D := D) (by omega) ((sh B D)^[l] (x : ℤ))
      have hhi := small l hl
      unfold dgt at hdv hhi ⊢
      exact Int.eq_zero_of_abs_lt_dvd hdv (abs_lt.mpr ⟨by linarith, hhi⟩)
    cases H
    refine ⟨small, Nat.find hj, hjlt, Nat.mod_eq_of_lt hjlt, ?_, ?_, rfl⟩
    · intro l hl
      rcases Nat.eq_zero_or_pos (Nat.find hj) with h0 | h0
      · rw [h0]; simp
      · have := Nat.find_min hj (by omega : Nat.find hj - 1 < Nat.find hj)
        push Not at this
        have := this l hl
        rwa [show Nat.find hj - 1 + 1 = Nat.find hj by omega] at this
    · obtain ⟨l, hl, hl2⟩ := Nat.find_spec hj
      exact ⟨l, hl, hl2⟩
  · exfalso
    push Not at hp hj
    obtain ⟨l, hl, hne⟩ := exists_nonzero_digit (B := B) hD1 m (by exact_mod_cast hx0) hx1
    apply hne
    have h1 := hj (h - 1) l hl
    rw [show h - 1 + 1 = h by omega, ← hB] at h1
    have hlo := dig_lo (B := B) (D := D) (by omega) ((sh B D)^[l] (x : ℤ))
    have hhi := hp l hl
    unfold dgt at h1 hhi ⊢
    exact Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.mpr ⟨by linarith, hhi⟩)

lemma two_pow_vec_ne {m : ℕ} {a : ℕ → ℤ} {j : ℕ} (hdv : ∀ l < m, (2 : ℤ) ^ j ∣ a l)
    (hnd : ∃ l < m, ¬ (2 : ℤ) ^ (j + 1) ∣ a l) :
    (fun l : Fin m => ((a l / 2 ^ j : ℤ) : ZMod 2)) ≠ 0 := by
  obtain ⟨l, hl, hnd⟩ := hnd
  intro h0
  have := congrFun h0 ⟨l, hl⟩
  simp only [Pi.zero_apply] at this
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  obtain ⟨q, hq⟩ := hdv l hl
  apply hnd
  rw [hq, pow_succ]
  rw [hq, Int.mul_ediv_cancel_left _ (pow_ne_zero _ two_ne_zero)] at this
  exact mul_dvd_mul_left _ (by exact_mod_cast this)

theorem transfer {K : Type*} [Fintype K] {m t : ℕ} (hm : 1 ≤ m) (hK : Fintype.card K ≤ t)
    (f : (Fin m → ZMod 2) → K) (hf : SF f) (h : ℕ) (hh : 1 ≤ h) :
    SumFreeColorable (m + h * t) (2 ^ (h * m)) := by
  classical
  set B : ℤ := 2 ^ h with hB
  set D : ℤ := 3 * B - 1 with hD
  have hB1 : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hD0 : 0 < D := by omega
  have hcard : Fintype.card (Fin m ⊕ (Fin h × K)) ≤ m + h * t := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
    have := Nat.mul_le_mul_left h hK
    omega
  let e : Fin m ⊕ (Fin h × K) → Fin (m + h * t) :=
    fun c => Fin.castLE hcard (Fintype.equivFin _ c)
  have he : Function.Injective e := by
    intro c d hcd
    simp only [e] at hcd
    exact (Fintype.equivFin _).injective (Fin.castLE_injective hcard hcd)
  -- size bound
  have hN : ((2 ^ (h * m) : ℕ) : ℤ) < D ^ m := by
    push_cast
    rw [pow_mul]
    apply pow_lt_pow_left₀ _ (by positivity) (by omega)
    omega
  refine ⟨fun x => e (tcol m h hh B D f x), ?_⟩
  intro x y hx hy hxy ⟨h1, h2⟩
  have h1' := he h1
  have h2' := he h2
  set z := x + y with hz
  have hxyz : (x : ℤ) + (y : ℤ) = (z : ℤ) := by rw [hz]; push_cast; ring
  have hxb : (x : ℤ) < D ^ m := by
    have : (x : ℤ) ≤ ((2 ^ (h * m) : ℕ) : ℤ) := by exact_mod_cast (by omega : x ≤ 2 ^ (h * m))
    linarith
  have hyb : (y : ℤ) < D ^ m := by
    have : (y : ℤ) ≤ ((2 ^ (h * m) : ℕ) : ℤ) := by exact_mod_cast (by omega : y ≤ 2 ^ (h * m))
    linarith
  have hzb : (z : ℤ) < D ^ m := by
    have : (z : ℤ) ≤ ((2 ^ (h * m) : ℕ) : ℤ) := by exact_mod_cast hxy
    linarith
  rcases hc : tcol m h hh B D f x with i | ⟨jj, col⟩
  · rw [hc] at h1'
    rw [← h1'] at h2'
    obtain ⟨ax, sx⟩ := tcol_inl hc
    obtain ⟨ay, sy⟩ := tcol_inl h1'.symm
    obtain ⟨az, sz⟩ := tcol_inl h2'.symm
    have hadd := digits_add hB1 hD hxyz i (fun l hl => ⟨sx l hl, sy l hl, sz l hl⟩)
    have hi := iter_add hD0 hxyz i hadd
    have hdv := dig_dvd (B := B) (D := D) hi
    have bx := dig_hi (B := B) hD0 ((sh B D)^[i] (x : ℤ))
    have by' := dig_hi (B := B) hD0 ((sh B D)^[i] (y : ℤ))
    have bz := dig_hi (B := B) hD0 ((sh B D)^[i] (z : ℤ))
    unfold dgt at ax ay az
    obtain ⟨q, hq⟩ := hdv
    rcases le_or_gt q 0 with hq0 | hq0
    · have : D * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD0.le hq0
      linarith
    · have : D * 1 ≤ D * q := mul_le_mul_of_nonneg_left (by omega) hD0.le
      linarith
  · rw [hc] at h1'
    rw [← h1'] at h2'
    obtain ⟨sx, jx, jxh, jxe, dx, nx, cx⟩ := tcol_inr hB hD (by omega) hxb hc
    obtain ⟨sy, jy, jyh, jye, dy, ny, cy⟩ := tcol_inr hB hD (by omega) hyb h1'.symm
    obtain ⟨sz, jz, jzh, jze, dz, nz, cz⟩ := tcol_inr hB hD (by omega) hzb h2'.symm
    have ey : jy = jx := by omega
    have ez : jz = jx := by omega
    subst ey ez
    have hadd := digits_add hB1 hD hxyz m (fun l hl => ⟨sx l hl, sy l hl, sz l hl⟩)
    refine hf _ _ _ (two_pow_vec_ne dx nx) (two_pow_vec_ne dy ny) (two_pow_vec_ne dz nz)
      ?_ (cx.symm.trans cy) (cy.symm.trans cz)
    funext l
    simp only [Pi.add_apply, Pi.zero_apply]
    rw [← hadd l l.2, Int.add_ediv_of_dvd_left (dx l l.2)]
    push_cast
    ring_nf
    rw [show (2 : ZMod 2) = 0 from rfl]
    ring

/-- Final assembly: if `m / t` is unbounded for sum-free binary colourings, `Goal` fails. -/
theorem not_goal_of
    (H : ∀ N : ℕ, ∃ m t : ℕ, 1 ≤ m ∧ N * t ≤ m ∧
      ∃ (K : Type) (_ : Fintype K) (f : (Fin m → ZMod 2) → K), Fintype.card K ≤ t ∧ SF f) :
    ¬ Goal := by
  rintro ⟨C, hC⟩
  set c : ℕ := ⌈|C|⌉₊
  obtain ⟨m, t, hm, hmt, K, _, f, hK, hf⟩ := H (c + 1)
  set h : ℕ := c * m + 1
  have key := hC _ _ (transfer hm hK f hf h (by omega))
  have hc1 : |C| ≤ (2 : ℝ) ^ c := by
    calc |C| ≤ (c : ℝ) := Nat.le_ceil _
      _ ≤ ((2 ^ c : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ = (2 : ℝ) ^ c := by push_cast; rfl
  have hlt : c * (m + h * t) < h * m := by
    have h1 : c * t + 1 ≤ m := by
      rcases Nat.eq_zero_or_pos t with ht | ht
      · subst ht; omega
      · nlinarith
    have : h * (c * t + 1) ≤ h * m := Nat.mul_le_mul_left h h1
    have hh' : h = c * m + 1 := rfl
    have e1 : h * (c * t + 1) = c * (h * t) + h := by ring
    have e2 : c * (m + h * t) = c * m + c * (h * t) := by ring
    rw [e2]; rw [e1] at this; rw [hh'] at this ⊢
    nlinarith
  have : C ^ (m + h * t) < ((2 ^ (h * m) : ℕ) : ℝ) := by
    calc C ^ (m + h * t) ≤ |C| ^ (m + h * t) := by
          rw [← abs_pow]; exact le_abs_self _
      _ ≤ ((2 : ℝ) ^ c) ^ (m + h * t) := pow_le_pow_left₀ (abs_nonneg _) hc1 _
      _ = (2 : ℝ) ^ (c * (m + h * t)) := by rw [pow_mul]
      _ < (2 : ℝ) ^ (h * m) := pow_lt_pow_right₀ (by norm_num) hlt
      _ = ((2 ^ (h * m) : ℕ) : ℝ) := by push_cast; rfl
  linarith

end transfer



section order

lemma exists_first {α : Type*} [LinearOrder α] [Fintype α] (S : α → Prop) (h : ∃ a, S a) :
    ∃ a, S a ∧ ∀ b, S b → a ≤ b := by
  classical
  have hne : (Finset.univ.filter S).Nonempty := by
    obtain ⟨a, ha⟩ := h; exact ⟨a, by simp [ha]⟩
  refine ⟨(Finset.univ.filter S).min' hne, ?_, ?_⟩
  · have := Finset.min'_mem _ hne; simpa using this
  · intro b hb; exact Finset.min'_le _ _ (by simp [hb])

lemma exists_last {α : Type*} [LinearOrder α] [Fintype α] (S : α → Prop) (h : ∃ a, S a) :
    ∃ a, S a ∧ ∀ b, S b → b ≤ a := by
  classical
  have hne : (Finset.univ.filter S).Nonempty := by
    obtain ⟨a, ha⟩ := h; exact ⟨a, by simp [ha]⟩
  refine ⟨(Finset.univ.filter S).max' hne, ?_, ?_⟩
  · have := Finset.max'_mem _ hne; simpa using this
  · intro b hb; exact Finset.le_max' _ _ (by simp [hb])

lemma exists_lex_first {P K : Type*} [LinearOrder P] [Fintype P] [LinearOrder K] [Fintype K]
    (S : P → K → Prop) (h : ∃ p a, S p a) :
    ∃ p a, S p a ∧ ∀ q b, S q b → p < q ∨ (p = q ∧ a ≤ b) := by
  obtain ⟨p, ⟨a0, ha0⟩, hp⟩ := exists_first (fun p => ∃ a, S p a) h
  obtain ⟨a, ha, hmin⟩ := exists_first (fun a => S p a) ⟨a0, ha0⟩
  refine ⟨p, a, ha, fun q b hqb => ?_⟩
  rcases (hp q ⟨b, hqb⟩).lt_or_eq with h1 | h1
  · exact Or.inl h1
  · subst h1; exact Or.inr ⟨rfl, hmin b hqb⟩

lemma exists_lex_last {P K : Type*} [LinearOrder P] [Fintype P] [LinearOrder K] [Fintype K]
    (S : P → K → Prop) (h : ∃ p a, S p a) :
    ∃ p a, S p a ∧ ∀ q b, S q b → q < p ∨ (q = p ∧ b ≤ a) := by
  obtain ⟨p, ⟨a0, ha0⟩, hp⟩ := exists_last (fun p => ∃ a, S p a) h
  obtain ⟨a, ha, hmax⟩ := exists_last (fun a => S p a) ⟨a0, ha0⟩
  refine ⟨p, a, ha, fun q b hqb => ?_⟩
  rcases (hp q ⟨b, hqb⟩).lt_or_eq with h1 | h1
  · exact Or.inl h1
  · subst h1; exact Or.inr ⟨rfl, hmax b hqb⟩

end order

lemma z2_add_self {I : Type*} (u : I → ZMod 2) : u + u = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize u i = a
  revert a; decide

lemma z2_eq_of_add {I : Type*} {u w : I → ZMod 2} (h : u + w = 0) : u = w := by
  calc u = u + (w + w) := by rw [z2_add_self, add_zero]
    _ = (u + w) + w := by rw [add_assoc]
    _ = w := by rw [h, zero_add]

lemma z2_third {I : Type*} {a b c : I → ZMod 2} (h : a + b + c = 0) : c = a + b := by
  have := z2_eq_of_add (u := a + b) (w := c) h
  exact this.symm

section step

variable {I Kg Ko D P Cl : Type} [Fintype Kg] [LinearOrder Kg] [Nonempty Kg]
  [AddCommGroup D] [Fintype P] [LinearOrder P] [Nonempty P]

abbrev J (P I Kg : Type) := (P × I) ⊕ ((P × I) ⊕ (P × Kg))
abbrev KG' (P Kg : Type) := (P × Kg) ⊕ (P × Kg)
abbrev KO' (P Kg Ko D Cl : Type) := (P × Ko) ⊕ ((P × Ko) ⊕ (D × Cl × Kg))
abbrev Col (P Kg Ko D Cl : Type) := KG' P Kg ⊕ KO' P Kg Ko D Cl

def uu (v : J P I Kg → ZMod 2) (p : P) : I → ZMod 2 := fun i => v (Sum.inl (p, i))
def xx (v : J P I Kg → ZMod 2) (p : P) : I → ZMod 2 := fun i => v (Sum.inr (Sum.inl (p, i)))
def yy (v : J P I Kg → ZMod 2) (p : P) (a : Kg) : ZMod 2 := v (Sum.inr (Sum.inr (p, a)))
def yb (v : J P I Kg → ZMod 2) (p : P) : Kg ⊕ Ko → ZMod 2
  | Sum.inl a => yy v p a
  | Sum.inr _ => 0

def Ucol (p : P) : Kg ⊕ Ko → Col P Kg Ko D Cl
  | Sum.inl a => Sum.inl (Sum.inl (p, a))
  | Sum.inr b => Sum.inr (Sum.inl (p, b))
def Xcol (p : P) : Kg ⊕ Ko → Col P Kg Ko D Cl
  | Sum.inl a => Sum.inl (Sum.inr (p, a))
  | Sum.inr b => Sum.inr (Sum.inr (Sum.inl (p, b)))
def Ecol (w : D) (c : Cl) (a : Kg) : Col P Kg Ko D Cl := Sum.inr (Sum.inr (Sum.inr (w, c, a)))

lemma Ucol_inj {p q : P} {a b : Kg ⊕ Ko} (h : (Ucol p a : Col P Kg Ko D Cl) = Ucol q b) :
    p = q ∧ a = b := by
  cases a <;> cases b <;> simp_all [Ucol]
lemma Xcol_inj {p q : P} {a b : Kg ⊕ Ko} (h : (Xcol p a : Col P Kg Ko D Cl) = Xcol q b) :
    p = q ∧ a = b := by
  cases a <;> cases b <;> simp_all [Xcol]
lemma Ecol_inj {w w' : D} {c c' : Cl} {a a' : Kg}
    (h : (Ecol w c a : Col P Kg Ko D Cl) = Ecol w' c' a') : w = w' ∧ c = c' ∧ a = a' := by
  simp_all [Ecol]
lemma Ucol_ne_Xcol {p q : P} {a b : Kg ⊕ Ko} : (Ucol p a : Col P Kg Ko D Cl) ≠ Xcol q b := by
  cases a <;> cases b <;> simp [Ucol, Xcol]
lemma Ucol_ne_Ecol {p : P} {a : Kg ⊕ Ko} {w : D} {c : Cl} {b : Kg} :
    (Ucol p a : Col P Kg Ko D Cl) ≠ Ecol w c b := by
  cases a <;> simp [Ucol, Ecol]
lemma Xcol_ne_Ecol {p : P} {a : Kg ⊕ Ko} {w : D} {c : Cl} {b : Kg} :
    (Xcol p a : Col P Kg Ko D Cl) ≠ Ecol w c b := by
  cases a <;> simp [Xcol, Ecol]

lemma col_cases (k : Col P Kg Ko D Cl) :
    (∃ p a, k = Ucol p a) ∨ (∃ q b, k = Xcol q b) ∨ ∃ w c a, k = Ecol w c a := by
  rcases k with (⟨p, a⟩ | ⟨p, a⟩) | (⟨p, b⟩ | (⟨p, b⟩ | ⟨w, c, a⟩))
  · exact Or.inl ⟨p, Sum.inl a, rfl⟩
  · exact Or.inr (Or.inl ⟨p, Sum.inl a, rfl⟩)
  · exact Or.inl ⟨p, Sum.inr b, rfl⟩
  · exact Or.inr (Or.inl ⟨p, Sum.inr b, rfl⟩)
  · exact Or.inr (Or.inr ⟨w, c, a, rfl⟩)

/-- `p` is the first point where the `u`-row is nonzero. -/
def FirstU (v : J P I Kg → ZMod 2) (p : P) : Prop := uu v p ≠ 0 ∧ ∀ q < p, uu v q = 0

def Early (π : Kg → (I → ZMod 2) →+ D) (v : J P I Kg → ZMod 2) (p q : P) (b : Kg) : Prop :=
  q ≤ p ∧ π b (xx v q) = 0 ∧ yy v q b ≠ 0

def LastQ (line : P → D → Cl) (x : P → I → ZMod 2) (p : P) (w : D) (q : P) : Prop :=
  p < q ∧ line q w = line p w ∧ x q ≠ 0 ∧
    ∀ q', p < q' → line q' w = line p w → x q' ≠ 0 → q' ≤ q

open Classical in
noncomputable def pU (v : J P I Kg → ZMod 2) : P :=
  if hu : ∃ p, uu v p ≠ 0 then Classical.choose (exists_first (fun p => uu v p ≠ 0) hu)
  else Classical.arbitrary P

lemma pU_spec {v : J P I Kg → ZMod 2} (hu : ∃ p, uu v p ≠ 0) : FirstU v (pU v) := by
  unfold pU
  simp only [hu, ↓reduceDIte]
  have := Classical.choose_spec (exists_first (fun p => uu v p ≠ 0) hu)
  refine ⟨this.1, fun q hq => ?_⟩
  by_contra hne
  exact absurd (this.2 q hne) (not_le.2 hq)

open Classical in
noncomputable def jE (π : Kg → (I → ZMod 2) →+ D) (v : J P I Kg → ZMod 2) (p : P) : P × Kg :=
  if he : ∃ q b, Early π v p q b then
    (Classical.choose (exists_lex_first (fun q b => Early π v p q b) he),
     Classical.choose (Classical.choose_spec (exists_lex_first (fun q b => Early π v p q b) he)))
  else (Classical.arbitrary P, Classical.arbitrary Kg)

lemma jE_spec {π : Kg → (I → ZMod 2) →+ D} {v : J P I Kg → ZMod 2} {p : P}
    (he : ∃ q b, Early π v p q b) :
    Early π v p (jE π v p).1 (jE π v p).2 ∧
      ∀ q b, Early π v p q b → (jE π v p).1 < q ∨ ((jE π v p).1 = q ∧ (jE π v p).2 ≤ b) := by
  unfold jE
  simp only [he, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec (exists_lex_first (fun q b => Early π v p q b) he))

open Classical in
noncomputable def qL (line : P → D → Cl) (x : P → I → ZMod 2) (p : P) (w : D) : P :=
  if hq : ∃ q, p < q ∧ line q w = line p w ∧ x q ≠ 0 then
    Classical.choose (exists_last (fun q => p < q ∧ line q w = line p w ∧ x q ≠ 0) hq)
  else p

lemma qL_spec {line : P → D → Cl} {x : P → I → ZMod 2} {p : P} {w : D}
    (hq : ∃ q, p < q ∧ line q w = line p w ∧ x q ≠ 0) : LastQ line x p w (qL line x p w) := by
  unfold qL
  simp only [hq, ↓reduceDIte]
  have := Classical.choose_spec (exists_last (fun q => p < q ∧ line q w = line p w ∧ x q ≠ 0) hq)
  exact ⟨this.1.1, this.1.2.1, this.1.2.2, fun q' h1 h2 h3 => this.2 q' ⟨h1, h2, h3⟩⟩

open Classical in
noncomputable def qX (v : J P I Kg → ZMod 2) : P :=
  if hx : ∃ q, xx v q ≠ 0 then Classical.choose hx else Classical.arbitrary P

lemma qX_spec {v : J P I Kg → ZMod 2} (hx : ∃ q, xx v q ≠ 0) : xx v (qX v) ≠ 0 := by
  unfold qX; simp only [hx, ↓reduceDIte]; exact Classical.choose_spec hx

open Classical in
noncomputable def iY (v : J P I Kg → ZMod 2) : P × Kg :=
  if hy : ∃ p a, yy v p a ≠ 0 then
    (Classical.choose (exists_lex_last (fun p a => yy v p a ≠ 0) hy),
     Classical.choose (Classical.choose_spec (exists_lex_last (fun p a => yy v p a ≠ 0) hy)))
  else (Classical.arbitrary P, Classical.arbitrary Kg)

lemma iY_spec {v : J P I Kg → ZMod 2} (hy : ∃ p a, yy v p a ≠ 0) :
    yy v (iY v).1 (iY v).2 ≠ 0 ∧
      ∀ q b, ((iY v).1 < q ∨ ((iY v).1 = q ∧ (iY v).2 < b)) → yy v q b = 0 := by
  unfold iY
  simp only [hy, ↓reduceDIte]
  have := Classical.choose_spec (Classical.choose_spec (exists_lex_last (fun p a => yy v p a ≠ 0) hy))
  refine ⟨this.1, fun q b hqb => ?_⟩
  by_contra hne
  rcases this.2 q b hne with h1 | ⟨h1, h2⟩
  · rcases hqb with h3 | ⟨h3, _⟩
    · exact absurd (lt_trans h1 h3) (lt_irrefl _)
    · subst h3; exact absurd h1 (lt_irrefl _)
  · subst h1
    rcases hqb with h3 | ⟨_, h4⟩
    · exact absurd h3 (lt_irrefl _)
    · exact absurd (lt_of_le_of_lt h2 h4) (lt_irrefl _)

variable (f : (I → ZMod 2) → Kg ⊕ Ko) (π : Kg → (I → ZMod 2) →+ D) (line : P → D → Cl)

open Classical in
noncomputable def lineCol (v : J P I Kg → ZMod 2) (p : P) (a0 : Kg) (w : D) :
    Col P Kg Ko D Cl :=
  if w = 0 then Ucol p (Sum.inl a0)
  else if ∃ q, p < q ∧ line q w = line p w ∧ xx v q ≠ 0 then
    (if yy v p a0 = yb v (qL line (xx v) p w) (f (xx v (qL line (xx v) p w)))
      then Ucol p (Sum.inl a0)
      else Xcol (qL line (xx v) p w) (f (xx v (qL line (xx v) p w))))
  else Ecol w (line p w) a0

open Classical in
noncomputable def fcol (v : J P I Kg → ZMod 2) : Col P Kg Ko D Cl :=
  if ∃ p, uu v p ≠ 0 then
    if ∃ q b, Early π v (pU v) q b then Xcol (jE π v (pU v)).1 (Sum.inl (jE π v (pU v)).2)
    else Sum.elim (fun a0 => lineCol f line v (pU v) a0 (π a0 (xx v (pU v))))
      (fun b => Ucol (pU v) (Sum.inr b)) (f (uu v (pU v)))
  else if ∃ q, xx v q ≠ 0 then Xcol (qX v) (f (xx v (qX v)))
  else Ucol (iY v).1 (Sum.inl (iY v).2)

lemma v_ne_zero_cases {v : J P I Kg → ZMod 2} (hv : v ≠ 0) :
    (∃ p, uu v p ≠ 0) ∨ (∃ q, xx v q ≠ 0) ∨ ∃ p a, yy v p a ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  apply hv
  funext j
  rcases j with ⟨p, i⟩ | (⟨p, i⟩ | ⟨p, a⟩)
  · exact congrFun (h1 p) i
  · exact congrFun (h2 p) i
  · exact h3 p a

variable {f π line}

lemma char_U {v : J P I Kg → ZMod 2} (hv : v ≠ 0) {p : P} {a : Kg ⊕ Ko}
    (H : fcol f π line v = Ucol p a) :
    ((∀ p, uu v p = 0) ∧ (∀ p, xx v p = 0) ∧ ∃ a0, a = Sum.inl a0 ∧ yy v p a0 ≠ 0 ∧
        ∀ q b, (p < q ∨ (p = q ∧ a0 < b)) → yy v q b = 0) ∨
    (FirstU v p ∧ f (uu v p) = a ∧ (∀ q b, ¬ Early π v p q b) ∧
      ∀ a0, a = Sum.inl a0 → (π a0 (xx v p) = 0 ∨
        (LastQ line (xx v) p (π a0 (xx v p)) (qL line (xx v) p (π a0 (xx v p))) ∧
          yy v p a0 = yb v (qL line (xx v) p (π a0 (xx v p)))
            (f (xx v (qL line (xx v) p (π a0 (xx v p)))))))) := by
  unfold fcol at H
  split_ifs at H with hu he hx
  · exact absurd H.symm Ucol_ne_Xcol
  · push Not at he
    have hF := pU_spec hu
    rcases hfa : f (uu v (pU v)) with a0 | b
    · rw [hfa] at H
      simp only [Sum.elim_inl] at H
      unfold lineCol at H
      split_ifs at H with h0 hq hy
      · obtain ⟨rfl, rfl⟩ := Ucol_inj H
        refine Or.inr ⟨hF, hfa, he, fun a1 ha1 => ?_⟩
        cases ha1; exact Or.inl h0
      · obtain ⟨rfl, rfl⟩ := Ucol_inj H
        refine Or.inr ⟨hF, hfa, he, fun a1 ha1 => ?_⟩
        cases ha1; exact Or.inr ⟨qL_spec hq, hy⟩
      · exact absurd H.symm Ucol_ne_Xcol
      · exact absurd H.symm Ucol_ne_Ecol
    · rw [hfa] at H
      simp only [Sum.elim_inr] at H
      obtain ⟨rfl, rfl⟩ := Ucol_inj H
      exact Or.inr ⟨hF, hfa, he, fun a1 ha1 => by cases ha1⟩
  · exact absurd H.symm Ucol_ne_Xcol
  · push Not at hu hx
    have hy : ∃ p a, yy v p a ≠ 0 := by
      rcases v_ne_zero_cases hv with ⟨p, hp⟩ | ⟨p, hp⟩ | h
      · exact absurd (hu p) hp
      · exact absurd (hx p) hp
      · exact h
    obtain ⟨hp1, hp2⟩ := Ucol_inj H
    subst hp1 hp2
    exact Or.inl ⟨hu, hx, _, rfl, (iY_spec hy).1, (iY_spec hy).2⟩

lemma char_X {v : J P I Kg → ZMod 2} (_hv : v ≠ 0) {q : P} {b : Kg ⊕ Ko}
    (H : fcol f π line v = Xcol q b) :
    ((∀ p, uu v p = 0) ∧ xx v q ≠ 0 ∧ f (xx v q) = b) ∨
    (∃ p b0, FirstU v p ∧ b = Sum.inl b0 ∧ Early π v p q b0 ∧
      ∀ q' b', Early π v p q' b' → q < q' ∨ (q = q' ∧ b0 ≤ b')) ∨
    (∃ p a0, FirstU v p ∧ f (uu v p) = Sum.inl a0 ∧ (∀ q' b', ¬ Early π v p q' b') ∧
      π a0 (xx v p) ≠ 0 ∧ LastQ line (xx v) p (π a0 (xx v p)) q ∧ f (xx v q) = b ∧
      yy v p a0 ≠ yb v q b) := by
  unfold fcol at H
  split_ifs at H with hu he hx
  · obtain ⟨h1, h2⟩ := Xcol_inj H
    subst h1 h2
    exact Or.inr (Or.inl ⟨pU v, _, pU_spec hu, rfl, (jE_spec he).1, (jE_spec he).2⟩)
  · push Not at he
    have hF := pU_spec hu
    rcases hfa : f (uu v (pU v)) with a0 | b'
    · rw [hfa] at H
      simp only [Sum.elim_inl] at H
      unfold lineCol at H
      split_ifs at H with h0 hq hy
      · exact absurd H Ucol_ne_Xcol
      · exact absurd H Ucol_ne_Xcol
      · obtain ⟨h1, h2⟩ := Xcol_inj H
        subst h1 h2
        exact Or.inr (Or.inr ⟨pU v, a0, hF, hfa, he, h0, qL_spec hq, rfl, hy⟩)
      · exact absurd H.symm Xcol_ne_Ecol
    · rw [hfa] at H
      simp only [Sum.elim_inr] at H
      exact absurd H Ucol_ne_Xcol
  · push Not at hu
    obtain ⟨h1, h2⟩ := Xcol_inj H
    subst h1 h2
    exact Or.inl ⟨hu, qX_spec hx, rfl⟩
  · exact absurd H Ucol_ne_Xcol

lemma char_E {v : J P I Kg → ZMod 2} {w : D} {c : Cl} {a0 : Kg}
    (H : fcol f π line v = Ecol w c a0) :
    ∃ p, FirstU v p ∧ f (uu v p) = Sum.inl a0 ∧ w = π a0 (xx v p) ∧ w ≠ 0 ∧ c = line p w ∧
      ∀ q, p < q → line q w = line p w → xx v q = 0 := by
  unfold fcol at H
  split_ifs at H with hu he hx
  · exact absurd H Xcol_ne_Ecol
  · have hF := pU_spec hu
    rcases hfa : f (uu v (pU v)) with a1 | b'
    · rw [hfa] at H
      simp only [Sum.elim_inl] at H
      unfold lineCol at H
      split_ifs at H with h0 hq hy
      · exact absurd H Ucol_ne_Ecol
      · exact absurd H Ucol_ne_Ecol
      · exact absurd H Xcol_ne_Ecol
      · obtain ⟨h1, h2, h3⟩ := Ecol_inj H
        subst h1 h2 h3
        push Not at hq
        exact ⟨pU v, hF, hfa, rfl, h0, rfl, hq⟩
    · rw [hfa] at H
      simp only [Sum.elim_inr] at H
      exact absurd H Ucol_ne_Ecol
  · exact absurd H Xcol_ne_Ecol
  · exact absurd H Ucol_ne_Ecol

/-! Component sums. -/

lemma uu_sum {v1 v2 v3 : J P I Kg → ZMod 2} (hs : v1 + v2 + v3 = 0) (p : P) :
    uu v1 p + uu v2 p + uu v3 p = 0 := by
  funext i; exact congrFun hs (Sum.inl (p, i))
lemma xx_sum {v1 v2 v3 : J P I Kg → ZMod 2} (hs : v1 + v2 + v3 = 0) (p : P) :
    xx v1 p + xx v2 p + xx v3 p = 0 := by
  funext i; exact congrFun hs (Sum.inr (Sum.inl (p, i)))
lemma yy_sum {v1 v2 v3 : J P I Kg → ZMod 2} (hs : v1 + v2 + v3 = 0) (p : P) (a : Kg) :
    yy v1 p a + yy v2 p a + yy v3 p a = 0 := congrFun hs (Sum.inr (Sum.inr (p, a)))
lemma yb_sum {v1 v2 v3 : J P I Kg → ZMod 2} (hs : v1 + v2 + v3 = 0) (p : P) (a : Kg ⊕ Ko) :
    yb v1 p a + yb v2 p a + yb v3 p a = 0 := by
  cases a
  · exact yy_sum hs p _
  · simp [yb]

lemma perm213 {v1 v2 v3 : J P I Kg → ZMod 2} (hs : v1 + v2 + v3 = 0) : v2 + v1 + v3 = 0 := by
  rw [← hs]; abel
lemma perm132 {v1 v2 v3 : J P I Kg → ZMod 2} (hs : v1 + v2 + v3 = 0) : v1 + v3 + v2 = 0 := by
  rw [← hs]; abel
lemma perm231 {v1 v2 v3 : J P I Kg → ZMod 2} (hs : v1 + v2 + v3 = 0) : v2 + v3 + v1 = 0 := by
  rw [← hs]; abel
lemma perm312 {v1 v2 v3 : J P I Kg → ZMod 2} (hs : v1 + v2 + v3 = 0) : v3 + v1 + v2 = 0 := by
  rw [← hs]; abel

lemma z2_three_ne (a b c : ZMod 2) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : a + b + c ≠ 0 := by
  revert a b c; decide

lemma vec_third_zero {I : Type} {a b c : I → ZMod 2} (h : a + b + c = 0) (ha : a = 0) (hb : b = 0) :
    c = 0 := by
  rw [z2_third h, ha, hb, add_zero]

lemma vec_first_ne {I : Type} {a b c : I → ZMod 2} (h : a + b + c = 0) (ha : a ≠ 0) (hb : b = 0)
    (hc : c = 0) : False := by
  apply ha
  have := z2_third (a := b) (b := c) (c := a) (by rw [← h]; abel)
  rw [this, hb, hc, add_zero]

/-! The `U` colours. -/

lemma sf_U_one {v1 v2 v3 : J P I Kg → ZMod 2} (hs : v1 + v2 + v3 = 0) {p : P} {a : Kg ⊕ Ko}
    (n1 : FirstU v1 p ∧ f (uu v1 p) = a ∧ (∀ q b, ¬ Early π v1 p q b) ∧
      ∀ a0, a = Sum.inl a0 → (π a0 (xx v1 p) = 0 ∨
        (LastQ line (xx v1) p (π a0 (xx v1 p)) (qL line (xx v1) p (π a0 (xx v1 p))) ∧
          yy v1 p a0 = yb v1 (qL line (xx v1) p (π a0 (xx v1 p)))
            (f (xx v1 (qL line (xx v1) p (π a0 (xx v1 p))))))))
    (n2 : FirstU v2 p ∧ f (uu v2 p) = a ∧ (∀ q b, ¬ Early π v2 p q b) ∧
      ∀ a0, a = Sum.inl a0 → (π a0 (xx v2 p) = 0 ∨
        (LastQ line (xx v2) p (π a0 (xx v2 p)) (qL line (xx v2) p (π a0 (xx v2 p))) ∧
          yy v2 p a0 = yb v2 (qL line (xx v2) p (π a0 (xx v2 p)))
            (f (xx v2 (qL line (xx v2) p (π a0 (xx v2 p))))))))
    (z3 : (∀ p, uu v3 p = 0) ∧ (∀ p, xx v3 p = 0) ∧ ∃ a0, a = Sum.inl a0 ∧ yy v3 p a0 ≠ 0 ∧
        ∀ q b, (p < q ∨ (p = q ∧ a0 < b)) → yy v3 q b = 0) : False := by
  obtain ⟨hu3, hx3, a0, rfl, hy3, hl3⟩ := z3
  have hxe : xx v1 = xx v2 := by
    funext q
    exact z2_eq_of_add (by have := xx_sum hs q; rw [hx3 q, add_zero] at this; exact this)
  obtain ⟨_, _, e1, l1⟩ := n1
  obtain ⟨_, _, e2, l2⟩ := n2
  have hysum := yy_sum hs p a0
  by_cases h0 : π a0 (xx v1 p) = 0
  · have y1 : yy v1 p a0 = 0 := by
      by_contra hne; exact e1 p a0 ⟨le_refl _, h0, hne⟩
    have y2 : yy v2 p a0 = 0 := by
      by_contra hne; exact e2 p a0 ⟨le_refl _, by rw [← hxe]; exact h0, hne⟩
    rw [y1, y2, zero_add, zero_add] at hysum
    exact hy3 hysum
  · rcases l1 a0 rfl with h1 | ⟨L1, Y1⟩
    · exact h0 h1
    rcases l2 a0 rfl with h2 | ⟨_, Y2⟩
    · rw [← hxe] at h2; exact h0 h2
    rw [← hxe] at Y2
    set q := qL line (xx v1) p (π a0 (xx v1 p))
    have hq3 : yb v3 q (f (xx v1 q)) = 0 := by
      rcases hc : f (xx v1 q) with b | b
      · exact hl3 q b (Or.inl L1.1)
      · rfl
    have hb := yb_sum hs q (f (xx v1 q))
    rw [hq3, add_zero, ← Y1, ← Y2] at hb
    rw [hb, zero_add] at hysum
    exact hy3 hysum

lemma sf_U (hf : SF f) {v1 v2 v3 : J P I Kg → ZMod 2} (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) (h3 : v3 ≠ 0)
    (hs : v1 + v2 + v3 = 0) {p : P} {a : Kg ⊕ Ko}
    (H1 : fcol f π line v1 = Ucol p a) (H2 : fcol f π line v2 = Ucol p a)
    (H3 : fcol f π line v3 = Ucol p a) : False := by
  rcases char_U h1 H1 with z1 | n1 <;> rcases char_U h2 H2 with z2 | n2 <;>
    rcases char_U h3 H3 with z3 | n3
  · obtain ⟨_, _, a1, ha1, y1, _⟩ := z1
    obtain ⟨_, _, a2, ha2, y2, _⟩ := z2
    obtain ⟨_, _, a3, ha3, y3, _⟩ := z3
    rw [ha1] at ha2 ha3
    cases ha2; cases ha3
    exact z2_three_ne _ _ _ y1 y2 y3 (yy_sum hs p a1)
  · exact n3.1.1 (vec_third_zero (uu_sum hs p) (z1.1 p) (z2.1 p))
  · exact n2.1.1 (vec_third_zero (uu_sum (perm132 hs) p) (z1.1 p) (z3.1 p))
  · exact sf_U_one (perm231 hs) n2 n3 z1
  · exact n1.1.1 (vec_third_zero (uu_sum (perm231 hs) p) (z2.1 p) (z3.1 p))
  · exact sf_U_one (perm132 hs) n1 n3 z2
  · exact sf_U_one hs n1 n2 z3
  · exact hf _ _ _ n1.1.1 n2.1.1 n3.1.1 (uu_sum hs p) (n1.2.1.trans n2.2.1.symm)
      (n2.2.1.trans n3.2.1.symm)

/-! The `X` colours. -/

lemma sf_X_one (hgeo : ∀ p q : P, ∀ w w' : D, p ≠ q → line p w = line q w →
      line p w' = line q w' → w = w')
    {v1 v2 v3 : J P I Kg → ZMod 2} (hs : v1 + v2 + v3 = 0) {q : P} {b0 : Kg}
    (n1 : ((∀ p, uu v1 p = 0) ∧ xx v1 q ≠ 0 ∧ f (xx v1 q) = Sum.inl b0) ∨
      (∃ p a0, FirstU v1 p ∧ f (uu v1 p) = Sum.inl a0 ∧ (∀ q' b', ¬ Early π v1 p q' b') ∧
        π a0 (xx v1 p) ≠ 0 ∧ LastQ line (xx v1) p (π a0 (xx v1 p)) q ∧
        f (xx v1 q) = Sum.inl b0 ∧ yy v1 p a0 ≠ yb v1 q (Sum.inl b0 : Kg ⊕ Ko)))
    (n2 : ((∀ p, uu v2 p = 0) ∧ xx v2 q ≠ 0 ∧ f (xx v2 q) = Sum.inl b0) ∨
      (∃ p a0, FirstU v2 p ∧ f (uu v2 p) = Sum.inl a0 ∧ (∀ q' b', ¬ Early π v2 p q' b') ∧
        π a0 (xx v2 p) ≠ 0 ∧ LastQ line (xx v2) p (π a0 (xx v2 p)) q ∧
        f (xx v2 q) = Sum.inl b0 ∧ yy v2 p a0 ≠ yb v2 q (Sum.inl b0 : Kg ⊕ Ko)))
    (e3 : ∃ p, FirstU v3 p ∧ Early π v3 p q b0 ∧
      ∀ q' b', Early π v3 p q' b' → q < q' ∨ (q = q' ∧ b0 ≤ b')) : False := by
  obtain ⟨p3, F3, E3, M3⟩ := e3
  have hq3 : q ≤ p3 := E3.1
  rcases n1 with ⟨u1, -, -⟩ | ⟨p1, a1, F1, fa1, -, w1, L1, -, Y1⟩ <;>
    rcases n2 with ⟨u2, -, -⟩ | ⟨p2, a2, F2, fa2, -, w2, L2, -, Y2⟩
  · exact F3.1 (vec_third_zero (uu_sum hs p3) (u1 p3) (u2 p3))
  · -- v1 has u = 0, v2 has first point p2 < q
    have h := uu_sum hs p2
    rw [u1 p2, zero_add, F3.2 p2 (lt_of_lt_of_le L2.1 hq3), add_zero] at h
    exact F2.1 h
  · have h := uu_sum hs p1
    rw [u2 p1, add_zero, F3.2 p1 (lt_of_lt_of_le L1.1 hq3), add_zero] at h
    exact F1.1 h
  · rcases lt_trichotomy p1 p2 with h12 | h12 | h12
    · have h := uu_sum hs p1
      rw [F2.2 p1 h12, add_zero, F3.2 p1 (lt_of_lt_of_le L1.1 hq3), add_zero] at h
      exact F1.1 h
    · subst h12
      have hpq : p1 < q := L1.1
      have hu3 : uu v3 p1 = 0 := F3.2 p1 (lt_of_lt_of_le hpq hq3)
      have hu12 : uu v1 p1 = uu v2 p1 := by
        have h := uu_sum hs p1
        rw [hu3, add_zero] at h
        exact z2_eq_of_add h
      have ha : a1 = a2 := by
        have := fa1.symm.trans (hu12 ▸ fa2)
        exact Sum.inl_injective this
      subst ha
      have hw : π a1 (xx v1 p1) = π a1 (xx v2 p1) :=
        hgeo q p1 _ _ (ne_of_gt hpq) L1.2.1 L2.2.1
      have hx3 : π a1 (xx v3 p1) = 0 := by
        have h := xx_sum hs p1
        rw [z2_third h, map_add, ← hw, ← map_add, z2_add_self, map_zero]
      have hy3 : yy v3 p1 a1 ≠ 0 := by
        have s1 := yy_sum hs p1 a1
        have s2 := yy_sum hs q b0
        have e := E3.2.2
        simp only [yb] at Y1 Y2
        revert Y1 Y2 e s1 s2
        generalize yy v1 p1 a1 = A; generalize yy v2 p1 a1 = B'
        generalize yy v3 p1 a1 = C; generalize yy v1 q b0 = A'
        generalize yy v2 q b0 = B''; generalize yy v3 q b0 = C'
        revert A B' C A' B'' C'
        decide
      rcases M3 p1 a1 ⟨le_trans hpq.le hq3, hx3, hy3⟩ with h | ⟨h, _⟩
      · exact absurd (lt_trans h hpq) (lt_irrefl _)
      · subst h; exact absurd hpq (lt_irrefl _)
    · have h := uu_sum hs p2
      rw [F1.2 p2 h12, zero_add, F3.2 p2 (lt_of_lt_of_le L2.1 hq3), add_zero] at h
      exact F2.1 h

lemma sf_X (hf : SF f) (hpj : ∀ v, v ≠ 0 → ∀ a, f v = Sum.inl a → π a v ≠ 0)
    (hgeo : ∀ p q : P, ∀ w w' : D, p ≠ q → line p w = line q w →
      line p w' = line q w' → w = w')
    {v1 v2 v3 : J P I Kg → ZMod 2} (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) (h3 : v3 ≠ 0)
    (hs : v1 + v2 + v3 = 0) {q : P} {b : Kg ⊕ Ko}
    (H1 : fcol f π line v1 = Xcol q b) (H2 : fcol f π line v2 = Xcol q b)
    (H3 : fcol f π line v3 = Xcol q b) : False := by
  -- reduce each vector to: early, or non-early (with x_q ≠ 0 and f x_q = b)
  have red : ∀ {v : J P I Kg → ZMod 2}, v ≠ 0 → fcol f π line v = Xcol q b →
      (∃ p b0, FirstU v p ∧ b = Sum.inl b0 ∧ Early π v p q b0 ∧
        ∀ q' b', Early π v p q' b' → q < q' ∨ (q = q' ∧ b0 ≤ b')) ∨
      (xx v q ≠ 0 ∧ f (xx v q) = b ∧
        (((∀ p, uu v p = 0) ∧ xx v q ≠ 0 ∧ f (xx v q) = b) ∨
        (∃ p a0, FirstU v p ∧ f (uu v p) = Sum.inl a0 ∧ (∀ q' b', ¬ Early π v p q' b') ∧
          π a0 (xx v p) ≠ 0 ∧ LastQ line (xx v) p (π a0 (xx v p)) q ∧ f (xx v q) = b ∧
          yy v p a0 ≠ yb v q b))) := by
    intro v hv H
    rcases char_X hv H with A | E | C
    · exact Or.inr ⟨A.2.1, A.2.2, Or.inl A⟩
    · exact Or.inl E
    · obtain ⟨p, a0, F, fa, ne, w, L, fq, Y⟩ := C
      exact Or.inr ⟨L.2.2.1, fq, Or.inr ⟨p, a0, F, fa, ne, w, L, fq, Y⟩⟩
  rcases red h1 H1 with E1 | N1 <;> rcases red h2 H2 with E2 | N2 <;>
    rcases red h3 H3 with E3 | N3
  · obtain ⟨_, b1, -, hb1, ⟨-, -, y1⟩, -⟩ := E1
    obtain ⟨_, b2, -, hb2, ⟨-, -, y2⟩, -⟩ := E2
    obtain ⟨_, b3, -, hb3, ⟨-, -, y3⟩, -⟩ := E3
    rw [hb1] at hb2 hb3
    cases hb2; cases hb3
    exact z2_three_ne _ _ _ y1 y2 y3 (yy_sum hs q b1)
  · obtain ⟨_, b1, -, hb1, ⟨-, p1, -⟩, -⟩ := E1
    obtain ⟨_, b2, -, hb2, ⟨-, p2, -⟩, -⟩ := E2
    rw [hb1] at hb2; cases hb2
    apply hpj _ N3.1 b1 (N3.2.1.trans hb1)
    rw [z2_third (xx_sum hs q), map_add, p1, p2, add_zero]
  · obtain ⟨_, b1, -, hb1, ⟨-, p1, -⟩, -⟩ := E1
    obtain ⟨_, b3, -, hb3, ⟨-, p3, -⟩, -⟩ := E3
    rw [hb1] at hb3; cases hb3
    apply hpj _ N2.1 b1 (N2.2.1.trans hb1)
    rw [z2_third (xx_sum (perm132 hs) q), map_add, p1, p3, add_zero]
  · obtain ⟨p1, b1, F1, hb1, E1', M1⟩ := E1
    subst hb1
    exact sf_X_one hgeo (perm231 hs) N2.2.2 N3.2.2 ⟨p1, F1, E1', M1⟩
  · obtain ⟨_, b2, -, hb2, ⟨-, p2, -⟩, -⟩ := E2
    obtain ⟨_, b3, -, hb3, ⟨-, p3, -⟩, -⟩ := E3
    rw [hb2] at hb3; cases hb3
    apply hpj _ N1.1 b2 (N1.2.1.trans hb2)
    rw [z2_third (xx_sum (perm231 hs) q), map_add, p2, p3, add_zero]
  · obtain ⟨p2, b2, F2, hb2, E2', M2⟩ := E2
    subst hb2
    exact sf_X_one hgeo (perm132 hs) N1.2.2 N3.2.2 ⟨p2, F2, E2', M2⟩
  · obtain ⟨p3, b3, F3, hb3, E3', M3⟩ := E3
    subst hb3
    exact sf_X_one hgeo hs N1.2.2 N2.2.2 ⟨p3, F3, E3', M3⟩
  · exact hf _ _ _ N1.1 N2.1 N3.1 (xx_sum hs q) (N1.2.1.trans N2.2.1.symm)
      (N2.2.1.trans N3.2.1.symm)

/-! The `E` colours. -/

lemma first_min {v1 v2 v3 : J P I Kg → ZMod 2} (hs : v1 + v2 + v3 = 0) {p1 p2 p3 : P}
    (F1 : FirstU v1 p1) (F2 : FirstU v2 p2) (F3 : FirstU v3 p3) (h2 : p1 < p2) (h3 : p1 < p3) :
    False :=
  vec_first_ne (uu_sum hs p1) F1.1 (F2.2 p1 h2) (F3.2 p1 h3)

lemma sf_E_two {v1 v2 v3 : J P I Kg → ZMod 2} (hs : v1 + v2 + v3 = 0) {w : D} {c : Cl} {a0 : Kg}
    {p p' : P} (hpp : p < p')
    (c1 : FirstU v1 p ∧ f (uu v1 p) = Sum.inl a0 ∧ w = π a0 (xx v1 p) ∧ w ≠ 0 ∧ c = line p w ∧
      ∀ q, p < q → line q w = line p w → xx v1 q = 0)
    (c2 : FirstU v2 p ∧ f (uu v2 p) = Sum.inl a0 ∧ w = π a0 (xx v2 p) ∧ w ≠ 0 ∧ c = line p w ∧
      ∀ q, p < q → line q w = line p w → xx v2 q = 0)
    (c3 : FirstU v3 p' ∧ f (uu v3 p') = Sum.inl a0 ∧ w = π a0 (xx v3 p') ∧ w ≠ 0 ∧
      c = line p' w ∧ ∀ q, p' < q → line q w = line p' w → xx v3 q = 0) : False := by
  have hl : line p' w = line p w := c3.2.2.2.2.1.symm.trans c1.2.2.2.2.1
  have x1 := c1.2.2.2.2.2 p' hpp hl
  have x2 := c2.2.2.2.2.2 p' hpp hl
  have x3 := vec_third_zero (xx_sum hs p') x1 x2
  apply c3.2.2.2.1
  rw [c3.2.2.1, x3, map_zero]

lemma sf_E (hf : SF f) {v1 v2 v3 : J P I Kg → ZMod 2}
    (hs : v1 + v2 + v3 = 0) {w : D} {c : Cl} {a0 : Kg}
    (H1 : fcol f π line v1 = Ecol w c a0) (H2 : fcol f π line v2 = Ecol w c a0)
    (H3 : fcol f π line v3 = Ecol w c a0) : False := by
  obtain ⟨p1, c1⟩ := char_E H1
  obtain ⟨p2, c2⟩ := char_E H2
  obtain ⟨p3, c3⟩ := char_E H3
  rcases lt_trichotomy p1 p2 with h12 | h12 | h12 <;>
    rcases lt_trichotomy p1 p3 with h13 | h13 | h13
  · exact first_min hs c1.1 c2.1 c3.1 h12 h13
  · subst h13; exact sf_E_two (perm132 hs) h12 c1 c3 c2
  · exact first_min (perm312 hs) c3.1 c1.1 c2.1 h13 (lt_trans h13 h12)
  · subst h12; exact sf_E_two hs h13 c1 c2 c3
  · subst h12 h13
    exact hf _ _ _ c1.1.1 c2.1.1 c3.1.1 (uu_sum hs p1) (c1.2.1.trans c2.2.1.symm)
      (c2.2.1.trans c3.2.1.symm)
  · subst h12; exact first_min (perm312 hs) c3.1 c1.1 c2.1 h13 h13
  · exact first_min (perm213 hs) c2.1 c1.1 c3.1 h12 (lt_trans h12 h13)
  · subst h13; exact first_min (perm213 hs) c2.1 c1.1 c3.1 h12 h12
  · rcases lt_trichotomy p2 p3 with h23 | h23 | h23
    · exact first_min (perm213 hs) c2.1 c1.1 c3.1 h12 h23
    · subst h23; exact sf_E_two (perm231 hs) h12 c2 c3 c1
    · exact first_min (perm312 hs) c3.1 c1.1 c2.1 h13 h23

theorem fcol_sf (hf : SF f) (hpj : ∀ v, v ≠ 0 → ∀ a, f v = Sum.inl a → π a v ≠ 0)
    (hgeo : ∀ p q : P, ∀ w w' : D, p ≠ q → line p w = line q w →
      line p w' = line q w' → w = w') : SF (fcol f π line) := by
  intro v1 v2 v3 h1 h2 h3 hs e12 e23
  rcases col_cases (fcol f π line v1) with ⟨p, a, H⟩ | ⟨q, b, H⟩ | ⟨w, c, a, H⟩
  · exact sf_U hf h1 h2 h3 hs H (e12.symm.trans H) (e23.symm.trans (e12.symm.trans H))
  · exact sf_X hf hpj hgeo h1 h2 h3 hs H (e12.symm.trans H) (e23.symm.trans (e12.symm.trans H))
  · exact sf_E hf hs H (e12.symm.trans H) (e23.symm.trans (e12.symm.trans H))

end step


/-! ## Certificates, the concrete step, and the iteration -/

section iterate

open Classical

/-- A sum-free colouring of `𝔽₂^m \ {0}` with at most `k` colours, `g` of which come with a
projection to a group of size at most `d` that does not vanish on the colour class. -/
def GoodN (m k g d : ℕ) : Prop :=
  ∃ (I Kg Ko D : Type) (_ : Fintype I) (_ : Fintype Kg) (_ : LinearOrder Kg) (_ : Nonempty Kg)
    (_ : Fintype Ko) (_ : AddCommGroup D) (_ : Fintype D)
    (f : (I → ZMod 2) → Kg ⊕ Ko) (π : Kg → (I → ZMod 2) →+ D),
    Fintype.card I = m ∧ Fintype.card Kg = g ∧ Fintype.card Kg + Fintype.card Ko ≤ k ∧
    Fintype.card D ≤ d ∧ SF f ∧ (∀ v, v ≠ 0 → ∀ a, f v = Sum.inl a → π a v ≠ 0)

lemma goodN_base : GoodN 1 1 1 2 := by
  refine ⟨Unit, Unit, Empty, ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun _ => Sum.inl (),
    fun _ => Pi.evalAddMonoidHom (fun _ : Unit => ZMod 2) (), by simp, by simp, by simp,
    by simp [ZMod.card], ?_, ?_⟩
  · have key : ∀ a : Unit → ZMod 2, a ≠ 0 → a () ≠ 0 := fun a ha h0 =>
      ha (funext fun u => by cases u; exact h0)
    intro a b c ha hb hc hs _ _
    exact z2_three_ne _ _ _ (key a ha) (key b hb) (key c hc) (congrFun hs ())
  · intro v hv a _ h0
    exact hv (funext fun u => by cases u; exact h0)

section newpi
variable {I Kg D P : Type} [AddCommGroup D]

def piU (π : Kg → (I → ZMod 2) →+ D) (p : P) (a : Kg) : (J P I Kg → ZMod 2) →+ D × ZMod 2 where
  toFun v := (π a (uu v p), yy v p a)
  map_zero' := by
    show (π a (uu (0 : J P I Kg → ZMod 2) p), yy (0 : J P I Kg → ZMod 2) p a) = 0
    rw [show uu (0 : J P I Kg → ZMod 2) p = 0 from rfl, map_zero]; rfl
  map_add' v w := by
    show (π a (uu (v + w) p), yy (v + w) p a) = (π a (uu v p), yy v p a) + (π a (uu w p), yy w p a)
    rw [show uu (v + w) p = uu v p + uu w p from rfl, map_add]; rfl

def piX (π : Kg → (I → ZMod 2) →+ D) (p : P) (a : Kg) : (J P I Kg → ZMod 2) →+ D × ZMod 2 where
  toFun v := (π a (xx v p), yy v p a)
  map_zero' := by
    show (π a (xx (0 : J P I Kg → ZMod 2) p), yy (0 : J P I Kg → ZMod 2) p a) = 0
    rw [show xx (0 : J P I Kg → ZMod 2) p = 0 from rfl, map_zero]; rfl
  map_add' v w := by
    show (π a (xx (v + w) p), yy (v + w) p a) = (π a (xx v p), yy v p a) + (π a (xx w p), yy w p a)
    rw [show xx (v + w) p = xx v p + xx w p from rfl, map_add]; rfl

def piNew (π : Kg → (I → ZMod 2) →+ D) : KG' P Kg → (J P I Kg → ZMod 2) →+ D × ZMod 2
  | Sum.inl (p, a) => piU π p a
  | Sum.inr (p, a) => piX π p a

end newpi

lemma pair_ne_left {D : Type} [AddCommGroup D] {x : D} {y : ZMod 2} (h : x ≠ 0) : (x, y) ≠ 0 :=
  fun h0 => h (congrArg Prod.fst h0)
lemma pair_ne_right {D : Type} [AddCommGroup D] {x : D} {y : ZMod 2} (h : y ≠ 0) : (x, y) ≠ 0 :=
  fun h0 => h (congrArg Prod.snd h0)

theorem goodN_step {m k g d : ℕ} (h : GoodN m k g d) (L : ℕ) (hL : L.Prime) (hdL : d ≤ L) :
    GoodN (L * L * (2 * m + g)) (2 * (L * L) * k + d * L * g) (2 * (L * L) * g) (2 * d) := by
  obtain ⟨I, Kg, Ko, D, iI, iKg, oKg, nKg, iKo, gD, iD, f, π, hI, hKg, hK, hD, hsf, hpj⟩ := h
  have : Fact L.Prime := ⟨hL⟩
  have : NeZero L := ⟨hL.ne_zero⟩
  let oP : LinearOrder (ZMod L × ZMod L) :=
    LinearOrder.lift' (Fintype.equivFin (ZMod L × ZMod L)) (Fintype.equivFin _).injective
  have : Nonempty (ZMod L × ZMod L) := ⟨(0, 0)⟩
  obtain ⟨φ⟩ : Nonempty (D ↪ ZMod L) :=
    Function.Embedding.nonempty_of_card_le (by rw [ZMod.card]; omega)
  let line : ZMod L × ZMod L → D → ZMod L := fun p w => p.2 - φ w * p.1
  have hgeo : ∀ p q : ZMod L × ZMod L, ∀ w w' : D, p ≠ q → line p w = line q w →
      line p w' = line q w' → w = w' := by
    intro p q w w' hpq h1 h2
    simp only [line] at h1 h2
    have e : (φ w - φ w') * (p.1 - q.1) = 0 := by linear_combination h2 - h1
    rcases mul_eq_zero.1 e with e1 | e1
    · exact φ.injective (sub_eq_zero.1 e1)
    · exfalso
      have e2 : p.1 = q.1 := sub_eq_zero.1 e1
      apply hpq
      refine Prod.ext e2 ?_
      rw [e2] at h1
      linear_combination h1
  let oK : LinearOrder (KG' (ZMod L × ZMod L) Kg) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  refine ⟨J (ZMod L × ZMod L) I Kg, KG' (ZMod L × ZMod L) Kg, KO' (ZMod L × ZMod L) Kg Ko D (ZMod L),
    D × ZMod 2, inferInstance, inferInstance, oK, ⟨Sum.inl ((0, 0), Classical.arbitrary Kg)⟩,
    inferInstance, inferInstance, inferInstance,
    fcol f π line, piNew π, ?_, ?_, ?_, ?_, fcol_sf hsf hpj hgeo, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, hI, hKg]; ring
  · simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, hKg]; ring
  · simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card]
    have h1 : 2 * (L * L) * (Fintype.card Kg + Fintype.card Ko) ≤ 2 * (L * L) * k :=
      Nat.mul_le_mul_left _ hK
    have h2 : Fintype.card D * L * Fintype.card Kg ≤ d * L * g := by
      rw [hKg]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD)
    have e : L * L * Fintype.card Kg + L * L * Fintype.card Kg +
        (L * L * Fintype.card Ko + (L * L * Fintype.card Ko + Fintype.card D * (L * Fintype.card Kg)))
        = 2 * (L * L) * (Fintype.card Kg + Fintype.card Ko) + Fintype.card D * L * Fintype.card Kg := by
      ring
    rw [e]; exact Nat.add_le_add h1 h2
  · simp only [Fintype.card_prod, ZMod.card]; omega
  · intro v hv a' H
    rcases a' with ⟨p, a⟩ | ⟨q, b⟩
    · have H' : fcol f π line v = Ucol p (Sum.inl a) := H
      show (π a (uu v p), yy v p a) ≠ 0
      rcases char_U hv H' with ⟨_, _, a0, ha, hy, _⟩ | ⟨F, fa, _, _⟩
      · cases ha; exact pair_ne_right hy
      · exact pair_ne_left (hpj _ F.1 a fa)
    · have H' : fcol f π line v = Xcol q (Sum.inl b) := H
      show (π b (xx v q), yy v q b) ≠ 0
      rcases char_X hv H' with ⟨_, hx, fx⟩ | ⟨p, b0, _, hb, E, _⟩ | ⟨p, a0, _, _, _, _, Lq, fx, _⟩
      · exact pair_ne_left (hpj _ hx b fx)
      · cases hb; exact pair_ne_right E.2.2
      · exact pair_ne_left (hpj _ Lq.2.2.1 b fx)

lemma goodN_iter (R : ℕ) (hR : 1 ≤ R) : ∀ n ≤ R, ∃ m k g, GoodN m k g (2 ^ (n + 1)) ∧
    2 * m = (n + 2) * g ∧ 2 * R * k ≤ (2 * R + n) * g := by
  intro n
  induction n with
  | zero => intro _; exact ⟨1, 1, 1, goodN_base, by ring, by ring_nf; omega⟩
  | succ n ih =>
    intro hn
    obtain ⟨m, k, g, hG, hm, hk⟩ := ih (by omega)
    obtain ⟨L, hL1, hL⟩ := Nat.exists_infinite_primes (R * 2 ^ (n + 1))
    have hdL : 2 ^ (n + 1) ≤ L := by
      have h0 := Nat.mul_le_mul_right (2 ^ (n + 1)) hR
      rw [one_mul] at h0
      exact Nat.le_trans h0 hL1
    have hS := goodN_step hG L hL hdL
    refine ⟨L * L * (2 * m + g), 2 * (L * L) * k + 2 ^ (n + 1) * L * g, 2 * (L * L) * g, ?_, ?_, ?_⟩
    · rw [show 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) by ring]; exact hS
    · have e : 2 * (L * L * (2 * m + g)) = L * L * (2 * (2 * m) + 2 * g) := by ring
      rw [e, hm]; ring
    · have a1 : 2 * (L * L) * (2 * R * k) ≤ 2 * (L * L) * ((2 * R + n) * g) :=
        Nat.mul_le_mul_left _ hk
      have a2 : (R * 2 ^ (n + 1)) * (2 * L * g) ≤ L * (2 * L * g) := Nat.mul_le_mul_right _ hL1
      have e1 : 2 * R * (2 * (L * L) * k + 2 ^ (n + 1) * L * g)
          = 2 * (L * L) * (2 * R * k) + (R * 2 ^ (n + 1)) * (2 * L * g) := by ring
      have e2 : (2 * R + (n + 1)) * (2 * (L * L) * g)
          = 2 * (L * L) * ((2 * R + n) * g) + L * (2 * L * g) := by ring
      rw [e1, e2]; exact Nat.add_le_add a1 a2

theorem binary_unbounded (N : ℕ) : ∃ m t : ℕ, 1 ≤ m ∧ N * t ≤ m ∧
    ∃ (K : Type) (_ : Fintype K) (f : (Fin m → ZMod 2) → K), Fintype.card K ≤ t ∧ SF f := by
  obtain ⟨m, k, g, hG, hm, hk⟩ := goodN_iter (3 * N + 1) (by omega) (3 * N + 1) le_rfl
  obtain ⟨I, Kg, Ko, D, iI, iKg, oKg, nKg, iKo, gD, iD, f, π, hI, hKg, hK, hD, hsf, hpj⟩ := hG
  have hg : 1 ≤ g := hKg ▸ Fintype.card_pos
  have hk2 : 2 * k ≤ 3 * g := by
    have h3 : (3 * N + 1) * (2 * k) ≤ (3 * N + 1) * (3 * g) := by
      have e1 : (3 * N + 1) * (2 * k) = 2 * (3 * N + 1) * k := by ring
      have e2 : (2 * (3 * N + 1) + (3 * N + 1)) * g = (3 * N + 1) * (3 * g) := by ring
      rw [e1, ← e2]; exact hk
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have hmk : N * k ≤ m := by
    have h4 : (3 * N + 3) * (2 * k) ≤ (3 * N + 3) * (3 * g) := Nat.mul_le_mul_left _ hk2
    have e3 : (3 * N + 3) * (3 * g) = 3 * (2 * m) := by rw [hm]; ring
    have h5 : 6 * (N * k) ≤ 6 * m := by nlinarith
    exact Nat.le_of_mul_le_mul_left h5 (by norm_num)
  have hm1 : 1 ≤ m := by
    have h7 : g ≤ (3 * N + 1 + 2) * g := Nat.le_mul_of_pos_left g (by omega)
    omega
  refine ⟨m, k, hm1, hmk, Kg ⊕ Ko, inferInstance,
    fun v => f (v ∘ (Fintype.equivFinOfCardEq hI).symm.symm), by rw [Fintype.card_sum]; exact hK, ?_⟩
  set e : I ≃ Fin m := Fintype.equivFinOfCardEq hI
  have ne : ∀ v : Fin m → ZMod 2, v ≠ 0 → v ∘ e.symm.symm ≠ 0 := by
    intro v hv h0
    apply hv
    funext i
    have := congrFun h0 (e.symm i)
    simpa using this
  intro a b c ha hb hc hs h1 h2
  refine hsf _ _ _ (ne a ha) (ne b hb) (ne c hc) ?_ h1 h2
  funext i
  have := congrFun hs (e i)
  simpa using this

end iterate

end SchurKorsky

theorem BR.solution : ¬ Boundless.Problems.Curated.SchurNumbersExponential.Goal :=
  SchurKorsky.not_goal_of SchurKorsky.binary_unbounded
