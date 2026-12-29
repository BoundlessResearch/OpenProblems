import Boundless.Problems.Curated.AbelianDifferenceSetMultiplier
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Bitwise

/-!
A `(765, 192, 48)` difference set in `Z₃ × Z₃ × Z₈₅` for which `2` is not a numerical multiplier,
although `2` divides `n = 144` and is coprime to `v = 765` (Feng, Kang, Kölsch, Schmidt and Xiang,
arXiv:2612.09665, Section 2; Kölsch, arXiv:2612.07668). It refutes the multiplier conjecture with
`n₁ = t = 2`.

Elements `(x₀, x₁, c)` are coded by `255 x₀ + 85 x₁ + c ∈ [0, 765)`; bit `i` of `mask` says whether
code `i` lies in `D`. The finite checks run on codes in the kernel; the rest transfers them to the
group.
-/

open Boundless.Problems.Curated.AbelianDifferenceSetMultiplier

namespace MultiplierCounterexample

/-! ### Computation on codes -/

@[irreducible] def mask : ℕ := 823386409086646327154439369113967537482076873612742240429998679322232749793377109837630226484251279099881212990158895636784671352459648829145891214655894430511453531658945104632279359487388958766084686940193597388840939469775122

def memN (i : ℕ) : Bool := Nat.testBit mask i

def c0 (i : ℕ) : ℕ := i / 255
def c1 (i : ℕ) : ℕ := i / 85 % 3
def c2 (i : ℕ) : ℕ := i % 85

def code (a b c : ℕ) : ℕ := a * 255 + b * 85 + c

/-- Code of `x - y` from the codes of `x` and `y`. -/
def subN (i j : ℕ) : ℕ :=
  code ((3 - c0 j + c0 i) % 3) ((3 - c1 j + c1 i) % 3) ((85 - c2 j + c2 i) % 85)

/-- Code of `x + x` from the code of `x`. -/
def dblN (i : ℕ) : ℕ := code ((c0 i + c0 i) % 3) ((c1 i + c1 i) % 3) ((c2 i + c2 i) % 85)

/-- The codes of the elements of `D`. -/
def DN : Finset ℕ := (Finset.range 765).filter fun i => memN i = true

def diffOK (g : ℕ) : Bool :=
  g == 0 || decide ((DN.filter fun i => memN (subN i g) = true).card = 48)

def multOK (g : ℕ) : Bool := decide (∃ u ∈ DN, memN (subN (dblN u) g) = false)

theorem check_card : DN.card = 192 := by decide +kernel

theorem check_diff0 : (List.range' 0 255).all diffOK = true := by decide +kernel
theorem check_diff1 : (List.range' 255 255).all diffOK = true := by decide +kernel
theorem check_diff2 : (List.range' 510 255).all diffOK = true := by decide +kernel

theorem check_mult0 : (List.range' 0 255).all multOK = true := by decide +kernel
theorem check_mult1 : (List.range' 255 255).all multOK = true := by decide +kernel
theorem check_mult2 : (List.range' 510 255).all multOK = true := by decide +kernel

theorem all_of_ranges {f : ℕ → Bool} (h0 : (List.range' 0 255).all f = true)
    (h1 : (List.range' 255 255).all f = true) (h2 : (List.range' 510 255).all f = true)
    (g : ℕ) (hg : g < 765) : f g = true := by
  rw [List.all_eq_true] at h0 h1 h2
  by_cases a : g < 255
  · exact h0 g (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases b : g < 510
  · exact h1 g (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact h2 g (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem diffOK_of_lt (g : ℕ) (hg : g < 765) : diffOK g = true :=
  all_of_ranges check_diff0 check_diff1 check_diff2 g hg

theorem multOK_of_lt (g : ℕ) (hg : g < 765) : multOK g = true :=
  all_of_ranges check_mult0 check_mult1 check_mult2 g hg

/-! ### The group and the coding -/

abbrev G := Multiplicative (Fin 3 × Fin 3 × Fin 85)

def enc (g : G) : ℕ :=
  code (Multiplicative.toAdd g).1.val (Multiplicative.toAdd g).2.1.val
    (Multiplicative.toAdd g).2.2.val

def dec (i : ℕ) : G :=
  Multiplicative.ofAdd (⟨c0 i % 3, Nat.mod_lt _ (by decide)⟩, ⟨c1 i % 3, Nat.mod_lt _ (by decide)⟩,
    ⟨c2 i % 85, Nat.mod_lt _ (by decide)⟩)

theorem enc_lt (g : G) : enc g < 765 := by
  have h1 := (Multiplicative.toAdd g).1.isLt
  have h2 := (Multiplicative.toAdd g).2.1.isLt
  have h3 := (Multiplicative.toAdd g).2.2.isLt
  unfold enc code
  omega

theorem dec_enc (g : G) : dec (enc g) = g := by
  apply Multiplicative.toAdd.injective
  have h1 := (Multiplicative.toAdd g).1.isLt
  have h2 := (Multiplicative.toAdd g).2.1.isLt
  have h3 := (Multiplicative.toAdd g).2.2.isLt
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
    simp only [dec, enc, toAdd_ofAdd, c0, c1, c2, code] <;> omega

theorem enc_dec (i : ℕ) (hi : i < 765) : enc (dec i) = i := by
  simp only [enc, dec, toAdd_ofAdd, c0, c1, c2, code]
  omega

theorem c0_code (a b c : ℕ) (hb : b < 3) (hc : c < 85) : c0 (code a b c) = a := by
  unfold c0 code; omega

theorem c1_code (a b c : ℕ) (hb : b < 3) (hc : c < 85) : c1 (code a b c) = b := by
  unfold c1 code; omega

theorem c2_code (a b c : ℕ) (hc : c < 85) : c2 (code a b c) = c := by
  unfold c2 code; omega

theorem enc_eq (g : G) : enc g = code (Multiplicative.toAdd g).1.val (Multiplicative.toAdd g).2.1.val
    (Multiplicative.toAdd g).2.2.val := rfl

theorem c0_enc (g : G) : c0 (enc g) = (Multiplicative.toAdd g).1.val :=
  c0_code _ _ _ (Multiplicative.toAdd g).2.1.isLt (Multiplicative.toAdd g).2.2.isLt

theorem c1_enc (g : G) : c1 (enc g) = (Multiplicative.toAdd g).2.1.val :=
  c1_code _ _ _ (Multiplicative.toAdd g).2.1.isLt (Multiplicative.toAdd g).2.2.isLt

theorem c2_enc (g : G) : c2 (enc g) = (Multiplicative.toAdd g).2.2.val :=
  c2_code _ _ _ (Multiplicative.toAdd g).2.2.isLt

theorem enc_div (a b : G) : enc (a * b⁻¹) = subN (enc a) (enc b) := by
  rw [subN, c0_enc, c0_enc, c1_enc, c1_enc, c2_enc, c2_enc, enc_eq, ← div_eq_mul_inv, toAdd_div]
  rfl

theorem enc_sq (u : G) : enc (u ^ 2) = dblN (enc u) := by
  rw [dblN, c0_enc, c1_enc, c2_enc, enc_eq, pow_two, toAdd_mul]
  rfl

theorem eq_one_of_enc (g : G) (h : enc g = 0) : g = 1 := by
  rw [← dec_enc g, h]
  decide

/-- The difference set. -/
def D : Finset G := Finset.univ.filter fun g => memN (enc g) = true

theorem mem_D (g : G) : g ∈ D ↔ memN (enc g) = true := by
  simp [D]

theorem mem_DN (i : ℕ) : i ∈ DN ↔ i < 765 ∧ memN i = true := by
  simp [DN]

theorem card_D : D.card = 192 := by
  rw [← check_card]
  refine Finset.card_nbij' enc dec ?_ ?_ ?_ ?_
  · intro g hg
    exact (mem_DN _).2 ⟨enc_lt g, (mem_D g).1 hg⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := (mem_DN i).1 hi
    exact (mem_D _).2 (by rw [enc_dec i h1]; exact h2)
  · intro g _
    exact dec_enc g
  · intro i hi
    exact enc_dec i ((mem_DN i).1 hi).1

set_option linter.constructorNameAsVariable false in
theorem count_eq (g : G) :
    ((Finset.univ : Finset (G × G)).filter fun p => p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 * p.2⁻¹ = g).card =
      (DN.filter fun i => memN (subN i (enc g)) = true).card := by
  have step1 :
      ((Finset.univ : Finset (G × G)).filter fun p => p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 * p.2⁻¹ = g).card =
        (D.filter fun d => d * g⁻¹ ∈ D).card := by
    refine Finset.card_nbij' Prod.fst (fun d => (d, d * g⁻¹)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨h1, h2, h3⟩ := hp
      refine ⟨h1, ?_⟩
      have : p.2 = p.1 * g⁻¹ := by
        rw [← h3, mul_inv_rev, inv_inv, mul_comm p.2, mul_inv_cancel_left]
      rw [← this]
      exact h2
    · intro d hd
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hd ⊢
      refine ⟨hd.1, hd.2, ?_⟩
      rw [mul_inv_rev, inv_inv, mul_comm g, mul_inv_cancel_left]
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
      obtain ⟨_, _, h3⟩ := hp
      refine Prod.ext rfl ?_
      show p.1 * g⁻¹ = p.2
      rw [← h3, mul_inv_rev, inv_inv, mul_comm p.2, mul_inv_cancel_left]
    · intro d _
      rfl
  rw [step1]
  refine Finset.card_nbij' enc dec ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hd ⊢
    refine ⟨(mem_DN _).2 ⟨enc_lt d, (mem_D d).1 hd.1⟩, ?_⟩
    rw [← enc_div]
    exact (mem_D _).1 hd.2
  · intro i hi
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi ⊢
    obtain ⟨h1, h2⟩ := (mem_DN i).1 hi.1
    refine ⟨(mem_D _).2 (by rw [enc_dec i h1]; exact h2), (mem_D _).2 ?_⟩
    rw [enc_div, enc_dec i h1]
    exact hi.2
  · intro d _
    exact dec_enc d
  · intro i hi
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi
    exact enc_dec i ((mem_DN i).1 hi.1).1

theorem isDiffSet_D : IsDiffSet D 192 48 := by
  refine ⟨card_D, fun g hg => ?_⟩
  have h := diffOK_of_lt (enc g) (enc_lt g)
  have hne : enc g ≠ 0 := fun h0 => hg (eq_one_of_enc g h0)
  unfold diffOK at h
  rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd h hne
  · convert (count_eq g).trans h

theorem val_nsmul {n : ℕ} [NeZero n] (x : Fin n) (m : ℕ) : ((m • x : Fin n) : ℕ) = (m * x.val) % n := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, Fin.val_add, ih, Nat.mod_add_mod, Nat.succ_mul]

theorem card_G : Fintype.card G = 765 := by
  rw [Fintype.card_multiplicative]
  simp

theorem isExponent_G : IsExponent G 255 := by
  refine ⟨by decide, fun g => ?_, fun m hm h => ?_⟩
  · apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
      simp only [Prod.smul_fst, Prod.smul_snd, val_nsmul, Prod.fst_zero, Prod.snd_zero,
        Fin.val_zero] <;> omega
  · have h0 := congrArg Multiplicative.toAdd
      (h (Multiplicative.ofAdd ((1 : Fin 3), (0 : Fin 3), (1 : Fin 85))))
    rw [toAdd_pow, toAdd_one, toAdd_ofAdd] at h0
    have ha := congrArg (fun x => (x.1 : Fin 3).val) h0
    have hc := congrArg (fun x => (x.2.2 : Fin 85).val) h0
    simp only [Prod.smul_fst, Prod.smul_snd, val_nsmul, Prod.fst_zero, Prod.snd_zero,
      Fin.val_zero, Fin.val_one] at ha hc
    omega

theorem not_multiplier (g : G) : D.image (fun d => d ^ 2) ≠ D.image (fun d => d * g) := by
  intro himg
  have h := multOK_of_lt (enc g) (enc_lt g)
  unfold multOK at h
  rw [decide_eq_true_eq] at h
  obtain ⟨u, hu, hmem⟩ := h
  obtain ⟨hu1, hu2⟩ := (mem_DN u).1 hu
  have hdD : dec u ∈ D := (mem_D _).2 (by rw [enc_dec u hu1]; exact hu2)
  have hsq : dec u ^ 2 ∈ D.image (fun d => d * g) := by
    rw [← himg]
    exact Finset.mem_image_of_mem _ hdD
  obtain ⟨x, hx, hxg⟩ := Finset.mem_image.1 hsq
  have hx' : x = dec u ^ 2 * g⁻¹ := eq_mul_inv_of_mul_eq hxg
  have hxm := (mem_D x).1 hx
  rw [hx', enc_div, enc_sq, enc_dec u hu1, hmem] at hxm
  exact Bool.false_ne_true hxm

end MultiplierCounterexample

open MultiplierCounterexample in
theorem BR.solution : ¬ Goal := by
  intro h
  obtain ⟨g, hg⟩ := h G D 192 48 255 2 2 isDiffSet_D (by decide) (by decide)
    (by rw [card_G]; decide) isExponent_G (by decide) (by decide)
    (by rw [card_G]; decide) (by rw [card_G]; decide)
    (fun p hp hpd => ⟨1, by rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hpd, pow_one]⟩)
  exact not_multiplier g (by convert hg)
