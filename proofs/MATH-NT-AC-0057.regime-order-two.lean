import Boundless.Problems.Curated.ErdosRenyiThinBasis
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

namespace MATHNTAC0057Proof

open Finset Classical

private lemma exists_pseq :
    ∃ p : ℕ → ℕ, p 0 = 11 ∧
      ∀ k : ℕ, Nat.Prime (p k) ∧ 11 ≤ p k ∧
        2 * p k < p (k + 1) ∧ p (k + 1) ≤ 4 * p k := by
  let step : {q : ℕ // Nat.Prime q ∧ 11 ≤ q} → {q : ℕ // Nat.Prime q ∧ 11 ≤ q} :=
    fun s =>
      let ex := Nat.exists_prime_lt_and_le_two_mul (2 * s.1) (by have := s.2.2; omega)
      ⟨Classical.choose ex, (Classical.choose_spec ex).1, by
        have h1 := s.2.2
        have h2 := (Classical.choose_spec ex).2.1
        omega⟩
  let seq : ℕ → {q : ℕ // Nat.Prime q ∧ 11 ≤ q} :=
    Nat.rec ⟨11, by decide⟩ (fun _ s => step s)
  refine ⟨fun k => (seq k).1, rfl, fun k => ?_⟩
  refine ⟨(seq k).2.1, (seq k).2.2, ?_, ?_⟩
  · have hk := (Classical.choose_spec
      (Nat.exists_prime_lt_and_le_two_mul (2 * (seq k).1)
        (by have := (seq k).2.2; omega))).2.1
    exact hk
  · have hk := (Classical.choose_spec
      (Nat.exists_prime_lt_and_le_two_mul (2 * (seq k).1)
        (by have := (seq k).2.2; omega))).2.2
    change (step (seq k)).1 ≤ 4 * (seq k).1
    dsimp only [step]
    omega

private noncomputable def pseq : ℕ → ℕ := Classical.choose exists_pseq

private lemma pseq_zero : pseq 0 = 11 := (Classical.choose_spec exists_pseq).1

private lemma pseq_prime (k : ℕ) : Nat.Prime (pseq k) :=
  ((Classical.choose_spec exists_pseq).2 k).1

private lemma pseq_ge (k : ℕ) : 11 ≤ pseq k :=
  ((Classical.choose_spec exists_pseq).2 k).2.1

private lemma pseq_step_lt (k : ℕ) : 2 * pseq k < pseq (k + 1) :=
  ((Classical.choose_spec exists_pseq).2 k).2.2.1

private lemma pseq_step_le (k : ℕ) : pseq (k + 1) ≤ 4 * pseq k :=
  ((Classical.choose_spec exists_pseq).2 k).2.2.2

private lemma pseq_add_ge (k m : ℕ) : 2 ^ m * pseq k ≤ pseq (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := pseq_step_lt (k + m)
    rw [show k + (m + 1) = k + m + 1 by omega]
    calc 2 ^ (m + 1) * pseq k = 2 * (2 ^ m * pseq k) := by ring
      _ ≤ 2 * pseq (k + m) := Nat.mul_le_mul_left 2 ih
      _ ≤ pseq (k + m + 1) := hstep.le

private lemma pseq_le_of_le {j k : ℕ} (h : j ≤ k) : pseq j ≤ pseq k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  calc pseq j = 1 * pseq j := (one_mul _).symm
    _ ≤ 2 ^ m * pseq j := Nat.mul_le_mul_right _ h1
    _ ≤ pseq (j + m) := pseq_add_ge j m

private lemma sum_pseq_lt (k : ℕ) : ∑ j ∈ Finset.range k, pseq j < pseq k := by
  induction k with
  | zero =>
    have h0 := pseq_ge 0
    simp
    omega
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep := pseq_step_lt k
    omega

private lemma sum_pseq_sq_le (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), pseq j ^ 2 ≤ 2 * pseq k ^ 2 := by
  induction k with
  | zero =>
    simp
    omega
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep : 2 * pseq k ≤ pseq (k + 1) := (pseq_step_lt k).le
    have hsq : 4 * pseq k ^ 2 ≤ pseq (k + 1) ^ 2 := by nlinarith
    nlinarith

private lemma two_ne_zero_zmod (p : ℕ) (hp : 11 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  have h2 : (2 : ZMod p).val = 2 := by
    rw [← Nat.cast_ofNat, ZMod.val_natCast_of_lt (by omega)]
  rw [h2, ZMod.val_zero] at hval
  omega

private noncomputable def sqFinset (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  let _ : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  Finset.univ.image (fun x : ZMod p => x ^ 2)

private noncomputable def nsqFinset (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  let _ : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  Finset.univ \ sqFinset p

private lemma zero_mem_sqFinset (p : ℕ) [Fact p.Prime] : (0 : ZMod p) ∈ sqFinset p := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩

private lemma card_sqFinset_and_nsq (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) :
    5 ≤ (sqFinset p \ {0}).card ∧ 5 ≤ (nsqFinset p).card ∧
      (sqFinset p \ {0}).card = (nsqFinset p).card := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp
  have hpart : (Finset.univ : Finset (ZMod p)).card =
      ∑ s ∈ sqFinset p,
        ((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = s)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun y : ZMod p => y ^ 2) (t := sqFinset p)]
    intro x _
    exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have h0_mem : (0 : ZMod p) ∈ sqFinset p := zero_mem_sqFinset p
  have hsplit := Finset.add_sum_erase (sqFinset p)
    (fun s => ((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = s)).card) h0_mem
  have h0_card :
      ((Finset.univ : Finset (ZMod p)).filter (fun y : ZMod p => y ^ 2 = 0)).card = 1 := by
    have hset :
        (Finset.univ : Finset (ZMod p)).filter (fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y
      simp
    rw [hset, Finset.card_singleton]
  have hs_card : ∀ s ∈ (sqFinset p).erase 0,
      ((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = s)).card = 2 := by
    intro s hs
    have hne0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
    have hmem : s ∈ sqFinset p := (Finset.mem_erase.mp hs).2
    dsimp only [sqFinset] at hmem
    rcases Finset.mem_image.mp hmem with ⟨x, _, rfl⟩
    have hx0 : x ≠ 0 := fun h => hne0 (by simp [h])
    have hx_neg : x ≠ -x := by
      intro h
      have h2x : (2 : ZMod p) * x = 0 := by
        calc (2 : ZMod p) * x = x + x := by ring
          _ = x + -x := by rw [← h]
          _ = 0 := add_neg_cancel x
      exact hx0 ((mul_eq_zero.mp h2x).resolve_left h2)
    have hset :
        (Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = x ^ 2) = {x, -x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hset, Finset.card_pair hx_neg]
  have hsum_er :
      ∑ s ∈ (sqFinset p).erase 0,
        ((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = s)).card =
      2 * ((sqFinset p).erase 0).card := by
    rw [Finset.sum_congr rfl hs_card, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hp_card : (Finset.univ : Finset (ZMod p)).card = p := ZMod.card p
  have hcard_er : 1 + 2 * ((sqFinset p).erase 0).card = p := by
    calc 1 + 2 * ((sqFinset p).erase 0).card
        = ((Finset.univ : Finset (ZMod p)).filter (fun y : ZMod p => y ^ 2 = 0)).card +
            ∑ s ∈ (sqFinset p).erase 0,
              ((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = s)).card := by
          rw [h0_card, hsum_er]
      _ = ∑ s ∈ sqFinset p,
            ((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = s)).card := hsplit
      _ = (Finset.univ : Finset (ZMod p)).card := hpart.symm
      _ = p := hp_card
  have hsq_card : (sqFinset p).card = ((sqFinset p).erase 0).card + 1 :=
    (Finset.card_erase_add_one h0_mem).symm
  have hnsq_card : (nsqFinset p).card = p - (sqFinset p).card := by
    dsimp only [nsqFinset]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card p]
  have her_card : (sqFinset p \ {0}).card = ((sqFinset p).erase 0).card := by
    rw [Finset.sdiff_singleton_eq_erase]
  omega

private lemma coeff_exists (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) :
    ∃ c3 c4 : ZMod p,
      c3 ≠ 0 ∧ c3 ≠ 1 ∧ c3 ≠ -1 ∧ c3 - 1 ∈ sqFinset p \ {0} ∧
      c4 ≠ 0 ∧ c4 ≠ 1 ∧ c4 ≠ -1 ∧ c4 ≠ c3 ∧ c4 - 1 ∈ nsqFinset p := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hcards := card_sqFinset_and_nsq p hp
  let f3 : Finset (ZMod p) := {-1, -2}
  have hf3 : f3.card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp [Finset.card_singleton])
  have hne3 : ((sqFinset p \ {0}) \ f3).Nonempty := by
    rw [← Finset.card_pos]
    have hsdiff := Finset.card_sdiff_add_card_inter (sqFinset p \ {0}) f3
    have hint : ((sqFinset p \ {0}) ∩ f3).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hf3
    omega
  rcases hne3 with ⟨d3, hd3⟩
  rw [Finset.mem_sdiff] at hd3
  have hd3_sq : d3 ∈ sqFinset p \ {0} := hd3.1
  have hd3_not : d3 ∉ f3 := hd3.2
  have hd3_ne0 : d3 ≠ 0 := by
    intro h; subst h; simp at hd3_sq
  have hd3_ne_m1 : d3 ≠ -1 := fun h => hd3_not (by simp [f3, h])
  have hd3_ne_m2 : d3 ≠ -2 := fun h => hd3_not (by simp [f3, h])
  let f4 : Finset (ZMod p) := {-1, -2, d3}
  have hf4 : f4.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _)
  have hne4 : (nsqFinset p \ f4).Nonempty := by
    rw [← Finset.card_pos]
    have hsdiff := Finset.card_sdiff_add_card_inter (nsqFinset p) f4
    have hint : (nsqFinset p ∩ f4).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hf4
    omega
  rcases hne4 with ⟨d4, hd4⟩
  rw [Finset.mem_sdiff] at hd4
  have hd4_nsq : d4 ∈ nsqFinset p := hd4.1
  have hd4_not : d4 ∉ f4 := hd4.2
  have hd4_ne0 : d4 ≠ 0 := by
    intro h; subst h
    rw [nsqFinset, Finset.mem_sdiff] at hd4_nsq
    exact hd4_nsq.2 (zero_mem_sqFinset p)
  have hd4_ne_m1 : d4 ≠ -1 := fun h => hd4_not (by simp [f4, h])
  have hd4_ne_m2 : d4 ≠ -2 := fun h => hd4_not (by simp [f4, h])
  have hd4_ne_d3 : d4 ≠ d3 := fun h => hd4_not (by simp [f4, h])
  refine ⟨1 + d3, 1 + d4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hd3_ne_m1 (eq_neg_of_add_eq_zero_right h)
  · intro h; apply hd3_ne0; linear_combination h
  · intro h
    have hsub : d3 = -2 := by linear_combination h
    exact hd3_ne_m2 hsub
  · have heq : 1 + d3 - 1 = d3 := by ring
    rw [heq]
    exact hd3_sq
  · intro h; exact hd4_ne_m1 (eq_neg_of_add_eq_zero_right h)
  · intro h; apply hd4_ne0; linear_combination h
  · intro h
    have hsub : d4 = -2 := by linear_combination h
    exact hd4_ne_m2 hsub
  · intro h; apply hd4_ne_d3; linear_combination h
  · have heq : 1 + d4 - 1 = d4 := by ring
    rw [heq]
    exact hd4_nsq

private noncomputable def c3Of (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) : ZMod p :=
  Classical.choose (coeff_exists p hp)

private noncomputable def c4Of (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) : ZMod p :=
  Classical.choose (Classical.choose_spec (coeff_exists p hp))

private noncomputable def coeff (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) : Fin 4 → ZMod p
  | 0 => 1
  | 1 => -1
  | 2 => c3Of p hp
  | 3 => c4Of p hp

private lemma coeff_ne_zero (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) (i : Fin 4) :
    coeff p hp i ≠ 0 := by
  have hs := Classical.choose_spec (Classical.choose_spec (coeff_exists p hp))
  fin_cases i
  · exact one_ne_zero
  · simp [coeff]
  · exact hs.1
  · exact hs.2.2.2.2.1

private lemma coeff_injective (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) :
    Function.Injective (coeff p hp) := by
  have hs := Classical.choose_spec (Classical.choose_spec (coeff_exists p hp))
  have h2 := two_ne_zero_zmod p hp
  have h1m1 : (1 : ZMod p) ≠ -1 := by
    intro h
    have : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [← h]
        _ = 0 := sub_self 1
    exact h2 this
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [coeff] at hij
  all_goals first
    | rfl
    | exact absurd hij h1m1
    | exact absurd hij.symm h1m1
    | exact absurd hij.symm hs.2.1
    | exact absurd hij hs.2.1
    | exact absurd hij.symm hs.2.2.1
    | exact absurd hij hs.2.2.1
    | exact absurd hij.symm hs.2.2.2.2.2.1
    | exact absurd hij hs.2.2.2.2.2.1
    | exact absurd hij.symm hs.2.2.2.2.2.2.1
    | exact absurd hij hs.2.2.2.2.2.2.1
    | exact absurd hij.symm hs.2.2.2.2.2.2.2.1
    | exact absurd hij hs.2.2.2.2.2.2.2.1

private lemma mul_d4_covers_nsq (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p)
    {b : ZMod p} (hb : b ∈ nsqFinset p) :
    ∃ x : ZMod p, (c4Of p hp - 1) * x ^ 2 = b := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hs := Classical.choose_spec (Classical.choose_spec (coeff_exists p hp))
  set d4 := c4Of p hp - 1
  have hd4_nsq : d4 ∈ nsqFinset p := hs.2.2.2.2.2.2.2.2
  have hd4_ne0 : d4 ≠ 0 := by
    intro h
    rw [nsqFinset, Finset.mem_sdiff] at hd4_nsq
    exact hd4_nsq.2 (h ▸ zero_mem_sqFinset p)
  have himg_sub : (sqFinset p \ {0}).image (fun s => d4 * s) ⊆ nsqFinset p := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨s, hs_mem, rfl⟩
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hs_mem
    have hs1 := hs_mem.1
    dsimp only [sqFinset] at hs1
    rcases Finset.mem_image.mp hs1 with ⟨u, _, rfl⟩
    have hu0 : u ≠ 0 := fun h => hs_mem.2 (by simp [h])
    rw [nsqFinset, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hsq => ?_⟩
    dsimp only [sqFinset] at hsq
    rcases Finset.mem_image.mp hsq with ⟨v, _, hv⟩
    have hd4_eq : d4 = (v / u) ^ 2 := by
      field_simp [hu0]
      exact hv.symm
    rw [nsqFinset, Finset.mem_sdiff] at hd4_nsq
    exact hd4_nsq.2 (Finset.mem_image.mpr ⟨v / u, Finset.mem_univ _, hd4_eq.symm⟩)
  have hcard_le : (nsqFinset p).card ≤ ((sqFinset p \ {0}).image (fun s => d4 * s)).card := by
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ hd4_ne0)]
    exact (card_sqFinset_and_nsq p hp).2.2.symm.le
  have himg_eq : (sqFinset p \ {0}).image (fun s => d4 * s) = nsqFinset p :=
    Finset.eq_of_subset_of_card_le himg_sub hcard_le
  have hb_img : b ∈ (sqFinset p \ {0}).image (fun s => d4 * s) := himg_eq ▸ hb
  rcases Finset.mem_image.mp hb_img with ⟨s, hs_mem, rfl⟩
  rw [Finset.mem_sdiff] at hs_mem
  have hs1 := hs_mem.1
  dsimp only [sqFinset] at hs1
  rcases Finset.mem_image.mp hs1 with ⟨u, _, rfl⟩
  exact ⟨u, rfl⟩

private lemma coeff_cover (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) (a b : ZMod p) :
    ∃ i ∈ ({0, 2, 3} : Finset (Fin 4)), ∃ x y : ZMod p,
      x + y = a ∧ coeff p hp i * x ^ 2 + coeff p hp 1 * y ^ 2 = b := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have h2 := two_ne_zero_zmod p hp
  have hs := Classical.choose_spec (Classical.choose_spec (coeff_exists p hp))
  by_cases ha : a ≠ 0
  · refine ⟨0, by decide, (b + a ^ 2) / (2 * a), a - (b + a ^ 2) / (2 * a), ?_, ?_⟩
    · ring
    · simp only [coeff, one_mul, neg_one_mul]
      field_simp [h2, ha]
      ring
  · push Not at ha
    subst ha
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨0, by decide, 0, 0, by ring, by simp⟩
    · by_cases hbsq : b ∈ sqFinset p
      · have hbsq' := hbsq
        dsimp only [sqFinset] at hbsq'
        rcases Finset.mem_image.mp hbsq' with ⟨u, _, rfl⟩
        have hd3_sq := hs.2.2.2.1
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hd3_sq
        have hd3_1 := hd3_sq.1
        dsimp only [sqFinset] at hd3_1
        rcases Finset.mem_image.mp hd3_1 with ⟨w, _, hw⟩
        have hw0 : w ≠ 0 := by
          intro h
          rw [h, zero_pow (by decide : 2 ≠ 0)] at hw
          exact hd3_sq.2 hw.symm
        refine ⟨2, by decide, u / w, -(u / w), by ring, ?_⟩
        simp only [coeff, neg_one_mul, neg_sq]
        have hsub : c3Of p hp - 1 = w ^ 2 := hw.symm
        calc c3Of p hp * (u / w) ^ 2 + -(u / w) ^ 2
            = (c3Of p hp - 1) * (u / w) ^ 2 := by ring
          _ = w ^ 2 * (u / w) ^ 2 := by rw [hsub]
          _ = u ^ 2 := by field_simp [hw0]
      · have hbnsq : b ∈ nsqFinset p := by
          rw [nsqFinset, Finset.mem_sdiff]
          exact ⟨Finset.mem_univ _, hbsq⟩
        rcases mul_d4_covers_nsq p hp hbnsq with ⟨u, hu⟩
        refine ⟨3, by decide, u, -u, by ring, ?_⟩
        simp only [coeff, neg_one_mul, neg_sq]
        calc c4Of p hp * u ^ 2 + -u ^ 2
            = (c4Of p hp - 1) * u ^ 2 := by ring
          _ = b := hu

private lemma card_quad_pair_le_two (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p)
    (α β δ₁ δ₂ : ZMod p) (hβ : β ≠ 0) (hδ : δ₁ ≠ 0 ∨ δ₂ ≠ 0) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun q => q.1 + q.2 = δ₁ ∧ α * q.1 ^ 2 + β * q.2 ^ 2 = δ₂)).card ≤ 2 := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have h2 := two_ne_zero_zmod p hp
  by_contra hgt
  rw [Nat.not_le] at hgt
  rcases Finset.two_lt_card.mp hgt with ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩
  rw [Finset.mem_filter] at hp₁ hp₂ hp₃
  have hy1 : p₁.2 = δ₁ - p₁.1 := eq_sub_of_add_eq' hp₁.2.1
  have hy2 : p₂.2 = δ₁ - p₂.1 := eq_sub_of_add_eq' hp₂.2.1
  have hy3 : p₃.2 = δ₁ - p₃.1 := eq_sub_of_add_eq' hp₃.2.1
  have hx12 : p₁.1 ≠ p₂.1 := fun h => h12 (Prod.ext h (by rw [hy1, hy2, h]))
  have hx13 : p₁.1 ≠ p₃.1 := fun h => h13 (Prod.ext h (by rw [hy1, hy3, h]))
  have hx23 : p₂.1 ≠ p₃.1 := fun h => h23 (Prod.ext h (by rw [hy2, hy3, h]))
  have heq1 : (α + β) * p₁.1 ^ 2 - (2 * β * δ₁) * p₁.1 + (β * δ₁ ^ 2 - δ₂) = 0 := by
    have h := hp₁.2.2
    rw [hy1] at h
    linear_combination h
  have heq2 : (α + β) * p₂.1 ^ 2 - (2 * β * δ₁) * p₂.1 + (β * δ₁ ^ 2 - δ₂) = 0 := by
    have h := hp₂.2.2
    rw [hy2] at h
    linear_combination h
  have heq3 : (α + β) * p₃.1 ^ 2 - (2 * β * δ₁) * p₃.1 + (β * δ₁ ^ 2 - δ₂) = 0 := by
    have h := hp₃.2.2
    rw [hy3] at h
    linear_combination h
  by_cases hsum : α + β = 0
  · rw [hsum, zero_mul, zero_sub] at heq1 heq2
    by_cases hδ1 : δ₁ = 0
    · have hδ2 : δ₂ ≠ 0 := hδ.resolve_left (not_not.mpr hδ1)
      rw [hδ1] at heq1
      simp at heq1
      exact hδ2 heq1
    · have hdiff : (2 * β * δ₁) * (p₂.1 - p₁.1) = 0 := by linear_combination heq1 - heq2
      rcases mul_eq_zero.mp hdiff with hcoef | hzero
      · rcases mul_eq_zero.mp hcoef with h2β | hδz
        · rcases mul_eq_zero.mp h2β with h2z | hβz
          · exact h2 h2z
          · exact hβ hβz
        · exact hδ1 hδz
      · exact hx12 (sub_eq_zero.mp hzero).symm
  · have hd12 : (p₁.1 - p₂.1) * ((α + β) * (p₁.1 + p₂.1) - 2 * β * δ₁) = 0 := by
      linear_combination heq1 - heq2
    have hm12 : (α + β) * (p₁.1 + p₂.1) - 2 * β * δ₁ = 0 :=
      (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr hx12)
    have hd13 : (p₁.1 - p₃.1) * ((α + β) * (p₁.1 + p₃.1) - 2 * β * δ₁) = 0 := by
      linear_combination heq1 - heq3
    have hm13 : (α + β) * (p₁.1 + p₃.1) - 2 * β * δ₁ = 0 :=
      (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr hx13)
    have hd23 : (α + β) * (p₂.1 - p₃.1) = 0 := by linear_combination hm12 - hm13
    exact hx23 (sub_eq_zero.mp ((mul_eq_zero.mp hd23).resolve_left hsum))

private noncomputable def elemNat (k : ℕ) (i : Fin 4) (c : Fin 96) (σ : Fin 3)
    (x : Fin (pseq k)) : ℕ :=
  have : Fact (pseq k).Prime := ⟨pseq_prime k⟩
  let u := (coeff (pseq k) (pseq_ge k) i * ((x : ℕ) : ZMod (pseq k)) ^ 2).val
  2 * pseq k * ((c.val + 2) * pseq k + u) + x.val + σ.val * pseq k

private lemma elemNat_bounds (k : ℕ) (i : Fin 4) (c : Fin 96) (σ : Fin 3)
    (x : Fin (pseq k)) :
    4 * pseq k ^ 2 ≤ elemNat k i c σ x ∧ elemNat k i c σ x < 197 * pseq k ^ 2 := by
  have : Fact (pseq k).Prime := ⟨pseq_prime k⟩
  have hp : 11 ≤ pseq k := pseq_ge k
  have : NeZero (pseq k) := ⟨by omega⟩
  dsimp only [elemNat]
  set u := (coeff (pseq k) (pseq_ge k) i * ((x : ℕ) : ZMod (pseq k)) ^ 2).val
  have hu : u < pseq k := ZMod.val_lt _
  have hx : x.val < pseq k := x.isLt
  have hc1 : 2 ≤ c.val + 2 := by omega
  have hc2 : c.val + 2 ≤ 97 := by omega
  have hσ : σ.val ≤ 2 := by omega
  constructor
  · have h1 : 4 * pseq k ^ 2 ≤ 2 * pseq k * ((c.val + 2) * pseq k) := by nlinarith
    have h2 : 2 * pseq k * ((c.val + 2) * pseq k) ≤
        2 * pseq k * ((c.val + 2) * pseq k + u) := Nat.mul_le_mul_left _ (by omega)
    omega
  · have h1 : (c.val + 2) * pseq k ≤ 97 * pseq k := Nat.mul_le_mul_right _ hc2
    have h2 : 2 * pseq k * ((c.val + 2) * pseq k + u) ≤
        2 * pseq k * (97 * pseq k + (pseq k - 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : σ.val * pseq k ≤ 2 * pseq k := Nat.mul_le_mul_right _ hσ
    zify [show 1 ≤ pseq k by omega] at h2 h3 ⊢
    nlinarith

private noncomputable def shellFinset (k : ℕ) : Finset ℕ :=
  (Finset.range (197 * pseq k ^ 2)).filter (fun a =>
    ∃ q : Fin 4 × Fin 96 × Fin 3 × Fin (pseq k),
      elemNat k q.1 q.2.1 q.2.2.1 q.2.2.2 = a)

private lemma mem_shellFinset_iff {k a : ℕ} :
    a ∈ shellFinset k ↔
      ∃ q : Fin 4 × Fin 96 × Fin 3 × Fin (pseq k),
        elemNat k q.1 q.2.1 q.2.2.1 q.2.2.2 = a := by
  rw [shellFinset, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · rintro ⟨q, rfl⟩
    exact ⟨(elemNat_bounds k q.1 q.2.1 q.2.2.1 q.2.2.2).2, q, rfl⟩

private lemma mem_shellFinset_bounds {k a : ℕ} (ha : a ∈ shellFinset k) :
    4 * pseq k ^ 2 ≤ a ∧ a < 197 * pseq k ^ 2 := by
  rcases mem_shellFinset_iff.mp ha with ⟨q, rfl⟩
  exact elemNat_bounds k q.1 q.2.1 q.2.2.1 q.2.2.2

private noncomputable def pickParam (k a : ℕ) : Fin 4 × Fin 96 × Fin 3 × Fin (pseq k) :=
  if ha : a ∈ shellFinset k then Classical.choose (mem_shellFinset_iff.mp ha)
  else (0, 0, 0, ⟨0, by have := pseq_ge k; omega⟩)

private lemma pickParam_spec {k a : ℕ} (ha : a ∈ shellFinset k) :
    elemNat k (pickParam k a).1 (pickParam k a).2.1
      (pickParam k a).2.2.1 (pickParam k a).2.2.2 = a := by
  dsimp only [pickParam]
  split_ifs
  exact Classical.choose_spec (mem_shellFinset_iff.mp ha)

private lemma shellFinset_card_le (k : ℕ) : (shellFinset k).card ≤ 1152 * pseq k := by
  have hinj : Function.Injective (fun a : ↥(shellFinset k) => pickParam k a.1) := by
    rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
    have h1 := pickParam_spec ha₁
    have h2 := pickParam_spec ha₂
    dsimp only at heq
    rw [heq] at h1
    exact Subtype.ext (h1.symm.trans h2)
  have hle : Fintype.card ↥(shellFinset k) ≤
      Fintype.card (Fin 4 × Fin 96 × Fin 3 × Fin (pseq k)) :=
    Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod] at hle
  simp only [Fintype.card_fin] at hle
  linarith

private noncomputable def basisSet : Set ℕ :=
  {a : ℕ | ∃ k : ℕ, a ∈ shellFinset k}

private lemma sub_sub_lt_96 (q carry : ℕ) (hq1 : 5 ≤ q) (hq2 : q ≤ 99) (hc : carry ≤ 1) :
    q - 2 - carry - 2 < 96 ∧ (q - 2 - carry - 2) + 2 = q - 2 - carry := by
  omega

private lemma div_sub_sum (r xy p : ℕ) (_hp : 0 < p) (hr_lo : 1 ≤ r / p) (hr_hi : r / p ≤ 2)
    (hxy_hi : xy / p ≤ 1) (hmod : xy % p = r % p) :
    r / p - xy / p < 3 ∧ xy + (r / p - xy / p) * p = r := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le (r / p) (xy / p)) (by omega), ?_⟩
  have h1 : (r / p) * p + r % p = r := by
    simpa [Nat.mul_comm] using Nat.div_add_mod r p
  have h2 : (xy / p) * p + xy % p = xy := by
    simpa [Nat.mul_comm] using Nat.div_add_mod xy p
  have hmul : (r / p - xy / p) * p = (r / p) * p - (xy / p) * p := Nat.sub_mul _ _ _
  have hle_mul : (xy / p) * p ≤ (r / p) * p := Nat.mul_le_mul_right p (by omega)
  have hsub_add : (r / p) * p - (xy / p) * p + (xy / p) * p = (r / p) * p :=
    Nat.sub_add_cancel hle_mul
  linarith

private lemma shell_covers_interval (k : ℕ) (n : ℕ)
    (hlo : 11 * pseq k ^ 2 ≤ n) (hhi : n < 200 * pseq k ^ 2) :
    ∃ a ∈ shellFinset k, ∃ b ∈ shellFinset k, a + b = n := by
  have : Fact (pseq k).Prime := ⟨pseq_prime k⟩
  set p := pseq k
  have hp : 11 ≤ p := pseq_ge k
  have : NeZero p := ⟨by omega⟩
  have hpn : p ≤ n := by nlinarith
  set Q' := (n - p) / (2 * p)
  set r' := (n - p) % (2 * p)
  have hdiv : 2 * p * Q' + r' = n - p := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (n - p) (2 * p)
  have hr'_lt : r' < 2 * p := Nat.mod_lt _ (by omega)
  set r := p + r'
  have hr_eq : n = 2 * p * Q' + r := by omega
  have hQ'_lo : 5 * p ≤ Q' := by
    have h10 : 10 * p ^ 2 + 3 * p ≤ 11 * p ^ 2 := by nlinarith
    have h2pq : 10 * p ^ 2 ≤ 2 * p * Q' := by omega
    have hmul : 2 * p * (5 * p) ≤ 2 * p * Q' := by linarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hQ'_hi : Q' < 100 * p := by
    have hmul : 2 * p * Q' < 2 * p * (100 * p) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  set q := Q' / p
  set qrem := Q' % p
  have hqdiv : q * p + qrem = Q' := by
    simpa [Nat.mul_comm] using Nat.div_add_mod Q' p
  have hqrem_lt : qrem < p := Nat.mod_lt _ (by omega)
  have hq_lo : 5 ≤ q := by
    have : 5 * p ≤ q * p + qrem := by omega
    nlinarith
  have hq_hi : q ≤ 99 := by
    have : q * p + qrem < 100 * p := by omega
    nlinarith
  rcases coeff_cover p hp (r : ZMod p) (Q' : ZMod p) with ⟨i, _, xMod, yMod, hxyMod, hquadMod⟩
  set x : Fin p := ⟨xMod.val, ZMod.val_lt xMod⟩
  set y : Fin p := ⟨yMod.val, ZMod.val_lt yMod⟩
  have hxMod : ((x.val : ℕ) : ZMod p) = xMod := ZMod.natCast_zmod_val xMod
  have hyMod : ((y.val : ℕ) : ZMod p) = yMod := ZMod.natCast_zmod_val yMod
  set u₁ := (coeff p hp i * ((x.val : ℕ) : ZMod p) ^ 2).val
  set u₂ := (coeff p hp 1 * ((y.val : ℕ) : ZMod p) ^ 2).val
  have hu₁ : u₁ < p := ZMod.val_lt _
  have hu₂ : u₂ < p := ZMod.val_lt _
  have huMod1 : (u₁ : ZMod p) = coeff p hp i * xMod ^ 2 := by
    dsimp only [u₁]
    rw [ZMod.natCast_zmod_val, hxMod]
  have huMod2 : (u₂ : ZMod p) = coeff p hp 1 * yMod ^ 2 := by
    dsimp only [u₂]
    rw [ZMod.natCast_zmod_val, hyMod]
  have huMod : ((u₁ + u₂ : ℕ) : ZMod p) = (Q' : ZMod p) := by
    push_cast
    rw [huMod1, huMod2, hquadMod]
  have hu_mod : (u₁ + u₂) % p = qrem := by
    have hval := congrArg ZMod.val huMod
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    exact hval
  set carry := (u₁ + u₂) / p
  have hcarry_eq : u₁ + u₂ = carry * p + qrem := by
    simpa [carry, Nat.mul_comm, hu_mod] using (Nat.div_add_mod (u₁ + u₂) p).symm
  have hcarry_le : carry ≤ 1 := by
    by_contra h2
    have hmul : 2 * p ≤ carry * p := Nat.mul_le_mul_right p (by omega)
    linarith [hcarry_eq, hu₁, hu₂, hmul]
  have hc1_prop := sub_sub_lt_96 q carry hq_lo hq_hi hcarry_le
  set c₁ : Fin 96 := ⟨q - 2 - carry - 2, hc1_prop.1⟩
  have hc₁_val : c₁.val + 2 = q - 2 - carry := hc1_prop.2
  have hxy_zmod : ((x.val + y.val : ℕ) : ZMod p) = (r : ZMod p) := by
    push_cast
    rw [hxMod, hyMod, hxyMod]
  have hxy_mod : (x.val + y.val) % p = r % p := by
    have hval := congrArg ZMod.val hxy_zmod
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    exact hval
  have hx_lt : x.val < p := x.isLt
  have hy_lt : y.val < p := y.isLt
  have hr_div_lo : 1 ≤ r / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hr_div_hi : r / p ≤ 2 := by
    have hr3 : r < p * 3 := by omega
    have h := Nat.div_lt_of_lt_mul hr3
    omega
  have hxy_div_hi : (x.val + y.val) / p ≤ 1 := by
    have hxy2 : x.val + y.val < p * 2 := by omega
    have h := Nat.div_lt_of_lt_mul hxy2
    omega
  have hσ_prop := div_sub_sum r (x.val + y.val) p (by omega) hr_div_lo hr_div_hi hxy_div_hi hxy_mod
  set σ : Fin 3 := ⟨r / p - (x.val + y.val) / p, hσ_prop.1⟩
  have hσ_sum : x.val + y.val + σ.val * p = r := hσ_prop.2
  refine ⟨elemNat k i c₁ σ x, ?_, elemNat k 1 0 0 y, ?_, ?_⟩
  · exact mem_shellFinset_iff.mpr ⟨(i, c₁, σ, x), rfl⟩
  · exact mem_shellFinset_iff.mpr ⟨(1, 0, 0, y), rfl⟩
  · have hc0_val : ((0 : Fin 96).val + 2) = 2 := rfl
    change (2 * p * ((c₁.val + 2) * p + u₁) + x.val + σ.val * p) +
        (2 * p * (((0 : Fin 96).val + 2) * p + u₂) + y.val + (0 : Fin 3).val * p) = n
    rw [hc₁_val, hc0_val]
    have h2p_mul : 2 * p * ((q - 2 - carry) * p + u₁) + 2 * p * (2 * p + u₂) =
        2 * p * ((q - 2 - carry + 2) * p + (u₁ + u₂)) := by ring
    have hQ'_eq : (q - 2 - carry + 2) * p + (u₁ + u₂) = Q' := by
      rw [hcarry_eq]
      have hqc : q - 2 - carry + 2 + carry = q := by omega
      calc (q - 2 - carry + 2) * p + (carry * p + qrem)
          = (q - 2 - carry + 2 + carry) * p + qrem := by ring
        _ = q * p + qrem := by rw [hqc]
        _ = Q' := hqdiv
    have hσ0 : (0 : Fin 3).val = 0 := rfl
    calc 2 * p * ((q - 2 - carry) * p + u₁) + x.val + σ.val * p +
          (2 * p * (2 * p + u₂) + y.val + (0 : Fin 3).val * p)
        = (2 * p * ((q - 2 - carry) * p + u₁) + 2 * p * (2 * p + u₂)) +
            (x.val + y.val + σ.val * p) := by rw [hσ0]; ring
      _ = 2 * p * ((q - 2 - carry + 2) * p + (u₁ + u₂)) + r := by rw [h2p_mul, hσ_sum]
      _ = 2 * p * Q' + r := by rw [hQ'_eq]
      _ = n := hr_eq.symm

private lemma basis_covers_tail (n : ℕ) (hn : 1331 ≤ n) :
    0 < Boundless.Problems.Curated.ErdosRenyiThinBasis.f 2 basisSet n := by
  have hex : ∃ m : ℕ, n < 200 * pseq m ^ 2 := by
    refine ⟨n, ?_⟩
    have hm : n < pseq n := by
      have h2n : n < 2 ^ n := Nat.lt_two_pow_self
      have hp := pseq_add_ge 0 n
      have hp0 := pseq_zero
      simp only [zero_add] at hp
      nlinarith
    nlinarith [pseq_ge n]
  let k := Nat.find hex
  have hhi : n < 200 * pseq k ^ 2 := Nat.find_spec hex
  have hlo : 11 * pseq k ^ 2 ≤ n := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have hk_eq : k = 0 := hk0
      rw [hk_eq, pseq_zero]
      omega
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      have hm_lt : m < k := by omega
      have hmin : ¬ n < 200 * pseq m ^ 2 := Nat.find_min hex hm_lt
      have hstep := pseq_step_le m
      have h1 : 200 * pseq m ^ 2 ≤ n := not_lt.mp hmin
      have h2 : 11 * pseq (m + 1) ^ 2 ≤ 176 * pseq m ^ 2 := by nlinarith
      have h3 : pseq k = pseq (m + 1) := by rw [hm]
      nlinarith
  rcases shell_covers_interval k n hlo hhi with ⟨a, ha, b, hb, hab⟩
  have haB : a ∈ basisSet := ⟨k, ha⟩
  have hbB : b ∈ basisSet := ⟨k, hb⟩
  let t : Fin 2 → Fin (n + 1) := ![⟨a, by omega⟩, ⟨b, by omega⟩]
  rw [Boundless.Problems.Curated.ErdosRenyiThinBasis.f, Finset.card_pos]
  refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · intro j
    fin_cases j
    · simpa [t] using haB
    · simpa [t] using hbB
  · simpa [t, Fin.sum_univ_two] using hab

private lemma card_le_mul_of_fiber {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : Finset β) (g : α → β) (hf : ∀ a ∈ s, g a ∈ t) (M : ℕ)
    (hfib : ∀ b ∈ t, (s.filter (fun a => g a = b)).card ≤ M) :
    s.card ≤ M * t.card := by
  have hpart : s.card = ∑ b ∈ t, (s.filter (fun a => g a = b)).card :=
    Finset.card_eq_sum_card_fiberwise hf
  rw [hpart]
  calc ∑ b ∈ t, (s.filter (fun a => g a = b)).card
      ≤ ∑ _b ∈ t, M := Finset.sum_le_sum hfib
    _ = M * t.card := by simp [Nat.mul_comm]

private noncomputable def badDiffs (k : ℕ) : Finset ℤ :=
  (Finset.range 16).biUnion (fun u1 : ℕ =>
    (Finset.range 12).biUnion (fun u2 : ℕ =>
      (Finset.range 5).image (fun v : ℕ =>
        2 * (((12 * u1 + u2 : ℕ) : ℤ) - 95) * (pseq k : ℤ) ^ 2 +
          ((v : ℤ) - 2) * (pseq k : ℤ))))

private lemma mem_badDiffs_of_bounds {k : ℕ} {dc ds : ℤ}
    (hdc1 : -95 ≤ dc) (hdc2 : dc ≤ 95) (hds1 : -2 ≤ ds) (hds2 : ds ≤ 2) :
    2 * dc * (pseq k : ℤ) ^ 2 + ds * (pseq k : ℤ) ∈ badDiffs k := by
  have hdc_nn : 0 ≤ dc + 95 := by omega
  have hds_nn : 0 ≤ ds + 2 := by omega
  set t := Int.toNat (dc + 95)
  have ht_lt : t < 192 := by omega
  rw [badDiffs, Finset.mem_biUnion]
  refine ⟨t / 12, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨t % 12, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Finset.mem_image]
  refine ⟨Int.toNat (ds + 2), Finset.mem_range.mpr (by omega), ?_⟩
  have hdiv : 12 * (t / 12) + t % 12 = t := by
    simpa [Nat.mul_comm] using Nat.div_add_mod t 12
  rw [hdiv]
  have hu : ((t : ℤ) - 95) = dc := by
    dsimp only [t]; rw [Int.toNat_of_nonneg hdc_nn]; ring
  have hv : ((Int.toNat (ds + 2) : ℤ) - 2) = ds := by
    rw [Int.toNat_of_nonneg hds_nn]; ring
  rw [hu, hv]

private lemma fin_diff_in_badDiffs (k : ℕ) (c c' : Fin 96) (σ σ' : Fin 3) :
    2 * ((c.val : ℤ) - c'.val) * (pseq k : ℤ) ^ 2 +
      ((σ.val : ℤ) - σ'.val) * (pseq k : ℤ) ∈ badDiffs k := by
  have h1 : -95 ≤ (c.val : ℤ) - c'.val := by have := c.isLt; have := c'.isLt; omega
  have h2 : (c.val : ℤ) - c'.val ≤ 95 := by have := c.isLt; have := c'.isLt; omega
  have h3 : -2 ≤ (σ.val : ℤ) - σ'.val := by have := σ.isLt; have := σ'.isLt; omega
  have h4 : (σ.val : ℤ) - σ'.val ≤ 2 := by have := σ.isLt; have := σ'.isLt; omega
  exact mem_badDiffs_of_bounds h1 h2 h3 h4

private lemma badDiffs_card_le (k : ℕ) : (badDiffs k).card ≤ 960 := by
  calc (badDiffs k).card
      ≤ ∑ u1 ∈ Finset.range 16,
          ((Finset.range 12).biUnion (fun u2 : ℕ =>
            (Finset.range 5).image (fun v : ℕ =>
              2 * (((12 * u1 + u2 : ℕ) : ℤ) - 95) * (pseq k : ℤ) ^ 2 +
                ((v : ℤ) - 2) * (pseq k : ℤ)))).card := Finset.card_biUnion_le
    _ ≤ ∑ u1 ∈ Finset.range 16, (12 * 5) := by
        refine Finset.sum_le_sum (fun u1 _ => ?_)
        calc ((Finset.range 12).biUnion _).card
            ≤ ∑ u2 ∈ Finset.range 12,
                ((Finset.range 5).image (fun v : ℕ =>
                  2 * (((12 * u1 + u2 : ℕ) : ℤ) - 95) * (pseq k : ℤ) ^ 2 +
                    ((v : ℤ) - 2) * (pseq k : ℤ))).card := Finset.card_biUnion_le
          _ ≤ ∑ _u2 ∈ Finset.range 12, 5 :=
              Finset.sum_le_sum (fun _ _ => Finset.card_image_le.trans (by simp))
          _ = 12 * 5 := by simp
    _ = 960 := by simp

private lemma int_diff_emod_cases {p x y d : ℤ} (hp : 0 < p)
    (hx0 : 0 ≤ x) (hxp : x < p) (hy0 : 0 ≤ y) (hyp : y < p)
    (hmod : (x - y) % p = d % p) :
    x - y = d % p ∨ x - y = d % p - p := by
  have hdvd : p ∣ (x - y) - d % p := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, Int.emod_emod_of_dvd _ (dvd_refl p),
      sub_self, Int.zero_emod]
  rcases hdvd with ⟨q, hq⟩
  have hr0 : 0 ≤ d % p := Int.emod_nonneg _ (ne_of_gt hp)
  have hrp : d % p < p := Int.emod_lt_of_pos _ hp
  have h1 : x - y = d % p + p * q := by linarith
  have hq_lo : -1 ≤ q := by nlinarith
  have hq_hi : q ≤ 0 := by nlinarith
  have hq_cases : q = 0 ∨ q = -1 := by omega
  rcases hq_cases with rfl | rfl
  · left; linarith
  · right; linarith

private lemma elemNat_diff_same_x (k : ℕ) (i : Fin 4) (c c' : Fin 96) (σ σ' : Fin 3)
    (x : Fin (pseq k)) :
    (elemNat k i c σ x : ℤ) - (elemNat k i c' σ' x : ℤ) =
      2 * ((c.val : ℤ) - c'.val) * (pseq k : ℤ) ^ 2 +
        ((σ.val : ℤ) - σ'.val) * (pseq k : ℤ) := by
  dsimp only [elemNat]
  push_cast
  ring

private lemma exists_inj_fin2 {α : Type*} (s : Finset α) (hs : s.card ≤ 2) :
    ∃ f : α → Fin 2, ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b := by
  rcases Nat.lt_or_eq_of_le hs with hlt | heq
  · have h1 : s.card ≤ 1 := by omega
    refine ⟨fun _ => 0, fun a ha b hb _ => Finset.card_le_one.mp h1 a ha b hb⟩
  · rcases Finset.card_eq_two.mp heq with ⟨x, y, hxy, hsxy⟩
    refine ⟨fun a => if a = x then 0 else 1, fun a ha b hb hfab => ?_⟩
    rw [hsxy, Finset.mem_insert, Finset.mem_singleton] at ha hb
    dsimp only at hfab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> split_ifs at hfab <;> simp_all

private lemma shell_diff_card_le (k : ℕ) (d : ℤ) (hd_bad : d ∉ badDiffs k) :
    ((shellFinset k ×ˢ shellFinset k).filter
      (fun q => (q.1 : ℤ) - (q.2 : ℤ) = d)).card ≤ 4 * 1152 ^ 2 := by
  have : Fact (pseq k).Prime := ⟨pseq_prime k⟩
  set p := pseq k
  have hp : 11 ≤ p := pseq_ge k
  have : NeZero p := ⟨by omega⟩
  have hp_pos : (0 : ℤ) < p := by omega
  set F := (shellFinset k ×ˢ shellFinset k).filter (fun q => (q.1 : ℤ) - (q.2 : ℤ) = d)
  let tagFn : ℕ × ℕ →
      (Fin 4 × Fin 96 × Fin 3) × (Fin 4 × Fin 96 × Fin 3) × Bool := fun q =>
    let p1 := pickParam k q.1
    let p2 := pickParam k q.2
    let b := decide (((p1.2.2.2.val : ℤ) - (p2.2.2.2.val : ℤ)) = d % (p : ℤ))
    ((p1.1, p1.2.1, p1.2.2.1), (p2.1, p2.2.1, p2.2.2.1), b)
  have hfib : ∀ tg : (Fin 4 × Fin 96 × Fin 3) × (Fin 4 × Fin 96 × Fin 3) × Bool,
      (F.filter (fun q => tagFn q = tg)).card ≤ 2 := by
    intro tg
    rcases tg with ⟨⟨i, c, σ⟩, ⟨i', c', σ'⟩, b⟩
    set k₁ : ℤ := if b then 0 else -1
    have h2 := two_ne_zero_zmod p hp
    set δ₁ : ZMod p := (d : ZMod p)
    set numInt : ℤ := (d - d % p) / p - 2 * ((c.val : ℤ) - c'.val) * p - ((σ : ℤ) - σ' + k₁)
    set δ₂ : ZMod p := (numInt : ZMod p) / 2
    set S : Finset (ZMod p × ZMod p) :=
      (Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2 = δ₁ ∧ coeff p hp i * r.1 ^ 2 + (-coeff p hp i') * r.2 ^ 2 = δ₂)
    let toZMod : ℕ × ℕ → ZMod p × ZMod p := fun q =>
      ((((pickParam k q.1).2.2.2.val : ℕ) : ZMod p),
        -(((pickParam k q.2).2.2.2.val : ℕ) : ZMod p))
    have hinj : Set.InjOn toZMod
        (F.filter (fun q => tagFn q = ((i, c, σ), (i', c', σ'), b))) := by
      intro q₁ hq₁ q₂ hq₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
      have htag₁ := hq₁.2
      have htag₂ := hq₂.2
      dsimp only [tagFn] at htag₁ htag₂
      have hpar₁ := congrArg Prod.fst htag₁
      have hpar₂ := congrArg (fun z => z.2.1) htag₁
      have hpar₁' := congrArg Prod.fst htag₂
      have hpar₂' := congrArg (fun z => z.2.1) htag₂
      dsimp only [toZMod] at heq
      rw [Prod.mk.injEq] at heq
      have hx_val : (pickParam k q₁.1).2.2.2.val = (pickParam k q₂.1).2.2.2.val := by
        have h1 := congrArg ZMod.val heq.1
        rwa [ZMod.val_natCast_of_lt (pickParam k q₁.1).2.2.2.isLt,
          ZMod.val_natCast_of_lt (pickParam k q₂.1).2.2.2.isLt] at h1
      have hy_val : (pickParam k q₁.2).2.2.2.val = (pickParam k q₂.2).2.2.2.val := by
        have h1 := congrArg ZMod.val (neg_inj.mp heq.2)
        rwa [ZMod.val_natCast_of_lt (pickParam k q₁.2).2.2.2.isLt,
          ZMod.val_natCast_of_lt (pickParam k q₂.2).2.2.2.isLt] at h1
      have hp1_eq : pickParam k q₁.1 = pickParam k q₂.1 := by
        have h1 : (pickParam k q₁.1).1 = (pickParam k q₂.1).1 :=
          congrArg (fun z => z.1.1) (htag₁.trans htag₂.symm)
        have h2 : (pickParam k q₁.1).2.1 = (pickParam k q₂.1).2.1 :=
          congrArg (fun z => z.1.2.1) (htag₁.trans htag₂.symm)
        have h3 : (pickParam k q₁.1).2.2.1 = (pickParam k q₂.1).2.2.1 :=
          congrArg (fun z => z.1.2.2) (htag₁.trans htag₂.symm)
        exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Fin.ext hx_val)))
      have hp2_eq : pickParam k q₁.2 = pickParam k q₂.2 := by
        have h1 : (pickParam k q₁.2).1 = (pickParam k q₂.2).1 :=
          congrArg (fun z => z.2.1.1) (htag₁.trans htag₂.symm)
        have h2 : (pickParam k q₁.2).2.1 = (pickParam k q₂.2).2.1 :=
          congrArg (fun z => z.2.1.2.1) (htag₁.trans htag₂.symm)
        have h3 : (pickParam k q₁.2).2.2.1 = (pickParam k q₂.2).2.2.1 :=
          congrArg (fun z => z.2.1.2.2) (htag₁.trans htag₂.symm)
        exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Fin.ext hy_val)))
      have hq1_fst := pickParam_spec hq₁.1.1.1
      have hq2_fst := pickParam_spec hq₂.1.1.1
      have hq1_snd := pickParam_spec hq₁.1.1.2
      have hq2_snd := pickParam_spec hq₂.1.1.2
      rw [hp1_eq] at hq1_fst
      rw [hp2_eq] at hq1_snd
      exact Prod.ext (hq1_fst.symm.trans hq2_fst) (hq1_snd.symm.trans hq2_snd)
    have hmemS : ∀ q ∈ F.filter (fun q => tagFn q = ((i, c, σ), (i', c', σ'), b)),
        toZMod q ∈ S := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hq
      have htag := hq.2
      dsimp only [tagFn] at htag
      have hpar1 : (pickParam k q.1).1 = i ∧ (pickParam k q.1).2.1 = c ∧
          (pickParam k q.1).2.2.1 = σ :=
        ⟨congrArg (fun z => z.1.1) htag, congrArg (fun z => z.1.2.1) htag,
          congrArg (fun z => z.1.2.2) htag⟩
      have hpar2 : (pickParam k q.2).1 = i' ∧ (pickParam k q.2).2.1 = c' ∧
          (pickParam k q.2).2.2.1 = σ' :=
        ⟨congrArg (fun z => z.2.1.1) htag, congrArg (fun z => z.2.1.2.1) htag,
          congrArg (fun z => z.2.1.2.2) htag⟩
      have hb_eq : decide (((pickParam k q.1).2.2.2.val : ℤ) -
          ((pickParam k q.2).2.2.2.val : ℤ) = d % (p : ℤ)) = b :=
        congrArg (fun z => z.2.2) htag
      set x := (pickParam k q.1).2.2.2
      set x' := (pickParam k q.2).2.2.2
      have ha1 : elemNat k i c σ x = q.1 := by
        have h := pickParam_spec hq.1.1.1
        rwa [hpar1.1, hpar1.2.1, hpar1.2.2] at h
      have ha2 : elemNat k i' c' σ' x' = q.2 := by
        have h := pickParam_spec hq.1.1.2
        rwa [hpar2.1, hpar2.2.1, hpar2.2.2] at h
      have hd_eq : (elemNat k i c σ x : ℤ) - (elemNat k i' c' σ' x' : ℤ) = d := by
        rw [ha1, ha2]; exact hq.1.2
      set u := (coeff p hp i * ((x.val : ℕ) : ZMod p) ^ 2).val
      set u' := (coeff p hp i' * ((x'.val : ℕ) : ZMod p) ^ 2).val
      have hdiff_exp : 2 * (p : ℤ) * (((c.val : ℤ) - c'.val) * p + ((u : ℤ) - u')) +
          ((x.val : ℤ) - x'.val) + ((σ : ℤ) - σ') * p = d := by
        dsimp only [elemNat] at hd_eq
        push_cast at hd_eq ⊢
        linarith
      have hmod_xy : ((x.val : ℤ) - x'.val) % (p : ℤ) = d % p := by
        rw [← hdiff_exp]
        have hmul : 2 * (p : ℤ) * (((c.val : ℤ) - c'.val) * p + ((u : ℤ) - u')) +
            ((x.val : ℤ) - x'.val) + ((σ : ℤ) - σ') * p =
            ((x.val : ℤ) - x'.val) +
              (2 * (((c.val : ℤ) - c'.val) * p + ((u : ℤ) - u')) + ((σ : ℤ) - σ')) * p := by ring
        rw [hmul, Int.add_mul_emod_self_right]
      have hcases := int_diff_emod_cases hp_pos (by omega) (by exact_mod_cast x.isLt)
        (by omega) (by exact_mod_cast x'.isLt) hmod_xy
      have hxy_k1 : (x.val : ℤ) - x'.val = d % p + k₁ * p := by
        dsimp only [k₁]
        cases hb_val : b with
        | true =>
          rw [hb_val, decide_eq_true_iff] at hb_eq
          simp [hb_eq]
        | false =>
          rw [hb_val, decide_eq_false_iff_not] at hb_eq
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hcases with hc_eq | hc_eq
          · exact absurd hc_eq hb_eq
          · linarith
      have hdiv_d : (d - d % p) = (d / p) * p := by
        have h := Int.emod_add_mul_ediv d p
        linarith
      have hlin_p : ((2 * (((c.val : ℤ) - c'.val) * p + ((u : ℤ) - u')) +
          ((σ : ℤ) - σ' + k₁))) * p = (d / p) * p := by
        linarith
      have hlin : 2 * (((c.val : ℤ) - c'.val) * p + ((u : ℤ) - u')) + ((σ : ℤ) - σ' + k₁) =
          d / p := Int.eq_of_mul_eq_mul_right (ne_of_gt hp_pos) hlin_p
      have hdiv_d' : (d - d % p) / p = d / p := by
        rw [hdiv_d, Int.mul_ediv_cancel _ (ne_of_gt hp_pos)]
      have hu_eq_num : 2 * ((u : ℤ) - u') = numInt := by
        dsimp only [numInt]
        rw [hdiv_d']
        linarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp only [toZMod, δ₁]
        have hcast : (((x.val : ℤ) - x'.val : ℤ) : ZMod p) = (d : ZMod p) := by
          rw [hxy_k1]
          push_cast
          simp
        push_cast at hcast ⊢
        simpa [sub_eq_add_neg] using hcast
      · dsimp only [toZMod, δ₂]
        have hcast := congrArg (Int.cast : ℤ → ZMod p) hu_eq_num
        push_cast at hcast
        have hu_z : (u : ZMod p) = coeff p hp i * ((x.val : ℕ) : ZMod p) ^ 2 :=
          ZMod.natCast_zmod_val _
        have hu'_z : (u' : ZMod p) = coeff p hp i' * ((x'.val : ℕ) : ZMod p) ^ 2 :=
          ZMod.natCast_zmod_val _
        rw [hu_z, hu'_z] at hcast
        have heq_mul : (2 : ZMod p) * (coeff p hp i * ((x.val : ℕ) : ZMod p) ^ 2 +
            (-coeff p hp i') * (-((x'.val : ℕ) : ZMod p)) ^ 2) = (numInt : ZMod p) := by
          calc (2 : ZMod p) * (coeff p hp i * ((x.val : ℕ) : ZMod p) ^ 2 +
                (-coeff p hp i') * (-((x'.val : ℕ) : ZMod p)) ^ 2)
              = 2 * (coeff p hp i * ((x.val : ℕ) : ZMod p) ^ 2 -
                  coeff p hp i' * ((x'.val : ℕ) : ZMod p) ^ 2) := by ring
            _ = (numInt : ZMod p) := hcast
        exact (eq_div_iff_mul_eq h2).mpr (by rw [mul_comm]; exact heq_mul)
    have hcard_le_S :
        (F.filter (fun q => tagFn q = ((i, c, σ), (i', c', σ'), b))).card ≤ S.card :=
      Finset.card_le_card_of_injOn toZMod hmemS hinj
    by_cases hδ : δ₁ ≠ 0 ∨ δ₂ ≠ 0
    · exact hcard_le_S.trans
        (card_quad_pair_le_two p hp (coeff p hp i) (-coeff p hp i') δ₁ δ₂
          (neg_ne_zero.mpr (coeff_ne_zero p hp i')) hδ)
    · push Not at hδ
      by_cases hii' : i = i'
      · subst hii'
        have hfilt_empty :
            ∀ q ∈ F.filter (fun q => tagFn q = ((i, c, σ), (i, c', σ'), b)), False := by
          intro q hq
          have hqS := hmemS q hq
          rw [Finset.mem_filter] at hqS
          have hδ1z := hqS.2.1
          dsimp only [toZMod] at hδ1z
          rw [hδ.1, add_neg_eq_zero] at hδ1z
          have hx_eq : (pickParam k q.1).2.2.2 = (pickParam k q.2).2.2.2 := by
            ext
            have hv := congrArg ZMod.val hδ1z
            rwa [ZMod.val_natCast_of_lt (pickParam k q.1).2.2.2.isLt,
              ZMod.val_natCast_of_lt (pickParam k q.2).2.2.2.isLt] at hv
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hq
          have htag := hq.2
          dsimp only [tagFn] at htag
          have ha1 := pickParam_spec hq.1.1.1
          have ha2 := pickParam_spec hq.1.1.2
          set x := (pickParam k q.1).2.2.2
          have htag1 : (pickParam k q.1).1 = i ∧ (pickParam k q.1).2.1 = c ∧
              (pickParam k q.1).2.2.1 = σ :=
            ⟨congrArg (fun z => z.1.1) htag, congrArg (fun z => z.1.2.1) htag,
              congrArg (fun z => z.1.2.2) htag⟩
          have htag2 : (pickParam k q.2).1 = i ∧ (pickParam k q.2).2.1 = c' ∧
              (pickParam k q.2).2.2.1 = σ' :=
            ⟨congrArg (fun z => z.2.1.1) htag, congrArg (fun z => z.2.1.2.1) htag,
              congrArg (fun z => z.2.1.2.2) htag⟩
          have ha1' : elemNat k i c σ x = q.1 := by
            rwa [htag1.1, htag1.2.1, htag1.2.2] at ha1
          have ha2' : elemNat k i c' σ' x = q.2 := by
            rwa [htag2.1, htag2.2.1, htag2.2.2, ← hx_eq] at ha2
          have hd_bad_eq : d = 2 * ((c.val : ℤ) - c'.val) * (pseq k : ℤ) ^ 2 +
              ((σ.val : ℤ) - σ'.val) * (pseq k : ℤ) := by
            have hsub := elemNat_diff_same_x k i c c' σ σ' x
            rw [ha1', ha2', hq.1.2] at hsub
            exact hsub
          have hbad_mem := fin_diff_in_badDiffs k c c' σ σ'
          rw [← hd_bad_eq] at hbad_mem
          exact hd_bad hbad_mem
        have h0 : (F.filter (fun q => tagFn q = ((i, c, σ), (i, c', σ'), b))).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr hfilt_empty)
        omega
      · have hS1 : S.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro r₁ hr₁ r₂ hr₂
          rw [Finset.mem_filter] at hr₁ hr₂
          have hr1_sum : r₁.1 + r₁.2 = 0 := hr₁.2.1.trans hδ.1
          have hr2_sum : r₂.1 + r₂.2 = 0 := hr₂.2.1.trans hδ.1
          have hr1_eq : r₁.2 = -r₁.1 := eq_neg_of_add_eq_zero_right hr1_sum
          have hr2_eq : r₂.2 = -r₂.1 := eq_neg_of_add_eq_zero_right hr2_sum
          have hc_diff : coeff p hp i - coeff p hp i' ≠ 0 :=
            sub_ne_zero.mpr (fun h => hii' (coeff_injective p hp h))
          have hz1 : (coeff p hp i - coeff p hp i') * r₁.1 ^ 2 = 0 := by
            have h := hr₁.2.2
            rw [hr1_eq, hδ.2] at h
            linear_combination h
          have hz2 : (coeff p hp i - coeff p hp i') * r₂.1 ^ 2 = 0 := by
            have h := hr₂.2.2
            rw [hr2_eq, hδ.2] at h
            linear_combination h
          have hx10 : r₁.1 = 0 := by
            simpa [sq_eq_zero_iff] using (mul_eq_zero.mp hz1).resolve_left hc_diff
          have hx20 : r₂.1 = 0 := by
            simpa [sq_eq_zero_iff] using (mul_eq_zero.mp hz2).resolve_left hc_diff
          ext <;> simp [hx10, hx20, hr1_eq, hr2_eq]
        omega
  let locFn : ((Fin 4 × Fin 96 × Fin 3) × (Fin 4 × Fin 96 × Fin 3) × Bool) → (ℕ × ℕ → Fin 2) :=
    fun tg => Classical.choose (exists_inj_fin2 (F.filter (fun q => tagFn q = tg)) (hfib tg))
  have hloc_inj : ∀ tg q₁, q₁ ∈ F.filter (fun q => tagFn q = tg) →
      ∀ q₂, q₂ ∈ F.filter (fun q => tagFn q = tg) → locFn tg q₁ = locFn tg q₂ → q₁ = q₂ :=
    fun tg => Classical.choose_spec (exists_inj_fin2 (F.filter (fun q => tagFn q = tg)) (hfib tg))
  let enc : ↥F → ((Fin 4 × Fin 96 × Fin 3) × (Fin 4 × Fin 96 × Fin 3) × Bool) × Fin 2 :=
    fun q => (tagFn q.1, locFn (tagFn q.1) q.1)
  have henc_inj : Function.Injective enc := by
    rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
    dsimp only [enc] at heq
    rw [Prod.mk.injEq] at heq
    have htg_eq : tagFn q₁ = tagFn q₂ := heq.1
    have hm1 : q₁ ∈ F.filter (fun q => tagFn q = tagFn q₁) := Finset.mem_filter.mpr ⟨hq₁, rfl⟩
    have hm2 : q₂ ∈ F.filter (fun q => tagFn q = tagFn q₁) :=
      Finset.mem_filter.mpr ⟨hq₂, htg_eq.symm⟩
    have hloc_eq : locFn (tagFn q₁) q₁ = locFn (tagFn q₁) q₂ := by
      have h := heq.2
      rw [← htg_eq] at h
      exact h
    exact Subtype.ext (hloc_inj (tagFn q₁) q₁ hm1 q₂ hm2 hloc_eq)
  have hcard_le : Fintype.card ↥F ≤
      Fintype.card (((Fin 4 × Fin 96 × Fin 3) × (Fin 4 × Fin 96 × Fin 3) × Bool) × Fin 2) :=
    Fintype.card_le_of_injective enc henc_inj
  rw [Fintype.card_coe] at hcard_le
  repeat rw [Fintype.card_prod] at hcard_le
  simp only [Fintype.card_fin, Fintype.card_bool] at hcard_le
  linarith

private noncomputable def prefUnion (k : ℕ) : Finset ℕ :=
  (Finset.range k).biUnion shellFinset

private lemma prefUnion_card_le (k : ℕ) : (prefUnion k).card ≤ 1152 * pseq k := by
  calc (prefUnion k).card
      ≤ ∑ j ∈ Finset.range k, (shellFinset j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range k, 1152 * pseq j :=
        Finset.sum_le_sum (fun j _ => shellFinset_card_le j)
    _ = 1152 * ∑ j ∈ Finset.range k, pseq j := (Finset.mul_sum _ _ _).symm
    _ ≤ 1152 * pseq k := Nat.mul_le_mul_left _ (sum_pseq_lt k).le

private lemma sum_sq_filter_eq_card (P : Finset (ℕ × ℕ)) (x : ℕ) :
    ∑ n ∈ Finset.range (x + 1), (P.filter (fun q => q.1 + q.2 = n)).card ^ 2 ≤
      ((P ×ˢ P).filter (fun r => r.1.1 + r.1.2 = r.2.1 + r.2.2)).card := by
  have hterm : ∀ n ∈ Finset.range (x + 1),
      (P.filter (fun q => q.1 + q.2 = n)).card ^ 2 =
      ((P ×ˢ P).filter (fun r => r.1.1 + r.1.2 = n ∧ r.2.1 + r.2.2 = n)).card := by
    intro n _
    rw [sq, ← Finset.card_product]
    congr 1
    ext ⟨r1, r2⟩
    simp only [Finset.mem_product, Finset.mem_filter]
    tauto
  rw [Finset.sum_congr rfl hterm, ← Finset.card_biUnion]
  · refine Finset.card_le_card ?_
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨n, _, hrn⟩
    rw [Finset.mem_filter] at hrn ⊢
    exact ⟨hrn.1, hrn.2.1.trans hrn.2.2.symm⟩
  · intro n₁ _ n₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr₁ hr₂
    rw [Finset.mem_filter] at hr₁ hr₂
    exact hne (hr₁.2.1.symm.trans hr₂.2.1)

private lemma card_add_quad_gen (X Y : Finset ℕ) (B : Finset ℤ)
    (hB : B.card ≤ 960)
    (hdiff : ∀ d : ℤ, d ∉ B →
      ((X ×ˢ X).filter (fun q => (q.1 : ℤ) - (q.2 : ℤ) = d)).card ≤ 4 * 1152 ^ 2) :
    (((X ×ˢ Y) ×ˢ (X ×ˢ Y)).filter (fun r => r.1.1 + r.1.2 = r.2.1 + r.2.2)).card ≤
      961 * X.card * Y.card + 4 * 1152 ^ 2 * Y.card ^ 2 := by
  let R := ((X ×ˢ Y) ×ˢ (X ×ˢ Y)).filter (fun r => r.1.1 + r.1.2 = r.2.1 + r.2.2)
  let R0 := R.filter (fun r => r.1.1 = r.2.1)
  let Rbad := R.filter (fun r => r.1.1 ≠ r.2.1 ∧ (r.1.1 : ℤ) - (r.2.1 : ℤ) ∈ B)
  let Rgood := R.filter (fun r => r.1.1 ≠ r.2.1 ∧ (r.1.1 : ℤ) - (r.2.1 : ℤ) ∉ B)
  have hsub : R ⊆ R0 ∪ Rbad ∪ Rgood := by
    intro r hr
    simp only [R0, Rbad, Rgood, Finset.mem_union, Finset.mem_filter]
    by_cases heq : r.1.1 = r.2.1
    · left; left; exact ⟨hr, heq⟩
    · by_cases hbad : (r.1.1 : ℤ) - (r.2.1 : ℤ) ∈ B
      · left; right; exact ⟨hr, heq, hbad⟩
      · right; exact ⟨hr, heq, hbad⟩
  have hR0 : R0.card ≤ X.card * Y.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun r : (ℕ × ℕ) × (ℕ × ℕ) => r.1) ?_ ?_
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hr
      exact Finset.mem_coe.mpr hr.1.1.1
    · intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hr₁ hr₂
      have hs1 : r₁.1.1 + r₁.1.2 = r₁.2.1 + r₁.2.2 := hr₁.1.2
      have hs2 : r₂.1.1 + r₂.1.2 = r₂.2.1 + r₂.2.2 := hr₂.1.2
      have h21 : r₁.2.1 = r₂.2.1 := by rw [← hr₁.2, ← hr₂.2, congrArg Prod.fst heq]
      have h22 : r₁.2.2 = r₂.2.2 := by
        have hp1 : r₁.1.1 + r₁.1.2 = r₂.1.1 + r₂.1.2 := by rw [heq]
        omega
      exact Prod.ext heq (Prod.ext h21 h22)
  have hRbad : Rbad.card ≤ 960 * (X.card * Y.card) := by
    have hmul : (B ×ˢ (X ×ˢ Y)).card ≤ 960 * (X.card * Y.card) := by
      rw [Finset.card_product, Finset.card_product]
      exact Nat.mul_le_mul_right _ hB
    refine le_trans (Finset.card_le_card_of_injOn
      (fun r : (ℕ × ℕ) × (ℕ × ℕ) => ((r.1.1 : ℤ) - (r.2.1 : ℤ), r.1)) ?_ ?_) hmul
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hr
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hr.2.2, hr.1.1.1⟩)
    · intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      rw [Prod.mk.injEq] at heq
      have hdiff := heq.1
      have hfst := heq.2
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hr₁ hr₂
      have hs1 : r₁.1.1 + r₁.1.2 = r₁.2.1 + r₁.2.2 := hr₁.1.2
      have hs2 : r₂.1.1 + r₂.1.2 = r₂.2.1 + r₂.2.2 := hr₂.1.2
      have h11 : r₁.1.1 = r₂.1.1 := congrArg Prod.fst hfst
      have h21 : r₁.2.1 = r₂.2.1 := by zify; zify at hdiff h11; linarith
      have h22 : r₁.2.2 = r₂.2.2 := by
        have hp1 : r₁.1.1 + r₁.1.2 = r₂.1.1 + r₂.1.2 := by rw [hfst]
        omega
      exact Prod.ext hfst (Prod.ext h21 h22)
  have hRgood : Rgood.card ≤ 4 * 1152 ^ 2 * Y.card ^ 2 := by
    have hmul : 4 * 1152 ^ 2 * (Y ×ˢ Y).card = 4 * 1152 ^ 2 * Y.card ^ 2 := by
      rw [Finset.card_product]
      ring
    refine le_trans (card_le_mul_of_fiber Rgood (Y ×ˢ Y) (fun r => (r.1.2, r.2.2)) ?_
        (4 * 1152 ^ 2) ?_) hmul.le
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
        Finset.mem_product, Finset.mem_product] at hr
      exact Finset.mem_product.mpr ⟨hr.1.1.1.2, hr.1.1.2.2⟩
    · intro ⟨y₁, y₂⟩ _
      set d : ℤ := (y₂ : ℤ) - (y₁ : ℤ)
      by_cases hb : d ∉ B
      · refine le_trans ?_ (hdiff d hb)
        refine Finset.card_le_card_of_injOn (fun r : (ℕ × ℕ) × (ℕ × ℕ) => (r.1.1, r.2.1)) ?_ ?_
        · intro r hr
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
            Finset.mem_product, Finset.mem_product, Finset.mem_product] at hr
          have hy1 : r.1.2 = y₁ := congrArg Prod.fst hr.2
          have hy2 : r.2.2 = y₂ := congrArg Prod.snd hr.2
          have hs : r.1.1 + r.1.2 = r.2.1 + r.2.2 := hr.1.1.2
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hr.1.1.1.1.1, hr.1.1.1.2.1⟩, ?_⟩)
          have h1 : (r.1.1 : ℤ) + r.1.2 = r.2.1 + r.2.2 := by exact_mod_cast hs
          rw [hy1, hy2] at h1
          dsimp only [d]; linarith
        · intro r₁ hr₁ r₂ hr₂ heq
          dsimp only at heq
          rw [Prod.mk.injEq] at heq
          rw [Finset.mem_coe, Finset.mem_filter] at hr₁ hr₂
          have h12 : r₁.1.2 = r₂.1.2 :=
            (congrArg Prod.fst hr₁.2).trans (congrArg Prod.fst hr₂.2).symm
          have h22 : r₁.2.2 = r₂.2.2 :=
            (congrArg Prod.snd hr₁.2).trans (congrArg Prod.snd hr₂.2).symm
          exact Prod.ext (Prod.ext heq.1 h12) (Prod.ext heq.2 h22)
      · have h0 : (Rgood.filter (fun r => (r.1.2, r.2.2) = (y₁, y₂))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro r hr
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hr
          have hs : r.1.1 + r.1.2 = r.2.1 + r.2.2 := hr.1.1.2
          have hy1 : r.1.2 = y₁ := congrArg Prod.fst hr.2
          have hy2 : r.2.2 = y₂ := congrArg Prod.snd hr.2
          have h1 : (r.1.1 : ℤ) + r.1.2 = r.2.1 + r.2.2 := by exact_mod_cast hs
          rw [hy1, hy2] at h1
          have hdeq : (r.1.1 : ℤ) - (r.2.1 : ℤ) = d := by
            dsimp only [d]; linarith
          exact hr.1.2.2 (hdeq ▸ not_not.mp hb)
        omega
  calc R.card
      ≤ (R0 ∪ Rbad ∪ Rgood).card := Finset.card_le_card hsub
    _ ≤ (R0 ∪ Rbad).card + Rgood.card := Finset.card_union_le _ _
    _ ≤ R0.card + Rbad.card + Rgood.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ X.card * Y.card + 960 * (X.card * Y.card) + 4 * 1152 ^ 2 * Y.card ^ 2 := by omega
    _ = 961 * X.card * Y.card + 4 * 1152 ^ 2 * Y.card ^ 2 := by ring

private lemma card_add_quad_le (k : ℕ) (Y : Finset ℕ) :
    (((shellFinset k ×ˢ Y) ×ˢ (shellFinset k ×ˢ Y)).filter
      (fun r => r.1.1 + r.1.2 = r.2.1 + r.2.2)).card ≤
      961 * (shellFinset k).card * Y.card + 4 * 1152 ^ 2 * Y.card ^ 2 :=
  card_add_quad_gen (shellFinset k) Y (badDiffs k) (badDiffs_card_le k) (shell_diff_card_le k)

private noncomputable def activeShells (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun k => 4 * pseq k ^ 2 ≤ n ∧ n < 394 * pseq k ^ 2)

private lemma activeShells_card_le_four (n : ℕ) : (activeShells n).card ≤ 4 := by
  by_cases hempty : (activeShells n).Nonempty
  · let k₀ := (activeShells n).min' hempty
    have hk₀_mem : k₀ ∈ activeShells n := Finset.min'_mem _ hempty
    rw [activeShells, Finset.mem_filter] at hk₀_mem
    have hsub : activeShells n ⊆ Finset.Ico k₀ (k₀ + 4) := by
      intro k hk
      have hk_le_min : k₀ ≤ k := Finset.min'_le _ k hk
      rw [Finset.mem_Ico]
      refine ⟨hk_le_min, ?_⟩
      by_contra hge
      rw [not_lt] at hge
      have h16 : 16 * pseq k₀ ≤ pseq k := by
        calc 16 * pseq k₀ = 2 ^ 4 * pseq k₀ := by ring
          _ ≤ pseq (k₀ + 4) := pseq_add_ge k₀ 4
          _ ≤ pseq k := pseq_le_of_le hge
      rw [activeShells, Finset.mem_filter] at hk
      have hbad : 394 * pseq k₀ ^ 2 < 4 * pseq k ^ 2 := by nlinarith
      omega
    calc (activeShells n).card ≤ (Finset.Ico k₀ (k₀ + 4)).card := Finset.card_le_card hsub
      _ = 4 := by simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty]

private noncomputable def gCount (k n : ℕ) : ℕ :=
  2 * (((shellFinset k ×ˢ (shellFinset k ∪ prefUnion k)).filter (fun q => q.1 + q.2 = n)).card)

private lemma f_le_sum_g (n : ℕ) :
    Boundless.Problems.Curated.ErdosRenyiThinBasis.f 2 basisSet n ≤
      ∑ k ∈ activeShells n, gCount k n := by
  let L := (Finset.univ : Finset (Fin 2 → Fin (n + 1))).filter
    (fun t => (∀ i, ((t i : ℕ) ∈ basisSet)) ∧ ∑ i, (t i : ℕ) = n)
  let R := (activeShells n).biUnion (fun k =>
    ((shellFinset k ×ˢ (shellFinset k ∪ prefUnion k)).filter (fun q => q.1 + q.2 = n)) ∪
    (((shellFinset k ∪ prefUnion k) ×ˢ shellFinset k).filter (fun q => q.1 + q.2 = n)))
  have hinj : Set.InjOn (fun t : Fin 2 → Fin (n + 1) => ((t 0 : ℕ), (t 1 : ℕ))) L := by
    intro t₁ _ t₂ _ heq
    ext j
    fin_cases j
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  have hmemR : ∀ t ∈ L, ((t 0 : ℕ), (t 1 : ℕ)) ∈ R := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have haB : (t 0 : ℕ) ∈ basisSet := ht.2.1 0
    have hbB : (t 1 : ℕ) ∈ basisSet := ht.2.1 1
    have hsum : (t 0 : ℕ) + (t 1 : ℕ) = n := by simpa [Fin.sum_univ_two] using ht.2.2
    rcases haB with ⟨j₁, hj₁⟩
    rcases hbB with ⟨j₂, hj₂⟩
    have hb1 := mem_shellFinset_bounds hj₁
    have hb2 := mem_shellFinset_bounds hj₂
    set k := max j₁ j₂
    have hk_bounds : 4 * pseq k ^ 2 ≤ n ∧ n < 394 * pseq k ^ 2 := by
      have hp1 : pseq j₁ ≤ pseq k := pseq_le_of_le (le_max_left _ _)
      have hp2 : pseq j₂ ≤ pseq k := pseq_le_of_le (le_max_right _ _)
      have hsq1 : pseq j₁ ^ 2 ≤ pseq k ^ 2 := Nat.pow_le_pow_left hp1 2
      have hsq2 : pseq j₂ ^ 2 ≤ pseq k ^ 2 := Nat.pow_le_pow_left hp2 2
      have hle4 : 4 * pseq k ^ 2 ≤ n := by
        rcases le_total j₁ j₂ with hle | hle
        · have hk_eq : k = j₂ := max_eq_right hle
          rw [hk_eq]; omega
        · have hk_eq : k = j₁ := max_eq_left hle
          rw [hk_eq]; omega
      have h197a : 197 * pseq j₁ ^ 2 ≤ 197 * pseq k ^ 2 := Nat.mul_le_mul_left 197 hsq1
      have h197b : 197 * pseq j₂ ^ 2 ≤ 197 * pseq k ^ 2 := Nat.mul_le_mul_left 197 hsq2
      exact ⟨hle4, by omega⟩
    have hk_le_n : k ≤ n := by
      have h2k : k < 2 ^ k := Nat.lt_two_pow_self
      have hpk := pseq_add_ge 0 k
      rw [zero_add, pseq_zero] at hpk
      have : 4 * k ≤ 4 * pseq k ^ 2 := by nlinarith
      omega
    have hk_act : k ∈ activeShells n := by
      rw [activeShells, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hk_le_n, hk_bounds⟩
    refine Finset.mem_biUnion.mpr ⟨k, hk_act, ?_⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_product, Finset.mem_product]
    rcases le_or_gt j₁ j₂ with hle | hgt
    · have hk_eq : k = j₂ := max_eq_right hle
      rw [hk_eq]
      right
      refine ⟨⟨?_, hj₂⟩, hsum⟩
      rw [Finset.mem_union]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · left; exact hj₁
      · right; exact Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_range.mpr hlt, hj₁⟩
    · have hk_eq : k = j₁ := max_eq_left hgt.le
      rw [hk_eq]
      left
      refine ⟨⟨hj₁, ?_⟩, hsum⟩
      rw [Finset.mem_union]
      right; exact Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_range.mpr hgt, hj₂⟩
  have hL_le_R : L.card ≤ R.card := Finset.card_le_card_of_injOn _ hmemR hinj
  have hswap : ∀ k,
      (((shellFinset k ∪ prefUnion k) ×ˢ shellFinset k).filter (fun q => q.1 + q.2 = n)).card =
      ((shellFinset k ×ˢ (shellFinset k ∪ prefUnion k)).filter (fun q => q.1 + q.2 = n)).card := by
    intro k
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, by omega⟩
    · intro q₁ _ q₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩,
        by omega⟩, rfl⟩
  have hf_eq : Boundless.Problems.Curated.ErdosRenyiThinBasis.f 2 basisSet n = L.card := rfl
  calc Boundless.Problems.Curated.ErdosRenyiThinBasis.f 2 basisSet n = L.card := hf_eq
    _ ≤ R.card := hL_le_R
    _ ≤ ∑ k ∈ activeShells n,
        ((((shellFinset k ×ˢ (shellFinset k ∪ prefUnion k)).filter (fun q => q.1 + q.2 = n)) ∪
          (((shellFinset k ∪ prefUnion k) ×ˢ shellFinset k).filter
            (fun q => q.1 + q.2 = n))).card) := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ activeShells n, gCount k n := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        have hu := Finset.card_union_le
          ((shellFinset k ×ˢ (shellFinset k ∪ prefUnion k)).filter (fun q => q.1 + q.2 = n))
          (((shellFinset k ∪ prefUnion k) ×ˢ shellFinset k).filter (fun q => q.1 + q.2 = n))
        rw [hswap k] at hu
        dsimp only [gCount]
        omega

private lemma basis_l2_bound :
    ∃ C : ℕ, ∀ x : ℕ, 1 ≤ x →
      ∑ n ∈ Finset.range (x + 1),
        (Boundless.Problems.Curated.ErdosRenyiThinBasis.f 2 basisSet n) ^ 2 ≤ C * x := by
  let K0 : ℕ := 16 * ((961 + 4 * 1152 ^ 2) * 1152 ^ 2)
  refine ⟨4 * K0, fun x _ => ?_⟩
  let shellRange := (Finset.range (x + 1)).filter (fun k => 4 * pseq k ^ 2 ≤ x)
  have hact_sub : ∀ n ∈ Finset.range (x + 1), activeShells n ⊆ shellRange := by
    intro n hn k hk
    rw [Finset.mem_range] at hn
    rw [activeShells, Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_lt_of_le hk.1 (by omega), le_trans hk.2.1 (Nat.lt_succ_iff.mp hn)⟩
  have hpt : ∀ n ∈ Finset.range (x + 1),
      (Boundless.Problems.Curated.ErdosRenyiThinBasis.f 2 basisSet n) ^ 2 ≤
        4 * ∑ k ∈ shellRange, gCount k n ^ 2 := by
    intro n hn
    have hf := f_le_sum_g n
    have hpow := Nat.pow_le_pow_left hf 2
    have hcs : (∑ k ∈ activeShells n, gCount k n) ^ 2 ≤
        (activeShells n).card * ∑ k ∈ activeShells n, gCount k n ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hcard := activeShells_card_le_four n
    have hsub : ∑ k ∈ activeShells n, gCount k n ^ 2 ≤ ∑ k ∈ shellRange, gCount k n ^ 2 :=
      Finset.sum_le_sum_of_subset (hact_sub n hn)
    calc (Boundless.Problems.Curated.ErdosRenyiThinBasis.f 2 basisSet n) ^ 2
        ≤ (∑ k ∈ activeShells n, gCount k n) ^ 2 := hpow
      _ ≤ (activeShells n).card * ∑ k ∈ activeShells n, gCount k n ^ 2 := hcs
      _ ≤ 4 * ∑ k ∈ activeShells n, gCount k n ^ 2 := Nat.mul_le_mul_right _ hcard
      _ ≤ 4 * ∑ k ∈ shellRange, gCount k n ^ 2 := Nat.mul_le_mul_left _ hsub
  have hshell_bound : ∀ k : ℕ, ∑ n ∈ Finset.range (x + 1), gCount k n ^ 2 ≤ K0 * pseq k ^ 2 := by
    intro k
    have hg_pt : ∀ n : ℕ, gCount k n ^ 2 ≤
        8 * ((shellFinset k ×ˢ shellFinset k).filter (fun q => q.1 + q.2 = n)).card ^ 2 +
        8 * ((shellFinset k ×ˢ prefUnion k).filter (fun q => q.1 + q.2 = n)).card ^ 2 := by
      intro n
      set cU := ((shellFinset k ×ˢ (shellFinset k ∪ prefUnion k)).filter
          (fun q => q.1 + q.2 = n)).card
      set c1 := ((shellFinset k ×ˢ shellFinset k).filter (fun q => q.1 + q.2 = n)).card
      set c2 := ((shellFinset k ×ˢ prefUnion k).filter (fun q => q.1 + q.2 = n)).card
      have hsub_u :
          (shellFinset k ×ˢ (shellFinset k ∪ prefUnion k)).filter (fun q => q.1 + q.2 = n) ⊆
          (shellFinset k ×ˢ shellFinset k).filter (fun q => q.1 + q.2 = n) ∪
          (shellFinset k ×ˢ prefUnion k).filter (fun q => q.1 + q.2 = n) := by
        intro q hq
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_union] at hq
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
          Finset.mem_product, Finset.mem_product]
        rcases hq.1.2 with h1 | h2
        · left; exact ⟨⟨hq.1.1, h1⟩, hq.2⟩
        · right; exact ⟨⟨hq.1.1, h2⟩, hq.2⟩
      have hcard_le : cU ≤ c1 + c2 := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
      change (2 * cU) ^ 2 ≤ 8 * c1 ^ 2 + 8 * c2 ^ 2
      have hsq1 : (2 * cU) ^ 2 ≤ (2 * (c1 + c2)) ^ 2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hcard_le) 2
      have hsq2 : (2 * (c1 + c2)) ^ 2 ≤ 8 * c1 ^ 2 + 8 * c2 ^ 2 := by
        zify
        nlinarith [sq_nonneg ((c1 : ℤ) - c2)]
      exact hsq1.trans hsq2
    have hsum_g : ∑ n ∈ Finset.range (x + 1), gCount k n ^ 2 ≤
        8 * ∑ n ∈ Finset.range (x + 1),
            ((shellFinset k ×ˢ shellFinset k).filter (fun q => q.1 + q.2 = n)).card ^ 2 +
        8 * ∑ n ∈ Finset.range (x + 1),
            ((shellFinset k ×ˢ prefUnion k).filter (fun q => q.1 + q.2 = n)).card ^ 2 := by
      calc ∑ n ∈ Finset.range (x + 1), gCount k n ^ 2
          ≤ ∑ n ∈ Finset.range (x + 1),
              (8 * ((shellFinset k ×ˢ shellFinset k).filter (fun q => q.1 + q.2 = n)).card ^ 2 +
               8 * ((shellFinset k ×ˢ prefUnion k).filter (fun q => q.1 + q.2 = n)).card ^ 2) :=
            Finset.sum_le_sum (fun n _ => hg_pt n)
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := (sum_sq_filter_eq_card (shellFinset k ×ˢ shellFinset k) x).trans
      (card_add_quad_le k (shellFinset k))
    have h2 := (sum_sq_filter_eq_card (shellFinset k ×ˢ prefUnion k) x).trans
      (card_add_quad_le k (prefUnion k))
    have hA : (shellFinset k).card ≤ 1152 * pseq k := shellFinset_card_le k
    have hB : (prefUnion k).card ≤ 1152 * pseq k := prefUnion_card_le k
    have h1_num : 961 * (shellFinset k).card * (shellFinset k).card +
        4 * 1152 ^ 2 * (shellFinset k).card ^ 2 ≤
        (961 + 4 * 1152 ^ 2) * (1152 * pseq k) ^ 2 := by nlinarith
    have h2_num : 961 * (shellFinset k).card * (prefUnion k).card +
        4 * 1152 ^ 2 * (prefUnion k).card ^ 2 ≤
        (961 + 4 * 1152 ^ 2) * (1152 * pseq k) ^ 2 := by nlinarith
    have hfinal : 8 * ((961 + 4 * 1152 ^ 2) * (1152 * pseq k) ^ 2) +
        8 * ((961 + 4 * 1152 ^ 2) * (1152 * pseq k) ^ 2) = K0 * pseq k ^ 2 := by
      dsimp only [K0]
      ring
    nlinarith
  have hsum_p_le_x : ∑ k ∈ shellRange, pseq k ^ 2 ≤ x := by
    by_cases hne : shellRange.Nonempty
    · let km := shellRange.max' hne
      have hkm_mem : km ∈ shellRange := Finset.max'_mem _ hne
      have hkm_le : 4 * pseq km ^ 2 ≤ x := (Finset.mem_filter.mp hkm_mem).2
      have hsub : shellRange ⊆ Finset.range (km + 1) := by
        intro k hk
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Finset.le_max' _ k hk
      calc ∑ k ∈ shellRange, pseq k ^ 2
          ≤ ∑ k ∈ Finset.range (km + 1), pseq k ^ 2 := Finset.sum_le_sum_of_subset hsub
        _ ≤ 2 * pseq km ^ 2 := sum_pseq_sq_le km
        _ ≤ x := by omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  calc ∑ n ∈ Finset.range (x + 1),
          (Boundless.Problems.Curated.ErdosRenyiThinBasis.f 2 basisSet n) ^ 2
      ≤ ∑ n ∈ Finset.range (x + 1), (4 * ∑ k ∈ shellRange, gCount k n ^ 2) :=
        Finset.sum_le_sum hpt
    _ = 4 * ∑ n ∈ Finset.range (x + 1), ∑ k ∈ shellRange, gCount k n ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = 4 * ∑ k ∈ shellRange, ∑ n ∈ Finset.range (x + 1), gCount k n ^ 2 := by
        rw [Finset.sum_comm]
    _ ≤ 4 * ∑ k ∈ shellRange, (K0 * pseq k ^ 2) :=
        Nat.mul_le_mul_left 4 (Finset.sum_le_sum (fun k _ => hshell_bound k))
    _ = (4 * K0) * ∑ k ∈ shellRange, pseq k ^ 2 := by
        dsimp only [K0]
        rw [← Finset.mul_sum]
        ring
    _ ≤ (4 * K0) * x := Nat.mul_le_mul_left (4 * K0) hsum_p_le_x

theorem caseTwo_proved : Boundless.Problems.Curated.ErdosRenyiThinBasis.CaseTwo :=
  ⟨basisSet, ⟨1331, basis_covers_tail⟩, basis_l2_bound⟩

end MATHNTAC0057Proof

theorem BR.solution : Boundless.Problems.Curated.ErdosRenyiThinBasis.CaseTwo :=
  MATHNTAC0057Proof.caseTwo_proved
