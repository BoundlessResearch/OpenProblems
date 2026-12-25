import Boundless.Problems.Curated.EnvyFreeRandomGood
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

namespace EnvyFreeRandomGoodProof

open scoped BigOperators
open Boundless.Problems.Curated.EnvyFreeRandomGood

private noncomputable def val {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  ∑ g ∈ S, w g

private def part {n m : ℕ} (A : Fin m → Fin n) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun g => A g = j)

private def IsEFX {n m : ℕ} (v : Fin n → Fin m → ℝ) (A : Fin m → Fin n) : Prop :=
  ∀ i j : Fin n, ∀ g ∈ part A j, val (v i) ((part A j).erase g) ≤ val (v i) (part A i)

private lemma val_empty {m : ℕ} (w : Fin m → ℝ) : val w ∅ = 0 := by
  simp [val]

private lemma val_erase {m : ℕ} (w : Fin m → ℝ) {S : Finset (Fin m)} {g : Fin m}
    (hg : g ∈ S) : val w (S.erase g) = val w S - w g := by
  unfold val
  have h := Finset.add_sum_erase S w hg
  linarith

private lemma val_insert {m : ℕ} (w : Fin m → ℝ) {S : Finset (Fin m)} {g : Fin m}
    (hg : g ∉ S) : val w (insert g S) = val w S + w g := by
  unfold val
  rw [Finset.sum_insert hg]
  ring

private lemma val_union_disjoint {m : ℕ} (w : Fin m → ℝ) {S T : Finset (Fin m)}
    (h : Disjoint S T) : val w (S ∪ T) = val w S + val w T := by
  unfold val
  exact Finset.sum_union h

private lemma val_mono {m : ℕ} {w : Fin m → ℝ} (hw : ∀ g, 0 ≤ w g)
    {S T : Finset (Fin m)} (hST : S ⊆ T) : val w S ≤ val w T := by
  unfold val
  exact Finset.sum_le_sum_of_subset_of_nonneg hST (fun g _ _ => hw g)

private lemma val_nonneg {m : ℕ} {w : Fin m → ℝ} (hw : ∀ g, 0 ≤ w g)
    (S : Finset (Fin m)) : 0 ≤ val w S := by
  unfold val
  exact Finset.sum_nonneg (fun g _ => hw g)

private lemma val_pos_of_nonempty {m : ℕ} {w : Fin m → ℝ} (hw : ∀ g, 0 < w g)
    {S : Finset (Fin m)} (hS : S.Nonempty) : 0 < val w S := by
  unfold val
  exact Finset.sum_pos (fun g _ => hw g) hS

private lemma efx_implies_efr {n m : ℕ} {v : Fin n → Fin m → ℝ}
    (hv : ∀ i g, 0 ≤ v i g) {A : Fin m → Fin n} (hA : IsEFX v A) : IsEFR v A := by
  intro i j
  change (((part A j).card : ℝ) - 1) * val (v i) (part A j) ≤
    ((part A j).card : ℝ) * val (v i) (part A i)
  have hsum :
      ∑ g ∈ part A j, val (v i) ((part A j).erase g) ≤
        ∑ _g ∈ part A j, val (v i) (part A i) :=
    Finset.sum_le_sum (fun g hg => hA i j g hg)
  have hlhs :
      ∑ g ∈ part A j, val (v i) ((part A j).erase g) =
        (((part A j).card : ℝ) - 1) * val (v i) (part A j) := by
    calc
      ∑ g ∈ part A j, val (v i) ((part A j).erase g)
          = ∑ g ∈ part A j, (val (v i) (part A j) - v i g) := by
            refine Finset.sum_congr rfl (fun g hg => val_erase (v i) hg)
      _ = ∑ _g ∈ part A j, val (v i) (part A j) - ∑ g ∈ part A j, v i g :=
            Finset.sum_sub_distrib _ _
      _ = ((part A j).card : ℝ) * val (v i) (part A j) - val (v i) (part A j) := by
            simp [val]
      _ = (((part A j).card : ℝ) - 1) * val (v i) (part A j) := by ring
  have hrhs :
      ∑ _g ∈ part A j, val (v i) (part A i) =
        ((part A j).card : ℝ) * val (v i) (part A i) := by
    simp
  rw [hlhs, hrhs] at hsum
  have _ := hv
  exact hsum

private def natPowSum {m : ℕ} (S : Finset (Fin m)) : ℕ :=
  ∑ g ∈ S, 2 ^ (g : ℕ)

private lemma sum_two_pow_lt (k : ℕ) :
    ∑ j ∈ Finset.range k, 2 ^ j < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma natPowSum_lt_pow {m : ℕ} (S : Finset (Fin m)) (k : ℕ)
    (hk : ∀ g ∈ S, (g : ℕ) < k) : natPowSum S < 2 ^ k := by
  unfold natPowSum
  have hsub : S.image (fun g : Fin m => (g : ℕ)) ⊆ Finset.range k := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
    exact Finset.mem_range.mpr (hk g hg)
  have heq : ∑ g ∈ S, 2 ^ (g : ℕ) =
      ∑ x ∈ S.image (fun g : Fin m => (g : ℕ)), 2 ^ x := by
    symm
    exact Finset.sum_image (fun a _ b _ h => Fin.ext h)
  rw [heq]
  calc
    ∑ x ∈ S.image (fun g : Fin m => (g : ℕ)), 2 ^ x
        ≤ ∑ x ∈ Finset.range k, 2 ^ x := Finset.sum_le_sum_of_subset hsub
    _ < 2 ^ k := sum_two_pow_lt k

private lemma natPowSum_injective {m : ℕ} : Function.Injective (@natPowSum m) := by
  intro S T hST
  by_contra hne
  have hsym : ((S \ T) ∪ (T \ S)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 : S \ T = ∅ := Finset.subset_empty.mp (Finset.subset_union_left.trans hemp.subset)
    have h2 : T \ S = ∅ := Finset.subset_empty.mp (Finset.subset_union_right.trans hemp.subset)
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h1)
      (Finset.sdiff_eq_empty_iff_subset.mp h2))
  let k : Fin m := ((S \ T) ∪ (T \ S)).max' hsym
  have hk_mem : k ∈ (S \ T) ∪ (T \ S) := Finset.max'_mem _ hsym
  have hk_ge : ∀ x ∈ (S \ T) ∪ (T \ S), x ≤ k := fun x hx => Finset.le_max' _ x hx
  have hgt_eq : ∀ x : Fin m, k < x → (x ∈ S ↔ x ∈ T) := by
    intro x hx
    constructor
    · intro hxS
      by_contra hxT
      have hmem : x ∈ (S \ T) ∪ (T \ S) :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxS, hxT⟩)
      exact not_le_of_gt hx (hk_ge x hmem)
    · intro hxT
      by_contra hxS
      have hmem : x ∈ (S \ T) ∪ (T \ S) :=
        Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxT, hxS⟩)
      exact not_le_of_gt hx (hk_ge x hmem)
  have hsplit : ∀ U : Finset (Fin m),
      natPowSum U = natPowSum (U.filter (fun x => x < k)) +
        natPowSum (U.filter (fun x => k = x)) +
        natPowSum (U.filter (fun x => k < x)) := by
    intro U
    unfold natPowSum
    have h1 : U = U.filter (fun x => x ≤ k) ∪ U.filter (fun x => k < x) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        rcases le_or_gt x k with hle | hgt
        · exact Or.inl ⟨hx, hle⟩
        · exact Or.inr ⟨hx, hgt⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hd1 : Disjoint (U.filter (fun x => x ≤ k)) (U.filter (fun x => k < x)) := by
      rw [Finset.disjoint_filter]
      intro x _ hle hgt
      exact not_lt_of_ge hle hgt
    have h2 : U.filter (fun x => x ≤ k) =
        U.filter (fun x => x < k) ∪ U.filter (fun x => k = x) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hle⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr ⟨hx, heq.symm⟩
      · rintro (⟨hx, hlt⟩ | ⟨hx, heq⟩)
        · exact ⟨hx, le_of_lt hlt⟩
        · exact ⟨hx, le_of_eq heq.symm⟩
    have hd2 : Disjoint (U.filter (fun x => x < k)) (U.filter (fun x => k = x)) := by
      rw [Finset.disjoint_filter]
      intro x _ hlt heq
      exact ne_of_lt hlt heq.symm
    conv_lhs => rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2]
  have hhi : S.filter (fun x => k < x) = T.filter (fun x => k < x) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, h⟩ => ⟨(hgt_eq x h).mp hx, h⟩, fun ⟨hx, h⟩ => ⟨(hgt_eq x h).mpr hx, h⟩⟩
  have hSlt : natPowSum (S.filter (fun x => x < k)) < 2 ^ (k : ℕ) :=
    natPowSum_lt_pow _ k (fun g hg => (Finset.mem_filter.mp hg).2)
  have hTlt : natPowSum (T.filter (fun x => x < k)) < 2 ^ (k : ℕ) :=
    natPowSum_lt_pow _ k (fun g hg => (Finset.mem_filter.mp hg).2)
  rw [hsplit S, hsplit T, hhi] at hST
  rcases Finset.mem_union.mp hk_mem with hkS | hkT
  · rcases Finset.mem_sdiff.mp hkS with ⟨h1, h2⟩
    have hSmid : S.filter (fun x => k = x) = {k} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, hx⟩ => hx.symm, fun hx => ⟨hx ▸ h1, hx.symm⟩⟩
    have hTmid : T.filter (fun x => k = x) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx hkx
      exact h2 (hkx ▸ hx)
    rw [hSmid, hTmid] at hST
    unfold natPowSum at hSlt hTlt
    simp only [natPowSum, Finset.sum_singleton, Finset.sum_empty] at hST
    omega
  · rcases Finset.mem_sdiff.mp hkT with ⟨h1, h2⟩
    have hTmid : T.filter (fun x => k = x) = {k} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, hx⟩ => hx.symm, fun hx => ⟨hx ▸ h1, hx.symm⟩⟩
    have hSmid : S.filter (fun x => k = x) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx hkx
      exact h2 (hkx ▸ hx)
    rw [hSmid, hTmid] at hST
    unfold natPowSum at hSlt hTlt
    simp only [natPowSum, Finset.sum_singleton, Finset.sum_empty] at hST
    omega

private noncomputable def powSum {m : ℕ} (S : Finset (Fin m)) : ℝ :=
  ∑ g ∈ S, (2 : ℝ) ^ (g : ℕ)

private lemma powSum_eq_natCast {m : ℕ} (S : Finset (Fin m)) :
    powSum S = (natPowSum S : ℝ) := by
  simp [powSum, natPowSum]

private lemma powSum_ne {m : ℕ} {S T : Finset (Fin m)} (h : S ≠ T) :
    powSum S ≠ powSum T := by
  rw [powSum_eq_natCast, powSum_eq_natCast]
  intro heq
  exact h (natPowSum_injective (Nat.cast_injective heq))

private def NonDeg {n m : ℕ} (v : Fin n → Fin m → ℝ) : Prop :=
  (∀ i g, 0 < v i g) ∧
    (∀ i (S T : Finset (Fin m)), S ≠ T → val (v i) S ≠ val (v i) T)

private noncomputable def vEps {n m : ℕ} (v : Fin n → Fin m → ℝ) (ε : ℝ) :
    Fin n → Fin m → ℝ :=
  fun i g => v i g + ε * (2 : ℝ) ^ (g : ℕ)

private lemma val_vEps {n m : ℕ} (v : Fin n → Fin m → ℝ) (ε : ℝ) (i : Fin n)
    (S : Finset (Fin m)) :
    val (vEps v ε i) S = val (v i) S + ε * powSum S := by
  unfold val vEps powSum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma exists_nondeg_delta {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → NonDeg (vEps v ε) := by
  classical
  let triples : Finset (Fin n × Finset (Fin m) × Finset (Fin m)) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)
  let bad : Finset ℝ :=
    triples.image (fun p => (val (v p.1) p.2.2 - val (v p.1) p.2.1) /
      (powSum p.2.1 - powSum p.2.2))
  let posBad : Finset ℝ := bad.filter (fun x => 0 < x)
  by_cases hne : posBad.Nonempty
  · refine ⟨posBad.min' hne, (Finset.mem_filter.mp (Finset.min'_mem posBad hne)).2, ?_⟩
    intro ε hε0 hεlt
    refine ⟨?_, ?_⟩
    · intro i g
      dsimp only [vEps]
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (g : ℕ) := by positivity
      have h0 := hv i g
      nlinarith
    · intro i S T hST heq
      rw [val_vEps, val_vEps] at heq
      have hden : powSum S - powSum T ≠ 0 := sub_ne_zero.mpr (powSum_ne hST)
      have hεeq : ε = (val (v i) T - val (v i) S) / (powSum S - powSum T) := by
        rw [eq_div_iff hden]
        linarith
      have hmem : ε ∈ posBad := by
        rw [Finset.mem_filter]
        refine ⟨?_, hε0⟩
        rw [hεeq]
        exact Finset.mem_image.mpr ⟨(i, S, T), by simp [triples], rfl⟩
      exact not_le_of_gt hεlt (Finset.min'_le posBad ε hmem)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro ε hε0 _
    refine ⟨?_, ?_⟩
    · intro i g
      dsimp only [vEps]
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (g : ℕ) := by positivity
      have h0 := hv i g
      nlinarith
    · intro i S T hST heq
      rw [val_vEps, val_vEps] at heq
      have hden : powSum S - powSum T ≠ 0 := sub_ne_zero.mpr (powSum_ne hST)
      have hεeq : ε = (val (v i) T - val (v i) S) / (powSum S - powSum T) := by
        rw [eq_div_iff hden]
        linarith
      have hmem : ε ∈ posBad := by
        rw [Finset.mem_filter]
        refine ⟨?_, hε0⟩
        rw [hεeq]
        exact Finset.mem_image.mpr ⟨(i, S, T), by simp [triples], rfl⟩
      exact hne ⟨ε, hmem⟩

private lemma exists_efr_of_nondeg_efx {n m : ℕ}
    (hnd : ∀ v' : Fin n → Fin m → ℝ, NonDeg v' → ∃ A : Fin m → Fin n, IsEFX v' A) :
    ∀ v : Fin n → Fin m → ℝ, (∀ i g, 0 ≤ v i g) → ∃ A : Fin m → Fin n, IsEFR v A := by
  intro v hv
  rcases exists_nondeg_delta v hv with ⟨δ, hδpos, hδ⟩
  have hstep : ∀ k : ℕ, ∃ A : Fin m → Fin n, IsEFR (vEps v (δ / ((k : ℝ) + 2))) A := by
    intro k
    have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hε0 : 0 < δ / ((k : ℝ) + 2) := div_pos hδpos hkpos
    have hεlt : δ / ((k : ℝ) + 2) < δ := by
      rw [div_lt_iff₀ hkpos]
      nlinarith
    have hnd_k := hδ (δ / ((k : ℝ) + 2)) hε0 hεlt
    rcases hnd _ hnd_k with ⟨A, hA⟩
    exact ⟨A, efx_implies_efr (fun i g => le_of_lt (hnd_k.1 i g)) hA⟩
  choose seq hseq using hstep
  rcases Finite.exists_infinite_fiber seq with ⟨A, hinf⟩
  refine ⟨A, ?_⟩
  intro i j
  change (((part A j).card : ℝ) - 1) * val (v i) (part A j) ≤
    ((part A j).card : ℝ) * val (v i) (part A i)
  refine le_of_forall_pos_le_add ?_
  intro η hη
  let B : ℝ := (((part A j).card : ℝ) + 1) * (powSum (part A i) + powSum (part A j)) + 1
  have hBpos : 0 < B := by
    have h1 : 0 ≤ powSum (part A i) := Finset.sum_nonneg (fun _ _ => by positivity)
    have h2 : 0 ≤ powSum (part A j) := Finset.sum_nonneg (fun _ _ => by positivity)
    have h3 : (0 : ℝ) ≤ ((part A j).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  obtain ⟨K, hK⟩ := exists_nat_gt (δ * B / η)
  have hlt_inf : (seq ⁻¹' {A} \ (Finset.range K : Set ℕ)).Infinite :=
    (Set.infinite_coe_iff.mp hinf).sdiff (Finset.finite_toSet (Finset.range K))
  rcases hlt_inf.nonempty with ⟨k, hkA, hkge⟩
  have hseqk : seq k = A := hkA
  have hgeK : K ≤ k := by
    by_contra hlt
    exact hkge (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)))
  have hεk := hseq k
  rw [hseqk] at hεk
  have hineq := hεk i j
  change (((part A j).card : ℝ) - 1) * val (vEps v (δ / ((k : ℝ) + 2)) i) (part A j) ≤
    ((part A j).card : ℝ) * val (vEps v (δ / ((k : ℝ) + 2)) i) (part A i) at hineq
  rw [val_vEps, val_vEps] at hineq
  set ε : ℝ := δ / ((k : ℝ) + 2)
  have hk2pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hεpos : 0 < ε := div_pos hδpos hk2pos
  have hεB : ε * B ≤ η := by
    have hK_le_k : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hgeK
    have h1 : δ * B / η < (k : ℝ) + 2 := by linarith
    have h2 : δ * B < ((k : ℝ) + 2) * η := (div_lt_iff₀ hη).mp h1
    have h3 : δ / ((k : ℝ) + 2) * B < η := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hk2pos]
      linarith
    exact le_of_lt h3
  have hpowj_nn : 0 ≤ powSum (part A j) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hpowi_nn : 0 ≤ powSum (part A i) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hdiff :
      ((part A j).card : ℝ) * (ε * powSum (part A i)) -
        (((part A j).card : ℝ) - 1) * (ε * powSum (part A j)) ≤ ε * B := by
    have hmul :
        ((part A j).card : ℝ) * powSum (part A i) -
          (((part A j).card : ℝ) - 1) * powSum (part A j) ≤ B := by
      dsimp [B]
      have hcj : (0 : ℝ) ≤ ((part A j).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have := mul_le_mul_of_nonneg_left hmul (le_of_lt hεpos)
    linarith
  linarith

private lemma exists_efx_one {m : ℕ} (v : Fin 1 → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g) : ∃ A : Fin m → Fin 1, IsEFX v A := by
  refine ⟨fun _ => 0, ?_⟩
  intro i j g hg
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  exact val_mono (hv 0) (Finset.erase_subset g _)

private lemma exists_efx_small_m {n m : ℕ} (hm : m ≤ n) (v : Fin n → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g) : ∃ A : Fin m → Fin n, IsEFX v A := by
  let A : Fin m → Fin n := fun g => ⟨g.1, lt_of_lt_of_le g.2 hm⟩
  refine ⟨A, ?_⟩
  intro i j g hg
  have hsub : (part A j).erase g = ∅ := by
    ext x
    simp only [Finset.mem_erase, part, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    intro hne hxj
    have hgj : A g = j := (Finset.mem_filter.mp hg).2
    have hval : (x : ℕ) = (g : ℕ) := by
      have hA : A x = A g := hxj.trans hgj.symm
      exact congrArg (fun u : Fin n => u.val) hA
    exact hne (Fin.ext hval)
  rw [hsub, val_empty]
  exact val_nonneg (hv i) _

private def part2 {m : ℕ} (S : Finset (Fin m)) (c : Fin m → Fin 2) (i : Fin 2) :
    Finset (Fin m) :=
  S.filter (fun g => c g = i)

private lemma part2_disjoint {m : ℕ} (S : Finset (Fin m)) (c : Fin m → Fin 2) :
    Disjoint (part2 S c 0) (part2 S c 1) := by
  unfold part2
  rw [Finset.disjoint_filter]
  intro g _ h0 h1
  have : (0 : Fin 2) = 1 := h0.symm.trans h1
  exact absurd this (by decide)

private lemma part2_union {m : ℕ} (S : Finset (Fin m)) (c : Fin m → Fin 2) :
    part2 S c 0 ∪ part2 S c 1 = S := by
  ext g
  simp only [Finset.mem_union, part2, Finset.mem_filter]
  constructor
  · rintro (⟨hg, _⟩ | ⟨hg, _⟩) <;> exact hg
  · intro hg
    rcases (show c g = 0 ∨ c g = 1 by omega) with h | h
    · exact Or.inl ⟨hg, h⟩
    · exact Or.inr ⟨hg, h⟩

private lemma part2_update_eq {m : ℕ} (S : Finset (Fin m)) (c : Fin m → Fin 2)
    {g : Fin m} (hg : g ∈ S) (i : Fin 2) :
    part2 S (Function.update c g i) i = insert g (part2 S c i) := by
  ext x
  simp only [part2, Finset.mem_filter, Finset.mem_insert]
  by_cases hxg : x = g
  · subst hxg
    simp [hg]
  · simp [hxg]

private lemma part2_update_ne {m : ℕ} (S : Finset (Fin m)) (c : Fin m → Fin 2)
    (g : Fin m) {i j : Fin 2} (hij : i ≠ j) :
    part2 S (Function.update c g i) j = (part2 S c j).erase g := by
  ext x
  simp only [part2, Finset.mem_filter, Finset.mem_erase]
  by_cases hxg : x = g
  · subst hxg
    simp [hij]
  · simp [hxg]

private noncomputable def min2 {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m))
    (c : Fin m → Fin 2) : ℝ :=
  min (val w (part2 S c 0)) (val w (part2 S c 1))

private lemma exists_pr_part2 {m : ℕ} {w : Fin m → ℝ} (hw : ∀ g, 0 < w g)
    (S : Finset (Fin m)) (c₀ : Fin m → Fin 2) :
    ∃ c : Fin m → Fin 2,
      min2 w S c₀ ≤ min2 w S c ∧
      (∀ i j : Fin 2, ∀ g ∈ part2 S c j,
        val w ((part2 S c j).erase g) ≤ val w (part2 S c i)) := by
  classical
  obtain ⟨c, _, hcmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin m → Fin 2)) (min2 w S)
      Finset.univ_nonempty
  refine ⟨c, hcmax c₀ (Finset.mem_univ c₀), ?_⟩
  intro i j g hg
  by_contra hlt
  push Not at hlt
  have hgj : g ∈ S := (Finset.mem_filter.mp hg).1
  have hcg : c g = j := (Finset.mem_filter.mp hg).2
  have hij : i ≠ j := by
    rintro rfl
    have he := val_erase w hg
    have hwg := hw g
    linarith
  have hgi_not : g ∉ part2 S c i := by
    simp only [part2, Finset.mem_filter, not_and]
    intro _ hci
    exact hij (hci.symm.trans hcg)
  let c' : Fin m → Fin 2 := Function.update c g i
  have hpi : val w (part2 S c' i) = val w (part2 S c i) + w g := by
    rw [part2_update_eq S c hgj i, val_insert w hgi_not]
  have hpj : val w (part2 S c' j) = val w ((part2 S c j).erase g) := by
    rw [part2_update_ne S c g hij]
  have hmin_eq : min2 w S c = val w (part2 S c i) := by
    have hlt_j : val w (part2 S c i) < val w (part2 S c j) := by
      have he := val_erase w hg
      have hwg := hw g
      linarith
    fin_cases i <;> fin_cases j <;> simp_all [min2, le_of_lt]
  have hmin_gt : min2 w S c < min2 w S c' := by
    have hwg := hw g
    have h1 : val w (part2 S c i) < val w (part2 S c' i) := by linarith
    have h2 : val w (part2 S c i) < val w (part2 S c' j) := by linarith
    rw [hmin_eq]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact lt_min h1 h2
    · exact lt_min h2 h1
    · exact absurd rfl hij
  exact not_le_of_gt hmin_gt (hcmax c' (Finset.mem_univ c'))

private lemma exists_efx_two_nondeg {m : ℕ} {v : Fin 2 → Fin m → ℝ}
    (hnd : NonDeg v) : ∃ A : Fin m → Fin 2, IsEFX v A := by
  obtain ⟨c, _, hc_efx⟩ := exists_pr_part2 (hnd.1 0) Finset.univ (fun _ => 0)
  by_cases h1 : val (v 1) (part2 Finset.univ c 0) ≤ val (v 1) (part2 Finset.univ c 1)
  · refine ⟨c, ?_⟩
    intro i j g hg
    fin_cases i
    · exact hc_efx 0 j g hg
    · fin_cases j
      · have hmono : val (v 1) ((part2 Finset.univ c 0).erase g) ≤
            val (v 1) (part2 Finset.univ c 0) :=
          val_mono (fun x => le_of_lt (hnd.1 1 x)) (Finset.erase_subset g _)
        exact hmono.trans h1
      · exact val_mono (fun x => le_of_lt (hnd.1 1 x)) (Finset.erase_subset g _)
  · push Not at h1
    let A : Fin m → Fin 2 := fun g => if c g = 0 then 1 else 0
    have hA0 : part A 0 = part2 Finset.univ c 1 := by
      ext g
      simp only [part, part2, Finset.mem_filter, Finset.mem_univ, true_and, A]
      rcases (show c g = 0 ∨ c g = 1 by omega) with h | h <;> simp [h]
    have hA1 : part A 1 = part2 Finset.univ c 0 := by
      ext g
      simp only [part, part2, Finset.mem_filter, Finset.mem_univ, true_and, A]
      rcases (show c g = 0 ∨ c g = 1 by omega) with h | h <;> simp [h]
    refine ⟨A, ?_⟩
    intro i j g hg
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [hA0] at hg ⊢
        exact hc_efx 1 1 g hg
      · rw [hA1] at hg ⊢
        rw [hA0]
        exact hc_efx 1 0 g hg
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [hA0] at hg ⊢
        rw [hA1]
        have hmono : val (v 1) ((part2 Finset.univ c 1).erase g) ≤
            val (v 1) (part2 Finset.univ c 1) :=
          val_mono (fun x => le_of_lt (hnd.1 1 x)) (Finset.erase_subset g _)
        exact hmono.trans (le_of_lt h1)
      · rw [hA1] at hg ⊢
        exact val_mono (fun x => le_of_lt (hnd.1 1 x)) (Finset.erase_subset g _)

private def efxFeas3 {m : ℕ} (w : Fin m → ℝ) (c : Fin m → Fin 3) (i : Fin 3) : Prop :=
  ∀ j : Fin 3, ∀ g ∈ part c j, val w ((part c j).erase g) ≤ val w (part c i)

private lemma efxFeas3_of_max {m : ℕ} {w : Fin m → ℝ} (hw : ∀ g, 0 ≤ w g)
    (c : Fin m → Fin 3) (i : Fin 3)
    (hmax : ∀ j : Fin 3, val w (part c j) ≤ val w (part c i)) :
    efxFeas3 w c i := by
  intro j g _
  exact (val_mono hw (Finset.erase_subset g _)).trans (hmax j)

private lemma exists_max_bundle3 {m : ℕ} (w : Fin m → ℝ) (c : Fin m → Fin 3) :
    ∃ i : Fin 3, ∀ j : Fin 3, val w (part c j) ≤ val w (part c i) := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun j => val w (part c j))
      Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

private noncomputable def min3 {m : ℕ} (w : Fin m → ℝ) (c : Fin m → Fin 3) : ℝ :=
  min (val w (part c 0)) (min (val w (part c 1)) (val w (part c 2)))

private lemma min3_le {m : ℕ} (w : Fin m → ℝ) (c : Fin m → Fin 3) (i : Fin 3) :
    min3 w c ≤ val w (part c i) := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private lemma le_min3 {m : ℕ} (w : Fin m → ℝ) (c : Fin m → Fin 3) {r : ℝ}
    (h : ∀ i : Fin 3, r ≤ val w (part c i)) : r ≤ min3 w c :=
  le_min (h 0) (le_min (h 1) (h 2))

private lemma lt_min3 {m : ℕ} (w : Fin m → ℝ) (c : Fin m → Fin 3) {r : ℝ}
    (h : ∀ i : Fin 3, r < val w (part c i)) : r < min3 w c :=
  lt_min (h 0) (lt_min (h 1) (h 2))

private lemma exists_min3_attained {m : ℕ} (w : Fin m → ℝ) (c : Fin m → Fin 3) :
    ∃ i : Fin 3, val w (part c i) = min3 w c := by
  rcases le_total (val w (part c 1)) (val w (part c 2)) with h12 | h21
  · rcases le_total (val w (part c 0)) (val w (part c 1)) with h01 | h10
    · exact ⟨0, by simp [min3, min_eq_left h12, min_eq_left h01]⟩
    · exact ⟨1, by simp [min3, min_eq_left h12, min_eq_right h10]⟩
  · rcases le_total (val w (part c 0)) (val w (part c 2)) with h02 | h20
    · exact ⟨0, by simp [min3, min_eq_right h21, min_eq_left h02]⟩
    · exact ⟨2, by simp [min3, min_eq_right h21, min_eq_right h20]⟩

private lemma part_update_eq {m : ℕ} (c : Fin m → Fin 3) (g : Fin m) (i : Fin 3) :
    part (Function.update c g i) i = insert g (part c i) := by
  ext x
  simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases hxg : x = g
  · subst hxg
    simp
  · simp [hxg]

private lemma part_update_ne {m : ℕ} (c : Fin m → Fin 3) (g : Fin m) {i j : Fin 3}
    (hij : i ≠ j) :
    part (Function.update c g i) j = (part c j).erase g := by
  ext x
  simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases hxg : x = g
  · subst hxg
    simp [hij]
  · simp [hxg]

private lemma part_disjoint {m : ℕ} (c : Fin m → Fin 3) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (part c i) (part c j) := by
  unfold part
  rw [Finset.disjoint_filter]
  intro g _ hi hj
  exact hij (hi.symm.trans hj)

private lemma exists_nonempty_part3 {m : ℕ} (hm : 3 ≤ m) :
    ∃ c : Fin m → Fin 3, ∀ i : Fin 3, (part c i).Nonempty := by
  let c : Fin m → Fin 3 := fun g =>
    if g.1 = 0 then 0 else if g.1 = 1 then 1 else 2
  refine ⟨c, ?_⟩
  intro i
  fin_cases i
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp [part, c]
  · refine ⟨⟨1, by omega⟩, ?_⟩
    simp [part, c]
  · refine ⟨⟨2, by omega⟩, ?_⟩
    simp [part, c]

private lemma exists_pr_part3 {m : ℕ} (hm : 3 ≤ m) {w : Fin m → ℝ}
    (hwpos : ∀ g, 0 < w g)
    (hwnd : ∀ S T : Finset (Fin m), S ≠ T → val w S ≠ val w T)
    (c₀ : Fin m → Fin 3) :
    ∃ c : Fin m → Fin 3,
      min3 w c₀ ≤ min3 w c ∧ 0 < min3 w c ∧ (∀ i : Fin 3, efxFeas3 w c i) := by
  classical
  obtain ⟨c, _, hcmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin m → Fin 3)) (min3 w)
      Finset.univ_nonempty
  obtain ⟨c_ne, hc_ne⟩ := exists_nonempty_part3 hm
  have hc_pos : 0 < min3 w c := by
    have hpos_ne : 0 < min3 w c_ne :=
      lt_min3 w c_ne (fun i => val_pos_of_nonempty hwpos (hc_ne i))
    exact lt_of_lt_of_le hpos_ne (hcmax c_ne (Finset.mem_univ c_ne))
  have hall_ne : ∀ r : Fin 3, (part c r).Nonempty := by
    intro r
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle := min3_le w c r
    rw [hemp, val_empty] at hle
    linarith
  refine ⟨c, hcmax c₀ (Finset.mem_univ c₀), hc_pos, ?_⟩
  intro i j g hg
  by_contra hlt
  push Not at hlt
  obtain ⟨l, hl_eq⟩ := exists_min3_attained w c
  have hl_le_i : val w (part c l) ≤ val w (part c i) := hl_eq.symm ▸ min3_le w c i
  have hlj : l ≠ j := by
    rintro rfl
    have he := val_erase w hg
    have hwg := hwpos g
    linarith
  have hgl_not : g ∉ part c l := by
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcg : c g = j := (Finset.mem_filter.mp hg).2
    rw [hcg]
    exact hlj.symm
  let c' : Fin m → Fin 3 := Function.update c g l
  have hgt_all : ∀ r : Fin 3, min3 w c < val w (part c' r) := by
    intro r
    by_cases hrl : r = l
    · rw [hrl, part_update_eq c g l, val_insert w hgl_not, ← hl_eq]
      linarith [hwpos g]
    · by_cases hrj : r = j
      · subst hrj
        rw [part_update_ne c g hlj, ← hl_eq]
        linarith
      · have hgr_not : g ∉ part c r := by
          simp only [part, Finset.mem_filter, Finset.mem_univ, true_and]
          have hcg : c g = j := (Finset.mem_filter.mp hg).2
          rw [hcg]
          exact Ne.symm hrj
        rw [part_update_ne c g (Ne.symm hrl), Finset.erase_eq_of_notMem hgr_not]
        have hdisj := part_disjoint c hrl
        have hneq_set : part c r ≠ part c l := by
          intro heq
          rcases hall_ne r with ⟨x, hx⟩
          exact Finset.disjoint_left.mp hdisj hx (heq ▸ hx)
        have hneq_val := hwnd _ _ hneq_set
        have hle := min3_le w c r
        rw [← hl_eq] at hle ⊢
        exact lt_of_le_of_ne hle (Ne.symm hneq_val)
  exact not_le_of_gt (lt_min3 w c' hgt_all) (hcmax c' (Finset.mem_univ c'))

private def Inv3 {m : ℕ} (v : Fin 3 → Fin m → ℝ) (c : Fin m → Fin 3) : Prop :=
  efxFeas3 (v 0) c 0 ∧ efxFeas3 (v 0) c 1 ∧ (efxFeas3 (v 1) c 2 ∨ efxFeas3 (v 2) c 2)

private noncomputable def phi3 {m : ℕ} (v : Fin 3 → Fin m → ℝ) (c : Fin m → Fin 3) : ℝ :=
  min (val (v 0) (part c 0)) (val (v 0) (part c 1))

private lemma permute_part3 {m : ℕ} (c : Fin m → Fin 3) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    part (fun g => σ (c g)) i = part c (σ.symm i) := by
  ext g
  simp only [part, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (Equiv.eq_symm_apply σ).symm

private lemma efx_of_matching {m : ℕ} {v : Fin 3 → Fin m → ℝ} {c : Fin m → Fin 3}
    (σ : Equiv.Perm (Fin 3)) (h : ∀ a : Fin 3, efxFeas3 (v a) c (σ a)) :
    ∃ A : Fin m → Fin 3, IsEFX v A := by
  refine ⟨fun g => σ.symm (c g), ?_⟩
  intro a b g hg
  rw [permute_part3 c σ.symm b] at hg ⊢
  rw [permute_part3 c σ.symm a, Equiv.symm_symm]
  exact h a (σ b) g hg

private lemma inv_of_efx_agent0 {m : ℕ} {v : Fin 3 → Fin m → ℝ} (hv : ∀ i g, 0 ≤ v i g)
    {c : Fin m → Fin 3} (hc : ∀ i : Fin 3, efxFeas3 (v 0) c i) :
    ∃ c' : Fin m → Fin 3, Inv3 v c' ∧ min3 (v 0) c ≤ phi3 v c' := by
  obtain ⟨b, hb⟩ := exists_max_bundle3 (v 1) c
  let σ : Equiv.Perm (Fin 3) := Equiv.swap b 2
  let c' : Fin m → Fin 3 := fun g => σ (c g)
  have hfeas : ∀ (w : Fin m → ℝ) (i : Fin 3),
      efxFeas3 w c' i ↔ efxFeas3 w c (σ.symm i) := by
    intro w i
    constructor
    · intro hi j g hg
      have hg' : g ∈ part c' (σ j) := by
        rw [permute_part3 c σ (σ j), Equiv.symm_apply_apply]
        exact hg
      have hres := hi (σ j) g hg'
      rw [permute_part3 c σ (σ j), Equiv.symm_apply_apply, permute_part3 c σ i] at hres
      exact hres
    · intro hi j g hg
      rw [permute_part3 c σ j] at hg ⊢
      rw [permute_part3 c σ i]
      exact hi (σ.symm j) g hg
  have hinv : Inv3 v c' := by
    refine ⟨(hfeas (v 0) 0).mpr (hc _), (hfeas (v 0) 1).mpr (hc _), Or.inl ?_⟩
    rw [hfeas (v 1) 2]
    have hσ2 : σ.symm 2 = b := by
      simp [σ, Equiv.swap_apply_right]
    rw [hσ2]
    exact efxFeas3_of_max (hv 1) c b hb
  refine ⟨c', hinv, ?_⟩
  refine le_min ?_ ?_
  · rw [permute_part3 c σ 0]
    exact min3_le (v 0) c _
  · rw [permute_part3 c σ 1]
    exact min3_le (v 0) c _

private lemma exists_min_subset_gt {m : ℕ} {w : Fin m → ℝ} {S : Finset (Fin m)} {t : ℝ}
    (hS : t < val w S) :
    ∃ T : Finset (Fin m), T ⊆ S ∧ t < val w T ∧
      ∀ g ∈ T, val w (T.erase g) ≤ t := by
  classical
  let cands : Finset (Finset (Fin m)) := S.powerset.filter (fun T => t < val w T)
  have hne : cands.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, hS⟩⟩
  obtain ⟨T, hTmem, hTmin⟩ := Finset.exists_min_image cands Finset.card hne
  rcases Finset.mem_filter.mp hTmem with ⟨hTpow, hTgt⟩
  refine ⟨T, Finset.mem_powerset.mp hTpow, hTgt, ?_⟩
  intro g hg
  by_contra hgt
  push Not at hgt
  have hmem' : T.erase g ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset g T).trans (Finset.mem_powerset.mp hTpow)),
      hgt⟩
  have hle := hTmin (T.erase g) hmem'
  have hlt := Finset.card_erase_lt_of_mem hg
  omega

private lemma efx_of_triple {m : ℕ} {v : Fin 3 → Fin m → ℝ} {c : Fin m → Fin 3}
    {b0 b1 b2 : Fin 3} (h01 : b0 ≠ b1) (h02 : b0 ≠ b2) (h12 : b1 ≠ b2)
    (h0 : efxFeas3 (v 0) c b0) (h1 : efxFeas3 (v 1) c b1) (h2 : efxFeas3 (v 2) c b2) :
    ∃ A : Fin m → Fin 3, IsEFX v A := by
  let A : Fin m → Fin 3 := fun g =>
    if c g = b0 then 0 else if c g = b1 then 1 else 2
  have hA0 : part A 0 = part c b0 := by
    ext g
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, A]
    by_cases h : c g = b0
    · simp [h]
    · by_cases h' : c g = b1 <;> simp [h, h']
  have hA1 : part A 1 = part c b1 := by
    ext g
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, A]
    by_cases h : c g = b0
    · have h01' : (0 : Fin 3) ≠ 1 := by decide
      simp only [h, ↓reduceIte, h01', false_iff]
      exact h01
    · by_cases h' : c g = b1
      · simp [h', h01.symm]
      · simp [h, h']
  have hA2 : part A 2 = part c b2 := by
    ext g
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, A]
    by_cases h : c g = b0
    · have h02' : (0 : Fin 3) ≠ 2 := by decide
      simp only [h, ↓reduceIte, h02', false_iff]
      exact h02
    · by_cases h' : c g = b1
      · have h12' : (1 : Fin 3) ≠ 2 := by decide
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc h),
            ite_eq_left_iff.mpr (fun hc => absurd h' hc)]
        simp only [h12', false_iff]
        rw [h']
        exact h12
      · have hb : c g = b2 := by
          have hb0 := b0.2
          have hb1 := b1.2
          have hb2 := b2.2
          have hcg := (c g).2
          have hn01 : b0.1 ≠ b1.1 := fun e => h01 (Fin.ext e)
          have hn02 : b0.1 ≠ b2.1 := fun e => h02 (Fin.ext e)
          have hn12 : b1.1 ≠ b2.1 := fun e => h12 (Fin.ext e)
          have hnc0 : (c g).1 ≠ b0.1 := fun e => h (Fin.ext e)
          have hnc1 : (c g).1 ≠ b1.1 := fun e => h' (Fin.ext e)
          exact Fin.ext (by omega)
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc h),
            ite_eq_right_iff.mpr (fun hc => absurd hc h')]
        simp [hb]
  refine ⟨A, ?_⟩
  intro a b g hg
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;>
    simp only [hA0, hA1, hA2] at hg ⊢
  · exact h0 b0 g hg
  · exact h0 b1 g hg
  · exact h0 b2 g hg
  · exact h1 b0 g hg
  · exact h1 b1 g hg
  · exact h1 b2 g hg
  · exact h2 b0 g hg
  · exact h2 b1 g hg
  · exact h2 b2 g hg

private lemma exists_efx_of_inv_branch {m : ℕ} {v : Fin 3 → Fin m → ℝ}
    (hnd : NonDeg v) {c : Fin m → Fin 3} (h0 : efxFeas3 (v 0) c 0)
    (h1 : efxFeas3 (v 0) c 1) (h2 : efxFeas3 (v 1) c 2)
    (hbr : efxFeas3 (v 1) c 0 ∨ efxFeas3 (v 1) c 1 ∨
      efxFeas3 (v 2) c 0 ∨ efxFeas3 (v 2) c 1) :
    ∃ A : Fin m → Fin 3, IsEFX v A := by
  rcases hbr with h10 | h11 | h20 | h21
  · obtain ⟨b, hb⟩ := exists_max_bundle3 (v 2) c
    have h2b := efxFeas3_of_max (fun g => le_of_lt (hnd.1 2 g)) c b hb
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl
    · exact efx_of_triple (by decide) (by decide) (by decide) h1 h2 h2b
    · exact efx_of_triple (by decide) (by decide) (by decide) h0 h2 h2b
    · exact efx_of_triple (by decide) (by decide) (by decide) h1 h10 h2b
  · obtain ⟨b, hb⟩ := exists_max_bundle3 (v 2) c
    have h2b := efxFeas3_of_max (fun g => le_of_lt (hnd.1 2 g)) c b hb
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl
    · exact efx_of_triple (by decide) (by decide) (by decide) h1 h2 h2b
    · exact efx_of_triple (by decide) (by decide) (by decide) h0 h2 h2b
    · exact efx_of_triple (by decide) (by decide) (by decide) h0 h11 h2b
  · exact efx_of_triple (by decide) (by decide) (by decide) h1 h2 h20
  · exact efx_of_triple (by decide) (by decide) (by decide) h0 h2 h21

private lemma efx_of_swap_agents {m : ℕ} {v : Fin 3 → Fin m → ℝ}
    (h : ∃ A : Fin m → Fin 3, IsEFX (fun i => v (Equiv.swap (1 : Fin 3) 2 i)) A) :
    ∃ A : Fin m → Fin 3, IsEFX v A := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  rcases h with ⟨A, hA⟩
  refine ⟨fun g => τ (A g), ?_⟩
  intro i j g hg
  rw [permute_part3 A τ j] at hg ⊢
  rw [permute_part3 A τ i]
  have hres := hA (τ.symm i) (τ.symm j) g hg
  have hti : τ (τ.symm i) = i := Equiv.apply_symm_apply τ i
  simpa [τ, hti] using hres

private lemma nondeg_swap_agents {m : ℕ} {v : Fin 3 → Fin m → ℝ} (hnd : NonDeg v) :
    NonDeg (fun i => v (Equiv.swap (1 : Fin 3) 2 i)) :=
  ⟨fun _ g => hnd.1 _ g, fun _ S T h => hnd.2 _ S T h⟩

private lemma obs7_aux {m : ℕ} {w : Fin m → ℝ} (hw : ∀ g, 0 < w g)
    {c : Fin m → Fin 3} (hno0 : ¬ efxFeas3 w c 0) (hno1 : ¬ efxFeas3 w c 1)
    {g : Fin m} (hg : g ∈ part c 2)
    (hgmin : ∀ h ∈ part c 2, w g ≤ w h) :
    val w (part c 0) < val w ((part c 2).erase g) ∧
    val w (part c 1) < val w ((part c 2).erase g) := by
  have hge_erase : ∀ h ∈ part c 2, val w ((part c 2).erase h) ≤ val w ((part c 2).erase g) := by
    intro h hh
    rw [val_erase w hh, val_erase w hg]
    linarith [hgmin h hh]
  by_contra hnot
  have hor : val w ((part c 2).erase g) ≤ val w (part c 0) ∨
      val w ((part c 2).erase g) ≤ val w (part c 1) := by
    by_contra h
    push Not at h
    exact hnot h
  rcases hor with h0ge | h1ge
  · have hbad : ∃ j : Fin 3, ∃ h ∈ part c j, val w (part c 0) < val w ((part c j).erase h) := by
      unfold efxFeas3 at hno0
      push Not at hno0
      exact hno0
    rcases hbad with ⟨j, h, hh, hlt⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · have := val_erase w hh; linarith [hw h]
    · have h1gt0 : val w (part c 0) < val w (part c 1) := by
        have := val_erase w hh; linarith [hw h]
      apply hno1
      intro j' h' hh'
      rcases (show j' = 0 ∨ j' = 1 ∨ j' = 2 by omega) with rfl | rfl | rfl
      · exact (val_mono (fun x => le_of_lt (hw x)) (Finset.erase_subset h' _)).trans
          (le_of_lt h1gt0)
      · exact val_mono (fun x => le_of_lt (hw x)) (Finset.erase_subset h' _)
      · exact (hge_erase h' hh').trans (h0ge.trans (le_of_lt h1gt0))
    · linarith [hge_erase h hh]
  · have hbad : ∃ j : Fin 3, ∃ h ∈ part c j, val w (part c 1) < val w ((part c j).erase h) := by
      unfold efxFeas3 at hno1
      push Not at hno1
      exact hno1
    rcases hbad with ⟨j, h, hh, hlt⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · have h0gt1 : val w (part c 1) < val w (part c 0) := by
        have := val_erase w hh; linarith [hw h]
      apply hno0
      intro j' h' hh'
      rcases (show j' = 0 ∨ j' = 1 ∨ j' = 2 by omega) with rfl | rfl | rfl
      · exact val_mono (fun x => le_of_lt (hw x)) (Finset.erase_subset h' _)
      · exact (val_mono (fun x => le_of_lt (hw x)) (Finset.erase_subset h' _)).trans
          (le_of_lt h0gt1)
      · exact (hge_erase h' hh').trans (h1ge.trans (le_of_lt h0gt1))
    · have := val_erase w hh; linarith [hw h]
    · linarith [hge_erase h hh]

private lemma make_part3_from_sets {m : ℕ} (S0 S1 S2 : Finset (Fin m))
    (hd01 : Disjoint S0 S1) (hd02 : Disjoint S0 S2) (hd12 : Disjoint S1 S2)
    (hun : S0 ∪ S1 ∪ S2 = Finset.univ) :
    ∃ c : Fin m → Fin 3, part c 0 = S0 ∧ part c 1 = S1 ∧ part c 2 = S2 := by
  classical
  let c : Fin m → Fin 3 := fun g => if g ∈ S0 then 0 else if g ∈ S1 then 1 else 2
  refine ⟨c, ?_, ?_, ?_⟩
  · ext g
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, c]
    by_cases h0 : g ∈ S0
    · simp [h0]
    · by_cases h1 : g ∈ S1 <;> simp [h0, h1]
  · ext g
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, c]
    by_cases h0 : g ∈ S0
    · simp only [h0, ↓reduceIte, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, false_iff]
      exact Finset.disjoint_left.mp hd01 h0
    · by_cases h1 : g ∈ S1 <;> simp [h0, h1]
  · ext g
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, c]
    by_cases h0 : g ∈ S0
    · have h02 : (0 : Fin 3) ≠ 2 := by decide
      simp only [h0, ↓reduceIte, h02, false_iff]
      exact Finset.disjoint_left.mp hd02 h0
    · by_cases h1 : g ∈ S1
      · have h12 : (1 : Fin 3) ≠ 2 := by decide
        simp only [h0, h1, ↓reduceIte, h12, false_iff]
        exact Finset.disjoint_left.mp hd12 h1
      · simp only [h0, h1, ↓reduceIte, true_iff]
        have hmem : g ∈ S0 ∪ S1 ∪ S2 := hun.symm ▸ Finset.mem_univ g
        simp only [Finset.mem_union] at hmem
        rcases hmem with (hg | hg) | hg
        · exact absurd hg h0
        · exact absurd hg h1
        · exact hg

private lemma case1_improve {m : ℕ} (hm : 3 ≤ m) {v : Fin 3 → Fin m → ℝ} (hnd : NonDeg v)
    {c : Fin m → Fin 3} (h0_efx : efxFeas3 (v 0) c 0)
    (h01 : val (v 0) (part c 0) < val (v 0) (part c 1))
    {ag : Fin 3} (hag : ag = 1 ∨ ag = 2)
    {g : Fin m} (hg : g ∈ part c 2)
    (hgt1 : val (v ag) (part c 1) < val (v ag) ((part c 2).erase g))
    (hgt0 : val (v ag) (insert g (part c 0)) < val (v ag) ((part c 2).erase g)) :
    ∃ c' : Fin m → Fin 3, Inv3 v c' ∧ phi3 v c < phi3 v c' := by
  classical
  have hg0 : g ∉ part c 0 := Finset.disjoint_right.mp (part_disjoint c (by decide)) hg
  have hgt_v0 : val (v 0) (part c 0) < val (v 0) (insert g (part c 0)) := by
    rw [val_insert (v 0) hg0]
    linarith [hnd.1 0 g]
  obtain ⟨X0', hX0'sub, hX0'gt, hX0'min⟩ := exists_min_subset_gt hgt_v0
  let S0 : Finset (Fin m) := X0'
  let S1 : Finset (Fin m) := part c 1
  let S2 : Finset (Fin m) := (part c 2).erase g ∪ (insert g (part c 0) \ X0')
  have hd01 : Disjoint S0 S1 := by
    have hd_ins : Disjoint (insert g (part c 0)) (part c 1) := by
      rw [Finset.disjoint_insert_left]
      exact ⟨Finset.disjoint_right.mp (part_disjoint c (by decide)) hg,
        part_disjoint c (by decide)⟩
    exact Finset.disjoint_of_subset_left hX0'sub hd_ins
  have hd02 : Disjoint S0 S2 := by
    rw [Finset.disjoint_union_right]
    refine ⟨?_, Finset.disjoint_sdiff⟩
    have hd_ins : Disjoint (insert g (part c 0)) ((part c 2).erase g) := by
      rw [Finset.disjoint_insert_left]
      exact ⟨Finset.notMem_erase g _,
        Finset.disjoint_of_subset_right (Finset.erase_subset g _) (part_disjoint c (by decide))⟩
    exact Finset.disjoint_of_subset_left hX0'sub hd_ins
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_union_right]
    refine ⟨Finset.disjoint_of_subset_right (Finset.erase_subset g _) (part_disjoint c (by decide)),
      ?_⟩
    have hd_ins : Disjoint (part c 1) (insert g (part c 0)) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨Finset.disjoint_right.mp (part_disjoint c (by decide)) hg,
        part_disjoint c (by decide)⟩
    exact Finset.disjoint_of_subset_right Finset.sdiff_subset hd_ins
  have hun : S0 ∪ S1 ∪ S2 = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, S0, S1, S2, Finset.mem_sdiff,
      Finset.mem_erase, Finset.mem_insert]
    by_cases hx0 : x ∈ X0'
    · exact Or.inl (Or.inl hx0)
    · rcases (show c x = 0 ∨ c x = 1 ∨ c x = 2 by omega) with hcx | hcx | hcx
      · exact Or.inr (Or.inr ⟨Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩), hx0⟩)
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩))
      · by_cases hxg : x = g
        · exact Or.inr (Or.inr ⟨Or.inl hxg, hx0⟩)
        · exact Or.inr (Or.inl ⟨hxg, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩⟩)
  obtain ⟨c', hc'0, hc'1, hc'2⟩ := make_part3_from_sets S0 S1 S2 hd01 hd02 hd12 hun
  have hphi_lt : phi3 v c < phi3 v c' := by
    have hphi_eq : phi3 v c = val (v 0) (part c 0) := min_eq_left (le_of_lt h01)
    rw [hphi_eq, phi3, hc'0, hc'1]
    exact lt_min hX0'gt h01
  have h2_feas : efxFeas3 (v ag) c' 2 := by
    apply efxFeas3_of_max (fun x => le_of_lt (hnd.1 ag x)) c' 2
    intro j
    have hS2_ge : val (v ag) ((part c 2).erase g) ≤ val (v ag) S2 :=
      val_mono (fun x => le_of_lt (hnd.1 ag x)) Finset.subset_union_left
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [hc'0, hc'2]
      have hS0_le : val (v ag) S0 ≤ val (v ag) (insert g (part c 0)) :=
        val_mono (fun x => le_of_lt (hnd.1 ag x)) hX0'sub
      linarith
    · rw [hc'1, hc'2]
      linarith
    · exact le_rfl
  by_cases h01_ok : efxFeas3 (v 0) c' 0 ∧ efxFeas3 (v 0) c' 1
  · refine ⟨c', ⟨h01_ok.1, h01_ok.2, ?_⟩, hphi_lt⟩
    rcases hag with rfl | rfl
    · exact Or.inl h2_feas
    · exact Or.inr h2_feas
  · have hobs8_0 : ∀ h ∈ part c' 1, val (v 0) ((part c' 1).erase h) ≤ val (v 0) (part c' 0) := by
      intro h hh
      rw [hc'1] at hh ⊢
      rw [hc'0]
      exact (h0_efx 1 h hh).trans (le_of_lt hX0'gt)
    have hobs8_1 : ∀ h ∈ part c' 0, val (v 0) ((part c' 0).erase h) ≤ val (v 0) (part c' 1) := by
      intro h hh
      rw [hc'0] at hh ⊢
      rw [hc'1]
      exact (hX0'min h hh).trans (le_of_lt h01)
    have hS2_gt : phi3 v c' < val (v 0) (part c' 2) := by
      by_contra hle
      push Not at hle
      apply h01_ok
      refine ⟨?_, ?_⟩
      · intro j h hh
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · exact val_mono (fun x => le_of_lt (hnd.1 0 x)) (Finset.erase_subset h _)
        · exact hobs8_0 h hh
        · have he := val_erase (v 0) hh
          have h1 : phi3 v c' ≤ val (v 0) (part c' 0) := min_le_left _ _
          linarith [hnd.1 0 h]
      · intro j h hh
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · exact hobs8_1 h hh
        · exact val_mono (fun x => le_of_lt (hnd.1 0 x)) (Finset.erase_subset h _)
        · have he := val_erase (v 0) hh
          have h1 : phi3 v c' ≤ val (v 0) (part c' 1) := min_le_right _ _
          linarith [hnd.1 0 h]
    have hmin_eq : min3 (v 0) c' = phi3 v c' := by
      unfold min3 phi3
      have h1 : min (val (v 0) (part c' 0)) (val (v 0) (part c' 1)) ≤ val (v 0) (part c' 2) :=
        le_of_lt hS2_gt
      rw [← min_assoc, min_eq_left h1]
    obtain ⟨Y, hYle, _, hYefx⟩ := exists_pr_part3 hm (hnd.1 0) (hnd.2 0) c'
    obtain ⟨Y', hY'inv, hY'phi⟩ := inv_of_efx_agent0 (fun i g => le_of_lt (hnd.1 i g)) hYefx
    exact ⟨Y', hY'inv, lt_of_lt_of_le hphi_lt (hmin_eq ▸ hYle.trans hY'phi)⟩

private lemma case2_sub2c {m : ℕ} (hm : 3 ≤ m) {v : Fin 3 → Fin m → ℝ} (hnd : NonDeg v)
    {c c' : Fin m → Fin 3} (hc'0 : part c' 0 = part c 1)
    (h01 : val (v 0) (part c 0) < val (v 0) (part c 1))
    {ag : Fin 3} (hag : ag = 1 ∨ ag = 2)
    {b_bad b_ok : Fin 3} (hb_bad : b_bad = 1 ∨ b_bad = 2) (hb_ok : b_ok = 1 ∨ b_ok = 2)
    (hbn : b_bad ≠ b_ok)
    (hok_feas : efxFeas3 (v ag) c' b_ok)
    (hbad_gt : val (v 0) (part c' 0) < val (v 0) (part c' b_bad)) :
    ∃ c'' : Fin m → Fin 3, Inv3 v c'' ∧ phi3 v c < phi3 v c'' := by
  classical
  obtain ⟨Ymin, hYmin_sub, hYmin_gt, hYmin_min⟩ := exists_min_subset_gt hbad_gt
  let S0 : Finset (Fin m) := part c' 0
  let S1 : Finset (Fin m) := Ymin
  let S2 : Finset (Fin m) := part c' b_ok ∪ (part c' b_bad \ Ymin)
  have h0_ne_bad : (0 : Fin 3) ≠ b_bad := by rcases hb_bad with rfl | rfl <;> decide
  have h0_ne_ok : (0 : Fin 3) ≠ b_ok := by rcases hb_ok with rfl | rfl <;> decide
  have hd01 : Disjoint S0 S1 :=
    Finset.disjoint_of_subset_right hYmin_sub (part_disjoint c' h0_ne_bad)
  have hd02 : Disjoint S0 S2 := by
    rw [Finset.disjoint_union_right]
    exact ⟨part_disjoint c' h0_ne_ok,
      Finset.disjoint_of_subset_right Finset.sdiff_subset (part_disjoint c' h0_ne_bad)⟩
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_of_subset_left hYmin_sub (part_disjoint c' hbn), Finset.disjoint_sdiff⟩
  have hun : S0 ∪ S1 ∪ S2 = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, S0, S1, S2, Finset.mem_sdiff]
    rcases hb_bad with rfl | rfl <;> rcases hb_ok with rfl | rfl
    · exact absurd rfl hbn
    · rcases (show c' x = 0 ∨ c' x = 1 ∨ c' x = 2 by omega) with hcx | hcx | hcx
      · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩))
      · by_cases hx : x ∈ Ymin
        · exact Or.inl (Or.inr hx)
        · exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩, hx⟩)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩))
    · rcases (show c' x = 0 ∨ c' x = 1 ∨ c' x = 2 by omega) with hcx | hcx | hcx
      · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩))
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩))
      · by_cases hx : x ∈ Ymin
        · exact Or.inl (Or.inr hx)
        · exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩, hx⟩)
    · exact absurd rfl hbn
  obtain ⟨c'', hc''0, hc''1, hc''2⟩ := make_part3_from_sets S0 S1 S2 hd01 hd02 hd12 hun
  have hphi_eq : phi3 v c'' = val (v 0) (part c 1) := by
    rw [phi3, hc''0, hc''1, ← hc'0]
    exact min_eq_left (le_of_lt hYmin_gt)
  have hphi_lt : phi3 v c < phi3 v c'' := by
    have hpc : phi3 v c = val (v 0) (part c 0) := min_eq_left (le_of_lt h01)
    rw [hpc, hphi_eq]
    exact h01
  have h2_feas : efxFeas3 (v ag) c'' 2 := by
    intro j g hg
    have hS2_ge : val (v ag) (part c' b_ok) ≤ val (v ag) (part c'' 2) := by
      rw [hc''2]
      exact val_mono (fun x => le_of_lt (hnd.1 ag x)) Finset.subset_union_left
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [hc''0] at hg ⊢
      exact (hok_feas 0 g hg).trans hS2_ge
    · rw [hc''1] at hg ⊢
      have hg_bad : g ∈ part c' b_bad := hYmin_sub hg
      have hsub : S1.erase g ⊆ (part c' b_bad).erase g := Finset.erase_subset_erase g hYmin_sub
      exact ((val_mono (fun x => le_of_lt (hnd.1 ag x)) hsub).trans
        (hok_feas b_bad g hg_bad)).trans hS2_ge
    · exact val_mono (fun x => le_of_lt (hnd.1 ag x)) (Finset.erase_subset g _)
  by_cases h01_ok : efxFeas3 (v 0) c'' 0 ∧ efxFeas3 (v 0) c'' 1
  · refine ⟨c'', ⟨h01_ok.1, h01_ok.2, ?_⟩, hphi_lt⟩
    rcases hag with rfl | rfl
    · exact Or.inl h2_feas
    · exact Or.inr h2_feas
  · have hS2_gt : phi3 v c'' < val (v 0) (part c'' 2) := by
      by_contra hle
      push Not at hle
      apply h01_ok
      refine ⟨?_, ?_⟩
      · intro j h hh
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · exact val_mono (fun x => le_of_lt (hnd.1 0 x)) (Finset.erase_subset h _)
        · rw [hc''1] at hh ⊢
          rw [hc''0]
          exact hYmin_min h hh
        · have he := val_erase (v 0) hh
          have h1 : phi3 v c'' ≤ val (v 0) (part c'' 0) := min_le_left _ _
          linarith [hnd.1 0 h]
      · intro j h hh
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · rw [hc''0] at hh ⊢
          rw [hc''1]
          exact (val_mono (fun x => le_of_lt (hnd.1 0 x)) (Finset.erase_subset h _)).trans
            (le_of_lt hYmin_gt)
        · exact val_mono (fun x => le_of_lt (hnd.1 0 x)) (Finset.erase_subset h _)
        · have he := val_erase (v 0) hh
          have h1 : phi3 v c'' ≤ val (v 0) (part c'' 1) := min_le_right _ _
          linarith [hnd.1 0 h]
    have hmin_eq : min3 (v 0) c'' = phi3 v c'' := by
      unfold min3 phi3
      have h1 : min (val (v 0) (part c'' 0)) (val (v 0) (part c'' 1)) ≤ val (v 0) (part c'' 2) :=
        le_of_lt hS2_gt
      rw [← min_assoc, min_eq_left h1]
    obtain ⟨Z, hZle, _, hZefx⟩ := exists_pr_part3 hm (hnd.1 0) (hnd.2 0) c''
    obtain ⟨Z', hZ'inv, hZ'phi⟩ := inv_of_efx_agent0 (fun i g => le_of_lt (hnd.1 i g)) hZefx
    exact ⟨Z', hZ'inv, lt_of_lt_of_le hphi_lt (hmin_eq ▸ hZle.trans hZ'phi)⟩

private lemma step_or_efx {m : ℕ} (hm : 3 ≤ m) {v : Fin 3 → Fin m → ℝ} (hnd : NonDeg v)
    {c : Fin m → Fin 3} (h0 : efxFeas3 (v 0) c 0) (h1 : efxFeas3 (v 0) c 1)
    (h2 : efxFeas3 (v 1) c 2) (hpos : 0 < phi3 v c)
    (h01_le : val (v 0) (part c 0) ≤ val (v 0) (part c 1)) :
    (∃ A : Fin m → Fin 3, IsEFX v A) ∨
      (∃ c' : Fin m → Fin 3, Inv3 v c' ∧ phi3 v c < phi3 v c') := by
  classical
  by_cases hbr : efxFeas3 (v 1) c 0 ∨ efxFeas3 (v 1) c 1 ∨
      efxFeas3 (v 2) c 0 ∨ efxFeas3 (v 2) c 1
  · exact Or.inl (exists_efx_of_inv_branch hnd h0 h1 h2 hbr)
  · push Not at hbr
    rcases hbr with ⟨hno10, hno11, hno20, hno21⟩
    have h0_ne : (part c 0).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hle : phi3 v c ≤ val (v 0) (part c 0) := min_le_left _ _
      rw [hemp, val_empty] at hle
      linarith
    have h01 : val (v 0) (part c 0) < val (v 0) (part c 1) := by
      refine lt_of_le_of_ne h01_le ?_
      apply hnd.2 0
      intro heq
      rcases h0_ne with ⟨x, hx⟩
      exact Finset.disjoint_left.mp (part_disjoint c (by decide)) hx (heq ▸ hx)
    have h2_ne : (part c 2).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rcases le_total (val (v 1) (part c 0)) (val (v 1) (part c 1)) with hle | hle
      · apply hno11
        apply efxFeas3_of_max (fun x => le_of_lt (hnd.1 1 x)) c 1
        intro j
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · exact hle
        · exact le_rfl
        · rw [hemp, val_empty]; exact val_nonneg (fun x => le_of_lt (hnd.1 1 x)) _
      · apply hno10
        apply efxFeas3_of_max (fun x => le_of_lt (hnd.1 1 x)) c 0
        intro j
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · exact le_rfl
        · exact hle
        · rw [hemp, val_empty]; exact val_nonneg (fun x => le_of_lt (hnd.1 1 x)) _
    obtain ⟨g1, hg1, hg1min⟩ := Finset.exists_min_image (part c 2) (v 1) h2_ne
    obtain ⟨g2, hg2, hg2min⟩ := Finset.exists_min_image (part c 2) (v 2) h2_ne
    have hobs1 := obs7_aux (hnd.1 1) hno10 hno11 hg1 hg1min
    have hobs2 := obs7_aux (hnd.1 2) hno20 hno21 hg2 hg2min
    by_cases hc1a : val (v 1) (insert g1 (part c 0)) < val (v 1) ((part c 2).erase g1)
    · exact Or.inr (case1_improve hm hnd h0 h01 (Or.inl rfl) hg1 hobs1.2 hc1a)
    · by_cases hc1b : val (v 2) (insert g2 (part c 0)) < val (v 2) ((part c 2).erase g2)
      · exact Or.inr (case1_improve hm hnd h0 h01 (Or.inr rfl) hg2 hobs2.2 hc1b)
      · push Not at hc1a hc1b
        have hc2_1 : val (v 1) ((part c 2).erase g1) < val (v 1) (insert g1 (part c 0)) := by
          refine lt_of_le_of_ne hc1a ?_
          apply hnd.2 1
          intro heq
          have : g1 ∈ (part c 2).erase g1 := heq ▸ Finset.mem_insert_self g1 _
          exact Finset.notMem_erase g1 _ this
        have hc2_2 : val (v 2) ((part c 2).erase g2) < val (v 2) (insert g2 (part c 0)) := by
          refine lt_of_le_of_ne hc1b ?_
          apply hnd.2 2
          intro heq
          have : g2 ∈ (part c 2).erase g2 := heq ▸ Finset.mem_insert_self g2 _
          exact Finset.notMem_erase g2 _ this
        let S : Finset (Fin m) := part c 0 ∪ part c 2
        let d0 : Fin m → Fin 2 := fun g => if g = g1 ∨ c g = 0 then 0 else 1
        have hd0_0 : part2 S d0 0 = insert g1 (part c 0) := by
          ext x
          simp only [part2, Finset.mem_filter, Finset.mem_union, Finset.mem_insert, S, d0]
          constructor
          · rintro ⟨hx, hcond⟩
            by_cases h : x = g1 ∨ c x = 0
            · rcases h with rfl | hc0
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc0⟩)
            · simp [h] at hcond
          · rintro (rfl | hx0)
            · exact ⟨Or.inr hg1, by simp⟩
            · have hc0 : c x = 0 := (Finset.mem_filter.mp hx0).2
              exact ⟨Or.inl hx0, by simp [hc0]⟩
        have hd0_1 : part2 S d0 1 = (part c 2).erase g1 := by
          ext x
          simp only [part2, Finset.mem_filter, Finset.mem_union, Finset.mem_erase, S, d0]
          constructor
          · rintro ⟨hx, hcond⟩
            by_cases h : x = g1 ∨ c x = 0
            · simp [h] at hcond
            · push Not at h
              rcases hx with hx0 | hx2
              · exact absurd (Finset.mem_filter.mp hx0).2 h.2
              · exact ⟨h.1, hx2⟩
          · rintro ⟨hne, hx2⟩
            have hc2 : c x = 2 := (Finset.mem_filter.mp hx2).2
            have hne0 : c x ≠ 0 := by rw [hc2]; decide
            exact ⟨Or.inr hx2, by simp [hne, hne0]⟩
        obtain ⟨d, hdle, hdefx⟩ := exists_pr_part2 (hnd.1 1) S d0
        have hmin_d0 : min2 (v 1) S d0 = val (v 1) ((part c 2).erase g1) := by
          rw [min2, hd0_0, hd0_1, min_eq_right (le_of_lt hc2_1)]
        have hY_gt1 : ∀ b : Fin 2, val (v 1) (part c 1) < val (v 1) (part2 S d b) := by
          intro b
          have h1 : min2 (v 1) S d ≤ val (v 1) (part2 S d b) := by
            rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
            · exact min_le_left _ _
            · exact min_le_right _ _
          linarith [hobs1.2, hdle, hmin_d0]
        have hchoice : ∃ b_oth b_fav : Fin 2,
            val (v 2) (part2 S d b_oth) ≤ val (v 2) (part2 S d b_fav) ∧
            Disjoint (part2 S d b_oth) (part2 S d b_fav) ∧
            part2 S d b_oth ∪ part2 S d b_fav = S := by
          rcases le_total (val (v 2) (part2 S d 0)) (val (v 2) (part2 S d 1)) with hle | hle
          · exact ⟨0, 1, hle, part2_disjoint S d, part2_union S d⟩
          · exact ⟨1, 0, hle, (part2_disjoint S d).symm,
              (Finset.union_comm _ _).trans (part2_union S d)⟩
        rcases hchoice with ⟨b_oth, b_fav, hfav_ge, hdj2, hun2⟩
        have hsum_v2 : val (v 2) (part2 S d b_oth) + val (v 2) (part2 S d b_fav) =
            val (v 2) S := by
          rw [← val_union_disjoint (v 2) hdj2, hun2]
        have hS_v2 : val (v 2) S =
            val (v 2) (insert g2 (part c 0)) + val (v 2) ((part c 2).erase g2) := by
          have hdj : Disjoint (part c 0) (part c 2) := part_disjoint c (by decide)
          have hg0' : g2 ∉ part c 0 := Finset.disjoint_right.mp hdj hg2
          rw [val_union_disjoint (v 2) hdj, val_insert (v 2) hg0', val_erase (v 2) hg2]
          ring
        have hfav_gt2 : val (v 2) (part c 1) < val (v 2) (part2 S d b_fav) := by
          linarith [hobs2.2, hc2_2, hfav_ge, hsum_v2, hS_v2]
        let Y1 : Finset (Fin m) := part2 S d b_oth
        let Y2 : Finset (Fin m) := part2 S d b_fav
        have hdY01 : Disjoint (part c 1) Y1 := by
          have hd1S : Disjoint (part c 1) S := by
            rw [Finset.disjoint_union_right]
            exact ⟨part_disjoint c (by decide), part_disjoint c (by decide)⟩
          exact Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd1S
        have hdY02 : Disjoint (part c 1) Y2 := by
          have hd1S : Disjoint (part c 1) S := by
            rw [Finset.disjoint_union_right]
            exact ⟨part_disjoint c (by decide), part_disjoint c (by decide)⟩
          exact Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd1S
        have hdY12 : Disjoint Y1 Y2 := hdj2
        have hunY : part c 1 ∪ Y1 ∪ Y2 = Finset.univ := by
          rw [Finset.union_assoc, hun2]
          ext x
          simp only [Finset.mem_union, Finset.mem_univ, iff_true, S, part, Finset.mem_filter,
            true_and]
          rcases (show c x = 0 ∨ c x = 1 ∨ c x = 2 by omega) with hcx | hcx | hcx <;>
            simp [hcx]
        obtain ⟨c', hc'0, hc'1, hc'2⟩ :=
          make_part3_from_sets (part c 1) Y1 Y2 hdY01 hdY02 hdY12 hunY
        have h1_feas_c' : efxFeas3 (v 1) c' 1 := by
          intro j h hh
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
          · rw [hc'0] at hh ⊢
            rw [hc'1]
            exact (val_mono (fun x => le_of_lt (hnd.1 1 x)) (Finset.erase_subset h _)).trans
              (le_of_lt (hY_gt1 b_oth))
          · rw [hc'1] at hh ⊢
            exact val_mono (fun x => le_of_lt (hnd.1 1 x)) (Finset.erase_subset h _)
          · rw [hc'2] at hh ⊢
            rw [hc'1]
            exact hdefx b_oth b_fav h hh
        have h2_feas_c' : efxFeas3 (v 2) c' 2 := by
          apply efxFeas3_of_max (fun x => le_of_lt (hnd.1 2 x)) c' 2
          intro j
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
          · rw [hc'0, hc'2]; exact le_of_lt hfav_gt2
          · rw [hc'1, hc'2]; exact hfav_ge
          · exact le_rfl
        by_cases h0_ok : efxFeas3 (v 0) c' 0
        · refine Or.inl ⟨c', ?_⟩
          intro i j h hh
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · exact h0_ok j h hh
          · exact h1_feas_c' j h hh
          · exact h2_feas_c' j h hh
        · by_cases h1_str : ∃ h ∈ part c' 1,
              val (v 0) (part c' 0) < val (v 0) ((part c' 1).erase h)
          · by_cases h2_str : ∃ h ∈ part c' 2,
                val (v 0) (part c' 0) < val (v 0) ((part c' 2).erase h)
            · rcases h1_str with ⟨h1', hh1', hlt1'⟩
              rcases h2_str with ⟨h2', hh2', hlt2'⟩
              have hlt1_full : val (v 0) (part c' 0) < val (v 0) (part c' 1) := by
                have := val_erase (v 0) hh1'; linarith [hnd.1 0 h1']
              have hlt2_full : val (v 0) (part c' 0) < val (v 0) (part c' 2) := by
                have := val_erase (v 0) hh2'; linarith [hnd.1 0 h2']
              have hmin_c' : min3 (v 0) c' = val (v 0) (part c 1) := by
                rw [min3, min_eq_left (le_min (le_of_lt hlt1_full) (le_of_lt hlt2_full)), hc'0]
              obtain ⟨Z, hZle, _, hZefx⟩ := exists_pr_part3 hm (hnd.1 0) (hnd.2 0) c'
              obtain ⟨Z', hZ'inv, hZ'phi⟩ :=
                inv_of_efx_agent0 (fun i g => le_of_lt (hnd.1 i g)) hZefx
              have hpc : phi3 v c = val (v 0) (part c 0) := min_eq_left (le_of_lt h01)
              exact Or.inr ⟨Z', hZ'inv, by linarith⟩
            · rcases h1_str with ⟨h1', hh1', hlt1'⟩
              have hlt1_full : val (v 0) (part c' 0) < val (v 0) (part c' 1) := by
                have := val_erase (v 0) hh1'; linarith [hnd.1 0 h1']
              exact Or.inr (case2_sub2c hm hnd hc'0 h01 (Or.inr rfl)
                (Or.inl rfl) (Or.inr rfl) (by decide) h2_feas_c' hlt1_full)
          · have h2_str : ∃ h ∈ part c' 2,
                val (v 0) (part c' 0) < val (v 0) ((part c' 2).erase h) := by
              unfold efxFeas3 at h0_ok
              push Not at h0_ok
              rcases h0_ok with ⟨j, h, hh, hlt⟩
              rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
              · have := val_erase (v 0) hh; linarith [hnd.1 0 h]
              · exact absurd ⟨h, hh, hlt⟩ h1_str
              · exact ⟨h, hh, hlt⟩
            rcases h2_str with ⟨h2', hh2', hlt2'⟩
            have hlt2_full : val (v 0) (part c' 0) < val (v 0) (part c' 2) := by
              have := val_erase (v 0) hh2'; linarith [hnd.1 0 h2']
            exact Or.inr (case2_sub2c hm hnd hc'0 h01 (Or.inl rfl)
              (Or.inr rfl) (Or.inl rfl) (by decide) h1_feas_c' hlt2_full)

private lemma exists_efx_three_nondeg {m : ℕ} (hm : 3 ≤ m) {v : Fin 3 → Fin m → ℝ}
    (hnd : NonDeg v) : ∃ A : Fin m → Fin 3, IsEFX v A := by
  classical
  let invSet : Finset (Fin m → Fin 3) := Finset.univ.filter (fun c => Inv3 v c)
  obtain ⟨c0, _, hpos0, hcefx0⟩ := exists_pr_part3 hm (hnd.1 0) (hnd.2 0) (fun _ => 0)
  obtain ⟨c_init, hinv_init, hphi_init⟩ :=
    inv_of_efx_agent0 (fun i g => le_of_lt (hnd.1 i g)) hcefx0
  have hne : invSet.Nonempty := ⟨c_init, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv_init⟩⟩
  obtain ⟨c, hcmem, hcmax⟩ := Finset.exists_max_image invSet (phi3 v) hne
  have hcinv : Inv3 v c := (Finset.mem_filter.mp hcmem).2
  have hpos : 0 < phi3 v c := by
    have h1 := hcmax c_init (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv_init⟩)
    linarith
  have hno_imp : ∀ c' : Fin m → Fin 3, Inv3 v c' → ¬ phi3 v c < phi3 v c' := by
    intro c' hc' hlt
    exact not_le_of_gt hlt (hcmax c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩))
  rcases hcinv with ⟨h0, h1, h2 | h2⟩
  · rcases le_total (val (v 0) (part c 0)) (val (v 0) (part c 1)) with h01 | h10
    · rcases step_or_efx hm hnd h0 h1 h2 hpos h01 with hdone | ⟨c', hc', hlt⟩
      · exact hdone
      · exact absurd hlt (hno_imp c' hc')
    · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      let c_sw : Fin m → Fin 3 := fun g => σ (c g)
      have hsw_p : ∀ i : Fin 3, part c_sw i = part c (σ.symm i) := permute_part3 c σ
      have hsw_f : ∀ (w : Fin m → ℝ) (i : Fin 3), efxFeas3 w c (σ.symm i) → efxFeas3 w c_sw i := by
        intro w i hi j g hg
        rw [hsw_p j] at hg ⊢
        rw [hsw_p i]
        exact hi (σ.symm j) g hg
      have h0' : efxFeas3 (v 0) c_sw 0 :=
        hsw_f (v 0) 0 (by simpa [σ, Equiv.swap_apply_def] using h1)
      have h1' : efxFeas3 (v 0) c_sw 1 :=
        hsw_f (v 0) 1 (by simpa [σ, Equiv.swap_apply_def] using h0)
      have h2' : efxFeas3 (v 1) c_sw 2 :=
        hsw_f (v 1) 2 (by simpa [σ, Equiv.swap_apply_def] using h2)
      have hphi_sw : phi3 v c_sw = phi3 v c := by
        rw [phi3, phi3, hsw_p 0, hsw_p 1]
        have hs0 : σ.symm 0 = 1 := by simp [σ]
        have hs1 : σ.symm 1 = 0 := by simp [σ]
        rw [hs0, hs1, min_comm]
      have h01' : val (v 0) (part c_sw 0) ≤ val (v 0) (part c_sw 1) := by
        rw [hsw_p 0, hsw_p 1]
        have hs0 : σ.symm 0 = 1 := by simp [σ]
        have hs1 : σ.symm 1 = 0 := by simp [σ]
        rw [hs0, hs1]
        exact h10
      rcases step_or_efx hm hnd h0' h1' h2' (hphi_sw.symm ▸ hpos) h01' with hdone | ⟨c', hc', hlt⟩
      · exact hdone
      · exact absurd (hphi_sw ▸ hlt) (hno_imp c' hc')
  · apply efx_of_swap_agents
    let v' : Fin 3 → Fin m → ℝ := fun i => v (Equiv.swap (1 : Fin 3) 2 i)
    have hnd' : NonDeg v' := nondeg_swap_agents hnd
    have hphi_eq : ∀ d : Fin m → Fin 3, phi3 v' d = phi3 v d := by
      intro d
      simp [phi3, v', Equiv.swap_apply_def]
    have hinv_iff : ∀ d : Fin m → Fin 3, Inv3 v' d ↔ Inv3 v d := by
      intro d
      unfold Inv3
      simp only [v', Equiv.swap_apply_def]
      constructor
      · rintro ⟨a, b, c' | c'⟩
        · exact ⟨a, b, Or.inr c'⟩
        · exact ⟨a, b, Or.inl c'⟩
      · rintro ⟨a, b, c' | c'⟩
        · exact ⟨a, b, Or.inr c'⟩
        · exact ⟨a, b, Or.inl c'⟩
    have h0' : efxFeas3 (v' 0) c 0 := by simpa [v', Equiv.swap_apply_def] using h0
    have h1' : efxFeas3 (v' 0) c 1 := by simpa [v', Equiv.swap_apply_def] using h1
    have h2' : efxFeas3 (v' 1) c 2 := by simpa [v', Equiv.swap_apply_def] using h2
    rcases le_total (val (v' 0) (part c 0)) (val (v' 0) (part c 1)) with h01 | h10
    · rcases step_or_efx hm hnd' h0' h1' h2' (hphi_eq c ▸ hpos) h01 with hdone | ⟨c', hc', hlt⟩
      · exact hdone
      · rw [hphi_eq, hphi_eq] at hlt
        exact absurd hlt (hno_imp c' ((hinv_iff c').mp hc'))
    · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      let c_sw : Fin m → Fin 3 := fun g => σ (c g)
      have hsw_p : ∀ i : Fin 3, part c_sw i = part c (σ.symm i) := permute_part3 c σ
      have hsw_f : ∀ (w : Fin m → ℝ) (i : Fin 3), efxFeas3 w c (σ.symm i) → efxFeas3 w c_sw i := by
        intro w i hi j g hg
        rw [hsw_p j] at hg ⊢
        rw [hsw_p i]
        exact hi (σ.symm j) g hg
      have h0s : efxFeas3 (v' 0) c_sw 0 :=
        hsw_f (v' 0) 0 (by simpa [σ, Equiv.swap_apply_def] using h1')
      have h1s : efxFeas3 (v' 0) c_sw 1 :=
        hsw_f (v' 0) 1 (by simpa [σ, Equiv.swap_apply_def] using h0')
      have h2s : efxFeas3 (v' 1) c_sw 2 :=
        hsw_f (v' 1) 2 (by simpa [σ, Equiv.swap_apply_def] using h2')
      have hphi_sw : phi3 v' c_sw = phi3 v' c := by
        rw [phi3, phi3, hsw_p 0, hsw_p 1]
        have hs0 : σ.symm 0 = 1 := by simp [σ]
        have hs1 : σ.symm 1 = 0 := by simp [σ]
        rw [hs0, hs1, min_comm]
      have h01s : val (v' 0) (part c_sw 0) ≤ val (v' 0) (part c_sw 1) := by
        rw [hsw_p 0, hsw_p 1]
        have hs0 : σ.symm 0 = 1 := by simp [σ]
        have hs1 : σ.symm 1 = 0 := by simp [σ]
        rw [hs0, hs1]
        exact h10
      rcases step_or_efx hm hnd' h0s h1s h2s (hphi_sw.symm ▸ hphi_eq c ▸ hpos) h01s with
        hdone | ⟨c', hc', hlt⟩
      · exact hdone
      · rw [hphi_sw, hphi_eq, hphi_eq] at hlt
        exact absurd hlt (hno_imp c' ((hinv_iff c').mp hc'))

private lemma small_n_aux : SmallN := by
  intro n h1 h3
  have hn : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn with rfl | rfl | rfl
  · intro m v hv
    rcases exists_efx_one v hv with ⟨A, hA⟩
    exact ⟨A, efx_implies_efr hv hA⟩
  · intro m v hv
    exact exists_efr_of_nondeg_efx (fun v' hnd => exists_efx_two_nondeg hnd) v hv
  · intro m v hv
    by_cases hm : m ≤ 3
    · rcases exists_efx_small_m hm v hv with ⟨A, hA⟩
      exact ⟨A, efx_implies_efr hv hA⟩
    · exact exists_efr_of_nondeg_efx
        (fun v' hnd => exists_efx_three_nondeg (by omega) hnd) v hv

end EnvyFreeRandomGoodProof

theorem BR.solution : Boundless.Problems.Curated.EnvyFreeRandomGood.SmallN :=
  EnvyFreeRandomGoodProof.small_n_aux
