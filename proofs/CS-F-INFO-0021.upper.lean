import Boundless.Problems.Zip.OptimalLrcMaxLength
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

open scoped BigOperators

namespace OptimalLrcMaxLengthUpperProof

open Boundless.Problems.Zip.OptimalLrcMaxLength

private lemma zero_card_le {F : Type} [Field F] [DecidableEq F] {n d m : ℕ}
    {C : Submodule F (Fin n → F)} (hd : MinDist C d) (hm : n ≤ d + m)
    {w : Fin n → F} (hwC : w ∈ C) (hw0 : w ≠ 0) :
    (Finset.univ.filter fun i => w i = 0).card ≤ m := by
  have hle : d ≤ wt w := hd.2 w hwC hw0
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i => w i = 0)
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  have hwt : (Finset.univ.filter fun i => ¬ w i = 0).card = wt w := rfl
  omega

theorem upper_proof : Upper := by
  intro r k hr hk _
  refine ⟨2 * ((k : ℝ) + ((k + r - 1) / r : ℕ)), ?_⟩
  intro F _ _ _ n C d ⟨hfin, hd, _, heq⟩
  set m : ℕ := k + (k + r - 1) / r
  have hm : n ≤ d + m := by
    dsimp [m]
    omega
  have hk2 : 2 < k := by omega
  have hfinPos : 0 < Module.finrank F C := by omega
  have : Module.Finite F C := Module.finite_of_finrank_pos hfinPos
  let b : Module.Basis (Fin k) F C := Module.finBasisOfFinrankEq F C hfin
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  let u : Fin n → F := (b i0 : C).1
  let v : Fin n → F := (b i1 : C).1
  have huC : u ∈ C := (b i0).2
  have hvC : v ∈ C := (b i1).2
  have hu0 : u ≠ 0 := by
    intro h0
    have hb0 : b i0 = 0 := Subtype.ext h0
    have h1 : (b.repr (b i0)) i0 = 0 := by rw [hb0, map_zero]; rfl
    rw [b.repr_self_apply] at h1
    simp at h1
  have hcomb : ∀ t : F, t • u + v ∈ C ∧ t • u + v ≠ 0 := by
    intro t
    refine ⟨C.add_mem (C.smul_mem t huC) hvC, ?_⟩
    intro h0
    have hb0 : t • b i0 + b i1 = 0 := Subtype.ext h0
    have h1 : (b.repr (t • b i0 + b i1)) i1 = 0 := by rw [hb0, map_zero]; rfl
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      b.repr_self_apply] at h1
    simp [hi] at h1
  let Z : (Fin n → F) → Finset (Fin n) := fun w => Finset.univ.filter fun i => w i = 0
  have hsub : (Finset.univ : Finset (Fin n)) ⊆
      Z u ∪ Finset.univ.biUnion fun t : F => Z (t • u + v) := by
    intro i _
    by_cases hui : u i = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨-(v i) / u i, Finset.mem_univ _, ?_⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hui]
      ring
  have hcardn : n ≤ (Z u).card + ∑ t : F, (Z (t • u + v)).card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_fin] at h1
    exact le_trans h1 (le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hZu : (Z u).card ≤ m := zero_card_le hd hm huC hu0
  have hZt : ∀ t : F, (Z (t • u + v)).card ≤ m := fun t =>
    zero_card_le hd hm (hcomb t).1 (hcomb t).2
  have hsum : ∑ t : F, (Z (t • u + v)).card ≤ Fintype.card F * m := by
    calc
      ∑ t : F, (Z (t • u + v)).card ≤ ∑ _t : F, m := Finset.sum_le_sum fun t _ => hZt t
      _ = Fintype.card F * m := by simp
  have hnat : n ≤ (Fintype.card F + 1) * m := by
    calc
      n ≤ (Z u).card + ∑ t : F, (Z (t • u + v)).card := hcardn
      _ ≤ m + Fintype.card F * m := Nat.add_le_add hZu hsum
      _ = (Fintype.card F + 1) * m := by ring
  have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hnat2 : n ≤ 2 * m * Fintype.card F := by
    calc
      n ≤ (Fintype.card F + 1) * m := hnat
      _ ≤ (Fintype.card F + Fintype.card F) * m := by
        exact Nat.mul_le_mul_right m (by omega)
      _ = 2 * m * Fintype.card F := by ring
  have hreal : (n : ℝ) ≤ ((2 * m * Fintype.card F : ℕ) : ℝ) := Nat.cast_le.mpr hnat2
  simpa [m, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_assoc] using hreal

end OptimalLrcMaxLengthUpperProof

theorem BR.solution : Boundless.Problems.Zip.OptimalLrcMaxLength.Upper :=
  OptimalLrcMaxLengthUpperProof.upper_proof
