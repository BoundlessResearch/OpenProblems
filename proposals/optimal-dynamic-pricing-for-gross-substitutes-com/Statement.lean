import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Optimal Dynamic Pricing for Gross-Substitutes Combinatorial Markets

Primary source:
  Ben Berger, Alon Eden, and Michal Feldman,
  "On the Power and Limits of Dynamic Pricing in Combinatorial Markets",
  WINE 2020; `arXiv:2002.06863v3` [cs.GT] (16 Oct 2020),
  Abstract and Section 1 ("Open problems."), Section 2 ("Preliminaries").
  URL: https://arxiv.org/abs/2002.06863

Verbatim open quote (Section 1, "Open problems.", `Arxiv_15_10_2020.tex` L360):
  "More generally, it is still open whether any market with gross substitutes
   valuations admits an optimal dynamic pricing."
Next section immediately following: `\subsection{Related Work}` (Section 1.1).
The Abstract (L81) likewise asks for the most general class of valuation functions
permitting optimal dynamic prices (next sentence: "In this work we establish positive
and negative results that narrow the existing gap.").

Formalization notes:
  - Self-contained formalization against Mathlib `v4.36.0` (no local batch imports).
  - Re-formalized cleanly against `arXiv:2002.06863v3`, fixing three defects in the supplied
    Batch 205 file (`Mod04_Interdisciplinary_DynamicPricing_QuantumFourier.lean`):
    1. Batch 205 asked for *submodular* valuations, which was already refuted by coverage
       valuations (Cohen-Addad et al. EC'16; Berger–Eden–Feldman Theorem 1.2); the open
       question asks for *gross-substitutes* valuations (Kelso–Crawford 1982).
    2. Batch 205 modeled prices as buyer-indexed and signed (`Fin n → Finset (Fin m) → Fin m → ℝ`),
       making the statement trivially true via buyer-specific prices. In dynamic pricing
       (`arXiv:2002.06863v3`, Section 2), prices `p : Fin m → ℝ` are anonymous (item-wise)
       and nonnegative (`∀ j, 0 ≤ p j`), posted *before* observing which buyer arrives next.
    3. Batch 205 fixed arrival order `0, 1, …, n - 1` and only constrained a chosen bundle
       rather than all adversarial arrival orders (modeled here via structural recursion on
       remaining buyers `k` using `Fin.succAbove`) and all tie-breaking bundles in `D_p(v_i|_R)`.
-/

namespace DriveCurated.Batch205.ID606

/-- A monotone, normalized combinatorial valuation `v : 2^[m] → ℝ≥0` (`v(∅) = 0` and
`S ⊆ T → v(S) ≤ v(T)`). -/
structure Valuation (m : Nat) where
  val : Finset (Fin m) → ℝ
  empty_zero : val ∅ = 0
  monotone : ∀ {S T : Finset (Fin m)}, S ⊆ T → val S ≤ val T

/-- Every normalized monotone valuation takes nonnegative values on all bundles. -/
theorem Valuation.nonneg {m : Nat} (v : Valuation m) (S : Finset (Fin m)) : 0 ≤ v.val S :=
  calc
    (0 : ℝ) = v.val ∅ := v.empty_zero.symm
    _ ≤ v.val S := v.monotone (Finset.empty_subset S)

/-- Quasi-linear utility `v(S) - ∑ j ∈ S, p j` for bundle `S` at price vector `p`. -/
noncomputable def utility {m : Nat} (v : Valuation m) (p : Fin m → ℝ)
    (S : Finset (Fin m)) : ℝ :=
  v.val S - ∑ j ∈ S, p j

/-- `S` lies in the demand correspondence `D_p(v|_R)` restricted to available items `R`:
`S ⊆ R` and `S` maximizes quasi-linear utility over all subsets `T ⊆ R`. -/
def InDemandOn {m : Nat} (v : Valuation m) (R : Finset (Fin m)) (p : Fin m → ℝ)
    (S : Finset (Fin m)) : Prop :=
  S ⊆ R ∧ ∀ T : Finset (Fin m), T ⊆ R → utility v p T ≤ utility v p S

/-- Kelso–Crawford gross-substitutes property (`arXiv:2002.06863v3`, Section 2):
for all nonnegative price vectors `p ≤ q` (pointwise) and every demanded bundle
`A ∈ D_p(v)`, there exists a demanded bundle `B ∈ D_q(v)` containing every item of `A`
whose price did not strictly increase (`A ∩ {j | p j = q j} ⊆ B`). -/
def IsGrossSubstitutes {m : Nat} (v : Valuation m) : Prop :=
  ∀ p q : Fin m → ℝ, (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) → (∀ j, p j ≤ q j) →
    ∀ A : Finset (Fin m), InDemandOn v Finset.univ p A →
      ∃ B : Finset (Fin m), InDemandOn v Finset.univ q B ∧
        ∀ j ∈ A, p j = q j → j ∈ B

/-- Bundle assigned to buyer `i` inside remaining item set `R` by allocation `alloc`. -/
def bundleOf {n m : Nat} (R : Finset (Fin m)) (alloc : Fin m → Option (Fin n))
    (i : Fin n) : Finset (Fin m) :=
  R.filter (fun j => alloc j = some i)

/-- Social welfare `∑ i, v_i(bundleOf R alloc i)` of allocation `alloc` on items `R`. -/
noncomputable def socialWelfare (n m : Nat) (v : Fin n → Valuation m)
    (R : Finset (Fin m)) (alloc : Fin m → Option (Fin n)) : ℝ :=
  ∑ i : Fin n, (v i).val (bundleOf R alloc i)

/-- `optAlloc` maximizes social welfare over all allocations of items `R` among `v`. -/
def IsOptimalAllocation (n m : Nat) (v : Fin n → Valuation m)
    (R : Finset (Fin m)) (optAlloc : Fin m → Option (Fin n)) : Prop :=
  ∀ alloc : Fin m → Option (Fin n),
    socialWelfare n m v R alloc ≤ socialWelfare n m v R optAlloc

/-- Inductive characterization of dynamic pricing (`arXiv:2002.06863v3`, Section 2):
`DynamicPricingFrom m k v R target` holds iff from `k` remaining buyers `v`, remaining
items `R`, and welfare target `target`, adaptive anonymous nonnegative item prices `p`
(chosen before knowing which buyer arrives next) guarantee total realized welfare at
least `target` under every adversarial buyer arrival order and every utility-maximizing
tie-breaking choice `S ∈ D_p(v_i|_R)`. -/
def DynamicPricingFrom (m : Nat) :
    (k : Nat) → (Fin k → Valuation m) → Finset (Fin m) → ℝ → Prop
  | 0, _, _, target => target ≤ 0
  | k + 1, v, R, target =>
    ∃ p : Fin m → ℝ, (∀ j, 0 ≤ p j) ∧
      ∀ i : Fin (k + 1), ∀ S : Finset (Fin m),
        InDemandOn (v i) R p S →
        DynamicPricingFrom m k (fun i' => v (i.succAbove i')) (R \ S) (target - (v i).val S)

/-- A market `(n, m, v)` admits an optimal dynamic pricing iff there exists an optimal
allocation whose social welfare is guaranteed by `DynamicPricingFrom`. -/
def AdmitsOptimalDynamicPricing (n m : Nat) (v : Fin n → Valuation m) : Prop :=
  ∃ optAlloc : Fin m → Option (Fin n),
    IsOptimalAllocation n m v Finset.univ optAlloc ∧
    DynamicPricingFrom m n v Finset.univ (socialWelfare n m v Finset.univ optAlloc)

/-- **Open Problem (Berger–Eden–Feldman, `arXiv:2002.06863v3`, Section 1):**
Asks whether every combinatorial market with gross-substitutes buyer valuations
admits an optimal dynamic pricing. -/
def GrossSubstitutesOptimalDynamicPricingConjecture : Prop :=
  ∀ (n m : Nat) (v : Fin n → Valuation m),
    (∀ i, IsGrossSubstitutes (v i)) → AdmitsOptimalDynamicPricing n m v

/-! ### Sanity Theorems -/

/-- Any single-buyer market admits an optimal dynamic pricing by posting zero prices. -/
theorem single_buyer_admits_optimal_dynamic_pricing
    (m : Nat) (v : Fin 1 → Valuation m) :
    AdmitsOptimalDynamicPricing 1 m v := by
  refine ⟨fun _ => some 0, ?_, ?_⟩
  · intro alloc
    simp only [socialWelfare, Fin.sum_univ_one]
    have hsub :
        bundleOf (Finset.univ : Finset (Fin m)) (fun _ => some (0 : Fin 1)) 0 =
          Finset.univ := by
      ext j
      simp [bundleOf]
    rw [hsub]
    exact (v 0).monotone (Finset.subset_univ _)
  · refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    refine Fin.forall_fin_one.mpr ?_
    intro S hS
    dsimp only [DynamicPricingFrom]
    have huniv : utility (v 0) (fun _ => 0) Finset.univ ≤ utility (v 0) (fun _ => 0) S :=
      hS.2 Finset.univ Finset.Subset.rfl
    simp only [utility, Finset.sum_const_zero, sub_zero] at huniv
    have hsub :
        bundleOf (Finset.univ : Finset (Fin m)) (fun _ => some (0 : Fin 1)) 0 =
          Finset.univ := by
      ext j
      simp [bundleOf]
    simp only [socialWelfare, Fin.sum_univ_one, hsub]
    linarith

/-- Additive valuation induced by nonnegative item weights `w : Fin m → ℝ`. -/
noncomputable def additiveValuation {m : Nat} (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) :
    Valuation m where
  val S := ∑ j ∈ S, w j
  empty_zero := Finset.sum_empty
  monotone hST := Finset.sum_le_sum_of_subset_of_nonneg hST (fun j _ _ => hw j)

/-- Every additive valuation satisfies the Kelso–Crawford gross-substitutes property. -/
theorem additive_isGrossSubstitutes {m : Nat} (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) :
    IsGrossSubstitutes (additiveValuation w hw) := by
  intro p q _ _ _ A hA
  classical
  let B : Finset (Fin m) := Finset.univ.filter (fun j => q j ≤ w j)
  refine ⟨B, ⟨Finset.subset_univ B, ?_⟩, ?_⟩
  · intro T _
    simp only [utility, additiveValuation, ← Finset.sum_sub_distrib]
    have h1 : ∑ j ∈ T, (w j - q j) ≤ ∑ j ∈ T ∪ B, (w j - q j) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left ?_
      intro j hjU hjT
      rcases Finset.mem_union.mp hjU with hT | hB
      · exact absurd hT hjT
      · have hqw : q j ≤ w j := (Finset.mem_filter.mp hB).2
        linarith
    have h2 : ∑ j ∈ T ∪ B, (w j - q j) ≤ ∑ j ∈ B, (w j - q j) := by
      refine Finset.sum_le_sum_of_subset_of_nonpos Finset.subset_union_right ?_
      intro j _ hjB
      have hnot : ¬ q j ≤ w j := fun hqw =>
        hjB (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hqw⟩)
      linarith
    exact le_trans h1 h2
  · intro j hjA hpq
    have hAj : utility (additiveValuation w hw) p (A.erase j) ≤
        utility (additiveValuation w hw) p A :=
      hA.2 (A.erase j) (Finset.subset_univ _)
    simp only [utility, additiveValuation, ← Finset.sum_sub_distrib] at hAj
    have hsplit : (w j - p j) + ∑ x ∈ A.erase j, (w x - p x) = ∑ x ∈ A, (w x - p x) :=
      Finset.add_sum_erase A (fun x => w x - p x) hjA
    have hpj : p j ≤ w j := by linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by linarith⟩

private lemma sum_fin2 (s : Finset (Fin 2)) (f : Fin 2 → ℝ) :
    ∑ j ∈ s, f j = (if 0 ∈ s then f 0 else 0) + (if 1 ∈ s then f 1 else 0) := by
  have h : s = (Finset.univ : Finset (Fin 2)).filter (· ∈ s) := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  conv_lhs => rw [h]
  rw [Finset.sum_filter]
  exact Fin.sum_univ_two (fun j => if j ∈ s then f j else 0)

private noncomputable def twoBuyerWeight (i j : Fin 2) : ℝ :=
  if i.val = 0 then (if j.val = 0 then 6 else 1) else (if j.val = 0 then 2 else 4)

private theorem twoBuyerWeight_nonneg (i j : Fin 2) : 0 ≤ twoBuyerWeight i j := by
  dsimp [twoBuyerWeight]
  split_ifs <;> norm_num

/-- Concrete 2-buyer, 2-item additive (hence gross-substitutes) market witness. -/
noncomputable def twoBuyerMarket : Fin 2 → Valuation 2 :=
  fun i => additiveValuation (twoBuyerWeight i) (twoBuyerWeight_nonneg i)

/-- Every buyer in `twoBuyerMarket` has a gross-substitutes valuation. -/
theorem twoBuyerMarket_gs (i : Fin 2) : IsGrossSubstitutes (twoBuyerMarket i) :=
  additive_isGrossSubstitutes (twoBuyerWeight i) (twoBuyerWeight_nonneg i)

/-- `twoBuyerMarket` admits an optimal dynamic pricing achieving social welfare `10`
via first-round item prices `(4, 2)` and zero prices in the second round. -/
theorem two_buyer_two_item_gs_market_witness :
    AdmitsOptimalDynamicPricing 2 2 twoBuyerMarket := by
  let optAlloc : Fin 2 → Option (Fin 2) := fun j => if j.val = 0 then some 0 else some 1
  have hoptVal : socialWelfare 2 2 twoBuyerMarket Finset.univ optAlloc = 10 := by
    simp only [socialWelfare, Fin.sum_univ_two, twoBuyerMarket, additiveValuation, sum_fin2,
      bundleOf, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [optAlloc, twoBuyerWeight]
    norm_num
  refine ⟨optAlloc, ?_, ?_⟩
  · intro alloc
    rw [hoptVal]
    simp only [socialWelfare, Fin.sum_univ_two, twoBuyerMarket, additiveValuation, sum_fin2,
      bundleOf, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases alloc 0 with _ | a0 <;> rcases alloc 1 with _ | a1
    · simp
    · fin_cases a1 <;> simp [twoBuyerWeight]
      norm_num
    · fin_cases a0 <;> (simp [twoBuyerWeight]; norm_num)
    · fin_cases a0 <;> fin_cases a1 <;>
        simp [twoBuyerWeight] <;> norm_num
  · rw [hoptVal]
    refine ⟨fun j => if j.val = 0 then 4 else 2, ?_, ?_⟩
    · intro j
      fin_cases j <;> norm_num
    · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · intro S hS
        have hS_eq : S = {0} := by
          have h0 : (0 : Fin 2) ∈ S := by
            by_contra h0
            have hu := hS.2 (insert 0 S) (Finset.subset_univ _)
            simp only [utility, twoBuyerMarket, additiveValuation, ← Finset.sum_sub_distrib] at hu
            rw [Finset.sum_insert h0] at hu
            have h0_eval :
                twoBuyerWeight 0 0 - (if (0 : Fin 2).val = 0 then (4 : ℝ) else 2) = 2 := by
              simp [twoBuyerWeight]
              norm_num
            rw [h0_eval] at hu
            linarith
          have h1 : (1 : Fin 2) ∉ S := by
            intro h1
            have hu := hS.2 (S.erase 1) (Finset.subset_univ _)
            simp only [utility, twoBuyerMarket, additiveValuation, ← Finset.sum_sub_distrib] at hu
            have hsplit :=
              Finset.add_sum_erase S (fun j => twoBuyerWeight 0 j - if j.val = 0 then 4 else 2) h1
            have h1_eval :
                twoBuyerWeight 0 1 - (if (1 : Fin 2).val = 0 then (4 : ℝ) else 2) = -1 := by
              simp [twoBuyerWeight]
              norm_num
            rw [h1_eval] at hsplit
            linarith
          ext j
          fin_cases j <;> simp [Fin.ext_iff, h0, h1]
        subst hS_eq
        refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
        refine Fin.forall_fin_one.mpr ?_
        intro S2 hS2
        dsimp only [DynamicPricingFrom]
        have hsub : ({1} : Finset (Fin 2)) ⊆ Finset.univ \ {0} := by
          intro j hj
          rw [Finset.mem_singleton] at hj
          subst hj
          simp [Fin.ext_iff]
        have hu := hS2.2 {1} hsub
        simp only [utility, Finset.sum_const_zero, sub_zero] at hu
        have hval0 : (twoBuyerMarket 0).val {0} = 6 := by
          simp [twoBuyerMarket, additiveValuation, twoBuyerWeight]
        have hval1 : (twoBuyerMarket ((0 : Fin 2).succAbove 0)).val {1} = 4 := by
          have hsuc : (0 : Fin 2).succAbove 0 = 1 := rfl
          rw [hsuc]
          simp [twoBuyerMarket, additiveValuation, twoBuyerWeight]
        rw [hval0]
        linarith [hu, hval1]
      · intro S hS
        have hS_eq : S = {1} := by
          have h0 : (0 : Fin 2) ∉ S := by
            intro h0
            have hu := hS.2 (S.erase 0) (Finset.subset_univ _)
            simp only [utility, twoBuyerMarket, additiveValuation, ← Finset.sum_sub_distrib] at hu
            have hsplit :=
              Finset.add_sum_erase S (fun j => twoBuyerWeight 1 j - if j.val = 0 then 4 else 2) h0
            have h0_eval :
                twoBuyerWeight 1 0 - (if (0 : Fin 2).val = 0 then (4 : ℝ) else 2) = -2 := by
              simp [twoBuyerWeight]
              norm_num
            rw [h0_eval] at hsplit
            linarith
          have h1 : (1 : Fin 2) ∈ S := by
            by_contra h1
            have hu := hS.2 (insert 1 S) (Finset.subset_univ _)
            simp only [utility, twoBuyerMarket, additiveValuation, ← Finset.sum_sub_distrib] at hu
            rw [Finset.sum_insert h1] at hu
            have h1_eval :
                twoBuyerWeight 1 1 - (if (1 : Fin 2).val = 0 then (4 : ℝ) else 2) = 2 := by
              simp [twoBuyerWeight]
              norm_num
            rw [h1_eval] at hu
            linarith
          ext j
          fin_cases j <;> simp [Fin.ext_iff, h0, h1]
        subst hS_eq
        refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
        refine Fin.forall_fin_one.mpr ?_
        intro S2 hS2
        dsimp only [DynamicPricingFrom]
        have hsub : ({0} : Finset (Fin 2)) ⊆ Finset.univ \ {1} := by
          intro j hj
          rw [Finset.mem_singleton] at hj
          subst hj
          simp [Fin.ext_iff]
        have hu := hS2.2 {0} hsub
        simp only [utility, Finset.sum_const_zero, sub_zero] at hu
        have hval1 : (twoBuyerMarket 1).val {1} = 4 := by
          simp [twoBuyerMarket, additiveValuation, twoBuyerWeight]
        have hval0 : (twoBuyerMarket ((1 : Fin 2).succAbove 0)).val {0} = 6 := by
          have hsuc : (1 : Fin 2).succAbove 0 = 0 := rfl
          rw [hsuc]
          simp [twoBuyerMarket, additiveValuation, twoBuyerWeight]
        rw [hval1]
        linarith [hu, hval0]

end DriveCurated.Batch205.ID606
