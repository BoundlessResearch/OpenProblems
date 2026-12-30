import Boundless.Problems.Curated.ErdosHajnalSubsetImages
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.FieldTheory.Finite.GaloisField

/-! Generic counting lemmas (probabilistic method by counting). -/

namespace EH
open Finset

section
variable {P β : Type*} [Fintype P] [DecidableEq P]

/-- Proportion of a product sub-box. -/
lemma card_piFinset_ratio (S T : P → Finset β) (hT : ∀ p, (T p).Nonempty) :
    ((Fintype.piFinset S).card : ℝ) =
      ((Fintype.piFinset T).card : ℝ) * ∏ p, (((S p).card : ℝ) / (T p).card) := by
  rw [Fintype.card_piFinset, Fintype.card_piFinset]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  have : ((T p).card : ℝ) ≠ 0 := by
    have := (hT p).card_pos; positivity
  field_simp

/-- Hitting lemma: if every request has small failure proportion, a single choice serves all. -/
lemma exists_hitting [DecidableEq β] {Q : Type*} (L : P → Finset β) (hL : ∀ p, (L p).Nonempty)
    (req : Finset Q) (Tr : Q → Finset P) (col : Q → β) (ρ : ℝ)
    (hmem : ∀ q ∈ req, ∀ p ∈ Tr q, col q ∈ L p)
    (hbound : ∀ q ∈ req, ∏ p ∈ Tr q, (1 - 1 / ((L p).card : ℝ)) ≤ ρ)
    (hρ : (req.card : ℝ) * ρ < 1) :
    ∃ σ ∈ Fintype.piFinset L, ∀ q ∈ req, ∃ p ∈ Tr q, σ p = col q := by
  classical
  set Ω := Fintype.piFinset L
  let Bad : Q → Finset (P → β) := fun q =>
    Fintype.piFinset (fun p => if p ∈ Tr q then (L p).erase (col q) else L p)
  have hΩpos : (0 : ℝ) < Ω.card := by
    have : 0 < Ω.card := by
      rw [Fintype.card_piFinset]; exact Finset.prod_pos fun p _ => (hL p).card_pos
    exact_mod_cast this
  have hBad : ∀ q ∈ req, ((Bad q).card : ℝ) ≤ Ω.card * ρ := by
    intro q hq
    have h1 := card_piFinset_ratio (fun p => if p ∈ Tr q then (L p).erase (col q) else L p) L hL
    simp only [Bad]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ hΩpos.le
    refine le_trans (le_of_eq ?_) (hbound q hq)
    rw [← Finset.prod_subset (Finset.subset_univ (Tr q))]
    · refine Finset.prod_congr rfl fun p hp => ?_
      rw [ite_eq_left hp, Finset.card_erase_of_mem (hmem q hq p hp)]
      have hpos : (0 : ℝ) < (L p).card := by exact_mod_cast (hL p).card_pos
      have h1le : 1 ≤ (L p).card := (hL p).card_pos
      push_cast [Nat.cast_sub h1le]
      field_simp
    · intro p _ hp
      rw [ite_eq_right hp]
      have hpos : (0 : ℝ) < (L p).card := by exact_mod_cast (hL p).card_pos
      field_simp
  have hU : ((req.biUnion Bad).card : ℝ) < Ω.card := by
    calc ((req.biUnion Bad).card : ℝ) ≤ ∑ q ∈ req, ((Bad q).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ q ∈ req, (Ω.card * ρ : ℝ) := Finset.sum_le_sum hBad
      _ = Ω.card * (req.card * ρ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ < Ω.card * 1 := by gcongr
      _ = Ω.card := mul_one _
  have : ¬ Ω ⊆ req.biUnion Bad := fun h => by
    have := Finset.card_le_card h
    have : (Ω.card : ℝ) ≤ (req.biUnion Bad).card := by exact_mod_cast this
    linarith
  obtain ⟨σ, hσΩ, hσ⟩ := Finset.not_subset.1 this
  refine ⟨σ, hσΩ, fun q hq => ?_⟩
  by_contra hne
  push Not at hne
  apply hσ
  refine Finset.mem_biUnion.2 ⟨q, hq, ?_⟩
  rw [Fintype.mem_piFinset] at hσΩ ⊢
  intro p
  by_cases hp : p ∈ Tr q
  · rw [ite_eq_left hp]; exact Finset.mem_erase.2 ⟨hne p hp, hσΩ p⟩
  · rw [ite_eq_right hp]; exact hσΩ p

end

section many
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]

/-- Proportion of `ω : ι → β` for which at least `R` coordinates fall into their events is at most
`(∑ p_i)^R`. -/
lemma card_many_le (E : ι → Finset β) (R : ℕ) :
    ((univ.filter (fun ω : ι → β => R ≤ (univ.filter (fun i => ω i ∈ E i)).card)).card : ℝ)
      ≤ (Fintype.card (ι → β) : ℝ) *
        (∑ i, ((E i).card : ℝ) / Fintype.card β) ^ R := by
  classical
  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  let p : ι → ℝ := fun i => ((E i).card : ℝ) / Fintype.card β
  have hp : ∀ i, 0 ≤ p i := fun i => by positivity
  let A : (Fin R ↪ ι) → Finset (ι → β) := fun g =>
    Fintype.piFinset (fun i => if i ∈ univ.map g then E i else univ)
  have hsub : univ.filter (fun ω : ι → β => R ≤ (univ.filter (fun i => ω i ∈ E i)).card)
      ⊆ univ.biUnion A := by
    intro ω hω
    rw [mem_filter] at hω
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hω.2
    let e : T ≃ Fin R := Fintype.equivFinOfCardEq (by simpa using hTc)
    let g : Fin R ↪ ι := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
    refine mem_biUnion.2 ⟨g, mem_univ _, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    split_ifs with hi
    · obtain ⟨k, -, rfl⟩ := mem_map.1 hi
      have : (g k) ∈ T := (e.symm k).2
      exact (mem_filter.1 (hT this)).2
    · exact mem_univ _
  have hA : ∀ g, ((A g).card : ℝ) = (Fintype.card (ι → β) : ℝ) * ∏ k, p (g k) := by
    intro g
    have h1 := card_piFinset_ratio (fun i => if i ∈ univ.map g then E i else univ)
      (fun _ => (univ : Finset β)) (fun _ => univ_nonempty)
    simp only [A]
    rw [h1, Fintype.piFinset_univ, card_univ]
    congr 1
    have : ∀ i, (((if i ∈ univ.map g then E i else univ : Finset β)).card : ℝ) / (univ : Finset β).card
        = if i ∈ univ.map g then p i else 1 := by
      intro i
      split_ifs
      · rfl
      · rw [card_univ]; field_simp
    simp_rw [this]
    rw [Finset.prod_ite_mem, univ_inter, prod_map]
  calc ((univ.filter (fun ω : ι → β => R ≤ (univ.filter (fun i => ω i ∈ E i)).card)).card : ℝ)
      ≤ ((univ.biUnion A).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ g, ((A g).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ = ∑ g : Fin R ↪ ι, (Fintype.card (ι → β) : ℝ) * ∏ k, p (g k) := by simp_rw [hA]
    _ = (Fintype.card (ι → β) : ℝ) * ∑ g : Fin R ↪ ι, ∏ k, p (g k) := by rw [mul_sum]
    _ ≤ (Fintype.card (ι → β) : ℝ) * ∑ g : Fin R → ι, ∏ k, p (g k) := by
        gcongr
        let emb : (Fin R ↪ ι) ↪ (Fin R → ι) := ⟨fun g => (g : Fin R → ι), DFunLike.coe_injective⟩
        calc ∑ g : Fin R ↪ ι, ∏ k, p (g k) = ∑ g ∈ univ.map emb, ∏ k, p (g k) := by
              rw [sum_map]; rfl
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
              fun g _ _ => prod_nonneg fun k _ => hp (g k)
    _ = (Fintype.card (ι → β) : ℝ) * (∑ i, p i) ^ R := by
        rw [← Fintype.prod_sum (fun (_ : Fin R) i => p i)]
        simp

end many

end EH

/-! Linear algebra over `ZMod 2` on `X → ZMod 2`. -/

namespace EH
open Finset Module

noncomputable section
open Classical

instance fact_prime_two' : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {X : Type*} [Fintype X] [DecidableEq X]


lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

lemma zmod2_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := (zmod2_cases x).resolve_left h

/-- support of a vector -/
def supp (w : X → ZMod 2) : Finset X := univ.filter (fun z => w z ≠ 0)

/-- indicator vector -/
def ind (A : Finset X) : X → ZMod 2 := fun z => if z ∈ A then 1 else 0

omit [DecidableEq X] in
@[simp] lemma mem_supp {w : X → ZMod 2} {z : X} : z ∈ supp w ↔ w z ≠ 0 := by simp [supp]

lemma ind_supp (w : X → ZMod 2) : ind (supp w) = w := by
  funext z
  simp only [ind, mem_supp]
  split_ifs with h
  · exact (zmod2_ne_zero h).symm
  · push Not at h; exact h.symm

lemma supp_ind (A : Finset X) : supp (ind A) = A := by
  ext z; simp [ind]

omit [DecidableEq X] in
lemma supp_eq_empty {w : X → ZMod 2} : supp w = ∅ ↔ w = 0 := by
  constructor
  · intro h; funext z
    by_contra hz
    have : z ∈ supp w := mem_supp.2 hz
    rw [h] at this; simp at this
  · rintro rfl; ext z; simp

lemma supp_add_subset (v w : X → ZMod 2) : supp (v + w) ⊆ supp v ∪ supp w := by
  intro z hz
  simp only [mem_supp, Pi.add_apply, mem_union] at hz ⊢
  by_contra h; push Not at h; rw [h.1, h.2] at hz; simp at hz

lemma sum_eq_card_supp (w : X → ZMod 2) : ∑ z, w z = ((supp w).card : ZMod 2) := by
  conv_lhs => rw [← ind_supp w]
  simp only [ind]
  rw [Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]

/-- vectors supported in `B` -/
def supported (B : Finset X) : Submodule (ZMod 2) (X → ZMod 2) where
  carrier := {w | ∀ z, z ∉ B → w z = 0}
  add_mem' := by
    intro a b ha hb z hz; simp [ha z hz, hb z hz]
  zero_mem' := by intro z _; rfl
  smul_mem' := by
    intro c w hw z hz; simp [hw z hz]

lemma mem_supported {B : Finset X} {w : X → ZMod 2} : w ∈ supported B ↔ supp w ⊆ B := by
  constructor
  · intro h z hz
    by_contra hzB
    exact (mem_supp.1 hz) (h z hzB)
  · intro h z hz
    by_contra hw
    exact hz (h (mem_supp.2 hw))

lemma supported_mono {B C : Finset X} (h : B ⊆ C) : supported B ≤ supported C := by
  intro w hw; rw [mem_supported] at hw ⊢; exact hw.trans h

lemma natCard_supported (B : Finset X) : Nat.card (supported B) = 2 ^ B.card := by
  have e : (supported B) ≃ B.powerset := {
    toFun := fun w => ⟨supp w.1, mem_powerset.2 (mem_supported.1 w.2)⟩
    invFun := fun A => ⟨ind A.1, mem_supported.2 (by rw [supp_ind]; exact mem_powerset.1 A.2)⟩
    left_inv := fun w => by ext1; simp [ind_supp]
    right_inv := fun A => by ext1; simp [supp_ind] }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, card_powerset]

lemma natCard_eq_pow_finrank (K : Submodule (ZMod 2) (X → ZMod 2)) :
    Nat.card K = 2 ^ finrank (ZMod 2) K := by
  rw [Nat.card_eq_fintype_card (α := K), Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

lemma natCard_pos (K : Submodule (ZMod 2) (X → ZMod 2)) : 0 < Nat.card K := by
  rw [natCard_eq_pow_finrank]; positivity

omit [DecidableEq X] in
lemma natCard_mono {K L : Submodule (ZMod 2) (X → ZMod 2)} (h : K ≤ L) :
    Nat.card K ≤ Nat.card L :=
  Nat.card_le_card_of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

lemma natCard_eq_filter (E : Submodule (ZMod 2) (X → ZMod 2)) :
    Nat.card E = (univ.filter (fun v : X → ZMod 2 => v ∈ E)).card := by
  rw [Nat.card_eq_fintype_card]; convert Fintype.card_subtype (fun v : X → ZMod 2 => v ∈ E)

/-- rank–nullity in cardinality form -/
lemma natCard_le_ker_mul {M T : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Finite M]
    [AddCommGroup T] [Module (ZMod 2) T] [Finite T] (f : M →ₗ[ZMod 2] T) :
    Nat.card M ≤ Nat.card (LinearMap.ker f) * Nat.card T := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker f).toAddSubgroup
  have h2 : Nat.card (M ⧸ (LinearMap.ker f).toAddSubgroup) = Nat.card (LinearMap.range f) :=
    Nat.card_congr (f.quotKerEquivRange.toEquiv)
  have h3 : Nat.card (LinearMap.range f) ≤ Nat.card T :=
    Nat.card_le_card_of_injective _ Subtype.coe_injective
  calc Nat.card M = Nat.card (M ⧸ (LinearMap.ker f).toAddSubgroup) *
        Nat.card (LinearMap.ker f).toAddSubgroup := h1
    _ ≤ Nat.card T * Nat.card (LinearMap.ker f) := by
        rw [h2]; exact Nat.mul_le_mul h3 le_rfl
    _ = _ := mul_comm _ _

lemma natCard_eq_ker_mul_of_surj {M T : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Finite M]
    [AddCommGroup T] [Module (ZMod 2) T] [Finite T] (f : M →ₗ[ZMod 2] T)
    (hf : Function.Surjective f) :
    Nat.card M = Nat.card (LinearMap.ker f) * Nat.card T := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker f).toAddSubgroup
  have h2 : Nat.card (M ⧸ (LinearMap.ker f).toAddSubgroup) = Nat.card (LinearMap.range f) :=
    Nat.card_congr (f.quotKerEquivRange.toEquiv)
  have h3 : Nat.card (LinearMap.range f) = Nat.card T := by
    rw [LinearMap.range_eq_top.2 hf]; exact Nat.card_congr (Equiv.Set.univ T)
  rw [h1, h2, h3, mul_comm]; rfl

omit [DecidableEq X] in
/-- `|S ⊓ ker φ| * |T| ≥ |S|` -/
lemma natCard_inf_ker {T : Type*} [AddCommGroup T] [Module (ZMod 2) T] [Finite T]
    (S : Submodule (ZMod 2) (X → ZMod 2)) (φ : (X → ZMod 2) →ₗ[ZMod 2] T) :
    Nat.card S ≤ Nat.card (S ⊓ LinearMap.ker φ : Submodule (ZMod 2) (X → ZMod 2)) * Nat.card T := by
  have h := natCard_le_ker_mul (φ.comp S.subtype)
  have e : LinearMap.ker (φ.comp S.subtype) ≃ (S ⊓ LinearMap.ker φ : Submodule (ZMod 2) (X → ZMod 2)) :=
    { toFun := fun v => ⟨v.1.1, Submodule.mem_inf.2 ⟨v.1.2, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 v.2)⟩⟩
      invFun := fun v => ⟨⟨v.1, (Submodule.mem_inf.1 v.2).1⟩,
        LinearMap.mem_ker.2 (LinearMap.mem_ker.1 (Submodule.mem_inf.1 v.2).2)⟩
      left_inv := fun v => rfl
      right_inv := fun v => rfl }
  rwa [Nat.card_congr e] at h

omit [Fintype X] [DecidableEq X] in
/-- A subspace contained in the union of two subspaces lies in one of them. -/
lemma le_or_le_of_subset_union {K A B : Submodule (ZMod 2) (X → ZMod 2)}
    (h : ∀ v ∈ K, v ∈ A ∨ v ∈ B) : K ≤ A ∨ K ≤ B := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, haK, haA⟩, ⟨b, hbK, hbB⟩⟩ :=
    And.intro (Set.not_subset.1 hc.1) (Set.not_subset.1 hc.2)
  have haB : a ∈ B := (h a haK).resolve_left haA
  have hbA : b ∈ A := (h b hbK).resolve_right hbB
  rcases h (a + b) (K.add_mem haK hbK) with hab | hab
  · exact haA (by simpa using A.sub_mem hab hbA)
  · exact hbB (by simpa using B.sub_mem hab haB)

/-- support of a subspace -/
def suppS (E : Submodule (ZMod 2) (X → ZMod 2)) : Finset X :=
  univ.filter (fun z => ∃ v ∈ E, v z ≠ 0)

lemma supp_subset_suppS {E : Submodule (ZMod 2) (X → ZMod 2)} {v : X → ZMod 2} (hv : v ∈ E) :
    supp v ⊆ suppS E := by
  intro z hz; simp only [suppS, mem_filter, mem_univ, true_and]; exact ⟨v, hv, mem_supp.1 hz⟩

lemma suppS_subset {E : Submodule (ZMod 2) (X → ZMod 2)} {B : Finset X} (h : E ≤ supported B) :
    suppS E ⊆ B := by
  intro z hz
  simp only [suppS, mem_filter, mem_univ, true_and] at hz
  obtain ⟨v, hv, hvz⟩ := hz
  exact mem_supported.1 (h hv) (mem_supp.2 hvz)

/-- In a subspace, a coordinate that is not identically zero is `1` on exactly half the vectors. -/
lemma two_mul_card_coord (E : Submodule (ZMod 2) (X → ZMod 2)) (z : X) :
    2 * (univ.filter (fun v : X → ZMod 2 => v ∈ E ∧ v z ≠ 0)).card ≤ Nat.card E := by
  rw [natCard_eq_filter]
  set S1 := univ.filter (fun v : X → ZMod 2 => v ∈ E ∧ v z ≠ 0)
  set S0 := univ.filter (fun v : X → ZMod 2 => v ∈ E ∧ v z = 0)
  have hall : univ.filter (fun v : X → ZMod 2 => v ∈ E) = S1 ∪ S0 := by
    ext v; simp only [S1, S0, mem_filter, mem_univ, true_and, mem_union]; tauto
  have hdisj : Disjoint S1 S0 := by
    rw [disjoint_left]; intro v h1 h0
    simp only [S1, S0, mem_filter] at h1 h0; exact h1.2.2 h0.2.2
  rcases S1.eq_empty_or_nonempty with hS | ⟨v0, hv0⟩
  · rw [hS]; simp
  · simp only [S1, mem_filter, mem_univ, true_and] at hv0
    have h1 : S1.card ≤ S0.card := by
      refine card_le_card_of_injOn (fun v => v + v0) ?_ ?_
      · intro v hv
        simp only [S1, S0, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hv ⊢
        refine ⟨E.add_mem hv.1 hv0.1, ?_⟩
        simp only [Pi.add_apply]
        rw [zmod2_ne_zero hv.2, zmod2_ne_zero hv0.2]; decide
      · intro a _ b _ h; simpa using h
    rw [hall, card_union_of_disjoint hdisj]; omega

/-- Small weight vector in a subspace with at least 32 elements. -/
lemma exists_small_weight (E : Submodule (ZMod 2) (X → ZMod 2)) (B : Finset X)
    (hEB : E ≤ supported B) (h32 : 32 ≤ Nat.card E) :
    ∃ v ∈ E, v ≠ 0 ∧ 31 * (supp v).card ≤ 16 * B.card := by
  by_contra hcon
  push Not at hcon
  set Es := univ.filter (fun v : X → ZMod 2 => v ∈ E)
  have hEs : Es.card = Nat.card E := (natCard_eq_filter E).symm
  -- double counting
  have hdc : ∑ v ∈ Es, (supp v).card = ∑ z ∈ B,
      (univ.filter (fun v : X → ZMod 2 => v ∈ E ∧ v z ≠ 0)).card := by
    rw [Finset.sum_subset (subset_univ B) ?_]
    · simp only [supp, card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Es, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ E <;> simp [hv]
    · intro z _ hz
      rw [card_eq_zero, filter_eq_empty_iff]
      intro v _ hv
      exact hv.2 (mem_supported.1 (hEB hv.1) |> fun h => by
        by_contra hz'; exact hz (h (mem_supp.2 hz')))
  have hup : 2 * ∑ v ∈ Es, (supp v).card ≤ B.card * Nat.card E := by
    rw [hdc, mul_sum]
    calc ∑ z ∈ B, 2 * (univ.filter (fun v : X → ZMod 2 => v ∈ E ∧ v z ≠ 0)).card
        ≤ ∑ z ∈ B, Nat.card E := sum_le_sum fun z _ => two_mul_card_coord E z
      _ = B.card * Nat.card E := by rw [sum_const, smul_eq_mul]
  have h0 : (0 : X → ZMod 2) ∈ Es := by simp [Es, E.zero_mem]
  have hlow : (Es.card - 1) * (16 * B.card + 1) ≤ 31 * ∑ v ∈ Es, (supp v).card := by
    rw [mul_sum, ← sum_erase_add _ _ h0]
    have : (Es.erase 0).card = Es.card - 1 := card_erase_of_mem h0
    calc (Es.card - 1) * (16 * B.card + 1) = ∑ v ∈ Es.erase 0, (16 * B.card + 1) := by
          rw [sum_const, smul_eq_mul, this]
      _ ≤ ∑ v ∈ Es.erase 0, 31 * (supp v).card := by
          refine sum_le_sum fun v hv => ?_
          have hv' := mem_erase.1 hv
          have := hcon v (by simpa [Es] using hv'.2) hv'.1
          omega
      _ ≤ _ := Nat.le_add_right _ _
  rw [hEs] at hlow
  obtain ⟨e, he⟩ : ∃ e, Nat.card E = e + 1 := ⟨Nat.card E - 1, by omega⟩
  rw [he] at hlow hup h32
  simp only [Nat.add_sub_cancel] at hlow
  nlinarith [Nat.mul_le_mul_right B.card h32]

omit [DecidableEq X] in
/-- every subspace of rank `≥ k` contains a subspace of rank exactly `k` -/
lemma exists_le_finrank_eq (K : Submodule (ZMod 2) (X → ZMod 2)) (k : ℕ)
    (hk : k ≤ finrank (ZMod 2) K) :
    ∃ E ≤ K, finrank (ZMod 2) E = k := by
  let b := Module.finBasis (ZMod 2) K
  let w : Fin k → (X → ZMod 2) := fun j => (b (Fin.castLE hk j) : X → ZMod 2)
  have hw : LinearIndependent (ZMod 2) w := by
    have h1 := b.linearIndependent.comp (Fin.castLE hk) (Fin.castLE_injective hk)
    exact h1.map' K.subtype (Submodule.ker_subtype K)
  refine ⟨Submodule.span (ZMod 2) (Set.range w), ?_, ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (b _).2
  · rw [finrank_span_eq_card hw, Fintype.card_fin]

lemma natCard_eq_pow_iff (K : Submodule (ZMod 2) (X → ZMod 2)) (k : ℕ) :
    Nat.card K = 2 ^ k ↔ finrank (ZMod 2) K = k := by
  rw [natCard_eq_pow_finrank]
  exact ⟨fun h => Nat.pow_right_injective le_rfl h, fun h => by rw [h]⟩

lemma le_finrank_of_natCard {K : Submodule (ZMod 2) (X → ZMod 2)} {k : ℕ}
    (h : 2 ^ k ≤ Nat.card K) : k ≤ finrank (ZMod 2) K := by
  rw [natCard_eq_pow_finrank] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h

omit [DecidableEq X] in
/-- a basis of a subspace of rank `k`, as linearly independent vectors of the ambient space spanning it -/
lemma exists_basis_vecs (E : Submodule (ZMod 2) (X → ZMod 2)) (k : ℕ)
    (hk : finrank (ZMod 2) E = k) :
    ∃ w : Fin k → (X → ZMod 2), LinearIndependent (ZMod 2) w ∧ (∀ j, w j ∈ E) ∧
      ∀ v ∈ E, ∃ c : Fin k → ZMod 2, v = ∑ j, c j • w j := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) E hk
  refine ⟨fun j => (b j : X → ZMod 2), ?_, fun j => (b j).2, ?_⟩
  · exact b.linearIndependent.map' E.subtype (Submodule.ker_subtype E)
  · intro v hv
    refine ⟨fun j => b.repr ⟨v, hv⟩ j, ?_⟩
    have := b.sum_repr ⟨v, hv⟩
    have h2 := congrArg (fun u : E => (u : X → ZMod 2)) this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm

end
end EH

/-! The trichotomy for a subspace `K` (Lemma D of PROOF.md). -/

namespace EH
open Finset Module

noncomputable section
open Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma card_nonzero_patterns :
    (univ.filter (fun θ : Fin 6 → ZMod 2 => θ ≠ 0)).card = 63 := by
  rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  norm_num

/-- one pigeonhole step: a hyperplane of a 6-dimensional subspace with small support -/
lemma exists_hyperplane_small (E : Submodule (ZMod 2) (X → ZMod 2)) (B : Finset X)
    (hEB : E ≤ supported B) (h6 : finrank (ZMod 2) E = 6) :
    ∃ D ≤ E, finrank (ZMod 2) D = 5 ∧ 63 * (suppS D).card ≤ 62 * B.card := by
  obtain ⟨w, hind, hwE, hspan⟩ := exists_basis_vecs E 6 h6
  let pat : X → (Fin 6 → ZMod 2) := fun z i => w i z
  set S := suppS E with hS
  have hpat : ∀ z ∈ S, pat z ≠ 0 := by
    intro z hz hpz
    simp only [hS, suppS, mem_filter, mem_univ, true_and] at hz
    obtain ⟨v, hv, hvz⟩ := hz
    obtain ⟨c, rfl⟩ := hspan v hv
    apply hvz
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : w j z = 0 := congrFun hpz j
    rw [this, mul_zero]
  set t := univ.filter (fun θ : Fin 6 → ZMod 2 => θ ≠ 0)
  have hmaps : ∀ z ∈ S, pat z ∈ t := fun z hz => by simpa [t] using hpat z hz
  have htne : t.Nonempty := by
    rw [← card_pos, card_nonzero_patterns]; norm_num
  have hb : t.card • ((S.card : ℚ) / 63) ≤ (S.card : ℚ) := by
    rw [card_nonzero_patterns, nsmul_eq_mul]; push_cast; linarith
  obtain ⟨θ, hθt, hθ⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps htne hb
  set Fb := S.filter (fun z => pat z = θ)
  -- S nonempty
  have hw0 : w 0 ≠ 0 := hind.ne_zero 0
  obtain ⟨z1, hz1⟩ : ∃ z, w 0 z ≠ 0 := by
    by_contra h; push Not at h; exact hw0 (funext h)
  have hS1 : 1 ≤ S.card := card_pos.2 ⟨z1, by
    simp only [hS, suppS, mem_filter, mem_univ, true_and]; exact ⟨w 0, hwE 0, hz1⟩⟩
  have hFb : (1 : ℚ) / 63 ≤ Fb.card := by
    refine le_trans ?_ hθ
    have : (1 : ℚ) ≤ S.card := by exact_mod_cast hS1
    linarith
  obtain ⟨z0, hz0⟩ : Fb.Nonempty := by
    rw [← card_pos]; have : (0 : ℚ) < Fb.card := by linarith
    exact_mod_cast this
  have hz0' := mem_filter.1 hz0
  let D : Submodule (ZMod 2) (X → ZMod 2) := E ⊓ LinearMap.ker (LinearMap.proj z0)
  refine ⟨D, inf_le_left, ?_, ?_⟩
  · -- rank 5
    let f : E →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj z0).comp E.subtype
    have hsurj : Function.Surjective f := by
      obtain ⟨i, hi⟩ : ∃ i, θ i ≠ 0 := by
        by_contra h; push Not at h; exact (mem_filter.1 hθt).2 (funext h)
      have hwi : w i z0 = 1 := by
        have : pat z0 i = θ i := congrFun hz0'.2 i
        have hi' : w i z0 ≠ 0 := by rw [show w i z0 = θ i from this]; exact hi
        exact zmod2_ne_zero hi'
      intro y
      rcases zmod2_cases y with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨⟨w i, hwE i⟩, by simp [f, hwi]⟩
    have h1 := natCard_eq_ker_mul_of_surj f hsurj
    have e : LinearMap.ker f ≃ D :=
      { toFun := fun v => ⟨v.1.1, Submodule.mem_inf.2 ⟨v.1.2,
          LinearMap.mem_ker.2 (LinearMap.mem_ker.1 v.2)⟩⟩
        invFun := fun v => ⟨⟨v.1, (Submodule.mem_inf.1 v.2).1⟩,
          LinearMap.mem_ker.2 (LinearMap.mem_ker.1 (Submodule.mem_inf.1 v.2).2)⟩
        left_inv := fun v => rfl
        right_inv := fun v => rfl }
    rw [Nat.card_congr e, (natCard_eq_pow_iff E 6).2 h6, Nat.card_eq_fintype_card (α := ZMod 2),
      ZMod.card] at h1
    have : Nat.card D = 2 ^ 5 := by omega
    exact (natCard_eq_pow_iff D 5).1 this
  · -- support
    have hsub : suppS D ⊆ S \ Fb := by
      intro z hz
      simp only [suppS, mem_filter, mem_univ, true_and] at hz
      obtain ⟨v, hv, hvz⟩ := hz
      have hvE : v ∈ E := (Submodule.mem_inf.1 hv).1
      have hvz0 : v z0 = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hv).2
      rw [mem_sdiff]
      refine ⟨by simp only [hS, suppS, mem_filter, mem_univ, true_and]; exact ⟨v, hvE, hvz⟩, ?_⟩
      intro hzF
      have hpz : pat z = pat z0 := by rw [(mem_filter.1 hzF).2, hz0'.2]
      apply hvz
      obtain ⟨c, rfl⟩ := hspan v hvE
      rw [← hvz0]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : w j z = w j z0 := congrFun hpz j
      rw [this]
    have h1 : (suppS D).card ≤ S.card - Fb.card := by
      have := card_le_card hsub
      rwa [card_sdiff_of_subset (filter_subset _ _)] at this
    have h1b : Fb.card ≤ S.card := card_le_card (filter_subset _ _)
    have h2 : S.card ≤ B.card := card_le_card (suppS_subset hEB)
    have h3 : S.card ≤ 63 * Fb.card := by
      have : (S.card : ℚ) ≤ 63 * Fb.card := by linarith
      exact_mod_cast this
    omega

/-- Lemma D (trichotomy). -/
theorem trichotomy {F G : Type*} [AddCommGroup F] [Module (ZMod 2) F] [AddCommGroup G]
    [Module (ZMod 2) G]
    (K : Submodule (ZMod 2) (X → ZMod 2)) (B : Finset X) (hKB : K ≤ supported B)
    (h64 : 64 ≤ Nat.card K)
    (Vo : (X → ZMod 2) →ₗ[ZMod 2] F) (Vi : (X → ZMod 2) →ₗ[ZMod 2] G) :
    (∃ w ∈ K, Vo w ≠ 0 ∧ Vi w ≠ 0) ∨
    (∃ A ∈ K, A ≠ 0 ∧ Vi A = 0 ∧ 31 * (supp A).card ≤ 16 * B.card) ∨
    (∃ w : Fin 5 → (X → ZMod 2), LinearIndependent (ZMod 2) w ∧
      (∀ j, w j ∈ K ∧ Vo (w j) = 0) ∧ (∃ j, Vi (w j) ≠ 0) ∧
      ∃ C ⊆ B, (∀ j, supp (w j) ⊆ C) ∧ 63 * C.card ≤ 62 * B.card) := by
  by_cases h1 : ∃ w ∈ K, Vo w ≠ 0 ∧ Vi w ≠ 0
  · exact Or.inl h1
  right
  push Not at h1
  have hU : K ≤ LinearMap.ker Vo ∨ K ≤ LinearMap.ker Vi := by
    refine le_or_le_of_subset_union fun v hv => ?_
    by_cases h : Vo v = 0
    · exact Or.inl (LinearMap.mem_ker.2 h)
    · exact Or.inr (LinearMap.mem_ker.2 (h1 v hv h))
  set E1 : Submodule (ZMod 2) (X → ZMod 2) := K ⊓ LinearMap.ker Vi
  by_cases h32 : 32 ≤ Nat.card E1
  · left
    obtain ⟨v, hv, hv0, hsmall⟩ := exists_small_weight E1 B (inf_le_left.trans hKB) h32
    exact ⟨v, (Submodule.mem_inf.1 hv).1, hv0, LinearMap.mem_ker.1 (Submodule.mem_inf.1 hv).2,
      hsmall⟩
  · right
    push Not at h32
    have hKo : K ≤ LinearMap.ker Vo := by
      rcases hU with h | h
      · exact h
      · exfalso
        have : E1 = K := inf_eq_left.2 h
        rw [this] at h32; omega
    have h6 : 6 ≤ finrank (ZMod 2) K := le_finrank_of_natCard (by simpa using h64)
    obtain ⟨E6, hE6K, hE6⟩ := exists_le_finrank_eq K 6 h6
    obtain ⟨D, hDE, hD5, hDs⟩ := exists_hyperplane_small E6 B (hE6K.trans hKB) hE6
    obtain ⟨w, hind, hwD, hspan⟩ := exists_basis_vecs D 5 hD5
    have hDK : D ≤ K := hDE.trans hE6K
    refine ⟨w, hind, fun j => ⟨hDK (hwD j), LinearMap.mem_ker.1 (hKo (hDK (hwD j)))⟩, ?_,
      suppS D, suppS_subset (hDK.trans hKB), fun j => supp_subset_suppS (hwD j), hDs⟩
    by_contra hall
    push Not at hall
    have hDE1 : D ≤ E1 := by
      intro v hv
      refine Submodule.mem_inf.2 ⟨hDK hv, LinearMap.mem_ker.2 ?_⟩
      obtain ⟨c, rfl⟩ := hspan v hv
      simp [map_sum, hall]
    have := natCard_mono hDE1
    rw [(natCard_eq_pow_iff D 5).2 hD5] at this
    omega

end
end EH

/-! Label maps, uniformity (Lemma A) and outer kernel bound (Lemma B). -/

namespace EH
open Finset Module

noncomputable section
open Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- the linear map `w ↦ ∑ w_z t_z` defined by a label table `t` -/
def lab {β : Type*} [AddCommGroup β] [Module (ZMod 2) β] (t : X → β) :
    (X → ZMod 2) →ₗ[ZMod 2] β where
  toFun w := ∑ z, w z • t z
  map_add' v w := by simp [add_smul, sum_add_distrib]
  map_smul' c w := by simp [smul_sum, mul_smul]

omit [DecidableEq X] in
lemma lab_apply {β : Type*} [AddCommGroup β] [Module (ZMod 2) β] (t : X → β) (w : X → ZMod 2) :
    lab t w = ∑ z, w z • t z := rfl

omit [DecidableEq X] in
lemma lab_map {β γ : Type*} [AddCommGroup β] [Module (ZMod 2) β] [AddCommGroup γ]
    [Module (ZMod 2) γ] (π : β →ₗ[ZMod 2] γ) (t : X → β) (w : X → ZMod 2) :
    lab (fun z => π (t z)) w = π (lab t w) := by
  simp [lab_apply, map_sum, map_smul]

/-- evaluation of label maps at a fixed vector, as a linear map in the table -/
def labT {β : Type*} [AddCommGroup β] [Module (ZMod 2) β] (w : X → ZMod 2) :
    (X → β) →ₗ[ZMod 2] β where
  toFun t := lab t w
  map_add' s t := by simp [lab_apply, smul_add, sum_add_distrib]
  map_smul' c t := by simp [lab_apply, smul_sum, smul_comm (w _) c]

/-- Lemma A: uniformity of label maps on independent vectors. -/
theorem card_lab_kernel {β γ : Type*} [AddCommGroup β] [Module (ZMod 2) β] [Fintype β]
    [AddCommGroup γ] [Module (ZMod 2) γ] [Fintype γ]
    (π : β →ₗ[ZMod 2] γ) (hπ : Function.Surjective π) {q : ℕ} (w : Fin q → X → ZMod 2)
    (hw : LinearIndependent (ZMod 2) w) :
    (univ.filter (fun t : X → β => ∀ j, π (lab t (w j)) = 0)).card * Fintype.card γ ^ q
      = Fintype.card β ^ Fintype.card X := by
  let Ψ : (X → β) →ₗ[ZMod 2] (Fin q → γ) := LinearMap.pi (fun j => π.comp (labT (w j)))
  -- dual functionals
  let Φ : (Fin q → ZMod 2) →ₗ[ZMod 2] (X → ZMod 2) :=
    { toFun := fun c => ∑ j, c j • w j
      map_add' := fun a b => by simp [add_smul, sum_add_distrib]
      map_smul' := fun a b => by simp [smul_sum, mul_smul] }
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext j
    exact Fintype.linearIndependent_iff.1 hw c hc j
  have hdual := LinearMap.dualMap_surjective_of_injective hΦ
  choose ψ hψ using fun i : Fin q => hdual (LinearMap.proj i)
  have hψw : ∀ i j, ψ i (w j) = if i = j then 1 else 0 := by
    intro i j
    have h1 : Φ (Pi.single j 1) = w j := by
      simp [Φ, Pi.single_apply]
    have h2 := congrArg (fun f : Module.Dual (ZMod 2) (Fin q → ZMod 2) => f (Pi.single j 1)) (hψ i)
    simp only [LinearMap.dualMap_apply, h1, LinearMap.proj_apply] at h2
    rw [h2, Pi.single_apply]
  have hsurj : Function.Surjective Ψ := by
    intro y
    let s := Function.surjInv hπ
    let e : X → X → ZMod 2 := fun z z' => if z = z' then 1 else 0
    refine ⟨fun z => ∑ i, ψ i (e z) • s (y i), ?_⟩
    funext j
    show π (lab (fun z => ∑ i, ψ i (e z) • s (y i)) (w j)) = y j
    rw [← lab_map, lab_apply]
    simp only [map_sum, map_smul]
    simp_rw [smul_sum, smul_smul]
    rw [sum_comm]
    simp_rw [← sum_smul]
    have : ∀ i, ∑ z, w j z * ψ i (e z) = ψ i (w j) := by
      intro i
      conv_rhs => rw [pi_eq_sum_univ (w j)]
      simp [map_sum, map_smul, e]
    simp_rw [this, hψw]
    simp
    exact Function.surjInv_eq hπ (y j)
  have h := natCard_eq_ker_mul_of_surj Ψ hsurj
  have hker : Nat.card (LinearMap.ker Ψ) =
      (univ.filter (fun t : X → β => ∀ j, π (lab t (w j)) = 0)).card := by
    have hset : ∀ t, t ∈ LinearMap.ker Ψ ↔ ∀ j, π (lab t (w j)) = 0 := by
      intro t
      simp only [LinearMap.mem_ker, Ψ]
      constructor
      · intro h j; exact congrFun h j
      · intro h; funext j; exact h j
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight hset)
  rw [hker, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin] at h
  rw [← h]

/-- Lemma A for a single nonzero vector. -/
theorem card_lab_kernel_one {β γ : Type*} [AddCommGroup β] [Module (ZMod 2) β] [Fintype β]
    [AddCommGroup γ] [Module (ZMod 2) γ] [Fintype γ]
    (π : β →ₗ[ZMod 2] γ) (hπ : Function.Surjective π) (v : X → ZMod 2) (hv : v ≠ 0) :
    (univ.filter (fun t : X → β => π (lab t v) = 0)).card * Fintype.card γ
      = Fintype.card β ^ Fintype.card X := by
  have hw : LinearIndependent (ZMod 2) (fun _ : Fin 1 => v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp only [Fin.sum_univ_one] at hg
    rcases zmod2_cases (g 0) with h | h
    · exact h
    · rw [h, one_smul] at hg; exact absurd hg hv
  have := card_lab_kernel π hπ (fun _ : Fin 1 => v) hw
  rw [pow_one] at this
  have hset : univ.filter (fun t : X → β => π (lab t v) = 0) =
      univ.filter (fun t : X → β => ∀ j : Fin 1, π (lab t ((fun _ : Fin 1 => v) j)) = 0) := by
    ext t; simp
  rw [hset, this]

/-- Lemma B: tables whose kernel on `B` is large are rare. -/
theorem card_bad_table {β : Type*} [AddCommGroup β] [Module (ZMod 2) β] [Fintype β]
    (B : Finset X) (τ : ℕ) :
    (univ.filter (fun t : X → β =>
        2 ^ τ < Nat.card (supported B ⊓ LinearMap.ker (lab t) : Submodule (ZMod 2) (X → ZMod 2)))).card
      * Fintype.card β ^ (τ + 1)
      ≤ (2 ^ B.card) ^ (τ + 1) * Fintype.card β ^ Fintype.card X := by
  set Sb := univ.filter (fun v : X → ZMod 2 => v ∈ supported B)
  have hSb : Sb.card = 2 ^ B.card := by rw [← natCard_eq_filter, natCard_supported]
  set Tup := Fintype.piFinset (fun _ : Fin (τ + 1) => Sb)
  have hTup : Tup.card = (2 ^ B.card) ^ (τ + 1) := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, hSb]
  let Aw : (Fin (τ + 1) → X → ZMod 2) → Finset (X → β) := fun w =>
    if LinearIndependent (ZMod 2) w then univ.filter (fun t : X → β => ∀ j, lab t (w j) = 0)
    else ∅
  have hsub : univ.filter (fun t : X → β =>
      2 ^ τ < Nat.card (supported B ⊓ LinearMap.ker (lab t) : Submodule (ZMod 2) (X → ZMod 2)))
      ⊆ Tup.biUnion Aw := by
    intro t ht
    rw [mem_filter] at ht
    have hfr : τ + 1 ≤ finrank (ZMod 2)
        (supported B ⊓ LinearMap.ker (lab t) : Submodule (ZMod 2) (X → ZMod 2)) :=
      by
        have h2 := ht.2
        rw [natCard_eq_pow_finrank] at h2
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
    obtain ⟨E, hE, hEr⟩ := exists_le_finrank_eq _ _ hfr
    obtain ⟨w, hind, hwE, -⟩ := exists_basis_vecs E (τ + 1) hEr
    refine mem_biUnion.2 ⟨w, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]; intro j
      simp only [Sb, mem_filter, mem_univ, true_and]
      exact (Submodule.mem_inf.1 (hE (hwE j))).1
    · simp only [Aw, ite_eq_left hind, mem_filter, mem_univ, true_and]
      intro j; exact LinearMap.mem_ker.1 (Submodule.mem_inf.1 (hE (hwE j))).2
  have hAw : ∀ w, (Aw w).card * Fintype.card β ^ (τ + 1) ≤ Fintype.card β ^ Fintype.card X := by
    intro w
    by_cases hind : LinearIndependent (ZMod 2) w
    · simp only [Aw, ite_eq_left hind]
      have := card_lab_kernel (LinearMap.id : β →ₗ[ZMod 2] β) Function.surjective_id w hind
      simp only [LinearMap.id_apply] at this
      rw [this]
    · simp [Aw, ite_eq_right hind]
  calc _ ≤ (Tup.biUnion Aw).card * Fintype.card β ^ (τ + 1) :=
        Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (∑ w ∈ Tup, (Aw w).card) * Fintype.card β ^ (τ + 1) :=
        Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ w ∈ Tup, (Aw w).card * Fintype.card β ^ (τ + 1) := by rw [sum_mul]
    _ ≤ ∑ w ∈ Tup, Fintype.card β ^ Fintype.card X := sum_le_sum fun w _ => hAw w
    _ = _ := by rw [sum_const, smul_eq_mul, hTup]

end
end EH

/-! Extension counting (Lemma E). -/

namespace EH
open Finset

variable {X : Type*} [DecidableEq X]

lemma exists_ext_family (Y C S Q : Finset X) (hCY : C ⊆ Y) (hSY : S ⊆ Y) (hQY : Q ⊆ Y)
    (hCS : Disjoint C S) (hCQ : Disjoint C Q) (hSQ : Disjoint S Q) (hQ : Q.card = 3)
    (𝓔 : Finset (Finset X)) (h𝓔 : ∀ E ∈ 𝓔, E ⊆ S) (ρ : ℕ) :
    ∃ 𝓑 : Finset (Finset X), 𝓑.card = 𝓔.card ∧ ∀ B ∈ 𝓑, C ⊆ B ∧ B ⊆ Y ∧ B.card % 4 = ρ % 4 ∧
      ∃ E ∈ 𝓔, B.card ≤ C.card + E.card + 3 := by
  have hQs : ∀ j : ℕ, ∃ T ⊆ Q, T.card = j % 4 ∧ j % 4 ≤ 3 := by
    intro j
    have h1 : j % 4 ≤ 3 := by omega
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (s := Q) (n := j % 4) (by omega)
    exact ⟨T, hT, hTc, h1⟩
  choose Qs hQsQ hQsc hQs3 using hQs
  let jE : Finset X → ℕ := fun E => ρ + 3 * (C.card + E.card)
  let mk : Finset X → Finset X := fun E => C ∪ E ∪ Qs (jE E)
  have hmk_card : ∀ E ∈ 𝓔, (mk E).card = C.card + E.card + (jE E) % 4 := by
    intro E hE
    have hES := h𝓔 E hE
    have d1 : Disjoint C E := hCS.mono_right hES
    have d2 : Disjoint (C ∪ E) (Qs (jE E)) := by
      rw [disjoint_union_left]
      exact ⟨hCQ.mono_right (hQsQ _), (hSQ.mono_left hES).mono_right (hQsQ _)⟩
    simp only [mk]
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hQsc]
  have hinj : Set.InjOn mk 𝓔 := by
    intro E1 h1 E2 h2 heq
    have key : ∀ E ∈ 𝓔, mk E ∩ S = E := by
      intro E hE
      have hES := h𝓔 E hE
      ext z
      simp only [mk, mem_inter, mem_union]
      constructor
      · rintro ⟨(⟨hzC | hzE⟩ | hzQ), hzS⟩
        · exact absurd hzS (disjoint_left.1 hCS hzC)
        · exact hzE
        · exact absurd (hQsQ _ hzQ) (disjoint_left.1 hSQ hzS)
      · intro hz; exact ⟨Or.inl (Or.inr hz), hES hz⟩
    rw [← key E1 h1, ← key E2 h2]
    have heq' : mk E1 = mk E2 := heq
    rw [heq']
  refine ⟨𝓔.image mk, card_image_of_injOn hinj, ?_⟩
  intro B hB
  obtain ⟨E, hE, rfl⟩ := mem_image.1 hB
  have hES := h𝓔 E hE
  refine ⟨fun z hz => by simp [mk, hz], ?_, ?_, E, hE, ?_⟩
  · intro z hz
    simp only [mk, mem_union] at hz
    rcases hz with (hz | hz) | hz
    · exact hCY hz
    · exact hSY (hES hz)
    · exact hQY (hQsQ _ hz)
  · rw [hmk_card E hE]; simp only [jE]; omega
  · rw [hmk_card E hE]; have := hQs3 (jE E); omega

lemma card_small_subsets (S : Finset X) (M : ℕ) (hS : S.card = 2 * M + 1) :
    (S.powerset.filter (fun E => E.card ≤ M)).card = 4 ^ M := by
  have h : S.powerset.filter (fun E => E.card ≤ M) =
      (range (M + 1)).biUnion (fun i => S.powersetCard i) := by
    ext E
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨E.card, by omega, h1, rfl⟩
    · rintro ⟨i, hi, h1, rfl⟩; exact ⟨h1, by omega⟩
  rw [h, card_biUnion]
  · simp_rw [card_powersetCard, hS]; exact Nat.sum_range_choose_halfway M
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro E h1 h2
    exact hij ((mem_powersetCard.1 h1).2.symm.trans (mem_powersetCard.1 h2).2)

/-- extensions for case 1 -/
lemma ext_case1 (Y A : Finset X) (hA : A ⊆ Y) (M : ℕ) (h : 2 * M + 4 ≤ (Y \ A).card) :
    ∃ 𝓑 : Finset (Finset X), 4 ^ M ≤ 𝓑.card ∧ ∀ B ∈ 𝓑, A ⊆ B ∧ B ⊆ Y ∧ B.card % 4 = 1 ∧
      B.card ≤ A.card + M + 3 := by
  obtain ⟨Q, hQ, hQc⟩ := exists_subset_card_eq (s := Y \ A) (n := 3) (by omega)
  have h2 : 2 * M + 1 ≤ ((Y \ A) \ Q).card := by
    rw [card_sdiff_of_subset hQ]; omega
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq h2
  have hSY : S ⊆ Y := hS.trans (sdiff_subset.trans sdiff_subset)
  have hQY : Q ⊆ Y := hQ.trans sdiff_subset
  have hAS : Disjoint A S := by
    rw [disjoint_left]; intro z hz hzS
    exact (mem_sdiff.1 (mem_sdiff.1 (hS hzS)).1).2 hz
  have hAQ : Disjoint A Q := by
    rw [disjoint_left]; intro z hz hzQ; exact (mem_sdiff.1 (hQ hzQ)).2 hz
  have hSQ : Disjoint S Q := by
    rw [disjoint_left]; intro z hzS hzQ; exact (mem_sdiff.1 (hS hzS)).2 hzQ
  obtain ⟨𝓑, h𝓑c, h𝓑⟩ := exists_ext_family Y A S Q hA hSY hQY hAS hAQ hSQ hQc
    (S.powerset.filter (fun E => E.card ≤ M)) (fun E hE => mem_powerset.1 (mem_filter.1 hE).1) 1
  refine ⟨𝓑, by rw [h𝓑c, card_small_subsets S M hSc], fun B hB => ?_⟩
  obtain ⟨h1, h2, h3, E, hE, h4⟩ := h𝓑 B hB
  have := (mem_filter.1 hE).2
  exact ⟨h1, h2, h3, by omega⟩

/-- extensions for case 2 -/
lemma ext_case2 (Y C : Finset X) (hC : C ⊆ Y) (k : ℕ) (h : k + 3 ≤ (Y \ C).card) :
    ∃ 𝓑 : Finset (Finset X), 2 ^ k ≤ 𝓑.card ∧ ∀ B ∈ 𝓑, C ⊆ B ∧ B ⊆ Y ∧ B.card % 4 = 3 := by
  obtain ⟨Q, hQ, hQc⟩ := exists_subset_card_eq (s := Y \ C) (n := 3) (by omega)
  have h2 : k ≤ ((Y \ C) \ Q).card := by
    rw [card_sdiff_of_subset hQ]; omega
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq h2
  have hSY : S ⊆ Y := hS.trans (sdiff_subset.trans sdiff_subset)
  have hQY : Q ⊆ Y := hQ.trans sdiff_subset
  have hAS : Disjoint C S := by
    rw [disjoint_left]; intro z hz hzS
    exact (mem_sdiff.1 (mem_sdiff.1 (hS hzS)).1).2 hz
  have hAQ : Disjoint C Q := by
    rw [disjoint_left]; intro z hz hzQ; exact (mem_sdiff.1 (hQ hzQ)).2 hz
  have hSQ : Disjoint S Q := by
    rw [disjoint_left]; intro z hzS hzQ; exact (mem_sdiff.1 (hS hzS)).2 hzQ
  obtain ⟨𝓑, h𝓑c, h𝓑⟩ := exists_ext_family Y C S Q hC hSY hQY hAS hAQ hSQ hQc
    S.powerset (fun E hE => mem_powerset.1 hE) 3
  refine ⟨𝓑, by rw [h𝓑c, card_powerset, hSc], fun B hB => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := h𝓑 B hB
  exact ⟨h1, h2, h3⟩

end EH

/-! The colouring and its deterministic properties. -/

namespace EH
open Finset Module

noncomputable section
open Classical

variable {X : Type*} [Fintype X] [LinearOrder X]
variable {F G : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
  [Field G] [Fintype G] [Algebra (ZMod 2) G]

lemma two_eq_zero_of_alg (K : Type*) [Field K] [Algebra (ZMod 2) K] : (2 : K) = 0 := by
  rw [show (2 : K) = 1 + 1 by norm_num, ← map_one (algebraMap (ZMod 2) K), ← map_add,
    show (1 + 1 : ZMod 2) = 0 from rfl, map_zero]

lemma eq_of_add_eq_zero' {K : Type*} [Field K] [Algebra (ZMod 2) K] {u v : K}
    (h : u + v = 0) : u = v := by
  have h2 : v + v = 0 := by rw [← two_mul, two_eq_zero_of_alg K, zero_mul]
  calc u = u + v + v := by rw [add_assoc, h2, add_zero]
    _ = v := by rw [h, zero_add]

section defs
variable (ℓ : X → X → F × F) (ι : X → F → X → G × G)

def Uo (x : X) : (X → ZMod 2) →ₗ[ZMod 2] F := lab (fun z => (ℓ x z).1)
def Vo (x : X) : (X → ZMod 2) →ₗ[ZMod 2] F := lab (fun z => (ℓ x z).2)
def Ui (x : X) (a : F) : (X → ZMod 2) →ₗ[ZMod 2] G := lab (fun z => (ι x a z).1)
def Vi (x : X) (a : F) : (X → ZMod 2) →ₗ[ZMod 2] G := lab (fun z => (ι x a z).2)

/-- outer kernel on `B` -/
def Wsub (x : X) (B : Finset X) : Submodule (ZMod 2) (X → ZMod 2) :=
  supported B ⊓ LinearMap.ker (lab (ℓ x))

def good (τ : ℕ) (x : X) (B : Finset X) : Prop := Nat.card (Wsub ℓ x B) ≤ 2 ^ τ

def c0 : F × G := (0, 0)

def evenColor (x : X) (B : Finset X) : F × G :=
  if Vo ℓ x (ind B) ≠ 0 then
    if Vi ι x (Uo ℓ x (ind B) / Vo ℓ x (ind B)) (ind B) ≠ 0 then
      (Uo ℓ x (ind B) / Vo ℓ x (ind B),
        Ui ι x (Uo ℓ x (ind B) / Vo ℓ x (ind B)) (ind B) /
          Vi ι x (Uo ℓ x (ind B) / Vo ℓ x (ind B)) (ind B))
    else c0
  else c0

/-- `(u, v) ↦ u + b v` -/
def piB (b : G) : G × G →ₗ[ZMod 2] G where
  toFun p := p.1 + b * p.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c p := by simp [smul_add]

/-- group `a` is in the first list, as a property of the inner table `t` of group `a` -/
def g1 (x : X) (B : Finset X) (a : F) (t : X → G × G) : Prop :=
  ∃ w ∈ supported B, w ≠ 0 ∧ Uo ℓ x w + a * Vo ℓ x w = 0 ∧ lab t w = 0

/-- the predicate `P2` for an inner table `t` and a colour `b` -/
def p2 (x : X) (B : Finset X) (b : G) (t : X → G × G) : Prop :=
  ∃ w : Fin 5 → (X → ZMod 2), LinearIndependent (ZMod 2) w ∧
    (∀ j, w j ∈ Wsub ℓ x B ∧ piB b (lab t (w j)) = 0) ∧ ∃ j, (lab t (w j)).2 ≠ 0

def g2 (x : X) (B : Finset X) (t : X → G × G) : Prop := ∃ b, p2 ℓ x B b t

def grp1 (x : X) (B : Finset X) : Finset F := univ.filter (fun a => g1 ℓ x B a (ι x a))
def grp2 (x : X) (B : Finset X) : Finset F := univ.filter (fun a => g2 ℓ x B (ι x a))

variable (τ cap h : ℕ)

def L1 (x : X) (B : Finset X) : Finset (F × G) :=
  if good ℓ τ x B ∧ B.card ≤ cap then grp1 ℓ ι x B ×ˢ univ else ∅

def L2 (x : X) (B : Finset X) : Finset (F × G) :=
  if good ℓ τ x B ∧ B.card ≤ h then univ.filter (fun c => p2 ℓ x B c.2 (ι x c.1)) else ∅

def list (x : X) (B : Finset X) : Finset (F × G) :=
  if B.card % 4 = 1 then L1 ℓ ι τ cap x B else if B.card % 4 = 3 then L2 ℓ ι τ h x B else ∅

def list' (p : X × Finset X) : Finset (F × G) :=
  if (list ℓ ι τ cap h p.1 p.2).Nonempty then list ℓ ι τ cap h p.1 p.2 else {c0}

/-- the colouring -/
def fcol (σ : X × Finset X → F × G) (S : Finset X) : F × G :=
  if hS : S.Nonempty then
    (if Even (S.erase (S.min' hS)).card then evenColor ℓ ι (S.min' hS) (S.erase (S.min' hS))
      else σ (S.min' hS, S.erase (S.min' hS)))
  else c0

/-- the subspace `K` of Lemma D -/
def Ksub (x : X) (Y : Finset X) (a : F) (b : G) : Submodule (ZMod 2) (X → ZMod 2) :=
  supported Y ⊓ LinearMap.ker
    (lab (fun z => ((1 : ZMod 2), (ℓ x z).1 + a * (ℓ x z).2, (ι x a z).1 + b * (ι x a z).2)))

end defs

section lemmas
omit [LinearOrder X]

lemma lab_lin_comb {K : Type*} [Field K] [Algebra (ZMod 2) K] (t1 t2 : X → K) (a : K)
    (w : X → ZMod 2) :
    lab (fun z => t1 z + a * t2 z) w = lab t1 w + a * lab t2 w := by
  simp only [lab_apply, smul_add, sum_add_distrib, mul_sum, mul_smul_comm]

lemma lab_fst {β γ : Type*} [AddCommGroup β] [Module (ZMod 2) β] [AddCommGroup γ]
    [Module (ZMod 2) γ] (t : X → β × γ) (w : X → ZMod 2) :
    (lab t w).1 = lab (fun z => (t z).1) w := by
  simp only [lab_apply, Prod.fst_sum, Prod.smul_fst]

lemma lab_snd {β γ : Type*} [AddCommGroup β] [Module (ZMod 2) β] [AddCommGroup γ]
    [Module (ZMod 2) γ] (t : X → β × γ) (w : X → ZMod 2) :
    (lab t w).2 = lab (fun z => (t z).2) w := by
  simp only [lab_apply, Prod.snd_sum, Prod.smul_snd]

end lemmas

section lemmas
variable (ℓ : X → X → F × F) (ι : X → F → X → G × G)

omit [LinearOrder X] [Fintype F] in
lemma lab_eq_zero_iff (x : X) (w : X → ZMod 2) :
    lab (ℓ x) w = 0 ↔ Uo ℓ x w = 0 ∧ Vo ℓ x w = 0 := by
  rw [Prod.ext_iff, lab_fst, lab_snd]; rfl

omit [LinearOrder X] [Fintype F] in
lemma mem_Wsub {x : X} {B : Finset X} {w : X → ZMod 2} :
    w ∈ Wsub ℓ x B ↔ w ∈ supported B ∧ Uo ℓ x w = 0 ∧ Vo ℓ x w = 0 := by
  simp only [Wsub, Submodule.mem_inf, LinearMap.mem_ker, lab_eq_zero_iff]

omit [Fintype F] in
lemma Wsub_mono {x : X} {B C : Finset X} (hBC : B ⊆ C) : Wsub ℓ x B ≤ Wsub ℓ x C :=
  inf_le_inf_right _ (supported_mono hBC)

omit [Fintype F] in
lemma good_mono {τ : ℕ} {x : X} {B C : Finset X} (hBC : B ⊆ C) (hC : good ℓ τ x C) :
    good ℓ τ x B :=
  le_trans (natCard_mono (Wsub_mono ℓ hBC)) hC

omit [LinearOrder X] [Fintype F] [Fintype G] in
lemma mem_Ksub {x : X} {Y : Finset X} {a : F} {b : G} {w : X → ZMod 2} :
    w ∈ Ksub ℓ ι x Y a b ↔ w ∈ supported Y ∧ ∑ z, w z = 0 ∧
      Uo ℓ x w + a * Vo ℓ x w = 0 ∧ Ui ι x a w + b * Vi ι x a w = 0 := by
  simp only [Ksub, Submodule.mem_inf, LinearMap.mem_ker, Prod.ext_iff, lab_fst, lab_snd,
    Prod.fst_zero, Prod.snd_zero]
  have e1 : lab (fun z => (1 : ZMod 2)) w = ∑ z, w z := by simp [lab_apply]
  rw [e1, lab_lin_comb, lab_lin_comb]
  rfl

lemma card_Ksub (x : X) (Y : Finset X) (a : F) (b : G) :
    2 ^ Y.card ≤ Nat.card (Ksub ℓ ι x Y a b) * (2 * Fintype.card F * Fintype.card G) := by
  have h := natCard_inf_ker (T := ZMod 2 × F × G) (supported Y)
    (lab (fun z => ((1 : ZMod 2), (ℓ x z).1 + a * (ℓ x z).2, (ι x a z).1 + b * (ι x a z).2)))
  rw [natCard_supported] at h
  have hc : Nat.card (ZMod 2 × F × G) = 2 * Fintype.card F * Fintype.card G := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, ZMod.card, mul_assoc]
  rw [hc] at h
  exact h

omit [Fintype F] [Fintype G] in
/-- base coverage: case (i) of the trichotomy gives the colour on `{x} ∪ supp w`. -/
lemma base_cover (σ : X × Finset X → F × G) {x : X} {Y : Finset X} (hY : ∀ z ∈ Y, x < z)
    {a : F} {b : G} {w : X → ZMod 2} (hw : w ∈ Ksub ℓ ι x Y a b)
    (hVo : Vo ℓ x w ≠ 0) (hVi : Vi ι x a w ≠ 0) :
    fcol ℓ ι σ (insert x (supp w)) = (a, b) := by
  rw [mem_Ksub] at hw
  obtain ⟨hsY, hsum, hout, hin⟩ := hw
  have hsuppY : supp w ⊆ Y := mem_supported.1 hsY
  have hx : x ∉ supp w := fun hx => lt_irrefl x (hY x (hsuppY hx))
  have hne : (insert x (supp w)).Nonempty := insert_nonempty _ _
  have hmin : (insert x (supp w)).min' hne = x := by
    apply le_antisymm
    · exact min'_le _ _ (mem_insert_self _ _)
    · refine le_min' _ _ _ fun z hz => ?_
      rcases mem_insert.1 hz with rfl | hz
      · exact le_rfl
      · exact (hY z (hsuppY hz)).le
  have herase : (insert x (supp w)).erase x = supp w := erase_insert hx
  have heven : Even (supp w).card := by
    rw [← ZMod.natCast_eq_zero_iff_even, ← sum_eq_card_supp]; exact hsum
  have ha : Uo ℓ x w / Vo ℓ x w = a := by
    rw [div_eq_iff hVo]; exact eq_of_add_eq_zero' hout
  have hb : Ui ι x a w / Vi ι x a w = b := by
    rw [div_eq_iff hVi]; exact eq_of_add_eq_zero' hin
  unfold fcol
  rw [dite_eq_left hne, hmin, herase, ite_eq_left heven]
  unfold evenColor
  rw [ind_supp, ite_eq_left hVo, ha, ite_eq_left hVi, hb]

/-- an odd trial set hit by `σ` gives the colour -/
lemma trial_cover (σ : X × Finset X → F × G) {τ cap h : ℕ} {x : X} {B : Finset X}
    (hB : ∀ z ∈ B, x < z) {c : F × G} (hc : c ∈ list ℓ ι τ cap h x B) (hσ : σ (x, B) = c) :
    fcol ℓ ι σ (insert x B) = c := by
  have hx : x ∉ B := fun hx => lt_irrefl x (hB x hx)
  have hne : (insert x B).Nonempty := insert_nonempty _ _
  have hmin : (insert x B).min' hne = x := by
    apply le_antisymm
    · exact min'_le _ _ (mem_insert_self _ _)
    · refine le_min' _ _ _ fun z hz => ?_
      rcases mem_insert.1 hz with rfl | hz
      · exact le_rfl
      · exact (hB z hz).le
  have herase : (insert x B).erase x = B := erase_insert hx
  have hodd : ¬ Even B.card := by
    intro he
    have h2 : B.card % 2 = 0 := Nat.even_iff.1 he
    unfold list at hc
    split_ifs at hc with h1 h3
    · omega
    · omega
    · simp at hc
  unfold fcol
  rw [dite_eq_left hne, hmin, herase, ite_eq_right hodd, hσ]

omit [Fintype F] in
/-- number of colours of `L2` in one group -/
lemma card_p2_le (x : X) (B : Finset X) (t : X → G × G) :
    (univ.filter (fun b : G => p2 ℓ x B b t)).card ≤ Nat.card (Wsub ℓ x B) := by
  have key : ∀ b ∈ univ.filter (fun b : G => p2 ℓ x B b t), ∃ v : X → ZMod 2,
      v ∈ Wsub ℓ x B ∧ (lab t v).2 ≠ 0 ∧ b = (lab t v).1 / (lab t v).2 := by
    intro b hb
    obtain ⟨w, -, hw, j, hj⟩ := (mem_filter.1 hb).2
    refine ⟨w j, (hw j).1, hj, ?_⟩
    rw [eq_div_iff hj]
    have := (hw j).2
    simp only [piB, LinearMap.coe_mk, AddHom.coe_mk] at this
    exact (eq_of_add_eq_zero' this).symm
  choose! v hv using key
  rw [natCard_eq_filter]
  refine card_le_card_of_injOn v (fun b hb => ?_) (fun b1 h1 b2 h2 heq => ?_)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]; exact (hv b hb).1
  · rw [(hv b1 h1).2.2, (hv b2 h2).2.2, heq]

lemma card_L2_le {τ h : ℕ} (x : X) (B : Finset X) :
    (L2 ℓ ι τ h x B).card ≤ (grp2 ℓ ι x B).card * 2 ^ τ := by
  unfold L2
  split_ifs with hg
  · have hsub : univ.filter (fun c : F × G => p2 ℓ x B c.2 (ι x c.1)) ⊆
        (grp2 ℓ ι x B).biUnion (fun a => (univ.filter (fun b : G => p2 ℓ x B b (ι x a))).map
          ⟨fun b => (a, b), fun b1 b2 h => (Prod.mk.inj h).2⟩) := by
      intro c hc
      have hc' := (mem_filter.1 hc).2
      refine mem_biUnion.2 ⟨c.1, ?_, ?_⟩
      · simp only [grp2, mem_filter, mem_univ, true_and]; exact ⟨c.2, hc'⟩
      · refine mem_map.2 ⟨c.2, by simpa using hc', rfl⟩
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ a ∈ grp2 ℓ ι x B, (univ.filter (fun b : G => p2 ℓ x B b (ι x a))).card := by
          refine card_biUnion_le.trans (le_of_eq ?_)
          simp only [card_map]
      _ ≤ ∑ a ∈ grp2 ℓ ι x B, 2 ^ τ :=
          sum_le_sum fun a _ => (card_p2_le ℓ x B (ι x a)).trans hg.1
      _ = _ := by rw [sum_const, smul_eq_mul]
  · simp

omit [LinearOrder X] in
lemma card_L1_le {τ cap : ℕ} (x : X) (B : Finset X) :
    (L1 ℓ ι τ cap x B).card ≤ (grp1 ℓ ι x B).card * Fintype.card G := by
  unfold L1
  split_ifs
  · rw [card_product, card_univ]
  · simp

end lemmas
end
end EH

/-! Repair (Lemma F) and coverage, given stage-1 tables. -/

namespace EH
open Finset Module

noncomputable section
open Classical

lemma prod_le_pow_of_sub {P : Type*} (T T' : Finset P) (hT' : T' ⊆ T) (f : P → ℝ)
    (hf0 : ∀ p ∈ T, 0 ≤ f p) (hf1 : ∀ p ∈ T, f p ≤ 1) (q : ℝ) (hq : ∀ p ∈ T', f p ≤ q)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) (hn : n ≤ T'.card) : ∏ p ∈ T, f p ≤ q ^ n := by
  rw [← prod_sdiff hT']
  have h1 : ∏ p ∈ T \ T', f p ≤ 1 :=
    prod_le_one₀ (fun p hp => hf0 p (mem_sdiff.1 hp).1) (fun p hp => hf1 p (mem_sdiff.1 hp).1)
  have h2 : ∏ p ∈ T', f p ≤ q ^ T'.card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun p hp => hf0 p (hT' hp)) hq
  have h3 : 0 ≤ ∏ p ∈ T', f p := prod_nonneg fun p hp => hf0 p (hT' hp)
  calc (∏ p ∈ T \ T', f p) * ∏ p ∈ T', f p ≤ 1 * ∏ p ∈ T', f p :=
        mul_le_mul_of_nonneg_right h1 h3
    _ = ∏ p ∈ T', f p := one_mul _
    _ ≤ q ^ T'.card := h2
    _ ≤ q ^ n := pow_le_pow_of_le_one hq0 hq1 hn

variable {X : Type*} [Fintype X] [LinearOrder X]
variable {F G : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
  [Field G] [Fintype G] [Algebra (ZMod 2) G]

omit [LinearOrder X] in
lemma list'_nonempty (ℓ : X → X → F × F) (ι : X → F → X → G × G) (τ cap h : ℕ)
    (p : X × Finset X) : (list' ℓ ι τ cap h p).Nonempty := by
  unfold list'; split_ifs with h1
  · exact h1
  · exact singleton_nonempty _

omit [LinearOrder X] in
lemma list'_eq (ℓ : X → X → F × F) (ι : X → F → X → G × G) (τ cap h : ℕ)
    {x : X} {B : Finset X} {c : F × G} (hc : c ∈ list ℓ ι τ cap h x B) :
    list' ℓ ι τ cap h (x, B) = list ℓ ι τ cap h x B := by
  unfold list'; rw [ite_eq_left ⟨c, hc⟩]

lemma factor_bounds {n : ℕ} (hn : 1 ≤ n) : 0 ≤ 1 - 1 / (n : ℝ) ∧ 1 - 1 / (n : ℝ) ≤ 1 := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · rw [sub_nonneg, div_le_one (by linarith)]; exact this
  · have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith

lemma factor_bounds' {Λ : ℝ} (hΛ : 1 ≤ Λ) : 0 ≤ 1 - 1 / Λ ∧ 1 - 1 / Λ ≤ 1 := by
  have : 0 ≤ 1 / Λ := by positivity
  constructor
  · rw [sub_nonneg, div_le_one (by linarith)]; exact hΛ
  · linarith

lemma factor_le {n : ℕ} {Λ : ℝ} (hn : 1 ≤ n) (hΛ : (n : ℝ) ≤ Λ) :
    1 - 1 / (n : ℝ) ≤ 1 - 1 / Λ := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : 1 / Λ ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le (by linarith) hΛ
  linarith

/-- Coverage from stage-1 tables (Lemmas D, E, F). -/
theorem cover_of_tables [Nonempty X] (ℓ : X → X → F × F) (ι : X → F → X → G × G)
    (m r τ cap h J R M k2 : ℕ) (hF : Fintype.card F = 2 ^ m) (hG : Fintype.card G = 2 ^ r)
    (_hJh : J ≤ h) (hK : m + r + 7 ≤ h - J) (hc1 : 16 * h + 31 * (M + 3) ≤ 31 * cap)
    (hc2 : 31 * (2 * M + 4) ≤ 15 * (h - J)) (hc3 : 63 * (k2 + 3) ≤ h - J) (hR : 1 ≤ R)
    (hbr : ∀ Y0 ∈ powersetCard h (univ : Finset X), ∃ x ∈ Y0,
      h - J ≤ (Y0.filter (fun z => x < z)).card ∧ good ℓ τ x (Y0.filter (fun z => x < z)))
    (hg1 : ∀ x B, good ℓ τ x B → B.card ≤ cap → (grp1 ℓ ι x B).card < R)
    (hg2 : ∀ x B, good ℓ τ x B → B.card ≤ h → (grp2 ℓ ι x B).card < R)
    (hρ : ((Fintype.card X) ^ h * (Fintype.card F * Fintype.card G) : ℝ) *
      max ((1 - 1 / ((R : ℝ) * 2 ^ r)) ^ (4 ^ M)) ((1 - 1 / ((R : ℝ) * 2 ^ τ)) ^ (2 ^ k2)) < 1) :
    ∃ σ : X × Finset X → F × G, ∀ Y : Finset X, h ≤ Y.card → ∀ c : F × G,
      ∃ A ⊆ Y, fcol ℓ ι σ A = c := by
  choose! br hbrY hbrJ hbrg using hbr
  set ρ := max ((1 - 1 / ((R : ℝ) * 2 ^ r)) ^ (4 ^ M)) ((1 - 1 / ((R : ℝ) * 2 ^ τ)) ^ (2 ^ k2))
  let Yp : Finset X → Finset X := fun Y0 => Y0.filter (fun z => br Y0 < z)
  let base : Finset X × (F × G) → Prop := fun q =>
    ∃ w ∈ Ksub ℓ ι (br q.1) (Yp q.1) q.2.1 q.2.2, Vo ℓ (br q.1) w ≠ 0 ∧ Vi ι (br q.1) q.2.1 w ≠ 0
  let req := ((powersetCard h (univ : Finset X)) ×ˢ (univ : Finset (F × G))).filter
    (fun q => ¬ base q)
  let Tr : Finset X × (F × G) → Finset (X × Finset X) := fun q =>
    ((Yp q.1).powerset.filter (fun B => q.2 ∈ list ℓ ι τ cap h (br q.1) B)).image
      (fun B => (br q.1, B))
  have hΛ1 : (1 : ℝ) ≤ (R : ℝ) * 2 ^ r := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    nlinarith
  have hΛ2 : (1 : ℝ) ≤ (R : ℝ) * 2 ^ τ := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have : (1 : ℝ) ≤ 2 ^ τ := one_le_pow₀ (by norm_num)
    nlinarith
  -- main bound for one request
  have hbound : ∀ q ∈ req, ∏ p ∈ Tr q, (1 - 1 / ((list' ℓ ι τ cap h p).card : ℝ)) ≤ ρ := by
    intro q hq
    obtain ⟨⟨Y0, c⟩, rfl⟩ : ∃ q', q' = q := ⟨q, rfl⟩
    obtain ⟨a, b⟩ := c
    simp only [req, mem_filter, mem_product, mem_univ, and_true] at hq
    obtain ⟨hY0, hnb⟩ := hq
    have hY0c : Y0.card = h := (mem_powersetCard.1 hY0).2
    set x := br Y0
    set Y' := Yp Y0
    have hY'Y0 : Y' ⊆ Y0 := filter_subset _ _
    have hY'gt : ∀ z ∈ Y', x < z := fun z hz => (mem_filter.1 hz).2
    have hu1 : h - J ≤ Y'.card := hbrJ Y0 hY0
    have hu2 : Y'.card ≤ h := hY0c ▸ card_le_card hY'Y0
    have hgood : good ℓ τ x Y' := hbrg Y0 hY0
    set K := Ksub ℓ ι x Y' a b
    have hKY : K ≤ supported Y' := inf_le_left
    have h64 : 64 ≤ Nat.card K := by
      have h1 := card_Ksub ℓ ι x Y' a b
      rw [hF, hG] at h1
      have h2 : 2 ^ (m + r + 7) ≤ 2 ^ Y'.card := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (m + r + 7) = 64 * (2 * 2 ^ m * 2 ^ r) := by ring
      have h4 : 0 < 2 * 2 ^ m * 2 ^ r := by positivity
      have := le_trans (h3 ▸ h2) h1
      exact le_of_mul_le_mul_right this h4
    have hf0 : ∀ p ∈ Tr (Y0, (a, b)), 0 ≤ 1 - 1 / ((list' ℓ ι τ cap h p).card : ℝ) :=
      fun p _ => (factor_bounds (list'_nonempty ℓ ι τ cap h p).card_pos).1
    have hf1 : ∀ p ∈ Tr (Y0, (a, b)), 1 - 1 / ((list' ℓ ι τ cap h p).card : ℝ) ≤ 1 :=
      fun p _ => (factor_bounds (list'_nonempty ℓ ι τ cap h p).card_pos).2
    -- generic: a family of trials gives the bound
    have hfam : ∀ (𝓑 : Finset (Finset X)) (Λ : ℝ) (T0 : ℕ), 1 ≤ Λ → T0 ≤ 𝓑.card →
        (∀ B ∈ 𝓑, B ⊆ Y' ∧ (a, b) ∈ list ℓ ι τ cap h x B ∧
          ((list ℓ ι τ cap h x B).card : ℝ) ≤ Λ) →
        ∏ p ∈ Tr (Y0, (a, b)), (1 - 1 / ((list' ℓ ι τ cap h p).card : ℝ)) ≤ (1 - 1 / Λ) ^ T0 := by
      intro 𝓑 Λ T0 hΛ hT0 h𝓑
      have hinj : Set.InjOn (fun B : Finset X => (x, B)) 𝓑 := fun B1 _ B2 _ h => (Prod.mk.inj h).2
      refine prod_le_pow_of_sub _ (𝓑.image (fun B => (x, B))) ?_ _ hf0 hf1 _ ?_ ?_ ?_ T0
        (by rw [card_image_of_injOn hinj]; exact hT0)
      · intro p hp
        obtain ⟨B, hB, rfl⟩ := mem_image.1 hp
        refine mem_image.2 ⟨B, ?_, rfl⟩
        simp only [mem_filter, mem_powerset]
        exact ⟨(h𝓑 B hB).1, (h𝓑 B hB).2.1⟩
      · intro p hp
        obtain ⟨B, hB, rfl⟩ := mem_image.1 hp
        obtain ⟨-, hc, hcard⟩ := h𝓑 B hB
        rw [list'_eq ℓ ι τ cap h hc]
        exact factor_le (card_pos.2 ⟨_, hc⟩) hcard
      · have : 0 ≤ 1 / Λ := by positivity
        rw [sub_nonneg, div_le_one (by linarith)]; exact hΛ
      · have : 0 ≤ 1 / Λ := by positivity
        linarith
    rcases trichotomy K Y' hKY h64 (Vo ℓ x) (Vi ι x a) with h1 | h1 | h1
    · exact absurd h1 hnb
    · -- case 1
      obtain ⟨A, hAK, hA0, hViA, hAs⟩ := h1
      rw [mem_Ksub] at hAK
      obtain ⟨hAY, -, hAout, hAin⟩ := hAK
      have hAY' : supp A ⊆ Y' := mem_supported.1 hAY
      have hroom : 2 * M + 4 ≤ (Y' \ supp A).card := by
        rw [card_sdiff_of_subset hAY']; omega
      obtain ⟨𝓑, h𝓑c, h𝓑⟩ := ext_case1 Y' (supp A) hAY' M hroom
      have hb1 := hfam 𝓑 ((R : ℝ) * 2 ^ r) (4 ^ M) hΛ1 h𝓑c (by
        intro B hB
        obtain ⟨hAB, hBY, hB4, hBc⟩ := h𝓑 B hB
        have hgB : good ℓ τ x B := good_mono ℓ hBY hgood
        have hBcap : B.card ≤ cap := by omega
        have hlist : list ℓ ι τ cap h x B = L1 ℓ ι τ cap x B := by
          unfold list; rw [ite_eq_left hB4]
        have hL1 : L1 ℓ ι τ cap x B = grp1 ℓ ι x B ×ˢ univ := by
          unfold L1; rw [ite_eq_left ⟨hgB, hBcap⟩]
        refine ⟨hBY, ?_, ?_⟩
        · rw [hlist, hL1, mem_product]
          refine ⟨?_, mem_univ _⟩
          simp only [grp1, mem_filter, mem_univ, true_and]
          refine ⟨A, mem_supported.2 hAB, hA0, hAout, ?_⟩
          have hUi : Ui ι x a A = 0 := by
            rw [hViA, mul_zero, add_zero] at hAin; exact hAin
          rw [Prod.ext_iff, lab_fst, lab_snd]
          exact ⟨hUi, hViA⟩
        · rw [hlist]
          have := card_L1_le (τ := τ) (cap := cap) ℓ ι x B
          rw [hG] at this
          have h2 : (grp1 ℓ ι x B).card * 2 ^ r ≤ R * 2 ^ r :=
            Nat.mul_le_mul_right _ (hg1 x B hgB hBcap).le
          exact_mod_cast this.trans h2)
      exact hb1.trans (le_max_left _ _)
    · -- case 2
      obtain ⟨w, hind, hwK, ⟨j0, hj0⟩, C, hCY, hwC, hCs⟩ := h1
      have hroom : k2 + 3 ≤ (Y' \ C).card := by
        rw [card_sdiff_of_subset hCY]; omega
      obtain ⟨𝓑, h𝓑c, h𝓑⟩ := ext_case2 Y' C hCY k2 hroom
      have hb2 := hfam 𝓑 ((R : ℝ) * 2 ^ τ) (2 ^ k2) hΛ2 h𝓑c (by
        intro B hB
        obtain ⟨hCB, hBY, hB4⟩ := h𝓑 B hB
        have hgB : good ℓ τ x B := good_mono ℓ hBY hgood
        have hBh : B.card ≤ h := (card_le_card hBY).trans hu2
        have hlist : list ℓ ι τ cap h x B = L2 ℓ ι τ h x B := by
          unfold list; rw [ite_eq_right (by omega), ite_eq_left hB4]
        have hL2 : L2 ℓ ι τ h x B = univ.filter (fun c : F × G => p2 ℓ x B c.2 (ι x c.1)) := by
          unfold L2; rw [ite_eq_left ⟨hgB, hBh⟩]
        refine ⟨hBY, ?_, ?_⟩
        · rw [hlist, hL2, mem_filter]
          refine ⟨mem_univ _, w, hind, fun j => ⟨?_, ?_⟩, j0, ?_⟩
          · have := (hwK j).1
            rw [mem_Ksub] at this
            obtain ⟨-, -, hout, -⟩ := this
            rw [(hwK j).2, mul_zero, add_zero] at hout
            rw [mem_Wsub]
            exact ⟨mem_supported.2 ((hwC j).trans hCB), hout, (hwK j).2⟩
          · have := (hwK j).1
            rw [mem_Ksub] at this
            obtain ⟨-, -, -, hin⟩ := this
            simp only [piB, LinearMap.coe_mk, AddHom.coe_mk, lab_fst, lab_snd]
            exact hin
          · rw [lab_snd]; exact hj0
        · rw [hlist]
          have := card_L2_le (τ := τ) (h := h) ℓ ι x B
          have h2 : (grp2 ℓ ι x B).card * 2 ^ τ ≤ R * 2 ^ τ :=
            Nat.mul_le_mul_right _ (hg2 x B hgB hBh).le
          exact_mod_cast this.trans h2)
      exact hb2.trans (le_max_right _ _)
  -- the hitting lemma
  have hreq : ((req.card : ℝ)) * ρ < 1 := by
    have hρ0 : 0 ≤ ρ := le_trans (pow_nonneg (factor_bounds' hΛ1).1 _) (le_max_left _ _)
    have hc : (req.card : ℝ) ≤ (Fintype.card X) ^ h * (Fintype.card F * Fintype.card G) := by
      have h1 : req.card ≤ (powersetCard h (univ : Finset X)).card * Fintype.card (F × G) := by
        refine (card_filter_le _ _).trans ?_
        rw [card_product, card_univ]
      rw [card_powersetCard, card_univ, Fintype.card_prod] at h1
      have h2 : (Fintype.card X).choose h ≤ Fintype.card X ^ h := Nat.choose_le_pow _ _
      have h3 := Nat.mul_le_mul_right (Fintype.card F * Fintype.card G) h2
      exact_mod_cast h1.trans h3
    calc (req.card : ℝ) * ρ ≤ _ * ρ := mul_le_mul_of_nonneg_right hc hρ0
      _ < 1 := hρ
  obtain ⟨σ, -, hσ⟩ := exists_hitting (list' ℓ ι τ cap h) (list'_nonempty ℓ ι τ cap h) req Tr
    Prod.snd ρ (by
      intro q _ p hp
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hp
      have hc := (mem_filter.1 hB).2
      rw [list'_eq ℓ ι τ cap h hc]; exact hc) hbound hreq
  refine ⟨σ, fun Y hY c => ?_⟩
  obtain ⟨Y0, hY0Y, hY0c⟩ := exists_subset_card_eq hY
  have hY0 : Y0 ∈ powersetCard h (univ : Finset X) := mem_powersetCard.2 ⟨subset_univ _, hY0c⟩
  set x := br Y0
  have hxY0 : x ∈ Y0 := hbrY Y0 hY0
  have hY'gt : ∀ z ∈ Yp Y0, x < z := fun z hz => (mem_filter.1 hz).2
  have hY'Y0 : Yp Y0 ⊆ Y0 := filter_subset _ _
  by_cases hb : base (Y0, c)
  · obtain ⟨w, hwK, hVo, hVi⟩ := hb
    refine ⟨insert x (supp w), ?_, ?_⟩
    · have : supp w ⊆ Yp Y0 := mem_supported.1 (Submodule.mem_inf.1 hwK).1
      exact (insert_subset hxY0 (this.trans hY'Y0)).trans hY0Y
    · exact base_cover ℓ ι σ hY'gt hwK hVo hVi
  · have hq : (Y0, c) ∈ req := by
      simp only [req, mem_filter, mem_product, mem_univ, and_true]; exact ⟨hY0, hb⟩
    obtain ⟨p, hp, hσp⟩ := hσ (Y0, c) hq
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hp
    obtain ⟨hBY', hcB⟩ := mem_filter.1 hB
    have hBY' := mem_powerset.1 hBY'
    refine ⟨insert x B, (insert_subset hxY0 (hBY'.trans hY'Y0)).trans hY0Y, ?_⟩
    exact trial_cover ℓ ι σ (fun z hz => hY'gt z (hBY' hz)) hcB hσp

end
end EH

/-! Stage 1 (Lemma C): good label tables exist. -/

namespace EH
open Finset Module

noncomputable section
open Classical

variable {X : Type*} [Fintype X] [LinearOrder X]
variable {F G : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
  [Field G] [Fintype G] [Algebra (ZMod 2) G]

omit [LinearOrder X] in
lemma card_small_sets (h : ℕ) :
    (univ.filter (fun B : Finset X => B.card ≤ h)).card ≤ (Fintype.card X + 1) ^ h := by
  have e : univ.filter (fun B : Finset X => B.card ≤ h) =
      (range (h + 1)).biUnion (fun j => powersetCard j (univ : Finset X)) := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard,
      subset_univ]
    constructor
    · intro hB; exact ⟨B.card, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [e]
  refine card_biUnion_le.trans ?_
  rw [add_pow]
  refine sum_le_sum fun j hj => ?_
  rw [card_powersetCard, card_univ, one_pow, mul_one]
  have h1 : (Fintype.card X).choose j ≤ Fintype.card X ^ j := Nat.choose_le_pow _ _
  have h2 : 1 ≤ h.choose j := Nat.choose_pos (by simpa [Nat.lt_succ_iff] using hj)
  calc _ ≤ Fintype.card X ^ j := h1
    _ = Fintype.card X ^ j * 1 := (mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ h2

omit [Fintype X] in
lemma exists_prefix (h J : ℕ) (hJ : J ≤ h) (Y0 : Finset X) (hY0 : Y0.card = h) :
    ∃ P ⊆ Y0, P.card = J ∧ ∀ x ∈ P, ∀ z ∈ Y0 \ P, x < z := by
  let e := Y0.orderEmbOfFin hY0
  let P := (univ : Finset (Fin J)).map ((Fin.castLEEmb hJ).trans e.toEmbedding)
  refine ⟨P, ?_, by simp [P], ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    exact Y0.orderEmbOfFin_mem hY0 _
  · intro x hx z hz
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    obtain ⟨hzY, hzP⟩ := mem_sdiff.1 hz
    have : z ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hzY
    obtain ⟨k, rfl⟩ := this
    have hk : J ≤ k.val := by
      by_contra hk
      push Not at hk
      apply hzP
      refine mem_map.2 ⟨⟨k.val, hk⟩, mem_univ _, ?_⟩
      simp [e]
    show e (Fin.castLE hJ i) < e k
    apply e.strictMono
    show (Fin.castLE hJ i).val < k.val
    show i.val < k.val; omega

/-- Stage 1(a). -/
theorem exists_outer [Nonempty X] (m τ h J : ℕ) (hF : Fintype.card F = 2 ^ m) (hJh : J ≤ h)
    (hnum : ((Fintype.card X : ℝ) ^ h) *
      ((2 : ℝ) ^ (h * (τ + 1)) / ((2 : ℝ) ^ (2 * m * (τ + 1)))) ^ J < 1) :
    ∃ ℓ : X → X → F × F, ∀ Y0 ∈ powersetCard h (univ : Finset X), ∃ x ∈ Y0,
      h - J ≤ (Y0.filter (fun z => x < z)).card ∧ good ℓ τ x (Y0.filter (fun z => x < z)) := by
  have key : ∀ Y0 ∈ powersetCard h (univ : Finset X),
      ∃ P ⊆ Y0, P.card = J ∧ ∀ x ∈ P, ∀ z ∈ Y0 \ P, x < z :=
    fun Y0 hY0 => exists_prefix h J hJh Y0 (mem_powersetCard.1 hY0).2
  choose! P hPY hPc hPlt using key
  let BadTab : Finset X → Finset (X → F × F) := fun B =>
    univ.filter (fun t : X → F × F =>
      2 ^ τ < Nat.card (supported B ⊓ LinearMap.ker (lab t) : Submodule (ZMod 2) (X → ZMod 2)))
  let S : Finset X → X → Finset (X → F × F) := fun Y0 x =>
    if x ∈ P Y0 then BadTab (Y0.filter (fun z => x < z)) else univ
  let Bad := (powersetCard h (univ : Finset X)).biUnion (fun Y0 => Fintype.piFinset (S Y0))
  set q0 : ℝ := (2 : ℝ) ^ (h * (τ + 1)) / ((2 : ℝ) ^ (2 * m * (τ + 1)))
  have hq0 : 0 ≤ q0 := by positivity
  have hTab : (Fintype.card (X → F × F) : ℝ) =
      (Fintype.card (F × F) : ℝ) ^ Fintype.card X := by
    rw [Fintype.card_fun]; push_cast; rfl
  have hFF : (Fintype.card (F × F) : ℝ) = (2 : ℝ) ^ (2 * m) := by
    rw [Fintype.card_prod, hF]; push_cast; ring
  have hratio : ∀ B : Finset X, B.card ≤ h →
      ((BadTab B).card : ℝ) / (univ : Finset (X → F × F)).card ≤ q0 := by
    intro B hB
    have h1 := card_bad_table (β := F × F) B τ
    have h1c : (BadTab B).card * Fintype.card (F × F) ^ (τ + 1) ≤
        (2 ^ B.card) ^ (τ + 1) * Fintype.card (F × F) ^ Fintype.card X := by
      convert h1 using 3
    have h1' : ((BadTab B).card : ℝ) * (Fintype.card (F × F) : ℝ) ^ (τ + 1) ≤
        ((2 : ℝ) ^ B.card) ^ (τ + 1) * (Fintype.card (F × F) : ℝ) ^ Fintype.card X := by
      exact_mod_cast h1c
    have hpos : (0 : ℝ) < (Fintype.card (F × F) : ℝ) ^ Fintype.card X := by
      have : 0 < Fintype.card (F × F) := Fintype.card_pos; positivity
    rw [card_univ, Fintype.card_fun, Nat.cast_pow, div_le_iff₀ hpos]
    rw [hFF] at h1' hpos ⊢
    have h2 : ((2 : ℝ) ^ B.card) ^ (τ + 1) ≤ (2 : ℝ) ^ (h * (τ + 1)) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hB)
    have h3 : (0 : ℝ) < ((2 : ℝ) ^ (2 * m)) ^ (τ + 1) := by positivity
    have h4 : ((2 : ℝ) ^ (2 * m)) ^ (τ + 1) = (2 : ℝ) ^ (2 * m * (τ + 1)) := by rw [← pow_mul]
    simp only [q0]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← h4]
    calc ((BadTab B).card : ℝ) * ((2 : ℝ) ^ (2 * m)) ^ (τ + 1)
        ≤ ((2 : ℝ) ^ B.card) ^ (τ + 1) * ((2 : ℝ) ^ (2 * m)) ^ Fintype.card X := h1'
      _ ≤ (2 : ℝ) ^ (h * (τ + 1)) * ((2 : ℝ) ^ (2 * m)) ^ Fintype.card X := by gcongr
  have hBad : (Bad.card : ℝ) < (univ : Finset (X → X → F × F)).card := by
    have hΩ : (0 : ℝ) < (univ : Finset (X → X → F × F)).card := by
      have : 0 < (univ : Finset (X → X → F × F)).card := card_pos.2 univ_nonempty
      exact_mod_cast this
    have hY : ∀ Y0 ∈ powersetCard h (univ : Finset X),
        ((Fintype.piFinset (S Y0)).card : ℝ) ≤ (univ : Finset (X → X → F × F)).card * q0 ^ J := by
      intro Y0 hY0
      have hY0c := (mem_powersetCard.1 hY0).2
      rw [card_piFinset_ratio (S Y0) (fun _ => univ) (fun _ => univ_nonempty),
        Fintype.piFinset_univ]
      refine mul_le_mul_of_nonneg_left ?_ hΩ.le
      rw [← prod_subset (subset_univ (P Y0))]
      · rw [← hPc Y0 hY0, ← prod_const]
        refine prod_le_prod₀ (fun x _ => by positivity) fun x hx => ?_
        simp only [S, ite_eq_left hx]
        exact hratio _ ((card_le_card (filter_subset _ _)).trans hY0c.le)
      · intro x _ hx
        simp only [S, ite_eq_right hx]
        have : ((univ : Finset (X → F × F)).card : ℝ) ≠ 0 := by
          have : 0 < (univ : Finset (X → F × F)).card := card_pos.2 univ_nonempty
          positivity
        field_simp
    calc (Bad.card : ℝ) ≤ ∑ Y0 ∈ powersetCard h (univ : Finset X),
          ((Fintype.piFinset (S Y0)).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ Y0 ∈ powersetCard h (univ : Finset X),
          ((univ : Finset (X → X → F × F)).card * q0 ^ J : ℝ) := sum_le_sum hY
      _ = ((Fintype.card X).choose h : ℝ) * ((univ : Finset (X → X → F × F)).card * q0 ^ J) := by
          rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
      _ ≤ ((Fintype.card X : ℝ) ^ h) * ((univ : Finset (X → X → F × F)).card * q0 ^ J) := by
          gcongr
          exact_mod_cast Nat.choose_le_pow _ _
      _ = ((univ : Finset (X → X → F × F)).card : ℝ) * ((Fintype.card X : ℝ) ^ h * q0 ^ J) := by
          ring
      _ < ((univ : Finset (X → X → F × F)).card : ℝ) * 1 := by gcongr
      _ = _ := mul_one _
  have : ¬ (univ : Finset (X → X → F × F)) ⊆ Bad := fun hs => by
    have := card_le_card hs
    have : ((univ : Finset (X → X → F × F)).card : ℝ) ≤ Bad.card := by exact_mod_cast this
    linarith
  obtain ⟨ℓ, -, hℓ⟩ := not_subset.1 this
  refine ⟨ℓ, fun Y0 hY0 => ?_⟩
  have : ℓ ∉ Fintype.piFinset (S Y0) := fun h' => hℓ (mem_biUnion.2 ⟨Y0, hY0, h'⟩)
  rw [Fintype.mem_piFinset] at this
  push Not at this
  obtain ⟨x, hx⟩ := this
  have hxP : x ∈ P Y0 := by
    by_contra hxP; simp only [S, ite_eq_right hxP] at hx; exact hx (mem_univ _)
  simp only [S, ite_eq_left hxP, BadTab, mem_filter, mem_univ, true_and, not_lt] at hx
  refine ⟨x, hPY Y0 hY0 hxP, ?_, hx⟩
  have hsub : Y0 \ P Y0 ⊆ Y0.filter (fun z => x < z) := by
    intro z hz
    exact mem_filter.2 ⟨(mem_sdiff.1 hz).1, hPlt Y0 hY0 x hxP z hz⟩
  have := card_le_card hsub
  rw [card_sdiff_of_subset (hPY Y0 hY0), (mem_powersetCard.1 hY0).2, hPc Y0 hY0] at this
  exact this

end
end EH

/-! Stage 1(b): sparse lists. -/

namespace EH
open Finset Module

noncomputable section
open Classical

variable {X : Type*} [Fintype X] [LinearOrder X]
variable {F G : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
  [Field G] [Fintype G] [Algebra (ZMod 2) G]

omit [Fintype G] in
lemma piB_surj (b : G) : Function.Surjective (piB b) := fun y => ⟨(y, 0), by simp [piB]⟩

omit [Fintype F] in
/-- (i) one group of the first list -/
lemma card_g1_le (ℓ : X → X → F × F) (x : X) (B : Finset X) (a : F) :
    (univ.filter (fun t : X → G × G => g1 ℓ x B a t)).card * Fintype.card (G × G) ≤
      (univ.filter (fun w : X → ZMod 2 => w ∈ supported B ∧ w ≠ 0 ∧
        Uo ℓ x w + a * Vo ℓ x w = 0)).card * Fintype.card (X → G × G) := by
  set Sa := univ.filter (fun w : X → ZMod 2 => w ∈ supported B ∧ w ≠ 0 ∧
        Uo ℓ x w + a * Vo ℓ x w = 0)
  have hsub : univ.filter (fun t : X → G × G => g1 ℓ x B a t) ⊆
      Sa.biUnion (fun w => univ.filter (fun t : X → G × G => lab t w = 0)) := by
    intro t ht
    obtain ⟨w, hwB, hw0, hout, hlab⟩ := (mem_filter.1 ht).2
    exact mem_biUnion.2 ⟨w, by simp [Sa, hwB, hw0, hout], by simp [hlab]⟩
  have hone : ∀ w ∈ Sa, (univ.filter (fun t : X → G × G => lab t w = 0)).card *
      Fintype.card (G × G) = Fintype.card (X → G × G) := by
    intro w hw
    have hw0 : w ≠ 0 := (mem_filter.1 hw).2.2.1
    have := card_lab_kernel_one (X := X) (LinearMap.id : G × G →ₗ[ZMod 2] G × G)
      Function.surjective_id w hw0
    simp only [LinearMap.id_apply] at this
    rw [Fintype.card_fun]
    convert this using 3
  calc _ ≤ (Sa.biUnion (fun w => univ.filter (fun t : X → G × G => lab t w = 0))).card *
        Fintype.card (G × G) := Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (∑ w ∈ Sa, (univ.filter (fun t : X → G × G => lab t w = 0)).card) *
        Fintype.card (G × G) := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ w ∈ Sa, Fintype.card (X → G × G) := by rw [sum_mul]; exact sum_congr rfl hone
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- (ii) summing over groups -/
lemma sum_Sa_le (ℓ : X → X → F × F) (x : X) (B : Finset X) :
    ∑ a : F, (univ.filter (fun w : X → ZMod 2 => w ∈ supported B ∧ w ≠ 0 ∧
        Uo ℓ x w + a * Vo ℓ x w = 0)).card ≤
      2 ^ B.card + Fintype.card F * Nat.card (Wsub ℓ x B) := by
  simp only [card_filter]
  rw [sum_comm]
  set Sb := univ.filter (fun w : X → ZMod 2 => w ∈ supported B)
  set Wf := univ.filter (fun w : X → ZMod 2 => w ∈ Wsub ℓ x B)
  have hSb : Sb.card = 2 ^ B.card := by rw [← natCard_eq_filter, natCard_supported]
  have hWf : Wf.card = Nat.card (Wsub ℓ x B) := (natCard_eq_filter _).symm
  have hterm : ∀ w : X → ZMod 2, (∑ a : F, if w ∈ supported B ∧ w ≠ 0 ∧
      Uo ℓ x w + a * Vo ℓ x w = 0 then 1 else 0) ≤
      (if w ∈ Sb then 1 else 0) + Fintype.card F * (if w ∈ Wf then 1 else 0) := by
    intro w
    rw [← card_filter]
    by_cases hwW : w ∈ Wf
    · simp only [hwW, ite_true, mul_one]
      exact (card_le_univ _).trans (Nat.le_add_left _ _)
    · simp only [hwW, ite_false, mul_zero, add_zero]
      by_cases hwS : w ∈ Sb
      · simp only [hwS, ite_true]
        refine card_le_one.2 fun a1 h1 a2 h2 => ?_
        obtain ⟨-, -, e1⟩ := (mem_filter.1 h1).2
        obtain ⟨-, -, e2⟩ := (mem_filter.1 h2).2
        by_cases hV : Vo ℓ x w = 0
        · exfalso; apply hwW
          rw [hV, mul_zero, add_zero] at e1
          simp only [Wf, mem_filter, mem_univ, true_and, mem_Wsub]
          exact ⟨(mem_filter.1 hwS).2, e1, hV⟩
        · have : a1 * Vo ℓ x w = a2 * Vo ℓ x w := by
            rw [← eq_of_add_eq_zero' e1, ← eq_of_add_eq_zero' e2]
          exact mul_right_cancel₀ hV this
      · simp only [hwS, ite_false]
        rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        intro a _ ha
        exact hwS (by simp [Sb, ha.1])
  calc _ ≤ ∑ w : X → ZMod 2, ((if w ∈ Sb then 1 else 0) +
        Fintype.card F * (if w ∈ Wf then 1 else 0)) := sum_le_sum fun w _ => hterm w
    _ = Sb.card + Fintype.card F * Wf.card := by
        rw [sum_add_distrib, ← mul_sum, sum_boole, sum_boole]
        simp
    _ = _ := by rw [hSb, hWf]

omit [Fintype F] in
/-- (iii) one group of the second list -/
lemma card_g2_le (ℓ : X → X → F × F) (x : X) (B : Finset X) :
    (univ.filter (fun t : X → G × G => g2 ℓ x B t)).card * Fintype.card G ^ 5 ≤
      Fintype.card G * Nat.card (Wsub ℓ x B) ^ 5 * Fintype.card (X → G × G) := by
  set Wf := univ.filter (fun w : X → ZMod 2 => w ∈ Wsub ℓ x B)
  have hWf : Wf.card = Nat.card (Wsub ℓ x B) := (natCard_eq_filter _).symm
  set Tup := Fintype.piFinset (fun _ : Fin 5 => Wf)
  have hTup : Tup.card = Nat.card (Wsub ℓ x B) ^ 5 := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, hWf]
  let Ab : G → (Fin 5 → X → ZMod 2) → Finset (X → G × G) := fun b w =>
    if LinearIndependent (ZMod 2) w then
      univ.filter (fun t : X → G × G => ∀ j, piB b (lab t (w j)) = 0) else ∅
  have hsub : univ.filter (fun t : X → G × G => g2 ℓ x B t) ⊆
      (univ : Finset G).biUnion (fun b => Tup.biUnion (Ab b)) := by
    intro t ht
    obtain ⟨b, w, hind, hw, -⟩ := (mem_filter.1 ht).2
    refine mem_biUnion.2 ⟨b, mem_univ _, mem_biUnion.2 ⟨w, ?_, ?_⟩⟩
    · rw [Fintype.mem_piFinset]; intro j; simp [Wf, (hw j).1]
    · simp only [Ab, ite_eq_left hind, mem_filter, mem_univ, true_and]; exact fun j => (hw j).2
  have hAb : ∀ b w, (Ab b w).card * Fintype.card G ^ 5 ≤ Fintype.card (X → G × G) := by
    intro b w
    by_cases hind : LinearIndependent (ZMod 2) w
    · simp only [Ab, ite_eq_left hind]
      have := card_lab_kernel (X := X) (piB b) (piB_surj b) w hind
      rw [Fintype.card_fun]
      exact le_of_eq (by convert this using 3)
    · simp [Ab, ite_eq_right hind]
  calc _ ≤ ((univ : Finset G).biUnion (fun b => Tup.biUnion (Ab b))).card *
        Fintype.card G ^ 5 := Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (∑ b : G, ∑ w ∈ Tup, (Ab b w).card) * Fintype.card G ^ 5 := by
        refine Nat.mul_le_mul_right _ (card_biUnion_le.trans (sum_le_sum fun b _ => ?_))
        exact card_biUnion_le
    _ = ∑ b : G, ∑ w ∈ Tup, (Ab b w).card * Fintype.card G ^ 5 := by
        rw [sum_mul]; simp_rw [sum_mul]
    _ ≤ ∑ b : G, ∑ w ∈ Tup, Fintype.card (X → G × G) :=
        sum_le_sum fun b _ => sum_le_sum fun w _ => hAb b w
    _ = _ := by rw [sum_const, sum_const, card_univ, hTup, smul_eq_mul, smul_eq_mul]; ring

lemma card_piFinset_single {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    [Nonempty β] (x : ι) (E : Finset β) :
    ((Fintype.piFinset (fun x' => if x' = x then E else univ)).card : ℝ) =
      (Fintype.card (ι → β) : ℝ) * ((E.card : ℝ) / Fintype.card β) := by
  rw [card_piFinset_ratio _ (fun _ => univ) (fun _ => univ_nonempty), Fintype.piFinset_univ,
    card_univ]
  congr 1
  have : ∀ x', (((if x' = x then E else univ : Finset β)).card : ℝ) / (univ : Finset β).card =
      if x' = x then (E.card : ℝ) / Fintype.card β else 1 := by
    intro x'
    split_ifs
    · rw [card_univ]
    · rw [card_univ]
      have : (Fintype.card β : ℝ) ≠ 0 := by
        have : 0 < Fintype.card β := Fintype.card_pos; positivity
      field_simp
  simp_rw [this]
  rw [prod_ite_eq' univ x, ite_eq_left (mem_univ _)]

/-- Stage 1(b). -/
theorem exists_inner (ℓ : X → X → F × F) (m r τ cap h R : ℕ) (hF : Fintype.card F = 2 ^ m)
    (hG : Fintype.card G = 2 ^ r) (hcap : cap ≤ h)
    (hnum : (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) + 1) ^ h *
      ((((2 : ℝ) ^ cap + 2 ^ m * 2 ^ τ) / ((2 : ℝ) ^ r) ^ 2) ^ R +
       ((2 : ℝ) ^ m * ((2 : ℝ) ^ r * ((2 : ℝ) ^ τ) ^ 5 / ((2 : ℝ) ^ r) ^ 5)) ^ R) < 1) :
    ∃ ι : X → F → X → G × G,
      (∀ x B, good ℓ τ x B → B.card ≤ cap → (grp1 ℓ ι x B).card < R) ∧
      (∀ x B, good ℓ τ x B → B.card ≤ h → (grp2 ℓ ι x B).card < R) := by
  set μ1 : ℝ := ((2 : ℝ) ^ cap + 2 ^ m * 2 ^ τ) / ((2 : ℝ) ^ r) ^ 2
  set μ2 : ℝ := (2 : ℝ) ^ m * ((2 : ℝ) ^ r * ((2 : ℝ) ^ τ) ^ 5 / ((2 : ℝ) ^ r) ^ 5)
  have hμ1 : 0 ≤ μ1 := by positivity
  have hμ2 : 0 ≤ μ2 := by positivity
  have hTabpos : (0 : ℝ) < Fintype.card (X → G × G) := by
    have : 0 < Fintype.card (X → G × G) := Fintype.card_pos; exact_mod_cast this
  have hGG : (Fintype.card (G × G) : ℝ) = ((2 : ℝ) ^ r) ^ 2 := by
    rw [Fintype.card_prod, hG]; push_cast; ring
  have hGr : (Fintype.card G : ℝ) = (2 : ℝ) ^ r := by rw [hG]; push_cast; ring
  have hFm : (Fintype.card F : ℝ) = (2 : ℝ) ^ m := by rw [hF]; push_cast; ring
  -- group sums
  have hsum1 : ∀ x B, good ℓ τ x B → B.card ≤ cap →
      ∑ a : F, ((univ.filter (fun t : X → G × G => g1 ℓ x B a t)).card : ℝ) /
        Fintype.card (X → G × G) ≤ μ1 := by
    intro x B hg hB
    have h1 : ∀ a : F, ((univ.filter (fun t : X → G × G => g1 ℓ x B a t)).card : ℝ) /
        Fintype.card (X → G × G) ≤
        ((univ.filter (fun w : X → ZMod 2 => w ∈ supported B ∧ w ≠ 0 ∧
          Uo ℓ x w + a * Vo ℓ x w = 0)).card : ℝ) / ((2 : ℝ) ^ r) ^ 2 := by
      intro a
      have := card_g1_le (G := G) ℓ x B a
      have h' : ((univ.filter (fun t : X → G × G => g1 ℓ x B a t)).card : ℝ) *
          Fintype.card (G × G) ≤ ((univ.filter (fun w : X → ZMod 2 => w ∈ supported B ∧ w ≠ 0 ∧
          Uo ℓ x w + a * Vo ℓ x w = 0)).card : ℝ) * Fintype.card (X → G × G) := by
        exact_mod_cast this
      rw [hGG] at h'
      rw [div_le_div_iff₀ hTabpos (by positivity)]
      linarith
    have h2 := sum_Sa_le ℓ x B
    have h2' : (∑ a : F, ((univ.filter (fun w : X → ZMod 2 => w ∈ supported B ∧ w ≠ 0 ∧
          Uo ℓ x w + a * Vo ℓ x w = 0)).card : ℝ)) ≤
        (2 : ℝ) ^ B.card + Fintype.card F * Nat.card (Wsub ℓ x B) := by exact_mod_cast h2
    have hW : (Nat.card (Wsub ℓ x B) : ℝ) ≤ 2 ^ τ := by exact_mod_cast hg
    have hBc : (2 : ℝ) ^ B.card ≤ 2 ^ cap := pow_le_pow_right₀ (by norm_num) hB
    calc _ ≤ ∑ a : F, ((univ.filter (fun w : X → ZMod 2 => w ∈ supported B ∧ w ≠ 0 ∧
          Uo ℓ x w + a * Vo ℓ x w = 0)).card : ℝ) / ((2 : ℝ) ^ r) ^ 2 := sum_le_sum fun a _ => h1 a
      _ = (∑ a : F, ((univ.filter (fun w : X → ZMod 2 => w ∈ supported B ∧ w ≠ 0 ∧
          Uo ℓ x w + a * Vo ℓ x w = 0)).card : ℝ)) / ((2 : ℝ) ^ r) ^ 2 := by rw [sum_div]
      _ ≤ _ := by
          simp only [μ1]
          gcongr
          rw [hFm] at h2'
          nlinarith
  have hsum2 : ∀ x B, good ℓ τ x B →
      ∑ a : F, ((univ.filter (fun t : X → G × G => g2 ℓ x B t)).card : ℝ) /
        Fintype.card (X → G × G) ≤ μ2 := by
    intro x B hg
    have := card_g2_le (G := G) ℓ x B
    have h' : ((univ.filter (fun t : X → G × G => g2 ℓ x B t)).card : ℝ) *
        (Fintype.card G : ℝ) ^ 5 ≤ (Fintype.card G : ℝ) * (Nat.card (Wsub ℓ x B) : ℝ) ^ 5 *
        Fintype.card (X → G × G) := by exact_mod_cast this
    have hW : (Nat.card (Wsub ℓ x B) : ℝ) ≤ 2 ^ τ := by exact_mod_cast hg
    have hW5 : (Nat.card (Wsub ℓ x B) : ℝ) ^ 5 ≤ ((2 : ℝ) ^ τ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hW 5
    rw [hGr] at h'
    have hone : ((univ.filter (fun t : X → G × G => g2 ℓ x B t)).card : ℝ) /
        Fintype.card (X → G × G) ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ τ) ^ 5 / ((2 : ℝ) ^ r) ^ 5 := by
      rw [div_le_div_iff₀ hTabpos (by positivity)]
      calc _ ≤ (2 : ℝ) ^ r * (Nat.card (Wsub ℓ x B) : ℝ) ^ 5 * Fintype.card (X → G × G) := h'
        _ ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ τ) ^ 5 * Fintype.card (X → G × G) := by gcongr
    calc _ ≤ ∑ a : F, (2 : ℝ) ^ r * ((2 : ℝ) ^ τ) ^ 5 / ((2 : ℝ) ^ r) ^ 5 :=
          sum_le_sum fun a _ => hone
      _ = μ2 := by rw [sum_const, card_univ, nsmul_eq_mul, hFm]
  -- bad sets
  let E1 : X → Finset X → Finset (F → X → G × G) := fun x B =>
    univ.filter (fun ω : F → X → G × G => R ≤ (univ.filter (fun a =>
      ω a ∈ univ.filter (fun t : X → G × G => g1 ℓ x B a t))).card)
  let E2 : X → Finset X → Finset (F → X → G × G) := fun x B =>
    univ.filter (fun ω : F → X → G × G => R ≤ (univ.filter (fun a =>
      ω a ∈ univ.filter (fun t : X → G × G => g2 ℓ x B t))).card)
  let Bad1 : X → Finset X → Finset (X → F → X → G × G) := fun x B =>
    Fintype.piFinset (fun x' => if x' = x then E1 x B else univ)
  let Bad2 : X → Finset X → Finset (X → F → X → G × G) := fun x B =>
    Fintype.piFinset (fun x' => if x' = x then E2 x B else univ)
  let Bs := univ.filter (fun B : Finset X => B.card ≤ h)
  let Bad := (univ : Finset X).biUnion (fun x => Bs.biUnion (fun B =>
    (if good ℓ τ x B ∧ B.card ≤ cap then Bad1 x B else ∅) ∪
    (if good ℓ τ x B then Bad2 x B else ∅)))
  set Ω := (univ : Finset (X → F → X → G × G))
  have hΩ : (Ω.card : ℝ) = Fintype.card (X → F → X → G × G) := by rw [card_univ]
  have hb1 : ∀ x B, good ℓ τ x B → B.card ≤ cap → ((Bad1 x B).card : ℝ) ≤ Ω.card * μ1 ^ R := by
    intro x B hg hB
    simp only [Bad1]
    rw [card_piFinset_single, hΩ]
    gcongr
    have h1 : ((E1 x B).card : ℝ) ≤ Fintype.card (F → X → G × G) *
        (∑ a : F, ((univ.filter (fun t : X → G × G => g1 ℓ x B a t)).card : ℝ) /
          Fintype.card (X → G × G)) ^ R :=
      card_many_le (fun a : F => univ.filter (fun t : X → G × G => g1 ℓ x B a t)) R
    have h2 := hsum1 x B hg hB
    have h3 : 0 ≤ ∑ a : F, ((univ.filter (fun t : X → G × G => g1 ℓ x B a t)).card : ℝ) /
          Fintype.card (X → G × G) := sum_nonneg fun a _ => by positivity
    have hpos : (0 : ℝ) < Fintype.card (F → X → G × G) := by
      have : 0 < Fintype.card (F → X → G × G) := Fintype.card_pos; exact_mod_cast this
    rw [div_le_iff₀ hpos]
    calc ((E1 x B).card : ℝ) ≤ _ := h1
      _ ≤ Fintype.card (F → X → G × G) * μ1 ^ R :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 R) hpos.le
      _ = _ := by ring
  have hb2 : ∀ x B, good ℓ τ x B → ((Bad2 x B).card : ℝ) ≤ Ω.card * μ2 ^ R := by
    intro x B hg
    simp only [Bad2]
    rw [card_piFinset_single, hΩ]
    gcongr
    have h1 : ((E2 x B).card : ℝ) ≤ Fintype.card (F → X → G × G) *
        (∑ a : F, ((univ.filter (fun t : X → G × G => g2 ℓ x B t)).card : ℝ) /
          Fintype.card (X → G × G)) ^ R :=
      card_many_le (fun _ : F => univ.filter (fun t : X → G × G => g2 ℓ x B t)) R
    have h2 := hsum2 x B hg
    have h3 : 0 ≤ ∑ a : F, ((univ.filter (fun t : X → G × G => g2 ℓ x B t)).card : ℝ) /
          Fintype.card (X → G × G) := sum_nonneg fun a _ => by positivity
    have hpos : (0 : ℝ) < Fintype.card (F → X → G × G) := by
      have : 0 < Fintype.card (F → X → G × G) := Fintype.card_pos; exact_mod_cast this
    rw [div_le_iff₀ hpos]
    calc ((E2 x B).card : ℝ) ≤ _ := h1
      _ ≤ Fintype.card (F → X → G × G) * μ2 ^ R :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 R) hpos.le
      _ = _ := by ring
  have hBadc : (Bad.card : ℝ) < Ω.card := by
    have hΩpos : (0 : ℝ) < Ω.card := by
      have : 0 < Ω.card := card_pos.2 univ_nonempty
      exact_mod_cast this
    have hxB : ∀ x B, (((if good ℓ τ x B ∧ B.card ≤ cap then Bad1 x B else ∅) ∪
        (if good ℓ τ x B then Bad2 x B else ∅)).card : ℝ) ≤ Ω.card * (μ1 ^ R + μ2 ^ R) := by
      intro x B
      refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
      push_cast
      rw [mul_add]
      refine add_le_add ?_ ?_
      · split_ifs with h1
        · exact hb1 x B h1.1 h1.2
        · simp; positivity
      · split_ifs with h1
        · exact hb2 x B h1
        · simp; positivity
    have hBs : (Bs.card : ℝ) ≤ ((Fintype.card X : ℝ) + 1) ^ h := by
      exact_mod_cast card_small_sets (X := X) h
    calc (Bad.card : ℝ) ≤ ∑ x : X, ∑ B ∈ Bs, (((if good ℓ τ x B ∧ B.card ≤ cap then Bad1 x B
          else ∅) ∪ (if good ℓ τ x B then Bad2 x B else ∅)).card : ℝ) := by
          refine (Nat.cast_le.2 card_biUnion_le).trans ?_
          push_cast
          exact sum_le_sum fun x _ => by exact_mod_cast card_biUnion_le
      _ ≤ ∑ x : X, ∑ B ∈ Bs, (Ω.card * (μ1 ^ R + μ2 ^ R) : ℝ) :=
          sum_le_sum fun x _ => sum_le_sum fun B _ => hxB x B
      _ = (Fintype.card X : ℝ) * (Bs.card * (Ω.card * (μ1 ^ R + μ2 ^ R))) := by
          rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ (Fintype.card X : ℝ) * (((Fintype.card X : ℝ) + 1) ^ h * (Ω.card * (μ1 ^ R + μ2 ^ R))) := by
          gcongr
      _ = Ω.card * ((Fintype.card X : ℝ) * ((Fintype.card X : ℝ) + 1) ^ h * (μ1 ^ R + μ2 ^ R)) := by
          ring
      _ < Ω.card * 1 := by gcongr
      _ = Ω.card := mul_one _
  have : ¬ Ω ⊆ Bad := fun hs => by
    have := card_le_card hs
    have : (Ω.card : ℝ) ≤ Bad.card := by exact_mod_cast this
    linarith
  obtain ⟨ι, -, hι⟩ := not_subset.1 this
  have hgrp1 : ∀ x B, grp1 ℓ ι x B = univ.filter (fun a =>
      ι x a ∈ univ.filter (fun t : X → G × G => g1 ℓ x B a t)) := by
    intro x B; ext a; simp [grp1]
  have hgrp2 : ∀ x B, grp2 ℓ ι x B = univ.filter (fun a =>
      ι x a ∈ univ.filter (fun t : X → G × G => g2 ℓ x B t)) := by
    intro x B; ext a; simp [grp2]
  have hmem : ∀ x (E : Finset (F → X → G × G)), ι x ∈ E →
      ι ∈ Fintype.piFinset (fun x' => if x' = x then E else univ) := by
    intro x E hE
    rw [Fintype.mem_piFinset]; intro x'
    split_ifs with hx
    · subst hx; exact hE
    · exact mem_univ _
  refine ⟨ι, fun x B hg hB => ?_, fun x B hg hB => ?_⟩
  · by_contra hR
    push Not at hR
    apply hι
    have hBs : B ∈ Bs := mem_filter.2 ⟨mem_univ _, hB.trans hcap⟩
    refine mem_biUnion.2 ⟨x, mem_univ _, mem_biUnion.2 ⟨B, hBs, mem_union_left _ ?_⟩⟩
    rw [ite_eq_left ⟨hg, hB⟩]
    refine hmem x _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [← hgrp1]; exact hR
  · by_contra hR
    push Not at hR
    apply hι
    have hBs : B ∈ Bs := mem_filter.2 ⟨mem_univ _, hB⟩
    refine mem_biUnion.2 ⟨x, mem_univ _, mem_biUnion.2 ⟨B, hBs, mem_union_right _ ?_⟩⟩
    rw [ite_eq_left hg]
    refine hmem x _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [← hgrp2]; exact hR

end
end EH

/-! Assembly of the construction for abstract parameters. -/

namespace EH
open Finset Module

noncomputable section
open Classical

theorem exists_cover {X F G : Type*} [Fintype X] [LinearOrder X] [Nonempty X]
    [Field F] [Fintype F] [Algebra (ZMod 2) F] [Field G] [Fintype G] [Algebra (ZMod 2) G]
    (m r τ cap h J R M k2 : ℕ) (hF : Fintype.card F = 2 ^ m) (hG : Fintype.card G = 2 ^ r)
    (hJh : J ≤ h) (hK : m + r + 7 ≤ h - J) (hc1 : 16 * h + 31 * (M + 3) ≤ 31 * cap)
    (hc2 : 31 * (2 * M + 4) ≤ 15 * (h - J)) (hc3 : 63 * (k2 + 3) ≤ h - J) (hR : 1 ≤ R)
    (hcap : cap ≤ h)
    (hout : ((Fintype.card X : ℝ) ^ h) *
      ((2 : ℝ) ^ (h * (τ + 1)) / ((2 : ℝ) ^ (2 * m * (τ + 1)))) ^ J < 1)
    (hin : (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) + 1) ^ h *
      ((((2 : ℝ) ^ cap + 2 ^ m * 2 ^ τ) / ((2 : ℝ) ^ r) ^ 2) ^ R +
       ((2 : ℝ) ^ m * ((2 : ℝ) ^ r * ((2 : ℝ) ^ τ) ^ 5 / ((2 : ℝ) ^ r) ^ 5)) ^ R) < 1)
    (hrep : ((Fintype.card X) ^ h * (Fintype.card F * Fintype.card G) : ℝ) *
      max ((1 - 1 / ((R : ℝ) * 2 ^ r)) ^ (4 ^ M)) ((1 - 1 / ((R : ℝ) * 2 ^ τ)) ^ (2 ^ k2)) < 1) :
    ∃ f : Finset X → F × G, ∀ Y : Finset X, h ≤ Y.card → ∀ c : F × G, ∃ A ⊆ Y, f A = c := by
  obtain ⟨ℓ, hℓ⟩ := exists_outer (F := F) m τ h J hF hJh hout
  obtain ⟨ι, hι1, hι2⟩ := exists_inner (G := G) ℓ m r τ cap h R hF hG hcap hin
  obtain ⟨σ, hσ⟩ := cover_of_tables ℓ ι m r τ cap h J R M k2 hF hG hJh hK hc1 hc2 hc3 hR hℓ
    hι1 hι2 hrep
  exact ⟨fcol ℓ ι σ, hσ⟩

end
end EH

/-! Numerical inequalities for the parameter choice `s ≥ 200`. -/

namespace EH

lemma pow_two_big (s : ℕ) (hs : 30 ≤ s) : 2 ^ 28 * s ^ 3 < 2 ^ (2 * s) := by
  induction s, hs using Nat.le_induction with
  | base =>
    norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 3 ≤ 4 * n ^ 3 := by nlinarith [sq_nonneg n]
    calc 2 ^ 28 * (n + 1) ^ 3 ≤ 2 ^ 28 * (4 * n ^ 3) := Nat.mul_le_mul_left _ h1
      _ = 4 * (2 ^ 28 * n ^ 3) := by ring
      _ < 4 * 2 ^ (2 * n) := by omega
      _ = 2 ^ (2 * (n + 1)) := by rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring

lemma nat_in (s : ℕ) (hs : 200 ≤ s) : 200 * s + (200 * s + 1) * (200 * s + 1507) + 1 +
    (152 * s + 1) * (6000 * s) < 160 * s * (6000 * s) := by
  have h1 : 200 * s ≤ s * s := Nat.mul_le_mul_right s hs
  zify at h1 ⊢
  nlinarith

lemma nat_rep (s : ℕ) (hs : 200 ≤ s) :
    (200 * s * (200 * s + 1507) + 200 * s) * (6000 * s) ≤ 2 ^ 28 * s ^ 3 := by
  have h1 : 1507 ≤ 8 * s := by omega
  have h2 : 200 * s * (200 * s + 1507) + 200 * s ≤ 200 * s * (208 * s) + s * s := by
    nlinarith
  calc (200 * s * (200 * s + 1507) + 200 * s) * (6000 * s)
      ≤ (200 * s * (208 * s) + s * s) * (6000 * s) := Nat.mul_le_mul_right _ h2
    _ = 249606000 * s ^ 3 := by ring
    _ ≤ 2 ^ 28 * s ^ 3 := Nat.mul_le_mul_right _ (by norm_num)

lemma num_out (s h J : ℕ) (hs : 200 ≤ s) (hh : h = 200 * s + 1507) (hJ : J = 1500) :
    ((2 : ℝ) ^ (200 * s)) ^ h *
      ((2 : ℝ) ^ (h * (s + 1)) / ((2 : ℝ) ^ (2 * (120 * s) * (s + 1)))) ^ J < 1 := by
  rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_div_assoc', ← pow_add,
    div_lt_one (by positivity)]
  apply pow_lt_pow_right₀ (by norm_num)
  subst hh hJ
  have h1 : 200 * s ≤ s * s := Nat.mul_le_mul_right s hs
  zify at h1 ⊢
  nlinarith

lemma num_in (s h R : ℕ) (hs : 200 ≤ s) (hh : h = 200 * s + 1507) (hR : R = 6000 * s) :
    ((2 : ℝ) ^ (200 * s)) * ((2 : ℝ) ^ (200 * s) + 1) ^ h *
      ((((2 : ℝ) ^ (152 * s) + 2 ^ (120 * s) * 2 ^ s) / ((2 : ℝ) ^ (80 * s)) ^ 2) ^ R +
       ((2 : ℝ) ^ (120 * s) * ((2 : ℝ) ^ (80 * s) * ((2 : ℝ) ^ s) ^ 5 /
          ((2 : ℝ) ^ (80 * s)) ^ 5)) ^ R) < 1 := by
  set q : ℝ := (2 : ℝ) ^ (152 * s + 1) / (2 : ℝ) ^ (160 * s)
  have hq0 : 0 ≤ q := by positivity
  have hA1 : (2 : ℝ) ^ (200 * s) + 1 ≤ (2 : ℝ) ^ (200 * s + 1) := by
    rw [pow_succ]
    have : (1 : ℝ) ≤ 2 ^ (200 * s) := one_le_pow₀ (by norm_num)
    linarith
  have hμ1 : ((2 : ℝ) ^ (152 * s) + 2 ^ (120 * s) * 2 ^ s) / ((2 : ℝ) ^ (80 * s)) ^ 2 ≤ q := by
    have e1 : ((2 : ℝ) ^ (80 * s)) ^ 2 = (2 : ℝ) ^ (160 * s) := by
      rw [← pow_mul]; congr 1; ring
    rw [e1]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (2 : ℝ) ^ (120 * s) * 2 ^ s ≤ 2 ^ (152 * s) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ]; linarith
  have hμ2 : (2 : ℝ) ^ (120 * s) * ((2 : ℝ) ^ (80 * s) * ((2 : ℝ) ^ s) ^ 5 /
          ((2 : ℝ) ^ (80 * s)) ^ 5) ≤ q := by
    rw [← pow_mul, ← pow_mul, mul_div_assoc', ← pow_add, ← pow_add]
    simp only [q]
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hμ1' : 0 ≤ ((2 : ℝ) ^ (152 * s) + 2 ^ (120 * s) * 2 ^ s) / ((2 : ℝ) ^ (80 * s)) ^ 2 := by
    positivity
  have hμ2' : 0 ≤ (2 : ℝ) ^ (120 * s) * ((2 : ℝ) ^ (80 * s) * ((2 : ℝ) ^ s) ^ 5 /
          ((2 : ℝ) ^ (80 * s)) ^ 5) := by positivity
  have hstep : ((2 : ℝ) ^ (200 * s)) * ((2 : ℝ) ^ (200 * s) + 1) ^ h *
      ((((2 : ℝ) ^ (152 * s) + 2 ^ (120 * s) * 2 ^ s) / ((2 : ℝ) ^ (80 * s)) ^ 2) ^ R +
       ((2 : ℝ) ^ (120 * s) * ((2 : ℝ) ^ (80 * s) * ((2 : ℝ) ^ s) ^ 5 /
          ((2 : ℝ) ^ (80 * s)) ^ 5)) ^ R) ≤
      ((2 : ℝ) ^ (200 * s)) * ((2 : ℝ) ^ (200 * s + 1)) ^ h * (q ^ R + q ^ R) := by
    gcongr
  have heq : ((2 : ℝ) ^ (200 * s)) * ((2 : ℝ) ^ (200 * s + 1)) ^ h * (q ^ R + q ^ R) =
      (2 : ℝ) ^ (200 * s + (200 * s + 1) * h + 1 + (152 * s + 1) * R) /
        (2 : ℝ) ^ (160 * s * R) := by
    simp only [q]
    rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add, pow_add, pow_add, pow_one]
    field_simp
    ring
  have hlt : (2 : ℝ) ^ (200 * s + (200 * s + 1) * h + 1 + (152 * s + 1) * R) /
        (2 : ℝ) ^ (160 * s * R) < 1 := by
    rw [div_lt_one (by positivity)]
    apply pow_lt_pow_right₀ (by norm_num)
    subst hh hR
    exact nat_in s hs
  linarith

lemma one_sub_pow_le_exp {Λ : ℝ} (hΛ : 1 ≤ Λ) (T : ℕ) :
    (1 - 1 / Λ) ^ T ≤ Real.exp (-(T / Λ)) := by
  have h0 : 0 ≤ 1 - 1 / Λ := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hΛ
  have h1 : 1 - 1 / Λ ≤ Real.exp (-(1 / Λ)) := by
    have := Real.add_one_le_exp (-(1 / Λ)); linarith
  have h2 : Real.exp (-(1 / Λ)) ^ T = Real.exp (-(T / Λ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [← h2]
  exact pow_le_pow_left₀ h0 h1 T

lemma two_pow_le_exp (E : ℕ) : (2 : ℝ) ^ E ≤ Real.exp E := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have h3 : Real.exp 1 ^ E = Real.exp E := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [← h3]
  exact pow_le_pow_left₀ (by norm_num) h2 E

lemma num_rep (s h R M k2 : ℕ) (hs : 200 ≤ s) (hh : h = 200 * s + 1507) (hR : R = 6000 * s)
    (hM : M = 44 * s) (hk : k2 = 3 * s) :
    (((2 : ℝ) ^ (200 * s)) ^ h * ((2 : ℝ) ^ (120 * s) * (2 : ℝ) ^ (80 * s))) *
      max ((1 - 1 / ((R : ℝ) * 2 ^ (80 * s))) ^ (4 ^ M))
        ((1 - 1 / ((R : ℝ) * 2 ^ s)) ^ (2 ^ k2)) < 1 := by
  set E : ℕ := 200 * s * h + 200 * s
  have hP : ((2 : ℝ) ^ (200 * s)) ^ h * ((2 : ℝ) ^ (120 * s) * (2 : ℝ) ^ (80 * s))
      = (2 : ℝ) ^ E := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; simp only [E]; ring
  rw [hP]
  have hRpos : (1 : ℝ) ≤ (R : ℝ) := by
    have : 1 ≤ R := by omega
    exact_mod_cast this
  have hR0 : (0 : ℝ) < (R : ℝ) := by linarith
  set y : ℝ := (2 : ℝ) ^ (2 * s) / (R : ℝ)
  have hEy : (E : ℝ) < y := by
    simp only [y]
    rw [lt_div_iff₀ hR0]
    have h1 := pow_two_big s (by omega)
    have h2 : E * R < 2 ^ (2 * s) := by
      have : E * R ≤ 2 ^ 28 * s ^ 3 := by
        simp only [E]
        subst hh hR
        exact nat_rep s hs
      omega
    exact_mod_cast h2
  have hΛ1 : (1 : ℝ) ≤ (R : ℝ) * 2 ^ (80 * s) := by
    have : (1 : ℝ) ≤ 2 ^ (80 * s) := one_le_pow₀ (by norm_num); nlinarith
  have hΛ2 : (1 : ℝ) ≤ (R : ℝ) * 2 ^ s := by
    have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num); nlinarith
  have ht1 : (1 - 1 / ((R : ℝ) * 2 ^ (80 * s))) ^ (4 ^ M) ≤ Real.exp (-y) := by
    refine (one_sub_pow_le_exp hΛ1 _).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    simp only [y]
    rw [div_le_div_iff₀ hR0 (by positivity)]
    push_cast
    have : (4 : ℝ) ^ M = 2 ^ (2 * s) * 2 ^ (80 * s) * 2 ^ (6 * s) := by
      rw [← pow_add, ← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, hM]
      congr 1; ring
    rw [this]
    have : (1 : ℝ) ≤ 2 ^ (6 * s) := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ 2 ^ (2 * s) * R * 2 ^ (80 * s) := by positivity
    nlinarith
  have ht2 : (1 - 1 / ((R : ℝ) * 2 ^ s)) ^ (2 ^ k2) ≤ Real.exp (-y) := by
    refine (one_sub_pow_le_exp hΛ2 _).trans (Real.exp_le_exp.2 (neg_le_neg (le_of_eq ?_)))
    simp only [y]
    push_cast
    rw [hk, show 3 * s = 2 * s + s by ring, pow_add]
    field_simp
  have hmax : max ((1 - 1 / ((R : ℝ) * 2 ^ (80 * s))) ^ (4 ^ M))
      ((1 - 1 / ((R : ℝ) * 2 ^ s)) ^ (2 ^ k2)) ≤ Real.exp (-y) := max_le ht1 ht2
  have hmax0 : 0 ≤ max ((1 - 1 / ((R : ℝ) * 2 ^ (80 * s))) ^ (4 ^ M))
      ((1 - 1 / ((R : ℝ) * 2 ^ s)) ^ (2 ^ k2)) := by
    have : 0 ≤ (1 - 1 / ((R : ℝ) * 2 ^ s)) ^ (2 ^ k2) := by
      apply pow_nonneg
      rw [sub_nonneg, div_le_one (by linarith)]; exact hΛ2
    exact le_trans this (le_max_right _ _)
  calc (2 : ℝ) ^ E * max ((1 - 1 / ((R : ℝ) * 2 ^ (80 * s))) ^ (4 ^ M))
        ((1 - 1 / ((R : ℝ) * 2 ^ s)) ^ (2 ^ k2)) ≤ Real.exp E * Real.exp (-y) :=
        mul_le_mul (two_pow_le_exp E) hmax hmax0 (Real.exp_pos _).le
    _ = Real.exp (E - y) := by rw [← Real.exp_add]; ring_nf
    _ < 1 := by rw [Real.exp_lt_one_iff]; linarith

end EH

open Boundless.Problems.Curated.ErdosHajnalSubsetImages

namespace EH

theorem H_le (s : ℕ) (hs : 200 ≤ s) : H (2 ^ (200 * s)) ≤ 200 * s + 1507 := by
  classical
  let iF : Fintype (GaloisField 2 (120 * s)) := Fintype.ofFinite _
  let iG : Fintype (GaloisField 2 (80 * s)) := Fintype.ofFinite _
  have hF : Fintype.card (GaloisField 2 (120 * s)) = 2 ^ (120 * s) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 _ (by omega)
  have hG : Fintype.card (GaloisField 2 (80 * s)) = 2 ^ (80 * s) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 _ (by omega)
  have : Nonempty (Fin (2 ^ (200 * s))) := ⟨⟨0, by positivity⟩⟩
  have hX : (Fintype.card (Fin (2 ^ (200 * s))) : ℝ) = (2 : ℝ) ^ (200 * s) := by
    rw [Fintype.card_fin]; push_cast; ring
  have hFr : (Fintype.card (GaloisField 2 (120 * s)) : ℝ) = (2 : ℝ) ^ (120 * s) := by
    rw [hF]; push_cast; ring
  have hGr : (Fintype.card (GaloisField 2 (80 * s)) : ℝ) = (2 : ℝ) ^ (80 * s) := by
    rw [hG]; push_cast; ring
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = 1500 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = 200 * s + 1507 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = 6000 * s := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 44 * s := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k2 : ℕ, k2 = 3 * s := ⟨_, rfl⟩
  have hout := num_out s h J hs hh hJ
  have hin := num_in s h R hs hh hR
  have hrep := num_rep s h R M k2 hs hh hR hM hk2
  rw [← hX] at hout hin
  obtain ⟨f, hf⟩ := exists_cover (X := Fin (2 ^ (200 * s))) (F := GaloisField 2 (120 * s))
    (G := GaloisField 2 (80 * s)) (120 * s) (80 * s) s (152 * s) h J
    R M k2 hF hG (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hout hin (by rw [hX, hFr, hGr]; exact hrep)
  have hcard : Fintype.card (GaloisField 2 (120 * s) × GaloisField 2 (80 * s)) =
      Fintype.card (Fin (2 ^ (200 * s))) := by
    rw [Fintype.card_prod, hF, hG, Fintype.card_fin, ← pow_add]; congr 1; ring
  let e := Fintype.equivOfCardEq hcard
  rw [← hh]
  unfold H
  apply Nat.sInf_le
  refine ⟨fun A => e (f A), fun Y hY x => ?_⟩
  obtain ⟨A, hAY, hA⟩ := hf Y hY (e.symm x)
  exact ⟨A, hAY, by simp [hA]⟩

end EH

theorem BR.solution : ¬ Boundless.Problems.Curated.ErdosHajnalSubsetImages.Goal := by
  intro hGoal
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hGoal 1508)
  set s := max 200 N0 with hs_def
  have hs : 200 ≤ s := le_max_left _ _
  have hn : N0 ≤ 2 ^ (200 * s) := by
    have h1 : N0 ≤ s := le_max_right _ _
    have h2 : s < 2 ^ s := Nat.lt_two_pow_self
    have h3 : 2 ^ s ≤ 2 ^ (200 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h1 := hN0 _ hn
  have h2 := EH.H_le s hs
  have hlog : Real.logb 2 ((2 ^ (200 * s) : ℕ) : ℝ) = 200 * s := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast; ring
  rw [hlog] at h1
  have h3 : ((H (2 ^ (200 * s)) : ℕ) : ℝ) ≤ 200 * s + 1507 := by exact_mod_cast h2
  linarith
