import Boundless.Problems.Curated.CanARandomizedOnlineMaxSatAlgorithmWithFull
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Data.Fin.Tuple.Sort

namespace OnlineMaxSatProof

open scoped BigOperators Classical
open Boundless.Problems.Curated.OnlineMaxSatRandomOrder

/- ========================================================================= -/
/- proofs/dev/Part1_Framework.lean -/
/- ========================================================================= -/




/-! ### Part 1: Run Distributions, Bayes Mixtures, Flip Symmetry, and Clause Decomposition -/

/-- History list of the first `k` variables arrived under `π` with assignments from `x`. -/
def histOf {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) (k : Nat) :
    List (Fin n × Bool) :=
  ((List.finRange n).take k).map (fun i => (π i, x (π i)))

lemma histOf_zero {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    histOf π x 0 = [] := by
  simp [histOf]

lemma histOf_succ {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) {k : Nat} (hk : k < n) :
    histOf π x (k + 1) = histOf π x k ++ [(π ⟨k, hk⟩, x (π ⟨k, hk⟩))] := by
  unfold histOf
  rw [List.take_add_one]
  have hget : (List.finRange n)[k]? = some ⟨k, hk⟩ := by
    rw [List.getElem?_eq_getElem (by simpa using hk)]
    simp
  simp [hget]

lemma histOf_length {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) {k : Nat} (hk : k ≤ n) :
    (histOf π x k).length = k := by
  simp [histOf, Nat.min_eq_left hk]

lemma histOf_take {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) {j k : Nat} (hjk : j ≤ k) :
    (histOf π x k).take j = histOf π x j := by
  unfold histOf
  rw [← List.map_take, List.take_take, Nat.min_eq_left hjk]

lemma histOf_getElem {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool)
    {j k : Nat} (hj : j < k) (hkn : k ≤ n) :
    (histOf π x k)[j]'(by rw [histOf_length π x hkn]; exact hj) =
      (π ⟨j, lt_of_lt_of_le hj hkn⟩, x (π ⟨j, lt_of_lt_of_le hj hkn⟩)) := by
  simp [histOf]

lemma mem_histOf_map_fst {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool)
    {k : Nat} (hk : k ≤ n) (v : Fin n) :
    v ∈ (histOf π x k).map Prod.fst ↔ (π.symm v).val < k := by
  unfold histOf
  rw [List.map_map]
  simp only [Function.comp_def, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Equiv.symm_apply_apply]
    have hidx := List.mem_iff_getElem.mp hi
    rcases hidx with ⟨m, hm, hget⟩
    have hm1 : m < k := by
      have hlen : ((List.finRange n).take k).length = k := by simp [Nat.min_eq_left hk]
      omega
    have hval : i = ⟨m, lt_of_lt_of_le hm1 hk⟩ := by
      simpa [List.getElem_take] using hget.symm
    simpa [hval] using hm1
  · intro hv
    refine ⟨π.symm v, ?_, Equiv.apply_symm_apply π v⟩
    rw [List.mem_iff_getElem]
    have hlen : ((List.finRange n).take k).length = k := by simp [Nat.min_eq_left hk]
    refine ⟨(π.symm v).val, by omega, ?_⟩
    simp [List.getElem_take]

lemma lookup_histOf_full {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) (v : Fin n) :
    lookup (histOf π x n) v = x v := by
  unfold lookup histOf
  have htake : (List.finRange n).take n = List.finRange n := by
    rw [List.take_of_length_le]; simp
  rw [htake]
  have hfind :
      ((List.finRange n).map (fun i => (π i, x (π i)))).find? (fun p => p.1 == v) =
        some (v, x v) := by
    have hmem : (v, x v) ∈ (List.finRange n).map (fun i => (π i, x (π i))) := by
      rw [List.mem_map]
      exact ⟨π.symm v, List.mem_finRange _, by simp⟩
    cases hres : ((List.finRange n).map (fun i => (π i, x (π i)))).find? (fun p => p.1 == v) with
    | none =>
        have hfalse := List.find?_eq_none.mp hres (v, x v) hmem
        simp at hfalse
    | some p =>
        have hp_pred := List.find?_some hres
        have hp_mem := List.mem_of_find?_eq_some hres
        have hp1 : p.1 = v := by simpa using hp_pred
        rw [List.mem_map] at hp_mem
        rcases hp_mem with ⟨i, _, hi⟩
        have hpi : π i = v := by rw [← hp1, ← hi]
        have hp2 : p.2 = x v := by rw [← hi, hpi]
        congr 1
        exact Prod.ext hp1 hp2
  simp [hfind]

/-- Single-step probability that `A` assigns `x (π k)` at step `k` given history `histOf π x k`. -/
noncomputable def stepProb (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (k : Fin n) (x : Fin n → Bool) : ℝ :=
  let p := A.prob n k.val (π k) (revealed φ π k.val) (histOf π x k.val)
  if x (π k) then p else 1 - p

lemma stepProb_nonneg (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (k : Fin n) (x : Fin n → Bool) :
    0 ≤ stepProb A φ π k x := by
  unfold stepProb
  split_ifs
  · exact A.prob_nonneg _ _ _ _ _
  · linarith [A.prob_le_one n k.val (π k) (revealed φ π k.val) (histOf π x k.val)]

lemma stepProb_le_one (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (k : Fin n) (x : Fin n → Bool) :
    stepProb A φ π k x ≤ 1 := by
  unfold stepProb
  split_ifs
  · exact A.prob_le_one _ _ _ _ _
  · linarith [A.prob_nonneg n k.val (π k) (revealed φ π k.val) (histOf π x k.val)]

/-- Probability that `A` outputs assignment `x` on formula `φ` under arrival order `π`. -/
noncomputable def runProb (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) : ℝ :=
  ∏ k : Fin n, stepProb A φ π k x

/-- Prefix product of step probabilities for steps `< k`. -/
noncomputable def prefixProb (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (k : Nat) (x : Fin n → Bool) : ℝ :=
  ∏ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j.val < k), stepProb A φ π j x

/-- Suffix product of step probabilities for steps `≥ k`. -/
noncomputable def suffixProb (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (k : Nat) (x : Fin n → Bool) : ℝ :=
  ∏ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => k ≤ j.val), stepProb A φ π j x

lemma runProb_nonneg (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) : 0 ≤ runProb A φ π x :=
  Finset.prod_nonneg (fun k _ => stepProb_nonneg A φ π k x)

lemma prefixProb_nonneg (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (k : Nat) (x : Fin n → Bool) : 0 ≤ prefixProb A φ π k x :=
  Finset.prod_nonneg (fun j _ => stepProb_nonneg A φ π j x)

lemma prefixProb_zero (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) : prefixProb A φ π 0 x = 1 := by
  simp [prefixProb]

lemma prefixProb_full (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) : prefixProb A φ π n x = runProb A φ π x := by
  unfold prefixProb runProb
  congr 1
  ext j
  simp

lemma prefixProb_succ (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    {k : Nat} (hk : k < n) (x : Fin n → Bool) :
    prefixProb A φ π (k + 1) x = prefixProb A φ π k x * stepProb A φ π ⟨k, hk⟩ x := by
  unfold prefixProb
  have hset :
      (Finset.univ : Finset (Fin n)).filter (fun j => j.val < k + 1) =
        insert ⟨k, hk⟩ ((Finset.univ : Finset (Fin n)).filter (fun j => j.val < k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.prod_insert]
  · ring
  · simp

lemma histOf_congr {n : Nat} (π : Equiv.Perm (Fin n)) {x y : Fin n → Bool} {k : Nat}
    (hxy : ∀ j : Fin n, j.val < k → x (π j) = y (π j)) :
    histOf π x k = histOf π y k := by
  unfold histOf
  apply List.map_congr_left
  intro i hi
  have hidx := List.mem_iff_getElem.mp hi
  rcases hidx with ⟨m, hm, hget⟩
  have hm_len : m < min k n := by simpa using hm
  have hlt : i.val < k := by
    have hval : i = ⟨m, lt_of_lt_of_le hm_len (Nat.min_le_right k n)⟩ := by
      simpa [List.getElem_take] using hget.symm
    have hmk : m < k := lt_of_lt_of_le hm_len (Nat.min_le_left k n)
    simpa [hval] using hmk
  rw [hxy i hlt]

/-- `expectedFrom` equals the weighted sum of `satWeight` over assignments agreeing on the prefix. -/
lemma expectedFrom_eq_suffixSum (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) :
    ∀ (r k : Nat), r + k = n → ∀ (y : Fin n → Bool),
      expectedFrom A φ π r k (histOf π y k) =
        ∑ x ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val < k → x (π j) = y (π j)),
          suffixProb A φ π k x * satWeight φ x
  | 0, k, hrk, y => by
      have hkn : k = n := by omega
      subst k
      have huniq :
          (Finset.univ : Finset (Fin n → Bool)).filter
              (fun x => ∀ j : Fin n, j.val < n → x (π j) = y (π j)) = {y} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          funext v
          have := h (π.symm v) (π.symm v).isLt
          simpa using this
        · rintro rfl j _
          rfl
      rw [huniq, Finset.sum_singleton]
      have hsuf : suffixProb A φ π n y = 1 := by
        unfold suffixProb
        have hempty : (Finset.univ : Finset (Fin n)).filter (fun j => n ≤ j.val) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact not_le_of_gt j.isLt
        rw [hempty, Finset.prod_empty]
      rw [hsuf, one_mul]
      simp only [expectedFrom]
      congr 1
      funext v
      exact lookup_histOf_full π y v
  | r + 1, k, hrk, y => by
      have hkn : k < n := by omega
      let v := π ⟨k, hkn⟩
      let yT : Fin n → Bool := Function.update y v true
      let yF : Fin n → Bool := Function.update y v false
      have hne_of_lt : ∀ j : Fin n, j.val < k → π j ≠ v := by
        intro j hj heq
        have h1 : j = ⟨k, hkn⟩ := π.injective heq
        have h2 : j.val = k := congrArg Fin.val h1
        omega
      have hyT_pre : histOf π yT k = histOf π y k := by
        apply histOf_congr; intro j hj; simp [yT, hne_of_lt j hj]
      have hyF_pre : histOf π yF k = histOf π y k := by
        apply histOf_congr; intro j hj; simp [yF, hne_of_lt j hj]
      have hyT_succ : histOf π y k ++ [(v, true)] = histOf π yT (k + 1) := by
        rw [histOf_succ π yT hkn, hyT_pre]; simp [yT, v]
      have hyF_succ : histOf π y k ++ [(v, false)] = histOf π yF (k + 1) := by
        rw [histOf_succ π yF hkn, hyF_pre]; simp [yF, v]
      simp only [expectedFrom, hkn, dite_true]
      rw [hyT_succ, hyF_succ]
      rw [expectedFrom_eq_suffixSum A φ π r (k + 1) (by omega) yT]
      rw [expectedFrom_eq_suffixSum A φ π r (k + 1) (by omega) yF]
      let S := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val < k → x (π j) = y (π j))
      let ST := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val < k + 1 → x (π j) = yT (π j))
      let SF := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val < k + 1 → x (π j) = yF (π j))
      have hST_eq : ST = S.filter (fun x => x v = true) := by
        ext x
        simp only [ST, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          refine ⟨fun j hj => ?_, ?_⟩
          · simpa [yT, hne_of_lt j hj] using h j (Nat.lt_succ_of_lt hj)
          · simpa [yT, v] using h ⟨k, hkn⟩ (Nat.lt_succ_self k)
        · rintro ⟨hpre, hv⟩ j hj
          by_cases hjk : j.val < k
          · simpa [yT, hne_of_lt j hjk] using hpre j hjk
          · have hjeq : j = ⟨k, hkn⟩ := Fin.ext (by dsimp; omega)
            subst hjeq
            simpa [yT, v] using hv
      have hSF_eq : SF = S.filter (fun x => x v = false) := by
        ext x
        simp only [SF, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          refine ⟨fun j hj => ?_, ?_⟩
          · simpa [yF, hne_of_lt j hj] using h j (Nat.lt_succ_of_lt hj)
          · simpa [yF, v] using h ⟨k, hkn⟩ (Nat.lt_succ_self k)
        · rintro ⟨hpre, hv⟩ j hj
          by_cases hjk : j.val < k
          · simpa [yF, hne_of_lt j hjk] using hpre j hjk
          · have hjeq : j = ⟨k, hkn⟩ := Fin.ext (by dsimp; omega)
            subst hjeq
            simpa [yF, v] using hv
      have hpart : S = ST ∪ SF := by
        rw [hST_eq, hSF_eq]
        ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        cases x v <;> simp
      have hdisj : Disjoint ST SF := by
        rw [hST_eq, hSF_eq, Finset.disjoint_left]
        intro x hxT hxF
        simp only [Finset.mem_filter] at hxT hxF
        rw [hxT.2] at hxF
        exact Bool.noConfusion hxF.2
      change A.prob n k v (revealed φ π k) (histOf π y k) * (∑ x ∈ ST, suffixProb A φ π (k + 1) x * satWeight φ x) +
          (1 - A.prob n k v (revealed φ π k) (histOf π y k)) * (∑ x ∈ SF, suffixProb A φ π (k + 1) x * satWeight φ x) =
        ∑ x ∈ S, suffixProb A φ π k x * satWeight φ x
      rw [hpart, Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
      have hsuf_split : ∀ x : Fin n → Bool,
          suffixProb A φ π k x = stepProb A φ π ⟨k, hkn⟩ x * suffixProb A φ π (k + 1) x := by
        intro x
        unfold suffixProb
        have hset :
            (Finset.univ : Finset (Fin n)).filter (fun j => k ≤ j.val) =
              insert ⟨k, hkn⟩ ((Finset.univ : Finset (Fin n)).filter (fun j => k + 1 ≤ j.val)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [hset, Finset.prod_insert]
        simp
      congr 1
      · apply Finset.sum_congr rfl
        intro x hx
        rw [hST_eq, Finset.mem_filter] at hx
        have hpre_eq : histOf π x k = histOf π y k := histOf_congr π (Finset.mem_filter.mp hx.1).2
        rw [hsuf_split x]
        unfold stepProb
        simp only [v] at hx ⊢
        rw [hx.2, hpre_eq]
        simp only [↓reduceIte]
        ring
      · apply Finset.sum_congr rfl
        intro x hx
        rw [hSF_eq, Finset.mem_filter] at hx
        have hpre_eq : histOf π x k = histOf π y k := histOf_congr π (Finset.mem_filter.mp hx.1).2
        rw [hsuf_split x]
        unfold stepProb
        simp only [v] at hx ⊢
        rw [hx.2, hpre_eq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        ring

lemma expectedFrom_eq_sum (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) :
    expectedFrom A φ π n 0 [] = ∑ x : Fin n → Bool, runProb A φ π x * satWeight φ x := by
  have h := expectedFrom_eq_suffixSum A φ π n 0 (by omega) (fun _ => false)
  rw [histOf_zero] at h
  rw [h]
  have hfilt :
      (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val < 0 → x (π j) = false) =
        Finset.univ := by
    ext x; simp
  rw [hfilt]
  apply Finset.sum_congr rfl
  intro x _
  have hsuf : suffixProb A φ π 0 x = runProb A φ π x := by
    unfold suffixProb runProb
    congr 1; ext j; simp
  rw [hsuf]

lemma sum_runProb_eq_one (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) :
    ∑ x : Fin n → Bool, runProb A φ π x = 1 := by
  have hgen : ∀ (r k : Nat), r + k = n → ∀ (y : Fin n → Bool),
      ∑ x ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val < k → x (π j) = y (π j)),
        suffixProb A φ π k x = 1 := by
    intro r
    induction r with
    | zero =>
        intro k hrk y
        have hkn : k = n := by omega
        subst k
        have huniq :
            (Finset.univ : Finset (Fin n → Bool)).filter
                (fun x => ∀ j : Fin n, j.val < n → x (π j) = y (π j)) = {y} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; funext v; simpa using h (π.symm v) (π.symm v).isLt
          · rintro rfl j _; rfl
        rw [huniq, Finset.sum_singleton]
        unfold suffixProb
        have hempty : (Finset.univ : Finset (Fin n)).filter (fun j => n ≤ j.val) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact not_le_of_gt j.isLt
        rw [hempty, Finset.prod_empty]
    | succ r ih =>
        intro k hrk y
        have hkn : k < n := by omega
        let v := π ⟨k, hkn⟩
        let yT : Fin n → Bool := Function.update y v true
        let yF : Fin n → Bool := Function.update y v false
        have hne_of_lt : ∀ j : Fin n, j.val < k → π j ≠ v := by
          intro j hj heq
          have h1 : j = ⟨k, hkn⟩ := π.injective heq
          have h2 : j.val = k := congrArg Fin.val h1
          omega
        let S := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val < k → x (π j) = y (π j))
        let ST := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val < k + 1 → x (π j) = yT (π j))
        let SF := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val < k + 1 → x (π j) = yF (π j))
        have hST_eq : ST = S.filter (fun x => x v = true) := by
          ext x; simp only [ST, S, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; refine ⟨fun j hj => ?_, ?_⟩
            · simpa [yT, hne_of_lt j hj] using h j (Nat.lt_succ_of_lt hj)
            · simpa [yT, v] using h ⟨k, hkn⟩ (Nat.lt_succ_self k)
          · rintro ⟨hpre, hv⟩ j hj
            by_cases hjk : j.val < k
            · simpa [yT, hne_of_lt j hjk] using hpre j hjk
            · have hjeq : j = ⟨k, hkn⟩ := Fin.ext (by dsimp; omega); subst hjeq; simpa [yT, v] using hv
        have hSF_eq : SF = S.filter (fun x => x v = false) := by
          ext x; simp only [SF, S, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; refine ⟨fun j hj => ?_, ?_⟩
            · simpa [yF, hne_of_lt j hj] using h j (Nat.lt_succ_of_lt hj)
            · simpa [yF, v] using h ⟨k, hkn⟩ (Nat.lt_succ_self k)
          · rintro ⟨hpre, hv⟩ j hj
            by_cases hjk : j.val < k
            · simpa [yF, hne_of_lt j hjk] using hpre j hjk
            · have hjeq : j = ⟨k, hkn⟩ := Fin.ext (by dsimp; omega); subst hjeq; simpa [yF, v] using hv
        have hpart : S = ST ∪ SF := by
          rw [hST_eq, hSF_eq]; ext x; simp only [Finset.mem_union, Finset.mem_filter]; cases x v <;> simp
        have hdisj : Disjoint ST SF := by
          rw [hST_eq, hSF_eq, Finset.disjoint_left]; intro x hxT hxF
          simp only [Finset.mem_filter] at hxT hxF; rw [hxT.2] at hxF; exact Bool.noConfusion hxF.2
        have hsuf_split : ∀ x : Fin n → Bool,
            suffixProb A φ π k x = stepProb A φ π ⟨k, hkn⟩ x * suffixProb A φ π (k + 1) x := by
          intro x; unfold suffixProb
          have hset : (Finset.univ : Finset (Fin n)).filter (fun j => k ≤ j.val) =
              insert ⟨k, hkn⟩ ((Finset.univ : Finset (Fin n)).filter (fun j => k + 1 ≤ j.val)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          rw [hset, Finset.prod_insert]; simp
        change ∑ x ∈ S, suffixProb A φ π k x = 1
        rw [hpart, Finset.sum_union hdisj]
        have h1 : ∑ x ∈ ST, suffixProb A φ π k x =
            A.prob n k v (revealed φ π k) (histOf π y k) * ∑ x ∈ ST, suffixProb A φ π (k + 1) x := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x hx
          rw [hST_eq, Finset.mem_filter] at hx
          have hpre_eq : histOf π x k = histOf π y k := histOf_congr π (Finset.mem_filter.mp hx.1).2
          rw [hsuf_split x]; unfold stepProb; simp only [v] at hx ⊢; rw [hx.2, hpre_eq]; simp
        have h2 : ∑ x ∈ SF, suffixProb A φ π k x =
            (1 - A.prob n k v (revealed φ π k) (histOf π y k)) * ∑ x ∈ SF, suffixProb A φ π (k + 1) x := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x hx
          rw [hSF_eq, Finset.mem_filter] at hx
          have hpre_eq : histOf π x k = histOf π y k := histOf_congr π (Finset.mem_filter.mp hx.1).2
          rw [hsuf_split x]; unfold stepProb; simp only [v] at hx ⊢; rw [hx.2, hpre_eq]; simp
        rw [h1, h2, ih (k + 1) (by omega) yT, ih (k + 1) (by omega) yF]
        ring
  have h0 := hgen n 0 (by omega) (fun _ => false)
  have hfilt :
      (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val < 0 → x (π j) = false) =
        Finset.univ := by ext x; simp
  rw [hfilt] at h0
  rw [← h0]
  apply Finset.sum_congr rfl
  intro x _
  unfold suffixProb runProb
  congr 1; ext j; simp

/-! ### Exact Prefix Reconstruction and Bayes Mixture of Online Algorithms -/

/-- Filter `ψ` to clauses having a literal whose variable appears in the list `vs`. -/
def filterByVars {n : Nat} (ψ : WCNF n) (vs : List (Fin n)) : WCNF n :=
  ψ.filter (fun C => C.lits.any (fun l => decide (l.var ∈ vs)))

/-- From `revealed φ π t` and `histOf π x t`, filtering by the first `j + 1` variables in `hist`
reconstructs `revealed φ π j` identically for every `j < t`. -/
lemma filterByVars_revealed {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool)
    {j t : Nat} (hjt : j < t) (htn : t ≤ n) :
    filterByVars (revealed φ π t) (((histOf π x t).take (j + 1)).map Prod.fst) =
      revealed φ π j := by
  unfold filterByVars revealed
  rw [List.filter_filter]
  congr 1
  funext C
  rw [histOf_take π x (by omega : j + 1 ≤ t)]
  have hj1 : j + 1 ≤ n := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨l, hl, hmem⟩, _⟩
    refine ⟨l, hl, ?_⟩
    have hlt := (mem_histOf_map_fst π x hj1 l.var).mp hmem
    omega
  · rintro ⟨l, hl, hle⟩
    refine ⟨⟨l, hl, ?_⟩, ⟨l, hl, by omega⟩⟩
    exact (mem_histOf_map_fst π x hj1 l.var).mpr (by omega)

/-- Reconstruct the prefix likelihood of algorithm `A` from `(n, ψ, h)` alone. -/
noncomputable def prefixLike (A : RandOnlineAlg) {n : Nat} (ψ : WCNF n)
    (h : List (Fin n × Bool)) : ℝ :=
  ∏ j : Fin h.length,
    let p_j := h[j.val]
    let ψ_j := filterByVars ψ ((h.take (j.val + 1)).map Prod.fst)
    let prob_j := A.prob n j.val p_j.1 ψ_j (h.take j.val)
    if p_j.2 then prob_j else 1 - prob_j

lemma prefixLike_nonneg (A : RandOnlineAlg) {n : Nat} (ψ : WCNF n) (h : List (Fin n × Bool)) :
    0 ≤ prefixLike A ψ h := by
  unfold prefixLike
  apply Finset.prod_nonneg
  intro j _
  dsimp only
  split_ifs
  · exact A.prob_nonneg _ _ _ _ _
  · linarith [A.prob_le_one n j.val (h[j.val]).1 (filterByVars ψ ((h.take (j.val + 1)).map Prod.fst)) (h.take j.val)]

lemma prefixLike_eq_prefixProb (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) {k : Nat} (hk : k < n) :
    prefixLike A (revealed φ π k) (histOf π x k) = prefixProb A φ π k x := by
  unfold prefixLike prefixProb
  have hlen : (histOf π x k).length = k := histOf_length π x (le_of_lt hk)
  refine Finset.prod_bij
    (fun (j : Fin (histOf π x k).length) _ => (⟨j.val, by omega⟩ : Fin n))
    (fun j _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun j₁ _ j₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
    (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun j _ => ?_)
  have hjk : j.val < k := by omega
  have hget := histOf_getElem π x hjk (le_of_lt hk)
  have htake : (histOf π x k).take j.val = histOf π x j.val := histOf_take π x (le_of_lt hjk)
  have hfilt : filterByVars (revealed φ π k) (((histOf π x k).take (j.val + 1)).map Prod.fst) =
      revealed φ π j.val := filterByVars_revealed φ π x hjk (le_of_lt hk)
  simp only [hget, htake, hfilt, stepProb]

/-- Exact Bayes mixture of an `n`-indexed family of online algorithms. -/
noncomputable def mixAlgN {ι : Nat → Type} [∀ n, Fintype (ι n)]
    (w : (n : Nat) → ι n → ℝ) (hw : ∀ n i, 0 ≤ w n i)
    (A : (n : Nat) → ι n → RandOnlineAlg) : RandOnlineAlg where
  prob n t v ψ h :=
    let denom := ∑ i : ι n, w n i * prefixLike (A n i) ψ h
    if denom = 0 then 0
    else (∑ i : ι n, w n i * prefixLike (A n i) ψ h * (A n i).prob n t v ψ h) / denom
  prob_nonneg n t v ψ h := by
    dsimp only
    split_ifs with h0
    · exact le_rfl
    · have hden : 0 ≤ ∑ i : ι n, w n i * prefixLike (A n i) ψ h :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (hw n i) (prefixLike_nonneg _ _ _))
      have hnum : 0 ≤ ∑ i : ι n, w n i * prefixLike (A n i) ψ h * (A n i).prob n t v ψ h :=
        Finset.sum_nonneg (fun i _ =>
          mul_nonneg (mul_nonneg (hw n i) (prefixLike_nonneg _ _ _)) ((A n i).prob_nonneg _ _ _ _ _))
      exact div_nonneg hnum hden
  prob_le_one n t v ψ h := by
    dsimp only
    split_ifs with h0
    · norm_num
    · have hden_nonneg : 0 ≤ ∑ i : ι n, w n i * prefixLike (A n i) ψ h :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (hw n i) (prefixLike_nonneg _ _ _))
      have hden_pos : 0 < ∑ i : ι n, w n i * prefixLike (A n i) ψ h :=
        lt_of_le_of_ne hden_nonneg (Ne.symm h0)
      rw [div_le_one hden_pos]
      apply Finset.sum_le_sum
      intro i _
      have hwi : 0 ≤ w n i * prefixLike (A n i) ψ h :=
        mul_nonneg (hw n i) (prefixLike_nonneg _ _ _)
      nlinarith [(A n i).prob_le_one n t v ψ h]

lemma prefixProb_mixAlgN {ι : Nat → Type} [∀ n, Fintype (ι n)]
    (w : (n : Nat) → ι n → ℝ) (hw : ∀ n i, 0 ≤ w n i) (hsum : ∀ n, ∑ i : ι n, w n i = 1)
    (A : (n : Nat) → ι n → RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) :
    ∀ k ≤ n, prefixProb (mixAlgN w hw A) φ π k x =
      ∑ i : ι n, w n i * prefixProb (A n i) φ π k x := by
  intro k
  induction k with
  | zero =>
      intro _
      simp [prefixProb_zero, hsum n]
  | succ k ih =>
      intro hk1
      have hk : k < n := by omega
      rw [prefixProb_succ _ _ _ hk, ih (le_of_lt hk)]
      let Z := ∑ i : ι n, w n i * prefixProb (A n i) φ π k x
      change Z * stepProb (mixAlgN w hw A) φ π ⟨k, hk⟩ x =
        ∑ i : ι n, w n i * prefixProb (A n i) φ π (k + 1) x
      have hlike : ∀ i : ι n,
          prefixLike (A n i) (revealed φ π k) (histOf π x k) = prefixProb (A n i) φ π k x :=
        fun i => prefixLike_eq_prefixProb (A n i) φ π x hk
      have hZ_eq : (∑ i : ι n, w n i * prefixLike (A n i) (revealed φ π k) (histOf π x k)) = Z := by
        apply Finset.sum_congr rfl; intro i _; rw [hlike i]
      by_cases hZ0 : Z = 0
      · rw [hZ0, zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro i _
        have hterm0 : w n i * prefixProb (A n i) φ π k x = 0 := by
          have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
            mul_nonneg (hw n j) (prefixProb_nonneg (A n j) φ π k x))).mp hZ0
          exact hall i (Finset.mem_univ i)
        rw [prefixProb_succ _ _ _ hk, ← mul_assoc, hterm0, zero_mul]
      · unfold stepProb mixAlgN
        simp only [hZ_eq, hZ0, ↓reduceIte]
        cases hx : x (π ⟨k, hk⟩)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hsub : Z * (1 - (∑ i : ι n, w n i * prefixLike (A n i) (revealed φ π k) (histOf π x k) *
              (A n i).prob n k (π ⟨k, hk⟩) (revealed φ π k) (histOf π x k)) / Z) =
              Z - ∑ i : ι n, w n i * prefixProb (A n i) φ π k x *
                (A n i).prob n k (π ⟨k, hk⟩) (revealed φ π k) (histOf π x k) := by
            rw [mul_sub, mul_one, mul_div_cancel₀ _ hZ0]
            congr 1; apply Finset.sum_congr rfl; intro i _; rw [hlike i]
          rw [hsub]
          simp only [Z, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [prefixProb_succ _ _ _ hk]
          unfold stepProb
          simp only [hx, Bool.false_eq_true, ↓reduceIte]
          ring
        · simp only [↓reduceIte]
          rw [mul_div_cancel₀ _ hZ0]
          apply Finset.sum_congr rfl
          intro i _
          rw [hlike i, prefixProb_succ _ _ _ hk]
          unfold stepProb
          simp only [hx, ↓reduceIte]
          ring

lemma runProb_mixAlgN {ι : Nat → Type} [∀ n, Fintype (ι n)]
    (w : (n : Nat) → ι n → ℝ) (hw : ∀ n i, 0 ≤ w n i) (hsum : ∀ n, ∑ i : ι n, w n i = 1)
    (A : (n : Nat) → ι n → RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) :
    runProb (mixAlgN w hw A) φ π x = ∑ i : ι n, w n i * runProb (A n i) φ π x := by
  have h := prefixProb_mixAlgN w hw hsum A φ π x n le_rfl
  simpa [prefixProb_full] using h

lemma romExpected_mixAlgN {ι : Nat → Type} [∀ n, Fintype (ι n)]
    (w : (n : Nat) → ι n → ℝ) (hw : ∀ n i, 0 ≤ w n i) (hsum : ∀ n, ∑ i : ι n, w n i = 1)
    (A : (n : Nat) → ι n → RandOnlineAlg) (n : Nat) (φ : WCNF n) :
    romExpected (mixAlgN w hw A) n φ = ∑ i : ι n, w n i * romExpected (A n i) n φ := by
  unfold romExpected
  simp_rw [expectedFrom_eq_sum, runProb_mixAlgN w hw hsum A]
  have h1 : ∀ π : Equiv.Perm (Fin n),
      (∑ x : Fin n → Bool, (∑ i : ι n, w n i * runProb (A n i) φ π x) * satWeight φ x) =
        ∑ i : ι n, w n i * ∑ x : Fin n → Bool, runProb (A n i) φ π x * satWeight φ x := by
    intro π
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  ring

/-! ### Global Bit-Flip Symmetrization -/

def flipHist {n : Nat} (h : List (Fin n × Bool)) : List (Fin n × Bool) :=
  h.map (fun p => (p.1, !p.2))

/-- Complement algorithm of `A`: runs `A` on bitwise-flipped history and flips the output bit. -/
def flipAlg (A : RandOnlineAlg) : RandOnlineAlg where
  prob n t v ψ h := 1 - A.prob n t v ψ (flipHist h)
  prob_nonneg n t v ψ h := by linarith [A.prob_le_one n t v ψ (flipHist h)]
  prob_le_one n t v ψ h := by linarith [A.prob_nonneg n t v ψ (flipHist h)]

lemma flipHist_histOf {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) (k : Nat) :
    flipHist (histOf π x k) = histOf π (fun v => !x v) k := by
  unfold flipHist histOf
  rw [List.map_map]
  rfl

lemma runProb_flipAlg (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) :
    runProb (flipAlg A) φ π x = runProb A φ π (fun v => !x v) := by
  unfold runProb
  apply Finset.prod_congr rfl
  intro k _
  unfold stepProb flipAlg
  dsimp only
  rw [flipHist_histOf]
  by_cases hx : x (π k) = true <;> simp [hx]

/-- Symmetrized algorithm: with probability `1/2` runs `A`, with probability `1/2` runs `flipAlg A`. -/
noncomputable def symmetrize (A : RandOnlineAlg) : RandOnlineAlg :=
  mixAlgN (ι := fun _ => Bool) (fun _ _ => (1 : ℝ) / 2) (fun _ _ => by norm_num)
    (fun _ b => if b then A else flipAlg A)

lemma runProb_symmetrize (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) :
    runProb (symmetrize A) φ π x =
      (1 / 2 : ℝ) * (runProb A φ π x + runProb A φ π (fun v => !x v)) := by
  unfold symmetrize
  rw [runProb_mixAlgN _ _ (fun _ => by simp)]
  simp [runProb_flipAlg]
  ring

lemma list_map_sum_eq_fin {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i.val] := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
      rw [ih]
      rfl

lemma satWeight_eq_sum_clauses {n : Nat} (φ : WCNF n) (x : Fin n → Bool) :
    satWeight φ x = ∑ i : Fin φ.length, if clauseSat x φ[i.val] then φ[i.val].weight else 0 :=
  list_map_sum_eq_fin φ (fun C => if clauseSat x C then C.weight else 0)

lemma clauseSat_or_not {n : Nat} (x : Fin n → Bool) (C : WClause n) :
    clauseSat x C = true ∨ clauseSat (fun v => !x v) C = true := by
  cases h : C.lits with
  | nil => exact absurd h C.lits_nonempty
  | cons l ls =>
      unfold clauseSat
      rw [h]
      simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq]
      cases hx : x l.var <;> cases hs : l.sign <;> simp

lemma expected_symmetrize_clause_ge_half (A : RandOnlineAlg) {n : Nat} (φ : WCNF n)
    (π : Equiv.Perm (Fin n)) (C : WClause n) :
    (1 / 2 : ℝ) * C.weight ≤
      ∑ x : Fin n → Bool, runProb (symmetrize A) φ π x * (if clauseSat x C then C.weight else 0) := by
  have h1 :
      ∑ x : Fin n → Bool, runProb (symmetrize A) φ π x * (if clauseSat x C then C.weight else 0) =
        ∑ x : Fin n → Bool, runProb A φ π x *
          ((1 / 2 : ℝ) * ((if clauseSat x C then C.weight else 0) +
            (if clauseSat (fun v => !x v) C then C.weight else 0))) := by
    simp_rw [runProb_symmetrize]
    have hsplit :
        ∑ x : Fin n → Bool,
            ((1 / 2 : ℝ) * (runProb A φ π x + runProb A φ π (fun v => !x v))) *
              (if clauseSat x C then C.weight else 0) =
          (∑ x : Fin n → Bool, (1 / 2 : ℝ) * runProb A φ π x * (if clauseSat x C then C.weight else 0)) +
          (∑ x : Fin n → Bool, (1 / 2 : ℝ) * runProb A φ π (fun v => !x v) * (if clauseSat x C then C.weight else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _; ring
    rw [hsplit]
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x v => !x v
        invFun := fun x v => !x v
        left_inv := fun x => by funext v; simp
        right_inv := fun x => by funext v; simp }
    have hbij :
        ∑ x : Fin n → Bool, (1 / 2 : ℝ) * runProb A φ π (fun v => !x v) * (if clauseSat x C then C.weight else 0) =
          ∑ x : Fin n → Bool, (1 / 2 : ℝ) * runProb A φ π x * (if clauseSat (fun v => !x v) C then C.weight else 0) := by
      refine Fintype.sum_equiv e _ _ (fun x => ?_)
      simp [e]
    rw [hbij, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [h1]
  have hsum1 := sum_runProb_eq_one A φ π
  calc
    (1 / 2 : ℝ) * C.weight = ∑ x : Fin n → Bool, runProb A φ π x * ((1 / 2 : ℝ) * C.weight) := by
      rw [← Finset.sum_mul, hsum1, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (runProb_nonneg A φ π x)
      rcases clauseSat_or_not x C with hT | hF
      · rw [hT]; simp only [↓reduceIte]; split_ifs <;> linarith [C.weight_nonneg]
      · rw [hF]; simp only [↓reduceIte]; split_ifs <;> linarith [C.weight_nonneg]

/-! ### Clause Deduplication, Tautologies, and Effective Structure -/

/-- Whether a clause contains both positive and negative literals of some variable. -/
def isTaut {n : Nat} (C : WClause n) : Bool :=
  C.lits.any (fun l => C.lits.any (fun l' => (l.var == l'.var) && (l.sign != l'.sign)))

/-- Set of distinct variables appearing in a clause. -/
def varSet {n : Nat} (C : WClause n) : Finset (Fin n) :=
  (C.lits.map Literal.var).toFinset

/-- For a non-tautological clause, the sign of variable `v` (true iff `(v, true)` appears). -/
def litSign {n : Nat} (C : WClause n) (v : Fin n) : Bool :=
  C.lits.any (fun l => (l.var == v) && l.sign)

lemma varSet_nonempty {n : Nat} (C : WClause n) : (varSet C).Nonempty := by
  cases h : C.lits with
  | nil => exact absurd h C.lits_nonempty
  | cons l ls =>
      exact ⟨l.var, by simp [varSet, h]⟩

lemma clauseSat_of_isTaut {n : Nat} (x : Fin n → Bool) {C : WClause n} (ht : isTaut C = true) :
    clauseSat x C = true := by
  unfold isTaut at ht
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht
  rcases ht with ⟨l, hl, l', hl', hvar, hsign⟩
  unfold clauseSat
  simp only [List.any_eq_true, beq_iff_eq]
  by_cases hx : x l.var = l.sign
  · exact ⟨l, hl, hx⟩
  · refine ⟨l', hl', ?_⟩
    rw [← hvar]
    cases ha : x l.var <;> cases hb : l.sign <;> cases hc : l'.sign <;> simp_all

lemma litSign_spec {n : Nat} {C : WClause n} (hnt : isTaut C = false)
    {l : Literal n} (hl : l ∈ C.lits) :
    litSign C l.var = l.sign := by
  unfold litSign
  cases hs : l.sign
  · rw [Bool.eq_false_iff]
    intro htrue
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at htrue
    rcases htrue with ⟨l', hl', hvar, hs'⟩
    have htaut : isTaut C = true := by
      unfold isTaut
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
      exact ⟨l, hl, l', hl', hvar.symm, by rw [hs, hs']; decide⟩
    rw [htaut] at hnt
    exact Bool.noConfusion hnt
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨l, hl, rfl, hs⟩

lemma clauseSat_iff_varSet {n : Nat} (x : Fin n → Bool) {C : WClause n} (hnt : isTaut C = false) :
    clauseSat x C = true ↔ ∃ v ∈ varSet C, x v = litSign C v := by
  unfold clauseSat varSet
  simp only [List.any_eq_true, beq_iff_eq, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨l, hl, hx⟩
    exact ⟨l.var, ⟨l, hl, rfl⟩, by rw [litSign_spec hnt hl, hx]⟩
  · rintro ⟨v, ⟨l, hl, rfl⟩, hx⟩
    exact ⟨l, hl, by rwa [litSign_spec hnt hl] at hx⟩

/-- Parity target of a 2-clause with distinct variables `u ≠ v`:
`true` if `x u ≠ x v` guarantees satisfaction under both `x` and `!x`, `false` if `x u = x v`. -/
def twoClauseParity {n : Nat} (C : WClause n) (u v : Fin n) : Bool :=
  (litSign C u == litSign C v)

lemma clauseSat_twoClause_symm {n : Nat} (x : Fin n → Bool) {C : WClause n}
    (hnt : isTaut C = false) {u v : Fin n} (_huv : u ≠ v) (hvs : varSet C = {u, v}) :
    ((if clauseSat x C then (1 : ℝ) else 0) + (if clauseSat (fun z => !x z) C then 1 else 0)) / 2 =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * (if (x u != x v) = twoClauseParity C u v then 1 else 0) := by
  have hsat : ∀ y : Fin n → Bool,
      clauseSat y C = true ↔ y u = litSign C u ∨ y v = litSign C v := by
    intro y
    rw [clauseSat_iff_varSet y hnt, hvs]
    simp
  have h1 : clauseSat x C = (decide (x u = litSign C u) || decide (x v = litSign C v)) := by
    apply Bool.eq_iff_iff.mpr
    simp [hsat x]
  have h2 : clauseSat (fun z => !x z) C =
      (decide (!x u = litSign C u) || decide (!x v = litSign C v)) := by
    apply Bool.eq_iff_iff.mpr
    rw [hsat (fun z => !x z)]
    cases x u <;> cases x v <;> cases litSign C u <;> cases litSign C v <;> decide
  rw [h1, h2]
  unfold twoClauseParity
  cases x u <;> cases x v <;> cases litSign C u <;> cases litSign C v <;> norm_num

lemma expected_symmetrize_twoClause (A : RandOnlineAlg) {n : Nat} (φ : WCNF n)
    (π : Equiv.Perm (Fin n)) {C : WClause n} (hnt : isTaut C = false)
    {u v : Fin n} (huv : u ≠ v) (hvs : varSet C = {u, v}) :
    ∑ x : Fin n → Bool, runProb (symmetrize A) φ π x * (if clauseSat x C then C.weight else 0) =
      (1 / 2 : ℝ) * C.weight +
        (1 / 2 : ℝ) * C.weight *
          ∑ x : Fin n → Bool, runProb A φ π x *
            (if (x u != x v) = twoClauseParity C u v then (1 : ℝ) else 0) := by
  have h1 :
      ∑ x : Fin n → Bool, runProb (symmetrize A) φ π x * (if clauseSat x C then C.weight else 0) =
        ∑ x : Fin n → Bool, runProb A φ π x *
          ((((if clauseSat x C then (1 : ℝ) else 0) +
            (if clauseSat (fun z => !x z) C then 1 else 0)) / 2) * C.weight) := by
    simp_rw [runProb_symmetrize]
    have hsplit :
        ∑ x : Fin n → Bool,
            ((1 / 2 : ℝ) * (runProb A φ π x + runProb A φ π (fun z => !x z))) *
              (if clauseSat x C then C.weight else 0) =
          (∑ x : Fin n → Bool, (1 / 2 : ℝ) * runProb A φ π x * (if clauseSat x C then C.weight else 0)) +
          (∑ x : Fin n → Bool, (1 / 2 : ℝ) * runProb A φ π (fun z => !x z) * (if clauseSat x C then C.weight else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _; ring
    rw [hsplit]
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x z => !x z, invFun := fun x z => !x z,
        left_inv := fun x => by funext z; simp, right_inv := fun x => by funext z; simp }
    have hbij :
        ∑ x : Fin n → Bool, (1 / 2 : ℝ) * runProb A φ π (fun z => !x z) * (if clauseSat x C then C.weight else 0) =
          ∑ x : Fin n → Bool, (1 / 2 : ℝ) * runProb A φ π x * (if clauseSat (fun z => !x z) C then C.weight else 0) :=
      Fintype.sum_equiv e _ _ (fun x => by simp [e])
    rw [hbij, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    split_ifs <;> ring
  rw [h1]
  simp_rw [clauseSat_twoClause_symm _ hnt huv hvs]
  have hsum1 := sum_runProb_eq_one A φ π
  calc
    ∑ x : Fin n → Bool, runProb A φ π x *
        (((1 / 2 : ℝ) + (1 / 2 : ℝ) * (if (x u != x v) = twoClauseParity C u v then (1 : ℝ) else 0)) * C.weight)
      = (∑ x : Fin n → Bool, runProb A φ π x * ((1 / 2 : ℝ) * C.weight)) +
        (∑ x : Fin n → Bool, (1 / 2 : ℝ) * C.weight *
          (runProb A φ π x * (if (x u != x v) = twoClauseParity C u v then (1 : ℝ) else 0))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
    _ = (1 / 2 : ℝ) * C.weight +
          (1 / 2 : ℝ) * C.weight *
            ∑ x : Fin n → Bool, runProb A φ π x *
              (if (x u != x v) = twoClauseParity C u v then (1 : ℝ) else 0) := by
        rw [← Finset.sum_mul, hsum1, one_mul, ← Finset.mul_sum]


/- ========================================================================= -/
/- proofs/dev/Part2a_DGCore.lean -/
/- ========================================================================= -/




/-! ### Part 2a: Online Double Greedy (`algDG`), Exact Potential Identity -/

def isSatByHist {n : Nat} (h : List (Fin n × Bool)) (C : WClause n) : Bool :=
  h.any (fun p => C.lits.any (fun l => (l.var == p.1) && (l.sign == p.2)))

def isUndecAt {n : Nat} (h : List (Fin n × Bool)) (C : WClause n) : Bool :=
  !isTaut C && !isSatByHist h C

def isUnitAt {n : Nat} (h : List (Fin n × Bool)) (v : Fin n) (C : WClause n) : Bool :=
  isUndecAt h C && decide (v ∈ varSet C) &&
    decide (∀ u ∈ varSet C, u = v ∨ u ∈ h.map Prod.fst)

noncomputable def fWeight {n : Nat} (h : List (Fin n × Bool)) (v : Fin n) (s : Bool)
    (ψ : WCNF n) : ℝ :=
  (ψ.map (fun C =>
    if isUndecAt h C && decide (v ∈ varSet C) && (litSign C v == s) then C.weight else 0)).sum

noncomputable def tWeight {n : Nat} (h : List (Fin n × Bool)) (v : Fin n) (s : Bool)
    (ψ : WCNF n) : ℝ :=
  (ψ.map (fun C =>
    if isUnitAt h v C && (litSign C v == s) then C.weight else 0)).sum

lemma fWeight_nonneg {n : Nat} (h : List (Fin n × Bool)) (v : Fin n) (s : Bool) (ψ : WCNF n) :
    0 ≤ fWeight h v s ψ := by
  unfold fWeight
  rw [list_map_sum_eq_fin]
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact (ψ[i.val]).weight_nonneg
  · exact le_rfl

lemma tWeight_nonneg {n : Nat} (h : List (Fin n × Bool)) (v : Fin n) (s : Bool) (ψ : WCNF n) :
    0 ≤ tWeight h v s ψ := by
  unfold tWeight
  rw [list_map_sum_eq_fin]
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact (ψ[i.val]).weight_nonneg
  · exact le_rfl

lemma tWeight_le_fWeight {n : Nat} (h : List (Fin n × Bool)) (v : Fin n) (s : Bool) (ψ : WCNF n) :
    tWeight h v s ψ ≤ fWeight h v s ψ := by
  unfold tWeight fWeight
  rw [list_map_sum_eq_fin, list_map_sum_eq_fin]
  apply Finset.sum_le_sum
  intro i _
  cases h1 : (isUnitAt h v ψ[i.val] && (litSign ψ[i.val] v == s))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact (ψ[i.val]).weight_nonneg
    · exact le_rfl
  · have h2 : (isUndecAt h ψ[i.val] && decide (v ∈ varSet ψ[i.val]) && (litSign ψ[i.val] v == s)) = true := by
      unfold isUnitAt at h1
      simp only [Bool.and_eq_true] at h1 ⊢
      exact ⟨⟨h1.1.1.1, h1.1.1.2⟩, h1.2⟩
    simp [h2]

/-- Online Double Greedy (Buchbinder-Feldman-Naor-Schwartz / Poloczek-van Zuylen), stripping tautologies. -/
noncomputable def algDG : RandOnlineAlg where
  prob _ _ v ψ h :=
    let a := max 0 (fWeight h v true ψ - tWeight h v false ψ)
    let b := max 0 (fWeight h v false ψ - tWeight h v true ψ)
    if a + b = 0 then (1 / 2 : ℝ) else a / (a + b)
  prob_nonneg _ _ v ψ h := by
    dsimp only
    split_ifs
    · norm_num
    · exact div_nonneg (le_max_left 0 _) (add_nonneg (le_max_left 0 _) (le_max_left 0 _))
  prob_le_one _ _ v ψ h := by
    dsimp only
    split_ifs with h0
    · norm_num
    · have ha : 0 ≤ max 0 (fWeight h v true ψ - tWeight h v false ψ) := le_max_left 0 _
      have hb : 0 ≤ max 0 (fWeight h v false ψ - tWeight h v true ψ) := le_max_left 0 _
      have hpos : 0 < max 0 (fWeight h v true ψ - tWeight h v false ψ) +
          max 0 (fWeight h v false ψ - tWeight h v true ψ) :=
        lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
      rw [div_le_one hpos]
      linarith

lemma list_filter_map_sum_eq {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ)
    (hzero : ∀ a ∈ l, p a = false → f a = 0) :
    ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      cases hp : p a
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        rw [hzero a (by simp) hp, zero_add]
        exact ih (fun b hb => hzero b (by simp [hb]))
      · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.sum_cons]
        rw [ih (fun b hb => hzero b (by simp [hb]))]

lemma fWeight_revealed {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) (k : Fin n)
    (h : List (Fin n × Bool)) (s : Bool) :
    fWeight h (π k) s (revealed φ π k.val) = fWeight h (π k) s φ := by
  unfold fWeight revealed
  apply list_filter_map_sum_eq
  intro C _ hfalse
  have hnotmem : π k ∉ varSet C := by
    intro hmem
    unfold varSet at hmem
    simp only [List.mem_toFinset, List.mem_map] at hmem
    rcases hmem with ⟨l, hl, hvar⟩
    have htrue : C.lits.any (fun l => decide ((π.symm l.var).val ≤ k.val)) = true := by
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨l, hl, by rw [hvar, Equiv.symm_apply_apply]⟩
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  simp [hnotmem]

lemma tWeight_revealed {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) (k : Fin n)
    (h : List (Fin n × Bool)) (s : Bool) :
    tWeight h (π k) s (revealed φ π k.val) = tWeight h (π k) s φ := by
  unfold tWeight revealed
  apply list_filter_map_sum_eq
  intro C _ hfalse
  have hnotmem : π k ∉ varSet C := by
    intro hmem
    unfold varSet at hmem
    simp only [List.mem_toFinset, List.mem_map] at hmem
    rcases hmem with ⟨l, hl, hvar⟩
    have htrue : C.lits.any (fun l => decide ((π.symm l.var).val ≤ k.val)) = true := by
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨l, hl, by rw [hvar, Equiv.symm_apply_apply]⟩
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  simp [isUnitAt, hnotmem]

/-! ### Exact Pointwise Algebraic Bounds for Double Greedy -/

noncomputable def dgProb (fG fB tG tB : ℝ) : ℝ :=
  let a := max 0 (fG - tB)
  let b := max 0 (fB - tG)
  if a + b = 0 then (1 / 2 : ℝ) else a / (a + b)

noncomputable def dgSlack (fG fB tG tB : ℝ) : ℝ :=
  let A := fG - tB
  let B := fB - tG
  let p := dgProb fG fB tG tB
  p * A + (1 - p) * (B - 2 * A)

lemma dgProb_swap (fG fB tG tB : ℝ) :
    dgProb fB fG tB tG = 1 - dgProb fG fB tG tB := by
  unfold dgProb
  dsimp only
  set a := max 0 (fG - tB)
  set b := max 0 (fB - tG)
  have hcomm : b + a = a + b := add_comm b a
  rw [hcomm]
  split_ifs with h0
  · norm_num
  · field_simp [h0]
    ring

lemma dgSlack_nonneg {fG fB tG tB : ℝ} (htG : tG ≤ fG) (htB : tB ≤ fB) :
    0 ≤ dgSlack fG fB tG tB := by
  unfold dgSlack dgProb
  dsimp only
  set A := fG - tB
  set B := fB - tG
  have hAB : 0 ≤ A + B := by linarith
  by_cases hA : 0 ≤ A
  · by_cases hB : 0 ≤ B
    · have ha : max 0 A = A := max_eq_right hA
      have hb : max 0 B = B := max_eq_right hB
      rw [ha, hb]
      split_ifs with h0
      · have hA0 : A = 0 := by linarith
        have hB0 : B = 0 := by linarith
        simp [hA0, hB0]
      · have hpos : 0 < A + B := lt_of_le_of_ne (by linarith) (Ne.symm h0)
        have hsq : A / (A + B) * A + (1 - A / (A + B)) * (B - 2 * A) = (A - B) ^ 2 / (A + B) := by
          field_simp [h0]; ring
        rw [hsq]
        exact div_nonneg (sq_nonneg _) (le_of_lt hpos)
    · push Not at hB
      have hApos : 0 < A := by linarith
      have ha : max 0 A = A := max_eq_right (le_of_lt hApos)
      have hb : max 0 B = 0 := max_eq_left (le_of_lt hB)
      rw [ha, hb, add_zero]
      have hne : A ≠ 0 := ne_of_gt hApos
      simp [hne, le_of_lt hApos]
  · push Not at hA
    have hBpos : 0 < B := by linarith
    have ha : max 0 A = 0 := max_eq_left (le_of_lt hA)
    have hb : max 0 B = B := max_eq_right (le_of_lt hBpos)
    rw [ha, hb, zero_add]
    have hne : B ≠ 0 := ne_of_gt hBpos
    simp [hne]
    linarith

lemma dg_double_true_slack {fG fB tG tB dG : ℝ}
    (htG : tG ≤ fG) (htB : tB ≤ fB) (hdG0 : 0 ≤ dG) (hdG : dG ≤ fG - tG) :
    (1 / 4 : ℝ) * dG ≤ 2 * (1 - dgProb fG fB tG tB) * dG + dgSlack fG fB tG tB := by
  by_cases hp : dgProb fG fB tG tB ≤ 3 / 4
  · have hs := dgSlack_nonneg htG htB
    nlinarith
  · push Not at hp
    have hp1 : dgProb fG fB tG tB ≤ 1 := by
      unfold dgProb; dsimp only
      split_ifs with h0
      · norm_num
      · have ha : 0 ≤ max 0 (fG - tB) := le_max_left 0 _
        have hb : 0 ≤ max 0 (fB - tG) := le_max_left 0 _
        have hpos : 0 < max 0 (fG - tB) + max 0 (fB - tG) := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
        rw [div_le_one hpos]; linarith
    suffices hS : (1 / 4 : ℝ) * dG ≤ dgSlack fG fB tG tB by nlinarith
    unfold dgProb at hp
    unfold dgSlack dgProb
    dsimp only at hp ⊢
    set A := fG - tB
    set B := fB - tG
    have hAB : dG ≤ A + B := by linarith
    by_cases hA : 0 ≤ A
    · by_cases hB : 0 ≤ B
      · have ha : max 0 A = A := max_eq_right hA
        have hb : max 0 B = B := max_eq_right hB
        rw [ha, hb] at hp ⊢
        split_ifs at hp ⊢ with h0
        · linarith
        · have hpos : 0 < A + B := lt_of_le_of_ne (by linarith) (Ne.symm h0)
          have hAgt : 3 / 4 * (A + B) < A := by
            have := (lt_div_iff₀ hpos).mp hp; linarith
          have hdiff : (1 / 2 : ℝ) * (A + B) ≤ A - B := by linarith
          have hsq : A / (A + B) * A + (1 - A / (A + B)) * (B - 2 * A) = (A - B) ^ 2 / (A + B) := by
            field_simp [h0]; ring
          rw [hsq, le_div_iff₀ hpos]
          nlinarith
      · push Not at hB
        have hApos : 0 < A := by linarith
        have ha : max 0 A = A := max_eq_right (le_of_lt hApos)
        have hb : max 0 B = 0 := max_eq_left (le_of_lt hB)
        rw [ha, hb, add_zero]
        have hne : A ≠ 0 := ne_of_gt hApos
        simp only [hne, ↓reduceIte, div_self hne, one_mul, sub_self, zero_mul, add_zero]
        linarith
    · push Not at hA
      have hBpos : 0 < B := by linarith
      have ha : max 0 A = 0 := max_eq_left (le_of_lt hA)
      have hb : max 0 B = B := max_eq_right (le_of_lt hBpos)
      rw [ha, hb, zero_add] at hp
      have hne : B ≠ 0 := ne_of_gt hBpos
      simp [hne] at hp
      linarith

lemma dg_abs_diff_le {fG fB tG tB : ℝ} (htG : tG ≤ fG) (htB : tB ≤ fB) :
    let A := fG - tB
    let B := fB - tG
    let p := dgProb fG fB tG tB
    let S := dgSlack fG fB tG tB
    let balW := if |p - 1 / 2| ≤ 1 / 4 then A + B else 0
    |A - B| ≤ 2 * S + Real.sqrt (S * balW) ∧
      2 * |p - 1 / 2| * (A + B) ≤ 2 * S + Real.sqrt (S * balW) := by
  dsimp only
  set A := fG - tB with hAdef
  set B := fB - tG with hBdef
  set p := dgProb fG fB tG tB
  set S := dgSlack fG fB tG tB
  have hAB : 0 ≤ A + B := by linarith
  have hS0 : 0 ≤ S := dgSlack_nonneg htG htB
  have hsqrt0 : 0 ≤ Real.sqrt (S * (if |p - 1 / 2| ≤ 1 / 4 then A + B else 0)) := Real.sqrt_nonneg _
  by_cases hA : 0 ≤ A
  · by_cases hB : 0 ≤ B
    · have hp_def : p = if A + B = 0 then 1 / 2 else A / (A + B) := by
        change (if max 0 A + max 0 B = 0 then (1 / 2 : ℝ) else max 0 A / (max 0 A + max 0 B)) = _
        rw [max_eq_right hA, max_eq_right hB]
      by_cases h0 : A + B = 0
      · have hA0 : A = 0 := by linarith
        have hB0 : B = 0 := by linarith
        have hp12 : p = 1 / 2 := by simp [hp_def, h0]
        have hS_zero : S = 0 := by
          change p * A + (1 - p) * (B - 2 * A) = 0
          rw [hA0, hB0]; ring
        rw [hA0, hB0, hp12, hS_zero]; norm_num
      · have hpos : 0 < A + B := lt_of_le_of_ne hAB (Ne.symm h0)
        have hp_eq : p = A / (A + B) := by simp [hp_def, h0]
        have hS_eq : S = (A - B) ^ 2 / (A + B) := by
          change p * A + (1 - p) * (B - 2 * A) = (A - B) ^ 2 / (A + B)
          rw [hp_eq]; field_simp [h0]; ring
        have h2p : 2 * |p - 1 / 2| * (A + B) = |A - B| := by
          rw [hp_eq]
          have hsub : A / (A + B) - 1 / 2 = (A - B) / (2 * (A + B)) := by
            field_simp [h0]; ring
          rw [hsub, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (A + B))]
          field_simp [h0]
        rw [h2p]
        suffices h : |A - B| ≤ 2 * S + Real.sqrt (S * (if |p - 1 / 2| ≤ 1 / 4 then A + B else 0)) by
          exact ⟨h, h⟩
        by_cases hbal : |p - 1 / 2| ≤ 1 / 4
        · simp only [hbal, ↓reduceIte]
          have hmul : S * (A + B) = (A - B) ^ 2 := by
            rw [hS_eq, div_mul_cancel₀ _ h0]
          rw [hmul, Real.sqrt_sq_eq_abs]
          linarith
        · push Not at hbal
          have hgt : (1 / 2 : ℝ) * (A + B) < |A - B| := by
            have := mul_lt_mul_of_pos_right hbal hpos
            linarith [h2p]
          have hS_ge : (1 / 2 : ℝ) * |A - B| ≤ S := by
            rw [hS_eq, le_div_iff₀ hpos]
            have hsq : |A - B| ^ 2 = (A - B) ^ 2 := sq_abs _
            nlinarith [abs_nonneg (A - B)]
          linarith
    · push Not at hB
      have hApos : 0 < A := by linarith
      have hp1 : p = 1 := by
        change (if max 0 A + max 0 B = 0 then (1 / 2 : ℝ) else max 0 A / (max 0 A + max 0 B)) = 1
        rw [max_eq_right (le_of_lt hApos), max_eq_left (le_of_lt hB), add_zero]
        simp [ne_of_gt hApos]
      have hS_eq : S = A := by
        change p * A + (1 - p) * (B - 2 * A) = A
        rw [hp1]; ring
      have hdiff : |A - B| = A - B := abs_of_pos (by linarith)
      have hp_abs : |p - 1 / 2| = 1 / 2 := by rw [hp1]; norm_num
      constructor
      · linarith
      · rw [hp_abs]; linarith [Real.sqrt_nonneg (S * if (1 / 2 : ℝ) ≤ 1 / 4 then A + B else 0)]
  · push Not at hA
    have hBpos : 0 < B := by linarith
    have hp0 : p = 0 := by
      change (if max 0 A + max 0 B = 0 then (1 / 2 : ℝ) else max 0 A / (max 0 A + max 0 B)) = 0
      rw [max_eq_left (le_of_lt hA), max_eq_right (le_of_lt hBpos), zero_add]
      simp [ne_of_gt hBpos]
    have hS_eq : S = B - 2 * A := by
      change p * A + (1 - p) * (B - 2 * A) = B - 2 * A
      rw [hp0]; ring
    have hdiff : |A - B| = B - A := by
      rw [abs_of_neg (by linarith)]; ring
    have hp_abs : |p - 1 / 2| = 1 / 2 := by rw [hp0]; norm_num
    constructor
    · linarith
    · rw [hp_abs]; linarith [Real.sqrt_nonneg (S * if (1 / 2 : ℝ) ≤ 1 / 4 then A + B else 0)]

/-! ### Conditional Step-Expectation Identity for Any `RandOnlineAlg` -/

lemma sum_suffixProb_eq_one (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) :
    ∀ (r k : Nat), r + k = n → ∀ (y : Fin n → Bool),
      ∑ x ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val < k → x (π j) = y (π j)),
        suffixProb A φ π k x = 1
  | 0, k, hrk, y => by
      have hkn : k = n := by omega
      subst k
      have huniq :
          (Finset.univ : Finset (Fin n → Bool)).filter
              (fun x => ∀ j : Fin n, j.val < n → x (π j) = y (π j)) = {y} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; funext v; simpa using h (π.symm v) (π.symm v).isLt
        · rintro rfl j _; rfl
      rw [huniq, Finset.sum_singleton]
      unfold suffixProb
      have hempty : (Finset.univ : Finset (Fin n)).filter (fun j => n ≤ j.val) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact not_le_of_gt j.isLt
      rw [hempty, Finset.prod_empty]
  | r + 1, k, hrk, y => by
      have hkn : k < n := by omega
      let v := π ⟨k, hkn⟩
      let yT : Fin n → Bool := Function.update y v true
      let yF : Fin n → Bool := Function.update y v false
      have hne_of_lt : ∀ j : Fin n, j.val < k → π j ≠ v := by
        intro j hj heq
        have h1 : j = ⟨k, hkn⟩ := π.injective heq
        have h2 : j.val = k := congrArg Fin.val h1
        omega
      let S := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val < k → x (π j) = y (π j))
      let ST := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val < k + 1 → x (π j) = yT (π j))
      let SF := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val < k + 1 → x (π j) = yF (π j))
      have hST_eq : ST = S.filter (fun x => x v = true) := by
        ext x; simp only [ST, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; refine ⟨fun j hj => ?_, ?_⟩
          · simpa [yT, hne_of_lt j hj] using h j (Nat.lt_succ_of_lt hj)
          · simpa [yT, v] using h ⟨k, hkn⟩ (Nat.lt_succ_self k)
        · rintro ⟨hpre, hv⟩ j hj
          by_cases hjk : j.val < k
          · simpa [yT, hne_of_lt j hjk] using hpre j hjk
          · have hjeq : j = ⟨k, hkn⟩ := Fin.ext (by dsimp; omega); subst hjeq; simpa [yT, v] using hv
      have hSF_eq : SF = S.filter (fun x => x v = false) := by
        ext x; simp only [SF, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; refine ⟨fun j hj => ?_, ?_⟩
          · simpa [yF, hne_of_lt j hj] using h j (Nat.lt_succ_of_lt hj)
          · simpa [yF, v] using h ⟨k, hkn⟩ (Nat.lt_succ_self k)
        · rintro ⟨hpre, hv⟩ j hj
          by_cases hjk : j.val < k
          · simpa [yF, hne_of_lt j hjk] using hpre j hjk
          · have hjeq : j = ⟨k, hkn⟩ := Fin.ext (by dsimp; omega); subst hjeq; simpa [yF, v] using hv
      have hpart : S = ST ∪ SF := by
        rw [hST_eq, hSF_eq]; ext x; simp only [Finset.mem_union, Finset.mem_filter]; cases x v <;> simp
      have hdisj : Disjoint ST SF := by
        rw [hST_eq, hSF_eq, Finset.disjoint_left]; intro x hxT hxF
        simp only [Finset.mem_filter] at hxT hxF; rw [hxT.2] at hxF; exact Bool.noConfusion hxF.2
      have hsuf_split : ∀ x : Fin n → Bool,
          suffixProb A φ π k x = stepProb A φ π ⟨k, hkn⟩ x * suffixProb A φ π (k + 1) x := by
        intro x; unfold suffixProb
        have hset : (Finset.univ : Finset (Fin n)).filter (fun j => k ≤ j.val) =
            insert ⟨k, hkn⟩ ((Finset.univ : Finset (Fin n)).filter (fun j => k + 1 ≤ j.val)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        rw [hset, Finset.prod_insert]; simp
      change ∑ x ∈ S, suffixProb A φ π k x = 1
      rw [hpart, Finset.sum_union hdisj]
      have h1 : ∑ x ∈ ST, suffixProb A φ π k x =
          A.prob n k v (revealed φ π k) (histOf π y k) * ∑ x ∈ ST, suffixProb A φ π (k + 1) x := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x hx
        rw [hST_eq, Finset.mem_filter] at hx
        have hpre_eq : histOf π x k = histOf π y k := histOf_congr π (Finset.mem_filter.mp hx.1).2
        rw [hsuf_split x]; unfold stepProb; simp only [v] at hx ⊢; rw [hx.2, hpre_eq]; simp
      have h2 : ∑ x ∈ SF, suffixProb A φ π k x =
          (1 - A.prob n k v (revealed φ π k) (histOf π y k)) * ∑ x ∈ SF, suffixProb A φ π (k + 1) x := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x hx
        rw [hSF_eq, Finset.mem_filter] at hx
        have hpre_eq : histOf π x k = histOf π y k := histOf_congr π (Finset.mem_filter.mp hx.1).2
        rw [hsuf_split x]; unfold stepProb; simp only [v] at hx ⊢; rw [hx.2, hpre_eq]; simp
      rw [h1, h2, sum_suffixProb_eq_one A φ π r (k + 1) (by omega) yT,
        sum_suffixProb_eq_one A φ π r (k + 1) (by omega) yF]
      ring

lemma runProb_eq_prefix_mul_suffix (A : RandOnlineAlg) {n : Nat} (φ : WCNF n)
    (π : Equiv.Perm (Fin n)) (k : Nat) (x : Fin n → Bool) :
    runProb A φ π x = prefixProb A φ π k x * suffixProb A φ π k x := by
  unfold runProb prefixProb suffixProb
  rw [← Finset.prod_union]
  · congr 1
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  · rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

lemma expect_cond_step (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n))
    (k : Fin n) (g : (Fin n → Bool) → ℝ)
    (hdep : ∀ x y : Fin n → Bool, (∀ j : Fin n, j.val ≤ k.val → x (π j) = y (π j)) → g x = g y) :
    ∑ x : Fin n → Bool, runProb A φ π x * g x =
      ∑ x : Fin n → Bool, runProb A φ π x *
        (let p := A.prob n k.val (π k) (revealed φ π k.val) (histOf π x k.val)
         p * g (Function.update x (π k) true) + (1 - p) * g (Function.update x (π k) false)) := by
  let proj : (Fin n → Bool) → (Fin n → Bool) :=
    fun x v => if (π.symm v).val < k.val then x v else false
  have hfiber_sum : ∀ y : Fin n → Bool, ∀ f : (Fin n → Bool) → ℝ,
      (∀ x : Fin n → Bool, (∀ j : Fin n, j.val ≤ k.val → x (π j) = y (π j)) → f x = f y) →
      ∑ x ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val ≤ k.val → x (π j) = y (π j)),
        runProb A φ π x * f x = prefixProb A φ π (k.val + 1) y * f y := by
    intro y f hf
    have heq : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)).filter
        (fun x => ∀ j : Fin n, j.val ≤ k.val → x (π j) = y (π j)),
        runProb A φ π x * f x = (prefixProb A φ π (k.val + 1) y * f y) * suffixProb A φ π (k.val + 1) x := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [runProb_eq_prefix_mul_suffix A φ π (k.val + 1) x, hf x hx]
      have hpre : prefixProb A φ π (k.val + 1) x = prefixProb A φ π (k.val + 1) y := by
        unfold prefixProb
        apply Finset.prod_congr rfl
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        unfold stepProb
        have hhist : histOf π x j.val = histOf π y j.val := histOf_congr π (fun i hi => hx i (by omega))
        rw [hhist, hx j (by omega)]
      rw [hpre]; ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    have hsuf := sum_suffixProb_eq_one A φ π (n - (k.val + 1)) (k.val + 1) (by omega) y
    have hfilt_eq :
        (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val ≤ k.val → x (π j) = y (π j)) =
        (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val < k.val + 1 → x (π j) = y (π j)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    rw [hfilt_eq, hsuf, mul_one]
  let rhsFn : (Fin n → Bool) → ℝ := fun x =>
    let p := A.prob n k.val (π k) (revealed φ π k.val) (histOf π x k.val)
    p * g (Function.update x (π k) true) + (1 - p) * g (Function.update x (π k) false)
  have hrhs_dep : ∀ x y : Fin n → Bool, (∀ j : Fin n, j.val < k.val → x (π j) = y (π j)) →
      rhsFn x = rhsFn y := by
    intro x y hxy
    unfold rhsFn
    have hh : histOf π x k.val = histOf π y k.val := histOf_congr π hxy
    rw [hh]
    have hT : g (Function.update x (π k) true) = g (Function.update y (π k) true) := by
      apply hdep; intro j hj
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : π j ≠ π k := fun h => hjk (π.injective h)
        have hlt : j.val < k.val := lt_of_le_of_ne hj (fun h => hjk (Fin.ext h))
        simp [hne, hxy j hlt]
    have hF : g (Function.update x (π k) false) = g (Function.update y (π k) false) := by
      apply hdep; intro j hj
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : π j ≠ π k := fun h => hjk (π.injective h)
        have hlt : j.val < k.val := lt_of_le_of_ne hj (fun h => hjk (Fin.ext h))
        simp [hne, hxy j hlt]
    rw [hT, hF]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := proj) (fun _ _ => Finset.mem_univ _)]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := proj) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : ∃ x0 : Fin n → Bool, proj x0 = y
  · rcases hy with ⟨x0, rfl⟩
    let S := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => proj x = proj x0)
    have hS_eq : S = (Finset.univ : Finset (Fin n → Bool)).filter
        (fun x => ∀ j : Fin n, j.val < k.val → x (π j) = x0 (π j)) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h j hj
        have h1 := congrFun h (π j)
        dsimp only [proj] at h1
        simp only [Equiv.symm_apply_apply, hj, ↓reduceIte] at h1
        exact h1
      · intro h
        funext v
        dsimp only [proj]
        split_ifs with hv
        · simpa using h (π.symm v) hv
        · rfl
    have hlhs : ∑ x ∈ S, runProb A φ π x * rhsFn x = prefixProb A φ π k.val x0 * rhsFn x0 := by
      rw [hS_eq]
      have hcongr : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)).filter
          (fun x => ∀ j : Fin n, j.val < k.val → x (π j) = x0 (π j)),
          runProb A φ π x * rhsFn x = (prefixProb A φ π k.val x0 * rhsFn x0) * suffixProb A φ π k.val x := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [runProb_eq_prefix_mul_suffix A φ π k.val x, hrhs_dep x x0 hx]
        have hpre : prefixProb A φ π k.val x = prefixProb A φ π k.val x0 := by
          unfold prefixProb
          apply Finset.prod_congr rfl
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          unfold stepProb
          rw [histOf_congr π (fun i hi => hx i (lt_trans hi hj)), hx j hj]
        rw [hpre]; ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
        sum_suffixProb_eq_one A φ π (n - k.val) k.val (by omega) x0, mul_one]
    let yT := Function.update x0 (π k) true
    let yF := Function.update x0 (π k) false
    have hST_eq : S.filter (fun x => x (π k) = true) =
        (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val ≤ k.val → x (π j) = yT (π j)) := by
      rw [hS_eq]; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpre, hv⟩ j hj
        by_cases hjk : j = k
        · subst hjk; simp [yT, hv]
        · have hne : π j ≠ π k := fun h => hjk (π.injective h)
          have hlt : j.val < k.val := lt_of_le_of_ne hj (fun h => hjk (Fin.ext h))
          simp [yT, hne, hpre j hlt]
      · intro h; refine ⟨fun j hj => ?_, ?_⟩
        · have hne : π j ≠ π k := fun heq => by have := congrArg Fin.val (π.injective heq); omega
          simpa [yT, hne] using h j (le_of_lt hj)
        · simpa [yT] using h k le_rfl
    have hSF_eq : S.filter (fun x => x (π k) = false) =
        (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val ≤ k.val → x (π j) = yF (π j)) := by
      rw [hS_eq]; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpre, hv⟩ j hj
        by_cases hjk : j = k
        · subst hjk; simp [yF, hv]
        · have hne : π j ≠ π k := fun h => hjk (π.injective h)
          have hlt : j.val < k.val := lt_of_le_of_ne hj (fun h => hjk (Fin.ext h))
          simp [yF, hne, hpre j hlt]
      · intro h; refine ⟨fun j hj => ?_, ?_⟩
        · have hne : π j ≠ π k := fun heq => by have := congrArg Fin.val (π.injective heq); omega
          simpa [yF, hne] using h j (le_of_lt hj)
        · simpa [yF] using h k le_rfl
    have hpart : S = S.filter (fun x => x (π k) = true) ∪ S.filter (fun x => x (π k) = false) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]; cases x (π k) <;> simp
    have hdisj : Disjoint (S.filter (fun x => x (π k) = true)) (S.filter (fun x => x (π k) = false)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; exact Bool.noConfusion h2.2
    change ∑ x ∈ S, runProb A φ π x * rhsFn x = ∑ x ∈ S, runProb A φ π x * g x
    rw [hlhs, hpart, Finset.sum_union hdisj, hST_eq, hSF_eq]
    rw [hfiber_sum yT g (fun x hx => hdep x yT hx), hfiber_sum yF g (fun x hx => hdep x yF hx)]
    rw [prefixProb_succ A φ π k.isLt yT, prefixProb_succ A φ π k.isLt yF]
    have hpreT : prefixProb A φ π k.val yT = prefixProb A φ π k.val x0 := by
      unfold prefixProb; apply Finset.prod_congr rfl; intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne : π j ≠ π k := fun heq => by have := congrArg Fin.val (π.injective heq); omega
      unfold stepProb
      have hh : histOf π yT j.val = histOf π x0 j.val := histOf_congr π (fun i hi => by
        have hnei : π i ≠ π k := fun heq => by have := congrArg Fin.val (π.injective heq); omega
        simp [yT, hnei])
      simp [hh, yT, hne]
    have hpreF : prefixProb A φ π k.val yF = prefixProb A φ π k.val x0 := by
      unfold prefixProb; apply Finset.prod_congr rfl; intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne : π j ≠ π k := fun heq => by have := congrArg Fin.val (π.injective heq); omega
      unfold stepProb
      have hh : histOf π yF j.val = histOf π x0 j.val := histOf_congr π (fun i hi => by
        have hnei : π i ≠ π k := fun heq => by have := congrArg Fin.val (π.injective heq); omega
        simp [yF, hnei])
      simp [hh, yF, hne]
    have hhT : histOf π yT k.val = histOf π x0 k.val := histOf_congr π (fun i hi => by
      have hnei : π i ≠ π k := fun heq => by have := congrArg Fin.val (π.injective heq); omega
      simp [yT, hnei])
    have hhF : histOf π yF k.val = histOf π x0 k.val := histOf_congr π (fun i hi => by
      have hnei : π i ≠ π k := fun heq => by have := congrArg Fin.val (π.injective heq); omega
      simp [yF, hnei])
    rw [hpreT, hpreF]
    unfold stepProb rhsFn
    simp only [hhT, hhF, yT, yF, Function.update_self, ↓reduceIte, Bool.false_eq_true]
    ring
  · push Not at hy
    have hempty : (Finset.univ : Finset (Fin n → Bool)).filter (fun x => proj x = y) = ∅ := by
      ext x; simp [hy x]
    simp [hempty]

/-! ### Exact `X, Y, Z` Potential Telescoping for `algDG` -/

def cX {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) (k : Nat) (C : WClause n) : Bool :=
  decide (∃ j : Fin n, j.val < k ∧ π j ∈ varSet C ∧ x (π j) = litSign C (π j))

def cY {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) (k : Nat) (C : WClause n) : Bool :=
  cX π x k C || decide (∃ j : Fin n, k ≤ j.val ∧ π j ∈ varSet C)

def cZ {n : Nat} (σ : Fin n → Bool) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool)
    (k : Nat) (C : WClause n) : Bool :=
  cX π x k C || decide (∃ j : Fin n, k ≤ j.val ∧ π j ∈ varSet C ∧ σ (π j) = litSign C (π j))

lemma isSatByHist_histOf_iff {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool)
    {k : Nat} (hk : k ≤ n) {C : WClause n} (hnt : isTaut C = false) :
    isSatByHist (histOf π x k) C = cX π x k C := by
  apply Bool.eq_iff_iff.mpr
  unfold isSatByHist cX
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, l, hl, hvar, hsign⟩
    have hp_mem := List.mem_iff_getElem.mp hp
    rcases hp_mem with ⟨m, hm, hp_eq⟩
    have hm_k : m < k := by rw [histOf_length π x hk] at hm; exact hm
    have hget := histOf_getElem π x hm_k hk
    have hp1 : p.1 = π ⟨m, lt_of_lt_of_le hm_k hk⟩ := by rw [← hp_eq, hget]
    have hp2 : p.2 = x (π ⟨m, lt_of_lt_of_le hm_k hk⟩) := by rw [← hp_eq, hget]
    refine ⟨⟨m, lt_of_lt_of_le hm_k hk⟩, hm_k, ?_, ?_⟩
    · unfold varSet; simp only [List.mem_toFinset, List.mem_map]
      exact ⟨l, hl, by rw [hvar, hp1]⟩
    · rw [← hp2, ← hsign, ← hp1, ← hvar, litSign_spec hnt hl]
  · rintro ⟨j, hjk, hmem, hx⟩
    unfold varSet at hmem
    simp only [List.mem_toFinset, List.mem_map] at hmem
    rcases hmem with ⟨l, hl, hvar⟩
    refine ⟨(π j, x (π j)), ?_, l, hl, hvar, ?_⟩
    · rw [List.mem_iff_getElem]
      refine ⟨j.val, by rw [histOf_length π x hk]; exact hjk, ?_⟩
      simpa using histOf_getElem π x hjk hk
    · rw [← hvar, ← litSign_spec hnt hl, hvar, hx]

lemma isUnitAt_histOf_iff {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool)
    (k : Fin n) {C : WClause n} (hnt : isTaut C = false) :
    isUnitAt (histOf π x k.val) (π k) C = true ↔
      cX π x k.val C = false ∧ π k ∈ varSet C ∧ ¬ ∃ j : Fin n, k.val + 1 ≤ j.val ∧ π j ∈ varSet C := by
  unfold isUnitAt isUndecAt
  rw [hnt, isSatByHist_histOf_iff π x (le_of_lt k.isLt) hnt]
  simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hX, hmem⟩, hall⟩
    refine ⟨hX, hmem, ?_⟩
    rintro ⟨j, hj, hjmem⟩
    rcases hall (π j) hjmem with heq | hprev
    · have := congrArg Fin.val (π.injective heq); omega
    · have hlt := (mem_histOf_map_fst π x (le_of_lt k.isLt) (π j)).mp hprev
      rw [Equiv.symm_apply_apply] at hlt
      omega
  · rintro ⟨hX, hmem, hno⟩
    refine ⟨⟨hX, hmem⟩, fun u hu => ?_⟩
    by_cases heq : u = π k
    · exact Or.inl heq
    · right
      rw [mem_histOf_map_fst π x (le_of_lt k.isLt)]
      by_contra hge
      push Not at hge
      have hgt : k.val + 1 ≤ (π.symm u).val := by
        have hne : (π.symm u).val ≠ k.val := by
          intro hv; exact heq (by rw [← Equiv.apply_symm_apply π u, Fin.ext hv])
        omega
      exact hno ⟨π.symm u, hgt, by simpa using hu⟩

noncomputable def dGoodWeight {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → Bool) : ℝ :=
  (φ.map (fun C =>
    if isUndecAt (histOf π x k.val) C && decide (π k ∈ varSet C) && (litSign C (π k) == σ (π k)) &&
       decide (∃ j : Fin n, k.val + 1 ≤ j.val ∧ π j ∈ varSet C ∧ σ (π j) = litSign C (π j))
    then C.weight else 0)).sum

lemma dGoodWeight_nonneg {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → Bool) :
    0 ≤ dGoodWeight φ σ π k x := by
  unfold dGoodWeight; rw [list_map_sum_eq_fin]
  apply Finset.sum_nonneg; intro i _; split_ifs
  · exact (φ[i.val]).weight_nonneg
  · exact le_rfl

lemma dGoodWeight_le_f_sub_t {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → Bool) :
    dGoodWeight φ σ π k x ≤
      fWeight (histOf π x k.val) (π k) (σ (π k)) φ - tWeight (histOf π x k.val) (π k) (σ (π k)) φ := by
  unfold dGoodWeight fWeight tWeight
  rw [list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  set C := φ[i.val]
  cases ht : isTaut C
  · cases h1 : (isUndecAt (histOf π x k.val) C && decide (π k ∈ varSet C) && (litSign C (π k) == σ (π k)) &&
        decide (∃ j : Fin n, k.val + 1 ≤ j.val ∧ π j ∈ varSet C ∧ σ (π j) = litSign C (π j)))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hu : (isUnitAt (histOf π x k.val) (π k) C && (litSign C (π k) == σ (π k)))
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
        split_ifs
        · exact C.weight_nonneg
        · exact le_rfl
      · have hf : (isUndecAt (histOf π x k.val) C && decide (π k ∈ varSet C) && (litSign C (π k) == σ (π k))) = true := by
          unfold isUnitAt at hu
          simp only [Bool.and_eq_true] at hu ⊢
          exact ⟨⟨hu.1.1.1, hu.1.1.2⟩, hu.2⟩
        simp [hf]
    · simp only [↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hf : (isUndecAt (histOf π x k.val) C && decide (π k ∈ varSet C) && (litSign C (π k) == σ (π k))) = true := by
        simp [h1.1.1.1, h1.1.1.2, h1.1.2]
      have hnu : isUnitAt (histOf π x k.val) (π k) C = false := by
        rw [Bool.eq_false_iff]
        intro hu
        have hspec := (isUnitAt_histOf_iff π x k ht).mp hu
        rcases h1.2 with ⟨j, hj, hjmem, _⟩
        exact hspec.2.2 ⟨j, hj, hjmem⟩
      simp [hf, hnu]
  · simp [isUndecAt, isUnitAt, ht]

noncomputable def stepFG {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → Bool) : ℝ :=
  fWeight (histOf π x k.val) (π k) (σ (π k)) φ

noncomputable def stepFB {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → Bool) : ℝ :=
  fWeight (histOf π x k.val) (π k) (!(σ (π k))) φ

noncomputable def stepTG {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → Bool) : ℝ :=
  tWeight (histOf π x k.val) (π k) (σ (π k)) φ

noncomputable def stepTB {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → Bool) : ℝ :=
  tWeight (histOf π x k.val) (π k) (!(σ (π k))) φ

noncomputable def stepPG {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → Bool) : ℝ :=
  dgProb (stepFG φ σ π k x) (stepFB φ σ π k x) (stepTG φ σ π k x) (stepTB φ σ π k x)

noncomputable def stepSlack {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → Bool) : ℝ :=
  dgSlack (stepFG φ σ π k x) (stepFB φ σ π k x) (stepTG φ σ π k x) (stepTB φ σ π k x)

lemma algDG_prob_eq_stepPG {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → Bool) :
    algDG.prob n k.val (π k) (revealed φ π k.val) (histOf π x k.val) =
      if σ (π k) then stepPG φ σ π k x else 1 - stepPG φ σ π k x := by
  unfold algDG stepPG stepFG stepFB stepTG stepTB
  dsimp only
  rw [fWeight_revealed, fWeight_revealed, tWeight_revealed, tWeight_revealed]
  cases hσ : σ (π k)
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [← dgProb_swap]
    rfl
  · simp only [↓reduceIte, Bool.not_true]
    rfl

noncomputable def weightTaut {n : Nat} (φ : WCNF n) : ℝ :=
  (φ.map (fun C => if isTaut C then C.weight else 0)).sum

noncomputable def weightUnsat {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) : ℝ :=
  (φ.map (fun C => if !isTaut C && !clauseSat σ C then C.weight else 0)).sum

noncomputable def weightNonTaut {n : Nat} (φ : WCNF n) : ℝ :=
  (φ.map (fun C => if !isTaut C then C.weight else 0)).sum

noncomputable def potAt {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) (k : Nat) : ℝ :=
  (φ.map (fun C =>
    if isTaut C then 0
    else C.weight * ((if cX π x k C then (1 : ℝ) else 0) +
      (if cY π x k C then 1 else 0) + 2 * (if cZ σ π x k C then 1 else 0)))).sum

lemma potAt_zero {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    potAt φ σ π x 0 =
      weightUnsat φ σ + 3 * (satWeight φ σ - weightTaut φ) := by
  unfold potAt weightUnsat satWeight weightTaut
  rw [list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  set C := φ[i.val]
  by_cases ht : isTaut C = true
  · have hsat : clauseSat σ C = true := clauseSat_of_isTaut σ ht
    simp [ht, hsat]
  · have hnt : isTaut C = false := Bool.eq_false_iff.mpr ht
    have hX0 : cX π x 0 C = false := by simp [cX]
    have hY0 : cY π x 0 C = true := by
      unfold cY; rw [hX0]; simp only [Bool.false_or, decide_eq_true_eq]
      rcases varSet_nonempty C with ⟨v, hv⟩
      exact ⟨π.symm v, Nat.zero_le _, by simpa using hv⟩
    have hZ0 : cZ σ π x 0 C = clauseSat σ C := by
      apply Bool.eq_iff_iff.mpr
      unfold cZ; rw [hX0]; simp only [Bool.false_or, decide_eq_true_eq]
      rw [clauseSat_iff_varSet σ hnt]
      constructor
      · rintro ⟨j, _, hm, hs⟩; exact ⟨π j, hm, hs⟩
      · rintro ⟨v, hm, hs⟩; exact ⟨π.symm v, Nat.zero_le _, by simpa using hm, by simpa using hs⟩
    rw [hnt, hX0, hY0, hZ0]
    cases clauseSat σ C
    · simp
    · simp; ring

lemma potAt_full {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    potAt φ σ π x n = 4 * (satWeight φ x - weightTaut φ) := by
  unfold potAt satWeight weightTaut
  rw [list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  set C := φ[i.val]
  by_cases ht : isTaut C = true
  · have hsat : clauseSat x C = true := clauseSat_of_isTaut x ht
    simp [ht, hsat]
  · have hnt : isTaut C = false := Bool.eq_false_iff.mpr ht
    have hXn : cX π x n C = clauseSat x C := by
      apply Bool.eq_iff_iff.mpr
      unfold cX; simp only [decide_eq_true_eq]
      rw [clauseSat_iff_varSet x hnt]
      constructor
      · rintro ⟨j, _, hm, hs⟩; exact ⟨π j, hm, hs⟩
      · rintro ⟨v, hm, hs⟩; exact ⟨π.symm v, (π.symm v).isLt, by simpa using hm, by simpa using hs⟩
    have hYn : cY π x n C = cX π x n C := by
      unfold cY
      have hno : ¬ ∃ j : Fin n, n ≤ j.val ∧ π j ∈ varSet C := by
        rintro ⟨j, hj, _⟩; exact not_le_of_gt j.isLt hj
      simp [hno]
    have hZn : cZ σ π x n C = cX π x n C := by
      unfold cZ
      have hno : ¬ ∃ j : Fin n, n ≤ j.val ∧ π j ∈ varSet C ∧ σ (π j) = litSign C (π j) := by
        rintro ⟨j, hj, _, _⟩; exact not_le_of_gt j.isLt hj
      simp [hno]
    rw [hnt, hYn, hZn, hXn]
    cases clauseSat x C
    · simp
    · simp; ring

/-- Helper for evaluating `if b then 1 else 0` via Bool values without dependent-ite headaches. -/
def b2r (b : Bool) : ℝ := if b then 1 else 0

lemma b2r_true : b2r true = 1 := rfl
lemma b2r_false : b2r false = 0 := rfl

lemma clause_pot_step {n : Nat} (σ : Fin n → Bool) (π : Equiv.Perm (Fin n)) (k : Fin n)
    (x : Fin n → Bool) {C : WClause n} (hnt : isTaut C = false) :
    let v := π k
    let xG := Function.update x v (σ v)
    let xB := Function.update x v (!(σ v))
    let pot := fun y t => b2r (cX π y t C) + b2r (cY π y t C) + 2 * b2r (cZ σ π y t C)
    (pot xG (k.val + 1) - pot xG k.val =
      b2r (isUndecAt (histOf π x k.val) C && decide (v ∈ varSet C) && (litSign C v == σ v)) -
      b2r (isUnitAt (histOf π x k.val) v C && (litSign C v == !(σ v)))) ∧
    (b2r (isUndecAt (histOf π x k.val) C && decide (v ∈ varSet C) && (litSign C v == !(σ v))) -
     b2r (isUnitAt (histOf π x k.val) v C && (litSign C v == σ v)) -
     2 * (b2r (isUndecAt (histOf π x k.val) C && decide (v ∈ varSet C) && (litSign C v == σ v)) -
          b2r (isUnitAt (histOf π x k.val) v C && (litSign C v == !(σ v)))) +
     2 * b2r (isUndecAt (histOf π x k.val) C && decide (v ∈ varSet C) && (litSign C v == σ v) &&
              decide (∃ j : Fin n, k.val + 1 ≤ j.val ∧ π j ∈ varSet C ∧ σ (π j) = litSign C (π j))) ≤
     pot xB (k.val + 1) - pot xB k.val) := by
  dsimp only
  set v := π k
  set xG := Function.update x v (σ v)
  set xB := Function.update x v (!(σ v))
  have hcX_eq : ∀ y : Fin n → Bool, (∀ j : Fin n, j.val < k.val → y (π j) = x (π j)) →
      cX π y k.val C = cX π x k.val C := by
    intro y hy; apply Bool.eq_iff_iff.mpr; unfold cX; simp only [decide_eq_true_eq]
    constructor <;> (rintro ⟨j, hj, hm, hs⟩; refine ⟨j, hj, hm, ?_⟩; simpa [hy j hj] using hs)
  have hxG_pre : ∀ j : Fin n, j.val < k.val → xG (π j) = x (π j) := by
    intro j hj; have hne : π j ≠ v := fun h => by have := congrArg Fin.val (π.injective h); omega
    simp [xG, hne]
  have hxB_pre : ∀ j : Fin n, j.val < k.val → xB (π j) = x (π j) := by
    intro j hj; have hne : π j ≠ v := fun h => by have := congrArg Fin.val (π.injective h); omega
    simp [xB, hne]
  have hXG0 : cX π xG k.val C = cX π x k.val C := hcX_eq xG hxG_pre
  have hXB0 : cX π xB k.val C = cX π x k.val C := hcX_eq xB hxB_pre
  have hYG0 : cY π xG k.val C = cY π x k.val C := by simp [cY, hXG0]
  have hYB0 : cY π xB k.val C = cY π x k.val C := by simp [cY, hXB0]
  have hZG0 : cZ σ π xG k.val C = cZ σ π x k.val C := by simp [cZ, hXG0]
  have hZB0 : cZ σ π xB k.val C = cZ σ π x k.val C := by simp [cZ, hXB0]
  have hX_succ : ∀ y : Fin n → Bool, (∀ j : Fin n, j.val < k.val → y (π j) = x (π j)) →
      cX π y (k.val + 1) C = (cX π x k.val C || (decide (v ∈ varSet C) && (y v == litSign C v))) := by
    intro y hy; apply Bool.eq_iff_iff.mpr; unfold cX
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨j, hj, hm, hs⟩
      by_cases hjk : j.val < k.val
      · exact Or.inl ⟨j, hjk, hm, by rwa [hy j hjk] at hs⟩
      · have heq : j = k := Fin.ext (by omega); subst heq; exact Or.inr ⟨hm, hs⟩
    · rintro (⟨j, hj, hm, hs⟩ | ⟨hm, hs⟩)
      · exact ⟨j, Nat.lt_succ_of_lt hj, hm, by rwa [hy j hj]⟩
      · exact ⟨k, Nat.lt_succ_self _, hm, hs⟩
  have hundec : isUndecAt (histOf π x k.val) C = !cX π x k.val C := by
    unfold isUndecAt; rw [hnt, isSatByHist_histOf_iff π x (le_of_lt k.isLt) hnt]; simp
  rw [hXG0, hXB0, hYG0, hYB0, hZG0, hZB0]
  cases hX : cX π x k.val C
  · by_cases hmem : v ∈ varSet C
    · have hY0 : cY π x k.val C = true := by
        unfold cY; rw [hX]; simp only [Bool.false_or, decide_eq_true_eq]; exact ⟨k, le_rfl, hmem⟩
      have hu_iff : isUnitAt (histOf π x k.val) v C = true ↔
          ¬ ∃ j : Fin n, k.val + 1 ≤ j.val ∧ π j ∈ varSet C := by
        have hspec := isUnitAt_histOf_iff π x k hnt
        change isUnitAt (histOf π x k.val) v C = true ↔
          cX π x k.val C = false ∧ v ∈ varSet C ∧ ¬ ∃ j : Fin n, k.val + 1 ≤ j.val ∧ π j ∈ varSet C at hspec
        rw [hX] at hspec
        simpa [hmem] using hspec
      have hnot_u : (!isUnitAt (histOf π x k.val) v C) =
          decide (∃ j : Fin n, k.val + 1 ≤ j.val ∧ π j ∈ varSet C) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq, ne_eq]
        rw [hu_iff, not_not]
      by_cases hsign : litSign C v = σ v
      · have hZ0 : cZ σ π x k.val C = true := by
          unfold cZ; rw [hX]; simp only [Bool.false_or, decide_eq_true_eq]
          exact ⟨k, le_rfl, hmem, hsign.symm⟩
        have hXG1 : cX π xG (k.val + 1) C = true := by
          rw [hX_succ xG hxG_pre, hX]; simp [xG, hmem, hsign]
        have hYG1 : cY π xG (k.val + 1) C = true := by unfold cY; rw [hXG1]; rfl
        have hZG1 : cZ σ π xG (k.val + 1) C = true := by unfold cZ; rw [hXG1]; rfl
        have hXB1 : cX π xB (k.val + 1) C = false := by
          rw [hX_succ xB hxB_pre, hX]; simp only [Bool.false_or, hmem, decide_true, Bool.true_and, xB,
            Function.update_self, hsign]
          cases σ v <;> decide
        have hYB1 : cY π xB (k.val + 1) C = !isUnitAt (histOf π x k.val) v C := by
          unfold cY; rw [hXB1, Bool.false_or, hnot_u]
        have hZB1 : cZ σ π xB (k.val + 1) C =
            decide (∃ j : Fin n, k.val + 1 ≤ j.val ∧ π j ∈ varSet C ∧ σ (π j) = litSign C (π j)) := by
          unfold cZ; rw [hXB1]; rfl
        have hneq_not : (litSign C v == !(σ v)) = false := by rw [hsign]; cases σ v <;> decide
        have heq_yes : (litSign C v == σ v) = true := by rw [hsign]; simp
        rw [hY0, hZ0, hXG1, hYG1, hZG1, hXB1, hYB1, hZB1, hundec, hX, heq_yes, hneq_not]
        simp only [Bool.not_false, hmem, decide_true, Bool.true_and, Bool.and_true, Bool.and_false]
        constructor
        · norm_num [b2r]
        · cases isUnitAt (histOf π x k.val) v C <;>
            cases decide (∃ j : Fin n, k.val + 1 ≤ j.val ∧ π j ∈ varSet C ∧ σ (π j) = litSign C (π j)) <;>
            norm_num [b2r]
      · have hsignN : litSign C v = !(σ v) := by
          cases h1 : litSign C v <;> cases h2 : σ v <;> simp_all
        have heq_no : (litSign C v == σ v) = false := by rw [hsignN]; cases σ v <;> decide
        have heq_not : (litSign C v == !(σ v)) = true := by rw [hsignN]; simp
        have hXG1 : cX π xG (k.val + 1) C = false := by
          rw [hX_succ xG hxG_pre, hX]; simp only [Bool.false_or, hmem, decide_true, Bool.true_and, xG,
            Function.update_self, hsignN]
          cases σ v <;> decide
        have hXB1 : cX π xB (k.val + 1) C = true := by
          rw [hX_succ xB hxB_pre, hX]; simp [xB, hmem, hsignN]
        have hYB1 : cY π xB (k.val + 1) C = true := by unfold cY; rw [hXB1]; rfl
        have hZB1 : cZ σ π xB (k.val + 1) C = true := by unfold cZ; rw [hXB1]; rfl
        have hYG1 : cY π xG (k.val + 1) C = !isUnitAt (histOf π x k.val) v C := by
          unfold cY; rw [hXG1, Bool.false_or, hnot_u]
        have hZG1 : cZ σ π xG (k.val + 1) C = cZ σ π x k.val C := by
          apply Bool.eq_iff_iff.mpr
          unfold cZ; rw [hXG1, hX]; simp only [Bool.false_or, decide_eq_true_eq]
          constructor
          · rintro ⟨j, hj, hm, hs⟩; exact ⟨j, by omega, hm, hs⟩
          · rintro ⟨j, hj, hm, hs⟩
            by_cases hjk : j = k
            · subst hjk; exact absurd hs.symm hsign
            · exact ⟨j, by have := Fin.ext_iff.not.mp hjk; omega, hm, hs⟩
        have hunit_imp_Z0 : isUnitAt (histOf π x k.val) v C = true → cZ σ π x k.val C = false := by
          intro hu
          have hno := hu_iff.mp hu
          rw [Bool.eq_false_iff]
          unfold cZ; rw [hX, Bool.false_or]
          simp only [ne_eq, decide_eq_true_eq]
          rintro ⟨j, hj, hm, hs⟩
          by_cases hjk : j = k
          · subst hjk; exact hsign hs.symm
          · exact hno ⟨j, by have := Fin.ext_iff.not.mp hjk; omega, hm⟩
        rw [hY0, hXG1, hYG1, hZG1, hXB1, hYB1, hZB1, hundec, hX, heq_no, heq_not]
        simp only [Bool.not_false, hmem, decide_true, Bool.and_true, Bool.and_false, Bool.false_and]
        constructor
        · cases isUnitAt (histOf π x k.val) v C <;> norm_num [b2r]
        · cases hu : isUnitAt (histOf π x k.val) v C
          · cases cZ σ π x k.val C <;> norm_num [b2r]
          · rw [hunit_imp_Z0 hu]; norm_num [b2r]
    · have hXG1 : cX π xG (k.val + 1) C = false := by rw [hX_succ xG hxG_pre, hX]; simp [hmem]
      have hXB1 : cX π xB (k.val + 1) C = false := by rw [hX_succ xB hxB_pre, hX]; simp [hmem]
      have hY_eq : ∀ y : Fin n → Bool, cX π y (k.val + 1) C = false → cY π y (k.val + 1) C = cY π x k.val C := by
        intro y hy; apply Bool.eq_iff_iff.mpr; unfold cY; rw [hy, hX]
        simp only [Bool.false_or, decide_eq_true_eq]
        constructor
        · rintro ⟨j, hj, hm⟩; exact ⟨j, by omega, hm⟩
        · rintro ⟨j, hj, hm⟩
          by_cases hjk : j = k
          · subst hjk; exact absurd hm hmem
          · exact ⟨j, by have := Fin.ext_iff.not.mp hjk; omega, hm⟩
      have hZ_eq : ∀ y : Fin n → Bool, cX π y (k.val + 1) C = false → cZ σ π y (k.val + 1) C = cZ σ π x k.val C := by
        intro y hy; apply Bool.eq_iff_iff.mpr; unfold cZ; rw [hy, hX]
        simp only [Bool.false_or, decide_eq_true_eq]
        constructor
        · rintro ⟨j, hj, hm, hs⟩; exact ⟨j, by omega, hm, hs⟩
        · rintro ⟨j, hj, hm, hs⟩
          by_cases hjk : j = k
          · subst hjk; exact absurd hm hmem
          · exact ⟨j, by have := Fin.ext_iff.not.mp hjk; omega, hm, hs⟩
      have huF : isUnitAt (histOf π x k.val) v C = false := by unfold isUnitAt; simp [hmem]
      rw [hXG1, hXB1, hY_eq xG hXG1, hY_eq xB hXB1, hZ_eq xG hXG1, hZ_eq xB hXB1, huF]
      simp [hmem, b2r]
  · have hXG1 : cX π xG (k.val + 1) C = true := by rw [hX_succ xG hxG_pre, hX]; rfl
    have hXB1 : cX π xB (k.val + 1) C = true := by rw [hX_succ xB hxB_pre, hX]; rfl
    have hY0 : cY π x k.val C = true := by unfold cY; rw [hX]; rfl
    have hZ0 : cZ σ π x k.val C = true := by unfold cZ; rw [hX]; rfl
    have hYG1 : cY π xG (k.val + 1) C = true := by unfold cY; rw [hXG1]; rfl
    have hZG1 : cZ σ π xG (k.val + 1) C = true := by unfold cZ; rw [hXG1]; rfl
    have hYB1 : cY π xB (k.val + 1) C = true := by unfold cY; rw [hXB1]; rfl
    have hZB1 : cZ σ π xB (k.val + 1) C = true := by unfold cZ; rw [hXB1]; rfl
    have hu : isUnitAt (histOf π x k.val) v C = false := by unfold isUnitAt; rw [hundec, hX]; rfl
    rw [hY0, hZ0, hXG1, hYG1, hZG1, hXB1, hYB1, hZB1, hundec, hX, hu]
    simp [b2r]

/-- Master exact potential inequality for `algDG` in EVERY arrival order `π`:
`4 * E[algDG] - 3 * OPT ≥ W_U + W_T + ∑_k E[2(1 - pG_k) dG_k + S_k]`. -/
theorem algDG_potential_lower_bound {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) :
    weightUnsat φ σ + weightTaut φ +
      ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x *
        (2 * (1 - stepPG φ σ π k x) * dGoodWeight φ σ π k x + stepSlack φ σ π k x) ≤
      4 * expectedFrom algDG φ π n 0 [] - 3 * satWeight φ σ := by
  rw [expectedFrom_eq_sum]
  have hsum1 := sum_runProb_eq_one algDG φ π
  have hrhs :
      4 * (∑ x : Fin n → Bool, runProb algDG φ π x * satWeight φ x) - 3 * satWeight φ σ =
        weightUnsat φ σ + weightTaut φ +
          ∑ x : Fin n → Bool, runProb algDG φ π x * (potAt φ σ π x n - potAt φ σ π x 0) := by
    have hpt : ∀ x : Fin n → Bool,
        potAt φ σ π x n - potAt φ σ π x 0 =
          4 * satWeight φ x - 3 * satWeight φ σ - weightUnsat φ σ - weightTaut φ := by
      intro x; rw [potAt_full, potAt_zero]; ring
    have h1 : ∀ x : Fin n → Bool,
        runProb algDG φ π x * (potAt φ σ π x n - potAt φ σ π x 0) =
          4 * (runProb algDG φ π x * satWeight φ x) -
          runProb algDG φ π x * (3 * satWeight φ σ + weightUnsat φ σ + weightTaut φ) := by
      intro x; rw [hpt x]; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum1, one_mul]
    ring
  rw [hrhs]
  suffices htele :
      ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x *
          (2 * (1 - stepPG φ σ π k x) * dGoodWeight φ σ π k x + stepSlack φ σ π k x) ≤
        ∑ x : Fin n → Bool, runProb algDG φ π x * (potAt φ σ π x n - potAt φ σ π x 0) by
    linarith
  have hpot_tele : ∀ x : Fin n → Bool,
      potAt φ σ π x n - potAt φ σ π x 0 =
        ∑ k : Fin n, (potAt φ σ π x (k.val + 1) - potAt φ σ π x k.val) := by
    intro x
    have hgen : ∀ m : Nat, potAt φ σ π x m - potAt φ σ π x 0 =
        ∑ k ∈ Finset.range m, (potAt φ σ π x (k + 1) - potAt φ σ π x k) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
    rw [hgen n, Fin.sum_univ_eq_sum_range (fun k => potAt φ σ π x (k + 1) - potAt φ σ π x k) n]
  simp_rw [hpot_tele, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k _
  have hdep : ∀ x y : Fin n → Bool, (∀ j : Fin n, j.val ≤ k.val → x (π j) = y (π j)) →
      potAt φ σ π x (k.val + 1) - potAt φ σ π x k.val =
        potAt φ σ π y (k.val + 1) - potAt φ σ π y k.val := by
    intro x y hxy
    have hcX : ∀ t ≤ k.val + 1, ∀ C : WClause n, cX π x t C = cX π y t C := by
      intro t ht C; apply Bool.eq_iff_iff.mpr; unfold cX; simp only [decide_eq_true_eq]
      constructor <;> (rintro ⟨j, hj, hm, hs⟩; refine ⟨j, hj, hm, ?_⟩; simpa [hxy j (by omega)] using hs)
    have hpot_eq : ∀ t ≤ k.val + 1, potAt φ σ π x t = potAt φ σ π y t := by
      intro t ht; unfold potAt; rw [list_map_sum_eq_fin, list_map_sum_eq_fin]
      apply Finset.sum_congr rfl; intro i _
      simp [cY, cZ, hcX t ht φ[i.val]]
    rw [hpot_eq (k.val + 1) le_rfl, hpot_eq k.val (Nat.le_succ _)]
  rw [expect_cond_step algDG φ π k _ hdep]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (runProb_nonneg algDG φ π x)
  rw [algDG_prob_eq_stepPG φ σ π k x]
  set v := π k
  set xG := Function.update x v (σ v)
  set xB := Function.update x v (!(σ v))
  have hconv :
      (if σ v = true then stepPG φ σ π k x else 1 - stepPG φ σ π k x) *
          (potAt φ σ π (Function.update x v true) (k.val + 1) - potAt φ σ π (Function.update x v true) k.val) +
        (1 - if σ v = true then stepPG φ σ π k x else 1 - stepPG φ σ π k x) *
          (potAt φ σ π (Function.update x v false) (k.val + 1) - potAt φ σ π (Function.update x v false) k.val) =
      stepPG φ σ π k x * (potAt φ σ π xG (k.val + 1) - potAt φ σ π xG k.val) +
        (1 - stepPG φ σ π k x) * (potAt φ σ π xB (k.val + 1) - potAt φ σ π xB k.val) := by
    cases hσ : σ v
    · simp only [Bool.false_eq_true, ↓reduceIte, xG, xB, hσ, Bool.not_false]; ring
    · simp only [↓reduceIte, xG, xB, hσ, Bool.not_true]
  rw [hconv]
  have hG_eq : potAt φ σ π xG (k.val + 1) - potAt φ σ π xG k.val =
      stepFG φ σ π k x - stepTB φ σ π k x := by
    unfold potAt stepFG stepTB fWeight tWeight
    rw [list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    set C := φ[i.val]
    cases ht : isTaut C
    · have hstep := (clause_pot_step σ π k x ht).1
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmul : C.weight * ((if cX π xG (k.val + 1) C = true then (1 : ℝ) else 0) +
          (if cY π xG (k.val + 1) C = true then 1 else 0) + 2 * (if cZ σ π xG (k.val + 1) C = true then 1 else 0)) -
          C.weight * ((if cX π xG k.val C = true then (1 : ℝ) else 0) +
          (if cY π xG k.val C = true then 1 else 0) + 2 * (if cZ σ π xG k.val C = true then 1 else 0)) =
        C.weight * ((b2r (cX π xG (k.val + 1) C) + b2r (cY π xG (k.val + 1) C) + 2 * b2r (cZ σ π xG (k.val + 1) C)) -
          (b2r (cX π xG k.val C) + b2r (cY π xG k.val C) + 2 * b2r (cZ σ π xG k.val C))) := by
        unfold b2r; ring
      rw [hmul, hstep]
      unfold b2r; split_ifs <;> ring
    · simp [isUndecAt, isUnitAt, ht]
  have hB_ge : (stepFB φ σ π k x - stepTG φ σ π k x) - 2 * (stepFG φ σ π k x - stepTB φ σ π k x) +
      2 * dGoodWeight φ σ π k x ≤ potAt φ σ π xB (k.val + 1) - potAt φ σ π xB k.val := by
    unfold potAt stepFG stepFB stepTG stepTB dGoodWeight fWeight tWeight
    rw [list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin,
      list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin]
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i _
    set C := φ[i.val]
    cases ht : isTaut C
    · have hstep := (clause_pot_step σ π k x ht).2
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmul := mul_le_mul_of_nonneg_left hstep C.weight_nonneg
      have hLHS :
          (if isUndecAt (histOf π x k.val) C && decide (v ∈ varSet C) && (litSign C v == !(σ v)) then C.weight else 0) -
          (if isUnitAt (histOf π x k.val) v C && (litSign C v == σ v) then C.weight else 0) -
          2 * ((if isUndecAt (histOf π x k.val) C && decide (v ∈ varSet C) && (litSign C v == σ v) then C.weight else 0) -
               (if isUnitAt (histOf π x k.val) v C && (litSign C v == !(σ v)) then C.weight else 0)) +
          2 * (if isUndecAt (histOf π x k.val) C && decide (v ∈ varSet C) && (litSign C v == σ v) &&
                  decide (∃ j : Fin n, k.val + 1 ≤ j.val ∧ π j ∈ varSet C ∧ σ (π j) = litSign C (π j))
               then C.weight else 0) =
          C.weight * (b2r (isUndecAt (histOf π x k.val) C && decide (v ∈ varSet C) && (litSign C v == !(σ v))) -
            b2r (isUnitAt (histOf π x k.val) v C && (litSign C v == σ v)) -
            2 * (b2r (isUndecAt (histOf π x k.val) C && decide (v ∈ varSet C) && (litSign C v == σ v)) -
                 b2r (isUnitAt (histOf π x k.val) v C && (litSign C v == !(σ v)))) +
            2 * b2r (isUndecAt (histOf π x k.val) C && decide (v ∈ varSet C) && (litSign C v == σ v) &&
                     decide (∃ j : Fin n, k.val + 1 ≤ j.val ∧ π j ∈ varSet C ∧ σ (π j) = litSign C (π j)))) := by
        unfold b2r; split_ifs <;> ring
      have hRHS :
          C.weight * ((if cX π xB (k.val + 1) C = true then (1 : ℝ) else 0) +
            (if cY π xB (k.val + 1) C = true then 1 else 0) + 2 * (if cZ σ π xB (k.val + 1) C = true then 1 else 0)) -
          C.weight * ((if cX π xB k.val C = true then (1 : ℝ) else 0) +
            (if cY π xB k.val C = true then 1 else 0) + 2 * (if cZ σ π xB k.val C = true then 1 else 0)) =
          C.weight * ((b2r (cX π xB (k.val + 1) C) + b2r (cY π xB (k.val + 1) C) + 2 * b2r (cZ σ π xB (k.val + 1) C)) -
            (b2r (cX π xB k.val C) + b2r (cY π xB k.val C) + 2 * b2r (cZ σ π xB k.val C))) := by
        unfold b2r; ring
      rw [hLHS, hRHS]
      exact hmul
    · simp [isUndecAt, isUnitAt, ht]
  have hp1 : 0 ≤ 1 - stepPG φ σ π k x := by
    unfold stepPG dgProb; dsimp only
    split_ifs with h0
    · norm_num
    · have ha : 0 ≤ max 0 (stepFG φ σ π k x - stepTB φ σ π k x) := le_max_left 0 _
      have hb : 0 ≤ max 0 (stepFB φ σ π k x - stepTG φ σ π k x) := le_max_left 0 _
      have hpos : 0 < max 0 (stepFG φ σ π k x - stepTB φ σ π k x) +
          max 0 (stepFB φ σ π k x - stepTG φ σ π k x) := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
      have hle : max 0 (stepFG φ σ π k x - stepTB φ σ π k x) /
          (max 0 (stepFG φ σ π k x - stepTB φ σ π k x) + max 0 (stepFB φ σ π k x - stepTG φ σ π k x)) ≤ 1 := by
        rw [div_le_one hpos]; linarith
      linarith
  rw [hG_eq]
  unfold stepSlack dgSlack
  change 2 * (1 - stepPG φ σ π k x) * dGoodWeight φ σ π k x +
      (stepPG φ σ π k x * (stepFG φ σ π k x - stepTB φ σ π k x) +
        (1 - stepPG φ σ π k x) * ((stepFB φ σ π k x - stepTG φ σ π k x) - 2 * (stepFG φ σ π k x - stepTB φ σ π k x))) ≤
    stepPG φ σ π k x * (stepFG φ σ π k x - stepTB φ σ π k x) +
      (1 - stepPG φ σ π k x) * (potAt φ σ π xB (k.val + 1) - potAt φ σ π xB k.val)
  nlinarith


/- ========================================================================= -/
/- proofs/dev/Part2b_DGSupermartingale.lean -/
/- ========================================================================= -/




/-! ### Part 2b: Balanced-Step Supermartingale, Hybrid Telescoping, and Cauchy-Schwarz -/

/-- Whether step `k` of `algDG` is balanced (`|pG - 1/2| ≤ 1/4`). -/
noncomputable def isBalStep {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → Bool) : Prop :=
  |stepPG φ σ π k x - 1 / 2| ≤ 1 / 4

/-- Number of balanced steps `< t` where clause `C` is undecided and contains `π j`. -/
noncomputable def balHits {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) (t : Nat) (C : WClause n) : ℝ :=
  ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j.val < t),
    if isUndecAt (histOf π x j.val) C = true ∧ π j ∈ varSet C ∧ isBalStep φ σ π j x then (1 : ℝ) else 0

/-- Balanced-step supermartingale for a single non-tautological clause `C`:
at every step `t`, `E_DG[cX t C - (1/4) * balHits t C] ≥ 0`, hence `E_DG[balHits n C] ≤ 4`. -/
lemma expected_balHits_le_four {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) {C : WClause n} (hnt : isTaut C = false) :
    ∑ x : Fin n → Bool, runProb algDG φ π x * balHits φ σ π x n C ≤ 4 := by
  have hmart : ∀ t ≤ n,
      0 ≤ ∑ x : Fin n → Bool, runProb algDG φ π x * (b2r (cX π x t C) - (1 / 4 : ℝ) * balHits φ σ π x t C) := by
    intro t
    induction t with
    | zero =>
        intro _
        have h0 : ∀ x : Fin n → Bool, b2r (cX π x 0 C) - (1 / 4 : ℝ) * balHits φ σ π x 0 C = 0 := by
          intro x; simp [cX, b2r, balHits]
        simp_rw [h0]; simp
    | succ t ih =>
        intro ht1
        have htn : t < n := by omega
        let k : Fin n := ⟨t, htn⟩
        have hstep_diff :
            (∑ x : Fin n → Bool, runProb algDG φ π x * (b2r (cX π x (t + 1) C) - (1 / 4 : ℝ) * balHits φ σ π x (t + 1) C)) -
            (∑ x : Fin n → Bool, runProb algDG φ π x * (b2r (cX π x t C) - (1 / 4 : ℝ) * balHits φ σ π x t C)) =
            ∑ x : Fin n → Bool, runProb algDG φ π x *
              ((b2r (cX π x (t + 1) C) - b2r (cX π x t C)) -
               (1 / 4 : ℝ) * (if isUndecAt (histOf π x t) C = true ∧ π k ∈ varSet C ∧ isBalStep φ σ π k x then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro x _
          have hbh : balHits φ σ π x (t + 1) C - balHits φ σ π x t C =
              if isUndecAt (histOf π x t) C = true ∧ π k ∈ varSet C ∧ isBalStep φ σ π k x then (1 : ℝ) else 0 := by
            unfold balHits
            have hset :
                (Finset.univ : Finset (Fin n)).filter (fun j => j.val < t + 1) =
                  insert k ((Finset.univ : Finset (Fin n)).filter (fun j => j.val < t)) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, k]
              omega
            rw [hset, Finset.sum_insert (by simp [k])]
            ring
          rw [← mul_sub]
          congr 1
          linarith
        have hnonneg_diff :
            0 ≤ ∑ x : Fin n → Bool, runProb algDG φ π x *
              ((b2r (cX π x (t + 1) C) - b2r (cX π x t C)) -
               (1 / 4 : ℝ) * (if isUndecAt (histOf π x t) C = true ∧ π k ∈ varSet C ∧ isBalStep φ σ π k x then (1 : ℝ) else 0)) := by
          have hdep : ∀ x y : Fin n → Bool, (∀ j : Fin n, j.val ≤ k.val → x (π j) = y (π j)) →
              ((b2r (cX π x (t + 1) C) - b2r (cX π x t C)) -
               (1 / 4 : ℝ) * (if isUndecAt (histOf π x t) C = true ∧ π k ∈ varSet C ∧ isBalStep φ σ π k x then (1 : ℝ) else 0)) =
              ((b2r (cX π y (t + 1) C) - b2r (cX π y t C)) -
               (1 / 4 : ℝ) * (if isUndecAt (histOf π y t) C = true ∧ π k ∈ varSet C ∧ isBalStep φ σ π k y then (1 : ℝ) else 0)) := by
            intro x y hxy
            have hkv : k.val = t := rfl
            have hcX : ∀ m ≤ t + 1, cX π x m C = cX π y m C := by
              intro m hm; apply Bool.eq_iff_iff.mpr; unfold cX; simp only [decide_eq_true_eq]
              constructor <;> (rintro ⟨j, hj, hmem, hs⟩; refine ⟨j, hj, hmem, ?_⟩; simpa [hxy j (by omega)] using hs)
            have hh : histOf π x t = histOf π y t := histOf_congr π (fun j hj => hxy j (by omega))
            have hpg : stepPG φ σ π k x = stepPG φ σ π k y := by
              unfold stepPG stepFG stepFB stepTG stepTB; simp [k, hh]
            rw [hcX (t + 1) le_rfl, hcX t (Nat.le_succ _), hh]
            simp only [isBalStep, hpg]
            rfl
          rw [expect_cond_step algDG φ π k _ hdep]
          apply Finset.sum_nonneg
          intro x _
          apply mul_nonneg (runProb_nonneg algDG φ π x)
          dsimp only
          have hpre_eq : ∀ b : Bool, histOf π (Function.update x (π k) b) t = histOf π x t := by
            intro b; apply histOf_congr; intro j hj
            have hne : π j ≠ π k := fun h => by have := congrArg Fin.val (π.injective h); simp [k] at this; omega
            simp [hne]
          have hcX_t : ∀ b : Bool, cX π (Function.update x (π k) b) t C = cX π x t C := by
            intro b; apply Bool.eq_iff_iff.mpr; unfold cX; simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨j, hj, hm, hs⟩; refine ⟨j, hj, hm, ?_⟩
              have hne : π j ≠ π k := fun h => by have := congrArg Fin.val (π.injective h); simp [k] at this; omega
              simpa [hne] using hs
            · rintro ⟨j, hj, hm, hs⟩; refine ⟨j, hj, hm, ?_⟩
              have hne : π j ≠ π k := fun h => by have := congrArg Fin.val (π.injective h); simp [k] at this; omega
              simpa [hne] using hs
          have hbal_eq : ∀ b : Bool, isBalStep φ σ π k (Function.update x (π k) b) ↔ isBalStep φ σ π k x := by
            intro b; unfold isBalStep stepPG stepFG stepFB stepTG stepTB
            have hh := hpre_eq b
            change |dgProb (fWeight (histOf π (Function.update x (π k) b) t) _ _ _)
              (fWeight (histOf π (Function.update x (π k) b) t) _ _ _)
              (tWeight (histOf π (Function.update x (π k) b) t) _ _ _)
              (tWeight (histOf π (Function.update x (π k) b) t) _ _ _) - 1 / 2| ≤ 1 / 4 ↔ _
            rw [hh]
          have hcX_succ : ∀ b : Bool,
              cX π (Function.update x (π k) b) (t + 1) C =
                (cX π x t C || (decide (π k ∈ varSet C) && (b == litSign C (π k)))) := by
            intro b; apply Bool.eq_iff_iff.mpr; unfold cX
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            constructor
            · rintro ⟨j, hj, hm, hs⟩
              by_cases hjt : j.val < t
              · have hne : π j ≠ π k := fun h => by have := congrArg Fin.val (π.injective h); simp [k] at this; omega
                exact Or.inl ⟨j, hjt, hm, by simpa [hne] using hs⟩
              · have hjeq : j = k := Fin.ext (by simp [k]; omega); subst hjeq
                exact Or.inr ⟨hm, by simpa using hs⟩
            · rintro (⟨j, hj, hm, hs⟩ | ⟨hm, hs⟩)
              · have hne : π j ≠ π k := fun h => by have := congrArg Fin.val (π.injective h); simp [k] at this; omega
                exact ⟨j, Nat.lt_succ_of_lt hj, hm, by simpa [hne] using hs⟩
              · exact ⟨k, by simp [k], hm, by simpa using hs⟩
          simp only [hpre_eq, hcX_t, hbal_eq, hcX_succ]
          set p := algDG.prob n k.val (π k) (revealed φ π k.val) (histOf π x k.val)
          have hp0 : 0 ≤ p := algDG.prob_nonneg _ _ _ _ _
          have hp1 : p ≤ 1 := algDG.prob_le_one _ _ _ _ _
          by_cases hcond : isUndecAt (histOf π x t) C = true ∧ π k ∈ varSet C ∧ isBalStep φ σ π k x
          · rcases hcond with ⟨hund, hmem, hbal⟩
            have hXF : cX π x t C = false := by
              unfold isUndecAt at hund
              rw [hnt, isSatByHist_histOf_iff π x (le_of_lt htn) hnt] at hund
              simpa using hund
            have hp_bounds : 1 / 4 ≤ p ∧ p ≤ 3 / 4 := by
              have hpg_eq := algDG_prob_eq_stepPG φ σ π k x
              have hp_eq : p = if σ (π k) then stepPG φ σ π k x else 1 - stepPG φ σ π k x := hpg_eq
              unfold isBalStep at hbal
              rw [abs_le] at hbal
              rw [hp_eq]
              cases σ (π k) <;> simp <;> constructor <;> linarith
            simp only [hund, hmem, hbal, and_self, ↓reduceIte, hXF, Bool.false_or, decide_true, Bool.true_and]
            cases litSign C (π k)
            · simp only [beq_false, Bool.not_true, Bool.not_false, b2r_false, b2r_true]
              linarith
            · simp only [beq_true, b2r_true, b2r_false]
              linarith
          · simp only [hcond, ↓reduceIte, mul_zero, sub_zero]
            cases cX π x t C
            · simp only [Bool.false_or, b2r_false, sub_zero]
              apply add_nonneg
              · exact mul_nonneg hp0 (by unfold b2r; split_ifs <;> norm_num)
              · exact mul_nonneg (by linarith) (by unfold b2r; split_ifs <;> norm_num)
            · simp [b2r]
        linarith [ih (le_of_lt htn)]
  have hfull := hmart n le_rfl
  have hle1 : ∑ x : Fin n → Bool, runProb algDG φ π x * b2r (cX π x n C) ≤ 1 := by
    calc
      ∑ x : Fin n → Bool, runProb algDG φ π x * b2r (cX π x n C)
        ≤ ∑ x : Fin n → Bool, runProb algDG φ π x * 1 := by
          apply Finset.sum_le_sum; intro x _
          apply mul_le_mul_of_nonneg_left _ (runProb_nonneg algDG φ π x)
          unfold b2r; split_ifs <;> norm_num
      _ = 1 := by simp [sum_runProb_eq_one]
  have hsplit :
      ∑ x : Fin n → Bool, runProb algDG φ π x * (b2r (cX π x n C) - (1 / 4 : ℝ) * balHits φ σ π x n C) =
        (∑ x : Fin n → Bool, runProb algDG φ π x * b2r (cX π x n C)) -
        (1 / 4 : ℝ) * (∑ x : Fin n → Bool, runProb algDG φ π x * balHits φ σ π x n C) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_comm _ (1 / 4 : ℝ), mul_assoc, ← Finset.mul_sum]
  linarith

/-- Total balanced `(A_k + B_k)` weight across all steps is at most `4 * weightNonTaut φ`. -/
lemma sum_expected_balAB_le_four_W {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) :
    ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x *
        (if isBalStep φ σ π k x then
          (stepFG φ σ π k x - stepTB φ σ π k x) + (stepFB φ σ π k x - stepTG φ σ π k x)
        else 0) ≤
      4 * weightNonTaut φ := by
  have hle_f :
      ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x *
          (if isBalStep φ σ π k x then
            (stepFG φ σ π k x - stepTB φ σ π k x) + (stepFB φ σ π k x - stepTG φ σ π k x)
          else 0) ≤
      ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x *
          (if isBalStep φ σ π k x then stepFG φ σ π k x + stepFB φ σ π k x else 0) := by
    apply Finset.sum_le_sum; intro k _
    apply Finset.sum_le_sum; intro x _
    apply mul_le_mul_of_nonneg_left _ (runProb_nonneg algDG φ π x)
    split_ifs
    · unfold stepTG stepTB
      linarith [tWeight_nonneg (histOf π x k.val) (π k) (σ (π k)) φ,
        tWeight_nonneg (histOf π x k.val) (π k) (!(σ (π k))) φ]
    · exact le_rfl
  refine le_trans hle_f ?_
  -- Express `stepFG + stepFB` as sum over clauses!
  have hfgb : ∀ k : Fin n, ∀ x : Fin n → Bool,
      (if isBalStep φ σ π k x then stepFG φ σ π k x + stepFB φ σ π k x else 0) =
      ∑ i : Fin φ.length,
        (if isUndecAt (histOf π x k.val) φ[i.val] = true ∧ π k ∈ varSet φ[i.val] ∧ isBalStep φ σ π k x
         then φ[i.val].weight else 0) := by
    intro k x
    unfold stepFG stepFB fWeight
    rw [list_map_sum_eq_fin, list_map_sum_eq_fin, ← Finset.sum_add_distrib]
    by_cases hbal : isBalStep φ σ π k x
    · simp only [hbal, ↓reduceIte, and_true]
      apply Finset.sum_congr rfl; intro i _
      set C := φ[i.val]
      cases hu : isUndecAt (histOf π x k.val) C
      · simp
      · by_cases hm : π k ∈ varSet C
        · simp only [hm, decide_true, Bool.true_and, and_self, ↓reduceIte]
          cases litSign C (π k) <;> cases σ (π k) <;> simp
        · simp [hm]
    · simp [hbal]
  simp_rw [hfgb, Finset.mul_sum]
  calc
    ∑ k : Fin n, ∑ x : Fin n → Bool, ∑ i : Fin φ.length,
        runProb algDG φ π x *
          (if isUndecAt (histOf π x k.val) φ[i.val] = true ∧ π k ∈ varSet φ[i.val] ∧ isBalStep φ σ π k x
           then φ[i.val].weight else 0)
      = ∑ i : Fin φ.length,
          if isTaut φ[i.val] then 0
          else φ[i.val].weight * ∑ x : Fin n → Bool, runProb algDG φ π x * balHits φ σ π x n φ[i.val] := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext x; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        set C := φ[i.val]
        cases ht : isTaut C
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _
          unfold balHits
          have hfilt : (Finset.univ : Finset (Fin n)).filter (fun j => j.val < n) = Finset.univ := by
            ext j; simp
          rw [hfilt, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          split_ifs <;> ring
        · simp only [↓reduceIte]
          apply Finset.sum_eq_zero; intro k _
          apply Finset.sum_eq_zero; intro x _
          simp [isUndecAt, ht]
    _ ≤ ∑ i : Fin φ.length, if !isTaut φ[i.val] then 4 * φ[i.val].weight else 0 := by
        apply Finset.sum_le_sum; intro i _
        cases ht : isTaut φ[i.val]
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          have h4 := expected_balHits_le_four φ σ π ht
          nlinarith [(φ[i.val]).weight_nonneg]
        · simp
    _ = 4 * weightNonTaut φ := by
        unfold weightNonTaut
        rw [list_map_sum_eq_fin, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        split_ifs <;> ring

/-! ### Hybrid Algorithm (`hybridAlg s`) and Step-Difference Telescoping -/

/-- Uniform random algorithm (`prob = 1/2` everywhere). -/
noncomputable def algRand : RandOnlineAlg where
  prob _ _ _ _ _ := 1 / 2
  prob_nonneg _ _ _ _ _ := by norm_num
  prob_le_one _ _ _ _ _ := by norm_num

/-- Hybrid algorithm: runs `algDG` on steps `< s`, and `algRand` (`1/2`) on steps `≥ s`. -/
noncomputable def hybridAlg (s : Nat) : RandOnlineAlg where
  prob n t v ψ h := if t < s then algDG.prob n t v ψ h else 1 / 2
  prob_nonneg n t v ψ h := by
    split_ifs
    · exact algDG.prob_nonneg _ _ _ _ _
    · norm_num
  prob_le_one n t v ψ h := by
    split_ifs
    · exact algDG.prob_le_one _ _ _ _ _
    · norm_num

lemma runProb_hybridAlg_zero {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    runProb (hybridAlg 0) φ π x = (1 / 2 : ℝ) ^ n := by
  unfold runProb
  have h1 : ∀ k : Fin n, stepProb (hybridAlg 0) φ π k x = (1 / 2 : ℝ) := by
    intro k; unfold stepProb hybridAlg; cases x (π k) <;> norm_num
  rw [Finset.prod_congr rfl (fun k _ => h1 k), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma runProb_hybridAlg_full {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    runProb (hybridAlg n) φ π x = runProb algDG φ π x := by
  unfold runProb stepProb hybridAlg
  apply Finset.prod_congr rfl; intro k _
  simp [k.isLt]

lemma prefixProb_hybridAlg {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) (s : Nat)
    (x : Fin n → Bool) :
    prefixProb (hybridAlg s) φ π s x = prefixProb algDG φ π s x := by
  unfold prefixProb
  apply Finset.prod_congr rfl; intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  unfold stepProb hybridAlg
  simp [hj]

lemma suffixProb_hybridAlg {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) {s t : Nat}
    (hst : s ≤ t) (_htn : t ≤ n) (x : Fin n → Bool) :
    suffixProb (hybridAlg s) φ π t x = (1 / 2 : ℝ) ^ (n - t) := by
  unfold suffixProb
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => t ≤ j.val),
      stepProb (hybridAlg s) φ π j x = (1 / 2 : ℝ) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hnot : ¬ j.val < s := by omega
    unfold stepProb hybridAlg
    simp only [hnot, ↓reduceIte]
    cases x (π j) <;> norm_num
  rw [Finset.prod_congr rfl h1, Finset.prod_const]
  congr 1
  have hcard : ((Finset.univ : Finset (Fin n)).filter (fun j => t ≤ j.val)).card = n - t := by
    have hbij : ((Finset.univ : Finset (Fin n)).filter (fun j => t ≤ j.val)).card =
        (Finset.Ico t n).card := by
      refine Finset.card_bij (fun j _ => j.val)
        (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact Finset.mem_Ico.mpr ⟨hj, j.isLt⟩)
        (fun j₁ _ j₂ _ h => Fin.ext h)
        (fun m hm => by
          rw [Finset.mem_Ico] at hm
          exact ⟨⟨m, hm.2⟩, by simp [hm.1], rfl⟩)
    rw [hbij, Nat.card_Ico]
  exact hcard

/-- Signed step contribution of a single clause `C` to `A_k - B_k` at step `k`. -/
noncomputable def clauseStepDiff {n : Nat} (σ : Fin n → Bool) (π : Equiv.Perm (Fin n))
    (k : Fin n) (x : Fin n → Bool) (C : WClause n) : ℝ :=
  if isTaut C then 0
  else
    let sign := if litSign C (π k) == σ (π k) then (1 : ℝ) else -1
    let mult := (if isUndecAt (histOf π x k.val) C && decide (π k ∈ varSet C) then (1 : ℝ) else 0) +
                (if isUnitAt (histOf π x k.val) (π k) C then (1 : ℝ) else 0)
    C.weight * sign * mult

/-- Total `A_k - B_k` at step `k`. -/
noncomputable def stepDiff {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → Bool) : ℝ :=
  (stepFG φ σ π k x - stepTB φ σ π k x) - (stepFB φ σ π k x - stepTG φ σ π k x)

lemma stepDiff_eq_sum_clauses {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → Bool) :
    stepDiff φ σ π k x = ∑ i : Fin φ.length, clauseStepDiff σ π k x φ[i.val] := by
  unfold stepDiff stepFG stepFB stepTG stepTB fWeight tWeight
  rw [list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  set C := φ[i.val]
  unfold clauseStepDiff
  cases ht : isTaut C
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hs : (litSign C (π k) == σ (π k))
    · have hsN : (litSign C (π k) == !(σ (π k))) = true := by
        cases h1 : litSign C (π k) <;> cases h2 : σ (π k) <;> simp_all
      simp only [hsN, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true]
      split_ifs <;> ring
    · have hsN : (litSign C (π k) == !(σ (π k))) = false := by
        cases h1 : litSign C (π k) <;> cases h2 : σ (π k) <;> simp_all
      simp only [hsN, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true]
      split_ifs <;> ring
  · simp [isUndecAt, isUnitAt, ht]

/-- Under uniform `Bern(1/2)` on all variables arriving after step `s`, the expected future contribution
of any single non-tautological clause `C` to `∑_{k ≥ max K (s+1)} clauseStepDiff k C` has absolute value
at most `2 * C.weight` (independent of clause length!). -/
lemma future_clause_rand_bound {n : Nat} (σ : Fin n → Bool) (π : Equiv.Perm (Fin n))
    (K s : Nat) (_hs : s < n) (y : Fin n → Bool) {C : WClause n} (hnt : isTaut C = false) :
    let F := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val ≤ s → x (π j) = y (π j))
    |∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) *
        ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s < k.val),
          clauseStepDiff σ π k x C| ≤ 2 * C.weight := by
  dsimp only
  set F := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val ≤ s → x (π j) = y (π j))
  -- Triangle inequality: bring `|` inside `∑_k` and `∑_x`, then bound by `2 * C.weight` using survival probs `(1/2)^m`!
  -- Let `R` be the set of indices `k > s` with `π k ∈ varSet C`!
  let R := (Finset.univ : Finset (Fin n)).filter (fun k => s < k.val ∧ π k ∈ varSet C)
  have htri :
      |∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) *
          ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s < k.val),
            clauseStepDiff σ π k x C| ≤
      C.weight * ∑ k ∈ R, ∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) *
        ((if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0) +
         (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0)) := by
    calc
      |∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) *
          ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s < k.val),
            clauseStepDiff σ π k x C|
        ≤ ∑ x ∈ F, |((1 / 2 : ℝ) ^ (n - (s + 1))) *
            ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s < k.val),
              clauseStepDiff σ π k x C| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) *
            ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s < k.val),
              |clauseStepDiff σ π k x C| := by
          apply Finset.sum_le_sum; intro x _
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) *
            ∑ k ∈ R, C.weight *
              ((if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0) +
               (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0)) := by
          apply Finset.sum_le_sum; intro x _
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsub : ∀ k : Fin n, s < k.val →
              |clauseStepDiff σ π k x C| ≤
                if k ∈ R then C.weight *
                  ((if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0) +
                   (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0)) else 0 := by
            intro k hsk
            by_cases hm : π k ∈ varSet C
            · have hkR : k ∈ R := by simp [R, hsk, hm]
              simp only [hkR, ↓reduceIte]
              unfold clauseStepDiff
              simp only [hnt, Bool.false_eq_true, ↓reduceIte, hm, decide_true, Bool.and_true]
              rw [abs_mul, abs_mul, abs_of_nonneg C.weight_nonneg]
              have hsign1 : |(if (litSign C (π k) == σ (π k)) = true then (1 : ℝ) else -1)| = 1 := by
                split_ifs <;> norm_num
              rw [hsign1, mul_one, abs_of_nonneg (by positivity)]
            · have hkR : k ∉ R := by simp [R, hm]
              simp only [hkR, ↓reduceIte]
              unfold clauseStepDiff isUnitAt
              simp [hnt, hm]
          calc
            ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s < k.val), |clauseStepDiff σ π k x C|
              ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => s < k.val), |clauseStepDiff σ π k x C| := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.2
                · intro k _ _; exact abs_nonneg _
            _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => s < k.val),
                  if k ∈ R then C.weight *
                    ((if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0) +
                     (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0)) else 0 := by
                apply Finset.sum_le_sum; intro k hk
                exact hsub k (Finset.mem_filter.mp hk).2
            _ = ∑ k ∈ R, C.weight *
                  ((if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0) +
                   (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0)) := by
                rw [← Finset.sum_filter]
                congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, R]
                tauto
      _ = C.weight * ∑ k ∈ R, ∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) *
            ((if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0) +
             (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro x _
          ring
  refine le_trans htri ?_
  suffices hsum2 :
      ∑ k ∈ R, ∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) *
          ((if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0) +
           (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0)) ≤ 2 by
    nlinarith [C.weight_nonneg]
  -- Count exact number of `x ∈ F` that falsify all `j ∈ R` with `j < k`: it is `2^(n - (s+1) - m)`!
  have hcount : ∀ S : Finset (Fin n), (∀ j ∈ S, s < j.val) →
      ((F.filter (fun x => ∀ j ∈ S, x (π j) = !(litSign C (π j)))).card : ℝ) * ((1 / 2 : ℝ) ^ (n - (s + 1))) =
        (1 / 2 : ℝ) ^ S.card := by
    intro S hS
    -- Bijection with functions on `U := {j : Fin n | s < j.val ∧ j ∉ S}`!
    let U := (Finset.univ : Finset (Fin n)).filter (fun j => s < j.val ∧ j ∉ S)
    let e : {x // x ∈ F.filter (fun x => ∀ j ∈ S, x (π j) = !(litSign C (π j)))} ≃ (U → Bool) :=
      { toFun := fun x j => x.1 (π j.1)
        invFun := fun f =>
          ⟨fun v =>
            let j := π.symm v
            if h1 : j.val ≤ s then y v
            else if h2 : j ∈ S then !(litSign C v)
            else f ⟨j, by simp [U]; exact ⟨by omega, h2⟩⟩, by
            simp only [Finset.mem_filter, F, Finset.mem_univ, true_and]
            constructor
            · intro j hj; simp [hj]
            · intro j hj; have hgt : ¬ j.val ≤ s := by have := hS j hj; omega
              simp [hgt, hj]⟩
        left_inv := by
          rintro ⟨x, hx⟩
          ext v
          simp only [Finset.mem_filter, F, Finset.mem_univ, true_and] at hx
          dsimp only
          split_ifs with h1 h2
          · simpa using (hx.1 (π.symm v) h1).symm
          · simpa using (hx.2 (π.symm v) h2).symm
          · simp
        right_inv := by
          intro f; funext ⟨j, hj⟩
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have h1 : ¬ j.val ≤ s := by omega
          simp [h1, hj.2] }
    have hcard_eq : (F.filter (fun x => ∀ j ∈ S, x (π j) = !(litSign C (π j)))).card = 2 ^ U.card := by
      have h1 := Fintype.card_congr e
      simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] at h1
      exact h1
    have hUS : U.card + S.card = n - (s + 1) := by
      have hdisj : Disjoint U S := by
        rw [Finset.disjoint_left]; intro j hjU hjS
        exact (Finset.mem_filter.mp hjU).2.2 hjS
      have hunion : U ∪ S = (Finset.univ : Finset (Fin n)).filter (fun j => s < j.val) := by
        ext j; simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h1, _⟩ | h2); exact h1; exact hS j h2
        · intro h1; by_cases h2 : j ∈ S; exact Or.inr h2; exact Or.inl ⟨h1, h2⟩
      have htot : ((Finset.univ : Finset (Fin n)).filter (fun j => s < j.val)).card = n - (s + 1) := by
        have hbij : ((Finset.univ : Finset (Fin n)).filter (fun j => s < j.val)).card = (Finset.Ico (s + 1) n).card := by
          refine Finset.card_bij (fun j _ => j.val)
            (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact Finset.mem_Ico.mpr ⟨hj, j.isLt⟩)
            (fun j₁ _ j₂ _ h => Fin.ext h)
            (fun m hm => by rw [Finset.mem_Ico] at hm; exact ⟨⟨m, hm.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩)
        rw [hbij, Nat.card_Ico]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, htot]
    rw [hcard_eq, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ U.card * (1 / 2 : ℝ) ^ (U.card + S.card) = (1 / 2 : ℝ) ^ S.card := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    rw [← hUS]
    exact hpow
  -- Bound each `k ∈ R` using `R_lt k := R.filter (· < k)`:
  -- `isUndecAt (histOf π x k) C = true` implies `∀ j ∈ R_lt k, x (π j) = !(litSign C (π j))`!
  -- And `isUnitAt (histOf π x k) (π k) C = true` implies `k` is the MAXIMUM of `R` (no `j ∈ R` with `j > k`)!
  have hterm : ∀ k ∈ R,
      ∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) *
          ((if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0) +
           (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0)) ≤
      (1 / 2 : ℝ) ^ (R.filter (fun j => j < k)).card +
        if (∀ j ∈ R, j ≤ k) then (1 / 2 : ℝ) ^ (R.filter (fun j => j < k)).card else 0 := by
    intro k hkR
    let Rlt := R.filter (fun j => j < k)
    have hRlt_gt : ∀ j ∈ Rlt, s < j.val := fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2.1
    have hund_imp : ∀ x ∈ F, isUndecAt (histOf π x k.val) C = true →
        ∀ j ∈ Rlt, x (π j) = !(litSign C (π j)) := by
      intro x _ hund j hj
      unfold isUndecAt at hund
      rw [hnt, isSatByHist_histOf_iff π x (le_of_lt k.isLt) hnt] at hund
      have hXF : cX π x k.val C = false := by simpa using hund
      have hnot : ¬ (x (π j) = litSign C (π j)) := by
        intro heq
        have hjmem : π j ∈ varSet C := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2.2
        have hjlt : j.val < k.val := (Finset.mem_filter.mp hj).2
        have hT : cX π x k.val C = true := by
          unfold cX; simp only [decide_eq_true_eq]; exact ⟨j, hjlt, hjmem, heq⟩
        rw [hT] at hXF; exact Bool.noConfusion hXF
      cases h1 : x (π j) <;> cases h2 : litSign C (π j) <;> simp_all
    have hunit_imp : ∀ x ∈ F, isUnitAt (histOf π x k.val) (π k) C = true →
        (∀ j ∈ R, j ≤ k) ∧ (∀ j ∈ Rlt, x (π j) = !(litSign C (π j))) := by
      intro x hx hu
      have hspec := (isUnitAt_histOf_iff π x k hnt).mp hu
      have hund : isUndecAt (histOf π x k.val) C = true := by
        unfold isUnitAt at hu; simp only [Bool.and_eq_true] at hu; exact hu.1.1
      refine ⟨fun j hjR => ?_, hund_imp x hx hund⟩
      by_contra hgt
      push Not at hgt
      exact hspec.2.2 ⟨j, hgt, (Finset.mem_filter.mp hjR).2.2⟩
    have h1 : ∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) * (if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0) ≤
        (1 / 2 : ℝ) ^ Rlt.card := by
      rw [← hcount Rlt hRlt_gt]
      calc
        ∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) * (if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0)
          ≤ ∑ x ∈ F, if x ∈ F.filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j)))
              then (1 / 2 : ℝ) ^ (n - (s + 1)) else 0 := by
            apply Finset.sum_le_sum; intro x hx
            cases hu : isUndecAt (histOf π x k.val) C
            · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; split_ifs <;> positivity
            · have hm : x ∈ F.filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j))) :=
                Finset.mem_filter.mpr ⟨hx, hund_imp x hx hu⟩
              simp [hm]
        _ = ∑ _x ∈ F.filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j))), (1 / 2 : ℝ) ^ (n - (s + 1)) := by
            rw [← Finset.sum_filter]; congr 1; ext x; simp only [Finset.mem_filter]; tauto
        _ = ((F.filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j)))).card : ℝ) *
              (1 / 2 : ℝ) ^ (n - (s + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) * (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0) ≤
        if (∀ j ∈ R, j ≤ k) then (1 / 2 : ℝ) ^ Rlt.card else 0 := by
      split_ifs with hmax
      · rw [← hcount Rlt hRlt_gt]
        calc
          ∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) * (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0)
            ≤ ∑ x ∈ F, if x ∈ F.filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j)))
                then (1 / 2 : ℝ) ^ (n - (s + 1)) else 0 := by
              apply Finset.sum_le_sum; intro x hx
              cases hu : isUnitAt (histOf π x k.val) (π k) C
              · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; split_ifs <;> positivity
              · have hm : x ∈ F.filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j))) :=
                  Finset.mem_filter.mpr ⟨hx, (hunit_imp x hx hu).2⟩
                simp [hm]
          _ = ∑ _x ∈ F.filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j))), (1 / 2 : ℝ) ^ (n - (s + 1)) := by
              rw [← Finset.sum_filter]; congr 1; ext x; simp only [Finset.mem_filter]; tauto
          _ = ((F.filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j)))).card : ℝ) *
                (1 / 2 : ℝ) ^ (n - (s + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      ·
        have hzero : ∀ x ∈ F, isUnitAt (histOf π x k.val) (π k) C = false := by
          intro x hx; rw [Bool.eq_false_iff]; intro hu; exact hmax (hunit_imp x hx hu).1
        apply le_of_eq
        apply Finset.sum_eq_zero; intro x hx; rw [hzero x hx]; simp
    calc
      ∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) *
          ((if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0) +
           (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0))
        = (∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) * (if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0)) +
          (∑ x ∈ F, ((1 / 2 : ℝ) ^ (n - (s + 1))) * (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _; ring
      _ ≤ _ := add_le_add h1 h2
  -- Sum over `k ∈ R`: the ranks `(R.filter (· < k)).card` are a bijection with `0 .. R.card - 1`, and max has rank `R.card - 1`!
  refine le_trans (Finset.sum_le_sum hterm) ?_
  by_cases hRempty : R = ∅
  · simp [hRempty]
  · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hRempty
    -- Bijection `k ∈ R ↦ (R.filter (· < k)).card ∈ range R.card`
    have hgeom : ∀ (S : Finset (Fin n)), S.Nonempty →
        ∑ k ∈ S, ((1 / 2 : ℝ) ^ (S.filter (fun j => j < k)).card +
          if (∀ j ∈ S, j ≤ k) then (1 / 2 : ℝ) ^ (S.filter (fun j => j < k)).card else 0) = 2 := by
      intro S hS
      generalize hm : S.card = m
      induction m generalizing S with
      | zero => exfalso; exact (Finset.card_pos.mpr hS).ne' hm
      | succ m ih =>
          let mx := S.max' hS
          have hmx_mem : mx ∈ S := Finset.max'_mem S hS
          have hmx_le : ∀ j ∈ S, j ≤ mx := fun j hj => Finset.le_max' S j hj
          let T := S.erase mx
          have hS_eq : S = insert mx T := (Finset.insert_erase hmx_mem).symm
          have hT_card : T.card = m := by rw [Finset.card_erase_of_mem hmx_mem, hm]; omega
          have hSlt_mx : S.filter (fun j => j < mx) = T := by
            ext j; simp only [Finset.mem_filter, T, Finset.mem_erase]
            constructor
            · rintro ⟨hjS, hjlt⟩; exact ⟨ne_of_lt hjlt, hjS⟩
            · rintro ⟨hne, hjS⟩; exact ⟨hjS, lt_of_le_of_ne (hmx_le j hjS) hne⟩
          cases m with
          | zero =>
              have hTempty : T = ∅ := Finset.card_eq_zero.mp hT_card
              have hS1 : S = {mx} := by rw [hS_eq, hTempty]; rfl
              rw [hS1, Finset.sum_singleton]
              have hfilt0 : ({mx} : Finset (Fin n)).filter (fun j => j < mx) = ∅ := by
                ext j; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
                  iff_false, not_and]; rintro rfl; exact lt_irrefl _
              rw [hfilt0]; norm_num
          | succ m' =>
              have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
              let mxT := T.max' hTne
              have hmxT_mem : mxT ∈ T := Finset.max'_mem T hTne
              have hT_sum := ih T hTne hT_card
              rw [← Finset.add_sum_erase S _ hmx_mem]
              change ((1 / 2 : ℝ) ^ (S.filter (fun j => j < mx)).card +
                  if (∀ j ∈ S, j ≤ mx) then (1 / 2 : ℝ) ^ (S.filter (fun j => j < mx)).card else 0) +
                ∑ k ∈ T, ((1 / 2 : ℝ) ^ (S.filter (fun j => j < k)).card +
                  if (∀ j ∈ S, j ≤ k) then (1 / 2 : ℝ) ^ (S.filter (fun j => j < k)).card else 0) = 2
              rw [hSlt_mx, hT_card]
              have hite : (if (∀ j ∈ S, j ≤ mx) then (1 / 2 : ℝ) ^ (m' + 1) else 0) = (1 / 2 : ℝ) ^ (m' + 1) := by
                split_ifs; rfl
              rw [hite]
              have hT_congr : ∑ k ∈ T, ((1 / 2 : ℝ) ^ (S.filter (fun j => j < k)).card +
                    if (∀ j ∈ S, j ≤ k) then (1 / 2 : ℝ) ^ (S.filter (fun j => j < k)).card else 0) =
                  ∑ k ∈ T, (1 / 2 : ℝ) ^ (T.filter (fun j => j < k)).card := by
                apply Finset.sum_congr rfl; intro k hkT
                have hk_lt : k < mx :=
                  lt_of_le_of_ne (hmx_le k (Finset.mem_of_mem_erase hkT)) (Finset.ne_of_mem_erase hkT)
                have hnotmax : ¬ ∀ j ∈ S, j ≤ k := fun hall => not_le_of_gt hk_lt (hall mx hmx_mem)
                have hfilt_eq : S.filter (fun j => j < k) = T.filter (fun j => j < k) := by
                  ext j; simp only [Finset.mem_filter, T, Finset.mem_erase]
                  constructor
                  · rintro ⟨hjS, hjk⟩; exact ⟨⟨ne_of_lt (lt_trans hjk hk_lt), hjS⟩, hjk⟩
                  · rintro ⟨⟨_, hjS⟩, hjk⟩; exact ⟨hjS, hjk⟩
                simp [hnotmax, hfilt_eq]
              have hT_split :
                  ∑ k ∈ T, ((1 / 2 : ℝ) ^ (T.filter (fun j => j < k)).card +
                    if (∀ j ∈ T, j ≤ k) then (1 / 2 : ℝ) ^ (T.filter (fun j => j < k)).card else 0) =
                  (∑ k ∈ T, (1 / 2 : ℝ) ^ (T.filter (fun j => j < k)).card) + (1 / 2 : ℝ) ^ m' := by
                rw [Finset.sum_add_distrib]
                congr 1
                have huniq : ∀ k ∈ T, (∀ j ∈ T, j ≤ k) ↔ k = mxT := by
                  intro k hkT; constructor
                  · intro h; exact le_antisymm (Finset.le_max' T k hkT) (h mxT hmxT_mem)
                  · rintro rfl j hjT; exact Finset.le_max' T j hjT
                rw [Finset.sum_eq_single mxT]
                · have hfiltT : T.filter (fun j => j < mxT) = T.erase mxT := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_erase]
                    constructor
                    · rintro ⟨hjT, hjlt⟩; exact ⟨ne_of_lt hjlt, hjT⟩
                    · rintro ⟨hne, hjT⟩; exact ⟨hjT, lt_of_le_of_ne (Finset.le_max' T j hjT) hne⟩
                  have hcT : (T.filter (fun j => j < mxT)).card = m' := by
                    rw [hfiltT, Finset.card_erase_of_mem hmxT_mem, hT_card]; omega
                  rw [hcT]
                  split_ifs with h
                  · rfl
                  · exfalso; exact h (fun j hj => Finset.le_max' T j hj)
                · intro k hkT hne
                  have hnot : ¬ ∀ j ∈ T, j ≤ k := by rw [huniq k hkT]; exact hne
                  simp [hnot]
                · intro h; exact absurd hmxT_mem h
              rw [hT_congr]
              have hpow_step : (1 / 2 : ℝ) ^ (m' + 1) + (1 / 2 : ℝ) ^ (m' + 1) = (1 / 2 : ℝ) ^ m' := by
                rw [pow_succ]; ring
              linarith
    exact le_of_eq (hgeom R hRne)

/-- One-step hybrid difference bound for any window start `K`:
`|E_{hybrid (s+1)}[G_K] - E_{hybrid s}[G_K]| ≤ E_{algDG}[2 * |pG_s - 1/2| * (A_s + B_s)]`. -/
lemma hybrid_step_diff_le {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) (π : Equiv.Perm (Fin n))
    (K : Nat) (s : Fin n) :
    let G := fun x => ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val),
      stepDiff φ σ π k x
    |(∑ x : Fin n → Bool, runProb (hybridAlg (s.val + 1)) φ π x * G x) -
     (∑ x : Fin n → Bool, runProb (hybridAlg s.val) φ π x * G x)| ≤
      ∑ x : Fin n → Bool, runProb algDG φ π x *
        (2 * |stepPG φ σ π s x - 1 / 2| *
          ((stepFG φ σ π s x - stepTB φ σ π s x) + (stepFB φ σ π s x - stepTG φ σ π s x))) := by
  dsimp only
  set G := fun x : Fin n → Bool => ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val),
    stepDiff φ σ π k x
  -- Rewrite LHS as sum over prefix-fibers at `s`!
  let proj : (Fin n → Bool) → (Fin n → Bool) :=
    fun x v => if (π.symm v).val < s.val then x v else false
  have hsplit_fiber :
      (∑ x : Fin n → Bool, runProb (hybridAlg (s.val + 1)) φ π x * G x) -
      (∑ x : Fin n → Bool, runProb (hybridAlg s.val) φ π x * G x) =
      ∑ y : Fin n → Bool, ∑ x ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun x => proj x = y),
        (runProb (hybridAlg (s.val + 1)) φ π x - runProb (hybridAlg s.val) φ π x) * G x := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := proj) (fun _ _ => Finset.mem_univ _)]
  rw [hsplit_fiber]
  -- Also split RHS over the same fibers of `proj`!
  conv_rhs =>
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := proj) (fun _ _ => Finset.mem_univ _)]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum; intro y _
  by_cases hy : ∃ x0 : Fin n → Bool, proj x0 = y
  · rcases hy with ⟨x0, rfl⟩
    let S := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => proj x = proj x0)
    have hS_eq : S = (Finset.univ : Finset (Fin n → Bool)).filter
        (fun x => ∀ j : Fin n, j.val < s.val → x (π j) = x0 (π j)) := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h j hj
        have h1 := congrFun h (π j); dsimp only [proj] at h1
        simp only [Equiv.symm_apply_apply, hj, ↓reduceIte] at h1; exact h1
      · intro h; funext v; dsimp only [proj]; split_ifs with hv
        · simpa using h (π.symm v) hv
        · rfl
    -- Evaluate RHS on fiber `S`: constant inside `S`, so `= prefixProb algDG s x0 * (2 * |pG - 1/2| * (A_s + B_s))`!
    have hrhs_S :
        ∑ x ∈ S, runProb algDG φ π x *
          (2 * |stepPG φ σ π s x - 1 / 2| *
            ((stepFG φ σ π s x - stepTB φ σ π s x) + (stepFB φ σ π s x - stepTG φ σ π s x))) =
        prefixProb algDG φ π s.val x0 *
          (2 * |stepPG φ σ π s x0 - 1 / 2| *
            ((stepFG φ σ π s x0 - stepTB φ σ π s x0) + (stepFB φ σ π s x0 - stepTG φ σ π s x0))) := by
      rw [hS_eq]
      have hcongr : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)).filter
          (fun x => ∀ j : Fin n, j.val < s.val → x (π j) = x0 (π j)),
          runProb algDG φ π x *
            (2 * |stepPG φ σ π s x - 1 / 2| *
              ((stepFG φ σ π s x - stepTB φ σ π s x) + (stepFB φ σ π s x - stepTG φ σ π s x))) =
          (prefixProb algDG φ π s.val x0 *
            (2 * |stepPG φ σ π s x0 - 1 / 2| *
              ((stepFG φ σ π s x0 - stepTB φ σ π s x0) + (stepFB φ σ π s x0 - stepTG φ σ π s x0)))) *
            suffixProb algDG φ π s.val x := by
        intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hh : histOf π x s.val = histOf π x0 s.val := histOf_congr π hx
        have hpre : prefixProb algDG φ π s.val x = prefixProb algDG φ π s.val x0 := by
          unfold prefixProb; apply Finset.prod_congr rfl; intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          unfold stepProb; rw [histOf_congr π (fun i hi => hx i (lt_trans hi hj)), hx j hj]
        rw [runProb_eq_prefix_mul_suffix algDG φ π s.val x, hpre]
        unfold stepPG stepFG stepFB stepTG stepTB; simp only [hh]; ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
        sum_suffixProb_eq_one algDG φ π (n - s.val) s.val (by omega) x0, mul_one]
    change |∑ x ∈ S, (runProb (hybridAlg (s.val + 1)) φ π x - runProb (hybridAlg s.val) φ π x) * G x| ≤
      ∑ x ∈ S, runProb algDG φ π x *
        (2 * |stepPG φ σ π s x - 1 / 2| *
          ((stepFG φ σ π s x - stepTB φ σ π s x) + (stepFB φ σ π s x - stepTG φ σ π s x)))
    rw [hrhs_S]
    -- On `S`, split into `ST := {x ∈ S | x (π s) = true}` and `SF := {x ∈ S | x (π s) = false}`!
    let yT := Function.update x0 (π s) true
    let yF := Function.update x0 (π s) false
    let ST := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val ≤ s.val → x (π j) = yT (π j))
    let SF := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j : Fin n, j.val ≤ s.val → x (π j) = yF (π j))
    have hST_eq : S.filter (fun x => x (π s) = true) = ST := by
      rw [hS_eq]; ext x; simp only [ST, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpre, hv⟩ j hj
        by_cases hjs : j = s
        · subst hjs; simp [yT, hv]
        · have hne : π j ≠ π s := fun h => hjs (π.injective h)
          have hlt : j.val < s.val := lt_of_le_of_ne hj (fun h => hjs (Fin.ext h))
          simp [yT, hne, hpre j hlt]
      · intro h; refine ⟨fun j hj => ?_, ?_⟩
        · have hne : π j ≠ π s := fun heq => by have := congrArg Fin.val (π.injective heq); omega
          simpa [yT, hne] using h j (le_of_lt hj)
        · simpa [yT] using h s le_rfl
    have hSF_eq : S.filter (fun x => x (π s) = false) = SF := by
      rw [hS_eq]; ext x; simp only [SF, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpre, hv⟩ j hj
        by_cases hjs : j = s
        · subst hjs; simp [yF, hv]
        · have hne : π j ≠ π s := fun h => hjs (π.injective h)
          have hlt : j.val < s.val := lt_of_le_of_ne hj (fun h => hjs (Fin.ext h))
          simp [yF, hne, hpre j hlt]
      · intro h; refine ⟨fun j hj => ?_, ?_⟩
        · have hne : π j ≠ π s := fun heq => by have := congrArg Fin.val (π.injective heq); omega
          simpa [yF, hne] using h j (le_of_lt hj)
        · simpa [yF] using h s le_rfl
    have hpart : S = ST ∪ SF := by
      rw [← hST_eq, ← hSF_eq]; ext x; simp only [Finset.mem_union, Finset.mem_filter]; cases x (π s) <;> simp
    have hdisj : Disjoint ST SF := by
      rw [← hST_eq, ← hSF_eq, Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; exact Bool.noConfusion h2.2
    set p_s := algDG.prob n s.val (π s) (revealed φ π s.val) (histOf π x0 s.val)
    have hdiff_T : ∀ x ∈ ST,
        runProb (hybridAlg (s.val + 1)) φ π x - runProb (hybridAlg s.val) φ π x =
          prefixProb algDG φ π s.val x0 * (p_s - 1 / 2) * (1 / 2 : ℝ) ^ (n - (s.val + 1)) := by
      intro x hx
      rw [← hST_eq, Finset.mem_filter, hS_eq, Finset.mem_filter] at hx
      have hh : histOf π x s.val = histOf π x0 s.val := histOf_congr π hx.1.2
      have hpre_eq : prefixProb algDG φ π s.val x = prefixProb algDG φ π s.val x0 := by
        unfold prefixProb; apply Finset.prod_congr rfl; intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        unfold stepProb; rw [histOf_congr π (fun i hi => hx.1.2 i (lt_trans hi hj)), hx.1.2 j hj]
      rw [runProb_eq_prefix_mul_suffix (hybridAlg (s.val + 1)) φ π (s.val + 1) x,
          runProb_eq_prefix_mul_suffix (hybridAlg s.val) φ π (s.val + 1) x,
          suffixProb_hybridAlg φ π le_rfl s.isLt x,
          suffixProb_hybridAlg φ π (Nat.le_succ _) s.isLt x,
          prefixProb_succ _ _ _ s.isLt, prefixProb_succ _ _ _ s.isLt]
      have hpre1 : prefixProb (hybridAlg (s.val + 1)) φ π s.val x = prefixProb algDG φ π s.val x := by
        unfold prefixProb; apply Finset.prod_congr rfl; intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        unfold stepProb hybridAlg; simp [Nat.lt_succ_of_lt hj]
      rw [hpre1, prefixProb_hybridAlg, hpre_eq]
      unfold stepProb hybridAlg
      simp only [Nat.lt_succ_self, lt_self_iff_false, ↓reduceIte, hx.2, hh]
      change prefixProb algDG φ π s.val x0 * p_s * (1 / 2 : ℝ) ^ (n - (s.val + 1)) -
        prefixProb algDG φ π s.val x0 * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - (s.val + 1)) = _
      ring
    have hdiff_F : ∀ x ∈ SF,
        runProb (hybridAlg (s.val + 1)) φ π x - runProb (hybridAlg s.val) φ π x =
          - (prefixProb algDG φ π s.val x0 * (p_s - 1 / 2) * (1 / 2 : ℝ) ^ (n - (s.val + 1))) := by
      intro x hx
      rw [← hSF_eq, Finset.mem_filter, hS_eq, Finset.mem_filter] at hx
      have hh : histOf π x s.val = histOf π x0 s.val := histOf_congr π hx.1.2
      have hpre_eq : prefixProb algDG φ π s.val x = prefixProb algDG φ π s.val x0 := by
        unfold prefixProb; apply Finset.prod_congr rfl; intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        unfold stepProb; rw [histOf_congr π (fun i hi => hx.1.2 i (lt_trans hi hj)), hx.1.2 j hj]
      rw [runProb_eq_prefix_mul_suffix (hybridAlg (s.val + 1)) φ π (s.val + 1) x,
          runProb_eq_prefix_mul_suffix (hybridAlg s.val) φ π (s.val + 1) x,
          suffixProb_hybridAlg φ π le_rfl s.isLt x,
          suffixProb_hybridAlg φ π (Nat.le_succ _) s.isLt x,
          prefixProb_succ _ _ _ s.isLt, prefixProb_succ _ _ _ s.isLt]
      have hpre1 : prefixProb (hybridAlg (s.val + 1)) φ π s.val x = prefixProb algDG φ π s.val x := by
        unfold prefixProb; apply Finset.prod_congr rfl; intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        unfold stepProb hybridAlg; simp [Nat.lt_succ_of_lt hj]
      rw [hpre1, prefixProb_hybridAlg, hpre_eq]
      unfold stepProb hybridAlg
      simp only [Nat.lt_succ_self, lt_self_iff_false, ↓reduceIte, hx.2, Bool.false_eq_true, hh]
      change prefixProb algDG φ π s.val x0 * (1 - p_s) * (1 / 2 : ℝ) ^ (n - (s.val + 1)) -
        prefixProb algDG φ π s.val x0 * (1 - 1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - (s.val + 1)) = _
      ring
    -- Factor out `prefixProb algDG s x0 * (p_s - 1/2)`!
    have hfactor :
        ∑ x ∈ S, (runProb (hybridAlg (s.val + 1)) φ π x - runProb (hybridAlg s.val) φ π x) * G x =
        prefixProb algDG φ π s.val x0 * (p_s - 1 / 2) *
          ((∑ x ∈ ST, ((1 / 2 : ℝ) ^ (n - (s.val + 1))) * G x) -
           (∑ x ∈ SF, ((1 / 2 : ℝ) ^ (n - (s.val + 1))) * G x)) := by
      rw [hpart, Finset.sum_union hdisj]
      have hT : ∑ x ∈ ST, (runProb (hybridAlg (s.val + 1)) φ π x - runProb (hybridAlg s.val) φ π x) * G x =
          prefixProb algDG φ π s.val x0 * (p_s - 1 / 2) * ∑ x ∈ ST, ((1 / 2 : ℝ) ^ (n - (s.val + 1))) * G x := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x hx; rw [hdiff_T x hx]; ring
      have hF : ∑ x ∈ SF, (runProb (hybridAlg (s.val + 1)) φ π x - runProb (hybridAlg s.val) φ π x) * G x =
          - (prefixProb algDG φ π s.val x0 * (p_s - 1 / 2) * ∑ x ∈ SF, ((1 / 2 : ℝ) ^ (n - (s.val + 1))) * G x) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro x hx; rw [hdiff_F x hx]; ring
      rw [hT, hF]; ring
    rw [hfactor, abs_mul, abs_mul, abs_of_nonneg (prefixProb_nonneg algDG φ π s.val x0)]
    have hp_abs : |p_s - 1 / 2| = |stepPG φ σ π s x0 - 1 / 2| := by
      have heq := algDG_prob_eq_stepPG φ σ π s x0
      change p_s = if σ (π s) then stepPG φ σ π s x0 else 1 - stepPG φ σ π s x0 at heq
      rw [heq]
      cases σ (π s)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : 1 - stepPG φ σ π s x0 - 1 / 2 = -(stepPG φ σ π s x0 - 1 / 2) := by ring
        rw [this, abs_neg]
      · simp
    rw [hp_abs]
    suffices hGdiff :
        |(∑ x ∈ ST, ((1 / 2 : ℝ) ^ (n - (s.val + 1))) * G x) -
         (∑ x ∈ SF, ((1 / 2 : ℝ) ^ (n - (s.val + 1))) * G x)| ≤
        2 * ((stepFG φ σ π s x0 - stepTB φ σ π s x0) + (stepFB φ σ π s x0 - stepTG φ σ π s x0)) by
      have hnonneg : 0 ≤ prefixProb algDG φ π s.val x0 * |stepPG φ σ π s x0 - 1 / 2| :=
        mul_nonneg (prefixProb_nonneg algDG φ π s.val x0) (abs_nonneg _)
      calc
        prefixProb algDG φ π s.val x0 * |stepPG φ σ π s x0 - 1 / 2| * _
          ≤ prefixProb algDG φ π s.val x0 * |stepPG φ σ π s x0 - 1 / 2| *
              (2 * ((stepFG φ σ π s x0 - stepTB φ σ π s x0) + (stepFB φ σ π s x0 - stepTG φ σ π s x0))) :=
            mul_le_mul_of_nonneg_left hGdiff hnonneg
        _ = _ := by ring
    -- Pair `x ∈ ST` with `flip_s x := Function.update x (π s) false ∈ SF`!
    -- For every clause `C`:
    -- 1. All terms `k ≤ s` cancel identically between `x` and `flip_s x`!
    -- 2. If `C` is tautological, or already satisfied at `s`, or `π s ∉ varSet C`, or `C` is unit at `s`:
    --    ALL terms `k > s` are identical between `x` and `flip_s x`, so cancel to `0`!
    -- 3. Otherwise (`C` is undecided, non-unit, contains `π s`), ONE of `{yT, yF}` satisfies `C` at step `s`
    --    (giving `0` for all `k > s`), and the other has absolute value `≤ 2 * C.weight` by `future_clause_rand_bound`!
    let sw : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x (π s) false
    have hsw_bij : ∀ x ∈ ST, sw x ∈ SF := by
      intro x hx; simp only [ST, SF, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro j hj
      by_cases hjs : j = s
      · subst hjs; simp [sw, yF]
      · have hne : π j ≠ π s := fun h => hjs (π.injective h)
        have hlt : j.val < s.val := lt_of_le_of_ne hj (fun h => hjs (Fin.ext h))
        simpa [sw, yT, yF, hne] using hx j hj
    have hSF_eq_img : SF = ST.image sw := by
      ext z; simp only [Finset.mem_image]
      constructor
      · intro hz
        refine ⟨Function.update z (π s) true, ?_, ?_⟩
        · simp only [ST, SF, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          intro j hj
          by_cases hjs : j = s
          · subst hjs; simp [yT]
          · have hne : π j ≠ π s := fun h => hjs (π.injective h)
            simpa [yT, yF, hne] using hz j hj
        · funext v; simp only [sw]
          by_cases hv : v = π s
          · subst hv
            simp only [SF, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            have hzs : z (π s) = false := by simpa [yF] using hz s le_rfl
            simp [hzs]
          · simp [hv]
      · rintro ⟨x, hx, rfl⟩; exact hsw_bij x hx
    have hsw_inj : Set.InjOn sw (ST : Set (Fin n → Bool)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      funext v
      by_cases hv : v = π s
      · subst hv
        simp only [Finset.mem_coe, ST, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        have h1 : x₁ (π s) = true := by simpa [yT] using hx₁ s le_rfl
        have h2 : x₂ (π s) = true := by simpa [yT] using hx₂ s le_rfl
        rw [h1, h2]
      · have := congrFun heq v; simpa [sw, hv] using this
    -- Rewrite `G` as sum over clauses `i : Fin φ.length` and split `k ≤ s` vs `k > s`!
    have hG_clause : ∀ x : Fin n → Bool,
        G x = ∑ i : Fin φ.length,
          ((∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ k.val ≤ s.val),
              clauseStepDiff σ π k x φ[i.val]) +
           (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s.val < k.val),
              clauseStepDiff σ π k x φ[i.val])) := by
      intro x
      unfold G
      simp_rw [stepDiff_eq_sum_clauses]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_union]
      · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      · rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    -- On `ST` vs `SF`, the `k ≤ s` parts cancel identically!
    have hpre_cancel : ∀ i : Fin φ.length, ∀ x ∈ ST,
        (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ k.val ≤ s.val),
          clauseStepDiff σ π k x φ[i.val]) =
        (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ k.val ≤ s.val),
          clauseStepDiff σ π k (sw x) φ[i.val]) := by
      intro i x _
      apply Finset.sum_congr rfl; intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hhk : histOf π x k.val = histOf π (sw x) k.val := by
        apply histOf_congr; intro j hj
        have hne : π j ≠ π s := fun h => by have := congrArg Fin.val (π.injective h); omega
        simp [sw, hne]
      unfold clauseStepDiff; simp [hhk]
    have hdiff_by_clause :
        (∑ x ∈ ST, ((1 / 2 : ℝ) ^ (n - (s.val + 1))) * G x) -
        (∑ x ∈ SF, ((1 / 2 : ℝ) ^ (n - (s.val + 1))) * G x) =
        ∑ i : Fin φ.length,
          ((∑ x ∈ ST, ((1 / 2 : ℝ) ^ (n - (s.val + 1))) *
              ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s.val < k.val),
                clauseStepDiff σ π k x φ[i.val]) -
           (∑ x ∈ SF, ((1 / 2 : ℝ) ^ (n - (s.val + 1))) *
              ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s.val < k.val),
                clauseStepDiff σ π k x φ[i.val])) := by
      rw [hSF_eq_img, Finset.sum_image hsw_inj, ← Finset.sum_sub_distrib]
      have h1 : ∀ x ∈ ST,
          ((1 / 2 : ℝ) ^ (n - (s.val + 1))) * G x - ((1 / 2 : ℝ) ^ (n - (s.val + 1))) * G (sw x) =
          ∑ i : Fin φ.length,
            (((1 / 2 : ℝ) ^ (n - (s.val + 1))) *
              (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s.val < k.val),
                clauseStepDiff σ π k x φ[i.val]) -
             ((1 / 2 : ℝ) ^ (n - (s.val + 1))) *
              (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s.val < k.val),
                clauseStepDiff σ π k (sw x) φ[i.val])) := by
        intro x hx
        rw [hG_clause x, hG_clause (sw x), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [hpre_cancel i x hx]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_sub_distrib, Finset.sum_image hsw_inj]
    rw [hdiff_by_clause]
    -- Also express `2 * ((stepFG - stepTB) + (stepFB - stepTG))` as sum over `i : Fin φ.length`!
    have hAB_clauses :
        2 * ((stepFG φ σ π s x0 - stepTB φ σ π s x0) + (stepFB φ σ π s x0 - stepTG φ σ π s x0)) =
        ∑ i : Fin φ.length,
          if isUndecAt (histOf π x0 s.val) φ[i.val] = true ∧ π s ∈ varSet φ[i.val] ∧
             isUnitAt (histOf π x0 s.val) (π s) φ[i.val] = false
          then 2 * φ[i.val].weight else 0 := by
      unfold stepFG stepFB stepTG stepTB fWeight tWeight
      rw [list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      set C := φ[i.val]
      cases ht : isTaut C
      · cases hu : isUndecAt (histOf π x0 s.val) C
        · simp [isUnitAt, hu]
        · by_cases hm : π s ∈ varSet C
          · cases hunit : isUnitAt (histOf π x0 s.val) (π s) C
            · simp only [hm, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                Bool.false_and, sub_zero, and_self]
              cases litSign C (π s) <;> cases σ (π s) <;> simp
            · simp only [hm, decide_true, Bool.true_and, Bool.true_eq_false,
                and_false, ↓reduceIte]
              cases litSign C (π s) <;> cases σ (π s) <;> simp
          · simp [isUnitAt, hm]
      · simp [isUndecAt, isUnitAt, ht]
    rw [hAB_clauses]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    set C := φ[i.val]
    cases ht : isTaut C
    · split_ifs with hactive
      · -- One of `{true, false}` satisfies `C` at step `s`, making its future sum `0`!
        have hzero_sat : ∀ (b : Bool), b = litSign C (π s) →
            ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)).filter
                (fun x => ∀ j : Fin n, j.val ≤ s.val → x (π j) = Function.update x0 (π s) b (π j)),
              ∀ k : Fin n, s.val < k.val → clauseStepDiff σ π k x C = 0 := by
          intro b hb x hx k hsk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hxs : x (π s) = litSign C (π s) := by simpa [hb] using hx s le_rfl
          have hcX : cX π x k.val C = true := by
            unfold cX; simp only [decide_eq_true_eq]; exact ⟨s, hsk, hactive.2.1, hxs⟩
          have hund : isUndecAt (histOf π x k.val) C = false := by
            unfold isUndecAt; rw [ht, isSatByHist_histOf_iff π x (le_of_lt k.isLt) ht, hcX]; rfl
          unfold clauseStepDiff isUnitAt; simp [ht, hund]
        cases hls : litSign C (π s)
        · -- `litSign = false`: SF gives 0, ST bounded by `future_clause_rand_bound`!
          have hSF0 : ∑ x ∈ SF, ((1 / 2 : ℝ) ^ (n - (s.val + 1))) *
              ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s.val < k.val),
                clauseStepDiff σ π k x C = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            rw [Finset.sum_eq_zero (fun k hk => hzero_sat false hls.symm x hx k (Finset.mem_filter.mp hk).2.2), mul_zero]
          rw [hSF0, sub_zero]
          exact future_clause_rand_bound σ π K s.val s.isLt yT ht
        · -- `litSign = true`: ST gives 0, SF bounded by `future_clause_rand_bound`!
          have hST0 : ∑ x ∈ ST, ((1 / 2 : ℝ) ^ (n - (s.val + 1))) *
              ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s.val < k.val),
                clauseStepDiff σ π k x C = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            rw [Finset.sum_eq_zero (fun k hk => hzero_sat true hls.symm x hx k (Finset.mem_filter.mp hk).2.2), mul_zero]
          rw [hST0, zero_sub, abs_neg]
          exact future_clause_rand_bound σ π K s.val s.isLt yF ht
      · -- Inactive clause: ST and SF give IDENTICAL future contributions (via `sw`), so difference = 0!
        have hfut_eq : ∀ x ∈ ST, ∀ k : Fin n, s.val < k.val →
            clauseStepDiff σ π k x C = clauseStepDiff σ π k (sw x) C := by
          intro x hx k hsk
          simp only [ST, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hpre_x : ∀ j : Fin n, j.val < s.val → x (π j) = x0 (π j) := by
            intro j hj; have hne : π j ≠ π s := fun h => by have := congrArg Fin.val (π.injective h); omega
            simpa [yT, hne] using hx j (le_of_lt hj)
          have hpre_sw : ∀ j : Fin n, j.val < s.val → sw x (π j) = x0 (π j) := by
            intro j hj; have hne : π j ≠ π s := fun h => by have := congrArg Fin.val (π.injective h); omega
            simp [sw, hne, hpre_x j hj]
          by_cases hkm : π k ∈ varSet C
          · have hcX_eq : cX π x k.val C = cX π (sw x) k.val C := by
              by_cases hsat0 : cX π x0 s.val C = true
              · have hT1 : cX π x k.val C = true := by
                  unfold cX at hsat0 ⊢; simp only [decide_eq_true_eq] at hsat0 ⊢
                  rcases hsat0 with ⟨j, hj, hm, hs⟩; exact ⟨j, lt_trans hj hsk, hm, by rw [hpre_x j hj, hs]⟩
                have hT2 : cX π (sw x) k.val C = true := by
                  unfold cX at hsat0 ⊢; simp only [decide_eq_true_eq] at hsat0 ⊢
                  rcases hsat0 with ⟨j, hj, hm, hs⟩; exact ⟨j, lt_trans hj hsk, hm, by rw [hpre_sw j hj, hs]⟩
                rw [hT1, hT2]
              · have hund0 : isUndecAt (histOf π x0 s.val) C = true := by
                  unfold isUndecAt; rw [ht, isSatByHist_histOf_iff π x0 (le_of_lt s.isLt) ht]
                  simp [Bool.eq_false_iff.mpr hsat0]
                by_cases hm : π s ∈ varSet C
                · exfalso
                  have hunit0 : isUnitAt (histOf π x0 s.val) (π s) C = true := by
                    cases hu : isUnitAt (histOf π x0 s.val) (π s) C
                    · exfalso; exact hactive ⟨hund0, hm, hu⟩
                    · rfl
                  exact ((isUnitAt_histOf_iff π x0 s ht).mp hunit0).2.2 ⟨k, hsk, hkm⟩
                · apply Bool.eq_iff_iff.mpr; unfold cX; simp only [decide_eq_true_eq]
                  constructor
                  · rintro ⟨j, hj, hjm, hjs⟩; refine ⟨j, hj, hjm, ?_⟩
                    have hne : π j ≠ π s := fun h => hm (h ▸ hjm)
                    simpa [sw, hne] using hjs
                  · rintro ⟨j, hj, hjm, hjs⟩; refine ⟨j, hj, hjm, ?_⟩
                    have hne : π j ≠ π s := fun h => hm (h ▸ hjm)
                    simpa [sw, hne] using hjs
            unfold clauseStepDiff isUnitAt isUndecAt
            rw [ht, isSatByHist_histOf_iff π x (le_of_lt k.isLt) ht,
                isSatByHist_histOf_iff π (sw x) (le_of_lt k.isLt) ht, hcX_eq]
            have hmap : (histOf π x k.val).map Prod.fst = (histOf π (sw x) k.val).map Prod.fst := by
              unfold histOf; rw [List.map_map, List.map_map]; rfl
            rw [hmap]
          · unfold clauseStepDiff isUnitAt; simp [ht, hkm]
        rw [hSF_eq_img, Finset.sum_image hsw_inj, ← Finset.sum_sub_distrib]
        have hzero : ∑ x ∈ ST,
            (((1 / 2 : ℝ) ^ (n - (s.val + 1))) *
              ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s.val < k.val),
                clauseStepDiff σ π k x C -
             ((1 / 2 : ℝ) ^ (n - (s.val + 1))) *
              ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s.val < k.val),
                clauseStepDiff σ π k (sw x) C) = 0 := by
          apply Finset.sum_eq_zero; intro x hx
          have h1 : (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s.val < k.val),
              clauseStepDiff σ π k x C) =
            (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val ∧ s.val < k.val),
              clauseStepDiff σ π k (sw x) C) :=
            Finset.sum_congr rfl (fun k hk => hfut_eq x hx k (Finset.mem_filter.mp hk).2.2)
          rw [h1, sub_self]
        rw [hzero, abs_zero]
    · simp [isUndecAt, ht, clauseStepDiff]
  · push Not at hy
    have hempty : (Finset.univ : Finset (Fin n → Bool)).filter (fun x => proj x = y) = ∅ := by
      ext x; simp [hy x]
    rw [hempty]; simp

/-- Total expected slack of `algDG` for a fixed permutation `π`. -/
noncomputable def totalSlackPerm {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * stepSlack φ σ π k x

lemma totalSlackPerm_nonneg {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    0 ≤ totalSlackPerm φ σ π := by
  unfold totalSlackPerm
  apply Finset.sum_nonneg; intro k _
  apply Finset.sum_nonneg; intro x _
  apply mul_nonneg (runProb_nonneg algDG φ π x)
  exact dgSlack_nonneg (tWeight_le_fWeight _ _ _ _) (tWeight_le_fWeight _ _ _ _)

/-- Master Hybrid-Telescoping + Cauchy-Schwarz bound for any window `K` and any arrival order `π`:
`|E_{Rand}[G_K]| ≤ 4 * totalSlackPerm + 4 * sqrt(totalSlackPerm * weightNonTaut φ)`. -/
theorem rand_GK_le_slack_perm {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) (π : Equiv.Perm (Fin n))
    (K : Nat) :
    |∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
        ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val), stepDiff φ σ π k x| ≤
      4 * totalSlackPerm φ σ π + 4 * Real.sqrt (totalSlackPerm φ σ π * weightNonTaut φ) := by
  let G : (Fin n → Bool) → ℝ := fun x =>
    ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val), stepDiff φ σ π k x
  let H : Nat → ℝ := fun s => ∑ x : Fin n → Bool, runProb (hybridAlg s) φ π x * G x
  have hH0 : H 0 = ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) * G x := by
    unfold H; apply Finset.sum_congr rfl; intro x _; rw [runProb_hybridAlg_zero]
  have hHn : H n = ∑ x : Fin n → Bool, runProb algDG φ π x * G x := by
    unfold H; apply Finset.sum_congr rfl; intro x _; rw [runProb_hybridAlg_full]
  have htele : H n - H 0 = ∑ s : Fin n, (H (s.val + 1) - H s.val) := by
    have hgen : ∀ m : Nat, H m - H 0 = ∑ s ∈ Finset.range m, (H (s + 1) - H s) := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
    rw [hgen n, Fin.sum_univ_eq_sum_range (fun s => H (s + 1) - H s) n]
  have hsplit_abs : |H 0| ≤ |H n| + ∑ s : Fin n, |H (s.val + 1) - H s.val| := by
    have heq : H 0 = H n - (H n - H 0) := by ring
    calc
      |H 0| = |H n - (H n - H 0)| := congrArg abs heq
      _ ≤ |H n| + |H n - H 0| := abs_sub _ _
      _ ≤ |H n| + ∑ s : Fin n, |H (s.val + 1) - H s.val| := by
        rw [htele]; exact add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
  -- Bound `|H n|`:
  have hHn_bound : |H n| ≤ ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * |stepDiff φ σ π k x| := by
    rw [hHn]
    calc
      |∑ x : Fin n → Bool, runProb algDG φ π x * G x|
        ≤ ∑ x : Fin n → Bool, |runProb algDG φ π x * G x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Fin n → Bool, runProb algDG φ π x * ∑ k : Fin n, |stepDiff φ σ π k x| := by
        apply Finset.sum_le_sum; intro x _
        rw [abs_mul, abs_of_nonneg (runProb_nonneg algDG φ π x)]
        apply mul_le_mul_of_nonneg_left _ (runProb_nonneg algDG φ π x)
        calc
          |G x| ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val), |stepDiff φ σ π k x| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin n, |stepDiff φ σ π k x| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ = ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * |stepDiff φ σ π k x| := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  -- Bound `∑ |H (s+1) - H s|`:
  have hdiff_bound : ∑ s : Fin n, |H (s.val + 1) - H s.val| ≤
      ∑ s : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x *
        (2 * |stepPG φ σ π s x - 1 / 2| *
          ((stepFG φ σ π s x - stepTB φ σ π s x) + (stepFB φ σ π s x - stepTG φ σ π s x))) :=
    Finset.sum_le_sum (fun s _ => hybrid_step_diff_le φ σ π K s)
  -- Apply `dg_abs_diff_le` to both terms!
  let balW : Fin n → (Fin n → Bool) → ℝ := fun k x =>
    if isBalStep φ σ π k x then
      (stepFG φ σ π k x - stepTB φ σ π k x) + (stepFB φ σ π k x - stepTG φ σ π k x)
    else 0
  have hpt : ∀ k : Fin n, ∀ x : Fin n → Bool,
      |stepDiff φ σ π k x| +
        2 * |stepPG φ σ π k x - 1 / 2| *
          ((stepFG φ σ π k x - stepTB φ σ π k x) + (stepFB φ σ π k x - stepTG φ σ π k x)) ≤
      4 * stepSlack φ σ π k x + 2 * Real.sqrt (stepSlack φ σ π k x * balW k x) := by
    intro k x
    have h := dg_abs_diff_le
      (tWeight_le_fWeight (histOf π x k.val) (π k) (σ (π k)) φ)
      (tWeight_le_fWeight (histOf π x k.val) (π k) (!(σ (π k))) φ)
    change |stepDiff φ σ π k x| ≤ 2 * stepSlack φ σ π k x + Real.sqrt (stepSlack φ σ π k x * balW k x) ∧
      2 * |stepPG φ σ π k x - 1 / 2| *
        ((stepFG φ σ π k x - stepTB φ σ π k x) + (stepFB φ σ π k x - stepTG φ σ π k x)) ≤
      2 * stepSlack φ σ π k x + Real.sqrt (stepSlack φ σ π k x * balW k x) at h
    linarith [h.1, h.2]
  -- Cauchy-Schwarz on `∑ k, ∑ x, runProb x * sqrt(S * balW)`!
  have hcs :
      ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * Real.sqrt (stepSlack φ σ π k x * balW k x) ≤
        2 * Real.sqrt (totalSlackPerm φ σ π * weightNonTaut φ) := by
    have hbal_nonneg : ∀ k : Fin n, ∀ x : Fin n → Bool, 0 ≤ balW k x := by
      intro k x; unfold balW; split_ifs
      · unfold stepFG stepFB stepTG stepTB
        linarith [tWeight_le_fWeight (histOf π x k.val) (π k) (σ (π k)) φ,
          tWeight_le_fWeight (histOf π x k.val) (π k) (!(σ (π k))) φ]
      · exact le_rfl
    have hS_nonneg : ∀ k : Fin n, ∀ x : Fin n → Bool, 0 ≤ stepSlack φ σ π k x := fun k x =>
      dgSlack_nonneg (tWeight_le_fWeight _ _ _ _) (tWeight_le_fWeight _ _ _ _)
    have hprod_sum :
        (∑ p : Fin n × (Fin n → Bool),
          Real.sqrt (runProb algDG φ π p.2 * stepSlack φ σ π p.1 p.2) *
          Real.sqrt (runProb algDG φ π p.2 * balW p.1 p.2)) ^ 2 ≤
        (∑ p : Fin n × (Fin n → Bool), (Real.sqrt (runProb algDG φ π p.2 * stepSlack φ σ π p.1 p.2)) ^ 2) *
        (∑ p : Fin n × (Fin n → Bool), (Real.sqrt (runProb algDG φ π p.2 * balW p.1 p.2)) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hlhs_eq :
        ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * Real.sqrt (stepSlack φ σ π k x * balW k x) =
        ∑ p : Fin n × (Fin n → Bool),
          Real.sqrt (runProb algDG φ π p.2 * stepSlack φ σ π p.1 p.2) *
          Real.sqrt (runProb algDG φ π p.2 * balW p.1 p.2) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro x _
      have hr : 0 ≤ runProb algDG φ π x := runProb_nonneg algDG φ π x
      rw [← Real.sqrt_mul (mul_nonneg hr (hS_nonneg k x))]
      have hmul : (runProb algDG φ π x * stepSlack φ σ π k x) * (runProb algDG φ π x * balW k x) =
          (runProb algDG φ π x) ^ 2 * (stepSlack φ σ π k x * balW k x) := by ring
      rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr]
    have hfac1 :
        ∑ p : Fin n × (Fin n → Bool), (Real.sqrt (runProb algDG φ π p.2 * stepSlack φ σ π p.1 p.2)) ^ 2 =
          totalSlackPerm φ σ π := by
      rw [Fintype.sum_prod_type]; unfold totalSlackPerm
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro x _
      exact Real.sq_sqrt (mul_nonneg (runProb_nonneg algDG φ π x) (hS_nonneg k x))
    have hfac2 :
        ∑ p : Fin n × (Fin n → Bool), (Real.sqrt (runProb algDG φ π p.2 * balW p.1 p.2)) ^ 2 ≤
          4 * weightNonTaut φ := by
      have heq : ∑ p : Fin n × (Fin n → Bool), (Real.sqrt (runProb algDG φ π p.2 * balW p.1 p.2)) ^ 2 =
          ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * balW k x := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro x _
        exact Real.sq_sqrt (mul_nonneg (runProb_nonneg algDG φ π x) (hbal_nonneg k x))
      rw [heq]
      exact sum_expected_balAB_le_four_W φ σ π
    have hsq_le :
        (∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * Real.sqrt (stepSlack φ σ π k x * balW k x)) ^ 2 ≤
          (2 * Real.sqrt (totalSlackPerm φ σ π * weightNonTaut φ)) ^ 2 := by
      rw [hlhs_eq]
      have hW0 : 0 ≤ weightNonTaut φ := by
        unfold weightNonTaut; rw [list_map_sum_eq_fin]
        apply Finset.sum_nonneg; intro i _; split_ifs
        · exact (φ[i.val]).weight_nonneg
        · exact le_rfl
      have h4 : (2 * Real.sqrt (totalSlackPerm φ σ π * weightNonTaut φ)) ^ 2 =
          totalSlackPerm φ σ π * (4 * weightNonTaut φ) := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (totalSlackPerm_nonneg φ σ π) hW0)]; ring
      rw [h4]
      calc
        _ ≤ totalSlackPerm φ σ π * ∑ p : Fin n × (Fin n → Bool), (Real.sqrt (runProb algDG φ π p.2 * balW p.1 p.2)) ^ 2 := by
          rw [← hfac1]; exact hprod_sum
        _ ≤ totalSlackPerm φ σ π * (4 * weightNonTaut φ) :=
          mul_le_mul_of_nonneg_left hfac2 (totalSlackPerm_nonneg φ σ π)
    nlinarith [Real.sqrt_nonneg (totalSlackPerm φ σ π * weightNonTaut φ),
      sq_nonneg ((∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * Real.sqrt (stepSlack φ σ π k x * balW k x)) -
        2 * Real.sqrt (totalSlackPerm φ σ π * weightNonTaut φ))]
  rw [← hH0]
  calc
    |H 0| ≤ |H n| + ∑ s : Fin n, |H (s.val + 1) - H s.val| := hsplit_abs
    _ ≤ (∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * |stepDiff φ σ π k x|) +
        (∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x *
          (2 * |stepPG φ σ π k x - 1 / 2| *
            ((stepFG φ σ π k x - stepTB φ σ π k x) + (stepFB φ σ π k x - stepTG φ σ π k x)))) :=
      add_le_add hHn_bound hdiff_bound
    _ = ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x *
          (|stepDiff φ σ π k x| +
            2 * |stepPG φ σ π k x - 1 / 2| *
              ((stepFG φ σ π k x - stepTB φ σ π k x) + (stepFB φ σ π k x - stepTG φ σ π k x))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _; ring
    _ ≤ ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x *
          (4 * stepSlack φ σ π k x + 2 * Real.sqrt (stepSlack φ σ π k x * balW k x)) := by
      apply Finset.sum_le_sum; intro k _
      apply Finset.sum_le_sum; intro x _
      exact mul_le_mul_of_nonneg_left (hpt k x) (runProb_nonneg algDG φ π x)
    _ = 4 * totalSlackPerm φ σ π +
        2 * ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * Real.sqrt (stepSlack φ σ π k x * balW k x) := by
      unfold totalSlackPerm
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ (4 : ℝ), mul_comm _ (2 : ℝ),
        mul_assoc, ← Finset.mul_sum]
    _ ≤ 4 * totalSlackPerm φ σ π + 4 * Real.sqrt (totalSlackPerm φ σ π * weightNonTaut φ) := by
      linarith


/- ========================================================================= -/
/- proofs/dev/Part2c_DGRom.lean -/
/- ========================================================================= -/




/-! ### Part 2c: Random-Order Symmetry, Exact `G_0` and `Bin(n, 15/16)` `G_late`, and `algDG_rom_gain` -/

/-- Number of `σ`-true literals in `varSet C`. -/
def posCount {n : Nat} (σ : Fin n → Bool) (C : WClause n) : Nat :=
  ((varSet C).filter (fun v => litSign C v = σ v)).card

/-- Number of `σ`-false literals in `varSet C`. -/
def negCount {n : Nat} (σ : Fin n → Bool) (C : WClause n) : Nat :=
  ((varSet C).filter (fun v => litSign C v ≠ σ v)).card

lemma posCount_add_negCount {n : Nat} (σ : Fin n → Bool) (C : WClause n) :
    posCount σ C + negCount σ C = (varSet C).card := by
  unfold posCount negCount
  exact Finset.card_filter_add_card_filter_not _

lemma posCount_pos_iff {n : Nat} (σ : Fin n → Bool) {C : WClause n} (hnt : isTaut C = false) :
    0 < posCount σ C ↔ clauseSat σ C = true := by
  unfold posCount
  rw [Finset.card_pos, clauseSat_iff_varSet σ hnt]
  constructor
  · rintro ⟨v, hv⟩
    simp only [Finset.mem_filter] at hv
    exact ⟨v, hv.1, hv.2.symm⟩
  · rintro ⟨v, hv, hs⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hs.symm⟩⟩

def isCat1 {n : Nat} (σ : Fin n → Bool) (C : WClause n) : Prop :=
  isTaut C = false ∧ clauseSat σ C = true ∧ (varSet C).card = 1

def isCat2D {n : Nat} (σ : Fin n → Bool) (C : WClause n) : Prop :=
  isTaut C = false ∧ clauseSat σ C = true ∧ (varSet C).card = 2 ∧ 2 ≤ posCount σ C

def isCat2H {n : Nat} (σ : Fin n → Bool) (C : WClause n) : Prop :=
  isTaut C = false ∧ clauseSat σ C = true ∧ (varSet C).card = 2 ∧ posCount σ C = 1

def isCat3Pos {n : Nat} (σ : Fin n → Bool) (C : WClause n) : Prop :=
  isTaut C = false ∧ clauseSat σ C = true ∧ 3 ≤ (varSet C).card ∧
    2 ≤ posCount σ C ∧ negCount σ C ≤ 2 * posCount σ C

def isCat3Neg {n : Nat} (σ : Fin n → Bool) (C : WClause n) : Prop :=
  isTaut C = false ∧ clauseSat σ C = true ∧ 3 ≤ (varSet C).card ∧
    (posCount σ C = 1 ∨ 2 * posCount σ C < negCount σ C)

noncomputable def catWeight {n : Nat} (φ : WCNF n) (P : WClause n → Prop) : ℝ :=
  (φ.map (fun C => if P C then C.weight else 0)).sum

lemma catWeight_nonneg {n : Nat} (φ : WCNF n) (P : WClause n → Prop) : 0 ≤ catWeight φ P := by
  unfold catWeight; rw [list_map_sum_eq_fin]
  apply Finset.sum_nonneg; intro i _; split_ifs
  · exact (φ[i.val]).weight_nonneg
  · exact le_rfl

lemma weightTaut_nonneg {n : Nat} (φ : WCNF n) : 0 ≤ weightTaut φ := by
  unfold weightTaut; rw [list_map_sum_eq_fin]
  apply Finset.sum_nonneg; intro i _; split_ifs
  · exact (φ[i.val]).weight_nonneg
  · exact le_rfl

lemma weightUnsat_nonneg {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) : 0 ≤ weightUnsat φ σ := by
  unfold weightUnsat; rw [list_map_sum_eq_fin]
  apply Finset.sum_nonneg; intro i _; split_ifs
  · exact (φ[i.val]).weight_nonneg
  · exact le_rfl

lemma weightNonTaut_eq {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) :
    weightNonTaut φ = satWeight φ σ - weightTaut φ + weightUnsat φ σ := by
  unfold weightNonTaut satWeight weightTaut weightUnsat
  rw [list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  set C := φ[i.val]
  cases ht : isTaut C
  · cases hs : clauseSat σ C <;> simp
  · have hs := clauseSat_of_isTaut σ ht; simp [hs]

lemma satWeight_decomp {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) :
    satWeight φ σ =
      weightTaut φ + catWeight φ (isCat1 σ) + catWeight φ (isCat2D σ) +
      catWeight φ (isCat2H σ) + catWeight φ (isCat3Pos σ) + catWeight φ (isCat3Neg σ) := by
  unfold satWeight weightTaut catWeight
  simp_rw [list_map_sum_eq_fin]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  set C := φ[i.val]
  cases ht : isTaut C
  · cases hs : clauseSat σ C
    · simp [isCat1, isCat2D, isCat2H, isCat3Pos, isCat3Neg, hs]
    · have hpos : 0 < posCount σ C := (posCount_pos_iff σ ht).mpr hs
      have hcard_pos : 1 ≤ (varSet C).card := Finset.card_pos.mpr (varSet_nonempty C)
      have hsum := posCount_add_negCount σ C
      by_cases hc1 : (varSet C).card = 1
      · simp [isCat1, isCat2D, isCat2H, isCat3Pos, isCat3Neg, ht, hs, hc1]
      · by_cases hc2 : (varSet C).card = 2
        · by_cases hp2 : 2 ≤ posCount σ C
          · have hpne1 : posCount σ C ≠ 1 := by omega
            simp [isCat1, isCat2D, isCat2H, isCat3Pos, isCat3Neg, ht, hs, hc2, hp2, hpne1]
          · have hp1 : posCount σ C = 1 := by omega
            simp [isCat1, isCat2D, isCat2H, isCat3Pos, isCat3Neg, ht, hs, hc2, hp1]
        · have hc3 : 3 ≤ (varSet C).card := by omega
          by_cases h3p : 2 ≤ posCount σ C ∧ negCount σ C ≤ 2 * posCount σ C
          · have hnotn : ¬ (posCount σ C = 1 ∨ 2 * posCount σ C < negCount σ C) := by omega
            simp [isCat1, isCat2D, isCat2H, isCat3Pos, isCat3Neg, ht, hs, hc1, hc2, hc3, h3p.1, h3p.2, hnotn]
          · have h3n : posCount σ C = 1 ∨ 2 * posCount σ C < negCount σ C := by omega
            simp [isCat1, isCat2D, isCat2H, isCat3Pos, isCat3Neg, ht, hs, hc1, hc2, hc3, h3p, h3n]
  · have hs := clauseSat_of_isTaut σ ht
    simp [isCat1, isCat2D, isCat2H, isCat3Pos, isCat3Neg, ht, hs]

/-! ### Permutation Symmetry Helpers -/

lemma card_perm_fin (n : Nat) : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (Nat.factorial n : ℝ) := by
  rw [Fintype.card_perm, Fintype.card_fin]

lemma factorial_pos_real (n : Nat) : (0 : ℝ) < (Nat.factorial n : ℝ) :=
  Nat.cast_pos.mpr (Nat.factorial_pos n)

/-- For any nonempty `S ⊆ Fin n`, each `v ∈ S` is the earliest arriving vertex of `S` in the exact
same number of permutations, hence with probability `1 / S.card`! -/
lemma perm_prob_earliest {n : Nat} {S : Finset (Fin n)} (hS : S.Nonempty) {v : Fin n} (hv : v ∈ S) :
    (1 / (Nat.factorial n : ℝ)) *
      ∑ π : Equiv.Perm (Fin n), (if ∀ u ∈ S, (π.symm v).val ≤ (π.symm u).val then (1 : ℝ) else 0) =
      1 / (S.card : ℝ) := by
  have hsymm : ∀ u ∈ S,
      ∑ π : Equiv.Perm (Fin n), (if ∀ w ∈ S, (π.symm u).val ≤ (π.symm w).val then (1 : ℝ) else 0) =
      ∑ π : Equiv.Perm (Fin n), (if ∀ w ∈ S, (π.symm v).val ≤ (π.symm w).val then (1 : ℝ) else 0) := by
    intro u hu
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      Equiv.mulLeft (Equiv.swap u v)
    refine Fintype.sum_equiv e _ _ (fun π => ?_)
    have hsym : ∀ w : Fin n, (e π).symm w = π.symm (Equiv.swap u v w) := by
      intro w; simp [e, Equiv.Perm.mul_def]
    congr 1; apply propext
    constructor
    · intro h w hw
      have h1 := h (Equiv.swap u v w) (by
        by_cases hwu : w = u
        · subst hwu; simp [hv]
        · by_cases hwv : w = v
          · subst hwv; simp [hu]
          · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv, hw])
      rw [hsym, hsym, Equiv.swap_apply_right]
      simpa [Equiv.swap_apply_left] using h1
    · intro h w hw
      have h1 := h (Equiv.swap u v w) (by
        by_cases hwu : w = u
        · subst hwu; simp [hv]
        · by_cases hwv : w = v
          · subst hwv; simp [hu]
          · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv, hw])
      rw [hsym, hsym, Equiv.swap_apply_right, Equiv.swap_apply_self] at h1
      exact h1
  have hsumS :
      ∑ u ∈ S, ∑ π : Equiv.Perm (Fin n),
          (if ∀ w ∈ S, (π.symm u).val ≤ (π.symm w).val then (1 : ℝ) else 0) =
        (Nat.factorial n : ℝ) := by
    rw [Finset.sum_comm]
    have h1 : ∀ π : Equiv.Perm (Fin n),
        (∑ u ∈ S, if ∀ w ∈ S, (π.symm u).val ≤ (π.symm w).val then (1 : ℝ) else 0) = 1 := by
      intro π
      let T := S.image π.symm
      have hTne : T.Nonempty := hS.image _
      let kmin := T.min' hTne
      have hkmin_mem : kmin ∈ T := Finset.min'_mem T hTne
      have humin_mem : π kmin ∈ S := by
        rcases Finset.mem_image.mp hkmin_mem with ⟨u, hu, hu_eq⟩
        simpa [← hu_eq] using hu
      rw [Finset.sum_eq_single (π kmin)]
      · have hmin : ∀ w ∈ S, (π.symm (π kmin)).val ≤ (π.symm w).val := by
          intro w hw
          rw [Equiv.symm_apply_apply]
          exact Finset.min'_le T (π.symm w) (Finset.mem_image_of_mem _ hw)
        split_ifs; rfl
      · intro u hu hne
        have hnot : ¬ ∀ w ∈ S, (π.symm u).val ≤ (π.symm w).val := by
          intro hall
          have h1 := hall (π kmin) humin_mem
          have h2 : kmin.val ≤ (π.symm u).val := Finset.min'_le T (π.symm u) (Finset.mem_image_of_mem _ hu)
          rw [Equiv.symm_apply_apply] at h1
          have heq : π.symm u = kmin := Fin.ext (le_antisymm h1 h2)
          exact hne (by rw [← Equiv.apply_symm_apply π u, heq])
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd humin_mem h
    rw [Finset.sum_congr rfl (fun π _ => h1 π), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_perm_fin]
  have hconst :
      ∑ u ∈ S, ∑ π : Equiv.Perm (Fin n),
          (if ∀ w ∈ S, (π.symm u).val ≤ (π.symm w).val then (1 : ℝ) else 0) =
        (S.card : ℝ) * ∑ π : Equiv.Perm (Fin n),
          (if ∀ w ∈ S, (π.symm v).val ≤ (π.symm w).val then (1 : ℝ) else 0) := by
    rw [Finset.sum_congr rfl hsymm, Finset.sum_const, nsmul_eq_mul]
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := factorial_pos_real n
  rw [hconst] at hsumS
  have hval : ∑ π : Equiv.Perm (Fin n), (if ∀ w ∈ S, (π.symm v).val ≤ (π.symm w).val then (1 : ℝ) else 0) =
      (Nat.factorial n : ℝ) / (S.card : ℝ) := by
    rw [eq_div_iff (ne_of_gt hScard_pos), mul_comm]; exact hsumS
  rw [hval]
  field_simp [ne_of_gt hfact_pos, ne_of_gt hScard_pos]

/-- Expected `dGoodWeight` across random arrival order `π` is at least `(1/3) * (W_2D + W_3pos)`. -/
lemma rom_expected_dGood_ge {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) :
    (1 / 3 : ℝ) * (catWeight φ (isCat2D σ) + catWeight φ (isCat3Pos σ)) ≤
      (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * dGoodWeight φ σ π k x := by
  have hpt : ∀ π : Equiv.Perm (Fin n),
      ∑ i : Fin φ.length,
        (if (isCat2D σ φ[i.val] ∨ isCat3Pos σ φ[i.val]) ∧
            ∃ v ∈ varSet φ[i.val], litSign φ[i.val] v = σ v ∧ ∀ u ∈ varSet φ[i.val], (π.symm v).val ≤ (π.symm u).val
         then φ[i.val].weight else 0) ≤
      ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * dGoodWeight φ σ π k x := by
    intro π
    have hrhs_eq :
        ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * dGoodWeight φ σ π k x =
        ∑ i : Fin φ.length, ∑ x : Fin n → Bool, runProb algDG φ π x *
          ∑ k : Fin n,
            if isUndecAt (histOf π x k.val) φ[i.val] && decide (π k ∈ varSet φ[i.val]) &&
               (litSign φ[i.val] (π k) == σ (π k)) &&
               decide (∃ j : Fin n, k.val + 1 ≤ j.val ∧ π j ∈ varSet φ[i.val] ∧ σ (π j) = litSign φ[i.val] (π j))
            then φ[i.val].weight else 0 := by
      unfold dGoodWeight
      simp_rw [list_map_sum_eq_fin, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hrhs_eq]
    apply Finset.sum_le_sum; intro i _
    set C := φ[i.val]
    split_ifs with hcond
    · rcases hcond with ⟨hcat, v, hvmem, hvsign, hvmin⟩
      have hnt : isTaut C = false := by rcases hcat with h | h <;> exact h.1
      have hpos2 : 2 ≤ posCount σ C := by rcases hcat with h | h; exact h.2.2.2; exact h.2.2.2.1
      -- There is another `u ∈ varSet C` with `u ≠ v` and `litSign C u = σ u`!
      have hother : ∃ u ∈ varSet C, u ≠ v ∧ litSign C u = σ u := by
        have hgt1 : 1 < ((varSet C).filter (fun u => litSign C u = σ u)).card := by
          unfold posCount at hpos2; omega
        rcases Finset.one_lt_card.mp hgt1 with ⟨a, ha, b, hb, hab⟩
        simp only [Finset.mem_filter] at ha hb
        by_cases hav : a = v
        · exact ⟨b, hb.1, fun hbv => hab (hav.trans hbv.symm), hb.2⟩
        · exact ⟨a, ha.1, hav, ha.2⟩
      rcases hother with ⟨u, humem, huv, husign⟩
      let k0 : Fin n := π.symm v
      let j0 : Fin n := π.symm u
      have hlt : k0.val + 1 ≤ j0.val := by
        have hle := hvmin u humem
        have hne : k0 ≠ j0 := fun h => huv (by have h' := congrArg π h; simpa [k0, j0] using h'.symm)
        have hval_ne : k0.val ≠ j0.val := fun h => hne (Fin.ext h)
        omega
      -- For EVERY `x`, `C` is undecided at step `k0`, so term `k = k0` gives `C.weight`!
      have hsum1 := sum_runProb_eq_one algDG φ π
      calc
        C.weight = ∑ x : Fin n → Bool, runProb algDG φ π x * C.weight := by
          rw [← Finset.sum_mul, hsum1, one_mul]
        _ ≤ _ := by
          apply Finset.sum_le_sum; intro x _
          apply mul_le_mul_of_nonneg_left _ (runProb_nonneg algDG φ π x)
          have hsingle :
              (if isUndecAt (histOf π x k0.val) C && decide (π k0 ∈ varSet C) &&
                  (litSign C (π k0) == σ (π k0)) &&
                  decide (∃ j : Fin n, k0.val + 1 ≤ j.val ∧ π j ∈ varSet C ∧ σ (π j) = litSign C (π j))
               then C.weight else 0) = C.weight := by
            have hX0 : cX π x k0.val C = false := by
              unfold cX; simp only [decide_eq_false_iff_not]
              rintro ⟨j, hj, hjm, _⟩
              have hle := hvmin (π j) hjm
              rw [Equiv.symm_apply_apply] at hle
              change k0.val ≤ j.val at hle
              omega
            have hund : isUndecAt (histOf π x k0.val) C = true := by
              unfold isUndecAt; rw [hnt, isSatByHist_histOf_iff π x (le_of_lt k0.isLt) hnt, hX0]; rfl
            have hpi_k0 : π k0 = v := Equiv.apply_symm_apply π v
            have hex : ∃ j : Fin n, k0.val + 1 ≤ j.val ∧ π j ∈ varSet C ∧ σ (π j) = litSign C (π j) :=
              ⟨j0, hlt, by simpa [j0] using humem, by simpa [j0] using husign.symm⟩
            have hdec1 : decide (π k0 ∈ varSet C) = true := decide_eq_true (by rw [hpi_k0]; exact hvmem)
            have hbeq : (litSign C (π k0) == σ (π k0)) = true := by rw [hpi_k0, hvsign]; simp
            have hdec2 : decide (∃ j : Fin n, k0.val + 1 ≤ j.val ∧ π j ∈ varSet C ∧ σ (π j) = litSign C (π j)) = true :=
              decide_eq_true hex
            simp only [hund, hdec1, hbeq, hdec2, Bool.and_self, ↓reduceIte]
          calc
            C.weight = (if isUndecAt (histOf π x k0.val) C && decide (π k0 ∈ varSet C) &&
                  (litSign C (π k0) == σ (π k0)) &&
                  decide (∃ j : Fin n, k0.val + 1 ≤ j.val ∧ π j ∈ varSet C ∧ σ (π j) = litSign C (π j))
                then C.weight else 0) := hsingle.symm
            _ ≤ _ := Finset.single_le_sum (f := fun k : Fin n =>
                if isUndecAt (histOf π x k.val) C && decide (π k ∈ varSet C) &&
                   (litSign C (π k) == σ (π k)) &&
                   decide (∃ j : Fin n, k.val + 1 ≤ j.val ∧ π j ∈ varSet C ∧ σ (π j) = litSign C (π j))
                then C.weight else 0)
                (fun k _ => by split_ifs; exact C.weight_nonneg; exact le_rfl)
                (Finset.mem_univ k0)
    · apply Finset.sum_nonneg; intro x _
      apply mul_nonneg (runProb_nonneg algDG φ π x)
      apply Finset.sum_nonneg; intro k _; split_ifs
      · exact C.weight_nonneg
      · exact le_rfl
  -- Average `hpt` over `π ∈ Equiv.Perm (Fin n)`!
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := factorial_pos_real n
  have havg := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun π _ => hpt π))
    (div_nonneg zero_le_one (le_of_lt hfact_pos))
  refine le_trans ?_ havg
  rw [Finset.sum_comm, Finset.mul_sum]
  unfold catWeight
  rw [list_map_sum_eq_fin, list_map_sum_eq_fin, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  set C := φ[i.val]
  by_cases hcat : isCat2D σ C ∨ isCat3Pos σ C
  · have hdisj : ¬ (isCat2D σ C ∧ isCat3Pos σ C) := by
      rintro ⟨h1, h2⟩; have := h1.2.2.1; have := h2.2.2.1; omega
    have hlhs_eq : (1 / 3 : ℝ) * ((if isCat2D σ C then C.weight else 0) + (if isCat3Pos σ C then C.weight else 0)) =
        (1 / 3 : ℝ) * C.weight := by
      rcases hcat with h1 | h2
      · have hnot : ¬ isCat3Pos σ C := fun h => hdisj ⟨h1, h⟩
        simp [h1, hnot]
      · have hnot : ¬ isCat2D σ C := fun h => hdisj ⟨h, h2⟩
        simp [h2, hnot]
    rw [hlhs_eq]
    have hratio : (1 / 3 : ℝ) ≤ (posCount σ C : ℝ) / ((varSet C).card : ℝ) := by
      have hcard_pos : (0 : ℝ) < ((varSet C).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (varSet_nonempty C))
      rw [le_div_iff₀ hcard_pos]
      have hsum := posCount_add_negCount σ C
      rcases hcat with h1 | h2
      · have hc2 : (varSet C).card = 2 := h1.2.2.1
        have hp2 : 2 ≤ posCount σ C := h1.2.2.2
        have : (2 : ℝ) ≤ (posCount σ C : ℝ) := by exact_mod_cast hp2
        rw [hc2]; norm_num; linarith
      · have hle : negCount σ C ≤ 2 * posCount σ C := h2.2.2.2.2
        have h3 : (varSet C).card ≤ 3 * posCount σ C := by omega
        have h3r : ((varSet C).card : ℝ) ≤ 3 * (posCount σ C : ℝ) := by exact_mod_cast h3
        linarith
    -- The indicator `∃ v ∈ posSet, v is earliest` equals `∑_{v ∈ posSet} 1[v is earliest]` (since earliest is unique)!
    let posSet := (varSet C).filter (fun v => litSign C v = σ v)
    have huniq_sum : ∀ π : Equiv.Perm (Fin n),
        (if (isCat2D σ C ∨ isCat3Pos σ C) ∧
            ∃ v ∈ varSet C, litSign C v = σ v ∧ ∀ u ∈ varSet C, (π.symm v).val ≤ (π.symm u).val
         then C.weight else 0) =
        C.weight * ∑ v ∈ posSet, if ∀ u ∈ varSet C, (π.symm v).val ≤ (π.symm u).val then (1 : ℝ) else 0 := by
      intro π
      simp only [hcat, true_and]
      by_cases hex : ∃ v ∈ varSet C, litSign C v = σ v ∧ ∀ u ∈ varSet C, (π.symm v).val ≤ (π.symm u).val
      · rcases hex with ⟨v0, hv0m, hv0s, hv0min⟩
        have hv0p : v0 ∈ posSet := Finset.mem_filter.mpr ⟨hv0m, hv0s⟩
        have hsum1 : (∑ v ∈ posSet, if ∀ u ∈ varSet C, (π.symm v).val ≤ (π.symm u).val then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single v0]
          · split_ifs; rfl
          · intro v hv hne
            have hnot : ¬ ∀ u ∈ varSet C, (π.symm v).val ≤ (π.symm u).val := by
              intro hall
              have h1 := hall v0 hv0m
              have h2 := hv0min v (Finset.mem_filter.mp hv).1
              exact hne (π.symm.injective (Fin.ext (le_antisymm h1 h2)))
            split_ifs; rfl
          · intro h; exact absurd hv0p h
        rw [hsum1, mul_one]
        split_ifs with h
        · rfl
        · exfalso; exact h ⟨v0, hv0m, hv0s, hv0min⟩
      · have hsum0 : (∑ v ∈ posSet, if ∀ u ∈ varSet C, (π.symm v).val ≤ (π.symm u).val then (1 : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro v hv
          have hnot : ¬ ∀ u ∈ varSet C, (π.symm v).val ≤ (π.symm u).val := by
            intro hall; exact hex ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2, hall⟩
          split_ifs; rfl
        rw [hsum0, mul_zero]
        split_ifs; rfl
    simp_rw [huniq_sum, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have heval :
        (1 / (Nat.factorial n : ℝ)) * (C.weight * ∑ v ∈ posSet, ∑ π : Equiv.Perm (Fin n),
          if ∀ u ∈ varSet C, (π.symm v).val ≤ (π.symm u).val then (1 : ℝ) else 0) =
        ((posCount σ C : ℝ) / ((varSet C).card : ℝ)) * C.weight := by
      have h1 : ∀ v ∈ posSet,
          (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
            (if ∀ u ∈ varSet C, (π.symm v).val ≤ (π.symm u).val then (1 : ℝ) else 0) =
          1 / ((varSet C).card : ℝ) :=
        fun v hv => perm_prob_earliest (varSet_nonempty C) (Finset.mem_filter.mp hv).1
      calc
        (1 / (Nat.factorial n : ℝ)) * (C.weight * ∑ v ∈ posSet, ∑ π : Equiv.Perm (Fin n),
            if ∀ u ∈ varSet C, (π.symm v).val ≤ (π.symm u).val then (1 : ℝ) else 0)
          = C.weight * ∑ v ∈ posSet, (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
              if ∀ u ∈ varSet C, (π.symm v).val ≤ (π.symm u).val then (1 : ℝ) else 0 := by
            calc
              (1 / (Nat.factorial n : ℝ)) * (C.weight * ∑ v ∈ posSet, ∑ π : Equiv.Perm (Fin n),
                  if ∀ u ∈ varSet C, (π.symm v).val ≤ (π.symm u).val then (1 : ℝ) else 0)
                = C.weight * ((1 / (Nat.factorial n : ℝ)) * ∑ v ∈ posSet, ∑ π : Equiv.Perm (Fin n),
                  if ∀ u ∈ varSet C, (π.symm v).val ≤ (π.symm u).val then (1 : ℝ) else 0) := by ring
              _ = C.weight * ∑ v ∈ posSet, (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
                  if ∀ u ∈ varSet C, (π.symm v).val ≤ (π.symm u).val then (1 : ℝ) else 0 := by rw [Finset.mul_sum]
        _ = C.weight * ∑ _v ∈ posSet, (1 / ((varSet C).card : ℝ)) := by
            congr 1; exact Finset.sum_congr rfl h1
        _ = ((posCount σ C : ℝ) / ((varSet C).card : ℝ)) * C.weight := by
            rw [Finset.sum_const, nsmul_eq_mul]; unfold posCount; ring
    rw [heval]
    exact mul_le_mul_of_nonneg_right hratio C.weight_nonneg
  · have h1 : ¬ isCat2D σ C := fun h => hcat (Or.inl h)
    have h2 : ¬ isCat3Pos σ C := fun h => hcat (Or.inr h)
    simp only [h1, h2, ↓reduceIte, add_zero, mul_zero]
    apply mul_nonneg (div_nonneg zero_le_one (le_of_lt hfact_pos))
    apply Finset.sum_nonneg; intro π _; split_ifs
    · exact C.weight_nonneg
    · exact le_rfl

/-! ### Exact `G_0` and `Bin(n, 15/16)` `G_late` Computation under `algRand` -/

/-- Expected total slack averaged over random arrival order `π`. -/
noncomputable def romSlack {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) : ℝ :=
  (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), totalSlackPerm φ σ π

lemma romSlack_nonneg {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) : 0 ≤ romSlack φ σ := by
  unfold romSlack
  exact mul_nonneg (div_nonneg zero_le_one (le_of_lt (factorial_pos_real n)))
    (Finset.sum_nonneg (fun π _ => totalSlackPerm_nonneg φ σ π))

/-- Average `rand_GK_le_slack_perm` over `π ~ Unif(S_n)` and any probability distribution `wK` over `K : Fin (n + 1)`. -/
lemma rom_rand_GK_le_slack {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (wK : Fin (n + 1) → ℝ) (hwK0 : ∀ K, 0 ≤ wK K) (hwK1 : ∑ K : Fin (n + 1), wK K = 1) :
    |∑ K : Fin (n + 1), wK K * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
          ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K.val ≤ k.val), stepDiff φ σ π k x)| ≤
      4 * romSlack φ σ + 4 * Real.sqrt (romSlack φ σ * weightNonTaut φ) := by
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := factorial_pos_real n
  have hW0 : 0 ≤ weightNonTaut φ := by
    unfold weightNonTaut; rw [list_map_sum_eq_fin]
    apply Finset.sum_nonneg; intro i _; split_ifs; exact (φ[i.val]).weight_nonneg; exact le_rfl
  -- First prove for any fixed `K`: average over `π` is `≤ 4 * romSlack + 4 * sqrt(romSlack * W_NT)`
  have hperK : ∀ K : Nat,
      |(1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
          ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val), stepDiff φ σ π k x| ≤
      4 * romSlack φ σ + 4 * Real.sqrt (romSlack φ σ * weightNonTaut φ) := by
    intro K
    rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_one (le_of_lt hfact_pos))]
    calc
      (1 / (Nat.factorial n : ℝ)) * |∑ π : Equiv.Perm (Fin n), _|
        ≤ (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
            |∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
              ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val), stepDiff φ σ π k x| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (div_nonneg zero_le_one (le_of_lt hfact_pos))
      _ ≤ (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
            (4 * totalSlackPerm φ σ π + 4 * Real.sqrt (totalSlackPerm φ σ π * weightNonTaut φ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun π _ => rand_GK_le_slack_perm φ σ π K))
            (div_nonneg zero_le_one (le_of_lt hfact_pos))
      _ = 4 * romSlack φ σ + 4 * ((1 / (Nat.factorial n : ℝ)) *
            ∑ π : Equiv.Perm (Fin n), Real.sqrt (totalSlackPerm φ σ π * weightNonTaut φ)) := by
          unfold romSlack; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ 4 * romSlack φ σ + 4 * Real.sqrt (romSlack φ σ * weightNonTaut φ) := by
          have hjensen : (1 / (Nat.factorial n : ℝ)) *
              ∑ π : Equiv.Perm (Fin n), Real.sqrt (totalSlackPerm φ σ π * weightNonTaut φ) ≤
              Real.sqrt (romSlack φ σ * weightNonTaut φ) := by
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Equiv.Perm (Fin n)))
              (fun π => Real.sqrt (totalSlackPerm φ σ π * weightNonTaut φ)) (fun _ => (1 : ℝ))
            have hsq1 : ∑ π : Equiv.Perm (Fin n), (Real.sqrt (totalSlackPerm φ σ π * weightNonTaut φ)) ^ 2 =
                (Nat.factorial n : ℝ) * (romSlack φ σ * weightNonTaut φ) := by
              have h1 : ∀ π : Equiv.Perm (Fin n),
                  (Real.sqrt (totalSlackPerm φ σ π * weightNonTaut φ)) ^ 2 = totalSlackPerm φ σ π * weightNonTaut φ :=
                fun π => Real.sq_sqrt (mul_nonneg (totalSlackPerm_nonneg φ σ π) hW0)
              simp_rw [h1, ← Finset.sum_mul]
              unfold romSlack; field_simp [ne_of_gt hfact_pos]
            have hsq2 : ∑ _π : Equiv.Perm (Fin n), ((1 : ℝ) ^ 2) = (Nat.factorial n : ℝ) := by
              simp [card_perm_fin]
            simp only [mul_one] at hcs
            rw [hsq1, hsq2] at hcs
            have hsq_le : ((1 / (Nat.factorial n : ℝ)) *
                ∑ π : Equiv.Perm (Fin n), Real.sqrt (totalSlackPerm φ σ π * weightNonTaut φ)) ^ 2 ≤
                (Real.sqrt (romSlack φ σ * weightNonTaut φ)) ^ 2 := by
              rw [Real.sq_sqrt (mul_nonneg (romSlack_nonneg φ σ) hW0), mul_pow]
              have hdiv : ((1 / (Nat.factorial n : ℝ)) ^ 2) *
                  ((Nat.factorial n : ℝ) * (romSlack φ σ * weightNonTaut φ) * (Nat.factorial n : ℝ)) =
                  romSlack φ σ * weightNonTaut φ := by field_simp [ne_of_gt hfact_pos]
              rw [← hdiv]
              exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
            nlinarith [Real.sqrt_nonneg (romSlack φ σ * weightNonTaut φ),
              sq_nonneg ((1 / (Nat.factorial n : ℝ)) *
                (∑ π : Equiv.Perm (Fin n), Real.sqrt (totalSlackPerm φ σ π * weightNonTaut φ)) -
                Real.sqrt (romSlack φ σ * weightNonTaut φ))]
          linarith
  calc
    |∑ K : Fin (n + 1), wK K * _|
      ≤ ∑ K : Fin (n + 1), |wK K * _| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ K : Fin (n + 1), wK K * |_| := by
        apply Finset.sum_congr rfl; intro K _; rw [abs_mul, abs_of_nonneg (hwK0 K)]
    _ ≤ ∑ K : Fin (n + 1), wK K * (4 * romSlack φ σ + 4 * Real.sqrt (romSlack φ σ * weightNonTaut φ)) :=
        Finset.sum_le_sum (fun K _ => mul_le_mul_of_nonneg_left (hperK K.val) (hwK0 K))
    _ = 4 * romSlack φ σ + 4 * Real.sqrt (romSlack φ σ * weightNonTaut φ) := by
        rw [← Finset.sum_mul, hwK1, one_mul]

/-- Per-variable probability that `v ∈ varSet C` arrives at step `≥ K` and sees `C` undecided (+ unit bonus). -/
noncomputable def varLateProb {n : Nat} (C : WClause n) (K : Nat) (v : Fin n) : ℝ :=
  (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
    ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
      (if K ≤ (π.symm v).val then
        (if isUndecAt (histOf π x (π.symm v).val) C = true then (1 : ℝ) else 0) +
        (if isUnitAt (histOf π x (π.symm v).val) v C = true then (1 : ℝ) else 0)
      else 0)

lemma varLateProb_nonneg {n : Nat} (C : WClause n) (K : Nat) (v : Fin n) :
    0 ≤ varLateProb C K v := by
  unfold varLateProb
  apply mul_nonneg (div_nonneg zero_le_one (le_of_lt (factorial_pos_real n)))
  apply Finset.sum_nonneg; intro π _
  apply Finset.sum_nonneg; intro x _
  apply mul_nonneg (by positivity)
  split_ifs <;> positivity

/-- Symmetry: `varLateProb C K u = varLateProb C K v` for any `u, v ∈ varSet C` (when `isTaut C = false`)! -/
lemma varLateProb_symm {n : Nat} {C : WClause n} (hnt : isTaut C = false) (K : Nat)
    {u v : Fin n} (hu : u ∈ varSet C) (hv : v ∈ varSet C) :
    varLateProb C K u = varLateProb C K v := by
  unfold varLateProb
  congr 1
  -- Bijection on `Equiv.Perm (Fin n) × (Fin n → Bool)`:
  -- `π' := Equiv.swap u v * π`, and `x'` swaps `u, v` AND flips sign if `litSign C u ≠ litSign C v`!
  let flip : Bool := (litSign C u != litSign C v)
  let eπ : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulLeft (Equiv.swap u v)
  let ex : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x w =>
        if w = u then (if flip then !(x v) else x v)
        else if w = v then (if flip then !(x u) else x u)
        else x w
      invFun := fun x w =>
        if w = u then (if flip then !(x v) else x v)
        else if w = v then (if flip then !(x u) else x u)
        else x w
      left_inv := by
        intro x; funext w
        by_cases hwu : w = u
        · rw [hwu]; by_cases huv : u = v
          · subst huv; simp [flip]
          · have hvu : v ≠ u := Ne.symm huv
            simp only [↓reduceIte, hvu]
            cases flip <;> simp
        · by_cases hwv : w = v
          · rw [hwv]
            have hvu : v ≠ u := by rw [← hwv]; exact hwu
            simp only [hvu, ↓reduceIte]
            cases flip <;> simp
          · simp [hwu, hwv]
      right_inv := by
        intro x; funext w
        by_cases hwu : w = u
        · rw [hwu]; by_cases huv : u = v
          · subst huv; simp [flip]
          · have hvu : v ≠ u := Ne.symm huv
            simp only [↓reduceIte, hvu]
            cases flip <;> simp
        · by_cases hwv : w = v
          · rw [hwv]
            have hvu : v ≠ u := by rw [← hwv]; exact hwu
            simp only [hvu, ↓reduceIte]
            cases flip <;> simp
          · simp [hwu, hwv] }
  symm
  refine Fintype.sum_equiv eπ _ _ (fun π => ?_)
  refine Fintype.sum_equiv ex _ _ (fun x => ?_)
  symm
  congr 1
  have hpos : (eπ π).symm u = π.symm v := by simp [eπ, Equiv.Perm.mul_def]
  have hmem_swap : ∀ w : Fin n, Equiv.swap u v w ∈ varSet C ↔ w ∈ varSet C := by
    intro w
    by_cases hwu : w = u
    · subst hwu; simp [hu, hv]
    · by_cases hwv : w = v
      · subst hwv; simp [hu, hv]
      · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv]
  have hsat_swap : ∀ j : Fin n,
      (eπ π j ∈ varSet C ∧ ex x (eπ π j) = litSign C (eπ π j)) ↔
      (π j ∈ varSet C ∧ x (π j) = litSign C (π j)) := by
    intro j
    have heq : eπ π j = Equiv.swap u v (π j) := rfl
    rw [heq, hmem_swap]
    apply and_congr_right; intro _
    by_cases h1 : π j = u
    · rw [h1, Equiv.swap_apply_left]
      by_cases huv : u = v
      · subst huv; simp [ex, flip]
      · simp only [ex, Equiv.coe_fn_mk, Ne.symm huv, ↓reduceIte]
        unfold flip
        cases x u <;> cases litSign C u <;> cases litSign C v <;> decide
    · by_cases h2 : π j = v
      · rw [h2, Equiv.swap_apply_right]
        simp only [ex, Equiv.coe_fn_mk, ↓reduceIte]
        unfold flip
        cases x v <;> cases litSign C u <;> cases litSign C v <;> decide
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp [ex, h1, h2]
  have hcX_eq : cX (eπ π) (ex x) ((eπ π).symm u).val C = cX π x (π.symm v).val C := by
    apply Bool.eq_iff_iff.mpr; unfold cX; rw [hpos]; simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, h1, h2⟩; rcases (hsat_swap j).mp ⟨h1, h2⟩ with ⟨a, b⟩; exact ⟨j, hj, a, b⟩
    · rintro ⟨j, hj, h1, h2⟩; rcases (hsat_swap j).mpr ⟨h1, h2⟩ with ⟨a, b⟩; exact ⟨j, hj, a, b⟩
  have hund_eq : isUndecAt (histOf (eπ π) (ex x) ((eπ π).symm u).val) C =
      isUndecAt (histOf π x (π.symm v).val) C := by
    unfold isUndecAt
    rw [hnt, isSatByHist_histOf_iff (eπ π) (ex x) (le_of_lt ((eπ π).symm u).isLt) hnt,
        isSatByHist_histOf_iff π x (le_of_lt (π.symm v).isLt) hnt, hcX_eq]
  have hunit_eq : isUnitAt (histOf (eπ π) (ex x) ((eπ π).symm u).val) u C =
      isUnitAt (histOf π x (π.symm v).val) v C := by
    apply Bool.eq_iff_iff.mpr
    have h1 := isUnitAt_histOf_iff (eπ π) (ex x) ((eπ π).symm u) hnt
    have h2 := isUnitAt_histOf_iff π x (π.symm v) hnt
    rw [Equiv.apply_symm_apply] at h1 h2
    rw [h1, h2, hcX_eq, hpos]
    simp only [hu, hv, true_and]
    apply and_congr_right; intro _
    apply not_congr
    constructor
    · rintro ⟨j, hj, hjm⟩
      refine ⟨j, hj, ?_⟩
      have heq : eπ π j = Equiv.swap u v (π j) := rfl
      rw [heq, hmem_swap] at hjm; exact hjm
    · rintro ⟨j, hj, hjm⟩
      refine ⟨j, hj, ?_⟩
      have heq : eπ π j = Equiv.swap u v (π j) := rfl
      rw [heq, hmem_swap]; exact hjm
  rw [hund_eq, hunit_eq, hpos]

/-- Pure finite-set geometric identity: for any nonempty `R : Finset (Fin n)`,
`∑_{k ∈ R} ((1/2)^{|{j ∈ R | j < k}|} + 1[k = max R] * (1/2)^{|R|-1}) = 2`. -/
lemma geom_sum_two {n : Nat} : ∀ (m : Nat) (R : Finset (Fin n)), R.Nonempty → R.card = m →
    ∑ k ∈ R, ((1 / 2 : ℝ) ^ (R.filter (fun j => j < k)).card +
      if (∀ j ∈ R, j ≤ k) then (1 / 2 : ℝ) ^ (R.filter (fun j => j < k)).card else 0) = 2 := by
  intro m
  induction m with
  | zero => intro R hR hm; exfalso; exact (Finset.card_pos.mpr hR).ne' hm
  | succ m ih =>
      intro R hR hm
      let mx := R.max' hR
      have hmx_mem : mx ∈ R := Finset.max'_mem R hR
      have hmx_le : ∀ j ∈ R, j ≤ mx := fun j hj => Finset.le_max' R j hj
      let T := R.erase mx
      have hR_eq : R = insert mx T := (Finset.insert_erase hmx_mem).symm
      have hT_card : T.card = m := by rw [Finset.card_erase_of_mem hmx_mem, hm]; omega
      have hRlt_mx : R.filter (fun j => j < mx) = T := by
        ext j; simp only [Finset.mem_filter, T, Finset.mem_erase]
        constructor
        · rintro ⟨hjR, hjlt⟩; exact ⟨ne_of_lt hjlt, hjR⟩
        · rintro ⟨hne, hjR⟩; exact ⟨hjR, lt_of_le_of_ne (hmx_le j hjR) hne⟩
      cases m with
      | zero =>
          have hTempty : T = ∅ := Finset.card_eq_zero.mp hT_card
          have hR1 : R = {mx} := by rw [hR_eq, hTempty]; rfl
          rw [hR1, Finset.sum_singleton]
          have hfilt0 : ({mx} : Finset (Fin n)).filter (fun j => j < mx) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and]; rintro rfl; exact lt_irrefl _
          rw [hfilt0]; norm_num
      | succ m' =>
          have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
          let mxT := T.max' hTne
          have hmxT_mem : mxT ∈ T := Finset.max'_mem T hTne
          have hT_sum := ih T hTne hT_card
          rw [← Finset.add_sum_erase R _ hmx_mem]
          change ((1 / 2 : ℝ) ^ (R.filter (fun j => j < mx)).card +
              if (∀ j ∈ R, j ≤ mx) then (1 / 2 : ℝ) ^ (R.filter (fun j => j < mx)).card else 0) +
            ∑ k ∈ T, ((1 / 2 : ℝ) ^ (R.filter (fun j => j < k)).card +
              if (∀ j ∈ R, j ≤ k) then (1 / 2 : ℝ) ^ (R.filter (fun j => j < k)).card else 0) = 2
          rw [hRlt_mx, hT_card]
          have hite : (if (∀ j ∈ R, j ≤ mx) then (1 / 2 : ℝ) ^ (m' + 1) else 0) = (1 / 2 : ℝ) ^ (m' + 1) := by
            split_ifs; rfl
          rw [hite]
          have hT_congr : ∑ k ∈ T, ((1 / 2 : ℝ) ^ (R.filter (fun j => j < k)).card +
              if (∀ j ∈ R, j ≤ k) then (1 / 2 : ℝ) ^ (R.filter (fun j => j < k)).card else 0) =
              ∑ k ∈ T, (1 / 2 : ℝ) ^ (T.filter (fun j => j < k)).card := by
            apply Finset.sum_congr rfl; intro k hkT
            have hne : k ≠ mx := Finset.ne_of_mem_erase hkT
            have hk_lt : k < mx := lt_of_le_of_ne (hmx_le k (Finset.mem_of_mem_erase hkT)) hne
            have hnotmax : ¬ ∀ j ∈ R, j ≤ k := fun hall => not_lt_of_ge (hall mx hmx_mem) hk_lt
            have hfilt_eq : R.filter (fun j => j < k) = T.filter (fun j => j < k) := by
              ext j; simp only [Finset.mem_filter, T, Finset.mem_erase]
              constructor
              · rintro ⟨hjR, hjk⟩; exact ⟨⟨ne_of_lt (lt_trans hjk hk_lt), hjR⟩, hjk⟩
              · rintro ⟨⟨_, hjR⟩, hjk⟩; exact ⟨hjR, hjk⟩
            simp only [hnotmax, ↓reduceIte, add_zero, hfilt_eq]
          have hT_split :
              ∑ k ∈ T, ((1 / 2 : ℝ) ^ (T.filter (fun j => j < k)).card +
                if (∀ j ∈ T, j ≤ k) then (1 / 2 : ℝ) ^ (T.filter (fun j => j < k)).card else 0) =
              (∑ k ∈ T, (1 / 2 : ℝ) ^ (T.filter (fun j => j < k)).card) + (1 / 2 : ℝ) ^ m' := by
            rw [Finset.sum_add_distrib]
            congr 1
            have huniq : ∀ k ∈ T, (∀ j ∈ T, j ≤ k) ↔ k = mxT := by
              intro k hkT; constructor
              · intro h; exact le_antisymm (Finset.le_max' T k hkT) (h mxT hmxT_mem)
              · rintro rfl j hjT; exact Finset.le_max' T j hjT
            rw [Finset.sum_eq_single mxT]
            · have hfiltT : T.filter (fun j => j < mxT) = T.erase mxT := by
                ext j; simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨hjT, hjlt⟩; exact ⟨ne_of_lt hjlt, hjT⟩
                · rintro ⟨hne, hjT⟩; exact ⟨hjT, lt_of_le_of_ne (Finset.le_max' T j hjT) hne⟩
              have hcT : (T.filter (fun j => j < mxT)).card = m' := by
                rw [hfiltT, Finset.card_erase_of_mem hmxT_mem, hT_card]; omega
              have hmxT_le : ∀ j ∈ T, j ≤ mxT := fun j hj => Finset.le_max' T j hj
              rw [hcT]; split_ifs; rfl
            · intro k hkT hne
              have hnot : ¬ ∀ j ∈ T, j ≤ k := by rw [huniq k hkT]; exact hne
              simp only [hnot, ↓reduceIte]
            · intro h; exact absurd hmxT_mem h
          rw [hT_congr]
          have hpow_step : (1 / 2 : ℝ) ^ (m' + 1) + (1 / 2 : ℝ) ^ (m' + 1) = (1 / 2 : ℝ) ^ m' := by
            rw [pow_succ]; ring
          linarith

/-- Exact sum of `varLateProb C 0 v` over `v ∈ varSet C` equals `2`, hence `varLateProb C 0 v = 2 / card`! -/
lemma varLateProb_zero_eq {n : Nat} {C : WClause n} (hnt : isTaut C = false)
    {v : Fin n} (hv : v ∈ varSet C) :
    varLateProb C 0 v = 2 / ((varSet C).card : ℝ) := by
  have hsum_all : ∑ u ∈ varSet C, varLateProb C 0 u = 2 := by
    unfold varLateProb
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hperπ : ∀ π : Equiv.Perm (Fin n),
        (∑ u ∈ varSet C, ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
          (if 0 ≤ (π.symm u).val then
            (if isUndecAt (histOf π x (π.symm u).val) C = true then (1 : ℝ) else 0) +
            (if isUnitAt (histOf π x (π.symm u).val) u C = true then (1 : ℝ) else 0)
          else 0)) = 2 := by
      intro π
      -- Change variable `k = π.symm u`, and compute exact survival probability `(1/2)^{rank}`!
      let R := (Finset.univ : Finset (Fin n)).filter (fun k => π k ∈ varSet C)
      have hbij : (∑ u ∈ varSet C, ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
          ((if isUndecAt (histOf π x (π.symm u).val) C = true then (1 : ℝ) else 0) +
           (if isUnitAt (histOf π x (π.symm u).val) u C = true then (1 : ℝ) else 0))) =
          ∑ k ∈ R, ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
            ((if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0) +
             (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0)) := by
        refine Finset.sum_bij (fun u _ => π.symm u)
          (fun u hu => by simp [R, hu])
          (fun u₁ _ u₂ _ h => π.symm.injective h)
          (fun k hk => ⟨π k, (Finset.mem_filter.mp hk).2, Equiv.symm_apply_apply π k⟩)
          (fun u _ => by simp)
      simp only [Nat.zero_le, ↓reduceIte]
      rw [hbij]
      -- Exact count of `x` with `∀ j ∈ Rlt, x (π j) = !(litSign C (π j))`:
      have hcount0 : ∀ S : Finset (Fin n),
          (((Finset.univ : Finset (Fin n → Bool)).filter
            (fun x => ∀ j ∈ S, x (π j) = !(litSign C (π j)))).card : ℝ) * ((1 / 2 : ℝ) ^ n) =
          (1 / 2 : ℝ) ^ S.card := by
        intro S
        let U := (Finset.univ : Finset (Fin n)).filter (fun j => j ∉ S)
        let e : {x : Fin n → Bool // x ∈ (Finset.univ : Finset (Fin n → Bool)).filter
            (fun x => ∀ j ∈ S, x (π j) = !(litSign C (π j)))} ≃ (U → Bool) :=
          { toFun := fun x j => x.1 (π j.1)
            invFun := fun f =>
              ⟨fun w => if h1 : π.symm w ∈ S then !(litSign C w) else f ⟨π.symm w, by simp [U, h1]⟩, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                intro j hj; simp [hj]⟩
            left_inv := by
              rintro ⟨x, hx⟩; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              dsimp only; split_ifs with h1
              · simpa using (hx (π.symm w) h1).symm
              · simp
            right_inv := by
              intro f; funext ⟨j, hj⟩; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              simp [hj] }
        have hcard : ((Finset.univ : Finset (Fin n → Bool)).filter
            (fun x => ∀ j ∈ S, x (π j) = !(litSign C (π j)))).card = 2 ^ U.card := by
          have h1 := Fintype.card_congr e
          rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h1
          exact h1
        have hUS : n = U.card + S.card := by
          have hdisj : Disjoint U S := by rw [Finset.disjoint_left]; intro j h1 h2; exact (Finset.mem_filter.mp h1).2 h2
          have hunion : U ∪ S = Finset.univ := by ext j; simp [U]; tauto
          have hc := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, Fintype.card_fin] at hc
          exact hc
        rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
        calc
          (2 : ℝ) ^ U.card * (1 / 2 : ℝ) ^ n
            = (2 : ℝ) ^ U.card * (1 / 2 : ℝ) ^ (U.card + S.card) := by rw [show (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (U.card + S.card) from congrArg ((1 / 2 : ℝ) ^ ·) hUS]
          _ = (2 : ℝ) ^ U.card * ((1 / 2 : ℝ) ^ U.card * (1 / 2 : ℝ) ^ S.card) := by rw [pow_add]
          _ = ((2 : ℝ) ^ U.card * (1 / 2 : ℝ) ^ U.card) * (1 / 2 : ℝ) ^ S.card := by ring
          _ = 1 * (1 / 2 : ℝ) ^ S.card := by rw [← mul_pow]; norm_num
          _ = (1 / 2 : ℝ) ^ S.card := one_mul _

      have hterm_eq : ∀ k ∈ R,
          ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
            ((if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0) +
             (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0)) =
          (1 / 2 : ℝ) ^ (R.filter (fun j => j < k)).card +
            if (∀ j ∈ R, j ≤ k) then (1 / 2 : ℝ) ^ (R.filter (fun j => j < k)).card else 0 := by
        intro k hkR
        let Rlt := R.filter (fun j => j < k)
        have hund_iff : ∀ x : Fin n → Bool,
            isUndecAt (histOf π x k.val) C = true ↔ ∀ j ∈ Rlt, x (π j) = !(litSign C (π j)) := by
          intro x
          unfold isUndecAt; rw [hnt, isSatByHist_histOf_iff π x (le_of_lt k.isLt) hnt]
          simp only [Bool.not_false, Bool.true_and, Bool.not_eq_true']
          unfold cX; simp only [decide_eq_false_iff_not, not_exists, not_and]
          constructor
          · intro h j hj
            have h1 := h j (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
            cases ha : x (π j) <;> cases hb : litSign C (π j) <;> simp_all
          · intro h j hjk hjm heq
            have hjRlt : j ∈ Rlt := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, hjk⟩
            have h1 := h j hjRlt
            rw [heq] at h1; cases litSign C (π j) <;> simp at h1
        have hunit_iff : ∀ x : Fin n → Bool,
            isUnitAt (histOf π x k.val) (π k) C = true ↔
              (∀ j ∈ R, j ≤ k) ∧ (∀ j ∈ Rlt, x (π j) = !(litSign C (π j))) := by
          intro x
          rw [isUnitAt_histOf_iff π x k hnt]
          have hmem : π k ∈ varSet C := (Finset.mem_filter.mp hkR).2
          have hX_iff : cX π x k.val C = false ↔ ∀ j ∈ Rlt, x (π j) = !(litSign C (π j)) := by
            rw [← hund_iff x]; unfold isUndecAt; rw [hnt, isSatByHist_histOf_iff π x (le_of_lt k.isLt) hnt]; simp
          have hmax_iff : (¬ ∃ j : Fin n, k.val + 1 ≤ j.val ∧ π j ∈ varSet C) ↔ (∀ j ∈ R, j ≤ k) := by
            simp only [not_exists, not_and, R, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h j hj; by_contra hgt; push Not at hgt; exact h j hgt hj
            · intro h j hj hjm; have := h j hjm; omega
          rw [hX_iff, hmax_iff]; simp [hmem, and_comm]
        have h1 : ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) * (if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0) =
            (1 / 2 : ℝ) ^ Rlt.card := by
          rw [← hcount0 Rlt]
          have heq : ∀ x : Fin n → Bool,
              ((1 / 2 : ℝ) ^ n) * (if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0) =
              if x ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j)))
              then (1 / 2 : ℝ) ^ n else 0 := by
            intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hund_iff x]
            split_ifs <;> ring
          rw [Finset.sum_congr rfl (fun x _ => heq x), ← Finset.sum_filter]
          have hfilt : (Finset.univ : Finset (Fin n → Bool)).filter
              (fun x => x ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j)))) =
              (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j))) := by
            ext x; simp
          rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) * (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0) =
            if (∀ j ∈ R, j ≤ k) then (1 / 2 : ℝ) ^ Rlt.card else 0 := by
          split_ifs with hmax
          · rw [← hcount0 Rlt]
            have heq : ∀ x : Fin n → Bool,
                ((1 / 2 : ℝ) ^ n) * (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0) =
                if x ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j)))
                then (1 / 2 : ℝ) ^ n else 0 := by
              intro x
              by_cases hc : ∀ j ∈ Rlt, x (π j) = !(litSign C (π j))
              · have hu : isUnitAt (histOf π x k.val) (π k) C = true := (hunit_iff x).mpr ⟨hmax, hc⟩
                have hmem : x ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j))) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
                simp only [hu, hmem, ↓reduceIte, mul_one]
              · have hu : ¬ isUnitAt (histOf π x k.val) (π k) C = true := by rw [hunit_iff x]; tauto
                have hmem : x ∉ (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j))) :=
                  fun hm => hc (Finset.mem_filter.mp hm).2
                have hif1 : (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0) = 0 := by
                  split_ifs; rfl
                have hif2 : (if x ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j)))
                    then (1 / 2 : ℝ) ^ n else 0) = 0 := by
                  split_ifs; rfl
                rw [hif1, hif2, mul_zero]
            rw [Finset.sum_congr rfl (fun x _ => heq x), ← Finset.sum_filter]
            have hfilt : (Finset.univ : Finset (Fin n → Bool)).filter
                (fun x => x ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j)))) =
                (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ j ∈ Rlt, x (π j) = !(litSign C (π j))) := by
              ext x; simp
            rw [hfilt, Finset.sum_const, nsmul_eq_mul]
          · apply Finset.sum_eq_zero; intro x _
            have hnot : ¬ isUnitAt (histOf π x k.val) (π k) C = true := by rw [hunit_iff x]; tauto
            simp [hnot]
        calc
          ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
              ((if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0) +
               (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0))
            = (∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) * (if isUndecAt (histOf π x k.val) C = true then (1 : ℝ) else 0)) +
              (∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) * (if isUnitAt (histOf π x k.val) (π k) C = true then (1 : ℝ) else 0)) := by
              rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _; ring
          _ = _ := by rw [h1, h2]
      rw [Finset.sum_congr rfl hterm_eq]
      have hRne : R.Nonempty := by
        rcases varSet_nonempty C with ⟨u, hu⟩; exact ⟨π.symm u, by simp [R, hu]⟩
      exact geom_sum_two R.card R hRne rfl
    simp_rw [hperπ]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_fin]
    field_simp [ne_of_gt (factorial_pos_real n)]
  have hconst : ∑ u ∈ varSet C, varLateProb C 0 u = ((varSet C).card : ℝ) * varLateProb C 0 v := by
    rw [Finset.sum_congr rfl (fun u hu => varLateProb_symm hnt 0 hu hv), Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < ((varSet C).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (varSet_nonempty C))
  rw [hconst] at hsum_all
  rw [eq_div_iff (ne_of_gt hpos), mul_comm]; exact hsum_all

/-- Binomial `(n, 15/16)` weights on `K : Fin (n + 1)`. -/
noncomputable def binom1516 (n : Nat) (K : Fin (n + 1)) : ℝ :=
  (Nat.choose n K.val : ℝ) * (15 / 16 : ℝ) ^ K.val * (1 / 16 : ℝ) ^ (n - K.val)

lemma binom1516_nonneg (n : Nat) (K : Fin (n + 1)) : 0 ≤ binom1516 n K := by
  unfold binom1516; positivity

lemma sum_binom1516 (n : Nat) : ∑ K : Fin (n + 1), binom1516 n K = 1 := by
  unfold binom1516
  rw [Fin.sum_univ_eq_sum_range (fun k => (Nat.choose n k : ℝ) * (15 / 16 : ℝ) ^ k * (1 / 16 : ℝ) ^ (n - k)) (n + 1)]
  have h : (∑ m ∈ Finset.range (n + 1), (15 / 16 : ℝ) ^ m * (1 / 16 : ℝ) ^ (n - m) * (Nat.choose n m : ℝ)) = 1 := by
    have h0 := add_pow (15 / 16 : ℝ) (1 / 16 : ℝ) n
    have h1 : (15 / 16 : ℝ) + 1 / 16 = 1 := by norm_num
    rw [h1, one_pow] at h0
    exact h0.symm
  trans (∑ m ∈ Finset.range (n + 1), (15 / 16 : ℝ) ^ m * (1 / 16 : ℝ) ^ (n - m) * (Nat.choose n m : ℝ))
  · apply Finset.sum_congr rfl; intro k _; ring
  · exact h

/-- Exact identity relating `(K ~ Bin(n, p), π ~ Unif(S_n))` to subset `V_1 ⊆ Fin n` with product weight `p^|V_1| (1-p)^(n-|V_1|)`! -/
lemma binom_perm_eq_subset_sum {n : Nat} (p : ℝ) (f : Finset (Fin n) → ℝ) :
    ∑ K : Fin (n + 1), ((Nat.choose n K.val : ℝ) * p ^ K.val * (1 - p) ^ (n - K.val)) *
      ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        f ((Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < K.val))) =
    ∑ V1 : Finset (Fin n), p ^ V1.card * (1 - p) ^ (n - V1.card) * f V1 := by
  -- For each `K : Fin (n+1)` and each `V1 : Finset (Fin n)` with `V1.card = K.val`,
  -- how many `π : Equiv.Perm (Fin n)` have `{u | (π.symm u).val < K} = V1`?
  -- Exactly `K! * (n - K)!`! And `choose n K / n! = 1 / (K! * (n - K)!)`!
  have hcount_perm : ∀ V1 : Finset (Fin n),
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < V1.card) = V1)).card : ℝ) =
      (Nat.factorial V1.card : ℝ) * (Nat.factorial (n - V1.card) : ℝ) := by
    intro V1
    let A : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun j => j.val < V1.card)
    have hAcard : A.card = V1.card := by
      have hle : V1.card ≤ n := by simpa using Finset.card_le_univ V1
      have hbij : A.card = (Finset.range V1.card).card := by
        refine Finset.card_bij (fun j _ => j.val)
          (fun j hj => by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact Finset.mem_range.mpr hj)
          (fun j₁ _ j₂ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hle⟩, by simp [A, Finset.mem_range.mp hm], rfl⟩)
      rw [hbij, Finset.card_range]
    have hAc_card : Aᶜ.card = n - V1.card := by
      rw [Finset.card_compl, Fintype.card_fin, hAcard]
    have hV1c_card : V1ᶜ.card = n - V1.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    -- Bijection with `(A ≃ V1) × (Aᶜ ≃ V1ᶜ)`!
    let e : {π : Equiv.Perm (Fin n) // (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < V1.card) = V1} ≃
        ((↥A ≃ ↥V1) × (↥(Aᶜ) ≃ ↥(V1ᶜ))) :=
      { toFun := fun ⟨π, hπ⟩ =>
          ( { toFun := fun ⟨j, hj⟩ => ⟨π j, by
                rw [← hπ]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
                exact (Finset.mem_filter.mp hj).2⟩
              invFun := fun ⟨u, hu⟩ => ⟨π.symm u, by
                rw [← hπ] at hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
              left_inv := fun ⟨j, _⟩ => by ext; simp
              right_inv := fun ⟨u, _⟩ => by ext; simp },
            { toFun := fun ⟨j, hj⟩ => ⟨π j, by
                simp only [Finset.mem_compl] at hj ⊢
                rw [← hπ]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
                intro hlt; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)⟩
              invFun := fun ⟨u, hu⟩ => ⟨π.symm u, by
                simp only [Finset.mem_compl] at hu ⊢
                rw [← hπ] at hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                intro hmem; exact hu (Finset.mem_filter.mp hmem).2⟩
              left_inv := fun ⟨j, _⟩ => by ext; simp
              right_inv := fun ⟨u, _⟩ => by ext; simp } )
        invFun := fun ⟨e1, e2⟩ =>
          ⟨ { toFun := fun j => if hj : j ∈ A then (e1 ⟨j, hj⟩).1 else (e2 ⟨j, Finset.mem_compl.mpr hj⟩).1
              invFun := fun u => if hu : u ∈ V1 then (e1.symm ⟨u, hu⟩).1 else (e2.symm ⟨u, Finset.mem_compl.mpr hu⟩).1
              left_inv := fun j => by
                dsimp only; split_ifs with hj hmem hmem2
                · simp
                · exact absurd (e1 ⟨j, hj⟩).2 hmem
                · exact absurd hmem2 (Finset.mem_compl.mp (e2 ⟨j, Finset.mem_compl.mpr hj⟩).2)
                · simp
              right_inv := fun u => by
                dsimp only; split_ifs with hu hmem hmem2
                · simp
                · exact absurd (e1.symm ⟨u, hu⟩).2 hmem
                · exact absurd hmem2 (Finset.mem_compl.mp (e2.symm ⟨u, Finset.mem_compl.mpr hu⟩).2)
                · simp },
            by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_symm_mk]
              split_ifs with hu
              · simp only [hu, iff_true]; exact (Finset.mem_filter.mp (e1.symm ⟨u, hu⟩).2).2
              · simp only [hu, iff_false]
                have hnotA := Finset.mem_compl.mp (e2.symm ⟨u, Finset.mem_compl.mpr hu⟩).2
                intro hlt; exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) ⟩
        left_inv := by
          rintro ⟨π, hπ⟩; apply Subtype.ext; ext j; dsimp only
          by_cases hj : j ∈ A <;> simp
        right_inv := by
          rintro ⟨e1, e2⟩
          apply Prod.ext
          · apply Equiv.ext; rintro ⟨j, hj⟩; apply Subtype.ext
            simp
          · apply Equiv.ext; rintro ⟨j, hj⟩; apply Subtype.ext
            have hnot : j ∉ A := Finset.mem_compl.mp hj
            simp [hnot] }
    have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < V1.card) = V1)).card =
        Nat.factorial V1.card * Nat.factorial (n - V1.card) := by
      have h1 : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < V1.card) = V1)).card =
          Fintype.card ((↥A ≃ ↥V1) × (↥(Aᶜ) ≃ ↥(V1ᶜ))) := by
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr e
      have he1 : ↥A ≃ ↥V1 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hAcard])
      have he2 : ↥(Aᶜ) ≃ ↥(V1ᶜ) := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hAc_card, hV1c_card])
      have hc1 : Fintype.card (↥A ≃ ↥V1) = Nat.factorial V1.card := by
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl ↥A) he1.symm), Fintype.card_perm, Fintype.card_coe, hAcard]
      have hc2 : Fintype.card (↥(Aᶜ) ≃ ↥(V1ᶜ)) = Nat.factorial (n - V1.card) := by
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl ↥(Aᶜ)) he2.symm), Fintype.card_perm, Fintype.card_coe, hAc_card]
      rw [h1, Fintype.card_prod, hc1, hc2]
    exact_mod_cast hcard
  -- Group LHS inner sum over `π` by `V1 := {u | (π.symm u).val < K.val}`!
  have hinner : ∀ K : Fin (n + 1),
      ∑ π : Equiv.Perm (Fin n),
        f ((Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < K.val)) =
      ∑ V1 ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun V1 => V1.card = K.val),
        ((Nat.factorial K.val : ℝ) * (Nat.factorial (n - K.val) : ℝ)) * f V1 := by
    intro K
    let g : Equiv.Perm (Fin n) → Finset (Fin n) :=
      fun π => (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < K.val)
    have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        g π ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun V1 => V1.card = K.val) := by
      intro π _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
      have hle : K.val ≤ n := Nat.lt_succ_iff.mp K.isLt
      have hbij : ((Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < K.val)).card =
          (Finset.range K.val).card := by
        refine Finset.card_bij (fun u _ => (π.symm u).val)
          (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
          (fun u₁ _ u₂ _ h => π.symm.injective (Fin.ext h))
          (fun m hm => ⟨π ⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hle⟩,
            by simp [Finset.mem_range.mp hm], by simp⟩)
      rw [hbij, Finset.card_range]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl; intro V1 hV1
    have hcardV1 : V1.card = K.val := (Finset.mem_filter.mp hV1).2
    have hcongr : ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => g π = V1), f (g π) =
        ∑ _π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => g π = V1), f V1 :=
      Finset.sum_congr rfl (fun π hπ => by rw [(Finset.mem_filter.mp hπ).2])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hc := hcount_perm V1
    simp only [hcardV1] at hc
    rw [hc]
  simp_rw [hinner]
  have hcancel : ∀ K : Fin (n + 1),
      ((Nat.choose n K.val : ℝ) * p ^ K.val * (1 - p) ^ (n - K.val)) *
        ((1 / (Nat.factorial n : ℝ)) *
          ∑ V1 ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun V1 => V1.card = K.val),
            ((Nat.factorial K.val : ℝ) * (Nat.factorial (n - K.val) : ℝ)) * f V1) =
      ∑ V1 ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun V1 => V1.card = K.val),
        p ^ V1.card * (1 - p) ^ (n - V1.card) * f V1 := by
    intro K
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro V1 hV1
    have hcardV1 : V1.card = K.val := (Finset.mem_filter.mp hV1).2
    have hle : K.val ≤ n := Nat.lt_succ_iff.mp K.isLt
    have hch : (Nat.choose n K.val : ℝ) * ((Nat.factorial K.val : ℝ) * (Nat.factorial (n - K.val) : ℝ)) =
        (Nat.factorial n : ℝ) := by
      rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    rw [hcardV1]
    have hfact_ne : (Nat.factorial n : ℝ) ≠ 0 := ne_of_gt (factorial_pos_real n)
    calc
      ((Nat.choose n K.val : ℝ) * p ^ K.val * (1 - p) ^ (n - K.val)) *
          ((1 / (Nat.factorial n : ℝ)) * ((Nat.factorial K.val : ℝ) * (Nat.factorial (n - K.val) : ℝ) * f V1))
        = ((Nat.choose n K.val : ℝ) * ((Nat.factorial K.val : ℝ) * (Nat.factorial (n - K.val) : ℝ)) / (Nat.factorial n : ℝ)) *
            (p ^ K.val * (1 - p) ^ (n - K.val) * f V1) := by ring
      _ = p ^ K.val * (1 - p) ^ (n - K.val) * f V1 := by rw [hch, div_self hfact_ne, one_mul]
  simp_rw [hcancel]
  -- Partition `Finset.univ : Finset (Finset (Fin n))` by `V1.card : Fin (n + 1)`!
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (n + 1))))
    (g := fun V1 : Finset (Fin n) => (⟨V1.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ V1)⟩ : Fin (n + 1)))
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro K _
  congr 1

/-- Bound `16 * ∑ K, binom1516 n K * varLateProb C K v ≤ (17/32)^(k-1) + (1/2)^(k-1)` (and `= 2` when `k = 1`). -/
lemma binom_varLateProb_bounds {n : Nat} {C : WClause n} (hnt : isTaut C = false)
    {v : Fin n} (hv : v ∈ varSet C) :
    let P := ∑ K : Fin (n + 1), binom1516 n K * varLateProb C K v
    0 ≤ P ∧
    16 * P ≤ (17 / 32 : ℝ) ^ ((varSet C).card - 1) + (1 / 2 : ℝ) ^ ((varSet C).card - 1) ∧
    ((varSet C).card = 1 → 16 * P = 2) := by
  dsimp only
  set P := ∑ K : Fin (n + 1), binom1516 n K * varLateProb C K v
  have hP0 : 0 ≤ P := Finset.sum_nonneg (fun K _ => mul_nonneg (binom1516_nonneg n K) (varLateProb_nonneg C K.val v))
  -- Split `P` into `P_undec + P_unit` and bound each by a pure subset/assignment expectation!
  have hP_le : P ≤
      (∑ K : Fin (n + 1), binom1516 n K * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
          if v ∉ (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < K.val) ∧
             (∀ u ∈ (varSet C).erase v, ¬ (u ∈ (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < K.val) ∧
               x u = litSign C u))
          then (1 : ℝ) else 0)) +
      (∑ K : Fin (n + 1), binom1516 n K * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
          if v ∉ (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < K.val) ∧
             (∀ u ∈ (varSet C).erase v, x u = !(litSign C u))
          then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro K _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (binom1516_nonneg n K)
    unfold varLateProb
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (le_of_lt (factorial_pos_real n)))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro π _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro x _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    set V1 := (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < K.val)
    have hv_iff : K.val ≤ (π.symm v).val ↔ v ∉ V1 := by
      simp only [V1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    change (if K.val ≤ (π.symm v).val then
          (if isUndecAt (histOf π x (π.symm v).val) C = true then (1 : ℝ) else 0) +
          (if isUnitAt (histOf π x (π.symm v).val) v C = true then (1 : ℝ) else 0)
        else 0) ≤
        (if v ∉ V1 ∧ ∀ u ∈ (varSet C).erase v, ¬(u ∈ V1 ∧ x u = litSign C u) then (1 : ℝ) else 0) +
        (if v ∉ V1 ∧ ∀ u ∈ (varSet C).erase v, x u = !(litSign C u) then (1 : ℝ) else 0)
    by_cases hK : K.val ≤ (π.symm v).val
    · have hvnot : v ∉ V1 := hv_iff.mp hK
      simp only [hK, ↓reduceIte]
      apply add_le_add
      · by_cases hu : isUndecAt (histOf π x (π.symm v).val) C = true
        · have hcond : v ∉ V1 ∧ ∀ u ∈ (varSet C).erase v, ¬ (u ∈ V1 ∧ x u = litSign C u) := by
            refine ⟨hvnot, ?_⟩
            rintro u hu_er ⟨huV1, hxs⟩
            have hu_lt : (π.symm u).val < (π.symm v).val := lt_of_lt_of_le (Finset.mem_filter.mp huV1).2 hK
            unfold isUndecAt at hu
            rw [hnt, isSatByHist_histOf_iff π x (le_of_lt (π.symm v).isLt) hnt] at hu
            have hXF : cX π x (π.symm v).val C = false := by simpa using hu
            have hXT : cX π x (π.symm v).val C = true := by
              unfold cX; simp only [decide_eq_true_eq]
              exact ⟨π.symm u, hu_lt, by simpa using Finset.mem_of_mem_erase hu_er, by simpa using hxs⟩
            rw [hXT] at hXF; exact Bool.noConfusion hXF
          simp only [hu, ↓reduceIte]
          split_ifs; exact le_rfl
        · have h0 : (if isUndecAt (histOf π x (π.symm v).val) C = true then (1 : ℝ) else 0) = 0 := by
            split_ifs; rfl
          rw [h0]; split_ifs <;> norm_num
      · by_cases hu : isUnitAt (histOf π x (π.symm v).val) v C = true
        · have hcond : v ∉ V1 ∧ ∀ u ∈ (varSet C).erase v, x u = !(litSign C u) := by
            refine ⟨hvnot, ?_⟩
            intro u hu_er
            have hspec := isUnitAt_histOf_iff π x (π.symm v) hnt
            rw [Equiv.apply_symm_apply] at hspec
            rcases hspec.mp hu with ⟨hXF, _, hno⟩
            have hne : u ≠ v := Finset.ne_of_mem_erase hu_er
            have humem : u ∈ varSet C := Finset.mem_of_mem_erase hu_er
            have hlt : (π.symm u).val < (π.symm v).val := by
              by_contra hge; push Not at hge
              have hval_ne : (π.symm u).val ≠ (π.symm v).val := fun h => hne (π.symm.injective (Fin.ext h))
              exact hno ⟨π.symm u, by omega, by simpa using humem⟩
            have hnot_eq : x u ≠ litSign C u := by
              intro heq
              have hXT : cX π x (π.symm v).val C = true := by
                unfold cX; simp only [decide_eq_true_eq]
                exact ⟨π.symm u, hlt, by simpa using humem, by simpa using heq⟩
              rw [hXT] at hXF; exact Bool.noConfusion hXF
            cases h1 : x u <;> cases h2 : litSign C u <;> simp_all
          simp only [hu, ↓reduceIte]
          split_ifs; exact le_rfl
        · have h0 : (if isUnitAt (histOf π x (π.symm v).val) v C = true then (1 : ℝ) else 0) = 0 := by
            split_ifs; rfl
          rw [h0]; split_ifs <;> norm_num
    · have hvmem : v ∈ V1 := by simp only [V1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      simp [hK, hvmem]
  -- General product factorization over `V1 : Finset (Fin n)` and `x : Fin n → Bool`!
  have hfactor : ∀ (g : Fin n → Bool → Bool → ℝ),
      (∑ V1 : Finset (Fin n), (15 / 16 : ℝ) ^ V1.card * (1 / 16 : ℝ) ^ (n - V1.card) *
        ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) * ∏ u : Fin n, g u (decide (u ∈ V1)) (x u)) =
      ∏ u : Fin n,
        ((15 / 16 : ℝ) * ((g u true true + g u true false) / 2) +
         (1 / 16 : ℝ) * ((g u false true + g u false false) / 2)) := by
    intro g
    let f : Fin n → Bool × Bool → ℝ := fun u b =>
      (if b.1 then (15 / 16 : ℝ) else 1 / 16) * (1 / 2 : ℝ) * g u b.1 b.2
    have hps : (∑ h : Fin n → Bool × Bool, ∏ u : Fin n, f u (h u)) =
        ∏ u : Fin n, ((15 / 16 : ℝ) * ((g u true true + g u true false) / 2) +
          (1 / 16 : ℝ) * ((g u false true + g u false false) / 2)) := by
      rw [← Fintype.prod_sum]
      apply Finset.prod_congr rfl; intro u _
      rw [Fintype.sum_prod_type]
      simp [f]; ring
    rw [← hps]
    let e : (Finset (Fin n) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) :=
      { toFun := fun ⟨V1, x⟩ u => (decide (u ∈ V1), x u)
        invFun := fun h => ((Finset.univ : Finset (Fin n)).filter (fun u => (h u).1 = true), fun u => (h u).2)
        left_inv := by rintro ⟨V1, x⟩; ext u <;> simp
        right_inv := by intro h; funext u; ext <;> simp }
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ (fun ⟨V1, x⟩ => ?_)
    have hprod_eq : (∏ u : Fin n, f u (e (V1, x) u)) =
        (∏ u : Fin n, if decide (u ∈ V1) = true then (15 / 16 : ℝ) else 1 / 16) *
        (∏ _u : Fin n, (1 / 2 : ℝ)) *
        (∏ u : Fin n, g u (decide (u ∈ V1)) (x u)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro u _
      rfl
    rw [hprod_eq]
    have hp1 : (∏ u : Fin n, if decide (u ∈ V1) = true then (15 / 16 : ℝ) else 1 / 16) =
        (15 / 16 : ℝ) ^ V1.card * (1 / 16 : ℝ) ^ (n - V1.card) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hc1 : ((Finset.univ : Finset (Fin n)).filter (fun u => decide (u ∈ V1) = true)).card = V1.card := by
        congr 1; ext u; simp
      have hc2 : ((Finset.univ : Finset (Fin n)).filter (fun u => ¬ decide (u ∈ V1) = true)).card = n - V1.card := by
        have h : (Finset.univ : Finset (Fin n)).filter (fun u => ¬ decide (u ∈ V1) = true) = V1ᶜ := by
          ext u; simp
        rw [h, Finset.card_compl, Fintype.card_fin]
      rw [hc1, hc2]
    have hp2 : (∏ _u : Fin n, (1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ n := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hp1, hp2]; ring
  -- Evaluate term 1 of `hP_le` = `(1/16) * (17/32)^(card - 1)`!
  have hT1 :
      (∑ K : Fin (n + 1), binom1516 n K * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
          if v ∉ (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < K.val) ∧
             (∀ u ∈ (varSet C).erase v, ¬ (u ∈ (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < K.val) ∧
               x u = litSign C u))
          then (1 : ℝ) else 0)) =
      (1 / 16 : ℝ) * (17 / 32 : ℝ) ^ ((varSet C).card - 1) := by
    have hsub := binom_perm_eq_subset_sum (n := n) (15 / 16 : ℝ) (fun V1 =>
      ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
        if v ∉ V1 ∧ (∀ u ∈ (varSet C).erase v, ¬ (u ∈ V1 ∧ x u = litSign C u)) then (1 : ℝ) else 0)
    have h16 : (1 : ℝ) - 15 / 16 = 1 / 16 := by norm_num
    simp only [h16] at hsub
    unfold binom1516
    rw [hsub]
    let g1 : Fin n → Bool → Bool → ℝ := fun u bV bx =>
      if u = v then (if bV then 0 else 1)
      else if u ∈ (varSet C).erase v then (if bV && (bx == litSign C u) then 0 else 1)
      else 1
    have hprod_eq : ∀ V1 : Finset (Fin n), ∀ x : Fin n → Bool,
        (if v ∉ V1 ∧ (∀ u ∈ (varSet C).erase v, ¬ (u ∈ V1 ∧ x u = litSign C u)) then (1 : ℝ) else 0) =
        ∏ u : Fin n, g1 u (decide (u ∈ V1)) (x u) := by
      intro V1 x
      by_cases hcond : v ∉ V1 ∧ (∀ u ∈ (varSet C).erase v, ¬ (u ∈ V1 ∧ x u = litSign C u))
      · split_ifs
        symm; apply Finset.prod_eq_one; intro u _
        dsimp only [g1]
        split_ifs with h1 h2 h3 h4
        · subst h1; exact absurd (of_decide_eq_true h2) hcond.1
        · rfl
        · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h4
          exact absurd h4 (hcond.2 u h3)
        · rfl
        · rfl
      · have hzero : ∃ u : Fin n, g1 u (decide (u ∈ V1)) (x u) = 0 := by
          by_cases hv1 : v ∈ V1
          · exact ⟨v, by simp [g1, hv1]⟩
          · have hnotall : ¬ ∀ u ∈ (varSet C).erase v, ¬ (u ∈ V1 ∧ x u = litSign C u) :=
              fun hall => hcond ⟨hv1, hall⟩
            push Not at hnotall
            rcases hnotall with ⟨u, hu_er, huV1, hxs⟩
            refine ⟨u, ?_⟩
            have huv : u ≠ v := Finset.ne_of_mem_erase hu_er
            simp [g1, huv, huV1, hxs, Finset.mem_of_mem_erase hu_er]
        rcases hzero with ⟨u0, hu0⟩
        have hp0 : (∏ u : Fin n, g1 u (decide (u ∈ V1)) (x u)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ u0) hu0
        rw [hp0]; split_ifs; rfl
    simp_rw [hprod_eq]
    rw [hfactor g1]
    have heval : ∀ u : Fin n,
        ((15 / 16 : ℝ) * ((g1 u true true + g1 u true false) / 2) +
         (1 / 16 : ℝ) * ((g1 u false true + g1 u false false) / 2)) =
        if u = v then (1 / 16 : ℝ)
        else if u ∈ (varSet C).erase v then (17 / 32 : ℝ)
        else 1 := by
      intro u
      by_cases huv : u = v
      · simp only [g1, huv, ↓reduceIte]; norm_num
      · by_cases hu_er : u ∈ (varSet C).erase v
        · cases hls : litSign C u
          · simp only [g1, huv, hu_er, hls, ↓reduceIte]; norm_num
          · simp only [g1, huv, hu_er, hls, ↓reduceIte]; norm_num
        · simp only [g1, huv, hu_er, ↓reduceIte]; norm_num
    simp_rw [heval]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    simp only [↓reduceIte]
    congr 1
    have hrest : (∏ u ∈ Finset.univ.erase v,
        (if u = v then (1 / 16 : ℝ) else if u ∈ (varSet C).erase v then (17 / 32 : ℝ) else 1)) =
        ∏ u ∈ Finset.univ.erase v, (if u ∈ (varSet C).erase v then (17 / 32 : ℝ) else 1) := by
      apply Finset.prod_congr rfl; intro u hu
      have hne : u ≠ v := Finset.ne_of_mem_erase hu
      simp [hne]
    rw [hrest, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hfilt : (Finset.univ.erase v).filter (fun u => u ∈ (varSet C).erase v) = (varSet C).erase v := by
      ext u; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    rw [hfilt, Finset.card_erase_of_mem hv]
  -- Evaluate term 2 of `hP_le` = `(1/16) * (1/2)^(card - 1)`!
  have hT2 :
      (∑ K : Fin (n + 1), binom1516 n K * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
          if v ∉ (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < K.val) ∧
             (∀ u ∈ (varSet C).erase v, x u = !(litSign C u))
          then (1 : ℝ) else 0)) =
      (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ ((varSet C).card - 1) := by
    have hsub := binom_perm_eq_subset_sum (n := n) (15 / 16 : ℝ) (fun V1 =>
      ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
        if v ∉ V1 ∧ (∀ u ∈ (varSet C).erase v, x u = !(litSign C u)) then (1 : ℝ) else 0)
    have h16 : (1 : ℝ) - 15 / 16 = 1 / 16 := by norm_num
    simp only [h16] at hsub
    unfold binom1516
    rw [hsub]
    let g2 : Fin n → Bool → Bool → ℝ := fun u bV bx =>
      if u = v then (if bV then 0 else 1)
      else if u ∈ (varSet C).erase v then (if bx == !(litSign C u) then 1 else 0)
      else 1
    have hprod_eq : ∀ V1 : Finset (Fin n), ∀ x : Fin n → Bool,
        (if v ∉ V1 ∧ (∀ u ∈ (varSet C).erase v, x u = !(litSign C u)) then (1 : ℝ) else 0) =
        ∏ u : Fin n, g2 u (decide (u ∈ V1)) (x u) := by
      intro V1 x
      by_cases hcond : v ∉ V1 ∧ (∀ u ∈ (varSet C).erase v, x u = !(litSign C u))
      · split_ifs
        symm; apply Finset.prod_eq_one; intro u _
        dsimp only [g2]
        split_ifs with h1 h2 h3 h4
        · subst h1; exact absurd (of_decide_eq_true h2) hcond.1
        · rfl
        · rfl
        · exfalso; apply h4; simp [hcond.2 u h3]
        · rfl
      · have hzero : ∃ u : Fin n, g2 u (decide (u ∈ V1)) (x u) = 0 := by
          by_cases hv1 : v ∈ V1
          · exact ⟨v, by simp [g2, hv1]⟩
          · have hnotall : ¬ ∀ u ∈ (varSet C).erase v, x u = !(litSign C u) :=
              fun hall => hcond ⟨hv1, hall⟩
            push Not at hnotall
            rcases hnotall with ⟨u, hu_er, hne_ls⟩
            refine ⟨u, ?_⟩
            have huv : u ≠ v := Finset.ne_of_mem_erase hu_er
            simp [g2, huv, hne_ls, Finset.mem_of_mem_erase hu_er]
        rcases hzero with ⟨u0, hu0⟩
        have hp0 : (∏ u : Fin n, g2 u (decide (u ∈ V1)) (x u)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ u0) hu0
        rw [hp0]; split_ifs; rfl
    simp_rw [hprod_eq]
    rw [hfactor g2]
    have heval : ∀ u : Fin n,
        ((15 / 16 : ℝ) * ((g2 u true true + g2 u true false) / 2) +
         (1 / 16 : ℝ) * ((g2 u false true + g2 u false false) / 2)) =
        if u = v then (1 / 16 : ℝ)
        else if u ∈ (varSet C).erase v then (1 / 2 : ℝ)
        else 1 := by
      intro u
      by_cases huv : u = v
      · simp only [g2, huv, ↓reduceIte]; norm_num
      · by_cases hu_er : u ∈ (varSet C).erase v
        · cases hls : litSign C u
          · simp only [g2, huv, hu_er, hls, ↓reduceIte]; norm_num
          · simp only [g2, huv, hu_er, hls, ↓reduceIte]; norm_num
        · simp only [g2, huv, hu_er, ↓reduceIte]; norm_num
    simp_rw [heval]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    simp only [↓reduceIte]
    congr 1
    have hrest : (∏ u ∈ Finset.univ.erase v,
        (if u = v then (1 / 16 : ℝ) else if u ∈ (varSet C).erase v then (1 / 2 : ℝ) else 1)) =
        ∏ u ∈ Finset.univ.erase v, (if u ∈ (varSet C).erase v then (1 / 2 : ℝ) else 1) := by
      apply Finset.prod_congr rfl; intro u hu
      have hne : u ≠ v := Finset.ne_of_mem_erase hu
      simp [hne]
    rw [hrest, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hfilt : (Finset.univ.erase v).filter (fun u => u ∈ (varSet C).erase v) = (varSet C).erase v := by
      ext u; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    rw [hfilt, Finset.card_erase_of_mem hv]
  refine ⟨hP0, ?_, ?_⟩
  · linarith
  · -- When `|varSet C| = 1`, `C` is a unit clause on `v`, so `isUndecAt = true` and `isUnitAt = true` ALWAYS!
    intro hcard1
    have herase_empty : (varSet C).erase v = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hv, hcard1]
    have hP_eq : P =
        (∑ K : Fin (n + 1), binom1516 n K * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
            if v ∉ (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < K.val) ∧
               (∀ u ∈ (varSet C).erase v, ¬ (u ∈ (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < K.val) ∧
                 x u = litSign C u))
            then (1 : ℝ) else 0)) +
        (∑ K : Fin (n + 1), binom1516 n K * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
            if v ∉ (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < K.val) ∧
               (∀ u ∈ (varSet C).erase v, x u = !(litSign C u))
            then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro K _
      rw [← mul_add]; congr 1
      unfold varLateProb
      rw [← mul_add]; congr 1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro π _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      rw [← mul_add]; congr 1
      set V1 := (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < K.val)
      have hv_iff : K.val ≤ (π.symm v).val ↔ v ∉ V1 := by
        simp only [V1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      have huniq : ∀ u ∈ varSet C, u = v := by
        intro u hu
        by_contra hne
        have hmem : u ∈ (varSet C).erase v := Finset.mem_erase.mpr ⟨hne, hu⟩
        rw [herase_empty] at hmem; exact Finset.notMem_empty u hmem
      have hXF : cX π x (π.symm v).val C = false := by
        unfold cX; simp only [decide_eq_false_iff_not]; push Not
        intro j hj hjm
        have heq : π j = v := huniq (π j) hjm
        have hjeq : j = π.symm v := by rw [← heq, Equiv.symm_apply_apply]
        omega
      have hund : isUndecAt (histOf π x (π.symm v).val) C = true := by
        unfold isUndecAt
        rw [hnt, isSatByHist_histOf_iff π x (le_of_lt (π.symm v).isLt) hnt, hXF]
        rfl
      have hunit : isUnitAt (histOf π x (π.symm v).val) v C = true := by
        have hspec := isUnitAt_histOf_iff π x (π.symm v) hnt
        rw [Equiv.apply_symm_apply] at hspec
        rw [hspec]
        refine ⟨hXF, hv, ?_⟩
        rintro ⟨j, hj, hjm⟩
        have heq : π j = v := huniq (π j) hjm
        have hjeq : j = π.symm v := by rw [← heq, Equiv.symm_apply_apply]
        omega
      by_cases hK : K.val ≤ (π.symm v).val
      · have hvnot : v ∉ V1 := hv_iff.mp hK
        simp [hK, hvnot, hund, hunit, herase_empty]
      · have hvmem : v ∈ V1 := by simp only [V1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        simp [hK, hvmem]
    rw [hP_eq, hT1, hT2, hcard1]; norm_num

/-- Exact numerical inequality: for all `k ≥ 3`, `k * ((17/32)^(k-1) + (1/2)^(k-1)) ≤ 8/5`. -/
lemma coeff_late_le_eight_fifths {k : Nat} (hk : 3 ≤ k) :
    (k : ℝ) * ((17 / 32 : ℝ) ^ (k - 1) + (1 / 2 : ℝ) ^ (k - 1)) ≤ 8 / 5 := by
  have hdec : ∀ m : Nat, 3 ≤ m →
      (m : ℝ) * ((17 / 32 : ℝ) ^ (m - 1) + (1 / 2 : ℝ) ^ (m - 1)) ≤
      (3 : ℝ) * ((17 / 32 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm1 : m + 1 - 1 = m := by omega
      have hmsub : m = (m - 1) + 1 := by omega
      rw [hm1]
      have h1 : ((m + 1 : Nat) : ℝ) * (17 / 32 : ℝ) ^ m ≤ (m : ℝ) * (17 / 32 : ℝ) ^ (m - 1) := by
        rw [hmsub, pow_succ, ← hmsub]
        have hp : (0 : ℝ) ≤ (17 / 32 : ℝ) ^ (m - 1) := by positivity
        push_cast; nlinarith
      have h2 : ((m + 1 : Nat) : ℝ) * (1 / 2 : ℝ) ^ m ≤ (m : ℝ) * (1 / 2 : ℝ) ^ (m - 1) := by
        rw [hmsub, pow_succ, ← hmsub]
        have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m - 1) := by positivity
        push_cast; nlinarith
      linarith
  have hbase : (3 : ℝ) * ((17 / 32 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) ≤ 8 / 5 := by norm_num
  linarith [hdec k hk]

/-- Universal bound for all `k ≥ 1`: `k * ((17/32)^(k-1) + (1/2)^(k-1)) ≤ 3`. -/
lemma coeff_late_le_three {k : Nat} (hk : 1 ≤ k) :
    (k : ℝ) * ((17 / 32 : ℝ) ^ (k - 1) + (1 / 2 : ℝ) ^ (k - 1)) ≤ 3 := by
  by_cases h1 : k = 1
  · subst h1; norm_num
  · by_cases h2 : k = 2
    · subst h2; norm_num
    · have h3 : 3 ≤ k := by omega
      linarith [coeff_late_le_eight_fifths h3]

/-- Exact clause-by-clause decomposition of random-order `E_{Rand}[G_K]` in terms of `varLateProb`. -/
lemma romRandGK_eq_sum_clauses {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) (K : Nat) :
    (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
      ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
        ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val), stepDiff φ σ π k x =
    ∑ i : Fin φ.length,
      if isTaut φ[i.val] = true then (0 : ℝ)
      else φ[i.val].weight * ((posCount σ φ[i.val] : ℝ) - (negCount σ φ[i.val] : ℝ)) *
        varLateProb φ[i.val] K (varSet_nonempty φ[i.val]).choose := by
  have hstep : ∀ π : Equiv.Perm (Fin n), ∀ x : Fin n → Bool,
      (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val), stepDiff φ σ π k x) =
      ∑ i : Fin φ.length,
        if isTaut φ[i.val] = true then (0 : ℝ)
        else φ[i.val].weight * ∑ v ∈ varSet φ[i.val],
          (if litSign φ[i.val] v = σ v then (1 : ℝ) else -1) *
            (if K ≤ (π.symm v).val then
              (if isUndecAt (histOf π x (π.symm v).val) φ[i.val] = true then (1 : ℝ) else 0) +
              (if isUnitAt (histOf π x (π.symm v).val) v φ[i.val] = true then (1 : ℝ) else 0)
            else 0) := by
    intro π x
    simp_rw [stepDiff_eq_sum_clauses]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    set C := φ[i.val]
    cases ht : isTaut C
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.mul_sum]
      -- Reindex `k : Fin n` with `K ≤ k.val` into `v = π k`!
      have hre : (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val), clauseStepDiff σ π k x C) =
          ∑ v : Fin n, if K ≤ (π.symm v).val then clauseStepDiff σ π (π.symm v) x C else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k _ => π k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          simpa using hk
        · intro k1 _ k2 _ h; exact π.injective h
        · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact ⟨π.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, Equiv.apply_symm_apply π v⟩
        · intro k _; rw [Equiv.symm_apply_apply]
      rw [hre]
      -- Drop terms with `v ∉ varSet C` (both `isUndecAt && v ∈ varSet C` and `isUnitAt` are 0!)
      rw [← Finset.sum_subset (Finset.subset_univ (varSet C))]
      · apply Finset.sum_congr rfl; intro v hv
        unfold clauseStepDiff
        rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte, Equiv.apply_symm_apply]
        have hvdec : decide (v ∈ varSet C) = true := decide_eq_true hv
        simp only [hvdec, Bool.and_true]
        have hsign : (if (litSign C v == σ v) = true then (1 : ℝ) else -1) =
            (if litSign C v = σ v then (1 : ℝ) else -1) := by simp
        rw [hsign]
        split_ifs <;> ring
      · intro v _ hvnot
        split_ifs with hK
        · unfold clauseStepDiff
          rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte, Equiv.apply_symm_apply]
          have hvdec : decide (v ∈ varSet C) = false := decide_eq_false hvnot
          have hunit : isUnitAt (histOf π x (π.symm v).val) v C = false := by
            by_contra h
            have ht' : isUnitAt (histOf π x (π.symm v).val) v C = true := by
              cases h0 : isUnitAt (histOf π x (π.symm v).val) v C <;> simp_all
            have hspec := (isUnitAt_histOf_iff π x (π.symm v) ht).mp (by simpa using ht')
            exact hvnot (by simpa using hspec.2.1)
          simp [hvdec, hunit]
        · rfl
    · simp only [↓reduceIte]
      apply Finset.sum_eq_zero; intro k _
      unfold clauseStepDiff; simp [ht]
  have hstep2 : ∀ π : Equiv.Perm (Fin n),
      (∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
        ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K ≤ k.val), stepDiff φ σ π k x) =
      ∑ i : Fin φ.length, ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
        if isTaut φ[i.val] = true then (0 : ℝ)
        else φ[i.val].weight * ∑ v ∈ varSet φ[i.val],
          (if litSign φ[i.val] v = σ v then (1 : ℝ) else -1) *
            (if K ≤ (π.symm v).val then
              (if isUndecAt (histOf π x (π.symm v).val) φ[i.val] = true then (1 : ℝ) else 0) +
              (if isUnitAt (histOf π x (π.symm v).val) v φ[i.val] = true then (1 : ℝ) else 0)
            else 0) := by
    intro π
    simp_rw [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [hstep2]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  set C := φ[i.val]
  cases ht : isTaut C
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpull :
        (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), ∑ x : Fin n → Bool,
          ((1 / 2 : ℝ) ^ n) * (C.weight * ∑ v ∈ varSet C,
            (if litSign C v = σ v then (1 : ℝ) else -1) *
              (if K ≤ (π.symm v).val then
                (if isUndecAt (histOf π x (π.symm v).val) C = true then (1 : ℝ) else 0) +
                (if isUnitAt (histOf π x (π.symm v).val) v C = true then (1 : ℝ) else 0)
              else 0)) =
        C.weight * ∑ v ∈ varSet C, (if litSign C v = σ v then (1 : ℝ) else -1) * varLateProb C K v := by
      have hrearr : ∀ π : Equiv.Perm (Fin n), ∀ x : Fin n → Bool,
          ((1 / 2 : ℝ) ^ n) * (C.weight * ∑ v ∈ varSet C,
            (if litSign C v = σ v then (1 : ℝ) else -1) *
              (if K ≤ (π.symm v).val then
                (if isUndecAt (histOf π x (π.symm v).val) C = true then (1 : ℝ) else 0) +
                (if isUnitAt (histOf π x (π.symm v).val) v C = true then (1 : ℝ) else 0)
              else 0)) =
          ∑ v ∈ varSet C, C.weight * (if litSign C v = σ v then (1 : ℝ) else -1) *
            (((1 / 2 : ℝ) ^ n) *
              (if K ≤ (π.symm v).val then
                (if isUndecAt (histOf π x (π.symm v).val) C = true then (1 : ℝ) else 0) +
                (if isUnitAt (histOf π x (π.symm v).val) v C = true then (1 : ℝ) else 0)
              else 0)) := by
        intro π x; rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
      have hrearr2 : ∀ π : Equiv.Perm (Fin n),
          (∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) * (C.weight * ∑ v ∈ varSet C,
            (if litSign C v = σ v then (1 : ℝ) else -1) *
              (if K ≤ (π.symm v).val then
                (if isUndecAt (histOf π x (π.symm v).val) C = true then (1 : ℝ) else 0) +
                (if isUnitAt (histOf π x (π.symm v).val) v C = true then (1 : ℝ) else 0)
              else 0))) =
          ∑ v ∈ varSet C, ∑ x : Fin n → Bool, C.weight * (if litSign C v = σ v then (1 : ℝ) else -1) *
            (((1 / 2 : ℝ) ^ n) *
              (if K ≤ (π.symm v).val then
                (if isUndecAt (histOf π x (π.symm v).val) C = true then (1 : ℝ) else 0) +
                (if isUnitAt (histOf π x (π.symm v).val) v C = true then (1 : ℝ) else 0)
              else 0)) := by
        intro π; simp_rw [hrearr]; rw [Finset.sum_comm]
      simp_rw [hrearr2]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      unfold varLateProb
      simp_rw [← Finset.mul_sum]
      ring
    rw [hpull]
    set v0 := (varSet_nonempty C).choose
    have hv0 : v0 ∈ varSet C := (varSet_nonempty C).choose_spec
    have hsym : ∑ v ∈ varSet C, (if litSign C v = σ v then (1 : ℝ) else -1) * varLateProb C K v =
        ((posCount σ C : ℝ) - (negCount σ C : ℝ)) * varLateProb C K v0 := by
      have h1 : ∑ v ∈ varSet C, (if litSign C v = σ v then (1 : ℝ) else -1) * varLateProb C K v =
          (∑ v ∈ varSet C, if litSign C v = σ v then (1 : ℝ) else -1) * varLateProb C K v0 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro v hv
        rw [varLateProb_symm ht K hv hv0]
      rw [h1]; congr 1
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      unfold posCount negCount
      ring
    rw [hsym]; ring
  · simp only [↓reduceIte, mul_zero, Finset.sum_const_zero]

/-- **MASTER PART 2 THEOREM (`algDG_rom_gain`)**:
1. Always `romExpected algDG n φ ≥ (3/4) * satWeight φ σ`.
2. Whenever `W_rest := W_U + W_T + W_1 + W_2D + W_3Pos + W_3Neg ≥ ε * OPT` (`0 ≤ ε ≤ 1`),
   `romExpected algDG n φ ≥ (3/4 + ε^2 / 10^8) * OPT`! -/
theorem algDG_rom_always {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) :
    (3 / 4 : ℝ) * satWeight φ σ ≤ romExpected algDG n φ := by
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := factorial_pos_real n
  have hsum : ∑ π : Equiv.Perm (Fin n), (3 / 4 : ℝ) * satWeight φ σ ≤
      ∑ π : Equiv.Perm (Fin n), expectedFrom algDG φ π n 0 [] := by
    apply Finset.sum_le_sum; intro π _
    have hpot := algDG_potential_lower_bound φ σ π
    have hWU : 0 ≤ weightUnsat φ σ := weightUnsat_nonneg φ σ
    have hWT : 0 ≤ weightTaut φ := weightTaut_nonneg φ
    have hstep0 : 0 ≤ ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x *
        (2 * (1 - stepPG φ σ π k x) * dGoodWeight φ σ π k x + stepSlack φ σ π k x) := by
      apply Finset.sum_nonneg; intro k _
      apply Finset.sum_nonneg; intro x _
      apply mul_nonneg (runProb_nonneg algDG φ π x)
      have hp1 : stepPG φ σ π k x ≤ 1 := by
        unfold stepPG dgProb; dsimp only
        split_ifs with h0
        · norm_num
        · have ha : 0 ≤ max 0 (stepFG φ σ π k x - stepTB φ σ π k x) := le_max_left 0 _
          have hb : 0 ≤ max 0 (stepFB φ σ π k x - stepTG φ σ π k x) := le_max_left 0 _
          have hpos : 0 < max 0 (stepFG φ σ π k x - stepTB φ σ π k x) +
              max 0 (stepFB φ σ π k x - stepTG φ σ π k x) := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
          rw [div_le_one hpos]; linarith
      have hd0 : 0 ≤ dGoodWeight φ σ π k x := by
        unfold dGoodWeight; rw [list_map_sum_eq_fin]
        apply Finset.sum_nonneg; intro i _; split_ifs; exact (φ[i.val]).weight_nonneg; exact le_rfl
      have hs0 : 0 ≤ stepSlack φ σ π k x :=
        dgSlack_nonneg (tWeight_le_fWeight _ _ _ _) (tWeight_le_fWeight _ _ _ _)
      nlinarith
    linarith
  unfold romExpected
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_fin] at hsum
  have hdiv := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (le_of_lt hfact_pos))
  have hcancel : (1 / (Nat.factorial n : ℝ)) * ((Nat.factorial n : ℝ) * ((3 / 4 : ℝ) * satWeight φ σ)) =
      (3 / 4 : ℝ) * satWeight φ σ := by
    field_simp [ne_of_gt hfact_pos]
  rw [hcancel] at hdiv
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv

private lemma cat3Neg_weight_le_Nneg {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) :
    (2 / 3 : ℝ) * catWeight φ (isCat3Neg σ) ≤
      ∑ i : Fin φ.length,
        if isCat3Neg σ φ[i.val] then
          φ[i.val].weight * (2 * ((negCount σ φ[i.val] : ℝ) - (posCount σ φ[i.val] : ℝ)) / ((varSet φ[i.val]).card : ℝ))
        else 0 := by
  unfold catWeight
  rw [list_map_sum_eq_fin, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  set C := φ[i.val]
  split_ifs with h3n
  · rcases h3n with ⟨hnt, hs, hc3, hcase⟩
    have hpos_gt : 0 < posCount σ C := (posCount_pos_iff σ hnt).mpr hs
    have hsum := posCount_add_negCount σ C
    have hcard_pos : (0 : ℝ) < ((varSet C).card : ℝ) := by exact_mod_cast (by omega : 0 < (varSet C).card)
    have h3diff : (varSet C).card ≤ 3 * (negCount σ C - posCount σ C) ∧ posCount σ C ≤ negCount σ C := by
      rcases hcase with hp1 | hlt <;> omega
    have hdiff_r : ((varSet C).card : ℝ) ≤ 3 * ((negCount σ C : ℝ) - (posCount σ C : ℝ)) := by
      have h1 : ((varSet C).card : ℝ) ≤ (3 * (negCount σ C - posCount σ C) : Nat) := by exact_mod_cast h3diff.1
      have h2 : ((negCount σ C - posCount σ C : Nat) : ℝ) = (negCount σ C : ℝ) - (posCount σ C : ℝ) :=
        Nat.cast_sub h3diff.2
      push_cast at h1; rw [h2] at h1; exact h1
    have hfrac : (2 / 3 : ℝ) ≤ 2 * ((negCount σ C : ℝ) - (posCount σ C : ℝ)) / ((varSet C).card : ℝ) := by
      rw [le_div_iff₀ hcard_pos]; linarith
    nlinarith [C.weight_nonneg]
  · simp

private lemma wlin_eq_sum {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) :
    weightUnsat φ σ + weightTaut φ + catWeight φ (isCat2D σ) + catWeight φ (isCat3Pos σ) =
      ∑ i : Fin φ.length,
        if isTaut φ[i.val] = true ∨ clauseSat σ φ[i.val] = false ∨
           isCat2D σ φ[i.val] ∨ isCat3Pos σ φ[i.val]
        then φ[i.val].weight else 0 := by
  unfold weightUnsat weightTaut catWeight
  rw [list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  set C := φ[i.val]
  cases ht : isTaut C
  · cases hs : clauseSat σ C
    · simp [isCat2D, isCat3Pos, ht, hs]
    · by_cases h2d : isCat2D σ C
      · have hnot3p : ¬ isCat3Pos σ C := by rintro ⟨_, _, hc3, _⟩; rcases h2d with ⟨_, _, hc2, _⟩; omega
        simp [h2d, hnot3p]
      · by_cases h3p : isCat3Pos σ C
        · simp [h2d, h3p]
        · simp [h2d, h3p]
  · have hs := clauseSat_of_isTaut σ ht
    simp [isCat2D, isCat3Pos, ht, hs]

private lemma g0_clause_err {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) :
    let G0 := (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
          ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 0 ≤ k.val), stepDiff φ σ π k x
    let N_neg := ∑ i : Fin φ.length,
        if isCat3Neg σ φ[i.val] then
          φ[i.val].weight * (2 * ((negCount σ φ[i.val] : ℝ) - (posCount σ φ[i.val] : ℝ)) / ((varSet φ[i.val]).card : ℝ))
        else 0
    let W_lin := weightUnsat φ σ + weightTaut φ + catWeight φ (isCat2D σ) + catWeight φ (isCat3Pos σ)
    |G0 - (2 * catWeight φ (isCat1 σ) - N_neg)| ≤ 2 * W_lin := by
  dsimp only
  rw [romRandGK_eq_sum_clauses, wlin_eq_sum, Finset.mul_sum]
  unfold catWeight
  rw [list_map_sum_eq_fin, Finset.mul_sum]
  have hG0_simp :
      (∑ i : Fin φ.length, if isTaut φ[i.val] = true then (0 : ℝ)
        else φ[i.val].weight * ((posCount σ φ[i.val] : ℝ) - (negCount σ φ[i.val] : ℝ)) *
          varLateProb φ[i.val] 0 (varSet_nonempty φ[i.val]).choose) =
      ∑ i : Fin φ.length, if isTaut φ[i.val] = true then (0 : ℝ)
        else φ[i.val].weight * ((posCount σ φ[i.val] : ℝ) - (negCount σ φ[i.val] : ℝ)) *
          (2 / ((varSet φ[i.val]).card : ℝ)) := by
    apply Finset.sum_congr rfl; intro i _
    cases ht : isTaut φ[i.val]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [varLateProb_zero_eq ht (varSet_nonempty φ[i.val]).choose_spec]
    · simp
  rw [hG0_simp]
  simp only [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => ?_))
  set C := φ[i.val]
  have hw0 : 0 ≤ C.weight := C.weight_nonneg
  have hsum := posCount_add_negCount σ C
  have hcard_pos : (0 : ℝ) < ((varSet C).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (varSet_nonempty C))
  have hfrac_le : |((posCount σ C : ℝ) - (negCount σ C : ℝ)) * (2 / ((varSet C).card : ℝ))| ≤ 2 := by
    rw [abs_mul, abs_of_pos (div_pos (by norm_num) hcard_pos)]
    have habs : |(posCount σ C : ℝ) - (negCount σ C : ℝ)| ≤ ((varSet C).card : ℝ) := by
      rw [abs_le]
      have hsr : (posCount σ C : ℝ) + (negCount σ C : ℝ) = ((varSet C).card : ℝ) := by exact_mod_cast hsum
      constructor <;> linarith
    rw [mul_div_assoc', div_le_iff₀ hcard_pos]; linarith
  cases ht : isTaut C
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hs : clauseSat σ C
    · have hnot1 : ¬ isCat1 σ C := by rintro ⟨_, h, _⟩; simp [hs] at h
      have hnot3n : ¬ isCat3Neg σ C := by rintro ⟨_, h, _⟩; simp [hs] at h
      simp only [hnot1, hnot3n, ↓reduceIte, mul_zero, sub_zero, true_or, or_true]
      rw [mul_assoc, abs_mul, abs_of_nonneg hw0]
      nlinarith
    · have hpos := (posCount_pos_iff σ ht).mpr hs
      by_cases hc1 : (varSet C).card = 1
      · have hp1 : posCount σ C = 1 := by omega
        have hn0 : negCount σ C = 0 := by omega
        have hcat1 : isCat1 σ C := ⟨ht, hs, hc1⟩
        have hnot3n : ¬ isCat3Neg σ C := by rintro ⟨_, _, hc3, _⟩; omega
        have hval : C.weight * ((posCount σ C : ℝ) - (negCount σ C : ℝ)) * (2 / ((varSet C).card : ℝ)) -
            (2 * C.weight - 0) = 0 := by rw [hp1, hn0, hc1]; push_cast; ring
        simp only [hcat1, hnot3n, ↓reduceIte, hval, abs_zero]
        split_ifs <;> linarith
      · by_cases hc2 : (varSet C).card = 2
        · by_cases hp2 : 2 ≤ posCount σ C
          · have h2d : isCat2D σ C := ⟨ht, hs, hc2, hp2⟩
            have hnot1 : ¬ isCat1 σ C := by rintro ⟨_, _, h⟩; omega
            have hnot3n : ¬ isCat3Neg σ C := by rintro ⟨_, _, h, _⟩; omega
            simp only [hnot1, hnot3n, h2d, ↓reduceIte, mul_zero, sub_zero, true_or, or_true]
            rw [mul_assoc, abs_mul, abs_of_nonneg hw0]; nlinarith
          · have hp1 : posCount σ C = 1 := by omega
            have hn1 : negCount σ C = 1 := by omega
            have hnot1 : ¬ isCat1 σ C := by rintro ⟨_, _, h⟩; omega
            have hnot3n : ¬ isCat3Neg σ C := by rintro ⟨_, _, h, _⟩; omega
            simp only [hnot1, hnot3n, ↓reduceIte, hp1, hn1, Nat.cast_one,
              sub_self, mul_zero, zero_mul, abs_zero]
            split_ifs <;> linarith
        · have hc3 : 3 ≤ (varSet C).card := by omega
          have hnot1 : ¬ isCat1 σ C := by rintro ⟨_, _, h⟩; omega
          by_cases h3n : isCat3Neg σ C
          · have hval : C.weight * ((posCount σ C : ℝ) - (negCount σ C : ℝ)) * (2 / ((varSet C).card : ℝ)) -
                (0 - C.weight * (2 * ((negCount σ C : ℝ) - (posCount σ C : ℝ)) / ((varSet C).card : ℝ))) = 0 := by ring
            simp only [hnot1, h3n, ↓reduceIte, mul_zero, hval, abs_zero]
            split_ifs <;> linarith
          · have h3p : isCat3Pos σ C := by
              refine ⟨ht, hs, hc3, ?_⟩
              by_contra h; exact h3n ⟨ht, hs, hc3, by omega⟩
            simp only [hnot1, h3n, h3p, ↓reduceIte, mul_zero, sub_zero, or_true]
            rw [mul_assoc, abs_mul, abs_of_nonneg hw0]; nlinarith
  · have hnot1 : ¬ isCat1 σ C := by rintro ⟨h, _⟩; simp [ht] at h
    have hnot3n : ¬ isCat3Neg σ C := by rintro ⟨h, _⟩; simp [ht] at h
    simp only [hnot1, hnot3n, ↓reduceIte, mul_zero, sub_zero, abs_zero, true_or]
    linarith

private lemma glate_sub_g0_bound {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) :
    let G0 := (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
          ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 0 ≤ k.val), stepDiff φ σ π k x
    let Glate := (16 : ℝ) * ∑ K : Fin (n + 1), binom1516 n K *
        ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
            ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K.val ≤ k.val), stepDiff φ σ π k x)
    let N_neg := ∑ i : Fin φ.length,
        if isCat3Neg σ φ[i.val] then
          φ[i.val].weight * (2 * ((negCount σ φ[i.val] : ℝ) - (posCount σ φ[i.val] : ℝ)) / ((varSet φ[i.val]).card : ℝ))
        else 0
    let W_lin := weightUnsat φ σ + weightTaut φ + catWeight φ (isCat2D σ) + catWeight φ (isCat3Pos σ)
    (1 / 5 : ℝ) * N_neg - 5 * W_lin ≤ Glate - G0 := by
  dsimp only
  have hGlate_eq :
      (16 : ℝ) * ∑ K : Fin (n + 1), binom1516 n K *
        ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
            ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K.val ≤ k.val), stepDiff φ σ π k x) =
      ∑ i : Fin φ.length,
        if isTaut φ[i.val] = true then (0 : ℝ)
        else φ[i.val].weight * ((posCount σ φ[i.val] : ℝ) - (negCount σ φ[i.val] : ℝ)) *
          (16 * ∑ K : Fin (n + 1), binom1516 n K * varLateProb φ[i.val] K.val (varSet_nonempty φ[i.val]).choose) := by
    simp_rw [romRandGK_eq_sum_clauses, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    cases ht : isTaut φ[i.val]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply Finset.sum_congr rfl; intro K _; ring
    · simp
  have hG0_eq :
      (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
          ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 0 ≤ k.val), stepDiff φ σ π k x =
      ∑ i : Fin φ.length,
        if isTaut φ[i.val] = true then (0 : ℝ)
        else φ[i.val].weight * ((posCount σ φ[i.val] : ℝ) - (negCount σ φ[i.val] : ℝ)) *
          (2 / ((varSet φ[i.val]).card : ℝ)) := by
    rw [romRandGK_eq_sum_clauses]
    apply Finset.sum_congr rfl; intro i _
    cases ht : isTaut φ[i.val]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [varLateProb_zero_eq ht (varSet_nonempty φ[i.val]).choose_spec]
    · simp
  rw [hGlate_eq, hG0_eq, wlin_eq_sum]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro i _
  set C := φ[i.val]
  have hw0 : 0 ≤ C.weight := C.weight_nonneg
  have hsum := posCount_add_negCount σ C
  have hcard1_le : 1 ≤ (varSet C).card := Finset.card_pos.mpr (varSet_nonempty C)
  have hcard_pos : (0 : ℝ) < ((varSet C).card : ℝ) := Nat.cast_pos.mpr hcard1_le
  cases ht : isTaut C
  · simp only [Bool.false_eq_true, ↓reduceIte]
    set q := 16 * ∑ K : Fin (n + 1), binom1516 n K * varLateProb C K.val (varSet_nonempty C).choose
    have hq := binom_varLateProb_bounds ht (varSet_nonempty C).choose_spec
    have hq0 : 0 ≤ q := by linarith [hq.1]
    have hq_le : q ≤ (17 / 32 : ℝ) ^ ((varSet C).card - 1) + (1 / 2 : ℝ) ^ ((varSet C).card - 1) := hq.2.1
    have hq_k_le3 : ((varSet C).card : ℝ) * q ≤ 3 := by
      have h1 := coeff_late_le_three hcard1_le
      nlinarith
    have hdiff_bd : -5 * C.weight ≤
        C.weight * ((posCount σ C : ℝ) - (negCount σ C : ℝ)) * q -
        C.weight * ((posCount σ C : ℝ) - (negCount σ C : ℝ)) * (2 / ((varSet C).card : ℝ)) := by
      have habs : |(posCount σ C : ℝ) - (negCount σ C : ℝ)| ≤ ((varSet C).card : ℝ) := by
        rw [abs_le]
        have hsr : (posCount σ C : ℝ) + (negCount σ C : ℝ) = ((varSet C).card : ℝ) := by exact_mod_cast hsum
        constructor <;> linarith
      have h1 : |((posCount σ C : ℝ) - (negCount σ C : ℝ)) * q| ≤ 3 := by
        rw [abs_mul, abs_of_nonneg hq0]; nlinarith
      have h2 : |((posCount σ C : ℝ) - (negCount σ C : ℝ)) * (2 / ((varSet C).card : ℝ))| ≤ 2 := by
        rw [abs_mul, abs_of_pos (div_pos (by norm_num) hcard_pos), mul_div_assoc', div_le_iff₀ hcard_pos]; linarith
      have h3 : -5 ≤ ((posCount σ C : ℝ) - (negCount σ C : ℝ)) * q -
          ((posCount σ C : ℝ) - (negCount σ C : ℝ)) * (2 / ((varSet C).card : ℝ)) := by
        linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
      nlinarith
    cases hs : clauseSat σ C
    · have hnot3n : ¬ isCat3Neg σ C := by rintro ⟨_, h, _⟩; simp [hs] at h
      simp only [hnot3n, ↓reduceIte, mul_zero, true_or, or_true]
      linarith
    · have hpos := (posCount_pos_iff σ ht).mpr hs
      by_cases hc1 : (varSet C).card = 1
      · have hnot3n : ¬ isCat3Neg σ C := by rintro ⟨_, _, hc3, _⟩; omega
        have hq2 : q = 2 := hq.2.2 hc1
        simp only [hnot3n, ↓reduceIte, mul_zero, hq2, hc1, Nat.cast_one, div_one, sub_self]
        split_ifs <;> linarith
      · by_cases hc2 : (varSet C).card = 2
        · by_cases hp2 : 2 ≤ posCount σ C
          · have h2d : isCat2D σ C := ⟨ht, hs, hc2, hp2⟩
            have hnot3n : ¬ isCat3Neg σ C := by rintro ⟨_, _, hc3, _⟩; omega
            simp only [hnot3n, h2d, ↓reduceIte, mul_zero, true_or, or_true]; linarith
          · have hp1 : posCount σ C = 1 := by omega
            have hn1 : negCount σ C = 1 := by omega
            have hnot3n : ¬ isCat3Neg σ C := by rintro ⟨_, _, hc3, _⟩; omega
            simp only [hnot3n, ↓reduceIte, mul_zero, hp1, hn1, Nat.cast_one, sub_self, zero_mul]
            split_ifs <;> linarith
        · have hc3 : 3 ≤ (varSet C).card := by omega
          by_cases h3n : isCat3Neg σ C
          · have hnot2d : ¬ isCat2D σ C := by rintro ⟨_, _, hc2', _⟩; omega
            have hnot3p : ¬ isCat3Pos σ C := by
              rintro ⟨_, _, _, hp2, hle⟩; rcases h3n with ⟨_, _, _, hcase⟩; omega
            simp only [h3n, hnot2d, hnot3p, Bool.true_eq_false, or_self, ↓reduceIte, mul_zero, sub_zero]
            have hkq : ((varSet C).card : ℝ) * q ≤ 8 / 5 := by
              have h1 := coeff_late_le_eight_fifths hc3
              nlinarith
            have hq_bd : q ≤ (8 / 5 : ℝ) / ((varSet C).card : ℝ) := (le_div_iff₀' hcard_pos).mpr hkq
            have hneg_ge_pos : (0 : ℝ) ≤ (negCount σ C : ℝ) - (posCount σ C : ℝ) := by
              rcases h3n with ⟨_, _, _, hcase⟩
              have hlt : posCount σ C ≤ negCount σ C := by rcases hcase with hp1 | hlt <;> omega
              have : (posCount σ C : ℝ) ≤ (negCount σ C : ℝ) := by exact_mod_cast hlt
              linarith
            have hstep : (1 / 5 : ℝ) * (2 * ((negCount σ C : ℝ) - (posCount σ C : ℝ)) / ((varSet C).card : ℝ)) ≤
                ((negCount σ C : ℝ) - (posCount σ C : ℝ)) * (2 / ((varSet C).card : ℝ) - q) := by
              have h2 : (2 / 5 : ℝ) / ((varSet C).card : ℝ) ≤ 2 / ((varSet C).card : ℝ) - q := by
                have : (2 / 5 : ℝ) / ((varSet C).card : ℝ) + (8 / 5 : ℝ) / ((varSet C).card : ℝ) =
                    2 / ((varSet C).card : ℝ) := by ring
                linarith
              have h3 := mul_le_mul_of_nonneg_left h2 hneg_ge_pos
              have heq : (1 / 5 : ℝ) * (2 * ((negCount σ C : ℝ) - (posCount σ C : ℝ)) / ((varSet C).card : ℝ)) =
                  ((negCount σ C : ℝ) - (posCount σ C : ℝ)) * ((2 / 5 : ℝ) / ((varSet C).card : ℝ)) := by ring
              linarith
            have hmul := mul_le_mul_of_nonneg_left hstep hw0
            linarith
          · have h3p : isCat3Pos σ C := by
              refine ⟨ht, hs, hc3, ?_⟩
              by_contra h; exact h3n ⟨ht, hs, hc3, by omega⟩
            simp only [h3n, h3p, ↓reduceIte, mul_zero, or_true]; linarith
  · have hnot3n : ¬ isCat3Neg σ C := by rintro ⟨hnt, _⟩; simp [ht] at hnt
    simp only [hnot3n, ↓reduceIte, mul_zero, true_or, sub_self]
    linarith

theorem algDG_rom_gain {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hrest : ε * satWeight φ σ ≤
      weightUnsat φ σ + weightTaut φ + catWeight φ (isCat1 σ) +
      catWeight φ (isCat2D σ) + catWeight φ (isCat3Pos σ) + catWeight φ (isCat3Neg σ)) :
    (3 / 4 + ε ^ 2 / (10 ^ 8 : ℝ)) * satWeight φ σ ≤ romExpected algDG n φ := by
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := factorial_pos_real n
  set OPT := satWeight φ σ
  set W_U := weightUnsat φ σ
  set W_T := weightTaut φ
  set W_1 := catWeight φ (isCat1 σ)
  set W_2D := catWeight φ (isCat2D σ)
  set W_3P := catWeight φ (isCat3Pos σ)
  set W_3N := catWeight φ (isCat3Neg σ)
  set W_lin := W_U + W_T + W_2D + W_3P
  set Δ := 4 * romExpected algDG n φ - 3 * OPT
  set S := romSlack φ σ
  have hOPT0 : 0 ≤ OPT := by
    unfold OPT satWeight; rw [list_map_sum_eq_fin]
    apply Finset.sum_nonneg; intro i _; split_ifs; exact (φ[i.val]).weight_nonneg; exact le_rfl
  have hWU0 : 0 ≤ W_U := weightUnsat_nonneg φ σ
  have hWT0 : 0 ≤ W_T := weightTaut_nonneg φ
  have hW10 : 0 ≤ W_1 := catWeight_nonneg φ _
  have hW2D0 : 0 ≤ W_2D := catWeight_nonneg φ _
  have hW3P0 : 0 ≤ W_3P := catWeight_nonneg φ _
  have hW3N0 : 0 ≤ W_3N := catWeight_nonneg φ _
  have hS0 : 0 ≤ S := romSlack_nonneg φ σ
  have hrom_eq : 4 * romExpected algDG n φ - 3 * OPT =
      (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        (4 * expectedFrom algDG φ π n 0 [] - 3 * OPT) := by
    unfold romExpected
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_fin]
    field_simp [ne_of_gt hfact_pos]
  have hdG_le_sub : ∀ π : Equiv.Perm (Fin n), ∀ k : Fin n, ∀ x : Fin n → Bool,
      dGoodWeight φ σ π k x ≤ stepFG φ σ π k x - stepTG φ σ π k x := by
    intro π k x
    unfold dGoodWeight stepFG stepTG fWeight tWeight
    rw [list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro i _
    set C := φ[i.val]
    have hw0 : 0 ≤ C.weight := C.weight_nonneg
    cases ht : isTaut C
    · by_cases hcond : (isUndecAt (histOf π x k.val) C && decide (π k ∈ varSet C) &&
          (litSign C (π k) == σ (π k)) &&
          decide (∃ j : Fin n, k.val + 1 ≤ j.val ∧ π j ∈ varSet C ∧ σ (π j) = litSign C (π j))) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨hund, hmem⟩, hls⟩, ⟨j, hj, hjm, _⟩⟩
        have hunitF : isUnitAt (histOf π x k.val) (π k) C = false := by
          by_contra h
          have ht' : isUnitAt (histOf π x k.val) (π k) C = true := by
            cases h0 : isUnitAt (histOf π x k.val) (π k) C <;> simp_all
          have hspec := (isUnitAt_histOf_iff π x k ht).mp ht'
          exact hspec.2.2 ⟨j, by omega, hjm⟩
        simp [hund, hmem, hls, hunitF]
      · simp only [hcond]
        by_cases hu : isUnitAt (histOf π x k.val) (π k) C = true ∧ (litSign C (π k) == σ (π k)) = true
        · have hspec := (isUnitAt_histOf_iff π x k ht).mp hu.1
          have hund : isUndecAt (histOf π x k.val) C = true := by
            unfold isUndecAt; rw [ht, isSatByHist_histOf_iff π x (le_of_lt k.isLt) ht, hspec.1]; rfl
          simp [hu.1, hu.2, hund, hspec.2.1]
        · have hfalse : (isUnitAt (histOf π x k.val) (π k) C && (litSign C (π k) == σ (π k))) = false := by
            cases h1 : isUnitAt (histOf π x k.val) (π k) C <;> cases h2 : (litSign C (π k) == σ (π k)) <;> simp_all
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte, sub_zero]
          split_ifs <;> linarith
    · have hundF : isUndecAt (histOf π x k.val) C = false := by unfold isUndecAt; simp [ht]
      have hunitF : isUnitAt (histOf π x k.val) (π k) C = false := by unfold isUnitAt; simp [hundF]
      simp [hundF, hunitF]
  have hS_le_Δ : W_U + W_T + S ≤ Δ := by
    have hper : ∀ π : Equiv.Perm (Fin n),
        W_U + W_T + totalSlackPerm φ σ π ≤ 4 * expectedFrom algDG φ π n 0 [] - 3 * OPT := by
      intro π
      have hpot := algDG_potential_lower_bound φ σ π
      unfold totalSlackPerm
      have hle : ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * stepSlack φ σ π k x ≤
          ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x *
            (2 * (1 - stepPG φ σ π k x) * dGoodWeight φ σ π k x + stepSlack φ σ π k x) := by
        apply Finset.sum_le_sum; intro k _
        apply Finset.sum_le_sum; intro x _
        apply mul_le_mul_of_nonneg_left _ (runProb_nonneg algDG φ π x)
        have hp1 : stepPG φ σ π k x ≤ 1 := by
          unfold stepPG dgProb; dsimp only
          split_ifs with h0
          · norm_num
          · have ha : 0 ≤ max 0 (stepFG φ σ π k x - stepTB φ σ π k x) := le_max_left 0 _
            have hb : 0 ≤ max 0 (stepFB φ σ π k x - stepTG φ σ π k x) := le_max_left 0 _
            have hpos : 0 < max 0 (stepFG φ σ π k x - stepTB φ σ π k x) +
                max 0 (stepFB φ σ π k x - stepTG φ σ π k x) := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
            rw [div_le_one hpos]; linarith
        have hd0 : 0 ≤ dGoodWeight φ σ π k x := by
          unfold dGoodWeight; rw [list_map_sum_eq_fin]
          apply Finset.sum_nonneg; intro i _; split_ifs; exact (φ[i.val]).weight_nonneg; exact le_rfl
        nlinarith
      linarith
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun π _ => hper π)
    have havg := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (le_of_lt hfact_pos))
    rw [← hrom_eq] at havg
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_fin] at havg
    have hlhs : (1 / (Nat.factorial n : ℝ)) *
        ((Nat.factorial n : ℝ) * W_U + (Nat.factorial n : ℝ) * W_T +
          ∑ π : Equiv.Perm (Fin n), totalSlackPerm φ σ π) = W_U + W_T + S := by
      unfold S romSlack; field_simp [ne_of_gt hfact_pos]
    linarith
  have hlin_le_Δ : W_U + W_T + (1 / 12 : ℝ) * (W_2D + W_3P) ≤ Δ := by
    have hper : ∀ π : Equiv.Perm (Fin n),
        W_U + W_T + (1 / 4 : ℝ) * ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * dGoodWeight φ σ π k x ≤
        4 * expectedFrom algDG φ π n 0 [] - 3 * OPT := by
      intro π
      have hpot := algDG_potential_lower_bound φ σ π
      have hle : (1 / 4 : ℝ) * ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * dGoodWeight φ σ π k x ≤
          ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x *
            (2 * (1 - stepPG φ σ π k x) * dGoodWeight φ σ π k x + stepSlack φ σ π k x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro x _
        have hstep : (1 / 4 : ℝ) * dGoodWeight φ σ π k x ≤
            2 * (1 - stepPG φ σ π k x) * dGoodWeight φ σ π k x + stepSlack φ σ π k x := by
          apply dg_double_true_slack (tWeight_le_fWeight _ _ _ _) (tWeight_le_fWeight _ _ _ _)
          · unfold dGoodWeight; rw [list_map_sum_eq_fin]
            apply Finset.sum_nonneg; intro i _; split_ifs; exact (φ[i.val]).weight_nonneg; exact le_rfl
          · exact hdG_le_sub π k x
        have hmul := mul_le_mul_of_nonneg_left hstep (runProb_nonneg algDG φ π x)
        linarith
      linarith
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun π _ => hper π)
    have havg := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (le_of_lt hfact_pos))
    rw [← hrom_eq] at havg
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_fin,
      ← Finset.mul_sum] at havg
    have hlhs : (1 / (Nat.factorial n : ℝ)) *
        ((Nat.factorial n : ℝ) * W_U + (Nat.factorial n : ℝ) * W_T +
          (1 / 4 : ℝ) * ∑ π : Equiv.Perm (Fin n), ∑ k : Fin n, ∑ x : Fin n → Bool,
            runProb algDG φ π x * dGoodWeight φ σ π k x) =
        W_U + W_T + (1 / 4 : ℝ) * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          ∑ k : Fin n, ∑ x : Fin n → Bool, runProb algDG φ π x * dGoodWeight φ σ π k x) := by
      field_simp [ne_of_gt hfact_pos]
    have hdGood := rom_expected_dGood_ge φ σ
    linarith
  have hWlin_le : W_lin ≤ 12 * Δ := by linarith
  have hΔ0 : 0 ≤ Δ := by linarith
  by_cases hbig : OPT ≤ Δ
  · have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have h1 : (ε ^ 2 / (10 ^ 8 : ℝ)) * OPT ≤ (1 / 4 : ℝ) * OPT := by
      have : ε ^ 2 / (10 ^ 8 : ℝ) ≤ 1 / 4 := by linarith
      exact mul_le_mul_of_nonneg_right this hOPT0
    linarith
  · push Not at hbig
    have hWNT_le : weightNonTaut φ ≤ 2 * OPT := by
      have hnt := weightNonTaut_eq φ σ
      have hsat := satWeight_decomp φ σ
      linarith
    set G0 := (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
          ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 0 ≤ k.val), stepDiff φ σ π k x
    set Glate := (16 : ℝ) * ∑ K : Fin (n + 1), binom1516 n K *
        ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
            ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K.val ≤ k.val), stepDiff φ σ π k x)
    set B := 4 * S + 4 * Real.sqrt (S * weightNonTaut φ)
    have hG0_abs : |G0| ≤ B := by
      let w0 : Fin (n + 1) → ℝ := fun K => if K.val = 0 then 1 else 0
      have hw0_nn : ∀ K, 0 ≤ w0 K := by intro K; dsimp [w0]; split_ifs <;> norm_num
      have hw0_sum : ∑ K : Fin (n + 1), w0 K = 1 := by
        rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))]
        · simp [w0]
        · intro K _ hne
          have hne0 : K.val ≠ 0 := fun h => hne (Fin.ext h)
          simp only [w0, hne0, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hbd := rom_rand_GK_le_slack φ σ w0 hw0_nn hw0_sum
      have heq : (∑ K : Fin (n + 1), w0 K * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          ∑ x : Fin n → Bool, ((1 / 2 : ℝ) ^ n) *
            ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => K.val ≤ k.val), stepDiff φ σ π k x)) = G0 := by
        rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))]
        · simp [w0, G0]
        · intro K _ hne
          have hne0 : K.val ≠ 0 := fun h => hne (Fin.ext h)
          simp only [w0, hne0, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq] at hbd; exact hbd
    have hGlate_abs : |Glate| ≤ 16 * B := by
      have hbd := rom_rand_GK_le_slack φ σ (binom1516 n) (binom1516_nonneg n) (sum_binom1516 n)
      unfold Glate
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
      linarith
    set N_neg := ∑ i : Fin φ.length,
        if isCat3Neg σ φ[i.val] then
          φ[i.val].weight * (2 * ((negCount σ φ[i.val] : ℝ) - (posCount σ φ[i.val] : ℝ)) / ((varSet φ[i.val]).card : ℝ))
        else 0
    have hW3N_le_Nneg : (2 / 3 : ℝ) * W_3N ≤ N_neg := cat3Neg_weight_le_Nneg φ σ
    have hG0_err : |G0 - (2 * W_1 - N_neg)| ≤ 2 * W_lin := g0_clause_err φ σ
    have hGlate_sub_G0 : (1 / 5 : ℝ) * N_neg - 5 * W_lin ≤ Glate - G0 := glate_sub_g0_bound φ σ
    have hNneg_le : N_neg ≤ 85 * B + 25 * W_lin := by
      have h1 : Glate - G0 ≤ 17 * B := by linarith [(abs_le.mp hG0_abs).1, (abs_le.mp hGlate_abs).2]
      linarith
    have hW3N_le : W_3N ≤ 128 * B + 38 * W_lin := by
      have hB0 : 0 ≤ B := by positivity
      have hWlin0 : 0 ≤ W_lin := by linarith
      linarith
    have hW1_le : W_1 ≤ 43 * B + 14 * W_lin := by
      have hG0_hi : G0 ≤ B := (abs_le.mp hG0_abs).2
      have hG0_lo : 2 * W_1 - N_neg - 2 * W_lin ≤ G0 := by linarith [(abs_le.mp hG0_err).1]
      have hWlin0 : 0 ≤ W_lin := by linarith
      linarith
    have hWrest_le : W_lin + W_1 + W_3N ≤ 171 * B + 53 * W_lin := by linarith
    have hΔ_le_sqrt : Δ ≤ Real.sqrt (Δ * OPT) := by
      have hsq : Δ ^ 2 ≤ Δ * OPT := by nlinarith
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hΔ0] at this
    have hsqrt_WNT : Real.sqrt (S * weightNonTaut φ) ≤ 2 * Real.sqrt (Δ * OPT) := by
      have h1 : S * weightNonTaut φ ≤ 4 * (Δ * OPT) := by
        have hS_le : S ≤ Δ := by linarith
        have hWNT0 : 0 ≤ weightNonTaut φ := by
          unfold weightNonTaut; rw [list_map_sum_eq_fin]
          apply Finset.sum_nonneg; intro i _; split_ifs; exact (φ[i.val]).weight_nonneg; exact le_rfl
        nlinarith
      calc
        Real.sqrt (S * weightNonTaut φ) ≤ Real.sqrt (4 * (Δ * OPT)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (2 ^ 2 * (Δ * OPT)) := by norm_num
        _ = 2 * Real.sqrt (Δ * OPT) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hB_le : B ≤ 12 * Real.sqrt (Δ * OPT) := by
      have hS_le : S ≤ Δ := by linarith
      unfold B; linarith
    have hWrest_sqrt : ε * OPT ≤ 3000 * Real.sqrt (Δ * OPT) := by
      have h1 : ε * OPT ≤ W_lin + W_1 + W_3N := by linarith
      have hsqrt0 : 0 ≤ Real.sqrt (Δ * OPT) := Real.sqrt_nonneg _
      linarith
    have hsq : (ε * OPT) ^ 2 ≤ (3000 * Real.sqrt (Δ * OPT)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hε0 hOPT0) hWrest_sqrt 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hΔ0 hOPT0)] at hsq
    have hOPT_pos : 0 < OPT := lt_of_le_of_lt hΔ0 hbig
    have hdiv : ε ^ 2 * OPT ≤ 9000000 * Δ := by
      have hsq' : ε ^ 2 * OPT * OPT ≤ (9000000 * Δ) * OPT := by
        have h1 : (3000 : ℝ) ^ 2 * (Δ * OPT) = (9000000 * Δ) * OPT := by ring
        have h2 : ε ^ 2 * OPT ^ 2 = ε ^ 2 * OPT * OPT := by ring
        linarith only [hsq, h1, h2]
      exact le_of_mul_le_mul_right hsq' hOPT_pos
    have hΔdef : Δ = 4 * romExpected algDG n φ - 3 * OPT := rfl
    have h1 : (ε ^ 2 / (10 ^ 8 : ℝ)) * OPT ≤ Δ / 4 := by
      have h2 : (ε ^ 2 / (10 ^ 8 : ℝ)) * OPT = (ε ^ 2 * OPT) / 100000000 := by ring
      linarith only [hdiv, h2, hΔ0]
    have h3 : (3 / 4 + ε ^ 2 / (10 ^ 8 : ℝ)) * OPT = (3 / 4 : ℝ) * OPT + (ε ^ 2 / (10 ^ 8 : ℝ)) * OPT := by ring
    linarith only [h1, h3, hΔdef]


/- ========================================================================= -/
/- proofs/dev/Part3_GreedyParity.lean -/
/- ========================================================================= -/




/-! ### Part 3: Simple Aggregated 2-Clause Graph, Permutation Pair/Triple Uniformity, and `algGreedyPar` -/

/-- Predicate that `C` is a non-tautological 2-clause on the unordered pair `{u, v}` (`u ≠ v`). -/
def isTwoClauseOn {n : Nat} (u v : Fin n) (C : WClause n) : Prop :=
  isTaut C = false ∧ u ≠ v ∧ varSet C = {u, v}

lemma bne_comm' (a b : Bool) : (a != b) = (b != a) := by cases a <;> cases b <;> rfl

lemma isTwoClauseOn_symm {n : Nat} {u v : Fin n} {C : WClause n} :
    isTwoClauseOn u v C ↔ isTwoClauseOn v u C := by
  unfold isTwoClauseOn
  rw [Finset.pair_comm]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, h3⟩⟩

lemma twoClauseParity_symm {n : Nat} (C : WClause n) (u v : Fin n) :
    twoClauseParity C u v = twoClauseParity C v u := by
  unfold twoClauseParity
  cases litSign C u <;> cases litSign C v <;> decide

/-- Total weight of non-tautological 2-clauses on `{u, v}` with parity target `b`. -/
noncomputable def wPairPar {n : Nat} (φ : WCNF n) (u v : Fin n) (b : Bool) : ℝ :=
  (φ.map (fun C => if isTwoClauseOn u v C ∧ twoClauseParity C u v = b then C.weight else 0)).sum

lemma wPairPar_symm {n : Nat} (φ : WCNF n) (u v : Fin n) (b : Bool) :
    wPairPar φ u v b = wPairPar φ v u b := by
  unfold wPairPar
  rw [list_map_sum_eq_fin, list_map_sum_eq_fin]
  apply Finset.sum_congr rfl; intro i _
  simp only [isTwoClauseOn_symm, twoClauseParity_symm]

lemma wPairPar_nonneg {n : Nat} (φ : WCNF n) (u v : Fin n) (b : Bool) :
    0 ≤ wPairPar φ u v b := by
  unfold wPairPar; rw [list_map_sum_eq_fin]
  apply Finset.sum_nonneg; intro i _; split_ifs; exact (φ[i.val]).weight_nonneg; exact le_rfl

lemma wPairPar_self {n : Nat} (φ : WCNF n) (u : Fin n) (b : Bool) :
    wPairPar φ u u b = 0 := by
  unfold wPairPar; rw [list_map_sum_eq_fin]
  apply Finset.sum_eq_zero; intro i _
  have h : ¬ (isTwoClauseOn u u φ[i.val] ∧ twoClauseParity φ[i.val] u u = b) := by
    rintro ⟨⟨_, hne, _⟩, _⟩; exact hne rfl
  simp only [h, ↓reduceIte]

noncomputable def wTot {n : Nat} (φ : WCNF n) (u v : Fin n) : ℝ :=
  wPairPar φ u v false + wPairPar φ u v true

noncomputable def wNet {n : Nat} (φ : WCNF n) (u v : Fin n) : ℝ :=
  |wPairPar φ u v true - wPairPar φ u v false|

noncomputable def wCancel {n : Nat} (φ : WCNF n) (u v : Fin n) : ℝ :=
  min (wPairPar φ u v false) (wPairPar φ u v true)

noncomputable def tau {n : Nat} (φ : WCNF n) (u v : Fin n) : Bool :=
  decide (wPairPar φ u v false < wPairPar φ u v true)

lemma wTot_symm {n : Nat} (φ : WCNF n) (u v : Fin n) : wTot φ u v = wTot φ v u := by
  unfold wTot; rw [wPairPar_symm φ u v false, wPairPar_symm φ u v true]

lemma wNet_symm {n : Nat} (φ : WCNF n) (u v : Fin n) : wNet φ u v = wNet φ v u := by
  unfold wNet; rw [wPairPar_symm φ u v true, wPairPar_symm φ u v false]

lemma wCancel_symm {n : Nat} (φ : WCNF n) (u v : Fin n) : wCancel φ u v = wCancel φ v u := by
  unfold wCancel; rw [wPairPar_symm φ u v false, wPairPar_symm φ u v true]

lemma tau_symm {n : Nat} (φ : WCNF n) (u v : Fin n) : tau φ u v = tau φ v u := by
  unfold tau; rw [wPairPar_symm φ u v false, wPairPar_symm φ u v true]

lemma wNet_nonneg {n : Nat} (φ : WCNF n) (u v : Fin n) : 0 ≤ wNet φ u v := abs_nonneg _

lemma wCancel_nonneg {n : Nat} (φ : WCNF n) (u v : Fin n) : 0 ≤ wCancel φ u v :=
  le_min (wPairPar_nonneg φ u v false) (wPairPar_nonneg φ u v true)

lemma wNet_self {n : Nat} (φ : WCNF n) (u : Fin n) : wNet φ u u = 0 := by
  unfold wNet; simp [wPairPar_self]

lemma wTot_self {n : Nat} (φ : WCNF n) (u : Fin n) : wTot φ u u = 0 := by
  unfold wTot; simp [wPairPar_self]

lemma wTot_eq_wNet_add_two_wCancel {n : Nat} (φ : WCNF n) (u v : Fin n) :
    wTot φ u v = wNet φ u v + 2 * wCancel φ u v := by
  unfold wTot wNet wCancel
  by_cases h : wPairPar φ u v false ≤ wPairPar φ u v true
  · rw [min_eq_left h, abs_of_nonneg (by linarith)]; ring
  · push Not at h
    rw [min_eq_right (le_of_lt h), abs_of_neg (by linarith)]; ring

lemma wPairPar_eq_wCancel_add_wNet {n : Nat} (φ : WCNF n) (u v : Fin n) (b : Bool) :
    wPairPar φ u v b = wCancel φ u v + if b = tau φ u v then wNet φ u v else 0 := by
  unfold wCancel wNet tau
  by_cases h : wPairPar φ u v false < wPairPar φ u v true
  · have ht : decide (wPairPar φ u v false < wPairPar φ u v true) = true := decide_eq_true h
    rw [ht, min_eq_left (le_of_lt h), abs_of_pos (by linarith)]
    cases b <;> simp
  · have ht : decide (wPairPar φ u v false < wPairPar φ u v true) = false := decide_eq_false h
    push Not at h
    rw [ht, min_eq_right h, abs_of_nonpos (by linarith)]
    cases b <;> simp

/-- Online observability of 2-clauses: filtering `φ` to clauses touching `S` preserves `wPairPar`
on any pair `{u, v}` with `u ∈ S ∨ v ∈ S`! -/
lemma wPairPar_filterByVars_eq {n : Nat} (φ : WCNF n) (S : List (Fin n))
    {u v : Fin n} (hmem : u ∈ S ∨ v ∈ S) (b : Bool) :
    wPairPar (filterByVars φ S) u v b = wPairPar φ u v b := by
  unfold wPairPar filterByVars
  induction φ with
  | nil => simp
  | cons C rest ih =>
    simp only [List.filter_cons]
    by_cases hkeep : C.lits.any (fun l => l.var ∈ S) = true
    · simp only [hkeep, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    · simp only [hkeep, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      have hnot2 : ¬ (isTwoClauseOn u v C ∧ twoClauseParity C u v = b) := by
        rintro ⟨⟨_, _, hvs⟩, _⟩
        have hkeepT : C.lits.any (fun l => l.var ∈ S) = true := by
          rw [List.any_eq_true]
          rcases hmem with huS | hvS
          · have huC : u ∈ varSet C := by rw [hvs]; simp
            unfold varSet at huC
            rw [List.mem_toFinset, List.mem_map] at huC
            rcases huC with ⟨l, hl, hlv⟩
            exact ⟨l, hl, by simpa [hlv] using huS⟩
          · have hvC : v ∈ varSet C := by rw [hvs]; simp
            unfold varSet at hvC
            rw [List.mem_toFinset, List.mem_map] at hvC
            rcases hvC with ⟨l, hl, hlv⟩
            exact ⟨l, hl, by simpa [hlv] using hvS⟩
        exact hkeep hkeepT
      simp only [hnot2, ↓reduceIte, zero_add]

lemma wPairPar_revealed_eq {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) {k : Fin n}
    {u v : Fin n} (hmem : (π.symm u).val ≤ k.val ∨ (π.symm v).val ≤ k.val) (b : Bool) :
    wPairPar (revealed φ π k.val) u v b = wPairPar φ u v b := by
  unfold wPairPar revealed
  induction φ with
  | nil => simp
  | cons C rest ih =>
    simp only [List.filter_cons]
    by_cases hkeep : C.lits.any (fun l => decide ((π.symm l.var).val ≤ k.val)) = true
    · simp only [hkeep, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    · simp only [hkeep, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      have hnot2 : ¬ (isTwoClauseOn u v C ∧ twoClauseParity C u v = b) := by
        rintro ⟨⟨_, _, hvs⟩, _⟩
        have hkeepT : C.lits.any (fun l => decide ((π.symm l.var).val ≤ k.val)) = true := by
          rw [List.any_eq_true]
          rcases hmem with hu | hv
          · have huC : u ∈ varSet C := by rw [hvs]; simp
            unfold varSet at huC; rw [List.mem_toFinset, List.mem_map] at huC
            rcases huC with ⟨l, hl, hlv⟩
            exact ⟨l, hl, decide_eq_true (by simpa [hlv] using hu)⟩
          · have hvC : v ∈ varSet C := by rw [hvs]; simp
            unfold varSet at hvC; rw [List.mem_toFinset, List.mem_map] at hvC
            rcases hvC with ⟨l, hl, hlv⟩
            exact ⟨l, hl, decide_eq_true (by simpa [hlv] using hv)⟩
        exact hkeep hkeepT
      simp only [hnot2, ↓reduceIte, zero_add]

lemma wNet_revealed_eq {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) {k : Fin n}
    {u v : Fin n} (hmem : (π.symm u).val ≤ k.val ∨ (π.symm v).val ≤ k.val) :
    wNet (revealed φ π k.val) u v = wNet φ u v := by
  unfold wNet
  rw [wPairPar_revealed_eq φ π hmem true, wPairPar_revealed_eq φ π hmem false]

lemma tau_revealed_eq {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) {k : Fin n}
    {u v : Fin n} (hmem : (π.symm u).val ≤ k.val ∨ (π.symm v).val ≤ k.val) :
    tau (revealed φ π k.val) u v = tau φ u v := by
  unfold tau
  rw [wPairPar_revealed_eq φ π hmem false, wPairPar_revealed_eq φ π hmem true]

/-! ### Global 2-Clause Decomposition and `symmetrize` Reduction -/

noncomputable def W_2_all {n : Nat} (φ : WCNF n) : ℝ :=
  (φ.map (fun C => if isTaut C = false ∧ (varSet C).card = 2 then C.weight else 0)).sum

noncomputable def degW {n : Nat} (φ : WCNF n) (u : Fin n) : ℝ :=
  ∑ v : Fin n, wNet φ u v

noncomputable def W_simple {n : Nat} (φ : WCNF n) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin n, degW φ u

noncomputable def paritySatSimple {n : Nat} (φ : WCNF n) (x : Fin n → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, if (x u != x v) = tau φ u v then wNet φ u v else 0

noncomputable def violSimple {n : Nat} (φ : WCNF n) (x : Fin n → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, if (x u != x v) = tau φ u v then 0 else wNet φ u v

lemma degW_nonneg {n : Nat} (φ : WCNF n) (u : Fin n) : 0 ≤ degW φ u :=
  Finset.sum_nonneg (fun v _ => wNet_nonneg φ u v)

lemma W_simple_nonneg {n : Nat} (φ : WCNF n) : 0 ≤ W_simple φ :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg (fun u _ => degW_nonneg φ u))

lemma paritySatSimple_add_violSimple {n : Nat} (φ : WCNF n) (x : Fin n → Bool) :
    paritySatSimple φ x + violSimple φ x = W_simple φ := by
  unfold paritySatSimple violSimple W_simple degW
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro u _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v _
  split_ifs <;> ring

/-- For any single clause `C`, summing `if isTwoClauseOn u v C then 1 else 0` over `(u, v)` gives `2` iff
`isTaut C = false ∧ (varSet C).card = 2`, else `0`. -/
lemma sum_isTwoClauseOn_card {n : Nat} (C : WClause n) (f : Fin n → Fin n → ℝ)
    (hsym : ∀ u v, f u v = f v u) :
    (∑ u : Fin n, ∑ v : Fin n, if isTwoClauseOn u v C then f u v else 0) =
      if h : isTaut C = false ∧ (varSet C).card = 2 then
        2 * f (Finset.card_eq_two.mp h.2).choose (Finset.card_eq_two.mp h.2).choose_spec.choose
      else 0 := by
  split_ifs with h
  · set a := (Finset.card_eq_two.mp h.2).choose
    set b := (Finset.card_eq_two.mp h.2).choose_spec.choose
    have hab : a ≠ b ∧ varSet C = {a, b} := (Finset.card_eq_two.mp h.2).choose_spec.choose_spec
    have hiff : ∀ u v : Fin n, isTwoClauseOn u v C ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
      intro u v
      unfold isTwoClauseOn
      rw [h.1, hab.2]
      constructor
      · rintro ⟨_, huv, hset⟩
        have hu : u ∈ ({a, b} : Finset (Fin n)) := by rw [hset]; simp
        have hv : v ∈ ({a, b} : Finset (Fin n)) := by rw [hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl huv
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨rfl, hab.1, rfl⟩
        · exact ⟨rfl, hab.1.symm, Finset.pair_comm a b⟩
    have hsum_v : ∀ u : Fin n,
        (∑ v : Fin n, if isTwoClauseOn u v C then f u v else 0) =
          if u = a then f a b else if u = b then f b a else 0 := by
      intro u
      by_cases hua : u = a
      · rw [hua]; simp only [↓reduceIte]
        rw [Finset.sum_eq_single b]
        · have ht : isTwoClauseOn a b C := (hiff a b).mpr (Or.inl ⟨rfl, rfl⟩)
          simp only [ht, ↓reduceIte]
        · intro v _ hvb
          have hf : ¬ isTwoClauseOn a v C := by rw [hiff]; rintro (⟨_, h1⟩ | ⟨h1, _⟩); exact hvb h1; exact hab.1 h1
          simp only [hf, ↓reduceIte]
        · intro hm; exact absurd (Finset.mem_univ b) hm
      · by_cases hub : u = b
        · rw [hub]; simp only [hab.1.symm, ↓reduceIte]
          rw [Finset.sum_eq_single a]
          · have ht : isTwoClauseOn b a C := (hiff b a).mpr (Or.inr ⟨rfl, rfl⟩)
            simp only [ht, ↓reduceIte]
          · intro v _ hva
            have hf : ¬ isTwoClauseOn b v C := by rw [hiff]; rintro (⟨h1, _⟩ | ⟨_, h1⟩); exact hab.1.symm h1; exact hva h1
            simp only [hf, ↓reduceIte]
          · intro hm; exact absurd (Finset.mem_univ a) hm
        · simp only [hua, hub, ↓reduceIte]
          apply Finset.sum_eq_zero; intro v _
          have hf : ¬ isTwoClauseOn u v C := by rw [hiff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hua h1; exact hub h1
          simp only [hf, ↓reduceIte]
    simp_rw [hsum_v]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · simp only [hab.1.symm, ↓reduceIte, hsym b a]; ring
    · intro u hu hub
      have hua : u ≠ a := Finset.ne_of_mem_erase hu
      simp only [hua, hub, ↓reduceIte]
    · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hab.1.symm, Finset.mem_univ b⟩) hm
  ·
    apply Finset.sum_eq_zero; intro u _
    apply Finset.sum_eq_zero; intro v _
    have hf : ¬ isTwoClauseOn u v C := by
      rintro ⟨ht, huv, hvs⟩
      exact h ⟨ht, by rw [hvs, Finset.card_pair huv]⟩
    simp only [hf, ↓reduceIte]

lemma W_2_all_eq_half_sum_wTot {n : Nat} (φ : WCNF n) :
    W_2_all φ = (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, wTot φ u v := by
  have h1 : ∑ u : Fin n, ∑ v : Fin n, wTot φ u v =
      ∑ i : Fin φ.length, ∑ u : Fin n, ∑ v : Fin n, if isTwoClauseOn u v φ[i.val] then φ[i.val].weight else 0 := by
    have hpair : ∀ u v : Fin n, wTot φ u v =
        ∑ i : Fin φ.length, if isTwoClauseOn u v φ[i.val] then φ[i.val].weight else 0 := by
      intro u v
      unfold wTot wPairPar
      rw [list_map_sum_eq_fin, list_map_sum_eq_fin, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      cases twoClauseParity φ[i.val] u v <;> (by_cases h : isTwoClauseOn u v φ[i.val] <;> simp [h])
    simp_rw [hpair]
    conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [h1]
  unfold W_2_all
  rw [list_map_sum_eq_fin, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [sum_isTwoClauseOn_card φ[i.val] (fun _ _ => φ[i.val].weight) (fun _ _ => rfl)]
  split_ifs <;> ring

lemma W_simple_le_W_2_all {n : Nat} (φ : WCNF n) : W_simple φ ≤ W_2_all φ := by
  rw [W_2_all_eq_half_sum_wTot]
  unfold W_simple degW
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro u _
  apply Finset.sum_le_sum; intro v _
  rw [wTot_eq_wNet_add_two_wCancel]
  linarith [wCancel_nonneg φ u v]

/-- For a non-tautological 2-clause `C` with `varSet C = {u, v}` (`u ≠ v`), `isCat2H σ C` holds
iff `(σ u != σ v) = twoClauseParity C u v`! -/
lemma isCat2H_iff_parity {n : Nat} (σ : Fin n → Bool) {C : WClause n}
    {u v : Fin n} (h2 : isTwoClauseOn u v C) :
    isCat2H σ C ↔ (σ u != σ v) = twoClauseParity C u v := by
  rcases h2 with ⟨hnt, huv, hvs⟩
  have hcard : (varSet C).card = 2 := by rw [hvs, Finset.card_pair huv]
  have hsat_iff : clauseSat σ C = true ↔ σ u = litSign C u ∨ σ v = litSign C v := by
    rw [clauseSat_iff_varSet σ hnt, hvs]; simp
  have hpos_eq : posCount σ C =
      (if litSign C u = σ u then 1 else 0) + (if litSign C v = σ v then 1 else 0) := by
    unfold posCount
    rw [hvs, Finset.filter_insert, Finset.filter_singleton]
    have hnot : u ∉ ({v} : Finset (Fin n)) := by simp [huv]
    by_cases h1 : litSign C u = σ u <;> by_cases h2' : litSign C v = σ v <;>
      simp [h1, h2', huv]
  unfold isCat2H twoClauseParity
  rw [hnt, hcard, hsat_iff, hpos_eq]
  cases σ u <;> cases σ v <;> cases litSign C u <;> cases litSign C v <;> decide

lemma catWeight_2H_le_W_2_all {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) :
    catWeight φ (isCat2H σ) ≤ W_2_all φ := by
  unfold catWeight W_2_all
  rw [list_map_sum_eq_fin, list_map_sum_eq_fin]
  apply Finset.sum_le_sum; intro i _
  by_cases h : isCat2H σ φ[i.val]
  · have h2 : isTaut φ[i.val] = false ∧ (varSet φ[i.val]).card = 2 := ⟨h.1, h.2.2.1⟩
    simp only [h, h2, ↓reduceIte]; exact le_rfl
  · simp only [h, ↓reduceIte]; split_ifs; exact (φ[i.val]).weight_nonneg; exact le_rfl

lemma half_sum_wPairPar_viol_le {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) :
    (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, wPairPar φ u v (!(σ u != σ v)) ≤
      catWeight φ (isCat2D σ) + weightUnsat φ σ := by
  have h1 : ∑ u : Fin n, ∑ v : Fin n, wPairPar φ u v (!(σ u != σ v)) =
      ∑ i : Fin φ.length, ∑ u : Fin n, ∑ v : Fin n,
        if isTwoClauseOn u v φ[i.val] then
          (if twoClauseParity φ[i.val] u v = !(σ u != σ v) then φ[i.val].weight else 0)
        else 0 := by
    have hpair : ∀ u v : Fin n, wPairPar φ u v (!(σ u != σ v)) =
        ∑ i : Fin φ.length, if isTwoClauseOn u v φ[i.val] then
          (if twoClauseParity φ[i.val] u v = !(σ u != σ v) then φ[i.val].weight else 0) else 0 := by
      intro u v
      unfold wPairPar; rw [list_map_sum_eq_fin]
      apply Finset.sum_congr rfl; intro i _
      by_cases h : isTwoClauseOn u v φ[i.val] <;> simp [h]
    simp_rw [hpair]
    conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [h1]
  unfold catWeight weightUnsat
  rw [list_map_sum_eq_fin, list_map_sum_eq_fin, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  set C := φ[i.val]
  have hsym : ∀ u v : Fin n,
      (if twoClauseParity C u v = !(σ u != σ v) then C.weight else 0) =
      (if twoClauseParity C v u = !(σ v != σ u) then C.weight else 0) := by
    intro u v; rw [twoClauseParity_symm, bne_comm']
  rw [sum_isTwoClauseOn_card C _ hsym]
  by_cases h2 : isTaut C = false ∧ (varSet C).card = 2
  · have hL : (if h : isTaut C = false ∧ (varSet C).card = 2 then
          2 * (if twoClauseParity C (Finset.card_eq_two.mp h.2).choose (Finset.card_eq_two.mp h.2).choose_spec.choose =
            !(σ (Finset.card_eq_two.mp h.2).choose != σ (Finset.card_eq_two.mp h.2).choose_spec.choose) then C.weight else 0)
        else 0) =
        2 * (if twoClauseParity C (Finset.card_eq_two.mp h2.2).choose (Finset.card_eq_two.mp h2.2).choose_spec.choose =
          !(σ (Finset.card_eq_two.mp h2.2).choose != σ (Finset.card_eq_two.mp h2.2).choose_spec.choose) then C.weight else 0) := by
      split_ifs <;> rfl
    rw [hL]
    set a := (Finset.card_eq_two.mp h2.2).choose
    set b := (Finset.card_eq_two.mp h2.2).choose_spec.choose
    have hab : a ≠ b ∧ varSet C = {a, b} := (Finset.card_eq_two.mp h2.2).choose_spec.choose_spec
    by_cases hpar : twoClauseParity C a b = !(σ a != σ b)
    · have hL2 : (if twoClauseParity C a b = !(σ a != σ b) then C.weight else 0) = C.weight := by split_ifs; rfl
      rw [hL2]
      have h2ab : isTwoClauseOn a b C := ⟨h2.1, hab.1, hab.2⟩
      have hnot2H : ¬ isCat2H σ C := by
        rw [isCat2H_iff_parity σ h2ab, hpar]; cases (σ a != σ b) <;> decide
      cases hs : clauseSat σ C
      · have hnot2D : ¬ isCat2D σ C := by rintro ⟨_, h, _⟩; simp [hs] at h
        simp only [hnot2D, h2.1, Bool.not_false, Bool.and_self, ↓reduceIte, zero_add]; linarith
      · have hpos := (posCount_pos_iff σ h2.1).mpr hs
        have h2D : isCat2D σ C := by
          refine ⟨h2.1, hs, h2.2, ?_⟩
          by_contra hlt; push Not at hlt
          exact hnot2H ⟨h2.1, hs, h2.2, by omega⟩
        simp only [h2D, h2.1, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, add_zero]; linarith
    · have hL2 : (if twoClauseParity C a b = !(σ a != σ b) then C.weight else 0) = 0 := by split_ifs; rfl
      rw [hL2]; split_ifs <;> linarith [C.weight_nonneg]
  · have hL : (if h : isTaut C = false ∧ (varSet C).card = 2 then
          2 * (if twoClauseParity C (Finset.card_eq_two.mp h.2).choose (Finset.card_eq_two.mp h.2).choose_spec.choose =
            !(σ (Finset.card_eq_two.mp h.2).choose != σ (Finset.card_eq_two.mp h.2).choose_spec.choose) then C.weight else 0)
        else 0) = 0 := by
      split_ifs; rfl
    rw [hL]; split_ifs <;> linarith [C.weight_nonneg]

lemma W_2_all_sub_W_simple_le {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) :
    W_2_all φ - W_simple φ ≤ 2 * (catWeight φ (isCat2D σ) + weightUnsat φ σ) := by
  rw [W_2_all_eq_half_sum_wTot]
  unfold W_simple degW
  have hdiff :
      (1 / 2 : ℝ) * (∑ u : Fin n, ∑ v : Fin n, wTot φ u v) -
      (1 / 2 : ℝ) * (∑ u : Fin n, ∑ v : Fin n, wNet φ u v) =
      2 * ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, wCancel φ u v) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hin : ∀ u : Fin n, (∑ v : Fin n, wTot φ u v) - (∑ v : Fin n, wNet φ u v) =
        2 * ∑ v : Fin n, wCancel φ u v := by
      intro u; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      linarith [wTot_eq_wNet_add_two_wCancel φ u v]
    simp_rw [hin, ← Finset.mul_sum]; ring
  rw [hdiff]
  have hle : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, wCancel φ u v ≤
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, wPairPar φ u v (!(σ u != σ v)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    unfold wCancel
    cases !(σ u != σ v)
    · exact min_le_left _ _
    · exact min_le_right _ _
  linarith [half_sum_wPairPar_viol_le φ σ]

lemma violSimple_le {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) :
    violSimple φ σ ≤ catWeight φ (isCat2D σ) + weightUnsat φ σ := by
  refine le_trans ?_ (half_sum_wPairPar_viol_le φ σ)
  unfold violSimple
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro u _
  apply Finset.sum_le_sum; intro v _
  rw [wPairPar_eq_wCancel_add_wNet φ u v (!(σ u != σ v))]
  split_ifs with h1 h2
  · linarith [wCancel_nonneg φ u v, wNet_nonneg φ u v]
  · linarith [wCancel_nonneg φ u v]
  · linarith [wCancel_nonneg φ u v]
  · exfalso; cases h3 : (σ u != σ v) <;> cases h4 : tau φ u v <;> simp_all

lemma W_2_all_le_sat_add_unsat {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) :
    W_2_all φ ≤ satWeight φ σ + weightUnsat φ σ := by
  unfold W_2_all satWeight weightUnsat
  rw [list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  cases ht : isTaut φ[i.val]
  · cases hs : clauseSat σ φ[i.val]
    · simp only [Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, zero_add]
      split_ifs <;> linarith [(φ[i.val]).weight_nonneg]
    · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      split_ifs <;> linarith [(φ[i.val]).weight_nonneg]
  · simp only [Bool.true_eq_false, false_and, ↓reduceIte]
    split_ifs <;> linarith [(φ[i.val]).weight_nonneg]

/-- Universal `symmetrize` lower bound: ANY symmetrized algorithm gets `≥ (1/2) * OPT` ALWAYS! -/
theorem romExpected_symmetrize_ge_half (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) :
    (1 / 2 : ℝ) * satWeight φ σ ≤ romExpected (symmetrize A) n φ := by
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := factorial_pos_real n
  have hper : ∀ π : Equiv.Perm (Fin n),
      (1 / 2 : ℝ) * satWeight φ σ ≤ expectedFrom (symmetrize A) φ π n 0 [] := by
    intro π
    rw [expectedFrom_eq_sum]
    have hsplit : ∑ x : Fin n → Bool, runProb (symmetrize A) φ π x * satWeight φ x =
        ∑ i : Fin φ.length, ∑ x : Fin n → Bool,
          runProb (symmetrize A) φ π x * (if clauseSat x φ[i.val] then φ[i.val].weight else 0) := by
      unfold satWeight
      simp_rw [list_map_sum_eq_fin, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hsplit]
    unfold satWeight; rw [list_map_sum_eq_fin, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    split_ifs
    · exact expected_symmetrize_clause_ge_half A φ π φ[i.val]
    · rw [mul_zero]
      apply Finset.sum_nonneg; intro x _
      apply mul_nonneg (runProb_nonneg _ _ _ _)
      split_ifs; exact (φ[i.val]).weight_nonneg; exact le_rfl
  unfold romExpected
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun π _ => hper π)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_fin] at hsum
  have hdiv := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (le_of_lt hfact_pos))
  have hcancel : (1 / (Nat.factorial n : ℝ)) * ((Nat.factorial n : ℝ) * ((1 / 2 : ℝ) * satWeight φ σ)) =
      (1 / 2 : ℝ) * satWeight φ σ := by field_simp [ne_of_gt hfact_pos]
  rw [hcancel] at hdiv
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv

/-- **MASTER `symmetrize` DECOMPOSITION** (used by BOTH Part 3 `algGreedyPar` and Part 4 `algScaleGibbs`!):
For EVERY `A : RandOnlineAlg`, `φ`, `σ`, `π`:
`(3/4) W_2_all + (1/2) (E_{x ~ A}[paritySatSimple] - (1/2) W_simple) + (1/2) (W_T + W_1 + W_3P + W_3N) ≤ E[symmetrize A]`. -/
theorem expected_symmetrize_decomp (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (σ : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) :
    (3 / 4 : ℝ) * W_2_all φ +
      (1 / 2 : ℝ) * ((∑ x : Fin n → Bool, runProb A φ π x * paritySatSimple φ x) - (1 / 2 : ℝ) * W_simple φ) +
      (1 / 2 : ℝ) * (weightTaut φ + catWeight φ (isCat1 σ) + catWeight φ (isCat3Pos σ) + catWeight φ (isCat3Neg σ)) ≤
    expectedFrom (symmetrize A) φ π n 0 [] := by
  rw [expectedFrom_eq_sum]
  have hsplit : ∑ x : Fin n → Bool, runProb (symmetrize A) φ π x * satWeight φ x =
      ∑ i : Fin φ.length, ∑ x : Fin n → Bool,
        runProb (symmetrize A) φ π x * (if clauseSat x φ[i.val] then φ[i.val].weight else 0) := by
    unfold satWeight; simp_rw [list_map_sum_eq_fin, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hsplit]
  -- Split the clause sum into 2-clauses (`isTaut = false ∧ card = 2`) and non-2-clauses!
  have h2_sum :
      ∑ i : Fin φ.length,
        (if isTaut φ[i.val] = false ∧ (varSet φ[i.val]).card = 2 then
          ∑ x : Fin n → Bool, runProb (symmetrize A) φ π x * (if clauseSat x φ[i.val] then φ[i.val].weight else 0)
        else 0) =
      (3 / 4 : ℝ) * W_2_all φ +
        (1 / 2 : ℝ) * ((∑ x : Fin n → Bool, runProb A φ π x * paritySatSimple φ x) - (1 / 2 : ℝ) * W_simple φ) := by
    have hcl : ∀ i : Fin φ.length,
        (if isTaut φ[i.val] = false ∧ (varSet φ[i.val]).card = 2 then
          ∑ x : Fin n → Bool, runProb (symmetrize A) φ π x * (if clauseSat x φ[i.val] then φ[i.val].weight else 0)
        else 0) =
        (1 / 2 : ℝ) * (if isTaut φ[i.val] = false ∧ (varSet φ[i.val]).card = 2 then φ[i.val].weight else 0) +
        (1 / 4 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          if isTwoClauseOn u v φ[i.val] then
            φ[i.val].weight * ∑ x : Fin n → Bool, runProb A φ π x *
              (if (x u != x v) = twoClauseParity φ[i.val] u v then (1 : ℝ) else 0)
          else 0 := by
      intro i
      set C := φ[i.val]
      have hsym : ∀ u v : Fin n,
          C.weight * (∑ x : Fin n → Bool, runProb A φ π x * (if (x u != x v) = twoClauseParity C u v then (1 : ℝ) else 0)) =
          C.weight * (∑ x : Fin n → Bool, runProb A φ π x * (if (x v != x u) = twoClauseParity C v u then (1 : ℝ) else 0)) := by
        intro u v; congr 1; apply Finset.sum_congr rfl; intro x _; rw [bne_comm', twoClauseParity_symm]
      rw [sum_isTwoClauseOn_card C _ hsym]
      split_ifs with h2
      · set a := (Finset.card_eq_two.mp h2.2).choose
        set b := (Finset.card_eq_two.mp h2.2).choose_spec.choose
        have hab : a ≠ b ∧ varSet C = {a, b} := (Finset.card_eq_two.mp h2.2).choose_spec.choose_spec
        rw [expected_symmetrize_twoClause A φ π h2.1 hab.1 hab.2]
        ring
      · ring
    simp_rw [hcl]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hfirst : (∑ i : Fin φ.length, if isTaut φ[i.val] = false ∧ (varSet φ[i.val]).card = 2 then φ[i.val].weight else 0) =
        W_2_all φ := by unfold W_2_all; rw [list_map_sum_eq_fin]
    rw [hfirst]
    -- Swap sums in the second term: `i` inside `(u, v)` and `x`!
    have hsec :
        (∑ i : Fin φ.length, ∑ u : Fin n, ∑ v : Fin n,
          if isTwoClauseOn u v φ[i.val] then
            φ[i.val].weight * ∑ x : Fin n → Bool, runProb A φ π x *
              (if (x u != x v) = twoClauseParity φ[i.val] u v then (1 : ℝ) else 0)
          else 0) =
        (∑ u : Fin n, ∑ v : Fin n, wCancel φ u v) +
        2 * ∑ x : Fin n → Bool, runProb A φ π x * paritySatSimple φ x := by
      rw [Finset.sum_comm]
      have hswap : ∀ u : Fin n,
          (∑ i : Fin φ.length, ∑ v : Fin n,
            if isTwoClauseOn u v φ[i.val] then
              φ[i.val].weight * ∑ x : Fin n → Bool, runProb A φ π x *
                (if (x u != x v) = twoClauseParity φ[i.val] u v then (1 : ℝ) else 0)
            else 0) =
          ∑ v : Fin n, ∑ x : Fin n → Bool, runProb A φ π x * wPairPar φ u v (x u != x v) := by
        intro u
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        have hstep : ∀ i : Fin φ.length,
            (if isTwoClauseOn u v φ[i.val] then
              φ[i.val].weight * ∑ x : Fin n → Bool, runProb A φ π x *
                (if (x u != x v) = twoClauseParity φ[i.val] u v then (1 : ℝ) else 0)
            else 0) =
            ∑ x : Fin n → Bool, runProb A φ π x *
              (if isTwoClauseOn u v φ[i.val] ∧ twoClauseParity φ[i.val] u v = (x u != x v) then φ[i.val].weight else 0) := by
          intro i
          by_cases h2 : isTwoClauseOn u v φ[i.val]
          · simp only [h2, ↓reduceIte, true_and, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _
            by_cases hp : (x u != x v) = twoClauseParity φ[i.val] u v
            · have h1 : (if (x u != x v) = twoClauseParity φ[i.val] u v then (1 : ℝ) else 0) = 1 := by simp only [hp, ↓reduceIte]
              have h2' : (if twoClauseParity φ[i.val] u v = (x u != x v) then φ[i.val].weight else 0) = φ[i.val].weight := by
                simp only [hp.symm, ↓reduceIte]
              rw [h1, h2']; ring
            · have hp' : twoClauseParity φ[i.val] u v ≠ (x u != x v) := Ne.symm hp
              have h1 : (if (x u != x v) = twoClauseParity φ[i.val] u v then (1 : ℝ) else 0) = 0 := by simp only [hp, ↓reduceIte]
              have h2' : (if twoClauseParity φ[i.val] u v = (x u != x v) then φ[i.val].weight else 0) = 0 := by
                simp only [hp', ↓reduceIte]
              rw [h1, h2']; ring
          · simp only [h2, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        unfold wPairPar; rw [list_map_sum_eq_fin, Finset.mul_sum]
      simp_rw [hswap]
      have hpair_exp : ∀ u v : Fin n,
          (∑ x : Fin n → Bool, runProb A φ π x * wPairPar φ u v (x u != x v)) =
          wCancel φ u v + ∑ x : Fin n → Bool, runProb A φ π x * (if (x u != x v) = tau φ u v then wNet φ u v else 0) := by
        intro u v
        simp_rw [wPairPar_eq_wCancel_add_wNet, mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_runProb_eq_one A φ π, one_mul]
      simp_rw [hpair_exp, Finset.sum_add_distrib]
      congr 1
      unfold paritySatSimple
      have hpull : 2 * ∑ x : Fin n → Bool, runProb A φ π x *
            ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, if (x u != x v) = tau φ u v then wNet φ u v else 0) =
          ∑ x : Fin n → Bool, ∑ u : Fin n, ∑ v : Fin n,
            runProb A φ π x * (if (x u != x v) = tau φ u v then wNet φ u v else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        calc
          2 * (runProb A φ π x * ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, if (x u != x v) = tau φ u v then wNet φ u v else 0))
            = runProb A φ π x * ∑ u : Fin n, ∑ v : Fin n, if (x u != x v) = tau φ u v then wNet φ u v else 0 := by ring
          _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
      rw [hpull]
      symm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_comm]
    rw [hsec]
    have hcancel_eq : ∑ u : Fin n, ∑ v : Fin n, wCancel φ u v = W_2_all φ - W_simple φ := by
      rw [W_2_all_eq_half_sum_wTot]; unfold W_simple degW
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hin : ∀ u : Fin n, (∑ v : Fin n, wTot φ u v) - (∑ v : Fin n, wNet φ u v) =
          2 * ∑ v : Fin n, wCancel φ u v := by
        intro u; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _; linarith [wTot_eq_wNet_add_two_wCancel φ u v]
      simp_rw [hin, ← Finset.mul_sum]; ring
    rw [hcancel_eq]; ring
  -- Lower bound the non-2-clause sum by `(1/2) * (W_T + W_1 + W_3P + W_3N)`!
  have hnon2 :
      (1 / 2 : ℝ) * (weightTaut φ + catWeight φ (isCat1 σ) + catWeight φ (isCat3Pos σ) + catWeight φ (isCat3Neg σ)) ≤
      ∑ i : Fin φ.length,
        if ¬ (isTaut φ[i.val] = false ∧ (varSet φ[i.val]).card = 2) then
          ∑ x : Fin n → Bool, runProb (symmetrize A) φ π x * (if clauseSat x φ[i.val] then φ[i.val].weight else 0)
        else 0 := by
    unfold weightTaut catWeight
    rw [list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin, list_map_sum_eq_fin]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    set C := φ[i.val]
    have hge := expected_symmetrize_clause_ge_half A φ π C
    have hnn : 0 ≤ ∑ x : Fin n → Bool, runProb (symmetrize A) φ π x * (if clauseSat x C then C.weight else 0) :=
      Finset.sum_nonneg (fun x _ => mul_nonneg (runProb_nonneg _ _ _ _) (by split_ifs; exact C.weight_nonneg; exact le_rfl))
    cases ht : isTaut C
    · by_cases hc2 : (varSet C).card = 2
      · have hnot1 : ¬ isCat1 σ C := by rintro ⟨_, _, h⟩; omega
        have hnot3p : ¬ isCat3Pos σ C := by rintro ⟨_, _, h, _⟩; omega
        have hnot3n : ¬ isCat3Neg σ C := by rintro ⟨_, _, h, _⟩; omega
        simp [hc2, hnot1, hnot3p, hnot3n]
      · simp only [Bool.false_eq_true, hc2, and_false, not_false_eq_true, ↓reduceIte, zero_add]
        by_cases h1 : isCat1 σ C
        · have hnot3p : ¬ isCat3Pos σ C := by rintro ⟨_, _, h, _⟩; rcases h1 with ⟨_, _, hc1⟩; omega
          have hnot3n : ¬ isCat3Neg σ C := by rintro ⟨_, _, h, _⟩; rcases h1 with ⟨_, _, hc1⟩; omega
          simp only [h1, hnot3p, hnot3n, ↓reduceIte, add_zero]; linarith
        · by_cases h3p : isCat3Pos σ C
          · have hnot3n : ¬ isCat3Neg σ C := by
              rintro ⟨_, _, _, hc⟩; rcases h3p with ⟨_, _, _, hp2, hle⟩; omega
            simp only [h1, h3p, hnot3n, ↓reduceIte, zero_add, add_zero]; linarith
          · by_cases h3n : isCat3Neg σ C
            · simp only [h1, h3p, h3n, ↓reduceIte, zero_add]; linarith
            · simp only [h1, h3p, h3n, ↓reduceIte, add_zero, mul_zero]; exact hnn
    · have hnot1 : ¬ isCat1 σ C := by rintro ⟨h, _⟩; simp [ht] at h
      have hnot3p : ¬ isCat3Pos σ C := by rintro ⟨h, _⟩; simp [ht] at h
      have hnot3n : ¬ isCat3Neg σ C := by rintro ⟨h, _⟩; simp [ht] at h
      simp only [Bool.true_eq_false, false_and, not_false_eq_true, hnot1, hnot3p, hnot3n, ↓reduceIte, add_zero]; linarith
  have hcomb :
      (∑ i : Fin φ.length,
        if isTaut φ[i.val] = false ∧ (varSet φ[i.val]).card = 2 then
          ∑ x : Fin n → Bool, runProb (symmetrize A) φ π x * (if clauseSat x φ[i.val] then φ[i.val].weight else 0)
        else 0) +
      (∑ i : Fin φ.length,
        if ¬ (isTaut φ[i.val] = false ∧ (varSet φ[i.val]).card = 2) then
          ∑ x : Fin n → Bool, runProb (symmetrize A) φ π x * (if clauseSat x φ[i.val] then φ[i.val].weight else 0)
        else 0) =
      ∑ i : Fin φ.length, ∑ x : Fin n → Bool,
        runProb (symmetrize A) φ π x * (if clauseSat x φ[i.val] then φ[i.val].weight else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    split_ifs <;> ring
  linarith

/-! ### Reusable Permutation Pair & Triple Uniformity Lemmas (for Part 3 AND Part 4!) -/

lemma perm_pair_count_eq {n : Nat} {u v a b a' b' : Fin n}
    (_huv : u ≠ v) (hab : a ≠ b) (hab' : a' ≠ b') :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = a ∧ π.symm v = b)).card =
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = a' ∧ π.symm v = b')).card := by
  let s1 : Equiv.Perm (Fin n) := Equiv.swap a a'
  let s2 : Equiv.Perm (Fin n) := Equiv.swap (s1 b) b'
  let σ : Equiv.Perm (Fin n) := s2 * s1
  have hσa : σ a = a' := by
    have hs1a : s1 a = a' := Equiv.swap_apply_left a a'
    have hs1b_ne : s1 b ≠ a' := by
      intro heq; exact hab.symm (s1.injective (heq.trans hs1a.symm))
    simp only [σ, Equiv.Perm.mul_apply, hs1a, s2]
    exact Equiv.swap_apply_of_ne_of_ne hs1b_ne.symm hab'
  have hσb : σ b = b' := by
    simp only [σ, Equiv.Perm.mul_apply, s2]
    exact Equiv.swap_apply_left _ _
  refine Finset.card_bij (fun π _ => π * σ.symm) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    constructor
    · simp [Equiv.Perm.mul_def, hπ.1, hσa]
    · simp [Equiv.Perm.mul_def, hπ.2, hσb]
  · intro π₁ _ π₂ _ h; exact mul_right_cancel h
  · intro π' hπ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
    refine ⟨π' * σ, ?_, by ext x; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : σ.symm a' = a := by rw [← hσa, Equiv.symm_apply_apply]
    have h2 : σ.symm b' = b := by rw [← hσb, Equiv.symm_apply_apply]
    constructor
    · simp [Equiv.Perm.mul_def, hπ'.1, h1]
    · simp [Equiv.Perm.mul_def, hπ'.2, h2]

lemma perm_pair_prob {n : Nat} {u v a b : Fin n} (huv : u ≠ v) (hab : a ≠ b) :
    (1 / (Nat.factorial n : ℝ)) *
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = a ∧ π.symm v = b)).card : ℝ) =
      1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn2 : 2 ≤ n := by
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  let pairs : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
  have hpairs_card : pairs.card = n * (n - 1) := by
    have h1 : pairs = (Finset.univ : Finset (Fin n)).biUnion (fun x => (Finset.univ.erase x).image (fun y => (x, y))) := by
      ext ⟨x, y⟩; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · intro hxy; exact ⟨x, y, ⟨hxy.symm, trivial⟩, rfl, rfl⟩
      · rintro ⟨x', y', ⟨hne, _⟩, rfl, rfl⟩; exact hne.symm
    rw [h1, Finset.card_biUnion]
    · have hper : ∀ x : Fin n, ((Finset.univ.erase x).image (fun y => (x, y))).card = n - 1 := by
        intro x
        rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => (Prod.mk.inj h).2),
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      simp_rw [hper]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨y₁, _, rfl⟩; rcases hp2 with ⟨y₂, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  have hsum_all : ∑ p ∈ pairs,
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = p.1 ∧ π.symm v = p.2)).card : ℝ) =
      (Nat.factorial n : ℝ) := by
    have hnat : ∑ p ∈ pairs,
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = p.1 ∧ π.symm v = p.2)).card =
        Fintype.card (Equiv.Perm (Fin n)) := by
      rw [← Finset.card_univ]
      symm
      have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
        (t := pairs) (g := fun π : Equiv.Perm (Fin n) => (π.symm u, π.symm v))
      have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => (π.symm u, π.symm v) ∈ pairs) =
          Finset.univ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairs, iff_true]
        exact fun h => huv (π.symm.injective h)
      rw [hfilt] at hfib
      rw [← hfib]
      exact Finset.sum_congr rfl (fun p _ => by congr 1)
    have hcast : (∑ p ∈ pairs,
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = p.1 ∧ π.symm v = p.2)).card : ℝ)) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by exact_mod_cast hnat
    rw [hcast, card_perm_fin]
  have hconst : ∑ p ∈ pairs,
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = p.1 ∧ π.symm v = p.2)).card : ℝ) =
      ((n : ℝ) * ((n : ℝ) - 1)) *
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = a ∧ π.symm v = b)).card : ℝ) := by
    have hcongr : ∀ p ∈ pairs,
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = p.1 ∧ π.symm v = p.2)).card : ℝ) =
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = a ∧ π.symm v = b)).card : ℝ) := by
      intro p hp
      exact_mod_cast perm_pair_count_eq huv (Finset.mem_filter.mp hp).2 hab
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hpairs_card]
    have hc : ((n * (n - 1) : Nat) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hc]
  have hfact_ne : (Nat.factorial n : ℝ) ≠ 0 := ne_of_gt (factorial_pos_real n)
  have hden_ne : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := ne_of_gt (mul_pos hn_pos hn1_pos)
  rw [hconst] at hsum_all
  field_simp [hfact_ne, hden_ne]
  linarith

lemma perm_triple_count_eq {n : Nat} {u v w a b c a' b' c' : Fin n}
    (_huv : u ≠ v) (_huw : u ≠ w) (_hvw : v ≠ w)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = a ∧ π.symm v = b ∧ π.symm w = c)).card =
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = a' ∧ π.symm v = b' ∧ π.symm w = c')).card := by
  let s1 : Equiv.Perm (Fin n) := Equiv.swap a a'
  let s2 : Equiv.Perm (Fin n) := Equiv.swap (s1 b) b'
  let s3 : Equiv.Perm (Fin n) := Equiv.swap (s2 (s1 c)) c'
  let σ : Equiv.Perm (Fin n) := s3 * s2 * s1
  have hs1a : s1 a = a' := Equiv.swap_apply_left a a'
  have hs1b_ne : s1 b ≠ a' := fun h => hab.symm (s1.injective (h.trans hs1a.symm))
  have hs2a' : s2 a' = a' := Equiv.swap_apply_of_ne_of_ne hs1b_ne.symm hab'
  have hs21b : s2 (s1 b) = b' := Equiv.swap_apply_left _ _
  have hs21a : s2 (s1 a) = a' := by rw [hs1a, hs2a']
  have hs21c_ne_a' : s2 (s1 c) ≠ a' := fun h => hac.symm ((s2 * s1).injective (h.trans hs21a.symm))
  have hs21c_ne_b' : s2 (s1 c) ≠ b' := fun h => hbc.symm ((s2 * s1).injective (h.trans hs21b.symm))
  have hσa : σ a = a' := by
    simp only [σ, Equiv.Perm.mul_apply, hs21a, s3]
    exact Equiv.swap_apply_of_ne_of_ne hs21c_ne_a'.symm hac'
  have hσb : σ b = b' := by
    simp only [σ, Equiv.Perm.mul_apply, hs21b, s3]
    exact Equiv.swap_apply_of_ne_of_ne hs21c_ne_b'.symm hbc'
  have hσc : σ c = c' := by
    simp only [σ, Equiv.Perm.mul_apply, s3]
    exact Equiv.swap_apply_left _ _
  refine Finset.card_bij (fun π _ => π * σ.symm) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    refine ⟨?_, ?_, ?_⟩
    · simp [Equiv.Perm.mul_def, hπ.1, hσa]
    · simp [Equiv.Perm.mul_def, hπ.2.1, hσb]
    · simp [Equiv.Perm.mul_def, hπ.2.2, hσc]
  · intro π₁ _ π₂ _ h; exact mul_right_cancel h
  · intro π' hπ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
    refine ⟨π' * σ, ?_, by ext x; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : σ.symm a' = a := by rw [← hσa, Equiv.symm_apply_apply]
    have h2 : σ.symm b' = b := by rw [← hσb, Equiv.symm_apply_apply]
    have h3 : σ.symm c' = c := by rw [← hσc, Equiv.symm_apply_apply]
    refine ⟨?_, ?_, ?_⟩
    · simp [Equiv.Perm.mul_def, hπ'.1, h1]
    · simp [Equiv.Perm.mul_def, hπ'.2.1, h2]
    · simp [Equiv.Perm.mul_def, hπ'.2.2, h3]

lemma perm_triple_prob {n : Nat} {u v w a b c : Fin n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (1 / (Nat.factorial n : ℝ)) *
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = a ∧ π.symm v = b ∧ π.symm w = c)).card : ℝ) =
      1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  have hn3 : 3 ≤ n := by
    have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have h2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
    have h3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  let triples : Finset (Fin n × Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  have htriples_card : triples.card = n * (n - 1) * (n - 2) := by
    let pairs : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
    have hpairs_card : pairs.card = n * (n - 1) := by
      have h1 : pairs = (Finset.univ : Finset (Fin n)).biUnion (fun x => (Finset.univ.erase x).image (fun y => (x, y))) := by
        ext ⟨x, y⟩; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
        constructor
        · intro hxy; exact ⟨x, y, ⟨hxy.symm, trivial⟩, rfl, rfl⟩
        · rintro ⟨x', y', ⟨hne, _⟩, rfl, rfl⟩; exact hne.symm
      rw [h1, Finset.card_biUnion]
      · have hper : ∀ x : Fin n, ((Finset.univ.erase x).image (fun y => (x, y))).card = n - 1 := by
          intro x
          rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => (Prod.mk.inj h).2),
            Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
        simp_rw [hper]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      · intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        rcases hp1 with ⟨y₁, _, rfl⟩; rcases hp2 with ⟨y₂, _, h2⟩
        exact hne (Prod.mk.inj h2).1.symm
    have h1 : triples = pairs.biUnion (fun p => ((Finset.univ.erase p.1).erase p.2).image (fun z => (p.1, p.2, z))) := by
      ext ⟨x, y, z⟩
      simp only [triples, pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨hxy, hxz, hyz⟩
        exact ⟨(x, y), hxy, z, ⟨hyz.symm, hxz.symm, trivial⟩, rfl, rfl, rfl⟩
      · rintro ⟨⟨x', y'⟩, hxy', z', ⟨hyz', hxz', _⟩, rfl, rfl, rfl⟩
        exact ⟨hxy', hxz'.symm, hyz'.symm⟩
    rw [h1, Finset.card_biUnion]
    · have hper : ∀ p ∈ pairs, (((Finset.univ.erase p.1).erase p.2).image (fun z => (p.1, p.2, z))).card = n - 2 := by
        intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        rw [Finset.card_image_of_injective _ (fun z₁ z₂ h => (Prod.mk.inj (Prod.mk.inj h).2).2),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩),
          Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_fin]
        rfl
      rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, hpairs_card]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t ht1 ht2
      simp only [Finset.mem_image] at ht1 ht2
      rcases ht1 with ⟨z₁, _, rfl⟩; rcases ht2 with ⟨z₂, _, h2⟩
      have h1' : p₁.1 = p₂.1 := (Prod.mk.inj h2).1.symm
      have h2' : p₁.2 = p₂.2 := (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
      exact hne (Prod.ext h1' h2')
  have hsum_all : ∑ t ∈ triples,
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => π.symm u = t.1 ∧ π.symm v = t.2.1 ∧ π.symm w = t.2.2)).card : ℝ) =
      (Nat.factorial n : ℝ) := by
    have hnat : ∑ t ∈ triples,
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => π.symm u = t.1 ∧ π.symm v = t.2.1 ∧ π.symm w = t.2.2)).card =
        Fintype.card (Equiv.Perm (Fin n)) := by
      rw [← Finset.card_univ]
      symm
      have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
        (t := triples) (g := fun π : Equiv.Perm (Fin n) => (π.symm u, π.symm v, π.symm w))
      have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => (π.symm u, π.symm v, π.symm w) ∈ triples) = Finset.univ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, triples, iff_true]
        exact ⟨fun h => huv (π.symm.injective h), fun h => huw (π.symm.injective h), fun h => hvw (π.symm.injective h)⟩
      rw [hfilt] at hfib
      rw [← hfib]
      exact Finset.sum_congr rfl (fun t _ => by congr 1)
    have hcast : (∑ t ∈ triples,
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => π.symm u = t.1 ∧ π.symm v = t.2.1 ∧ π.symm w = t.2.2)).card : ℝ)) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by exact_mod_cast hnat
    rw [hcast, card_perm_fin]
  have hconst : ∑ t ∈ triples,
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => π.symm u = t.1 ∧ π.symm v = t.2.1 ∧ π.symm w = t.2.2)).card : ℝ) =
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) *
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => π.symm u = a ∧ π.symm v = b ∧ π.symm w = c)).card : ℝ) := by
    have hcongr : ∀ t ∈ triples,
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => π.symm u = t.1 ∧ π.symm v = t.2.1 ∧ π.symm w = t.2.2)).card : ℝ) =
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => π.symm u = a ∧ π.symm v = b ∧ π.symm w = c)).card : ℝ) := by
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2, h3⟩
      exact_mod_cast perm_triple_count_eq huv huw hvw h1 h2 h3 hab hac hbc
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, htriples_card]
    have hc : ((n * (n - 1) * (n - 2) : Nat) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
      norm_num
    rw [hc]
  have hfact_ne : (Nat.factorial n : ℝ) ≠ 0 := ne_of_gt (factorial_pos_real n)
  have hden_ne : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≠ 0 := ne_of_gt (mul_pos (mul_pos hn_pos hn1_pos) hn2_pos)
  rw [hconst] at hsum_all
  field_simp [hfact_ne, hden_ne]
  linarith

/-! ### Heavy Pairs and `algGreedyPar` -/

def isHeavyPair (α : ℝ) {n : Nat} (φ : WCNF n) (u v : Fin n) : Prop :=
  u ≠ v ∧ α * min (degW φ u) (degW φ v) < wNet φ u v

lemma isHeavyPair_symm (α : ℝ) {n : Nat} (φ : WCNF n) (u v : Fin n) :
    isHeavyPair α φ u v ↔ isHeavyPair α φ v u := by
  unfold isHeavyPair
  rw [wNet_symm, min_comm]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩

noncomputable def W_heavy (α : ℝ) {n : Nat} (φ : WCNF n) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, if isHeavyPair α φ u v then wNet φ u v else 0

lemma W_heavy_nonneg (α : ℝ) {n : Nat} (φ : WCNF n) : 0 ≤ W_heavy α φ := by
  unfold W_heavy
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg; intro u _
  apply Finset.sum_nonneg; intro v _
  split_ifs; exact wNet_nonneg φ u v; exact le_rfl

/-- Small-`n` bonus: if `(n : ℝ) * α ≤ 1/2`, then at least half of `W_simple` is heavy! -/
lemma small_n_heavy_ge_half {α : ℝ} (hα : 0 ≤ α) {n : Nat} (hn : (n : ℝ) * α ≤ 1 / 2) (φ : WCNF n) :
    (1 / 2 : ℝ) * W_simple φ ≤ W_heavy α φ := by
  have hlight : W_simple φ - W_heavy α φ ≤ (1 / 2 : ℝ) * W_simple φ := by
    unfold W_simple W_heavy degW
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hper : ∀ u : Fin n,
        (∑ v : Fin n, wNet φ u v) - (∑ v : Fin n, if isHeavyPair α φ u v then wNet φ u v else 0) ≤
        (1 / 2 : ℝ) * ∑ v : Fin n, wNet φ u v := by
      intro u
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ v : Fin n,
          wNet φ u v - (if isHeavyPair α φ u v then wNet φ u v else 0) ≤ α * degW φ u := by
        intro v
        by_cases hh : isHeavyPair α φ u v
        · simp only [hh, ↓reduceIte, sub_self]; exact mul_nonneg hα (degW_nonneg φ u)
        · simp only [hh, ↓reduceIte, sub_zero]
          by_cases huv : u = v
          · rw [huv, wNet_self]; exact mul_nonneg hα (degW_nonneg φ v)
          · unfold isHeavyPair at hh; push Not at hh
            have hle := hh huv
            calc wNet φ u v ≤ α * min (degW φ u) (degW φ v) := hle
              _ ≤ α * degW φ u := mul_le_mul_of_nonneg_left (min_le_left _ _) hα
      calc
        ∑ v : Fin n, (wNet φ u v - if isHeavyPair α φ u v then wNet φ u v else 0)
          ≤ ∑ _v : Fin n, (α * degW φ u) := Finset.sum_le_sum (fun v _ => hterm v)
        _ = ((n : ℝ) * α) * degW φ u := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (1 / 2 : ℝ) * degW φ u := mul_le_mul_of_nonneg_right hn (degW_nonneg φ u)
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun u _ => hper u)
    rw [← Finset.mul_sum] at hsum
    linarith
  linarith

/-- Helper: `lookup (histOf π x k) u = x u` whenever `(π.symm u).val < k ≤ n`! -/
lemma lookup_histOf_lt {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool)
    {k : Nat} (hk : k ≤ n) {u : Fin n} (hu : (π.symm u).val < k) :
    lookup (histOf π x k) u = x u := by
  unfold lookup histOf
  have hmem : (u, x u) ∈ ((List.finRange n).take k).map (fun i => (π i, x (π i))) := by
    rw [List.mem_map]
    refine ⟨π.symm u, ?_, by simp⟩
    rw [List.mem_iff_getElem]
    have hlen : ((List.finRange n).take k).length = k := by simp [Nat.min_eq_left hk]
    exact ⟨(π.symm u).val, by omega, by simp [List.getElem_take]⟩
  cases hres : (((List.finRange n).take k).map (fun i => (π i, x (π i)))).find? (fun p => p.1 == u) with
  | none =>
      have hfalse := List.find?_eq_none.mp hres (u, x u) hmem
      simp at hfalse
  | some p =>
      have hp_mem : p ∈ ((List.finRange n).take k).map (fun i => (π i, x (π i))) :=
        List.mem_of_find?_eq_some hres
      have hp_eq : (p.1 == u) = true := List.find?_some (p := fun q : Fin n × Bool => q.1 == u) hres
      have hp1 : p.1 = u := by simpa using hp_eq
      rcases List.mem_map.mp hp_mem with ⟨i, _, rfl⟩
      simp only at hp1 ⊢
      subst hp1; rfl

/-- Deterministic Model-1 Parity Greedy raw score for setting `v = b`. -/
noncomputable def greedyScore {n : Nat} (ψ : WCNF n) (h : List (Fin n × Bool)) (v : Fin n) (b : Bool) : ℝ :=
  ∑ u ∈ (h.map Prod.fst).toFinset, if (lookup h u != b) = tau ψ u v then wNet ψ u v else 0

/-- Deterministic Model-1 Parity Greedy raw algorithm. -/
noncomputable def greedyParRaw : RandOnlineAlg where
  prob _ _ v ψ h := if greedyScore ψ h v false ≤ greedyScore ψ h v true then 1 else 0
  prob_nonneg _ _ _ _ _ := by split_ifs <;> norm_num
  prob_le_one _ _ _ _ _ := by split_ifs <;> norm_num

/-- Symmetrized Model-1 Parity Greedy algorithm `algGreedyPar`. -/
noncomputable def algGreedyPar : RandOnlineAlg := symmetrize greedyParRaw

/-- For any `π`, `x` with `runProb greedyParRaw φ π x ≠ 0`, `paritySatSimple φ x` equals
`(1/2) W_simple φ + (1/2) ∑_k |scoreTrue_k - scoreFalse_k|`! -/
lemma greedyParRaw_paritySat_eq {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool)
    (hpos : runProb greedyParRaw φ π x ≠ 0) :
    paritySatSimple φ x =
      (1 / 2 : ℝ) * W_simple φ +
      (1 / 2 : ℝ) * ∑ k : Fin n,
        |greedyScore φ (histOf π x k.val) (π k) true - greedyScore φ (histOf π x k.val) (π k) false| := by
  -- At every step `k`, `x (π k)` attains `max (scoreTrue, scoreFalse)`!
  have hstep_max : ∀ k : Fin n,
      greedyScore φ (histOf π x k.val) (π k) (x (π k)) =
      (1 / 2 : ℝ) * (greedyScore φ (histOf π x k.val) (π k) true + greedyScore φ (histOf π x k.val) (π k) false) +
      (1 / 2 : ℝ) * |greedyScore φ (histOf π x k.val) (π k) true - greedyScore φ (histOf π x k.val) (π k) false| := by
    intro k
    have hsp_ne : stepProb greedyParRaw φ π k x ≠ 0 := by
      intro h0
      apply hpos; unfold runProb
      exact Finset.prod_eq_zero (Finset.mem_univ k) h0
    have hobs : ∀ b : Bool,
        greedyScore (revealed φ π k.val) (histOf π x k.val) (π k) b =
        greedyScore φ (histOf π x k.val) (π k) b := by
      intro b; unfold greedyScore
      apply Finset.sum_congr rfl; intro u _
      have hm : (π.symm u).val ≤ k.val ∨ (π.symm (π k)).val ≤ k.val := Or.inr (by simp)
      rw [tau_revealed_eq φ π hm, wNet_revealed_eq φ π hm]
    unfold stepProb greedyParRaw at hsp_ne
    dsimp only at hsp_ne
    rw [hobs false, hobs true] at hsp_ne
    set sT := greedyScore φ (histOf π x k.val) (π k) true
    set sF := greedyScore φ (histOf π x k.val) (π k) false
    by_cases hle : sF ≤ sT
    · simp only [hle, ↓reduceIte] at hsp_ne
      have hxT : x (π k) = true := by
        cases hxv : x (π k)
        · simp [hxv] at hsp_ne
        · rfl
      rw [hxT, abs_of_nonneg (by linarith)]; ring
    · push Not at hle
      simp only [not_le.mpr hle, ↓reduceIte] at hsp_ne
      have hxF : x (π k) = false := by
        cases hxv : x (π k)
        · rfl
        · simp [hxv] at hsp_ne
      rw [hxF, abs_of_neg (by linarith)]; ring
  -- Sum over `k : Fin n`!
  have hsum_sat : ∑ k : Fin n, greedyScore φ (histOf π x k.val) (π k) (x (π k)) = paritySatSimple φ x := by
    have hper : ∀ k : Fin n,
        greedyScore φ (histOf π x k.val) (π k) (x (π k)) =
        ∑ j : Fin n, if j.val < k.val then
          (if (x (π j) != x (π k)) = tau φ (π j) (π k) then wNet φ (π j) (π k) else 0)
        else 0 := by
      intro k; unfold greedyScore
      have hfin : ((histOf π x k.val).map Prod.fst).toFinset =
          (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < k.val) := by
        ext u; simp [mem_histOf_map_fst π x (le_of_lt k.isLt)]
      rw [hfin, Finset.sum_filter]
      refine Fintype.sum_equiv π.symm _ _ (fun u => ?_)
      by_cases hlt : (π.symm u).val < k.val
      · simp only [hlt, ↓reduceIte, Equiv.apply_symm_apply, lookup_histOf_lt π x (le_of_lt k.isLt) hlt]
      · simp only [hlt, ↓reduceIte]
    simp_rw [hper]
    -- Double sum over `j < k` equals `(1/2)` of full sum over `(u, v)` by symmetry!
    have hdouble : (∑ k : Fin n, ∑ j : Fin n, if j.val < k.val then
          (if (x (π j) != x (π k)) = tau φ (π j) (π k) then wNet φ (π j) (π k) else 0) else 0) +
        (∑ k : Fin n, ∑ j : Fin n, if k.val < j.val then
          (if (x (π j) != x (π k)) = tau φ (π j) (π k) then wNet φ (π j) (π k) else 0) else 0) =
        ∑ u : Fin n, ∑ v : Fin n, if (x u != x v) = tau φ u v then wNet φ u v else 0 := by
      rw [← Finset.sum_add_distrib]
      have h1 : (∑ k : Fin n, ((∑ j : Fin n, if j.val < k.val then
              (if (x (π j) != x (π k)) = tau φ (π j) (π k) then wNet φ (π j) (π k) else 0) else 0) +
            (∑ j : Fin n, if k.val < j.val then
              (if (x (π j) != x (π k)) = tau φ (π j) (π k) then wNet φ (π j) (π k) else 0) else 0))) =
          ∑ k : Fin n, ∑ j : Fin n, if (x (π j) != x (π k)) = tau φ (π j) (π k) then wNet φ (π j) (π k) else 0 := by
        apply Finset.sum_congr rfl; intro k _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        by_cases hlt : j.val < k.val
        · have hgt : ¬ k.val < j.val := by omega
          simp [hlt, hgt]
        · by_cases hgt : k.val < j.val
          · simp [hlt, hgt]
          · have heq : j = k := Fin.ext (by omega)
            subst heq; simp [wNet_self]
      rw [h1]
      rw [Finset.sum_comm]
      refine Fintype.sum_equiv π _ _ (fun j => ?_)
      refine Fintype.sum_equiv π _ _ (fun k => rfl)
    have hsym_eq : (∑ k : Fin n, ∑ j : Fin n, if k.val < j.val then
          (if (x (π j) != x (π k)) = tau φ (π j) (π k) then wNet φ (π j) (π k) else 0) else 0) =
        ∑ k : Fin n, ∑ j : Fin n, if j.val < k.val then
          (if (x (π j) != x (π k)) = tau φ (π j) (π k) then wNet φ (π j) (π k) else 0) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      rw [bne_comm', tau_symm, wNet_symm]
    unfold paritySatSimple; linarith
  have hsum_tot : ∑ k : Fin n,
      (greedyScore φ (histOf π x k.val) (π k) true + greedyScore φ (histOf π x k.val) (π k) false) =
      W_simple φ := by
    have hper : ∀ k : Fin n,
        greedyScore φ (histOf π x k.val) (π k) true + greedyScore φ (histOf π x k.val) (π k) false =
        ∑ j : Fin n, if j.val < k.val then wNet φ (π j) (π k) else 0 := by
      intro k; unfold greedyScore
      rw [← Finset.sum_add_distrib]
      have hfin : ((histOf π x k.val).map Prod.fst).toFinset =
          (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < k.val) := by
        ext u; simp [mem_histOf_map_fst π x (le_of_lt k.isLt)]
      rw [hfin, Finset.sum_filter]
      refine Fintype.sum_equiv π.symm _ _ (fun u => ?_)
      by_cases hlt : (π.symm u).val < k.val
      · simp only [hlt, ↓reduceIte, Equiv.apply_symm_apply]
        cases lookup (histOf π x k.val) u <;> cases tau φ u (π k) <;> simp
      · simp only [hlt, ↓reduceIte]
    simp_rw [hper]
    have hdouble : (∑ k : Fin n, ∑ j : Fin n, if j.val < k.val then wNet φ (π j) (π k) else 0) +
        (∑ k : Fin n, ∑ j : Fin n, if k.val < j.val then wNet φ (π j) (π k) else 0) =
        ∑ u : Fin n, degW φ u := by
      rw [← Finset.sum_add_distrib]
      have h1 : (∑ k : Fin n, ((∑ j : Fin n, if j.val < k.val then wNet φ (π j) (π k) else 0) +
            (∑ j : Fin n, if k.val < j.val then wNet φ (π j) (π k) else 0))) =
          ∑ k : Fin n, ∑ j : Fin n, wNet φ (π j) (π k) := by
        apply Finset.sum_congr rfl; intro k _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        by_cases hlt : j.val < k.val
        · have hgt : ¬ k.val < j.val := by omega
          simp [hlt, hgt]
        · by_cases hgt : k.val < j.val
          · simp [hlt, hgt]
          · have heq : j = k := Fin.ext (by omega)
            subst heq; simp [wNet_self]
      rw [h1, Finset.sum_comm]
      refine Fintype.sum_equiv π _ _ (fun j => ?_)
      unfold degW
      exact Fintype.sum_equiv π _ _ (fun k => rfl)
    have hsym_eq : (∑ k : Fin n, ∑ j : Fin n, if k.val < j.val then wNet φ (π j) (π k) else 0) =
        ∑ k : Fin n, ∑ j : Fin n, if j.val < k.val then wNet φ (π j) (π k) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      rw [wNet_symm]
    unfold W_simple; linarith
  calc
    paritySatSimple φ x
      = ∑ k : Fin n, greedyScore φ (histOf π x k.val) (π k) (x (π k)) := hsum_sat.symm
    _ = ∑ k : Fin n, ((1 / 2 : ℝ) * (greedyScore φ (histOf π x k.val) (π k) true +
            greedyScore φ (histOf π x k.val) (π k) false) +
          (1 / 2 : ℝ) * |greedyScore φ (histOf π x k.val) (π k) true -
            greedyScore φ (histOf π x k.val) (π k) false|) := Finset.sum_congr rfl (fun k _ => hstep_max k)
    _ = (1 / 2 : ℝ) * W_simple φ +
        (1 / 2 : ℝ) * ∑ k : Fin n,
          |greedyScore φ (histOf π x k.val) (π k) true - greedyScore φ (histOf π x k.val) (π k) false| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_tot]

/-- Pure combinatorics: for a heavy oriented pair `(u, v)` (`u ≠ v`, `wNet φ u v > α * degW φ v`, `0 < α ≤ 1/4`),
the probability over `π ~ Unif(S_n)` that `u` arrives before `v` AND all other earlier neighbors of `v` have
total weight `< (1/2) * wNet φ u v` is at least `α^2 / 128`! -/
lemma heavy_pair_dominance_prob {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 4)
    {n : Nat} (φ : WCNF n) {u v : Fin n} (huv : u ≠ v) (hh : α * degW φ v < wNet φ u v) :
    α ^ 2 / 128 ≤
      (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        if (π.symm u).val < (π.symm v).val ∧
           (∑ w ∈ (Finset.univ : Finset (Fin n)).filter (fun w => w ≠ u ∧ (π.symm w).val < (π.symm v).val),
             wNet φ w v) < (1 / 2 : ℝ) * wNet φ u v
        then (1 : ℝ) else 0 := by
  have hw_pos : 0 < wNet φ u v := lt_of_le_of_lt (mul_nonneg (le_of_lt hα0) (degW_nonneg φ v)) hh
  have hn2 : 2 ≤ n := by
    have : u.val ≠ v.val := fun h => huv (Fin.ext h); omega
  by_cases hn_eq2 : n = 2
  · -- When `n = 2`, there are NO vertices `w ∉ {u, v}`, so the other-neighbor sum is `0`!
    have hsum0 : ∀ π : Equiv.Perm (Fin n),
        (∑ w ∈ (Finset.univ : Finset (Fin n)).filter (fun w => w ≠ u ∧ (π.symm w).val < (π.symm v).val),
          wNet φ w v) = 0 := by
      intro π
      apply Finset.sum_eq_zero; intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hwv : w ≠ v := fun h => by rw [h] at hw; exact lt_irrefl _ hw.2
      have h3 : u.val ≠ v.val ∧ w.val ≠ u.val ∧ w.val ≠ v.val :=
        ⟨fun h => huv (Fin.ext h), fun h => hw.1 (Fin.ext h), fun h => hwv (Fin.ext h)⟩
      omega
    have hprob : (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        (if (π.symm u).val < (π.symm v).val ∧
            (∑ w ∈ (Finset.univ : Finset (Fin n)).filter (fun w => w ≠ u ∧ (π.symm w).val < (π.symm v).val),
              wNet φ w v) < (1 / 2 : ℝ) * wNet φ u v then (1 : ℝ) else 0) = 1 / 2 := by
      have hcongr : ∀ π : Equiv.Perm (Fin n),
          (if (π.symm u).val < (π.symm v).val ∧
              (∑ w ∈ (Finset.univ : Finset (Fin n)).filter (fun w => w ≠ u ∧ (π.symm w).val < (π.symm v).val),
                wNet φ w v) < (1 / 2 : ℝ) * wNet φ u v then (1 : ℝ) else 0) =
          if π.symm u = ⟨0, by omega⟩ ∧ π.symm v = ⟨1, by omega⟩ then (1 : ℝ) else 0 := by
        intro π
        rw [hsum0 π]
        have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) * wNet φ u v := by linarith
        have hiff : (π.symm u).val < (π.symm v).val ↔
            π.symm u = ⟨0, by omega⟩ ∧ π.symm v = ⟨1, by omega⟩ := by
          constructor
          · intro hlt
            have h1 : (π.symm u).val = 0 := by omega
            have h2 : (π.symm v).val = 1 := by omega
            exact ⟨Fin.ext h1, Fin.ext h2⟩
          · rintro ⟨h1, h2⟩; rw [h1, h2]; norm_num
        simp only [hpos2, and_true, hiff]
      simp_rw [hcongr]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hp := perm_pair_prob huv (a := (⟨0, by omega⟩ : Fin n)) (b := (⟨1, by omega⟩ : Fin n)) (by intro h; simp [Fin.ext_iff] at h)
      rw [hp, hn_eq2]; norm_num
    rw [hprob]; nlinarith
  · -- Case `n ≥ 3`: use window `m = max 1 (Nat.floor (α * n / 4))` + Markov!
    have hn3 : 3 ≤ n := by omega
    set m : Nat := max 1 (Nat.floor (α * (n : ℝ) / 4))
    have hm1 : 1 ≤ m := le_max_left _ _
    have hmn : m < n := by
      have hfl : Nat.floor (α * (n : ℝ) / 4) < n := by
        have h1 : α * (n : ℝ) / 4 < (n : ℝ) := by
          have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          nlinarith
        exact (Nat.floor_lt (by positivity)).mpr h1
      exact max_lt (by omega) hfl
    -- Window event `E π := (π.symm u).val < (π.symm v).val ∧ (π.symm v).val ≤ m`!
    let E : Equiv.Perm (Fin n) → Prop := fun π => (π.symm u).val < (π.symm v).val ∧ (π.symm v).val ≤ m
    let S_other : Equiv.Perm (Fin n) → ℝ := fun π =>
      ∑ w ∈ (Finset.univ : Finset (Fin n)).filter (fun w => w ≠ u ∧ (π.symm w).val < (π.symm v).val), wNet φ w v
    set PrE := (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), if E π then (1 : ℝ) else 0
    -- Step 1: Exact value `PrE = m * (m + 1) / (2 * n * (n - 1)) ≥ α^2 / 64`!
    let goodPairs : Finset (Fin n × Fin n) :=
      (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val < p.2.val ∧ p.2.val ≤ m)
    have hgoodPairs_card : (goodPairs.card : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      have hsum_range : ∀ k : Nat, 2 * ∑ j ∈ Finset.range (k + 1), j = k * (k + 1) := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have hnat : 2 * goodPairs.card = m * (m + 1) := by
        have hbi : goodPairs =
            ((Finset.univ : Finset (Fin n)).filter (fun b => b.val ≤ m)).biUnion
              (fun b => ((Finset.univ : Finset (Fin n)).filter (fun a => a.val < b.val)).image (fun a => (a, b))) := by
          ext ⟨a, b⟩
          simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨hab, hbm⟩; exact ⟨b, hbm, a, hab, rfl, rfl⟩
          · rintro ⟨b', hb'm, a', ha'b', rfl, rfl⟩; exact ⟨ha'b', hb'm⟩
        rw [hbi, Finset.card_biUnion]
        · have hper : ∀ b ∈ (Finset.univ : Finset (Fin n)).filter (fun b => b.val ≤ m),
              (((Finset.univ : Finset (Fin n)).filter (fun a => a.val < b.val)).image (fun a => (a, b))).card = b.val := by
            intro b _
            rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => (Prod.mk.inj h).1)]
            have hbij : ((Finset.univ : Finset (Fin n)).filter (fun a => a.val < b.val)).card =
                (Finset.range b.val).card :=
              Finset.card_bij (fun a _ => a.val)
                (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
                (fun a₁ _ a₂ _ h => Fin.ext h)
                (fun j hj => ⟨⟨j, lt_trans (Finset.mem_range.mp hj) b.isLt⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
            rw [hbij, Finset.card_range]
          rw [Finset.sum_congr rfl hper]
          have hsum_eq : ∑ b ∈ (Finset.univ : Finset (Fin n)).filter (fun b => b.val ≤ m), b.val =
              ∑ j ∈ Finset.range (m + 1), j := by
            refine Finset.sum_bij (fun b _ => b.val) ?_ ?_ ?_ ?_
            · intro b hb; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hb).2)
            · intro b₁ _ b₂ _ h; exact Fin.ext h
            · intro j hj
              have hjlt : j < m + 1 := Finset.mem_range.mp hj
              exact ⟨⟨j, by omega⟩, by simp; omega, rfl⟩
            · intro _ _; rfl
          rw [hsum_eq, hsum_range]
        · intro b₁ _ b₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [Finset.mem_image] at hp1 hp2
          rcases hp1 with ⟨a₁, _, rfl⟩; rcases hp2 with ⟨a₂, _, h2⟩
          exact hne (Prod.mk.inj h2).2.symm
      have hr : (2 : ℝ) * (goodPairs.card : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hnat
      linarith
    have hPrE_eq : PrE = (goodPairs.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      have hfilt_eq : ∑ π : Equiv.Perm (Fin n), (if E π then (1 : ℝ) else 0) =
          ∑ p ∈ goodPairs,
            (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = p.1 ∧ π.symm v = p.2)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hnat : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => E π)).card =
            ∑ p ∈ goodPairs,
              ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = p.1 ∧ π.symm v = p.2)).card := by
          have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
            (t := goodPairs) (g := fun π : Equiv.Perm (Fin n) => (π.symm u, π.symm v))
          have heq1 : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => E π) =
              (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => (π.symm u, π.symm v) ∈ goodPairs) := by
            ext π; simp [E, goodPairs]
          rw [heq1, ← hfib]
          exact Finset.sum_congr rfl (fun p _ => by congr 1)
        exact_mod_cast hnat
      unfold PrE
      rw [hfilt_eq, Finset.mul_sum]
      have hterm : ∀ p ∈ goodPairs,
          (1 / (Nat.factorial n : ℝ)) *
            (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π.symm u = p.1 ∧ π.symm v = p.2)).card : ℝ) =
          1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        intro p hp
        have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2.1
        have hne : p.1 ≠ p.2 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        exact perm_pair_prob huv hne
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
    have hPrE_ge : α ^ 2 / 64 ≤ PrE := by
      rw [hPrE_eq, hgoodPairs_card]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm1_gt : α * (n : ℝ) / 4 < (m : ℝ) + 1 := by
        have hfl : α * (n : ℝ) / 4 < (Nat.floor (α * (n : ℝ) / 4) : ℝ) + 1 := Nat.lt_floor_add_one _
        have hle : (Nat.floor (α * (n : ℝ) / 4) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 _
        linarith
      have hm_prod : ((m : ℝ) + 1) ^ 2 / 2 ≤ (m : ℝ) * ((m : ℝ) + 1) := by nlinarith
      have hnum : (α * (n : ℝ) / 4) ^ 2 / 4 ≤ (m : ℝ) * ((m : ℝ) + 1) / 2 := by
        have hsq : (α * (n : ℝ) / 4) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (le_of_lt hm1_gt) 2
        linarith
      have hden_le : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn_pos hn1_pos
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 64) hden_pos]
      nlinarith
    -- Step 2: For any `w ∉ {u, v}`, `Pr[E ∧ π.symm w < π.symm v] ≤ ((m - 1) / (n - 2)) * PrE ≤ (α / 4) * PrE`!
    have hper_w : ∀ w : Fin n, w ≠ u → w ≠ v →
        (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          (if E π ∧ (π.symm w).val < (π.symm v).val then (1 : ℝ) else 0) ≤
        (α / 4 : ℝ) * PrE := by
      intro w hwu hwv
      let goodTriples : Finset (Fin n × Fin n × Fin n) :=
        (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
          (fun t => t.1.val < t.2.1.val ∧ t.2.1.val ≤ m ∧ t.2.2.val < t.2.1.val ∧ t.2.2 ≠ t.1)
      have hgt_card : (goodTriples.card : ℝ) ≤ ((m : ℝ) - 1) * (goodPairs.card : ℝ) := by
        have hnat : goodTriples.card ≤ (m - 1) * goodPairs.card := by
          have hbi : goodTriples = goodPairs.biUnion (fun p =>
              ((Finset.univ : Finset (Fin n)).filter (fun c => c.val < p.2.val ∧ c ≠ p.1)).image (fun c => (p.1, p.2, c))) := by
            ext ⟨a, b, c⟩
            simp only [goodTriples, goodPairs, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
            constructor
            · rintro ⟨hab, hbm, hcb, hca⟩; exact ⟨(a, b), ⟨hab, hbm⟩, c, ⟨hcb, hca⟩, rfl, rfl, rfl⟩
            · rintro ⟨⟨a', b'⟩, ⟨hab', hbm'⟩, c', ⟨hcb', hca'⟩, rfl, rfl, rfl⟩; exact ⟨hab', hbm', hcb', hca'⟩
          rw [hbi, Finset.card_biUnion]
          · have hper : ∀ p ∈ goodPairs,
                (((Finset.univ : Finset (Fin n)).filter (fun c => c.val < p.2.val ∧ c ≠ p.1)).image
                  (fun c => (p.1, p.2, c))).card ≤ m - 1 := by
              intro p hp
              rcases (Finset.mem_filter.mp hp).2 with ⟨hab, hbm⟩
              rw [Finset.card_image_of_injective _ (fun c₁ c₂ h => (Prod.mk.inj (Prod.mk.inj h).2).2)]
              have hfilt_eq : (Finset.univ : Finset (Fin n)).filter (fun c => c.val < p.2.val ∧ c ≠ p.1) =
                  ((Finset.univ : Finset (Fin n)).filter (fun c => c.val < p.2.val)).erase p.1 := by
                ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
              have hp1_mem : p.1 ∈ (Finset.univ : Finset (Fin n)).filter (fun c => c.val < p.2.val) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
              have hlt_card : ((Finset.univ : Finset (Fin n)).filter (fun c => c.val < p.2.val)).card = p.2.val := by
                have hbij : ((Finset.univ : Finset (Fin n)).filter (fun c => c.val < p.2.val)).card =
                    (Finset.range p.2.val).card :=
                  Finset.card_bij (fun c _ => c.val)
                    (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
                    (fun c₁ _ c₂ _ h => Fin.ext h)
                    (fun j hj => ⟨⟨j, lt_trans (Finset.mem_range.mp hj) p.2.isLt⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
                rw [hbij, Finset.card_range]
              rw [hfilt_eq, Finset.card_erase_of_mem hp1_mem, hlt_card]; omega
            calc
              ∑ p ∈ goodPairs, _ ≤ ∑ _p ∈ goodPairs, (m - 1) := Finset.sum_le_sum hper
              _ = (m - 1) * goodPairs.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          · intro p₁ _ p₂ _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t ht1 ht2
            simp only [Finset.mem_image] at ht1 ht2
            rcases ht1 with ⟨c₁, _, rfl⟩; rcases ht2 with ⟨c₂, _, h2⟩
            exact hne (Prod.ext (Prod.mk.inj h2).1.symm (Prod.mk.inj (Prod.mk.inj h2).2).1.symm)
        have hcast : (goodTriples.card : ℝ) ≤ ((m - 1 : Nat) : ℝ) * (goodPairs.card : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_sub hm1, Nat.cast_one] at hcast
      have hprob_eq :
          (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
            (if E π ∧ (π.symm w).val < (π.symm v).val then (1 : ℝ) else 0) =
          (goodTriples.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
        have hfilt_eq : ∑ π : Equiv.Perm (Fin n), (if E π ∧ (π.symm w).val < (π.symm v).val then (1 : ℝ) else 0) =
            ∑ t ∈ goodTriples,
              (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
                (fun π => π.symm u = t.1 ∧ π.symm v = t.2.1 ∧ π.symm w = t.2.2)).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hnat : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              (fun π => E π ∧ (π.symm w).val < (π.symm v).val)).card =
              ∑ t ∈ goodTriples,
                ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
                  (fun π => π.symm u = t.1 ∧ π.symm v = t.2.1 ∧ π.symm w = t.2.2)).card := by
            have hfib := Finset.sum_card_fiberwise_eq_card_filter
              (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (t := goodTriples)
              (g := fun π : Equiv.Perm (Fin n) => (π.symm u, π.symm v, π.symm w))
            have heq1 : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => E π ∧ (π.symm w).val < (π.symm v).val) =
                (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => (π.symm u, π.symm v, π.symm w) ∈ goodTriples) := by
              ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, E, goodTriples]
              constructor
              · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3, fun heq => hwu (π.symm.injective heq)⟩
              · rintro ⟨h1, h2, h3, _⟩; exact ⟨⟨h1, h2⟩, h3⟩
            rw [heq1, ← hfib]
            exact Finset.sum_congr rfl (fun t _ => by congr 1)
          exact_mod_cast hnat
        rw [hfilt_eq, Finset.mul_sum]
        have hterm : ∀ t ∈ goodTriples,
            (1 / (Nat.factorial n : ℝ)) *
              (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
                (fun π => π.symm u = t.1 ∧ π.symm v = t.2.1 ∧ π.symm w = t.2.2)).card : ℝ) =
            1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
          intro t ht
          rcases (Finset.mem_filter.mp ht).2 with ⟨h1, _, h3, h4⟩
          have hab : t.1 ≠ t.2.1 := fun h => by rw [h] at h1; exact lt_irrefl _ h1
          have hac : t.1 ≠ t.2.2 := h4.symm
          have hbc : t.2.1 ≠ t.2.2 := fun h => by rw [h] at h3; exact lt_irrefl _ h3
          exact perm_triple_prob huv hwu.symm hwv.symm hab hac hbc
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
      have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
      have hratio : ((m : ℝ) - 1) / ((n : ℝ) - 2) ≤ α / 4 := by
        rw [div_le_iff₀ hn2_pos]
        by_cases hm_eq1 : m = 1
        · rw [hm_eq1]; norm_num; nlinarith
        · have hm_fl : m = Nat.floor (α * (n : ℝ) / 4) := by
            unfold m at hm_eq1 ⊢
            by_cases h : 1 ≤ Nat.floor (α * (n : ℝ) / 4)
            · exact max_eq_right h
            · exfalso; apply hm_eq1; exact max_eq_left (by omega)
          have hm_le : (m : ℝ) ≤ α * (n : ℝ) / 4 := by
            rw [hm_fl]; exact Nat.floor_le (by positivity)
          nlinarith
      rw [hprob_eq, hPrE_eq]
      have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := mul_pos (mul_pos hn_pos hn1_pos) hn2_pos
      calc
        (goodTriples.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))
          ≤ (((m : ℝ) - 1) * (goodPairs.card : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) :=
            div_le_div_of_nonneg_right hgt_card (le_of_lt hden_pos)
        _ = (((m : ℝ) - 1) / ((n : ℝ) - 2)) * ((goodPairs.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
            field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos, ne_of_gt hn2_pos]
        _ ≤ (α / 4 : ℝ) * ((goodPairs.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_right hratio (div_nonneg (Nat.cast_nonneg _) (le_of_lt (mul_pos hn_pos hn1_pos)))
    -- Step 3: `E[1[E] * S_other] ≤ (α / 4) * PrE * degW φ v ≤ (1 / 4) * PrE * wNet φ u v`!
    have hE_S : (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), (if E π then S_other π else 0) ≤
        (1 / 4 : ℝ) * PrE * wNet φ u v := by
      have hswap : (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), (if E π then S_other π else 0) =
          ∑ w : Fin n, wNet φ w v * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
            if E π ∧ w ≠ u ∧ (π.symm w).val < (π.symm v).val then (1 : ℝ) else 0) := by
        have hper : ∀ π : Equiv.Perm (Fin n),
            (if E π then S_other π else 0) =
            ∑ w : Fin n, wNet φ w v * (if E π ∧ w ≠ u ∧ (π.symm w).val < (π.symm v).val then (1 : ℝ) else 0) := by
          intro π; unfold S_other
          by_cases hE : E π
          · simp only [hE, ↓reduceIte, true_and]
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro w _; split_ifs <;> ring
          · simp only [hE, ↓reduceIte, false_and, mul_zero, Finset.sum_const_zero]
        simp_rw [hper]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _
        rw [← Finset.mul_sum]; ring
      rw [hswap]
      have hsum_le : ∑ w : Fin n, wNet φ w v * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
            if E π ∧ w ≠ u ∧ (π.symm w).val < (π.symm v).val then (1 : ℝ) else 0) ≤
          ∑ w : Fin n, wNet φ w v * ((α / 4 : ℝ) * PrE) := by
        apply Finset.sum_le_sum; intro w _
        apply mul_le_mul_of_nonneg_left _ (wNet_nonneg φ w v)
        by_cases hwu : w = u
        · subst hwu
          have h0 : ∑ π : Equiv.Perm (Fin n),
              (if E π ∧ w ≠ w ∧ (π.symm w).val < (π.symm v).val then (1 : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro π _; simp
          rw [h0, mul_zero]; positivity
        · by_cases hwv : w = v
          · subst hwv
            have h0 : ∑ π : Equiv.Perm (Fin n),
                (if E π ∧ w ≠ u ∧ (π.symm w).val < (π.symm w).val then (1 : ℝ) else 0) = 0 := by
              apply Finset.sum_eq_zero; intro π _; simp
            rw [h0, mul_zero]; positivity
          · have hcongr : ∀ π : Equiv.Perm (Fin n),
                (if E π ∧ w ≠ u ∧ (π.symm w).val < (π.symm v).val then (1 : ℝ) else 0) =
                if E π ∧ (π.symm w).val < (π.symm v).val then (1 : ℝ) else 0 := by
              intro π; simp [hwu]
            simp_rw [hcongr]
            exact hper_w w hwu hwv
      have hdeg_eq : ∑ w : Fin n, wNet φ w v = degW φ v := by
        unfold degW; apply Finset.sum_congr rfl; intro w _; exact wNet_symm φ w v
      rw [← Finset.sum_mul, hdeg_eq] at hsum_le
      have hPrE0 : 0 ≤ PrE := by linarith [sq_nonneg α]
      nlinarith
    -- Step 4: 2-line Markov inequality!
    have hmarkov : ∀ π : Equiv.Perm (Fin n),
        (if E π then (1 : ℝ) else 0) - (2 / wNet φ u v) * (if E π then S_other π else 0) ≤
        if (π.symm u).val < (π.symm v).val ∧ S_other π < (1 / 2 : ℝ) * wNet φ u v then (1 : ℝ) else 0 := by
      intro π
      have hS0 : 0 ≤ S_other π := Finset.sum_nonneg (fun w _ => wNet_nonneg φ w v)
      by_cases hE : E π
      · simp only [hE, ↓reduceIte]
        by_cases hlt : S_other π < (1 / 2 : ℝ) * wNet φ u v
        · have hok : (π.symm u).val < (π.symm v).val ∧ S_other π < (1 / 2 : ℝ) * wNet φ u v := ⟨hE.1, hlt⟩
          have hif : (if (π.symm u).val < (π.symm v).val ∧ S_other π < (1 / 2 : ℝ) * wNet φ u v then (1 : ℝ) else 0) = 1 := by
            split_ifs; rfl
          rw [hif]
          have hnn : 0 ≤ (2 / wNet φ u v) * S_other π := mul_nonneg (div_nonneg (by norm_num) (le_of_lt hw_pos)) hS0
          linarith
        · push Not at hlt
          have hge1 : 1 ≤ (2 / wNet φ u v) * S_other π := by
            rw [div_mul_eq_mul_div, one_le_div hw_pos]; linarith
          split_ifs <;> linarith
      · simp only [hE, ↓reduceIte, mul_zero, sub_self]; split_ifs <;> norm_num
    have hsum_m := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun π _ => hmarkov π)
    have havg_m := mul_le_mul_of_nonneg_left hsum_m (div_nonneg zero_le_one (le_of_lt (factorial_pos_real n)))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub] at havg_m
    have hlhs_eq : (1 / (Nat.factorial n : ℝ)) * (∑ π : Equiv.Perm (Fin n), if E π then (1 : ℝ) else 0) -
        (1 / (Nat.factorial n : ℝ)) * ((2 / wNet φ u v) * ∑ π : Equiv.Perm (Fin n), if E π then S_other π else 0) =
        PrE - (2 / wNet φ u v) * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), if E π then S_other π else 0) := by
      unfold PrE; ring
    rw [hlhs_eq] at havg_m
    have hbound : (1 / 2 : ℝ) * PrE ≤
        PrE - (2 / wNet φ u v) * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), if E π then S_other π else 0) := by
      have hmul := mul_le_mul_of_nonneg_left hE_S (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hw_pos))
      have hsimp : (2 / wNet φ u v) * ((1 / 4 : ℝ) * PrE * wNet φ u v) = (1 / 2 : ℝ) * PrE := by
        field_simp [ne_of_gt hw_pos]; ring
      linarith
    linarith

/-- **MASTER PART 3 THEOREM (`algGreedyPar_rom_gain`)**:
For any `0 < α ≤ 1/4`, `n`, `φ : WCNF n`, `σ : Fin n → Bool`:
`(3/4) * W_2_all + (α^2 / 1024) * W_heavy α + (1/2) * (W_T + W_1 + W_3P + W_3N) ≤ romExpected algGreedyPar n φ`. -/
theorem algGreedyPar_rom_gain {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 4)
    {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) :
    (3 / 4 : ℝ) * W_2_all φ + (α ^ 2 / 1024 : ℝ) * W_heavy α φ +
      (1 / 2 : ℝ) * (weightTaut φ + catWeight φ (isCat1 σ) + catWeight φ (isCat3Pos σ) + catWeight φ (isCat3Neg σ)) ≤
    romExpected algGreedyPar n φ := by
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := factorial_pos_real n
  -- Orient each heavy unordered pair `{u, v}` toward the smaller-degree endpoint `v`!
  let isOriHeavy : Fin n → Fin n → Prop := fun u v =>
    isHeavyPair α φ u v ∧ (degW φ v < degW φ u ∨ (degW φ v = degW φ u ∧ u.val < v.val))
  have hori_sum : ∑ v : Fin n, ∑ u : Fin n, (if isOriHeavy u v then wNet φ u v else 0) = W_heavy α φ := by
    have hdouble : (∑ v : Fin n, ∑ u : Fin n, if isOriHeavy u v then wNet φ u v else 0) +
        (∑ v : Fin n, ∑ u : Fin n, if isOriHeavy v u then wNet φ u v else 0) =
        ∑ v : Fin n, ∑ u : Fin n, if isHeavyPair α φ u v then wNet φ u v else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro v _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      by_cases hh : isHeavyPair α φ u v
      · have hh' : isHeavyPair α φ v u := (isHeavyPair_symm α φ u v).mp hh
        have hne : u.val ≠ v.val := fun h => hh.1 (Fin.ext h)
        by_cases h1 : degW φ v < degW φ u ∨ (degW φ v = degW φ u ∧ u.val < v.val)
        · have h2 : ¬ (degW φ u < degW φ v ∨ (degW φ u = degW φ v ∧ v.val < u.val)) := by
            rcases h1 with hlt | ⟨heq, hlt⟩
            · rintro (h | ⟨h, _⟩) <;> linarith
            · rintro (h | ⟨_, h⟩); linarith; omega
          have ho1 : isOriHeavy u v := ⟨hh, h1⟩
          have ho2 : ¬ isOriHeavy v u := fun h => h2 h.2
          simp only [ho1, ho2, hh, ↓reduceIte, add_zero]
        · have h2 : degW φ u < degW φ v ∨ (degW φ u = degW φ v ∧ v.val < u.val) := by
            by_cases hlt : degW φ u < degW φ v
            · exact Or.inl hlt
            · by_cases hgt : degW φ v < degW φ u
              · exfalso; exact h1 (Or.inl hgt)
              · have heq : degW φ u = degW φ v := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
                right; refine ⟨heq, ?_⟩
                by_contra hge; exact h1 (Or.inr ⟨heq.symm, by omega⟩)
          have ho1 : ¬ isOriHeavy u v := fun h => h1 h.2
          have ho2 : isOriHeavy v u := ⟨hh', h2⟩
          simp only [ho1, ho2, hh, ↓reduceIte, zero_add]
      · have hh' : ¬ isHeavyPair α φ v u := fun h => hh ((isHeavyPair_symm α φ u v).mpr h)
        simp [isOriHeavy, hh, hh']
    have hsym : (∑ v : Fin n, ∑ u : Fin n, if isOriHeavy v u then wNet φ u v else 0) =
        ∑ v : Fin n, ∑ u : Fin n, if isOriHeavy u v then wNet φ u v else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      rw [wNet_symm]
    have hW : W_heavy α φ = (1 / 2 : ℝ) * ∑ v : Fin n, ∑ u : Fin n, if isHeavyPair α φ u v then wNet φ u v else 0 := by
      unfold W_heavy; rw [Finset.sum_comm]
    rw [hW]; linarith
  -- Step 1: For EVERY `π` and EVERY `x` with `runProb greedyParRaw φ π x ≠ 0`, lower bound `|sT - sF|` by dominating heavy neighbors!
  let domInd : Equiv.Perm (Fin n) → Fin n → Fin n → Prop := fun π u v =>
    isOriHeavy u v ∧ (π.symm u).val < (π.symm v).val ∧
      (∑ w ∈ (Finset.univ : Finset (Fin n)).filter (fun w => w ≠ u ∧ (π.symm w).val < (π.symm v).val),
        wNet φ w v) < (1 / 2 : ℝ) * wNet φ u v
  have hpointwise : ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → Bool),
      runProb greedyParRaw φ π x ≠ 0 →
      (1 / 2 : ℝ) * W_simple φ +
        (1 / 4 : ℝ) * ∑ v : Fin n, ∑ u : Fin n, (if domInd π u v then wNet φ u v else 0) ≤
      paritySatSimple φ x := by
    intro π x hpos
    rw [greedyParRaw_paritySat_eq φ π x hpos]
    have hsum_ge : (1 / 2 : ℝ) * ∑ v : Fin n, ∑ u : Fin n, (if domInd π u v then wNet φ u v else 0) ≤
        ∑ k : Fin n, |greedyScore φ (histOf π x k.val) (π k) true - greedyScore φ (histOf π x k.val) (π k) false| := by
      -- Reindex `k : Fin n` to `v = π k`!
      have hre : ∑ k : Fin n, |greedyScore φ (histOf π x k.val) (π k) true - greedyScore φ (histOf π x k.val) (π k) false| =
          ∑ v : Fin n, |greedyScore φ (histOf π x (π.symm v).val) v true - greedyScore φ (histOf π x (π.symm v).val) v false| := by
        refine Fintype.sum_equiv π _ _ (fun k => ?_)
        simp
      rw [hre, Finset.mul_sum]
      apply Finset.sum_le_sum; intro v _
      by_cases hex : ∃ u : Fin n, domInd π u v
      · rcases hex with ⟨u0, hu0⟩
        -- Uniqueness: NO OTHER `u ≠ u0` can satisfy `domInd π u v`!
        have huniq : ∀ u : Fin n, u ≠ u0 → ¬ domInd π u v := by
          intro u hne hu
          have hu_in : u ∈ (Finset.univ : Finset (Fin n)).filter (fun w => w ≠ u0 ∧ (π.symm w).val < (π.symm v).val) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hu.2.1⟩
          have hu0_in : u0 ∈ (Finset.univ : Finset (Fin n)).filter (fun w => w ≠ u ∧ (π.symm w).val < (π.symm v).val) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, hu0.2.1⟩
          have h1 : wNet φ u v ≤ ∑ w ∈ (Finset.univ : Finset (Fin n)).filter (fun w => w ≠ u0 ∧ (π.symm w).val < (π.symm v).val),
              wNet φ w v := Finset.single_le_sum (fun w _ => wNet_nonneg φ w v) hu_in
          have h2 : wNet φ u0 v ≤ ∑ w ∈ (Finset.univ : Finset (Fin n)).filter (fun w => w ≠ u ∧ (π.symm w).val < (π.symm v).val),
              wNet φ w v := Finset.single_le_sum (fun w _ => wNet_nonneg φ w v) hu0_in
          linarith [hu0.2.2, hu.2.2, wNet_nonneg φ u v, wNet_nonneg φ u0 v]
        have hsum_u : ∑ u : Fin n, (if domInd π u v then wNet φ u v else 0) = wNet φ u0 v := by
          rw [Finset.sum_eq_single u0]
          · simp only [hu0, ↓reduceIte]
          · intro u _ hne; simp only [huniq u hne, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ u0) h
        rw [hsum_u]
        -- Triangle inequality: `|sT - sF| ≥ wNet u0 v - ∑_{w ≠ u0, early} wNet w v ≥ (1/2) * wNet u0 v`!
        set E_v := ((histOf π x (π.symm v).val).map Prod.fst).toFinset
        have hEv_eq : E_v = (Finset.univ : Finset (Fin n)).filter (fun w => (π.symm w).val < (π.symm v).val) := by
          ext w; simp [E_v, mem_histOf_map_fst π x (le_of_lt (π.symm v).isLt)]
        have hu0_Ev : u0 ∈ E_v := by rw [hEv_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0.2.1⟩
        have hdiff_eq :
            greedyScore φ (histOf π x (π.symm v).val) v true - greedyScore φ (histOf π x (π.symm v).val) v false =
            ∑ w ∈ E_v, (if (lookup (histOf π x (π.symm v).val) w != true) = tau φ w v then wNet φ w v else -wNet φ w v) := by
          unfold greedyScore
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro w _
          cases lookup (histOf π x (π.symm v).val) w <;> cases tau φ w v <;> simp
        rw [hdiff_eq, ← Finset.add_sum_erase E_v _ hu0_Ev]
        set a := if (lookup (histOf π x (π.symm v).val) u0 != true) = tau φ u0 v then wNet φ u0 v else -wNet φ u0 v
        set b := ∑ w ∈ E_v.erase u0,
            if (lookup (histOf π x (π.symm v).val) w != true) = tau φ w v then wNet φ w v else -wNet φ w v
        have ha_abs : |a| = wNet φ u0 v := by
          unfold a; split_ifs
          · exact abs_of_nonneg (wNet_nonneg φ u0 v)
          · rw [abs_neg]; exact abs_of_nonneg (wNet_nonneg φ u0 v)
        have hb_abs : |b| ≤ ∑ w ∈ (Finset.univ : Finset (Fin n)).filter (fun w => w ≠ u0 ∧ (π.symm w).val < (π.symm v).val),
            wNet φ w v := by
          have her_eq : E_v.erase u0 =
              (Finset.univ : Finset (Fin n)).filter (fun w => w ≠ u0 ∧ (π.symm w).val < (π.symm v).val) := by
            ext w; rw [Finset.mem_erase, hEv_eq]; simp
          rw [← her_eq]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun w _ => ?_))
          split_ifs
          · rw [abs_of_nonneg (wNet_nonneg φ w v)]
          · rw [abs_neg, abs_of_nonneg (wNet_nonneg φ w v)]
        have htri : |a| - |b| ≤ |a + b| := by
          have h := abs_sub_abs_le_abs_sub a (-b)
          rw [sub_neg_eq_add, abs_neg] at h
          exact h
        linarith [hu0.2.2]
      · push Not at hex
        have hsum0 : ∑ u : Fin n, (if domInd π u v then wNet φ u v else 0) = 0 := by
          apply Finset.sum_eq_zero; intro u _; simp [hex u]
        rw [hsum0, mul_zero]
        exact abs_nonneg _
    linarith
  -- Step 2: Average over `x ~ runProb greedyParRaw` and `π ~ Unif(S_n)`!
  have hper_π : ∀ π : Equiv.Perm (Fin n),
      (3 / 4 : ℝ) * W_2_all φ +
        (1 / 8 : ℝ) * ∑ v : Fin n, ∑ u : Fin n, (if domInd π u v then wNet φ u v else 0) +
        (1 / 2 : ℝ) * (weightTaut φ + catWeight φ (isCat1 σ) + catWeight φ (isCat3Pos σ) + catWeight φ (isCat3Neg σ)) ≤
      expectedFrom algGreedyPar φ π n 0 [] := by
    intro π
    have hdec := expected_symmetrize_decomp greedyParRaw φ σ π
    have hexp_ge :
        (1 / 2 : ℝ) * W_simple φ +
          (1 / 4 : ℝ) * ∑ v : Fin n, ∑ u : Fin n, (if domInd π u v then wNet φ u v else 0) ≤
        ∑ x : Fin n → Bool, runProb greedyParRaw φ π x * paritySatSimple φ x := by
      have h1 :
          (1 / 2 : ℝ) * W_simple φ +
            (1 / 4 : ℝ) * ∑ v : Fin n, ∑ u : Fin n, (if domInd π u v then wNet φ u v else 0) =
          ∑ x : Fin n → Bool, runProb greedyParRaw φ π x *
            ((1 / 2 : ℝ) * W_simple φ +
              (1 / 4 : ℝ) * ∑ v : Fin n, ∑ u : Fin n, (if domInd π u v then wNet φ u v else 0)) := by
        rw [← Finset.sum_mul, sum_runProb_eq_one greedyParRaw φ π, one_mul]
      rw [h1]
      apply Finset.sum_le_sum; intro x _
      by_cases h0 : runProb greedyParRaw φ π x = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (hpointwise π x h0) (runProb_nonneg _ _ _ _)
    unfold algGreedyPar; linarith
  -- Step 3: Average `hper_π` over `π` and plug in `heavy_pair_dominance_prob`!
  have hsum_π := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun π _ => hper_π π)
  have havg_π := mul_le_mul_of_nonneg_left hsum_π (div_nonneg zero_le_one (le_of_lt hfact_pos))
  have hdom_avg :
      (α ^ 2 / 128 : ℝ) * W_heavy α φ ≤
      (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        ∑ v : Fin n, ∑ u : Fin n, (if domInd π u v then wNet φ u v else 0) := by
    rw [← hori_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => arg 2; arg 2; ext v; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro v _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro u _
    by_cases hori : isOriHeavy u v
    · simp only [hori, ↓reduceIte]
      have huv : u ≠ v := hori.1.1
      have hmin : min (degW φ u) (degW φ v) = degW φ v := by
        apply min_eq_right
        rcases hori.2 with hlt | ⟨heq, _⟩ <;> linarith
      have hh : α * degW φ v < wNet φ u v := by have := hori.1.2; rwa [hmin] at this
      have hprob := heavy_pair_dominance_prob hα0 hα1 φ huv hh
      have hrhs_eq :
          (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), (if domInd π u v then wNet φ u v else 0) =
          wNet φ u v * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
            if (π.symm u).val < (π.symm v).val ∧
               (∑ w ∈ (Finset.univ : Finset (Fin n)).filter (fun w => w ≠ u ∧ (π.symm w).val < (π.symm v).val),
                 wNet φ w v) < (1 / 2 : ℝ) * wNet φ u v then (1 : ℝ) else 0) := by
        have h1 : ∀ π : Equiv.Perm (Fin n),
            (if domInd π u v then wNet φ u v else 0) =
            wNet φ u v * (if (π.symm u).val < (π.symm v).val ∧
              (∑ w ∈ (Finset.univ : Finset (Fin n)).filter (fun w => w ≠ u ∧ (π.symm w).val < (π.symm v).val),
                wNet φ w v) < (1 / 2 : ℝ) * wNet φ u v then (1 : ℝ) else 0) := by
          intro π; unfold domInd; simp only [hori, true_and]; split_ifs <;> ring
        simp_rw [h1, ← Finset.mul_sum]; ring
      rw [hrhs_eq]
      nlinarith [wNet_nonneg φ u v]
    · simp only [hori, ↓reduceIte, mul_zero]
      have h0 : ∑ π : Equiv.Perm (Fin n), (if domInd π u v then wNet φ u v else 0) = 0 := by
        apply Finset.sum_eq_zero; intro π _; unfold domInd; simp [hori]
      rw [h0, mul_zero]
  have hrom_lhs :
      (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        ((3 / 4 : ℝ) * W_2_all φ +
          (1 / 8 : ℝ) * ∑ v : Fin n, ∑ u : Fin n, (if domInd π u v then wNet φ u v else 0) +
          (1 / 2 : ℝ) * (weightTaut φ + catWeight φ (isCat1 σ) + catWeight φ (isCat3Pos σ) + catWeight φ (isCat3Neg σ))) =
      (3 / 4 : ℝ) * W_2_all φ +
        (1 / 8 : ℝ) * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          ∑ v : Fin n, ∑ u : Fin n, (if domInd π u v then wNet φ u v else 0)) +
        (1 / 2 : ℝ) * (weightTaut φ + catWeight φ (isCat1 σ) + catWeight φ (isCat3Pos σ) + catWeight φ (isCat3Neg σ)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_fin,
      ← Finset.mul_sum]
    field_simp [ne_of_gt hfact_pos]
  rw [hrom_lhs] at havg_π
  have hrom_rhs : (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), expectedFrom algGreedyPar φ π n 0 [] =
      romExpected algGreedyPar n φ := by
    unfold romExpected; ring
  rw [hrom_rhs] at havg_π
  linarith


/- ========================================================================= -/
/- proofs/dev/Part4a_InfoTheory.lean -/
/- ========================================================================= -/




/-! ### Part 4a: Finite Information Theory, Binary Fano, Tangent Bound, and Exact Weighted Prefix-Entropy Bregman Drop -/

/-- The finite probability simplex `{p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}`. -/
private lemma cont_finset_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

def probSimplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {p | (∀ a, 0 ≤ p a) ∧ ∑ a : α, p a = 1}

lemma probSimplex_le_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : p ∈ probSimplex α) (a : α) :
    p a ≤ 1 := by
  have h1 : p a ≤ ∑ b : α, p b := Finset.single_le_sum (fun b _ => hp.1 b) (Finset.mem_univ a)
  linarith [hp.2]

lemma isCompact_probSimplex (α : Type*) [Fintype α] : IsCompact (probSimplex α) := by
  have heq : probSimplex α =
      (Set.univ.pi (fun _ : α => Set.Icc (0 : ℝ) 1)) ∩ {p : α → ℝ | ∑ a : α, p a = 1} := by
    ext p; simp only [probSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, true_implies]
    constructor
    · rintro ⟨hnn, hsum⟩
      refine ⟨fun a => ⟨hnn a, ?_⟩, hsum⟩
      have h1 : p a ≤ ∑ b : α, p b := Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ a)
      linarith
    · rintro ⟨hIcc, hsum⟩; exact ⟨fun a => (hIcc a).1, hsum⟩
  rw [heq]
  exact (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
    (isClosed_eq (cont_finset_sum _ _ (fun a _ => continuous_apply a)) continuous_const)

lemma probSimplex_nonempty (α : Type*) [Fintype α] [Nonempty α] : (probSimplex α).Nonempty := by
  obtain ⟨a0⟩ := ‹Nonempty α›
  refine ⟨fun a => if a = a0 then 1 else 0, ?_, ?_⟩
  · intro a; dsimp only; split_ifs <;> norm_num
  · rw [Finset.sum_eq_single a0] <;> simp

lemma probSimplex_convex {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : p ∈ probSimplex α) (hq : q ∈ probSimplex α) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fun a => (1 - t) * p a + t * q a) ∈ probSimplex α := by
  refine ⟨fun a => by nlinarith [hp.1 a, hq.1 a], ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2]; ring

/-! ### Shannon Entropy & KL Divergence -/

noncomputable def shannonEnt {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  - ∑ a : α, p a * Real.log (p a)

lemma continuous_shannonEnt (α : Type*) [Fintype α] : Continuous (shannonEnt (α := α)) := by
  unfold shannonEnt
  exact (cont_finset_sum _ _ (fun a _ => Real.continuous_mul_log.comp (continuous_apply a))).neg

lemma shannonEnt_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : p ∈ probSimplex α) :
    0 ≤ shannonEnt p := by
  unfold shannonEnt
  rw [neg_nonneg]
  apply Finset.sum_nonpos; intro a _
  by_cases h0 : p a = 0
  · simp [h0]
  · have hpos : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm h0)
    have hle1 : p a ≤ 1 := probSimplex_le_one hp a
    exact mul_nonpos_of_nonneg_of_nonpos (hp.1 a) (Real.log_nonpos (le_of_lt hpos) hle1)

lemma shannonEnt_dirac {α : Type*} [Fintype α] (a0 : α) :
    shannonEnt (fun a : α => if a = a0 then (1 : ℝ) else 0) = 0 := by
  unfold shannonEnt
  rw [Finset.sum_eq_single a0]
  · simp
  · intro b _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ a0) h

noncomputable def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a : α, if p a = 0 then 0 else p a * Real.log (p a / q a)

lemma klDiv_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : p ∈ probSimplex α) (hq : q ∈ probSimplex α) (hac : ∀ a, p a ≠ 0 → 0 < q a) :
    0 ≤ klDiv p q := by
  unfold klDiv
  have hterm : ∀ a : α, p a - q a ≤ if p a = 0 then 0 else p a * Real.log (p a / q a) := by
    intro a
    by_cases h0 : p a = 0
    · simp only [h0, ↓reduceIte]; linarith [hq.1 a]
    · simp only [h0, ↓reduceIte]
      have hp_pos : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm h0)
      have hq_pos : 0 < q a := hac a h0
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
      have hneg : Real.log (q a / p a) = - Real.log (p a / q a) := by
        rw [← Real.log_inv, inv_div]
      have hsimp : p a * (q a / p a - 1) = q a - p a := by field_simp [ne_of_gt hp_pos]
      rw [hneg, hsimp] at hmul
      linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset α)) (fun a _ => hterm a)
  rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self] at hsum
  exact hsum

lemma shannonEnt_bool_le_one {p : Bool → ℝ} (hp : p ∈ probSimplex Bool) :
    shannonEnt p ≤ 1 := by
  let u : Bool → ℝ := fun _ => 1 / 2
  have hu : u ∈ probSimplex Bool := ⟨fun _ => by norm_num, by simp [u]⟩
  have hkl := klDiv_nonneg hp hu (fun _ _ => by norm_num)
  have hdiff : klDiv p u = Real.log 2 - shannonEnt p := by
    unfold klDiv shannonEnt u
    have h1 : ∀ b : Bool, (if p b = 0 then 0 else p b * Real.log (p b / (1 / 2 : ℝ))) =
        p b * Real.log (p b) + p b * Real.log 2 := by
      intro b
      by_cases h0 : p b = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hp_pos : 0 < p b := lt_of_le_of_ne (hp.1 b) (Ne.symm h0)
        rw [div_div_eq_mul_div, div_one, Real.log_mul (ne_of_gt hp_pos) (by norm_num)]
        ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
    ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  linarith

/-- **EXACT Convex-Mixture Entropy Identity** (zero calculus!):
For any `p, q ∈ probSimplex α` and `t ∈ (0, 1)`, let `p_t = (1-t)p + t q`. Then:
`shannonEnt p_t - (1 - t) * shannonEnt p - t * shannonEnt q = (1 - t) * klDiv p p_t + t * klDiv q p_t`! -/
lemma shannonEnt_mix_eq_kl {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : p ∈ probSimplex α) (hq : q ∈ probSimplex α) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let pt : α → ℝ := fun a => (1 - t) * p a + t * q a
    shannonEnt pt - (1 - t) * shannonEnt p - t * shannonEnt q =
      (1 - t) * klDiv p pt + t * klDiv q pt := by
  dsimp only
  set pt : α → ℝ := fun a => (1 - t) * p a + t * q a
  unfold shannonEnt klDiv
  have hdirect :
      (-∑ a : α, pt a * Real.log (pt a)) - (1 - t) * (-∑ a : α, p a * Real.log (p a)) -
        t * (-∑ a : α, q a * Real.log (q a)) =
      ∑ a : α, ((1 - t) * p a * Real.log (p a) + t * q a * Real.log (q a) - pt a * Real.log (pt a)) := by
    simp only [mul_neg, sub_neg_eq_add, Finset.mul_sum]
    have hneg : (-∑ a : α, pt a * Real.log (pt a)) = ∑ a : α, -(pt a * Real.log (pt a)) :=
      (Finset.sum_neg_distrib (f := fun a : α => pt a * Real.log (pt a))).symm
    rw [hneg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [hdirect]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  by_cases hp0 : p a = 0 <;> by_cases hq0 : q a = 0
  · have hpt0 : pt a = 0 := by simp [pt, hp0, hq0]
    simp [hp0, hq0, hpt0]
  · have hq_pos : 0 < q a := lt_of_le_of_ne (hq.1 a) (Ne.symm hq0)
    have hpt_pos : 0 < pt a := by dsimp [pt]; nlinarith [hp.1 a]
    have hpt_eq : pt a = t * q a := by dsimp [pt]; rw [hp0]; ring
    simp only [hp0, hq0, ↓reduceIte, mul_zero, zero_mul, zero_add]
    rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt hpt_pos), hpt_eq]; ring
  · have hp_pos : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm hp0)
    have hpt_pos : 0 < pt a := by dsimp [pt]; nlinarith [hq.1 a]
    have hpt_eq : pt a = (1 - t) * p a := by dsimp [pt]; rw [hq0]; ring
    simp only [hp0, hq0, ↓reduceIte, mul_zero, zero_mul, add_zero]
    rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt hpt_pos), hpt_eq]; ring
  · have hp_pos : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm hp0)
    have hq_pos : 0 < q a := lt_of_le_of_ne (hq.1 a) (Ne.symm hq0)
    have hpt_pos : 0 < pt a := by dsimp [pt]; nlinarith
    simp only [hp0, hq0, ↓reduceIte]
    rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt hpt_pos), Real.log_div (ne_of_gt hq_pos) (ne_of_gt hpt_pos)]
    change (1 - t) * p a * Real.log (p a) + t * q a * Real.log (q a) -
      ((1 - t) * p a + t * q a) * Real.log (pt a) = _
    ring

/-! ### Pushforward Marginals, Data Processing Inequality, and Donsker-Varadhan -/

noncomputable def marg {α β : Type*} [Fintype α] (f : α → β) (p : α → ℝ) (b : β) : ℝ :=
  ∑ a ∈ (Finset.univ : Finset α).filter (fun a => f a = b), p a

lemma marg_nonneg {α β : Type*} [Fintype α] (f : α → β) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (b : β) :
    0 ≤ marg f p b := Finset.sum_nonneg (fun a _ => hp a)

lemma sum_marg_mul {α β : Type*} [Fintype α] [Fintype β] (f : α → β) (p : α → ℝ) (g : β → ℝ) :
    ∑ b : β, marg f p b * g b = ∑ a : α, p a * g (f a) := by
  unfold marg
  simp_rw [Finset.sum_mul]
  have h1 : ∑ b : β, ∑ a ∈ (Finset.univ : Finset α).filter (fun a => f a = b), p a * g b =
      ∑ b : β, ∑ a ∈ (Finset.univ : Finset α).filter (fun a => f a = b), p a * g (f a) := by
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro a ha
    rw [(Finset.mem_filter.mp ha).2]
  rw [h1]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

lemma marg_mem_probSimplex {α β : Type*} [Fintype α] [Fintype β] (f : α → β) {p : α → ℝ}
    (hp : p ∈ probSimplex α) : marg f p ∈ probSimplex β := by
  refine ⟨marg_nonneg f hp.1, ?_⟩
  have h := sum_marg_mul f p (fun _ => 1)
  simp only [mul_one] at h
  rw [h, hp.2]

lemma marg_of_const {α β : Type*} [Fintype α] (c0 : β) (f : α → β) (hf : ∀ a, f a = c0)
    {p : α → ℝ} (hp : p ∈ probSimplex α) :
    marg f p = fun b => if b = c0 then 1 else 0 := by
  funext b; unfold marg
  by_cases hb : b = c0
  · subst hb; simp only [↓reduceIte]
    have hfilt : (Finset.univ : Finset α).filter (fun a => f a = b) = Finset.univ := by
      ext a; simp [hf a]
    rw [hfilt, hp.2]
  · simp only [hb, ↓reduceIte]
    have hfilt : (Finset.univ : Finset α).filter (fun a => f a = b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ heq; exact hb ((hf a).symm.trans heq).symm
    rw [hfilt, Finset.sum_empty]

lemma shannonEnt_marg_const {α β : Type*} [Fintype α] [Fintype β] (c0 : β) (f : α → β)
    (hf : ∀ a, f a = c0) {p : α → ℝ} (hp : p ∈ probSimplex α) :
    shannonEnt (marg f p) = 0 := by
  rw [marg_of_const c0 f hf hp]
  exact shannonEnt_dirac c0

lemma marg_comp {α β γ : Type*} [Fintype α] [Fintype β] (h : β → γ) (f : α → β) (p : α → ℝ) (c : γ) :
    marg (fun a => h (f a)) p c = marg h (marg f p) c := by
  unfold marg
  have hbi : (Finset.univ : Finset α).filter (fun a => h (f a) = c) =
      ((Finset.univ : Finset β).filter (fun b => h b = c)).biUnion
        (fun b => (Finset.univ : Finset α).filter (fun a => f a = b)) := by
    ext a; simp
  rw [hbi, Finset.sum_biUnion]
  intro b₁ _ b₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]; intro a ha1 ha2
  exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)

lemma marg_ac {α β : Type*} [Fintype α] (f : α → β) {p q : α → ℝ}
    (_hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (hac : ∀ a, p a ≠ 0 → 0 < q a)
    {b : β} (hb : marg f p b ≠ 0) : 0 < marg f q b := by
  unfold marg at hb ⊢
  have hex : ∃ a ∈ (Finset.univ : Finset α).filter (fun a => f a = b), p a ≠ 0 := by
    by_contra hall; push Not at hall
    exact hb (Finset.sum_eq_zero hall)
  rcases hex with ⟨a0, ha0, hp0⟩
  exact lt_of_lt_of_le (hac a0 hp0) (Finset.single_le_sum (fun a _ => hq a) ha0)

lemma shannonEnt_marg_equiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : β ≃ γ) (f : α → β) (p : α → ℝ) :
    shannonEnt (marg (fun a => e (f a)) p) = shannonEnt (marg f p) := by
  unfold shannonEnt
  congr 1
  symm
  refine Fintype.sum_equiv e _ _ (fun b => ?_)
  have hm : marg f p b = marg (fun a => e (f a)) p (e b) := by
    unfold marg; congr 1; ext a; simp [e.apply_eq_iff_eq]
  rw [hm]

/-- **Data Processing Inequality for KL Divergence** (log-sum inequality, 10 lines!):
For any `f : α → β` and `p, q ∈ probSimplex α` with `p ≪ q`:
`klDiv (marg f p) (marg f q) ≤ klDiv p q`. -/
lemma klDiv_pushforward_le {α β : Type*} [Fintype α] [Fintype β] (f : α → β) {p q : α → ℝ}
    (hp : p ∈ probSimplex α) (hq : q ∈ probSimplex α) (hac : ∀ a, p a ≠ 0 → 0 < q a) :
    klDiv (marg f p) (marg f q) ≤ klDiv p q := by
  unfold klDiv
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset β)) (g := f) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_le_sum; intro b _
  set S := (Finset.univ : Finset α).filter (fun a => f a = b)
  set P := marg f p b
  set Q := marg f q b
  by_cases hP0 : P = 0
  · simp only [hP0, ↓reduceIte]
    have hall0 : ∀ a ∈ S, p a = 0 := by
      intro a ha
      have hle := Finset.single_le_sum (f := p) (fun x _ => hp.1 x) ha
      have hPdef : ∑ x ∈ S, p x = P := rfl
      linarith [hp.1 a]
    rw [Finset.sum_eq_zero (fun a ha => by simp [hall0 a ha])]
  · simp only [hP0, ↓reduceIte]
    have hP_pos : 0 < P := lt_of_le_of_ne (marg_nonneg f hp.1 b) (Ne.symm hP0)
    have hQ_pos : 0 < Q := marg_ac f hp.1 hq.1 hac hP0
    have hterm : ∀ a ∈ S,
        p a * Real.log (P / Q) + (p a - (P / Q) * q a) ≤
        if p a = 0 then 0 else p a * Real.log (p a / q a) := by
      intro a _
      by_cases hpa : p a = 0
      · simp only [hpa, ↓reduceIte, zero_mul, zero_add, zero_sub]
        have : 0 ≤ (P / Q) * q a := mul_nonneg (div_nonneg (le_of_lt hP_pos) (le_of_lt hQ_pos)) (hq.1 a)
        linarith
      · simp only [hpa, ↓reduceIte]
        have hpa_pos : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm hpa)
        have hqa_pos : 0 < q a := hac a hpa
        have hratio_pos : 0 < (P * q a) / (Q * p a) := div_pos (mul_pos hP_pos hqa_pos) (mul_pos hQ_pos hpa_pos)
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpa_pos)
        have hlog_eq : Real.log ((P * q a) / (Q * p a)) = Real.log (P / Q) - Real.log (p a / q a) := by
          rw [Real.log_div (ne_of_gt (mul_pos hP_pos hqa_pos)) (ne_of_gt (mul_pos hQ_pos hpa_pos)),
            Real.log_mul (ne_of_gt hP_pos) (ne_of_gt hqa_pos),
            Real.log_mul (ne_of_gt hQ_pos) (ne_of_gt hpa_pos),
            Real.log_div (ne_of_gt hP_pos) (ne_of_gt hQ_pos),
            Real.log_div (ne_of_gt hpa_pos) (ne_of_gt hqa_pos)]
          ring
        have hrhs : p a * ((P * q a) / (Q * p a) - 1) = (P / Q) * q a - p a := by
          field_simp [ne_of_gt hpa_pos, ne_of_gt hQ_pos]
        rw [hlog_eq, hrhs] at hmul
        linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
    have hPdef : ∑ a ∈ S, p a = P := rfl
    have hQdef : ∑ a ∈ S, q a = Q := rfl
    rw [hPdef, hQdef] at hsum
    have hcancel : (P / Q) * Q = P := div_mul_cancel₀ P (ne_of_gt hQ_pos)
    linarith

/-- **Donsker-Varadhan Variational Inequality**:
For any `p, q ∈ probSimplex α` with `p ≪ q`, `c > 0`, and `g : α → ℝ`:
`-c * Real.log (∑ a, q a * Real.exp (-g a / c)) ≤ c * klDiv p q + ∑ a, p a * g a`. -/
lemma donsker_varadhan {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : p ∈ probSimplex α) (hq : q ∈ probSimplex α) (hac : ∀ a, p a ≠ 0 → 0 < q a)
    {c : ℝ} (hc : 0 < c) (g : α → ℝ) :
    -c * Real.log (∑ a : α, q a * Real.exp (-g a / c)) ≤
      c * klDiv p q + ∑ a : α, p a * g a := by
  set Z := ∑ a : α, q a * Real.exp (-g a / c)
  have hZ_pos : 0 < Z := by
    have hex : ∃ a : α, 0 < q a := by
      by_contra hall; push Not at hall
      have h0 : ∑ a : α, q a = 0 := Finset.sum_eq_zero (fun a _ => le_antisymm (hall a) (hq.1 a))
      linarith [hq.2]
    rcases hex with ⟨a0, ha0⟩
    exact lt_of_lt_of_le (mul_pos ha0 (Real.exp_pos _))
      (Finset.single_le_sum (fun a _ => mul_nonneg (hq.1 a) (le_of_lt (Real.exp_pos _))) (Finset.mem_univ a0))
  let r : α → ℝ := fun a => q a * Real.exp (-g a / c) / Z
  have hr : r ∈ probSimplex α := by
    refine ⟨fun a => div_nonneg (mul_nonneg (hq.1 a) (le_of_lt (Real.exp_pos _))) (le_of_lt hZ_pos), ?_⟩
    unfold r; rw [← Finset.sum_div]; exact div_self (ne_of_gt hZ_pos)
  have hkl := klDiv_nonneg hp hr (fun a ha => div_pos (mul_pos (hac a ha) (Real.exp_pos _)) hZ_pos)
  have hkl_eq : klDiv p r = klDiv p q + (1 / c) * (∑ a : α, p a * g a) + Real.log Z := by
    unfold klDiv r
    have hterm : ∀ a : α,
        (if p a = 0 then 0 else p a * Real.log (p a / (q a * Real.exp (-g a / c) / Z))) =
        (if p a = 0 then 0 else p a * Real.log (p a / q a)) + (1 / c) * (p a * g a) + p a * Real.log Z := by
      intro a
      by_cases h0 : p a = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hp_pos : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm h0)
        have hq_pos : 0 < q a := hac a h0
        have he_pos : 0 < Real.exp (-g a / c) := Real.exp_pos _
        have h1 : p a / (q a * Real.exp (-g a / c) / Z) = (p a / q a) * Z / Real.exp (-g a / c) := by
          field_simp [ne_of_gt hq_pos, ne_of_gt he_pos, ne_of_gt hZ_pos]
        rw [h1, Real.log_div (ne_of_gt (mul_pos (div_pos hp_pos hq_pos) hZ_pos)) (ne_of_gt he_pos),
          Real.log_mul (ne_of_gt (div_pos hp_pos hq_pos)) (ne_of_gt hZ_pos), Real.log_exp]
        field_simp [ne_of_gt hc]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp.2, one_mul]
  rw [hkl_eq] at hkl
  have hmul := mul_le_mul_of_nonneg_left hkl (le_of_lt hc)
  have hsimp : c * (klDiv p q + (1 / c) * (∑ a : α, p a * g a) + Real.log Z) =
      c * klDiv p q + (∑ a : α, p a * g a) + c * Real.log Z := by
    field_simp [ne_of_gt hc]
  linarith

/-! ### Binary Entropy Tangent Bound (Zero Calculus!) & Conditional Entropy / Binary Fano -/

noncomputable def binEnt (q : ℝ) : ℝ :=
  -(q * Real.log q + (1 - q) * Real.log (1 - q))

lemma binEnt_eq_shannonEnt (q : ℝ) :
    binEnt q = shannonEnt (fun b : Bool => if b then q else 1 - q) := by
  unfold binEnt shannonEnt
  simp

/-- **4-line Zero-Calculus Binary Entropy Tangent Bound**:
For all `q ∈ [0, 1]` and all `M ≥ 0`: `binEnt q ≤ M * q + Real.exp (-M)`. -/
lemma binEnt_le_linear {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (M : ℝ) :
    binEnt q ≤ M * q + Real.exp (-M) := by
  set E := Real.exp (-M)
  have hE_pos : 0 < E := Real.exp_pos _
  have h1E_pos : 0 < 1 + E := by linarith
  let p : Bool → ℝ := fun b => if b then q else 1 - q
  let r : Bool → ℝ := fun b => if b then E / (1 + E) else 1 / (1 + E)
  have hp : p ∈ probSimplex Bool := ⟨fun b => by cases b <;> dsimp [p] <;> linarith, by simp [p]⟩
  have hr : r ∈ probSimplex Bool :=
    ⟨fun b => by cases b <;> dsimp [r] <;> positivity,
     by simp [r]; field_simp [ne_of_gt h1E_pos]; ring⟩
  have hac : ∀ b : Bool, p b ≠ 0 → 0 < r b := by
    intro b _; cases b <;> dsimp [r] <;> positivity
  have hkl := klDiv_nonneg hp hr hac
  have hkl_eq : klDiv p r = -binEnt q + M * q + Real.log (1 + E) := by
    unfold klDiv binEnt p r
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    have hT : (if q = 0 then (0 : ℝ) else q * Real.log (q / (E / (1 + E)))) =
        q * Real.log q + M * q + q * Real.log (1 + E) := by
      by_cases h0 : q = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm h0)
        rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt (div_pos hE_pos h1E_pos)),
          Real.log_div (ne_of_gt hE_pos) (ne_of_gt h1E_pos), Real.log_exp]
        ring
    have hF : (if 1 - q = 0 then (0 : ℝ) else (1 - q) * Real.log ((1 - q) / (1 / (1 + E)))) =
        (1 - q) * Real.log (1 - q) + (1 - q) * Real.log (1 + E) := by
      by_cases h0 : 1 - q = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have h1q_pos : 0 < 1 - q := lt_of_le_of_ne (by linarith) (Ne.symm h0)
        rw [Real.log_div (ne_of_gt h1q_pos) (ne_of_gt (div_pos one_pos h1E_pos)),
          Real.log_div (by norm_num) (ne_of_gt h1E_pos), Real.log_one]
        ring
    rw [hT, hF]; ring
  have hlog : Real.log (1 + E) ≤ E := by
    have := Real.log_le_sub_one_of_pos h1E_pos; linarith
  linarith

noncomputable def condEnt {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β) (g : α → γ) (p : α → ℝ) : ℝ :=
  shannonEnt (marg (fun a => (f a, g a)) p) - shannonEnt (marg g p)

lemma marg_pair_sum_fst {α β γ : Type*} [Fintype α] [Fintype β]
    (f : α → β) (g : α → γ) (p : α → ℝ) (c : γ) :
    ∑ b : β, marg (fun a => (f a, g a)) p (b, c) = marg g p c := by
  unfold marg
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_eq_single (f a)]
  · by_cases hg : g a = c <;> simp [hg]
  · intro b _ hne
    have hneq : (f a, g a) ≠ (b, c) := fun h => hne (Prod.mk.inj h).1.symm
    simp only [hneq, ↓reduceIte]
  · intro hm; exact absurd (Finset.mem_univ (f a)) hm

lemma condEnt_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β) (g : α → γ) {p : α → ℝ} (hp : p ∈ probSimplex α) :
    0 ≤ condEnt f g p := by
  unfold condEnt shannonEnt
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hper : ∀ c : γ,
      ∑ b : β, marg (fun a => (f a, g a)) p (b, c) * Real.log (marg (fun a => (f a, g a)) p (b, c)) ≤
      marg g p c * Real.log (marg g p c) := by
    intro c
    have hmg := (marg_pair_sum_fst f g p c).symm
    by_cases hc0 : marg g p c = 0
    · have hall0 : ∀ b : β, marg (fun a => (f a, g a)) p (b, c) = 0 := by
        intro b
        have hle : marg (fun a => (f a, g a)) p (b, c) ≤ marg g p c := by
          rw [hmg]; exact Finset.single_le_sum (fun b' _ => marg_nonneg _ hp.1 _) (Finset.mem_univ b)
        linarith [marg_nonneg (fun a => (f a, g a)) hp.1 (b, c)]
      rw [hc0, zero_mul, Finset.sum_eq_zero (fun b _ => by simp [hall0 b])]
    · have hc_pos : 0 < marg g p c := lt_of_le_of_ne (marg_nonneg g hp.1 c) (Ne.symm hc0)
      have hmul_eq : marg g p c * Real.log (marg g p c) =
          ∑ b : β, marg (fun a => (f a, g a)) p (b, c) * Real.log (marg g p c) := by
        rw [← Finset.sum_mul, ← hmg]
      rw [hmul_eq]
      apply Finset.sum_le_sum; intro b _
      by_cases hbc0 : marg (fun a => (f a, g a)) p (b, c) = 0
      · simp [hbc0]
      · have hbc_pos : 0 < marg (fun a => (f a, g a)) p (b, c) :=
          lt_of_le_of_ne (marg_nonneg _ hp.1 _) (Ne.symm hbc0)
        have hle : marg (fun a => (f a, g a)) p (b, c) ≤ marg g p c := by
          rw [hmg]; exact Finset.single_le_sum (fun b' _ => marg_nonneg _ hp.1 _) (Finset.mem_univ b)
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hbc_pos hle) (le_of_lt hbc_pos)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset γ)) (fun c _ => hper c)
  linarith

/-- Conditioning reduces entropy: if `g2 = h ∘ g1`, then `condEnt f g1 p ≤ condEnt f g2 p`! -/
lemma condEnt_le_of_factor {α β γ₁ γ₂ : Type*} [Fintype α] [Fintype β] [Fintype γ₁] [Fintype γ₂]
    (f : α → β) (g₁ : α → γ₁) (h : γ₁ → γ₂) {p : α → ℝ} (hp : p ∈ probSimplex α) :
    condEnt f g₁ p ≤ condEnt f (fun a => h (g₁ a)) p := by
  -- Proof via KL divergence `0 ≤ klDiv (p_{f, g1}) q` where
  -- `q(b, y) := p_{f, g2}(b, h y) * p_{g1}(y) / p_{g2}(h y)` (and `0` if `p_{g2}(h y) = 0`)!
  set p1 := marg (fun a => (f a, g₁ a)) p
  set pg1 := marg g₁ p
  set p2 := marg (fun a => (f a, h (g₁ a))) p
  set pg2 := marg (fun a => h (g₁ a)) p
  have hp1 : p1 ∈ probSimplex (β × γ₁) := marg_mem_probSimplex _ hp
  have hpg1 : pg1 ∈ probSimplex γ₁ := marg_mem_probSimplex _ hp
  have hp2 : p2 ∈ probSimplex (β × γ₂) := marg_mem_probSimplex _ hp
  have hpg2 : pg2 ∈ probSimplex γ₂ := marg_mem_probSimplex _ hp
  have hsum_p2 : ∀ z : γ₂, ∑ b : β, p2 (b, z) = pg2 z := marg_pair_sum_fst f (fun a => h (g₁ a)) p
  have hsum_pg1 : ∀ z : γ₂, ∑ y ∈ (Finset.univ : Finset γ₁).filter (fun y => h y = z), pg1 y = pg2 z := by
    intro z; exact (marg_comp h g₁ p z).symm
  have hsum_p1_b : ∀ y : γ₁, ∑ b : β, p1 (b, y) = pg1 y := marg_pair_sum_fst f g₁ p
  have hsum_p1_h : ∀ (b : β) (z : γ₂),
      ∑ y ∈ (Finset.univ : Finset γ₁).filter (fun y => h y = z), p1 (b, y) = p2 (b, z) := by
    intro b z
    unfold p1 p2 marg
    simp_rw [Finset.sum_filter]
    have hpush : ∀ y : γ₁,
        (if h y = z then ∑ a : α, if (f a, g₁ a) = (b, y) then p a else 0 else 0) =
        ∑ a : α, if h y = z ∧ (f a, g₁ a) = (b, y) then p a else 0 := by
      intro y; by_cases hy : h y = z <;> simp [hy]
    simp_rw [hpush]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_eq_single (g₁ a)]
    · by_cases hf : f a = b <;> by_cases hh : h (g₁ a) = z <;> simp [hf, hh]
    · intro y _ hne
      have hneq : (f a, g₁ a) ≠ (b, y) := fun heq => hne (Prod.mk.inj heq).2.symm
      simp [hneq]
    · intro hm; exact absurd (Finset.mem_univ (g₁ a)) hm
  let q : β × γ₁ → ℝ := fun x => if pg2 (h x.2) = 0 then 0 else p2 (x.1, h x.2) * pg1 x.2 / pg2 (h x.2)
  have hq : q ∈ probSimplex (β × γ₁) := by
    refine ⟨fun x => by dsimp [q]; split_ifs; exact le_rfl; exact div_nonneg (mul_nonneg (hp2.1 _) (hpg1.1 _)) (hpg2.1 _), ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hper_y : ∀ y : γ₁, ∑ b : β, q (b, y) = pg1 y := by
      intro y
      by_cases hz0 : pg2 (h y) = 0
      · have hy0 : pg1 y = 0 := by
          have hle : pg1 y ≤ pg2 (h y) := by
            rw [← hsum_pg1 (h y)]
            exact Finset.single_le_sum (fun y' _ => hpg1.1 y') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          linarith [hpg1.1 y]
        rw [hy0]; apply Finset.sum_eq_zero; intro b _; simp [q, hz0]
      · have h1 : ∀ b : β, q (b, y) = p2 (b, h y) * (pg1 y / pg2 (h y)) := by
          intro b; dsimp [q]; simp only [hz0, ↓reduceIte]; ring
        simp_rw [h1, ← Finset.sum_mul, hsum_p2 (h y)]
        field_simp [hz0]
    simp_rw [hper_y]
    exact hpg1.2
  have hac : ∀ x : β × γ₁, p1 x ≠ 0 → 0 < q x := by
    intro ⟨b, y⟩ hx0
    have hp1_pos : 0 < p1 (b, y) := lt_of_le_of_ne (hp1.1 _) (Ne.symm hx0)
    have hpg1_pos : 0 < pg1 y := by
      have hle : p1 (b, y) ≤ pg1 y := by
        rw [← hsum_p1_b y]; exact Finset.single_le_sum (fun b' _ => hp1.1 _) (Finset.mem_univ b)
      linarith
    have hp2_pos : 0 < p2 (b, h y) := by
      have hle : p1 (b, y) ≤ p2 (b, h y) := by
        rw [← hsum_p1_h b (h y)]
        exact Finset.single_le_sum (fun y' _ => hp1.1 _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      linarith
    have hpg2_pos : 0 < pg2 (h y) := by
      have hle : p2 (b, h y) ≤ pg2 (h y) := by
        rw [← hsum_p2 (h y)]; exact Finset.single_le_sum (fun b' _ => hp2.1 _) (Finset.mem_univ b)
      linarith
    dsimp [q]; simp only [ne_of_gt hpg2_pos, ↓reduceIte]
    exact div_pos (mul_pos hp2_pos hpg1_pos) hpg2_pos
  have hkl := klDiv_nonneg hp1 hq hac
  have hkl_eq : klDiv p1 q = condEnt f (fun a => h (g₁ a)) p - condEnt f g₁ p := by
    unfold klDiv condEnt shannonEnt
    have hterm : ∀ x : β × γ₁,
        (if p1 x = 0 then 0 else p1 x * Real.log (p1 x / q x)) =
        p1 x * Real.log (p1 x) - p1 x * Real.log (pg1 x.2) -
        p1 x * Real.log (p2 (x.1, h x.2)) + p1 x * Real.log (pg2 (h x.2)) := by
      rintro ⟨b, y⟩
      by_cases h0 : p1 (b, y) = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hp1_pos : 0 < p1 (b, y) := lt_of_le_of_ne (hp1.1 _) (Ne.symm h0)
        have hpg1_pos : 0 < pg1 y := by
          have hle : p1 (b, y) ≤ pg1 y := by
            rw [← hsum_p1_b y]; exact Finset.single_le_sum (fun b' _ => hp1.1 _) (Finset.mem_univ b)
          linarith
        have hp2_pos : 0 < p2 (b, h y) := by
          have hle : p1 (b, y) ≤ p2 (b, h y) := by
            rw [← hsum_p1_h b (h y)]
            exact Finset.single_le_sum (fun y' _ => hp1.1 _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          linarith
        have hpg2_pos : 0 < pg2 (h y) := by
          have hle : p2 (b, h y) ≤ pg2 (h y) := by
            rw [← hsum_p2 (h y)]; exact Finset.single_le_sum (fun b' _ => hp2.1 _) (Finset.mem_univ b)
          linarith
        have hq_val : q (b, y) = p2 (b, h y) * pg1 y / pg2 (h y) := by
          dsimp [q]; simp [ne_of_gt hpg2_pos]
        rw [hq_val, Real.log_div (ne_of_gt hp1_pos) (ne_of_gt (div_pos (mul_pos hp2_pos hpg1_pos) hpg2_pos)),
          Real.log_div (ne_of_gt (mul_pos hp2_pos hpg1_pos)) (ne_of_gt hpg2_pos),
          Real.log_mul (ne_of_gt hp2_pos) (ne_of_gt hpg1_pos)]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hS2 : ∑ x : β × γ₁, p1 x * Real.log (pg1 x.2) = ∑ y : γ₁, pg1 y * Real.log (pg1 y) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      dsimp only
      rw [← Finset.sum_mul, hsum_p1_b y]
    have hS3 : ∑ x : β × γ₁, p1 x * Real.log (p2 (x.1, h x.2)) = ∑ z : β × γ₂, p2 z * Real.log (p2 z) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro b _
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset γ₂)) (g := h) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro z _
      have hc : ∑ y ∈ (Finset.univ : Finset γ₁).filter (fun y => h y = z), p1 (b, y) * Real.log (p2 (b, h y)) =
          ∑ y ∈ (Finset.univ : Finset γ₁).filter (fun y => h y = z), p1 (b, y) * Real.log (p2 (b, z)) :=
        Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2])
      rw [hc, ← Finset.sum_mul, hsum_p1_h b z]
    have hS4 : ∑ x : β × γ₁, p1 x * Real.log (pg2 (h x.2)) = ∑ z : γ₂, pg2 z * Real.log (pg2 z) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have h1 : ∑ y : γ₁, ∑ b : β, p1 (b, y) * Real.log (pg2 (h y)) = ∑ y : γ₁, pg1 y * Real.log (pg2 (h y)) := by
        apply Finset.sum_congr rfl; intro y _; rw [← Finset.sum_mul, hsum_p1_b y]
      rw [h1, ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset γ₂)) (g := h) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro z _
      have hc : ∑ y ∈ (Finset.univ : Finset γ₁).filter (fun y => h y = z), pg1 y * Real.log (pg2 (h y)) =
          ∑ y ∈ (Finset.univ : Finset γ₁).filter (fun y => h y = z), pg1 y * Real.log (pg2 z) :=
        Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2])
      rw [hc, ← Finset.sum_mul, hsum_pg1 z]
    rw [hS2, hS3, hS4]; ring
  linarith

lemma condEnt_le_shannonEnt {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β) (g : α → γ) {p : α → ℝ} (hp : p ∈ probSimplex α) :
    condEnt f g p ≤ shannonEnt (marg f p) := by
  have h := condEnt_le_of_factor f g (fun _ : γ => ()) hp
  have hunit : condEnt f (fun _ : α => ()) p = shannonEnt (marg f p) := by
    unfold condEnt
    have h1 : shannonEnt (marg (fun a => (f a, ())) p) = shannonEnt (marg f p) :=
      shannonEnt_marg_equiv (Equiv.prodPUnit β).symm f p
    have h2 : shannonEnt (marg (fun _ : α => ()) p) = 0 := by
      have hm : marg (fun _ : α => ()) p = fun _ => 1 := by
        funext u; unfold marg; simp [hp.2]
      rw [hm]; unfold shannonEnt; simp
    rw [h1, h2, sub_zero]
  linarith

lemma condEnt_triangle {α β₁ β₂ β₃ : Type*} [Fintype α] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    (X : α → β₁) (Y : α → β₂) (Z : α → β₃) {p : α → ℝ} (hp : p ∈ probSimplex α) :
    condEnt X Z p ≤ condEnt X Y p + condEnt Y Z p := by
  have h1 : condEnt X (fun a => (Y a, Z a)) p ≤ condEnt X Y p :=
    condEnt_le_of_factor X (fun a => (Y a, Z a)) Prod.fst hp
  have h2 : 0 ≤ condEnt Y (fun a => (X a, Z a)) p := condEnt_nonneg Y (fun a => (X a, Z a)) hp
  -- Note `H(X, (Y, Z)) = H(Y, (X, Z))` by bijection `(x, (y, z)) ≃ (y, (x, z))`!
  let e : β₁ × (β₂ × β₃) ≃ β₂ × (β₁ × β₃) :=
    { toFun := fun ⟨x, y, z⟩ => (y, x, z)
      invFun := fun ⟨y, x, z⟩ => (x, y, z)
      left_inv := by rintro ⟨x, y, z⟩; rfl
      right_inv := by rintro ⟨y, x, z⟩; rfl }
  have heq : shannonEnt (marg (fun a => (Y a, (X a, Z a))) p) =
      shannonEnt (marg (fun a => (X a, (Y a, Z a))) p) :=
    shannonEnt_marg_equiv e (fun a => (X a, (Y a, Z a))) p
  unfold condEnt at h1 h2 ⊢
  linarith

/-- **3-Line Binary Fano**: `condEnt X Y p ≤ binEnt (Pr[(X != Y) ≠ target])`! -/
lemma condEnt_bool_le_binEnt {α : Type*} [Fintype α] (X Y : α → Bool) (target : Bool)
    {p : α → ℝ} (hp : p ∈ probSimplex α) :
    condEnt X Y p ≤ binEnt (∑ a : α, if (X a != Y a) = target then 0 else p a) := by
  let E : α → Bool := fun a => decide ((X a != Y a) != target)
  let e : Bool × Bool ≃ Bool × Bool :=
    { toFun := fun ⟨x, y⟩ => (decide ((x != y) != target), y)
      invFun := fun ⟨err, y⟩ => (y != (err != target), y)
      left_inv := by rintro ⟨x, y⟩; cases x <;> cases y <;> cases target <;> decide
      right_inv := by rintro ⟨err, y⟩; cases err <;> cases y <;> cases target <;> decide }
  have heq : shannonEnt (marg (fun a => (E a, Y a)) p) = shannonEnt (marg (fun a => (X a, Y a)) p) :=
    shannonEnt_marg_equiv e (fun a => (X a, Y a)) p
  have h1 : condEnt X Y p = condEnt E Y p := by unfold condEnt; rw [heq]
  have h2 : condEnt E Y p ≤ shannonEnt (marg E p) := condEnt_le_shannonEnt E Y hp
  set q := ∑ a : α, if (X a != Y a) = target then 0 else p a
  have hmE : marg E p = fun b : Bool => if b then q else 1 - q := by
    funext b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsum : marg E p false + marg E p true = 1 := by
        have := (marg_mem_probSimplex E hp).2; rw [Fintype.sum_bool] at this; linarith
      have hT : marg E p true = q := by
        unfold marg q E
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro a _
        cases X a <;> cases Y a <;> cases target <;> simp
      linarith
    · simp only [↓reduceIte]
      unfold marg q E
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro a _
      cases X a <;> cases Y a <;> cases target <;> simp
  rw [h1]
  rw [hmE, ← binEnt_eq_shannonEnt q] at h2
  exact h2

/-! ### Weighted Prefix Entropy & Exact Finite-Step Bregman Drop -/

def prefMap {n : Nat} (ord : Equiv.Perm (Fin n)) (j : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun r => if r.val ≤ j.val then x (ord r) else false

def prefPrevMap {n : Nat} (ord : Equiv.Perm (Fin n)) (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun r => if r.val < i.val then x (ord r) else false

noncomputable def deltaW {n : Nat} (d : Fin n → ℝ) (ord : Equiv.Perm (Fin n)) (j : Fin n) : ℝ :=
  if h : j.val + 1 < n then d (ord j) - d (ord ⟨j.val + 1, h⟩) else d (ord j)

lemma deltaW_nonneg {n : Nat} {d : Fin n → ℝ} {ord : Equiv.Perm (Fin n)}
    (hd0 : ∀ u, 0 ≤ d u)
    (hdec : ∀ i j : Fin n, i.val ≤ j.val → d (ord j) ≤ d (ord i)) (j : Fin n) :
    0 ≤ deltaW d ord j := by
  unfold deltaW
  split_ifs with h
  · have := hdec j ⟨j.val + 1, h⟩ (by simp); linarith
  · exact hd0 _

lemma sum_deltaW_ge {n : Nat} (d : Fin n → ℝ) (ord : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i.val ≤ j.val), deltaW d ord j = d (ord i) := by
  -- Induction downward from `n - 1` (i.e. induction on `m = n - 1 - i.val`)!
  suffices h : ∀ m : Nat, ∀ i : Fin n, n - 1 - i.val = m →
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i.val ≤ j.val), deltaW d ord j = d (ord i) from
    h (n - 1 - i.val) i rfl
  intro m
  induction m with
  | zero =>
      intro i hi
      have hlast : ¬ (i.val + 1 < n) := by omega
      have hfilt : (Finset.univ : Finset (Fin n)).filter (fun j => i.val ≤ j.val) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hle; exact Fin.ext (by omega)
        · rintro rfl; exact le_rfl
      rw [hfilt, Finset.sum_singleton]; unfold deltaW; simp [hlast]
  | succ m ih =>
      intro i hi
      have hlt : i.val + 1 < n := by omega
      let i' : Fin n := ⟨i.val + 1, hlt⟩
      have hsplit : (Finset.univ : Finset (Fin n)).filter (fun j => i.val ≤ j.val) =
          insert i ((Finset.univ : Finset (Fin n)).filter (fun j => i'.val ≤ j.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i', Fin.ext_iff]
        omega
      have hnot : i ∉ (Finset.univ : Finset (Fin n)).filter (fun j => i'.val ≤ j.val) := by
        simp [i']
      rw [hsplit, Finset.sum_insert hnot, ih i' (by simp [i']; omega)]
      unfold deltaW; simp [hlt, i']

noncomputable def weightedPrefEnt {n : Nat} (d : Fin n → ℝ) (ord : Equiv.Perm (Fin n))
    (μ : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ j : Fin n, deltaW d ord j * shannonEnt (marg (prefMap ord j) μ)

lemma continuous_weightedPrefEnt {n : Nat} (d : Fin n → ℝ) (ord : Equiv.Perm (Fin n)) :
    Continuous (weightedPrefEnt d ord) := by
  unfold weightedPrefEnt
  exact cont_finset_sum _ _ (fun j _ => by
    apply continuous_const.mul
    apply (continuous_shannonEnt (Fin n → Bool)).comp
    apply continuous_pi; intro b
    unfold marg
    exact cont_finset_sum _ _ (fun x _ => continuous_apply x))


/-- Summation by parts for weighted prefix entropy:
`weightedPrefEnt d ord μ = ∑ i : Fin n, d (ord i) * condEnt (fun x => x (ord i)) (prefPrevMap ord i) μ`. -/
lemma weightedPrefEnt_eq_sum_condEnt {n : Nat} (d : Fin n → ℝ) (ord : Equiv.Perm (Fin n))
    {μ : (Fin n → Bool) → ℝ} (hμ : μ ∈ probSimplex (Fin n → Bool)) :
    weightedPrefEnt d ord μ =
      ∑ i : Fin n, d (ord i) * condEnt (fun x => x (ord i)) (prefPrevMap ord i) μ := by
  -- Step 1: For every `j : Fin n`, `shannonEnt (marg (prefMap ord j) μ) = ∑_{i ≤ j} condEnt ...`!
  have htelesc : ∀ j : Fin n,
      shannonEnt (marg (prefMap ord j) μ) =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val ≤ j.val),
        condEnt (fun x => x (ord i)) (prefPrevMap ord i) μ := by
    -- Bijection between `(x (ord i), prefPrevMap ord i x)` and `prefMap ord i x`!
    have hstep_ent : ∀ i : Fin n,
        shannonEnt (marg (fun x => (x (ord i), prefPrevMap ord i x)) μ) =
        shannonEnt (marg (prefMap ord i) μ) := by
      intro i
      -- Embed via an `Equiv` on `Bool × (Fin n → Bool)`? Actually `(x (ord i), prefPrevMap ord i x)`
      -- determines `prefMap ord i x` AND vice versa on the support of `μ`!
      -- Even simpler: direct bijection between `(Bool × (Fin n → Bool))` and itself, or use
      -- `f1 x = (x (ord i), prefPrevMap ord i x)` vs `f2 x = prefMap ord i x`:
      -- Define `e : Bool × (Fin n → Bool) ≃ Bool × (Fin n → Bool)`? Wait: `prefMap ord i x`
      -- lives in `Fin n → Bool`, while `(x (ord i), prefPrevMap ord i x)` lives in `Bool × (Fin n → Bool)`.
      -- Just compare `shannonEnt` directly using `marg`!
      let φ : (Fin n → Bool) → Bool × (Fin n → Bool) := fun z =>
        (z i, fun r => if r = i then false else z r)
      have hcomp : ∀ x : Fin n → Bool, φ (prefMap ord i x) = (x (ord i), prefPrevMap ord i x) := by
        intro x; apply Prod.ext
        · simp [φ, prefMap]
        · funext r; dsimp [φ, prefMap, prefPrevMap]
          by_cases hr : r = i
          · subst hr; simp
          · have hne : r.val ≠ i.val := fun h => hr (Fin.ext h)
            have hiff : r.val ≤ i.val ↔ r.val < i.val := by omega
            simp [hr, hiff]
      have hφ_inj : Function.Injective (fun z : Fin n → Bool => (z i, fun r => if r = i then false else z r)) := by
        intro z₁ z₂ h
        have h1 : z₁ i = z₂ i := (Prod.mk.inj h).1
        have h2 := congrFun (Prod.mk.inj h).2
        funext r
        by_cases hr : r = i
        · subst hr; exact h1
        · simpa [hr] using h2 r
      -- Since `φ` is injective, `marg (φ ∘ prefMap) μ (φ z) = marg (prefMap) μ z`, and `0` outside `range φ`!
      unfold shannonEnt
      congr 1
      have hzero : ∀ p : Bool × (Fin n → Bool),
          p ∉ (Finset.univ : Finset (Fin n → Bool)).image φ →
          marg (fun x => (x (ord i), prefPrevMap ord i x)) μ p = 0 := by
        intro p hp
        unfold marg; rw [Finset.sum_filter]; apply Finset.sum_eq_zero; intro x _
        split_ifs with hx
        · exfalso; apply hp; rw [Finset.mem_image]
          exact ⟨prefMap ord i x, Finset.mem_univ _, (hcomp x).trans hx⟩
        · rfl
      rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin n → Bool)).image φ))]
      · rw [Finset.sum_image (fun z₁ _ z₂ _ h => hφ_inj h)]
        apply Finset.sum_congr rfl; intro z _
        have hm : marg (fun x => (x (ord i), prefPrevMap ord i x)) μ (φ z) = marg (prefMap ord i) μ z := by
          unfold marg; rw [Finset.sum_filter, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro x _
          by_cases hx : prefMap ord i x = z
          · have h1 : (x (ord i), prefPrevMap ord i x) = φ z := (hcomp x).symm.trans (congrArg φ hx)
            simp only [hx, h1, ↓reduceIte]
          · have h1 : (x (ord i), prefPrevMap ord i x) ≠ φ z := fun heq => hx (hφ_inj ((hcomp x).trans heq))
            simp only [hx, h1, ↓reduceIte]
        rw [hm]
      · intro p _ hp; simp [hzero p hp]
    -- Also at `i = 0`, `shannonEnt (marg (prefPrevMap ord 0) μ) = 0`!
    have hprev0 : ∀ i : Fin n, i.val = 0 → shannonEnt (marg (prefPrevMap ord i) μ) = 0 := by
      intro i hi
      have hconst : ∀ x : Fin n → Bool, prefPrevMap ord i x = fun _ => false := by
        intro x; funext r; unfold prefPrevMap; simp [hi]
      exact shannonEnt_marg_const (fun _ => false) (prefPrevMap ord i) hconst hμ
    -- And for `i.val > 0`, `prefPrevMap ord i = prefMap ord ⟨i.val - 1, _⟩`!
    -- Induction on `m = j.val`!
    intro j
    suffices hind : ∀ m : Nat, ∀ j' : Fin n, j'.val = m →
        shannonEnt (marg (prefMap ord j') μ) =
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val ≤ j'.val),
          condEnt (fun x => x (ord i)) (prefPrevMap ord i) μ from hind j.val j rfl
    intro m
    induction m with
    | zero =>
        intro j hj
        have hfilt : (Finset.univ : Finset (Fin n)).filter (fun i => i.val ≤ j.val) = {j} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_singleton]
        unfold condEnt; rw [hstep_ent j, hprev0 j hj, sub_zero]
    | succ m ih =>
        intro j hj
        let j' : Fin n := ⟨m, by omega⟩
        have hsplit : (Finset.univ : Finset (Fin n)).filter (fun i => i.val ≤ j.val) =
            insert j ((Finset.univ : Finset (Fin n)).filter (fun i => i.val ≤ j'.val)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j', Fin.ext_iff]; omega
        have hnot : j ∉ (Finset.univ : Finset (Fin n)).filter (fun i => i.val ≤ j'.val) := by
          simp [j', hj]
        rw [hsplit, Finset.sum_insert hnot, ← ih j' rfl]
        have hpeq : prefPrevMap ord j = prefMap ord j' := by
          funext x r; unfold prefPrevMap prefMap; simp [j', hj]
        unfold condEnt; rw [hstep_ent j, hpeq]; ring
  -- Step 2: Swap sums and use `sum_deltaW_ge`!
  unfold weightedPrefEnt
  simp_rw [htelesc, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  have h1 : ∑ j : Fin n, (if i.val ≤ j.val then deltaW d ord j * condEnt (fun x => x (ord i)) (prefPrevMap ord i) μ else 0) =
      (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i.val ≤ j.val), deltaW d ord j) *
        condEnt (fun x => x (ord i)) (prefPrevMap ord i) μ := by
    rw [Finset.sum_filter, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
  rw [h1, sum_deltaW_ge]

/-- Weighted Prefix-Entropy Gibbs objective `Ψ_obj(μ) = F_d(μ) - β * E_μ[W_viol]`. -/
noncomputable def gibbsObj {n : Nat} (d : Fin n → ℝ) (ord : Equiv.Perm (Fin n)) (β : ℝ)
    (W_viol : (Fin n → Bool) → ℝ) (μ : (Fin n → Bool) → ℝ) : ℝ :=
  weightedPrefEnt d ord μ - β * ∑ x : Fin n → Bool, μ x * W_viol x

lemma continuous_gibbsObj {n : Nat} (d : Fin n → ℝ) (ord : Equiv.Perm (Fin n)) (β : ℝ)
    (W_viol : (Fin n → Bool) → ℝ) : Continuous (gibbsObj d ord β W_viol) := by
  unfold gibbsObj
  exact (continuous_weightedPrefEnt d ord).sub
    (continuous_const.mul (cont_finset_sum _ _ (fun x _ => (continuous_apply x).mul continuous_const)))

lemma exists_gibbs_max {n : Nat} (d : Fin n → ℝ) (ord : Equiv.Perm (Fin n)) (β : ℝ)
    (W_viol : (Fin n → Bool) → ℝ) :
    ∃ μ ∈ probSimplex (Fin n → Bool), IsMaxOn (gibbsObj d ord β W_viol) (probSimplex (Fin n → Bool)) μ :=
  (isCompact_probSimplex (Fin n → Bool)).exists_isMaxOn (probSimplex_nonempty (Fin n → Bool))
    (continuous_gibbsObj d ord β W_viol).continuousOn

/-- Canonical maximizer `optDist` chosen deterministically from `(d, ord, β, W_viol)`. -/
noncomputable def optDist {n : Nat} (d : Fin n → ℝ) (ord : Equiv.Perm (Fin n)) (β : ℝ)
    (W_viol : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  (exists_gibbs_max d ord β W_viol).choose

lemma optDist_mem {n : Nat} (d : Fin n → ℝ) (ord : Equiv.Perm (Fin n)) (β : ℝ)
    (W_viol : (Fin n → Bool) → ℝ) :
    optDist d ord β W_viol ∈ probSimplex (Fin n → Bool) :=
  (exists_gibbs_max d ord β W_viol).choose_spec.1

lemma optDist_isMax {n : Nat} (d : Fin n → ℝ) (ord : Equiv.Perm (Fin n)) (β : ℝ)
    (W_viol : (Fin n → Bool) → ℝ) {μ : (Fin n → Bool) → ℝ} (hμ : μ ∈ probSimplex (Fin n → Bool)) :
    gibbsObj d ord β W_viol μ ≤ gibbsObj d ord β W_viol (optDist d ord β W_viol) :=
  (exists_gibbs_max d ord β W_viol).choose_spec.2 hμ

/-- **EXACT FINITE-STEP WEIGHTED PREFIX-ENTROPY BREGMAN DROP (ZERO CALCULUS!)**:
Let `μ* = optDist d ord β W_0` and `ν* = optDist d ord β (W_0 + Δ)`.
If `d (ord ·)` is nonnegative and nonincreasing, `c = d (ord i) > 0`, `β ≥ 0`, and `Δ` depends ONLY
on the prefix `prefMap ord i`:
`-c * Real.log (∑ x, μ* x * Real.exp (-(β / c) * Δ x)) ≤ gibbsObj W_0 μ* - gibbsObj (W_0 + Δ) ν*`! -/
theorem weightedPrefix_bregman_drop {n : Nat} {d : Fin n → ℝ} {ord : Equiv.Perm (Fin n)}
    (hd0 : ∀ u, 0 ≤ d u) (hdec : ∀ a b : Fin n, a.val ≤ b.val → d (ord b) ≤ d (ord a))
    {β : ℝ} (_hβ : 0 ≤ β) (W_0 Δ : (Fin n → Bool) → ℝ) {i : Fin n} (hci : 0 < d (ord i))
    (hΔ_pref : ∀ x y : Fin n → Bool, prefMap ord i x = prefMap ord i y → Δ x = Δ y) :
    -d (ord i) * Real.log (∑ x : Fin n → Bool, optDist d ord β W_0 x * Real.exp (-(β / d (ord i)) * Δ x)) ≤
      gibbsObj d ord β W_0 (optDist d ord β W_0) -
        gibbsObj d ord β (fun x => W_0 x + Δ x) (optDist d ord β (fun x => W_0 x + Δ x)) := by
  set μstar := optDist d ord β W_0
  set νstar := optDist d ord β (fun x => W_0 x + Δ x)
  have hμ : μstar ∈ probSimplex (Fin n → Bool) := optDist_mem d ord β W_0
  have hν : νstar ∈ probSimplex (Fin n → Bool) := optDist_mem d ord β (fun x => W_0 x + Δ x)
  set c := d (ord i)
  set Ψ0 := gibbsObj d ord β W_0 μstar
  set Ψ1 := gibbsObj d ord β (fun x => W_0 x + Δ x) νstar
  -- Factor `Δ` through `prefMap ord i`!
  let Δi : (Fin n → Bool) → ℝ := fun z =>
    if h : ∃ x : Fin n → Bool, prefMap ord i x = z then Δ h.choose else 0
  have hΔi_eq : ∀ x : Fin n → Bool, Δi (prefMap ord i x) = Δ x := by
    intro x
    have hex : ∃ y : Fin n → Bool, prefMap ord i y = prefMap ord i x := ⟨x, rfl⟩
    dsimp only [Δi]; simp only [hex, ↓reduceDIte]
    exact hΔ_pref _ _ hex.choose_spec
  -- Step 1: For EVERY `t ∈ (0, 1)`, prove `-c * log (E_{μ_t}[exp(-(β/c) Δ)]) ≤ Ψ0 - Ψ1`!
  have hfor_t : ∀ t : ℝ, 0 < t → t < 1 →
      -c * Real.log (∑ x : Fin n → Bool, ((1 - t) * μstar x + t * νstar x) * Real.exp (-(β / c) * Δ x)) ≤
      Ψ0 - Ψ1 := by
    intro t ht0 ht1
    let μt : (Fin n → Bool) → ℝ := fun x => (1 - t) * μstar x + t * νstar x
    have hμt : μt ∈ probSimplex (Fin n → Bool) := probSimplex_convex hμ hν (le_of_lt ht0) (le_of_lt ht1)
    have hopt : gibbsObj d ord β W_0 μt ≤ Ψ0 := optDist_isMax d ord β W_0 hμt
    -- Expand `gibbsObj W_0 μt - (1 - t) * Ψ0 - t * Ψ1 ≤ t * (Ψ0 - Ψ1)`!
    have hlin : (weightedPrefEnt d ord μt - (1 - t) * weightedPrefEnt d ord μstar - t * weightedPrefEnt d ord νstar) +
        t * (β * ∑ x : Fin n → Bool, νstar x * Δ x) ≤ t * (Ψ0 - Ψ1) := by
      have hW_lin : ∑ x : Fin n → Bool, μt x * W_0 x =
          (1 - t) * (∑ x : Fin n → Bool, μstar x * W_0 x) + t * (∑ x : Fin n → Bool, νstar x * W_0 x) := by
        unfold μt; simp_rw [add_mul, mul_assoc]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hW1_split : ∑ x : Fin n → Bool, νstar x * (W_0 x + Δ x) =
          (∑ x : Fin n → Bool, νstar x * W_0 x) + (∑ x : Fin n → Bool, νstar x * Δ x) := by
        simp_rw [mul_add]; rw [Finset.sum_add_distrib]
      dsimp only [Ψ0, Ψ1] at hopt ⊢; unfold gibbsObj at hopt ⊢; dsimp only at hopt ⊢
      rw [hW_lin] at hopt
      rw [hW1_split]
      have h1 : β * ((1 - t) * ∑ x, μstar x * W_0 x + t * ∑ x, νstar x * W_0 x) =
          (1 - t) * (β * ∑ x, μstar x * W_0 x) + t * (β * ∑ x, νstar x * W_0 x) := by ring
      have h2 : t * (weightedPrefEnt d ord μstar - β * ∑ x, μstar x * W_0 x -
          (weightedPrefEnt d ord νstar - β * (∑ x, νstar x * W_0 x + ∑ x, νstar x * Δ x))) =
          t * weightedPrefEnt d ord μstar - t * weightedPrefEnt d ord νstar -
          t * (β * ∑ x, μstar x * W_0 x) + t * (β * ∑ x, νstar x * W_0 x) + t * (β * ∑ x, νstar x * Δ x) := by ring
      have h3 : (1 - t) * weightedPrefEnt d ord μstar = weightedPrefEnt d ord μstar - t * weightedPrefEnt d ord μstar := by ring
      have h4 : (1 - t) * (β * ∑ x, μstar x * W_0 x) = β * ∑ x, μstar x * W_0 x - t * (β * ∑ x, μstar x * W_0 x) := by ring
      linarith
    -- Lower bound the entropy convexity gap by `t * c * klDiv (marg_i ν*) (marg_i μ_t)`!
    have hent_gap :
        t * (c * klDiv (marg (prefMap ord i) νstar) (marg (prefMap ord i) μt)) ≤
        weightedPrefEnt d ord μt - (1 - t) * weightedPrefEnt d ord μstar - t * weightedPrefEnt d ord νstar := by
      unfold weightedPrefEnt
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have hterm_ge : ∀ j : Fin n,
          (if i.val ≤ j.val then t * deltaW d ord j * klDiv (marg (prefMap ord i) νstar) (marg (prefMap ord i) μt) else 0) ≤
          deltaW d ord j * shannonEnt (marg (prefMap ord j) μt) -
            (1 - t) * (deltaW d ord j * shannonEnt (marg (prefMap ord j) μstar)) -
            t * (deltaW d ord j * shannonEnt (marg (prefMap ord j) νstar)) := by
        intro j
        have hδ0 : 0 ≤ deltaW d ord j := deltaW_nonneg hd0 hdec j
        have hm_mix : marg (prefMap ord j) μt =
            fun b => (1 - t) * marg (prefMap ord j) μstar b + t * marg (prefMap ord j) νstar b := by
          funext b; unfold marg μt
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hμj := marg_mem_probSimplex (prefMap ord j) hμ
        have hνj := marg_mem_probSimplex (prefMap ord j) hν
        have hμtj := marg_mem_probSimplex (prefMap ord j) hμt
        have hmix := shannonEnt_mix_eq_kl hμj hνj ht0 ht1
        rw [← hm_mix] at hmix
        have hkl1 : 0 ≤ klDiv (marg (prefMap ord j) μstar) (marg (prefMap ord j) μt) := by
          apply klDiv_nonneg hμj hμtj
          intro b hb; rw [hm_mix]
          have hp_pos : 0 < marg (prefMap ord j) μstar b := lt_of_le_of_ne (hμj.1 b) (Ne.symm hb)
          nlinarith [hνj.1 b]
        have hkl2 : 0 ≤ klDiv (marg (prefMap ord j) νstar) (marg (prefMap ord j) μt) := by
          apply klDiv_nonneg hνj hμtj
          intro b hb; rw [hm_mix]
          have hq_pos : 0 < marg (prefMap ord j) νstar b := lt_of_le_of_ne (hνj.1 b) (Ne.symm hb)
          nlinarith [hμj.1 b]
        have hfactor :
            deltaW d ord j * shannonEnt (marg (prefMap ord j) μt) -
              (1 - t) * (deltaW d ord j * shannonEnt (marg (prefMap ord j) μstar)) -
              t * (deltaW d ord j * shannonEnt (marg (prefMap ord j) νstar)) =
            deltaW d ord j * ((1 - t) * klDiv (marg (prefMap ord j) μstar) (marg (prefMap ord j) μt) +
              t * klDiv (marg (prefMap ord j) νstar) (marg (prefMap ord j) μt)) := by
          linarith [congrArg (deltaW d ord j * ·) hmix]
        rw [hfactor]
        split_ifs with hij
        · -- `i ≤ j`: `prefMap ord i` factors through `prefMap ord j`!
          let proj : (Fin n → Bool) → (Fin n → Bool) := fun z r => if r.val ≤ i.val then z r else false
          have hproj_eq : prefMap ord i = fun x => proj (prefMap ord j x) := by
            funext x r; unfold proj prefMap
            by_cases hri : r.val ≤ i.val
            · have hrj : r.val ≤ j.val := le_trans hri hij
              simp [hri, hrj]
            · simp [hri]
          have hdpi : klDiv (marg (prefMap ord i) νstar) (marg (prefMap ord i) μt) ≤
              klDiv (marg (prefMap ord j) νstar) (marg (prefMap ord j) μt) := by
            rw [hproj_eq, show marg (fun x => proj (prefMap ord j x)) νstar = marg proj (marg (prefMap ord j) νstar) from
              funext (marg_comp proj (prefMap ord j) νstar),
              show marg (fun x => proj (prefMap ord j x)) μt = marg proj (marg (prefMap ord j) μt) from
              funext (marg_comp proj (prefMap ord j) μt)]
            apply klDiv_pushforward_le proj hνj hμtj
            intro b hb; rw [hm_mix]
            have hq_pos : 0 < marg (prefMap ord j) νstar b := lt_of_le_of_ne (hνj.1 b) (Ne.symm hb)
            nlinarith [hμj.1 b]
          have h1 : t * klDiv (marg (prefMap ord i) νstar) (marg (prefMap ord i) μt) ≤
              (1 - t) * klDiv (marg (prefMap ord j) μstar) (marg (prefMap ord j) μt) +
                t * klDiv (marg (prefMap ord j) νstar) (marg (prefMap ord j) μt) := by nlinarith
          have h2 := mul_le_mul_of_nonneg_left h1 hδ0
          linarith
        · exact mul_nonneg hδ0 (by nlinarith)
      have hsum_ge := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => hterm_ge j)
      have hlhs_eq : ∑ j : Fin n,
          (if i.val ≤ j.val then t * deltaW d ord j * klDiv (marg (prefMap ord i) νstar) (marg (prefMap ord i) μt) else 0) =
          t * (c * klDiv (marg (prefMap ord i) νstar) (marg (prefMap ord i) μt)) := by
        rw [← Finset.sum_filter]
        have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i.val ≤ j.val),
            t * deltaW d ord j * klDiv (marg (prefMap ord i) νstar) (marg (prefMap ord i) μt) =
            deltaW d ord j * (t * klDiv (marg (prefMap ord i) νstar) (marg (prefMap ord i) μt)) := by
          intro j _; ring
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, sum_deltaW_ge]; ring
      linarith
    -- Cancel `t > 0` and apply Donsker-Varadhan!
    have hdiv : c * klDiv (marg (prefMap ord i) νstar) (marg (prefMap ord i) μt) +
        β * ∑ x : Fin n → Bool, νstar x * Δ x ≤ Ψ0 - Ψ1 := by
      have hcomb : t * (c * klDiv (marg (prefMap ord i) νstar) (marg (prefMap ord i) μt) +
          β * ∑ x : Fin n → Bool, νstar x * Δ x) ≤ t * (Ψ0 - Ψ1) := by linarith
      exact le_of_mul_le_mul_left hcomb ht0
    have hdv := donsker_varadhan
      (marg_mem_probSimplex (prefMap ord i) hν)
      (marg_mem_probSimplex (prefMap ord i) hμt)
      (by
        intro b hb
        have hm_mix : marg (prefMap ord i) μt b =
            (1 - t) * marg (prefMap ord i) μstar b + t * marg (prefMap ord i) νstar b := by
          unfold marg μt; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hm_mix]
        have hq_pos : 0 < marg (prefMap ord i) νstar b :=
          lt_of_le_of_ne (marg_nonneg _ hν.1 b) (Ne.symm hb)
        nlinarith [marg_nonneg (prefMap ord i) hμ.1 b])
      hci (fun z => β * Δi z)
    have hE1 : ∑ z : Fin n → Bool, marg (prefMap ord i) νstar z * (β * Δi z) =
        β * ∑ x : Fin n → Bool, νstar x * Δ x := by
      rw [sum_marg_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _; rw [hΔi_eq x]; ring
    have hE2 : ∑ z : Fin n → Bool, marg (prefMap ord i) μt z * Real.exp (-(β * Δi z) / c) =
        ∑ x : Fin n → Bool, μt x * Real.exp (-(β / c) * Δ x) := by
      rw [sum_marg_mul]
      apply Finset.sum_congr rfl; intro x _
      rw [hΔi_eq x]; congr 2; ring
    rw [hE1, hE2] at hdv
    linarith
  -- Step 2: Take the limit along `t_k = 1 / (k + 2 : ℝ) → 0` using continuity of `Real.log`!
  let Z : ℝ → ℝ := fun t => ∑ x : Fin n → Bool, ((1 - t) * μstar x + t * νstar x) * Real.exp (-(β / c) * Δ x)
  have hZ0_pos : 0 < Z 0 := by
    have h0 : Z 0 = ∑ x : Fin n → Bool, μstar x * Real.exp (-(β / c) * Δ x) := by
      dsimp [Z]; apply Finset.sum_congr rfl; intro x _; ring
    rw [h0]
    have hex : ∃ x : Fin n → Bool, 0 < μstar x := by
      by_contra hall; push Not at hall
      have hs0 : ∑ x : Fin n → Bool, μstar x = 0 := Finset.sum_eq_zero (fun x _ => le_antisymm (hall x) (hμ.1 x))
      linarith [hμ.2]
    rcases hex with ⟨x0, hx0⟩
    exact lt_of_lt_of_le (mul_pos hx0 (Real.exp_pos _))
      (Finset.single_le_sum (fun x _ => mul_nonneg (hμ.1 x) (le_of_lt (Real.exp_pos _))) (Finset.mem_univ x0))
  have hZ_cont : Continuous Z :=
    cont_finset_sum _ _ (fun x _ =>
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).mul continuous_const)
  have ht_lim : Filter.Tendsto (fun k : Nat => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds (0 : ℝ)) := by
    have h1 : Filter.Tendsto (fun k : Nat => ((k : ℝ) + 2)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop
    exact (tendsto_inv_atTop_zero.comp h1).congr (fun k => by simp [one_div])
  have hf_lim : Filter.Tendsto (fun k : Nat => -c * Real.log (Z (1 / ((k : ℝ) + 2)))) Filter.atTop
      (nhds (-c * Real.log (Z 0))) := by
    have hlog_at : ContinuousAt (fun t : ℝ => -c * Real.log (Z t)) 0 :=
      continuousAt_const.mul ((Real.continuousAt_log (ne_of_gt hZ0_pos)).comp hZ_cont.continuousAt)
    exact hlog_at.tendsto.comp ht_lim
  have hle_seq : ∀ k : Nat, -c * Real.log (Z (1 / ((k : ℝ) + 2))) ≤ Ψ0 - Ψ1 := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have ht0 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := div_pos one_pos hk_pos
    have ht1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hk_pos]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hfor_t _ ht0 ht1
  have hlim_le : -c * Real.log (Z 0) ≤ Ψ0 - Ψ1 :=
    le_of_tendsto hf_lim (Filter.Eventually.of_forall hle_seq)
  have hZ0_eq : Z 0 = ∑ x : Fin n → Bool, μstar x * Real.exp (-(β / c) * Δ x) := by
    dsimp [Z]; apply Finset.sum_congr rfl; intro x _; ring
  rw [hZ0_eq] at hlim_le
  exact hlim_le


/- ========================================================================= -/
/- proofs/dev/Part4b_ScaleGibbsCore.lean -/
/- ========================================================================= -/




/-! ### Part 4b: Model-3 Weighted Prefix-Entropy Gibbs (`algScaleGibbs`), Exact Marginal Law, and Step 2 Upper Bound -/

/-- Explicit parameters for `algScaleGibbs`. -/
noncomputable def α_sg : ℝ := 1 / 100000
noncomputable def γ_sg : ℝ := 1 / 100000
noncomputable def η_sg : ℝ := 1 / 1000
noncomputable def M_sg : ℝ := 30
noncomputable def β_sg : ℝ := 30000000
def N0_sg : Nat := 50000
def k0_sg (n : Nat) : Nat := n / 200
def k1_sg (n : Nat) : Nat := n / 2

lemma exp_neg_four_le : Real.exp (-4 : ℝ) ≤ 1 / 16 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (16 : ℝ) ≤ Real.exp 4 := by
    have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow; exact hpow
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h4

lemma exp_neg_thirty_le : Real.exp (-30 : ℝ) ≤ 1 / 1000000000 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h30 : (1000000000 : ℝ) ≤ Real.exp 30 := by
    have hpow : (2 : ℝ) ^ 30 ≤ (Real.exp 1) ^ 30 := pow_le_pow_left₀ (by norm_num) h1 30
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow; linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h30

lemma k0_sg_pos {n : Nat} (hn : N0_sg ≤ n) : 0 < k0_sg n := by
  unfold k0_sg N0_sg at *; omega

lemma k0_sg_lt_k1_sg {n : Nat} (hn : N0_sg ≤ n) : k0_sg n < k1_sg n := by
  unfold k0_sg k1_sg N0_sg at *; omega

lemma k1_sg_lt_n {n : Nat} (hn : N0_sg ≤ n) : k1_sg n < n := by
  unfold k1_sg N0_sg at *; omega

lemma n_sub_one_div_k0_le {n : Nat} (hn : N0_sg ≤ n) :
    ((n : ℝ) - 1) / (k0_sg n : ℝ) ≤ 201 := by
  have hk0_pos : (0 : ℝ) < (k0_sg n : ℝ) := Nat.cast_pos.mpr (k0_sg_pos hn)
  rw [div_le_iff₀ hk0_pos]
  have hnat : n ≤ 201 * k0_sg n := by unfold k0_sg N0_sg at *; omega
  have hr : (n : ℝ) ≤ 201 * (k0_sg n : ℝ) := by exact_mod_cast hnat
  linarith

lemma k0_div_n_le {n : Nat} (hn : N0_sg ≤ n) :
    (k0_sg n : ℝ) / (n : ℝ) ≤ 1 / 200 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by unfold N0_sg at hn; omega : 0 < n)
  rw [div_le_div_iff₀ hn_pos (by norm_num)]
  have hnat : 200 * k0_sg n ≤ n := by unfold k0_sg; omega
  have hr : 200 * (k0_sg n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
  linarith

/-! ### Frozen Degree Estimate `dhat`, Canonical Decreasing Order `ordOf`, and Prefix Violation `W_viol_H` -/

noncomputable def degIn {n : Nat} (φ : WCNF n) (S : Finset (Fin n)) (v : Fin n) : ℝ :=
  ∑ u ∈ S, wNet φ v u

lemma degIn_nonneg {n : Nat} (φ : WCNF n) (S : Finset (Fin n)) (v : Fin n) : 0 ≤ degIn φ S v :=
  Finset.sum_nonneg (fun u _ => wNet_nonneg φ v u)

lemma degIn_le_degW {n : Nat} (φ : WCNF n) (S : Finset (Fin n)) (v : Fin n) :
    degIn φ S v ≤ degW φ v :=
  Finset.sum_le_univ_sum_of_nonneg (fun u => wNet_nonneg φ v u)

noncomputable def dhat {n : Nat} (φ : WCNF n) (S0 : Finset (Fin n)) (v : Fin n) : ℝ :=
  if v ∈ S0 then degW φ v else (((n : ℝ) - 1) / (k0_sg n : ℝ)) * degIn φ S0 v

lemma dhat_nonneg {n : Nat} (hn : N0_sg ≤ n) (φ : WCNF n) (S0 : Finset (Fin n)) (v : Fin n) :
    0 ≤ dhat φ S0 v := by
  unfold dhat
  split_ifs
  · exact degW_nonneg φ v
  · have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by unfold N0_sg at hn; omega : 1 ≤ n)
      linarith
    exact mul_nonneg (div_nonneg hn1 (Nat.cast_nonneg _)) (degIn_nonneg φ S0 v)

/-- Canonical decreasing ordering of `Fin n` by `d : Fin n → ℝ`, using `Tuple.sort` on `OrderDual ℝ`! -/
noncomputable def ordOf {n : Nat} (d : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun u : Fin n => OrderDual.toDual (d u))

lemma ordOf_antitone {n : Nat} (d : Fin n → ℝ) {i j : Fin n} (hij : i.val ≤ j.val) :
    d (ordOf d j) ≤ d (ordOf d i) := by
  have hmono := Tuple.monotone_sort (fun u : Fin n => OrderDual.toDual (d u))
  exact hmono (show i ≤ j from hij)

/-- Violated simple 2-clause weight among edges with at least one endpoint in `V1`. -/
noncomputable def W_viol_H {n : Nat} (φ : WCNF n) (V1 : Finset (Fin n)) (z : Fin n → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
    if (u ∈ V1 ∨ v ∈ V1) ∧ (z u != z v) ≠ tau φ u v then wNet φ u v else 0

/-- Total simple 2-clause weight strictly inside `V1ᶜ × V1ᶜ`. -/
noncomputable def W_E22 {n : Nat} (φ : WCNF n) (V1 : Finset (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, if u ∉ V1 ∧ v ∉ V1 then wNet φ u v else 0

/-- Violated simple 2-clause weight strictly inside `V1ᶜ × V1ᶜ`. -/
noncomputable def W_viol_E22 {n : Nat} (φ : WCNF n) (V1 : Finset (Fin n)) (z : Fin n → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
    if u ∉ V1 ∧ v ∉ V1 ∧ (z u != z v) ≠ tau φ u v then wNet φ u v else 0

lemma W_viol_H_mono {n : Nat} (φ : WCNF n) {V1 V2 : Finset (Fin n)} (hsub : V1 ⊆ V2) (z : Fin n → Bool) :
    W_viol_H φ V1 z ≤ W_viol_H φ V2 z := by
  unfold W_viol_H
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro u _
  apply Finset.sum_le_sum; intro v _
  by_cases h1 : (u ∈ V1 ∨ v ∈ V1) ∧ (z u != z v) ≠ tau φ u v
  · have h2 : (u ∈ V2 ∨ v ∈ V2) ∧ (z u != z v) ≠ tau φ u v :=
      ⟨h1.1.elim (fun hu => Or.inl (hsub hu)) (fun hv => Or.inr (hsub hv)), h1.2⟩
    simp only [h1, h2]; exact le_rfl
  · simp only [h1, ↓reduceIte]; split_ifs; exact wNet_nonneg φ u v; exact le_rfl

lemma W_viol_H_univ {n : Nat} (φ : WCNF n) (z : Fin n → Bool) :
    W_viol_H φ Finset.univ z = violSimple φ z := by
  unfold W_viol_H violSimple
  congr 1; apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  by_cases h : (z u != z v) = tau φ u v <;> simp [h]

lemma W_viol_H_nonneg {n : Nat} (φ : WCNF n) (V1 : Finset (Fin n)) (z : Fin n → Bool) :
    0 ≤ W_viol_H φ V1 z := by
  unfold W_viol_H
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg; intro u _
  apply Finset.sum_nonneg; intro v _
  split_ifs; exact wNet_nonneg φ u v; exact le_rfl

/-- Online observability of `dhat` and `W_viol_H` at step `t` when `S0, V1 ⊆ {π 0, ..., π t}`! -/
lemma dhat_revealed_eq {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) {t : Fin n}
    {S0 : Finset (Fin n)} (hS0 : ∀ u ∈ S0, (π.symm u).val ≤ t.val) :
    dhat (revealed φ π t.val) S0 = dhat φ S0 := by
  funext v; unfold dhat degW degIn
  split_ifs with hv
  · apply Finset.sum_congr rfl; intro u _
    exact wNet_revealed_eq φ π (Or.inl (hS0 v hv))
  · congr 1; apply Finset.sum_congr rfl; intro u hu
    exact wNet_revealed_eq φ π (Or.inr (hS0 u hu))

lemma W_viol_H_revealed_eq {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) {t : Fin n}
    {V1 : Finset (Fin n)} (hV1 : ∀ u ∈ V1, (π.symm u).val ≤ t.val) :
    W_viol_H (revealed φ π t.val) V1 = W_viol_H φ V1 := by
  funext z; unfold W_viol_H
  congr 1; apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  by_cases huv : u ∈ V1 ∨ v ∈ V1
  · have hmem : (π.symm u).val ≤ t.val ∨ (π.symm v).val ≤ t.val :=
      huv.elim (fun hu => Or.inl (hV1 u hu)) (fun hv => Or.inr (hV1 v hv))
    rw [tau_revealed_eq φ π hmem, wNet_revealed_eq φ π hmem]
  · simp [huv]

/-- Exact prefix vertex set `{π 0, ..., π (k - 1)}`. -/
def prefSet {n : Nat} (π : Equiv.Perm (Fin n)) (k : Nat) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun u => (π.symm u).val < k)

lemma prefSet_eq_histOf_toFinset {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool)
    {k : Nat} (hk : k ≤ n) :
    ((histOf π x k).map Prod.fst).toFinset = prefSet π k := by
  ext u; simp [prefSet, mem_histOf_map_fst π x hk]

lemma histOf_take_eq {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool)
    {j k : Nat} (hjk : j ≤ k) :
    (histOf π x k).take j = histOf π x j := histOf_take π x hjk

/-! ### Sequential Conditional Sampling Algorithm `scaleGibbsFixed` and `algScaleGibbs` -/

def matchesTail {n : Nat} (h_tail : List (Fin n × Bool)) (z : Fin n → Bool) : Prop :=
  ∀ p ∈ h_tail, z p.1 = p.2

/-- Conditional probability of setting `v = true` given target distribution `μ` and tail history `h_tail`. -/
noncomputable def condSampleProb {n : Nat} (μ : (Fin n → Bool) → ℝ)
    (h_tail : List (Fin n × Bool)) (v : Fin n) : ℝ :=
  let Z_cur := ∑ z : Fin n → Bool, if matchesTail h_tail z then μ z else 0
  let Z_true := ∑ z : Fin n → Bool, if matchesTail h_tail z ∧ z v = true then μ z else 0
  if Z_cur = 0 then (1 / 2 : ℝ) else Z_true / Z_cur

lemma condSampleProb_nonneg {n : Nat} {μ : (Fin n → Bool) → ℝ} (hμ : ∀ z, 0 ≤ μ z)
    (h_tail : List (Fin n × Bool)) (v : Fin n) : 0 ≤ condSampleProb μ h_tail v := by
  unfold condSampleProb; dsimp only
  split_ifs
  · norm_num
  · apply div_nonneg <;> (apply Finset.sum_nonneg; intro z _; split_ifs; exact hμ z; exact le_rfl)

lemma condSampleProb_le_one {n : Nat} {μ : (Fin n → Bool) → ℝ} (hμ : ∀ z, 0 ≤ μ z)
    (h_tail : List (Fin n × Bool)) (v : Fin n) : condSampleProb μ h_tail v ≤ 1 := by
  unfold condSampleProb; dsimp only
  split_ifs with h0
  · norm_num
  · have hZ_nn : 0 ≤ ∑ z : Fin n → Bool, if matchesTail h_tail z then μ z else 0 :=
      Finset.sum_nonneg (fun z _ => by split_ifs; exact hμ z; exact le_rfl)
    have hZ_pos : 0 < ∑ z : Fin n → Bool, if matchesTail h_tail z then μ z else 0 :=
      lt_of_le_of_ne hZ_nn (Ne.symm h0)
    rw [div_le_one hZ_pos]
    apply Finset.sum_le_sum; intro z _
    by_cases hm : matchesTail h_tail z
    · simp only [hm, true_and, ↓reduceIte]; split_ifs; exact le_rfl; exact hμ z
    · simp only [hm, false_and, ↓reduceIte]; exact le_rfl

/-- Fixed-`k` Model-3 Gibbs raw algorithm:
- If `n < N0_sg` or `t < k`: output `1 / 2` (fair coin).
- If `N0_sg ≤ n` and `k ≤ t`: reconstruct `S0` (first `k0_sg n` vertices), `V1` (first `k` vertices),
  `d := dhat ψ S0`, `ord := ordOf d`, `μ := optDist d ord β_sg (W_viol_H ψ V1)`, and sample conditionally
  on `h.drop k`! -/
noncomputable def scaleGibbsFixed (k : Nat) : RandOnlineAlg where
  prob n t v ψ h :=
    if N0_sg ≤ n ∧ k ≤ t then
      let S0 := ((h.take (k0_sg n)).map Prod.fst).toFinset
      let V1 := ((h.take k).map Prod.fst).toFinset
      let d := dhat ψ S0
      let ord := ordOf d
      let μ := optDist d ord β_sg (W_viol_H ψ V1)
      condSampleProb μ (h.drop k) v
    else (1 / 2 : ℝ)
  prob_nonneg n t v ψ h := by
    dsimp only; split_ifs
    · exact condSampleProb_nonneg (optDist_mem _ _ _ _).1 _ _
    · norm_num
  prob_le_one n t v ψ h := by
    dsimp only; split_ifs
    · exact condSampleProb_le_one (optDist_mem _ _ _ _).1 _ _
    · norm_num

/-- Uniform mixture over `k ∈ [k0_sg n, k1_sg n)` for `n ≥ N0_sg` (and fair coins for `n < N0_sg`). -/
noncomputable def scaleGibbsRaw : RandOnlineAlg :=
  mixAlgN
    (ι := fun n => Fin (max 1 (k1_sg n - k0_sg n)))
    (fun n _ => (1 : ℝ) / ((max 1 (k1_sg n - k0_sg n) : Nat) : ℝ))
    (fun n _ => by positivity)
    (fun n i => if N0_sg ≤ n then scaleGibbsFixed (k0_sg n + i.val) else algRand)

/-- Symmetrized Model-3 Weighted Prefix-Entropy Gibbs algorithm `algScaleGibbs`. -/
noncomputable def algScaleGibbs : RandOnlineAlg := symmetrize scaleGibbsRaw

/-- Exact `runProb` formula for `scaleGibbsFixed k` (when `N0_sg ≤ n` and `k0_sg n ≤ k ≤ n`)! -/
lemma runProb_scaleGibbsFixed_eq {n : Nat} (hn : N0_sg ≤ n) {k : Nat}
    (hk0 : k0_sg n ≤ k) (hkn : k ≤ n)
    (φ : WCNF n) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    let S0 := prefSet π (k0_sg n)
    let V1 := prefSet π k
    let μ := optDist (dhat φ S0) (ordOf (dhat φ S0)) β_sg (W_viol_H φ V1)
    runProb (scaleGibbsFixed k) φ π x =
      ((1 / 2 : ℝ) ^ k) *
        ∑ z : Fin n → Bool, if (∀ u : Fin n, k ≤ (π.symm u).val → z u = x u) then μ z else 0 := by
  dsimp only
  set S0 := prefSet π (k0_sg n)
  set V1 := prefSet π k
  set μ := optDist (dhat φ S0) (ordOf (dhat φ S0)) β_sg (W_viol_H φ V1)
  have hμ : μ ∈ probSimplex (Fin n → Bool) := optDist_mem _ _ _ _
  -- Step 1: Split `∏ t : Fin n, stepProb` into `t < k` and `k ≤ t`!
  unfold runProb
  have hsplit : (∏ t : Fin n, stepProb (scaleGibbsFixed k) φ π t x) =
      (∏ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t => t.val < k), stepProb (scaleGibbsFixed k) φ π t x) *
      (∏ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t => k ≤ t.val), stepProb (scaleGibbsFixed k) φ π t x) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin n => t.val < k)]
    congr 1; apply Finset.prod_congr _ (fun _ _ => rfl); ext t; simp [not_lt]
  rw [hsplit]
  -- Prefix product over `t < k` is `(1 / 2) ^ k`!
  have hpref : (∏ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t => t.val < k),
      stepProb (scaleGibbsFixed k) φ π t x) = (1 / 2 : ℝ) ^ k := by
    have hval : ∀ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t => t.val < k),
        stepProb (scaleGibbsFixed k) φ π t x = (1 / 2 : ℝ) := by
      intro t ht
      have hlt : t.val < k := (Finset.mem_filter.mp ht).2
      have hnot : ¬ (N0_sg ≤ n ∧ k ≤ t.val) := by omega
      unfold stepProb scaleGibbsFixed; dsimp only
      simp only [hnot, ↓reduceIte]
      cases x (π t) <;> norm_num
    rw [Finset.prod_congr rfl hval, Finset.prod_const]
    have hcard : ((Finset.univ : Finset (Fin n)).filter (fun t => t.val < k)).card = k := by
      have hbij : ((Finset.univ : Finset (Fin n)).filter (fun t => t.val < k)).card = (Finset.range k).card :=
        Finset.card_bij (fun t _ => t.val)
          (fun t ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
          (fun t₁ _ t₂ _ h => Fin.ext h)
          (fun j hj => ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hkn⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    rw [hcard]
  rw [hpref]; congr 1
  -- Step 2: Telescoping product over `k ≤ t < m` equals `P(m)` for all `k ≤ m ≤ n`!
  let P : Nat → ℝ := fun m =>
    ∑ z : Fin n → Bool, if (∀ j : Fin n, k ≤ j.val → j.val < m → z (π j) = x (π j)) then μ z else 0
  have hmatches : ∀ t : Fin n, k ≤ t.val → ∀ z : Fin n → Bool,
      matchesTail ((histOf π x t.val).drop k) z ↔ ∀ j : Fin n, k ≤ j.val → j.val < t.val → z (π j) = x (π j) := by
    intro t hkt z
    unfold matchesTail
    constructor
    · intro hm j hkj hjt
      apply hm (π j, x (π j))
      rw [List.mem_iff_getElem]
      have hlen : ((histOf π x t.val).drop k).length = t.val - k := by
        rw [List.length_drop, histOf_length π x (le_of_lt t.isLt)]
      refine ⟨j.val - k, by omega, ?_⟩
      rw [List.getElem_drop]
      have hidx : k + (j.val - k) = j.val := by omega
      have hget := histOf_getElem π x (j := k + (j.val - k)) (by omega) (le_of_lt t.isLt)
      simpa [hidx] using hget
    · intro hall p hp
      rw [List.mem_iff_getElem] at hp
      rcases hp with ⟨r, hr, hget⟩
      have hlen : ((histOf π x t.val).drop k).length = t.val - k := by
        rw [List.length_drop, histOf_length π x (le_of_lt t.isLt)]
      rw [List.getElem_drop] at hget
      have hlt_t : k + r < t.val := by omega
      have hlt_n : k + r < n := lt_trans hlt_t t.isLt
      have hval := histOf_getElem π x (j := k + r) hlt_t (le_of_lt t.isLt)
      have hp_eq : p = (π ⟨k + r, hlt_n⟩, x (π ⟨k + r, hlt_n⟩)) := by rw [← hget, hval]
      rw [hp_eq]
      exact hall ⟨k + r, hlt_n⟩ (by simp) (by simpa using hlt_t)
  have hstep_eq : ∀ t : Fin n, k ≤ t.val →
      stepProb (scaleGibbsFixed k) φ π t x = if P t.val = 0 then (1 / 2 : ℝ) else P (t.val + 1) / P t.val := by
    intro t hkt
    have hS0_eq : (((histOf π x t.val).take (k0_sg n)).map Prod.fst).toFinset = S0 := by
      rw [histOf_take π x (le_trans hk0 hkt), prefSet_eq_histOf_toFinset π x (le_trans hk0 hkn)]
    have hV1_eq : (((histOf π x t.val).take k).map Prod.fst).toFinset = V1 := by
      rw [histOf_take π x hkt, prefSet_eq_histOf_toFinset π x hkn]
    have hd_obs : dhat (revealed φ π t.val) S0 = dhat φ S0 :=
      dhat_revealed_eq φ π (fun u hu => by
        have := (Finset.mem_filter.mp hu).2; omega)
    have hW_obs : W_viol_H (revealed φ π t.val) V1 = W_viol_H φ V1 :=
      W_viol_H_revealed_eq φ π (fun u hu => by
        have := (Finset.mem_filter.mp hu).2; omega)
    have hZcur : (∑ z : Fin n → Bool, if matchesTail ((histOf π x t.val).drop k) z then μ z else 0) = P t.val := by
      apply Finset.sum_congr rfl; intro z _; simp only [hmatches t hkt z]
    have hPt1 : P (t.val + 1) =
        ∑ z : Fin n → Bool, if matchesTail ((histOf π x t.val).drop k) z ∧ z (π t) = x (π t) then μ z else 0 := by
      unfold P; apply Finset.sum_congr rfl; intro z _
      have hiff : (∀ j : Fin n, k ≤ j.val → j.val < t.val + 1 → z (π j) = x (π j)) ↔
          (matchesTail ((histOf π x t.val).drop k) z ∧ z (π t) = x (π t)) := by
        rw [hmatches t hkt z]
        constructor
        · intro h; exact ⟨fun j hkj hjt => h j hkj (by omega), h t hkt (by omega)⟩
        · rintro ⟨h1, h2⟩ j hkj hjt
          by_cases heq : j.val = t.val
          · have : j = t := Fin.ext heq; subst this; exact h2
          · exact h1 j hkj (by omega)
      simp only [hiff]
    unfold stepProb scaleGibbsFixed; dsimp only
    simp only [hn, hkt, and_self, ↓reduceIte, hS0_eq, hV1_eq, hd_obs, hW_obs]
    unfold condSampleProb; dsimp only
    rw [hZcur]
    cases hx : x (π t)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with h0
      · norm_num
      · have hcompl : (∑ z : Fin n → Bool, if matchesTail ((histOf π x t.val).drop k) z ∧ z (π t) = true then μ z else 0) +
            P (t.val + 1) = P t.val := by
          rw [hPt1, hx, ← hZcur, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro z _
          by_cases hm : matchesTail ((histOf π x t.val).drop k) z
          · cases z (π t) <;> simp [hm]
          · simp [hm]
        field_simp [h0]; linarith
    · simp only [↓reduceIte]
      rw [hPt1, hx]
  have hind : ∀ m : Nat, k ≤ m → m ≤ n →
      (∏ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t => k ≤ t.val ∧ t.val < m),
        stepProb (scaleGibbsFixed k) φ π t x) = P m := by
    intro m hkm
    induction m, hkm using Nat.le_induction with
    | base =>
        intro _
        have hempty : (Finset.univ : Finset (Fin n)).filter (fun t => k ≤ t.val ∧ t.val < k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro t _; omega
        rw [hempty, Finset.prod_empty]
        unfold P
        have h1 : ∀ z : Fin n → Bool, (if ∀ j : Fin n, k ≤ j.val → j.val < k → z (π j) = x (π j) then μ z else 0) = μ z := by
          intro z; split_ifs with h; rfl; exfalso; apply h; intro j h1 h2; omega
        simp_rw [h1]; exact hμ.2.symm
    | succ m hkm ih =>
        intro hmn
        have hlt_n : m < n := by omega
        let tm : Fin n := ⟨m, hlt_n⟩
        have hsplit_m : (Finset.univ : Finset (Fin n)).filter (fun t => k ≤ t.val ∧ t.val < m + 1) =
            insert tm ((Finset.univ : Finset (Fin n)).filter (fun t => k ≤ t.val ∧ t.val < m)) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, tm, Fin.ext_iff]; omega
        have hnot : tm ∉ (Finset.univ : Finset (Fin n)).filter (fun t => k ≤ t.val ∧ t.val < m) := by simp [tm]
        rw [hsplit_m, Finset.prod_insert hnot, ih (by omega), hstep_eq tm hkm]
        change (if P m = 0 then (1 / 2 : ℝ) else P (m + 1) / P m) * P m = P (m + 1)
        by_cases h0 : P m = 0
        · simp only [h0, ↓reduceIte, mul_zero]
          have hle : P (m + 1) ≤ P m := by
            unfold P; apply Finset.sum_le_sum; intro z _
            by_cases h1 : ∀ j : Fin n, k ≤ j.val → j.val < m + 1 → z (π j) = x (π j)
            · have h2 : ∀ j : Fin n, k ≤ j.val → j.val < m → z (π j) = x (π j) := fun j a b => h1 j a (by omega)
              split_ifs; exact le_rfl
            · simp only [h1, ↓reduceIte]; split_ifs; exact hμ.1 z; exact le_rfl
          have hnn : 0 ≤ P (m + 1) := by
            unfold P; apply Finset.sum_nonneg; intro z _; split_ifs; exact hμ.1 z; exact le_rfl
          linarith
        · simp only [h0, ↓reduceIte]; exact div_mul_cancel₀ _ h0
  have hfull_filt : (Finset.univ : Finset (Fin n)).filter (fun t => k ≤ t.val) =
      (Finset.univ : Finset (Fin n)).filter (fun t => k ≤ t.val ∧ t.val < n) := by
    ext t; simp
  rw [hfull_filt, hind n hkn le_rfl]
  unfold P
  apply Finset.sum_congr rfl; intro z _
  have hiff : (∀ j : Fin n, k ≤ j.val → j.val < n → z (π j) = x (π j)) ↔
      (∀ u : Fin n, k ≤ (π.symm u).val → z u = x u) := by
    constructor
    · intro h u hu; simpa using h (π.symm u) hu (π.symm u).isLt
    · intro h j hj _; exact h (π j) (by simpa using hj)
  simp only [hiff]

/-- Exact ParitySat surplus of `scaleGibbsFixed k` for any fixed permutation `π`:
`E_{x ~ scaleGibbsFixed k}[paritySatSimple φ x] - (1/2) * W_simple φ = (1/2) * W_E22 φ V1 - E_{z ~ μ}[W_viol_E22 φ V1 z]`! -/
lemma scaleGibbsFixed_paritySat_surplus {n : Nat} (hn : N0_sg ≤ n) {k : Nat}
    (hk0 : k0_sg n ≤ k) (hkn : k ≤ n) (φ : WCNF n) (π : Equiv.Perm (Fin n)) :
    let S0 := prefSet π (k0_sg n)
    let V1 := prefSet π k
    let μ := optDist (dhat φ S0) (ordOf (dhat φ S0)) β_sg (W_viol_H φ V1)
    (∑ x : Fin n → Bool, runProb (scaleGibbsFixed k) φ π x * paritySatSimple φ x) - (1 / 2 : ℝ) * W_simple φ =
      (1 / 2 : ℝ) * W_E22 φ V1 - ∑ z : Fin n → Bool, μ z * W_viol_E22 φ V1 z := by
  dsimp only
  set S0 := prefSet π (k0_sg n)
  set V1 := prefSet π k
  set μ := optDist (dhat φ S0) (ordOf (dhat φ S0)) β_sg (W_viol_H φ V1)
  have hμ : μ ∈ probSimplex (Fin n → Bool) := optDist_mem _ _ _ _
  -- Compute `Pr_{x ~ scaleGibbsFixed k}[(x u != x v) = tau φ u v]` for every pair `(u, v)`!
  have hpair_prob : ∀ u v : Fin n, u ≠ v →
      (∑ x : Fin n → Bool, runProb (scaleGibbsFixed k) φ π x * (if (x u != x v) = tau φ u v then (1 : ℝ) else 0)) =
      if u ∉ V1 ∧ v ∉ V1 then
        1 - ∑ z : Fin n → Bool, if (z u != z v) ≠ tau φ u v then μ z else 0
      else (1 / 2 : ℝ) := by
    intro u v huv
    by_cases h22 : u ∉ V1 ∧ v ∉ V1
    · rw [ite_eq_left h22]
      have hu_ge : k ≤ (π.symm u).val := by simp [V1, prefSet] at h22; omega
      have hv_ge : k ≤ (π.symm v).val := by simp [V1, prefSet] at h22; omega
      simp_rw [runProb_scaleGibbsFixed_eq hn hk0 hkn φ π]
      have hswap : (∑ x : Fin n → Bool, (((1 / 2 : ℝ) ^ k) *
            ∑ z : Fin n → Bool, if (∀ w : Fin n, k ≤ (π.symm w).val → z w = x w) then μ z else 0) *
            (if (x u != x v) = tau φ u v then (1 : ℝ) else 0)) =
          ∑ z : Fin n → Bool, μ z * (if (z u != z v) = tau φ u v then (1 : ℝ) else 0) *
            (((1 / 2 : ℝ) ^ k) * (((Finset.univ : Finset (Fin n → Bool)).filter
              (fun x => ∀ w : Fin n, k ≤ (π.symm w).val → z w = x w)).card : ℝ)) := by
        have h1 : ∀ x : Fin n → Bool,
            (((1 / 2 : ℝ) ^ k) * (∑ z : Fin n → Bool, if (∀ w : Fin n, k ≤ (π.symm w).val → z w = x w) then μ z else 0)) *
              (if (x u != x v) = tau φ u v then (1 : ℝ) else 0) =
            ∑ z : Fin n → Bool, (if (∀ w : Fin n, k ≤ (π.symm w).val → z w = x w) then
              μ z * (if (z u != z v) = tau φ u v then (1 : ℝ) else 0) * ((1 / 2 : ℝ) ^ k) else 0) := by
          intro x; rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro z _
          by_cases ha : ∀ w : Fin n, k ≤ (π.symm w).val → z w = x w
          · have hxu : x u = z u := (ha u hu_ge).symm
            have hxv : x v = z v := (ha v hv_ge).symm
            rw [hxu, hxv]
            split_ifs <;> ring
          · split_ifs <;> ring
        simp_rw [h1]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro z _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hswap]
      -- Count `x` agreeing with `z` on `V1ᶜ` = `2 ^ k`!
      have hcnt : ∀ z : Fin n → Bool,
          (((Finset.univ : Finset (Fin n → Bool)).filter
            (fun x => ∀ w : Fin n, k ≤ (π.symm w).val → z w = x w)).card : ℝ) = (2 : ℝ) ^ k := by
        intro z
        let e : {x : Fin n → Bool // ∀ w : Fin n, k ≤ (π.symm w).val → z w = x w} ≃ (↥V1 → Bool) :=
          { toFun := fun ⟨x, _⟩ ⟨w, _⟩ => x w
            invFun := fun f => ⟨fun w => if hw : w ∈ V1 then f ⟨w, hw⟩ else z w,
              fun w hw => by
                have hnot : w ∉ V1 := by simp [V1, prefSet]; omega
                simp [hnot]⟩
            left_inv := by
              rintro ⟨x, hx⟩; apply Subtype.ext; funext w
              by_cases hw : w ∈ V1
              · simp [hw]
              · have hge : k ≤ (π.symm w).val := by simp [V1, prefSet] at hw; omega
                simp [hw, hx w hge]
            right_inv := by intro f; funext ⟨w, hw⟩; simp [hw] }
        have hV1_card : V1.card = k := by
          have hbij : V1.card = (Finset.range k).card :=
            Finset.card_bij (fun w _ => (π.symm w).val)
              (fun w hw => Finset.mem_range.mpr (Finset.mem_filter.mp hw).2)
              (fun w₁ _ w₂ _ h => π.symm.injective (Fin.ext h))
              (fun j hj => ⟨π ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hkn⟩,
                by simp [V1, prefSet, Finset.mem_range.mp hj], by simp⟩)
          rw [hbij, Finset.card_range]
        have hnat : ((Finset.univ : Finset (Fin n → Bool)).filter
            (fun x => ∀ w : Fin n, k ≤ (π.symm w).val → z w = x w)).card = 2 ^ k := by
          rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_coe, hV1_card]
        exact_mod_cast hnat
      simp_rw [hcnt]
      have hmul1 : ∀ z : Fin n → Bool,
          μ z * (if (z u != z v) = tau φ u v then (1 : ℝ) else 0) * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) =
          if (z u != z v) = tau φ u v then μ z else 0 := by
        intro z
        have hc : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        rw [hc, mul_one]; split_ifs <;> ring
      simp_rw [hmul1]
      have hcompl : (∑ z : Fin n → Bool, if (z u != z v) = tau φ u v then μ z else 0) +
          (∑ z : Fin n → Bool, if (z u != z v) ≠ tau φ u v then μ z else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        trans (∑ z : Fin n → Bool, μ z)
        · apply Finset.sum_congr rfl; intro z _; by_cases hc : (z u != z v) = tau φ u v <;> simp [hc]
        · exact hμ.2
      linarith
    · simp only [h22, ↓reduceIte]
      -- At least one of `u, v` is in `V1`; pick `w0 ∈ {u, v} ∩ V1` and flip `x w0`!
      have hflip_inv : ∀ w0 ∈ V1, ∀ w1 : Fin n, w0 ≠ w1 →
          (∑ x : Fin n → Bool, runProb (scaleGibbsFixed k) φ π x * (if (x w0 != x w1) = tau φ u v then (1 : ℝ) else 0)) =
          (1 / 2 : ℝ) := by
        intro w0 hw0 w1 hne
        have hw0_lt : (π.symm w0).val < k := (Finset.mem_filter.mp hw0).2
        let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun x => Function.update x w0 (!x w0)
            invFun := fun x => Function.update x w0 (!x w0)
            left_inv := by intro x; funext w; by_cases h : w = w0 <;> simp [h]
            right_inv := by intro x; funext w; by_cases h : w = w0 <;> simp [h] }
        have hrun_eq : ∀ x : Fin n → Bool,
            runProb (scaleGibbsFixed k) φ π (flip x) = runProb (scaleGibbsFixed k) φ π x := by
          intro x; simp_rw [runProb_scaleGibbsFixed_eq hn hk0 hkn φ π]
          congr 1; apply Finset.sum_congr rfl; intro z _
          have hiff : (∀ w : Fin n, k ≤ (π.symm w).val → z w = flip x w) ↔
              (∀ w : Fin n, k ≤ (π.symm w).val → z w = x w) := by
            apply forall_congr'; intro w; apply imp_congr_right; intro hw
            have hww0 : w ≠ w0 := fun heq => by rw [heq] at hw; omega
            simp [flip, hww0]
          simp only [hiff]
        have hsum_flip :
            (∑ x : Fin n → Bool, runProb (scaleGibbsFixed k) φ π x * (if (x w0 != x w1) = tau φ u v then (1 : ℝ) else 0)) =
            ∑ x : Fin n → Bool, runProb (scaleGibbsFixed k) φ π x * (if (x w0 != x w1) ≠ tau φ u v then (1 : ℝ) else 0) := by
          refine Fintype.sum_equiv flip _ _ (fun x => ?_)
          rw [hrun_eq x]
          have h1 : flip x w0 = !(x w0) := by simp [flip]
          have h2 : flip x w1 = x w1 := by simp [flip, hne.symm]
          rw [h1, h2]
          congr 1
          cases x w0 <;> cases x w1 <;> cases tau φ u v <;> simp
        have hsum_add :
            (∑ x : Fin n → Bool, runProb (scaleGibbsFixed k) φ π x * (if (x w0 != x w1) = tau φ u v then (1 : ℝ) else 0)) +
            (∑ x : Fin n → Bool, runProb (scaleGibbsFixed k) φ π x * (if (x w0 != x w1) ≠ tau φ u v then (1 : ℝ) else 0)) = 1 := by
          rw [← Finset.sum_add_distrib]
          trans (∑ x : Fin n → Bool, runProb (scaleGibbsFixed k) φ π x)
          · apply Finset.sum_congr rfl; intro x _; by_cases hc : (x w0 != x w1) = tau φ u v <;> simp [hc]
          · exact sum_runProb_eq_one _ _ _
        linarith
      by_cases hu1 : u ∈ V1
      · exact hflip_inv u hu1 v huv
      · have hv1 : v ∈ V1 := by tauto
        have h := hflip_inv v hv1 u huv.symm
        simpa only [bne_comm'] using h
  -- Plug `hpair_prob` into `paritySatSimple`!
  have hpar_eq :
      ∑ x : Fin n → Bool, runProb (scaleGibbsFixed k) φ π x * paritySatSimple φ x =
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, wNet φ u v *
        (∑ x : Fin n → Bool, runProb (scaleGibbsFixed k) φ π x * (if (x u != x v) = tau φ u v then (1 : ℝ) else 0)) := by
    unfold paritySatSimple
    have h1 : ∀ x : Fin n → Bool,
        runProb (scaleGibbsFixed k) φ π x *
          ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, if (x u != x v) = tau φ u v then wNet φ u v else 0) =
        (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          wNet φ u v * (runProb (scaleGibbsFixed k) φ π x * (if (x u != x v) = tau φ u v then (1 : ℝ) else 0)) := by
      intro x; rw [← mul_assoc, mul_comm (runProb _ _ _ _) (1 / 2 : ℝ), mul_assoc]; congr 1
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [← Finset.mul_sum]
  rw [hpar_eq]
  have hdiff_eq :
      (1 / 2 : ℝ) * (∑ u : Fin n, ∑ v : Fin n, wNet φ u v *
        (∑ x : Fin n → Bool, runProb (scaleGibbsFixed k) φ π x * (if (x u != x v) = tau φ u v then (1 : ℝ) else 0))) -
      (1 / 2 : ℝ) * W_simple φ =
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
        if u ∉ V1 ∧ v ∉ V1 then
          wNet φ u v * ((1 / 2 : ℝ) - ∑ z : Fin n → Bool, if (z u != z v) ≠ tau φ u v then μ z else 0)
        else 0 := by
    unfold W_simple degW
    have hsub : (1 / 2 : ℝ) * (∑ u : Fin n, ∑ v : Fin n, wNet φ u v *
          (∑ x : Fin n → Bool, runProb (scaleGibbsFixed k) φ π x * (if (x u != x v) = tau φ u v then (1 : ℝ) else 0))) -
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, wNet φ u v) =
        (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, wNet φ u v *
          ((∑ x : Fin n → Bool, runProb (scaleGibbsFixed k) φ π x * (if (x u != x v) = tau φ u v then (1 : ℝ) else 0)) - (1 / 2 : ℝ)) := by
      have hpush : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, wNet φ u v =
          ∑ u : Fin n, ∑ v : Fin n, wNet φ u v * (1 / 2 : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
      rw [hpush, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro v _; ring
    rw [hsub]; congr 1
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases huv : u = v
    · subst huv; simp [wNet_self]
    · rw [hpair_prob u v huv]
      split_ifs <;> ring
  rw [hdiff_eq]
  unfold W_E22 W_viol_E22
  have hviol_swap : ∑ z : Fin n → Bool, μ z *
        ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, if u ∉ V1 ∧ v ∉ V1 ∧ (z u != z v) ≠ tau φ u v then wNet φ u v else 0) =
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
        if u ∉ V1 ∧ v ∉ V1 then wNet φ u v * (∑ z : Fin n → Bool, if (z u != z v) ≠ tau φ u v then μ z else 0) else 0 := by
    have h1 : ∀ z : Fin n → Bool,
        μ z * ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, if u ∉ V1 ∧ v ∉ V1 ∧ (z u != z v) ≠ tau φ u v then wNet φ u v else 0) =
        (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          if u ∉ V1 ∧ v ∉ V1 then wNet φ u v * (if (z u != z v) ≠ tau φ u v then μ z else 0) else 0 := by
      intro z; rw [← mul_assoc, mul_comm (μ z) (1 / 2 : ℝ), mul_assoc]; congr 1
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
      by_cases h22 : u ∉ V1 ∧ v ∉ V1
      · rw [ite_eq_left h22]
        by_cases hpar : (z u != z v) ≠ tau φ u v
        · rw [ite_eq_left ⟨h22.1, h22.2, hpar⟩, ite_eq_left hpar]; ring
        · rw [ite_eq_right (fun h => hpar h.2.2), ite_eq_right hpar]; ring
      · rw [ite_eq_right (fun h => h22 ⟨h.1, h.2.1⟩), ite_eq_right h22]; ring
    simp_rw [h1, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro v _
    by_cases h22 : u ∉ V1 ∧ v ∉ V1
    · simp_rw [ite_eq_left h22]; rw [← Finset.mul_sum]
    · simp_rw [ite_eq_right h22]; simp
  rw [hviol_swap]
  have hE22_push : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, if u ∉ V1 ∧ v ∉ V1 then wNet φ u v else 0) =
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, if u ∉ V1 ∧ v ∉ V1 then wNet φ u v * (1 / 2 : ℝ) else 0 := by
    congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
  rw [hE22_push, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  apply Finset.sum_congr rfl; intro u _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring

/-! ### Step 2: Pointwise & Random-Order Upper Bound on `Ψ(H_{k_0})` -/

/-- Heavy degree of vertex `u` at threshold `α_sg`. -/
noncomputable def degHeavy {n : Nat} (φ : WCNF n) (u : Fin n) : ℝ :=
  ∑ v : Fin n, if isHeavyPair α_sg φ u v then wNet φ u v else 0

lemma degHeavy_nonneg {n : Nat} (φ : WCNF n) (u : Fin n) : 0 ≤ degHeavy φ u :=
  Finset.sum_nonneg (fun v _ => by split_ifs; exact wNet_nonneg φ u v; exact le_rfl)

lemma sum_degHeavy_eq {n : Nat} (φ : WCNF n) : ∑ u : Fin n, degHeavy φ u = 2 * W_heavy α_sg φ := by
  unfold degHeavy W_heavy; ring

/-- Pointwise Step-2 upper bound on `gibbsObj (dhat φ S0) (ordOf (dhat φ S0)) β_sg (W_viol_H φ S0) μ`
for ANY subset `S0 : Finset (Fin n)` and ANY `μ ∈ probSimplex (Fin n → Bool)`! -/
theorem step2_pointwise_bound {n : Nat} (hn : N0_sg ≤ n) (φ : WCNF n) (S0 : Finset (Fin n))
    {μ : (Fin n → Bool) → ℝ} (hμ : μ ∈ probSimplex (Fin n → Bool)) :
    let d := dhat φ S0
    let ord := ordOf d
    gibbsObj d ord β_sg (W_viol_H φ S0) μ ≤
      (1 + 1 / 1000 : ℝ) * (∑ u ∈ S0, degW φ u) +
      2 * (((n : ℝ) - 1) / (k0_sg n : ℝ)) * ∑ u ∈ S0, ((η_sg + α_sg) * degW φ u + degHeavy φ u) := by
  dsimp only
  set d := dhat φ S0
  set ord := ordOf d
  have hd0 : ∀ v, 0 ≤ d v := dhat_nonneg hn φ S0
  have hn_pos : 0 < n := by unfold N0_sg at hn; omega
  have hratio_le : ((n : ℝ) - 1) / (k0_sg n : ℝ) ≤ 201 := n_sub_one_div_k0_le hn
  have hratio_nn : 0 ≤ ((n : ℝ) - 1) / (k0_sg n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  -- Rewrite `weightedPrefEnt d ord μ` via summation by parts and reindex by `v = ord i`!
  have hF_eq : weightedPrefEnt d ord μ =
      ∑ v : Fin n, d v * condEnt (fun x => x v) (prefPrevMap ord (ord.symm v)) μ := by
    rw [weightedPrefEnt_eq_sum_condEnt d ord hμ]
    refine Fintype.sum_equiv ord _ _ (fun i => ?_)
    simp
  -- For each `u : Fin n` with `0 < degW φ u`, define the 2-hop quantile rank `m_q u : Fin n`!
  let W_le : Fin n → Fin n → ℝ := fun u r =>
    ∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x => (ord.symm x).val ≤ r.val), wNet φ u x
  have hex_m : ∀ u : Fin n, 0 < degW φ u → ∃ r : Fin n, η_sg * degW φ u ≤ W_le u r := by
    intro u hdu
    refine ⟨⟨n - 1, by omega⟩, ?_⟩
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun x => (ord.symm x).val ≤ n - 1) = Finset.univ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have hW : W_le u ⟨n - 1, by omega⟩ = degW φ u := by unfold W_le degW; rw [hfilt]
    rw [hW]; unfold η_sg; linarith
  -- Choose the SMALLEST rank `m_q u : Nat` (via `Nat.find`)!
  let exNat : Fin n → Prop := fun u => ∃ r : Nat, ∃ hr : r < n, η_sg * degW φ u ≤ W_le u ⟨r, hr⟩
  have hexNat : ∀ u : Fin n, 0 < degW φ u → exNat u := by
    intro u hdu; rcases hex_m u hdu with ⟨r, hr⟩; exact ⟨r.val, r.isLt, hr⟩
  let mRank : Fin n → Nat := fun u => if h : exNat u then Nat.find h else 0
  have hmRank_lt : ∀ u : Fin n, 0 < degW φ u → mRank u < n := by
    intro u hdu
    have h := hexNat u hdu
    dsimp [mRank]; simp only [h, ↓reduceDIte]
    exact (Nat.find_spec h).1
  have hmRank_ge : ∀ u : Fin n, 0 < degW φ u →
      η_sg * degW φ u ≤ ∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x => (ord.symm x).val ≤ mRank u), wNet φ u x := by
    intro u hdu
    have h := hexNat u hdu
    dsimp [mRank]; simp only [h, ↓reduceDIte]
    exact (Nat.find_spec h).2
  have hmRank_ub : ∀ u : Fin n, 0 < degW φ u →
      ∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x => (ord.symm x).val ≤ mRank u), wNet φ u x ≤
      (η_sg + α_sg) * degW φ u + degHeavy φ u := by
    intro u hdu
    have h := hexNat u hdu
    have hlt_n : mRank u < n := hmRank_lt u hdu
    let x_last : Fin n := ord ⟨mRank u, hlt_n⟩
    have hsplit : (Finset.univ : Finset (Fin n)).filter (fun x => (ord.symm x).val ≤ mRank u) =
        insert x_last ((Finset.univ : Finset (Fin n)).filter (fun x => (ord.symm x).val < mRank u)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, x_last]
      constructor
      · intro hle
        by_cases heq : (ord.symm x).val = mRank u
        · left; have : ord.symm x = ⟨mRank u, hlt_n⟩ := Fin.ext heq; rw [← this, Equiv.apply_symm_apply]
        · right; omega
      · rintro (rfl | hlt)
        · simp
        · omega
    have hnot_in : x_last ∉ (Finset.univ : Finset (Fin n)).filter (fun x => (ord.symm x).val < mRank u) := by
      simp [x_last]
    rw [hsplit, Finset.sum_insert hnot_in]
    -- Strictly smaller ranks sum to `< η_sg * degW φ u`!
    have hstrict : ∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x => (ord.symm x).val < mRank u), wNet φ u x ≤
        η_sg * degW φ u := by
      by_cases hm0 : mRank u = 0
      · have hempty : (Finset.univ : Finset (Fin n)).filter (fun x => (ord.symm x).val < mRank u) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x _; omega
        rw [hempty, Finset.sum_empty]; unfold η_sg; linarith
      · have hmEq : mRank u = Nat.find h := by dsimp [mRank]; simp only [h, ↓reduceDIte]
        have hprev_lt : mRank u - 1 < Nat.find h := by omega
        have hmin := Nat.find_min h hprev_lt
        push Not at hmin
        have hlt_prev := hmin (by omega : mRank u - 1 < n)
        have hfilt_eq : (Finset.univ : Finset (Fin n)).filter (fun x => (ord.symm x).val < mRank u) =
            (Finset.univ : Finset (Fin n)).filter (fun x => (ord.symm x).val ≤ mRank u - 1) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfilt_eq]; exact le_of_lt hlt_prev
    -- Single element `wNet φ u x_last ≤ α_sg * degW φ u + degHeavy φ u`!
    have hlast : wNet φ u x_last ≤ α_sg * degW φ u + degHeavy φ u := by
      by_cases hh : isHeavyPair α_sg φ u x_last
      · have hle : wNet φ u x_last ≤ degHeavy φ u := by
          unfold degHeavy
          have h1 : (if isHeavyPair α_sg φ u x_last then wNet φ u x_last else 0) = wNet φ u x_last := by simp [hh]
          calc wNet φ u x_last = (if isHeavyPair α_sg φ u x_last then wNet φ u x_last else 0) := h1.symm
            _ ≤ _ := Finset.single_le_sum (f := fun v => if isHeavyPair α_sg φ u v then wNet φ u v else 0)
                (fun v _ => by split_ifs; exact wNet_nonneg φ u v; exact le_rfl) (Finset.mem_univ x_last)
        have hα0 : 0 ≤ α_sg * degW φ u := mul_nonneg (by unfold α_sg; norm_num) (le_of_lt hdu)
        linarith
      · by_cases heq : u = x_last
        · rw [heq, wNet_self]; linarith [degHeavy_nonneg φ x_last, mul_nonneg (by unfold α_sg; norm_num : (0 : ℝ) ≤ α_sg) (degW_nonneg φ x_last)]
        · unfold isHeavyPair at hh; push Not at hh
          have hle := hh heq
          have hmin : α_sg * min (degW φ u) (degW φ x_last) ≤ α_sg * degW φ u :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by unfold α_sg; norm_num)
          linarith [degHeavy_nonneg φ u]
    linarith
  -- Split `degIn φ S0 v = degCase1 v + degCase2 v`!
  let degCase1 : Fin n → ℝ := fun v =>
    ∑ u ∈ S0, if 0 < degW φ u ∧ (ord.symm v).val ≤ mRank u then wNet φ v u else 0
  let degCase2 : Fin n → ℝ := fun v =>
    ∑ u ∈ S0, if 0 < degW φ u ∧ mRank u < (ord.symm v).val then wNet φ v u else 0
  have hdeg_split : ∀ v : Fin n, degIn φ S0 v = degCase1 v + degCase2 v := by
    intro v; unfold degIn degCase1 degCase2
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    by_cases hdu : 0 < degW φ u
    · by_cases hle : (ord.symm v).val ≤ mRank u
      · have hgt : ¬ mRank u < (ord.symm v).val := by omega
        simp [hdu, hle, hgt]
      · have hgt : mRank u < (ord.symm v).val := by omega
        simp [hdu, hle, hgt]
    · have hdu0 : degW φ u = 0 := le_antisymm (not_lt.mp hdu) (degW_nonneg φ u)
      have hw0 : wNet φ v u = 0 := by
        rw [wNet_symm]
        have hle : wNet φ u v ≤ degW φ u :=
          Finset.single_le_sum (fun w _ => wNet_nonneg φ u w) (Finset.mem_univ v)
        linarith [wNet_nonneg φ u v]
      simp [hdu, hw0]
  -- Edge violation probabilities `q_e a b := Pr_{z ~ μ}[(z a != z b) ≠ tau φ a b]`!
  let qEdge : Fin n → Fin n → ℝ := fun a b =>
    ∑ z : Fin n → Bool, if (z a != z b) = tau φ a b then 0 else μ z
  have hqEdge_symm : ∀ a b : Fin n, qEdge a b = qEdge b a := by
    intro a b; unfold qEdge; apply Finset.sum_congr rfl; intro z _; rw [bne_comm', tau_symm]
  have hqEdge_01 : ∀ a b : Fin n, 0 ≤ qEdge a b ∧ qEdge a b ≤ 1 := by
    intro a b; unfold qEdge
    refine ⟨Finset.sum_nonneg (fun z _ => by split_ifs; exact le_rfl; exact hμ.1 z), ?_⟩
    calc ∑ z : Fin n → Bool, (if (z a != z b) = tau φ a b then 0 else μ z)
        ≤ ∑ z : Fin n → Bool, μ z := Finset.sum_le_sum (fun z _ => by split_ifs; exact hμ.1 z; exact le_rfl)
      _ = 1 := hμ.2
  -- Key per-vertex entropy bound for EVERY `v : Fin n`!
  have hH_le_one : ∀ v : Fin n, condEnt (fun x => x v) (prefPrevMap ord (ord.symm v)) μ ≤ 1 := by
    intro v
    exact le_trans (condEnt_le_shannonEnt _ _ hμ) (shannonEnt_bool_le_one (marg_mem_probSimplex _ hμ))
  -- For covered `v ∉ S0` (`degIn φ S0 v ≤ 2 * degCase2 v` and `0 < degCase2 v`):
  have hcov_bound : ∀ v : Fin n, v ∉ S0 → degIn φ S0 v ≤ 2 * degCase2 v →
      d v * condEnt (fun x => x v) (prefPrevMap ord (ord.symm v)) μ ≤
      402 * (∑ u ∈ S0, wNet φ v u * binEnt (qEdge v u)) +
      (402 / η_sg) * ∑ u ∈ S0, if 0 < degW φ u then
        (wNet φ v u / degW φ u) * ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x) else 0 := by
    intro v hvS0 hcov
    set Hv := condEnt (fun x => x v) (prefPrevMap ord (ord.symm v)) μ
    have hHv0 : 0 ≤ Hv := condEnt_nonneg _ _ hμ
    have hbin_nn : ∀ a b : Fin n, 0 ≤ binEnt (qEdge a b) := by
      intro a b; rw [binEnt_eq_shannonEnt]
      apply shannonEnt_nonneg
      exact ⟨fun b' => by cases b' <;> simp [(hqEdge_01 a b).1, (hqEdge_01 a b).2], by simp⟩
    -- If `degCase2 v = 0`, then `degIn φ S0 v = 0`, so `d v = 0`!
    by_cases hdc0 : degCase2 v = 0
    · have hdin0 : degIn φ S0 v = 0 := le_antisymm (by linarith) (degIn_nonneg φ S0 v)
      have hdv0 : d v = 0 := by unfold d dhat; simp [hvS0, hdin0]
      rw [hdv0, zero_mul]
      have h1 : 0 ≤ ∑ u ∈ S0, wNet φ v u * binEnt (qEdge v u) :=
        Finset.sum_nonneg (fun u _ => mul_nonneg (wNet_nonneg φ v u) (hbin_nn v u))
      have h2 : 0 ≤ ∑ u ∈ S0, if 0 < degW φ u then
          (wNet φ v u / degW φ u) * ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x) else 0 := by
        apply Finset.sum_nonneg; intro u _; split_ifs with hdu
        · exact mul_nonneg (div_nonneg (wNet_nonneg φ v u) (le_of_lt hdu))
            (Finset.sum_nonneg (fun x _ => mul_nonneg (wNet_nonneg φ u x) (hbin_nn u x)))
        · exact le_rfl
      have hη_pos : (0 : ℝ) < η_sg := by unfold η_sg; norm_num
      positivity
    · have hdc_pos : 0 < degCase2 v :=
        lt_of_le_of_ne (Finset.sum_nonneg (fun u _ => by split_ifs; exact wNet_nonneg φ v u; exact le_rfl)) (Ne.symm hdc0)
      -- For every `u ∈ S0` with `0 < degW φ u` and `mRank u < (ord.symm v).val`:
      have hper_u : ∀ u ∈ S0, 0 < degW φ u → mRank u < (ord.symm v).val →
          Hv ≤ binEnt (qEdge v u) + (1 / (η_sg * degW φ u)) * ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x) := by
        intro u _ hdu hmu_lt
        let Sx := (Finset.univ : Finset (Fin n)).filter (fun x => (ord.symm x).val ≤ mRank u)
        -- For every `x ∈ Sx`, `(ord.symm x).val < (ord.symm v).val`, so `z x` factors through `prefPrevMap ord (ord.symm v) z`!
        have hper_x : ∀ x ∈ Sx, Hv ≤ binEnt (qEdge v u) + binEnt (qEdge u x) := by
          intro x hx
          have hxr : (ord.symm x).val < (ord.symm v).val := lt_of_le_of_lt (Finset.mem_filter.mp hx).2 hmu_lt
          have hfac : (fun z : Fin n → Bool => z x) = fun z => (prefPrevMap ord (ord.symm v) z) (ord.symm x) := by
            funext z; unfold prefPrevMap; simp [hxr]
          have h1 : Hv ≤ condEnt (fun z => z v) (fun z => z x) μ := by
            have hc := condEnt_le_of_factor (fun z : Fin n → Bool => z v) (prefPrevMap ord (ord.symm v))
              (fun f : Fin n → Bool => f (ord.symm x)) hμ
            rw [← hfac] at hc
            exact hc
          have h2 : condEnt (fun z => z v) (fun z => z x) μ ≤
              condEnt (fun z => z v) (fun z => z u) μ + condEnt (fun z => z u) (fun z => z x) μ :=
            condEnt_triangle _ _ _ hμ
          have h3 : condEnt (fun z => z v) (fun z => z u) μ ≤ binEnt (qEdge v u) :=
            condEnt_bool_le_binEnt _ _ (tau φ v u) hμ
          have h4 : condEnt (fun z => z u) (fun z => z x) μ ≤ binEnt (qEdge u x) :=
            condEnt_bool_le_binEnt _ _ (tau φ u x) hμ
          linarith
        have hW_pos : 0 < ∑ x ∈ Sx, wNet φ u x := lt_of_lt_of_le (mul_pos (by unfold η_sg; norm_num) hdu) (hmRank_ge u hdu)
        have hsum_x : (∑ x ∈ Sx, wNet φ u x) * Hv ≤
            (∑ x ∈ Sx, wNet φ u x) * binEnt (qEdge v u) + ∑ x ∈ Sx, wNet φ u x * binEnt (qEdge u x) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro x hx
          have := mul_le_mul_of_nonneg_left (hper_x x hx) (wNet_nonneg φ u x); linarith
        have hsum_sub : ∑ x ∈ Sx, wNet φ u x * binEnt (qEdge u x) ≤ ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x) :=
          Finset.sum_le_univ_sum_of_nonneg (fun x => mul_nonneg (wNet_nonneg φ u x) (hbin_nn u x))
        have hdiv_step : Hv ≤ binEnt (qEdge v u) + (∑ x : Fin n, wNet φ u x * binEnt (qEdge u x)) / (∑ x ∈ Sx, wNet φ u x) := by
          have h1 : Hv ≤ ((∑ x ∈ Sx, wNet φ u x) * binEnt (qEdge v u) + ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x)) /
              (∑ x ∈ Sx, wNet φ u x) := by rw [le_div_iff₀ hW_pos]; linarith
          rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hW_pos)] at h1; exact h1
        have hinv_le : (∑ x : Fin n, wNet φ u x * binEnt (qEdge u x)) / (∑ x ∈ Sx, wNet φ u x) ≤
            (1 / (η_sg * degW φ u)) * ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x) := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left
            (Finset.sum_nonneg (fun x _ => mul_nonneg (wNet_nonneg φ u x) (hbin_nn u x)))
            (mul_pos (by unfold η_sg; norm_num) hdu) (hmRank_ge u hdu)
        linarith
      -- Average `hper_u` over `u ∈ S0` with weights `degCase2 v`!
      have havg_u : degCase2 v * Hv ≤
          (∑ u ∈ S0, wNet φ v u * binEnt (qEdge v u)) +
          (1 / η_sg) * ∑ u ∈ S0, if 0 < degW φ u then
            (wNet φ v u / degW φ u) * ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x) else 0 := by
        unfold degCase2
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro u hu
        by_cases hcond : 0 < degW φ u ∧ mRank u < (ord.symm v).val
        · rw [ite_eq_left hcond, ite_eq_left hcond.1]
          have hmul := mul_le_mul_of_nonneg_left (hper_u u hu hcond.1 hcond.2) (wNet_nonneg φ v u)
          have hsimp : wNet φ v u * (1 / (η_sg * degW φ u) * ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x)) =
              (1 / η_sg) * ((wNet φ v u / degW φ u) * ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x)) := by
            field_simp [ne_of_gt hcond.1, show η_sg ≠ 0 by unfold η_sg; norm_num]
          linarith
        · rw [ite_eq_right hcond, zero_mul]
          have h1 : 0 ≤ wNet φ v u * binEnt (qEdge v u) := mul_nonneg (wNet_nonneg φ v u) (hbin_nn v u)
          have h2 : 0 ≤ (1 / η_sg) * (if 0 < degW φ u then
              (wNet φ v u / degW φ u) * ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x) else 0) := by
            split_ifs with hdu
            · exact mul_nonneg (by unfold η_sg; norm_num) (mul_nonneg (div_nonneg (wNet_nonneg φ v u) (le_of_lt hdu))
                (Finset.sum_nonneg (fun x _ => mul_nonneg (wNet_nonneg φ u x) (hbin_nn u x))))
            · simp
          linarith
      -- Use `d v ≤ 402 * degCase2 v`!
      have hdv_le : d v ≤ 402 * degCase2 v := by
        unfold d dhat; simp only [hvS0, ↓reduceIte]
        have h1 : (((n : ℝ) - 1) / (k0_sg n : ℝ)) * degIn φ S0 v ≤ 201 * degIn φ S0 v :=
          mul_le_mul_of_nonneg_right hratio_le (degIn_nonneg φ S0 v)
        linarith
      have hmul402 := mul_le_mul_of_nonneg_left havg_u (by norm_num : (0 : ℝ) ≤ 402)
      have hdv_H : d v * Hv ≤ 402 * (degCase2 v * Hv) := by
        have := mul_le_mul_of_nonneg_right hdv_le hHv0; linarith
      have h402 : 402 * ((1 / η_sg) * ∑ u ∈ S0, if 0 < degW φ u then
          (wNet φ v u / degW φ u) * ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x) else 0) =
          (402 / η_sg) * ∑ u ∈ S0, if 0 < degW φ u then
          (wNet φ v u / degW φ u) * ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x) else 0 := by ring
      linarith
  -- Sum over all `v : Fin n` by splitting into `v ∈ S0`, uncovered `v ∉ S0`, and covered `v ∉ S0`!
  have hS0_part : ∑ v ∈ S0, d v * condEnt (fun x => x v) (prefPrevMap ord (ord.symm v)) μ ≤
      ∑ u ∈ S0, degW φ u := by
    apply Finset.sum_le_sum; intro v hv
    have hdv : d v = degW φ v := by unfold d dhat; simp [hv]
    rw [hdv]; nlinarith [hH_le_one v, degW_nonneg φ v]
  let S_uncov := S0ᶜ.filter (fun v => ¬ degIn φ S0 v ≤ 2 * degCase2 v)
  let S_cov := S0ᶜ.filter (fun v => degIn φ S0 v ≤ 2 * degCase2 v)
  have huncov_part : ∑ v ∈ S_uncov, d v * condEnt (fun x => x v) (prefPrevMap ord (ord.symm v)) μ ≤
      2 * (((n : ℝ) - 1) / (k0_sg n : ℝ)) * ∑ u ∈ S0, ((η_sg + α_sg) * degW φ u + degHeavy φ u) := by
    have h1 : ∑ v ∈ S_uncov, d v * condEnt (fun x => x v) (prefPrevMap ord (ord.symm v)) μ ≤
        ∑ v ∈ S_uncov, 2 * (((n : ℝ) - 1) / (k0_sg n : ℝ)) * degCase1 v := by
      apply Finset.sum_le_sum; intro v hv
      have hvS0 : v ∉ S0 := Finset.mem_compl.mp (Finset.mem_filter.mp hv).1
      have hlt : 2 * degCase2 v < degIn φ S0 v := not_le.mp (Finset.mem_filter.mp hv).2
      have hle1 : degIn φ S0 v ≤ 2 * degCase1 v := by linarith [hdeg_split v]
      have hdv : d v = (((n : ℝ) - 1) / (k0_sg n : ℝ)) * degIn φ S0 v := by unfold d dhat; simp [hvS0]
      have hdv_le : d v ≤ 2 * (((n : ℝ) - 1) / (k0_sg n : ℝ)) * degCase1 v := by
        rw [hdv]; nlinarith
      have hH := hH_le_one v
      have hdv0 := hd0 v
      nlinarith
    refine le_trans h1 ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    unfold degCase1
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro u _
    by_cases hdu : 0 < degW φ u
    · calc
        ∑ v ∈ S_uncov, (if 0 < degW φ u ∧ (ord.symm v).val ≤ mRank u then wNet φ v u else 0)
          ≤ ∑ v : Fin n, (if (ord.symm v).val ≤ mRank u then wNet φ u v else 0) := by
            have hsub : ∑ v ∈ S_uncov, (if 0 < degW φ u ∧ (ord.symm v).val ≤ mRank u then wNet φ v u else 0) ≤
                ∑ v : Fin n, (if 0 < degW φ u ∧ (ord.symm v).val ≤ mRank u then wNet φ v u else 0) :=
              Finset.sum_le_univ_sum_of_nonneg (fun v => by split_ifs; exact wNet_nonneg φ v u; exact le_rfl)
            refine le_trans hsub (le_of_eq (Finset.sum_congr rfl (fun v _ => ?_)))
            simp only [hdu, true_and, wNet_symm φ v u]
        _ = ∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x => (ord.symm x).val ≤ mRank u), wNet φ u x := by
            rw [Finset.sum_filter]
        _ ≤ (η_sg + α_sg) * degW φ u + degHeavy φ u := hmRank_ub u hdu
    · have h0 : ∑ v ∈ S_uncov, (if 0 < degW φ u ∧ (ord.symm v).val ≤ mRank u then wNet φ v u else 0) = 0 :=
        Finset.sum_eq_zero (fun v _ => by simp [hdu])
      rw [h0]
      have hdu0 : degW φ u = 0 := le_antisymm (not_lt.mp hdu) (degW_nonneg φ u)
      rw [hdu0]; linarith [degHeavy_nonneg φ u]
  have hcov_part : ∑ v ∈ S_cov, d v * condEnt (fun x => x v) (prefPrevMap ord (ord.symm v)) μ ≤
      β_sg * (∑ z : Fin n → Bool, μ z * W_viol_H φ S0 z) + (1 / 1000 : ℝ) * ∑ u ∈ S0, degW φ u := by
    have hbin_nn : ∀ a b : Fin n, 0 ≤ binEnt (qEdge a b) := by
      intro a b; rw [binEnt_eq_shannonEnt]
      apply shannonEnt_nonneg
      exact ⟨fun b' => by cases b' <;> simp [(hqEdge_01 a b).1, (hqEdge_01 a b).2], by simp⟩
    have h1 : ∑ v ∈ S_cov, d v * condEnt (fun x => x v) (prefPrevMap ord (ord.symm v)) μ ≤
        402 * (∑ v ∈ S_cov, ∑ u ∈ S0, wNet φ v u * binEnt (qEdge v u)) +
        (402 / η_sg) * ∑ v ∈ S_cov, ∑ u ∈ S0, if 0 < degW φ u then
          (wNet φ v u / degW φ u) * ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x) else 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro v hv
      exact hcov_bound v (Finset.mem_compl.mp (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2
    -- Bound BOTH double sums in terms of `T := ∑ u ∈ S0, ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x)`!
    set T := ∑ u ∈ S0, ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x)
    have hS1 : ∑ v ∈ S_cov, ∑ u ∈ S0, wNet φ v u * binEnt (qEdge v u) ≤ T := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro u _
      calc
        ∑ v ∈ S_cov, wNet φ v u * binEnt (qEdge v u)
          ≤ ∑ v : Fin n, wNet φ v u * binEnt (qEdge v u) :=
            Finset.sum_le_univ_sum_of_nonneg (fun v => mul_nonneg (wNet_nonneg φ v u) (hbin_nn v u))
        _ = ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x) :=
            Finset.sum_congr rfl (fun x _ => by rw [wNet_symm φ x u, hqEdge_symm x u])
    have hS2 : ∑ v ∈ S_cov, ∑ u ∈ S0, (if 0 < degW φ u then
          (wNet φ v u / degW φ u) * ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x) else 0) ≤ T := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro u _
      by_cases hdu : 0 < degW φ u
      · simp only [hdu, ↓reduceIte, ← Finset.sum_mul, ← Finset.sum_div]
        have hfrac : (∑ v ∈ S_cov, wNet φ v u) / degW φ u ≤ 1 := by
          rw [div_le_one hdu]
          calc ∑ v ∈ S_cov, wNet φ v u ≤ ∑ v : Fin n, wNet φ v u :=
                Finset.sum_le_univ_sum_of_nonneg (fun v => wNet_nonneg φ v u)
            _ = degW φ u := by unfold degW; exact Finset.sum_congr rfl (fun v _ => wNet_symm φ v u)
        have hinner0 : 0 ≤ ∑ x : Fin n, wNet φ u x * binEnt (qEdge u x) :=
          Finset.sum_nonneg (fun x _ => mul_nonneg (wNet_nonneg φ u x) (hbin_nn u x))
        nlinarith
      · simp only [hdu, ↓reduceIte, Finset.sum_const_zero]
        exact Finset.sum_nonneg (fun x _ => mul_nonneg (wNet_nonneg φ u x) (hbin_nn u x))
    -- Apply `binEnt_le_linear` with `M_sg = 30` to `T`!
    have hT_le : T ≤ M_sg * (2 * ∑ z : Fin n → Bool, μ z * W_viol_H φ S0 z) +
        Real.exp (-M_sg) * ∑ u ∈ S0, degW φ u := by
      have htan : T ≤ ∑ u ∈ S0, ∑ x : Fin n, wNet φ u x * (M_sg * qEdge u x + Real.exp (-M_sg)) := by
        unfold T; apply Finset.sum_le_sum; intro u _; apply Finset.sum_le_sum; intro x _
        exact mul_le_mul_of_nonneg_left (binEnt_le_linear (hqEdge_01 u x).1 (hqEdge_01 u x).2 M_sg) (wNet_nonneg φ u x)
      have hsplitT : ∑ u ∈ S0, ∑ x : Fin n, wNet φ u x * (M_sg * qEdge u x + Real.exp (-M_sg)) =
          M_sg * (∑ u ∈ S0, ∑ x : Fin n, wNet φ u x * qEdge u x) + Real.exp (-M_sg) * ∑ u ∈ S0, degW φ u := by
        have h1' : ∀ u ∈ S0, ∑ x : Fin n, wNet φ u x * (M_sg * qEdge u x + Real.exp (-M_sg)) =
            M_sg * (∑ x : Fin n, wNet φ u x * qEdge u x) + Real.exp (-M_sg) * degW φ u := by
          intro u _
          have h2' : ∀ x : Fin n, wNet φ u x * (M_sg * qEdge u x + Real.exp (-M_sg)) =
              M_sg * (wNet φ u x * qEdge u x) + Real.exp (-M_sg) * wNet φ u x := fun x => by ring
          simp_rw [h2', Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
        rw [Finset.sum_congr rfl h1', Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      -- Show `∑ u ∈ S0, ∑ x, wNet φ u x * qEdge u x ≤ 2 * ∑ z, μ z * W_viol_H φ S0 z`!
      have hq_le_W : ∑ u ∈ S0, ∑ x : Fin n, wNet φ u x * qEdge u x ≤
          2 * ∑ z : Fin n → Bool, μ z * W_viol_H φ S0 z := by
        have hlhs_swap : ∑ u ∈ S0, ∑ x : Fin n, wNet φ u x * qEdge u x =
            ∑ z : Fin n → Bool, μ z * ∑ u ∈ S0, ∑ x : Fin n, if (z u != z x) ≠ tau φ u x then wNet φ u x else 0 := by
          unfold qEdge
          have h1' : ∀ u ∈ S0, ∑ x : Fin n, wNet φ u x * (∑ z : Fin n → Bool, if (z u != z x) = tau φ u x then 0 else μ z) =
              ∑ z : Fin n → Bool, μ z * ∑ x : Fin n, if (z u != z x) ≠ tau φ u x then wNet φ u x else 0 := by
            intro u _
            have h2' : ∀ x : Fin n, wNet φ u x * (∑ z : Fin n → Bool, if (z u != z x) = tau φ u x then 0 else μ z) =
                ∑ z : Fin n → Bool, μ z * (if (z u != z x) ≠ tau φ u x then wNet φ u x else 0) := by
              intro x; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _
              by_cases h : (z u != z x) = tau φ u x
              · simp [h]
              · simp [h]; ring
            simp_rw [h2']; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro z _; rw [← Finset.mul_sum]
          rw [Finset.sum_congr rfl h1', Finset.sum_comm]
          apply Finset.sum_congr rfl; intro z _; rw [← Finset.mul_sum]
        rw [hlhs_swap, Finset.mul_sum]
        apply Finset.sum_le_sum; intro z _
        have hmul_eq : 2 * (μ z * W_viol_H φ S0 z) =
            μ z * ∑ u : Fin n, ∑ x : Fin n, if (u ∈ S0 ∨ x ∈ S0) ∧ (z u != z x) ≠ tau φ u x then wNet φ u x else 0 := by
          unfold W_viol_H; ring
        rw [hmul_eq]
        apply mul_le_mul_of_nonneg_left _ (hμ.1 z)
        calc
          ∑ u ∈ S0, ∑ x : Fin n, (if (z u != z x) ≠ tau φ u x then wNet φ u x else 0)
            = ∑ u ∈ S0, ∑ x : Fin n, (if (u ∈ S0 ∨ x ∈ S0) ∧ (z u != z x) ≠ tau φ u x then wNet φ u x else 0) :=
              Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun x _ => by simp [hu]))
          _ ≤ ∑ u : Fin n, ∑ x : Fin n, (if (u ∈ S0 ∨ x ∈ S0) ∧ (z u != z x) ≠ tau φ u x then wNet φ u x else 0) :=
              Finset.sum_le_univ_sum_of_nonneg (fun u => Finset.sum_nonneg (fun x _ => by split_ifs; exact wNet_nonneg φ u x; exact le_rfl))
      have hM0 : (0 : ℝ) ≤ M_sg := by unfold M_sg; norm_num
      linarith [mul_le_mul_of_nonneg_left hq_le_W hM0]
    -- Combine constants: `402 * (1 + 1 / η_sg) = 402402`, `402402 * 2 * 30 = 24144120 ≤ 30000000 = β_sg`!
    have hcoeff : (402 : ℝ) + 402 / η_sg = 402402 := by unfold η_sg; norm_num
    have hW_nn : 0 ≤ ∑ z : Fin n → Bool, μ z * W_viol_H φ S0 z :=
      Finset.sum_nonneg (fun z _ => mul_nonneg (hμ.1 z) (W_viol_H_nonneg φ S0 z))
    have hD_nn : 0 ≤ ∑ u ∈ S0, degW φ u := Finset.sum_nonneg (fun u _ => degW_nonneg φ u)
    have hexp : Real.exp (-M_sg) ≤ 1 / 1000000000 := by unfold M_sg; exact exp_neg_thirty_le
    have hbound1 : (402 + 402 / η_sg) * T ≤ (402402 : ℝ) * (M_sg * (2 * ∑ z : Fin n → Bool, μ z * W_viol_H φ S0 z) +
        (1 / 1000000000 : ℝ) * ∑ u ∈ S0, degW φ u) := by
      rw [hcoeff]
      have h2 := mul_le_mul_of_nonneg_right hexp hD_nn
      nlinarith
    have hbound2 : (402402 : ℝ) * (M_sg * (2 * ∑ z : Fin n → Bool, μ z * W_viol_H φ S0 z) +
        (1 / 1000000000 : ℝ) * ∑ u ∈ S0, degW φ u) ≤
        β_sg * (∑ z : Fin n → Bool, μ z * W_viol_H φ S0 z) + (1 / 1000 : ℝ) * ∑ u ∈ S0, degW φ u := by
      unfold M_sg β_sg; nlinarith
    have hη_pos : (0 : ℝ) ≤ 402 / η_sg := by unfold η_sg; norm_num
    nlinarith
  -- Assemble the 3 disjoint pieces (`S0`, `S_uncov`, `S_cov`)!
  have hpart_sum :
      ∑ v : Fin n, d v * condEnt (fun x => x v) (prefPrevMap ord (ord.symm v)) μ =
      (∑ v ∈ S0, d v * condEnt (fun x => x v) (prefPrevMap ord (ord.symm v)) μ) +
      (∑ v ∈ S_uncov, d v * condEnt (fun x => x v) (prefPrevMap ord (ord.symm v)) μ) +
      (∑ v ∈ S_cov, d v * condEnt (fun x => x v) (prefPrevMap ord (ord.symm v)) μ) := by
    have h1 := (Finset.sum_compl_add_sum S0 (fun v => d v * condEnt (fun x => x v) (prefPrevMap ord (ord.symm v)) μ)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not S0ᶜ (fun v => degIn φ S0 v ≤ 2 * degCase2 v)
      (fun v => d v * condEnt (fun x => x v) (prefPrevMap ord (ord.symm v)) μ)).symm
    linarith
  unfold gibbsObj
  rw [hF_eq, hpart_sum]
  linarith

/-- Uniform single-vertex membership probability: for `k ≤ n`, `Pr_π[u ∈ prefSet π k] = k / n`! -/
lemma perm_prob_mem_prefSet {n : Nat} {k : Nat} (hkn : k ≤ n) (hn : 0 < n) (u : Fin n) :
    (1 / (Nat.factorial n : ℝ)) *
      ∑ π : Equiv.Perm (Fin n), (if u ∈ prefSet π k then (1 : ℝ) else 0) =
      (k : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := factorial_pos_real n
  -- Each position `j : Fin n` has `Pr_π[π.symm u = j] = 1 / n` (by left swap symmetry)!
  have hsym : ∀ v : Fin n,
      (∑ π : Equiv.Perm (Fin n), if u ∈ prefSet π k then (1 : ℝ) else 0) =
      (∑ π : Equiv.Perm (Fin n), if v ∈ prefSet π k then (1 : ℝ) else 0) := by
    intro v
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap u v)) _ _ (fun π => ?_)
    have h1 : ((Equiv.swap u v) * π).symm v = π.symm u := by
      simp [Equiv.Perm.mul_def]
    change (if u ∈ prefSet π k then (1 : ℝ) else 0) = if v ∈ prefSet ((Equiv.swap u v) * π) k then (1 : ℝ) else 0
    simp [prefSet, h1]
  have hsum_all : ∑ v : Fin n, ∑ π : Equiv.Perm (Fin n), (if v ∈ prefSet π k then (1 : ℝ) else 0) =
      (k : ℝ) * (Nat.factorial n : ℝ) := by
    rw [Finset.sum_comm]
    have hper : ∀ π : Equiv.Perm (Fin n), (∑ v : Fin n, if v ∈ prefSet π k then (1 : ℝ) else 0) = (k : ℝ) := by
      intro π; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Finset.univ : Finset (Fin n)).filter (fun v => v ∈ prefSet π k)).card = k := by
        have heq : (Finset.univ : Finset (Fin n)).filter (fun v => v ∈ prefSet π k) = prefSet π k := by
          ext v; simp
        rw [heq]
        have hbij : (prefSet π k).card = (Finset.range k).card :=
          Finset.card_bij (fun v _ => (π.symm v).val)
            (fun v hv => Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
            (fun v₁ _ v₂ _ h => π.symm.injective (Fin.ext h))
            (fun j hj => ⟨π ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hkn⟩,
              by simp [prefSet, Finset.mem_range.mp hj], by simp⟩)
        rw [hbij, Finset.card_range]
      exact_mod_cast hcard
    simp_rw [hper]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_fin]; ring
  have hconst : ∑ v : Fin n, ∑ π : Equiv.Perm (Fin n), (if v ∈ prefSet π k then (1 : ℝ) else 0) =
      (n : ℝ) * ∑ π : Equiv.Perm (Fin n), (if u ∈ prefSet π k then (1 : ℝ) else 0) := by
    rw [Finset.sum_congr rfl (fun v _ => (hsym v).symm), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst] at hsum_all
  field_simp [ne_of_gt hfact_pos, ne_of_gt hn_pos]
  linarith

/-- **STEP 2 RANDOM-ORDER BOUND**:
For `n ≥ N0_sg`, if `W_heavy α_sg φ ≤ γ_sg * W_simple φ`, then
`E_π[Ψ(H_{k_0})] ≤ (15 / 1000) * W_simple φ`! -/
theorem step2_rom_upper_bound {n : Nat} (hn : N0_sg ≤ n) (φ : WCNF n)
    (hlight : W_heavy α_sg φ ≤ γ_sg * W_simple φ) :
    (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
      gibbsObj (dhat φ (prefSet π (k0_sg n))) (ordOf (dhat φ (prefSet π (k0_sg n)))) β_sg
        (W_viol_H φ (prefSet π (k0_sg n)))
        (optDist (dhat φ (prefSet π (k0_sg n))) (ordOf (dhat φ (prefSet π (k0_sg n)))) β_sg
          (W_viol_H φ (prefSet π (k0_sg n)))) ≤
      (15 / 1000 : ℝ) * W_simple φ := by
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := factorial_pos_real n
  have hn_pos : 0 < n := by unfold N0_sg at hn; omega
  have hk0_le : k0_sg n ≤ n := by unfold k0_sg; omega
  -- Apply `step2_pointwise_bound` for each `π`, then average over `π`!
  have hper : ∀ π : Equiv.Perm (Fin n),
      gibbsObj (dhat φ (prefSet π (k0_sg n))) (ordOf (dhat φ (prefSet π (k0_sg n)))) β_sg
        (W_viol_H φ (prefSet π (k0_sg n)))
        (optDist (dhat φ (prefSet π (k0_sg n))) (ordOf (dhat φ (prefSet π (k0_sg n)))) β_sg
          (W_viol_H φ (prefSet π (k0_sg n)))) ≤
      (1 + 1 / 1000 : ℝ) * (∑ u ∈ prefSet π (k0_sg n), degW φ u) +
      2 * (((n : ℝ) - 1) / (k0_sg n : ℝ)) *
        ∑ u ∈ prefSet π (k0_sg n), ((η_sg + α_sg) * degW φ u + degHeavy φ u) :=
    fun π => step2_pointwise_bound hn φ (prefSet π (k0_sg n)) (optDist_mem _ _ _ _)
  have havg_sum : ∀ f : Fin n → ℝ,
      (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), (∑ u ∈ prefSet π (k0_sg n), f u) =
      ((k0_sg n : ℝ) / (n : ℝ)) * ∑ u : Fin n, f u := by
    intro f
    have h1 : ∀ π : Equiv.Perm (Fin n), (∑ u ∈ prefSet π (k0_sg n), f u) =
        ∑ u : Fin n, f u * (if u ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) := by
      intro π
      trans (∑ u ∈ (Finset.univ : Finset (Fin n)).filter (fun u => u ∈ prefSet π (k0_sg n)), f u)
      · congr 1; ext u; simp
      · rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
    simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.mul_sum]
    have hp := perm_prob_mem_prefSet hk0_le hn_pos u
    calc
      (1 / (Nat.factorial n : ℝ)) * (f u * ∑ π : Equiv.Perm (Fin n), if u ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0)
        = f u * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), if u ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) := by ring
      _ = f u * ((k0_sg n : ℝ) / (n : ℝ)) := by rw [hp]
      _ = ((k0_sg n : ℝ) / (n : ℝ)) * f u := by ring
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun π _ => hper π)
  have havg := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (le_of_lt hfact_pos))
  rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum] at havg
  have hlhs_simp :
      (1 / (Nat.factorial n : ℝ)) * ((1 + 1 / 1000 : ℝ) * ∑ π : Equiv.Perm (Fin n), ∑ u ∈ prefSet π (k0_sg n), degW φ u) +
      (1 / (Nat.factorial n : ℝ)) * (2 * (((n : ℝ) - 1) / (k0_sg n : ℝ)) *
        ∑ π : Equiv.Perm (Fin n), ∑ u ∈ prefSet π (k0_sg n), ((η_sg + α_sg) * degW φ u + degHeavy φ u)) =
      (1 + 1 / 1000 : ℝ) * (((k0_sg n : ℝ) / (n : ℝ)) * (2 * W_simple φ)) +
      2 * (((n : ℝ) - 1) / (n : ℝ)) * ((η_sg + α_sg) * (2 * W_simple φ) + 2 * W_heavy α_sg φ) := by
    have hD : ∑ u : Fin n, degW φ u = 2 * W_simple φ := by unfold W_simple; ring
    have hDH : ∑ u : Fin n, ((η_sg + α_sg) * degW φ u + degHeavy φ u) =
        (η_sg + α_sg) * (2 * W_simple φ) + 2 * W_heavy α_sg φ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hD, sum_degHeavy_eq]
    have h1 := havg_sum (degW φ)
    have h2 := havg_sum (fun u => (η_sg + α_sg) * degW φ u + degHeavy φ u)
    have hk0_ne : (k0_sg n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (k0_sg_pos hn))
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn_pos)
    have hcancel : (((n : ℝ) - 1) / (k0_sg n : ℝ)) * ((k0_sg n : ℝ) / (n : ℝ)) = ((n : ℝ) - 1) / (n : ℝ) := by
      field_simp [hk0_ne, hn_ne]
    calc
      (1 / (Nat.factorial n : ℝ)) * ((1 + 1 / 1000 : ℝ) * ∑ π, ∑ u ∈ prefSet π (k0_sg n), degW φ u) +
          (1 / (Nat.factorial n : ℝ)) * (2 * (((n : ℝ) - 1) / (k0_sg n : ℝ)) *
            ∑ π, ∑ u ∈ prefSet π (k0_sg n), ((η_sg + α_sg) * degW φ u + degHeavy φ u))
        = (1 + 1 / 1000 : ℝ) * ((1 / (Nat.factorial n : ℝ)) * ∑ π, ∑ u ∈ prefSet π (k0_sg n), degW φ u) +
          2 * (((n : ℝ) - 1) / (k0_sg n : ℝ)) *
            ((1 / (Nat.factorial n : ℝ)) * ∑ π, ∑ u ∈ prefSet π (k0_sg n), ((η_sg + α_sg) * degW φ u + degHeavy φ u)) := by ring
      _ = (1 + 1 / 1000 : ℝ) * (((k0_sg n : ℝ) / (n : ℝ)) * ∑ u, degW φ u) +
          2 * (((n : ℝ) - 1) / (k0_sg n : ℝ)) * (((k0_sg n : ℝ) / (n : ℝ)) *
            ∑ u, ((η_sg + α_sg) * degW φ u + degHeavy φ u)) := by rw [h1, h2]
      _ = (1 + 1 / 1000 : ℝ) * (((k0_sg n : ℝ) / (n : ℝ)) * (2 * W_simple φ)) +
          2 * ((((n : ℝ) - 1) / (k0_sg n : ℝ)) * ((k0_sg n : ℝ) / (n : ℝ))) *
            ((η_sg + α_sg) * (2 * W_simple φ) + 2 * W_heavy α_sg φ) := by rw [hD, hDH]; ring
      _ = _ := by rw [hcancel]
  rw [hlhs_simp] at havg
  have hW0 : 0 ≤ W_simple φ := W_simple_nonneg φ
  have hk0n := k0_div_n_le hn
  have hn1n : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [div_le_one hn_r]; linarith
  have hterm1 : (1 + 1 / 1000 : ℝ) * (((k0_sg n : ℝ) / (n : ℝ)) * (2 * W_simple φ)) ≤
      (1001 / 100000 : ℝ) * W_simple φ := by nlinarith
  have hterm2 : 2 * (((n : ℝ) - 1) / (n : ℝ)) * ((η_sg + α_sg) * (2 * W_simple φ) + 2 * W_heavy α_sg φ) ≤
      (408 / 100000 : ℝ) * W_simple φ := by
    have hinner : (η_sg + α_sg) * (2 * W_simple φ) + 2 * W_heavy α_sg φ ≤ (204 / 100000 : ℝ) * W_simple φ := by
      have hγ : γ_sg = 1 / 100000 := rfl
      have hη : η_sg = 1 / 1000 := rfl
      have hα : α_sg = 1 / 100000 := rfl
      rw [hγ] at hlight
      have hterm : (η_sg + α_sg) * (2 * W_simple φ) = (1 / 1000 + 1 / 100000) * (2 * W_simple φ) := by
        rw [hη, hα]
      linarith
    have hinner0 : 0 ≤ (η_sg + α_sg) * (2 * W_simple φ) + 2 * W_heavy α_sg φ := by
      have hH0 : 0 ≤ W_heavy α_sg φ := W_heavy_nonneg α_sg φ
      have hηα : 0 ≤ η_sg + α_sg := by unfold η_sg α_sg; norm_num
      nlinarith
    have hn1n0 : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
    nlinarith
  linarith


/- ========================================================================= -/
/- proofs/dev/Part4c_ScaleGibbsMain.lean -/
/- ========================================================================= -/




/-! ### Part 4c: Hypergeometric Chebyshev, Step-3 Bregman Telescoping, Hockey-Stick & `algScaleGibbs_rom_gain` -/

lemma perm_prob_not_mem_prefSet {n k : Nat} (hkn : k ≤ n) (hn : 0 < n) (u : Fin n) :
    (1 / (Nat.factorial n : ℝ)) *
      ∑ π : Equiv.Perm (Fin n), (if u ∉ prefSet π k then (1 : ℝ) else 0) =
      ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
  have hmem := perm_prob_mem_prefSet hkn hn u
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := factorial_pos_real n
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  have hsum_one : (1 / (Nat.factorial n : ℝ)) *
      ∑ π : Equiv.Perm (Fin n),
        ((if u ∈ prefSet π k then (1 : ℝ) else 0) + (if u ∉ prefSet π k then (1 : ℝ) else 0)) = 1 := by
    have h1 : ∀ π : Equiv.Perm (Fin n),
        (if u ∈ prefSet π k then (1 : ℝ) else 0) + (if u ∉ prefSet π k then (1 : ℝ) else 0) = 1 := by
      intro π; by_cases h : u ∈ prefSet π k <;> simp [h]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [ne_of_gt hfact_pos]
  rw [Finset.sum_add_distrib, mul_add, hmem] at hsum_one
  have hfrac : 1 - (k : ℝ) / (n : ℝ) = ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
    field_simp [hn_ne]
  linarith

lemma card_fin_lt (n k : Nat) (hkn : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun a => a.val < k)).card = k := by
  have hbij : ((Finset.univ : Finset (Fin n)).filter (fun a => a.val < k)).card = (Finset.range k).card :=
    Finset.card_bij (fun a _ => a.val)
      (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
      (fun a₁ _ a₂ _ h => Fin.ext h)
      (fun j hj => ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hkn⟩,
        by simp [Finset.mem_range.mp hj], rfl⟩)
  rw [hbij, Finset.card_range]

lemma card_fin_ge (n k : Nat) (hkn : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun a => k ≤ a.val)).card = n - k := by
  have hdisj : Disjoint ((Finset.univ : Finset (Fin n)).filter (fun a => a.val < k))
      ((Finset.univ : Finset (Fin n)).filter (fun a => k ≤ a.val)) := by
    rw [Finset.disjoint_left]; intro a ha hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega
  have hunion : ((Finset.univ : Finset (Fin n)).filter (fun a => a.val < k)) ∪
      ((Finset.univ : Finset (Fin n)).filter (fun a => k ≤ a.val)) = Finset.univ := by
    ext a; simp; omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, card_fin_lt n k hkn] at hcard
  omega

lemma perm_prob_not_mem_and_mem {n k : Nat} (hkn : k ≤ n) (_hn2 : 2 ≤ n)
    {u x : Fin n} (hux : u ≠ x) :
    (1 / (Nat.factorial n : ℝ)) *
      ∑ π : Equiv.Perm (Fin n), (if u ∉ prefSet π k ∧ x ∈ prefSet π k then (1 : ℝ) else 0) =
      (((n : ℝ) - (k : ℝ)) * (k : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hdecomp : ∀ π : Equiv.Perm (Fin n),
      (if u ∉ prefSet π k ∧ x ∈ prefSet π k then (1 : ℝ) else 0) =
      ∑ a : Fin n, ∑ b : Fin n,
        if k ≤ a.val ∧ b.val < k ∧ π.symm u = a ∧ π.symm x = b then (1 : ℝ) else 0 := by
    intro π
    have hinner : ∀ a : Fin n,
        (∑ b : Fin n, if k ≤ a.val ∧ b.val < k ∧ π.symm u = a ∧ π.symm x = b then (1 : ℝ) else 0) =
        if k ≤ a.val ∧ (π.symm x).val < k ∧ π.symm u = a then (1 : ℝ) else 0 := by
      intro a
      rw [Finset.sum_eq_single (π.symm x)]
      · split_ifs <;> tauto
      · intro b _ hb; rw [ite_eq_right (fun h => hb h.2.2.2.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_eq_single (π.symm u)]
    · have hiff : (u ∉ prefSet π k ∧ x ∈ prefSet π k) ↔
          (k ≤ (π.symm u).val ∧ (π.symm x).val < k ∧ π.symm u = π.symm u) := by
        simp [prefSet]
      by_cases h : u ∉ prefSet π k ∧ x ∈ prefSet π k
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    · intro a _ ha; rw [ite_eq_right (fun h => ha h.2.2.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hdecomp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))]
  rw [Finset.mul_sum]
  have hterm : ∀ a : Fin n,
      (1 / (Nat.factorial n : ℝ)) *
        (∑ b : Fin n, ∑ π : Equiv.Perm (Fin n),
          if k ≤ a.val ∧ b.val < k ∧ π.symm u = a ∧ π.symm x = b then (1 : ℝ) else 0) =
      (if k ≤ a.val then (1 : ℝ) else 0) *
        ((∑ b : Fin n, if b.val < k then (1 : ℝ) else 0) * (1 / ((n : ℝ) * ((n : ℝ) - 1)))) := by
    intro a
    rw [Finset.mul_sum]
    by_cases ha : k ≤ a.val
    · rw [ite_eq_left ha, one_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _
      by_cases hb : b.val < k
      · rw [ite_eq_left hb, one_mul]
        have hab : a ≠ b := by intro h; subst h; omega
        have hsum_eq : (∑ π : Equiv.Perm (Fin n),
            if k ≤ a.val ∧ b.val < k ∧ π.symm u = a ∧ π.symm x = b then (1 : ℝ) else 0) =
            (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              (fun π => π.symm u = a ∧ π.symm x = b)).card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro π _
          by_cases hp : π.symm u = a ∧ π.symm x = b
          · rw [ite_eq_left ⟨ha, hb, hp⟩, ite_eq_left hp]; norm_num
          · rw [ite_eq_right (fun h => hp h.2.2), ite_eq_right hp]
        rw [hsum_eq]; exact perm_pair_prob hux hab
      · rw [ite_eq_right hb, zero_mul]
        have hzero : ∀ π : Equiv.Perm (Fin n),
            (if k ≤ a.val ∧ b.val < k ∧ π.symm u = a ∧ π.symm x = b then (1 : ℝ) else 0) = 0 := by
          intro π; exact ite_eq_right (fun h => hb h.2.1)
        simp_rw [hzero, Finset.sum_const_zero, mul_zero]
    · rw [ite_eq_right ha, zero_mul]
      have hzero : ∀ b : Fin n, ∀ π : Equiv.Perm (Fin n),
          (if k ≤ a.val ∧ b.val < k ∧ π.symm u = a ∧ π.symm x = b then (1 : ℝ) else 0) = 0 := by
        intro b π; exact ite_eq_right (fun h => ha h.1)
      simp_rw [hzero, Finset.sum_const_zero, mul_zero, Finset.sum_const_zero]
  simp_rw [hterm, ← Finset.sum_mul]
  have ha_cnt : (∑ a : Fin n, if k ≤ a.val then (1 : ℝ) else 0) = (n : ℝ) - (k : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_fin_ge n k hkn]
    rw [Nat.cast_sub hkn]
  have hb_cnt : (∑ b : Fin n, if b.val < k then (1 : ℝ) else 0) = (k : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_fin_lt n k hkn]
  rw [ha_cnt, hb_cnt]; ring

lemma perm_prob_not_mem_and_two_mem {n k : Nat} (hkn : k ≤ n) (_hn3 : 3 ≤ n)
    {u x y : Fin n} (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) :
    (1 / (Nat.factorial n : ℝ)) *
      ∑ π : Equiv.Perm (Fin n), (if u ∉ prefSet π k ∧ x ∈ prefSet π k ∧ y ∈ prefSet π k then (1 : ℝ) else 0) =
      (((n : ℝ) - (k : ℝ)) * (k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  have hdecomp : ∀ π : Equiv.Perm (Fin n),
      (if u ∉ prefSet π k ∧ x ∈ prefSet π k ∧ y ∈ prefSet π k then (1 : ℝ) else 0) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if k ≤ a.val ∧ b.val < k ∧ c.val < k ∧ b ≠ c ∧
          π.symm u = a ∧ π.symm x = b ∧ π.symm y = c then (1 : ℝ) else 0 := by
    intro π
    have h1 : ∀ a b : Fin n,
        (∑ c : Fin n, if k ≤ a.val ∧ b.val < k ∧ c.val < k ∧ b ≠ c ∧
            π.symm u = a ∧ π.symm x = b ∧ π.symm y = c then (1 : ℝ) else 0) =
        if k ≤ a.val ∧ b.val < k ∧ (π.symm y).val < k ∧ b ≠ π.symm y ∧
            π.symm u = a ∧ π.symm x = b then (1 : ℝ) else 0 := by
      intro a b
      rw [Finset.sum_eq_single (π.symm y)]
      · split_ifs <;> tauto
      · intro c _ hc; exact ite_eq_right (fun h => hc h.2.2.2.2.2.2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    have h2 : ∀ a : Fin n,
        (∑ b : Fin n, if k ≤ a.val ∧ b.val < k ∧ (π.symm y).val < k ∧ b ≠ π.symm y ∧
            π.symm u = a ∧ π.symm x = b then (1 : ℝ) else 0) =
        if k ≤ a.val ∧ (π.symm x).val < k ∧ (π.symm y).val < k ∧ π.symm x ≠ π.symm y ∧
            π.symm u = a then (1 : ℝ) else 0 := by
      intro a
      rw [Finset.sum_eq_single (π.symm x)]
      · split_ifs <;> tauto
      · intro b _ hb; exact ite_eq_right (fun h => hb h.2.2.2.2.2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h2]
    rw [Finset.sum_eq_single (π.symm u)]
    · have hne_xy : π.symm x ≠ π.symm y := fun h => hxy (π.symm.injective h)
      have hiff : (u ∉ prefSet π k ∧ x ∈ prefSet π k ∧ y ∈ prefSet π k) ↔
          (k ≤ (π.symm u).val ∧ (π.symm x).val < k ∧ (π.symm y).val < k ∧
            π.symm x ≠ π.symm y ∧ π.symm u = π.symm u) := by
        simp [prefSet, hne_xy]
      by_cases h : u ∉ prefSet π k ∧ x ∈ prefSet π k ∧ y ∈ prefSet π k
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    · intro a _ ha; exact ite_eq_right (fun h => ha h.2.2.2.2.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hdecomp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))]
  rw [Finset.mul_sum]
  have hterm : ∀ a : Fin n,
      (1 / (Nat.factorial n : ℝ)) *
        (∑ b : Fin n, ∑ c : Fin n, ∑ π : Equiv.Perm (Fin n),
          if k ≤ a.val ∧ b.val < k ∧ c.val < k ∧ b ≠ c ∧
            π.symm u = a ∧ π.symm x = b ∧ π.symm y = c then (1 : ℝ) else 0) =
      (if k ≤ a.val then (1 : ℝ) else 0) *
        ((∑ b : Fin n, if b.val < k then ∑ c : Fin n, if c.val < k ∧ b ≠ c then (1 : ℝ) else 0 else 0) *
          (1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)))) := by
    intro a
    by_cases ha : k ≤ a.val
    · rw [ite_eq_left ha, one_mul, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _
      by_cases hb : b.val < k
      · rw [ite_eq_left hb, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro c _
        by_cases hc : c.val < k ∧ b ≠ c
        · rw [ite_eq_left hc, one_mul]
          have hab : a ≠ b := by intro h; subst h; omega
          have hac : a ≠ c := by intro h; subst h; omega
          have hsum_eq : (∑ π : Equiv.Perm (Fin n),
              if k ≤ a.val ∧ b.val < k ∧ c.val < k ∧ b ≠ c ∧
                π.symm u = a ∧ π.symm x = b ∧ π.symm y = c then (1 : ℝ) else 0) =
              (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
                (fun π => π.symm u = a ∧ π.symm x = b ∧ π.symm y = c)).card : ℝ) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
            apply Finset.sum_congr rfl; intro π _
            by_cases hp : π.symm u = a ∧ π.symm x = b ∧ π.symm y = c
            · rw [ite_eq_left ⟨ha, hb, hc.1, hc.2, hp⟩, ite_eq_left hp]; norm_num
            · rw [ite_eq_right (fun h => hp h.2.2.2.2), ite_eq_right hp]
          rw [hsum_eq]; exact perm_triple_prob hux huy hxy hab hac hc.2
        · rw [ite_eq_right hc, zero_mul]
          have hzero : ∀ π : Equiv.Perm (Fin n),
              (if k ≤ a.val ∧ b.val < k ∧ c.val < k ∧ b ≠ c ∧
                π.symm u = a ∧ π.symm x = b ∧ π.symm y = c then (1 : ℝ) else 0) = 0 := by
            intro π; exact ite_eq_right (fun h => hc ⟨h.2.2.1, h.2.2.2.1⟩)
          simp_rw [hzero, Finset.sum_const_zero, mul_zero]
      · rw [ite_eq_right hb, zero_mul]
        have hzero : ∀ c : Fin n, ∀ π : Equiv.Perm (Fin n),
            (if k ≤ a.val ∧ b.val < k ∧ c.val < k ∧ b ≠ c ∧
              π.symm u = a ∧ π.symm x = b ∧ π.symm y = c then (1 : ℝ) else 0) = 0 := by
          intro c π; exact ite_eq_right (fun h => hb h.2.1)
        simp_rw [hzero, Finset.sum_const_zero, mul_zero]
    · rw [ite_eq_right ha, zero_mul]
      have hzero : ∀ b c : Fin n, ∀ π : Equiv.Perm (Fin n),
          (if k ≤ a.val ∧ b.val < k ∧ c.val < k ∧ b ≠ c ∧
            π.symm u = a ∧ π.symm x = b ∧ π.symm y = c then (1 : ℝ) else 0) = 0 := by
        intro b c π; exact ite_eq_right (fun h => ha h.1)
      simp_rw [hzero, Finset.sum_const_zero, mul_zero]
  simp_rw [hterm, ← Finset.sum_mul]
  have ha_cnt : (∑ a : Fin n, if k ≤ a.val then (1 : ℝ) else 0) = (n : ℝ) - (k : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_fin_ge n k hkn]
    rw [Nat.cast_sub hkn]
  have hbc_cnt : (∑ b : Fin n, if b.val < k then
      ∑ c : Fin n, if c.val < k ∧ b ≠ c then (1 : ℝ) else 0 else 0) = (k : ℝ) * ((k : ℝ) - 1) := by
    have hin : ∀ b : Fin n, b.val < k →
        (∑ c : Fin n, if c.val < k ∧ b ≠ c then (1 : ℝ) else 0) = (k : ℝ) - 1 := by
      intro b hb
      have h1 : (∑ c : Fin n, if c.val < k ∧ b ≠ c then (1 : ℝ) else 0) + (1 : ℝ) =
          ∑ c : Fin n, if c.val < k then (1 : ℝ) else 0 := by
        have hsplit : (∑ c : Fin n, if c.val < k then (1 : ℝ) else 0) =
            (∑ c : Fin n, if c.val < k ∧ b ≠ c then (1 : ℝ) else 0) +
            (∑ c : Fin n, if c.val < k ∧ b = c then (1 : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro c _
          by_cases h1 : c.val < k <;> by_cases h2 : b = c <;> simp [h1, h2]
        rw [hsplit]
        have hsingle : (∑ c : Fin n, if c.val < k ∧ b = c then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single b]
          · simp [hb]
          · intro c _ hc; exact ite_eq_right (fun h => hc h.2.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsingle]
      have hlt : (∑ c : Fin n, if c.val < k then (1 : ℝ) else 0) = (k : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_fin_lt n k hkn]
      linarith
    trans (∑ b : Fin n, if b.val < k then ((k : ℝ) - 1) else 0)
    · apply Finset.sum_congr rfl; intro b _
      by_cases hb : b.val < k
      · rw [ite_eq_left hb, ite_eq_left hb]; exact hin b hb
      · rw [ite_eq_right hb, ite_eq_right hb]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_fin_lt n k hkn]
  rw [ha_cnt, hbc_cnt]; ring

lemma perm_prob_two_not_mem {n k : Nat} (hkn : k ≤ n) (_hn2 : 2 ≤ n)
    {u v : Fin n} (huv : u ≠ v) :
    (1 / (Nat.factorial n : ℝ)) *
      ∑ π : Equiv.Perm (Fin n), (if u ∉ prefSet π k ∧ v ∉ prefSet π k then (1 : ℝ) else 0) =
      (((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hdecomp : ∀ π : Equiv.Perm (Fin n),
      (if u ∉ prefSet π k ∧ v ∉ prefSet π k then (1 : ℝ) else 0) =
      ∑ a : Fin n, ∑ b : Fin n,
        if k ≤ a.val ∧ k ≤ b.val ∧ a ≠ b ∧ π.symm u = a ∧ π.symm v = b then (1 : ℝ) else 0 := by
    intro π
    have hinner : ∀ a : Fin n,
        (∑ b : Fin n, if k ≤ a.val ∧ k ≤ b.val ∧ a ≠ b ∧ π.symm u = a ∧ π.symm v = b then (1 : ℝ) else 0) =
        if k ≤ a.val ∧ k ≤ (π.symm v).val ∧ a ≠ π.symm v ∧ π.symm u = a then (1 : ℝ) else 0 := by
      intro a
      rw [Finset.sum_eq_single (π.symm v)]
      · split_ifs <;> tauto
      · intro b _ hb; exact ite_eq_right (fun h => hb h.2.2.2.2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_eq_single (π.symm u)]
    · have hne : π.symm u ≠ π.symm v := fun h => huv (π.symm.injective h)
      have hiff : (u ∉ prefSet π k ∧ v ∉ prefSet π k) ↔
          (k ≤ (π.symm u).val ∧ k ≤ (π.symm v).val ∧ π.symm u ≠ π.symm v ∧ π.symm u = π.symm u) := by
        simp [prefSet, hne]
      by_cases h : u ∉ prefSet π k ∧ v ∉ prefSet π k
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    · intro a _ ha; exact ite_eq_right (fun h => ha h.2.2.2.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hdecomp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))]
  rw [Finset.mul_sum]
  have hterm : ∀ a : Fin n,
      (1 / (Nat.factorial n : ℝ)) *
        (∑ b : Fin n, ∑ π : Equiv.Perm (Fin n),
          if k ≤ a.val ∧ k ≤ b.val ∧ a ≠ b ∧ π.symm u = a ∧ π.symm v = b then (1 : ℝ) else 0) =
      (if k ≤ a.val then (∑ b : Fin n, if k ≤ b.val ∧ a ≠ b then (1 : ℝ) else 0) else 0) *
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
    intro a
    by_cases ha : k ≤ a.val
    · rw [ite_eq_left ha, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _
      by_cases hb : k ≤ b.val ∧ a ≠ b
      · rw [ite_eq_left hb, one_mul]
        have hsum_eq : (∑ π : Equiv.Perm (Fin n),
            if k ≤ a.val ∧ k ≤ b.val ∧ a ≠ b ∧ π.symm u = a ∧ π.symm v = b then (1 : ℝ) else 0) =
            (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              (fun π => π.symm u = a ∧ π.symm v = b)).card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro π _
          by_cases hp : π.symm u = a ∧ π.symm v = b
          · rw [ite_eq_left ⟨ha, hb.1, hb.2, hp⟩, ite_eq_left hp]; norm_num
          · rw [ite_eq_right (fun h => hp h.2.2.2), ite_eq_right hp]
        rw [hsum_eq]; exact perm_pair_prob huv hb.2
      · rw [ite_eq_right hb, zero_mul]
        have hzero : ∀ π : Equiv.Perm (Fin n),
            (if k ≤ a.val ∧ k ≤ b.val ∧ a ≠ b ∧ π.symm u = a ∧ π.symm v = b then (1 : ℝ) else 0) = 0 := by
          intro π; exact ite_eq_right (fun h => hb ⟨h.2.1, h.2.2.1⟩)
        simp_rw [hzero, Finset.sum_const_zero, mul_zero]
    · rw [ite_eq_right ha, zero_mul]
      have hzero : ∀ b : Fin n, ∀ π : Equiv.Perm (Fin n),
          (if k ≤ a.val ∧ k ≤ b.val ∧ a ≠ b ∧ π.symm u = a ∧ π.symm v = b then (1 : ℝ) else 0) = 0 := by
        intro b π; exact ite_eq_right (fun h => ha h.1)
      simp_rw [hzero, Finset.sum_const_zero, mul_zero]
  simp_rw [hterm, ← Finset.sum_mul]
  have hab_cnt : (∑ a : Fin n, if k ≤ a.val then
      ∑ b : Fin n, if k ≤ b.val ∧ a ≠ b then (1 : ℝ) else 0 else 0) =
      ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) := by
    have hin : ∀ a : Fin n, k ≤ a.val →
        (∑ b : Fin n, if k ≤ b.val ∧ a ≠ b then (1 : ℝ) else 0) = (n : ℝ) - (k : ℝ) - 1 := by
      intro a ha
      have h1 : (∑ b : Fin n, if k ≤ b.val ∧ a ≠ b then (1 : ℝ) else 0) + (1 : ℝ) =
          ∑ b : Fin n, if k ≤ b.val then (1 : ℝ) else 0 := by
        have hsplit : (∑ b : Fin n, if k ≤ b.val then (1 : ℝ) else 0) =
            (∑ b : Fin n, if k ≤ b.val ∧ a ≠ b then (1 : ℝ) else 0) +
            (∑ b : Fin n, if k ≤ b.val ∧ a = b then (1 : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b _
          by_cases h1 : k ≤ b.val <;> by_cases h2 : a = b <;> simp [h1, h2]
        rw [hsplit]
        have hsingle : (∑ b : Fin n, if k ≤ b.val ∧ a = b then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single a]
          · simp [ha]
          · intro b _ hb; exact ite_eq_right (fun h => hb h.2.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsingle]
      have hge : (∑ b : Fin n, if k ≤ b.val then (1 : ℝ) else 0) = (n : ℝ) - (k : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_fin_ge n k hkn]
        rw [Nat.cast_sub hkn]
      linarith
    trans (∑ a : Fin n, if k ≤ a.val then ((n : ℝ) - (k : ℝ) - 1) else 0)
    · apply Finset.sum_congr rfl; intro a _
      by_cases ha : k ≤ a.val
      · rw [ite_eq_left ha, ite_eq_left ha]; exact hin a ha
      · rw [ite_eq_right ha, ite_eq_right ha]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_fin_ge n k hkn]
      rw [Nat.cast_sub hkn]
  rw [hab_cnt]; ring

/-- Without-replacement Chebyshev bound on vertices outside `S0` whose degree estimate `dhat`
is less than `(1/2) * degW`. Uses exact negative covariance of hypergeometric sampling! -/
theorem bad_vertex_rom_bound {n : Nat} (hn : N0_sg ≤ n) (φ : WCNF n)
    (hlight : W_heavy α_sg φ ≤ γ_sg * W_simple φ) :
    (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
      (∑ u : Fin n, if u ∉ prefSet π (k0_sg n) ∧ dhat φ (prefSet π (k0_sg n)) u < (1 / 2 : ℝ) * degW φ u
        then degW φ u else 0) ≤
      (4 / 100 : ℝ) * W_simple φ := by
  have hn_pos : 0 < n := by unfold N0_sg at hn; omega
  have hn2 : 2 ≤ n := by unfold N0_sg at hn; omega
  have hn3 : 3 ≤ n := by unfold N0_sg at hn; omega
  have hk0_le : k0_sg n ≤ n := le_of_lt (lt_trans (k0_sg_lt_k1_sg hn) (k1_sg_lt_n hn))
  have hk0_pos : 0 < k0_sg n := k0_sg_pos hn
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn1_r : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hn2_r : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hk0_r : (0 : ℝ) < (k0_sg n : ℝ) := Nat.cast_pos.mpr hk0_pos
  set c : ℝ := ((n : ℝ) - 1) / (k0_sg n : ℝ)
  have hc_le : c ≤ 201 := n_sub_one_div_k0_le hn
  have hper_u : ∀ u : Fin n,
      (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        (if u ∉ prefSet π (k0_sg n) ∧ dhat φ (prefSet π (k0_sg n)) u < (1 / 2 : ℝ) * degW φ u
          then degW φ u else 0) ≤
      804 * (α_sg * degW φ u + degHeavy φ u) := by
    intro u
    by_cases hdu : 0 < degW φ u
    · -- Chebyshev pointwise: `1[u ∉ S0 ∧ dhat < degW/2] * degW ≤ (4 / degW) * 1[u ∉ S0] * (dhat - degW)^2`.
      have hcheb : ∀ π : Equiv.Perm (Fin n),
          (if u ∉ prefSet π (k0_sg n) ∧ dhat φ (prefSet π (k0_sg n)) u < (1 / 2 : ℝ) * degW φ u
            then degW φ u else 0) ≤
          (4 / degW φ u) *
            (if u ∉ prefSet π (k0_sg n) then (dhat φ (prefSet π (k0_sg n)) u - degW φ u) ^ 2 else 0) := by
        intro π
        by_cases hcond : u ∉ prefSet π (k0_sg n) ∧ dhat φ (prefSet π (k0_sg n)) u < (1 / 2 : ℝ) * degW φ u
        · rw [ite_eq_left hcond, ite_eq_left hcond.1]
          have hdiff : (1 / 2 : ℝ) * degW φ u < degW φ u - dhat φ (prefSet π (k0_sg n)) u := by linarith [hcond.2]
          have hsq : ((1 / 2 : ℝ) * degW φ u) ^ 2 ≤ (dhat φ (prefSet π (k0_sg n)) u - degW φ u) ^ 2 := by
            have h1 : (degW φ u - dhat φ (prefSet π (k0_sg n)) u) ^ 2 = (dhat φ (prefSet π (k0_sg n)) u - degW φ u) ^ 2 := by ring
            rw [← h1]; nlinarith
          have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (le_of_lt hdu))
          have hsimp : (4 / degW φ u) * ((1 / 2 : ℝ) * degW φ u) ^ 2 = degW φ u := by
            field_simp [ne_of_gt hdu]; ring
          linarith
        · rw [ite_eq_right hcond]
          apply mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (le_of_lt hdu))
          by_cases hu : u ∉ prefSet π (k0_sg n)
          · rw [ite_eq_left hu]; exact sq_nonneg _
          · rw [ite_eq_right hu]
      -- Second moment bound via exact negative covariance!
      have hvar : (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
            (if u ∉ prefSet π (k0_sg n) then (dhat φ (prefSet π (k0_sg n)) u - degW φ u) ^ 2 else 0) ≤
          201 * (degW φ u * (α_sg * degW φ u + degHeavy φ u)) := by
        have hexpand : ∀ π : Equiv.Perm (Fin n),
            (if u ∉ prefSet π (k0_sg n) then (dhat φ (prefSet π (k0_sg n)) u - degW φ u) ^ 2 else 0) =
            ∑ x : Fin n, ∑ y : Fin n,
              (wNet φ u x * wNet φ u y) *
                (if u ∉ prefSet π (k0_sg n) then
                  ((if x ∈ prefSet π (k0_sg n) then c else 0) - 1) *
                  ((if y ∈ prefSet π (k0_sg n) then c else 0) - 1) else 0) := by
          intro π
          by_cases hu : u ∉ prefSet π (k0_sg n)
          · rw [ite_eq_left hu]
            have hdhat_eq : dhat φ (prefSet π (k0_sg n)) u - degW φ u =
                ∑ x : Fin n, wNet φ u x * ((if x ∈ prefSet π (k0_sg n) then c else 0) - 1) := by
              unfold dhat degIn degW
              rw [ite_eq_right hu]
              have h1 : c * (∑ x ∈ prefSet π (k0_sg n), wNet φ u x) =
                  ∑ x : Fin n, wNet φ u x * (if x ∈ prefSet π (k0_sg n) then c else 0) := by
                trans (c * ∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x => x ∈ prefSet π (k0_sg n)), wNet φ u x)
                · congr 1; congr 1; ext x; simp
                · rw [Finset.sum_filter, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
                  split_ifs <;> ring
              rw [h1, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro x _; ring
            rw [hdhat_eq, sq, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
            rw [ite_eq_left hu]; ring
          · rw [ite_eq_right hu]
            have hz : ∀ x y : Fin n,
                (wNet φ u x * wNet φ u y) *
                  (if u ∉ prefSet π (k0_sg n) then
                    ((if x ∈ prefSet π (k0_sg n) then c else 0) - 1) *
                    ((if y ∈ prefSet π (k0_sg n) then c else 0) - 1) else 0) = 0 := by
              intro x y; rw [ite_eq_right hu, mul_zero]
            simp_rw [hz, Finset.sum_const_zero]
        simp_rw [hexpand]
        rw [Finset.sum_comm]
        have hswap2 : ∀ x : Fin n,
            (∑ π : Equiv.Perm (Fin n), ∑ y : Fin n,
              (wNet φ u x * wNet φ u y) *
                (if u ∉ prefSet π (k0_sg n) then
                  ((if x ∈ prefSet π (k0_sg n) then c else 0) - 1) *
                  ((if y ∈ prefSet π (k0_sg n) then c else 0) - 1) else 0)) =
            ∑ y : Fin n, (wNet φ u x * wNet φ u y) *
              ∑ π : Equiv.Perm (Fin n),
                (if u ∉ prefSet π (k0_sg n) then
                  ((if x ∈ prefSet π (k0_sg n) then c else 0) - 1) *
                  ((if y ∈ prefSet π (k0_sg n) then c else 0) - 1) else 0) := by
          intro x; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _; rw [← Finset.mul_sum]
        simp_rw [hswap2]; rw [Finset.mul_sum]
        have hxy_bound : ∀ x y : Fin n,
            (1 / (Nat.factorial n : ℝ)) * ((wNet φ u x * wNet φ u y) *
              ∑ π : Equiv.Perm (Fin n),
                (if u ∉ prefSet π (k0_sg n) then
                  ((if x ∈ prefSet π (k0_sg n) then c else 0) - 1) *
                  ((if y ∈ prefSet π (k0_sg n) then c else 0) - 1) else 0)) ≤
            if x = y then 201 * (wNet φ u x) ^ 2 else 0 := by
          intro x y
          by_cases hxu : x = u
          · subst hxu; simp only [wNet_self, zero_mul, mul_zero]
            split_ifs
            · exact mul_nonneg (by norm_num) (sq_nonneg _)
            · exact le_rfl
          by_cases hyu : y = u
          · subst hyu; simp only [wNet_self, mul_zero, zero_mul, ite_eq_right hxu, le_rfl]
          have hux : u ≠ x := fun h => hxu h.symm
          have huy : u ≠ y := fun h => hyu h.symm
          have hrew : (1 / (Nat.factorial n : ℝ)) * ((wNet φ u x * wNet φ u y) *
              ∑ π : Equiv.Perm (Fin n),
                (if u ∉ prefSet π (k0_sg n) then
                  ((if x ∈ prefSet π (k0_sg n) then c else 0) - 1) *
                  ((if y ∈ prefSet π (k0_sg n) then c else 0) - 1) else 0)) =
              (wNet φ u x * wNet φ u y) *
                ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
                  (if u ∉ prefSet π (k0_sg n) then
                    ((if x ∈ prefSet π (k0_sg n) then c else 0) - 1) *
                    ((if y ∈ prefSet π (k0_sg n) then c else 0) - 1) else 0)) := by ring
          rw [hrew]
          by_cases hxy : x = y
          · subst hxy
            rw [ite_eq_left rfl]
            have hdiag : ∀ π : Equiv.Perm (Fin n),
                (if u ∉ prefSet π (k0_sg n) then
                  ((if x ∈ prefSet π (k0_sg n) then c else 0) - 1) *
                  ((if x ∈ prefSet π (k0_sg n) then c else 0) - 1) else 0) =
                (c ^ 2 - 2 * c) * (if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) +
                (if u ∉ prefSet π (k0_sg n) then (1 : ℝ) else 0) := by
              intro π
              by_cases hu : u ∉ prefSet π (k0_sg n) <;> by_cases hx : x ∈ prefSet π (k0_sg n) <;>
                simp [hu, hx]; ring
            simp_rw [hdiag]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
            have h1 : (1 / (Nat.factorial n : ℝ)) * ((c ^ 2 - 2 * c) *
                ∑ π : Equiv.Perm (Fin n), if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) =
                (c ^ 2 - 2 * c) * (((n : ℝ) - (k0_sg n : ℝ)) * (k0_sg n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
              have hp := perm_prob_not_mem_and_mem hk0_le hn2 hux
              calc
                (1 / (Nat.factorial n : ℝ)) * ((c ^ 2 - 2 * c) *
                    ∑ π : Equiv.Perm (Fin n), if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0)
                  = (c ^ 2 - 2 * c) * ((1 / (Nat.factorial n : ℝ)) *
                    ∑ π : Equiv.Perm (Fin n), if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) := by ring
                _ = (c ^ 2 - 2 * c) * (((n : ℝ) - (k0_sg n : ℝ)) * (k0_sg n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by rw [hp]
            rw [h1, perm_prob_not_mem_prefSet hk0_le hn_pos u]
            have hcoeff : (c ^ 2 - 2 * c) * (((n : ℝ) - (k0_sg n : ℝ)) * (k0_sg n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) +
                ((n : ℝ) - (k0_sg n : ℝ)) / (n : ℝ) ≤ 201 := by
              have halg : (c ^ 2 - 2 * c) * (((n : ℝ) - (k0_sg n : ℝ)) * (k0_sg n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) +
                  ((n : ℝ) - (k0_sg n : ℝ)) / (n : ℝ) =
                  (c - 1) * (((n : ℝ) - (k0_sg n : ℝ)) / (n : ℝ)) := by
                dsimp only [c]
                field_simp [ne_of_gt hn_r, ne_of_gt hn1_r, ne_of_gt hk0_r]
                ring
              rw [halg]
              have hfrac0 : 0 ≤ ((n : ℝ) - (k0_sg n : ℝ)) / (n : ℝ) := by
                have hle : (k0_sg n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk0_le
                exact div_nonneg (by linarith) (le_of_lt hn_r)
              have hfrac1 : ((n : ℝ) - (k0_sg n : ℝ)) / (n : ℝ) ≤ 1 := by
                rw [div_le_one hn_r]; linarith
              have hc1 : 0 ≤ c - 1 := by
                dsimp only [c]
                have hle : k0_sg n ≤ n - 1 := by
                  have hlt := lt_trans (k0_sg_lt_k1_sg hn) (k1_sg_lt_n hn); omega
                have hle_r : (k0_sg n : ℝ) ≤ (n : ℝ) - 1 := by
                  have : (k0_sg n : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : k0_sg n + 1 ≤ n)
                  linarith
                have : (1 : ℝ) ≤ ((n : ℝ) - 1) / (k0_sg n : ℝ) := (one_le_div hk0_r).mpr hle_r
                linarith
              nlinarith
            have hsq_nn : 0 ≤ wNet φ u x * wNet φ u x := mul_self_nonneg _
            calc
              (wNet φ u x * wNet φ u x) * _ ≤ (wNet φ u x * wNet φ u x) * 201 :=
                mul_le_mul_of_nonneg_left hcoeff hsq_nn
              _ = 201 * (wNet φ u x) ^ 2 := by ring
          · rw [ite_eq_right hxy]
            have hoff : ∀ π : Equiv.Perm (Fin n),
                (if u ∉ prefSet π (k0_sg n) then
                  ((if x ∈ prefSet π (k0_sg n) then c else 0) - 1) *
                  ((if y ∈ prefSet π (k0_sg n) then c else 0) - 1) else 0) =
                c ^ 2 * (if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) ∧ y ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) -
                c * (if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) -
                c * (if u ∉ prefSet π (k0_sg n) ∧ y ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) +
                (if u ∉ prefSet π (k0_sg n) then (1 : ℝ) else 0) := by
              intro π
              by_cases hu : u ∉ prefSet π (k0_sg n) <;>
                by_cases hx : x ∈ prefSet π (k0_sg n) <;>
                by_cases hy : y ∈ prefSet π (k0_sg n) <;>
                simp [hu, hx, hy] <;> ring
            simp_rw [hoff]
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
            have heval :
                (1 / (Nat.factorial n : ℝ)) *
                  (c ^ 2 * ∑ π : Equiv.Perm (Fin n),
                      (if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) ∧ y ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) -
                    c * ∑ π : Equiv.Perm (Fin n), (if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) -
                    c * ∑ π : Equiv.Perm (Fin n), (if u ∉ prefSet π (k0_sg n) ∧ y ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) +
                    ∑ π : Equiv.Perm (Fin n), (if u ∉ prefSet π (k0_sg n) then (1 : ℝ) else 0)) =
                -(((n : ℝ) - (k0_sg n : ℝ)) * ((n : ℝ) - 1 - (k0_sg n : ℝ))) /
                  ((n : ℝ) * (k0_sg n : ℝ) * ((n : ℝ) - 2)) := by
              have h3 := perm_prob_not_mem_and_two_mem hk0_le hn3 hux huy hxy
              have h2x := perm_prob_not_mem_and_mem hk0_le hn2 hux
              have h2y := perm_prob_not_mem_and_mem hk0_le hn2 huy
              have h1u := perm_prob_not_mem_prefSet hk0_le hn_pos u
              have hlin :
                  (1 / (Nat.factorial n : ℝ)) *
                    (c ^ 2 * ∑ π : Equiv.Perm (Fin n),
                        (if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) ∧ y ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) -
                      c * ∑ π : Equiv.Perm (Fin n), (if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) -
                      c * ∑ π : Equiv.Perm (Fin n), (if u ∉ prefSet π (k0_sg n) ∧ y ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) +
                      ∑ π : Equiv.Perm (Fin n), (if u ∉ prefSet π (k0_sg n) then (1 : ℝ) else 0)) =
                  c ^ 2 * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
                      if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) ∧ y ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) -
                  c * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
                      if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) -
                  c * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
                      if u ∉ prefSet π (k0_sg n) ∧ y ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) +
                  ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
                      if u ∉ prefSet π (k0_sg n) then (1 : ℝ) else 0) := by ring
              rw [hlin, h3, h2x, h2y, h1u]
              dsimp only [c]
              field_simp [ne_of_gt hn_r, ne_of_gt hn1_r, ne_of_gt hn2_r, ne_of_gt hk0_r]
              ring
            rw [heval]
            have hnum_nn : 0 ≤ ((n : ℝ) - (k0_sg n : ℝ)) * ((n : ℝ) - 1 - (k0_sg n : ℝ)) := by
              have hle : k0_sg n + 1 ≤ n := by
                have hlt := lt_trans (k0_sg_lt_k1_sg hn) (k1_sg_lt_n hn); omega
              have hle_r : (k0_sg n : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hle
              nlinarith
            have hden_pos : 0 < (n : ℝ) * (k0_sg n : ℝ) * ((n : ℝ) - 2) :=
              mul_pos (mul_pos hn_r hk0_r) hn2_r
            have hcov_le : -(((n : ℝ) - (k0_sg n : ℝ)) * ((n : ℝ) - 1 - (k0_sg n : ℝ))) /
                ((n : ℝ) * (k0_sg n : ℝ) * ((n : ℝ) - 2)) ≤ 0 := by
              rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hnum_nn (le_of_lt hden_pos))
            exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (wNet_nonneg φ u x) (wNet_nonneg φ u y)) hcov_le
        have hstep1 : (∑ x : Fin n, (1 / (Nat.factorial n : ℝ)) * ∑ y : Fin n,
            (wNet φ u x * wNet φ u y) * ∑ π : Equiv.Perm (Fin n),
              (if u ∉ prefSet π (k0_sg n) then
                ((if x ∈ prefSet π (k0_sg n) then c else 0) - 1) *
                ((if y ∈ prefSet π (k0_sg n) then c else 0) - 1) else 0)) ≤
            ∑ x : Fin n, 201 * (wNet φ u x) ^ 2 := by
          apply Finset.sum_le_sum; intro x _
          rw [Finset.mul_sum]
          calc
            (∑ y : Fin n, (1 / (Nat.factorial n : ℝ)) * ((wNet φ u x * wNet φ u y) * _))
              ≤ ∑ y : Fin n, if x = y then 201 * (wNet φ u x) ^ 2 else 0 :=
                Finset.sum_le_sum (fun y _ => hxy_bound x y)
            _ = 201 * (wNet φ u x) ^ 2 := by
                rw [Finset.sum_eq_single x]
                · simp
                · intro y _ hy; exact ite_eq_right (fun h => hy h.symm)
                · intro h; exact absurd (Finset.mem_univ _) h
        refine le_trans hstep1 ?_
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hsq_le : ∀ x : Fin n, (wNet φ u x) ^ 2 ≤
            degW φ u * (α_sg * wNet φ u x + (if isHeavyPair α_sg φ u x then wNet φ u x else 0)) := by
          intro x
          have hwx0 : 0 ≤ wNet φ u x := wNet_nonneg φ u x
          have hwx_le_deg : wNet φ u x ≤ degW φ u := by
            unfold degW
            exact Finset.single_le_sum (fun y _ => wNet_nonneg φ u y) (Finset.mem_univ x)
          by_cases hh : isHeavyPair α_sg φ u x
          · rw [ite_eq_left hh]
            have hα0 : 0 ≤ α_sg := by unfold α_sg; norm_num
            have h1 : (wNet φ u x) ^ 2 ≤ degW φ u * wNet φ u x := by
              rw [sq]; exact mul_le_mul_of_nonneg_right hwx_le_deg hwx0
            have h2 : 0 ≤ degW φ u * (α_sg * wNet φ u x) :=
              mul_nonneg (degW_nonneg φ u) (mul_nonneg hα0 hwx0)
            linarith
          · rw [ite_eq_right hh, add_zero]
            have hlight_x : wNet φ u x ≤ α_sg * degW φ u := by
              by_cases hux : u = x
              · subst hux; rw [wNet_self]; exact mul_nonneg (by unfold α_sg; norm_num) (degW_nonneg φ u)
              · unfold isHeavyPair at hh; push Not at hh
                have h1 := hh hux
                have h2 : min (degW φ u) (degW φ x) ≤ degW φ u := min_le_left _ _
                have hα0 : 0 ≤ α_sg := by unfold α_sg; norm_num
                nlinarith
            have h1 : (wNet φ u x) ^ 2 ≤ (α_sg * degW φ u) * wNet φ u x := by
              rw [sq]; exact mul_le_mul_of_nonneg_right hlight_x hwx0
            linarith
        calc
          ∑ x : Fin n, (wNet φ u x) ^ 2
            ≤ ∑ x : Fin n, degW φ u * (α_sg * wNet φ u x + (if isHeavyPair α_sg φ u x then wNet φ u x else 0)) :=
              Finset.sum_le_sum (fun x _ => hsq_le x)
          _ = degW φ u * (α_sg * degW φ u + degHeavy φ u) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
              rfl
      have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := factorial_pos_real n
      have hsum_cheb := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun π _ => hcheb π)
      rw [← Finset.mul_sum] at hsum_cheb
      have hmul1 := mul_le_mul_of_nonneg_left hsum_cheb (div_nonneg zero_le_one (le_of_lt hfact_pos))
      have hreassoc : (1 / (Nat.factorial n : ℝ)) * ((4 / degW φ u) *
          ∑ π : Equiv.Perm (Fin n), if u ∉ prefSet π (k0_sg n) then (dhat φ (prefSet π (k0_sg n)) u - degW φ u) ^ 2 else 0) =
          (4 / degW φ u) * ((1 / (Nat.factorial n : ℝ)) *
            ∑ π : Equiv.Perm (Fin n), if u ∉ prefSet π (k0_sg n) then (dhat φ (prefSet π (k0_sg n)) u - degW φ u) ^ 2 else 0) := by
        ring
      rw [hreassoc] at hmul1
      have hmul2 := mul_le_mul_of_nonneg_left hvar (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (le_of_lt hdu))
      have hcancel : (4 / degW φ u) * (201 * (degW φ u * (α_sg * degW φ u + degHeavy φ u))) =
          804 * (α_sg * degW φ u + degHeavy φ u) := by
        field_simp [ne_of_gt hdu]; ring
      linarith
    · have hdu0 : degW φ u = 0 := le_antisymm (not_lt.mp hdu) (degW_nonneg φ u)
      have hz : ∀ π : Equiv.Perm (Fin n),
          (if u ∉ prefSet π (k0_sg n) ∧ dhat φ (prefSet π (k0_sg n)) u < (1 / 2 : ℝ) * degW φ u
            then degW φ u else 0) = 0 := by
        intro π; rw [hdu0]; split_ifs <;> rfl
      simp_rw [hz, Finset.sum_const_zero, mul_zero]
      have hα0 : 0 ≤ α_sg := by unfold α_sg; norm_num
      nlinarith [degW_nonneg φ u, degHeavy_nonneg φ u]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    ∑ u : Fin n, (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        (if u ∉ prefSet π (k0_sg n) ∧ dhat φ (prefSet π (k0_sg n)) u < (1 / 2 : ℝ) * degW φ u
          then degW φ u else 0)
      ≤ ∑ u : Fin n, 804 * (α_sg * degW φ u + degHeavy φ u) :=
        Finset.sum_le_sum (fun u _ => hper_u u)
    _ = 804 * (α_sg * (2 * W_simple φ) + 2 * W_heavy α_sg φ) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_degHeavy_eq]
        unfold W_simple; ring
    _ ≤ (4 / 100 : ℝ) * W_simple φ := by
        have hγ : γ_sg = 1 / 100000 := rfl
        have hα : α_sg = 1 / 100000 := rfl
        rw [hγ] at hlight
        have hterm : α_sg * (2 * W_simple φ) = (1 / 100000 : ℝ) * (2 * W_simple φ) := by rw [hα]
        have hW0 : 0 ≤ W_simple φ := W_simple_nonneg φ
        linarith

/-- Expected total estimated degree `dhat` over `u ∉ S0` is at most `2 * W_simple φ`. -/
lemma sum_dhat_not_mem_rom_le {n : Nat} (hn : N0_sg ≤ n) (φ : WCNF n) :
    (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
      (∑ u : Fin n, if u ∉ prefSet π (k0_sg n) then dhat φ (prefSet π (k0_sg n)) u else 0) ≤
      2 * W_simple φ := by
  have hn_pos : 0 < n := by unfold N0_sg at hn; omega
  have hn2 : 2 ≤ n := by unfold N0_sg at hn; omega
  have hk0_le : k0_sg n ≤ n := le_of_lt (lt_trans (k0_sg_lt_k1_sg hn) (k1_sg_lt_n hn))
  have hk0_pos : 0 < k0_sg n := k0_sg_pos hn
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn1_r : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hk0_r : (0 : ℝ) < (k0_sg n : ℝ) := Nat.cast_pos.mpr hk0_pos
  set c : ℝ := ((n : ℝ) - 1) / (k0_sg n : ℝ)
  have hexp : ∀ π : Equiv.Perm (Fin n),
      (∑ u : Fin n, if u ∉ prefSet π (k0_sg n) then dhat φ (prefSet π (k0_sg n)) u else 0) =
      c * ∑ u : Fin n, ∑ x : Fin n,
        wNet φ u x * (if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) := by
    intro π
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    by_cases hu : u ∉ prefSet π (k0_sg n)
    · rw [ite_eq_left hu]
      unfold dhat degIn
      rw [ite_eq_right hu]
      congr 1
      trans (∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x => x ∈ prefSet π (k0_sg n)), wNet φ u x)
      · congr 1; ext x; simp
      · rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _
        by_cases hx : x ∈ prefSet π (k0_sg n)
        · rw [ite_eq_left hx, ite_eq_left ⟨hu, hx⟩, mul_one]
        · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.2), mul_zero]
    · rw [ite_eq_right hu]
      have hz : ∀ x : Fin n, wNet φ u x * (if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) = 0 := by
        intro x; rw [ite_eq_right (fun h => hu h.1), mul_zero]
      simp_rw [hz, Finset.sum_const_zero, mul_zero]
  simp_rw [hexp, ← Finset.mul_sum]
  have hswap : (1 / (Nat.factorial n : ℝ)) * (c * ∑ π : Equiv.Perm (Fin n), ∑ u : Fin n, ∑ x : Fin n,
        wNet φ u x * (if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0)) =
      c * ∑ u : Fin n, ∑ x : Fin n, wNet φ u x *
        ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0) := by
    rw [← mul_assoc, mul_comm (1 / (Nat.factorial n : ℝ)) c, mul_assoc]; congr 1
    rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
    rw [← Finset.mul_sum]; ring
  rw [hswap]
  have hterm : ∀ u x : Fin n,
      c * (wNet φ u x * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0)) =
      (((n : ℝ) - (k0_sg n : ℝ)) / (n : ℝ)) * wNet φ u x := by
    intro u x
    by_cases hux : u = x
    · subst hux; simp [wNet_self]
    · rw [perm_prob_not_mem_and_mem hk0_le hn2 hux]
      dsimp only [c]
      field_simp [ne_of_gt hn_r, ne_of_gt hn1_r, ne_of_gt hk0_r]
  rw [Finset.mul_sum]
  have hsum_eq : (∑ u : Fin n, c * ∑ x : Fin n, wNet φ u x *
      ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        if u ∉ prefSet π (k0_sg n) ∧ x ∈ prefSet π (k0_sg n) then (1 : ℝ) else 0)) =
      (((n : ℝ) - (k0_sg n : ℝ)) / (n : ℝ)) * (2 * W_simple φ) := by
    trans (∑ u : Fin n, ∑ x : Fin n, (((n : ℝ) - (k0_sg n : ℝ)) / (n : ℝ)) * wNet φ u x)
    · apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; exact hterm u x
    · simp_rw [← Finset.mul_sum]
      unfold W_simple degW; ring
  rw [hsum_eq]
  have hfrac1 : ((n : ℝ) - (k0_sg n : ℝ)) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_r]; linarith
  have hW0 : 0 ≤ W_simple φ := W_simple_nonneg φ
  nlinarith

/-- Upward violated weight from `u` to vertices `v ∉ V1` of higher or equal rank under `ord`. -/
noncomputable def D_up {n : Nat} (φ : WCNF n) (ord : Equiv.Perm (Fin n))
    (V1 : Finset (Fin n)) (u : Fin n) (z : Fin n → Bool) : ℝ :=
  ∑ v : Fin n, if v ∉ V1 ∧ (ord.symm v).val ≤ (ord.symm u).val ∧ (z u != z v) ≠ tau φ u v
    then wNet φ u v else 0

lemma D_up_nonneg {n : Nat} (φ : WCNF n) (ord : Equiv.Perm (Fin n))
    (V1 : Finset (Fin n)) (u : Fin n) (z : Fin n → Bool) :
    0 ≤ D_up φ ord V1 u z := by
  unfold D_up
  apply Finset.sum_nonneg; intro v _
  split_ifs; exact wNet_nonneg φ u v; exact le_rfl

lemma D_up_le_degW {n : Nat} (φ : WCNF n) (ord : Equiv.Perm (Fin n))
    (V1 : Finset (Fin n)) (u : Fin n) (z : Fin n → Bool) :
    D_up φ ord V1 u z ≤ degW φ u := by
  unfold D_up degW
  apply Finset.sum_le_sum; intro v _
  split_ifs; exact le_rfl; exact wNet_nonneg φ u v

lemma D_up_depends_on_pref {n : Nat} (φ : WCNF n) (ord : Equiv.Perm (Fin n))
    (V1 : Finset (Fin n)) (u : Fin n) (x y : Fin n → Bool)
    (hpref : prefMap ord (ord.symm u) x = prefMap ord (ord.symm u) y) :
    D_up φ ord V1 u x = D_up φ ord V1 u y := by
  have hcoord : ∀ w : Fin n, (ord.symm w).val ≤ (ord.symm u).val → x w = y w := by
    intro w hw
    have h := congr_fun hpref (ord.symm w)
    unfold prefMap at h
    simp only [hw, ↓reduceIte, Equiv.apply_symm_apply] at h
    exact h
  have hxu : x u = y u := hcoord u le_rfl
  unfold D_up
  apply Finset.sum_congr rfl; intro v _
  by_cases hv : v ∉ V1 ∧ (ord.symm v).val ≤ (ord.symm u).val
  · have hxv : x v = y v := hcoord v hv.2
    rw [hxu, hxv]
  · rw [ite_eq_right (fun h => hv ⟨h.1, h.2.1⟩), ite_eq_right (fun h => hv ⟨h.1, h.2.1⟩)]

lemma sum_D_up_eq_W_viol_E22 {n : Nat} (φ : WCNF n) (ord : Equiv.Perm (Fin n))
    (V1 : Finset (Fin n)) (z : Fin n → Bool) :
    (∑ u : Fin n, if u ∉ V1 then D_up φ ord V1 u z else 0) = W_viol_E22 φ V1 z := by
  let S : Fin n → Fin n → ℝ := fun u v =>
    if u ∉ V1 ∧ v ∉ V1 ∧ (z u != z v) ≠ tau φ u v then wNet φ u v else 0
  have hS_symm : ∀ u v : Fin n, S u v = S v u := by
    intro u v; dsimp only [S]
    rw [bne_comm', tau_symm, wNet_symm]
    by_cases h1 : u ∉ V1 <;> by_cases h2 : v ∉ V1 <;> simp [h1, h2]
  have hS_diag : ∀ u : Fin n, S u u = 0 := by
    intro u; dsimp only [S]; simp [wNet_self]
  have hLHS : (∑ u : Fin n, if u ∉ V1 then D_up φ ord V1 u z else 0) =
      ∑ u : Fin n, ∑ v : Fin n, if (ord.symm v).val ≤ (ord.symm u).val then S u v else 0 := by
    apply Finset.sum_congr rfl; intro u _
    unfold D_up
    by_cases hu : u ∉ V1
    · rw [ite_eq_left hu]
      apply Finset.sum_congr rfl; intro v _
      dsimp only [S]
      by_cases h1 : v ∉ V1 <;> by_cases h2 : (ord.symm v).val ≤ (ord.symm u).val <;>
        by_cases h3 : (z u != z v) ≠ tau φ u v <;> simp [hu, h1, h2, h3]
    · rw [ite_eq_right hu]
      symm; apply Finset.sum_eq_zero; intro v _
      dsimp only [S]; split_ifs <;> simp_all
  have htwo : 2 * (∑ u : Fin n, ∑ v : Fin n, if (ord.symm v).val ≤ (ord.symm u).val then S u v else 0) =
      ∑ u : Fin n, ∑ v : Fin n, S u v := by
    have hlt_eq : (∑ u : Fin n, ∑ v : Fin n, if (ord.symm u).val < (ord.symm v).val then S u v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, if (ord.symm v).val ≤ (ord.symm u).val then S u v else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      rw [hS_symm v u]
      by_cases heq : u = v
      · subst heq; simp [hS_diag]
      · have hne : (ord.symm v).val ≠ (ord.symm u).val := fun h => heq (ord.symm.injective (Fin.ext h)).symm
        by_cases hle : (ord.symm v).val ≤ (ord.symm u).val
        · have hlt : (ord.symm v).val < (ord.symm u).val := by omega
          rw [ite_eq_left hlt, ite_eq_left hle]
        · have hnotlt : ¬ (ord.symm v).val < (ord.symm u).val := by omega
          rw [ite_eq_right hnotlt, ite_eq_right hle]
    have hsplit : (∑ u : Fin n, ∑ v : Fin n, S u v) =
        (∑ u : Fin n, ∑ v : Fin n, if (ord.symm v).val ≤ (ord.symm u).val then S u v else 0) +
        (∑ u : Fin n, ∑ v : Fin n, if (ord.symm u).val < (ord.symm v).val then S u v else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro v _
      by_cases h : (ord.symm v).val ≤ (ord.symm u).val
      · have hnot : ¬ (ord.symm u).val < (ord.symm v).val := by omega
        rw [ite_eq_left h, ite_eq_right hnot, add_zero]
      · have hlt : (ord.symm u).val < (ord.symm v).val := by omega
        rw [ite_eq_right h, ite_eq_left hlt, zero_add]
    linarith
  rw [hLHS]; unfold W_viol_E22
  change (∑ u : Fin n, ∑ v : Fin n, if (ord.symm v).val ≤ (ord.symm u).val then S u v else 0) =
    (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, S u v
  linarith

lemma prefSet_succ_eq_insert {n k : Nat} (hk : k < n) (π : Equiv.Perm (Fin n)) :
    prefSet π (k + 1) = insert (π ⟨k, hk⟩) (prefSet π k) := by
  ext w; simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hw
    by_cases heq : (π.symm w).val = k
    · left
      have : π.symm w = ⟨k, hk⟩ := Fin.ext heq
      calc w = π (π.symm w) := (π.apply_symm_apply w).symm
        _ = π ⟨k, hk⟩ := by rw [this]
    · right; omega
  · intro h
    rcases h with rfl | h
    · simp
    · omega

lemma W_viol_H_add_D_up_le {n : Nat} (φ : WCNF n) (ord : Equiv.Perm (Fin n))
    (V1 : Finset (Fin n)) {u : Fin n} (hu : u ∉ V1) (z : Fin n → Bool) :
    W_viol_H φ V1 z + D_up φ ord V1 u z ≤ W_viol_H φ (insert u V1) z := by
  have hdiff : W_viol_H φ (insert u V1) z - W_viol_H φ V1 z =
      ∑ v : Fin n, if v ∉ V1 ∧ (z u != z v) ≠ tau φ u v then wNet φ u v else 0 := by
    unfold W_viol_H
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsub_in : ∀ a : Fin n,
        (∑ b : Fin n, if (a ∈ insert u V1 ∨ b ∈ insert u V1) ∧ (z a != z b) ≠ tau φ a b then wNet φ a b else 0) -
        (∑ b : Fin n, if (a ∈ V1 ∨ b ∈ V1) ∧ (z a != z b) ≠ tau φ a b then wNet φ a b else 0) =
        ∑ b : Fin n,
          ((if a = u ∧ b ∉ V1 ∧ (z a != z b) ≠ tau φ a b then wNet φ a b else 0) +
           (if b = u ∧ a ∉ V1 ∧ (z a != z b) ≠ tau φ a b then wNet φ a b else 0)) := by
      intro a
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro b _
      by_cases hab : a = u ∧ b = u
      · rcases hab with ⟨rfl, rfl⟩; simp [wNet_self]
      · by_cases haV : a ∈ V1 <;> by_cases hbV : b ∈ V1 <;>
          by_cases hau : a = u <;> by_cases hbu : b = u <;>
          by_cases hpar : (z a != z b) ≠ tau φ a b <;>
          simp_all
    simp_rw [hsub_in, Finset.sum_add_distrib]
    have h1 : (∑ a : Fin n, ∑ b : Fin n, if a = u ∧ b ∉ V1 ∧ (z a != z b) ≠ tau φ a b then wNet φ a b else 0) =
        ∑ v : Fin n, if v ∉ V1 ∧ (z u != z v) ≠ tau φ u v then wNet φ u v else 0 := by
      rw [Finset.sum_eq_single u]
      · apply Finset.sum_congr rfl; intro v _; simp
      · intro a _ ha
        apply Finset.sum_eq_zero; intro b _; exact ite_eq_right (fun h => ha h.1)
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ a : Fin n, ∑ b : Fin n, if b = u ∧ a ∉ V1 ∧ (z a != z b) ≠ tau φ a b then wNet φ a b else 0) =
        ∑ v : Fin n, if v ∉ V1 ∧ (z u != z v) ≠ tau φ u v then wNet φ u v else 0 := by
      rw [Finset.sum_comm, Finset.sum_eq_single u]
      · apply Finset.sum_congr rfl; intro v _
        rw [bne_comm', tau_symm, wNet_symm]; simp
      · intro b _ hb
        apply Finset.sum_eq_zero; intro a _; exact ite_eq_right (fun h => hb h.1)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]; ring
  have hD_le : D_up φ ord V1 u z ≤
      ∑ v : Fin n, if v ∉ V1 ∧ (z u != z v) ≠ tau φ u v then wNet φ u v else 0 := by
    unfold D_up
    apply Finset.sum_le_sum; intro v _
    by_cases h : v ∉ V1 ∧ (z u != z v) ≠ tau φ u v
    · rw [ite_eq_left h]; split_ifs; exact le_rfl; exact wNet_nonneg φ u v
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1, h'.2.2⟩)]
  linarith

lemma optDist_gibbsObj_antitone {n : Nat} (d : Fin n → ℝ) (ord : Equiv.Perm (Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    {W1 W2 : (Fin n → Bool) → ℝ} (hle : ∀ z, W1 z ≤ W2 z) :
    gibbsObj d ord β W2 (optDist d ord β W2) ≤ gibbsObj d ord β W1 (optDist d ord β W1) := by
  set ν := optDist d ord β W2
  have hν : ν ∈ probSimplex (Fin n → Bool) := optDist_mem d ord β W2
  have h1 : gibbsObj d ord β W2 ν ≤ gibbsObj d ord β W1 ν := by
    unfold gibbsObj
    have hsum : ∑ z : Fin n → Bool, ν z * W1 z ≤ ∑ z : Fin n → Bool, ν z * W2 z :=
      Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hle z) (hν.1 z))
    nlinarith
  exact le_trans h1 (optDist_isMax d ord β W1 hν)

/-- Step-`k` Bregman-Markov bound: for EVERY `π` and `k ∈ [k0_sg n, n)`, the expected upward violated
weight from `u = π k` under `μ_k` is bounded by the Bregman potential drop plus tiny additive terms! -/
theorem step3_bregman_markov_step {n : Nat} (hn : N0_sg ≤ n) (φ : WCNF n) (π : Equiv.Perm (Fin n))
    {k : Nat} (hk : k < n) :
    let S0 := prefSet π (k0_sg n)
    let d := dhat φ S0
    let ord := ordOf d
    let V1 := prefSet π k
    let V2 := prefSet π (k + 1)
    let u := π ⟨k, hk⟩
    let μ := optDist d ord β_sg (W_viol_H φ V1)
    let Ψk := gibbsObj d ord β_sg (W_viol_H φ V1) μ
    let Ψk1 := gibbsObj d ord β_sg (W_viol_H φ V2) (optDist d ord β_sg (W_viol_H φ V2))
    ∑ z : Fin n → Bool, μ z * D_up φ ord V1 u z ≤
      (4 / β_sg) * d u + (32 / 15 : ℝ) * (Ψk - Ψk1) +
        (if d u < (1 / 2 : ℝ) * degW φ u then degW φ u else 0) := by
  dsimp only
  set S0 := prefSet π (k0_sg n)
  set d := dhat φ S0
  set ord := ordOf d
  set V1 := prefSet π k
  set V2 := prefSet π (k + 1)
  set u := π ⟨k, hk⟩
  set μ := optDist d ord β_sg (W_viol_H φ V1)
  set Ψk := gibbsObj d ord β_sg (W_viol_H φ V1) μ
  set Ψk1 := gibbsObj d ord β_sg (W_viol_H φ V2) (optDist d ord β_sg (W_viol_H φ V2))
  have hμ : μ ∈ probSimplex (Fin n → Bool) := optDist_mem d ord β_sg (W_viol_H φ V1)
  have hd0 : ∀ w : Fin n, 0 ≤ d w := dhat_nonneg hn φ S0
  have hβ0 : 0 ≤ β_sg := by unfold β_sg; norm_num
  have hβ_pos : 0 < β_sg := by unfold β_sg; norm_num
  have hV1_sub_V2 : V1 ⊆ V2 := by
    dsimp only [V1, V2]; rw [prefSet_succ_eq_insert hk π]; exact Finset.subset_insert _ _
  have hΨ_drop_nn : 0 ≤ Ψk - Ψk1 := by
    have hle := optDist_gibbsObj_antitone d ord hβ0 (fun z => W_viol_H_mono φ hV1_sub_V2 z)
    linarith
  have hu_not_V1 : u ∉ V1 := by simp [V1, prefSet, u]
  by_cases hbad : d u < (1 / 2 : ℝ) * degW φ u
  · rw [ite_eq_left hbad]
    have hE_le : ∑ z : Fin n → Bool, μ z * D_up φ ord V1 u z ≤ degW φ u := by
      calc
        ∑ z : Fin n → Bool, μ z * D_up φ ord V1 u z
          ≤ ∑ z : Fin n → Bool, μ z * degW φ u :=
            Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (D_up_le_degW φ ord V1 u z) (hμ.1 z))
        _ = (∑ z : Fin n → Bool, μ z) * degW φ u := by rw [← Finset.sum_mul]
        _ = degW φ u := by rw [hμ.2, one_mul]
    have h1 : 0 ≤ (4 / β_sg) * d u := mul_nonneg (div_nonneg (by norm_num) (le_of_lt hβ_pos)) (hd0 u)
    linarith
  · rw [ite_eq_right hbad, add_zero]
    have hdu_ge : (1 / 2 : ℝ) * degW φ u ≤ d u := not_lt.mp hbad
    by_cases hdu_pos : 0 < d u
    · -- Good vertex with `0 < d u` and `degW φ u ≤ 2 * d u`: apply `weightedPrefix_bregman_drop`!
      have hdrop_raw := weightedPrefix_bregman_drop hd0 (fun a b hab => ordOf_antitone d hab) hβ0
        (W_viol_H φ V1) (D_up φ ord V1 u) (i := ord.symm u)
        (by rw [Equiv.apply_symm_apply]; exact hdu_pos)
        (D_up_depends_on_pref φ ord V1 u)
      rw [Equiv.apply_symm_apply] at hdrop_raw
      have hW_le : ∀ z : Fin n → Bool, W_viol_H φ V1 z + D_up φ ord V1 u z ≤ W_viol_H φ V2 z := by
        intro z; rw [show V2 = insert u V1 from prefSet_succ_eq_insert hk π]
        exact W_viol_H_add_D_up_le φ ord V1 hu_not_V1 z
      have hΨ_anti : Ψk1 ≤
          gibbsObj d ord β_sg (fun z => W_viol_H φ V1 z + D_up φ ord V1 u z)
            (optDist d ord β_sg (fun z => W_viol_H φ V1 z + D_up φ ord V1 u z)) :=
        optDist_gibbsObj_antitone d ord hβ0 hW_le
      have hdrop : -d u * Real.log (∑ z : Fin n → Bool, μ z * Real.exp (-(β_sg / d u) * D_up φ ord V1 u z)) ≤
          Ψk - Ψk1 := by
        linarith
      -- Markov at threshold `θ := (4 / β_sg) * d u`!
      set θ : ℝ := (4 / β_sg) * d u
      set p_big : ℝ := ∑ z : Fin n → Bool, if θ < D_up φ ord V1 u z then μ z else 0
      set S_exp : ℝ := ∑ z : Fin n → Bool, μ z * Real.exp (-(β_sg / d u) * D_up φ ord V1 u z)
      have hS_pos : 0 < S_exp := by
        have hex : ∃ z : Fin n → Bool, 0 < μ z := by
          by_contra hall; push Not at hall
          have h0 : ∑ z : Fin n → Bool, μ z ≤ 0 := Finset.sum_nonpos (fun z _ => hall z)
          linarith [hμ.2]
        rcases hex with ⟨z0, hz0⟩
        have hterm0 : 0 < μ z0 * Real.exp (-(β_sg / d u) * D_up φ ord V1 u z0) :=
          mul_pos hz0 (Real.exp_pos _)
        have hle : μ z0 * Real.exp (-(β_sg / d u) * D_up φ ord V1 u z0) ≤ S_exp := by
          dsimp only [S_exp]
          exact Finset.single_le_sum (f := fun z => μ z * Real.exp (-(β_sg / d u) * D_up φ ord V1 u z))
            (fun z _ => mul_nonneg (hμ.1 z) (le_of_lt (Real.exp_pos _))) (Finset.mem_univ z0)
        linarith
      have hS_ub : S_exp ≤ 1 - (15 / 16 : ℝ) * p_big := by
        have hpt : ∀ z : Fin n → Bool,
            μ z * Real.exp (-(β_sg / d u) * D_up φ ord V1 u z) ≤
            μ z - (15 / 16 : ℝ) * (if θ < D_up φ ord V1 u z then μ z else 0) := by
          intro z
          by_cases hgt : θ < D_up φ ord V1 u z
          · rw [ite_eq_left hgt]
            have hexp_le : Real.exp (-(β_sg / d u) * D_up φ ord V1 u z) ≤ 1 / 16 := by
              refine le_trans (Real.exp_le_exp.mpr ?_) exp_neg_four_le
              have hmul : (β_sg / d u) * θ = 4 := by
                dsimp only [θ]; field_simp [ne_of_gt hβ_pos, ne_of_gt hdu_pos]
              have h1 : (β_sg / d u) * θ ≤ (β_sg / d u) * D_up φ ord V1 u z :=
                mul_le_mul_of_nonneg_left (le_of_lt hgt) (div_nonneg (le_of_lt hβ_pos) (le_of_lt hdu_pos))
              linarith
            have := mul_le_mul_of_nonneg_left hexp_le (hμ.1 z)
            linarith
          · rw [ite_eq_right hgt, mul_zero, sub_zero]
            have hexp_le : Real.exp (-(β_sg / d u) * D_up φ ord V1 u z) ≤ 1 := by
              rw [← Real.exp_zero]
              apply Real.exp_le_exp.mpr
              have hnn : 0 ≤ (β_sg / d u) * D_up φ ord V1 u z :=
                mul_nonneg (div_nonneg (le_of_lt hβ_pos) (le_of_lt hdu_pos)) (D_up_nonneg φ ord V1 u z)
              linarith
            have := mul_le_mul_of_nonneg_left hexp_le (hμ.1 z)
            linarith
        calc
          S_exp ≤ ∑ z : Fin n → Bool, (μ z - (15 / 16 : ℝ) * (if θ < D_up φ ord V1 u z then μ z else 0)) :=
            Finset.sum_le_sum (fun z _ => hpt z)
          _ = (∑ z : Fin n → Bool, μ z) - (15 / 16 : ℝ) * p_big := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = 1 - (15 / 16 : ℝ) * p_big := by rw [hμ.2]
      have hlog_le : Real.log S_exp ≤ -(15 / 16 : ℝ) * p_big := by
        have h1 := Real.log_le_sub_one_of_pos hS_pos
        linarith
      have hp_bound : (15 / 16 : ℝ) * (d u * p_big) ≤ Ψk - Ψk1 := by
        have h1 : d u * ((15 / 16 : ℝ) * p_big) ≤ -d u * Real.log S_exp := by
          have := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hdu_pos)
          linarith
        linarith
      have hE_markov : ∑ z : Fin n → Bool, μ z * D_up φ ord V1 u z ≤ θ + (2 * d u) * p_big := by
        have hpt : ∀ z : Fin n → Bool,
            μ z * D_up φ ord V1 u z ≤ μ z * θ + (2 * d u) * (if θ < D_up φ ord V1 u z then μ z else 0) := by
          intro z
          by_cases hgt : θ < D_up φ ord V1 u z
          · rw [ite_eq_left hgt]
            have hD_le : D_up φ ord V1 u z ≤ 2 * d u := by linarith [D_up_le_degW φ ord V1 u z]
            have hθ0 : 0 ≤ θ := mul_nonneg (div_nonneg (by norm_num) (le_of_lt hβ_pos)) (le_of_lt hdu_pos)
            have h1 := mul_le_mul_of_nonneg_left hD_le (hμ.1 z)
            have h2 := mul_nonneg (hμ.1 z) hθ0
            linarith
          · rw [ite_eq_right hgt, mul_zero, add_zero]
            exact mul_le_mul_of_nonneg_left (not_lt.mp hgt) (hμ.1 z)
        calc
          ∑ z : Fin n → Bool, μ z * D_up φ ord V1 u z
            ≤ ∑ z : Fin n → Bool, (μ z * θ + (2 * d u) * (if θ < D_up φ ord V1 u z then μ z else 0)) :=
              Finset.sum_le_sum (fun z _ => hpt z)
          _ = (∑ z : Fin n → Bool, μ z) * θ + (2 * d u) * p_big := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          _ = θ + (2 * d u) * p_big := by rw [hμ.2, one_mul]
      linarith
    · have hdu0 : d u = 0 := le_antisymm (not_lt.mp hdu_pos) (hd0 u)
      have hdeg0 : degW φ u = 0 := by linarith [degW_nonneg φ u]
      have hD0 : ∀ z : Fin n → Bool, D_up φ ord V1 u z = 0 := by
        intro z; exact le_antisymm (by linarith [D_up_le_degW φ ord V1 u z]) (D_up_nonneg φ ord V1 u z)
      simp_rw [hD0, mul_zero, Finset.sum_const_zero, hdu0, mul_zero, zero_add]
      linarith

/-- Conditional uniformity of `π k` over `(prefSet π k)ᶜ`: swapping position `k` with any `j ≥ k`
preserves BOTH `prefSet π (k0_sg n)` and `prefSet π k`! -/
lemma perm_avg_D_up_eq_W_viol_E22 {n : Nat} (_hn : N0_sg ≤ n) (φ : WCNF n)
    {k : Nat} (hk0 : k0_sg n ≤ k) (hk : k < n) :
    ((n : ℝ) - (k : ℝ)) *
      (∑ π : Equiv.Perm (Fin n),
        let S0 := prefSet π (k0_sg n)
        let d := dhat φ S0
        let ord := ordOf d
        let V1 := prefSet π k
        let μ := optDist d ord β_sg (W_viol_H φ V1)
        ∑ z : Fin n → Bool, μ z * D_up φ ord V1 (π ⟨k, hk⟩) z) =
    ∑ π : Equiv.Perm (Fin n),
      let S0 := prefSet π (k0_sg n)
      let d := dhat φ S0
      let ord := ordOf d
      let V1 := prefSet π k
      let μ := optDist d ord β_sg (W_viol_H φ V1)
      ∑ z : Fin n → Bool, μ z * W_viol_E22 φ V1 z := by
  have hswap_pres : ∀ (j : Fin n), k ≤ j.val → ∀ (r : Nat), r ≤ k → ∀ π : Equiv.Perm (Fin n),
      prefSet (π * Equiv.swap (⟨k, hk⟩ : Fin n) j) r = prefSet π r := by
    intro j hj r hr π
    ext w
    simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsymm : (π * Equiv.swap (⟨k, hk⟩ : Fin n) j).symm w = Equiv.swap (⟨k, hk⟩ : Fin n) j (π.symm w) := by
      apply (π * Equiv.swap (⟨k, hk⟩ : Fin n) j).injective
      simp [Equiv.Perm.mul_apply]
    rw [hsymm]
    have hlt_iff : ∀ a : Fin n, (Equiv.swap (⟨k, hk⟩ : Fin n) j a).val < r ↔ a.val < r := by
      intro a
      by_cases ha1 : a = ⟨k, hk⟩
      · subst ha1; rw [Equiv.swap_apply_left]; dsimp only; omega
      · by_cases ha2 : a = j
        · subst ha2; rw [Equiv.swap_apply_right]; dsimp only; omega
        · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
    exact hlt_iff (π.symm w)
  have hper_j : ∀ j : Fin n, k ≤ j.val →
      (∑ π : Equiv.Perm (Fin n),
        let S0 := prefSet π (k0_sg n)
        let d := dhat φ S0
        let ord := ordOf d
        let V1 := prefSet π k
        let μ := optDist d ord β_sg (W_viol_H φ V1)
        ∑ z : Fin n → Bool, μ z * D_up φ ord V1 (π ⟨k, hk⟩) z) =
      ∑ π : Equiv.Perm (Fin n),
        let S0 := prefSet π (k0_sg n)
        let d := dhat φ S0
        let ord := ordOf d
        let V1 := prefSet π k
        let μ := optDist d ord β_sg (W_viol_H φ V1)
        ∑ z : Fin n → Bool, μ z * D_up φ ord V1 (π j) z := by
    intro j hj
    let τ : Equiv.Perm (Fin n) := Equiv.swap (⟨k, hk⟩ : Fin n) j
    rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    apply Finset.sum_congr rfl; intro π _
    have hmul : (Equiv.mulRight τ) π = π * τ := rfl
    rw [hmul]
    have hS0 : prefSet (π * τ) (k0_sg n) = prefSet π (k0_sg n) := hswap_pres j hj (k0_sg n) hk0 π
    have hV1 : prefSet (π * τ) k = prefSet π k := hswap_pres j hj k le_rfl π
    have hval : (π * τ) ⟨k, hk⟩ = π j := by
      simp [τ, Equiv.Perm.mul_apply]
    rw [hS0, hV1, hval]
  let J : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun j => k ≤ j.val)
  have hJ_card : (J.card : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [card_fin_ge n k (le_of_lt hk), Nat.cast_sub (le_of_lt hk)]
  calc
    ((n : ℝ) - (k : ℝ)) *
        (∑ π : Equiv.Perm (Fin n),
          let S0 := prefSet π (k0_sg n)
          let d := dhat φ S0
          let ord := ordOf d
          let V1 := prefSet π k
          let μ := optDist d ord β_sg (W_viol_H φ V1)
          ∑ z : Fin n → Bool, μ z * D_up φ ord V1 (π ⟨k, hk⟩) z)
      = ∑ j ∈ J,
          ∑ π : Equiv.Perm (Fin n),
            let S0 := prefSet π (k0_sg n)
            let d := dhat φ S0
            let ord := ordOf d
            let V1 := prefSet π k
            let μ := optDist d ord β_sg (W_viol_H φ V1)
            ∑ z : Fin n → Bool, μ z * D_up φ ord V1 (π ⟨k, hk⟩) z := by
        rw [Finset.sum_const, nsmul_eq_mul, hJ_card]
    _ = ∑ j ∈ J,
          ∑ π : Equiv.Perm (Fin n),
            let S0 := prefSet π (k0_sg n)
            let d := dhat φ S0
            let ord := ordOf d
            let V1 := prefSet π k
            let μ := optDist d ord β_sg (W_viol_H φ V1)
            ∑ z : Fin n → Bool, μ z * D_up φ ord V1 (π j) z := by
        apply Finset.sum_congr rfl; intro j hj
        exact hper_j j (Finset.mem_filter.mp hj).2
    _ = ∑ π : Equiv.Perm (Fin n),
          ∑ j ∈ J,
            let S0 := prefSet π (k0_sg n)
            let d := dhat φ S0
            let ord := ordOf d
            let V1 := prefSet π k
            let μ := optDist d ord β_sg (W_viol_H φ V1)
            ∑ z : Fin n → Bool, μ z * D_up φ ord V1 (π j) z := Finset.sum_comm
    _ = ∑ π : Equiv.Perm (Fin n),
          let S0 := prefSet π (k0_sg n)
          let d := dhat φ S0
          let ord := ordOf d
          let V1 := prefSet π k
          let μ := optDist d ord β_sg (W_viol_H φ V1)
          ∑ z : Fin n → Bool, μ z * W_viol_E22 φ V1 z := by
        apply Finset.sum_congr rfl; intro π _
        dsimp only
        set S0 := prefSet π (k0_sg n)
        set d := dhat φ S0
        set ord := ordOf d
        set V1 := prefSet π k
        set μ := optDist d ord β_sg (W_viol_H φ V1)
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro z _
        rw [← Finset.mul_sum]; congr 1
        rw [← sum_D_up_eq_W_viol_E22 φ ord V1 z]
        have hreidx : ∑ j ∈ J, D_up φ ord V1 (π j) z =
            ∑ j : Fin n, if k ≤ j.val then D_up φ ord V1 (π j) z else 0 := by
          dsimp only [J]; rw [Finset.sum_filter]
        rw [hreidx]
        symm; rw [← Equiv.sum_comp π]
        apply Finset.sum_congr rfl; intro j _
        have hiff : π j ∉ V1 ↔ k ≤ j.val := by simp [V1, prefSet]
        by_cases hj : k ≤ j.val
        · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj]
        · rw [ite_eq_right (fun h => hj (hiff.mp h)), ite_eq_right hj]

/-- Exact hockey-stick summation identity in `ℝ`. -/
lemma sum_range_mul_succ_real (m : Nat) :
    3 * ∑ r ∈ Finset.range m, (r : ℝ) * ((r : ℝ) + 1) = ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

/-- Hockey-stick lower bound on the window-averaged `E_π[W_E22 φ (prefSet π k)]`! -/
lemma hockey_stick_E22_lower_bound {n : Nat} (hn : N0_sg ≤ n) (φ : WCNF n) :
    let L := max 1 (k1_sg n - k0_sg n)
    (56 / 100 : ℝ) * W_simple φ ≤
      (1 / (L : ℝ)) * ∑ i : Fin L,
        (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), W_E22 φ (prefSet π (k0_sg n + i.val)) := by
  dsimp only
  set k0 := k0_sg n
  set k1 := k1_sg n
  set L := max 1 (k1 - k0)
  have hk0_lt_k1 : k0 < k1 := k0_sg_lt_k1_sg hn
  have hk1_lt_n : k1 < n := k1_sg_lt_n hn
  have hL_eq : L = k1 - k0 := Nat.max_eq_right (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2 : 2 ≤ n := by unfold N0_sg at hn; omega
  have hper_k : ∀ k : Nat, k ≤ n →
      (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), W_E22 φ (prefSet π k) =
      ((((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) * W_simple φ := by
    intro k hkn
    unfold W_E22
    simp_rw [← Finset.mul_sum]
    have hswap : (1 / (Nat.factorial n : ℝ)) * ((1 / 2 : ℝ) * ∑ π : Equiv.Perm (Fin n),
        ∑ u : Fin n, ∑ v : Fin n, if u ∉ prefSet π k ∧ v ∉ prefSet π k then wNet φ u v else 0) =
        (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, wNet φ u v *
          ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
            if u ∉ prefSet π k ∧ v ∉ prefSet π k then (1 : ℝ) else 0) := by
      have h1 : ∀ π : Equiv.Perm (Fin n), ∀ u v : Fin n,
          (if u ∉ prefSet π k ∧ v ∉ prefSet π k then wNet φ u v else 0) =
          wNet φ u v * (if u ∉ prefSet π k ∧ v ∉ prefSet π k then (1 : ℝ) else 0) := by
        intro π u v; split_ifs <;> ring
      simp_rw [h1]
      rw [← mul_assoc, mul_comm (1 / (Nat.factorial n : ℝ)) (1 / 2 : ℝ), mul_assoc]; congr 1
      rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
      rw [← Finset.mul_sum]; ring
    rw [hswap]
    have hin : ∀ u v : Fin n,
        wNet φ u v * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          if u ∉ prefSet π k ∧ v ∉ prefSet π k then (1 : ℝ) else 0) =
        ((((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) * wNet φ u v := by
      intro u v
      by_cases huv : u = v
      · subst huv; simp [wNet_self]
      · rw [perm_prob_two_not_mem hkn hn2 huv]; ring
    simp_rw [hin, ← Finset.mul_sum]
    unfold W_simple degW; ring
  have hsum_eq : (∑ i : Fin L, (1 / (Nat.factorial n : ℝ)) *
      ∑ π : Equiv.Perm (Fin n), W_E22 φ (prefSet π (k0 + i.val))) =
      ((∑ i : Fin L, ((n : ℝ) - ((k0 + i.val : Nat) : ℝ)) * ((n : ℝ) - ((k0 + i.val : Nat) : ℝ) - 1)) /
        ((n : ℝ) * ((n : ℝ) - 1))) * W_simple φ := by
    have h1 : ∀ i : Fin L, (1 / (Nat.factorial n : ℝ)) *
        ∑ π : Equiv.Perm (Fin n), W_E22 φ (prefSet π (k0 + i.val)) =
        ((((n : ℝ) - ((k0 + i.val : Nat) : ℝ)) * ((n : ℝ) - ((k0 + i.val : Nat) : ℝ) - 1)) /
          ((n : ℝ) * ((n : ℝ) - 1))) * W_simple φ := by
      intro i; exact hper_k (k0 + i.val) (by omega)
    simp_rw [h1, ← Finset.sum_mul, ← Finset.sum_div]
  rw [hsum_eq]
  -- Evaluate the exact cubic difference `∑_{i < L} (n - (k0 + i)) * (n - (k0 + i) - 1)`!
  set a : Nat := n - k0
  set b : Nat := n - k1
  have hab_diff : a - b = L := by omega
  have hcube : ∑ i : Fin L, ((n : ℝ) - ((k0 + i.val : Nat) : ℝ)) * ((n : ℝ) - ((k0 + i.val : Nat) : ℝ) - 1) =
      (1 / 3 : ℝ) * ((L : ℝ) * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 - 1)) := by
    have hbij : (∑ i : Fin L, ((n : ℝ) - ((k0 + i.val : Nat) : ℝ)) * ((n : ℝ) - ((k0 + i.val : Nat) : ℝ) - 1)) =
        ∑ r ∈ Finset.Ico b a, (r : ℝ) * ((r : ℝ) + 1) := by
      refine Finset.sum_bij (fun (i : Fin L) _ => a - 1 - i.val) ?_ ?_ ?_ ?_
      · intro i _; rw [Finset.mem_Ico]; omega
      · intro i₁ _ i₂ _ h; apply Fin.ext; omega
      · intro r hr
        rw [Finset.mem_Ico] at hr
        exact ⟨⟨a - 1 - r, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro i _
        have h1 : (n : ℝ) - ((k0 + i.val : Nat) : ℝ) = ((a - 1 - i.val : Nat) : ℝ) + 1 := by
          have : a - 1 - i.val + 1 + (k0 + i.val) = n := by omega
          have hcast : (((a - 1 - i.val : Nat) : ℝ) + 1) + ((k0 + i.val : Nat) : ℝ) = (n : ℝ) := by
            exact_mod_cast this
          linarith
        rw [h1]; ring
    rw [hbij]
    have hIco : (∑ r ∈ Finset.Ico b a, (r : ℝ) * ((r : ℝ) + 1)) +
        (∑ r ∈ Finset.range b, (r : ℝ) * ((r : ℝ) + 1)) =
        ∑ r ∈ Finset.range a, (r : ℝ) * ((r : ℝ) + 1) := by
      have hdisj : Disjoint (Finset.range b) (Finset.Ico b a) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        rw [Finset.mem_range] at hr1; rw [Finset.mem_Ico] at hr2; omega
      have hunion : Finset.range b ∪ Finset.Ico b a = Finset.range a := by
        ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [add_comm, ← Finset.sum_union hdisj, hunion]
    have ha3 := sum_range_mul_succ_real a
    have hb3 := sum_range_mul_succ_real b
    have hLab : (L : ℝ) = (a : ℝ) - (b : ℝ) := by
      rw [← hab_diff, Nat.cast_sub (by omega)]
    rw [hLab]; linarith
  rw [hcube]
  have hcancel : (1 / (L : ℝ)) *
      (((1 / 3 : ℝ) * ((L : ℝ) * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 - 1))) /
        ((n : ℝ) * ((n : ℝ) - 1)) * W_simple φ) =
      (((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 - 1) / (3 * (n : ℝ) * ((n : ℝ) - 1))) * W_simple φ := by
    field_simp [ne_of_gt hL_pos]
  rw [hcancel]
  have hratio_ge : (56 / 100 : ℝ) ≤
      ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 - 1) / (3 * (n : ℝ) * ((n : ℝ) - 1)) := by
    have ha_ge : (199 / 200 : ℝ) * (n : ℝ) ≤ (a : ℝ) := by
      have hnat : 199 * n ≤ 200 * a := by
        dsimp only [a, k0, k0_sg]; omega
      have hcast : (199 : ℝ) * (n : ℝ) ≤ 200 * (a : ℝ) := by exact_mod_cast hnat
      linarith
    have hb_ge : (1 / 2 : ℝ) * (n : ℝ) ≤ (b : ℝ) := by
      have hnat : n ≤ 2 * b := by
        dsimp only [b, k1, k1_sg]; omega
      have hcast : (n : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hnat
      linarith
    have hn_big : (50000 : ℝ) ≤ (n : ℝ) := by unfold N0_sg at hn; exact_mod_cast hn
    have hden_pos : 0 < 3 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    rw [le_div_iff₀ hden_pos]
    nlinarith
  exact mul_le_mul_of_nonneg_right hratio_ge (W_simple_nonneg φ)

/-- **MAIN THEOREM OF PART 4 (`algScaleGibbs_rom_gain`)**:
For any `n ≥ N0_sg = 50000`, `φ : WCNF n`, `σ : Fin n → Bool`, if heavy pairs carry at most
`γ_sg = 10^{-5}` fraction of `W_simple φ` and `violSimple φ σ ≤ 10^{-15} * W_simple φ`, then
`algScaleGibbs` beats `3 / 4` on `W_simple φ` by a full constant `1 / 20`! -/
theorem algScaleGibbs_rom_gain {n : Nat} (hn : N0_sg ≤ n) (φ : WCNF n) (σ : Fin n → Bool)
    (hlight : W_heavy α_sg φ ≤ γ_sg * W_simple φ)
    (hviol : violSimple φ σ ≤ (1 / (10 ^ 15 : ℝ)) * W_simple φ) :
    (3 / 4 : ℝ) * W_2_all φ + (1 / 20 : ℝ) * W_simple φ +
      (1 / 2 : ℝ) * (weightTaut φ + catWeight φ (isCat1 σ) + catWeight φ (isCat3Pos σ) + catWeight φ (isCat3Neg σ)) ≤
    romExpected algScaleGibbs n φ := by
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := factorial_pos_real n
  set k0 := k0_sg n
  set k1 := k1_sg n
  set L := max 1 (k1 - k0)
  have hk0_lt_k1 : k0 < k1 := k0_sg_lt_k1_sg hn
  have hk1_lt_n : k1 < n := k1_sg_lt_n hn
  have hL_eq : L = k1 - k0 := Nat.max_eq_right (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by unfold N0_sg at hn; exact_mod_cast (by omega : 0 < n)
  have hW0 : 0 ≤ W_simple φ := W_simple_nonneg φ
  -- Step 1: Upper bound the window-averaged `E_π[E_{z ~ μ_k}[W_viol_E22]] ≤ (16 / 100) * W_simple φ`!
  have hviol_ub :
      (1 / (L : ℝ)) * ∑ i : Fin L,
        (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          (let S0 := prefSet π k0
           let d := dhat φ S0
           let ord := ordOf d
           let V1 := prefSet π (k0 + i.val)
           let μ := optDist d ord β_sg (W_viol_H φ V1)
           ∑ z : Fin n → Bool, μ z * W_viol_E22 φ V1 z) ≤
      (16 / 100 : ℝ) * W_simple φ := by
    -- For each `i : Fin L`, use `perm_avg_D_up_eq_W_viol_E22` + `step3_bregman_markov_step`!
    have hper_i : ∀ i : Fin L,
        (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          (let S0 := prefSet π k0
           let d := dhat φ S0
           let ord := ordOf d
           let V1 := prefSet π (k0 + i.val)
           let μ := optDist d ord β_sg (W_viol_H φ V1)
           ∑ z : Fin n → Bool, μ z * W_viol_E22 φ V1 z) ≤
        (n : ℝ) * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          ((4 / β_sg) * dhat φ (prefSet π k0) (π ⟨k0 + i.val, by omega⟩) +
           (32 / 15 : ℝ) * (
             gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
               (W_viol_H φ (prefSet π (k0 + i.val)))
               (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                 (W_viol_H φ (prefSet π (k0 + i.val)))) -
             gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
               (W_viol_H φ (prefSet π (k0 + i.val + 1)))
               (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                 (W_viol_H φ (prefSet π (k0 + i.val + 1))))) +
           (if dhat φ (prefSet π k0) (π ⟨k0 + i.val, by omega⟩) < (1 / 2 : ℝ) * degW φ (π ⟨k0 + i.val, by omega⟩)
             then degW φ (π ⟨k0 + i.val, by omega⟩) else 0))) := by
      intro i
      have hk_lt : k0 + i.val < n := by omega
      have havg_eq := perm_avg_D_up_eq_W_viol_E22 hn φ (k := k0 + i.val) (by omega) hk_lt
      rw [← havg_eq]
      have hD_nn : 0 ≤ ∑ π : Equiv.Perm (Fin n),
          (let S0 := prefSet π k0
           let d := dhat φ S0
           let ord := ordOf d
           let V1 := prefSet π (k0 + i.val)
           let μ := optDist d ord β_sg (W_viol_H φ V1)
           ∑ z : Fin n → Bool, μ z * D_up φ ord V1 (π ⟨k0 + i.val, hk_lt⟩) z) := by
        apply Finset.sum_nonneg; intro π _
        dsimp only
        have hμ := optDist_mem (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
          (W_viol_H φ (prefSet π (k0 + i.val)))
        exact Finset.sum_nonneg (fun z _ => mul_nonneg (hμ.1 z) (D_up_nonneg _ _ _ _ z))
      have hnk_le : (n : ℝ) - ((k0 + i.val : Nat) : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (k0 + i.val)]
      have h1 : (1 / (Nat.factorial n : ℝ)) *
          (((n : ℝ) - ((k0 + i.val : Nat) : ℝ)) *
            ∑ π : Equiv.Perm (Fin n),
              (let S0 := prefSet π k0
               let d := dhat φ S0
               let ord := ordOf d
               let V1 := prefSet π (k0 + i.val)
               let μ := optDist d ord β_sg (W_viol_H φ V1)
               ∑ z : Fin n → Bool, μ z * D_up φ ord V1 (π ⟨k0 + i.val, hk_lt⟩) z)) ≤
          (n : ℝ) * ((1 / (Nat.factorial n : ℝ)) *
            ∑ π : Equiv.Perm (Fin n),
              (let S0 := prefSet π k0
               let d := dhat φ S0
               let ord := ordOf d
               let V1 := prefSet π (k0 + i.val)
               let μ := optDist d ord β_sg (W_viol_H φ V1)
               ∑ z : Fin n → Bool, μ z * D_up φ ord V1 (π ⟨k0 + i.val, hk_lt⟩) z)) := by
        have hle1 := mul_le_mul_of_nonneg_right hnk_le hD_nn
        have hle2 := mul_le_mul_of_nonneg_left hle1 (div_nonneg zero_le_one (le_of_lt hfact_pos))
        linarith
      refine le_trans h1 ?_
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hn_pos)
      apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (le_of_lt hfact_pos))
      apply Finset.sum_le_sum; intro π _
      exact step3_bregman_markov_step hn φ π hk_lt
    -- Sum `hper_i` over `i : Fin L` and swap `∑ i` inside `∑ π`!
    have hsum_i : (∑ i : Fin L, (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        (let S0 := prefSet π k0
         let d := dhat φ S0
         let ord := ordOf d
         let V1 := prefSet π (k0 + i.val)
         let μ := optDist d ord β_sg (W_viol_H φ V1)
         ∑ z : Fin n → Bool, μ z * W_viol_E22 φ V1 z)) ≤
        (n : ℝ) * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          ((4 / β_sg) * (∑ u : Fin n, if u ∉ prefSet π k0 then dhat φ (prefSet π k0) u else 0) +
           (32 / 15 : ℝ) * (
             gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
               (W_viol_H φ (prefSet π k0))
               (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                 (W_viol_H φ (prefSet π k0))) -
             gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
               (W_viol_H φ (prefSet π k1))
               (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                 (W_viol_H φ (prefSet π k1)))) +
           (∑ u : Fin n, if u ∉ prefSet π k0 ∧ dhat φ (prefSet π k0) u < (1 / 2 : ℝ) * degW φ u
             then degW φ u else 0))) := by
      have h1 : (∑ i : Fin L, (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          (let S0 := prefSet π k0
           let d := dhat φ S0
           let ord := ordOf d
           let V1 := prefSet π (k0 + i.val)
           let μ := optDist d ord β_sg (W_viol_H φ V1)
           ∑ z : Fin n → Bool, μ z * W_viol_E22 φ V1 z)) ≤
          (n : ℝ) * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), ∑ i : Fin L,
            ((4 / β_sg) * dhat φ (prefSet π k0) (π ⟨k0 + i.val, by omega⟩) +
             (32 / 15 : ℝ) * (
               gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                 (W_viol_H φ (prefSet π (k0 + i.val)))
                 (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                   (W_viol_H φ (prefSet π (k0 + i.val)))) -
               gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                 (W_viol_H φ (prefSet π (k0 + i.val + 1)))
                 (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                   (W_viol_H φ (prefSet π (k0 + i.val + 1))))) +
             (if dhat φ (prefSet π k0) (π ⟨k0 + i.val, by omega⟩) < (1 / 2 : ℝ) * degW φ (π ⟨k0 + i.val, by omega⟩)
               then degW φ (π ⟨k0 + i.val, by omega⟩) else 0))) := by
        calc
          _ ≤ ∑ i : Fin L, (n : ℝ) * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
                ((4 / β_sg) * dhat φ (prefSet π k0) (π ⟨k0 + i.val, by omega⟩) +
                 (32 / 15 : ℝ) * (
                   gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                     (W_viol_H φ (prefSet π (k0 + i.val)))
                     (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                       (W_viol_H φ (prefSet π (k0 + i.val)))) -
                   gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                     (W_viol_H φ (prefSet π (k0 + i.val + 1)))
                     (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                       (W_viol_H φ (prefSet π (k0 + i.val + 1))))) +
                 (if dhat φ (prefSet π k0) (π ⟨k0 + i.val, by omega⟩) < (1 / 2 : ℝ) * degW φ (π ⟨k0 + i.val, by omega⟩)
                   then degW φ (π ⟨k0 + i.val, by omega⟩) else 0))) :=
                Finset.sum_le_sum (fun i _ => hper_i i)
          _ = (n : ℝ) * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), ∑ i : Fin L,
                ((4 / β_sg) * dhat φ (prefSet π k0) (π ⟨k0 + i.val, by omega⟩) +
                 (32 / 15 : ℝ) * (
                   gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                     (W_viol_H φ (prefSet π (k0 + i.val)))
                     (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                       (W_viol_H φ (prefSet π (k0 + i.val)))) -
                   gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                     (W_viol_H φ (prefSet π (k0 + i.val + 1)))
                     (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                       (W_viol_H φ (prefSet π (k0 + i.val + 1))))) +
                 (if dhat φ (prefSet π k0) (π ⟨k0 + i.val, by omega⟩) < (1 / 2 : ℝ) * degW φ (π ⟨k0 + i.val, by omega⟩)
                   then degW φ (π ⟨k0 + i.val, by omega⟩) else 0))) := by
                rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      refine le_trans h1 ?_
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hn_pos)
      apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (le_of_lt hfact_pos))
      apply Finset.sum_le_sum; intro π _
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      -- Bound each of the 3 sums over `i : Fin L`!
      have hsum_dhat : (∑ i : Fin L, dhat φ (prefSet π k0) (π ⟨k0 + i.val, by omega⟩)) ≤
          ∑ u : Fin n, if u ∉ prefSet π k0 then dhat φ (prefSet π k0) u else 0 := by
        rw [← Equiv.sum_comp π]
        have hinj : ∑ i : Fin L, dhat φ (prefSet π k0) (π ⟨k0 + i.val, by omega⟩) =
            ∑ j : Fin n, if k0 ≤ j.val ∧ j.val < k1 then dhat φ (prefSet π k0) (π j) else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun (i : Fin L) _ => (⟨k0 + i.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
          · intro i _; simp; omega
          · intro i₁ _ i₂ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
          · intro j hj
            have hjb := (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.val - k0, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
          · intro i _; rfl
        rw [hinj]
        apply Finset.sum_le_sum; intro j _
        have hnot : π j ∉ prefSet π k0 ↔ k0 ≤ j.val := by simp [prefSet]
        by_cases hj : k0 ≤ j.val ∧ j.val < k1
        · rw [ite_eq_left hj, ite_eq_left (hnot.mpr hj.1)]
        · rw [ite_eq_right hj]
          by_cases h1 : π j ∉ prefSet π k0
          · rw [ite_eq_left h1]; exact dhat_nonneg hn φ (prefSet π k0) (π j)
          · rw [ite_eq_right h1]
      have hsum_bad : (∑ i : Fin L,
          if dhat φ (prefSet π k0) (π ⟨k0 + i.val, by omega⟩) < (1 / 2 : ℝ) * degW φ (π ⟨k0 + i.val, by omega⟩)
          then degW φ (π ⟨k0 + i.val, by omega⟩) else 0) ≤
          ∑ u : Fin n, if u ∉ prefSet π k0 ∧ dhat φ (prefSet π k0) u < (1 / 2 : ℝ) * degW φ u
            then degW φ u else 0 := by
        rw [← Equiv.sum_comp π]
        have hinj : (∑ i : Fin L,
            if dhat φ (prefSet π k0) (π ⟨k0 + i.val, by omega⟩) < (1 / 2 : ℝ) * degW φ (π ⟨k0 + i.val, by omega⟩)
            then degW φ (π ⟨k0 + i.val, by omega⟩) else 0) =
            ∑ j : Fin n, if k0 ≤ j.val ∧ j.val < k1 then
              (if dhat φ (prefSet π k0) (π j) < (1 / 2 : ℝ) * degW φ (π j) then degW φ (π j) else 0) else 0 := by
          symm; rw [← Finset.sum_filter]; symm
          refine Finset.sum_bij (fun (i : Fin L) _ => (⟨k0 + i.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
          · intro i _; simp; omega
          · intro i₁ _ i₂ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
          · intro j hj
            have hjb := (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.val - k0, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
          · intro i _; rfl
        rw [hinj]
        apply Finset.sum_le_sum; intro j _
        have hnot : π j ∉ prefSet π k0 ↔ k0 ≤ j.val := by simp [prefSet]
        by_cases hj : k0 ≤ j.val ∧ j.val < k1
        · rw [ite_eq_left hj]
          by_cases hlt : dhat φ (prefSet π k0) (π j) < (1 / 2 : ℝ) * degW φ (π j)
          · rw [ite_eq_left hlt, ite_eq_left ⟨hnot.mpr hj.1, hlt⟩]
          · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt h.2)]
        · rw [ite_eq_right hj]
          by_cases h1 : π j ∉ prefSet π k0 ∧ dhat φ (prefSet π k0) (π j) < (1 / 2 : ℝ) * degW φ (π j)
          · rw [ite_eq_left h1]; exact degW_nonneg φ (π j)
          · rw [ite_eq_right h1]
      have htel : (∑ i : Fin L,
          (gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
              (W_viol_H φ (prefSet π (k0 + i.val)))
              (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                (W_viol_H φ (prefSet π (k0 + i.val)))) -
            gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
              (W_viol_H φ (prefSet π (k0 + i.val + 1)))
              (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                (W_viol_H φ (prefSet π (k0 + i.val + 1)))))) =
          gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
            (W_viol_H φ (prefSet π k0))
            (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
              (W_viol_H φ (prefSet π k0))) -
          gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
            (W_viol_H φ (prefSet π k1))
            (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
              (W_viol_H φ (prefSet π k1))) := by
        let f : Nat → ℝ := fun r =>
          gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
            (W_viol_H φ (prefSet π (k0 + r)))
            (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
              (W_viol_H φ (prefSet π (k0 + r))))
        have h1 : (∑ i : Fin L, (f i.val - f (i.val + 1))) = f 0 - f L := by
          rw [Fin.sum_univ_eq_sum_range (fun r => f r - f (r + 1))]
          exact Finset.sum_range_sub' f L
        have hk0L : k0 + L = k1 := by omega
        simpa only [f, add_zero, hk0L, Nat.add_assoc] using h1
      rw [htel]
      have h4β : 0 ≤ 4 / β_sg := by unfold β_sg; norm_num
      have hmul_d := mul_le_mul_of_nonneg_left hsum_dhat h4β
      linarith
    -- Lower bound `Ψ(k1)` for every `π` by plugging Dirac `δ_σ` into `optDist_isMax`!
    have hΨk1_lb : ∀ π : Equiv.Perm (Fin n),
        -β_sg * violSimple φ σ ≤
          gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
            (W_viol_H φ (prefSet π k1))
            (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
              (W_viol_H φ (prefSet π k1))) := by
      intro π
      set d := dhat φ (prefSet π k0)
      set ord := ordOf d
      let δ : (Fin n → Bool) → ℝ := fun z => if z = σ then 1 else 0
      have hδ : δ ∈ probSimplex (Fin n → Bool) := by
        constructor
        · intro z; dsimp only [δ]; split_ifs <;> norm_num
        · dsimp only [δ]; rw [Finset.sum_eq_single σ]
          · simp
          · intro z _ hz; exact ite_eq_right hz
          · intro h; exact absurd (Finset.mem_univ _) h
      have hmax := optDist_isMax d ord β_sg (W_viol_H φ (prefSet π k1)) hδ
      have hent_nn : 0 ≤ weightedPrefEnt d ord δ := by
        unfold weightedPrefEnt
        apply Finset.sum_nonneg; intro j _
        exact mul_nonneg (deltaW_nonneg (dhat_nonneg hn φ (prefSet π k0)) (fun i j hij => ordOf_antitone d hij) j)
          (shannonEnt_nonneg (marg_mem_probSimplex _ hδ))
      have hW_δ : ∑ z : Fin n → Bool, δ z * W_viol_H φ (prefSet π k1) z ≤ violSimple φ σ := by
        have h1 : ∑ z : Fin n → Bool, δ z * W_viol_H φ (prefSet π k1) z = W_viol_H φ (prefSet π k1) σ := by
          rw [Finset.sum_eq_single σ]
          · simp [δ]
          · intro z _ hz; simp [δ, hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, ← W_viol_H_univ φ σ]
        exact W_viol_H_mono φ (Finset.subset_univ _) σ
      unfold gibbsObj at hmax ⊢
      have hβ0 : 0 ≤ β_sg := by unfold β_sg; norm_num
      nlinarith
    -- Average the three terms over `π ∈ S_n`!
    have hRHS_avg :
        (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          ((4 / β_sg) * (∑ u : Fin n, if u ∉ prefSet π k0 then dhat φ (prefSet π k0) u else 0) +
           (32 / 15 : ℝ) * (
             gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
               (W_viol_H φ (prefSet π k0))
               (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                 (W_viol_H φ (prefSet π k0))) -
             gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
               (W_viol_H φ (prefSet π k1))
               (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                 (W_viol_H φ (prefSet π k1)))) +
           (∑ u : Fin n, if u ∉ prefSet π k0 ∧ dhat φ (prefSet π k0) u < (1 / 2 : ℝ) * degW φ u
             then degW φ u else 0)) ≤
        (75 / 1000 : ℝ) * W_simple φ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
      have hsplit :
          (1 / (Nat.factorial n : ℝ)) *
            ((4 / β_sg) * ∑ π : Equiv.Perm (Fin n),
                (∑ u : Fin n, if u ∉ prefSet π k0 then dhat φ (prefSet π k0) u else 0) +
             (32 / 15 : ℝ) * ((∑ π : Equiv.Perm (Fin n),
                gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                  (W_viol_H φ (prefSet π k0))
                  (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                    (W_viol_H φ (prefSet π k0)))) -
              ∑ π : Equiv.Perm (Fin n),
                gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                  (W_viol_H φ (prefSet π k1))
                  (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                    (W_viol_H φ (prefSet π k1)))) +
             ∑ π : Equiv.Perm (Fin n),
               (∑ u : Fin n, if u ∉ prefSet π k0 ∧ dhat φ (prefSet π k0) u < (1 / 2 : ℝ) * degW φ u
                 then degW φ u else 0)) =
          (4 / β_sg) * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
              (∑ u : Fin n, if u ∉ prefSet π k0 then dhat φ (prefSet π k0) u else 0)) +
          (32 / 15 : ℝ) * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
              gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                (W_viol_H φ (prefSet π k0))
                (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                  (W_viol_H φ (prefSet π k0)))) -
          (32 / 15 : ℝ) * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
              gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                (W_viol_H φ (prefSet π k1))
                (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                  (W_viol_H φ (prefSet π k1)))) +
          ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
              (∑ u : Fin n, if u ∉ prefSet π k0 ∧ dhat φ (prefSet π k0) u < (1 / 2 : ℝ) * degW φ u
                then degW φ u else 0)) := by ring
      rw [hsplit]
      have hT1 := sum_dhat_not_mem_rom_le hn φ
      have hT2 := step2_rom_upper_bound hn φ hlight
      have hT4 := bad_vertex_rom_bound hn φ hlight
      have hT3 : -β_sg * violSimple φ σ ≤
          (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
            gibbsObj (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
              (W_viol_H φ (prefSet π k1))
              (optDist (dhat φ (prefSet π k0)) (ordOf (dhat φ (prefSet π k0))) β_sg
                (W_viol_H φ (prefSet π k1))) := by
        have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun π _ => hΨk1_lb π)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum
        have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (le_of_lt hfact_pos))
        have hcancel : (1 / (Nat.factorial n : ℝ)) * ((Nat.factorial n : ℝ) * (-β_sg * violSimple φ σ)) =
            -β_sg * violSimple φ σ := by
          field_simp [ne_of_gt hfact_pos]
        linarith
      have hβ_val : β_sg = 30000000 := rfl
      dsimp only [k0] at hT3 ⊢
      rw [hβ_val] at hT2 hT3 ⊢
      linarith
    have hmul_n := mul_le_mul_of_nonneg_left hRHS_avg (le_of_lt hn_pos)
    have hcomb := le_trans hsum_i hmul_n
    have hmul_L := mul_le_mul_of_nonneg_left hcomb (div_nonneg zero_le_one (le_of_lt hL_pos))
    have hn_div_L : (n : ℝ) / (L : ℝ) ≤ 100 / 49 := by
      rw [div_le_iff₀ hL_pos]
      have hnat : 49 * n ≤ 100 * L := by
        dsimp only [L, k1, k0, k1_sg, k0_sg]; unfold N0_sg at hn; omega
      have hcast : (49 : ℝ) * (n : ℝ) ≤ 100 * (L : ℝ) := by exact_mod_cast hnat
      linarith
    have hreassoc : (1 / (L : ℝ)) * ((n : ℝ) * ((75 / 1000 : ℝ) * W_simple φ)) =
        ((n : ℝ) / (L : ℝ)) * ((75 / 1000 : ℝ) * W_simple φ) := by ring
    rw [hreassoc] at hmul_L
    nlinarith
  -- Step 2: Combine with `hockey_stick_E22_lower_bound`, `scaleGibbsFixed_paritySat_surplus`, and `expected_symmetrize_decomp`!
  have hE22_lb := hockey_stick_E22_lower_bound hn φ
  have hsurplus_avg :
      (1 / 10 : ℝ) * W_simple φ ≤
        (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
          ((∑ x : Fin n → Bool, runProb scaleGibbsRaw φ π x * paritySatSimple φ x) - (1 / 2 : ℝ) * W_simple φ) := by
    have hrun_eq : ∀ π : Equiv.Perm (Fin n),
        ((∑ x : Fin n → Bool, runProb scaleGibbsRaw φ π x * paritySatSimple φ x) - (1 / 2 : ℝ) * W_simple φ) =
        (1 / (L : ℝ)) * ∑ i : Fin L,
          ((1 / 2 : ℝ) * W_E22 φ (prefSet π (k0 + i.val)) -
            (let S0 := prefSet π k0
             let d := dhat φ S0
             let ord := ordOf d
             let V1 := prefSet π (k0 + i.val)
             let μ := optDist d ord β_sg (W_viol_H φ V1)
             ∑ z : Fin n → Bool, μ z * W_viol_E22 φ V1 z)) := by
      intro π
      have hmix : ∀ x : Fin n → Bool,
          runProb scaleGibbsRaw φ π x =
          (1 / (L : ℝ)) * ∑ i : Fin L, runProb (scaleGibbsFixed (k0 + i.val)) φ π x := by
        intro x
        unfold scaleGibbsRaw
        rw [runProb_mixAlgN (hsum := fun m => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hm_pos : (0 : ℝ) < ((max 1 (k1_sg m - k0_sg m) : Nat) : ℝ) :=
            Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
          field_simp [ne_of_gt hm_pos])]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [ite_eq_left hn]
      simp_rw [hmix]
      have hswap : (∑ x : Fin n → Bool,
            ((1 / (L : ℝ)) * ∑ i : Fin L, runProb (scaleGibbsFixed (k0 + i.val)) φ π x) * paritySatSimple φ x) =
          (1 / (L : ℝ)) * ∑ i : Fin L,
            ∑ x : Fin n → Bool, runProb (scaleGibbsFixed (k0 + i.val)) φ π x * paritySatSimple φ x := by
        simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hswap]
      have hconst : (1 / 2 : ℝ) * W_simple φ =
          (1 / (L : ℝ)) * ∑ _i : Fin L, ((1 / 2 : ℝ) * W_simple φ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hL_pos]
      rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; apply Finset.sum_congr rfl; intro i _
      exact scaleGibbsFixed_paritySat_surplus hn (k := k0 + i.val) (by omega) (by omega) φ π
    simp_rw [hrun_eq]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsplit : (1 / (Nat.factorial n : ℝ)) * ((1 / (L : ℝ)) * ∑ i : Fin L, ∑ π : Equiv.Perm (Fin n),
          ((1 / 2 : ℝ) * W_E22 φ (prefSet π (k0 + i.val)) -
            (let S0 := prefSet π k0
             let d := dhat φ S0
             let ord := ordOf d
             let V1 := prefSet π (k0 + i.val)
             let μ := optDist d ord β_sg (W_viol_H φ V1)
             ∑ z : Fin n → Bool, μ z * W_viol_E22 φ V1 z))) =
        (1 / 2 : ℝ) * ((1 / (L : ℝ)) * ∑ i : Fin L,
          (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), W_E22 φ (prefSet π (k0 + i.val))) -
        ((1 / (L : ℝ)) * ∑ i : Fin L,
          (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
            (let S0 := prefSet π k0
             let d := dhat φ S0
             let ord := ordOf d
             let V1 := prefSet π (k0 + i.val)
             let μ := optDist d ord β_sg (W_viol_H φ V1)
             ∑ z : Fin n → Bool, μ z * W_viol_E22 φ V1 z)) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hsplit]
    linarith
  -- Step 3: Average `expected_symmetrize_decomp scaleGibbsRaw φ σ π` over `π ∈ S_n`!
  unfold romExpected algScaleGibbs
  have hsum_dec := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (fun π _ => expected_symmetrize_decomp scaleGibbsRaw φ σ π)
  have havg_dec := mul_le_mul_of_nonneg_left hsum_dec (div_nonneg zero_le_one (le_of_lt hfact_pos))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
    ← Finset.mul_sum] at havg_dec
  have hcancel :
      (1 / (Nat.factorial n : ℝ)) *
        ((Nat.factorial n : ℝ) * ((3 / 4 : ℝ) * W_2_all φ) +
         (1 / 2 : ℝ) * ∑ π : Equiv.Perm (Fin n),
           ((∑ x : Fin n → Bool, runProb scaleGibbsRaw φ π x * paritySatSimple φ x) - (1 / 2 : ℝ) * W_simple φ) +
         (Nat.factorial n : ℝ) *
           ((1 / 2 : ℝ) * (weightTaut φ + catWeight φ (isCat1 σ) + catWeight φ (isCat3Pos σ) + catWeight φ (isCat3Neg σ)))) =
      (3 / 4 : ℝ) * W_2_all φ +
      (1 / 2 : ℝ) * ((1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n),
        ((∑ x : Fin n → Bool, runProb scaleGibbsRaw φ π x * paritySatSimple φ x) - (1 / 2 : ℝ) * W_simple φ)) +
      (1 / 2 : ℝ) * (weightTaut φ + catWeight φ (isCat1 σ) + catWeight φ (isCat3Pos σ) + catWeight φ (isCat3Neg σ)) := by
    field_simp [ne_of_gt hfact_pos]
  rw [hcancel] at havg_dec
  linarith


/- ========================================================================= -/
/- proofs/dev/Part5_Assembly.lean -/
/- ========================================================================= -/




/-! ### Part 5: 3-Algorithm Mixture Assembly (`algStar`) & Complete Proof of `Goal` -/

noncomputable def ε_mix : ℝ := 1 / (10 ^ 25 : ℝ)
noncomputable def g1_mix : ℝ := 1 / (10 ^ 58 : ℝ)
noncomputable def g3_mix : ℝ := 1 / (2048 * (10 ^ 15 : ℝ))
noncomputable def p3_mix : ℝ := g1_mix / 4
noncomputable def p4_mix : ℝ := p3_mix * g3_mix / 4
noncomputable def p1_mix : ℝ := 1 - p3_mix - p4_mix
noncomputable def c_star : ℝ := 3 / 4 + p4_mix / 100

noncomputable def mixWeights (_n : Nat) : Fin 3 → ℝ
  | ⟨0, _⟩ => p1_mix
  | ⟨1, _⟩ => p3_mix
  | ⟨2, _⟩ => p4_mix

lemma mixWeights_nonneg (n : Nat) (i : Fin 3) : 0 ≤ mixWeights n i := by
  fin_cases i <;>
    simp only [mixWeights, p1_mix, p4_mix, p3_mix, g1_mix, g3_mix] <;>
    norm_num

lemma mixWeights_sum_one (n : Nat) : ∑ i : Fin 3, mixWeights n i = 1 := by
  rw [Fin.sum_univ_three]
  simp only [mixWeights, p1_mix, p4_mix, p3_mix, g1_mix, g3_mix]
  norm_num

noncomputable def mixComponents (_n : Nat) : Fin 3 → RandOnlineAlg
  | ⟨0, _⟩ => algDG
  | ⟨1, _⟩ => algGreedyPar
  | ⟨2, _⟩ => algScaleGibbs

/-- The 3-algorithm randomized online Max-SAT algorithm achieving competitive ratio `c_star > 3/4`
in the random-order model with full clause information. -/
noncomputable def algStar : RandOnlineAlg :=
  mixAlgN (ι := fun _ => Fin 3) mixWeights mixWeights_nonneg mixComponents

lemma romExpected_algStar_eq (n : Nat) (φ : WCNF n) :
    romExpected algStar n φ =
      p1_mix * romExpected algDG n φ +
      p3_mix * romExpected algGreedyPar n φ +
      p4_mix * romExpected algScaleGibbs n φ := by
  unfold algStar
  rw [romExpected_mixAlgN mixWeights mixWeights_nonneg mixWeights_sum_one mixComponents n φ]
  rw [Fin.sum_univ_three]
  rfl

lemma satWeight_nonneg' {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) : 0 ≤ satWeight φ σ := by
  unfold satWeight
  rw [list_map_sum_eq_fin]
  apply Finset.sum_nonneg; intro i _
  split_ifs; exact (φ[i.val]).weight_nonneg; exact le_rfl

lemma catWeight_nonneg' {n : Nat} (φ : WCNF n) (P : WClause n → Prop) : 0 ≤ catWeight φ P := by
  unfold catWeight
  rw [list_map_sum_eq_fin]
  apply Finset.sum_nonneg; intro i _
  split_ifs; exact (φ[i.val]).weight_nonneg; exact le_rfl

/-- Main theorem resolving `Boundless.Problems.Curated.OnlineMaxSatRandomOrder.Goal` affirmatively. -/
theorem OnlineMaxSatRandomOrder_proved :
    Boundless.Problems.Curated.OnlineMaxSatRandomOrder.Goal := by
  refine ⟨c_star, ?_, algStar, ?_⟩
  · simp only [c_star, p4_mix, p3_mix, g1_mix, g3_mix]; norm_num
  · intro n φ σ
    rw [romExpected_algStar_eq]
    set OPT := satWeight φ σ
    set W_U := weightUnsat φ σ
    set W_T := weightTaut φ
    set W_1 := catWeight φ (isCat1 σ)
    set W_2D := catWeight φ (isCat2D σ)
    set W_2H := catWeight φ (isCat2H σ)
    set W_3P := catWeight φ (isCat3Pos σ)
    set W_3N := catWeight φ (isCat3Neg σ)
    set W_rest := W_U + W_T + W_1 + W_2D + W_3P + W_3N
    have hOPT0 : 0 ≤ OPT := satWeight_nonneg' φ σ
    have hWU0 : 0 ≤ W_U := weightUnsat_nonneg φ σ
    have hWT0 : 0 ≤ W_T := weightTaut_nonneg φ
    have hW10 : 0 ≤ W_1 := catWeight_nonneg' φ (isCat1 σ)
    have hW2D0 : 0 ≤ W_2D := catWeight_nonneg' φ (isCat2D σ)
    have hW3P0 : 0 ≤ W_3P := catWeight_nonneg' φ (isCat3Pos σ)
    have hW3N0 : 0 ≤ W_3N := catWeight_nonneg' φ (isCat3Neg σ)
    have hsat : OPT = W_T + W_1 + W_2D + W_2H + W_3P + W_3N := satWeight_decomp φ σ
    have hp1_0 : 0 ≤ p1_mix := by simp only [p1_mix, p4_mix, p3_mix, g1_mix, g3_mix]; norm_num
    have hp3_0 : 0 ≤ p3_mix := by simp only [p3_mix, g1_mix]; norm_num
    have hp4_0 : 0 ≤ p4_mix := by simp only [p4_mix, p3_mix, g1_mix, g3_mix]; norm_num
    have hDG_always : (3 / 4 : ℝ) * OPT ≤ romExpected algDG n φ := algDG_rom_always φ σ
    have hGP_half : (1 / 2 : ℝ) * OPT ≤ romExpected algGreedyPar n φ :=
      romExpected_symmetrize_ge_half greedyParRaw φ σ
    have hSG_half : (1 / 2 : ℝ) * OPT ≤ romExpected algScaleGibbs n φ :=
      romExpected_symmetrize_ge_half scaleGibbsRaw φ σ
    -- Case 1: Non-homogeneous-2-clause or unsatisfied clauses carry at least `ε_mix * OPT`.
    by_cases hcase1 : ε_mix * OPT ≤ W_rest
    · have hDG_gain : (3 / 4 + g1_mix) * OPT ≤ romExpected algDG n φ := by
        have h1 := algDG_rom_gain φ σ (ε := ε_mix)
          (by unfold ε_mix; norm_num) (by unfold ε_mix; norm_num) hcase1
        have heq : (3 / 4 + ε_mix ^ 2 / (10 ^ 8 : ℝ)) = 3 / 4 + g1_mix := by
          unfold ε_mix g1_mix; norm_num
        rw [heq] at h1; exact h1
      have hcoeff : c_star ≤ p1_mix * (3 / 4 + g1_mix) + p3_mix * (1 / 2) + p4_mix * (1 / 2) := by
        simp only [c_star, p1_mix, p4_mix, p3_mix, g1_mix, g3_mix]; norm_num
      have h1 := mul_le_mul_of_nonneg_left hDG_gain hp1_0
      have h2 := mul_le_mul_of_nonneg_left hGP_half hp3_0
      have h3 := mul_le_mul_of_nonneg_left hSG_half hp4_0
      have h4 := mul_le_mul_of_nonneg_right hcoeff hOPT0
      linarith
    · -- Otherwise `W_rest < ε_mix * OPT`: almost all weight is in simple homogeneous 2-clauses.
      have hrest_lt : W_rest < ε_mix * OPT := not_le.mp hcase1
      have hW2H_le : W_2H ≤ W_2_all φ := catWeight_2H_le_W_2_all φ σ
      have hsub_le : W_2_all φ - W_simple φ ≤ 2 * (W_2D + W_U) := W_2_all_sub_W_simple_le φ σ
      have hWsimple_ge : (1 / 2 : ℝ) * OPT ≤ W_simple φ := by
        have hε_small : (3 : ℝ) * ε_mix ≤ 1 / 2 := by unfold ε_mix; norm_num
        have h1 : OPT - 3 * W_rest ≤ W_simple φ := by linarith
        have h2 := mul_le_mul_of_nonneg_right hε_small hOPT0
        linarith
      have hGP_base : (3 / 4 : ℝ) * W_2_all φ + (α_sg ^ 2 / 1024 : ℝ) * W_heavy α_sg φ +
            (1 / 2 : ℝ) * (W_T + W_1 + W_3P + W_3N) ≤ romExpected algGreedyPar n φ :=
        algGreedyPar_rom_gain (α := α_sg) (by unfold α_sg; norm_num) (by unfold α_sg; norm_num) φ σ
      have h34_minus : (3 / 4 - ε_mix) * OPT ≤
          (3 / 4 : ℝ) * W_2_all φ + (1 / 2 : ℝ) * (W_T + W_1 + W_3P + W_3N) := by
        linarith
      -- Split on whether `n ≥ N0_sg` AND `W_heavy α_sg φ ≤ γ_sg * W_simple φ`.
      by_cases hcase3 : N0_sg ≤ n ∧ W_heavy α_sg φ ≤ γ_sg * W_simple φ
      · -- Case 3: Large `n` and light graph -> `algScaleGibbs` wins!
        have hviol_le : violSimple φ σ ≤ (1 / (10 ^ 15 : ℝ)) * W_simple φ := by
          have hv1 : violSimple φ σ ≤ W_2D + W_U := violSimple_le φ σ
          have h2ε : 2 * ε_mix ≤ 1 / (10 ^ 15 : ℝ) := by unfold ε_mix; norm_num
          have hε0 : 0 ≤ ε_mix := by unfold ε_mix; norm_num
          have h1 : ε_mix * OPT ≤ (2 * ε_mix) * W_simple φ := by
            have := mul_le_mul_of_nonneg_left hWsimple_ge hε0; linarith
          have h2 : (2 * ε_mix) * W_simple φ ≤ (1 / (10 ^ 15 : ℝ)) * W_simple φ :=
            mul_le_mul_of_nonneg_right h2ε (W_simple_nonneg φ)
          linarith
        have hSG_gain_raw := algScaleGibbs_rom_gain hcase3.1 φ σ hcase3.2 hviol_le
        have hSG_gain : (3 / 4 - ε_mix + 1 / 40) * OPT ≤ romExpected algScaleGibbs n φ := by
          linarith
        have hGP_loss : (3 / 4 - ε_mix) * OPT ≤ romExpected algGreedyPar n φ := by
          have hH0 : 0 ≤ (α_sg ^ 2 / 1024 : ℝ) * W_heavy α_sg φ :=
            mul_nonneg (by unfold α_sg; norm_num) (W_heavy_nonneg α_sg φ)
          linarith
        have hcoeff : c_star ≤
            p1_mix * (3 / 4) + p3_mix * (3 / 4 - ε_mix) + p4_mix * (3 / 4 - ε_mix + 1 / 40) := by
          simp only [c_star, p1_mix, p4_mix, p3_mix, g1_mix, g3_mix, ε_mix]; norm_num
        have h1 := mul_le_mul_of_nonneg_left hDG_always hp1_0
        have h2 := mul_le_mul_of_nonneg_left hGP_loss hp3_0
        have h3 := mul_le_mul_of_nonneg_left hSG_gain hp4_0
        have h4 := mul_le_mul_of_nonneg_right hcoeff hOPT0
        linarith
      · -- Case 2: Either `n < N0_sg` or `γ_sg * W_simple φ < W_heavy α_sg φ` -> `algGreedyPar` wins!
        have hheavy_ge : γ_sg * W_simple φ ≤ W_heavy α_sg φ := by
          by_cases hn_big : N0_sg ≤ n
          · have hgt : ¬ W_heavy α_sg φ ≤ γ_sg * W_simple φ := fun h => hcase3 ⟨hn_big, h⟩
            exact le_of_lt (not_le.mp hgt)
          · have hn_lt : n < N0_sg := not_le.mp hn_big
            have hnα : (n : ℝ) * α_sg ≤ 1 / 2 := by
              have hcast : (n : ℝ) ≤ 50000 := by unfold N0_sg at hn_lt; exact_mod_cast le_of_lt hn_lt
              unfold α_sg; linarith
            have hhalf := small_n_heavy_ge_half (by unfold α_sg; norm_num) hnα φ
            have hγ_le : γ_sg ≤ 1 / 2 := by unfold γ_sg; norm_num
            have h1 := mul_le_mul_of_nonneg_right hγ_le (W_simple_nonneg φ)
            linarith
        have hGP_gain : (3 / 4 + g3_mix - ε_mix) * OPT ≤ romExpected algGreedyPar n φ := by
          have hterm_ge : g3_mix * OPT ≤ (α_sg ^ 2 / 1024 : ℝ) * W_heavy α_sg φ := by
            have hα2_pos : 0 ≤ (α_sg ^ 2 / 1024 : ℝ) := by unfold α_sg; norm_num
            have h1 := mul_le_mul_of_nonneg_left hheavy_ge hα2_pos
            have h2 : (α_sg ^ 2 / 1024 : ℝ) * (γ_sg * W_simple φ) = (2 * g3_mix) * W_simple φ := by
              unfold α_sg γ_sg g3_mix; ring
            have hg3_pos : 0 ≤ g3_mix := by unfold g3_mix; norm_num
            have h3 := mul_le_mul_of_nonneg_left hWsimple_ge hg3_pos
            linarith
          linarith
        have hcoeff : c_star ≤
            p1_mix * (3 / 4) + p3_mix * (3 / 4 + g3_mix - ε_mix) + p4_mix * (1 / 2) := by
          simp only [c_star, p1_mix, p4_mix, p3_mix, g1_mix, g3_mix, ε_mix]; norm_num
        have h1 := mul_le_mul_of_nonneg_left hDG_always hp1_0
        have h2 := mul_le_mul_of_nonneg_left hGP_gain hp3_0
        have h3 := mul_le_mul_of_nonneg_left hSG_half hp4_0
        have h4 := mul_le_mul_of_nonneg_right hcoeff hOPT0
        linarith



end OnlineMaxSatProof

/-- Resolution of `CS-H-OL-0118` (`Boundless.Problems.Curated.OnlineMaxSatRandomOrder.Goal`). -/
theorem BR.solution : Boundless.Problems.Curated.OnlineMaxSatRandomOrder.Goal :=
  OnlineMaxSatProof.OnlineMaxSatRandomOrder_proved
