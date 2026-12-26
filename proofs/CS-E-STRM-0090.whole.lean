import Boundless.Problems.Curated.CatalyticStreamingExactHeavyHitters
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Exact heavy hitters in eight forward passes.

A dirty circular row per item implements an arbitrary frequency lookup. Rotate
on arrivals, read a linear statistic of column zero, undo the rotations in a
second forward pass, and add the lookup table to every row. Repeating the two
passes and subtracting the table restores every cell. The difference of the
readings is precisely the statistic applied to the clean lookups.

First read the sum of the squares. Then use threshold indicators as the table
and read 2k power sums of the heavy labels, where k is the inverse accuracy.
The dirty words wrap modulo a power of two; each clean result is small enough
that its integer value is exact. A separate prime is used only for decoding.
-/

open Boundless.Problems.Curated.CatalyticStreamingExactHeavyHitters
open Finset

namespace CyclicHitters

noncomputable section

/-! Power sums separate small subsets. Multiply by one linear factor at a time
so the interpolation argument needs no polynomial infrastructure. -/

private theorem extend_moments {n d : ℕ} {K : Type} [Field K] (x : Fin n → K)
    (S T : Finset (Fin n)) (mom : ∀ r < d, ∑ i ∈ S, x i ^ r = ∑ i ∈ T, x i ^ r)
    (U : Finset (Fin n)) (r : ℕ) (hr : r + U.card < d) :
    ∑ i ∈ S, x i ^ r * ∏ a ∈ U, (x i - x a) =
    ∑ i ∈ T, x i ^ r * ∏ a ∈ U, (x i - x a) := by
  induction U using Finset.induction_on generalizing r with
  | empty => simpa using mom r (by simpa using hr)
  | @insert a U ha ih =>
    rw [card_insert_of_notMem ha] at hr
    have step (A : Finset (Fin n)) :
        ∑ i ∈ A, x i ^ r * ∏ b ∈ insert a U, (x i - x b) =
        (∑ i ∈ A, x i ^ (r + 1) * ∏ b ∈ U, (x i - x b)) -
          x a * ∑ i ∈ A, x i ^ r * ∏ b ∈ U, (x i - x b) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [prod_insert ha, pow_succ]
      ring
    rw [step, step, ih (r + 1) (by omega), ih r (by omega)]

private theorem subset_of_moments {n k : ℕ} {K : Type} [Field K] (x : Fin n → K)
    (hx : Function.Injective x) (S T : Finset (Fin n)) (hs : S.card ≤ k) (ht : T.card ≤ k)
    (mom : ∀ r < 2 * k, ∑ i ∈ S, x i ^ r = ∑ i ∈ T, x i ^ r) : S ⊆ T := by
  intro i hi
  by_contra hnot
  let U := (S ∪ T).erase i
  have hu : 0 + U.card < 2 * k := by
    have hi' : i ∈ S ∪ T := mem_union_left T hi
    have := card_union_le S T
    have := card_pos.mpr (show S.Nonempty from ⟨i, hi⟩)
    unfold U
    rw [card_erase_of_mem hi']
    omega
  let f := fun j => ∏ a ∈ U, (x j - x a)
  have zero (j : Fin n) (hj : j ∈ S ∪ T) (hne : j ≠ i) : f j = 0 :=
    prod_eq_zero (show j ∈ U from mem_erase.mpr ⟨hne, hj⟩) (sub_self _)
  have eq : ∑ j ∈ S, f j = ∑ j ∈ T, f j := by
    simpa [f] using extend_moments x S T mom U 0 hu
  have right : ∑ j ∈ T, f j = 0 := sum_eq_zero fun j hj =>
    zero j (mem_union_right S hj) (by rintro rfl; exact hnot hj)
  have left : ∑ j ∈ S, f j = f i :=
    sum_eq_single i (fun j hj hne => zero j (mem_union_left T hj) hne) (fun h => (h hi).elim)
  have nz : f i ≠ 0 := prod_ne_zero_iff.mpr fun a ha =>
    sub_ne_zero.mpr fun h => (mem_erase.mp ha).1 (hx h).symm
  exact nz (left.symm.trans (eq.trans right))

private def weight (p L : ℕ) {n : ℕ} (i : Fin n) (j : ℕ) : ZMod L :=
  ((i.val : ZMod p) ^ j).val

private def code (p L k : ℕ) {n : ℕ} (S : Finset (Fin n)) : Fin (2*k) → ZMod L :=
  fun j => ∑ i ∈ S, weight p L i j.val

private theorem code_inj {n k p L : ℕ} [Fact p.Prime] (hp : n < p) (hL : n * p < L)
    (S T : Finset (Fin n)) (hs : S.card ≤ k) (ht : T.card ≤ k)
    (he : code p L k S = code p L k T) : S = T := by
  let x := fun i : Fin n => (i.val : ZMod p)
  have hx : Function.Injective x := by
    intro i j hij
    have h := congrArg ZMod.val hij
    unfold x at h
    rw [ZMod.val_natCast_of_lt (lt_trans i.isLt hp),
      ZMod.val_natCast_of_lt (lt_trans j.isLt hp)] at h
    exact Fin.ext h
  have moments (r : ℕ) (hr : r < 2 * k) : ∑ i ∈ S, x i ^ r = ∑ i ∈ T, x i ^ r := by
    let j : Fin (2*k) := ⟨r, hr⟩
    have recover (A : Finset (Fin n)) :
        ((code p L k A j).val : ZMod p) = ∑ i ∈ A, x i ^ r := by
      have small : ∑ i ∈ A, (x i ^ r).val < L := by
        apply lt_of_le_of_lt _ hL
        calc
          _ ≤ ∑ _i ∈ A, p := sum_le_sum fun i _ => (ZMod.val_lt _).le
          _ = A.card * p := by simp
          _ ≤ n * p := Nat.mul_le_mul_right p (by simpa using card_le_univ A)
      change ((∑ i ∈ A, ((x i ^ r).val : ZMod L)).val : ZMod p) = _
      rw [← Nat.cast_sum, ZMod.val_natCast_of_lt small, Nat.cast_sum]
      simp only [ZMod.natCast_zmod_val]
    rw [← recover S, ← recover T, he]
  exact Subset.antisymm (subset_of_moments x hx S T hs ht moments)
    (subset_of_moments x hx T S ht hs fun r hr => (moments r hr).symm)

/-- The finite decoder can enumerate all subsets of size at most k. -/
private def decode (n p L k : ℕ) (z : Fin (2*k) → ZMod L) : Finset (Fin n) := by
  classical
  exact if h : ∃ A : Finset (Fin n), A.card ≤ k ∧ code p L k A = z then h.choose else ∅

private theorem decode_code {n p L k : ℕ} [Fact p.Prime] (hp : n < p) (hL : n * p < L)
    (A : Finset (Fin n)) (ha : A.card ≤ k) : decode n p L k (code p L k A) = A := by
  have h : ∃ S : Finset (Fin n), S.card ≤ k ∧ code p L k S = code p L k A := ⟨A, ha, rfl⟩
  unfold decode
  rw [dite_eq_left h]
  exact code_inj hp hL _ _ h.choose_spec.1 ha h.choose_spec.2

/-! Finite-state implementation. A smaller regular state can be embedded in the
allotted bits, but the catalytic state needs a bijection including the unused
bits, since even those bits must be preserved for every starting tape. -/

private abbrev Bits (b : ℕ) := Fin (2 ^ b)

private def play {n p : ℕ} {R C : Type}
    (step : Fin p → R × C → Fin n → R × C) (close : Fin p → R × C → R × C)
    (σ : List (Fin n)) (s : R × C) : R × C :=
  (List.finRange p).foldl (fun t j => close j (σ.foldl (step j) t)) s

private theorem implement {n m k rb cb p used : ℕ} {R C : Type} [Fintype R] [Fintype C]
    (hr : Fintype.card R ≤ 2 ^ rb) (hc : Fintype.card C = 2 ^ used) (hu : used ≤ cb)
    (r₀ : R) (step : Fin p → R × C → Fin n → R × C) (close : Fin p → R × C → R × C)
    (out : R → Finset (Fin n))
    (ok : ∀ (σ : List (Fin n)) (c : C), σ.length = m →
      (play step close σ (r₀, c)).2 = c ∧ out (play step close σ (r₀, c)).1 = heavyHitters σ k) :
    ∃ A : Alg n rb cb p, ∀ (σ : List (Fin n)) (c₀ : Bits cb), σ.length = m →
      (A.runAll σ c₀).2 = c₀ ∧ A.output (A.runAll σ c₀).1 = heavyHitters σ k := by
  classical
  let _ : Nonempty R := ⟨r₀⟩
  obtain ⟨e⟩ : Nonempty (R ↪ Bits rb) := Function.Embedding.nonempty_of_card_le (by
    simpa [Bits] using hr)
  let d := Function.invFun e
  have de : Function.LeftInverse d e := Function.leftInverse_invFun e.injective
  let P := Bits (cb - used)
  let b : C × P ≃ Bits cb := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, hc, Fintype.card_fin, Fintype.card_fin, ← pow_add,
      Nat.add_sub_of_le hu])
  let pack (a : P) (s : R × C) : Bits rb × Bits cb := (e s.1, b (s.2, a))
  let liftOp (f : R × C → R × C) (r : Bits rb) (c : Bits cb) :=
    pack (b.symm c).2 (f (d r, (b.symm c).1))
  let A : Alg n rb cb p := {
    initReg := e r₀
    step := fun j r c x => liftOp (fun s => step j s x) r c
    betweenPass := fun j => liftOp (close j)
    output := fun r => out (d r) }
  have lift_eq (f : R × C → R × C) (a : P) (s : R × C) :
      liftOp f (pack a s).1 (pack a s).2 = pack a (f s) := by
    simp only [liftOp, pack, Equiv.symm_apply_apply, de _, Prod.mk.eta]
  have pass (a : P) (j : Fin p) (s : R × C) (xs : List (Fin n)) :
      A.runPass j (pack a s) xs = pack a (xs.foldl (step j) s) := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      rw [Alg.runPass, List.foldl_cons]
      change A.runPass j (liftOp (fun t => step j t x) (pack a s).1 (pack a s).2) xs = _
      exact (congrArg (fun y => A.runPass j y xs)
        (lift_eq (fun t => step j t x) a s)).trans (ih (step j s x))
  refine ⟨A, ?_⟩
  intro σ c₀ hm
  obtain ⟨⟨c, a⟩, rfl⟩ := b.surjective c₀
  have run : A.runAll σ (b (c,a)) = pack a (play step close σ (r₀,c)) := by
    refine List.foldl_hom (pack a) (init := (r₀, c)) (l := List.finRange p)
      (g₁ := fun t j => close j (σ.foldl (step j) t))
      (g₂ := fun t j => A.betweenPass j (A.runPass j t σ).1 (A.runPass j t σ).2) ?_
    intro s j
    rw [pass a j s σ]
    exact lift_eq (close j) a _
  rw [run]
  obtain ⟨hc₀, ho⟩ := ok σ c hm
  change b ((play step close σ (r₀,c)).2, a) = _ ∧ out (d (e _)) = _
  rw [hc₀, de]
  exact ⟨rfl, ho⟩

/-! Circular rows. A left sweep and a right sweep cancel even though the
stream order is the same for both sweeps. -/

private abbrev Rows (n m L : ℕ) := Fin n → ZMod (m + 1) → ZMod L
private abbrev Clean (k L : ℕ) := ZMod L × (Fin (2*k) → ZMod L)
private abbrev Mem (n m k L : ℕ) := Clean k L × Rows n m L

variable {n m k L : ℕ}

private def rotate (d : ZMod (m+1)) (σ : List (Fin n)) (t : Rows n m L) : Rows n m L :=
  fun i y => t i (y + d * (freq σ i : ZMod (m+1)))

private theorem undo (σ : List (Fin n)) (t : Rows n m L) :
    rotate (-1) σ (rotate 1 σ t) = t := by
  funext i y
  simp [rotate]

private def bump (d : ZMod (m+1)) (s : Mem n m k L) (a : Fin n) : Mem n m k L :=
  (s.1, fun i y => if a = i then s.2 i (y + d) else s.2 i y)

private theorem sweep (d : ZMod (m+1)) (s : Mem n m k L) (σ : List (Fin n)) :
    σ.foldl (bump d) s = (s.1, rotate d σ s.2) := by
  induction σ generalizing s with
  | nil =>
    refine Prod.ext rfl ?_
    funext i y
    simp [rotate, freq]
  | cons a σ ih =>
    rw [List.foldl_cons, ih]
    refine Prod.ext rfl ?_
    funext i y
    by_cases h : a = i
    · simp [rotate, bump, freq, h, mul_add, add_assoc]
    · simp [rotate, bump, freq, h]

private def ticks (j : Fin 8) : Mem n m k L → Fin n → Mem n m k L :=
  bump (if j.val % 2 = 0 then 1 else -1)

private def squares (n m L : ℕ) : Rows n m L := fun _ j => ↑(j.val ^ 2)

private def flags (n m L k a : ℕ) : Rows n m L :=
  fun _ j => if a ≤ k * j.val ^ 2 then 1 else 0

private def total (t : Rows n m L) : ZMod L := ∑ i, t i 0

private def observe (p k : ℕ) (t : Rows n m L) : Fin (2*k) → ZMod L :=
  fun j => ∑ i, t i 0 * weight p L i j.val

private theorem total_diff (σ : List (Fin n)) (hm : σ.length = m) (t : Rows n m L) :
    total (rotate 1 σ (t + squares n m L)) - total (rotate 1 σ t) = (secondMoment σ : ZMod L) := by
  unfold total secondMoment
  rw [← sum_sub_distrib, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : freq σ i < m + 1 := Nat.lt_succ_of_le (hm ▸ List.count_le_length)
  simp [rotate, squares, ZMod.val_natCast_of_lt h]

private theorem observe_diff (p k : ℕ) (σ : List (Fin n)) (hm : σ.length = m) (t : Rows n m L) :
    observe p k (rotate 1 σ (t + flags n m L k (secondMoment σ))) - observe p k (rotate 1 σ t) =
      code p L k (heavyHitters σ k) := by
  funext j
  simp only [observe, Pi.sub_apply, code, heavyHitters, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : freq σ i < m + 1 := Nat.lt_succ_of_le (hm ▸ List.count_le_length)
  rw [← sub_mul]
  simp [rotate, flags, ZMod.val_natCast_of_lt h, ite_mul]

/-! The first four passes recover the second moment. The last four use it
as a fixed threshold, leaving it unchanged until the flags have been removed. -/

private def finish (p : ℕ) (j : Fin 8) (s : Mem n m k L) : Mem n m k L :=
  let ((a, z), t) := s
  match j.val with
  | 0 => ((total t, z), t)
  | 1 => ((a, z), t + squares n m L)
  | 2 => ((total t - a, z), t)
  | 3 => ((a, z), t - squares n m L)
  | 4 => ((a, observe p k t), t)
  | 5 => ((a, z), t + flags n m L k a.val)
  | 6 => ((a, observe p k t - z), t)
  | _ => ((a, z), t - flags n m L k a.val)

private def turn (p : ℕ) (σ : List (Fin n)) (j : Fin 8) (s : Mem n m k L) : Mem n m k L :=
  finish p j (σ.foldl (ticks j) s)

private theorem first (p : ℕ) (σ : List (Fin n)) (hm : σ.length = m)
    (t : Rows n m L) (z : Fin (2*k) → ZMod L) :
    turn p σ 3 (turn p σ 2 (turn p σ 1 (turn p σ 0 ((0,z),t)))) =
      (((secondMoment σ : ZMod L),z),t) := by
  have pair : turn p σ 1 (turn p σ 0 ((0,z),t)) =
      ((total (rotate 1 σ t),z), t + squares n m L) := by
    simp only [turn, ticks, sweep]
    change ((total (rotate 1 σ t),z), rotate (-1) σ (rotate 1 σ t) + squares n m L) = _
    rw [undo]
  rw [pair]
  simp only [turn, ticks, sweep]
  let u := t + squares n m L
  change ((total (rotate 1 σ u) - total (rotate 1 σ t),z),
    rotate (-1) σ (rotate 1 σ u) - squares n m L) = _
  unfold u
  rw [undo, add_sub_cancel_right, total_diff σ hm]

private theorem second (p : ℕ) (σ : List (Fin n)) (hm : σ.length = m)
    (t : Rows n m L) (a : ZMod L) (ha : a.val = secondMoment σ) :
    turn p σ 7 (turn p σ 6 (turn p σ 5 (turn p σ 4 ((a,0),t)))) =
      ((a, code p L k (heavyHitters σ k)),t) := by
  have pair : turn p σ 5 (turn p σ 4 ((a,0),t)) =
      ((a, observe p k (rotate 1 σ t)), t + flags n m L k a.val) := by
    simp only [turn, ticks, sweep]
    change ((a, observe p k (rotate 1 σ t)),
      rotate (-1) σ (rotate 1 σ t) + flags n m L k a.val) = _
    rw [undo]
  rw [pair]
  simp only [turn, ticks, sweep]
  let u := t + flags n m L k a.val
  change ((a, observe p k (rotate 1 σ u) - observe p k (rotate 1 σ t)),
    rotate (-1) σ (rotate 1 σ u) - flags n m L k a.val) = _
  unfold u
  rw [undo, add_sub_cancel_right, ha, observe_diff p k σ hm]

private theorem eight (p : ℕ) (σ : List (Fin n)) (hm : σ.length = m) (t : Rows n m L)
    (hl : secondMoment σ < L) :
    play ticks (finish p) σ ((0,0),t) =
      (((secondMoment σ : ZMod L),code p L k (heavyHitters σ k)), t) := by
  unfold play
  rw [show List.finRange 8 = [0,1,2,3,4,5,6,7] by decide]
  change turn p σ 7 (turn p σ 6 (turn p σ 5 (turn p σ 4
    (turn p σ 3 (turn p σ 2 (turn p σ 1 (turn p σ 0 ((0,0),t)))))))) = _
  rw [first p σ hm, second p σ hm t _ (ZMod.val_natCast_of_lt hl)]

private theorem moment_bound (σ : List (Fin n)) (hm : σ.length = m) :
    secondMoment σ ≤ n * m ^ 2 := by
  calc
    _ ≤ ∑ _i : Fin n, m ^ 2 := sum_le_sum fun i _ =>
      Nat.pow_le_pow_left (show freq σ i ≤ m from hm ▸ List.count_le_length) 2
    _ = _ := by simp

private theorem few (σ : List (Fin n)) (k : ℕ) (hm : 1 ≤ σ.length) :
    (heavyHitters σ k).card ≤ k := by
  have pos : 0 < secondMoment σ := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil σ (by intro h; simp [h] at hm)
    exact sum_pos' (fun i _ => Nat.zero_le _) ⟨x, mem_univ x,
      Nat.pow_pos (List.count_pos_iff.mpr hx)⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  let S := heavyHitters σ k
  calc
    _ = ∑ _i ∈ S, secondMoment σ := by simp [S]
    _ ≤ ∑ i ∈ S, k * freq σ i ^ 2 := sum_le_sum fun i hi => (mem_filter.mp hi).2
    _ ≤ ∑ i : Fin n, k * freq σ i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)
    _ = k * secondMoment σ := (mul_sum _ _ _).symm

/-! Accounting for the two kinds of memory and excluding wraparound of the
clean results. The dirty readings themselves need not be small. -/

private theorem solve : Goal := by
  refine ⟨8, 9, 4, by decide, ?_⟩
  intro n m k hn hm hk
  obtain ⟨p, prime, hp, hp'⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  let _ : Fact p.Prime := ⟨prime⟩
  let b := (n + m).log2 + 1
  let L := 2 ^ (3 * b)
  let _ : NeZero L := ⟨ne_of_gt (Nat.pow_pos (by decide : 0 < 2))⟩
  have hb : b ≤ n + m := (Nat.log2_lt (by omega : n + m ≠ 0)).mpr Nat.lt_two_pow_self
  have cube : (n + m) ^ 3 < L := by
    unfold L
    rw [pow_mul']
    exact Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)
  have labels : n * p < L := by
    apply lt_of_le_of_lt _ cube
    calc
      n * p ≤ (n+m) * (2 * (n+m)) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (n+m) * ((n+m) * (n+m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  have freqBound : n * m ^ 2 < L := by
    apply lt_of_le_of_lt _ cube
    calc
      n * m ^ 2 ≤ (n+m) * (n+m) ^ 2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by ring
  have cleanBits : Fintype.card (Clean k L) ≤ 2 ^ (9 * k * b) := by
    simp only [Clean, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    unfold L
    rw [← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.mul_le_mul_right b hk]
  have rowBits : Fintype.card (Rows n m L) = 2 ^ (3 * b * (m+1) * n) := by
    simp only [Rows, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    unfold L
    rw [← pow_mul, ← pow_mul, Nat.mul_assoc (3 * b)]
  have room : 3 * b * (m+1) * n ≤ (n+m+1)^4 := by
    have h : 3 * b ≤ (n+m+1) * (n+m+1) := Nat.mul_le_mul (by omega) (by omega)
    calc
      _ ≤ (n+m+1) * (n+m+1) * (n+m+1) * (n+m+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) (by omega)
      _ = _ := by ring
  refine implement cleanBits rowBits room (0,0) ticks (finish p)
    (fun s => decode n p L k s.2) ?_
  intro σ t hσ
  have exactSum := lt_of_le_of_lt (moment_bound σ hσ) freqBound
  rw [eight p σ hσ t exactSum]
  exact ⟨rfl, decode_code hp labels _ (few σ k (by omega))⟩

end
end CyclicHitters

theorem BR.solution : Boundless.Problems.Curated.CatalyticStreamingExactHeavyHitters.Goal :=
  CyclicHitters.solve
