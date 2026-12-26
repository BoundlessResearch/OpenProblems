import Boundless.Problems.Curated.DeterministicStreamingLisAnyOrder
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Deterministic LIS approximation in any fixed order

A baseline assigns a single offset to each label. A time block reports just
its two boundary states on a baseline. In most coordinates its report permits
every offset. A greedy lane coloring then yields a long increasing subsequence
using at most one such coordinate per time block. Splicing the corresponding
blocks preserves the final state, without having to preserve a global class
of baselines with equal transcripts.
-/

open Boundless.Problems.Curated.DeterministicStreamingLisAnyOrder
open scoped Classical
open Finset
noncomputable section
namespace Lanes

abbrev Base (J q : ℕ) := Fin J → Fin q
abbrev Report (s : ℕ) := Fin (2^s) × Fin (2^s)

variable {J q s : ℕ}

/-! ## Input vectors in one fiber and their coordinate projections -/

theorem power (a t : ℕ) : (a+t)*a^t ≤ a*(a+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ = ((a+t+1)*a)*a^t := by ring
      _ ≤ ((a+t)*(a+1))*a^t := Nat.mul_le_mul_right _ (by nlinarith)
      _ = ((a+t)*a^t)*(a+1) := by ring
      _ ≤ a*(a+1)^t*(a+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

theorem missingCost {a : ℕ} (h : a < q) : 2*a^q ≤ q^q := by
  by_cases hx : a = 0
  · simp [hx,zero_pow (by omega : q ≠ 0)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hx)
  calc
    _ = (a+a)*a^q := by ring
    _ ≤ (a+q)*a^q := Nat.mul_le_mul_right _ (by omega)
    _ ≤ a*(a+1)^q := power _ _
    _ ≤ _ := Nat.mul_le_mul_left a (Nat.pow_le_pow_left h q)

def values (U : Finset (Base J q)) (j : Fin J) := U.image fun y => y j

def missing (U : Finset (Base J q)) := univ.filter fun j => values U j ≠ univ

theorem boxBound (U : Finset (Base J q)) :
    2^(missing U).card * U.card^q ≤ (Fintype.card (Base J q))^q := by
  have sub : U ⊆ Fintype.piFinset (values U) := fun y hy =>
    Fintype.mem_piFinset.mpr (fun j => mem_image.mpr ⟨y,hy,rfl⟩)
  have le := card_le_card sub
  rw [Fintype.card_piFinset] at le
  have point (j : Fin J) : (if values U j ≠ univ then 2 else 1) * (values U j).card^q ≤ q^q := by
    split
    next h =>
      have := card_lt_card (ssubset_univ_iff.mpr h)
      rw [card_univ,Fintype.card_fin] at this
      exact missingCost this
    next h => simp [not_not.mp h]
  calc
    _ ≤ 2^(missing U).card * (∏ j, (values U j).card)^q :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le q)
    _ = ∏ j, (if values U j ≠ univ then 2 else 1) * (values U j).card^q := by
      rw [prod_mul_distrib,prod_pow,← prod_filter (fun j => values U j ≠ univ) (fun _ => 2),
        prod_const]; rfl
    _ ≤ ∏ _j : Fin J, q^q := prod_le_prod fun j _ => point j
    _ = _ := by simp [Base, ← pow_mul, Nat.mul_comm]

def limit (q s : ℕ) := (2*s+3)*q

theorem smallBox (U : Finset (Base J q)) (pos : 0 < q) (h : limit q s ≤ (missing U).card) :
    8 * Fintype.card (Report s) * U.card ≤ Fintype.card (Base J q) := by
  have size : 8 * Fintype.card (Report s) = 2^(2*s+3) := by
    simp only [Report,Fintype.card_prod,Fintype.card_fin]
    rw [two_mul,pow_add,pow_add]; ring
  have p : (8 * Fintype.card (Report s) * U.card)^q ≤ (Fintype.card (Base J q))^q := by
    rw [size,mul_pow,← pow_mul]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)).trans (boxBound U)
  exact le_of_not_gt fun z => (not_lt_of_ge p) (Nat.pow_lt_pow_left z pos.ne')

def fiber (t : Base J q → Report s) (b : Report s) := univ.filter fun y => t y = b

def bad (t : Base J q → Report s) (y : Base J q) := missing (fiber t (t y))

theorem realize {t : Base J q → Report s} {y : Base J q} {j : Fin J} (h : j ∉ bad t y)
    (v : Fin q) : ∃ z, t z = t y ∧ z j = v := by
  have e : values (fiber t (t y)) j = univ := by
    by_contra ne
    exact h (mem_filter.mpr ⟨mem_univ _,ne⟩)
  have w : v ∈ values (fiber t (t y)) j := e.symm ▸ mem_univ _
  obtain ⟨z,hz,eq⟩ := mem_image.mp w
  exact ⟨z,(mem_filter.mp hz).2,eq⟩

-- A row has at most m relevant labels. Large fibers miss few coordinates;
-- the small fibers together have small mass.
theorem loss (t : Base J q → Report s) (hq : 0 < q) {m : ℕ} (hm : m = 8 * limit q s) :
    4 * (∑ y, min m (bad t y).card) ≤ m * Fintype.card (Base J q) := by
  let K := Fintype.card (Report s)
  let N := Fintype.card (Base J q)
  let d := limit q s
  let z := fun y => min m (bad t y).card
  have each (b : Report s) :
      K * (∑ y ∈ fiber t b, z y) ≤ K * (fiber t b).card * d + d * N := by
    let U := fiber t b
    by_cases h : d ≤ (missing U).card
    · have hsmall := smallBox U hq h
      have hsum : (∑ y ∈ U, z y) ≤ U.card * m :=
        sum_le_card_nsmul U z m fun _ _ => min_le_left _ _
      calc
        _ ≤ K * (U.card*m) := Nat.mul_le_mul_left _ hsum
        _ = d * (8*K*U.card) := by rw [hm]; unfold d; ring
        _ ≤ d * N := Nat.mul_le_mul_left _ hsmall
        _ ≤ _ := Nat.le_add_left _ _
    · have hsum : (∑ y ∈ U, z y) ≤ U.card * d := by
        apply sum_le_card_nsmul
        intro y hy
        have e : t y = b := (mem_filter.mp hy).2
        unfold z bad
        rw [e]; exact (min_le_right ..).trans (le_of_not_ge h)
      exact (Nat.mul_le_mul_left K hsum).trans (by rw [← mul_assoc]; exact Nat.le_add_right ..)
  have big := sum_le_sum (s:=univ) (fun b _ => each b)
  have hsum : (∑ b, ∑ y ∈ fiber t b, z y) = ∑ y, z y :=
    sum_fiberwise_of_maps_to (g:=t) (fun _ _ => mem_univ _) z
  have hcard : (∑ b, (fiber t b).card) = N := by
    unfold fiber N
    rw [sum_card_fiberwise_eq_card_filter]; simp
  rw [← mul_sum,hsum,sum_add_distrib,← sum_mul,← mul_sum,hcard,sum_const,card_univ] at big
  have kp : 0 < K := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ kp
  calc
    _ = 4 * (K * ∑ y, z y) := by rw [mul_left_comm]
    _ ≤ 4 * (K*N*d + K*(d*N)) := Nat.mul_le_mul_left _ big
    _ = _ := by rw [hm]; unfold d N; ring

end Lanes

namespace Lanes

/-! ## Simultaneous coloring in time order and in position order -/

variable {n m q : ℕ}
abbrev OrderN (n : ℕ) := Equiv.Perm (Fin n)

def layer (m : ℕ) (i : Fin n) := i.val / m
def row (π : OrderN n) (m : ℕ) (i : Fin n) := (π.symm i).val / m

theorem width {π : Fin n → Fin n} (inj : Function.Injective π) (pos : 0 < m)
    (t : ℕ) : (univ.filter fun i => (π i).val / m = t).card ≤ m := by
  refine le_trans ?_ (card_range m).le
  apply card_le_card_of_injOn (fun i => (π i).val % m)
  · exact fun i _ => mem_range.mpr (Nat.mod_lt _ pos)
  · intro i hi j hj e
    have u := (mem_filter.mp hi).2
    have v := (mem_filter.mp hj).2
    apply inj; apply Fin.ext
    have h := Nat.div_add_mod (π i).val m; have h' := Nat.div_add_mod (π j).val m
    dsimp only at e
    rw [u,e] at h; rw [v] at h'; exact h.symm.trans h'

theorem rowWidth (π : OrderN n) (pos : 0 < m) (t : ℕ) :
    (univ.filter fun i => row π m i = t).card ≤ m := width π.symm.injective pos t

theorem layerWidth (n : ℕ) (pos : 0 < m) (t : ℕ) :
    (univ.filter fun i : Fin n => layer m i = t).card ≤ m :=
  width (π:=id) Function.injective_id pos t

-- Two lanes conflict if in one layer, or if either their colors or their
-- shifted labels coincide in one time row.
def Compatible (π : OrderN n) (m q : ℕ) (i j : Fin n) (u v : ℕ) : Prop :=
  (row π m i = row π m j → u ≠ v ∧ u + layer m i/q ≠ v + layer m j/q) ∧
  (layer m i = layer m j → u ≠ v)

theorem Compatible.symm {π : OrderN n} {i j : Fin n} {u v : ℕ} (h : Compatible π m q i j u v) :
    Compatible π m q j i v u :=
  ⟨fun e => ⟨Ne.symm (h.1 e.symm).1, Ne.symm (h.1 e.symm).2⟩,fun e => Ne.symm (h.2 e.symm)⟩

theorem spare (π : OrderN n) (pos : 0 < m) (q : ℕ) (i : Fin n) (f : Fin n → ℕ) :
    ∃ u < 4*m, ∀ j, Compatible π m q i j u (f j) := by
  let R := univ.filter fun j => row π m j = row π m i
  let B := univ.filter fun j : Fin n => layer m j = layer m i
  let bump := fun j => f j + layer m j/q - layer m i/q
  let ban := R.image f ∪ B.image f ∪ R.image bump
  have r : R.card ≤ m := rowWidth π pos _
  have b : B.card ≤ m := layerWidth n pos _
  have few : ban.card ≤ m+m+m :=
    (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans r) (card_image_le.trans b))) (card_image_le.trans r))
  have gap : ¬ range (4*m) ⊆ ban := by
    intro sub; have := card_le_card sub; rw [card_range] at this; omega
  obtain ⟨u,hu,fresh⟩ := not_subset.mp gap
  refine ⟨u,mem_range.mp hu,fun j => ⟨?_,?_⟩⟩
  · intro e
    have h : j ∈ R := mem_filter.mpr ⟨mem_univ _, e.symm⟩
    constructor
    · exact fun eq => fresh (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨j,h,eq.symm⟩)))
    · intro eq
      have eb : bump j = u := by unfold bump; omega
      exact fresh (mem_union_right _ (mem_image.mpr ⟨j,h,eb⟩))
  · intro e eq
    have h : j ∈ B := mem_filter.mpr ⟨mem_univ _,e.symm⟩
    exact fresh (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j,h,eq.symm⟩)))

theorem partialColor (π : OrderN n) (pos : 0 < m) (q : ℕ) (T : Finset (Fin n)) :
    ∃ f : Fin n → ℕ, (∀ i ∈ T, f i < 4*m) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Compatible π m q i j (f i) (f j) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert i T _ ih =>
    obtain ⟨f,hf,ok⟩ := ih
    obtain ⟨u,hu,good⟩ := spare π pos q i f
    refine ⟨fun j => if j = i then u else f j, ?_, ?_⟩
    · intro j hj
      dsimp only
      split
      · exact hu
      next h => exact hf j ((mem_insert.mp hj).resolve_left h)
    · intro a ha b hb h
      by_cases e : a = i
      · subst a; simp only [Ne.symm h,↓reduceIte]; exact good b
      by_cases d : b = i
      · subst b; simp only [e,↓reduceIte]; exact (good a).symm
      simp only [e,d,↓reduceIte]
      exact ok a ((mem_insert.mp ha).resolve_left e) b ((mem_insert.mp hb).resolve_left d) h

structure Layout (π : OrderN n) (m q : ℕ) where
  color : Fin n → ℕ
  short : ∀ i, color i < 4*m
  proper : ∀ i j, i ≠ j → Compatible π m q i j (color i) (color j)

def layout (π : OrderN n) (hm : 0 < m) (q : ℕ) : Layout π m q :=
  let w := partialColor π hm q univ
  ⟨w.choose,fun i => w.choose_spec.1 i (mem_univ _),
    fun i j => w.choose_spec.2 i (mem_univ _) j (mem_univ _)⟩

def labels (n m q : ℕ) := 4*m+n/m/q

variable {π : OrderN n}

def key (D : Layout π m q) (i : Fin n) : Fin (labels n m q) :=
  ⟨D.color i + layer m i/q, Nat.add_lt_add_of_lt_of_le (D.short i)
    (Nat.div_le_div_right (Nat.div_le_div_right i.isLt.le))⟩

theorem key_ne (D : Layout π m q) {i j : Fin n} (h : i ≠ j) (same : row π m i = row π m j) :
    key D i ≠ key D j := fun e => ((D.proper i j h).1 same).2 (congrArg Fin.val e)

theorem lane_ne (D : Layout π m q) {i j : Fin n} (h : D.color i = D.color j)
    (same : row π m i = row π m j) : i = j :=
  by_contra fun e => ((D.proper i j e).1 same).1 h

theorem lane_lt (D : Layout π m q) {i j : Fin n} (h : D.color i = D.color j) (lt : i < j) :
    layer m i < layer m j :=
  lt_of_le_of_ne (Nat.div_le_div_right (Fin.le_iff_val_le_val.mp lt.le))
    (fun e => (D.proper i j lt.ne).2 e h)

end Lanes

namespace Lanes

/-! ## Many flexible positions for one common baseline -/

variable {n m q s : ℕ} {π : OrderN n}
abbrev Seeds (n m q : ℕ) := Base (labels n m q) q

def failed (D : Layout π m q) (t : ℕ → Seeds n m q → Report s) (y : Seeds n m q) :=
  univ.filter fun i => key D i ∈ bad (t (row π m i)) y

theorem byRow (D : Layout π m q) (t : ℕ → Seeds n m q → Report s) (y : Seeds n m q)
    (hm : 0 < m) :
    (failed D t y).card ≤ ∑ a ∈ range (n/m+1), min m (bad (t a) y).card := by
  have into : Set.MapsTo (row π m) (failed D t y) (range (n/m+1)) :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (π.symm i).isLt.le))
  rw [card_eq_sum_card_fiberwise into]
  refine sum_le_sum fun a _ => le_min ?_ ?_
  · exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (rowWidth π hm a)
  · apply card_le_card_of_injOn (key D)
    · intro i hi
      obtain ⟨f,e⟩ := mem_filter.mp hi
      exact e ▸ (mem_filter.mp f).2
    · intro i hi j hj eq
      exact by_contra fun ne => key_ne D ne ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) eq

theorem baseline (D : Layout π m q) (t : ℕ → Seeds n m q → Report s)
    (hq : 0 < q) (hm : m = 8*limit q s) (pos : 0 < m) (le : m ≤ n) :
    ∃ y, 2 * (failed D t y).card ≤ n := by
  let N := Fintype.card (Seeds n m q)
  have size : (n/m+1)*m ≤ 2*n := by
    rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self n m; omega
  have total : 4 * (∑ y, (failed D t y).card) ≤ 2*n*N := by
    calc
      _ ≤ 4 * ∑ y, ∑ a ∈ range (n/m+1), min m (bad (t a) y).card :=
        Nat.mul_le_mul_left _ (sum_le_sum fun y _ => byRow D t y pos)
      _ = ∑ a ∈ range (n/m+1), 4 * ∑ y, min m (bad (t a) y).card := by rw [sum_comm,mul_sum]
      _ ≤ ∑ _a ∈ range (n/m+1), m*N := sum_le_sum fun a _ => loss (t a) hq hm
      _ = (n/m+1)*m*N := by rw [sum_const,card_range,mul_assoc]; rfl
      _ ≤ _ := Nat.mul_le_mul_right _ size
  have avg : (∑ y, 2 * (failed D t y).card) ≤ ∑ _y : Seeds n m q, n := by
    rw [← mul_sum,sum_const,card_univ]
    change _ ≤ N*n
    rw [mul_comm N]
    rw [mul_assoc 2 n] at total; omega
  have ne : (univ : Finset (Seeds n m q)).Nonempty := ⟨fun _ => ⟨0,hq⟩,mem_univ _⟩
  obtain ⟨y,_,h⟩ := exists_le_of_sum_le ne avg
  exact ⟨y,h⟩

theorem largeLane (D : Layout π m q) (t : ℕ → Seeds n m q → Report s)
    (y : Seeds n m q) (pos : 0 < m) (few : 2 * (failed D t y).card ≤ n) :
    ∃ (U : Finset (Fin n)) (u : ℕ), n ≤ 8*m*U.card ∧
      (∀ i ∈ U, D.color i = u) ∧ (∀ i ∈ U, key D i ∉ bad (t (row π m i)) y) := by
  let P := univ.filter fun i => key D i ∉ bad (t (row π m i)) y
  have many : n ≤ 2*P.card := by
    have eq : (failed D t y).card + P.card = n := by
      unfold failed P
      rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
    omega
  let part := fun u => P.filter fun i => D.color i = u
  have ne : (range (4*m)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨u,_,top⟩ := exists_max_image _ (fun a => (part a).card) ne
  have bound : P.card ≤ (4*m)*(part u).card := by
    have sub : Set.MapsTo D.color P (range (4*m)) := fun i _ => mem_range.mpr (D.short i)
    rw [card_eq_sum_card_fiberwise sub]
    exact (sum_le_card_nsmul _ (fun a => (part a).card) _ top).trans (by rw [card_range]; exact le_rfl)
  refine ⟨part u,u,?_,fun _ hi => (mem_filter.mp hi).2,fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2⟩
  rw [show 8*m*(part u).card = 2*(4*m*(part u).card) by ring]
  exact many.trans (Nat.mul_le_mul_left _ bound)

-- Only one requested coordinate per time row. All alternative baselines
-- retained by this choice have exactly the original boundary-state pair.
theorem chooseRows (D : Layout π m q) (t : ℕ → Seeds n m q → Report s)
    (hq : 0 < q) (hm : m = 8*limit q s) (pos : 0 < m) (le : m ≤ n) :
    ∃ (y : Seeds n m q) (z : ℕ → Seeds n m q) (U : Finset (Fin n)) (u : ℕ),
      (∀ a, t a (z a) = t a y) ∧ n ≤ 8*m*U.card ∧ (∀ i ∈ U, D.color i = u) ∧
      ∀ i ∈ U, (z (row π m i) (key D i)).val = layer m i % q := by
  obtain ⟨y,hy⟩ := baseline D t hq hm pos le
  obtain ⟨U,u,big,col,flex⟩ := largeLane D t y pos hy
  have localChoice : ∀ a, ∃ w, t a w = t a y ∧ ∀ i ∈ U, row π m i = a →
      (w (key D i)).val = layer m i % q := by
    intro a
    by_cases h : ∃ i ∈ U, row π m i = a
    · obtain ⟨i,hi,rfl⟩ := h
      obtain ⟨w,eq,e⟩ := realize (flex i hi) ⟨layer m i % q,Nat.mod_lt _ hq⟩
      refine ⟨w,eq,?_⟩
      intro j hj same
      have := lane_ne D ((col j hj).trans (col i hi).symm) same
      subst j; rw [e]
    · exact ⟨y,rfl,fun i hi e => (h ⟨i,hi,e⟩).elim⟩
  choose z hz using localChoice
  exact ⟨y,z,U,u,fun a => (hz a).1,big,col,fun i hi => (hz _).2 i hi rfl⟩

end Lanes

namespace Lanes

/-! ## Splice whole time rows, including a possibly shorter final row -/

variable {n s m q : ℕ} {π : OrderN n}

def prefixState (A : StreamAlg n s) (π : OrderN n) (x : Fin n → ℕ) (k : ℕ) :=
  ((List.finRange n).take k).foldl (fun st i => A.step st (π i) (x (π i))) A.init

theorem prefix_full (A : StreamAlg n s) (π : OrderN n) (x : Fin n → ℕ) {k : ℕ} (h : n ≤ k) :
    prefixState A π x k = A.run π x := by
  unfold prefixState StreamAlg.run
  rw [List.take_of_length_le (by simpa using h)]

theorem prefix_step (A : StreamAlg n s) (π : OrderN n) (x : Fin n → ℕ) {k : ℕ} (h : k < n) :
    prefixState A π x (k+1) = A.step (prefixState A π x k) (π ⟨k,h⟩) (x (π ⟨k,h⟩)) := by
  have l : k < (List.finRange n).length := by simpa using h
  unfold prefixState
  rw [List.take_succ_eq_append_getElem l,List.foldl_append,List.getElem_finRange]
  rfl

def sample (q : ℕ) {J : ℕ} (y : Base J q) (j : Fin J) : ℕ := q*j.val + (y j).val

def low (D : Layout π m q) (y : Seeds n m q) (i : Fin n) := sample q y (key D i)

def high (D : Layout π m q) (z : ℕ → Seeds n m q) (i : Fin n) := low D (z (row π m i)) i

theorem sample_lt {J : ℕ} (y : Base J q) (j : Fin J) : sample q y j < J*q := by
  calc
    _ < q*j.val + q := Nat.add_lt_add_left (y j).isLt _
    _ = (j.val+1)*q := by ring
    _ ≤ J*q := Nat.mul_le_mul_right _ j.isLt

theorem laneValue (D : Layout π m q) (z : ℕ → Seeds n m q) {i : Fin n}
    (h : (z (row π m i) (key D i)).val = layer m i % q) :
    high D z i = q * D.color i + layer m i := by
  unfold high low sample
  rw [h]
  change q * (D.color i + layer m i/q) + _ = _
  rw [Nat.mul_add,Nat.add_assoc,Nat.div_add_mod]

end Lanes

namespace Lanes

/-! ## Strict subsequences in the supplied list formulation -/

variable {n s m q : ℕ} {π : OrderN n}

def Up (x : Fin n → ℕ) (i j : Fin n) : Prop := i.val < j.val ∧ x i < x j

theorem inc_iff (x : Fin n → ℕ) (l : List (Fin n)) : IsIncSubseq x l ↔ l.Pairwise (Up x) := by
  induction l with
  | nil => simp [IsIncSubseq]
  | cons a l ih =>
    cases l with
    | nil => simp [IsIncSubseq]
    | cons b l =>
      rw [IsIncSubseq, ih,List.pairwise_cons (a:=a)]
      constructor
      · rintro ⟨u,v,h⟩
        refine ⟨?_,h⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · exact ⟨u,v⟩
        · have r := (List.pairwise_cons.mp h).1 i hi
          exact ⟨u.trans r.1,v.trans r.2⟩
      · rintro ⟨r,h⟩; have p := r b (by simp); exact ⟨p.1,p.2,h⟩

theorem hasLis (x : Fin n → ℕ) : ∃ l, IsLisLength x l := by
  let F := fun k => ∃ a, IsIncSubseq x a ∧ a.length = k
  have h : F 0 := ⟨[],by simp [IsIncSubseq]⟩
  refine ⟨Nat.findGreatest F n, Nat.findGreatest_spec (Nat.zero_le n) h, ?_⟩
  intro a ha
  have up := (inc_iff x a).mp ha
  have nd : a.Nodup := up.imp (S:=fun i j => i ≠ j)
    (fun g e => (ne_of_lt g.1) (congrArg Fin.val e))
  have b := nd.length_le_of_subset (l₂:=List.finRange n) (fun i _ => List.mem_finRange i)
  rw [List.length_finRange] at b
  exact Nat.le_findGreatest b ⟨a,ha,rfl⟩

theorem lowCap (D : Layout π m q) (y : Seeds n m q) {l : ℕ} (h : IsLisLength (low D y) l) :
    l ≤ labels n m q := by
  obtain ⟨⟨a,u,rfl⟩,_⟩ := h
  have up := (inc_iff _ _).mp u
  have nd : (a.map (key D)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply up.imp (R:=Up (low D y))
    intro i j e eq
    have v := e.2
    unfold low at v
    rw [eq] at v; exact (lt_irrefl _ v).elim
  have b := nd.length_le_of_subset (l₂:=List.finRange (labels n m q)) (fun i _ => List.mem_finRange i)
  rwa [List.length_map, List.length_finRange] at b

theorem highCap (D : Layout π m q) (z : ℕ → Seeds n m q) (U : Finset (Fin n)) (u : ℕ)
    (col : ∀ i ∈ U, D.color i = u) (matchOff : ∀ i ∈ U, (z (row π m i) (key D i)).val = layer m i % q)
    {l : ℕ} (h : IsLisLength (high D z) l) : U.card ≤ l := by
  let a := U.sort (· ≤ ·)
  have inc : a.Pairwise (Up (high D z)) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    have t : a[i] < a[j] := List.pairwise_iff_getElem.mp U.sortedLT_sort.pairwise _ _ hi hj lt
    have u₁ : a[i] ∈ U := (mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have u₂ : a[j] ∈ U := (mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
    have same := (col _ u₁).trans (col _ u₂).symm
    refine ⟨t,?_⟩
    rw [laneValue _ _ (matchOff _ u₁), laneValue _ _ (matchOff _ u₂), same]
    exact Nat.add_lt_add_left (lane_lt D same t) _
  have v := h.2 a ((inc_iff _ _).mpr inc)
  simpa [a] using v

end Lanes

namespace Lanes

/-! ## Compare the two lengths at a common output -/

variable {n m q s c : ℕ}

theorem budget (h : q*m^2 ≤ n) : m * (labels n m q * q) ≤ 5*n := by
  have piece : m * (n/m/q*q) ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.div_mul_le_self (n/m) q)).trans (Nat.mul_div_le n m)
  calc
    _ = 4 * (q*m^2) + m*(n/m/q*q) := by unfold labels; ring
    _ ≤ 4*n + n := Nat.add_le_add (Nat.mul_le_mul_left _ h) piece
    _ = _ := by ring

end Lanes

/-! ## Any number of passes over the same fixed order

Pack all R entrance states into R*s bits, and likewise for exits. When a row
is replaced, the two runs need not even start the current pass in the same
state: agreement at the two boundaries of this row is enough. The final
application takes R = 1. We use only n symbols, out of the 2n permitted. -/

open Lanes
namespace RepeatedOrder

abbrev Memory (s : ℕ) := Fin (2^s)
structure Machine (n s : ℕ) where
  init : Memory s
  step : ℕ → Memory s → Fin n → ℕ → Memory s
  out : Memory s → ℕ

variable {n s m q R c : ℕ}

def one (A : Machine n s) (p : ℕ) (v : Memory s) : StreamAlg n s := ⟨v,A.step p,A.out⟩

def scan (A : Machine n s) (π : OrderN n) (x : Fin n → ℕ) : ℕ → Memory s
  | 0 => A.init
  | p+1 => (one A p (scan A π x p)).run π x

def bundle (R s : ℕ) : (Fin R → Memory s) ≃ Memory (R*s) :=
  Fintype.equivOfCardEq (by simp [Memory, pow_mul, Nat.mul_comm R s])

variable {π : OrderN n}

def pre (A : Machine n s) (π : OrderN n) (x : Fin n → ℕ) (p k : ℕ) :=
  prefixState (one A p (scan A π x p)) π x k

def boundaries (A : Machine n s) (D : Layout π m q) (R a : ℕ) (y : Seeds n m q) : Report (R*s) :=
  (bundle R s (fun p => pre A π (low D y) p (a*m)),
   bundle R s (fun p => pre A π (low D y) p ((a+1)*m)))

theorem cross (A : Machine n s) (π : OrderN n) (p : ℕ) (x y : Fin n → ℕ) (pos : 0 < m) (a : ℕ)
    (start : pre A π x p (a*m) = pre A π y p (a*m))
    (agree : ∀ i, row π m i = a → x i = y i) :
    pre A π x p ((a+1)*m) = pre A π y p ((a+1)*m) := by
  have step : ∀ d ≤ m, pre A π x p (a*m+d) = pre A π y p (a*m+d) := by
    intro d
    induction d with
    | zero => exact fun _ => start
    | succ d ih =>
      intro h
      have old := ih (by omega)
      unfold pre at old ⊢
      by_cases k : a*m+d < n
      · have r : row π m (π ⟨a*m+d,k⟩) = a := by
          unfold row
          rw [Equiv.symm_apply_apply]
          apply le_antisymm
          · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr (by dsimp; rw [Nat.add_mul]; omega))
          · exact (Nat.le_div_iff_mul_le pos).mpr (by dsimp; omega)
        rw [← Nat.add_assoc,prefix_step _ π x k,prefix_step _ π y k,old,agree _ r]
        rfl
      · rw [prefix_full _ π x (by omega),prefix_full _ π y (by omega)] at old ⊢
        exact old
  rw [Nat.add_mul,one_mul]; exact step m le_rfl

theorem splicePasses (A : Machine n s) (D : Layout π m q) (pos : 0 < m)
    (y : Seeds n m q) (z : ℕ → Seeds n m q)
    (agree : ∀ a, boundaries A D R a (z a) = boundaries A D R a y) :
    scan A π (high D z) R = scan A π (low D y) R := by
  have go (p : ℕ) (hp : p ≤ R) : scan A π (high D z) p = scan A π (low D y) p := by
    induction p with
    | zero => rfl
    | succ p ih =>
      have eq := ih (by omega)
      have result (a : ℕ) : pre A π (high D z) p (a*m) = pre A π (low D y) p (a*m) := by
        induction a with
        | zero => simp [pre,prefixState,one,eq]
        | succ a loop =>
          have r := agree a
          unfold boundaries at r
          obtain ⟨first,last⟩ := Prod.mk.inj r
          let pass : Fin R := ⟨p,hp⟩
          have enter := congrFun ((bundle R s).injective first) pass
          have leave := congrFun ((bundle R s).injective last) pass
          refine (cross A π p _ (low D (z a)) pos a (loop.trans enter.symm) ?_).trans leave
          intro i hi; rw [high,hi]
      have endTime := ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (n/m))).le
      have last := result (n/m+1)
      unfold pre at last
      rw [prefix_full _ _ _ endTime, prefix_full _ _ _ endTime] at last
      exact last
  exact go R le_rfl

theorem repeatedBound (A : Machine n s) (π : OrderN n) (R : ℕ) (hc : 1 ≤ c)
    (approx : ∀ (x : Fin n → ℕ) (l : ℕ), (∀ i, x i < n) → IsLisLength x l →
      l ≤ c * A.out (scan A π x R) ∧ A.out (scan A π x R) ≤ c*l) :
    n < (64*c*c) * (8 * ((2*(R*s)+3)*(64*c*c)))^2 := by
  let q := 64*c*c
  let m := 8*limit q (R*s)
  have hq : 0 < q := by unfold q; positivity
  have hm : 5 ≤ m := by
    unfold m limit
    have : 0 < (2*(R*s)+3)*q := by positivity
    omega
  have pos : 0 < m := by omega
  change n < q*m^2
  by_contra! large
  have mn : m ≤ n := by
    have h : m ≤ m^2 := by nlinarith
    exact h.trans ((Nat.le_mul_of_pos_left _ hq).trans large)
  have cap := budget large
  have alpha : labels n m q*q ≤ n := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ hm).trans cap) (by decide : 0 < 5)
  let D := layout π pos q
  obtain ⟨y,z,U,u,h,big,col,off⟩ := chooseRows D (boundaries A D R) hq rfl pos mn
  obtain ⟨a,ha⟩ := hasLis (low D y)
  obtain ⟨b,hb⟩ := hasLis (high D z)
  have up := (approx _ _ (fun i => (sample_lt y (key D i)).trans_le alpha) ha).2
  have down := (approx _ _ (fun i => (sample_lt (z (row π m i)) (key D i)).trans_le alpha) hb).1
  change b ≤ c * A.out (scan A π (high D z) R) at down
  rw [splicePasses A D pos y z h] at down
  have largeB := big.trans (Nat.mul_le_mul_left _ (highCap D z U u col off hb))
  have bnd := down.trans (Nat.mul_le_mul_left _ (up.trans (Nat.mul_le_mul_left _ (lowCap D y ha))))
  have impossible : 8*n ≤ 5*n := by
    calc
      _ ≤ 8 * (8*m*(c*(c*labels n m q))) :=
        Nat.mul_le_mul_left _ (largeB.trans (Nat.mul_le_mul_left _ bnd))
      _ = m*(labels n m q*q) := by unfold q; ring
      _ ≤ _ := cap
  omega

end RepeatedOrder

open Lanes

theorem BR.solution : Boundless.Problems.Curated.DeterministicStreamingLisAnyOrder.Goal := by
  intro c hc ord perm S alg
  let q := 64*c*c
  have hq : 0 < q := by unfold q; positivity
  refine ⟨q*(24*q)^2, q*(40*q)^2, by positivity, ?_⟩
  intro n hn
  have hn' : 1 ≤ n := le_trans (by change 0 < q*(24*q)^2; positivity) hn
  obtain ⟨A,ok⟩ := alg n hn'
  let π : OrderN n := Equiv.ofBijective (ord n) (perm n)
  let m := 8 * limit q (S n)
  let M : RepeatedOrder.Machine n (S n) := ⟨A.init, fun _ => A.step, A.output⟩
  have one := RepeatedOrder.repeatedBound M π 1 hc (fun x l hx hl =>
    ok x l (fun i => (hx i).trans_le (by omega)) hl)
  have h : n < q*m^2 := by simpa only [one_mul, m, limit, q] using one
  have sp : 0 < S n := by
    by_contra! ns
    have e : m = 24*q := by unfold m limit; rw [show S n = 0 by omega]; ring
    rw [e] at h; omega
  have w : m ≤ 40*q*S n := by
    calc
      _ = (8*(2*S n+3))*q := by unfold m limit; ring
      _ ≤ (40*S n)*q := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  exact h.le.trans ((Nat.mul_le_mul_left q (Nat.pow_le_pow_left w 2)).trans (by unfold q; exact le_of_eq (by ring)))
