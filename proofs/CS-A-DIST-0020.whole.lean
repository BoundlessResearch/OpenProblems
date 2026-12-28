import Boundless.Problems.ReserveLean.W19ArchAnonymousIds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Basic

/-
CS-A-DIST-0020, whole track. See Rybicki, Verbitsky and Zhukovskii,
What Can Be Computed in Average Anonymous Networks?, DISC 2026, Section 6.
We use the specified ShortResources output bound on every graph.
The local functions need not be computable, and we never need the message bound.

Proof map:
* sameState and smallCount transfer the output alphabet from smaller graphs.
* Finite chooses a density above the threshold and bounds the star tail.
* Bits sums over the original bit encoding, fixing an arbitrary set of slots.
* Stars counts ordered stars and reduces the refutation to a local cover.
* Cover constructs that cover by padding induced balls with isolated vertices.
-/
namespace AnonymousIdBound
open Reserve.W19.AnonymousIDs

def msgs {n : Nat} (G : Graph n) (x : Fin n) (f : Fin n → Nat) :=
  (((List.finRange n).filter fun y => G x y).map f).mergeSort (fun a b => a ≤ b)

def SameView {n m : Nat} (G : Graph n) (H : Graph m) :
    Nat → Fin n → Fin m → Prop
  | 0, x, y => degree G x = degree H y
  | r+1, x, y =>
    SameView G H r x y ∧
    ∀ f : Fin n → Nat, ∀ g : Fin m → Nat,
      (∀ u v, G x u = true → H y v = true →
        SameView G H r u v → f u = g v) →
      msgs G x f = msgs H y g

theorem sameState {n m : Nat} (P : Protocol) (G : Graph n) (H : Graph m)
    (r : Nat) (x : Fin n) (y : Fin m) (h : SameView G H r x y) :
    state P G r x = state P H r y := by
  induction r generalizing x y with
  | zero =>
    change degree G x = degree H y at h
    simp only [state, h]
  | succ r ih =>
    rw [SameView] at h
    have e := h.2 (fun u => P.broadcast (state P G r u))
      (fun v => P.broadcast (state P H r v))
      (fun u v _ _ huv => congrArg P.broadcast (ih u v huv))
    exact congrArg₂ P.updateState (ih x y h.1) e

def SmallView {n : Nat} (G : Graph n) (r d : Nat) (x : Fin n) : Prop :=
  ∃ b : Nat, b < 2 ^ edgeSlots d ∧
    ∃ y : Fin d, SameView G (graphOfBits d b) r x y

theorem smallCount {n r d C : Nat} {P : Protocol} (G : Graph n)
    (hs : ShortResources P r C) (hd : 2 ≤ d)
    (s : Finset (Fin n)) (hv : ∀ x ∈ s, SmallView G r d x)
    (hu : Function.Injective (fun x => P.decodeIdentifier (state P G r x))) :
    s.card ≤ d ^ C := by
  let f := fun x => P.decodeIdentifier (state P G r x)
  have hsub : s.image f ⊆ Finset.range (d ^ C) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b,hb,y,hy⟩ := hv x hx
    apply Finset.mem_range.mpr
    change P.decodeIdentifier (state P G r x) < d ^ C
    rw [sameState P G (graphOfBits d b) r x y hy]
    exact (hs.2 d hd b hb y).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective s (show Function.Injective f from hu),
    Finset.card_range] at hc
  exact hc

theorem contradictSuccess
    (h : ∀ P : Protocol, ∀ r C : Nat, ShortResources P r C →
      ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ 2 ≤ n ∧
      ∃ p : Rat, 0 ≤ p ∧ p ≤ 1/2 ∧ 2 * harmonic n ≤ (n : Rat) * p ∧
        successProbability P n r p < 1/2) :
    ¬ ShortUnknownDensityIDsProtocolModel := by
  intro target
  obtain ⟨P,r,C,hs,hlim⟩ := target 1 1 (by decide) (by decide)
  obtain ⟨N,hN⟩ := hlim 1
  obtain ⟨n,hn,hn2,p,hp,hp2,hden,hsmall⟩ := h P r C hs N
  have hhigh := hN n hn hn2 p hp hp2 (by norm_num at hden ⊢; exact hden)
  norm_num at hhigh
  linarith

end AnonymousIdBound

namespace AnonymousIdBoundFinite
open Reserve.W19.AnonymousIDs

theorem harmonicBlock (m k : ℕ) (hm : 0 < m) :
    harmonic (m+k) ≤ harmonic m + (k : ℚ) / m := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, harmonic, show ((k.succ : ℕ) : ℚ) = (k : ℚ) + 1 by simp, add_div, ← add_assoc]
    apply add_le_add ih
    apply one_div_le_one_div_of_le hm'
    exact_mod_cast (show m ≤ m + k + 1 by omega)

theorem harmonicPower (q j : ℕ) (hq : 1 ≤ q) :
    harmonic (q^j) ≤ 1 + (j : ℚ) * ((q : ℚ) - 1) := by
  induction j with
  | zero => norm_num [harmonic]
  | succ j ih =>
    have hp : 0 < q^j := pow_pos (show 0 < q by omega) j
    have he : q^(j+1) = q^j + q^j*(q-1) := by
      rw [pow_succ, Nat.mul_sub, mul_one]
      have h : q^j ≤ q^j*q := by
        simpa only [mul_one] using Nat.mul_le_mul_left (q^j) hq
      omega
    have hd : ((q^j*(q-1) : ℕ) : ℚ) / (q^j : ℕ) = (q : ℚ) - 1 := by
      rw [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]
      have hn : ((q^j : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
    rw [he]
    refine (harmonicBlock _ _ hp).trans ?_
    rw [hd, Nat.cast_succ]
    linarith only [ih]

theorem densityLower (K q : ℕ) (hK : 1 ≤ K) (hq : 1 ≤ q) :
    2 * harmonic (q^(2*K)) ≤ 4 * (K : ℚ) * q := by
  have h := harmonicPower q (2*K) hq
  have hk : (1 : ℚ) ≤ K := by exact_mod_cast hK
  push_cast at h
  linarith

theorem starTail (K : ℕ) (q s : ℚ) (hq : 0 < q)
    (hlarge : 2 * (8 * (K : ℚ))^(2*K+1) < q)
    (h : s * (q^2/2)^(2*K+1) ≤ q^(2*K) * (4 * (K : ℚ) * q)^(2*K+1)) :
    s < 1/2 := by
  have h' := mul_le_mul_of_nonneg_right h (show (0 : ℚ) ≤ 2^(2*K+1) by positivity)
  rw [mul_assoc, ← mul_pow, show q^2/2*2 = q^2 by ring,
    mul_assoc (q^(2*K)), ← mul_pow,
    show 4 * (K : ℚ) * q * 2 = 8 * (K : ℚ) * q by ring,
    mul_pow (8 * (K : ℚ)) q] at h'
  have e : (q^2)^(2*K+1) = q^(2*K) * q^(2*K+1) * q := by
    rw [← pow_mul, ← pow_add, ← pow_succ]
    congr 1; omega
  rw [e] at h'
  by_contra! hs
  have hlow := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ q^(2*K) * q^(2*K+1) * q by positivity)
  have hbound := hlow.trans h'
  have hh := mul_lt_mul_of_pos_left hlarge
    (show 0 < q^(2*K) * q^(2*K+1) by positivity)
  linarith only [hh, hbound]

end AnonymousIdBoundFinite

namespace AnonymousIdBoundBits
open Reserve.W19.AnonymousIDs

def digit (b i : ℕ) := b / 2^i % 2

def weight (s b : ℕ) (p : ℚ) :=
  p ^ ones s b * (1-p) ^ (s - ones s b)

def term (s b : ℕ) (S : Finset ℕ) (p : ℚ) : ℚ :=
  if ∀ i ∈ S, digit b i = 1 then weight s b p else 0

theorem lowDigit {i s : ℕ} (b : ℕ) (hi : i < s) :
    digit (2^s + b) i = digit b i := by
  obtain ⟨k,hk⟩ : ∃ k, s = i + (1+k) := ⟨s-i-1, by omega⟩
  unfold digit
  rw [hk, pow_add, pow_add, pow_one, Nat.add_comm _ b,
      Nat.add_mul_div_left _ _ (by positivity)]
  omega

theorem topDigits {s b : ℕ} (hb : b < 2^s) :
    digit b s = 0 ∧ digit (2^s+b) s = 1 := by
  have h : (2^s+b) / 2^s = 1 := by
    simp [Nat.div_eq_of_lt hb, Nat.add_comm]
  simp [digit, Nat.div_eq_of_lt hb, h]

theorem weights {s b : ℕ} (hb : b < 2^s) (p : ℚ) :
    weight (s+1) b p = weight s b p * (1-p) ∧
    weight (s+1) (2^s+b) p = weight s b p * p := by
  have hc : ones s b ≤ s := by
    unfold ones
    exact (List.length_filter_le _ _).trans_eq (List.length_range)
  have hf : ((List.range s).filter fun i => decide (digit (2^s+b) i = 1)) =
      ((List.range s).filter fun i => decide (digit b i = 1)) := by
    apply List.filter_congr
    intro i hi
    rw [lowDigit b (List.mem_range.mp hi)]
  have h₀ : ones (s+1) b = ones s b := by
    have hz := (topDigits hb).1
    unfold digit at hz
    simp [ones, List.range_succ, List.filter_append, hz]
  have h₁ : ones (s+1) (2^s+b) = ones s b + 1 := by
    have ho := (topDigits hb).2
    unfold digit at hf ho
    simp only [ones, List.range_succ, List.filter_append, hf]
    simp [ho]
  unfold weight
  rw [h₀, h₁, show s + 1 - ones s b = (s - ones s b) + 1 by omega,
      Nat.add_sub_add_right, pow_succ, pow_succ]
  constructor <;> ring

theorem paired {s b : ℕ} (hb : b < 2^s) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i < s+1) (p : ℚ) :
    term (s+1) b S p + term (s+1) (2^s+b) S p =
      term s b (S.erase s) p * (if s ∈ S then p else 1) := by
  have h₀ : (∀ i ∈ S, digit b i = 1) ↔
      (∀ i ∈ S.erase s, digit b i = 1) ∧ s ∉ S := by
    constructor
    · intro h
      refine ⟨fun i hi => h i (Finset.mem_erase.mp hi).2, ?_⟩
      intro hmem
      have hbad := h s hmem
      rw [(topDigits hb).1] at hbad
      exact Nat.zero_ne_one hbad
    · rintro ⟨h, hn⟩ i hi
      have hne : i ≠ s := fun he => hn (he ▸ hi)
      exact h i (Finset.mem_erase.mpr ⟨hne, hi⟩)
  have h₁ : (∀ i ∈ S, digit (2^s+b) i = 1) ↔
      (∀ i ∈ S.erase s, digit b i = 1) := by
    constructor
    · intro h i hi
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
      have hlt := hs i hm
      rw [← lowDigit b (show i < s by omega)]
      exact h i hm
    · intro h i hi
      by_cases he : i = s
      · subst i
        exact (topDigits hb).2
      have hlt := hs i hi
      rw [lowDigit b (show i < s by omega)]
      exact h i (Finset.mem_erase.mpr ⟨he,hi⟩)
  unfold term
  rw [if_congr h₀ (weights hb p).1 (rfl : (0 : ℚ) = 0),
      if_congr h₁ (weights hb p).2 (rfl : (0 : ℚ) = 0)]
  by_cases hu : ∀ i ∈ S.erase s, digit b i = 1
  · rw [ite_eq_left hu, ite_eq_left hu]
    by_cases hm : s ∈ S
    · rw [ite_eq_right (fun h => h.2 hm), ite_eq_left hm, zero_add]
    · rw [ite_eq_left (And.intro hu hm), ite_eq_right hm]
      ring
  · rw [ite_eq_right (fun h => hu h.1), ite_eq_right hu, ite_eq_right hu, zero_add, zero_mul]

theorem mass (s : ℕ) (S : Finset ℕ) (hs : ∀ i ∈ S, i < s) (p : ℚ) :
    (∑ b ∈ Finset.range (2^s), term s b S p) = p ^ S.card := by
  induction s generalizing S with
  | zero =>
    have he : S = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      exact fun hi => Nat.not_lt_zero i (hs i hi)
    subst S
    simp [term, weight, ones]
  | succ s ih =>
    have ht : ∀ i ∈ S.erase s, i < s := by
      intro i hi
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
      have hlt := hs i hm
      omega
    rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
    calc
      _ = ∑ b ∈ Finset.range (2^s),
          term s b (S.erase s) p * (if s ∈ S then p else 1) := by
            refine Finset.sum_congr rfl ?_
            intro b hb
            exact paired (Finset.mem_range.mp hb) S hs p
      _ = p ^ S.card := by
            rw [← Finset.sum_mul, ih (S.erase s) ht]
            by_cases hm : s ∈ S
            · rw [ite_eq_left hm, ← pow_succ, Finset.card_erase_add_one hm]
            · rw [ite_eq_right hm, Finset.erase_eq_of_notMem hm, mul_one]

theorem requiredEdges (n : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i < edgeSlots n) (p : ℚ) :
    (∑ b ∈ Finset.range (2^(edgeSlots n)),
      if ∀ i ∈ S, digit b i = 1 then graphProbability n b p else 0)
       = p ^ S.card :=
  mass (edgeSlots n) S hs p

theorem rangeFold (m : ℕ) (f : ℕ → ℚ) :
    ((List.range m).map f).foldl (·+·) 0 =
      ∑ b ∈ Finset.range m, f b := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.foldl_append, ih,
      Finset.sum_range_succ, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]

theorem successSum (P : Protocol) (n r : ℕ) (p : ℚ) :
    successProbability P n r p =
    ∑ b ∈ Finset.range (2^(edgeSlots n)),
      if identifiersUnique P (graphOfBits n b) r then graphProbability n b p else 0 := by
  unfold successProbability
  exact rangeFold _ (fun b =>
    if identifiersUnique P (graphOfBits n b) r then graphProbability n b p else 0)

def slot (x y : ℕ) := edgeSlots (max x y) + min x y

theorem step (j : ℕ) : edgeSlots (j+1) = edgeSlots j + j := by
  unfold edgeSlots
  rw [Nat.add_sub_cancel]
  have h : (j+1)*j = j*(j-1)+2*j := by
    cases j with
    | zero => decide
    | succ k =>
      rw [Nat.succ_sub_one]
      ring
  omega

theorem monoSlots : Monotone edgeSlots := by
  apply monotone_nat_of_le_succ
  intro i
  rw [step]
  omega

theorem slotBound {x y n : ℕ} (hx : x < n) (hy : y < n) (hne : x ≠ y) :
    slot x y < edgeSlots n := by
  have h : max x y + 1 ≤ n := by omega
  apply lt_of_lt_of_le _ (monoSlots h)
  rw [step]
  unfold slot
  omega

theorem slotStrict {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y < z) :
    slot x y < slot x z := by
  rcases lt_or_gt_of_ne hxz with h | h
  · have h₁ := slotBound h hyz hxy
    exact lt_of_lt_of_le h₁ (by
      unfold slot
      rw [max_eq_right h.le]
      omega)
  · have h' := lt_trans hyz h
    unfold slot
    rw [max_eq_left h'.le, max_eq_left h.le, min_eq_right h'.le, min_eq_right h.le]
    omega

def slotAt {n : ℕ} (x y : Fin n) : ℕ := slot x.val y.val

theorem imageSize {n : ℕ} (x : Fin n) (T : Finset (Fin n)) (hx : x ∉ T) :
    (T.image (slotAt x)).card = T.card := by
  apply Finset.card_image_of_injOn
  intro y hy z hz he
  have hxy : x.val ≠ y.val := fun h => hx ((Fin.ext h : x = y).symm ▸ hy)
  have hxz : x.val ≠ z.val := fun h => hx ((Fin.ext h : x = z).symm ▸ hz)
  rcases lt_trichotomy y.val z.val with h | h | h
  · exact False.elim ((slotStrict hxy hxz h).ne he)
  · exact Fin.ext h
  · exact False.elim ((slotStrict hxz hxy h).ne he.symm)

theorem starMass {n : ℕ} (x : Fin n) (T : Finset (Fin n)) (hx : x ∉ T) (p : ℚ) :
    (∑ b ∈ Finset.range (2^(edgeSlots n)),
      if ∀ y ∈ T, graphOfBits n b x y = true then graphProbability n b p else 0) =
       p ^ T.card := by
  have hb : ∀ i ∈ T.image (slotAt x), i < edgeSlots n := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    apply slotBound x.isLt y.isLt
    intro h
    exact hx ((Fin.ext h : x = y).symm ▸ hy)
  have he := requiredEdges n _ hb p
  rw [imageSize x T hx] at he
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl ?_
  intro b _
  have hm : ∀ y ∈ T, graphOfBits n b x y = true ↔ digit b (slotAt x y) = 1 := by
    intro y hy
    have hxy : x ≠ y := by
      intro h
      exact hx (h.symm ▸ hy)
    simp [graphOfBits, hxy, digit, slotAt, slot, edgeSlots]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    exact (hm y hy).mp (h y hy)
  · intro h y hy
    exact (hm y hy).mpr (h _ (Finset.mem_image_of_mem _ hy))

end AnonymousIdBoundBits

namespace AnonymousIdBoundStars
open Reserve.W19.AnonymousIDs AnonymousIdBoundBits

def pool {n : ℕ} (x : Fin n) : Finset (Fin n) := Finset.univ.erase x

def near {n : ℕ} (b : ℕ) (x : Fin n) : Finset (Fin n) :=
  (pool x).filter fun y => graphOfBits n b x y = true

def stars {n : ℕ} (b t : ℕ) (x : Fin n) : ℚ :=
  ((near b x).card.descFactorial t : ℚ)

theorem setsEq {n : ℕ} (b t : ℕ) (x : Fin n) :
    ((pool x).powersetCard t).filter
      (fun T => ∀ y ∈ T, graphOfBits n b x y = true) =
      (near b x).powersetCard t := by
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hs, hc⟩, ha⟩
    exact ⟨fun y hy => Finset.mem_filter.mpr ⟨hs hy, ha y hy⟩, hc⟩
  · rintro ⟨hs,hc⟩
    exact ⟨⟨fun _ hy => (Finset.mem_filter.mp (hs hy)).1,hc⟩,
      fun _ hy => (Finset.mem_filter.mp (hs hy)).2⟩

theorem weighted {n : ℕ} (b t : ℕ) (x : Fin n) (p : ℚ) :
    graphProbability n b p * stars b t x =
      (t.factorial : ℚ) * ∑ T ∈ (pool x).powersetCard t,
        if ∀ y ∈ T, graphOfBits n b x y = true then graphProbability n b p else 0 := by
  rw [← Finset.sum_filter, setsEq, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard]
  unfold stars
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

theorem centerMass {n : ℕ} (x : Fin n) (t : ℕ) (p : ℚ) :
    (∑ b ∈ Finset.range (2^edgeSlots n), graphProbability n b p * stars b t x) =
      ((pool x).card.descFactorial t : ℚ) * p^t := by
  simp_rw [weighted]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h : (∑ T ∈ (pool x).powersetCard t,
      ∑ b ∈ Finset.range (2^edgeSlots n),
        if ∀ y ∈ T, graphOfBits n b x y = true then graphProbability n b p else 0) =
      ∑ _T ∈ (pool x).powersetCard t, p^t := by
    refine Finset.sum_congr rfl ?_
    intro T hT
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hT
    have hn : x ∉ T := fun hm => (Finset.mem_erase.mp (hs hm)).1 rfl
    rw [starMass x T hn, hc]
  rw [h, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

theorem allMass (n t : ℕ) (p : ℚ) (hp : 0 ≤ p) :
    (∑ b ∈ Finset.range (2^edgeSlots n),
       graphProbability n b p * ∑ x : Fin n, stars b t x)
       ≤ (n : ℚ) * (n * p)^t := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _x : Fin n, ((n : ℚ) * p)^t := by
      refine Finset.sum_le_sum ?_
      intro x _
      rw [centerMass, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp t)
      have hc : (pool x).card ≤ n := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (pool x)
      have hu := (Nat.descFactorial_le_pow (pool x).card t).trans
        (Nat.pow_le_pow_left hc t)
      exact_mod_cast hu
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem oneLarge {n b t q : ℕ} (ht : 2*t ≤ q^2) (x : Fin n)
    (hx : q^2 ≤ (near b x).card) :
    ((q : ℚ)^2 / 2)^t ≤ ∑ y : Fin n, stars b t y := by
  let d := (near b x).card
  have hq : q^2 ≤ d := hx
  have he : q^2 ≤ (d+1-t)*2 := by omega
  have hh : (q : ℚ)^2 / 2 ≤ ((d+1-t : ℕ) : ℚ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℚ) < 2)).mpr
    exact_mod_cast he
  calc
    _ ≤ (((d+1-t : ℕ) : ℚ))^t := pow_le_pow_left₀ (by positivity) hh t
    _ ≤ stars b t x := by
      change _ ≤ (d.descFactorial t : ℚ)
      exact_mod_cast Nat.pow_sub_le_descFactorial d t
    _ ≤ _ := by
      apply Finset.single_le_sum _ (Finset.mem_univ x)
      intro y _
      unfold stars
      positivity

theorem decodeInj {n : ℕ} (G : Graph n) (P : Protocol) (r : ℕ)
    (hu : identifiersUnique P G r = true) :
    Function.Injective (fun x => P.decodeIdentifier (state P G r x)) := by
  unfold identifiersUnique at hu
  intro x y he
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp hu x (List.mem_finRange x)) y (List.mem_finRange y)
  change P.decodeIdentifier (state P G r x) = P.decodeIdentifier (state P G r y) at he
  simpa [he] using h

theorem highIfUnique {n b r C d q : ℕ} {P : Protocol}
    (hs : ShortResources P r C) (hd : 2 ≤ d) (hn : d^C < n)
    (hv : (∀ x : Fin n, (near b x).card < q^2) →
      ∀ x : Fin n, AnonymousIdBound.SmallView (graphOfBits n b) r d x)
    (hu : identifiersUnique P (graphOfBits n b) r = true) :
    ∃ x : Fin n, q^2 ≤ (near b x).card := by
  by_contra! h
  have hc := AnonymousIdBound.smallCount (graphOfBits n b) hs hd Finset.univ
    (fun x _ => hv h x) (decodeInj _ P r hu)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  exact hn.not_ge hc

theorem successBound {n t r C d q : ℕ} {P : Protocol} {p : ℚ}
    (hs : ShortResources P r C) (hd : 2 ≤ d) (hn : d^C < n)
    (ht : 2*t ≤ q^2) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hv : ∀ b < 2^edgeSlots n, (∀ x : Fin n, (near b x).card < q^2) →
      ∀ x : Fin n, AnonymousIdBound.SmallView (graphOfBits n b) r d x) :
    successProbability P n r p * ((q : ℚ)^2 / 2)^t ≤ (n : ℚ) * (n*p)^t := by
  rw [successSum, Finset.sum_mul]
  refine le_trans ?_ (allMass n t p hp)
  refine Finset.sum_le_sum ?_
  intro b hb
  have hw : 0 ≤ graphProbability n b p := by
    unfold graphProbability
    exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)
  by_cases hu : identifiersUnique P (graphOfBits n b) r = true
  · rw [ite_eq_left hu]
    obtain ⟨x,hx⟩ := highIfUnique hs hd hn (hv b (Finset.mem_range.mp hb)) hu
    exact mul_le_mul_of_nonneg_left (oneLarge ht x hx) hw
  · rw [ite_eq_right hu, zero_mul]
    refine mul_nonneg hw (Finset.sum_nonneg ?_)
    intro x _
    unfold stars
    positivity

def Cover : Prop :=
  ∀ (n b r q : ℕ), 2 ≤ q → b < 2^edgeSlots n →
    (∀ x : Fin n, (near b x).card < q^2) →
    ∀ x : Fin n, AnonymousIdBound.SmallView (graphOfBits n b) r ((q^2)^(r+1)) x

-- The choice of K makes the smaller alphabet strictly smaller than n.
-- The number of leaves t then makes the star bound decay as 1/q.
theorem reduceToCover (hc : Cover) :
    ¬ ShortUnknownDensityIDsProtocolModel := by
  apply AnonymousIdBound.contradictSuccess
  intro P r C hs N
  let K := (r+1)*C+1
  let t := 2*K+1
  let q := N + 2*t + 8*K + 2*(8*K)^t + 2
  let n := q^(2*K)
  let d := (q^2)^(r+1)
  let p : ℚ := 4 * (K : ℚ) * q / n
  have hk : 1 ≤ K := by unfold K; omega
  have hq : 2 ≤ q := by unfold q; omega
  have hq0 : 0 < q := by omega
  have hsq : q ≤ q^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hq0 (show 1 ≤ 2 by decide)
  have hn : q^2 ≤ n := Nat.pow_le_pow_right hq0 (show 2 ≤ 2*K by omega)
  have hN : N ≤ n := by
    have h : N ≤ q := by unfold q; omega
    omega
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 2 ≤ d := by
    have h : q^2 ≤ d := by
      simpa only [pow_one] using
        Nat.pow_le_pow_right (pow_pos hq0 2) (show 1 ≤ r+1 by omega)
    omega
  have hn' : d^C < n := by
    have h : d^C * q^2 = n := by
      unfold d n K
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
    have hpos : 0 < d^C := pow_pos (by omega) C
    have hlt : d^C * 1 < d^C * q^2 :=
      Nat.mul_lt_mul_of_pos_left (by omega) hpos
    rw [mul_one, h] at hlt
    exact hlt
  have hp : 0 ≤ p := by unfold p; positivity
  have he : (n : ℚ) * p = 4 * (K : ℚ) * q := by
    unfold p
    field_simp
  have hp2 : p ≤ 1/2 := by
    have h8 : 8*K ≤ q := by unfold q; omega
    have hh : 8*K*q ≤ n := (Nat.mul_le_mul_right q h8).trans (by
      rw [← pow_two]
      exact hn)
    have hh' : 8*(K : ℚ)*q ≤ n := by exact_mod_cast hh
    unfold p
    apply (div_le_iff₀ hn0).mpr
    linarith
  have hden : 2 * harmonic n ≤ (n : ℚ) * p := by
    rw [he]
    exact AnonymousIdBoundFinite.densityLower K q hk (by omega)
  refine ⟨n,hN,hn2,p,hp,hp2,hden,?_⟩
  have ht : 2*t ≤ q^2 := le_trans (show 2*t ≤ q by unfold q; omega) hsq
  have hlarge : 2*(8*K)^t < q := by unfold q; omega
  have hbound := successBound hs hd hn' ht hp (by linarith : p ≤ 1)
    (fun b hb => hc n b r q hq hb)
  rw [he] at hbound
  apply AnonymousIdBoundFinite.starTail K q _ (by positivity)
  · unfold t at hlarge
    exact_mod_cast hlarge
  · have hcast : (n : ℚ) = (q : ℚ)^(2*K) := by simp only [n, Nat.cast_pow]
    rw [← hcast]
    exact hbound

end AnonymousIdBoundStars

namespace AnonymousIdBoundCover
open Reserve.W19.AnonymousIDs AnonymousIdBoundBits AnonymousIdBoundStars AnonymousIdBound

theorem realize (s : ℕ) (F : ℕ → Prop) :
    ∃ b < 2^s, ∀ i < s, digit b i = 1 ↔ F i := by
  classical
  induction s with
  | zero => exact ⟨0, by decide, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ s ih =>
    obtain ⟨b,hb,he⟩ := ih
    by_cases h : F s
    · refine ⟨2^s+b, by rw [pow_succ]; omega, ?_⟩
      intro i hi
      by_cases his : i = s
      · subst i
        simp [(topDigits hb).2, h]
      have hl : i < s := by omega
      rw [lowDigit b hl]
      exact he i hl
    · refine ⟨b, by rw [pow_succ]; omega, ?_⟩
      intro i hi
      by_cases his : i = s
      · subst i
        simp [(topDigits hb).1, h]
      exact he i (by omega)

theorem slotUnique {d : ℕ} {a b c e : Fin d} (hab : a ≠ b) (hce : c ≠ e)
    (he : slotAt a b = slotAt c e) : (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  have h₁ : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h₂ : c.val ≠ e.val := fun h => hce (Fin.ext h)
  have hm : max a.val b.val = max c.val e.val := by
    rcases lt_trichotomy (max a.val b.val) (max c.val e.val) with h | h | h
    · have ht := slotBound (n := max c.val e.val)
        (x := a.val) (y := b.val) (by omega) (by omega) h₁
      unfold slotAt slot at he
      unfold slot at ht
      omega
    · exact h
    · have ht := slotBound (n := max a.val b.val)
        (x := c.val) (y := e.val) (by omega) (by omega) h₂
      unfold slotAt slot at he
      unfold slot at ht
      omega
  unfold slotAt slot at he
  rw [hm] at he
  have hl := Nat.add_left_cancel he
  omega

theorem symmEdge {n b : ℕ} {x y : Fin n} (h : graphOfBits n b x y = true) :
    graphOfBits n b y x = true := by
  have hn : x ≠ y := by
    intro he
    subst y
    simp [graphOfBits] at h
  simpa only [graphOfBits, ite_eq_right hn, ite_eq_right hn.symm, max_comm y.val x.val,
    min_comm y.val x.val] using h

theorem induced {n d : ℕ} (b : ℕ) (S : Finset (Fin n)) (e : Fin n → Fin d)
    (hi : ∀ u ∈ S, ∀ v ∈ S, e u = e v → u = v) :
    ∃ b' < 2^edgeSlots d, ∀ u ∈ S, ∀ z : Fin d,
      graphOfBits d b' (e u) z = true ↔
      ∃ v ∈ S, graphOfBits n b u v = true ∧ e v = z := by
  let F := fun i => ∃ a ∈ S, ∃ c ∈ S,
    graphOfBits n b a c = true ∧ slotAt (e a) (e c) = i
  obtain ⟨b',hb',enc⟩ := realize (edgeSlots d) F
  refine ⟨b',hb',?_⟩
  intro u hu z
  have hn : ∀ a ∈ S, ∀ c ∈ S, graphOfBits n b a c = true → e a ≠ e c := by
    intro a ha c hc hac h
    have he := hi a ha c hc h
    subst c
    simp [graphOfBits] at hac
  by_cases h : e u = z
  · subst z
    constructor
    · simp [graphOfBits]
    · rintro ⟨v,hv,hv',he⟩
      exact (hn u hu v hv hv' he.symm).elim
  have hd : (e u).val ≠ z.val := fun hv => h (Fin.ext hv)
  have hslot : slotAt (e u) z < edgeSlots d := slotBound (e u).isLt z.isLt hd
  have hg : graphOfBits d b' (e u) z = true ↔ F (slotAt (e u) z) := by
    rw [← enc _ hslot]
    simp [graphOfBits, h, digit, slotAt, slot, edgeSlots]
  rw [hg]
  constructor
  · rintro ⟨a,ha,c,hc,hac,he⟩
    rcases slotUnique (hn a ha c hc hac) h he with ⟨ea,ec⟩ | ⟨ea,ec⟩
    · have hau := hi a ha u hu ea
      subst a
      exact ⟨c,hc,hac,ec⟩
    · have hcu := hi c hc u hu ec
      subst c
      exact ⟨a,ha,symmEdge hac,ea⟩
  · rintro ⟨v,hv,hv',rfl⟩
    exact ⟨u,hu,v,hv,hv',rfl⟩

def ball {n : ℕ} (b : ℕ) (x : Fin n) : ℕ → Finset (Fin n)
  | 0 => {x}
  | j+1 => (ball b x j).biUnion fun u => insert u (near b u)

theorem grow {n b : ℕ} (x : Fin n) : Monotone (ball b x) := by
  apply monotone_nat_of_le_succ
  intro j u hu
  rw [ball]
  exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_insert_self _ _⟩

theorem neighborStep {n b j : ℕ} {x u v : Fin n}
    (hu : u ∈ ball b x j) (he : graphOfBits n b u v = true) :
    v ∈ ball b x (j+1) := by
  rw [ball]
  apply Finset.mem_biUnion.mpr
  refine ⟨u,hu,?_⟩
  by_cases h : v = u
  · simp [h]
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩, he⟩))

theorem bounded {n b q : ℕ} (x : Fin n) (j : ℕ)
    (hl : ∀ u : Fin n, (near b u).card < q^2) :
    (ball b x j).card ≤ (q^2)^j := by
  induction j with
  | zero => simp [ball]
  | succ j ih =>
    rw [ball, pow_succ]
    refine le_trans (Finset.card_biUnion_le_card_mul _ _ (q^2) ?_)
      (Nat.mul_le_mul_right _ ih)
    intro u _
    exact le_trans (Finset.card_insert_le _ _) (hl u)

def nb {n : ℕ} (G : Graph n) (u : Fin n) :=
  (List.finRange n).filter fun v => G u v

theorem nbmem {n : ℕ} {G : Graph n} {u v : Fin n} :
    v ∈ nb G u ↔ G u v = true := by simp [nb, List.mem_finRange]

theorem nd {n : ℕ} (G : Graph n) (u : Fin n) : (nb G u).Nodup :=
  (List.nodup_finRange n).filter _

theorem transfer {n d r : ℕ} (G : Graph n) (H : Graph d)
    (B : ℕ → Finset (Fin n)) (e : Fin n → Fin d)
    (hstep : ∀ j, ∀ u ∈ B j, ∀ v, G u v = true → v ∈ B (j+1))
    (hperm : ∀ j ≤ r, ∀ u ∈ B j, ((nb G u).map e).Perm (nb H (e u)))
    (k j : ℕ) (hkj : j+k ≤ r) (u : Fin n) (hu : u ∈ B j) :
    SameView G H k u (e u) := by
  induction k generalizing j u with
  | zero =>
    have h := (hperm j (by omega) u hu).length_eq
    rw [List.length_map] at h
    exact h
  | succ k ih =>
    rw [SameView]
    refine ⟨ih j (by omega) u hu, ?_⟩
    intro f g hfg
    have hp := hperm j (by omega) u hu
    have hm : (nb G u).map f = (nb G u).map (g ∘ e) := by
      apply List.map_congr_left
      intro v hv
      have hv' := nbmem.mp hv
      have he : e v ∈ nb H (e u) :=
        hp.mem_iff.mp (List.mem_map.mpr ⟨v,hv,rfl⟩)
      exact hfg v (e v) hv' (nbmem.mp he)
        (ih (j+1) (by omega) v (hstep j u hu v hv'))
    have hm' : ((nb G u).map f).Perm ((nb H (e u)).map g) := by
      rw [hm, ← List.map_map]
      exact hp.map g
    let cmp := fun a b : ℕ => decide (a ≤ b)
    have hsorted := (List.mergeSort_perm ((nb G u).map f) cmp).trans
      (hm'.trans (List.mergeSort_perm ((nb H (e u)).map g) cmp).symm)
    exact hsorted.eq_of_pairwise' (List.pairwise_mergeSort' (· ≤ ·) _)
      (List.pairwise_mergeSort' (· ≤ ·) _)

-- Radius r+1 retains the initial degrees needed at distance r.
theorem coverProof : Cover := by
  intro n b r q hq _ hl x
  let S := ball b x (r+1)
  let d := (q^2)^(r+1)
  have hS : S.card ≤ d := bounded x (r+1) hl
  have hSd : Fintype.card (↥S) ≤ d := by simpa using hS
  have hq0 : 0 < q := by omega
  have hd : 0 < d := pow_pos (pow_pos hq0 _) _
  let emb : (↥S) ↪ Fin d := (Fintype.equivFin (↥S)).toEmbedding.trans
    (Fin.castLEEmb hSd)
  let e := fun u : Fin n => if hu : u ∈ S then emb ⟨u,hu⟩ else ⟨0,hd⟩
  have hi : ∀ u ∈ S, ∀ v ∈ S, e u = e v → u = v := by
    intro u hu v hv he
    simp only [e, dite_eq_left hu, dite_eq_left hv] at he
    exact congrArg Subtype.val (emb.injective he)
  obtain ⟨b',hb',ind⟩ := induced b S e hi
  refine ⟨b',hb',e x,?_⟩
  have hg : Monotone (ball b x) := grow x
  have hp : ∀ j ≤ r, ∀ u ∈ ball b x j,
      ((nb (graphOfBits n b) u).map e).Perm (nb (graphOfBits d b') (e u)) := by
    intro j hj u hu
    have hus : u ∈ S := hg (show j ≤ r+1 by omega) hu
    have hs : ∀ v ∈ nb (graphOfBits n b) u, v ∈ S :=
      fun _ hv => hg (Nat.succ_le_succ hj) (neighborStep hu (nbmem.mp hv))
    have hnd := (nd (graphOfBits n b) u).map_on
      (f := e) (fun v hv w hw => hi v (hs v hv) w (hs w hw))
    apply (List.perm_ext_iff_of_nodup hnd (nd _ _)).mpr
    intro z
    rw [List.mem_map, nbmem, ind u hus z]
    constructor
    · rintro ⟨v,hv,he⟩
      exact ⟨v,hs v hv,nbmem.mp hv,he⟩
    · rintro ⟨v,_,hv,he⟩
      exact ⟨v,nbmem.mpr hv,he⟩
  exact transfer _ _ (ball b x) e (fun _ _ hu _ hv => neighborStep hu hv)
    hp r 0 (by omega) x (by simp [ball])

end AnonymousIdBoundCover

theorem BR.solution : ¬ Reserve.W19.AnonymousIDs.ShortUnknownDensityIDsProtocolModel := by
  exact AnonymousIdBoundStars.reduceToCover AnonymousIdBoundCover.coverProof
