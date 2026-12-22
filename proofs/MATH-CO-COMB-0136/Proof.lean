import Boundless.Problems.Curated.OSequenceCountSqrtGrowth
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
`log L(n) = O(√n)` for the number `L(n)` of O-sequences of length `n`

Proof outline.
1. Shadow bound: a set `S` of degree-`D` monomials with `|S| < R D (k+1)` (fewer than `k+1`
   full two-variable strands) has `|S| ≤ |∂S| + k`.  Strong induction on `|S|`, splitting along
   one variable.
2. Hence for an order ideal with degree counts `h`: below the threshold `C(d+3,2)` one has
   `(d+1) h_{d+1} ≤ (d+3) h_d`, and degrees at or above the threshold form a prefix.
3. Counting: a sequence is determined by its first `B+1` values (`B ≈ (6n)^{1/3}`) and by the
   positive and negative parts of its increments after `B`, which are weighted sequences
   `∑ (j+1) w_j ≤ 3n` (partitions); their number is `≤ exp (O(√n))`.
-/

namespace OSeqCount

open Finset


open Finset

/-- Lower shadow of a set of exponent vectors. -/
def shadow {r : ℕ} (S : Finset (Fin r → ℕ)) : Finset (Fin r → ℕ) :=
  S.biUnion fun a => (univ.filter fun i => 0 < a i).image fun i => a - Pi.single i 1

lemma mem_shadow {r : ℕ} {S : Finset (Fin r → ℕ)} {b : Fin r → ℕ} :
    b ∈ shadow S ↔ ∃ a ∈ S, ∃ i, 0 < a i ∧ a - Pi.single i 1 = b := by
  simp [shadow]

lemma shadow_mono {r : ℕ} {S S' : Finset (Fin r → ℕ)} (h : S ⊆ S') : shadow S ⊆ shadow S' := by
  intro b hb
  rw [mem_shadow] at hb ⊢
  obtain ⟨a, ha, i, hi, rfl⟩ := hb
  exact ⟨a, h ha, i, hi, rfl⟩

lemma sum_sub_single {r : ℕ} (a : Fin r → ℕ) (i : Fin r) (hi : 0 < a i) :
    ∑ j, (a - Pi.single i 1 : Fin r → ℕ) j + 1 = ∑ j, a j := by
  have h : ∀ j, (a - Pi.single i 1 : Fin r → ℕ) j + (Pi.single i 1 : Fin r → ℕ) j = a j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj]
  rw [← sum_congr rfl (fun j _ => h j), sum_add_distrib]
  simp

/-- `R D t = ∑_{i<t} (D+1-i)`: the size of `t` full two-variable strands in degree `D`. -/
def R (D t : ℕ) : ℕ := ∑ i ∈ range t, (D + 1 - i)

lemma R_zero (D : ℕ) : R D 0 = 0 := by simp [R]

lemma R_succ (D t : ℕ) : R D (t + 1) = R D t + (D + 1 - t) := by
  simp [R, sum_range_succ]

lemma R_mono (D : ℕ) {t t' : ℕ} (h : t ≤ t') : R D t ≤ R D t' := by
  unfold R
  exact sum_le_sum_of_subset (range_subset_range.2 h)

lemma R_shift (D' k : ℕ) (hk : k ≤ D' + 1) : R (D' + 1) (k + 1) = R D' (k + 1) + (k + 1) := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    rw [R_succ, ih (by omega), R_succ D' (k + 1)]
    omega

lemma R_le_top (D' k : ℕ) (hk : k ≤ D' + 1) : R D' (k + 1) ≤ R D' (D' + 1) := by
  rcases Nat.lt_or_ge k (D' + 1) with h | h
  · exact R_mono _ (by omega)
  · have : k = D' + 1 := by omega
    subst this
    rw [R_succ]; omega

lemma R_add (D' t u : ℕ) (ht : 1 ≤ t) : R (D' + 1) (t + u) ≤ R (D' + 1) t + R D' u := by
  induction u with
  | zero => simp [R_zero]
  | succ u ih =>
    rw [← add_assoc, R_succ, R_succ]
    omega

/-- The two-strand shadow bound. -/
theorem shadow_bound {r : ℕ} :
    ∀ (n : ℕ) (S : Finset (Fin r → ℕ)) (D k : ℕ), S.card = n → (∀ a ∈ S, ∑ i, a i = D) →
      k ≤ D → S.card < R D (k + 1) → S.card ≤ (shadow S).card + k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro S D k hn hdeg hkD hlt
  rcases S.eq_empty_or_nonempty with hS | ⟨m, hm⟩
  · subst hS; simp
  by_cases hm0 : ∀ i, m i = 0
  · exfalso
    have hD : D = 0 := by
      rw [← hdeg m hm]; simp [hm0]
    subst hD
    have hk : k = 0 := by omega
    subst hk
    have : R 0 (0 + 1) = 1 := by simp [R]
    have hpos : 0 < S.card := card_pos.2 ⟨m, hm⟩
    omega
  simp only [not_forall] at hm0
  obtain ⟨x, hx⟩ := hm0
  set S1 := S.filter (fun a => 0 < a x) with hS1
  set S0 := S.filter (fun a => ¬ 0 < a x) with hS0
  set T := S1.image (fun a => a - Pi.single x 1) with hT
  have hcard : S0.card + S1.card = S.card := by
    rw [add_comm]; exact card_filter_add_card_filter_not _
  have hmS1 : m ∈ S1 := by rw [hS1, mem_filter]; exact ⟨hm, Nat.pos_of_ne_zero hx⟩
  -- degree is positive
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := by
    have h1 := sum_sub_single m x (Nat.pos_of_ne_zero hx)
    rw [hdeg m hm] at h1
    exact ⟨_, h1.symm⟩
  have hTcard : T.card = S1.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    rw [hS1, mem_coe, mem_filter] at ha hb
    funext j
    have := congrFun hab j
    by_cases hj : j = x
    · subst hj; simp at this; omega
    · simpa [Pi.single_apply, hj] using this
  have hTdeg : ∀ t ∈ T, ∑ i, t i = D' := by
    intro t ht
    rw [hT, mem_image] at ht
    obtain ⟨a, ha, rfl⟩ := ht
    rw [hS1, mem_filter] at ha
    have h1 := sum_sub_single a x ha.2
    rw [hdeg a ha.1] at h1
    omega
  have hTsub : T ⊆ shadow S := by
    intro t ht
    rw [hT, mem_image] at ht
    obtain ⟨a, ha, rfl⟩ := ht
    rw [hS1, mem_filter] at ha
    rw [mem_shadow]
    exact ⟨a, ha.1, x, ha.2, rfl⟩
  have hT1 : S1.card ≤ (shadow S).card := hTcard ▸ card_le_card hTsub
  have hS0sub : S0 ⊆ S := filter_subset _ _
  -- the splitting inequality
  have hT2 : (shadow S0).card + (shadow T).card ≤ (shadow S).card := by
    have hinj : Set.InjOn (fun c : Fin r → ℕ => c + Pi.single x 1) (shadow T : Set _) := by
      intro c _ c' _ h
      funext j
      have := congrFun h j
      simpa using this
    rw [← card_image_of_injOn hinj, ← card_union_of_disjoint]
    · apply card_le_card
      intro c hc
      rcases mem_union.1 hc with hc | hc
      · exact shadow_mono hS0sub hc
      · rw [mem_image] at hc
        obtain ⟨c0, hc0, rfl⟩ := hc
        rw [mem_shadow] at hc0
        obtain ⟨t, ht, j, hj, rfl⟩ := hc0
        rw [hT, mem_image] at ht
        obtain ⟨a, ha, rfl⟩ := ht
        rw [hS1, mem_filter] at ha
        rw [mem_shadow]
        refine ⟨a, ha.1, j, ?_, ?_⟩
        · by_cases hjx : j = x
          · subst hjx; simp at hj; omega
          · simpa [Pi.single_apply, hjx] using hj
        · funext i
          have hax := ha.2
          by_cases hix : i = x
          · subst hix
            by_cases hji : j = i
            · subst hji; simp at hj ⊢; omega
            · simp [hji]; omega
          · by_cases hji : i = j
            · subst hji; simp [hix]
            · simp [hix, hji]
    · rw [disjoint_left]
      intro c hc hc'
      rw [mem_shadow] at hc
      obtain ⟨a, ha, i, _, rfl⟩ := hc
      rw [hS0, mem_filter] at ha
      rw [mem_image] at hc'
      obtain ⟨c0, _, hc0⟩ := hc'
      have := congrFun hc0 x
      simp at this
      have hax : a x = 0 := by omega
      simp [hax] at this
  -- sizes
  set a := S0.card with ha_def
  set b := S1.card with hb_def
  by_cases hS0e : a = 0
  · omega
  have hS1pos : 0 < b := card_pos.2 ⟨m, hmS1⟩
  -- induction on S0
  have hexa : ∃ j, a < R (D' + 1) (j + 1) := ⟨k, by omega⟩
  set ka := Nat.find hexa with hka_def
  have hka_le : ka ≤ k := Nat.find_min' hexa (by omega)
  have hka_spec : a < R (D' + 1) (ka + 1) := Nat.find_spec hexa
  have hka_min : ka = 0 ∨ R (D' + 1) ka ≤ a := by
    rcases Nat.eq_zero_or_pos ka with h | h
    · exact Or.inl h
    · right
      obtain ⟨j, hj⟩ : ∃ j, ka = j + 1 := ⟨ka - 1, by omega⟩
      have := Nat.find_min hexa (show j < ka by omega)
      rw [hj]; omega
  have hIH0 : a ≤ (shadow S0).card + ka :=
    IH a (by omega) S0 (D' + 1) ka rfl (fun c hc => hdeg c (hS0sub hc)) (by omega) hka_spec
  have hshift := R_shift D' k hkD
  by_cases hbig : R D' (D' + 1) ≤ b
  · have := R_le_top D' k hkD
    omega
  simp only [not_le] at hbig
  have hexb : ∃ j, b < R D' (j + 1) := ⟨D', hbig⟩
  set u := Nat.find hexb with hu_def
  have hu_le : u ≤ D' := Nat.find_min' hexb hbig
  have hu_spec : b < R D' (u + 1) := Nat.find_spec hexb
  have hu_min : R D' u ≤ b := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, R_zero]; omega
    · obtain ⟨j, hj⟩ : ∃ j, u = j + 1 := ⟨u - 1, by omega⟩
      have := Nat.find_min hexb (show j < u by omega)
      rw [hj]; omega
  have hIHT : b ≤ (shadow T).card + u := by
    have := IH b (by omega) T D' u hTcard hTdeg hu_le (by rw [hTcard]; exact hu_spec)
    rwa [hTcard] at this
  rcases Nat.eq_zero_or_pos ka with h0 | hka1
  · -- ka = 0
    rw [h0] at hIH0
    by_cases huk : u ≤ k
    · omega
    · by_cases hak : a ≤ k
      · omega
      · exfalso
        have h1 : R D' (k + 1) ≤ R D' u := R_mono _ (by omega)
        omega
  · have hpos : R (D' + 1) ka ≤ a := hka_min.resolve_left (by omega)
    have hadd := R_add D' ka u hka1
    have hsum : ka + u ≤ k := by
      by_contra hc
      have := R_mono (D' + 1) (show k + 1 ≤ ka + u by omega)
      omega
    omega

/-! Growth.lean proper -/

lemma R_formula (D t : ℕ) (ht : t ≤ D + 1) : 2 * R D t + t * t = t * (2 * D + 3) := by
  induction t with
  | zero => simp [R_zero]
  | succ t ih =>
    rw [R_succ]
    have h1 := ih (by omega)
    have h3 : D + 1 - t + t = D + 1 := by omega
    nlinarith [h3]

/-- The degree-`d` layer of a set of exponent vectors. -/
def layer {r : ℕ} (M : Finset (Fin r → ℕ)) (d : ℕ) : Finset (Fin r → ℕ) :=
  M.filter fun a => ∑ i, a i = d

lemma shadow_layer_sub {r : ℕ} (M : Finset (Fin r → ℕ))
    (hM : ∀ a ∈ M, ∀ b : Fin r → ℕ, (∀ i, b i ≤ a i) → b ∈ M) (d : ℕ) :
    shadow (layer M (d + 1)) ⊆ layer M d := by
  intro b hb
  rw [mem_shadow] at hb
  obtain ⟨a, ha, i, hi, rfl⟩ := hb
  unfold layer at ha ⊢
  rw [mem_filter] at ha ⊢
  refine ⟨hM a ha.1 _ (fun j => by simp), ?_⟩
  have := sum_sub_single a i hi
  omega

lemma layer_deg {r : ℕ} (M : Finset (Fin r → ℕ)) (d : ℕ) : ∀ a ∈ layer M d, ∑ i, a i = d := by
  intro a ha
  unfold layer at ha
  exact (mem_filter.1 ha).2

/-- Growth bound below the two-variable threshold. -/
theorem growth {r : ℕ} (M : Finset (Fin r → ℕ))
    (hM : ∀ a ∈ M, ∀ b : Fin r → ℕ, (∀ i, b i ≤ a i) → b ∈ M) (d : ℕ)
    (hsmall : 2 * (layer M (d + 1)).card < (d + 2) * (d + 3)) :
    (d + 1) * (layer M (d + 1)).card ≤ (d + 3) * (layer M d).card := by
  set s := (layer M (d + 1)).card with hs
  set h := (layer M d).card with hh
  have htop := R_formula (d + 1) (d + 2) le_rfl
  have hex : ∃ j, s < R (d + 1) (j + 1) := ⟨d + 1, by nlinarith⟩
  set k := Nat.find hex with hk
  have hk_le : k ≤ d + 1 := Nat.find_min' hex (by nlinarith)
  have hk_spec : s < R (d + 1) (k + 1) := Nat.find_spec hex
  have hk_min : R (d + 1) k ≤ s := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, R_zero]; omega
    · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have := Nat.find_min hex (show j < k by omega)
      rw [hj]; omega
  have hb := shadow_bound s (layer M (d + 1)) (d + 1) k rfl (layer_deg M (d + 1)) hk_le hk_spec
  have hsub := card_le_card (shadow_layer_sub M hM d)
  have hRk := R_formula (d + 1) k (by omega)
  -- (d+3) k ≤ 2 R (d+1) k ≤ 2 s
  have h2 : (d + 3) * k ≤ 2 * s := by nlinarith
  nlinarith

/-- Big degrees form a prefix. -/
theorem big_prefix {r : ℕ} (M : Finset (Fin r → ℕ))
    (hM : ∀ a ∈ M, ∀ b : Fin r → ℕ, (∀ i, b i ≤ a i) → b ∈ M) (d : ℕ)
    (hbig : (d + 2) * (d + 3) ≤ 2 * (layer M (d + 1)).card) :
    (d + 1) * (d + 2) ≤ 2 * (layer M d).card := by
  have htop := R_formula (d + 1) (d + 2) le_rfl
  set Rt := R (d + 1) (d + 2) with hRt_def
  have hRt : 2 * Rt = (d + 2) * (d + 3) := by nlinarith [htop]
  have hRpos : 1 ≤ Rt := by nlinarith
  have hRle : Rt ≤ (layer M (d + 1)).card := by linarith
  obtain ⟨S, hSsub, hScard⟩ :=
    exists_subset_card_eq (s := layer M (d + 1)) (n := Rt - 1) (by omega)
  have hS1 : S.card + 1 = Rt := by omega
  have hb := shadow_bound S.card S (d + 1) (d + 1) rfl
    (fun a ha => layer_deg M (d + 1) a (hSsub ha)) le_rfl (by show S.card < Rt; omega)
  have hsub := card_le_card ((shadow_mono hSsub).trans (shadow_layer_sub M hM d))
  nlinarith



open Finset

/-- Weighted sequences: `w : Fin N → ℕ` with `∑ (j+1) w_j ≤ m` (partitions of numbers `≤ m`). -/
def W (N m : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N => range (m + 1)).filter
    fun w => ∑ j : Fin N, (j.val + 1) * w j ≤ m

/-- Zero-extension of `h : Fin n → Fin (n+1)` to `ℕ → ℕ`. -/
def extH {n : ℕ} (h : Fin n → Fin (n + 1)) (d : ℕ) : ℕ :=
  if hd : d < n then (h ⟨d, hd⟩).val else 0

lemma ext_lt {n : ℕ} (h : Fin n → Fin (n + 1)) (d : ℕ) : extH h d < n + 1 := by
  unfold extH; split_ifs
  · exact (h _).isLt
  · omega

lemma ext_ge {n : ℕ} (h : Fin n → Fin (n + 1)) (d : ℕ) (hd : n ≤ d) : extH h d = 0 := by
  unfold extH; split_ifs with h1
  · omega
  · rfl

lemma ext_sum {n : ℕ} (h : Fin n → Fin (n + 1)) :
    ∑ d ∈ range n, extH h d = ∑ d : Fin n, (h d).val := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro d _
  simp [extH, d.isLt]

/-- The properties of an O-sequence that the count uses. -/
structure Good (n : ℕ) (H : ℕ → ℕ) : Prop where
  sum_eq : ∑ d ∈ range n, H d = n
  zero : ∀ d, n ≤ d → H d = 0
  growth : ∀ d, d + 1 < n → 2 * H (d + 1) < (d + 2) * (d + 3) → (d + 1) * H (d + 1) ≤ (d + 3) * H d
  big : ∀ d, d + 1 < n → (d + 2) * (d + 3) ≤ 2 * H (d + 1) → (d + 1) * (d + 2) ≤ 2 * H d

lemma Good.sum_range_le {n : ℕ} {H : ℕ → ℕ} (g : Good n H) (M : ℕ) :
    ∑ d ∈ range M, H d ≤ n := by
  rcases le_total M n with hM | hM
  · rw [← g.sum_eq]; exact sum_le_sum_of_subset (range_subset_range.2 hM)
  · rw [← sum_range_add_sum_Ico _ hM, g.sum_eq]
    have : ∑ d ∈ Ico n M, H d = 0 := sum_eq_zero fun d hd => g.zero d (mem_Ico.1 hd).1
    omega

lemma Good.sum_shift_le {n : ℕ} {H : ℕ → ℕ} (g : Good n H) (B N : ℕ) :
    ∑ j ∈ range N, H (B + j) ≤ n := by
  have := g.sum_range_le (B + N)
  rw [sum_range_add] at this
  omega

lemma sum_cube (m : ℕ) : 3 * ∑ e ∈ range m, (e + 1) * (e + 2) = m * (m + 1) * (m + 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; ring

lemma Good.small_after {n : ℕ} {H : ℕ → ℕ} (g : Good n H) (B : ℕ) (hB : 6 * n < (B + 1) ^ 3)
    (d : ℕ) (hd : B ≤ d) (hdn : d + 1 < n) : 2 * H (d + 1) < (d + 2) * (d + 3) := by
  by_contra hc
  simp only [not_lt] at hc
  have hall : ∀ i e, e + i = d + 1 → (e + 1) * (e + 2) ≤ 2 * H e := by
    intro i
    induction i with
    | zero => intro e he; simp only [add_zero] at he; subst he; linarith [hc]
    | succ i ih =>
      intro e he
      have h1 := ih (e + 1) (by omega)
      exact g.big e (by omega) (by linarith [h1])
  have hall' : ∀ e ∈ range (d + 2), (e + 1) * (e + 2) ≤ 2 * H e := by
    intro e he
    have he' := mem_range.1 he
    exact hall (d + 1 - e) e (by omega)
  have hs1 := sum_le_sum hall'
  rw [← mul_sum] at hs1
  have hs2 := g.sum_range_le (d + 2)
  have hs3 := sum_cube (d + 2)
  have : (B + 1) ^ 3 ≤ (d + 2) * (d + 2 + 1) * (d + 2 + 2) := by
    have : B + 1 ≤ d + 2 := by omega
    calc (B + 1) ^ 3 ≤ (d + 2) ^ 3 := Nat.pow_le_pow_left this 3
      _ ≤ _ := by nlinarith
  nlinarith

/-- Abel summation identity. -/
lemma abel_nat (H : ℕ → ℕ) (B N : ℕ) :
    ∑ j ∈ range N, (j + 1) * (H (B + j) - H (B + j + 1)) + N * H (B + N) =
      ∑ j ∈ range N, (j + 1) * (H (B + j + 1) - H (B + j)) + ∑ j ∈ range N, H (B + j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [sum_range_succ]
    have key : (H (B + N) - H (B + N + 1)) + H (B + N + 1) =
        (H (B + N + 1) - H (B + N)) + H (B + N) := by omega
    have e : B + (N + 1) = B + N + 1 := by omega
    rw [e]
    have k2 : (N + 1) * (H (B + N) - H (B + N + 1)) + (N + 1) * H (B + N + 1) =
        (N + 1) * (H (B + N + 1) - H (B + N)) + (N + 1) * H (B + N) := by
      rw [← mul_add, ← mul_add, key]
    linarith

/-- The encoding of a good sequence. -/
def code {n : ℕ} (B : ℕ) (h : Fin n → Fin (n + 1)) :
    (Fin (B + 1) → Fin (n + 1)) × (Fin n → ℕ) × (Fin n → ℕ) :=
  (fun i => ⟨extH h i, ext_lt h i⟩,
   fun j => extH h (B + j + 1) - extH h (B + j),
   fun j => extH h (B + j) - extH h (B + j + 1))

lemma code_inj {n : ℕ} (B : ℕ) (h h' : Fin n → Fin (n + 1)) (he : code B h = code B h') :
    h = h' := by
  simp only [code, Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  have key : ∀ d, extH h d = extH h' d := by
    intro d
    induction d with
    | zero =>
      have := congrFun h1 ⟨0, by omega⟩
      simpa using congrArg Fin.val this
    | succ d ih =>
      by_cases hdB : d + 1 ≤ B
      · have := congrFun h1 ⟨d + 1, by omega⟩
        simpa using congrArg Fin.val this
      · obtain ⟨j, rfl⟩ : ∃ j, d = B + j := ⟨d - B, by omega⟩
        by_cases hj : j < n
        · have a2 := congrFun h2 ⟨j, hj⟩
          have a3 := congrFun h3 ⟨j, hj⟩
          dsimp only at a2 a3
          omega
        · rw [ext_ge h _ (by omega), ext_ge h' _ (by omega)]
  funext d
  apply Fin.ext
  have := key d
  simpa [extH, d.isLt] using this

open Classical in
theorem count_good (n B : ℕ) (hB : 6 * n < (B + 1) ^ 3) :
    ((univ : Finset (Fin n → Fin (n + 1))).filter fun h => Good n (extH h)).card ≤
      (n + 1) ^ (B + 1) * (W n (2 * n)).card * (W n (3 * n)).card := by
  have hcard : ((univ : Finset (Fin (B + 1) → Fin (n + 1))) ×ˢ (W n (2 * n) ×ˢ W n (3 * n))).card
      = (n + 1) ^ (B + 1) * (W n (2 * n)).card * (W n (3 * n)).card := by
    rw [card_product, card_product, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, mul_assoc]
  rw [← hcard]
  apply card_le_card_of_injOn (code B)
  · intro h hh
    have g : Good n (extH h) := (mem_filter.1 hh).2
    set H := extH h with hH
    -- weighted bound on increments
    have hU : ∀ j : ℕ, (j + 1) * (H (B + j + 1) - H (B + j)) ≤ 2 * H (B + j) := by
      intro j
      by_cases hjn : B + j + 1 < n
      · have hs := g.small_after B hB (B + j) (by omega) hjn
        have hg := g.growth (B + j) hjn hs
        have : (j + 1) * (H (B + j + 1) - H (B + j)) ≤ (B + j + 1) * (H (B + j + 1) - H (B + j)) :=
          Nat.mul_le_mul_right _ (by omega)
        refine this.trans ?_
        rcases le_total (H (B + j + 1)) (H (B + j)) with hle | hle
        · rw [Nat.sub_eq_zero_of_le hle]; simp
        · obtain ⟨D, hD⟩ : ∃ D, H (B + j + 1) = H (B + j) + D := ⟨_, (Nat.add_sub_cancel' hle).symm⟩
          rw [hD, Nat.add_sub_cancel_left]
          rw [hD] at hg
          nlinarith
      · rw [g.zero (B + j + 1) (by omega)]; simp
    have hUsum : ∑ j ∈ range n, (j + 1) * (H (B + j + 1) - H (B + j)) ≤ 2 * n := by
      calc _ ≤ ∑ j ∈ range n, 2 * H (B + j) := sum_le_sum fun j _ => hU j
        _ = 2 * ∑ j ∈ range n, H (B + j) := by rw [mul_sum]
        _ ≤ 2 * n := by have := g.sum_shift_le B n; omega
    have hVsum : ∑ j ∈ range n, (j + 1) * (H (B + j) - H (B + j + 1)) ≤ 3 * n := by
      have hab := abel_nat H B n
      rw [g.zero (B + n) (by omega)] at hab
      have hS := g.sum_shift_le B n
      omega
    simp only [mem_coe, mem_product, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · unfold W
      rw [mem_filter, Fintype.mem_piFinset]
      have hsum : ∑ j : Fin n, (j.val + 1) * (code B h).2.1 j ≤ 2 * n := by
        simp only [code]
        have e := Fin.sum_univ_eq_sum_range (fun j => (j + 1) * (extH h (B + j + 1) - extH h (B + j))) n
        rw [e]
        exact hUsum
      refine ⟨fun j => ?_, hsum⟩
      rw [mem_range]
      have := (single_le_sum (f := fun j : Fin n => (j.val + 1) * (code B h).2.1 j)
        (fun i _ => Nat.zero_le _) (mem_univ j)).trans hsum
      have h1 : (code B h).2.1 j ≤ (j.val + 1) * (code B h).2.1 j := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · unfold W
      rw [mem_filter, Fintype.mem_piFinset]
      have hsum : ∑ j : Fin n, (j.val + 1) * (code B h).2.2 j ≤ 3 * n := by
        simp only [code]
        have e := Fin.sum_univ_eq_sum_range (fun j => (j + 1) * (extH h (B + j) - extH h (B + j + 1))) n
        rw [e]
        exact hVsum
      refine ⟨fun j => ?_, hsum⟩
      rw [mem_range]
      have := (single_le_sum (f := fun j : Fin n => (j.val + 1) * (code B h).2.2 j)
        (fun i _ => Nat.zero_le _) (mem_univ j)).trans hsum
      have h1 : (code B h).2.2 j ≤ (j.val + 1) * (code B h).2.2 j := Nat.le_mul_of_pos_left _ (by omega)
      omega
  · intro h _ h' _ he
    exact code_inj B h h' he

/-- Second-order upper bound for `(1-t)^p`. -/
lemma one_sub_pow_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p : ℕ) :
    (1 - t) ^ p ≤ 1 - p * t + (p * (p - 1) / 2) * t ^ 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hp : (0 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos p with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ p := by exact_mod_cast h
        nlinarith
    rw [pow_succ]
    calc (1 - t) ^ p * (1 - t) ≤ (1 - p * t + (p * (p - 1) / 2) * t ^ 2) * (1 - t) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ _ := by
          push_cast
          nlinarith [mul_nonneg hp (pow_nonneg ht0 3)]

lemma factor_small (K p : ℕ) (hK : 2 ≤ K) (hp1 : 1 ≤ p) (hpK : p ≤ K) :
    (p : ℝ) / (2 * K) ≤ 1 - (1 - 1 / (K : ℝ)) ^ p := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hpKr : (p : ℝ) ≤ K := by exact_mod_cast hpK
  have ht0 : (0 : ℝ) ≤ 1 / K := by positivity
  have ht1 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h := one_sub_pow_le (1 / K) ht0 ht1 p
  have hKpos : (0 : ℝ) < K := by linarith
  have key : (p : ℝ) * (p - 1) / 2 * (1 / K) ^ 2 ≤ p / (2 * K) := by
    rw [div_pow, one_pow]
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (p : ℝ) * (p - 1) ≤ p * K := by nlinarith
    nlinarith
  have e1 : (p : ℝ) * (1 / K) = p / K := by ring
  have e2 : (p : ℝ) / K = 2 * (p / (2 * K)) := by field_simp
  linarith

lemma factor_bound (K p : ℕ) (hK : 2 ≤ K) (hp1 : 1 ≤ p) :
    1 / (1 - (1 - 1 / (K : ℝ)) ^ p) ≤
      (if p ≤ K then 2 * (K : ℝ) / p else 1) * Real.exp (2 * (1 - 1 / (K : ℝ)) ^ p) := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  set x : ℝ := 1 - 1 / (K : ℝ) with hx
  have hx0 : 0 ≤ x := by
    rw [hx, sub_nonneg, div_le_one (by linarith)]; linarith
  have hx1 : x ≤ 1 := by rw [hx]; have : (0 : ℝ) ≤ 1 / K := by positivity
                         linarith
  have hxp0 : 0 ≤ x ^ p := pow_nonneg hx0 p
  have hexp1 : 1 ≤ Real.exp (2 * x ^ p) := Real.one_le_exp (by positivity)
  split_ifs with hpK
  · have hs := factor_small K p hK hp1 hpK
    have hpos : (0 : ℝ) < p / (2 * K) := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
      positivity
    calc 1 / (1 - x ^ p) ≤ 1 / ((p : ℝ) / (2 * K)) := one_div_le_one_div_of_le hpos hs
      _ = 2 * K / p := by rw [one_div_div]
      _ ≤ 2 * K / p * Real.exp (2 * x ^ p) := by
          have : (0 : ℝ) ≤ 2 * K / p := by positivity
          nlinarith
  · have hsK := factor_small K K hK (by omega) le_rfl
    have hKK : (K : ℝ) / (2 * K) = 1 / 2 := by field_simp
    rw [hKK] at hsK
    have hz : x ^ p ≤ 1 / 2 := by
      have := pow_le_pow_of_le_one hx0 hx1 (show K ≤ p by omega)
      linarith
    have hpos : 0 < 1 - x ^ p := by linarith
    rw [one_mul, div_le_iff₀ hpos]
    have h1 : 1 + 2 * x ^ p ≤ Real.exp (2 * x ^ p) := by
      have := Real.add_one_le_exp (2 * x ^ p); linarith
    have h2 : 1 ≤ (1 + 2 * x ^ p) * (1 - x ^ p) := by nlinarith
    nlinarith

lemma prod_div_succ (c : ℝ) (K : ℕ) :
    ∏ j ∈ range K, c / ((j : ℝ) + 1) = c ^ K / (K.factorial : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ, pow_succ]
    push_cast
    have : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
    field_simp

lemma prod_ite_le (K N : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 1 ≤ f j) (hf1 : ∀ j, K ≤ j → f j = 1) :
    ∏ j ∈ range N, f j ≤ ∏ j ∈ range K, f j := by
  have hmono : Monotone fun M => ∏ j ∈ range M, f j := by
    apply monotone_nat_of_le_succ
    intro M
    rw [prod_range_succ]
    have : 0 ≤ ∏ j ∈ range M, f j := prod_nonneg fun j _ => by linarith [hf j]
    nlinarith [hf M]
  have hconst : ∀ i, ∏ j ∈ range (K + i), f j = ∏ j ∈ range K, f j := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [← add_assoc, prod_range_succ, ih, hf1 _ (by omega), mul_one]
  calc ∏ j ∈ range N, f j ≤ ∏ j ∈ range (K + N), f j := hmono (by omega)
    _ = _ := hconst N

lemma exp_pow (a : ℝ) (m : ℕ) : Real.exp a ^ m = Real.exp (m * a) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, ← Real.exp_add]; push_cast; ring_nf

theorem W_card_le (N m : ℕ) :
    ((W N m).card : ℝ) ≤ Real.exp (6 * ((Nat.sqrt m : ℝ) + 2)) := by
  set K := Nat.sqrt m + 2 with hKdef
  have hK : 2 ≤ K := by omega
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hmK : m < K * K := by
    have := Nat.lt_succ_sqrt m
    nlinarith
  set x : ℝ := 1 - 1 / (K : ℝ) with hx
  have hx0 : 0 < x := by
    rw [hx, sub_pos, div_lt_one hKpos]; linarith
  have hx1 : x < 1 := by rw [hx]; have : (0 : ℝ) < 1 / K := by positivity
                         linarith
  -- Step A/B: card * x^m ≤ ∏ geometric sums
  have hA : ((W N m).card : ℝ) * x ^ m ≤
      ∏ j : Fin N, ∑ k ∈ range (m + 1), (x ^ (j.val + 1)) ^ k := by
    rw [prod_univ_sum]
    calc ((W N m).card : ℝ) * x ^ m = ∑ w ∈ W N m, x ^ m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ W N m, ∏ j : Fin N, (x ^ (j.val + 1)) ^ (w j) := by
          apply sum_le_sum
          intro w hw
          unfold W at hw
          rw [mem_filter] at hw
          simp_rw [← pow_mul]
          rw [prod_pow_eq_pow_sum]
          exact pow_le_pow_of_le_one hx0.le hx1.le hw.2
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro w _ _
          exact prod_nonneg fun j _ => by positivity
  -- Step C/D: each factor
  have hC : ∀ j : Fin N, ∑ k ∈ range (m + 1), (x ^ (j.val + 1)) ^ k ≤
      (if j.val + 1 ≤ K then 2 * (K : ℝ) / (j.val + 1 : ℕ) else 1) *
        Real.exp (2 * x ^ (j.val + 1)) := by
    intro j
    have hxp0 : 0 ≤ x ^ (j.val + 1) := by positivity
    have hxp1 : x ^ (j.val + 1) < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
    have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := m + 1) hxp0 hxp1
    rw [Finset.range_eq_Ico]
    refine hg.trans ?_
    simp only [pow_zero]
    exact factor_bound K (j.val + 1) hK (by omega)
  have hD : ∏ j : Fin N, ∑ k ∈ range (m + 1), (x ^ (j.val + 1)) ^ k ≤
      (∏ j ∈ range N, (if j + 1 ≤ K then 2 * (K : ℝ) / (j + 1 : ℕ) else 1)) *
        Real.exp (2 * ∑ j ∈ range N, x ^ (j + 1)) := by
    calc _ ≤ ∏ j : Fin N, ((if j.val + 1 ≤ K then 2 * (K : ℝ) / (j.val + 1 : ℕ) else 1) *
          Real.exp (2 * x ^ (j.val + 1))) :=
          by gcongr with j _; exact hC j
      _ = _ := by
          rw [prod_mul_distrib, mul_sum, Real.exp_sum]
          rw [Fin.prod_univ_eq_prod_range (fun j => if j + 1 ≤ K then 2 * (K : ℝ) / (j + 1 : ℕ) else 1),
            Fin.prod_univ_eq_prod_range (fun j => Real.exp (2 * x ^ (j + 1)))]
  -- Step E: bound the two pieces
  have hE1 : ∏ j ∈ range N, (if j + 1 ≤ K then 2 * (K : ℝ) / (j + 1 : ℕ) else 1) ≤
      Real.exp (2 * K) := by
    have hle := prod_ite_le K N (fun j => if j + 1 ≤ K then 2 * (K : ℝ) / (j + 1 : ℕ) else 1)
      (by
        intro j
        split_ifs with h
        · rw [le_div_iff₀ (by positivity)]
          have : ((j + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast h
          linarith
        · exact le_rfl)
      (by intro j hj; have hjK : ¬ (j + 1 ≤ K) := by omega
          simp [hjK])
    refine hle.trans ?_
    have heq : ∏ j ∈ range K, (if j + 1 ≤ K then 2 * (K : ℝ) / (j + 1 : ℕ) else 1) =
        ∏ j ∈ range K, (2 * (K : ℝ)) / ((j : ℝ) + 1) := by
      apply prod_congr rfl
      intro j hj
      have hjK : j + 1 ≤ K := by have := mem_range.1 hj; omega
      simp [hjK]
    rw [heq, prod_div_succ]
    have := Real.pow_div_factorial_le_exp (x := 2 * (K : ℝ)) (by positivity) K
    exact this
  have hE2 : ∑ j ∈ range N, x ^ (j + 1) ≤ K := by
    have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hx0.le hx1
    rw [← Finset.range_eq_Ico, pow_zero] at hg
    have h1x : 1 / (1 - x) = K := by rw [hx]; field_simp; ring
    rw [h1x] at hg
    calc ∑ j ∈ range N, x ^ (j + 1) = x * ∑ j ∈ range N, x ^ j := by
          rw [mul_sum]; apply sum_congr rfl; intro j _; ring
      _ ≤ 1 * ∑ j ∈ range N, x ^ j := by
          apply mul_le_mul_of_nonneg_right hx1.le (sum_nonneg fun j _ => by positivity)
      _ ≤ K := by linarith
  -- Step F: x^{-m}
  have hF : 1 ≤ x ^ m * Real.exp (2 * K) := by
    have h1 : 1 / x ≤ Real.exp (2 / K) := by
      have hxinv : 1 / x ≤ 1 + 2 / K := by
        rw [div_le_iff₀ hx0, hx]
        have : (2 : ℝ) / K ≤ 1 := by rw [div_le_one hKpos]; linarith
        have h3 : (1 + 2 / (K : ℝ)) * (1 - 1 / K) = 1 + 1 / K - 2 / K ^ 2 := by
          field_simp; ring
        rw [h3]
        have h4 : (2 : ℝ) / K ^ 2 ≤ 1 / K := by
          rw [div_le_div_iff₀ (by positivity) hKpos]; nlinarith
        linarith
      have := Real.add_one_le_exp (2 / K)
      linarith
    have h2 : (1 / x) ^ m ≤ Real.exp (2 * K) := by
      calc (1 / x) ^ m ≤ Real.exp (2 / K) ^ m := pow_le_pow_left₀ (by positivity) h1 m
        _ = Real.exp (m * (2 / K)) := exp_pow _ _
        _ ≤ Real.exp (2 * K) := by
            apply Real.exp_le_exp.2
            have : (m : ℝ) ≤ K * K := by exact_mod_cast hmK.le
            rw [show (m : ℝ) * (2 / K) = 2 * m / K by ring, div_le_iff₀ hKpos]
            nlinarith
    rw [one_div_pow] at h2
    have hxm : 0 < x ^ m := pow_pos hx0 m
    rw [div_le_iff₀ hxm] at h2
    linarith
  -- assemble
  have hcard0 : (0 : ℝ) ≤ (W N m).card := by positivity
  have hprod : ((W N m).card : ℝ) * x ^ m ≤ Real.exp (2 * K) * Real.exp (2 * K) := by
    refine hA.trans (hD.trans ?_)
    apply mul_le_mul hE1 _ (by positivity) (by positivity)
    exact Real.exp_le_exp.2 (by linarith)
  have hK' : (K : ℝ) = (Nat.sqrt m : ℝ) + 2 := by rw [hKdef]; push_cast; ring
  have : ((W N m).card : ℝ) ≤ Real.exp (2 * K) * Real.exp (2 * K) * Real.exp (2 * K) := by
    calc ((W N m).card : ℝ) ≤ (W N m).card * (x ^ m * Real.exp (2 * K)) := by nlinarith
      _ = ((W N m).card * x ^ m) * Real.exp (2 * K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod (by positivity)
  rw [← Real.exp_add, ← Real.exp_add] at this
  rw [← hK']
  convert this using 2
  ring

/-! Final.lean proper -/

open Boundless.Problems.Curated.OSequenceCountSqrtGrowth in
theorem good_of_prefix (n : ℕ) (h : Fin n → Fin (n + 1)) (hs : ∑ d, (h d).val = n)
    (hp : IsOSequencePrefix n fun d => (h d).val) : Good n (extH h) := by
  obtain ⟨r, M, hM, hcnt⟩ := hp
  have hlay : ∀ d, d < n → extH h d = (layer M d).card := by
    intro d hd
    have := hcnt ⟨d, hd⟩
    simp only at this
    unfold layer extH
    simp only [hd, ↓reduceDIte]
    exact this.symm
  refine ⟨?_, fun d hd => ext_ge h d hd, ?_, ?_⟩
  · rw [ext_sum, hs]
  · intro d hd hsmall
    rw [hlay d (by omega), hlay (d + 1) hd] at *
    exact growth M hM d hsmall
  · intro d hd hbig
    rw [hlay d (by omega), hlay (d + 1) hd] at *
    exact big_prefix M hM d hbig

open Classical Boundless.Problems.Curated.OSequenceCountSqrtGrowth in
theorem num_le (n B : ℕ) (hB : 6 * n < (B + 1) ^ 3) :
    numOSequences n ≤ (n + 1) ^ (B + 1) * (W n (2 * n)).card * (W n (3 * n)).card := by
  refine le_trans ?_ (count_good n B hB)
  unfold numOSequences
  apply card_le_card
  intro h hh
  rw [mem_filter] at hh ⊢
  exact ⟨mem_univ _, good_of_prefix n h hh.2.1 hh.2.2⟩

lemma nat_sqrt_le (k n : ℕ) (hk : k ≤ 4 * n) : (Nat.sqrt k : ℝ) ≤ 2 * Real.sqrt n := by
  have h1 : (Nat.sqrt k : ℝ) ≤ Real.sqrt k := Real.nat_sqrt_le_real_sqrt
  have h2 : Real.sqrt k ≤ Real.sqrt (4 * n) := Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have h3 : Real.sqrt (4 * (n : ℝ)) = 2 * Real.sqrt n := by
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
  linarith

lemma B_log_le (n B : ℕ) (hn : 1 ≤ n) (hB3 : (B + 1) ^ 3 ≤ 48 * n) :
    ((B : ℝ) + 1) * Real.log (n + 1) ≤ 13 * Real.sqrt n := by
  set ℓ := Real.log ((n : ℝ) + 1) with hℓ
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have hℓ6 : ℓ ^ 6 ≤ 720 * ((n : ℝ) + 1) := by
    have := Real.pow_div_factorial_le_exp (x := ℓ) hℓ0 6
    rw [hℓ, Real.exp_log (by linarith)] at this
    have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hf, div_le_iff₀ (by norm_num)] at this
    linarith
  have hB3r : ((B : ℝ) + 1) ^ 3 ≤ 48 * n := by exact_mod_cast hB3
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
  apply le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity)
  have hL : (((B : ℝ) + 1) * ℓ) ^ 6 = (((B : ℝ) + 1) ^ 3) ^ 2 * ℓ ^ 6 := by ring
  have hR : (13 * Real.sqrt n) ^ 6 = 13 ^ 6 * (Real.sqrt n ^ 2) ^ 3 := by ring
  rw [hL, hR, hsq]
  have hb0 : (0 : ℝ) ≤ ((B : ℝ) + 1) ^ 3 := by positivity
  have h1 : (((B : ℝ) + 1) ^ 3) ^ 2 ≤ (48 * (n : ℝ)) ^ 2 := pow_le_pow_left₀ hb0 hB3r 2
  calc (((B : ℝ) + 1) ^ 3) ^ 2 * ℓ ^ 6 ≤ (48 * (n : ℝ)) ^ 2 * (720 * ((n : ℝ) + 1)) :=
        mul_le_mul h1 hℓ6 (by positivity) (by positivity)
    _ ≤ 13 ^ 6 * (n : ℝ) ^ 3 := by nlinarith

end OSeqCount

open Boundless.Problems.Curated.OSequenceCountSqrtGrowth OSeqCount in
theorem BR.solution : Goal := by
  refine ⟨100, by norm_num, ?_⟩
  intro n hn
  have hex : ∃ B, 6 * n < (B + 1) ^ 3 := ⟨6 * n, by have := Nat.le_self_pow (show 3 ≠ 0 by norm_num) (6 * n + 1); omega⟩
  set B := Nat.find hex with hBdef
  have hB : 6 * n < (B + 1) ^ 3 := Nat.find_spec hex
  have hB3 : (B + 1) ^ 3 ≤ 48 * n := by
    rcases Nat.eq_zero_or_pos B with h0 | h0
    · rw [h0]; omega
    · obtain ⟨j, hj⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
      have hmin := Nat.find_min hex (show j < B by omega)
      simp only [not_lt] at hmin
      rw [hj]
      rw [← hj] at hmin ⊢
      nlinarith
  have hnum := num_le n B hB
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set s := Real.sqrt n with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 hn1
  set X : ℝ := ((n : ℝ) + 1) ^ (B + 1) * Real.exp (6 * ((Nat.sqrt (2 * n) : ℝ) + 2)) *
    Real.exp (6 * ((Nat.sqrt (3 * n) : ℝ) + 2)) with hX
  have hLX : (numOSequences n : ℝ) ≤ X := by
    have h1 : (numOSequences n : ℝ) ≤
        ((n + 1) ^ (B + 1) * (W n (2 * n)).card * (W n (3 * n)).card : ℕ) := by
      exact_mod_cast hnum
    refine h1.trans ?_
    push_cast
    apply mul_le_mul (mul_le_mul le_rfl (W_card_le _ _) (by positivity) (by positivity))
      (W_card_le _ _) (by positivity) (by positivity)
  have hX1 : 1 ≤ X := by
    rw [hX]
    have a1 : 1 ≤ ((n : ℝ) + 1) ^ (B + 1) := one_le_pow₀ (by linarith)
    have a2 : 1 ≤ Real.exp (6 * ((Nat.sqrt (2 * n) : ℝ) + 2)) := Real.one_le_exp (by positivity)
    have a3 : 1 ≤ Real.exp (6 * ((Nat.sqrt (3 * n) : ℝ) + 2)) := Real.one_le_exp (by positivity)
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul a1 a2 (by norm_num) (by positivity)) a3 (by norm_num)
          (by positivity)
  have hL0 : (0 : ℝ) ≤ numOSequences n := by positivity
  have hlog : Real.log ((numOSequences n : ℝ) + 1) ≤ Real.log (2 * X) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2 : Real.log (2 * X) = Real.log 2 + (B + 1) * Real.log ((n : ℝ) + 1) +
      6 * ((Nat.sqrt (2 * n) : ℝ) + 2) + 6 * ((Nat.sqrt (3 * n) : ℝ) + 2) := by
    rw [hX, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp, Real.log_exp]
    push_cast; ring
  have e1 := nat_sqrt_le (2 * n) n (by omega)
  have e2 := nat_sqrt_le (3 * n) n (by omega)
  have e3 := B_log_le n B (by omega) hB3
  have e4 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (show (0:ℝ) < 2 by norm_num) (by norm_num); linarith
  rw [hlog2] at hlog
  rw [← hs] at e1 e2 e3
  linarith
