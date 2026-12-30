import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.NormNum

/-!
# SE961: Repetition Threshold for Rich Words Over Alphabets of Size at Least Five

Primary source:
  Ľubomíra Dvořáková, Lucas Mol, and Edita Pelantová,
  "An automated approach to structure theorems for minimally repetitive rich words",
  arXiv:2611.13676v1 [math.CO] (10 Nov 2026), Section 1, Conjecture 1.1.
  URL: https://arxiv.org/abs/2611.13676

Earlier foundational and resolved cases:
  - `k = 2`: James D. Currie, Lucas Mol, and Narad Rampersad,
    "The repetition threshold for binary rich words", DMTCS 22:1 #6 (2020),
    arXiv:1908.03169v4 (v4 6 Feb 2020), establishing `RRT(2) = 2 + √2 / 2`.
  - `k = 3`: James D. Currie, Lucas Mol, and Jarkko Peltomäki,
    "The repetition threshold for ternary rich words", EJC 32(2) #P2.55 (2025),
    arXiv:2409.12068v2 (v2 30 May 2025), establishing `RRT(3) = 1 + 1 / (3 - μ) ≈ 2.25876324`.
  - Limit and conjecture formulation: Ľubomíra Dvořáková and Edita Pelantová,
    "The limit of repetition thresholds of rich sequences", arXiv:2509.06104 (Sep 2025 / EJC 2026),
    proving `lim_{k → ∞} RT(𝒞_k) = 2` and conjecturing `RT(𝒞_k) = E*(u_{2k - 1})`.
  - `k = 4`: `arXiv:2611.13676v1` proves `RT(𝒞_4) = E*(u_7) ≈ 2.1197196907`, leaving `k ≥ 5` open.

Formalization notes:
  - `phiLetter m hm` and `phi m hm` define the explicit morphism `φ_m` on `Fin m` (`m ≥ 1`):
    `φ_m(i) = 0 (i + 1)` for `i ≤ m - 2`, and `φ_m(m - 1) = 0 (m - 1) (m - 1)`.
  - `iteratePhi_seed_length_gt` proves `n < (iteratePhi m hm (n + 1) [⟨0, hm⟩]).length`, making
    the fixed-point infinite word `uWord m hm : ℕ → Fin m` total without any fallback value, and
    `iteratePhi_prefix_succ` verifies prefix stabilization along `φ_m^t(0)`.
  - `IsRichWord` requires the `Finset` of distinct nonempty palindromic factors of `w` to have
    cardinality `w.length` (equivalently `w.length + 1` including the empty word).
  - `repThresholdRich k` is the infimum of exponents `t : ℝ` avoided by some infinite `k`-ary
    rich word (`AvoidsFracPower t W`).
  - `asympCritExp W` formalizes the asymptotic critical exponent `E*(W) = limsup_{n → ∞} maxExpFromLen W n`
    via `Filter.limsup` over `Filter.atTop`.
  - `RichWordRepetitionThresholdConjecture` formalizes Conjecture 1.1 of `arXiv:2611.13676v1`
    for all remaining open alphabet sizes `k ≥ 5`: `repThresholdRich k = asympCritExp (uWord (2 * k - 1) _)`.
-/

namespace DriveCurated.Batch223.SE961

/-! ### Morphism `φ_m` and Fixed-Point Infinite Word `u_m` (`arXiv:2611.13676v1`) -/

/-- Letter image of `φ_m` for `m ≥ 1`: `i ↦ 0 (i + 1)` if `i + 1 < m`, and `(m - 1) ↦ 0 (m - 1) (m - 1)`. -/
def phiLetter (m : ℕ) (hm : 0 < m) (a : Fin m) : List (Fin m) :=
  if h : a.val + 1 < m then [⟨0, hm⟩, ⟨a.val + 1, h⟩] else [⟨0, hm⟩, a, a]

/-- Morphism `φ_m : (Fin m)* → (Fin m)*` extended homomorphically to finite words. -/
def phi (m : ℕ) (hm : 0 < m) : List (Fin m) → List (Fin m)
  | [] => []
  | a :: as => phiLetter m hm a ++ phi m hm as

/-- `t`-fold iteration of `φ_m` starting from finite word `w`. -/
def iteratePhi (m : ℕ) (hm : 0 < m) : ℕ → List (Fin m) → List (Fin m)
  | 0, w => w
  | t + 1, w => iteratePhi m hm t (phi m hm w)

theorem phiLetter_length_ge (m : ℕ) (hm : 0 < m) (a : Fin m) :
    2 ≤ (phiLetter m hm a).length := by
  unfold phiLetter
  split_ifs <;> simp

theorem phi_length_ge (m : ℕ) (hm : 0 < m) (w : List (Fin m)) :
    2 * w.length ≤ (phi m hm w).length := by
  induction w with
  | nil =>
      simp [phi]
  | cons a as ih =>
      simp only [phi, List.length_append, List.length_cons]
      have h := phiLetter_length_ge m hm a
      omega

theorem iteratePhi_length_ge (m : ℕ) (hm : 0 < m) (t : ℕ) :
    ∀ w : List (Fin m), 2 ^ t * w.length ≤ (iteratePhi m hm t w).length := by
  induction t with
  | zero =>
      intro w
      simp [iteratePhi]
  | succ t ih =>
      intro w
      simp only [iteratePhi]
      have h1 := ih (phi m hm w)
      have h2 := phi_length_ge m hm w
      have h3 : 2 ^ t * (2 * w.length) ≤ 2 ^ t * (phi m hm w).length :=
        Nat.mul_le_mul_left (2 ^ t) h2
      rw [Nat.pow_succ, Nat.mul_assoc]
      exact Nat.le_trans h3 h1

theorem lt_two_pow_succ (n : ℕ) : n < 2 ^ (n + 1) := by
  induction n with
  | zero =>
      decide
  | succ n ih =>
      rw [Nat.pow_succ]
      omega

theorem iteratePhi_seed_length_gt (m : ℕ) (hm : 0 < m) (n : ℕ) :
    n < (iteratePhi m hm (n + 1) [⟨0, hm⟩]).length := by
  have h1 : n < 2 ^ (n + 1) := lt_two_pow_succ n
  have h2 := iteratePhi_length_ge m hm (n + 1) [⟨0, hm⟩]
  simp only [List.length_singleton, Nat.mul_one] at h2
  exact Nat.lt_of_lt_of_le h1 h2

/-- Word-prefix relation `u` is a prefix of `v`. -/
def IsListPrefix {α : Type*} (u v : List α) : Prop :=
  ∃ tail : List α, v = u ++ tail

theorem phi_append (m : ℕ) (hm : 0 < m) (u v : List (Fin m)) :
    phi m hm (u ++ v) = phi m hm u ++ phi m hm v := by
  induction u with
  | nil =>
      rfl
  | cons a as ih =>
      simp only [List.cons_append, phi, ih, List.append_assoc]

theorem phi_prefix (m : ℕ) (hm : 0 < m) {u v : List (Fin m)} (h : IsListPrefix u v) :
    IsListPrefix (phi m hm u) (phi m hm v) := by
  rcases h with ⟨tail, rfl⟩
  exact ⟨phi m hm tail, phi_append m hm u tail⟩

theorem seed_prefix_phi_seed (m : ℕ) (hm : 0 < m) :
    IsListPrefix [⟨0, hm⟩] (phi m hm [⟨0, hm⟩]) := by
  unfold IsListPrefix phi phiLetter
  split_ifs with h
  · exact ⟨[⟨(⟨0, hm⟩ : Fin m).val + 1, h⟩], by simp [phi]⟩
  · exact ⟨[⟨0, hm⟩, ⟨0, hm⟩], by simp [phi]⟩

theorem iteratePhi_succ_eq (m : ℕ) (hm : 0 < m) (t : ℕ) :
    ∀ w : List (Fin m), iteratePhi m hm (t + 1) w = phi m hm (iteratePhi m hm t w) := by
  induction t with
  | zero =>
      intro w
      rfl
  | succ t ih =>
      intro w
      exact ih (phi m hm w)

theorem iteratePhi_prefix_succ (m : ℕ) (hm : 0 < m) (t : ℕ) :
    IsListPrefix (iteratePhi m hm t [⟨0, hm⟩]) (iteratePhi m hm (t + 1) [⟨0, hm⟩]) := by
  induction t with
  | zero =>
      exact seed_prefix_phi_seed m hm
  | succ t ih =>
      conv_lhs => rw [iteratePhi_succ_eq m hm t]
      conv_rhs => rw [iteratePhi_succ_eq m hm (t + 1)]
      exact phi_prefix m hm ih

/-- Total infinite fixed-point word `u_m = lim_{t → ∞} φ_m^t(0) : ℕ → Fin m`. -/
def uWord (m : ℕ) (hm : 0 < m) (n : ℕ) : Fin m :=
  (iteratePhi m hm (n + 1) [⟨0, hm⟩])[n]'(iteratePhi_seed_length_gt m hm n)

/-! ### Palindrome-Rich Words (`arXiv:1908.03169v4`, `arXiv:2611.13676v1`) -/

/-- Contiguous factor of `w` starting at index `i` of length at most `len`. -/
def listFactor {α : Type*} (w : List α) (i len : ℕ) : List α :=
  (w.drop i).take len

/-- Finite set of all distinct nonempty palindromic factors of a finite word `w : List (Fin k)`. -/
def nonemptyPalFactors {k : ℕ} (w : List (Fin k)) : Finset (List (Fin k)) :=
  ((Finset.range (w.length + 1)).biUnion fun i =>
    (Finset.range (w.length + 1)).image fun len => listFactor w i len).filter
    (fun u => u ≠ [] ∧ u = u.reverse)

/-- A finite word `w` is rich iff the number of distinct nonempty palindromic factors equals `w.length`
(equivalently `w.length + 1` including the empty word). -/
def IsRichWord {k : ℕ} (w : List (Fin k)) : Prop :=
  (nonemptyPalFactors w).card = w.length

/-- Contiguous factor of length `len` starting at index `s` in an infinite word `W`. -/
def infFactor {k : ℕ} (W : ℕ → Fin k) (s len : ℕ) : List (Fin k) :=
  (List.range len).map (fun i => W (s + i))

/-- An infinite word `W` is rich iff all of its finite factors are rich. -/
def IsRichInfWord {k : ℕ} (W : ℕ → Fin k) : Prop :=
  ∀ s len : ℕ, IsRichWord (infFactor W s len)

/-! ### Repetition Threshold and Asymptotic Critical Exponent (`Conjecture 1.1`) -/

/-- `W` contains a factor of length `L` and period `p` (`1 ≤ p ≤ L`). -/
def HasFactorAtPeriodLen {k : ℕ} (W : ℕ → Fin k) (p L : ℕ) : Prop :=
  1 ≤ p ∧ p ≤ L ∧
    ∃ s : ℕ, ∀ i : ℕ, i + p < L → W (s + i) = W (s + i + p)

/-- `W` avoids fractional `t`-powers: every factor of length `L` and period `p` satisfies `L / p < t`. -/
def AvoidsFracPower (t : ℝ) {k : ℕ} (W : ℕ → Fin k) : Prop :=
  ∀ p L : ℕ, HasFactorAtPeriodLen W p L → (L : ℝ) < t * (p : ℝ)

/-- Repetition threshold `RT(𝒞_k)` for infinite `k`-ary rich words. -/
noncomputable def repThresholdRich (k : ℕ) : ℝ :=
  sInf { t : ℝ | ∃ W : ℕ → Fin k, IsRichInfWord W ∧ AvoidsFracPower t W }

/-- Supremum exponent `L / p` over all factors of `W` of length `L ≥ n`. -/
noncomputable def maxExpFromLen {k : ℕ} (W : ℕ → Fin k) (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ p L : ℕ, n ≤ L ∧ HasFactorAtPeriodLen W p L ∧ r = (L : ℝ) / (p : ℝ) }

/-- Asymptotic critical exponent `E*(W) = limsup_{n → ∞} maxExpFromLen W n`. -/
noncomputable def asympCritExp {k : ℕ} (W : ℕ → Fin k) : ℝ :=
  Filter.limsup (maxExpFromLen W) Filter.atTop

/-- Target open conjecture (`arXiv:2611.13676v1`, Conjecture 1.1 for open cases `k ≥ 5`):
For every alphabet size `k ≥ 5`, the repetition threshold of `k`-ary rich words equals the
asymptotic critical exponent `E*(u_{2k - 1})`. -/
def RichWordRepetitionThresholdConjecture : Prop :=
  ∀ (k : ℕ) (_hk : 5 ≤ k), repThresholdRich k = asympCritExp (uWord (2 * k - 1) (by omega))

/-! ### Sanity Theorems -/

/-- The ternary word `010` is rich (distinct nonempty palindromic factors `{0, 1, 010}`). -/
theorem richWord_ternary_010 : IsRichWord ([0, 1, 0] : List (Fin 3)) := by
  have heq : nonemptyPalFactors ([0, 1, 0] : List (Fin 3)) = {[0], [1], [0, 1, 0]} := by
    ext u
    simp only [nonemptyPalFactors, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, List.length_cons,
      List.length_nil]
    constructor
    · rintro ⟨⟨i, hi, len, hlen, rfl⟩, hne, hpal⟩
      rcases i with _ | _ | _ | _ | i <;> try omega
      all_goals (rcases len with _ | _ | _ | _ | len <;> try omega)
      all_goals (
        first
        | exact absurd hne (by decide)
        | exact absurd hpal (by decide)
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, by decide, 1, by decide, rfl⟩, by decide, by decide⟩
      · exact ⟨⟨1, by decide, 1, by decide, rfl⟩, by decide, by decide⟩
      · exact ⟨⟨0, by decide, 3, by decide, rfl⟩, by decide, by decide⟩
  rw [IsRichWord, heq]
  have hn1 : ([0] : List (Fin 3)) ∉ ({[1], [0, 1, 0]} : Finset (List (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    decide
  have hn2 : ([1] : List (Fin 3)) ∉ ({[0, 1, 0]} : Finset (List (Fin 3))) := by
    simp only [Finset.mem_singleton]
    decide
  rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2, Finset.card_singleton]
  rfl

/-- The ternary word `0120` is not rich (only 3 distinct nonempty palindromic factors `{0, 1, 2}` for length 4). -/
theorem not_richWord_ternary_0120 : ¬ IsRichWord ([0, 1, 2, 0] : List (Fin 3)) := by
  have heq : nonemptyPalFactors ([0, 1, 2, 0] : List (Fin 3)) = {[0], [1], [2]} := by
    ext u
    simp only [nonemptyPalFactors, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, List.length_cons,
      List.length_nil]
    constructor
    · rintro ⟨⟨i, hi, len, hlen, rfl⟩, hne, hpal⟩
      rcases i with _ | _ | _ | _ | _ | i <;> try omega
      all_goals (rcases len with _ | _ | _ | _ | _ | len <;> try omega)
      all_goals (
        first
        | exact absurd hne (by decide)
        | exact absurd hpal (by decide)
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, by decide, 1, by decide, rfl⟩, by decide, by decide⟩
      · exact ⟨⟨1, by decide, 1, by decide, rfl⟩, by decide, by decide⟩
      · exact ⟨⟨2, by decide, 1, by decide, rfl⟩, by decide, by decide⟩
  intro hrich
  rw [IsRichWord, heq] at hrich
  have hn1 : ([0] : List (Fin 3)) ∉ ({[1], [2]} : Finset (List (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    decide
  have hn2 : ([1] : List (Fin 3)) ∉ ({[2]} : Finset (List (Fin 3))) := by
    simp only [Finset.mem_singleton]
    decide
  rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2, Finset.card_singleton] at hrich
  simp only [List.length_cons, List.length_nil] at hrich
  omega

end DriveCurated.Batch223.SE961
