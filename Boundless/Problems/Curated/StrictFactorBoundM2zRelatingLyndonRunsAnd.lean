/-!
# DB1102 — Strict Factor Bound `m < 2z` Relating Lyndon Runs and Overlapping LZ77 Factorizations

Primary Source:
  Yuki Urabe, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, and Masayuki Takeda,
  "On the Size of Overlapping Lempel-Ziv and Lyndon Factorizations",
  30th Annual Symposium on Combinatorial Pattern Matching (CPM 2019),
  LIPIcs Vol. 128, Article 29, pp. 29:1–29:11, DOI: 10.4230/LIPIcs.CPM.2019.29,
  Section 2 (pp. 29:2–29:3) & Section 5 (p. 29:10).
  URL: https://drops.dagstuhl.de/storage/00lipics/lipics-vol128-cpm2019/LIPIcs.CPM.2019.29/LIPIcs.CPM.2019.29.pdf

Verbatim open quote (Section 5, p. 29:10):
  "Finally, we conjecture that the inequality m < 2z holds for any string."

Preceding sentence (Section 5, p. 29:10):
  "One of the interesting open questions is whether there exists a better bound."

Context:
  - By the Chen-Fox-Lyndon theorem, every non-empty string `w` has a unique Lyndon
    factorization `f_1^{e_1} ··· f_m^{e_m}` where each `f_i` is a Lyndon word,
    `e_i ≥ 1`, and `f_1 ≻ f_2 ≻ ··· ≻ f_m` strictly (`runsStrictlyDecr`). The size
    `m` of the Lyndon factorization is the number of Lyndon runs `F_i = f_i^{e_i}`.
  - The overlapping Lempel-Ziv factorization (`LZ77`) of `w` parses `w = p_1 ··· p_z`
    greedily: each phrase `p_i` is either a single character not appearing in
    `p_1 ··· p_{i-1}`, or the longest prefix of `p_i ··· p_z` that has another
    occurrence beginning strictly to the left of `p_i`.
  - Kärkkäinen et al. (STACS 2017) proved `m < 2 * z_no` for the non-overlapping
    variant `z_no`; Urabe et al. (CPM 2019, Theorem 1) proved `m < 4z` for overlapping
    `z` and conjectured the tighter bound `m < 2z`.

Formalization notes (zero-import standalone Lean 4 `v4.36.0`):
  - Fixes Batch 270 `Domain5_DatabasesDMIR.lean`, which used non-strict `lexLe` over
    ungrouped `List (List Nat)` factors (falsified on `s = [0, 0, 0, 0]`, giving
    `4 < 2 * 2`) and omitted the leftmost-occurrence / greedy maximality clauses of
    overlapping LZ77.
  - Represents Lyndon runs explicitly as `List (List Nat × Nat)` (`(base, exponent)`)
    with strict lexicographic decrease `lexLt f_{i+1} f_i = true` between adjacent
    runs, and formalizes exact greedy overlapping LZ77 via `IsOverlappingLZ77`.
  - Non-vacuity sanity witnesses `db1102_sanity_aba` (`[0, 1, 0]`, `m = 2 < 2 * 3`)
    and `db1102_sanity_a4` (`[0, 0, 0, 0]`, `m = 1 < 2 * 2`) verify both definitions.
-/

namespace DriveCurated.Batch270.DB1102

/-- Strict lexicographical order on strings over `Nat`: `x ≺ y` iff either `x` is
    a proper prefix of `y` or `x[k] < y[k]` at the first differing position `k`. -/
def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if a = b then lexLt as bs
    else false

/-- A non-empty string `w` is a Lyndon word if it is strictly smaller than all of its
    non-empty proper suffixes. -/
def IsLyndonWord (w : List Nat) : Prop :=
  w.length ≥ 1 ∧
  ∀ k : Nat, 1 ≤ k → k < w.length → lexLt w (w.drop k) = true

/-- `k`-fold repetition `w^k` of a string `w`. -/
def repeatWord (w : List Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => w ++ repeatWord w k

/-- Concatenation of a list of `(base, exponent)` Lyndon runs `f_1^{e_1} ··· f_m^{e_m}`. -/
def concatRuns : List (List Nat × Nat) → List Nat
  | [] => []
  | (f, e) :: rs => repeatWord f e ++ concatRuns rs

/-- adjacent Lyndon bases are strictly decreasing (`f_1 ≻ f_2 ≻ ... ≻ f_m`,
    equivalently `lexLt f_{i+1} f_i = true`). -/
def runsStrictlyDecr : List (List Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | (f₁, _) :: (f₂, e₂) :: rest =>
    lexLt f₂ f₁ && runsStrictlyDecr ((f₂, e₂) :: rest)

/-- Lyndon run factorization of `s` of size `m = R.length`. -/
def IsLyndonRunFactorization (s : List Nat) (R : List (List Nat × Nat)) : Prop :=
  concatRuns R = s ∧
  (∀ r : List Nat × Nat, r ∈ R → IsLyndonWord r.1 ∧ r.2 ≥ 1) ∧
  runsStrictlyDecr R = true

/-- Concatenation of LZ77 phrases. -/
def flattenWords : List (List Nat) → List Nat
  | [] => []
  | f :: fs => f ++ flattenWords fs

/-- The prefix of length `len` starting at `pos` in `s` has an earlier (possibly
    overlapping) occurrence beginning at some index `p < pos`. -/
def HasEarlierOcc (s : List Nat) (pos len : Nat) : Prop :=
  ∃ p : Nat, p < pos ∧ (s.drop p).take len = (s.drop pos).take len

/-- Inductive suffix condition for greedy overlapping LZ77 starting at index `pos`:
    each phrase `f` is non-empty, matches `s` at `pos`, and either represents a single
    fresh character not occurring before `pos`, or is the longest prefix of `s.drop pos`
    with an earlier occurrence beginning strictly before `pos`. -/
def IsLZ77Suffix (s : List Nat) (pos : Nat) : List (List Nat) → Prop
  | [] => pos = s.length
  | f :: rest =>
    f.length ≥ 1 ∧
    (s.drop pos).take f.length = f ∧
    (
      (¬ HasEarlierOcc s pos 1 ∧ f.length = 1) ∨
      (HasEarlierOcc s pos f.length ∧
        ∀ len : Nat, f.length < len → pos + len ≤ s.length → ¬ HasEarlierOcc s pos len)
    ) ∧
    IsLZ77Suffix s (pos + f.length) rest

/-- Exact overlapping Lempel-Ziv (LZ77) factorization `Z` of `s` of size `z = Z.length`. -/
def IsOverlappingLZ77 (s : List Nat) (Z : List (List Nat)) : Prop :=
  flattenWords Z = s ∧ IsLZ77Suffix s 0 Z

/-- Open Problem DB1102 (Urabe, Nakashima, Inenaga, Bannai & Takeda, CPM 2019, Section 5):
    For every non-empty string `s`, let `m` be the number of Lyndon runs in its Lyndon
    factorization `f_1^{e_1} ··· f_m^{e_m}` and `z` be the size of its overlapping
    Lempel-Ziv (LZ77) factorization. Does `m < 2 * z` always hold? -/
def DB1102_LyndonRunsLtTwiceOverlappingLZ77 : Prop :=
  ∀ (s : List Nat) (R : List (List Nat × Nat)) (Z : List (List Nat)),
    s.length ≥ 1 →
    IsLyndonRunFactorization s R →
    IsOverlappingLZ77 s Z →
    R.length < 2 * Z.length

-- =========================================================================
-- Sanity Witnesses
-- =========================================================================

theorem lyndon_single (a : Nat) : IsLyndonWord [a] := by
  refine ⟨Nat.le_refl 1, fun k _ hk => ?_⟩
  change k < 1 at hk
  omega

theorem lyndon_zero_one : IsLyndonWord [0, 1] := by
  refine ⟨Nat.le_succ 1, fun k hk1 hk2 => ?_⟩
  change k < 2 at hk2
  have hk : k = 1 := by omega
  subst hk
  rfl

/-- Witness on `s = [0, 1, 0]` (`aba`): Lyndon runs `[([0, 1], 1), ([0], 1)]` (`m = 2`)
    and overlapping LZ77 `[[0], [1], [0]]` (`z = 3`), satisfying `2 < 2 * 3`. -/
theorem db1102_sanity_aba :
    IsLyndonRunFactorization [0, 1, 0] [([0, 1], 1), ([0], 1)] ∧
    IsOverlappingLZ77 [0, 1, 0] [[0], [1], [0]] ∧
    ([([0, 1], 1), ([0], 1)] : List (List Nat × Nat)).length <
      2 * ([[0], [1], [0]] : List (List Nat)).length := by
  refine ⟨⟨rfl, ?_, rfl⟩, ⟨rfl, ?_⟩, by decide⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨lyndon_zero_one, Nat.le_refl 1⟩
    · exact ⟨lyndon_single 0, Nat.le_refl 1⟩
  · refine ⟨Nat.le_refl 1, rfl, Or.inl ⟨?_, rfl⟩, ?_⟩
    · rintro ⟨p, hp, _⟩
      exact absurd hp (Nat.not_lt_zero p)
    · refine ⟨Nat.le_refl 1, rfl, Or.inl ⟨?_, rfl⟩, ?_⟩
      · rintro ⟨p, hp, heq⟩
        change p < 1 at hp
        have hp0 : p = 0 := by omega
        subst hp0
        change ([0] : List Nat) = [1] at heq
        have hne : ([0] : List Nat) ≠ [1] := by decide
        exact hne heq
      · refine ⟨Nat.le_refl 1, rfl, Or.inr ⟨⟨0, Nat.zero_lt_succ 1, rfl⟩, ?_⟩, rfl⟩
        intro len hlen1 hlen2
        change 1 < len at hlen1
        change 2 + len ≤ 3 at hlen2
        omega

/-- Witness on `s = [0, 0, 0, 0]` (`aaaa`): Lyndon run `[([0], 4)]` (`m = 1`) and
    greedy overlapping LZ77 `[[0], [0, 0, 0]]` (`z = 2`), satisfying `1 < 2 * 2`. -/
theorem db1102_sanity_a4 :
    IsLyndonRunFactorization [0, 0, 0, 0] [([0], 4)] ∧
    IsOverlappingLZ77 [0, 0, 0, 0] [[0], [0, 0, 0]] ∧
    ([([0], 4)] : List (List Nat × Nat)).length <
      2 * ([[0], [0, 0, 0]] : List (List Nat)).length := by
  refine ⟨⟨rfl, ?_, rfl⟩, ⟨rfl, ?_⟩, by decide⟩
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨lyndon_single 0, by decide⟩
  · refine ⟨Nat.le_refl 1, rfl, Or.inl ⟨?_, rfl⟩, ?_⟩
    · rintro ⟨p, hp, _⟩
      exact absurd hp (Nat.not_lt_zero p)
    · refine ⟨by decide, rfl, Or.inr ⟨⟨0, Nat.zero_lt_one, rfl⟩, ?_⟩, rfl⟩
      intro len hlen1 hlen2
      change 3 < len at hlen1
      change 1 + len ≤ 4 at hlen2
      omega

end DriveCurated.Batch270.DB1102
