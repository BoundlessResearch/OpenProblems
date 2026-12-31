import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# SE977: Minimal Positive Entropy and Isolation in Binary c-Block-Gluing Subshifts

Source: Svetlana Puzynina and Mathieu Sablik,
"On entropies of block-gluing subshifts", arXiv:2012.09415v1 [math.DS] (Dec 2020),
Abstract and Section 7 (Conjectures 1 and 2).

Let `R_c` be the set of topological entropies of binary 1D `c`-block-gluing subshifts
(`c ≥ 1`). Puzynina and Sablik proved that `R = ⋃_{c ≥ 1} R_c` is dense in `[0, log 2]`,
and that for `c = 1` and `c = 2`, the minimal positive entropy in `R_c` is achieved by
`X_c = SFT(11, 101, ..., 10^{c-1}1)` and is an isolated point of `R_c` (Theorems 1 and 3).

Note: By Proposition 5 and Corollary 1 of the paper, `R_c ⊂ {0} ∪ [(log 2)/(c + 1), log 2]`
already holds for every `c ≥ 1`, so bare non-density of `R_c` is already proved; the
genuinely open conjectures for general `c ≥ 3` are Conjectures 1 and 2 in Section 7:
  - Conjecture 1: The minimal positive entropy in `R_c` is `h(X_c)`.
  - Conjecture 2: `h(X_c)` is an isolated point of `R_c`.
-/

namespace DriveCurated.Batch228.SE977

/-- Language characterization of a nonempty 1D binary subshift `X ⊆ {0, 1}^ℤ`:
    contains the empty word, closed under taking factors (subwords), and every word
    extends on both the left and the right. -/
structure BinarySubshift where
  L : List Bool → Prop
  empty_mem : L []
  factor_closed : ∀ u v w : List Bool, L (u ++ v ++ w) → L v
  left_extend : ∀ u : List Bool, L u → ∃ a : Bool, L (a :: u)
  right_extend : ∀ u : List Bool, L u → ∃ a : Bool, L (u ++ [a])

/-- A binary subshift `S` is `c`-block-gluing (`c ≥ 1`) if any two words `u, v ∈ L_S`
    can be joined by a connecting word `w` of every length `k ≥ c`. -/
def IsBlockGluing (S : BinarySubshift) (c : Nat) : Prop :=
  ∀ u v : List Bool, S.L u → S.L v → ∀ k : Nat, c ≤ k →
    ∃ w : List Bool, w.length = k ∧ S.L (u ++ w ++ v)

/-- Number of length-`n` words in the language of `S`. -/
noncomputable def wordCount (S : BinarySubshift) (n : Nat) : Nat :=
  letI := Classical.decPred S.L
  (Finset.univ.filter (fun w : Fin n → Bool => S.L (List.ofFn w))).card

/-- Topological entropy `h(S) = inf_{n ≥ 1} (log |L_S(n)|) / n` (equal to the limit
    `lim_{n → ∞} (log |L_S(n)|) / n` by submultiplicativity of `|L_S(n)|` and Fekete's lemma). -/
noncomputable def topEntropy (S : BinarySubshift) : ℝ :=
  sInf (Set.range (fun k : Nat => Real.log (wordCount S (k + 1) : ℝ) / ((k + 1 : Nat) : ℝ)))

/-- Language of the SFT `X_c = SFT(11, 101, ..., 10^{c-1}1)`: words in which any two
    occurrences of `true` (`1`) are separated by at least `c` occurrences of `false` (`0`),
    i.e., their indices differ by more than `c`. -/
def XcLang (c : Nat) (w : List Bool) : Prop :=
  ∀ i j : Nat, i < j → j - i ≤ c → ¬ (w[i]? = some true ∧ w[j]? = some true)

/-- The binary `c`-block-gluing SFT `X_c = SFT(11, 101, ..., 10^{c-1}1)`. -/
def Xc (c : Nat) : BinarySubshift where
  L := XcLang c
  empty_mem := by
    intro i j _ _ ⟨h1, _⟩
    simp at h1
  factor_closed := by
    intro u v w h i j hij hdist ⟨hvi, hvj⟩
    have hi : i < v.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hvi
      cases hvi
    have hj : j < v.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hvj
      cases hvj
    have h1 : (u ++ v ++ w)[u.length + i]? = some true := by
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi]
      exact hvi
    have h2 : (u ++ v ++ w)[u.length + j]? = some true := by
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hj]
      exact hvj
    exact h (u.length + i) (u.length + j) (by omega) (by omega) ⟨h1, h2⟩
  left_extend := by
    intro u hu
    refine ⟨false, ?_⟩
    intro i j hij hdist ⟨h1, h2⟩
    cases i with
    | zero => simp at h1
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem?_cons_succ] at h1 h2
        exact hu i' j' (by omega) (by omega) ⟨h1, h2⟩
  right_extend := by
    intro u hu
    refine ⟨false, ?_⟩
    intro i j hij hdist ⟨h1, h2⟩
    by_cases hjlt : j < u.length
    · have hilt : i < u.length := by omega
      rw [List.getElem?_append_left hilt] at h1
      rw [List.getElem?_append_left hjlt] at h2
      exact hu i j hij hdist ⟨h1, h2⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hjlt)] at h2
      rcases eq_or_ne (j - u.length) 0 with h0 | hne
      · simp [h0] at h2
      · rw [List.getElem?_eq_none (by simp; omega)] at h2
        cases h2

/-- Sanity check: For every `c ≥ 1`, `X_c` is genuinely `c`-block-gluing
    (any two words can be glued using `k ≥ c` copies of `false`). -/
theorem sanity_Xc_blockGluing (c : Nat) : IsBlockGluing (Xc c) c := by
  intro u v hu hv k hk
  refine ⟨List.replicate k false, List.length_replicate, ?_⟩
  intro i j hij hdist ⟨h1, h2⟩
  by_cases hj1 : j < u.length
  · have hi1 : i < u.length := by omega
    rw [List.append_assoc, List.getElem?_append_left hi1] at h1
    rw [List.append_assoc, List.getElem?_append_left hj1] at h2
    exact hu i j hij hdist ⟨h1, h2⟩
  · by_cases hj2 : j < u.length + k
    · rw [List.append_assoc, List.getElem?_append_right (Nat.le_of_not_lt hj1),
          List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at h2
      split_ifs at h2; simp at h2
    · by_cases hi1 : i < u.length
      · omega
      · by_cases hi2 : i < u.length + k
        · rw [List.append_assoc, List.getElem?_append_right (Nat.le_of_not_lt hi1),
              List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at h1
          split_ifs at h1; simp at h1
        · rw [List.getElem?_append_right (by simp; omega)] at h1 h2
          simp only [List.length_append, List.length_replicate] at h1 h2
          exact hv (i - (u.length + k)) (j - (u.length + k)) (by omega) (by omega) ⟨h1, h2⟩

/-- **Open Problem SE977** (Puzynina & Sablik `arXiv:2012.09415v1`, Section 7,
    Conjectures 1 and 2):
    For every `c ≥ 1`, (1) `h(X_c)` is the minimal positive entropy among all binary
    `c`-block-gluing subshifts, and (2) `h(X_c)` is an isolated point of `R_c`. -/
def BlockGluingMinimalEntropyConjecture : Prop :=
  ∀ c : Nat, 1 ≤ c →
    (∀ S : BinarySubshift, IsBlockGluing S c → 0 < topEntropy S →
      topEntropy (Xc c) ≤ topEntropy S) ∧
    (∃ δ : ℝ, 0 < δ ∧
      ∀ S : BinarySubshift, IsBlockGluing S c →
        ¬ (topEntropy (Xc c) < topEntropy S ∧ topEntropy S < topEntropy (Xc c) + δ))

end DriveCurated.Batch228.SE977
