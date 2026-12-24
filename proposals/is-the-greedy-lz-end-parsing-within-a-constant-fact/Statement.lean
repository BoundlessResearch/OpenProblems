/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B149db-DB741): is the greedy
LZ-End parsing within a constant factor of an optimal LZ-End parsing?

Source: Hideo Bannai, Mitsuru Funakoshi, Kazuhiro Kurita, Yuto Nakashima, Kazuhisa Seto and
Takeaki Uno, "Optimal LZ-End parsing is hard", CPM 2023, LIPIcs 259, 3:1–3:11
(arXiv:2302.02586). Definition 1: in the (greedy) LZ-End parsing `q₁, …, q_z` each phrase is
"either a singleton which is the leftmost occurrence of the symbol or the longest prefix of
qᵢ ⋯ q_z which occurs as a suffix of q₁ ⋯ qⱼ for some j < i"; an optimal LZ-End parsing drops
"longest" and minimises the number of phrases. They show that computing it is NP-hard and that
`z_e / z_end` can approach 2. Conclusion: "We conjecture that there exists a constant upper bound
(i.e., ze/zend ≤ c for any strings where c is a constant)."

What `Goal` states: there is a constant `c ≥ 1` such that for every nonempty string `w` over `ℕ`,
the number of phrases of the greedy LZ-End parsing of `w` is at most `c` times the minimum number
of phrases of an LZ-End-like parsing of `w`.

Modelling choices:
* Phrases are given by their lengths (all `≥ 1`, summing to `|w|`); `phraseEnd lens j` is the end
  of the `j`-th phrase. Phrase `i` (0-based), starting at `l`, is admissible if it is a single
  symbol whose value does not occur in `w[0..l)` (leftmost occurrence), or if it equals the
  length-`len` suffix of `w[0..p_j)` for some earlier phrase boundary `p_j`, `1 ≤ j ≤ i`. This
  is the paper's definition (the variant without an explicit trailing symbol, used in the paper;
  the original Kreft–Navarro version appends a symbol to each phrase).
* Greedy: an admissible parsing in which no phrase can be replaced by a longer admissible copy
  from the same start (the greedy parsing is unique, since the phrases are determined left to
  right). A leftmost-occurrence symbol has no earlier copy, so the two alternatives never clash.
* `c` is a natural number; this is no restriction for a constant upper bound.
Checks: not trivially true (`c` must not depend on `w`); not a known theorem (only the lower
bound 2 is known); the empty string is excluded (both counts are 0 there anyway).
-/
import Mathlib.Data.List.Basic

namespace Boundless.Problems.Curated.GreedyLzEndConstantFactor

/-- The factor `w[l..r)`. -/
def slice (w : List Nat) (l r : Nat) : List Nat := (w.drop l).take (r - l)

/-- End position of the first `j` phrases. -/
def phraseEnd (lens : List Nat) (j : Nat) : Nat := (lens.take j).sum

/-- The factor of length `len` at `l` equals a suffix of `w[0..p_j)` for an earlier boundary. -/
def IsEndCopy (w lens : List Nat) (i l len : Nat) : Prop :=
  1 ≤ len ∧ l + len ≤ w.length ∧
    ∃ j, 1 ≤ j ∧ j ≤ i ∧ len ≤ phraseEnd lens j ∧
      slice w (phraseEnd lens j - len) (phraseEnd lens j) = slice w l (l + len)

/-- An LZ-End-like parsing of `w` (not necessarily greedy). -/
def IsLzEndParsing (w lens : List Nat) : Prop :=
  (∀ len ∈ lens, 1 ≤ len) ∧ lens.sum = w.length ∧
    ∀ (i : Nat) (hi : i < lens.length),
      (lens[i] = 1 ∧ w.getD (phraseEnd lens i) 0 ∉ w.take (phraseEnd lens i)) ∨
        IsEndCopy w lens i (phraseEnd lens i) lens[i]

/-- The greedy LZ-End parsing: every phrase is the longest admissible copy. -/
def IsGreedyLzEnd (w lens : List Nat) : Prop :=
  IsLzEndParsing w lens ∧
    ∀ (i : Nat) (hi : i < lens.length) (len : Nat), lens[i] < len →
      ¬ IsEndCopy w lens i (phraseEnd lens i) len

/-- `z` is the optimal LZ-End size of `w`. -/
def IsOptimalLzEndSize (w : List Nat) (z : Nat) : Prop :=
  (∃ lens, IsLzEndParsing w lens ∧ lens.length = z) ∧
    ∀ lens, IsLzEndParsing w lens → z ≤ lens.length

/-- Greedy LZ-End is a constant-factor approximation of optimal LZ-End. -/
def Goal : Prop :=
  ∃ c : Nat, 1 ≤ c ∧ ∀ (w lens : List Nat) (z : Nat), 1 ≤ w.length →
    IsGreedyLzEnd w lens → IsOptimalLzEndSize w z → lens.length ≤ c * z

end Boundless.Problems.Curated.GreedyLzEndConstantFactor
