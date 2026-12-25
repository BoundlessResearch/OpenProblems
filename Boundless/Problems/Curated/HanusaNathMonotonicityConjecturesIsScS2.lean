/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B161fm-FM518): Hanusa and
Nath's even and odd monotonicity conjectures for self-conjugate core partitions.

Source: C. R. H. Hanusa and R. Nath, "The number of self-conjugate core partitions",
arXiv:1201.6629 (2012), Conjecture 1.1 (Even Monotonicity Conjecture):
"sc_{2t+2}(n) > sc_{2t}(n) for all n ≥ 20 and 6 ≤ 2t ≤ 2⌊n/4⌋ − 4", and Conjecture 1.2 (Odd
Monotonicity Conjecture): "sc_{2t+3}(n) > sc_{2t+1}(n) for all n ≥ 56 and 9 ≤ 2t + 1 ≤ n − 17".
Here `sc_s(n)` is the number of self-conjugate `s`-core partitions of `n`. The paper proves both for
large `t` relative to `n` (Theorems 1.3, 1.4); L. Alpoge (arXiv:1307.0158, Theorem 2) proves that for
each fixed `s ≥ 9` or `s = 6, 8` one has `sc_{s+2}(n) > sc_s(n)` for all `n` large in terms of `s`.
The uniform statements over the stated ranges remain open.

What `Goal` states: the conjunction of Conjectures 1.1 and 1.2, with the exact ranges of the paper.

Modelling choices:
* Partitions are Mathlib's `Nat.Partition n`. For a partition, `colLen p j` is the number of parts
  larger than `j` (the length of column `j` of the Young diagram, columns and rows indexed from `0`),
  and `rowLen p i` is the number of columns of length larger than `i` (the `i`-th largest part).
  The cells are the pairs `(i, j)` with `j < rowLen p i`, and the hook length of a cell is
  `rowLen p i - j + colLen p j - i - 1` (arm + leg + 1).
* A partition is self-conjugate when its row and column lengths agree, and it is an `s`-core when
  no hook length is divisible by `s` (the standard definition, equivalent to having no hook of
  length exactly `s`).
* The excluded small cases are those of the source: monotonicity fails for some small `n`, for
  `(s, s + 2) = (4, 6)` (e.g. `sc_6(15) < sc_4(15)`) and for `(7, 9)` (Alpoge, Theorem 8: infinitely
  many `n` with `sc_9(n) < sc_7(n)`); none of these lies in the ranges below. A scratch enumeration
  with these definitions reproduces the paper's data for `n ≤ 36` (`sc_6(n) = 0` exactly for
  `n ∈ {2, 12, 13}`, `sc_6(15) = 1 < 2 = sc_4(15)`) and finds no violation of Conjecture 1.1 there.
-/
import Mathlib.Combinatorics.Enumerative.Partition.Basic

namespace Boundless.Problems.Curated.SelfConjugateCoreMonotonicity

open Classical

/-- Length of column `j` of the Young diagram of `p`: the number of parts larger than `j`. -/
def colLen {n : ℕ} (p : Nat.Partition n) (j : ℕ) : ℕ :=
  (p.parts.filter (fun r => j < r)).card

/-- Length of row `i` of the Young diagram of `p` (its `i`-th largest part, rows indexed from `0`):
the number of columns of length larger than `i`. -/
noncomputable def rowLen {n : ℕ} (p : Nat.Partition n) (i : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j => i < colLen p j)).card

/-- Hook length of the cell `(i, j)` (meaningful when `j < rowLen p i`): arm + leg + 1. -/
noncomputable def hookLength {n : ℕ} (p : Nat.Partition n) (i j : ℕ) : ℕ :=
  rowLen p i - j + colLen p j - i - 1

/-- `p` is self-conjugate: its Young diagram is symmetric about the main diagonal. -/
def IsSelfConjugate {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ i : ℕ, rowLen p i = colLen p i

/-- `p` is an `s`-core: no cell has hook length divisible by `s`. -/
def IsCore (s : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ i j : ℕ, j < rowLen p i → ¬ s ∣ hookLength p i j

/-- `sc s n`: the number of self-conjugate `s`-core partitions of `n`. -/
noncomputable def sc (s n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n => IsSelfConjugate p ∧ IsCore s p)).card

/-- Hanusa–Nath Conjectures 1.1 and 1.2 (even and odd monotonicity of self-conjugate cores). -/
def Goal : Prop :=
  (∀ n t : ℕ, 20 ≤ n → 6 ≤ 2 * t → 2 * t ≤ 2 * (n / 4) - 4 → sc (2 * t) n < sc (2 * t + 2) n) ∧
  (∀ n t : ℕ, 56 ≤ n → 9 ≤ 2 * t + 1 → 2 * t + 1 ≤ n - 17 →
    sc (2 * t + 1) n < sc (2 * t + 3) n)

end Boundless.Problems.Curated.SelfConjugateCoreMonotonicity
