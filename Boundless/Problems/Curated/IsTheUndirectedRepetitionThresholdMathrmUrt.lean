/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B177ccf-TC966):
is the undirected repetition threshold `URT(k) = (k - 1) / (k - 2)` for every alphabet size
`k ≥ 4`?

Source: James D. Currie and Lucas Mol, "The undirected repetition threshold" (arXiv:1904.10029;
WORDS 2019). Abstract, verbatim: "We conjecture that `URT(k) = (k-1)/(k-2)` for all `k ≥ 4`, and we
confirm this conjecture for `k ∈ {4, 8, 12}`." The lower bound `URT(k) ≥ (k-1)/(k-2)` is proved for
all `k ≥ 4`; the matching upper bound (equality) is conjectured and verified only for finitely many
`k`: `k ∈ {4, 8, 12}` in this paper, extended to `k ∈ {4, …, 21}` in the authors' follow-up "The
undirected repetition threshold and undirected pattern avoidance" (arXiv:2006.07474). The general
case is open.

Authors: the paper is by Currie and Mol only (two authors).

What `Goal` states: the construction (upper-bound) direction of the conjecture, which is the open
content. For every `k ≥ 4` and every rational exponent `a / b` strictly above `(k-1)/(k-2)` (encoded
`a * (k - 2) > b * (k - 1)` with `b ≥ 1`), there is an infinite `k`-ary word `W : ℕ → Fin k` none of
whose finite factors (length `≥ 2`) is an undirected `(a/b)`-power. Avoiding all exponents above the
threshold is exactly `URT(k) ≤ (k-1)/(k-2)`, which together with the known lower bound gives the
conjectured equality.

Formalisation choices:
* An undirected `r`-power (`1 < r ≤ 2`) is a word `xyx'` with `x'` equal to `x` or its reverse
  `xᴿ` and `|xyx'| / |xy| = r`. `IsOrdinaryPower num den w` captures the `x' = x` case (period
  `p`, length bound `|w| * den ≥ p * num`); `IsReversePower num den w` captures `x' = xᴿ` (prefix
  of length `q` equal to the reversed length-`q` suffix, bound `|w| * den ≥ (|w| - q) * num`).
  `IsUndirectedPower` is their disjunction.
* `FactorOf W start len` is the length-`len` factor of `W` starting at `start`.
* The threshold comparison `a / b > (k-1)/(k-2)` is written over ℕ as `a * (k - 2) > b * (k - 1)`
  (valid for `k ≥ 4`, where `k - 2 ≥ 2`); the factor-length guard `len ≥ 2` excludes the trivial
  one-letter / empty factors.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range

namespace Boundless.Problems.Curated.UndirectedRepetitionThreshold

/-- A finite word over a `k`-letter alphabet `Fin k`. -/
abbrev Word (k : Nat) := List (Fin k)

/-- An *ordinary* `r`-power (`r = num / den > 1`) is a nonempty word `w` of length `L` with
    period `p ≥ 1` (`p < L`) such that `w[i] = w[i + p]` for all `i + p < L` and `L * den ≥ p * num`. -/
def IsOrdinaryPower {k : Nat} (num den : Nat) (w : Word k) : Prop :=
  ∃ p : Nat, p ≥ 1 ∧ p < w.length ∧ w.length * den ≥ p * num ∧
    ∀ i : Nat, (hi : i + p < w.length) →
      w.get ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i p) hi⟩ = w.get ⟨i + p, hi⟩

/-- A *reverse* `r`-power (`w = x y xᴿ`) is a nonempty word `w` of length `L` with prefix `x`
    of length `q ≥ 1` (`2 * q ≤ L`) such that the suffix of length `q` equals `x.reverse`
    and `L * den ≥ (L - q) * num` (exponent `|xyxᴿ| / |xy| ≥ num / den`). -/
def IsReversePower {k : Nat} (num den : Nat) (w : Word k) : Prop :=
  ∃ (q : Nat) (_hq1 : q ≥ 1) (_hq2 : 2 * q ≤ w.length),
    w.length * den ≥ (w.length - q) * num ∧
    ∀ i : Nat, (hi : i < q) →
      w.get ⟨i, by omega⟩ = w.get ⟨w.length - 1 - i, by omega⟩

/-- A word `w` is an *undirected* `(num / den)`-power if it is an ordinary or reverse
    `(num / den)`-power. -/
def IsUndirectedPower {k : Nat} (num den : Nat) (w : Word k) : Prop :=
  IsOrdinaryPower num den w ∨ IsReversePower num den w

/-- The length-`len` contiguous factor of the infinite word `W` starting at position `start`. -/
def FactorOf {k : Nat} (W : Nat → Fin k) (start len : Nat) : Word k :=
  (List.range len).map (fun i => W (start + i))

/-- **TC966 (Currie, Mol, "The undirected repetition threshold", WORDS 2019, arXiv:1904.10029)**:
    for every alphabet size `k ≥ 4`, the undirected repetition threshold satisfies
    `URT(k) = (k - 1) / (k - 2)`. Since `URT(k) ≥ (k - 1) / (k - 2)` is already proved, the open
    content is the construction direction: for every `k ≥ 4` and every rational exponent `a / b`
    strictly above `(k - 1) / (k - 2)`, there exists an infinite `k`-ary word avoiding all
    undirected `(a / b)`-powers (every factor of length `≥ 2`). -/
def Goal : Prop :=
  ∀ k : Nat, k ≥ 4 →
    ∀ (a b : Nat), b ≥ 1 → a * (k - 2) > b * (k - 1) →
      ∃ W : Nat → Fin k,
        ∀ (start len : Nat), len ≥ 2 → ¬ IsUndirectedPower a b (FactorOf W start len)

end Boundless.Problems.Curated.UndirectedRepetitionThreshold
