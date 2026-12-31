import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.NormNum

/-!
# FM556: Necessity of Konieczny's Structural Condition for Noncorrelated Binary Pattern Sequences

Primary source:
  Jakub Konieczny,
  "Algorithmic classification of noncorrelated binary pattern sequences",
  arXiv:1905.03283v3 [math.NT] (August 22, 2021), Section 1, Theorem C and Conjecture 1.1;
  Section 2.1 (definitions of overlapping pattern counts `#(v, w)`, `#(v, n)`, and `a_A(n)`).
  URL: https://arxiv.org/abs/1905.03283

Verbatim open quote (Abstract / Section 1, Theorem C & Conjecture 1.1):
  "We conjecture that this condition is also necessary, and verify this conjecture for
  lengths \leq 5."
  Theorem C: "Let A be a set of patterns over the alphabet {0, 1}, all of which begin and end
  with 1. Let \ell be the length of the longest word in A and let a = a_A be the corresponding
  binary pattern sequence. If \ell \ge 2 and 1{0, 1}^{\ell - 2}1 \subseteq A then a is
  noncorrelated. Conversely, if 2 \le \ell \le 5 and a is noncorrelated then
  1{0, 1}^{\ell - 2}1 \subseteq A."
  Conjecture 1.1: "Let A, \ell and a be as in Theorem C. If a is noncorrelated then \ell \ge 2
  and 1{0, 1}^{\ell - 2}1 \subseteq A."

Mathematical definitions (Section 1 & Section 2.1 of arXiv:1905.03283v3):
  - For $n \in \mathbb{N}_0$, $(n)_2 \in \{0, 1\}^*$ is the big-endian binary expansion of $n$
    without leading zeros (`0 ↦ []`).
  - For words $v, w \in \{0, 1\}^*$, `#(v, w)` is the number of (possibly overlapping)
    occurrences of $v$ as a contiguous factor of $w$.
  - For $v \in \{0, 1\}^* \setminus \{0\}^*$, `#(v, n) = #(v, 0^{|v|-1}(n)_2)`.
  - For a finite admissible pattern set $A$, `#(A, n) = \sum_{v \in A} #(v, n)` and
    $a_A(n) = (-1)^{\#(A, n)}$.
  - A sequence $a : \mathbb{N}_0 \to \mathbb{R}$ is noncorrelated if its 2-point self-correlation
    coefficients satisfy $\gamma_a(m) := \lim_{N\to\infty} \frac{1}{N}\sum_{n=0}^{N-1} a(n) a(n + m) = 0$
    for all $m \ge 1$ (Eq. (2)).
-/

namespace DriveCurated.Batch180.FM556

/-- Big-endian binary expansion of `n : ℕ` without leading zeros (`0 ↦ []`, `false = 0`,
    `true = 1`). -/
def binaryDigits : ℕ → List Bool
  | 0 => []
  | n + 1 => binaryDigits ((n + 1) / 2) ++ [decide ((n + 1) % 2 = 1)]
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (by decide)

@[simp]
theorem binaryDigits_zero : binaryDigits 0 = [] :=
  binaryDigits.eq_1

theorem binaryDigits_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    binaryDigits n = binaryDigits (n / 2) ++ [decide (n % 2 = 1)] := by
  rcases n with _ | k
  · exact (hn rfl).elim
  · exact binaryDigits.eq_2 k

/-- Big-endian binary expansion of `n` padded on the left with `pad` zeros (`false`). -/
def paddedBinary (pad n : ℕ) : List Bool :=
  List.replicate pad false ++ binaryDigits n

/-- Number of (possibly overlapping) occurrences `#(v, w)` of `v` as a contiguous factor of `w`. -/
def countFactor (v w : List Bool) : ℕ :=
  ((Finset.range (w.length + 1)).filter
    (fun i => i + v.length ≤ w.length ∧ (w.drop i).take v.length = v)).card

/-- Total overlapping pattern count `#(A, n) = ∑ v ∈ A, #(v, 0^{|v|-1}(n)_2)`. -/
def patternParity (A : Finset (List Bool)) (n : ℕ) : ℕ :=
  ∑ v ∈ A, countFactor v (paddedBinary (v.length - 1) n)

/-- Binary pattern sequence `a_A(n) = (-1)^{#(A, n)}` taking values in `{+1, -1} ⊂ ℝ`. -/
noncomputable def patternSeq (A : Finset (List Bool)) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (patternParity A n)

/-- A binary word `w` begins and ends with `1` (`true`), corresponding to dilation-invariant
    (no leading or trailing zeros) core patterns in Theorem C / Conjecture 1.1. -/
def IsCoreBinaryWord (w : List Bool) : Prop :=
  w ≠ [] ∧ w.head? = some true ∧ w.getLast? = some true

/-- Maximum word length `ℓ = max_{v ∈ A} |v|` in a finite pattern set `A`. -/
def maxPatternLen (A : Finset (List Bool)) : ℕ :=
  A.sup List.length

/-- Exact 2-point self-correlation condition (Eq. (2) of arXiv:1905.03283v3):
    `γ_a(m) = lim_{N → ∞} (1 / N) ∑_{n < N} a(n) * a(n + m) = 0` for all `m ≥ 1`. -/
def IsNoncorrelated (a : ℕ → ℝ) : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    Filter.Tendsto
      (fun N : ℕ => ((Finset.range N).sum (fun n => a n * a (n + m))) / (N : ℝ))
      Filter.atTop (nhds (0 : ℝ))

/-- Sanity check 1: `binaryDigits 3 = [true, true]`. -/
theorem binaryDigits_three : binaryDigits 3 = [true, true] := by
  rw [binaryDigits_of_ne_zero (by decide)]
  have h3 : (3 : ℕ) / 2 = 1 := rfl
  rw [h3, binaryDigits_of_ne_zero (by decide)]
  have h1 : (1 : ℕ) / 2 = 0 := rfl
  rw [h1, binaryDigits_zero]
  rfl

/-- Sanity check 2 (Section 2.1 of arXiv:1905.03283v3): `#(010, 01010) = 2` (overlapping). -/
theorem countFactor_overlap_example :
    countFactor [false, true, false] [false, true, false, true, false] = 2 := by
  unfold countFactor
  have h : (Finset.range ([false, true, false, true, false].length + 1)).filter
      (fun i => i + [false, true, false].length ≤ [false, true, false, true, false].length ∧
        ([false, true, false, true, false].drop i).take [false, true, false].length =
          [false, true, false]) = {0, 2} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      List.length_cons, List.length_nil]
    rcases i with _ | _ | _ | _ | _ | _ | i
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · constructor
      · rintro ⟨hlt, _⟩; omega
      · rintro (h0 | h2) <;> omega
  rw [h]
  exact Finset.card_pair (by decide : (0 : ℕ) ≠ 2)

/-- Sanity check 3: every binary pattern sequence takes values in `{+1, -1}` (`|a_A(n)| = 1`). -/
theorem patternSeq_abs_one (A : Finset (List Bool)) (n : ℕ) :
    |patternSeq A n| = 1 :=
  abs_neg_one_pow (patternParity A n)

/-- Sanity check 4: the unique core binary word of length `2` is `[true, true]` (`11`). -/
theorem coreWord_len2 :
    ∀ w : List Bool, w.length = 2 → IsCoreBinaryWord w → w = [true, true] := by
  intro w hlen ⟨_, hh, hl⟩
  rcases w with _ | ⟨a, _ | ⟨b, _ | c⟩⟩
  · simp only [List.length_nil] at hlen; omega
  · simp only [List.length_cons, List.length_nil] at hlen; omega
  · simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some.injEq] at hh hl
    subst hh
    subst hl
    rfl
  · simp only [List.length_cons] at hlen; omega

/-- Sanity check 5: for the Rudin-Shapiro pattern set `A = {[true, true]}` (`{11}`),
    `patternSeq A 3 = -1`. -/
theorem patternSeq_rudinShapiro_three :
    patternSeq ({[true, true]} : Finset (List Bool)) 3 = -1 := by
  unfold patternSeq patternParity
  rw [Finset.sum_singleton]
  have hp : paddedBinary ([true, true].length - 1) 3 = [false, true, true] := by
    unfold paddedBinary
    rw [List.length_cons, List.length_cons, List.length_nil, binaryDigits_three]
    rfl
  rw [hp]
  have hc : countFactor [true, true] [false, true, true] = 1 := by
    unfold countFactor
    have hset : (Finset.range ([false, true, true].length + 1)).filter
        (fun i => i + [true, true].length ≤ [false, true, true].length ∧
          ([false, true, true].drop i).take [true, true].length = [true, true]) = {1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
        List.length_cons, List.length_nil]
      rcases i with _ | _ | _ | _ | i
      · decide
      · decide
      · decide
      · decide
      · constructor
        · rintro ⟨hlt, _⟩; omega
        · intro h1; omega
    rw [hset, Finset.card_singleton]
  rw [hc]
  exact pow_one (-1 : ℝ)

/--
**Konieczny's Conjecture 1.1** (arXiv:1905.03283v3, Section 1):
Let `A` be a nonempty finite set of binary words all beginning and ending with `1` (`true`),
and let `ℓ = maxPatternLen A`. If the pattern sequence `patternSeq A` is noncorrelated,
then `ℓ ≥ 2` and every core binary word of length `ℓ` (`1{0,1}^{ℓ-2}1`) belongs to `A`.
(Verified for `ℓ ≤ 5` in Theorem C; open for general `ℓ ≥ 6`.)
-/
def KoniecznyNoncorrelatedPatternConjecture : Prop :=
  ∀ A : Finset (List Bool), A.Nonempty → (∀ w ∈ A, IsCoreBinaryWord w) →
    IsNoncorrelated (patternSeq A) →
    2 ≤ maxPatternLen A ∧
      ∀ w : List Bool, w.length = maxPatternLen A → IsCoreBinaryWord w → w ∈ A

end DriveCurated.Batch180.FM556
