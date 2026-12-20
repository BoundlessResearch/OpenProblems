/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B122db-DB658): universal
insertion-only streaming of subset-ℓ_p norms in `Õ(HHdim(S))` space, for `0 < p ≤ 2`, `p ≠ 1`.

Source (Vladimir Braverman, Robert Krauthgamer, Lin F. Yang, "Universal Streaming of Subset Norms",
Theory of Computing 18 (2022), arXiv:1812.00241v3, concluding remarks): "In the more general model
of insertion-only updates, it is remains open whether subset-lp-norms for p != 0,1 admits uniform
streaming with space complexity ~O(HHdim(S)). For example, the major obstacle for subset-l2-norms
is ..." The paper settles `p = 0` and `p = 1` (insertion-only) and all `p ∈ (0, ∞) \ {1}` in the
entry-wise update model. The question continues Nelson's sublinear.info Open Problem 30.

Range restriction (fix of the submitted statement): the source writes `p ≠ 0, 1`, but for `p > 2`
the question has a negative answer for a trivial reason: the family `S = {[n]}` has
`HHdim(S) = 1`, while `(1 ± ε)`-estimating the full `ℓ_p` norm of an insertion-only stream needs
`Ω(n^{1-2/p})` space (Bar-Yossef–Jayram–Kumar–Sivakumar; Chakrabarti–Khot–Sun). So `Goal` covers
exactly the range `0 < p ≤ 2`, `p ≠ 1`, where the question is open (`p = 2` is the case the source
singles out).

What `Goal` states (the positive side): for every `p ∈ (0, 2] \ {1}` there are constants `C, e`
such that for all `n, m`, every family `S` of subsets of `[n]` with heavy-hitter dimension `d` and
every `ε = 1/invEps ≤ 1/2`, some one-pass algorithm with `B ≤ C (d+1) (log n + log m + 1)^e invEps^e`
bits of memory, run on any insertion-only stream of length at most `m`, answers every query
`T ∈ S` (posed after the stream) with a `(1 ± ε)`-approximation of `‖v|_T‖_p` with probability at
least `2/3`. Since each `p` is open separately, `Goal` (the conjunction over the range) is a
strengthening of the single-`p` questions; the source's emphasis is on `p = 2`.

Modelling choices:
* `HHdim(S)` is the largest `k` such that the incidence matrix of `S` has a `k × k` permutation
  submatrix (Lemma 2.2 of the source).
* The algorithm may depend on `S`, `n`, `m`, `ε` (as in the source's universal setting, where the
  query set is chosen from `S` only after the stream). Its state is `B` bits; the random seed
  enters only through the initial state, so randomness is counted in the space (this costs at most
  polylogarithmic factors, by Nisan's generator, and is absorbed by `Õ`). Queries are answered from
  the final state only.
* `‖v|_T‖_p = (Σ_{i∈T} v_i^p)^{1/p}` with explicit zero guards.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

namespace Boundless.Problems.Curated.SubsetLpNormUniversalStreaming

/-- The incidence matrix of `family` has a `k × k` permutation submatrix. -/
def HasPermSubmatrix {n : Nat} (family : Finset (Finset (Fin n))) (k : Nat) : Prop :=
  ∃ (cols : Fin k → Fin n) (rows : Fin k → Finset (Fin n)),
    Function.Injective cols ∧ (∀ a, rows a ∈ family) ∧ (∀ a b, cols b ∈ rows a ↔ a = b)

/-- `d` is the heavy-hitter dimension of `family`. -/
def IsHHdim {n : Nat} (family : Finset (Finset (Fin n))) (d : Nat) : Prop :=
  HasPermSubmatrix family d ∧ ∀ k, HasPermSubmatrix family k → k ≤ d

/-- Frequency vector of an insertion-only stream. -/
def freqVec {n : Nat} (stream : List (Fin n)) (i : Fin n) : Nat := stream.count i

/-- The subset-ℓ_p norm `(Σ_{i∈T} v_i^p)^{1/p}`, with zero guards. -/
noncomputable def subsetLpNorm {n : Nat} (p : ℝ) (v : Fin n → Nat) (T : Finset (Fin n)) : ℝ :=
  let s : ℝ := T.sum (fun i => if v i = 0 then 0 else ((v i : ℝ) ^ p))
  if s = 0 then 0 else s ^ ((1 : ℝ) / p)

/-- A one-pass algorithm with `B` bits of state and a random seed in `Fin R`. -/
structure StreamingAlg (n B R : Nat) where
  init : Fin R → Fin (2 ^ B)
  update : Fin (2 ^ B) → Fin n → Fin (2 ^ B)
  query : Fin (2 ^ B) → Finset (Fin n) → ℝ

/-- Final state after one pass with seed `r`. -/
def runStream {n B R : Nat} (alg : StreamingAlg n B R) (r : Fin R) (stream : List (Fin n)) :
    Fin (2 ^ B) :=
  stream.foldl alg.update (alg.init r)

/-- Universal insertion-only streaming of subset-ℓ_p norms in `Õ(HHdim)` bits, for one `p`. -/
def UniversalStreaming (p : ℝ) : Prop :=
  ∃ C e : Nat, 1 ≤ C ∧
    ∀ n m : Nat, 1 ≤ n → 1 ≤ m →
      ∀ (family : Finset (Finset (Fin n))) (d : Nat), IsHHdim family d →
        ∀ invEps : Nat, 2 ≤ invEps →
          ∃ (B R : Nat) (alg : StreamingAlg n B R), 1 ≤ R ∧
            B ≤ C * (d + 1) * (Nat.log2 (n + 2) + Nat.log2 (m + 2) + 1) ^ e * invEps ^ e ∧
            ∀ stream : List (Fin n), stream.length ≤ m → ∀ T ∈ family,
              2 * R ≤ 3 * (Finset.univ.filter (fun r : Fin R =>
                (1 - 1 / (invEps : ℝ)) * subsetLpNorm p (freqVec stream) T ≤
                    alg.query (runStream alg r stream) T ∧
                  alg.query (runStream alg r stream) T ≤
                    (1 + 1 / (invEps : ℝ)) * subsetLpNorm p (freqVec stream) T)).card

/-- Universal streaming of subset-ℓ_p norms in `Õ(HHdim)` space for every `p ∈ (0, 2] \ {1}`. -/
def Goal : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 2 → p ≠ 1 → UniversalStreaming p

end Boundless.Problems.Curated.SubsetLpNormUniversalStreaming
