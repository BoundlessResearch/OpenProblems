import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Image

/-!
# CS-C-SEC-0003: Do some access structures need exponentially large secret shares?

Primary sources:
- Benny Applebaum and Oded Nir,
  *Upslices, Downslices, and Secret-Sharing with Complexity of 1.5^n*,
  IACR ePrint 2021/470 (CRYPTO 2021).
- Christopher Williamson,
  *Secret Sharing at the Shannon Ceiling*,
  arXiv:2608.17047 (2026).

Problem statement:
For a monotone access structure on `n` parties, let `σ(acc)` be the infimum, over all
perfect secret-sharing schemes realizing `acc`, of the largest share Shannon entropy divided
by the Shannon entropy of the secret, and let `σ(n) = max_acc σ(acc)`.
Is `σ(n) ≥ 2^(c * n)` for some constant `c > 0` and all sufficiently large `n`?
-/

namespace Boundless.Curated.CS_C_SEC_0003

/-- A non-trivial monotone access structure on `n` parties (`Fin n`). -/
structure AccessStructure (n : Nat) where
  authorized : Finset (Fin n) → Prop
  monotone : ∀ {A B : Finset (Fin n)}, A ⊆ B → authorized A → authorized B
  empty_unauth : ¬ authorized ∅
  univ_auth : authorized Finset.univ

/-- A finite discrete secret-sharing scheme on `n` parties, specified by a finite outcome
space `Fin numOutcomes` (`1 ≤ numOutcomes`), a probability mass function `pmf`, a secret
random variable `secret`, and `n` share random variables `share i`. -/
structure SecretSharingScheme (n : Nat) where
  numOutcomes : Nat
  numOutcomes_pos : 1 ≤ numOutcomes
  pmf : Fin numOutcomes → ℝ
  pmf_nonneg : ∀ w : Fin numOutcomes, 0 ≤ pmf w
  pmf_sum_one : Finset.univ.sum pmf = 1
  secret : Fin numOutcomes → Nat
  share : Fin n → Fin numOutcomes → Nat

/-- Marginal probability mass of value `a` under random variable `X` on `Fin M`. -/
noncomputable def marginalProb {M : Nat} {α : Type} [DecidableEq α]
    (pmf : Fin M → ℝ) (X : Fin M → α) (a : α) : ℝ :=
  (Finset.univ.filter (fun w => X w = a)).sum pmf

/-- Base-2 Shannon entropy `H(X) = - ∑_{a} p_X(a) log_2 p_X(a)` of a finite discrete
random variable `X`, with `0 * log_2 0 = 0`. -/
noncomputable def shannonEntropy {M : Nat} {α : Type} [DecidableEq α]
    (pmf : Fin M → ℝ) (X : Fin M → α) : ℝ :=
  - (Finset.univ.image X).sum (fun a =>
      let p := marginalProb pmf X a
      if p = 0 then 0 else p * Real.logb 2 p)

/-- Joint share vector observed by a coalition `A : Finset (Fin n)`. -/
def coalitionShares {n M : Nat} (share : Fin n → Fin M → Nat)
    (A : Finset (Fin n)) (w : Fin M) : Fin n → Option Nat :=
  fun i => if i ∈ A then some (share i w) else none

/-- A secret-sharing scheme `S` perfectly realizes a monotone access structure `acc` iff:
1. The secret has strictly positive Shannon entropy `0 < H(S)`.
2. Correctness: for every authorized coalition `A`, `H(S, Y_A) = H(Y_A)` (so `H(S | Y_A) = 0`).
3. Perfect privacy: for every unauthorized coalition `B`, `H(S, Y_B) = H(S) + H(Y_B)`
   (so `I(S; Y_B) = 0`, i.e., `S` and `Y_B` are statistically independent). -/
def Realizes {n : Nat} (acc : AccessStructure n) (S : SecretSharingScheme n) : Prop :=
  0 < shannonEntropy S.pmf S.secret ∧
  (∀ A : Finset (Fin n), acc.authorized A →
    shannonEntropy S.pmf (fun w => (S.secret w, coalitionShares S.share A w)) =
      shannonEntropy S.pmf (coalitionShares S.share A)) ∧
  (∀ B : Finset (Fin n), ¬ acc.authorized B →
    shannonEntropy S.pmf (fun w => (S.secret w, coalitionShares S.share B w)) =
      shannonEntropy S.pmf S.secret + shannonEntropy S.pmf (coalitionShares S.share B))

/-- **CS-C-SEC-0003**: There exists a constant `c > 0` and a threshold `N0` such that for
every `n ≥ N0`, there is a monotone access structure `acc` on `n` parties whose perfect
secret-sharing information ratio `σ(acc)` is at least `2^(c * n)` — equivalently, every
perfect secret-sharing scheme realizing `acc` has some party `i` with
`H(Y_i) ≥ 2^(c * n) * H(S)`. -/
def OpenProblem : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
    ∃ acc : AccessStructure n,
      ∀ S : SecretSharingScheme n, Realizes acc S →
        ∃ i : Fin n,
          (2 : ℝ) ^ (c * (n : ℝ)) * shannonEntropy S.pmf S.secret ≤
            shannonEntropy S.pmf (S.share i)

end Boundless.Curated.CS_C_SEC_0003

