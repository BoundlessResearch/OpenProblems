/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B148db-TC854): is there a
deterministic truthful mechanism that is EF1 and Pareto-optimal for indivisible goods under
bi-valued additive valuations?

Source: Xiaolin Bu and Biaoshuai Tao, "Truthful and almost envy-free mechanism of allocating
indivisible goods: the power of randomness", arXiv:2407.13634v3 (December 2025), Section 9: "We
have presented a randomized truthful mechanism for bi-valued valuations that is EF1 and
Pareto-optimal. An interesting open question is whether a deterministic truthful mechanism can
achieve these guarantees. We conjecture that the answer is no." For binary valuations (`q = 0`)
a deterministic truthful EF1 + PO mechanism is known (maximum Nash welfare with consistent
tie-breaking, Halpern et al.; Babaioff et al.).

What `Goal` states: for all numbers of agents `n ≥ 1` and goods `m ≥ 1` and all values
`0 ≤ q < p`, some deterministic mechanism on bi-valued profiles is truthful, always EF1 and
always Pareto-optimal.

CAVEAT (which side): `Goal` is the positive side. The authors conjecture the answer is no, i.e.
that `Goal` is false: one `(n, m, q, p)` without such a mechanism refutes it. The case `q = 0` is
included and known to be positive; this does not affect the open part (`q > 0`).

Modelling choices:
* `p` and `q` are public and the mechanism may depend on `(n, m, q, p)`. A report says, for each
  good, whether its value is `p` or `q`; misreports range over the same bi-valued domain.
* Allocations are complete (every good is assigned). Truthfulness is dominant-strategy for
  deterministic mechanisms; EF1 is standard (envy removed by deleting some good of the envied
  bundle); Pareto optimality is ex post among complete allocations.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Basic

namespace Boundless.Problems.Curated.BivaluedTruthfulEf1PoMechanism

/-- A bi-valued report: `true` means value `p`, `false` means value `q`. -/
abbrev Report (m : Nat) := Fin m → Bool

abbrev Profile (n m : Nat) := Fin n → Report m

/-- A complete allocation: the owner of each good. -/
abbrev Alloc (n m : Nat) := Fin m → Fin n

def value {m : Nat} (q p : ℚ) (v : Report m) (g : Fin m) : ℚ := if v g then p else q

/-- Value under `v` of agent `j`'s bundle. -/
def bundle {n m : Nat} (q p : ℚ) (v : Report m) (A : Alloc n m) (j : Fin n) : ℚ :=
  ∑ g : Fin m, if A g = j then value q p v g else 0

def Truthful {n m : Nat} (q p : ℚ) (M : Profile n m → Alloc n m) : Prop :=
  ∀ (P : Profile n m) (i : Fin n) (v' : Report m),
    bundle q p (P i) (M (Function.update P i v')) i ≤ bundle q p (P i) (M P) i

def EF1 {n m : Nat} (q p : ℚ) (P : Profile n m) (A : Alloc n m) : Prop :=
  ∀ i j : Fin n, bundle q p (P i) A j ≤ bundle q p (P i) A i ∨
    ∃ g, A g = j ∧ bundle q p (P i) A j - value q p (P i) g ≤ bundle q p (P i) A i

def ParetoOptimal {n m : Nat} (q p : ℚ) (P : Profile n m) (A : Alloc n m) : Prop :=
  ¬ ∃ A' : Alloc n m, (∀ i, bundle q p (P i) A i ≤ bundle q p (P i) A' i) ∧
    ∃ i, bundle q p (P i) A i < bundle q p (P i) A' i

def Goal : Prop :=
  ∀ n m : Nat, 1 ≤ n → 1 ≤ m → ∀ q p : ℚ, 0 ≤ q → q < p →
    ∃ M : Profile n m → Alloc n m, Truthful q p M ∧
      (∀ P, EF1 q p P (M P)) ∧ ∀ P, ParetoOptimal q p P (M P)

end Boundless.Problems.Curated.BivaluedTruthfulEf1PoMechanism
