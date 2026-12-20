/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B124db-TC757): is
`R₀^pub(F) = Ω(√D(F))` for every Boolean matrix `F`, i.e. is deterministic communication complexity
at most quadratic in public-coin zero-error randomized communication complexity, independently of
the input size?

Source: H. Hatami and P. Hatami, "Structure in Communication Complexity and Constant-Cost Complexity
Classes", arXiv:2401.14623v2, Section 5, after Theorem 5.1: `R₀^pub(F) ≥ Ω(D(F)^{1/4})` [DHP+22];
"It is an open problem whether this bound can be improved to Ω(√D(F)), which, if true, would be
sharp."

What `Goal` states: there is a constant `c` such that, for every finite Boolean matrix
`F : Fin m → Fin n → Bool`, if some public-coin zero-error protocol of worst-case cost `r` computes
`F`, then some deterministic protocol of depth at most `c r²` computes `F`.

Modelling choices:
* Protocols are binary trees in which Alice or Bob sends one bit depending on their own input; the
  cost is the depth.
* A public-coin zero-error protocol is a finite distribution (positive natural weights, hence any
  rational distribution) over deterministic protocols whose leaves output a bit or `⊥` (`none`);
  every protocol in the support has depth at most `r`, never outputs a wrong bit, and on every
  input the probability of a correct (non-`⊥`) answer is at least `1/2`. This is the survey's
  definition (cost = maximum over inputs and random strings; `⊥` with probability at most 1/2).
  Rational weights suffice: for a finite matrix the conditions are finitely many linear inequalities
  over the finitely many trees of depth `≤ r`, so a feasible real distribution yields a rational one.
* `Ω(√D)` is stated as `D ≤ c R₀²` with `c` independent of `m, n`; the known bound
  `D ≤ (2R₀ + log log(mn) + 1)²` (DHP+22) depends on the size.
-/
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.ZeroErrorCommunicationSqrtDeterministic

/-- A deterministic two-party protocol on `Fin m × Fin n` with leaf outputs in `α`. -/
inductive Proto (m n : Nat) (α : Type) where
  | leaf (out : α)
  | alice (msg : Fin m → Bool) (l r : Proto m n α)
  | bob (msg : Fin n → Bool) (l r : Proto m n α)

/-- Output of a protocol on `(x, y)`. -/
def Proto.eval {m n : Nat} {α : Type} : Proto m n α → Fin m → Fin n → α
  | .leaf out, _, _ => out
  | .alice msg l r, x, y => if msg x then r.eval x y else l.eval x y
  | .bob msg l r, x, y => if msg y then r.eval x y else l.eval x y

/-- Worst-case communication (depth). -/
def Proto.depth {m n : Nat} {α : Type} : Proto m n α → Nat
  | .leaf _ => 0
  | .alice _ l r => 1 + max l.depth r.depth
  | .bob _ l r => 1 + max l.depth r.depth

/-- A finite public-coin distribution over zero-error protocols (weights in `ℕ`). -/
structure PubCoin (m n : Nat) where
  k : Nat
  protos : Fin k → Proto m n (Option Bool)
  weights : Fin k → Nat

/-- Total weight. -/
def PubCoin.total {m n : Nat} (P : PubCoin m n) : Nat :=
  (List.finRange P.k).foldl (fun acc i => acc + P.weights i) 0

/-- Weight of the coin outcomes answering `F x y` on `(x, y)`. -/
def PubCoin.success {m n : Nat} (F : Fin m → Fin n → Bool) (P : PubCoin m n) (x : Fin m)
    (y : Fin n) : Nat :=
  (List.finRange P.k).foldl
    (fun acc i => acc + if (P.protos i).eval x y = some (F x y) then P.weights i else 0) 0

/-- `P` is a public-coin zero-error protocol of cost `≤ r` for `F` with success probability
`≥ 1/2`. -/
def ZeroErrorComputes {m n : Nat} (F : Fin m → Fin n → Bool) (P : PubCoin m n) (r : Nat) : Prop :=
  0 < P.total ∧
  (∀ i, 0 < P.weights i → (P.protos i).depth ≤ r) ∧
  (∀ i, 0 < P.weights i → ∀ x y b, (P.protos i).eval x y = some b → b = F x y) ∧
  (∀ x y, P.total ≤ 2 * P.success F x y)

/-- `D(F) ≤ c · R₀^pub(F)²` with a constant independent of the matrix size. -/
def Goal : Prop :=
  ∃ c : Nat, ∀ (m n : Nat) (F : Fin m → Fin n → Bool) (P : PubCoin m n) (r : Nat),
    ZeroErrorComputes F P r →
    ∃ D : Proto m n Bool, D.depth ≤ c * r ^ 2 ∧ ∀ x y, D.eval x y = F x y

end Boundless.Problems.Curated.ZeroErrorCommunicationSqrtDeterministic
