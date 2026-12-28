import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic

/-!
# LR-separated non-linear cellular automata: surjectivity criterion over `ZMod p`

Primary source: Ben Ramdhane, Dennunzio, Margara, Menara, "Structural Properties of Non-Linear
Cellular Automata: Permutivity, Surjectivity and Reversibility", arXiv:2504.15949v3 (28 Nov 2026),
Conjecture 1.

## What `Goal` states

Let `p ≥ 3` be prime and let `F : (ℤ → ZMod p) → (ℤ → ZMod p)` be the global map of an LR-separated
cellular automaton whose local rule has the form
`f(x_0, …, x_{k+1}) = a_L · x_0 ^ q_L + π(x_1, …, x_k) + a_R · x_{k+1} ^ q_R`
with units `a_L, a_R ∈ (ZMod p)ˣ`, inner rule `π` and positive exponents `q_L, q_R ≥ 1`. `Goal`
asserts Conjecture 1 exactly: `F` is surjective if and only if
`Nat.gcd q_L (p - 1) = 1 ∨ Nat.gcd q_R (p - 1) = 1`.

The map is quantified over all choices of `a_L, a_R, π`, so `aL`, `aR` and `π` are genuine universally
quantified data, not fixed stand-ins; `caMap` is the actual global transition map.

## Modelling choices and caveats

* The leftmost neighbour position is placed at `0` by translation invariance of `ℤ`; the right
  separated position sits at `k + 1`, matching a separation `r - ℓ = k + 1`.
* `Goal` is stated over `ZMod p` for prime `p` only. The paper's composite counterexample over `Z_4`
  (`p = 4`) is therefore out of scope; the prime hypothesis is what makes `p - 1` the exponent of the
  unit group `(ZMod p)ˣ`.
* `Goal` is the full equivalence for every inner arity `k`, including the small-separation cases that
  Propositions 2 and 3 of the paper already settle (the conjecture is stated open only for separation
  `r - ℓ ≥ 3`); it is not restricted to the open regime.
-/

namespace Boundless.Problems.Curated.LRSeparatedCASurjectivity

/-- Global transition map of an LR-separated cellular automaton over `ZMod p` with `k` inner
variables (the leftmost position is shifted to `0` by translation invariance of `ℤ`). -/
def caMap {p k : ℕ} (aL aR : (ZMod p)ˣ) (qL qR : ℕ)
    (π : (Fin k → ZMod p) → ZMod p) (x : ℤ → ZMod p) (i : ℤ) : ZMod p :=
  (aL : ZMod p) * (x i) ^ qL +
  π (fun j : Fin k => x (i + (j.val : ℤ) + 1)) +
  (aR : ZMod p) * (x (i + (k : ℤ) + 1)) ^ qR

/-- Conjecture 1: over `ZMod p` for prime `p ≥ 3`, an LR-separated cellular automaton is surjective
if and only if `gcd qL (p - 1) = 1` or `gcd qR (p - 1) = 1`. -/
def Goal : Prop :=
  ∀ (p k qL qR : ℕ),
    Nat.Prime p →
    3 ≤ p →
    1 ≤ qL →
    1 ≤ qR →
    ∀ (aL aR : (ZMod p)ˣ) (π : (Fin k → ZMod p) → ZMod p),
      Function.Surjective (caMap aL aR qL qR π) ↔
        (Nat.gcd qL (p - 1) = 1 ∨ Nat.gcd qR (p - 1) = 1)

end Boundless.Problems.Curated.LRSeparatedCASurjectivity
