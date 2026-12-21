/-
Boundless Curated (literature): every finite poset has a uniformly bounded external saturation
number (Dömötör Pálvölgyi, Balázs Patkós, "Projective and external saturation problem for posets",
arXiv:2306.10387, Conjecture 1.9; Order 42 (2025)).

Verbatim conjecture (abstract): "We conjecture that all finite posets have bounded external
saturation number, and prove this in some special cases." Formally (their Conjecture 1.9): for
every poset `P` there is a constant `C_P`, independent of `n`, with `exsat(n, P) ≤ C_P`.

Source definitions (Definition 1.8). Write `𝓑_m = (2^{[m]}, ⊆)` for the Boolean lattice on
`[m] = {1, …, m}`. A family `𝓖` of sets is a *strong copy* of a poset `P` if there is a
poset-isomorphism from `P` onto `𝓖` (equivalently an injection `f` with `x ≤ y ↔ f x ⊆ f y`);
`𝓕` is *strong `P`-free* if it contains no strong copy. For `A ⊆ [n+1, N]` put
`A𝓑_n = {A ∪ B : B ⊆ [n]}` and `π(S) = S ∩ [n]`. A family `𝓕 ⊆ 𝓑_N` is *external `P`-saturated
for `𝓑_n`* (with witness `A`) when (i) `𝓕` is strong `P`-free, (ii) for every `G ∈ A𝓑_n ∖ 𝓕` the
family `𝓕 ∪ {G}` contains a strong copy of `P`, and (iii) `π` is injective on `𝓕`. The external
saturation number `exsat(n, P)` is the least size of such a family, over all ambient dimensions
`N` and witnesses `A`.

`Goal` states Conjecture 1.9: for every finite poset there is an `n`-independent upper bound on
`exsat(n, P)`.

Modelling choices.
* A finite poset `P` is a type `α` with `[Fintype α] [PartialOrder α]`.
* Boolean-lattice members are plain `Finset ℕ` ordered by `⊆`; `[m]` is `Finset.Icc 1 m` and
  `[n+1, N]` is `Finset.Icc (n+1) N`. `𝓕 ⊆ 𝓑_N` is recorded by requiring every member of `𝓕`
  to be a subset of `Finset.Icc 1 N`.
* `ContainsCopy` uses *strong* (induced) copies, i.e. the paper's poset-isomorphic images
  (`x ≤ y ↔ f x ⊆ f y`); this is the primary copy notion of the saturation literature.
* `exsat n` is `sInf` of the set of achievable family sizes, so it is a genuine function of
  `n` (and `α`), not a free parameter. (`sInf ∅ = 0`, harmless for an upper-bound conjecture.)
  The defect this replaces was a free field `externalSatNum : ℕ → ℕ`, under which the boundedness
  statement was refutable by taking the identity function.
-/
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic

namespace Boundless.Problems.Curated.PosetExternalSaturationBounded

variable (α : Type) [PartialOrder α]

/-- `F` contains a *strong copy* of the poset `α`: an injection `f : α → Finset ℕ` whose image
lies in `F` that is an order isomorphism onto its image (`x ≤ y ↔ f x ⊆ f y`), i.e. a
poset-isomorphic embedding of `α` into `(F, ⊆)`. -/
def ContainsCopy (F : Finset (Finset ℕ)) : Prop :=
  ∃ f : α → Finset ℕ, Function.Injective f ∧
    (∀ x y, x ≤ y ↔ f x ⊆ f y) ∧ (∀ x, f x ∈ F)

/-- `F ⊆ 𝓑_N` is *external `α`-saturated for `𝓑_n`* with witness `A ⊆ [n+1, N]`
(Pálvölgyi–Patkós, Definition 1.8): with `A𝓑_n = {A ∪ B : B ⊆ [n]}` and `π(S) = S ∩ [n]`,
(i) `F` is strong-`α`-free, (ii) adjoining any `G ∈ A𝓑_n ∖ F` creates a strong copy of `α`, and
(iii) `π` is injective on `F`. -/
def IsExternalSaturated (n N : ℕ) (A : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  A ⊆ Finset.Icc (n + 1) N ∧
  (∀ S ∈ F, S ⊆ Finset.Icc 1 N) ∧
  ¬ ContainsCopy α F ∧
  (∀ B : Finset ℕ, B ⊆ Finset.Icc 1 n → A ∪ B ∉ F →
      ContainsCopy α (insert (A ∪ B) F)) ∧
  (∀ S ∈ F, ∀ S' ∈ F, S ∩ Finset.Icc 1 n = S' ∩ Finset.Icc 1 n → S = S')

/-- External saturation number `exsat(n, α)`: the least size of an external `α`-saturated family
for `𝓑_n`, over all ambient dimensions `N` and witnesses `A` (`sInf ∅ = 0`). -/
noncomputable def exsat (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ (N : ℕ) (A : Finset ℕ) (F : Finset (Finset ℕ)),
          IsExternalSaturated α n N A F ∧ F.card = k}

/-- **Pálvölgyi–Patkós Conjecture 1.9 (arXiv:2306.10387).** Every finite poset has bounded
external saturation number: for every finite poset `α` there is a constant `C` (depending only
on `α`, not on `n`) with `exsat(n, α) ≤ C` for all `n`. -/
def Goal : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α], ∃ C : ℕ, ∀ n : ℕ, exsat α n ≤ C

end Boundless.Problems.Curated.PosetExternalSaturationBounded
