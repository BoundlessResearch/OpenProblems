/-
Boundless Curated CS-F-LOG-0164: do constraint languages with few subpowers coincide with those
having polynomial-length primitive-positive definitions?

Question: Bulín and Kompatscher ("Polynomial definability in constraint languages with few
subpowers", arXiv:2305.01984) conjecture (Conjecture 1.1) that a finite constraint language `Γ`
has *few subpowers* if and only if every pp-definable relation over `Γ` admits a pp-definition of
polynomial length. Counting shows the "short definitions ⇒ few subpowers" direction; the converse
is open. The authors verify the full equivalence for a large subclass (residually finite
polymorphism varieties), including all constraint languages on three-element domains; the general
equivalence remains open.

What `Goal` states: for every finite constraint language `Γ` on a finite domain, `Γ` has few
subpowers (`HasFewSubpowers`) if and only if `Γ` has polynomial-length pp-definitions
(`HasPolyLengthPPDefs`).

Formalisation choices:
* Few subpowers is modelled by the standard *counting* characterization: there is a polynomial
  `c·(n+1)^k` bounding (by `2^{c·(n+1)^k}`) the number of pairwise non-equivalent pp-definable
  `n`-ary relations. This counting characterization is equivalent to the usual edge-term / Maltsev
  (few-subpowers) condition on the polymorphism algebra; the biconditional is stated via the
  counting form so both sides speak about the same pp-definable relations.
* A pp-formula over `Γ` has `n` free variables, finitely many existentially quantified variables,
  and a finite conjunction of atoms (equalities or relation applications); its length is the total
  variable count plus the total arity weight of its atoms, the natural syntactic size.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic

namespace Boundless.Problems.Curated.FewSubpowersPolynomialDefinability

/-- A finite constraint language `Γ` on a finite domain `Fin domSize` (`domSize ≥ 2`) consisting of
finitely many finitary relations over `Fin domSize`. -/
structure ConstraintLanguage where
  domSize : Nat
  dom_ge_two : domSize ≥ 2
  numRels : Nat
  arity : Fin numRels → Nat
  rel : (i : Fin numRels) → (Fin (arity i) → Fin domSize) → Prop

/-- An atomic constraint in a primitive positive (pp) formula over `Γ` with `totalVars` variables:
either an equality `x_u = x_v` or a relation application `R_i(x_{u₁}, …, x_{u_k})`. -/
inductive PPAtom (Gamma : ConstraintLanguage) (totalVars : Nat) where
  | eqAtom (u v : Fin totalVars) : PPAtom Gamma totalVars
  | relAtom (i : Fin Gamma.numRels) (args : Fin (Gamma.arity i) → Fin totalVars) :
      PPAtom Gamma totalVars

/-- A pp-formula defining an `n`-ary relation over `Γ`: `n` free variables `0..n-1`, `existVars`
existentially quantified variables, and a finite conjunction (list) of atomic constraints. -/
structure PPFormula (Gamma : ConstraintLanguage) (n : Nat) where
  existVars : Nat
  atoms : List (PPAtom Gamma (n + existVars))

/-- Syntactic size of a pp-atom: `2` for an equality, `arity + 1` for a relation application. -/
def ppAtomSize {Gamma : ConstraintLanguage} {m : Nat} : PPAtom Gamma m → Nat
  | PPAtom.eqAtom _ _ => 2
  | PPAtom.relAtom i _ => Gamma.arity i + 1

/-- Syntactic length of a pp-formula: total variable count plus total arity weight of all atoms. -/
def ppFormulaLength {Gamma : ConstraintLanguage} {n : Nat} (phi : PPFormula Gamma n) : Nat :=
  (n + phi.existVars) + (phi.atoms.map ppAtomSize).foldl (· + ·) 0

/-- Semantics of a pp-atom under a full variable assignment. -/
def evalPPAtom {Gamma : ConstraintLanguage} {m : Nat}
    (assign : Fin m → Fin Gamma.domSize) : PPAtom Gamma m → Prop
  | PPAtom.eqAtom u v => assign u = assign v
  | PPAtom.relAtom i args => Gamma.rel i (fun j => assign (args j))

/-- The `n`-ary relation defined by a pp-formula `phi` over `Γ`. -/
def ppDefines {Gamma : ConstraintLanguage} {n : Nat}
    (phi : PPFormula Gamma n) (tuple : Fin n → Fin Gamma.domSize) : Prop :=
  ∃ assign : Fin (n + phi.existVars) → Fin Gamma.domSize,
    (∀ j : Fin n, assign ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n phi.existVars)⟩ = tuple j) ∧
    (∀ a ∈ phi.atoms, evalPPAtom assign a)

/-- An `n`-ary relation `R` on `Fin Γ.domSize` is pp-definable from `Γ`. -/
def IsPPDefinable (Gamma : ConstraintLanguage) (n : Nat)
    (R : (Fin n → Fin Gamma.domSize) → Prop) : Prop :=
  ∃ phi : PPFormula Gamma n, ∀ t, R t ↔ ppDefines phi t

/-- `Γ` has *few subpowers* (counting form): there is a polynomial `c·(n+1)^k` such that for every
`n ≥ 1`, every pairwise non-equivalent family of pp-definable `n`-ary relations has size at most
`2^{c·(n+1)^k}`. -/
def HasFewSubpowers (Gamma : ConstraintLanguage) : Prop :=
  ∃ c k : Nat, c ≥ 1 ∧ ∀ n : Nat, n ≥ 1 →
    ∀ (M : Nat) (fam : Fin M → (Fin n → Fin Gamma.domSize) → Prop),
      (∀ i, IsPPDefinable Gamma n (fam i)) →
      (∀ i j, i ≠ j → ∃ t, ¬ (fam i t ↔ fam j t)) →
      M ≤ 2 ^ (c * (n + 1) ^ k)

/-- `Γ` has *polynomial-length pp-definitions*: there is a polynomial `c·(n+1)^k` such that every
pp-definable `n`-ary relation (`n ≥ 1`) admits a defining pp-formula of length at most `c·(n+1)^k`. -/
def HasPolyLengthPPDefs (Gamma : ConstraintLanguage) : Prop :=
  ∃ c k : Nat, c ≥ 1 ∧ ∀ n : Nat, n ≥ 1 →
    ∀ R : (Fin n → Fin Gamma.domSize) → Prop,
      IsPPDefinable Gamma n R →
      ∃ phi : PPFormula Gamma n,
        ppFormulaLength phi ≤ c * (n + 1) ^ k ∧
        (∀ t, R t ↔ ppDefines phi t)

/-- Bulín–Kompatscher (arXiv:2305.01984), Conjecture 1.1: every finite constraint language `Γ` on
a finite domain has few subpowers if and only if every pp-definable relation over `Γ` admits a
pp-formula of polynomial length. Open in general (proved for three-element domains and residually
finite varieties). -/
def Goal : Prop :=
  ∀ Gamma : ConstraintLanguage, HasFewSubpowers Gamma ↔ HasPolyLengthPPDefs Gamma

end Boundless.Problems.Curated.FewSubpowersPolynomialDefinability
