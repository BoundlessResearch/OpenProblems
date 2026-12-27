/-
Finite Representation Property for relation-algebra reducts (Jaš Šemrl, arXiv:2111.01213,
Nov 2021). A relation-algebra reduct is a sublanguage of the relation-algebra signature
`{0, 1, 1', -, ·, +, ;, ˘}`. A finite algebra over such a reduct is *representable* if it is
isomorphic to a concrete algebra of binary relations on some base set; it has the *finite
representation property* (FRP) if, whenever it is representable at all, it is representable on a
finite base set. Šemrl conjectures that a reduct fails to have the FRP iff its signature contains
both composition and negation, or both composition and meet. He proves the right-to-left
implication (if composition is present together with negation, or with meet, the FRP fails) and
gives only preliminary evidence for the left-to-right implication, which remains open (confirmed
still open by the author's 2023 UCL thesis, which refines Hirsch's conjecture and proves only the
negative direction).

`Goal`: the biconditional over all reduct signatures `sig`:
`¬ HasFRP sig ↔ (composition ∧ negation) ∨ (composition ∧ meet)`.

Modelling choices:
* A reduct signature `ReductSig` is a Boolean mask over the eight operations.
* `FinAlgebra sig` is a finite abstract algebra carried by `Fin n` (`n ≥ 1`) interpreting every
  operation of the signature.
* `IsConcreteRep A U rep` says `rep` represents `A` by binary relations on base set `U`: it is
  injective on the carrier and preserves every operation enabled in `sig` (composition as relational
  composition, converse, identity as equality, meet/join as intersection/union, negation as
  complement, bottom/top as the empty/full relation). This is the standard notion of a concrete
  relation-algebra representation restricted to the reduct's operations.
* `HasFRP sig`: every finite `sig`-algebra representable on some base set is representable on a
  finite base set `Fin m`.
The statement is the full biconditional; only one direction is proven in the source, so `Goal` is a
genuine open conjecture.
-/

namespace Boundless.Problems.Curated.RelationAlgebraReductFRP

/-- A relation-algebra reduct signature: a Boolean mask over the eight operations
`{;, ˘, 1', ·, +, -, 0, 1}`. -/
structure ReductSig where
  hasComp : Bool      -- relational composition (;)
  hasConv : Bool      -- converse (˘)
  hasId   : Bool      -- identity constant (1')
  hasMeet : Bool      -- binary meet (·)
  hasJoin : Bool      -- binary join (+)
  hasNeg  : Bool      -- Boolean complement (-)
  hasBot  : Bool      -- empty relation (0)
  hasTop  : Bool      -- universal relation (1)

/-- A finite abstract algebra carried by `Fin n` (`n ≥ 1`) interpreting all operations of `sig`. -/
structure FinAlgebra (sig : ReductSig) where
  n : Nat
  n_pos : n ≥ 1
  comp : Fin n → Fin n → Fin n
  conv : Fin n → Fin n
  idEl : Fin n
  meet : Fin n → Fin n → Fin n
  join : Fin n → Fin n → Fin n
  neg  : Fin n → Fin n
  bot  : Fin n
  top  : Fin n

/-- `rep` is a concrete representation of `A` by binary relations on base set `U`: injective on the
carrier and preserving every operation enabled in `sig`. -/
def IsConcreteRep {sig : ReductSig} (A : FinAlgebra sig) (U : Type)
    (rep : Fin A.n → U → U → Prop) : Prop :=
  (∀ a b : Fin A.n, (∀ x y : U, rep a x y ↔ rep b x y) → a = b) ∧
  (sig.hasComp = true → ∀ a b x z, rep (A.comp a b) x z ↔ ∃ y : U, rep a x y ∧ rep b y z) ∧
  (sig.hasConv = true → ∀ a x y, rep (A.conv a) x y ↔ rep a y x) ∧
  (sig.hasId   = true → ∀ x y, rep A.idEl x y ↔ x = y) ∧
  (sig.hasMeet = true → ∀ a b x y, rep (A.meet a b) x y ↔ (rep a x y ∧ rep b x y)) ∧
  (sig.hasJoin = true → ∀ a b x y, rep (A.join a b) x y ↔ (rep a x y ∨ rep b x y)) ∧
  (sig.hasNeg  = true → ∀ a x y, rep (A.neg a) x y ↔ ¬ rep a x y) ∧
  (sig.hasBot  = true → ∀ x y, ¬ rep A.bot x y) ∧
  (sig.hasTop  = true → ∀ x y, rep A.top x y)

/-- `sig` has the **finite representation property**: every finite representable `sig`-algebra is
representable on a finite base set `Fin m`. -/
def HasFRP (sig : ReductSig) : Prop :=
  ∀ A : FinAlgebra sig,
    (∃ (U : Type) (rep : Fin A.n → U → U → Prop), IsConcreteRep A U rep) →
    ∃ (m : Nat) (rep : Fin A.n → Fin m → Fin m → Prop), IsConcreteRep A (Fin m) rep

/-- **Open problem (Šemrl, arXiv:2111.01213).** A relation-algebra reduct fails to have the finite
representation property iff its signature contains both composition and negation, or both
composition and meet. -/
def Goal : Prop :=
  ∀ sig : ReductSig,
    ¬ HasFRP sig ↔
      ((sig.hasComp = true ∧ sig.hasNeg = true) ∨
       (sig.hasComp = true ∧ sig.hasMeet = true))

end Boundless.Problems.Curated.RelationAlgebraReductFRP
