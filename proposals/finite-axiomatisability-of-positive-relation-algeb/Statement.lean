/-!
# SE1135: Finite Horn Basis for Representable Positive Relation Algebras with Identity

Source: Amina Doumane and Damien Pous, "CONCUR 2020 (LIPIcs Vol. 171, Art. 29) on Positive Relation
Algebras with Constants, via Graph Homomorphisms", 31st International Conference on
Concurrency Theory (CONCUR 2020), LIPIcs Vol. 171, Article 29, pp. 29:1-29:16,
Section 7 (p. 29:15).

Open problem: While the equational theory of positive relation algebras with identity
over the signature `SP1 = (comp, inter, one)` has no finite equational basis, does the
class of representable `SP1`-algebras have a finite basis of universal Horn sentences?
-/

namespace Boundless.Problems.Curated.SE1135

/-- Terms in the signature `SP1 = {comp, inter, one}` of positive relation algebras with identity. -/
inductive SP1Term : Type where
  | var : Nat → SP1Term
  | one : SP1Term
  | comp : SP1Term → SP1Term → SP1Term
  | inter : SP1Term → SP1Term → SP1Term

/-- An abstract `SP1`-algebra `(Carrier, one, comp, inter)`. -/
structure SP1Algebra where
  Carrier : Type
  one : Carrier
  comp : Carrier → Carrier → Carrier
  inter : Carrier → Carrier → Carrier

/-- Evaluate an `SP1Term` in an abstract `SP1Algebra`. -/
def evalSP1Alg (A : SP1Algebra) (env : Nat → A.Carrier) : SP1Term → A.Carrier
  | .var i => env i
  | .one => A.one
  | .comp t1 t2 => A.comp (evalSP1Alg A env t1) (evalSP1Alg A env t2)
  | .inter t1 t2 => A.inter (evalSP1Alg A env t1) (evalSP1Alg A env t2)

/-- A universal Horn sentence (quasi-equation) over `SP1`: `(⋀_i u_i = v_i) → s = t`. -/
structure SP1HornSentence where
  premises : List (SP1Term × SP1Term)
  lhs : SP1Term
  rhs : SP1Term

/-- Satisfaction of a universal Horn sentence in an abstract `SP1Algebra`. -/
def SatisfiesHorn (A : SP1Algebra) (H : SP1HornSentence) : Prop :=
  ∀ env : Nat → A.Carrier,
    (∀ p ∈ H.premises, evalSP1Alg A env p.1 = evalSP1Alg A env p.2) →
    evalSP1Alg A env H.lhs = evalSP1Alg A env H.rhs

/-- An abstract `SP1Algebra` is representable if it embeds homomorphically into
    the concrete algebra of binary relations on some set `U`. -/
def IsRepresentableSP1 (A : SP1Algebra) : Prop :=
  ∃ (U : Type) (emb : A.Carrier → (U → U → Prop)),
    Function.Injective emb ∧
    (∀ x y, emb A.one x y ↔ x = y) ∧
    (∀ a b x z, emb (A.comp a b) x z ↔ ∃ y, emb a x y ∧ emb b y z) ∧
    (∀ a b x y, emb (A.inter a b) x y ↔ emb a x y ∧ emb b x y)

/--
**SE1135 (Doumane & Pous, CONCUR 2020, Section 7, p. 29:15)**:
Does the class of representable `SP1`-algebras (positive relation algebras with
composition, intersection, and identity) have a finite basis of universal Horn sentences?
-/
def se1135_finite_horn_basis_sp1 : Prop :=
  ∃ basis : List SP1HornSentence,
    ∀ A : SP1Algebra,
      (∀ H ∈ basis, SatisfiesHorn A H) ↔ IsRepresentableSP1 A

/-- Sanity witness: the 1-element `SP1Algebra` is representable on `Empty`. -/
theorem se1135_sanity_witness :
    ∃ A : SP1Algebra, IsRepresentableSP1 A := by
  let A : SP1Algebra := {
    Carrier := Unit
    one := ()
    comp := fun _ _ => ()
    inter := fun _ _ => ()
  }
  refine ⟨A, Empty, fun _ x _ => Empty.elim x, ?_, ?_, ?_, ?_⟩
  · intro a b _
    cases a
    cases b
    rfl
  · intro x _
    exact Empty.elim x
  · intro _ _ x _
    exact Empty.elim x
  · intro _ _ x _
    exact Empty.elim x

end Boundless.Problems.Curated.SE1135
