/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B135db-TC799): does van
Benthem's preservation theorem for surjective bounded morphisms fail over finite frames?

Source: van Benthem, ten Cate and Yang, "When do modal definability and preservation theorems
transfer to the finite?" (arXiv:2603.12171v1, Sec. 3.5). A p-formula is built from atomic formulas
(including equalities) by ∧, ∨, ∃, ∀ and bounded universal quantifiers ∀x (R y x → …); van Benthem
proved that a first-order sentence is preserved under surjective bounded morphisms iff it is
equivalent to a p-sentence. The authors: "We conjecture that this preservation theorem fails in
the finite."

What `Goal` states (the conjectured side): there is a first-order sentence over one binary relation
R that is preserved under surjective bounded morphisms between finite frames but is not equivalent,
over finite frames, to any p-sentence.

Formalisation choices:
* Signature: a single binary relation R (the paper's setting), plus equality; ⊤ and ⊥ are included
  as atoms. Frames have a nonempty finite domain `Fin size`.
* Surjective bounded morphism f : F → G: onto, forth (R x x' ⇒ R (f x) (f x')) and back
  (R (f x) y ⇒ ∃ x', f x' = y ∧ R x x').
* Variables are natural numbers; a sentence is a formula with no free variables, and frame truth
  quantifies over all assignments (irrelevant for sentences).
* In the bounded quantifier ∀x (R y x → φ) the variables x and y are distinct, as in the source.
-/

namespace Boundless.Problems.Curated.BoundedMorphismPreservationFailsFinite

/-- A finite frame with one binary relation and a nonempty domain. -/
structure Frame where
  size : Nat
  size_pos : 0 < size
  rel : Fin size → Fin size → Bool

/-- Surjective bounded morphism from `F` onto `G`. -/
def SurjBoundedMorphism (F G : Frame) (f : Fin F.size → Fin G.size) : Prop :=
  (∀ y, ∃ x, f x = y) ∧
  (∀ x x', F.rel x x' = true → G.rel (f x) (f x') = true) ∧
  (∀ x y, G.rel (f x) y = true → ∃ x', f x' = y ∧ F.rel x x' = true)

/-- First-order formulas over R and equality. -/
inductive FO where
  | bot
  | top
  | eq (x y : Nat)
  | rel (x y : Nat)
  | not (φ : FO)
  | and (φ ψ : FO)
  | or (φ ψ : FO)
  | ex (x : Nat) (φ : FO)
  | all (x : Nat) (φ : FO)

def update {α : Type} (env : Nat → α) (x : Nat) (v : α) : Nat → α :=
  fun z => if z = x then v else env z

def FO.freeVars : FO → List Nat
  | .bot | .top => []
  | .eq x y | .rel x y => [x, y]
  | .not φ => φ.freeVars
  | .and φ ψ | .or φ ψ => φ.freeVars ++ ψ.freeVars
  | .ex x φ | .all x φ => φ.freeVars.filter (fun z => z != x)

def FO.eval (F : Frame) (env : Nat → Fin F.size) : FO → Prop
  | .bot => False
  | .top => True
  | .eq x y => env x = env y
  | .rel x y => F.rel (env x) (env y) = true
  | .not φ => ¬ φ.eval F env
  | .and φ ψ => φ.eval F env ∧ ψ.eval F env
  | .or φ ψ => φ.eval F env ∨ ψ.eval F env
  | .ex x φ => ∃ w, φ.eval F (update env x w)
  | .all x φ => ∀ w, φ.eval F (update env x w)

def FO.Holds (F : Frame) (φ : FO) : Prop := ∀ env, φ.eval F env

/-- p-formulas: positive atoms, ∧, ∨, ∃, ∀ and bounded ∀x (R y x → φ) with x ≠ y. -/
inductive PF where
  | bot
  | top
  | eq (x y : Nat)
  | rel (x y : Nat)
  | and (φ ψ : PF)
  | or (φ ψ : PF)
  | ex (x : Nat) (φ : PF)
  | all (x : Nat) (φ : PF)
  | bddAll (y x : Nat) (hne : x ≠ y) (φ : PF)

def PF.freeVars : PF → List Nat
  | .bot | .top => []
  | .eq x y | .rel x y => [x, y]
  | .and φ ψ | .or φ ψ => φ.freeVars ++ ψ.freeVars
  | .ex x φ | .all x φ => φ.freeVars.filter (fun z => z != x)
  | .bddAll y x _ φ => y :: φ.freeVars.filter (fun z => z != x)

def PF.eval (F : Frame) (env : Nat → Fin F.size) : PF → Prop
  | .bot => False
  | .top => True
  | .eq x y => env x = env y
  | .rel x y => F.rel (env x) (env y) = true
  | .and φ ψ => φ.eval F env ∧ ψ.eval F env
  | .or φ ψ => φ.eval F env ∨ ψ.eval F env
  | .ex x φ => ∃ w, φ.eval F (update env x w)
  | .all x φ => ∀ w, φ.eval F (update env x w)
  | .bddAll y x _ φ => ∀ w, F.rel (env y) w = true → φ.eval F (update env x w)

def PF.Holds (F : Frame) (ψ : PF) : Prop := ∀ env, ψ.eval F env

/-- Preserved under surjective bounded morphisms between finite frames. -/
def PreservedFin (φ : FO) : Prop :=
  ∀ F G : Frame, (∃ f, SurjBoundedMorphism F G f) → φ.Holds F → φ.Holds G

/-- Some FO sentence is preserved in the finite but equivalent over finite frames to no
    p-sentence. -/
def Goal : Prop :=
  ∃ φ : FO, φ.freeVars = [] ∧ PreservedFin φ ∧
    ∀ ψ : PF, ψ.freeVars = [] → ¬ ∀ F : Frame, (φ.Holds F ↔ ψ.Holds F)

end Boundless.Problems.Curated.BoundedMorphismPreservationFailsFinite
