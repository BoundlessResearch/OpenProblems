/-
Boundless Curated (literature): is finite-state satisfiability decidable for the temporal-depth-one
fragment `HyperLTL¹(F, G)`?

Source (Corto Mascle and Martin Zimmermann, "The Keys to Decidable HyperLTL Satisfiability: Small
Models or Very Simple Formulas", CSL 2020, arXiv:1907.05070): "another interesting problem left
open is the decidability of HyperLTL¹(F, G) over Kripke structures."

What `Goal` states: there exists a total computable decider (in `Nat.Partrec`) that, given the
explicit natural-number encoding of any `HyperLTL¹(F, G)` sentence `φ`, accepts if and only if
there exists a finite Kripke structure satisfying `φ`.
-/
import Mathlib.Computability.Partrec

namespace Boundless.Problems.Curated.HyperLTL1FiniteSat

/-- Purely propositional formula over indexed trace variables and atomic propositions. -/
inductive PropForm where
  | atom (traceIdx propIdx : Nat)
  | bot
  | neg (p : PropForm)
  | and (p q : PropForm)
  | or (p q : PropForm)

/-- Temporal-depth-one formula: Boolean combination of `F p` and `G p` for propositional `p`. -/
inductive Temp1Form where
  | eventually (p : PropForm)
  | always (p : PropForm)
  | bot
  | neg (a : Temp1Form)
  | and (a b : Temp1Form)
  | or (a b : Temp1Form)

/-- A `HyperLTL¹(F, G)` sentence: a trace-quantifier prefix (`true` = `∃`, `false` = `∀`)
    followed by a temporal-depth-one matrix. -/
structure HyperLTL1 where
  quantifiers : List Bool
  matrix : Temp1Form

/-- A finite Kripke structure with at least one state and a total transition relation. -/
structure Kripke where
  states : Nat
  states_pos : 0 < states
  init : Fin states → Bool
  trans : Fin states → Fin states → Bool
  total : ∀ s : Fin states, ∃ s' : Fin states, trans s s' = true
  label : Fin states → Nat → Bool

/-- An infinite trace in a Kripke structure `K`. -/
def IsTrace (K : Kripke) (π : Nat → Fin K.states) : Prop :=
  K.init (π 0) = true ∧ ∀ t : Nat, K.trans (π t) (π (t + 1)) = true

/-- Evaluation of a propositional formula at time step `t` under a list of traces `env`. -/
def evalProp (K : Kripke) (env : List (Nat → Fin K.states)) (t : Nat) : PropForm → Prop
  | .atom i p =>
      match env[i]? with
      | some π => K.label (π t) p = true
      | none => False
  | .bot => False
  | .neg a => ¬ evalProp K env t a
  | .and a b => evalProp K env t a ∧ evalProp K env t b
  | .or a b => evalProp K env t a ∨ evalProp K env t b

/-- Evaluation of a temporal-depth-one formula under trace assignment `env`. -/
def evalTemp1 (K : Kripke) (env : List (Nat → Fin K.states)) : Temp1Form → Prop
  | .eventually p => ∃ t : Nat, evalProp K env t p
  | .always p => ∀ t : Nat, evalProp K env t p
  | .bot => False
  | .neg a => ¬ evalTemp1 K env a
  | .and a b => evalTemp1 K env a ∧ evalTemp1 K env b
  | .or a b => evalTemp1 K env a ∨ evalTemp1 K env b

/-- Satisfaction of a trace-quantifier prefix over the traces of `K`. -/
def satPrefix (K : Kripke) (env : List (Nat → Fin K.states)) : List Bool → Temp1Form → Prop
  | [], m => evalTemp1 K env m
  | true :: qs, m => ∃ π, IsTrace K π ∧ satPrefix K (env ++ [π]) qs m
  | false :: qs, m => ∀ π, IsTrace K π → satPrefix K (env ++ [π]) qs m

/-- `φ` is finite-state satisfiable if some finite Kripke structure satisfies it. -/
def HasFiniteModel (φ : HyperLTL1) : Prop :=
  ∃ K : Kripke, satPrefix K [] φ.quantifiers φ.matrix

/-- Explicit Cantor-pair encoding of `PropForm`. -/
def encodeProp : PropForm → Nat
  | .atom i p => Nat.pair 0 (Nat.pair i p)
  | .bot => Nat.pair 1 0
  | .neg a => Nat.pair 2 (encodeProp a)
  | .and a b => Nat.pair 3 (Nat.pair (encodeProp a) (encodeProp b))
  | .or a b => Nat.pair 4 (Nat.pair (encodeProp a) (encodeProp b))

/-- Explicit Cantor-pair encoding of `Temp1Form`. -/
def encodeTemp1 : Temp1Form → Nat
  | .eventually p => Nat.pair 0 (encodeProp p)
  | .always p => Nat.pair 1 (encodeProp p)
  | .bot => Nat.pair 2 0
  | .neg a => Nat.pair 3 (encodeTemp1 a)
  | .and a b => Nat.pair 4 (Nat.pair (encodeTemp1 a) (encodeTemp1 b))
  | .or a b => Nat.pair 5 (Nat.pair (encodeTemp1 a) (encodeTemp1 b))

/-- Explicit encoding of a quantifier prefix. -/
def encodeBools : List Bool → Nat
  | [] => 0
  | b :: bs => Nat.pair (if b then 1 else 0) (encodeBools bs) + 1

/-- Explicit encoding of a `HyperLTL¹(F, G)` sentence. -/
def encodeHyperLTL1 (φ : HyperLTL1) : Nat :=
  Nat.pair (encodeBools φ.quantifiers) (encodeTemp1 φ.matrix)

/-- **CS-D-VER-0072 (Mascle & Zimmermann, CSL 2020)**:
    is finite-state satisfiability decidable for `HyperLTL¹(F, G)`? -/
def Goal : Prop :=
  ∃ dec : Nat → Nat,
    Nat.Partrec (fun n => Part.some (dec n)) ∧
    ∀ φ : HyperLTL1, (dec (encodeHyperLTL1 φ) ≠ 0) ↔ HasFiniteModel φ

end Boundless.Problems.Curated.HyperLTL1FiniteSat
