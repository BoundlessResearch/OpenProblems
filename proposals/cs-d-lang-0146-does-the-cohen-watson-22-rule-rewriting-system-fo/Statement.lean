/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B125db-SE668): does the
22-rule Cohen–Watson term rewriting system for signed base-4 arithmetic terminate (RTA List of
Open Problems #65)?

Source: C. Marché and H. Zantema, "The Termination Competition", RTA 2007, LNCS 4533, pp. 303–313
(https://pure.tue.nl/ws/files/2272691/Metis212168.pdf), on this system (TPDB
`TRS_Standard/Secret_06_TRS/cime1`): "Its termination status is unknown, and is indeed the problem
#65 in the RTA List of Open Problems." The system is from D. Cohen and P. Watson, "An Efficient
Representation of Arithmetic for Term Rewriting", RTA 1991, LNCS 488, pp. 240–251.

What `Goal` states: the one-step rewrite relation of the 22 rules (closed under substitutions and
contexts) admits no infinite reduction, i.e. its converse is well-founded.

Modelling choices:
* Signature: constants `0, 1, 2, 3, min` (`min` stands for `-1`) and binary `+`, `*`, `.`
  (`x . y` is `4x + y`); variables are indexed by `Nat` (`x = var 0`, `y = var 1`, `z = var 2`).
* The rules are exactly those of TPDB `cime1` (a plain TRS: no AC theory, full rewriting strategy).
* Rewriting is the usual one: an instance of a left-hand side is replaced by the same instance of the
  right-hand side at any position.
-/
namespace Boundless.Problems.Curated.CohenWatsonArithmeticTermination

/-- Terms over the Cohen–Watson signature. -/
inductive Term where
  | var (x : Nat)
  | c0
  | c1
  | c2
  | c3
  | cMin
  | add (t u : Term)
  | mul (t u : Term)
  | dot (t u : Term)

/-- Apply a substitution. -/
def Term.subst (σ : Nat → Term) : Term → Term
  | .var x => σ x
  | .c0 => .c0
  | .c1 => .c1
  | .c2 => .c2
  | .c3 => .c3
  | .cMin => .cMin
  | .add t u => .add (t.subst σ) (u.subst σ)
  | .mul t u => .mul (t.subst σ) (u.subst σ)
  | .dot t u => .dot (t.subst σ) (u.subst σ)

/-- The 22 rules of TPDB `TRS_Standard/Secret_06_TRS/cime1`. -/
def rules : List (Term × Term) :=
  let x := Term.var 0
  let y := Term.var 1
  let z := Term.var 2
  [ (.mul .c0 x, .c0),
    (.mul .c1 x, x),
    (.mul .c2 .c2, .dot .c1 .c0),
    (.mul .c3 x, .dot x (.mul .cMin x)),
    (.mul .cMin .cMin, .c1),
    (.mul .c2 .cMin, .dot .cMin .c2),
    (.mul (.dot x y) z, .dot (.mul x z) (.mul y z)),
    (.mul (.add y z) x, .add (.mul x y) (.mul x z)),
    (.add .c0 x, x),
    (.add x x, .mul .c2 x),
    (.add .c1 .c2, .c3),
    (.add .c1 .cMin, .c0),
    (.add .c2 .cMin, .c1),
    (.add .c3 x, .dot .c1 (.add .cMin x)),
    (.add (.dot x y) z, .dot x (.add y z)),
    (.add (.mul .c2 x) x, .mul .c3 x),
    (.add (.mul .cMin x) x, .c0),
    (.add (.mul .c2 x) (.mul .cMin x), x),
    (.dot .cMin .c3, .cMin),
    (.dot x .cMin, .dot (.add .cMin x) .c3),
    (.dot .c0 x, x),
    (.dot x (.dot y z), .dot (.add x y) z) ]

/-- One rewrite step: a rule instance at the root, closed under all contexts. -/
inductive Step : Term → Term → Prop where
  | root (l r : Term) (σ : Nat → Term) : (l, r) ∈ rules → Step (l.subst σ) (r.subst σ)
  | addL {t t' u : Term} : Step t t' → Step (.add t u) (.add t' u)
  | addR {t u u' : Term} : Step u u' → Step (.add t u) (.add t u')
  | mulL {t t' u : Term} : Step t t' → Step (.mul t u) (.mul t' u)
  | mulR {t u u' : Term} : Step u u' → Step (.mul t u) (.mul t u')
  | dotL {t t' u : Term} : Step t t' → Step (.dot t u) (.dot t' u)
  | dotR {t u u' : Term} : Step u u' → Step (.dot t u) (.dot t u')

/-- The Cohen–Watson system is terminating (no infinite rewrite sequence). -/
def Goal : Prop :=
  WellFounded (fun t' t => Step t t')

end Boundless.Problems.Curated.CohenWatsonArithmeticTermination
