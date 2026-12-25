/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B154db-SE754): is Hutchins'
pure subtype system System λ◁ type safe (progress and preservation)?

Sources: D. Hutchins, "Pure Subtype Systems: A Type Theory for Extensible Software", PhD thesis,
University of Edinburgh, 2009, Chapter 2 (Figure 2.1: syntax and reduction; Figure 2.2:
declarative subtyping and well-formedness; Section 2.5: type safety, where Theorems 2.5.11
(Progress) and 2.5.12 (Preservation) are proved only under Conjecture 2.5.9, transitivity
elimination, and "the type safety ... remains an open question"); the same system appears in
Hutchins, "Pure subtype systems", POPL 2010. V. Pasquale and Á. García-Pérez, "Towards the type
safety of Pure Subtype Systems" (arXiv:2407.13882v2, CSL 2026) state that "the type safety of PSS
has remained an open problem for more than a decade"; v1 of that preprint left "proving the
type safety of Hutchins' theory" for future work.

What `Goal` states: Hutchins' two type-safety theorems for the declarative system, verbatim in
content:
* Progress (Theorem 2.5.11): if `∅ ⊣ t wf` then `t` is a value (`Top` or a function) or
  `t ⟶ t'` for some `t'`;
* Preservation (Theorem 2.5.12): if `Γ ⊣ t ≤wf u` and `t ⟶ t'` then `Γ ⊣ t' ≤wf u`.
A refutation of either conjunct refutes type safety.

Modelling choices:
* Terms use de Bruijn indices: `var i`, `top`, `lam t u` (`λx ≤ t. u`; `u` is under one binder,
  `t` is not), `app t u`. This replaces Hutchins' identification of α-equivalent named terms.
  `lift d c` adds `d` to indices `≥ c`; `subst j s u` is the capture-avoiding `[x ↦ s]u` for the
  variable with index `j` (indices above `j` are decremented, `s` is lifted under binders).
* Reduction `⟶` is full β-reduction closed under every context
  `C ::= [] | C(t) | t(C) | λx ≤ C. t | λx ≤ t. C` (rules E-APP, E-CONG of Figure 2.1).
* A context `Γ` is a list of bounds, innermost first; the bound of `var i` is `Γ[i]` lifted by
  `i + 1` (so it lives in the scope of `Γ`). Freshness side conditions (`x ∉ dom Γ`) are automatic
  with de Bruijn indices.
* One inductive `Derives Γ J` holds all judgments of Figure 2.2: `Γ wf` (`ctxOk`), `Γ ⊣ t wf`,
  `Γ ⊣ t ◁ u` for `◁ ∈ {≤, ≡}` (rules DS-TRANS, DS-SYM, DS-EQ, DS-VAR, DS-TOP, DS-FUN, DS-APP,
  DS-ETOP, DS-EVAR, DS-EAPP; rules written with `◁` are instantiated for both relations) and
  well-subtyping `Γ ⊣ t ◁wf u` (W-SUB). DS-TRANS requires the middle term to be well-formed, as in
  the source; the other ◁ rules carry no well-formedness premises (the source's choice).
* Universes (Section 2.3.4) are omitted, as Hutchins does for the core system.
-/
import Mathlib.Data.List.Basic

namespace Boundless.Problems.Curated.PureSubtypeSystemTypeSafety

/-- Terms of System λ◁ (de Bruijn): `lam t u` is `λx ≤ t. u`. -/
inductive Term where
  | var : ℕ → Term
  | top : Term
  | lam : Term → Term → Term
  | app : Term → Term → Term

/-- Add `d` to every free index `≥ c`. -/
def lift (d : ℕ) : ℕ → Term → Term
  | c, .var i => if c ≤ i then .var (i + d) else .var i
  | _, .top => .top
  | c, .lam t u => .lam (lift d c t) (lift d (c + 1) u)
  | c, .app t u => .app (lift d c t) (lift d c u)

/-- `subst j s u`: replace index `j` by `s` (lifted by `j`), decrementing indices above `j`. -/
def subst (s : Term) : ℕ → Term → Term
  | j, .var i => if i < j then .var i else if i = j then lift j 0 s else .var (i - 1)
  | _, .top => .top
  | j, .lam t u => .lam (subst s j t) (subst s (j + 1) u)
  | j, .app t u => .app (subst s j t) (subst s j u)

/-- Values: `Top` and functions. -/
def IsValue : Term → Prop
  | .top => True
  | .lam _ _ => True
  | _ => False

/-- One-step reduction (E-APP closed under all contexts, E-CONG). -/
inductive Step : Term → Term → Prop
  | beta (t u s : Term) : Step (.app (.lam t u) s) (subst s 0 u)
  | appL {t t' : Term} (u : Term) : Step t t' → Step (.app t u) (.app t' u)
  | appR (t : Term) {u u' : Term} : Step u u' → Step (.app t u) (.app t u')
  | lamBound {t t' : Term} (u : Term) : Step t t' → Step (.lam t u) (.lam t' u)
  | lamBody (t : Term) {u u' : Term} : Step u u' → Step (.lam t u) (.lam t u')

/-- The two type relations `≤` and `≡`. -/
inductive Rel where
  | le
  | eq

/-- Judgment forms of Figure 2.2 (the context is the index of `Derives`). -/
inductive Judgment where
  | ctxOk
  | wf (t : Term)
  | rel (r : Rel) (t u : Term)
  | wrel (r : Rel) (t u : Term)

/-- Derivability in Hutchins' declarative system (Figure 2.2). -/
inductive Derives : List Term → Judgment → Prop
  /- DS-TRANS -/
  | trans {Γ : List Term} {r : Rel} {s t u : Term} :
      Derives Γ (.rel r s t) → Derives Γ (.rel r t u) → Derives Γ (.wf t) → Derives Γ (.rel r s u)
  /- DS-SYM -/
  | symm {Γ : List Term} {t u : Term} : Derives Γ (.rel .eq u t) → Derives Γ (.rel .eq t u)
  /- DS-EQ -/
  | eqLe {Γ : List Term} {t u : Term} : Derives Γ (.rel .eq t u) → Derives Γ (.rel .le t u)
  /- DS-VAR -/
  | var {Γ : List Term} (i : ℕ) : Derives Γ (.rel .eq (.var i) (.var i))
  /- DS-TOP -/
  | top {Γ : List Term} : Derives Γ (.rel .eq .top .top)
  /- DS-FUN -/
  | fn {Γ : List Term} {r : Rel} {t t' u u' : Term} :
      Derives Γ (.rel .eq t t') → Derives (t :: Γ) (.rel r u u') →
        Derives Γ (.rel r (.lam t u) (.lam t' u'))
  /- DS-APP -/
  | app {Γ : List Term} {r : Rel} {t t' u u' : Term} :
      Derives Γ (.rel r t t') → Derives Γ (.rel .eq u u') →
        Derives Γ (.rel r (.app t u) (.app t' u'))
  /- DS-ETOP -/
  | eTop {Γ : List Term} (t : Term) : Derives Γ (.rel .le t .top)
  /- DS-EVAR: `x ≤ t ∈ Γ` -/
  | eVar {Γ : List Term} {i : ℕ} {b : Term} :
      Γ[i]? = some b → Derives Γ (.rel .le (.var i) (lift (i + 1) 0 b))
  /- DS-EAPP -/
  | eApp {Γ : List Term} (t u s : Term) : Derives Γ (.rel .eq (.app (.lam t u) s) (subst s 0 u))
  /- W-SUB -/
  | wsub {Γ : List Term} {r : Rel} {t u : Term} :
      Derives Γ (.wf t) → Derives Γ (.wf u) → Derives Γ (.rel r t u) → Derives Γ (.wrel r t u)
  /- W-GAM1 -/
  | ctxNil : Derives [] .ctxOk
  /- W-GAM2 -/
  | ctxCons {Γ : List Term} {t : Term} :
      Derives Γ .ctxOk → Derives Γ (.wf t) → Derives (t :: Γ) .ctxOk
  /- W-VAR -/
  | wfVar {Γ : List Term} {i : ℕ} : Derives Γ .ctxOk → i < Γ.length → Derives Γ (.wf (.var i))
  /- W-TOP -/
  | wfTop {Γ : List Term} : Derives Γ .ctxOk → Derives Γ (.wf .top)
  /- W-FUN -/
  | wfFun {Γ : List Term} {t u : Term} : Derives (t :: Γ) (.wf u) → Derives Γ (.wf (.lam t u))
  /- W-APP -/
  | wfApp {Γ : List Term} {t u s : Term} :
      Derives Γ (.wrel .le t (.lam s .top)) → Derives Γ (.wrel .le u s) →
        Derives Γ (.wf (.app t u))

/-- Progress (Hutchins, Theorem 2.5.11). -/
def Progress : Prop :=
  ∀ t : Term, Derives [] (.wf t) → IsValue t ∨ ∃ t', Step t t'

/-- Preservation (Hutchins, Theorem 2.5.12). -/
def Preservation : Prop :=
  ∀ (Γ : List Term) (t u t' : Term),
    Derives Γ (.wrel .le t u) → Step t t' → Derives Γ (.wrel .le t' u)

/-- Type safety of System λ◁: progress and preservation. -/
def Goal : Prop := Progress ∧ Preservation

end Boundless.Problems.Curated.PureSubtypeSystemTypeSafety
