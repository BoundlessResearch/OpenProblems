/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B136db-SE701): are the equational
axioms of probabilistic Kleene algebra with angelic nondeterminism (`PKA`) complete?

Question: Ong, Ma and Kozen (Probability and Angelic Nondeterminism with Multiset Semantics,
arXiv:2412.06754, PLDI 2025) give expressions
`e ::= x | a | skip | fail | e₁ & e₂ | e₁ ⊕_r e₂ | e₁ ; e₂ | fix x. e` (linear recursion: the left
operand of `;` is closed; productivity: recursion variables are guarded), interpreted as probability
distributions over multisets of strings, and list sound equations in Table 2, writing "We do not
know whether the axioms of Table 2 are complete." Ong and Kozen (A Decision Procedure for
Probabilistic Kleene Algebra with Angelic Nondeterminism, arXiv:2507.10980v2, October 2026, Sec. 6)
repeat: "Another major open question is completeness ... the completeness question was left open."

What `Goal` states: for all closed well-formed expressions `e₁`, `e₂` with the same semantics,
`e₁ = e₂` is derivable from the 17 equations of Table 2 and the fixpoint rule
`d = e[d/x] ⇔ d = fix x. e`, closed under equivalence and congruence.

Formalisation choices:
* The fixpoint rule is stated as in Table 2, with no closedness condition on `d` or on `fix x. e`.
  Its only side conditions are that `fix x. e` is productive (`pkaGuarded x e`, part of the paper's
  well-formedness of `fix x. e`) and that `e[d/x]` involves no variable capture (`pkaFreeFor`), the
  usual condition under which the naive substitution `pkaSubst` is the paper's substitution.
  Expressions are not quotiented by α-equivalence; renaming bound variables is derivable from the
  fixpoint rule when no capture occurs.
* Skew associativity is required only when `rs < 1`, where `(s - rs)/(1 - rs)` is defined; weights
  are real numbers in `[0, 1]`.
* Productivity (`pkaGuarded`) counts `fail` as a guard as well as actions, a slightly larger class of
  expressions than the paper's, on which the semantics is still determined by finite unfoldings.
* Semantics: `evalPKATrunc (k + 1) k` computes the marginal of the denotation on multisets of strings
  of length at most `k` (exact for productive expressions, since every unfolding emits a letter or
  fails); two expressions are equivalent when all finite marginals agree, which determines the
  measure (the paper's ultrametric on distributions).
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Multiset.Basic

namespace Boundless.Problems.Curated.ProbabilisticKleeneAngelicCompleteness

/-- Syntax of `PKA` expressions over action alphabet `Nat`, recursion variables `Nat`,
and real probability weights `r : ℝ`. -/
inductive PKAExpr where
  | var (x : Nat)
  | act (a : Nat)
  | skip
  | fail
  | choice (e₁ e₂ : PKAExpr)
  | prob (r : ℝ) (e₁ e₂ : PKAExpr)
  | seq (e₁ e₂ : PKAExpr)
  | fix (x : Nat) (body : PKAExpr)

/-- Free recursion variables of a `PKAExpr`. -/
def pkaFreeVars : PKAExpr → Finset Nat
  | .var x => {x}
  | .act _ => ∅
  | .skip => ∅
  | .fail => ∅
  | .choice e₁ e₂ => pkaFreeVars e₁ ∪ pkaFreeVars e₂
  | .prob _ e₁ e₂ => pkaFreeVars e₁ ∪ pkaFreeVars e₂
  | .seq e₁ e₂ => pkaFreeVars e₁ ∪ pkaFreeVars e₂
  | .fix x body => (pkaFreeVars body).erase x

/-- Syntactic productivity witness: every execution branch of `e` emits at least one
action $a \in \Sigma$ (or fails), so `e` never accepts the empty string $\varepsilon$. -/
def pkaProducesAction : PKAExpr → Prop
  | .var _ => False
  | .act _ => True
  | .skip => False
  | .fail => True
  | .choice e₁ e₂ => pkaProducesAction e₁ ∧ pkaProducesAction e₂
  | .prob _ e₁ e₂ => pkaProducesAction e₁ ∧ pkaProducesAction e₂
  | .seq e₁ e₂ => pkaProducesAction e₁ ∨ pkaProducesAction e₂
  | .fix _ body => pkaProducesAction body

/-- Productivity condition for `fix x. e`: every path from the root of `e` to a free
occurrence of `x` passes through at least one action $a \in \Sigma$ (via the left operand
of sequential composition). -/
def pkaGuarded (x : Nat) : PKAExpr → Prop
  | .var y => y ≠ x
  | .act _ => True
  | .skip => True
  | .fail => True
  | .choice e₁ e₂ => pkaGuarded x e₁ ∧ pkaGuarded x e₂
  | .prob _ e₁ e₂ => pkaGuarded x e₁ ∧ pkaGuarded x e₂
  | .seq e₁ e₂ => pkaGuarded x e₁ ∧ (pkaProducesAction e₁ ∨ pkaGuarded x e₂)
  | .fix y body => if y = x then True else pkaGuarded x body

/-- Well-formedness of a `PKAExpr`: valid probability weights $r \in [0, 1]$,
closed left operand in every sequential composition `e₁ ; e₂`, and guardedness of every
fixpoint `fix x. body`. -/
def pkaWellFormed : PKAExpr → Prop
  | .var _ => True
  | .act _ => True
  | .skip => True
  | .fail => True
  | .choice e₁ e₂ => pkaWellFormed e₁ ∧ pkaWellFormed e₂
  | .prob r e₁ e₂ => (0 ≤ r ∧ r ≤ 1) ∧ pkaWellFormed e₁ ∧ pkaWellFormed e₂
  | .seq e₁ e₂ => pkaFreeVars e₁ = ∅ ∧ pkaWellFormed e₁ ∧ pkaWellFormed e₂
  | .fix x body => pkaGuarded x body ∧ pkaWellFormed body

/-- A closed, well-formed (linearly recursive and productive) `PKA` expression. -/
def pkaClosed (e : PKAExpr) : Prop :=
  pkaWellFormed e ∧ pkaFreeVars e = ∅

/-- `d` is free for `x` in `e`: substituting `d` for the free occurrences of `x` in `e` captures no
free variable of `d` under a binder `fix y`. -/
def pkaFreeFor (x : Nat) (d : PKAExpr) : PKAExpr → Prop
  | .var _ => True
  | .act _ => True
  | .skip => True
  | .fail => True
  | .choice e₁ e₂ => pkaFreeFor x d e₁ ∧ pkaFreeFor x d e₂
  | .prob _ e₁ e₂ => pkaFreeFor x d e₁ ∧ pkaFreeFor x d e₂
  | .seq e₁ e₂ => pkaFreeFor x d e₁ ∧ pkaFreeFor x d e₂
  | .fix y body =>
    if y = x then True else (x ∉ pkaFreeVars body ∨ y ∉ pkaFreeVars d) ∧ pkaFreeFor x d body

/-- Substitution `e[d/x]` of `d` for the free occurrences of `x` (capture-free when
`pkaFreeFor x d e`). -/
def pkaSubst (x : Nat) (d : PKAExpr) : PKAExpr → PKAExpr
  | .var y => if y = x then d else .var y
  | .act a => .act a
  | .skip => .skip
  | .fail => .fail
  | .choice e₁ e₂ => .choice (pkaSubst x d e₁) (pkaSubst x d e₂)
  | .prob r e₁ e₂ => .prob r (pkaSubst x d e₁) (pkaSubst x d e₂)
  | .seq e₁ e₂ => .seq (pkaSubst x d e₁) (pkaSubst x d e₂)
  | .fix y body => if y = x then .fix y body else .fix y (pkaSubst x d body)

/-- Finite-support distribution over multisets of strings (represented as weighted lists
of string-lists; probability mass is aggregated over equal `Multiset (List Nat)` values). -/
abbrev PKADist := List (ℝ × List (List Nat))

/-- Dirac distribution on the singleton multiset `{| [] |}` (`skip`). -/
def pkaDistSkip : PKADist := [(1, [[]])]

/-- Dirac distribution on the empty multiset `{| |}` (`fail`). -/
def pkaDistFail : PKADist := [(1, [])]

/-- Dirac distribution on `{| [a] |}` truncated to string length at most `k`. -/
def pkaDistAct (k a : Nat) : PKADist :=
  if k = 0 then [(1, [])] else [(1, [[a]])]

/-- Convex combination $r \cdot d_1 + (1 - r) \cdot d_2$. -/
noncomputable def pkaDistProb (r : ℝ) (d₁ d₂ : PKADist) : PKADist :=
  d₁.map (fun p => (r * p.1, p.2)) ++ d₂.map (fun p => ((1 - r) * p.1, p.2))

/-- Independent multiset-union product $(d_1 \otimes d_2) \circ \uplus^{-1}$. -/
noncomputable def pkaDistChoice (d₁ d₂ : PKADist) : PKADist :=
  d₁.flatMap (fun p₁ => d₂.map (fun p₂ => (p₁.1 * p₂.1, p₁.2 ++ p₂.2)))

/-- Prepend string `w` to every string in each outcome, dropping strings of length `> k`. -/
def pkaDistShift (k : Nat) (w : List Nat) (d : PKADist) : PKADist :=
  d.map (fun p => (p.1, (p.2.map (fun u => w ++ u)).filter (fun s => s.length ≤ k)))

/-- Independent bind of a list of strings `ws` against `eval2`, truncated to length `≤ k`. -/
noncomputable def pkaBindStrings (k : Nat) (eval2 : Nat → PKADist) : List (List Nat) → PKADist
  | [] => pkaDistFail
  | w :: ws =>
    let dHead :=
      if w.length ≤ k then pkaDistShift k w (eval2 (k - w.length))
      else pkaDistFail
    pkaDistChoice dHead (pkaBindStrings k eval2 ws)

/-- Kleisli sequential composition $d_1 \mathbin{\gg\!=} (-\bullet \llbracket e_2 \rrbracket)$
truncated to string length `≤ k`. -/
noncomputable def pkaDistSeq (k : Nat) (d₁ : PKADist) (eval2 : Nat → PKADist) : PKADist :=
  d₁.flatMap (fun p => (pkaBindStrings k eval2 p.2).map (fun q => (p.1 * q.1, q.2)))

/-- Exact truncated denotational semantics of a `PKAExpr` up to string length `k`
with fixpoint unfolding budget `fuel`. For any closed productive expression, `fuel = k + 1`
produces the exact marginal distribution on $\mathbb{N}^{\Sigma^{\le k}}$. -/
noncomputable def evalPKATrunc (fuel : Nat) (k : Nat) (env : Nat → Nat → PKADist) :
    PKAExpr → PKADist
  | .var x => env x k
  | .act a => pkaDistAct k a
  | .skip => pkaDistSkip
  | .fail => pkaDistFail
  | .choice e₁ e₂ => pkaDistChoice (evalPKATrunc fuel k env e₁) (evalPKATrunc fuel k env e₂)
  | .prob r e₁ e₂ => pkaDistProb r (evalPKATrunc fuel k env e₁) (evalPKATrunc fuel k env e₂)
  | .seq e₁ e₂ =>
    let d₁ := evalPKATrunc fuel k env e₁
    pkaDistSeq k d₁ (fun k' => evalPKATrunc fuel k' env e₂)
  | .fix x body =>
    match fuel with
    | 0 => pkaDistFail
    | fuel' + 1 =>
      let env' : Nat → Nat → PKADist := fun y k' =>
        if y = x then evalPKATrunc fuel' k' env (.fix x body) else env y k'
      evalPKATrunc (fuel' + 1) k env' body

/-- Exact probability mass assigned by `d : PKADist` to a multiset of strings
`m : Multiset (List Nat)`. -/
noncomputable def pkaPMF (d : PKADist) (m : Multiset (List Nat)) : ℝ :=
  (d.filter (fun p => decide (Multiset.ofList p.2 = m))).foldl (fun acc p => acc + p.1) 0

/-- Semantic equivalence of two `PKA` expressions: their marginal distributions on
$\mathbb{N}^{\Sigma^{\le k}}$ coincide for every truncation length $k \in \mathbb{N}$
and every finite multiset of strings $m$. -/
def PKASemEquiv (e₁ e₂ : PKAExpr) : Prop :=
  ∀ (k : Nat) (m : Multiset (List Nat)),
    pkaPMF (evalPKATrunc (k + 1) k (fun _ _ => pkaDistFail) e₁) m =
    pkaPMF (evalPKATrunc (k + 1) k (fun _ _ => pkaDistFail) e₂) m

/-- Derivability from Table 2 of Ong, Ma and Kozen (arXiv:2412.06754): the 17 equations and the
fixpoint rule, with equivalence and congruence rules. -/
inductive PKAProvable : PKAExpr → PKAExpr → Prop where
  | refl (e : PKAExpr) : PKAProvable e e
  | symm {e₁ e₂ : PKAExpr} : PKAProvable e₁ e₂ → PKAProvable e₂ e₁
  | trans {e₁ e₂ e₃ : PKAExpr} : PKAProvable e₁ e₂ → PKAProvable e₂ e₃ → PKAProvable e₁ e₃
  | congChoice {e₁ e₁' e₂ e₂' : PKAExpr} :
      PKAProvable e₁ e₁' → PKAProvable e₂ e₂' →
      PKAProvable (.choice e₁ e₂) (.choice e₁' e₂')
  | congProb (r : ℝ) {e₁ e₁' e₂ e₂' : PKAExpr} :
      0 ≤ r → r ≤ 1 →
      PKAProvable e₁ e₁' → PKAProvable e₂ e₂' →
      PKAProvable (.prob r e₁ e₂) (.prob r e₁' e₂')
  | congSeq {e₁ e₁' e₂ e₂' : PKAExpr} :
      PKAProvable e₁ e₁' → PKAProvable e₂ e₂' →
      PKAProvable (.seq e₁ e₂) (.seq e₁' e₂')
  | congFix (x : Nat) {e e' : PKAExpr} :
      PKAProvable e e' → PKAProvable (.fix x e) (.fix x e')
  -- 1. Commutativity of &
  | choiceComm (e₁ e₂ : PKAExpr) :
      PKAProvable (.choice e₁ e₂) (.choice e₂ e₁)
  -- 2. Associativity of &
  | choiceAssoc (e₁ e₂ e₃ : PKAExpr) :
      PKAProvable (.choice e₁ (.choice e₂ e₃)) (.choice (.choice e₁ e₂) e₃)
  -- 3. Identity of &
  | choiceFail (e : PKAExpr) :
      PKAProvable (.choice e .fail) e
  -- 4. Skew commutativity of ⊕
  | probComm (r : ℝ) (e₁ e₂ : PKAExpr) :
      0 ≤ r → r ≤ 1 →
      PKAProvable (.prob r e₁ e₂) (.prob (1 - r) e₂ e₁)
  -- 5. Skew associativity of ⊕ (guarded by r * s < 1 so 1 - r * s ≠ 0)
  | probAssoc (r s : ℝ) (e₁ e₂ e₃ : PKAExpr) :
      0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 → r * s < 1 →
      PKAProvable (.prob s (.prob r e₁ e₂) e₃)
                  (.prob (r * s) e₁ (.prob ((s - r * s) / (1 - r * s)) e₂ e₃))
  -- 6. ⊕-elimination
  | probOne (e₁ e₂ : PKAExpr) :
      PKAProvable (.prob 1 e₁ e₂) e₁
  -- 7. Idempotence of ⊕
  | probIdem (r : ℝ) (e : PKAExpr) :
      0 ≤ r → r ≤ 1 →
      PKAProvable (.prob r e e) e
  -- 8. Associativity of ;
  | seqAssoc (e₁ e₂ e₃ : PKAExpr) :
      PKAProvable (.seq e₁ (.seq e₂ e₃)) (.seq (.seq e₁ e₂) e₃)
  -- 9. Left identity of ;
  | seqSkipL (e : PKAExpr) :
      PKAProvable (.seq .skip e) e
  -- 10. Right identity of ;
  | seqSkipR (e : PKAExpr) :
      PKAProvable (.seq e .skip) e
  -- 11. Left absorption of ;
  | seqFailL (e : PKAExpr) :
      PKAProvable (.seq .fail e) .fail
  -- 12. Right absorption of ;
  | seqFailR (e : PKAExpr) :
      PKAProvable (.seq e .fail) .fail
  -- 13. Right distributivity of ; over &
  | seqDistChoiceR (e₁ e₂ e₃ : PKAExpr) :
      PKAProvable (.seq (.choice e₁ e₂) e₃) (.choice (.seq e₁ e₃) (.seq e₂ e₃))
  -- 14. Right distributivity of ; over ⊕
  | seqDistProbR (r : ℝ) (e₁ e₂ e₃ : PKAExpr) :
      0 ≤ r → r ≤ 1 →
      PKAProvable (.seq (.prob r e₁ e₂) e₃) (.prob r (.seq e₁ e₃) (.seq e₂ e₃))
  -- 15. Right distributivity of & over ⊕
  | choiceDistProbR (r : ℝ) (e₁ e₂ e₃ : PKAExpr) :
      0 ≤ r → r ≤ 1 →
      PKAProvable (.choice (.prob r e₁ e₂) e₃) (.prob r (.choice e₁ e₃) (.choice e₂ e₃))
  -- 16. Atomic left distributivity of ; over &
  | actDistChoiceL (a : Nat) (e₁ e₂ : PKAExpr) :
      PKAProvable (.seq (.act a) (.choice e₁ e₂)) (.choice (.seq (.act a) e₁) (.seq (.act a) e₂))
  -- 17. Atomic left distributivity of ; over ⊕
  | actDistProbL (a : Nat) (r : ℝ) (e₁ e₂ : PKAExpr) :
      0 ≤ r → r ≤ 1 →
      PKAProvable (.seq (.act a) (.prob r e₁ e₂)) (.prob r (.seq (.act a) e₁) (.seq (.act a) e₂))
  -- 18a. Fixpoint rule, `d = fix x. e ⇒ d = e[d/x]`, as the unfolding `fix x. e = e[fix x. e/x]`
  | fixUnfold (x : Nat) (e : PKAExpr) :
      pkaGuarded x e → pkaFreeFor x (.fix x e) e →
      PKAProvable (.fix x e) (pkaSubst x (.fix x e) e)
  -- 18b. Fixpoint rule, `d = e[d/x] ⇒ d = fix x. e`
  | fixUnique (x : Nat) (d e : PKAExpr) :
      pkaGuarded x e → pkaFreeFor x d e →
      PKAProvable d (pkaSubst x d e) →
      PKAProvable d (.fix x e)

/-- Completeness: semantically equivalent closed well-formed expressions are provably equal. -/
def Goal : Prop :=
  ∀ e₁ e₂ : PKAExpr, pkaClosed e₁ → pkaClosed e₂ → PKASemEquiv e₁ e₂ → PKAProvable e₁ e₂

end Boundless.Problems.Curated.ProbabilisticKleeneAngelicCompleteness
