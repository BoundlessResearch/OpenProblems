/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B150db-DB743): Meyer–Starke
Conjecture 14.1, digraph case: is a finite digraph strictly above `st-Con` exactly when its CSP is
solved by an `n`-almost symmetric linear monadic Datalog program whose rule bodies are directed
paths of bounded length?

Source: S. Meyer and F. Starke, "Almost Symmetric Linear Arc Monadic Datalog and Transitive
Tournaments", arXiv:2606.24711v3 (November 2026), Conjecture 14.1: "A structure B lies strictly
above st-Con if and only if there are n, m ∈ N such that CSP(B) is solved by an n-almost symmetric
linear monadic Datalog program, where for every rule the canonical database of its body is a
directed path of length at most m."

What `Goal` states: for every finite digraph `B` (nonempty vertex set `Fin N`, loops allowed),
`B` is strictly above `st-Con` iff there are `n, m` and a linear monadic Datalog program over the
edge relation that is `n`-almost symmetric, whose every rule body has as canonical database a
directed path with at most `m` edges, and that solves `CSP(B)`.

Modelling choices:
* Scope: `B` is restricted to digraphs (one binary relation), the setting in which "directed path"
  has its literal meaning and in which the source's examples (Section 12, Example 12.3) live. The
  source states the conjecture for arbitrary finite structures without defining a directed path
  for other signatures; read literally over all signatures it fails (a one-element structure with
  one empty unary relation is strictly above `st-Con`, but its CSP needs a rule body with a unary
  atom). So `Goal` is the digraph case of Conjecture 14.1.
* Order (Section 2.3): `A ≤ B` iff there is a minion homomorphism `Pol(A) → Pol(B)`, i.e. an
  arity-preserving map commuting with minors `f_σ(t) = f(t ∘ σ)`; polymorphisms have arity `≥ 1`.
  `B` is strictly above `st-Con` iff `st-Con ≤ B` and not `B ≤ st-Con`. `st-Con` is the
  `{source, target, E}`-structure on `{s, t} = {0, 1}` with `source = {0}`, `target = {1}`,
  `E = {(0,0), (0,1), (1,1)}`, so its polymorphisms are the monotone maps `f` with `f(0,…,0) = 0`
  and `f(1,…,1) = 1`.
* Datalog (Section 2.6): IDBs are unary plus the nullary goal `G`; linear means at most one IDB
  atom in a body; the goal never occurs in a body (the source's footnote shows this is inessential).
  Variables are natural numbers. Derivations are least fixpoints. A program solves `CSP(B)` if it
  derives `G` on a finite digraph `A` iff `A` has no homomorphism to `B`.
* `n`-almost symmetric: a quasi-order on the IDBs with no strict chain of `n + 2` elements such that
  each rule `P₀(x₀) :- P₁(x₁) ∧ φ` has `P₀ ≤ P₁`, and if also `P₁ ≤ P₀` the program contains the
  reversed rule `P₁(x₁) :- P₀(x₀) ∧ φ` (same `φ` up to order of conjuncts).
* Canonical database of a body (Section 2.2): its elements are the variables of the body (of the
  edge atoms and of the IDB atom), its edges the edge atoms. It is a directed path of length
  `ℓ ≤ m` if the variables can be listed without repetition as `a₀, …, a_ℓ` with the edge set equal
  to `{(a_i, a_{i+1})}`. A body without variables is not a path.
-/
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Fintype.Basic

namespace Boundless.Problems.Curated.AlmostSymmetricLinearMonadicDatalogStCon

/-- Polymorphisms of arity `a + 1` of a digraph on `Fin N`. -/
def Pol {N : ℕ} (B : Digraph (Fin N)) (a : ℕ) : Type :=
  {f : (Fin (a + 1) → Fin N) → Fin N //
    ∀ x y : Fin (a + 1) → Fin N, (∀ i, B.Adj (x i) (y i)) → B.Adj (f x) (f y)}

/-- Polymorphisms of arity `a + 1` of `st-Con`. -/
def PolStCon (a : ℕ) : Type :=
  {f : (Fin (a + 1) → Fin 2) → Fin 2 //
    f (fun _ => 0) = 0 ∧ f (fun _ => 1) = 1 ∧
    ∀ x y : Fin (a + 1) → Fin 2, (∀ i, x i ≤ y i) → f x ≤ f y}

/-- A minion homomorphism `Pol(st-Con) → Pol(B)`. -/
def MinionHomFrom {N : ℕ} (B : Digraph (Fin N)) : Prop :=
  ∃ ξ : ∀ a, PolStCon a → Pol B a,
    ∀ (a b : ℕ) (f : PolStCon a) (σ : Fin (a + 1) → Fin (b + 1))
      (g : PolStCon b), (∀ t, g.1 t = f.1 (t ∘ σ)) →
      ∀ t, (ξ b g).1 t = (ξ a f).1 (t ∘ σ)

/-- A minion homomorphism `Pol(B) → Pol(st-Con)`. -/
def MinionHomTo {N : ℕ} (B : Digraph (Fin N)) : Prop :=
  ∃ ξ : ∀ a, Pol B a → PolStCon a,
    ∀ (a b : ℕ) (f : Pol B a) (σ : Fin (a + 1) → Fin (b + 1))
      (g : Pol B b), (∀ t, g.1 t = f.1 (t ∘ σ)) →
      ∀ t, (ξ b g).1 t = (ξ a f).1 (t ∘ σ)

/-- `B` lies strictly above `st-Con`. -/
def StrictlyAboveStCon {N : ℕ} (B : Digraph (Fin N)) : Prop :=
  MinionHomFrom B ∧ ¬ MinionHomTo B

/-- Rule heads: the goal, or a unary IDB `p` on variable `x`. -/
inductive Head (I : ℕ) where
  | goal : Head I
  | idb : Fin I → ℕ → Head I

/-- A linear monadic rule over the edge relation with `I` unary IDBs. -/
structure Rule (I : ℕ) where
  head : Head I
  bodyIdb : Option (Fin I × ℕ)
  edges : List (ℕ × ℕ)

/-- A linear monadic Datalog program. -/
structure Program where
  I : ℕ
  rules : List (Rule I)

/-- Least fixpoint of the unary IDBs of `prog` on a digraph `A`. -/
inductive Derives (prog : Program) {K : ℕ} (A : Digraph (Fin K)) : Fin prog.I → Fin K → Prop
  | rule (r : Rule prog.I) (hr : r ∈ prog.rules) (p : Fin prog.I) (x : ℕ) (s : ℕ → Fin K)
      (hh : r.head = Head.idb p x)
      (he : ∀ e ∈ r.edges, A.Adj (s e.1) (s e.2))
      (hb : ∀ q y, r.bodyIdb = some (q, y) → Derives prog A q (s y)) :
      Derives prog A p (s x)

/-- `prog` derives the goal on `A`. -/
def DerivesGoal (prog : Program) {K : ℕ} (A : Digraph (Fin K)) : Prop :=
  ∃ r ∈ prog.rules, r.head = Head.goal ∧ ∃ s : ℕ → Fin K,
    (∀ e ∈ r.edges, A.Adj (s e.1) (s e.2)) ∧
    ∀ q y, r.bodyIdb = some (q, y) → Derives prog A q (s y)

/-- A digraph homomorphism `A → B` exists. -/
def HomExists {K N : ℕ} (A : Digraph (Fin K)) (B : Digraph (Fin N)) : Prop :=
  ∃ h : Fin K → Fin N, ∀ u v, A.Adj u v → B.Adj (h u) (h v)

/-- `prog` solves `CSP(B)`. -/
def Solves (prog : Program) {N : ℕ} (B : Digraph (Fin N)) : Prop :=
  ∀ (K : ℕ) (A : Digraph (Fin K)), DerivesGoal prog A ↔ ¬ HomExists A B

/-- `prog` is `n`-almost symmetric. -/
def AlmostSymmetric (prog : Program) (n : ℕ) : Prop :=
  ∃ le : Fin prog.I → Fin prog.I → Prop,
    (∀ p, le p p) ∧ (∀ p q r, le p q → le q r → le p r) ∧
    (¬ ∃ c : Fin (n + 2) → Fin prog.I, ∀ i j : Fin (n + 2), i < j → le (c i) (c j) ∧ ¬ le (c j) (c i)) ∧
    ∀ r ∈ prog.rules, ∀ p₀ x₀ p₁ x₁, r.head = Head.idb p₀ x₀ → r.bodyIdb = some (p₁, x₁) →
      le p₀ p₁ ∧ (le p₁ p₀ → ∃ r' ∈ prog.rules, r'.head = Head.idb p₁ x₁ ∧
        r'.bodyIdb = some (p₀, x₀) ∧ ∀ e, e ∈ r'.edges ↔ e ∈ r.edges)

/-- Variables of the body of `r`. -/
def bodyVar {I : ℕ} (r : Rule I) (v : ℕ) : Prop :=
  (∃ p, r.bodyIdb = some (p, v)) ∨ ∃ e ∈ r.edges, e.1 = v ∨ e.2 = v

/-- The canonical database of the body of `r` is a directed path with at most `m` edges. -/
def BodyIsPath {I : ℕ} (r : Rule I) (m : ℕ) : Prop :=
  ∃ (ℓ : ℕ) (a : Fin (ℓ + 1) → ℕ), ℓ ≤ m ∧ Function.Injective a ∧
    (∀ v, bodyVar r v ↔ ∃ i, a i = v) ∧
    ∀ u v, (u, v) ∈ r.edges ↔ ∃ i : Fin ℓ, u = a i.castSucc ∧ v = a i.succ

/-- Meyer–Starke Conjecture 14.1 for digraphs. -/
def Goal : Prop :=
  ∀ (N : ℕ) (B : Digraph (Fin N)), 1 ≤ N →
    (StrictlyAboveStCon B ↔
      ∃ (n m : ℕ) (prog : Program), AlmostSymmetric prog n ∧ (∀ r ∈ prog.rules, BodyIsPath r m) ∧
        Solves prog B)

end Boundless.Problems.Curated.AlmostSymmetricLinearMonadicDatalogStCon
