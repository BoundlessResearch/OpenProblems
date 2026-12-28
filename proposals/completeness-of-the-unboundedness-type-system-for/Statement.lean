import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Nodup

/-!
# TC1119: Completeness of the Unboundedness Type System for General (Not-Necessarily-Safe) HORS

Primary source:
  David Barozzini, Paweł Parys, and Jan Wróblewski,
  "Unboundedness for Recursion Schemes: A Simpler Type System",
  arXiv:2204.11023 [cs.LO] (ICALP 2022), Sections 3, 5, and 6.
  URL: https://arxiv.org/abs/2204.11023

Open question context:
  Section 4 establishes soundness of the flag-annotated intersection type system for all HORS,
  while Theorem 1 / Lemma 5 prove completeness under the syntactic safety restriction.
  Whether completeness also holds for arbitrary (not-necessarily-safe) HORS is open.

Formalization notes:
  - Simple sorts `SortTy` and capture-free de Bruijn `Term` over `{a : o → o, b : o → o → o, c : o, ω : o}`,
    bound variables, nonterminals, typed lambdas, and applications.
  - `BetaDeltaStar` performs β- and δ-reductions; `extractBTree` and `HasABranchCount` count
    `a`-occurrences along finite `c`-terminated branches (excluding `ω`), defining `IsAUnbounded`.
  - `IsFiniteUnfolding` performs ONLY δ-unfolding (`nt X ↦ G.rules X`) and `etaOmega` cutoff
    (`nt X ↦ etaOmega (G.ntSort X)`) until no nonterminals remain — with NO β-reduction — so
    completeness cannot be bypassed by pre-normalizing `G` to a Böhm-tree prefix.
  - `HasProdType` formalizes the exact 4-rule flag-annotated intersection type system (`const`,
    `var`, `lam`, `app`) over `Flag := pr | np`, strict-positive `IType`, `Env := Finset (ℕ × Flag × IType)`,
    exact `(f_i = pr) ↔ (v_i > 0 ∨ Γ_i|pr ≠ ∅)`, and `dupl` over productive bindings.
  - Sanity theorem `example2_hasProdType` proves the exact Section 3 Example 2 derivation
    `∅ ⊢ λy. λz. y (y (a z)) : (2, (pr, (pr, r) → r) → (pr, r) → r)`.
-/

namespace DriveCurated.Batch215.TC1119

/-! ### Simple Sorts, Capture-Free De Bruijn Terms, and HORS -/

/-- Simple sorts generated from base sort `o`. -/
inductive SortTy where
  | o
  | arr (dom cod : SortTy)
  deriving DecidableEq, Repr

/-- Tree signature constants: unary `a`, binary `b`, nullary `c`, and nullary divergence `omega`. -/
inductive Const where
  | a
  | b
  | c
  | omega
  deriving DecidableEq, Repr

/-- De Bruijn lambda-terms over signature constants and nonterminals. -/
inductive Term where
  | const (cst : Const)
  | var (idx : ℕ)
  | nt (X : ℕ)
  | lam (α : SortTy) (body : Term)
  | app (fn arg : Term)
  deriving DecidableEq, Repr

/-- Sort of a signature constant. -/
def Const.sort : Const → SortTy
  | .a => .arr .o .o
  | .b => .arr .o (.arr .o .o)
  | .c => .o
  | .omega => .o

/-- Well-sortedness judgment `Δ ⊢ t : α` relative to nonterminal sort assignment `ntSort`. -/
inductive HasSort {numNT : ℕ} (ntSort : Fin numNT → SortTy) :
    List SortTy → Term → SortTy → Prop
  | const (Δ : List SortTy) (cst : Const) :
      HasSort ntSort Δ (.const cst) cst.sort
  | var (Δ : List SortTy) (idx : ℕ) (α : SortTy) :
      Δ[idx]? = some α →
      HasSort ntSort Δ (.var idx) α
  | nt (Δ : List SortTy) (X : Fin numNT) :
      HasSort ntSort Δ (.nt X.val) (ntSort X)
  | lam (Δ : List SortTy) (α β : SortTy) (body : Term) :
      HasSort ntSort (α :: Δ) body β →
      HasSort ntSort Δ (.lam α body) (.arr α β)
  | app (Δ : List SortTy) (α β : SortTy) (fn arg : Term) :
      HasSort ntSort Δ fn (.arr α β) →
      HasSort ntSort Δ arg α →
      HasSort ntSort Δ (.app fn arg) β

/-- A well-sorted higher-order recursion scheme with start nonterminal of base sort `o`. -/
structure HORS where
  numNT : ℕ
  ntSort : Fin numNT → SortTy
  start : Fin numNT
  startSort : ntSort start = .o
  rules : Fin numNT → Term
  rulesWellTyped : ∀ X : Fin numNT, HasSort ntSort [] (rules X) (ntSort X)

/-! ### Capture-Free De Bruijn Substitution, βδ-Reduction, and Böhm-Tree Unboundedness -/

/-- Lift free de Bruijn variables `≥ cutoff` by `d`. -/
def shiftUp (cutoff d : ℕ) : Term → Term
  | .const cst => .const cst
  | .var idx => if idx < cutoff then .var idx else .var (idx + d)
  | .nt X => .nt X
  | .lam α body => .lam α (shiftUp (cutoff + 1) d body)
  | .app fn arg => .app (shiftUp cutoff d fn) (shiftUp cutoff d arg)

/-- Capture-avoiding substitution of `replacement` for de Bruijn index `target`, shifting down
free indices above `target`. -/
def subst (target : ℕ) (replacement : Term) : Term → Term
  | .const cst => .const cst
  | .var idx =>
      if idx = target then replacement
      else if target < idx then .var (idx - 1)
      else .var idx
  | .nt X => .nt X
  | .lam α body => .lam α (subst (target + 1) (shiftUp 0 1 replacement) body)
  | .app fn arg => .app (subst target replacement fn) (subst target replacement arg)

/-- One step of β- or δ-reduction (closed rules need no variable shifting). -/
inductive BetaDeltaStep (G : HORS) : Term → Term → Prop
  | beta (α : SortTy) (body arg : Term) :
      BetaDeltaStep G (.app (.lam α body) arg) (subst 0 arg body)
  | delta (X : Fin G.numNT) :
      BetaDeltaStep G (.nt X.val) (G.rules X)
  | lam (α : SortTy) (body body' : Term) :
      BetaDeltaStep G body body' →
      BetaDeltaStep G (.lam α body) (.lam α body')
  | appL (fn fn' arg : Term) :
      BetaDeltaStep G fn fn' →
      BetaDeltaStep G (.app fn arg) (.app fn' arg)
  | appR (fn arg arg' : Term) :
      BetaDeltaStep G arg arg' →
      BetaDeltaStep G (.app fn arg) (.app fn arg')

/-- Reflexive-transitive closure of `BetaDeltaStep G`. -/
inductive BetaDeltaStar (G : HORS) : Term → Term → Prop
  | refl (t : Term) : BetaDeltaStar G t t
  | step {s t u : Term} : BetaDeltaStep G s t → BetaDeltaStar G t u → BetaDeltaStar G s u

/-- Finite Böhm-tree prefix over `{a, b, c, ω}`. -/
inductive BTree where
  | a (t : BTree)
  | b (l r : BTree)
  | c
  | omega
  deriving DecidableEq, Repr

/-- Extract the finite head-normal Böhm-tree prefix from a term, collapsing non-constructor
subterms to `omega`. -/
def extractBTree : Term → BTree
  | .const .c => .c
  | .app (.const .a) t => .a (extractBTree t)
  | .app (.app (.const .b) l) r => .b (extractBTree l) (extractBTree r)
  | _ => .omega

/-- A `c`-terminated branch (free of `omega`) in a `BTree` contains exactly `n` occurrences of `a`. -/
def HasABranchCount : BTree → ℕ → Prop
  | .c, n => n = 0
  | .a t, n => ∃ m, n = m + 1 ∧ HasABranchCount t m
  | .b l r, n => HasABranchCount l n ∨ HasABranchCount r n
  | .omega, _ => False

/-- `G` is `a`-unbounded if finite βδ-reductions reach `c`-terminated branches with arbitrarily
many occurrences of `a`. -/
def IsAUnbounded (G : HORS) : Prop :=
  ∀ k : ℕ, ∃ (t : Term) (n : ℕ),
    BetaDeltaStar G (.nt G.start.val) t ∧
    HasABranchCount (extractBTree t) n ∧
    k ≤ n

/-! ### Finite δ-Unfoldings with η-Expanded ω Cutoffs (Zero β-Reduction) -/

/-- η-expanded `ω` at sort `α` (`λ x₁ ... λ xₘ. ω`). -/
def etaOmega : SortTy → Term
  | .o => .const .omega
  | .arr α β => .lam α (etaOmega β)

/-- Boolean test that a term contains no remaining nonterminal symbols. -/
def hasNoNT : Term → Bool
  | .const _ => true
  | .var _ => true
  | .nt _ => false
  | .lam _ body => hasNoNT body
  | .app fn arg => hasNoNT fn && hasNoNT arg

/-- One step of pure δ-unfolding or `etaOmega` cutoff (never β-reducing). -/
inductive DeltaCutoffStep (G : HORS) : Term → Term → Prop
  | delta (X : Fin G.numNT) :
      DeltaCutoffStep G (.nt X.val) (G.rules X)
  | cutoff (X : Fin G.numNT) :
      DeltaCutoffStep G (.nt X.val) (etaOmega (G.ntSort X))
  | lam (α : SortTy) (body body' : Term) :
      DeltaCutoffStep G body body' →
      DeltaCutoffStep G (.lam α body) (.lam α body')
  | appL (fn fn' arg : Term) :
      DeltaCutoffStep G fn fn' →
      DeltaCutoffStep G (.app fn arg) (.app fn' arg)
  | appR (fn arg arg' : Term) :
      DeltaCutoffStep G arg arg' →
      DeltaCutoffStep G (.app fn arg) (.app fn arg')

/-- Reflexive-transitive closure of `DeltaCutoffStep G`. -/
inductive DeltaCutoffStar (G : HORS) : Term → Term → Prop
  | refl (t : Term) : DeltaCutoffStar G t t
  | step {s t u : Term} : DeltaCutoffStep G s t → DeltaCutoffStar G t u → DeltaCutoffStar G s u

/-- `T` is a finite unfolding prefix of `Λ(G)` with all remaining nonterminals cut off to
`etaOmega` and zero β-reductions performed. -/
def IsFiniteUnfolding (G : HORS) (T : Term) : Prop :=
  DeltaCutoffStar G (.nt G.start.val) T ∧ hasNoNT T = true

/-! ### Exact 4-Rule Flag-Annotated Intersection Type System (Section 3) -/

/-- Productivity flag (`pr` = productive, `np` = nonproductive). -/
inductive Flag where
  | pr
  | np
  deriving DecidableEq, Repr

/-- Flag-annotated intersection types (`⋀_{i ∈ I} (f_i, τ_i) → τ`). -/
inductive IType where
  | r
  | arr (args : List (Flag × IType)) (res : IType)

/-- Sort compatibility `τ ∈ T^α` for intersection types. -/
def IType.hasSort : IType → SortTy → Prop
  | .r, .o => True
  | .arr args res, .arr α β => (∀ p ∈ args, p.2.hasSort α) ∧ res.hasSort β
  | _, _ => False

/-- Total indexing into a non-empty argument type list. -/
def listAt {α : Type} : (l : List α) → Fin l.length → α
  | [], ⟨_, h⟩ => absurd h (Nat.not_lt_zero _)
  | a :: _, ⟨0, _⟩ => a
  | _ :: l, ⟨i + 1, h⟩ => listAt l ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Combine head value `x₀` at `none` with argument family `xs` at `some i`. -/
def optFam {ι β : Type} (x₀ : β) (xs : ι → β) : Option ι → β
  | none => x₀
  | some i => xs i

section TypeSystem
open Classical

/-- Type environment mapping de Bruijn indices to `(Flag, IType)` bindings. -/
abbrev Env := Finset (ℕ × Flag × IType)

/-- Restriction `Γ ↾ pr` retaining only productive bindings. -/
noncomputable def prodBindings (Γ : Env) : Env :=
  Γ.filter (fun p => p.2.1 = .pr)

/-- Duplication factor `dupl((Γ_j)_{j ∈ J}) = ∑_j |Γ_j ↾ pr| - |(⋃_j Γ_j) ↾ pr|`. -/
noncomputable def dupl {J : Type} [Fintype J] (fam : J → Env) : ℕ :=
  (∑ j : J, (prodBindings (fam j)).card) -
    (prodBindings (Finset.univ.biUnion fam)).card

/-- Shift all de Bruijn variable indices in `Γ` up by `1` when entering a `lam` body. -/
noncomputable def shiftEnv (Γ : Env) : Env :=
  Γ.image (fun p => (p.1 + 1, p.2))

/-- Bindings at de Bruijn variable `0` for an argument intersection list `args`. -/
noncomputable def argBindings (args : List (Flag × IType)) : Env :=
  (args.map (fun p => (0, p))).toFinset

/-- Exact Barozzini–Parys–Wróblewski Section 3 type system `Γ ⊢ M : (v, τ)`. -/
inductive HasProdType : Env → Term → ℕ → IType → Prop
  | const_a (f : Flag) :
      HasProdType ∅ (.const .a) 1 (.arr [(f, .r)] .r)
  | const_c :
      HasProdType ∅ (.const .c) 0 .r
  | const_b_left (f : Flag) :
      HasProdType ∅ (.const .b) 0 (.arr [(f, .r)] (.arr [] .r))
  | const_b_right (f : Flag) :
      HasProdType ∅ (.const .b) 0 (.arr [] (.arr [(f, .r)] .r))
  | var (x : ℕ) (f : Flag) (τ : IType) :
      HasProdType {(x, f, τ)} (.var x) 0 τ
  | lam (Γ : Env) (α : SortTy) (body : Term) (v : ℕ)
      (args : List (Flag × IType)) (τ : IType) :
      args.Nodup →
      (∀ p ∈ args, p.2.hasSort α) →
      HasProdType (shiftEnv Γ ∪ argBindings args) body v τ →
      HasProdType Γ (.lam α body) v (.arr args τ)
  | app (Γ₀ : Env) (K L : Term) (v₀ : ℕ) (args : List (Flag × IType)) (τ : IType)
      (Γs : Fin args.length → Env) (vs : Fin args.length → ℕ) :
      args.Nodup →
      HasProdType Γ₀ K v₀ (.arr args τ) →
      (∀ i : Fin args.length, HasProdType (Γs i) L (vs i) (listAt args i).2) →
      (∀ i : Fin args.length,
        ((listAt args i).1 = .pr ↔ 0 < vs i ∨ (prodBindings (Γs i)).Nonempty)) →
      HasProdType
        (Finset.univ.biUnion (optFam Γ₀ Γs))
        (.app K L)
        (dupl (optFam Γ₀ Γs) + ∑ j : Option (Fin args.length), optFam v₀ vs j)
        τ

/-! ### Formal Open Problem Statement -/

/-- `UnsafeHORSUnboundednessCompleteness` asks whether the Section 3 type system is complete
for arbitrary (not-necessarily-safe) well-typed recursion schemes: whenever `G` is `a`-unbounded,
for every `k : ℕ` there exists a finite δ-unfolding prefix `T` of `G` and `v ≥ k` with
`HasProdType ∅ T v .r`. -/
def UnsafeHORSUnboundednessCompleteness : Prop :=
  ∀ G : HORS, IsAUnbounded G →
    ∀ k : ℕ, ∃ (T : Term) (v : ℕ),
      IsFiniteUnfolding G T ∧ k ≤ v ∧ HasProdType ∅ T v .r

/-! ### Sanity Check: Section 3 Worked Example (`λy. λz. y (y (a z))`) -/

/-- Closed de Bruijn term `λy. λz. y (y (a z))` of sort `(o → o) → o → o`. -/
def example2Term : Term :=
  .lam (.arr .o .o) (.lam .o
    (.app (.var 1) (.app (.var 1) (.app (.const .a) (.var 0)))))

/-- Section 3 target type `(pr, (pr, r) → r) → (pr, r) → r`. -/
def example2Type : IType :=
  .arr [(.pr, .arr [(.pr, .r)] .r)] (.arr [(.pr, .r)] .r)

private abbrev tyY : IType := .arr [(.pr, .r)] .r
private abbrev by_ : ℕ × Flag × IType := (1, .pr, tyY)
private abbrev bz : ℕ × Flag × IType := (0, .pr, .r)
private abbrev envZ : Env := {bz}
private abbrev envY : Env := {by_}
private noncomputable abbrev envYZ : Env := {bz, by_}

private theorem by_ne_bz : by_ ≠ bz := by
  intro h
  have h1 : by_.1 = bz.1 := congrArg Prod.fst h
  exact absurd h1 (by decide)

private theorem prodBindings_empty : prodBindings ∅ = ∅ :=
  Finset.filter_empty _

private theorem prodBindings_envZ : prodBindings envZ = envZ := by
  dsimp only [prodBindings]
  simp [Finset.filter_singleton]

private theorem prodBindings_envY : prodBindings envY = envY := by
  dsimp only [prodBindings]
  simp [Finset.filter_singleton]

private theorem prodBindings_envYZ : prodBindings envYZ = envYZ := by
  dsimp only [prodBindings]
  simp [Finset.filter_insert, Finset.filter_singleton]

private theorem argBindings_singleton (p : Flag × IType) : argBindings [p] = {(0, p)} := by
  dsimp only [argBindings]
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    Finset.insert_empty]

private theorem biUnion_option_fin1 (f : Option (Fin 1) → Env) :
    (Finset.univ : Finset (Option (Fin 1))).biUnion f = f none ∪ f (some 0) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨j, hj⟩
    rcases j with _ | ⟨i, hi⟩
    · exact Or.inl hj
    · have : i = 0 := by omega
      subst this
      exact Or.inr hj
  · rintro (h | h)
    · exact ⟨none, h⟩
    · exact ⟨some 0, h⟩

private theorem envY_union_envZ : envY ∪ envZ = envYZ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h

private theorem envY_union_envYZ : envY ∪ envYZ = envYZ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact h
  · intro h
    exact Or.inr h

theorem example2_hasProdType : HasProdType ∅ example2Term 2 example2Type := by
  have h_a : HasProdType ∅ (.const .a) 1 (.arr [(.pr, .r)] .r) :=
    HasProdType.const_a .pr
  have h_z : HasProdType envZ (.var 0) 0 .r :=
    HasProdType.var 0 .pr .r
  have h_az_raw :=
    HasProdType.app ∅ (.const .a) (.var 0) 1 [(.pr, .r)] .r (fun _ => envZ) (fun _ => 0)
      (List.nodup_singleton _) h_a
      (fun ⟨i, hi⟩ => by
        have : i = 0 := by simp at hi; omega
        subst this
        exact h_z)
      (fun ⟨i, hi⟩ => by
        have : i = 0 := by simp at hi; omega
        subst this
        exact ⟨fun _ => Or.inr ⟨bz, by rw [prodBindings_envZ]; exact Finset.mem_singleton_self bz⟩,
          fun _ => rfl⟩)
  have h_az_env : Finset.univ.biUnion (optFam ∅ (fun _ : Fin 1 => envZ)) = envZ := by
    rw [biUnion_option_fin1]
    exact Finset.empty_union envZ
  have h_az_val :
      dupl (optFam ∅ (fun _ : Fin 1 => envZ)) +
        ∑ j : Option (Fin 1), optFam 1 (fun _ : Fin 1 => 0) j = 1 := by
    dsimp only [dupl]
    rw [h_az_env, Fintype.sum_option, Fin.sum_univ_one,
      Fintype.sum_option, Fin.sum_univ_one]
    simp only [optFam, prodBindings_empty, prodBindings_envZ,
      Finset.card_empty, Finset.card_singleton]
    omega
  dsimp only [List.length] at h_az_raw
  rw [h_az_env, h_az_val] at h_az_raw
  have h_y : HasProdType envY (.var 1) 0 (.arr [(.pr, .r)] .r) :=
    HasProdType.var 1 .pr tyY
  have h_yaz_raw :=
    HasProdType.app envY (.var 1) (.app (.const .a) (.var 0)) 0 [(.pr, .r)] .r
      (fun _ => envZ) (fun _ => 1) (List.nodup_singleton _) h_y
      (fun ⟨i, hi⟩ => by
        have : i = 0 := by simp at hi; omega
        subst this
        exact h_az_raw)
      (fun ⟨i, hi⟩ => by
        have : i = 0 := by simp at hi; omega
        subst this
        exact ⟨fun _ => Or.inl Nat.zero_lt_one, fun _ => rfl⟩)
  have h_yaz_env : Finset.univ.biUnion (optFam envY (fun _ : Fin 1 => envZ)) = envYZ := by
    rw [biUnion_option_fin1]
    exact envY_union_envZ
  have h_yaz_val :
      dupl (optFam envY (fun _ : Fin 1 => envZ)) +
        ∑ j : Option (Fin 1), optFam 0 (fun _ : Fin 1 => 1) j = 1 := by
    dsimp only [dupl]
    rw [h_yaz_env, Fintype.sum_option, Fin.sum_univ_one,
      Fintype.sum_option, Fin.sum_univ_one]
    simp only [optFam, prodBindings_envY, prodBindings_envZ, prodBindings_envYZ,
      Finset.card_singleton, Finset.card_pair by_ne_bz.symm]
    omega
  dsimp only [List.length] at h_yaz_raw
  rw [h_yaz_env, h_yaz_val] at h_yaz_raw
  have h_yyaz_raw :=
    HasProdType.app envY (.var 1) (.app (.var 1) (.app (.const .a) (.var 0))) 0
      [(.pr, .r)] .r (fun _ => envYZ) (fun _ => 1) (List.nodup_singleton _) h_y
      (fun ⟨i, hi⟩ => by
        have : i = 0 := by simp at hi; omega
        subst this
        exact h_yaz_raw)
      (fun ⟨i, hi⟩ => by
        have : i = 0 := by simp at hi; omega
        subst this
        exact ⟨fun _ => Or.inl Nat.zero_lt_one, fun _ => rfl⟩)
  have h_yyaz_env : Finset.univ.biUnion (optFam envY (fun _ : Fin 1 => envYZ)) = envYZ := by
    rw [biUnion_option_fin1]
    exact envY_union_envYZ
  have h_yyaz_val :
      dupl (optFam envY (fun _ : Fin 1 => envYZ)) +
        ∑ j : Option (Fin 1), optFam 0 (fun _ : Fin 1 => 1) j = 2 := by
    dsimp only [dupl]
    rw [h_yyaz_env, Fintype.sum_option, Fin.sum_univ_one,
      Fintype.sum_option, Fin.sum_univ_one]
    simp only [optFam, prodBindings_envY, prodBindings_envYZ,
      Finset.card_singleton, Finset.card_pair by_ne_bz.symm]
    omega
  dsimp only [List.length] at h_yyaz_raw
  rw [h_yyaz_env, h_yyaz_val] at h_yyaz_raw
  have h_lamZ_env : shiftEnv ({(0, .pr, tyY)} : Env) ∪ argBindings [(.pr, .r)] = envYZ := by
    dsimp only [shiftEnv]
    rw [Finset.image_singleton, argBindings_singleton]
    exact envY_union_envZ
  have h_lamZ :=
    HasProdType.lam {(0, .pr, tyY)} .o
      (.app (.var 1) (.app (.var 1) (.app (.const .a) (.var 0)))) 2 [(.pr, .r)] .r
      (List.nodup_singleton _)
      (fun p hp => by
        have hpeq : p = (.pr, .r) := by simpa using hp
        rw [hpeq]; exact trivial)
      (by rw [h_lamZ_env]; exact h_yyaz_raw)
  have h_lamY_env : shiftEnv (∅ : Env) ∪ argBindings [(.pr, tyY)] = {(0, .pr, tyY)} := by
    dsimp only [shiftEnv]
    rw [Finset.image_empty, Finset.empty_union, argBindings_singleton]
  exact HasProdType.lam ∅ (.arr .o .o)
    (.lam .o (.app (.var 1) (.app (.var 1) (.app (.const .a) (.var 0)))))
    2 [(.pr, tyY)] (.arr [(.pr, .r)] .r)
    (List.nodup_singleton _)
    (fun p hp => by
      have hpeq : p = (.pr, tyY) := by simpa using hp
      rw [hpeq]
      refine ⟨fun q hq => ?_, trivial⟩
      have hqeq : q = (.pr, .r) := by simpa using hq
      rw [hqeq]; exact trivial)
    (by rw [h_lamY_env]; exact h_lamZ)

end TypeSystem

end DriveCurated.Batch215.TC1119
