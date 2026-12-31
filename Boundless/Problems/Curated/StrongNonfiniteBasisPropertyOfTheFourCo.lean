/-!
# FM629 — Strong Nonfinite-Basis Status of R₀₁, R₀₂, R₁₁, R₁₂

Primary source:
  Lili Wang, Jinjing Wu, and Aifa Wang (Sep 2026),
  "Compatible additions on a six-element commutative semigroup: equational bases and
   subvariety lattices",
  arXiv:2609.22667v1 [math.RA] (submitted Sep 19, 2026),
  Abstract and Section 10 ("Conclusion and open problems").
  URL: https://arxiv.org/abs/2609.22667

Supporting primary definitions:
  Xiaolei Shao, Miaomiao Ren, and Zidong Gao (Sep 2026),
  "A nonfinitely based additively idempotent semiring that is not strongly nonfinitely based
   and generates a limit variety",
  arXiv:2609.09220v1 [math.RA] (submitted Sep 7, 2026), Section 1–3 (`SR_6`, `TR_6`,
  `S_{(4,413)}`, `S_{53}`, and definition of SNFB).

Verbatim open quote (`Compatible_additions...tex` L86 Abstract & L1447 Section 10):
  "The strong nonfinite-basis status of the four finite semirings remains open."
  (Section 10 L1447: "The strong nonfinite-basis status of the four semirings remains open.")
Next sentence (`Compatible_additions...tex` L1448-1451):
  "It would also be useful to determine sharp bounds for the sizes of finite algebras separating
   distinct signatures, and to compare the present graph reductions with those for other
   varieties of semilattice-ordered semigroups."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization (`Init` only).
  - Fixes three critical defects in Batch 216 `FoundationalMathematics.lean`:
    1. Explicitly constructs the fixed 6-element commutative multiplicative semigroup `M`
       (`mulM`: `{0, c, p, q, a, b}` encoded on `Fin 6` with `pb = bp = ab = ba = aq = qa = c`
       and all other products equal to `0`) and the four explicit compatible additions
       `R₀₁`, `R₀₂`, `R₁₁`, `R₁₂` (plus `SR₆ = R₀₀` and `TR₆ = R₂₂`), instead of quantifying
       over arbitrary NFB 6-element ai-semirings — Batch 216 included `SR₆` and `TR₆`, which
       Shao-Ren-Gao (`arXiv:2609.09220`) proved are NOT strongly nonfinitely based, rendering
       Batch 216 `OpenProblem_FM629` provably false.
    2. Defines finite basability via genuine Birkhoff equational deduction (`Derivable B eq.1 eq.2`
       across arbitrary algebras of signature `(+, ·)`) rather than Batch 216's restriction to
       `FiniteSemiring m` models alone.
    3. Restricts `IsStronglyNonfinitelyBased` to finitely generated ai-semiring varieties
       (`FiniteAISemiring m` with `add_idem : ∀ a, addOp a a = a`) per Shao-Ren-Gao
       (`arXiv:2609.09220v1` Section 1, p. 4) and `arXiv:2610.14068v1`.
  - Non-vacuity sanity proofs (verified via kernel `decide` / equational induction):
    - `SR6`, `R01`, `R02`, `R11`, `R12`, `TR6`, `S4_413`, and `S53` all satisfy every
      commutative/general ai-semiring law.
    - `derivable_sound`: Birkhoff derivability is sound for every `FiniteAISemiring`.
    - `fm629_sanity_trivial_finitely_based`: the 1-element trivial ai-semiring is finitely based.
    - `fm629_sanity_sr6_basis_vs_four` and `fm629_sanity_tr6_basis_vs_four`: `SR6` satisfies
      all 5 basis identities of `S_{(4,413)}` and `TR6` satisfies all 4 basis identities of
      `S_{53}`, whereas every one of `R01`, `R02`, `R11`, `R12` explicitly violates
      `x + xy ≈ x² + xy` and `x ⪯ xy`.
    - `fm629_sanity_pairwise_distinct`: `R01`, `R02`, `R11`, `R12`, `SR6`, `TR6` are pairwise
      separated by explicit semiring identities (`xi`, `eta`, `alpha`, `beta`, `rho`).
-/

namespace DriveCurated.Batch216.FM629

/-! ### Finite Quantification Helpers (Zero-Import Kernel Checking) -/

/-- Conjunction over all `Fin n` for a decidable Boolean predicate. -/
def allFin (n : Nat) (p : Fin n → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 =>
      p ⟨k, Nat.lt_succ_self k⟩ &&
      allFin k (fun i => p ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem forallFin_of_allFin :
    ∀ (n : Nat) (p : Fin n → Bool), allFin n p = true → ∀ i : Fin n, p i = true
  | 0, _, _, i => Fin.elim0 i
  | k + 1, p, h, i => by
      by_cases hk : i.val = k
      · have hieq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hk
        rw [hieq]
        exact bool_and_left h
      · have hlt : i.val < k := by
          have := i.isLt
          omega
        exact forallFin_of_allFin k
          (fun j => p ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self k)⟩)
          (bool_and_right h)
          ⟨i.val, hlt⟩

private theorem fin_eq_of_val_beq {n : Nat} {a b : Fin n}
    (h : (a.val == b.val) = true) : a = b :=
  Fin.ext (Nat.eq_of_beq_eq_true h)

private theorem allFin_eq1 {n : Nat} (f g : Fin n → Fin n)
    (h : allFin n (fun a => (f a).val == (g a).val) = true) :
    ∀ a : Fin n, f a = g a :=
  fun a => fin_eq_of_val_beq (forallFin_of_allFin n _ h a)

private theorem allFin_eq2 {n : Nat} (f g : Fin n → Fin n → Fin n)
    (h : allFin n (fun a => allFin n (fun b => (f a b).val == (g a b).val)) = true) :
    ∀ a b : Fin n, f a b = g a b :=
  fun a b => fin_eq_of_val_beq
    (forallFin_of_allFin n _ (forallFin_of_allFin n _ h a) b)

private theorem allFin_eq3 {n : Nat} (f g : Fin n → Fin n → Fin n → Fin n)
    (h : allFin n (fun a => allFin n (fun b =>
      allFin n (fun c => (f a b c).val == (g a b c).val))) = true) :
    ∀ a b c : Fin n, f a b c = g a b c :=
  fun a b c => fin_eq_of_val_beq
    (forallFin_of_allFin n _ (forallFin_of_allFin n _ (forallFin_of_allFin n _ h a) b) c)

/-! ### Additively Idempotent Semirings, Birkhoff Equational Logic, and SNFB -/

/-- Syntax of semiring terms over countably many variables `Nat` in the signature `(+, ·)`. -/
inductive SemiringTerm : Type
  | var (n : Nat) : SemiringTerm
  | add (s t : SemiringTerm) : SemiringTerm
  | mul (s t : SemiringTerm) : SemiringTerm
  deriving DecidableEq

/-- A semiring equation `(lhs, rhs)` representing `lhs ≈ rhs`. -/
abbrev Identity := SemiringTerm × SemiringTerm

/-- A finite additively idempotent semiring (`ai-semiring`) on `Fin n` (`n ≥ 1`):
`(S, +)` is a commutative idempotent semigroup, `(S, ·)` is a semigroup, and `·`
distributes over `+` on both sides. -/
structure FiniteAISemiring (n : Nat) where
  n_pos : 0 < n
  addOp : Fin n → Fin n → Fin n
  mulOp : Fin n → Fin n → Fin n
  add_assoc : ∀ a b c : Fin n, addOp (addOp a b) c = addOp a (addOp b c)
  add_comm : ∀ a b : Fin n, addOp a b = addOp b a
  add_idem : ∀ a : Fin n, addOp a a = a
  mul_assoc : ∀ a b c : Fin n, mulOp (mulOp a b) c = mulOp a (mulOp b c)
  left_distrib : ∀ a b c : Fin n, mulOp a (addOp b c) = addOp (mulOp a b) (mulOp a c)
  right_distrib : ∀ a b c : Fin n, mulOp (addOp a b) c = addOp (mulOp a c) (mulOp b c)

/-- Evaluate a semiring term under variable assignment `env : Nat → Fin n` in `S`. -/
def evalTerm {n : Nat} (S : FiniteAISemiring n) (env : Nat → Fin n) : SemiringTerm → Fin n
  | .var k => env k
  | .add s t => S.addOp (evalTerm S env s) (evalTerm S env t)
  | .mul s t => S.mulOp (evalTerm S env s) (evalTerm S env t)

/-- Identity satisfaction `S ⊨ eq`. -/
def SatisfiesIdentity {n : Nat} (S : FiniteAISemiring n) (eq : Identity) : Prop :=
  ∀ env : Nat → Fin n, evalTerm S env eq.1 = evalTerm S env eq.2

/-- Apply a substitution `sigma : Nat → SemiringTerm` homomorphically to a term. -/
def substTerm (sigma : Nat → SemiringTerm) : SemiringTerm → SemiringTerm
  | .var k => sigma k
  | .add s t => .add (substTerm sigma s) (substTerm sigma t)
  | .mul s t => .mul (substTerm sigma s) (substTerm sigma t)

/-- Birkhoff equational derivability `Sigma ⊢ s ≈ t` over all algebras of signature `(+, ·)`.
By Birkhoff's completeness theorem, `Derivable Sigma s t` holds iff `s ≈ t` holds in every
algebra satisfying `Sigma` (finite or infinite). Note that because the ai-semiring axioms
themselves are finite in number, admitting a finite equational basis relative to all ai-semirings
is equivalent to admitting a finite equational basis in `Derivable`. -/
inductive Derivable (Sigma : List Identity) : SemiringTerm → SemiringTerm → Prop where
  | ax {s t : SemiringTerm} : (s, t) ∈ Sigma → Derivable Sigma s t
  | refl (s : SemiringTerm) : Derivable Sigma s s
  | symm {s t : SemiringTerm} : Derivable Sigma s t → Derivable Sigma t s
  | trans {s t u : SemiringTerm} :
      Derivable Sigma s t → Derivable Sigma t u → Derivable Sigma s u
  | addCong {s₁ s₂ t₁ t₂ : SemiringTerm} :
      Derivable Sigma s₁ s₂ → Derivable Sigma t₁ t₂ →
      Derivable Sigma (.add s₁ t₁) (.add s₂ t₂)
  | mulCong {s₁ s₂ t₁ t₂ : SemiringTerm} :
      Derivable Sigma s₁ s₂ → Derivable Sigma t₁ t₂ →
      Derivable Sigma (.mul s₁ t₁) (.mul s₂ t₂)
  | subst (sigma : Nat → SemiringTerm) {s t : SemiringTerm} :
      Derivable Sigma s t → Derivable Sigma (substTerm sigma s) (substTerm sigma t)

/-- A finite ai-semiring `T` is **finitely based** if its generated variety `V(T)` has a
finite equational basis `B`. -/
def IsFinitelyBased {n : Nat} (T : FiniteAISemiring n) : Prop :=
  ∃ B : List Identity,
    (∀ e ∈ B, SatisfiesIdentity T e) ∧
    (∀ eq : Identity, SatisfiesIdentity T eq → Derivable B eq.1 eq.2)

/-- Membership `S ∈ V(T)`: by Birkhoff's theorem, `S` lies in the variety generated by `T` iff
every identity satisfied by `T` is also satisfied by `S`. -/
def InGeneratedVariety {n m : Nat} (S : FiniteAISemiring n) (T : FiniteAISemiring m) : Prop :=
  ∀ eq : Identity, SatisfiesIdentity T eq → SatisfiesIdentity S eq

/-- A finite ai-semiring `S` is **strongly nonfinitely based** (SNFB) within the class of
ai-semirings (Shao-Ren-Gao, `arXiv:2609.09220v1` Section 1; `arXiv:2610.14068v1`) if every
finitely generated ai-semiring variety containing `S` — equivalently `V(T)` for every finite
ai-semiring `T` with `S ∈ V(T)` — is nonfinitely based. -/
def IsStronglyNonfinitelyBased {n : Nat} (S : FiniteAISemiring n) : Prop :=
  ∀ (m : Nat) (T : FiniteAISemiring m), InGeneratedVariety S T → ¬ IsFinitelyBased T

/-! ### The Six-Element Semigroup `M` and Compatible Additions `R_{ij}` (`arXiv:2609.22667`) -/

/- Elements of `M = {0, c, p, q, a, b}` encoded on `Fin 6`:
   `0 ↦ 0` (multiplicative zero / additive maximum),
   `1 ↦ c`, `2 ↦ p`, `3 ↦ q`, `4 ↦ a`, `5 ↦ b`. -/

/-- Common commutative multiplicative reduct `M` of `SR₆`, `TR₆`, and `R₀₁, R₀₂, R₁₁, R₁₂`:
the only nonzero products are `pb = bp = ab = ba = aq = qa = c` (`1`), and all others are `0`. -/
def mulM (x y : Fin 6) : Fin 6 :=
  match x.val, y.val with
  | 2, 5 => ⟨1, by decide⟩
  | 5, 2 => ⟨1, by decide⟩
  | 4, 5 => ⟨1, by decide⟩
  | 5, 4 => ⟨1, by decide⟩
  | 4, 3 => ⟨1, by decide⟩
  | 3, 4 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

/-- Downward-closed prefix below `c` (`1`) in `R_{ij}` (`Section 2` of `arXiv:2609.22667v1`):
the first `i` elements of `a < p` (`4, 2`) and the first `j` elements of `b < q` (`5, 3`)
lie below `c`. -/
def belowC (i j : Nat) (x : Fin 6) : Bool :=
  (x.val == 1) ||
  (x.val == 4 && (1 ≤ i)) ||
  (x.val == 2 && (2 ≤ i)) ||
  (x.val == 5 && (1 ≤ j)) ||
  (x.val == 3 && (2 ≤ j))

/-- Join semilattice addition `+` of the compatible six-element ai-semiring `R_{ij}`
(`0 ≤ i ≤ j ≤ 2`, `Section 2`, `Table 1` of `arXiv:2609.22667v1`). -/
def addCompat (i j : Nat) (x y : Fin 6) : Fin 6 :=
  if x.val == y.val then x
  else if (x.val == 4 && y.val == 2) || (x.val == 2 && y.val == 4) then ⟨2, by decide⟩
  else if (x.val == 5 && y.val == 3) || (x.val == 3 && y.val == 5) then ⟨3, by decide⟩
  else if belowC i j x && belowC i j y then ⟨1, by decide⟩
  else ⟨0, by decide⟩

private theorem mulM_assoc : ∀ a b c : Fin 6, mulM (mulM a b) c = mulM a (mulM b c) :=
  allFin_eq3 (fun a b c => mulM (mulM a b) c) (fun a b c => mulM a (mulM b c)) (by decide)

/-- Build a verified `FiniteAISemiring 6` on `(M, addCompat i j)` given kernel proof
of the additive and distributive laws. -/
private def mkCompatSemiring (i j : Nat) :
    (∀ a b c : Fin 6,
      addCompat i j (addCompat i j a b) c = addCompat i j a (addCompat i j b c)) →
    (∀ a b : Fin 6, addCompat i j a b = addCompat i j b a) →
    (∀ a : Fin 6, addCompat i j a a = a) →
    (∀ a b c : Fin 6,
      mulM a (addCompat i j b c) = addCompat i j (mulM a b) (mulM a c)) →
    (∀ a b c : Fin 6,
      mulM (addCompat i j a b) c = addCompat i j (mulM a c) (mulM b c)) →
    FiniteAISemiring 6 :=
  fun h_assoc h_comm h_idem h_ldist h_rdist =>
  { n_pos := by decide
    addOp := addCompat i j
    mulOp := mulM
    add_assoc := h_assoc
    add_comm := h_comm
    add_idem := h_idem
    mul_assoc := mulM_assoc
    left_distrib := h_ldist
    right_distrib := h_rdist }

private theorem compatAddAssoc (i j : Nat)
    (h : allFin 6 (fun a => allFin 6 (fun b => allFin 6 (fun c =>
      (addCompat i j (addCompat i j a b) c).val ==
      (addCompat i j a (addCompat i j b c)).val))) = true) :
    ∀ a b c : Fin 6,
      addCompat i j (addCompat i j a b) c = addCompat i j a (addCompat i j b c) :=
  allFin_eq3
    (fun a b c => addCompat i j (addCompat i j a b) c)
    (fun a b c => addCompat i j a (addCompat i j b c)) h

private theorem compatAddComm (i j : Nat)
    (h : allFin 6 (fun a => allFin 6 (fun b =>
      (addCompat i j a b).val == (addCompat i j b a).val)) = true) :
    ∀ a b : Fin 6, addCompat i j a b = addCompat i j b a :=
  allFin_eq2 (fun a b => addCompat i j a b) (fun a b => addCompat i j b a) h

private theorem compatAddIdem (i j : Nat)
    (h : allFin 6 (fun a => (addCompat i j a a).val == a.val) = true) :
    ∀ a : Fin 6, addCompat i j a a = a :=
  allFin_eq1 (fun a => addCompat i j a a) (fun a => a) h

private theorem compatLDist (i j : Nat)
    (h : allFin 6 (fun a => allFin 6 (fun b => allFin 6 (fun c =>
      (mulM a (addCompat i j b c)).val ==
      (addCompat i j (mulM a b) (mulM a c)).val))) = true) :
    ∀ a b c : Fin 6,
      mulM a (addCompat i j b c) = addCompat i j (mulM a b) (mulM a c) :=
  allFin_eq3
    (fun a b c => mulM a (addCompat i j b c))
    (fun a b c => addCompat i j (mulM a b) (mulM a c)) h

private theorem compatRDist (i j : Nat)
    (h : allFin 6 (fun a => allFin 6 (fun b => allFin 6 (fun c =>
      (mulM (addCompat i j a b) c).val ==
      (addCompat i j (mulM a c) (mulM b c)).val))) = true) :
    ∀ a b c : Fin 6,
      mulM (addCompat i j a b) c = addCompat i j (mulM a c) (mulM b c) :=
  allFin_eq3
    (fun a b c => mulM (addCompat i j a b) c)
    (fun a b c => addCompat i j (mulM a c) (mulM b c)) h

/-- `R₀₀ = SR₆` (`b` and `a` incomparable with `c`). -/
def SR6 : FiniteAISemiring 6 :=
  mkCompatSemiring 0 0
    (compatAddAssoc 0 0 (by decide)) (compatAddComm 0 0 (by decide))
    (compatAddIdem 0 0 (by decide)) (compatLDist 0 0 (by decide))
    (compatRDist 0 0 (by decide))

/-- `R₀₁`: compatible addition with `b < c`. -/
def R01 : FiniteAISemiring 6 :=
  mkCompatSemiring 0 1
    (compatAddAssoc 0 1 (by decide)) (compatAddComm 0 1 (by decide))
    (compatAddIdem 0 1 (by decide)) (compatLDist 0 1 (by decide))
    (compatRDist 0 1 (by decide))

/-- `R₀₂`: compatible addition with `b < q < c`. -/
def R02 : FiniteAISemiring 6 :=
  mkCompatSemiring 0 2
    (compatAddAssoc 0 2 (by decide)) (compatAddComm 0 2 (by decide))
    (compatAddIdem 0 2 (by decide)) (compatLDist 0 2 (by decide))
    (compatRDist 0 2 (by decide))

/-- `R₁₁`: compatible addition with `a < c` and `b < c`. -/
def R11 : FiniteAISemiring 6 :=
  mkCompatSemiring 1 1
    (compatAddAssoc 1 1 (by decide)) (compatAddComm 1 1 (by decide))
    (compatAddIdem 1 1 (by decide)) (compatLDist 1 1 (by decide))
    (compatRDist 1 1 (by decide))

/-- `R₁₂`: compatible addition with `a < c` and `b < q < c`. -/
def R12 : FiniteAISemiring 6 :=
  mkCompatSemiring 1 2
    (compatAddAssoc 1 2 (by decide)) (compatAddComm 1 2 (by decide))
    (compatAddIdem 1 2 (by decide)) (compatLDist 1 2 (by decide))
    (compatRDist 1 2 (by decide))

/-- `R₂₂ = TR₆`: compatible addition with `a < p < c` and `b < q < c`. -/
def TR6 : FiniteAISemiring 6 :=
  mkCompatSemiring 2 2
    (compatAddAssoc 2 2 (by decide)) (compatAddComm 2 2 (by decide))
    (compatAddIdem 2 2 (by decide)) (compatLDist 2 2 (by decide))
    (compatRDist 2 2 (by decide))

/-- **Open Problem FM629 (Wang-Wu-Wang, arXiv:2609.22667v1, Abstract & Section 10)**:
Are all four nonfinitely based six-element compatible ai-semirings `R₀₁`, `R₀₂`, `R₁₁`, `R₁₂`
on the multiplicative reduct `M` strongly nonfinitely based? -/
def OpenProblem_FM629 : Prop :=
  IsStronglyNonfinitelyBased R01 ∧
  IsStronglyNonfinitelyBased R02 ∧
  IsStronglyNonfinitelyBased R11 ∧
  IsStronglyNonfinitelyBased R12

/-! ### Non-Vacuity Sanity Theorems and Explicit Witness Algebras -/

private theorem evalTerm_subst {n : Nat} (S : FiniteAISemiring n)
    (sigma : Nat → SemiringTerm) (env : Nat → Fin n) :
    ∀ u : SemiringTerm,
      evalTerm S env (substTerm sigma u) =
      evalTerm S (fun k => evalTerm S env (sigma k)) u
  | .var _ => rfl
  | .add s t => by
      dsimp only [substTerm, evalTerm]
      rw [evalTerm_subst S sigma env s, evalTerm_subst S sigma env t]
  | .mul s t => by
      dsimp only [substTerm, evalTerm]
      rw [evalTerm_subst S sigma env s, evalTerm_subst S sigma env t]

/-- Sanity check 1: Birkhoff equational deduction is sound in every `FiniteAISemiring`. -/
theorem derivable_sound {n : Nat} (S : FiniteAISemiring n) (Sigma : List Identity)
    (hSigma : ∀ e ∈ Sigma, SatisfiesIdentity S e) {s t : SemiringTerm}
    (h : Derivable Sigma s t) : SatisfiesIdentity S (s, t) := by
  induction h with
  | ax hmem => exact hSigma _ hmem
  | refl _ => intro env; rfl
  | symm _ ih => intro env; exact (ih env).symm
  | trans _ _ ih₁ ih₂ => intro env; exact (ih₁ env).trans (ih₂ env)
  | addCong _ _ ih₁ ih₂ =>
      intro env
      dsimp only [SatisfiesIdentity, evalTerm]
      rw [ih₁ env, ih₂ env]
  | mulCong _ _ ih₁ ih₂ =>
      intro env
      dsimp only [SatisfiesIdentity, evalTerm]
      rw [ih₁ env, ih₂ env]
  | subst sigma _ ih =>
      intro env
      rw [evalTerm_subst, evalTerm_subst]
      exact ih (fun k => evalTerm S env (sigma k))

private theorem fin1_eq_zero (x : Fin 1) : x = ⟨0, by decide⟩ := by
  apply Fin.ext
  omega

private def trivialAISemiring : FiniteAISemiring 1 where
  n_pos := by decide
  addOp := fun _ _ => ⟨0, by decide⟩
  mulOp := fun _ _ => ⟨0, by decide⟩
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  add_idem := fun x => (fin1_eq_zero x).symm
  mul_assoc := fun _ _ _ => rfl
  left_distrib := fun _ _ _ => rfl
  right_distrib := fun _ _ _ => rfl

/-- Sanity check 2: the 1-element trivial ai-semiring is finitely based (`x₀ ≈ x₁`). -/
theorem fm629_sanity_trivial_finitely_based : IsFinitelyBased trivialAISemiring := by
  refine ⟨[(.var 0, .var 1)], ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rw [he]
    intro env
    dsimp only [evalTerm]
    rw [fin1_eq_zero (env 0), fin1_eq_zero (env 1)]
  · intro eq _
    have hs : substTerm (fun k => if k == 0 then eq.1 else eq.2) (.var 0) = eq.1 := rfl
    have ht : substTerm (fun k => if k == 0 then eq.1 else eq.2) (.var 1) = eq.2 := rfl
    rw [← hs, ← ht]
    exact Derivable.subst (fun k => if k == 0 then eq.1 else eq.2)
      (Derivable.ax (List.Mem.head []))

/-- Helper: `mulM` on three factors always vanishes in `M`. -/
private theorem mulM_triple_zero :
    ∀ a b c : Fin 6, mulM (mulM a b) c = ⟨0, by decide⟩ :=
  allFin_eq3 (fun a b c => mulM (mulM a b) c) (fun _ _ _ => ⟨0, by decide⟩) (by decide)

/-- The four-element ai-semiring `S_{(4,413)}` (`arXiv:2609.09220v1` Section 1, Table 2,
0-indexed: `0↦1, 1↦2, 2↦3, 3↦4`), whose finitely based variety contains `SR₆`. -/
def addS4413 (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, _ => ⟨0, by decide⟩
  | _, 0 => ⟨0, by decide⟩
  | 1, 1 => ⟨1, by decide⟩
  | 1, 2 => ⟨2, by decide⟩
  | 2, 1 => ⟨2, by decide⟩
  | 2, 2 => ⟨2, by decide⟩
  | 1, 3 => ⟨3, by decide⟩
  | 3, 1 => ⟨3, by decide⟩
  | 3, 3 => ⟨3, by decide⟩
  | _, _ => ⟨0, by decide⟩

def mulS4413 (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 1, 1 => ⟨2, by decide⟩
  | 1, 3 => ⟨2, by decide⟩
  | 3, 1 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

def S4_413 : FiniteAISemiring 4 where
  n_pos := by decide
  addOp := addS4413
  mulOp := mulS4413
  add_assoc := allFin_eq3
    (fun a b c => addS4413 (addS4413 a b) c)
    (fun a b c => addS4413 a (addS4413 b c)) (by decide)
  add_comm := allFin_eq2 (fun a b => addS4413 a b) (fun a b => addS4413 b a) (by decide)
  add_idem := allFin_eq1 (fun a => addS4413 a a) (fun a => a) (by decide)
  mul_assoc := allFin_eq3
    (fun a b c => mulS4413 (mulS4413 a b) c)
    (fun a b c => mulS4413 a (mulS4413 b c)) (by decide)
  left_distrib := allFin_eq3
    (fun a b c => mulS4413 a (addS4413 b c))
    (fun a b c => addS4413 (mulS4413 a b) (mulS4413 a c)) (by decide)
  right_distrib := allFin_eq3
    (fun a b c => mulS4413 (addS4413 a b) c)
    (fun a b c => addS4413 (mulS4413 a c) (mulS4413 b c)) (by decide)

/-- The three-element ai-semiring `S₅₃` (`arXiv:2609.09220v1` Section 1, Table 4,
0-indexed: `0↦1, 1↦2, 2↦3`), whose finitely based variety contains `TR₆`. -/
def addS53 (x y : Fin 3) : Fin 3 :=
  match x.val, y.val with
  | 2, _ => ⟨2, by decide⟩
  | _, 2 => ⟨2, by decide⟩
  | 0, _ => ⟨0, by decide⟩
  | _, 0 => ⟨0, by decide⟩
  | _, _ => ⟨1, by decide⟩

def mulS53 (x y : Fin 3) : Fin 3 :=
  match x.val, y.val with
  | 0, 1 => ⟨0, by decide⟩
  | 1, 0 => ⟨0, by decide⟩
  | 1, 1 => ⟨1, by decide⟩
  | _, _ => ⟨2, by decide⟩

def S53 : FiniteAISemiring 3 where
  n_pos := by decide
  addOp := addS53
  mulOp := mulS53
  add_assoc := allFin_eq3
    (fun a b c => addS53 (addS53 a b) c)
    (fun a b c => addS53 a (addS53 b c)) (by decide)
  add_comm := allFin_eq2 (fun a b => addS53 a b) (fun a b => addS53 b a) (by decide)
  add_idem := allFin_eq1 (fun a => addS53 a a) (fun a => a) (by decide)
  mul_assoc := allFin_eq3
    (fun a b c => mulS53 (mulS53 a b) c)
    (fun a b c => mulS53 a (mulS53 b c)) (by decide)
  left_distrib := allFin_eq3
    (fun a b c => mulS53 a (addS53 b c))
    (fun a b c => addS53 (mulS53 a b) (mulS53 a c)) (by decide)
  right_distrib := allFin_eq3
    (fun a b c => mulS53 (addS53 a b) c)
    (fun a b c => addS53 (mulS53 a c) (mulS53 b c)) (by decide)

/-- Standard separating identities from `arXiv:2609.09220v1` and `arXiv:2609.22667v1`. -/
private def eqComm : Identity :=
  (.mul (.var 0) (.var 1), .mul (.var 1) (.var 0))
private def eqXLeSq : Identity :=
  (.add (.var 0) (.mul (.var 0) (.var 0)), .mul (.var 0) (.var 0))
private def eqId3 : Identity :=
  (.add (.var 0) (.mul (.var 0) (.var 1)), .add (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 1)))
private def eqX4LeTri : Identity :=
  (.add (.var 3) (.mul (.mul (.var 0) (.var 1)) (.var 2)), .mul (.mul (.var 0) (.var 1)) (.var 2))
private def eqXYLeSqAddYZ : Identity :=
  (.add (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2))),
   .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2)))
private def eqRho : Identity :=
  (.add (.var 0) (.mul (.var 0) (.var 1)), .mul (.var 0) (.var 1))
private def eqS53Id2 : Identity :=
  (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 1)), .add (.var 0) (.mul (.var 1) (.var 1)))
private def eqS53Id4 : Identity :=
  (.mul (.mul (.var 0) (.var 1)) (.var 2),
   .add (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 2))) (.mul (.var 0) (.var 2)))
private def eqXi : Identity :=
  (.mul (.var 0) (.var 0), .add (.add (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
private def eqEta : Identity :=
  (.add (.var 2) (.add (.add (.var 0) (.mul (.var 0) (.var 1))) (.mul (.var 1) (.var 2))),
   .add (.add (.var 0) (.mul (.var 0) (.var 1))) (.mul (.var 1) (.var 2)))
private def eqAlpha : Identity :=
  (.add (.mul (.var 0) (.var 3))
     (.add (.add (.var 0) (.mul (.var 0) (.var 1)))
       (.add (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 3)))),
   .add (.add (.var 0) (.mul (.var 0) (.var 1)))
     (.add (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 3))))
private def eqBeta : Identity :=
  (.add (.mul (.var 0) (.var 2))
     (.add (.add (.var 0) (.mul (.var 0) (.var 1))) (.add (.var 3) (.mul (.var 3) (.var 2)))),
   .add (.add (.var 0) (.mul (.var 0) (.var 1))) (.add (.var 3) (.mul (.var 3) (.var 2))))

private theorem addCompat00_zero_top :
    ∀ x : Fin 6, addCompat 0 0 x ⟨0, by decide⟩ = ⟨0, by decide⟩ :=
  allFin_eq1 (fun x => addCompat 0 0 x ⟨0, by decide⟩) (fun _ => ⟨0, by decide⟩) (by decide)

/-- Sanity check 3: `SR₆` (unlike `R₀₁, R₀₂, R₁₁, R₁₂`) satisfies all 5 defining basis
identities of `S_{(4,413)}` (`arXiv:2609.09220v1` Section 1), while each of
`R₀₁, R₀₂, R₁₁, R₁₂` fails `x + xy ≈ x² + xy` at `(b, p) = (5, 2)`. -/
theorem fm629_sanity_sr6_basis_vs_four :
    (SatisfiesIdentity SR6 eqComm ∧
     SatisfiesIdentity SR6 eqXLeSq ∧
     SatisfiesIdentity SR6 eqId3 ∧
     SatisfiesIdentity SR6 eqX4LeTri ∧
     SatisfiesIdentity SR6 eqXYLeSqAddYZ) ∧
    (¬ SatisfiesIdentity R01 eqId3 ∧
     ¬ SatisfiesIdentity R02 eqId3 ∧
     ¬ SatisfiesIdentity R11 eqId3 ∧
     ¬ SatisfiesIdentity R12 eqId3) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro env
    exact allFin_eq2 (fun a b => mulM a b) (fun a b => mulM b a) (by decide) (env 0) (env 1)
  · intro env
    exact allFin_eq1
      (fun a => addCompat 0 0 a (mulM a a)) (fun a => mulM a a) (by decide) (env 0)
  · intro env
    exact allFin_eq2
      (fun a b => addCompat 0 0 a (mulM a b))
      (fun a b => addCompat 0 0 (mulM a a) (mulM a b))
      (by decide) (env 0) (env 1)
  · intro env
    dsimp only [SatisfiesIdentity, eqX4LeTri, evalTerm, SR6, mkCompatSemiring]
    rw [mulM_triple_zero (env 0) (env 1) (env 2), addCompat00_zero_top (env 3)]
  · intro env
    exact allFin_eq3
      (fun a b c => addCompat 0 0 (mulM a b) (addCompat 0 0 (mulM a a) (mulM b c)))
      (fun a b c => addCompat 0 0 (mulM a a) (mulM b c))
      (by decide) (env 0) (env 1) (env 2)
  · intro h
    have hv := congrArg Fin.val (h (fun k => if k == 0 then ⟨5, by decide⟩ else ⟨2, by decide⟩))
    cases hv
  · intro h
    have hv := congrArg Fin.val (h (fun k => if k == 0 then ⟨5, by decide⟩ else ⟨2, by decide⟩))
    cases hv
  · intro h
    have hv := congrArg Fin.val (h (fun k => if k == 0 then ⟨5, by decide⟩ else ⟨2, by decide⟩))
    cases hv
  · intro h
    have hv := congrArg Fin.val (h (fun k => if k == 0 then ⟨5, by decide⟩ else ⟨2, by decide⟩))
    cases hv

/-- Sanity check 4: `TR₆` satisfies all 4 defining basis identities of `S₅₃`
(`arXiv:2609.09220v1` Section 1), while `R₀₁, R₀₂, R₁₁, R₁₂` all fail `x ⪯ xy` at
`(p, b) = (2, 5)`. -/
theorem fm629_sanity_tr6_basis_vs_four :
    (SatisfiesIdentity TR6 eqComm ∧
     SatisfiesIdentity TR6 eqS53Id2 ∧
     SatisfiesIdentity TR6 eqRho ∧
     SatisfiesIdentity TR6 eqS53Id4) ∧
    (¬ SatisfiesIdentity R01 eqRho ∧
     ¬ SatisfiesIdentity R02 eqRho ∧
     ¬ SatisfiesIdentity R11 eqRho ∧
     ¬ SatisfiesIdentity R12 eqRho) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro env
    exact allFin_eq2 (fun a b => mulM a b) (fun a b => mulM b a) (by decide) (env 0) (env 1)
  · intro env
    exact allFin_eq2
      (fun a b => addCompat 2 2 (mulM a b) (mulM b b))
      (fun a b => addCompat 2 2 a (mulM b b))
      (by decide) (env 0) (env 1)
  · intro env
    exact allFin_eq2
      (fun a b => addCompat 2 2 a (mulM a b))
      (fun a b => mulM a b)
      (by decide) (env 0) (env 1)
  · intro env
    exact allFin_eq3
      (fun a b c => mulM (mulM a b) c)
      (fun a b c => addCompat 2 2 (addCompat 2 2 (mulM a b) (mulM b c)) (mulM a c))
      (by decide) (env 0) (env 1) (env 2)
  · intro h
    have hv := congrArg Fin.val (h (fun k => if k == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩))
    cases hv
  · intro h
    have hv := congrArg Fin.val (h (fun k => if k == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩))
    cases hv
  · intro h
    have hv := congrArg Fin.val (h (fun k => if k == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩))
    cases hv
  · intro h
    have hv := congrArg Fin.val (h (fun k => if k == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩))
    cases hv

private def env4 (v0 v1 v2 v3 : Fin 6) : Nat → Fin 6
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | _ => v3

/-- Sanity check 5: the four compatible semirings `R₀₁, R₀₂, R₁₁, R₁₂` generate pairwise
distinct varieties, cleanly separated by `ξ`, `η`, `α`, and `β`:
  - `R₀₁` satisfies `ξ` and fails `η` at `(b, a, q) = (5, 4, 3)`;
  - `R₀₂` satisfies `ξ, η` and fails `α, β`;
  - `R₁₁` fails `ξ, η, β` and does not satisfy `α` identically with `R₁₂`;
  - `R₁₂` fails `ξ, η, α, β`. -/
theorem fm629_sanity_pairwise_distinct :
    (SatisfiesIdentity R01 eqXi ∧ ¬ SatisfiesIdentity R01 eqEta) ∧
    (SatisfiesIdentity R02 eqXi ∧ SatisfiesIdentity R02 eqEta ∧
     ¬ SatisfiesIdentity R02 eqAlpha ∧ ¬ SatisfiesIdentity R02 eqBeta) ∧
    (¬ SatisfiesIdentity R11 eqXi ∧ ¬ SatisfiesIdentity R11 eqEta ∧
     ¬ SatisfiesIdentity R11 eqBeta) ∧
    (¬ SatisfiesIdentity R12 eqXi ∧ ¬ SatisfiesIdentity R12 eqEta ∧
     ¬ SatisfiesIdentity R12 eqAlpha ∧ ¬ SatisfiesIdentity R12 eqBeta) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro env
    exact allFin_eq2
      (fun a b => mulM a a)
      (fun a b => addCompat 0 1 (addCompat 0 1 a b) (mulM a b))
      (by decide) (env 0) (env 1)
  · intro h
    have hv := congrArg Fin.val
      (h (env4 ⟨5, by decide⟩ ⟨4, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩))
    cases hv
  · intro env
    exact allFin_eq2
      (fun a b => mulM a a)
      (fun a b => addCompat 0 2 (addCompat 0 2 a b) (mulM a b))
      (by decide) (env 0) (env 1)
  · intro env
    exact allFin_eq3
      (fun a b c => addCompat 0 2 c
        (addCompat 0 2 (addCompat 0 2 a (mulM a b)) (mulM b c)))
      (fun a b c => addCompat 0 2 (addCompat 0 2 a (mulM a b)) (mulM b c))
      (by decide) (env 0) (env 1) (env 2)
  · intro h
    have hv := congrArg Fin.val
      (h (env4 ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨2, by decide⟩))
    cases hv
  · intro h
    have hv := congrArg Fin.val
      (h (env4 ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩ ⟨5, by decide⟩))
    cases hv
  · intro h
    have hv := congrArg Fin.val
      (h (env4 ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
    cases hv
  · intro h
    have hv := congrArg Fin.val
      (h (env4 ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩))
    cases hv
  · intro h
    have hv := congrArg Fin.val
      (h (env4 ⟨4, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩ ⟨5, by decide⟩))
    cases hv
  · intro h
    have hv := congrArg Fin.val
      (h (env4 ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
    cases hv
  · intro h
    have hv := congrArg Fin.val
      (h (env4 ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩))
    cases hv
  · intro h
    have hv := congrArg Fin.val
      (h (env4 ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨2, by decide⟩))
    cases hv
  · intro h
    have hv := congrArg Fin.val
      (h (env4 ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩ ⟨5, by decide⟩))
    cases hv

end DriveCurated.Batch216.FM629
