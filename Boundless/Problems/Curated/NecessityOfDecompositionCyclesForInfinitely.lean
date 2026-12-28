import Mathlib.Data.Nat.Notation

/-!
# SE929 — Necessity of Decomposition Cycles for Infinitely Unifiable Semiloops

Reference:
- David M. Cerna, "A Special Case of Schematic Syntactic Unification"
  (arXiv:2201.10298, Jan 2022), Theorem 2 and Section V-B / VI Conjecture.
- Follow-up: David M. Cerna, "Schematic Unification" (arXiv:2306.09152, 2023).
-/

namespace DriveCurated.Batch212.SE929

/-- Variables in a two-class left semiloop system:
- `hole` denotes the unique recursion variable (`a_hat`);
- `x i` denotes variables from the left extendable class `V_N^x`;
- `y j` denotes variables from the right fixed class `V_N^y`. -/
inductive SLVar where
  | hole : SLVar
  | x : ℕ → SLVar
  | y : ℕ → SLVar
  deriving DecidableEq, Repr

/-- First-order terms extended with a recursion placeholder `hole`. -/
inductive SLTerm where
  | hole : SLTerm
  | varX : ℕ → SLTerm
  | varY : ℕ → SLTerm
  | app : ℕ → List SLTerm → SLTerm

/-- Total representation of substitutions as maps from variables to terms. -/
abbrev SLSub := SLVar → SLTerm

/-- Embed a variable symbol back into a term. -/
def varToTerm : SLVar → SLTerm
  | .hole => .hole
  | .x i => .varX i
  | .y j => .varY j

/-- The identity substitution. -/
def idSub : SLSub := varToTerm

/-- Apply substitution `σ` simultaneously to every variable in term `t`. -/
def applySub (σ : SLSub) (t : SLTerm) : SLTerm :=
  match t with
  | .hole => σ .hole
  | .varX i => σ (.x i)
  | .varY j => σ (.y j)
  | .app f args => .app f (args.map (applySub σ))
termination_by sizeOf t

/-- Postfix composition `σθ`: `v(σθ) = (vσ)θ`. -/
def compSub (σ θ : SLSub) : SLSub :=
  fun v => applySub θ (σ v)

/-- `σ` unifies a list of equations. -/
def IsUnifier (σ : SLSub) (eqs : List (SLTerm × SLTerm)) : Prop :=
  ∀ p ∈ eqs, applySub σ p.1 = applySub σ p.2

/-- A list of equations is first-order syntactically unifiable. -/
def IsUnifiable (eqs : List (SLTerm × SLTerm)) : Prop :=
  ∃ σ : SLSub, IsUnifier σ eqs

/-- `σ` is an idempotent most general unifier of `eqs` respecting variable
precedence over recursion variables (`hole` may only remain unmapped or bind
to a compound `app` term, never to an ordinary `varX`/`varY` variable). -/
def IsIdempotentMGU (eqs : List (SLTerm × SLTerm)) (σ : SLSub) : Prop :=
  IsUnifier σ eqs ∧
  (∀ τ : SLSub, IsUnifier τ eqs → ∃ ρ : SLSub, ∀ v : SLVar, compSub σ ρ v = τ v) ∧
  (∀ v : SLVar, applySub σ (σ v) = σ v) ∧
  (σ .hole = .hole ∨ ∃ f args, σ .hole = .app f args)

/-- Shift operator `S^V` on `V_N^x`: sends `x_i ↦ x_{i+1}` while fixing
`hole` and `y_j`. -/
def shiftX (t : SLTerm) : SLTerm :=
  match t with
  | .hole => .hole
  | .varX i => .varX (i + 1)
  | .varY j => .varY j
  | .app f args => .app f (args.map shiftX)
termination_by sizeOf t

/-- Shift operator `sh` lifted to substitutions so that
`applySub (shiftXSub μ) (shiftX t) = shiftX (applySub μ t)`. -/
def shiftXSub (μ : SLSub) : SLSub
  | .hole => shiftX (μ .hole)
  | .y j => shiftX (μ (.y j))
  | .x 0 => .varX 0
  | .x (i + 1) => shiftX (μ (.x i))

/-- Left semiloop extension step `ex_{hole}^s(t)`, replacing `hole` in `t`
by `s`. -/
def extendLeft (s : SLTerm) (t : SLTerm) : SLTerm :=
  match t with
  | .hole => s
  | .varX i => .varX i
  | .varY j => .varY j
  | .app f args => .app f (args.map (extendLeft s))
termination_by sizeOf t

/-- The `k`-extension `s_k` of an extendable term `s`:
`s_0 = hole`, `s_{k+1} = ex_{hole}^s(S(s_k))`. -/
def leftExt (s : SLTerm) : ℕ → SLTerm
  | 0 => .hole
  | k + 1 => extendLeft s (shiftX (leftExt s k))

/-- Does `t` contain the recursion variable `hole`? -/
def hasHole (t : SLTerm) : Bool :=
  match t with
  | .hole => true
  | .varX _ => false
  | .varY _ => false
  | .app _ args => args.any hasHole
termination_by sizeOf t

/-- Does `t` contain any `x_i` variable? -/
def hasVarX (t : SLTerm) : Bool :=
  match t with
  | .hole => false
  | .varX _ => true
  | .varY _ => false
  | .app _ args => args.any hasVarX
termination_by sizeOf t

/-- Does `t` contain any `y_j` variable? -/
def hasVarY (t : SLTerm) : Bool :=
  match t with
  | .hole => false
  | .varX _ => false
  | .varY _ => true
  | .app _ args => args.any hasVarY
termination_by sizeOf t

/-- Two-class left semiloop `<s, t|`: `s` contains `hole` and only `V_N^x`
variables (`hasVarY s = false`), while `t` is fixed without `hole` or `V_N^x`
(`var(s) ∩ var(t) = ∅`). -/
def IsLeftSemiloop (s t : SLTerm) : Prop :=
  hasHole s = true ∧ hasVarY s = false ∧ hasHole t = false ∧ hasVarX t = false

/-- Extension `<s, t|_k` is extendably unifiable when solving `s_k =? t` yields
an idempotent m.g.u. whose domain includes `hole` (`σ .hole ≠ .hole`). -/
def extendablyUnifiable (s t : SLTerm) (k : ℕ) : Prop :=
  ∃ σ : SLSub, IsIdempotentMGU [(leftExt s k, t)] σ ∧ σ .hole ≠ .hole

/-- Every `k`-extension (`k ∈ ℕ`) of `<s, t|` is extendably unifiable. -/
def infinitelyLoopUnifiable (s t : SLTerm) : Prop :=
  ∀ k : ℕ, extendablyUnifiable s t k

/-- Collect all indices `i` of `varX i` occurring in `t`. -/
def varXIndices (t : SLTerm) : List ℕ :=
  match t with
  | .hole => []
  | .varX i => [i]
  | .varY _ => []
  | .app _ args => args.flatMap varXIndices
termination_by sizeOf t

/-- Minimum element of a nonempty `List ℕ` (defaulting to `0` on `[]`). -/
def listMin : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: b :: rest => min a (listMin (b :: rest))

/-- Maximum element of a nonempty `List ℕ` (defaulting to `0` on `[]`). -/
def listMax : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: b :: rest => max a (listMax (b :: rest))

/-- Index span `Δ(s) = max_{x_i ∈ var(s)} i - min_{x_i ∈ var(s)} i` (or `0`
if `s` has no `x`-variables). -/
def spanX (s : SLTerm) : ℕ :=
  let xs := varXIndices s
  listMax xs - listMin xs

/-- Restrict `σ` to the `V_N^x` interval `[min_x(s), max_x(s)]` as in
Definition 9 (`σ^Δ`), leaving all other variables mapped by `varToTerm`. -/
def restrictDelta (s : SLTerm) (σ : SLSub) : SLSub
  | .x i =>
    let xs := varXIndices s
    if xs.isEmpty then .varX i
    else if listMin xs ≤ i ∧ i ≤ listMax xs then σ (.x i)
    else .varX i
  | v => varToTerm v

/-- Single step of the restricted extended decomposition `D'` (Definition 9):
given `(σ_k, t_k)`, find an idempotent m.g.u. `μ` of `sσ_k =? t_k` decomposing
as `θ {hole ↦ t'}` with `hole ∉ Dom(θ)` and `t' ≠ hole`, then emit
`t_{k+1} = S^V(t')` and `σ_{k+1}^Δ = (S^V(σ_k θ))|_{[m, m+Δ(s)]}`. -/
def IsDPrimeStep (s : SLTerm) (σk : SLSub) (tk : SLTerm)
    (σnext : SLSub) (tnext : SLTerm) : Prop :=
  ∃ μ : SLSub,
    IsIdempotentMGU [(applySub σk s, tk)] μ ∧
    μ .hole ≠ .hole ∧
    let t' := μ .hole
    let θ : SLSub := fun v => match v with | .hole => .hole | _ => μ v
    tnext = shiftX t' ∧
    σnext = restrictDelta s (shiftXSub (compSub σk θ))

/-- A `D'` decomposition trace for `D'(Id, s, t, r + 1)` over steps `0 .. r`. -/
def IsDPrimeTrace (s t : SLTerm) (r : ℕ) (seq : ℕ → SLSub × SLTerm) : Prop :=
  seq 0 = (idSub, t) ∧
  ∀ k ≤ r, IsDPrimeStep s (seq k).1 (seq k).2 (seq (k + 1)).1 (seq (k + 1)).2

/-- **Open Conjecture (Cerna 2022, arXiv:2201.10298 Abstract & §V-B / VI):**
Theorem 2 shows that the existence of a repeating state `(t_{r-i}, σ^Δ_{r-i}) =
(t_{r-j}, σ^Δ_{r-j})` in `D'(Id, s, t, r + 1)` above the extension stability
threshold `2 * Δ(s)` (Lemma 7, Definition 10: `2 * Δ(s) ≤ j < i ≤ r < r + 1`)
is sufficient for infinite loop unifiability of `<s, t|`. Is this cycle condition
also necessary for every infinitely loop unifiable left semiloop? -/
def SemiloopCycleNecessity : Prop :=
  ∀ s t : SLTerm,
    IsLeftSemiloop s t →
    infinitelyLoopUnifiable s t →
    ∃ (r : ℕ) (seq : ℕ → SLSub × SLTerm),
      2 * spanX s < r ∧
      (∀ k ≤ r + 1, extendablyUnifiable s t k) ∧
      IsDPrimeTrace s t r seq ∧
      ∃ j i : ℕ,
        2 * spanX s ≤ j ∧ j < i ∧ i ≤ r ∧
        (seq (r - i)).2 = (seq (r - j)).2 ∧
        (seq (r - i)).1 = (seq (r - j)).1

/-! ### Sanity Theorems -/

theorem leftExt_one (s : SLTerm) : leftExt s 1 = s := by
  simp [leftExt, shiftX, extendLeft]

/-- Span `Δ(s) = 5` on Cerna's Example 3 / Example 9 term `h(h(x_6, h(x_1, x_6)), hole)`. -/
theorem sample_spanX_eq :
    spanX (.app 0 [.app 0 [.varX 6, .app 0 [.varX 1, .varX 6]], .hole]) = 5 := by
  simp [spanX, varXIndices]
  decide

/-- A concrete two-class left semiloop whose `1`-extension is syntactically
unifiable yet fails `extendablyUnifiable` because variable-over-`hole`
precedence forces `y_0 ↦ hole` rather than `hole ↦ y_0`. -/
theorem sampleNonExtendable_step1 :
    let s : SLTerm := .app 0 [.hole, .varX 0]
    let t : SLTerm := .app 0 [.varY 0, .varY 1]
    IsLeftSemiloop s t ∧
    IsUnifiable [(leftExt s 1, t)] ∧
    ¬ extendablyUnifiable s t 1 := by
  intro s t
  refine ⟨?_, ?_, ?_⟩
  · simp [s, t, IsLeftSemiloop, hasHole, hasVarY, hasVarX]
  · refine ⟨fun v => match v with
      | .hole => .varY 0
      | .x 0 => .varY 1
      | w => varToTerm w, ?_⟩
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    simp [s, t, leftExt_one, applySub, varToTerm]
  · rintro ⟨σ, hσ, hne⟩
    rcases hσ with ⟨hUnif, hGen, _, hPrec⟩
    rcases hPrec with hHole | ⟨f, args, hApp⟩
    · exact hne hHole
    · have hp : applySub σ (leftExt s 1) = applySub σ t :=
        hUnif _ (List.mem_singleton.mpr rfl)
      simp only [leftExt_one, s, t, applySub, List.map_cons, List.map_nil] at hp
      injection hp with _ hlist
      injection hlist with hArg0 _
      rw [hApp] at hArg0
      let τ : SLSub := fun v => match v with
        | .hole => .varY 0
        | .x 0 => .varY 1
        | w => varToTerm w
      have hτ : IsUnifier τ [(leftExt s 1, t)] := by
        intro p hp'
        simp only [List.mem_singleton] at hp'
        subst hp'
        simp [s, t, leftExt_one, applySub, varToTerm, τ]
      rcases hGen τ hτ with ⟨ρ, hρ⟩
      have hy0 := hρ (.y 0)
      change applySub ρ (σ (.y 0)) = τ (.y 0) at hy0
      rw [← hArg0] at hy0
      simp only [applySub, τ, varToTerm] at hy0
      cases hy0

/-- Concrete witness verifying `extendablyUnifiable` at step `1` with an explicit
idempotent most general unifier mapping `hole ↦ c` and `y_0 ↦ x_0`. -/
theorem sampleExtendable_step1 :
    let s : SLTerm := .app 0 [.hole, .varX 0]
    let t : SLTerm := .app 0 [.app 1 [], .varY 0]
    IsLeftSemiloop s t ∧ extendablyUnifiable s t 1 := by
  intro s t
  refine ⟨?_, ?_⟩
  · simp [s, t, IsLeftSemiloop, hasHole, hasVarY, hasVarX]
  · let σ : SLSub := fun v => match v with
      | .hole => .app 1 []
      | .y 0 => .varX 0
      | w => varToTerm w
    refine ⟨σ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      simp [s, t, leftExt_one, applySub, varToTerm, σ]
    · intro τ hτ
      have hEq : applySub τ (leftExt s 1) = applySub τ t :=
        hτ _ (List.mem_singleton.mpr rfl)
      simp only [leftExt_one, s, t, applySub, List.map_cons, List.map_nil] at hEq
      injection hEq with _ hlist
      injection hlist with hHole htail
      injection htail with hVar _
      refine ⟨τ, fun v => ?_⟩
      cases v with
      | hole =>
        simp [compSub, applySub, σ, hHole]
      | x i =>
        simp [compSub, applySub, varToTerm, σ]
      | y j =>
        cases j with
        | zero =>
          simp [compSub, applySub, varToTerm, σ, hVar]
        | succ j' =>
          simp [compSub, applySub, varToTerm, σ]
    · intro v
      cases v with
      | hole => simp [applySub, σ]
      | x i => simp [applySub, varToTerm, σ]
      | y j =>
        cases j <;> simp [applySub, varToTerm, σ]
    · exact Or.inr ⟨1, [], rfl⟩
    · intro h
      cases h

end DriveCurated.Batch212.SE929
