namespace DriveCurated.Batch256.TC1281

/-- Fuel-bounded Euclidean GCD helper on natural numbers. -/
def gcdAux : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | fuel + 1, a, b => gcdAux fuel b (a % b)

/-- Greatest common divisor of two natural numbers. -/
def myGcd (a b : Nat) : Nat :=
  gcdAux (b + 1) a b

/-- Canonical nonnegative rational number `num / (denPred + 1)`. -/
structure NNRat where
  num : Nat
  denPred : Nat
  deriving DecidableEq

/-- Construct a reduced nonnegative rational `num / den` (defaulting `0` when `den = 0`). -/
def mkNNRat (num den : Nat) : NNRat :=
  if den = 0 then ⟨0, 0⟩
  else
    let g := myGcd num den
    let g' := if g = 0 then 1 else g
    ⟨num / g', (den / g') - 1⟩

/-- Addition of canonical nonnegative rationals. -/
def addNNRat (a b : NNRat) : NNRat :=
  mkNNRat (a.num * (b.denPred + 1) + b.num * (a.denPred + 1))
          ((a.denPred + 1) * (b.denPred + 1))

/-- Order relation `a ≤ b` on nonnegative rationals. -/
def leNNRat (a b : NNRat) : Prop :=
  a.num * (b.denPred + 1) ≤ b.num * (a.denPred + 1)

/-- Contribution of vertex `u ∈ S` to the cut `(S, V \ S)`. -/
def rowCutSum {n : Nat} (w : Fin n → Fin n → NNRat) (S : Fin n → Bool) (u : Fin n) : NNRat :=
  (List.finRange n).foldl
    (fun acc v => if S v = false then addNNRat acc (w u v) else acc)
    ⟨0, 0⟩

/-- Exact cut weight `∑_{u ∈ S, v ∉ S} w(u, v)`. -/
def cutVal {n : Nat} (w : Fin n → Fin n → NNRat) (S : Fin n → Bool) : NNRat :=
  (List.finRange n).foldl
    (fun acc u => if S u = true then addNNRat acc (rowCutSum w S u) else acc)
    ⟨0, 0⟩

/-- A valid undirected weighted graph has zero self-loops, symmetric weights,
and reduced rational representations (so queries depend only on mathematical values). -/
def IsValidWGraph {n : Nat} (w : Fin n → Fin n → NNRat) : Prop :=
  (∀ u : Fin n, w u u = ⟨0, 0⟩) ∧
  (∀ u v : Fin n, w u v = w v u) ∧
  (∀ u v : Fin n, myGcd (w u v).num ((w u v).denPred + 1) = 1)

/-- A cut `S ⊆ Fin n` is proper (nontrivial) when both `S` and its complement are nonempty. -/
def IsProperCut {n : Nat} (S : Fin n → Bool) : Prop :=
  (∃ u : Fin n, S u = true) ∧ (∃ v : Fin n, S v = false)

/-- `S` is a global minimum cut of `w`. -/
def IsMinCut {n : Nat} (w : Fin n → Fin n → NNRat) (S : Fin n → Bool) : Prop :=
  IsProperCut S ∧
  ∀ S' : Fin n → Bool, IsProperCut S' → leNNRat (cutVal w S) (cutVal w S')

/-- Adaptive cut-query decision tree over `n` vertices returning a candidate cut. -/
inductive CutTree (n : Nat) : Type where
  | ret : (Fin n → Bool) → CutTree n
  | query : (Fin n → Bool) → (NNRat → CutTree n) → CutTree n

/-- Evaluation of a cut-query decision tree against weighted graph `w`. -/
def evalCutTree {n : Nat} (w : Fin n → Fin n → NNRat) : CutTree n → (Fin n → Bool)
  | .ret out => out
  | .query S next => evalCutTree w (next (cutVal w S))

/-- Worst-case query depth bound `≤ d` for a cut-query decision tree. -/
inductive DepthLE {n : Nat} : Nat → CutTree n → Prop where
  | ret (d : Nat) (out : Fin n → Bool) : DepthLE d (.ret out)
  | query (d : Nat) (S : Fin n → Bool) (next : NNRat → CutTree n) :
      (∀ r : NNRat, DepthLE d (next r)) → DepthLE (d + 1) (.query S next)

/--
Open problem (`arXiv:2607.01216v1`, Chakrabarty & Liao, 2026; citing `ApersEGLMN22`):
Does there exist a randomized cut-query algorithm making `O(n)` cut queries (without
the `log n` factor present in Mukhopadhyay-Nanongkai's `Õ(n)` algorithm) that finds
a global minimum cut of an arbitrary `n`-vertex weighted graph with probability at least `2/3`?
-/
def TC1281_WeightedMinCutRandLinearCutQueries : Prop :=
  ∃ C : Nat, ∀ n : Nat, 2 ≤ n →
    ∃ (m : Nat) (alg : Fin m → CutTree n),
      1 ≤ m ∧
      (∀ r : Fin m, DepthLE (C * n) (alg r)) ∧
      ∀ (w : Fin n → Fin n → NNRat), IsValidWGraph w →
        ∃ pass : Fin m → Bool,
          ((List.finRange m).filter pass).length * 3 ≥ m * 2 ∧
          ∀ r : Fin m, pass r = true → IsMinCut w (evalCutTree w (alg r))

/-! ## Sanity Checks -/

private def triW (u v : Fin 3) : NNRat :=
  if u = v then ⟨0, 0⟩ else ⟨1, 0⟩

private def triCut0 (u : Fin 3) : Bool :=
  decide (u.val = 0)

theorem tc1281_sanity_valid_triW : IsValidWGraph triW := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    simp [triW]
  · intro u v
    unfold triW
    by_cases h : u = v
    · subst h
      simp
    · have h' : v ≠ u := fun heq => h heq.symm
      simp [h, h']
  · intro u v
    unfold triW
    by_cases h : u = v
    · simp [h]
      decide
    · simp [h]
      decide

theorem tc1281_sanity_cutVal_triCut0 : cutVal triW triCut0 = ⟨2, 0⟩ := rfl

private def triMask (b0 b1 b2 : Bool) (u : Fin 3) : Bool :=
  match u.val with
  | 0 => b0
  | 1 => b1
  | _ => b2

private theorem triMask_eq (S : Fin 3 → Bool) :
    S = triMask (S ⟨0, by decide⟩) (S ⟨1, by decide⟩) (S ⟨2, by decide⟩) := by
  funext u
  rcases u with ⟨uv, huv⟩
  match uv with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => exact absurd huv (by omega)

private theorem triMask_min (b0 b1 b2 : Bool)
    (hu : ∃ u : Fin 3, triMask b0 b1 b2 u = true)
    (hv : ∃ v : Fin 3, triMask b0 b1 b2 v = false) :
    leNNRat (cutVal triW triCut0) (cutVal triW (triMask b0 b1 b2)) := by
  cases b0 <;> cases b1 <;> cases b2
  · exfalso
    rcases hu with ⟨⟨uv, huv⟩, hu⟩
    match uv with
    | 0 => exact Bool.noConfusion hu
    | 1 => exact Bool.noConfusion hu
    | 2 => exact Bool.noConfusion hu
    | k + 3 => exact absurd huv (by omega)
  · dsimp [leNNRat]; decide
  · dsimp [leNNRat]; decide
  · dsimp [leNNRat]; decide
  · dsimp [leNNRat]; decide
  · dsimp [leNNRat]; decide
  · dsimp [leNNRat]; decide
  · exfalso
    rcases hv with ⟨⟨uv, huv⟩, hv⟩
    match uv with
    | 0 => exact Bool.noConfusion hv
    | 1 => exact Bool.noConfusion hv
    | 2 => exact Bool.noConfusion hv
    | k + 3 => exact absurd huv (by omega)

theorem tc1281_sanity_mincut_triCut0 : IsMinCut triW triCut0 := by
  refine ⟨⟨⟨⟨0, by decide⟩, rfl⟩, ⟨⟨1, by decide⟩, rfl⟩⟩, ?_⟩
  intro S' hS'
  rw [triMask_eq S'] at hS' ⊢
  exact triMask_min (S' ⟨0, by decide⟩) (S' ⟨1, by decide⟩) (S' ⟨2, by decide⟩) hS'.1 hS'.2

end DriveCurated.Batch256.TC1281
