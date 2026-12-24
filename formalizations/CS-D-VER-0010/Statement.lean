/-!
Open Problem CS-D-VER-0010:
Is the Orbit Problem decidable for four-dimensional target subspaces?

Primary sources:
- Bacik and Varonka, "On the Subspace Orbit Problem and the Simultaneous Skolem Problem"
  (arXiv:2601.18349, 2026).
- Kannan and Lipton; Chonev, Ouaknine, and Worrell.

Faithful Lean 4 v4.36.0 formalization of the problem statement using Lean 4 core.
-/

namespace Boundless.Curated.CS_D_VER_0010

/-- Exact rational number represented as `num / den` with `0 < den`. -/
structure RatNum where
  num : Int
  den : Nat
  hDen : 0 < den

/-- Exact equality of rational numbers via cross-multiplication. -/
def ratEq (a b : RatNum) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def ratZero : RatNum := ⟨0, 1, by omega⟩

def ratAdd (a b : RatNum) : RatNum :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.hDen b.hDen⟩

def ratMul (a b : RatNum) : RatNum :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hDen b.hDen⟩

/-- Sum of a finite list of rational numbers. -/
def ratSum : List RatNum -> RatNum
  | [] => ratZero
  | r :: rs => ratAdd r (ratSum rs)

/-- Linear combination `∑_{j : Fin 4} c j * basis j` in `Q^d`. -/
def linComb {d : Nat} (basis : Fin 4 -> Fin d -> RatNum) (c : Fin 4 -> RatNum)
    (i : Fin d) : RatNum :=
  ratSum ((List.finRange 4).map (fun j => ratMul (c j) (basis j i)))

/-- Linear independence of four vectors `basis : Fin 4 -> Fin d -> RatNum` over `Q`,
    ensuring that their span `V ⊆ Q^d` has dimension exactly 4. -/
def isLinIndep4 {d : Nat} (basis : Fin 4 -> Fin d -> RatNum) : Prop :=
  ∀ c : Fin 4 -> RatNum,
    (∀ i : Fin d, ratEq (linComb basis c i) ratZero) ->
    ∀ j : Fin 4, ratEq (c j) ratZero

/-- Membership of vector `y : Fin d -> RatNum` in the 4-dimensional subspace spanned by `basis`. -/
def inSpan4 {d : Nat} (basis : Fin 4 -> Fin d -> RatNum) (y : Fin d -> RatNum) : Prop :=
  ∃ c : Fin 4 -> RatNum, ∀ i : Fin d, ratEq (linComb basis c i) (y i)

/-- Matrix-vector product `M * v` over `Q^d`. -/
def matVecMul {d : Nat} (M : Fin d -> Fin d -> RatNum) (v : Fin d -> RatNum)
    (i : Fin d) : RatNum :=
  ratSum ((List.finRange d).map (fun j => ratMul (M i j) (v j)))

/-- `n`-th orbit iterate `M^n * x` over `Q^d`. -/
def matPowVec {d : Nat} (M : Fin d -> Fin d -> RatNum) (x : Fin d -> RatNum) :
    Nat -> Fin d -> RatNum
  | 0 => x
  | n + 1 => matVecMul M (matPowVec M x n)

/-- An instance of the 4-dimensional Subspace Orbit Problem in ambient dimension `d ≥ 4`:
    a square rational matrix `M ∈ Q^{d × d}`, initial vector `x ∈ Q^d`, and a basis of
    4 linearly independent vectors in `Q^d` spanning the 4-dimensional target subspace `V`. -/
structure Orbit4Instance (d : Nat) where
  hDim : 4 ≤ d
  M : Fin d -> Fin d -> RatNum
  x : Fin d -> RatNum
  basis : Fin 4 -> Fin d -> RatNum
  hIndep : isLinIndep4 basis

/-- The orbit `{M^n x | n ∈ Nat}` hits the 4-dimensional target subspace `V`. -/
def orbitHitsSubspace {d : Nat} (inst : Orbit4Instance d) : Prop :=
  ∃ n : Nat, inSpan4 inst.basis (matPowVec inst.M inst.x n)

/-- Little-endian binary encoding of a natural number (at least 1 bit). -/
def natToBitsFuel : Nat -> Nat -> List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (n % 2 == 1) :: natToBitsFuel fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  if n = 0 then [false] else natToBitsFuel (n + 1) n

/-- Self-delimiting binary encoding of a list of natural numbers. -/
def encodeNatList (xs : List Nat) : List Bool :=
  xs.flatMap (fun n =>
    (natToBits n).flatMap (fun b => [false, b]) ++ [true, false])

/-- Encode a `RatNum` as `[sign, |num|, den]`. -/
def encodeRat (r : RatNum) : List Nat :=
  [if r.num < 0 then 1 else 0, r.num.natAbs, r.den]

/-- Canonical binary encoding of a 4-dimensional Subspace Orbit Problem instance `(d, M, x, basis)`. -/
def encodeOrbitInstance {d : Nat} (inst : Orbit4Instance d) : List Bool :=
  let mNats := (List.finRange d).flatMap (fun i =>
    (List.finRange d).flatMap (fun j => encodeRat (inst.M i j)))
  let xNats := (List.finRange d).flatMap (fun i => encodeRat (inst.x i))
  let bNats := (List.finRange 4).flatMap (fun j =>
    (List.finRange d).flatMap (fun i => encodeRat (inst.basis j i)))
  encodeNatList (d :: (mNats ++ xNats ++ bNats))

/-- Tape head movement directions for a deterministic Turing machine. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq

/-- A standard single-tape deterministic Turing machine over a finite alphabet
    with symbol `0` = blank, `1` = `false`, `2` = `true`. -/
structure DetTM where
  numStates : Nat
  tapeAlpha : Nat
  hAlpha : 3 ≤ tapeAlpha
  startState : Fin numStates
  acceptState : Fin numStates
  rejectState : Fin numStates
  hDistinct : acceptState ≠ rejectState
  delta : Fin numStates -> Fin tapeAlpha -> Fin numStates × Fin tapeAlpha × Move

/-- Configuration of a single-tape deterministic Turing machine. -/
structure TMConfig (M : DetTM) where
  state : Fin M.numStates
  head : Int
  tape : Int -> Fin M.tapeAlpha

/-- Initial configuration of `M` on binary input `x`. -/
def initConfig (M : DetTM) (x : List Bool) : TMConfig M :=
  have _ := M.hAlpha
  { state := M.startState
    head := 0
    tape := fun pos =>
      if h0 : 0 ≤ pos then
        let idx := pos.toNat
        if h1 : idx < x.length then
          if x[idx] then ⟨2, by omega⟩ else ⟨1, by omega⟩
        else
          ⟨0, by omega⟩
      else
        ⟨0, by omega⟩ }

/-- One execution step of deterministic Turing machine `M`. Halting states are absorbing. -/
def stepTM (M : DetTM) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state = M.acceptState ∨ cfg.state = M.rejectState then
    cfg
  else
    let sym := cfg.tape cfg.head
    let (nextState, writeSym, dir) := M.delta cfg.state sym
    let nextHead := match dir with
      | Move.left => cfg.head - 1
      | Move.stay => cfg.head
      | Move.right => cfg.head + 1
    let nextTape := fun p => if p = cfg.head then writeSym else cfg.tape p
    { state := nextState, head := nextHead, tape := nextTape }

/-- Run `M` for `t` steps starting from `cfg`. -/
def runTM (M : DetTM) : Nat -> TMConfig M -> TMConfig M
  | 0, cfg => cfg
  | t + 1, cfg => runTM M t (stepTM M cfg)

/-- `M` halts on input `x` within `t` steps. -/
def DetTM.haltsIn (M : DetTM) (x : List Bool) (t : Nat) : Prop :=
  let finalCfg := runTM M t (initConfig M x)
  finalCfg.state = M.acceptState ∨ finalCfg.state = M.rejectState

/-- `M` accepts input `x` within `t` steps. -/
def DetTM.acceptsIn (M : DetTM) (x : List Bool) (t : Nat) : Prop :=
  (runTM M t (initConfig M x)).state = M.acceptState

/-- Open Problem CS-D-VER-0010:
    The Orbit Problem for 4-dimensional target subspaces over `Q` is decidable: there exists
    a deterministic Turing machine that halts on every encoded instance `(d, M, x, basis)`
    and accepts iff `∃ n : Nat, M^n x ∈ span(basis)`. -/
def OpenProblem : Prop :=
  ∃ (M : DetTM),
    ∀ (d : Nat) (inst : Orbit4Instance d),
      let x := encodeOrbitInstance inst
      (∃ t : Nat, M.haltsIn x t) ∧
      ((∃ t : Nat, M.acceptsIn x t) ↔ orbitHitsSubspace inst)

end Boundless.Curated.CS_D_VER_0010
