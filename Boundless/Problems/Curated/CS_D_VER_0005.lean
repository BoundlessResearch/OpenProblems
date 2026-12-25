/-!
Open Problem CS-D-VER-0005:
Can turn-based discounted-sum games be solved in polynomial time?

Primary source:
- Asadi, Chatterjee, Saona, and Svoboda (arXiv:2405.02479).

Faithful Lean 4 v4.36.0 formalization of the problem statement using Lean 4 core.
-/

namespace Boundless.Curated.CS_D_VER_0005

/-- A finite two-player turn-based discounted-sum game on vertex set `Fin n` (`1 ≤ n`) with:
    - `owner v = false` for maximiser (Max) and `true` for minimiser (Min),
    - directed adjacency `edge` with totality (`hTotal`) so every play is infinite,
    - integer edge weights `weight u v : Int`,
    - rational discount factor `lam = lamNum / lamDen` in `(0, 1)`,
    - rational threshold `thr = thrNum / thrDen` (`0 < thrDen`). -/
structure DiscountedGame (n : Nat) where
  hPos : 1 ≤ n
  owner : Fin n -> Bool
  edge : Fin n -> Fin n -> Bool
  hTotal : ∀ v, ∃ w, edge v w = true
  weight : Fin n -> Fin n -> Int
  lamNum : Nat
  lamDen : Nat
  hLamPos : 0 < lamNum
  hLamLt : lamNum < lamDen
  thrNum : Int
  thrDen : Nat
  hThrDen : 0 < thrDen

/-- An infinite sequence of vertices `π : Nat -> Fin n` is a valid play from `v0` in `G`
    if it starts at `v0` and follows directed edges of `G` at every step. -/
def isValidPlay {n : Nat} (G : DiscountedGame n) (v0 : Fin n) (π : Nat -> Fin n) : Prop :=
  π 0 = v0 ∧ ∀ t, G.edge (π t) (π (t + 1)) = true

/-- Maximum absolute edge weight `W = max_{u, v} |weight u v|` across all vertex pairs in `G`. -/
def maxAbsWeight {n : Nat} (G : DiscountedGame n) : Nat :=
  (List.finRange n).foldl (fun acc u =>
    (List.finRange n).foldl (fun acc2 v =>
      Nat.max acc2 (G.weight u v).natAbs) acc) 0

/-- Scaled `K`-term prefix discounted sum:
    `prefixScaled G π K = lamDen^K * ∑_{i=0}^{K-1} (lamNum / lamDen)^i * weight (π i) (π (i + 1))`
    computed exactly over `Int`. -/
def prefixScaled {n : Nat} (G : DiscountedGame n) (π : Nat -> Fin n) : Nat -> Int
  | 0 => 0
  | K + 1 =>
      (G.lamDen : Int) * prefixScaled G π K +
      (G.lamDen : Int) * ((G.lamNum : Int) ^ K) * G.weight (π K) (π (K + 1))

/-- Exact infinite discounted-sum threshold predicate:
    `∑_{i=0}^∞ (lamNum / lamDen)^i * weight (π i) (π (i + 1)) ≥ thrNum / thrDen`.
    Since every edge weight satisfies `|w| ≤ W := maxAbsWeight G` and `lam = lamNum / lamDen ∈ (0, 1)`,
    the tail from index `K` onward is bounded in absolute value by `lam^K * W / (1 - lam)`.
    Therefore the infinite series is `≥ thr` iff for every `K : Nat`,
    `prefixSum_K + lam^K * W / (1 - lam) ≥ thr`. Clearing the positive denominator
    `lamDen^K * (lamDen - lamNum) * thrDen` yields an exact integer inequality. -/
def discountedPayoffGe {n : Nat} (G : DiscountedGame n) (π : Nat -> Fin n) : Prop :=
  let W : Int := (maxAbsWeight G : Int)
  let gap : Int := (G.lamDen - G.lamNum : Int)
  let td : Int := (G.thrDen : Int)
  ∀ K : Nat,
    prefixScaled G π K * gap * td +
      ((G.lamNum : Int) ^ K) * (G.lamDen : Int) * W * td ≥
    G.thrNum * ((G.lamDen : Int) ^ K) * gap

/-- A history-dependent strategy `σ : List (Fin n) -> Fin n` for the maximiser is valid if,
    whenever a nonempty history ends at a Max-owned vertex `v`, `σ` chooses an outgoing edge. -/
def isValidMaxStrategy {n : Nat} (G : DiscountedGame n) (σ : List (Fin n) -> Fin n) : Prop :=
  ∀ (hist : List (Fin n)) (v : Fin n),
    hist.getLast? = some v -> G.owner v = false -> G.edge v (σ hist) = true

/-- Play `π` conforms to Max's strategy `σ` if at every step `t` where `π t` belongs to Max,
    the next vertex `π (t + 1)` equals `σ [π 0, ..., π t]`. -/
def conformsToMax {n : Nat} (G : DiscountedGame n) (σ : List (Fin n) -> Fin n)
    (π : Nat -> Fin n) : Prop :=
  ∀ t, G.owner (π t) = false -> π (t + 1) = σ ((List.range (t + 1)).map π)

/-- The maximiser can guarantee discounted payoff at least the threshold from `v0` iff
    Max has a valid strategy ensuring `discountedPayoffGe G π` against all conforming plays. -/
def maxGuarantees {n : Nat} (G : DiscountedGame n) (v0 : Fin n) : Prop :=
  ∃ σ, isValidMaxStrategy G σ ∧
    ∀ π, isValidPlay G v0 π -> conformsToMax G σ π -> discountedPayoffGe G π

/-- Little-endian binary encoding of a natural number (at least 1 bit). -/
def natToBitsFuel : Nat -> Nat -> List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (n % 2 == 1) :: natToBitsFuel fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  if n = 0 then [false] else natToBitsFuel (n + 1) n

/-- Self-delimiting binary encoding of a list of natural numbers (`00` = 0, `01` = 1, `10` = sep). -/
def encodeNatList (xs : List Nat) : List Bool :=
  xs.flatMap (fun n =>
    (natToBits n).flatMap (fun b => [false, b]) ++ [true, false])

/-- Encode an integer as a pair `[sign, magnitude]` (`0` = non-negative, `1` = negative). -/
def encodeIntPair (z : Int) : List Nat :=
  [if z < 0 then 1 else 0, z.natAbs]

/-- Canonical binary encoding of a turn-based discounted-sum game instance `(G, v0)` with
    edge weights, discount factor `lamNum / lamDen`, and threshold `thrNum / thrDen` all
    encoded in binary. -/
def encodeDiscountedInstance {n : Nat} (G : DiscountedGame n) (v0 : Fin n) : List Bool :=
  let weightNats := (List.finRange n).flatMap (fun u =>
    (List.finRange n).flatMap (fun v => encodeIntPair (G.weight u v)))
  let header := encodeNatList
    ([n, v0.val, G.lamNum, G.lamDen, G.thrDen] ++ encodeIntPair G.thrNum ++ weightNats)
  let owners := (List.finRange n).map G.owner
  let adjBits := (List.finRange n).flatMap (fun u =>
    (List.finRange n).map (fun v => G.edge u v))
  header ++ [true, true] ++ owners ++ adjBits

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

/-- Open Problem CS-D-VER-0005:
    There exists a deterministic polynomial-time Turing machine deciding, for every finite
    turn-based discounted-sum game `G` (with edge weights, discount factor, and threshold
    encoded in binary) and starting vertex `v0`, whether the maximiser can guarantee
    discounted payoff at least the threshold. -/
def OpenProblem : Prop :=
  ∃ (M : DetTM) (c k : Nat),
    ∀ (n : Nat) (G : DiscountedGame n) (v0 : Fin n),
      let x := encodeDiscountedInstance G v0
      let budget := c * (x.length + 1) ^ k
      M.haltsIn x budget ∧ (M.acceptsIn x budget ↔ maxGuarantees G v0)

end Boundless.Curated.CS_D_VER_0005
