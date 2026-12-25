/-!
Open Problem CS-D-VER-0001:
Can parity games be solved in polynomial time?

Primary sources:
- Czerwiński, Daviaud, Fijalkow, Jurdziński, Lazić, and Parys (arXiv:1807.10546, SODA 2019).
- Calude et al. (2017); Jurdziński–Lazić; Fearnley et al.; Lehtinen.

Faithful Lean 4 v4.36.0 formalization of the problem statement using Lean 4 core.
-/

namespace Boundless.Curated.CS_D_VER_0001

/-- A finite parity game on vertex set `Fin n` (`1 ≤ n`).
    `owner v = false` means vertex `v` belongs to player Even; `owner v = true` means Odd.
    Each vertex carries a natural-number priority `priority v`, and every vertex has at least
    one outgoing edge (`hTotal`) so infinite plays are always well-defined. -/
structure ParityGame (n : Nat) where
  hPos : 1 ≤ n
  owner : Fin n -> Bool
  priority : Fin n -> Nat
  edge : Fin n -> Fin n -> Bool
  hTotal : ∀ v, ∃ w, edge v w = true

/-- An infinite sequence of vertices `π : Nat -> Fin n` is a valid play from `v0` in `G`
    if it starts at `v0` and follows directed edges of `G` at every step. -/
def isValidPlay {n : Nat} (G : ParityGame n) (v0 : Fin n) (π : Nat -> Fin n) : Prop :=
  π 0 = v0 ∧ ∀ t, G.edge (π t) (π (t + 1)) = true

/-- Player Even wins play `π` iff the largest priority occurring infinitely often along `π`
    is even. Since `Fin n` is finite, there is a unique maximum priority occurring infinitely
    often: some even `p` occurs infinitely often and no priority strictly greater than `p`
    occurs infinitely often. -/
def evenWinsPlay {n : Nat} (G : ParityGame n) (π : Nat -> Fin n) : Prop :=
  ∃ p : Nat,
    p % 2 = 0 ∧
    (∀ T, ∃ t, T ≤ t ∧ G.priority (π t) = p) ∧
    (∃ T, ∀ t, T ≤ t -> G.priority (π t) ≤ p)

/-- A history-dependent strategy `σ : List (Fin n) -> Fin n` for player Even is valid if,
    whenever a nonempty history ends at an Even-owned vertex `v`, `σ` picks an outgoing edge
    from `v`. -/
def isValidEvenStrategy {n : Nat} (G : ParityGame n) (σ : List (Fin n) -> Fin n) : Prop :=
  ∀ (hist : List (Fin n)) (v : Fin n),
    hist.getLast? = some v -> G.owner v = false -> G.edge v (σ hist) = true

/-- Play `π` conforms to Even's strategy `σ` if at every step `t` where `π t` belongs to Even,
    the next vertex `π (t + 1)` equals `σ [π 0, ..., π t]`. -/
def conformsToEven {n : Nat} (G : ParityGame n) (σ : List (Fin n) -> Fin n)
    (π : Nat -> Fin n) : Prop :=
  ∀ t, G.owner (π t) = false -> π (t + 1) = σ ((List.range (t + 1)).map π)

/-- Player Even wins `G` from starting vertex `v0` iff Even has a valid winning strategy
    against all plays conforming to it. -/
def evenWinsFrom {n : Nat} (G : ParityGame n) (v0 : Fin n) : Prop :=
  ∃ σ, isValidEvenStrategy G σ ∧
    ∀ π, isValidPlay G v0 π -> conformsToEven G σ π -> evenWinsPlay G π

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

/-- Canonical binary encoding of a parity game instance `(G, v0)` with priorities written in
    binary: header `[n, v0.val]`, priorities in binary, followed by owner bits and the
    flattened `n × n` adjacency matrix. Its length is polynomial in `n` and the binary bit-length
    of the priorities. -/
def encodeParityInstance {n : Nat} (G : ParityGame n) (v0 : Fin n) : List Bool :=
  let headerAndPriorities :=
    encodeNatList (n :: v0.val :: (List.finRange n).map G.priority)
  let owners := (List.finRange n).map G.owner
  let adjBits := (List.finRange n).flatMap (fun u =>
    (List.finRange n).map (fun v => G.edge u v))
  headerAndPriorities ++ [true, true] ++ owners ++ adjBits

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

/-- Open Problem CS-D-VER-0001:
    There exists a deterministic polynomial-time Turing machine deciding, for every finite
    parity game `G` (with priorities encoded in binary) and starting vertex `v0`, whether
    player Even has a winning strategy from `v0`. -/
def OpenProblem : Prop :=
  ∃ (M : DetTM) (c k : Nat),
    ∀ (n : Nat) (G : ParityGame n) (v0 : Fin n),
      let x := encodeParityInstance G v0
      let budget := c * (x.length + 1) ^ k
      M.haltsIn x budget ∧ (M.acceptsIn x budget ↔ evenWinsFrom G v0)

end Boundless.Curated.CS_D_VER_0001
