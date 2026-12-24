/-!
Open Problem CS-F-ALG-0073:
Can Pfaffian graphs be recognized in deterministic polynomial time?

Primary sources:
- Pant and Singh, "Pfaffian Recognition is in coRP" (arXiv:2610.29817, October 2026).
- Kasteleyn (1963); Vazirani and Yannakakis (1989); Robertson, Seymour, and Thomas (1999);
  McCuaig (2004).

Faithful Lean 4 v4.36.0 formalization of the problem statement using Lean 4 core.
-/

namespace Boundless.Curated.CS_F_ALG_0073

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n -> Fin n -> Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- `D` is an orientation of `G`: every undirected edge `{u, v}` of `G` is directed
    either from `u` to `v` or from `v` to `u`, and non-edges have no directed arcs. -/
def isOrientation {n : Nat} (G : FinGraph n) (D : Fin n -> Fin n -> Bool) : Prop :=
  ∀ u v, (D u v = true -> G.adj u v = true) ∧
         (G.adj u v = true -> (D u v = true ↔ D v u = false))

/-- `M` is a perfect matching of `G`, represented as a fixed-point-free involution on `Fin n`
    whose orbits are edges of `G`. -/
def isPerfectMatching {n : Nat} (G : FinGraph n) (M : Fin n -> Fin n) : Prop :=
  ∀ u, M u ≠ u ∧ M (M u) = u ∧ G.adj u (M u) = true

/-- Number of crossing pairs of matched edges `{u, M u}` and `{w, M w}` with
    `u < w < M u < M w`. -/
def crossingCount {n : Nat} (M : Fin n -> Fin n) : Nat :=
  (List.finRange n).foldl (fun acc u =>
    acc + (List.finRange n).countP (fun w =>
      decide (u.val < w.val ∧ w.val < (M u).val ∧ (M u).val < (M w).val))) 0

/-- Number of matched edges `{u, M u}` with `u < M u` oriented backward (`D u (M u) = false`). -/
def backwardCount {n : Nat} (D : Fin n -> Fin n -> Bool) (M : Fin n -> Fin n) : Nat :=
  (List.finRange n).countP (fun u =>
    decide (u.val < (M u).val ∧ D u (M u) = false))

/-- The sign (modulo 2, where `0` represents `+1` and `1` represents `-1`) contributed by
    perfect matching `M` in the Pfaffian expansion of the skew-symmetric adjacency matrix
    associated with orientation `D`. -/
def pfaffianSign {n : Nat} (D : Fin n -> Fin n -> Bool) (M : Fin n -> Fin n) : Nat :=
  (crossingCount M + backwardCount D M) % 2

/-- An orientation `D` of `G` is Pfaffian if all perfect matchings of `G` contribute with
    the same sign to the Pfaffian expansion. -/
def isPfaffianOrientation {n : Nat} (G : FinGraph n) (D : Fin n -> Fin n -> Bool) : Prop :=
  isOrientation G D ∧
  ∀ M1 M2, isPerfectMatching G M1 -> isPerfectMatching G M2 ->
    pfaffianSign D M1 = pfaffianSign D M2

/-- A graph `G` is Pfaffian if it has at least one Pfaffian orientation. -/
def isPfaffian {n : Nat} (G : FinGraph n) : Prop :=
  ∃ D, isPfaffianOrientation G D

/-- Canonical binary encoding of a finite graph `G` on `Fin n` as its flattened
    `n × n` adjacency matrix of length `n * n`. -/
def encodeGraph {n : Nat} (G : FinGraph n) : List Bool :=
  (List.finRange n).flatMap (fun u =>
    (List.finRange n).map (fun v => G.adj u v))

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

/-- Configuration of a single-tape deterministic Turing machine with a two-sided tape. -/
structure TMConfig (M : DetTM) where
  state : Fin M.numStates
  head : Int
  tape : Int -> Fin M.tapeAlpha

/-- Initial configuration of `M` on binary input `x` placed at positions `0, ..., x.length - 1`. -/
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

/-- Run `M` for `t` steps starting from configuration `cfg`. -/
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

/-- Open Problem CS-F-ALG-0073:
    There exists a deterministic polynomial-time Turing machine that decides, for every
    finite simple undirected graph `G` (given by its adjacency matrix), whether `G` is Pfaffian. -/
def OpenProblem : Prop :=
  ∃ (M : DetTM) (c k : Nat),
    ∀ (n : Nat) (G : FinGraph n),
      let x := encodeGraph G
      let budget := c * (x.length + 1) ^ k
      M.haltsIn x budget ∧ (M.acceptsIn x budget ↔ isPfaffian G)

end Boundless.Curated.CS_F_ALG_0073
