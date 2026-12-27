/-!
Open Problem CS-F-ALG-0161:
Can Vertex Integrity be solved in time 2^{O(k)} n^{O(1)}, where k is the vertex integrity?

Primary source:
- Hanaka, Lampis, Vasilakis, and Yoshiwatari, "Parameterized Vertex Integrity Revisited"
  (arXiv:2402.09971v2; MFCS 2024, LIPIcs.MFCS.2024.58, Section 8).

Faithful Lean 4 v4.36.0 formalization of the problem statement using Lean 4 core.
-/

namespace Boundless.Curated.CS_F_ALG_0161

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n -> Fin n -> Bool
  hSymm : ∀ u v, adj u v = adj v u
  hLoopless : ∀ v, adj v v = false

/-- Reachability between `u` and `v` in `G - S` (avoiding vertex set `S`). -/
inductive reachesAvoiding {n : Nat} (G : SimpleGraph n) (S : List (Fin n)) :
    Fin n -> Fin n -> Prop where
  | refl {u : Fin n} : u ∉ S -> reachesAvoiding G S u u
  | step {u w v : Fin n} :
      u ∉ S -> w ∉ S -> G.adj u w = true ->
      reachesAvoiding G S w v -> reachesAvoiding G S u v

/-- A graph `G` has vertex integrity `vi(G) ≤ k` iff there exists a separator `S ⊆ V(G)`
    with `|S| ≤ k` such that every connected component `C` of `G - S` satisfies
    `|S| + |C| ≤ k` (with `max_C |C| = 0` when `S = V(G)`). -/
def hasVertexIntegrityLe {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ S : List (Fin n),
    S.Nodup ∧
    S.length ≤ k ∧
    ∀ v : Fin n, v ∉ S ->
      ∃ C : List (Fin n),
        C.Nodup ∧
        S.length + C.length ≤ k ∧
        ∀ u : Fin n, reachesAvoiding G S v u -> u ∈ C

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

/-- Canonical binary encoding of a Vertex Integrity instance `(n, k, G)` via its adjacency matrix. -/
def encodeVIInstance {n : Nat} (G : SimpleGraph n) (k : Nat) : List Bool :=
  let adjBits := (List.finRange n).flatMap (fun u =>
    (List.finRange n).map (fun v => if G.adj u v then 1 else 0))
  encodeNatList (n :: k :: adjBits)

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

/-- One deterministic execution step of `M`. Halting states are absorbing. -/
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

/-- Open Problem CS-F-ALG-0161:
    There exists a deterministic algorithm deciding `vi(G) ≤ k` for every `n`-vertex graph
    `G` and integer `k` in single-exponential FPT time `2^{O(k)} * n^{O(1)}`
    (i.e. `c * 2 ^ (d * k) * (n + 1) ^ e` steps for universal constants `c, d, e`). -/
def OpenProblem : Prop :=
  ∃ (M : DetTM) (c d e : Nat),
    ∀ (n k : Nat) (G : SimpleGraph n),
      let x := encodeVIInstance G k
      let budget := c * 2 ^ (d * k) * (n + 1) ^ e
      M.haltsIn x budget ∧ (M.acceptsIn x budget ↔ hasVertexIntegrityLe G k)

end Boundless.Curated.CS_F_ALG_0161
