/-!
Open Problem CS-F-ALG-0152:
Is there a polynomial-time o(rho)-approximation algorithm for Shortest Common Supersequence
over an alphabet of size rho?

Primary source:
- Das and Sun, "Almost Tight Approximation Hardness and Online Algorithms for Resource
  Scheduling" (arXiv:2509.01086, Section 1.1; SPAA 2025).

Faithful Lean 4 v4.36.0 formalization of the problem statement using Lean 4 core.
-/

namespace Boundless.Curated.CS_F_ALG_0152

/-- `isSubseq w s` holds iff `w` is a (not necessarily contiguous) subsequence of `s`. -/
inductive isSubseq {α : Type} : List α -> List α -> Prop where
  | nil (s : List α) : isSubseq [] s
  | consMatch (a : α) (w s : List α) : isSubseq w s -> isSubseq (a :: w) (a :: s)
  | consSkip (a : α) (w s : List α) : isSubseq w s -> isSubseq w (a :: s)

/-- String `s` is a common supersequence of `strings` iff every string in `strings` is a
    subsequence of `s`. -/
def isCommonSuperseq {α : Type} (strings : List (List α)) (s : List α) : Prop :=
  ∀ w, w ∈ strings -> isSubseq w s

/-- An instance of Shortest Common Supersequence (SCS) over an alphabet `Fin rho` (`1 ≤ rho`):
    a nonempty finite list of strings over `Fin rho`. -/
structure SCSInstance (rho : Nat) where
  hRho : 1 ≤ rho
  strings : List (List (Fin rho))
  hNonempty : strings ≠ []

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

/-- Canonical binary encoding of a string over `Fin rho`. -/
def encodeString {rho : Nat} (s : List (Fin rho)) : List Bool :=
  encodeNatList (s.length :: s.map Fin.val)

/-- Canonical binary encoding of an SCS instance `(rho, strings)`. -/
def encodeSCSInstance {rho : Nat} (inst : SCSInstance rho) : List Bool :=
  let flatStrings := inst.strings.flatMap (fun w => w.length :: w.map Fin.val)
  encodeNatList (rho :: inst.strings.length :: flatStrings)

/-- Tape head movement directions for a deterministic Turing machine. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq

/-- A standard single-tape deterministic Turing machine transducer over a finite alphabet
    with symbol `0` = blank, `1` = `false`, `2` = `true`. -/
structure DetTM where
  numStates : Nat
  tapeAlpha : Nat
  hAlpha : 3 ≤ tapeAlpha
  startState : Fin numStates
  haltState : Fin numStates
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

/-- One deterministic execution step of `M`. The halt state is absorbing. -/
def stepTM (M : DetTM) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state = M.haltState then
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

/-- `M` halts on input `x` within `t` steps and writes the exact binary output `y` on tape
    cells `[0, y.length)` followed by blank `0` at cell `y.length`. -/
def DetTM.outputsIn (M : DetTM) (x y : List Bool) (t : Nat) : Prop :=
  let cfg := runTM M t (initConfig M x)
  cfg.state = M.haltState ∧
  (∀ i (hi : i < y.length),
    (cfg.tape (i : Int)).val = if y[i] then 2 else 1) ∧
  (cfg.tape (y.length : Int)).val = 0

/-- Open Problem CS-F-ALG-0152:
    There exists a deterministic polynomial-time algorithm `M` that, on every nonempty SCS
    instance over an alphabet of size `rho`, outputs a valid common supersequence `out`
    achieving an `o(rho)`-approximation ratio: for every `m ≥ 1`, there exists `rho0` such
    that for all `rho ≥ rho0` and all instances over `Fin rho`, the output `out` satisfies
    `m * out.length ≤ rho * u.length` for every common supersequence `u` (equivalently
    `out.length ≤ (rho / m) * OPT`). -/
def OpenProblem : Prop :=
  ∃ (M : DetTM) (c k : Nat),
    (∀ (rho : Nat) (inst : SCSInstance rho),
      let x := encodeSCSInstance inst
      let budget := c * (x.length + 1) ^ k
      ∃ out : List (Fin rho),
        isCommonSuperseq inst.strings out ∧
        M.outputsIn x (encodeString out) budget) ∧
    (∀ m : Nat, 1 ≤ m ->
      ∃ rho0 : Nat,
        ∀ (rho : Nat), rho0 ≤ rho ->
          ∀ (inst : SCSInstance rho),
            let x := encodeSCSInstance inst
            let budget := c * (x.length + 1) ^ k
            ∀ (out : List (Fin rho)),
              M.outputsIn x (encodeString out) budget ->
              ∀ (u : List (Fin rho)),
                isCommonSuperseq inst.strings u ->
                m * out.length ≤ rho * u.length)

end Boundless.Curated.CS_F_ALG_0152
