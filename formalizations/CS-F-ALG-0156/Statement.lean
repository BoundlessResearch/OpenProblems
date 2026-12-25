/-!
Open Problem CS-F-ALG-0156:
Does unweighted non-preemptive throughput maximization on identical machines have a PTAS?

Primary source:
- Tong and Xu, "Coordinating Boundaries: Improved Approximation Algorithms for Unweighted
  Non-Preemptive Throughput Maximization" (arXiv:2610.34656, October 2026, Section 1.2).

Faithful Lean 4 v4.36.0 formalization of the problem statement using Lean 4 core.
-/

namespace Boundless.Curated.CS_F_ALG_0156

/-- A job with positive integer processing time `p`, release time `r`, and deadline `d > r`. -/
structure Job where
  p : Nat
  r : Nat
  d : Nat
  hProc : 1 ≤ p
  hWindow : r < d

/-- An instance of unweighted non-preemptive throughput maximization on `m ≥ 1` identical
    machines with a finite list of jobs. -/
structure ThroughputInstance where
  m : Nat
  hMachines : 1 ≤ m
  jobs : List Job

/-- A scheduled placement of a job `(jobIdx, machineIdx, startTime)`. -/
structure Placement where
  jobIdx : Nat
  mach : Nat
  start : Nat

/-- A schedule `sched : List Placement` is feasible for `inst` iff:
    1. every placement refers to a valid job and valid machine, and runs non-preemptively
       within `[r_j, d_j)` (with integer start times, lossless for integer `p_j, r_j, d_j`),
    2. no job is scheduled more than once, and
    3. no two jobs scheduled on the same machine overlap in time. -/
def isFeasibleSchedule (inst : ThroughputInstance) (sched : List Placement) : Prop :=
  (∀ pl, pl ∈ sched ->
    ∃ hj : pl.jobIdx < inst.jobs.length,
      pl.mach < inst.m ∧
      (inst.jobs[pl.jobIdx]'hj).r ≤ pl.start ∧
      pl.start + (inst.jobs[pl.jobIdx]'hj).p ≤ (inst.jobs[pl.jobIdx]'hj).d) ∧
  (sched.map Placement.jobIdx).Nodup ∧
  (∀ (a b : Nat) (ha : a < sched.length) (hb : b < sched.length),
    a ≠ b ->
    (sched[a]'ha).mach = (sched[b]'hb).mach ->
    ∀ (hja : (sched[a]'ha).jobIdx < inst.jobs.length)
      (hjb : (sched[b]'hb).jobIdx < inst.jobs.length),
      (sched[a]'ha).start + (inst.jobs[(sched[a]'ha).jobIdx]'hja).p ≤ (sched[b]'hb).start ∨
      (sched[b]'hb).start + (inst.jobs[(sched[b]'hb).jobIdx]'hjb).p ≤ (sched[a]'ha).start)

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

/-- Canonical binary encoding of a throughput maximization instance `(m, jobs)`. -/
def encodeInstance (inst : ThroughputInstance) : List Bool :=
  let flatJobs := inst.jobs.flatMap (fun j => [j.p, j.r, j.d])
  encodeNatList (inst.m :: inst.jobs.length :: flatJobs)

/-- Canonical binary encoding of a schedule `sched`. -/
def encodeSchedule (sched : List Placement) : List Bool :=
  let flatSched := sched.flatMap (fun pl => [pl.jobIdx, pl.mach, pl.start])
  encodeNatList (sched.length :: flatSched)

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

/-- Open Problem CS-F-ALG-0156:
    Unweighted non-preemptive throughput maximization on identical machines has a PTAS:
    for every fixed `eps = 1 / epsDen > 0` (`1 ≤ epsDen`), there exists a deterministic
    polynomial-time Turing machine `M` (running in `c * (x.length + 1) ^ k` steps) that
    outputs a feasible schedule `sched` scheduling at least `OPT / (1 + 1 / epsDen)` jobs,
    i.e., `epsDen * optSched.length ≤ (epsDen + 1) * sched.length` for every feasible
    schedule `optSched`. -/
def OpenProblem : Prop :=
  ∀ epsDen : Nat, 1 ≤ epsDen ->
    ∃ (M : DetTM) (c k : Nat),
      ∀ inst : ThroughputInstance,
        let x := encodeInstance inst
        let budget := c * (x.length + 1) ^ k
        ∃ sched : List Placement,
          isFeasibleSchedule inst sched ∧
          M.outputsIn x (encodeSchedule sched) budget ∧
          ∀ optSched : List Placement,
            isFeasibleSchedule inst optSched ->
            epsDen * optSched.length ≤ (epsDen + 1) * sched.length

end Boundless.Curated.CS_F_ALG_0156
