/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B136db-TC804): does directed
orienteering have a polynomial-time constant-factor approximation?

Question: in Orienteering one is given rewards on the points of a metric, a length bound `B` and a
start (and possibly an end) location, and seeks a route of length at most `B` collecting maximum
reward. Blauth and Mousavi (A Constant-Factor Approximation for Directed Latency, arXiv:2512.15473v2,
June 2026, Sec. 1.1) write of the directed (asymmetric) version: "we do not know of any
constant-factor approximation for this problem and only a logarithmic approximation is known".
Nagarajan and Ravi give `O(log² n / log log n)` in polynomial time; `O(log OPT)` is known in
quasi-polynomial time.

What `Goal` states: there are a constant `α ≥ 1` and a polynomial-time computable function that maps
every instance (asymmetric metric with integer distances, nonnegative integer rewards, budget `B`,
start vertex `s`, all in binary) to a walk starting at `s` of length at most `B` whose collected
reward is at least `1/α` times the best such walk.

Formalisation choices:
* Caveat (variant): `Goal` is the rooted version (fixed start `s`, free end). An `O(1)`-approximation
  for the point-to-point version (fixed start and end) gives one for the rooted version by trying
  every end vertex; the converse is not known. So `Goal` is the weaker of the two forms of the
  question, and a proof of it would not settle the point-to-point version.
* The metric satisfies `d(u, u) = 0` and the triangle inequality, but need not be symmetric. Rewards
  of distinct visited vertices are counted once.
* Polynomial time: FP via the bit-graph characterisation (output length polynomially bounded, and
  the languages {⟨x, i⟩ : i < |f x|} and {⟨x, i⟩ : bit i of f x is 1} decided by a deterministic
  one-tape machine in polynomial time). Numbers are written in binary with a prefix-free length
  header.
-/
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.DirectedOrienteeringConstantApprox

/-- A tape cell; `none` is blank. -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells left of the head (nearest first) and from the head on. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Write `w` under the head and move one cell. -/
def move (t : Tape) (w : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨w :: t.left, t.right.tail⟩ else ⟨t.left.tail, t.left.head?.join :: w :: t.right.tail⟩

/-- Halt (accept or reject) or write, change state and move. -/
inductive Instr (q : Nat) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Deterministic transition table: state and scanned cell. -/
abbrev Table (q : Nat) := Fin (q + 1) → Cell → Instr q

/-- Run with fuel; answers `false` when the fuel runs out. -/
def run {q : Nat} (m : Table q) : Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, s, t =>
    match m s t.right.head?.join with
    | .accept => true
    | .reject => false
    | .step next w d => run m fuel next (move t w d)

/-- Initial tape holding the input, head on its first bit. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Polynomial bound `c (n+1)^k`. -/
def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

/-- Deterministic polynomial time. -/
def P (L : List Bool → Prop) : Prop :=
  ∃ (q : Nat) (m : Table q) (c k : Nat), ∀ x, L x ↔ run m (polyBound c k x.length) 0 (initTape x) = true

/-- `1^|x| 0 x y`. -/
def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y

/-- Unary, prefix-free: `1^k 0`. -/
def encodeNat (k : Nat) : List Bool := List.replicate k true ++ [false]

/-- Little-endian binary, no trailing zero (so `binary 0 = []`). -/
def binary : Nat → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

/-- FP: polynomially bounded output, and length and bit languages in P. -/
def FP (f : List Bool → List Bool) : Prop :=
  (∃ c k, ∀ x, (f x).length ≤ polyBound c k x.length) ∧
  P (fun z => ∃ x i, z = pair x (binary i) ∧ i < (f x).length) ∧
  P (fun z => ∃ x i, z = pair x (binary i) ∧ (f x).getD i false = true)

/-- An instance of the rooted Directed Orienteering problem on a finite asymmetric metric
    space $(V, d)$ with $n \ge 1$ vertices, nonnegative integer vertex rewards, length budget
    $B$, and designated start vertex $s$. -/
structure DirOrientInst where
  n : Nat
  hn : 0 < n
  dist : Fin n → Fin n → Nat
  dist_self : ∀ u : Fin n, dist u u = 0
  dist_tri : ∀ u v w : Fin n, dist u w ≤ dist u v + dist v w
  reward : Fin n → Nat
  budget : Nat
  start : Fin n

/-- Total directed length of a walk represented as a list of vertices. -/
def walkLength {n : Nat} (d : Fin n → Fin n → Nat) : List (Fin n) → Nat
  | [] => 0
  | [_] => 0
  | u :: v :: rest => d u v + walkLength d (v :: rest)

/-- Total reward collected by a walk, counting each distinct visited vertex at most once. -/
def walkReward (inst : DirOrientInst) (p : List (Fin inst.n)) : Nat :=
  ((List.finRange inst.n).filter (fun v => p.contains v)).foldl
    (fun acc v => acc + inst.reward v) 0

/-- A walk is feasible for `inst` iff it starts at `inst.start` and has total length at most
    `inst.budget`. (Notice `[inst.start]` is always feasible with length `0`.) -/
def IsFeasibleWalk (inst : DirOrientInst) (p : List (Fin inst.n)) : Prop :=
  p.head? = some inst.start ∧ walkLength inst.dist p ≤ inst.budget

/-- Prefix-free binary encoding of a natural number: unary bit-length followed by little-endian
    binary digits, using $O(\log(k + 1))$ bits. -/
def encodeBinNat (k : Nat) : List Bool :=
  let b := binary k
  encodeNat b.length ++ b

/-- Prefix-free binary encoding of a list of natural numbers. -/
def encodeNatList (xs : List Nat) : List Bool :=
  encodeBinNat xs.length ++ xs.flatMap encodeBinNat

/-- Prefix-free binary encoding of a `DirOrientInst` with bit-length polynomial in $n$ and
    the binary lengths of the distances, rewards, and budget. -/
def encodeDirOrientInst (inst : DirOrientInst) : List Bool :=
  encodeBinNat inst.n ++
  encodeBinNat inst.start.val ++
  encodeBinNat inst.budget ++
  encodeNatList ((List.finRange inst.n).map inst.reward) ++
  encodeNatList ((List.finRange inst.n).flatMap fun u =>
    (List.finRange inst.n).map fun v => inst.dist u v)

/-- Prefix-free binary encoding of a walk on `Fin n`. -/
def encodeWalk {n : Nat} (p : List (Fin n)) : List Bool :=
  encodeNatList (p.map Fin.val)

/-- Rooted directed orienteering has a polynomial-time `α`-approximation for a constant `α`. -/
def Goal : Prop :=
  ∃ (alpha : Nat) (f : List Bool → List Bool),
    1 ≤ alpha ∧ FP f ∧
    ∀ inst : DirOrientInst,
      ∃ p : List (Fin inst.n),
        f (encodeDirOrientInst inst) = encodeWalk p ∧
        IsFeasibleWalk inst p ∧
        ∀ q : List (Fin inst.n), IsFeasibleWalk inst q →
          walkReward inst q ≤ alpha * walkReward inst p

end Boundless.Problems.Curated.DirectedOrienteeringConstantApprox
