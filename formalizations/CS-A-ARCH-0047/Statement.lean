import Mathlib.Analysis.Real.Sqrt

/- CS-A-ARCH-0047, OP-AS3633. Classical quantized GEMM with explicit
   packed and expanded storage. Bin Huang (@benny108), assisted by Codex. -/
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
noncomputable section

abbrev Pair := ℕ × ℕ
abbrev Job := ℕ × ℕ × ℕ

structure Layer where
  B : ℕ
  groups : ℕ
  N : ℕ
  A : ℕ
  w : ℕ
  M : ℕ
  sparse : Bool
  pos : 0 < B ∧ 0 < groups ∧ 0 < N ∧ 0 < w ∧ w < A ∧ 0 < M

def span (s : Layer) : ℕ := if s.sparse then 4 else 1
def live (s : Layer) : ℕ := if s.sparse then 2 else 1
def K (s : Layer) := s.groups * span s
def packed (s : Layer) := live s * s.w + if s.sparse then 3 else 0
def expanded (s : Layer) := live s * s.A + if s.sparse then 4 else 0
def values (s : Layer) := s.groups * s.N * live s
def macs (s : Layer) := s.B * values s

structure Mask (s : Layer) where
  atGroup : Pair → Finset ℕ
  valid : ∀ g n, g < s.groups → n < s.N →
    atGroup (g,n) ⊆ range (span s) ∧ (atGroup (g,n)).card = live s

-- x is indexed by row and absolute reduction coordinate, weights by group
-- and column, y by row and column. No prescribed tile geometry.
structure Frame where
  x : Finset Pair
  p : Finset Pair
  d : Finset Pair
  y : Finset Pair
  work : Finset Job
  deriving DecidableEq

def empty : Frame := ⟨∅,∅,∅,∅,∅⟩
def jobs (s : Layer) := range s.B ×ˢ range s.groups ×ˢ range s.N
def footprint (s : Layer) (f : Frame) :=
  s.A*(f.x.card + f.y.card) + packed s*f.p.card + expanded s*f.d.card

def ready {s : Layer} (mask : Mask s) (prev f : Frame) : Prop :=
  footprint s f ≤ s.M ∧
  f.x ⊆ range s.B ×ˢ range (K s) ∧
  f.y ⊆ range s.B ×ˢ range s.N ∧
  f.p ⊆ range s.groups ×ˢ range s.N ∧
  f.d ⊆ range s.groups ×ˢ range s.N ∧
  (f.d \ prev.d) ⊆ f.p ∧
  ∀ t ∈ f.work, (t.2.1,t.2.2) ∈ f.d ∧ (t.1,t.2.2) ∈ f.y ∧
    ∀ a ∈ mask.atGroup (t.2.1,t.2.2), (t.1,t.2.1*span s+a) ∈ f.x

-- Pairs of consecutive frames include the cold start.
def edges (l : List Frame) := (empty :: l).zip l

def schedule {s : Layer} (mask : Mask s) (l : List Frame) :=
  (∀ e ∈ edges l, ready mask e.1 e.2) ∧
  l.toFinset.biUnion Frame.work = jobs s ∧
  (l.map (fun f => f.work.card)).sum = (jobs s).card

def runs (get : Frame → Finset Pair) (l : List Frame) :=
  ((edges l).map (fun e => (get e.2 \ get e.1).card)).sum

-- Charge one final write per output and a store and reload per interruption.
def bits (s : Layer) (l : List Frame) :=
  s.A*(runs Frame.x l + (2*runs Frame.y l - s.B*s.N)) + packed s*runs Frame.p l
def decodes (s : Layer) (l : List Frame) := live s*runs Frame.d l
def port (s : Layer) (l : List Frame) :=
  bits s l + s.A*(5*macs s + 4*decodes s l)

structure Rates where
  H : ℝ
  R : ℝ
  F : ℝ
  D : ℝ
  pos : 0 < H ∧ 0 < R ∧ 0 < F ∧ 0 < D

def score (s : Layer) (r : Rates) (l : List Frame) :=
  max (bits s l / r.H) (max (port s l / r.R)
    (max (macs s / r.F) (decodes s l / r.D)))

def room (s : Layer) :=
  max (packed s + expanded s) (expanded s + s.A*(live s+1)) ≤ s.M

def cold (s : Layer) :=
  s.A*s.B*(K s + s.N) + packed s*s.groups*s.N

def law (s : Layer) (p : ℝ) : ℝ :=
  cold s + (s.A : ℝ)*macs s * max (s.A / (s.M : ℝ)) (Real.sqrt (p/s.M))

def predicted (s : Layer) (r : Rates) :=
  let p := max (s.w : ℝ) (min (s.A : ℝ) (r.H/r.D))
  max (law s p / r.H) (max ((s.A : ℝ)*macs s / r.R)
    (max (macs s / r.F) (values s / r.D)))

def Tight : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : Layer) (mask : Mask s),
    (room s ↔ ∃ l, schedule mask l) ∧
    (room s →
      (∀ l, schedule mask l → law s s.w ≤ C*bits s l) ∧
      (∃ l, schedule mask l ∧ (bits s l : ℝ) ≤ C*law s s.w) ∧
      ∀ r : Rates, (∀ l, schedule mask l → predicted s r ≤ C*score s r l) ∧
        ∃ l, schedule mask l ∧ score s r l ≤ C*predicted s r)

-- Break score ties by minimum traffic so redundant transfers cannot
-- manufacture a memory bottleneck. Include ties between resources.
def memory {s : Layer} (mask : Mask s) (r : Rates) :=
  ∃ l, schedule mask l ∧ score s r l = bits s l / r.H ∧
    ∀ l', schedule mask l' → score s r l ≤ score s r l' ∧
      (score s r l = score s r l' → bits s l ≤ bits s l')

def universal (threshold : ℕ → ℕ → ℕ → ℝ → WithTop ℕ) :=
  ∀ (s : Layer) (mask : Mask s) (r : Rates), room s →
    (memory mask r ↔ (s.B : WithTop ℕ) ≤ threshold s.w s.A s.M (r.F/r.H))

-- Count each reduction coordinate once across all columns of a group.
def used {s : Layer} (mask : Mask s) :=
  ∑ g ∈ range s.groups, ((range s.N).biUnion (fun n => mask.atGroup (g,n))).card

def necessary {s : Layer} (mask : Mask s) :=
  s.A*s.B*(used mask + s.N) + packed s*s.groups*s.N

-- Exact boundary when the working set fits, including 2:4 masks.
def resident (s : Layer) :=
  cold s + expanded s*s.groups*s.N ≤ s.M

def Boundary : Prop :=
  (¬ ∃ threshold, universal threshold) ∧
  ∀ (s : Layer) (mask : Mask s) (r : Rates), resident s →
    (memory mask r ↔
      max (((necessary mask : ℝ) + s.A*(5*(macs s : ℝ)+4*values s))/r.R)
        (max (macs s / r.F) (values s / r.D)) ≤ necessary mask / r.H)

def OpenProblem : Prop := Tight ∧ Boundary
end
end Boundless.Curated.CS_A_ARCH_0047
