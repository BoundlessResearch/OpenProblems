import Init

/-! CS-H-CI-0099. Exact attribution on a fixed causal evaluation panel.
The three switches control domain knowledge, reasoning chain and training
corpus priors in this order. Each item records correctness. -/
namespace Boundless.Curated.CS_H_CI_0099

structure Game where
  a : Int
  k : Int
  r : Int
  p : Int
  kr : Int
  kp : Int
  rp : Int
  z : Int

def credit6 (g : Game) : Int × Int × Int :=
  (2*(g.k-g.a)+(g.kr-g.r)+(g.kp-g.p)+2*(g.z-g.rp),
   2*(g.r-g.a)+(g.kr-g.k)+(g.rp-g.p)+2*(g.z-g.kp),
   2*(g.p-g.a)+(g.kp-g.k)+(g.rp-g.r)+2*(g.z-g.kr))

def box (l u : Int) (x : Game) : Prop :=
  (l ≤ x.a ∧ x.a ≤ u) ∧ (l ≤ x.k ∧ x.k ≤ u) ∧
  (l ≤ x.r ∧ x.r ≤ u) ∧ (l ≤ x.p ∧ x.p ≤ u) ∧
  (l ≤ x.kr ∧ x.kr ≤ u) ∧ (l ≤ x.kp ∧ x.kp ≤ u) ∧
  (l ≤ x.rp ∧ x.rp ≤ u) ∧ (l ≤ x.z ∧ x.z ≤ u)

def readout (w x : Game) : Int :=
  w.a*x.a + w.k*x.k + w.r*x.r + w.p*x.p +
  w.kr*x.kr + w.kp*x.kp + w.rp*x.rp + w.z*x.z


abbrev Panel := Bool → Bool → Bool → Nat → Bool

def hits (f : Nat → Bool) : Nat → Int
  | 0 => 0
  | n+1 => hits f n + if f n then 1 else 0

def scores (n : Nat) (f : Panel) : Game :=
  ⟨hits (f false false false) n, hits (f true false false) n,
   hits (f false true false) n, hits (f false false true) n,
   hits (f true true false) n, hits (f true false true) n,
   hits (f false true true) n, hits (f true true true) n⟩

/-- Six times the average marginal gains over all six orders.
The first claim describes the full joint identified set given baseline
and full responses. The second characterizes exactly which additional
linear measurements suffice for recovery across all response panels. -/
def OpenProblem : Prop :=
  ∀ n : Nat,
  (∀ lo hi : Nat → Bool, ∀ x y w : Int,
    (∃ f : Panel, f false false false = lo ∧ f true true true = hi ∧
      credit6 (scores n f) = (x,y,w)) ↔
    x+y+w = 6*(hits hi n - hits lo n) ∧ ∃ u v : Int,
      x-w = 3*u ∧ y-w = 3*v ∧
      max 0 (max u v) - min 0 (min u v) ≤ 2*(n : Int)) ∧
  (∀ (I : Type) (design : I → Game),
    (∃ decode : (I → Int) → Int × Int × Int, ∀ f : Panel,
      decode (fun i => readout (design i) (scores n f)) = credit6 (scores n f)) ↔
    ∀ d, box (-(n : Int)) n d → (∀ i, readout (design i) d = 0) →
      credit6 d = (0,0,0))

end Boundless.Curated.CS_H_CI_0099
