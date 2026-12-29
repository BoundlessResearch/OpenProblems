import Init

/-! CS-H-CI-0107. Prompt order and limited feedback in rooted causal discovery.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_H_CI_0107

inductive Shape where
  | path | star

-- n edges, n+1 possible roots. Index i denotes (i,i+1) on the path
-- and (0,i+1) on the star. True means the higher endpoint is the parent.
def edge {n : Nat} (s : Shape) (root : Fin (n+1)) (i : Fin n) : Bool :=
  match s with
  | .path => decide (i.val < root.val)
  | .star => decide (root.val = i.val+1)

structure Query (n : Nat) where
  link : Fin n
  reversed : Bool

abbrev History (n : Nat) := List (Query n × Bool)

-- Probabilities refer to answers recoded to the canonical edge direction.
-- The channel can react to past calls but cannot see future private coins.
abbrev Channel (n : Nat) := History n → Query n → Rat

variable {n : Nat}

def valid (s : Shape) (root : Fin (n+1)) (γ : Rat) (p : Channel n) :=
  (∀ h x, 0 ≤ p h x ∧ p h x ≤ 1) ∧
  ∀ h i, let sum := p h ⟨i,false⟩ + p h ⟨i,true⟩
         if edge s root i then 1+2*γ ≤ sum else sum ≤ 1-2*γ

-- A batch is committed before any of its answers are revealed.
inductive Plan (n : Nat) where
  | report (root : Fin (n+1))
  | batch (calls : List (Query n)) (next : History n → Plan n)

def legal (paired : Bool) : Plan n → Nat → Nat → Prop
  | .report _,_,_ => True
  | .batch _ _,0,_ => False
  | .batch calls next,r+1,t =>
      calls.length ≤ t ∧ (∀ x ∈ calls, paired = false → x.reversed = false) ∧
      ∀ h, legal paired (next h) r (t-calls.length)

def runBatch (p : Channel n) (f : History n → Rat) :
    List (Query n) → History n → Rat
  | [],h => f h
  | x::xs,h =>
    p h x * runBatch p f xs ((x,true)::h) +
    (1-p h x) * runBatch p f xs ((x,false)::h)

def success (p : Channel n) (root : Fin (n+1)) : Plan n → History n → Rat
  | .report j,_ => if j = root then 1 else 0
  | .batch calls next,h => runBatch p (fun b => success p root (next b) b) calls h

-- A private finite seed chooses an entire contingent strategy.
structure Strategy (n : Nat) where
  seeds : Nat
  weight : Fin seeds → Rat
  nonneg : ∀ i, 0 ≤ weight i
  normalized : ((List.finRange seeds).map weight).sum = 1
  plan : Fin seeds → Plan n

def wins (n : Nat) (s : Shape) (γ : Rat) (paired : Bool) (r t : Nat) :=
  ∃ A : Strategy n, (∀ i, legal paired (A.plan i) r t) ∧
    ∀ (root : Fin (n+1)) (p : Channel n), valid s root γ p →
      (3:Rat)/4 ≤ ((List.finRange A.seeds).map fun i =>
        A.weight i * success p root (A.plan i) []).sum

-- t is the minimum worst-case number of individual calls at this round cap.
def sharp (n : Nat) (s : Shape) (γ c C : Rat) (r scale : Nat) :=
  ∃ t : Nat, wins n s γ true r t ∧ (∀ b, wins n s γ true r b → t ≤ b) ∧
    c * scale ≤ γ^2 * t ∧ γ^2 * t ≤ C * scale

-- One ideal intervention at v reveals all edge directions incident to v.
def touches (s : Shape) (v : Fin (n+1)) (i : Fin n) :=
  v.val = i.val+1 ∨ v.val = (match s with | .star => 0 | .path => i.val)

def separates (s : Shape) (vs : List (Fin (n+1))) :=
  ∀ a b : Fin (n+1), a ≠ b →
    ∃ v ∈ vs, ∃ i : Fin n, touches s v i ∧ edge s a i ≠ edge s b i

def interventionCost (n : Nat) (s : Shape) (t : Nat) :=
  (∃ vs : List (Fin (n+1)), vs.length = t ∧ separates s vs) ∧
  ∀ vs : List (Fin (n+1)), separates s vs → t ≤ vs.length

/-- Minimax query complexity at success 3/4. For unrestricted feedback,
a strategy with t calls needs at most t nonempty batches. -/
def sequential (n : Nat) (s : Shape) (γ c C : Rat) (scale : Nat) :=
  ∃ t, wins n s γ true t t ∧ (∀ b, wins n s γ true b b → t ≤ b) ∧
    c * scale ≤ γ^2 * t ∧ γ^2 * t ≤ C * scale

def OpenProblem : Prop :=
  ∃ c C : Rat, 0 < c ∧ c ≤ C ∧
  ∀ (n : Nat) (γ : Rat), 4 ≤ n → 0 < γ → γ ≤ 1/4 →
    (∀ s r t, ¬ wins n s γ false r t) ∧
    sharp n .path γ c C 1 n ∧
    (∀ d : Nat, d^2 ≤ n → n < (d+1)^2 → sharp n .path γ c C 2 d) ∧
    sequential n .path γ c C (Nat.log2 n) ∧
    sharp n .star γ c C 1 (n * Nat.log2 n) ∧
    sharp n .star γ c C 2 (n * (1 + Nat.log2 (Nat.log2 n))) ∧
    sequential n .star γ c C n ∧
    interventionCost n .path ((n+1)/2) ∧ interventionCost n .star 1

end Boundless.Curated.CS_H_CI_0107
