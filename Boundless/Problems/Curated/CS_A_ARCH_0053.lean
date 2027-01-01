import Mathlib.Analysis.Real.Sqrt

/- CS-A-ARCH-0053, OP-AR1720. Synchronous sorted waves and maximum reduction.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_A_ARCH_0053
open Finset

structure Batch where
  B : ℕ
  W : ℕ
  L : Fin B → ℕ
  batchPos : 0 < B
  widthPos : 0 < W
  lengthsPos : ∀ i, 0 < L i
  sorted : Antitone L

abbrev Plan (b : Batch) := ∀ i : Fin b.B, Fin (b.L i)

def count {b : Batch} (p : Plan b) (i : Fin b.B) := (p i).val + 1

def ceilQ (a d : ℕ) := (a+d-1)/d

-- At level t count the waves with maximum tile height strictly above t.
def layer (b : Batch) (p : Plan b) (t : ℕ) :=
  ceilQ (∑ i, if t * count p i < b.L i then count p i else 0) b.W

def heightSum (b : Batch) (p : Plan b) :=
  ∑ t ∈ range (∑ i,b.L i), layer b p t

def fan (b : Batch) (p : Plan b) := univ.sup (count p)

structure Hardware where
  launch : ℝ
  stream : ℝ
  slope : ℝ
  positive : 0 < launch ∧ 0 < stream ∧ 0 < slope

noncomputable def cost (b : Batch) (g : ℝ) (h : Hardware) (p : Plan b) : ℝ :=
  h.launch * layer b p 0 + h.stream * heightSum b p +
  if 1 < fan b p then g + h.slope * fan b p else 0

-- Finite control, three binary stacks. Each transition reads and
-- replaces just the top symbol of each stack by a fixed finite word.
abbrev Word := List Bool
abbrev Stacks := Fin 3 → Word
structure Machine where
  states : ℕ
  start : Fin states
  halt : Fin states
  step : Fin states → (Fin 3 → Option Bool) → Fin states × Stacks

def tick (m : Machine) (s : Fin m.states × Stacks) : Fin m.states × Stacks :=
  if s.1 = m.halt then s else
    let t := m.step s.1 (fun i => (s.2 i).head?)
    (t.1, fun i => t.2 i ++ (s.2 i).tail)

def computes (m : Machine) (d : ℕ) (input output : Word) : Prop :=
  let init : Fin m.states × Stacks := (m.start,fun i => if i = 0 then input else [])
  let last := (tick m)^[((input.length + 2)^d)] init
  last.1 = m.halt ∧ last.2 0 = output

def unary (n : ℕ) : Word := List.replicate n true ++ [false]
def binary (n : ℕ) : Word := unary n.bits.length ++ n.bits

structure Instance where
  b : Batch
  a : ℚ
  v : ℚ
  g : ℚ
  d : ℚ
  M : ℚ
  pos : 0 < a ∧ 0 < v ∧ 0 < g ∧ 0 < d ∧ 0 < M

def encode (code : ℕ → Word) (x : Instance) : Word :=
  code x.b.B ++ code x.b.W ++ ((List.ofFn x.b.L).flatMap code) ++
  [x.a,x.v,x.g,x.d,x.M].flatMap (fun r => code r.num.natAbs ++ code r.den)

noncomputable def time (x : Instance) (p : Plan x.b) : ℝ :=
  cost x.b x.g ⟨x.a,x.v,x.d,by
    exact_mod_cast And.intro x.pos.1 (And.intro x.pos.2.1 x.pos.2.2.2.1)⟩ p

def feasible (x : Instance) := ∃ p, time x p ≤ x.M

-- Unary three-partition, with labelled occurrences.
structure Triples where
  m : ℕ
  target : ℕ
  item : Fin (3*m) → ℕ
  many : 0 < m
  size : ∀ i, target < 4*item i ∧ 2*item i < target
  total : ∑ i,item i = m*target

def packs (t : Triples) : Prop :=
  ∃ f : Fin (3*t.m) → Fin t.m, ∀ j, ∑ i, (if f i = j then t.item i else 0) = t.target

def StrongHard : Prop :=
  ∃ (m : Machine) (d : ℕ), ∀ t : Triples, ∃ x : Instance,
    computes m d (unary t.m ++ unary t.target ++ (List.ofFn t.item).flatMap unary)
      (encode unary x) ∧ (packs t ↔ feasible x)

def PseudoPoly : Prop :=
  ∃ (m : Machine) (d : ℕ), ∀ x : Instance, ∃ y : Bool,
    computes m d (encode unary x) [y] ∧ (y = true ↔ feasible x)

-- A constant gap on binary inputs also rules out exact polynomial
-- optimization and approximation schemes under the usual P versus NP assumption.
def Gap : Prop :=
  ∀ ρ : ℚ, 1 ≤ ρ → 8*ρ < 9 →
    ∃ (m : Machine) (d : ℕ), ∀ (n A : ℕ) (a : Fin n → ℕ),
      0 < n → (∀ i, 0 < a i) → (∑ i,a i) = 2*A →
      ∃ x : Instance,
        computes m d (binary n ++ binary A ++ (List.ofFn a).flatMap binary) (encode binary x) ∧
        let yes := ∃ s : Finset (Fin n), (∑ i ∈ s,a i) = A
        (yes → feasible x) ∧ (¬yes → ∀ p, (ρ:ℝ)*x.M < time x p)

-- Each internal node chooses one legal split vector on the target batch.
inductive Policy (b : Batch) : ℕ → Type where
  | output (p : Plan b) : Policy b 0
  | ask {n : ℕ} (p : Plan b) (next : ℝ → Policy b n) : Policy b (n+1)

noncomputable def run {b : Batch} (g : ℝ) (h : Hardware) :
    {n : ℕ} → Policy b n → Plan b
  | _, .output p => p
  | _, .ask p next => run g h (next (cost b g h p))

def works (b : Batch) (g ε : ℝ) (n : ℕ) (S : Set Hardware) : Prop :=
  ∃ f : Policy b n, ∀ h ∈ S, ∀ p : Plan b,
    cost b g h (run g h f) ≤ (1+ε) * cost b g h p

def noSplit (b : Batch) : Plan b := fun i => ⟨0,b.lengthsPos i⟩

def ZeroRatio : Prop :=
  ∀ (b : Batch) (g ε : ℝ), 0 < g → 0 ≤ ε →
    (works b g ε 0 Set.univ ↔
      (heightSum b (noSplit b) : ℝ) ≤ (1+ε) * ceilQ (∑ i,b.L i) b.W)

-- A finite adversary criterion for every tolerance and probe budget.
def ProbeCount : Prop :=
  (∀ (b : Batch) (g ε : ℝ), 0 < g → 0 ≤ ε →
    works b g ε 3 Set.univ ∧
    ∀ n : ℕ, (works b g ε n Set.univ ↔
      ∀ S : Finset Hardware, S.card ≤ (∏ i,b.L i)^(n+1) → works b g ε n (S : Set Hardware))) ∧
  (∀ g ε : ℝ, 0 < g → 0 ≤ ε → 240*ε ≤ 1 →
    ∃ b : Batch, ¬ works b g ε 2 Set.univ)

def OpenProblem : Prop :=
  (StrongHard ∨ PseudoPoly) ∧ Gap ∧ ZeroRatio ∧ ProbeCount

end Boundless.Curated.CS_A_ARCH_0053
