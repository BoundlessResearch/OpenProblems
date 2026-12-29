import Init

/-! CS-J-FAIR-0032. Group-blind deployment of a finite menu of
autoregressive language models under survey nonresponse and population shift.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_J_FAIR_0032

abbrev Text := List Bool
abbrev Decoder := Text → Text → Rat

-- Fixed-length binary token generation. Prefix probabilities may depend
-- on the entire prompt and generated history, never on the audit group.
def expectation (d : Decoder) (x : Text) (score : Text → Rat) :
    Nat → Text → Rat
  | 0,h => score h
  | t+1,h =>
    let p := d x h
    (1-p)*expectation d x score t (h ++ [false]) +
      p*expectation d x score t (h ++ [true])

def total {n : Nat} (f : Fin n → Rat) := ((List.finRange n).map f).sum
def law {n : Nat} (w : Fin n → Rat) := (∀ i, 0 ≤ w i) ∧ total w = 1

structure Library (m k : Nat) where
  model : Fin m → Decoder
  prob : ∀ i x h, 0 ≤ model i x h ∧ model i x h ≤ 1
  grade : Text → Text → Fin (k+1)
  depth : Nat

structure Record (k : Nat) where
  prompt : Text
  observed : List (Fin (k+1))
  missing : Nat
  population : 0 < observed.length + missing

variable {m g k q : Nat}

def response (p : Library m k) (i : Fin m) (x : Text) (r : Fin k) :=
  expectation (p.model i) x
    (fun h => if (p.grade x h).val ≤ r.val then 1 else 0) p.depth []

def output (p : Library m k) (w : Fin m → Rat) (x : Text) (r : Fin k) :=
  total fun i => w i * response p i x r

-- Normalized ordinal Wasserstein distance for one completion.
def distance (p : Library m k) (w : Fin m → Rat) (b : Record k)
    (u : List (Fin (k+1))) :=
  let ys := b.observed ++ u
  (total fun r =>
    let t := ((ys.filter fun y => decide (y.val ≤ r.val)).length : Rat) / ys.length
    let e := output p w b.prompt r - t
    max e (-e)) / k

def peak (xs : List Rat) := xs.foldl max 0

def loss (p : Library m k) (w : Fin m → Rat) (b : Record k) :=
  peak ((List.finRange (k+1)).map fun j => distance p w b (List.replicate b.missing j))

-- Only the sampled records and their group labels are seen by the learner.
structure World (g k q : Nat) where
  record : Fin g → Fin q → Record k
  source : Fin g → Fin q → Rat
  future : Fin g → Fin q → Rat
  srcLaw : ∀ a, law (source a)
  dstLaw : ∀ a, law (future a)

def shift (z : World g k q) (δ : Rat) :=
  ∀ a, (total fun i =>
    let e := z.source a i - z.future a i
    max e (-e)) ≤ 2*δ

def risk (p : Library m k) (z : World g k q) (w : Fin m → Rat) :=
  peak ((List.finRange g).map fun a =>
    total fun i => z.future a i * loss p w (z.record a i))

abbrev Data (g k : Nat) := List (Fin g × Record k)
abbrev Router (m : Nat) := {w : Fin m → Rat // law w}
abbrev Learner (m g k : Nat) := Data g k → Router m

def draw (z : World g k q) (f : Data g k → Rat) : List (Fin g) → Data g k → Rat
  | [],s => f s
  | a::as,s => total fun i => z.source a i * draw z f as ((a,z.record a i)::s)

def testRisk (n : Nat) (p : Library m k) (z : World g k q) (A : Learner m g k) :=
  draw z (fun s => risk p z (A s).val)
    ((List.finRange g).flatMap fun a => List.replicate n a) []

-- Squared expected excess, with the square outside the sampling expectation.
def rate (n m g : Nat) (δ : Rat) : Rat :=
  min 1 (δ^2 + ((Nat.log2 m + Nat.log2 g : Nat) : Rat) / n)

-- A genuinely stochastic three-token subclass. The second token depends
-- on the first. A third token can send either outcome to the middle grade.
def rubric (h : Text) : Fin 3 :=
  match h with
  | [a,b,c] => if c then 1 else if a = b then 2 else 0
  | _ => 1

def restricted (p : Library m 2) :=
  p.depth = 3 ∧ (∀ x h, p.grade x h = rubric h) ∧
  (∀ i x h, 1/4 ≤ p.model i x h ∧ p.model i x h ≤ 3/4) ∧
  ∀ i x, p.model i x [true] ≠ p.model i x [false]

/-- Robust completion, distribution-free learning and a matching worst-case
lower bound for group-blind shared routing. -/
def OpenProblem : Prop :=
  (∀ m k : Nat, 0 < m → 0 < k → ∀ (p : Library m k) (w : Router m)
    (b : Record k) (u : List (Fin (k+1))), u.length = b.missing →
    distance p w.val b u ≤ loss p w.val b) ∧
  ∃ c C : Rat, 0 < c ∧ c ≤ C ∧
    ∀ (n m g : Nat) (δ : Rat), 0 < n → 2 ≤ m → 2 ≤ g → 0 ≤ δ → δ ≤ 1 →
      (∀ k : Nat, 0 < k → ∀ p : Library m k, ∃ A : Learner m g k,
        ∀ q : Nat, ∀ z : World g k q, shift z δ → ∀ w : Router m,
          let e := testRisk n p z A - risk p z w.val
          (max e 0)^2 ≤ C * rate n m g δ) ∧
      (∃ p : Library m 2, restricted p ∧ ∀ A : Learner m g 2,
        ∃ q : Nat, ∃ z : World g 2 q, shift z δ ∧
          (∀ a i, (z.record a i).missing = 0) ∧
          ∃ w : Router m,
            let e := testRisk n p z A - risk p z w.val
            0 ≤ e ∧ c * rate n m g δ ≤ e^2) ∧
      -- Isolate the group penalty without prompt shift or menu growth.
      (∃ p : Library 2 2, restricted p ∧ ∀ A : Learner 2 g 2,
        ∃ z : World g 2 2, z.source = z.future ∧
          (∀ a i, (z.record a i).prompt = [] ∧
            (z.record a i).missing = 0 ∧
            (z.record a i).observed = [if i.val = 0 then 0 else 2]) ∧
          ∃ w : Router 2,
            let e := testRisk n p z A - risk p z w.val
            0 ≤ e ∧ c * rate n 2 g 0 ≤ e^2)

end Boundless.Curated.CS_J_FAIR_0032
