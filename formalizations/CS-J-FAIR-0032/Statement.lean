import Init

/-! CS-J-FAIR-0032. Group-blind deployment of a finite menu of
autoregressive language models under survey nonresponse.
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

structure Panel (m g q k : Nat) where
  model : Fin m → Decoder
  prob : ∀ i x h, 0 ≤ model i x h ∧ model i x h ≤ 1
  prompt : Fin q → Text
  grade : Fin q → Text → Fin (k+1)
  depth : Nat
  observed : Fin g → Fin q → List (Fin (k+1))
  missing : Fin g → Fin q → Nat
  population : ∀ a j, 0 < (observed a j).length + missing a j
  tolerance : Fin g → Fin q → Rat
  budget : ∀ a j, 0 ≤ tolerance a j ∧ tolerance a j ≤ k

variable {m g q k : Nat}

def response (p : Panel m g q k) (i : Fin m) (j : Fin q) (r : Fin k) :=
  expectation (p.model i) (p.prompt j)
    (fun h => if (p.grade j h).val ≤ r.val then 1 else 0) p.depth []

def output (p : Panel m g q k) (w : Fin m → Rat) (j : Fin q) (r : Fin k) :=
  total fun i => w i * response p i j r

def target (p : Panel m g q k) (a : Fin g) (j : Fin q)
    (u : List (Fin (k+1))) (r : Fin k) : Rat :=
  let ys := p.observed a j ++ u
  ((ys.filter fun y => decide (y.val ≤ r.val)).length : Rat) / ys.length

-- Unit spacing on the ordinal answers. The final CDF coordinate cancels.
def distance (p : Panel m g q k) (w : Fin m → Rat) (a : Fin g)
    (j : Fin q) (u : List (Fin (k+1))) :=
  total fun r =>
    let e := output p w j r - target p a j u r
    max e (-e)

def aligned (p : Panel m g q k) (w : Fin m → Rat) (v : Rat) :=
  law w ∧ ∀ a j u, u.length = p.missing a j →
    distance p w a j u ≤ p.tolerance a j + v

structure Challenge (g q k : Nat) where
  group : Fin g
  question : Fin q
  answer : Fin (k+1)
  positive : Fin k → Bool

-- Each challenge fills every missing answer in its cell identically.
def payoff (p : Panel m g q k) (i : Fin m) (c : Challenge g q k) :=
  let a := c.group
  let j := c.question
  let u := List.replicate (p.missing a j) c.answer
  (total fun r =>
    let e := response p i j r - target p a j u r
    if c.positive r then e else -e) - p.tolerance a j

def certificate (p : Panel m g q k) (v : Rat) (s : Nat) :=
  ∃ (w : Fin s → Rat) (c : Fin s → Challenge g q k), law w ∧
    ∀ i, v ≤ total fun t => w t * payoff p i (c t)

/-- The optimal signed excess has a shared deployment and a matching
certificate of at most m challenges. Both support limits are sharp. -/
def OpenProblem : Prop :=
  (∀ m g q k : Nat, 0 < m → 0 < g → 0 < q → 0 < k →
    ∀ p : Panel m g q k, ∃ (w : Fin m → Rat) (v : Rat),
      aligned p w v ∧ certificate p v m ∧
      (∀ u z, aligned p u z → v ≤ z) ∧
      (∀ s z, certificate p z s → z ≤ v)) ∧
  (∀ m : Nat, 2 ≤ m →
    ∃ p : Panel m 1 m 1,
      p.depth = 1 ∧ (∀ i x h, p.model i x h = 0 ∨ p.model i x h = 1) ∧
      (∀ a j, p.missing a j = 0 ∧ p.tolerance a j = 0) ∧
      (∀ j, ∃ i, ∀ a, response p i j 0 = target p a j [] 0) ∧
      let v : Rat := 1 - 1/(m : Rat)
      (∃ w, aligned p w v) ∧ certificate p v m ∧
      (∀ w z, aligned p w z → v ≤ z ∧ (z = v → ∀ i, w i = 1/(m : Rat))) ∧
      (∀ s, certificate p v s → m ≤ s))

end Boundless.Curated.CS_J_FAIR_0032
