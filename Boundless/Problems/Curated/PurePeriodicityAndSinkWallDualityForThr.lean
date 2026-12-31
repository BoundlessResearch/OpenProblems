/-!
# FM583: Pure Periodicity and Sink–Wall Duality for Additive Three-Move Subtraction Games

Primary source:
  Anjali Bhagat, Urban Larsson, Hikaru Manabe, and Takahiro Yamashita,
  "Additive sink subtraction",
  arXiv:2601.18715v3 [math.CO] (16 Mar 2026), Abstract, Section 1 (Theorem 3, Corollary 4, Eq. 3),
  and Section 3.
  URL: https://arxiv.org/abs/2601.18715

Follow-up context:
  Urban Larsson and Hikaru Manabe,
  "Additive Subtraction Games",
  arXiv:2603.10414v2 [math.CO] (29 Mar 2026), solving the primitive quadratic regime
  while leaving general additive wall nim-periodicity and sink–wall duality open.
  URL: https://arxiv.org/abs/2603.10414

Verbatim open conjecture (arXiv:2601.18715v3, Section 1, Eq. 3):
  "We conjecture that there is an explicit duality formula for relating the nimbers of additive
  sink subtraction with those of additive wall subtraction, of the form, for all x,
  v_wall([x]_p) = σ(v_sink([-s_2 - x]_p)), (3)
  where σ : 0 → 2, 1 → 1, 2 → 0, 3 → 3."

Formalization notes:
  - Uses arbitrary `m delta : Nat` with `0 < m` and `0 < delta` (representing additive move set
    `S(m, delta) = {m, m + delta, 2 * m + delta}` without spurious coprimality restrictions).
  - Exact closed-form period formula `periodFormula m delta` from Theorem 3 / Corollary 4:
    `3 * m + 2 * delta - d` if `d ≤ m`, else `m * (m + 2 * delta + d) / Nat.gcd m d`, where
    `d = delta % (2 * m)`.
  - Structural fuel recursion (`fuel = x`) models both classical wall subtraction `wallNimber`
    (moves below `0` forbidden, `v_wall(0) = 0`) and sink subtraction `sinkNimber` (`v_sink(y) = 0`
    for all `y ≤ 0`), since every move `s ≥ 1` strictly decreases the heap size.
  - `AdditiveSinkWallDualityConjecture` formalizes pure periodicity of `wallNimber` with period `p`
    together with Eq. (3) sink–wall nimber duality across all `x : Nat`.
  - Sanity theorem `example_duality_check` verifies `periodFormula 2 3 = 22` (`S = {2, 5, 7}`) and
    full-period Eq. (3) duality for `S = {1, 2, 3}` (`m = 1, δ = 1, p = 4`).
-/

namespace DriveCurated.Batch193.FM583

/-- Helper computing the minimal excludant starting from `cur`. -/
def mexAux (xs : List Nat) : Nat → Nat → Nat
  | 0, cur => cur
  | fuel + 1, cur =>
      if xs.contains cur then mexAux xs fuel (cur + 1) else cur

/-- Minimal excludant (least natural number not occurring in `xs`). -/
def mex (xs : List Nat) : Nat :=
  mexAux xs (xs.length + 1) 0

/-- Duality involution `σ` from `arXiv:2601.18715v3`, Eq. (3). -/
def dualSigma : Nat → Nat
  | 0 => 2
  | 1 => 1
  | 2 => 0
  | 3 => 3
  | k => k

/-- Closed-form period `p(m, δ)` from `arXiv:2601.18715v3`, Theorem 3 & Corollary 4. -/
def periodFormula (m delta : Nat) : Nat :=
  let d := delta % (2 * m)
  if d ≤ m then 3 * m + 2 * delta - d
  else m * (m + 2 * delta + d) / Nat.gcd m d

/-- Fuel-bounded structural recursion for wall subtraction `v_wall` (exact whenever `fuel ≥ x`). -/
def wallNimberAux (m delta : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x =>
      if x = 0 then 0
      else
        let s1 := m
        let s2 := m + delta
        let s3 := 2 * m + delta
        let opt1 := if s1 ≤ x then [wallNimberAux m delta fuel (x - s1)] else []
        let opt2 := if s2 ≤ x then [wallNimberAux m delta fuel (x - s2)] else []
        let opt3 := if s3 ≤ x then [wallNimberAux m delta fuel (x - s3)] else []
        mex (opt1 ++ opt2 ++ opt3)

/-- Nim-sequence `v_wall` under classical wall convention (moves below `0` forbidden). -/
def wallNimber (m delta : Nat) (_hm : 0 < m) (_hd : 0 < delta) (x : Nat) : Nat :=
  wallNimberAux m delta x x

/-- Fuel-bounded structural recursion for sink subtraction `v_sink` (exact whenever `fuel ≥ x`). -/
def sinkNimberAux (m delta : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x =>
      if x = 0 then 0
      else
        let s1 := m
        let s2 := m + delta
        let s3 := 2 * m + delta
        let v1 := if s1 < x then sinkNimberAux m delta fuel (x - s1) else 0
        let v2 := if s2 < x then sinkNimberAux m delta fuel (x - s2) else 0
        let v3 := if s3 < x then sinkNimberAux m delta fuel (x - s3) else 0
        mex [v1, v2, v3]

/-- Nim-sequence `v_sink` under sink convention (`v_sink(y) = 0` for all `y ≤ 0`, domain `x ≥ 1`). -/
def sinkNimber (m delta : Nat) (_hm : 0 < m) (_hd : 0 < delta) (x : Nat) : Nat :=
  sinkNimberAux m delta x x

/-- A sequence `f : Nat → Nat` is purely periodic with positive period `p`. -/
def IsPurelyPeriodic (f : Nat → Nat) (p : Nat) : Prop :=
  0 < p ∧ ∀ x : Nat, f (x + p) = f x

/-- FM583 Open Conjecture (`arXiv:2601.18715v3`, §1 & Eq. 3): For all `m, δ ≥ 1`, the additive
    wall subtraction game with moves `{m, m + δ, 2m + δ}` has a purely periodic nim-sequence of
    period `p = periodFormula m δ`, and satisfies sink–wall duality
    `v_wall(x) = σ(v_sink(p - ((m + δ + x) % p)))` for every `x ≥ 0`. -/
def AdditiveSinkWallDualityConjecture : Prop :=
  ∀ (m delta : Nat) (hm : 0 < m) (hd : 0 < delta),
    let p := periodFormula m delta
    IsPurelyPeriodic (wallNimber m delta hm hd) p ∧
    ∀ x : Nat,
      wallNimber m delta hm hd x =
        dualSigma (sinkNimber m delta hm hd (p - (m + delta + x) % p))

/-- Sanity verification for Example 5 (`S = {2, 5, 7}`, `m = 2, δ = 3, p = 22`) and full-period
    Eq. (3) duality on `S = {1, 2, 3}` (`m = 1, δ = 1, p = 4`). -/
theorem example_duality_check :
    periodFormula 2 3 = 22 ∧
    wallNimber 2 3 (by decide) (by decide) 5 = 2 ∧
    periodFormula 1 1 = 4 ∧
    wallNimber 1 1 (by decide) (by decide) 0 =
      dualSigma (sinkNimber 1 1 (by decide) (by decide) (4 - (1 + 1 + 0) % 4)) ∧
    wallNimber 1 1 (by decide) (by decide) 1 =
      dualSigma (sinkNimber 1 1 (by decide) (by decide) (4 - (1 + 1 + 1) % 4)) ∧
    wallNimber 1 1 (by decide) (by decide) 2 =
      dualSigma (sinkNimber 1 1 (by decide) (by decide) (4 - (1 + 1 + 2) % 4)) ∧
    wallNimber 1 1 (by decide) (by decide) 3 =
      dualSigma (sinkNimber 1 1 (by decide) (by decide) (4 - (1 + 1 + 3) % 4)) := by
  decide

end DriveCurated.Batch193.FM583
