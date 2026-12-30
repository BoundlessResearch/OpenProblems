/-!
# TC1222 — Tight Asymptotic Ratio for Adversarial Half-Duplex vs. Classical and Nondeterministic Communication

Primary source:
  Mikhail Dektiarev (2026),
  "Fooling Sets in Half-Duplex Communication with an Adversary: A Linear Separation and an Upper Bound",
  arXiv:2612.14026v1 [cs.CC] (December 2026), Section 5 ("Open Questions"), Open Question 1.

Verbatim quote (`half-duplex-fooling-sets.tex` L406, L416):
  "1. Determine \liminf_{D(f) \to \infty} D_a^{hd}(f)/D(f) and
   \liminf_{N^1(f) \to \infty} D_a^{hd}(f)/N^1(f) over non-constant total Boolean functions f
   (cf. Open Problem 1 of [kuptsov26b])."
  "In particular, it remains open whether either lower bound is tight."
  (where the proven lower bounds are 1/2 ≤ liminf D_a^{hd}(f)/D(f) ≤ 2/log_2 5 and
   1/log_2 3 ≤ liminf D_a^{hd}(f)/N^1(f) ≤ 2/log_2 5).

Formalization notes:
  - Zero-import core Lean 4 `v4.36.0` formalization.
  - Models adversarial half-duplex protocol trees `(T_A, T_B)` (`D_a^{hd}`, Section 1 L57):
    simultaneous leaf arrival and matching output against every adversary bit-pair sequence
    `(u_r, v_r) ∈ {0,1}^2` on silent `(recv, recv)` rounds.
  - Models Yao classical deterministic protocol trees `D(f)` (`YaoTree`) and `1`-nondeterministic
    communication complexity `N^1(f) = ⌈log_2 C^1(f)⌉` (`HasN1Complexity` via `2^n` covers).
  - Formalizes the explicit binary lower-bound tightness question of Section 5 L416
    (`HalfLowerBoundTight ∨ Log3LowerBoundTight`) without real-number log approximations:
    `2 * q * D_a^{hd}(f) ≤ (q + p) * D(f)` for `1/2` and `3^(q * D_a^{hd}(f)) ≤ 2^((q + p) * N^1(f))`
    for `1/log_2 3`.
  - Sanity theorem verifies 1-bit equality `EQ_1` on `Fin 2 × Fin 2` is non-constant and admits
    depth-2 adversarial half-duplex and depth-2 Yao deterministic protocols.
-/

namespace DriveCurated.Batch241.TC1222

/-- Local per-round half-duplex player action. -/
inductive Action where
  | send0 | send1 | recv
  deriving DecidableEq, Repr

/-- Local channel event observed by a player (`s_0, s_1, r_0, r_1`). -/
inductive Event where
  | s0 | s1 | r0 | r1
  deriving DecidableEq, Repr

/-- Rooted 4-ary half-duplex protocol tree for one player over input domain `Dom`. -/
inductive HDTree (Dom : Type) where
  | leaf (out : Bool)
  | node (act : Dom → Action) (child : Event → HDTree Dom)

/-- Worst-case depth of a half-duplex protocol tree. -/
def HDTree.depth {Dom : Type} : HDTree Dom → Nat
  | .leaf _ => 0
  | .node _ ch =>
    1 + max (max (ch .s0).depth (ch .s1).depth) (max (ch .r0).depth (ch .r1).depth)

/-- Two-party half-duplex protocol `(T_A, T_B)` on `Fin m × Fin k`. -/
structure HDProtocol (m k : Nat) where
  tA : HDTree (Fin m)
  tB : HDTree (Fin k)

/-- Worst-case round depth `max(depth T_A, depth T_B)`. -/
def HDProtocol.depth {m k : Nat} (P : HDProtocol m k) : Nat :=
  max P.tA.depth P.tB.depth

/-- Channel resolution for action pair `(a, b)` under malicious silent-round pair `adv = (u, v)`:
collisions spend the round (`(s_a, s_b)`), normal rounds transmit (`(s_a, r_a)` / `(r_b, s_b)`),
and silent rounds `(recv, recv)` deliver independent adversarial bits `(u, v)`. -/
def stepEvent (a b : Action) (adv : Bool × Bool) : Event × Event :=
  match a, b with
  | .send0, .send0 => (.s0, .s0)
  | .send0, .send1 => (.s0, .s1)
  | .send1, .send0 => (.s1, .s0)
  | .send1, .send1 => (.s1, .s1)
  | .send0, .recv => (.s0, .r0)
  | .send1, .recv => (.s1, .r1)
  | .recv, .send0 => (.r0, .s0)
  | .recv, .send1 => (.r1, .s1)
  | .recv, .recv => (if adv.1 then .r1 else .r0, if adv.2 then .r1 else .r0)

/-- Execute `(tA, tB)` on `(x, y)` against adversary sequence `adv` from round `r`.
Returns `some z` iff both tokens reach leaves simultaneously and both output `z`. -/
def evalHD {m k : Nat} (tA : HDTree (Fin m)) (tB : HDTree (Fin k))
    (x : Fin m) (y : Fin k) (adv : Nat → Bool × Bool) (r : Nat) : Option Bool :=
  match tA with
  | .leaf a =>
    match tB with
    | .leaf b => if a == b then some a else none
    | .node _ _ => none
  | .node actA chA =>
    match tB with
    | .leaf _ => none
    | .node actB chB =>
      let ev := stepEvent (actA x) (actB y) (adv r)
      evalHD (chA ev.1) (chB ev.2) x y adv (r + 1)

/-- `P` computes `f` in the malicious-adversary half-duplex model. -/
def ComputesHD {m k : Nat} (P : HDProtocol m k) (f : Fin m → Fin k → Bool) : Prop :=
  ∀ (x : Fin m) (y : Fin k) (adv : Nat → Bool × Bool),
    evalHD P.tA P.tB x y adv 0 = some (f x y)

/-- `d = D_a^{hd}(f)` is the minimum half-duplex depth computing `f`. -/
def HasHDComplexity (m k : Nat) (f : Fin m → Fin k → Bool) (d : Nat) : Prop :=
  (∃ P : HDProtocol m k, ComputesHD P f ∧ P.depth ≤ d) ∧
  (∀ P : HDProtocol m k, ComputesHD P f → d ≤ P.depth)

/-- Classical Yao two-party communication protocol tree. -/
inductive YaoTree (m k : Nat) where
  | leaf (out : Bool)
  | alice (send : Fin m → Bool) (zero one : YaoTree m k)
  | bob (send : Fin k → Bool) (zero one : YaoTree m k)

/-- Worst-case communication depth of a Yao protocol tree. -/
def YaoTree.depth {m k : Nat} : YaoTree m k → Nat
  | .leaf _ => 0
  | .alice _ z o => 1 + max z.depth o.depth
  | .bob _ z o => 1 + max z.depth o.depth

/-- Evaluation of classical protocol tree `t` on input `(x, y)`. -/
def evalYao {m k : Nat} (t : YaoTree m k) (x : Fin m) (y : Fin k) : Bool :=
  match t with
  | .leaf b => b
  | .alice s z o => if s x then evalYao o x y else evalYao z x y
  | .bob s z o => if s y then evalYao o x y else evalYao z x y

/-- Classical protocol `T` computes `f`. -/
def ComputesYao {m k : Nat} (T : YaoTree m k) (f : Fin m → Fin k → Bool) : Prop :=
  ∀ (x : Fin m) (y : Fin k), evalYao T x y = f x y

/-- `d = D(f)` is the classical deterministic communication complexity of `f`. -/
def HasDetComplexity (m k : Nat) (f : Fin m → Fin k → Bool) (d : Nat) : Prop :=
  (∃ T : YaoTree m k, ComputesYao T f ∧ T.depth ≤ d) ∧
  (∀ T : YaoTree m k, ComputesYao T f → d ≤ T.depth)

/-- `f^{-1}(1)` is covered by at most `cap` `1`-monochromatic rectangles. -/
def HasOneCover (m k : Nat) (f : Fin m → Fin k → Bool) (cap : Nat) : Prop :=
  ∃ (n : Nat) (rectX : Fin n → Fin m → Bool) (rectY : Fin n → Fin k → Bool),
    n ≤ cap ∧
    (∀ (i : Fin n) (x : Fin m) (y : Fin k),
      rectX i x = true → rectY i y = true → f x y = true) ∧
    (∀ (x : Fin m) (y : Fin k),
      f x y = true → ∃ i : Fin n, rectX i x = true ∧ rectY i y = true)

/-- `n = N^1(f) = ⌈log_2 C^1(f)⌉` (`C^1(f) ≤ 2^n` with minimality in `n`). -/
def HasN1Complexity (m k : Nat) (f : Fin m → Fin k → Bool) (n : Nat) : Prop :=
  HasOneCover m k f (2 ^ n) ∧ ∀ n' : Nat, n' < n → ¬ HasOneCover m k f (2 ^ n')

/-- `f : Fin m → Fin k → Bool` is non-constant (also forcing `m ≥ 1` and `k ≥ 1`). -/
def IsNonConst {m k : Nat} (f : Fin m → Fin k → Bool) : Prop :=
  (∃ x y, f x y = true) ∧ (∃ x' y', f x' y' = false)

/-- Lower bound `1/2` is tight for `liminf_{D(f) → ∞} D_a^{hd}(f) / D(f)`. -/
def HalfLowerBoundTight : Prop :=
  ∀ (p q : Nat), 1 ≤ p → 1 ≤ q → ∀ M : Nat,
    ∃ (m k : Nat) (f : Fin m → Fin k → Bool) (dhd dd : Nat),
      IsNonConst f ∧
      HasHDComplexity m k f dhd ∧
      HasDetComplexity m k f dd ∧
      M ≤ dd ∧
      2 * q * dhd ≤ (q + p) * dd

/-- Lower bound `1 / log_2 3` is tight for `liminf_{N^1(f) → ∞} D_a^{hd}(f) / N^1(f)`,
expressed without real logarithms via `3^(q * dhd) ≤ 2^((q + p) * n1)`. -/
def Log3LowerBoundTight : Prop :=
  ∀ (p q : Nat), 1 ≤ p → 1 ≤ q → ∀ M : Nat,
    ∃ (m k : Nat) (f : Fin m → Fin k → Bool) (dhd n1 : Nat),
      IsNonConst f ∧
      HasHDComplexity m k f dhd ∧
      HasN1Complexity m k f n1 ∧
      M ≤ n1 ∧
      3 ^ (q * dhd) ≤ 2 ^ ((q + p) * n1)

/--
**TC1222 (Dektiarev, `arXiv:2612.14026v1`, Section 5, Open Question 1):**
Is either lower bound (`1/2` for `liminf D_a^{hd}(f)/D(f)` or `1/log_2 3` for
`liminf D_a^{hd}(f)/N^1(f)`) tight over non-constant total Boolean functions?
-/
def HalfDuplexLiminfTightness : Prop :=
  HalfLowerBoundTight ∨ Log3LowerBoundTight

private def eq1 (x y : Fin 2) : Bool := x.val == y.val

private def eq1HD : HDProtocol 2 2 where
  tA :=
    .node (fun x => if x.val == 1 then .send1 else .send0) fun e =>
      match e with
      | .s0 => .node (fun _ => .recv) fun e2 =>
          match e2 with
          | .r0 => .leaf true
          | _ => .leaf false
      | .s1 => .node (fun _ => .recv) fun e2 =>
          match e2 with
          | .r1 => .leaf true
          | _ => .leaf false
      | _ => .leaf false
  tB :=
    .node (fun _ => .recv) fun e =>
      match e with
      | .r0 => .node (fun y => if y.val == 1 then .send1 else .send0) fun e2 =>
          match e2 with
          | .s0 => .leaf true
          | _ => .leaf false
      | .r1 => .node (fun y => if y.val == 1 then .send1 else .send0) fun e2 =>
          match e2 with
          | .s1 => .leaf true
          | _ => .leaf false
      | _ => .leaf false

private def eq1Yao : YaoTree 2 2 :=
  .alice (fun x => x.val == 1)
    (.bob (fun y => y.val == 1) (.leaf true) (.leaf false))
    (.bob (fun y => y.val == 1) (.leaf false) (.leaf true))

/-- Sanity check: `EQ_1` on `Fin 2 × Fin 2` is non-constant and admits both a depth-2
adversarial half-duplex protocol and a depth-2 Yao classical protocol. -/
theorem tc1222_sanity_witness :
    IsNonConst eq1 ∧
    (ComputesHD eq1HD eq1 ∧ eq1HD.depth ≤ 2) ∧
    (ComputesYao eq1Yao eq1 ∧ eq1Yao.depth ≤ 2) := by
  refine ⟨⟨⟨0, 0, rfl⟩, ⟨0, 1, rfl⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y _
    rcases x with ⟨xv, hx⟩
    rcases y with ⟨yv, hy⟩
    have hx01 : xv = 0 ∨ xv = 1 := by omega
    have hy01 : yv = 0 ∨ yv = 1 := by omega
    rcases hx01 with rfl | rfl <;> rcases hy01 with rfl | rfl <;> rfl
  · change 2 ≤ 2
    omega
  · intro x y
    rcases x with ⟨xv, hx⟩
    rcases y with ⟨yv, hy⟩
    have hx01 : xv = 0 ∨ xv = 1 := by omega
    have hy01 : yv = 0 ∨ yv = 1 := by omega
    rcases hx01 with rfl | rfl <;> rcases hy01 with rfl | rfl <;> rfl
  · change 2 ≤ 2
    omega

end DriveCurated.Batch241.TC1222
