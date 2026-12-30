import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SE955: Decidability of the Value-Threshold Problem for Generalized-Reachability Stochastic Games

Primary source:
  Pranav Ashok, Krishnendu Chatterjee, Jan Křetínský, Maximilian Weininger, and Tobias Winkler,
  "Approximating Values of Generalized-Reachability Stochastic Games",
  LICS 2020 (arXiv:1908.05106v2 [cs.GT], April 27, 2020), Abstract, Section 1, and Section 2.
  URL: https://arxiv.org/abs/1908.05106

Verbatim open quote (Abstract & Section 1):
  "Despite a plethora of recent results on the analysis of systems with multiple objectives, the
  decidability of this basic problem remains open."
  "The main open question for generalized-reachability SG is decidability."

Formalization notes:
  - Standalone deterministic one-tape Turing machine (`TM`, `run`, `DecidableLang`) decides
    binary strings over `{false, true}`.
  - `GenReachSSG` models a turn-based `2½`-player simple stochastic game with explicit vertex
    ownership (`Owner`: `.max`, `.min`, `.prob`), positive outgoing action counts `acts s`,
    targets `edges s a`, rational transition weights `probNum s a / probDen s a` summing to `1`
    at `.prob` vertices, start vertex `start`, and a non-empty list of reachability target sets
    `targets : List (Finset (Fin numStates))`.
  - `MaxStrategy` and `MinStrategy` model **randomized** history-dependent behavioral strategies
    mapping `(h, s)` to probability distributions `Fin (acts s) → ℝ` (nonnegative, summing to `1`).
  - `reachTargetProbFrom` computes the exact `T`-step cylinder reachability probability for a
    target set `U`, `reachAllProb G σ τ T` takes the simultaneous conjunction threshold
    `min_{U ∈ targets} P_T^{σ,τ}(◇ U)`, and `gameValue G = sup_σ inf_τ sup_T reachAllProb G σ τ T`
    is the lower value of the game (`arXiv:1908.05106v2` §2.3–2.5).
  - `encodeGenReachSSGBin G thresh` gives a complete self-delimiting binary encoding of
    `(owner, acts, edges, probNum, probDen, targets, thresh)` proved injective in
    `encodeGenReachSSGBin_injective`.
  - Sanity theorems prove `encodeGenReachSSGBin_injective`, `twoStateGame_val_eq_one` (concrete
    2-state reachability SSG), and `randHelpsGame_det_eq_zero` / `randHelpsGame_val_eq_half`
    (concrete minimal 3-state, 2-target-sink generalized-reachability SSG showing why randomization
    strictly outperforms all deterministic strategies: `0` vs `1 / 2`).
-/

namespace DriveCurated.Batch221.SE955

/-! ### Standalone Deterministic One-Tape Halting Turing Machine (`DecidableLang`) -/

/-- Binary decision language over `List Bool`. -/
abbrev Language := List Bool → Prop

/-- Single-tape cell alphabet. -/
inductive Cell where
  | blank
  | bit (b : Bool)
  deriving DecidableEq

/-- Two-way infinite tape represented by cells left of head, head cell, and cells right of head. -/
structure Tape where
  left : List Cell
  head : Cell
  right : List Cell

/-- Head movement direction. -/
inductive Dir where
  | stay
  | left
  | right
  deriving DecidableEq

/-- Move tape head by one step after writing the current cell. -/
def move (d : Dir) (t : Tape) : Tape :=
  match d with
  | .stay => t
  | .left =>
      match t.left with
      | [] => { left := [], head := .blank, right := t.head :: t.right }
      | c :: cs => { left := cs, head := c, right := t.head :: t.right }
  | .right =>
      match t.right with
      | [] => { left := t.head :: t.left, head := .blank, right := [] }
      | c :: cs => { left := t.head :: t.left, head := c, right := cs }

/-- Transition instruction for a deterministic `k`-state Turing machine. -/
structure Instruction (k : ℕ) where
  nextState : Fin k
  write : Cell
  dir : Dir

/-- Transition table indexed by state and scanned tape symbol. -/
abbrev Table (k : ℕ) := Fin k → Cell → Instruction k

/-- Deterministic one-tape Turing machine with distinct accept and reject halting states. -/
structure TM where
  numStates : ℕ
  start : Fin numStates
  accept : Fin numStates
  reject : Fin numStates
  accept_ne_reject : accept ≠ reject
  step : Table numStates

/-- Execute `M` for at most `steps` steps, returning `some true` on accept, `some false` on
reject, and `none` on step-budget exhaustion. -/
def run (M : TM) : ℕ → Fin M.numStates → Tape → Option Bool
  | 0, _, _ => none
  | steps + 1, s, t =>
      if s = M.accept then some true
      else if s = M.reject then some false
      else
        let ins := M.step s t.head
        run M steps ins.nextState (move ins.dir { t with head := ins.write })

/-- Initial tape holding input `x : List Bool` starting at the first bit (or blank if empty). -/
def initTape (x : List Bool) : Tape :=
  match x with
  | [] => { left := [], head := .blank, right := [] }
  | b :: bs => { left := [], head := .bit b, right := bs.map .bit }

/-- A binary language `L` is decidable (`DecidableLang L`) iff some deterministic one-tape Turing
machine `M` halts on every input `x` and accepts iff `L x`. -/
def DecidableLang (L : Language) : Prop :=
  ∃ M : TM, ∀ x : List Bool,
    ∃ (steps : ℕ) (b : Bool),
      run M steps M.start (initTape x) = some b ∧ (b = true ↔ L x)

/-! ### Self-Delimiting Binary Encoding Combinators -/

/-- A binary encoding `enc` is prefix-injective if `enc a ++ r₁ = enc b ++ r₂` forces `a = b` and
`r₁ = r₂`. -/
def PrefixInj {α : Type*} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

/-- Self-delimiting binary encoding of a natural number (`0 ↦ [true]`, `n + 1 ↦ [false, lsb] ++ enc((n+1)/2)`). -/
def encodeNatPF : ℕ → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

/-- Prefix decoder inverse to `encodeNatPF`. -/
def decodeNatPF : List Bool → Option (ℕ × List Bool)
  | true :: rest => some (0, rest)
  | false :: b :: rest =>
      match decodeNatPF rest with
      | some (q, tail) => some (2 * q + (if b then 1 else 0), tail)
      | none => none
  | _ => none

theorem decodeNatPF_encodeNatPF (k : ℕ) (rest : List Bool) :
    decodeNatPF (encodeNatPF k ++ rest) = some (k, rest) := by
  refine Nat.strong_induction_on k fun k ih => ?_
  cases k with
  | zero =>
      simp [encodeNatPF, decodeNatPF]
  | succ n =>
      have ihm := ih ((n + 1) / 2) (by omega)
      have heq : encodeNatPF (n + 1) ++ rest =
          false :: ((n + 1) % 2 == 1) :: (encodeNatPF ((n + 1) / 2) ++ rest) := by
        rw [encodeNatPF]
        rfl
      rw [heq, decodeNatPF, ihm]
      dsimp only
      by_cases hmod : (n + 1) % 2 = 1
      · simp [hmod]
        omega
      · have hmod0 : (n + 1) % 2 = 0 := by omega
        simp [hmod0]
        omega

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r₁ r₂ h
  have ha := congrArg decodeNatPF h
  rw [decodeNatPF_encodeNatPF a r₁, decodeNatPF_encodeNatPF b r₂] at ha
  simp only [Option.some.injEq, Prod.mk.injEq] at ha
  exact ha

/-- Prefix-free binary encoding of an integer `ℤ`. -/
def encodeIntPF : ℤ → List Bool
  | Int.ofNat n => false :: encodeNatPF n
  | Int.negSucc n => true :: encodeNatPF n

theorem prefixInj_encodeIntPF : PrefixInj encodeIntPF := by
  intro a b r₁ r₂ heq
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          simp only [encodeIntPF, List.cons_append, List.cons.injEq, true_and] at heq
          have h := prefixInj_encodeNatPF m n r₁ r₂ heq
          exact ⟨congrArg Int.ofNat h.1, h.2⟩
      | negSucc n =>
          simp [encodeIntPF] at heq
  | negSucc m =>
      cases b with
      | ofNat n =>
          simp [encodeIntPF] at heq
      | negSucc n =>
          simp only [encodeIntPF, List.cons_append, List.cons.injEq, true_and] at heq
          have h := prefixInj_encodeNatPF m n r₁ r₂ heq
          exact ⟨congrArg Int.negSucc h.1, h.2⟩

/-- Prefix-free binary encoding of a reduced rational `q : ℚ` as `(q.num, q.den)`. -/
def encodeRatPF (q : ℚ) : List Bool :=
  encodeIntPF q.num ++ encodeNatPF q.den

theorem prefixInj_encodeRatPF : PrefixInj encodeRatPF := by
  intro a b r₁ r₂ heq
  dsimp only [encodeRatPF] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  have hnum := prefixInj_encodeIntPF a.num b.num _ _ heq
  have hden := prefixInj_encodeNatPF a.den b.den r₁ r₂ hnum.2
  exact ⟨Rat.ext hnum.1 hden.1, hden.2⟩

/-- Prefix-free encoding of a Boolean value (`1` bit). -/
def encodeBoolPF (b : Bool) : List Bool := [b]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r₁ r₂ heq
  cases a <;> cases b <;> simp [encodeBoolPF] at heq
  · exact ⟨rfl, heq⟩
  · exact ⟨rfl, heq⟩

/-- Prefix-free encoding of a list using `false` for `[]` and `true` for `::`. -/
def encodeListPF {α : Type*} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (enc x ++ encodeListPF enc xs)

theorem prefixInj_encodeListPF {α : Type*} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeListPF enc) := by
  intro xs
  induction xs with
  | nil =>
      intro ys r₁ r₂ heq
      cases ys with
      | nil =>
          simp only [encodeListPF, List.cons_append, List.nil_append, List.cons.injEq,
            true_and] at heq
          exact ⟨rfl, heq⟩
      | cons y ys =>
          simp [encodeListPF] at heq
  | cons x xs ih =>
      intro ys r₁ r₂ heq
      cases ys with
      | nil =>
          simp [encodeListPF] at heq
      | cons y ys =>
          simp only [encodeListPF, List.cons_append, List.cons.injEq, true_and] at heq
          rw [List.append_assoc, List.append_assoc] at heq
          have hxy := h x y _ _ heq
          have hxs := ih ys r₁ r₂ hxy.2
          exact ⟨congrArg₂ List.cons hxy.1 hxs.1, hxs.2⟩

/-- Prefix-free encoding of a fixed-length vector `Fin n → α`. -/
def encodeVecPF {α : Type*} (enc : α → List Bool) : (n : ℕ) → (Fin n → α) → List Bool
  | 0, _ => []
  | n + 1, f => enc (f ⟨0, Nat.zero_lt_succ n⟩) ++
      encodeVecPF enc n (fun i => f i.succ)

theorem prefixInj_encodeVecPF {α : Type*} {enc : α → List Bool} (h : PrefixInj enc) :
    ∀ n : ℕ, PrefixInj (encodeVecPF enc n)
  | 0, f, g, r₁, r₂, heq => by
      simp only [encodeVecPF, List.nil_append] at heq
      exact ⟨funext fun i => i.elim0, heq⟩
  | n + 1, f, g, r₁, r₂, heq => by
      dsimp only [encodeVecPF] at heq
      rw [List.append_assoc, List.append_assoc] at heq
      have h0 := h (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩) _ _ heq
      have htail := prefixInj_encodeVecPF h n (fun i => f i.succ) (fun i => g i.succ) r₁ r₂ h0.2
      refine ⟨funext fun i => ?_, htail.2⟩
      rcases i with ⟨_ | k, hk⟩
      · exact h0.1
      · exact congrFun htail.1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Prefix-free encoding of a dependent family `∀ i : Fin n, β i`. -/
def encodePiFin : ∀ {n : ℕ} {β : Fin n → Type*},
    (∀ i : Fin n, β i → List Bool) → (∀ i : Fin n, β i) → List Bool
  | 0, _, _, _ => []
  | n + 1, β, enc, f =>
      enc ⟨0, Nat.zero_lt_succ n⟩ (f ⟨0, Nat.zero_lt_succ n⟩) ++
        encodePiFin (n := n) (β := fun i => β i.succ)
          (fun i => enc i.succ) (fun i => f i.succ)

theorem prefixInj_encodePiFin :
    ∀ {n : ℕ} {β : Fin n → Type*} {enc : ∀ i : Fin n, β i → List Bool},
      (∀ i : Fin n, PrefixInj (enc i)) → PrefixInj (encodePiFin enc)
  | 0, _, _, _, f, g, r₁, r₂, heq => by
      simp only [encodePiFin, List.nil_append] at heq
      exact ⟨funext fun i => i.elim0, heq⟩
  | n + 1, β, enc, h, f, g, r₁, r₂, heq => by
      dsimp only [encodePiFin] at heq
      rw [List.append_assoc, List.append_assoc] at heq
      have h0 := h ⟨0, Nat.zero_lt_succ n⟩
        (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩) _ _ heq
      have htail := prefixInj_encodePiFin (n := n) (β := fun i => β i.succ)
        (enc := fun i => enc i.succ) (fun i => h i.succ)
        (fun i => f i.succ) (fun i => g i.succ) r₁ r₂ h0.2
      refine ⟨funext fun i => ?_, htail.2⟩
      rcases i with ⟨_ | k, hk⟩
      · exact h0.1
      · exact congrFun htail.1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-! ### Generalized-Reachability Simple Stochastic Games (`arXiv:1908.05106v2` §2) -/

/-- Ownership of a game vertex: `max` (Maximizer / Player 1), `min` (Minimizer / Player 2), or
`prob` (stochastic nature vertex). -/
inductive Owner where
  | max
  | min
  | prob
  deriving DecidableEq

/-- A finite rational turn-based `2½`-player generalized-reachability stochastic game (`SSG`).
Every vertex `s` has `acts s ≥ 1` outgoing transitions `edges s a` with rational weights
`probNum s a / probDen s a` summing to `1` at `.prob` vertices, plus a non-empty list `targets`
of target vertex sets. -/
structure GenReachSSG where
  numStates : ℕ
  numStates_pos : 0 < numStates
  start : Fin numStates
  owner : Fin numStates → Owner
  acts : Fin numStates → ℕ
  acts_pos : ∀ s : Fin numStates, 0 < acts s
  edges : ∀ s : Fin numStates, Fin (acts s) → Fin numStates
  probNum : ∀ s : Fin numStates, Fin (acts s) → ℕ
  probDen : ∀ s : Fin numStates, Fin (acts s) → ℕ
  probDen_pos : ∀ s : Fin numStates, ∀ a : Fin (acts s), 0 < probDen s a
  prob_sum_one : ∀ s : Fin numStates, owner s = .prob →
    ∑ a : Fin (acts s), (probNum s a : ℝ) / (probDen s a : ℝ) = 1
  targets : List (Finset (Fin numStates))
  targets_nonempty : targets ≠ []

/-- Prefix-free encoding of vertex ownership. -/
def encodeOwnerPF : Owner → List Bool
  | .max => [false, false]
  | .min => [false, true]
  | .prob => [true]

theorem prefixInj_encodeOwnerPF : PrefixInj encodeOwnerPF := by
  intro a b r₁ r₂ heq
  cases a <;> cases b <;> simp [encodeOwnerPF] at heq
  · exact ⟨rfl, heq⟩
  · exact ⟨rfl, heq⟩
  · exact ⟨rfl, heq⟩

/-- Prefix-free encoding of a `Finset (Fin n)` via its length-`n` Boolean indicator vector. -/
def encodeFinsetPF (n : ℕ) (U : Finset (Fin n)) : List Bool :=
  encodeVecPF encodeBoolPF n (fun s => decide (s ∈ U))

theorem prefixInj_encodeFinsetPF (n : ℕ) : PrefixInj (encodeFinsetPF n) := by
  intro U₁ U₂ r₁ r₂ heq
  have h := prefixInj_encodeVecPF prefixInj_encodeBoolPF n
    (fun s => decide (s ∈ U₁)) (fun s => decide (s ∈ U₂)) r₁ r₂ heq
  refine ⟨?_, h.2⟩
  ext s
  have hs := congrFun h.1 s
  by_cases h1 : s ∈ U₁ <;> by_cases h2 : s ∈ U₂ <;> simp [h1, h2] at hs ⊢

private theorem prefixInj_encodeFinVal {n : ℕ} :
    PrefixInj (fun v : Fin n => encodeNatPF v.val) := by
  intro a b r₁ r₂ h
  have hn := prefixInj_encodeNatPF a.val b.val r₁ r₂ h
  exact ⟨Fin.ext hn.1, hn.2⟩

/-- Complete self-delimiting binary encoding of `(G, thresh)` including `numStates`, `start`,
`owner`, `acts`, `edges`, `probNum`, `probDen`, `targets`, and `thresh`. -/
def encodeGenReachSSGBin (G : GenReachSSG) (thresh : ℚ) : List Bool :=
  encodeNatPF G.numStates ++
  (encodeNatPF G.start.val ++
  (encodeVecPF encodeOwnerPF G.numStates G.owner ++
  (encodeVecPF encodeNatPF G.numStates G.acts ++
  (encodePiFin (fun s => encodeVecPF (fun v : Fin G.numStates => encodeNatPF v.val) (G.acts s))
      G.edges ++
  (encodePiFin (fun s => encodeVecPF encodeNatPF (G.acts s)) G.probNum ++
  (encodePiFin (fun s => encodeVecPF encodeNatPF (G.acts s)) G.probDen ++
  (encodeListPF (encodeFinsetPF G.numStates) G.targets ++
  encodeRatPF thresh)))))))

theorem prefixInj_encodeGenReachSSGBin :
    PrefixInj (fun p : GenReachSSG × ℚ => encodeGenReachSSGBin p.1 p.2) := by
  rintro ⟨⟨n₁, hn₁, st₁, own₁, act₁, hact₁, edg₁, pN₁, pD₁, hpD₁, hsum₁, tgt₁, htgt₁⟩, th₁⟩
         ⟨⟨n₂, hn₂, st₂, own₂, act₂, hact₂, edg₂, pN₂, pD₂, hpD₂, hsum₂, tgt₂, htgt₂⟩, th₂⟩
         r₁ r₂ heq
  dsimp only [encodeGenReachSSGBin] at heq
  simp only [List.append_assoc] at heq
  have hn := prefixInj_encodeNatPF n₁ n₂ _ _ heq
  rcases hn with ⟨rfl, heq1⟩
  have hstVal := prefixInj_encodeNatPF st₁.val st₂.val _ _ heq1
  have hst : st₁ = st₂ := Fin.ext hstVal.1
  rcases hst with rfl
  have hown := prefixInj_encodeVecPF prefixInj_encodeOwnerPF n₁ own₁ own₂ _ _ hstVal.2
  rcases hown with ⟨rfl, heq2⟩
  have hact := prefixInj_encodeVecPF prefixInj_encodeNatPF n₁ act₁ act₂ _ _ heq2
  rcases hact with ⟨rfl, heq3⟩
  have hedg := prefixInj_encodePiFin
    (fun s => prefixInj_encodeVecPF prefixInj_encodeFinVal (act₁ s))
    edg₁ edg₂ _ _ heq3
  rcases hedg with ⟨rfl, heq4⟩
  have hpN := prefixInj_encodePiFin
    (fun s => prefixInj_encodeVecPF prefixInj_encodeNatPF (act₁ s))
    pN₁ pN₂ _ _ heq4
  rcases hpN with ⟨rfl, heq5⟩
  have hpD := prefixInj_encodePiFin
    (fun s => prefixInj_encodeVecPF prefixInj_encodeNatPF (act₁ s))
    pD₁ pD₂ _ _ heq5
  rcases hpD with ⟨rfl, heq6⟩
  have htgt := prefixInj_encodeListPF (prefixInj_encodeFinsetPF n₁) tgt₁ tgt₂ _ _ heq6
  rcases htgt with ⟨rfl, heq7⟩
  have hth := prefixInj_encodeRatPF th₁ th₂ r₁ r₂ heq7
  rcases hth with ⟨rfl, hr⟩
  exact ⟨rfl, hr⟩

/-- `encodeGenReachSSGBin` is injective on pairs `(G, thresh)`. -/
theorem encodeGenReachSSGBin_injective (G₁ G₂ : GenReachSSG) (th₁ th₂ : ℚ)
    (h : encodeGenReachSSGBin G₁ th₁ = encodeGenReachSSGBin G₂ th₂) :
    G₁ = G₂ ∧ th₁ = th₂ := by
  have h' : encodeGenReachSSGBin G₁ th₁ ++ [] = encodeGenReachSSGBin G₂ th₂ ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact h
  have hp := prefixInj_encodeGenReachSSGBin (G₁, th₁) (G₂, th₂) [] [] h'
  simp only [Prod.mk.injEq] at hp
  exact hp.1

/-! ### Randomized Behavioral Strategies, Path Measure, and Lower Game Value -/

/-- History of `(vertex, outgoing edge)` pairs strictly preceding the current vertex. -/
abbrev History (G : GenReachSSG) := List (Σ v : Fin G.numStates, Fin (G.acts v))

/-- Randomized history-dependent behavioral strategy for Maximizer (`owner s = .max`),
assigning a probability distribution `Fin (G.acts s) → ℝ` at every history and vertex. -/
structure MaxStrategy (G : GenReachSSG) where
  choose : History G → ∀ s : Fin G.numStates, Fin (G.acts s) → ℝ
  nonneg : ∀ h s a, 0 ≤ choose h s a
  sum_one : ∀ h s, ∑ a : Fin (G.acts s), choose h s a = 1

/-- Randomized history-dependent behavioral strategy for Minimizer (`owner s = .min`),
assigning a probability distribution `Fin (G.acts s) → ℝ` at every history and vertex. -/
structure MinStrategy (G : GenReachSSG) where
  choose : History G → ∀ s : Fin G.numStates, Fin (G.acts s) → ℝ
  nonneg : ∀ h s a, 0 ≤ choose h s a
  sum_one : ∀ h s, ∑ a : Fin (G.acts s), choose h s a = 1

/-- Single-step transition probability of edge `a` from vertex `s` after history `h` under `(σ, τ)`. -/
noncomputable def stepActionProb (G : GenReachSSG) (σ : MaxStrategy G) (τ : MinStrategy G)
    (h : History G) (s : Fin G.numStates) (a : Fin (G.acts s)) : ℝ :=
  match G.owner s with
  | .max => σ.choose h s a
  | .min => τ.choose h s a
  | .prob => (G.probNum s a : ℝ) / (G.probDen s a : ℝ)

theorem stepActionProb_nonneg (G : GenReachSSG) (σ : MaxStrategy G) (τ : MinStrategy G)
    (h : History G) (s : Fin G.numStates) (a : Fin (G.acts s)) :
    0 ≤ stepActionProb G σ τ h s a := by
  unfold stepActionProb
  cases G.owner s
  · exact σ.nonneg h s a
  · exact τ.nonneg h s a
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem stepActionProb_sum_one (G : GenReachSSG) (σ : MaxStrategy G) (τ : MinStrategy G)
    (h : History G) (s : Fin G.numStates) :
    ∑ a : Fin (G.acts s), stepActionProb G σ τ h s a = 1 := by
  unfold stepActionProb
  cases hs : G.owner s
  · exact σ.sum_one h s
  · exact τ.sum_one h s
  · exact G.prob_sum_one s hs

/-- Exact `T`-step reachability probability of hitting target set `U` within at most `T` steps
from vertex `s` following history `h`. -/
noncomputable def reachTargetProbFrom (G : GenReachSSG) (σ : MaxStrategy G) (τ : MinStrategy G)
    (U : Finset (Fin G.numStates)) :
    ℕ → History G → Fin G.numStates → ℝ
  | 0, _, s => if s ∈ U then 1 else 0
  | T + 1, h, s =>
      if s ∈ U then 1
      else
        ∑ a : Fin (G.acts s),
          stepActionProb G σ τ h s a *
            reachTargetProbFrom G σ τ U T (h ++ [⟨s, a⟩]) (G.edges s a)

theorem reachTargetProbFrom_nonneg (G : GenReachSSG) (σ : MaxStrategy G) (τ : MinStrategy G)
    (U : Finset (Fin G.numStates)) :
    ∀ (T : ℕ) (h : History G) (s : Fin G.numStates),
      0 ≤ reachTargetProbFrom G σ τ U T h s
  | 0, _, s => by
      dsimp only [reachTargetProbFrom]
      split_ifs <;> norm_num
  | T + 1, h, s => by
      dsimp only [reachTargetProbFrom]
      split_ifs
      · norm_num
      · exact Finset.sum_nonneg fun a _ =>
          mul_nonneg (stepActionProb_nonneg G σ τ h s a)
            (reachTargetProbFrom_nonneg G σ τ U T (h ++ [⟨s, a⟩]) (G.edges s a))

theorem reachTargetProbFrom_le_one (G : GenReachSSG) (σ : MaxStrategy G) (τ : MinStrategy G)
    (U : Finset (Fin G.numStates)) :
    ∀ (T : ℕ) (h : History G) (s : Fin G.numStates),
      reachTargetProbFrom G σ τ U T h s ≤ 1
  | 0, _, s => by
      dsimp only [reachTargetProbFrom]
      split_ifs <;> norm_num
  | T + 1, h, s => by
      dsimp only [reachTargetProbFrom]
      split_ifs
      · norm_num
      · calc
          ∑ a : Fin (G.acts s),
              stepActionProb G σ τ h s a *
                reachTargetProbFrom G σ τ U T (h ++ [⟨s, a⟩]) (G.edges s a)
            ≤ ∑ a : Fin (G.acts s), stepActionProb G σ τ h s a * 1 := by
                refine Finset.sum_le_sum fun a _ => ?_
                exact mul_le_mul_of_nonneg_left
                  (reachTargetProbFrom_le_one G σ τ U T (h ++ [⟨s, a⟩]) (G.edges s a))
                  (stepActionProb_nonneg G σ τ h s a)
          _ = 1 := by
                simp only [mul_one]
                exact stepActionProb_sum_one G σ τ h s

/-- Minimum over a list of real numbers (`1` on empty list, unused since `G.targets ≠ []`). -/
noncomputable def minRealList : List ℝ → ℝ
  | [] => 1
  | [x] => x
  | x :: y :: rest => min x (minRealList (y :: rest))

theorem minRealList_nonneg : ∀ xs : List ℝ, (∀ x ∈ xs, 0 ≤ x) → 0 ≤ minRealList xs
  | [], _ => by simp [minRealList]
  | [x], hx => hx x (by simp)
  | x :: y :: rest, hx => by
      simp only [minRealList]
      exact le_min (hx x (by simp))
        (minRealList_nonneg (y :: rest) (fun z hz => hx z (by simp [hz])))

theorem minRealList_le_one : ∀ xs : List ℝ, (∀ x ∈ xs, x ≤ 1) → minRealList xs ≤ 1
  | [], _ => by simp [minRealList]
  | [x], hx => hx x (by simp)
  | x :: y :: rest, hx => by
      simp only [minRealList]
      exact (min_le_left _ _).trans (hx x (by simp))

/-- Exact `T`-step conjunctive reachability probability across all target sets in `G.targets`:
`min_{U ∈ G.targets} P_T^{σ,τ}(◇ U)` starting from `([], G.start)`. -/
noncomputable def reachAllProb (G : GenReachSSG) (σ : MaxStrategy G) (τ : MinStrategy G)
    (T : ℕ) : ℝ :=
  minRealList (G.targets.map (fun U => reachTargetProbFrom G σ τ U T [] G.start))

theorem reachAllProb_nonneg (G : GenReachSSG) (σ : MaxStrategy G) (τ : MinStrategy G) (T : ℕ) :
    0 ≤ reachAllProb G σ τ T := by
  refine minRealList_nonneg _ ?_
  rintro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨U, _, rfl⟩
  exact reachTargetProbFrom_nonneg G σ τ U T [] G.start

theorem reachAllProb_le_one (G : GenReachSSG) (σ : MaxStrategy G) (τ : MinStrategy G) (T : ℕ) :
    reachAllProb G σ τ T ≤ 1 := by
  refine minRealList_le_one _ ?_
  rintro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨U, _, rfl⟩
  exact reachTargetProbFrom_le_one G σ τ U T [] G.start

/-- Canonical deterministic fallback strategy selecting outgoing edge `0` at every vertex. -/
noncomputable def defaultMaxStrat (G : GenReachSSG) : MaxStrategy G where
  choose _ _ a := if a.val = 0 then 1 else 0
  nonneg _ _ _ := by split_ifs <;> norm_num
  sum_one _ s := by
    have hpos : 0 < G.acts s := G.acts_pos s
    have hz : (⟨0, hpos⟩ : Fin (G.acts s)) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, hpos⟩]
    · simp
    · intro a _ ha
      have hne : a.val ≠ 0 := fun hv => ha (Fin.ext hv)
      simp [hne]
    · intro habs
      exact absurd hz habs

/-- Canonical deterministic fallback strategy for Minimizer selecting edge `0`. -/
noncomputable def defaultMinStrat (G : GenReachSSG) : MinStrategy G where
  choose _ _ a := if a.val = 0 then 1 else 0
  nonneg _ _ _ := by split_ifs <;> norm_num
  sum_one _ s := by
    have hpos : 0 < G.acts s := G.acts_pos s
    have hz : (⟨0, hpos⟩ : Fin (G.acts s)) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, hpos⟩]
    · simp
    · intro a _ ha
      have hne : a.val ≠ 0 := fun hv => ha (Fin.ext hv)
      simp [hne]
    · intro habs
      exact absurd hz habs

/-- Worst-case infinite-horizon conjunctive reachability value guaranteed by Maximizer strategy
`σ` against all Minimizer strategies `τ`: `inf_τ sup_T reachAllProb G σ τ T`. -/
noncomputable def stratValue (G : GenReachSSG) (σ : MaxStrategy G) : ℝ :=
  sInf (Set.range (fun τ : MinStrategy G =>
    sSup (Set.range (fun T : ℕ => reachAllProb G σ τ T))))

/-- Lower generalized-reachability game value at `G.start`: `sup_σ inf_τ sup_T reachAllProb G σ τ T`. -/
noncomputable def gameValue (G : GenReachSSG) : ℝ :=
  sSup (Set.range (fun σ : MaxStrategy G => stratValue G σ))

theorem reachAllProb_bddAbove (G : GenReachSSG) (σ : MaxStrategy G) (τ : MinStrategy G) :
    BddAbove (Set.range (fun T : ℕ => reachAllProb G σ τ T)) :=
  ⟨1, by rintro _ ⟨T, rfl⟩; exact reachAllProb_le_one G σ τ T⟩

theorem stratValue_le_one (G : GenReachSSG) (σ : MaxStrategy G) : stratValue G σ ≤ 1 := by
  unfold stratValue
  have hbdd : BddBelow (Set.range (fun τ : MinStrategy G =>
      sSup (Set.range (fun T : ℕ => reachAllProb G σ τ T)))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨τ, rfl⟩
    exact Real.sSup_nonneg (by rintro _ ⟨T, rfl⟩; exact reachAllProb_nonneg G σ τ T)
  have hle : sSup (Set.range (fun T : ℕ => reachAllProb G σ (defaultMinStrat G) T)) ≤ 1 := by
    refine csSup_le ⟨reachAllProb G σ (defaultMinStrat G) 0, 0, rfl⟩ ?_
    rintro _ ⟨T, rfl⟩
    exact reachAllProb_le_one G σ (defaultMinStrat G) T
  exact (csInf_le hbdd ⟨defaultMinStrat G, rfl⟩).trans hle

theorem stratValue_nonneg (G : GenReachSSG) (σ : MaxStrategy G) : 0 ≤ stratValue G σ := by
  unfold stratValue
  refine Real.sInf_nonneg ?_
  rintro _ ⟨τ, rfl⟩
  exact Real.sSup_nonneg (by rintro _ ⟨T, rfl⟩; exact reachAllProb_nonneg G σ τ T)

theorem gameValue_bddAbove (G : GenReachSSG) :
    BddAbove (Set.range (fun σ : MaxStrategy G => stratValue G σ)) :=
  ⟨1, by rintro _ ⟨σ, rfl⟩; exact stratValue_le_one G σ⟩

theorem gameValue_le_one (G : GenReachSSG) : gameValue G ≤ 1 := by
  unfold gameValue
  refine csSup_le ⟨stratValue G (defaultMaxStrat G), defaultMaxStrat G, rfl⟩ ?_
  rintro _ ⟨σ, rfl⟩
  exact stratValue_le_one G σ

/-- Binary decision language for the generalized-reachability SSG value-threshold problem:
`gameValue G ≥ thresh`. -/
def GenReachSSGValueLang : Language :=
  fun inp => ∃ (G : GenReachSSG) (thresh : ℚ),
    inp = encodeGenReachSSGBin G thresh ∧ (thresh : ℝ) ≤ gameValue G

/--
**Open Problem (Ashok, Chatterjee, Křetínský, Weininger, and Winkler, LICS 2020,
`arXiv:1908.05106v2`, Abstract & §1–2):**
Is the generalized-reachability stochastic game value-threshold problem (`gameValue G ≥ thresh`)
decidable by a halting Turing machine?
-/
def DecidableGenReachSSGValue : Prop :=
  DecidableLang GenReachSSGValueLang

/-! ### Sanity Theorems -/

/-- Concrete 2-state SSG (`0`: Max with actions `0 → 0` and `0 → 1`; `1`: Prob sink) with target `{1}`. -/
noncomputable abbrev twoStateGame : GenReachSSG where
  numStates := 2
  numStates_pos := by decide
  start := 0
  owner s := if s.val = 0 then .max else .prob
  acts s := if s.val = 0 then 2 else 1
  acts_pos s := by rcases s with ⟨_ | _ | k, hk⟩ <;> simp
  edges s a := if s.val = 0 then (if a.val = 0 then 0 else 1) else 1
  probNum _ _ := 1
  probDen _ _ := 1
  probDen_pos _ _ := by decide
  prob_sum_one s hs := by
    rcases s with ⟨_ | _ | k, hk⟩
    · simp at hs
    · change ∑ _a : Fin 1, ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1
      simp
    · omega
  targets := [{1}]
  targets_nonempty := by decide

/-- Deterministic strategy on `twoStateGame` taking action `1` (moving directly to `1`). -/
noncomputable def twoStateGo1Strat : MaxStrategy twoStateGame where
  choose _ s a := if s.val = 0 then (if a.val = 1 then 1 else 0) else 1
  nonneg _ s a := by split_ifs <;> norm_num
  sum_one _ s := by
    rcases s with ⟨_ | _ | k, hk⟩
    · change ∑ a : Fin 2, (if a.val = 1 then (1 : ℝ) else 0) = 1
      rw [Fin.sum_univ_two]; norm_num
    · change ∑ _a : Fin 1, (1 : ℝ) = 1
      simp
    · dsimp only [twoStateGame] at hk; omega

/-- Sanity check 1: `twoStateGame` has exact game value `1`. -/
theorem twoStateGame_val_eq_one : gameValue twoStateGame = 1 := by
  have hreach1 : ∀ τ : MinStrategy twoStateGame,
      reachAllProb twoStateGame twoStateGo1Strat τ 1 = 1 := by
    intro τ
    dsimp only [reachAllProb, twoStateGame, List.map, minRealList]
    dsimp only [reachTargetProbFrom]
    have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    simp only [h01, ↓reduceIte]
    change ∑ a : Fin 2, stepActionProb twoStateGame twoStateGo1Strat τ [] 0 a *
        reachTargetProbFrom twoStateGame twoStateGo1Strat τ {1} 0 [⟨0, a⟩]
          (twoStateGame.edges 0 a) = 1
    rw [Fin.sum_univ_two]
    simp [stepActionProb, twoStateGame, twoStateGo1Strat, reachTargetProbFrom, h01]
  have hgeStrat : 1 ≤ stratValue twoStateGame twoStateGo1Strat := by
    unfold stratValue
    refine le_csInf ⟨_, defaultMinStrat twoStateGame, rfl⟩ ?_
    rintro _ ⟨τ, rfl⟩
    have hmem : (1 : ℝ) ∈ Set.range (fun T : ℕ => reachAllProb twoStateGame twoStateGo1Strat τ T) :=
      ⟨1, hreach1 τ⟩
    exact le_csSup (reachAllProb_bddAbove twoStateGame twoStateGo1Strat τ) hmem
  have hge : 1 ≤ gameValue twoStateGame :=
    hgeStrat.trans (le_csSup (gameValue_bddAbove twoStateGame) ⟨twoStateGo1Strat, rfl⟩)
  exact le_antisymm (gameValue_le_one twoStateGame) hge

/-- Minimal 3-state generalized-reachability SSG illustrating why randomization is essential:
Max starts at `0` with 2 actions (`0 → 1` and `0 → 2`), states `1` and `2` are `.prob` self-loops,
and `targets = [{1}, {2}]`. Deterministic strategies get `0`, whereas `(1/2, 1/2)` gets `1/2`. -/
noncomputable abbrev randHelpsGame : GenReachSSG where
  numStates := 3
  numStates_pos := by decide
  start := 0
  owner s := if s.val = 0 then .max else .prob
  acts s := if s.val = 0 then 2 else 1
  acts_pos s := by rcases s with ⟨_ | _ | _ | k, hk⟩ <;> simp
  edges s a := if s.val = 0 then (if a.val = 0 then 1 else 2) else s
  probNum _ _ := 1
  probDen _ _ := 1
  probDen_pos _ _ := by decide
  prob_sum_one s hs := by
    rcases s with ⟨_ | _ | _ | k, hk⟩
    · simp at hs
    · change ∑ _a : Fin 1, ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1
      simp
    · change ∑ _a : Fin 1, ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1
      simp
    · omega
  targets := [{1}, {2}]
  targets_nonempty := by decide

/-- Predicate identifying deterministic (pure) Maximizer strategies assigning only `{0, 1}`. -/
def IsDeterministicMax {G : GenReachSSG} (σ : MaxStrategy G) : Prop :=
  ∀ h s a, σ.choose h s a = 0 ∨ σ.choose h s a = 1

/-- Randomized `50/50` strategy at vertex `0` of `randHelpsGame`. -/
noncomputable def fairMaxStrat : MaxStrategy randHelpsGame where
  choose _ s _ := if s.val = 0 then (1 : ℝ) / 2 else 1
  nonneg _ s _ := by split_ifs <;> norm_num
  sum_one _ s := by
    rcases s with ⟨_ | _ | _ | k, hk⟩
    · change ∑ _a : Fin 2, (1 : ℝ) / 2 = 1
      rw [Fin.sum_univ_two]; norm_num
    · change ∑ _a : Fin 1, (1 : ℝ) = 1
      simp
    · change ∑ _a : Fin 1, (1 : ℝ) = 1
      simp
    · dsimp only [randHelpsGame] at hk; omega

private theorem randHelps_reach_sink_self (σ : MaxStrategy randHelpsGame)
    (τ : MinStrategy randHelpsGame) (u : Fin 3) (T : ℕ) (h : History randHelpsGame) :
    reachTargetProbFrom randHelpsGame σ τ {u} T h u = 1 := by
  cases T <;> simp [reachTargetProbFrom]

private theorem randHelps_reach_other_sink (σ : MaxStrategy randHelpsGame)
    (τ : MinStrategy randHelpsGame) (u v : Fin 3) (huv : v ≠ u) (hv0 : v.val ≠ 0) :
    ∀ (T : ℕ) (h : History randHelpsGame),
      reachTargetProbFrom randHelpsGame σ τ {u} T h v = 0
  | 0, _ => by
      have hnot : v ∉ ({u} : Finset (Fin 3)) := by
        simpa [Finset.mem_singleton] using huv
      simp [reachTargetProbFrom, hnot]
  | T + 1, h => by
      have hnot : v ∉ ({u} : Finset (Fin 3)) := by
        simpa [Finset.mem_singleton] using huv
      dsimp only [reachTargetProbFrom]
      simp only [hnot, ↓reduceIte]
      have hedge : ∀ a : Fin (randHelpsGame.acts v), randHelpsGame.edges v a = v := by
        intro a
        dsimp only [randHelpsGame]
        simp [hv0]
      have hzero : ∀ a : Fin (randHelpsGame.acts v),
          stepActionProb randHelpsGame σ τ h v a *
            reachTargetProbFrom randHelpsGame σ τ {u} T (h ++ [⟨v, a⟩]) (randHelpsGame.edges v a) =
          0 := by
        intro a
        rw [hedge a]
        exact mul_eq_zero_of_right _
          (randHelps_reach_other_sink σ τ u v huv hv0 T (h ++ [⟨v, a⟩]))
      exact Finset.sum_eq_zero fun a _ => hzero a

private theorem randHelps_reachAll_succ (σ : MaxStrategy randHelpsGame)
    (τ : MinStrategy randHelpsGame) (T : ℕ) :
    reachAllProb randHelpsGame σ τ (T + 1) =
      min (σ.choose [] 0 (0 : Fin 2)) (σ.choose [] 0 (1 : Fin 2)) := by
  have h01 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have h02 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h1self := randHelps_reach_sink_self σ τ 1 T
  have h2self := randHelps_reach_sink_self σ τ 2 T
  have h2not1 := randHelps_reach_other_sink σ τ 1 2 (by decide) (by decide) T
  have h1not2 := randHelps_reach_other_sink σ τ 2 1 (by decide) (by decide) T
  have ht1 : reachTargetProbFrom randHelpsGame σ τ {1} (T + 1) [] 0 =
      σ.choose [] 0 (0 : Fin 2) := by
    dsimp only [reachTargetProbFrom]
    simp only [h01, ↓reduceIte]
    change ∑ a : Fin 2, stepActionProb randHelpsGame σ τ [] 0 a *
        reachTargetProbFrom randHelpsGame σ τ {1} T [⟨0, a⟩] (randHelpsGame.edges 0 a) =
      σ.choose [] 0 (0 : Fin 2)
    rw [Fin.sum_univ_two]
    simp [stepActionProb, randHelpsGame, h1self, h2not1]
  have ht2 : reachTargetProbFrom randHelpsGame σ τ {2} (T + 1) [] 0 =
      σ.choose [] 0 (1 : Fin 2) := by
    dsimp only [reachTargetProbFrom]
    simp only [h02, ↓reduceIte]
    change ∑ a : Fin 2, stepActionProb randHelpsGame σ τ [] 0 a *
        reachTargetProbFrom randHelpsGame σ τ {2} T [⟨0, a⟩] (randHelpsGame.edges 0 a) =
      σ.choose [] 0 (1 : Fin 2)
    rw [Fin.sum_univ_two]
    simp [stepActionProb, randHelpsGame, h1not2, h2self]
  dsimp only [reachAllProb, randHelpsGame, List.map, minRealList]
  rw [ht1, ht2]

/-- Sanity check 2: every deterministic strategy on `randHelpsGame` achieves conjunctive
reachability probability `0` at every horizon `T` (hence `stratValue = 0`). -/
theorem randHelpsGame_det_eq_zero (σ : MaxStrategy randHelpsGame) (hdet : IsDeterministicMax σ) :
    (∀ τ T, reachAllProb randHelpsGame σ τ T = 0) ∧ stratValue randHelpsGame σ = 0 := by
  have hall : ∀ τ T, reachAllProb randHelpsGame σ τ T = 0 := by
    intro τ T
    cases T with
    | zero =>
        have h01 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
        have h02 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
        simp [reachAllProb, randHelpsGame, minRealList, reachTargetProbFrom, h01, h02]
    | succ T =>
        rw [randHelps_reachAll_succ σ τ T]
        have hsum : σ.choose [] 0 (0 : Fin 2) + σ.choose [] 0 (1 : Fin 2) = 1 := by
          have hs := σ.sum_one [] 0
          change ∑ a : Fin 2, σ.choose [] 0 a = 1 at hs
          rw [Fin.sum_univ_two] at hs
          exact hs
        rcases hdet [] 0 (0 : Fin 2) with h0 | h0
        · rw [h0]
          exact min_eq_left (σ.nonneg [] 0 (1 : Fin 2))
        · have h1 : σ.choose [] 0 (1 : Fin 2) = 0 := by linarith
          rw [h0, h1]
          norm_num
  refine ⟨hall, ?_⟩
  refine le_antisymm ?_ (stratValue_nonneg randHelpsGame σ)
  unfold stratValue
  have hbdd : BddBelow (Set.range (fun τ : MinStrategy randHelpsGame =>
      sSup (Set.range (fun T : ℕ => reachAllProb randHelpsGame σ τ T)))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨τ, rfl⟩
    exact Real.sSup_nonneg (by rintro _ ⟨T, rfl⟩; exact reachAllProb_nonneg randHelpsGame σ τ T)
  have hsup0 : sSup (Set.range (fun T : ℕ =>
      reachAllProb randHelpsGame σ (defaultMinStrat randHelpsGame) T)) ≤ 0 := by
    refine csSup_le ⟨0, 0, hall (defaultMinStrat randHelpsGame) 0⟩ ?_
    rintro _ ⟨T, rfl⟩
    dsimp only
    rw [hall]
  exact (csInf_le hbdd ⟨defaultMinStrat randHelpsGame, rfl⟩).trans hsup0

/-- Sanity check 3: the randomized `50/50` strategy `fairMaxStrat` strictly outperforms every
deterministic strategy (`1 / 2 > 0`), and `gameValue randHelpsGame = 1 / 2`. -/
theorem randHelpsGame_val_eq_half :
    (∀ τ T, 1 ≤ T → reachAllProb randHelpsGame fairMaxStrat τ T = 1 / 2) ∧
    stratValue randHelpsGame fairMaxStrat = 1 / 2 ∧
    gameValue randHelpsGame = 1 / 2 := by
  have hfair : ∀ τ T, 1 ≤ T → reachAllProb randHelpsGame fairMaxStrat τ T = 1 / 2 := by
    intro τ T hT
    cases T with
    | zero => omega
    | succ T =>
        rw [randHelps_reachAll_succ fairMaxStrat τ T]
        have h0 : fairMaxStrat.choose [] 0 (0 : Fin 2) = 1 / 2 := by simp [fairMaxStrat]
        have h1 : fairMaxStrat.choose [] 0 (1 : Fin 2) = 1 / 2 := by simp [fairMaxStrat]
        rw [h0, h1, min_self]
  have hleAll : ∀ σ τ T, reachAllProb randHelpsGame σ τ T ≤ 1 / 2 := by
    intro σ τ T
    cases T with
    | zero =>
        have h01 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
        have h02 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
        simp [reachAllProb, randHelpsGame, minRealList, reachTargetProbFrom, h01, h02]
    | succ T =>
        rw [randHelps_reachAll_succ σ τ T]
        have hsum : σ.choose [] 0 (0 : Fin 2) + σ.choose [] 0 (1 : Fin 2) = 1 := by
          have hs := σ.sum_one [] 0
          change ∑ a : Fin 2, σ.choose [] 0 a = 1 at hs
          rw [Fin.sum_univ_two] at hs
          exact hs
        linarith [min_le_left (σ.choose [] 0 (0 : Fin 2)) (σ.choose [] 0 (1 : Fin 2)),
          min_le_right (σ.choose [] 0 (0 : Fin 2)) (σ.choose [] 0 (1 : Fin 2))]
  have hstratLe : ∀ σ, stratValue randHelpsGame σ ≤ 1 / 2 := by
    intro σ
    unfold stratValue
    have hbdd : BddBelow (Set.range (fun τ : MinStrategy randHelpsGame =>
        sSup (Set.range (fun T : ℕ => reachAllProb randHelpsGame σ τ T)))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨τ, rfl⟩
      exact Real.sSup_nonneg (by rintro _ ⟨T, rfl⟩; exact reachAllProb_nonneg randHelpsGame σ τ T)
    have hsup : sSup (Set.range (fun T : ℕ =>
        reachAllProb randHelpsGame σ (defaultMinStrat randHelpsGame) T)) ≤ 1 / 2 := by
      refine csSup_le ⟨reachAllProb randHelpsGame σ (defaultMinStrat randHelpsGame) 0, 0, rfl⟩ ?_
      rintro _ ⟨T, rfl⟩
      exact hleAll σ (defaultMinStrat randHelpsGame) T
    exact (csInf_le hbdd ⟨defaultMinStrat randHelpsGame, rfl⟩).trans hsup
  have hfairGe : 1 / 2 ≤ stratValue randHelpsGame fairMaxStrat := by
    unfold stratValue
    refine le_csInf ⟨_, defaultMinStrat randHelpsGame, rfl⟩ ?_
    rintro _ ⟨τ, rfl⟩
    exact le_csSup (reachAllProb_bddAbove randHelpsGame fairMaxStrat τ)
      ⟨1, hfair τ 1 (le_refl 1)⟩
  have hfairEq : stratValue randHelpsGame fairMaxStrat = 1 / 2 :=
    le_antisymm (hstratLe fairMaxStrat) hfairGe
  have hvalGe : 1 / 2 ≤ gameValue randHelpsGame :=
    hfairEq ▸ le_csSup (gameValue_bddAbove randHelpsGame) ⟨fairMaxStrat, rfl⟩
  have hvalLe : gameValue randHelpsGame ≤ 1 / 2 := by
    unfold gameValue
    refine csSup_le ⟨stratValue randHelpsGame fairMaxStrat, fairMaxStrat, rfl⟩ ?_
    rintro _ ⟨σ, rfl⟩
    exact hstratLe σ
  exact ⟨hfair, hfairEq, le_antisymm hvalLe hvalGe⟩

end DriveCurated.Batch221.SE955
