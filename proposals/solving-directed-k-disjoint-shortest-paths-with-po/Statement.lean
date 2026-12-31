/-!
# TC1233 — Solving Directed `k`-Disjoint Shortest Paths with Positive Edge Weights in `n^{O(k)}` Time

Primary source:
  Yang Cao, Haoran Qi, and Hanzhi Wang (2026),
  "Directed k-Disjoint Shortest Paths in Polynomial Time",
  arXiv:2611.34013v1 [cs.DS] (November 2026), Section 11, Question 11.1.
  URL: https://arxiv.org/abs/2611.34013

Verbatim open quote (`11_open_problems.tex` L7):
  "Question 11.1. Can directed k-DSP with positive weights be solved in n^(k^O(1)) time,
   or even in n^(O(k)) time?"
Immediately following sentence (`11_open_problems.tex` L10):
  "By Lemma 6.6 and Part 3 of Theorem 4.1, the first bound would follow from a bound
   polynomial in k on the width of configurations, a question about chains of points alone
   (Section 5)."

Follow-up resolution context:
  - One day after `arXiv:2611.34013v1`, Saeed Amiri (`arXiv:2611.36595v1`, Nov 26, 2026) and
    William Lochet, M. S. Ramanujan, and Saket Saurabh (`arXiv:2611.36548v1`, Nov 26, 2026)
    independently resolved the first part (`n^{k^{O(1)}}`) with `n^{O(k^2)}`-time algorithms
    (and sketched `n^{O(k \log k)}` in `2611.36548` Section 4).
  - As confirmed explicitly in `2611.36595` Section 7 ("The exponent"), whether the exponent
    can be improved to `O(k)` (an `n^{O(k)}`-time algorithm, matching the manifest title and
    the target complexity formalized here) remains open.

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Eliminates Batch 244 `Domain6_TheoryCS.lean` `Common.MachineModel` dependency and the
    uncomputable `EncodesDirectedKDSP` representation oracle via a concrete self-delimiting
    prefix-free binary encoder `encodeDirectedKDSP` (`encodeDirectedKDSP_injective`).
  - Defines deterministic finite-state (`Fin (q + 1)`) single-tape Turing-machine time
    recognition `TimeBoundRecognized` directly.
  - Sanity theorems prove `encodeDirectedKDSP_injective`, a positive 2-pair disjoint shortest
    path witness (`tc1233_sanity_yes`), and a colliding-terminal negative witness
    (`tc1233_sanity_no`).
-/

namespace DriveCurated.Batch244.TC1233

/-! ### Standalone Deterministic Finite-State Turing Machine Model -/

abbrev Language := List Bool → Prop

abbrev Cell := Option Bool

inductive Dir where
  | left | stay | right
  deriving DecidableEq, Repr

structure Tape where
  left : List Cell
  head : Cell
  right : List Cell
  deriving DecidableEq, Repr

def Tape.init : List Bool → Tape
  | [] => { left := [], head := none, right := [] }
  | b :: bs => { left := [], head := some b, right := bs.map some }

def Tape.move (t : Tape) (wr : Cell) : Dir → Tape
  | .stay => { t with head := wr }
  | .left =>
      match t.left with
      | [] => { left := [], head := none, right := wr :: t.right }
      | c :: cs => { left := cs, head := c, right := wr :: t.right }
  | .right =>
      match t.right with
      | [] => { left := wr :: t.left, head := none, right := [] }
      | c :: cs => { left := wr :: t.left, head := c, right := cs }

inductive DetAction (q : Nat) where
  | step (next : Fin (q + 1)) (wr : Cell) (d : Dir)
  | halt (acc : Bool)
  deriving DecidableEq, Repr

structure DetTM (q : Nat) where
  step : Fin (q + 1) → Cell → DetAction q

def runDetSteps {q : Nat} (M : DetTM q) (x : List Bool) (steps : Nat) : Option Bool :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) : Option Bool :=
    match k with
    | 0 => none
    | k' + 1 =>
        match M.step st t.head with
        | .halt acc => some acc
        | .step next wr d => loop k' next (t.move wr d)
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x)

/-- Language `L` decided deterministically within `bound(|x|)` steps. -/
def TimeBoundRecognized (bound : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (M : DetTM q), ∀ x : List Bool,
    let steps := bound x.length + 1
    (L x → runDetSteps M x steps = some true) ∧
    (¬ L x → runDetSteps M x steps = some false)

/-! ### Directed `k`-Disjoint Shortest Paths with Positive Edge Weights -/

/-- A positively weighted directed graph on `n ≥ 1` vertices with `k` terminal pairs `(sᵢ, tᵢ)`.
    `edgeWeight u v = some w` encodes a directed edge `(u, v)` of positive weight `w + 1`. -/
structure DirectedKDSPInst (k : Nat) where
  n : Nat
  nPos : 1 ≤ n
  edgeWeight : Fin n → Fin n → Option Nat
  src : Fin k → Fin n
  dst : Fin k → Fin n

/-- Total positive weight of a directed vertex walk `p` (or `none` if empty or missing an arc). -/
def pathWeight {k : Nat} (G : DirectedKDSPInst k) : List (Fin G.n) → Option Nat
  | [] => none
  | [_] => some 0
  | u :: v :: rest =>
      match G.edgeWeight u v, pathWeight G (v :: rest) with
      | some w, some wr => some (w + 1 + wr)
      | _, _ => none

/-- `p` is a shortest `s`–`t` path in `G` (simple because all edge weights are strictly positive). -/
def isShortestSTPath {k : Nat} (G : DirectedKDSPInst k) (s t : Fin G.n)
    (p : List (Fin G.n)) : Prop :=
  ∃ w : Nat,
    p.Nodup ∧ p.head? = some s ∧ p.getLast? = some t ∧ pathWeight G p = some w ∧
    ∀ q : List (Fin G.n), ∀ wq : Nat,
      q.head? = some s → q.getLast? = some t → pathWeight G q = some wq → w ≤ wq

/-- YES instance of Directed `k`-DSP: there exist `k` pairwise vertex-disjoint shortest
    `(src i, dst i)` paths. -/
def DirectedKDSPYes {k : Nat} (G : DirectedKDSPInst k) : Prop :=
  ∃ paths : Fin k → List (Fin G.n),
    (∀ i, isShortestSTPath G (G.src i) (G.dst i) (paths i)) ∧
    (∀ i j, i ≠ j → ∀ v, v ∈ paths i → v ∉ paths j)

/-! ### Prefix-Free Injective Binary Encoding of `DirectedKDSPInst k` -/

def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

def encodeNatPF : Nat → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

def decodeNatPF : List Bool → Option (Nat × List Bool)
  | true :: rest => some (0, rest)
  | false :: b :: rest =>
      match decodeNatPF rest with
      | some (q, tail) => some (2 * q + (if b then 1 else 0), tail)
      | none => none
  | _ => none

theorem decodeNatPF_encodeNatPF (k : Nat) (rest : List Bool) :
    decodeNatPF (encodeNatPF k ++ rest) = some (k, rest) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [encodeNatPF, decodeNatPF]
    | succ n =>
        have ihm := ih ((n + 1) / 2) (by omega)
        have heq : encodeNatPF (n + 1) ++ rest =
            false :: ((n + 1) % 2 == 1) :: (encodeNatPF ((n + 1) / 2) ++ rest) := by
          rw [encodeNatPF]
          rfl
        rw [heq, decodeNatPF, ihm]
        dsimp only
        by_cases hmod : (n + 1) % 2 = 1
        · rw [hmod]
          have hb : (if (1 == 1 : Bool) then (1 : Nat) else 0) = 1 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)
        · have hmod0 : (n + 1) % 2 = 0 := by omega
          rw [hmod0]
          have hb : (if (0 == 1 : Bool) then (1 : Nat) else 0) = 0 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r₁ r₂ h
  have ha := congrArg decodeNatPF h
  rw [decodeNatPF_encodeNatPF a r₁, decodeNatPF_encodeNatPF b r₂] at ha
  injection ha with hpair
  injection hpair with hnum htail
  exact ⟨hnum, htail⟩

def encodeOptNatPF : Option Nat → List Bool
  | none => [false]
  | some w => true :: encodeNatPF w

theorem prefixInj_encodeOptNatPF : PrefixInj encodeOptNatPF := by
  intro a b r₁ r₂ heq
  cases a with
  | none =>
      cases b with
      | none =>
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | some _ => cases heq
  | some w₁ =>
      cases b with
      | none => cases heq
      | some w₂ =>
          injection heq with _ htail
          obtain ⟨rfl, hr⟩ := prefixInj_encodeNatPF w₁ w₂ r₁ r₂ htail
          exact ⟨rfl, hr⟩

def encodeFinValPF (n : Nat) (v : Fin n) : List Bool := encodeNatPF v.val

theorem prefixInj_encodeFinValPF (n : Nat) : PrefixInj (encodeFinValPF n) := by
  intro a b r₁ r₂ h
  obtain ⟨hv, hr⟩ := prefixInj_encodeNatPF a.val b.val r₁ r₂ h
  exact ⟨Fin.ext hv, hr⟩

def encodeFinFun {α : Type} (enc : α → List Bool) : ∀ n : Nat, (Fin n → α) → List Bool
  | 0, _ => []
  | n + 1, f =>
      enc (f ⟨0, Nat.zero_lt_succ n⟩) ++
      encodeFinFun enc n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem prefixInj_encodeFinFun {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    ∀ n : Nat, PrefixInj (encodeFinFun enc n)
  | 0, _, _, r₁, r₂, heq => by
      dsimp only [encodeFinFun, List.nil_append] at heq
      exact ⟨funext fun i => Fin.elim0 i, heq⟩
  | n + 1, f, g, r₁, r₂, heq => by
      dsimp only [encodeFinFun] at heq
      rw [List.append_assoc, List.append_assoc] at heq
      have h0 := h (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩) _ _ heq
      have hrest := prefixInj_encodeFinFun h n
        (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) r₁ r₂ h0.2
      refine ⟨funext fun i => ?_, hrest.2⟩
      rcases i with ⟨_ | m, hv⟩
      · exact h0.1
      · exact congrFun hrest.1 ⟨m, Nat.lt_of_succ_lt_succ hv⟩

def encodeDirectedKDSP (k : Nat) (G : DirectedKDSPInst k) : List Bool :=
  encodeNatPF G.n ++
  encodeFinFun (encodeFinFun encodeOptNatPF G.n) G.n G.edgeWeight ++
  encodeFinFun (encodeFinValPF G.n) k G.src ++
  encodeFinFun (encodeFinValPF G.n) k G.dst

theorem encodeDirectedKDSP_injective (k : Nat) :
    Function.Injective (encodeDirectedKDSP k) := by
  intro a b heq
  rcases a with ⟨na, hna, wa, sa, da⟩
  rcases b with ⟨nb, hnb, wb, sb, db⟩
  dsimp only [encodeDirectedKDSP] at heq
  have ha : encodeNatPF na ++
      encodeFinFun (encodeFinFun encodeOptNatPF na) na wa ++
      encodeFinFun (encodeFinValPF na) k sa ++
      encodeFinFun (encodeFinValPF na) k da ++ [] =
      encodeNatPF nb ++
      encodeFinFun (encodeFinFun encodeOptNatPF nb) nb wb ++
      encodeFinFun (encodeFinValPF nb) k sb ++
      encodeFinFun (encodeFinValPF nb) k db ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at ha
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at ha
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF na nb _ _ ha
  obtain ⟨rfl, h2⟩ :=
    prefixInj_encodeFinFun (prefixInj_encodeFinFun prefixInj_encodeOptNatPF na) na wa wb _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeFinFun (prefixInj_encodeFinValPF na) k sa sb _ _ h2
  obtain ⟨rfl, _⟩ := prefixInj_encodeFinFun (prefixInj_encodeFinValPF na) k da db [] [] h3
  rfl

def DirectedKDSPLang (k : Nat) : Language :=
  fun w => ∃ G : DirectedKDSPInst k, w = encodeDirectedKDSP k G ∧ DirectedKDSPYes G

/--
**TC1233 (`arXiv:2611.34013v1`, Question 11.1, `n^{O(k)}` part):**
Does there exist a fixed constant `c ≥ 1` such that for every fixed `k ≥ 2`, Directed `k`-DSP
with positive edge weights is decidable deterministically in time `O_k(m^{c * k})` (i.e., `n^{O(k)}`)?
-/
def DirectedKDSPInNToOK : Prop :=
  ∃ c : Nat, 1 ≤ c ∧
    ∀ k : Nat, 2 ≤ k →
      ∃ C : Nat,
        TimeBoundRecognized (fun len => C * (len + 1) ^ (c * k)) (DirectedKDSPLang k)

/-! ### Non-Vacuity Sanity Witnesses -/

/-- Sanity witness 1: a 2-vertex edgeless digraph with `src i = dst i = i` is a YES instance
    of Directed 2-DSP. -/
theorem tc1233_sanity_yes :
    ∃ G : DirectedKDSPInst 2, DirectedKDSPYes G := by
  let G : DirectedKDSPInst 2 := {
    n := 2, nPos := by decide
    edgeWeight := fun _ _ => none
    src := fun i => ⟨i.val, i.isLt⟩
    dst := fun i => ⟨i.val, i.isLt⟩
  }
  refine ⟨G, (fun i => [⟨i.val, i.isLt⟩]), ?_, ?_⟩
  · intro i
    refine ⟨0, by simp, rfl, rfl, rfl, ?_⟩
    intro _ wq _ _ _
    exact Nat.zero_le wq
  · intro i j hij v hv₁ hv₂
    simp only [List.mem_singleton] at hv₁ hv₂
    subst hv₁
    exact hij (Fin.ext (congrArg Fin.val hv₂))

private theorem mem_of_head?_eq {α : Type} {l : List α} {x : α} (h : l.head? = some x) : x ∈ l := by
  cases l with
  | nil => cases h
  | cons y ys =>
      injection h with hy
      subst hy
      simp

/-- Sanity witness 2: when both terminal pairs share vertex `0`, no vertex-disjoint solution
    can exist. -/
theorem tc1233_sanity_no :
    ∃ G : DirectedKDSPInst 2, ¬ DirectedKDSPYes G := by
  let G : DirectedKDSPInst 2 := {
    n := 2, nPos := by decide
    edgeWeight := fun _ _ => none
    src := fun _ => ⟨0, by decide⟩
    dst := fun _ => ⟨0, by decide⟩
  }
  refine ⟨G, ?_⟩
  rintro ⟨paths, hshort, hdisj⟩
  obtain ⟨_, _, h0, _⟩ := hshort ⟨0, by decide⟩
  obtain ⟨_, _, h1, _⟩ := hshort ⟨1, by decide⟩
  have hm0 : ⟨0, by decide⟩ ∈ paths ⟨0, by decide⟩ := mem_of_head?_eq h0
  have hm1 : ⟨0, by decide⟩ ∈ paths ⟨1, by decide⟩ := mem_of_head?_eq h1
  exact hdisj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨0, by decide⟩ hm0 hm1

end DriveCurated.Batch244.TC1233
