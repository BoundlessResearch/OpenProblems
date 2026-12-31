/-!
# TC1243 — Almost-Linear Time O(polylog k)-Approximation Algorithm for Small Set Expansion

Primary source:
  Aditya Anand, Euiwoong Lee, Jason Li, and Thatchaphol Saranurak (2024),
  "Approximating Small Sparse Cuts",
  STOC 2024 / arXiv:2403.08983v1 [cs.DS] (March 2024), Section 1.1 (Definition 1.1 & Theorem 1.2)
  and Section 9 ("Open Problems").
  URL: https://arxiv.org/abs/2403.08983

Verbatim open quotes:
  - Section 9 (`open.tex` L5):
    "A natural question is whether there is an almost-linear time O(\polylog k)-approximation
     algorithm for Small Set Expansion."
  - Section 1.1 (`intronew.tex` L75):
    "We leave as an open problem the question of if we can obtain an \OO(\polylog(k))-approximation
     for \SSE{} in almost-linear time: we remark that even in terms of n, to the best of our
     knowledge, the best known approximation ratio for \SSE{} in almost-linear time is
     \OO(\log^4 n) by using dynamic programming on tree cut-sparsifiers obtained using~\cite{rst14}."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Represents simple undirected graphs in edge-list form `(n, edges)` (`m = edges.length`) with a
    concrete prefix-free injective binary encoding `encodeSSEInst` (`O((m + n) log n)` length on
    valid inputs) and deterministic single-work-tape + append-only-output Turing machine `DetOutTM`.
  - Formalizes `(α, β)`-bicriteria approximation for Small Set Expansion (`SSE`, Definition 1.1):
    for target sparsity `ϕ = phiNum / phiDen` and size bound `1 ≤ s ≤ n / 2`, `k` is the minimum
    unweighted cut size `|δ_G(S)|` among valid proper nonempty sets `0 < |S| < n` with `|S| ≤ s`
    and `|δ_G(S)| ≤ ϕ |S|`. An `O(polylog k)`-approximation (`(O(polylog k), O(1))`) either certifies
    no valid `(ϕ, s)`-cut exists or returns a proper nonempty vertex set `S'` with `|S'| ≤ β s` and
    `|δ_G(S')| ≤ aConst * (bitLen (k + 2))^cDeg * ϕ * |S'|`.
  - Formalizes almost-linear time `m^{1 + o(1)}` rigorously as: there is a single deterministic TM `M`
    such that for every `t ≥ 1` (`ε = 1 / t`), there exists `C` independent of the instance for which
    `M` halts within `steps^t ≤ (C * (m + n + 2))^(t + 1)` steps.
  - Sanity proofs verify `encodeSSEInst_injective`, `encodeSSEOut_injective`, `bitLen_pos`,
    a YES witness with optimal cut size `0` (`tc1243_sanity_yes`), and a NO witness (`K_3`, `s = 1`,
    `ϕ = 1`) with no valid `(ϕ, s)`-cut (`tc1243_sanity_no`).
-/

namespace DriveCurated.Batch246.TC1243

/-! ### Standalone Deterministic Output-Tape Turing Machine Model -/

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

inductive DetOutAction (q : Nat) where
  | step (next : Fin (q + 1)) (wr : Cell) (d : Dir) (emit : Option Bool)
  | halt
  deriving DecidableEq, Repr

structure DetOutTM (q : Nat) where
  step : Fin (q + 1) → Cell → DetOutAction q

def runDetOutSteps {q : Nat} (M : DetOutTM q) (x : List Bool) (steps : Nat) : Option (List Bool) :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) (revOut : List Bool) : Option (List Bool) :=
    match k with
    | 0 => none
    | k' + 1 =>
        match M.step st t.head with
        | .halt => some revOut.reverse
        | .step next wr d emit =>
            let revOut' := match emit with | some b => b :: revOut | none => revOut
            loop k' next (t.move wr d) revOut'
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x) []

/-! ### Prefix-Free Injective Binary Encodings -/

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

def encodeListPF {α : Type} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (enc x ++ encodeListPF enc xs)

theorem prefixInj_encodeListPF {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeListPF enc) := by
  intro xs ys r₁ r₂ heq
  induction xs generalizing ys r₁ r₂ with
  | nil =>
      cases ys with
      | nil =>
          dsimp only [encodeListPF] at heq
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | cons _ _ =>
          dsimp only [encodeListPF] at heq
          cases heq
  | cons x xs ih =>
      cases ys with
      | nil =>
          dsimp only [encodeListPF] at heq
          cases heq
      | cons y ys =>
          dsimp only [encodeListPF] at heq
          injection heq with _ htail
          change enc x ++ encodeListPF enc xs ++ r₁ = enc y ++ encodeListPF enc ys ++ r₂ at htail
          rw [List.append_assoc, List.append_assoc] at htail
          obtain ⟨rfl, hrest⟩ := h x y _ _ htail
          obtain ⟨rfl, hr⟩ := ih ys r₁ r₂ hrest
          exact ⟨rfl, hr⟩

def encodePairPF {α β : Type} (encA : α → List Bool) (encB : β → List Bool) : α × β → List Bool
  | (a, b) => encA a ++ encB b

theorem prefixInj_encodePairPF {α β : Type} {encA : α → List Bool} {encB : β → List Bool}
    (ha : PrefixInj encA) (hb : PrefixInj encB) : PrefixInj (encodePairPF encA encB) := by
  intro p₁ p₂ r₁ r₂ heq
  rcases p₁ with ⟨a₁, b₁⟩
  rcases p₂ with ⟨a₂, b₂⟩
  dsimp only [encodePairPF] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := ha a₁ a₂ _ _ heq
  obtain ⟨rfl, h2⟩ := hb b₁ b₂ r₁ r₂ h1
  exact ⟨rfl, h2⟩

def encodeOptPF {α : Type} (enc : α → List Bool) : Option α → List Bool
  | none => [false]
  | some a => true :: enc a

theorem prefixInj_encodeOptPF {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeOptPF enc) := by
  intro a b r₁ r₂ heq
  cases a with
  | none =>
      cases b with
      | none =>
          dsimp only [encodeOptPF] at heq
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | some _ =>
          dsimp only [encodeOptPF] at heq
          cases heq
  | some x =>
      cases b with
      | none =>
          dsimp only [encodeOptPF] at heq
          cases heq
      | some y =>
          dsimp only [encodeOptPF] at heq
          injection heq with _ htail
          obtain ⟨rfl, hr⟩ := h x y r₁ r₂ htail
          exact ⟨rfl, hr⟩

/-! ### Small Set Expansion (`SSE`), Cut Size, and Almost-Linear `O(polylog k)`-Approximation -/

structure SSEInst where
  n : Nat
  edges : List (Nat × Nat)
  phiNum : Nat
  phiDen : Nat
  s : Nat
  deriving DecidableEq, Repr

def ValidSSEInst (inst : SSEInst) : Prop :=
  2 ≤ inst.n ∧
  inst.edges.Nodup ∧
  (∀ e ∈ inst.edges, e.1 < e.2 ∧ e.2 < inst.n) ∧
  1 ≤ inst.phiDen ∧
  1 ≤ inst.s ∧
  inst.s ≤ inst.n / 2

def ValidVertexSet (n : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ (∀ v ∈ S, v < n) ∧ 0 < S.length ∧ S.length < n

def memNat : Nat → List Nat → Bool
  | _, [] => false
  | v, x :: xs => (v == x) || memNat v xs

def edgeCutSize (edges : List (Nat × Nat)) (S : List Nat) : Nat :=
  (edges.filter (fun e => memNat e.1 S != memNat e.2 S)).length

def IsValidSSESet (inst : SSEInst) (S : List Nat) : Prop :=
  ValidVertexSet inst.n S ∧
  S.length ≤ inst.s ∧
  edgeCutSize inst.edges S * inst.phiDen ≤ inst.phiNum * S.length

def IsOptSSECutSize (inst : SSEInst) (k : Nat) : Prop :=
  (∃ S : List Nat, IsValidSSESet inst S ∧ edgeCutSize inst.edges S = k) ∧
  (∀ S : List Nat, IsValidSSESet inst S → k ≤ edgeCutSize inst.edges S)

def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + bitLen ((n + 1) / 2)
decreasing_by omega

theorem bitLen_pos (k : Nat) : 1 ≤ bitLen (k + 2) := by
  rw [bitLen]
  omega

def encodeSSEInst (inst : SSEInst) : List Bool :=
  encodeNatPF inst.n ++
  encodeListPF (encodePairPF encodeNatPF encodeNatPF) inst.edges ++
  encodeNatPF inst.phiNum ++
  encodeNatPF inst.phiDen ++
  encodeNatPF inst.s

theorem encodeSSEInst_injective : Function.Injective encodeSSEInst := by
  intro a b heq
  rcases a with ⟨na, ea, pna, pda, sa⟩
  rcases b with ⟨nb, eb, pnb, pdb, sb⟩
  dsimp only [encodeSSEInst] at heq
  have ha : encodeNatPF na ++
      encodeListPF (encodePairPF encodeNatPF encodeNatPF) ea ++
      encodeNatPF pna ++ encodeNatPF pda ++ encodeNatPF sa ++ [] =
      encodeNatPF nb ++
      encodeListPF (encodePairPF encodeNatPF encodeNatPF) eb ++
      encodeNatPF pnb ++ encodeNatPF pdb ++ encodeNatPF sb ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at ha
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at ha
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF na nb _ _ ha
  obtain ⟨rfl, h2⟩ :=
    prefixInj_encodeListPF (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeNatPF)
      ea eb _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeNatPF pna pnb _ _ h2
  obtain ⟨rfl, h4⟩ := prefixInj_encodeNatPF pda pdb _ _ h3
  obtain ⟨rfl, _⟩ := prefixInj_encodeNatPF sa sb [] [] h4
  rfl

def encodeSSEOut : Option (List Nat) → List Bool :=
  encodeOptPF (encodeListPF encodeNatPF)

theorem encodeSSEOut_injective : Function.Injective encodeSSEOut := by
  intro a b heq
  have ha : encodeSSEOut a ++ [] = encodeSSEOut b ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  exact (prefixInj_encodeOptPF (prefixInj_encodeListPF prefixInj_encodeNatPF) a b [] [] ha).1

/--
**TC1243 (`arXiv:2403.08983v1`, Section 1.1 & Section 9):**
Does there exist an almost-linear time (`(m + n)^{1 + o(1)}`) `(O(polylog k), O(1))`-bicriteria
approximation algorithm for Small Set Expansion, where `k` is the minimum cut size `|δ_G(S)|`
among all valid `(ϕ, s)`-sparse small sets `S`?
-/
def AlmostLinearPolylogKSSE : Prop :=
  ∃ (q : Nat) (M : DetOutTM q) (cDeg bConst aConst : Nat),
    1 ≤ cDeg ∧ 1 ≤ bConst ∧ 1 ≤ aConst ∧
    ∀ t : Nat, 1 ≤ t → ∃ C : Nat,
      ∀ inst : SSEInst, ValidSSEInst inst →
        inst.phiDen ≤ inst.n → inst.phiNum ≤ inst.edges.length →
        let w := encodeSSEInst inst
        let sizeMeasure := inst.edges.length + inst.n + 2
        ∃ steps : Nat,
          steps ^ t ≤ (C * sizeMeasure) ^ (t + 1) ∧
          ∃ out : List Bool, runDetOutSteps M w steps = some out ∧
            ((¬ ∃ S : List Nat, IsValidSSESet inst S) → out = encodeSSEOut none) ∧
            (∀ k : Nat, IsOptSSECutSize inst k →
              ∃ S' : List Nat,
                out = encodeSSEOut (some S') ∧
                ValidVertexSet inst.n S' ∧
                S'.length ≤ bConst * inst.s ∧
                edgeCutSize inst.edges S' * inst.phiDen ≤
                  aConst * (bitLen (k + 2)) ^ cDeg * inst.phiNum * S'.length)

/-! ### Non-Vacuity Sanity Witnesses -/

private theorem twoEdgesNodup (e₁ e₂ : Nat × Nat) (hne : e₁ ≠ e₂) : [e₁, e₂].Nodup := by
  refine List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
  simp only [List.mem_singleton] at hy
  subst hy
  exact hne

private theorem threeEdgesNodup : ([(0, 1), (0, 2), (1, 2)] : List (Nat × Nat)).Nodup := by
  refine List.Pairwise.cons (fun y hy => ?_) (twoEdgesNodup (0, 2) (1, 2) (by decide))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl <;> decide

/-- Sanity witness (YES): disconnected pair of edges `{(0,1), (2,3)}` has optimal SSE cut size `0`. -/
theorem tc1243_sanity_yes :
    let inst : SSEInst := { n := 4, edges := [(0, 1), (2, 3)], phiNum := 1, phiDen := 2, s := 2 }
    ValidSSEInst inst ∧ IsOptSSECutSize inst 0 := by
  let inst : SSEInst := { n := 4, edges := [(0, 1), (2, 3)], phiNum := 1, phiDen := 2, s := 2 }
  refine ⟨⟨by decide, twoEdgesNodup (0, 1) (2, 3) (by decide), ?_, by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  · refine ⟨[0, 1], ⟨⟨?_, ?_, (by decide), (by decide)⟩, (by decide), (by decide)⟩, rfl⟩
    · refine List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
      simp only [List.mem_singleton] at hy
      subst hy
      decide
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> decide
  · intro S _
    exact Nat.zero_le _

/-- Sanity witness (NO): `K_3` with `s = 1, ϕ = 1` admits no valid `(ϕ, s)`-sparse small set. -/
theorem tc1243_sanity_no :
    let inst : SSEInst := { n := 3, edges := [(0, 1), (0, 2), (1, 2)], phiNum := 1, phiDen := 1, s := 1 }
    ValidSSEInst inst ∧ ¬ ∃ S : List Nat, IsValidSSESet inst S := by
  let inst : SSEInst := { n := 3, edges := [(0, 1), (0, 2), (1, 2)], phiNum := 1, phiDen := 1, s := 1 }
  refine ⟨⟨by decide, threeEdgesNodup, ?_, by decide, by decide, by decide⟩, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  · rintro ⟨S, ⟨_, hlt, hpos, _⟩, hle, hcut⟩
    cases S with
    | nil => simp at hpos
    | cons v rest =>
        cases rest with
        | nil =>
            have hv3 : v < 3 := hlt v (by simp)
            have hcases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
            dsimp only [inst] at hcut
            rcases hcases with rfl | rfl | rfl <;> exact absurd hcut (by decide)
        | cons _ _ =>
            simp at hle

end DriveCurated.Batch246.TC1243
