import Boundless.Problems.Curated.MaliciousHalfDuplexBooleanSaving

/-!
CS-F-CPLX-0285: a total Boolean function on a 16 × 14 domain whose malicious-adversary
half-duplex complexity is 4 while every classical protocol tree computing it has depth ≥ 5.
Construction: T. Kuptsov, arXiv:2612.08850 (base predicate `B_{16×14}`, protocol `Π₄`,
fooling set `F₁` and zero set `W₀` from the proof of Theorem 1.1).
-/

open Boundless.Problems.Curated.MaliciousHalfDuplexBooleanSaving

namespace BRSolCPLX0285

/-- Row bitmasks of the matrix: bit `j` of `rowMask x` is the entry in column `j`. -/
def rowMask : List Nat :=
  [6656, 10752, 7168, 11264, 6712, 11320, 7104, 11712, 7160, 11768, 6802, 11410, 6948, 11556,
    7094, 11702]

/-- The total Boolean predicate. -/
def F (x : Fin 16) (y : Fin 14) : Bool := (rowMask.getD x.val 0).testBit y.val

/-- The bit carried by an event. -/
def evBit : HDEvent → Bool
  | .sent b => b
  | .recvd b => b

/-- Bit of the `i`-th event of a history. -/
def hb (h : List HDEvent) (i : Nat) : Bool :=
  match h[i]? with
  | some e => evBit e
  | none => false

/-! Alice's inputs: rows `0..3` receive in round 1 and hold `(ψ₀, ψ₁) = (x / 2, x % 2)`;
rows `4..15` send `c = [x ≥ 10]` and hold `ψ = x - 2` or `x - 8`. -/

def aSend (x : Fin 16) : Bool := decide (4 ≤ x.val)
def aC (x : Fin 16) : Bool := decide (10 ≤ x.val)

/-- Alice's effective suffix after round 1. -/
def aPsi (x : Fin 16) (h : List HDEvent) : Nat :=
  if aSend x then (if 10 ≤ x.val then x.val - 8 else x.val - 2)
  else (if hb h 0 then x.val % 2 else x.val / 2)

/-! Bob's inputs: columns `0..8` receive in round 1 and hold `(φ₀, φ₁)` from `{0, 1, 3}²`;
columns `9..13` send and hold `(c, φ) ∈ {(0,4), (0,8), (0,12), (1,4), (1,8)}`. -/

def recCode (k : Nat) : Nat := [0, 1, 3].getD k 0

def bSend (y : Fin 14) : Bool := decide (9 ≤ y.val)
def bC (y : Fin 14) : Bool := decide (12 ≤ y.val)

/-- Bob's effective suffix after round 1. -/
def bPhi (y : Fin 14) (h : List HDEvent) : Nat :=
  if bSend y then [4, 8, 12, 4, 8].getD (y.val - 9) 0
  else (if hb h 0 then recCode (y.val % 3) else recCode (y.val / 3))

def aliceAct (x : Fin 16) (h : List HDEvent) : HDAction :=
  match h.length with
  | 0 => if aSend x then .send (aC x) else .receive
  | 1 => .receive
  | 2 => if hb h 1 then .receive else .send ((aPsi x h).testBit 0)
  | 3 => if hb h 1 then .send ((aPsi x h).testBit (if hb h 2 then 2 else 1)) else .receive
  | _ => .receive

def bobAct (y : Fin 14) (h : List HDEvent) : HDAction :=
  match h.length with
  | 0 => if bSend y then .send (bC y) else .receive
  | 1 => .send ((bPhi y h).testBit 0)
  | 2 => if hb h 1 then .send ((bPhi y h).testBit 1) else .receive
  | 3 => if hb h 1 then .receive else .send ((bPhi y h).testBit (if hb h 2 then 3 else 2))
  | _ => .receive

/-- The 4-round half-duplex protocol. -/
def P : HDProtocol 16 14 where
  depth := 4
  aliceAct := aliceAct
  bobAct := bobAct
  aliceOut := fun _ h => hb h 3
  bobOut := fun _ h => hb h 3

/-! ### All malicious runs, as an explicit list -/

def stepList : HDAction → HDAction → List (HDEvent × HDEvent)
  | .send a, .send b => [(.sent a, .sent b)]
  | .send a, .receive => [(.sent a, .recvd a)]
  | .receive, .send b => [(.recvd b, .sent b)]
  | .receive, .receive =>
      [(.recvd false, .recvd false), (.recvd false, .recvd true),
       (.recvd true, .recvd false), (.recvd true, .recvd true)]

lemma mem_stepList {a b : HDAction} {eA eB : HDEvent} (h : MaliciousStep a b eA eB) :
    (eA, eB) ∈ stepList a b := by
  cases a <;> cases b <;> simp only [MaliciousStep] at h
  · obtain ⟨rfl, rfl⟩ := h; simp [stepList]
  · obtain ⟨rfl, rfl⟩ := h; simp [stepList]
  · obtain ⟨rfl, rfl⟩ := h; simp [stepList]
  · obtain ⟨cA, cB, rfl, rfl⟩ := h
    cases cA <;> cases cB <;> simp [stepList]

def runsList (x : Fin 16) (y : Fin 14) : Nat → List (List HDEvent × List HDEvent)
  | 0 => [([], [])]
  | r + 1 => (runsList x y r).flatMap fun p =>
      (stepList (aliceAct x p.1) (bobAct y p.2)).map fun e => (p.1 ++ [e.1], p.2 ++ [e.2])

lemma mem_runsList {x : Fin 16} {y : Fin 14} {r : Nat} {hA hB : List HDEvent}
    (h : MaliciousRun P x y r hA hB) : (hA, hB) ∈ runsList x y r := by
  induction h with
  | zero => simp [runsList]
  | @succ r hA hB eA eB _ hs ih =>
    simp only [runsList, List.mem_flatMap, List.mem_map]
    exact ⟨(hA, hB), ih, (eA, eB), mem_stepList hs, rfl⟩

lemma runs_correct : ∀ x : Fin 16, ∀ y : Fin 14, ∀ p ∈ runsList x y 4,
    hb p.1 3 = F x y ∧ hb p.2 3 = F x y := by
  decide

theorem hd_correct : HDComputesMalicious P F := by
  intro x y hA hB hrun
  exact runs_correct x y (hA, hB) (mem_runsList hrun)

/-! ### Classical lower bound: every protocol tree has depth ≥ 5 -/

def F1L : List (Fin 16 × Fin 14) :=
  [(0, 9), (1, 13), (2, 12), (3, 10), (4, 3), (6, 6), (10, 1), (12, 2)]

def W0L : List (Fin 16 × Fin 14) :=
  [(1, 10), (1, 12), (2, 13), (4, 8), (5, 8), (6, 4), (7, 4), (8, 2), (9, 1), (9, 9), (10, 5),
    (11, 5), (12, 7), (13, 7), (14, 10), (14, 13), (15, 6), (15, 9)]

lemma F1_ones : ∀ a ∈ F1L, F a.1 a.2 = true := by decide
lemma W0_zeros : ∀ a ∈ W0L, F a.1 a.2 = false := by decide

/-- `F1L` is a 1-fooling set. -/
lemma F1_fool : ∀ a ∈ F1L, ∀ b ∈ F1L, F a.1 b.2 = true → F b.1 a.2 = true → a = b := by
  decide

/-- No three cells of `W0L` lie in a common 0-rectangle. -/
lemma W0_tri : ∀ a ∈ W0L, ∀ b ∈ W0L, ∀ c ∈ W0L, a ≠ b → a ≠ c → b ≠ c →
    F a.1 b.2 = false → F a.1 c.2 = false → F b.1 a.2 = false → F b.1 c.2 = false →
    F c.1 a.2 = false → F c.1 b.2 = false → False := by
  decide

/-- Weighted count of certificate cells in the rectangle `S × T`. -/
def mu (S : Finset (Fin 16)) (T : Finset (Fin 14)) : Nat :=
  2 * (F1L.toFinset.filter fun c => c.1 ∈ S ∧ c.2 ∈ T).card +
    (W0L.toFinset.filter fun c => c.1 ∈ S ∧ c.2 ∈ T).card

lemma card_split_rows (A : Finset (Fin 16 × Fin 14)) (S : Finset (Fin 16)) (T : Finset (Fin 14))
    (s : Fin 16 → Bool) :
    (A.filter fun c => c.1 ∈ S ∧ c.2 ∈ T).card =
      (A.filter fun c => c.1 ∈ S.filter (fun x => s x = false) ∧ c.2 ∈ T).card +
      (A.filter fun c => c.1 ∈ S.filter (fun x => s x = true) ∧ c.2 ∈ T).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := A.filter fun c => c.1 ∈ S ∧ c.2 ∈ T)
    (fun c => s c.1 = false)]
  rw [Finset.filter_filter, Finset.filter_filter]
  congr 2
  · ext c; simp only [Finset.mem_filter]; tauto
  · ext c; simp only [Finset.mem_filter, Bool.not_eq_false]; tauto

lemma card_split_cols (A : Finset (Fin 16 × Fin 14)) (S : Finset (Fin 16)) (T : Finset (Fin 14))
    (s : Fin 14 → Bool) :
    (A.filter fun c => c.1 ∈ S ∧ c.2 ∈ T).card =
      (A.filter fun c => c.1 ∈ S ∧ c.2 ∈ T.filter (fun y => s y = false)).card +
      (A.filter fun c => c.1 ∈ S ∧ c.2 ∈ T.filter (fun y => s y = true)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := A.filter fun c => c.1 ∈ S ∧ c.2 ∈ T)
    (fun c => s c.2 = false)]
  rw [Finset.filter_filter, Finset.filter_filter]
  congr 2
  · ext c; simp only [Finset.mem_filter]; tauto
  · ext c; simp only [Finset.mem_filter, Bool.not_eq_false]; tauto

lemma mu_leaf (S : Finset (Fin 16)) (T : Finset (Fin 14)) (o : Bool)
    (h : ∀ x ∈ S, ∀ y ∈ T, o = F x y) : mu S T ≤ 2 := by
  unfold mu
  cases o with
  | true =>
    have h0 : (W0L.toFinset.filter fun c => c.1 ∈ S ∧ c.2 ∈ T).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hc ⟨hS, hT⟩
      have := h c.1 hS c.2 hT
      rw [W0_zeros c (List.mem_toFinset.mp hc)] at this
      exact Bool.noConfusion this
    have h1 : (F1L.toFinset.filter fun c => c.1 ∈ S ∧ c.2 ∈ T).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb'
      simp only [Finset.mem_filter, List.mem_toFinset] at ha hb'
      exact F1_fool a ha.1 b hb'.1 (h a.1 ha.2.1 b.2 hb'.2.2).symm
        (h b.1 hb'.2.1 a.2 ha.2.2).symm
    omega
  | false =>
    have h0 : (F1L.toFinset.filter fun c => c.1 ∈ S ∧ c.2 ∈ T).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hc ⟨hS, hT⟩
      have := h c.1 hS c.2 hT
      rw [F1_ones c (List.mem_toFinset.mp hc)] at this
      exact Bool.noConfusion this
    have h1 : (W0L.toFinset.filter fun c => c.1 ∈ S ∧ c.2 ∈ T).card ≤ 2 := by
      by_contra hlt'
      have hlt := Nat.lt_of_not_le hlt'
      obtain ⟨a, ha, b, hb', c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlt
      simp only [Finset.mem_filter, List.mem_toFinset] at ha hb' hc
      exact W0_tri a ha.1 b hb'.1 c hc.1 hab hac hbc
        (h a.1 ha.2.1 b.2 hb'.2.2).symm (h a.1 ha.2.1 c.2 hc.2.2).symm
        (h b.1 hb'.2.1 a.2 ha.2.2).symm (h b.1 hb'.2.1 c.2 hc.2.2).symm
        (h c.1 hc.2.1 a.2 ha.2.2).symm (h c.1 hc.2.1 b.2 hb'.2.2).symm
    omega

lemma pow_max_bound (l r : Nat) : 2 * 2 ^ l + 2 * 2 ^ r ≤ 2 * 2 ^ (max l r + 1) := by
  have hl : 2 ^ l ≤ 2 ^ max l r := Nat.pow_le_pow_right (by decide) (le_max_left l r)
  have hr : 2 ^ r ≤ 2 ^ max l r := Nat.pow_le_pow_right (by decide) (le_max_right l r)
  rw [Nat.pow_succ]
  omega

lemma mu_bound (Q : ClassProto (Fin 16) (Fin 14) Bool) :
    ∀ (S : Finset (Fin 16)) (T : Finset (Fin 14)),
      (∀ x ∈ S, ∀ y ∈ T, Q.eval x y = F x y) → mu S T ≤ 2 * 2 ^ Q.depth := by
  induction Q with
  | leaf o =>
    intro S T h
    have := mu_leaf S T o (by simpa [ClassProto.eval] using h)
    simp only [ClassProto.depth, Nat.pow_zero]
    omega
  | alice s l r ihl ihr =>
    intro S T h
    have hl := ihl (S.filter fun x => s x = false) T (by
      intro x hx y hy
      simp only [Finset.mem_filter] at hx
      have := h x hx.1 y hy
      simpa [ClassProto.eval, hx.2] using this)
    have hr := ihr (S.filter fun x => s x = true) T (by
      intro x hx y hy
      simp only [Finset.mem_filter] at hx
      have := h x hx.1 y hy
      simpa [ClassProto.eval, hx.2] using this)
    have hsplit : mu S T = mu (S.filter fun x => s x = false) T +
        mu (S.filter fun x => s x = true) T := by
      unfold mu
      rw [card_split_rows _ S T s, card_split_rows _ S T s]
      omega
    simp only [ClassProto.depth]
    have := pow_max_bound l.depth r.depth
    omega
  | bob s l r ihl ihr =>
    intro S T h
    have hl := ihl S (T.filter fun y => s y = false) (by
      intro x hx y hy
      simp only [Finset.mem_filter] at hy
      have := h x hx y hy.1
      simpa [ClassProto.eval, hy.2] using this)
    have hr := ihr S (T.filter fun y => s y = true) (by
      intro x hx y hy
      simp only [Finset.mem_filter] at hy
      have := h x hx y hy.1
      simpa [ClassProto.eval, hy.2] using this)
    have hsplit : mu S T = mu S (T.filter fun y => s y = false) +
        mu S (T.filter fun y => s y = true) := by
      unfold mu
      rw [card_split_cols _ S T s, card_split_cols _ S T s]
      omega
    simp only [ClassProto.depth]
    have := pow_max_bound l.depth r.depth
    omega

lemma mu_univ : mu Finset.univ Finset.univ = 34 := by
  unfold mu
  decide

theorem classical_lower (Q : ClassProto (Fin 16) (Fin 14) Bool)
    (hQ : ∀ x y, Q.eval x y = F x y) : 4 < Q.depth := by
  have h := mu_bound Q Finset.univ Finset.univ (fun x _ y _ => hQ x y)
  rw [mu_univ] at h
  by_contra hle'
  have hle := Nat.le_of_not_lt hle'
  have : 2 ^ Q.depth ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hle
  omega

end BRSolCPLX0285

open BRSolCPLX0285 in
theorem BR.solution : Goal :=
  ⟨16, 14, F, P, hd_correct, fun Q hQ => classical_lower Q hQ⟩
