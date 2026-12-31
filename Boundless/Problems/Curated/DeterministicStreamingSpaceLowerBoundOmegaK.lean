/-
  Open Problem: DB1043 (Batch251)
  Title: Deterministic Streaming Space Lower Bound Omega(k log(n/k)) for Identity-Only Heavy Hitters
  Source: Yichuan Wang, "Tight Streaming Lower Bounds for Deterministic Approximate Counting",
          SODA 2025 / ACM TALG 2026 / arXiv:2406.12149v1, Section 7.1, Open Problem 7.3.
-/

namespace DriveCurated.Batch251.DB1043

/-! ## Arithmetic helpers -/

def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2 k

private def bitLenFuel : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, n + 1 => 1 + bitLenFuel fuel ((n + 1) / 2)

/-- Binary length ceil(log2(n + 1)) via structural fuel recursion. -/
def bitLen (n : Nat) : Nat :=
  bitLenFuel (n + 1) n

/-! ## Read-Once Branching Program (ROBP) streaming model -/

/--
Layered Read-Once Branching Program (Wang, arXiv:2406.12149v1, Def. 3.1):
reads an input stream of length `n` over `[U] = Fin U` one symbol per layer with
at most `w = widthSucc + 1` states per layer and outputs at most `k` candidate items.
-/
structure ROBP (n U k : Nat) where
  widthSucc : Nat
  trans     : Fin n → Fin (widthSucc + 1) → Fin U → Fin (widthSucc + 1)
  output    : Fin (widthSucc + 1) → List (Fin U)
  outLen    : ∀ v, (output v).length ≤ k

def evalROBPGo {n U k : Nat} (P : ROBP n U k) (t : Nat)
    (v : Fin (P.widthSucc + 1)) : List (Fin U) → Fin (P.widthSucc + 1)
  | [] => v
  | a :: rest =>
    if h : t < n then
      evalROBPGo P (t + 1) (P.trans ⟨t, h⟩ v a) rest
    else v

def evalROBP {n U k : Nat} (P : ROBP n U k) (xs : List (Fin U)) : List (Fin U) :=
  P.output (evalROBPGo P 0 ⟨0, Nat.zero_lt_succ P.widthSucc⟩ xs)

/-! ## HeavyHitters[n, U, k] without frequency estimates -/

def countFinEq {U : Nat} (u : Fin U) : List (Fin U) → Nat
  | [] => 0
  | x :: rest => (if x.1 == u.1 then 1 else 0) + countFinEq u rest

def memFinEq {U : Nat} (u : Fin U) : List (Fin U) → Bool
  | [] => false
  | x :: rest => (x.1 == u.1) || memFinEq u rest

/--
Faithful identity-only HeavyHitters[n, U, k] correctness (Def. 7.1 & Open Problem 7.3):
on every stream `xs` of length `n`, every element `u` with frequency `>= n / k`
(i.e. `n <= k * freq`) must appear in the returned list of `<= k` elements,
without requiring frequency estimates or bounding false positives.
-/
def SolvesIdentityHH {n U k : Nat} (P : ROBP n U k) : Prop :=
  ∀ xs : List (Fin U), xs.length = n →
    ∀ u : Fin U, n ≤ k * countFinEq u xs → memFinEq u (evalROBP P xs) = true

/-! ## Open Problem Statement -/

/--
Open Problem 7.3 of Wang (arXiv:2406.12149v1):
For all integers n, U, k with min(n, U) >= C * k >= 2*C (i.e., min{n, U} >> k >= 2),
any deterministic ROBP/streaming algorithm solving identity-only HeavyHitters[n, U, k]
in space s bits (width <= 2^s) requires s = Omega(k * log(n / k)).
-/
def IdentityOnlyHeavyHittersLowerBound : Prop :=
  ∃ c C : Nat, c ≥ 1 ∧ C ≥ 4 ∧
    ∀ k n U s : Nat,
      k ≥ 2 → n ≥ C * k → U ≥ C * k →
      (∃ P : ROBP n U k, P.widthSucc + 1 ≤ pow2 s ∧ SolvesIdentityHH P) →
      c * s ≥ k * bitLen (n / k)

/-! ## Non-vacuity and sanity theorems -/

private theorem evalROBPGo_width1 {n U k : Nat} (P : ROBP n U k) (hw : P.widthSucc = 0)
    (t : Nat) (v : Fin (P.widthSucc + 1)) (xs : List (Fin U)) :
    evalROBPGo P t v xs = ⟨0, by omega⟩ := by
  induction xs generalizing t v with
  | nil =>
    exact Fin.ext (by omega)
  | cons a rest ih =>
    dsimp [evalROBPGo]
    split
    · rename_i h
      exact ih (t + 1) (P.trans ⟨t, h⟩ v a)
    · exact Fin.ext (by omega)

private theorem countFinEq_replicate {U : Nat} (u : Fin U) (m : Nat) :
    countFinEq u (List.replicate m u) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [List.replicate, countFinEq]
    simp [ih, Nat.add_comm]

private def pickMissing012 (L : List (Fin 8)) : Fin 8 :=
  if !(memFinEq ⟨0, by omega⟩ L) then ⟨0, by omega⟩
  else if !(memFinEq ⟨1, by omega⟩ L) then ⟨1, by omega⟩
  else ⟨2, by omega⟩

private theorem fin8_single_misses_012 :
    ∀ a : Fin 8, memFinEq (pickMissing012 [a]) [a] = false := by
  decide

private theorem fin8_pair_misses_012 :
    ∀ a b : Fin 8, memFinEq (pickMissing012 [a, b]) [a, b] = false := by
  decide

private theorem pickMissing012_not_mem (L : List (Fin 8)) (hlen : L.length ≤ 2) :
    memFinEq (pickMissing012 L) L = false := by
  cases L with
  | nil => rfl
  | cons a L1 =>
    cases L1 with
    | nil => exact fin8_single_misses_012 a
    | cons b L2 =>
      cases L2 with
      | nil => exact fin8_pair_misses_012 a b
      | cons _ _ =>
        dsimp [List.length] at hlen
        omega

/-- No 0-bit (width-1) ROBP can solve HeavyHitters[8, 8, 2]. -/
theorem sanity_width1_impossible :
    ¬ ∃ P : ROBP 8 8 2, P.widthSucc = 0 ∧ SolvesIdentityHH P := by
  intro ⟨P, hw, hsol⟩
  let L := P.output ⟨0, by omega⟩
  have hlen : L.length ≤ 2 := P.outLen ⟨0, by omega⟩
  let u := pickMissing012 L
  have hmiss : memFinEq u L = false := pickMissing012_not_mem L hlen
  have hfreq : 8 ≤ 2 * countFinEq u (List.replicate 8 u) := by
    rw [countFinEq_replicate]
    omega
  have hmem := hsol (List.replicate 8 u) (by simp) u hfreq
  have heval : evalROBP P (List.replicate 8 u) = L := by
    dsimp [evalROBP, L]
    rw [evalROBPGo_width1 P hw]
    rfl
  rw [heval, hmiss] at hmem
  cases hmem

/-- Width-9 ROBP trivially solves HeavyHitters[2, 3, 2] by remembering both seen items. -/
private def hh2_witness : ROBP 2 3 2 where
  widthSucc := 8
  trans := fun t v a =>
    if t.1 == 0 then ⟨a.1, by omega⟩
    else ⟨(v.1 % 3) * 3 + a.1, by omega⟩
  output := fun v => [⟨v.1 / 3, by omega⟩, ⟨v.1 % 3, by omega⟩]
  outLen := fun _ => by dsimp [List.length]; omega

theorem sanity_hh2_witness_valid : SolvesIdentityHH hh2_witness := by
  intro xs hlen u hfreq
  cases xs with
  | nil => cases hlen
  | cons a rest =>
    cases rest with
    | nil => cases hlen
    | cons b tail =>
      cases tail with
      | cons _ _ => cases hlen
      | nil =>
        revert a b u hfreq
        decide

end DriveCurated.Batch251.DB1043
