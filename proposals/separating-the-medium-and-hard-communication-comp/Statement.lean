/-!
ID626 - Separating the Medium and Hard Communication Complexity Classes in Additive Cake Cutting

Primary source:
  Simina Brânzei and Noam Nisan (2018),
  Communication Complexity of Cake Cutting,
  EC 2019 / arXiv:1709.09876v2 [cs.GT] (August 19, 2018),
  Abstract and Section 1.1 (Hard vs. Medium classes).
  URL: https://arxiv.org/abs/1709.09876

Follow-up developments (2023-2026):
  - Alexandros Hollender and Aviad Rubinstein (FOCS 2023 / JACM 2025, arXiv:2311.02075v2)
    proved a polynomial communication lower bound for 4 players with non-monotone
    valuations, while also placing 4 monotone/additive players (connected epsilon-envy-free)
    into the polylogarithmic medium class (O(log^2(1/eps)) communication).
  - Simon Mackenzie and Mashbat Suzuki (arXiv:2611.20890v2, Nov 2026) and
    Aris Filos-Ratsikas, Alexandros Hollender, Mohamad Latifian, and Giannis Tyrovolas
    (arXiv:2611.33149v1, Nov 2026) resolved 5 monotone/additive players in polylog(1/eps)
    queries; Mackenzie and Suzuki also proved Omega(eps^(-1/3)) Robertson-Webb query
    hardness for n >= 7 additive players, without proving a communication lower bound.

Verbatim open quote (cake_comm.tex L93, Abstract):
  Our main open problem is to separate the hard from the medium classes.
Section 1.1 (cake_comm.tex L409-420):
  The main open problem left by this paper is to prove a separation between the medium
  class and the hard class. I.e., to prove a super-logarithmic lower bound on the
  communication complexity of some fairness criteria. ... Natural candidates for such
  problems are those that have no known protocols for them:
  1. An epsilon-perfect allocation among n >= 3 players and any (bounded) number of cuts.
  2. A connected epsilon-envy-free allocation among n >= 4 players
  (narrowed to n >= 6 after Hollender-Rubinstein 2023 and Mackenzie-Suzuki 2026).

Formalization notes:
  - Zero-import standalone Lean 4 v4.36.0 formalization.
  - Fixes all defects in Batch 215 Interdisciplinary.lean:
    1. Replaces indivisible goods with exact divisible [0,1] cake allocations specified by
       sorted rational cuts 0 <= c_1 <= ... <= c_C <= 1 and interval ownership.
    2. Represents normalized additive bounded-density valuations via piecewise-constant
       rational grid densities GridVal M S D (total mass 1, density <= D everywhere),
       which by Branzei-Nisan Lemma 3 / Lemma 5 match continuous bounded-density additive
       valuations in communication complexity up to O(1/eps) grid refinement.
    3. Formalizes genuine private-input multiparty communication protocol trees DetCommProto
       and public-coin randomized protocols RandCommProto, where each branch node inspects
       only the designated speaker's own private valuation GridVal M S D.
    4. States SeparateHardFromMediumAdditive as the open separation between the
       polylogarithmic medium class and the two surviving additive hard candidates:
       epsilon-perfection for n >= 3 players with bounded cuts C, and connected
       epsilon-envy-freeness for n >= 6 players.
  - Non-vacuity sanity theorem id626_sanity_witness constructs an explicit 1-bit
    2-player connected exact-envy-free protocol and verifies its correctness and bit budget.
-/

namespace DriveCurated.Batch215.ID626

/-! ### Finite Sums and Exact Rational Arithmetic on [0, 1] -/

def sumFinNat : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + sumFinNat (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def sumLt (k m : Nat) (f : Fin m → Nat) : Nat :=
  sumFinNat (fun j : Fin m => if j.val < k then f j else 0)

/-- An exact rational number `num / den` in `[0, 1]`. -/
structure Rat01 where
  num : Nat
  den : Nat
  denPos : 1 ≤ den
  leOne : num ≤ den

abbrev Rat01.le (a b : Rat01) : Prop :=
  a.num * b.den ≤ b.num * a.den

def Rat01.zero : Rat01 where
  num := 0
  den := 1
  denPos := by decide
  leOne := by decide

def Rat01.one : Rat01 where
  num := 1
  den := 1
  denPos := by decide
  leOne := by decide

/-- An exact nonnegative rational fraction `num / den` (`den ≥ 1`). -/
structure RatPair where
  num : Nat
  den : Nat
  denPos : 1 ≤ den

def ratAdd (x y : RatPair) : RatPair where
  num := x.num * y.den + y.num * x.den
  den := x.den * y.den
  denPos := Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul x.denPos y.denPos)

/-! ### Normalized Additive Bounded-Density Cake Valuations (`cake_comm.tex` Sec. 2 & Lemma 3) -/

/-- Piecewise-constant normalized additive cake valuation on `M` equal subintervals of `[0, 1]`,
    with step value `binWeight j / (M * S)` and constant density `binWeight j / S ≤ D` on bin `j`. -/
structure GridVal (M S D : Nat) where
  binWeight : Fin M → Nat
  normalized : sumFinNat binWeight = M * S
  densityBounded : ∀ j : Fin M, binWeight j ≤ D * S

/-- Numerator of the cumulative valuation `v([0, x])` over denominator `M * S * x.den`. -/
def cdfNum {M S D : Nat} (v : GridVal M S D) (x : Rat01) : Nat :=
  let k := (M * x.num) / x.den
  let rem := (M * x.num) % x.den
  x.den * sumLt k M v.binWeight +
    rem * (if h : k < M then v.binWeight ⟨k, h⟩ else 0)

/-- Exact rational valuation `v([a, b])` for `a ≤ b` in `[0, 1]`. -/
def intervalVal {M S D : Nat} (hM : 1 ≤ M) (hS : 1 ≤ S)
    (v : GridVal M S D) (a b : Rat01) : RatPair where
  num := cdfNum v b * a.den - cdfNum v a * b.den
  den := M * S * a.den * b.den
  denPos :=
    Nat.le_trans (by decide : 1 ≤ 1 * 1 * 1 * 1)
      (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul hM hS) a.denPos)
        b.denPos)

/-! ### Bounded-Cut Cake Allocations and Fairness Criteria -/

def pointAt {C : Nat} (cuts : Fin C → Rat01) (k : Nat) : Rat01 :=
  if k = 0 then Rat01.zero
  else if h : k - 1 < C then cuts ⟨k - 1, h⟩
  else Rat01.one

/-- A partition of `[0, 1]` using at most `C` sorted cut points `0 = c_0 ≤ c_1 ≤ ... ≤ c_C ≤ 1`
    and an assignment `owner` mapping each of the `C + 1` intervals `[c_k, c_{k+1}]` to a player. -/
structure CutAlloc (C n : Nat) where
  cuts : Fin C → Rat01
  cutsSorted : ∀ k : Fin (C + 1), Rat01.le (pointAt cuts k.val) (pointAt cuts (k.val + 1))
  owner : Fin (C + 1) → Fin n

def sumPieceAux {M S D C n : Nat} (hM : 1 ≤ M) (hS : 1 ≤ S)
    (v : GridVal M S D) (A : CutAlloc C n) (j : Fin n) : Nat → RatPair
  | 0 => ⟨0, 1, Nat.le_refl 1⟩
  | k + 1 =>
      let rest := sumPieceAux hM hS v A j k
      if h : k < C + 1 then
        if A.owner ⟨k, h⟩ = j then
          ratAdd rest (intervalVal hM hS v (pointAt A.cuts k) (pointAt A.cuts (k + 1)))
        else rest
      else rest

/-- Total value `v(A_j)` assigned by `v` to player `j`'s bundle in allocation `A`. -/
def pieceValue {M S D C n : Nat} (hM : 1 ≤ M) (hS : 1 ≤ S)
    (v : GridVal M S D) (A : CutAlloc C n) (j : Fin n) : RatPair :=
  sumPieceAux hM hS v A j (C + 1)

/-- Each player receives at most one contiguous interval block of the partition (`connected` piece). -/
def CutAlloc.IsConnected {C n : Nat} (A : CutAlloc C n) : Prop :=
  ∀ (i : Fin n) (k1 k2 k3 : Fin (C + 1)),
    k1.val ≤ k2.val → k2.val ≤ k3.val →
    A.owner k1 = i → A.owner k3 = i → A.owner k2 = i

/-- `A` is `(epsNum / epsDen)`-perfect: `|v_i(A_j) - 1/n| ≤ epsNum / epsDen` for all `i, j`. -/
def IsEpsPerfect {M S D C n : Nat} (hM : 1 ≤ M) (hS : 1 ≤ S)
    (epsNum epsDen : Nat) (v : Fin n → GridVal M S D) (A : CutAlloc C n) : Prop :=
  ∀ i j : Fin n,
    let val := pieceValue hM hS (v i) A j
    n * epsDen * val.num ≤ val.den * epsDen + n * val.den * epsNum ∧
    val.den * epsDen ≤ n * epsDen * val.num + n * val.den * epsNum

/-- `A` is `(epsNum / epsDen)`-envy-free: `v_i(A_j) ≤ v_i(A_i) + epsNum / epsDen` for all `i, j`. -/
def IsEpsEnvyFree {M S D C n : Nat} (hM : 1 ≤ M) (hS : 1 ≤ S)
    (epsNum epsDen : Nat) (v : Fin n → GridVal M S D) (A : CutAlloc C n) : Prop :=
  ∀ i j : Fin n,
    let own := pieceValue hM hS (v i) A i
    let other := pieceValue hM hS (v i) A j
    other.num * own.den * epsDen ≤ own.num * other.den * epsDen + own.den * other.den * epsNum

/-! ### Multiparty Blackboard Communication Protocols and Complexity Classes -/

/-- Deterministic `n`-party communication protocol tree: at each internal node, a single
    `speaker` sends 1 bit computed solely from its own private valuation `v speaker`. -/
inductive DetCommProto (n M S D C : Nat) where
  | leaf (alloc : CutAlloc C n)
  | send (speaker : Fin n) (msg : GridVal M S D → Bool)
      (onFalse onTrue : DetCommProto n M S D C)

/-- Worst-case total bits communicated by deterministic protocol `P`. -/
def DetCommProto.commBits {n M S D C : Nat} : DetCommProto n M S D C → Nat
  | .leaf _ => 0
  | .send _ _ l r => 1 + max l.commBits r.commBits

/-- Outcome allocation of deterministic protocol `P` on private valuation profile `v`. -/
def DetCommProto.eval {n M S D C : Nat} :
    DetCommProto n M S D C → (Fin n → GridVal M S D) → CutAlloc C n
  | .leaf alloc, _ => alloc
  | .send speaker msg l r, v => if msg (v speaker) then r.eval v else l.eval v

/-- Public-coin randomized `n`-party communication protocol over `numCoins ≥ 1` coin outcomes. -/
structure RandCommProto (n M S D C : Nat) where
  numCoins : Nat
  coinsPos : 1 ≤ numCoins
  branch : Fin numCoins → DetCommProto n M S D C

/-- A cake-cutting problem belongs to Branzei-Nisan's `medium` class if it admits randomized
    protocols achieving error at most `1/3` with total communication `O((log(1/eps))^k)`
    uniformly across all grid resolutions `(M, S)`. -/
def InMediumClass (n C D : Nat)
    (Fair : (M S : Nat) → 1 ≤ M → 1 ≤ S → Nat → (Fin n → GridVal M S D) → CutAlloc C n → Prop) :
    Prop :=
  ∃ (k A : Nat), 1 ≤ A ∧
    ∀ (epsDen : Nat), 2 ≤ epsDen →
      ∀ (M S : Nat) (hM : 1 ≤ M) (hS : 1 ≤ S),
        ∃ P : RandCommProto n M S D C,
          (∀ r : Fin P.numCoins, (P.branch r).commBits ≤ A * (Nat.log2 epsDen + 1) ^ k) ∧
          ∀ (v : Fin n → GridVal M S D),
            ∃ goodCoins : List (Fin P.numCoins),
              goodCoins.Nodup ∧
              2 * P.numCoins ≤ 3 * goodCoins.length ∧
              ∀ r ∈ goodCoins, Fair M S hM hS epsDen v ((P.branch r).eval v)

/--
**Open Problem ID626 (`arXiv:1709.09876v2`, Abstract & Section 1.1, updated for 2023-2026 results):**
Separate Branzei and Nisan's `hard` class from the `medium` (`polylog(1/eps)` communication)
class for normalized additive bounded-density valuations: at least one of the two surviving
hard additive candidates—`(1/eps)`-perfect allocation among `n ≥ 3` players with any bounded
cut count `C`, or connected `(1/eps)`-envy-free allocation among `n ≥ 6` players—lies outside
the `medium` class (no randomized `polylog(1/eps)`-bit communication protocol solves it).
-/
def SeparateHardFromMediumAdditive : Prop :=
  (∃ n D : Nat, 3 ≤ n ∧ 2 ≤ D ∧
    ∀ C : Nat,
      ¬ InMediumClass n C D
          (fun _M _S hM hS epsDen v A =>
            IsEpsPerfect hM hS 1 epsDen v A)) ∨
  (∃ n D : Nat, 6 ≤ n ∧ 2 ≤ D ∧
    ¬ InMediumClass n (n - 1) D
        (fun _M _S hM hS epsDen v A =>
          A.IsConnected ∧ IsEpsEnvyFree hM hS 1 epsDen v A))

/-! ### Non-Vacuity Sanity Witnesses -/

private theorem fin2_cases {P : Fin 2 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ x : Fin 2, P x := by
  intro x
  rcases x with ⟨_ | _ | m, hm⟩
  · exact h0
  · exact h1
  · omega

private theorem fin2_forall2 {P : Fin 2 → Fin 2 → Prop}
    (h00 : P ⟨0, by decide⟩ ⟨0, by decide⟩)
    (h01 : P ⟨0, by decide⟩ ⟨1, by decide⟩)
    (h10 : P ⟨1, by decide⟩ ⟨0, by decide⟩)
    (h11 : P ⟨1, by decide⟩ ⟨1, by decide⟩) :
    ∀ u v : Fin 2, P u v := by
  refine fin2_cases ?_ ?_
  · exact fin2_cases h00 h01
  · exact fin2_cases h10 h11

private abbrev halfRat : Rat01 where
  num := 1
  den := 2
  denPos := by decide
  leOne := by decide

private abbrev hM2 : 1 ≤ 2 := by decide
private abbrev hS1 : 1 ≤ 1 := by decide

private def sanityV0 : GridVal 2 1 2 where
  binWeight := fun _ => 1
  normalized := rfl
  densityBounded := fin2_cases (by decide) (by decide)

private def sanityV1 : GridVal 2 1 2 where
  binWeight := fun j => if j.val == 0 then 2 else 0
  normalized := rfl
  densityBounded := fin2_cases (by decide) (by decide)

private abbrev prof01 : Fin 2 → GridVal 2 1 2 :=
  fun i => if i.val == 0 then sanityV0 else sanityV1

private abbrev prof10 : Fin 2 → GridVal 2 1 2 :=
  fun i => if i.val == 0 then sanityV1 else sanityV0

private def sanityAlloc : CutAlloc 1 2 where
  cuts := fun _ => halfRat
  cutsSorted := fin2_cases
    (by exact (by decide : 0 * 2 ≤ 1 * 1))
    (by exact (by decide : 1 * 1 ≤ 1 * 2))
  owner := fun k => if k.val == 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

private def sanityAllocSwapped : CutAlloc 1 2 where
  cuts := fun _ => halfRat
  cutsSorted := fin2_cases
    (by exact (by decide : 0 * 2 ≤ 1 * 1))
    (by exact (by decide : 1 * 1 ≤ 1 * 2))
  owner := fun k => if k.val == 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩

private def sanityProto1 : DetCommProto 2 2 1 2 1 :=
  .send ⟨0, by decide⟩ (fun v0 => v0.binWeight ⟨0, by decide⟩ == 2)
    (.leaf sanityAlloc)
    (.leaf sanityAllocSwapped)

private theorem sanityAlloc_connected : sanityAlloc.IsConnected := by
  intro i k1 k2 k3 h12 h23 hk1 hk3
  have h1 : k1.val < 2 := k1.isLt
  have h2 : k2.val < 2 := k2.isLt
  have h3 : k3.val < 2 := k3.isLt
  have hEq : k2 = k1 ∨ k2 = k3 := by
    by_cases h12eq : k2.val = k1.val
    · exact Or.inl (Fin.ext h12eq)
    · exact Or.inr (Fin.ext (by omega))
  rcases hEq with rfl | rfl <;> assumption

private theorem sanityAllocSwapped_connected : sanityAllocSwapped.IsConnected := by
  intro i k1 k2 k3 h12 h23 hk1 hk3
  have h1 : k1.val < 2 := k1.isLt
  have h2 : k2.val < 2 := k2.isLt
  have h3 : k3.val < 2 := k3.isLt
  have hEq : k2 = k1 ∨ k2 = k3 := by
    by_cases h12eq : k2.val = k1.val
    · exact Or.inl (Fin.ext h12eq)
    · exact Or.inr (Fin.ext (by omega))
  rcases hEq with rfl | rfl <;> assumption

/-- Sanity check: `sanityProto1` uses exactly 1 bit of communication (`commBits = 1`) and,
    via its 1-bit message from player 0, produces connected exact-envy-free (`0`-envy, hence
    `1/epsDen`-envy-free for all `epsDen`) allocations on both `(sanityV0, sanityV1)` and
    `(sanityV1, sanityV0)`. -/
theorem id626_sanity_witness (epsDen : Nat) :
    sanityProto1.commBits = 1 ∧
    (sanityProto1.eval prof01).IsConnected ∧
    IsEpsEnvyFree hM2 hS1 1 epsDen prof01 (sanityProto1.eval prof01) ∧
    (sanityProto1.eval prof10).IsConnected ∧
    IsEpsEnvyFree hM2 hS1 1 epsDen prof10 (sanityProto1.eval prof10) := by
  have hev01 : sanityProto1.eval prof01 = sanityAlloc := rfl
  have hev10 : sanityProto1.eval prof10 = sanityAllocSwapped := rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [hev01]
    exact sanityAlloc_connected
  · rw [hev01]
    refine fin2_forall2 ?_ ?_ ?_ ?_
    · dsimp only
      have hn : (pieceValue hM2 hS1 (prof01 ⟨0, by decide⟩) sanityAlloc ⟨0, by decide⟩).num = 2 := rfl
      have hd : (pieceValue hM2 hS1 (prof01 ⟨0, by decide⟩) sanityAlloc ⟨0, by decide⟩).den = 4 := rfl
      rw [hn, hd]
      omega
    · dsimp only
      have hn0 : (pieceValue hM2 hS1 (prof01 ⟨0, by decide⟩) sanityAlloc ⟨0, by decide⟩).num = 2 := rfl
      have hd0 : (pieceValue hM2 hS1 (prof01 ⟨0, by decide⟩) sanityAlloc ⟨0, by decide⟩).den = 4 := rfl
      have hn1 : (pieceValue hM2 hS1 (prof01 ⟨0, by decide⟩) sanityAlloc ⟨1, by decide⟩).num = 2 := rfl
      have hd1 : (pieceValue hM2 hS1 (prof01 ⟨0, by decide⟩) sanityAlloc ⟨1, by decide⟩).den = 4 := rfl
      rw [hn0, hd0, hn1, hd1]
      omega
    · dsimp only
      have hn0 : (pieceValue hM2 hS1 (prof01 ⟨1, by decide⟩) sanityAlloc ⟨0, by decide⟩).num = 0 := rfl
      have hd0 : (pieceValue hM2 hS1 (prof01 ⟨1, by decide⟩) sanityAlloc ⟨0, by decide⟩).den = 4 := rfl
      have hn1 : (pieceValue hM2 hS1 (prof01 ⟨1, by decide⟩) sanityAlloc ⟨1, by decide⟩).num = 4 := rfl
      have hd1 : (pieceValue hM2 hS1 (prof01 ⟨1, by decide⟩) sanityAlloc ⟨1, by decide⟩).den = 4 := rfl
      rw [hn0, hd0, hn1, hd1]
      omega
    · dsimp only
      have hn : (pieceValue hM2 hS1 (prof01 ⟨1, by decide⟩) sanityAlloc ⟨1, by decide⟩).num = 4 := rfl
      have hd : (pieceValue hM2 hS1 (prof01 ⟨1, by decide⟩) sanityAlloc ⟨1, by decide⟩).den = 4 := rfl
      rw [hn, hd]
      omega
  · rw [hev10]
    exact sanityAllocSwapped_connected
  · rw [hev10]
    refine fin2_forall2 ?_ ?_ ?_ ?_
    · dsimp only
      have hn : (pieceValue hM2 hS1 (prof10 ⟨0, by decide⟩) sanityAllocSwapped ⟨0, by decide⟩).num = 4 := rfl
      have hd : (pieceValue hM2 hS1 (prof10 ⟨0, by decide⟩) sanityAllocSwapped ⟨0, by decide⟩).den = 4 := rfl
      rw [hn, hd]
      omega
    · dsimp only
      have hn0 : (pieceValue hM2 hS1 (prof10 ⟨0, by decide⟩) sanityAllocSwapped ⟨0, by decide⟩).num = 4 := rfl
      have hd0 : (pieceValue hM2 hS1 (prof10 ⟨0, by decide⟩) sanityAllocSwapped ⟨0, by decide⟩).den = 4 := rfl
      have hn1 : (pieceValue hM2 hS1 (prof10 ⟨0, by decide⟩) sanityAllocSwapped ⟨1, by decide⟩).num = 0 := rfl
      have hd1 : (pieceValue hM2 hS1 (prof10 ⟨0, by decide⟩) sanityAllocSwapped ⟨1, by decide⟩).den = 4 := rfl
      rw [hn0, hd0, hn1, hd1]
      omega
    · dsimp only
      have hn0 : (pieceValue hM2 hS1 (prof10 ⟨1, by decide⟩) sanityAllocSwapped ⟨0, by decide⟩).num = 2 := rfl
      have hd0 : (pieceValue hM2 hS1 (prof10 ⟨1, by decide⟩) sanityAllocSwapped ⟨0, by decide⟩).den = 4 := rfl
      have hn1 : (pieceValue hM2 hS1 (prof10 ⟨1, by decide⟩) sanityAllocSwapped ⟨1, by decide⟩).num = 2 := rfl
      have hd1 : (pieceValue hM2 hS1 (prof10 ⟨1, by decide⟩) sanityAllocSwapped ⟨1, by decide⟩).den = 4 := rfl
      rw [hn0, hd0, hn1, hd1]
      omega
    · dsimp only
      have hn : (pieceValue hM2 hS1 (prof10 ⟨1, by decide⟩) sanityAllocSwapped ⟨1, by decide⟩).num = 2 := rfl
      have hd : (pieceValue hM2 hS1 (prof10 ⟨1, by decide⟩) sanityAllocSwapped ⟨1, by decide⟩).den = 4 := rfl
      rw [hn, hd]
      omega

end DriveCurated.Batch215.ID626
