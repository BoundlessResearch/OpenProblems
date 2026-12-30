/-!
# DB1022 — Optimal Single-Round Parallel Join Algorithm for General Full CQs on Heterogeneous Machines

Primary source:
  Simon Frisk and Paraschos Koutris (2025),
  "Parallel Query Processing with Heterogeneous Machines",
  28th International Conference on Database Theory (ICDT 2025), LIPIcs 328:27 / arXiv:2501.08896v2,
  Section 4 and Section 5 ("Different Cardinality Relations", Open Problem).
  URL: https://arxiv.org/abs/2501.08896

Verbatim open quote (`main.tex` L735):
  "For the general full CQ, creating an algorithm is challenging remains an open problem."
Immediately following sentence (`main.tex` L736):
  "The difficulty is that the lower bound in Theorem 12 might give a different edge packing u_c
   to each machine."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes all three mathematical defects in Batch 244 `Domain5_DatabasesDMIR.lean`:
    1. Models the true per-machine edge-packing lower bound `SatisfiesPerMachinePackingLB` from
       `theorem:DiffCardLowerBound` (`main.tex` L664-674), quantifying a separate fractional
       edge packing `u_c` per machine `c` (NOT a shared packing across all machines) together
       with rational `< 1` density so exact equality `∑_c (∏_e ...)^{u_{c,e}} = 1` at irrational
       roots is captured faithfully.
    2. Restores the exact Frisk-Koutris linear machine cost direction `g_c(N) = N / w_c`
       (`main.tex` L126, L658), where larger `w_c` denotes greater machine capacity (`N_c ≤ L * w_c`).
    3. Formalizes genuine single-round randomized MPC protocols `(sendMsg, localEval)` over matching
       (skew-free) databases (`main.tex` L147) requiring exact join recovery across all coins
       and weighted load `O(L * log n)` with high probability (`≥ 1 - 1/n`, `main.tex` L778),
       rather than hardcoding monotone hyperrectangle schedules with missing `share ≤ domSize`
       bounds.
  - Sanity theorem `db1022_sanity_witness` verifies both `SatisfiesPerMachinePackingLB` and an
    explicit optimal 1-round MPC protocol for the 1-variable 1-relation query `q(x) :- R(x)` on
    `n = 2, p = 1, w₀ = 1, m₀ = 1` at load `L = 1`.
-/

namespace DriveCurated.Batch244.DB1022

/-! ### Full Conjunctive Queries and Fractional Edge Packings -/

/-- A full conjunctive query `q(x₁, ..., x_k) :- S₁(y₁), ..., S_l(y_l)` without self-joins,
    where each atom is a nonempty duplicate-free list of query variables. -/
structure FullCQ where
  numVars : Nat
  varsPos : 1 ≤ numVars
  numRels : Nat
  relsPos : 1 ≤ numRels
  atomVars : Fin numRels → List (Fin numVars)
  atomsNonempty : ∀ e, atomVars e ≠ []
  atomsNodup : ∀ e, (atomVars e).Nodup

/-- A fractional edge packing `uNum / uDen` for query `Q`: for every variable `v`, the sum of
    weights of atoms containing `v` is at most `1`. -/
def IsValidEdgePacking (Q : FullCQ) (uDen : Nat) (uNum : Fin Q.numRels → Nat) : Prop :=
  1 ≤ uDen ∧
  ∀ v : Fin Q.numVars,
    ((List.finRange Q.numRels).filter (fun e => (Q.atomVars e).contains v)).foldl
      (fun acc e => acc + uNum e) 0 ≤ uDen

def sumFinNat : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + sumFinNat (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def prodFinNat : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 1
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ * prodFinNat (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Frisk–Koutris per-machine heterogeneous edge-packing lower bound (`main.tex` Eq. 672):
    target load `L = Lnum / Lden` satisfies the lower bound iff for every choice of per-machine
    fractional edge packings `(u_c)_{c ∈ [p]}`,
    `∑_{c ∈ [p]} ∏_{e ∈ [l]} (L * w_c / m_e)^{u_{c,e}} ≥ 1`, expressed equivalently via
    rational approximations `capNum c / capDen` reaching every `a / b < 1`. -/
def SatisfiesPerMachinePackingLB (Q : FullCQ) (p : Nat) (w : Fin p → Nat)
    (m : Fin Q.numRels → Nat) (Lnum Lden : Nat) : Prop :=
  ∀ (uDen : Nat) (uNum : Fin p → Fin Q.numRels → Nat),
    (∀ c : Fin p, IsValidEdgePacking Q uDen (uNum c)) →
    ∀ (a b : Nat), 1 ≤ b → a < b →
      ∃ (capDen : Nat) (capNum : Fin p → Nat),
        1 ≤ capDen ∧
        a * capDen ≤ b * sumFinNat capNum ∧
        ∀ c : Fin p,
          (capNum c) ^ uDen * prodFinNat (fun e => (m e * Lden) ^ (uNum c e)) ≤
          capDen ^ uDen * prodFinNat (fun e => (Lnum * w c) ^ (uNum c e))

/-! ### Matching Databases and Single-Round Heterogeneous MPC Protocols -/

def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

def listAt {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listAt xs n d

/-- Each relation `e` of a matching database over `[n]` has `m e` distinct tuples of length
    `(Q.atomVars e).length`, with each domain value appearing at most once in any coordinate
    position (`main.tex` L147). -/
def IsMatchingDB (Q : FullCQ) (n : Nat) (m : Fin Q.numRels → Nat)
    (R : Fin Q.numRels → List (List (Fin n))) : Prop :=
  ∀ e : Fin Q.numRels,
    (R e).Nodup ∧
    (R e).length = m e ∧
    (∀ tup ∈ R e, tup.length = (Q.atomVars e).length) ∧
    (∀ (pos : Nat) (v : Fin n),
      pos < (Q.atomVars e).length →
      ((R e).filter (fun tup => decide (listGet? tup pos = some v))).length ≤ 1)

/-- Full conjunctive query evaluation: `outTup ∈ Q(R)` iff `|outTup| = numVars` and projecting
    `outTup` onto each atom's variables yields a tuple in `R e`. -/
def MatchesFullCQ (Q : FullCQ) {n : Nat} (hn : 1 ≤ n)
    (R : Fin Q.numRels → List (List (Fin n))) (outTup : List (Fin n)) : Prop :=
  outTup.length = Q.numVars ∧
  ∀ e : Fin Q.numRels,
    (Q.atomVars e).map (fun v => listAt outTup v.val ⟨0, hn⟩) ∈ R e

/-- A single-round randomized MPC protocol over `p` machines and domain `[n]`:
    each machine `c` independently receives a bitstring `sendMsg coin c e (R e)` from each
    relation `R e`, then computes local candidate output tuples `localEval coin c msgs`. -/
structure OneRoundMPCProtocol (Q : FullCQ) (n p : Nat) where
  numCoins : Nat
  coinsPos : 1 ≤ numCoins
  sendMsg : Fin numCoins → Fin p → Fin Q.numRels → List (List (Fin n)) → List Bool
  localEval : Fin numCoins → Fin p → (Fin Q.numRels → List Bool) → List (List (Fin n))

def machineRecvBits {Q : FullCQ} {n p : Nat} (P : OneRoundMPCProtocol Q n p)
    (coin : Fin P.numCoins) (c : Fin p) (R : Fin Q.numRels → List (List (Fin n))) : Nat :=
  sumFinNat (fun e => (P.sendMsg coin c e (R e)).length)

/-- Every random coin choice yields exact CQ evaluation across all matching databases of sizes `m`. -/
def ProtocolExactOnMatching (Q : FullCQ) {n p : Nat} (hn : 1 ≤ n)
    (m : Fin Q.numRels → Nat) (P : OneRoundMPCProtocol Q n p) : Prop :=
  ∀ (R : Fin Q.numRels → List (List (Fin n))),
    IsMatchingDB Q n m R →
    ∀ (coin : Fin P.numCoins) (outTup : List (Fin n)),
      (∃ c : Fin p, outTup ∈ P.localEval coin c (fun e => P.sendMsg coin c e (R e))) ↔
      MatchesFullCQ Q hn R outTup

/-- On every matching database of sizes `m`, the maximum machine cost `N_c / w_c` is at most
    `C * (Lnum / Lden) * (log₂ n + 1)` with probability at least `1 - 1 / n`. -/
def ProtocolLoadWHP {Q : FullCQ} {n p : Nat} (w : Fin p → Nat)
    (m : Fin Q.numRels → Nat) (Lnum Lden C : Nat) (P : OneRoundMPCProtocol Q n p) : Prop :=
  ∀ (R : Fin Q.numRels → List (List (Fin n))),
    IsMatchingDB Q n m R →
    let goodCoins :=
      ((List.finRange P.numCoins).filter (fun coin =>
        (List.finRange p).all (fun c =>
          decide (machineRecvBits P coin c R * Lden ≤ C * Lnum * (Nat.log2 n + 1) * w c)))).length
    (n - 1) * P.numCoins ≤ n * goodCoins

/--
**DB1022 (`arXiv:2501.08896v2`, Section 5):**
For every full conjunctive query `Q`, does there exist a constant `C ≥ 1` such that for all
domain sizes `n ≥ 2`, heterogeneous machine capacities `w_c ≥ 1`, relation cardinalities `m_e`
(`m_e ≤ n`, and `2 * m_e ≤ n` for arity-1 atoms per `main.tex` L147), and every target load
`L = Lnum / Lden` satisfying the Frisk–Koutris per-machine edge-packing lower bound, there
exists a single-round randomized MPC protocol computing `Q` exactly on all matching databases of
cardinalities `m` with weighted load `O(L * log n)` with high probability (`≥ 1 - 1 / n`)?
-/
def HeteroMPCGeneralFullCQOptimal : Prop :=
  ∀ Q : FullCQ,
    ∃ C : Nat, 1 ≤ C ∧
      ∀ (n p : Nat) (hn : 2 ≤ n), 1 ≤ p →
        ∀ (w : Fin p → Nat) (m : Fin Q.numRels → Nat) (Lnum Lden : Nat),
          (∀ c, 1 ≤ w c) →
          (∀ e, 1 ≤ m e ∧ m e ≤ n) →
          (∀ e, (Q.atomVars e).length = 1 → 2 * m e ≤ n) →
          1 ≤ Lnum → 1 ≤ Lden →
          SatisfiesPerMachinePackingLB Q p w m Lnum Lden →
          ∃ P : OneRoundMPCProtocol Q n p,
            ProtocolExactOnMatching Q (Nat.le_trans (by decide) hn) m P ∧
            ProtocolLoadWHP w m Lnum Lden C P

/-! ### Non-Vacuity Sanity Witness -/

private abbrev sanityCQ : FullCQ where
  numVars := 1
  varsPos := by decide
  numRels := 1
  relsPos := by decide
  atomVars := fun _ => [⟨0, by decide⟩]
  atomsNonempty := fun _ => by simp
  atomsNodup := fun _ => by simp

private theorem finRange_one : List.finRange 1 = [⟨0, by decide⟩] := by decide

private theorem pow_le_pow_nat {x y : Nat} (h : x ≤ y) : ∀ k : Nat, x ^ k ≤ y ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (pow_le_pow_nat h k) h

private abbrev sanityProtocol : OneRoundMPCProtocol sanityCQ 2 1 where
  numCoins := 1
  coinsPos := by decide
  sendMsg := fun _ _ _ rel =>
    match rel with
    | [[x]] => [decide (x.val = 1)]
    | _ => []
  localEval := fun _ _ msgs =>
    match msgs ⟨0, by decide⟩ with
    | [b] => [[if b then ⟨1, by decide⟩ else ⟨0, by decide⟩]]
    | _ => []

/-- Sanity witness for DB1022: on the 1-variable 1-relation query `q(x) :- R(x)` with
    `n = 2, p = 1, w₀ = 1, m₀ = 1, L = 1`, `SatisfiesPerMachinePackingLB` holds and
    `sanityProtocol` achieves exact evaluation and load `≤ 1 * 1 * (log₂ 2 + 1) * 1`. -/
theorem db1022_sanity_witness :
    SatisfiesPerMachinePackingLB sanityCQ 1 (fun _ => 1) (fun _ => 1) 1 1 ∧
    ProtocolExactOnMatching sanityCQ (by decide) (fun _ => 1) sanityProtocol ∧
    ProtocolLoadWHP (fun _ => 1) (fun _ => 1) 1 1 1 sanityProtocol := by
  refine ⟨?_, ?_, ?_⟩
  · intro uDen _ _ a b hb hab
    refine ⟨b, (fun _ => a), hb, ?_, ?_⟩
    · simp only [sumFinNat, Nat.add_zero]
      exact Nat.le_of_eq (Nat.mul_comm a b)
    · intro _
      have hpow : a ^ uDen ≤ b ^ uDen := pow_le_pow_nat (Nat.le_of_lt hab) uDen
      dsimp only [prodFinNat]
      simp only [Nat.mul_one, Nat.one_pow]
      exact hpow
  · intro R hR _ outTup
    have hR0 := hR ⟨0, by decide⟩
    rcases hR0 with ⟨_, hlen, htupLen, _⟩
    cases hrel : R ⟨0, by decide⟩ with
    | nil => rw [hrel] at hlen; simp at hlen
    | cons t rest =>
        rw [hrel] at hlen
        cases rest with
        | cons _ _ => simp at hlen
        | nil =>
            have htlen : t.length = 1 := htupLen t (by rw [hrel]; simp)
            cases t with
            | nil => simp at htlen
            | cons x restT =>
                cases restT with
                | cons _ _ => simp at htlen
                | nil =>
                    have hxv : x.val < 2 := x.isLt
                    constructor
                    · rintro ⟨c, hc⟩
                      have hc0 : c = ⟨0, by decide⟩ := Fin.ext (by omega)
                      subst hc0
                      dsimp only [sanityProtocol] at hc
                      rw [hrel] at hc
                      dsimp only at hc
                      by_cases hx1 : x.val = 1
                      · have hx : x = ⟨1, by decide⟩ := Fin.ext hx1
                        subst hx
                        have hdec : ([[if decide ((⟨1, by decide⟩ : Fin 2).val = 1) then ⟨1, by decide⟩ else ⟨0, by decide⟩]] :
                            List (List (Fin 2))) = [[⟨1, by decide⟩]] := by decide
                        rw [hdec] at hc
                        simp only [List.mem_singleton] at hc
                        subst hc
                        refine ⟨rfl, fun e => ?_⟩
                        rcases e with ⟨_ | k, hk⟩
                        · rw [hrel]
                          exact List.Mem.head _
                        · change k + 1 < 1 at hk
                          omega
                      · have hx0 : x.val = 0 := by omega
                        have hx : x = ⟨0, by decide⟩ := Fin.ext hx0
                        subst hx
                        have hdec : ([[if decide ((⟨0, by decide⟩ : Fin 2).val = 1) then ⟨1, by decide⟩ else ⟨0, by decide⟩]] :
                            List (List (Fin 2))) = [[⟨0, by decide⟩]] := by decide
                        rw [hdec] at hc
                        simp only [List.mem_singleton] at hc
                        subst hc
                        refine ⟨rfl, fun e => ?_⟩
                        rcases e with ⟨_ | k, hk⟩
                        · rw [hrel]
                          exact List.Mem.head _
                        · change k + 1 < 1 at hk
                          omega
                    · rintro ⟨houtLen, hmem⟩
                      have hm0 := hmem ⟨0, by decide⟩
                      rw [hrel] at hm0
                      dsimp only [sanityCQ] at hm0
                      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm0
                      change outTup.length = 1 at houtLen
                      cases outTup with
                      | nil => simp at houtLen
                      | cons y ys =>
                          cases ys with
                          | cons _ _ => simp at houtLen
                          | nil =>
                              dsimp only [listAt] at hm0
                              injection hm0 with hy _
                              rw [hy]
                              refine ⟨⟨0, by decide⟩, ?_⟩
                              dsimp only [sanityProtocol]
                              rw [hrel]
                              dsimp only
                              by_cases hx1 : x.val = 1
                              · have hx : x = ⟨1, by decide⟩ := Fin.ext hx1
                                subst hx
                                have hdec : ([[if decide ((⟨1, by decide⟩ : Fin 2).val = 1) then ⟨1, by decide⟩ else ⟨0, by decide⟩]] :
                                    List (List (Fin 2))) = [[⟨1, by decide⟩]] := by decide
                                rw [hdec]
                                simp
                              · have hx0 : x.val = 0 := by omega
                                have hx : x = ⟨0, by decide⟩ := Fin.ext hx0
                                subst hx
                                have hdec : ([[if decide ((⟨0, by decide⟩ : Fin 2).val = 1) then ⟨1, by decide⟩ else ⟨0, by decide⟩]] :
                                    List (List (Fin 2))) = [[⟨0, by decide⟩]] := by decide
                                rw [hdec]
                                simp
  · intro R hR
    have hR0 := hR ⟨0, by decide⟩
    rcases hR0 with ⟨_, hlen, htupLen, _⟩
    cases hrel : R ⟨0, by decide⟩ with
    | nil => rw [hrel] at hlen; simp at hlen
    | cons t rest =>
        rw [hrel] at hlen
        cases rest with
        | cons _ _ => simp at hlen
        | nil =>
            have htlen : t.length = 1 := htupLen t (by rw [hrel]; simp)
            cases t with
            | nil => simp at htlen
            | cons x restT =>
                cases restT with
                | cons _ _ => simp at htlen
                | nil =>
                    dsimp only [machineRecvBits, sanityProtocol, sumFinNat]
                    simp only [finRange_one, hrel, List.all_cons, List.all_nil, Bool.and_true]
                    have hlg : Nat.log2 2 = 1 := by decide
                    simp [hlg]

end DriveCurated.Batch244.DB1022
