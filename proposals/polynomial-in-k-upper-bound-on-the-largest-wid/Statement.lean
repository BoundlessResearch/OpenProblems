import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TC1234 — Polynomial Upper Bound on the Width of `k`-Chain Configurations

Primary source:
  Yang Cao, Haoran Qi, and Hanzhi Wang (2026),
  "Directed k-Disjoint Shortest Paths in Polynomial Time",
  arXiv:2611.34013v1 [cs.DS] (November 2026), Section 11, Question 11.2 (and Section 5).
  URL: https://arxiv.org/abs/2611.34013

Verbatim open quote (`11_open_problems.tex` L13):
  "Question 11.2. Is the largest width of a configuration with k chains bounded by a
   polynomial in k?"
Immediately following sentence (`11_open_problems.tex` L16):
  "In our bound (Theorem 5.8), the cuts cost polynomially many stored vertices per level of
   the induction, and the doubly exponential size of g comes from the number of levels,
   which is bounded by the packing number (Lemma 6.7)."

Follow-up check:
  Neither Amiri (`arXiv:2611.36595v1`, Nov 2026) nor Lochet–Ramanujan–Saurabh
  (`arXiv:2611.36548v1`, Nov 2026) resolves Question 11.2, as both solve `k`-DSP via
  guillotine cuts rather than bounding configuration width.

Formalization notes:
  - Standalone Lean 4 `v4.36.0` + Mathlib formalization over real potentials `π₁, ..., π_k ∈ ℝ`
    (`05_configurations.tex` Definition 5.3).
  - Fixes the fatal provably-false `k = 3` bug in Batch 244 `Domain6_TheoryCS.lean`:
    1. Models pair coordinates `π_{lj}(v) = π_l(v) - π_j(v)` (`03_preliminaries.tex` L63) and
       the exact pair order `preceq l u v` (`05_configurations.tex` Definition 5.1) with tie-breaking
       on `π₁` (`⟨0, hk⟩`).
    2. Defines `Configuration k` as a finite vertex set `Fin n` partitioned into `k` strictly
       `preceq_l`-increasing chains with no two vertices on the same chain tied (`Def 5.3`).
    3. Formalizes the exact enclosing lower/upper bounds `[p*, q*]` (`05_configurations.tex`
       Eq. 85–95) and both demands of Definition 5.5 (`NeighbourDemandMet` for `N(v)` and
       `ChainDemandMet` requiring either `p* = q* ∈ Q` or two consecutive vertices of `[p*, q*]`
       in `Q`), replacing `Domain6`'s broken unbounded `[a, b]` universal requirement.
    4. Defines order width via `HeldBounded` without noncomputable cardinality wrappers.
  - Sanity theorem `tc1234_sanity_witness` proves existence of a 2-chain configuration with a
    genuinely held vertex under a proper prefix and total order width at most `1`.
-/

namespace DriveCurated.Batch244.TC1234

def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

/-! ### Pair Coordinates, Order, and Configurations (`03_preliminaries.tex`, `05_configurations.tex`) -/

/-- Pair coordinate `π_{lj}(v) = π_l(v) - π_j(v)` (`03_preliminaries.tex` L63). -/
def pairCoord {n k : Nat} (pot : Fin n → Fin k → ℝ) (l j : Fin k) (v : Fin n) : ℝ :=
  pot v l - pot v j

/-- Order `u ⪯_l v` of pair `l` (`05_configurations.tex` Definition 5.1):
    `π_{lj}(u) ≤ π_{lj}(v)` for all `j ≠ l`, breaking ties on `π₁` (`⟨0, hk⟩`). -/
def preceq {n k : Nat} (hk : 1 ≤ k) (pot : Fin n → Fin k → ℝ) (l : Fin k) (u v : Fin n) : Prop :=
  (∀ j : Fin k, j ≠ l → pairCoord pot l j u ≤ pairCoord pot l j v) ∧
  ((∀ j : Fin k, j ≠ l → pairCoord pot l j u = pairCoord pot l j v) →
    pot u ⟨0, hk⟩ ≤ pot v ⟨0, hk⟩)

/-- A configuration with `k` chains over `n` vertices (`05_configurations.tex` Definition 5.3):
    each chain `chains l` is strictly increasing in `preceq l` with no two tied vertices,
    and `chains 0, ..., chains (k - 1)` partition `Fin n`. -/
structure Configuration (k : Nat) (hk : 1 ≤ k) where
  n : Nat
  pot : Fin n → Fin k → ℝ
  chains : Fin k → List (Fin n)
  chainsNodup : ∀ l : Fin k, (chains l).Nodup
  chainsDisjoint : ∀ i j : Fin k, i ≠ j → ∀ v : Fin n, v ∈ chains i → v ∉ chains j
  chainsCover : ∀ v : Fin n, ∃ l : Fin k, v ∈ chains l
  chainStrict : ∀ l : Fin k,
    List.Pairwise (fun u v => preceq hk pot l u v ∧ pot u ≠ pot v) (chains l)

/-! ### Neighbours, Enclosing Bounds `[p*, q*]`, Demands, and Width (`05_configurations.tex` Def 5.5) -/

/-- `a` immediately precedes `b` in list `xs`. -/
def AdjacentIn {α : Type} : α → α → List α → Prop
  | _, _, [] => False
  | _, _, [_] => False
  | a, b, x :: y :: rest => (a = x ∧ b = y) ∨ AdjacentIn a b (y :: rest)

/-- `w` is a chain neighbour of `v` (`w ∈ N(v)`). -/
def IsNeighbour {k : Nat} {hk : 1 ≤ k} (C : Configuration k hk) (v w : Fin C.n) : Prop :=
  ∃ i : Fin k, v ∈ C.chains i ∧ (AdjacentIn w v (C.chains i) ∨ AdjacentIn v w (C.chains i))

/-- Neighbour demand of `v` is met under processed set `Q` (`N(v) ⊆ Q`). -/
def NeighbourDemandMet {k : Nat} {hk : 1 ≤ k} (C : Configuration k hk)
    (Q : List (Fin C.n)) (v : Fin C.n) : Prop :=
  ∀ w : Fin C.n, IsNeighbour C v w → w ∈ Q

/-- Chain `l` encloses vertex `v` with lower bound `p*` at index `pIdx` (`last` of `X_l^{⪯ v}`)
    and upper bound `q*` at index `qIdx` (`first` of `X_l^{⪰ v}`). -/
def ChainEncloses {k : Nat} {hk : 1 ≤ k} (C : Configuration k hk)
    (v : Fin C.n) (l : Fin k) (pIdx qIdx : Nat) : Prop :=
  (∃ pStar : Fin C.n,
    listGet? (C.chains l) pIdx = some pStar ∧
    preceq hk C.pot l pStar v ∧
    ∀ r : Nat, ∀ u : Fin C.n, pIdx < r → listGet? (C.chains l) r = some u → ¬ preceq hk C.pot l u v) ∧
  (∃ qStar : Fin C.n,
    listGet? (C.chains l) qIdx = some qStar ∧
    preceq hk C.pot l v qStar ∧
    ∀ r : Nat, ∀ u : Fin C.n, r < qIdx → listGet? (C.chains l) r = some u → ¬ preceq hk C.pot l v u)

/-- Demand of `v` on enclosing chain `l` (`05_configurations.tex` Definition 5.5):
    either `C.chains l` does not enclose `v`, or `p* = q* ∈ Q`, or `Q` contains two
    consecutive vertices of `[p*, q*]`. -/
def ChainDemandMet {k : Nat} {hk : 1 ≤ k} (C : Configuration k hk)
    (Q : List (Fin C.n)) (v : Fin C.n) (l : Fin k) : Prop :=
  ∀ pIdx qIdx : Nat,
    ChainEncloses C v l pIdx qIdx →
    (pIdx = qIdx ∧ ∃ p : Fin C.n, listGet? (C.chains l) pIdx = some p ∧ p ∈ Q) ∨
    (pIdx < qIdx ∧
      ∃ r : Nat, ∃ u w : Fin C.n,
        pIdx ≤ r ∧ r + 1 ≤ qIdx ∧
        listGet? (C.chains l) r = some u ∧
        listGet? (C.chains l) (r + 1) = some w ∧
        u ∈ Q ∧ w ∈ Q)

/-- `v ∈ held(Q)` iff `v ∈ Q` and at least one neighbour or enclosing-chain demand is unmet. -/
def IsHeld {k : Nat} {hk : 1 ≤ k} (C : Configuration k hk)
    (Q : List (Fin C.n)) (v : Fin C.n) : Prop :=
  v ∈ Q ∧
  (¬ NeighbourDemandMet C Q v ∨ ∃ l : Fin k, v ∉ C.chains l ∧ ¬ ChainDemandMet C Q v l)

/-- `|held(Q)| ≤ ω`, witnessed by a duplicate-free list `H` of length at most `ω`. -/
def HeldBounded {k : Nat} {hk : 1 ≤ k} (C : Configuration k hk)
    (Q : List (Fin C.n)) (ω : Nat) : Prop :=
  ∃ H : List (Fin C.n), H.Nodup ∧ H.length ≤ ω ∧ ∀ v : Fin C.n, IsHeld C Q v → v ∈ H

/-- `ord` is a linear order of all vertices of `C`. -/
def IsFullVertexOrder {k : Nat} {hk : 1 ≤ k} (C : Configuration k hk)
    (ord : List (Fin C.n)) : Prop :=
  ord.Nodup ∧ ord.length = C.n ∧ ∀ v : Fin C.n, v ∈ ord

/-- Width of order `ord` is at most `ω`: `max_r |held({v₁, ..., v_r})| ≤ ω`. -/
def OrderWidthLe {k : Nat} {hk : 1 ≤ k} (C : Configuration k hk)
    (ord : List (Fin C.n)) (ω : Nat) : Prop :=
  ∀ r : Nat, HeldBounded C (ord.take r) ω

/--
**TC1234 (`arXiv:2611.34013v1`, Question 11.2):**
Is the largest width of a configuration with `k` chains bounded by a polynomial in `k`?
-/
def ConfigWidthPolyInK : Prop :=
  ∃ C deg : Nat, 1 ≤ C ∧
    ∀ (k : Nat) (hk : 2 ≤ k) (conf : Configuration k (Nat.le_trans (by decide) hk)),
      ∃ ord : List (Fin conf.n),
        IsFullVertexOrder conf ord ∧
        OrderWidthLe conf ord (C * k ^ deg)

/-! ### Non-Vacuity Sanity Witness -/

private abbrev sanityPot : Fin 2 → Fin 2 → ℝ :=
  fun v j => if v.val = 0 then 0 else if j.val = 1 then -1 else 0

private abbrev sanityChains : Fin 2 → List (Fin 2) :=
  fun l => if l.val = 0 then [⟨0, by decide⟩, ⟨1, by decide⟩] else []

private abbrev sanityConf : Configuration 2 (by decide) where
  n := 2
  pot := sanityPot
  chains := sanityChains
  chainsNodup := by
    intro l
    rcases l with ⟨_ | _ | k, hk⟩
    · dsimp only [sanityChains]
      refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil)
      intro a ha
      cases ha with
      | head => decide
      | tail _ h => cases h
    · dsimp only [sanityChains]
      exact List.Pairwise.nil
    · change k + 2 < 2 at hk
      omega
  chainsDisjoint := by
    intro i j hij v hi hj
    rcases i with ⟨_ | _ | ki, hki⟩
    · rcases j with ⟨_ | _ | kj, hkj⟩
      · exact absurd (Fin.ext rfl) hij
      · dsimp only [sanityChains] at hj
        cases hj
      · change kj + 2 < 2 at hkj
        omega
    · dsimp only [sanityChains] at hi
      cases hi
    · change ki + 2 < 2 at hki
      omega
  chainsCover := by
    intro v
    refine ⟨⟨0, by decide⟩, ?_⟩
    dsimp only [sanityChains]
    rcases v with ⟨_ | _ | kv, hkv⟩
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
    · change kv + 2 < 2 at hkv
      omega
  chainStrict := by
    intro l
    rcases l with ⟨_ | _ | kl, hkl⟩
    · dsimp only [sanityChains]
      refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil)
      intro a ha
      cases ha with
      | tail _ h => cases h
      | head =>
        constructor
        · constructor
          · intro j hj
            rcases j with ⟨_ | _ | m, hm⟩
            · exact absurd (Fin.ext rfl) hj
            · dsimp only [pairCoord, sanityPot]
              norm_num
            · change m + 2 < 2 at hm
              omega
          · intro heq
            have h1 := heq ⟨1, by decide⟩ (fun h => Nat.one_ne_zero (congrArg Fin.val h))
            dsimp only [pairCoord, sanityPot] at h1
            norm_num at h1
        · intro hpot
          have h1 := congrFun hpot ⟨1, by decide⟩
          dsimp only [sanityPot] at h1
          norm_num at h1
    · dsimp only [sanityChains]
      exact List.Pairwise.nil
    · change kl + 2 < 2 at hkl
      omega

private abbrev sanityOrder : List (Fin 2) := [⟨0, by decide⟩, ⟨1, by decide⟩]

/-- Sanity witness for TC1234: in the 2-vertex 2-chain configuration `sanityConf`,
    vertex `0` is genuinely held under `{0}` because its neighbour `1` is not yet
    processed, and `sanityOrder = [0, 1]` achieves total width at most `1`. -/
theorem tc1234_sanity_witness :
    IsHeld sanityConf [⟨0, by decide⟩] ⟨0, by decide⟩ ∧
    IsFullVertexOrder sanityConf sanityOrder ∧
    OrderWidthLe sanityConf sanityOrder 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨List.Mem.head _, Or.inl ?_⟩
    intro hnd
    have hmem : (⟨1, by decide⟩ : Fin 2) ∈ [⟨0, by decide⟩] :=
      hnd ⟨1, by decide⟩
        ⟨⟨0, by decide⟩, by dsimp only [sanityConf, sanityChains]; exact List.Mem.head _, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    simp at hmem
  · refine ⟨?_, rfl, ?_⟩
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil)
      intro a ha
      cases ha with
      | head => decide
      | tail _ h => cases h
    · intro v
      rcases v with ⟨_ | _ | kv, hkv⟩
      · exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.head _)
      · change kv + 2 < 2 at hkv
        omega
  · intro r
    cases r with
    | zero =>
        refine ⟨[], List.Pairwise.nil, by simp, ?_⟩
        intro v hv
        cases hv.1
    | succ r₁ =>
        cases r₁ with
        | zero =>
            refine ⟨[⟨0, by decide⟩], List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil,
              by simp, ?_⟩
            intro v hv
            exact hv.1
        | succ r₂ =>
            refine ⟨[], List.Pairwise.nil, by simp, ?_⟩
            intro v hv
            exfalso
            have htake : sanityOrder.take (r₂ + 1 + 1) = sanityOrder := by
              cases r₂ <;> rfl
            change IsHeld sanityConf (sanityOrder.take (r₂ + 1 + 1)) v at hv
            rw [htake] at hv
            rcases hv with ⟨_, hmiss⟩
            rcases hmiss with hnb | ⟨l, hnotmem, hcd⟩
            · apply hnb
              intro w _
              rcases w with ⟨_ | _ | kw, hkw⟩
              · exact List.Mem.head _
              · exact List.Mem.tail _ (List.Mem.head _)
              · change kw + 2 < 2 at hkw
                omega
            · rcases l with ⟨_ | _ | kl, hkl⟩
              · apply hnotmem
                dsimp only [sanityConf, sanityChains]
                rcases v with ⟨_ | _ | kv, hkv⟩
                · exact List.Mem.head _
                · exact List.Mem.tail _ (List.Mem.head _)
                · change kv + 2 < 2 at hkv
                  omega
              · apply hcd
                intro pIdx qIdx henc
                rcases henc with ⟨⟨pStar, hp, _⟩, _⟩
                dsimp only [sanityConf, sanityChains] at hp
                have hp0 : listGet? ([] : List (Fin 2)) pIdx = some pStar := hp
                cases pIdx <;> cases hp0
              · change kl + 2 < 2 at hkl
                omega

end DriveCurated.Batch244.TC1234
