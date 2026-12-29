import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat

/-!
# AR1000: Computing Critical Prices for Monotone Distributed Greedy Set Cover in CONGEST

Primary source:
  Juho Hirvonen and Sara Ranjbaran,
  "Designing Local Distributed Mechanisms",
  arXiv:2411.06788v2 [cs.DC] (June 26, 2026; DISC 2026), Section 1.2 Open Question 1 & Section 6.2.
  URL: https://arxiv.org/abs/2411.06788

Verbatim open quote (Section 1.2, Open Question 1):
  "We ask if the critical prices of the classical greedy set cover algorithm, used in
  Section 6.2, can be computed efficiently in the CONGEST model."

Formalization notes:
  - Simple graphs `G : SimpleGraph (Fin n)` with bounded degree `≤ Δ`, injective polynomial node
    IDs `uid : Fin n → ℕ` (`uid v < n ^ c_id + 2`), private integer vertex weights `1 ≤ w v ≤ W`,
    and proper `G^2`-colorings `φ : Fin n → ℕ` (`φ v ≤ Δ ^ 2`).
  - Exact Section 6.2 distributed greedy set-cover / dominating-set allocation rule
    `greedyDomSet G φ w`: iteratively adds all active vertices `v` whose tie-broken
    ineffectiveness `(w v / |uncov D v|, φ v)` strictly beats every distinct active vertex `u`
    at graph distance `≤ 2` (`beats`, cross-multiplied to avoid integer division).
  - Myerson threshold bid `criticalPrice G φ w W v` equals
    `Finset.sup ((Finset.Icc 1 W).filter fun b => v ∈ greedyDomSet G φ (Function.update w v b)) id`
    when `v ∈ greedyDomSet G φ w` (corresponding to Myerson payment `p(v) = -b*(v)` for
    minimization), and `0` otherwise.
  - Synchronous deterministic port-numbered `CONGEST` protocol model (`CongestProtocol`,
    `runCongest`) enforcing `B_msg * (Nat.log 2 (n + 2) + Nat.log 2 (W + 2) + 1)`-bit per-edge
    per-round message bounds and `rounds ≤ C * (Δ + 1) ^ c * (W + 1) ^ d + C * (logStar n + 1)`.
  - Sanity theorems prove `greedyStep_subset`, `w_le_criticalPrice`, `criticalPrice_le_W`,
    `logStar` evaluations, and an explicit 2-node path witness `path2_criticalPrice_zero` where
    the lighter node joins and receives critical price equal to the heavier node's weight.
-/

namespace DriveCurated.Batch143.AR1000

/-! ### Iterated Logarithm and Graph Distance-2 Neighborhoods -/

/-- Discrete base-2 iterated logarithm `log* n`. -/
def logStar : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + logStar (Nat.log 2 (n + 2))
decreasing_by
  have h := Nat.log_lt_self 2 (by omega : n + 2 ≠ 0)
  omega

/-- Vertices `u` and `v` lie within graph distance at most `2` in `G`. -/
def distLe2 {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  u = v ∨ G.Adj u v ∨ ∃ z : Fin n, G.Adj u z ∧ G.Adj z v

/-- Proper `G^2`-coloring: distinct vertices within distance `2` in `G` receive distinct colors. -/
def ProperG2Coloring {n : ℕ} (G : SimpleGraph (Fin n)) (φ : Fin n → ℕ) : Prop :=
  ∀ u v : Fin n, u ≠ v → distLe2 G u v → φ u ≠ φ v

section GreedySetCover

open Classical

/-- Degree of vertex `v` in `G`. -/
noncomputable def vertexDeg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun u : Fin n => G.Adj v u).card

/-- Uncovered vertices in the closed neighborhood `N_G^+(v)` given current dominating set `D`. -/
noncomputable def uncov {n : ℕ} (G : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n =>
    (x = v ∨ G.Adj v x) ∧ x ∉ D ∧ ∀ y ∈ D, ¬ G.Adj y x

/-- Strict local-minimum preference on active vertices: `v` beats `u` iff
`w(v) / |uncov(D, v)| < w(u) / |uncov(D, u)|`, breaking ties by `φ(v) < φ(u)`. -/
noncomputable def beats {n : ℕ} (G : SimpleGraph (Fin n)) (φ w : Fin n → ℕ)
    (D : Finset (Fin n)) (v u : Fin n) : Prop :=
  w v * (uncov G D u).card < w u * (uncov G D v).card ∨
    (w v * (uncov G D u).card = w u * (uncov G D v).card ∧ φ v < φ u)

/-- One synchronous parallel step of the Section 6.2 greedy dominating-set / set-cover
algorithm: every active vertex `v` beating all distinct active vertices within distance `2`
is added to `D`. -/
noncomputable def greedyStep {n : ℕ} (G : SimpleGraph (Fin n))
    (φ w : Fin n → ℕ) (D : Finset (Fin n)) : Finset (Fin n) :=
  D ∪ Finset.univ.filter fun v : Fin n =>
    (uncov G D v).Nonempty ∧
    ∀ u : Fin n, u ≠ v → distLe2 G u v → (uncov G D u).Nonempty → beats G φ w D v u

/-- Section 6.2 distributed greedy dominating-set / set-cover allocation on an `n`-vertex graph
(`n` steps suffice since at least one global minimum joins whenever any vertex is uncovered). -/
noncomputable def greedyDomSet {n : ℕ} (G : SimpleGraph (Fin n))
    (φ w : Fin n → ℕ) : Finset (Fin n) :=
  (greedyStep G φ w)^[n] ∅

/-- Myerson critical threshold bid `b*(v) ∈ {1, ..., W}` for minimization: the maximum bid
`b ∈ {1..W}` at which `v` remains selected in `greedyDomSet` (`p(v) = -b*(v)` if `v ∈ D`,
and `0` if `v ∉ D`). -/
noncomputable def criticalPrice {n : ℕ} (G : SimpleGraph (Fin n))
    (φ w : Fin n → ℕ) (W : ℕ) (v : Fin n) : ℕ :=
  if v ∈ greedyDomSet G φ w then
    ((Finset.Icc 1 W).filter fun b =>
      v ∈ greedyDomSet G φ (Function.update w v b)).sup id
  else 0

end GreedySetCover

/-! ### Synchronous Deterministic Port-Numbered `CONGEST` Protocol Model -/

/-- A synchronous deterministic distributed message-passing protocol (`CONGEST`):
each node initializes its state from public bounds `(n, Δ, W)` and local data
`(uid v, w v, φ v, deg v)`, exchanges bitstring messages on its `deg v` incident ports in each
round, updates its local state, and outputs `(selected?, criticalPrice)`. -/
structure CongestProtocol where
  State : Type
  init : (n Δ W uid_v w_v phi_v deg_v : ℕ) → State
  send : (round : ℕ) → State → (port : ℕ) → List Bool
  step : (round : ℕ) → State → (deg : ℕ) → (Fin deg → List Bool) → State
  out : State → Bool × ℕ

section CongestExecution

open Classical

/-- One synchronous communication round along arbitrary local port numberings `portEquiv`. -/
noncomputable def congestStep {n : ℕ} (G : SimpleGraph (Fin n))
    (portEquiv : ∀ v : Fin n, Fin (vertexDeg G v) ≃ { u : Fin n // G.Adj v u })
    (P : CongestProtocol) (r : ℕ) (st : Fin n → P.State) : Fin n → P.State :=
  fun v =>
    let incoming : Fin (vertexDeg G v) → List Bool := fun p =>
      let u := (portEquiv v p).1
      let hadj : G.Adj v u := (portEquiv v p).2
      let p_u : Fin (vertexDeg G u) := (portEquiv u).symm ⟨v, G.adj_symm hadj⟩
      P.send r (st u) p_u.val
    P.step r (st v) (vertexDeg G v) incoming

/-- State profile of all `n` nodes after `r` synchronous `CONGEST` rounds. -/
noncomputable def runCongest {n : ℕ} (G : SimpleGraph (Fin n))
    (portEquiv : ∀ v : Fin n, Fin (vertexDeg G v) ≃ { u : Fin n // G.Adj v u })
    (P : CongestProtocol) (Δ W : ℕ) (uid w φ : Fin n → ℕ) :
    ℕ → Fin n → P.State
  | 0 => fun v => P.init n Δ W (uid v) (w v) (φ v) (vertexDeg G v)
  | r + 1 => congestStep G portEquiv P r (runCongest G portEquiv P Δ W uid w φ r)

/--
**Open Problem (Hirvonen and Ranjbaran, `arXiv:2411.06788v2`, Section 1.2 Open Question 1)**:
Can the Myerson critical prices of the Section 6.2 monotone distributed greedy set-cover /
dominating-set algorithm (`greedyDomSet`) be computed efficiently in the trusted `CONGEST` model
with `O(log n + log W)`-bit messages per edge per round, in
`O((Δ + 1)^c * (W + 1)^d + log* n)` rounds?
-/
def CongestCriticalPricesGreedySetCover : Prop :=
  ∀ c_id : ℕ, 1 ≤ c_id →
    ∃ (C c d B_msg : ℕ) (rounds : ℕ → ℕ → ℕ → ℕ) (P : CongestProtocol),
      1 ≤ C ∧ 1 ≤ B_msg ∧
      (∀ n Δ W : ℕ, 1 ≤ n → 1 ≤ W →
        rounds n Δ W ≤ C * (Δ + 1) ^ c * (W + 1) ^ d + C * (logStar n + 1)) ∧
      ∀ (n Δ W : ℕ) (G : SimpleGraph (Fin n))
        (portEquiv : ∀ v : Fin n, Fin (vertexDeg G v) ≃ { u : Fin n // G.Adj v u })
        (uid w φ : Fin n → ℕ),
        1 ≤ n → 1 ≤ W → Δ ≤ n →
        (∀ v : Fin n, vertexDeg G v ≤ Δ) →
        Function.Injective uid →
        (∀ v : Fin n, uid v < n ^ c_id + 2) →
        (∀ v : Fin n, 1 ≤ w v ∧ w v ≤ W) →
        ProperG2Coloring G φ →
        (∀ v : Fin n, φ v ≤ Δ ^ 2) →
        (∀ r < rounds n Δ W, ∀ v : Fin n, ∀ p : Fin (vertexDeg G v),
          (P.send r (runCongest G portEquiv P Δ W uid w φ r v) p.val).length ≤
            B_msg * (Nat.log 2 (n + 2) + Nat.log 2 (W + 2) + 1)) ∧
        (∀ v : Fin n,
          P.out (runCongest G portEquiv P Δ W uid w φ (rounds n Δ W) v) =
            (decide (v ∈ greedyDomSet G φ w), criticalPrice G φ w W v))

end CongestExecution

/-! ### Sanity Theorems -/

section Sanity

open Classical

/-- Sanity check 1: `greedyStep` is monotone (`D ⊆ greedyStep D`). -/
theorem greedyStep_subset {n : ℕ} (G : SimpleGraph (Fin n))
    (φ w : Fin n → ℕ) (D : Finset (Fin n)) :
    D ⊆ greedyStep G φ w D :=
  Finset.subset_union_left

/-- Sanity check 2a: for any selected vertex `v ∈ greedyDomSet G φ w` with `1 ≤ w v ≤ W`,
its Myerson critical threshold bid satisfies `w v ≤ criticalPrice G φ w W v`. -/
theorem w_le_criticalPrice {n : ℕ} (G : SimpleGraph (Fin n))
    (φ w : Fin n → ℕ) (W : ℕ) (v : Fin n)
    (hv : v ∈ greedyDomSet G φ w) (hw1 : 1 ≤ w v) (hwW : w v ≤ W) :
    w v ≤ criticalPrice G φ w W v := by
  simp only [criticalPrice, hv, ite_true]
  have hupd : Function.update w v (w v) = w := by
    funext u
    by_cases h : u = v
    · subst h
      exact Function.update_self _ _ _
    · exact Function.update_of_ne h _ _
  have hmem : w v ∈ (Finset.Icc 1 W).filter
      (fun b => v ∈ greedyDomSet G φ (Function.update w v b)) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hw1, hwW⟩, by rwa [hupd]⟩
  exact Finset.le_sup (f := id) hmem

/-- Sanity check 2b: every Myerson critical price lies at most `W`. -/
theorem criticalPrice_le_W {n : ℕ} (G : SimpleGraph (Fin n))
    (φ w : Fin n → ℕ) (W : ℕ) (v : Fin n) :
    criticalPrice G φ w W v ≤ W := by
  by_cases hv : v ∈ greedyDomSet G φ w
  · simp only [criticalPrice, hv, ite_true]
    refine Finset.sup_le fun b hb => ?_
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
  · simp only [criticalPrice, hv, ite_false]
    exact Nat.zero_le W

/-- Sanity check 3: concrete base values of `logStar`. -/
theorem logStar_two : logStar 2 = 1 := by
  have h2 : Nat.log 2 2 = 1 := by decide
  have h1 : logStar 1 = 0 := by rw [logStar]
  rw [logStar, h2, h1]

theorem logStar_four : logStar 4 = 2 := by
  have h4 : Nat.log 2 4 = 2 := by decide
  rw [logStar, h4, logStar_two]

/-- Concrete 2-node path `P_2` (`0 — 1`). -/
def path2Graph : SimpleGraph (Fin 2) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Proper `G^2`-coloring `φ(0) = 0, φ(1) = 1` on `P_2`. -/
def path2Phi : Fin 2 → ℕ := fun v => v.val

/-- Private weights `w(0) = 1, w(1) = 3` on `P_2` (with max weight `W = 5`). -/
def path2W : Fin 2 → ℕ := fun v => if v = 0 then 1 else 3

private theorem fin2_eq_zero_or_one (v : Fin 2) : v = 0 ∨ v = 1 := by
  rcases v with ⟨_ | _ | v, hv⟩
  · left; exact Fin.ext rfl
  · right; exact Fin.ext rfl
  · omega

/-- Sanity check 4a: `path2Phi` is a proper `G^2`-coloring of `P_2`. -/
theorem path2_properG2 : ProperG2Coloring path2Graph path2Phi := by
  intro u v huv _
  rcases fin2_eq_zero_or_one u with rfl | rfl <;>
    rcases fin2_eq_zero_or_one v with rfl | rfl
  · exact False.elim (huv rfl)
  · decide
  · decide
  · exact False.elim (huv rfl)

private theorem path2_uncov_empty (v : Fin 2) :
    uncov path2Graph ∅ v = Finset.univ := by
  ext x
  rw [uncov, Finset.mem_filter]
  refine ⟨fun _ => Finset.mem_univ x, fun hx => ⟨hx, ?_, Finset.notMem_empty x, fun _ hy => ?_⟩⟩
  · by_cases h : x = v
    · exact Or.inl h
    · exact Or.inr (Ne.symm h)
  · exact False.elim (Finset.notMem_empty _ hy)

private theorem path2_uncov_singleton_zero (v : Fin 2) :
    uncov path2Graph ({0} : Finset (Fin 2)) v = ∅ := by
  unfold uncov
  rw [Finset.filter_eq_empty_iff]
  intro x _ hx
  rcases fin2_eq_zero_or_one x with rfl | rfl
  · exact hx.2.1 (Finset.mem_singleton_self 0)
  · exact hx.2.2 0 (Finset.mem_singleton_self 0) (show (0 : Fin 2) ≠ 1 by decide)

private theorem path2_uncov_singleton_one (v : Fin 2) :
    uncov path2Graph ({1} : Finset (Fin 2)) v = ∅ := by
  unfold uncov
  rw [Finset.filter_eq_empty_iff]
  intro x _ hx
  rcases fin2_eq_zero_or_one x with rfl | rfl
  · exact hx.2.2 1 (Finset.mem_singleton_self 1) (show (1 : Fin 2) ≠ 0 by decide)
  · exact hx.2.1 (Finset.mem_singleton_self 1)

private theorem path2_step_singleton_zero (w : Fin 2 → ℕ) :
    greedyStep path2Graph path2Phi w {0} = {0} := by
  ext v
  rw [greedyStep, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (hv | ⟨_, ⟨x, hx⟩, _⟩)
    · exact hv
    · rw [path2_uncov_singleton_zero] at hx
      exact False.elim (Finset.notMem_empty x hx)
  · exact Or.inl

private theorem path2_step_singleton_one (w : Fin 2 → ℕ) :
    greedyStep path2Graph path2Phi w {1} = {1} := by
  ext v
  rw [greedyStep, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (hv | ⟨_, ⟨x, hx⟩, _⟩)
    · exact hv
    · rw [path2_uncov_singleton_one] at hx
      exact False.elim (Finset.notMem_empty x hx)
  · exact Or.inl

private theorem path2_step_empty_le (b : ℕ) (hb : b ≤ 3) :
    greedyStep path2Graph path2Phi (Function.update path2W 0 b) ∅ = {0} := by
  have hu0 : (uncov path2Graph ∅ 0).card = 2 := by
    rw [path2_uncov_empty, Finset.card_univ, Fintype.card_fin]
  have hu1 : (uncov path2Graph ∅ 1).card = 2 := by
    rw [path2_uncov_empty, Finset.card_univ, Fintype.card_fin]
  have hw0 : Function.update path2W 0 b 0 = b := Function.update_self _ _ _
  have hw1 : Function.update path2W 0 b 1 = 3 := by
    rw [Function.update_of_ne (by decide)]
    decide
  ext v
  rw [greedyStep, Finset.empty_union, Finset.mem_filter, Finset.mem_singleton]
  rcases fin2_eq_zero_or_one v with rfl | rfl
  · constructor
    · intro _; rfl
    · intro _
      refine ⟨Finset.mem_univ 0, ⟨0, by rw [path2_uncov_empty]; exact Finset.mem_univ 0⟩,
        fun u hu _ _ => ?_⟩
      rcases fin2_eq_zero_or_one u with rfl | rfl
      · exact False.elim (hu rfl)
      · unfold beats
        rw [hw0, hw1, hu0, hu1]
        have hphi0 : path2Phi 0 = 0 := rfl
        have hphi1 : path2Phi 1 = 1 := rfl
        rw [hphi0, hphi1]
        rcases Nat.lt_or_eq_of_le hb with hlt | rfl
        · left; omega
        · right; constructor <;> omega
  · constructor
    · rintro ⟨_, _, hbeats⟩
      have hb0 := hbeats 0 (by decide)
        (Or.inr (Or.inl (show (0 : Fin 2) ≠ 1 by decide)))
        ⟨0, by rw [path2_uncov_empty]; exact Finset.mem_univ 0⟩
      unfold beats at hb0
      rw [hw0, hw1, hu0, hu1] at hb0
      have hphi0 : path2Phi 0 = 0 := rfl
      have hphi1 : path2Phi 1 = 1 := rfl
      rw [hphi0, hphi1] at hb0
      rcases hb0 with h | ⟨_, h⟩ <;> omega
    · intro h
      exact False.elim ((by decide : (1 : Fin 2) ≠ 0) h)

private theorem path2_step_empty_gt (b : ℕ) (hb : 4 ≤ b) :
    greedyStep path2Graph path2Phi (Function.update path2W 0 b) ∅ = {1} := by
  have hu0 : (uncov path2Graph ∅ 0).card = 2 := by
    rw [path2_uncov_empty, Finset.card_univ, Fintype.card_fin]
  have hu1 : (uncov path2Graph ∅ 1).card = 2 := by
    rw [path2_uncov_empty, Finset.card_univ, Fintype.card_fin]
  have hw0 : Function.update path2W 0 b 0 = b := Function.update_self _ _ _
  have hw1 : Function.update path2W 0 b 1 = 3 := by
    rw [Function.update_of_ne (by decide)]
    decide
  ext v
  rw [greedyStep, Finset.empty_union, Finset.mem_filter, Finset.mem_singleton]
  rcases fin2_eq_zero_or_one v with rfl | rfl
  · constructor
    · rintro ⟨_, _, hbeats⟩
      have hb1 := hbeats 1 (by decide)
        (Or.inr (Or.inl (show (1 : Fin 2) ≠ 0 by decide)))
        ⟨0, by rw [path2_uncov_empty]; exact Finset.mem_univ 0⟩
      unfold beats at hb1
      rw [hw0, hw1, hu0, hu1] at hb1
      have hphi0 : path2Phi 0 = 0 := rfl
      have hphi1 : path2Phi 1 = 1 := rfl
      rw [hphi0, hphi1] at hb1
      rcases hb1 with h | ⟨_, h⟩ <;> omega
    · intro h
      exact False.elim ((by decide : (0 : Fin 2) ≠ 1) h)
  · constructor
    · intro _; rfl
    · intro _
      refine ⟨Finset.mem_univ 1, ⟨0, by rw [path2_uncov_empty]; exact Finset.mem_univ 0⟩,
        fun u hu _ _ => ?_⟩
      rcases fin2_eq_zero_or_one u with rfl | rfl
      · unfold beats
        rw [hw0, hw1, hu0, hu1]
        left
        omega
      · exact False.elim (hu rfl)

/-- Sanity check 4b: on `P_2` with `w(1) = 3` and tie-breaker `φ(0) = 0 < φ(1) = 1`, node `0`
joins `greedyDomSet` iff its bid `b` satisfies `b ≤ 3`. -/
theorem path2_greedy_zero_iff (b : ℕ) :
    (0 : Fin 2) ∈ greedyDomSet path2Graph path2Phi (Function.update path2W 0 b) ↔ b ≤ 3 := by
  unfold greedyDomSet
  by_cases hb : b ≤ 3
  · have hD : (greedyStep path2Graph path2Phi (Function.update path2W 0 b))^[2] ∅ = {0} := by
      rw [Function.iterate_succ_apply, path2_step_empty_le b hb]
      exact Function.iterate_fixed (path2_step_singleton_zero _) 1
    rw [hD]
    exact ⟨fun _ => hb, fun _ => Finset.mem_singleton_self 0⟩
  · have hgt : 4 ≤ b := by omega
    have hD : (greedyStep path2Graph path2Phi (Function.update path2W 0 b))^[2] ∅ = {1} := by
      rw [Function.iterate_succ_apply, path2_step_empty_gt b hgt]
      exact Function.iterate_fixed (path2_step_singleton_one _) 1
    rw [hD, Finset.mem_singleton]
    constructor
    · intro h
      simp at h
    · intro h
      exact False.elim (hb h)

/-- Sanity check 4c: on `P_2` with `w(0) = 1, w(1) = 3, W = 5`, node `0` joins `greedyDomSet`
and receives Myerson critical threshold bid `3 = w(1)` (while unselected node `1` gets `0`). -/
theorem path2_criticalPrice_zero :
    (0 : Fin 2) ∈ greedyDomSet path2Graph path2Phi path2W ∧
    criticalPrice path2Graph path2Phi path2W 5 0 = 3 ∧
    (1 : Fin 2) ∉ greedyDomSet path2Graph path2Phi path2W ∧
    criticalPrice path2Graph path2Phi path2W 5 1 = 0 := by
  have hwupd : Function.update path2W 0 1 = path2W := by
    funext v
    rcases fin2_eq_zero_or_one v with rfl | rfl
    · simp [Function.update_self, path2W]
    · rw [Function.update_of_ne (by simp)]
  have h0in : (0 : Fin 2) ∈ greedyDomSet path2Graph path2Phi path2W := by
    rw [← hwupd]
    exact (path2_greedy_zero_iff 1).mpr (by omega)
  have h1out : (1 : Fin 2) ∉ greedyDomSet path2Graph path2Phi path2W := by
    rw [← hwupd]
    unfold greedyDomSet
    have hD : (greedyStep path2Graph path2Phi (Function.update path2W 0 1))^[2] ∅ = {0} := by
      rw [Function.iterate_succ_apply, path2_step_empty_le 1 (by omega)]
      exact Function.iterate_fixed (path2_step_singleton_zero _) 1
    rw [hD, Finset.mem_singleton]
    simp
  refine ⟨h0in, ?_, h1out, ?_⟩
  · simp only [criticalPrice, h0in, ite_true]
    apply le_antisymm
    · refine Finset.sup_le fun b hb => ?_
      exact (path2_greedy_zero_iff b).mp (Finset.mem_filter.mp hb).2
    · refine Finset.le_sup (f := id) ?_
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, (path2_greedy_zero_iff 3).mpr le_rfl⟩
  · simp only [criticalPrice, h1out, ite_false]

end Sanity

end DriveCurated.Batch143.AR1000
