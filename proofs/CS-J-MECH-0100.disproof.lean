import Boundless.Problems.Curated.GreedyRoutingReachabilityNash
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Basic

/-!
A finite metric without a pure equilibrium in the undirected greedy routing game.
The model is that of Lenzner and Machaira, arXiv:2601.23126, Section 1.1.

Five core players, two hubs and sixty destinations are all strategic. In any
putative equilibrium, each core player must be linked to both members of at
least one of two pairs. Otherwise three direct purchases could be replaced by
at most two links. Across the five players this requires at least seven
distinct core links. Comparing each player's expenditure with both ways to
connect bounds total purchases of core links by six.
-/

open Boundless.Problems.Curated.GreedyRoutingReachabilityNash
open Finset
namespace FivePlayers

abbrev I := Fin 5

inductive Point where
  | core (i : I)
  | dest (i : I) (a b : Bool) (r : Fin 3)
  | hub
  | aux
  deriving DecidableEq, Fintype

open Point

def left (i : I) (a : Bool) : I := if a then i + 1 else i + 2
def right (i : I) (b : Bool) : I := if b then i + 3 else i + 4

theorem ports : ∀ i : I, ∀ a b : Bool, left i a ≠ i ∧ right i b ≠ i := by decide

def arm (k i : I) (a b : Bool) : ℕ :=
  if k = left i a ∨ k = right i b then 4 else if k = i then 6 else 8

def raw : Point → Point → ℕ
  | core i, dest j a b _ => arm i j a b
  | dest j a b _, core i => arm i j a b
  | core _, core _ => 5
  | hub, core _ | core _, hub | hub, aux | aux, hub => 4
  | hub, dest .. | dest .., hub | aux, dest .. | dest .., aux => 6
  | _, _ => 8

def dist (x y : Point) := if x = y then 0 else raw x y

lemma bounds (x y : Point) : 4 ≤ raw x y ∧ raw x y ≤ 8 := by
  cases x <;> cases y <;> simp [raw, arm] <;> split_ifs <;> decide

lemma sym (x y : Point) : dist x y = dist y x := by
  by_cases he : x = y
  · rw [he]
  simp only [dist, ite_eq_right he, ite_eq_right (Ne.symm he)]
  cases x <;> cases y <;> rfl

lemma lower {x y : Point} (h : x ≠ y) : 4 ≤ dist x y := by
  simpa [dist, h] using (bounds x y).1

lemma tri (x y z : Point) : dist x z ≤ dist x y + dist y z := by
  by_cases h : x = y
  · subst y; simp [dist]
  by_cases g : y = z
  · subst z; simp [dist]
  have hx := lower h
  have hz := lower g
  have up : dist x z ≤ 8 := by
    unfold dist
    split
    · decide
    · exact (bounds x z).2
  omega

def metric {n : ℕ} (e : Point ≃ Fin n) : FinMetric n where
  d u v := (dist (e.symm u) (e.symm v) : ℝ)
  eq_zero_iff u v := by
    rw [Nat.cast_eq_zero]
    by_cases h : e.symm u = e.symm v
    · simp [e.symm.injective h, dist]
    · have h' := lower h
      exact iff_of_false (by omega) (fun g => h (congrArg _ g))
  symm u v := congrArg Nat.cast (sym _ _)
  triangle u v w := by
    rw [← Nat.cast_add, Nat.cast_le]
    exact tri _ _ _

abbrev Profile := Point → Finset Point

def Edge (s : Profile) (x y : Point) : Prop := y ∈ s x ∨ x ∈ s y

def Kept (s : Profile) (x : Point) (D T : Finset Point) (y : Point) : Prop :=
  y ∈ T ∨ x ∈ s y ∨ (y ∈ s x ∧ y ∉ D)

structure Stable (s : Profile) : Prop where
  noLoop : ∀ x, x ∉ s x
  near : ∀ x t, t ≠ x → ∃ y, Edge s x y ∧ dist y t < dist x t
  cost : ∀ x (D T : Finset Point), D ⊆ s x →
    (∀ t, t ≠ x → ∃ y, Kept s x D T y ∧ dist y t < dist x t) →
    D.card ≤ T.card

/- A strictly descending path that starts closer to t than u never visits u.
Thus u can test its own alternatives using only the first step to each target. -/
lemma suffix {n : ℕ} {M : FinMetric n} {s : Fin n → Finset (Fin n)} {t v : Fin n}
    (u : Fin n) (B : Finset (Fin n)) (h : GreedyReach M s t v)
    (hlt : M.d v t < M.d u t) : GreedyReach M (deviate s u B) t v := by
  induction h with
  | refl => exact .refl
  | @step x y edge lt _ ih =>
    have hy := lt_trans lt hlt
    have nx : x ≠ u := by rintro rfl; exact lt_irrefl _ hlt
    have ny : y ≠ u := by rintro rfl; exact lt_irrefl _ hy
    exact .step (by simpa [Adj, deviate, nx, ny] using edge) lt (ih hy)

lemma full {n : ℕ} {M : FinMetric n} {s : Fin n → Finset (Fin n)}
    (h : IsNash M s) (u : Fin n) : GreedyConnected M s u := by
  by_contra bad
  apply h.2 u (univ.erase u) (by simp)
  refine ⟨?_, .inl bad⟩
  intro t
  by_cases ht : t = u
  · subst t; exact .refl
  have hpos : 0 < M.d u t := by
    have ht' := M.triangle u t u
    rw [(M.eq_zero_iff u u).2 rfl, M.symm t u] at ht'
    rcases lt_trichotomy (M.d u t) 0 with hlt | heq | hgt
    · exact False.elim (not_lt_of_ge ht' (add_neg hlt hlt))
    · exact False.elim (ht ((M.eq_zero_iff u t).mp heq).symm)
    · exact hgt
  refine .step (y := t) (.inl (by simp [deviate, ht])) ?_ .refl
  rwa [(M.eq_zero_iff t t).2 rfl]

lemma transfer {n : ℕ} (e : Point ≃ Fin n) (s : Fin n → Finset (Fin n))
    (h : IsNash (metric e) s) :
    Stable (fun x => (s (e x)).map e.symm.toEmbedding) := by
  let p : Profile := fun x => (s (e x)).map e.symm.toEmbedding
  have mem (x y : Point) : y ∈ p x ↔ e y ∈ s (e x) := by
    simp [p]
  have cmp (x y t : Point) :
      (metric e).d (e y) (e t) < (metric e).d (e x) (e t) ↔ dist y t < dist x t := by
    simp [metric, Nat.cast_lt]
  change Stable p
  constructor
  · exact fun x hx => h.1 _ ((mem _ _).1 hx)
  · intro x t ht
    have step {v : Fin n} (hv : GreedyReach (metric e) s (e t) v) (hne : e t ≠ v) :
        ∃ y, Adj s v y ∧ (metric e).d y (e t) < (metric e).d v (e t) := by
      cases hv with
      | refl => exact (hne rfl).elim
      | step a l _ => exact ⟨_, a, l⟩
    obtain ⟨y, hy, lt⟩ := step (full h (e x) (e t)) (fun z => ht (e.injective z))
    obtain ⟨y, rfl⟩ := e.surjective y
    exact ⟨y, by simpa [Edge, mem, Adj] using hy, (cmp _ _ _).1 lt⟩
  · intro x D T sub cover
    by_contra! bad
    let A := ((p x \ D) ∪ T).erase x
    let B := A.map e.toEmbedding
    have no : e x ∉ B := by simp [B, A]
    apply h.2 (e x) B no
    refine ⟨?_, .inr ?_⟩
    · intro t
      obtain ⟨t, rfl⟩ := e.surjective t
      by_cases he : t = x
      · subst t; exact .refl
      obtain ⟨y, hy, dy⟩ := cover t he
      have yx : y ≠ x := by rintro rfl; exact lt_irrefl _ dy
      have cmp' := (cmp _ _ _).2 dy
      refine .step (y := e y) ?_ cmp' (suffix _ _ (full h _ _) cmp')
      rcases hy with add | free | kept
      · exact .inl (by simp [deviate, B, A, yx, add])
      · exact .inr (by simpa [deviate, yx] using (mem _ _).1 free)
      · exact .inl (by simp [deviate, B, A, yx, kept.1, kept.2])
    · have c1 : B.card ≤ ((p x \ D) ∪ T).card := by
        simpa only [B, A, card_map] using card_le_card (erase_subset x ((p x \ D) ∪ T))
      have c2 := card_union_le (p x \ D) T
      have c3 := card_sdiff_add_card_eq_card sub
      have c4 : (p x).card = (s (e x)).card := by simp [p]
      omega

variable {s : Profile}

/-- All links of the shortest length must be present, regardless of who pays. -/
lemma forced (h : Stable s) {x y : Point} (ne : y ≠ x) (w : raw x y = 4) :
    Edge s x y := by
  obtain ⟨z, adj, lt⟩ := h.near x y ne
  have hxy : dist x y = 4 := by simp [dist, Ne.symm ne, w]
  have hz : z = y := by
    by_contra hn
    have := lower hn
    omega
  rwa [hz] at adj

lemma preserve {x y : Point} {D T : Finset Point} (a : Edge s x y) (b : y ∉ D) :
    Kept s x D T y :=
  a.elim (fun t => .inr (.inr ⟨t, b⟩)) (fun t => .inr (.inl t))

lemma ownDist (i : I) (a b : Bool) (r : Fin 3) :
    dist (core i) (dest i a b r) = 6 := by
  simp [dist, raw, arm, (ports i a b).1.symm, (ports i a b).2.symm]

/-- No destination pays for a link to the player whose decision it tests. -/
lemma noGift (h : Stable s) (i : I) (a b : Bool) (r : Fin 3) :
    core i ∉ s (dest i a b r) := by
  intro gift
  let d := dest i a b r
  have e : Edge s d (core (left i a)) :=
    forced h (by simp [d]) (by simp [d, raw, arm])
  have f : Edge s d (core (right i b)) :=
    forced h (by simp [d]) (by simp [d, raw, arm])
  obtain ⟨z, hz, lt⟩ := h.near d aux (by simp [d])
  have hubs : z = hub ∨ z = aux := by
    cases z <;> simp [d, dist, raw] at lt ⊢
  let D := ({core i} : Finset Point)
  have kl : Kept s d D ∅ (core (left i a)) :=
    preserve e (by simp [D, (ports i a b).1])
  have kr : Kept s d D ∅ (core (right i b)) :=
    preserve f (by simp [D, (ports i a b).2])
  have kz : Kept s d D ∅ z :=
    preserve hz (by rcases hubs with rfl | rfl <;> simp [D])
  suffices D.card ≤ (∅ : Finset Point).card by simp [D] at this
  apply h.cost d D ∅ (singleton_subset_iff.mpr gift)
  intro t ne
  cases t with
  | aux => exact ⟨z, kz, lt⟩
  | hub => exact ⟨_, kl, by simp [d, dist, raw]⟩
  | dest j a' b' r' =>
    refine ⟨z, kz, ?_⟩
    conv_rhs => rw [dist, ite_eq_right (Ne.symm ne)]
    rcases hubs with rfl | rfl <;> simp [d, dist, raw]
  | core j =>
    by_cases jl : j = left i a
    · subst j; exact ⟨_, kl, by simp [d, dist, raw, arm]⟩
    by_cases jr : j = right i b
    · subst j; exact ⟨_, kr, by simp [d, dist, raw, arm]⟩
    refine ⟨_, kl, ?_⟩
    simp [d, dist, raw, arm, jl, jr, Ne.symm jl]
    split <;> decide

def side (i : I) (v : Bool) : Finset I :=
  if v then {left i false, left i true} else {right i false, right i true}

theorem two : ∀ i v, (side i v).card = 2 := by decide

def paid (s : Profile) (i : I) : Finset I := univ.filter fun j => core j ∈ s (core i)
def free (s : Profile) (i : I) : Finset I := univ.filter fun j => core i ∈ s (core j)

def emb : I ↪ Point := ⟨core, by intro i j eq; exact Point.core.inj eq⟩

/-- Keeping the compulsory length-four links, a player can route via either pair. -/
lemma switch (h : Stable s) (i : I) (v : Bool) (D : Finset Point)
    (sub : D ⊆ s (core i)) (long : ∀ y ∈ D, raw (core i) y ≠ 4) :
    D.card ≤ (side i v \ free s i).card := by
  let T := (side i v \ free s i).map emb
  have keep {y : Point} (ne : y ≠ core i) (short : raw (core i) y = 4) :
      Kept s (core i) D T y :=
    preserve (forced h ne short) (fun hy => long y hy short)
  have kh := keep (y := hub) (by simp) rfl
  have new {j : I} (hj : j ∈ side i v) : Kept s (core i) D T (core j) := by
    by_cases hji : core i ∈ s (core j)
    · exact .inr (.inl hji)
    · exact .inl (mem_map.mpr ⟨j, by simp [hj, free, hji], rfl⟩)
  suffices D.card ≤ T.card by simpa only [T, card_map] using this
  apply h.cost _ _ _ sub
  intro t nt
  cases t with
  | hub => exact ⟨_, kh, by simp [dist, raw]⟩
  | aux => exact ⟨_, kh, by simp [dist, raw]⟩
  | core j =>
    exact ⟨_, kh, by simp [dist, raw, Ne.symm (show j ≠ i by simpa using nt)]⟩
  | dest j a b r =>
    by_cases same : j = i
    · subst j
      rw [ownDist]
      cases v
      · exact ⟨_, new (j := right i b) (by cases b <;> simp [side]),
          by simp [dist, raw, arm]⟩
      · exact ⟨_, new (j := left i a) (by cases a <;> simp [side]),
          by simp [dist, raw, arm]⟩
    by_cases endpoint : i = left j a ∨ i = right j b
    · exact ⟨_, keep (y := dest j a b r) nt (by simp [raw, arm, endpoint]),
        by simp [dist, raw, arm, endpoint]⟩
    · exact ⟨_, kh, by simp only [dist, raw, arm, ite_eq_right endpoint, ite_eq_right (Ne.symm same)]
                       simp⟩

/-- A destination of player i has exactly two possible intermediaries.
If both links are missing, i would have to pay for all three copies. -/
lemma hit (h : Stable s) (i : I) (a b : Bool) :
    Edge s (core i) (core (left i a)) ∨ Edge s (core i) (core (right i b)) := by
  by_contra bad
  have must (r : Fin 3) : dest i a b r ∈ s (core i) := by
    obtain ⟨y, edge, lt⟩ := h.near (core i) (dest i a b r) (by simp)
    rw [ownDist] at lt
    by_cases direct : y = dest i a b r
    · subst y
      exact edge.resolve_right (noGift h i a b r)
    rw [dist, ite_eq_right direct] at lt
    cases y with
    | core j =>
      by_cases ends : j = left i a ∨ j = right i b
      · rcases ends with rfl | rfl
        · exact (bad (.inl edge)).elim
        · exact (bad (.inr edge)).elim
      · simp only [raw, arm, ite_eq_right ends] at lt
        split at lt <;> omega
    | _ => simp [raw] at lt
  let D : Finset Point := {dest i a b 0, dest i a b 1, dest i a b 2}
  have sub : D ⊆ s (core i) := by
    intro y hy
    simp only [D, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> exact must _
  have long : ∀ y ∈ D, raw (core i) y ≠ 4 := by
    intro y hy
    simp only [D, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> simp [raw, arm, (ports i a b).1.symm,
      (ports i a b).2.symm]
  have upper := (switch h i true D sub long).trans
    (card_le_card (sdiff_subset (s := side i true) (t := free s i)))
  have sz : D.card = 3 := by simp [D]
  rw [sz, two] at upper
  omega

lemma covered (h : Stable s) (i : I) :
    ∃ v, ∀ j ∈ side i v, Edge s (core i) (core j) := by
  by_cases hl : ∀ a, Edge s (core i) (core (left i a))
  · refine ⟨true, ?_⟩
    intro j hj
    simp [side] at hj
    rcases hj with rfl | rfl <;> apply hl
  · push Not at hl
    obtain ⟨a, na⟩ := hl
    refine ⟨false, ?_⟩
    intro j hj
    simp [side] at hj
    rcases hj with rfl | rfl
    · exact (hit h i a false).resolve_left na
    · exact (hit h i a true).resolve_left na

lemma splitPairs : ∀ i, Disjoint (side i true) (side i false) ∧
    side i true ∪ side i false = univ.erase i := by decide

lemma budget (h : Stable s) (i : I) :
    (paid s i).card + (paid s i).card + (free s i).card ≤ 4 := by
  let D := (paid s i).map emb
  have sub : D ⊆ s (core i) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact (mem_filter.mp hj).2
  have long : ∀ y ∈ D, raw (core i) y ≠ 4 := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_map.mp hy
    exact Nat.ne_of_gt (by change 4 < 5; decide)
  have both := Nat.add_le_add (switch h i true D sub long) (switch h i false D sub long)
  have dj : Disjoint (side i true \ free s i) (side i false \ free s i) :=
    (splitPairs i).1.mono sdiff_subset sdiff_subset
  rw [← card_union_of_disjoint dj, ← union_sdiff_distrib, (splitPairs i).2] at both
  have incl : free s i ⊆ univ.erase i := by
    intro j hj
    refine mem_erase.mpr ⟨?_, mem_univ j⟩
    rintro rfl
    exact h.noLoop _ (mem_filter.mp hj).2
  have size : (univ.erase i).card = 4 := by simp [I]
  have hk := card_sdiff_add_card_eq_card incl
  have dd : D.card = (paid s i).card := card_map emb
  omega

/-- Each of five agents picks a pair. All 32 choices cover at least seven
undirected edges. We count each such edge at both of its endpoints. -/
def need (b : I → Bool) (i j : I) : ℕ :=
  if j ∈ side i (b i) ∨ i ∈ side j (b j) then 1 else 0

def flags (a b c d e : Bool) (i : I) : Bool :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

set_option maxHeartbeats 1200000 in
lemma seven (f : I → Bool) : 14 ≤ ∑ i, ∑ j, need f i j := by
  have h : ∀ a b c d e : Bool, 14 ≤ ∑ i, ∑ j, need (flags a b c d e) i j := by
    decide +kernel
  have eq : flags (f 0) (f 1) (f 2) (f 3) (f 4) = f := by
    funext i
    fin_cases i <;> rfl
  simpa only [eq] using h (f 0) (f 1) (f 2) (f 3) (f 4)

lemma impossible (h : Stable s) : False := by
  have bal : ∑ i, (free s i).card = ∑ i, (paid s i).card := by
    simp only [free, paid, card_filter]
    exact sum_comm
  have upper := sum_le_sum (s := univ) (fun i _ => budget h i)
  simp only [sum_add_distrib, bal, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at upper
  choose v hv using covered h
  have below (i j : I) : need v i j ≤
      (if core j ∈ s (core i) then 1 else 0) + (if core i ∈ s (core j) then 1 else 0) := by
    unfold need
    split
    · next hab =>
      have edge : Edge s (core i) (core j) := by
        rcases hab with a | b
        · exact hv i j a
        · exact Or.symm (hv j i b)
      rcases edge with x | x <;> simp [x]
    · exact Nat.zero_le _
  have row (i : I) : ∑ j, need v i j ≤ (paid s i).card + (free s i).card := by
    simp only [paid, free, card_filter, ← sum_add_distrib]
    exact sum_le_sum (fun j _ => below i j)
  have lo := (seven v).trans (sum_le_sum (fun i _ => row i))
  rw [sum_add_distrib, bal] at lo
  omega

end FivePlayers

open FivePlayers FivePlayers.Point

/-- The universal equilibrium existence claim is false. -/
theorem BR.solution : ¬ Boundless.Problems.Curated.GreedyRoutingReachabilityNash.Goal := by
  intro allMetrics
  let e := Fintype.equivFin Point
  have hn : 2 ≤ Fintype.card Point := by
    have h := Fintype.card_le_of_injective core emb.injective
    exact le_trans (show 2 ≤ Fintype.card I by decide) h
  obtain ⟨s, h⟩ := allMetrics _ hn (metric e)
  exact impossible (transfer e s h)
