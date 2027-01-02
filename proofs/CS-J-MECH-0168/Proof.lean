import Mathlib.Tactic
import Boundless.Problems.Curated.NashSolvabilityOfFiniteNPersonDeterministic



namespace DriveCurated.Batch242.TC1228
namespace TreeSolution

open Classical

variable {n v : Nat} (G : DGGame n v)

/-- A rank certifies the rooted nonterminal component: every edge is towards a child,
    towards the unique parent, or a loop. Terminal exits may be shared arbitrarily.
    This includes bidirected trees, with terminal exits not necessarily leaves. -/
structure BackEdgeRank where
  rank : Fin v → Nat
  bound : ∀ u, rank u < v
  root : rank G.v0 = 0
  equal_loop : ∀ u w, G.isTerminal u = false → G.isTerminal w = false →
    G.adj u w = true → rank u = rank w → u = w
  unique_parent : ∀ u a b, G.isTerminal u = false →
    G.isTerminal a = false → G.isTerminal b = false →
    G.adj a u = true → G.adj b u = true →
    rank a < rank u → rank b < rank u → a = b

lemma has_move (u : Fin v) (ht : G.isTerminal u = false) :
    ∃ w : Fin v, G.adj u w = true := by
  by_contra! hh
  have hx : G.isTerminal u = true := by
    simp [DGGame.isTerminal, hh]
  rw [hx] at ht
  contradiction

noncomputable def moves (u : Fin v) : Finset (Fin v) :=
  Finset.univ.filter (fun w => G.adj u w = true)

lemma mem_moves (u w : Fin v) : w ∈ moves G u ↔ G.adj u w = true := by
  simp [moves]

noncomputable def bestMove (u : Fin v) (value : Fin v → Option (Fin v)) : Fin v :=
  if ht : G.isTerminal u = false then
    Classical.choose
      (Finset.exists_max_image (moves G u)
        (fun w => G.payoff (G.owner u) (value w))
        (by
          obtain ⟨w, hw⟩ := has_move G u ht
          exact ⟨w, (mem_moves G u w).2 hw⟩))
  else u

lemma bestMove_spec (u : Fin v) (value : Fin v → Option (Fin v))
    (ht : G.isTerminal u = false) :
    G.adj u (bestMove G u value) = true ∧
    ∀ w, G.adj u w = true →
      G.payoff (G.owner u) (value w) ≤ G.payoff (G.owner u) (value (bestMove G u value)) := by
  classical
  unfold bestMove
  rw [dif_pos ht]
  have hs := Classical.choose_spec
      (Finset.exists_max_image (moves G u)
        (fun w => G.payoff (G.owner u) (value w))
        (by
          obtain ⟨w, hw⟩ := has_move G u ht
          exact ⟨w, (mem_moves G u w).2 hw⟩))
  exact ⟨(mem_moves G u _).1 hs.1, fun w hw => hs.2 w ((mem_moves G u w).2 hw)⟩

variable (R : BackEdgeRank G)

/-- An exit to a terminal wins that outcome; a move back or a loop cycles.
    A forward edge continues the decreasing rank countdown. -/
noncomputable def solve (u : Fin v) : Fin v × Option (Fin v) :=
  if G.isTerminal u = true then (u, some u)
  else
    let value : Fin v → Option (Fin v) := fun w =>
      if G.isTerminal w = true then some w
      else if h : R.rank u < R.rank w then (solve w).2
      else none
    let w := bestMove G u value
    (w, value w)
termination_by v - R.rank u
decreasing_by
  have hu := R.bound u
  have hw := R.bound w
  omega

noncomputable def solvedStrat : Fin v → Fin v := fun u => (solve G R u).1
noncomputable def solvedValue : Fin v → Option (Fin v) := fun u => (solve G R u).2

noncomputable def candidate (u w : Fin v) : Option (Fin v) :=
  if G.isTerminal w = true then some w
  else if R.rank u < R.rank w then solvedValue G R w
  else none

lemma solve_terminal (u : Fin v) (ht : G.isTerminal u = true) :
    solvedValue G R u = some u := by
  unfold solvedValue
  rw [solve]
  simp [ht]

lemma solve_nonterminal (u : Fin v) (ht : G.isTerminal u = false) :
    solvedStrat G R u = bestMove G u (candidate G R u) ∧
    solvedValue G R u = candidate G R u (solvedStrat G R u) := by
  have heq : solve G R u =
      (let w := bestMove G u (candidate G R u); (w, candidate G R u w)) := by
    rw [solve]
    simp only [ht, Bool.false_eq_true, if_false]
    rfl
  exact ⟨congrArg Prod.fst heq, by
    change (solve G R u).2 = candidate G R u (solve G R u).1
    rw [heq]⟩

theorem solved_valid : ValidStrat G (solvedStrat G R) := by
  intro u ht
  rw [(solve_nonterminal G R u ht).1]
  exact (bestMove_spec G u (candidate G R u) ht).1

lemma solved_max (u w : Fin v) (ht : G.isTerminal u = false) (hw : G.adj u w = true) :
    G.payoff (G.owner u) (candidate G R u w) ≤
    G.payoff (G.owner u) (solvedValue G R u) := by
  obtain ⟨ha, hb⟩ := solve_nonterminal G R u ht
  rw [hb, ha]
  exact (bestMove_spec G u (candidate G R u) ht).2 w hw

/-- Forward-game value for any stationary profile, with a return to a parent
    interpreted as the cyclic outcome. -/
noncomputable def forward (strat : Fin v → Fin v) (u : Fin v) : Option (Fin v) :=
  if G.isTerminal u = true then some u
  else
    let w := strat u
    if G.isTerminal w = true then some w
    else if h : R.rank u < R.rank w then forward strat w else none
termination_by v - R.rank u
decreasing_by
  have hu := R.bound u
  have hw := R.bound (strat u)
  change R.rank u < R.rank (strat u) at h
  omega

/-- A whole-player unilateral deviation, not just a single vertex change,
    cannot improve the forward value. -/
theorem forward_no_gain (p : Fin n) (strat' : Fin v → Fin v)
    (hv : ValidStrat G strat')
    (hagree : ∀ u, G.owner u ≠ p → strat' u = solvedStrat G R u)
    (u : Fin v) : G.payoff p (forward G R strat' u) ≤ G.payoff p (solvedValue G R u) := by
  by_cases ht : G.isTerminal u = true
  · rw [forward, solve_terminal G R u ht]
    simp [ht]
  have hnt : G.isTerminal u = false := Bool.eq_false_of_not_eq_true ht
  let w := strat' u
  have hlocal : G.payoff p (candidate G R u w) ≤ G.payoff p (solvedValue G R u) := by
    by_cases hp : G.owner u = p
    · rw [← hp]
      exact solved_max G R u w hnt (hv u hnt)
    · have heq : w = solvedStrat G R u := hagree u hp
      rw [heq, ← (solve_nonterminal G R u hnt).2]
  rw [forward]
  simp only [ht, if_false]
  change G.payoff p (if G.isTerminal w = true then some w else
    if R.rank u < R.rank w then forward G R strat' w else none) ≤ _
  by_cases ht' : G.isTerminal w = true
  · simpa [candidate, ht'] using hlocal
  by_cases hlt : R.rank u < R.rank w
  · have hrec := forward_no_gain p strat' hv hagree w
    exact le_trans (by simpa [ht', hlt] using hrec)
      (by simpa [candidate, ht', hlt] using hlocal)
  · simpa [candidate, ht', hlt] using hlocal
termination_by v - R.rank u
decreasing_by
  have hu := R.bound u
  have hw := R.bound w
  dsimp [w] at hlt hw
  omega

lemma forward_solved (u : Fin v) :
    forward G R (solvedStrat G R) u = solvedValue G R u := by
  by_cases ht : G.isTerminal u = true
  · rw [forward, solve_terminal G R u ht]
    simp [ht]
  have hnt : G.isTerminal u = false := Bool.eq_false_of_not_eq_true ht
  let w := solvedStrat G R u
  rw [forward, (solve_nonterminal G R u hnt).2]
  simp only [ht, if_false, candidate]
  change (if G.isTerminal w = true then some w else
    if R.rank u < R.rank w then forward G R (solvedStrat G R) w else none) =
    (if G.isTerminal w = true then some w else
    if R.rank u < R.rank w then solvedValue G R w else none)
  by_cases ht' : G.isTerminal w = true
  · simp [ht']
  by_cases hlt : R.rank u < R.rank w
  · simp only [ht', if_false, hlt, if_true]
    exact forward_solved w
  · simp [ht', hlt]
termination_by v - R.rank u
decreasing_by
  have hu := R.bound u
  have hw := R.bound w
  dsimp [w] at hlt hw
  omega

/-- Every finite fuel evaluation stays cyclic on an actual two-cycle. -/
lemma play_cycle (strat : Fin v → Fin v) (a b : Fin v)
    (ha : G.isTerminal a = false) (hb : G.isTerminal b = false)
    (hab : strat a = b) (hba : strat b = a) (fuel : Nat) :
    playSteps G strat fuel a = none ∧ playSteps G strat fuel b = none := by
  induction fuel with
  | zero => simp [playSteps, ha, hb]
  | succ k ih => simp [playSteps, ha, hb, hab, hba, ih]

/-- A reached nonterminal either is the root, or has actually been reached from a
    nonterminal parent with strictly smaller rank. -/
def Entry (strat : Fin v → Fin v) (u : Fin v) : Prop :=
  R.rank u = 0 ∨ ∃ a : Fin v, G.isTerminal a = false ∧
    G.adj a u = true ∧ R.rank a < R.rank u ∧ strat a = u

/-- The rank-one retreat rule is exact on *all* profiles, including deviations.
    After following forward edges a backwards move can only return to the
    preceding vertex, hence creates an actual stationary 2-cycle. -/
theorem play_forward_eq (hB : IsBidirected G) (strat : Fin v → Fin v)
    (hv : ValidStrat G strat) (fuel : Nat) (u : Fin v)
    (hcap : v ≤ R.rank u + fuel) (he : Entry G R strat u) :
    playSteps G strat fuel u = forward G R strat u := by
  induction fuel generalizing u with
  | zero =>
    have hu := R.bound u
    omega
  | succ k ih =>
    by_cases ht : G.isTerminal u = true
    · rw [forward]
      simp [playSteps, ht]
    have hu : G.isTerminal u = false := Bool.eq_false_of_not_eq_true ht
    let w := strat u
    have hed : G.adj u w = true := hv u hu
    rw [forward]
    simp only [playSteps, ht, if_false]
    change playSteps G strat k w =
      (if G.isTerminal w = true then some w else
        if R.rank u < R.rank w then forward G R strat w else none)
    by_cases ht' : G.isTerminal w = true
    · cases k <;> simp [playSteps, ht']
    have hw : G.isTerminal w = false := Bool.eq_false_of_not_eq_true ht'
    by_cases hlt : R.rank u < R.rank w
    · simp only [ht', if_false, hlt, if_true]
      exact ih w (by omega) (Or.inr ⟨u, hu, hed, hlt, rfl⟩)
    simp only [ht', if_false, hlt]
    by_cases heq : R.rank u = R.rank w
    · have hew : u = w := R.equal_loop u w hu hw hed heq
      have hself : strat u = u := hew.symm
      rw [← hew]
      exact (play_cycle G strat u u hu hu hself hself k).1
    have hback : R.rank w < R.rank u := by omega
    have hrev : G.adj w u = true := by rw [← hB u w hu hw]; exact hed
    rcases he with hr | ⟨a, ha, hau, hlt', hstr⟩
    · omega
    have hw_a : w = a := R.unique_parent u w a hu hw ha hrev hau hback hlt'
    have hwu : strat w = u := by rw [hw_a, hstr]
    exact (play_cycle G strat u w hu hw rfl hwu k).2

theorem root_value_eq (hB : IsBidirected G) (strat : Fin v → Fin v)
    (hv : ValidStrat G strat) :
    playOutcome G strat = forward G R strat G.v0 :=
  play_forward_eq G R hB strat hv v G.v0 (by omega) (Or.inl R.root)

/-- The original catalogue Nash predicate, not a history-dependent equilibrium,
    holds for every bidirected ranked unique-parent game. -/
theorem nash_of_ranked_tree (R : BackEdgeRank G) (hB : IsBidirected G) :
    ∃ strat : Fin v → Fin v, IsNashEquilibrium G strat := by
  refine ⟨solvedStrat G R, solved_valid G R, ?_⟩
  intro p strat' hv hagree
  rw [root_value_eq G R hB strat' hv,
    root_value_eq G R hB (solvedStrat G R) (solved_valid G R),
    forward_solved G R]
  exact forward_no_gain G R p strat' hv hagree G.v0

end TreeSolution
end DriveCurated.Batch242.TC1228


namespace DriveCurated.Batch242.TC1228
namespace Deviations
open Classical
variable {n v : Nat} (G : DGGame n v) (σ : Fin v → Fin v) (p : Fin n)

def Edge (u w : Fin v) : Prop :=
  G.isTerminal u = false ∧ G.adj u w = true ∧ (G.owner u ≠ p → w = σ u)

def Agrees (τ : Fin v → Fin v) : Prop :=
  ∀ u, G.owner u ≠ p → τ u = σ u

inductive Walk : Nat → Fin v → Fin v → Prop where
  | nil (u) : Walk 0 u u
  | cons {k u w z} : Edge G σ p u w → Walk k w z → Walk (k+1) u z

lemma walk_zero {u z : Fin v} (hw : Walk G σ p 0 u z) : u=z := by cases hw; rfl

lemma walk_succ {k : Nat} {u z : Fin v} (hw : Walk G σ p (k+1) u z) :
    ∃ w, Edge G σ p u w ∧ Walk G σ p k w z := by
  cases hw with
  | cons he hw => exact ⟨_,he,hw⟩

lemma move_edge (τ : Fin v → Fin v) (hv : ValidStrat G τ)
    (ha : Agrees G σ p τ) (u : Fin v) (ht : G.isTerminal u = false) :
    Edge G σ p u (τ u) := ⟨ht,hv u ht,ha u⟩

lemma terminal_walk_of_play (τ : Fin v → Fin v) (hv : ValidStrat G τ)
    (ha : Agrees G σ p τ) (fuel : Nat) (u z : Fin v)
    (h : playSteps G τ fuel u = some z) :
    G.isTerminal z = true ∧ ∃ k ≤ fuel, Walk G σ p k u z := by
  induction fuel generalizing u with
  | zero =>
    by_cases ht : G.isTerminal u = true
    · simp [playSteps,ht] at h
      subst z
      exact ⟨ht,0,by omega,Walk.nil u⟩
    · simp [playSteps,ht] at h
  | succ k ih =>
    by_cases ht : G.isTerminal u = true
    · simp [playSteps,ht] at h
      subst z
      exact ⟨ht,0,by omega,Walk.nil u⟩
    · have ht' : G.isTerminal u = false := Bool.eq_false_of_not_eq_true ht
      simp [playSteps,ht] at h
      obtain ⟨hz,j,hj,hwalk⟩ := ih (τ u) h
      exact ⟨hz,j+1,by omega,Walk.cons (move_edge G σ p τ hv ha u ht') hwalk⟩

def Reach (u z : Fin v) : Prop := ∃ k, Walk G σ p k u z

noncomputable def dist (u z : Fin v) : Nat := if h : Reach G σ p u z then Nat.find h else 0

lemma dist_spec (u z : Fin v) (h : Reach G σ p u z) :
    Walk G σ p (dist G σ p u z) u z := by
  rw [dist,dif_pos h]
  exact Nat.find_spec h

lemma dist_le (u z : Fin v) (k : Nat) (hw : Walk G σ p k u z) :
    dist G σ p u z ≤ k := by
  have h : Reach G σ p u z := ⟨k,hw⟩
  rw [dist,dif_pos h]
  exact Nat.find_min' h hw

lemma dist_step (u z : Fin v) (h : Reach G σ p u z) (hne : u ≠ z) :
    ∃ w, Edge G σ p u w ∧ Reach G σ p w z ∧ dist G σ p w z < dist G σ p u z := by
  have hw := dist_spec G σ p u z h
  generalize he : dist G σ p u z = k at hw ⊢
  cases k with
  | zero => exact False.elim (hne (walk_zero G σ p hw))
  | succ k =>
    obtain ⟨w,hed,hwalk⟩ := walk_succ G σ p hw
    exact ⟨w,hed,⟨k,hwalk⟩,Nat.lt_succ_of_le (dist_le G σ p w z k hwalk)⟩

/-- Memoryless deviation routing toward the target by descending the
    shortest path length. No history-dependent cheating is needed. -/
noncomputable def route (z u : Fin v) : Fin v :=
  if h : Reach G σ p u z ∧ u≠z then
    Classical.choose (dist_step G σ p u z h.1 h.2)
  else σ u

lemma route_spec (u z : Fin v) (hr : Reach G σ p u z) (hne : u≠z) :
    Edge G σ p u (route G σ p z u) ∧ Reach G σ p (route G σ p z u) z ∧
      dist G σ p (route G σ p z u) z < dist G σ p u z := by
  rw [route,dif_pos ⟨hr,hne⟩]
  exact Classical.choose_spec (dist_step G σ p u z hr hne)

lemma route_valid (hv : ValidStrat G σ) (z : Fin v) :
    ValidStrat G (route G σ p z) := by
  intro u ht
  by_cases h : Reach G σ p u z ∧ u≠z
  · exact (route_spec G σ p u z h.1 h.2).1.2.1
  · rw [route,dif_neg h]
    exact hv u ht

lemma route_agrees (z : Fin v) : Agrees G σ p (route G σ p z) := by
  intro u ho
  by_cases h : Reach G σ p u z ∧ u≠z
  · exact (route_spec G σ p u z h.1 h.2).1.2.2 ho
  · rw [route,dif_neg h]

lemma route_reaches (z : Fin v) (hz : G.isTerminal z = true)
    (fuel : Nat) (u : Fin v) (hr : Reach G σ p u z)
    (hf : dist G σ p u z ≤ fuel) :
    playSteps G (route G σ p z) fuel u = some z := by
  induction fuel generalizing u with
  | zero =>
    have h0 : dist G σ p u z = 0 := by omega
    have hw := dist_spec G σ p u z hr
    rw [h0] at hw
    have he := walk_zero G σ p hw
    subst u
    simp [playSteps,hz]
  | succ k ih =>
    by_cases he : u=z
    · subst u
      simp [playSteps,hz]
    · obtain ⟨hd,hre,hlt⟩ := route_spec G σ p u z hr he
      simp only [playSteps,hd.1,Bool.false_eq_true,ite_false]
      exact ih _ hre (by omega)

theorem terminal_deviation_iff (hv : ValidStrat G σ) (z : Fin v) :
    (∃ τ, ValidStrat G τ ∧ Agrees G σ p τ ∧ playOutcome G τ = some z) ↔
    G.isTerminal z=true ∧ ∃ k≤v, Walk G σ p k G.v0 z := by
  constructor
  · rintro ⟨τ,hτ,ha,ho⟩
    exact terminal_walk_of_play G σ p τ hτ ha v G.v0 z ho
  · rintro ⟨hz,k,hk,hw⟩
    let τ := route G σ p z
    exact ⟨τ,route_valid G σ p hv z,route_agrees G σ p z,
      route_reaches G σ p z hz v G.v0 ⟨k,hw⟩ ((dist_le G σ p G.v0 z k hw).trans hk)⟩

/-- Any nonterminal controlled trap containing the root yields a stationary
    deviation whose outcome is the unique cycle. -/
def Trap (S : Set (Fin v)) : Prop :=
  G.v0 ∈ S ∧ ∀ u ∈ S, ∃ w ∈ S, Edge G σ p u w

noncomputable def trapRoute (S : Set (Fin v)) (hS : Trap G σ p S) (u : Fin v) : Fin v :=
  if hu : u ∈ S then Classical.choose (hS.2 u hu) else σ u

lemma trapRoute_spec (S : Set (Fin v)) (hS : Trap G σ p S) (u : Fin v) (hu : u∈S) :
    trapRoute G σ p S hS u ∈ S ∧ Edge G σ p u (trapRoute G σ p S hS u) := by
  rw [trapRoute,dif_pos hu]
  exact Classical.choose_spec (hS.2 u hu)

lemma trapRoute_valid (hv : ValidStrat G σ) (S : Set (Fin v)) (hS : Trap G σ p S) :
    ValidStrat G (trapRoute G σ p S hS) := by
  intro u ht
  by_cases hu : u∈S
  · exact (trapRoute_spec G σ p S hS u hu).2.2.1
  · rw [trapRoute,dif_neg hu]
    exact hv u ht

lemma trapRoute_agrees (S : Set (Fin v)) (hS : Trap G σ p S) :
    Agrees G σ p (trapRoute G σ p S hS) := by
  intro u ho
  by_cases hu : u∈S
  · exact (trapRoute_spec G σ p S hS u hu).2.2.2 ho
  · rw [trapRoute,dif_neg hu]

lemma trapRoute_cycles (S : Set (Fin v)) (hS : Trap G σ p S)
    (fuel : Nat) (u : Fin v) (hu : u ∈ S) :
    playSteps G (trapRoute G σ p S hS) fuel u = none := by
  induction fuel generalizing u with
  | zero =>
    have ht := (trapRoute_spec G σ p S hS u hu).2.1
    simp [playSteps,ht]
  | succ k ih =>
    obtain ⟨hw,he⟩ := trapRoute_spec G σ p S hS u hu
    simp [playSteps,he.1,ih _ hw]

def iterate (_G : DGGame n v) (τ : Fin v → Fin v) (u : Fin v) : Nat → Fin v
  | 0 => u
  | k+1 => τ (iterate _G τ u k)

lemma iterate_shift (τ : Fin v → Fin v) (u : Fin v) (k : Nat) :
    iterate G τ (τ u) k = iterate G τ u (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterate,ih]

lemma none_iterate (τ : Fin v → Fin v) (fuel : Nat) (u : Fin v)
    (ho : playSteps G τ fuel u = none) :
    ∀ k ≤ fuel, G.isTerminal (iterate G τ u k) = false := by
  induction fuel generalizing u with
  | zero =>
    intro k hk
    have : k=0 := by omega
    subst k
    cases ht : G.isTerminal u <;> simp [playSteps,ht,iterate] at ho ⊢
  | succ f ih =>
    have ht : G.isTerminal u=false := by
      cases he : G.isTerminal u <;> simp [playSteps,he] at ho ⊢
    have hn : playSteps G τ f (τ u) = none := by simpa [playSteps,ht] using ho
    intro k hk
    cases k with
    | zero => exact ht
    | succ k =>
      rw [← iterate_shift G τ u k]
      exact ih (τ u) hn k (by omega)

/-- Finite fuel in the original evaluator is sufficient: if the play has no
    terminal within v moves, the prefix of its v+1 visited states contains a
    repeat. The prefix up to that repeat is a certified controlled trap. -/
theorem trap_of_cycle (τ : Fin v → Fin v) (hv : ValidStrat G τ)
    (ha : Agrees G σ p τ) (ho : playOutcome G τ = none) :
    ∃ S : Set (Fin v), Trap G σ p S := by
  let f : Fin (v+1) → Fin v := fun j => iterate G τ G.v0 j.val
  have hni : ¬ Function.Injective f := by
    intro h
    have hc := Fintype.card_le_of_injective f h
    simp at hc
  obtain ⟨a,b,he,hne⟩ := Function.not_injective_iff.mp hni
  have hab : a.val < b.val ∨ b.val < a.val := by
    have hne' : a.val ≠ b.val := fun e => hne (Fin.ext e)
    omega
  obtain ⟨l,k,hlk,hkv,hrep⟩ :
      ∃ l k : Nat, l<k ∧ k≤v ∧ iterate G τ G.v0 l = iterate G τ G.v0 k := by
    rcases hab with hab|hba
    · exact ⟨a.val,b.val,hab,by omega,he⟩
    · exact ⟨b.val,a.val,hba,by omega,he.symm⟩
  let S : Set (Fin v) := {u | ∃ j < k, iterate G τ G.v0 j = u}
  refine ⟨S,⟨⟨0,by omega,rfl⟩,?_⟩⟩
  intro u hu
  obtain ⟨j,hj,rfl⟩ := hu
  have ht := none_iterate G τ v G.v0 ho j (by omega)
  refine ⟨τ (iterate G τ G.v0 j),?_,move_edge G σ p τ hv ha _ ht⟩
  by_cases hnext : j+1<k
  · exact ⟨j+1,hnext,rfl⟩
  · have heq : j+1=k := by omega
    refine ⟨l,hlk,?_⟩
    rw [hrep,← heq]
    rfl

theorem cycle_deviation_iff (hv : ValidStrat G σ) :
    (∃ τ, ValidStrat G τ ∧ Agrees G σ p τ ∧ playOutcome G τ = none) ↔
    ∃ S : Set (Fin v), Trap G σ p S := by
  constructor
  · rintro ⟨τ,hτ,ha,ho⟩
    exact trap_of_cycle G σ p τ hτ ha ho
  · rintro ⟨S,hS⟩
    exact ⟨trapRoute G σ p S hS,trapRoute_valid G σ p hv S hS,
      trapRoute_agrees G σ p S hS,trapRoute_cycles G σ p S hS v G.v0 hS.1⟩

/-- Exact local-deviation criterion for Nash equilibria of the catalogue:
    only terminal reachability and reachable nonterminal traps need checking. -/
theorem nash_iff_reach_trap :
    IsNashEquilibrium G σ ↔ ValidStrat G σ ∧
      (∀ (p : Fin n) (z : Fin v), G.isTerminal z=true →
        (∃ k≤v, Walk G σ p k G.v0 z) →
        G.payoff p (some z) ≤ G.payoff p (playOutcome G σ)) ∧
      (∀ p : Fin n, (∃ S : Set (Fin v), Trap G σ p S) →
        G.payoff p none ≤ G.payoff p (playOutcome G σ)) := by
  constructor
  · rintro ⟨hv,hn⟩
    refine ⟨hv,?_,?_⟩
    · intro p z hz hw
      obtain ⟨τ,hτ,ha,ho⟩ := (terminal_deviation_iff G σ p hv z).2 ⟨hz,hw⟩
      rw [← ho]
      exact hn p τ hτ ha
    · intro p hS
      obtain ⟨τ,hτ,ha,ho⟩ := (cycle_deviation_iff G σ p hv).2 hS
      rw [← ho]
      exact hn p τ hτ ha
  · rintro ⟨hv,ht,hc⟩
    refine ⟨hv,?_⟩
    intro p τ hτ ha
    cases ho : playOutcome G τ with
    | none => exact hc p ((cycle_deviation_iff G σ p hv).1 ⟨τ,hτ,ha,ho⟩)
    | some z =>
      obtain ⟨hz,hw⟩ := (terminal_deviation_iff G σ p hv z).1 ⟨τ,hτ,ha,ho⟩
      exact ht p z hz hw

end Deviations
end DriveCurated.Batch242.TC1228


namespace DriveCurated.Batch242.TC1228
namespace Deviations

variable {n v : Nat} (G : DGGame n v) (σ : Fin v → Fin v) (p : Fin n)

lemma route_dist_eq (u z : Fin v) (hr : Reach G σ p u z) (hu : u ≠ z) :
    dist G σ p (route G σ p z u) z + 1 = dist G σ p u z := by
  obtain ⟨hed,hreachable,hlt⟩ := route_spec G σ p u z hr hu
  have hw := Walk.cons hed (dist_spec G σ p _ z hreachable)
  have hle := dist_le G σ p u z _ hw
  omega

lemma dist_iterate (u z : Fin v) (hr : Reach G σ p u z) (k : Nat)
    (hk : k≤dist G σ p u z) :
    Reach G σ p (iterate G (route G σ p z) u k) z ∧
    dist G σ p (iterate G (route G σ p z) u k) z = dist G σ p u z-k := by
  induction k with
  | zero => simpa [iterate] using hr
  | succ k ih =>
    obtain ⟨hreach,he⟩ := ih (by omega)
    let a := iterate G (route G σ p z) u k
    have hne : a≠z := by
      intro hh
      have h0 : dist G σ p a z≤0 := dist_le G σ p a z 0 (by rw [hh]; exact Walk.nil z)
      change dist G σ p a z=dist G σ p u z-k at he
      omega
    obtain ⟨hx,hr',hd⟩ := route_spec G σ p a z hreach hne
    have heq := route_dist_eq G σ p a z hreach hne
    change Reach G σ p (route G σ p z a) z ∧
      dist G σ p (route G σ p z a) z = dist G σ p u z-(k+1)
    change dist G σ p a z=dist G σ p u z-k at he
    exact ⟨hr',by omega⟩

/-- Every reachable terminal has a memoryless route of fewer than v edges.
    The route has pairwise distinct distance labels, so injects d+1 vertices
    into the actual finite vertex type. -/
theorem dist_lt_card (u z : Fin v) (hr : Reach G σ p u z) : dist G σ p u z < v := by
  let d := dist G σ p u z
  let f : Fin (d+1) → Fin v := fun i => iterate G (route G σ p z) u i.val
  have hf : Function.Injective f := by
    intro i j hij
    have hi : i.val≤d := by omega
    have hj : j.val≤d := by omega
    have hi' := (dist_iterate G σ p u z hr i.val hi).2
    have hj' := (dist_iterate G σ p u z hr j.val hj).2
    change f i = f j at hij
    change dist G σ p (f i) z=d-i.val at hi'
    change dist G σ p (f j) z=d-j.val at hj'
    rw [hij,hj'] at hi'
    apply Fin.ext
    omega
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hc
  omega

lemma reach_bounded (u z : Fin v) (hr : Reach G σ p u z) :
    ∃ k≤v, Walk G σ p k u z :=
  ⟨dist G σ p u z,(dist_lt_card G σ p u z hr).le,dist_spec G σ p u z hr⟩

theorem terminal_deviation_iff_unbounded (hv : ValidStrat G σ) (z : Fin v) :
    (∃ τ, ValidStrat G τ ∧ Agrees G σ p τ ∧ playOutcome G τ = some z) ↔
    G.isTerminal z=true ∧ Reach G σ p G.v0 z := by
  rw [terminal_deviation_iff G σ p hv z]
  constructor
  · rintro ⟨hz,k,_,hk⟩
    exact ⟨hz,k,hk⟩
  · rintro ⟨hz,hr⟩
    exact ⟨hz,reach_bounded G σ p G.v0 z hr⟩

/-- General Nash criterion with ordinary finite-graph reachability. -/
theorem nash_iff_unbounded :
    IsNashEquilibrium G σ ↔ ValidStrat G σ ∧
      (∀ (p : Fin n) (z : Fin v), G.isTerminal z=true →
        Reach G σ p G.v0 z →
        G.payoff p (some z) ≤ G.payoff p (playOutcome G σ)) ∧
      (∀ p : Fin n, (∃ S : Set (Fin v), Trap G σ p S) →
        G.payoff p none ≤ G.payoff p (playOutcome G σ)) := by
  rw [nash_iff_reach_trap]
  constructor
  · rintro ⟨hv,ht,hc⟩
    exact ⟨hv,fun p z hz hr => ht p z hz (reach_bounded G σ p _ _ hr),hc⟩
  · rintro ⟨hv,ht,hc⟩
    refine ⟨hv,?_,hc⟩
    intro p z hz hw
    obtain ⟨k,_,hk⟩ := hw
    exact ht p z hz ⟨k,hk⟩

end Deviations
end DriveCurated.Batch242.TC1228


namespace DriveCurated.Batch242.TC1228
namespace Stationary
open Deviations
variable {n v : Nat} (G : DGGame n v) (σ : Fin v → Fin v)

/-- Trace of the actual stationary decision at every nonterminal step. -/
inductive Trace : Nat → Fin v → Fin v → Prop where
  | nil (u) : Trace 0 u u
  | cons {k u z} : G.isTerminal u=false → Trace k (σ u) z → Trace (k+1) u z

theorem trace_of_terminal (fuel : Nat) (u z : Fin v)
    (h : playSteps G σ fuel u=some z) :
    G.isTerminal z=true ∧ ∃ k≤fuel, Trace G σ k u z := by
  induction fuel generalizing u with
  | zero =>
    by_cases ht : G.isTerminal u=true
    · simp [playSteps,ht] at h
      subst u
      exact ⟨ht,0,by omega,Trace.nil z⟩
    · simp [playSteps,ht] at h
  | succ fuel ih =>
    by_cases ht : G.isTerminal u=true
    · simp [playSteps,ht] at h
      subst u
      exact ⟨ht,0,by omega,Trace.nil z⟩
    · have ht' := Bool.eq_false_of_not_eq_true ht
      simp [playSteps,ht] at h
      obtain ⟨hz,k,hk,hw⟩ := ih (σ u) h
      exact ⟨hz,k+1,by omega,Trace.cons ht' hw⟩

theorem trace_eval {k : Nat} {u z : Fin v} (tr : Trace G σ k u z)
    (hz : G.isTerminal z=true) (fuel : Nat) (hk : k≤fuel) :
    playSteps G σ fuel u=some z := by
  induction tr generalizing fuel with
  | nil u =>
    cases fuel <;> simp [playSteps,hz]
  | cons ht hw ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp [playSteps,ht,ih hz f (by omega)]

def Closed (S : Set (Fin v)) : Prop :=
  G.v0∈S ∧ ∀ u∈S, G.isTerminal u=false ∧ σ u∈S

theorem closed_of_none (ho : playOutcome G σ=none) :
    ∃ S : Set (Fin v), Closed G σ S := by
  let f : Fin (v+1) → Fin v := fun j => iterate G σ G.v0 j.val
  have hni : ¬Function.Injective f := by
    intro h
    have hc := Fintype.card_le_of_injective f h
    simp at hc
  obtain ⟨a,b,he,hne⟩ := Function.not_injective_iff.mp hni
  have hab : a.val < b.val ∨ b.val < a.val := by
    have hne' : a.val≠b.val := fun e => hne (Fin.ext e)
    omega
  obtain ⟨l,k,hlk,hkv,hrep⟩ :
      ∃ l k : Nat, l<k ∧ k≤v ∧ iterate G σ G.v0 l=iterate G σ G.v0 k := by
    rcases hab with hab|hba
    · exact ⟨a.val,b.val,hab,by omega,he⟩
    · exact ⟨b.val,a.val,hba,by omega,he.symm⟩
  let S : Set (Fin v) := {u | ∃ j<k, iterate G σ G.v0 j=u}
  refine ⟨S,⟨⟨0,by omega,rfl⟩,?_⟩⟩
  intro u hu
  obtain ⟨j,hj,rfl⟩ := hu
  refine ⟨none_iterate G σ v G.v0 ho j (by omega),?_⟩
  by_cases hnext : j+1<k
  · exact ⟨j+1,hnext,rfl⟩
  · have heq : j+1=k := by omega
    refine ⟨l,hlk,?_⟩
    rw [hrep,←heq]
    rfl

theorem closed_eval (S : Set (Fin v)) (hc : Closed G σ S)
    (fuel : Nat) (u : Fin v) (hu : u∈S) : playSteps G σ fuel u=none := by
  induction fuel generalizing u with
  | zero => simp [playSteps,(hc.2 u hu).1]
  | succ f ih => simp [playSteps,(hc.2 u hu).1,ih _ (hc.2 u hu).2]

/-- Any finite trace to a terminal agrees with the original fixed v-step
    evaluator, even if the trace was originally described with extra fuel. -/
theorem trace_outcome {k : Nat} {z : Fin v} (ht : Trace G σ k G.v0 z)
    (hz : G.isTerminal z=true) : playOutcome G σ=some z := by
  cases he : playOutcome G σ with
  | none =>
    obtain ⟨S,hS⟩ := closed_of_none G σ he
    have hn := closed_eval G σ S hS k G.v0 hS.1
    rw [trace_eval G σ ht hz k (by omega)] at hn
    contradiction
  | some z' =>
    obtain ⟨hz',l,hl,ht'⟩ := trace_of_terminal G σ v G.v0 z' he
    have h1 := trace_eval G σ ht hz (max k l) (le_max_left _ _)
    have h2 := trace_eval G σ ht' hz' (max k l) (le_max_right _ _)
    rw [h1] at h2
    exact h2.symm

end Stationary
end DriveCurated.Batch242.TC1228


namespace DriveCurated.Batch242.TC1228
namespace Quotient

open Classical Deviations Stationary
variable {n v b : Nat} (G : DGGame n v) (Q : DGGame n b)

/-- A quotient identifies same-owner vertices; terminal values are preserved.
    Internal original edges are represented as genuine quotient self-loops. -/
structure Map where
  π : Fin v → Fin b
  root : π G.v0 = Q.v0
  terminal : ∀ u, G.isTerminal u = Q.isTerminal (π u)
  owner : ∀ u, G.owner u = Q.owner (π u)
  edge : ∀ u w, G.adj u w=true → Q.adj (π u) (π w)=true
  payoffSome : ∀ p u, G.isTerminal u=true →
    G.payoff p (some u)=Q.payoff p (some (π u))
  payoffNone : ∀ p, G.payoff p none=Q.payoff p none

variable (M : Map G Q)

/-- A lifted strategy either makes the quotient-prescribed move or stutters
    inside the current block while strictly decreasing a routing rank. -/
structure Lift (σ : Fin b → Fin b) (ρ : Fin v → Fin v) where
  valid : ValidStrat G ρ
  rank : Fin v → Nat
  step : ∀ u, G.isTerminal u=false →
    M.π (ρ u) = σ (M.π u) ∨ (M.π (ρ u)=M.π u ∧ rank (ρ u)<rank u)

variable {σ : Fin b → Fin b} {ρ : Fin v → Fin v} (L : Lift G Q M σ ρ)

include L in
lemma trace_project {k : Nat} {u z : Fin v} (ht : Trace G ρ k u z) :
    ∃ l, Trace Q σ l (M.π u) (M.π z) := by
  induction ht with
  | nil u => exact ⟨0,Trace.nil _⟩
  | @cons k u z ht hw ih =>
    obtain ⟨j,hj⟩ := ih
    by_cases hsame : M.π (ρ u)=M.π u
    · rw [hsame] at hj
      exact ⟨j,hj⟩
    · have hs : M.π (ρ u)=σ (M.π u) := (L.step u ht).resolve_right (fun h => hsame h.1)
      rw [hs] at hj
      have hqt : Q.isTerminal (M.π u)=false := by rw [← M.terminal u]; exact ht
      exact ⟨j+1,Trace.cons hqt hj⟩

def projectSet (S : Set (Fin v)) : Set (Fin b) := {z | ∃ u∈S, M.π u=z}

lemma min_rep (S : Set (Fin v)) (z : Fin b) (hz : z∈projectSet G Q M S)
    (rank : Fin v → Nat) :
    ∃ u∈S, M.π u=z ∧ ∀ w∈S, M.π w=z → rank u≤rank w := by
  classical
  let P : Nat → Prop := fun k => ∃ u∈S, M.π u=z ∧ rank u=k
  obtain ⟨u,hu,hu'⟩ := hz
  have hP : ∃ k, P k := ⟨rank u,u,hu,hu',rfl⟩
  obtain ⟨w,hw,he,hr⟩ := Nat.find_spec hP
  refine ⟨w,hw,he,?_⟩
  intro a ha hπ
  rw [hr]
  exact Nat.find_min' hP (show P (rank a) from ⟨a,ha,hπ,rfl⟩)

include L

lemma closed_project (S : Set (Fin v)) (hS : Closed G ρ S) :
    Closed Q σ (projectSet G Q M S) := by
  refine ⟨⟨G.v0,hS.1,M.root⟩,?_⟩
  intro z hz
  obtain ⟨u,hu,hπ,hmin⟩ := min_rep G Q M S z hz L.rank
  obtain ⟨hnt,hnext⟩ := hS.2 u hu
  have hqt : Q.isTerminal z=false := by rw [← hπ,← M.terminal u]; exact hnt
  refine ⟨hqt,?_⟩
  rcases L.step u hnt with hs|⟨hs,hlt⟩
  · exact ⟨ρ u,hnext,hs.trans (congrArg σ hπ)⟩
  · exact False.elim (not_lt_of_ge (hmin (ρ u) hnext (hs.trans hπ)) hlt)

/-- The original v-step evaluator and quotient b-step evaluator have exactly
    the same outcome after projecting terminals, including the cycle. -/
theorem outcome_project :
    (playOutcome G ρ).map M.π = playOutcome Q σ := by
  cases he : playOutcome G ρ with
  | none =>
    obtain ⟨S,hS⟩ := closed_of_none G ρ he
    have hc := closed_project G Q M L S hS
    have hq := closed_eval Q σ _ hc b Q.v0 hc.1
    exact hq.symm
  | some z =>
    obtain ⟨hz,k,hk,ht⟩ := trace_of_terminal G ρ v G.v0 z he
    obtain ⟨l,hl⟩ := trace_project G Q M L ht
    rw [M.root] at hl
    have hqt : Q.isTerminal (M.π z)=true := by rw [← M.terminal z]; exact hz
    exact (trace_outcome Q σ hl hqt).symm

lemma edge_project (p : Fin n) {u w : Fin v} (he : Edge G ρ p u w)
    (hd : M.π u≠M.π w) : Edge Q σ p (M.π u) (M.π w) := by
  refine ⟨by rw [← M.terminal u]; exact he.1,M.edge u w he.2.1,?_⟩
  intro hq
  have hg : G.owner u≠p := by rw [M.owner]; exact hq
  have heq := he.2.2 hg
  subst w
  exact (L.step u he.1).resolve_right (fun hs => hd hs.1.symm)

lemma walk_project (p : Fin n) {k : Nat} {u z : Fin v} (hw : Walk G ρ p k u z) :
    Reach Q σ p (M.π u) (M.π z) := by
  induction hw with
  | nil u => exact ⟨0,Walk.nil _⟩
  | @cons k u w z hed hw ih =>
    obtain ⟨l,hl⟩ := ih
    by_cases he : M.π u=M.π w
    · rw [← he] at hl
      exact ⟨l,hl⟩
    · exact ⟨l+1,Walk.cons (edge_project G Q M L p hed he) hl⟩

/-- Any original unilateral cyclic trap also projects to a legal quotient
    trap. At a non-deviating block, choose a representative of minimal
    routing rank; it cannot stutter forever without an actual quotient loop. -/
lemma trap_project (p : Fin n) (S : Set (Fin v)) (hS : Trap G ρ p S) :
    Trap Q σ p (projectSet G Q M S) := by
  refine ⟨⟨G.v0,hS.1,M.root⟩,?_⟩
  intro z hz
  obtain ⟨u,hu,hπ,hmin⟩ := min_rep G Q M S z hz L.rank
  obtain ⟨w,hw,hed⟩ := hS.2 u hu
  refine ⟨M.π w,⟨w,hw,rfl⟩,?_⟩
  rw [← hπ]
  refine ⟨by rw [← M.terminal u]; exact hed.1,M.edge u w hed.2.1,?_⟩
  intro hq
  have hg : G.owner u≠p := by rw [M.owner]; exact hq
  have he := hed.2.2 hg
  subst w
  rcases L.step u hed.1 with hs|⟨hs,hlt⟩
  · exact hs
  · exact False.elim (not_lt_of_ge (hmin (ρ u) hw (hs.trans hπ)) hlt)

lemma payoff_project (p : Fin n) :
    G.payoff p (playOutcome G ρ)=Q.payoff p (playOutcome Q σ) := by
  have hp := outcome_project G Q M L
  cases he : playOutcome G ρ with
  | none =>
    simp only [he, Option.map_none] at hp
    rw [← hp]
    exact M.payoffNone p
  | some z =>
    simp only [he, Option.map_some] at hp
    rw [← hp]
    obtain ⟨hz,_,_,_⟩ := trace_of_terminal G ρ v G.v0 z he
    exact M.payoffSome p z hz

/-- A Nash equilibrium in the quotient lifts to a genuine Nash equilibrium
    against arbitrary whole-player stationary deviations in the original game. -/
theorem lift_nash (hN : IsNashEquilibrium Q σ) : IsNashEquilibrium G ρ := by
  have hQ := (nash_iff_unbounded Q σ).1 hN
  apply (nash_iff_unbounded G ρ).2
  refine ⟨L.valid,?_,?_⟩
  · intro p z hz hr
    obtain ⟨k,hk⟩ := hr
    have hreach := walk_project G Q M L p hk
    have hqt : Q.isTerminal (M.π z)=true := by rw [← M.terminal z]; exact hz
    rw [M.payoffSome p z hz,payoff_project G Q M L p]
    exact hQ.2.1 p _ hqt (by rw [← M.root]; exact hreach)
  · intro p htrap
    obtain ⟨S,hS⟩ := htrap
    rw [M.payoffNone p,payoff_project G Q M L p]
    exact hQ.2.2 p ⟨_,trap_project G Q M L p S hS⟩

end Quotient
end DriveCurated.Batch242.TC1228


namespace DriveCurated.Batch242.TC1228
namespace Quotient

open Classical
variable {n v b : Nat} (G : DGGame n v) (Q : DGGame n b) (M : Map G Q)

/-- Reachability entirely within a monochromatic block. -/
inductive Within : Nat → Fin v → Fin v → Prop where
  | nil (u) : Within 0 u u
  | cons {k u w z} : G.adj u w=true → M.π u=M.π w →
      Within k w z → Within (k+1) u z

/-- Distance to a gateway for a specified destination block. -/
inductive ExitPath (dest : Fin b) : Nat → Fin v → Prop where
  | exit {u w} : G.adj u w=true → M.π w=dest → ExitPath dest 0 u
  | more {k u w} : G.adj u w=true → M.π u=M.π w →
      ExitPath dest k w → ExitPath dest (k+1) u

lemma append_exit {k : Nat} {u z w : Fin v} {dest : Fin b}
    (hw : Within G Q M k u z) (hed : G.adj z w=true) (hπ : M.π w=dest) :
    ExitPath G Q M dest k u := by
  induction hw with
  | nil u => exact ExitPath.exit hed hπ
  | cons he hp hw ih => exact ExitPath.more he hp (ih hed)

/-- Every edge in the quotient must be backed by an actual gateway.
    Every preimage of a block must be internally connected. -/
structure ConnectedBlocks : Prop where
  connected : ∀ u w, M.π u=M.π w → ∃ k, Within G Q M k u w
  realizes : ∀ z z', Q.adj z z'=true →
    ∃ u w, M.π u=z ∧ M.π w=z' ∧ G.adj u w=true

variable (C : ConnectedBlocks G Q M)

include C

lemma gateway (u : Fin v) (z : Fin b) (he : Q.adj (M.π u) z=true) :
    ∃ k, ExitPath G Q M z k u := by
  obtain ⟨a,w,ha,hw,hed⟩ := C.realizes _ _ he
  obtain ⟨k,hk⟩ := C.connected u a ha.symm
  exact ⟨k,append_exit G Q M hk hed hw⟩

variable (σ : Fin b → Fin b) (hv : ValidStrat Q σ)

include hv

lemma live_gateway (u : Fin v) (ht : G.isTerminal u=false) :
    ∃ k, ExitPath G Q M (σ (M.π u)) k u := by
  have hqt : Q.isTerminal (M.π u)=false := by rw [← M.terminal u]; exact ht
  exact gateway G Q M C u _ (hv (M.π u) hqt)

noncomputable def exitRank (u : Fin v) : Nat :=
  if ht : G.isTerminal u=false then Nat.find (live_gateway G Q M C σ hv u ht) else 0

lemma rank_spec (u : Fin v) (ht : G.isTerminal u=false) :
    ExitPath G Q M (σ (M.π u)) (exitRank G Q M C σ hv u) u := by
  rw [exitRank,dif_pos ht]
  exact Nat.find_spec (live_gateway G Q M C σ hv u ht)

lemma rank_le (u : Fin v) (ht : G.isTerminal u=false) (k : Nat)
    (hw : ExitPath G Q M (σ (M.π u)) k u) :
    exitRank G Q M C σ hv u≤k := by
  rw [exitRank,dif_pos ht]
  exact Nat.find_min' (live_gateway G Q M C σ hv u ht) hw

lemma next_gateway (u : Fin v) (ht : G.isTerminal u=false) :
    ∃ w, G.adj u w=true ∧
      (M.π w=σ (M.π u) ∨ (M.π w=M.π u ∧ exitRank G Q M C σ hv w<exitRank G Q M C σ hv u)) := by
  have hw := rank_spec G Q M C σ hv u ht
  generalize hr : exitRank G Q M C σ hv u=k at hw ⊢
  cases hw with
  | exit hed heq => exact ⟨_,hed,Or.inl heq⟩
  | more hed heq hw =>
    rename_i k w
    have ht' : G.isTerminal w=false := by rw [M.terminal w,← heq,← M.terminal u]; exact ht
    have hw' : ExitPath G Q M (σ (M.π w)) k w := by rw [← heq]; exact hw
    exact ⟨w,hed,Or.inr ⟨heq.symm,Nat.lt_succ_of_le (rank_le G Q M C σ hv w ht' k hw')⟩⟩

noncomputable def lifted (u : Fin v) : Fin v :=
  if ht : G.isTerminal u=false then Classical.choose (next_gateway G Q M C σ hv u ht)
  else u

lemma lifted_spec (u : Fin v) (ht : G.isTerminal u=false) :
    G.adj u (lifted G Q M C σ hv u)=true ∧
      (M.π (lifted G Q M C σ hv u)=σ (M.π u) ∨
       (M.π (lifted G Q M C σ hv u)=M.π u ∧
       exitRank G Q M C σ hv (lifted G Q M C σ hv u)<exitRank G Q M C σ hv u)) := by
  rw [lifted,dif_pos ht]
  exact Classical.choose_spec (next_gateway G Q M C σ hv u ht)

/-- Construct the routing certificate, rather than assume a compatible lift. -/
noncomputable def liftCert : Lift G Q M σ (lifted G Q M C σ hv) where
  valid := fun u ht => (lifted_spec G Q M C σ hv u ht).1
  rank := exitRank G Q M C σ hv
  step := fun u ht => (lifted_spec G Q M C σ hv u ht).2

theorem connected_blocks_lift (hN : IsNashEquilibrium Q σ) :
    IsNashEquilibrium G (lifted G Q M C σ hN.1) :=
  lift_nash G Q M (liftCert G Q M C σ hN.1) hN

/-- In particular, Nash solvability holds on all games whose monochromatic
    block quotient has a bidirected ranked-tree certificate. The original
    graph may have arbitrarily many cycles inside its monochromatic blocks. -/
theorem nash_of_block_tree (R : TreeSolution.BackEdgeRank Q) (hB : IsBidirected Q) :
    ∃ ρ : Fin v → Fin v, IsNashEquilibrium G ρ := by
  obtain ⟨σ,hN⟩ := TreeSolution.nash_of_ranked_tree Q R hB
  exact ⟨lifted G Q M C σ hN.1,connected_blocks_lift G Q M C σ hN.1 hN⟩

end Quotient
end DriveCurated.Batch242.TC1228


namespace DriveCurated.Batch242.TC1228
namespace Proper
open Classical Stationary Deviations

variable {n v : Nat} (G : DGGame n v)

def Live (u : Fin v) : Prop := G.isTerminal u=false
def Terminal (u : Fin v) : Prop := G.isTerminal u=true
def Arc (u w : Fin v) : Prop := G.adj u w=true
def Near (u w : Fin v) : Prop := Arc G u w ∧ Live G w
def Exit (u w : Fin v) : Prop := Arc G u w ∧ Terminal G w

def ProperColor : Prop := ∀ u w, Live G u → Live G w → Arc G u w → u≠w → G.owner u≠G.owner w

lemma live_or_terminal (u : Fin v) : Live G u ∨ Terminal G u := by
  cases h : G.isTerminal u <;> simp [Live,Terminal,h]

lemma live_of_arc (u w : Fin v) (ha : Arc G u w) : Live G u := by
  cases h : G.isTerminal u
  · exact h
  · simp [DGGame.isTerminal, List.all_eq_true] at h
    have hx := h w
    simp [Arc] at ha
    simp [ha] at hx

lemma reverse (hB : IsBidirected G) {u w : Fin v} (hu : Live G u) (hw : Live G w)
    (ha : Arc G u w) : Arc G w u := by
  unfold Arc at *
  rw [← hB u w hu hw]
  exact ha

noncomputable def defaultStrat : Fin v → Fin v :=
  fun u => TreeSolution.bestMove G u (fun _ => none)

lemma default_valid : ValidStrat G (defaultStrat G) :=
  fun u hu => (TreeSolution.bestMove_spec G u (fun _=>none) hu).1

noncomputable def terminalMoves (u : Fin v) : Finset (Fin v) :=
  Finset.univ.filter (Exit G u)

noncomputable def bestExit (u : Fin v) : Fin v :=
  if h : ∃ t, Exit G u t then Classical.choose
    (Finset.exists_max_image (terminalMoves G u)
      (fun t => G.payoff (G.owner u) (some t))
      (by obtain ⟨t,ht⟩ := h; exact ⟨t,by simp [terminalMoves,ht]⟩))
  else u

lemma bestExit_spec (u : Fin v) (hex : ∃ t, Exit G u t) :
    Exit G u (bestExit G u) ∧ ∀ t, Exit G u t →
      G.payoff (G.owner u) (some t)≤G.payoff (G.owner u) (some (bestExit G u)) := by
  unfold bestExit
  rw [dif_pos hex]
  have h := Classical.choose_spec (Finset.exists_max_image (terminalMoves G u)
      (fun t => G.payoff (G.owner u) (some t))
      (by obtain ⟨t,ht⟩ := hex; exact ⟨t,by simp [terminalMoves,ht]⟩))
  exact ⟨by simpa [terminalMoves] using h.1,fun t ht => h.2 _ (by simp [terminalMoves,ht])⟩

lemma direct (τ : Fin v → Fin v) (hs : Live G G.v0) (t : Fin v)
    (ht : Terminal G t) (he : τ G.v0=t) : playOutcome G τ=some t := by
  refine trace_outcome G τ (k:=1) ?_ ht
  refine Trace.cons hs ?_
  rw [he]
  exact Trace.nil _

lemma two (τ : Fin v → Fin v) (hs : Live G G.v0) (x t : Fin v)
    (hx : Live G x) (ht : Terminal G t) (he : τ G.v0=x) (he' : τ x=t) :
    playOutcome G τ=some t := by
  refine trace_outcome G τ (k:=2) ?_ ht
  refine Trace.cons hs ?_
  rw [he]
  refine Trace.cons hx ?_
  rw [he']
  exact Trace.nil _

lemma three (τ : Fin v → Fin v) (hs : Live G G.v0) (x y t : Fin v)
    (hx : Live G x) (hy : Live G y) (ht : Terminal G t)
    (he : τ G.v0=x) (he' : τ x=y) (he'' : τ y=t) :
    playOutcome G τ=some t := by
  refine trace_outcome G τ (k:=3) ?_ ht
  refine Trace.cons hs ?_
  rw [he]
  refine Trace.cons hx ?_
  rw [he']
  refine Trace.cons hy ?_
  rw [he'']
  exact Trace.nil _

lemma cycle_root (τ : Fin v → Fin v) (hs : Live G G.v0) (he : τ G.v0=G.v0) :
    playOutcome G τ=none :=
  (TreeSolution.play_cycle G τ G.v0 G.v0 hs hs he he v).1

lemma cycle_two (τ : Fin v → Fin v) (hs : Live G G.v0) (x : Fin v)
    (hx : Live G x) (he : τ G.v0=x) (he' : τ x=G.v0) :
    playOutcome G τ=none :=
  (TreeSolution.play_cycle G τ G.v0 x hs hx he he' v).1

lemma cycle_tail (τ : Fin v → Fin v) (hs : Live G G.v0) (x y : Fin v)
    (hx : Live G x) (hy : Live G y) (he : τ G.v0=x) (he' : τ x=y) (he'' : τ y=x) :
    playOutcome G τ=none := by
  unfold playOutcome
  cases v with
  | zero => exact Fin.elim0 G.v0
  | succ k =>
    change G.isTerminal G.v0=false at hs
    simp only [playSteps,hs, Bool.false_eq_true, ite_false,he]
    exact (TreeSolution.play_cycle G τ x y hx hy he' he'' k).1

lemma cycle_three (τ : Fin v → Fin v) (hs : Live G G.v0) (x y : Fin v)
    (hx : Live G x) (hy : Live G y) (he : τ G.v0=x) (he' : τ x=y) (he'' : τ y=G.v0) :
    playOutcome G τ=none := by
  let S : Set (Fin v) := {u | u=G.v0 ∨ u=x ∨ u=y}
  have hS : Closed G τ S := by
    refine ⟨Or.inl rfl,?_⟩
    intro u hu
    rcases hu with h|h|h
    · subst u
      exact ⟨hs,Or.inr (Or.inl he)⟩
    · subst u
      exact ⟨hx,Or.inr (Or.inr he')⟩
    · subst u
      exact ⟨hy,Or.inl he''⟩
  exact closed_eval G τ S hS v G.v0 hS.1

/-- Root terminal exits are handled after constructing a profile robust to
    every other deviation. Root-owner deviations may change many vertices. -/
structure Baseline where
  σ : Fin v → Fin v
  target : Option (Fin v)
  valid : ValidStrat G σ
  outcome : playOutcome G σ=target
  rootLive : Live G (σ G.v0)
  rootBound : ∀ τ, ValidStrat G τ → Agrees G σ (G.owner G.v0) τ →
    Live G (τ G.v0) → G.payoff (G.owner G.v0) (playOutcome G τ)≤G.payoff (G.owner G.v0) target
  otherBound : ∀ p, p≠G.owner G.v0 → ∀ τ, ValidStrat G τ → Agrees G σ p τ →
    G.payoff p (playOutcome G τ)≤G.payoff p target

lemma finish (hs : Live G G.v0) (B : Baseline G) :
    ∃ σ, IsNashEquilibrium G σ := by
  classical
  let s := G.v0
  let p0 := G.owner s
  by_cases he : ∃ t, Exit G s t
  · let q := bestExit G s
    have hq := bestExit_spec G s he
    by_cases hbetter : G.payoff p0 B.target < G.payoff p0 (some q)
    · let σ' := fun u => if u=s then q else B.σ u
      have hvalid : ValidStrat G σ' := by
        intro u ht
        by_cases hu : u=s
        · subst u; simpa [σ',q,Arc] using hq.1.1
        · simp [σ',hu,B.valid u ht]
      have hout : playOutcome G σ'=some q := direct G σ' hs q hq.1.2 (by simp [σ',s])
      refine ⟨σ',hvalid,?_⟩
      intro p τ hv hagree
      rw [hout]
      by_cases hp : p=p0
      · subst p
        have ha : Agrees G B.σ p0 τ := by
          intro u hu
          have hu' : u≠s := by intro e; subst u; exact hu rfl
          rw [hagree u hu]
          simp [σ',hu']
        rcases live_or_terminal G (τ s) with hl|ht
        · exact (B.rootBound τ hv ha hl).trans hbetter.le
        · have hd := direct G τ hs (τ s) ht rfl
          rw [hd]
          exact hq.2 _ ⟨hv s hs,ht⟩
      · have hsame : τ s=q := by
          rw [hagree s (Ne.symm hp)]
          simp [σ']
        rw [direct G τ hs q hq.1.2 hsame]
    · refine ⟨B.σ,B.valid,?_⟩
      intro p τ hv ha
      rw [B.outcome]
      by_cases hp : p=p0
      · subst p
        rcases live_or_terminal G (τ s) with hl|ht
        · exact B.rootBound τ hv ha hl
        · rw [direct G τ hs (τ s) ht rfl]
          exact (hq.2 _ ⟨hv s hs,ht⟩).trans (le_of_not_gt hbetter)
      · exact B.otherBound p hp τ hv ha
  · refine ⟨B.σ,B.valid,?_⟩
    intro p τ hv ha
    rw [B.outcome]
    by_cases hp : p=p0
    · subst p
      rcases live_or_terminal G (τ s) with hl|ht
      · exact B.rootBound τ hv ha hl
      · exact False.elim (he ⟨τ s,hv s hs,ht⟩)
    · exact B.otherBound p hp τ hv ha

lemma terminal_start (ht : Terminal G G.v0) : ∃ σ, IsNashEquilibrium G σ := by
  refine ⟨defaultStrat G,default_valid G,?_⟩
  intro p τ _ _
  have h (σ : Fin v → Fin v) : playOutcome G σ=some G.v0 := trace_outcome G σ (Trace.nil _) ht
  rw [h,h]

lemma no_live_neighbor (hs : Live G G.v0) (hn : ¬∃ w, Near G G.v0 w) :
    ∃ σ, IsNashEquilibrium G σ := by
  classical
  obtain ⟨w,hw⟩ := TreeSolution.has_move G G.v0 hs
  have ht : Terminal G w := (live_or_terminal G w).resolve_left (fun h => hn ⟨w,hw,h⟩)
  have hex : ∃ w, Exit G G.v0 w := ⟨w,hw,ht⟩
  let t := bestExit G G.v0
  have hbest := bestExit_spec G G.v0 hex
  let σ := fun u => if u=G.v0 then t else defaultStrat G u
  have hvalid : ValidStrat G σ := by
    intro u hu
    by_cases he : u=G.v0
    · subst u; simpa [σ,t,Arc] using hbest.1.1
    · simpa [σ,he] using default_valid G u hu
  have hout := direct G σ hs t hbest.1.2 (by simp [σ])
  refine ⟨σ,hvalid,?_⟩
  intro p τ hv ha
  rw [hout]
  by_cases hp : p=G.owner G.v0
  · subst p
    have ht' : Terminal G (τ G.v0) := (live_or_terminal G _).resolve_left
      (fun h => hn ⟨_,hv _ hs,h⟩)
    rw [direct G τ hs _ ht' rfl]
    exact hbest.2 _ ⟨hv _ hs,ht'⟩
  · have he : τ G.v0=t := by rw [ha _ (Ne.symm hp)]; simp [σ]
    rw [direct G τ hs t hbest.1.2 he]

end Proper
end DriveCurated.Batch242.TC1228


namespace DriveCurated.Batch242.TC1228
namespace Proper
open Classical Deviations
variable {n v : Nat} (G : DGGame n v)

noncomputable def cycleProfile (x : Fin v) : Fin v → Fin v := fun u =>
  if u=G.v0 then x else if Near G G.v0 u then G.v0 else if Near G x u then x else defaultStrat G u

lemma cycle_profile_valid (hB : IsBidirected G) (hs : Live G G.v0) (x : Fin v)
    (hx : Near G G.v0 x) : ValidStrat G (cycleProfile G x) := by
  intro u hu
  unfold cycleProfile
  split_ifs with h1 h2 h3
  · subst u; exact hx.1
  · exact reverse G hB hs hu h2.1
  · exact reverse G hB hx.2 hu h3.1
  · exact default_valid G u hu

/-- A neighbour with no better terminal exit permits a cyclic baseline.
    The root can separately choose a direct terminal in the finishing step. -/
noncomputable def cyclic_baseline (hB : IsBidirected G) (hP : ProperColor G)
    (hs : Live G G.v0) (x : Fin v) (hx : Near G G.v0 x)
    (hbad : x=G.v0 ∨ ∀ t, Exit G x t →
      G.payoff (G.owner x) (some t)≤G.payoff (G.owner x) none) : Baseline G := by
  classical
  let s := G.v0
  let σ := cycleProfile G x
  have hσs : σ s=x := by simp [σ,cycleProfile,s]
  have hσx (hne : x≠s) : σ x=s := by simp [σ,cycleProfile,hne,hx,s]
  have hv := cycle_profile_valid G hB hs x hx
  have hout : playOutcome G σ=none := by
    by_cases he : x=s
    · exact cycle_root G σ hs (hσs.trans he)
    · exact cycle_two G σ hs x hx.2 hσs (hσx he)
  refine ⟨σ,none,hv,hout,by rw [hσs]; exact hx.2,?_,?_⟩
  · intro τ hτ ha hLive
    let y := τ s
    have hy : Near G s y := ⟨hτ s hs,hLive⟩
    by_cases he : y=s
    · rw [cycle_root G τ hs he]
    · have hown : G.owner y≠G.owner s := (hP s y hs hy.2 hy.1 (Ne.symm he)).symm
      have hback : τ y=s := by
        rw [ha y hown]
        simp [σ,cycleProfile,he,hy,s]
      rw [cycle_two G τ hs y hy.2 rfl hback]
  · intro p hp τ hτ ha
    have hstart : τ s=x := (ha s (Ne.symm hp)).trans hσs
    by_cases he : x=s
    · rw [cycle_root G τ hs (hstart.trans he)]
    have hweak := hbad.resolve_left he
    by_cases hp' : G.owner x=p
    · let y := τ x
      have hxy : Arc G x y := hτ x hx.2
      rcases live_or_terminal G y with hy|hy
      · by_cases hys : y=s
        · rw [cycle_two G τ hs x hx.2 hstart hys]
        by_cases hyx : y=x
        · rw [cycle_tail G τ hs x x hx.2 hx.2 hstart hyx hyx]
        have hown : G.owner y≠p := by
          rw [← hp']
          exact (hP x y hx.2 hy hxy (Ne.symm hyx)).symm
        by_cases hsy : Near G s y
        · have hnext : τ y=s := by rw [ha y hown]; simp [σ,cycleProfile,hys,hsy,s]
          rw [cycle_three G τ hs x y hx.2 hy hstart rfl hnext]
        · have hnext : τ y=x := by rw [ha y hown]; simp [σ,cycleProfile,hys,hsy,show Near G x y from ⟨hxy,hy⟩,s]
          rw [cycle_tail G τ hs x y hx.2 hy hstart rfl hnext]
      · rw [two G τ hs x y hx.2 hy hstart rfl,← hp']
        exact hweak y ⟨hxy,hy⟩
    · have hback : τ x=s := (ha x hp').trans (hσx he)
      rw [cycle_two G τ hs x hx.2 hstart hback]

noncomputable def terminalProfile (x : Fin v) : Fin v → Fin v := fun u =>
  if u=G.v0 then x else if u=x then bestExit G x
  else if Near G x u then x
  else if Near G G.v0 u then bestExit G u
  else defaultStrat G u

lemma terminal_profile_valid (hB : IsBidirected G) (hs : Live G G.v0)
    (x : Fin v) (hx : Near G G.v0 x)
    (hex : ∀ u, Near G G.v0 u → ∃ t, Exit G u t) :
    ValidStrat G (terminalProfile G x) := by
  intro u hu
  unfold terminalProfile
  split_ifs with h1 h2 h3 h4
  · subst u; exact hx.1
  · subst u; exact (bestExit_spec G x (hex x hx)).1.1
  · exact reverse G hB hx.2 hu h3.1
  · exact (bestExit_spec G u (hex u h4)).1.1
  · exact default_valid G u hu

/-- When all nonterminal neighbours have a terminal exit preferred to the
    cycle, pick the neighbour with the root owner's best value. -/
noncomputable def terminal_baseline (hB : IsBidirected G) (hP : ProperColor G)
    (hs : Live G G.v0) (x : Fin v) (hx : Near G G.v0 x)
    (hne : ∀ u, Near G G.v0 u → u≠G.v0)
    (hex : ∀ u, Near G G.v0 u → ∃ t, Exit G u t)
    (hgood : G.payoff (G.owner x) none≤G.payoff (G.owner x) (some (bestExit G x)))
    (hbest : ∀ u, Near G G.v0 u →
      G.payoff (G.owner G.v0) (some (bestExit G u))≤G.payoff (G.owner G.v0) (some (bestExit G x))) :
    Baseline G := by
  classical
  let s := G.v0
  let t := bestExit G x
  let σ := terminalProfile G x
  have hxs : x≠s := hne x hx
  have hxt := bestExit_spec G x (hex x hx)
  have hσs : σ s=x := by simp [σ,terminalProfile,s]
  have hσx : σ x=t := by simp [σ,terminalProfile,hxs,t,s]
  have hout : playOutcome G σ=some t := two G σ hs x t hx.2 hxt.1.2 hσs hσx
  refine ⟨σ,some t, terminal_profile_valid G hB hs x hx hex,hout,by rw [hσs]; exact hx.2,?_,?_⟩
  · intro τ hτ ha hLive
    let y := τ s
    have hy : Near G s y := ⟨hτ s hs,hLive⟩
    have hys : y≠s := hne y hy
    have hown : G.owner y≠G.owner s := (hP s y hs hy.2 hy.1 hys.symm).symm
    have hownx : G.owner x≠G.owner s := (hP s x hs hx.2 hx.1 hxs.symm).symm
    have hτx : τ x=t := (ha x hownx).trans hσx
    by_cases hyx : y=x
    · have hstart : τ s=x := hyx
      rw [two G τ hs x t hx.2 hxt.1.2 hstart hτx]
    · by_cases hxy : Near G x y
      · have hτy : τ y=x := by rw [ha y hown]; simp [σ,terminalProfile,hys,hyx,hxy,s]
        rw [three G τ hs y x t hy.2 hx.2 hxt.1.2 rfl hτy hτx]
      · have hτy : τ y=bestExit G y := by
          rw [ha y hown]
          simp [σ,terminalProfile,hys,hyx,hxy,hy,s]
        have hyt := bestExit_spec G y (hex y hy)
        rw [two G τ hs y (bestExit G y) hy.2 hyt.1.2 rfl hτy]
        exact hbest y hy
  · intro p hp τ hτ ha
    have hstart : τ s=x := (ha s hp.symm).trans hσs
    by_cases hp' : G.owner x=p
    · let y := τ x
      have hxy : Arc G x y := hτ x hx.2
      rcases live_or_terminal G y with hy|hy
      · have ho : playOutcome G τ=none := by
          by_cases hys : y=s
          · exact cycle_two G τ hs x hx.2 hstart hys
          by_cases hyx : y=x
          · exact cycle_tail G τ hs x x hx.2 hx.2 hstart hyx hyx
          have hown : G.owner y≠p := by rw [← hp']; exact (hP x y hx.2 hy hxy (Ne.symm hyx)).symm
          have hnext : τ y=x := by
            rw [ha y hown]
            simp [σ,terminalProfile,hys,hyx,show Near G x y from ⟨hxy,hy⟩,s]
          exact cycle_tail G τ hs x y hx.2 hy hstart rfl hnext
        rw [ho,← hp']
        exact hgood
      · rw [two G τ hs x y hx.2 hy hstart rfl,←hp']
        exact hxt.2 y ⟨hxy,hy⟩
    · have hnext := (ha x hp').trans hσx
      rw [two G τ hs x t hx.2 hxt.1.2 hstart hnext]

/-- Formalized local cases of Boros--Franciosa--Gurvich--Vyalyi, Theorem 2
    (arXiv:2202.11554v2, 2023; journal 2024), after monochromatic contraction.
    Arbitrary ranking of the common cycle outcome is allowed. -/
theorem proper_nash (hB : IsBidirected G) (hP : ProperColor G) :
    ∃ σ, IsNashEquilibrium G σ := by
  classical
  rcases live_or_terminal G G.v0 with hs|ht
  · by_cases hN : ∃ x, Near G G.v0 x
    · by_cases hBad : ∃ x, Near G G.v0 x ∧
          (x=G.v0 ∨ ∀ t, Exit G x t → G.payoff (G.owner x) (some t)≤G.payoff (G.owner x) none)
      · obtain ⟨x,hx,hbad⟩ := hBad
        exact finish G hs (cyclic_baseline G hB hP hs x hx hbad)
      · have hne (x : Fin v) (hx : Near G G.v0 x) : x≠G.v0 := fun he => hBad ⟨x,hx,Or.inl he⟩
        have hex (x : Fin v) (hx : Near G G.v0 x) : ∃ t, Exit G x t := by
          by_contra hn
          apply hBad
          exact ⟨x,hx,Or.inr (fun t ht => False.elim (hn ⟨t,ht⟩))⟩
        let S : Finset (Fin v) := Finset.univ.filter (Near G G.v0)
        have hS : S.Nonempty := by
          obtain ⟨x,hx⟩ := hN
          exact ⟨x,by simp [S,hx]⟩
        obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image S (fun u=>G.payoff (G.owner G.v0) (some (bestExit G u))) hS
        have hx' : Near G G.v0 x := by simpa [S] using hx
        have hgood : G.payoff (G.owner x) none≤G.payoff (G.owner x) (some (bestExit G x)) := by
          by_contra! hn
          apply hBad
          exact ⟨x,hx',Or.inr (fun t ht => ((bestExit_spec G x (hex x hx')).2 t ht).trans hn.le)⟩
        exact finish G hs (terminal_baseline G hB hP hs x hx' hne hex hgood
          (fun u hu => hmax u (by simp [S,hu])))
    · exact no_live_neighbor G hs hN
  · exact terminal_start G ht

end Proper
end DriveCurated.Batch242.TC1228


namespace DriveCurated.Batch242.TC1228
namespace Contract
open Classical Proper Quotient
variable {n v : Nat} (G : DGGame n v)

def SameArc (u w : Fin v) : Prop :=
  Live G u ∧ Live G w ∧ G.owner u=G.owner w ∧ Arc G u w

abbrev Related := Relation.ReflTransGen (SameArc G)

lemma related_symm (hB : IsBidirected G) {u w : Fin v} (h : Related G u w) :
    Related G w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h he ih =>
    exact Relation.ReflTransGen.head ⟨he.2.1,he.1,he.2.2.1.symm,reverse G hB he.1 he.2.1 he.2.2.2⟩ ih

lemma related_owner {u w : Fin v} (h : Related G u w) : G.owner u=G.owner w := by
  induction h with
  | refl => rfl
  | tail h he ih => exact ih.trans he.2.2.1

lemma related_terminal {u w : Fin v} (h : Related G u w) :
    G.isTerminal u=G.isTerminal w := by
  induction h with
  | refl => rfl
  | tail h he ih => exact ih.trans (he.1.trans he.2.1.symm)

lemma terminal_singleton {u w : Fin v} (h : Related G u w) (ht : Terminal G u) : u=w := by
  induction h with
  | refl => rfl
  | tail h he ih =>
    have hv := related_terminal G h
    rw [ht,he.1] at hv
    contradiction

noncomputable def blockSet (u : Fin v) : Finset (Fin v) :=
  Finset.univ.filter (Related G u)

lemma block_nonempty (u : Fin v) : (blockSet G u).Nonempty :=
  ⟨u,by simp [blockSet,show Related G u u from Relation.ReflTransGen.refl]⟩

/-- Canonical representative is the smallest vertex in a block. Unused
    quotient labels are harmless isolated terminals, so no finite type cast
    or changed evaluator size is needed. -/
noncomputable def label (u : Fin v) : Fin v := (blockSet G u).min' (block_nonempty G u)

lemma to_label (u : Fin v) : Related G u (label G u) := by
  have h := Finset.min'_mem (blockSet G u) (block_nonempty G u)
  simpa [blockSet,label] using h

lemma label_eq_of_related (hB : IsBidirected G) {u w : Fin v} (h : Related G u w) :
    label G u=label G w := by
  have hs : blockSet G u=blockSet G w := by
    ext z
    simp only [blockSet,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · exact fun hz => (related_symm G hB h).trans hz
    · exact fun hz => h.trans hz
  unfold label
  simp only [hs]

lemma related_of_label_eq (hB : IsBidirected G) {u w : Fin v} (h : label G u=label G w) :
    Related G u w := (to_label G u).trans (by rw [h]; exact related_symm G hB (to_label G w))

noncomputable def quotientGame : DGGame n v := by
  classical
  exact {
    nPos := G.nPos
    vPos := G.vPos
    adj := fun a b => decide (∃ u w, label G u=a ∧ label G w=b ∧ Arc G u w)
    owner := G.owner
    v0 := label G G.v0
    payoff := G.payoff
  }

lemma qedge (a b : Fin v) : Arc (quotientGame G) a b ↔
    ∃ u w, label G u=a ∧ label G w=b ∧ Arc G u w := by
  simp [Arc,quotientGame]

lemma qterm (hB : IsBidirected G) (u : Fin v) :
    G.isTerminal u=(quotientGame G).isTerminal (label G u) := by
  rcases live_or_terminal G u with hu|hu
  · obtain ⟨w,hw⟩ := TreeSolution.has_move G u hu
    have hed := (qedge G (label G u) (label G w)).2 ⟨u,w,rfl,rfl,hw⟩
    have ht := live_of_arc (quotientGame G) _ _ hed
    exact hu.trans ht.symm
  · have hh : Terminal (quotientGame G) (label G u) := by
      rcases live_or_terminal (quotientGame G) (label G u) with hq|hq
      · obtain ⟨w,hw⟩ := TreeSolution.has_move (quotientGame G) _ hq
        obtain ⟨a,b,ha,hb,hed⟩ := (qedge G _ _).1 hw
        have hrel := related_of_label_eq G hB ha
        have hterm := related_terminal G hrel
        have hlive := live_of_arc G a b hed
        rw [hlive,hu] at hterm
        contradiction
      · exact hq
    exact hu.trans hh.symm

lemma qbidirected (hB : IsBidirected G) : IsBidirected (quotientGame G) := by
  intro a b ha hb
  have forward : Arc (quotientGame G) a b → Arc (quotientGame G) b a := by
    intro he
    obtain ⟨u,w,hu,hw,hed⟩ := (qedge G a b).1 he
    have htu : Live G u := by unfold Live; rw [qterm G hB u,hu]; exact ha
    have htw : Live G w := by unfold Live; rw [qterm G hB w,hw]; exact hb
    exact (qedge G b a).2 ⟨w,u,hw,hu,reverse G hB htu htw hed⟩
  have backward : Arc (quotientGame G) b a → Arc (quotientGame G) a b := by
    intro he
    obtain ⟨u,w,hu,hw,hed⟩ := (qedge G b a).1 he
    have htu : Live G u := by unfold Live; rw [qterm G hB u,hu]; exact hb
    have htw : Live G w := by unfold Live; rw [qterm G hB w,hw]; exact ha
    exact (qedge G a b).2 ⟨w,u,hw,hu,reverse G hB htu htw hed⟩
  change (quotientGame G).adj a b=(quotientGame G).adj b a
  cases he1 : (quotientGame G).adj a b <;> cases he2 : (quotientGame G).adj b a
  · rfl
  · have he := backward he2; rw [Arc,he1] at he; contradiction
  · have he := forward he1; rw [Arc,he2] at he; contradiction
  · rfl

lemma qproper (hB : IsBidirected G) : ProperColor (quotientGame G) := by
  intro a b ha hb hed hne hown
  obtain ⟨u,w,hu,hw,he⟩ := (qedge G a b).1 hed
  have htu : Live G u := by unfold Live; rw [qterm G hB u,hu]; exact ha
  have htw : Live G w := by unfold Live; rw [qterm G hB w,hw]; exact hb
  have howner : G.owner u=G.owner w := by
    have h1 := related_owner G (to_label G u)
    have h2 := related_owner G (to_label G w)
    change G.owner a=G.owner b at hown
    rw [hu] at h1; rw [hw] at h2
    exact h1.trans (hown.trans h2.symm)
  have hr : Related G u w := Relation.ReflTransGen.single ⟨htu,htw,howner,he⟩
  exact hne (hu.symm.trans ((label_eq_of_related G hB hr).trans hw))

noncomputable def qmap (hB : IsBidirected G) : Quotient.Map G (quotientGame G) where
  π := label G
  root := rfl
  terminal := qterm G hB
  owner := fun u => related_owner G (to_label G u)
  edge := fun u w he => (qedge G _ _).2 ⟨u,w,rfl,rfl,he⟩
  payoffSome := fun p u hu => by
    change G.payoff p (some u)=G.payoff p (some (label G u))
    rw [← terminal_singleton G (to_label G u) hu]
  payoffNone := fun _ => rfl

lemma within_snoc (hB : IsBidirected G) {k : Nat} {u w z : Fin v}
    (h : Within G (quotientGame G) (qmap G hB) k u w) (he : Arc G w z)
    (hlabel : label G w=label G z) :
    Within G (quotientGame G) (qmap G hB) (k+1) u z := by
  induction h with
  | nil w => exact Within.cons he hlabel (Within.nil z)
  | cons h1 h2 hw ih => exact Within.cons h1 h2 (ih he hlabel)

lemma within_of_related (hB : IsBidirected G) {u w : Fin v} (h : Related G u w) :
    ∃ k, Within G (quotientGame G) (qmap G hB) k u w := by
  induction h with
  | refl => exact ⟨0,Within.nil _⟩
  | tail h he ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,within_snoc G hB hk he.2.2.2 (label_eq_of_related G hB (Relation.ReflTransGen.single he))⟩

theorem connected (hB : IsBidirected G) : ConnectedBlocks G (quotientGame G) (qmap G hB) := by
  refine ⟨?_,?_⟩
  · intro u w h
    exact within_of_related G hB (related_of_label_eq G hB h)
  · intro a b he
    exact (qedge G a b).1 he

/-- Complete reconstruction of the 2024 literature theorem, including
    arbitrary repeated owners, shared terminals and self loops. -/
theorem bidirected_nash (hB : IsBidirected G) :
    ∃ σ, IsNashEquilibrium G σ := by
  obtain ⟨σ,hN⟩ := proper_nash (quotientGame G) (qbidirected G hB) (qproper G hB)
  let C := connected G hB
  exact ⟨lifted G (quotientGame G) (qmap G hB) C σ hN.1,
    connected_blocks_lift G (quotientGame G) (qmap G hB) C σ hN.1 hN⟩

end Contract
end DriveCurated.Batch242.TC1228

theorem BR.solution : DriveCurated.Batch242.TC1228.BidirectedDGGamesNashSolvable := by
  intro n v G hB
  exact DriveCurated.Batch242.TC1228.Contract.bidirected_nash G hB
