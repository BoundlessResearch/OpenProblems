import Boundless.Problems.Curated.CubeConnectedCyclesHalfCube

namespace CCC3Refute
open Boundless.Problems.Curated.CubeConnectedCyclesHalfCube

abbrev V := (Fin 3 → Bool) × Fin 3

def tab : List ℕ := [0, 1040, 1056, 192, 960, 2496, 1820, 1052, 3612, 2012, 972, 1020,
  3363, 3619, 1059, 3555, 2547, 2499, 2623, 3631, 3615, 2815, 2559, 1023]

def bv (b : Bool) : ℕ := if b then 1 else 0

def code (u : V) : ℕ := 3 * (bv (u.1 0) + 2 * bv (u.1 1) + 4 * bv (u.1 2)) + u.2.val

def emb (u : V) : Fin 12 → Bool := fun j => Nat.testBit (tab.getD (code u) 0) j.val

def nb (u : V) : List V :=
  [(u.1, u.2 + 1), (u.1, u.2 - 1), (Function.update u.1 u.2 (!u.1 u.2), u.2)]

def R : ℕ → V → V → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v => decide (u = v) || (nb u).any (fun w => R k w v)

theorem adj_iff (u v : V) : (ccc 3).Adj u v ↔ u ≠ v ∧
    (((u.1 = v.1 ∧ (u.2.val + 1) % 3 = v.2.val) ∨
      (u.2 = v.2 ∧ u.1 u.2 ≠ v.1 u.2 ∧ ∀ j, j ≠ u.2 → u.1 j = v.1 j)) ∨
     ((v.1 = u.1 ∧ (v.2.val + 1) % 3 = u.2.val) ∨
      (v.2 = u.2 ∧ v.1 v.2 ≠ u.1 v.2 ∧ ∀ j, j ≠ v.2 → v.1 j = u.1 j))) := by
  simp only [ccc, SimpleGraph.fromRel_adj]

theorem nb_adj : ∀ u : V, ∀ w ∈ nb u, (ccc 3).Adj u w := by
  intro u w hw
  rw [adj_iff]
  revert u w
  decide

theorem adj_ham : ∀ u v : V, (ccc 3).Adj u v → hamming (emb u) (emb v) = 2 := by
  intro u v h
  rw [adj_iff] at h
  revert u v
  decide

theorem ham_even : ∀ u v : V, Even (hamming (emb u) (emb v)) := by
  decide

theorem reach_check : ∀ u v : V, R 4 u v = true →
    R (hamming (emb u) (emb v) / 2) u v = true := by
  decide

theorem nb_complete : ∀ u w : V, (ccc 3).Adj u w → w ∈ nb u := by
  intro u w h
  rw [adj_iff] at h
  revert u w
  decide

theorem conn_check : ∀ u : V, R 6 u (fun _ => false, 0) = true := by
  decide


theorem ham_tri {M : ℕ} (a b c : Fin M → Bool) :
    hamming a c ≤ hamming a b + hamming b c := by
  unfold hamming
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.mp hc
  exact hj ((not_not.mp h1).trans (not_not.mp h2))

theorem walk_ham {u v : V} (p : (ccc 3).Walk u v) :
    hamming (emb u) (emb v) ≤ 2 * p.length := by
  induction p with
  | nil => simp [hamming]
  | cons h p ih =>
    rename_i a b c
    have h1 := adj_ham a b h
    have h2 := ham_tri (emb a) (emb b) (emb c)
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem R_sound : ∀ (k : ℕ) (u v : V), R k u v = true →
    ∃ p : (ccc 3).Walk u v, p.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro u v h
    simp only [R, decide_eq_true_eq] at h
    subst h
    exact ⟨SimpleGraph.Walk.nil, le_refl _⟩
  | succ k ih =>
    intro u v h
    simp only [R, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with h | ⟨w, hw, hr⟩
    · subst h
      exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
    · obtain ⟨p, hp⟩ := ih w v hr
      exact ⟨SimpleGraph.Walk.cons (nb_adj u w hw) p, by
        simp only [SimpleGraph.Walk.length_cons]; omega⟩

theorem R_complete {u v : V} (p : (ccc 3).Walk u v) :
    ∀ k, p.length ≤ k → R k u v = true := by
  induction p with
  | nil =>
    intro k _
    cases k <;> simp [R]
  | cons h p ih =>
    rename_i a b c
    intro k hk
    simp only [SimpleGraph.Walk.length_cons] at hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hb : R k' b c = true := ih k' (by omega)
    simp only [R, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨b, nb_complete a b h, hb⟩

theorem reach (u v : V) : (ccc 3).Reachable u v := by
  obtain ⟨p, _⟩ := R_sound 6 u _ (conn_check u)
  obtain ⟨q, _⟩ := R_sound 6 v _ (conn_check v)
  exact ⟨p.append q.reverse⟩

theorem emb_ok : TruncHalfCubeEmbeddable (ccc 3) (3 + 1) := by
  refine ⟨12, emb, ham_even, ?_⟩
  intro u v hd
  obtain ⟨p, hp⟩ := (reach u v).exists_walk_length_eq_dist
  have hlow := walk_ham p
  rw [hp] at hlow
  have h4 : R 4 u v = true := R_complete p 4 (by omega)
  obtain ⟨q, hq⟩ := R_sound _ u v (reach_check u v h4)
  have hup := SimpleGraph.dist_le q
  obtain ⟨m, hm⟩ := ham_even u v
  omega

end CCC3Refute

theorem BR.solution : ¬ Boundless.Problems.Curated.CubeConnectedCyclesHalfCube.Goal := by
  intro h
  exact h 3 (le_refl 3) CCC3Refute.emb_ok
