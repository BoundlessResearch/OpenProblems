import Boundless.Problems.Curated.DegreeDiameterFourThree

/-!
Constructive lower bound `n(4, 3) ≥ 41` using Allwright's (1992) Graph 1(a),
a 4-regular simple graph on 41 vertices and 82 edges with diameter 3.

Source: J. Allwright, "New (Delta, D) graphs discovered by heuristic search",
Discrete Applied Mathematics 37/38 (1992), 3-8.
-/

namespace DegreeDiameterFourThreeProof

private def nbrQuad (v : Nat) : Nat × Nat × Nat × Nat :=
  match v with
  |  0 => ( 1,  2, 11, 22)
  |  1 => ( 0,  3,  4,  5)
  |  2 => ( 0,  6,  7,  8)
  |  3 => ( 1,  9, 37, 39)
  |  4 => ( 1, 10, 33, 35)
  |  5 => ( 1,  6, 21, 32)
  |  6 => ( 2,  5, 20, 31)
  |  7 => ( 2,  9, 34, 36)
  |  8 => ( 2, 10, 38, 40)
  |  9 => ( 3,  7, 16, 28)
  | 10 => ( 4,  8, 17, 27)
  | 11 => ( 0, 12, 13, 22)
  | 12 => (11, 14, 15, 16)
  | 13 => (11, 17, 18, 19)
  | 14 => (12, 31, 33, 38)
  | 15 => (12, 20, 35, 40)
  | 16 => ( 9, 12, 21, 27)
  | 17 => (10, 13, 20, 28)
  | 18 => (13, 21, 36, 37)
  | 19 => (13, 32, 34, 39)
  | 20 => ( 6, 15, 17, 25)
  | 21 => ( 5, 16, 18, 30)
  | 22 => ( 0, 11, 23, 24)
  | 23 => (22, 25, 26, 27)
  | 24 => (22, 28, 29, 30)
  | 25 => (20, 23, 34, 37)
  | 26 => (23, 31, 36, 39)
  | 27 => (10, 16, 23, 32)
  | 28 => ( 9, 17, 24, 31)
  | 29 => (24, 32, 35, 38)
  | 30 => (21, 24, 33, 40)
  | 31 => ( 6, 14, 26, 28)
  | 32 => ( 5, 19, 27, 29)
  | 33 => ( 4, 14, 30, 34)
  | 34 => ( 7, 19, 25, 33)
  | 35 => ( 4, 15, 29, 36)
  | 36 => ( 7, 18, 26, 35)
  | 37 => ( 3, 18, 25, 38)
  | 38 => ( 8, 14, 29, 37)
  | 39 => ( 3, 19, 26, 40)
  | _  => ( 8, 15, 30, 39)

private def nbrNat (v k : Nat) : Nat :=
  let t := nbrQuad v
  match k with
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | _ => t.2.2.2

private theorem nbrNat_lt (v : Fin 41) (k : Fin 4) : nbrNat v.val k.val < 41 := by
  revert v k
  decide

private def nbr (v : Fin 41) (k : Fin 4) : Fin 41 :=
  ⟨nbrNat v.val k.val, nbrNat_lt v k⟩

private def adjBool (u v : Fin 41) : Bool :=
  (nbr u 0 == v) || (nbr u 1 == v) || (nbr u 2 == v) || (nbr u 3 == v)

private theorem adjBool_irrefl : ∀ v : Fin 41, adjBool v v = false := by
  decide

private theorem nbr_symm_check :
    ∀ v : Fin 41,
      adjBool (nbr v 0) v = true ∧
      adjBool (nbr v 1) v = true ∧
      adjBool (nbr v 2) v = true ∧
      adjBool (nbr v 3) v = true := by
  decide

private theorem adjBool_symm : ∀ u v : Fin 41, adjBool u v = true → adjBool v u = true := by
  intro u v huv
  have hcheck := nbr_symm_check u
  unfold adjBool at huv
  simp only [Bool.or_eq_true, beq_iff_eq] at huv
  rcases huv with ((h0 | h1) | h2) | h3
  · subst h0; exact hcheck.1
  · subst h1; exact hcheck.2.1
  · subst h2; exact hcheck.2.2.1
  · subst h3; exact hcheck.2.2.2

private def G41 : SimpleGraph (Fin 41) where
  Adj u v := adjBool u v = true
  symm := ⟨fun u v h => adjBool_symm u v h⟩
  loopless := ⟨fun v hv => by rw [adjBool_irrefl v] at hv; exact Bool.noConfusion hv⟩

private theorem G41_adj_nbr (v : Fin 41) (k : Fin 4) : G41.Adj v (nbr v k) := by
  change adjBool v (nbr v k) = true
  unfold adjBool
  match k with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp
  | ⟨2, _⟩ => simp
  | ⟨3, _⟩ => simp

private theorem G41_deg_le_four (v : Fin 41) : (G41.neighborSet v).ncard ≤ 4 := by
  have hsub : G41.neighborSet v ⊆ ({nbr v 0, nbr v 1, nbr v 2, nbr v 3} : Set (Fin 41)) := by
    intro w hw
    change adjBool v w = true at hw
    unfold adjBool at hw
    simp only [Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with ((h0 | h1) | h2) | h3
    · exact Or.inl h0.symm
    · exact Or.inr (Or.inl h1.symm)
    · exact Or.inr (Or.inr (Or.inl h2.symm))
    · exact Or.inr (Or.inr (Or.inr h3.symm))
  have hfin : ({nbr v 0, nbr v 1, nbr v 2, nbr v 3} : Set (Fin 41)).Finite :=
    Set.toFinite _
  calc
    (G41.neighborSet v).ncard ≤ ({nbr v 0, nbr v 1, nbr v 2, nbr v 3} : Set (Fin 41)).ncard :=
      Set.ncard_le_ncard hsub hfin
    _ ≤ 4 := by
      have h1 : ({nbr v 0, nbr v 1, nbr v 2, nbr v 3} : Set (Fin 41)).ncard ≤
          ({nbr v 1, nbr v 2, nbr v 3} : Set (Fin 41)).ncard + 1 :=
        Set.ncard_insert_le _ _
      have h2 : ({nbr v 1, nbr v 2, nbr v 3} : Set (Fin 41)).ncard ≤
          ({nbr v 2, nbr v 3} : Set (Fin 41)).ncard + 1 :=
        Set.ncard_insert_le _ _
      have h3 : ({nbr v 2, nbr v 3} : Set (Fin 41)).ncard ≤
          ({nbr v 3} : Set (Fin 41)).ncard + 1 :=
        Set.ncard_insert_le _ _
      have h4 : ({nbr v 3} : Set (Fin 41)).ncard = 1 :=
        Set.ncard_singleton _
      omega

private def hopTable (dst : Nat) : Nat :=
  match dst with
  |  0 => 1334191411083345920
  |  1 => 3868503898304998524588032
  |  2 => 967130226256374813426689
  |  3 => 3853464632108435535712260
  |  4 => 15060121246378590572552
  |  5 => 2573985444793533675343900
  |  6 => 643496783569469115204637
  |  7 => 3784494469252925097569
  |  8 => 963404069183588073211313
  |  9 => 3857264939681292870500452
  | 10 => 978468700881113995346232
  | 11 => 1611900799733341039886338
  | 12 => 2264195471783137879157314
  | 13 => 4183385272161759340112258
  | 14 => 747156498825208597755546
  | 15 => 2169396578262331532503002
  | 16 => 1285779874998410771257702
  | 17 => 326171946888444580291930
  | 18 => 2671836314869181981055910
  | 19 => 4083032739980900288405222
  | 20 => 2396236162844798845986205
  | 21 => 3579406251570301283031068
  | 22 => 3223800445389569288568835
  | 23 => 4509538507353918384221571
  | 24 => 3549961939094899421772355
  | 25 => 1475392316498345002706583
  | 26 => 4319890486035905558869975
  | 27 => 349796674107237713141115
  | 28 => 2495914806229184560330071
  | 29 => 526900326745477485617083
  | 30 => 3349195644513087566617339
  | 31 => 4377413778776370774292061
  | 32 => 4153838318842108033211420
  | 33 => 2834330849565700490900008
  | 34 => 2833666942401785471733353
  | 35 => 1997627469129540685914920
  | 36 => 1987000884643234320796521
  | 37 => 234482080385388808134836
  | 38 => 64478152531429972643253
  | 39 => 3637876974100095589118196
  | _  => 917793698714942692329973

private def hopChoice (dst v : Fin 41) : Nat :=
  (hopTable dst.val >>> (2 * v.val)) &&& 3

private def reachIn (dst : Fin 41) : Nat → Fin 41 → Bool
  | 0, v => v == dst
  | n + 1, v =>
    if v == dst then true
    else
      match hopChoice dst v with
      | 0 => reachIn dst n (nbr v 0)
      | 1 => reachIn dst n (nbr v 1)
      | 2 => reachIn dst n (nbr v 2)
      | _ => reachIn dst n (nbr v 3)

private theorem reach3_all : ∀ dst v : Fin 41, reachIn dst 3 v = true := by
  decide

private theorem walk_from_reach (dst : Fin 41) :
    ∀ (n : Nat) (v : Fin 41), reachIn dst n v = true →
      ∃ p : G41.Walk v dst, p.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro v h
    simp only [reachIn, beq_iff_eq] at h
    subst h
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | succ n ih =>
    intro v h
    unfold reachIn at h
    by_cases hv : v == dst
    · rw [beq_iff_eq] at hv
      subst hv
      exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      cases hc : hopChoice dst v with
      | zero =>
        rw [hc] at h
        obtain ⟨p, hp⟩ := ih (nbr v 0) h
        exact ⟨SimpleGraph.Walk.cons (G41_adj_nbr v 0) p, by simp; omega⟩
      | succ c1 =>
        cases c1 with
        | zero =>
          rw [hc] at h
          obtain ⟨p, hp⟩ := ih (nbr v 1) h
          exact ⟨SimpleGraph.Walk.cons (G41_adj_nbr v 1) p, by simp; omega⟩
        | succ c2 =>
          cases c2 with
          | zero =>
            rw [hc] at h
            obtain ⟨p, hp⟩ := ih (nbr v 2) h
            exact ⟨SimpleGraph.Walk.cons (G41_adj_nbr v 2) p, by simp; omega⟩
          | succ _ =>
            rw [hc] at h
            obtain ⟨p, hp⟩ := ih (nbr v 3) h
            exact ⟨SimpleGraph.Walk.cons (G41_adj_nbr v 3) p, by simp; omega⟩

private theorem G41_diam_le_three (u v : Fin 41) : ∃ p : G41.Walk u v, p.length ≤ 3 :=
  walk_from_reach v 3 u (reach3_all v u)

end DegreeDiameterFourThreeProof

theorem BR.solution : Boundless.Problems.Curated.DegreeDiameterFourThree.Lower :=
  ⟨DegreeDiameterFourThreeProof.G41,
    DegreeDiameterFourThreeProof.G41_deg_le_four,
    DegreeDiameterFourThreeProof.G41_diam_le_three⟩
