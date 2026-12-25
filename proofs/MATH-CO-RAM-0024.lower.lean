import Boundless.Problems.Curated.RamseyFourSix
import Mathlib.Data.Finset.Card

namespace RamseyFourSixProof

private def adjMask (v : Nat) : Nat :=
  match v with
  | 0 => 32522379416
  | 1 => 30951358896
  | 2 => 27809317728
  | 3 => 21258913377
  | 4 => 8422394883
  | 5 => 16853047310
  | 6 => 33439756300
  | 7 => 5793909763
  | 8 => 11319400966
  | 9 => 22636713228
  | 10 => 11182113432
  | 11 => 22097891760
  | 12 => 10104482656
  | 13 => 19942608961
  | 14 => 6952452874
  | 15 => 13638698516
  | 16 => 25937054776
  | 17 => 19661903952
  | 18 => 5230358561
  | 19 => 10460700867
  | 20 => 20655047047
  | 21 => 12953315657
  | 22 => 25921311363
  | 23 => 19630368038
  | 24 => 811535052
  | 25 => 1755206937
  | 26 => 3225217586
  | 27 => 6481892580
  | 28 => 9689257119
  | 29 => 17231030590
  | 30 => 4665643772
  | 31 => 210920825
  | 32 => 18390239987
  | 33 => 275354983
  | _ => 4845677135

private def compMask (v : Nat) : Nat :=
  match v with
  | 0 => 1837358950
  | 1 => 3408379469
  | 2 => 6550420635
  | 3 => 13100824982
  | 4 => 25937343468
  | 5 => 17506691025
  | 6 => 919982003
  | 7 => 28565828476
  | 8 => 23040337145
  | 9 => 11723024627
  | 10 => 23177623911
  | 11 => 12261844559
  | 12 => 24255251615
  | 13 => 14417121214
  | 14 => 27407269109
  | 15 => 20721007083
  | 16 => 8422618055
  | 17 => 14697703343
  | 18 => 29129117662
  | 19 => 23898513212
  | 20 => 13703642744
  | 21 => 21404325558
  | 22 => 8434232700
  | 23 => 14720981721
  | 24 => 33531426099
  | 25 => 32570976998
  | 26 => 31067411917
  | 27 => 27743628059
  | 28 => 24402045792
  | 29 => 16591836865
  | 30 => 28620352771
  | 31 => 32001333894
  | 32 => 11674531084
  | 33 => 25494448792
  | _ => 12334192048

private def fullMask35 : Nat := 34359738367

private def hasBit (m i : Nat) : Bool :=
  m.testBit i

private theorem adj_irrefl : ∀ v : Fin 35, hasBit (adjMask v.val) v.val = false := by
  decide

private theorem adj_symm : ∀ u v : Fin 35,
    hasBit (adjMask u.val) v.val = hasBit (adjMask v.val) u.val := by
  decide

private theorem comp_spec : ∀ u v : Fin 35,
    u ≠ v → hasBit (compMask u.val) v.val = !(hasBit (adjMask u.val) v.val) := by
  decide

private theorem fullMask35_bit : ∀ v : Fin 35, hasBit fullMask35 v.val = true := by
  decide

private def G35 : SimpleGraph (Fin 35) where
  Adj u v := hasBit (adjMask u.val) v.val = true
  symm := ⟨fun u v h => by rw [← adj_symm u v]; exact h⟩
  loopless := ⟨fun v hv => by rw [adj_irrefl v] at hv; exact Bool.noConfusion hv⟩

private theorem hasBit_and (a b i : Nat) :
    hasBit (a &&& b) i = (hasBit a i && hasBit b i) :=
  Nat.testBit_and a b i

private theorem shiftRight_eq_zero_imp_hasBit_false (cand start i : Nat)
    (h0 : cand >>> start = 0) (hle : start ≤ i) : hasBit cand i = false := by
  unfold hasBit Nat.testBit
  have hi : i = start + (i - start) := by omega
  rw [hi, Nat.shiftRight_add, h0]
  have hsr : (0 : Nat) >>> (i - start) = 0 := Nat.zero_shiftRight _
  rw [hsr]
  rfl

private def noCliqueLoop (step : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | rem + 1, idx, cand =>
    if cand >>> idx == 0 then true
    else if hasBit cand idx then
      step idx cand && noCliqueLoop step rem (idx + 1) cand
    else
      noCliqueLoop step rem (idx + 1) cand

private def noClique (mask : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | 1, start, cand => cand >>> start == 0
  | k + 2, start, cand =>
    noCliqueLoop (fun idx c => noClique mask (k + 1) (idx + 1) (c &&& mask idx))
      (35 - start) start cand

private theorem noCliqueLoop_sound (step : Nat → Nat → Bool) :
    ∀ (rem idx cand : Nat),
      noCliqueLoop step rem idx cand = true →
      ∀ v : Nat, idx ≤ v → v < idx + rem → hasBit cand v = true →
        step v cand = true := by
  intro rem
  induction rem with
  | zero =>
    intro idx cand _ v h1 h2 _
    omega
  | succ rem ih =>
    intro idx cand hloop v hle hlt hbit
    unfold noCliqueLoop at hloop
    by_cases hz : cand >>> idx == 0
    · rw [beq_iff_eq] at hz
      have hbf := shiftRight_eq_zero_imp_hasBit_false cand idx v hz hle
      rw [hbf] at hbit
      exact Bool.noConfusion hbit
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hloop
      by_cases heq : v = idx
      · subst heq
        simp only [hbit, ↓reduceIte, Bool.and_eq_true] at hloop
        exact hloop.1
      · have hle' : idx + 1 ≤ v := by omega
        have hlt' : v < (idx + 1) + rem := by omega
        by_cases hb0 : hasBit cand idx = true
        · simp only [hb0, ↓reduceIte, Bool.and_eq_true] at hloop
          exact ih (idx + 1) cand hloop.2 v hle' hlt' hbit
        · simp only [hb0] at hloop
          exact ih (idx + 1) cand hloop v hle' hlt' hbit

private theorem noClique_sound (mask : Nat → Nat) (k : Nat) :
    ∀ (start cand : Nat),
      noClique mask k start cand = true →
      ∀ (S : Finset (Fin 35)),
        S.card = k →
        (∀ x ∈ S, start ≤ x.val ∧ hasBit cand x.val = true) →
        (∀ x ∈ S, ∀ y ∈ S, x < y → hasBit (mask x.val) y.val = true) →
        False := by
  induction k with
  | zero =>
    intro start cand h
    exact Bool.noConfusion h
  | succ k ih =>
    cases k with
    | zero =>
      intro start cand h S hcard hmem _
      unfold noClique at h
      rw [beq_iff_eq] at h
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      have ⟨hle, hbit⟩ := hmem x hx
      have hbf := shiftRight_eq_zero_imp_hasBit_false cand start x.val h hle
      rw [hbf] at hbit
      exact Bool.noConfusion hbit
    | succ k' =>
      intro start cand h S hcard hmem hadj
      unfold noClique at h
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let m : Fin 35 := S.min' hne
      have hm_mem : m ∈ S := Finset.min'_mem S hne
      have ⟨hm_le, hm_bit⟩ := hmem m hm_mem
      have hm_lt : m.val < start + (35 - start) := by
        have := m.isLt
        omega
      have hstep : noClique mask (k' + 1) (m.val + 1) (cand &&& mask m.val) = true :=
        noCliqueLoop_sound
          (fun idx c => noClique mask (k' + 1) (idx + 1) (c &&& mask idx))
          (35 - start) start cand h m.val hm_le hm_lt hm_bit
      let S' : Finset (Fin 35) := S.erase m
      have hcard' : S'.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hm_mem, hcard]
        omega
      have hmem' : ∀ y ∈ S', m.val + 1 ≤ y.val ∧ hasBit (cand &&& mask m.val) y.val = true := by
        intro y hy
        have hy_ne : y ≠ m := Finset.ne_of_mem_erase hy
        have hy_S : y ∈ S := Finset.mem_of_mem_erase hy
        have hmy_le : m ≤ y := Finset.min'_le S y hy_S
        have hmy_lt : m < y := lt_of_le_of_ne hmy_le hy_ne.symm
        have hval_lt : m.val < y.val := hmy_lt
        have ⟨_, hy_bit⟩ := hmem y hy_S
        have hm_adj : hasBit (mask m.val) y.val = true := hadj m hm_mem y hy_S hmy_lt
        refine ⟨by omega, ?_⟩
        rw [hasBit_and, hy_bit, hm_adj]
        rfl
      have hadj' : ∀ x ∈ S', ∀ y ∈ S', x < y → hasBit (mask x.val) y.val = true := by
        intro x hx y hy hxy
        exact hadj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      exact ih (m.val + 1) (cand &&& mask m.val) hstep S' hcard' hmem' hadj'

private theorem check_no_k4 : noClique adjMask 4 0 fullMask35 = true := by
  decide

private theorem check_no_i6 : noClique compMask 6 0 fullMask35 = true := by
  decide

private theorem G35_cliqueFree_four : G35.CliqueFree 4 := by
  intro S hS
  have hclq : G35.IsClique (S : Set (Fin 35)) := hS.1
  have hcard : S.card = 4 := hS.2
  refine noClique_sound adjMask 4 0 fullMask35 check_no_k4 S hcard ?_ ?_
  · intro x _
    exact ⟨Nat.zero_le _, fullMask35_bit x⟩
  · intro x hx y hy hxy
    exact hclq hx hy (ne_of_lt hxy)

private theorem G35_compl_cliqueFree_six : G35ᶜ.CliqueFree 6 := by
  intro S hS
  have hclq : G35ᶜ.IsClique (S : Set (Fin 35)) := hS.1
  have hcard : S.card = 6 := hS.2
  refine noClique_sound compMask 6 0 fullMask35 check_no_i6 S hcard ?_ ?_
  · intro x _
    exact ⟨Nat.zero_le _, fullMask35_bit x⟩
  · intro x hx y hy hxy
    have hne : x ≠ y := ne_of_lt hxy
    have hadj_c : G35ᶜ.Adj x y := hclq hx hy hne
    have hnot_adj : ¬ G35.Adj x y := hadj_c.2
    have hfalse : hasBit (adjMask x.val) y.val = false := by
      cases hb : hasBit (adjMask x.val) y.val
      · rfl
      · exact False.elim (hnot_adj hb)
    rw [comp_spec x y hne, hfalse]
    rfl

end RamseyFourSixProof

theorem BR.solution : Boundless.Problems.Curated.RamseyFourSix.Lower := by
  intro hArrows
  rcases hArrows RamseyFourSixProof.G35 with h4 | h6
  · exact h4 RamseyFourSixProof.G35_cliqueFree_four
  · exact h6 RamseyFourSixProof.G35_compl_cliqueFree_six
