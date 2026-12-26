import Boundless.Problems.Curated.KleeneComplementAlphabetCollapse
import Mathlib.Data.Fintype.Pigeonhole

namespace KleeneHierarchyDisproof

open Boundless.Problems.Curated.KleeneComplementAlphabetCollapse

/-- `k`-fold concatenation of `1̄` (`Σ⁺`), with `0`-fold being `1` (`{ε}`). -/
private def powOneComp : Nat → Term
  | 0 => .one
  | k + 1 => .mul .oneComp (powOneComp k)

/-- Concatenation of variables listed in `vs`. -/
private def varProd : List Nat → Term
  | [] => .one
  | v :: vs => .mul (.var v) (varProd vs)

/-- Finite sum of a list of terms. -/
private def bigAdd : List Term → Term
  | [] => .zero
  | t :: ts => .add t (bigAdd ts)

/-- Product of `x_0 ⋯ x_{i-1} · x_{i+1} ⋯ x_N` omitting variable `x_i`. -/
private def skipTerm (N i : Nat) : Term :=
  .mul (varProd (List.range i)) (varProd ((List.range (N - i)).map (· + (i + 1))))

/-- Collision witness term `1̄^j · x_i · 1̄^{N - j}` for `i < j ≤ N`. -/
private def collTerm (N i j : Nat) : Term :=
  .mul (powOneComp j) (.mul (.var i) (powOneComp (N - j)))

/-- Left-hand side `x_0 · x_1 ⋯ x_N`. -/
private def lhsTerm (N : Nat) : Term :=
  varProd (List.range (N + 1))

/-- Right-hand side separating `LANG_N` from `LANG_{N+1}`. -/
private def rhsTerm (N : Nat) : Term :=
  let tLen := powOneComp (N + 2)
  let tSkip := bigAdd ((List.range (N + 1)).map (skipTerm N))
  let tColl := bigAdd ((List.range (N + 1)).flatMap fun j =>
    (List.range j).map fun i => collTerm N i j)
  .add tLen (.add tSkip tColl)

private lemma eval_bigAdd {n : Nat} {V : Nat → List (Fin n) → Prop}
    {ts : List Term} {w : List (Fin n)} :
    (bigAdd ts).eval n V w ↔ ∃ t ∈ ts, t.eval n V w := by
  induction ts with
  | nil => simp [bigAdd, Term.eval]
  | cons t ts ih =>
    simp only [bigAdd, Term.eval, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨s, hs, hsw⟩)
      · exact ⟨t, Or.inl rfl, h⟩
      · exact ⟨s, Or.inr hs, hsw⟩
    · rintro ⟨s, rfl | hs, hsw⟩
      · exact Or.inl hsw
      · exact Or.inr ⟨s, hs, hsw⟩

private lemma eval_powOneComp_le {n : Nat} {V : Nat → List (Fin n) → Prop} :
    ∀ {k : Nat} {w : List (Fin n)}, (powOneComp k).eval n V w → k ≤ w.length
  | 0, _, _ => Nat.zero_le _
  | k + 1, w, hw => by
    rcases hw with ⟨u, u', rfl, hu, hu'⟩
    have h1 : 1 ≤ u.length := List.length_pos_of_ne_nil hu
    have h2 : k ≤ u'.length := eval_powOneComp_le hu'
    simp only [List.length_append]
    omega

private lemma eval_powOneComp_of_length_eq {n : Nat} {V : Nat → List (Fin n) → Prop} :
    ∀ {k : Nat} {w : List (Fin n)}, w.length = k → (powOneComp k).eval n V w
  | 0, w, hw => by
    simp [powOneComp, Term.eval, List.eq_nil_of_length_eq_zero hw]
  | k + 1, [], hw => by simp at hw
  | k + 1, a :: rest, hw => by
    refine ⟨[a], rest, rfl, by simp [Term.eval], ?_⟩
    apply eval_powOneComp_of_length_eq
    simpa using hw

private lemma eval_powOneComp_of_length_ge {n : Nat} {V : Nat → List (Fin n) → Prop} :
    ∀ {k : Nat} {w : List (Fin n)}, 1 ≤ k → k ≤ w.length → (powOneComp k).eval n V w
  | 0, _, hk, _ => by omega
  | 1, w, _, hw => by
    refine ⟨w, [], by simp, ?_, rfl⟩
    intro hnil
    subst hnil
    simp at hw
  | k + 2, [], _, hw => by simp at hw
  | k + 2, a :: rest, _, hw => by
    refine ⟨[a], rest, rfl, by simp [Term.eval], ?_⟩
    apply eval_powOneComp_of_length_ge (by omega)
    simpa using hw

private lemma eval_varProd_factors {n : Nat} {V : Nat → List (Fin n) → Prop} :
    ∀ {vs : List Nat} {w : List (Fin n)},
      (varProd vs).eval n V w →
      ∃ us : List (List (Fin n)),
        ∃ hlen : us.length = vs.length, w = us.flatten ∧
        ∀ i (hi : i < vs.length), V (vs[i]) (us[i]'(hlen ▸ hi))
  | [], w, hw => by
    have hw' : w = [] := hw
    subst hw'
    exact ⟨[], rfl, rfl, fun i hi => by simp at hi⟩
  | v :: vs, w, hw => by
    rcases hw with ⟨u, u', rfl, hu, hu'⟩
    rcases eval_varProd_factors hu' with ⟨us, hlen, rfl, hall⟩
    refine ⟨u :: us, by simp [hlen], rfl, fun i hi => ?_⟩
    cases i with
    | zero => exact hu
    | succ i => exact hall i (by simpa using hi)

private lemma eval_varProd_of_factors {n : Nat} {V : Nat → List (Fin n) → Prop} :
    ∀ {vs : List Nat} {us : List (List (Fin n))} (hlen : us.length = vs.length),
      (∀ i (hi : i < vs.length), V (vs[i]) (us[i]'(hlen ▸ hi))) →
      (varProd vs).eval n V us.flatten
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | v :: vs, u :: us, hlen, hall => by
    refine ⟨u, us.flatten, rfl, hall 0 (by simp), ?_⟩
    exact eval_varProd_of_factors (by simpa using hlen) (fun i hi => hall (i + 1) (by simpa using hi))

private lemma list_flatten_sum_length {α : Type} :
    ∀ (us : List (List α)), us.flatten.length = (us.map List.length).sum
  | [] => rfl
  | u :: us => by simp [list_flatten_sum_length us]

private lemma sum_ge_of_all_ge_one_and_exists_ge_two :
    ∀ (ls : List Nat),
      (∀ x ∈ ls, 1 ≤ x) → (∃ x ∈ ls, 2 ≤ x) → ls.length + 1 ≤ ls.sum
  | [], _, ⟨_, hx, _⟩ => by simp at hx
  | a :: ls, hall, hex => by
    have ha : 1 ≤ a := hall a (by simp)
    have hall' : ∀ x ∈ ls, 1 ≤ x := fun x hx => hall x (by simp [hx])
    have hsum_ge_len : ∀ (ms : List Nat), (∀ x ∈ ms, 1 ≤ x) → ms.length ≤ ms.sum := by
      intro ms hms
      induction ms with
      | nil => simp
      | cons b bs ih =>
        have hb : 1 ≤ b := hms b (by simp)
        have hbs := ih (fun x hx => hms x (by simp [hx]))
        simp only [List.length_cons, List.sum_cons]
        omega
    rcases hex with ⟨x, hx, hx2⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · have hrest := hsum_ge_len ls hall'
      simp only [List.length_cons, List.sum_cons]
      omega
    · have hrest := sum_ge_of_all_ge_one_and_exists_ge_two ls hall' ⟨x, hx', hx2⟩
      simp only [List.length_cons, List.sum_cons]
      omega

private lemma langLe_N (N : Nat) : LangLe N (lhsTerm N) (rhsTerm N) := by
  intro V w hw
  rcases eval_varProd_factors hw with ⟨us, hlen, rfl, hall⟩
  have hlen' : us.length = N + 1 := by simpa using hlen
  by_cases hnil : ∃ i : Fin (N + 1), us[i.val]'(by omega) = []
  · rcases hnil with ⟨i, hi_nil⟩
    refine Or.inr (Or.inl ?_)
    rw [eval_bigAdd]
    refine ⟨skipTerm N i.val, List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩, ?_⟩
    have hsplit : us = us.take i.val ++ [us[i.val]'(by omega)] ++ us.drop (i.val + 1) := by
      calc us = us.take i.val ++ us.drop i.val := (List.take_append_drop i.val us).symm
        _ = us.take i.val ++ (us[i.val]'(by omega) :: us.drop (i.val + 1)) := by
              rw [List.drop_eq_getElem_cons (by omega)]
        _ = us.take i.val ++ [us[i.val]'(by omega)] ++ us.drop (i.val + 1) := by simp
    have hflat : us.flatten = (us.take i.val).flatten ++ (us.drop (i.val + 1)).flatten := by
      conv_lhs => rw [hsplit]
      simp [hi_nil]
    rw [hflat]
    refine ⟨(us.take i.val).flatten, (us.drop (i.val + 1)).flatten, rfl, ?_, ?_⟩
    · apply eval_varProd_of_factors (by simp [hlen'])
      intro k hk
      have hki : k < i.val := by simpa using hk
      have hkN : k < N + 1 := by omega
      have hget_us : (us.take i.val)[k]'(by simp [hlen']; omega) = us[k]'(by omega) :=
        List.getElem_take
      have hget_r : (List.range i.val)[k]'hk = (List.range (N + 1))[k]'(by simpa using hkN) := by
        simp
      rw [hget_us, hget_r]
      exact hall k (by simpa using hkN)
    · apply eval_varProd_of_factors (by simp [hlen'])
      intro k hk
      have hk' : k < N - i.val := by simpa using hk
      have hkN : i.val + 1 + k < N + 1 := by omega
      have hget_us : (us.drop (i.val + 1))[k]'(by simp [hlen']; omega) =
          us[i.val + 1 + k]'(by omega) := List.getElem_drop
      have hget_r : ((List.range (N - i.val)).map (· + (i.val + 1)))[k]'hk =
          (List.range (N + 1))[i.val + 1 + k]'(by simpa using hkN) := by
        simp; omega
      rw [hget_us, hget_r]
      exact hall (i.val + 1 + k) (by simpa using hkN)
  · push Not at hnil
    have hpos : ∀ k (hk : k < us.length), 1 ≤ (us[k]'hk).length := fun k hk =>
      List.length_pos_of_ne_nil (hnil ⟨k, by omega⟩)
    by_cases hgt : ∃ k : Fin (N + 1), 2 ≤ (us[k.val]'(by omega)).length
    · refine Or.inl ?_
      apply eval_powOneComp_of_length_ge (by omega)
      rw [list_flatten_sum_length]
      have h1 : ∀ x ∈ us.map List.length, 1 ≤ x := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
        rcases List.getElem_of_mem hu with ⟨k, hk, rfl⟩
        exact hpos k hk
      have h2 : ∃ x ∈ us.map List.length, 2 ≤ x := by
        rcases hgt with ⟨k, hk2⟩
        refine ⟨(us[k.val]'(by omega)).length, List.mem_map.mpr ?_, hk2⟩
        exact ⟨us[k.val]'(by omega), List.getElem_mem (by omega), rfl⟩
      have hsum := sum_ge_of_all_ge_one_and_exists_ge_two (us.map List.length) h1 h2
      simp only [List.length_map, hlen'] at hsum
      omega
    · push Not at hgt
      have hlen1 : ∀ k : Fin (N + 1), (us[k.val]'(by omega)).length = 1 := fun k => by
        have h1 := hpos k.val (by omega)
        have h2 := hgt k
        omega
      let letter : Fin (N + 1) → Fin N := fun k =>
        (us[k.val]'(by omega))[0]'(by rw [hlen1 k]; omega)
      have hsingle : ∀ k : Fin (N + 1), us[k.val]'(by omega) = [letter k] := fun k => by
        have hl := hlen1 k
        generalize h : us[k.val]'(by omega) = u at hl ⊢
        cases u with
        | nil => simp at hl
        | cons a rest =>
          have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
          subst hrest
          simp [letter, h]
      have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
      rcases Fintype.exists_ne_map_eq_of_card_lt letter hcard with ⟨p, q, hpq, heq⟩
      have hpair : ∃ i j : Fin (N + 1), i.val < j.val ∧ letter i = letter j := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hgt'
        · exact ⟨p, q, hlt, heq⟩
        · exact ⟨q, p, hgt', heq.symm⟩
      rcases hpair with ⟨i, j, hij, hlet⟩
      refine Or.inr (Or.inr ?_)
      rw [eval_bigAdd]
      refine ⟨collTerm N i.val j.val, ?_, ?_⟩
      · rw [List.mem_flatMap]
        refine ⟨j.val, List.mem_range.mpr j.isLt, ?_⟩
        exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr hij, rfl⟩
      · have hsplit : us = us.take j.val ++ [us[j.val]'(by omega)] ++ us.drop (j.val + 1) := by
          calc us = us.take j.val ++ us.drop j.val := (List.take_append_drop j.val us).symm
            _ = us.take j.val ++ (us[j.val]'(by omega) :: us.drop (j.val + 1)) := by
                  rw [List.drop_eq_getElem_cons (by omega)]
            _ = us.take j.val ++ [us[j.val]'(by omega)] ++ us.drop (j.val + 1) := by simp
        have hflat : us.flatten =
            (us.take j.val).flatten ++ (us[j.val]'(by omega) ++ (us.drop (j.val + 1)).flatten) := by
          calc us.flatten
              = (us.take j.val ++ [us[j.val]'(by omega)] ++ us.drop (j.val + 1)).flatten :=
                  congrArg List.flatten hsplit
            _ = (us.take j.val).flatten ++ (us[j.val]'(by omega) ++ (us.drop (j.val + 1)).flatten) := by
                  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
                    List.append_assoc]
        rw [hflat]
        have hsum_ones : ∀ (ms : List (List (Fin N))),
            (∀ u ∈ ms, u.length = 1) → ms.flatten.length = ms.length := by
          intro ms hms
          induction ms with
          | nil => rfl
          | cons u rest ih =>
            simp [hms u (by simp), ih (fun v hv => hms v (by simp [hv]))]
            omega
        have hall1 : ∀ u ∈ us, u.length = 1 := by
          intro u hu
          rcases List.getElem_of_mem hu with ⟨k, hk, rfl⟩
          exact hlen1 ⟨k, by omega⟩
        refine ⟨(us.take j.val).flatten,
          us[j.val]'(by omega) ++ (us.drop (j.val + 1)).flatten, rfl, ?_, ?_⟩
        · apply eval_powOneComp_of_length_eq
          rw [hsum_ones _ (fun u hu => hall1 u (List.mem_of_mem_take hu))]
          simp [hlen']
        · refine ⟨us[j.val]'(by omega), (us.drop (j.val + 1)).flatten, rfl, ?_, ?_⟩
          · change V i.val (us[j.val]'(by omega))
            rw [hsingle j, ← hlet, ← hsingle i]
            have hi_mem := hall i.val (by simp)
            simpa using hi_mem
          · apply eval_powOneComp_of_length_eq
            rw [hsum_ones _ (fun u hu => hall1 u (List.mem_of_mem_drop hu))]
            simp [hlen']

private lemma eval_varProd_singleton_length {N : Nat}
    (V : Nat → List (Fin (N + 1)) → Prop)
    (hV : ∀ k u, V k u → u.length = 1) :
    ∀ {vs : List Nat} {w : List (Fin (N + 1))},
      (varProd vs).eval (N + 1) V w → w.length = vs.length
  | [], w, hw => by
    have hw' : w = [] := hw
    subst hw'
    rfl
  | v :: vs, w, hw => by
    rcases hw with ⟨u, u', rfl, hu, hu'⟩
    have h1 := hV v u hu
    have h2 := eval_varProd_singleton_length V hV hu'
    simp only [List.length_append, List.length_cons]
    omega

private lemma not_langLe_succ (N : Nat) : ¬ LangLe (N + 1) (lhsTerm N) (rhsTerm N) := by
  intro hle
  let V : Nat → List (Fin (N + 1)) → Prop := fun k u =>
    ∃ hk : k < N + 1, u = [⟨k, hk⟩]
  let w : List (Fin (N + 1)) := List.finRange (N + 1)
  have hw_len : w.length = N + 1 := by simp [w]
  have hw_lhs : (lhsTerm N).eval (N + 1) V w := by
    let us : List (List (Fin (N + 1))) := (List.finRange (N + 1)).map fun k => [k]
    have hflat : us.flatten = w := by
      have h : ∀ (l : List (Fin (N + 1))), (l.map fun a => [a]).flatten = l := by
        intro l
        induction l with
        | nil => rfl
        | cons a rest ih => simp [ih]
      exact h (List.finRange (N + 1))
    rw [← hflat]
    apply eval_varProd_of_factors (by simp [us])
    intro k hk
    have hk' : k < N + 1 := by simpa using hk
    simp only [List.getElem_range]
    refine ⟨hk', ?_⟩
    simp [us]
  have hw_rhs := hle V w hw_lhs
  rcases hw_rhs with hlen | hskip | hcoll
  · have hge := eval_powOneComp_le hlen
    omega
  · rw [eval_bigAdd] at hskip
    rcases hskip with ⟨t, ht, htw⟩
    rcases List.mem_map.mp ht with ⟨i, hi, rfl⟩
    have hi' : i < N + 1 := List.mem_range.mp hi
    rcases htw with ⟨u₁, u₂, heq, hu₁, hu₂⟩
    have hVlen : ∀ k u, V k u → u.length = 1 := by
      rintro k u ⟨_, rfl⟩
      rfl
    have hl1 := eval_varProd_singleton_length V hVlen hu₁
    have hl2 := eval_varProd_singleton_length V hVlen hu₂
    have htot : w.length = u₁.length + u₂.length := by rw [heq, List.length_append]
    simp only [List.length_range, List.length_map] at hl1 hl2
    omega
  · rw [eval_bigAdd] at hcoll
    rcases hcoll with ⟨t, ht, htw⟩
    rcases List.mem_flatMap.mp ht with ⟨j, hj, hti⟩
    have hj' : j < N + 1 := List.mem_range.mp hj
    rcases List.mem_map.mp hti with ⟨i, hi, rfl⟩
    have hij : i < j := List.mem_range.mp hi
    rcases htw with ⟨p, mq, heq1, hp, ⟨m, q, heq2, hm, hq⟩⟩
    have hp_ge := eval_powOneComp_le hp
    have hq_ge := eval_powOneComp_le hq
    rcases hm with ⟨hi_lt, rfl⟩
    have htot : w.length = p.length + 1 + q.length := by
      rw [heq1, heq2, List.length_append, List.length_append]
      simp only [List.length_singleton]
      omega
    have hp_eq : p.length = j := by omega
    have hget : w[j]'(by omega) = ⟨i, hi_lt⟩ := by
      have h1 : w = p ++ (⟨i, hi_lt⟩ :: q) := by simpa [heq2] using heq1
      conv_lhs => simp only [h1]
      rw [List.getElem_append_right (by omega)]
      simp [hp_eq]
    have hget_w : w[j]'(by omega) = ⟨j, hj'⟩ := by
      simp [w]
    rw [hget_w] at hget
    have hij_eq : j = i := congrArg Fin.val hget
    omega

end KleeneHierarchyDisproof

theorem BR.solution :
    ¬ Boundless.Problems.Curated.KleeneComplementAlphabetCollapse.Goal := by
  rintro ⟨N, _, hstab⟩
  have hiff := hstab (N + 1) (Nat.le_succ N)
    (KleeneHierarchyDisproof.lhsTerm N) (KleeneHierarchyDisproof.rhsTerm N)
  exact KleeneHierarchyDisproof.not_langLe_succ N
    (hiff.mpr (KleeneHierarchyDisproof.langLe_N N))
