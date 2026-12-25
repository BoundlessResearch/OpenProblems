import Boundless.Problems.Curated.SzykulaCompressSeries


open Boundless.Problems.Curated.SzykulaCompressSeries

private lemma run_append (k s : ℕ) (u v : List Bool) :
    run k s (u ++ v) = run k (run k s u) v := by
  unfold run
  exact List.foldl_append

private lemma all_range_true {n : ℕ} {f : ℕ → Bool}
    (h : (List.range n).all f = true) : ∀ i, i < n → f i = true := by
  intro i hi
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

private def checkMap (k : ℕ) (c : List Bool) (m : List ℕ) : Bool :=
  let n := 3 * k + 6
  (List.range n).all (fun i =>
    let r := run k i c
    (r == m.getD i 0) && decide (r < n))

private def applyMaps (ms : List (List ℕ)) (s : ℕ) : ℕ :=
  ms.foldl (fun st m => m.getD st 0) s

private lemma run_flatten_eq_applyMaps (k : ℕ) :
    ∀ (pairs : List (List Bool × List ℕ)),
      (∀ p ∈ pairs, checkMap k p.1 p.2 = true) →
      ∀ s, s < 3 * k + 6 →
        run k s (pairs.map Prod.fst).flatten = applyMaps (pairs.map Prod.snd) s := by
  intro pairs
  induction pairs with
  | nil =>
      intro _ s _
      rfl
  | cons hd tl ih =>
      intro hok s hs
      have hhd : checkMap k hd.1 hd.2 = true := hok hd (by simp)
      have htl : ∀ p ∈ tl, checkMap k p.1 p.2 = true := fun p hp => hok p (by simp [hp])
      have hsi := Bool.and_eq_true _ _ |>.mp (all_range_true hhd s hs)
      have heq : run k s hd.1 = hd.2.getD s 0 := beq_iff_eq.mp hsi.1
      have hlt : run k s hd.1 < 3 * k + 6 := of_decide_eq_true hsi.2
      simp only [List.map_cons, List.flatten_cons, applyMaps, List.foldl_cons, run_append]
      rw [heq]
      exact ih htl (hd.2.getD s 0) (by rwa [← heq])

private def checkClosed (k : ℕ) : Bool :=
  let n := 3 * k + 6
  (List.range n).all (fun i => stepA k i < n && stepB k i < n)

private def checkRow (k : ℕ) (d : ℕ → ℕ → ℕ) (p : ℕ) : Bool :=
  let n := 3 * k + 6
  (d p p == 0) &&
  (List.range n).all (fun q =>
    decide (d p q ≤ 1 + d (stepA k p) (stepA k q)) &&
    decide (d p q ≤ 1 + d (stepB k p) (stepB k q)))

private def checkQ0Bound (k : ℕ) (d : ℕ → ℕ → ℕ) : Bool :=
  let n := 3 * k + 6
  (List.range n).all (fun j => j == 0 || decide (4 * k + 8 ≤ d 0 j))

private lemma sync_of_pairs {k : ℕ} {pairs : List (List Bool × List ℕ)}
    (hmaps : ∀ p ∈ pairs, checkMap k p.1 p.2 = true)
    (htgt : ∀ i, i < 3 * k + 6 → applyMaps (pairs.map Prod.snd) i = 2) : Synchronizing k := by
  refine ⟨(pairs.map Prod.fst).flatten, ?_⟩
  intro i j hi hj
  rw [run_flatten_eq_applyMaps k pairs hmaps i hi,
      run_flatten_eq_applyMaps k pairs hmaps j hj,
      htgt i hi, htgt j hj]

private lemma potential_le_len {k : ℕ} {d : ℕ → ℕ → ℕ}
    (hcl : checkClosed k = true)
    (hrows : ∀ p, p < 3 * k + 6 → checkRow k d p = true) :
    ∀ (w : List Bool) (p q : ℕ), p < 3 * k + 6 → q < 3 * k + 6 →
      run k p w = run k q w → d p q ≤ w.length := by
  intro w
  induction w with
  | nil =>
      intro p q hp _ heq
      have hpq : p = q := heq
      subst hpq
      have h0 : d p p = 0 :=
        beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (hrows p hp)).1
      omega
  | cons c ws ih =>
      intro p q hp hq heq
      have hclP := Bool.and_eq_true _ _ |>.mp (all_range_true hcl p hp)
      have hclQ := Bool.and_eq_true _ _ |>.mp (all_range_true hcl q hq)
      have hpotP := (Bool.and_eq_true _ _ |>.mp (hrows p hp)).2
      have hpotPQ := Bool.and_eq_true _ _ |>.mp (all_range_true hpotP q hq)
      cases c with
      | false =>
          have hstep : d p q ≤ 1 + d (stepA k p) (stepA k q) :=
            of_decide_eq_true hpotPQ.1
          have hsub : d (stepA k p) (stepA k q) ≤ ws.length :=
            ih (stepA k p) (stepA k q) (of_decide_eq_true hclP.1) (of_decide_eq_true hclQ.1) heq
          simp only [List.length_cons]
          omega
      | true =>
          have hstep : d p q ≤ 1 + d (stepB k p) (stepB k q) :=
            of_decide_eq_true hpotPQ.2
          have hsub : d (stepB k p) (stepB k q) ≤ ws.length :=
            ih (stepB k p) (stepB k q) (of_decide_eq_true hclP.2) (of_decide_eq_true hclQ.2) heq
          simp only [List.length_cons]
          omega

private lemma wit_eq {k t0 t2 m0 m2 : ℕ}
    (h1 : run k 0 (List.replicate (k + 2) [true, false]).flatten = m0)
    (h2 : run k m0 (List.replicate (k + 2) [false, true]).flatten = t0)
    (h3 : run k 2 (List.replicate (k + 2) [true, false]).flatten = m2)
    (h4 : run k m2 (List.replicate (k + 2) [false, true]).flatten = t2)
    (heq : t0 = t2) : run k 0 (witness k) = run k 2 (witness k) := by
  unfold witness
  rw [run_append, run_append, h1, h2, h3, h4, heq]

private lemma holds_of_cert (k : ℕ) (pairs : List (List Bool × List ℕ)) (d : ℕ → ℕ → ℕ)
    (hmaps : ∀ p ∈ pairs, checkMap k p.1 p.2 = true)
    (htgt : ∀ i, i < 3 * k + 6 → applyMaps (pairs.map Prod.snd) i = 2)
    (hwit : run k 0 (witness k) = run k 2 (witness k))
    (hlen : (witness k).length = 4 * k + 8)
    (hcl : checkClosed k = true)
    (hrows : ∀ p, p < 3 * k + 6 → checkRow k d p = true)
    (hq0 : checkQ0Bound k d = true) :
    HoldsAt k := by
  refine ⟨sync_of_pairs hmaps htgt, ⟨2, by omega, by omega, hwit⟩, ?_⟩
  intro u hu
  rcases hu with ⟨q, hqlt, hqnz, hrun⟩
  have hle : d 0 q ≤ u.length :=
    potential_le_len hcl hrows u 0 q (by omega) hqlt hrun
  have hq0b := Bool.or_eq_true _ _ |>.mp (all_range_true hq0 q hqlt)
  have hge : 4 * k + 8 ≤ d 0 q := by
    rcases hq0b with hz | hge
    · exfalso; exact hqnz (beq_iff_eq.mp hz)
    · exact of_decide_eq_true hge
  omega

private def c1_0 : List Bool := [true, false, true, false, true, false, false, true]
private def m1_0 : List ℕ := [8, 2, 3, 0, 1, 1, 0, 3, 1]
private def c1_1 : List Bool := [false, true, false, true, false, true, false, false]
private def m1_1 : List ℕ := [7, 2, 3, 0, 1, 1, 2, 1, 0]
private def c1_2 : List Bool := [false, true, false, true]
private def m1_2 : List ℕ := [3, 5, 1, 2, 0, 0, 7, 0, 2]
private def pairs1 : List (List Bool × List ℕ) := [
  (c1_0, m1_0), (c1_1, m1_1), (c1_0, m1_0), (c1_1, m1_1),
  (c1_0, m1_0), (c1_2, m1_2)
]

private lemma cm1_0 : checkMap 1 c1_0 m1_0 = true := rfl
private lemma cm1_1 : checkMap 1 c1_1 m1_1 = true := rfl
private lemma cm1_2 : checkMap 1 c1_2 m1_2 = true := rfl
private lemma maps_k1 : ∀ p ∈ pairs1, checkMap 1 p.1 p.2 = true := by
  intro p hp
  simp only [pairs1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cm1_0
  · exact cm1_1
  · exact cm1_0
  · exact cm1_1
  · exact cm1_0
  · exact cm1_2

private def distRow1 : ℕ → List ℕ
  | 0 => [0, 13, 12, 20, 19, 14, 13, 12, 18]
  | 1 => [13, 0, 21, 11, 15, 18, 6, 17, 11]
  | 2 => [12, 21, 0, 16, 10, 7, 17, 5, 10]
  | 3 => [20, 11, 16, 0, 8, 9, 1, 9, 4]
  | 4 => [19, 15, 10, 8, 0, 2, 8, 1, 3]
  | 5 => [14, 18, 7, 9, 2, 0, 11, 2, 2]
  | 6 => [13, 6, 17, 1, 8, 11, 0, 10, 6]
  | 7 => [12, 17, 5, 9, 1, 2, 10, 0, 5]
  | 8 => [18, 11, 10, 4, 3, 2, 6, 5, 0]
  | _ => []
private def distFn1 (p q : ℕ) : ℕ := (distRow1 p).getD q 0

private lemma rows_k1 : ∀ p, p < 9 → checkRow 1 distFn1 p = true := by
  intro p hp
  match p with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | _ + 9 => omega

private lemma tgt_k1 : ∀ i, i < 9 → applyMaps (pairs1.map Prod.snd) i = 2 := by
  intro i hi
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | _ + 9 => omega

private lemma wit_k1 : run 1 0 (witness 1) = run 1 2 (witness 1) :=
  wit_eq (k := 1) (m0 := 6) (m2 := 1) (t0 := 2) (t2 := 2) rfl rfl rfl rfl rfl

private lemma holds_k1 : HoldsAt 1 :=
  holds_of_cert 1 pairs1 distFn1 maps_k1 tgt_k1 wit_k1
    rfl rfl rows_k1 rfl

private def c2_0 : List Bool := [true, false, true, false, true, false, true, false]
private def m2_0 : List ℕ := [8, 6, 1, 4, 0, 2, 2, 0, 4, 1, 2, 0]
private def c2_1 : List Bool := [false, true, false, true, false, true, false, true]
private def m2_1 : List ℕ := [7, 2, 5, 0, 3, 1, 1, 3, 2, 3, 0, 1]
private def c2_2 : List Bool := [false, true, false, false, true, false, true, false]
private def m2_2 : List ℕ := [2, 0, 4, 1, 6, 10, 8, 6, 1, 6, 3, 8]
private def c2_3 : List Bool := [true, false, true, false, false, true, false, true]
private def m2_3 : List ℕ := [0, 1, 2, 3, 11, 5, 5, 7, 3, 9, 5, 7]
private def c2_4 : List Bool := [false, false, true, false, true, false, true, false]
private def m2_4 : List ℕ := [6, 4, 8, 2, 1, 0, 0, 3, 2, 1, 0, 1]
private def c2_5 : List Bool := [false, true, false, true, false, false, true, false]
private def m2_5 : List ℕ := [1, 3, 0, 11, 2, 4, 4, 2, 10, 2, 6, 4]
private def c2_6 : List Bool := [true, false, true, false, true]
private def m2_6 : List ℕ := [5, 3, 7, 1, 2, 0, 0, 2, 1, 9, 0, 2]
private def pairs2 : List (List Bool × List ℕ) := [
  (c2_0, m2_0), (c2_1, m2_1), (c2_2, m2_2), (c2_3, m2_3),
  (c2_1, m2_1), (c2_4, m2_4), (c2_3, m2_3), (c2_5, m2_5),
  (c2_6, m2_6)
]

private lemma cm2_0 : checkMap 2 c2_0 m2_0 = true := rfl
private lemma cm2_1 : checkMap 2 c2_1 m2_1 = true := rfl
private lemma cm2_2 : checkMap 2 c2_2 m2_2 = true := rfl
private lemma cm2_3 : checkMap 2 c2_3 m2_3 = true := rfl
private lemma cm2_4 : checkMap 2 c2_4 m2_4 = true := rfl
private lemma cm2_5 : checkMap 2 c2_5 m2_5 = true := rfl
private lemma cm2_6 : checkMap 2 c2_6 m2_6 = true := rfl
private lemma maps_k2 : ∀ p ∈ pairs2, checkMap 2 p.1 p.2 = true := by
  intro p hp
  simp only [pairs2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cm2_0
  · exact cm2_1
  · exact cm2_2
  · exact cm2_3
  · exact cm2_1
  · exact cm2_4
  · exact cm2_3
  · exact cm2_5
  · exact cm2_6

private def distRow2 : ℕ → List ℕ
  | 0 => [0, 17, 16, 26, 25, 31, 30, 18, 17, 16, 26, 25]
  | 1 => [17, 0, 27, 15, 32, 24, 19, 29, 8, 27, 15, 24]
  | 2 => [16, 27, 0, 33, 14, 20, 23, 9, 28, 7, 23, 14]
  | 3 => [26, 15, 33, 0, 21, 13, 10, 22, 1, 22, 6, 13]
  | 4 => [25, 32, 14, 21, 0, 11, 12, 2, 21, 1, 12, 5]
  | 5 => [31, 24, 20, 13, 11, 0, 3, 11, 15, 11, 2, 4]
  | 6 => [30, 19, 23, 10, 12, 3, 0, 16, 10, 14, 3, 3]
  | 7 => [18, 29, 9, 22, 2, 11, 16, 0, 24, 2, 15, 4]
  | 8 => [17, 8, 28, 1, 21, 15, 10, 24, 0, 23, 8, 15]
  | 9 => [16, 27, 7, 22, 1, 11, 14, 2, 23, 0, 14, 7]
  | 10 => [26, 15, 23, 6, 12, 2, 3, 15, 8, 14, 0, 8]
  | 11 => [25, 24, 14, 13, 5, 4, 3, 4, 15, 7, 8, 0]
  | _ => []
private def distFn2 (p q : ℕ) : ℕ := (distRow2 p).getD q 0

private lemma rows_k2 : ∀ p, p < 12 → checkRow 2 distFn2 p = true := by
  intro p hp
  match p with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | _ + 12 => omega

private lemma tgt_k2 : ∀ i, i < 12 → applyMaps (pairs2.map Prod.snd) i = 2 := by
  intro i hi
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | _ + 12 => omega

private lemma wit_k2 : run 2 0 (witness 2) = run 2 2 (witness 2) :=
  wit_eq (k := 2) (m0 := 8) (m2 := 1) (t0 := 2) (t2 := 2) rfl rfl rfl rfl rfl

private lemma holds_k2 : HoldsAt 2 :=
  holds_of_cert 2 pairs2 distFn2 maps_k2 tgt_k2 wit_k2
    rfl rfl rows_k2 rfl

private def c3_0 : List Bool := [false, true, true, true, false, true, false, true]
private def m3_0 : List ℕ := [5, 7, 3, 9, 1, 2, 0, 0, 2, 1, 13, 1, 11, 0, 2]
private def c3_1 : List Bool := [false, true, false, true, false, false, true, false]
private def m3_1 : List ℕ := [1, 3, 0, 5, 2, 13, 4, 4, 6, 2, 12, 2, 14, 4, 6]
private def c3_2 : List Bool := [true, false, true, false, true, false, true, false]
private def m3_2 : List ℕ := [8, 6, 10, 4, 1, 2, 0, 0, 2, 1, 4, 3, 2, 1, 0]
private def c3_3 : List Bool := [false, true, false, true, true, true, false, true]
private def m3_3 : List ℕ := [5, 7, 3, 9, 1, 2, 0, 0, 2, 1, 13, 1, 11, 0, 2]
private def c3_4 : List Bool := [false, true, false, true, false, true, false, true]
private def m3_4 : List ℕ := [7, 9, 5, 2, 3, 0, 1, 1, 0, 3, 11, 3, 2, 1, 0]
private def c3_5 : List Bool := [false, true, false, false, true, false, true, false]
private def m3_5 : List ℕ := [2, 0, 4, 1, 6, 3, 8, 14, 10, 6, 1, 6, 3, 8, 12]
private def c3_6 : List Bool := [true, false, true, false, true, false, false, true]
private def m3_6 : List ℕ := [4, 2, 6, 0, 12, 1, 3, 3, 1, 5, 0, 14, 1, 5, 3]
private def c3_7 : List Bool := [true, false, false, true, false, true, false, true]
private def m3_7 : List ℕ := [3, 5, 1, 7, 0, 9, 2, 2, 13, 0, 7, 0, 9, 2, 11]
private def c3_8 : List Bool := [true, false, true, false, true, false, true]
private def m3_8 : List ℕ := [7, 5, 9, 3, 2, 1, 0, 0, 1, 2, 3, 11, 1, 2, 0]
private def pairs3 : List (List Bool × List ℕ) := [
  (c3_0, m3_0), (c3_1, m3_1), (c3_2, m3_2), (c3_3, m3_3),
  (c3_4, m3_4), (c3_5, m3_5), (c3_6, m3_6), (c3_4, m3_4),
  (c3_5, m3_5), (c3_6, m3_6), (c3_4, m3_4), (c3_1, m3_1),
  (c3_2, m3_2), (c3_7, m3_7), (c3_1, m3_1), (c3_8, m3_8)
]

private lemma cm3_0 : checkMap 3 c3_0 m3_0 = true := rfl
private lemma cm3_1 : checkMap 3 c3_1 m3_1 = true := rfl
private lemma cm3_2 : checkMap 3 c3_2 m3_2 = true := rfl
private lemma cm3_3 : checkMap 3 c3_3 m3_3 = true := rfl
private lemma cm3_4 : checkMap 3 c3_4 m3_4 = true := rfl
private lemma cm3_5 : checkMap 3 c3_5 m3_5 = true := rfl
private lemma cm3_6 : checkMap 3 c3_6 m3_6 = true := rfl
private lemma cm3_7 : checkMap 3 c3_7 m3_7 = true := rfl
private lemma cm3_8 : checkMap 3 c3_8 m3_8 = true := rfl
private lemma maps_k3 : ∀ p ∈ pairs3, checkMap 3 p.1 p.2 = true := by
  intro p hp
  simp only [pairs3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  · exact cm3_0
  · exact cm3_1
  · exact cm3_2
  · exact cm3_3
  · exact cm3_4
  · exact cm3_5
  · exact cm3_6
  · exact cm3_4
  · exact cm3_5
  · exact cm3_6
  · exact cm3_4
  · exact cm3_1
  · exact cm3_2
  · exact cm3_7
  · exact cm3_1
  · exact cm3_8

private def distRow3 : ℕ → List ℕ
  | 0 => [0, 21, 20, 32, 31, 45, 44, 37, 36, 22, 21, 20, 32, 31, 44]
  | 1 => [21, 0, 33, 19, 46, 30, 38, 43, 23, 35, 10, 33, 19, 43, 30]
  | 2 => [20, 33, 0, 47, 18, 39, 29, 24, 42, 11, 34, 9, 42, 18, 29]
  | 3 => [32, 19, 47, 0, 40, 17, 25, 28, 12, 41, 1, 41, 8, 28, 17]
  | 4 => [31, 46, 18, 40, 0, 26, 16, 13, 27, 2, 40, 1, 27, 7, 16]
  | 5 => [45, 30, 39, 17, 26, 0, 14, 15, 3, 26, 19, 26, 2, 15, 6]
  | 6 => [44, 38, 29, 25, 16, 14, 0, 4, 14, 20, 25, 18, 14, 3, 5]
  | 7 => [37, 43, 24, 28, 13, 15, 4, 0, 21, 13, 30, 13, 19, 4, 4]
  | 8 => [36, 23, 42, 12, 27, 3, 14, 21, 0, 31, 12, 29, 3, 20, 5]
  | 9 => [22, 35, 11, 41, 2, 26, 20, 13, 31, 0, 43, 2, 30, 6, 20]
  | 10 => [21, 10, 34, 1, 40, 19, 25, 30, 12, 43, 0, 42, 10, 30, 19]
  | 11 => [20, 33, 9, 41, 1, 26, 18, 13, 29, 2, 42, 0, 29, 9, 18]
  | 12 => [32, 19, 42, 8, 27, 2, 14, 19, 3, 30, 10, 29, 0, 19, 10]
  | 13 => [31, 43, 18, 28, 7, 15, 3, 4, 20, 6, 30, 9, 19, 0, 11]
  | 14 => [44, 30, 29, 17, 16, 6, 5, 4, 5, 20, 19, 18, 10, 11, 0]
  | _ => []
private def distFn3 (p q : ℕ) : ℕ := (distRow3 p).getD q 0

private lemma rows_k3 : ∀ p, p < 15 → checkRow 3 distFn3 p = true := by
  intro p hp
  match p with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | _ + 15 => omega

private lemma tgt_k3 : ∀ i, i < 15 → applyMaps (pairs3.map Prod.snd) i = 2 := by
  intro i hi
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | _ + 15 => omega

private lemma wit_k3 : run 3 0 (witness 3) = run 3 2 (witness 3) :=
  wit_eq (k := 3) (m0 := 10) (m2 := 1) (t0 := 2) (t2 := 2) rfl rfl rfl rfl rfl

private lemma holds_k3 : HoldsAt 3 :=
  holds_of_cert 3 pairs3 distFn3 maps_k3 tgt_k3 wit_k3
    rfl rfl rows_k3 rfl

private def c4_0 : List Bool := [true, false, true, false, true, false, true, false]
private def m4_0 : List ℕ := [8, 6, 10, 4, 12, 2, 1, 0, 0, 1, 2, 3, 4, 14, 2, 3, 0, 1]
private def c4_1 : List Bool := [true, false, true, false, false, true, false, true]
private def m4_1 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 16, 9, 5, 11, 3, 13, 5, 15, 7, 17]
private def c4_2 : List Bool := [false, true, false, true, false, true, false, true]
private def m4_2 : List ℕ := [7, 9, 5, 11, 3, 2, 1, 0, 0, 1, 2, 3, 15, 3, 13, 1, 2, 0]
private def c4_3 : List Bool := [false, false, true, false, true, false, true, false]
private def m4_3 : List ℕ := [6, 4, 8, 2, 10, 0, 12, 1, 1, 3, 0, 16, 2, 10, 0, 14, 1, 3]
private def c4_4 : List Bool := [true, false, false, true, false, true, false, true]
private def m4_4 : List ℕ := [3, 5, 1, 7, 0, 9, 2, 11, 4, 2, 17, 0, 7, 0, 9, 2, 15, 13]
private def c4_5 : List Bool := [false, true, false, true, false, true, false, false]
private def m4_5 : List ℕ := [5, 7, 3, 9, 1, 13, 0, 2, 2, 0, 4, 1, 17, 1, 15, 0, 4, 2]
private def c4_6 : List Bool := [false, true, false, false, true, false, true, false]
private def m4_6 : List ℕ := [2, 0, 4, 1, 6, 3, 8, 5, 10, 17, 12, 6, 1, 6, 3, 8, 14, 16]
private def c4_7 : List Bool := [false, false, false, true, false, true, false, true]
private def m4_7 : List ℕ := [5, 7, 3, 9, 1, 11, 0, 2, 2, 0, 4, 1, 9, 1, 15, 0, 13, 2]
private def c4_8 : List Bool := [false, true, false, true, false, false, true, false]
private def m4_8 : List ℕ := [1, 3, 0, 5, 2, 7, 4, 15, 6, 4, 8, 2, 14, 2, 16, 4, 17, 6]
private def c4_9 : List Bool := [true, false, false, true, false, true, false, false]
private def m4_9 : List ℕ := [1, 3, 0, 5, 2, 7, 4, 9, 6, 13, 16, 2, 5, 2, 7, 4, 17, 15]
private def c4_10 : List Bool := [false, true, false, true]
private def m4_10 : List ℕ := [3, 5, 1, 7, 0, 9, 2, 11, 4, 2, 6, 0, 16, 0, 17, 2, 15, 13]
private def pairs4 : List (List Bool × List ℕ) := [
  (c4_0, m4_0), (c4_1, m4_1), (c4_2, m4_2), (c4_3, m4_3),
  (c4_0, m4_0), (c4_4, m4_4), (c4_2, m4_2), (c4_5, m4_5),
  (c4_6, m4_6), (c4_0, m4_0), (c4_7, m4_7), (c4_8, m4_8),
  (c4_0, m4_0), (c4_1, m4_1), (c4_2, m4_2), (c4_3, m4_3),
  (c4_0, m4_0), (c4_9, m4_9), (c4_2, m4_2), (c4_6, m4_6),
  (c4_0, m4_0), (c4_2, m4_2), (c4_10, m4_10)
]

private lemma cm4_0 : checkMap 4 c4_0 m4_0 = true := rfl
private lemma cm4_1 : checkMap 4 c4_1 m4_1 = true := rfl
private lemma cm4_2 : checkMap 4 c4_2 m4_2 = true := rfl
private lemma cm4_3 : checkMap 4 c4_3 m4_3 = true := rfl
private lemma cm4_4 : checkMap 4 c4_4 m4_4 = true := rfl
private lemma cm4_5 : checkMap 4 c4_5 m4_5 = true := rfl
private lemma cm4_6 : checkMap 4 c4_6 m4_6 = true := rfl
private lemma cm4_7 : checkMap 4 c4_7 m4_7 = true := rfl
private lemma cm4_8 : checkMap 4 c4_8 m4_8 = true := rfl
private lemma cm4_9 : checkMap 4 c4_9 m4_9 = true := rfl
private lemma cm4_10 : checkMap 4 c4_10 m4_10 = true := rfl
private lemma maps_k4 : ∀ p ∈ pairs4, checkMap 4 p.1 p.2 = true := by
  intro p hp
  simp only [pairs4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cm4_0
  · exact cm4_1
  · exact cm4_2
  · exact cm4_3
  · exact cm4_0
  · exact cm4_4
  · exact cm4_2
  · exact cm4_5
  · exact cm4_6
  · exact cm4_0
  · exact cm4_7
  · exact cm4_8
  · exact cm4_0
  · exact cm4_1
  · exact cm4_2
  · exact cm4_3
  · exact cm4_0
  · exact cm4_9
  · exact cm4_2
  · exact cm4_6
  · exact cm4_0
  · exact cm4_2
  · exact cm4_10

private def distRow4 : ℕ → List ℕ
  | 0 => [0, 25, 24, 38, 37, 53, 52, 62, 61, 43, 42, 26, 25, 24, 38, 37, 53, 52]
  | 1 => [25, 0, 39, 23, 54, 36, 63, 51, 44, 60, 27, 41, 12, 39, 23, 54, 36, 51]
  | 2 => [24, 39, 0, 55, 22, 64, 35, 45, 50, 28, 59, 13, 40, 11, 55, 22, 50, 35]
  | 3 => [38, 23, 55, 0, 65, 21, 46, 34, 29, 49, 14, 58, 1, 56, 10, 49, 21, 34]
  | 4 => [37, 54, 22, 65, 0, 47, 20, 30, 33, 15, 48, 2, 57, 1, 48, 9, 33, 20]
  | 5 => [53, 36, 64, 21, 47, 0, 31, 19, 16, 32, 3, 47, 23, 47, 2, 32, 8, 19]
  | 6 => [52, 63, 35, 46, 20, 31, 0, 17, 18, 4, 31, 24, 46, 22, 31, 3, 18, 7]
  | 7 => [62, 51, 45, 34, 30, 19, 17, 0, 5, 17, 25, 30, 36, 30, 23, 17, 4, 6]
  | 8 => [61, 44, 50, 29, 33, 16, 18, 5, 0, 26, 16, 37, 29, 35, 16, 24, 5, 5]
  | 9 => [43, 60, 28, 49, 15, 32, 4, 17, 26, 0, 38, 15, 51, 15, 36, 4, 25, 6]
  | 10 => [42, 27, 59, 14, 48, 3, 31, 25, 16, 38, 0, 52, 14, 50, 3, 37, 7, 25]
  | 11 => [26, 41, 13, 58, 2, 47, 24, 30, 37, 15, 52, 0, 57, 2, 51, 8, 37, 24]
  | 12 => [25, 12, 40, 1, 57, 23, 46, 36, 29, 51, 14, 57, 0, 56, 12, 51, 23, 36]
  | 13 => [24, 39, 11, 56, 1, 47, 22, 30, 35, 15, 50, 2, 56, 0, 50, 11, 35, 22]
  | 14 => [38, 23, 55, 10, 48, 2, 31, 23, 16, 36, 3, 51, 12, 50, 0, 36, 12, 23]
  | 15 => [37, 54, 22, 49, 9, 32, 3, 17, 24, 4, 37, 8, 51, 11, 36, 0, 24, 13]
  | 16 => [53, 36, 50, 21, 33, 8, 18, 4, 5, 25, 7, 37, 23, 35, 12, 24, 0, 14]
  | 17 => [52, 51, 35, 34, 20, 19, 7, 6, 5, 6, 25, 24, 36, 22, 23, 13, 14, 0]
  | _ => []
private def distFn4 (p q : ℕ) : ℕ := (distRow4 p).getD q 0

private lemma rows_k4 : ∀ p, p < 18 → checkRow 4 distFn4 p = true := by
  intro p hp
  match p with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | 15 => rfl
  | 16 => rfl
  | 17 => rfl
  | _ + 18 => omega

private lemma tgt_k4 : ∀ i, i < 18 → applyMaps (pairs4.map Prod.snd) i = 2 := by
  intro i hi
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | 15 => rfl
  | 16 => rfl
  | 17 => rfl
  | _ + 18 => omega

private lemma wit_k4 : run 4 0 (witness 4) = run 4 2 (witness 4) :=
  wit_eq (k := 4) (m0 := 12) (m2 := 1) (t0 := 2) (t2 := 2) rfl rfl rfl rfl rfl

private lemma holds_k4 : HoldsAt 4 :=
  holds_of_cert 4 pairs4 distFn4 maps_k4 tgt_k4 wit_k4
    rfl rfl rows_k4 rfl

private def c5_0 : List Bool := [false, true, true, false, false, true, false, true]
private def m5_0 : List ℕ := [3, 5, 1, 7, 0, 9, 2, 11, 4, 13, 6, 2, 8, 0, 7, 0, 20, 2, 19, 15, 17]
private def c5_1 : List Bool := [false, true, false, true, false, true, false, true]
private def m5_1 : List ℕ := [7, 9, 5, 11, 3, 13, 1, 2, 0, 0, 2, 1, 4, 3, 19, 3, 17, 1, 15, 0, 2]
private def c5_2 : List Bool := [false, false, true, false, true, false, true, false]
private def m5_2 : List ℕ := [6, 4, 8, 2, 10, 0, 12, 1, 14, 3, 1, 5, 0, 20, 2, 10, 0, 18, 1, 16, 3]
private def c5_3 : List Bool := [true, false, true, false, true, false, true, false]
private def m5_3 : List ℕ := [8, 6, 10, 4, 12, 2, 14, 0, 1, 1, 0, 3, 2, 5, 4, 18, 2, 16, 0, 3, 1]
private def c5_4 : List Bool := [false, true, false, false, true, false, true, false]
private def m5_4 : List ℕ := [2, 0, 4, 1, 6, 3, 8, 5, 10, 7, 12, 19, 14, 6, 1, 6, 3, 8, 16, 20, 18]
private def c5_5 : List Bool := [true, false, true, false, false, true, false, true]
private def m5_5 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 11, 5, 13, 3, 15, 5, 17, 7, 19, 20]
private def c5_6 : List Bool := [true, false, false, true, false, true, false, true]
private def m5_6 : List ℕ := [3, 5, 1, 7, 0, 9, 2, 11, 4, 13, 6, 2, 20, 0, 7, 0, 9, 2, 19, 15, 17]
private def c5_7 : List Bool := [false, true, true, false, true, false, true, false]
private def m5_7 : List ℕ := [4, 2, 6, 0, 8, 1, 10, 3, 12, 5, 14, 7, 1, 8, 0, 8, 1, 20, 3, 18, 16]
private def c5_8 : List Bool := [true]
private def m5_8 : List ℕ :=
  [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 2, 16, 15, 18, 17, 20, 19]
private def pairs5 : List (List Bool × List ℕ) := [
  (c5_0, m5_0), (c5_1, m5_1), (c5_2, m5_2), (c5_3, m5_3),
  (c5_1, m5_1), (c5_1, m5_1), (c5_4, m5_4), (c5_3, m5_3),
  (c5_3, m5_3), (c5_5, m5_5), (c5_1, m5_1), (c5_4, m5_4),
  (c5_3, m5_3), (c5_5, m5_5), (c5_1, m5_1), (c5_4, m5_4),
  (c5_3, m5_3), (c5_3, m5_3), (c5_6, m5_6), (c5_1, m5_1),
  (c5_7, m5_7), (c5_3, m5_3), (c5_1, m5_1), (c5_1, m5_1),
  (c5_4, m5_4), (c5_3, m5_3), (c5_5, m5_5), (c5_1, m5_1),
  (c5_4, m5_4), (c5_3, m5_3), (c5_8, m5_8)
]

private lemma cm5_0 : checkMap 5 c5_0 m5_0 = true := rfl
private lemma cm5_1 : checkMap 5 c5_1 m5_1 = true := rfl
private lemma cm5_2 : checkMap 5 c5_2 m5_2 = true := rfl
private lemma cm5_3 : checkMap 5 c5_3 m5_3 = true := rfl
private lemma cm5_4 : checkMap 5 c5_4 m5_4 = true := rfl
private lemma cm5_5 : checkMap 5 c5_5 m5_5 = true := rfl
private lemma cm5_6 : checkMap 5 c5_6 m5_6 = true := rfl
private lemma cm5_7 : checkMap 5 c5_7 m5_7 = true := rfl
private lemma cm5_8 : checkMap 5 c5_8 m5_8 = true := rfl
private lemma maps_k5 : ∀ p ∈ pairs5, checkMap 5 p.1 p.2 = true := by
  intro p hp
  simp only [pairs5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cm5_0
  · exact cm5_1
  · exact cm5_2
  · exact cm5_3
  · exact cm5_1
  · exact cm5_1
  · exact cm5_4
  · exact cm5_3
  · exact cm5_3
  · exact cm5_5
  · exact cm5_1
  · exact cm5_4
  · exact cm5_3
  · exact cm5_5
  · exact cm5_1
  · exact cm5_4
  · exact cm5_3
  · exact cm5_3
  · exact cm5_6
  · exact cm5_1
  · exact cm5_7
  · exact cm5_3
  · exact cm5_1
  · exact cm5_1
  · exact cm5_4
  · exact cm5_3
  · exact cm5_5
  · exact cm5_1
  · exact cm5_4
  · exact cm5_3
  · exact cm5_8

private def distRow5 : ℕ → List ℕ
  | 0 => [0, 29, 28, 44, 43, 61, 60, 80, 79, 70, 69, 49, 48, 30, 29, 28, 44, 43, 61, 60, 79]
  | 1 => [29, 0, 45, 27, 62, 42, 81, 59, 71, 78, 50, 68, 31, 47, 14, 45, 27, 62, 42, 78, 59]
  | 2 => [28, 45, 0, 63, 26, 82, 41, 72, 58, 51, 77, 32, 67, 15, 46, 13, 63, 26, 77, 41, 58]
  | 3 => [44, 27, 63, 0, 83, 25, 73, 40, 52, 57, 33, 76, 16, 66, 1, 64, 12, 76, 25, 57, 40]
  | 4 => [43, 62, 26, 83, 0, 74, 24, 53, 39, 34, 56, 17, 75, 2, 65, 1, 75, 11, 56, 24, 39]
  | 5 => [61, 42, 82, 25, 74, 0, 54, 23, 35, 38, 18, 55, 3, 74, 27, 74, 2, 55, 10, 38, 23]
  | 6 => [60, 81, 41, 73, 24, 54, 0, 36, 22, 19, 37, 4, 54, 28, 73, 26, 54, 3, 37, 9, 22]
  | 7 => [80, 59, 72, 40, 53, 23, 36, 0, 20, 21, 5, 36, 29, 53, 42, 53, 27, 36, 4, 21, 8]
  | 8 => [79, 71, 58, 52, 39, 35, 22, 20, 0, 6, 20, 30, 35, 43, 52, 41, 35, 28, 20, 5, 7]
  | 9 => [70, 78, 51, 57, 34, 38, 19, 21, 6, 0, 31, 19, 44, 34, 59, 34, 42, 19, 29, 6, 6]
  | 10 => [69, 50, 77, 33, 56, 18, 37, 5, 20, 31, 0, 45, 18, 60, 33, 58, 18, 43, 5, 30, 7]
  | 11 => [49, 68, 32, 76, 17, 55, 4, 36, 30, 19, 45, 0, 61, 17, 78, 17, 59, 4, 44, 8, 30]
  | 12 => [48, 31, 67, 16, 75, 3, 54, 29, 35, 44, 18, 61, 0, 79, 16, 77, 3, 60, 9, 44, 29]
  | 13 => [30, 47, 15, 66, 2, 74, 28, 53, 43, 34, 60, 17, 79, 0, 65, 2, 78, 10, 60, 28, 43]
  | 14 => [29, 14, 46, 1, 65, 27, 73, 42, 52, 59, 33, 78, 16, 65, 0, 64, 14, 78, 27, 59, 42]
  | 15 => [28, 45, 13, 64, 1, 74, 26, 53, 41, 34, 58, 17, 77, 2, 64, 0, 77, 13, 58, 26, 41]
  | 16 => [44, 27, 63, 12, 75, 2, 54, 27, 35, 42, 18, 59, 3, 78, 14, 77, 0, 59, 14, 42, 27]
  | 17 => [43, 62, 26, 76, 11, 55, 3, 36, 28, 19, 43, 4, 60, 10, 78, 13, 59, 0, 43, 15, 28]
  | 18 => [61, 42, 77, 25, 56, 10, 37, 4, 20, 29, 5, 44, 9, 60, 27, 58, 14, 43, 0, 29, 16]
  | 19 => [60, 78, 41, 57, 24, 38, 9, 21, 5, 6, 30, 8, 44, 28, 59, 26, 42, 15, 29, 0, 17]
  | 20 => [79, 59, 58, 40, 39, 23, 22, 8, 7, 6, 7, 30, 29, 43, 42, 41, 27, 28, 16, 17, 0]
  | _ => []
private def distFn5 (p q : ℕ) : ℕ := (distRow5 p).getD q 0

private lemma rows_k5 : ∀ p, p < 21 → checkRow 5 distFn5 p = true := by
  intro p hp
  match p with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | 15 => rfl
  | 16 => rfl
  | 17 => rfl
  | 18 => rfl
  | 19 => rfl
  | 20 => rfl
  | _ + 21 => omega

private lemma tgt_k5 : ∀ i, i < 21 → applyMaps (pairs5.map Prod.snd) i = 2 := by
  intro i hi
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | 15 => rfl
  | 16 => rfl
  | 17 => rfl
  | 18 => rfl
  | 19 => rfl
  | 20 => rfl
  | _ + 21 => omega

private lemma wit_k5 : run 5 0 (witness 5) = run 5 2 (witness 5) :=
  wit_eq (k := 5) (m0 := 14) (m2 := 1) (t0 := 2) (t2 := 2) rfl rfl rfl rfl rfl

private lemma holds_k5 : HoldsAt 5 :=
  holds_of_cert 5 pairs5 distFn5 maps_k5 tgt_k5 wit_k5
    rfl rfl rows_k5 rfl

theorem BR.solution : SmallK := by
  intro k hk1 hk5
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact holds_k1
  · exact holds_k2
  · exact holds_k3
  · exact holds_k4
  · exact holds_k5

