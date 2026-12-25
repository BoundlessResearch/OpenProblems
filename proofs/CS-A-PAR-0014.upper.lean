import Boundless.Problems.Curated.SortingNetworkSizeSeventeen

namespace CSAPar0014Upper

open Boundless.Problems.Curated.SortingNetworkSizeSeventeen

private structure B17 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool
  b14 : Bool
  b15 : Bool
  b16 : Bool

private def B17.get (v : B17) (k : Fin 17) : Bool :=
  match k.1 with
  | 0 => v.b0
  | 1 => v.b1
  | 2 => v.b2
  | 3 => v.b3
  | 4 => v.b4
  | 5 => v.b5
  | 6 => v.b6
  | 7 => v.b7
  | 8 => v.b8
  | 9 => v.b9
  | 10 => v.b10
  | 11 => v.b11
  | 12 => v.b12
  | 13 => v.b13
  | 14 => v.b14
  | 15 => v.b15
  | _ => v.b16

private def B17.ofFn (f : Fin 17 → Bool) : B17 :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8,
   f 9, f 10, f 11, f 12, f 13, f 14, f 15, f 16⟩

private theorem B17.get_ofFn (f : Fin 17 → Bool) (k : Fin 17) :
    (B17.ofFn f).get k = f k := by
  rcases k with ⟨n, hn⟩
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => rfl
  | _ + 17 => omega

private def B17.set (v : B17) (k : Fin 17) (x : Bool) : B17 :=
  match k.1 with
  | 0 => { v with b0 := x }
  | 1 => { v with b1 := x }
  | 2 => { v with b2 := x }
  | 3 => { v with b3 := x }
  | 4 => { v with b4 := x }
  | 5 => { v with b5 := x }
  | 6 => { v with b6 := x }
  | 7 => { v with b7 := x }
  | 8 => { v with b8 := x }
  | 9 => { v with b9 := x }
  | 10 => { v with b10 := x }
  | 11 => { v with b11 := x }
  | 12 => { v with b12 := x }
  | 13 => { v with b13 := x }
  | 14 => { v with b14 := x }
  | 15 => { v with b15 := x }
  | _ => { v with b16 := x }

private theorem B17.get_set (v : B17) (k j : Fin 17) (x : Bool) :
    (v.set k x).get j = if j = k then x else v.get j := by
  rcases k with ⟨kn, hkn⟩
  rcases j with ⟨jn, hjn⟩
  by_cases hjk : jn = kn
  · subst hjk
    simp only [↓reduceIte]
    match jn with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => rfl
    | _ + 17 => omega
  · have hne : (⟨jn, hjn⟩ : Fin 17) ≠ ⟨kn, hkn⟩ := fun h => hjk (congrArg Fin.val h)
    simp only [hne, ↓reduceIte]
    match kn, jn with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 | 8, 8 | 9, 9
    | 10, 10 | 11, 11 | 12, 12 | 13, 13 | 14, 14 | 15, 15 | 16, 16 => exact absurd rfl hjk
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8 | 0, 9 | 0, 10
    | 0, 11 | 0, 12 | 0, 13 | 0, 14 | 0, 15 | 0, 16 => rfl
    | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8 | 1, 9 | 1, 10
    | 1, 11 | 1, 12 | 1, 13 | 1, 14 | 1, 15 | 1, 16 => rfl
    | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 8 | 2, 9 | 2, 10
    | 2, 11 | 2, 12 | 2, 13 | 2, 14 | 2, 15 | 2, 16 => rfl
    | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7 | 3, 8 | 3, 9 | 3, 10
    | 3, 11 | 3, 12 | 3, 13 | 3, 14 | 3, 15 | 3, 16 => rfl
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8 | 4, 9 | 4, 10
    | 4, 11 | 4, 12 | 4, 13 | 4, 14 | 4, 15 | 4, 16 => rfl
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7 | 5, 8 | 5, 9 | 5, 10
    | 5, 11 | 5, 12 | 5, 13 | 5, 14 | 5, 15 | 5, 16 => rfl
    | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7 | 6, 8 | 6, 9 | 6, 10
    | 6, 11 | 6, 12 | 6, 13 | 6, 14 | 6, 15 | 6, 16 => rfl
    | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 8 | 7, 9 | 7, 10
    | 7, 11 | 7, 12 | 7, 13 | 7, 14 | 7, 15 | 7, 16 => rfl
    | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 9 | 8, 10
    | 8, 11 | 8, 12 | 8, 13 | 8, 14 | 8, 15 | 8, 16 => rfl
    | 9, 0 | 9, 1 | 9, 2 | 9, 3 | 9, 4 | 9, 5 | 9, 6 | 9, 7 | 9, 8 | 9, 10
    | 9, 11 | 9, 12 | 9, 13 | 9, 14 | 9, 15 | 9, 16 => rfl
    | 10, 0 | 10, 1 | 10, 2 | 10, 3 | 10, 4 | 10, 5 | 10, 6 | 10, 7 | 10, 8 | 10, 9
    | 10, 11 | 10, 12 | 10, 13 | 10, 14 | 10, 15 | 10, 16 => rfl
    | 11, 0 | 11, 1 | 11, 2 | 11, 3 | 11, 4 | 11, 5 | 11, 6 | 11, 7 | 11, 8 | 11, 9
    | 11, 10 | 11, 12 | 11, 13 | 11, 14 | 11, 15 | 11, 16 => rfl
    | 12, 0 | 12, 1 | 12, 2 | 12, 3 | 12, 4 | 12, 5 | 12, 6 | 12, 7 | 12, 8 | 12, 9
    | 12, 10 | 12, 11 | 12, 13 | 12, 14 | 12, 15 | 12, 16 => rfl
    | 13, 0 | 13, 1 | 13, 2 | 13, 3 | 13, 4 | 13, 5 | 13, 6 | 13, 7 | 13, 8 | 13, 9
    | 13, 10 | 13, 11 | 13, 12 | 13, 14 | 13, 15 | 13, 16 => rfl
    | 14, 0 | 14, 1 | 14, 2 | 14, 3 | 14, 4 | 14, 5 | 14, 6 | 14, 7 | 14, 8 | 14, 9
    | 14, 10 | 14, 11 | 14, 12 | 14, 13 | 14, 15 | 14, 16 => rfl
    | 15, 0 | 15, 1 | 15, 2 | 15, 3 | 15, 4 | 15, 5 | 15, 6 | 15, 7 | 15, 8 | 15, 9
    | 15, 10 | 15, 11 | 15, 12 | 15, 13 | 15, 14 | 15, 16 => rfl
    | 16, 0 | 16, 1 | 16, 2 | 16, 3 | 16, 4 | 16, 5 | 16, 6 | 16, 7 | 16, 8 | 16, 9
    | 16, 10 | 16, 11 | 16, 12 | 16, 13 | 16, 14 | 16, 15 => rfl
    | _ + 17, _ => omega
    | _, _ + 17 => omega

private def ce (c : Fin 17 × Fin 17) (v : B17) : B17 :=
  let a := v.get c.1
  let b := v.get c.2
  (v.set c.1 (a && b)).set c.2 (a || b)

private def runB (L : List (Fin 17 × Fin 17)) (v : B17) : B17 :=
  L.foldl (fun w c => ce c w) v

private theorem runB_append (L1 L2 : List (Fin 17 × Fin 17)) (v : B17) :
    runB (L1 ++ L2) v = runB L2 (runB L1 v) :=
  List.foldl_append

private def thresh (t : ℕ) (v : Fin 17 → ℕ) : Fin 17 → Bool :=
  fun k => decide (t ≤ v k)

private theorem ce_thresh (c : Fin 17 × Fin 17) (hc : c.1 < c.2) (t : ℕ)
    (v : Fin 17 → ℕ) (w : B17) (hw : ∀ k, w.get k = thresh t v k) :
    ∀ k, (ce c w).get k = thresh t (applyComparator c v) k := by
  intro k
  have hne : c.1 ≠ c.2 := ne_of_lt hc
  rw [ce, B17.get_set, B17.get_set, hw, hw, hw]
  dsimp only [applyComparator, thresh]
  by_cases h2 : k = c.2
  · subst h2
    simp only [↓reduceIte, hne.symm]
    cases hA : decide (t ≤ v c.1) <;> cases hB : decide (t ≤ v c.2) <;>
      simp_all [le_max_iff]
  · simp only [h2, ↓reduceIte]
    by_cases h1 : k = c.1
    · subst h1
      simp only [↓reduceIte]
      cases hA : decide (t ≤ v c.1) <;> cases hB : decide (t ≤ v c.2) <;>
        simp_all [le_min_iff]
    · simp only [h1, ↓reduceIte]

private theorem runB_thresh (L : List (Fin 17 × Fin 17)) (hL : ∀ c ∈ L, c.1 < c.2)
    (t : ℕ) (v : Fin 17 → ℕ) :
    ∀ k, (runB L (B17.ofFn (thresh t v))).get k = thresh t (applyNetwork L v) k := by
  have aux : ∀ (M : List (Fin 17 × Fin 17)), (∀ c ∈ M, c.1 < c.2) →
      ∀ (v0 : Fin 17 → ℕ) (w0 : B17), (∀ k, w0.get k = thresh t v0 k) →
      ∀ k, (runB M w0).get k = thresh t (applyNetwork M v0) k := by
    intro M
    induction M with
    | nil => intro _ v0 w0 hw k; exact hw k
    | cons c cs ih =>
      intro hM v0 w0 hw k
      exact ih (fun x hx => hM x (List.mem_cons_of_mem c hx))
        (applyComparator c v0) (ce c w0)
        (ce_thresh c (hM c (List.mem_cons_self ..)) t v0 w0 hw) k
  exact aux L hL v (B17.ofFn (thresh t v)) (B17.get_ofFn (thresh t v))

private def isSorted (v : B17) : Bool :=
  (!v.b0 || v.b1) && (!v.b1 || v.b2) && (!v.b2 || v.b3) && (!v.b3 || v.b4) &&
  (!v.b4 || v.b5) && (!v.b5 || v.b6) && (!v.b6 || v.b7) && (!v.b7 || v.b8) &&
  (!v.b8 || v.b9) && (!v.b9 || v.b10) && (!v.b10 || v.b11) && (!v.b11 || v.b12) &&
  (!v.b12 || v.b13) && (!v.b13 || v.b14) && (!v.b14 || v.b15) && (!v.b15 || v.b16)

private theorem bool_le_of_imp {a b : Bool} (h : (!a || b) = true) : a ≤ b := by
  cases a <;> cases b <;> simp_all

private theorem adj_le_of_isSorted (v : B17) (h : isSorted v = true) :
    ∀ k : Fin 16, v.get k.castSucc ≤ v.get k.succ := by
  simp only [isSorted, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩,
    h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  intro ⟨k, hk⟩
  match k with
  | 0 => exact bool_le_of_imp h0
  | 1 => exact bool_le_of_imp h1
  | 2 => exact bool_le_of_imp h2
  | 3 => exact bool_le_of_imp h3
  | 4 => exact bool_le_of_imp h4
  | 5 => exact bool_le_of_imp h5
  | 6 => exact bool_le_of_imp h6
  | 7 => exact bool_le_of_imp h7
  | 8 => exact bool_le_of_imp h8
  | 9 => exact bool_le_of_imp h9
  | 10 => exact bool_le_of_imp h10
  | 11 => exact bool_le_of_imp h11
  | 12 => exact bool_le_of_imp h12
  | 13 => exact bool_le_of_imp h13
  | 14 => exact bool_le_of_imp h14
  | 15 => exact bool_le_of_imp h15
  | _ + 16 => omega

private theorem monotone_of_isSorted (v : B17) (h : isSorted v = true) :
    Monotone v.get := by
  have hadj := adj_le_of_isSorted v h
  intro i j hij
  have aux : ∀ d : ℕ, ∀ a b : Fin 17, a.1 + d = b.1 → v.get a ≤ v.get b := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have : a = b := Fin.ext (by omega)
      subst this
      exact le_rfl
    | succ d ih =>
      intro a b hab
      have ha : a.1 < 16 := by omega
      let a1 : Fin 16 := ⟨a.1, ha⟩
      have h1 : v.get a ≤ v.get a1.succ := hadj a1
      have h2 : v.get a1.succ ≤ v.get b := ih a1.succ b (by simp [a1]; omega)
      exact le_trans h1 h2
  exact aux (j.1 - i.1) i j (Nat.add_sub_of_le hij)

private inductive BT where
  | emp : BT
  | lf : BT
  | nd : BT → BT → BT

private def BT.step (t : BT) (b : Bool) : BT :=
  match t with
  | .nd tl tr => if b then tr else tl
  | _ => .emp

private def BT.isLeaf : BT → Bool
  | .lf => true
  | _ => false

private def BT.mem2 (t : BT) (b0 b1 : Bool) : Bool :=
  ((t.step b0).step b1).isLeaf

private def BT.mem4 (t : BT) (b0 b1 b2 b3 : Bool) : Bool :=
  ((((t.step b0).step b1).step b2).step b3).isLeaf

private def BT.mem11 (t : BT) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Bool :=
  let t := (((((t.step b0).step b1).step b2).step b3).step b4).step b5
  (((((t.step b6).step b7).step b8).step b9).step b10).isLeaf

private def BT.mem17 (t : BT) (v : B17) : Bool :=
  let t := (((((t.step v.b0).step v.b1).step v.b2).step v.b3).step v.b4).step v.b5
  let t := (((((t.step v.b6).step v.b7).step v.b8).step v.b9).step v.b10).step v.b11
  (((((t.step v.b12).step v.b13).step v.b14).step v.b15).step v.b16).isLeaf

private def BT.all1 (t : BT) (f : Bool → Bool) : Bool :=
  match t with
  | .nd tl tr => (if tl.isLeaf then f false else true) && (if tr.isLeaf then f true else true)
  | _ => true

private theorem BT.all1_spec (t : BT) (f : Bool → Bool) (h : t.all1 f = true)
    (b : Bool) (hm : (t.step b).isLeaf = true) : f b = true := by
  cases t with
  | emp => cases hm
  | lf => cases hm
  | nd tl tr =>
    simp only [BT.all1, Bool.and_eq_true] at h
    cases b
    · simp only [BT.step, Bool.false_eq_true, ↓reduceIte] at hm
      simpa [hm] using h.1
    · simp only [BT.step, ↓reduceIte] at hm
      simpa [hm] using h.2

private def BT.all2 (t : BT) (f : Bool → Bool → Bool) : Bool :=
  match t with
  | .nd tl tr => tl.all1 (f false) && tr.all1 (f true)
  | _ => true

private theorem BT.all2_spec (t : BT) (f : Bool → Bool → Bool) (h : t.all2 f = true)
    (b0 b1 : Bool) (hm : t.mem2 b0 b1 = true) : f b0 b1 = true := by
  cases t with
  | emp => cases hm
  | lf => cases hm
  | nd tl tr =>
    simp only [BT.all2, Bool.and_eq_true] at h
    cases b0
    · exact BT.all1_spec tl (f false) h.1 b1 hm
    · exact BT.all1_spec tr (f true) h.2 b1 hm

private def BT.all3 (t : BT) (f : Bool → Bool → Bool → Bool) : Bool :=
  match t with
  | .nd tl tr => tl.all2 (f false) && tr.all2 (f true)
  | _ => true

private theorem BT.all3_spec (t : BT) (f : Bool → Bool → Bool → Bool) (h : t.all3 f = true)
    (b0 b1 b2 : Bool) (hm : (t.step b0).mem2 b1 b2 = true) : f b0 b1 b2 = true := by
  cases t with
  | emp => cases hm
  | lf => cases hm
  | nd tl tr =>
    simp only [BT.all3, Bool.and_eq_true] at h
    cases b0
    · exact BT.all2_spec tl (f false) h.1 b1 b2 hm
    · exact BT.all2_spec tr (f true) h.2 b1 b2 hm

private def BT.all4 (t : BT) (f : Bool → Bool → Bool → Bool → Bool) : Bool :=
  match t with
  | .nd tl tr => tl.all3 (f false) && tr.all3 (f true)
  | _ => true

private theorem BT.all4_spec (t : BT) (f : Bool → Bool → Bool → Bool → Bool)
    (h : t.all4 f = true) (b0 b1 b2 b3 : Bool) (hm : t.mem4 b0 b1 b2 b3 = true) :
    f b0 b1 b2 b3 = true := by
  cases t with
  | emp => cases hm
  | lf => cases hm
  | nd tl tr =>
    simp only [BT.all4, Bool.and_eq_true] at h
    cases b0
    · exact BT.all3_spec tl (f false) h.1 b1 b2 b3 hm
    · exact BT.all3_spec tr (f true) h.2 b1 b2 b3 hm

private def BT.allD : (d : ℕ) → BT → (List Bool → Bool) → List Bool → Bool
  | 0, .lf, f, acc => f acc
  | 0, _, _, _ => true
  | d + 1, .nd tl tr, f, acc =>
    BT.allD d tl f (false :: acc) && BT.allD d tr f (true :: acc)
  | _ + 1, _, _, _ => true

private def BT.memL : BT → List Bool → Bool
  | .lf, [] => true
  | .nd tl tr, b :: bs => if b then tr.memL bs else tl.memL bs
  | _, _ => false

private theorem BT.allD_spec :
    ∀ (d : ℕ) (t : BT) (f : List Bool → Bool) (acc : List Bool),
      BT.allD d t f acc = true →
      ∀ bs : List Bool, bs.length = d → t.memL bs = true → f (bs.reverse ++ acc) = true
  | 0, .lf, f, acc, h, [], _, _ => h
  | 0, .emp, _, _, _, _, _, hm => by cases hm
  | 0, .nd _ _, _, _, _, [], _, hm => by simp [BT.memL] at hm
  | d + 1, .emp, _, _, _, _, _, hm => by cases hm
  | d + 1, .lf, _, _, _, _ :: _, _, hm => by simp [BT.memL] at hm
  | d + 1, .nd tl tr, f, acc, h, b :: bs, hl, hm => by
    simp only [BT.allD, Bool.and_eq_true] at h
    have hl' : bs.length = d := Nat.succ.inj hl
    cases b
    · simp only [BT.memL, Bool.false_eq_true, ↓reduceIte] at hm
      have ih := BT.allD_spec d tl f (false :: acc) h.1 bs hl' hm
      simpa [List.reverse_cons, List.append_assoc] using ih
    · simp only [BT.memL, ↓reduceIte] at hm
      have ih := BT.allD_spec d tr f (true :: acc) h.2 bs hl' hm
      simpa [List.reverse_cons, List.append_assoc] using ih

private def l12A : List (Fin 17 × Fin 17) :=
  [(0,11),(1,15),(3,5),(4,6),(13,14),(0,6),(1,13),(4,14),(5,15),(7,11)]

private def l12B : List (Fin 17 × Fin 17) :=
  [(2,10),(8,12),(2,8)]

private def l12C : List (Fin 17 × Fin 17) :=
  [(9,16)]

private def l34 : List (Fin 17 × Fin 17) :=
  [(0,8),(3,7),(4,9),(6,16),(10,11),(12,14),
   (0,2),(1,4),(5,6),(7,13),(8,9),(10,12),(11,14),(15,16)]

private def l56 : List (Fin 17 × Fin 17) :=
  [(0,3),(2,5),(6,11),(7,10),(9,13),(12,15),(14,16),
   (0,1),(3,4),(5,10),(6,9),(7,8),(11,15),(13,14)]

private def l712 : List (Fin 17 × Fin 17) :=
  [(1,2),(3,7),(4,8),(6,12),(11,13),(14,15),
   (1,3),(2,7),(4,5),(9,11),(10,12),(13,14),
   (2,3),(4,6),(5,7),(8,10),
   (3,4),(6,8),(7,9),(10,12),
   (5,6),(7,8),(9,10),(11,12),
   (4,5),(6,7),(8,9),(10,11),(12,13)]

private def net17 : List (Fin 17 × Fin 17) :=
  l12A ++ l12B ++ l12C ++ l34 ++ l56 ++ l712

private theorem net17_length : net17.length ≤ 71 := by decide

private theorem net17_valid : ∀ c ∈ net17, c.1 < c.2 := by decide

private def step34 (v : B17) : B17 :=
  let b0 := v.b0; let b1 := v.b1; let b2 := v.b2; let b3 := v.b3
  let b4 := v.b4; let b5 := v.b5; let b6 := v.b6; let b7 := v.b7
  let b8 := v.b8; let b9 := v.b9; let b10 := v.b10; let b11 := v.b11
  let b12 := v.b12; let b13 := v.b13; let b14 := v.b14; let b15 := v.b15
  let b16 := v.b16
  let (b0, b8) := (b0 && b8, b0 || b8)
  let (b3, b7) := (b3 && b7, b3 || b7)
  let (b4, b9) := (b4 && b9, b4 || b9)
  let (b6, b16) := (b6 && b16, b6 || b16)
  let (b10, b11) := (b10 && b11, b10 || b11)
  let (b12, b14) := (b12 && b14, b12 || b14)
  let (b0, b2) := (b0 && b2, b0 || b2)
  let (b1, b4) := (b1 && b4, b1 || b4)
  let (b5, b6) := (b5 && b6, b5 || b6)
  let (b7, b13) := (b7 && b13, b7 || b13)
  let (b8, b9) := (b8 && b9, b8 || b9)
  let (b10, b12) := (b10 && b12, b10 || b12)
  let (b11, b14) := (b11 && b14, b11 || b14)
  let (b15, b16) := (b15 && b16, b15 || b16)
  ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩

private theorem runB_l34_eq (v : B17) : runB l34 v = step34 v := by cases v; rfl

private def step56 (v : B17) : B17 :=
  let b0 := v.b0; let b1 := v.b1; let b2 := v.b2; let b3 := v.b3
  let b4 := v.b4; let b5 := v.b5; let b6 := v.b6; let b7 := v.b7
  let b8 := v.b8; let b9 := v.b9; let b10 := v.b10; let b11 := v.b11
  let b12 := v.b12; let b13 := v.b13; let b14 := v.b14; let b15 := v.b15
  let b16 := v.b16
  let (b0, b3) := (b0 && b3, b0 || b3)
  let (b2, b5) := (b2 && b5, b2 || b5)
  let (b6, b11) := (b6 && b11, b6 || b11)
  let (b7, b10) := (b7 && b10, b7 || b10)
  let (b9, b13) := (b9 && b13, b9 || b13)
  let (b12, b15) := (b12 && b15, b12 || b15)
  let (b14, b16) := (b14 && b16, b14 || b16)
  let (b0, b1) := (b0 && b1, b0 || b1)
  let (b3, b4) := (b3 && b4, b3 || b4)
  let (b5, b10) := (b5 && b10, b5 || b10)
  let (b6, b9) := (b6 && b9, b6 || b9)
  let (b7, b8) := (b7 && b8, b7 || b8)
  let (b11, b15) := (b11 && b15, b11 || b15)
  let (b13, b14) := (b13 && b14, b13 || b14)
  ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩

private theorem runB_l56_eq (v : B17) : runB l56 v = step56 v := by cases v; rfl

private def step712 (v : B17) : B17 :=
  let b0 := v.b0; let b1 := v.b1; let b2 := v.b2; let b3 := v.b3
  let b4 := v.b4; let b5 := v.b5; let b6 := v.b6; let b7 := v.b7
  let b8 := v.b8; let b9 := v.b9; let b10 := v.b10; let b11 := v.b11
  let b12 := v.b12; let b13 := v.b13; let b14 := v.b14; let b15 := v.b15
  let b16 := v.b16
  let (b1, b2) := (b1 && b2, b1 || b2)
  let (b3, b7) := (b3 && b7, b3 || b7)
  let (b4, b8) := (b4 && b8, b4 || b8)
  let (b6, b12) := (b6 && b12, b6 || b12)
  let (b11, b13) := (b11 && b13, b11 || b13)
  let (b14, b15) := (b14 && b15, b14 || b15)
  let (b1, b3) := (b1 && b3, b1 || b3)
  let (b2, b7) := (b2 && b7, b2 || b7)
  let (b4, b5) := (b4 && b5, b4 || b5)
  let (b9, b11) := (b9 && b11, b9 || b11)
  let (b10, b12) := (b10 && b12, b10 || b12)
  let (b13, b14) := (b13 && b14, b13 || b14)
  let (b2, b3) := (b2 && b3, b2 || b3)
  let (b4, b6) := (b4 && b6, b4 || b6)
  let (b5, b7) := (b5 && b7, b5 || b7)
  let (b8, b10) := (b8 && b10, b8 || b10)
  let (b3, b4) := (b3 && b4, b3 || b4)
  let (b6, b8) := (b6 && b8, b6 || b8)
  let (b7, b9) := (b7 && b9, b7 || b9)
  let (b10, b12) := (b10 && b12, b10 || b12)
  let (b5, b6) := (b5 && b6, b5 || b6)
  let (b7, b8) := (b7 && b8, b7 || b8)
  let (b9, b10) := (b9 && b10, b9 || b10)
  let (b11, b12) := (b11 && b12, b11 || b12)
  let (b4, b5) := (b4 && b5, b4 || b5)
  let (b6, b7) := (b6 && b7, b6 || b7)
  let (b8, b9) := (b8 && b9, b8 || b9)
  let (b10, b11) := (b10 && b11, b10 || b11)
  let (b12, b13) := (b12 && b13, b12 || b13)
  ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩

private theorem runB_l712_eq (v : B17) : runB l712 v = step712 v := by cases v; rfl

private def ofRev17 : List Bool → B17
  | [b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0] =>
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false,
          false, false, false, false, false, false, false, false⟩

private def toL17 (v : B17) : List Bool :=
  [v.b0, v.b1, v.b2, v.b3, v.b4, v.b5, v.b6, v.b7, v.b8,
   v.b9, v.b10, v.b11, v.b12, v.b13, v.b14, v.b15, v.b16]

private theorem BT.memL_cons (t : BT) (b : Bool) (bs : List Bool) :
    t.memL (b :: bs) = (t.step b).memL bs := by
  cases t <;> cases b <;> rfl

private theorem BT.memL_nil (t : BT) : t.memL [] = t.isLeaf := by
  cases t <;> rfl

private theorem memL_toL17_eq (t : BT) (v : B17) : t.memL (toL17 v) = t.mem17 v := by
  simp only [toL17, BT.memL_cons, BT.memL_nil, BT.mem17]

private def btA : BT :=
  let x0 := .nd .lf .lf; let x1 := .nd x0 x0; let x2 := .nd .emp .lf; let x3 := .nd x2 x0;
  let x4 := .nd x1 x3; let x5 := .nd x4 x4; let x6 := .nd .emp x4; let x7 := .nd x5 x6;
  let x8 := .nd x7 x7; let x9 := .nd x2 x2; let x10 := .nd x9 x9; let x11 := .nd x10 x10;
  let x12 := .nd .emp x10; let x13 := .nd x11 x12; let x14 := .nd x13 x13; let x15 := .nd x8 x14;
  let x16 := .nd .emp x0; let x17 := .nd x16 x16; let x18 := .nd x17 x17; let x19 := .nd .emp x17;
  let x20 := .nd x18 x19; let x21 := .nd .emp x20; let x22 := .nd .emp x2; let x23 := .nd x22 x22;
  let x24 := .nd x23 x23; let x25 := .nd .emp x23; let x26 := .nd x24 x25; let x27 := .nd .emp x26;
  let x28 := .nd x21 x27; let x29 := .nd x15 x28; let x30 := .nd x9 x22; let x31 := .nd x30 x30;
  let x32 := .nd .emp x30; let x33 := .nd x31 x32; let x34 := .nd x33 x33; let x35 := .nd x34 x14;
  let x36 := .nd x27 x27; let x37 := .nd x35 x36; let x38 := .nd x29 x37; let x39 := .nd .emp x22;
  let x40 := .nd x39 x39; let x41 := .nd .emp x39; let x42 := .nd x40 x41; let x43 := .nd x42 x42;
  let x44 := .nd x43 x43; let x45 := .nd .emp x42; let x46 := .nd x45 x45; let x47 := .nd x44 x46;
  let x48 := .nd .emp x43; let x49 := .nd .emp x45; let x50 := .nd x48 x49; let x51 := .nd x47 x50;
  let x52 := .nd x38 x51; let x53 := .nd x6 x6; let x54 := .nd .emp x53; let x55 := .nd x12 x12;
  let x56 := .nd .emp x55; let x57 := .nd x54 x56; let x58 := .nd x19 x19; let x59 := .nd .emp x58;
  let x60 := .nd x25 x25; let x61 := .nd .emp x60; let x62 := .nd x59 x61; let x63 := .nd x57 x62;
  let x64 := .nd x32 x32; let x65 := .nd .emp x64; let x66 := .nd x65 x56; let x67 := .nd x61 x61;
  let x68 := .nd x66 x67; let x69 := .nd x63 x68; let x70 := .nd x41 x41; let x71 := .nd .emp x70;
  let x72 := .nd x71 x71; let x73 := .nd x72 x72; let x74 := .nd .emp x71; let x75 := .nd x74 x74;
  let x76 := .nd x73 x75; let x77 := .nd x69 x76; let x78 := .nd x52 x77; x78

private def btB : BT :=
  let x0 := .nd .lf .lf; let x1 := .nd x0 x0; let x2 := .nd .emp .lf; let x3 := .nd x2 x0;
  let x4 := .nd x1 x3; let x5 := .nd .emp x2; let x6 := .nd .emp x5; let x7 := .nd x4 x6; x7

private def btC : BT :=
  let x0 := .nd .lf .lf; let x1 := .nd .emp .lf; let x2 := .nd x0 x1; x2

private def bt34 : BT :=
  let x0 := .nd .lf .lf; let x1 := .nd .emp .lf; let x2 := .nd x0 x1; let x3 := .nd x2 x2;
  let x4 := .nd x1 x1; let x5 := .nd x4 x2; let x6 := .nd x3 x5; let x7 := .nd .emp x2;
  let x8 := .nd x7 x7; let x9 := .nd x6 x8; let x10 := .nd x8 x8; let x11 := .nd x9 x10;
  let x12 := .nd .emp x8; let x13 := .nd .emp x12; let x14 := .nd x11 x13; let x15 := .nd .emp x1;
  let x16 := .nd x15 x4; let x17 := .nd x5 x16; let x18 := .nd x17 x8; let x19 := .nd x18 x10;
  let x20 := .nd x19 x13; let x21 := .nd x14 x20; let x22 := .nd .emp x4; let x23 := .nd .emp x15;
  let x24 := .nd x22 x23; let x25 := .nd x22 x22; let x26 := .nd x24 x25; let x27 := .nd x25 x25;
  let x28 := .nd x26 x27; let x29 := .nd .emp x25; let x30 := .nd .emp x29; let x31 := .nd x28 x30;
  let x32 := .nd .emp x31; let x33 := .nd x21 x32; let x34 := .nd .emp x22; let x35 := .nd x34 x34;
  let x36 := .nd .emp x7; let x37 := .nd x36 x36; let x38 := .nd x35 x37; let x39 := .nd .emp x36;
  let x40 := .nd .emp x39; let x41 := .nd x38 x40; let x42 := .nd .emp x23; let x43 := .nd x42 x34;
  let x44 := .nd x34 x36; let x45 := .nd x43 x44; let x46 := .nd x45 x40; let x47 := .nd x41 x46;
  let x48 := .nd .emp x42; let x49 := .nd x48 x35; let x50 := .nd .emp x34; let x51 := .nd .emp x50;
  let x52 := .nd x49 x51; let x53 := .nd .emp x52; let x54 := .nd x47 x53; let x55 := .nd x33 x54;
  let x56 := .nd x4 x4; let x57 := .nd x56 x56; let x58 := .nd x57 x25; let x59 := .nd x58 x27;
  let x60 := .nd x59 x30; let x61 := .nd x56 x16; let x62 := .nd x61 x25; let x63 := .nd x62 x27;
  let x64 := .nd x63 x30; let x65 := .nd x60 x64; let x66 := .nd x27 x27; let x67 := .nd x66 x30;
  let x68 := .nd .emp x67; let x69 := .nd x65 x68; let x70 := .nd .emp x56; let x71 := .nd x70 x34;
  let x72 := .nd x71 x35; let x73 := .nd x72 x51; let x74 := .nd .emp x16; let x75 := .nd x74 x34;
  let x76 := .nd x75 x35; let x77 := .nd x76 x51; let x78 := .nd x73 x77; let x79 := .nd x42 x42;
  let x80 := .nd x79 x35; let x81 := .nd x80 x51; let x82 := .nd .emp x81; let x83 := .nd x78 x82;
  let x84 := .nd x69 x83; let x85 := .nd x55 x84; let x86 := .nd x15 x15; let x87 := .nd x86 x86;
  let x88 := .nd x23 x23; let x89 := .nd x87 x88; let x90 := .nd x88 x88; let x91 := .nd x89 x90;
  let x92 := .nd .emp x88; let x93 := .nd .emp x92; let x94 := .nd x91 x93; let x95 := .nd x94 x94;
  let x96 := .nd x90 x90; let x97 := .nd x96 x93; let x98 := .nd .emp x97; let x99 := .nd x95 x98;
  let x100 := .nd .emp x86; let x101 := .nd x100 x42; let x102 := .nd x101 x79;
  let x103 := .nd .emp x48; let x104 := .nd x102 x103; let x105 := .nd x104 x104;
  let x106 := .nd x79 x79; let x107 := .nd x106 x103; let x108 := .nd .emp x107;
  let x109 := .nd x105 x108; let x110 := .nd x99 x109; let x111 := .nd .emp x110;
  let x112 := .nd x85 x111; let x113 := .nd x35 x35; let x114 := .nd x113 x51;
  let x115 := .nd x43 x35; let x116 := .nd x115 x51; let x117 := .nd x114 x116;
  let x118 := .nd x48 x79; let x119 := .nd x118 x103; let x120 := .nd .emp x119;
  let x121 := .nd x117 x120; let x122 := .nd .emp x35; let x123 := .nd x122 x51;
  let x124 := .nd .emp x43; let x125 := .nd x124 x51; let x126 := .nd x123 x125;
  let x127 := .nd .emp x79; let x128 := .nd x127 x103; let x129 := .nd .emp x128;
  let x130 := .nd x126 x129; let x131 := .nd x121 x130; let x132 := .nd x114 x67;
  let x133 := .nd x29 x27; let x134 := .nd x133 x30; let x135 := .nd .emp x134;
  let x136 := .nd x132 x135; let x137 := .nd x117 x53; let x138 := .nd x136 x137;
  let x139 := .nd x131 x138; let x140 := .nd x107 x97; let x141 := .nd x92 x90;
  let x142 := .nd x141 x93; let x143 := .nd .emp x142; let x144 := .nd x140 x143;
  let x145 := .nd x107 x107; let x146 := .nd x145 x120; let x147 := .nd x144 x146;
  let x148 := .nd .emp x147; let x149 := .nd x139 x148; let x150 := .nd x112 x149;
  let x151 := .nd x117 x108; let x152 := .nd x151 x121; let x153 := .nd x131 x152;
  let x154 := .nd x145 x108; let x155 := .nd x154 x154; let x156 := .nd .emp x155;
  let x157 := .nd x153 x156; let x158 := .nd x129 x129; let x159 := .nd x158 x130;
  let x160 := .nd .emp x159; let x161 := .nd x128 x128; let x162 := .nd x161 x129;
  let x163 := .nd x158 x162; let x164 := .nd .emp x163; let x165 := .nd x160 x164;
  let x166 := .nd x157 x165; let x167 := .nd x150 x166; let x168 := .nd x7 x22;
  let x169 := .nd x168 x8; let x170 := .nd x29 x169; let x171 := .nd x170 x13;
  let x172 := .nd .emp x171; let x173 := .nd .emp x26; let x174 := .nd x173 x30;
  let x175 := .nd .emp x174; let x176 := .nd x172 x175; let x177 := .nd x48 x43;
  let x178 := .nd x177 x40; let x179 := .nd .emp x178; let x180 := .nd x51 x51;
  let x181 := .nd .emp x180; let x182 := .nd x179 x181; let x183 := .nd x176 x182;
  let x184 := .nd x135 x135; let x185 := .nd x177 x51; let x186 := .nd .emp x185;
  let x187 := .nd x53 x186; let x188 := .nd x184 x187; let x189 := .nd x183 x188;
  let x190 := .nd x143 x143; let x191 := .nd x120 x120; let x192 := .nd x190 x191;
  let x193 := .nd .emp x192; let x194 := .nd x189 x193; let x195 := .nd x103 x103;
  let x196 := .nd .emp x195; let x197 := .nd x181 x196; let x198 := .nd x103 x51;
  let x199 := .nd .emp x198; let x200 := .nd x199 x196; let x201 := .nd x197 x200;
  let x202 := .nd x30 x30; let x203 := .nd .emp x202; let x204 := .nd x181 x203;
  let x205 := .nd x181 x181; let x206 := .nd x204 x205; let x207 := .nd x201 x206;
  let x208 := .nd x93 x93; let x209 := .nd .emp x208; let x210 := .nd x196 x209;
  let x211 := .nd x196 x196; let x212 := .nd x210 x211; let x213 := .nd .emp x212;
  let x214 := .nd x207 x213; let x215 := .nd x194 x214; let x216 := .nd x186 x196;
  let x217 := .nd x216 x200; let x218 := .nd x186 x120; let x219 := .nd x218 x216;
  let x220 := .nd x217 x219; let x221 := .nd x191 x191; let x222 := .nd .emp x221;
  let x223 := .nd x220 x222; let x224 := .nd .emp x196; let x225 := .nd x224 x200;
  let x226 := .nd .emp x225; let x227 := .nd x224 x211; let x228 := .nd .emp x227;
  let x229 := .nd x226 x228; let x230 := .nd x223 x229; let x231 := .nd x215 x230;
  let x232 := .nd x167 x231; let x233 := .nd x108 x120; let x234 := .nd x233 x158;
  let x235 := .nd .emp x234; let x236 := .nd x233 x233; let x237 := .nd .emp x236;
  let x238 := .nd x235 x237; let x239 := .nd .emp x238; let x240 := .nd .emp x158;
  let x241 := .nd .emp x240; let x242 := .nd .emp x241; let x243 := .nd .emp x242;
  let x244 := .nd x239 x243; let x245 := .nd x224 x224; let x246 := .nd .emp x245;
  let x247 := .nd x246 x246; let x248 := .nd .emp x247; let x249 := .nd .emp x224;
  let x250 := .nd .emp x249; let x251 := .nd .emp x250; let x252 := .nd .emp x251;
  let x253 := .nd x248 x252; let x254 := .nd x244 x253; let x255 := .nd x232 x254;
  let x256 := .nd .emp x30; let x257 := .nd .emp x256; let x258 := .nd x203 x257;
  let x259 := .nd .emp x51; let x260 := .nd .emp x259; let x261 := .nd x199 x260;
  let x262 := .nd x258 x261; let x263 := .nd x203 x203; let x264 := .nd x199 x199;
  let x265 := .nd x263 x264; let x266 := .nd x262 x265; let x267 := .nd x209 x209;
  let x268 := .nd x267 x211; let x269 := .nd .emp x268; let x270 := .nd x266 x269;
  let x271 := .nd .emp x103; let x272 := .nd .emp x271; let x273 := .nd x272 x272;
  let x274 := .nd x273 x273; let x275 := .nd x272 x257; let x276 := .nd x272 x260;
  let x277 := .nd x275 x276; let x278 := .nd x274 x277; let x279 := .nd .emp x93;
  let x280 := .nd .emp x279; let x281 := .nd x272 x280; let x282 := .nd x281 x273;
  let x283 := .nd .emp x282; let x284 := .nd x278 x283; let x285 := .nd x270 x284;
  let x286 := .nd x196 x272; let x287 := .nd x286 x273; let x288 := .nd x211 x286;
  let x289 := .nd x287 x288; let x290 := .nd x211 x211; let x291 := .nd .emp x290;
  let x292 := .nd x289 x291; let x293 := .nd .emp x272; let x294 := .nd x293 x273;
  let x295 := .nd .emp x294; let x296 := .nd x295 x295; let x297 := .nd x292 x296;
  let x298 := .nd x285 x297; let x299 := .nd .emp x298; let x300 := .nd x293 x293;
  let x301 := .nd .emp x300; let x302 := .nd x301 x301; let x303 := .nd .emp x302;
  let x304 := .nd .emp x293; let x305 := .nd .emp x304; let x306 := .nd .emp x305;
  let x307 := .nd .emp x306; let x308 := .nd x303 x307; let x309 := .nd .emp x308;
  let x310 := .nd x299 x309; let x311 := .nd x255 x310; x311

private def bt56 : BT :=
  let x0 := .nd .lf .lf; let x1 := .nd .emp .lf; let x2 := .nd x0 x1; let x3 := .nd x1 x1;
  let x4 := .nd x2 x3; let x5 := .nd .emp x3; let x6 := .nd x4 x5; let x7 := .nd .emp x1;
  let x8 := .nd .emp x7; let x9 := .nd x8 x8; let x10 := .nd x6 x9; let x11 := .nd x7 x7;
  let x12 := .nd x11 x8; let x13 := .nd x12 x9; let x14 := .nd x10 x13; let x15 := .nd x8 x5;
  let x16 := .nd .emp x8; let x17 := .nd x15 x16; let x18 := .nd x17 x13; let x19 := .nd x14 x18;
  let x20 := .nd x9 x9; let x21 := .nd x17 x20; let x22 := .nd x16 x16; let x23 := .nd x22 x20;
  let x24 := .nd x21 x23; let x25 := .nd x19 x24; let x26 := .nd .emp x5; let x27 := .nd x26 x16;
  let x28 := .nd x27 x22; let x29 := .nd x16 .emp; let x30 := .nd x9 x16; let x31 := .nd x29 x30;
  let x32 := .nd x28 x31; let x33 := .nd x22 x22; let x34 := .nd x22 x30; let x35 := .nd x33 x34;
  let x36 := .nd x32 x35; let x37 := .nd x25 x36; let x38 := .nd .emp x22; let x39 := .nd .emp x38;
  let x40 := .nd .emp x39; let x41 := .nd .emp x40; let x42 := .nd x37 x41; let x43 := .nd x29 x22;
  let x44 := .nd x43 x43; let x45 := .nd .emp x44; let x46 := .nd x45 x45; let x47 := .nd x46 x41;
  let x48 := .nd x42 x47; let x49 := .nd .emp x30; let x50 := .nd .emp x49; let x51 := .nd .emp x16;
  let x52 := .nd x51 x20; let x53 := .nd .emp x52; let x54 := .nd x50 x53; let x55 := .nd x39 x50;
  let x56 := .nd x54 x55; let x57 := .nd x56 x41; let x58 := .nd .emp x43; let x59 := .nd .emp x58;
  let x60 := .nd x59 x40; let x61 := .nd x60 x41; let x62 := .nd x57 x61; let x63 := .nd x48 x62;
  let x64 := .nd x28 x43; let x65 := .nd x33 x33; let x66 := .nd x64 x65; let x67 := .nd x38 x38;
  let x68 := .nd x33 x38; let x69 := .nd x67 x68; let x70 := .nd x66 x69; let x71 := .nd .emp x51;
  let x72 := .nd .emp x71; let x73 := .nd .emp x72; let x74 := .nd .emp x73; let x75 := .nd x70 x74;
  let x76 := .nd x75 x47; let x77 := .nd x39 x39; let x78 := .nd x77 x77; let x79 := .nd x78 x41;
  let x80 := .nd x40 x40; let x81 := .nd x80 x41; let x82 := .nd x79 x81; let x83 := .nd x76 x82;
  let x84 := .nd x63 x83; let x85 := .nd x60 .emp; let x86 := .nd .emp x67; let x87 := .nd x86 x86;
  let x88 := .nd x87 x74; let x89 := .nd x85 x88; let x90 := .nd x80 x74; let x91 := .nd x90 x81;
  let x92 := .nd x89 x91; let x93 := .nd .emp x92; let x94 := .nd x84 x93; let x95 := .nd x72 x39;
  let x96 := .nd x95 x95; let x97 := .nd x96 .emp; let x98 := .nd x80 .emp; let x99 := .nd x97 x98;
  let x100 := .nd x73 x73; let x101 := .nd x100 .emp; let x102 := .nd x101 x90;
  let x103 := .nd x99 x102; let x104 := .nd x101 x98; let x105 := .nd x104 x102;
  let x106 := .nd x103 x105; let x107 := .nd x74 .emp; let x108 := .nd .emp x107;
  let x109 := .nd x100 x74; let x110 := .nd x107 x109; let x111 := .nd x108 x110;
  let x112 := .nd .emp x111; let x113 := .nd x106 x112; let x114 := .nd x94 x113;
  let x115 := .nd x71 x71; let x116 := .nd .emp x115; let x117 := .nd x86 x116;
  let x118 := .nd x117 .emp; let x119 := .nd x118 x88; let x120 := .nd x40 x73;
  let x121 := .nd x120 x74; let x122 := .nd x121 x90; let x123 := .nd x119 x122;
  let x124 := .nd .emp x123; let x125 := .nd .emp x90; let x126 := .nd .emp x125;
  let x127 := .nd .emp x126; let x128 := .nd x124 x127; let x129 := .nd .emp x101;
  let x130 := .nd .emp x109; let x131 := .nd x129 x130; let x132 := .nd .emp x131;
  let x133 := .nd x74 x74; let x134 := .nd .emp x133; let x135 := .nd .emp x134;
  let x136 := .nd .emp x135; let x137 := .nd x132 x136; let x138 := .nd x128 x137;
  let x139 := .nd x114 x138; let x140 := .nd .emp x74; let x141 := .nd .emp x140;
  let x142 := .nd .emp x141; let x143 := .nd .emp x142; let x144 := .nd .emp x143;
  let x145 := .nd .emp x144; let x146 := .nd .emp x145; let x147 := .nd x139 x146; x147

private def checkA2 (b0 b1 b3 b4 b5 b6 b7 b11 b13 b14 b15 : Bool) : Bool :=
  let (b0, b6) := (b0 && b6, b0 || b6)
  let (b1, b13) := (b1 && b13, b1 || b13)
  let (b4, b14) := (b4 && b14, b4 || b14)
  let (b5, b15) := (b5 && b15, b5 || b15)
  let (b7, b11) := (b7 && b11, b7 || b11)
  btA.mem11 b0 b1 b3 b4 b5 b6 b7 b11 b13 b14 b15

private def allPair (f : Bool → Bool → Bool) : Bool :=
  f false false && f false true && f true true

private theorem allPair_spec (f : Bool → Bool → Bool) (h : allPair f = true) (a b : Bool) :
    f (a && b) (a || b) = true := by
  simp only [allPair, Bool.and_eq_true] at h
  cases a <;> cases b <;> simp_all

private def checkAAll : Bool :=
  allPair fun b0 b11 =>
    allPair fun b1 b15 =>
      allPair fun b3 b5 =>
        allPair fun b4 b6 =>
          allPair fun b13 b14 =>
            checkA2 b0 b1 b3 b4 b5 b6 false b11 b13 b14 b15 &&
            checkA2 b0 b1 b3 b4 b5 b6 true b11 b13 b14 b15

private theorem checkAAll_true : checkAAll = true := rfl

private theorem memL_eq_mem11 (t : BT) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) :
    t.memL [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] =
      t.mem11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 := by
  simp only [BT.memL_cons, BT.memL_nil, BT.mem11]

private theorem mem_btA_l12A (v : B17) :
    let w := runB l12A v
    btA.memL [w.b0, w.b1, w.b3, w.b4, w.b5, w.b6, w.b7, w.b11, w.b13, w.b14, w.b15] = true := by
  have h1 := allPair_spec _ checkAAll_true v.b0 v.b11
  have h2 := allPair_spec _ h1 v.b1 v.b15
  have h3 := allPair_spec _ h2 v.b3 v.b5
  have h4 := allPair_spec _ h3 v.b4 v.b6
  have h5 := allPair_spec _ h4 v.b13 v.b14
  simp only [Bool.and_eq_true] at h5
  have h6 : checkA2 (v.b0 && v.b11) (v.b1 && v.b15) (v.b3 && v.b5) (v.b4 && v.b6)
      (v.b3 || v.b5) (v.b4 || v.b6) v.b7 (v.b0 || v.b11)
      (v.b13 && v.b14) (v.b13 || v.b14) (v.b1 || v.b15) = true := by
    cases v.b7
    · exact h5.1
    · exact h5.2
  cases v
  dsimp only
  rw [memL_eq_mem11]
  exact h6

private def checkBAll : Bool :=
  allPair fun b2 b10 => allPair fun b8 b12 => btB.mem4 (b2 && b8) (b2 || b8) b10 b12

private theorem checkBAll_true : checkBAll = true := rfl

private theorem mem_btB_l12B (v : B17) :
    let w := runB l12B v
    btB.mem4 w.b2 w.b8 w.b10 w.b12 = true := by
  have h1 := allPair_spec _ checkBAll_true v.b2 v.b10
  have h2 := allPair_spec _ h1 v.b8 v.b12
  cases v
  exact h2

private def checkCAll : Bool :=
  allPair fun b9 b16 => btC.mem2 b9 b16

private theorem checkCAll_true : checkCAll = true := rfl

private theorem mem_btC_l12C (v : B17) :
    let w := runB l12C v
    btC.mem2 w.b9 w.b16 = true := by
  have h1 := allPair_spec _ checkCAll_true v.b9 v.b16
  cases v
  exact h1

private def check34One (aRev : List Bool) : Bool :=
  match aRev with
  | [b15, b14, b13, b11, b7, b6, b5, b4, b3, b1, b0] =>
    btB.all4 fun b2 b8 b10 b12 =>
      btC.all2 fun b9 b16 =>
        bt34.mem17 (step34 ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8,
          b9, b10, b11, b12, b13, b14, b15, b16⟩)
  | _ => true

private theorem check34_00 :
    BT.allD 9 ((btA.step false).step false) check34One [false, false] = true := rfl

private theorem check34_01 :
    BT.allD 9 ((btA.step false).step true) check34One [true, false] = true := rfl

private theorem check34_10 :
    BT.allD 9 ((btA.step true).step false) check34One [false, true] = true := rfl

private theorem check34_11 :
    BT.allD 9 ((btA.step true).step true) check34One [true, true] = true := rfl

private theorem check34_all : BT.allD 11 btA check34One [] = true := by
  have h00 := check34_00
  have h01 := check34_01
  have h10 := check34_10
  have h11 := check34_11
  change (BT.allD 9 ((btA.step false).step false) check34One [false, false] &&
    BT.allD 9 ((btA.step false).step true) check34One [true, false]) &&
    (BT.allD 9 ((btA.step true).step false) check34One [false, true] &&
    BT.allD 9 ((btA.step true).step true) check34One [true, true]) = true
  rw [h00, h01, h10, h11]
  rfl

private def check56One (vRev : List Bool) : Bool :=
  bt56.mem17 (step56 (ofRev17 vRev))

private theorem check56_0 :
    BT.allD 16 (bt34.step false) check56One [false] = true := rfl

private theorem check56_1 :
    BT.allD 16 (bt34.step true) check56One [true] = true := rfl

private theorem check56_all : BT.allD 17 bt34 check56One [] = true := by
  have h0 := check56_0
  have h1 := check56_1
  change BT.allD 16 (bt34.step false) check56One [false] &&
    BT.allD 16 (bt34.step true) check56One [true] = true
  rw [h0, h1]
  rfl

private def check712One (vRev : List Bool) : Bool :=
  isSorted (step712 (ofRev17 vRev))

private theorem check712_all : BT.allD 17 bt56 check712One [] = true := rfl

private theorem l12B_keeps_A (v : B17) :
    let w := runB l12B v
    w.b0 = v.b0 ∧ w.b1 = v.b1 ∧ w.b3 = v.b3 ∧ w.b4 = v.b4 ∧ w.b5 = v.b5 ∧
    w.b6 = v.b6 ∧ w.b7 = v.b7 ∧ w.b11 = v.b11 ∧ w.b13 = v.b13 ∧ w.b14 = v.b14 ∧
    w.b15 = v.b15 := by
  cases v
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem l12C_keeps_AB (v : B17) :
    let w := runB l12C v
    w.b0 = v.b0 ∧ w.b1 = v.b1 ∧ w.b2 = v.b2 ∧ w.b3 = v.b3 ∧ w.b4 = v.b4 ∧
    w.b5 = v.b5 ∧ w.b6 = v.b6 ∧ w.b7 = v.b7 ∧ w.b8 = v.b8 ∧ w.b10 = v.b10 ∧
    w.b11 = v.b11 ∧ w.b12 = v.b12 ∧ w.b13 = v.b13 ∧ w.b14 = v.b14 ∧ w.b15 = v.b15 := by
  cases v
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem stage34_to_sorted (u : B17)
    (hA : btA.memL [u.b0, u.b1, u.b3, u.b4, u.b5, u.b6,
      u.b7, u.b11, u.b13, u.b14, u.b15] = true)
    (hB : btB.mem4 u.b2 u.b8 u.b10 u.b12 = true)
    (hC : btC.mem2 u.b9 u.b16 = true) :
    isSorted (step712 (step56 (step34 u))) = true := by
  have h34_step := BT.allD_spec 11 btA check34One [] check34_all
    [u.b0, u.b1, u.b3, u.b4, u.b5, u.b6, u.b7, u.b11, u.b13, u.b14, u.b15] rfl hA
  simp only [check34One, List.reverse_cons, List.reverse_nil, List.append_nil,
    List.cons_append, List.nil_append] at h34_step
  have h34_B := BT.all4_spec btB _ h34_step u.b2 u.b8 u.b10 u.b12 hB
  have h34 : bt34.mem17 (step34 u) = true :=
    BT.all2_spec btC _ h34_B u.b9 u.b16 hC
  have h34L : bt34.memL (toL17 (step34 u)) = true := by
    rw [memL_toL17_eq]; exact h34
  have h56 : bt56.mem17 (step56 (step34 u)) = true := by
    have h := BT.allD_spec 17 bt34 check56One [] check56_all (toL17 (step34 u)) rfl h34L
    simpa only [check56One, toL17, List.reverse_cons, List.reverse_nil, List.append_nil,
      List.cons_append, List.nil_append, ofRev17] using h
  have h56L : bt56.memL (toL17 (step56 (step34 u))) = true := by
    rw [memL_toL17_eq]; exact h56
  have h712 := BT.allD_spec 17 bt56 check712One [] check712_all
    (toL17 (step56 (step34 u))) rfl h56L
  simpa only [check712One, toL17, List.reverse_cons, List.reverse_nil, List.append_nil,
    List.cons_append, List.nil_append, ofRev17] using h712

private theorem net17_sorts_bool (v : B17) : isSorted (runB net17 v) = true := by
  have hrun : runB net17 v =
      step712 (step56 (step34 (runB l12C (runB l12B (runB l12A v))))) := by
    simp only [net17, runB_append, runB_l34_eq, runB_l56_eq, runB_l712_eq]
  rw [hrun]
  have hA0 := mem_btA_l12A v
  have hB0 := mem_btB_l12B (runB l12A v)
  have hC0 := mem_btC_l12C (runB l12B (runB l12A v))
  have hkB := l12B_keeps_A (runB l12A v)
  have hkC := l12C_keeps_AB (runB l12B (runB l12A v))
  dsimp only at hA0 hB0 hC0 hkB hkC
  refine stage34_to_sorted (runB l12C (runB l12B (runB l12A v))) ?_ ?_ hC0
  · rw [hkC.1, hkC.2.1, hkC.2.2.2.1, hkC.2.2.2.2.1, hkC.2.2.2.2.2.1,
      hkC.2.2.2.2.2.2.1, hkC.2.2.2.2.2.2.2.1, hkC.2.2.2.2.2.2.2.2.2.2.1,
      hkC.2.2.2.2.2.2.2.2.2.2.2.2.1, hkC.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hkC.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hkB.1, hkB.2.1, hkB.2.2.1, hkB.2.2.2.1, hkB.2.2.2.2.1, hkB.2.2.2.2.2.1,
      hkB.2.2.2.2.2.2.1, hkB.2.2.2.2.2.2.2.1, hkB.2.2.2.2.2.2.2.2.1,
      hkB.2.2.2.2.2.2.2.2.2.1, hkB.2.2.2.2.2.2.2.2.2.2]
    exact hA0
  · rw [hkC.2.2.1, hkC.2.2.2.2.2.2.2.2.1, hkC.2.2.2.2.2.2.2.2.2.1,
      hkC.2.2.2.2.2.2.2.2.2.2.2.1]
    exact hB0

end CSAPar0014Upper

theorem BR.solution : Boundless.Problems.Curated.SortingNetworkSizeSeventeen.Upper := by
  refine ⟨CSAPar0014Upper.net17, CSAPar0014Upper.net17_length,
    CSAPar0014Upper.net17_valid, fun v i j hij => ?_⟩
  set t := Boundless.Problems.Curated.SortingNetworkSizeSeventeen.applyNetwork
    CSAPar0014Upper.net17 v i
  have hsort : CSAPar0014Upper.isSorted
      (CSAPar0014Upper.runB CSAPar0014Upper.net17
        (CSAPar0014Upper.B17.ofFn (CSAPar0014Upper.thresh t v))) = true :=
    CSAPar0014Upper.net17_sorts_bool _
  have hmono := CSAPar0014Upper.monotone_of_isSorted _ hsort hij
  rw [CSAPar0014Upper.runB_thresh _ CSAPar0014Upper.net17_valid t v i,
      CSAPar0014Upper.runB_thresh _ CSAPar0014Upper.net17_valid t v j] at hmono
  have hti : CSAPar0014Upper.thresh t
      (Boundless.Problems.Curated.SortingNetworkSizeSeventeen.applyNetwork
        CSAPar0014Upper.net17 v) i = true := by
    simp [CSAPar0014Upper.thresh, t]
  rw [hti] at hmono
  have htj : CSAPar0014Upper.thresh t
      (Boundless.Problems.Curated.SortingNetworkSizeSeventeen.applyNetwork
        CSAPar0014Upper.net17 v) j = true := by
    cases h : CSAPar0014Upper.thresh t
      (Boundless.Problems.Curated.SortingNetworkSizeSeventeen.applyNetwork
        CSAPar0014Upper.net17 v) j
    · rw [h] at hmono
      exact absurd hmono (by decide)
    · rfl
  simpa [CSAPar0014Upper.thresh, t] using htj
