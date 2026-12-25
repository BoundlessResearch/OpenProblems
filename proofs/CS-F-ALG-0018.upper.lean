import Boundless.Featured.SortingNineWires

open BoundlessResearch.SortingNine

private structure Vec9 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool

private def Vec9.get (v : Vec9) : Fin 9 → Bool
  | ⟨0, _⟩ => v.b0
  | ⟨1, _⟩ => v.b1
  | ⟨2, _⟩ => v.b2
  | ⟨3, _⟩ => v.b3
  | ⟨4, _⟩ => v.b4
  | ⟨5, _⟩ => v.b5
  | ⟨6, _⟩ => v.b6
  | ⟨7, _⟩ => v.b7
  | ⟨8, _⟩ => v.b8

private def Vec9.set (v : Vec9) (k : Fin 9) (val : Bool) : Vec9 :=
  match k with
  | ⟨0, _⟩ => { v with b0 := val }
  | ⟨1, _⟩ => { v with b1 := val }
  | ⟨2, _⟩ => { v with b2 := val }
  | ⟨3, _⟩ => { v with b3 := val }
  | ⟨4, _⟩ => { v with b4 := val }
  | ⟨5, _⟩ => { v with b5 := val }
  | ⟨6, _⟩ => { v with b6 := val }
  | ⟨7, _⟩ => { v with b7 := val }
  | ⟨8, _⟩ => { v with b8 := val }

private def Vec9.ofBits (x : Bits) : Vec9 :=
  ⟨x ⟨0, by decide⟩, x ⟨1, by decide⟩, x ⟨2, by decide⟩,
   x ⟨3, by decide⟩, x ⟨4, by decide⟩, x ⟨5, by decide⟩,
   x ⟨6, by decide⟩, x ⟨7, by decide⟩, x ⟨8, by decide⟩⟩

private theorem Vec9.get_ofBits (x : Bits) (k : Fin 9) : (Vec9.ofBits x).get k = x k := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl

private theorem Vec9.get_set (v : Vec9) (k j : Fin 9) (val : Bool) :
    (v.set k val).get j = if j = k then val else v.get j := by
  cases k with | mk kv hk =>
  cases j with | mk jv hj =>
  match kv, jv with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 | 8, 8 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8 => rfl
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8 => rfl
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 8 => rfl
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7 | 3, 8 => rfl
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8 => rfl
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7 | 5, 8 => rfl
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7 | 6, 8 => rfl
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 8 => rfl
  | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 => rfl
  | _ + 9, _ | _, _ + 9 => omega

private def Vec9.cs (v : Vec9) (g : Gate) : Vec9 :=
  let a := v.get g.i
  let b := v.get g.j
  (v.set g.i (a && b)).set g.j (a || b)

private theorem Vec9.get_cs (v : Vec9) (g : Gate) (k : Fin 9) :
    (v.cs g).get k = compareSwap v.get g k := by
  unfold Vec9.cs compareSwap
  rw [Vec9.get_set, Vec9.get_set]
  have hne : g.i ≠ g.j := Fin.ne_of_lt g.ordered
  by_cases hkj : k = g.j
  · subst hkj
    simp [hne.symm]
  · simp [hkj]

private theorem Vec9.foldl_cs (gs : List Gate) :
    ∀ (v : Vec9), (gs.foldl Vec9.cs v).get = gs.foldl compareSwap v.get := by
  induction gs with
  | nil =>
      intro v
      rfl
  | cons g rest ih =>
      intro v
      simp only [List.foldl_cons]
      have h1 : (v.cs g).get = compareSwap v.get g := by
        funext k
        exact Vec9.get_cs v g k
      rw [← h1]
      exact ih (v.cs g)

private def net25 : List Gate := [
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩,
  ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide⟩,
  ⟨⟨4, by decide⟩, ⟨5, by decide⟩, by decide⟩,
  ⟨⟨6, by decide⟩, ⟨7, by decide⟩, by decide⟩,
  ⟨⟨3, by decide⟩, ⟨8, by decide⟩, by decide⟩,
  ⟨⟨5, by decide⟩, ⟨7, by decide⟩, by decide⟩,
  ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide⟩,
  ⟨⟨4, by decide⟩, ⟨6, by decide⟩, by decide⟩,
  ⟨⟨0, by decide⟩, ⟨6, by decide⟩, by decide⟩,
  ⟨⟨1, by decide⟩, ⟨8, by decide⟩, by decide⟩,
  ⟨⟨0, by decide⟩, ⟨4, by decide⟩, by decide⟩,
  ⟨⟨7, by decide⟩, ⟨8, by decide⟩, by decide⟩,
  ⟨⟨3, by decide⟩, ⟨6, by decide⟩, by decide⟩,
  ⟨⟨1, by decide⟩, ⟨5, by decide⟩, by decide⟩,
  ⟨⟨5, by decide⟩, ⟨7, by decide⟩, by decide⟩,
  ⟨⟨6, by decide⟩, ⟨7, by decide⟩, by decide⟩,
  ⟨⟨2, by decide⟩, ⟨5, by decide⟩, by decide⟩,
  ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩,
  ⟨⟨1, by decide⟩, ⟨3, by decide⟩, by decide⟩,
  ⟨⟨2, by decide⟩, ⟨4, by decide⟩, by decide⟩,
  ⟨⟨3, by decide⟩, ⟨4, by decide⟩, by decide⟩,
  ⟨⟨5, by decide⟩, ⟨6, by decide⟩, by decide⟩,
  ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide⟩,
  ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide⟩,
  ⟨⟨4, by decide⟩, ⟨5, by decide⟩, by decide⟩
]

private def evalNet25 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Vec9 :=
  let (b0, b1) := (b0 && b1, b0 || b1)
  let (b2, b3) := (b2 && b3, b2 || b3)
  let (b4, b5) := (b4 && b5, b4 || b5)
  let (b6, b7) := (b6 && b7, b6 || b7)
  let (b3, b8) := (b3 && b8, b3 || b8)
  let (b5, b7) := (b5 && b7, b5 || b7)
  let (b2, b3) := (b2 && b3, b2 || b3)
  let (b4, b6) := (b4 && b6, b4 || b6)
  let (b0, b6) := (b0 && b6, b0 || b6)
  let (b1, b8) := (b1 && b8, b1 || b8)
  let (b0, b4) := (b0 && b4, b0 || b4)
  let (b7, b8) := (b7 && b8, b7 || b8)
  let (b3, b6) := (b3 && b6, b3 || b6)
  let (b1, b5) := (b1 && b5, b1 || b5)
  let (b5, b7) := (b5 && b7, b5 || b7)
  let (b6, b7) := (b6 && b7, b6 || b7)
  let (b2, b5) := (b2 && b5, b2 || b5)
  let (b0, b2) := (b0 && b2, b0 || b2)
  let (b1, b3) := (b1 && b3, b1 || b3)
  let (b2, b4) := (b2 && b4, b2 || b4)
  let (b3, b4) := (b3 && b4, b3 || b4)
  let (b5, b6) := (b5 && b6, b5 || b6)
  let (b1, b2) := (b1 && b2, b1 || b2)
  let (b2, b3) := (b2 && b3, b2 || b3)
  let (b4, b5) := (b4 && b5, b4 || b5)
  ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩

private theorem foldl_cs_eq_evalNet25 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    net25.foldl Vec9.cs ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ =
      evalNet25 b0 b1 b2 b3 b4 b5 b6 b7 b8 :=
  rfl

private def Vec9.isSorted (v : Vec9) : Bool :=
  (!v.b0 || v.b1) && (!v.b1 || v.b2) && (!v.b2 || v.b3) && (!v.b3 || v.b4) &&
  (!v.b4 || v.b5) && (!v.b5 || v.b6) && (!v.b6 || v.b7) && (!v.b7 || v.b8)

private theorem bool_imp_true {a b : Bool} (h : (!a || b) = true) (ha : a = true) :
    b = true := by
  cases a <;> cases b <;> simp_all

private theorem Vec9.step_true (v : Vec9) (hs : v.isSorted = true)
    (k : Nat) (hk : k + 1 < 9) (ht : v.get ⟨k, by omega⟩ = true) :
    v.get ⟨k + 1, hk⟩ = true := by
  unfold Vec9.isSorted at hs
  simp only [Bool.and_eq_true] at hs
  match k with
  | 0 => exact bool_imp_true hs.1.1.1.1.1.1.1 ht
  | 1 => exact bool_imp_true hs.1.1.1.1.1.1.2 ht
  | 2 => exact bool_imp_true hs.1.1.1.1.1.2 ht
  | 3 => exact bool_imp_true hs.1.1.1.1.2 ht
  | 4 => exact bool_imp_true hs.1.1.1.2 ht
  | 5 => exact bool_imp_true hs.1.1.2 ht
  | 6 => exact bool_imp_true hs.1.2 ht
  | 7 => exact bool_imp_true hs.2 ht
  | _ + 8 => omega

private theorem Vec9.isSorted_imp (v : Vec9) (hs : v.isSorted = true)
    (i j : Fin 9) (hij : i < j) (hi : v.get i = true) : v.get j = true := by
  cases i with | mk iv hik =>
  cases j with | mk jv hjk =>
  have hlt : iv < jv := hij
  suffices hstep : ∀ d (hdlt : iv + d < 9), v.get ⟨iv + d, hdlt⟩ = true by
    have hd : iv + (jv - iv) = jv := by omega
    have hr := hstep (jv - iv) (by omega)
    simpa [hd] using hr
  intro d
  induction d with
  | zero =>
      intro _
      exact hi
  | succ d ih =>
      intro hlt2
      exact Vec9.step_true v hs (iv + d) hlt2 (ih (by omega))

private def allBool (f : Bool → Bool) : Bool :=
  f false && f true

private theorem allBool_true {f : Bool → Bool} (h : allBool f = true) (b : Bool) :
    f b = true := by
  unfold allBool at h
  cases b
  · exact (Bool.and_eq_true _ _ |>.mp h).1
  · exact (Bool.and_eq_true _ _ |>.mp h).2

private def checkSlice (b0 b1 b2 : Bool) : Bool :=
  allBool fun b3 => allBool fun b4 => allBool fun b5 =>
  allBool fun b6 => allBool fun b7 => allBool fun b8 =>
    (evalNet25 b0 b1 b2 b3 b4 b5 b6 b7 b8).isSorted

private theorem slice_fff : checkSlice false false false = true := rfl
private theorem slice_fft : checkSlice false false true = true := rfl
private theorem slice_ftf : checkSlice false true false = true := rfl
private theorem slice_ftt : checkSlice false true true = true := rfl
private theorem slice_tff : checkSlice true false false = true := rfl
private theorem slice_tft : checkSlice true false true = true := rfl
private theorem slice_ttf : checkSlice true true false = true := rfl
private theorem slice_ttt : checkSlice true true true = true := rfl

private theorem net25_all_sorted (v : Vec9) : (net25.foldl Vec9.cs v).isSorted = true := by
  cases v with | mk b0 b1 b2 b3 b4 b5 b6 b7 b8 =>
  rw [foldl_cs_eq_evalNet25]
  have h : checkSlice b0 b1 b2 = true := by
    cases b0 <;> cases b1 <;> cases b2
    · exact slice_fff
    · exact slice_fft
    · exact slice_ftf
    · exact slice_ftt
    · exact slice_tff
    · exact slice_tft
    · exact slice_ttf
    · exact slice_ttt
  exact allBool_true (allBool_true (allBool_true (allBool_true (allBool_true
    (allBool_true h b3) b4) b5) b6) b7) b8

theorem BR.solution : UpperTarget := by
  refine ⟨net25, by decide, ?_⟩
  intro x i j hij hi
  have hx : (Vec9.ofBits x).get = x := funext (Vec9.get_ofBits x)
  have hfold : net25.foldl compareSwap x = (net25.foldl Vec9.cs (Vec9.ofBits x)).get := by
    rw [← hx]
    exact (Vec9.foldl_cs net25 (Vec9.ofBits x)).symm
  rw [hfold] at hi ⊢
  exact Vec9.isSorted_imp _ (net25_all_sorted (Vec9.ofBits x)) i j hij hi
