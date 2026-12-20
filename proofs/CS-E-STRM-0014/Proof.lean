import Boundless.Featured.Targets

namespace CS_E_STRM_0014_Proof

open StreamingTriangles

private theorem length_filter_eq_zero {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ x ∈ l, p x = false) : (l.filter p).length = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : p x = false := h x (List.mem_cons_self ..)
    simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem length_flatMap_eq_zero {α β : Type} (l : List α) (f : α → List β)
    (h : ∀ x ∈ l, (f x).length = 0) : (l.flatMap f).length = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append]
    have hx : (f x).length = 0 := h x (List.mem_cons_self ..)
    have hxs : (xs.flatMap f).length = 0 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem triangles_empty (n : Nat) :
    triangles (fun (_ _ : Fin n) => false) = 0 := by
  unfold triangles
  apply length_flatMap_eq_zero
  intro i _
  apply length_flatMap_eq_zero
  intro j _
  apply length_filter_eq_zero
  intro k _
  simp

private theorem length_pos_of_mem {α : Type} {l : List α} {x : α} (h : x ∈ l) : 0 < l.length := by
  cases l with
  | nil => cases h
  | cons _ _ => exact Nat.zero_lt_succ _

private theorem triangles_pos_of_triple {n : Nat} (g : Graph n) (i j k : Fin n)
    (hij : i < j) (hjk : j < k) (he1 : g i j = true) (he2 : g j k = true) (he3 : g i k = true) :
    0 < triangles g := by
  unfold triangles
  apply length_pos_of_mem (x := k)
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_finRange i, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨j, List.mem_finRange j, ?_⟩
  rw [List.mem_filter]
  refine ⟨List.mem_finRange k, ?_⟩
  simp [hij, hjk, he1, he2, he3]

private theorem lower_bound (n : Nat) (hn : 3 ≤ n) (s : Nat) (hs : Sufficient n s) : 1 ≤ s := by
  by_cases h0 : s = 0
  · exfalso
    subst h0
    rcases hs with ⟨start, step, answer, hspec⟩
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    let xs : List (Update n) := [(v0, v1, true), (v1, v2, true), (v0, v2, true)]
    have hnil := hspec []
    have hxs := hspec xs
    have hst_eq : xs.foldl step start = ([] : List (Update n)).foldl step start := by
      have ha : (xs.foldl step start).val = 0 := by
        have := (xs.foldl step start).isLt
        omega
      have hb : (([] : List (Update n)).foldl step start).val = 0 := by
        have := (([] : List (Update n)).foldl step start).isLt
        omega
      exact Fin.ext (ha.trans hb.symm)
    have htri_eq : triangles (xs.foldl applyUpdate (fun _ _ => false)) = 0 := by
      rw [← hxs, hst_eq, hnil]
      exact triangles_empty n
    have htri_pos : 0 < triangles (xs.foldl applyUpdate (fun _ _ => false)) := by
      apply triangles_pos_of_triple _ v0 v1 v2
      · show (0 : Nat) < 1; omega
      · show (1 : Nat) < 2; omega
      · simp only [xs, List.foldl_cons, List.foldl_nil, applyUpdate, v0, v1, v2, Fin.mk.injEq]
        decide
      · simp only [xs, List.foldl_cons, List.foldl_nil, applyUpdate, v0, v1, v2, Fin.mk.injEq]
        decide
      · simp only [xs, List.foldl_cons, List.foldl_nil, applyUpdate, v0, v1, v2, Fin.mk.injEq]
        decide
    omega
  · omega

private def encodeAux (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => encodeAux f k + if f k then 2 ^ k else 0

private theorem encodeAux_lt (f : Nat → Bool) : ∀ k, encodeAux f k < 2 ^ k
  | 0 => by simp [encodeAux]
  | k + 1 => by
    have ih := encodeAux_lt f k
    simp only [encodeAux, Nat.pow_succ]
    cases f k <;> simp <;> omega

private theorem testBit_add_two_pow_of_lt (a k idx : Nat) (ha : a < 2 ^ k) :
    (a + 2 ^ k).testBit idx = if idx = k then true else a.testBit idx := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h1 : idx < k
  · have hne : idx ≠ k := by omega
    simp only [hne, ↓reduceIte]
    have hsub : k = idx + (k - idx) := by omega
    have hpow : 2 ^ k = 2 ^ idx * 2 ^ (k - idx) := by
      conv => lhs; rw [hsub, Nat.pow_add]
    have hpos : 0 < 2 ^ idx := Nat.two_pow_pos idx
    rw [hpow, Nat.add_mul_div_left _ _ hpos]
    have heven : 2 ^ (k - idx) % 2 = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - idx ≠ 0)
      rw [hd, Nat.pow_succ]
      omega
    have hmod : (a / 2 ^ idx + 2 ^ (k - idx)) % 2 = (a / 2 ^ idx) % 2 := by omega
    rw [hmod]
  · by_cases h2 : idx = k
    · subst h2
      simp only [↓reduceIte]
      have hpos : 0 < 2 ^ idx := Nat.two_pow_pos idx
      have hdiv : (a + 2 ^ idx) / 2 ^ idx = 1 := by
        rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt ha]
      rw [hdiv]
      decide
    · have hgt : k + 1 ≤ idx := by omega
      simp only [h2, ↓reduceIte]
      have hpow_le : 2 ^ (k + 1) ≤ 2 ^ idx := Nat.pow_le_pow_right (by omega) hgt
      have hlt1 : a + 2 ^ k < 2 ^ idx := by
        have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
        omega
      have hlt2 : a < 2 ^ idx := by omega
      rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]

private theorem testBit_encodeAux (f : Nat → Bool) :
    ∀ k idx, (encodeAux f k).testBit idx = if idx < k then f idx else false
  | 0, idx => by simp [encodeAux]
  | k + 1, idx => by
    have ih := testBit_encodeAux f k idx
    have hlt := encodeAux_lt f k
    simp only [encodeAux]
    cases hfk : f k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [ih]
      by_cases h1 : idx < k
      · have h2 : idx < k + 1 := by omega
        simp [h1, h2]
      · by_cases h2 : idx < k + 1
        · have heq : idx = k := by omega
          subst heq
          simp [hfk]
        · simp [h1, h2]
    | true =>
      simp only [↓reduceIte]
      rw [testBit_add_two_pow_of_lt _ _ _ hlt, ih]
      by_cases h1 : idx < k
      · have h2 : idx < k + 1 := by omega
        have hne : idx ≠ k := by omega
        simp [h1, h2, hne]
      · by_cases h2 : idx < k + 1
        · have heq : idx = k := by omega
          subst heq
          simp [hfk]
        · have hne : idx ≠ k := by omega
          simp [h1, h2, hne]

private def encodeGraph {n : Nat} (g : Graph n) : Fin (2 ^ (n * n)) :=
  ⟨encodeAux (fun idx =>
    if h1 : idx / n < n then
      if h2 : idx % n < n then g ⟨idx / n, h1⟩ ⟨idx % n, h2⟩ else false
    else false) (n * n),
   encodeAux_lt _ (n * n)⟩

private def decodeGraph {n : Nat} (x : Fin (2 ^ (n * n))) : Graph n :=
  fun i j => x.val.testBit (i.val * n + j.val)

private theorem decode_encode {n : Nat} (g : Graph n) :
    decodeGraph (encodeGraph g) = g := by
  funext i j
  simp only [decodeGraph, encodeGraph]
  rw [testBit_encodeAux]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hlt : i.val * n + j.val < n * n := by
    have hi : i.val + 1 ≤ n := i.isLt
    have hj : j.val < n := j.isLt
    have hmul : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [hlt, ↓reduceIte, hdiv, hmod, i.isLt, j.isLt, ↓reduceDIte, Fin.eta]

private theorem decode_zero (n : Nat) :
    decodeGraph (⟨0, Nat.two_pow_pos (n * n)⟩ : Fin (2 ^ (n * n))) = (fun _ _ => false) := by
  funext i j
  simp [decodeGraph]

private theorem upper_bound (n : Nat) : Sufficient n (n * n) := by
  refine ⟨⟨0, Nat.two_pow_pos (n * n)⟩, fun x u => encodeGraph (applyUpdate (decodeGraph x) u),
    fun x => triangles (decodeGraph x), ?_⟩
  intro xs
  dsimp only
  have hinv : ∀ (l : List (Update n)) (x : Fin (2 ^ (n * n))),
      decodeGraph (l.foldl (fun x u => encodeGraph (applyUpdate (decodeGraph x) u)) x) =
      l.foldl applyUpdate (decodeGraph x) := by
    intro l
    induction l with
    | nil => intro x; rfl
    | cons u us ih =>
      intro x
      simp only [List.foldl_cons]
      rw [ih, decode_encode]
  rw [hinv, decode_zero]

end CS_E_STRM_0014_Proof

theorem BR.solution : Boundless.Targets.StreamingTriangles_whole := by
  intro n hn
  exact ⟨CS_E_STRM_0014_Proof.lower_bound n hn, CS_E_STRM_0014_Proof.upper_bound n⟩
