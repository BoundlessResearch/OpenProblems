import Boundless.Problems.Curated.SortingNetworkSizeThirteen

namespace CsAPar0011Upper

open Boundless.Problems.Curated.SortingNetworkSizeThirteen

private def boolComp {n : ℕ} (c : Fin n × Fin n) (b : Fin n → Bool) : Fin n → Bool :=
  fun k => if k = c.1 then (b c.1 && b c.2) else if k = c.2 then (b c.1 || b c.2) else b k

private def boolNet {n : ℕ} (N : List (Fin n × Fin n)) (b : Fin n → Bool) : Fin n → Bool :=
  N.foldl (fun w c => boolComp c w) b

private lemma decide_min_le (t x y : ℕ) :
    decide (t ≤ min x y) = (decide (t ≤ x) && decide (t ≤ y)) := by
  by_cases hx : t ≤ x <;> by_cases hy : t ≤ y <;> simp [hx, hy]

private lemma decide_max_le (t x y : ℕ) :
    decide (t ≤ max x y) = (decide (t ≤ x) || decide (t ≤ y)) := by
  by_cases hx : t ≤ x <;> by_cases hy : t ≤ y <;> simp [hx, hy]

private lemma boolComp_thr {n : ℕ} (c : Fin n × Fin n) (v : Fin n → ℕ) (t : ℕ) (k : Fin n) :
    decide (t ≤ applyComparator c v k) = boolComp c (fun j => decide (t ≤ v j)) k := by
  dsimp only [applyComparator, boolComp]
  split_ifs with h1 h2
  · exact decide_min_le t (v c.1) (v c.2)
  · exact decide_max_le t (v c.1) (v c.2)
  · rfl

private lemma boolNet_thr {n : ℕ} :
    ∀ (N : List (Fin n × Fin n)) (v : Fin n → ℕ) (t : ℕ) (k : Fin n),
      decide (t ≤ applyNetwork N v k) = boolNet N (fun j => decide (t ≤ v j)) k
  | [], _, _, _ => rfl
  | c :: cs, v, t, k => by
      have hsub : (fun j => decide (t ≤ applyComparator c v j)) =
          boolComp c (fun j => decide (t ≤ v j)) :=
        funext fun j => boolComp_thr c v t j
      change decide (t ≤ applyNetwork cs (applyComparator c v) k) =
        boolNet cs (boolComp c (fun j => decide (t ≤ v j))) k
      rw [boolNet_thr cs (applyComparator c v) t k, hsub]

private lemma mono_of_thr {n : ℕ} (w : Fin n → ℕ)
    (h : ∀ t : ℕ, Monotone (fun k : Fin n => decide (t ≤ w k))) : Monotone w := by
  intro i j hij
  have hm := h (w i) hij
  have h1 : decide (w i ≤ w i) = true := decide_eq_true le_rfl
  change decide (w i ≤ w i) ≤ decide (w i ≤ w j) at hm
  rw [h1] at hm
  cases hb : decide (w i ≤ w j)
  · exfalso
    rw [hb] at hm
    exact Bool.false_ne_true (hm rfl)
  · exact of_decide_eq_true hb

private structure B8 where
  x0 : Bool
  x1 : Bool
  x2 : Bool
  x3 : Bool
  x4 : Bool
  x5 : Bool
  x6 : Bool
  x7 : Bool
  deriving DecidableEq

private structure B13 where
  x0 : Bool
  x1 : Bool
  x2 : Bool
  x3 : Bool
  x4 : Bool
  x5 : Bool
  x6 : Bool
  x7 : Bool
  x8 : Bool
  x9 : Bool
  x10 : Bool
  x11 : Bool
  x12 : Bool
  deriving DecidableEq

private def B13.get (s : B13) : Fin 13 → Bool
  | ⟨0, _⟩ => s.x0
  | ⟨1, _⟩ => s.x1
  | ⟨2, _⟩ => s.x2
  | ⟨3, _⟩ => s.x3
  | ⟨4, _⟩ => s.x4
  | ⟨5, _⟩ => s.x5
  | ⟨6, _⟩ => s.x6
  | ⟨7, _⟩ => s.x7
  | ⟨8, _⟩ => s.x8
  | ⟨9, _⟩ => s.x9
  | ⟨10, _⟩ => s.x10
  | ⟨11, _⟩ => s.x11
  | ⟨12, _⟩ => s.x12

private def B13.set (s : B13) (k : Fin 13) (v : Bool) : B13 :=
  match k with
  | ⟨0, _⟩ => { s with x0 := v }
  | ⟨1, _⟩ => { s with x1 := v }
  | ⟨2, _⟩ => { s with x2 := v }
  | ⟨3, _⟩ => { s with x3 := v }
  | ⟨4, _⟩ => { s with x4 := v }
  | ⟨5, _⟩ => { s with x5 := v }
  | ⟨6, _⟩ => { s with x6 := v }
  | ⟨7, _⟩ => { s with x7 := v }
  | ⟨8, _⟩ => { s with x8 := v }
  | ⟨9, _⟩ => { s with x9 := v }
  | ⟨10, _⟩ => { s with x10 := v }
  | ⟨11, _⟩ => { s with x11 := v }
  | ⟨12, _⟩ => { s with x12 := v }

private lemma B13.get_set_eq (s : B13) (k : Fin 13) (v : Bool) :
    (s.set k v).get k = v := by
  rcases k with ⟨k, hk⟩
  match k with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl

private lemma B13.get_set_ne (s : B13) {j k : Fin 13} (v : Bool) (h : j ≠ k) :
    (s.set k v).get j = s.get j := by
  rcases j with ⟨jv, hjv⟩
  rcases k with ⟨kv, hkv⟩
  have hne : jv ≠ kv := fun he => h (Fin.ext he)
  match jv, kv with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7
  | 8, 8 | 9, 9 | 10, 10 | 11, 11 | 12, 12 => exact absurd rfl hne
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8 | 0, 9 | 0, 10 | 0, 11 | 0, 12
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8 | 1, 9 | 1, 10 | 1, 11 | 1, 12
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 8 | 2, 9 | 2, 10 | 2, 11 | 2, 12
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7 | 3, 8 | 3, 9 | 3, 10 | 3, 11 | 3, 12
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8 | 4, 9 | 4, 10 | 4, 11 | 4, 12
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7 | 5, 8 | 5, 9 | 5, 10 | 5, 11 | 5, 12
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7 | 6, 8 | 6, 9 | 6, 10 | 6, 11 | 6, 12
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 8 | 7, 9 | 7, 10 | 7, 11 | 7, 12
  | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 9 | 8, 10 | 8, 11 | 8, 12
  | 9, 0 | 9, 1 | 9, 2 | 9, 3 | 9, 4 | 9, 5 | 9, 6 | 9, 7 | 9, 8 | 9, 10 | 9, 11 | 9, 12
  | 10, 0 | 10, 1 | 10, 2 | 10, 3 | 10, 4 | 10, 5 | 10, 6 | 10, 7 | 10, 8 | 10, 9 | 10, 11 | 10, 12
  | 11, 0 | 11, 1 | 11, 2 | 11, 3 | 11, 4 | 11, 5 | 11, 6 | 11, 7 | 11, 8 | 11, 9 | 11, 10 | 11, 12
  | 12, 0 | 12, 1 | 12, 2 | 12, 3 | 12, 4 | 12, 5
  | 12, 6 | 12, 7 | 12, 8 | 12, 9 | 12, 10 | 12, 11 => rfl

private def stepComp (c : Fin 13 × Fin 13) (s : B13) : B13 :=
  let a := s.get c.1
  let b := s.get c.2
  (s.set c.1 (a && b)).set c.2 (a || b)

private def stepNet (N : List (Fin 13 × Fin 13)) (s : B13) : B13 :=
  N.foldl (fun u c => stepComp c u) s

private lemma get_stepComp {c : Fin 13 × Fin 13} (hc : c.1 < c.2) (s : B13) (k : Fin 13) :
    (stepComp c s).get k = boolComp c s.get k := by
  have hne : c.1 ≠ c.2 := ne_of_lt hc
  dsimp only [stepComp, boolComp]
  split_ifs with h1 h2
  · subst h1
    rw [B13.get_set_ne _ _ hne, B13.get_set_eq]
  · subst h2
    rw [B13.get_set_eq]
  · rw [B13.get_set_ne _ _ h2, B13.get_set_ne _ _ h1]

private lemma get_stepNet :
    ∀ (N : List (Fin 13 × Fin 13)), (∀ c ∈ N, c.1 < c.2) →
      ∀ (s : B13) (k : Fin 13), (stepNet N s).get k = boolNet N s.get k
  | [], _, _, _ => rfl
  | c :: cs, hN, s, k => by
      have hc : c.1 < c.2 := hN c (List.mem_cons_self ..)
      have hcs : ∀ d ∈ cs, d.1 < d.2 := fun d hd => hN d (List.mem_cons_of_mem _ hd)
      have hsub : (stepComp c s).get = boolComp c s.get :=
        funext fun j => get_stepComp hc s j
      change (stepNet cs (stepComp c s)).get k = boolNet cs (boolComp c s.get) k
      rw [get_stepNet cs hcs (stepComp c s) k, hsub]

private def netA : List (Fin 13 × Fin 13) :=
  [ (0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11),
    (0, 2), (1, 3), (4, 6), (5, 7), (8, 10), (9, 11),
    (0, 4), (1, 5), (2, 6), (3, 7) ]

private def netB : List (Fin 13 × Fin 13) :=
  [ (11, 12), (3, 11), (6, 9), (7, 12), (5, 10), (1, 6), (3, 8),
    (0, 3), (9, 11), (7, 10), (4, 8), (2, 5), (1, 3) ]

private def netC : List (Fin 13 × Fin 13) :=
  [ (5, 8), (2, 4), (3, 4), (7, 9), (6, 7), (10, 11), (1, 2), (2, 3),
    (7, 8), (5, 6), (9, 10), (6, 7), (8, 9), (3, 5), (4, 5), (5, 6) ]

private def net13 : List (Fin 13 × Fin 13) := netA ++ netB ++ netC

private lemma net13_len : net13.length ≤ 45 := by decide

private lemma netA_std : ∀ c ∈ netA, c.1 < c.2 := by decide
private lemma netB_std : ∀ c ∈ netB, c.1 < c.2 := by decide
private lemma netC_std : ∀ c ∈ netC, c.1 < c.2 := by decide

private lemma net13_std : ∀ c ∈ net13, c.1 < c.2 := by
  intro c hc
  simp only [net13, List.mem_append] at hc
  rcases hc with (h | h) | h
  · exact netA_std c h
  · exact netB_std c h
  · exact netC_std c h

private abbrev Q4 := Bool × Bool × Bool × Bool

private def step4 (a b c d : Bool) : Q4 :=
  let a1 := a && b
  let b1 := a || b
  let c1 := c && d
  let d1 := c || d
  (a1 && c1, b1 && d1, a1 || c1, b1 || d1)

private def cube4List : List Q4 :=
  [
    (false, false, false, false),
    (false, false, false, true),
    (false, false, true, true),
    (false, true, false, true),
    (false, true, true, true),
    (true, true, true, true)
  ]

private def merge4 (u v : Q4) : B8 :=
  ⟨u.1 && v.1, u.2.1 && v.2.1, u.2.2.1 && v.2.2.1, u.2.2.2 && v.2.2.2,
   u.1 || v.1, u.2.1 || v.2.1, u.2.2.1 || v.2.2.1, u.2.2.2 || v.2.2.2⟩

private def cube8List : List B8 :=
  [
    ⟨false, false, false, false, false, false, false, false⟩,
    ⟨false, false, false, false, false, false, false, true⟩,
    ⟨false, false, false, false, false, false, true, true⟩,
    ⟨false, false, false, false, false, true, false, true⟩,
    ⟨false, false, false, false, false, true, true, true⟩,
    ⟨false, false, false, false, true, true, true, true⟩,
    ⟨false, false, false, true, false, false, false, true⟩,
    ⟨false, false, false, true, false, false, true, true⟩,
    ⟨false, false, false, true, false, true, false, true⟩,
    ⟨false, false, false, true, false, true, true, true⟩,
    ⟨false, false, false, true, true, true, true, true⟩,
    ⟨false, false, true, true, false, false, true, true⟩,
    ⟨false, false, true, true, false, true, true, true⟩,
    ⟨false, false, true, true, true, true, true, true⟩,
    ⟨false, true, false, true, false, true, false, true⟩,
    ⟨false, true, false, true, false, true, true, true⟩,
    ⟨false, true, false, true, true, true, true, true⟩,
    ⟨false, true, true, true, false, true, true, true⟩,
    ⟨false, true, true, true, true, true, true, true⟩,
    ⟨true, true, true, true, true, true, true, true⟩
  ]

private def midList : List B13 :=
  [
    ⟨false, false, false, false, false, false, false, false, false, false, false, false, false⟩,
    ⟨false, false, false, false, false, false, false, false, false, false, false, false, true⟩,
    ⟨false, false, false, false, false, false, false, false, false, false, false, true, true⟩,
    ⟨false, false, false, false, false, false, false, false, false, false, true, false, true⟩,
    ⟨false, false, false, false, false, false, false, false, false, false, true, true, true⟩,
    ⟨false, false, false, false, false, false, false, false, false, true, false, true, true⟩,
    ⟨false, false, false, false, false, false, false, false, false, true, true, true, true⟩,
    ⟨false, false, false, false, false, false, false, false, true, false, true, true, true⟩,
    ⟨false, false, false, false, false, false, false, false, true, true, true, true, true⟩,
    ⟨false, false, false, false, false, false, false, true, false, false, true, false, true⟩,
    ⟨false, false, false, false, false, false, false, true, false, false, true, true, true⟩,
    ⟨false, false, false, false, false, false, false, true, false, true, true, true, true⟩,
    ⟨false, false, false, false, false, false, false, true, true, false, true, true, true⟩,
    ⟨false, false, false, false, false, false, false, true, true, true, true, true, true⟩,
    ⟨false, false, false, false, false, false, true, false, false, false, true, true, true⟩,
    ⟨false, false, false, false, false, false, true, false, false, true, true, true, true⟩,
    ⟨false, false, false, false, false, false, true, false, true, true, true, true, true⟩,
    ⟨false, false, false, false, false, false, true, true, false, false, true, true, true⟩,
    ⟨false, false, false, false, false, false, true, true, false, true, true, true, true⟩,
    ⟨false, false, false, false, false, false, true, true, true, false, true, true, true⟩,
    ⟨false, false, false, false, false, false, true, true, true, true, true, true, true⟩,
    ⟨false, false, false, false, false, true, false, false, false, true, false, true, true⟩,
    ⟨false, false, false, false, false, true, false, false, false, true, true, true, true⟩,
    ⟨false, false, false, false, false, true, false, false, true, true, true, true, true⟩,
    ⟨false, false, false, false, false, true, false, true, false, false, true, false, true⟩,
    ⟨false, false, false, false, false, true, false, true, false, false, true, true, true⟩,
    ⟨false, false, false, false, false, true, false, true, false, true, true, true, true⟩,
    ⟨false, false, false, false, false, true, false, true, true, false, true, true, true⟩,
    ⟨false, false, false, false, false, true, false, true, true, true, true, true, true⟩,
    ⟨false, false, false, false, false, true, true, false, false, true, true, true, true⟩,
    ⟨false, false, false, false, false, true, true, false, true, true, true, true, true⟩,
    ⟨false, false, false, false, false, true, true, true, false, false, true, true, true⟩,
    ⟨false, false, false, false, false, true, true, true, false, true, true, true, true⟩,
    ⟨false, false, false, false, false, true, true, true, true, false, true, true, true⟩,
    ⟨false, false, false, false, false, true, true, true, true, true, true, true, true⟩,
    ⟨false, false, false, false, true, false, false, true, true, true, true, true, true⟩,
    ⟨false, false, false, false, true, false, true, true, true, true, true, true, true⟩,
    ⟨false, false, false, false, true, true, false, true, true, true, true, true, true⟩,
    ⟨false, false, false, false, true, true, true, true, true, false, true, true, true⟩,
    ⟨false, false, false, false, true, true, true, true, true, true, true, true, true⟩,
    ⟨false, false, false, true, false, false, false, true, true, true, true, true, true⟩,
    ⟨false, false, false, true, false, false, true, true, false, true, true, true, true⟩,
    ⟨false, false, false, true, false, false, true, true, true, true, true, true, true⟩,
    ⟨false, false, false, true, false, true, false, true, true, true, true, true, true⟩,
    ⟨false, false, false, true, false, true, true, false, true, true, true, true, true⟩,
    ⟨false, false, false, true, false, true, true, true, false, true, true, true, true⟩,
    ⟨false, false, false, true, false, true, true, true, true, true, true, true, true⟩,
    ⟨false, false, false, true, true, false, true, true, true, true, true, true, true⟩,
    ⟨false, false, false, true, true, true, true, true, true, true, true, true, true⟩,
    ⟨false, false, true, false, false, true, false, true, false, true, true, true, true⟩,
    ⟨false, false, true, false, false, true, false, true, true, true, true, true, true⟩,
    ⟨false, false, true, false, false, true, true, true, false, true, true, true, true⟩,
    ⟨false, false, true, false, false, true, true, true, true, true, true, true, true⟩,
    ⟨false, false, true, false, true, true, false, true, true, true, true, true, true⟩,
    ⟨false, false, true, false, true, true, true, true, true, true, true, true, true⟩,
    ⟨false, false, true, true, false, true, true, true, false, true, true, true, true⟩,
    ⟨false, false, true, true, false, true, true, true, true, true, true, true, true⟩,
    ⟨false, false, true, true, true, true, true, true, true, true, true, true, true⟩,
    ⟨false, true, false, true, false, true, true, true, true, true, true, true, true⟩,
    ⟨false, true, false, true, true, true, true, true, true, true, true, true, true⟩,
    ⟨false, true, true, true, false, true, true, true, true, true, true, true, true⟩,
    ⟨false, true, true, true, true, true, true, true, true, true, true, true, true⟩,
    ⟨true, true, true, true, true, true, true, true, true, true, true, true, true⟩
  ]

private lemma step4_ok :
    ∀ a b c d : Bool, step4 a b c d ∈ cube4List := by
  decide

private lemma merge4_ok :
    ∀ u ∈ cube4List, ∀ v ∈ cube4List, merge4 u v ∈ cube8List := by
  decide

private def combine (p : B8) (q : Q4) (z : Bool) : B13 :=
  ⟨p.x0, p.x1, p.x2, p.x3, p.x4, p.x5, p.x6, p.x7, q.1, q.2.1, q.2.2.1, q.2.2.2, z⟩

private lemma netA_eq_combine (s : B13) :
    stepNet netA s =
      combine
        (merge4 (step4 s.x0 s.x1 s.x2 s.x3) (step4 s.x4 s.x5 s.x6 s.x7))
        (step4 s.x8 s.x9 s.x10 s.x11)
        s.x12 := by
  rfl

private lemma stageB_ok :
    ∀ p ∈ cube8List, ∀ q ∈ cube4List, ∀ z : Bool,
      stepNet netB (combine p q z) ∈ midList := by
  decide

private def isMono13 (s : B13) : Bool :=
  (!s.x0 || s.x1) && (!s.x1 || s.x2) && (!s.x2 || s.x3) && (!s.x3 || s.x4) &&
  (!s.x4 || s.x5) && (!s.x5 || s.x6) && (!s.x6 || s.x7) && (!s.x7 || s.x8) &&
  (!s.x8 || s.x9) && (!s.x9 || s.x10) && (!s.x10 || s.x11) && (!s.x11 || s.x12)

private lemma stageC_ok :
    ∀ s ∈ midList, isMono13 (stepNet netC s) = true := by
  decide

private lemma bool_le_of_imp {a b : Bool} (h : (!a || b) = true) : a ≤ b := by
  cases a <;> cases b <;> first | exact le_rfl | exact Bool.false_le true | cases h

private lemma mono_of_isMono13 {s : B13} (hs : isMono13 s = true) : Monotone s.get := by
  refine Fin.monotone_iff_le_succ.mpr fun i => ?_
  dsimp only [isMono13] at hs
  simp only [Bool.and_eq_true] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
  rcases i with ⟨iv, hiv⟩
  match iv with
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

private lemma boolNet_net13_mono (b : Fin 13 → Bool) : Monotone (boolNet net13 b) := by
  let s0 : B13 :=
    ⟨b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, b 9, b 10, b 11, b 12⟩
  have hs0 : s0.get = b := by
    funext k
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  have h1 : step4 s0.x0 s0.x1 s0.x2 s0.x3 ∈ cube4List := step4_ok ..
  have h2 : step4 s0.x4 s0.x5 s0.x6 s0.x7 ∈ cube4List := step4_ok ..
  have h3 : step4 s0.x8 s0.x9 s0.x10 s0.x11 ∈ cube4List := step4_ok ..
  have hm : merge4 (step4 s0.x0 s0.x1 s0.x2 s0.x3) (step4 s0.x4 s0.x5 s0.x6 s0.x7) ∈
      cube8List := merge4_ok _ h1 _ h2
  have hmid : stepNet netB (stepNet netA s0) ∈ midList := by
    rw [netA_eq_combine]
    exact stageB_ok _ hm _ h3 s0.x12
  have hmono : Monotone (stepNet netC (stepNet netB (stepNet netA s0))).get :=
    mono_of_isMono13 (stageC_ok _ hmid)
  have hA : (stepNet netA s0).get = boolNet netA b := by
    funext j
    rw [get_stepNet netA netA_std s0 j, hs0]
  have hB : (stepNet netB (stepNet netA s0)).get = boolNet netB (boolNet netA b) := by
    funext j
    rw [get_stepNet netB netB_std _ j, hA]
  have hEq : (stepNet netC (stepNet netB (stepNet netA s0))).get = boolNet net13 b := by
    funext k
    rw [get_stepNet netC netC_std _ k, hB]
    simp only [net13, boolNet, List.foldl_append]
  rwa [hEq] at hmono

theorem upper_proof : Upper := by
  refine ⟨net13, net13_len, net13_std, fun v => ?_⟩
  refine mono_of_thr (applyNetwork net13 v) fun t i j hij => ?_
  have hi := boolNet_thr net13 v t i
  have hj := boolNet_thr net13 v t j
  change decide (t ≤ applyNetwork net13 v i) ≤ decide (t ≤ applyNetwork net13 v j)
  rw [hi, hj]
  exact boolNet_net13_mono (fun k => decide (t ≤ v k)) hij

end CsAPar0011Upper

theorem BR.solution : Boundless.Problems.Curated.SortingNetworkSizeThirteen.Upper :=
  CsAPar0011Upper.upper_proof
