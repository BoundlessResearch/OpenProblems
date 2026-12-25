import Boundless.Problems.Curated.IntegralGeneralPositionSets
import Mathlib.Analysis.Real.Sqrt


open Boundless.Problems.Curated.IntegralGeneralPositionSets

private def px : Fin 7 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 49595290
  | ⟨2, _⟩ => 7344908
  | ⟨3, _⟩ => 17615968
  | ⟨4, _⟩ => 32142553
  | ⟨5, _⟩ => 26127018
  | ⟨6, _⟩ => 19079044

private def py : Fin 7 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 411864
  | ⟨3, _⟩ => 238464
  | ⟨4, _⟩ => 411864
  | ⟨5, _⟩ => 932064
  | ⟨6, _⟩ => -54168

private def distRow : Fin 7 → Fin 7 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 22270
  | ⟨0, _⟩, ⟨2, _⟩ => 8908
  | ⟨0, _⟩, ⟨3, _⟩ => 9248
  | ⟨0, _⟩, ⟨4, _⟩ => 16637
  | ⟨0, _⟩, ⟨5, _⟩ => 22098
  | ⟨0, _⟩, ⟨6, _⟩ => 8636
  | ⟨1, _⟩, ⟨0, _⟩ => 22270
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 20698
  | ⟨1, _⟩, ⟨3, _⟩ => 15138
  | ⟨1, _⟩, ⟨4, _⟩ => 11397
  | ⟨1, _⟩, ⟨5, _⟩ => 21488
  | ⟨1, _⟩, ⟨6, _⟩ => 13746
  | ⟨2, _⟩, ⟨0, _⟩ => 8908
  | ⟨2, _⟩, ⟨1, _⟩ => 20698
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 5780
  | ⟨2, _⟩, ⟨4, _⟩ => 11135
  | ⟨2, _⟩, ⟨5, _⟩ => 13430
  | ⟨2, _⟩, ⟨6, _⟩ => 10744
  | ⟨3, _⟩, ⟨0, _⟩ => 9248
  | ⟨3, _⟩, ⟨1, _⟩ => 15138
  | ⟨3, _⟩, ⟨2, _⟩ => 5780
  | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨3, _⟩, ⟨4, _⟩ => 7395
  | ⟨3, _⟩, ⟨5, _⟩ => 14450
  | ⟨3, _⟩, ⟨6, _⟩ => 5916
  | ⟨4, _⟩, ⟨0, _⟩ => 16637
  | ⟨4, _⟩, ⟨1, _⟩ => 11397
  | ⟨4, _⟩, ⟨2, _⟩ => 11135
  | ⟨4, _⟩, ⟨3, _⟩ => 7395
  | ⟨4, _⟩, ⟨4, _⟩ => 0
  | ⟨4, _⟩, ⟨5, _⟩ => 10795
  | ⟨4, _⟩, ⟨6, _⟩ => 11049
  | ⟨5, _⟩, ⟨0, _⟩ => 22098
  | ⟨5, _⟩, ⟨1, _⟩ => 21488
  | ⟨5, _⟩, ⟨2, _⟩ => 13430
  | ⟨5, _⟩, ⟨3, _⟩ => 14450
  | ⟨5, _⟩, ⟨4, _⟩ => 10795
  | ⟨5, _⟩, ⟨5, _⟩ => 0
  | ⟨5, _⟩, ⟨6, _⟩ => 20066
  | ⟨6, _⟩, ⟨0, _⟩ => 8636
  | ⟨6, _⟩, ⟨1, _⟩ => 13746
  | ⟨6, _⟩, ⟨2, _⟩ => 10744
  | ⟨6, _⟩, ⟨3, _⟩ => 5916
  | ⟨6, _⟩, ⟨4, _⟩ => 11049
  | ⟨6, _⟩, ⟨5, _⟩ => 20066
  | ⟨6, _⟩, ⟨6, _⟩ => 0

private def normSq (i : Fin 7) : ℤ :=
  px i * px i + 2002 * (py i * py i)

private def colDet (i j k : Fin 7) : ℤ :=
  (px j - px i) * (py k - py i) - (px k - px i) * (py j - py i)

private def circDet (i j k l : Fin 7) : ℤ :=
  let aj := px j - px i
  let bj := py j - py i
  let wj := normSq j - normSq i
  let ak := px k - px i
  let bk := py k - py i
  let wk := normSq k - normSq i
  let al := px l - px i
  let bl := py l - py i
  let wl := normSq l - normSq i
  aj * (bk * wl - bl * wk) - bj * (ak * wl - al * wk) + wj * (ak * bl - al * bk)

private noncomputable def pt7 (i : Fin 7) : ℝ × ℝ :=
  ((px i : ℝ) / 2227, ((py i : ℝ) / 2227) * Real.sqrt 2002)

private lemma sqrt_2002_sq : (Real.sqrt 2002) ^ 2 = (2002 : ℝ) :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt_2002_ne_zero : Real.sqrt 2002 ≠ 0 := by
  intro h
  have hsq : (Real.sqrt 2002) ^ 2 = 0 := by rw [h]; ring
  rw [sqrt_2002_sq] at hsq
  norm_num at hsq

private lemma px_inj : ∀ i j : Fin 7, px i = px j → i = j := by
  decide

private lemma dist_check :
    ∀ i j : Fin 7,
      (px i - px j) ^ 2 + 2002 * (py i - py j) ^ 2 = (2227 * (distRow i j : ℤ)) ^ 2 := by
  decide

private lemma colDet_ne_zero :
    ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k → colDet i j k ≠ 0 := by
  decide

private lemma circDet_ne_zero :
    ∀ i j k l : Fin 7, i < j → j < k → k < l → circDet i j k l ≠ 0 := by
  decide

private lemma pt7_inj : Function.Injective pt7 := by
  intro i j hij
  have h1 : (px i : ℝ) / 2227 = (px j : ℝ) / 2227 := congrArg Prod.fst hij
  have h2 : (px i : ℝ) = (px j : ℝ) := by linarith
  exact px_inj i j (Int.cast_injective h2)

private lemma pt7_sqDist (i j : Fin 7) :
    sqDist (pt7 i) (pt7 j) = ((distRow i j : ℕ) : ℝ) ^ 2 := by
  have hint := dist_check i j
  have hr :
      (((px i : ℝ) - (px j : ℝ)) ^ 2 + 2002 * ((py i : ℝ) - (py j : ℝ)) ^ 2) =
        (2227 * ((distRow i j : ℕ) : ℝ)) ^ 2 := by
    exact_mod_cast hint
  have hsq := sqrt_2002_sq
  unfold sqDist pt7
  have h2227 : (2227 : ℝ) ≠ 0 := by norm_num
  field_simp [h2227]
  rw [hsq]
  linarith [hr]

private lemma pt7_not_collinear (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear3 (pt7 i) (pt7 j) (pt7 k) := by
  intro hc
  unfold Collinear3 pt7 at hc
  have hfac :
      ((colDet i j k : ℤ) : ℝ) * Real.sqrt 2002 / (2227 : ℝ) ^ 2 = 0 := by
    have hcd :
        ((colDet i j k : ℤ) : ℝ) =
          ((px j : ℝ) - (px i : ℝ)) * ((py k : ℝ) - (py i : ℝ)) -
            ((px k : ℝ) - (px i : ℝ)) * ((py j : ℝ) - (py i : ℝ)) := by
      unfold colDet
      push_cast
      ring
    rw [hcd]
    linarith [show (((px j : ℝ) / 2227 - (px i : ℝ) / 2227) *
          ((py k : ℝ) / 2227 * Real.sqrt 2002 - (py i : ℝ) / 2227 * Real.sqrt 2002) -
        ((px k : ℝ) / 2227 - (px i : ℝ) / 2227) *
          ((py j : ℝ) / 2227 * Real.sqrt 2002 - (py i : ℝ) / 2227 * Real.sqrt 2002)) =
        (((px j : ℝ) - (px i : ℝ)) * ((py k : ℝ) - (py i : ℝ)) -
          ((px k : ℝ) - (px i : ℝ)) * ((py j : ℝ) - (py i : ℝ))) *
          Real.sqrt 2002 / (2227 : ℝ) ^ 2 by ring]
  have h2227 : (2227 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hmul : ((colDet i j k : ℤ) : ℝ) * Real.sqrt 2002 = 0 :=
    (div_eq_zero_iff.mp hfac).resolve_right h2227
  have hz : ((colDet i j k : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right sqrt_2002_ne_zero
  exact colDet_ne_zero i j k hij hik hjk (Int.cast_eq_zero.mp hz)

private lemma concyclic_det_zero {p q r s : ℝ × ℝ} (hc : Concyclic4 p q r s) :
    let aq := q.1 - p.1
    let bq := q.2 - p.2
    let wq := (q.1 ^ 2 + q.2 ^ 2) - (p.1 ^ 2 + p.2 ^ 2)
    let ar := r.1 - p.1
    let br := r.2 - p.2
    let wr := (r.1 ^ 2 + r.2 ^ 2) - (p.1 ^ 2 + p.2 ^ 2)
    let as := s.1 - p.1
    let bs := s.2 - p.2
    let ws := (s.1 ^ 2 + s.2 ^ 2) - (p.1 ^ 2 + p.2 ^ 2)
    aq * (br * ws - bs * wr) - bq * (ar * ws - as * wr) + wq * (ar * bs - as * br) = 0 := by
  rcases hc with ⟨c, hq, hr, hs⟩
  unfold sqDist at hq hr hs
  have eqq : 2 * c.1 * (q.1 - p.1) + 2 * c.2 * (q.2 - p.2) =
      (q.1 ^ 2 + q.2 ^ 2) - (p.1 ^ 2 + p.2 ^ 2) := by linarith
  have eqr : 2 * c.1 * (r.1 - p.1) + 2 * c.2 * (r.2 - p.2) =
      (r.1 ^ 2 + r.2 ^ 2) - (p.1 ^ 2 + p.2 ^ 2) := by linarith
  have eqs : 2 * c.1 * (s.1 - p.1) + 2 * c.2 * (s.2 - p.2) =
      (s.1 ^ 2 + s.2 ^ 2) - (p.1 ^ 2 + p.2 ^ 2) := by linarith
  dsimp only
  rw [← eqq, ← eqr, ← eqs]
  ring

private lemma pt7_not_concyclic_lt (i j k l : Fin 7) (hij : i < j) (hjk : j < k) (hkl : k < l) :
    ¬ Concyclic4 (pt7 i) (pt7 j) (pt7 k) (pt7 l) := by
  intro hc
  have hdet := concyclic_det_zero hc
  have hsq := sqrt_2002_sq
  have hnorm : ∀ u : Fin 7,
      (pt7 u).1 ^ 2 + (pt7 u).2 ^ 2 = ((normSq u : ℤ) : ℝ) / (2227 : ℝ) ^ 2 := by
    intro u
    unfold pt7 normSq
    push_cast
    calc
      ((px u : ℝ) / 2227) ^ 2 + ((py u : ℝ) / 2227 * Real.sqrt 2002) ^ 2
          = ((px u : ℝ) ^ 2 + (py u : ℝ) ^ 2 * (Real.sqrt 2002) ^ 2) / (2227 : ℝ) ^ 2 := by ring
      _ = ((px u : ℝ) * (px u : ℝ) + 2002 * ((py u : ℝ) * (py u : ℝ))) / (2227 : ℝ) ^ 2 := by
            rw [hsq]; ring
  dsimp only at hdet
  rw [hnorm i, hnorm j, hnorm k, hnorm l] at hdet
  unfold pt7 at hdet
  have hcd :
      ((circDet i j k l : ℤ) : ℝ) * Real.sqrt 2002 / (2227 : ℝ) ^ 4 = 0 := by
    have heq :
        ((circDet i j k l : ℤ) : ℝ) * Real.sqrt 2002 / (2227 : ℝ) ^ 4 =
          ((px j : ℝ) / 2227 - (px i : ℝ) / 2227) *
              (((py k : ℝ) / 2227 * Real.sqrt 2002 - (py i : ℝ) / 2227 * Real.sqrt 2002) *
                  (((normSq l : ℤ) : ℝ) / (2227 : ℝ) ^ 2 -
                    ((normSq i : ℤ) : ℝ) / (2227 : ℝ) ^ 2) -
                ((py l : ℝ) / 2227 * Real.sqrt 2002 - (py i : ℝ) / 2227 * Real.sqrt 2002) *
                  (((normSq k : ℤ) : ℝ) / (2227 : ℝ) ^ 2 -
                    ((normSq i : ℤ) : ℝ) / (2227 : ℝ) ^ 2)) -
            ((py j : ℝ) / 2227 * Real.sqrt 2002 - (py i : ℝ) / 2227 * Real.sqrt 2002) *
              (((px k : ℝ) / 2227 - (px i : ℝ) / 2227) *
                  (((normSq l : ℤ) : ℝ) / (2227 : ℝ) ^ 2 -
                    ((normSq i : ℤ) : ℝ) / (2227 : ℝ) ^ 2) -
                ((px l : ℝ) / 2227 - (px i : ℝ) / 2227) *
                  (((normSq k : ℤ) : ℝ) / (2227 : ℝ) ^ 2 -
                    ((normSq i : ℤ) : ℝ) / (2227 : ℝ) ^ 2)) +
            (((normSq j : ℤ) : ℝ) / (2227 : ℝ) ^ 2 -
                ((normSq i : ℤ) : ℝ) / (2227 : ℝ) ^ 2) *
              (((px k : ℝ) / 2227 - (px i : ℝ) / 2227) *
                  ((py l : ℝ) / 2227 * Real.sqrt 2002 - (py i : ℝ) / 2227 * Real.sqrt 2002) -
                ((px l : ℝ) / 2227 - (px i : ℝ) / 2227) *
                  ((py k : ℝ) / 2227 * Real.sqrt 2002 - (py i : ℝ) / 2227 * Real.sqrt 2002)) := by
      unfold circDet
      push_cast
      ring
    rw [heq]
    exact hdet
  have h2227 : (2227 : ℝ) ^ 4 ≠ 0 := by norm_num
  have hmul : ((circDet i j k l : ℤ) : ℝ) * Real.sqrt 2002 = 0 :=
    (div_eq_zero_iff.mp hcd).resolve_right h2227
  have hz : ((circDet i j k l : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right sqrt_2002_ne_zero
  exact circDet_ne_zero i j k l hij hjk hkl (Int.cast_eq_zero.mp hz)

private lemma concyclic_symm {p q r s p' q' r' s' : ℝ × ℝ}
    (h : Concyclic4 p q r s)
    (hp' : p' = p ∨ p' = q ∨ p' = r ∨ p' = s)
    (hq' : q' = p ∨ q' = q ∨ q' = r ∨ q' = s)
    (hr' : r' = p ∨ r' = q ∨ r' = r ∨ r' = s)
    (hs' : s' = p ∨ s' = q ∨ s' = r ∨ s' = s) :
    Concyclic4 p' q' r' s' := by
  rcases h with ⟨c, hq, hr, hs⟩
  have heq : ∀ u, (u = p ∨ u = q ∨ u = r ∨ u = s) → sqDist c u = sqDist c p := by
    rintro u (rfl | rfl | rfl | rfl)
    · rfl
    · exact hq.symm
    · exact hr.symm
    · exact hs.symm
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [heq p' hp', heq q' hq']
  · rw [heq p' hp', heq r' hr']
  · rw [heq p' hp', heq s' hs']

private def sort4 (a b c d : Fin 7) : Fin 7 × Fin 7 × Fin 7 × Fin 7 :=
  let (a1, b1) := if a ≤ b then (a, b) else (b, a)
  let (c1, d1) := if c ≤ d then (c, d) else (d, c)
  let (a2, c2) := if a1 ≤ c1 then (a1, c1) else (c1, a1)
  let (b2, d2) := if b1 ≤ d1 then (b1, d1) else (d1, b1)
  let (b3, c3) := if b2 ≤ c2 then (b2, c2) else (c2, b2)
  (a2, b3, c3, d2)

private lemma sort4_ok :
    ∀ a b c d : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      let t := sort4 a b c d
      t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 ∧
      (t.1 = a ∨ t.1 = b ∨ t.1 = c ∨ t.1 = d) ∧
      (t.2.1 = a ∨ t.2.1 = b ∨ t.2.1 = c ∨ t.2.1 = d) ∧
      (t.2.2.1 = a ∨ t.2.2.1 = b ∨ t.2.2.1 = c ∨ t.2.2.1 = d) ∧
      (t.2.2.2 = a ∨ t.2.2.2 = b ∨ t.2.2.2 = c ∨ t.2.2.2 = d) := by
  decide

private lemma pt7_not_concyclic (a b c d : Fin 7)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬ Concyclic4 (pt7 a) (pt7 b) (pt7 c) (pt7 d) := by
  intro hc
  have hs := sort4_ok a b c d hab hac had hbc hbd hcd
  rcases hs with ⟨hij, hjk, hkl, hi, hj, hk, hl⟩
  have lift : ∀ u, (u = a ∨ u = b ∨ u = c ∨ u = d) →
      pt7 u = pt7 a ∨ pt7 u = pt7 b ∨ pt7 u = pt7 c ∨ pt7 u = pt7 d := by
    rintro u (rfl | rfl | rfl | rfl) <;> simp
  exact pt7_not_concyclic_lt (sort4 a b c d).1 (sort4 a b c d).2.1
    (sort4 a b c d).2.2.1 (sort4 a b c d).2.2.2 hij hjk hkl
    (concyclic_symm hc (lift _ hi) (lift _ hj) (lift _ hk) (lift _ hl))

private lemma pt7_good : Good 7 pt7 := by
  refine ⟨pt7_inj, pt7_not_collinear, pt7_not_concyclic, ?_⟩
  intro i j
  exact ⟨distRow i j, pt7_sqDist i j⟩

theorem BR.solution : SmallN := by
  intro n _ hn7
  let f : Fin n → Fin 7 := Fin.castLE hn7
  have hf : Function.Injective f := Fin.castLE_injective hn7
  rcases pt7_good with ⟨hinj, hcol, hconc, hdist⟩
  refine ⟨fun i => pt7 (f i), hinj.comp hf, ?_, ?_, ?_⟩
  · intro i j k hij hik hjk
    exact hcol (f i) (f j) (f k) (hf.ne hij) (hf.ne hik) (hf.ne hjk)
  · intro i j k l hij hik hil hjk hjl hkl
    exact hconc (f i) (f j) (f k) (f l)
      (hf.ne hij) (hf.ne hik) (hf.ne hil) (hf.ne hjk) (hf.ne hjl) (hf.ne hkl)
  · intro i j
    exact hdist (f i) (f j)

