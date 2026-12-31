import Boundless.Problems.Curated.MainDegreeK1LowerBoundConjectureForMinima
import Mathlib.Combinatorics.Hall.Basic

open DriveCurated.Batch233.TC1190

namespace BRCE

section Generic

variable {n : Nat}

/-- Boolean walk checker. -/
def walkB (H : DriveCurated.Batch233.TC1190.SimpleGraph n) : List (Fin n) → Fin n → Fin n → Bool
  | [], _, _ => false
  | [x], u, v => decide (x = u) && decide (x = v)
  | x :: y :: rest, u, v => decide (x = u) && H.adj x y && walkB H (y :: rest) y v

theorem walkB_sound (H : DriveCurated.Batch233.TC1190.SimpleGraph n) :
    ∀ (l : List (Fin n)) (u v : Fin n), walkB H l u v = true → IsWalk H l u v
  | [], _, _, h => by simp [walkB] at h
  | [x], u, v, h => by simp [walkB] at h; exact h
  | x :: y :: rest, u, v, h => by
      simp only [walkB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, walkB_sound H (y :: rest) y v h.2⟩

theorem match_share {H : DriveCurated.Batch233.TC1190.SimpleGraph n} {P : List (Fin n × Fin n)}
    (hP : IsMatching H P) {i j : Nat} (hi : i < P.length) (hj : j < P.length)
    (hs : P[i].1 = P[j].1 ∨ P[i].1 = P[j].2 ∨ P[i].2 = P[j].1 ∨ P[i].2 = P[j].2) : i = j := by
  by_contra hne
  have := hP.2 ⟨i, hi⟩ ⟨j, hj⟩ (by intro h; exact hne (congrArg Fin.val h))
  simp only [Fin.getElem_fin] at this
  rcases hs with h | h | h | h
  · exact this.1 h
  · exact this.2.1 h
  · exact this.2.2.1 h
  · exact this.2.2.2 h

theorem match_lt {H : DriveCurated.Batch233.TC1190.SimpleGraph n} {P : List (Fin n × Fin n)}
    (hP : IsMatching H P) (i : Nat) (hi : i < P.length) : (P[i].1).val < (P[i].2).val :=
  (hP.1 _ (List.getElem_mem hi)).1

/-- Slot map of a matching. -/
def slot (P : List (Fin n × Fin n)) (x : Fin P.length × Bool) : Fin n :=
  if x.2 then (P[x.1.val]'x.1.isLt).1 else (P[x.1.val]'x.1.isLt).2

theorem slot_inj {H : DriveCurated.Batch233.TC1190.SimpleGraph n} {P : List (Fin n × Fin n)}
    (hP : IsMatching H P) : Function.Injective (slot P) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hij : i.val = j.val := by
    apply match_share hP i.isLt j.isLt
    cases b <;> cases c <;> simp only [slot, Bool.false_eq_true, ↓reduceIte] at h <;> simp [h]
  have hij' : i = j := Fin.ext hij
  subst hij'
  have hl := match_lt hP i.val i.isLt
  cases b <;> cases c <;> simp only [slot, Bool.false_eq_true, ↓reduceIte] at h
  · rfl
  · exfalso; rw [h] at hl; exact lt_irrefl _ hl
  · exfalso; rw [h] at hl; exact lt_irrefl _ hl
  · rfl

/-- A perfect matching covers every vertex. -/
theorem pm_cover {H : DriveCurated.Batch233.TC1190.SimpleGraph n} {P : List (Fin n × Fin n)}
    (hP : IsPerfectMatching H P) (x : Fin n) :
    ∃ i, ∃ hi : i < P.length, P[i].1 = x ∨ P[i].2 = x := by
  have hb : Function.Bijective (slot P) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨slot_inj hP.1, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have := hP.2; omega
  obtain ⟨⟨i, b⟩, hx⟩ := hb.2 x
  refine ⟨i.val, i.isLt, ?_⟩
  cases b <;> simp only [slot, Bool.false_eq_true, ↓reduceIte] at hx
  · exact Or.inr hx
  · exact Or.inl hx

/-- Endpoints of a list of edges. -/
def ends (M : List (Fin n × Fin n)) : List (Fin n) := M.flatMap (fun e => [e.1, e.2])

theorem mem_ends {M : List (Fin n × Fin n)} {y : Fin n} :
    y ∈ ends M ↔ ∃ e ∈ M, e.1 = y ∨ e.2 = y := by
  simp only [ends, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, h, hy⟩; exact ⟨e, h, by rcases hy with rfl | rfl <;> simp⟩
  · rintro ⟨e, h, hy⟩; exact ⟨e, h, by rcases hy with h' | h' <;> simp [h']⟩

/-- Hall-type obstruction: no perfect matching contains `M`. -/
theorem obstruct (H : DriveCurated.Batch233.TC1190.SimpleGraph n) (M : List (Fin n × Fin n))
    (X Y : List (Fin n)) (hXd : X.Nodup) (hXM : ∀ x ∈ X, x ∉ ends M)
    (hN : ∀ x ∈ X, ∀ y : Fin n, H.adj x y = true → y ∈ Y ∨ y ∈ ends M)
    (hc : Y.length < X.length) :
    ¬ ∃ P, IsPerfectMatching H P ∧ ∀ e ∈ M, e ∈ P := by
  rintro ⟨P, hP, hMP⟩
  have hpart : ∀ x, x ∈ X → ∃ y, y ∈ Y ∧ ∃ i, ∃ hi : i < P.length,
      (P[i].1 = x ∧ P[i].2 = y) ∨ (P[i].2 = x ∧ P[i].1 = y) := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := pm_cover hP x
    have hadj : H.adj P[i].1 P[i].2 = true := (hP.1.1 _ (List.getElem_mem hi)).2
    obtain ⟨y, hxy⟩ : ∃ y, (P[i].1 = x ∧ P[i].2 = y) ∨ (P[i].2 = x ∧ P[i].1 = y) := by
      rcases hix with h | h
      · exact ⟨P[i].2, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨P[i].1, Or.inr ⟨h, rfl⟩⟩
    have hay : H.adj x y = true := by
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hadj
      · rw [← h1, ← h2, H.symm]; exact hadj
    rcases hN x hx y hay with hy | hy
    · exact ⟨y, hy, i, hi, hxy⟩
    · exfalso
      obtain ⟨e, heM, he⟩ := mem_ends.mp hy
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (hMP e heM)
      have hij : i = j := by
        apply match_share hP.1 hi hj
        rw [hje]
        rcases hxy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rcases he with h3 | h3
        · right; right; left; rw [h2, h3]
        · right; right; right; rw [h2, h3]
        · left; rw [h2, h3]
        · right; left; rw [h2, h3]
      subst hij
      apply hXM x hx
      apply mem_ends.mpr
      refine ⟨e, heM, ?_⟩
      rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩
      · left; rw [← hje, h1]
      · right; rw [← hje, h1]
  classical
  choose! f hf using hpart
  have hinj : Set.InjOn f (X.toFinset : Set (Fin n)) := by
    intro a ha b hb hab
    rw [List.coe_toFinset] at ha hb
    have ha : a ∈ X := ha
    have hb : b ∈ X := hb
    obtain ⟨_, i, hi, hga⟩ := hf a ha
    obtain ⟨_, j, hj, hgb⟩ := hf b hb
    have hij : i = j := by
      apply match_share hP.1 hi hj
      rcases hga with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rcases hgb with ⟨_, h4⟩ | ⟨_, h4⟩
      · right; right; right; rw [h2, h4, hab]
      · right; right; left; rw [h2, h4, hab]
      · right; left; rw [h2, h4, hab]
      · left; rw [h2, h4, hab]
    subst hij
    have hl := match_lt hP.1 i hi
    rcases hga with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hgb with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact h1.symm.trans h3
    · exfalso; rw [h4, h2, hab] at hl; exact lt_irrefl _ hl
    · exfalso; rw [h2, h4, hab] at hl; exact lt_irrefl _ hl
    · exact h1.symm.trans h3
  have hcard := Finset.card_le_card_of_injOn f (s := X.toFinset) (t := Y.toFinset)
    (fun a ha => by
      rw [Finset.mem_coe, List.mem_toFinset] at ha
      rw [Finset.mem_coe, List.mem_toFinset]
      exact (hf a ha).1) hinj
  rw [List.toFinset_card_of_nodup hXd] at hcard
  have := List.toFinset_card_le Y
  omega


/-- Pairwise disjointness test for two edges. -/
def disjB (e f : Fin n × Fin n) : Bool :=
  decide (e.1 ≠ f.1) && decide (e.1 ≠ f.2) && decide (e.2 ≠ f.1) && decide (e.2 ≠ f.2)

def pw : List (Fin n × Fin n) → Bool
  | [] => true
  | e :: rest => rest.all (disjB e) && pw rest

/-- The four-way disjointness relation. -/
def D4 (e f : Fin n × Fin n) : Prop := e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

theorem pw_pairwise : ∀ P : List (Fin n × Fin n), pw P = true → P.Pairwise D4
  | [], _ => List.Pairwise.nil
  | e :: rest, h => by
      simp only [pw, Bool.and_eq_true, List.all_eq_true] at h
      refine List.Pairwise.cons (fun f hf => ?_) (pw_pairwise rest h.2)
      have := h.1 f hf
      simp only [disjB, Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem matching_of_pairwise {H : DriveCurated.Batch233.TC1190.SimpleGraph n}
    {P : List (Fin n × Fin n)} (hv : ∀ e ∈ P, e.1.val < e.2.val ∧ H.adj e.1 e.2 = true)
    (hp : P.Pairwise D4) : IsMatching H P := by
  have hpair := List.pairwise_iff_getElem.mp hp
  refine ⟨hv, fun i j hij => ?_⟩
  simp only [Fin.getElem_fin]
  rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hlt
  · exact hpair i j i.isLt j.isLt hlt
  · obtain ⟨h1, h2, h3, h4⟩ := hpair j i j.isLt i.isLt hlt
    exact ⟨fun h => h1 h.symm, fun h => h3 h.symm, fun h => h2 h.symm, fun h => h4 h.symm⟩

theorem pairwise_of_matching {H : DriveCurated.Batch233.TC1190.SimpleGraph n}
    {P : List (Fin n × Fin n)} (hP : IsMatching H P) : P.Pairwise D4 := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := hP.2 ⟨i, hi⟩ ⟨j, hj⟩ (by intro h; have := congrArg Fin.val h; simp at this; omega)
  simp only [Fin.getElem_fin] at this
  exact this

/-- Boolean matching validity test. -/
def validB (H : DriveCurated.Batch233.TC1190.SimpleGraph n) (M : List (Fin n × Fin n)) : Bool :=
  M.all (fun e => decide (e.1.val < e.2.val) && H.adj e.1 e.2) && pw M

theorem validB_sound (H : DriveCurated.Batch233.TC1190.SimpleGraph n) (M : List (Fin n × Fin n))
    (h : validB H M = true) : IsMatching H M := by
  simp only [validB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact matching_of_pairwise (fun e he => h.1 e he) (pw_pairwise M h.2)

end Generic

/-! ### The counterexample graph (k = 3, n = 18) -/

def adjMask : List Nat := [43520, 78336, 46080, 168448, 224256, 45568, 53760, 216064, 216064, 107, 404, 401, 110, 55, 464, 109, 402, 408]
def toRootTab : List (List Nat) := [[0], [1, 9, 0], [2, 13, 0], [3, 9, 0], [4, 11, 0], [5, 9, 0], [6, 9, 0], [7, 11, 0], [8, 11, 0], [9, 0], [10, 4, 11, 0], [11, 0], [12, 1, 9, 0], [13, 0], [14, 6, 9, 0], [15, 0], [16, 1, 9, 0], [17, 3, 9, 0]]
def certTab : List ((Nat × Nat) × List (Nat × Nat) × List Nat × List Nat) := [
  ((0, 9), [(1, 13), (2, 15), (4, 11)], [0], []),
  ((0, 11), [(1, 9), (2, 13), (3, 15)], [0], []),
  ((0, 13), [(1, 9), (2, 15), (4, 11)], [0], []),
  ((0, 15), [(1, 9), (2, 13), (4, 11)], [0], []),
  ((1, 9), [(0, 13), (2, 12), (4, 16)], [1], []),
  ((1, 12), [(0, 9), (2, 13), (4, 16)], [1], []),
  ((1, 13), [(0, 9), (2, 12), (4, 16)], [1], []),
  ((1, 16), [(0, 9), (2, 12), (4, 13)], [1], []),
  ((2, 10), [(0, 13), (1, 12), (3, 15)], [2], []),
  ((2, 12), [(0, 13), (3, 15), (4, 10)], [2], []),
  ((2, 13), [(0, 15), (1, 12), (4, 10)], [2], []),
  ((2, 15), [(0, 13), (1, 12), (4, 10)], [2], []),
  ((3, 9), [(0, 15), (1, 12), (4, 17)], [3], []),
  ((3, 12), [(0, 9), (2, 15), (4, 17)], [3], []),
  ((3, 15), [(0, 9), (1, 12), (4, 17)], [3], []),
  ((3, 17), [(0, 9), (1, 12), (2, 15)], [3], []),
  ((4, 10), [(2, 12), (7, 11), (8, 14)], [10], []),
  ((4, 11), [(0, 9), (7, 10), (8, 14)], [11], []),
  ((4, 13), [(0, 11), (1, 16), (2, 10)], [4, 7, 8], [14, 17]),
  ((4, 14), [(6, 9), (7, 10), (8, 11)], [14], []),
  ((4, 16), [(1, 9), (7, 10), (8, 11)], [16], []),
  ((4, 17), [(3, 9), (7, 10), (8, 11)], [17], []),
  ((5, 9), [(0, 13), (1, 12), (2, 15)], [5], []),
  ((5, 12), [(0, 9), (1, 13), (2, 15)], [5], []),
  ((5, 13), [(0, 9), (1, 12), (2, 15)], [5], []),
  ((5, 15), [(0, 9), (1, 12), (2, 13)], [5], []),
  ((6, 9), [(0, 15), (1, 12), (4, 14)], [6], []),
  ((6, 12), [(0, 9), (2, 15), (4, 14)], [6], []),
  ((6, 14), [(0, 9), (1, 12), (2, 15)], [6], []),
  ((6, 15), [(0, 9), (1, 12), (4, 14)], [6], []),
  ((7, 10), [(2, 12), (4, 11), (8, 14)], [10], []),
  ((7, 11), [(0, 9), (4, 10), (8, 14)], [11], []),
  ((7, 14), [(4, 10), (6, 9), (8, 11)], [14], []),
  ((7, 16), [(1, 9), (4, 10), (8, 11)], [16], []),
  ((7, 17), [(3, 9), (4, 10), (8, 11)], [17], []),
  ((8, 10), [(2, 12), (4, 11), (7, 14)], [10], []),
  ((8, 11), [(0, 9), (4, 10), (7, 14)], [11], []),
  ((8, 14), [(4, 10), (6, 9), (7, 11)], [14], []),
  ((8, 16), [(1, 9), (4, 10), (7, 11)], [16], []),
  ((8, 17), [(3, 9), (4, 10), (7, 11)], [17], [])]

def toF (a : Nat) : Fin 18 := ⟨a % 18, Nat.mod_lt _ (by decide)⟩

def adjB (u v : Fin 18) : Bool := Nat.testBit (adjMask.getD u.val 0) v.val

/-- Rows are vertices `0..8`, columns are vertices `9..17`. -/
def G : DriveCurated.Batch233.TC1190.SimpleGraph 18 where
  adj := adjB
  symm := by decide
  loopless := by decide

theorem G_side : ∀ u v : Fin 18, G.adj u v = true → (u.val < 9 ↔ 9 ≤ v.val) := by decide

theorem G_edges : numEdges G = 40 := by decide

theorem G_V4 : numVertsOfDeg G 4 = 11 := by decide

theorem G_bip : IsBipartite G := ⟨fun v => decide (v.val < 9), by decide⟩

def toRoot (v : Fin 18) : List (Fin 18) := (toRootTab.getD v.val []).map toF

def path (u v : Fin 18) : List (Fin 18) := toRoot u ++ (toRoot v).reverse.drop 1

theorem G_paths : ∀ u v : Fin 18, walkB G (path u v) u v = true := by decide

theorem G_conn : IsConnected G := fun u v => ⟨path u v, walkB_sound G _ u v (G_paths u v)⟩

def rowsList : List (Fin 18) := (List.finRange 18).filter (fun r => decide (r.val < 9))

def nbrList (L : List (Fin 18)) : List (Fin 18) :=
  (List.finRange 18).filter (fun c => L.any (fun r => G.adj r c))

/-- Plummer's condition, checked over all row subsets (as sublists). -/
def plummerB : Bool :=
  rowsList.sublists.all (fun L => L.isEmpty || decide (6 < L.length) ||
    decide (L.length + 3 ≤ (nbrList L).length))

set_option maxRecDepth 100000 in
theorem plummerB_true : plummerB = true := by decide +kernel

theorem G_ext (M : List (Fin 18 × Fin 18)) (hM : IsMatching G M) (hlen : M.length = 3) :
    ∃ P, IsPerfectMatching G P ∧ ∀ e ∈ M, e ∈ P := by
  classical
  have hside : ∀ e ∈ M, e.1.val < 9 ∧ 9 ≤ e.2.val := by
    intro e he
    obtain ⟨hlt, hadj⟩ := hM.1 e he
    have := G_side _ _ hadj
    constructor <;> by_contra hc <;> omega
  have hpw := pairwise_of_matching hM
  let R : Finset (Fin 18) := Finset.univ.filter (fun r => r.val < 9)
  have hRcard : R.card = 9 := by decide
  let MR : Finset (Fin 18) := (M.map Prod.fst).toFinset
  have hMRnd : (M.map Prod.fst).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hpw.imp (fun h => h.1)
  have hMRcard : MR.card = 3 := by
    rw [List.toFinset_card_of_nodup hMRnd, List.length_map, hlen]
  have hMRsub : MR ⊆ R := by
    intro r hr
    simp only [MR, List.mem_toFinset, List.mem_map] at hr
    obtain ⟨e, he, rfl⟩ := hr
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hside e he).1
  let F : Finset (Fin 18) := R \ MR
  have hFcard : F.card = 6 := by
    rw [Finset.card_sdiff_of_subset hMRsub, hRcard, hMRcard]
  let t : F → Finset (Fin 18) := fun x =>
    Finset.univ.filter (fun c => G.adj x.1 c = true ∧ c ∉ ends M)
  let CMF : Finset (Fin 18) := (M.map Prod.snd).toFinset
  have hCMF : CMF.card ≤ 3 := by
    have := List.toFinset_card_le (M.map Prod.snd)
    rw [List.length_map, hlen] at this
    exact this
  have hall : ∀ s : Finset F, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases Finset.eq_empty_or_nonempty s with hs | hs
    · simp [hs]
    let S : Finset (Fin 18) := s.map (Function.Embedding.subtype _)
    have hScard : S.card = s.card := Finset.card_map _
    have hSF : S ⊆ F := by
      intro r hr
      simp only [S, Finset.mem_map, Function.Embedding.coe_subtype] at hr
      obtain ⟨x, _, rfl⟩ := hr
      exact x.2
    let L := rowsList.filter (fun r => decide (r ∈ S))
    have hLsub : L ∈ rowsList.sublists := List.mem_sublists.mpr (List.filter_sublist)
    have hLnd : L.Nodup := (List.Nodup.filter _ (List.Nodup.filter _ (List.nodup_finRange 18)))
    have hLmem : ∀ r, r ∈ L ↔ r ∈ S := by
      intro r
      simp only [L, rowsList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        have := Finset.mem_sdiff.mp (hSF h)
        simpa [R] using this.1
    have hLlen : L.length = S.card := by
      rw [← List.toFinset_card_of_nodup hLnd]
      congr 1
      ext r
      simp [hLmem]
    have hplum := List.all_eq_true.mp plummerB_true L hLsub
    have hLne : L.isEmpty = false := by
      obtain ⟨x, hx⟩ := hs
      have hxS : x.1 ∈ S := by
        simp only [S, Finset.mem_map, Function.Embedding.coe_subtype]
        exact ⟨x, hx, rfl⟩
      have := (hLmem x.1).mpr hxS
      cases hL : L with
      | nil => rw [hL] at this; simp at this
      | cons _ _ => rfl
    have hL6 : ¬ (6 < L.length) := by
      have := Finset.card_le_card hSF
      omega
    simp only [hLne, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hplum
    have hplum' : L.length + 3 ≤ (nbrList L).length := hplum.resolve_left hL6
    have hNnd : (nbrList L).Nodup := List.Nodup.filter _ (List.nodup_finRange 18)
    have hsub : (nbrList L).toFinset \ CMF ⊆ s.biUnion t := by
      intro c hc
      rw [Finset.mem_sdiff, List.mem_toFinset] at hc
      obtain ⟨hcN, hcC⟩ := hc
      simp only [nbrList, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true] at hcN
      obtain ⟨r, hrL, hrc⟩ := hcN
      have hrS := (hLmem r).mp hrL
      simp only [S, Finset.mem_map, Function.Embedding.coe_subtype] at hrS
      obtain ⟨x, hxs, rfl⟩ := hrS
      rw [Finset.mem_biUnion]
      refine ⟨x, hxs, ?_⟩
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hrc, ?_⟩
      have hxR : x.1.val < 9 := by
        have := Finset.mem_sdiff.mp x.2
        simpa [R] using this.1
      have hc9 : 9 ≤ c.val := (G_side _ _ hrc).mp hxR
      intro hce
      obtain ⟨e, he, hec⟩ := mem_ends.mp hce
      rcases hec with h | h
      · have := (hside e he).1; rw [h] at this; omega
      · apply hcC
        simp only [CMF, List.mem_toFinset, List.mem_map]
        exact ⟨e, he, h⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_le_card_sdiff_add_card (s := (nbrList L).toFinset) (t := CMF)
    rw [List.toFinset_card_of_nodup hNnd] at h2
    omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hfadj : ∀ x : F, G.adj x.1 (f x) = true ∧ f x ∉ ends M := by
    intro x
    have := hft x
    simpa [t] using this
  have hxrow : ∀ x : F, x.1.val < 9 ∧ x.1 ∉ M.map Prod.fst := by
    intro x
    have := Finset.mem_sdiff.mp x.2
    refine ⟨by simpa [R] using this.1, ?_⟩
    intro h
    exact this.2 (List.mem_toFinset.mpr h)
  have hfcol : ∀ x : F, 9 ≤ (f x).val := fun x => (G_side _ _ (hfadj x).1).mp (hxrow x).1
  let Q : List (Fin 18 × Fin 18) := (Finset.univ : Finset F).toList.map (fun x => (x.1, f x))
  refine ⟨M ++ Q, ⟨matching_of_pairwise ?_ ?_, ?_⟩, fun e he => List.mem_append_left _ he⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hM.1 e he
    · simp only [Q, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at he
      obtain ⟨x, rfl⟩ := he
      exact ⟨by have := (hxrow x).1; have := hfcol x; simp only; omega, (hfadj x).1⟩
  · rw [List.pairwise_append]
    refine ⟨hpw, ?_, ?_⟩
    · rw [List.pairwise_map]
      apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
      intro x _ y _ hxy
      have hx1 := (hxrow x).1
      have hy1 := (hxrow y).1
      have hfx := hfcol x
      have hfy := hfcol y
      refine ⟨fun h => hxy (Subtype.ext h), ?_, ?_, fun h => hxy (hfinj h)⟩
      · intro h; simp only at h; rw [h] at hx1; omega
      · intro h; simp only at h; rw [← h] at hy1; omega
    · intro a ha b hb
      simp only [Q, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hb
      obtain ⟨x, rfl⟩ := hb
      have ha1 := (hside a ha).1
      have ha2 := (hside a ha).2
      have hx1 := (hxrow x).1
      have hfx := hfcol x
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h
        apply (hxrow x).2
        simp only at h
        rw [← h]
        exact List.mem_map_of_mem ha
      · intro h; simp only at h; rw [h] at ha1; omega
      · intro h; simp only at h; rw [h] at ha2; omega
      · intro h
        simp only at h
        apply (hfadj x).2
        rw [← h]
        exact mem_ends.mpr ⟨a, ha, Or.inr rfl⟩
  · simp only [List.length_append, hlen, Q, List.length_map, Finset.length_toList, Finset.card_univ,
      Fintype.card_coe, hFcard]

theorem G_kext : IsKExtendable G 3 :=
  ⟨G_conn, ⟨[(0, 13), (1, 9), (2, 15)], validB_sound G _ (by decide), rfl⟩,
    fun M hM hlen => G_ext M hM hlen⟩

def certFor (u v : Fin 18) : List (Fin 18 × Fin 18) × List (Fin 18) × List (Fin 18) :=
  let key : Nat × Nat := if u.val < v.val then (u.val, v.val) else (v.val, u.val)
  match certTab.find? (fun c => c.1 == key) with
  | some (_, M, X, Y) => (M.map (fun e => (toF e.1, toF e.2)), X.map toF, Y.map toF)
  | none => ([], [], [])

def certOK (u v : Fin 18) : Bool :=
  let H := deleteEdge G u v
  let c := certFor u v
  validB H c.1 && (c.1.length == 3) && decide c.2.1.Nodup &&
    c.2.1.all (fun x => !((ends c.1).contains x)) &&
    c.2.1.all (fun x => (List.finRange 18).all (fun y =>
      !(H.adj x y) || c.2.2.contains y || (ends c.1).contains y)) &&
    decide (c.2.2.length < c.2.1.length)

theorem certs_ok : ∀ u v : Fin 18, (!(G.adj u v) || certOK u v) = true := by decide

theorem G_min : ∀ u v : Fin 18, G.adj u v = true → ¬ IsKExtendable (deleteEdge G u v) 3 := by
  intro u v huv hk
  have hc := certs_ok u v
  rw [huv] at hc
  simp only [Bool.not_true, Bool.false_or, certOK, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', List.contains_iff_mem,
    Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hv, hl⟩, hnd⟩, hXM⟩, hN⟩, hlt⟩ := hc
  apply obstruct (deleteEdge G u v) (certFor u v).1 (certFor u v).2.1 (certFor u v).2.2 hnd
  · intro x hx hxe
    have := hXM x hx
    simp at this
    exact this hxe
  · intro x hx y hy
    have := hN x hx y (List.mem_finRange y)
    simpa [List.contains_iff_mem, hy] using this
  · exact hlt
  · exact hk.2.2 _ (validB_sound _ _ hv) hl

end BRCE

open BRCE in
theorem BR.solution : ¬ DriveCurated.Batch233.TC1190.MainDegreeKPlusOneConjecture := by
  intro h
  have := h 18 3 BRCE.G (by decide) (by decide) BRCE.G_bip ⟨BRCE.G_kext, BRCE.G_min⟩
  rw [BRCE.G_edges, BRCE.G_V4] at this
  exact absurd this (by decide)
