import Boundless.Problems.Curated.DolloOneMaximalForbidden

namespace BR.DolloAux

open Boundless.Problems.Curated.DolloOneMaximalForbidden

/-- Abstract core of the cycle argument: laminar `A`, `B` with `N(x) = A x \ B x`. -/
theorem core {σ κ : Type} (A B : κ → Finset σ)
    (hAA : ∀ x y s, s ∈ A x → s ∈ A y → A x ⊆ A y ∨ A y ⊆ A x)
    (hAB : ∀ x y s, s ∈ A x → s ∈ B y → A x ⊆ B y ∨ B y ⊆ A x)
    (hBB : ∀ x y s, s ∈ B x → s ∈ B y → B x ⊆ B y ∨ B y ⊆ B x)
    (ca cb cc : κ) (sa sb sc sd : σ)
    (hAab : A ca ⊆ A cb) (hAcb : A cc ⊆ A cb)
    (e1 : sa ∈ A ca ∧ sa ∉ B ca) (e2 : sb ∈ A ca ∧ sb ∉ B ca)
    (e3 : sb ∈ A cb ∧ sb ∉ B cb) (e4 : sc ∈ A cb ∧ sc ∉ B cb)
    (e5 : sc ∈ A cc ∧ sc ∉ B cc) (e6 : sd ∈ A cc ∧ sd ∉ B cc)
    (n1 : ¬ (sa ∈ A cb ∧ sa ∉ B cb)) (n2 : ¬ (sd ∈ A cb ∧ sd ∉ B cb))
    (n3 : ¬ (sb ∈ A cc ∧ sb ∉ B cc)) (n4 : ¬ (sa ∈ A cc ∧ sa ∉ B cc))
    (n5 : ¬ (sc ∈ A ca ∧ sc ∉ B ca)) (n6 : ¬ (sd ∈ A ca ∧ sd ∉ B ca)) : False := by
  have hB : ∀ s x, s ∈ A x → ¬ (s ∈ A x ∧ s ∉ B x) → s ∈ B x := by
    intro s x h1 h2
    by_contra h3
    exact h2 ⟨h1, h3⟩
  have haBb : sa ∈ B cb := hB sa cb (hAab e1.1) n1
  have hdBb : sd ∈ B cb := hB sd cb (hAcb e6.1) n2
  have hBba : B cb ⊆ A ca := by
    rcases hAB ca cb sa e1.1 haBb with h | h
    · exact absurd (h e2.1) e3.2
    · exact h
  have hBbc : B cb ⊆ A cc := by
    rcases hAB cc cb sd e6.1 hdBb with h | h
    · exact absurd (h e5.1) e4.2
    · exact h
  rcases hAA ca cc sd (hBba hdBb) e6.1 with h | h
  · have hb : sb ∈ B cc := hB sb cc (h e2.1) n3
    have ha : sa ∈ B cc := hB sa cc (hBbc haBb) n4
    rcases hBB cc cb sa ha haBb with h' | h'
    · exact e3.2 (h' hb)
    · exact e6.2 (h' hdBb)
  · have hc : sc ∈ B ca := hB sc ca (h e5.1) n5
    have hd : sd ∈ B ca := hB sd ca (hBba hdBb) n6
    rcases hBB ca cb sd hd hdBb with h' | h'
    · exact e4.2 (h' hc)
    · exact e1.2 (h' haBb)

open Classical in
/-- Species lying in the subtree of an optional node. -/
noncomputable def SubO {nS nC : ℕ} {G : SpeciesCharacterGraph nS nC} (R : Dollo1Realization G)
    (o : Option (Fin R.numNodes)) : Finset (Fin nS) :=
  Finset.univ.filter (fun s => ∃ w, o = some w ∧ ∃ n, R.parent^[n] (R.speciesNode s) = w)

theorem mem_SubO {nS nC : ℕ} {G : SpeciesCharacterGraph nS nC} (R : Dollo1Realization G)
    (o : Option (Fin R.numNodes)) (s : Fin nS) :
    s ∈ SubO R o ↔ ∃ w, o = some w ∧ ∃ n, R.parent^[n] (R.speciesNode s) = w := by
  unfold SubO
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem lam {nS nC : ℕ} {G : SpeciesCharacterGraph nS nC} (R : Dollo1Realization G)
    (o1 o2 : Option (Fin R.numNodes)) (s : Fin nS) (h1 : s ∈ SubO R o1) (h2 : s ∈ SubO R o2) :
    SubO R o1 ⊆ SubO R o2 ∨ SubO R o2 ⊆ SubO R o1 := by
  rw [mem_SubO] at h1 h2
  obtain ⟨w1, rfl, n1, hn1⟩ := h1
  obtain ⟨w2, rfl, n2, hn2⟩ := h2
  rcases le_total n1 n2 with h | h
  · left
    intro t ht
    rw [mem_SubO] at ht ⊢
    obtain ⟨w, hw, m, hm⟩ := ht
    cases hw
    refine ⟨w2, rfl, (n2 - n1) + m, ?_⟩
    rw [Function.iterate_add_apply, hm, ← hn1, ← Function.iterate_add_apply,
      Nat.sub_add_cancel h, hn2]
  · right
    intro t ht
    rw [mem_SubO] at ht ⊢
    obtain ⟨w, hw, m, hm⟩ := ht
    cases hw
    refine ⟨w1, rfl, (n1 - n2) + m, ?_⟩
    rw [Function.iterate_add_apply, hm, ← hn2, ← Function.iterate_add_apply,
      Nat.sub_add_cancel h, hn1]

theorem realizes_iff {nS nC : ℕ} {G : SpeciesCharacterGraph nS nC} (R : Dollo1Realization G)
    (s : Fin nS) (c : Fin nC) :
    G.edge s c = true ↔ (s ∈ SubO R (some (R.gainNode c)) ∧ s ∉ SubO R (R.lossNode c)) := by
  rw [R.hRealizes, mem_SubO, mem_SubO]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨_, rfl, h1⟩, ?_⟩
    rintro ⟨w, hw, hw2⟩
    exact h2 w hw hw2
  · rintro ⟨⟨w, hw, hw2⟩, h2⟩
    cases hw
    exact ⟨hw2, fun w' hw' hw'' => h2 ⟨w', hw', hw''⟩⟩

/-- Cyclic successor on `0..k-1`. -/
def nx (k n : ℕ) : ℕ := if n + 1 = k then 0 else n + 1

theorem nx_key (k : ℕ) (hk : 4 ≤ k) (x y : ℕ) (hx : x < k) (hy : y < k)
    (h1 : x = y ∨ x = nx k y) (h2 : nx k x = y ∨ nx k x = nx k y) : x = y := by
  unfold nx at h1 h2
  by_cases hX : x + 1 = k <;> by_cases hY : y + 1 = k <;>
    simp only [hX, hY, ite_true, ite_false] at h1 h2 <;> omega

theorem nx_of (k n m : ℕ) (h : n + 1 ≠ k) (h2 : m = n + 1) : nx k n = m := by
  unfold nx
  simp only [h, ite_false, h2]

theorem nx_last (k n : ℕ) (h : n + 1 = k) : nx k n = 0 := by
  unfold nx
  simp only [h, ite_true]

theorem cyc_idx (k i : ℕ) (hk : 4 ≤ k) (hi : i < k) : ∃ a c d : ℕ, a < k ∧ c < k ∧ d < k ∧
    nx k a = i ∧ nx k i = c ∧ nx k c = d ∧
    a ≠ i ∧ a ≠ c ∧ a ≠ d ∧ i ≠ c ∧ i ≠ d ∧ c ≠ d := by
  rcases (show i = 0 ∨ (0 < i ∧ i + 2 < k) ∨ i + 2 = k ∨ i + 1 = k by omega) with h | h | h | h
  · refine ⟨k - 1, 1, 2, by omega, by omega, by omega, by rw [nx_last k _ (by omega), h],
      nx_of k _ _ (by omega) (by omega), nx_of k _ _ (by omega) (by omega),
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨i - 1, i + 1, i + 2, by omega, by omega, by omega, nx_of k _ _ (by omega) (by omega),
      nx_of k _ _ (by omega) (by omega), nx_of k _ _ (by omega) (by omega),
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨i - 1, i + 1, 0, by omega, by omega, by omega, nx_of k _ _ (by omega) (by omega),
      nx_of k _ _ (by omega) (by omega), nx_last k _ (by omega),
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨i - 1, 0, 1, by omega, by omega, by omega, nx_of k _ _ (by omega) (by omega),
      nx_last k _ h, nx_of k _ _ (by omega) (by omega),
      by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The cycle graph: character `i` is carried by species `i` and `i+1 mod k`. -/
def cyc (k : ℕ) (hk : 4 ≤ k) : SpeciesCharacterGraph k k :=
  ⟨by omega, by omega, fun s c => decide (s.val = c.val ∨ s.val = nx k c.val)⟩

theorem cyc_edge (k : ℕ) (hk : 4 ≤ k) (s c : Fin k) :
    (cyc k hk).edge s c = true ↔ (s.val = c.val ∨ s.val = nx k c.val) := by
  simp [cyc]

theorem cyc_max (k : ℕ) (hk : 4 ≤ k) : IsMaximal (cyc k hk) := by
  intro c1 c2 h
  have h1 := h c1 (by rw [cyc_edge]; left; rfl)
  have h2 : nx k c1.val = c2.val ∨ nx k c1.val = nx k c2.val := by
    have := h ⟨nx k c1.val, by unfold nx; split <;> omega⟩ (by rw [cyc_edge]; right; rfl)
    rw [cyc_edge] at this
    exact this
  rw [cyc_edge] at h1
  have hlt1 := c1.isLt
  have hlt2 := c2.isLt
  have heq : c1.val = c2.val := nx_key k hk _ _ hlt1 hlt2 h1 h2
  intro s hs
  rw [cyc_edge] at hs ⊢
  rw [heq]
  exact hs

theorem exists_min_fin (k : ℕ) (hk : 0 < k) (f : Fin k → ℕ) : ∃ i, ∀ j, f i ≤ f j := by
  by_contra h
  have h' : ∀ i, ∃ j, f j < f i := by
    intro i
    by_contra hi
    exact h ⟨i, fun j => by
      by_contra hj
      exact hi ⟨j, by omega⟩⟩
  have key : ∀ n, ∀ i, n ≤ f i := by
    intro n
    induction n with
    | zero => intro i; omega
    | succ n ih =>
      intro i
      obtain ⟨j, hj⟩ := h' i
      have := ih j
      omega
  have := key (f ⟨0, hk⟩ + 1) ⟨0, hk⟩
  omega

theorem par_iter_le {nS nC : ℕ} {G : SpeciesCharacterGraph nS nC} (R : Dollo1Realization G)
    (n : ℕ) (v : Fin R.numNodes) : (R.parent^[n] v).val ≤ v.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hw : (R.parent (R.parent^[n] v)).val ≤ (R.parent^[n] v).val := by
      by_cases h0 : (R.parent^[n] v).val = 0
      · have he : R.parent^[n] v = ⟨0, by have := R.hNodes; omega⟩ := Fin.ext h0
        rw [he, R.hRoot]
      · exact le_of_lt (R.hParentLt _ h0)
    omega

/-- If two gain-subtrees share a species and `y`'s gain node is no deeper (in index) than
`x`'s, then `x`'s subtree is contained in `y`'s. -/
theorem min_sub {nS nC : ℕ} {G : SpeciesCharacterGraph nS nC} (R : Dollo1Realization G)
    (x y : Fin nC) (s : Fin nS) (hx : s ∈ SubO R (some (R.gainNode x)))
    (hy : s ∈ SubO R (some (R.gainNode y))) (hmin : (R.gainNode y).val ≤ (R.gainNode x).val) :
    SubO R (some (R.gainNode x)) ⊆ SubO R (some (R.gainNode y)) := by
  rw [mem_SubO] at hx hy
  obtain ⟨w1, hw1, n1, hn1⟩ := hx
  obtain ⟨w2, hw2, n2, hn2⟩ := hy
  cases hw1
  cases hw2
  rcases le_total n1 n2 with h | h
  · intro t ht
    rw [mem_SubO] at ht ⊢
    obtain ⟨w, hw, m, hm⟩ := ht
    cases hw
    refine ⟨_, rfl, (n2 - n1) + m, ?_⟩
    rw [Function.iterate_add_apply, hm, ← hn1, ← Function.iterate_add_apply,
      Nat.sub_add_cancel h, hn2]
  · have hle := par_iter_le R (n1 - n2) (R.gainNode y)
    rw [← hn2, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hn1] at hle
    have heq : R.gainNode x = R.gainNode y := Fin.ext (by omega)
    rw [heq]

theorem inj_le : ∀ (n m : ℕ) (g : Fin n → Fin m), Function.Injective g → n ≤ m := by
  intro n
  induction n with
  | zero => intro m g hg; omega
  | succ n ih =>
    intro m g hg
    have ht := (g (Fin.last n)).isLt
    let t := (g (Fin.last n)).val
    have hne : ∀ i : Fin n, (g i.castSucc).val ≠ t := by
      intro i h
      have := hg (Fin.ext h)
      have := congrArg Fin.val this
      simp at this
      omega
    let g' : Fin n → Fin (m - 1) := fun i =>
      ⟨if (g i.castSucc).val < t then (g i.castSucc).val else (g i.castSucc).val - 1, by
        have := (g i.castSucc).isLt
        have := hne i
        split <;> omega⟩
    have hg' : Function.Injective g' := by
      intro i j hij
      have h := congrArg Fin.val hij
      simp only [g'] at h
      have hi := hne i
      have hj := hne j
      have : (g i.castSucc).val = (g j.castSucc).val := by
        split_ifs at h <;> omega
      have := hg (Fin.ext this)
      exact Fin.castSucc_injective n this
    have := ih (m - 1) g' hg'
    omega

theorem cyc_not (k : ℕ) (hk : 4 ≤ k) : ¬ Nonempty (Dollo1Realization (cyc k hk)) := by
  rintro ⟨R⟩
  obtain ⟨i, hi⟩ := exists_min_fin k (by omega) (fun x => (R.gainNode x).val)
  have hilt := i.isLt
  obtain ⟨av, cv, dv, ha, hc, hd, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ :=
    cyc_idx k i.val hk hilt
  obtain ⟨a, rfl⟩ : ∃ a : Fin k, a.val = av := ⟨⟨av, ha⟩, rfl⟩
  obtain ⟨c, rfl⟩ : ∃ c : Fin k, c.val = cv := ⟨⟨cv, hc⟩, rfl⟩
  obtain ⟨d, rfl⟩ : ∃ d : Fin k, d.val = dv := ⟨⟨dv, hd⟩, rfl⟩
  have E : ∀ s x, (s.val = x.val ∨ s.val = nx k x.val) →
      (s ∈ SubO R (some (R.gainNode x)) ∧ s ∉ SubO R (R.lossNode x)) := by
    intro s x hsx
    exact (realizes_iff R s x).1 ((cyc_edge k hk s x).2 hsx)
  have NE : ∀ s x, ¬ (s.val = x.val ∨ s.val = nx k x.val) →
      ¬ (s ∈ SubO R (some (R.gainNode x)) ∧ s ∉ SubO R (R.lossNode x)) := by
    intro s x hsx h
    exact hsx ((cyc_edge k hk s x).1 ((realizes_iff R s x).2 h))
  refine core (fun x => SubO R (some (R.gainNode x))) (fun x => SubO R (R.lossNode x))
    (fun x y s h1 h2 => lam R _ _ s h1 h2) (fun x y s h1 h2 => lam R _ _ s h1 h2)
    (fun x y s h1 h2 => lam R _ _ s h1 h2) a i c a i c d
    (min_sub R a i i (E _ _ ?_).1 (E _ _ ?_).1 (hi a)) (min_sub R c i c (E _ _ ?_).1 (E _ _ ?_).1 (hi c))
    (E _ _ ?_) (E _ _ ?_) (E _ _ ?_) (E _ _ ?_) (E _ _ ?_) (E _ _ ?_)
    (NE _ _ ?_) (NE _ _ ?_) (NE _ _ ?_) (NE _ _ ?_) (NE _ _ ?_) (NE _ _ ?_) <;>
  · omega

/-- The path graph: species `0..k`, character `t` carried by species `t` and `t+1`. -/
def path (k : ℕ) (hk : 4 ≤ k) : SpeciesCharacterGraph (k + 1) k :=
  ⟨by omega, by omega, fun s c => decide (s.val = c.val ∨ s.val = c.val + 1)⟩

theorem path_edge (k : ℕ) (hk : 4 ≤ k) (s : Fin (k + 1)) (c : Fin k) :
    (path k hk).edge s c = true ↔ (s.val = c.val ∨ s.val = c.val + 1) := by
  simp [path]

theorem path_max (k : ℕ) (hk : 4 ≤ k) : IsMaximal (path k hk) := by
  intro c1 c2 h
  have h1 := h ⟨c1.val, by omega⟩ (by rw [path_edge]; left; rfl)
  have h2 := h ⟨c1.val + 1, by omega⟩ (by rw [path_edge]; right; rfl)
  rw [path_edge] at h1 h2
  have heq : c1.val = c2.val := by
    simp only at h1 h2
    omega
  intro s hs
  rw [path_edge] at hs ⊢
  rw [heq]
  exact hs

/-- Parent map of a chain `0 ← 1 ← 2 ← ...`. -/
def chainPar (m : ℕ) (v : Fin m) : Fin m := ⟨v.val - 1, by have := v.isLt; omega⟩

theorem chain_iter (m : ℕ) (n : ℕ) (v : Fin m) : ((chainPar m)^[n] v).val = v.val - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [chainPar, ih]
    omega

theorem chain_anc (m : ℕ) (u v : Fin m) : (∃ n, (chainPar m)^[n] v = u) ↔ u.val ≤ v.val := by
  constructor
  · rintro ⟨n, hn⟩
    have := congrArg Fin.val hn
    rw [chain_iter] at this
    omega
  · intro h
    refine ⟨v.val - u.val, Fin.ext ?_⟩
    rw [chain_iter]
    omega

/-- The chain realization of the path graph. -/
def pathR (k : ℕ) (hk : 4 ≤ k) : Dollo1Realization (path k hk) where
  numNodes := k + 2
  hNodes := by omega
  parent := chainPar (k + 2)
  hRoot := rfl
  hParentLt := by
    intro v hv
    simp only [chainPar]
    omega
  speciesNode s := ⟨s.val, by omega⟩
  gainNode c := ⟨c.val, by omega⟩
  lossNode c := some ⟨c.val + 2, by omega⟩
  hLossBelowGain := by
    intro c w hw
    cases hw
    refine ⟨(chain_anc _ _ _).2 (by simp only; omega), ?_⟩
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  hRealizes := by
    intro s c
    rw [path_edge, chain_anc]
    constructor
    · intro h
      refine ⟨by simp only; omega, ?_⟩
      intro w hw
      cases hw
      rw [chain_anc]
      simp only
      omega
    · rintro ⟨h1, h2⟩
      have h3 := h2 _ rfl
      rw [chain_anc] at h3
      simp only at h1 h3
      omega

/-- Rotation `x ↦ x - j mod k`. -/
def rot (k j x : ℕ) : ℕ := if j ≤ x then x - j else x + k - j

theorem rot_lt (k j x : ℕ) (hj : j < k) (hx : x < k) : rot k j x < k := by
  unfold rot
  split <;> omega

theorem le_sum_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons, List.sum_cons] at h ⊢
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

/-- A copy of a pattern in the cycle that misses species `j` transfers to the path. -/
theorem transfer {s₁ c₁ : ℕ} (H : SpeciesCharacterGraph s₁ c₁) (k : ℕ) (hk : 4 ≤ k)
    (fS : Fin s₁ → Fin k) (fC : Fin c₁ → Fin k) (hfS : Function.Injective fS)
    (hfC : Function.Injective fC) (hcopy : ∀ s c, (cyc k hk).edge (fS s) (fC c) = H.edge s c)
    (j : Fin k) (hj : ∀ s, fS s ≠ j) : HasInducedCopy H (path k hk) := by
  have hjlt := j.isLt
  refine ⟨fun s => ⟨rot k j.val (fS s).val, by have := rot_lt k j.val (fS s).val hjlt (fS s).isLt; omega⟩,
    fun c => ⟨rot k j.val (fC c).val, rot_lt k j.val (fC c).val hjlt (fC c).isLt⟩, ?_, ?_, ?_⟩
  · intro x y hxy
    apply hfS
    apply Fin.ext
    have h := congrArg Fin.val hxy
    have := (fS x).isLt
    have := (fS y).isLt
    simp only [rot] at h
    split_ifs at h <;> omega
  · intro x y hxy
    apply hfC
    apply Fin.ext
    have h := congrArg Fin.val hxy
    have := (fC x).isLt
    have := (fC y).isLt
    simp only [rot] at h
    split_ifs at h <;> omega
  · intro s c
    rw [← hcopy s c]
    have hne : (fS s).val ≠ j.val := fun h => hj s (Fin.ext h)
    have := (fS s).isLt
    have := (fC c).isLt
    rw [Bool.eq_iff_iff, path_edge, cyc_edge]
    simp only [rot, nx]
    split_ifs <;> omega

end BR.DolloAux

open Boundless.Problems.Curated.DolloOneMaximalForbidden in
theorem BR.solution : ¬ Boundless.Problems.Curated.DolloOneMaximalForbidden.Goal := by
  rintro ⟨F, hF⟩
  have hk : 4 ≤ (F.map (fun p => p.1.1)).sum + 4 := by omega
  obtain ⟨pat, hpat, fS, fC, hfS, hfC, hcopy⟩ :
      ∃ pat ∈ F, HasInducedCopy pat.2 (BR.DolloAux.cyc _ hk) := by
    by_contra hno
    exact BR.DolloAux.cyc_not _ hk ((hF _ _ _ (BR.DolloAux.cyc_max _ hk)).2
      (fun pat hp hc => hno ⟨pat, hp, hc⟩))
  have hle : pat.1.1 ≤ (F.map (fun p => p.1.1)).sum :=
    BR.DolloAux.le_sum_of_mem (List.mem_map_of_mem hpat)
  have hj : ∃ j, ∀ s, fS s ≠ j := by
    by_contra hcon
    have hsurj : ∀ j, ∃ s, fS s = j := fun j => by
      by_contra h
      exact hcon ⟨j, fun s hs => h ⟨s, hs⟩⟩
    choose g hg using hsurj
    have := BR.DolloAux.inj_le _ _ g (fun x y hxy => by rw [← hg x, ← hg y, hxy])
    omega
  obtain ⟨j, hj⟩ := hj
  exact (hF _ _ _ (BR.DolloAux.path_max _ hk)).1 ⟨BR.DolloAux.pathR _ hk⟩ pat hpat
    (BR.DolloAux.transfer pat.2 _ hk fS fC hfS hfC hcopy j hj)
