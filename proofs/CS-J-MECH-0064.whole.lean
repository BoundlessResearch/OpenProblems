import Boundless.Problems.ReserveLean.W48CrossItemIndependentTemporalEfc

/-
Temporal envy up to a bounded number of goods. For every prefix there is a
single exception list, usable in all comparisons at that prefix. The allowance
depends only on the number of agents. The order of goods is never changed in
the allocation; the release order is used to construct it with full information.
-/

namespace StreamColor
open Finset
noncomputable section
variable {m n : ℕ}

def live (e : Fin m → ℕ) (t : ℕ) : Finset (Fin m) :=
  univ.filter (fun g => g.val < t ∧ t ≤ e g)

def free (key : Fin m → ℕ) (t : ℕ) : Finset (Fin m) :=
  univ.filter (fun g => key g < t)

def plentiful (key : Fin m → ℕ) (e : Fin n → Fin m → ℕ) (A : Fin n → Finset (Fin m))
    (H : Finset (Fin m)) (P : ℕ) : Prop :=
  ∀ (i : Fin n) (t : ℕ), t ≤ m → (free key t).Nonempty → P ≤ ((A i ∩ live (e i) t) ∩ H).card

structure Lists (v : Fin n → Fin m → ℝ) (key : Fin m → ℕ) (e : Fin n → Fin m → ℕ)
    (A : Fin n → Finset (Fin m)) (L : ℕ) : Prop where
  start : ∀ g, g.val ≤ key g
  span : ∀ i g, g.val ≤ e i g ∧ e i g ≤ key g
  size : ∀ t, (live key t).card ≤ L
  disj : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  heavy : ∀ i t, t ≤ m → ∀ g ∈ live (e i) t, ∀ h ∈ free key t, v i h ≤ v i g

def separated (key : Fin m → ℕ) (B : Finset (Finset (Fin m))) : Prop :=
  ∀ b ∈ B, ∀ d ∈ B, b ≠ d → Disjoint b d ∧
    ((∀ g ∈ b, ∀ h ∈ d, key g ≤ key h) ∨ (∀ g ∈ d, ∀ h ∈ b, key g ≤ key h))

def sparse (B : Finset (Finset (Fin m))) (w : Fin m → ℝ) (H : Finset (Fin m)) (s : ℕ) : Prop :=
  ∀ b ∈ B, (∑ g ∈ b ∩ H, w g) ≤ (2 / 2^(s:ℕ)) * ∑ g ∈ b, w g

end
end StreamColor

namespace StreamColor
open Finset

namespace GuardWork
noncomputable section
open scoped Classical

variable {m n : ℕ}

-- Priority in one row. The tie rule only has to be fixed across all times.
private def before (v : Fin m → ℝ) (g h : Fin m) : Prop :=
  v h < v g ∨ (v h = v g ∧ h.val < g.val)

private theorem before_trans {v : Fin m → ℝ} {g h j : Fin m}
    (a : before v g h) (b : before v h j) : before v g j := by
  rcases a with a | ⟨a, ag⟩ <;> rcases b with b | ⟨b, bh⟩
  · exact Or.inl (lt_trans b a)
  · exact Or.inl (b.trans_lt a)
  · exact Or.inl (b.trans_le a.le)
  · exact Or.inr ⟨b.trans a, lt_trans bh ag⟩

private theorem before_total (v : Fin m → ℝ) {g h : Fin m} (hne : g ≠ h) :
    before v g h ∨ before v h g := by
  rcases lt_trichotomy (v h) (v g) with hlt | he | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_or_gt_of_ne (show h.val ≠ g.val from fun h' => hne (Fin.ext h'.symm)) with a | a
    · exact Or.inl (Or.inr ⟨he, a⟩)
    · exact Or.inr (Or.inr ⟨he.symm, a⟩)
  · exact Or.inr (Or.inl hgt)

private def ahead (v : Fin m → ℝ) (t : ℕ) (g : Fin m) : Finset (Fin m) :=
  univ.filter fun h => h.val < t ∧ before v h g

private theorem rank_lt {v : Fin m → ℝ} {t : ℕ} {g h : Fin m}
    (hg : g.val < t) (hgh : before v g h) : (ahead v t g).card < (ahead v t h).card := by
  apply card_lt_card
  refine ssubset_def.mpr ⟨?_, ?_⟩
  · intro j hj
    obtain ⟨hu, ht, hv⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hu, ht, before_trans hv hgh⟩
  · intro hsub
    have hmem : g ∈ ahead v t h := mem_filter.mpr ⟨mem_univ _, hg, hgh⟩
    have hself : before v g g := (mem_filter.mp (hsub hmem)).2.2
    simp [before] at hself

-- The times where the rank is below K form an initial interval. Include
-- the good index itself so an empty membership interval has that endpoint.
private def times (v : Fin m → ℝ) (K : ℕ) (g : Fin m) : Finset ℕ :=
  insert g.val ((range (m + 1)).filter fun t => (ahead v t g).card < K)

private def endpoint (v : Fin m → ℝ) (K : ℕ) (g : Fin m) : ℕ :=
  (times v K g).sup id

private theorem endpoint_start (v : Fin m → ℝ) (K : ℕ) (g : Fin m) :
    g.val ≤ endpoint v K g :=
  le_sup (f := id) (show g.val ∈ times v K g from mem_insert_self _ _)

private theorem mem_live {e : Fin m → ℕ} {g : Fin m} {t : ℕ} :
    g ∈ live e t ↔ g.val < t ∧ t ≤ e g := by
  simp only [live, mem_filter, mem_univ, true_and]

private theorem mem_free {key : Fin m → ℕ} {g : Fin m} {t : ℕ} :
    g ∈ free key t ↔ key g < t := by
  simp only [free, mem_filter, mem_univ, true_and]

private theorem mem_row {v : Fin m → ℝ} {K t : ℕ} {g : Fin m} :
    g ∈ live (endpoint v K) t ↔ g.val < t ∧ t ≤ m ∧ (ahead v t g).card < K := by
  rw [mem_live]
  constructor
  · rintro ⟨hg, ht⟩
    have hn : (times v K g).Nonempty := ⟨g.val, mem_insert_self _ _⟩
    obtain ⟨s, hs, hmax⟩ := (times v K g).exists_mem_eq_sup hn id
    have hts : t ≤ s := ht.trans (show endpoint v K g = s from hmax).le
    rcases mem_insert.mp hs with he | hmem
    · omega
    obtain ⟨hr, hk⟩ := mem_filter.mp hmem
    have hsm := Nat.le_of_lt_succ (mem_range.mp hr)
    refine ⟨hg, hts.trans hsm, lt_of_le_of_lt (card_le_card ?_) hk⟩
    intro h hh
    obtain ⟨hu, hht, hb⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨hu, hht.trans_le hts, hb⟩
  · rintro ⟨hg, ht, hk⟩
    have hm : t ∈ times v K g := mem_insert.mpr (Or.inr
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht), hk⟩))
    exact ⟨hg, le_sup (f := id) hm⟩

private theorem row_cap (v : Fin m → ℝ) (K t : ℕ) :
    (live (endpoint v K) t).card ≤ K := by
  let rank := fun g => (ahead v t g).card
  have h : (live (endpoint v K) t).card ≤ (range K).card := by
    apply card_le_card_of_injOn rank
    · intro g hg
      exact mem_range.mpr (mem_row.mp hg).2.2
    · intro g hg j hj he
      by_contra hne
      rcases before_total v hne with hgj | hjg
      · exact (rank_lt (mem_row.mp hg).1 hgj).ne he
      · exact (rank_lt (mem_row.mp hj).1 hjg).ne he.symm
  exact h.trans (card_range K).le

-- If an arrived good is missing, take a missed good of minimum rank.
-- Every good preceding it belongs to the list, so the list is full.
private theorem row_full {v : Fin m → ℝ} {K t : ℕ} (ht : t ≤ m) {g : Fin m}
    (hg : g.val < t) (hmiss : g ∉ live (endpoint v K) t) :
    K ≤ (live (endpoint v K) t).card := by
  have hex : ∃ k : ℕ, ∃ j : Fin m, j.val < t ∧ j ∉ live (endpoint v K) t ∧
      (ahead v t j).card = k := ⟨_, g, hg, hmiss, rfl⟩
  obtain ⟨j, hj, hm, he⟩ := Nat.find_spec hex
  have hk : K ≤ (ahead v t j).card := le_of_not_gt fun h => hm (mem_row.mpr ⟨hj, ht, h⟩)
  refine hk.trans (card_le_card ?_)
  intro x hx
  obtain ⟨_, hxt, hbj⟩ := mem_filter.mp hx
  by_contra hxm
  exact Nat.find_min hex ((rank_lt hxt hbj).trans_eq he) ⟨x, hxt, hxm, rfl⟩

private def lower (e : Fin n → Fin m → ℕ) (k t : ℕ) : Finset (Fin m) :=
  univ.filter fun g => ∃ j : Fin n, j.val < k ∧ g ∈ live (e j) t

private theorem mem_lower {e : Fin n → Fin m → ℕ} {k t : ℕ} {g : Fin m} :
    g ∈ lower e k t ↔ ∃ j : Fin n, j.val < k ∧ g ∈ live (e j) t := by
  simp only [lower, mem_filter, mem_univ, true_and]

private theorem lower_cap {e : Fin n → Fin m → ℕ} {B : ℕ}
    (hcap : ∀ i t, (live (e i) t).card ≤ B * 2^i.val) (k t : ℕ) (hk : k ≤ n) :
    (lower e k t).card + B ≤ B * 2^k := by
  induction k with
  | zero =>
    have he : lower e 0 t = ∅ := by
      ext g
      simp [mem_lower]
    simp [he]
  | succ k ih =>
    let i : Fin n := ⟨k, hk⟩
    have hsub : lower e (k+1) t ⊆ lower e k t ∪ live (e i) t := by
      intro g hg
      obtain ⟨j, hj, hmem⟩ := mem_lower.mp hg
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
      · exact mem_union.mpr (Or.inl (mem_lower.mpr ⟨j, h, hmem⟩))
      · have he : j = i := Fin.ext h
        exact mem_union.mpr (Or.inr (he ▸ hmem))
    have hc : (live (e i) t).card ≤ B * 2^k := hcap i t
    have hs := (card_le_card hsub).trans (card_union_le _ _)
    have hi := ih (Nat.le_of_succ_le hk)
    rw [pow_succ, ← mul_assoc]
    omega

-- Increase the count inside a single list to exactly P, without replacing
-- the previously chosen goods. The eligible set can overlap those goods.
private theorem top_up {s b c : Finset (Fin m)} {P : ℕ} (hcb : c ⊆ b)
    (hc : P ≤ c.card) (hs : (s ∩ b).card < P) :
    ∃ d ⊆ c, ((s ∪ d) ∩ b).card = P := by
  have hle : (c ∩ s).card ≤ (s ∩ b).card := by
    apply card_le_card
    intro g hg
    obtain ⟨hg1, hg2⟩ := mem_inter.mp hg
    exact mem_inter.mpr ⟨hg2, hcb hg1⟩
  have he := card_sdiff_add_card_inter c s
  have hnum : P - (s ∩ b).card ≤ (c \ s).card := by omega
  obtain ⟨d, hd⟩ := powersetCard_nonempty.mpr hnum
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hd
  have hdc : d ⊆ c := fun _ h => (mem_sdiff.mp (hsub h)).1
  have hdis : Disjoint (s ∩ b) d := by
    exact disjoint_left.mpr fun _ hg hdg => (mem_sdiff.mp (hsub hdg)).2 (mem_inter.mp hg).1
  refine ⟨d, hdc, ?_⟩
  rw [union_inter_distrib_right, inter_eq_left.mpr (hdc.trans hcb), card_union_of_disjoint hdis]
  omega

-- At time k every old selection has endpoint at least k. This suffices
-- for the backwards scan; individual selection times need not be stored.
private theorem scan (e : Fin n → Fin m → ℕ) (i : Fin n) (used : Finset (Fin m))
    (req : ℕ → Prop) (P : ℕ) (hreq : ∀ t, req t → t ≤ m)
    (hav : ∀ t, req t → P ≤ (live (e i) t \ (lower e i.val t ∪ used)).card) :
    ∃ s : Finset (Fin m), Disjoint s used ∧
      (∀ t, req t → P ≤ (s ∩ live (e i) t).card) ∧
      ∀ j : Fin n, j.val < i.val → ∀ u, (s ∩ live (e j) u).card ≤ P := by
  let good (k : ℕ) (s : Finset (Fin m)) : Prop :=
    Disjoint s used ∧ (∀ g ∈ s, k ≤ e i g) ∧
    (∀ t, k ≤ t → req t → P ≤ (s ∩ live (e i) t).card) ∧
    ∀ j : Fin n, j.val < i.val → ∀ u, (s ∩ live (e j) u).card ≤ P
  have hex : ∃ s, good 0 s := by
    refine Nat.decreasingInduction' (motive := fun k => ∃ s, good k s) ?_
      (Nat.zero_le (m+1)) ?_
    · intro k _ _ ih
      obtain ⟨s, hd, he, hcov, hlow⟩ := ih
      by_cases h : req k ∧ (s ∩ live (e i) k).card < P
      · obtain ⟨d, hsub, hcount⟩ := top_up
          (fun _ hg => (mem_sdiff.mp hg).1) (hav k h.1) h.2
        have hstop : ∀ g ∈ s ∪ d, k ≤ e i g := by
          intro g hg
          rcases mem_union.mp hg with hs | hnew
          · exact Nat.le_of_succ_le (he g hs)
          · exact (mem_live.mp (mem_sdiff.mp (hsub hnew)).1).2
        refine ⟨s ∪ d, ?_, hstop, ?_, ?_⟩
        · apply disjoint_left.mpr
          intro g hg hu
          rcases mem_union.mp hg with hs | hnew
          · exact disjoint_left.mp hd hs hu
          · exact (mem_sdiff.mp (hsub hnew)).2 (mem_union.mpr (Or.inr hu))
        · intro t hkt hr
          rcases Nat.eq_or_lt_of_le hkt with htk | htk
          · subst t
            exact hcount.ge
          · exact (hcov t htk hr).trans
              (card_le_card (inter_subset_inter_right subset_union_left))
        · intro j hj u
          rcases lt_or_ge u k with huk | hku
          · -- All the goods counted at this earlier time are in the topped-up list.
            refine le_trans (card_le_card ?_) hcount.le
            intro g hg
            obtain ⟨hs, hl⟩ := mem_inter.mp hg
            exact mem_inter.mpr ⟨hs, mem_live.mpr
              ⟨(mem_live.mp hl).1.trans huk, hstop g hs⟩⟩
          · -- A new selection cannot enter a lower list at a later time.
            refine le_trans (card_le_card ?_) (hlow j hj u)
            intro g hg
            obtain ⟨hs, hl⟩ := mem_inter.mp hg
            rcases mem_union.mp hs with hold | hnew
            · exact mem_inter.mpr ⟨hold, hl⟩
            · obtain ⟨hlive, hbad⟩ := mem_sdiff.mp (hsub hnew)
              have hlj : g ∈ live (e j) k := mem_live.mpr
                ⟨(mem_live.mp hlive).1, hku.trans (mem_live.mp hl).2⟩
              exact False.elim (hbad (mem_union.mpr (Or.inl (mem_lower.mpr ⟨j, hj, hlj⟩))))
      · refine ⟨s, hd, fun g hg => Nat.le_of_succ_le (he g hg), ?_, hlow⟩
        intro t hkt hr
        rcases Nat.eq_or_lt_of_le hkt with htk | htk
        · subst t
          exact le_of_not_gt fun hlt => h ⟨hr, hlt⟩
        · exact hcov t htk hr
    · refine ⟨∅, by simp, by simp, ?_, by simp⟩
      intro t ht hr
      have := hreq t hr
      omega
  obtain ⟨s, hd, _, hcov, hlow⟩ := hex
  exact ⟨s, hd, fun t => hcov t (Nat.zero_le _), hlow⟩

-- All smaller lists together cost at most K_i - nP slots. At most n-1
-- other tasks have any reservations, each costing at most P slots here.
private theorem available {e : Fin n → Fin m → ℕ} {P t : ℕ} (i : Fin n)
    (A : Fin n → Finset (Fin m)) (hempty : A i = ∅)
    (hcap : ∀ j u, (live (e j) u).card ≤ n * P * 2^j.val)
    (hfull : n * P * 2^i.val ≤ (live (e i) t).card)
    (hprev : ∀ j, (A j ∩ live (e i) t).card ≤ P) :
    P ≤ (live (e i) t \ (lower e i.val t ∪ univ.biUnion A)).card := by
  let b := live (e i) t
  let vs := (univ : Finset (Fin n)).erase i
  have hv : vs.card + 1 = n := by
    simpa only [card_univ, Fintype.card_fin] using card_erase_add_one (mem_univ i)
  have hsub : b ∩ univ.biUnion A ⊆ vs.biUnion (fun j => A j ∩ b) := by
    intro g hg
    obtain ⟨hb, hu⟩ := mem_inter.mp hg
    obtain ⟨j, hj, ha⟩ := mem_biUnion.mp hu
    have hne : j ≠ i := by
      intro he
      subst j
      simp [hempty] at ha
    exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hne, hj⟩, mem_inter.mpr ⟨ha, hb⟩⟩
  have hu : (b ∩ univ.biUnion A).card ≤ vs.card * P := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    simpa only [Nat.nsmul_eq_mul] using
      (sum_le_card_nsmul vs (fun j => (A j ∩ b).card) P (fun j _ => hprev j))
  have hcost : (b ∩ (lower e i.val t ∪ univ.biUnion A)).card ≤
      (lower e i.val t).card + vs.card * P := by
    rw [inter_union_distrib_left]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_le_card inter_subset_right) hu)
  have hsize := lower_cap hcap i.val t i.isLt.le
  have hsum := card_sdiff_add_card_inter b (lower e i.val t ∪ univ.biUnion A)
  have hmul : n * P = vs.card * P + P := by
    calc
      n * P = (vs.card + 1) * P := congrArg (fun a => a * P) hv.symm
      _ = vs.card * P + P := by rw [add_mul, one_mul]
  change n * P * 2^i.val ≤ b.card at hfull
  change P ≤ (b \ (lower e i.val t ∪ univ.biUnion A)).card
  omega

-- Downward induction on the first task already processed. For each task
-- below the cut, every existing reservation set meets its lists in at most P.
private theorem reserve (e : Fin n → Fin m → ℕ) (req : ℕ → Prop) (P : ℕ)
    (hreq : ∀ t, req t → t ≤ m)
    (hcap : ∀ i t, (live (e i) t).card ≤ n * P * 2^i.val)
    (hfull : ∀ i t, req t → n * P * 2^i.val ≤ (live (e i) t).card) :
    ∃ A : Fin n → Finset (Fin m), (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      ∀ i t, req t → P ≤ (A i ∩ live (e i) t).card := by
  let good (k : ℕ) (A : Fin n → Finset (Fin m)) : Prop :=
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ i : Fin n, i.val < k → A i = ∅) ∧
    (∀ i : Fin n, k ≤ i.val → ∀ t, req t → P ≤ (A i ∩ live (e i) t).card) ∧
    ∀ j : Fin n, j.val < k → ∀ i t, (A i ∩ live (e j) t).card ≤ P
  have hex : ∃ A, good 0 A := by
    refine Nat.decreasingInduction' (motive := fun k => ∃ A, good k A) ?_ (Nat.zero_le n) ?_
    · intro k hk _ ih
      obtain ⟨A, hd, he, hc, hb⟩ := ih
      let i : Fin n := ⟨k, hk⟩
      have hi : i.val < k+1 := Nat.lt_succ_self k
      have hav : ∀ t, req t → P ≤ (live (e i) t \ (lower e i.val t ∪ univ.biUnion A)).card := by
        intro t ht
        exact available i A (he i hi) hcap (hfull i t ht) (fun j => hb i hi j t)
      obtain ⟨s, hs, hcov, hlow⟩ := scan e i (univ.biUnion A) req P hreq hav
      have hdis (j : Fin n) : Disjoint s (A j) := by
        apply disjoint_left.mpr
        intro g hg ha
        exact disjoint_left.mp hs hg (mem_biUnion.mpr ⟨j, mem_univ _, ha⟩)
      have hik : i.val = k := rfl
      refine ⟨fun j => if j = i then s else A j, ?_, ?_, ?_, ?_⟩
      · intro j l hne
        by_cases hj : j = i
        · subst j
          simpa only [↓reduceIte, ite_eq_right hne.symm] using hdis l
        · simp only [ite_eq_right hj]
          split
          · exact (hdis j).symm
          · exact hd j l hne
      · intro j hj
        have hji : j ≠ i := fun h => by subst j; omega
        simpa only [ite_eq_right hji] using he j (Nat.lt_succ_of_lt hj)
      · intro j hj t ht
        by_cases hji : j = i
        · subst j
          simpa only [↓reduceIte] using hcov t ht
        · simp only [ite_eq_right hji]
          have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
          exact hc j (by omega) t ht
      · intro j hj l t
        dsimp only
        split
        · exact hlow j hj t
        · exact hb j (Nat.lt_succ_of_lt hj) l t
    · refine ⟨fun _ => ∅, by simp, by simp, ?_, by simp⟩
      intro i hi
      exact False.elim (i.isLt.not_ge hi)
  obtain ⟨A, hd, _, hc, _⟩ := hex
  exact ⟨A, hd, fun i => hc i (Nat.zero_le _)⟩

end
end GuardWork

open GuardWork in
theorem guards {n m : ℕ} (v : Fin n → Fin m → ℝ) (hn : 0 < n) (P : ℕ) (hp : 0 < P) :
    ∃ (key : Fin m → ℕ) (e : Fin n → Fin m → ℕ) (A : Fin n → Finset (Fin m)),
      Lists v key e A ((n * 2^n)*P) ∧ plentiful key e A univ P := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let P := p + 1
  let e := fun i : Fin n => endpoint (v i) (n * P * 2^i.val)
  let key := fun g : Fin m => univ.sup (fun i => e i g)
  have hspan (i : Fin n) (g : Fin m) : g.val ≤ e i g ∧ e i g ≤ key g :=
    ⟨endpoint_start _ _ _, le_sup (f := fun j => e j g) (mem_univ i)⟩
  have hstart (g : Fin m) : g.val ≤ key g :=
    (hspan ⟨0, hn⟩ g).1.trans (hspan ⟨0, hn⟩ g).2
  have hcap (i : Fin n) (t : ℕ) : (live (e i) t).card ≤ n * P * 2^i.val := row_cap _ _ _
  have hmiss (i : Fin n) (t : ℕ) (g : Fin m) (hg : g ∈ free key t) :
      g.val < t ∧ g ∉ live (e i) t := by
    have hlt := mem_free.mp hg
    exact ⟨(hstart g).trans_lt hlt, fun h =>
      hlt.not_ge ((mem_live.mp h).2.trans (hspan i g).2)⟩
  let req := fun t => t ≤ m ∧ (free key t).Nonempty
  have hfull (i : Fin n) (t : ℕ) (h : req t) : n * P * 2^i.val ≤ (live (e i) t).card := by
    obtain ⟨ht, g, hg⟩ := h
    exact row_full ht (hmiss i t g hg).1 (hmiss i t g hg).2
  obtain ⟨A, hd, hc⟩ := reserve e req P (fun _ h => h.1) hcap hfull
  refine ⟨key, e, A, ⟨hstart, hspan, ?_, hd, ?_⟩, ?_⟩
  · intro t
    have hsub : live key t ⊆ lower e n t := by
      intro g hg
      obtain ⟨i, _, hi⟩ := (univ : Finset (Fin n)).exists_mem_eq_sup
        ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => e i g)
      have he : key g = e i g := hi
      obtain ⟨hgt, ht⟩ := mem_live.mp hg
      exact mem_lower.mpr ⟨i, i.isLt, mem_live.mpr ⟨hgt, ht.trans he.le⟩⟩
    calc
      _ ≤ (lower e n t).card := card_le_card hsub
      _ ≤ (lower e n t).card + n * P := Nat.le_add_right _ _
      _ ≤ n * P * 2^n := lower_cap hcap n t le_rfl
      _ = n * 2^n * P := Nat.mul_right_comm _ _ _
  · intro i t ht g hg j hj
    obtain ⟨hjt, hm⟩ := hmiss i t j hj
    have hgr : (ahead (v i) t g).card < n * P * 2^i.val := (mem_row.mp hg).2.2
    apply le_of_not_gt
    intro hv
    exact hm (mem_row.mpr ⟨hjt, ht, (rank_lt hjt (Or.inl hv)).trans hgr⟩)
  · intro i t ht hfree
    rw [inter_univ]
    exact hc i t ⟨ht, hfree⟩

end StreamColor

namespace StreamColor
open Finset

namespace Thin
variable {m : ℕ}

-- Only mutual, distinct partners form an edge. Other function values do not matter.
private structure Edge (p : Fin m → Fin m) (x y : Fin m) : Prop where
  ne : x ≠ y
  fwd : p x = y
  rev : p y = x

private def Proper (s : Finset (Fin m)) (p : Fin m → Fin m) (c : Fin m → Bool) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, Edge p x y → c x ≠ c y

private theorem extend {s : Finset (Fin m)} {p : Fin m → Fin m} {c : Fin m → Bool}
    {x y : Fin m} (hxy : c x ≠ c y) (hs : Proper s p c)
    (hx : ∀ z ∈ s, Edge p x z → c x ≠ c z) (hy : ∀ z ∈ s, Edge p y z → c y ≠ c z) :
    Proper (insert x (insert y s)) p c := by
  have put {a : Fin m} {u : Finset (Fin m)} (hu : Proper u p c)
      (ha : ∀ z ∈ u, Edge p a z → c a ≠ c z) : Proper (insert a u) p c := by
    intro i hi j hj e
    rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
    · exact (e.ne rfl).elim
    · exact ha _ hj' e
    · exact (ha _ hi' ⟨e.ne.symm, e.rev, e.fwd⟩).symm
    · exact hu _ hi' _ hj' e
  apply put (put hs hy)
  intro z hz e
  rcases mem_insert.mp hz with rfl | hz
  · exact hxy
  · exact hx _ hz e

-- Delete a p-edge, joining its two remaining q-partners if both exist.
private theorem twoMatchings (s : Finset (Fin m)) (p q : Fin m → Fin m) :
    ∃ c, Proper s p c ∧ Proper s q c := by
  induction s using Finset.strongInductionOn generalizing q with
  | _ s ih =>
    by_cases hp : ∃ x ∈ s, ∃ y ∈ s, Edge p x y
    · obtain ⟨x, hx, y, hy, e⟩ := hp
      let r := (s.erase x).erase y
      have hy' : y ∈ s.erase x := mem_erase.mpr ⟨e.ne.symm, hy⟩
      have restore : insert x (insert y r) = s := by
        unfold r
        rw [insert_erase hy', insert_erase hx]
      have away {z : Fin m} (hz : z ∈ r) : z ≠ x ∧ z ≠ y :=
        ⟨(mem_erase.mp (mem_erase.mp hz).2).1, (mem_erase.mp hz).1⟩
      let q' := fun z => if q z = x then q y else if q z = y then q x else q z
      have keep {i j : Fin m} (hj : j ∈ r) (h : q i = j) : q' i = j := by
        simp [q', h, (away hj).1, (away hj).2]
      obtain ⟨c, cp, cq⟩ := ih r
        (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)) q'
      -- Let a surviving partner of x fix its color. Otherwise give y the opposite of c (q y).
      let b := if q x ∈ r ∧ q (q x) = x then !(c (q x)) else c (q y)
      let d := fun z => if z = x then b else if z = y then !b else c z
      have dx : d x = b := by simp [d]
      have dy : d y = !b := by simp [d, e.ne.symm]
      have dr {z : Fin m} (hz : z ∈ r) : d z = c z := by simp [d, (away hz).1, (away hz).2]
      have diff : d x ≠ d y := by rw [dx, dy]; simp
      refine ⟨d, ?_⟩
      rw [← restore]
      constructor
      · apply extend diff
        · intro i hi j hj f
          rw [dr hi, dr hj]
          exact cp _ hi _ hj f
        · intro z hz f
          exact ((away hz).2 (f.fwd.symm.trans e.fwd)).elim
        · intro z hz f
          exact ((away hz).1 (f.fwd.symm.trans e.rev)).elim
      · apply extend diff
        · intro i hi j hj f
          rw [dr hi, dr hj]
          exact cq _ hi _ hj ⟨f.ne, keep hj f.fwd, keep hi f.rev⟩
        · intro z hz f
          have h : q x ∈ r ∧ q (q x) = x := by rw [f.fwd]; exact ⟨hz, f.rev⟩
          rw [dx, dr hz]
          unfold b
          rw [ite_eq_left h, f.fwd]
          simp
        · intro z hz f
          rw [dy, dr hz]
          unfold b
          split
          · rename_i h
            rw [Bool.not_not]
            apply cq _ h.1 _ hz
            refine ⟨?_, ?_, ?_⟩
            · intro heq
              exact e.ne (h.2.symm.trans ((congrArg q heq).trans f.rev))
            · simp [q', h.2, f.fwd]
            · simp [q', f.rev, e.ne.symm]
          · simp [f.fwd]
    · refine ⟨fun i => decide (i < q i), ?_, ?_⟩
      · exact fun x hx y hy e => (hp ⟨x, hx, y, hy, e⟩).elim
      · intro x _ y _ e
        rcases lt_or_gt_of_ne e.ne with h | h <;>
          simp [e.fwd, e.rev, h, not_lt_of_ge h.le]

private theorem leastKey (k : Fin m → ℕ) {s : Finset (Fin m)} (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, k x ≤ k y := by
  classical
  obtain ⟨u, hu⟩ := hs
  have h : ∃ n, ∃ y ∈ s, k y = n := ⟨k u, u, hu, rfl⟩
  obtain ⟨x, hx, e⟩ := Nat.find_spec h
  exact ⟨x, hx, fun y hy => e.le.trans (Nat.find_min' h ⟨y, hy, rfl⟩)⟩

private def sign (c : Fin m → Bool) (i : Fin m) : ℤ := if c i then 1 else -1

private def pref (s : Finset (Fin m)) (k : Fin m → ℕ) (c : Fin m → Bool) (t : ℕ) : ℤ :=
  ∑ i ∈ s, if k i < t then sign c i else 0

-- Pair the two least keys repeatedly. A threshold never separates equal keys.
private theorem orderPairs (s : Finset (Fin m)) (k : Fin m → ℕ) :
    ∃ p, ∀ c, Proper s p c → ∀ t, -1 ≤ pref s k c t ∧ pref s k c t ≤ 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨id, fun _ _ _ => by simp [pref]⟩
    obtain ⟨x, hx, mx⟩ := leastKey k hs
    by_cases hs' : (s.erase x).Nonempty
    case neg =>
      have h := insert_erase hx
      rw [not_nonempty_iff_eq_empty.mp hs'] at h
      rw [← h]
      refine ⟨id, fun c _ t => ?_⟩
      simp only [pref, insert_empty_eq, sum_singleton, sign]
      split_ifs <;> omega
    obtain ⟨y, hy, my⟩ := leastKey k hs'
    have hyx := (mem_erase.mp hy).1
    have hys := (mem_erase.mp hy).2
    let r := (s.erase x).erase y
    have sub : r ⊂ s := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
    obtain ⟨p, hp⟩ := ih r sub
    let q := fun i => if i = x then y else if i = y then x else p i
    have keep {i : Fin m} (hi : i ∈ r) : q i = p i := by
      simp [q, (mem_erase.mp hi).1, (mem_erase.mp (mem_erase.mp hi).2).1]
    refine ⟨q, fun c hc t => ?_⟩
    have hxy := hc x hx y hys ⟨hyx.symm, by simp [q], by simp [q, hyx]⟩
    have hr : Proper r p c := by
      intro i hi j hj e
      exact hc _ (sub.1 hi) _ (sub.1 hj) ⟨e.ne, (keep hi).trans e.fwd, (keep hj).trans e.rev⟩
    have eq : pref s k c t = (if k x < t then sign c x else 0) +
        ((if k y < t then sign c y else 0) + pref r k c t) := by
      unfold pref
      rw [← insert_erase hx, sum_insert (notMem_erase _ _), ← insert_erase hy,
        sum_insert (notMem_erase _ _)]
    rw [eq]
    by_cases hyt : k y < t
    · have hxt := lt_of_le_of_lt (mx y hys) hyt
      have cancel : sign c x + sign c y = 0 := by
        unfold sign
        rw [Bool.eq_not_of_ne hxy]
        cases c y <;> decide
      rw [ite_eq_left hxt, ite_eq_left hyt, ← add_assoc, cancel, zero_add]
      exact hp c hr t
    · have hz : pref r k c t = 0 := by
        apply sum_eq_zero
        intro i hi
        have hi' : ¬ k i < t := fun h => hyt (lt_of_le_of_lt (my i (mem_erase.mp hi).2) h)
        simp [hi']
      rw [ite_eq_right hyt, hz]
      unfold sign
      split_ifs <;> omega

private theorem signedCount (s : Finset (Fin m)) (c : Fin m → Bool) :
    (∑ i ∈ s, sign c i) = ((s.filter fun i => c i = true).card : ℤ) -
      ((s.filter fun i => ¬ c i = true).card : ℤ) := by
  have count (p : Fin m → Prop) [DecidablePred p] :
      ((s.filter p).card : ℤ) = ∑ i ∈ s, if p i then (1 : ℤ) else 0 := by
    rw [← sum_filter]
    simp
  rw [count _, count _, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases h : c i <;> simp [sign, h]

-- Every interval that ended before t also started before t.
private theorem liveDiff (e : Fin m → ℕ) (he : ∀ g, g.val ≤ e g)
    (s : Finset (Fin m)) (c : Fin m → Bool) (t : ℕ) :
    (∑ i ∈ s ∩ live e t, sign c i) = pref s Fin.val c t - pref s e c t := by
  unfold live pref
  rw [inter_filter, inter_univ, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have := he i
  split_ifs <;> omega

end Thin

theorem halves {m : ℕ} (e : Fin m → ℕ) (he : ∀ g, g.val ≤ e g) (S : Finset (Fin m))
    (w : Fin m → ℝ) : ∃ U ⊆ S, 2 * (∑ g ∈ U, w g) ≤ ∑ g ∈ S, w g ∧
      ∀ t : ℕ, (S ∩ live e t).card ≤ 2 * (U ∩ live e t).card + 2 := by
  obtain ⟨p, hp⟩ := Thin.orderPairs S Fin.val
  obtain ⟨q, hq⟩ := Thin.orderPairs S e
  obtain ⟨c, cp, cq⟩ := Thin.twoMatchings S p q
  let P := fun i => c i = true
  have both (t : ℕ) :
      (S ∩ live e t).card ≤ 2 * (S.filter P ∩ live e t).card + 2 ∧
      (S ∩ live e t).card ≤ 2 * (S.filter (fun i => ¬ P i) ∩ live e t).card + 2 := by
    rw [filter_inter, filter_inter]
    have total := card_filter_add_card_filter_not (s := S ∩ live e t) P
    have diff := Thin.liveDiff e he S c t
    rw [Thin.signedCount] at diff
    have start := hp c cp t
    have finish := hq c cq t
    unfold P at total ⊢
    omega
  have cost := sum_filter_add_sum_filter_not S P w
  rcases le_total (∑ i ∈ S.filter P, w i) (∑ i ∈ S.filter (fun i => ¬ P i), w i) with h | h
  · exact ⟨_, filter_subset P S, by linarith only [cost, h], fun t => (both t).1⟩
  · exact ⟨_, filter_subset (fun i => ¬ P i) S, by linarith only [cost, h], fun t => (both t).2⟩

end StreamColor

namespace StreamColor
open Finset
noncomputable section
variable {m n : ℕ}

/-- One thinning round on a family of ordered disjoint blocks. The last argument
of `W` measures how many elementary halvings can still be afforded. -/
def CanThin (key : Fin m → ℕ) (W : Finset (Fin m) → ℕ → Prop) (s b : ℕ) : Prop :=
  ∀ (B : Finset (Finset (Fin m))) (w : Fin m → ℝ), separated key B →
    (∀ g, 0 ≤ w g ∧ w g ≤ 1) → (∀ d ∈ B, (b:ℝ) ≤ ∑ g ∈ d, w g) →
    ∀ (H : Finset (Fin m)) (k : ℕ), W H (s+k) →
    ∃ H' ⊆ H, W H' k ∧ sparse B w H' s

def budget (key : Fin m → ℕ) (e : Fin n → Fin m → ℕ) (A : Fin n → Finset (Fin m))
    (J : ℕ) (H : Finset (Fin m)) (k : ℕ) : Prop := plentiful key e A H (4^k * J)

end
end StreamColor

namespace StreamColor
open Finset

namespace ThinningAux
noncomputable section
variable {m n : ℕ} {v : Fin n → Fin m → ℝ} {key : Fin m → ℕ}
  {e : Fin n → Fin m → ℕ} {A : Fin n → Finset (Fin m)} {L a J : ℕ}

/-- Protect the first `a` arrivals in a block, or the entire block if shorter. -/
private theorem protect (ha : 0 < a) (b : Finset (Fin m)) :
    ∃ p ⊆ b, p.card ≤ a ∧ ∀ g ∈ b \ p, a ≤ p.card ∧ ∀ h ∈ p, h.val < g.val := by
  let pre := fun t : ℕ => b.filter fun g => g.val < t
  have full : pre m = b := filter_true_of_mem fun g _ => g.isLt
  by_cases enough : ∃ t, a ≤ (pre t).card
  · let t := Nat.find enough
    have hsize : a ≤ (pre t).card := Nat.find_spec enough
    have hpos : 0 < t := by
      by_contra! h
      have he : t = 0 := by omega
      simp [pre, he] at hsize
      omega
    have prev : (pre (t - 1)).card < a :=
      lt_of_not_ge (Nat.find_min enough (show t - 1 < t by omega))
    have sub : pre (t - 1) ⊆ pre t := by
      intro g hg
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨h₁, by omega⟩
    have last (g : Fin m) (hg : g ∈ pre t \ pre (t - 1)) : g.val = t - 1 := by
      obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hg
      obtain ⟨hb, ht⟩ := mem_filter.mp h₁
      have hn : ¬g.val < t - 1 := fun h => h₂ (mem_filter.mpr ⟨hb, h⟩)
      omega
    have one : (pre t \ pre (t - 1)).card ≤ 1 :=
      Finset.card_le_one.mpr fun g hg h hh => Fin.ext ((last g hg).trans (last h hh).symm)
    refine ⟨pre t, filter_subset _ _, ?_, fun g hg => ⟨hsize, ?_⟩⟩
    · have := card_sdiff_add_card_eq_card sub
      omega
    · obtain ⟨hb, hn⟩ := mem_sdiff.mp hg
      have htg : t ≤ g.val := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hb, h⟩)
      exact fun h hh => (mem_filter.mp hh).2.trans_le htg
  · have hsmall : (pre m).card < a := lt_of_not_ge fun h => enough ⟨m, h⟩
    rw [full] at hsmall
    exact ⟨b, Finset.Subset.rfl, hsmall.le, by simp⟩

/-- A block can incur a loss at time `t` only if an unprotected good is live
    for `key`. At most one such block straddles the strict release cut. -/
private theorem active_bound (hl : Lists v key e A L) (ha : 0 < a) (hJ : 2 ≤ J)
    (cost : 2 * L ≤ a * J) {B : Finset (Finset (Fin m))} (sep : separated key B)
    (P : Finset (Fin m) → Finset (Fin m)) (sub : ∀ b, P b ⊆ b)
    (early : ∀ b, ∀ g ∈ b \ P b, a ≤ (P b).card ∧ ∀ h ∈ P b, h.val < g.val) (t : ℕ) :
    (B.filter fun b => ((b \ P b) ∩ live key t).Nonempty).card ≤ J := by
  let D := B.filter fun b => ((b \ P b) ∩ live key t).Nonempty
  let C := D.filter fun b => ∀ g ∈ b, t ≤ key g
  have csub : C ⊆ D := filter_subset _ _
  have dsub : D ⊆ B := filter_subset _ _
  have active (b) (hb : b ∈ D) : ∃ g ∈ b \ P b, g.val < t ∧ t ≤ key g := by
    obtain ⟨g, hg⟩ := (mem_filter.mp hb).2
    obtain ⟨h₁, h₂⟩ := mem_inter.mp hg
    exact ⟨g, h₁, (mem_filter.mp h₂).2⟩
  have before (b) (hb : b ∈ D \ C) : ∃ g ∈ b, key g < t := by
    obtain ⟨hd, hn⟩ := mem_sdiff.mp hb
    by_contra! h
    exact hn (mem_filter.mpr ⟨hd, h⟩)
  have one : (D \ C).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro b hb d hd
    by_contra hne
    have hb' := (mem_sdiff.mp hb).1
    have hd' := (mem_sdiff.mp hd).1
    rcases (sep b (dsub hb') d (dsub hd') hne).2 with h | h
    · obtain ⟨g, hg, _, htg⟩ := active b hb'
      obtain ⟨y, hy, hyt⟩ := before d hd
      exact hyt.not_ge (htg.trans (h g (mem_sdiff.mp hg).1 y hy))
    · obtain ⟨g, hg, _, htg⟩ := active d hd'
      obtain ⟨y, hy, hyt⟩ := before b hb
      exact hyt.not_ge (htg.trans (h g (mem_sdiff.mp hg).1 y hy))
  -- All protected witnesses for the other blocks are distinct and live.
  have disj : (C : Set _).PairwiseDisjoint P := by
    intro b hb d hd hne
    exact Disjoint.mono (sub b) (sub d) (sep b (dsub (csub hb)) d (dsub (csub hd)) hne).1
  have cover : C.biUnion P ⊆ live key t := by
    intro h hh
    obtain ⟨b, hb, hpb⟩ := mem_biUnion.mp hh
    obtain ⟨g, hg, hgt, _⟩ := active b (csub hb)
    exact mem_filter.mpr ⟨mem_univ _, ((early b g hg).2 h hpb).trans hgt,
      (mem_filter.mp hb).2 h (sub b hpb)⟩
  have charge : C.card * a ≤ L := calc
    _ = ∑ _b ∈ C, a := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ b ∈ C, (P b).card := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨g, hg, _⟩ := active b (csub hb)
      exact (early b g hg).1
    _ = (C.biUnion P).card := (card_biUnion disj).symm
    _ ≤ (live key t).card := Finset.card_le_card cover
    _ ≤ L := hl.size t
  have two : 2 * C.card ≤ J := by
    apply Nat.le_of_mul_le_mul_right _ ha
    rw [Nat.mul_assoc, Nat.mul_comm J a]
    exact (Nat.mul_le_mul_left 2 charge).trans cost
  change D.card ≤ J
  have := card_sdiff_add_card_eq_card csub
  omega

private def Halves (m : ℕ) : Prop :=
  ∀ (f : Fin m → ℕ), (∀ g, g.val ≤ f g) → ∀ (S : Finset (Fin m)) (w : Fin m → ℝ),
    ∃ U ⊆ S, 2 * (∑ g ∈ U, w g) ≤ ∑ g ∈ S, w g ∧
      ∀ t : ℕ, (S ∩ live f t).card ≤ 2 * (U ∩ live f t).card + 2

/-- Within one unprotected set, halve independently for each agent. Items
    that have no agent can be omitted because they never enter a count. -/
private theorem halve_set (hl : Lists v key e A L) (half : Halves m)
    (w : Fin m → ℝ) (hw : ∀ g, 0 ≤ w g) (S : Finset (Fin m)) :
    ∃ U ⊆ S, 2 * (∑ g ∈ U, w g) ≤ ∑ g ∈ S, w g ∧ ∀ i t,
      (S ∩ (A i ∩ live (e i) t)).card ≤ 2 * (U ∩ (A i ∩ live (e i) t)).card + 2 := by
  choose V sub cheap count using fun i =>
    half (e i) (fun g => (hl.span i g).1) (S ∩ A i) w
  have disj : ((univ : Finset (Fin n)) : Set _).PairwiseDisjoint (fun i => S ∩ A i) := by
    intro i _ j _ hij
    exact Disjoint.mono inter_subset_right inter_subset_right (hl.disj i j hij)
  have disj' : ((univ : Finset (Fin n)) : Set _).PairwiseDisjoint V := disj.mono sub
  refine ⟨univ.biUnion V, biUnion_subset.mpr (fun i _ => (sub i).trans inter_subset_left), ?_, ?_⟩
  · rw [sum_biUnion disj']
    calc
      _ = ∑ i, 2 * ∑ g ∈ V i, w g := by simp only [two_mul, sum_add_distrib]
      _ ≤ ∑ i, ∑ g ∈ S ∩ A i, w g := sum_le_sum fun i _ => cheap i
      _ = ∑ g ∈ univ.biUnion (fun i => S ∩ A i), w g := (sum_biUnion disj).symm
      _ ≤ ∑ g ∈ S, w g := sum_le_sum_of_subset_of_nonneg
        (biUnion_subset.mpr (fun _ _ => inter_subset_left)) (fun g _ _ => hw g)
  · intro i t
    rw [← Finset.inter_assoc]
    refine (count i t).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)) 2)
    intro g hg
    obtain ⟨hv, hlive⟩ := mem_inter.mp hg
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, hv⟩,
      mem_inter.mpr ⟨(mem_inter.mp (sub i hv)).2, hlive⟩⟩

variable {B : Finset (Finset (Fin m))} {R : Finset (Fin m) → Finset (Fin m)}

/-- Paste the choices on disjoint block interiors, keeping everything else. -/
private theorem paste (sep : separated key B) (hr : ∀ b, R b ⊆ b)
    (H : Finset (Fin m)) (V : Finset (Fin m) → Finset (Fin m))
    (hv : ∀ b, V b ⊆ R b ∩ H) :
    ∃ H' ⊆ H, H \ B.biUnion R ⊆ H' ∧ ∀ b ∈ B, R b ∩ H' = V b := by
  refine ⟨(H \ B.biUnion R) ∪ B.biUnion V, ?_, subset_union_left, ?_⟩
  · exact union_subset sdiff_subset (biUnion_subset.mpr fun b _ => (hv b).trans inter_subset_right)
  · intro b hb
    ext g
    constructor
    · intro hg
      obtain ⟨hbg, hnew⟩ := mem_inter.mp hg
      rcases mem_union.mp hnew with h | h
      · exact ((mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨b, hb, hbg⟩)).elim
      obtain ⟨d, hd, hgd⟩ := mem_biUnion.mp h
      have he : d = b := by
        by_contra hne
        exact Finset.disjoint_left.mp (sep d hd b hb hne).1
          (hr d (mem_inter.mp (hv d hgd)).1) (hr b hbg)
      exact he ▸ hgd
    · intro hg
      exact mem_inter.mpr ⟨(mem_inter.mp (hv b hg)).1,
        mem_union_right _ (mem_biUnion.mpr ⟨b, hb, hg⟩)⟩

/-- Sum the additive errors only over block interiors meeting `X`. The set
    being counted, `T`, can be any subset of that common activity mask. -/
private theorem count_change (sep : separated key B) (hr : ∀ b, R b ⊆ b)
    {H H' : Finset (Fin m)} (outside : H \ B.biUnion R ⊆ H')
    {T X : Finset (Fin m)} (ht : T ⊆ X)
    (bound : (B.filter fun b => (R b ∩ X).Nonempty).card ≤ J)
    (count : ∀ b ∈ B, (R b ∩ H ∩ T).card ≤ 2 * (R b ∩ H' ∩ T).card + 2) :
    (T ∩ H).card ≤ 2 * (T ∩ H').card + 2 * J := by
  let D := B.filter fun b => (R b ∩ X).Nonempty
  let M := B.biUnion R
  let piece := fun (K b : Finset (Fin m)) => R b ∩ K ∩ T
  have ds : D ⊆ B := filter_subset _ _
  have decomp (K : Finset (Fin m)) :
      ((T ∩ K) \ M).card + ∑ b ∈ D, (piece K b).card = (T ∩ K).card := by
    have he : (T ∩ K) ∩ M = D.biUnion (piece K) := by
      ext g
      constructor
      · intro hg
        obtain ⟨htk, hm⟩ := mem_inter.mp hg
        obtain ⟨hgt, hgk⟩ := mem_inter.mp htk
        obtain ⟨b, hb, hgb⟩ := mem_biUnion.mp hm
        have hd : b ∈ D := mem_filter.mpr ⟨hb, g, mem_inter.mpr ⟨hgb, ht hgt⟩⟩
        exact mem_biUnion.mpr ⟨b, hd, mem_inter.mpr ⟨mem_inter.mpr ⟨hgb, hgk⟩, hgt⟩⟩
      · intro hg
        obtain ⟨b, hb, hp⟩ := mem_biUnion.mp hg
        obtain ⟨hrk, hgt⟩ := mem_inter.mp hp
        obtain ⟨hgb, hgk⟩ := mem_inter.mp hrk
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨hgt, hgk⟩, mem_biUnion.mpr ⟨b, ds hb, hgb⟩⟩
    have sub (b) : piece K b ⊆ b := inter_subset_left.trans (inter_subset_left.trans (hr b))
    have disj : (D : Set _).PairwiseDisjoint (piece K) := by
      intro b hb d hd hne
      exact Disjoint.mono (sub b) (sub d) (sep b (ds hb) d (ds hd) hne).1
    rw [← card_biUnion disj, ← he, card_sdiff_add_card_inter]
  have tally : (∑ b ∈ D, (piece H b).card) ≤ 2 * (∑ b ∈ D, (piece H' b).card) + 2 * D.card := by
    calc
      _ ≤ ∑ b ∈ D, (2 * (piece H' b).card + 2) := sum_le_sum fun b hb => count b (ds hb)
      _ = _ := by
        have htwo : (∑ _b ∈ D, (2 : ℕ)) = 2 * D.card :=
          (sum_const_nat (fun _ _ => rfl)).trans (Nat.mul_comm _ _)
        rw [sum_add_distrib, htwo]
        simp only [two_mul, sum_add_distrib]
  have keep : ((T ∩ H) \ M).card ≤ ((T ∩ H') \ M).card := by
    apply Finset.card_le_card
    intro g hg
    obtain ⟨hth, hn⟩ := mem_sdiff.mp hg
    obtain ⟨hgt, hgh⟩ := mem_inter.mp hth
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hgt, outside (mem_sdiff.mpr ⟨hgh, hn⟩)⟩, hn⟩
  change D.card ≤ J at bound
  have hbefore := decomp H
  have hafter := decomp H'
  omega

/-- One elementary halving spends one unit of budget. -/
private theorem thin_step (hl : Lists v key e A L) (half : Halves m)
    (sep : separated key B) (hr : ∀ b, R b ⊆ b)
    (bound : ∀ t, (B.filter fun b => (R b ∩ live key t).Nonempty).card ≤ J)
    (w : Fin m → ℝ) (hw : ∀ g, 0 ≤ w g) (H : Finset (Fin m)) (k : ℕ)
    (h : budget key e A J H (k + 1)) :
    ∃ H' ⊆ H, budget key e A J H' k ∧
      ∀ b ∈ B, 2 * (∑ g ∈ R b ∩ H', w g) ≤ ∑ g ∈ R b ∩ H, w g := by
  choose V hv cheap count using fun b => halve_set hl half w hw (R b ∩ H)
  obtain ⟨H', sub, outside, kept⟩ := paste sep hr H V hv
  refine ⟨H', sub, ?_, fun b hb => ?_⟩
  · intro i t htm hf
    let T := A i ∩ live (e i) t
    have ht : T ⊆ live key t := by
      intro g hg
      obtain ⟨hgt, hte⟩ := (mem_filter.mp (mem_inter.mp hg).2).2
      exact mem_filter.mpr ⟨mem_univ _, hgt, hte.trans (hl.span i g).2⟩
    have loss := count_change sep hr outside ht (bound t) (by
      intro b hb
      rw [kept b hb]
      exact count b i t)
    have old : 4 * (4 ^ k * J) ≤ (T ∩ H).card := by
      have h₀ := h i t htm hf
      rw [pow_succ, Nat.mul_comm (4 ^ k) 4, Nat.mul_assoc] at h₀
      exact h₀
    have hJ : J ≤ 4 ^ k * J := Nat.le_mul_of_pos_left J (pow_pos (by decide) k)
    change 4 ^ k * J ≤ (T ∩ H').card
    omega
  · rw [kept b hb]
    exact cheap b

/-- The same interiors are used at every step. Only their cost is halved. -/
private theorem repeat_step (W : Finset (Fin m) → ℕ → Prop) (w : Fin m → ℝ)
    (step : ∀ H k, W H (k + 1) → ∃ H' ⊆ H, W H' k ∧
      ∀ b ∈ B, 2 * (∑ g ∈ R b ∩ H', w g) ≤ ∑ g ∈ R b ∩ H, w g)
    (s : ℕ) (H : Finset (Fin m)) (k : ℕ) (h : W H (s + k)) :
    ∃ H' ⊆ H, W H' k ∧
      ∀ b ∈ B, (2 : ℝ) ^ s * (∑ g ∈ R b ∩ H', w g) ≤ ∑ g ∈ R b ∩ H, w g := by
  induction s generalizing H with
  | zero =>
    rw [Nat.zero_add] at h
    exact ⟨H, Finset.Subset.rfl, h, fun _ _ => by simp⟩
  | succ s ih =>
    rw [Nat.succ_add] at h
    obtain ⟨K, hk, hK, one⟩ := step H (s + k) h
    obtain ⟨H', sub, hw, rest⟩ := ih K hK
    refine ⟨H', sub.trans hk, hw, fun b hb => ?_⟩
    rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (rest b hb) zero_le_two).trans (one b hb)

/-- The protected cost is at most `a`; the remaining cost is at most the
    original block weight divided by `2^s`. -/
private theorem density {b p H H' : Finset (Fin m)} {s : ℕ} {w : Fin m → ℝ}
    (hw : ∀ g, 0 ≤ w g ∧ w g ≤ 1) (hp : p.card ≤ a)
    (heavy : ((2 ^ s * a : ℕ) : ℝ) ≤ ∑ g ∈ b, w g)
    (thin : (2 : ℝ) ^ s * (∑ g ∈ (b \ p) ∩ H', w g) ≤ ∑ g ∈ (b \ p) ∩ H, w g) :
    (∑ g ∈ b ∩ H', w g) ≤ (2 / 2 ^ s) * ∑ g ∈ b, w g := by
  have fixed : ∑ g ∈ p, w g ≤ (a : ℝ) := by
    refine (sum_le_card_nsmul p w 1 (fun g _ => (hw g).2)).trans ?_
    rw [nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr hp
  have upper : ∑ g ∈ b ∩ H', w g ≤ (a : ℝ) + ∑ g ∈ (b \ p) ∩ H', w g := by
    have sub : b ∩ H' ⊆ p ∪ ((b \ p) ∩ H') := by
      intro g hg
      obtain ⟨hb, hh⟩ := mem_inter.mp hg
      by_cases h : g ∈ p
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hb, h⟩, hh⟩)
    have hd : Disjoint p ((b \ p) ∩ H') := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      (mem_sdiff.mp (mem_inter.mp h₂).1).2 h₁
    refine (sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => (hw g).1)).trans ?_
    rw [sum_union hd]
    exact add_le_add fixed le_rfl
  have orig : ∑ g ∈ (b \ p) ∩ H, w g ≤ ∑ g ∈ b, w g :=
    sum_le_sum_of_subset_of_nonneg (inter_subset_left.trans sdiff_subset) (fun g _ _ => (hw g).1)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at heavy
  have hpow : 0 < (2 : ℝ) ^ s := pow_pos zero_lt_two _
  rw [div_mul_eq_mul_div, le_div_iff₀ hpow, mul_comm _ ((2 : ℝ) ^ s)]
  refine (mul_le_mul_of_nonneg_left upper hpow.le).trans ?_
  rw [mul_add, two_mul]
  exact add_le_add heavy (thin.trans orig)

end
end ThinningAux

open ThinningAux in
/-- Perform `s` successive halvings on a fixed family of separated heavy blocks
    with protected arrivals, consuming exactly `s` units of budget. -/
theorem canThin {n m : ℕ} {v : Fin n → Fin m → ℝ} {key : Fin m → ℕ}
    {e : Fin n → Fin m → ℕ} {A : Fin n → Finset (Fin m)} {L : ℕ}
    (hl : Lists v key e A L) (a s J : ℕ) (ha : 0 < a) (hJ : 2 ≤ J) (cost : 2 * L ≤ a * J)
    (half : ∀ (e : Fin m → ℕ), (∀ g, g.val ≤ e g) → ∀ (S : Finset (Fin m)) (w : Fin m → ℝ),
      ∃ U ⊆ S, 2 * (∑ g ∈ U, w g) ≤ ∑ g ∈ S, w g ∧ ∀ t : ℕ,
        (S ∩ live e t).card ≤ 2 * (U ∩ live e t).card + 2) :
    CanThin key (budget key e A J) s (2 ^ s * a) := by
  intro B w sep hw heavy H k h
  choose P sub size early using protect (m := m) ha
  let R := fun b => b \ P b
  have hr : ∀ b, R b ⊆ b := fun _ => sdiff_subset
  have bound := active_bound hl ha hJ cost sep P sub early
  have step := thin_step hl half sep hr bound w (fun g => (hw g).1)
  obtain ⟨H', hsub, hbudget, hthin⟩ := repeat_step (budget key e A J) w step s H k h
  exact ⟨H', hsub, hbudget, fun b hb => density hw (size b) (heavy b hb) (hthin b hb)⟩

end StreamColor

/-! Weighted blocks in release order. We specify the incomplete block by its
contribution to any sum whose complete blocks vanish. -/
namespace StreamColor
open Finset
noncomputable section
variable {m : ℕ}

def initial (key : Fin m → ℕ) (S d : Finset (Fin m)) : Prop :=
  d ⊆ S ∧ ∀ g ∈ d, ∀ h ∈ S \ d, key g ≤ key h

lemma cut_first (key : Fin m → ℕ) (w : Fin m → ℝ) (hw : ∀ g, w g ≤ 1)
    (S : Finset (Fin m)) (b : ℕ) (hb : 0 < b) (hS : (b : ℝ) ≤ ∑ g ∈ S, w g) :
    ∃ d, initial key S d ∧ d.Nonempty ∧ (b:ℝ) ≤ ∑ g ∈ d, w g ∧ (∑ g ∈ d, w g) ≤ b + 1 := by
  classical
  let F := S.powerset.filter fun d => initial key S d ∧ (b:ℝ) ≤ ∑ g ∈ d, w g
  have hf : S ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    ⟨Subset.refl _, fun _ _ _ h => ((mem_sdiff.mp h).2 (mem_sdiff.mp h).1).elim⟩, hS⟩
  obtain ⟨d,hd,hmin⟩ := exists_min_image F Finset.card ⟨S,hf⟩
  obtain ⟨hi,hlo⟩ := (mem_filter.mp hd).2
  have hn : d.Nonempty := by
    by_contra! e
    have hbp : (0 : ℝ) < b := by positivity
    rw [e, sum_empty] at hlo
    exact hbp.not_ge hlo
  refine ⟨d,hi,hn,hlo,?_⟩
  obtain ⟨g,hg,hmax⟩ := exists_max_image d key hn
  have hne : d.erase g ∉ F := fun h => (card_erase_lt_of_mem hg).not_ge (hmin _ h)
  have he : d.erase g ⊆ S := (erase_subset _ _).trans hi.1
  have hsmall : (∑ i ∈ d.erase g, w i) < b := by
    by_contra! h
    apply hne
    refine mem_filter.mpr ⟨mem_powerset.mpr he, ⟨he, ?_⟩, h⟩
    intro i h1 j h2
    have hid := (mem_erase.mp h1).2
    by_cases e : j = g
    · exact e.symm ▸ hmax i hid
    exact hi.2 i hid j (mem_sdiff.mpr ⟨(mem_sdiff.mp h2).1,
      fun hj => (mem_sdiff.mp h2).2 (mem_erase.mpr ⟨e,hj⟩)⟩)
  linarith [sum_erase_add d w hg, hw g]

lemma sum_err {S : Finset (Fin m)} {w y : Fin m → ℝ} {t : Finset (Fin m)}
    (hs : t ⊆ S) (hw : ∀ g, 0 ≤ w g) (hy : ∀ g ∈ S, |y g| ≤ 3 * w g) :
    |∑ g ∈ t, y g| ≤ 3 * ∑ g ∈ S, w g := by
  rw [Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun g hg => hy g (hs hg))).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun g _ _ => mul_nonneg (by norm_num) (hw g))))

lemma blocks (key : Fin m → ℕ) (S : Finset (Fin m)) (w : Fin m → ℝ)
    (hw : ∀ g, 0 ≤ w g ∧ w g ≤ 1) (b : ℕ) (hb : 0 < b) :
    ∃ B : Finset (Finset (Fin m)), separated key B ∧ (∀ d ∈ B, d ⊆ S) ∧
      (∀ d ∈ B, (b:ℝ) ≤ ∑ g ∈ d, w g) ∧
      ∀ y : Fin m → ℝ, (∀ g ∈ S, |y g| ≤ 3 * w g) → (∀ d ∈ B, ∑ g ∈ d, y g = 0) →
        ∀ t, |∑ g ∈ S ∩ free key t, y g| ≤ 3 * (b+1:ℝ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : (b:ℝ) ≤ ∑ g ∈ S, w g
    case neg =>
      refine ⟨∅, by simp [separated], by simp, by simp, fun y hy _ t => ?_⟩
      exact (sum_err inter_subset_left (fun g => (hw g).1) hy).trans (by linarith)
    obtain ⟨d,hi,hn,hd,hb'⟩ := cut_first key w (fun g => (hw g).2) S b hb e
    obtain ⟨B,hsep,hsub,hbB,he⟩ := ih _ (sdiff_ssubset hi.1 hn)
    have hp (l) (hl : l ∈ B) : Disjoint d l ∧ ∀ g ∈ d, ∀ h ∈ l, key g ≤ key h :=
      ⟨disjoint_sdiff.mono_right (hsub l hl), fun g hg h hh => hi.2 g hg h (hsub l hl hh)⟩
    refine ⟨insert d B, ?_, ?_, ?_, fun y hy hz t => ?_⟩
    · intro x hx l hl hxl
      rcases mem_insert.mp hx with hx'|hx' <;> rcases mem_insert.mp hl with hl'|hl'
      · exact (hxl (hx'.trans hl'.symm)).elim
      · subst x; exact ⟨(hp _ hl').1, Or.inl (hp _ hl').2⟩
      · subst l; exact ⟨(hp _ hx').1.symm, Or.inr (hp _ hx').2⟩
      · exact hsep x hx' l hl' hxl
    · intro l hl
      rcases mem_insert.mp hl with rfl|hl
      · exact hi.1
      exact (hsub l hl).trans sdiff_subset
    · intro l hl
      rcases mem_insert.mp hl with rfl|hl
      · exact hd
      exact hbB l hl
    by_cases h : d ⊆ free key t
    · have heq : S ∩ free key t = d ∪ ((S \ d) ∩ free key t) := by
        ext g
        simp only [mem_inter,mem_union,mem_sdiff]
        by_cases hg : g ∈ d
        · exact iff_of_true ⟨hi.1 hg,h hg⟩ (Or.inl hg)
        · simp [hg]
      rw [heq, sum_union (disjoint_sdiff.mono_right inter_subset_left), hz d (mem_insert_self _ _),
        zero_add]
      exact he y (fun g hg => hy g (mem_sdiff.mp hg).1) (fun l hl => hz l (mem_insert_of_mem hl)) t
    · have sub : S ∩ free key t ⊆ d := by
        intro g hg
        by_contra hgd
        apply h
        intro l hl
        exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (hi.2 l hl g
          (mem_sdiff.mpr ⟨(mem_inter.mp hg).1,hgd⟩)) (mem_filter.mp (mem_inter.mp hg).2).2⟩
      exact (sum_err sub (fun g => (hw g).1) (fun g hg => hy g (hi.1 hg))).trans (by linarith)

end
end StreamColor

/-! Removing one coordinate on a group in which it has largest absolute value.
Only the unreserved part of each block funds the correction. -/
namespace StreamColor
open Finset
noncomputable section
variable {n m : ℕ}

def fit (key : Fin m → ℕ) (I : Finset (Fin n)) (S : Finset (Fin m)) (x : Fin n → Fin m → ℝ)
    (β L : ℝ) (H : Finset (Fin m)) : Prop :=
  ∀ E ⊆ H, ∀ f : Fin m → ℝ, (∀ g, |f g| ≤ 1) → ∃ y : Fin m → ℝ,
    (∀ g ∈ S, |y g| ≤ 1) ∧ (∀ g ∈ S ∩ E, y g = f g) ∧
    (∀ g ∈ S \ E, |y g| ≤ β) ∧
    ∀ i ∈ I, ∀ t, |∑ g ∈ S ∩ free key t, x i g * y g| ≤ L

def slot (B : Finset (Finset (Fin m))) (g : Fin m) : Finset (Fin m) := by
  classical exact if h : ∃ d ∈ B, g ∈ d then h.choose else ∅

lemma slot_eq {key : Fin m → ℕ} {B : Finset (Finset (Fin m))} (h : separated key B)
    {d : Finset (Fin m)} (hd : d ∈ B) {g : Fin m} (hg : g ∈ d) : slot B g = d := by
  have e : ∃ l ∈ B, g ∈ l := ⟨d,hd,hg⟩
  unfold slot
  rw [dite_eq_left e]
  exact by_contra fun hn => disjoint_left.mp (h _ e.choose_spec.1 _ hd hn).1 e.choose_spec.2 hg

lemma slot_cases (B : Finset (Finset (Fin m))) (g : Fin m) :
    slot B g ∈ B ∨ slot B g = ∅ := by
  unfold slot
  split
  next h => exact Or.inl h.choose_spec.1
  next => exact Or.inr rfl

def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma sgn_abs (x : ℝ) : |sgn x| = 1 := by unfold sgn; split <;> simp
lemma sgn_mul (x : ℝ) : sgn x * x = |x| := by
  unfold sgn; split
  next h => simp [abs_of_nonneg h]
  next h => simp [abs_of_neg (lt_of_not_ge h)]

def mass (v : Fin m → ℝ) (H d : Finset (Fin m)) := ∑ g ∈ d \ H, |v g|

def proj (v x : Fin m → ℝ) (H d : Finset (Fin m)) : ℝ :=
  (∑ g ∈ d \ H, sgn (v g) * x g) / mass v H d

def fee (v y : Fin m → ℝ) (H d : Finset (Fin m)) : ℝ :=
  (∑ g ∈ d, v g * y g) / mass v H d

def fixup (v y : Fin m → ℝ) (H d : Finset (Fin m)) (g : Fin m) : ℝ :=
  y g - if g ∈ H then 0 else sgn (v g) * fee v y H d

lemma rem_mass (v : Fin m → ℝ) (H d : Finset (Fin m)) :
    mass v H d + (∑ g ∈ d ∩ H, |v g|) = ∑ g ∈ d, |v g| := by
  have e : d \ H = d \ (d ∩ H) := by ext g; simp
  unfold mass
  rw [e]
  exact sum_sdiff inter_subset_left

lemma mass_pos {v : Fin m → ℝ} {H d : Finset (Fin m)} {η : ℝ}
    (hη : η ≤ 1/4) (h : (∑ g ∈ d ∩ H, |v g|) ≤ η * ∑ g ∈ d, |v g|)
    (hp : 0 < ∑ g ∈ d, |v g|) : 0 < mass v H d := by
  linarith [rem_mass v H d, mul_le_mul_of_nonneg_right hη hp.le]

lemma proj_abs {v x : Fin m → ℝ} (H d : Finset (Fin m))
    (hx : ∀ g ∈ d, |x g| ≤ |v g|) : |proj v x H d| ≤ 1 := by
  have h : |∑ g ∈ d \ H, sgn (v g) * x g| ≤ mass v H d := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g hg => ?_)
    rw [abs_mul, sgn_abs, one_mul]
    exact hx g (mem_sdiff.mp hg).1
  have hv : 0 ≤ mass v H d := (abs_nonneg _).trans h
  rw [proj, abs_div, abs_of_nonneg hv]
  rcases hv.eq_or_lt with h0|h0
  · simp [← h0]
  exact (div_le_iff₀ h0).mpr (by simpa using h)

lemma fee_bound {v y : Fin m → ℝ} {H d : Finset (Fin m)} {η β : ℝ}
    (hη : η ≤ 1/4) (he : η ≤ β) (hb : 0 ≤ β)
    (h : (∑ g ∈ d ∩ H, |v g|) ≤ η * ∑ g ∈ d, |v g|)
    (hp : 0 < ∑ g ∈ d, |v g|) (hy : ∀ g ∈ d, |y g| ≤ 1)
    (hz : ∀ g ∈ d \ H, |y g| ≤ β) : |fee v y H d| ≤ 3 * β := by
  have low := mass_pos hη h hp
  have e : (∑ g ∈ d, |v g * y g|) ≤ (∑ g ∈ d ∩ H, |v g|) + mass v H d * β := by
    have h1 : (∑ g ∈ d ∩ H, |v g * y g|) ≤ ∑ g ∈ d ∩ H, |v g| := by
      refine sum_le_sum fun g hg => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hy _ (mem_inter.mp hg).1)
    have h2 : (∑ g ∈ d \ H, |v g * y g|) ≤ mass v H d * β := by
      rw [mass, Finset.sum_mul]
      refine sum_le_sum fun g hg => ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz _ hg) (abs_nonneg _)
    have h3 := sum_union (f := fun g => |v g * y g|)
      (show Disjoint (d \ H) (d ∩ H) from disjoint_sdiff.symm.mono_right inter_subset_right)
    rw [sdiff_union_inter] at h3
    linarith
  have h4 : (∑ g ∈ d, |v g|) ≤ 2 * mass v H d := by
    linarith [rem_mass v H d, mul_le_mul_of_nonneg_right hη hp.le]
  rw [fee, abs_div, abs_of_pos low, div_le_iff₀ low]
  apply (abs_sum_le_sum_abs _ _).trans (e.trans _)
  linarith [mul_le_mul_of_nonneg_left h4 hb, mul_le_mul_of_nonneg_right he hp.le, mul_nonneg hb low.le]

lemma block_cancel (v x y : Fin m → ℝ) (H d : Finset (Fin m))
    (hp : 0 < mass v H d) :
    (∑ g ∈ d, x g * fixup v y H d g) = ∑ g ∈ d, (x g - v g * proj v x H d) * y g := by
  have correct : (∑ g ∈ d, x g * (if g ∈ H then 0 else sgn (v g) * fee v y H d)) =
      (∑ g ∈ d \ H, sgn (v g) * x g) * fee v y H d := by
    rw [Finset.sum_mul]
    have eq : d \ H = d.filter (fun g => g ∉ H) := by ext; simp
    rw [eq, sum_filter]
    apply sum_congr rfl
    intro g _
    by_cases hg : g ∈ H <;> simp [hg]; ring
  have eq2 : (∑ g ∈ d, v g * proj v x H d * y g) =
      (∑ g ∈ d, v g * y g) * proj v x H d := by
    rw [Finset.sum_mul]; apply sum_congr rfl; intros; ring
  simp only [fixup, mul_sub, sub_mul, sum_sub_distrib, correct, eq2]
  unfold fee proj
  field_simp

end
end StreamColor

namespace StreamColor
open Finset
noncomputable section
variable {m n : ℕ}

lemma reduce_pivot {key : Fin m → ℕ} {S : Finset (Fin m)} {I : Finset (Fin n)}
    {x : Fin n → Fin m → ℝ} {p : Fin n} (hx : ∀ i g, |x i g| ≤ 1)
    (hdom : ∀ g ∈ S, ∀ i ∈ I, |x i g| ≤ |x p g|)
    {b s : ℕ} (hb : 0 < b) {W : Finset (Fin m) → ℕ → Prop} (thin : CanThin key W s b)
    {β L : ℝ} (hl : 0 ≤ L) (hβ : 0 ≤ β) (hbig : 4*β ≤ 1) (hsmall : (2:ℝ) / 2^s ≤ β)
    {H : Finset (Fin m)} {k d : ℕ} (bud : W H (s + d + k))
    (ih : ∀ (r : Fin n → Fin m → ℝ), (∀ i g, |r i g| ≤ 1) →
      ∀ H₀, W H₀ (d+k) → ∃ H' ⊆ H₀, W H' k ∧ fit key (I.erase p) S r β L H') :
    ∃ H' ⊆ H, W H' k ∧ fit key I S x (4*β) (2*L+3*(b+1:ℝ)) H' := by
  let v := x p
  have hv (g : Fin m) : 0 ≤ |v g| ∧ |v g| ≤ 1 := ⟨abs_nonneg _,hx p g⟩
  obtain ⟨B,hsep,hsub,hlo,herr⟩ := blocks key S _ hv b hb
  rw [add_assoc] at bud
  obtain ⟨H₀,h₀,bud₀,hsp⟩ := thin B _ hsep hv hlo H _ bud
  have Hmass {D} (hD : D ∈ B) : 0 < ∑ g ∈ D, |v g| :=
    lt_of_lt_of_le (by positivity) (hlo D hD)
  have Hpos {D} (hD : D ∈ B) : 0 < mass v H₀ D :=
    mass_pos (by linarith : (2:ℝ)/2^s ≤ 1/4) (hsp _ hD) (Hmass hD)
  let Z := fun (i : Fin n) g => if i = p then (1:ℝ) else
    if i ∈ I then proj v (x i) H₀ (slot B g) else 0
  have zle (i g) : |Z i g| ≤ 1 := by
    unfold Z
    split_ifs
    · simp
    next _ h =>
      apply proj_abs
      intro j hj
      rcases slot_cases B g with e|e
      · exact hdom j (hsub _ e hj) i h
      · simp [e] at hj
    · simp
  let r := fun i g => (x i g - v g * Z i g)/2
  have hres (i g) : 2 * |r i g| ≤ |x i g| + |v g| := by
    have he : 2 * |r i g| = |x i g - v g * Z i g| := by
      unfold r; rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; ring
    rw [he]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (zle i g)
  obtain ⟨H',h',bud',fit'⟩ := ih r (fun i g => by linarith [hres i g, hx i g, (hv g).2]) H₀ bud₀
  refine ⟨H',h'.trans h₀,bud',fun E hE f hf => ?_⟩
  obtain ⟨y,hy,he,hoff,hr⟩ := fit' E hE f hf
  let u := fun g => fixup v y H₀ (slot B g) g
  have keep (g) (hg : g ∈ S ∩ E) : u g = f g := by
    have hn := h' (hE (mem_inter.mp hg).2)
    simp [u, fixup, hn, he _ hg]
  have outside (g) (hg : g ∈ S \ E) : |u g| ≤ 4 * β := by
    have hk : |fee v y H₀ (slot B g)| ≤ 3 * β := by
      rcases slot_cases B g with a|a
      · apply fee_bound (by linarith : (2:ℝ)/2^s ≤ 1/4) hsmall hβ (hsp _ a) (Hmass a)
        · exact fun j hj => hy j (hsub _ a hj)
        · intro j hj
          obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
          exact hoff _ (mem_sdiff.mpr ⟨hsub _ a h1, fun hj => h2 (h' (hE hj))⟩)
      · rw [a]; simp [fee,hβ]
    unfold u fixup
    apply (abs_sub _ _).trans
    split
    · rw [abs_zero]; linarith [hoff g hg]
    · rw [abs_mul, sgn_abs]; linarith [hoff g hg]
  have hbound (g) (hg : g ∈ S) : |u g| ≤ 1 := by
    by_cases e : g ∈ E
    · rw [keep g (mem_inter.mpr ⟨hg,e⟩)]; exact hf _
    exact (outside g (mem_sdiff.mpr ⟨hg,e⟩)).trans hbig
  refine ⟨u, hbound, keep, outside, fun i hi t => ?_⟩
  have herr' : |∑ g ∈ S ∩ free key t, (x i g * u g - 2 * (r i g * y g))| ≤ 3 * (b+1:ℝ) := by
    refine herr _ ?_ ?_ t
    · intro g hg
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)]
      have h1 := mul_le_of_le_one_right (abs_nonneg (x i g)) (hbound _ hg)
      have h2 := mul_le_of_le_one_right (abs_nonneg (r i g)) (hy _ hg)
      linarith [hres i g, show |x i g| ≤ |v g| from hdom g hg i hi]
    · intro D hD
      rw [sum_sub_distrib, sub_eq_zero]
      calc
        _ = ∑ g ∈ D, x i g * fixup v y H₀ D g :=
          sum_congr rfl fun g hg => by rw [show u g = _ from congrArg
            (fun A => fixup v y H₀ A g) (slot_eq hsep hD hg)]
        _ = _ := by
          rw [block_cancel v _ _ _ _ (Hpos hD)]
          apply sum_congr rfl
          intro g hg
          have hz : Z i g = proj v (x i) H₀ D := by
            unfold Z
            rw [slot_eq hsep hD hg, ite_eq_left hi]
            split
            next e =>
              subst i
              change 1 = proj v v H₀ D
              simp only [proj, sgn_mul]
              exact (div_self (Hpos hD).ne').symm
            · rfl
          unfold r; rw [hz]; ring
  have hr' : |∑ g ∈ S ∩ free key t, r i g * y g| ≤ L := by
    by_cases e : i = p
    · subst i
      simpa [r,v,Z] using hl
    exact hr i (mem_erase.mpr ⟨e,hi⟩) t
  rw [sum_sub_distrib, ← Finset.mul_sum] at herr'
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp herr').1, (abs_le.mp herr').2, (abs_le.mp hr').1,
    (abs_le.mp hr').2]

end
end StreamColor

namespace StreamColor
open Finset
noncomputable section
variable {m n : ℕ}

/-- The budget counts halvings; the error is the scalar prefix error. -/
def steps (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => (q+1) * (s + steps s q)

def slack (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => (q+1) * (2 * slack b q + 3 * (b+1))

lemma spend {W : Finset (Fin m) → ℕ → Prop} {C : Fin n → Finset (Fin m) → Prop}
    {d : ℕ} {I : Finset (Fin n)}
    (hc : ∀ i H H', H' ⊆ H → C i H → C i H')
    (h : ∀ i ∈ I, ∀ H k, W H (d+k) → ∃ H' ⊆ H, W H' k ∧ C i H') :
    ∀ H k, W H (I.card*d+k) → ∃ H' ⊆ H, W H' k ∧ ∀ i ∈ I, C i H' := by
  induction I using Finset.induction_on with
  | empty => exact fun H _ h0 => ⟨H,Subset.rfl,by simpa using h0, by simp⟩
  | @insert i I hi ih =>
    intro H k h0
    rw [card_insert_of_notMem hi, add_mul, one_mul, add_assoc] at h0
    obtain ⟨H₁,sub₁,b₁,c₁⟩ := ih (fun j hj => h j (mem_insert_of_mem hj)) H _ h0
    obtain ⟨H₂,sub₂,b₂,c₂⟩ := h i (mem_insert_self _ _) H₁ _ b₁
    refine ⟨H₂,sub₂.trans sub₁,b₂,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|hj'
    · exact c₂
    exact hc _ _ _ sub₂ (c₁ _ hj')

lemma combine {key : Fin m → ℕ} {S H : Finset (Fin m)} {I : Finset (Fin n)}
    {x : Fin n → Fin m → ℝ} {β L : ℝ} (a : Fin m → Fin n) (ha : ∀ g, a g ∈ I)
    (h : ∀ p ∈ I, fit key I (S.filter fun g => a g = p) x β L H) :
    fit key I S x β (I.card * L) H := by
  intro E hE f hf
  have hlocal (p : Fin n) : ∃ y : Fin m → ℝ,
      (∀ g ∈ S, a g = p → |y g| ≤ 1) ∧ (∀ g ∈ S ∩ E, a g = p → y g = f g) ∧
      (∀ g ∈ S \ E, a g = p → |y g| ≤ β) ∧
      (p ∈ I → ∀ i ∈ I, ∀ t, |∑ g ∈ (S ∩ free key t).filter (fun g => a g = p),
        x i g * y g| ≤ L) := by
    by_cases hp : p ∈ I
    · obtain ⟨y,hy,he,ho,hl⟩ := h p hp E hE f hf
      refine ⟨y, fun g hg e => hy _ (mem_filter.mpr ⟨hg,e⟩), ?_, ?_, ?_⟩
      · intro g hg e
        obtain ⟨hs,he'⟩ := mem_inter.mp hg
        exact he _ (mem_inter.mpr ⟨mem_filter.mpr ⟨hs,e⟩,he'⟩)
      · intro g hg e
        obtain ⟨hs,he'⟩ := mem_sdiff.mp hg
        exact ho _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,e⟩,he'⟩)
      · intro _ i hi t
        have eq : (S ∩ free key t).filter (fun g => a g = p) =
            (S.filter (fun g => a g = p)) ∩ free key t := by ext; simp [and_assoc,and_comm]
        rw [eq]; exact hl _ hi _
    · have hn (g : Fin m) : a g ≠ p := fun e => hp (e ▸ ha g)
      exact ⟨0, fun g _ e => (hn g e).elim, fun g _ e => (hn g e).elim,
        fun g _ e => (hn g e).elim, fun e => (hp e).elim⟩
  choose y hy he ho hl using hlocal
  refine ⟨fun g => y (a g) g, fun g hg => hy _ _ hg rfl, fun g hg => he _ _ hg rfl,
    fun g hg => ho _ _ hg rfl, fun i hi t => ?_⟩
  rw [← sum_fiberwise_of_maps_to (s := S ∩ free key t) (fun g _ => ha g)]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  apply le_trans _ (hl p hp i hi t)
  apply le_of_eq; congr 1
  exact sum_congr rfl fun g hg => by simp only [(mem_filter.mp hg).2]

/-- The last mask can be further reduced, and the scalar prescription is chosen
only after all pivot classes have been handled. -/
theorem scalar {key : Fin m → ℕ} {W : Finset (Fin m) → ℕ → Prop} {s b : ℕ}
    (thin : CanThin key W s b) (hb : 0 < b) (q : ℕ) (I : Finset (Fin n)) (card : I.card = q)
    (bound : (4:ℝ)^q * (2 / 2^s) ≤ 1) (S : Finset (Fin m)) (x : Fin n → Fin m → ℝ)
    (hx : ∀ i g, |x i g| ≤ 1) (H : Finset (Fin m)) (k : ℕ) (bud : W H (steps s q+k)) :
    ∃ H' ⊆ H, W H' k ∧ fit key I S x (4^q * (2 / 2^s)) (slack b q) H' := by
  induction q generalizing I S x H k with
  | zero =>
    rw [card_eq_zero.mp card]
    refine ⟨H, Subset.rfl, by simpa [steps] using bud, fun E _ f hf =>
      ⟨fun g => if g ∈ E then f g else 0, ?_, ?_, ?_, by simp⟩⟩
    · intro g _; dsimp only; split
      · exact hf g
      · simp
    · exact fun _ hg => ite_eq_left (mem_inter.mp hg).2
    · intro g hg
      simp only [ite_eq_right (mem_sdiff.mp hg).2, abs_zero]
      positivity
  | succ q ih =>
    let β := (4:ℝ)^q * (2 / 2^s)
    have mult : (4:ℝ)^(q+1) * (2 / 2^s) = 4 * β := by unfold β; rw [pow_succ]; ring
    rw [mult] at bound ⊢
    have hβ : 0 ≤ β := by unfold β; positivity
    have hsm : (2:ℝ)/2^s ≤ β := le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))
    have hn : I.Nonempty := card_pos.mp (by omega)
    choose a ha hmax using fun g : Fin m => exists_max_image I (fun j => |x j g|) hn
    let C := fun p H' => fit key I (S.filter fun g => a g = p) x (4*β)
      (2*(slack b q:ℝ)+3*(b+1:ℝ)) H'
    have mono : ∀ i H H', H' ⊆ H → C i H → C i H' :=
      fun _ _ _ sub h E hE => h E (hE.trans sub)
    have step : ∀ p ∈ I, ∀ H k, W H (s+steps s q+k) → ∃ H' ⊆ H, W H' k ∧ C p H' := by
      intro p hp H₀ k₀ h₀
      have hd (g) (hg : g ∈ S.filter (fun g => a g = p)) (i) (hi : i ∈ I) : |x i g| ≤ |x p g| := by
        rw [← (mem_filter.mp hg).2]; exact hmax g i hi
      apply reduce_pivot hx hd hb thin (by positivity : (0:ℝ) ≤ slack b q) hβ bound hsm h₀
      exact fun r hr H₁ h₁ => ih _ (by rw [card_erase_of_mem hp,card]; omega)
        (by change β ≤ 1; linarith) _ r hr H₁ k₀ h₁
    rw [steps, ← card] at bud
    obtain ⟨H',sub,bd,ret⟩ := spend mono step H k (by simpa [card] using bud)
    refine ⟨H',sub,bd,?_⟩
    have out := combine a ha ret
    simpa only [card, slack, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using out

end
end StreamColor

namespace StreamColor
open Finset

namespace FloatingAux
noncomputable section
variable {m n : ℕ}

/-- Rows with two distinct positive entries can transfer mass between them. -/
private def mixed (p : Fin m → Fin n → ℝ) (g : Fin m) : Prop :=
  ∃ a b, a ≠ b ∧ 0 < p g a ∧ 0 < p g b

private def floating (p : Fin m → Fin n → ℝ) (s : Finset (Fin m)) : Finset (Fin m) := by
  classical
  exact s.filter (mixed p)

private theorem mem_floating {p : Fin m → Fin n → ℝ} {s : Finset (Fin m)} {g : Fin m} :
    g ∈ floating p s ↔ g ∈ s ∧ mixed p g := by
  classical
  exact mem_filter

private def occupied (p : Fin m → Fin n → ℝ) : Finset (Fin m × Fin n) :=
  univ.filter fun z => 0 < p z.1 z.2

private theorem mem_live {p : Fin m → Fin n → ℝ} {z : Fin m × Fin n} :
    z ∈ occupied p ↔ 0 < p z.1 z.2 := by
  simp [occupied]

/-- One transfer vector per floating row, with one coordinate per pair `(i,c)`.
    A dependence preserves all these coordinates on every superset of `s`. -/
private theorem direction (x : Fin n → Fin m → ℝ) (p : Fin m → Fin n → ℝ)
    (s : Finset (Fin m)) (hs : ∀ g ∈ s, mixed p g) (hc : n ^ 2 < s.card) :
    ∃ d : Fin m → Fin n → ℝ, (∀ g c, d g c ≠ 0 → 0 < p g c) ∧
      (∀ g, ∑ c, d g c = 0) ∧ (∃ g c, 0 < d g c) ∧
      ∀ t : Finset (Fin m), s ⊆ t → ∀ i c, ∑ g ∈ t, x i g * d g c = 0 := by
  choose a b hab ha hb using fun g : ↥s => hs g g.property
  let u : ↥s → Fin n → ℝ := fun g c =>
    (if a g = c then 1 else 0) - (if b g = c then 1 else 0)
  let v : ↥s → (Fin n × Fin n → ℝ) := fun g z => x z.1 g * u g z.2
  have dep : ¬LinearIndependent ℝ v := by
    intro h
    have le := h.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, ← pow_two] at le
    exact hc.not_ge le
  obtain ⟨w, hw, g₀, hn⟩ := Fintype.not_linearIndependent_iff.mp dep
  let d : Fin m → Fin n → ℝ := fun g c =>
    if h : g ∈ s then w ⟨g, h⟩ * u ⟨g, h⟩ c else 0
  have inside (g : ↥s) (c : Fin n) : d g c = w g * u g c := by simp [d, g.property]
  have outside (g : Fin m) (hg : g ∉ s) (c : Fin n) : d g c = 0 := by simp [d, hg]
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro g c hd
    by_cases hg : g ∈ s
    · let z : ↥s := ⟨g, hg⟩
      by_cases h₁ : a z = c
      · exact h₁ ▸ ha z
      by_cases h₂ : b z = c
      · exact h₂ ▸ hb z
      exfalso
      apply hd
      change d z c = 0
      rw [inside]
      simp [u, h₁, h₂]
    · exact (hd (outside g hg c)).elim
  · intro g
    by_cases hg : g ∈ s
    · let z : ↥s := ⟨g, hg⟩
      change ∑ c, d z c = 0
      simp only [inside, ← mul_sum]
      simp [u, sum_sub_distrib]
    · exact sum_eq_zero fun c _ => outside g hg c
  · rcases lt_or_gt_of_ne hn with hl | hr
    · refine ⟨g₀, b g₀, ?_⟩
      rw [inside]
      simp [u, hab g₀, hl]
    · refine ⟨g₀, a g₀, ?_⟩
      rw [inside]
      simp [u, (hab g₀).symm, hr]
  · intro t hst i c
    have he := congrFun hw (i, c)
    rw [Finset.sum_apply] at he
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, v] at he
    rw [← sum_subset hst (fun g _ hg => by rw [outside g hg, mul_zero]),
      sum_subtype s (p := fun g => g ∈ s) (fun _ => Iff.rfl)]
    refine (sum_congr rfl fun g _ => ?_).trans he
    rw [inside, mul_left_comm]

/-- Move until the first active entry hits zero. The support strictly shrinks
    while all row sums and all totals on supersets of `s` remain fixed. -/
private theorem shrink (x : Fin n → Fin m → ℝ) (p : Fin m → Fin n → ℝ)
    (hp : ∀ g c, 0 ≤ p g c) (ht : ∀ g, ∑ c, p g c = 1)
    (s : Finset (Fin m)) (hs : ∀ g ∈ s, mixed p g) (hc : n ^ 2 < s.card) :
    ∃ q : Fin m → Fin n → ℝ, (∀ g c, 0 ≤ q g c) ∧ (∀ g, ∑ c, q g c = 1) ∧
      occupied q ⊂ occupied p ∧ ∀ t : Finset (Fin m), s ⊆ t → ∀ i c,
        ∑ g ∈ t, x i g * q g c = ∑ g ∈ t, x i g * p g c := by
  obtain ⟨d, hd, hrow, ⟨g₀, c₀, h₀⟩, hsum⟩ := direction x p s hs hc
  let E := (univ : Finset (Fin m × Fin n)).filter fun z => 0 < d z.1 z.2
  have he (z : Fin m × Fin n) : z ∈ E ↔ 0 < d z.1 z.2 := by simp [E]
  obtain ⟨z, hz, hmin⟩ := exists_min_image E (fun y => p y.1 y.2 / d y.1 y.2)
    ⟨(g₀, c₀), (he _).mpr h₀⟩
  have hdz := (he z).mp hz
  have hpz := hd _ _ hdz.ne'
  let a := p z.1 z.2 / d z.1 z.2
  have ha : 0 < a := div_pos hpz hdz
  let q := fun g c => p g c - a * d g c
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro g c
    apply sub_nonneg.mpr
    rcases lt_or_ge 0 (d g c) with h | h
    · exact (le_div_iff₀ h).mp (hmin (g, c) ((he _).mpr h))
    · exact (mul_nonpos_of_nonneg_of_nonpos ha.le h).trans (hp g c)
  · intro g
    dsimp only [q]
    rw [sum_sub_distrib, ← mul_sum, hrow, mul_zero, sub_zero, ht]
  · constructor
    · intro y hy
      apply mem_live.mpr
      by_cases h : d y.1 y.2 = 0
      · simpa only [q, h, mul_zero, sub_zero] using mem_live.mp hy
      · exact hd _ _ h
    · intro h
      have hqz : q z.1 z.2 = 0 := by
        dsimp only [q, a]
        rw [div_mul_cancel₀ _ hdz.ne', sub_self]
      exact (mem_live.mp (h (mem_live.mpr hpz : z ∈ occupied p))).ne' hqz
  · intro t hst i c
    calc
      _ = ∑ g ∈ t, (x i g * p g c - a * (x i g * d g c)) := by
        refine sum_congr rfl fun g _ => ?_
        dsimp only [q]
        rw [mul_sub, mul_left_comm (x i g) a]
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, hsum t hst i c, mul_zero, sub_zero]

/-- Rows outside the floating set already have a forced owner. On each
    remaining row the absolute error of a supported choice is at most one. -/
private theorem small_error (x : Fin n → Fin m → ℝ) (p : Fin m → Fin n → ℝ)
    (hx : ∀ i g, |x i g| ≤ 1) (hp : ∀ g c, 0 ≤ p g c) (ht : ∀ g, ∑ c, p g c = 1)
    (owner : Fin m → Fin n) (ho : ∀ g, 0 < p g (owner g))
    (s : Finset (Fin m)) (hc : (floating p s).card ≤ n ^ 2) (i c : Fin n) :
    |∑ g ∈ s, x i g * ((if owner g = c then (1 : ℝ) else 0) - p g c)| ≤ (n : ℝ) ^ 2 := by
  let w := fun g => x i g * ((if owner g = c then (1 : ℝ) else 0) - p g c)
  have hsub : floating p s ⊆ s := fun _ hg => (mem_floating.mp hg).1
  have forced (g : Fin m) (hg : g ∈ s) (h : g ∉ floating p s) : w g = 0 := by
    have off (b : Fin n) (hb : b ≠ owner g) : p g b = 0 := by
      rcases (hp g b).eq_or_lt with he | hpos
      · exact he.symm
      · exact (h (mem_floating.mpr ⟨hg, owner g, b, hb.symm, ho g, hpos⟩)).elim
    have one : p g (owner g) = 1 :=
      (sum_eq_single_of_mem (owner g) (mem_univ _) (fun b _ hb => off b hb)).symm.trans (ht g)
    have e : (if owner g = c then (1 : ℝ) else 0) = p g c := by
      by_cases he : owner g = c
      · rw [ite_eq_left he, ← he, one]
      · rw [ite_eq_right he, off c (Ne.symm he)]
    dsimp only [w]
    rw [e, sub_self, mul_zero]
  have bound (g : Fin m) : |w g| ≤ 1 := by
    have hu : p g c ≤ 1 :=
      (single_le_sum (f := p g) (fun b _ => hp g b) (mem_univ c)).trans_eq (ht g)
    have hδ : (if owner g = c then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
      split <;> simp
    dsimp only [w]
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (hx i g) (abs_nonneg _)).trans ?_
    rw [one_mul]
    simpa only [sub_zero] using abs_sub_le_of_le_of_le hδ.1 hδ.2 (hp g c) hu
  change |∑ g ∈ s, w g| ≤ (n : ℝ) ^ 2
  rw [← sum_subset hsub forced]
  calc
    _ ≤ ∑ g ∈ floating p s, |w g| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ floating p s, (1 : ℝ) := sum_le_sum fun g _ => bound g
    _ = ((floating p s).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (n : ℝ) ^ 2 := by rw [← Nat.cast_pow]; exact Nat.cast_le.mpr hc

end
end FloatingAux

open FloatingAux in
/-- Round a finite probability table inside its support. Every key prefix has
    discrepancy at most `n²` simultaneously for all test rows and colors. -/
theorem rounding {m n : ℕ} (hn : 0 < n) (key : Fin m → ℕ) (x : Fin n → Fin m → ℝ)
    (p : Fin m → Fin n → ℝ) (hx : ∀ i g, |x i g| ≤ 1) (hp : ∀ g c, 0 ≤ p g c)
    (ht : ∀ g, ∑ c, p g c = 1) :
    ∃ owner : Fin m → Fin n, (∀ g, 0 < p g (owner g)) ∧ ∀ t : ℕ, ∀ i c : Fin n,
      |∑ g ∈ univ.filter (fun g => key g < t),
        x i g * ((if owner g = c then (1 : ℝ) else 0) - p g c)| ≤ (n : ℝ) ^ 2 := by
  classical
  let pref (t : ℕ) := univ.filter fun g => key g < t
  induction p using (measure fun r : Fin m → Fin n → ℝ => (occupied r).card).wf.induction with
  | h p ih =>
    by_cases large : ∃ t, n ^ 2 < (floating p (pref t)).card
    · -- Use the first large prefix, including every row tied at its last key.
      let t₀ := Nat.find large
      let s := floating p (pref t₀)
      have hs : ∀ g ∈ s, mixed p g := fun _ h => (mem_floating.mp h).2
      obtain ⟨q, hq, htq, sub, same⟩ := shrink x p hp ht s hs (Nat.find_spec large)
      obtain ⟨owner, ho, err⟩ := ih q (card_lt_card sub) hq htq
      have supported (g : Fin m) : 0 < p g (owner g) :=
        mem_live.mp (sub.1 (mem_live.mpr (ho g) : (g, owner g) ∈ occupied q))
      refine ⟨owner, supported, fun t i c => ?_⟩
      rcases lt_or_ge t t₀ with h | h
      · -- Earlier prefixes need no cancellation: only their floating rows matter.
        exact small_error x p hx hp ht owner supported (pref t)
          (le_of_not_gt (Nat.find_min large h)) i c
      · have hst : s ⊆ pref t := by
          intro g hg
          have hg₀ := (mem_filter.mp (mem_floating.mp hg).1).2
          exact mem_filter.mpr ⟨mem_univ _, hg₀.trans_le h⟩
        have he := err t i c
        simp only [mul_sub, sum_sub_distrib] at he ⊢
        rw [same (pref t) hst i c] at he
        exact he
    · -- All prefixes are small, so any supported choice works.
      have pick (g : Fin m) : ∃ c, 0 < p g c := by
        obtain ⟨c, _, hmax⟩ := exists_max_image univ (p g) ⟨⟨0, hn⟩, mem_univ _⟩
        refine ⟨c, ?_⟩
        by_contra! h
        have hle : ∑ b, p g b ≤ 0 := sum_nonpos fun b hb => (hmax b hb).trans h
        rw [ht] at hle
        exact zero_lt_one.not_ge hle
      choose owner ho using pick
      exact ⟨owner, ho, fun t => small_error x p hx hp ht owner ho (pref t)
        (le_of_not_gt fun h => large ⟨t, h⟩)⟩

end StreamColor

/-! Center the extensions across colors and use the support-preserving rounding. -/
namespace StreamColor
open Finset
noncomputable section
variable {m n : ℕ}

def hit (i j : Fin n) := if i = j then (1:ℝ) else 0

theorem colored {key : Fin m → ℕ} {x : Fin n → Fin m → ℝ} {β L : ℝ} {H : Finset (Fin m)}
    (hn : 0 < n) (hsmall : 2 * β ≤ 1 / n) (hx : ∀ i g, |x i g| ≤ 1)
    (h : fit key univ univ x β L H) (tag : Fin m → Fin n) :
    ∃ owner : Fin m → Fin n, (∀ g ∈ H, owner g = tag g) ∧
      ∀ t i c d, |∑ g ∈ free key t, x i g * (hit (owner g) d - hit (owner g) c)| ≤
        2 * (L + (n : ℝ)^2) := by
  have hn' : (0:ℝ) < n := by positivity
  have hb (c : Fin n) := h H Subset.rfl (fun g => hit (tag g) c)
    (fun g => by unfold hit; split <;> simp)
  choose y _ he ho hl using hb
  let avg := fun g => (∑ c, y c g) / n
  let p := fun g c => 1/(n:ℝ) + y c g - avg g
  have hs (g) (hg : g ∈ H) (c) : p g c = hit (tag g) c := by
    have heq (d) := he d g (mem_inter.mpr ⟨mem_univ _,hg⟩)
    simp only [p,avg,heq,hit, Fintype.sum_ite_eq]
    ring
  have pos (g c) : 0 ≤ p g c := by
    by_cases e : g ∈ H
    · rw [hs g e]; unfold hit; split <;> simp
    have hy (j) := abs_le.mp (ho j g (mem_sdiff.mpr ⟨mem_univ _,e⟩))
    have havg : avg g ≤ β := by
      unfold avg
      apply (div_le_iff₀ hn').mpr
      have hh := sum_le_sum (s := univ) (fun j _ => (hy j).2)
      simpa [mul_comm] using hh
    unfold p
    linarith [(hy c).1]
  have sum1 (g) : ∑ c, p g c = 1 := by
    simp only [p,avg,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp; ring
  obtain ⟨owner,hw,hm⟩ := rounding hn key x p hx pos sum1
  refine ⟨owner, ?_, fun t i c d => ?_⟩
  · intro g hg
    have e := hw g
    rw [hs g hg] at e
    by_contra ne
    simp [hit,Ne.symm ne] at e
  let z := fun a g => x i g * (hit (owner g) a - p g a)
  let l := fun a g => x i g * y a g
  have hy (a) : |∑ g ∈ free key t, l a g| ≤ L := by
    simpa only [l, univ_inter] using hl a i (mem_univ _) t
  have hz (a) : |∑ g ∈ free key t, z a g| ≤ (n : ℝ)^2 := hm t i a
  have heq : (∑ g ∈ free key t, x i g * (hit (owner g) d - hit (owner g) c)) =
      (∑ g ∈ free key t, z d g) - (∑ g ∈ free key t, z c g) +
      ((∑ g ∈ free key t, l d g) - ∑ g ∈ free key t, l c g) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    unfold z l p
    ring
  rw [heq,abs_le]
  constructor <;> linarith [abs_le.mp (hy c),abs_le.mp (hy d),abs_le.mp (hz c),abs_le.mp (hz d)]

end
end StreamColor

/-! Undo the normalization by summation by parts. Keys need not be distinct. -/
namespace StreamColor
open Finset
noncomputable section
variable {m n : ℕ}

def scale (key : Fin m → ℕ) (v : Fin m → ℝ) (t : ℕ) : ℝ :=
  if h : (free key t).Nonempty then (free key t).sup' h v else 0

lemma below_scale {key : Fin m → ℕ} {t : ℕ} {g : Fin m} (v : Fin m → ℝ)
    (h : g ∈ free key t) : v g ≤ scale key v t := by
  rw [scale,dite_eq_left (show (free key t).Nonempty from ⟨_,h⟩)]
  exact le_sup' v h

lemma scale_nn (key : Fin m → ℕ) {v : Fin m → ℝ} (hv : ∀ g, 0 ≤ v g) (t : ℕ) :
    0 ≤ scale key v t := by
  by_cases e : (free key t).Nonempty
  · obtain ⟨g,hg⟩ := e
    exact (hv g).trans (below_scale _ hg)
  · simp [scale,e]

lemma scale_le {key : Fin m → ℕ} {v : Fin m → ℝ} {t : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (h : ∀ g ∈ free key t, v g ≤ x) : scale key v t ≤ x := by
  unfold scale; split
  next a => exact sup'_le a v h
  next => exact hx

lemma free_mono (key : Fin m → ℕ) (t : ℕ) : free key t ⊆ free key (t+1) :=
  fun _ h => mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_of_lt (mem_filter.mp h).2⟩

def scaled (key : Fin m → ℕ) (v : Fin m → ℝ) (g : Fin m) : ℝ := v g / scale key v (key g+1)

lemma scale_good (key : Fin m → ℕ) {v : Fin m → ℝ} (hv : ∀ g, 0 ≤ v g) (g : Fin m) :
    |scaled key v g| ≤ 1 ∧ scale key v (key g+1) * scaled key v g = v g := by
  have h : v g ≤ scale key v (key g+1) := below_scale _ (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  have hp := scale_nn key hv (key g+1)
  unfold scaled
  rcases hp.eq_or_lt with e|e
  · have hz := le_antisymm (h.trans_eq e.symm) (hv g)
    simp [hz]
  rw [abs_of_nonneg (div_nonneg (hv _) e.le)]
  exact ⟨(div_le_iff₀ e).mpr (by simpa using h),mul_div_cancel₀ _ e.ne'⟩

lemma unscale {key : Fin m → ℕ} {v : Fin m → ℝ} (hv : ∀ g, 0 ≤ v g)
    (a : Fin m → ℝ) {F : ℝ}
    (h : ∀ t, |∑ g ∈ free key t, scaled key v g * a g| ≤ F) (t : ℕ) :
    (∑ g ∈ free key t, v g * a g) ≤ 2 * F * scale key v t := by
  let sumAt := fun t => ∑ g ∈ free key t, scaled key v g * a g
  let raw := fun t => ∑ g ∈ free key t, v g * a g
  have hh (u : ℕ) : -F ≤ sumAt u ∧ sumAt u ≤ F := abs_le.mp (h u)
  have aux (u : ℕ) : raw u ≤ scale key v u * (F + sumAt u) := by
    induction u with
    | zero =>
      have h0 : free key 0 = ∅ := by simp [free]
      simp [raw, scale, h0]
    | succ t ih =>
      have le : scale key v t ≤ scale key v (t+1) :=
        scale_le (scale_nn key hv _) (fun _ hg => below_scale _ (free_mono key t hg))
      have eq : raw (t+1) - raw t = scale key v (t+1) * (sumAt (t+1) - sumAt t) := by
        unfold raw sumAt
        rw [← sum_sdiff_eq_sub (free_mono key t), ← sum_sdiff_eq_sub (free_mono key t), Finset.mul_sum]
        apply sum_congr rfl
        intro g hg
        have he : key g = t := by
          simp only [free,mem_sdiff,mem_filter,mem_univ,true_and] at hg
          omega
        rw [← mul_assoc]
        have hr := (scale_good key hv g).2
        rw [he] at hr
        rw [hr]
      linarith [mul_le_mul_of_nonneg_right le (by linarith [(hh t).1] : 0 ≤ F + sumAt t)]
  change raw t ≤ _
  linarith [aux t,mul_le_mul_of_nonneg_left (hh t).2 (scale_nn key hv t)]

/-- No good is thrown away from the allocation. The exception list can be
ignored on the larger side of each comparison, simultaneously. -/
theorem cash_out {key : Fin m → ℕ} {e : Fin n → Fin m → ℕ} {A : Fin n → Finset (Fin m)}
    {v : Fin n → Fin m → ℝ} {L J : ℕ} {H : Finset (Fin m)}
    (hl : Lists v key e A L) (hv : ∀ i g, 0 ≤ v i g)
    (hits : plentiful key e A H J) (owner : Fin m → Fin n)
    (pres : ∀ i, ∀ g ∈ A i ∩ H, owner g = i)
    (h : ∀ i j t, (∑ g ∈ free key t, v i g * (hit (owner g) j - hit (owner g) i)) ≤
      J * scale key (v i) t) (i j : Fin n) (t : ℕ) (ht : t ≤ m) :
    (∑ g ∈ (free key t).filter (fun g => owner g = j), v i g) ≤
      ∑ g ∈ univ.filter (fun g => g.val < t ∧ owner g = i), v i g := by
  by_cases hfree : (free key t).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hfree, filter_empty, sum_empty]
    exact sum_nonneg fun g _ => hv i g
  let T := (A i ∩ live (e i) t) ∩ H
  let R := (free key t).filter fun g => owner g = i
  have ne (g) (hg : g ∈ T) : g.val < t ∧ t ≤ key g ∧ owner g = i := by
    obtain ⟨ha,hh⟩ := mem_inter.mp hg
    obtain ⟨hb,hc⟩ := mem_inter.mp ha
    obtain ⟨hd,he⟩ := (mem_filter.mp hc).2
    exact ⟨hd,he.trans (hl.span i g).2,pres i g (mem_inter.mpr ⟨hb,hh⟩)⟩
  have hdis : Disjoint R T := disjoint_left.mpr fun g hr hg =>
    (mem_filter.mp (mem_filter.mp hr).1).2.not_ge (ne g hg).2.1
  have sub : R ∪ T ⊆ univ.filter (fun g => g.val < t ∧ owner g = i) := by
    intro g hg
    apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hg with hr|ha
    · obtain ⟨h1,h2⟩ := mem_filter.mp hr
      exact ⟨lt_of_le_of_lt (hl.start g) (mem_filter.mp h1).2,h2⟩
    · exact ⟨(ne _ ha).1,(ne _ ha).2.2⟩
  have high : (J:ℝ) * scale key (v i) t ≤ ∑ g ∈ T, v i g := by
    have hj : J ≤ T.card := hits i t ht hfree
    have hj' : (J:ℝ) ≤ T.card := by exact_mod_cast hj
    apply (mul_le_mul_of_nonneg_right hj' (scale_nn key (hv i) t)).trans
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro g hg
    exact scale_le (hv _ _) (hl.heavy i t ht g (mem_inter.mp (mem_inter.mp hg).1).2)
  have low := h i j t
  simp only [mul_sub, hit, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_filter] at low
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => hv i g))
  rw [sum_union hdis,add_comm]
  exact sub_le_iff_le_add.mp (low.trans high)

end
end StreamColor

namespace StreamColor
open Finset BoundlessResearch.Round48.TemporalFairDivision
noncomputable section
variable {m n : ℕ}

lemma prescribe {key : Fin m → ℕ} {e : Fin n → Fin m → ℕ} {A : Fin n → Finset (Fin m)}
    {v : Fin n → Fin m → ℝ} {L : ℕ} (hl : Lists v key e A L) (hn : 0 < n) :
    ∃ tag : Fin m → Fin n, ∀ i, ∀ g ∈ A i, tag g = i := by
  classical
  have h (g : Fin m) : ∃ i, ∀ j, g ∈ A j → i = j := by
    by_cases h : ∃ j, g ∈ A j
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun j hj => by_contra fun ne => disjoint_left.mp (hl.disj _ _ ne) hi hj⟩
    exact ⟨⟨0,hn⟩, fun j hj => (h ⟨j,hj⟩).elim⟩
  choose tag good using h
  exact ⟨tag,fun i g hg => good g i hg⟩

lemma obtain_owner {v : Fin n → Fin m → ℝ} {key : Fin m → ℕ} {e : Fin n → Fin m → ℕ}
    {A : Fin n → Finset (Fin m)} {L s b J : ℕ} (hn : 0 < n) (hv : ∀ i g, 0 ≤ v i g)
    (lists : Lists v key e A L) (enough : budget key e A J univ (steps s n))
    (thin : CanThin key (budget key e A J) s b) (hb : 0 < b)
    (small : 2 * ((4:ℝ)^n * (2 / 2^s)) ≤ 1/n) (big : 4 * (slack b n + n^2) ≤ J) :
    ∃ owner : Fin m → Fin n, TemporalEFc v owner L := by
  have sm : (4:ℝ)^n * (2 / 2^s) ≤ 1 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) this]
  let x := fun i => scaled key (v i)
  have hx : ∀ i g, |x i g| ≤ 1 := fun i g => (scale_good key (hv i) g).1
  obtain ⟨H,_,hits,he⟩ := scalar thin hb n univ (by simp) sm univ x hx univ 0 enough
  have hits' : plentiful key e A H J := by simpa [budget] using hits
  obtain ⟨tag,htag⟩ := prescribe lists hn
  obtain ⟨owner, hkeep, bound⟩ := colored hn small hx he tag
  refine ⟨owner, fun t ht i j => ?_⟩
  let X := prefixBundle owner t j ∩ live key t
  refine ⟨X,inter_subset_left,(card_le_card inter_subset_right).trans (lists.size t),?_⟩
  have sub : prefixBundle owner t j \ X = (free key t).filter (fun g => owner g = j) := by
    ext g
    have := lists.start g
    simp only [prefixBundle,X,live,free,mem_sdiff,mem_inter,mem_filter,mem_univ,true_and]
    by_cases e : owner g = j <;> simp [e]; omega
  unfold utility
  rw [sub]
  apply cash_out lists hv hits' owner (fun i g h => (hkeep g (mem_inter.mp h).2).trans
    (htag i g (mem_inter.mp h).1)) _ i j t ht
  intro i j t
  have key_bound := unscale (key := key) (hv i) (fun g => hit (owner g) j - hit (owner g) i)
    (fun u => bound u i i j) t
  apply key_bound.trans
  apply mul_le_mul_of_nonneg_right _ (scale_nn key (hv i) _)
  have h' : 4 * ((slack b n:ℝ) + (n:ℝ)^2) ≤ J := by exact_mod_cast big
  linarith

lemma small_ratio (n : ℕ) (hn : 0 < n) :
    2 * ((4:ℝ)^n * (2 / 2^(4*n+1))) ≤ 1 / n := by
  have ha : (2:ℝ) * n ≤ 4^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      by_cases hz : n = 0
      · subst n; norm_num
      have := ih (by omega)
      have lo : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
  have heq : (2:ℝ)^(4*n+1) = 2 * (4^n)^2 := by
    rw [pow_succ, pow_mul, ← pow_mul (4:ℝ) n 2, mul_comm n 2, pow_mul (4:ℝ)]
    norm_num; ring
  rw [heq]
  have hp : (0:ℝ) < n := by positivity
  field_simp
  linarith

/-- All constants are chosen before the number of goods. -/
def allowance (n : ℕ) : ℕ :=
  let s := 4*n+1
  let R := n * 2^n
  let G := 4^(steps s n)
  let a := 2*R*G
  let b := 2^s*a
  let J := 4*(slack b n+n^2)+2
  R*(G*J)

end
end StreamColor

open StreamColor in
theorem BR.solution : BoundlessResearch.Round48.TemporalFairDivision.ItemCountIndependentTemporalEFc := by
  refine ⟨allowance, ?_⟩
  intro n hn m v hv
  let s := 4*n+1
  let R := n * 2^n
  let G := 4^(steps s n)
  let a := 2*R*G
  let b := 2^s*a
  let J := 4*(slack b n+n^2)+2
  have hr : 0 < R := by unfold R; positivity
  have hg : 0 < G := by unfold G; positivity
  have ha : 0 < a := by unfold a; positivity
  have hj : 2 ≤ J := by unfold J; omega
  have hp : 0 < G*J := by positivity
  obtain ⟨key,e,A,hL,hP⟩ := guards v hn (G*J) hp
  have cost : 2 * (R * (G*J)) ≤ a * J := by unfold a; exact le_of_eq (by ring)
  have op := canThin hL a s J ha hj cost halves
  exact obtain_owner (J := J) (b := b) hn (fun i g => (hv i g).1) hL hP op
    (by unfold b; positivity) (small_ratio n hn) (by unfold J; omega)
