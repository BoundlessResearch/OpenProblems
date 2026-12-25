import Boundless.Problems.Curated.PironioSConjectureIsChshTheOnlyNonTrivialF
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

noncomputable section

namespace PironioCHSHProof

open Finset
open Boundless.Problems.Curated.CHSHUniqueFacetTwoSettings

/-! ## Part 1: Real-valued Max-Flow Min-Cut via Compactness -/

section ListPathHelpers

variable {ι : Type*}

/-- Consecutive vertex pairs along a list. -/
def adjPairs : List ι → List (ι × ι)
  | [] => []
  | [_] => []
  | x :: y :: rest => (x, y) :: adjPairs (y :: rest)

lemma mem_adjPairs_left_right {L : List ι} {a b : ι} (h : (a, b) ∈ adjPairs L) :
    a ∈ L ∧ b ∈ L := by
  induction L with
  | nil => simp [adjPairs] at h
  | cons x rest ih =>
    cases rest with
    | nil => simp [adjPairs] at h
    | cons y tl =>
      simp only [adjPairs, List.mem_cons] at h
      rcases h with heq | hmem
      · cases heq
        exact ⟨by simp, by simp⟩
      · obtain ⟨ha, hb⟩ := ih hmem
        exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

lemma adjPairs_nodup_and_no_rev {L : List ι} (hnd : L.Nodup) :
    (adjPairs L).Nodup ∧ ∀ a b, (a, b) ∈ adjPairs L → (b, a) ∉ adjPairs L := by
  induction L with
  | nil => simp [adjPairs]
  | cons x rest ih =>
    cases rest with
    | nil => simp [adjPairs]
    | cons y tl =>
      rw [List.nodup_cons] at hnd
      obtain ⟨hxnot, hnd_rest⟩ := hnd
      obtain ⟨hnd_adj, hnorev_rest⟩ := ih hnd_rest
      have hxy_not : (x, y) ∉ adjPairs (y :: tl) := fun hmem =>
        hxnot (mem_adjPairs_left_right hmem).1
      have hyx_not : (y, x) ∉ adjPairs (y :: tl) := fun hmem =>
        hxnot (mem_adjPairs_left_right hmem).2
      have hne : x ≠ y := fun h => hxnot (by simp [h])
      refine ⟨?_, ?_⟩
      · simp only [adjPairs, List.nodup_cons]
        exact ⟨hxy_not, hnd_adj⟩
      · intro a b hab hba
        simp only [adjPairs, List.mem_cons] at hab hba
        rcases hab with h1 | h1
        · cases h1
          rcases hba with h2 | h2
          · exact hne (Prod.mk.inj h2).1.symm
          · exact hyx_not h2
        · rcases hba with h2 | h2
          · cases h2
            exact hyx_not h1
          · exact hnorev_rest a b h1 h2

lemma adjPairs_append_right {A B : List ι} {p : ι × ι} (h : p ∈ adjPairs B) :
    p ∈ adjPairs (A ++ B) := by
  induction A with
  | nil => exact h
  | cons x rest ih =>
    cases hrest : rest ++ B with
    | nil =>
      have hB : B = [] := by
        cases B with
        | nil => rfl
        | cons _ _ => simp at hrest
      subst hB
      simp [adjPairs] at h
    | cons y tl =>
      change p ∈ adjPairs (x :: (rest ++ B))
      rw [hrest]
      exact List.mem_cons_of_mem _ (by rw [← hrest]; exact ih)

/-- Shorten any path for a relation `R` into a duplicate-free path with the same endpoints. -/
lemma exists_nodup_path {R : ι → ι → Prop} {s t : ι}
    (hreach : Relation.ReflTransGen R s t) :
    ∃ L : List ι, L.Nodup ∧ L.head? = some s ∧ L.getLast? = some t ∧
      ∀ p ∈ adjPairs L, R p.1 p.2 := by
  classical
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[t], by simp, rfl, rfl, by simp [adjPairs]⟩
  | @head a b hab _ ih =>
    obtain ⟨L, hnd, hhead, hlast, hchain⟩ := ih
    by_cases ha : a ∈ L
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem ha
      refine ⟨a :: B, ?_, rfl, ?_, ?_⟩
      · exact (List.nodup_append.mp hnd).2.1
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a B)] at hlast
        exact hlast
      · intro p hp
        exact hchain p (adjPairs_append_right hp)
    · refine ⟨a :: L, List.nodup_cons.mpr ⟨ha, hnd⟩, rfl, ?_, ?_⟩
      · cases L with
        | nil => simp at hhead
        | cons y tl =>
          simp only [List.getLast?_cons_cons]
          exact hlast
      · intro p hp
        cases L with
        | nil => simp at hhead
        | cons y tl =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          simp only [adjPairs, List.mem_cons] at hp
          rcases hp with rfl | hmem
          · exact hab
          · exact hchain p hmem

lemma list_sum_telescope [DecidableEq ι] {L : List ι} {s t : ι}
    (hhead : L.head? = some s) (hlast : L.getLast? = some t) (u : ι) (ε : ℝ) :
    ((adjPairs L).map (fun p => (if u = p.1 then ε else 0) - (if u = p.2 then ε else 0))).sum =
      (if u = s then ε else 0) - (if u = t then ε else 0) := by
  induction L generalizing s with
  | nil => simp at hhead
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [adjPairs]
    | cons y tl =>
      simp only [List.getLast?_cons_cons] at hlast
      simp only [adjPairs, List.map_cons, List.sum_cons]
      rw [ih rfl hlast]
      ring

end ListPathHelpers

section MaxFlowMinCut

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A valid `s`-`t` flow on capacity matrix `cap`. -/
def IsFlow (cap : ι → ι → ℝ) (s t : ι) (f : ι → ι → ℝ) : Prop :=
  (∀ u v, 0 ≤ f u v ∧ f u v ≤ cap u v) ∧
  (∀ u, u ≠ s → u ≠ t → ∑ v, f u v = ∑ v, f v u)

/-- Net value leaving `s`. -/
def flowVal (s : ι) (f : ι → ι → ℝ) : ℝ :=
  ∑ v, f s v - ∑ v, f v s

/-- Capacity of an `s`-`t` cut `S`. -/
def cutCap (cap : ι → ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, cap u v

lemma continuous_finset_sum_real {α β : Type*} [TopologicalSpace α] {s : Finset β}
    {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a => ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- Real-valued Max-Flow Min-Cut theorem on a finite directed network. -/
theorem exists_maxFlow_eq_cut (cap : ι → ι → ℝ) (hcap : ∀ u v, 0 ≤ cap u v)
    (s t : ι) (hst : s ≠ t) :
    ∃ f : ι → ι → ℝ, IsFlow cap s t f ∧
      ∃ S : Finset ι, s ∈ S ∧ t ∉ S ∧ cutCap cap S = flowVal s f := by
  classical
  let FlowSet : Set (ι → ι → ℝ) := { f | IsFlow cap s t f }
  have hzero : (0 : ι → ι → ℝ) ∈ FlowSet := by
    refine ⟨fun u v => ⟨le_rfl, hcap u v⟩, fun u _ _ => by simp⟩
  have hbox_compact :
      IsCompact (Set.pi Set.univ fun u : ι => Set.pi Set.univ fun v : ι => Set.Icc (0 : ℝ) (cap u v)) :=
    isCompact_univ_pi fun u => isCompact_univ_pi fun v => isCompact_Icc
  have hsub_box : FlowSet ⊆
      Set.pi Set.univ fun u : ι => Set.pi Set.univ fun v : ι => Set.Icc (0 : ℝ) (cap u v) := by
    intro f hf u _ v _
    exact hf.1 u v
  have hclosed : IsClosed FlowSet := by
    have h1 : IsClosed { f : ι → ι → ℝ | ∀ u v, 0 ≤ f u v ∧ f u v ≤ cap u v } := by
      have : { f : ι → ι → ℝ | ∀ u v, 0 ≤ f u v ∧ f u v ≤ cap u v } =
          ⋂ u : ι, ⋂ v : ι, ({ f | 0 ≤ f u v } ∩ { f | f u v ≤ cap u v }) := by
        ext f; simp
      rw [this]
      refine isClosed_iInter fun u => isClosed_iInter fun v => IsClosed.inter ?_ ?_
      · exact isClosed_le continuous_const ((continuous_apply v).comp (continuous_apply u))
      · exact isClosed_le ((continuous_apply v).comp (continuous_apply u)) continuous_const
    have h2 : IsClosed { f : ι → ι → ℝ | ∀ u, u ≠ s → u ≠ t → ∑ v, f u v = ∑ v, f v u } := by
      have : { f : ι → ι → ℝ | ∀ u, u ≠ s → u ≠ t → ∑ v, f u v = ∑ v, f v u } =
          ⋂ u : ι, ⋂ (_ : u ≠ s), ⋂ (_ : u ≠ t), { f | ∑ v, f u v = ∑ v, f v u } := by
        ext f; simp
      rw [this]
      refine isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
      exact isClosed_eq
        (continuous_finset_sum_real fun v _ => (continuous_apply v).comp (continuous_apply u))
        (continuous_finset_sum_real fun v _ => (continuous_apply u).comp (continuous_apply v))
    exact h1.inter h2
  have hcompact : IsCompact FlowSet := hbox_compact.of_isClosed_subset hclosed hsub_box
  have hcont : Continuous (flowVal s) :=
    Continuous.sub
      (continuous_finset_sum_real fun v _ => (continuous_apply v).comp (continuous_apply s))
      (continuous_finset_sum_real fun v _ => (continuous_apply s).comp (continuous_apply v))
  obtain ⟨f, hf, hmax⟩ := hcompact.exists_isMaxOn ⟨0, hzero⟩ hcont.continuousOn
  let Res : ι → ι → Prop := fun u v => f u v < cap u v ∨ 0 < f v u
  let S : Finset ι := Finset.univ.filter fun v => Relation.ReflTransGen Res s v
  have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, .refl⟩
  have htS : t ∉ S := by
    intro htmem
    have hreach : Relation.ReflTransGen Res s t := (Finset.mem_filter.mp htmem).2
    obtain ⟨L, hnd, hhead, hlast, hchain⟩ := exists_nodup_path hreach
    obtain ⟨hnd_adj, hnorev⟩ := adjPairs_nodup_and_no_rev hnd
    have hadj_ne : adjPairs L ≠ [] := by
      cases L with
      | nil => simp at hhead
      | cons x rest =>
        cases rest with
        | nil =>
          simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
          exact absurd (hhead.symm.trans hlast) hst
        | cons y tl => simp [adjPairs]
    let stepCap : ι × ι → ℝ := fun p =>
      if f p.1 p.2 < cap p.1 p.2 then cap p.1 p.2 - f p.1 p.2 else f p.2 p.1
    have hstepCap_pos : ∀ p ∈ adjPairs L, 0 < stepCap p := by
      intro p hp
      simp only [stepCap]
      split_ifs with hlt
      · linarith
      · rcases hchain p hp with h1 | h2
        · exact absurd h1 hlt
        · exact h2
    have hne_fin : (adjPairs L).toFinset.Nonempty := by
      cases hL : adjPairs L with
      | nil => exact absurd hL hadj_ne
      | cons p ps => exact ⟨p, by simp⟩
    let ε : ℝ := (adjPairs L).toFinset.inf' hne_fin stepCap
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      exact hstepCap_pos p (List.mem_toFinset.mp hp)
    have hε_le : ∀ p ∈ adjPairs L, ε ≤ stepCap p := fun p hp =>
      Finset.inf'_le stepCap (List.mem_toFinset.mpr hp)
    let δ : ι × ι → ι → ι → ℝ := fun p a b =>
      if f p.1 p.2 < cap p.1 p.2 then
        (if a = p.1 ∧ b = p.2 then ε else 0)
      else
        (if a = p.2 ∧ b = p.1 then -ε else 0)
    let f' : ι → ι → ℝ := fun a b => f a b + ((adjPairs L).map (fun p => δ p a b)).sum
    have hsum_single : ∀ a b,
        ((adjPairs L).map (fun p => δ p a b)).sum =
          if (a, b) ∈ adjPairs L then (if f a b < cap a b then ε else 0)
          else if (b, a) ∈ adjPairs L then (if f b a < cap b a then 0 else -ε)
          else 0 := by
      intro a b
      have hgen : ∀ (P : List (ι × ι)), P.Nodup → (∀ x y, (x, y) ∈ P → (y, x) ∉ P) →
          (P.map (fun p => δ p a b)).sum =
            if (a, b) ∈ P then (if f a b < cap a b then ε else 0)
            else if (b, a) ∈ P then (if f b a < cap b a then 0 else -ε)
            else 0 := by
        intro P hPnd hPnr
        induction P with
        | nil => simp
        | cons p ps ih =>
          rw [List.nodup_cons] at hPnd
          have hps_nr : ∀ x y, (x, y) ∈ ps → (y, x) ∉ ps := fun x y h1 h2 =>
            hPnr x y (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
          simp only [List.map_cons, List.sum_cons, ih hPnd.2 hps_nr]
          by_cases hab : p = (a, b)
          · subst hab
            have hab_not : (a, b) ∉ ps := hPnd.1
            have hba_not : (b, a) ∉ ps := fun h =>
              hPnr a b (List.mem_cons_self ..) (List.mem_cons_of_mem _ h)
            have hne_ab : a ≠ b := fun h => by
              subst h
              exact hPnr a a (List.mem_cons_self ..) (List.mem_cons_self ..)
            by_cases hlt : f a b < cap a b <;>
              simp [δ, hlt, hab_not, hba_not, hne_ab, hne_ab.symm]
          · by_cases hba : p = (b, a)
            · subst hba
              have hba_not : (b, a) ∉ ps := hPnd.1
              have hab_not : (a, b) ∉ ps := fun h =>
                hPnr b a (List.mem_cons_self ..) (List.mem_cons_of_mem _ h)
              have hne_ab : a ≠ b := fun h => by
                subst h
                exact hPnr a a (List.mem_cons_self ..) (List.mem_cons_self ..)
              have hmem_ab : (a, b) ∉ (b, a) :: ps := by
                simp only [List.mem_cons, Prod.mk.injEq, not_or]
                exact ⟨fun ⟨h1, _⟩ => hne_ab h1, hab_not⟩
              by_cases hlt : f b a < cap b a <;>
                simp [δ, hlt, hab_not, hba_not, hmem_ab, hne_ab, hne_ab.symm]
            · have hδ0 : δ p a b = 0 := by
                simp only [δ]
                split_ifs with h1 h2 h3
                · exact absurd (Prod.ext h2.1.symm h2.2.symm) hab
                · rfl
                · exact absurd (Prod.ext h3.2.symm h3.1.symm) hba
                · rfl
              rw [hδ0, zero_add]
              have heq1 : ((a, b) ∈ p :: ps) ↔ ((a, b) ∈ ps) := by simp [Ne.symm hab]
              have heq2 : ((b, a) ∈ p :: ps) ↔ ((b, a) ∈ ps) := by simp [Ne.symm hba]
              simp only [heq1, heq2]
      exact hgen (adjPairs L) hnd_adj hnorev
    have hf'_bounds : ∀ a b, 0 ≤ f' a b ∧ f' a b ≤ cap a b := by
      intro a b
      simp only [f', hsum_single a b]
      have ⟨h0, hle⟩ := hf.1 a b
      split_ifs with h1 h2 h3 h4
      · have hle_cap := hε_le (a, b) h1
        simp only [stepCap, h2, ↓reduceIte] at hle_cap
        exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · have hle_cap := hε_le (b, a) h3
        simp only [stepCap, h4, ↓reduceIte] at hle_cap
        exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hδ_bal : ∀ p : ι × ι, ∀ u : ι,
        (∑ v, δ p u v) - (∑ v, δ p v u) =
          (if u = p.1 then ε else 0) - (if u = p.2 then ε else 0) := by
      intro p u
      by_cases hlt : f p.1 p.2 < cap p.1 p.2
      · have hA : ∑ v : ι, δ p u v = if u = p.1 then ε else 0 := by
          by_cases hu : u = p.1 <;> simp [δ, hlt, hu]
        have hB : ∑ v : ι, δ p v u = if u = p.2 then ε else 0 := by
          by_cases hu : u = p.2 <;> simp [δ, hlt, hu]
        rw [hA, hB]
      · have hA : ∑ v : ι, δ p u v = if u = p.2 then -ε else 0 := by
          by_cases hu : u = p.2 <;> simp [δ, hlt, hu]
        have hB : ∑ v : ι, δ p v u = if u = p.1 then -ε else 0 := by
          by_cases hu : u = p.1 <;> simp [δ, hlt, hu]
        rw [hA, hB]
        by_cases h1 : u = p.1 <;> by_cases h2 : u = p.2 <;> simp [h1, h2] <;> split_ifs <;> linarith
    have hbal_total : ∀ u : ι,
        (∑ v, f' u v - ∑ v, f' v u) - (∑ v, f u v - ∑ v, f v u) =
          (if u = s then ε else 0) - (if u = t then ε else 0) := by
      intro u
      have hcomm : ∀ (P : List (ι × ι)) (g : ι × ι → ι → ℝ),
          ∑ v : ι, (P.map (fun p => g p v)).sum = (P.map (fun p => ∑ v : ι, g p v)).sum := by
        intro P g
        induction P with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      have hsub_list : ∀ (P : List (ι × ι)) (g₁ g₂ : ι × ι → ℝ),
          (P.map g₁).sum - (P.map g₂).sum = (P.map (fun p => g₁ p - g₂ p)).sum := by
        intro P g₁ g₂
        induction P with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          linarith
      simp only [f', Finset.sum_add_distrib]
      rw [hcomm (adjPairs L) (fun p v => δ p u v), hcomm (adjPairs L) (fun p v => δ p v u)]
      have hrew :
          (∑ v, f u v + ((adjPairs L).map (fun p => ∑ v, δ p u v)).sum) -
            (∑ v, f v u + ((adjPairs L).map (fun p => ∑ v, δ p v u)).sum) -
            (∑ v, f u v - ∑ v, f v u) =
          ((adjPairs L).map (fun p => ∑ v, δ p u v)).sum -
            ((adjPairs L).map (fun p => ∑ v, δ p v u)).sum := by ring
      rw [hrew, hsub_list]
      have hmap : (adjPairs L).map (fun p => (∑ v, δ p u v) - (∑ v, δ p v u)) =
          (adjPairs L).map (fun p => (if u = p.1 then ε else 0) - (if u = p.2 then ε else 0)) :=
        List.map_congr_left fun p _ => hδ_bal p u
      rw [hmap]
      exact list_sum_telescope hhead hlast u ε
    have hf'_flow : f' ∈ FlowSet := by
      refine ⟨hf'_bounds, fun u hus hut => ?_⟩
      have h1 := hbal_total u
      simp only [hus, hut, ↓reduceIte, sub_self] at h1
      have h2 := hf.2 u hus hut
      linarith
    have hval_inc : flowVal s f' = flowVal s f + ε := by
      have h1 := hbal_total s
      simp only [↓reduceIte, hst, sub_zero] at h1
      simp only [flowVal]
      linarith
    have hle_max : flowVal s f' ≤ flowVal s f := hmax hf'_flow
    linarith
  refine ⟨f, hf, S, hsS, htS, ?_⟩
  have hval_S : flowVal s f = ∑ u ∈ S, (∑ v, f u v - ∑ v, f v u) := by
    symm
    rw [Finset.sum_eq_single s]
    · rfl
    · intro u hu hus
      have hut : u ≠ t := fun h => htS (h ▸ hu)
      have := hf.2 u hus hut
      linarith
    · intro hs; exact absurd hsS hs
  have hcut_eq : ∑ u ∈ S, (∑ v, f u v - ∑ v, f v u) =
      (∑ u ∈ S, ∑ v ∈ Sᶜ, f u v) - (∑ u ∈ S, ∑ v ∈ Sᶜ, f v u) := by
    have hsplit1 : ∑ u ∈ S, ∑ v, f u v =
        (∑ u ∈ S, ∑ v ∈ S, f u v) + (∑ u ∈ S, ∑ v ∈ Sᶜ, f u v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_sum_compl S]
    have hsplit2 : ∑ u ∈ S, ∑ v, f v u =
        (∑ u ∈ S, ∑ v ∈ S, f v u) + (∑ u ∈ S, ∑ v ∈ Sᶜ, f v u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_sum_compl S]
    have hdiag : ∑ u ∈ S, ∑ v ∈ S, f u v = ∑ u ∈ S, ∑ v ∈ S, f v u := Finset.sum_comm
    rw [Finset.sum_sub_distrib, hsplit1, hsplit2, hdiag]
    ring
  have hsat : ∀ u ∈ S, ∀ v ∈ Sᶜ, f u v = cap u v ∧ f v u = 0 := by
    intro u hu v hv
    have hu_reach : Relation.ReflTransGen Res s u := (Finset.mem_filter.mp hu).2
    have hv_not : ¬ Relation.ReflTransGen Res s v := by
      intro hr
      exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hr⟩)
    have hnot_res : ¬ Res u v := fun hres => hv_not (hu_reach.tail hres)
    have h1 : ¬ f u v < cap u v := fun hlt => hnot_res (Or.inl hlt)
    have h2 : ¬ 0 < f v u := fun hlt => hnot_res (Or.inr hlt)
    exact ⟨le_antisymm (hf.1 u v).2 (not_lt.mp h1), le_antisymm (not_lt.mp h2) (hf.1 v u).1⟩
  have hsum1 : ∑ u ∈ S, ∑ v ∈ Sᶜ, f u v = cutCap cap S := by
    simp only [cutCap]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => (hsat u hu v hv).1
  have hsum2 : ∑ u ∈ S, ∑ v ∈ Sᶜ, f v u = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => (hsat u hu v hv).2
  linarith

end MaxFlowMinCut

/-! ## Part 2: CHSH Cut Identity, Network Flow Extraction, and Local Decomposition -/

/-- The five-layer DAG vertex type for the scenario `[(2 v₂), (w₁ w₂)]`. -/
inductive Node (v₂ w₁ w₂ : ℕ) where
  | src
  | snk
  | b0 (j : Fin w₁)
  | a1 (i : Fin v₂)
  | b1 (k : Fin w₂)
  deriving DecidableEq

def nodeEquiv (v₂ w₁ w₂ : ℕ) :
    Node v₂ w₁ w₂ ≃ Unit ⊕ Unit ⊕ Fin w₁ ⊕ Fin v₂ ⊕ Fin w₂ where
  toFun
    | .src => Sum.inl ()
    | .snk => Sum.inr (Sum.inl ())
    | .b0 j => Sum.inr (Sum.inr (Sum.inl j))
    | .a1 i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | .b1 k => Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))
  invFun
    | Sum.inl () => .src
    | Sum.inr (Sum.inl ()) => .snk
    | Sum.inr (Sum.inr (Sum.inl j)) => .b0 j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .a1 i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => .b1 k
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟩ | j | i | k <;> rfl

instance (v₂ w₁ w₂ : ℕ) : Fintype (Node v₂ w₁ w₂) :=
  Fintype.ofEquiv _ (nodeEquiv v₂ w₁ w₂).symm

lemma node_sum_expand {v₂ w₁ w₂ : ℕ} (g : Node v₂ w₁ w₂ → ℝ) :
    ∑ u : Node v₂ w₁ w₂, g u =
      g .src + g .snk + (∑ j : Fin w₁, g (.b0 j)) +
      (∑ i : Fin v₂, g (.a1 i)) + (∑ k : Fin w₂, g (.b1 k)) := by
  rw [Fintype.sum_equiv (nodeEquiv v₂ w₁ w₂) g (fun y => g ((nodeEquiv v₂ w₁ w₂).symm y))
    (fun x => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, nodeEquiv, Equiv.coe_fn_symm_mk]
  ring

lemma sgn_ite_bool (p : Prop) [Decidable p] :
    sgn (if p then false else true) = if p then 1 else -1 := by
  by_cases hp : p <;> simp [sgn, hp]

/-- Algebraic identity expanding a `±1` grouped correlator in terms of indicator sums. -/
lemma sgn_correlator_expand {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (F : α → β → ℝ) :
    ∑ a : α, ∑ b : β,
        (if a ∈ A then (1 : ℝ) else -1) * (if b ∈ B then (1 : ℝ) else -1) * F a b =
      4 * (∑ a ∈ A, ∑ b ∈ B, F a b) -
      2 * (∑ a ∈ A, ∑ b : β, F a b) -
      2 * (∑ a : α, ∑ b ∈ B, F a b) +
      ∑ a : α, ∑ b : β, F a b := by
  have hpoint : ∀ a b,
      (if a ∈ A then (1 : ℝ) else -1) * (if b ∈ B then (1 : ℝ) else -1) * F a b =
        4 * (if a ∈ A then (if b ∈ B then F a b else 0) else 0) -
        2 * (if a ∈ A then F a b else 0) -
        2 * (if b ∈ B then F a b else 0) +
        F a b := by
    intro a b
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ B <;> simp [ha, hb] <;> ring
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (∑ a : α, ∑ b : β, if a ∈ A then (if b ∈ B then F a b else 0) else 0) =
      ∑ a ∈ A, ∑ b ∈ B, F a b := by
    simp [Finset.sum_ite_mem]
  have h2 : (∑ a : α, ∑ b : β, if a ∈ A then F a b else 0) = ∑ a ∈ A, ∑ b : β, F a b := by
    simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_mem, Finset.univ_inter]
  have h3 : (∑ a : α, ∑ b : β, if b ∈ B then F a b else 0) = ∑ a : α, ∑ b ∈ B, F a b := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Finset.sum_ite_mem]
  rw [h1, h2, h3]

/-- Helper: CHSH inequalities force every `s`-`t` cut in the 5-layer network to have capacity
    at least `P(a₀ = 0 | x = 0)`. -/
lemma chsh_cut_ineq {v₂ w₁ w₂ : ℕ} (P : Behaviour v₂ w₁ w₂)
    (hNS : IsNoSignalling P) (hCHSH : SatisfiesAllCHSH P)
    (B0 : Finset (Fin w₁)) (A1 : Finset (Fin v₂)) (B1 : Finset (Fin w₂)) :
    let a00 : Fin (aliceOutcomes v₂ 0) := ⟨0, by simp [aliceOutcomes]⟩
    ∑ b0 : Fin w₁, P 0 0 a00 b0 ≤
      (∑ b0 ∈ B0ᶜ, P 0 0 a00 b0) +
      (∑ b0 ∈ B0, ∑ a1 ∈ A1ᶜ, P 1 0 a1 b0) +
      (∑ a1 ∈ A1, ∑ b1 ∈ B1ᶜ, P 1 1 a1 b1) +
      (∑ b1 ∈ B1, P 0 1 a00 b1) := by
  classical
  intro a00
  obtain ⟨_, hnorm, hNS_A, hNS_B⟩ := hNS
  let R0 : Fin w₁ → ℝ := fun b0 => P 0 0 a00 b0
  let S0 : Fin w₂ → ℝ := fun b1 => P 0 1 a00 b1
  let U : Fin v₂ → Fin w₁ → ℝ := fun a1 b0 => P 1 0 a1 b0
  let V : Fin v₂ → Fin w₂ → ℝ := fun a1 b1 => P 1 1 a1 b1
  let g : (x : Fin 2) → Fin (aliceOutcomes v₂ x) → Bool := fun x =>
    match x with
    | ⟨0, _⟩ => fun a => if a = a00 then false else true
    | ⟨1, _⟩ => fun a => if a ∈ A1 then false else true
  let h : (y : Fin 2) → Fin (bobOutcomes w₁ w₂ y) → Bool := fun y =>
    match y with
    | ⟨0, _⟩ => fun b => if b ∈ B0 then false else true
    | ⟨1, _⟩ => fun b => if b ∈ B1 then false else true
  have hIneq := hCHSH g h 0 1
  have hIneq' : correlator g h P 0 0 - correlator g h P 0 1 +
      correlator g h P 1 0 + correlator g h P 1 1 ≤ 2 := by
    simp only [Fin.sum_univ_two, Fin.isValue] at hIneq
    norm_num at hIneq
    linarith
  let A0 : Finset (Fin (aliceOutcomes v₂ 0)) := {a00}
  have hcorr00 : correlator g h P 0 0 =
      4 * (∑ b0 ∈ B0, R0 b0) - 2 * (∑ b0 : Fin w₁, R0 b0) -
      2 * (∑ b0 ∈ B0, ∑ a0 : Fin (aliceOutcomes v₂ 0), P 0 0 a0 b0) + 1 := by
    have hrew : correlator g h P 0 0 =
        ∑ a : Fin (aliceOutcomes v₂ 0), ∑ b : Fin w₁,
          (if a ∈ A0 then (1 : ℝ) else -1) * (if b ∈ B0 then (1 : ℝ) else -1) * P 0 0 a b := by
      simp only [correlator, g, h, A0, Finset.mem_singleton]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [sgn_ite_bool, sgn_ite_bool]; convert rfl
    rw [hrew, sgn_correlator_expand A0 B0 (fun a b => P 0 0 a b)]
    have hn00 : ∑ a : Fin (aliceOutcomes v₂ 0), ∑ b : Fin w₁, P 0 0 a b = 1 := hnorm 0 0
    rw [hn00]
    simp only [A0, Finset.sum_singleton, R0]
    have hcomm : (∑ a : Fin (aliceOutcomes v₂ 0), ∑ b ∈ B0, P 0 0 a b) =
        ∑ b ∈ B0, ∑ a : Fin (aliceOutcomes v₂ 0), P 0 0 a b := Finset.sum_comm
    rw [hcomm]
  have hcorr01 : correlator g h P 0 1 =
      4 * (∑ b1 ∈ B1, S0 b1) - 2 * (∑ b1 : Fin w₂, S0 b1) -
      2 * (∑ b1 ∈ B1, ∑ a0 : Fin (aliceOutcomes v₂ 0), P 0 1 a0 b1) + 1 := by
    have hrew : correlator g h P 0 1 =
        ∑ a : Fin (aliceOutcomes v₂ 0), ∑ b : Fin w₂,
          (if a ∈ A0 then (1 : ℝ) else -1) * (if b ∈ B1 then (1 : ℝ) else -1) * P 0 1 a b := by
      simp only [correlator, g, h, A0, Finset.mem_singleton]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [sgn_ite_bool, sgn_ite_bool]; convert rfl
    rw [hrew, sgn_correlator_expand A0 B1 (fun a b => P 0 1 a b)]
    have hn01 : ∑ a : Fin (aliceOutcomes v₂ 0), ∑ b : Fin w₂, P 0 1 a b = 1 := hnorm 0 1
    rw [hn01]
    simp only [A0, Finset.sum_singleton, S0]
    have hcomm : (∑ a : Fin (aliceOutcomes v₂ 0), ∑ b ∈ B1, P 0 1 a b) =
        ∑ b ∈ B1, ∑ a : Fin (aliceOutcomes v₂ 0), P 0 1 a b := Finset.sum_comm
    rw [hcomm]
  have hcorr10 : correlator g h P 1 0 =
      4 * (∑ a1 ∈ A1, ∑ b0 ∈ B0, U a1 b0) - 2 * (∑ a1 ∈ A1, ∑ b0 : Fin w₁, U a1 b0) -
      2 * (∑ b0 ∈ B0, ∑ a1 : Fin v₂, U a1 b0) + 1 := by
    have hrew : correlator g h P 1 0 =
        ∑ a : Fin v₂, ∑ b : Fin w₁,
          (if a ∈ A1 then (1 : ℝ) else -1) * (if b ∈ B0 then (1 : ℝ) else -1) * U a b := by
      simp only [correlator, g, h, U]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [sgn_ite_bool, sgn_ite_bool]; convert rfl
    rw [hrew, sgn_correlator_expand A1 B0 U]
    have hn10 : ∑ a : Fin v₂, ∑ b : Fin w₁, U a b = 1 := hnorm 1 0
    rw [hn10, Finset.sum_comm (s := Finset.univ) (t := B0)]
  have hcorr11 : correlator g h P 1 1 =
      4 * (∑ a1 ∈ A1, ∑ b1 ∈ B1, V a1 b1) - 2 * (∑ a1 ∈ A1, ∑ b1 : Fin w₂, V a1 b1) -
      2 * (∑ b1 ∈ B1, ∑ a1 : Fin v₂, V a1 b1) + 1 := by
    have hrew : correlator g h P 1 1 =
        ∑ a : Fin v₂, ∑ b : Fin w₂,
          (if a ∈ A1 then (1 : ℝ) else -1) * (if b ∈ B1 then (1 : ℝ) else -1) * V a b := by
      simp only [correlator, g, h, V]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [sgn_ite_bool, sgn_ite_bool]; convert rfl
    rw [hrew, sgn_correlator_expand A1 B1 V]
    have hn11 : ∑ a : Fin v₂, ∑ b : Fin w₂, V a b = 1 := hnorm 1 1
    rw [hn11, Finset.sum_comm (s := Finset.univ) (t := B1)]
  have hR0_S0 : ∑ b0 : Fin w₁, R0 b0 = ∑ b1 : Fin w₂, S0 b1 := hNS_A 0 a00
  have hm_A1 : ∑ a1 ∈ A1, ∑ b0 : Fin w₁, U a1 b0 = ∑ a1 ∈ A1, ∑ b1 : Fin w₂, V a1 b1 :=
    Finset.sum_congr rfl fun a1 _ => hNS_A 1 a1
  have hm_B0 : ∑ b0 ∈ B0, ∑ a0 : Fin (aliceOutcomes v₂ 0), P 0 0 a0 b0 =
      ∑ b0 ∈ B0, ∑ a1 : Fin v₂, U a1 b0 :=
    Finset.sum_congr rfl fun b0 _ => hNS_B 0 b0
  have hm_B1 : ∑ b1 ∈ B1, ∑ a0 : Fin (aliceOutcomes v₂ 0), P 0 1 a0 b1 =
      ∑ b1 ∈ B1, ∑ a1 : Fin v₂, V a1 b1 :=
    Finset.sum_congr rfl fun b1 _ => hNS_B 1 b1
  have hcomp_R0 : (∑ b0 ∈ B0, R0 b0) + (∑ b0 ∈ B0ᶜ, R0 b0) = ∑ b0 : Fin w₁, R0 b0 :=
    Finset.sum_add_sum_compl B0 R0
  have hcomp_U : (∑ a1 ∈ A1, ∑ b0 ∈ B0, U a1 b0) + (∑ b0 ∈ B0, ∑ a1 ∈ A1ᶜ, U a1 b0) =
      ∑ b0 ∈ B0, ∑ a1 : Fin v₂, U a1 b0 := by
    rw [Finset.sum_comm (s := A1) (t := B0), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b0 _ => Finset.sum_add_sum_compl A1 (fun a1 => U a1 b0)
  have hcomp_V : (∑ a1 ∈ A1, ∑ b1 ∈ B1, V a1 b1) + (∑ a1 ∈ A1, ∑ b1 ∈ B1ᶜ, V a1 b1) =
      ∑ a1 ∈ A1, ∑ b1 : Fin w₂, V a1 b1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_add_sum_compl B1 (fun b1 => V a1 b1)
  linarith

/-- Extract intermediate marginal tables `x(a₁, b₀)` and `y(a₁, b₁)` from a saturating flow. -/
lemma exists_flow_xy {v₂ w₁ w₂ : ℕ} (P : Behaviour v₂ w₁ w₂)
    (hNS : IsNoSignalling P) (hCHSH : SatisfiesAllCHSH P) :
    let a00 : Fin (aliceOutcomes v₂ 0) := ⟨0, by simp [aliceOutcomes]⟩
    ∃ (x : Fin v₂ → Fin w₁ → ℝ) (y : Fin v₂ → Fin w₂ → ℝ),
      (∀ i j, 0 ≤ x i j ∧ x i j ≤ P 1 0 i j) ∧
      (∀ i k, 0 ≤ y i k ∧ y i k ≤ P 1 1 i k) ∧
      (∀ j, ∑ i : Fin v₂, x i j = P 0 0 a00 j) ∧
      (∀ k, ∑ i : Fin v₂, y i k = P 0 1 a00 k) ∧
      (∀ i, ∑ j : Fin w₁, x i j = ∑ k : Fin w₂, y i k) := by
  classical
  intro a00
  have ⟨hnonneg, _, hNS_A, _⟩ := hNS
  let R0 : Fin w₁ → ℝ := fun b0 => P 0 0 a00 b0
  let S0 : Fin w₂ → ℝ := fun b1 => P 0 1 a00 b1
  let U : Fin v₂ → Fin w₁ → ℝ := fun a1 b0 => P 1 0 a1 b0
  let V : Fin v₂ → Fin w₂ → ℝ := fun a1 b1 => P 1 1 a1 b1
  have hR0_S0 : ∑ b0 : Fin w₁, R0 b0 = ∑ b1 : Fin w₂, S0 b1 := hNS_A 0 a00
  let cap : Node v₂ w₁ w₂ → Node v₂ w₁ w₂ → ℝ := fun u v =>
    match u, v with
    | .src, .b0 j => R0 j
    | .b0 j, .a1 i => U i j
    | .a1 i, .b1 k => V i k
    | .b1 k, .snk => S0 k
    | _, _ => 0
  have hcap_nonneg : ∀ u v, 0 ≤ cap u v := by
    intro u v
    cases u <;> cases v <;> simp only [cap, R0, U, V, S0]
    all_goals first | exact le_rfl | exact hnonneg _ _ _ _
  have hst : (Node.src : Node v₂ w₁ w₂) ≠ Node.snk := by simp
  obtain ⟨f, hf, S, hsS, htS, hcut_eq⟩ := exists_maxFlow_eq_cut cap hcap_nonneg .src .snk hst
  let B0 : Finset (Fin w₁) := Finset.univ.filter fun j => Node.b0 j ∈ S
  let A1 : Finset (Fin v₂) := Finset.univ.filter fun i => Node.a1 i ∈ S
  let B1 : Finset (Fin w₂) := Finset.univ.filter fun k => Node.b1 k ∈ S
  have hcut_ge : ∑ b0 : Fin w₁, R0 b0 ≤ cutCap cap S := by
    have hcut_expand : cutCap cap S =
        (∑ j ∈ B0ᶜ, R0 j) +
        (∑ j ∈ B0, ∑ i ∈ A1ᶜ, U i j) +
        (∑ i ∈ A1, ∑ k ∈ B1ᶜ, V i k) +
        (∑ k ∈ B1, S0 k) := by
      have hrew : cutCap cap S =
          ∑ u : Node v₂ w₁ w₂, ∑ v : Node v₂ w₁ w₂,
            if u ∈ S ∧ v ∉ S then cap u v else 0 := by
        simp only [cutCap]
        trans (∑ u : Node v₂ w₁ w₂, if u ∈ S then ∑ v ∈ Sᶜ, cap u v else 0)
        · rw [Finset.sum_ite_mem, Finset.univ_inter]
        · refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u ∈ S
          · simp only [hu, true_and, ↓reduceIte]
            rw [← Finset.sum_filter]
            congr 1; ext v; simp
          · simp [hu]
      rw [hrew, node_sum_expand]
      simp_rw [node_sum_expand]
      simp only [cap, hsS, htS, true_and, false_and, not_false_eq_true, not_true_eq_false,
        and_true, and_false, ↓reduceIte, ite_self, Finset.sum_const_zero, add_zero, zero_add]
      have hT1 : (∑ j : Fin w₁, if Node.b0 j ∉ S then R0 j else 0) = ∑ j ∈ B0ᶜ, R0 j := by
        rw [← Finset.sum_filter]
        congr 1; ext j; simp [B0]
      have hT2 : (∑ j : Fin w₁, ∑ i : Fin v₂, if Node.b0 j ∈ S ∧ Node.a1 i ∉ S then U i j else 0) =
          ∑ j ∈ B0, ∑ i ∈ A1ᶜ, U i j := by
        have h1 : ∀ j, (∑ i : Fin v₂, if Node.b0 j ∈ S ∧ Node.a1 i ∉ S then U i j else 0) =
            if j ∈ B0 then ∑ i ∈ A1ᶜ, U i j else 0 := by
          intro j
          by_cases hj : Node.b0 j ∈ S
          · have hjB : j ∈ B0 := by simp [B0, hj]
            simp only [hj, hjB, true_and, ↓reduceIte]
            rw [← Finset.sum_filter]
            congr 1; ext i; simp [A1]
          · have hjB : j ∉ B0 := by simp [B0, hj]
            simp [hj, hjB]
        simp_rw [h1]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      have hT3 : (∑ i : Fin v₂, ∑ k : Fin w₂, if Node.a1 i ∈ S ∧ Node.b1 k ∉ S then V i k else 0) =
          ∑ i ∈ A1, ∑ k ∈ B1ᶜ, V i k := by
        have h1 : ∀ i, (∑ k : Fin w₂, if Node.a1 i ∈ S ∧ Node.b1 k ∉ S then V i k else 0) =
            if i ∈ A1 then ∑ k ∈ B1ᶜ, V i k else 0 := by
          intro i
          by_cases hi : Node.a1 i ∈ S
          · have hiA : i ∈ A1 := by simp [A1, hi]
            simp only [hi, hiA, true_and, ↓reduceIte]
            rw [← Finset.sum_filter]
            congr 1; ext k; simp [B1]
          · have hiA : i ∉ A1 := by simp [A1, hi]
            simp [hi, hiA]
        simp_rw [h1]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      have hT4 : (∑ k : Fin w₂, if Node.b1 k ∈ S then S0 k else 0) = ∑ k ∈ B1, S0 k := by
        rw [← Finset.sum_filter]
      rw [hT1, hT2, hT3, hT4]
    rw [hcut_expand]
    exact chsh_cut_ineq P hNS hCHSH B0 A1 B1
  have hf_zero : ∀ u v, cap u v = 0 → f u v = 0 := fun u v h0 =>
    le_antisymm (h0 ▸ (hf.1 u v).2) (hf.1 u v).1
  have hsrc_in : ∑ v : Node v₂ w₁ w₂, f v .src = 0 :=
    Finset.sum_eq_zero fun v _ => hf_zero v .src (by cases v <;> rfl)
  have hsrc_out : ∑ v : Node v₂ w₁ w₂, f .src v = ∑ j : Fin w₁, f .src (.b0 j) := by
    rw [node_sum_expand]
    have h1 : f .src .src = 0 := hf_zero _ _ rfl
    have h2 : f .src .snk = 0 := hf_zero _ _ rfl
    have h3 : ∑ i : Fin v₂, f .src (.a1 i) = 0 := Finset.sum_eq_zero fun i _ => hf_zero _ _ rfl
    have h4 : ∑ k : Fin w₂, f .src (.b1 k) = 0 := Finset.sum_eq_zero fun k _ => hf_zero _ _ rfl
    linarith
  have hval_le : flowVal .src f ≤ ∑ j : Fin w₁, R0 j := by
    simp only [flowVal, hsrc_in, hsrc_out, sub_zero]
    exact Finset.sum_le_sum fun j _ => (hf.1 .src (.b0 j)).2
  have hval_eq : flowVal .src f = ∑ j : Fin w₁, R0 j := le_antisymm hval_le (hcut_eq ▸ hcut_ge)
  have hsat_src : ∀ j : Fin w₁, f .src (.b0 j) = R0 j := by
    have hsum_eq : ∑ j : Fin w₁, (R0 j - f .src (.b0 j)) = 0 := by
      rw [Finset.sum_sub_distrib]
      simp only [flowVal, hsrc_in, hsrc_out, sub_zero] at hval_eq
      linarith
    intro j
    have hnn : ∀ j' ∈ (Finset.univ : Finset (Fin w₁)), 0 ≤ R0 j' - f .src (.b0 j') :=
      fun j' _ => sub_nonneg.mpr (hf.1 .src (.b0 j')).2
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_eq j (Finset.mem_univ j)
    linarith
  let x : Fin v₂ → Fin w₁ → ℝ := fun i j => f (.b0 j) (.a1 i)
  let y : Fin v₂ → Fin w₂ → ℝ := fun i k => f (.a1 i) (.b1 k)
  have hx_sum_i : ∀ j : Fin w₁, ∑ i : Fin v₂, x i j = R0 j := by
    intro j
    have hcons := hf.2 (.b0 j) (by simp) (by simp)
    have hout : ∑ v : Node v₂ w₁ w₂, f (.b0 j) v = ∑ i : Fin v₂, x i j := by
      rw [node_sum_expand]
      have h1 : f (.b0 j) .src = 0 := hf_zero _ _ rfl
      have h2 : f (.b0 j) .snk = 0 := hf_zero _ _ rfl
      have h3 : ∑ j' : Fin w₁, f (.b0 j) (.b0 j') = 0 :=
        Finset.sum_eq_zero fun j' _ => hf_zero _ _ rfl
      have h4 : ∑ k : Fin w₂, f (.b0 j) (.b1 k) = 0 :=
        Finset.sum_eq_zero fun k _ => hf_zero _ _ rfl
      linarith
    have hin : ∑ v : Node v₂ w₁ w₂, f v (.b0 j) = f .src (.b0 j) := by
      rw [node_sum_expand]
      have h1 : f .snk (.b0 j) = 0 := hf_zero _ _ rfl
      have h2 : ∑ j' : Fin w₁, f (.b0 j') (.b0 j) = 0 :=
        Finset.sum_eq_zero fun j' _ => hf_zero _ _ rfl
      have h3 : ∑ i : Fin v₂, f (.a1 i) (.b0 j) = 0 :=
        Finset.sum_eq_zero fun i _ => hf_zero _ _ rfl
      have h4 : ∑ k : Fin w₂, f (.b1 k) (.b0 j) = 0 :=
        Finset.sum_eq_zero fun k _ => hf_zero _ _ rfl
      linarith
    rw [← hsat_src j, ← hin, ← hout, hcons]
  have hxy_bal : ∀ i : Fin v₂, ∑ j : Fin w₁, x i j = ∑ k : Fin w₂, y i k := by
    intro i
    have hcons := hf.2 (.a1 i) (by simp) (by simp)
    have hout : ∑ v : Node v₂ w₁ w₂, f (.a1 i) v = ∑ k : Fin w₂, y i k := by
      rw [node_sum_expand]
      have h1 : f (.a1 i) .src = 0 := hf_zero _ _ rfl
      have h2 : f (.a1 i) .snk = 0 := hf_zero _ _ rfl
      have h3 : ∑ j : Fin w₁, f (.a1 i) (.b0 j) = 0 :=
        Finset.sum_eq_zero fun j _ => hf_zero _ _ rfl
      have h4 : ∑ i' : Fin v₂, f (.a1 i) (.a1 i') = 0 :=
        Finset.sum_eq_zero fun i' _ => hf_zero _ _ rfl
      linarith
    have hin : ∑ v : Node v₂ w₁ w₂, f v (.a1 i) = ∑ j : Fin w₁, x i j := by
      rw [node_sum_expand]
      have h1 : f .src (.a1 i) = 0 := hf_zero _ _ rfl
      have h2 : f .snk (.a1 i) = 0 := hf_zero _ _ rfl
      have h3 : ∑ i' : Fin v₂, f (.a1 i') (.a1 i) = 0 :=
        Finset.sum_eq_zero fun i' _ => hf_zero _ _ rfl
      have h4 : ∑ k : Fin w₂, f (.b1 k) (.a1 i) = 0 :=
        Finset.sum_eq_zero fun k _ => hf_zero _ _ rfl
      linarith
    linarith
  have hy_sum_i : ∀ k : Fin w₂, ∑ i : Fin v₂, y i k = S0 k := by
    have hcons_b1 : ∀ k : Fin w₂, f (.b1 k) .snk = ∑ i : Fin v₂, y i k := by
      intro k
      have hcons := hf.2 (.b1 k) (by simp) (by simp)
      have hout : ∑ v : Node v₂ w₁ w₂, f (.b1 k) v = f (.b1 k) .snk := by
        rw [node_sum_expand]
        have h1 : f (.b1 k) .src = 0 := hf_zero _ _ rfl
        have h2 : ∑ j : Fin w₁, f (.b1 k) (.b0 j) = 0 :=
          Finset.sum_eq_zero fun j _ => hf_zero _ _ rfl
        have h3 : ∑ i : Fin v₂, f (.b1 k) (.a1 i) = 0 :=
          Finset.sum_eq_zero fun i _ => hf_zero _ _ rfl
        have h4 : ∑ k' : Fin w₂, f (.b1 k) (.b1 k') = 0 :=
          Finset.sum_eq_zero fun k' _ => hf_zero _ _ rfl
        linarith
      have hin : ∑ v : Node v₂ w₁ w₂, f v (.b1 k) = ∑ i : Fin v₂, y i k := by
        rw [node_sum_expand]
        have h1 : f .src (.b1 k) = 0 := hf_zero _ _ rfl
        have h2 : f .snk (.b1 k) = 0 := hf_zero _ _ rfl
        have h3 : ∑ j : Fin w₁, f (.b0 j) (.b1 k) = 0 :=
          Finset.sum_eq_zero fun j _ => hf_zero _ _ rfl
        have h4 : ∑ k' : Fin w₂, f (.b1 k') (.b1 k) = 0 :=
          Finset.sum_eq_zero fun k' _ => hf_zero _ _ rfl
        linarith
      linarith
    have hsum_y_eq : ∑ k : Fin w₂, ∑ i : Fin v₂, y i k = ∑ k : Fin w₂, S0 k := by
      calc ∑ k : Fin w₂, ∑ i : Fin v₂, y i k
          = ∑ i : Fin v₂, ∑ k : Fin w₂, y i k := Finset.sum_comm
        _ = ∑ i : Fin v₂, ∑ j : Fin w₁, x i j := Finset.sum_congr rfl fun i _ => (hxy_bal i).symm
        _ = ∑ j : Fin w₁, ∑ i : Fin v₂, x i j := Finset.sum_comm
        _ = ∑ j : Fin w₁, R0 j := Finset.sum_congr rfl fun j _ => hx_sum_i j
        _ = ∑ k : Fin w₂, S0 k := hR0_S0
    have hsum_diff : ∑ k : Fin w₂, (S0 k - ∑ i : Fin v₂, y i k) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    intro k
    have hnn : ∀ k' ∈ (Finset.univ : Finset (Fin w₂)), 0 ≤ S0 k' - ∑ i : Fin v₂, y i k' := by
      intro k' _
      rw [← hcons_b1 k']
      exact sub_nonneg.mpr (hf.1 (.b1 k') .snk).2
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_diff k (Finset.mem_univ k)
    linarith
  exact ⟨x, y, fun i j => hf.1 (.b0 j) (.a1 i), fun i k => hf.1 (.a1 i) (.b1 k),
    hx_sum_i, hy_sum_i, hxy_bal⟩

/-- Equiv identifying Alice's strategy space with `Fin 2 × Fin v₂`. -/
def aliceStratEquiv (v₂ : ℕ) :
    ((x : Fin 2) → Fin (aliceOutcomes v₂ x)) ≃ Fin 2 × Fin v₂ where
  toFun α := (α 0, α 1)
  invFun p x :=
    match x with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  left_inv α := by
    funext x
    fin_cases x <;> rfl
  right_inv p := by
    rcases p with ⟨a0, a1⟩
    rfl

/-- Equiv identifying Bob's strategy space with `Fin w₁ × Fin w₂`. -/
def bobStratEquiv (w₁ w₂ : ℕ) :
    ((y : Fin 2) → Fin (bobOutcomes w₁ w₂ y)) ≃ Fin w₁ × Fin w₂ where
  toFun β := (β 0, β 1)
  invFun q y :=
    match y with
    | ⟨0, _⟩ => q.1
    | ⟨1, _⟩ => q.2
  left_inv β := by
    funext y
    fin_cases y <;> rfl
  right_inv q := by
    rcases q with ⟨b0, b1⟩
    rfl

lemma mul_ite_one_zero (q : ℝ) (p : Prop) {d₁ d₂ : Decidable p} :
    q * (@ite ℝ p d₁ 1 0) = @ite ℝ p d₂ q 0 := by
  cases d₁ <;> cases d₂ <;> simp_all

/-- Assemble the factorized local hidden-variable distribution from `(x, y)`. -/
lemma local_of_flow_xy {v₂ w₁ w₂ : ℕ} (P : Behaviour v₂ w₁ w₂) (hNS : IsNoSignalling P)
    (x : Fin v₂ → Fin w₁ → ℝ) (y : Fin v₂ → Fin w₂ → ℝ)
    (hx_bounds : ∀ i j, 0 ≤ x i j ∧ x i j ≤ P 1 0 i j)
    (hy_bounds : ∀ i k, 0 ≤ y i k ∧ y i k ≤ P 1 1 i k)
    (hx_sum_i : ∀ j, ∑ i : Fin v₂, x i j = P 0 0 ⟨0, by simp [aliceOutcomes]⟩ j)
    (hy_sum_i : ∀ k, ∑ i : Fin v₂, y i k = P 0 1 ⟨0, by simp [aliceOutcomes]⟩ k)
    (hxy_bal : ∀ i, ∑ j : Fin w₁, x i j = ∑ k : Fin w₂, y i k) :
    P ∈ localPolytope v₂ w₁ w₂ := by
  classical
  obtain ⟨_, hnorm, hNS_A, hNS_B⟩ := hNS
  let a00 : Fin (aliceOutcomes v₂ 0) := ⟨0, by simp [aliceOutcomes]⟩
  let a01 : Fin (aliceOutcomes v₂ 0) := ⟨1, by simp [aliceOutcomes]⟩
  let R0 : Fin w₁ → ℝ := fun b0 => P 0 0 a00 b0
  let R1 : Fin w₁ → ℝ := fun b0 => P 0 0 a01 b0
  let S0 : Fin w₂ → ℝ := fun b1 => P 0 1 a00 b1
  let S1 : Fin w₂ → ℝ := fun b1 => P 0 1 a01 b1
  let U : Fin v₂ → Fin w₁ → ℝ := fun a1 b0 => P 1 0 a1 b0
  let V : Fin v₂ → Fin w₂ → ℝ := fun a1 b1 => P 1 1 a1 b1
  have hUV : ∀ a1 : Fin v₂, ∑ b0 : Fin w₁, U a1 b0 = ∑ b1 : Fin w₂, V a1 b1 :=
    fun a1 => hNS_A 1 a1
  have hsum_a0 : ∀ F : Fin (aliceOutcomes v₂ 0) → ℝ, ∑ a, F a = F a00 + F a01 :=
    fun F => Fin.sum_univ_two F
  have hBob0 : ∀ b0 : Fin w₁, R0 b0 + R1 b0 = ∑ a1 : Fin v₂, U a1 b0 := by
    intro b0
    rw [← hsum_a0 (fun a => P 0 0 a b0)]
    exact hNS_B 0 b0
  have hBob1 : ∀ b1 : Fin w₂, S0 b1 + S1 b1 = ∑ a1 : Fin v₂, V a1 b1 := by
    intro b1
    rw [← hsum_a0 (fun a => P 0 1 a b1)]
    exact hNS_B 1 b1
  let Z0 : Fin v₂ → ℝ := fun i => ∑ j : Fin w₁, x i j
  let Z1 : Fin v₂ → ℝ := fun i => ∑ j : Fin w₁, (U i j - x i j)
  have hZ0_y : ∀ i, Z0 i = ∑ k : Fin w₂, y i k := hxy_bal
  have hZ1_y : ∀ i, Z1 i = ∑ k : Fin w₂, (V i k - y i k) := by
    intro i
    simp only [Z1, Finset.sum_sub_distrib, hUV i, hxy_bal i]
  have hZ0_nn : ∀ i, 0 ≤ Z0 i := fun i => Finset.sum_nonneg fun j _ => (hx_bounds i j).1
  have hZ1_nn : ∀ i, 0 ≤ Z1 i := fun i =>
    Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hx_bounds i j).2
  let Q : Fin 2 → Fin v₂ → Fin w₁ → Fin w₂ → ℝ := fun a0 i j k =>
    if a0 = 0 then
      if Z0 i = 0 then 0 else x i j * y i k / Z0 i
    else
      if Z1 i = 0 then 0 else (U i j - x i j) * (V i k - y i k) / Z1 i
  have hQ_nn : ∀ a0 i j k, 0 ≤ Q a0 i j k := by
    intro a0 i j k
    simp only [Q]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hx_bounds i j).1 (hy_bounds i k).1) (hZ0_nn i)
    · exact le_rfl
    · exact div_nonneg
        (mul_nonneg (sub_nonneg.mpr (hx_bounds i j).2) (sub_nonneg.mpr (hy_bounds i k).2))
        (hZ1_nn i)
  have hQ0_sum_k : ∀ i j, ∑ k : Fin w₂, Q 0 i j k = x i j := by
    intro i j
    simp only [Q, ↓reduceIte]
    by_cases hZ : Z0 i = 0
    · simp only [hZ, ↓reduceIte, Finset.sum_const_zero]
      symm
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => (hx_bounds i j').1).mp hZ j (Finset.mem_univ j)
    · simp only [hZ, ↓reduceIte]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, ← hZ0_y i]
      field_simp
  have hQ0_sum_j : ∀ i k, ∑ j : Fin w₁, Q 0 i j k = y i k := by
    intro i k
    simp only [Q, ↓reduceIte]
    by_cases hZ : Z0 i = 0
    · simp only [hZ, ↓reduceIte, Finset.sum_const_zero]
      symm
      have hZy : ∑ k' : Fin w₂, y i k' = 0 := by rw [← hZ0_y i]; exact hZ
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k' _ => (hy_bounds i k').1).mp hZy k (Finset.mem_univ k)
    · simp only [hZ, ↓reduceIte]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      have hZm : ∑ j : Fin w₁, x i j = Z0 i := rfl
      rw [hZm]
      field_simp
  have hQ1_sum_k : ∀ i j, ∑ k : Fin w₂, Q 1 i j k = U i j - x i j := by
    intro i j
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Q, h10, ↓reduceIte]
    by_cases hZ : Z1 i = 0
    · simp only [hZ, ↓reduceIte, Finset.sum_const_zero]
      symm
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sub_nonneg.mpr (hx_bounds i j').2).mp
        hZ j (Finset.mem_univ j)
    · simp only [hZ, ↓reduceIte]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, ← hZ1_y i]
      field_simp
  have hQ1_sum_j : ∀ i k, ∑ j : Fin w₁, Q 1 i j k = V i k - y i k := by
    intro i k
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Q, h10, ↓reduceIte]
    by_cases hZ : Z1 i = 0
    · simp only [hZ, ↓reduceIte, Finset.sum_const_zero]
      symm
      have hZy : ∑ k' : Fin w₂, (V i k' - y i k') = 0 := by rw [← hZ1_y i]; exact hZ
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k' _ => sub_nonneg.mpr (hy_bounds i k').2).mp
        hZy k (Finset.mem_univ k)
    · simp only [hZ, ↓reduceIte]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      have hZm : ∑ j : Fin w₁, (U i j - x i j) = Z1 i := rfl
      rw [hZm]
      field_simp
  let stratEquiv :
      (((x : Fin 2) → Fin (aliceOutcomes v₂ x)) × ((y : Fin 2) → Fin (bobOutcomes w₁ w₂ y))) ≃
      ((Fin 2 × Fin v₂) × (Fin w₁ × Fin w₂)) :=
    Equiv.prodCongr (aliceStratEquiv v₂) (bobStratEquiv w₁ w₂)
  let w : (((x : Fin 2) → Fin (aliceOutcomes v₂ x)) ×
      ((y : Fin 2) → Fin (bobOutcomes w₁ w₂ y))) → ℝ :=
    fun p => Q (p.1 0) (p.1 1) (p.2 0) (p.2 1)
  have hw_nn : ∀ p ∈ Finset.univ, 0 ≤ w p := fun p _ => hQ_nn _ _ _ _
  have hw_sum : ∑ p, w p = 1 := by
    rw [Fintype.sum_equiv stratEquiv w
      (fun q => Q q.1.1 q.1.2 q.2.1 q.2.2) (fun p => rfl)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : ∑ i : Fin v₂, ∑ j : Fin w₁, ∑ k : Fin w₂, Q 0 i j k = ∑ j : Fin w₁, R0 j := by
      simp_rw [hQ0_sum_k]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => hx_sum_i j
    have h1 : ∑ i : Fin v₂, ∑ j : Fin w₁, ∑ k : Fin w₂, Q 1 i j k = ∑ j : Fin w₁, R1 j := by
      simp_rw [hQ1_sum_k]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_sub_distrib, hx_sum_i j, ← hBob0 j]
      ring
    rw [h0, h1, ← Finset.sum_add_distrib]
    have hn := hnorm 0 0
    rw [Finset.sum_add_distrib]
    change (∑ b : Fin w₁, P 0 0 a00 b) + (∑ b : Fin w₁, P 0 0 a01 b) = 1
    rw [← hsum_a0 (fun a => ∑ b : Fin w₁, P 0 0 a b)]
    exact hn
  have hmem : Finset.univ.centerMass w (fun p => deterministic p.1 p.2) ∈ localPolytope v₂ w₁ w₂ :=
    Finset.centerMass_mem_convexHull Finset.univ hw_nn (by linarith)
      (fun p _ => Set.mem_range_self p)
  have hcenter : Finset.univ.centerMass w (fun p => deterministic p.1 p.2) = P := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
    have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun ⟨v, hv⟩ => by
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    funext x y a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    revert a b
    rcases hfin2 x with rfl | rfl <;> rcases hfin2 y with rfl | rfl
    · -- (0, 0)
      change ∀ (a : Fin 2) (b : Fin w₁), (∑ p, w p * deterministic p.1 p.2 0 0 a b) = P 0 0 a b
      intro a b
      rw [Fintype.sum_equiv stratEquiv
        (fun p => w p * deterministic p.1 p.2 0 0 a b)
        (fun q => Q q.1.1 q.1.2 q.2.1 q.2.2 *
          deterministic ((aliceStratEquiv v₂).symm q.1) ((bobStratEquiv w₁ w₂).symm q.2) 0 0 a b)
        (fun p => by
          change w p * deterministic p.1 p.2 0 0 a b =
            w p * deterministic ((aliceStratEquiv v₂).symm (aliceStratEquiv v₂ p.1))
              ((bobStratEquiv w₁ w₂).symm (bobStratEquiv w₁ w₂ p.2)) 0 0 a b
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])]
      simp only [Fintype.sum_prod_type]
      have hpoint : ∀ (a0 : Fin 2) (i : Fin v₂) (j : Fin w₁) (k : Fin w₂),
          Q a0 i j k * deterministic ((aliceStratEquiv v₂).symm (a0, i))
            ((bobStratEquiv w₁ w₂).symm (j, k)) 0 0 a b =
          if a = a0 ∧ b = j then Q a0 i j k else 0 := by
        intro a0 i j k
        exact mul_ite_one_zero (Q a0 i j k) (a = a0 ∧ b = j)
      simp_rw [hpoint]
      have hcollapse :
          ∑ a0 : Fin 2, ∑ i : Fin v₂, ∑ j : Fin w₁, ∑ k : Fin w₂,
              (if a = a0 ∧ b = j then Q a0 i j k else 0) =
            ∑ i : Fin v₂, ∑ k : Fin w₂, Q a i b k := by
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single b]
          · simp
          · intro j _ hjb; simp [Ne.symm hjb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro a0 _ ha0; simp [Ne.symm ha0]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hcollapse]
      rcases hfin2 a with rfl | rfl
      · simp_rw [hQ0_sum_k]
        exact hx_sum_i b
      · simp_rw [hQ1_sum_k, Finset.sum_sub_distrib, hx_sum_i b]
        have := hBob0 b
        change (∑ a1 : Fin v₂, U a1 b) - R0 b = R1 b
        linarith
    · -- (0, 1)
      change ∀ (a : Fin 2) (b : Fin w₂), (∑ p, w p * deterministic p.1 p.2 0 1 a b) = P 0 1 a b
      intro a b
      rw [Fintype.sum_equiv stratEquiv
        (fun p => w p * deterministic p.1 p.2 0 1 a b)
        (fun q => Q q.1.1 q.1.2 q.2.1 q.2.2 *
          deterministic ((aliceStratEquiv v₂).symm q.1) ((bobStratEquiv w₁ w₂).symm q.2) 0 1 a b)
        (fun p => by
          change w p * deterministic p.1 p.2 0 1 a b =
            w p * deterministic ((aliceStratEquiv v₂).symm (aliceStratEquiv v₂ p.1))
              ((bobStratEquiv w₁ w₂).symm (bobStratEquiv w₁ w₂ p.2)) 0 1 a b
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])]
      simp only [Fintype.sum_prod_type]
      have hpoint : ∀ (a0 : Fin 2) (i : Fin v₂) (j : Fin w₁) (k : Fin w₂),
          Q a0 i j k * deterministic ((aliceStratEquiv v₂).symm (a0, i))
            ((bobStratEquiv w₁ w₂).symm (j, k)) 0 1 a b =
          if a = a0 ∧ b = k then Q a0 i j k else 0 := by
        intro a0 i j k
        exact mul_ite_one_zero (Q a0 i j k) (a = a0 ∧ b = k)
      simp_rw [hpoint]
      have hcollapse :
          ∑ a0 : Fin 2, ∑ i : Fin v₂, ∑ j : Fin w₁, ∑ k : Fin w₂,
              (if a = a0 ∧ b = k then Q a0 i j k else 0) =
            ∑ i : Fin v₂, ∑ j : Fin w₁, Q a i j b := by
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single b]
          · simp
          · intro k _ hkb; simp [Ne.symm hkb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro a0 _ ha0; simp [Ne.symm ha0]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hcollapse]
      rcases hfin2 a with rfl | rfl
      · simp_rw [hQ0_sum_j]
        exact hy_sum_i b
      · simp_rw [hQ1_sum_j, Finset.sum_sub_distrib, hy_sum_i b]
        have := hBob1 b
        change (∑ a1 : Fin v₂, V a1 b) - S0 b = S1 b
        linarith
    · -- (1, 0)
      change ∀ (a : Fin v₂) (b : Fin w₁), (∑ p, w p * deterministic p.1 p.2 1 0 a b) = P 1 0 a b
      intro a b
      rw [Fintype.sum_equiv stratEquiv
        (fun p => w p * deterministic p.1 p.2 1 0 a b)
        (fun q => Q q.1.1 q.1.2 q.2.1 q.2.2 *
          deterministic ((aliceStratEquiv v₂).symm q.1) ((bobStratEquiv w₁ w₂).symm q.2) 1 0 a b)
        (fun p => by
          change w p * deterministic p.1 p.2 1 0 a b =
            w p * deterministic ((aliceStratEquiv v₂).symm (aliceStratEquiv v₂ p.1))
              ((bobStratEquiv w₁ w₂).symm (bobStratEquiv w₁ w₂ p.2)) 1 0 a b
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])]
      simp only [Fintype.sum_prod_type]
      have hpoint : ∀ (a0 : Fin 2) (i : Fin v₂) (j : Fin w₁) (k : Fin w₂),
          Q a0 i j k * deterministic ((aliceStratEquiv v₂).symm (a0, i))
            ((bobStratEquiv w₁ w₂).symm (j, k)) 1 0 a b =
          if a = i ∧ b = j then Q a0 i j k else 0 := by
        intro a0 i j k
        exact mul_ite_one_zero (Q a0 i j k) (a = i ∧ b = j)
      simp_rw [hpoint]
      have hcollapse :
          ∑ a0 : Fin 2, ∑ i : Fin v₂, ∑ j : Fin w₁, ∑ k : Fin w₂,
              (if a = i ∧ b = j then Q a0 i j k else 0) =
            ∑ a0 : Fin 2, ∑ k : Fin w₂, Q a0 a b k := by
        refine Finset.sum_congr rfl fun a0 _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro j _ hjb; simp [Ne.symm hjb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro i _ hia; simp [Ne.symm hia]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hcollapse, Fin.sum_univ_two, hQ0_sum_k, hQ1_sum_k]
      change x a b + (U a b - x a b) = U a b
      ring
    · -- (1, 1)
      change ∀ (a : Fin v₂) (b : Fin w₂), (∑ p, w p * deterministic p.1 p.2 1 1 a b) = P 1 1 a b
      intro a b
      rw [Fintype.sum_equiv stratEquiv
        (fun p => w p * deterministic p.1 p.2 1 1 a b)
        (fun q => Q q.1.1 q.1.2 q.2.1 q.2.2 *
          deterministic ((aliceStratEquiv v₂).symm q.1) ((bobStratEquiv w₁ w₂).symm q.2) 1 1 a b)
        (fun p => by
          change w p * deterministic p.1 p.2 1 1 a b =
            w p * deterministic ((aliceStratEquiv v₂).symm (aliceStratEquiv v₂ p.1))
              ((bobStratEquiv w₁ w₂).symm (bobStratEquiv w₁ w₂ p.2)) 1 1 a b
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])]
      simp only [Fintype.sum_prod_type]
      have hpoint : ∀ (a0 : Fin 2) (i : Fin v₂) (j : Fin w₁) (k : Fin w₂),
          Q a0 i j k * deterministic ((aliceStratEquiv v₂).symm (a0, i))
            ((bobStratEquiv w₁ w₂).symm (j, k)) 1 1 a b =
          if a = i ∧ b = k then Q a0 i j k else 0 := by
        intro a0 i j k
        exact mul_ite_one_zero (Q a0 i j k) (a = i ∧ b = k)
      simp_rw [hpoint]
      have hcollapse :
          ∑ a0 : Fin 2, ∑ i : Fin v₂, ∑ j : Fin w₁, ∑ k : Fin w₂,
              (if a = i ∧ b = k then Q a0 i j k else 0) =
            ∑ a0 : Fin 2, ∑ j : Fin w₁, Q a0 a j b := by
        refine Finset.sum_congr rfl fun a0 _ => ?_
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single b]
          · simp
          · intro k _ hkb; simp [Ne.symm hkb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro i _ hia; simp [Ne.symm hia]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hcollapse, Fin.sum_univ_two, hQ0_sum_j, hQ1_sum_j]
      change y a b + (V a b - y a b) = V a b
      ring
  rwa [hcenter] at hmem

theorem pironio_goal : Goal := by
  intro v₂ w₁ w₂ _ _ _ P hNS hCHSH
  obtain ⟨x, y, hx, hy, hxs, hys, hxy⟩ := exists_flow_xy P hNS hCHSH
  exact local_of_flow_xy P hNS x y hx hy hxs hys hxy

end PironioCHSHProof

theorem BR.solution :
    Boundless.Problems.Curated.CHSHUniqueFacetTwoSettings.Goal :=
  PironioCHSHProof.pironio_goal
