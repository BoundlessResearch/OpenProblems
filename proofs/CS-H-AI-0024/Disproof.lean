import Boundless.Problems.ReserveLean.W26AiSelectedDisagreement
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.Archimedean.Basic

open Reserve.W26.SelectedDisagreement

namespace CSH24

lemma ifp {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

lemma ifn {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

def NW (d : ℕ) : ℕ := (d+1)^3

def fH (d j : ℕ) : Hyp := fun x =>
  if x = Nat.pair d (d+j) then 3 * Nat.pair d j + 2 else 3*d

def gH (d : ℕ) (T : Finset ℕ) : Hyp := fun x =>
  if ∃ i ∈ T, i < d ∧ x = Nat.pair d i then 3 * Nat.pair d (Encodable.encode T) + 1 else 3*d

def cls : Reserve.W26.SelectedDisagreement.Class := fun u => ∃ d, (∃ T, u = gH d T) ∨ (∃ j < NW d, u = fH d j)

def IsF (u : Hyp) : Prop := ∃ d j, j < NW d ∧ u = fH d j

open Classical in
noncomputable def psi (u : Hyp) : ℚ := if IsF u then 0 else 1

lemma gH_not_F (d : ℕ) (T : Finset ℕ) : ¬ IsF (gH d T) := by
  rintro ⟨e, j, -, h⟩
  have := congrFun h (Nat.pair e (e+j))
  simp only [gH, fH] at this
  split_ifs at this <;> omega

lemma psi_g (d : ℕ) (T : Finset ℕ) : psi (gH d T) = 1 := by
  simp [psi, gH_not_F]

lemma psi_f (d j : ℕ) (hj : j < NW d) : psi (fH d j) = 0 := by
  unfold psi
  split_ifs with h
  · rfl
  · exact absurd ⟨d, j, hj, rfl⟩ h

lemma vg (d : ℕ) (T : Finset ℕ) (x : ℕ) :
    gH d T x = 3*d ∨ gH d T x = 3 * Nat.pair d (Encodable.encode T) + 1 := by
  unfold gH; split_ifs <;> simp

lemma vf (d j x : ℕ) : fH d j x = 3*d ∨ fH d j x = 3 * Nat.pair d j + 2 := by
  unfold fH; split_ifs <;> simp

lemma lev (d e a b y z : ℕ)
    (hy : y = 3*d ∨ y = 3 * Nat.pair d a + 1 ∨ y = 3 * Nat.pair d a + 2)
    (hz : z = 3*e ∨ z = 3 * Nat.pair e b + 1 ∨ z = 3 * Nat.pair e b + 2)
    (h : y = z) : e = d := by
  subst h
  rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz
  all_goals first
    | omega
    | (have h2 : Nat.pair d a = Nat.pair e b := by omega
       rw [Nat.pair_eq_pair] at h2; omega)

lemma vals (u : Hyp) (hu : cls u) : ∃ e, ∀ x, ∃ b,
    (u x = 3*e ∨ u x = 3 * Nat.pair e b + 1 ∨ u x = 3 * Nat.pair e b + 2) := by
  obtain ⟨e, ⟨T, rfl⟩ | ⟨j, -, rfl⟩⟩ := hu
  · refine ⟨e, fun x => ⟨Encodable.encode T, ?_⟩⟩
    rcases vg e T x with h | h <;> simp [h]
  · refine ⟨e, fun x => ⟨j, ?_⟩⟩
    rcases vf e j x with h | h <;> simp [h]

lemma classify (d : ℕ) (t : Hyp)
    (ht : (∃ T, t = gH d T) ∨ (∃ j < NW d, t = fH d j))
    (S : Sample) (hS : Consistent t S) (hne : S ≠ []) (u : Hyp)
    (hu : Minimum cls psi S u) :
    u = t ∨
    (∃ p q : ℕ, (∀ x, u x ≠ t x → x = p ∨ x = q ∨ t x % 3 = 1) ∧
        ∀ xy ∈ S, t xy.1 % 3 ≠ 1) ∨
    ((∀ j < NW d, ∃ xy ∈ S, xy.1 = Nat.pair d (d+j)) ∧
        ∀ x, u x ≠ t x → ∃ i < d, x = Nat.pair d i) := by
  obtain ⟨hcu, hcons, hmin⟩ := hu
  have htc : cls t := ⟨d, ht⟩
  obtain ⟨xy0, hxy0⟩ : ∃ xy, xy ∈ S := by
    cases S with
    | nil => exact absurd rfl hne
    | cons a l => exact ⟨a, List.mem_cons_self⟩
  have hsame : u xy0.1 = t xy0.1 := by rw [hcons xy0 hxy0, hS xy0 hxy0]
  have hsame' : ∀ xy ∈ S, u xy.1 = t xy.1 := fun xy h => by rw [hcons xy h, hS xy h]
  -- level of u equals d
  obtain ⟨e, hcu'⟩ := hcu
  have hed : e = d := by
    have hty : ∃ a, t xy0.1 = 3*d ∨ t xy0.1 = 3 * Nat.pair d a + 1 ∨
        t xy0.1 = 3 * Nat.pair d a + 2 := by
      rcases ht with ⟨T, rfl⟩ | ⟨j, -, rfl⟩
      · refine ⟨Encodable.encode T, ?_⟩; rcases vg d T xy0.1 with h | h <;> simp [h]
      · refine ⟨j, ?_⟩; rcases vf d j xy0.1 with h | h <;> simp [h]
    have huz : ∃ b, u xy0.1 = 3*e ∨ u xy0.1 = 3 * Nat.pair e b + 1 ∨
        u xy0.1 = 3 * Nat.pair e b + 2 := by
      rcases hcu' with ⟨T, rfl⟩ | ⟨j, -, rfl⟩
      · refine ⟨Encodable.encode T, ?_⟩; rcases vg e T xy0.1 with h | h <;> simp [h]
      · refine ⟨j, ?_⟩; rcases vf e j xy0.1 with h | h <;> simp [h]
    obtain ⟨a, ha⟩ := hty
    obtain ⟨b, hb⟩ := huz
    exact lev d e a b _ _ ha hb hsame.symm
  subst hed
  rcases hcu' with ⟨T', rfl⟩ | ⟨j', hj', rfl⟩
  · -- u is a g-hypothesis: target must be a g-hypothesis
    have hpt := hmin t htc (fun xy h => hS xy h)
    rw [psi_g] at hpt
    rcases ht with ⟨T, rfl⟩ | ⟨j, hj, rfl⟩
    swap
    · rw [psi_f e j hj] at hpt; norm_num at hpt
    by_cases hhit : ∃ xy ∈ S, gH e T xy.1 % 3 = 1
    · left
      obtain ⟨xy, hxy, hm⟩ := hhit
      have h1 := hsame' xy hxy
      rcases vg e T xy.1 with h2 | h2
      · omega
      rcases vg e T' xy.1 with h3 | h3
      · omega
      have h4 : Nat.pair e (Encodable.encode T') = Nat.pair e (Encodable.encode T) := by omega
      rw [Nat.pair_eq_pair] at h4
      rw [Encodable.encode_injective h4.2]
    · right; right
      simp only [not_exists, not_and] at hhit
      refine ⟨?_, ?_⟩
      · intro j hj
        by_contra hno
        simp only [not_exists, not_and] at hno
        have hfc : Consistent (fH e j) S := by
          intro xy hxy
          rw [← hS xy hxy]
          have hx := hhit xy hxy
          have hne2 := hno xy hxy
          rcases vg e T xy.1 with h2 | h2
          · rw [h2]; simp only [fH, ifn hne2]
          · omega
        have := hmin (fH e j) ⟨e, Or.inr ⟨j, hj, rfl⟩⟩ hfc
        rw [psi_g, psi_f e j hj] at this
        norm_num at this
      · intro x hx
        simp only [gH] at hx
        by_contra hno
        simp only [not_exists, not_and] at hno
        rw [ifn, ifn] at hx
        · exact hx rfl
        · rintro ⟨i, -, hi, rfl⟩; exact hno i hi rfl
        · rintro ⟨i, -, hi, rfl⟩; exact hno i hi rfl
  · -- u is an f-hypothesis
    right; left
    have hnot1 : ∀ xy ∈ S, t xy.1 % 3 ≠ 1 := by
      intro xy hxy hm
      have h1 := hsame' xy hxy
      rcases vf e j' xy.1 with h2 | h2 <;> omega
    rcases ht with ⟨T, rfl⟩ | ⟨j, hj, rfl⟩
    · refine ⟨Nat.pair e (e+j'), Nat.pair e (e+j'), ?_, hnot1⟩
      intro x hx
      by_cases hp : x = Nat.pair e (e+j')
      · exact Or.inl hp
      · right; right
        simp only [fH, ifn hp] at hx
        rcases vg e T x with h2 | h2 <;> omega
    · refine ⟨Nat.pair e (e+j'), Nat.pair e (e+j), ?_, hnot1⟩
      intro x hx
      by_contra hno
      simp only [not_or] at hno
      simp only [fH, ifn hno.1, ifn hno.2.1] at hx
      exact hx rfl

lemma psi_nonneg (u : Hyp) : 0 ≤ psi u := by
  unfold psi; split_ifs <;> norm_num

lemma witness_sample_sel (d : ℕ) (T : Finset ℕ) :
    Selected cls psi (gH d ∅) (gH d T) := by
  refine ⟨(List.range (NW d)).map (fun j => (Nat.pair d (d+j), 3*d)), ?_, ?_⟩
  · intro xy hxy
    simp only [List.mem_map, List.mem_range] at hxy
    obtain ⟨j, -, rfl⟩ := hxy
    simp [gH]
  refine ⟨⟨d, Or.inl ⟨T, rfl⟩⟩, ?_, ?_⟩
  · intro xy hxy
    simp only [List.mem_map, List.mem_range] at hxy
    obtain ⟨j, -, rfl⟩ := hxy
    simp only [gH]
    rw [ifn]
    rintro ⟨i, -, hi, he⟩
    rw [Nat.pair_eq_pair] at he
    omega
  · intro u _ hcons
    rw [psi_g]
    unfold psi
    split_ifs with hF
    · exfalso
      obtain ⟨e, j, hj, rfl⟩ := hF
      have h0 := hcons (Nat.pair d (d+0), 3*d) (by
        simp only [List.mem_map, List.mem_range]
        exact ⟨0, by unfold NW; positivity, rfl⟩)
      simp only [fH] at h0
      have hed : e = d := by
        split_ifs at h0 with hp
        · omega
        · omega
      subst hed
      have h1 := hcons (Nat.pair e (e+j), 3*e) (by
        simp only [List.mem_map, List.mem_range]
        exact ⟨j, hj, rfl⟩)
      simp [fH] at h1
      omega
    · exact le_refl _

lemma not_finite : ¬ FiniteSOD cls psi := by
  rintro ⟨D, hD⟩
  have key := hD (gH (D+1) ∅) ⟨D+1, Or.inl ⟨∅, rfl⟩⟩
    ((List.range (D+1)).map (Nat.pair (D+1))) ?_
  · simp at key
  refine ⟨?_, ?_⟩
  · apply List.Nodup.map _ (List.nodup_range)
    intro a b h
    rw [Nat.pair_eq_pair] at h
    exact h.2
  · intro bits
    refine ⟨gH (D+1) ((Finset.range (D+1)).filter (fun i => bits (Nat.pair (D+1) i) = true)),
      witness_sample_sel _ _, ?_⟩
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hiff : (∃ i' ∈ (Finset.range (D+1)).filter (fun i => bits (Nat.pair (D+1) i) = true),
        i' < D+1 ∧ Nat.pair (D+1) i = Nat.pair (D+1) i') ↔ bits (Nat.pair (D+1) i) = true := by
      constructor
      · rintro ⟨i', hi', -, he⟩
        rw [Nat.pair_eq_pair] at he
        rw [he.2]
        exact (Finset.mem_filter.mp hi').2
      · intro hb
        exact ⟨i, by simp [hi, hb], hi, rfl⟩
    simp only [gH]
    by_cases hb : bits (Nat.pair (D+1) i) = true
    · rw [ifp (hiff.mpr hb), hb]
      simp
      omega
    · rw [ifn (fun h => hb (hiff.mp h))]
      simp at hb ⊢
      exact hb



open Classical in
noncomputable def P (dist : Distribution) (t : Hyp) (m : ℕ) (E : Sample → Prop) : ℚ :=
  ((samples dist t m).map (fun sw => if E sw.1 then sw.2 else 0)).sum

open Classical in
noncomputable def mass (dist : Distribution) (B : ℕ → Prop) : ℚ :=
  (dist.support.map (fun x => if B x then dist.weight x else 0)).sum

lemma foldl_eq_sum (l : List ℚ) (a : ℚ) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp only [List.foldl_cons, List.sum_cons, ih]; ring

lemma total_sum (dist : Distribution) : (dist.support.map dist.weight).sum = 1 := by
  have := dist.total
  rw [foldl_eq_sum] at this
  linarith

lemma samples_props (dist : Distribution) (t : Hyp) :
    ∀ m, ∀ sw ∈ samples dist t m, 0 ≤ sw.2 ∧ sw.1.length = m ∧ Consistent t sw.1 := by
  intro m
  induction m with
  | zero => intro sw h; simp [samples] at h; subst h; simp [Consistent]
  | succ m ih =>
    intro sw h
    simp only [samples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, -, sw', hsw', rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := ih sw' hsw'
    refine ⟨mul_nonneg (dist.nonnegative x) h1, by simp [h2], ?_⟩
    intro xy hxy
    simp only [List.mem_cons] at hxy
    rcases hxy with rfl | hxy
    · rfl
    · exact h3 xy hxy

lemma P_mono (dist : Distribution) (t : Hyp) (m : ℕ) (E F : Sample → Prop)
    (h : ∀ s, E s → F s) : P dist t m E ≤ P dist t m F := by
  unfold P
  apply List.sum_le_sum
  intro sw hsw
  have := (samples_props dist t m sw hsw).1
  split_ifs with h1 h2 <;> first | exact le_refl _ | exact this | exact absurd (h _ h1) h2

lemma P_nonneg (dist : Distribution) (t : Hyp) (m : ℕ) (E : Sample → Prop) :
    0 ≤ P dist t m E := by
  unfold P
  apply List.sum_nonneg
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨sw, hsw, rfl⟩ := ha
  have := (samples_props dist t m sw hsw).1
  split_ifs <;> simp [this]

lemma P_or (dist : Distribution) (t : Hyp) (m : ℕ) (E F : Sample → Prop) :
    P dist t m (fun s => E s ∨ F s) ≤ P dist t m E + P dist t m F := by
  unfold P
  rw [← List.sum_map_add]
  apply List.sum_le_sum
  intro sw hsw
  have := (samples_props dist t m sw hsw).1
  split_ifs <;> simp_all

lemma P_exists (dist : Distribution) (t : Hyp) (m : ℕ) (Q : ℕ → Sample → Prop) (l : List ℕ) :
    P dist t m (fun s => ∃ x ∈ l, Q x s) ≤ (l.map (fun x => P dist t m (Q x))).sum := by
  induction l with
  | nil =>
    simp only [List.not_mem_nil, false_and, exists_false, List.map_nil, List.sum_nil]
    unfold P; simp
  | cons a l ih =>
    calc P dist t m (fun s => ∃ x ∈ a :: l, Q x s)
        ≤ P dist t m (fun s => Q a s ∨ ∃ x ∈ l, Q x s) := by
          apply P_mono; intro s hs; simpa using hs
      _ ≤ P dist t m (Q a) + P dist t m (fun s => ∃ x ∈ l, Q x s) := P_or _ _ _ _ _
      _ ≤ _ := by simp only [List.map_cons, List.sum_cons]; linarith

lemma P_miss (dist : Distribution) (t : Hyp) (B : ℕ → Prop) :
    ∀ m, P dist t m (fun s => ∀ xy ∈ s, ¬ B xy.1) = (mass dist (fun x => ¬ B x))^m := by
  intro m
  induction m with
  | zero => simp [P, samples]
  | succ m ih =>
    classical
    unfold P at ih ⊢
    simp only [samples, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
    rw [pow_succ, mul_comm, ← ih]
    unfold mass
    rw [← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_def, List.map_map]
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro sw _
    simp only [List.mem_cons, forall_eq_or_imp]
    by_cases hB : B x <;> simp [hB]


lemma P_false (dist : Distribution) (t : Hyp) (m : ℕ) : P dist t m (fun _ => False) = 0 := by
  simp [P]

lemma mass_compl (dist : Distribution) (B : ℕ → Prop) :
    mass dist (fun x => ¬ B x) = 1 - mass dist B := by
  have h : mass dist B + mass dist (fun x => ¬ B x) = 1 := by
    classical
    unfold mass
    rw [← List.sum_map_add, ← total_sum dist]
    congr 1
    apply List.map_congr_left
    intro x _
    by_cases hb : B x <;> simp [hb]
  linarith

lemma mass_nonneg (dist : Distribution) (B : ℕ → Prop) : 0 ≤ mass dist B := by
  classical
  unfold mass
  apply List.sum_nonneg
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨x, -, rfl⟩ := ha
  split_ifs
  · exact dist.nonnegative x
  · exact le_refl _

lemma mass_single (dist : Distribution) (B : ℕ → Prop) (x : ℕ) (hx : x ∈ dist.support)
    (hb : B x) : dist.weight x ≤ mass dist B := by
  classical
  unfold mass
  have := List.single_le_sum (l := dist.support.map (fun x => if B x then dist.weight x else 0))
    (by
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨y, -, rfl⟩ := ha
      split_ifs
      · exact dist.nonnegative y
      · exact le_refl _)
    (if B x then dist.weight x else 0) (List.mem_map_of_mem hx)
  simpa [hb] using this

lemma bern (η : ℚ) (_h0 : 0 ≤ η) (h1 : η ≤ 1) (m : ℕ) : (1-η)^m * (1 + m*η) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : 0 ≤ (1-η)^m := pow_nonneg (by linarith) m
    have key : (1-η) * (1 + ((m:ℚ)+1)*η) ≤ 1 + m*η := by
      have : (0:ℚ) ≤ η^2 * ((m:ℚ)+1) := by positivity
      nlinarith
    calc (1-η)^(m+1) * (1 + ((m+1 : ℕ) : ℚ)*η)
        = (1-η)^m * ((1-η) * (1 + ((m:ℚ)+1)*η)) := by push_cast; ring
      _ ≤ (1-η)^m * (1 + m*η) := mul_le_mul_of_nonneg_left key hp
      _ ≤ 1 := ih

lemma bern2 (η : ℚ) (h0 : 0 < η) (h1 : η ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    (1-η)^m ≤ 1 / (m*η) := by
  have hb := bern η h0.le h1 m
  have hmq : (1:ℚ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m:ℚ)*η := by positivity
  rw [le_div_iff₀ hpos]
  have hp : 0 ≤ (1-η)^m := pow_nonneg (by linarith) m
  nlinarith

lemma P_heavy (dist : Distribution) (t : Hyp) (m : ℕ) (η : ℚ) (h0 : 0 < η) (h1 : η ≤ 1) :
    P dist t m (fun s => ∃ x ∈ dist.support, η < dist.weight x ∧ ∀ xy ∈ s, ¬ (xy.1 = x))
      ≤ (1-η)^m / η := by
  refine le_trans (P_exists dist t m (fun x s => η < dist.weight x ∧ ∀ xy ∈ s, ¬ (xy.1 = x))
    dist.support) ?_
  have hpow : 0 ≤ (1-η)^m := pow_nonneg (by linarith) m
  calc (dist.support.map (fun x => P dist t m (fun s => η < dist.weight x ∧ ∀ xy ∈ s, ¬ (xy.1 = x)))).sum
      ≤ (dist.support.map (fun x => ((1-η)^m / η) * dist.weight x)).sum := by
        apply List.sum_le_sum
        intro x hx
        by_cases hw : η < dist.weight x
        · have e1 : P dist t m (fun s => η < dist.weight x ∧ ∀ xy ∈ s, ¬ (xy.1 = x))
              ≤ P dist t m (fun s => ∀ xy ∈ s, ¬ (xy.1 = x)) := P_mono _ _ _ _ _ (fun s h => h.2)
          rw [P_miss dist t (fun y => y = x) m, mass_compl] at e1
          have hms := mass_single dist (fun y => y = x) x hx rfl
          have hmn : 0 ≤ mass dist (fun y => ¬ y = x) := mass_nonneg _ _
          rw [mass_compl] at hmn
          have e2 : (1 - mass dist (fun y => y = x))^m ≤ (1-η)^m :=
            pow_le_pow_left₀ hmn (by linarith) m
          have e3 : (1-η)^m ≤ ((1-η)^m / η) * dist.weight x := by
            rw [div_mul_eq_mul_div, le_div_iff₀ h0]
            exact mul_le_mul_of_nonneg_left hw.le hpow
          linarith
        · have e1 : P dist t m (fun s => η < dist.weight x ∧ ∀ xy ∈ s, ¬ (xy.1 = x))
              ≤ P dist t m (fun _ => False) := P_mono _ _ _ _ _ (fun s h => hw h.1)
          rw [P_false] at e1
          have : 0 ≤ ((1-η)^m / η) * dist.weight x :=
            mul_nonneg (div_nonneg hpow h0.le) (dist.nonnegative x)
          linarith
    _ = (1-η)^m / η := by rw [List.sum_map_mul_left, total_sum, mul_one]


lemma risk_eq (dist : Distribution) (g t : Hyp) :
    risk dist g t = ∑ x ∈ dist.support.toFinset, (if g x = t x then 0 else dist.weight x) := by
  unfold risk
  rw [foldl_eq_sum, zero_add, List.sum_toFinset _ dist.nodup]
  congr 1
  apply List.map_congr_left
  intro x _
  by_cases h : g x = t x <;> simp [h]

lemma risk_le (dist : Distribution) (g t : Hyp) (R : ℕ → ℚ)
    (hR : ∀ x ∈ dist.support, g x ≠ t x → dist.weight x ≤ R x)
    (hR0 : ∀ x ∈ dist.support, 0 ≤ R x) :
    risk dist g t ≤ ∑ x ∈ dist.support.toFinset, R x := by
  rw [risk_eq]
  apply Finset.sum_le_sum
  intro x hx
  rw [List.mem_toFinset] at hx
  by_cases h : g x = t x
  · rw [ifp h]; exact hR0 x hx
  · rw [ifn h]; exact hR x hx h

lemma mass_fin (dist : Distribution) (B : ℕ → Prop) [DecidablePred B] :
    mass dist B = ∑ x ∈ dist.support.toFinset, (if B x then dist.weight x else 0) := by
  unfold mass
  rw [List.sum_toFinset _ dist.nodup]
  congr 1
  apply List.map_congr_left
  intro x _
  by_cases h : B x <;> simp [h]

lemma single_sum (F : Finset ℕ) (p : ℕ) (c : ℚ) (hc : 0 ≤ c) :
    ∑ x ∈ F, (if x = p then c else 0) ≤ c := by
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact le_refl _
  · exact hc

lemma bad (d : ℕ) (t : Hyp) (ht : (∃ T, t = gH d T) ∨ (∃ j < NW d, t = fH d j))
    (dist : Distribution) (ε : ℚ) (hε : 0 < ε) (m : ℕ) (S : Sample)
    (hS : Consistent t S) (hlen : S.length = m) (hm : 1 ≤ m)
    (u : Hyp) (hu : Minimum cls psi S u) (hr : ε < risk dist u t) :
    (∃ x ∈ dist.support, ε/4 < dist.weight x ∧ ∀ xy ∈ S, ¬ (xy.1 = x)) ∨
    (ε/2 < mass dist (fun x => t x % 3 = 1) ∧ ∀ xy ∈ S, ¬ (t xy.1 % 3 = 1)) ∨
    (NW d ≤ m ∧ ∃ x ∈ dist.support, ε/(d+1) < dist.weight x ∧ ∀ xy ∈ S, ¬ (xy.1 = x)) := by
  classical
  have hne : S ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  have unsamp : ∀ x, u x ≠ t x → ∀ xy ∈ S, ¬ (xy.1 = x) := by
    intro x hx xy hxy he
    apply hx
    rw [← he, hu.2.1 xy hxy, hS xy hxy]
  by_contra hcon
  have light1 : ∀ x ∈ dist.support, u x ≠ t x → dist.weight x ≤ ε/4 := by
    intro x hx hne'
    by_contra hc
    exact hcon (Or.inl ⟨x, hx, not_le.mp hc, unsamp x hne'⟩)
  rcases classify d t ht S hS hne u hu with h | ⟨p, q, hD, hT⟩ | ⟨hW, hD⟩
  · subst h
    rw [risk_eq] at hr
    simp at hr
    linarith
  · have hle := risk_le dist u t
      (fun x => ((if x = p then ε/4 else 0) + (if x = q then ε/4 else 0)) +
        (if t x % 3 = 1 then dist.weight x else 0))
      (by
        intro x hx hne'
        have hw0 := dist.nonnegative x
        have hl := light1 x hx hne'
        rcases hD x hne' with h1 | h1 | h1
        · rw [ifp h1]
          split_ifs <;> linarith
        · rw [ifp h1]
          split_ifs <;> linarith
        · rw [ifp h1]
          split_ifs <;> linarith)
      (by
        intro x _
        have := dist.nonnegative x
        split_ifs <;> linarith)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← mass_fin] at hle
    have s1 := single_sum dist.support.toFinset p (ε/4) (by linarith)
    have s2 := single_sum dist.support.toFinset q (ε/4) (by linarith)
    have hm2 : mass dist (fun x => t x % 3 = 1) ≤ ε/2 := by
      by_contra hc
      exact hcon (Or.inr (Or.inl ⟨not_le.mp hc, hT⟩))
    linarith
  · have hNW : NW d ≤ m := by
      have hsub : (Finset.range (NW d)).image (fun j => Nat.pair d (d+j)) ⊆
          (S.map Prod.fst).toFinset := by
        intro x hx
        simp only [Finset.mem_image, Finset.mem_range] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        obtain ⟨xy, hxy, hxe⟩ := hW j hj
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨xy, hxy, hxe⟩
      have hc1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (by
        intro a b h
        simp only [Nat.pair_eq_pair] at h
        omega), Finset.card_range] at hc1
      have hc2 := List.toFinset_card_le (S.map Prod.fst)
      rw [List.length_map, hlen] at hc2
      omega
    have hd1 : (0:ℚ) < (d:ℚ) + 1 := by positivity
    have light3 : ∀ x ∈ dist.support, u x ≠ t x → dist.weight x ≤ ε/(d+1) := by
      intro x hx hne'
      by_contra hc
      exact hcon (Or.inr (Or.inr ⟨hNW, x, hx, not_le.mp hc, unsamp x hne'⟩))
    have hle := risk_le dist u t
      (fun x => if x ∈ (Finset.range d).image (Nat.pair d) then ε/(d+1) else 0)
      (by
        intro x hx hne'
        obtain ⟨i, hi, rfl⟩ := hD _ hne'
        rw [ifp (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)]
        exact light3 _ hx hne')
      (by
        intro x _
        have : 0 ≤ ε/(d+1) := by positivity
        split_ifs <;> linarith)
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul] at hle
    have hcard : ((dist.support.toFinset ∩ (Finset.range d).image (Nat.pair d)).card : ℚ) ≤ d := by
      have h1 := Finset.card_le_card (Finset.inter_subset_right
        (s₁ := dist.support.toFinset) (s₂ := (Finset.range d).image (Nat.pair d)))
      have h2 := Finset.card_image_le (s := Finset.range d) (f := Nat.pair d)
      rw [Finset.card_range] at h2
      exact_mod_cast le_trans h1 h2
    have hq : (d:ℚ) * (ε/(d+1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hd1]; nlinarith
    have : ((dist.support.toFinset ∩ (Finset.range d).image (Nat.pair d)).card : ℚ) * (ε/(d+1))
        ≤ (d:ℚ) * (ε/(d+1)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    linarith

lemma psi_le_one (u : Hyp) : psi u ≤ 1 := by
  unfold psi; split_ifs <;> norm_num

lemma psi_cases (u : Hyp) : psi u = 0 ∨ psi u = 1 := by
  unfold psi; split_ifs <;> simp

lemma minima : MinimaAttained cls psi := by
  rintro s ⟨t, ht, hc⟩
  by_cases h : ∃ u, cls u ∧ Consistent u s ∧ psi u = 0
  · obtain ⟨u, hu, hcu, hp⟩ := h
    exact ⟨u, hu, hcu, fun v _ _ => by rw [hp]; exact psi_nonneg v⟩
  · refine ⟨t, ht, hc, fun v hv hcv => ?_⟩
    rcases psi_cases v with h0 | h1
    · exact absurd ⟨v, hv, hcv, h0⟩ h
    · rw [h1]; exact psi_le_one t

lemma tail (η δ : ℚ) (h0 : 0 < η) (h1 : η ≤ 1) (m : ℕ) (hm : 1 ≤ m) (_hδ : 0 < δ)
    (h : 3 ≤ δ * m * η^2) : (1-η)^m / η ≤ δ/3 := by
  have hb := bern2 η h0 h1 m hm
  have hmq : (1:ℚ) ≤ m := by exact_mod_cast hm
  rw [div_le_iff₀ h0]
  have h2 : (1:ℚ)/(m*η) ≤ δ/3 * η := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

lemma learns : Learns cls psi := by
  classical
  intro a ha ε δ hε hε1 hδ hδ1
  obtain ⟨K, hK⟩ := exists_nat_gt (48 / (ε^2 * δ))
  refine ⟨K^3 + 1, ?_⟩
  intro m hm t ht dist
  obtain ⟨d, hd⟩ := ht
  have hm1 : 1 ≤ m := by omega
  have hKpos : (0:ℚ) < K := lt_of_le_of_lt (by positivity) hK
  have hK' : 48 < (K:ℚ) * (ε^2 * δ) := by
    rwa [div_lt_iff₀ (by positivity)] at hK
  have hmK : (K:ℚ) ≤ m := by
    have : K ≤ m := by
      have : K ≤ K^3 := by
        rcases Nat.eq_zero_or_pos K with h | h
        · simp [h]
        · calc K = K^1 := (pow_one K).symm
            _ ≤ K^3 := Nat.pow_le_pow_right h (by norm_num)
      omega
    exact_mod_cast this
  set E1 : Sample → Prop := fun S =>
    ∃ x ∈ dist.support, ε/4 < dist.weight x ∧ ∀ xy ∈ S, ¬ (xy.1 = x) with hE1
  set E2 : Sample → Prop := fun S =>
    ε/2 < mass dist (fun x => t x % 3 = 1) ∧ ∀ xy ∈ S, ¬ (t xy.1 % 3 = 1) with hE2
  set E3 : Sample → Prop := fun S =>
    NW d ≤ m ∧ ∃ x ∈ dist.support, ε/(d+1) < dist.weight x ∧ ∀ xy ∈ S, ¬ (xy.1 = x) with hE3
  have hf : Reserve.W26.SelectedDisagreement.failure a dist t m ε ≤ P dist t m (fun s => E1 s ∨ (E2 s ∨ E3 s)) := by
    unfold Reserve.W26.SelectedDisagreement.failure P
    rw [foldl_eq_sum, zero_add]
    apply List.sum_le_sum
    intro sw hsw
    obtain ⟨hw, hl, hc⟩ := samples_props dist t m sw hsw
    by_cases hr : risk dist (a sw.1) t > ε
    · rw [ifp hr]
      have hmin := ha sw.1 ⟨t, ⟨d, hd⟩, hc⟩
      have hbad : E1 sw.1 ∨ E2 sw.1 ∨ E3 sw.1 := bad d t hd dist ε hε m sw.1 hc hl hm1 (a sw.1) hmin hr
      split_ifs with hh
      · exact le_refl _
      · exact absurd hbad hh
    · rw [ifn hr]
      split_ifs
      · exact hw
      · exact le_refl _
  have hor1 := P_or dist t m E1 (fun s => E2 s ∨ E3 s)
  have hor2 := P_or dist t m E2 E3
  -- bound E1
  have hb1 : P dist t m E1 ≤ δ/3 := by
    refine le_trans (P_heavy dist t m (ε/4) (by positivity) (by linarith)) ?_
    apply tail _ _ (by positivity) (by linarith) m hm1 hδ
    have : (48:ℚ) ≤ δ * m * ε^2 := by nlinarith
    nlinarith
  -- bound E2
  have hb2 : P dist t m E2 ≤ δ/3 := by
    by_cases hms : ε/2 < mass dist (fun x => t x % 3 = 1)
    · have e1 : P dist t m E2 ≤ P dist t m (fun s => ∀ xy ∈ s, ¬ (t xy.1 % 3 = 1)) :=
        P_mono _ _ _ _ _ (fun s h => h.2)
      rw [P_miss dist t (fun x => t x % 3 = 1) m, mass_compl] at e1
      have hmn : 0 ≤ mass dist (fun x => ¬ (t x % 3 = 1)) := mass_nonneg _ _
      rw [mass_compl] at hmn
      have e2 : (1 - mass dist (fun x => t x % 3 = 1))^m ≤ (1 - ε/2)^m :=
        pow_le_pow_left₀ hmn (by linarith) m
      have e3 := tail (ε/2) δ (by positivity) (by linarith) m hm1 hδ (by nlinarith)
      have e4 : (1 - ε/2)^m ≤ (1-ε/2)^m / (ε/2) := by
        rw [le_div_iff₀ (by positivity)]
        have : 0 ≤ (1-ε/2)^m := pow_nonneg (by linarith) m
        nlinarith
      linarith
    · have e1 : P dist t m E2 ≤ P dist t m (fun _ => False) :=
        P_mono _ _ _ _ _ (fun s h => hms h.1)
      rw [P_false] at e1
      linarith
  -- bound E3
  have hb3 : P dist t m E3 ≤ δ/3 := by
    by_cases hN : NW d ≤ m
    · have hd1 : (0:ℚ) < (d:ℚ) + 1 := by positivity
      have e1 : P dist t m E3 ≤ P dist t m
          (fun s => ∃ x ∈ dist.support, ε/(d+1) < dist.weight x ∧ ∀ xy ∈ s, ¬ (xy.1 = x)) :=
        P_mono _ _ _ _ _ (fun s h => h.2)
      have e2 := P_heavy dist t m (ε/(d+1)) (by positivity)
        (by rw [div_le_one hd1]; linarith) 
      have hDK : (d+1)^2 * K ≤ m := by
        unfold NW at hN
        rcases le_total (d+1) K with h | h
        · calc (d+1)^2 * K ≤ K^2 * K := Nat.mul_le_mul_right K (Nat.pow_le_pow_left h 2)
            _ = K^3 := by ring
            _ ≤ m := by omega
        · calc (d+1)^2 * K ≤ (d+1)^2 * (d+1) := Nat.mul_le_mul_left _ h
            _ = (d+1)^3 := by ring
            _ ≤ m := hN
      have hDKq : ((d:ℚ)+1)^2 * K ≤ m := by exact_mod_cast hDK
      have e3 := tail (ε/(d+1)) δ (by positivity) (by rw [div_le_one hd1]; linarith) m hm1 hδ
        (by
          rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
          have : 48 * ((d:ℚ)+1)^2 ≤ δ * m * ε^2 := by
            have h5 : (0:ℚ) ≤ ((d:ℚ)+1)^2 := by positivity
            nlinarith
          nlinarith [sq_nonneg ((d:ℚ)+1)])
      linarith
    · have e1 : P dist t m E3 ≤ P dist t m (fun _ => False) :=
        P_mono _ _ _ _ _ (fun s h => hN h.1)
      rw [P_false] at e1
      linarith
  linarith

lemma refute : ¬ SODNecessityModel := by
  intro H
  exact not_finite (H cls psi (fun h _ => psi_nonneg h) minima learns)


end CSH24

theorem BR.solution : ¬ Reserve.W26.SelectedDisagreement.SODNecessityModel :=
  CSH24.refute
