import Boundless.Problems.Zip.ListUpdateRandomized
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open Boundless.Problems.Zip.ListUpdateRandomized MeasureTheory Finset

namespace CombListUpdate

private def moveToPosInvFn {n : ℕ} (L : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ)
    (i : Fin n) : Fin n :=
  if i.val = k then x
  else if k < i.val ∧ i.val ≤ (L x).val then L.symm ⟨i.val - 1, by omega⟩
  else L.symm i

private def moveToPos {n : ℕ} (L : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ)
    (hk : k ≤ (L x).val) : Equiv.Perm (Fin n) where
  toFun y :=
    if y = x then ⟨k, lt_of_le_of_lt hk (L x).2⟩
    else if hmid : k ≤ (L y).val ∧ (L y).val < (L x).val then ⟨(L y).val + 1, by
      have := (L x).2; omega⟩
    else L y
  invFun i := moveToPosInvFn L x k i
  left_inv y := by
    dsimp only [moveToPosInvFn]
    by_cases hy : y = x
    · subst hy
      simp
    · by_cases hmid : k ≤ (L y).val ∧ (L y).val < (L x).val
      · simp only [hy, ite_false]
        rw [dite_eq_left_of_eq_true (eq_true hmid)]
        have h1 : ¬ ((L y).val + 1 = k) := by omega
        have h2 : k < (L y).val + 1 ∧ (L y).val + 1 ≤ (L x).val := by omega
        simp only [h1, ite_false, h2, and_self, ite_true]
        have hfin : (⟨(L y).val + 1 - 1, by omega⟩ : Fin n) = L y := by
          apply Fin.ext; dsimp only; omega
        rw [hfin, L.symm_apply_apply]
      · simp only [hy, ite_false]
        rw [dite_eq_right_of_eq_false (eq_false hmid)]
        have hne : (L y).val ≠ (L x).val := fun h => hy (L.injective (Fin.ext h))
        have h1 : ¬ ((L y).val = k) := by omega
        have h2 : ¬ (k < (L y).val ∧ (L y).val ≤ (L x).val) := by omega
        simp only [h1, ite_false, h2, L.symm_apply_apply]
  right_inv i := by
    dsimp only [moveToPosInvFn]
    by_cases hik : i.val = k
    · simp only [hik, ite_true]
      exact Fin.ext hik.symm
    · by_cases hmid : k < i.val ∧ i.val ≤ (L x).val
      · simp only [hik, ite_false, hmid, and_self, ite_true]
        have hLy : (L (L.symm ⟨i.val - 1, by omega⟩)).val = i.val - 1 := by simp
        have hne : L.symm ⟨i.val - 1, by omega⟩ ≠ x := by
          intro h
          have : (L (L.symm ⟨i.val - 1, by omega⟩)).val = (L x).val :=
            congrArg Fin.val (congrArg L h)
          omega
        have hmid' : k ≤ (L (L.symm ⟨i.val - 1, by omega⟩)).val ∧
            (L (L.symm ⟨i.val - 1, by omega⟩)).val < (L x).val := by omega
        simp only [hne, ite_false]
        rw [dite_eq_left_of_eq_true (eq_true hmid')]
        exact Fin.ext (by dsimp only; omega)
      · simp only [hik, ite_false, hmid]
        have hne : L.symm i ≠ x := by
          intro h
          have hi : i = L x := by simpa using congrArg L h
          have : i.val = (L x).val := congrArg Fin.val hi
          omega
        have hmid' : ¬ (k ≤ (L (L.symm i)).val ∧ (L (L.symm i)).val < (L x).val) := by
          simp only [L.apply_symm_apply]
          omega
        simp only [hne, ite_false]
        rw [dite_eq_right_of_eq_false (eq_false hmid'), L.apply_symm_apply]

private lemma moveToPos_val {n : ℕ} (L : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ)
    (hk : k ≤ (L x).val) (y : Fin n) :
    (moveToPos L x k hk y).val =
      if y = x then k
      else if k ≤ (L y).val ∧ (L y).val < (L x).val then (L y).val + 1
      else (L y).val := by
  simp only [moveToPos, Equiv.coe_fn_mk]
  by_cases hy : y = x
  · simp [hy]
  · simp only [hy, ite_false]
    by_cases hmid : k ≤ (L y).val ∧ (L y).val < (L x).val
    · rw [dite_eq_left_of_eq_true (eq_true hmid)]
      simp only [hmid, and_self, ite_true]
    · rw [dite_eq_right_of_eq_false (eq_false hmid)]
      simp only [hmid, ite_false]

private lemma moveToPos_freeMove {n : ℕ} (L : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ)
    (hk : k ≤ (L x).val) : FreeMove L x (moveToPos L x k hk) := by
  refine ⟨fun a b ha hb => ?_, fun a ha hlt => ?_⟩
  · change (L a).val < (L b).val ↔ (moveToPos L x k hk a).val < (moveToPos L x k hk b).val
    have hax : (L a).val ≠ (L x).val := fun h => ha (L.injective (Fin.ext h))
    have hbx : (L b).val ≠ (L x).val := fun h => hb (L.injective (Fin.ext h))
    rw [moveToPos_val, moveToPos_val]
    simp only [ha, hb, ite_false]
    split_ifs <;> omega
  · change (moveToPos L x k hk a).val < (moveToPos L x k hk x).val at hlt
    change (L a).val < (L x).val
    rw [moveToPos_val, moveToPos_val] at hlt
    simp only [ha, ite_false, ite_true] at hlt
    split_ifs at hlt <;> omega

private lemma moveToPos_lt_other {n : ℕ} (L : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ)
    (hk : k ≤ (L x).val) (a b : Fin n) (ha : a ≠ x) (hb : b ≠ x) :
    moveToPos L x k hk a < moveToPos L x k hk b ↔ L a < L b :=
  ((moveToPos_freeMove L x k hk).1 a b ha hb).symm

private lemma moveToPos_lt_x {n : ℕ} (L : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ)
    (hk : k ≤ (L x).val) (a : Fin n) (ha : a ≠ x) :
    moveToPos L x k hk a < moveToPos L x k hk x ↔ (L a).val < k := by
  change (moveToPos L x k hk a).val < (moveToPos L x k hk x).val ↔ (L a).val < k
  rw [moveToPos_val, moveToPos_val]
  simp only [ha, ite_false, ite_true]
  split_ifs <;> omega

private lemma moveToPos_x_lt {n : ℕ} (L : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ)
    (hk : k ≤ (L x).val) (a : Fin n) (ha : a ≠ x) :
    moveToPos L x k hk x < moveToPos L x k hk a ↔ k ≤ (L a).val := by
  change (moveToPos L x k hk x).val < (moveToPos L x k hk a).val ↔ k ≤ (L a).val
  have hne : (L a).val ≠ (L x).val := fun h => ha (L.injective (Fin.ext h))
  rw [moveToPos_val, moveToPos_val]
  simp only [ha, ite_false, ite_true]
  split_ifs <;> omega

private def moveToFront {n : ℕ} (L : Equiv.Perm (Fin n)) (x : Fin n) : Equiv.Perm (Fin n) :=
  moveToPos L x 0 (Nat.zero_le _)

private lemma freeMove_refl {n : ℕ} (L : Equiv.Perm (Fin n)) (x : Fin n) : FreeMove L x L :=
  ⟨fun _ _ _ _ => Iff.rfl, fun _ _ h => h⟩

private lemma inversions_self {n : ℕ} (L : Equiv.Perm (Fin n)) : inversions L L = 0 := by
  rw [inversions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  exact lt_asymm h.1 h.2

private lemma stepCost_of_freeMove {n : ℕ} (L L' : Equiv.Perm (Fin n)) (x : Fin n)
    (hf : FreeMove L x L') : stepCost L x L' = (L x).val + 1 := by
  have h0 : 0 ∈ {k | ∃ L'', FreeMove L x L'' ∧ inversions L'' L' = k} :=
    ⟨L', hf, inversions_self L'⟩
  have hs : sInf {k | ∃ L'', FreeMove L x L'' ∧ inversions L'' L' = k} = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
  simp [stepCost, hs]

private def bitStep {n : ℕ} (st : Equiv.Perm (Fin n) × (Fin n → Bool)) (x : Fin n) :
    Equiv.Perm (Fin n) × (Fin n → Bool) :=
  let nb := !st.2 x
  let L' := if nb = false then moveToFront st.1 x else st.1
  (L', Function.update st.2 x nb)

private def bitRun {n : ℕ} (b₀ : Fin n → Bool) (h : List (Fin n)) :
    Equiv.Perm (Fin n) × (Fin n → Bool) :=
  h.foldl bitStep (Equiv.refl _, b₀)

private lemma bitRun_concat {n : ℕ} (b₀ : Fin n → Bool) (h : List (Fin n)) (x : Fin n) :
    bitRun b₀ (h ++ [x]) = bitStep (bitRun b₀ h) x := by
  simp [bitRun, List.foldl_append]

private lemma bitRun_freeMove {n : ℕ} (b₀ : Fin n → Bool) (h : List (Fin n)) (x : Fin n) :
    FreeMove (bitRun b₀ h).1 x (bitRun b₀ (h ++ [x])).1 := by
  rw [bitRun_concat]
  dsimp [bitStep]
  split_ifs
  · exact moveToPos_freeMove _ _ 0 (Nat.zero_le _)
  · exact freeMove_refl _ _

private def suffixAfter {α : Type*} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | a :: t => if x ∈ t then suffixAfter x t else if a = x then t else []

private lemma suffixAfter_concat {α : Type*} [DecidableEq α] (x y : α) (h : List α) :
    suffixAfter x (h ++ [y]) =
      if y = x then [] else if x ∈ h then suffixAfter x h ++ [y] else [] := by
  induction h with
  | nil =>
    simp [suffixAfter]
  | cons a t ih =>
    simp only [List.cons_append, suffixAfter]
    by_cases hxy : y = x
    · subst hxy
      simp [ih]
    · by_cases hxt : x ∈ t
      · simp [hxt, hxy, ih]
      · have hnot : x ∉ t ++ [y] := by simp [hxt, Ne.symm hxy]
        by_cases hax : a = x
        · subst hax
          simp [hnot, hxt, hxy]
        · simp [hnot, hax, hxt, hxy, Ne.symm hax]

private structure Ts2 where
  order : Bool
  seen0 : Bool
  seen1 : Bool
  cnt0 : Fin 3
  cnt1 : Fin 3
deriving DecidableEq

private def inc3 (c : Fin 3) : Fin 3 :=
  if h : c.val + 1 < 3 then ⟨c.val + 1, h⟩ else ⟨2, by omega⟩

private def ts2Step (s : Ts2) (req : Bool) : Ts2 :=
  if !req then
    let o := if s.seen0 && decide (s.cnt1.val ≤ 1) then false else s.order
    ⟨o, true, s.seen1, inc3 s.cnt0, 0⟩
  else
    let o := if s.seen1 && decide (s.cnt0.val ≤ 1) then true else s.order
    ⟨o, s.seen0, true, 0, inc3 s.cnt1⟩

private def ts2Init : Ts2 := ⟨false, false, false, 0, 0⟩

private def projPair {n : ℕ} (a b : Fin n) : List (Fin n) → List Bool
  | [] => []
  | z :: t => if z = a then false :: projPair a b t
              else if z = b then true :: projPair a b t
              else projPair a b t

private lemma projPair_append {n : ℕ} (a b : Fin n) (h₁ h₂ : List (Fin n)) :
    projPair a b (h₁ ++ h₂) = projPair a b h₁ ++ projPair a b h₂ := by
  induction h₁ with
  | nil => rfl
  | cons z t ih =>
    simp only [List.cons_append, projPair]
    split_ifs <;> simp [ih]

private lemma inc3_val (c : Fin 3) : (inc3 c).val = min 2 (c.val + 1) := by
  dsimp [inc3]
  split_ifs <;> simp <;> omega

private lemma ts2_seen_and_cnt {n : ℕ} (a b : Fin n) (hab : a ≠ b) (h : List (Fin n)) :
    let s := (projPair a b h).foldl ts2Step ts2Init
    s.seen0 = decide (a ∈ h) ∧ s.seen1 = decide (b ∈ h) ∧
    (a ∈ h → s.cnt1.val = min 2 ((suffixAfter a h).count b)) ∧
    (b ∈ h → s.cnt0.val = min 2 ((suffixAfter b h).count a)) := by
  induction h using List.reverseRecOn with
  | nil =>
    simp [projPair, ts2Init]
  | append_singleton t z ih =>
    rcases ih with ⟨hs0, hs1, hc1, hc0⟩
    rw [projPair_append, List.foldl_append]
    by_cases hza : z = a
    · subst z
      simp only [projPair, ite_true, List.foldl_cons, List.foldl_nil, ts2Step, Bool.not_false,
        List.mem_append, List.mem_singleton, or_true, decide_true, suffixAfter_concat,
        List.count_nil, Nat.min_zero, Fin.val_zero, true_and]
      refine ⟨?_, fun _ => trivial, ?_⟩
      · have hne : b ≠ a := Ne.symm hab
        simp [hs1, hne]
      · intro hb
        have hbt : b ∈ t := hb.resolve_right (Ne.symm hab)
        simp only [hab, ite_false, hbt, ite_true, List.count_append, List.count_singleton,
          beq_self_eq_true, inc3_val]
        have h0 := hc0 hbt
        omega
    · by_cases hzb : z = b
      · subst z
        have hba : b ≠ a := Ne.symm hab
        simp only [projPair, hba, ite_false, ite_true, List.foldl_cons, List.foldl_nil,
          ts2Step, Bool.not_true, Bool.false_eq_true, List.mem_append, List.mem_singleton,
          or_true, decide_true, suffixAfter_concat, List.count_nil, Nat.min_zero]
        refine ⟨?_, trivial, ?_, fun _ => rfl⟩
        · simp [hs0, hab]
        · intro ha
          have hat : a ∈ t := ha.resolve_right hab
          simp only [hat, ite_true, List.count_append, List.count_singleton,
            beq_self_eq_true, inc3_val]
          have h1 := hc1 hat
          omega
      · simp only [projPair, hza, hzb, ite_false, List.foldl_nil, List.mem_append,
          List.mem_singleton]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [hs0, Ne.symm hza]
        · simp [hs1, Ne.symm hzb]
        · intro ha
          have hat : a ∈ t := ha.resolve_right (Ne.symm hza)
          rw [suffixAfter_concat]
          simp [hza, hat, List.count_append, hzb, hc1 hat]
        · intro hb
          have hbt : b ∈ t := hb.resolve_right (Ne.symm hzb)
          rw [suffixAfter_concat]
          simp [hzb, hbt, List.count_append, hza, hc0 hbt]

private lemma ts2_rep_false (s : Ts2) (k : ℕ) (hk : 2 ≤ k) :
    ((List.replicate k false).foldl ts2Step s).order = false ∧
    ((List.replicate k false).foldl ts2Step s).cnt0.val = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  clear hk
  induction m with
  | zero =>
    simp only [Nat.zero_add, List.replicate_succ, List.replicate_zero, List.foldl_cons,
      List.foldl_nil, ts2Step, Bool.not_false, ite_true, Fin.val_zero, Nat.zero_le,
      decide_true, Bool.and_true, inc3_val]
    exact ⟨trivial, by omega⟩
  | succ m ih =>
    have hrep : List.replicate (m + 1 + 2) false = List.replicate (m + 2) false ++ [false] := by
      rw [Nat.add_right_comm, ← List.replicate_append_replicate, List.replicate_one]
    rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases ih with ⟨ho, hc⟩
    simp only [ts2Step, Bool.not_false, ite_true, inc3_val, ho, hc]
    refine ⟨?_, by omega⟩
    split_ifs <;> rfl

private lemma ts2_rep_false_seen (s : Ts2) (k : ℕ) (hk : 1 ≤ k) :
    ((List.replicate k false).foldl ts2Step s).seen0 = true ∧
    ((List.replicate k false).foldl ts2Step s).cnt1 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hrep : List.replicate (m + 1) false = List.replicate m false ++ [false] := by
    rw [← List.replicate_append_replicate, List.replicate_one]
  rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [ts2Step]

private lemma list_bool_count_zero (l : List Bool) (h : l.count true = 0) :
    l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    cases b
    · have ht : t.count true = 0 := by simpa [List.count_cons] using h
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (false :: ·) (ih ht)
    · simp at h

private lemma list_bool_count_one (l : List Bool) (h : l.count true = 1) :
    ∃ a b : ℕ, l = List.replicate a false ++ [true] ++ List.replicate b false ∧
      a + b = l.count false := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    cases x
    · have ht : t.count true = 1 := by simpa [List.count_cons] using h
      rcases ih ht with ⟨a, b, rfl, hab⟩
      refine ⟨a + 1, b, ?_, ?_⟩
      · rw [List.replicate_succ]; simp
      · have hcf :
            (false :: (List.replicate a false ++ [true] ++ List.replicate b false)).count false =
            (List.replicate a false ++ [true] ++ List.replicate b false).count false + 1 := by
          simp
        omega
    · have ht : t.count true = 0 := by
        simp only [List.count_cons, beq_self_eq_true, ite_true] at h
        omega
      refine ⟨0, t.length, ?_, ?_⟩
      · rw [List.replicate_zero, List.nil_append, List.singleton_append]
        exact congrArg (true :: ·) (list_bool_count_zero t ht)
      · have hc : t.count false = t.length := by
          conv_lhs => rw [list_bool_count_zero t ht]
          exact List.count_replicate_self
        simp [hc]

private lemma ts2_order_after_two_false (s : Ts2) (l : List Bool)
    (h0 : 2 ≤ l.count false) (h1 : l.count true ≤ 1) :
    (l.foldl ts2Step s).order = false := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with hz | ho
  · have hrep := list_bool_count_zero l hz
    have hlen : 2 ≤ l.length := by
      have : l.count false ≤ l.length := List.count_le_length
      omega
    rw [hrep]
    exact (ts2_rep_false s l.length hlen).1
  · rcases list_bool_count_one l ho with ⟨a, b, rfl, hab⟩
    rw [List.foldl_append, List.foldl_append]
    by_cases hb2 : 2 ≤ b
    · exact (ts2_rep_false _ b hb2).1
    · by_cases hb1 : b = 1
      · subst hb1
        have ha : 1 ≤ a := by omega
        rcases ts2_rep_false_seen s a ha with ⟨hseen, hcnt1⟩
        simp only [List.foldl_cons, List.foldl_nil, List.replicate_one, ts2Step, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ite_false, ite_true, hseen, hcnt1, inc3_val,
          Fin.val_zero]
        norm_num
      · have hb0 : b = 0 := by omega
        subst hb0
        have ha : 2 ≤ a := by omega
        rcases ts2_rep_false s a ha with ⟨hord, hcnt⟩
        simp only [List.replicate_zero, List.foldl_nil, List.foldl_cons, ts2Step, Bool.not_true,
          hord, hcnt]
        norm_num

private lemma list_count_map_not (l : List Bool) :
    (l.map (!·)).count false = l.count true ∧ (l.map (!·)).count true = l.count false := by
  induction l with
  | nil => simp
  | cons x t ih => cases x <;> simp [ih]

private lemma ts2_order_after_two_true (s : Ts2) (l : List Bool)
    (h0 : 2 ≤ l.count true) (h1 : l.count false ≤ 1) :
    (l.foldl ts2Step s).order = true := by
  let flip : Ts2 → Ts2 := fun t => ⟨!t.order, t.seen1, t.seen0, t.cnt1, t.cnt0⟩
  have hstep : ∀ t r, flip (ts2Step t r) = ts2Step (flip t) (!r) := by
    intro t r
    cases r <;> simp [flip, ts2Step]
  have hfold : ∀ (m : List Bool) (t : Ts2),
      flip (m.foldl ts2Step t) = (m.map (!·)).foldl ts2Step (flip t) := by
    intro m
    induction m with
    | nil => intro t; rfl
    | cons r t' ih =>
      intro t
      simp [List.foldl_cons, hstep, ih]
  have hf : ((l.map (!·)).foldl ts2Step (flip s)).order = false :=
    ts2_order_after_two_false (flip s) (l.map (!·))
      (by rw [(list_count_map_not l).1]; exact h0)
      (by rw [(list_count_map_not l).2]; exact h1)
  have h := congrArg Ts2.order (hfold l s)
  simp only [flip] at h
  rw [hf] at h
  cases ho : (l.foldl ts2Step s).order <;> simp_all

private lemma suffixAfter_isSuffix {α : Type*} [DecidableEq α] (x : α) (h : List α) :
    ∃ p : List α, p ++ suffixAfter x h = h := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | cons a t ih =>
    simp only [suffixAfter]
    by_cases hxt : x ∈ t
    · rcases ih with ⟨p, hp⟩
      exact ⟨a :: p, by simp [hxt, hp]⟩
    · by_cases hax : a = x
      · exact ⟨[a], by simp [hxt, hax]⟩
      · exact ⟨a :: t, by simp [hxt, hax]⟩

private lemma projPair_count_false {n : ℕ} (a b : Fin n) (hab : a ≠ b) (l : List (Fin n)) :
    (projPair a b l).count false = l.count a := by
  induction l with
  | nil => rfl
  | cons z t ih =>
    simp only [projPair]
    by_cases hza : z = a
    · subst hza; simp [ih]
    · by_cases hzb : z = b
      · subst hzb; simp [Ne.symm hab, ih]
      · simp [hza, hzb, ih]

private lemma projPair_count_true {n : ℕ} (a b : Fin n) (hab : a ≠ b) (l : List (Fin n)) :
    (projPair a b l).count true = l.count b := by
  induction l with
  | nil => rfl
  | cons z t ih =>
    simp only [projPair]
    by_cases hza : z = a
    · subst hza; simp [hab, ih]
    · by_cases hzb : z = b
      · subst hzb; simp [Ne.symm hab, ih]
      · simp [hza, hzb, ih]

private def tsPairLt {n : ℕ} (h : List (Fin n)) (a b : Fin n) : Bool :=
  if a < b then !((projPair a b h).foldl ts2Step ts2Init).order
  else if b < a then ((projPair b a h).foldl ts2Step ts2Init).order
  else false

private lemma tsPairLt_of_counts {n : ℕ} (h : List (Fin n)) (x y z : Fin n) (hyz : y ≠ z)
    (hy : 2 ≤ (suffixAfter x h).count y) (hz : (suffixAfter x h).count z ≤ 1) :
    tsPairLt h y z = true := by
  rcases suffixAfter_isSuffix x h with ⟨p, hp⟩
  rcases lt_or_gt_of_ne hyz with hlt | hgt
  · simp only [tsPairLt, hlt, ite_true]
    rw [← hp, projPair_append, List.foldl_append]
    have hord := ts2_order_after_two_false ((projPair y z p).foldl ts2Step ts2Init)
      (projPair y z (suffixAfter x h))
      (by rw [projPair_count_false y z hyz]; exact hy)
      (by rw [projPair_count_true y z hyz]; exact hz)
    simp [hord]
  · have hnl : ¬ (y < z) := not_lt_of_gt hgt
    simp only [tsPairLt, hnl, ite_false, hgt, ite_true]
    rw [← hp, projPair_append, List.foldl_append]
    exact ts2_order_after_two_true ((projPair z y p).foldl ts2Step ts2Init)
      (projPair z y (suffixAfter x h))
      (by rw [projPair_count_true z y (Ne.symm hyz)]; exact hy)
      (by rw [projPair_count_false z y (Ne.symm hyz)]; exact hz)

private def tsTargetPos {n : ℕ} (L : Equiv.Perm (Fin n)) (h : List (Fin n)) (x : Fin n) : ℕ :=
  if x ∈ h then
    (Finset.univ.filter fun y : Fin n =>
      (L y).val < (L x).val ∧ 2 ≤ (suffixAfter x h).count y).card
  else (L x).val

private lemma tsTargetPos_le {n : ℕ} (L : Equiv.Perm (Fin n)) (h : List (Fin n)) (x : Fin n) :
    tsTargetPos L h x ≤ (L x).val := by
  dsimp [tsTargetPos]
  split_ifs
  · calc (Finset.univ.filter fun y : Fin n =>
          (L y).val < (L x).val ∧ 2 ≤ (suffixAfter x h).count y).card
        ≤ (Finset.univ.filter fun y : Fin n => (L y).val < (L x).val).card :=
          Finset.card_le_card (fun y hy => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.1)
      _ = (Finset.univ.filter fun i : Fin n => i.val < (L x).val).card := by
          refine Finset.card_bij (fun y _ => L y) (fun y hy => ?_)
            (fun y₁ _ y₂ _ h => L.injective h) (fun i hi => ⟨L.symm i, ?_, by simp⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; simpa
      _ = (L x).val := by
          have hbij : (Finset.univ.filter fun i : Fin n => i.val < (L x).val).card =
              (Finset.range (L x).val).card := by
            refine Finset.card_bij (fun i _ => i.val) (fun i hi => ?_)
              (fun i₁ _ i₂ _ h => Fin.ext h) (fun m hm => ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
              exact hi
            · simp only [Finset.mem_range] at hm
              exact ⟨⟨m, lt_trans hm (L x).2⟩, by simp; exact Fin.lt_def.mpr hm, rfl⟩
          rw [hbij, Finset.card_range]
  · exact le_rfl

private def tsStep {n : ℕ} (st : Equiv.Perm (Fin n) × List (Fin n)) (x : Fin n) :
    Equiv.Perm (Fin n) × List (Fin n) :=
  (moveToPos st.1 x (tsTargetPos st.1 st.2 x) (tsTargetPos_le st.1 st.2 x), st.2 ++ [x])

private def tsRun {n : ℕ} (h : List (Fin n)) : Equiv.Perm (Fin n) × List (Fin n) :=
  h.foldl tsStep (Equiv.refl _, [])

private lemma tsRun_concat {n : ℕ} (h : List (Fin n)) (x : Fin n) :
    tsRun (h ++ [x]) = tsStep (tsRun h) x := by
  simp [tsRun, List.foldl_append]

private lemma tsRun_snd {n : ℕ} (h : List (Fin n)) : (tsRun h).2 = h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton t x ih =>
    rw [tsRun_concat]
    simp [tsStep, ih]

private lemma tsRun_freeMove {n : ℕ} (h : List (Fin n)) (x : Fin n) :
    FreeMove (tsRun h).1 x (tsRun (h ++ [x])).1 := by
  rw [tsRun_concat]
  exact moveToPos_freeMove (tsRun h).1 x (tsTargetPos (tsRun h).1 (tsRun h).2 x)
    (tsTargetPos_le (tsRun h).1 (tsRun h).2 x)

private lemma card_prefix_eq_of_downward {n : ℕ} (L : Equiv.Perm (Fin n)) (m : ℕ)
    (P : Fin n → Prop) [DecidablePred P]
    (hdown : ∀ y z : Fin n, (L y).val < m → (L z).val < m → P y → ¬ P z → (L y).val < (L z).val)
    (y : Fin n) (hy : (L y).val < m) :
    (L y).val < (Finset.univ.filter fun u : Fin n => (L u).val < m ∧ P u).card ↔ P y := by
  set S := Finset.univ.filter fun u : Fin n => (L u).val < m ∧ P u
  have himg : S.image (fun u => (L u).val) = Finset.range S.card := by
    have hcard : (S.image (fun u => (L u).val)).card = S.card :=
      Finset.card_image_of_injective S (fun u₁ u₂ h => L.injective (Fin.ext h))
    have hlt_all :
        ∀ a ∈ S.image (fun u => (L u).val), ∀ b < a, b ∈ S.image (fun u => (L u).val) := by
      intro a ha b hba
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hbn : b < n := lt_trans hba (L u).2
      let v : Fin n := L.symm ⟨b, hbn⟩
      have hLv : (L v).val = b := by simp [v]
      have hvm : (L v).val < m := by omega
      have hPv : P v := by
        by_contra hnv
        have := hdown u v hu.1 hvm hu.2 hnv
        omega
      exact Finset.mem_image.mpr ⟨v, by simp [S, hvm, hPv], hLv⟩
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      rw [Finset.mem_range]
      by_contra hge
      have hsub : Finset.range (a + 1) ⊆ S.image (fun u => (L u).val) := by
        intro b hb
        rw [Finset.mem_range] at hb
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hlt | rfl
        · exact hlt_all a ha b hlt
        · exact ha
      have := Finset.card_le_card hsub
      rw [Finset.card_range, hcard] at this
      omega
    · rw [Finset.card_range, hcard]
  constructor
  · intro hlt
    have hmem : (L y).val ∈ S.image (fun u => (L u).val) := by
      rw [himg, Finset.mem_range]; exact hlt
    rcases Finset.mem_image.mp hmem with ⟨u, hu, hLu⟩
    have huy : u = y := L.injective (Fin.ext hLu)
    subst huy
    exact (Finset.mem_filter.mp hu).2.2
  · intro hPy
    have hmem : (L y).val ∈ S.image (fun u => (L u).val) :=
      Finset.mem_image.mpr ⟨y, by simp [S, hy, hPy], rfl⟩
    rw [himg, Finset.mem_range] at hmem
    exact hmem

private lemma tsRun_pairwise {n : ℕ} (h : List (Fin n)) :
    ∀ a b : Fin n, ((tsRun h).1 a < (tsRun h).1 b) ↔ tsPairLt h a b = true := by
  induction h using List.reverseRecOn with
  | nil =>
    intro a b
    simp only [tsRun, List.foldl_nil, Equiv.refl_apply, tsPairLt, projPair, ts2Init]
    by_cases hab : a < b
    · simp [hab]
    · by_cases hba : b < a
      · simp [hab, hba]
      · have : a = b := le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)
        subst this
        simp
  | append_singleton t x ih =>
    rw [tsRun_concat]
    intro a b
    have hsnd : (tsRun t).2 = t := tsRun_snd t
    set L := (tsRun t).1
    set k := tsTargetPos L t x
    have hk : k ≤ (L x).val := tsTargetPos_le L t x
    have hstep1 : (tsStep (tsRun t) x).1 = moveToPos L x k hk := by
      simp [tsStep, hsnd, L, k]
    rw [hstep1]
    by_cases hax : a = x
    · subst hax
      by_cases hbx : b = a
      · subst hbx; simp [tsPairLt]
      · rw [moveToPos_x_lt L a k hk b hbx]
        have hts_step : tsPairLt (t ++ [a]) a b = true ↔
            (a ∈ t ∧ (suffixAfter a t).count b ≤ 1) ∨ (L a < L b) := by
          rcases lt_or_gt_of_ne (Ne.symm hbx) with hlt | hgt
          · have hs := ts2_seen_and_cnt a b (Ne.symm hbx) t
            simp only [tsPairLt, hlt, ite_true]
            rw [projPair_append, List.foldl_append]
            simp only [projPair, ite_true, List.foldl_cons, List.foldl_nil, ts2Step, Bool.not_false]
            have hih := ih a b
            simp only [tsPairLt, hlt, ite_true] at hih
            rw [hih]
            by_cases hat : a ∈ t
            · have hc1 := hs.2.2.1 hat
              simp only [hs.1, hat, decide_true, Bool.true_and, hc1]
              by_cases hcnt : (suffixAfter a t).count b ≤ 1
              · have : min 2 ((suffixAfter a t).count b) ≤ 1 := by omega
                simp [this, hcnt]
              · have : ¬ (min 2 ((suffixAfter a t).count b) ≤ 1) := by omega
                simp [this, hcnt]
            · simp [hs.1, hat]
          · have hnl : ¬ (a < b) := not_lt_of_gt hgt
            have hs := ts2_seen_and_cnt b a hbx t
            simp only [tsPairLt, hnl, ite_false, hgt, ite_true]
            rw [projPair_append, List.foldl_append]
            simp only [projPair, Ne.symm hbx, ite_false, ite_true, List.foldl_cons, List.foldl_nil,
              ts2Step, Bool.not_true]
            have hih := ih a b
            simp only [tsPairLt, hnl, ite_false, hgt, ite_true] at hih
            rw [hih]
            by_cases hat : a ∈ t
            · have hc0 := hs.2.2.2 hat
              simp only [hs.2.1, hat, decide_true, Bool.true_and, hc0]
              by_cases hcnt : (suffixAfter a t).count b ≤ 1
              · have : min 2 ((suffixAfter a t).count b) ≤ 1 := by omega
                simp [this, hcnt]
              · have : ¬ (min 2 ((suffixAfter a t).count b) ≤ 1) := by omega
                simp [this, hcnt]
            · simp [hs.2.1, hat]
        rw [hts_step]
        by_cases hat : a ∈ t
        · by_cases hba : (L b).val < (L a).val
          · have hdown : ∀ y z : Fin n, (L y).val < (L a).val → (L z).val < (L a).val →
                2 ≤ (suffixAfter a t).count y → ¬ (2 ≤ (suffixAfter a t).count z) →
                (L y).val < (L z).val := by
              intro y z _ _ hy hz
              have hyz : y ≠ z := fun h => by subst h; exact hz hy
              exact (ih y z).2 (tsPairLt_of_counts t a y z hyz hy (by omega))
            have hiff := card_prefix_eq_of_downward L (L a).val
              (fun u => 2 ≤ (suffixAfter a t).count u) hdown b hba
            have hk_eq : k = (Finset.univ.filter fun u : Fin n =>
                (L u).val < (L a).val ∧ 2 ≤ (suffixAfter a t).count u).card := by
              simp [k, tsTargetPos, hat]
            rw [hk_eq]
            have hnotLa : ¬ (L a < L b) := fun h => by have := Fin.lt_def.mp h; omega
            simp only [hat, true_and, hnotLa, or_false]
            constructor
            · intro hle
              by_contra hgt2
              have := hiff.2 (by omega)
              omega
            · intro hle1
              by_contra hlt2
              have := hiff.1 (by omega)
              omega
          · have hLa : L a < L b := Fin.lt_def.mpr (by
              have hne : (L a).val ≠ (L b).val := fun h => hbx (L.injective (Fin.ext h.symm))
              omega)
            have hkle : k ≤ (L b).val := le_trans hk (by omega)
            simp [hLa, hkle]
        · have hk_eq : k = (L a).val := by simp [k, tsTargetPos, hat]
          rw [hk_eq]
          simp only [hat, false_and, false_or]
          have hne : (L a).val ≠ (L b).val := fun h => hbx (L.injective (Fin.ext h.symm))
          change (L a).val ≤ (L b).val ↔ (L a).val < (L b).val
          omega
    · by_cases hbx : b = x
      · subst hbx
        rw [moveToPos_lt_x L b k hk a hax]
        have hts_step : tsPairLt (t ++ [b]) a b = true ↔
            (L a < L b) ∧ ¬ (b ∈ t ∧ (suffixAfter b t).count a ≤ 1) := by
          rcases lt_or_gt_of_ne hax with hlt | hgt
          · have hs := ts2_seen_and_cnt a b hax t
            simp only [tsPairLt, hlt, ite_true]
            rw [projPair_append, List.foldl_append]
            simp only [projPair, Ne.symm hax, ite_false, ite_true, List.foldl_cons, List.foldl_nil,
              ts2Step, Bool.not_true]
            have hih := ih a b
            simp only [tsPairLt, hlt, ite_true] at hih
            rw [hih]
            by_cases hbt : b ∈ t
            · have hc0 := hs.2.2.2 hbt
              simp only [hs.2.1, hbt, decide_true, Bool.true_and, hc0]
              by_cases hcnt : (suffixAfter b t).count a ≤ 1
              · have : min 2 ((suffixAfter b t).count a) ≤ 1 := by omega
                simp [this, hcnt]
              · have : ¬ (min 2 ((suffixAfter b t).count a) ≤ 1) := by omega
                simp [this, hcnt]
            · simp [hs.2.1, hbt]
          · have hnl : ¬ (a < b) := not_lt_of_gt hgt
            have hs := ts2_seen_and_cnt b a (Ne.symm hax) t
            simp only [tsPairLt, hnl, ite_false, hgt, ite_true]
            rw [projPair_append, List.foldl_append]
            simp only [projPair, ite_true, List.foldl_cons, List.foldl_nil, ts2Step, Bool.not_false]
            have hih := ih a b
            simp only [tsPairLt, hnl, ite_false, hgt, ite_true] at hih
            rw [hih]
            by_cases hbt : b ∈ t
            · have hc1 := hs.2.2.1 hbt
              simp only [hs.1, hbt, decide_true, Bool.true_and, hc1]
              by_cases hcnt : (suffixAfter b t).count a ≤ 1
              · have : min 2 ((suffixAfter b t).count a) ≤ 1 := by omega
                simp [this, hcnt]
              · have : ¬ (min 2 ((suffixAfter b t).count a) ≤ 1) := by omega
                simp [this, hcnt]
            · simp [hs.1, hbt]
        rw [hts_step]
        by_cases hbt : b ∈ t
        · by_cases hab : (L a).val < (L b).val
          · have hdown : ∀ y z : Fin n, (L y).val < (L b).val → (L z).val < (L b).val →
                2 ≤ (suffixAfter b t).count y → ¬ (2 ≤ (suffixAfter b t).count z) →
                (L y).val < (L z).val := by
              intro y z _ _ hy hz
              have hyz : y ≠ z := fun h => by subst h; exact hz hy
              exact (ih y z).2 (tsPairLt_of_counts t b y z hyz hy (by omega))
            have hiff := card_prefix_eq_of_downward L (L b).val
              (fun u => 2 ≤ (suffixAfter b t).count u) hdown a hab
            have hk_eq : k = (Finset.univ.filter fun u : Fin n =>
                (L u).val < (L b).val ∧ 2 ≤ (suffixAfter b t).count u).card := by
              simp [k, tsTargetPos, hbt]
            rw [hk_eq, hiff]
            have hLa : L a < L b := Fin.lt_def.mpr hab
            simp only [hLa, hbt, true_and]
            omega
          · have hnotLa : ¬ (L a < L b) := fun h => hab (Fin.lt_def.mp h)
            have hnotk : ¬ ((L a).val < k) := by omega
            simp [hnotLa, hnotk]
        · have hk_eq : k = (L b).val := by simp [k, tsTargetPos, hbt]
          rw [hk_eq]
          simp only [hbt, false_and, not_false_eq_true, and_true]
          exact Fin.lt_def.symm
      · rw [moveToPos_lt_other L x k hk a b hax hbx, ih a b]
        simp only [tsPairLt]
        by_cases hab : a < b
        · simp [hab, projPair_append, projPair, Ne.symm hax, Ne.symm hbx]
        · by_cases hba : b < a
          · simp [hab, hba, projPair_append, projPair, Ne.symm hax, Ne.symm hbx]
          · simp [hab, hba]

private structure Bit2 where
  o00 : Bool
  o01 : Bool
  o10 : Bool
  o11 : Bool
  p0 : Bool
  p1 : Bool
deriving DecidableEq

private def bit2Step (s : Bit2) (req : Bool) : Bit2 :=
  let np0 := xor s.p0 (!req)
  let np1 := xor s.p1 req
  let upd (o b0 b1 : Bool) : Bool :=
    if !req then (if xor b0 np0 = false then false else o)
    else (if xor b1 np1 = false then true else o)
  ⟨upd s.o00 false false, upd s.o01 false true,
   upd s.o10 true false, upd s.o11 true true, np0, np1⟩

private def bit2Init : Bit2 := ⟨false, false, false, false, false, false⟩

private def bit2Get (s : Bit2) (b0 b1 : Bool) : Bool :=
  match b0, b1 with
  | false, false => s.o00
  | false, true => s.o01
  | true, false => s.o10
  | true, true => s.o11

private lemma bitRun_pairwise {n : ℕ} (b₀ : Fin n → Bool) (h : List (Fin n)) (a b : Fin n)
    (hab : a < b) :
    let st := bitRun b₀ h
    let s2 := (projPair a b h).foldl bit2Step bit2Init
    decide (st.1 b < st.1 a) = bit2Get s2 (b₀ a) (b₀ b) ∧
    st.2 a = xor (b₀ a) s2.p0 ∧ st.2 b = xor (b₀ b) s2.p1 := by
  induction h using List.reverseRecOn with
  | nil =>
    cases h0 : b₀ a <;> cases h1 : b₀ b <;>
      simp [bitRun, projPair, bit2Init, bit2Get, not_lt_of_gt hab, h0, h1]
  | append_singleton t z ih =>
    rcases ih with ⟨hord, hba, hbb⟩
    rw [bitRun_concat, projPair_append, List.foldl_append]
    by_cases hza : z = a
    · subst z
      simp only [projPair, ite_true, List.foldl_cons, List.foldl_nil, bitStep, bit2Step,
        Bool.not_false, Function.update_self, Function.update_of_ne (ne_of_gt hab),
        hba, hbb]
      have hnp0 : (!(xor (b₀ a) ((projPair a b t).foldl bit2Step bit2Init).p0)) =
          xor (b₀ a) (xor ((projPair a b t).foldl bit2Step bit2Init).p0 true) := by
        cases b₀ a <;> cases ((projPair a b t).foldl bit2Step bit2Init).p0 <;> rfl
      refine ⟨?_, hnp0, by simp⟩
      rw [hnp0]
      by_cases h0 : xor (b₀ a) (xor ((projPair a b t).foldl bit2Step bit2Init).p0 true) = false
      · have hnot : ¬ (moveToFront (bitRun b₀ t).1 a b < moveToFront (bitRun b₀ t).1 a a) := by
          rw [moveToFront, moveToPos_lt_x _ _ 0 (Nat.zero_le _) b (ne_of_gt hab)]
          simp
        cases ha0 : b₀ a <;> cases hb0 : b₀ b <;>
          simp_all [bit2Get]
      · cases ha0 : b₀ a <;> cases hb0 : b₀ b <;>
          simp_all [bit2Get]
    · by_cases hzb : z = b
      · subst z
        have hba' : b ≠ a := ne_of_gt hab
        simp only [projPair, hba', ite_false, ite_true, List.foldl_cons, List.foldl_nil,
          bitStep, bit2Step, Bool.not_true, Function.update_self,
          Function.update_of_ne (ne_of_lt hab), hba, hbb]
        have hnp1 : (!(xor (b₀ b) ((projPair a b t).foldl bit2Step bit2Init).p1)) =
            xor (b₀ b) (xor ((projPair a b t).foldl bit2Step bit2Init).p1 true) := by
          cases b₀ b <;> cases ((projPair a b t).foldl bit2Step bit2Init).p1 <;> rfl
        refine ⟨?_, by simp, hnp1⟩
        rw [hnp1]
        by_cases h1 : xor (b₀ b) (xor ((projPair a b t).foldl bit2Step bit2Init).p1 true) = false
        · have hlt : moveToFront (bitRun b₀ t).1 b b < moveToFront (bitRun b₀ t).1 b a := by
            rw [moveToFront, moveToPos_x_lt _ _ 0 (Nat.zero_le _) a (ne_of_lt hab)]
            exact Nat.zero_le _
          cases ha0 : b₀ a <;> cases hb0 : b₀ b <;>
            simp_all [bit2Get]
        · cases ha0 : b₀ a <;> cases hb0 : b₀ b <;>
            simp_all [bit2Get]
      · simp only [projPair, hza, hzb, ite_false, List.foldl_nil, bitStep,
          Function.update_of_ne (Ne.symm hza), Function.update_of_ne (Ne.symm hzb),
          hba, hbb, and_true]
        split_ifs
        · simp only [moveToFront, moveToPos_lt_other _ _ 0 (Nat.zero_le _) b a
            (Ne.symm hzb) (Ne.symm hza), hord]
        · exact hord

private abbrev Comb2 := Bit2 × Ts2

private def comb2Step (s : Comb2) (req : Bool) : Comb2 :=
  (bit2Step s.1 req, ts2Step s.2 req)

private def b2n (b : Bool) : ℕ := if b then 1 else 0

private def bitCost4 (b : Bit2) (req : Bool) : ℕ :=
  if !req then b2n b.o00 + b2n b.o01 + b2n b.o10 + b2n b.o11
  else b2n (!b.o00) + b2n (!b.o01) + b2n (!b.o10) + b2n (!b.o11)

private def tsCost1 (t : Ts2) (req : Bool) : ℕ :=
  if !req then b2n t.order else b2n (!t.order)

private def combCost5 (s : Comb2) (req : Bool) : ℕ :=
  bitCost4 s.1 req + tsCost1 s.2 req

private def phi (s : Comb2) (o : Bool) : ℕ :=
  let k := b2n (s.1.o00 != o) + b2n (s.1.o01 != o) +
           b2n (s.1.o10 != o) + b2n (s.1.o11 != o)
  match k with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 5
  | _ => 8

private def offCost2 (req o o2 : Bool) : ℕ :=
  (if (!req && o) || (req && !o) then 1 else 0) +
  (if (!req && !o && o2) || (req && o && !o2) then 1 else 0)

private def canon (i : Fin 31) : Comb2 :=
  match i.val with
  |  0 => ⟨⟨false, false, false, false, false, false⟩, ⟨false, false, false, 0, 0⟩⟩
  |  1 => ⟨⟨false, false, false, false, true, false⟩, ⟨false, true, false, 1, 0⟩⟩
  |  2 => ⟨⟨false, true, false, true, false, true⟩, ⟨false, false, true, 0, 1⟩⟩
  |  3 => ⟨⟨false, false, false, false, false, false⟩, ⟨false, true, false, 2, 0⟩⟩
  |  4 => ⟨⟨false, true, false, true, true, true⟩, ⟨false, true, true, 0, 1⟩⟩
  |  5 => ⟨⟨false, true, false, false, true, true⟩, ⟨false, true, true, 1, 0⟩⟩
  |  6 => ⟨⟨true, true, true, true, false, false⟩, ⟨true, false, true, 0, 2⟩⟩
  |  7 => ⟨⟨false, false, false, false, true, false⟩, ⟨false, true, false, 2, 0⟩⟩
  |  8 => ⟨⟨false, true, false, true, false, true⟩, ⟨false, true, true, 0, 1⟩⟩
  |  9 => ⟨⟨false, false, false, true, false, true⟩, ⟨false, true, true, 1, 0⟩⟩
  | 10 => ⟨⟨true, true, true, true, true, false⟩, ⟨true, true, true, 0, 2⟩⟩
  | 11 => ⟨⟨false, false, false, false, false, true⟩, ⟨false, true, true, 2, 0⟩⟩
  | 12 => ⟨⟨true, true, true, false, true, false⟩, ⟨true, true, true, 0, 1⟩⟩
  | 13 => ⟨⟨true, true, false, false, true, false⟩, ⟨true, true, true, 1, 0⟩⟩
  | 14 => ⟨⟨true, true, true, true, false, true⟩, ⟨true, false, true, 0, 2⟩⟩
  | 15 => ⟨⟨true, true, true, true, false, false⟩, ⟨true, true, true, 0, 2⟩⟩
  | 16 => ⟨⟨false, false, false, false, true, true⟩, ⟨false, true, true, 2, 0⟩⟩
  | 17 => ⟨⟨true, false, true, true, false, false⟩, ⟨true, true, true, 0, 1⟩⟩
  | 18 => ⟨⟨false, false, true, true, false, false⟩, ⟨true, true, true, 1, 0⟩⟩
  | 19 => ⟨⟨true, true, true, true, true, true⟩, ⟨true, true, true, 0, 2⟩⟩
  | 20 => ⟨⟨true, false, true, false, false, false⟩, ⟨false, true, true, 0, 1⟩⟩
  | 21 => ⟨⟨false, false, true, false, false, false⟩, ⟨false, true, true, 1, 0⟩⟩
  | 22 => ⟨⟨false, false, false, false, false, false⟩, ⟨false, true, true, 2, 0⟩⟩
  | 23 => ⟨⟨true, true, false, true, true, true⟩, ⟨true, true, true, 0, 1⟩⟩
  | 24 => ⟨⟨true, true, false, false, true, true⟩, ⟨true, true, true, 1, 0⟩⟩
  | 25 => ⟨⟨true, true, true, true, false, true⟩, ⟨true, true, true, 0, 2⟩⟩
  | 26 => ⟨⟨true, false, true, false, true, false⟩, ⟨false, true, true, 0, 1⟩⟩
  | 27 => ⟨⟨true, false, false, false, true, false⟩, ⟨false, true, true, 1, 0⟩⟩
  | 28 => ⟨⟨false, false, false, false, true, false⟩, ⟨false, true, true, 2, 0⟩⟩
  | 29 => ⟨⟨false, true, true, true, false, true⟩, ⟨true, true, true, 0, 1⟩⟩
  | _  => ⟨⟨false, false, true, true, false, true⟩, ⟨true, true, true, 1, 0⟩⟩

private def stepIdx (i : Fin 31) (r : Bool) : Fin 31 :=
  match i.val, r with
  |  0, false =>  1 |  0, true =>  2
  |  1, false =>  3 |  1, true =>  4
  |  2, false =>  5 |  2, true =>  6
  |  3, false =>  7 |  3, true =>  8
  |  4, false =>  9 |  4, true => 10
  |  5, false => 11 |  5, true => 12
  |  6, false => 13 |  6, true => 14
  |  7, false =>  3 |  7, true =>  4
  |  8, false =>  5 |  8, true => 15
  |  9, false => 16 |  9, true => 17
  | 10, false => 18 | 10, true => 19
  | 11, false => 16 | 11, true => 20
  | 12, false => 21 | 12, true => 19
  | 13, false => 22 | 13, true => 23
  | 14, false => 24 | 14, true =>  6
  | 15, false => 13 | 15, true => 25
  | 16, false => 11 | 16, true => 26
  | 17, false => 27 | 17, true => 25
  | 18, false => 28 | 18, true => 29
  | 19, false => 30 | 19, true => 10
  | 20, false => 27 | 20, true => 25
  | 21, false => 28 | 21, true => 29
  | 22, false => 28 | 22, true =>  8
  | 23, false =>  9 | 23, true => 10
  | 24, false => 11 | 24, true => 12
  | 25, false => 24 | 25, true => 15
  | 26, false => 21 | 26, true => 19
  | 27, false => 22 | 27, true => 23
  | 28, false => 22 | 28, true =>  4
  | 29, false =>  5 | 29, true => 15
  | _,  false => 16 | _,  true => 17

private lemma canon_step : ∀ (i : Fin 31) (r : Bool),
    comb2Step (canon i) r = canon (stepIdx i r) := by
  decide

private lemma potential_req : ∀ (i : Fin 31) (r o o2 : Bool),
    combCost5 (canon i) r + phi (canon (stepIdx i r)) o2 ≤
      phi (canon i) o + 8 * offCost2 r o o2 := by
  decide

private lemma potential_swap : ∀ (i : Fin 31) (o o2 : Bool),
    phi (canon i) o2 ≤ phi (canon i) o + 8 * b2n (o != o2) := by
  decide

private lemma pair_potential_step {n : ℕ} (a b : Fin n) (hab : a < b) (x : Fin n)
    (i : Fin 31) (L L' : Equiv.Perm (Fin n)) :
    let o := decide (L b < L a)
    let o2 := decide (L' b < L' a)
    let i' := if x = a then stepIdx i false else if x = b then stepIdx i true else i
    let on5 := if x = a then combCost5 (canon i) false
               else if x = b then combCost5 (canon i) true else 0
    let offA := (if x = a ∧ L b < L a then 1 else 0) + (if x = b ∧ L a < L b then 1 else 0)
    let offP := if (x = a ∧ L a < L b ∧ L' b < L' a) ∨
                   (x = b ∧ L b < L a ∧ L' a < L' b) ∨
                   (x ≠ a ∧ x ≠ b ∧ ((L a < L b ∧ L' b < L' a) ∨ (L b < L a ∧ L' a < L' b)))
                then 1 else 0
    on5 + phi (canon i') o2 ≤ phi (canon i) o + 8 * (offA + offP) := by
  dsimp only
  have hne : a ≠ b := ne_of_lt hab
  have hLab : L a ≠ L b := fun h => hne (L.injective h)
  have hL'ab : L' a ≠ L' b := fun h => hne (L'.injective h)
  by_cases hxa : x = a
  · subst x
    have h := potential_req i false (decide (L b < L a)) (decide (L' b < L' a))
    simp only [ite_true, hne, ite_false]
    have hoff : offCost2 false (decide (L b < L a)) (decide (L' b < L' a)) =
        (if L b < L a then 1 else 0) + (if L a < L b ∧ L' b < L' a then 1 else 0) := by
      rcases lt_or_gt_of_ne hLab with h1 | h1 <;> rcases lt_or_gt_of_ne hL'ab with h2 | h2
      · simp [offCost2, h1, not_lt_of_gt h1, not_lt_of_gt h2]
      · simp [offCost2, h1, h2, not_lt_of_gt h1]
      · simp [offCost2, h1, not_lt_of_gt h1, not_lt_of_gt h2]
      · simp [offCost2, h1, h2, not_lt_of_gt h1]
    simpa [hoff] using h
  · by_cases hxb : x = b
    · subst x
      have h := potential_req i true (decide (L b < L a)) (decide (L' b < L' a))
      simp only [hxa, ite_false, ite_true]
      have hoff : offCost2 true (decide (L b < L a)) (decide (L' b < L' a)) =
          (if L a < L b then 1 else 0) + (if L b < L a ∧ L' a < L' b then 1 else 0) := by
        rcases lt_or_gt_of_ne hLab with h1 | h1 <;> rcases lt_or_gt_of_ne hL'ab with h2 | h2
        · simp [offCost2, h1, not_lt_of_gt h1, not_lt_of_gt h2]
        · simp [offCost2, h1, not_lt_of_gt h1, h2]
        · simp [offCost2, h1, h2, not_lt_of_gt h1, not_lt_of_gt h2]
        · simp [offCost2, h1, h2, not_lt_of_gt h1, not_lt_of_gt h2]
      simpa [hoff] using h
    · have h := potential_swap i (decide (L b < L a)) (decide (L' b < L' a))
      simp only [hxa, hxb, ite_false, zero_add, false_and, false_or]
      have hsw : b2n (decide (L b < L a) != decide (L' b < L' a)) =
          if x ≠ a ∧ x ≠ b ∧ ((L a < L b ∧ L' b < L' a) ∨ (L b < L a ∧ L' a < L' b))
          then 1 else 0 := by
        simp only [Ne, hxa, hxb, not_false_eq_true, true_and]
        rcases lt_or_gt_of_ne hLab with h1 | h1 <;> rcases lt_or_gt_of_ne hL'ab with h2 | h2
        · simp [b2n, h1, not_lt_of_gt h1, not_lt_of_gt h2]
        · simp [b2n, h1, h2, not_lt_of_gt h1, not_lt_of_gt h2]
        · simp [b2n, h1, h2, not_lt_of_gt h1, not_lt_of_gt h2]
        · simp [b2n, h1, h2, not_lt_of_gt h1, not_lt_of_gt h2]
      simpa only [hsw] using h

private lemma inv_bound_pairs {n : ℕ} (L L'' L' : Equiv.Perm (Fin n)) (x : Fin n)
    (hf : FreeMove L x L'') :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧
      ((x = p.1 ∧ L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
       (x = p.2 ∧ L p.2 < L p.1 ∧ L' p.1 < L' p.2) ∨
       (x ≠ p.1 ∧ x ≠ p.2 ∧ ((L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
         (L p.2 < L p.1 ∧ L' p.1 < L' p.2))))).card ≤ inversions L'' L' := by
  let S := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧
      ((x = p.1 ∧ L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
       (x = p.2 ∧ L p.2 < L p.1 ∧ L' p.1 < L' p.2) ∨
       (x ≠ p.1 ∧ x ≠ p.2 ∧ ((L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
         (L p.2 < L p.1 ∧ L' p.1 < L' p.2))))
  let T := Finset.univ.filter fun p : Fin n × Fin n => L'' p.1 < L'' p.2 ∧ L' p.2 < L' p.1
  change S.card ≤ T.card
  let f : Fin n × Fin n → Fin n × Fin n := fun p => if L p.1 < L p.2 then p else (p.2, p.1)
  refine Finset.card_le_card_of_injOn f (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
  · simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hlt, hcase⟩
    simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and, f]
    rcases hcase with ⟨rfl, hL, hL'⟩ | ⟨rfl, hL, hL'⟩ | ⟨h1, h2, ⟨hL, hL'⟩ | ⟨hL, hL'⟩⟩
    · simp only [hL, ite_true]
      refine ⟨?_, hL'⟩
      by_contra hge
      have hne : p.2 ≠ p.1 := ne_of_gt hlt
      have hlt2 : L'' p.2 < L'' p.1 :=
        lt_of_le_of_ne (not_lt.mp hge) (fun h => hne (L''.injective h))
      exact lt_asymm hL (hf.2 p.2 hne hlt2)
    · simp only [not_lt_of_gt hL, ite_false]
      refine ⟨?_, hL'⟩
      by_contra hge
      have hne : p.1 ≠ p.2 := ne_of_lt hlt
      have hlt2 : L'' p.1 < L'' p.2 :=
        lt_of_le_of_ne (not_lt.mp hge) (fun h => hne (L''.injective h))
      exact lt_asymm hL (hf.2 p.1 hne hlt2)
    · simp only [hL, ite_true]
      exact ⟨(hf.1 p.1 p.2 (Ne.symm h1) (Ne.symm h2)).1 hL, hL'⟩
    · simp only [not_lt_of_gt hL, ite_false]
      exact ⟨(hf.1 p.2 p.1 (Ne.symm h2) (Ne.symm h1)).1 hL, hL'⟩
  · simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    simp only [f] at heq
    split_ifs at heq with h1 h2 h2
    · exact heq
    · have h' := Prod.mk.inj heq
      exfalso
      exact lt_asymm hp₁.1 (h'.1 ▸ h'.2 ▸ hp₂.1)
    · have h' := Prod.mk.inj heq
      exfalso
      exact lt_asymm hp₁.1 (h'.1 ▸ h'.2 ▸ hp₂.1)
    · have h' := Prod.mk.inj heq
      exact Prod.ext h'.2 h'.1

private lemma access_eq_pairs {n : ℕ} (L : Equiv.Perm (Fin n)) (x : Fin n) :
    (L x).val = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      ((if x = p.1 ∧ L p.2 < L p.1 then 1 else 0) +
       (if x = p.2 ∧ L p.1 < L p.2 then 1 else 0)) := by
  have h1 : (L x).val = (Finset.univ.filter fun y : Fin n => L y < L x).card := by
    have hb : (Finset.univ.filter fun y : Fin n => L y < L x).card =
        (Finset.range (L x).val).card := by
      refine Finset.card_bij (fun y _ => (L y).val) (fun y hy => ?_)
        (fun y₁ _ y₂ _ h => L.injective (Fin.ext h)) (fun m hm => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hy ⊢
        exact Fin.lt_def.mp hy
      · simp only [Finset.mem_range] at hm
        exact ⟨L.symm ⟨m, lt_trans hm (L x).2⟩, by simp; exact Fin.lt_def.mpr hm, by simp⟩
    rw [hb, Finset.card_range]
  rw [h1]
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      ((if x = p.1 ∧ L p.2 < L p.1 then 1 else 0) +
       (if x = p.2 ∧ L p.1 < L p.2 then 1 else 0)) =
      (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ ((x = p.1 ∧ L p.2 < L p.1) ∨ (x = p.2 ∧ L p.1 < L p.2))).card := by
    rw [Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hlt : p.1 < p.2
    · simp only [hlt, ite_true, true_and]
      by_cases hA : x = p.1 ∧ L p.2 < L p.1
      · simp [hA, ne_of_lt hlt]
      · by_cases hB : x = p.2 ∧ L p.1 < L p.2
        · simp [hB, ne_of_gt hlt]
        · simp [hA, hB]
    · simp [hlt]
  rw [h2]
  refine Finset.card_bij (fun y _ => if x < y then (x, y) else (y, x))
    (fun y hy => ?_) (fun y₁ hy₁ y₂ hy₂ heq => ?_) (fun p hp => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hne : y ≠ x := fun h => by subst h; exact lt_irrefl _ hy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [not_lt_of_gt hlt, hlt, hy]
    · simp [hgt, hy]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    have hne₁ : y₁ ≠ x := fun h => by subst h; exact lt_irrefl _ hy₁
    have hne₂ : y₂ ≠ x := fun h => by subst h; exact lt_irrefl _ hy₂
    split_ifs at heq with h1 h2 h2
    · exact (Prod.mk.inj heq).2
    · exfalso; exact hne₁ (Prod.mk.inj heq).2
    · exfalso; exact hne₂ (Prod.mk.inj heq).2.symm
    · exact (Prod.mk.inj heq).1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hlt, ⟨rfl, hL⟩ | ⟨rfl, hL⟩⟩
    · exact ⟨p.2, by simp [hL], by simp [hlt]⟩
    · exact ⟨p.1, by simp [hL], by simp [not_lt_of_gt hlt]⟩

private lemma stepCost_ge_pairs {n : ℕ} (L L' : Equiv.Perm (Fin n)) (x : Fin n) :
    1 + ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      (((if x = p.1 ∧ L p.2 < L p.1 then 1 else 0) +
        (if x = p.2 ∧ L p.1 < L p.2 then 1 else 0)) +
       (if (x = p.1 ∧ L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
           (x = p.2 ∧ L p.2 < L p.1 ∧ L' p.1 < L' p.2) ∨
           (x ≠ p.1 ∧ x ≠ p.2 ∧ ((L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
             (L p.2 < L p.1 ∧ L' p.1 < L' p.2)))
        then 1 else 0)) ≤ stepCost L x L' := by
  rw [stepCost, Finset.sum_add_distrib, ← access_eq_pairs L x]
  have hne : {k | ∃ L'', FreeMove L x L'' ∧ inversions L'' L' = k}.Nonempty :=
    ⟨inversions L L', L, freeMove_refl L x, rfl⟩
  have hmem := Nat.sInf_mem hne
  rcases hmem with ⟨L'', hf, hinv⟩
  have hp : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      if (x = p.1 ∧ L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
         (x = p.2 ∧ L p.2 < L p.1 ∧ L' p.1 < L' p.2) ∨
         (x ≠ p.1 ∧ x ≠ p.2 ∧ ((L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
           (L p.2 < L p.1 ∧ L' p.1 < L' p.2)))
      then 1 else 0) ≤ inversions L'' L' := by
    have hcard : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        if (x = p.1 ∧ L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
           (x = p.2 ∧ L p.2 < L p.1 ∧ L' p.1 < L' p.2) ∨
           (x ≠ p.1 ∧ x ≠ p.2 ∧ ((L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
             (L p.2 < L p.1 ∧ L' p.1 < L' p.2)))
        then 1 else 0) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧
        ((x = p.1 ∧ L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
         (x = p.2 ∧ L p.2 < L p.1 ∧ L' p.1 < L' p.2) ∨
         (x ≠ p.1 ∧ x ≠ p.2 ∧ ((L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
           (L p.2 < L p.1 ∧ L' p.1 < L' p.2))))).card := by
      rw [Finset.card_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hlt : p.1 < p.2 <;> simp [hlt]
    rw [hcard]
    exact inv_bound_pairs L L'' L' x hf
  omega

private lemma canon_fold_stepIdx (l : List Bool) (i : Fin 31) :
    canon (l.foldl stepIdx i) = l.foldl comb2Step (canon i) := by
  induction l generalizing i with
  | nil => rfl
  | cons r t ih =>
    simp only [List.foldl_cons]
    rw [ih, canon_step]

private lemma foldl_comb2Step (l : List Bool) (s : Comb2) :
    l.foldl comb2Step s = (l.foldl bit2Step s.1, l.foldl ts2Step s.2) := by
  induction l generalizing s with
  | nil => rfl
  | cons r t ih =>
    simp only [List.foldl_cons, comb2Step]
    exact ih _

private lemma pair_schedule_bound {n : ℕ} (a b : Fin n) (hab : a < b)
    (σ : List (Fin n)) (Ls : ℕ → Equiv.Perm (Fin n)) (h0 : Ls 0 = Equiv.refl _) :
    ∑ t : Fin σ.length,
      (let h := σ.take t.val
       let idx := (projPair a b h).foldl stepIdx 0
       if σ.get t = a then combCost5 (canon idx) false
       else if σ.get t = b then combCost5 (canon idx) true else 0) ≤
    8 * ∑ t : Fin σ.length,
      (let L := Ls t.val
       let L' := Ls (t.val + 1)
       let x := σ.get t
       ((if x = a ∧ L b < L a then 1 else 0) + (if x = b ∧ L a < L b then 1 else 0)) +
       (if (x = a ∧ L a < L b ∧ L' b < L' a) ∨
           (x = b ∧ L b < L a ∧ L' a < L' b) ∨
           (x ≠ a ∧ x ≠ b ∧ ((L a < L b ∧ L' b < L' a) ∨ (L b < L a ∧ L' a < L' b)))
        then 1 else 0)) := by
  have hmain : ∀ m (hm : m ≤ σ.length),
      (∑ t ∈ Finset.range m,
        let idx := (projPair a b (σ.take t)).foldl stepIdx 0
        if hlt : t < σ.length then
          let x := σ.get ⟨t, hlt⟩
          if x = a then combCost5 (canon idx) false
          else if x = b then combCost5 (canon idx) true else 0
        else 0) +
      phi (canon ((projPair a b (σ.take m)).foldl stepIdx 0)) (decide (Ls m b < Ls m a)) ≤
      8 * ∑ t ∈ Finset.range m,
        if hlt : t < σ.length then
          let L := Ls t
          let L' := Ls (t + 1)
          let x := σ.get ⟨t, hlt⟩
          ((if x = a ∧ L b < L a then 1 else 0) + (if x = b ∧ L a < L b then 1 else 0)) +
          (if (x = a ∧ L a < L b ∧ L' b < L' a) ∨
              (x = b ∧ L b < L a ∧ L' a < L' b) ∨
              (x ≠ a ∧ x ≠ b ∧ ((L a < L b ∧ L' b < L' a) ∨ (L b < L a ∧ L' a < L' b)))
           then 1 else 0)
        else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [h0, not_lt_of_gt hab, projPair, canon, phi, b2n]
    | succ m ih =>
      intro hm
      have ih' := ih (Nat.le_of_succ_le hm)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hmlt : m < σ.length := hm
      have htake : σ.take (m + 1) = σ.take m ++ [σ.get ⟨m, hmlt⟩] := by
        rw [List.take_succ_eq_append_getElem hmlt]
        rfl
      set idx := (projPair a b (σ.take m)).foldl stepIdx 0
      set x := σ.get ⟨m, hmlt⟩
      have hidx' : (projPair a b (σ.take (m + 1))).foldl stepIdx 0 =
          if x = a then stepIdx idx false else if x = b then stepIdx idx true else idx := by
        rw [htake, projPair_append, List.foldl_append]
        by_cases hxa : x = a
        · simp [projPair, hxa, idx]
        · by_cases hxb : x = b
          · simp [projPair, hxb, ne_of_gt hab, idx]
          · simp [projPair, hxa, hxb, idx]
      have hstep := pair_potential_step a b hab x idx (Ls m) (Ls (m + 1))
      dsimp only at hstep
      rw [hidx']
      simp only [hmlt, dite_true]
      change _ + _ + phi (canon (if x = a then stepIdx idx false
          else if x = b then stepIdx idx true else idx)) (decide (Ls (m + 1) b < Ls (m + 1) a)) ≤ _
      linarith
  have hlen := hmain σ.length le_rfl
  have hsum1 : (∑ t : Fin σ.length,
      let idx := (projPair a b (σ.take t.val)).foldl stepIdx 0
      if σ.get t = a then combCost5 (canon idx) false
      else if σ.get t = b then combCost5 (canon idx) true else 0) =
      ∑ t ∈ Finset.range σ.length,
        let idx := (projPair a b (σ.take t)).foldl stepIdx 0
        if hlt : t < σ.length then
          let x := σ.get ⟨t, hlt⟩
          if x = a then combCost5 (canon idx) false
          else if x = b then combCost5 (canon idx) true else 0
        else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [t.2]
  have hsum2 : (∑ t : Fin σ.length,
      let L := Ls t.val
      let L' := Ls (t.val + 1)
      let x := σ.get t
      ((if x = a ∧ L b < L a then 1 else 0) + (if x = b ∧ L a < L b then 1 else 0)) +
      (if (x = a ∧ L a < L b ∧ L' b < L' a) ∨
          (x = b ∧ L b < L a ∧ L' a < L' b) ∨
          (x ≠ a ∧ x ≠ b ∧ ((L a < L b ∧ L' b < L' a) ∨ (L b < L a ∧ L' a < L' b)))
       then 1 else 0)) =
      ∑ t ∈ Finset.range σ.length,
        if hlt : t < σ.length then
          let L := Ls t
          let L' := Ls (t + 1)
          let x := σ.get ⟨t, hlt⟩
          ((if x = a ∧ L b < L a then 1 else 0) + (if x = b ∧ L a < L b then 1 else 0)) +
          (if (x = a ∧ L a < L b ∧ L' b < L' a) ∨
              (x = b ∧ L b < L a ∧ L' a < L' b) ∨
              (x ≠ a ∧ x ≠ b ∧ ((L a < L b ∧ L' b < L' a) ∨ (L b < L a ∧ L' a < L' b)))
           then 1 else 0)
        else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [t.2]
  rw [hsum1, hsum2]
  omega

private def seedOf {n : ℕ} (i : Fin (2 ^ n)) : Fin n → Bool :=
  fun j => Nat.testBit i.val j.val

private lemma seedOf_bijective (n : ℕ) : Function.Bijective (@seedOf n) := by
  have hinj : Function.Injective (@seedOf n) := by
    intro i j hij
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < n
    · exact congrFun hij ⟨k, hk⟩
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by omega) (by omega)))]
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le j.2 (Nat.pow_le_pow_right (by omega) (by omega)))]
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩

private lemma sum_seed_pair {n : ℕ} (a b : Fin n) (hab : a < b) (g : Bool → Bool → ℕ) :
    4 * ∑ i : Fin (2 ^ n), g (seedOf i a) (seedOf i b) =
      2 ^ n * (g false false + g false true + g true false + g true true) := by
  have heq : ∑ i : Fin (2 ^ n), g (seedOf i a) (seedOf i b) =
      ∑ f : Fin n → Bool, g (f a) (f b) := by
    exact Fintype.sum_bijective (@seedOf n) (seedOf_bijective n) _ _ (fun _ => rfl)
  rw [heq]
  let S := {x : Fin n // x ≠ a ∧ x ≠ b}
  let e : (Fin n → Bool) ≃ (Bool × Bool) × (S → Bool) :=
    { toFun := fun f => ((f a, f b), fun x => f x.1)
      invFun := fun p x =>
        if h1 : x = a then p.1.1 else if h2 : x = b then p.1.2 else p.2 ⟨x, ⟨h1, h2⟩⟩
      left_inv := fun f => by
        funext x
        by_cases h1 : x = a
        · subst h1; simp
        · by_cases h2 : x = b
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨⟨u, v⟩, r⟩ => by
        apply Prod.ext
        · apply Prod.ext
          · simp
          · simp [ne_of_gt hab]
        · funext x
          simp [x.2.1, x.2.2] }
  have hsum : ∑ f : Fin n → Bool, g (f a) (f b) =
      ∑ p : (Bool × Bool) × (S → Bool), g p.1.1 p.1.2 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum, Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard : Fintype.card (S → Bool) * 4 = 2 ^ n := by
    have hS : Fintype.card S + 2 = n := by
      have h1 : Fintype.card {x : Fin n // x ≠ a ∧ x ≠ b} =
          (Finset.univ.filter (fun x : Fin n => x ≠ a ∧ x ≠ b)).card :=
        Fintype.card_subtype _
      have h2 : Finset.univ.filter (fun x : Fin n => x ≠ a ∧ x ≠ b) =
          (Finset.univ.erase a).erase b := by
        ext x; simp [and_comm]
      rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ne_of_gt hab, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hn : 2 ≤ n := by omega
      omega
    rw [Fintype.card_fun, Fintype.card_bool]
    calc 2 ^ Fintype.card S * 4 = 2 ^ Fintype.card S * 2 ^ 2 := by norm_num
      _ = 2 ^ (Fintype.card S + 2) := (pow_add 2 _ _).symm
      _ = 2 ^ n := by rw [hS]
  have hbool : (∑ x : Bool × Bool, g x.1 x.2) =
      g false false + g false true + g true false + g true true := by
    rw [Fintype.sum_prod_type]
    simp
    ring
  rw [hbool]
  calc 4 * (Fintype.card (S → Bool) *
          (g false false + g false true + g true false + g true true))
      = (Fintype.card (S → Bool) * 4) *
          (g false false + g false true + g true false + g true true) := by ring
    _ = 2 ^ n * (g false false + g false true + g true false + g true true) := by rw [hcard]

private noncomputable def intervalOf (n : ℕ) (i : Fin (2 ^ n)) : Set ℝ :=
  Set.Ico ((4 : ℝ) * (i.val : ℝ) / (5 * (2 ^ n : ℝ)))
          ((4 : ℝ) * ((i.val : ℝ) + 1) / (5 * (2 ^ n : ℝ)))

private lemma intervalOf_disjoint (n : ℕ) (i j : Fin (2 ^ n)) (hij : i ≠ j) :
    Disjoint (intervalOf n i) (intervalOf n j) := by
  rw [Set.disjoint_left]
  intro ω hi hj
  simp only [intervalOf, Set.mem_Ico] at hi hj
  have hpos : (0 : ℝ) < 5 * (2 ^ n : ℝ) := by positivity
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
    have h2 : (4 : ℝ) * ((i.val : ℝ) + 1) / (5 * (2 ^ n : ℝ)) ≤
        (4 : ℝ) * (j.val : ℝ) / (5 * (2 ^ n : ℝ)) := by
      gcongr
    linarith
  · have h1 : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
    have h2 : (4 : ℝ) * ((j.val : ℝ) + 1) / (5 * (2 ^ n : ℝ)) ≤
        (4 : ℝ) * (i.val : ℝ) / (5 * (2 ^ n : ℝ)) := by
      gcongr
    linarith

private lemma iUnion_intervalOf (n : ℕ) :
    (⋃ i : Fin (2 ^ n), intervalOf n i) = Set.Ico (0 : ℝ) (4 / 5) := by
  ext ω
  simp only [Set.mem_iUnion, intervalOf, Set.mem_Ico]
  have hpos : (0 : ℝ) < 5 * (2 ^ n : ℝ) := by positivity
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  constructor
  · rintro ⟨i, hlo, hhi⟩
    refine ⟨le_trans (by positivity) hlo, lt_of_lt_of_le hhi ?_⟩
    have hi : (i.val : ℝ) + 1 ≤ (2 ^ n : ℝ) := by exact_mod_cast i.2
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 5)]
    linarith
  · rintro ⟨hlo, hhi⟩
    let k : ℕ := Nat.floor (ω * (5 * (2 ^ n : ℝ)) / 4)
    have hnonneg : 0 ≤ ω * (5 * (2 ^ n : ℝ)) / 4 := by positivity
    have hlt : ω * (5 * (2 ^ n : ℝ)) / 4 < (2 ^ n : ℝ) := by
      have : ω * 5 < 4 := by linarith
      nlinarith
    have hklt : k < 2 ^ n := by
      have hle : (k : ℝ) ≤ ω * (5 * (2 ^ n : ℝ)) / 4 := Nat.floor_le hnonneg
      exact_mod_cast (lt_of_le_of_lt hle hlt)
    refine ⟨⟨k, hklt⟩, ?_, ?_⟩
    · have hle : (k : ℝ) ≤ ω * (5 * (2 ^ n : ℝ)) / 4 := Nat.floor_le hnonneg
      rw [div_le_iff₀ hpos]
      linarith
    · have hgt : ω * (5 * (2 ^ n : ℝ)) / 4 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [lt_div_iff₀ hpos]
      linarith

private noncomputable def combAlg (n : ℕ) : Algorithm n := fun ω h => by
  classical
  exact if hh : ∃ i : Fin (2 ^ n), ω ∈ intervalOf n i then
    (bitRun (seedOf (Classical.choose hh)) h).1
  else (tsRun h).1

private lemma combAlg_eq_bit {n : ℕ} (i : Fin (2 ^ n)) (ω : ℝ) (hω : ω ∈ intervalOf n i)
    (h : List (Fin n)) : combAlg n ω h = (bitRun (seedOf i) h).1 := by
  have hex : ∃ j : Fin (2 ^ n), ω ∈ intervalOf n j := ⟨i, hω⟩
  simp only [combAlg]
  have hch := Classical.choose_spec hex
  have heq : Classical.choose hex = i := by
    by_contra hne
    exact Set.disjoint_left.mp (intervalOf_disjoint n _ _ hne) hch hω
  simp [hex, heq]

private lemma combAlg_eq_ts {n : ℕ} (ω : ℝ) (hω : ω ∉ Set.Ico (0 : ℝ) (4 / 5))
    (h : List (Fin n)) : combAlg n ω h = (tsRun h).1 := by
  have hnex : ¬ ∃ j : Fin (2 ^ n), ω ∈ intervalOf n j := by
    rw [← iUnion_intervalOf n] at hω
    simpa [Set.mem_iUnion] using hω
  simp [combAlg, hnex]

private lemma combAlg_measurable (n : ℕ) : (combAlg n).Measurable := by
  intro h π
  let S : Set ℝ := (⋃ i ∈ Finset.univ.filter (fun i : Fin (2 ^ n) =>
      (bitRun (seedOf i) h).1 = π), intervalOf n i) ∪
    (if (tsRun h).1 = π then (Set.Ico (0 : ℝ) (4 / 5))ᶜ else ∅)
  have heq : {ω : ℝ | combAlg n ω h = π} = S := by
    ext ω
    simp only [Set.mem_ofPred_eq, S, Set.mem_union, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    by_cases hmem : ω ∈ Set.Ico (0 : ℝ) (4 / 5)
    · rw [← iUnion_intervalOf n, Set.mem_iUnion] at hmem
      rcases hmem with ⟨i, hi⟩
      rw [combAlg_eq_bit i ω hi h]
      have hnotc : ω ∉ (if (tsRun h).1 = π then (Set.Ico (0 : ℝ) (4 / 5))ᶜ else ∅) := by
        split_ifs
        · simp only [Set.mem_compl_iff, not_not, ← iUnion_intervalOf n, Set.mem_iUnion]
          exact ⟨i, hi⟩
        · exact Set.notMem_empty _
      simp only [hnotc, or_false]
      constructor
      · intro hp; exact ⟨i, hp, hi⟩
      · rintro ⟨j, hp, hj⟩
        have hij : j = i := by
          by_contra hne
          exact Set.disjoint_left.mp (intervalOf_disjoint n _ _ hne) hj hi
        rwa [← hij]
    · rw [combAlg_eq_ts ω hmem h]
      have hnotu : ¬ ∃ i, (bitRun (seedOf i) h).1 = π ∧ ω ∈ intervalOf n i := by
        rintro ⟨i, _, hi⟩
        exact hmem (by rw [← iUnion_intervalOf n]; exact Set.mem_iUnion.2 ⟨i, hi⟩)
      simp only [hnotu, false_or]
      split_ifs with hts
      · exact ⟨fun _ => hmem, fun _ => hts⟩
      · exact ⟨fun h => absurd h hts, False.elim⟩
  rw [heq]
  refine MeasurableSet.union ?_ ?_
  · refine Finset.measurableSet_biUnion _ (fun i _ => measurableSet_Ico)
  · split_ifs
    · exact measurableSet_Ico.compl
    · exact MeasurableSet.empty

private def bitLists {n : ℕ} (b₀ : Fin n → Bool) (σ : List (Fin n)) : ℕ → Equiv.Perm (Fin n)
  | 0 => Equiv.refl _
  | t + 1 => (bitRun b₀ (σ.take (t + 1))).1

private def tsLists {n : ℕ} (σ : List (Fin n)) : ℕ → Equiv.Perm (Fin n)
  | 0 => Equiv.refl _
  | t + 1 => (tsRun (σ.take (t + 1))).1

private lemma combAlg_lists_bit {n : ℕ} (i : Fin (2 ^ n)) (ω : ℝ) (hω : ω ∈ intervalOf n i)
    (σ : List (Fin n)) : (combAlg n).lists ω σ = bitLists (seedOf i) σ := by
  funext t
  cases t with
  | zero => rfl
  | succ t => exact combAlg_eq_bit i ω hω (σ.take (t + 1))

private lemma combAlg_lists_ts {n : ℕ} (ω : ℝ) (hω : ω ∉ Set.Ico (0 : ℝ) (4 / 5))
    (σ : List (Fin n)) : (combAlg n).lists ω σ = tsLists σ := by
  funext t
  cases t with
  | zero => rfl
  | succ t => exact combAlg_eq_ts ω hω (σ.take (t + 1))

private lemma bitLists_cost {n : ℕ} (b₀ : Fin n → Bool) (σ : List (Fin n)) :
    scheduleCost σ (bitLists b₀ σ) =
      σ.length + ∑ t : Fin σ.length, ((bitRun b₀ (σ.take t.val)).1 (σ.get t)).val := by
  rw [scheduleCost]
  have h1 : ∀ t : Fin σ.length,
      stepCost (bitLists b₀ σ t.val) (σ.get t) (bitLists b₀ σ (t.val + 1)) =
        ((bitRun b₀ (σ.take t.val)).1 (σ.get t)).val + 1 := by
    intro t
    have hL : bitLists b₀ σ t.val = (bitRun b₀ (σ.take t.val)).1 := by
      cases ht : t.val with
      | zero => simp [bitLists, bitRun]
      | succ k => simp [bitLists]
    have hL' : bitLists b₀ σ (t.val + 1) = (bitRun b₀ (σ.take t.val ++ [σ.get t])).1 := by
      simp only [bitLists]
      congr 2
      rw [List.take_succ_eq_append_getElem t.2]
      rfl
    rw [hL, hL']
    exact stepCost_of_freeMove _ _ _ (bitRun_freeMove b₀ (σ.take t.val) (σ.get t))
  simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  omega

private lemma tsLists_cost {n : ℕ} (σ : List (Fin n)) :
    scheduleCost σ (tsLists σ) =
      σ.length + ∑ t : Fin σ.length, ((tsRun (σ.take t.val)).1 (σ.get t)).val := by
  rw [scheduleCost]
  have h1 : ∀ t : Fin σ.length,
      stepCost (tsLists σ t.val) (σ.get t) (tsLists σ (t.val + 1)) =
        ((tsRun (σ.take t.val)).1 (σ.get t)).val + 1 := by
    intro t
    have hL : tsLists σ t.val = (tsRun (σ.take t.val)).1 := by
      cases ht : t.val with
      | zero => simp [tsLists, tsRun]
      | succ k => simp [tsLists]
    have hL' : tsLists σ (t.val + 1) = (tsRun (σ.take t.val ++ [σ.get t])).1 := by
      simp only [tsLists]
      congr 2
      rw [List.take_succ_eq_append_getElem t.2]
      rfl
    rw [hL, hL']
    exact stepCost_of_freeMove _ _ _ (tsRun_freeMove (σ.take t.val) (σ.get t))
  simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  omega

private lemma expectedCost_combAlg {n : ℕ} (σ : List (Fin n)) :
    expectedCost (combAlg n) σ =
      ENNReal.ofReal (
        ((4 : ℝ) / (5 * (2 ^ n : ℝ))) *
          (∑ i : Fin (2 ^ n), (scheduleCost σ (bitLists (seedOf i) σ) : ℝ)) +
        ((1 : ℝ) / 5) * (scheduleCost σ (tsLists σ) : ℝ)) := by
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) (4 / 5) ∪ Set.Icc (4 / 5) 1 := by
    ext x
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
    constructor
    · rintro ⟨h0, h1⟩
      by_cases hx : x < 4 / 5
      · exact Or.inl ⟨h0, hx⟩
      · exact Or.inr ⟨not_lt.mp hx, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith
  have hdisj : Disjoint (Set.Ico (0 : ℝ) (4 / 5)) (Set.Icc (4 / 5) 1) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_Ico, Set.mem_Icc] at h1 h2
    linarith
  rw [expectedCost, hunion, lintegral_union measurableSet_Icc hdisj]
  have hts_int : ∫⁻ ω in Set.Icc (4 / 5 : ℝ) 1,
      (scheduleCost σ ((combAlg n).lists ω σ) : ENNReal) =
      ENNReal.ofReal (((1 : ℝ) / 5) * (scheduleCost σ (tsLists σ) : ℝ)) := by
    have hcongr : Set.EqOn
        (fun ω => (scheduleCost σ ((combAlg n).lists ω σ) : ENNReal))
        (fun _ => (scheduleCost σ (tsLists σ) : ENNReal))
        (Set.Icc (4 / 5 : ℝ) 1) := by
      intro ω hω
      dsimp only
      have hnot : ω ∉ Set.Ico (0 : ℝ) (4 / 5) := fun h => by
        simp only [Set.mem_Icc, Set.mem_Ico] at hω h; linarith
      rw [combAlg_lists_ts ω hnot σ]
    rw [setLIntegral_congr_fun measurableSet_Icc hcongr, setLIntegral_const, Real.volume_Icc]
    have h15 : (1 : ℝ) - 4 / 5 = 1 / 5 := by norm_num
    rw [h15, ← ENNReal.ofReal_natCast, mul_comm,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 5)]
  have hbit_int : ∫⁻ ω in Set.Ico (0 : ℝ) (4 / 5),
      (scheduleCost σ ((combAlg n).lists ω σ) : ENNReal) =
      ENNReal.ofReal (((4 : ℝ) / (5 * (2 ^ n : ℝ))) *
        ∑ i : Fin (2 ^ n), (scheduleCost σ (bitLists (seedOf i) σ) : ℝ)) := by
    rw [← iUnion_intervalOf n]
    have hu : (⋃ i : Fin (2 ^ n), intervalOf n i) =
        ⋃ i ∈ (Finset.univ : Finset (Fin (2 ^ n))), intervalOf n i := by simp
    rw [hu, lintegral_biUnion_finset (fun i _ j _ hij => intervalOf_disjoint n i j hij)
        (fun i _ => measurableSet_Ico)]
    have hterm : ∀ i : Fin (2 ^ n),
        ∫⁻ ω in intervalOf n i, (scheduleCost σ ((combAlg n).lists ω σ) : ENNReal) =
        ENNReal.ofReal (((4 : ℝ) / (5 * (2 ^ n : ℝ))) *
          (scheduleCost σ (bitLists (seedOf i) σ) : ℝ)) := by
      intro i
      have hcongr : Set.EqOn
          (fun ω => (scheduleCost σ ((combAlg n).lists ω σ) : ENNReal))
          (fun _ => (scheduleCost σ (bitLists (seedOf i) σ) : ENNReal))
          (intervalOf n i) := by
        intro ω hω
        dsimp only
        rw [combAlg_lists_bit i ω hω σ]
      have hm : MeasurableSet (intervalOf n i) := measurableSet_Ico
      rw [setLIntegral_congr_fun hm hcongr, setLIntegral_const]
      simp only [intervalOf, Real.volume_Ico]
      have hlen : (4 : ℝ) * ((i.val : ℝ) + 1) / (5 * (2 ^ n : ℝ)) -
          (4 : ℝ) * (i.val : ℝ) / (5 * (2 ^ n : ℝ)) = 4 / (5 * (2 ^ n : ℝ)) := by
        ring
      rw [hlen, ← ENNReal.ofReal_natCast, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
    simp only [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by positivity) (Nat.cast_nonneg _)),
      Finset.mul_sum]
  rw [hbit_int, hts_int, ← ENNReal.ofReal_add
    (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)))
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))]

private lemma main_comb_ineq {n : ℕ} (σ : List (Fin n)) (Ls : ℕ → Equiv.Perm (Fin n))
    (h0 : Ls 0 = Equiv.refl _) :
    4 * (∑ i : Fin (2 ^ n), scheduleCost σ (bitLists (seedOf i) σ)) +
      2 ^ n * scheduleCost σ (tsLists σ) ≤
      2 ^ n * (8 * scheduleCost σ Ls) := by
  have hbit_sum : 4 * (∑ i : Fin (2 ^ n), scheduleCost σ (bitLists (seedOf i) σ)) =
      2 ^ n * (4 * σ.length) +
      2 ^ n * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        ∑ t : Fin σ.length,
          let idx := (projPair p.1 p.2 (σ.take t.val)).foldl stepIdx 0
          if σ.get t = p.1 then bitCost4 (canon idx).1 false
          else if σ.get t = p.2 then bitCost4 (canon idx).1 true else 0 := by
    simp only [bitLists_cost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_add]
    congr 1
    · ring
    · simp only [access_eq_pairs]
      rw [Finset.sum_comm]
      have hswap : ∑ t : Fin σ.length, ∑ i : Fin (2 ^ n),
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            ((if σ.get t = p.1 ∧ (bitRun (seedOf i) (σ.take t.val)).1 p.2 <
                (bitRun (seedOf i) (σ.take t.val)).1 p.1 then 1 else 0) +
             (if σ.get t = p.2 ∧ (bitRun (seedOf i) (σ.take t.val)).1 p.1 <
                (bitRun (seedOf i) (σ.take t.val)).1 p.2 then 1 else 0)) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            ∑ t : Fin σ.length, ∑ i : Fin (2 ^ n),
              ((if σ.get t = p.1 ∧ (bitRun (seedOf i) (σ.take t.val)).1 p.2 <
                  (bitRun (seedOf i) (σ.take t.val)).1 p.1 then 1 else 0) +
               (if σ.get t = p.2 ∧ (bitRun (seedOf i) (σ.take t.val)).1 p.1 <
                  (bitRun (seedOf i) (σ.take t.val)).1 p.2 then 1 else 0)) := by
        trans (∑ t : Fin σ.length,
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            ∑ i : Fin (2 ^ n),
              ((if σ.get t = p.1 ∧ (bitRun (seedOf i) (σ.take t.val)).1 p.2 <
                  (bitRun (seedOf i) (σ.take t.val)).1 p.1 then 1 else 0) +
               (if σ.get t = p.2 ∧ (bitRun (seedOf i) (σ.take t.val)).1 p.1 <
                  (bitRun (seedOf i) (σ.take t.val)).1 p.2 then 1 else 0)))
        · exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [hswap, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      set h := σ.take t.val
      set idx := (projPair p.1 p.2 h).foldl stepIdx 0
      have hcanon : (canon idx).1 = (projPair p.1 p.2 h).foldl bit2Step bit2Init := by
        have hc := canon_fold_stepIdx (projPair p.1 p.2 h) 0
        rw [foldl_comb2Step] at hc
        exact congrArg Prod.fst hc
      have hpair : ∀ i : Fin (2 ^ n),
          ((if σ.get t = p.1 ∧ (bitRun (seedOf i) h).1 p.2 < (bitRun (seedOf i) h).1 p.1
            then 1 else 0) +
           (if σ.get t = p.2 ∧ (bitRun (seedOf i) h).1 p.1 < (bitRun (seedOf i) h).1 p.2
            then 1 else 0)) =
          (if σ.get t = p.1 then b2n (bit2Get (canon idx).1 (seedOf i p.1) (seedOf i p.2))
           else if σ.get t = p.2 then b2n (!(bit2Get (canon idx).1 (seedOf i p.1) (seedOf i p.2)))
           else 0) := by
        intro i
        have hp' := (bitRun_pairwise (seedOf i) h p.1 p.2 hplt).1
        rw [← hcanon] at hp'
        have hne : (bitRun (seedOf i) h).1 p.1 ≠ (bitRun (seedOf i) h).1 p.2 :=
          fun h' => ne_of_lt hplt ((bitRun (seedOf i) h).1.injective h')
        by_cases h1 : σ.get t = p.1
        · simp only [h1, ne_of_lt hplt, ← hp', b2n, ite_true, ite_false, true_and, false_and,
            add_zero]
          by_cases hlt : (bitRun (seedOf i) h).1 p.2 < (bitRun (seedOf i) h).1 p.1 <;> simp [hlt]
        · by_cases h2 : σ.get t = p.2
          · simp only [h2, ne_of_gt hplt, ← hp', b2n, ite_false, ite_true, false_and, true_and,
              zero_add]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · simp [hlt, not_lt_of_gt hlt]
            · simp [hgt, not_lt_of_gt hgt]
          · simp only [h1, h2, ite_false, false_and, add_zero]
      simp only [hpair]
      rw [sum_seed_pair p.1 p.2 hplt (fun u v =>
        if σ.get t = p.1 then b2n (bit2Get (canon idx).1 u v)
        else if σ.get t = p.2 then b2n (!(bit2Get (canon idx).1 u v)) else 0)]
      congr 1
      by_cases h1 : σ.get t = p.1
      · simp only [h1, ite_true, bitCost4, bit2Get, Bool.not_false]
      · by_cases h2 : σ.get t = p.2
        · simp only [h2, ne_of_gt hplt, ite_false, ite_true, bitCost4, bit2Get, Bool.not_true,
            Bool.false_eq_true]
        · simp only [h1, h2, ite_false, add_zero]
  have hts_sum : scheduleCost σ (tsLists σ) =
      σ.length + ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        ∑ t : Fin σ.length,
          let idx := (projPair p.1 p.2 (σ.take t.val)).foldl stepIdx 0
          if σ.get t = p.1 then tsCost1 (canon idx).2 false
          else if σ.get t = p.2 then tsCost1 (canon idx).2 true else 0 := by
    rw [tsLists_cost]
    congr 1
    simp only [access_eq_pairs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    refine Finset.sum_congr rfl fun t _ => ?_
    set h := σ.take t.val
    set idx := (projPair p.1 p.2 h).foldl stepIdx 0
    have hcanon : (canon idx).2 = (projPair p.1 p.2 h).foldl ts2Step ts2Init := by
      have hc := canon_fold_stepIdx (projPair p.1 p.2 h) 0
      rw [foldl_comb2Step] at hc
      exact congrArg Prod.snd hc
    have hpw1 := tsRun_pairwise h p.2 p.1
    have hpw2 := tsRun_pairwise h p.1 p.2
    simp only [tsPairLt, not_lt_of_gt hplt, hplt, ite_false, ite_true, ← hcanon] at hpw1 hpw2
    by_cases h1 : σ.get t = p.1
    · simp only [h1, ne_of_lt hplt, ite_true, ite_false, true_and, false_and, add_zero, tsCost1,
        Bool.not_false, b2n, hpw1]
    · by_cases h2 : σ.get t = p.2
      · simp only [h2, ne_of_gt hplt, ite_false, ite_true, false_and, true_and, zero_add, tsCost1,
          Bool.not_true, Bool.false_eq_true, b2n, hpw2]
      · simp only [h1, h2, ite_false, false_and, add_zero]
  rw [hbit_sum, hts_sum, mul_add]
  have hcomb_eq :
      2 ^ n * (4 * σ.length) +
      2 ^ n * (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        ∑ t : Fin σ.length,
          let idx := (projPair p.1 p.2 (σ.take t.val)).foldl stepIdx 0
          if σ.get t = p.1 then bitCost4 (canon idx).1 false
          else if σ.get t = p.2 then bitCost4 (canon idx).1 true else 0) +
      (2 ^ n * σ.length +
      2 ^ n * (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        ∑ t : Fin σ.length,
          let idx := (projPair p.1 p.2 (σ.take t.val)).foldl stepIdx 0
          if σ.get t = p.1 then tsCost1 (canon idx).2 false
          else if σ.get t = p.2 then tsCost1 (canon idx).2 true else 0)) =
      2 ^ n * (5 * σ.length +
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          ∑ t : Fin σ.length,
            let idx := (projPair p.1 p.2 (σ.take t.val)).foldl stepIdx 0
            if σ.get t = p.1 then combCost5 (canon idx) false
            else if σ.get t = p.2 then combCost5 (canon idx) true else 0) := by
    have hadd : ∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        (∑ t : Fin σ.length,
          let idx := (projPair p.1 p.2 (σ.take t.val)).foldl stepIdx 0
          if σ.get t = p.1 then bitCost4 (canon idx).1 false
          else if σ.get t = p.2 then bitCost4 (canon idx).1 true else 0) +
        (∑ t : Fin σ.length,
          let idx := (projPair p.1 p.2 (σ.take t.val)).foldl stepIdx 0
          if σ.get t = p.1 then tsCost1 (canon idx).2 false
          else if σ.get t = p.2 then tsCost1 (canon idx).2 true else 0) =
        ∑ t : Fin σ.length,
          let idx := (projPair p.1 p.2 (σ.take t.val)).foldl stepIdx 0
          if σ.get t = p.1 then combCost5 (canon idx) false
          else if σ.get t = p.2 then combCost5 (canon idx) true else 0 := by
      intro p hp
      have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only
      by_cases h1 : σ.get t = p.1
      · simp only [h1, ite_true, combCost5]
      · by_cases h2 : σ.get t = p.2
        · simp only [h2, ne_of_gt hplt, ite_false, ite_true, combCost5]
        · simp only [h1, h2, ite_false, add_zero]
    have htot := Finset.sum_congr rfl hadd
    rw [Finset.sum_add_distrib] at htot
    calc 2 ^ n * (4 * σ.length) +
          2 ^ n * (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            ∑ t : Fin σ.length,
              let idx := (projPair p.1 p.2 (σ.take t.val)).foldl stepIdx 0
              if σ.get t = p.1 then bitCost4 (canon idx).1 false
              else if σ.get t = p.2 then bitCost4 (canon idx).1 true else 0) +
          (2 ^ n * σ.length +
          2 ^ n * (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            ∑ t : Fin σ.length,
              let idx := (projPair p.1 p.2 (σ.take t.val)).foldl stepIdx 0
              if σ.get t = p.1 then tsCost1 (canon idx).2 false
              else if σ.get t = p.2 then tsCost1 (canon idx).2 true else 0))
        = 2 ^ n * (5 * σ.length +
            ((∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
              ∑ t : Fin σ.length,
                let idx := (projPair p.1 p.2 (σ.take t.val)).foldl stepIdx 0
                if σ.get t = p.1 then bitCost4 (canon idx).1 false
                else if σ.get t = p.2 then bitCost4 (canon idx).1 true else 0) +
             (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
              ∑ t : Fin σ.length,
                let idx := (projPair p.1 p.2 (σ.take t.val)).foldl stepIdx 0
                if σ.get t = p.1 then tsCost1 (canon idx).2 false
                else if σ.get t = p.2 then tsCost1 (canon idx).2 true else 0))) := by ring
      _ = _ := by rw [htot]
  rw [hcomb_eq]
  apply Nat.mul_le_mul_left
  have hpairs : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      ∑ t : Fin σ.length,
        let idx := (projPair p.1 p.2 (σ.take t.val)).foldl stepIdx 0
        if σ.get t = p.1 then combCost5 (canon idx) false
        else if σ.get t = p.2 then combCost5 (canon idx) true else 0) ≤
      8 * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        ∑ t : Fin σ.length,
          let L := Ls t.val
          let L' := Ls (t.val + 1)
          let x := σ.get t
          ((if x = p.1 ∧ L p.2 < L p.1 then 1 else 0) +
           (if x = p.2 ∧ L p.1 < L p.2 then 1 else 0)) +
          (if (x = p.1 ∧ L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
              (x = p.2 ∧ L p.2 < L p.1 ∧ L' p.1 < L' p.2) ∨
              (x ≠ p.1 ∧ x ≠ p.2 ∧ ((L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
                (L p.2 < L p.1 ∧ L' p.1 < L' p.2)))
           then 1 else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp =>
      pair_schedule_bound p.1 p.2 (Finset.mem_filter.mp hp).2 σ Ls h0
  have hoff : σ.length +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        ∑ t : Fin σ.length,
          let L := Ls t.val
          let L' := Ls (t.val + 1)
          let x := σ.get t
          ((if x = p.1 ∧ L p.2 < L p.1 then 1 else 0) +
           (if x = p.2 ∧ L p.1 < L p.2 then 1 else 0)) +
          (if (x = p.1 ∧ L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
              (x = p.2 ∧ L p.2 < L p.1 ∧ L' p.1 < L' p.2) ∨
              (x ≠ p.1 ∧ x ≠ p.2 ∧ ((L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
                (L p.2 < L p.1 ∧ L' p.1 < L' p.2)))
           then 1 else 0)) ≤ scheduleCost σ Ls := by
    rw [scheduleCost, Finset.sum_comm]
    have hsplit : σ.length +
        (∑ t : Fin σ.length, ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          (let L := Ls t.val
           let L' := Ls (t.val + 1)
           let x := σ.get t
           ((if x = p.1 ∧ L p.2 < L p.1 then 1 else 0) +
            (if x = p.2 ∧ L p.1 < L p.2 then 1 else 0)) +
           (if (x = p.1 ∧ L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
               (x = p.2 ∧ L p.2 < L p.1 ∧ L' p.1 < L' p.2) ∨
               (x ≠ p.1 ∧ x ≠ p.2 ∧ ((L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
                 (L p.2 < L p.1 ∧ L' p.1 < L' p.2)))
            then 1 else 0))) =
        ∑ t : Fin σ.length, (1 +
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            (let L := Ls t.val
             let L' := Ls (t.val + 1)
             let x := σ.get t
             ((if x = p.1 ∧ L p.2 < L p.1 then 1 else 0) +
              (if x = p.2 ∧ L p.1 < L p.2 then 1 else 0)) +
             (if (x = p.1 ∧ L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
                 (x = p.2 ∧ L p.2 < L p.1 ∧ L' p.1 < L' p.2) ∨
                 (x ≠ p.1 ∧ x ≠ p.2 ∧ ((L p.1 < L p.2 ∧ L' p.2 < L' p.1) ∨
                   (L p.2 < L p.1 ∧ L' p.1 < L' p.2)))
              then 1 else 0))) := by
      symm
      rw [Finset.sum_add_distrib]
      simp
    rw [hsplit]
    exact Finset.sum_le_sum fun t _ => stepCost_ge_pairs (Ls t.val) (Ls (t.val + 1)) (σ.get t)
  omega

end CombListUpdate

theorem BR.solution : Boundless.Problems.Zip.ListUpdateRandomized.Upper := by
  intro n
  refine ⟨CombListUpdate.combAlg n, CombListUpdate.combAlg_measurable n, 0, ?_⟩
  intro σ Ls h0
  rw [CombListUpdate.expectedCost_combAlg σ]
  apply ENNReal.ofReal_le_ofReal
  have hnat := CombListUpdate.main_comb_ineq σ Ls h0
  have hreal : (4 : ℝ) * (∑ i : Fin (2 ^ n),
        (scheduleCost σ (CombListUpdate.bitLists (CombListUpdate.seedOf i) σ) : ℝ)) +
      (2 ^ n : ℝ) * (scheduleCost σ (CombListUpdate.tsLists σ) : ℝ) ≤
      (2 ^ n : ℝ) * (8 * (scheduleCost σ Ls : ℝ)) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < 5 * (2 ^ n : ℝ) := by positivity
  have hdiv : ((4 : ℝ) * (∑ i : Fin (2 ^ n),
        (scheduleCost σ (CombListUpdate.bitLists (CombListUpdate.seedOf i) σ) : ℝ)) +
      (2 ^ n : ℝ) * (scheduleCost σ (CombListUpdate.tsLists σ) : ℝ)) / (5 * (2 ^ n : ℝ)) ≤
      (2 ^ n : ℝ) * (8 * (scheduleCost σ Ls : ℝ)) / (5 * (2 ^ n : ℝ)) := by
    gcongr
  have hlhs : ((4 : ℝ) / (5 * (2 ^ n : ℝ))) *
      (∑ i : Fin (2 ^ n),
        (scheduleCost σ (CombListUpdate.bitLists (CombListUpdate.seedOf i) σ) : ℝ)) +
      (1 : ℝ) / 5 * (scheduleCost σ (CombListUpdate.tsLists σ) : ℝ) =
      ((4 : ℝ) * (∑ i : Fin (2 ^ n),
        (scheduleCost σ (CombListUpdate.bitLists (CombListUpdate.seedOf i) σ) : ℝ)) +
      (2 ^ n : ℝ) * (scheduleCost σ (CombListUpdate.tsLists σ) : ℝ)) / (5 * (2 ^ n : ℝ)) := by
    have h2ne : (2 ^ n : ℝ) ≠ 0 := by positivity
    field_simp [h2ne]
  have hrhs : (2 ^ n : ℝ) * (8 * (scheduleCost σ Ls : ℝ)) / (5 * (2 ^ n : ℝ)) =
      (8 / 5 : ℝ) * (scheduleCost σ Ls : ℝ) + 0 := by
    have h2ne : (2 ^ n : ℝ) ≠ 0 := by positivity
    field_simp [h2ne]
    ring
  linarith
