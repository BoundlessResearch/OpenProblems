import Boundless.Problems.ReserveLean.W28CrossOrdinalHk
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Field.Rat
open Reserve.W28.OrdinalHK
namespace OneJump

def pick (m : ℕ) := if m = 2 then 1 else m

theorem jump : StrictlyTwo pick := by
  refine ⟨⟨?_,?_⟩,2,by decide,by decide⟩
  · intro m hm
    unfold pick
    split <;> omega
  · intro m hm
    unfold pick
    split <;> split <;> omega

theorem change (s : List Rat) (i : ℕ) (hi : i < s.length)
    (hne : response pick s i ≠ s[i]) :
    response pick s i ∈ s ∧ (s[i] ∈ s.set i (response pick s i) → response pick s i < s[i]) := by
  let N := neighborhood s i
  let cmp : Rat → Rat → Bool := fun a b => decide (a ≥ b)
  let L := N.mergeSort cmp
  have hp : L.Perm N := List.mergeSort_perm _ _
  have same : N.count s[i] = s.count s[i] := by
    apply List.count_filter
    simp [List.getElem?_eq_getElem hi,distance]
  have ho : s[i] ∈ L := by
    rw [hp.mem_iff,← List.count_pos_iff,same,List.count_pos_iff]
    exact List.getElem_mem hi
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp ho
  have len : L.length = N.length := hp.length_eq
  let r := pick N.length - 1
  have hr : r < L.length := by unfold r pick;split <;> omega
  have er : response pick s i = L[r] := by
    change L[r]?.getD _ = _
    rw [List.getElem?_eq_getElem hr]
    rfl
  have hn : response pick s i ∈ N := hp.mem_iff.mp (er.symm ▸ List.getElem_mem hr)
  refine ⟨(List.mem_filter.mp hn).1,fun h => ?_⟩
  have n2 : N.length ≠ 2 := by
    intro h2
    have hc := List.count_pos_iff.mpr h
    rw [List.count_set hi] at hc
    simp [hne] at hc
    have hmax : N.count s[i] = N.length :=
      le_antisymm List.count_le_length (by omega)
    exact hne (List.count_eq_length.mp hmax _ hn).symm
  have jr : j < r := by
    have diff : j ≠ r := by
      intro he
      exact hne (er.trans (by simpa [he] using ej))
    have hr' : r = N.length - 1 := by simp [r,pick,n2]
    omega
  have hsort : L.Pairwise (fun a b => cmp a b = true) := by
    apply List.pairwise_mergeSort
    · intro a b c h1 h2
      exact decide_eq_true (le_trans (of_decide_eq_true h2) (of_decide_eq_true h1))
    · intro a b
      simpa [cmp] using le_total b a
  have hle : L[r] ≤ L[j] := of_decide_eq_true (List.pairwise_iff_getElem.mp hsort j r hj hr jr)
  rw [← er,ej] at hle
  exact lt_of_le_of_ne hle hne

theorem lower (s : List Rat) (i : ℕ) (hi : i < s.length) (v : Rat) (hv : v < s[i]) :
    (s.set i v).sum < s.sum := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a s ih =>
    cases i with
    | zero =>
      change v < a at hv
      simpa using add_lt_add_left hv s.sum
    | succ i =>
      have h : i < s.length := by simpa using hi
      simpa using add_lt_add_right (ih i h hv) a

def Drops (s t : List Rat) :=
  (∀ x ∈ t, x ∈ s) ∧ ((∀ x ∈ s, x ∈ t) → t.sum < s.sum)

theorem decrease {s t : List Rat} {i : ℕ} (h : step pick s i = some t) : Drops s t := by
  unfold step at h
  split at h
  · rename_i hi
    dsimp only at h
    split at h
    · contradiction
    rename_i hn
    have hne : response pick s i ≠ s[i] := by
      simpa [List.getElem?_eq_getElem hi] using hn
    obtain ⟨hm,hl⟩ := change s i hi hne
    cases h
    constructor
    · intro x hx
      exact (List.mem_or_eq_of_mem_set hx).elim id (fun e => e.symm ▸ hm)
    · intro hall
      exact lower s i hi _ (hl (hall _ (List.getElem_mem hi)))
  · contradiction

theorem run {s t : List Rat} {l : List ℕ} (hn : l ≠ []) (h : execute pick s l = some t) :
    Drops s t := by
  induction l generalizing s with
  | nil => contradiction
  | cons i l ih =>
    rw [execute] at h
    cases e : step pick s i with
    | none => simp [e] at h
    | some u =>
      rw [e,Option.bind_some] at h
      obtain ⟨hu,hd⟩ := decrease e
      by_cases hl : l = []
      · subst l
        rw [execute] at h
        cases h
        exact ⟨hu,hd⟩
      obtain ⟨ht,hf⟩ := ih hl h
      exact ⟨fun x hx => hu x (ht x hx),fun ha =>
        lt_trans (hf (fun x hx => ha x (hu x hx))) (hd (fun x hx => ht x (ha x hx)))⟩
end OneJump

theorem BR.solution : ¬ Reserve.W28.OrdinalHK.StrictlyTwoCycleQuestion := by
  intro all
  obtain ⟨s,l,_,hl,h⟩ := all OneJump.pick OneJump.jump
  have hn : l ≠ [] := by intro e; simp [e] at hl
  exact (lt_irrefl s.sum) ((OneJump.run hn h).2 (fun _ hx => hx))
