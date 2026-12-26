import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.GridWalk
namespace Slice
def a : ℕ := 55358246671311987207
def b : ℕ := 10380939536443212289
end Slice
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid
namespace Transfer
abbrev Edge := Index × Index
abbrev E := List Edge
def bit (i j : Index) : ℕ :=
  if i < j then single i j else if j < i then single j i else 0

def code (p : Index → Index) : E → ℕ
  | [] => 0
  | (i,j)::t => bit (p i) (p j) ||| code p t

def patt : E → Pattern
  | [] => ∅
  | (i,j)::t => (if i = j then ∅ else {{i,j}}) ∪ patt t

theorem little (s : E) : small (patt s) := by
  induction s with
  | nil => exact empty_subset _
  | cons e s ih =>
    obtain ⟨i,j⟩ := e
    rw [patt]
    apply union_subset _ ih
    split
    · exact empty_subset _
    next n =>
      apply singleton_subset_iff.mpr
      simp only [List.mem_toFinset,List.mem_dedup,codes,List.mem_flatMap,List.mem_finRange,
        true_and,List.mem_map,List.mem_filter,decide_eq_true_eq]
      rcases lt_or_gt_of_ne n with h|h
      · exact ⟨j,i,h,rfl⟩
      · exact ⟨i,j,h,pair_comm _ _⟩

def send (p : Equiv.Perm Index) (T : Pattern) :=
  T.map (mapEmbedding p.toEmbedding).toEmbedding

theorem numeric (p : Equiv.Perm Index) (s : E) :
    num (send p (patt s)) = code p s := by
  induction s with
  | nil => simp [send,patt,Grid.empty,code]
  | cons e s ih =>
    obtain ⟨i,j⟩ := e
    rw [patt,send,map_union,← unionNum,code]
    unfold send at ih
    rw [ih]
    apply congrArg (fun x : ℕ => x ||| code p s)
    rcases lt_trichotomy (p i) (p j) with h|h|h
    · have ne : i ≠ j := fun t => h.ne (congrArg p t)
      simp [ne,bit,h,Grid.unit _ _ h]
    · have t := p.injective h
      subst j
      simp [bit,Grid.empty]
    · have ne : i ≠ j := fun t => h.ne.symm (congrArg p t)
      simp [ne,bit,h,h.not_gt]
      rw [pair_comm,Grid.unit _ _ h]

theorem each (s : E) : num (patt s) = code id s := by
  have h := numeric (Equiv.refl Index) s
  have e : send (Equiv.refl Index) (patt s) = patt s := by
    ext t
    simp [send,mem_map]
  rw [e] at h
  exact h

theorem tiny (p : Equiv.Perm Index) (s : E) : small (send p (patt s)) := by
  have eq : send p (patt s) = patt (s.map (fun e => (p e.1,p e.2))) := by
    induction s with
    | nil => simp [patt,send]
    | cons e s ih =>
      obtain ⟨i,j⟩ := e
      unfold send at ih ⊢
      by_cases h : i = j <;> simp [patt,h,ih]
  rw [eq]
  exact little _
end Transfer
