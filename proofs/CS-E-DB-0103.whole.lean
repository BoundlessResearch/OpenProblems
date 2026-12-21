import Boundless.Problems.Curated.AcyclicSpanningPolymatroidBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

open Boundless.Problems.Curated.AcyclicSpanningPolymatroidBound Finset

namespace JoinGap

abbrev V := Fin 5
abbrev Arc := V × V
abbrev SetV := Finset V

def triangle : Finset Arc := {(0,1), (1,2), (2,0)}
def edges : Finset Arc := triangle ∪ {(3,2), (4,0), (3,4)}
def sizeB (_ : Arc) : ℝ := 1
def degB (e : Arc) : ℝ := if e ∈ triangle then 0 else 1

theorem simple : IsOrientedSimple edges := by
  unfold IsOrientedSimple
  decide +kernel

theorem valid : ValidBounds edges sizeB degB := by
  intro e _
  unfold sizeB degB
  split <;> norm_num

theorem upper (h : SetV → ℝ) (f : Feasible edges edges sizeB degB h) :
    h univ + h univ ≤ 3 := by
  obtain ⟨⟨z,_,sub⟩,sz,dg⟩ := f
  have a : h {0,1} - h {0} ≤ 0 := dg (0,1) (by decide)
  have b : h {1,2} - h {1} ≤ 0 := dg (1,2) (by decide)
  have c : h {2,0} - h {2} ≤ 0 := dg (2,0) (by decide)
  have p : h {3,2} ≤ 1 := sz (3,2) (by decide)
  have q : h {4,0} ≤ 1 := sz (4,0) (by decide)
  have r : h {3,4} ≤ 1 := sz (3,4) (by decide)
  have u := sub {3,2} {2,0}
  rw [show ({3,2} : SetV) ∪ {2,0} = {3,2,0} by decide,
      show ({3,2} : SetV) ∩ {2,0} = {2} by decide] at u
  have v := sub {3,2,0} {0,1}
  rw [show ({3,2,0} : SetV) ∪ {0,1} = {3,2,0,1} by decide,
      show ({3,2,0} : SetV) ∩ {0,1} = {0} by decide] at v
  have w := sub {4,0} {0,1}
  rw [show ({4,0} : SetV) ∪ {0,1} = {4,0,1} by decide,
      show ({4,0} : SetV) ∩ {0,1} = {0} by decide] at w
  have x := sub {4,0,1} {1,2}
  rw [show ({4,0,1} : SetV) ∪ {1,2} = {4,0,1,2} by decide,
      show ({4,0,1} : SetV) ∩ {1,2} = {1} by decide] at x
  have y := sub {3,2,0,1} {4,0,1,2}
  rw [show ({3,2,0,1} : SetV) ∪ {4,0,1,2} = univ by decide,
      show ({3,2,0,1} : SetV) ∩ {4,0,1,2} = {0,1,2} by decide] at y
  have t := sub {0,1,2} {3,4}
  rw [show ({0,1,2} : SetV) ∪ {3,4} = univ by decide,
      show ({0,1,2} : SetV) ∩ {3,4} = ∅ by decide, z] at t
  linarith

def bit (i : V) (S : SetV) : ℝ := if i ∈ S then 1 else 0
def score (i j : V) (S : SetV) := bit i S + bit j S

theorem increasing (i : V) {A B : SetV} (h : A ⊆ B) : bit i A ≤ bit i B := by
  unfold bit
  by_cases a : i ∈ A
  · simp [a,h a]
  · simp only [a,ite_false]; split <;> norm_num

theorem modular (i : V) (A B : SetV) :
    bit i (A ∪ B) + bit i (A ∩ B) = bit i A + bit i B := by
  by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [bit,a,b]

theorem poly (i j : V) : IsPolymatroid (score i j) := by
  refine ⟨by simp [score,bit], fun A B h => add_le_add (increasing i h) (increasing j h), ?_⟩
  intro A B
  unfold score
  linarith only [modular i A B, modular j A B]

theorem witness {C : Finset Arc} (sub : C ⊆ edges) (e : Arc) (i j : V)
    (miss : e ∉ C)
    (noPair : ∀ z ∈ edges, ¬(i ∈ ({z.1,z.2} : SetV) ∧ j ∈ ({z.1,z.2} : SetV)))
    (noHead : ∀ z ∈ triangle, z ≠ e → z.2 ≠ i ∧ z.2 ≠ j) :
    ∃ h, Feasible edges C sizeB degB h ∧ h univ = 2 := by
  have sz : ∀ z ∈ edges, score i j {z.1,z.2} ≤ sizeB z := by
    intro z hz
    have u := noPair z hz
    unfold sizeB score bit
    split_ifs <;> first | exact False.elim (u ⟨by assumption,by assumption⟩) | norm_num
  refine ⟨score i j, ⟨poly i j,sz,?_⟩, by norm_num [score,bit]⟩
  intro z hz
  by_cases az : z ∈ triangle
  · obtain ⟨hi,hj⟩ := noHead z az (by intro h; exact miss (h ▸ hz))
    simp [score,bit,degB,az,Ne.symm hi,Ne.symm hj]
  · have ge : 0 ≤ score i j {z.1} := by
      unfold score bit
      split_ifs <;> norm_num
    rw [degB,ite_eq_right az]
    exact (sub_le_self _ ge).trans (sz z (sub hz))

theorem lower {C : Finset Arc} (sub : C ⊆ edges) (ac : IsAcyclic C) :
    ∃ h, Feasible edges C sizeB degB h ∧ h univ = 2 := by
  by_cases p : (0,1) ∈ C
  · by_cases q : (1,2) ∈ C
    · have r : (2,0) ∉ C := by
        intro he
        obtain ⟨rank,hr⟩ := ac
        exact lt_irrefl _ (lt_trans (lt_trans (hr _ p) (hr _ q)) (hr _ he))
      exact witness sub (2,0) 0 3 r (by decide) (by decide)
    · exact witness sub (1,2) 2 4 q (by decide) (by decide)
  · exact witness sub (0,1) 1 3 p (by decide) (by decide)

end JoinGap

open JoinGap

theorem BR.solution : ¬ (Boundless.Problems.Curated.AcyclicSpanningPolymatroidBound.Goal) := by
  intro goal
  obtain ⟨C,sub,ac,cover⟩ := goal 5 edges sizeB degB simple valid
  obtain ⟨h,feas,hval⟩ := lower sub ac
  obtain ⟨g,fg,le⟩ := cover h feas
  linarith only [upper g fg, le, hval]
