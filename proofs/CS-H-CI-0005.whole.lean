import Boundless.Problems.Curated.CS_H_CI_0005
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
open Boundless.Curated.CS_H_CI_0005.Orientation
namespace DirBound
variable {V D A : Type} [Fintype V] [DecidableEq V] [Fintype D] [Nonempty D] [Fintype A]
lemma norm (p y : V → A → ℝ) (h : shocks p y) (n : ℕ) :
    (∑ z : Fin n → V → A, ∏ t, ∏ i, p i (z t i)) = 1 := by
  have k : (∑ z : V → A, ∏ i, p i (z i)) = 1 := by
    rw [← Fintype.prod_sum (κ:=fun _ : V => A) p]
    exact Finset.prod_eq_one fun i _ => (h i).2.1
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => V → A) (fun _ z => ∏ i, p i (z i))]
  simp [k]
omit [DecidableEq V] in
lemma origin {G : V → V → Prop} {B : V → V → ℝ} {X : (V → ℝ) → V → ℝ}
    (a : acyclic G) (b : standard G B X) : X (fun _ => 0) = fun _ => 0 := by
  obtain ⟨r,h⟩ := a
  have k (m : ℕ) (j : V) (e : r j < m) : X (fun _ => 0) j = 0 := by
    induction m generalizing j with
    | zero => omega
    | succ m ih =>
      rw [b.2,zero_add]
      apply Finset.sum_eq_zero
      intro i _
      by_cases z : B i j = 0
      · rw [z,zero_mul]
      · rw [ih i (lt_of_lt_of_le (h i j ((b.1 i j).mpr z)) (Nat.le_of_lt_succ e)),mul_zero]
  exact funext fun j => k _ j (Nat.lt_succ_self _)
end DirBound
open DirBound
theorem BR.solution : Boundless.Curated.CS_H_CI_0005.OpenProblem := by
  intro V D _ _ _ _ G h B X s n
  let c := 1/(Fintype.card D : ℝ)
  have dc : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  constructor
  · refine ⟨fun _ _ => c,?_,?_⟩
    · intro x
      exact ⟨fun _ => by unfold c;positivity, by simp [c,dc.ne']⟩
    · intro d A _ p y hp
      unfold success
      rw [← Finset.sum_mul,DirBound.norm p y hp,one_mul]
  intro g hg ε he
  let o : Fin n → V → ℝ := fun _ _ => 0
  obtain ⟨d,_,hd⟩ := Finset.exists_min_image Finset.univ (g o) Finset.univ_nonempty
  have small : g o d ≤ c := by
    have k := Finset.sum_le_sum (s:=Finset.univ) fun i hi => hd i hi
    rw [(hg o).2,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at k
    exact (le_div_iff₀ dc).mpr (by rwa [mul_comm])
  let N := Fintype.card V * n
  let q := min (1/2) (ε/(N+1:ℝ))
  have qp : 0 < q := by unfold q;positivity
  have qu : q ≤ 1/2 := min_le_left _ _
  let p : V → Bool → ℝ := fun _ i => if i then q else 1-q
  let y : V → Bool → ℝ := fun _ i => if i then 1 else 0
  have hp : shocks p y := by
    intro i
    refine ⟨?_,?_,false,true,?_,?_,?_⟩
    · intro b;unfold p;split <;> linarith
    · simp [p]
    · simp [p];linarith
    · exact qp
    · simp [y]
  refine ⟨p,y,hp,d,?_⟩
  let z : Fin n → V → Bool := fun _ _ => false
  let m (w : Fin n → V → Bool) := ∏ t, ∏ i, p i (w t i)
  let v (w : Fin n → V → Bool) := g (fun t => X d (fun i => y i (w t i))) d
  have eq : v z = g o d := by simp [v,z,y,origin (h.2.1 d) (s d),o]
  have mass : 1-ε ≤ m z := by
    have t := one_add_mul_le_pow (show (-2:ℝ) ≤ -q by linarith) N
    have r := (le_div_iff₀ (show (0:ℝ)<N+1 by positivity)).mp
      (show q ≤ ε/(N+1:ℝ) from min_le_right _ _)
    have a : m z = (1-q)^N := by simp [m,z,p,N,pow_mul]
    rw [a,sub_eq_add_neg 1 q];linarith
  have b (w) : 0 ≤ m w := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun i _ => (hp i).1 _
  have total : ∑ w, m w = 1 := DirBound.norm p y hp n
  have up : m z ≤ 1 := (Finset.single_le_sum (f:=m) (fun i _ => b i) (Finset.mem_univ z)).trans_eq total
  have k (w) : 0 ≤ m w - m w*v w := by
    have u (x) : g x d ≤ 1 := (Finset.single_le_sum (f:=g x) (fun i _ => (hg x).1 i)
      (Finset.mem_univ d)).trans_eq (hg x).2
    exact sub_nonneg.mpr (mul_le_of_le_one_right (b w) (u _))
  have t := Finset.single_le_sum (f:=fun w => m w-m w*v w) (fun i _ => k i) (Finset.mem_univ z)
  rw [Finset.sum_sub_distrib,total,eq] at t
  change (∑ w, m w*v w) ≤ c+ε
  linarith [mul_le_of_le_one_left (hg o |>.1 d) up]
#print axioms BR.solution
