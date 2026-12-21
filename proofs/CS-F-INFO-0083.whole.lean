import Boundless.Problems.Curated.FourLineComputationCrossRatioThree
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Classical Finset Boundless.Problems.Curated.FourLineComputationCrossRatioThree
noncomputable section
namespace Boxes

theorem bern (a b m : ℕ) : a^m * (a + m*b) ≤ a * (a+b)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ ≤ a^m * (a + m*b) * (a+b) := by
        rw [pow_succ]
        nlinarith only [Nat.zero_le (a^m*m*b*b)]
      _ ≤ _ := by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ ih

theorem enough (N K m t : ℕ) (h : K < N) (hm : N ≤ m*K) (ht : N < 2^t) :
    N * (N-K)^(m*t) < N^(m*t) := by
  let a := N-K
  have ha : 0 < a := Nat.sub_pos_of_lt h
  have h₁ : 2*a^m ≤ N^m := by
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = a^m * (a+a) := by ring
      _ ≤ a^m * (a+m*K) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ a * N^m := by
        have hh := bern a K m
        rwa [show a+K=N by omega] at hh
  rw [pow_mul,pow_mul]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ht (pow_pos (pow_pos ha _) _))
    (by rw [← mul_pow]; exact Nat.pow_le_pow_left h₁ _)

theorem cover {X : Type} [Fintype X] (S : X → Finset X) (K M : ℕ)
    (h : ∀ x, (S x).card = K)
    (hM : Fintype.card X * (Fintype.card X-K)^M < Fintype.card X ^ M) :
    ∃ c : Fin M → X, ∀ x, ∃ j, c j ∈ S x := by
  let bad (x : X) : Finset (Fin M → X) :=
    univ.image (fun v : Fin M → ↥((S x)ᶜ : Finset X) => fun j => (v j).val)
  have hc (x : X) : (bad x).card ≤ (Fintype.card X-K)^M := by
    apply card_image_le.trans
    simp [Fintype.card_coe,h]
  have ht : #(univ.biUnion bad) < #(univ : Finset (Fin M → X)) := by
    refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum fun i _ => hc i)) ?_
    simpa [Fintype.card_fun] using hM
  obtain ⟨c,_,hn⟩ := exists_mem_notMem_of_card_lt_card ht
  refine ⟨c,fun x => ?_⟩
  by_contra! hx
  apply hn
  refine mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ?_⟩
  exact ⟨fun j => ⟨c j,mem_compl.mpr (hx j)⟩, mem_univ _,rfl⟩

abbrev Vec (L : ℕ) := Fin L → ZMod 7
variable {L M : ℕ}

def offset (s : ZMod 7) (a : Bool) : ZMod 7 := if a then s else 0

theorem encoder (s : ZMod 7) (hs : s ≠ 0)
    (h : 7^L * (7^L-2^L)^M < (7^L:ℕ)^M) :
    ∃ e : Vec L → Fin M, ∀ x y, e x = e y →
      ∀ i, x i - y i = 0 ∨ x i - y i = s ∨ x i - y i = -s := by
  let T (x : Vec L) (v : Fin L → Bool) (i : Fin L) := x i - offset s (v i)
  let S (x : Vec L) := univ.image (T x)
  have inj (x : Vec L) : Function.Injective (T x) := by
    intro u v he
    funext i
    have e := congrFun he i
    dsimp only [T] at e
    replace e := sub_right_injective e
    cases hu : u i <;> cases hv : v i <;> simp [hu,hv,offset,hs] at e ⊢
    exact hs e.symm
  have hc (x : Vec L) : (S x).card = 2^L := by
    rw [show S x = univ.image (T x) from rfl,card_image_of_injective _ (inj x)]
    simp
  obtain ⟨c,hh⟩ := cover S _ M hc (by simpa [Vec,Fintype.card_fun,ZMod.card] using h)
  choose e he using hh
  refine ⟨e,fun x y eq i => ?_⟩
  obtain ⟨u,_,hu⟩ := mem_image.mp (he x)
  obtain ⟨v,_,hv⟩ := mem_image.mp (he y)
  have a := congrFun (hu.trans ((congrArg c eq).trans hv.symm)) i
  change x i - offset s (u i) = y i - offset s (v i) at a
  have b : x i-y i = offset s (u i) - offset s (v i) := by
    linear_combination a
  rw [b]
  cases u i <;> cases v i <;> simp [offset]

def gap (s a : ZMod 7) := a = 0 ∨ a = s ∨ a = -s

theorem localRule (u v : ZMod 7) (hu : gap 3 u) (hv : gap 1 v)
    (hs : gap 2 (u+v)) : u + 3 • v = 0 := by
  unfold gap at *
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> revert hs <;> decide

theorem build (h : 7^L * (7^L-2^L)^M < (7^L:ℕ)^M)
    (hb : M*M*M < 7^(2*L)) : Goal := by
  obtain ⟨e₁,h₁⟩ := encoder 3 (by decide) h
  obtain ⟨e₂,h₂⟩ := encoder 1 (by decide) h
  obtain ⟨e₃,h₃⟩ := encoder 2 (by decide) h
  let enc (x : Vec L × Vec L) := (e₁ x.1,e₂ x.2,e₃ (x.1+x.2))
  have factor : Function.FactorsThrough (fun x : Vec L × Vec L => x.1 + 3 • x.2) enc := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    simp only [enc, Prod.mk.injEq] at he
    funext i
    have hh := h₃ _ _ he.2.2 i
    simp only [Pi.add_apply,add_sub_add_comm (a i) (b i) (c i) (d i)] at hh
    have eq := localRule _ _ (h₁ _ _ he.1 i) (h₂ _ _ he.2.1 i) hh
    change a i + 3 • b i = c i + 3 • d i
    rw [smul_sub, ← add_sub_add_comm] at eq
    exact sub_eq_zero.mp eq
  obtain ⟨dec,hd⟩ := (Function.factorsThrough_iff _).mp factor
  exact ⟨L,M,M,M,hb,⟨⟨e₁,e₂,e₃,fun i j k => dec (i,j,k),
    fun a b => (congrFun hd (a,b)).symm⟩⟩⟩

theorem family (l m t : ℕ) (hk : 2^l < (7:ℕ)^l) (ht : 7^l < (2:ℕ)^t)
    (hm : 7^l ≤ m*2^l) (hb : (m*t)*(m*t)*(m*t) < 7^(2*l)) : Goal :=
  build (enough _ _ m t hk hm ht) hb

end Boxes

theorem BR.solution : Boundless.Problems.Curated.FourLineComputationCrossRatioThree.Goal := by
  exact Boxes.family 200 (7^200/2^200+1) (3*200) (by decide)
    (by rw [pow_mul]; decide) (by decide) (by rw [pow_mul]; decide)
