import Boundless.Problems.Curated.WheelStarTransposition
import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi

-- === WheelColorPotential.lean ===
namespace WheelColorPotential
open Equiv Finset
open scoped Classical BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Color (α : Type*) := α → Bool

def Inv (p : Perm α) (f : Color α) : Prop := ∀ x, f (p x) = f x
def EdgeInv (l : List (α × α)) (f : Color α) : Prop :=
  ∀ e ∈ l, f e.1 = f e.2

def xor (f g : Color α) : Color α := fun x => f x ^^ g x

noncomputable def colors (P : Color α → Prop) : Finset (Color α) :=
  univ.filter P

noncomputable def count (P : Color α → Prop) : ℕ := (colors P).card

def EqAt (x y : α) (f : Color α) : Prop := f x = f y

theorem count_congr (P Q : Color α → Prop) (h : ∀ f, P f ↔ Q f) :
    count P = count Q := by
  congr 1
  ext f
  simp [h f]

theorem count_mono (P Q : Color α → Prop) (h : ∀ f, P f → Q f) :
    count P ≤ count Q := by
  apply card_le_card
  intro f hf
  simp only [colors,mem_filter,mem_univ,true_and] at hf ⊢
  exact h f hf

omit [Fintype α] [DecidableEq α] in
theorem xor_cancel (g : Color α) : Function.Injective (fun f => xor f g) := by
  intro f f' he
  funext x
  have hh := congrFun he x
  change (f x ^^ g x) = (f' x ^^ g x) at hh
  cases hg : g x <;> simpa [hg] using hh

omit [Fintype α] [DecidableEq α] in
theorem xor_flip (f g : Color α) (x y : α) (hg : ¬ EqAt x y g) :
    EqAt x y (xor f g) ↔ ¬ EqAt x y f := by
  unfold EqAt xor at *
  cases hfx : f x <;> cases hfy : f y <;>
    cases hgx : g x <;> cases hgy : g y <;> simp_all

omit [Fintype α] [DecidableEq α] in
theorem inv_xor (p : Perm α) (f g : Color α) (hf : Inv p f) (hg : Inv p g) :
    Inv p (xor f g) := by intro x; simp [xor,hf x,hg x]

omit [Fintype α] [DecidableEq α] in
theorem edge_xor (l : List (α×α)) (f g : Color α)
    (hf : EdgeInv l f) (hg : EdgeInv l g) :
    EdgeInv l (xor f g) := by intro e he; simp [xor,hf e he,hg e he]

theorem split_count (P : Color α → Prop)
    (hclosed : ∀ f g, P f → P g → P (xor f g)) {x y : α} (g : Color α)
    (hg : P g) (hd : ¬ EqAt x y g) :
    count P = 2 * count (fun f => P f ∧ EqAt x y f) := by
  classical
  let A := (colors P).filter (EqAt x y)
  let B := (colors P).filter (fun f => ¬ EqAt x y f)
  have hAB : A.card ≤ B.card := by
    apply card_le_card_of_injOn (fun f => xor f g)
    · intro f hf
      change f ∈ A at hf
      change xor f g ∈ B
      simp only [A,B,colors,mem_filter,mem_univ,true_and] at hf ⊢
      exact ⟨hclosed f g hf.1 hg,fun he => (xor_flip f g x y hd).mp he hf.2⟩
    · exact (xor_cancel g).injOn
  have hBA : B.card ≤ A.card := by
    apply card_le_card_of_injOn (fun f => xor f g)
    · intro f hf
      change f ∈ B at hf
      change xor f g ∈ A
      simp only [A,B,colors,mem_filter,mem_univ,true_and] at hf ⊢
      exact ⟨hclosed f g hf.1 hg,(xor_flip f g x y hd).mpr hf.2⟩
    · exact (xor_cancel g).injOn
  have hsum := card_filter_add_card_filter_not (s := colors P) (EqAt x y)
  change A.card + B.card = count P at hsum
  have hA : A.card = count (fun f => P f ∧ EqAt x y f) := by
    apply congrArg Finset.card
    apply Finset.ext
    intro f
    simp [A,colors]
  omega

theorem half_bound (P : Color α → Prop)
    (hclosed : ∀ f g, P f → P g → P (xor f g)) (x y : α) :
    count P ≤ 2 * count (fun f => P f ∧ EqAt x y f) := by
  classical
  by_cases h : ∃ g, P g ∧ ¬ EqAt x y g
  · obtain ⟨g,hg,hd⟩ := h
    exact (split_count P hclosed g hg hd).le
  · have he := count_congr P (fun f => P f ∧ EqAt x y f) (fun f => by
        constructor
        · intro hf
          refine ⟨hf,?_⟩
          by_contra hf'
          exact h ⟨f,hf,hf'⟩
        · exact And.left)
    omega

omit [Fintype α] in
theorem swap_coloring {x y : α} (f : Color α) (h : EqAt x y f) (z : α) :
    f (Equiv.swap x y z) = f z := by
  by_cases hx : z=x
  · subst z
    simpa [Equiv.swap_apply_left, EqAt] using h.symm
  · by_cases hy : z=y
    · subst z
      simpa [Equiv.swap_apply_right, EqAt] using h
    · rw [Equiv.swap_apply_of_ne_of_ne hx hy]

omit [Fintype α] in
theorem inv_equal_swap (p : Perm α) (x y : α) (f : Color α) :
    (Inv p f ∧ EqAt x y f) ↔ (Inv (p * Equiv.swap x y) f ∧ EqAt x y f) := by
  constructor
  · rintro ⟨hp,he⟩
    refine ⟨?_,he⟩
    intro z
    simp only [Equiv.Perm.mul_apply]
    rw [hp,swap_coloring f he]
  · rintro ⟨hp,he⟩
    refine ⟨?_,he⟩
    intro z
    have h := hp (Equiv.swap x y z)
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self] at h
    simpa [swap_coloring f he] using h

def bit (f : Color α) (z : α) : ℤ := if f z then 1 else 0

theorem cross_forces_equal (p : Perm α) (x y : α) (g f : Color α)
    (hg : Inv p g) (hd : ¬ EqAt x y g) (hf : Inv (p * Equiv.swap x y) f) :
    EqAt x y f := by
  have hne : x ≠ y := fun h => hd (by subst y; rfl)
  have hdy : g y ≠ g x := fun h => hd h.symm
  have hsum : ∑ z : α, (if g z = g x then bit f (p z) else 0) =
      ∑ z : α, (if g z = g x then bit f z else 0) := by
    have hh : ∀ z, g (p z) = g z := hg
    simpa only [hh] using (Equiv.sum_comp p (fun z => if g z = g x then bit f z else 0))
  have hsum' : ∑ z : α, (if g z = g x then bit f (p (Equiv.swap x y z)) else 0) =
      ∑ z : α, (if g z = g x then bit f z else 0) := by
    apply sum_congr rfl
    intro z _
    have h := hf z
    change f (p (Equiv.swap x y z)) = f z at h
    simp [bit,h]
  have hz : ∑ z : α, ((if g z = g x then bit f (p (Equiv.swap x y z)) else 0) -
      (if g z = g x then bit f (p z) else 0)) = 0 := by
    rw [sum_sub_distrib,hsum,hsum']; simp
  have hp : ∀ z : α,
      ((if g z = g x then bit f (p (Equiv.swap x y z)) else 0) -
      (if g z = g x then bit f (p z) else 0)) =
      if z=x then bit f (p y) - bit f (p x) else 0 := by
    intro z
    by_cases hzx : z=x
    · subst z; simp [Equiv.swap_apply_left]
    · by_cases hzy : z=y
      · subst z; simp [hzx,hdy]
      · simp [hzx,Equiv.swap_apply_of_ne_of_ne hzx hzy]
  simp_rw [hp] at hz
  have ht : bit f (p y) = bit f (p x) := by
    apply sub_eq_zero.mp
    simpa using hz
  have he : f (p y) = f (p x) := by
    cases h1 : f (p y) <;> cases h2 : f (p x) <;> simp [bit,h1,h2] at *
  have hx := hf x
  have hy := hf y
  simp [Equiv.Perm.mul_apply] at hx hy
  exact hx.symm.trans (he.trans hy)

theorem inv_count_step_general (p : Perm α) (x y : α) :
    count (Inv (p * Equiv.swap x y)) ≤ 2 * count (Inv p) := by
  have h := half_bound (Inv (p * Equiv.swap x y)) (inv_xor _) x y
  have he := count_congr (fun f => Inv (p * Equiv.swap x y) f ∧ EqAt x y f)
     (fun f => Inv p f ∧ EqAt x y f) (fun f => (inv_equal_swap p x y f).symm)
  rw [he] at h
  have hc := count_mono (fun f => Inv p f ∧ EqAt x y f) (Inv p) (fun _ h => h.1)
  omega

theorem inv_count_step_separate (p : Perm α) (x y : α) (g : Color α)
    (hg : Inv p g) (hd : ¬ EqAt x y g) :
    count (Inv p) = 2 * count (Inv (p * Equiv.swap x y)) := by
  have hs := split_count (Inv p) (inv_xor p) g hg hd
  have he := count_congr (fun f => Inv p f ∧ EqAt x y f)
    (Inv (p * Equiv.swap x y)) (fun f => by
      rw [inv_equal_swap p x y f]
      exact ⟨And.left,fun h => ⟨h,cross_forces_equal p x y g f hg hd h⟩⟩)
  rwa [he] at hs

end WheelColorPotential


-- === WheelWordBound.lean ===
namespace WheelColorPotential
open Equiv Finset
open scoped Classical BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

def permWord (l : List (α × α)) : Perm α :=
  (l.map (fun e => Equiv.swap e.1 e.2)).prod

omit [Fintype α] in
theorem permWord_append (l k : List (α×α)) :
    permWord (l++k) = permWord l * permWord k := by
  simp [permWord]

omit [Fintype α] [DecidableEq α] in
theorem inv_mul (p q : Perm α) (f : Color α) (hp : Inv p f) (hq : Inv q f) :
    Inv (p*q) f := by intro x; rw [Equiv.Perm.mul_apply,hp,hq]

omit [Fintype α] in
theorem word_preserves (l : List (α×α)) (f : Color α) (h : EdgeInv l f) :
    Inv (permWord l) f := by
  induction l with
  | nil => intro x; simp [permWord]
  | cons e l ih =>
    have he := h e (by simp)
    have hl : EdgeInv l f := fun e he => h e (List.mem_cons_of_mem _ he)
    have hs : Inv (Equiv.swap e.1 e.2) f := fun z => swap_coloring f he z
    change Inv (Equiv.swap e.1 e.2 * permWord l) f
    exact inv_mul _ _ f hs (ih hl)

omit [Fintype α] [DecidableEq α] in
theorem edge_append (l : List (α×α)) (x y : α) (f : Color α) :
    EdgeInv (l++[(x,y)]) f ↔ EdgeInv l f ∧ EqAt x y f := by
  unfold EdgeInv EqAt
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he),
      h (x,y) (by simp)⟩
  · rintro ⟨hl,hxy⟩ e he
    rcases List.mem_append.mp he with he|he
    · exact hl e he
    · simp at he
      subst e
      exact hxy

theorem count_true : count (fun _ : Color α => True) = 2^Fintype.card α := by
  simp [count,colors]

theorem edge_inv_word_inequality (l : List (α×α)) :
    count (Inv (permWord l)) * 2^Fintype.card α ≤
      2^l.length * (count (EdgeInv l))^2 := by
  induction l using List.reverseRecOn with
  | nil =>
    have ha := count_congr (Inv (permWord ([] : List (α×α)))) (fun _ => True) (by
      intro f; simp [Inv,permWord])
    have hb := count_congr (EdgeInv ([] : List (α×α))) (fun _ => True) (by
      intro f; simp [EdgeInv])
    rw [ha,hb,count_true]; simp [pow_two]
  | append_singleton l e ih =>
    rcases e with ⟨x,y⟩
    have hp : permWord (l ++ [(x,y)]) = permWord l * Equiv.swap x y := by
      simp [permWord]
    have he := count_congr (EdgeInv (l++[(x,y)]))
      (fun f => EdgeInv l f ∧ EqAt x y f) (edge_append l x y)
    simp only [hp,List.length_append,List.length_singleton,pow_succ]
    by_cases hg : ∃ g, EdgeInv l g ∧ ¬ EqAt x y g
    · obtain ⟨g,heG,hd⟩ := hg
      have hA := inv_count_step_separate (permWord l) x y g (word_preserves l g heG) hd
      have hB := split_count (EdgeInv l) (edge_xor l) g heG hd
      rw [← he] at hB
      rw [hA,hB] at ih
      have H : 2 * (count (Inv (permWord l * Equiv.swap x y)) * 2 ^ Fintype.card α) ≤
          2 * (2 ^ l.length * 2 * count (EdgeInv (l ++ [(x,y)]))^2) := by
        convert ih using 1 <;> ring
      exact Nat.le_of_mul_le_mul_left H (by decide)
    · have heq := count_congr (EdgeInv l) (fun f => EdgeInv l f ∧ EqAt x y f) (by
        intro f
        constructor
        · intro h
          refine ⟨h,?_⟩
          by_contra hd
          exact hg ⟨f,h,hd⟩
        · exact And.left)
      rw [← he] at heq
      have hA := inv_count_step_general (permWord l) x y
      calc
        count (Inv (permWord l * Equiv.swap x y)) * 2^Fintype.card α ≤
            (2 * count (Inv (permWord l))) * 2^Fintype.card α :=
          Nat.mul_le_mul_right _ hA
        _ ≤ 2 * (2^l.length * count (EdgeInv l)^2) := by
          rw [mul_assoc];exact Nat.mul_le_mul_left 2 ih
        _ = 2^l.length * 2 * count (EdgeInv (l++[(x,y)]))^2 := by rw [heq]; ring

theorem connected_word_bound (l : List (α×α)) (p : ℕ)
    (hcolor : count (EdgeInv l) ≤ 2)
    (hcycles : 2^p ≤ count (Inv (permWord l))) :
    Fintype.card α + p ≤ l.length + 2 := by
  have h := edge_inv_word_inequality l
  have h1 : 2^p * 2^Fintype.card α ≤ 2^l.length * (count (EdgeInv l))^2 :=
    le_trans (Nat.mul_le_mul_right _ hcycles) h
  have h2 : 2^p * 2^Fintype.card α ≤ 2^l.length * 2^2 :=
    le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcolor 2))
  rw [← pow_add,← pow_add] at h2
  have h3 : p + Fintype.card α ≤ l.length+2 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h2
  omega

end WheelColorPotential


-- === WheelWitness.lean ===
namespace Boundless.Problems.Curated.WheelStarTransposition
open Equiv Finset
open scoped Classical BigOperators
abbrev W (p r : ℕ) := Fin (2*p+r+1)

def witnessVal (p r x : ℕ) : ℕ :=
  if x=0 then 0 else if x≤p then x+p
  else if r=1 ∧ x=p+1 then 2*p+1
  else if r=1 ∧ x=2*p+1 then 1
  else x-p

def witnessFun (p r : ℕ) (hp : 0 < p) (hr : r≤1) (x : W p r) : W p r :=
  ⟨witnessVal p r x.val, by
    have hx := x.isLt
    unfold witnessVal
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega⟩

theorem witness_injective (p r : ℕ) (hp : 0 < p) (hr : r≤1) :
    Function.Injective (witnessFun p r hp hr) := by
  intro x y h
  apply Fin.ext
  have he := congrArg Fin.val h
  change witnessVal p r x.val = witnessVal p r y.val at he
  have hx := x.isLt
  have hy := y.isLt
  unfold witnessVal at he
  split_ifs at he <;> omega

noncomputable def witness (p r : ℕ) (hp : 0 < p) (hr : r≤1) : Perm (W p r) :=
  Equiv.ofBijective (witnessFun p r hp hr) (Finite.injective_iff_bijective.mp (witness_injective p r hp hr))

theorem witness_apply (p r : ℕ) (hp : 0 < p) (hr : r≤1) (x : W p r) :
    (witness p r hp hr x).val = witnessVal p r x.val := rfl

theorem witness_zero (p r : ℕ) (hp : 0 < p) (hr : r≤1) :
    witness p r hp hr 0 = 0 := by
  apply Fin.ext
  simp [witness_apply,witnessVal]

def blockVal (p x : ℕ) : ℕ :=
  if x≤p then x else if x=2*p+1 then 1 else x-p

def block (p r : ℕ) (hp : 0<p) (hr : r≤1) (x : W p r) : Fin (p+1) :=
  ⟨blockVal p x.val,by
    have hx := x.isLt
    unfold blockVal
    split <;> try omega
    split <;> omega⟩

theorem block_witness (p r : ℕ) (hp : 0<p) (hr : r≤1) (x : W p r) :
    block p r hp hr (witness p r hp hr x) = block p r hp hr x := by
  apply Fin.ext
  change blockVal p (witness p r hp hr x).val = _
  rw [witness_apply]
  change blockVal p (witnessVal p r x.val) = blockVal p x.val
  have hx := x.isLt
  unfold witnessVal blockVal
  split_ifs <;> omega

theorem block_surj (p r : ℕ) (hp : 0<p) (hr : r≤1) :
    Function.Surjective (block p r hp hr) := by
  intro j
  refine ⟨⟨j.val,by have hj:=j.isLt;omega⟩,?_⟩
  apply Fin.ext
  simp [block,blockVal,show j.val≤p by have hj:=j.isLt;omega]

/-- Rim distance in integer coordinates 1..n; the hub is not used in this metric. -/
def rimDist (n a b : ℕ) : ℕ :=
  min ((a-b)+(b-a)) (n-((a-b)+(b-a)))

theorem rimDist_adj (n a b c : ℕ) (ha : 1≤a ∧ a≤n) (hb : 1≤b ∧ b≤n)
    (hc : 1≤c ∧ c≤n)
    (hadj : b = a % n + 1 ∨ a = b % n + 1) :
    rimDist n a c ≤ rimDist n b c + 1 := by
  have hn : 0<n := by omega
  have hab : a+1=b ∨ b+1=a ∨ (a=n ∧ b=1) ∨ (b=n ∧ a=1) := by
    rcases hadj with h | h
    · by_cases he : a=n
      · right; right; left
        simp [he,Nat.mod_self] at h
        exact ⟨he,h⟩
      · rw [Nat.mod_eq_of_lt (by omega : a<n)] at h
        omega
    · by_cases he : b=n
      · right; right; right
        simp [he,Nat.mod_self] at h
        exact ⟨he,h⟩
      · rw [Nat.mod_eq_of_lt (by omega : b<n)] at h
        omega
  unfold rimDist
  omega

noncomputable def displacement {n : ℕ} (σ : Perm (Fin (n+1))) : ℕ :=
  ∑ v : Fin (n+1), (if v=0 then 0 else rimDist n v.val (σ v).val)

theorem rim_only_displacement_step {n : ℕ} (σ : Perm (Fin (n+1)))
    (hzero : σ 0 = 0) (a b : Fin (n+1))
    (ha : a.val ≠ 0) (hb : b.val ≠ 0)
    (hadj : b.val=a.val % n+1 ∨ a.val=b.val%n+1) :
    displacement (σ * Equiv.swap a b) ≤ displacement σ + 2 := by
  have ha0 : a≠0 := fun h => ha (by rw [h]; rfl)
  have hb0 : b≠0 := fun h => hb (by rw [h]; rfl)
  by_cases he : a=b
  · subst b
    rw [Equiv.swap_self]
    change displacement (σ * 1) ≤ displacement σ + 2
    simp
  have hne : a≠b := he
  have haR : 1≤a.val ∧ a.val≤n := by have hh:=a.isLt; omega
  have hbR : 1≤b.val ∧ b.val≤n := by have hh:=b.isLt; omega
  let s := Equiv.swap a b
  let D := fun v : Fin (n+1) => if v=0 then 0 else rimDist n v.val (σ v).val
  have hσ : ∀ v : Fin (n+1), v≠0 → (σ v).val≠0 := by
    intro v hv he
    exact hv (σ.injective ((Fin.ext he).trans hzero.symm))
  unfold displacement
  calc
    (∑ v : Fin (n+1), (if v=0 then 0 else rimDist n v.val ((σ * s) v).val)) ≤
        ∑ v : Fin (n+1), (D (s v) + if v=a ∨ v=b then 1 else 0) := by
      apply sum_le_sum
      intro v _
      by_cases h1 : v=a
      · subst v
        have hsd : s a=b := Equiv.swap_apply_left a b
        simp only [Equiv.Perm.mul_apply,hsd,ha0,hb0,ite_false,D,true_or,ite_true]
        exact rimDist_adj n a.val b.val (σ b).val haR hbR
          (by have h := hσ b hb0; have hlt := (σ b).isLt; omega) hadj
      · by_cases h2 : v=b
        · subst v
          have hsd : s b=a := Equiv.swap_apply_right a b
          simp only [Equiv.Perm.mul_apply,hsd,ha0,hb0,ite_false,D,or_true,ite_true]
          exact rimDist_adj n b.val a.val (σ a).val hbR haR
            (by have h := hσ a ha0; have hlt := (σ a).isLt; omega) hadj.symm
        · have hsd : s v=v := Equiv.swap_apply_of_ne_of_ne h1 h2
          simp [Equiv.Perm.mul_apply,hsd,h1,h2,D]
    _ = (∑ v : Fin (n+1), D v) + 2 := by
      rw [sum_add_distrib,Equiv.sum_comp s D]
      have heq : ∀ v : Fin (n+1), (if v=a ∨ v=b then 1 else 0 : ℕ) =
          (if v=a then 1 else 0) + (if v=b then 1 else 0) := by
        intro v
        by_cases h : v=a <;> by_cases h' : v=b <;> simp_all
      simp_rw [heq,sum_add_distrib]
      simp
    _ = _ := rfl

end Boundless.Problems.Curated.WheelStarTransposition


-- === WheelIntervals.lean ===
namespace Boundless.Problems.Curated.WheelStarTransposition
open Equiv Finset WheelColorPotential
open scoped Classical BigOperators

theorem witness_left_eq (p r : ℕ) (hp : 0<p) (hr : r≤1)
    (i : ℕ) (hi : 1 ≤ i) (hip : i ≤ p) :
    witness p r hp hr ⟨i,by omega⟩ = ⟨i+p,by omega⟩ := by
  apply Fin.ext
  rw [witness_apply]
  simp [witnessVal,show i≠0 by omega,hip]

theorem pair_same_color (p r : ℕ) (hp : 0<p) (hr : r≤1)
    (f : Color (W p r)) (hf : Inv (witness p r hp hr) f)
    (x : W p r) (hx : x.val≠0) :
    ∃ (i : ℕ) (hi : 1 ≤ i) (hip : i ≤ p),
      f ⟨i,by omega⟩ = f x ∧ f ⟨i+p,by omega⟩ = f x := by
  have hxl := x.isLt
  by_cases hsmall : x.val≤p
  · let i := x.val
    have hi : 1 ≤ i := by dsimp [i];omega
    have he : (⟨i,by omega⟩ : W p r) = x := Fin.ext rfl
    refine ⟨i,hi,hsmall,by rw [he],?_⟩
    have hh := hf (⟨i,by omega⟩ : W p r)
    rw [witness_left_eq p r hp hr i hi hsmall,he] at hh
    exact hh
  · by_cases hmid : x.val≤2*p
    · let i := x.val-p
      have hi : 1 ≤ i := by dsimp [i];omega
      have hip : i ≤ p := by dsimp [i];omega
      have he : (⟨i+p,by omega⟩ : W p r) = x := Fin.ext (by dsimp [i];omega)
      refine ⟨i,hi,hip,?_,by rw [he]⟩
      have hh := hf (⟨i,by omega⟩ : W p r)
      rw [witness_left_eq p r hp hr i hi hip,he] at hh
      exact hh.symm
    · have he : x.val = 2*p+1 := by omega
      have hro : r=1 := by omega
      have h1 : witness p r hp hr ⟨p+1,by omega⟩ = x := by
        apply Fin.ext
        rw [witness_apply]
        have hh : ¬p+1≤p := by omega
        simp [witnessVal,hh,hro,he]
      have ht := hf (⟨p+1,by omega⟩ : W p r)
      rw [h1] at ht
      have hpair := hf (⟨1,by omega⟩ : W p r)
      rw [witness_left_eq p r hp hr 1 (by omega) (by omega)] at hpair
      have hh : (⟨1+p,by omega⟩ : W p r) = ⟨p+1,by omega⟩ := by
        apply Fin.ext
        change 1+p=p+1
        omega
      rw [hh] at hpair
      exact ⟨1,by omega,by omega,hpair.symm.trans ht.symm,(congrArg f hh).trans ht.symm⟩

/-- A nonempty proper interval of the rim cannot be a union of witness cycles,
nor can its cyclic complement. The hub color is irrelevant. -/
theorem no_interval_invariant (p r : ℕ) (hp : 0<p) (hr : r≤1)
    (f : Color (W p r)) (hf : Inv (witness p r hp hr) f)
    (a b : ℕ) (ha : 1≤a) (hab : a≤b) (hb : b≤2*p+r)
    (hproper : a≠1 ∨ b≠2*p+r)
    (hI : ∀ x : W p r, x.val≠0 → (f x=true ↔ a≤x.val ∧ x.val≤b)) :
    False := by
  by_cases hlen : b-a+1 ≤ p
  · let x : W p r := ⟨a,by omega⟩
    have hx : f x = true := (hI x (by dsimp [x];omega)).mpr ⟨le_rfl,hab⟩
    obtain ⟨i,hi,hip,h1,h2⟩ := pair_same_color p r hp hr f hf x (by dsimp [x];omega)
    have ha1 := (hI ⟨i,by omega⟩ (by change i≠0;omega)).mp (h1.trans hx)
    have ha2 := (hI ⟨i+p,by omega⟩ (by change i+p≠0;omega)).mp (h2.trans hx)
    change a ≤ i ∧ i ≤ b at ha1
    change a ≤ i+p ∧ i+p≤b at ha2
    omega
  · let x : W p r := if a≠1 then ⟨1,by omega⟩ else ⟨2*p+r,by omega⟩
    have hx0 : x.val ≠ 0 := by
      dsimp [x]
      split
      · change (1:ℕ)≠0; omega
      · change 2*p+r≠0
        omega
    have hx : ¬ f x = true := by
      intro he
      have h := (hI x hx0).mp he
      by_cases hne : a≠1
      · have hv : x.val=1 := by simp [x,hne]
        rw [hv] at h
        omega
      · have ha1 : a=1 := by omega
        have hv : x.val=2*p+r := by simp [x,ha1]
        rw [hv] at h
        omega
    obtain ⟨i,hi,hip,h1,h2⟩ := pair_same_color p r hp hr f hf x hx0
    have hno1 : ¬(a ≤ i ∧ i ≤ b) := by
      intro h
      exact hx (h1.symm.trans ((hI ⟨i,by omega⟩ (by change i≠0;omega)).mpr h))
    have hno2 : ¬(a ≤ i+p ∧ i+p≤b) := by
      intro h
      exact hx (h2.symm.trans ((hI ⟨i+p,by omega⟩ (by change i+p≠0;omega)).mpr h))
    omega

def value {n : ℕ} (g : Color (Fin (n+1))) (t : ℕ) : Bool :=
  g ⟨min t n,by omega⟩

theorem value_eq {n : ℕ} (g : Color (Fin (n+1))) (v : Fin (n+1)) :
    value g v.val = g v := by
  unfold value
  congr 1
  apply Fin.ext
  exact min_eq_left (by have h:=v.isLt;omega)

theorem value_zero {n : ℕ} (g : Color (Fin (n+1))) : value g 0 = g 0 := by
  exact value_eq g 0

theorem interval_edge_inv {n : ℕ} (g : Color (Fin (n+1))) (l : List (Fin (n+1)×Fin (n+1)))
    (hE : ∀ e∈l, wheelAdj n e.1 e.2) (hg : EdgeInv l g)
    (a b : ℕ) (ha : 2≤a) (_hab : a≤b) (hb : b<n)
    (hl : value g (a-1) = g 0) (hu : value g (b+1) = g 0)
    (hall : ∀ j, a≤j → j≤b → value g j ≠ g 0) :
    EdgeInv l (fun v => decide (a≤v.val ∧ v.val≤b)) := by
  have crossing : ∀ u v : Fin (n+1), wheelAdj n u v → g u=g v →
      (a≤u.val ∧ u.val≤b) → ¬(a≤v.val ∧ v.val≤b) → False := by
    intro u v he hg' hui hvo
    have hgu : g u≠g 0 := by
      rw [← value_eq g u]
      exact hall _ hui.1 hui.2
    rcases he with he|he
    · rcases he with h|h
      · omega
      · have hv : v=0 := Fin.ext h.1
        subst v
        exact hgu hg'
    · obtain ⟨hnu,hnv,h⟩ := he
      have hult:=u.isLt
      have hvlt:=v.isLt
      have hneq : u.val<n := by omega
      rcases h with h|h
      · rw [Nat.mod_eq_of_lt hneq] at h
        have hv : v.val=b+1 := by omega
        rw [← value_eq g v,hv,hu] at hg'
        exact hgu hg'
      · by_cases he : v.val=n
        · rw [he,Nat.mod_self] at h
          omega
        · rw [Nat.mod_eq_of_lt (by omega : v.val<n)] at h
          have hv : v.val=a-1 := by omega
          rw [← value_eq g v,hv,hl] at hg'
          exact hgu hg'
  intro e he
  have ha' := hE e he
  have hg' := hg e he
  have hs : wheelAdj n e.2 e.1 := by
    rcases ha' with h|h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.2.1,h.1,h.2.2.symm⟩
  by_cases hx : a≤e.1.val ∧ e.1.val≤b <;>
    by_cases hy : a≤e.2.val ∧ e.2.val≤b
  · simp [hx,hy]
  · exact False.elim (crossing e.1 e.2 ha' hg' hx hy)
  · exact False.elim (crossing e.2 e.1 hs hg'.symm hy hx)
  · simp [hx,hy]

end Boundless.Problems.Curated.WheelStarTransposition


-- === WheelConnectivity.lean ===
namespace Boundless.Problems.Curated.WheelStarTransposition
open Equiv Finset WheelColorPotential
open scoped Classical BigOperators

theorem spoke_color_constant (p r : ℕ) (hp : 0<p) (hr : r≤1)
    (l : List (W p r × W p r)) (hE : ∀ e∈l, wheelAdj (2*p+r) e.1 e.2)
    (hprod : permWord l = witness p r hp hr)
    (hspoke : ∃ e∈l, starAdj (2*p+r) e.1 e.2)
    (g : Color (W p r)) (hg : EdgeInv l g) :
    ∀ x, g x = g 0 := by
  have hw : Inv (witness p r hp hr) g := by
    rw [← hprod]
    exact word_preserves l g hg
  let n := 2*p+r
  let H := (Icc 1 n).filter (fun j => value g j = g 0)
  have Hmem : ∀ j, j ∈ H ↔ 1≤j ∧ j≤n ∧ value g j = g 0 := by
    intro j
    simp [H,and_assoc]
  have Hne : H.Nonempty := by
    obtain ⟨⟨u,v⟩,he,hs⟩ := hspoke
    have hge := hg (u,v) he
    rcases hs with ha|ha
    · change u.val=0 ∧ v.val≠0 at ha
      refine ⟨v.val,(Hmem _).mpr ⟨by omega,by have h:=v.isLt;dsimp [n];omega,?_⟩⟩
      have hu : u=0 := Fin.ext ha.1
      subst u
      rw [value_eq]
      exact hge.symm
    · change v.val=0 ∧ u.val≠0 at ha
      refine ⟨u.val,(Hmem _).mpr ⟨by omega,by have h:=u.isLt;dsimp [n];omega,?_⟩⟩
      have hv : v=0 := Fin.ext ha.1
      subst v
      rw [value_eq]
      exact hge
  let a := H.min' Hne
  let b := H.max' Hne
  have ham : a∈H := Finset.min'_mem H Hne
  have hbm : b∈H := Finset.max'_mem H Hne
  have hamin : ∀ j∈H, a≤j := fun j hj => Finset.min'_le H j hj
  have hbmax : ∀ j∈H, j≤b := fun j hj => Finset.le_max' H j hj
  obtain ⟨ha,han,hag⟩ := (Hmem a).mp ham
  obtain ⟨hb,hbn,hbg⟩ := (Hmem b).mp hbm
  have hab : a≤b := hamin b hbm
  intro x
  by_contra hx
  have hx0 : x.val≠0 := fun h => hx (by rw [show x=0 from Fin.ext h])
  have hxn : x.val≤n := by have h:=x.isLt;dsimp [n];omega
  by_cases hall : ∀ j, a≤j → j≤b → value g j = g 0
  · have hproper : a≠1 ∨ b≠n := by
      by_contra h
      push Not at h
      have hh := hall x.val (by omega) (by omega)
      rw [value_eq] at hh
      exact hx hh
    let f : Color (W p r) := fun v => decide (g v = g 0)
    have hf : Inv (witness p r hp hr) f := by
      intro v
      simp [f,hw v]
    have hI : ∀ v : W p r, v.val≠0 → (f v=true ↔ a≤v.val ∧ v.val≤b) := by
      intro v hv
      have hvn : v.val≤n := by have ht:=v.isLt; dsimp [n];omega
      change decide (g v=g 0)=true ↔ _
      rw [decide_eq_true_eq,← value_eq g v]
      constructor
      · intro he
        have hm : v.val∈H := (Hmem _).mpr ⟨by omega,hvn,he⟩
        exact ⟨hamin _ hm,hbmax _ hm⟩
      · rintro ⟨ha',hb'⟩
        exact hall _ ha' hb'
    exact no_interval_invariant p r hp hr f hf a b ha hab hbn hproper hI
  · push Not at hall
    obtain ⟨t,hat,htb,ht⟩ := hall
    let L := H.filter (fun j => j≤t)
    let R := H.filter (fun j => t≤j)
    have hL : L.Nonempty := ⟨a,mem_filter.mpr ⟨ham,hat⟩⟩
    have hR : R.Nonempty := ⟨b,mem_filter.mpr ⟨hbm,htb⟩⟩
    let A := L.max' hL
    let B := R.min' hR
    have haM : A∈L := Finset.max'_mem L hL
    have hbM : B∈R := Finset.min'_mem R hR
    have haa : A≤t := (mem_filter.mp haM).2
    have hbb : t≤B := (mem_filter.mp hbM).2
    obtain ⟨hA1,hAn,hAg⟩ := (Hmem A).mp (mem_filter.mp haM).1
    obtain ⟨hB1,hBn,hBg⟩ := (Hmem B).mp (mem_filter.mp hbM).1
    have htA : A<t := lt_of_le_of_ne haa (fun he => ht (by rw [← he];exact hAg))
    have htB : t<B := lt_of_le_of_ne hbb (fun he => ht (by rw [he];exact hBg))
    let a' := A+1
    let b' := B-1
    have hrun : ∀ j, a'≤j → j≤b' → value g j≠g 0 := by
      intro j hj1 hj2 he
      have hjH : j∈H := (Hmem j).mpr ⟨by dsimp [a'] at hj1;omega,by dsimp [b'] at hj2;omega,he⟩
      by_cases hjt : j≤t
      · have hjL : j∈L := mem_filter.mpr ⟨hjH,hjt⟩
        have h := Finset.le_max' L j hjL
        change j≤A at h
        dsimp [a'] at hj1
        omega
      · have hjR : j∈R := mem_filter.mpr ⟨hjH,by omega⟩
        have h := Finset.min'_le R j hjR
        change B≤j at h
        dsimp [b'] at hj2
        omega
    have ha' : 2≤a' := by dsimp [a'];omega
    have hb' : b'<n := by dsimp [b'];omega
    have hab' : a'≤b' := by dsimp [a',b'];omega
    have hleft : value g (a'-1)=g 0 := by simpa [a'] using hAg
    have hright : value g (b'+1)=g 0 := by
      have h : b'+1=B := by dsimp [b'];omega
      simpa [h] using hBg
    let f : Color (W p r) := fun v => decide (a'≤v.val ∧ v.val≤b')
    have he : EdgeInv l f := interval_edge_inv g l hE hg a' b' ha' hab' hb' hleft hright hrun
    have hf := word_preserves l f he
    rw [hprod] at hf
    exact no_interval_invariant p r hp hr f hf a' b' (by omega) hab' (by dsimp [n] at hb';omega)
      (Or.inl (by omega)) (fun v _ => by simp [f])

theorem spoke_color_count (p r : ℕ) (hp : 0<p) (hr : r≤1)
    (l : List (W p r × W p r)) (hE : ∀ e∈l, wheelAdj (2*p+r) e.1 e.2)
    (hprod : permWord l = witness p r hp hr)
    (hspoke : ∃ e∈l, starAdj (2*p+r) e.1 e.2) :
    count (EdgeInv l) ≤ 2 := by
  unfold count
  have h : (colors (EdgeInv l)).card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn (fun g => g (0 : W p r))
    · intro g _
      exact mem_univ _
    · intro f hf g hg he
      change f∈colors (EdgeInv l) at hf
      change g∈colors (EdgeInv l) at hg
      have h1 := (mem_filter.mp hf).2
      have h2 := (mem_filter.mp hg).2
      funext x
      exact (spoke_color_constant p r hp hr l hE hprod hspoke f h1 x).trans
        (he.trans (spoke_color_constant p r hp hr l hE hprod hspoke g h2 x).symm)
  simpa using h

theorem witness_color_count (p r : ℕ) (hp : 0<p) (hr : r≤1) :
    2^(p+1) ≤ count (Inv (witness p r hp hr)) := by
  unfold count
  have h : (univ : Finset (Color (Fin (p+1)))).card ≤ (colors (Inv (witness p r hp hr))).card := by
    apply card_le_card_of_injOn (fun g => g ∘ block p r hp hr)
    · intro g _
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      intro x
      simp [Function.comp_apply,block_witness]
    · intro f _ g _ he
      funext x
      obtain ⟨v,hv⟩ := block_surj p r hp hr x
      have hh := congrFun he v
      simpa [Function.comp_apply,hv] using hh
  simpa using h

end Boundless.Problems.Curated.WheelStarTransposition


-- === WheelStarUpper.lean ===
namespace Boundless.Problems.Curated.WheelStarTransposition

open Equiv Finset
abbrev V (n : ℕ) := Fin (n+1)

def wrong {n : ℕ} (σ : Perm (V n)) : Finset (V n) :=
  univ.filter (fun x => x ≠ 0 ∧ σ x ≠ x)

def μ {n : ℕ} (σ : Perm (V n)) : ℕ := (wrong σ).card

theorem μ_le {n : ℕ} (σ : Perm (V n)) : μ σ ≤ n := by
  have h : wrong σ ⊆ (univ.erase (0 : V n)) := by
    intro x hx
    exact mem_erase.mpr ⟨(mem_filter.mp hx).2.1,mem_univ _⟩
  have hh := card_le_card h
  simpa [μ,card_erase_of_mem] using hh

theorem μ_zero_id {n : ℕ} (σ : Perm (V n)) (h : μ σ = 0) : σ = 1 := by
  have he : wrong σ = ∅ := card_eq_zero.mp h
  have hf : ∀ x : V n, x ≠ 0 → σ x = x := by
    intro x hx
    by_contra hm
    have hw : x ∈ wrong σ := mem_filter.mpr ⟨mem_univ _,hx,hm⟩
    simp [he] at hw
  apply Equiv.ext
  intro x
  change σ x = x
  by_cases hx : x = 0
  · subst x
    by_contra hz
    have hfix := hf (σ 0) hz
    exact hz (σ.injective hfix)
  · exact hf x hx

theorem star_edge {n : ℕ} {x : V n} (h : x ≠ 0) : starAdj n 0 x := by
  left
  exact ⟨rfl, fun hx => h (Fin.ext hx)⟩

theorem sortable_mono {n : ℕ} {adj : V n → V n → Prop} {σ : Perm (V n)} {k K : ℕ}
    (h : SortableIn adj k σ) (hle : k ≤ K) : SortableIn adj K σ := by
  obtain ⟨l,hl,hE,hp⟩ := h
  exact ⟨l,hl.trans hle,hE,hp⟩

theorem prepend_star {n : ℕ} (σ : Perm (V n)) (x : V n) (hx : x ≠ 0) (k : ℕ)
    (h : SortableIn (starAdj n) k (σ * Equiv.swap 0 x)) :
    SortableIn (starAdj n) (k+1) σ := by
  obtain ⟨l,hl,hE,hp⟩ := h
  refine ⟨(0,x)::l,by simp; omega,?_,?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact star_edge hx
    · exact hE e hmem
  · simpa [mul_assoc] using hp

theorem wrong_fix {n : ℕ} (σ : Perm (V n)) (h : σ 0 ≠ 0) :
    wrong (σ * Equiv.swap 0 (σ 0)) = (wrong σ).erase (σ 0) := by
  have hmov : σ (σ 0) ≠ σ 0 := by
    intro he; exact h (σ.injective he)
  apply Finset.ext
  intro x
  simp only [wrong,mem_filter,mem_univ,true_and,mem_erase]
  by_cases hx : x = 0
  · simp [hx]
  · by_cases ha : x = σ 0
    · subst x
      simp [h, Equiv.Perm.mul_apply]
    · simp [hx,ha,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hx ha]

theorem μ_fix {n : ℕ} (σ : Perm (V n)) (h : σ 0 ≠ 0) :
    μ (σ * Equiv.swap 0 (σ 0)) + 1 = μ σ := by
  have hm : σ 0 ∈ wrong σ := mem_filter.mpr ⟨mem_univ _,h, fun he => h (σ.injective he)⟩
  unfold μ
  rw [wrong_fix σ h]
  exact card_erase_add_one hm

theorem opening_eq {n : ℕ} (σ : Perm (V n)) (hf : σ 0 = 0)
    {x : V n} (hx : x ∈ wrong σ) :
    wrong (σ * Equiv.swap 0 x) = wrong σ := by
  have hx' := (mem_filter.mp hx).2
  apply Finset.ext
  intro z
  simp only [wrong,mem_filter,mem_univ,true_and]
  by_cases hz : z = 0
  · simp [hz]
  · by_cases he : z = x
    · subst z
      have h0 : σ 0 ≠ x := by simpa [hf] using Ne.symm hx'.1
      simp [hx'.1,hx'.2,Equiv.Perm.mul_apply,h0]
    · simp [hz,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hz he]

theorem open_then_fix_nonzero {n : ℕ} (σ : Perm (V n)) (hf : σ 0 = 0)
    {x : V n} (hx : x ∈ wrong σ) :
    let τ := σ * Equiv.swap 0 x
    τ 0 ≠ 0 ∧ (τ * Equiv.swap 0 (τ 0)) 0 ≠ 0 := by
  have hx' := (mem_filter.mp hx).2
  have hs : σ x ≠ 0 := fun h => hx'.1 (σ.injective (h.trans hf.symm))
  dsimp
  simp only [Equiv.swap_apply_left]
  refine ⟨hs,?_⟩
  rw [Equiv.swap_apply_of_ne_of_ne hs hx'.2]
  intro he
  exact hs (σ.injective (he.trans hf.symm))

def potential {n : ℕ} (σ : Perm (V n)) : ℕ :=
  μ σ + (if σ 0 = 0 then μ σ / 2 else (μ σ - 1) / 2)

theorem star_sort_bound {n : ℕ} (σ : Perm (V n)) :
    SortableIn (starAdj n) (potential σ) σ := by
  classical
  generalize hM : μ σ = M
  induction M using Nat.strong_induction_on generalizing σ with
  | ind M ih =>
    by_cases h0 : M = 0
    · have hs := μ_zero_id σ (hM.trans h0)
      subst σ
      exact ⟨[],by simp,by simp,by simp⟩
    · by_cases hf : σ 0 = 0
      · have hne : (wrong σ).Nonempty := card_pos.mp (by change 0 < μ σ; omega)
        obtain ⟨x,hx⟩ := hne
        let τ := σ * Equiv.swap 0 x
        have hτ : μ τ = μ σ := by exact congrArg Finset.card (opening_eq σ hf hx)
        obtain ⟨ht,hu⟩ := open_then_fix_nonzero σ hf hx
        change τ 0 ≠ 0 at ht
        let υ := τ * Equiv.swap 0 (τ 0)
        change υ 0 ≠ 0 at hu
        have hm : μ υ + 1 = M := by
          have h := μ_fix τ ht
          change μ υ + 1 = μ τ at h
          omega
        have hv := ih (μ υ) (by omega) υ rfl
        have hsort := prepend_star τ (τ 0) ht _ hv
        have hsort' := prepend_star σ x (mem_filter.mp hx).2.1 _ hsort
        apply sortable_mono hsort'
        have hpos : μ υ ≠ 0 := fun he => hu (by rw [μ_zero_id υ he]; rfl)
        simp [potential,hf,hu]
        omega
      · let τ := σ * Equiv.swap 0 (σ 0)
        have hm : μ τ + 1 = M := (μ_fix σ hf).trans (by rw [hM])
        have hsort := ih (μ τ) (by omega) τ rfl
        apply sortable_mono (prepend_star σ (σ 0) hf _ hsort)
        unfold potential
        simp [hf]
        split <;> omega

theorem star_global_bound (n : ℕ) : GodLE (starAdj n) (n + n/2) := by
  intro σ
  apply sortable_mono (star_sort_bound σ)
  have h := μ_le σ
  unfold potential
  split <;> omega

end Boundless.Problems.Curated.WheelStarTransposition


-- === WheelFinal.lean ===
namespace Boundless.Problems.Curated.WheelStarTransposition
open Equiv Finset WheelColorPotential
open scoped Classical BigOperators

def rimEdge (n : ℕ) (a b : Fin (n+1)) : Prop :=
  a.val≠0 ∧ b.val≠0 ∧ (b.val=a.val%n+1 ∨ a.val=b.val%n+1)

theorem rim_word_bound (n : ℕ) (l : List (Fin (n+1)×Fin (n+1)))
    (hR : ∀ e∈l, rimEdge n e.1 e.2) :
    permWord l 0 = 0 ∧ displacement (permWord l) ≤ 2*l.length := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨rfl,?_⟩
    simp [permWord,displacement,rimDist]
  | append_singleton l e ih =>
    obtain ⟨hzero,hdisp⟩ := ih (fun e he => hR e (List.mem_append_left _ he))
    have he := hR e (by simp)
    have hneA : (0 : Fin (n+1)) ≠ e.1 := fun h => he.1 (by rw [← h];rfl)
    have hneB : (0 : Fin (n+1)) ≠ e.2 := fun h => he.2.1 (by rw [← h];rfl)
    rw [permWord_append]
    change (permWord l * Equiv.swap e.1 e.2) 0 = 0 ∧
      displacement (permWord l * Equiv.swap e.1 e.2) ≤ 2*(l++[e]).length
    refine ⟨?_,?_⟩
    · rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hneA hneB,hzero]
    · have hh := rim_only_displacement_step (permWord l) hzero e.1 e.2 he.1 he.2.1 he.2.2
      simp only [List.length_append,List.length_singleton]
      omega

theorem witness_displacement_at (p r : ℕ) (hp : 0<p) (hr : r≤1)
    (v : W p r) (hv : 1 ≤ v.val ∧ v.val ≤ 2*p) :
    rimDist (2*p+r) v.val (witness p r hp hr v).val = p := by
  rw [witness_apply]
  unfold witnessVal rimDist
  split_ifs <;> omega

theorem witness_displacement_lower (p r : ℕ) (hp : 0<p) (hr : r≤1) :
    2*p*p+r ≤ displacement (witness p r hp hr) := by
  let S : Finset (W p r) := univ.filter (fun v => 1≤v.val ∧ v.val≤2*p)
  have hc : 2*p ≤ S.card := by
    have h : (univ : Finset (Fin (2*p))).card ≤ S.card := by
      let F : Fin (2*p) → W p r := fun j => ⟨j.val+1,by have hj:=j.isLt;omega⟩
      apply card_le_card_of_injOn F
      · intro j _
        change F j ∈ S
        simp only [S,mem_filter,mem_univ,true_and,F]
        have hj:=j.isLt
        omega
      · intro j _ k _ h
        apply Fin.ext
        have hh := congrArg Fin.val h
        change j.val+1=k.val+1 at hh
        omega
    simpa using h
  let D := fun v : W p r => if v=0 then 0 else rimDist (2*p+r) v.val (witness p r hp hr v).val
  have hd : ∀ v∈S, D v=p := by
    intro v hv
    have h := (mem_filter.mp hv).2
    have hn : v≠0 := by intro he;subst v;simp at h
    simp [D,hn,witness_displacement_at p r hp hr v h]
  have hs : 2*p*p ≤ ∑ v ∈ S, D v := by
    rw [sum_const_nat hd]
    exact Nat.mul_le_mul_right _ hc
  by_cases hr0 : r=0
  · have ht := hs.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
    change 2*p*p ≤ displacement (witness p r hp hr) at ht
    omega
  · have hr1 : r=1 := by omega
    let extra : W p r := ⟨2*p+1,by omega⟩
    have hno : extra∉S := by
      intro h
      have hh := (mem_filter.mp h).2
      change 1≤2*p+1 ∧ 2*p+1≤2*p at hh
      omega
    have he : D extra=1 := by
      have hne : extra≠0 := by
        intro h
        have h0 := congrArg Fin.val h
        change 2*p+1=0 at h0
        omega
      unfold D
      simp only [hne,ite_false,witness_apply]
      change rimDist (2*p+r) (2*p+1) (witnessVal p r (2*p+1)) = 1
      have hv : witnessVal p r (2*p+1)=1 := by
        simp [witnessVal,hr1,show ¬2*p+1≤p by omega]; omega
      rw [hv]
      unfold rimDist
      omega
    have hs' : 2*p*p+1 ≤ ∑ v ∈ insert extra S, D v := by
      rw [sum_insert hno,he]
      omega
    have ht := hs'.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
    change 2*p*p+1 ≤ displacement (witness p r hp hr) at ht
    omega

theorem wheel_word_lower (p r : ℕ) (hp : 3≤p) (hr : r≤1)
    (l : List (W p r × W p r)) (hE : ∀ e∈l, wheelAdj (2*p+r) e.1 e.2)
    (hprod : permWord l = witness p r (by omega) hr) :
    3*p+r ≤ l.length := by
  by_cases hs : ∃ e∈l, starAdj (2*p+r) e.1 e.2
  · have hc := spoke_color_count p r (by omega) hr l hE hprod hs
    have hc' := witness_color_count p r (by omega) hr
    rw [← hprod] at hc'
    have hh := connected_word_bound l (p+1) hc hc'
    simp [W] at hh
    omega
  · have hR : ∀ e∈l, rimEdge (2*p+r) e.1 e.2 := by
      intro e he
      rcases hE e he with h|h
      · exact False.elim (hs ⟨e,he,h⟩)
      · exact h
    have hh := (rim_word_bound (2*p+r) l hR).2
    rw [hprod] at hh
    have hd := witness_displacement_lower p r (by omega) hr
    have ht : 2*p*p+r ≤ 2*l.length := hd.trans hh
    have hm : 3*p≤p*p := Nat.mul_le_mul_right p hp
    have hlen : p*p+r≤l.length := by
      have h : 2*(p*p)+r≤2*l.length := by simpa [mul_assoc] using ht
      omega
    omega

theorem wheel_global_lower (p r : ℕ) (hp : 3≤p) (hr : r≤1) (k : ℕ)
    (h : GodLE (wheelAdj (2*p+r)) k) : 3*p+r≤k := by
  let σ := witness p r (by omega) hr
  obtain ⟨l,hk,hE,hp'⟩ := h σ⁻¹
  change σ⁻¹ * permWord l = 1 at hp'
  have hprod : permWord l = σ := by
    calc
      permWord l = σ * (σ⁻¹ * permWord l) := by simp
      _ = σ := by rw [hp'];simp
  exact (wheel_word_lower p r hp hr l hE hprod).trans hk

theorem wheel_star_equiv (p r : ℕ) (hp : 3≤p) (hr : r≤1) (k : ℕ) :
    GodLE (wheelAdj (2*p+r)) k ↔ GodLE (starAdj (2*p+r)) k := by
  constructor
  · intro h σ
    have hl := wheel_global_lower p r hp hr k h
    have hu := star_global_bound (2*p+r) σ
    apply sortable_mono hu
    omega
  · intro h σ
    obtain ⟨l,hk,he,hp'⟩ := h σ
    exact ⟨l,hk,fun e he' => Or.inl (he e he'),hp'⟩

end Boundless.Problems.Curated.WheelStarTransposition

theorem BR.solution : Boundless.Problems.Curated.WheelStarTransposition.Goal := by
  refine ⟨6,?_⟩
  intro n hn k
  let p := n/2
  let r := n%2
  have h : n=2*p+r := by dsimp [p,r];omega
  have hp : 3≤p := by dsimp [p];omega
  have hr : r≤1 := by dsimp [r];omega
  rw [h]
  exact Boundless.Problems.Curated.WheelStarTransposition.wheel_star_equiv p r hp hr k
