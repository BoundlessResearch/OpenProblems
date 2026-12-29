import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.BaseImports
import ComparatorSolution.NatTools

section
-- Rows

open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev Word := Fin 11 → Fin 4
variable {C : Finset Word}

theorem lower (h : IsArmstrong C) : 11 ≤ C.card := by
  classical
  let p : Finset Word → Finset (Fin 11) :=
    fun R => univ.filter fun i => ∀ u ∈ R, ∀ v ∈ R, u i = v i
  have incl : powersetCard 2 (univ : Finset (Fin 11)) ⊆ (powersetCard 2 C).image p := by
    intro T ht
    obtain ⟨u,hu,v,hv,ne,rfl⟩ := h.2 T (mem_powersetCard.mp ht).2
    refine mem_image.mpr ⟨{u,v},mem_powersetCard.mpr ⟨by intro w hw; simp only [mem_insert,mem_singleton] at hw; rcases hw with rfl|rfl <;> assumption,by simp [ne]⟩,?_⟩
    ext i
    simp [p,agree]
    grind
  have a := (card_le_card incl).trans card_image_le
  rw [card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin] at a
  by_contra! m
  have r := a.trans (Nat.choose_le_choose 2 (show C.card ≤ 10 by omega))
  exact (by decide : ¬Nat.choose 11 2 ≤ Nat.choose 10 2) r

def count (C : Finset Word) (i : Fin 11) (b : Fin 4) := (C.filter fun u => u i = b).card

theorem line (C : Finset Word) (i : Fin 11) :
    ∑ u ∈ C, ∑ v ∈ C, (if u i = v i then 1 else 0 : ℕ) =
    ∑ b : Fin 4, (count C i b)^2 := by
  have H : ∀ u ∈ C, u i ∈ (univ : Finset (Fin 4)) := by simp
  rw [← sum_fiberwise_of_maps_to H]
  refine sum_congr rfl ?_
  intro b _
  rw [sq]
  unfold count
  conv => rhs; lhs; rw [card_eq_sum_ones]
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro u hu
  rw [(mem_filter.mp hu).2,one_mul]
  simp [eq_comm, sum_boole]

theorem total (C : Finset Word) (i : Fin 11) :
    ∑ b : Fin 4, count C i b = C.card := by
  have H : ∀ u ∈ C, u i ∈ (univ : Finset (Fin 4)) := by simp
  simpa [count] using sum_fiberwise_of_maps_to H (fun _ => (1 : ℕ))

def pairs (C : Finset Word) := ∑ u ∈ C, ∑ v ∈ C, (agree u v).card
theorem identity (C : Finset Word) :
    pairs C = ∑ i : Fin 11, ∑ b : Fin 4, (count C i b)^2 := by
  simp_rw [← line]
  rw [sum_comm]
  unfold pairs
  apply sum_congr rfl
  intro u _
  rw [sum_comm (s := univ)]
  simp [agree, sum_boole]

theorem upper (h : IsArmstrong C) : pairs C ≤ C.card * (2*C.card+9) := by
  classical
  unfold pairs
  calc
    _ ≤ ∑ u ∈ C, ∑ v ∈ C, (2 + if v = u then 9 else 0) := by
      refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
      by_cases e : v = u
      · subst v
        simp [agree]
      · simpa [e] using h.1 u hu v hv (Ne.symm e)
    _ = _ := by
      rw [← Nat.nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl ?_
      intro u hu
      simp [sum_add_distrib,hu,mul_comm]

theorem size (h : IsArmstrong C) : C.card = 11 ∨ C.card = 12 := by
  have a : 11 * C.card^2 ≤ 4 * pairs C := by
    rw [identity,mul_sum]
    have b : ∀ i : Fin 11, C.card^2 ≤ 4 * ∑ j : Fin 4, (count C i j)^2 := by
      intro i
      simpa [total] using sq_sum_le_card_mul_sum_sq (s := univ) (f := count C i)
    simpa using sum_le_sum (s := univ) (fun i _ => b i)
  have m := lower h
  by_contra! e
  have k : 13 ≤ C.card := by omega
  nlinarith [upper h]
theorem step (x : ℕ) : 5*x ≤ x^2+6 := by
  by_cases e : x ≤ 2
  · nlinarith
  · have f : 3 ≤ x := by omega
    nlinarith

theorem tight (h : IsArmstrong C) : pairs C = C.card * (2*C.card+9) := by
  have a : 11 * (5*C.card) ≤ pairs C + 264 := by
    rw [identity]
    have b : ∀ i : Fin 11, 5*C.card ≤ (∑ j : Fin 4, (count C i j)^2) + 24 := by
      intro i
      have e := sum_le_sum (s := univ) (fun j _ => step (count C i j))
      simpa [← mul_sum, total, sum_add_distrib] using e
    simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => b i)
  apply le_antisymm (upper h)
  rcases size h with k|k <;> rw [k] at a ⊢ <;> omega

theorem exactly (h : IsArmstrong C) (u : Word) (hu : u ∈ C) (v : Word) (hv : v ∈ C)
    (hne : u ≠ v) : (agree u v).card = 2 := by
  classical
  let f (x y : Word) : ℕ := 2 + if y = x then 9 else 0
  have p : ∀ x ∈ C, ∀ y ∈ C, (agree x y).card ≤ f x y := by
    intro x hx y hy
    by_cases e : y = x
    · subst y
      simp [f,agree]
    · simpa [f,e] using h.1 x hx y hy (Ne.symm e)
  have e : pairs C = ∑ x ∈ C, ∑ y ∈ C, f x y := by
    rw [tight h, ← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl ?_
    intro x hx
    simp [f,sum_add_distrib,hx,mul_comm]
  have q := (sum_eq_sum_iff_of_le (fun x hx => sum_le_sum (p x hx))).mp e u hu
  simpa [f,Ne.symm hne] using (sum_eq_sum_iff_of_le (p u hu)).mp q v hv

theorem balanced (h : IsArmstrong C) (i : Fin 11) (b : Fin 4) :
    count C i b = 2 ∨ count C i b = 3 := by
  have e : (∑ j : Fin 11, ∑ a : Fin 4, 5*count C j a) =
      ∑ j : Fin 11, ∑ a : Fin 4, ((count C j a)^2+6) := by
    simp only [← mul_sum,total,sum_add_distrib]
    rw [← identity, tight h]
    rcases size h with k|k <;> norm_num [k]
  have q := (sum_eq_sum_iff_of_le (fun j _ => sum_le_sum (fun a _ =>
    step (count C j a)))).mp e i (mem_univ _)
  have a := (sum_eq_sum_iff_of_le (fun t _ => step (count C i t))).mp q b (mem_univ _)
  by_contra! k
  have z : count C i b ≤ 1 ∨ 4 ≤ count C i b := by omega
  rcases z with l|l <;> nlinarith
theorem lift (h : IsArmstrong C) (m : C.card = 11) :
    ∃ D : Finset Word, IsArmstrong D ∧ D.card = 12 := by
  classical
  have small : ∀ i : Fin 11, ∃ b : Fin 4, count C i b = 2 := by
    intro i
    by_contra! e
    have r := total C i
    have all : ∀ b, count C i b = 3 := fun b => (balanced h i b).resolve_left (e b)
    simp [all,m] at r
  choose v hv using small
  have val : ∀ i b, count C i b + (if v i = b then 1 else 0) = 3 := by
    intro i b
    by_cases eb : v i = b
    · subst b
      simp [hv]
    have alt : count C i b ≠ 2 := by
      intro eq
      have g : ∀ a : Fin 4, count C i a + (if v i = a then 1 else 0) +
          (if b = a then 1 else 0) ≤ 3 := by
        intro a
        by_cases e : v i = a
        · subst a
          simp [hv,Ne.symm eb]
        by_cases f : b = a
        · subst a
          simp [eq,eb]
        simp [e,f]
        rcases balanced h i a with o|o <;> omega
      have z := sum_le_sum (s := univ) (fun a _ => g a)
      simp [sum_add_distrib,total,m] at z
    simp [eb,(balanced h i b).resolve_left alt]
  have same : ∀ u ∈ C, (agree v u).card = 2 := by
    intro u hu
    have a : ∑ i, count C i (u i) = ∑ w ∈ C, (agree w u).card := by
      simp only [count,agree,card_filter]
      rw [sum_comm]
    have b : ∑ w ∈ C, (agree w u).card = 31 := by
      calc
        _ = ∑ w ∈ C, (2 + if w = u then 9 else 0) := by
          refine sum_congr rfl ?_
          intro w hw
          by_cases e : w = u
          · subst w
            simp [agree]
          · simp [exactly h w hw u hu e,e]
        _ = 31 := by simp [sum_add_distrib,hu,m]
    have r := sum_congr (s₁ := (univ : Finset (Fin 11))) rfl (fun i _ => val i (u i))
    rw [sum_add_distrib,a,b] at r
    simp [sum_boole] at r
    unfold agree
    omega
  have outside : v ∉ C := by
    intro vv
    have q := same v vv
    simp [agree] at q
  refine ⟨insert v C,⟨?_,?_⟩,by simp [outside,m]⟩
  · intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|hh <;> rcases mem_insert.mp hy with rfl|gg
    · exact False.elim (ne rfl)
    · exact le_of_eq (same y gg)
    · have e : agree x y = agree y x := by ext; simp [agree,eq_comm]
      rw [e]
      exact le_of_eq (same x hh)
    · exact h.1 x hh y gg ne
  · intro T ht
    obtain ⟨x,hx,y,hy,ne,e⟩ := h.2 T ht
    exact ⟨x,mem_insert_of_mem hx,y,mem_insert_of_mem hy,ne,e⟩

theorem reduction : Goal ↔ ∃ D : Finset Word, IsArmstrong D ∧ D.card = 12 := by
  constructor
  · rintro ⟨C,h⟩
    rcases size h with m|m
    · exact lift h m
    · exact ⟨C,h,m⟩
  · rintro ⟨C,h,_⟩
    exact ⟨C,h⟩
end Rows

end

section
-- Triples

open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows

theorem triples {C : Finset Word} (h : IsArmstrong C) (m : C.card = 12)
    (i : Fin 11) (b : Fin 4) : count C i b = 3 := by
  have le : ∀ x ∈ (univ : Finset (Fin 4)), count C i x ≤ 3 := by
    intro x _
    rcases balanced h i x with l|l <;> omega
  exact (sum_eq_sum_iff_of_le le).mp (by simp [total,m]) b (mem_univ _)

theorem normalized : Goal ↔ ∃ D : Finset Word, D.card = 12 ∧
    (∀ i b, count D i b = 3) ∧
    (∀ u ∈ D, ∀ v ∈ D, u ≠ v → (agree u v).card = 2) ∧
    ∀ T : Finset (Fin 11), T.card = 2 →
      ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ agree u v = T := by
  rw [reduction]
  constructor
  · rintro ⟨D,h,m⟩
    exact ⟨D,m,triples h m,exactly h,h.2⟩
  · rintro ⟨D,m,_,pairs,covers⟩
    exact ⟨D,⟨fun u hu v hv ne => (pairs u hu v hv ne).le,covers⟩,m⟩
end Rows

end

section
-- Edges

open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev Col := Fin 11
variable {C : Finset Word}
def edges (C : Finset Word) (i : Col) : Finset (Finset Word) :=
  univ.biUnion fun b : Fin 4 => powersetCard 2 (C.filter fun u => u i = b)

theorem edgeCount (h : IsArmstrong C) (m : C.card = 12) (i : Col) :
    (edges C i).card = 12 := by
  unfold edges
  rw [card_biUnion]
  · have hc (b : Fin 4) : (C.filter fun u => u i = b).card = 3 := triples h m i b
    simp [card_powersetCard,hc]
  · intro b _ c _ hn
    apply disjoint_left.mpr
    intro R hr hs
    obtain ⟨hb,he⟩ := mem_powersetCard.mp hr
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < R.card)
    exact hn ((mem_filter.mp (hb hu)).2.symm.trans
      (mem_filter.mp ((mem_powersetCard.mp hs).1 hu)).2)

theorem edgeIff {u v : Word} (hu : u ∈ C) (hv : v ∈ C) (ne : u ≠ v) (i : Col) :
    {u,v} ∈ edges C i ↔ i ∈ agree u v := by
  simp [edges,mem_powersetCard,ne,agree]
  constructor
  · rintro ⟨b,hb⟩
    exact (mem_filter.mp (hb (mem_insert_self _ _))).2.trans
      (mem_filter.mp (hb (mem_insert_of_mem (mem_singleton_self _)))).2.symm
  · intro e
    refine ⟨v i,?_⟩
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl <;> simp [*]

theorem incidence (h : IsArmstrong C) {i : Col} {R : Finset Word} (hr : R ∈ edges C i) :
    (univ.filter fun j : Col => R ∈ edges C j).card = 2 := by
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp hr
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hb
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp sz
  have hu := (mem_filter.mp (sub (mem_insert_self _ _))).1
  have hv := (mem_filter.mp (sub (mem_insert_of_mem (mem_singleton_self _)))).1
  have e : (univ.filter fun j : Col => ({u,v} : Finset Word) ∈ edges C j) = agree u v := by
    ext j
    simp only [mem_filter,mem_univ,true_and,edgeIff hu hv ne]
  rw [e]
  exact exactly h u hu v hv ne

def overlap (C : Finset Word) (i j : Col) := ((edges C i) ∩ (edges C j)).card

theorem positive (h : IsArmstrong C) {i j : Col} (ne : i ≠ j) : 1 ≤ overlap C i j := by
  obtain ⟨u,hu,v,hv,n,e⟩ := h.2 {i,j} (by simp [ne])
  apply card_pos.mpr
  exact ⟨{u,v},mem_inter.mpr ⟨(edgeIff hu hv n i).mpr (by simp [e]),
    (edgeIff hu hv n j).mpr (by simp [e])⟩⟩

theorem rowTotal (h : IsArmstrong C) (m : C.card = 12) (i : Col) :
    ∑ j ∈ univ.erase i, overlap C i j = 12 := by
  have total : ∑ j : Col, overlap C i j = 24 := by
    have step (j : Col) : overlap C i j =
        ∑ R ∈ edges C i, if R ∈ edges C j then 1 else 0 := by
      simp [overlap]
    simp_rw [step]
    rw [sum_comm]
    have e (R) (hr : R ∈ edges C i) :
        (∑ j : Col, if R ∈ edges C j then 1 else 0) = 2 := by
      simpa using incidence h hr
    rw [sum_congr rfl e]
    simp [edgeCount h m]
  rw [← sum_erase_add _ _ (mem_univ i)] at total
  have self : overlap C i i = 12 := by simp [overlap,edgeCount h m]
  omega
end Rows

end

section
-- Double

open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
variable {C : Finset Word}

def extra (C : Finset Word) (i j : Col) := if j = i then 0 else overlap C i j - 1

theorem symmetric (C : Finset Word) (i j : Col) : extra C i j = extra C j i := by
  simp only [extra,overlap,inter_comm (edges C i) (edges C j),eq_comm (a:=j) (b:=i)]

theorem extraSum (h : IsArmstrong C) (m : C.card = 12) (i : Col) :
    ∑ j : Col, extra C i j = 2 := by
  have e (j) (hj : j ∈ univ.erase i) : overlap C i j = extra C i j + 1 := by
    have hn := (mem_erase.mp hj).1
    have hp := positive h (Ne.symm hn)
    rw [extra,ite_eq_right hn]
    omega
  have a := rowTotal h m i
  rw [sum_congr rfl e,sum_add_distrib] at a
  rw [← sum_erase_add _ _ (mem_univ i)]
  have hs : (univ.erase i).card = 10 := by simp [Col,card_erase_of_mem]
  have hd : extra C i i = 0 := by simp [extra]
  simp only [sum_const,smul_eq_mul,hs,mul_one] at a
  omega

theorem double (h : IsArmstrong C) (m : C.card = 12) :
    ∃ i j : Col, i ≠ j ∧ overlap C i j = 2 := by
  by_contra! hn
  let f (i j : Col) := if i < j then extra C i j / 2 else 0
  have half (i j : Col) (ne : i ≠ j) : extra C i j = 2*(extra C i j / 2) := by
    have hu := single_le_sum (f:=extra C i) (fun k _ => Nat.zero_le _) (mem_univ j)
    rw [extraSum h m i] at hu
    have n := hn i j ne
    unfold extra at hu ⊢
    rw [ite_eq_right (Ne.symm ne)] at hu ⊢
    omega
  have pair (i j : Col) : extra C i j = 2*f i j + 2*f j i := by
    rcases lt_trichotomy i j with a|a|a
    · simpa [f,a,not_lt.mpr a.le] using half i j a.ne
    · subst j
      simp [extra,f]
    · rw [symmetric]
      simpa [f,a,not_lt.mpr a.le] using half j i a.ne
  have tot : ∑ i : Col, ∑ j : Col, extra C i j = 22 := by simp [extraSum h m,Col]
  simp_rw [pair,sum_add_distrib,← mul_sum] at tot
  rw [sum_comm (f:=fun i j => f j i)] at tot
  omega
end Rows

end

section
-- Anchors

open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
variable {C : Finset Word}

theorem noTriple (h : IsArmstrong C) (a b c : Col) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Disjoint (edges C a ∩ edges C b) (edges C c) := by
  apply disjoint_left.mpr
  intro R hr hs
  obtain ⟨ha,hb⟩ := mem_inter.mp hr
  have sub : ({a,b,c} : Finset Col) ⊆ univ.filter fun j => R ∈ edges C j := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [*]
  have z := card_le_card sub
  rw [incidence h ha] at z
  simp [ab,ac,bc] at z

theorem rest (h : IsArmstrong C) (m : C.card = 12) {a b : Col}
    (ab : a ≠ b) (db : overlap C a b = 2) :
    ∑ j ∈ (univ.erase a).erase b, extra C a j = 1 := by
  have q := extraSum h m a
  rw [← sum_erase_add _ _ (mem_univ a),← sum_erase_add _ _
    (mem_erase.mpr ⟨ab.symm,mem_univ b⟩)] at q
  have z : extra C a a = 0 := by simp [extra]
  have o : extra C a b = 1 := by simp [extra,ab.symm,db]
  omega

theorem anchors (h : IsArmstrong C) (m : C.card = 12) :
    ∃ a b c : Col, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ overlap C a b = 2 ∧ overlap C a c = 2 ∧
      overlap C b c ≤ 2 ∧ Disjoint (edges C a ∩ edges C b) (edges C c) ∧
      ∀ j : Col, j ≠ a → j ≠ b → j ≠ c →
        overlap C a j = 1 ∧ overlap C b j + overlap C b c ≤ 3 ∧
          overlap C c j + overlap C c b ≤ 3 := by
  obtain ⟨a,b,ab,db⟩ := double h m
  have er := rest h m ab db
  obtain ⟨c,hc,nc⟩ := exists_ne_zero_of_sum_ne_zero (by rw [er]; decide :
    ∑ j ∈ (univ.erase a).erase b, extra C a j ≠ 0)
  obtain ⟨cb,hca⟩ := mem_erase.mp hc
  have ca := (mem_erase.mp hca).1
  have ec := single_le_sum (f:=extra C a) (fun j _ => Nat.zero_le _) hc
  rw [er] at ec
  have dc : overlap C a c = 2 := by
    rw [extra,ite_eq_right ca] at nc ec
    omega
  have sym (i j : Col) : overlap C i j = overlap C j i := by rw [overlap,inter_comm,overlap]
  have bound (u v : Col) (ua : u ≠ a) (du : overlap C a u = 2) (va : v ≠ a) (vu : v ≠ u) :
      overlap C u v ≤ 2 ∧ ∀ j, j ≠ a → j ≠ u → j ≠ v → overlap C u j + overlap C u v ≤ 3 := by
    have e := rest h m ua ((sym u a).trans du)
    have mem : v ∈ (univ.erase u).erase a := by simp [va,vu]
    rw [← sum_erase_add _ _ mem,extra,ite_eq_right vu] at e
    refine ⟨by omega,?_⟩
    intro j ja ju jv
    have lim := single_le_sum (f:=extra C u) (fun k _ => Nat.zero_le _)
      (show j ∈ ((univ.erase u).erase a).erase v by simp [ja,ju,jv])
    rw [extra,ite_eq_right ju] at lim
    omega
  obtain ⟨le,lb⟩ := bound b c ab.symm db ca cb
  have lc := (bound c b ca dc ab.symm cb.symm).2
  refine ⟨a,b,c,ab,ca.symm,cb.symm,db,dc,le,noTriple h a b c ab ca.symm cb.symm,?_⟩
  intro j ja jb jc
  refine ⟨?_,lb j ja jb jc,lc j ja jc jb⟩
  rw [← sum_erase_add _ _ hc] at er
  have lim := single_le_sum (f:=extra C a) (fun k _ => Nat.zero_le _)
    (show j ∈ ((univ.erase a).erase b).erase c by simp [ja,jb,jc])
  rw [extra,ite_eq_right ja] at lim
  have pos := positive h ja.symm
  omega
end Rows

end

section
-- Root

open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
variable {C : Finset Word}

def forkAt (C : Finset Word) (i j k : Col) :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ overlap C i j = 2 ∧ overlap C i k = 2

theorem budget (h : IsArmstrong C) (m : C.card = 12) (i : Col) (S : Finset Col) :
    (∑ j ∈ S, extra C i j) ≤ 2 := by
  rw [← extraSum h m i]
  exact sum_le_sum_of_subset (subset_univ S)

theorem extremal (g : Goal) (rank : Finset Word → Col → Col → Col → ℕ) :
    ∃ C : Finset Word, IsArmstrong C ∧ C.card = 12 ∧
      ∃ a b d, forkAt C a b d ∧
      (∀ i j k, forkAt C i j k → rank C a b d ≤ rank C i j k) ∧
      (∀ j : Col, j ≠ a → j ≠ b → j ≠ d →
        overlap C a j = 1 ∧
        (overlap C b j = 2 → rank C a b d ≤ rank C b a j) ∧
        (overlap C d j = 2 → rank C a b d ≤ rank C d a j)) := by
  classical
  obtain ⟨C,h,m⟩ := reduction.mp g
  obtain ⟨a,b,c,ab,ac,bc,u,v,_⟩ := anchors h m
  let P := fun n => ∃ i j k, forkAt C i j k ∧ rank C i j k = n
  have hp : ∃ n, P n := ⟨_,a,b,c,⟨ab,ac,bc,u,v⟩,rfl⟩
  obtain ⟨x,y,z,f,e⟩ := Nat.find_spec hp
  have least (i j k) (t : forkAt C i j k) : rank C x y z ≤ rank C i j k := by
    rw [e]
    exact Nat.find_min' hp ⟨i,j,k,t,rfl⟩
  refine ⟨C,h,m,x,y,z,f,least,?_⟩
  obtain ⟨xy,xz,yz,s,t⟩ := f
  intro j jx jy jz
  have bd := budget h m x {y,z,j}
  have a1 : extra C x y = 1 := by simp [extra,xy.symm,s]
  have a2 : extra C x z = 1 := by simp [extra,xz.symm,t]
  simp [yz,jy.symm,jz.symm,a1,a2] at bd
  have pos := positive h jx.symm
  rw [extra,ite_eq_right jx] at bd
  have symm (i k) : overlap C i k = overlap C k i := by rw [overlap,inter_comm,overlap]
  exact ⟨by omega, fun d => least y x j ⟨xy.symm,jy.symm,jx.symm,(symm y x).trans s,d⟩,
    fun d => least z x j ⟨xz.symm,jz.symm,jx.symm,(symm z x).trans t,d⟩⟩

theorem window (h : IsArmstrong C) (m : C.card = 12) (i : Col) (S : Finset Col)
    (j : Col) (hj : j ∈ S) (L H : Col → ℕ)
    (lo : ∀ k ∈ S.erase j, L k ≤ extra C i k)
    (hi : ∀ k ∈ S.erase j, extra C i k ≤ H k) :
    (∑ k ∈ Sᶜ, extra C i k) + extra C i j + (∑ k ∈ S.erase j, L k) ≤ 2 ∧
    2 ≤ (∑ k ∈ Sᶜ, extra C i k) + extra C i j + (∑ k ∈ S.erase j, H k) := by
  have e := sum_add_sum_compl S (extra C i)
  rw [extraSum h m, ← sum_erase_add S _ hj] at e
  have l := sum_le_sum lo
  have u := sum_le_sum hi
  omega

theorem available (h : IsArmstrong C) (m : C.card = 12) (i : Col)
    (S : Finset Col) (j : Col) (hj : j ∉ S) (ne : i ≠ j) :
    (∑ k ∈ S, extra C i k) + overlap C i j ≤ 3 := by
  have w := budget h m i (insert j S)
  rw [sum_insert hj,extra,ite_eq_right ne.symm] at w
  omega

theorem needsNeighbor (h : IsArmstrong C) (m : C.card = 12) (x y z : Col)
    (f : forkAt C x y z) (low : overlap C y z = 1) :
    ∃ j, j ≠ x ∧ j ≠ y ∧ j ≠ z ∧ forkAt C y x j := by
  obtain ⟨xy,_,yz,d,_⟩ := f
  have u : overlap C y x = 2 := by rw [overlap, inter_comm];exact d
  have k := rest h m xy.symm u
  obtain ⟨j,hj,n⟩ := exists_ne_zero_of_sum_ne_zero (by rw [k]; decide :
    ∑ j ∈ (univ.erase y).erase x, extra C y j ≠ 0)
  have jx := (mem_erase.mp hj).1
  have jy := (mem_erase.mp (mem_erase.mp hj).2).1
  have pos := single_le_sum (f:=extra C y) (fun _ _ => Nat.zero_le _) hj
  rw [k] at pos
  rw [extra,ite_eq_right jy] at n pos
  have v : overlap C y j = 2 := by omega
  have jz : j ≠ z := by rintro rfl; omega
  exact ⟨j,jx,jy,jz,xy.symm,jy.symm,jx.symm,u,v⟩
end Rows

end

section
-- Third
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
variable {C : Finset Word}

theorem twoDebits (h : IsArmstrong C) (m : C.card = 12) (S : Finset Col)
    (i j k : Col) (nj : j ∉ S) (nk : k ∉ S) (jk : j ≠ k) :
    (∑ x ∈ S, extra C i x) + extra C i j + extra C i k ≤ 2 := by
  have v := budget h m i (insert j (insert k S))
  rw [sum_insert (by simp [jk,nj]),sum_insert nk] at v
  omega

theorem threeWindow (h : IsArmstrong C) (m : C.card = 12) (S : Finset Col)
    (a i j k : Col) (ni : i ∉ S) (nj : j ∉ S) (nk : k ∉ S)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (L H : Col → ℕ)
    (l : ∀ x ∈ (insert i (insert j (insert k S)))ᶜ, L x ≤ extra C a x)
    (u : ∀ x ∈ (insert i (insert j (insert k S)))ᶜ, extra C a x ≤ H x) :
    let R := (insert i (insert j (insert k S)))ᶜ
    let v := (∑ x ∈ S, extra C a x) + extra C a i + extra C a j + extra C a k
    v + (∑ x ∈ R, L x) ≤ 2 ∧ 2 ≤ v + (∑ x ∈ R, H x) := by
  dsimp only
  have z := sum_add_sum_compl (insert i (insert j (insert k S))) (extra C a)
  rw [extraSum h m,sum_insert (by simp [ij,ik,ni]),sum_insert (by simp [jk,nj]),
    sum_insert nk] at z
  have := sum_le_sum l
  have up := sum_le_sum u
  omega

def pairOK (C : Finset Word) (S : Finset Col) (i j : Col) :=
  1 ≤ overlap C i j ∧ ∀ x ∈ S, Disjoint (edges C i ∩ edges C j) (edges C x)

theorem meetFree (h : IsArmstrong C) (S : Finset Col) (i j : Col)
    (ni : i ∉ S) (nj : j ∉ S) (ij : i ≠ j) : pairOK C S i j := by
  refine ⟨positive h ij, fun x hx => noTriple h i j x ij ?_ ?_⟩
  · exact fun e => ni (e.symm ▸ hx)
  · exact fun e => nj (e.symm ▸ hx)

theorem thirdSupport (h : IsArmstrong C) (m : C.card = 12) (S : Finset Col)
    (i j k : Col) (ni : i ∉ S) (nj : j ∉ S) (nk : k ∉ S)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (F : Col → Finset (Finset (Finset Word))) (fk : edges C k ∈ F k) :
    ∃ w ∈ F k, w = edges C k ∧ Disjoint (edges C i ∩ edges C j) w ∧
    pairOK C S i j ∧ pairOK C S i k ∧ pairOK C S j k ∧
    (∑ x ∈ S, extra C i x) + extra C i j + extra C i k ≤ 2 ∧
    (∑ x ∈ S, extra C j x) + extra C j i + extra C j k ≤ 2 ∧
    (∑ x ∈ S, extra C k x) + extra C k i + extra C k j ≤ 2 := by
  exact ⟨_,fk,rfl,noTriple h i j k ij ik jk,meetFree h S i j ni nj ij,
    meetFree h S i k ni nk ik,meetFree h S j k nj nk jk,
    twoDebits h m S i j k nj nk jk,twoDebits h m S j i k ni nk ik,
    twoDebits h m S k i j ni nj ij⟩
end Rows

end

section
-- Preserve
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
variable {C : Finset Word}

abbrev Block := Finset (Finset Word)
abbrev Links := Col → Col → Block → Block → Prop

def live (C : Finset Word) (R : Links) :=
  ∀ i j, i ≠ j → R i j (edges C i) (edges C j)

def covers (C : Finset Word) (T : Col → Block → Prop) :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
    ∃ i j : Col, i ≠ j ∧
      (∃ X, T i X ∧ ({u,v} : Finset Word) ∈ X) ∧
      (∃ Y, T j Y ∧ ({u,v} : Finset Word) ∈ Y)

theorem twiceNecessary (h : IsArmstrong C) (T : Col → Block → Prop)
    (t : ∀ k, T k (edges C k)) : covers C T := by
  intro u hu v hv n
  obtain ⟨i,j,ij,e⟩ := card_eq_two.mp (exactly h u hu v hv n)
  refine ⟨i,j,ij,⟨_,t i,(edgeIff hu hv n i).mpr ?_⟩,⟨_,t j,(edgeIff hu hv n j).mpr ?_⟩⟩
  · simp [e]
  · simp [e]

abbrev Test := Col → Col → Col → Block → Block → Block → Prop

def soundTest (C : Finset Word) (F : Test) :=
  ∀ i j k, i ≠ j → k ≠ i → k ≠ j → F i j k (edges C i) (edges C j) (edges C k)

def supported (F : Test) (R : Links) (i j : Col) (X Y : Block)
    (k : Col) (W : Block) :=
  (k = i → W = X) ∧ (k = j → W = Y) ∧
  (k ≠ i → k ≠ j → R i k X W ∧ R j k Y W ∧ Disjoint (X ∩ Y) W ∧
    F i j k X Y W)

theorem retained (h : IsArmstrong C) (F : Test) (f : soundTest C F) (R : Links) (r : live C R) (i j : Col)
    (ij : i ≠ j) :
    covers C (supported F R i j (edges C i) (edges C j)) := by
  apply twiceNecessary h
  intro k
  refine ⟨fun e => by rw [e],fun e => by rw [e],fun ki kj => ?_⟩
  exact ⟨r i k ki.symm,r j k kj.symm,noTriple h i j k ij ki.symm kj.symm,
    f i j k ij ki kj⟩

theorem repeated (h : IsArmstrong C) (F : ℕ → Test) (f : ∀ n, soundTest C (F n)) (R : ℕ → Links) (start : live C (R 0))
    (step : ∀ n i j X Y, i ≠ j → R n i j X Y →
      covers C (supported (F n) (R n) i j X Y) → R (n+1) i j X Y) :
    ∀ n, live C (R n) := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih =>
    intro i j ij
    exact step n i j _ _ ij (ih i j ij) (retained h _ (f n) _ ih i j ij)
theorem emptyPair (R : Links) (i j : Col) (ij : i ≠ j)
    (empty : ∀ X Y, ¬R i j X Y) : ¬live C R := by
  exact fun r => empty _ _ (r i j ij)
end Rows

end

section
-- Filter
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev Board := Col → Block
abbrev Domains := Col → Finset Block
variable {C : Finset Word}

def fitB (S : Finset Col) (b : Board) : Bool :=
  decide (∀ i ∈ S,
    (∑ j ∈ S, if j = i then 0 else (b i ∩ b j).card - 1) ≤ 2 ∧
    ∀ j ∈ S, i ≠ j → 1 ≤ (b i ∩ b j).card ∧
    ∀ k ∈ S, i ≠ k → j ≠ k → ((b i ∩ b j) ∩ b k) = ∅)

theorem fitTrue (h : IsArmstrong C) (m : C.card = 12) (S : Finset Col)
    {b : Board} (e : ∀ i ∈ S, b i = edges C i) : fitB S b = true := by
  unfold fitB
  apply decide_eq_true
  intro i hi
  rw [e i hi]
  constructor
  · refine le_trans (le_of_eq ?_) (budget h m i S)
    apply sum_congr rfl
    intro j hj
    rw [e j hj]
    rfl
  intro j hj ij
  rw [e j hj]
  refine ⟨positive h ij,?_⟩
  intro k hk ik jk
  rw [e k hk]
  exact disjoint_iff_inter_eq_empty.mp (noTriple h i j k ij ik jk)

theorem putTrue {S : Finset Col} {b : Board} (e : ∀ i ∈ S, b i = edges C i)
    (k : Col) : ∀ i ∈ insert k S, Function.update b k (edges C k) i = edges C i := by
  intro i hi
  by_cases eq : i = k
  · subst i; simp
  rw [Function.update_of_ne eq]
  exact e i ((mem_insert.mp hi).resolve_left eq)

def prune (S : Finset Col) (b : Board) (D : Domains) (k : Col) : Domains :=
  if k ∈ S then D else Function.update D k ((D k).filter fun X =>
    fitB (insert k S) (Function.update b k X) = true ∧
    ∀ j ∈ (insert k S)ᶜ, ∃ Y ∈ D j,
      fitB (insert j (insert k S)) (Function.update (Function.update b k X) j Y) = true)

def containsDesign (C : Finset Word) (D : Domains) := ∀ i, edges C i ∈ D i

theorem keeps (h : IsArmstrong C) (m : C.card = 12) (S : Finset Col)
    (b : Board) (e : ∀ i ∈ S, b i = edges C i) (D : Domains) (r : containsDesign C D)
    (k : Col) : containsDesign C (prune S b D k) := by
  unfold prune
  split
  · exact r
  intro i
  by_cases eq : i = k
  · subst i
    rw [Function.update_self,mem_filter]
    have step := putTrue e k
    exact ⟨r k,fitTrue h m _ step,fun j _ => ⟨_,r j,fitTrue h m _ (putTrue step j)⟩⟩
  rw [Function.update_of_ne eq]
  exact r i

def twiceB (C : Finset Word) (D : Domains) : Bool :=
  decide (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
    2 ≤ (univ.filter fun i : Col => ∃ X ∈ D i, ({u,v} : Finset Word) ∈ X).card)

theorem passTwice (h : IsArmstrong C) (D : Domains) (r : containsDesign C D) :
    twiceB C D = true := by
  unfold twiceB
  apply decide_eq_true
  intro u hu v hv n
  rw [← exactly h u hu v hv n]
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,_,r i,(edgeIff hu hv n i).mpr hi⟩

def survives (C : Finset Word) (S : Finset Col) (b : Board) (D : Domains)
    (ks : List Col) : Bool :=
  let T := ks.foldl (prune S b) D
  twiceB C T && decide (∀ i : Col, (T i).Nonempty)

theorem survivesTrue (h : IsArmstrong C) (m : C.card = 12) (S : Finset Col)
    (b : Board) (e : ∀ i ∈ S, b i = edges C i) (D : Domains) (r : containsDesign C D)
    (ks : List Col) : survives C S b D ks = true := by
  have pres : containsDesign C (ks.foldl (prune S b) D) := by
    induction ks generalizing D with
    | nil => exact r
    | cons k ks ih => exact ih _ (keeps h m S b e D r k)
  exact Bool.and_eq_true_iff.mpr ⟨passTwice h _ pres,decide_eq_true (fun i => ⟨_,pres i⟩)⟩

def fixTwo (D : Domains) (i j : Col) (X Y : Block) : Domains :=
  Function.update (Function.update D i {X}) j {Y}

theorem singletonTrue (D : Domains) (r : containsDesign C D) (i : Col) :
    containsDesign C (Function.update D i {edges C i}) := by
  intro k
  by_cases e : k = i
  · subst k; simp
  rw [Function.update_of_ne e]
  exact r k

def pairB (C : Finset Word) (S : Finset Col) (b : Board) (D : Domains)
    (i j : Col) (ks : List Col) : Bool :=
  decide (∃ X ∈ D i, ∃ Y ∈ D j,
    let S' := insert j (insert i S)
    let b' := Function.update (Function.update b i X) j Y
    fitB S' b' = true ∧ survives C S' b' (fixTwo D i j X Y) ks = true)

theorem pairTrue (h : IsArmstrong C) (m : C.card = 12) (S : Finset Col)
    (b : Board) (e : ∀ i ∈ S, b i = edges C i) (D : Domains) (r : containsDesign C D)
    (i j : Col) (ks : List Col) : pairB C S b D i j ks = true := by
  unfold pairB
  apply decide_eq_true
  have p := putTrue (putTrue e i) j
  have q := singletonTrue _ (singletonTrue _ r i) j
  exact ⟨_,r i,_,r j,fitTrue h m _ p,survivesTrue h m _ _ p _ q ks⟩

theorem branchBarrier (g : Goal) :
    ∃ C : Finset Word, C.card = 12 ∧ IsArmstrong C ∧
      ∃ a b d, forkAt C a b d ∧
      ∀ (z : Board) (_ : ∀ i ∈ ({a,b,d} : Finset Col), z i = edges C i)
        (D : Domains) (_ : containsDesign C D) (i j : Col) (ks : List Col),
        pairB C {a,b,d} z D i j ks = true := by
  obtain ⟨C,h,m⟩ := reduction.mp g
  obtain ⟨a,b,d,ab,ad,bd,s,t,_⟩ := anchors h m
  exact ⟨C,m,h,a,b,d,⟨ab,ad,bd,s,t⟩,fun z e D r => pairTrue h m _ z e D r⟩

def vacancy (C : Finset Word) (a b d : Col) := edges C a \ (edges C b ∪ edges C d)

theorem slot (h : IsArmstrong C) (a b d : Col) (R : Finset Word)
    (v : R ∈ vacancy C a b d) :
    ∃! j, j ≠ a ∧ j ≠ b ∧ j ≠ d ∧ R ∈ edges C j := by
  obtain ⟨ra,nb⟩ := mem_sdiff.mp v
  have other : ((univ.filter fun i => R ∈ edges C i).erase a).card = 1 := by
    rw [card_erase_of_mem (show a ∈ univ.filter (fun i => R ∈ edges C i) from mem_filter.mpr ⟨mem_univ _,ra⟩),incidence h ra]
  obtain ⟨j,eq⟩ := card_eq_one.mp other
  have hj := mem_erase.mp (eq.symm ▸ mem_singleton_self j :
    j ∈ (univ.filter fun i => R ∈ edges C i).erase a)
  have rj := (mem_filter.mp hj.2).2
  refine ⟨j,⟨hj.1,?_,?_,rj⟩,?_⟩
  · rintro rfl; exact nb (mem_union_left _ rj)
  · rintro rfl; exact nb (mem_union_right _ rj)
  · rintro k ⟨ka,_,_,rk⟩
    have t : k ∈ (univ.filter fun i => R ∈ edges C i).erase a := mem_erase.mpr ⟨ka,mem_filter.mpr ⟨mem_univ _,rk⟩⟩
    rw [eq] at t
    exact mem_singleton.mp t

theorem distinctSlots (a j : Col) (e : overlap C a j = 1)
    {R T : Finset Word} (ra : R ∈ edges C a) (ta : T ∈ edges C a)
    (rj : R ∈ edges C j) (tj : T ∈ edges C j) : R = T := by
  obtain ⟨x,hx⟩ := card_eq_one.mp e
  have p := mem_inter.mpr ⟨ra,rj⟩
  have q := mem_inter.mpr ⟨ta,tj⟩
  rw [hx,mem_singleton] at p q
  exact p.trans q.symm
end Rows

end

section
-- Number
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev Index := Fin 12
abbrev Label := Index → Fin 4
def first : Label := fun i => ⟨i.val / 3,by omega⟩
def place (i : Index) : Fin 3 := ⟨i.val % 3,by omega⟩
def eqPairs (f : Label) : Finset (Finset Index) :=
  univ.biUnion fun y => powersetCard 2 (univ.filter fun i => f i = y)
def meet (f g : Label) := (eqPairs f ∩ eqPairs g).card

variable {C : Finset Word}

theorem number (h : IsArmstrong C) (m : C.card = 12) (a : Col) :
    ∃ r : Index ↪ Word, univ.image r = C ∧ ∀ i, r i a = first i := by
  let e (b : Fin 4) := (Finset.equivFinOfCardEq (show (C.filter fun w => w a = b).card = 3
    from triples h m a b)).symm
  let f (b : Fin 4) (x : Fin 3) : Word := (e b x).val
  have good (b : Fin 4) (x : Fin 3) : f b x ∈ C ∧ f b x a = b :=
    mem_filter.mp (e b x).property
  let r := fun i : Index => f (first i) (place i)
  have inj : Function.Injective r := by
    intro i j hij
    have b : first i = first j :=
      (good _ _).2.symm.trans ((congrFun hij a).trans (good _ _).2)
    change f (first i) (place i) = f (first j) (place j) at hij
    rw [b] at hij
    have t : place i = place j := (e _).injective (Subtype.ext hij)
    have u := congrArg Fin.val b
    have v := congrArg Fin.val t
    simp only [first,place] at u v
    exact Fin.ext (by omega)
  refine ⟨⟨r,inj⟩,?_,fun i => (good _ _).2⟩
  change univ.image r = C
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact (good _ _).1
  · rw [card_image_of_injective _ inj,m];simp [Index]

theorem imageFiber (r : Index ↪ Word) (hr : univ.image r = C) (a : Col) (y : Fin 4) :
    C.filter (fun w => w a = y) = (univ.filter fun i => r i a = y).map r := by
  rw [← hr,filter_image,map_eq_image]

theorem transportPairs (r : Index ↪ Word) (hr : univ.image r = C) (a : Col) :
    edges C a = (eqPairs fun i => r i a).map (mapEmbedding r).toEmbedding := by
  ext R
  simp only [edges,eqPairs,mem_biUnion,mem_univ,true_and,imageFiber r hr,powersetCard_map,mem_map]
  constructor
  · rintro ⟨y,T,h,e⟩
    exact ⟨T,⟨y,h⟩,e⟩
  · rintro ⟨T,⟨y,h⟩,e⟩
    exact ⟨y,T,h,e⟩

theorem transportMeet (r : Index ↪ Word) (hr : univ.image r = C) (a b : Col) :
    overlap C a b = meet (fun i => r i a) (fun i => r i b) := by
  rw [overlap,transportPairs r hr,transportPairs r hr,← map_inter,card_map]
  rfl

def goodTable (f : Col → Label) :=
  (∀ i y, (univ.filter fun r => f i r = y).card = 3) ∧
  (∀ r s : Index, r ≠ s → (univ.filter fun i => f i r = f i s).card = 2) ∧
  (∀ i j : Col, i ≠ j → 1 ≤ meet (f i) (f j))

theorem toTable (h : IsArmstrong C) (m : C.card = 12)
    (r : Index ↪ Word) (hr : univ.image r = C) :
    goodTable (fun i k => r k i) := by
  refine ⟨?_,fun i j n => exactly h _ (hr ▸ mem_image_of_mem r (mem_univ i))
    _ (hr ▸ mem_image_of_mem r (mem_univ j)) (r.injective.ne n),?_⟩
  · intro i y
    have z := triples h m i y
    rw [Rows.count,imageFiber r hr,card_map] at z
    exact z
  · intro i j n
    rw [← transportMeet r hr]
    exact positive h n

theorem pairMeaning (f : Label) {r s : Index} (ne : r ≠ s) :
    {r,s} ∈ eqPairs f ↔ f r = f s := by
  simp [eqPairs,mem_powersetCard,ne]
  constructor
  · rintro ⟨y,h⟩
    exact (mem_filter.mp (h (mem_insert_self _ _))).2.trans
      (mem_filter.mp (h (mem_insert_of_mem (mem_singleton_self _)))).2.symm
  · intro e
    refine ⟨f s,?_⟩
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl <;> simp [*]

theorem ofTable (f : Col → Label) (h : goodTable f) : Goal := by
  let w (r : Index) : Word := fun i => f i r
  refine ⟨univ.image w,?_,?_⟩
  · intro x hx y hy n
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    obtain ⟨s,_,rfl⟩ := mem_image.mp hy
    exact (h.2.1 r s (fun e => n (congrArg w e))).le
  · intro T ht
    obtain ⟨i,j,n,rfl⟩ := card_eq_two.mp ht
    obtain ⟨R,hR⟩ := card_pos.mp (h.2.2 i j n)
    obtain ⟨p,q⟩ := mem_inter.mp hR
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp p
    obtain ⟨r,s,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hy).2
    have sz : (agree (w r) (w s)).card = 2 := h.2.1 r s ne
    refine ⟨_,mem_image_of_mem w (mem_univ r),_,mem_image_of_mem w (mem_univ s),?_,?_⟩
    · intro e
      rw [e] at sz
      simp [agree] at sz
    · symm
      apply eq_of_subset_of_card_le _ (by rw [sz];simp [n])
      intro x hx
      rcases mem_insert.mp hx with rfl|z
      · exact mem_filter.mpr ⟨mem_univ _,(pairMeaning _ ne).mp p⟩
      · rw [mem_singleton.mp z]
        exact mem_filter.mpr ⟨mem_univ _,(pairMeaning _ ne).mp q⟩

theorem numberedGoal : Goal ↔ ∃ (f : Col → Label) (a b d : Col),
    goodTable f ∧ f a = first ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
    meet first (f b) = 2 ∧ meet first (f d) = 2 ∧ meet (f b) (f d) ≤ 2 := by
  constructor
  · intro g
    obtain ⟨C,h,m⟩ := reduction.mp g
    obtain ⟨a,b,d,ab,ad,bd,x,y,z,_⟩ := anchors h m
    obtain ⟨r,hr,e⟩ := number h m a
    have fa : (fun k => r k a) = first := funext e
    rw [transportMeet r hr,fa] at x y
    rw [transportMeet r hr] at z
    exact ⟨_,a,b,d,toTable h m r hr,fa,ab,ad,bd,x,y,z⟩
  · rintro ⟨f,_,_,_,g,_⟩
    exact ofTable f g
end Rows

end

section
-- Matrix
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev Sym := Fin 4
def tab (f g : Label) (i j : Sym) :=
  ((univ.filter fun x => f x = i) ∩ (univ.filter fun x => g x = j)).card

theorem margins (f g : Label) (i : Sym) :
    ∑ j, tab f g i j = (univ.filter fun x => f x = i).card := by
  have t := sum_card_fiberwise_eq_card_filter (univ.filter fun x => f x = i) univ g
  simp only [mem_univ,filter_true] at t
  rw [← t]
  apply sum_congr rfl
  intro j _
  unfold tab
  congr 1
  ext x
  simp

theorem splitEdges (f : Label) (T : Finset (Finset Index)) :
    (eqPairs f ∩ T).card = ∑ i : Sym, ((univ.filter fun x => f x = i).powersetCard 2 ∩ T).card := by
  rw [eqPairs,biUnion_inter,card_biUnion]
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro R ri rj
  obtain ⟨sub,m⟩ := mem_powersetCard.mp (mem_inter.mp ri).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < R.card by omega)
  exact ne ((mem_filter.mp (sub hx)).2.symm.trans
    (mem_filter.mp ((mem_powersetCard.mp (mem_inter.mp rj).1).1 hx)).2)

theorem meetFormula (f g : Label) :
    meet f g = ∑ i : Sym, ∑ j : Sym, (tab f g i j).choose 2 := by
  rw [meet,splitEdges]
  apply sum_congr rfl
  intro i _
  rw [inter_comm,splitEdges]
  apply sum_congr rfl
  intro j _
  rw [← powersetCard_inter,card_powersetCard,inter_comm]
  rfl

theorem align {α : Type} [DecidableEq α] (f g : Index → α)
    (m : ∀ a, (univ.filter fun x => f x = a).card = (univ.filter fun x => g x = a).card) :
    ∃ p : Equiv.Perm Index, ∀ x, g (p x) = f x := by
  let e (a : α) := (Finset.equivFinOfCardEq (m a)).trans
    (Finset.equivFinOfCardEq (s := univ.filter fun x => g x = a) rfl).symm
  let z (a : α) (u : ↥(univ.filter fun x => f x = a)) := (e a u).val
  let u (x : Index) : ↥(univ.filter fun y => f y = f x) := ⟨x,by simp⟩
  let p (x : Index) := z (f x) (u x)
  have eq (x : Index) : g (p x) = f x := (mem_filter.mp (e (f x) (u x)).property).2
  have inj : Function.Injective p := by
    intro x y h
    have b := (eq x).symm.trans ((congrArg g h).trans (eq y))
    have aux (a b : α) (d : a = b) (i : ↥(univ.filter fun v => f v = a))
        (j : ↥(univ.filter fun v => f v = b)) (hij : z a i = z b j) : i.val = j.val := by
      subst b
      exact congrArg Subtype.val ((e _).injective (Subtype.ext hij))
    exact aux _ _ b (u x) (u y) h
  exact ⟨Equiv.ofBijective p inj.bijective_of_finite,eq⟩

theorem pairAlign (f g a b : Label) (h : ∀ i j, tab f g i j = tab a b i j) :
    ∃ p : Equiv.Perm Index, ∀ x, a (p x) = f x ∧ b (p x) = g x := by
  have conv (l r : Label) (i j : Sym) :
      (univ.filter fun x => (l x,r x) = (i,j)).card = tab l r i j := by
    unfold tab
    congr 1
    ext x
    simp
  obtain ⟨p,hp⟩ := align (fun x => (f x,g x)) (fun x => (a x,b x))
    (by rintro ⟨i,j⟩;rw [conv,conv,h])
  exact ⟨p,fun x => Prod.mk.inj (hp x)⟩
end Rows

end

section
-- Orbit
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows

theorem orderFour (x y : Sym) (n : x ≠ y) (t : Sym → ℕ) :
    ∃ p : Equiv.Perm Sym, p 0 = x ∧ p 1 = y ∧ t (p 3) ≤ t (p 2) := by
  let a := Equiv.swap (0 : Sym) x
  have z : a 0 = x := Equiv.swap_apply_left _ _
  have yn : a.symm y ≠ 0 := by
    intro e
    have l := congrArg a e
    rw [Equiv.apply_symm_apply,z] at l
    exact n l.symm
  let b := (Equiv.swap (1 : Sym) (a.symm y)).trans a
  have u : b 0 = x := by
    change a (Equiv.swap 1 (a.symm y) 0) = x
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) yn.symm,z]
  have v : b 1 = y := by
    change a (Equiv.swap 1 (a.symm y) 1) = y
    rw [Equiv.swap_apply_left,Equiv.apply_symm_apply]
  rcases le_total (t (b 3)) (t (b 2)) with l|l
  · exact ⟨b,u,v,l⟩
  · refine ⟨(Equiv.swap 2 3).trans b,?_,?_,?_⟩
    · exact (congrArg b (show Equiv.swap (2 : Sym) 3 0 = 0 by decide)).trans u
    · exact (congrArg b (show Equiv.swap (2 : Sym) 3 1 = 1 by decide)).trans v
    · simpa only [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] using l

theorem uniqueTwo (f : Sym → ℕ) (m : ∑ i, f i = 3)
    (x y : Sym) (hx : f x = 2) (hy : f y = 2) : x = y := by
  by_contra n
  have u : (∑ i ∈ ({x,y} : Finset Sym), f i) ≤ ∑ i, f i := sum_le_sum_of_subset (subset_univ _)
  rw [m] at u
  simp [n,hx,hy] at u

theorem twoCells (t : Sym → Sym → ℕ)
    (rows : ∀ i, ∑ j, t i j = 3) (cols : ∀ j, ∑ i, t i j = 3)
    (h : ∑ i, ∑ j, (t i j).choose 2 = 2) :
    ∃ p q : Equiv.Perm Sym, t (p 0) (q 0) = 2 ∧ t (p 1) (q 1) = 2 ∧
      t (p 0) (q 3) ≤ t (p 0) (q 2) ∧ t (p 3) (q 0) ≤ t (p 2) (q 0) ∧
      ∀ i j : Sym, ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) → t (p i) (q j) ≤ 1 := by
  let w (r : Sym × Sym) := t r.1 r.2
  have z : ∑ r : Sym × Sym, (w r).choose 2 = 2 := by rw [Fintype.sum_prod_type];exact h
  have le (r : Sym × Sym) : w r ≤ 2 := by
    have v := single_le_sum (f:=fun r => (w r).choose 2) (fun _ _ => Nat.zero_le _) (mem_univ r)
    rw [z] at v
    by_contra! gt
    have u := Nat.choose_le_choose 2 (show 3 ≤ w r by omega)
    exact (by decide : ¬(3 : ℕ).choose 2 ≤ 2) (u.trans v)
  have m : (univ.filter fun r => w r = 2).card = 2 := by
    rw [card_filter]
    refine Eq.trans ?_ z
    apply sum_congr rfl
    intro r _
    have := le r
    rcases (show w r = 0 ∨ w r = 1 ∨ w r = 2 by omega) with e|e|e <;> rw [e] <;> decide
  obtain ⟨x,y,n,d⟩ := card_eq_two.mp m
  have eq (r : Sym × Sym) : w r = 2 ↔ r = x ∨ r = y := by
    have u := (show r ∈ univ.filter (fun r => w r = 2) ↔ w r = 2 by simp)
    rw [d] at u
    simpa using u.symm
  have hx := (eq x).mpr (.inl rfl)
  have hy := (eq y).mpr (.inr rfl)
  have nx : x.1 ≠ y.1 := by
    intro e
    have yy : t x.1 y.2 = 2 := by rw [e]; exact hy
    exact n (Prod.ext e (uniqueTwo _ (rows x.1) _ _ hx yy))
  have ny : x.2 ≠ y.2 := by
    intro e
    have yy : t y.1 x.2 = 2 := by rw [e]; exact hy
    exact nx (uniqueTwo (fun i => t i x.2) (cols x.2) _ _ hx yy)
  obtain ⟨p,p0,p1,l⟩ := orderFour _ _ nx (fun i => t i x.2)
  obtain ⟨q,q0,q1,k⟩ := orderFour _ _ ny (t x.1)
  refine ⟨p,q,by rw [p0,q0];exact hx,by rw [p1,q1];exact hy,by rw [p0];exact k,
    by rw [q0];exact l,?_⟩
  intro i j a b
  by_contra! gt
  have u := le (p i,q j)
  change t (p i) (q j) ≤ 2 at u
  rcases (eq (p i,q j)).mp (by exact Nat.le_antisymm u gt) with v|v
  · exact a ⟨p.injective ((congrArg Prod.fst v).trans p0.symm),
      q.injective ((congrArg Prod.snd v).trans q0.symm)⟩
  · exact b ⟨p.injective ((congrArg Prod.fst v).trans p1.symm),
      q.injective ((congrArg Prod.snd v).trans q1.symm)⟩

def second : Label := fun i => match i.val with
  | 0 | 1 | 6 => 0
  | 3 | 4 | 9 => 1
  | 2 | 7 | 10 => 2
  | _ => 3

theorem fourSum (g : Sym → ℕ) : ∑ i, g i = g 0 + g 1 + g 2 + g 3 := by
  rw [show (univ : Finset Sym) = {0,1,2,3} by decide]
  simp [Sym,add_assoc]

theorem shape (t : Sym → Sym → ℕ)
    (row : ∀ i, ∑ j, t i j = 3) (col : ∀ j, ∑ i, t i j = 3)
    (h : ∑ i, ∑ j, (t i j).choose 2 = 2) :
    ∃ p q : Equiv.Perm Sym, ∀ i j, t (p i) (q j) = tab first second i j := by
  obtain ⟨p,q,a,b,c,d,l⟩ := twoCells t row col h
  have r (i : Sym) := (fourSum (fun j => t (p i) (q j))).symm.trans
    ((Equiv.sum_comp q (t (p i))).trans (row (p i)))
  have s (j : Sym) := (fourSum (fun i => t (p i) (q j))).symm.trans
    ((Equiv.sum_comp p (fun i => t i (q j))).trans (col (q j)))
  have r0 := r 0
  have s0 := s 0
  have e01 := l 0 1 (by decide) (by decide)
  have e02 := l 0 2 (by decide) (by decide)
  have e03 := l 0 3 (by decide) (by decide)
  have r1 := r 1
  have s1 := s 1
  have e10 := l 1 0 (by decide) (by decide)
  have e12 := l 1 2 (by decide) (by decide)
  have e13 := l 1 3 (by decide) (by decide)
  have r2 := r 2
  have s2 := s 2
  have e20 := l 2 0 (by decide) (by decide)
  have e21 := l 2 1 (by decide) (by decide)
  have e22 := l 2 2 (by decide) (by decide)
  have e23 := l 2 3 (by decide) (by decide)
  have r3 := r 3
  have s3 := s 3
  have e30 := l 3 0 (by decide) (by decide)
  have e31 := l 3 1 (by decide) (by decide)
  have e32 := l 3 2 (by decide) (by decide)
  have e33 := l 3 3 (by decide) (by decide)
  have aa : t (p 0) (q 1) = 0 ∧ t (p 1) (q 0) = 0 := by omega
  have bb : t (p 0) (q 2) = 1 ∧ t (p 2) (q 0) = 1 := by omega
  refine ⟨p,q,?_⟩
  have cases4 : ∀ i : Sym, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j
  rcases cases4 i with rfl|rfl|rfl|rfl <;> rcases cases4 j with rfl|rfl|rfl|rfl
  · rw [show tab first second 0 0 = 2 by decide];omega
  · rw [show tab first second 0 1 = 0 by decide];omega
  · rw [show tab first second 0 2 = 1 by decide];omega
  · rw [show tab first second 0 3 = 0 by decide];omega
  · rw [show tab first second 1 0 = 0 by decide];omega
  · rw [show tab first second 1 1 = 2 by decide];omega
  · rw [show tab first second 1 2 = 0 by decide];omega
  · rw [show tab first second 1 3 = 1 by decide];omega
  · rw [show tab first second 2 0 = 1 by decide];omega
  · rw [show tab first second 2 1 = 0 by decide];omega
  · rw [show tab first second 2 2 = 1 by decide];omega
  · rw [show tab first second 2 3 = 1 by decide];omega
  · rw [show tab first second 3 0 = 0 by decide];omega
  · rw [show tab first second 3 1 = 1 by decide];omega
  · rw [show tab first second 3 2 = 1 by decide];omega
  · rw [show tab first second 3 3 = 1 by decide];omega
end Rows

end

section
-- Canon
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows

def ren (p : Equiv.Perm Index) (q : Equiv.Perm Sym) (f : Label) : Label :=
  fun x => q.symm (f (p x))

theorem renFiber (p : Equiv.Perm Index) (q : Equiv.Perm Sym) (f : Label) (y : Sym) :
    (univ.filter fun x => ren p q f x = y).map p.toEmbedding =
      univ.filter fun x => f x = q y := by
  ext x
  simp only [mem_map,mem_filter,mem_univ,true_and,ren,Equiv.symm_apply_eq,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨k,e,rfl⟩;exact e
  · intro h;exact ⟨p.symm x,by simpa using h,p.apply_symm_apply x⟩

theorem renEdges (p : Equiv.Perm Index) (q : Equiv.Perm Sym) (f : Label) :
    (eqPairs (ren p q f)).map (mapEmbedding p.toEmbedding).toEmbedding = eqPairs f := by
  ext S
  simp only [eqPairs,mem_map,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨T,⟨y,h⟩,rfl⟩
    refine ⟨q y,?_⟩
    rw [← renFiber p q f,powersetCard_map]
    exact mem_map_of_mem _ h
  · rintro ⟨y,h⟩
    obtain ⟨k,rfl⟩ := q.surjective y
    rw [← renFiber p q f,powersetCard_map] at h
    obtain ⟨T,t,e⟩ := mem_map.mp h
    exact ⟨T,⟨k,t⟩,e⟩

theorem renMeet (p : Equiv.Perm Index) (q s : Equiv.Perm Sym) (f g : Label) :
    meet (ren p q f) (ren p s g) = meet f g := by
  unfold meet
  rw [← renEdges p q f,← renEdges p s g,← map_inter,card_map]

theorem renGood (p : Equiv.Perm Index) (q : Col → Equiv.Perm Sym)
    (f : Col → Label) (h : goodTable f) : goodTable (fun i => ren p (q i) (f i)) := by
  refine ⟨?_,?_,?_⟩
  · intro i y
    rw [← card_map (f:=p.toEmbedding),renFiber,h.1]
  · intro x y n
    simp only [ren,Equiv.apply_eq_iff_eq]
    exact h.2.1 _ _ (p.injective.ne n)
  · intro i j n
    rw [renMeet]
    exact h.2.2 i j n

theorem canonGoal : Goal ↔ ∃ (f : Col → Label) (a b d : Col),
    goodTable f ∧ f a = first ∧ f b = second ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
    meet first (f d) = 2 ∧ meet second (f d) ≤ 2 := by
  constructor
  · intro g
    obtain ⟨f,a,b,d,h,fa,ab,ad,bd,x,y,z⟩ := numberedGoal.mp g
    rw [← fa] at x y
    have r (i : Sym) := (margins (f a) (f b) i).trans (h.1 a i)
    have s (j : Sym) : ∑ i, tab (f a) (f b) i j = 3 := by
      rw [← h.1 b j,← margins (f b) (f a) j]
      apply sum_congr rfl
      intro i _
      rw [tab,tab,inter_comm]
    obtain ⟨u,v,t⟩ := shape _ r s ((meetFormula _ _).symm.trans x)
    have m (i j : Sym) : tab first second i j =
        tab (fun k => u.symm (f a k)) (fun k => v.symm (f b k)) i j := by
      rw [← t i j]
      simp only [tab,Equiv.symm_apply_eq]
    obtain ⟨p,hp⟩ := pairAlign _ _ _ _ m
    let q := fun i : Col => if i = a then u else v
    have a0 : ren p (q a) (f a) = first := by
      simp only [q,ite_true];exact funext fun i => (hp i).1
    have b0 : ren p (q b) (f b) = second := by
      simp only [q,ite_eq_right ab.symm];exact funext fun i => (hp i).2
    refine ⟨_,a,b,d,renGood p q f h,a0,b0,ab,ad,bd,?_,?_⟩
    · rw [← a0,renMeet];exact y
    · rw [← b0,renMeet];exact z
  · rintro ⟨f,_,_,_,h,_⟩
    exact ofTable f h
end Rows

end

section
-- Tiles
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev Piece := Finset Index
abbrev Pattern := Finset Piece

def options (S : Piece) (z : Index) : List Piece :=
  (List.finRange 12).flatMap fun i =>
    ((List.finRange 12).filter fun j => decide (i ∈ S ∧ j ∈ S ∧ z ≠ i ∧ z ≠ j ∧ i < j)).map
      fun j => {z,i,j}

theorem optionIff (S : Piece) (z : Index) (hz : z ∈ S) (A : Piece) :
    A ∈ options S z ↔ z ∈ A ∧ A ⊆ S ∧ A.card = 3 := by
  simp only [options,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,⟨hi,hj,zi,zj,lt⟩,rfl⟩
    simp [insert_subset_iff,hz,hi,hj,zi,zj,lt.ne]
  · rintro ⟨za,sub,sz⟩
    have h : (A.erase z).card = 2 := by rw [card_erase_of_mem za,sz]
    obtain ⟨i,j,n,e⟩ := card_eq_two.mp h
    have q : ({z,i,j} : Piece) = A := by rw [← e,insert_erase za]
    have a : i ∈ A.erase z := by rw [e];simp
    have b : j ∈ A.erase z := by rw [e];simp
    obtain ⟨iz,ia⟩ := mem_erase.mp a
    obtain ⟨jz,ja⟩ := mem_erase.mp b
    rcases lt_or_gt_of_ne n with l|l
    · exact ⟨i,j,⟨sub ia,sub ja,iz.symm,jz.symm,l⟩,q⟩
    · exact ⟨j,i,⟨sub ja,sub ia,jz.symm,iz.symm,l⟩,by rw [show ({j,i} : Piece) = {i,j} by ext;simp [or_comm]];exact q⟩

def tiles : ℕ → Piece → List Pattern
  | 0,S => if S = ∅ then [∅] else []
  | k+1,S => if h : S.Nonempty then
      (options S (S.min' h)).flatMap fun A =>
        (tiles k (S \ A)).map fun P => A.powersetCard 2 ∪ P
    else []

def fiber (f : Label) (S : Piece) (i : Sym) := S.filter fun x => f x = i
def localPairs (f : Label) (S : Piece) (I : Finset Sym) :=
  I.biUnion fun i => (fiber f S i).powersetCard 2
def proper (f : Label) (S : Piece) (I : Finset Sym) :=
  (∀ x ∈ S, f x ∈ I) ∧ ∀ i ∈ I, (fiber f S i).card = 3

theorem unpack (f : Label) (S : Piece) (I : Finset Sym) (i : Sym) (hi : i ∈ I) :
    localPairs f S I = (fiber f S i).powersetCard 2 ∪ localPairs f (S \ fiber f S i) (I.erase i) := by
  unfold localPairs
  conv => lhs;arg 1;rw [← insert_erase hi]
  rw [biUnion_insert]
  congr 1
  refine biUnion_congr rfl ?_
  intro j hj
  have h := (mem_erase.mp hj).1
  have eq : fiber f S j = fiber f (S \ fiber f S i) j := by
    ext x
    simp only [fiber,mem_filter,mem_sdiff]
    exact ⟨fun a => ⟨⟨a.1,fun b => h (a.2.symm.trans b.2)⟩,a.2⟩,fun b => ⟨b.1.1,b.2⟩⟩
  rw [eq]

theorem complete (f : Label) (S : Piece) (I : Finset Sym) (h : proper f S I) :
    localPairs f S I ∈ tiles I.card S := by
  generalize eq : I.card = k
  induction k generalizing I S with
  | zero =>
    have := card_eq_zero.mp eq
    subst I
    have es : S = ∅ := eq_empty_of_forall_notMem fun x hx => notMem_empty _ (h.1 x hx)
    simp [es,tiles,localPairs]
  | succ k ih =>
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < I.card by omega)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (fiber f S j).card by rw [h.2 j hj];decide)
    have s : S.Nonempty := ⟨x,(mem_filter.mp hx).1⟩
    let z := S.min' s
    have hz : z ∈ S := min'_mem _ s
    let i := f z
    have hi := h.1 z hz
    have u : fiber f S i ∈ options S z :=
      (optionIff _ _ hz _).mpr ⟨mem_filter.mpr ⟨hz,rfl⟩,filter_subset _ _,h.2 i hi⟩
    have good : proper f (S \ fiber f S i) (I.erase i) := by
      constructor
      · intro y hy
        obtain ⟨a,b⟩ := mem_sdiff.mp hy
        exact mem_erase.mpr ⟨fun e => b (mem_filter.mpr ⟨a,e⟩),h.1 _ a⟩
      · intro a ha
        obtain ⟨n,ai⟩ := mem_erase.mp ha
        have e : fiber f (S \ fiber f S i) a = fiber f S a := by
          ext y
          simp only [fiber,mem_filter,mem_sdiff]
          exact ⟨fun b => ⟨b.1.1,b.2⟩,fun b => ⟨⟨b.1,fun c => n (b.2.symm.trans c.2)⟩,b.2⟩⟩
        rw [e,h.2 _ ai]
    rw [tiles,dite_eq_left s]
    exact List.mem_flatMap.mpr ⟨_,u,List.mem_map.mpr ⟨_,
      ih _ _ good (by rw [card_erase_of_mem hi,eq];rfl),(unpack f S I i hi).symm⟩⟩

theorem soundTiles (S : Piece) (I : Finset Sym) (P : Pattern)
    (h : P ∈ tiles I.card S) : ∃ f, proper f S I ∧ localPairs f S I = P := by
  generalize e : I.card = k at h
  induction k generalizing S I P with
  | zero =>
    have := card_eq_zero.mp e
    subst I
    by_cases s : S = ∅
    · subst S
      simp [tiles] at h
      subst P
      exact ⟨first,by simp [proper],by simp [localPairs]⟩
    · simp [tiles,s] at h
  | succ k ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
    rw [tiles] at h
    split at h
    next hs =>
      obtain ⟨A,ha,m⟩ := List.mem_flatMap.mp h
      obtain ⟨_,sub,sz⟩ := (optionIff S _ (min'_mem S hs) A).mp ha
      obtain ⟨T,ht,rfl⟩ := List.mem_map.mp m
      obtain ⟨f,g,rfl⟩ := ih _ (I.erase i) T (by rw [card_erase_of_mem hi,e];rfl) ht
      let u : Label := fun x => if x ∈ A then i else f x
      have a : fiber u S i = A := by
        ext x
        rw [fiber,mem_filter]
        by_cases b : x ∈ A
        · simp [b,u,sub b]
        · refine ⟨fun v => ?_,fun v => False.elim (b v)⟩
          have n := (mem_erase.mp (g.1 x (mem_sdiff.mpr ⟨v.1,b⟩))).1
          exact False.elim (n (by simpa [u,b] using v.2))
      have b (j : Sym) (n : j ≠ i) : fiber u S j = fiber f (S \ A) j := by
        ext x
        by_cases l : x ∈ A <;> simp [fiber,u,l,n.symm]
      refine ⟨u,⟨?_,?_⟩,?_⟩
      · intro x hx
        by_cases d : x ∈ A
        · simpa [u,d] using hi
        · simpa [u,d] using (mem_erase.mp (g.1 x (mem_sdiff.mpr ⟨hx,d⟩))).2
      · intro j hj
        by_cases n : j = i
        · rw [n,a,sz]
        · rw [b j n,g.2 _ (mem_erase.mpr ⟨n,hj⟩)]
      · rw [unpack _ _ _ i hi,a]
        congr 1
        refine biUnion_congr rfl ?_
        intro j _
        have z : fiber u (S \ A) j = fiber f (S \ A) j := by
          apply filter_congr
          intro x hx
          simp [u,(mem_sdiff.mp hx).2]
        rw [z]
    next => simp at h

theorem tilesIff (P : Pattern) : P ∈ tiles 4 univ ↔
    ∃ f : Label, (∀ y, (fiber f univ y).card = 3) ∧ eqPairs f = P := by
  have n : (univ : Finset Sym).card = 4 := by simp [Sym]
  rw [← n]
  constructor
  · intro h
    obtain ⟨f,u,v⟩ := soundTiles _ _ P h
    exact ⟨f,fun y => u.2 _ (mem_univ y),v⟩
  · rintro ⟨f,h,rfl⟩
    exact complete f univ univ ⟨fun _ _ => mem_univ _,fun y _ => h y⟩
end Rows

end

section
-- Catalog
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows

def domainD (T : Pattern) : Prop :=
  T ∈ tiles 4 univ ∧ (eqPairs first ∩ T).card = 2 ∧
  1 ≤ (eqPairs second ∩ T).card ∧ (eqPairs second ∩ T).card ≤ 2 ∧
  Disjoint (eqPairs first ∩ eqPairs second) T

def feasible (P : Col → Pattern) :=
  (∀ i, P i ∈ tiles 4 univ) ∧
  (∀ r s : Index, r ≠ s → (univ.filter fun i => ({r,s} : Piece) ∈ P i).card = 2) ∧
  (∀ i j, i ≠ j → 1 ≤ (P i ∩ P j).card)

theorem reprIff (P : Col → Pattern) :
    feasible P ↔ ∃ f : Col → Label, goodTable f ∧ ∀ i, eqPairs (f i) = P i := by
  constructor
  · rintro ⟨mem,twice,pos⟩
    choose f h e using fun i => (tilesIff (P i)).mp (mem i)
    refine ⟨f,⟨h,?_,?_⟩,e⟩
    · intro r s n
      rw [← twice r s n]
      apply congrArg Finset.card
      apply filter_congr
      intro i _
      rw [← e i,pairMeaning _ n]
    · intro i j n
      rw [meet,e,e]
      exact pos i j n
  · rintro ⟨f,⟨h,twice,pos⟩,e⟩
    refine ⟨fun i => (tilesIff _).mpr ⟨f i,h i,e i⟩,?_,?_⟩
    · intro r s n
      rw [← twice r s n]
      apply congrArg Finset.card
      apply filter_congr
      intro i _
      rw [← e i,pairMeaning _ n]
    · intro i j n
      rw [← e i,← e j]
      exact pos i j n

theorem noThree {P : Col → Pattern} (h : feasible P) (i j k : Col)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : Disjoint (P i ∩ P j) (P k) := by
  apply disjoint_left.mpr
  intro R hr hk
  obtain ⟨hi,hj⟩ := mem_inter.mp hr
  obtain ⟨f,_,e⟩ := (tilesIff _).mp (h.1 i)
  have u := hi
  rw [← e] at u
  obtain ⟨y,_,m⟩ := mem_biUnion.mp u
  obtain ⟨r,s,n,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp m).2
  have sub : ({i,j,k} : Finset Col) ⊆ univ.filter fun a => ({r,s} : Piece) ∈ P a := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> simp [*]
  have t := card_le_card sub
  rw [h.2.1 r s n] at t
  simp [ij,ik,jk] at t

theorem catalogGoal : Goal ↔ ∃ (P : Col → Pattern) (a b d : Col),
    feasible P ∧ P a = eqPairs first ∧ P b = eqPairs second ∧
    a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ domainD (P d) := by
  constructor
  · intro g
    obtain ⟨f,a,b,d,h,x,y,ab,ad,bd,s,t⟩ := canonGoal.mp g
    let P := fun i => eqPairs (f i)
    have u : feasible P := (reprIff _).mpr ⟨f,h,fun _ => rfl⟩
    have l : P a = eqPairs first := congrArg eqPairs x
    have r : P b = eqPairs second := congrArg eqPairs y
    have p := u.2.2 b d bd
    have z := noThree u a b d ab ad bd
    rw [l,r] at z
    rw [r] at p
    exact ⟨P,a,b,d,u,l,r,ab,ad,bd,u.1 d,s,p,t,z⟩
  · rintro ⟨P,_,_,_,h,_⟩
    obtain ⟨f,q,_⟩ := (reprIff P).mp h
    exact ofTable f q
end Rows

end

section
-- Positions
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
variable {P : Col → Pattern}

theorem realize (h : feasible P) : ∃ C : Finset Word, IsArmstrong C ∧ C.card = 12 ∧
    ∀ i j, overlap C i j = (P i ∩ P j).card := by
  obtain ⟨f,g,e⟩ := (reprIff P).mp h
  let w (x : Index) : Word := fun i => f i x
  have exact2 (x y : Index) (ne : x ≠ y) : (agree (w x) (w y)).card = 2 := g.2.1 _ _ ne
  have inj : Function.Injective w := by
    intro x y n
    by_contra ne
    have eq := exact2 x y ne
    rw [n] at eq
    simp [agree] at eq
  let r : Index ↪ Word := ⟨w,inj⟩
  let C := univ.image r
  have m : C.card = 12 := by
    unfold C
    rw [card_image_of_injective _ r.injective]
    simp [Index]
  have t (i j) : overlap C i j = (P i ∩ P j).card := by
    rw [transportMeet r rfl,← e i,← e j];rfl
  refine ⟨C,⟨?_,?_⟩,m,t⟩
  · intro a ha b hb ne
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    exact (exact2 x y (fun l => ne (congrArg r l))).le
  · intro T ht
    obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp ht
    have z := h.2.2 i j ij
    rw [← t] at z
    obtain ⟨R,u⟩ := card_pos.mp z
    obtain ⟨a,b⟩ := mem_inter.mp u
    obtain ⟨c,_,l⟩ := mem_biUnion.mp a
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp l
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp sz
    have hx := (mem_filter.mp (sub (mem_insert_self _ _))).1
    have hy := (mem_filter.mp (sub (mem_insert_of_mem (mem_singleton_self _)))).1
    refine ⟨x,hx,y,hy,ne,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|d
      · exact (edgeIff hx hy ne _).mp a
      · rw [mem_singleton.mp d];exact (edgeIff hx hy ne _).mp b
    · obtain ⟨s,_,rfl⟩ := mem_image.mp hx
      obtain ⟨t,_,rfl⟩ := mem_image.mp hy
      have l : (agree (r s) (r t)).card = 2 := exact2 s t (fun d => ne (congrArg r d))
      simp [ij,l]

def pos (X Y Z : Pattern) := X \ (Y ∪ Z)

def candidate (X Y Z : Pattern) (R : Piece) (U : Pattern) :=
  U ∈ tiles 4 univ ∧ X ∩ U = {R} ∧ R ∈ pos X Y Z ∧ Disjoint (Y ∩ Z) U ∧
  1 ≤ (Y ∩ U).card ∧ 1 ≤ (Z ∩ U).card ∧
  (Y ∩ U).card + (Y ∩ Z).card ≤ 3 ∧ (Z ∩ U).card + (Z ∩ Y).card ≤ 3

theorem limit3 (h : feasible P) (a b d j : Col) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (ja : j ≠ a) (jb : j ≠ b) (jd : j ≠ d) :
    (P a ∩ P b).card + (P a ∩ P d).card + (P a ∩ P j).card ≤ 5 := by
  obtain ⟨C,hc,m,e⟩ := realize h
  have u := budget hc m a {b,d,j}
  simp [extra,ab.symm,ad.symm,ja,bd,jb.symm,jd.symm,e] at u
  have s := h.2.2 a b ab
  have t := h.2.2 a d ad
  have v := h.2.2 a j ja.symm
  omega

theorem inSlot (h : feasible P) (a b d j : Col) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (ja : j ≠ a) (jb : j ≠ b) (jd : j ≠ d)
    (x : (P a ∩ P b).card = 2) (y : (P a ∩ P d).card = 2) :
    ∃ R, candidate (P a) (P b) (P d) R (P j) := by
  have t := limit3 h a b d j ab ad bd ja jb jd
  have u := limit3 h b a d j ab.symm bd ad jb ja jd
  have v := limit3 h d a b j ad.symm bd.symm ab jd ja jb
  rw [inter_comm (P b) (P a)] at u
  rw [inter_comm (P d) (P a)] at v
  have lo := h.2.2 a j ja.symm
  obtain ⟨R,e⟩ := card_eq_one.mp (show (P a ∩ P j).card = 1 by omega)
  obtain ⟨ra,rj⟩ := mem_inter.mp (show R ∈ P a ∩ P j by rw [e];simp)
  refine ⟨R,h.1 j,e,mem_sdiff.mpr ⟨ra,?_⟩,noThree h b d j bd jb.symm jd.symm,
    h.2.2 b j jb.symm,h.2.2 d j jd.symm,by omega,by omega⟩
  intro l
  rcases mem_union.mp l with rb|rd
  · exact disjoint_left.mp (noThree h a b j ab ja.symm jb.symm) (mem_inter.mpr ⟨ra,rb⟩) rj
  · exact disjoint_left.mp (noThree h a d j ad ja.symm jd.symm) (mem_inter.mpr ⟨ra,rd⟩) rj
end Rows

end

section
-- SetFit
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev Family := Finset Pattern
variable {P : Col → Pattern}

def passes (F : Family) : Bool :=
  decide (∀ X ∈ F,
    (∑ Y ∈ F, if Y = X then 0 else (X ∩ Y).card - 1) ≤ 2 ∧
    ∀ Y ∈ F, X ≠ Y → 1 ≤ (X ∩ Y).card ∧
    ∀ Z ∈ F, X ≠ Z → Y ≠ Z → X ∩ Y ∩ Z = ∅)

theorem different (h : feasible P) : Function.Injective P := by
  intro i j e
  by_contra n
  obtain ⟨C,u,m,t⟩ := realize h
  have v := budget u m i {j}
  simp only [sum_singleton,extra,ite_eq_right (Ne.symm n)] at v
  have z : overlap C i j = overlap C i i := by rw [t,t,e]
  rw [z,overlap,inter_self,edgeCount u m] at v
  omega

theorem passAll (h : feasible P) (F : Family) (sub : F ⊆ univ.image P) :
    passes F = true := by
  unfold passes
  apply decide_eq_true
  intro X hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hx)
  constructor
  · apply le_trans (sum_le_sum_of_subset sub)
    rw [sum_image (different h).injOn]
    obtain ⟨C,u,m,t⟩ := realize h
    apply le_trans (le_of_eq ?_) (budget u m i univ)
    apply sum_congr rfl
    intro j _
    simp only [extra,t,(different h).eq_iff]
  intro Y hy n
  obtain ⟨j,_,rfl⟩ := mem_image.mp (sub hy)
  have ij : i ≠ j := fun e => n (congrArg P e)
  refine ⟨h.2.2 _ _ ij,?_⟩
  intro Z hz ik jk
  obtain ⟨k,_,rfl⟩ := mem_image.mp (sub hz)
  exact disjoint_iff_inter_eq_empty.mp (noThree h i j k ij (fun e => ik (congrArg P e))
    (fun e => jk (congrArg P e)))

theorem ownerAt (h : feasible P) (a b d : Col) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (x : (P a ∩ P b).card = 2) (y : (P a ∩ P d).card = 2)
    (R : Piece) (hr : R ∈ pos (P a) (P b) (P d)) :
    ∃ j, candidate (P a) (P b) (P d) R (P j) := by
  obtain ⟨ra,out⟩ := mem_sdiff.mp hr
  obtain ⟨f,_,e⟩ := (tilesIff _).mp (h.1 a)
  have u := ra
  rw [← e] at u
  obtain ⟨_,_,m⟩ := mem_biUnion.mp u
  obtain ⟨r,s,n,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp m).2
  let R : Piece := {r,s}
  have ah : a ∈ univ.filter (fun j => R ∈ P j) := mem_filter.mpr ⟨mem_univ _,ra⟩
  have size : 0 < ((univ.filter fun j => R ∈ P j).erase a).card := by
    rw [card_erase_of_mem ah,h.2.1 r s n];decide
  obtain ⟨j,mj⟩ := card_pos.mp size
  obtain ⟨ja,w⟩ := mem_erase.mp mj
  have rj := (mem_filter.mp w).2
  have jb : j ≠ b := by rintro rfl;exact out (mem_union_left _ rj)
  have jd : j ≠ d := by rintro rfl;exact out (mem_union_right _ rj)
  obtain ⟨T,p⟩ := inSlot h a b d j ab ad bd ja jb jd x y
  have eq : R = T := mem_singleton.mp (p.2.1 ▸ (mem_inter.mpr ⟨ra,rj⟩ : R ∈ P a ∩ P j))
  rw [← eq] at p
  exact ⟨j,p⟩

def fixedA := eqPairs first
def fixedB := eqPairs second
def cells (D : Pattern) := pos fixedA fixedB D
def validAt (D : Pattern) (R : Piece) (W : Pattern) : Prop := candidate fixedA fixedB D R W

theorem setGoal (g : Goal) :
    ∃ D : Pattern, domainD D ∧ ∃ F : Family,
      fixedA ∈ F ∧ fixedB ∈ F ∧ D ∈ F ∧
      (∀ R ∈ cells D, ∃ X ∈ F, validAt D R X) ∧
      ∀ K ⊆ F, passes K = true := by
  obtain ⟨P,a,b,d,h,l,r,ab,ad,bd,u⟩ := catalogGoal.mp g
  have x : (P a ∩ P b).card = 2 := by rw [l,r];decide
  have y : (P a ∩ P d).card = 2 := by rw [l];exact u.2.1
  have ea : fixedA = P a := l.symm
  have eb : fixedB = P b := r.symm
  refine ⟨P d,u,univ.image P,ea.symm ▸ mem_image_of_mem P (mem_univ a),
    eb.symm ▸ mem_image_of_mem P (mem_univ b),mem_image_of_mem P (mem_univ d),?_,passAll h⟩
  unfold cells validAt
  rw [ea,eb]
  intro R hr
  obtain ⟨j,t⟩ := ownerAt h a b d ab ad bd x y R hr
  exact ⟨_,mem_image_of_mem P (mem_univ j),t⟩
end Rows

end

section
-- Reject
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev OptionsAt := Piece → List Pattern
def entries (D : Pattern) (R : Piece) : List Pattern :=
  (tiles 4 univ).filter fun X => decide (fixedA ∩ X = {R} ∧
    (fixedB ∩ D) ∩ X = ∅ ∧ 1 ≤ (fixedB ∩ X).card ∧ 1 ≤ (D ∩ X).card ∧
    (fixedB ∩ X).card + (fixedB ∩ D).card ≤ 3 ∧ (D ∩ X).card + (D ∩ fixedB).card ≤ 3)

def coveredAt (D : Pattern) (F : Family) (L : OptionsAt) :=
  ∀ i ∈ cells D, ∃ X ∈ F, X ∈ L i

def sweep (D : Pattern) (K : Family) (L : OptionsAt) (k : Piece) : OptionsAt :=
  fun i => if i = k then (L i).filter fun X =>
    passes (insert X K) && decide (∀ j ∈ cells D,
      (L j).any (fun Y => passes (insert Y (insert X K))) = true)
  else L i

def emptyAt (D : Pattern) (L : OptionsAt) : Bool :=
  decide (∃ k ∈ cells D, L k = [])

def clears (D : Pattern) (i j : Piece) (ks : List Piece) : Bool :=
  (entries D i).all fun X => (entries D j).all fun Y =>
    let K : Family := {fixedA,fixedB,D,X,Y}
    !passes K || emptyAt D (ks.foldl (sweep D K) (entries D))

variable {D : Pattern} {F K : Family} {L : OptionsAt}

theorem starts (s : ∀ R ∈ cells D, ∃ X ∈ F, validAt D R X) : coveredAt D F (entries D) := by
  intro R hr
  obtain ⟨X,hX,h,a,_,b,c⟩ := s R hr
  exact ⟨X,hX,List.mem_filter.mpr ⟨h,decide_eq_true ⟨a,disjoint_iff_inter_eq_empty.mp b,c⟩⟩⟩

theorem survivesSweep (s : ∀ W ⊆ F, passes W = true) (h : K ⊆ F) (p : coveredAt D F L)
    (ks : List Piece) : coveredAt D F (ks.foldl (sweep D K) L) := by
  induction ks generalizing L with
  | nil => exact p
  | cons k ks ih =>
    apply ih
    intro i hi
    obtain ⟨X,hX,q⟩ := p i hi
    refine ⟨X,hX,?_⟩
    unfold sweep
    split
    · have sub := insert_subset hX h
      refine List.mem_filter.mpr ⟨q,(Bool.and_eq_true _ _).mpr ⟨s _ sub,decide_eq_true ?_⟩⟩
      intro j hj
      obtain ⟨Y,hY,r⟩ := p j hj
      exact List.any_eq_true.mpr ⟨Y,r,s _ (insert_subset hY sub)⟩
    · exact q

theorem refutation (cert : ∀ D, domainD D → ∃ i ∈ cells D, ∃ j ∈ cells D,
    ∃ ks, clears D i j ks = true) : ¬ Goal := by
  intro g
  obtain ⟨D,d,F,a,b,c,u,v⟩ := setGoal g
  obtain ⟨i,hi,j,hj,ks,t⟩ := cert D d
  have p := starts u
  obtain ⟨X,x,m⟩ := p i hi
  obtain ⟨Y,y,n⟩ := p j hj
  have h : ({fixedA,fixedB,D,X,Y} : Family) ⊆ F :=
    insert_subset a (insert_subset b (insert_subset c (insert_subset x (singleton_subset_iff.mpr y))))
  unfold clears at t
  have e := List.all_eq_true.mp (List.all_eq_true.mp t X m) Y n
  simp only [v _ h,Bool.not_true,Bool.false_or,emptyAt,decide_eq_true_eq] at e
  obtain ⟨k,hk,z⟩ := e
  obtain ⟨W,_,w⟩ := survivesSweep v h p ks k hk
  rw [z] at w
  exact List.not_mem_nil w
end Rows

end

section
-- Plan
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
def roots := (tiles 4 univ).filter fun T => decide
    ((fixedA ∩ T).card = 2 ∧ 1 ≤ (fixedB ∩ T).card ∧ (fixedB ∩ T).card ≤ 2 ∧
     fixedA ∩ fixedB ∩ T = ∅)

def codes : List Piece :=
  (List.finRange 12).flatMap fun j =>
    ((List.finRange 12).filter fun i => decide (i < j)).map fun i => {i,j}

def verifyOne (D : Pattern) (u : Nat) : Bool :=
  let i := codes[u % 66]?.getD ∅
  let j := codes[u / 66 % 66]?.getD ∅
  let rem := codes.filter fun k => decide (k ∈ cells D ∧ k ≠ i ∧ k ≠ j)
  decide (i ∈ cells D ∧ j ∈ cells D) && clears D i j (rem ++ rem ++ rem)

def verifyAll : List Pattern → Nat → Bool
  | [], _ => true
  | D :: ds, u => verifyOne D u && verifyAll ds (u / 4356)

theorem verifiedAt (ds : List Pattern) (u : Nat) (v : verifyAll ds u = true)
    (D : Pattern) (m : D ∈ ds) : ∃ i ∈ cells D, ∃ j ∈ cells D, ∃ ks, clears D i j ks = true := by
  induction ds generalizing u with
  | nil => simp at m
  | cons E ds ih =>
    simp only [verifyAll,Bool.and_eq_true] at v
    rcases List.mem_cons.mp m with rfl|q
    · simp only [verifyOne,Bool.and_eq_true,decide_eq_true_eq] at v
      exact ⟨_,v.1.1.1,_,v.1.1.2,_,v.1.2⟩
    · exact ih _ v.2 q
def plan : Nat := 0x13279998d5eb9fe8234e8e19846507c47c3186a87aaa45b5b5f6b396ef21b3b7dd60be9e6173a8c3e3367decfbbafaab30112afdd984d98c960adadefeca56763018adf87e4a058c0622f19aef40aee69bae2e42ce2c65ac8a6656d0e997ee534848c9cdf565b35e5688b085ace0f6578e99784c0bac846c78e2a4d18a7492c69d5ac42445cd0c099c60dbcfaabe5f5ecfe4059042f614e853df2e75b32786f4d16e28f14b34f4c7a44c9cecb5c5b1295d57ace81946e39af3040986b48704b01899b46d2aee6d583361def6f1776f28c5469f8cb124a89a82ec13630df94623ca2d0a5d3f573751146fceb5890ceb207a2f7a6f4b6d08f42ff575561cfc664ea6d02ba4f79e26c20a57a8e415f94dba70f3f6fcc253c5c2090330ded0132566fe520e7f17179522dd4232f652c90a6a7c268c628c45f1e199aab9bf6f7fd66fc8189cd59a75641d4aa36ebd030a39741498710c85c551b6e21f46800b77296752a542a3f67c0de5b0471ee6014e8dbe1c6988c05e30280df468d322651621b7ae5623baf78e77ca6cc5748d23ac694101fb49800abddc425307b5ad22067eea4945903e24485e5691a049da393f6938063b114bf68a5301ff10b11a120d7676989461ccacb692da3a4c1004a350d444ca54d9e653f5f375382a5b6667f73a7edde6646b54d81cf29bd0cd2bd3948665d25803eb16527aa8924a28a67e7f0c3adcb4dd8b53490b91166229c9b62b93ba20ee5ca2eba82f98b43a207084d35a217bcc667a92ee948e03c9a8051e2e6539979eda22b68ede41724064616125b3a0a707089bf5e3e592a4713f50659401ab6b82a3fe9c4b5b1247f68c7bfbb364b7ee4bc069b382933ce3a2e9da791dbf834b8fc26046f0b840813f0be8882c55af9a0aef334c1f3d2ee302f0ae243a01808f134322f9c49db9846d2066cfa46dbde4103580eb22563807659c5eb7907f04bd20b8cea1f1cd7f1bf8eadb47343c9c1b746b6fd0d3e6f6968a84188ed721a33c9ee519a2c349c851a297493705d37f625c385b0d8fd6201070f61905ab36d4d22c8574b67b802e4b0c9f1dce24c536128ef3cc43305ca4bd084730a3c3bca85ffd3c7aba11f6971b728f47f6537656186d49f25f07a79e42de987d266b915601f39bd1aa69cf7c93134c5235e38b8ed6628f0b937df4fd66fd2a6df507c55a4570db5318a5749ab84874fd08b2c3d55e847c9655605418b73d0edb9edd065d770df863f4b1a0b1f3ed5737046786b007aded2125e847a61c0a099d5d5d3bb0c148b88af91a42c9ec9eeb2f4dc78e2319d249bd583b2cfa6f4e85280916367bfccc57cc92335b6c3e8171ff644c21d609ac690e72fe8875f9e3a1225e65151d99edb591f3350ebb28e0ec486efaa1679eaac974e1dc7d25b56fdde1881036d27cc809de7cb43f1e78f7a8c586d715a0a6aed63b6cfd6c873eba975c83707d24812c59d9152209453e3fa90356d4a368a92d268814062093a4249469a446e5986bb590eacc96f8720ffefc783e22c3d69562f83f669f69bf64a48772a776946828998efd38fee3f1473844dfce7354a3e3c555136144532359aafe5e6db7b098297cfddfc3b74d96e11d95469e74b0bd595fdd8446f2cf71b94dfece4c78bd3fd617aab60e05a7970ab62ed7f3aef66f47f25aeb199ef93c9f91b9b18626b82ff8a6bc3547c93111e62e47854bf13eb4d10c489ca9704ff9e3708892d612f499b4b619ea38dbbd70ee0d98cc8988380a1ce14f055909970072797c131e2b2e7d25ad09a8530042abc200dc9fc3cfb19eae2bd5452484fcaddc177f9fd7f2ea3f4ace17ecd28f4980c3419be5f1f25fd5cc72b80cebd5cdcdb20858465ca148fcc4a208ba4171d24a9198e2e5240927454126d50a36d51288fe12572d296aa01b7a298275ee88c0c24b7031a5da5bbe1f40b714eeba7ee967aaa36da896a8d745d3b44b70937c2b87a106b3a0212e40e9949abc15996629e0790a468ddbabc36863623abc861bc46513a53b431d58eba388efdc8179d951eec287a8c689bea9549b3aea805d7e347a8975f9dc5e8b74cde795de2cddc108d3ec4f50b7e83b3c2851919669af223492de199b4f0ba4d275b4985c84afaaaa6db2643754e10ba11709d5c36d231518888c9b945636f13acc2679707c0a2512e996472ee776afb473c3a742b07c0dda91bf595691ff925519234ad45e4ed2e5b7f35633afffe8638237a2b5a1e946bc4c7ccf20618500dad3227fdf86e8fea22cd24a84407780498fc210ddb82efe59101e2869b41c25d07ba6afcbaad76a81fddae1225f7a581789cbbfb179d3cba4ac0fcdbf88b83d5bba89e16c7bccc48e325cb213f39f4146e8e5fdfe8f894894dfed1c5a90a7e2126e30dd0f29c80ffb11e76436988e8bea0c500fa2d1410598fe52fe37e30011de78ed238dcdd8d3b1a7cb3539a7f6569d8289eb494663092651fbdd78327a00ef6785ef42f832a0a8bfc18b5e6662f881bace92e69f875e8619231ec522ca9713729d4ec5d3ae971d18d45ac20f7a3049bdc646644402417ed7fca9c2752327f11df1204a7c74c3ba907b76233b04869308ef1ef2611ae012a8054f8b73c4fdb1c34fa0e7265869dba4be4da5b673dfc75a5b41eded4e671e68a92391a431c0add77a73ab651b5b9435f66ad84ab4086c976d20c28eaa80d093d331300a93f5ff7d442dfa9757a721e2934b3eb4b4322962356333c02d41898f07202d6753e96737dea9ea8695ac5b72ece23330eddac305616ae2fac3f2245ddc6ff83b91be8738def3028b08d4434695ebe0195dd32c147035d61258c2a3c8518b65125cce7bd0f4393d6a403687486c3e7711645b28a86e90aedbec72f55a101b01f25c37fbea1fa7ec99fcce8e0149d2bed3041c760a8585c7ac75a28454838baf33d4dfbef6a330f882271de1eb5a3109c1aa327a4cbcde43748b17d6cf07fef027c1edd7b9ead11cecb5ac1c9e5a3bbc134774595b4609cf5d61f53bda07400ddbf77b6cc63a35327bb3fe92f27af40c9dbe950667d370f6308e302b3c28a8672c1ad46d1211164653c467f9da7bc127c54b7b4e142c426ec03a1a115d00c562a8e437a37a2b471b6476a472730ca0b599e6952af5a41e53425792bae29c37bb1fd747e5934342997e6b6acf686b2695ae10de59a4431313d8aa14ca6f313a7e37dfdfabfc11

theorem finiteGate (checked : verifyAll roots plan = true) : ¬ Goal := by
  apply refutation
  intro D h
  obtain ⟨m,a,b,c,d⟩ := h
  exact verifiedAt roots plan checked D (List.mem_filter.mpr
    ⟨m,decide_eq_true ⟨a,b,c,disjoint_iff_inter_eq_empty.mp d⟩⟩)
end Rows

end

section
-- Packed
open Rows Finset
namespace Packed
def enc (T : Pattern) : List Piece → ℕ
  | [] => 0
  | r::rs => 2 * enc T rs + (if r ∈ T then 1 else 0)

def num (T : Pattern) := enc T codes.dedup
def small (T : Pattern) := T ⊆ codes.dedup.toFinset

theorem labels (f : Label) : small (eqPairs f) := by
  intro R h
  obtain ⟨y,_,r⟩ := mem_biUnion.mp h
  obtain ⟨i,j,n,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp r).2
  simp only [List.mem_toFinset,List.mem_dedup,codes,List.mem_flatMap,List.mem_finRange,
    true_and,List.mem_map,List.mem_filter,decide_eq_true_eq]
  rcases lt_or_gt_of_ne n with g|g
  · exact ⟨j,i,g,rfl⟩
  · exact ⟨i,j,g,by rw [pair_comm]⟩

theorem tile {T : Pattern} (h : T ∈ tiles 4 univ) : small T := by
  obtain ⟨f,_,rfl⟩ := (tilesIff _).mp h
  exact labels f

theorem mulBit (a b : ℕ) (s t : Prop) [Decidable s] [Decidable t] :
    (2*a + (if s then 1 else 0)) &&& (2*b + (if t then 1 else 0)) =
    2*(a &&& b) + (if s ∧ t then 1 else 0) := by
  have mid := Nat.and_div_two (a:=2*a + (if s then 1 else 0)) (b:=2*b + (if t then 1 else 0))
  have low := Nat.and_mod_two_eq_one (a:=2*a + (if s then 1 else 0)) (b:=2*b + (if t then 1 else 0))
  by_cases hs : s <;> by_cases ht : t <;> simp only [hs,ht,ite_true,ite_false,
    and_true,and_false,Nat.add_zero] at mid low ⊢ <;>
    simp only [show 2*a/2=a by omega,show 2*b/2=b by omega,show (2*a+1)/2=a by omega,
      show (2*b+1)/2=b by omega] at mid <;> omega

theorem mask (T U : Pattern) : num T &&& num U = num (T ∩ U) := by
  unfold num
  induction codes.dedup with
  | nil => simp [enc]
  | cons r l ih => simp only [enc,mem_inter,mulBit,ih]

theorem zero (T : Pattern) (l : List Piece) : enc T l = 0 ↔ T ∩ l.toFinset = ∅ := by
  induction l with
  | nil => simp [enc]
  | cons r l ih =>
    by_cases h : r ∈ T
    · simp [List.toFinset_cons,inter_insert_of_mem h,enc,h]
    · simp [enc,h,inter_insert_of_notMem h,ih]

theorem null {T : Pattern} (h : small T) : num T = 0 ↔ T = ∅ := by
  rw [num,zero,inter_eq_left.mpr h]

def trim (n : ℕ) := n &&& (n-1)
def tally : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => if n = 0 then 0 else tally k (trim n) + 1

theorem even (k a : ℕ) : tally k (2*a) = tally k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    by_cases h : a=0
    · simp [h]
    have m : trim (2*a) = 2 * trim a := by
      unfold trim
      have lo := Nat.and_mod_two_eq_one (a:=2*a) (b:=2*a-1)
      have mid := Nat.and_div_two (a:=2*a) (b:=2*a-1)
      rw [show 2*a/2=a by omega,show (2*a-1)/2=a-1 by omega] at mid
      omega
    rw [tally,tally,m,ih]
    simp [h]

theorem odd (k a : ℕ) : tally (k+1) (2*a+1) = tally k a + 1 := by
  have m : trim (2*a+1) = 2*a := by
    unfold trim
    rw [Nat.add_sub_cancel]
    have lo := Nat.and_mod_two_eq_one (a:=2*a+1) (b:=2*a)
    have mid := Nat.and_div_two (a:=2*a+1) (b:=2*a)
    rw [show (2*a+1)/2=a by omega,show 2*a/2=a by omega,Nat.and_self] at mid
    omega
  rw [tally,ite_eq_right (by omega),m,even]

theorem weight (T : Pattern) (l : List Piece) (h : l.Nodup) (k : ℕ) :
    tally k (enc T l) = min k (T ∩ l.toFinset).card := by
  induction l generalizing k with
  | nil => cases k <;> simp [enc,tally]
  | cons r l ih =>
    obtain ⟨n,w⟩ := List.nodup_cons.mp h
    rw [enc,List.toFinset_cons]
    by_cases y : r ∈ T
    · have m : r ∉ T ∩ l.toFinset := by simp [n]
      rw [inter_insert_of_mem y,card_insert_of_notMem m,ite_eq_left y]
      cases k with
      | zero => simp [tally]
      | succ k => rw [odd,ih w];omega
    · rw [inter_insert_of_notMem y,ite_eq_right y,Nat.add_zero,even,ih w]

theorem size {T : Pattern} (h : small T) (k : ℕ) :
    tally k (num T) = min k T.card := by
  rw [num,weight T _ (List.nodup_dedup _),inter_eq_left.mpr h]
end Packed

end

section
-- Fast
open Rows Finset
namespace Packed

theorem sub {X Y : Pattern} (h : small X) : small (X ∩ Y) :=
  Subset.trans inter_subset_left h

theorem inj {X Y : Pattern} (a : small X) (b : small Y) (e : num X = num Y) : X = Y := by
  have c : num (X ∩ Y) = num Y := by rw [← mask,e,Nat.and_self]
  let k := X.card + Y.card + 1
  have h := size (sub (Y:=Y) a) k
  have t := size a k
  rw [c,size b] at h
  rw [e,size b] at t
  unfold k at h t
  exact (eq_of_subset_of_card_le inter_subset_left (by omega : X.card ≤ (X ∩ Y).card)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega))

def testD (a b d : ℕ) := decide
  (tally 3 (a &&& d) = 2 ∧ 1 ≤ tally 3 (b &&& d) ∧ tally 3 (b &&& d) ≤ 2 ∧
   a &&& b &&& d = 0)

def testX (a b d r v : ℕ) := decide
  (a &&& v = r ∧ b &&& d &&& v = 0 ∧ 1 ≤ tally 4 (b &&& v) ∧ 1 ≤ tally 4 (d &&& v) ∧
   tally 4 (b &&& v) + tally 4 (b &&& d) ≤ 3 ∧ tally 4 (d &&& v) + tally 4 (b &&& d) ≤ 3)

theorem exactD {D : Pattern} (m : D ∈ tiles 4 univ) :
    testD (num fixedA) (num fixedB) (num D) = true ↔ domainD D := by
  have a : small fixedA := labels first
  have b : small fixedB := labels second
  simp only [testD,decide_eq_true_eq,mask,size (sub a),size (sub b),null (sub (sub a)),
    domainD,m,true_and,disjoint_iff_inter_eq_empty]
  unfold fixedA fixedB
  by_cases t : eqPairs first ∩ eqPairs second ∩ D = ∅ <;> simp [t] <;> omega

theorem exactX {D X : Pattern} {R : Piece} (m : D ∈ tiles 4 univ)
    (u : X ∈ tiles 4 univ) (p : R ∈ cells D) :
    testX (num fixedA) (num fixedB) (num D) (num {R}) (num X) = true ↔ validAt D R X := by
  have a : small fixedA := labels first
  have b : small fixedB := labels second
  have z : small {R} := singleton_subset_iff.mpr (a (mem_sdiff.mp p).1)
  have e : num (fixedA ∩ X) = num {R} ↔ fixedA ∩ X = {R} :=
    ⟨inj (sub a) z,congrArg num⟩
  change R ∈ pos fixedA fixedB D at p
  simp only [testX,decide_eq_true_eq,mask,e,size (sub b),size (sub (tile m)),null (sub (sub b)),
    validAt,candidate,u,p,true_and,disjoint_iff_inter_eq_empty,inter_comm D fixedB]
  have s := Classical.em (fixedA ∩ X = {R})
  have t := Classical.em (fixedB ∩ D ∩ X = ∅)
  rcases s with s|s <;> rcases t with t|t <;> simp [s,t] <;> omega
end Packed

end

section
-- Fees
open Rows Finset
namespace Packed

def fee (x y : ℕ) :=
  if x = y then 0 else if x &&& y = 0 then 3 else tally 4 (x &&& y) - 1

def tri (x y z : ℕ) := decide (x = y ∨ x = z ∨ y = z ∨ x &&& y &&& z = 0)

def accept (base L : List ℕ) :=
  L.all (fun x => decide ((L.dedup.map (fee x)).sum ≤ 2)) &&
  base.all (fun x => L.all (fun y => L.all (tri x y)))

variable {F : Family}
def good (F : Family) := (∀ X ∈ F, small X) ∧ passes F = true

theorem bound (g : good F) {X : Pattern} (h : X ∈ F) :
    ∑ y ∈ F.image num, fee (num X) y ≤ 2 := by
  have e : Set.InjOn num F := fun _ u _ v => inj (g.1 _ u) (g.1 _ v)
  have a := of_decide_eq_true g.2 X h
  rw [sum_image e]
  refine le_trans (sum_le_sum ?_) a.1
  intro Y k
  by_cases t : Y = X
  · simp [fee,t]
  have n : num X ≠ num Y := fun r => t (inj (g.1 _ h) (g.1 _ k) r).symm
  have m := (a.2 Y k (Ne.symm t)).1
  have z : X ∩ Y ≠ ∅ := card_pos.mp m |>.ne_empty
  have w := sub (Y:=Y) (g.1 X h)
  rw [fee,ite_eq_right n,mask,ite_eq_right (mt (null w).mp z),size w,ite_eq_right t]
  omega

theorem three (g : good F) {x y z : ℕ} (a : x ∈ F.image num)
    (b : y ∈ F.image num) (c : z ∈ F.image num) : tri x y z = true := by
  obtain ⟨X,h,rfl⟩ := mem_image.mp a
  obtain ⟨Y,k,rfl⟩ := mem_image.mp b
  obtain ⟨Z,l,rfl⟩ := mem_image.mp c
  apply decide_eq_true
  by_cases u : X = Y
  · exact Or.inl (congrArg num u)
  by_cases v : X = Z
  · exact Or.inr (Or.inl (congrArg num v))
  by_cases w : Y = Z
  · exact Or.inr (Or.inr (Or.inl (congrArg num w)))
  refine Or.inr (Or.inr (Or.inr ?_))
  rw [mask,mask,null (sub (sub (g.1 X h)))]
  exact (of_decide_eq_true g.2 X h).2 Y k u |>.2 Z l v w

def within (F : Family) (L : List ℕ) := ∀ x ∈ L, x ∈ F.image num

theorem accepts (g : good F) {base L : List ℕ} (a : within F base)
    (b : within F L) : accept base L = true := by
  rw [accept,Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
  constructor
  · intro x hx
    obtain ⟨X,h,rfl⟩ := mem_image.mp (b x hx)
    apply decide_eq_true
    rw [← List.sum_toFinset _ (List.nodup_dedup L)]
    apply le_trans _ (bound g h)
    apply sum_le_sum_of_subset
    intro y hy
    exact b y (List.mem_dedup.mp (List.mem_toFinset.mp hy))
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  exact List.all_eq_true.mpr fun z hz => three g (a x hx) (b y hy) (b z hz)
end Packed

end

section
-- Support
open Rows Finset
namespace Packed
abbrev Domains := List (List ℕ)
def live (F : Family) (T : Domains) := ∀ b ∈ T, ∃ x ∈ b, x ∈ F.image num
def keep (A K : List ℕ) (T : Domains) (x : ℕ) :=
  T.all fun b => b.any fun y => accept A (y::x::K)
def step (A K : List ℕ) (done : Domains) : Domains → Domains
  | [] => done.reverse
  | b::bs => step A K ((b.filter (keep A K (done ++ bs)))::done) bs
def start (A K : List ℕ) (T : Domains) :=
  T.map fun b => b.filter fun x => accept A (x::K)
def wipes (A K : List ℕ) : ℕ → Domains → Bool
  | 0,T => T.any List.isEmpty
  | k+1,T => T.any List.isEmpty || wipes A K k (step A K [] T)
def excludes (A : List ℕ) (T : Domains) (I J : List ℕ) (k : ℕ) :=
  I.all fun x => J.all fun y =>
    let K := x::y::A
    !accept A K || wipes A K k (start A K T)
variable {F : Family} {A K : List ℕ} {T : Domains}
theorem extend {x : ℕ} (h : x ∈ F.image num) (w : within F K) : within F (x::K) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|c
  · exact h
  · exact w y c

theorem survive (g : good F) (a : within F A) (b : within F K) (l : live F T) :
    live F (start A K T) := by
  intro t ht
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp ht
  obtain ⟨x,h,u⟩ := l q m
  exact ⟨x,List.mem_filter.mpr ⟨h,accepts g a (extend u b)⟩,u⟩

theorem advance (g : good F) (a : within F A) (b : within F K) (done : Domains)
    (p : live F done) (l : live F T) : live F (step A K done T) := by
  induction T generalizing done with
  | nil =>
    rw [step]
    exact fun q m => p q (List.mem_reverse.mp m)
  | cons s ss ih =>
    have t : live F ss := fun q m => l q (List.mem_cons_of_mem _ m)
    rw [step]
    refine ih _ ?_ t
    intro q m
    rcases List.mem_cons.mp m with rfl|v
    · obtain ⟨x,h,u⟩ := l s (List.mem_cons_self ..)
      refine ⟨x,List.mem_filter.mpr ⟨h,List.all_eq_true.mpr ?_⟩,u⟩
      intro z hz
      obtain ⟨y,j,r⟩ := (List.mem_append.mp hz).elim (p z) (t z)
      exact List.any_eq_true.mpr ⟨y,j,accepts g a (extend r (extend u b))⟩
    · exact p q v

theorem persists (g : good F) (a : within F A) (b : within F K) (l : live F T) (k : ℕ) :
    wipes A K k T = false := by
  have h (S : Domains) (q : live F S) : S.any List.isEmpty = false := by
    apply List.any_eq_false.mpr
    intro z m
    obtain ⟨x,hx,_⟩ := q z m
    cases z
    · simp at hx
    · simp
  induction k generalizing T with
  | zero => exact h T l
  | succ k ih => rw [wipes,h T l,Bool.false_or,ih (advance g a b [] (by simp [live]) l)]

theorem protectedPair (g : good F) (a : within F A) (l : live F T)
    {I J : List ℕ} (i : ∃ x ∈ I, x ∈ F.image num) (j : ∃ y ∈ J, y ∈ F.image num)
    (k : ℕ) : excludes A T I J k ≠ true := by
  obtain ⟨x,m,u⟩ := i
  obtain ⟨y,n,v⟩ := j
  intro t
  have o := List.all_eq_true.mp (List.all_eq_true.mp t x m) y n
  have b := extend u (extend v a)
  simp only [accepts g a b,Bool.not_true,Bool.false_or,persists g a b (survive g a b l),
    Bool.false_eq_true] at o
end Packed

end

section
-- IndexGate
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Packed
abbrev Store := List (ℕ × List ℕ)
def prepare (a : ℕ) (vs : List ℕ) : Store :=
  ((codes.map fun r => num {r}).filter fun r => a &&& r != 0).map
    fun r => (r,vs.filter fun x => a &&& x == r)
def lookup (S : Store) (r : ℕ) := S.flatMap fun p => if p.1 = r then p.2 else []
def pull (a b d : ℕ) (S : Store) (R : Piece) :=
  (lookup S (num {R})).filter (testX a b d (num {R}))
def bank := prepare (num fixedA) ((tiles 4 univ).map num)

theorem access {D X : Pattern} {R : Piece} (m : domainD D) (p : validAt D R X) :
    num X ∈ pull (num fixedA) (num fixedB) (num D) bank R := by
  have ⟨u,h,v,_⟩ := p
  have e : num fixedA &&& num X = num {R} := by rw [mask,h]
  have t := (mem_sdiff.mp v).1
  have l := labels first t
  have w : R ∈ codes := List.mem_dedup.mp (List.mem_toFinset.mp l)
  have ne : num fixedA &&& num {R} ≠ 0 := by
    rw [mask,Ne,null (sub (show small fixedA from labels first)),inter_eq_right.mpr (singleton_subset_iff.mpr t)]
    exact singleton_ne_empty _
  refine List.mem_filter.mpr ⟨?_,(exactX m.1 u v).mpr p⟩
  apply List.mem_flatMap.mpr
  refine ⟨_,List.mem_map.mpr ⟨num {R},List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨R,w,rfl⟩,bne_iff_ne.mpr ne⟩,rfl⟩,?_⟩
  simp only [ite_true]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨X,u,rfl⟩,beq_iff_eq.mpr e⟩

def trial (a b : ℕ) (S : Store) (D : Pattern) (u : ℕ) :=
  let i := codes[u % 66]?.getD ∅
  let j := codes[u / 66 % 66]?.getD ∅
  let rem := codes.filter fun k => decide (k ∈ cells D ∧ k ≠ i ∧ k ≠ j)
  let L := pull a b (num D) S
  decide (i ∈ cells D ∧ j ∈ cells D) &&
    excludes [a,b,num D] (rem.map L) (L i) (L j) 4

def scan (a b : ℕ) (S : Store) : List Pattern → ℕ → Bool
  | [],_ => true
  | D::ds,u => trial a b S D u && scan a b S ds (u/4356)

theorem locate {a b : ℕ} {S : Store} {ds : List Pattern} {u : ℕ}
    (c : scan a b S ds u = true) {D : Pattern} (t : D ∈ ds) : ∃ v, trial a b S D v = true := by
  induction ds generalizing u with
  | nil => simp at t
  | cons d ds ih =>
    rw [scan,Bool.and_eq_true] at c
    rcases List.mem_cons.mp t with rfl|q
    · exact ⟨_,c.1⟩
    · exact ih c.2 q

def scope := (tiles 4 univ).filter fun D => testD (num fixedA) (num fixedB) (num D)
def order : Nat := 0x13279998d5eb9fe8234ec10e8aa3266f58487143ea5dcabf0fe8540e6fa2b4839bb29dbd8ae8ed25748e13e8eb59e2001d6709ba82241dd36de1e16529de5b9a47899ebd387d73dedef8cc65656e901798cb057d394126f422753403d121530bf2bbc80331fcb60ffad301c7b71422defde3b544d0c1501ad05b768e047d59a6f824dc8079f9188c2c220b9ebfcc967479b7b02015d722afbc4af881d82c3e54735bac41c7fcddf19be5e008bbde554353c3652758437a4d18d9f5d42d111682d34752c7e912777efe8b8ca78bdb66fc0ebd26d134edb3fe8e67215ada431a69dcb2be72d111376afbadfc403af9b3919e1b2a16779b3fccf39a1ecad8af67c0ea83360941b70f9e6ffed07faa11581ef12dac24252ed445c34475c2408cc027d4b0e3aae8f0dd6b4e12941f2f34f7654a06a8bc8c70250cddb6293e2cb1b410aa12be4faa9154fb84bb276d1d7dd9d8840c5c9d04284396171c925ec1a12d58ad2f9b8e396dcee93997d27ee8c7de6ece050aba1ad9f8b71965057c4db4de99832f5f8219a1088aa9bca9d90803533951053d2c9fe893bc8ba5b8e3f88b0fad6f134013f3bf1cc519a4028bdee19b210058e3b5f390a8ae51ac91c54213bef7a79a7f5e51713ca89075a56fec5a2a65eff997c6fb8a634795553a39c36d005a59b86c4249ad97d9cc3777c2a22ae1cf0f31a44c83fd6184fc8b6437f0f70573d066a7f0f210f7bdec0de75cdfe69a7aa51a081aa19ff11ab5866fd6d747496e1f907ce12cda4dfc3994a289d536d6cc5fc36d777afcd99c5c66dac568d13244f7d8185b5f5fa6cede7aadb855a159f9ed770d94dbd425184d97b8bea6c67599dc061036b8073ceb5d9c3ff79b336fb04e95e35b0ff41c398b0b4ecbd389021f49ad4caf9db9ab6b85ca10ac0624e3565009af639d6d04e3cd91dd248a69537905e1c31c7df79a83064a9466bc002a040a2cc2fefd880747c40d5afc8ab5e66730d2dc3b5b9831e93a3732537d2de806a75c0cc965c3bc906a4f22d8c7016a7e71154479e2f8b83f35ce0592c74f3efd415ffe21e50f1ef576612fd82e0eda450b648362193cafd6319ee3f83ed9d5f3262c7ae04e5c9cadb18384f33c315abd6dcfaae8683b464d038c80dba21cd7274a3334fcff43972a9fe20a129caa89d9dd281c8aae138b575a4dd035d371cb827ec2c6d9be924f55a2fa6dc25c36d0b7ead8a4aae59474eb5c77dea1db9c8c21585e0712423505bee154d0bd886f68fbe1c00f59909bda517c29f837bec50384de9fc418ec9657a91f510a426f3dad2485bbcc0de4fe17a18b074cbfb380a13ffb49a90dd91f575ef9b782c4c1ba85fb61ec855ce54802f96ea9929466c56d01f8eddf1ae6fcd5397f05e0f92e23337ac4aed6266c9251b1ed14b362155d4911bd0e931ec58d97ee7953779a0d22b001e82352da677c62885ec087aa56a77c72319ee4a9bf9c49dd221d125805ee2d6789863e9a03541c3ff06b4fc7fa4cf5c5cf3856e518798312b5067a1beb27a50d2910093605090b97776f8aa0496b3a405c6386859dff2a3416c25298d9cc46aa7535b9aa2d1db0294db7ef24d0a2288b168c021869a320f4353aa9a64fcb88db7ff83b9255a94ec0668d7864d05d4e63e9d7dac5b3e1dd8e2e8e69c4bbf92c9ecb0bc6f3d73087f3c5e0d036eeca3097a7603c49b288e97c319121e7c1d4a50cc9ef0bc13e0ae527871b4b7f8ad1cffe6559ff4271846531b21dabecc1e11a1a4aa765e6519923c873bba6a477b0f4ff4cd855c837a7ed588a6568b9850ab2b759b3eb0a21afa281dff72fe96fc76d7c9ec0b31f43b760a9c25c6c4b9c2138623de0332cbf2ba03c10b6742c969723beb38af654609ea2b6578abd9d87e9471573927bf9d79959e0ab52cca72281bc4d84ae231fd673b8b09450803dc7276ea56e04086df8c069e301979040bd87efed6fe1e1e109ebfef62b657fab81f0e724bb6ac31f3f4c5c5238810ee35c0aa97d237c82e79c3d1c1a3d44be0f7053d09d9da86f4ed18b3019d7f9765088c71a7fdc5854d39591d6f00d76e5b714ac4e83090811047e472a19e4a32085bf7806bbe5caabc3227c6b5758a113e38a6878193546537b33265d095fd1c4757c622db54ce0161117bee420b620bab1a31d52e972fb065ab60e08eea888239ba97600e5d366cffbfac1c292cc2e58709c28961d255d0267db26d3bfb543ff5b74545d514980d5f5f6f304a767124e545763e2ab4cb45b5af313f0c71870d84a09cfe299c4019bc7a3cd85dc25766c476af7262cc2245127cc4718500446b50915cac7ba30d046bdefdb2be822b0d6c9d71be8ac59bc8f7029b928aafaced45c2c18c2baa871c079039da3b298cc2ace4ed5084c71e11a26324d5b88a99203674c048f342acfc9b6063e9d29f69d2a316b86e5abbe04518179f234314d69a67de9cd5bc7405ff22f5c681a9dfc2f1041ccc1a4b79b64182ba20e87bb2c80eeacd8bdd1bb5b0808593ae40d7a96fbaea8daf468d1e374b8c59928992cea0d7e8b6e920161b3e0d5918b0fd99f5778254a78bcf04a05aedd206ce8a77872ba75fce546b7578e633447067a7c0855e6dc3839ec4629f384a42c827907eb141634c8d531ab15bde28d688f0907e6f14fe256153823fbff45d61ed87ed8c247fb840cd8bc42f290c47761c7e418904dfc3e37fd0718e7472da3a66299b2f6601eb845e4e595d031a073e99cff5f67fefce70d1d4ed87c6ca03923e39389bc32d76b1ce0767ba22fee96cc4d1ed6add65d1b25fa476f38fbb7ef4084c934a31bd600a6ad28f414bf605e3ae16201fffb2299b5208b39d75cdc0dd7b6b03bab931095b85b98b88766e90e5517d4ad857df3095802e56c14b967faded20f061773862b67792552e9182d059b81b36e529f0e2deb0d6e46192bbea1e42a72dfd973024a327afdae057ecf1a8dacb8487efd951b4b70dc05aaf8668edae3cf4b87bb6431e0371ff755d2f8cf18db0d581d4223780fd37e6b5316df6bf1528b05267af40c9dbe950667d370f6308e302b3c28a8672c1ad46d1211164653c467f9da7bc127c54b7b4e142c426ec03a1a115d00c562a8e437a37a2b471b6476a472730ca0b599e6952af5a41e53425792bae29c37bb1fd747e5934342997e6b6acf686b2695ae10de59a4431313d8aa14ca6f313a7e37dfdfabfc11
def finalCheck := scan (num fixedA) (num fixedB) bank scope order

theorem close (c : finalCheck = true) : ¬ Goal := by
  classical
  intro g
  obtain ⟨D,m,F,a,b,d,u,v⟩ := setGoal g
  have h : D ∈ scope := List.mem_filter.mpr ⟨m.1,(exactD m.1).mpr m⟩
  obtain ⟨w,z⟩ := locate c h
  let H := F.filter small
  have ok : good H := ⟨fun _ j => (mem_filter.mp j).2,v H (filter_subset _ _)⟩
  have anc : within H [num fixedA,num fixedB,num D] :=
    extend (mem_image_of_mem _ (mem_filter.mpr ⟨a,labels first⟩))
      (extend (mem_image_of_mem _ (mem_filter.mpr ⟨b,labels second⟩))
        (extend (mem_image_of_mem _ (mem_filter.mpr ⟨d,tile m.1⟩)) (by simp [within])))
  have atR (R : Piece) (r : R ∈ cells D) :
      ∃ x ∈ pull (num fixedA) (num fixedB) (num D) bank R, x ∈ H.image num := by
    obtain ⟨X,j,k⟩ := u R r
    exact ⟨_,access m k,mem_image_of_mem _ (mem_filter.mpr ⟨j,tile k.1⟩)⟩
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq] at z
  refine protectedPair ok anc ?_ (atR _ z.1.1) (atR _ z.1.2) 4 z.2
  intro t ht
  obtain ⟨R,k,rfl⟩ := List.mem_map.mp ht
  exact atR R (of_decide_eq_true (List.mem_filter.mp k).2).1
end Packed

end

section
-- Tags
open Rows Finset
namespace Packed
def cost (K : List ℕ) (x : ℕ) := (K.dedup.map (fee x)).sum
structure Tag where
  val : ℕ
  load : ℕ
  seen : Bool
  marks : List ℕ

def tag (K C : List ℕ) (x : ℕ) : Tag :=
  ⟨x,cost K x,decide (x ∈ K),C.map fun c => fee c x⟩

def room : List ℕ → List ℕ → List ℕ → Bool
  | t::ts,h::hs,j::js => decide (t+h+j ≤ 2) && room ts hs js
  | _,_,_ => true

def link (A limits : List ℕ) (x y : Tag) :=
  x.seen || y.seen || x.val == y.val ||
  (decide (x.load + fee x.val y.val ≤ 2 ∧ y.load + fee y.val x.val ≤ 2) &&
   room limits x.marks y.marks && A.all fun a => tri a x.val y.val)

variable {F : Family} {A K C : List ℕ} {x y : ℕ}

theorem capacity (g : good F) (w : within F K)
    (u : x ∈ F.image num) (v : y ∈ F.image num)
    (nx : x ∉ K) (ny : y ∉ K) (n : x ≠ y) (z : ℕ) (h : z ∈ x::y::K) :
    cost K z + fee z x + fee z y ≤ 2 := by
  have e := accepts g (base:=K) w (extend u (extend v w))
  rw [accept,Bool.and_eq_true] at e
  have r := of_decide_eq_true (List.all_eq_true.mp e.1 z h)
  rw [List.dedup_cons_of_notMem (by simp [n,nx]),List.dedup_cons_of_notMem ny,
    List.map_cons,List.map_cons,List.sum_cons,List.sum_cons] at r
  unfold cost
  omega

theorem enough (g : good F) (w : within F K)
    (u : x ∈ F.image num) (v : y ∈ F.image num)
    (nx : x ∉ K) (ny : y ∉ K) (n : x ≠ y) (s : C ⊆ K) :
    room (C.map (cost K)) (C.map fun c => fee c x) (C.map fun c => fee c y) = true := by
  induction C with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,room,Bool.and_eq_true]
    exact ⟨decide_eq_true (capacity g w u v nx ny n c
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s (List.mem_cons_self ..))))),
      ih (fun _ h => s (List.mem_cons_of_mem _ h))⟩

theorem linked (g : good F) (a : within F A) (w : within F K)
    (u : x ∈ F.image num) (v : y ∈ F.image num) (s : C ⊆ K) :
    link A (C.map (cost K)) (tag K C x) (tag K C y) = true := by
  by_cases nx : x ∈ K
  · simp [link,tag,nx]
  by_cases ny : y ∈ K
  · simp [link,tag,ny]
  by_cases n : x = y
  · simp [link,tag,n]
  have p := capacity g w u v nx ny n x (by simp)
  have q := capacity g w u v nx ny n y (by simp)
  have fx : fee x x = 0 := by simp [fee]
  have fy : fee y y = 0 := by simp [fee]
  simp only [link,tag,decide_eq_false nx,decide_eq_false ny,Bool.false_or,
    beq_eq_false_iff_ne.mpr n,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by omega,enough g w u v nx ny n s⟩,List.all_eq_true.mpr fun r h => three g (a r h) u v⟩
end Packed

end

section
-- Cache
open Rows Finset
namespace Cached
open Packed
abbrev Bins := List (List Tag)
def has (P : Tag → Prop) (T : Bins) := ∀ b ∈ T, ∃ x ∈ b, P x
def test (f : Tag → Tag → Bool) (T : Bins) (x : Tag) :=
  T.all fun b => b.any (f x)
def sweep (f : Tag → Tag → Bool) (done : Bins) : Bins → Bins
  | [] => done.reverse
  | b::bs => sweep f ((b.filter (test f (done ++ bs)))::done) bs
def empties (f : Tag → Tag → Bool) : ℕ → Bins → Bool
  | 0,T => T.any List.isEmpty
  | k+1,T => T.any List.isEmpty || empties f k (sweep f [] T)
variable {P : Tag → Prop} {f : Tag → Tag → Bool} {T : Bins}
theorem advance (g : ∀ x, P x → ∀ y, P y → f x y = true) (done : Bins)
    (p : has P done) (l : has P T) : has P (sweep f done T) := by
  induction T generalizing done with
  | nil =>
    rw [sweep]
    exact fun q m => p q (List.mem_reverse.mp m)
  | cons s ss ih =>
    have t : has P ss := fun q m => l q (List.mem_cons_of_mem _ m)
    rw [sweep]
    refine ih _ ?_ t
    intro q m
    rcases List.mem_cons.mp m with rfl|v
    · obtain ⟨x,h,u⟩ := l s (List.mem_cons_self ..)
      refine ⟨x,List.mem_filter.mpr ⟨h,List.all_eq_true.mpr ?_⟩,u⟩
      intro z hz
      obtain ⟨y,j,r⟩ := (List.mem_append.mp hz).elim (p z) (t z)
      exact List.any_eq_true.mpr ⟨y,j,g x u y r⟩
    · exact p q v

theorem persists (g : ∀ x, P x → ∀ y, P y → f x y = true) (l : has P T) (k : ℕ) :
    empties f k T = false := by
  have h (S : Bins) (q : has P S) : S.any List.isEmpty = false := by
    apply List.any_eq_false.mpr
    intro z m
    obtain ⟨x,hx,_⟩ := q z m
    cases z
    · simp at hx
    · simp
  induction k generalizing T with
  | zero => exact h T l
  | succ k ih => rw [empties,h T l,Bool.false_or,ih (advance g [] (by simp [has]) l)]

def reject (A K C : List ℕ) (U : Packed.Domains) (k : ℕ) :=
  let T := start A K U
  T.any List.isEmpty || empties (link A (C.map (cost K))) k (T.map (List.map (tag K C)))
def excludes (A : List ℕ) (U : Packed.Domains) (I J : List ℕ) (k : ℕ) :=
  I.all fun x => J.all fun y =>
    let K := x::y::A
    !accept A K || reject A K [x,y] U k

variable {F : Family} {A K C : List ℕ} {U : Packed.Domains}
theorem sound (g : good F) (a : within F A) (w : within F K) (s : C ⊆ K) (l : live F U)
    (k : ℕ) : reject A K C U k = false := by
  let Q := fun x => ∃ n ∈ F.image num, x = tag K C n
  have t := survive g a w l
  have p : has Q ((start A K U).map (List.map (tag K C))) := by
    intro b m
    obtain ⟨b,r,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,h,u⟩ := t b r
    exact ⟨_,List.mem_map.mpr ⟨x,h,rfl⟩,x,u,rfl⟩
  have y : ∀ x, Q x → ∀ z, Q z → link A (C.map (cost K)) x z = true := by
    rintro _ ⟨x,i,rfl⟩ _ ⟨z,j,rfl⟩
    exact linked g a w i j s
  have h : (start A K U).any List.isEmpty = false := Packed.persists g a w t 0
  rw [reject,h,Bool.false_or,persists y p]

theorem protectedPair (g : good F) (a : within F A) (l : live F U)
    {I J : List ℕ} (i : ∃ x ∈ I, x ∈ F.image num) (j : ∃ y ∈ J, y ∈ F.image num)
    (k : ℕ) : excludes A U I J k ≠ true := by
  obtain ⟨x,m,u⟩ := i
  obtain ⟨y,n,v⟩ := j
  intro t
  have o := List.all_eq_true.mp (List.all_eq_true.mp t x m) y n
  have b := extend u (extend v a)
  have h : [x,y] ⊆ x::y::A := by simp
  simp only [accepts g a b,Bool.not_true,Bool.false_or,sound g a b h l,Bool.false_eq_true] at o
end Cached

end

section
-- FinalGate
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Cached
open Packed
def trial (a b : ℕ) (S : Store) (D : Pattern) (u : ℕ) :=
  let i := codes[u % 66]?.getD ∅
  let j := codes[u / 66 % 66]?.getD ∅
  let rem := codes.filter fun k => decide (k ∈ cells D ∧ k ≠ i ∧ k ≠ j)
  let L := pull a b (num D) S
  decide (i ∈ cells D ∧ j ∈ cells D) &&
    excludes [a,b,num D] (rem.map L) (L i) (L j) 6

def scan (a b : ℕ) (S : Store) : List Pattern → ℕ → Bool
  | [],_ => true
  | D::ds,u => trial a b S D u && scan a b S ds (u/4356)

theorem locate {a b : ℕ} {S : Store} {ds : List Pattern} {u : ℕ}
    (c : scan a b S ds u = true) {D : Pattern} (t : D ∈ ds) : ∃ v, trial a b S D v = true := by
  induction ds generalizing u with
  | nil => simp at t
  | cons d ds ih =>
    rw [scan,Bool.and_eq_true] at c
    rcases List.mem_cons.mp t with rfl|q
    · exact ⟨_,c.1⟩
    · exact ih c.2 q

def finalCheck := scan (num fixedA) (num fixedB) bank scope Packed.order

theorem close (c : finalCheck = true) : ¬ Goal := by
  classical
  intro g
  obtain ⟨D,m,F,a,b,d,u,v⟩ := setGoal g
  have h : D ∈ scope := List.mem_filter.mpr ⟨m.1,(exactD m.1).mpr m⟩
  obtain ⟨w,z⟩ := locate c h
  let H := F.filter small
  have ok : good H := ⟨fun _ j => (mem_filter.mp j).2,v H (filter_subset _ _)⟩
  have anc : within H [num fixedA,num fixedB,num D] :=
    extend (mem_image_of_mem _ (mem_filter.mpr ⟨a,labels first⟩))
      (extend (mem_image_of_mem _ (mem_filter.mpr ⟨b,labels second⟩))
        (extend (mem_image_of_mem _ (mem_filter.mpr ⟨d,tile m.1⟩)) (by simp [within])))
  have atR (R : Piece) (r : R ∈ cells D) :
      ∃ x ∈ pull (num fixedA) (num fixedB) (num D) bank R, x ∈ H.image num := by
    obtain ⟨X,j,k⟩ := u R r
    exact ⟨_,access m k,mem_image_of_mem _ (mem_filter.mpr ⟨j,tile k.1⟩)⟩
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq] at z
  refine protectedPair ok anc ?_ (atR _ z.1.1) (atR _ z.1.2) 6 z.2
  intro t ht
  obtain ⟨R,k,rfl⟩ := List.mem_map.mp ht
  exact atR R (of_decide_eq_true (List.mem_filter.mp k).2).1
end Cached

end

section
-- Edges12
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed
namespace Grid
def single (i j : Index) := 2^(j.val*(j.val-1)/2+i.val)
theorem encodeAt {L : List Piece} {x : Piece} {k : ℕ}
    (nd : L.Nodup) (h : L[k]? = some x) : enc {x} L = 2^k := by
  induction L generalizing k with
  | nil => simp at h
  | cons y L ih =>
    obtain ⟨hy,hl⟩ := List.nodup_cons.mp nd
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst y
      have u : enc {x} L = 0 := by
        rw [Packed.zero]
        ext a
        simp only [mem_inter,mem_singleton,List.mem_toFinset,notMem_empty,iff_false]
        rintro ⟨rfl,m⟩
        exact hy m
      simp [enc,u]
    | succ k =>
      rw [List.getElem?_cons_succ] at h
      have v : y ≠ x := by
        intro e
        subst y
        exact hy (List.mem_of_getElem? h)
      simp [enc,v,ih hl h,Nat.pow_succ,Nat.mul_comm]

theorem positions : ∀ i j : Index, i < j →
    codes.dedup[j.val*(j.val-1)/2+i.val]? = some ({i,j} : Piece) := by decide +kernel

theorem unit : ∀ i j : Index, i < j → num {{i,j}} = single i j := by
  intro i j lt
  exact encodeAt (List.nodup_dedup _) (positions i j lt)
theorem anchors : num fixedA = 55358246671311987207 ∧ num fixedB = 10380939536443212289 := by decide +kernel
end Grid

end

section
-- Trio
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed
namespace Grid
theorem orBit (a b : ℕ) (s t : Prop) [Decidable s] [Decidable t] :
    (2*a + (if s then 1 else 0)) ||| (2*b + (if t then 1 else 0)) =
    2*(a ||| b) + (if s ∨ t then 1 else 0) := by
  have mid := Nat.or_div_two (a:=2*a + (if s then 1 else 0)) (b:=2*b + (if t then 1 else 0))
  have low := Nat.or_mod_two_eq_one (a:=2*a + (if s then 1 else 0)) (b:=2*b + (if t then 1 else 0))
  by_cases hs : s <;> by_cases ht : t <;> simp only [hs,ht,ite_true,ite_false,
    or_true,or_false,Nat.add_zero] at mid low ⊢ <;>
    simp only [show 2*a/2=a by omega,show 2*b/2=b by omega,show (2*a+1)/2=a by omega,
      show (2*b+1)/2=b by omega] at mid <;> omega

theorem unionNum (T U : Pattern) : num T ||| num U = num (T ∪ U) := by
  unfold num
  induction codes.dedup with
  | nil => simp [enc]
  | cons r l ih => simp only [enc,mem_union,orBit,ih]

def triple (z i j : Index) := single z i ||| single z j ||| single i j

theorem three (z i j : Index) (m : z < i) (n : i < j) :
    num (({z,i,j} : Piece).powersetCard 2) = triple z i j := by
  have e : ({z,i,j} : Piece).powersetCard 2 =
      ({{z,i}} ∪ {{z,j}} ∪ {{i,j}} : Pattern) := by
    ext R
    simp only [mem_powersetCard,mem_union,mem_singleton]
    constructor
    · rintro ⟨g,h⟩
      obtain ⟨x,y,t,rfl⟩ := card_eq_two.mp h
      have a := g (show x ∈ ({x,y}:Piece) by simp)
      have b := g (show y ∈ ({x,y}:Piece) by simp)
      simp only [mem_insert,mem_singleton] at a b
      rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> simp_all [pair_comm]
    · rintro ((rfl|rfl)|rfl) <;> simp [m.ne,n.ne,(m.trans n).ne]
  rw [e,← unionNum,← unionNum,unit z i m,unit z j (m.trans n),unit i j n]
  rfl

theorem empty : num ∅ = 0 := (null (show small ∅ from empty_subset _)).mpr rfl
end Grid

end

section
-- GridWalk
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed
namespace Grid
abbrev Free := List Index
def rest (L : Free) (i j : Index) := L.filter fun t => t != i && t != j

def walk (p : ℕ → Bool) : ℕ → Free → ℕ → Bool
  | 0,_,x => p x
  | _+1,[],_ => true
  | k+1,z::L,x => L.all fun i => L.all fun j =>
      if i < j then walk p k (rest L i j) (x ||| triple z i j) else true

variable {p : ℕ → Bool} {S : Piece} {L : Free} {k x : ℕ} {X : Pattern}

theorem descend (e : walk p k L x = true) (c : ∀ y, y ∈ S ↔ y ∈ L)
    (a : L.Pairwise (· < ·)) (h : X ∈ tiles k S) : p (x ||| num X) = true := by
  induction k generalizing S L x X with
  | zero =>
    rw [tiles] at h
    split at h
    · simp only [List.mem_singleton] at h
      rw [h,empty,Nat.or_zero]
      exact e
    · simp at h
  | succ k ih =>
    rw [tiles] at h
    split at h
    next g =>
      cases L with
      | nil =>
        obtain ⟨z,u⟩ := g
        exact False.elim (List.not_mem_nil ((c z).mp u))
      | cons z L =>
        obtain ⟨b,d⟩ := List.pairwise_cons.mp a
        have r : S.min' g = z := by
          refine (min'_eq_iff S g z).mpr ⟨(c z).mpr (by simp),?_⟩
          intro y hy
          rcases List.mem_cons.mp ((c y).mp hy) with rfl|t
          · exact le_rfl
          exact (b y t).le
        rw [r] at h
        obtain ⟨A,o,q⟩ := List.mem_flatMap.mp h
        simp only [options,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,List.mem_filter,
          decide_eq_true_eq] at o
        obtain ⟨i,j,⟨fi,fj,zi,zj,ij⟩,rfl⟩ := o
        obtain ⟨T,t,rfl⟩ := List.mem_map.mp q
        have il := (List.mem_cons.mp ((c i).mp fi)).resolve_left zi.symm
        have jl := (List.mem_cons.mp ((c j).mp fj)).resolve_left zj.symm
        rw [walk] at e
        have ee := List.all_eq_true.mp (List.all_eq_true.mp e i il) j jl
        rw [ite_eq_left ij] at ee
        rw [← unionNum,three z i j (b i il) ij,← Nat.or_assoc]
        refine ih ee ?_ (d.filter _) t
        intro y
        by_cases h : y = z
        · subst y
          have n : z ∉ L := fun l => (b z l).false
          simp [rest,n]
        simp [rest,c,h]
    next => simp at h

def covers (p : ℕ → Bool) := walk p 4 (List.finRange 12) 0

theorem covered (e : covers p = true) (h : X ∈ tiles 4 univ) : p (num X) = true := by
  have t := descend (k:=4) (x:=0) (L:=List.finRange 12) e (fun y => by simp)
    (List.sortedLT_finRange 12).pairwise h
  simpa using t
end Grid

end

section
-- Bank
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid
namespace Bank
def data : ℕ := 0xa00800900091242228020024002251050a00800900052241428020024001291088a00800480109812828020012001321088a00800440111821828020011001521050a0080028010a81442802000a002321050a008002401128242280200090025210889004009048012422240100241100510509004009028022414240100240900910889004008850012242240100220c00888609004008450014144240100210c00904a09004004824048422240100110a01210509004002844048414240100091201210888802005088480242220080142114005108802004890480422220080120948010888802004490500414220080110a480105088020030888802182200800c2124004a088020028908804142200800a1148010508802002490900422220080091248010888401041010912022210041040422500508401041010522014210041040412900888401020850112042210040820c04880608401020450094044210040810c02900a08401010850484042210040420c22100608401010450502044210040410c24080a08200840809212402208021020219084208200840405214404208021010119108208200821028242104208020840909108088200820890112402208020812402510108200810890484402208020420948110088200810490502404208020410a48090108100440809222410204011020229085008100440405224420204011010129109008100421048242120204010841109108408100420890122410204010812402910808100410890884410204010421148110408100410490902420204010411248090808080228049012022202008a01140500508080228029022014202008a009409008880802140290a0104202008500944808088080212049090120202008481144408408040124084818108201004900c210842080401220844281402010048814110850080401140904a04022010045009488100880401120908904102010044811484104080200a4088818208200802900c211082080200a2088428240200802881411109008020094090520404200802500a4881010802009209091042020080248124841080a008008800898218280200220012a0908a008008400918128280200210014a05109004008844018218240100220900a09089004008448018128240100210a00a05108802008844600218220080220928009088802008448600128220080210a28005108802005029080144220080140944009088802004831080128220080110c440086088020030490801282200800c1144008608802002851080144220080091444009088401040808898018210041020212a01088401040404918028210041010114a01108401020844118018210040820904a01088401020448098028210040810a02a01108401011048488022210040441114200508401011028888014210040440924200888200841011112202208021040442504108200841010542104208021040413108088200820884118108208020820c05084208200820488098208208020810c03108208200811088488202208020442114204108200810831084108208020410c440882081004410111222102040110404429048081004410109421202040110404231084081004208841281402040108214050850081004204880a82402040108114031090081004110888882102040104421242048081004108510841402040104114440890080802180484c00222020086011150005080802180288c0014202008600925000888040148080898018201005202012a010880401440410981082010051010132100880401420210a8140201005080823210408040128051012042201004a00c408806080401240248484022010048811112104080401180446400182010046009290010880401140310a01082010044814424050080200c8080918028200803202014a011080200c40411182082008031010152101080200c20211282402008030808252108080200a8051014044200802a00c40900a080200a4028848404200802881211210808020098048640028200802600a29001108020094031120208200802481444409005001220048012422140048801100510505001220028022414140048800900910885000a20028042144140028800901109085000920090012422140022802400510505000620048042128140018801101108605000520090022414140012802400910884800a10088480242120028402114005104800910084600128120022402218008604800610088880218120018402124004a04800510084a00144120012402228009084404108044118018110104200904a01084404088048098028110102200a02a01104402208048488022110088201114200504402208028888014110088200924200884402108050484042110084200c22100604402088050502044110082200c24080a04204104024148402108102100a03210104202204029088104108088100944208084202104031084108108082100c44088204104102044148410104102081203210804102202049088120104088081144208404102102051084140104082081444089004089001080912022102240042022500504089001080522014102240042012900884085001049012022102140041140500504085001029022014102140040940900884084801028842104102120040921108084084401048442120102110041111108404048800841212402101220021019084204048400821222410101210020829085004045000851012042101140020c40880604044800884818108101120020c21084204044400884428140101110021411085004042800884620108101090022128405004028800441214404100a20011019108204028400421224420100a10010829109004025000451014044100940010c40900a04024800488818208100920010c21108204024400488428240100910011411109004022800488620208100890012228409006001140000898218180045000012a090860010c0000918128180043000014a051060009400010981281800250000132108860008c00011182181800230000152105060005400010a81441800150000232105060004c0001128242180013000025210885001120050012242140044800c008886050010a0050014144140042800c00904a05000920084018128140024800c01084a050008a0088018218140022800c011086050005200840281441400148014010851050004a0088028242140012801401109084801210048480422120048401114010504801210028880414120048400924010884801110044600218120044400928009084801090048600128120042400a28005104800a10029080144120028400944009084800910090480422120024400948010884800890090500414120022400a48010504800610049080128120018401144008604800510090880414120014401148010504800490090900422120012401248010884408108008898018110204200212a01084408088004918028110202200114a011042081040090981081082041002132100842080840051182081082021001152101041081020090a81401042040802232104041080820051282401042020801252108040888010411122021022200410425041040888010405421041022200410131080840884010211222101022100408429048040884010209421201022100408231084040828010884a02021020a0042114804104082401088890210102090042124404804049000880898018101240022012a01084045000845018018101140020940a010840448008248484021011100211112104040430008446400181010c00209290010840428008904a04021010a0020948810084042400890890410101090021148410404029000480918028100a40012014a01104025000449018028100940010a40a011040248004288484041009100112112108040230004486400281008c0010a290011040228004905204041008a0010a488101040224004909104201008900112484108020910080109120220824402004225005020910080105220140824402004129008820508040090981080814201002132100820504020090a8140081410080223210402030804005118208080c20100115210102030402005128240080c10080125210801410100851012042050404020c40880601410080451014044050402010c40900a01210201028842104048408040921108081210100890812402048402012420510101110201048442120044408041111108401110100890422410044402012410910801091008048212022042440201108500501091008028222014042440200908900881050804084118108041420100c05084201050402084128140041410081405085001030804088098208040c20100c031082010304020880a8240040c10081403109000c102010484c0022030408041115000500c102010288c0014030408040925000880c10100844640018030404020929001080c10080448640028030402010a29001100a102010884a0202028408042114804100a10100884620108028402012218808200910201088890210024408042124404800910100884a10140024402012228409000890804088488202022420102114204100890402088888210022410082124204800851008044604018021440200928101080850804031084108021410081442105000831008048602028020c40200a28081100830804031102208020c10081444089000498040000912422012601000022510500498040000522414012601000012910880454020044018218011500800900a09080452010044600218011480400928009080434020048018128010d00800a00a05100432010048600128010c80400a2800510029402002804214400a500800901109080258040001212422009601000019084a00254020084018128009500800c01084a00252010084600128008e01000048510500238040000644218008d00802200608600234020030044218008c80402218008600194020048042128006500801101108600158040001222414005601000029085100154020084028144005500801401085100152010084a00144004e01000048910880138040000a44242004d00802200a09080134020050044242004c804022280090822101008410981080884040210132100822100804411182080884020110152101021101008210a8140084404020823210402110080421128240084402010825210802051008008898018081440200212a01082031008004918028080c40200114a01101410100845018018050404020940a01081410080449018028050402010a40a01101210100884818108048404020c21084201210080488818208048402010c21108201110100884428140044404021411085001110080488428240044402011411109001051008050112042041440200c04880601050804024148402041410081105210401031008050094044040c40200c02900a010308040280c8404040c10081203210800c101008504c0042030404020c23000600c10080450540044030402010c25000a00a102010290a0104028408040944808080a101008904a0402028404020948810080a10080490520404028402010a48810100910201049090120024408041144408400910100890890410024404021148410400910080490910420024402011248410800890804029088104022420100944208080890402049088120022410081144208400851008050484042021440200c22100600831008050502044020c40200c24080a00492010048480422012480401114010500492010028880414012480400924010880458040000898218011601000012a09080452010050480242011480400c22008600438040000918128010e01000014a05100432010050500144010c80400c24004a0029804000111224200a60100004250510029804000054214400a60100001310908029201008848024200a480402114005100254020024048422009480402412010880252010025200422008d00800a01210500232010090500414008c80400a48010500198040001122218006601000042904a00198040000942128006601000023108600192010088880218006480402124004a00154020044048414005480402422010500152010045200414004d00801201210880132010090900422004c804012480108830011046000182180c0044098000a09083001084a000181280c00420a8000a051030009092000124220c00240980012108830008892000144140c00220a80012105030005092000224140c00141180012105030004892000244220c0012128001210880c009032040c00280300220c8205000600c005052040c0044030012148205001080a01202a040a0404028048098204810080a011026102202020280420a8408804100901204a040904200240481182044104009011046102102100240421284084048008809026810080220220220aa04020050088050468100801402201212a0402008808410852204041400210420c9020104200840a086204041400210182190201042008211052204022400208440c9020088200820a08a20402240020818229020088200482802a040a04040120a0098204810080482404a040904200120901182044104004809602000124220120244881024108004809106204024200120238080005105004808922081104100120224288101104004805602000224140120145081028101004805106408024040120138080009108804804942081204020120124290201100804428032040a020801109014810240900042280320812010801089014820440500028c008a0001224200a30021800050510028051068100204400a01242a04010108024c009200012422009300098001210880243002610240022009049808000490880241212204090420009048418810090800241092210210120009019808001084a0022c009200014414008b000a8001210500223002a1024001400884980800051050022121220811041000884842881011040022111221021021000881980800110860018c008a00022218006300218000904a0018091068100202800602242a04010060014c0092000224140053001180012105001430046102400140050498080008905001412142040a040400504841902009010014109421022010400502980800108510012c009200024422004b00128001210880123004a102400220048498080009108801212142081204020048484290201100801211142102202020048298080011090830009086000181280c00222280006086030005086000281440c0012228000a09080a011032040a02080280420c8204804200a00608a040a0208028018218204804200a00508610220104028012228408808080901105204090240024042148204405000900a08a04090240024028218204405000900908610210120024022228408408400881104620408210022044099020208080881084a204081200220420a90202041008408892204044100210122490201100808209092204024200208142490200901004408e02000182180110224488102084004404e0200028242011012449020208080420960200018128010824448810204800420560200028144010814449020204100283002a040c004400a0c009820500108028210862040414000a08222881008900028116020001224200a04448810240900028111062040224000a04380800050510028109220811014000a04242881010500028056020004214400a01380800110908024c0086000181280090c00c8103000a00242408610210120009088218810204800242089220402420009018608103000a0024049821024002200901244a04020088022c008a000182180088c00c8205000600222408a1021021000888822881020840022210922040441000881860820500060022051821024001400881444a040200500183004a040c00280060c0118205000600182108640804108006082229020088200181160200022218006044508102808200181110640802208006043808000904a0018109420812010800604242902010420018096020004212800602380800110860014c0086000281440050c014810300110014280861022010400508821902020410014208924080240400502860810300110014089821024001400502244a04020050012c008a000282420048c0148205001080122808a1022020200488822902020808012210924080440200482860820500108012091821024002200482444a0402008828011051004802420a00440c40220086028010851005001440a00420c4024004a02800a089004802420a00282140140051028009085006001280a00240c4042004a028008889006002180a00220c40440086028006089008802180a0018214024004a02800508500a001440a0014144042005102800488900a002420a00121440440090814009025110080220500220a44402005014005045110080140500121244402008812011031048022080480420c4220104201200608904802208048018214220104201101105104402240044042144210105001100a089044022400440282142101050010811045202102100420440950088080810810849202101200420420a50088041010412045201104100410480950048100810408831801400180410121460050010810212049200904200408480a50028101010209031800c002804081414600300110048a00490048042201228011401401050048a00290088041401228009402401088044a0051004802420112800c4022008600440a501004802420110288148024090004408d01006002180110228844102084004408a11202102100110194040220086004406205400a02080110134040280090804404a411080820201101284500880808042a005100500144010a800c4024004a00420a50100500144010828824804405000420950100600128010824884410204800420921120210120010819404024004a0042062094012010801081540402800510042052411080810401081484500880410028440890440224000a11021421010500028112210440224000a04288421010500024a002501200422009140094440200880244409104402420009018a04140080a002406205800c002800901284600900088022a0029012004140089400a4440200500224409108404410008818a0424010060022062098014001800881484600900050018480890480220800612021422010420018112410480220800604290422010420014a004501200414005140114440200500144809104802404005028a04140081100140a205800c004400502284600900050012a004901200422004940124440200880124809108804402004828a04240101080120a209801400420048248460090008828009091004804220a00222440140105028005091008804140a00122440240108812011025108082020480420a44202041012005091048024040480122442201100811011045104082100440421244102048011009091044024200440222442101104010809085202101200420222248084084010805085402201040420122250088080810410851201101400410420c5004804201040a085201101400410182150048042010211051200902400408440c5002808201020a089200902400408182250028082004809501004804220120248148024108004808d01005004140120228248044104004805501008804140120148150028101004804d010090042201201282500481008028a00290108014400a28009404400908028410852011014000a10222480240900028052810500204400a0148160030011002804a810900404200a01282600500108024a0085006001280092800c4042004a002444085104081200091022448024108002412501004804220090488148024108002410d01006001280090428844102048002410a1120210120009019404042004a002404d0101200422008a8022401800860022a00310110021800891022441020840022410912011041000884940401401050022122092011041000884540401800860022112211040821000884484480840840022065010110021800881540404801050018a004901080128006280114044008600184108540120108006102225002808200180928105002028006024816003000a001808a810900401800602282600500060014a008500a001440052801440420051001448085108081040051022450028101001412501008804140050488150028101001410d0100a001440050429044202041001410a11402201040050294040420051001408d0101200414004a8022402800908012a005101100242004920224420208080124109140120402004849404024010880121220940120402004845404028009080121124110808202004844845008808080120a501011002420048254040480108822005090420824040880142110882041022004890421044020880122210882080821009090220824200840242108882048021008890221044100840222208882084020811044124102100820440904a08080820810848124101200820420a04a08041020809024130400220820220a04c10005020805044130400140820121204c100088204108500a4101400810420c02a0804202040a0840a4101400810220c02c100060204060840a8201080810121402c10010820211050064102400808440c01a0808202020a088064102400808240c01c1000a020206088068202080808141401c1001101801204826000422060048110a8001050180120284600041406004809128001088180090308600012806002409248001088180088308a0002180600220a248001050180050508600014406001411248001050180048508a00024206001212248001088048810440a4104100122040902a08100804880848064104200122020a01a08101004480850064102400112020c01a0808200440a40406410240011028c00980009080440640406820208011018c0118000860042810500a410140010a040c02a0804200420a4080a410140010828c00a8000510042064080a820108010818c01280004a0028114202208224000a04308088410500028054808208204400a01320208410108024820241304002200904308088820480024063008600012800901320208820088022820281304001400884508088820840022063008a000218008815202088200500181144042082208006043101084104200180948082082028006023202084100600148204413040014005043101088204100140a30086000144005023202088200500128204813040022004845101088208080120a3008a0002420048252020882008820809084124101200820222204904084020805084128201040820122204a080808204088900a4104100810122402a08100820209090064104200808142401a0810101801105026000242060044110c8000860180110304600021806004409148000908180108502a000144060042120c80004a0180108304a0001280600420a1480005101800a08826000242060028210a80005101800608846000218060018211280004a00480940406410420012024c009800108804808c080a410410012022c00a80010500480540406820404012014c011800105004804c080a820402012012c012800108804408c1012410210011022c00c800086004404c1012820202011012c01480009080420941012410120010824c00c80004a00420541012820104010814c0148000510028840882208224000a21021088410500028810240b04004200a2020a01c100110028600882600024200a180210a8000510028053008600014400a012c022800090802484090220824200092102108882048002482084124101200092020c01c1000a00246009026000422009180210c80004a00241240406410420009048c00980010880240640407040028009012c02480010880228409022104410008a10220888208400228208812410210008a040c02c100060022600902a000414008980220c8000860022124080a410410008848c00a8001050022064080b040018008814c0248001050018880884208220800622021108410420018810440b0400180062021201c1000a00186008846000218006180211280004a00180930086000128006022c022800086001488090420824040052202110882041001482084128201040052021401c1001100146009046000414005180211480005100141240406820404005048c01180010500140a40407040044005022c02480010500128809042104402004a20221088208080128208812820202004a041402c100108012600904a00042200498022148000908012124080a820402004848c01280010880120a4080b040042004824c024800108821041110201091100841024408022488021022208201091100840888108022488021021204200854400840828208040d10020818208101130020820608104025401020818108104850020820604104140c01020805104118030040820124204601400820444110084091100810908402084444020406204080e10080810128402098400820244110044092200808908401084488020206208041610080808148401098401011082108104051100442084104100c88010884108202051100422104108080c88010881120082111100422040902098400810880920042112200422020a0109840101081840808213002042061010108540101081810824205002042060410a080c01010482120101111100412080904058400810422420201091100410883009042400810420c2020103440041082300c040c0201028212010091220040a080a0403840101022242020089220040888300a02240101022142020085440040884300c021402008841420201091100221043009042400808840c2020089220022102300a02240100848421020205110021202880110151000848083005805008021111040410144400844440404405440021061010118140200841821024205002021019010160140200828421020203220020a048802100d10008281030098030080209110404100c88008244408084034400208610202180c02008218210282030040208190202600c02006041404041190080181044409042400806040c0808099008018102440a02240100602240808489002018089010114240100602220824109002018088810a02240100602141010485002018084810c021402006020c1010503004018082820c040c02001821204c00850080060828230040c02001482104118030040051024430022401001422204c0089004004a084204601400801241110c01090020048888230042400820824208101111100820908104024488020805204100e10040820128204058400820424204080914400810608102026402020418110084890020810124402602400820224208041114400808608201046402020218110045090040808144401602401011081104084034400442024201101510011022408084091100440890101102488011021410104051100440850101101510011020c10104032200440830202100d100108244080821111004209101010844880108054040426100404201302020984008104841042010344004120248010445100104808c0041190080412020c0105840201041841010113002041060410c040c0201040640404161008041012443004240081028410820085440040a0448020245100102810c008099008040a040c0203840201021841010095004040860420c021402010206408080e10080408144430022401009082208101111100242088104024488009081210082111100242028401084488009041410101111100241050101044510009040c101009122002410302020245100088812200840911002220430021224008088810240980900202220288011024880088808c0045090040222020a01602401008844408084091100221110101102488008805204c00890040220128230042400808484204200854400210610404121400808418204300850080210130404601400808284208201034400208610404140c01008218208301030080208150404600c01006081204080990080182044402122400806080a08041190080182024401142401001881104098030080062024201601402001841404041610080061030202038402001821404058050080060830202600c02001482204100e10040052028401098401001440c10100e10040050890101602401001420c1011803004004a08820405840080128121008261002004905040405840080122240809809002004885040460140082204111040108902088102441002228102202220840108902088088811002228102202120440084c080880828210040b02020814208101228100820508104029208020814108108848100820504104240a08020809104114028200820224204501204020448110088089020810a0840208824082040a204080d0840081022840209420402024811004808a040808a0840108828102020a208041508400808248401094208012082108108049020482084104200a81010888108402049020422204110080a8101088114008220902042204110209420401088094004220a040422021201094208010814408082228100420510101089208010814108442048100420504112080a08010482140101209020412081104054204010422440401089020410882811042204010420c4040102c080410822814040a10010282140100a0a04040a08120403420801022244040088a04040888281202220801022144040084c080408842814021210008841440401089020221042811042204008840c4040088a04022102281202220800848821040204902021202900120130200848085005404840021121040420124080844840404804c08021051010128121000841421044204810021029010150121000828821040202a04020a049002200b02008281050094028400209210404200a8100824840808802c080208510202280a10008214210482028200208290202500a10005041404041288400141044411042204005040c08080a88400141024412022208005022408088888100140890101242208005022208441088100140888112022208005021410108848100140848114021210005020c10109028200140828214040a10002821204a008484000a0828228040a10002482104114028200091024428022208002422204a0088820008a084204501204002241110a01088100088888228042204020828208101209020820a08104028281020809204100d08200820228204054204020428204080a0c08081050810202a21002041411008888810081022440250220402022820804120c08080850820104a21002021411004908820080824440150220801208110408802c080482024201201302012022408088089020480890101202281012021410108049020480850101201302012020c1010802a040480830202200b02010828408082209020420a1010108828101080940404250820042023020209420401048810440102c0804120250010483020104808a0041288400412021401054210010414410101228100410504114040a1001040a40404150840041022442804220401028810840084c08040a0450020283020102810a0080a8840040a041402034210010214410100a4820040850421402121001020a408080d0840040824442802220800a08220810120902028208810402828100a08121008220902028202840108828100a04141010120902028105010104830200a040c10100a0a0402810302020283020088812400880890202220428022222040088810440940881002220290012022810088808a0049088200222021201502208008848408088089020221210101202281008809204a0088820022022822804220400848820440084c08021051040422120400841420450084840021023040450120400828820840102c080208510404240a08008214208501028400208250404500a08005081204080a88400142044402222204005080a080412884001420244012422080028811040940284000a20242015012100028414040415084000a10302020342100028214040540484000a0830202500a10002482204100d08200092028401094208002440c10100d08200090890101502208002420c1011402820008a088204054204002281210082508100089050404054204002222408094088100088850404501204022040980400c000d08809021100c4040422020a804100200d088012a010403000c220049804034000308800c6010130000c21040980200c00610840a021080c8040421020a8021002061084022a0084030044210089802034001108400c60082300044202481800484000d08091060011100184202302400484000d0808c088011100184202282200442060108089090012041804140881044100200d0502200610404800c140841042100206105021006084088044140809400502000d0502024801404018414028024190200030500901106404004414008920190100110500125006408000c120901048080200d0482400620204800c12020c808080200d0480830808200980412010c202080c1010480132020203000c11090104804020610442400620108804411020c80804020610440831010100980411010c404040c1010440232020103004410290140800a000d040a40482002401840c080a400484000d030202880111001840c0484040484000d0301200609210000c0c04440404440061030110061111000440c008a20184400110300129006210000c0a05002419020003028110062110804040a040c80800a000d028103080802818040a010c202032010102801320200c8000c0a003480804a000302800d0808428040409050044190100110241200621204040409040c80800900610241031010024180409010c404031010102402320200c40044090034808089001102400d101042404040828822040402601020a109008200980404228220184201010108909006204040402250120190100110088c108080d0004402224480803100110049405006408000c01230440403400030048a120200c8000c00c90140804a00030032404820224004400c88220404421010032109008210840400c50140250200030031404811404004400c28220844201010030909021204040422030204400c000d0880c00610130000c22024204400906010880900610424040421030204200c00610840c00608230004421028204200a06010840a006084280404202282800502000d080890a0014040184140284040502000d0500a00609408000c140244040501006105009006114040044120841042080260104821021082030404120840182084210104820248012041804120300241884000304809006212040404120109201881010104800c6009210000c11088104404026010442202110103040411088018404421010442025001108180411030044184400110440a006211080404110109401842010104400c601111000441028812040090601040a105008028180410230440400c000d0408c10808030018410228480800a000d0408a1080802818041022448080090061040891101002418040c088204400c000d0302200610130000c0c084204200c0061030210060823000440a090204800a000d0282400620128000c0a08408420320101028202880110818040a0504040502000d0281400609408000c0a04440404420601028110210610804040a010a201842010102800ca009408000c09090204800900610242400620224004409088084403101010242029001204180409050404050100610241400611404004409048404048106010241202106204040409010a401881010102400ca0114040044082882804100200d020a10a0084008184022842802100c011008a1060080d0004402244180184400110088c088061100044012882804100c003004a2060100d0000c01248180188400030048c09006210000c00c88280410120030032204810424040400c84280210220110032105008428040400c48180248400030031106011110004400c30440404c00030030c10808230004400c30240248400030030c08811110004400c28480804a00030030a10808428040400c244808089001100309110104240404220411804014000a88809022100a40802220212804100400a888014a010402801222005180402c000488800a6010150001221041180201400508840a022080a808022102128021004050884024a008402808221009180202c002088400a60082500082204481800884000a88111060021100142204302400884000a8810c088021100142204282200842050088109090022041402140881084100400a85022005104050012140841082100405085021005084090082140811400902000a85020448024040142140280281502000485009012054040082140091201501002085001450054080012120901088080400a84824005202050012120214808080400a84808508082011402120114202080a20084801520202028012110901088040405084424005201090082110214808040405084408510101011402110114404040a20084402520201028082104901408012000a841240482004401420c0812400884000a830204880211001420c0484080884000a830120050a21000120c04440808440050830110051211000820c00922014440020830014900521000120a05002815020004828110052210808020a0414808012000a828105080804814020a011420202a020082801520200a800120a002c808052000482800b08084480802090500481501002082412005222040802090414808011005082410510100441402090114404029020082402520200a4008209002c808091002082400b1010444080208488220404045008212109008201140204428220144202008110909005204080202450120150100208090c108080b0008202424480802900208051405005408001201430440402c00048050a120200a8001200a9014080520004802a404820244008200a8822040444200802a109008211080200a50140290200048029404812404008200a282208842020080289090222040802220302084014000a8880c00510150001222024208401105008880900510444080221030208201400508840c00508250008221028208201205008840a005084480802204282800902000a881090a0024040142140284080902000a8500a0050a4080012140244080901005085009005124040082120841082080450084821022082028802120840142084420084820448022041402120300281484000484809005222040802120111201481020084800a600a210001211088108404045008442202210102880211088014404442008442045002108140211030048144400208440a005221080802110111401442020084400a60121100082104881204011050084121050080481402104304404014000a8410c108080500142104284808012000a8410a1080804814021042448080110050841091101004414020c0882084014000a830220051015000120c08420820140050830210050825000820a0902088012000a828240052014800120a084088202a0200828204880210814020a0504080902000a828140050a40800120a04440808420500828110220510808020a0112201442020082800aa00a4080012090902088011005082424005202440082090880884029020082420490022041402090504080901005082414005124040082090484080881050082412022052040802090112401481020082400aa0124040082084882804100400a821210a0084010142024842802100a02080921060080b0008202444180144400208090c088051100082014882804100a00480522060100b0001201448180148400048050c09005210001200a8828041014004802a204810444080200a8428021024020802a105008448080200a48180288400048029106012110008200a30440405400048028c10808250008200a30240288400048028c08812110008200a28480805200048028a10808448080200a244808091002080289110104440802
def column (i : ℕ) := (data >>> (66*i)) &&& 73786976294838206463
def slot (x : ℕ) := 11*((x ^^^ (x >>> 32)) % 4093)
def page0 : ℕ := 0x19180000000000000000000d7a640000000039e00000000000000260260c9000000000000000000000000000000000001024000009af69c00000b6a26c0054305ab376780092c000000000000030de51bd20000000000000000000000001a4800d22540000000001140000024c6b0a180000000000359001864000e10000003b00000000000000844000b581e000000000000013b8001800011700001b000002356544de00000094000000be800000000003d0000000e55711345a000000000000001a400000000000675b9c00000000000002860010b0000005ae00000000001b24a9c74000001d9000c7fbac002c75a2000000000000000000015a6680028300000000000000000002130018ac9f0c89a0cd40028bace000000007ce001578000000000000000000000000001ba000000000001e9800000000000000000000058d000001dc0001ec00000000000002ed8000000000000000000197b8d2740000005b5aa0017aeecd7b920000005e800084309cc4000006e20002a2cc0000000000000086a000003aa000000002a90001f106800000000000000014f400000000a94000008bef98000004fa000a68000000026394500000000000000ccc000000000000004100000000000540000003e20000027680000000007807172000d5000000002b0bbebe897c00000000000048004bac78002546bf87800000166000d882e00000000000000000d80002ea214002128cc0014508853600000000000002f30002dac58004990000000034200192f1408f000d840000000180800000b020d0004c30003f0006590018c8000002de0000000023a000001e2054001fd0007b20000045a9e600046e654e8000001b40001e000000001530001b20007e80000000000000137ad458a8d800bb4001b5c500000029c00000189da21ff000000000000000000000000196c00000000758003670003f8f180038e000740006b0000005c5000001b40007b929800000652000000210000000000000003000000b140000031f07231c0000000000096800d96e10c0800000000004970011850200000000000000000002488f03ae00000000000000004575ba000006507bf04400090000002e18000b8000004de2893d0003d700080e6abc900069c003d21a1ba80000000000000000000988000000000000025a48c001558004a000000000000fcb770b40017d8e5915000480000006ef7ec002109ca9d4004b800069ade80000000239993001a1000477000000001e60018040000000000240800000000000007a80000000000000000000000a32e9000984000005bf000ad400000000e28000004a200000000001a963d800c8400000000000002598eb00000000000001a935c800cde000006a9224000119b7000002550008785324f800000000c400045c002bf800000134000970000011eb1d000d1942280000000000000002b92e000000001e00008217740020828262c00000b0eebc00000000c30bc800608e6c0000017800000000938000002a400000297800000000002fe00113c0000000000130b28000000f500084036000000bde1e400000ad20030c0e72226640058f0003800009900046800000c1200000000000000000000000000061a8a2001fa0000000000000000000175a910000006f80000181000000668000000000000006a000000a50000002ec000000000015680013da840000069800105ea800000000000000000001bf8000000009980075800000000000000000001c600203000918000000003d2000005fa0000124d800000002368000000000000000000000000a5a0019b80052a0000000074d37c0056b000002f7000000bfc000007898bc00000d840000000075c000618001de4e00000000172c000310000000060603b030cdc3349d83c3b800a3e00000000024000000009fe1b4000cb00122a5d58b000001ed0c400000000000000003160000016592aa65908000000000000001fd3400000000000001998000001f58c0003ffa9e00000000a38000c15a000088c000e2000000001d84650c0003cad6e0007668100000000000000eb40000090400052d24000000000000004d6250000011d80013b000098000000000000014f78a002fb800dc2002370000006ac00000000002ca0000000001900000179c000000000021e800c9e62800000b2a000000ea0005eb59b146c0001ec00029d16c000003a4ae4002ca4882900000051a00000000000000000000000000054820a00054800000000000000000000021800072156002bc2000000000000002b51a000001e5800145b17388000009c8002f700000000000662cb400000d9c00000000000000000002633b00008700000000000cfe00140c89b786600007f00000000000000bd80034e4ee0000000000000000453000000000000dc458000000008a8000150000025400a000000000005f200000000000000000479918aac3000ba0000003050019e400000000000005d64f600000000c2c9652b000000000004ce0b4002ff800000000000000000021922000027c000002720000000000000024800001ac4003900000000013c67c000000009bb4c4bfda20000000000000153400000000003198000000000029e000000edcd10006cc002db0000005180032e000000000007d000000000000772c4001978005f8000000000009b5514a4b06a18000001c600187eb059a854002902aa0001ca961851f179000000000000006290000015f8000000008e62500000000000582002e50000000008f0002c0000000002fc000000000000000016e000000000820000000000000000000000000998001210000004891b000044add52b09b2000000762000000000e2000de00005800000000a3200000000044002f98003f2948004a50013d8dab57b9b89a2380013d9d4000003520000003a000000000008e000000000000c3d0b800a1e2fdb25d300000000000b68000004b0d3a00000000000000006550c8e38000007c800000148038ec00000043200000000000000dc0003f0001ad8000019a800000000de0003fd88a000002c85a1a7c002bc000000000bb000038000b8000000000175d4000001d400000000000000016fc81800000000000000000000af00000000000c2800000000001005318005e20000005e58cfac001c0b8c00000000a08000000000002a800000000000003b90000033e000b2e00053800000000001f373ec909fe7a0006ec000b7000b98e4800992000000000000000000000019ea88000000000000000000019d644e6000006ad0006b67a800000000000000000014b0000000000051d00000279000000000b6000000000000f3000000003ba4340000000000044000000768001510b16d800000000000306ef800000000298001b8000005b200025400000000000004a1000000c829090c000000004560000034c000034000002cd708001187d1424db00000191a14800c249a800000000000000000000012ba704375d40000065cbe000000626c0d8d80000000000000000002690000004250b00075600000000000000000000000002a80058600000000000000006ba625752609e50000000000045e0016fb79000000978000000000056e00000176ecc86e0000000076a00108800aba000000000000000048e39fb5974991000000244199cd6b0001de000000ae800000000000000000030557e0000000031700055c00000c7ac06208ed0000000026900000050d37000001060000000002b8000000000000000000000000001b500015f000000000200009829400078c000000e6001938000006e4000df29300000000052000a742880033e000000000013140000626400000000000000eaca9000002170008c0000005bb3de00000000000000000000017c4000000000002180078e00000000486000004bb000000000000000000044200091400582d2a0011e000000064000000000000020e000000002ae7d20014100047400041b563d07380019200000000000aae0030e80000000000000bca00000000000000d40008994080000000000000000980000001041d2000003f500012c00000000002486aeb4778c0000000061c000000000022a000000000002246f60009126b828000005923be6506b000485058004d400000086000001b6400000000002cd800000000cea99000001540000005ec0000000000000000000002e0b7c000002cf000000cf00027c00000000000000000003325b8402158008060000050000000000000972af800231000000001c4c4600000000d940016c800d8200000000000001f70000000000000087600000000000000c1800000000000000000000038c9a79f8000003dc3c53f000000000000de000000000000014380010e0000025b1ec001ae000000000000003cf000bec003f983e000379c18700000066100000000000000000918000000056d3215840007e800000001b7000a1a00000000001098006d300000000000aaa7dc00000d573c0000000000000000000000000544baa0000056d00000000000000a3c0000000136c0000000121432a41000c080000000000000000000000000004d000169000b9000000000000c00000000700000037a000000000009f938a53800001330003f60000000000000000000000000000000000000026c3535e609000081000002d68000000027b80000000044c39000000001d0000000000000008ff0bb96000000000004ce0000030b24a001fe5800008b70700060ecec5d0000000030648d0d4000000000003c800000000002b7b940000001b80040a00000000000003110000000000000000000000000000000cf0008e400000000000299a8800da5449a7800000002bc00008000000000000001010000000000000061c000000000000007a80000045000189000000fe8008800000000000000000000000dc2ee000490000006372ce7f00000017c36c005c7000000000000000032680000000000000836000000000000000046300000000000000000005de000002d58000000035f000d1e58400000000329145e22520000007b000000000006b4000726800000032380000000000000000000000000000000000000021000000001068000001ca000002e8000000000000000000006900000000523abe0000043f00000000000496ce40000000013c939b9000002f00000cc0580003b00000000000000d34000000002d400000000000898000000019e800216cac000000000000009c00000000000d5e00167000000002bb80045200000000000fc5f8000d76003748006e800000000000110000000000016a000000002ec800000000000000003140054944da30000000000000000000184e1d00000000000000a78a157d0002ac0000020153fac00000000000000000000001d08000000032900000158c00000001b7c00000000002ae000001084081190001f400000000c680000000000c0000000000000000001b5c0009d000000000000013280000b000000002b0000000b8be500000000000000002bd8009340000000002800295ca00000000000000000000000000000000000004a00023000000000559000000b18000000036d8003c8000b8000b3e00000000000680000000000000014600000000000000001f6b83000002a5bb7bb00000064490738c000000000000023ba0200000000654000ca800000000b480000000000000da2000000000007740000040e0000059300000294901000c982700000000233b870000000009300000000000b9c000faaf00007640000000000000000738000129f000061800000000228000001400000053e00071681d260010948fe72258e3c00177d1a00000000000000000000010000029200000000000d1200000000000001af00000000000080256a20000000000000010f2c9a7800000580000000000000000000097e91c00000000000e98000000029b000d251c4000006da0000000000050000054b520000000000000000000b70001448009b851c0000054e00000000000000005b0000f8147345000000debb646c0000065364f3f4000000000004b000000000000000000029900000000000000000000000000000000000000063c004efd420000002f000af4e600026ce6800000000000000000002c0000006ba00097000000002d207a001138920000000002f8008de0a000000c22000000000000000015100000000239cdc0000000006c2332280000132c000008d23e40000005600000092a2f0f8000000000000003000000000643000000001fe000001a0ae2010000004b770a0d4000000001b1e7000000000000000000035115c00000000000000000000000011f000000000000000000000000046c000348002760000000049e001251becea0000013d1552b40000000000000000000000000001c200000000013001a6c000000000001e20f444000001421640000015e1bb2200000000000000000000002c88000000035b2e300000000000204000000bd00119000000000002df00000000000000000000000000000000000067e00000000000000001599c2000002e1712000000004120000040d000434000004380000000034600000000000000000008920002800049a0000014b000002910005977a0005470000000060d000000004070000003a000b3a0020e8000e6003498000000000000000000000000442002328000000000000096a00000000000000000fb00000000046000000003300000000000048102000000052a7000279000001a38000000018e4230000000000000000000000c5a000000000000001f6310000000f800000ab400000000000000000000000000000000000000000bf7590000000002c000001730005730000000046b0000035500000000000000000000000000002b00000059e0000001a00000000424000bf00018419822d5c0000000028a80000000000000a4a000000633ced700000000000000554000000002337a29fe2e800000001bb42fc9409c250005625e000000001a8c000009d6002168590000000000000107b428002e440d0006b001b0c00000000b14000000000000048f000e60000000000000000000000000000000000000d9000000006c7d6a000000000000000000019a0000064c0000000041c8d0000e1e960000000000000158969ca4daa000000627eeaded3000000002092ec000000000000000000006000042800000a0ce5e078001aba9c000ab000002d2800000000000000014c0002d6000000001e1000000000c20000000020b00000000000000000340000000034c80000000000000000ae800000000c29728000004c31c8000013640024c0000000000092a0000000072a000000000000000000000000000000000001255c46320000059c000000000000000000000000000295000000000000000000010a00035c000ce00000000000000000001881522d4001d1dfe00073400000dbba980000000000000000000000000000000f400000001560000702543696480000000000238000000004433ec0006740543e000003627229600000000023800000001a21d4318000c940000031a000002f2890002c4000000000006733f66e85b0000016dc0037300041c00487000e4c000003b4000f0000000e040024f0000000000000000000000000000000000000000067000102a021a2000000003bc6d2000000000003d08b800cc80036f0000000000000000000000000a74000ee000ddf6aa22000084001eec0b000000002bb00000000000a7200000000000185a455b0000003a8000000000053b000dc4001740000006980000063800000
def page1 : ℕ := 0x36500000000000000000000000000000054100000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000ce0000000000000000000000000000000000000000000033e800000000000000000000000000000000000000000005eb0000000000000000000000000000003d60000027d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054695e00000000000000000009fc00000000000000000000000000000000000000570000df80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c000000000000000000000000000000000001b780000000000000000002c60000000000000000000213c5e0000000000000000000000000000000000000000051e000000000000019ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000657000000000000000000000000000000000000000000000000000000000000000000000e8800000000000f88000000000000000000000000000000000000000000000000000000000b6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cc000006c6a0a0022680000000000000000000000000000000021e00000000000000000000000000000000000000000000b12002f600000000000000000000000000000000000000000000000000000000000000000000000000000000000b90000000000033b800000000000000000000000000000000000000000000000000000000000154c00000000000000001ae000000000000000000000000000000000000005830000000000000000000000000000000000000000000000000000000000000000000017b4001a500000000000000000000005b000000000000000000000000000048b00000000000000000000000010a00000000000000000622000000000000000000000000000000000000000000000000000000000000669000e2000000000000000000000033c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060700000000000000000000006ea000000000000000000000000000000000000000000000000000000000000000dc8000000000000012f000000000000000007af108000000000000000000000000000000000000000000000000000177d6600000000000000418000000000000000000000000000000000000000018ec00000000d54000000000000000000000000000000000004cd0000000000000000000000000000000000000000000000000000000000000000000006fc00000000000003db43ac8800000000000005cf000e90000000000000000000000000000000000006769c00000000000000000000000000000000000032f800000000000000000000000000000000000000d8c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046a00000000001814000000000030e0000000000000000000000000af2001a1800000000000000000000000000000000000000000000000000000000000000000000000000000002e6000000000000000056c000000000006a4000000000000000000000000000000b66000000000000000000000000000000000000000f70000000000000000000000000000000009d200000000000000000000000000000000000000000dc00000054000000000000000000000000000000000000000000000c40000000000000000000000000000000001420000000000010a800000000000000010c4000000013c400000000000000000000000000000000000000000002fa800000000000000000000000000000000000000000000000000000000000142c000000000000000000000000608000000000000000000000000000000000b620000000000000000000000000000000000000000000000000000000000000000000000066d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001684003d500000000000000000000000018f8000000000000000000000000000000000000000000000060b0000000000000000000000000fa800000000000004c600000000000cba00000000000000000c6c78000000000000000047500000000000000000000000000000000000127400000000000005c00fc000000000000000000000000000000000000000009260000000000000000000000000004a20000000034000000000000000001388000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a50006a0000000000000000000000000000000000000000000000000000000000000000000000002b4000000002970000000058e00000000000000000000000000000000000000000000000000000008f000000000000cd800000000000000000000000000044e00000000aca000000000000000000000000000000000001a5000000000000000000000000000000000000000000000000000000000047c00000000d34000000002b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b32000003b3000000001ed00000000000000000000000010d8000000000000000000000000000b74000000000000000066c000000be0000000000034b0000000000000000000000000000000000011f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000229000000000000000000000000000000000000000001518000000000000000000000000000000000007c2000000000018e8000000000000000000000000000000000000000000028500000000000000000000000009577f4000000000000000000000000000000000000000000000000000000000000000003620006d400000000000000000000000000000000000000000000001ddcb40000000000000000000000000000000009c800000000000000000000000000000000000000000000002eb800000000c600000198c000000000000000000000000000000000000000000000000000174400000000e2ebd00000000000000000001f98000000000000000000000000000000000000000000000000000000000000000005af001968000000000000000000000000000000002bb0000000000000000000259000000000000000000000038200000000000000000000000000033a0000000000065c0000000000000000000000000000000000000000000082a00000000000000000000000000000000000000668000000000000000000000000000000000000000000000000000000000000000000a9c0000069c00000000000000000000000000000000000000000000da000000000000000000000000000000000000000000000000002987f600000697000000000000000000000000000000000000ad80000000000000000000000002e0000000aa000000000000000012b000000000000004f90000000000000000000000000000000000000012480000000000000001a0c000000000000000000000000000000000000000000000000000000000000000000004e7001a380000000000000000000000000000000000000000000000000000000000000000018400000000000000000000000000000000000000000000000000000000000000000000000000000000db000000000001a2f080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687000000000000000000000000000000000000002740000000000000000000000000afa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000137492001460000000000000000000000000000a0e0027d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a90000000000099e000000008fe00000000000000000000000033d8000000000000000000000000000000000000000000047a0000016f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c4000000000000000000000000000000000000e9c000005dc000000000000000000000000000000000000000000000000000000000000000000000000000000000052700000000000000000000000000000000000000000000001a800000000000000000000000006900000000000000000105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006580044b00000000000000000000c0000000000000018d0000000000000000000000000000000000000004f00000000000000000000000000000000000037280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015080000145800000000000000000000000000000000000000000000000000000000000000000000000000000003ec000000005a8000000000000000000000095a0000000000000000000000000000000000000000000000000000001b68000000000000000000000000000000000000000000000000000000000000000b3000000000000002a6000000000000000000045800000000000000000000000017c8000000000000000000000000000000000000000000000000000000000000000000000000018e000000798000000000000000035400000000000000003450000000000000000000000000000000000000000000000000000000000000001ef0000012f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045500000000000000000000000000000000000000000479cac0000000000000000462000000000007c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b800000000000000000000000000000000000000000001fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000556000000004be00000000000000000000000000000000000000000000978000000000000000068600000000000000000688000000000000000000000000000000001f200000000000000000000006580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d0000000000000000000000000000000341000000000000000000035600000000000000000000000000000000000000000000000000000000000010380051400000000574001ad1c0000000000000000000000000000000000000000000003a500000000000001aa00000000000000000000000002250000000026c7915f00000000000000000000000000000000000047e00000000000c92000000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000005b9000000000000000000000000068400000000000000000000000000000000000000000001ff0007840000028700000333800d8000000000000000000000000000000000000000000000002d70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ef0000000000080535800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e800000000005f000000000000000000000000000000000000000000000000efc00000000000003860000000000000116400000000c5400000000000000000000000000000000000413000000000000000000000000000000000000ac8000000000000000000000043000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015a0000000000000000000000000000000000005720000000000000000000000a420000000000000000000000000000000000000055e00000000000000000000000000000026d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052e000000000000000000000000000000000000000000000000000000000144c0000000000000000468000000000000000000000000000590a7e000e88000000000000086800000000000000000000000000000000000000000000000000000000000000000000000000cb00020c0000000000000000000000000000000000005ce000000000000000000000000000000000000000000000000000000000000000000000005330000000000073a000000000005940000000000000000000000000000000000000000000000000001bb400000c2a000000000000000000000000000000dc6000000000008b0000000000000000000000000000000000000000000000000000000000000
def page2 : ℕ := 0x1afc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046e0000000000000000000000000000000000028880000000000000000002fe00000000000000000000004f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001598000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000294000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025b000000000000000000000079a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018680000000000000000f040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0c00000000000000000000000000000000000000db8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088c0000000000000000000000000000000000000000000000000000000000000000000000025300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180c00000000000000000000000000000000000000000000000000000000000094600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001af00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018d4000000000000000000000000636000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000366800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051000000000000000000006600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000115800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def page3 : ℕ := 0x64100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000732000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dcc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def lookup (x : ℕ) :=
  let n0 := (page0 >>> slot x) &&& 2047
  if x = column n0 then n0 else
  let n1 := (page1 >>> slot x) &&& 2047
  if x = column n1 then n1 else
  let n2 := (page2 >>> slot x) &&& 2047
  if x = column n2 then n2 else
  let n3 := (page3 >>> slot x) &&& 2047
  n3
def a : ℕ := 55358246671311987207
def b : ℕ := 10380939536443212289
def eligible (x : ℕ) := decide
  (tally 2 (a &&& x) = 1 ∧ a &&& b &&& x = 0 ∧ 1 ≤ tally 3 (b &&& x) ∧ tally 3 (b &&& x) ≤ 2)
def safe (x : ℕ) := !eligible x || (lookup x < 1776 && column (lookup x) == x)
def stage (i : Index) :=
  let t := (List.finRange 12).tail
  t.all fun j => if i < j then walk safe 3 (rest t i j) (0 ||| triple 0 i j) else true
theorem combine (h : ∀ i ∈ (List.finRange 12).tail, stage i = true) : covers safe = true :=
  List.all_eq_true.mpr h
end Bank

end

section
-- Transfer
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

end

section
-- Rename
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Slice
namespace Transfer
def hits (f : Col → Label) (x : ℕ) := ∃ i, num (eqPairs (f i)) = x
def present (z : ℕ) := ∃ f, goodTable f ∧ hits f a ∧ hits f b ∧ hits f z

theorem existsThird (g : Goal) : ∃ z, testD a b z = true ∧ present z := by
  obtain ⟨P,i,j,k,h,r,s,_,_,_,u⟩ := catalogGoal.mp g
  obtain ⟨f,q,e⟩ := (reprIff _).mp h
  have z := (exactD u.1).mpr u
  rw [anchors.1,anchors.2] at z
  exact ⟨_,z,f,q,⟨i,by rw [e,r];exact anchors.1⟩,⟨j,by rw [e,s];exact anchors.2⟩,k,congrArg num (e k)⟩

def rename (p : Equiv.Perm Index) (f : Col → Label) := fun i => ren p (Equiv.refl Sym) (f i)
theorem take (p : Equiv.Perm Index) (s : E) {f : Col → Label} (t : hits f (code p s)) :
    hits (rename p f) (code id s) := by
  obtain ⟨i,e⟩ := t
  have r := inj (labels (f i)) (tiny p s) (e.trans (numeric p s).symm)
  have j : send p (eqPairs (rename p f i)) = send p (patt s) :=
    (renEdges p (Equiv.refl Sym) (f i)).trans r
  have k : eqPairs (rename p f i) = patt s := Finset.map_injective _ j
  exact ⟨i,(congrArg num k).trans (each s)⟩
end Transfer

end

section
-- Pass
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Slice
namespace Transfer
def readAt (r : ℕ) (i : Index) : Index := Fin.ofNat 12 ((r >>> (4*i.val)) &&& 15)

structure Pass where
  toRows : ℕ
  fromRows : ℕ
  target : E

def among (z y : ℕ) := y == a || y == b || y == z
def verify (L R : E) (ok : ℕ → Bool) (z : ℕ) (t : Pass) :=
  let p := readAt t.toRows
  (List.finRange 12).all (fun i => readAt t.fromRows (p i) == i) &&
  code id L == a && code id R == b &&
  among z (code p L) && among z (code p R) && among z (code p t.target) &&
  ok (code id t.target)

theorem transport {z : ℕ} {L R : E} {ok : ℕ → Bool} {t : Pass}
    (v : verify L R ok z t = true) (g : present z) :
    ∃ w, ok w = true ∧ present w := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at v
  obtain ⟨⟨⟨⟨⟨⟨h,l⟩,r⟩,u⟩,x⟩,y⟩,w⟩ := v
  have e : Function.LeftInverse (readAt t.fromRows) (readAt t.toRows) :=
    fun i => h i (List.mem_finRange i)
  let p := Equiv.ofBijective (readAt t.toRows) (Finite.injective_iff_bijective.mp e.injective)
  obtain ⟨f,q,h1,h2,h3⟩ := g
  have m (s : E) (a1 : among z (code p s) = true) : hits (rename p f) (code id s) := by
    apply take
    simp only [among,Bool.or_eq_true,beq_iff_eq] at a1
    rcases a1 with (k|k)|k
    · rw [k];exact h1
    · rw [k];exact h2
    · rw [k];exact h3
  exact ⟨_,w,rename p f,renGood p (fun _ => Equiv.refl _) _ q,l ▸ m L u,r ▸ m R x,m _ y⟩

def probe (L R : E) (ok : ℕ → Bool) (find : ℕ → Pass) (z : ℕ) :=
  !testD a b z || verify L R ok z (find z)
end Transfer

end

section
-- Route
open Rows Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Transfer
namespace Route
def L : E := [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (9, 10), (9, 11), (10, 11)]
def R : E := [(0, 1), (3, 4), (0, 6), (1, 6), (2, 7), (5, 8), (3, 9), (4, 9), (2, 10), (7, 10), (5, 11), (8, 11)]
def reps : List ℕ := [342344103676084488, 180501369391153170, 180505750224764946, 180514525010722834, 180515628783239186, 181345240236689410, 181349621086816258, 181358398003480578, 182484297842769922, 182678539852841090, 182686206306566146, 183522410699423762, 184736097561493506, 184931417653250050, 184946789879136258, 185774193366269970, 189230899497811970, 189433898626711682, 190277780209401874, 324476915162284044, 324481296061956108, 324488975598223372, 324490079370739724, 325952593958354952, 325965753335562248, 325965891307126792, 326607764367429896, 326655043908550664, 326678133111670920, 327074378271948812, 328855148958863624, 329347730197452812, 329889106564218892, 329910680184422796, 331034372545184140, 333340040384102408, 333420305261283464, 334392693407350796, 334405475195945356, 335528085057181708, 337776603483341196, 342344087695265800, 342344099414151176, 342344120880726280, 342414589080633480, 342414605593085960, 342414609855021192, 342837639470254088, 342837656047194120, 343401675584831624, 434052075400282144, 434658971052198048, 436906355641567392, 441391246796210208, 451488066369028192, 451488096298008736, 1191484027421590532, 1193757383659095428, 1198239390489904132, 1207035209707947040, 1207035225687983360, 1207035242843079936, 1441754722909429824, 1441758966873989184, 1441767883360247872, 1443975496951406596, 2450278190074183688, 2472484993935493256, 2594251682376583170, 2607586486350251396, 3459107595809194380, 4650251390384619524, 4657006790362480644, 4665799730879144192, 4776071805297248392, 6917864383116744716, 6917865486923334028, 9516141611473977348, 13835380246549370892, 18483124826186318096]
def target0 : E := [(0, 3), (2, 4), (5, 6), (2, 7), (4, 7), (5, 8), (6, 8), (1, 9), (1, 10), (9, 10), (0, 11), (3, 11)]
def target1 : E := [(0, 2), (1, 3), (4, 6), (5, 7), (5, 8), (7, 8), (4, 9), (6, 9), (1, 10), (3, 10), (0, 11), (2, 11)]
def target2 : E := [(0, 2), (1, 3), (5, 6), (4, 7), (5, 8), (6, 8), (4, 9), (7, 9), (1, 10), (3, 10), (0, 11), (2, 11)]
def target3 : E := [(0, 2), (1, 3), (5, 6), (5, 7), (6, 7), (4, 8), (4, 9), (8, 9), (1, 10), (3, 10), (0, 11), (2, 11)]
def target4 : E := [(0, 2), (1, 3), (4, 6), (4, 7), (6, 7), (5, 8), (5, 9), (8, 9), (1, 10), (3, 10), (0, 11), (2, 11)]
def target5 : E := [(0, 2), (1, 5), (3, 6), (4, 7), (4, 8), (7, 8), (3, 9), (6, 9), (1, 10), (5, 10), (0, 11), (2, 11)]
def target6 : E := [(0, 2), (1, 5), (4, 6), (3, 7), (4, 8), (6, 8), (3, 9), (7, 9), (1, 10), (5, 10), (0, 11), (2, 11)]
def target7 : E := [(0, 2), (1, 5), (4, 6), (4, 7), (6, 7), (3, 8), (3, 9), (8, 9), (1, 10), (5, 10), (0, 11), (2, 11)]
def target8 : E := [(0, 2), (4, 5), (1, 6), (4, 7), (5, 7), (3, 8), (3, 9), (8, 9), (1, 10), (6, 10), (0, 11), (2, 11)]
def target9 : E := [(0, 2), (1, 4), (3, 6), (5, 7), (5, 8), (7, 8), (1, 9), (4, 9), (3, 10), (6, 10), (0, 11), (2, 11)]
def target10 : E := [(0, 2), (4, 5), (3, 6), (1, 7), (4, 8), (5, 8), (1, 9), (7, 9), (3, 10), (6, 10), (0, 11), (2, 11)]
def target11 : E := [(0, 2), (1, 3), (5, 6), (4, 7), (4, 8), (7, 8), (1, 9), (3, 9), (5, 10), (6, 10), (0, 11), (2, 11)]
def target12 : E := [(0, 2), (4, 5), (4, 6), (5, 6), (1, 7), (3, 8), (3, 9), (8, 9), (1, 10), (7, 10), (0, 11), (2, 11)]
def target13 : E := [(0, 2), (1, 5), (4, 6), (3, 7), (4, 8), (6, 8), (1, 9), (5, 9), (3, 10), (7, 10), (0, 11), (2, 11)]
def target14 : E := [(0, 2), (4, 5), (4, 6), (5, 6), (3, 7), (1, 8), (1, 9), (8, 9), (3, 10), (7, 10), (0, 11), (2, 11)]
def target15 : E := [(0, 2), (1, 3), (4, 6), (5, 7), (4, 8), (6, 8), (1, 9), (3, 9), (5, 10), (7, 10), (0, 11), (2, 11)]
def target16 : E := [(0, 2), (4, 5), (4, 6), (5, 6), (3, 7), (1, 8), (3, 9), (7, 9), (1, 10), (8, 10), (0, 11), (2, 11)]
def target17 : E := [(0, 2), (1, 4), (5, 6), (5, 7), (6, 7), (3, 8), (1, 9), (4, 9), (3, 10), (8, 10), (0, 11), (2, 11)]
def target18 : E := [(0, 2), (1, 3), (4, 6), (4, 7), (6, 7), (5, 8), (1, 9), (3, 9), (5, 10), (8, 10), (0, 11), (2, 11)]
def target19 : E := [(1, 2), (0, 3), (5, 6), (4, 7), (4, 8), (7, 8), (5, 9), (6, 9), (1, 10), (2, 10), (0, 11), (3, 11)]
def target20 : E := [(1, 2), (0, 3), (4, 6), (5, 7), (4, 8), (6, 8), (5, 9), (7, 9), (1, 10), (2, 10), (0, 11), (3, 11)]
def target21 : E := [(1, 2), (0, 3), (5, 6), (5, 7), (6, 7), (4, 8), (4, 9), (8, 9), (1, 10), (2, 10), (0, 11), (3, 11)]
def target22 : E := [(1, 2), (0, 3), (4, 6), (4, 7), (6, 7), (5, 8), (5, 9), (8, 9), (1, 10), (2, 10), (0, 11), (3, 11)]
def target23 : E := [(0, 3), (4, 5), (1, 6), (2, 7), (2, 8), (7, 8), (1, 9), (6, 9), (4, 10), (5, 10), (0, 11), (3, 11)]
def target24 : E := [(0, 3), (4, 5), (2, 6), (2, 7), (6, 7), (1, 8), (1, 9), (8, 9), (4, 10), (5, 10), (0, 11), (3, 11)]
def target25 : E := [(0, 3), (4, 5), (1, 6), (1, 7), (6, 7), (2, 8), (2, 9), (8, 9), (4, 10), (5, 10), (0, 11), (3, 11)]
def target26 : E := [(0, 3), (2, 4), (2, 5), (4, 5), (1, 6), (7, 8), (7, 9), (8, 9), (1, 10), (6, 10), (0, 11), (3, 11)]
def target27 : E := [(0, 3), (4, 5), (2, 6), (1, 7), (1, 8), (7, 8), (4, 9), (5, 9), (2, 10), (6, 10), (0, 11), (3, 11)]
def target28 : E := [(0, 3), (1, 4), (1, 5), (4, 5), (2, 6), (7, 8), (7, 9), (8, 9), (2, 10), (6, 10), (0, 11), (3, 11)]
def target29 : E := [(1, 2), (0, 3), (4, 6), (5, 7), (5, 8), (7, 8), (1, 9), (2, 9), (4, 10), (6, 10), (0, 11), (3, 11)]
def target30 : E := [(0, 3), (2, 4), (2, 5), (4, 5), (1, 7), (6, 8), (6, 9), (8, 9), (1, 10), (7, 10), (0, 11), (3, 11)]
def target31 : E := [(1, 2), (0, 3), (1, 5), (2, 5), (4, 7), (6, 8), (6, 9), (8, 9), (4, 10), (7, 10), (0, 11), (3, 11)]
def target32 : E := [(1, 2), (0, 3), (4, 6), (5, 7), (4, 8), (6, 8), (1, 9), (2, 9), (5, 10), (7, 10), (0, 11), (3, 11)]
def target33 : E := [(1, 2), (0, 3), (1, 4), (2, 4), (5, 7), (6, 8), (6, 9), (8, 9), (5, 10), (7, 10), (0, 11), (3, 11)]
def target34 : E := [(1, 2), (0, 3), (1, 4), (2, 4), (6, 7), (5, 8), (5, 9), (8, 9), (6, 10), (7, 10), (0, 11), (3, 11)]
def target35 : E := [(0, 3), (4, 5), (2, 6), (2, 7), (6, 7), (1, 8), (4, 9), (5, 9), (1, 10), (8, 10), (0, 11), (3, 11)]
def target36 : E := [(0, 3), (1, 4), (1, 5), (4, 5), (6, 7), (2, 8), (6, 9), (7, 9), (2, 10), (8, 10), (0, 11), (3, 11)]
def target37 : E := [(1, 2), (0, 3), (4, 6), (4, 7), (6, 7), (5, 8), (1, 9), (2, 9), (5, 10), (8, 10), (0, 11), (3, 11)]
def target38 : E := [(1, 2), (0, 3), (1, 4), (2, 4), (6, 7), (5, 8), (6, 9), (7, 9), (5, 10), (8, 10), (0, 11), (3, 11)]
def target39 : E := [(1, 2), (0, 3), (1, 5), (2, 5), (4, 7), (6, 8), (4, 9), (7, 9), (6, 10), (8, 10), (0, 11), (3, 11)]
def target40 : E := [(1, 2), (0, 3), (1, 4), (2, 4), (5, 6), (7, 8), (5, 9), (6, 9), (7, 10), (8, 10), (0, 11), (3, 11)]
def target41 : E := [(0, 3), (2, 5), (4, 6), (4, 7), (6, 7), (2, 8), (5, 8), (1, 9), (1, 10), (9, 10), (0, 11), (3, 11)]
def target42 : E := [(0, 3), (2, 5), (4, 6), (2, 7), (5, 7), (4, 8), (6, 8), (1, 9), (1, 10), (9, 10), (0, 11), (3, 11)]
def target43 : E := [(0, 3), (2, 4), (2, 6), (4, 6), (5, 7), (5, 8), (7, 8), (1, 9), (1, 10), (9, 10), (0, 11), (3, 11)]
def target44 : E := [(0, 3), (1, 4), (5, 6), (5, 7), (6, 7), (1, 8), (4, 8), (2, 9), (2, 10), (9, 10), (0, 11), (3, 11)]
def target45 : E := [(0, 3), (1, 5), (4, 6), (1, 7), (5, 7), (4, 8), (6, 8), (2, 9), (2, 10), (9, 10), (0, 11), (3, 11)]
def target46 : E := [(0, 3), (1, 4), (5, 6), (1, 7), (4, 7), (5, 8), (6, 8), (2, 9), (2, 10), (9, 10), (0, 11), (3, 11)]
def target47 : E := [(0, 3), (1, 5), (2, 6), (1, 7), (5, 7), (2, 8), (6, 8), (4, 9), (4, 10), (9, 10), (0, 11), (3, 11)]
def target48 : E := [(0, 3), (2, 5), (2, 6), (5, 6), (1, 7), (1, 8), (7, 8), (4, 9), (4, 10), (9, 10), (0, 11), (3, 11)]
def target49 : E := [(0, 3), (1, 4), (2, 6), (2, 7), (6, 7), (1, 8), (4, 8), (5, 9), (5, 10), (9, 10), (0, 11), (3, 11)]
def target50 : E := [(2, 3), (4, 5), (1, 6), (1, 7), (6, 7), (0, 8), (0, 9), (8, 9), (4, 10), (5, 10), (2, 11), (3, 11)]
def target51 : E := [(2, 3), (1, 4), (1, 5), (4, 5), (0, 6), (7, 8), (7, 9), (8, 9), (0, 10), (6, 10), (2, 11), (3, 11)]
def target52 : E := [(2, 3), (1, 4), (1, 5), (4, 5), (0, 7), (6, 8), (6, 9), (8, 9), (0, 10), (7, 10), (2, 11), (3, 11)]
def target53 : E := [(2, 3), (4, 5), (1, 6), (1, 7), (6, 7), (0, 8), (4, 9), (5, 9), (0, 10), (8, 10), (2, 11), (3, 11)]
def target54 : E := [(2, 3), (0, 4), (1, 6), (1, 7), (6, 7), (0, 8), (4, 8), (5, 9), (5, 10), (9, 10), (2, 11), (3, 11)]
def target55 : E := [(2, 3), (1, 4), (1, 6), (4, 6), (0, 7), (0, 8), (7, 8), (5, 9), (5, 10), (9, 10), (2, 11), (3, 11)]
def target56 : E := [(1, 2), (0, 5), (3, 6), (4, 7), (4, 8), (7, 8), (1, 9), (2, 9), (3, 10), (6, 10), (0, 11), (5, 11)]
def target57 : E := [(1, 2), (1, 4), (2, 4), (0, 5), (3, 7), (6, 8), (6, 9), (8, 9), (3, 10), (7, 10), (0, 11), (5, 11)]
def target58 : E := [(1, 2), (0, 5), (4, 6), (4, 7), (6, 7), (3, 8), (1, 9), (2, 9), (3, 10), (8, 10), (0, 11), (5, 11)]
def target59 : E := [(2, 3), (0, 5), (4, 6), (4, 7), (6, 7), (2, 8), (3, 8), (1, 9), (1, 10), (9, 10), (0, 11), (5, 11)]
def target60 : E := [(2, 4), (0, 5), (3, 6), (2, 7), (4, 7), (3, 8), (6, 8), (1, 9), (1, 10), (9, 10), (0, 11), (5, 11)]
def target61 : E := [(2, 4), (0, 5), (2, 6), (4, 6), (3, 7), (3, 8), (7, 8), (1, 9), (1, 10), (9, 10), (0, 11), (5, 11)]
def target62 : E := [(0, 4), (3, 5), (2, 6), (1, 7), (1, 8), (7, 8), (2, 9), (6, 9), (0, 10), (4, 10), (3, 11), (5, 11)]
def target63 : E := [(0, 4), (3, 5), (2, 6), (1, 7), (2, 8), (6, 8), (1, 9), (7, 9), (0, 10), (4, 10), (3, 11), (5, 11)]
def target64 : E := [(0, 4), (3, 5), (1, 6), (1, 7), (6, 7), (2, 8), (2, 9), (8, 9), (0, 10), (4, 10), (3, 11), (5, 11)]
def target65 : E := [(1, 2), (3, 5), (4, 6), (0, 7), (1, 8), (2, 8), (0, 9), (7, 9), (4, 10), (6, 10), (3, 11), (5, 11)]
def target66 : E := [(0, 3), (4, 5), (2, 6), (1, 7), (1, 8), (7, 8), (4, 9), (5, 9), (0, 10), (3, 10), (2, 11), (6, 11)]
def target67 : E := [(0, 3), (1, 4), (1, 5), (4, 5), (2, 6), (0, 8), (3, 8), (7, 9), (7, 10), (9, 10), (2, 11), (6, 11)]
def target68 : E := [(0, 2), (1, 5), (3, 6), (4, 7), (4, 8), (7, 8), (1, 9), (5, 9), (0, 10), (2, 10), (3, 11), (6, 11)]
def target69 : E := [(1, 2), (1, 4), (2, 4), (0, 5), (3, 6), (7, 8), (0, 9), (5, 9), (7, 10), (8, 10), (3, 11), (6, 11)]
def target70 : E := [(1, 2), (0, 3), (1, 4), (2, 4), (5, 6), (7, 8), (7, 9), (8, 9), (0, 10), (3, 10), (5, 11), (6, 11)]
def target71 : E := [(1, 2), (4, 5), (3, 6), (0, 7), (1, 8), (2, 8), (4, 9), (5, 9), (3, 10), (6, 10), (0, 11), (7, 11)]
def target72 : E := [(1, 2), (4, 5), (1, 6), (2, 6), (0, 7), (3, 8), (4, 9), (5, 9), (3, 10), (8, 10), (0, 11), (7, 11)]
def target73 : E := [(2, 4), (3, 5), (2, 6), (4, 6), (0, 7), (3, 8), (5, 8), (1, 9), (1, 10), (9, 10), (0, 11), (7, 11)]
def target74 : E := [(0, 3), (1, 4), (1, 5), (4, 5), (2, 7), (0, 8), (3, 8), (6, 9), (6, 10), (9, 10), (2, 11), (7, 11)]
def target75 : E := [(1, 2), (0, 3), (1, 5), (2, 5), (6, 7), (4, 8), (4, 9), (8, 9), (0, 10), (3, 10), (6, 11), (7, 11)]
def target76 : E := [(1, 2), (0, 3), (1, 4), (2, 4), (6, 7), (5, 8), (5, 9), (8, 9), (0, 10), (3, 10), (6, 11), (7, 11)]
def target77 : E := [(1, 2), (4, 5), (4, 6), (5, 6), (0, 7), (3, 8), (1, 9), (2, 9), (0, 10), (7, 10), (3, 11), (8, 11)]
def target78 : E := [(1, 2), (0, 3), (1, 5), (2, 5), (4, 6), (7, 8), (4, 9), (6, 9), (0, 10), (3, 10), (7, 11), (8, 11)]
def target79 : E := [(1, 3), (2, 4), (2, 6), (4, 6), (5, 7), (5, 8), (7, 8), (0, 9), (1, 10), (3, 10), (0, 11), (9, 11)]
def get0 (x : ℕ) : Pass :=
  if x < 182678539852841090 then
    if x < 181345240236689410 then
      if x < 180782294611787906 then
        if x < 180514525010722834 then
          if x < 180505750224764946 then
            ⟨205163983024656, 205163983024656, target1⟩
          else ⟨205163983024656, 205163983024656, target2⟩
        else if x < 180515628783239186 then
          ⟨205163983024656, 205163983024656, target3⟩
        else ⟨205163983024656, 205163983024656, target4⟩
      else if x < 180795448084136066 then
        if x < 180786675428884610 then
          ⟨205163982963216, 205163982963216, target1⟩
        else ⟨205163982963216, 205163982963216, target2⟩
      else if x < 180797103742910594 then
        ⟨205163982963216, 205163982963216, target3⟩
      else ⟨205163982963216, 205163982963216, target4⟩
    else if x < 181358398003480578 then
      if x < 181349621086816258 then
        if x < 181345787828504578 then
          ⟨205163983024656, 205163983024656, target5⟩
        else ⟨205163982963216, 205163982963216, target5⟩
      else if x < 181350168711661570 then
        ⟨205163983024656, 205163983024656, target6⟩
      else ⟨205163982963216, 205163982963216, target6⟩
    else if x < 182484297842769922 then
      if x < 181358949889738754 then
        ⟨205163983024656, 205163983024656, target7⟩
      else ⟨205163982963216, 205163982963216, target7⟩
    else if x < 182484849729282050 then
      ⟨205163983024656, 205163983024656, target8⟩
    else ⟨205163982963216, 205163982963216, target8⟩
  else if x < 184931417653250050 then
    if x < 183522410699423762 then
      if x < 182959465073999890 then
        if x < 182686206306566146 then
          ⟨205163983024656, 205163983024656, target9⟩
        else ⟨205163983024656, 205163983024656, target10⟩
      else if x < 182967679136047106 then
        ⟨205163982963216, 205163982963216, target9⟩
      else ⟨205163982963216, 205163982963216, target10⟩
    else if x < 184736097561493506 then
      if x < 183522958290976898 then
        ⟨205163983024656, 205163983024656, target11⟩
      else ⟨205163982963216, 205163982963216, target11⟩
    else if x < 184736649464520706 then
      ⟨205163983024656, 205163983024656, target12⟩
    else ⟨205163982963216, 205163982963216, target12⟩
  else if x < 185774193366269970 then
    if x < 185212890498992130 then
      if x < 184946789879136258 then
        ⟨205163983024656, 205163983024656, target13⟩
      else ⟨205163983024656, 205163983024656, target14⟩
    else if x < 185228264872353794 then
      ⟨205163982963216, 205163982963216, target13⟩
    else ⟨205163982963216, 205163982963216, target14⟩
  else if x < 189226501533876226 then
    if x < 185774740974338178 then
      ⟨205163983024656, 205163983024656, target15⟩
    else ⟨205163982963216, 205163982963216, target15⟩
  else if x < 189227051273166850 then
    ⟨114871772664096, 113845007044896, target10⟩
  else ⟨114871773647136, 113845007106336, target10⟩
def get1 (x : ℕ) : Pass :=
  if x < 217338852883563524 then
    if x < 216494982038028300 then
      if x < 189714825995091986 then
        if x < 189433898626711682 then
          if x < 189231449270132738 then
            ⟨205163983024656, 205163983024656, target16⟩
          else ⟨205163982963216, 205163982963216, target16⟩
        else if x < 189437197059964930 then
          ⟨205163983024656, 205163983024656, target17⟩
        else ⟨170108740707156, 170112515580756, target10⟩
      else if x < 190277780209401874 then
        if x < 189718674167373826 then
          ⟨205163982963216, 205163982963216, target17⟩
        else ⟨170108740707411, 170112515703636, target10⟩
      else if x < 190278329948176514 then
        ⟨205163983024656, 205163983024656, target18⟩
      else ⟨205163982963216, 205163982963216, target18⟩
    else if x < 216775907258662980 then
      if x < 216508137657597964 then
        if x < 216499362871640076 then
          ⟨205163983024641, 205163983024641, target1⟩
        else ⟨205163983024641, 205163983024641, target2⟩
      else if x < 216509241430114316 then
        ⟨205163983024641, 205163983024641, target3⟩
      else ⟨205163983024641, 205163983024641, target4⟩
    else if x < 216789060731011140 then
      if x < 216780288075759684 then
        ⟨205163982963201, 205163982963201, target1⟩
      else ⟨205163982963201, 205163982963201, target2⟩
    else if x < 216790716389785668 then
      ⟨205163982963201, 205163982963201, target3⟩
    else ⟨205163982963201, 205163982963201, target4⟩
  else if x < 218707268152328260 then
    if x < 217352010650354692 then
      if x < 217343233733690372 then
        if x < 217339400475378692 then
          ⟨205163983024641, 205163983024641, target5⟩
        else ⟨205163982963201, 205163982963201, target5⟩
      else if x < 217343781358535684 then
        ⟨205163983024641, 205163983024641, target6⟩
      else ⟨205163982963201, 205163982963201, target6⟩
    else if x < 218477910489612292 then
      if x < 217352562536612868 then
        ⟨205163983024641, 205163983024641, target7⟩
      else ⟨205163982963201, 205163982963201, target7⟩
    else if x < 218478462376124420 then
      ⟨205163983024641, 205163983024641, target8⟩
    else ⟨205163982963201, 205163982963201, target8⟩
  else if x < 219551138998910988 then
    if x < 218988193373487116 then
      if x < 218714934603956228 then
        ⟨205163983024641, 205163983024641, target9⟩
      else ⟨205163983024641, 205163983024641, target10⟩
    else if x < 218996407433437188 then
      ⟨205163982963201, 205163982963201, target9⟩
    else ⟨205163982963201, 205163982963201, target10⟩
  else if x < 220729710206271492 then
    if x < 219551686590464068 then
      ⟨205163983024641, 205163983024641, target11⟩
    else ⟨205163982963201, 205163982963201, target11⟩
  else if x < 220730262109298692 then
    ⟨205163983024641, 205163983024641, target12⟩
  else ⟨205163982963201, 205163982963201, target12⟩
def get2 (x : ℕ) : Pass :=
  if x < 324476915162284044 then
    if x < 225224511876251652 then
      if x < 221802921665757196 then
        if x < 221241618798478340 then
          if x < 220975517910188036 then
            ⟨205163983024641, 205163983024641, target13⟩
          else ⟨205163983024641, 205163983024641, target14⟩
        else if x < 221256992903405572 then
          ⟨205163982963201, 205163982963201, target13⟩
        else ⟨205163982963201, 205163982963201, target14⟩
      else if x < 225220113912315908 then
        if x < 221803469273825348 then
          ⟨205163983024641, 205163983024641, target15⟩
        else ⟨205163982963201, 205163982963201, target15⟩
      else if x < 225220663651606532 then
        ⟨114871772663841, 113845007044866, target10⟩
      else ⟨114871773646881, 113845007106306, target10⟩
    else if x < 225743554294579212 then
      if x < 225462626926198852 then
        if x < 225225061648572420 then
          ⟨205163983024641, 205163983024641, target16⟩
        else ⟨205163982963201, 205163982963201, target16⟩
      else if x < 225465925359419396 then
        ⟨205163983024641, 205163983024641, target17⟩
      else ⟨170108739724116, 170112515580741, target10⟩
    else if x < 226306508508889100 then
      if x < 225747402466828292 then
        ⟨205163982963201, 205163982963201, target17⟩
      else ⟨170108739724371, 170112515703621, target10⟩
    else if x < 226307058247663684 then
      ⟨205163983024641, 205163983024641, target18⟩
    else ⟨205163982963201, 205163982963201, target18⟩
  else if x < 326607764367429896 then
    if x < 325952593958354952 then
      if x < 324488975598223372 then
        if x < 324481296061956108 then
          ⟨205163983024656, 205163983024656, target19⟩
        else ⟨205163983024656, 205163983024656, target20⟩
      else if x < 324490079370739724 then
        ⟨205163983024656, 205163983024656, target21⟩
      else ⟨205163983024656, 205163983024656, target22⟩
    else if x < 325965753335562248 then
      if x < 325957111727079432 then
        ⟨205163983024656, 205163983024656, target23⟩
      else ⟨202698608883216, 202698608883216, target21⟩
    else if x < 325965891307126792 then
      ⟨205163983024656, 205163983024656, target24⟩
    else ⟨205163983024656, 205163983024656, target25⟩
  else if x < 328836458335059976 then
    if x < 326678133111670920 then
      if x < 326655043908550664 then
        ⟨205163983024656, 205163983024656, target26⟩
      else ⟨205163983024656, 205163983024656, target27⟩
    else if x < 327074378271948812 then
      ⟨205163983024656, 205163983024656, target28⟩
    else ⟨205163983024656, 205163983024656, target29⟩
  else if x < 329326160872734732 then
    if x < 328855148958863624 then
      ⟨205127943477096, 205128195135096, target27⟩
    else ⟨205163983024656, 205163983024656, target30⟩
  else if x < 329347730197452812 then
    ⟨196856731800936, 202655366882361, target15⟩
  else ⟨205163983024656, 205163983024656, target31⟩
def get3 (x : ℕ) : Pass :=
  if x < 342344087695265800 then
    if x < 334392693407350796 then
      if x < 331033268738594828 then
        if x < 331032302907838728 then
          if x < 329910680184422796 then
            ⟨205163983024656, 205163983024656, target32⟩
          else ⟨205163983024656, 205163983024656, target33⟩
        else if x < 331032440883660936 then
          ⟨171115834405716, 186595727648391, target5⟩
        else ⟨171120112595796, 186595727648871, target7⟩
      else if x < 333340040384102408 then
        if x < 331034372545184140 then
          ⟨202698608883216, 202698608883216, target23⟩
        else ⟨205163983024656, 205163983024656, target34⟩
      else if x < 333420305261283464 then
        ⟨205163983024656, 205163983024656, target35⟩
      else ⟨205163983024656, 205163983024656, target36⟩
    else if x < 337774541898076424 then
      if x < 335527260398307464 then
        if x < 334405475195945356 then
          ⟨205163983024656, 205163983024656, target37⟩
        else ⟨205163983024656, 205163983024656, target38⟩
      else if x < 335528085057181708 then
        ⟨171120111551316, 186587674585191, target4⟩
      else ⟨205163983024656, 205163983024656, target39⟩
    else if x < 337775503971194892 then
      if x < 337774679337093256 then
        ⟨171115832378196, 186587422926471, target1⟩
      else ⟨171120110568276, 186587422926951, target3⟩
    else if x < 337776603483341196 then
      ⟨100609712169876, 179328955458951, target1⟩
    else ⟨205163983024656, 205163983024656, target40⟩
  else if x < 342414622735796232 then
    if x < 342414589080633480 then
      if x < 342344103676084488 then
        if x < 342344099414151176 then
          ⟨205163983024656, 205163983024656, target41⟩
        else ⟨205163983024656, 205163983024656, target42⟩
      else if x < 342344120880726280 then
        ⟨205163983024656, 205163983024656, target0⟩
      else ⟨205163983024656, 205163983024656, target43⟩
    else if x < 342414605593085960 then
      if x < 342414593341523976 then
        ⟨205163983024656, 205163983024656, target44⟩
      else ⟨202698608883216, 202698608883216, target0⟩
    else if x < 342414609855021192 then
      ⟨205163983024656, 205163983024656, target45⟩
    else ⟨205163983024656, 205163983024656, target46⟩
  else if x < 343401676117442824 then
    if x < 342837656047194120 then
      if x < 342837639470254088 then
        ⟨196848137935146, 193687528644921, target15⟩
      else ⟨205163983024656, 205163983024656, target47⟩
    else if x < 343401675584831624 then
      ⟨205163983024656, 205163983024656, target48⟩
    else ⟨205163983024656, 205163983024656, target49⟩
  else if x < 343401706052714632 then
    if x < 343401688369004808 then
      ⟨35271169440666, 35275445664666, target48⟩
    else ⟨202698608883216, 202698608883216, target22⟩
  else if x < 360470527809159186 then
    ⟨202698608883216, 202698608883216, target34⟩
  else ⟨205163983024641, 205163983024641, target19⟩
def get4 (x : ℕ) : Pass :=
  if x < 365939477203386706 then
    if x < 362683840656982032 then
      if x < 361985908477575184 then
        if x < 360483692017614866 then
          if x < 360482588245098514 then
            ⟨205163983024641, 205163983024641, target20⟩
          else ⟨205163983024641, 205163983024641, target21⟩
        else if x < 361981322257809424 then
          ⟨205163983024641, 205163983024641, target22⟩
        else ⟨205163983024641, 205163983024641, target23⟩
      else if x < 361994688323960848 then
        if x < 361994481366614032 then
          ⟨202698608883201, 202698608883201, target21⟩
        else ⟨205163983024641, 205163983024641, target24⟩
      else if x < 362601377014272272 then
        ⟨205163983024641, 205163983024641, target25⟩
      else ⟨205163983024641, 205163983024641, target26⟩
    else if x < 364848761603641616 then
      if x < 363103106571436050 then
        if x < 362706930130633808 then
          ⟨205163983024641, 205163983024641, target27⟩
        else ⟨205163983024641, 205163983024641, target28⟩
      else if x < 364830070979837968 then
        ⟨205163983024641, 205163983024641, target29⟩
      else ⟨205131970008936, 205128195135111, target27⟩
    else if x < 365376527216415762 then
      if x < 365354889172221970 then
        ⟨205163983024641, 205163983024641, target30⟩
      else ⟨196925451273576, 202655366882451, target15⟩
    else if x < 365917834863706130 then
      ⟨205163983024641, 205163983024641, target31⟩
    else ⟨205163983024641, 205163983024641, target32⟩
  else if x < 370434272214909266 then
    if x < 367063169564148050 then
      if x < 367061237902623824 then
        if x < 367061030938890512 then
          ⟨205163983024641, 205163983024641, target33⟩
        else ⟨171111807873876, 186595727648376, target5⟩
      else if x < 367062065757557778 then
        ⟨171120364254036, 186595727648886, target7⟩
      else ⟨202698608883201, 202698608883201, target23⟩
    else if x < 369449102280246352 then
      if x < 369333652762542096 then
        ⟨205163983024641, 205163983024641, target34⟩
      else ⟨205163983024641, 205163983024641, target35⟩
    else if x < 370421421706838034 then
      ⟨205163983024641, 205163983024641, target36⟩
    else ⟨205163983024641, 205163983024641, target37⟩
  else if x < 373803476356056144 then
    if x < 371556882076144658 then
      if x < 371556057417270352 then
        ⟨205163983024641, 205163983024641, target38⟩
      else ⟨171120363209556, 186587674585206, target4⟩
    else if x < 373803270197530896 then
      ⟨205163983024641, 205163983024641, target39⟩
    else ⟨171111805846356, 186587422926456, target1⟩
  else if x < 373805400502305106 then
    if x < 373804300990157842 then
      ⟨171120362226516, 186587422926966, target3⟩
    else ⟨100605685638036, 179328955458936, target1⟩
  else if x < 378337631622664208 then
    ⟨205163983024641, 205163983024641, target40⟩
  else ⟨205163983024641, 205163983024641, target41⟩
def get5 (x : ℕ) : Pass :=
  if x < 434043296619249696 then
    if x < 378866436487119888 then
      if x < 378443390092051472 then
        if x < 378337664808124688 then
          if x < 378337647603482896 then
            ⟨205163983024641, 205163983024641, target42⟩
          else ⟨205163983024641, 205163983024641, target0⟩
        else if x < 378443385831161936 then
          ⟨205163983024641, 205163983024641, target43⟩
        else ⟨205163983024641, 205163983024641, target44⟩
      else if x < 378443406871887952 then
        if x < 378443402609951760 then
          ⟨202698608883201, 202698608883201, target0⟩
        else ⟨205163983024641, 205163983024641, target45⟩
      else if x < 378443419754726416 then
        ⟨205163983024641, 205163983024641, target46⟩
      else ⟨196916857407786, 193687528645011, target15⟩
    else if x < 379430485119500560 then
      if x < 379430472335360080 then
        if x < 378866452795625488 then
          ⟨205163983024641, 205163983024641, target47⟩
        else ⟨205163983024641, 205163983024641, target48⟩
      else if x < 379430473134276880 then
        ⟨205163983024641, 205163983024641, target49⟩
      else ⟨36301961591706, 35275445664681, target48⟩
    else if x < 434038915754672160 then
      if x < 379430503071645776 then
        ⟨202698608883201, 202698608883201, target22⟩
      else ⟨202698608883201, 202698608883201, target34⟩
    else if x < 434038984203649056 then
      ⟨204105456047736, 204097151326311, target24⟩
    else ⟨204105707705976, 204097151326326, target24⟩
  else if x < 436906355641567392 then
    if x < 434635881849077792 then
      if x < 434052075400282144 then
        if x < 434043365072355360 then
          ⟨204105456047976, 204097402984551, target25⟩
        else ⟨204105707706216, 204097402984566, target25⟩
      else if x < 434052144386064416 then
        ⟨205163983024656, 205163983024656, target50⟩
      else ⟨205163983024641, 205163983024641, target50⟩
    else if x < 434671065950666784 then
      if x < 434658971052198048 then
        ⟨205136248198776, 205127943477351, target35⟩
      else ⟨205163983024656, 205163983024656, target51⟩
    else if x < 434694155424318560 then
      ⟨205136499857016, 205127943477366, target35⟩
    else ⟨205163983024641, 205163983024641, target51⟩
  else if x < 441391246796210208 then
    if x < 439118624976816288 then
      if x < 436941540015752288 then
        ⟨205163983024656, 205163983024656, target52⟩
      else ⟨205163983024641, 205163983024641, target52⟩
    else if x < 439118693964727392 then
      ⟨171112059532116, 186595727648616, target6⟩
    else ⟨171116337722196, 186595727648646, target6⟩
  else if x < 445860864235456672 then
    if x < 441426431434604576 then
      ⟨205163983024656, 205163983024656, target53⟩
    else ⟨205163983024641, 205163983024641, target53⟩
  else if x < 445860932954965088 then
    ⟨171112057504596, 186587422926696, target2⟩
  else ⟨171116335694676, 186587422926726, target2⟩
def get6 (x : ℕ) : Pass :=
  if x < 451488096298008736 then
    if x < 450924029721741344 then
      if x < 450430477946848288 then
        if x < 450395254517991456 then
          if x < 450395241637216416 then
            ⟨36298190071911, 91542957493161, target42⟩
          else ⟨132399767754036, 132399767754036, target45⟩
        else if x < 450395258845986976 then
          ⟨36298190071431, 91538679303081, target45⟩
        else ⟨46675904528481, 99452405058306, target15⟩
      else if x < 450430507609523232 then
        if x < 450430494726684768 then
          ⟨35267397920871, 91542957493146, target42⟩
        else ⟨132399767815476, 132399767754051, target45⟩
      else if x < 450430511937519712 then
        ⟨35267397920391, 91538679303066, target45⟩
      else ⟨46675904528736, 99452405058336, target15⟩
    else if x < 451488066369028192 then
      if x < 450924046833485856 then
        if x < 450924029988111392 then
          ⟨43616872730976, 150867729996576, target8⟩
        else ⟨43616872730721, 150867729996546, target8⟩
      else if x < 450924047103984672 then
        ⟨43617627705441, 150872023915266, target12⟩
      else ⟨43617627705696, 150872023915296, target12⟩
    else if x < 451488079153234080 then
      if x < 451488066635333792 then
        ⟨205163983024656, 205163983024656, target54⟩
      else ⟨205163983024641, 205163983024641, target54⟩
    else if x < 451488079419605088 then
      ⟨132399767754036, 132399767754036, target47⟩
    else ⟨132399767815476, 132399767754051, target47⟩
  else if x < 613914654510555200 then
    if x < 612718799846637636 then
      if x < 612707289149734980 then
        if x < 451488096568508512 then
          ⟨205163983024656, 205163983024656, target55⟩
        else ⟨205163983024641, 205163983024641, target55⟩
      else if x < 612711670065922116 then
        ⟨205163982963216, 205163982963216, target19⟩
      else ⟨205163982963216, 205163982963216, target20⟩
    else if x < 613901495133347904 then
      if x < 612720455505412164 then
        ⟨205163982963216, 205163982963216, target21⟩
      else ⟨205163982963216, 205163982963216, target22⟩
    else if x < 613906012902072384 then
      ⟨205163982963216, 205163982963216, target23⟩
    else ⟨202698608821776, 202698608821776, target21⟩
  else if x < 614908509263374416 then
    if x < 614838140519133280 then
      if x < 613914792482119744 then
        ⟨205163982963216, 205163982963216, target24⟩
      else ⟨205163982963216, 205163982963216, target25⟩
    else if x < 614884870304440384 then
      ⟨205163982963216, 205163982963216, target26⟩
    else ⟨205163982963216, 205163982963216, target27⟩
  else if x < 617066284730949696 then
    if x < 615023279446687812 then
      ⟨205163982963216, 205163982963216, target28⟩
    else ⟨205163982963216, 205163982963216, target29⟩
  else if x < 617085525110567008 then
    ⟨205127944460136, 205128195196536, target27⟩
  else ⟨205163982963216, 205163982963216, target30⟩
def get7 (x : ℕ) : Pass :=
  if x < 626005330366830660 then
    if x < 621569866779992128 then
      if x < 619262679059542112 then
        if x < 618119480568184900 then
          if x < 617296631355676740 then
            ⟨197955974993256, 202655367066681, target15⟩
          else ⟨205163982963216, 205163982963216, target31⟩
        else if x < 618141056336134260 then
          ⟨205163982963216, 205163982963216, target32⟩
        else ⟨205163982963216, 205163982963216, target33⟩
      else if x < 619263092987009092 then
        if x < 619262817035364432 then
          ⟨171115834405971, 186595727771271, target5⟩
        else ⟨171120112596051, 186595727771751, target7⟩
      else if x < 619264748696895604 then
        ⟨202698608821776, 202698608821776, target23⟩
      else ⟨205163982963216, 205163982963216, target34⟩
    else if x < 623757636550010960 then
      if x < 622623069542023236 then
        if x < 621650681412986960 then
          ⟨205163982963216, 205163982963216, target35⟩
        else ⟨205163982963216, 205163982963216, target36⟩
      else if x < 622635851347656820 then
        ⟨205163982963216, 205163982963216, target37⟩
      else ⟨205163982963216, 205163982963216, target38⟩
    else if x < 626004918049779808 then
      if x < 623757911436302404 then
        ⟨171120111551571, 186587674708071, target4⟩
      else ⟨205163982963216, 205163982963216, target39⟩
    else if x < 626005055488796752 then
      ⟨171115832378451, 186587423049351, target1⟩
    else ⟨171120110568531, 186587423049831, target3⟩
  else if x < 630644979597051968 then
    if x < 630574479811018848 then
      if x < 630574463829938240 then
        if x < 626006979635052660 then
          ⟨100609712170131, 179328955581831, target1⟩
        else ⟨205163982963216, 205163982963216, target40⟩
      else if x < 630574473418117184 then
        ⟨205163982963216, 205163982963216, target41⟩
      else ⟨205163982963216, 205163982963216, target42⟩
    else if x < 630644963084861520 then
      if x < 630574497032175712 then
        ⟨205163982963216, 205163982963216, target0⟩
      else ⟨205163982963216, 205163982963216, target43⟩
    else if x < 630644969476196416 then
      ⟨205163982963216, 205163982963216, target44⟩
    else ⟨202698608821776, 202698608821776, target0⟩
  else if x < 630786007466381376 then
    if x < 630644996723247168 then
      if x < 630644985989955664 then
        ⟨205163982963216, 205163982963216, target45⟩
      else ⟨205163982963216, 205163982963216, target46⟩
    else if x < 630785990889441344 then
      ⟨197947381127466, 193687528829241, target15⟩
    else ⟨205163982963216, 205163982963216, target47⟩
  else if x < 631632050121670752 then
    if x < 631632049589059664 then
      ⟨205163982963216, 205163982963216, target48⟩
    else ⟨205163982963216, 205163982963216, target49⟩
  else if x < 631632064503939168 then
    ⟨35267142908826, 35275445603226, target48⟩
  else ⟨202698608821776, 202698608821776, target22⟩
def get8 (x : ℕ) : Pass :=
  if x < 653325428374639746 then
    if x < 649943589498953856 then
      if x < 648714068152287362 then
        if x < 648705282712797314 then
          if x < 648700901796610178 then
            ⟨202698608821776, 202698608821776, target34⟩
          else ⟨205163982963201, 205163982963201, target19⟩
        else if x < 648712412493512834 then
          ⟨205163982963201, 205163982963201, target20⟩
        else ⟨205163982963201, 205163982963201, target21⟩
      else if x < 649934809652568192 then
        if x < 649930223432802432 then
          ⟨205163982963201, 205163982963201, target22⟩
        else ⟨205163982963201, 205163982963201, target23⟩
      else if x < 649943382541607040 then
        ⟨202698608821761, 202698608821761, target21⟩
      else ⟨205163982963201, 205163982963201, target24⟩
    else if x < 651052007746175106 then
      if x < 650913667052871808 then
        if x < 650831753165975712 then
          ⟨205163982963201, 205163982963201, target25⟩
        else ⟨205163982963201, 205163982963201, target26⟩
      else if x < 650937306282337416 then
        ⟨205163982963201, 205163982963201, target27⟩
      else ⟨205163982963201, 205163982963201, target28⟩
    else if x < 653079137755345056 then
      if x < 653059897375727744 then
        ⟨205163982963201, 205163982963201, target29⟩
      else ⟨205131970991976, 205128195196551, target27⟩
    else if x < 653303790330445954 then
      ⟨205163982963201, 205163982963201, target30⟩
    else ⟨198024694465896, 202655367066771, target15⟩
  else if x < 657679478431949960 then
    if x < 655291614054327432 then
      if x < 654169853355098282 then
        if x < 654148208867672194 then
          ⟨205163982963201, 205163982963201, target31⟩
        else ⟨205163982963201, 205163982963201, target32⟩
      else if x < 655291407090593952 then
        ⟨205163982963201, 205163982963201, target33⟩
      else ⟨171111807874131, 186595727771256, target5⟩
    else if x < 655293545715859626 then
      if x < 655291890005972098 then
        ⟨171120364254291, 186595727771766, target7⟩
      else ⟨202698608821761, 202698608821761, target23⟩
    else if x < 657563479158431872 then
      ⟨205163982963201, 205163982963201, target34⟩
    else ⟨205163982963201, 205163982963201, target35⟩
  else if x < 659786708455265410 then
    if x < 658664648366620842 then
      if x < 658651797841510530 then
        ⟨205163982963201, 205163982963201, target36⟩
      else ⟨205163982963201, 205163982963201, target37⟩
    else if x < 659786433568973960 then
      ⟨205163982963201, 205163982963201, target38⟩
    else ⟨171120363209811, 186587674708086, target4⟩
  else if x < 662033852507759752 then
    if x < 662033646349234336 then
      ⟨205163982963201, 205163982963201, target39⟩
    else ⟨171111805846611, 186587423049336, target1⟩
  else if x < 662034127385793666 then
    ⟨171120362226771, 186587423049846, target3⟩
  else ⟨100605685638291, 179328955581816, target1⟩
def get9 (x : ℕ) : Pass :=
  if x < 721987816929665280 then
    if x < 666673783006822536 then
      if x < 666568040959574176 then
        if x < 666568017345515648 then
          if x < 666568007757336704 then
            ⟨205163982963201, 205163982963201, target40⟩
          else ⟨205163982963201, 205163982963201, target41⟩
        else if x < 666568023738417312 then
          ⟨205163982963201, 205163982963201, target42⟩
        else ⟨205163982963201, 205163982963201, target0⟩
      else if x < 666673766226723968 then
        if x < 666673759835390088 then
          ⟨205163982963201, 205163982963201, target43⟩
        else ⟨205163982963201, 205163982963201, target44⟩
      else if x < 666673776613917824 then
        ⟨202698608821761, 202698608821761, target0⟩
      else ⟨205163982963201, 205163982963201, target45⟩
    else if x < 667660846339588232 then
      if x < 666814787906307200 then
        if x < 666673793742177408 then
          ⟨205163982963201, 205163982963201, target46⟩
        else ⟨198016100600106, 193687528829331, target15⟩
      else if x < 666814804214812800 then
        ⟨205163982963201, 205163982963201, target47⟩
      else ⟨205163982963201, 205163982963201, target48⟩
    else if x < 667660861254434976 then
      if x < 667660847138504864 then
        ⟨205163982963201, 205163982963201, target49⟩
      else ⟨36297935059866, 35275445603241, target48⟩
    else if x < 667660879223095432 then
      ⟨202698608821761, 202698608821761, target22⟩
    else ⟨202698608821761, 202698608821761, target34⟩
  else if x < 722900892346556672 then
    if x < 722000976575275264 then
      if x < 721992197794242816 then
        if x < 721987885378642176 then
          ⟨204105457030776, 204097151387751, target24⟩
        else ⟨204105708689016, 204097151387766, target24⟩
      else if x < 721992266247348480 then
        ⟨204105457031016, 204097403045991, target25⟩
      else ⟨204105708689256, 204097403046006, target25⟩
    else if x < 722865708244967680 then
      if x < 722001045561057536 then
        ⟨205163982963216, 205163982963216, target50⟩
      else ⟨205163982963201, 205163982963201, target50⟩
    else if x < 722889347203901712 then
      ⟨205136249181816, 205127943538791, target35⟩
    else ⟨205163982963216, 205163982963216, target51⟩
  else if x < 727349001128519952 then
    if x < 725136731793271056 then
      if x < 722924531576022280 then
        ⟨205136500840056, 205127943538806, target35⟩
      else ⟨205163982963201, 205163982963201, target51⟩
    else if x < 725171916167456008 then
      ⟨205163982963216, 205163982963216, target52⟩
    else ⟨205163982963201, 205163982963201, target52⟩
  else if x < 729621073192100096 then
    if x < 727349070116431112 then
      ⟨171112059532371, 186595727771496, target6⟩
    else ⟨171116337722451, 186595727771526, target6⟩
  else if x < 729656257830494464 then
    ⟨205163982963216, 205163982963216, target53⟩
  else ⟨205163982963201, 205163982963201, target53⟩
def get10 (x : ℕ) : Pass :=
  if x < 739718455288168720 then
    if x < 738660881596974336 then
      if x < 738625628505442560 then
        if x < 738625601258391808 then
          if x < 734091309106668808 then
            ⟨171112057504851, 186587423049576, target2⟩
          else ⟨171116335694931, 186587423049606, target2⟩
        else if x < 738625617772151056 then
          ⟨36302468261991, 91542957616041, target42⟩
        else ⟨132399767754051, 132399767815476, target45⟩
      else if x < 738660854081520896 then
        if x < 738625634997436688 then
          ⟨36302468261511, 91538679425961, target45⟩
        else ⟨46680182718561, 99452405181186, target15⟩
      else if x < 738660870861619464 then
        ⟨35271676110951, 91542957616026, target42⟩
      else ⟨132399767815491, 132399767815491, target45⟩
    else if x < 738872398252673280 then
      if x < 738872381140928768 then
        if x < 738660888088969480 then
          ⟨35271676110471, 91538679425946, target45⟩
        else ⟨46680182718816, 99452405181216, target15⟩
      else if x < 738872381407298816 then
        ⟨43616873714016, 150867730058016, target8⟩
      else ⟨43616873713761, 150867730057986, target8⟩
    else if x < 739718440373256456 then
      if x < 738872398523172096 then
        ⟨43617628688481, 150872023976706, target12⟩
      else ⟨43617628688736, 150872023976736, target12⟩
    else if x < 739718440639562000 then
      ⟨205163982963216, 205163982963216, target54⟩
    else ⟨205163982963201, 205163982963201, target54⟩
  else if x < 1193735810038891524 then
    if x < 1191484027421590532 then
      if x < 739718472449458448 then
        if x < 739718455554539784 then
          ⟨132399767754051, 132399767815476, target47⟩
        else ⟨132399767815491, 132399767815491, target47⟩
      else if x < 739718472719958280 then
        ⟨205163982963216, 205163982963216, target55⟩
      else ⟨205163982963201, 205163982963201, target55⟩
    else if x < 1191765500234302468 then
      if x < 1191509999055275396 then
        ⟨205163983024656, 205163983024656, target56⟩
      else ⟨188649264672786, 188653040467986, target31⟩
    else if x < 1191791474032247860 then
      ⟨205163982963216, 205163982963216, target56⟩
    else ⟨188653542862866, 188653040590866, target31⟩
  else if x < 1198239390489904132 then
    if x < 1194017282884633604 then
      if x < 1193757383659095428 then
        ⟨162939787520091, 4064231986566, target0⟩
      else ⟨205163983024656, 205163983024656, target57⟩
    else if x < 1194038858652582964 then
      ⟨161908995369051, 4064231925126, target0⟩
    else ⟨205163982963216, 205163982963216, target57⟩
  else if x < 1198520867597059076 then
    if x < 1198252172278498692 then
      ⟨205163983024656, 205163983024656, target58⟩
    else ⟨188649266638866, 188657318658066, target33⟩
  else if x < 1198533649402692660 then
    ⟨205163982963216, 205163982963216, target58⟩
  else ⟨188653544828946, 188657318780946, target33⟩
def get11 (x : ℕ) : Pass :=
  if x < 1227512755721078786 then
    if x < 1207105715354207248 then
      if x < 1207035225687983360 then
        if x < 1207035209707947040 then
          if x < 1200219213512311860 then
            ⟨134315260254531, 134315260315956, target18⟩
          else ⟨134315260254516, 134315260254516, target18⟩
        else if x < 1207035211838391552 then
          ⟨205163983024656, 205163983024656, target59⟩
        else ⟨205163982963216, 205163982963216, target59⟩
      else if x < 1207035242843079936 then
        if x < 1207035227818951712 then
          ⟨205163983024656, 205163983024656, target60⟩
        else ⟨205163982963216, 205163982963216, target60⟩
      else if x < 1207035245007078432 then
        ⟨205163983024656, 205163983024656, target61⟩
      else ⟨205163982963216, 205163982963216, target61⟩
    else if x < 1207246743159309440 then
      if x < 1207105731866920064 then
        if x < 1207105717484651648 then
          ⟨54447489639081, 106692415435431, target57⟩
        else ⟨72039674634921, 106692415804071, target57⟩
      else if x < 1207105733997888528 then
        ⟨132399767754036, 132399767754036, target0⟩
      else ⟨132399767754051, 132399767815476, target0⟩
    else if x < 1207528767875056656 then
      if x < 1207246759769277696 then
        ⟨134315260254516, 134315260254516, target22⟩
      else ⟨39996263789466, 105639979920216, target22⟩
    else if x < 1207528784501539872 then
      ⟨134315260254531, 134315260315956, target22⟩
    else ⟨38896752161946, 105639979428696, target22⟩
  else if x < 1234268118789392386 then
    if x < 1229764538338379778 then
      if x < 1227794228533790722 then
        if x < 1227538796074240322 then
          ⟨205163983024641, 205163983024641, target56⟩
        else ⟨188649264673026, 188653040468001, target31⟩
      else if x < 1227820271051212842 then
        ⟨205163982963201, 205163982963201, target56⟩
      else ⟨188653542863106, 188653040590881, target31⟩
    else if x < 1230046011184121858 then
      if x < 1229786180678060354 then
        ⟨162935509330011, 4064231986536, target0⟩
      else ⟨205163983024641, 205163983024641, target57⟩
    else if x < 1230067655671547946 then
      ⟨161904717178971, 4064231925096, target0⟩
    else ⟨205163982963201, 205163982963201, target57⟩
  else if x < 1236247460758686018 then
    if x < 1234549595896547330 then
      if x < 1234280969297463618 then
        ⟨205163983024641, 205163983024641, target58⟩
      else ⟨188649266639106, 188657318658081, target33⟩
    else if x < 1234562446421657642 then
      ⟨205163982963201, 205163982963201, target58⟩
    else ⟨188653544829186, 188657318780961, target33⟩
  else if x < 1243028753635346464 then
    if x < 1236248010531276842 then
      ⟨134315260315971, 134315260315971, target18⟩
    else ⟨134315260315956, 134315260254531, target18⟩
  else if x < 1243028755765790976 then
    ⟨205163983024641, 205163983024641, target59⟩
  else ⟨205163982963201, 205163982963201, target59⟩
def get12 (x : ℕ) : Pass :=
  if x < 1315086380808343680 then
    if x < 1243275540176177216 then
      if x < 1243134512104736776 then
        if x < 1243028786770479360 then
          if x < 1243028771746351136 then
            ⟨205163983024641, 205163983024641, target60⟩
          else ⟨205163982963201, 205163982963201, target60⟩
        else if x < 1243028788934477856 then
          ⟨205163983024641, 205163983024641, target61⟩
        else ⟨205163982963201, 205163982963201, target61⟩
      else if x < 1243134528883787840 then
        if x < 1243134514235181120 then
          ⟨53348246446761, 106692415435386, target57⟩
        else ⟨70940431442601, 106692415804026, target57⟩
      else if x < 1243134531014756360 then
        ⟨132399767815476, 132399767754051, target0⟩
      else ⟨132399767815491, 132399767815491, target0⟩
    else if x < 1315086347136405520 then
      if x < 1243557564891924488 then
        if x < 1243275556517710080 then
          ⟨134315260315956, 134315260254531, target22⟩
        else ⟨40000557708186, 105639979920261, target22⟩
      else if x < 1243557581249972256 then
        ⟨134315260315971, 134315260315971, target22⟩
      else ⟨38901046080666, 105639979428741, target22⟩
    else if x < 1315086363649118336 then
      if x < 1315086349266849920 then
        ⟨36306243135591, 91542958537641, target41⟩
      else ⟨36306494793831, 91542958599081, target41⟩
    else if x < 1315086365780086800 then
      ⟨132399767754036, 132399767754036, target42⟩
    else ⟨132399767754051, 132399767815476, target42⟩
  else if x < 1441754722909429824 then
    if x < 1315121616738586688 then
      if x < 1315121599959535624 then
        if x < 1315086382972342288 then
          ⟨41443314475911, 161907493776261, target0⟩
        else ⟨41443046040711, 161907493469061, target0⟩
      else if x < 1315121602089979968 then
        ⟨35275450984551, 91542958537626, target41⟩
      else ⟨35275702642791, 91542958599066, target41⟩
    else if x < 1315121633899876416 then
      if x < 1315121618869555208 then
        ⟨132399767815476, 132399767754051, target42⟩
      else ⟨132399767815491, 132399767815491, target42⟩
    else if x < 1315121636063875080 then
      ⟨41439020557191, 161907493776216, target0⟩
    else ⟨41438752121991, 161907493469016, target0⟩
  else if x < 1441789907010986112 then
    if x < 1441767745388683328 then
      if x < 1441758966873989184 then
        ⟨205163983024656, 205163983024656, target62⟩
      else ⟨205163983024656, 205163983024656, target63⟩
    else if x < 1441767883360247872 then
      ⟨176235807584871, 100631105319546, target12⟩
    else ⟨205163983024656, 205163983024656, target64⟩
  else if x < 1441802860772860032 then
    if x < 1441794082524504192 then
      ⟨205163983024641, 205163983024641, target62⟩
    else ⟨205163983024641, 205163983024641, target63⟩
  else if x < 1441803067730206848 then
    ⟨177335050777191, 100631105319591, target12⟩
  else ⟨205163983024641, 205163983024641, target64⟩
def get13 (x : ℕ) : Pass :=
  if x < 1731933192887484420 then
    if x < 1729716646563692552 then
      if x < 1450730899076489220 then
        if x < 1443984291712737284 then
          if x < 1443975565404545026 then
            ⟨205163983024656, 205163983024656, target65⟩
          else ⟨205163983024641, 205163983024641, target65⟩
        else if x < 1443984360698552322 then
          ⟨182834622183186, 100636088152086, target8⟩
        else ⟨182834638960386, 100636088152161, target8⟩
      else if x < 1729703624084439048 then
        if x < 1450730967798030338 then
          ⟨134315260315956, 134315260254531, target53⟩
        else ⟨134315260254516, 134315260254516, target53⟩
      else if x < 1729707868048998408 then
        ⟨205163982963216, 205163982963216, target62⟩
      else ⟨205163982963216, 205163982963216, target63⟩
    else if x < 1729751761947869200 then
      if x < 1729738808185995280 then
        if x < 1729716784535257096 then
          ⟨176167088112231, 100631104950906, target12⟩
        else ⟨205163982963216, 205163982963216, target64⟩
      else if x < 1729742983699513360 then
        ⟨205163982963201, 205163982963201, target62⟩
      else ⟨205163982963201, 205163982963201, target63⟩
    else if x < 1731924398126153732 then
      if x < 1729751968905216016 then
        ⟨177266331304551, 100631104950951, target12⟩
      else ⟨205163982963201, 205163982963201, target64⟩
    else if x < 1731924466579292162 then
      ⟨205163982963216, 205163982963216, target65⟩
    else ⟨205163982963201, 205163982963201, target65⟩
  else if x < 2343280590406590720 then
    if x < 2342250072592404752 then
      if x < 1738679798104014852 then
        if x < 1731933261873299458 then
          ⟨182765902710546, 100636087783446, target8⟩
        else ⟨182765919487746, 100636087783521, target8⟩
      else if x < 1738679866825555970 then
        ⟨134315260315971, 134315260315971, target53⟩
      else ⟨134315260254531, 134315260315956, target53⟩
    else if x < 2342531547569107104 then
      if x < 2342320441336580256 then
        ⟨205127946830661, 205141680662136, target29⟩
      else ⟨202698608821776, 202698608821776, target15⟩
    else if x < 2342601916313282832 then
      ⟨205127946830901, 205141680723576, target29⟩
    else ⟨202698608883216, 202698608883216, target15⟩
  else if x < 2351160895029166084 then
    if x < 2343561515627495456 then
      if x < 2343289078365069316 then
        ⟨202698608883216, 202698608883216, target12⟩
      else ⟨202698608883216, 202698608883216, target8⟩
    else if x < 2343570003569197060 then
      ⟨202698608821776, 202698608821776, target12⟩
    else ⟨202698608821776, 202698608821776, target8⟩
  else if x < 2359956714247208992 then
    if x < 2351442372136574980 then
      ⟨132399767815476, 132399767754051, target16⟩
    else ⟨132399767815491, 132399767815491, target16⟩
  else if x < 2359956716377907456 then
    ⟨132399767815476, 132399767754051, target6⟩
  else ⟨132399767815491, 132399767815491, target6⟩
def get14 (x : ℕ) : Pass :=
  if x < 2379590312375959584 then
    if x < 2368910996220719264 then
      if x < 2364398605294416032 then
        if x < 2364398603146940688 then
          if x < 2360027222024167552 then
            ⟨132399767754036, 132399767754036, target2⟩
          else ⟨132399767754051, 132399767815476, target2⟩
        else if x < 2364398603683809440 then
          ⟨202698608883216, 202698608883216, target1⟩
        else ⟨202698608883216, 202698608883216, target9⟩
      else if x < 2368910996203950352 then
        if x < 2364398605831285008 then
          ⟨202698608821776, 202698608821776, target1⟩
        else ⟨202698608821776, 202698608821776, target9⟩
      else if x < 2368910996208142496 then
        ⟨132399767754051, 132399767815476, target39⟩
      else ⟨202698608821776, 202698608821776, target18⟩
    else if x < 2378525160216014944 then
      if x < 2378243685239312648 then
        if x < 2368910996224911632 then
          ⟨132399767754036, 132399767754036, target39⟩
        else ⟨202698608883216, 202698608883216, target18⟩
      else if x < 2378349238355575904 then
        ⟨205131973362501, 205141680662151, target29⟩
      else ⟨202698608821761, 202698608821761, target15⟩
    else if x < 2379309387155054848 then
      if x < 2378630713332278536 then
        ⟨205131973362741, 205141680723591, target29⟩
      else ⟨202698608883201, 202698608883201, target15⟩
    else if x < 2379317875115630594 then
      ⟨202698608883201, 202698608883201, target12⟩
    else ⟨202698608883201, 202698608883201, target8⟩
  else if x < 2400427399897501960 then
    if x < 2395950258174640160 then
      if x < 2387189623328686082 then
        if x < 2379598800319758338 then
          ⟨202698608821761, 202698608821761, target12⟩
        else ⟨202698608821761, 202698608821761, target8⟩
      else if x < 2387471100436094978 then
        ⟨132399767754036, 132399767754036, target16⟩
      else ⟨132399767754051, 132399767815476, target16⟩
    else if x < 2396056016644030472 then
      if x < 2395950260305338624 then
        ⟨132399767754036, 132399767754036, target6⟩
      else ⟨132399767754051, 132399767815476, target6⟩
    else if x < 2396056018774728768 then
      ⟨132399767815476, 132399767754051, target2⟩
    else ⟨132399767815491, 132399767815491, target2⟩
  else if x < 2404939793220849928 then
    if x < 2400427402044977248 then
      if x < 2400427400702805088 then
        ⟨202698608883201, 202698608883201, target1⟩
      else ⟨202698608883201, 202698608883201, target9⟩
    else if x < 2400427402850280712 then
      ⟨202698608821761, 202698608821761, target1⟩
    else ⟨202698608821761, 202698608821761, target9⟩
  else if x < 2404939793237618784 then
    if x < 2404939793227138144 then
      ⟨132399767815491, 132399767815491, target39⟩
    else ⟨202698608821761, 202698608821761, target18⟩
  else if x < 2404939793243907336 then
    ⟨132399767815476, 132399767754051, target39⟩
  else ⟨202698608883201, 202698608883201, target18⟩
def get15 (x : ℕ) : Pass :=
  if x < 2472484993935493256 then
    if x < 2463469649006839944 then
      if x < 2451366775305150528 then
        if x < 2450559115295072320 then
          if x < 2450313374175739920 then
            ⟨205163983024656, 205163983024656, target66⟩
          else ⟨205163983024641, 205163983024641, target66⟩
        else if x < 2450594299396628608 then
          ⟨205163982963216, 205163982963216, target66⟩
        else ⟨205163982963201, 205163982963201, target66⟩
      else if x < 2451647700526055432 then
        if x < 2451366843754094720 then
          ⟨171112055256696, 186573685864296, target63⟩
        else ⟨171116333446776, 186573685864326, target63⟩
      else if x < 2451647768974999568 then
        ⟨171112054212216, 186573685741416, target63⟩
      else ⟨171116332402296, 186573685741446, target63⟩
    else if x < 2468007859665903744 then
      if x < 2463470198762645584 then
        if x < 2463469717726315600 then
          ⟨204105459401541, 204110888511591, target21⟩
        else ⟨204105711059781, 204110888511606, target21⟩
      else if x < 2463470267482121352 then
        ⟨204105459401781, 204110888573031, target21⟩
      else ⟨204105711060021, 204110888573046, target21⟩
    else if x < 2468043112755372096 then
      if x < 2468007861796618256 then
        ⟨132399767754036, 132399767754036, target20⟩
      else ⟨132399767754051, 132399767815476, target20⟩
    else if x < 2468043114886086664 then
      ⟨132399767815476, 132399767754051, target20⟩
    else ⟨132399767815491, 132399767815491, target20⟩
  else if x < 2594293369297715204 then
    if x < 2594251682376583170 then
      if x < 2472484996082968656 then
        if x < 2472484994203927632 then
          ⟨205163983024656, 205163983024656, target67⟩
        else ⟨205163983024641, 205163983024641, target67⟩
      else if x < 2472484996351403144 then
        ⟨205163982963216, 205163982963216, target67⟩
      else ⟨205163982963201, 205163982963201, target67⟩
    else if x < 2594267037488660482 then
      if x < 2594258253647200258 then
        ⟨205163983024656, 205163983024656, target68⟩
      else ⟨113849285234976, 147857121497376, target8⟩
    else if x < 2594286798029194244 then
      ⟨132399767754036, 132399767754036, target10⟩
    else ⟨205163983024641, 205163983024641, target68⟩
  else if x < 2595779896412487684 then
    if x < 2594671975024820292 then
      if x < 2594302152872837124 then
        ⟨113849285234721, 147857121497346, target8⟩
      else ⟨132399767815476, 132399767754051, target10⟩
    else if x < 2594707090677432450 then
      ⟨188653032777351, 188639299007301, target26⟩
    else ⟨188653033760391, 188639299007316, target26⟩
  else if x < 2598612594569003012 then
    if x < 2595779965398302722 then
      ⟨132399767754051, 132399767815476, target65⟩
    else ⟨132399767815491, 132399767815491, target65⟩
  else if x < 2598615469512736772 then
    ⟨113849536892961, 148887913648386, target12⟩
  else ⟨202679778579066, 193763566965366, target35⟩
def get16 (x : ℕ) : Pass :=
  if x < 2882482056364296194 then
    if x < 2612651834753681410 then
      if x < 2607585386838628420 then
        if x < 2603119067808415748 then
          if x < 2598650653618487298 then
            ⟨113849536893216, 148887913648416, target12⟩
          else ⟨202679526920826, 193763566965351, target35⟩
        else if x < 2603154252446842882 then
          ⟨202698608883216, 202698608883216, target53⟩
        else ⟨202698608883201, 202698608883201, target53⟩
      else if x < 2607586486350251396 then
        if x < 2607585455558104194 then
          ⟨100611222119316, 179328972236166, target2⟩
        else ⟨100606943929236, 179328972236136, target2⟩
      else if x < 2607586555069729090 then
        ⟨205163983024656, 205163983024656, target69⟩
      else ⟨205163983024641, 205163983024641, target69⟩
    else if x < 2616600184158951492 then
      if x < 2613215887381233732 then
        if x < 2612651835020018692 then
          ⟨130314476202906, 35294875644756, target25⟩
        else ⟨130314475219866, 35294875644741, target25⟩
      else if x < 2613215887647572098 then
        ⟨132399767754036, 132399767754036, target63⟩
      else ⟨132399767815476, 132399767754051, target63⟩
    else if x < 2616600188453913988 then
      if x < 2616600184427385986 then
        ⟨114844300320801, 91579899937026, target11⟩
      else ⟨114844300321056, 91579899937056, target11⟩
    else if x < 2616600188722350402 then
      ⟨114844551979041, 91579900920066, target15⟩
    else ⟨114844551979296, 91579900920096, target15⟩
  else if x < 2883728797587742724 then
    if x < 2882523743302197252 then
      if x < 2882497413623848962 then
        if x < 2882488627651682306 then
          ⟨205163982963216, 205163982963216, target68⟩
        else ⟨113849286218016, 147857121558816, target8⟩
      else if x < 2882517172016907268 then
        ⟨132399767754051, 132399767815476, target10⟩
      else ⟨205163982963201, 205163982963201, target68⟩
    else if x < 2882620876200083468 then
      if x < 2882532529008025604 then
        ⟨113849286217761, 147857121558786, target8⟩
      else ⟨132399767815491, 132399767815491, target10⟩
    else if x < 2882655991852695570 then
      ⟨188649006245511, 188639298945861, target26⟩
    else ⟨188649007228551, 188639298945876, target26⟩
  else if x < 2886878084228194306 then
    if x < 2886842968573485060 then
      if x < 2883728866573557762 then
        ⟨132399767754036, 132399767754036, target65⟩
      else ⟨132399767815476, 132399767754051, target65⟩
    else if x < 2886845295908888580 then
      ⟨113849537876001, 148887913709826, target12⟩
    else ⟨202679779562106, 193763567026806, target35⟩
  else if x < 2891348894204567556 then
    if x < 2886880480014639106 then
      ⟨113849537876256, 148887913709856, target12⟩
    else ⟨202679527903866, 193763567026791, target35⟩
  else if x < 2891384078842994690 then
    ⟨202698608821776, 202698608821776, target53⟩
  else ⟨202698608821761, 202698608821761, target53⟩
def get17 (x : ℕ) : Pass :=
  if x < 3459363096987959364 then
    if x < 2904830558163441676 then
      if x < 2900600186173130754 then
        if x < 2895816862502224948 then
          if x < 2895815281954264082 then
            ⟨100611222119571, 179328972359046, target2⟩
          else ⟨100606943929491, 179328972359016, target2⟩
        else if x < 2895816931221702698 then
          ⟨205163982963216, 205163982963216, target69⟩
        else ⟨205163982963201, 205163982963201, target69⟩
      else if x < 2901446261385723916 then
        if x < 2900600186439468036 then
          ⟨130314727861146, 35294875706196, target25⟩
        else ⟨130314726878106, 35294875706181, target25⟩
      else if x < 2901446261652062226 then
        ⟨132399767754051, 132399767815476, target63⟩
      else ⟨132399767815491, 132399767815491, target63⟩
    else if x < 3459081624175509516 then
      if x < 2904830564605887540 then
        if x < 2904830558431876114 then
          ⟨114848326852641, 91579899998466, target11⟩
        else ⟨114848326852896, 91579899998496, target11⟩
      else if x < 2904830564874324010 then
        ⟨114848830169121, 91579901042946, target15⟩
      else ⟨114848830169376, 91579901042976, target15⟩
    else if x < 3459116739828121618 then
      if x < 3459107595809194380 then
        ⟨188649257903751, 188639299928901, target30⟩
      else ⟨205163983024656, 205163983024656, target70⟩
    else if x < 3459142780181283154 then
      ⟨188649258886791, 188639299928916, target30⟩
    else ⟨205163983024641, 205163983024641, target70⟩
  else if x < 3481291310467383692 then
    if x < 3477060938443522178 then
      if x < 3459398212640571522 then
        if x < 3459389070785904756 then
          ⟨188653536093831, 188639300051781, target30⟩
        else ⟨205163982963216, 205163982963216, target70⟩
      else if x < 3459424255157993642 then
        ⟨188653537076871, 188639300051796, target30⟩
      else ⟨205163982963201, 205163982963201, target70⟩
    else if x < 3477342963159269394 then
      if x < 3477060938709860420 then
        ⟨134315260254516, 134315260254516, target21⟩
      else ⟨134315260315956, 134315260254531, target21⟩
    else if x < 3477342963425607692 then
      ⟨134315260254531, 134315260315956, target21⟩
    else ⟨134315260315971, 134315260315971, target21⟩
  else if x < 3485803703790731660 then
    if x < 3481291312614867060 then
      if x < 3481291310735819090 then
        ⟨114852605042721, 91579901964546, target18⟩
      else ⟨114852605042976, 91579901964576, target18⟩
    else if x < 3481291312883302570 then
      ⟨114852856700961, 91579902025986, target18⟩
    else ⟨114852856701216, 91579902026016, target18⟩
  else if x < 3485803703807508596 then
    if x < 3485803703792828754 then
      ⟨113821812891681, 91575875432706, target4⟩
    else ⟨113821812891936, 91575875432736, target4⟩
  else if x < 3485803703809605802 then
    ⟨113822064549921, 91575875494146, target4⟩
  else ⟨113822064550176, 91575875494176, target4⟩
def get18 (x : ℕ) : Pass :=
  if x < 4650529988270366724 then
    if x < 4649127689501286404 then
      if x < 4648350901178867840 then
        if x < 4648069975957979152 then
          if x < 4647944617674940420 then
            ⟨100631105320746, 176236076020071, target64⟩
          else ⟨100631104276266, 176236075897191, target64⟩
        else if x < 4648159035325958304 then
          ⟨188639295592296, 188635520718471, target66⟩
        else ⟨205128199471941, 205141932320616, target32⟩
      else if x < 4649123445536333952 then
        if x < 4648440510302660880 then
          ⟨188639296575336, 188635520779911, target66⟩
        else ⟨205128199472181, 205141932382056, target32⟩
      else if x < 4649123582438351104 then
        ⟨171115830130536, 186573937522311, target62⟩
      else ⟨171120108320616, 186573937522791, target64⟩
    else if x < 4649408614721929220 then
      if x < 4649404370757238800 then
        if x < 4649140886324846596 then
          ⟨171139284676626, 186601166942226, target65⟩
        else ⟨135276779350581, 178639316849481, target53⟩
      else if x < 4649404507659255840 then
        ⟨171115829086056, 186573937399431, target62⟩
      else ⟨171120107276136, 186573937399911, target64⟩
    else if x < 4650248515440885764 then
      if x < 4649421809398267908 then
        ⟨171139283632146, 186601166819346, target65⟩
      else ⟨135276762573381, 178639316542281, target53⟩
    else if x < 4650251390384619524 then
      ⟨113845510361121, 132395239231746, target16⟩
    else ⟨205163983024656, 205163983024656, target71⟩
  else if x < 4665799730879144192 then
    if x < 4658974518891532560 then
      if x < 4657006790362480644 then
        if x < 4650532315605770244 then
          ⟨113845511344161, 132395239293186, target16⟩
        else ⟨205163982963216, 205163982963216, target71⟩
      else if x < 4657287717730852868 then
        ⟨205163983024656, 205163983024656, target72⟩
      else ⟨205163982963216, 205163982963216, target72⟩
    else if x < 4658975068647338144 then
      if x < 4658974656330483872 then
        ⟨204097155662661, 204111140169336, target19⟩
      else ⟨204097407320901, 204111140169576, target20⟩
    else if x < 4658975206086289680 then
      ⟨204097155662901, 204111140230776, target19⟩
    else ⟨204097407321141, 204111140231016, target20⟩
  else if x < 4674754005399064848 then
    if x < 4665870229010137104 then
      if x < 4665799733026373664 then
        ⟨205163983024656, 205163983024656, target73⟩
      else ⟨205163982963216, 205163982963216, target73⟩
    else if x < 4665870231157350528 then
      ⟨148850718563226, 35303174985351, target51⟩
    else ⟨148850719546266, 35303175046791, target51⟩
  else if x < 4683937678420885506 then
    if x < 4674754005399318688 then
      ⟨130292442047301, 91576118355576, target69⟩
    else ⟨130292442047541, 91576118417016, target69⟩
  else if x < 4683938230323912706 then
    ⟨100631356978986, 176236076020086, target64⟩
  else ⟨100631355934506, 176236075897206, target64⟩
def get19 (x : ℕ) : Pass :=
  if x < 4693035587383508994 then
    if x < 4685433099058823176 then
      if x < 4685152173837918272 then
        if x < 4684344513827840064 then
          if x < 4684187832347018336 then
            ⟨188635269060456, 188635520718456, target66⟩
          else ⟨205132477662021, 205141932320646, target32⟩
        else if x < 4684469307323720968 then
          ⟨188635270043496, 188635520779896, target66⟩
        else ⟨205132477662261, 205141932382086, target32⟩
      else if x < 4685156486253912066 then
        if x < 4685152379190944000 then
          ⟨171111803598696, 186573937522296, target62⟩
        else ⟨171120359978856, 186573937522806, target64⟩
      else if x < 4685169683345874946 then
        ⟨171139284676866, 186601166942241, target65⟩
      else ⟨135345498761781, 178639316849556, target53⟩
    else if x < 4686277243742470146 then
      if x < 4685437411474554882 then
        if x < 4685433304411848736 then
          ⟨171111802554216, 186573937399416, target62⟩
        else ⟨171120358934376, 186573937399926, target64⟩
      else if x < 4685450606419296258 then
        ⟨171139283632386, 186601166819361, target65⟩
      else ⟨135345481984581, 178639316542356, target53⟩
    else if x < 4686558716571951106 then
      if x < 4686280187137245186 then
        ⟨113845510361376, 132395239231776, target16⟩
      else ⟨205163983024641, 205163983024641, target71⟩
    else if x < 4686561112358395906 then
      ⟨113845511344416, 132395239293216, target16⟩
    else ⟨205163982963201, 205163982963201, target71⟩
  else if x < 4701899025762762760 then
    if x < 4695003796948922464 then
      if x < 4695003247193116936 then
        if x < 4693316514751881218 then
          ⟨205163983024641, 205163983024641, target72⟩
        else ⟨205163982963201, 205163982963201, target72⟩
      else if x < 4695003453351543904 then
        ⟨204101182194501, 204111140169351, target19⟩
      else ⟨204101685510981, 204111140169606, target20⟩
    else if x < 4701793274808639744 then
      if x < 4695004003107349768 then
        ⟨204101182194741, 204111140230791, target19⟩
      else ⟨204101685511221, 204111140231046, target20⟩
    else if x < 4701793276955869216 then
      ⟨205163983024641, 205163983024641, target73⟩
    else ⟨205163982963201, 205163982963201, target73⟩
  else if x < 4756139873272875144 then
    if x < 4710782802420093192 then
      if x < 4701899027909976128 then
        ⟨148846692031386, 35303174985336, target51⟩
      else ⟨148846693014426, 35303175046776, target51⟩
    else if x < 4710782802420346976 then
      ⟨130296468579141, 91576118355591, target69⟩
    else ⟨130296468579381, 91576118417031, target69⟩
  else if x < 4756421348249577552 then
    if x < 4756175057644962896 then
      ⟨205136252535621, 205141932320871, target37⟩
    else ⟨205136504193861, 205141932320886, target37⟩
  else if x < 4756456532621665416 then
    ⟨205136252535861, 205141932382311, target37⟩
  else ⟨205136504194101, 205141932382326, target37⟩
def get20 (x : ℕ) : Pass :=
  if x < 4900094674393892866 then
    if x < 4776071805297248392 then
      if x < 4773850860798623760 then
        if x < 4767061390991042640 then
          if x < 4767060909954712656 then
            ⟨204105460384581, 204111140169831, target22⟩
          else ⟨204105712042821, 204111140169846, target22⟩
        else if x < 4767061459710518408 then
          ⟨204105460384821, 204111140231271, target22⟩
        else ⟨204105712043061, 204111140231286, target22⟩
      else if x < 4773886113621753864 then
        if x < 4773850862945837184 then
          ⟨148851221879706, 35303174985606, target52⟩
        else ⟨148851222862746, 35303175047046, target52⟩
      else if x < 4773886115768967232 then
        ⟨148846943689626, 35303174985576, target52⟩
      else ⟨148846944672666, 35303175047016, target52⟩
    else if x < 4782840396462213256 then
      if x < 4776071807444723792 then
        if x < 4776071805565682768 then
          ⟨205163983024656, 205163983024656, target74⟩
        else ⟨205163983024641, 205163983024641, target74⟩
      else if x < 4776071807713158280 then
        ⟨205163982963216, 205163982963216, target74⟩
      else ⟨205163982963201, 205163982963201, target74⟩
    else if x < 4782840396462467152 then
      if x < 4782840396462244944 then
        ⟨147030750163206, 164425049269281, target34⟩
      else ⟨147030750162966, 164425049269266, target34⟩
    else if x < 4782840396462498952 then
      ⟨147030498504966, 164425049207841, target34⟩
    else ⟨147030498504726, 164425049207826, target34⟩
  else if x < 4901622905630310404 then
    if x < 4900514967009099844 then
      if x < 4900129790046503940 then
        if x < 4900110046619779074 then
          ⟨132399767815491, 132399767815491, target73⟩
        else ⟨171147837580116, 186609719845716, target16⟩
      else if x < 4900145162003955716 then
        ⟨132399767754051, 132399767815476, target73⟩
      else ⟨171147836597076, 186609719845701, target16⟩
    else if x < 4901609712832790532 then
      if x < 4900550082661712002 then
        ⟨188653032777576, 188635524133701, target51⟩
      else ⟨188653033760616, 188635524133716, target51⟩
    else if x < 4901609781283864578 then
      ⟨113841228878661, 130333651575861, target65⟩
    else ⟨113841229923141, 130333651575891, target65⟩
  else if x < 4902238919636107266 then
    if x < 4902203803983462404 then
      if x < 4901622974618189826 then
        ⟨132399767815491, 132399767815491, target71⟩
      else ⟨132399767754051, 132399767815476, target71⟩
    else if x < 4902206678927196164 then
      ⟨43607676816216, 45632485489491, target64⟩
    else ⟨201461356320786, 202665132068886, target53⟩
  else if x < 4908962077026238468 then
    if x < 4902241863030882306 then
      ⟨43607675771736, 45632485489461, target64⟩
    else ⟨201461373097986, 202665132068961, target53⟩
  else if x < 4908997261666729986 then
    ⟨132399767815491, 132399767815491, target72⟩
  else ⟨132399767754051, 132399767815476, target72⟩
def get21 (x : ℕ) : Pass :=
  if x < 5188360164067247108 then
    if x < 4920186999823926660 then
      if x < 4919058893378224258 then
        if x < 4918494843913701378 then
          if x < 4911176647794758786 then
            ⟨204110896201746, 204111146876946, target69⟩
          else ⟨204110896201986, 204111146876961, target69⟩
        else if x < 4918494844182103044 then
          ⟨113821801909146, 35294623986771, target64⟩
        else ⟨113821800864666, 35294623986741, target64⟩
      else if x < 4919058896599056452 then
        if x < 4919058893646626884 then
          ⟨113817523719066, 35294622020691, target62⟩
        else ⟨113817522674586, 35294622020661, target62⟩
      else if x < 4919058896867459202 then
        ⟨148864455748506, 35303178400581, target66⟩
      else ⟨148864456731546, 35303178400596, target66⟩
    else if x < 4926955584547227012 then
      if x < 4926955584546707524 then
        if x < 4920187000092363074 then
          ⟨132368018546706, 91580404236306, target32⟩
        else ⟨132368018546946, 91580404236321, target32⟩
      else if x < 4926955584546739330 then
        ⟨130306182586386, 91576125063186, target19⟩
      else ⟨130306182586626, 91576125063201, target19⟩
    else if x < 5188325048414636034 then
      if x < 4926955584547260738 then
        ⟨130306434244626, 91576126046226, target20⟩
      else ⟨130306434244866, 91576126046241, target20⟩
    else if x < 5188340422787997698 then
      ⟨132399767815476, 132399767754051, target73⟩
    else ⟨171147837580371, 186609719968596, target16⟩
  else if x < 5190434178004459524 then
    if x < 5189558614024560644 then
      if x < 5188463868200878092 then
        if x < 5188375538172174340 then
          ⟨132399767754036, 132399767754036, target73⟩
        else ⟨171147836597331, 186609719968581, target16⟩
      else if x < 5188498983853490194 then
        ⟨188649006245736, 188635524072261, target51⟩
      else ⟨188649007228776, 188635524072276, target51⟩
    else if x < 5189571806822080516 then
      if x < 5189558682475634690 then
        ⟨113841228878901, 130333651637301, target65⟩
      else ⟨113841229923381, 130333651637331, target65⟩
    else if x < 5189571875809959938 then
      ⟨132399767815476, 132399767754051, target71⟩
    else ⟨132399767754036, 132399767754036, target71⟩
  else if x < 5197191903438905348 then
    if x < 5190469293657104386 then
      if x < 5190436505339863044 then
        ⟨43607928474456, 45632485550931, target64⟩
      else ⟨201530075731986, 202665132376086, target53⟩
    else if x < 5190471689443549186 then
      ⟨43607927429976, 45632485550901, target64⟩
    else ⟨201530092509186, 202665132376161, target53⟩
  else if x < 5199406405487958028 then
    if x < 5197227088079396866 then
      ⟨132399767815476, 132399767754051, target72⟩
    else ⟨132399767754036, 132399767754036, target72⟩
  else if x < 5199406474207433746 then
    ⟨204114922733586, 204111146938386, target69⟩
  else ⟨204114922733826, 204111146938401, target69⟩
def get22 (x : ℕ) : Pass :=
  if x < 5765206089071329348 then
    if x < 5215185960714934284 then
      if x < 5207289270620061708 then
        if x < 5207289269546450962 then
          if x < 5206443195618067460 then
            ⟨113822053567386, 35294624048211, target64⟩
          else ⟨113822052522906, 35294624048181, target64⟩
        else if x < 5207289269814853644 then
          ⟨113813497187226, 35294621959251, target62⟩
        else ⟨113813496142746, 35294621959221, target62⟩
      else if x < 5208417375992415284 then
        if x < 5207289270888464402 then
          ⟨148860429216666, 35303178339141, target66⟩
        else ⟨148860430199706, 35303178339156, target66⟩
      else if x < 5208417376260851754 then
        ⟨132372296736786, 91580404359186, target32⟩
      else ⟨132372296737026, 91580404359201, target32⟩
    else if x < 5764924616242364428 then
      if x < 5215185960715715636 then
        if x < 5215185960714966034 then
          ⟨130310209118226, 91576125124626, target19⟩
        else ⟨130310209118466, 91576125124641, target19⟩
      else if x < 5215185960715749418 then
        ⟨130310712434706, 91576126169106, target20⟩
      else ⟨130310712434946, 91576126169121, target20⟩
    else if x < 5764959731894976530 then
      if x < 5764946189862568332 then
        ⟨188649257903976, 188635525055301, target52⟩
      else ⟨132399767815491, 132399767815491, target74⟩
    else if x < 5764981374234657106 then
      ⟨188649258887016, 188635525055316, target52⟩
    else ⟨132399767754051, 132399767815476, target74⟩
  else if x < 5784878121886941580 then
    if x < 5775867157824930188 then
      if x < 5765241204723941506 then
        if x < 5765227664839278708 then
          ⟨188653536094056, 188635525178181, target52⟩
        else ⟨132399767815476, 132399767754051, target74⟩
      else if x < 5765262849211367594 then
        ⟨188653537077096, 188635525178196, target52⟩
      else ⟨132399767754036, 132399767754036, target74⟩
    else if x < 5775867707580743796 then
      if x < 5775867226544406866 then
        ⟨178627967038521, 64895215344246, target34⟩
      else ⟨178627715380281, 64895215344231, target34⟩
    else if x < 5775867776300220586 then
      ⟨178627967038281, 64895215282806, target34⟩
    else ⟨178627715380041, 64895215282791, target34⟩
  else if x < 5791646713051906444 then
    if x < 5784878124034424948 then
      if x < 5784878122155376978 then
        ⟨132376071610386, 91580405280786, target37⟩
      else ⟨132376071610626, 91580405280801, target37⟩
    else if x < 5784878124302860458 then
      ⟨132376323268626, 91580405342226, target37⟩
    else ⟨132376323268866, 91580405342241, target37⟩
  else if x < 5791646713052168308 then
    if x < 5791646713051939154 then
      ⟨130314487308306, 91576127090706, target22⟩
    else ⟨130314487308546, 91576127090721, target22⟩
  else if x < 5791646713052201130 then
    ⟨130314738966546, 91576127152146, target22⟩
  else ⟨130314738966786, 91576127152161, target22⟩
def get23 (x : ℕ) : Pass :=
  if x < 6926572098865352976 then
    if x < 6918180490562245762 then
      if x < 6917968901414340768 then
        if x < 6917899567488832530 then
          if x < 6917865486923334028 then
            ⟨205163983024656, 205163983024656, target75⟩
          else ⟨205163983024656, 205163983024656, target76⟩
        else if x < 6917900671295422802 then
          ⟨205163983024641, 205163983024641, target75⟩
        else ⟨205163983024641, 205163983024641, target76⟩
      else if x < 6918145306190157892 then
        if x < 6917968970402251872 then
          ⟨170081267381076, 170103053231976, target13⟩
        else ⟨170085545571156, 170103053232006, target13⟩
      else if x < 6918146961900044404 then
        ⟨205163982963216, 205163982963216, target75⟩
      else ⟨205163982963216, 205163982963216, target76⟩
    else if x < 6918708256143574404 then
      if x < 6918250376391043344 then
        if x < 6918182146272133290 then
          ⟨205163982963201, 205163982963201, target75⟩
        else ⟨205163982963201, 205163982963201, target76⟩
      else if x < 6918250445378954504 then
        ⟨170081267381331, 170103053354856, target13⟩
      else ⟨170085545571411, 170103053354886, target13⟩
    else if x < 6918743440515664194 then
      if x < 6918708808046871604 then
        ⟨91579893229671, 114838864503621, target67⟩
      else ⟨92610685380711, 114838864565061, target67⟩
    else if x < 6918743992418961450 then
      ⟨91579894212711, 114838864503636, target67⟩
    else ⟨92610686363751, 114838864565076, target67⟩
  else if x < 6926677584067446920 then
    if x < 6926607214786400520 then
      if x < 6926572648621158560 then
        if x < 6926572236304304288 then
          ⟨186573690139476, 171133845382776, target68⟩
        else ⟨35294618667111, 113808064600986, target73⟩
      else if x < 6926572786060110096 then
        ⟨186573690139731, 171133845505656, target68⟩
      else ⟨35294619711591, 113808064723866, target73⟩
    else if x < 6926607764542206048 then
      if x < 6926607420944827488 then
        ⟨186577716671316, 171133845382791, target68⟩
      else ⟨36325410818151, 113808064601001, target73⟩
    else if x < 6926607970700633352 then
      ⟨186577716671571, 171133845505671, target68⟩
    else ⟨36325411862631, 113808064723881, target73⟩
  else if x < 6926818872385345604 then
    if x < 6926678133823252560 then
      if x < 6926677652786922576 then
        ⟨199587406193721, 196852723094646, target22⟩
      else ⟨199587154535481, 196852723094631, target22⟩
    else if x < 6926678202542728328 then
      ⟨199587406193481, 196852723033206, target22⟩
    else ⟨199587154535241, 196852723033191, target22⟩
  else if x < 6927099799753725964 then
    if x < 6926818941104821378 then
      ⟨186587430678546, 171133851107346, target40⟩
    else ⟨186587430678786, 171133851107361, target40⟩
  else if x < 6927099868473201682 then
    ⟨186591457210386, 171133851168786, target40⟩
  else ⟨186591457210626, 171133851168801, target40⟩
def get24 (x : ℕ) : Pass :=
  if x < 9277556245040480272 then
    if x < 9261934521350373380 then
      if x < 9259765872136835344 then
        if x < 6927663303757922420 then
          if x < 6927662822721585490 then
            ⟨186595735400466, 171133853134866, target34⟩
          else ⟨186595735400706, 171133853134881, target34⟩
        else if x < 6927663372477399210 then
          ⟨186595987058706, 171133853196306, target34⟩
        else ⟨186595987058946, 171133853196321, target34⟩
      else if x < 9260047347113537696 then
        if x < 9259836240881010848 then
          ⟨205127948858181, 205149985384056, target56⟩
        else ⟨165425316012171, 4061334623346, target0⟩
      else if x < 9260117715857713424 then
        ⟨205127948858421, 205149985445496, target56⟩
      else ⟨165421022093451, 4061334439026, target0⟩
    else if x < 9277485738861543456 then
      if x < 9264186321081483268 then
        if x < 9262215996310560772 then
          ⟨132399767815476, 132399767754051, target14⟩
        else ⟨132399767815491, 132399767815491, target14⟩
      else if x < 9264467796074700804 then
        ⟨106672280011431, 71962367386281, target46⟩
      else ⟨106668001821351, 71962367263401, target46⟩
    else if x < 9277485738919338240 then
      if x < 9277485738878050560 then
        ⟨106672280013351, 73061879013801, target0⟩
      else ⟨106668001823271, 73061878890921, target0⟩
    else if x < 9277485738935861280 then
      ⟨132399767815491, 132399767815491, target13⟩
    else ⟨132399767815476, 132399767754051, target13⟩
  else if x < 9295759485052145928 then
    if x < 9279671430549614752 then
      if x < 9279671430532845840 then
        if x < 9277556245056987264 then
          ⟨124485523292826, 105659236586151, target15⟩
        else ⟨124554242765466, 105659236954791, target15⟩
      else if x < 9279671430537037984 then
        ⟨132399767754051, 132399767815476, target31⟩
      else ⟨132399767815491, 132399767815491, target57⟩
    else if x < 9281927628372461728 then
      if x < 9279671430553807120 then
        ⟨132399767754036, 132399767754036, target31⟩
      else ⟨132399767815476, 132399767754051, target57⟩
    else if x < 9281927628372715792 then
      ⟨41989933713306, 105652609588056, target18⟩
    else ⟨42058653185946, 105652609956696, target18⟩
  else if x < 9297963249918296066 then
    if x < 9296040960028848224 then
      if x < 9295865038168409184 then
        ⟨205131975390021, 205149985384071, target56⟩
      else ⟨165425047576971, 4061334623271, target0⟩
    else if x < 9296146513145111816 then
      ⟨205131975390261, 205149985445511, target56⟩
    else ⟨165420753658251, 4061334438951, target0⟩
  else if x < 9300215049649405954 then
    if x < 9298244724878483458 then
      ⟨132399767754036, 132399767754036, target14⟩
    else ⟨132399767754051, 132399767815476, target14⟩
  else if x < 9300496524642623490 then
    ⟨105641487860391, 71962367386266, target46⟩
  else ⟨105637209670311, 71962367263386, target46⟩
def get25 (x : ℕ) : Pass :=
  if x < 9385536877627981840 then
    if x < 9315700227834916960 then
      if x < 9313585042325782536 then
        if x < 9313479283115172096 then
          if x < 9313479283073884416 then
            ⟨105641487862311, 73061879013786, target0⟩
          else ⟨105637209672231, 73061878890906, target0⟩
        else if x < 9313479283131695136 then
          ⟨132399767754051, 132399767815476, target13⟩
        else ⟨132399767754036, 132399767754036, target13⟩
      else if x < 9315700227818148104 then
        if x < 9313585042342289472 then
          ⟨123386280100506, 105659236586106, target15⟩
        else ⟨123454999573146, 105659236954746, target15⟩
      else if x < 9315700227824436320 then
        ⟨132399767815491, 132399767815491, target31⟩
      else ⟨132399767754051, 132399767815476, target57⟩
    else if x < 9367817079626942600 then
      if x < 9317956425659860064 then
        if x < 9315700227841205512 then
          ⟨132399767815476, 132399767754051, target31⟩
        else ⟨132399767754036, 132399767754036, target57⟩
      else if x < 9317956425660114184 then
        ⟨41994227632026, 105652609588101, target18⟩
      else ⟨42062947104666, 105652609956741, target18⟩
    else if x < 9368098554603645008 then
      if x < 9367852263999030352 then
        ⟨205136253580101, 205149985384551, target58⟩
      else ⟨205136505238341, 205149985384566, target58⟩
    else if x < 9368133738975732872 then
      ⟨205136253580341, 205149985445991, target58⟩
    else ⟨205136505238581, 205149985446006, target58⟩
  else if x < 9387757822392944776 then
    if x < 9385572130717450248 then
      if x < 9385536877689905280 then
        if x < 9385536877644488832 then
          ⟨132399767754051, 132399767815476, target32⟩
        else ⟨132399767754036, 132399767754036, target32⟩
      else if x < 9385536877706428432 then
        ⟨132399767754051, 132399767815476, target15⟩
      else ⟨132399767754036, 132399767754036, target15⟩
    else if x < 9385572130781438016 then
      if x < 9385572130733957184 then
        ⟨132399767815491, 132399767815491, target32⟩
      else ⟨132399767815476, 132399767754051, target32⟩
    else if x < 9385572130797961224 then
      ⟨132399767815491, 132399767815491, target15⟩
    else ⟨132399767815476, 132399767754051, target15⟩
  else if x < 9511780673644922882 then
    if x < 9387757822409713744 then
      if x < 9387757822395040848 then
        ⟨132399767815491, 132399767815491, target33⟩
      else ⟨132399767754051, 132399767815476, target33⟩
    else if x < 9387757822411809928 then
      ⟨132399767815476, 132399767754051, target33⟩
    else ⟨132399767754036, 132399767754036, target33⟩
  else if x < 9511815789297533956 then
    if x < 9511787270552174594 then
      ⟨159791695048746, 53551390282146, target22⟩
    else ⟨171143811048276, 186605693313876, target12⟩
  else if x < 9511822386202689540 then
    ⟨158692183421226, 53551390282026, target22⟩
  else ⟨171143810065236, 186605693313861, target12⟩
def get26 (x : ℕ) : Pass :=
  if x < 9530744912629399620 then
    if x < 9513300129829044228 then
      if x < 9512763911918060548 then
        if x < 9512236077651329154 then
          if x < 9512213743753238596 then
            ⟨188653032777831, 188643577197381, target28⟩
          else ⟨205141689397266, 205149992091666, target70⟩
        else if x < 9512248928125326466 then
          ⟨188653033760871, 188643577197396, target28⟩
        else ⟨205141689397506, 205149992091681, target70⟩
      else if x < 9512799027570673666 then
        if x < 9512776693706655108 then
          ⟨188657310967911, 188643579163461, target36⟩
        else ⟨91580396546151, 132362331071301, target74⟩
      else if x < 9512811878078744898 then
        ⟨188657311950951, 188643579163476, target36⟩
      else ⟨91580397529191, 132362331071316, target74⟩
    else if x < 9516141611473977348 then
      if x < 9513889811757318148 then
        if x < 9513300198550585346 then
          ⟨134317636412856, 29140063840581, target35⟩
        else ⟨134317637395896, 29140063840596, target35⟩
      else if x < 9513924927409963010 then
        ⟨132399767815476, 132399767754051, target12⟩
      else ⟨132399767754036, 132399767754036, target12⟩
    else if x < 9518360082471978372 then
      if x < 9516176727128686594 then
        ⟨205163983024656, 205163983024656, target77⟩
      else ⟨205163983024641, 205163983024641, target77⟩
    else if x < 9518360151191456066 then
      ⟨158690757359226, 53549964220026, target34⟩
    else ⟨159790000551546, 53549964220071, target34⟩
  else if x < 9800046167579689988 then
    if x < 9531873011592856964 then
      if x < 9531873011559307332 then
        if x < 9530744912631464066 then
          ⟨132371781331866, 35299151868741, target27⟩
        else ⟨132371782314906, 35299151868756, target27⟩
      else if x < 9531873011561403522 then
        ⟨132399767815476, 132399767754051, target30⟩
      else ⟨132399767754036, 132399767754036, target30⟩
    else if x < 9800011051927078914 then
      if x < 9531873011594955074 then
        ⟨132399767815491, 132399767815491, target52⟩
      else ⟨132399767754051, 132399767815476, target52⟩
    else if x < 9800017648851099650 then
      ⟨159787401130026, 53551390097826, target22⟩
    else ⟨171143811048531, 186605693436756, target12⟩
  else if x < 9800184980973813778 then
    if x < 9800149865321201676 then
      if x < 9800052764501614596 then
        ⟨158687889502506, 53551390097706, target22⟩
      else ⟨171143810065491, 186605693436741, target12⟩
    else if x < 9800162647075723276 then
      ⟨188649006245991, 188643577135941, target28⟩
    else ⟨205145715929106, 205149992153106, target70⟩
  else if x < 9800994290200216580 then
    if x < 9800197831447811090 then
      ⟨188649007229031, 188643577135956, target28⟩
    else ⟨205145715929346, 205149992153121, target70⟩
  else if x < 9801007072005850164 then
    ⟨188657562626151, 188643579224901, target36⟩
  else ⟨92611188697191, 132362331132741, target74⟩
def get27 (x : ℕ) : Pass :=
  if x < 11529540656133329160 then
    if x < 9806590460771173428 then
      if x < 9802120190039728132 then
        if x < 9801249033151520772 then
          if x < 9801042256377940010 then
            ⟨188657563609191, 188643579224916, target36⟩
          else ⟨92611189680231, 132362331132756, target74⟩
        else if x < 9801249101873061890 then
          ⟨134317384754616, 29140063779141, target35⟩
        else ⟨134317385737656, 29140063779156, target35⟩
      else if x < 9804371989772902404 then
        if x < 9802155305692372994 then
          ⟨132399767815491, 132399767815491, target12⟩
        else ⟨132399767754051, 132399767815476, target12⟩
      else if x < 9804407105427611650 then
        ⟨205163982963216, 205163982963216, target77⟩
      else ⟨205163982963201, 205163982963201, target77⟩
    else if x < 9820103389841725452 then
      if x < 9818975290911817740 then
        if x < 9806590529490651178 then
          ⟨158686463440506, 53549964035706, target34⟩
        else ⟨159785706632826, 53549964035751, target34⟩
      else if x < 9818975290913882130 then
        ⟨132367754800026, 35299151807301, target27⟩
      else ⟨132367755783066, 35299151807316, target27⟩
    else if x < 9820103389892052020 then
      if x < 9820103389843821586 then
        ⟨132399767815491, 132399767815491, target30⟩
      else ⟨132399767754051, 132399767815476, target30⟩
    else if x < 9820103389894150186 then
      ⟨132399767815476, 132399767754051, target52⟩
    else ⟨132399767754036, 132399767754036, target52⟩
  else if x < 11529646140528019616 then
    if x < 11529575771783844112 then
      if x < 11529541618235349004 then
        if x < 11529540793576474760 then
          ⟨170085041210196, 170095000168071, target11⟩
        else ⟨170089319400276, 170095000168551, target18⟩
      else if x < 11529542717780525452 then
        ⟨134315260315956, 134315260254531, target1⟩
      else ⟨132399767815491, 132399767815491, target67⟩
    else if x < 11529576802607436818 then
      if x < 11529575977948562512 then
        ⟨170081014678356, 170095000168056, target11⟩
      else ⟨170089571058516, 170095000168566, target18⟩
    else if x < 11529577902152614226 then
      ⟨134315260254516, 134315260254516, target1⟩
    else ⟨132399767754051, 132399767815476, target67⟩
  else if x < 11529822543439468612 then
    if x < 11529822131110031456 then
      if x < 11529646209249592416 then
        ⟨170081266336596, 170095000168296, target15⟩
      else ⟨170085544526676, 170095000168326, target15⟩
    else if x < 11529822268553177168 then
      ⟨170085041210451, 170095000290951, target11⟩
    else ⟨170089319400531, 170095000291431, target18⟩
  else if x < 11529857246760546464 then
    if x < 11529824192757235828 then
      ⟨134315260315971, 134315260315971, target1⟩
    else ⟨132399767815476, 132399767754051, target67⟩
  else if x < 11529857452925265032 then
    ⟨170081014678611, 170095000290936, target11⟩
  else ⟨170089571058771, 170095000291446, target18⟩
def get28 (x : ℕ) : Pass :=
  if x < 13835414400128831760 then
    if x < 11534002405611931012 then
      if x < 11530385493392885124 then
        if x < 11529927615504722192 then
          if x < 11529859377129324714 then
            ⟨134315260254531, 134315260315956, target1⟩
          else ⟨132399767754036, 132399767754036, target67⟩
        else if x < 11529927684226295048 then
          ⟨170081266336851, 170095000291176, target15⟩
        else ⟨170085544526931, 170095000291206, target15⟩
      else if x < 11530420677764974914 then
        if x < 11530386043165475892 then
          ⟨134315260315971, 134315260315971, target9⟩
        else ⟨134315260315956, 134315260254531, target9⟩
      else if x < 11530421227537565738 then
        ⟨134315260254531, 134315260315956, target9⟩
      else ⟨134315260254516, 134315260254516, target9⟩
    else if x < 13835379284476252424 then
      if x < 11534283880605418548 then
        if x < 11534002474331408706 then
          ⟨97872225901416, 43569787536441, target18⟩
        else ⟨97940945374056, 43569787536531, target18⟩
      else if x < 11534283949324896298 then
        ⟨97876519820136, 43569787720761, target18⟩
      else ⟨97945239292776, 43569787720851, target18⟩
    else if x < 13835380246549370892 then
      if x < 13835379421915269256 then
        ⟨170085040288596, 170098775041671, target9⟩
      else ⟨170089318478676, 170098775042151, target17⟩
    else if x < 13835381346061517196 then
      ⟨205163983024656, 205163983024656, target78⟩
    else ⟨170103059017746, 170098782793746, target75⟩
  else if x < 13835695875105534112 then
    if x < 13835660759452954720 then
      if x < 13835415430921458706 then
        if x < 13835414606287357008 then
          ⟨170081013756756, 170098775041656, target9⟩
        else ⟨170089570136916, 170098775042166, target17⟩
      else if x < 13835416530433605970 then
        ⟨205163983024641, 205163983024641, target78⟩
      else ⟨170103059017986, 170098782793761, target75⟩
    else if x < 13835661171770005572 then
      if x < 13835660896891971664 then
        ⟨170085040288851, 170098775164551, target9⟩
      else ⟨170089318478931, 170098775165031, target17⟩
    else if x < 13835662821038227572 then
      ⟨205163982963216, 205163982963216, target78⟩
    else ⟨170103310675986, 170098782855186, target75⟩
  else if x < 13836224121723422084 then
    if x < 13835696356142093442 then
      if x < 13835696081264059528 then
        ⟨170081013757011, 170098775164536, target9⟩
      else ⟨170089570137171, 170098775165046, target17⟩
    else if x < 13835698005410316458 then
      ⟨205163982963201, 205163982963201, target78⟩
    else ⟨170103310676226, 170098782855201, target75⟩
  else if x < 13836259306095511874 then
    if x < 13836224671479497780 then
      ⟨98971452255096, 46660905698121, target1⟩
    else ⟨98975746173816, 46660905882441, target1⟩
  else if x < 13836259855851587626 then
    ⟨99040171666296, 46660905698196, target1⟩
  else ⟨99044465585016, 46660905882516, target1⟩
def get29 (x : ℕ) : Pass :=
  if x < 18483195156947271840 then
    if x < 13838436407838769548 then
      if x < 13837873457884829708 then
        if x < 13837593632175293828 then
          if x < 13837592601383146626 then
            ⟨116759306999736, 28794188765061, target1⟩
          else ⟨116755013081016, 28794188765016, target1⟩
        else if x < 13837593700894771522 then
          ⟨186587680370706, 171129573900306, target39⟩
        else ⟨186587680370946, 171129573900321, target39⟩
      else if x < 13837875107152266292 then
        if x < 13837873526604305426 then
          ⟨116828026410936, 28794189072261, target1⟩
        else ⟨116823732492216, 28794189072216, target1⟩
      else if x < 13837875175871744042 then
        ⟨186591958560786, 171129574023186, target39⟩
      else ⟨186591958561026, 171129574023201, target39⟩
    else if x < 18483124793000857616 then
      if x < 13838436957594583156 then
        if x < 13838436476558246226 then
          ⟨181871207543826, 100623460757526, target23⟩
        else ⟨181871224321026, 100623460757601, target23⟩
      else if x < 13838437026314059946 then
        ⟨181871475979026, 100623461064726, target23⟩
      else ⟨181871492756226, 100623461064801, target23⟩
    else if x < 18483124808981676304 then
      if x < 18483124804719742992 then
        ⟨91543210195611, 2290102151286, target59⟩
      else ⟨91543209151131, 2282049087606, target41⟩
    else if x < 18483124826186318096 then
      ⟨21587697571206, 80476415436981, target57⟩
    else ⟨205163983024656, 205163983024656, target79⟩
  else if x < 18483406301162766496 then
    if x < 18483195190602434592 then
      if x < 18483195173459724320 then
        if x < 18483195161208162336 then
          ⟨36297937492071, 76081074244521, target61⟩
        else ⟨36298189150311, 76081075227561, target60⟩
      else if x < 18483195177721659552 then
        ⟨91539182619291, 2282049087366, target42⟩
      else ⟨134315260254516, 134315260254516, target0⟩
    else if x < 18483406277548707968 then
      if x < 18483406267960529024 then
        ⟨91539181636251, 2281797429126, target0⟩
      else ⟨92574002346651, 2290102212726, target59⟩
    else if x < 18483406283941609632 then
      ⟨92574001302171, 2282049149046, target41⟩
    else ⟨22686940763526, 80476415621301, target57⟩
  else if x < 18483476652681593104 then
    if x < 18483476636167833856 then
      if x < 18483476629776498960 then
        ⟨205163982963216, 205163982963216, target79⟩
      else ⟨36301964023911, 76081074305961, target61⟩
    else if x < 18483476646288689408 then
      ⟨36302467340391, 76081075350441, target60⟩
    else ⟨92569974770331, 2282049148806, target42⟩
  else if x < 18483969227468572928 then
    if x < 18483476663414884608 then
      ⟨134315260254531, 134315260315956, target0⟩
    else ⟨92569973787291, 2281797490566, target0⟩
  else if x < 18483969229599541280 then
    ⟨132399767754036, 132399767754036, target59⟩
  else ⟨132399767754051, 132399767815476, target59⟩
def get30 (x : ℕ) : Pass :=
  if x < 18491850508010536992 then
    if x < 18485165479535198224 then
      if x < 18484039613367783552 then
        if x < 18484039596208558208 then
          if x < 18484039581826289792 then
            ⟨36306242091111, 58557609704361, target59⟩
          else ⟨36306493749351, 58557609765801, target59⟩
        else if x < 18484039598339526672 then
          ⟨132399767754036, 132399767754036, target41⟩
        else ⟨132399767754051, 132399767815476, target41⟩
      else if x < 18485095111327825952 then
        if x < 18484039615531782160 then
          ⟨202698608883216, 202698608883216, target57⟩
        else ⟨202698608821776, 202698608821776, target57⟩
      else if x < 18485095113458524416 then
        ⟨132399767754036, 132399767754036, target7⟩
      else ⟨132399767754051, 132399767815476, target7⟩
    else if x < 18487346911046549536 then
      if x < 18485165487525339264 then
        if x < 18485165481665896576 then
          ⟨132399767754036, 132399767754036, target4⟩
        else ⟨132399767754051, 132399767815476, target4⟩
      else if x < 18485165489656053776 then
        ⟨132399767754036, 132399767754036, target22⟩
      else ⟨132399767754051, 132399767815476, target22⟩
    else if x < 18487346918561816832 then
      if x < 18487346913193763072 then
        ⟨148855248411291, 2317826152566, target36⟩
      else ⟨148855249394331, 2317826214006, target36⟩
    else if x < 18487346920709046304 then
      ⟨110091203933016, 110433190685016, target22⟩
    else ⟨108991692305496, 110433190193496, target22⟩
  else if x < 18519118490348028168 then
    if x < 18491920877349314688 then
      if x < 18491920877287391248 then
        if x < 18491850508027044096 then
          ⟨132399767754051, 132399767815476, target58⟩
        else ⟨132399767754036, 132399767754036, target58⟩
      else if x < 18491920877303898240 then
        ⟨132399767754051, 132399767815476, target37⟩
      else ⟨132399767754036, 132399767754036, target37⟩
    else if x < 18519118474367209480 then
      if x < 18491920877365837840 then
        ⟨132399767754051, 132399767815476, target18⟩
      else ⟨132399767754036, 132399767754036, target18⟩
    else if x < 18519118486086094856 then
      ⟨91542958537371, 2290102151271, target59⟩
    else ⟨91542957492891, 2282049087591, target41⟩
  else if x < 18519224039196066848 then
    if x < 18519224022417277024 then
      if x < 18519118507552669960 then
        ⟨3995512575366, 80476415436891, target57⟩
      else ⟨205163983024641, 205163983024641, target79⟩
    else if x < 18519224026678166560 then
      ⟨35267145341031, 76081074244506, target61⟩
    else ⟨35267396999271, 76081075227546, target60⟩
  else if x < 18519224056340841504 then
    if x < 18519224043458003040 then
      ⟨91534904429211, 2282049087336, target42⟩
    else ⟨134315260315956, 134315260254531, target0⟩
  else if x < 18519399949326880832 then
    ⟨91534903446171, 2281797429096, target0⟩
  else ⟨92573750688411, 2290102212711, target59⟩
def get31 (x : ℕ) : Pass :=
  if x < 18521088792694145056 then
    if x < 18519962908834923776 then
      if x < 18519505501637838080 then
        if x < 18519399982529118304 then
          if x < 18519399965307961440 then
            ⟨92573749643931, 2282049149031, target41⟩
          else ⟨5094755767686, 80476415621211, target57⟩
        else if x < 18519505495246504200 then
          ⟨205163982963201, 205163982963201, target79⟩
        else ⟨35271171872871, 76081074305946, target61⟩
      else if x < 18519505518417936648 then
        if x < 18519505512025031936 then
          ⟨35271675189351, 76081075350426, target60⟩
        else ⟨92565696580251, 2282049148776, target42⟩
      else if x < 18519505529153291520 then
        ⟨134315260315971, 134315260315971, target0⟩
      else ⟨92565695597211, 2281797490536, target0⟩
    else if x < 18520068461944901696 then
      if x < 18520068445165850632 then
        if x < 18519962910965892128 then
          ⟨132399767815476, 132399767754051, target59⟩
        else ⟨132399767815491, 132399767815491, target59⟩
      else if x < 18520068447296294976 then
        ⟨35275449940071, 58557609704346, target59⟩
      else ⟨35275701598311, 58557609765786, target59⟩
    else if x < 18520068479106191424 then
      if x < 18520068464075870216 then
        ⟨132399767815476, 132399767754051, target41⟩
      else ⟨132399767815491, 132399767815491, target41⟩
    else if x < 18520068481270190088 then
      ⟨202698608883201, 202698608883201, target57⟩
    else ⟨202698608821761, 202698608821761, target57⟩
  else if x < 18523340599926071552 then
    if x < 18521194353261682752 then
      if x < 18521194345005203464 then
        if x < 18521088794824843520 then
          ⟨132399767815476, 132399767754051, target7⟩
        else ⟨132399767815491, 132399767815491, target7⟩
      else if x < 18521194347135901760 then
        ⟨132399767815476, 132399767754051, target4⟩
      else ⟨132399767815491, 132399767815491, target4⟩
    else if x < 18523340592410804256 then
      if x < 18521194355392397320 then
        ⟨132399767815476, 132399767754051, target22⟩
      else ⟨132399767815491, 132399767815491, target22⟩
    else if x < 18523340594558017792 then
      ⟨148854996753051, 2317826152551, target36⟩
    else ⟨148854997736091, 2317826213991, target36⟩
  else if x < 18527949743023734792 then
    if x < 18527844189108453408 then
      if x < 18523340602073301024 then
        ⟨110095497851736, 110433190685061, target22⟩
      else ⟨108995986224216, 110433190193541, target22⟩
    else if x < 18527844189124960512 then
      ⟨132399767815491, 132399767815491, target58⟩
    else ⟨132399767815476, 132399767754051, target58⟩
  else if x < 18527949743087722560 then
    if x < 18527949743040241728 then
      ⟨132399767815491, 132399767815491, target37⟩
    else ⟨132399767815476, 132399767754051, target37⟩
  else if x < 18527949743104245768 then
    ⟨132399767815491, 132399767815491, target18⟩
  else ⟨132399767815476, 132399767754051, target18⟩
def get32 (x : ℕ) : Pass :=
  if x < 18592020657466836096 then
    if x < 18591457680266889280 then
      if x < 18591211389410870288 then
        if x < 18591176234701490184 then
          if x < 18591176221820715144 then
            ⟨91538680408731, 2290353809031, target61⟩
          else ⟨132399767754036, 132399767754036, target44⟩
        else if x < 18591176239029485704 then
          ⟨91538678319771, 2281797428871, target43⟩
        else ⟨46700063719521, 99521124530946, target18⟩
      else if x < 18591211419073545232 then
        if x < 18591211406190706768 then
          ⟨91534653876891, 2290353809016, target61⟩
        else ⟨132399767815476, 132399767754051, target44⟩
      else if x < 18591211423401541712 then
        ⟨91534651787931, 2281797428856, target43⟩
      else ⟨46700063719776, 99521124530976, target18⟩
    else if x < 18591492864370541696 then
      if x < 18591457707513940032 then
        if x < 18591457696780648528 then
          ⟨92569472559771, 2290353870471, target61⟩
        else ⟨132399767754051, 132399767815476, target44⟩
      else if x < 18591457714005934160 then
        ⟨92569470470811, 2281797490311, target43⟩
      else ⟨46700315377761, 99521124592386, target18⟩
    else if x < 18591492891885995136 then
      if x < 18591492881150640264 then
        ⟨92565446027931, 2290353870456, target61⟩
      else ⟨132399767815491, 132399767815491, target44⟩
    else if x < 18591492898377990280 then
      ⟨92565443938971, 2281797490296, target43⟩
    else ⟨46700315378016, 99521124592416, target18⟩
  else if x < 18593181707737841672 then
    if x < 18593146523634155536 then
      if x < 18592055841838893120 then
        if x < 18592020659630834704 then
          ⟨76076796054201, 19805263074951, target79⟩
        else ⟨58553329486521, 19805262952071, target79⟩
      else if x < 18592055844002891784 then
        ⟨76072769522361, 19805263074936, target79⟩
      else ⟨58549302954681, 19805262952056, target79⟩
    else if x < 18593146531624296576 then
      if x < 18593146525764853888 then
        ⟨132399767754036, 132399767754036, target3⟩
      else ⟨132399767754051, 132399767815476, target3⟩
    else if x < 18593146533755011088 then
      ⟨132399767754036, 132399767754036, target21⟩
    else ⟨132399767754051, 132399767815476, target21⟩
  else if x < 18595398323350814736 then
    if x < 18593181715994320960 then
      if x < 18593181709868539968 then
        ⟨132399767815476, 132399767754051, target3⟩
      else ⟨132399767815491, 132399767815491, target3⟩
    else if x < 18593181718125035528 then
      ⟨132399767815476, 132399767754051, target21⟩
    else ⟨132399767815491, 132399767815491, target21⟩
  else if x < 18595433507456565256 then
    if x < 18595398325498028160 then
      ⟨148850718562971, 2317826152071, target28⟩
    else ⟨148850719546011, 2317826213511, target28⟩
  else if x < 18595433509603778624 then
    ⟨148846692031131, 2317826152056, target28⟩
  else ⟨148846693014171, 2317826213496, target28⟩
def get33 (x : ℕ) : Pass :=
  if x < 18737789750798190594 then
    if x < 18736136088870585472 then
      if x < 18735573152267634752 then
        if x < 18599937105283555392 then
          if x < 18599901920659587088 then
            ⟨132399767815491, 132399767815491, target17⟩
          else ⟨132399767815476, 132399767754051, target17⟩
        else if x < 18599937105300078600 then
          ⟨132399767754051, 132399767815476, target17⟩
        else ⟨132399767754036, 132399767754036, target17⟩
      else if x < 18735608336637625472 then
        if x < 18735573168844574784 then
          ⟨132399767754036, 132399767754036, target54⟩
        else ⟨35275697322651, 2285820668826, target54⟩
      else if x < 18735608352946131072 then
        ⟨132399767815476, 132399767754051, target54⟩
      else ⟨36306489473691, 2285820668841, target54⟩
    else if x < 18736171272974239808 then
      if x < 18736136102187500672 then
        if x < 18736136089403196672 then
          ⟨142133532636711, 94880165081511, target12⟩
        else ⟨143235560847126, 95980180027926, target8⟩
      else if x < 18736136118797468928 then
        ⟨92565448275816, 58549560055416, target48⟩
      else ⟨92565699933816, 58549308397416, target47⟩
    else if x < 18736171286557493312 then
      if x < 18736171273773156608 then
        ⟨141034289444391, 94880165081466, target12⟩
      else ⟨143235577624326, 95980180028001, target8⟩
    else if x < 18736171302899026176 then
      ⟨92569474807656, 58549560055431, target48⟩
    else ⟨92569978123896, 58549308397446, target47⟩
  else if x < 19023522603198449672 then
    if x < 18738352703914639428 then
      if x < 18738352700718579842 then
        if x < 18737789751064527876 then
          ⟨132399767754036, 132399767754036, target50⟩
        else ⟨132399767815476, 132399767754051, target50⟩
      else if x < 18738352700984918084 then
        ⟨132399767754036, 132399767754036, target25⟩
      else ⟨132399767815476, 132399767754051, target25⟩
    else if x < 18744545153189610500 then
      if x < 18738352704180977794 then
        ⟨132399767754036, 132399767754036, target64⟩
      else ⟨132399767815476, 132399767754051, target64⟩
    else if x < 18744545153191675906 then
      ⟨132399767815476, 132399767754051, target53⟩
    else ⟨132399767754036, 132399767754036, target53⟩
  else if x < 19024367012630627344 then
    if x < 19023557787568440336 then
      if x < 19023522619775389704 then
        ⟨132399767754051, 132399767815476, target54⟩
      else ⟨35275445664411, 2285820607386, target54⟩
    else if x < 19023557803876945936 then
      ⟨132399767815491, 132399767815491, target54⟩
    else ⟨36306237815451, 2285820607401, target54⟩
  else if x < 19024367028078248976 then
    if x < 19024367013163238432 then
      ⟨142064813164071, 94880164712871, target12⟩
    else ⟨143166841374486, 95980179659286, target8⟩
  else if x < 19024367044704732192 then
    ⟨91534656124776, 58549559993976, target48⟩
  else ⟨91534907782776, 58549308335976, target47⟩
def get34 (x : ℕ) : Pass :=
  if x < 19600019625766682704 then
    if x < 19026583627674681356 then
      if x < 19025739201728743426 then
        if x < 19024402212448241672 then
          if x < 19024402197533198368 then
            ⟨140965569971751, 94880164712826, target12⟩
          else ⟨143166858151686, 95980179659361, target8⟩
        else if x < 19024402228806289440 then
          ⟨91538682656616, 58549559993991, target48⟩
        else ⟨91539185972856, 58549308336006, target47⟩
      else if x < 19026583626609328146 then
        if x < 19025739201995080708 then
          ⟨132399767754051, 132399767815476, target50⟩
        else ⟨132399767815491, 132399767815491, target50⟩
      else if x < 19026583626875666444 then
        ⟨132399767754051, 132399767815476, target25⟩
      else ⟨132399767815491, 132399767815491, target25⟩
    else if x < 19599984441663029384 then
      if x < 19032494601972941828 then
        if x < 19026583627941019666 then
          ⟨132399767754051, 132399767815476, target64⟩
        else ⟨132399767815491, 132399767815491, target64⟩
      else if x < 19032494601975007234 then
        ⟨132399767815491, 132399767815491, target53⟩
      else ⟨132399767754051, 132399767815476, target53⟩
    else if x < 19599984454979944584 then
      if x < 19599984442195640584 then
        ⟨53481341424246, 80496551309946, target77⟩
      else ⟨179230200961371, 12259247499321, target12⟩
    else if x < 19599984471589912840 then
      ⟨132399767754036, 132399767754036, target49⟩
    else ⟨35271167474361, 19809285208986, target55⟩
  else if x < 19600301098595909768 then
    if x < 19600265914492256336 then
      if x < 19600019639349936208 then
        if x < 19600019626565599504 then
          ⟨54580584616566, 80496551309991, target77⟩
        else ⟨179298920434011, 12259247499411, target12⟩
      else if x < 19600019655691469072 then
        ⟨132399767815476, 132399767754051, target49⟩
      else ⟨36301959625401, 19809285209001, target55⟩
    else if x < 19600265929939877968 then
      if x < 19600265915024867424 then
        ⟨71069232501366, 80496551494266, target77⟩
      else ⟨180329444153691, 12259247683641, target12⟩
    else if x < 19600265946566361184 then
      ⟨132399767754051, 132399767815476, target49⟩
    else ⟨35267140942521, 19809285147546, target55⟩
  else if x < 19602201053510238338 then
    if x < 19600301114309869704 then
      if x < 19600301099394826400 then
        ⟨72168475693686, 80496551494311, target77⟩
      else ⟨180398163626331, 12259247683731, target12⟩
    else if x < 19600301130667917472 then
      ⟨132399767815491, 132399767815491, target49⟩
    else ⟨36297933093561, 19809285147561, target55⟩
  else if x < 19602201056706297924 then
    if x < 19602201053776576580 then
      ⟨132399767754036, 132399767754036, target24⟩
    else ⟨132399767815476, 132399767754051, target24⟩
  else if x < 19602201056972636290 then
    ⟨145162285225371, 6714513060921, target12⟩
  else ⟨145231004698011, 6714513061011, target12⟩
def get35 (x : ℕ) : Pass :=
  if x < 20757376560154024004 then
    if x < 20757130267655688464 then
      if x < 19608956453754437700 then
        if x < 19602482529535787020 then
          if x < 19602482528736772108 then
            ⟨132399767754051, 132399767815476, target24⟩
          else ⟨132399767815491, 132399767815491, target24⟩
        else if x < 19602482529802125330 then
          ⟨144063042033051, 6714512876601, target12⟩
        else ⟨144131761505691, 6714512876691, target12⟩
      else if x < 19609237930861854732 then
        if x < 19608956453756502146 then
          ⟨132399767815476, 132399767754051, target35⟩
        else ⟨132399767754036, 132399767754036, target35⟩
      else if x < 19609237930863919122 then
        ⟨132399767815491, 132399767815491, target35⟩
      else ⟨132399767754051, 132399767815476, target35⟩
    else if x < 20757165451761438984 then
      if x < 20757130269803163808 then
        if x < 20757130268192557216 then
          ⟨132354025304901, 58595047712376, target70⟩
        else ⟨35289434446491, 2304085613466, target74⟩
      else if x < 20757130270340032784 then
        ⟨132354025305141, 58595047773816, target70⟩
      else ⟨35289435429531, 2304085674906, target74⟩
    else if x < 20757165453908914272 then
      if x < 20757165452566742112 then
        ⟨132358051836741, 58595047712391, target70⟩
      else ⟨36320226597531, 2304085613481, target74⟩
    else if x < 20757165454714217736 then
      ⟨132358051836981, 58595047773831, target70⟩
    else ⟨36320227580571, 2304085674921, target74⟩
  else if x < 20758220982986998156 then
    if x < 20757658033000028172 then
      if x < 20757376564448986500 then
        if x < 20757376560422458498 then
          ⟨132367765843986, 58595054419986, target56⟩
        else ⟨132367765844226, 58595054420001, target56⟩
      else if x < 20757376564717422914 then
        ⟨116210037785511, 160129454909061, target0⟩
      else ⟨116205743866791, 160129454909016, target0⟩
    else if x < 20757658039442474036 then
      if x < 20757658033268462610 then
        ⟨132371792375826, 58595054481426, target56⟩
      else ⟨132371792376066, 58595054481441, target56⟩
    else if x < 20757658039710910506 then
      ⟨116209769350311, 160129454601861, target0⟩
    else ⟨116205475431591, 160129454601816, target0⟩
  else if x < 20761633864890206368 then
    if x < 20758220985134481524 then
      if x < 20758220983255433554 then
        ⟨132376070565906, 58595056447506, target58⟩
      else ⟨132376070566146, 58595056447521, target58⟩
    else if x < 20758220985402917034 then
      ⟨132376322224146, 58595056508946, target58⟩
    else ⟨132376322224386, 58595056508961, target58⟩
  else if x < 20761669049530729568 then
    if x < 20761633864906975504 then
      ⟨148846951379781, 58599074244456, target33⟩
    else ⟨148846951380021, 58599074305896, target33⟩
  else if x < 20761669049547498760 then
    ⟨148851229569861, 58599074244486, target33⟩
  else ⟨148851229570101, 58599074305926, target33⟩
def get36 (x : ℕ) : Pass :=
  if x < 23060831427948071048 then
    if x < 23060725875100143888 then
      if x < 20762724588740149644 then
        if x < 20761739418822256720 then
          if x < 20761739418807583824 then
            ⟨132399767815491, 132399767815491, target38⟩
          else ⟨132399767754051, 132399767815476, target38⟩
        else if x < 20761739418824352904 then
          ⟨132399767815476, 132399767754051, target38⟩
        else ⟨132399767754036, 132399767754036, target38⟩
      else if x < 20762724588756926580 then
        if x < 20762724588742246738 then
          ⟨132399767815491, 132399767815491, target36⟩
        else ⟨132399767754051, 132399767815476, target36⟩
      else if x < 20762724588759023786 then
        ⟨132399767815476, 132399767754051, target36⟩
      else ⟨132399767754036, 132399767754036, target36⟩
    else if x < 23060761059203830024 then
      if x < 23060725877247619232 then
        if x < 23060725875637012640 then
          ⟨132399767754051, 132399767815476, target75⟩
        else ⟨35289182788251, 2303833955226, target67⟩
      else if x < 23060725877784488208 then
        ⟨132399767754036, 132399767754036, target75⟩
      else ⟨35289183771291, 2303834016666, target67⟩
    else if x < 23060761061351305312 then
      if x < 23060761060009133152 then
        ⟨132399767815491, 132399767815491, target75⟩
      else ⟨36319974939291, 2303833955241, target67⟩
    else if x < 23060761062156608776 then
      ⟨132399767815476, 132399767754051, target75⟩
    else ⟨36319975922331, 2303834016681, target67⟩
  else if x < 23067481272125575440 then
    if x < 23060972171878991236 then
      if x < 23060831430095546448 then
        if x < 23060831428216505424 then
          ⟨132399767815491, 132399767815491, target76⟩
        else ⟨132399767754051, 132399767815476, target76⟩
      else if x < 23060831430363980936 then
        ⟨132399767815476, 132399767754051, target76⟩
      else ⟨132399767754036, 132399767754036, target76⟩
    else if x < 23061253646855963700 then
      if x < 23060972172147427650 then
        ⟨114844550934561, 58594552086786, target13⟩
      else ⟨114844550934816, 58594552086816, target13⟩
    else if x < 23061253647124400170 then
      ⟨114848829124641, 58594552209666, target13⟩
    else ⟨114848829124896, 58594552209696, target13⟩
  else if x < 23067586826047113352 then
    if x < 23067516456766066952 then
      if x < 23067481272125829280 then
        ⟨147815907570501, 58598822585976, target40⟩
      else ⟨147815907570741, 58598822647416, target40⟩
    else if x < 23067516456766320736 then
      ⟨147819934102341, 58598822585991, target40⟩
    else ⟨147819934102581, 58598822647431, target40⟩
  else if x < 23067586826047367248 then
    if x < 23067586826047145040 then
      ⟨147824212292421, 58598822586471, target34⟩
    else ⟨147824463950661, 58598822586486, target34⟩
  else if x < 23067586826047399048 then
    ⟨147824212292661, 58598822647911, target34⟩
  else ⟨147824463950901, 58598822647926, target34⟩
def get37 (x : ℕ) : Pass :=
  if x < 27672526240071436424 then
    if x < 23068571995981775244 then
      if x < 23068009041733392396 then
        if x < 23067727564609979780 then
          if x < 23067727564609492098 then
            ⟨147829648109601, 58598829293826, target68⟩
          else ⟨147829648109856, 58598829293856, target68⟩
        else if x < 23067727564610013506 then
          ⟨91562377878171, 2299564500021, target73⟩
        else ⟨91562378922651, 2299564500051, target73⟩
      else if x < 23068009041734173748 then
        if x < 23068009041733424146 then
          ⟨147833674641441, 58598829355266, target68⟩
        else ⟨147833674641696, 58598829355296, target68⟩
      else if x < 23068009041734207530 then
        ⟨92593170029211, 2299564561461, target73⟩
      else ⟨92593171073691, 2299564561491, target73⟩
    else if x < 27672420686957170960 then
      if x < 23068571995982037108 then
        if x < 23068571995981807954 then
          ⟨126071311008006, 98422133058081, target22⟩
        else ⟨126071311007766, 98422133058066, target22⟩
      else if x < 23068571995982069930 then
        ⟨126071059349766, 98422132996641, target22⟩
      else ⟨126071059349526, 98422132996626, target22⟩
    else if x < 27672455871327195400 then
      if x < 27672420686973939872 then
        ⟨134315260254531, 134315260315956, target23⟩
      else ⟨134315260254516, 134315260254516, target23⟩
    else if x < 27672455871343964256 then
      ⟨134315260315971, 134315260315971, target23⟩
    else ⟨134315260315956, 134315260254531, target23⟩
  else if x < 27672948452536883212 then
    if x < 27672666977576687684 then
      if x < 27672526240088205392 then
        if x < 27672526240073532496 then
          ⟨132399767815491, 132399767815491, target34⟩
        else ⟨132399767754051, 132399767815476, target34⟩
      else if x < 27672526240090301576 then
        ⟨132399767815476, 132399767754051, target34⟩
      else ⟨132399767754036, 132399767754036, target34⟩
    else if x < 27672666977610237316 then
      if x < 27672666977578783874 then
        ⟨113813507125281, 58590524571906, target5⟩
      else ⟨113813507125536, 58590524571936, target5⟩
    else if x < 27672666977612335426 then
      ⟨113813758783521, 58590525554946, target6⟩
    else ⟨113813758783776, 58590525554976, target6⟩
  else if x < 27673511402490823052 then
    if x < 27672948452587209780 then
      if x < 27672948452538979346 then
        ⟨113817533657121, 58590524633346, target5⟩
      else ⟨113817533657376, 58590524633376, target5⟩
    else if x < 27672948452589307946 then
      ⟨113818036973601, 58590525677826, target6⟩
    else ⟨113818036973856, 58590525677856, target6⟩
  else if x < 27673511402507599988 then
    if x < 27673511402492920146 then
      ⟨113821811847201, 58590526599426, target7⟩
    else ⟨113821811847456, 58590526599456, target7⟩
  else if x < 27673511402509697194 then
    ⟨113822063505441, 58590526660866, target7⟩
  else ⟨113822063505696, 58590526660896, target7⟩
def get38 (x : ℕ) : Pass :=
  if x < 36929553385163853952 then
    if x < 36929552859022360848 then
      if x < 36929552821576007952 then
        if x < 27674707671126525024 then
          if x < 27674672486752594192 then
            ⟨108994543385016, 22128668158341, target34⟩
          else ⟨110093786577336, 22128668342661, target34⟩
        else if x < 27674707671126779144 then
          ⟨108990249466296, 22128668158296, target34⟩
        else ⟨110089492658616, 22128668342616, target34⟩
      else if x < 36929552837555785744 then
        if x < 36929552825836900368 then
          ⟨19805262030966, 74019741600441, target79⟩
        else ⟨134315260315956, 134315260254531, target57⟩
      else if x < 36929552854694367248 then
        ⟨90654298767531, 1527208315506, target0⟩
      else ⟨91543208167851, 1251005278326, target44⟩
    else if x < 36929552979252478112 then
      if x < 36929552962738980896 then
        if x < 36929552958478090400 then
          ⟨108029887985496, 113525298641496, target18⟩
        else ⟨36297936447591, 74019489942441, target43⟩
      else if x < 36929552974990542880 then
        ⟨36298188105831, 74019490925481, target0⟩
      else ⟨91539182619051, 1251256936326, target45⟩
    else if x < 36929553369184338080 then
      if x < 36929552992133253152 then
        ⟨124562828768856, 114627075192231, target15⟩
      else ⟨36298188105351, 74015212735401, target46⟩
    else if x < 36929553375575675008 then
      ⟨19809288562806, 74019741661881, target79⟩
    else ⟨134315260315971, 134315260315971, target57⟩
  else if x < 36929554484641925376 then
    if x < 36929553512477755648 then
      if x < 36929553408777912480 then
        if x < 36929553402285920384 then
          ⟨90658592686251, 1527208499826, target0⟩
        else ⟨92574000318891, 1251005339766, target44⟩
      else if x < 36929553506086420752 then
        ⟨107961168512856, 113525298272856, target18⟩
      else ⟨36301962979431, 74019490003881, target43⟩
    else if x < 36929553528991514896 then
      if x < 36929553522598611200 then
        ⟨36302466295911, 74019491048361, target0⟩
      else ⟨92569974770091, 1251256997766, target45⟩
    else if x < 36929553539724806400 then
      ⟨124494109296216, 114627074823591, target15⟩
    else ⟨36302466295431, 74015212858281, target46⟩
  else if x < 36929556667617591328 then
    if x < 36929554639235911808 then
      if x < 36929554486772893728 then
        ⟨132399767815476, 132399767754051, target61⟩
      else ⟨132399767815491, 132399767815491, target61⟩
    else if x < 36929554641399910416 then
      ⟨36306492827271, 74015213841321, target44⟩
    else ⟨36306241169031, 74015213779881, target44⟩
  else if x < 36929556812509880448 then
    if x < 36929556669748289792 then
      ⟨132399767754036, 132399767754036, target5⟩
    else ⟨132399767754051, 132399767815476, target5⟩
  else if x < 36929556814640594960 then
    ⟨132399767754036, 132399767754036, target19⟩
  else ⟨132399767754051, 132399767815476, target19⟩
def get39 (x : ℕ) : Pass :=
  if x < 36965616960641433696 then
    if x < 36965616734247584008 then
      if x < 36929569858998779936 then
        if x < 36929561202475417616 then
          if x < 36929561075231637536 then
            ⟨132399767754051, 132399767815476, target68⟩
          else ⟨132399767754036, 132399767754036, target68⟩
        else if x < 36929561204622631040 then
          ⟨148851221879211, 1287034001286, target30⟩
        else ⟨148851222862251, 1287034062726, target30⟩
      else if x < 36929569997032333440 then
        if x < 36929569859015287040 then
          ⟨132399767754051, 132399767815476, target56⟩
        else ⟨132399767754036, 132399767754036, target56⟩
      else if x < 36929569997048856592 then
        ⟨132399767754051, 132399767815476, target11⟩
      else ⟨132399767754036, 132399767754036, target11⟩
    else if x < 36965616771693936904 then
      if x < 36965616750227361800 then
        if x < 36965616738508476424 then
          ⟨2281795463286, 74019741600411, target79⟩
        else ⟨134315260254516, 134315260254516, target57⟩
      else if x < 36965616767365943304 then
        ⟨90654030332331, 1527208315431, target0⟩
      else ⟨91542956509611, 1251005278311, target44⟩
    else if x < 36965616943861597216 then
      if x < 36965616939600707680 then
        ⟨108034181904216, 113525298641541, target18⟩
      else ⟨35267144296551, 74019489942426, target43⟩
    else if x < 36965616956379497504 then
      ⟨35267395954791, 74019490925466, target0⟩
    else ⟨91534904428971, 1251256936296, target45⟩
  else if x < 36965617493600371968 then
    if x < 36965617297835429952 then
      if x < 36965617281855914080 then
        if x < 36965616973524272160 then
          ⟨123463585576536, 114627075192186, target15⟩
        else ⟨35267395954311, 74015212735386, target46⟩
      else if x < 36965617288247251008 then
        ⟨2285821995126, 74019741661851, target79⟩
      else ⟨134315260254531, 134315260315956, target57⟩
    else if x < 36965617321449488480 then
      if x < 36965617314957496384 then
        ⟨90658324251051, 1527208499751, target0⟩
      else ⟨92573748660651, 1251005339751, target44⟩
    else if x < 36965617487209038088 then
      ⟨107965462431576, 113525298272901, target18⟩
    else ⟨35271170828391, 74019490003866, target43⟩
  else if x < 36965618397313500416 then
    if x < 36965617510380470536 then
      if x < 36965617503987565824 then
        ⟨35271674144871, 74019491048346, target0⟩
      else ⟨92565696580011, 1251256997736, target45⟩
    else if x < 36965617521115825408 then
      ⟨123394866103896, 114627074823546, target15⟩
    else ⟨35271674144391, 74015212858266, target46⟩
  else if x < 36965618620626931776 then
    if x < 36965618399444468768 then
      ⟨132399767754036, 132399767754036, target61⟩
    else ⟨132399767754051, 132399767815476, target61⟩
  else if x < 36965618622790930440 then
    ⟨35275700676231, 74015213841306, target44⟩
  else ⟨35275449017991, 74015213779866, target44⟩
def get40 (x : ℕ) : Pass :=
  if x < 37037745244101148752 then
    if x < 36965633771401920544 then
      if x < 36965624985753886976 then
        if x < 36965620793898836032 then
          if x < 36965620582419833088 then
            ⟨132399767815476, 132399767754051, target5⟩
          else ⟨132399767815491, 132399767815491, target5⟩
        else if x < 36965620796029550600 then
          ⟨132399767815476, 132399767754051, target19⟩
        else ⟨132399767815491, 132399767815491, target19⟩
      else if x < 36965625183598034952 then
        if x < 36965624987901116448 then
          ⟨132399767815491, 132399767815491, target68⟩
        else ⟨132399767815476, 132399767754051, target68⟩
      else if x < 36965625185745248320 then
        ⟨148846943689131, 1287034001256, target30⟩
      else ⟨148846944672171, 1287034062696, target30⟩
    else if x < 37037744696492818568 then
      if x < 36965633978423353408 then
        if x < 36965633771418427648 then
          ⟨132399767815491, 132399767815491, target56⟩
        else ⟨132399767815476, 132399767754051, target56⟩
      else if x < 36965633978439876616 then
        ⟨132399767815491, 132399767815491, target11⟩
      else ⟨132399767815476, 132399767754051, target11⟩
    else if x < 37037744764943859792 then
      if x < 37037744713005271048 then
        ⟨97538983240851, 161741366494326, target18⟩
      else ⟨97518850581651, 161741349717126, target15⟩
    else if x < 37037744781722649616 then
      ⟨97538731582611, 161741366494311, target18⟩
    else ⟨97514572391571, 161741349717096, target15⟩
  else if x < 37037746377250636928 then
    if x < 37037746343578698768 then
      if x < 37037745312552190088 then
        if x < 37037745260613339200 then
          ⟨97538983240596, 161741366371446, target18⟩
        else ⟨97518850581396, 161741349594246, target15⟩
      else if x < 37037745329330717824 then
        ⟨97538731582356, 161741366371431, target18⟩
      else ⟨97514572391316, 161741349594216, target15⟩
    else if x < 37037746360091411584 then
      if x < 37037746345709143168 then
        ⟨132399767754036, 132399767754036, target79⟩
      else ⟨132399767754051, 132399767815476, target79⟩
    else if x < 37037746362222380048 then
      ⟨132399767754036, 132399767754036, target43⟩
    else ⟨132399767754051, 132399767815476, target43⟩
  else if x < 37037746428808792128 then
    if x < 37037746412029741064 then
      if x < 37037746379414635536 then
        ⟨163842386959146, 35972039672121, target18⟩
      else ⟨163846680877866, 35972039856441, target18⟩
    else if x < 37037746414160185408 then
      ⟨132399767815476, 132399767754051, target79⟩
    else ⟨132399767815491, 132399767815491, target79⟩
  else if x < 37037746445970081856 then
    if x < 37037746430939760648 then
      ⟨132399767815476, 132399767754051, target43⟩
    else ⟨132399767815491, 132399767815491, target43⟩
  else if x < 37037746448134080520 then
    ⟨163911106431786, 35972039672211, target18⟩
  else ⟨163915400350506, 35972039856531, target18⟩
def get41 (x : ℕ) : Pass :=
  if x < 37182001185103677504 then
    if x < 37037761734179831824 then
      if x < 37037752940483854352 then
        if x < 37037748610985443336 then
          if x < 37037748544665067648 then
            ⟨132399767754036, 132399767754036, target1⟩
          else ⟨132399767754051, 132399767815476, target1⟩
        else if x < 37037748613116141632 then
          ⟨132399767815476, 132399767754051, target1⟩
        else ⟨132399767815491, 132399767815491, target1⟩
      else if x < 37037753008936992776 then
        if x < 37037752942631067776 then
          ⟨148850718562731, 1287034001031, target26⟩
        else ⟨148850719545771, 1287034062471, target26⟩
      else if x < 37037753011084206144 then
        ⟨148846692030891, 1287034001016, target26⟩
      else ⟨148846693013931, 1287034062456, target26⟩
    else if x < 37037761803165646856 then
      if x < 37037761734241755264 then
        if x < 37037761734196338816 then
          ⟨132399767754051, 132399767815476, target29⟩
        else ⟨132399767754036, 132399767754036, target29⟩
      else if x < 37037761734258278416 then
        ⟨132399767815491, 132399767815491, target9⟩
      else ⟨132399767815476, 132399767754051, target9⟩
    else if x < 37037761803229634624 then
      if x < 37037761803182153792 then
        ⟨132399767815491, 132399767815491, target29⟩
      else ⟨132399767815476, 132399767754051, target29⟩
    else if x < 37037761803246157832 then
      ⟨132399767754051, 132399767815476, target9⟩
    else ⟨132399767754036, 132399767754036, target9⟩
  else if x < 37182002271264834688 then
    if x < 37182001390456703232 then
      if x < 37182001253821056128 then
        if x < 37182001201680617536 then
          ⟨132399767754051, 132399767815476, target55⟩
        else ⟨35275697322426, 17747702934426, target49⟩
      else if x < 37182001270129561728 then
        ⟨132399767815491, 132399767815491, target55⟩
      else ⟨36306489473466, 17747702934441, target49⟩
    else if x < 37182001407568447744 then
      if x < 37182001390723073280 then
        ⟨100638097695636, 183728025380436, target12⟩
      else ⟨100638096712596, 183728025380421, target12⟩
    else if x < 37182001407838946560 then
      ⟨202698608883216, 202698608883216, target77⟩
    else ⟨202698608883201, 202698608883201, target77⟩
  else if x < 37182002339715876928 then
    if x < 37182002284049007872 then
      if x < 37182002271797445888 then
        ⟨92565447293046, 57527072626296, target55⟩
      else ⟨35271672756666, 17751980141466, target47⟩
    else if x < 37182002301732717696 then
      ⟨88597243539816, 57794719405866, target22⟩
    else ⟨88596958327416, 57793461113466, target34⟩
  else if x < 37182002352500017408 then
    if x < 37182002340514793728 then
      ⟨92569473824886, 57527072626311, target55⟩
    else ⟨36302464907706, 17751980141481, target47⟩
  else if x < 37182002370452162624 then
    ⟨89696755167336, 57794719405986, target22⟩
  else ⟨89696201519736, 57793461113511, target34⟩
def get42 (x : ℕ) : Pass :=
  if x < 37182018694609568772 then
    if x < 37182006600194326596 then
      if x < 37182002507079553152 then
        if x < 37182002489934778496 then
          if x < 37182002477416878208 then
            ⟨92573752014951, 57526820968551, target54⟩
          else ⟨92574003673191, 57526820968566, target54⟩
        else if x < 37182002490201149504 then
          ⟨132399767754036, 132399767754036, target48⟩
        else ⟨132399767815476, 132399767754051, target48⟩
      else if x < 37182005497519671298 then
        if x < 37182002507350052928 then
          ⟨92574003672696, 57518516246646, target49⟩
        else ⟨92573752014456, 57518516246631, target49⟩
      else if x < 37182005497786008580 then
        ⟨130314727860666, 17771409138516, target24⟩
      else ⟨130314726877626, 17771409138501, target24⟩
    else if x < 37182010995073679490 then
      if x < 37182009895529023490 then
        if x < 37182006600460664962 then
          ⟨132399767754036, 132399767754036, target62⟩
        else ⟨132399767815476, 132399767754051, target62⟩
      else if x < 37182009895797425156 then
        ⟨134315260315956, 134315260254531, target12⟩
      else ⟨134315260254516, 134315260254516, target12⟩
    else if x < 37182010998294511684 then
      if x < 37182010995342082116 then
        ⟨113818027035066, 17771156497491, target63⟩
      else ⟨113818025990586, 17771156497461, target63⟩
    else if x < 37182010998562914434 then
      ⟨132399767815476, 132399767754051, target66⟩
    else ⟨132399767754036, 132399767754036, target66⟩
  else if x < 37470512691829311520 then
    if x < 37470512486476285960 then
      if x < 37182019798382608452 then
        if x < 37182018694611634178 then
          ⟨132376311179706, 17775687328581, target35⟩
        else ⟨132376312162746, 17775687328596, target35⟩
      else if x < 37182019798384672898 then
        ⟨132399767815476, 132399767754051, target27⟩
      else ⟨132399767754036, 132399767754036, target27⟩
    else if x < 37470512555193664528 then
      if x < 37470512503053225992 then
        ⟨132399767754036, 132399767754036, target55⟩
      else ⟨35275445664186, 17747702872986, target49⟩
    else if x < 37470512571502170128 then
      ⟨132399767815476, 132399767754051, target55⟩
    else ⟨36306237815226, 17747702873001, target49⟩
  else if x < 37470514120245773328 then
    if x < 37470512708941056032 then
      if x < 37470512692095681568 then
        ⟨100638097695891, 183728025503316, target12⟩
      else ⟨100638096712851, 183728025503301, target12⟩
    else if x < 37470512709211554848 then
      ⟨202698608821776, 202698608821776, target77⟩
    else ⟨202698608821761, 202698608821761, target77⟩
  else if x < 37470514135160652832 then
    if x < 37470514120778384416 then
      ⟨91534655142006, 57527072564856, target55⟩
    else ⟨35267394566586, 17751980018586, target47⟩
  else if x < 37470514152860877840 then
    ⟨88592949621096, 57794719221546, target22⟩
  else ⟨88592664408696, 57793460929146, target34⟩
def get43 (x : ℕ) : Pass :=
  if x < 37470522846201839634 then
    if x < 37470514358207713296 then
      if x < 37470514326131511304 then
        if x < 37470514203611662368 then
          if x < 37470514189495732256 then
            ⟨91538681673846, 57527072564871, target55⟩
          else ⟨36298186717626, 17751980018601, target47⟩
        else if x < 37470514221580322824 then
          ⟨89692461248616, 57794719221666, target22⟩
        else ⟨89691907601016, 57793460929191, target34⟩
      else if x < 37470514341046423568 then
        if x < 37470514326397816848 then
          ⟨91542959863911, 57526820907111, target54⟩
        else ⟨91543211522151, 57526820907126, target54⟩
      else if x < 37470514341312794632 then
        ⟨132399767754051, 132399767815476, target48⟩
      else ⟨132399767815491, 132399767815491, target48⟩
    else if x < 37470518449175265292 then
      if x < 37470516798892017666 then
        if x < 37470514358478213128 then
          ⟨91543211521656, 57518516185206, target49⟩
        else ⟨91542959863416, 57518516185191, target49⟩
      else if x < 37470516799158354948 then
        ⟨130314476202426, 17771409077076, target24⟩
      else ⟨130314475219386, 17771409077061, target24⟩
    else if x < 37470521196884854786 then
      if x < 37470518449441603602 then
        ⟨132399767754051, 132399767815476, target62⟩
      else ⟨132399767815491, 132399767815491, target62⟩
    else if x < 37470521197153256452 then
      ⟨134315260315971, 134315260315971, target12⟩
    else ⟨134315260254531, 134315260315956, target12⟩
  else if x < 38047536188699574408 then
    if x < 37470529993834693636 then
      if x < 37470522847275450380 then
        if x < 37470522846470242316 then
          ⟨113813748844986, 17771156374611, target63⟩
        else ⟨113813747800506, 17771156374581, target63⟩
      else if x < 37470522847543853074 then
        ⟨132399767815491, 132399767815491, target66⟩
      else ⟨132399767754051, 132399767815476, target66⟩
    else if x < 37470531649494253580 then
      if x < 37470529993836759042 then
        ⟨132376059521466, 17775687267141, target35⟩
      else ⟨132376060504506, 17775687267156, target35⟩
    else if x < 37470531649496317970 then
      ⟨132399767815491, 132399767815491, target27⟩
    else ⟨132399767754051, 132399767815476, target27⟩
  else if x < 38047536738438611024 then
    if x < 38047536257416953936 then
      if x < 38047536205309542664 then
        ⟨134315260254516, 134315260254516, target34⟩
      else ⟨39995693364666, 18022641859416, target34⟩
    else if x < 38047536273758486800 then
      ⟨134315260315956, 134315260254531, target34⟩
    else ⟨39999987283386, 18022641859461, target34⟩
  else if x < 38047536807155990664 then
    if x < 38047536755065094240 then
      ⟨134315260254531, 134315260315956, target34⟩
    else ⟨38896450172346, 18022641675096, target34⟩
  else if x < 38047536823514038432 then
    ⟨134315260315971, 134315260315971, target34⟩
  else ⟨38900744091066, 18022641675141, target34⟩
def get44 (x : ℕ) : Pass :=
  if x < 39201600617645623456 then
    if x < 39201592306875504708 then
      if x < 39201592029841737864 then
        if x < 38047541050854604818 then
          if x < 38047540501381644356 then
            ⟨132399767754036, 132399767754036, target23⟩
          else ⟨132399767815476, 132399767754051, target23⟩
        else if x < 38047541051120943116 then
          ⟨132399767754051, 132399767815476, target23⟩
        else ⟨132399767815491, 132399767815491, target23⟩
      else if x < 39201592031989213264 then
        if x < 39201592030110172240 then
          ⟨132399767815491, 132399767815491, target70⟩
        else ⟨132399767754051, 132399767815476, target70⟩
      else if x < 39201592032257647752 then
        ⟨132399767815476, 132399767754051, target70⟩
      else ⟨132399767754036, 132399767754036, target70⟩
    else if x < 39201592854500612108 then
      if x < 39201592311170467204 then
        if x < 39201592307143939202 then
          ⟨132367764922386, 74056936685586, target29⟩
        else ⟨132367764922626, 74056936685601, target29⟩
      else if x < 39201592311438903618 then
        ⟨134315260254531, 134315260315956, target15⟩
      else ⟨134315260315971, 134315260315971, target15⟩
    else if x < 39201592860943057972 then
      if x < 39201592854769046546 then
        ⟨132371791454226, 74056936747026, target29⟩
      else ⟨132371791454466, 74056936747041, target29⟩
    else if x < 39201592861211494442 then
      ⟨134315260254516, 134315260254516, target15⟩
    else ⟨134315260315956, 134315260254531, target15⟩
  else if x < 39201601652458002444 then
    if x < 39201601100571482180 then
      if x < 39201600686633534560 then
        if x < 39201600617662392592 then
          ⟨148846950396741, 57568282093416, target31⟩
        else ⟨148846950396981, 57568282154856, target31⟩
      else if x < 39201600686650303752 then
        ⟨148851228586821, 57568282093446, target31⟩
      else ⟨148851228587061, 57568282154886, target31⟩
    else if x < 39201601100605031812 then
      if x < 39201601100573578370 then
        ⟨132399767815476, 132399767754051, target26⟩
      else ⟨132399767754036, 132399767754036, target26⟩
    else if x < 39201601100607129922 then
      ⟨132399767815491, 132399767815491, target51⟩
    else ⟨132399767754051, 132399767815476, target51⟩
  else if x < 39201602756264591756 then
    if x < 39201601652508329012 then
      if x < 39201601652460098578 then
        ⟨132399767815491, 132399767815491, target26⟩
      else ⟨132399767754051, 132399767815476, target26⟩
    else if x < 39201601652510427178 then
      ⟨132399767815476, 132399767754051, target51⟩
    else ⟨132399767754036, 132399767754036, target51⟩
  else if x < 39201602756281368692 then
    if x < 39201602756266688850 then
      ⟨132399767815491, 132399767815491, target28⟩
    else ⟨132399767754051, 132399767815476, target28⟩
  else if x < 39201602756283465898 then
    ⟨132399767815476, 132399767754051, target28⟩
  else ⟨132399767754036, 132399767754036, target28⟩
def get45 (x : ℕ) : Pass :=
  if x < 41509684364960596364 then
    if x < 41509682440814348424 then
      if x < 41509682303375331592 then
        if x < 41509682237071732896 then
          if x < 41509682235461126304 then
            ⟨132399767754051, 132399767815476, target78⟩
          else ⟨44188386482106, 18048110336856, target1⟩
        else if x < 41509682237608601872 then
          ⟨132399767754036, 132399767754036, target78⟩
        else ⟨44257105893306, 18048110644056, target1⟩
      else if x < 41509682305522806880 then
        if x < 41509682304180634720 then
          ⟨132399767815491, 132399767815491, target78⟩
        else ⟨44192680400826, 18048110336901, target1⟩
      else if x < 41509682306328110344 then
        ⟨132399767815476, 132399767754051, target78⟩
      else ⟨44261399812026, 18048110644101, target1⟩
    else if x < 41509682717839857732 then
      if x < 41509682442961823824 then
        if x < 41509682441082782800 then
          ⟨114838862476101, 57563752245351, target75⟩
        else ⟨114839114134341, 57563752245366, target75⟩
      else if x < 41509682443230258312 then
        ⟨114838862476341, 57563752306791, target75⟩
      else ⟨114839114134581, 57563752306806, target75⟩
    else if x < 41509683265448450060 then
      if x < 41509682718108292226 then
        ⟨114844298293281, 57563758952706, target9⟩
      else ⟨114844298293536, 57563758952736, target9⟩
    else if x < 41509683265716884498 then
      ⟨114848324825121, 57563759014146, target9⟩
    else ⟨114848324825376, 57563759014176, target9⟩
  else if x < 41509695495636046088 then
    if x < 41509695426648166672 then
      if x < 41509684367108079732 then
        if x < 41509684365229031762 then
          ⟨114852603015201, 57563760980226, target17⟩
        else ⟨114852603015456, 57563760980256, target17⟩
      else if x < 41509684367376515242 then
        ⟨114852854673441, 57563761041666, target17⟩
      else ⟨114852854673696, 57563761041696, target17⟩
    else if x < 41509695426648420512 then
      if x < 41509695426648230048 then
        ⟨167144326261626, 35983562659401, target1⟩
      else ⟨147816158245701, 57568030435176, target39⟩
    else if x < 41509695426648484112 then
      ⟨167140032342906, 35983562475081, target1⟩
    else ⟨147816158245941, 57568030496616, target39⟩
  else if x < 41509695633611868296 then
    if x < 41509695495636299872 then
      if x < 41509695495636141152 then
        ⟨167213045672826, 35983562659476, target1⟩
      else ⟨147820436435781, 57568030435206, target39⟩
    else if x < 41509695495636395272 then
      ⟨167208751754106, 35983562475156, target1⟩
    else ⟨147820436436021, 57568030496646, target39⟩
  else if x < 41509695633612122192 then
    if x < 41509695633611899984 then
      ⟨143580815077701, 57841801062951, target23⟩
    else ⟨143581083512901, 57841801063026, target23⟩
  else if x < 41509695633612153992 then
    ⟨143580831854901, 57841801370151, target23⟩
  else ⟨143581100290101, 57841801370226, target23⟩
def get46 (x : ℕ) : Pass :=
  if x < 46125873980618310028 then
    if x < 46125872331366864964 then
      if x < 46125872056472062088 then
        if x < 46125871919033045256 then
          if x < 46125871850332401824 then
            ⟨43586290418016, 80692257520416, target1⟩
          else ⟨43582263886176, 80692257458976, target1⟩
        else if x < 46125871919049814112 then
          ⟨43586290417761, 80692257520386, target1⟩
        else ⟨43582263885921, 80692257458946, target1⟩
      else if x < 46125872056488831056 then
        if x < 46125872056474158160 then
          ⟨132399767815491, 132399767815491, target40⟩
        else ⟨132399767754051, 132399767815476, target40⟩
      else if x < 46125872056490927240 then
        ⟨132399767815476, 132399767754051, target40⟩
      else ⟨132399767754036, 132399767754036, target40⟩
    else if x < 46125872881106163724 then
      if x < 46125872331400414596 then
        if x < 46125872331368961154 then
          ⟨113813506203681, 74052406837506, target1⟩
        else ⟨113813506203936, 74052406837536, target1⟩
      else if x < 46125872331402512706 then
        ⟨113813757861921, 74052407820546, target2⟩
      else ⟨113813757862176, 74052407820576, target2⟩
    else if x < 46125872881156490292 then
      if x < 46125872881108259858 then
        ⟨113817532735521, 74052406898946, target1⟩
      else ⟨113817532735776, 74052406898976, target1⟩
    else if x < 46125872881158588458 then
      ⟨113818036052001, 74052407943426, target2⟩
    else ⟨113818036052256, 74052407943456, target2⟩
  else if x < 46125876317065105672 then
    if x < 46125876248343564560 then
      if x < 46125873980635086964 then
        if x < 46125873980620407122 then
          ⟨113821810925601, 74052408865026, target3⟩
        else ⟨113821810925856, 74052408865056, target3⟩
      else if x < 46125873980637184170 then
        ⟨113822062583841, 74052408926466, target3⟩
      else ⟨113822062584096, 74052408926496, target3⟩
    else if x < 46125876248343818400 then
      if x < 46125876248343627936 then
        ⟨43587800367201, 80760976993026, target2⟩
      else ⟨132399767815491, 132399767815491, target69⟩
    else if x < 46125876248343882000 then
      ⟨43583522177121, 80760976870146, target2⟩
    else ⟨132399767815476, 132399767754051, target69⟩
  else if x < 46125878378712301964 then
    if x < 46125876317065359456 then
      if x < 46125876317065200736 then
        ⟨43587800367456, 80760976993056, target2⟩
      else ⟨132399767754051, 132399767815476, target69⟩
    else if x < 46125876317065454856 then
      ⟨43583522177376, 80760976870176, target2⟩
    else ⟨132399767754036, 132399767754036, target69⟩
  else if x < 46125878378712563828 then
    if x < 46125878378712334674 then
      ⟨130314485342226, 74052660523026, target21⟩
    else ⟨130314485342466, 74052660523041, target21⟩
  else if x < 46125878378712596650 then
    ⟨130314737000466, 74052660584466, target21⟩
  else ⟨130314737000706, 74052660584481, target21⟩
def find (x : ℕ) : Pass :=
  if x < 6917864383116744716 then
    if x < 1200218663739721092 then
      if x < 378337643341549584 then
        if x < 220960145952736260 then
          if x < 189230899497811970 then
            get0 x
          else get1 x
        else if x < 329889106564218892 then
          get2 x
        else if x < 360474908708831250 then
          get3 x
        else get4 x
      else if x < 631632082204164176 then
        if x < 450395225123719200 then
          get5 x
        else if x < 617275062030958660 then
          get6 x
        else get7 x
      else if x < 662035776654016682 then
        get8 x
      else if x < 734091240387160336 then
        get9 x
      else get10 x
    else if x < 2895815213234788364 then
      if x < 2360027219893469200 then
        if x < 1243028769615382784 then
          get11 x
        else if x < 1443975496951406596 then
          get12 x
        else get13 x
      else if x < 2450278190074183688 then
        get14 x
      else if x < 2598647710223712258 then
        get15 x
      else get16 x
    else if x < 4767060841235237000 then
      if x < 4647944065771913220 then
        get17 x
      else if x < 4684063588606951432 then
        get18 x
      else get19 x
    else if x < 4911176579075283012 then
      get20 x
    else if x < 5206443195349665794 then
      get21 x
    else get22 x
  else if x < 19602482528470433810 then
    if x < 13837592532663670852 then
      if x < 9512200961998716996 then
        if x < 6927662754002108812 then
          get23 x
        else if x < 9313479283057377312 then
          get24 x
        else get25 x
      else if x < 9801029405852829698 then
        get26 x
      else if x < 11529857727811556482 then
        get27 x
      else get28 x
    else if x < 18591176205307217928 then
      if x < 18484039579695845392 then
        get29 x
      else if x < 18519399958915059776 then
        get30 x
      else get31 x
    else if x < 18599901920643063936 then
      get32 x
    else if x < 19024402196734281736 then
      get33 x
    else get34 x
  else if x < 37037748542534369296 then
    if x < 27674672486752340128 then
      if x < 20761739418805487752 then
        get35 x
      else if x < 23067727564609460292 then
        get36 x
      else get37 x
    else if x < 36929561073084408064 then
      get38 x
    else if x < 36965620580289134624 then
      get39 x
    else get40 x
  else if x < 38047540501115306114 then
    if x < 37182002477150572608 then
      get41 x
    else if x < 37470514188696815624 then
      get42 x
    else get43 x
  else if x < 41509682234924257552 then
    get44 x
  else if x < 46125871850315632912 then
    get45 x
  else get46 x
def gate := probe L R reps.contains find
def stage (i : Index) :=
  let t := (List.finRange 12).tail
  t.all fun j => if i < j then walk gate 3 (rest t i j) (0 ||| triple 0 i j) else true

theorem combine (s : ∀ i ∈ (List.finRange 12).tail, stage i = true) : covers gate = true := by
  exact List.all_eq_true.mpr s

end Route

end

section
-- Scan
open Rows Finset Packed Grid Transfer
namespace Row16
def hi : List Index := [5,6,7,8,9,10,11]
def gather (i : Index) : List Index → ℕ
  | [] => 0
  | j::l => single i j ||| gather i l
def value (i : Index) (x : ℕ) := (x &&& gather i hi) >>> i.val
def ordered (x : ℕ) := value 0 x ≤ value 1 x ∧ value 3 x ≤ value 4 x
instance (x : ℕ) : Decidable (ordered x) := by unfold ordered; infer_instance

theorem atEdge (f : Label) {i j : Index} (u : i < j) :
    (num (eqPairs f) &&& single i j) >>> i.val =
      if f i = f j then 2^(j.val*(j.val-1)/2) else 0 := by
  rw [← Grid.unit i j u,Packed.mask]
  by_cases e : f i = f j
  · rw [ite_eq_left e,inter_singleton_of_mem ((pairMeaning f u.ne).mpr e),Grid.unit i j u,
      single,Nat.shiftRight_eq_div_pow,Nat.pow_div (Nat.le_add_left _ _) (by decide),
      Nat.add_sub_cancel]
  · rw [ite_eq_right e,inter_singleton_of_notMem (mt (pairMeaning f u.ne).mp e),
      (Packed.null (T:=∅) (empty_subset _)).mpr rfl,Nat.zero_shiftRight]

theorem action (f : Label) (p : Equiv.Perm Index) (i : Index)
    (h : ∀ j ∈ hi, p j = j ∧ i < j ∧ p i < j) :
    value i (num (eqPairs (ren p (Equiv.refl Sym) f))) =
    value (p i) (num (eqPairs f)) := by
  unfold value
  generalize hi = l at *
  induction l with
  | nil => simp [gather]
  | cons j l ih =>
    obtain ⟨e,a,b⟩ := h j (by simp)
    rw [gather,gather,Nat.and_or_distrib_left,Nat.and_or_distrib_left,
       Nat.shiftRight_or_distrib,Nat.shiftRight_or_distrib,atEdge _ a,atEdge _ b,
       ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    simp only [ren,e]
    rfl
end Row16

open Rows Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid
namespace Ordered16
def guardD (x : ℕ) := !testD Slice.a Slice.b x ||
  (!decide (Row16.ordered x) ||
  Transfer.verify Route.L Route.R Route.reps.contains x (Route.find x))
end Ordered16
open Rows Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid
namespace Fall38
open Bank
def fast (x : ℕ) :=
  if a &&& b &&& x = 0 then
    let i := tally 3 (a &&& x)
    let j := tally 3 (b &&& x)
    if 1 ≤ j ∧ j ≤ 2 then
      if i = 1 then decide (lookup x < 1776) && (column (lookup x) == x)
      else if i = 2 then (!decide (Row16.ordered x) || Transfer.verify Route.L Route.R Route.reps.contains x (Route.find x))
      else true
    else true
  else true

theorem same (x : ℕ) : tally 2 x=1 ↔ tally 3 x=1 := by
  simp only [tally]
  split_ifs <;> decide

theorem result (x : ℕ) (k : fast x = true) : safe x = true ∧ Ordered16.guardD x = true := by
  change _ ∧ (!testD a b x || (!decide (Row16.ordered x) || Transfer.verify Route.L Route.R Route.reps.contains x (Route.find x))) = true
  simp only [safe,eligible,testD,same, Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  unfold fast at k
  dsimp only at k
  constructor
  · by_cases h : tally 3 (a &&& x) = 1 ∧ a &&& b &&& x = 0 ∧
        1 ≤ tally 3 (b &&& x) ∧ tally 3 (b &&& x) ≤ 2
    · exact .inr (by simpa [h.1,h.2.1,h.2.2] using k)
    exact .inl h
  · by_cases h : tally 3 (a &&& x) = 2 ∧ 1 ≤ tally 3 (b &&& x) ∧
        tally 3 (b &&& x) ≤ 2 ∧ a &&& b &&& x = 0
    · exact .inr (by simpa [h.1,h.2.1,h.2.2.1,h.2.2.2] using k)
    exact .inl h

def short (x : ℕ) :=
  bif Nat.beq x 0 then 0 else
  let y := trim x
  bif Nat.beq y 0 then 1 else
  bif Nat.beq (trim y) 0 then 2 else 3
theorem short_eq (x : ℕ) : short x = tally 3 x := by
  simp only [short,tally,Bool.cond_eq_ite,Nat.beq_eq]
  split_ifs <;> rfl

def pulse (x : ℕ) :=
  bif Nat.beq (Nat.land (Nat.land a b) x) 0 then
    let i := short (Nat.land a x)
    let j := short (Nat.land b x)
    bif Nat.ble 1 j && Nat.ble j 2 then
      bif Nat.beq i 1 then Nat.ble (lookup x) 1775 && Nat.beq (column (lookup x)) x
      else bif Nat.beq i 2 then (!decide (Row16.ordered x) || Transfer.verify Route.L Route.R Route.reps.contains x (Route.find x))
      else true
    else true
  else true
theorem pulse_eq (x : ℕ) : pulse x = fast x := by
  have eq (t : ℕ) : Nat.ble t 1775 = decide (t < 1776) := by
    apply Bool.eq_iff_iff.mpr
    rw [Nat.ble_eq,decide_eq_true_eq]
    omega
  simp only [pulse,fast,short_eq,Bool.cond_eq_ite,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,eq]
  rfl

def last (z i j k l m : Index) (x : ℕ) :=
  pulse ((x ||| triple z i j) ||| triple k l m) &&
  pulse ((x ||| triple z i k) ||| triple j l m) &&
  pulse ((x ||| triple z i l) ||| triple j k m) &&
  pulse ((x ||| triple z i m) ||| triple j k l) &&
  pulse ((x ||| triple z j k) ||| triple i l m) &&
  pulse ((x ||| triple z j l) ||| triple i k m) &&
  pulse ((x ||| triple z j m) ||| triple i k l) &&
  pulse ((x ||| triple z k l) ||| triple i j m) &&
  pulse ((x ||| triple z k m) ||| triple i j l) &&
  pulse ((x ||| triple z l m) ||| triple i j k)

set_option maxHeartbeats 1500000
theorem finish (p : ℕ → Bool) (g : ∀ x, fast x = true → p x = true)
    (z i j k l m : Index) (x : ℕ) (d : [i,j,k,l,m].Pairwise (· < ·))
    (h : last z i j k l m x = true) : walk p 2 [z,i,j,k,l,m] x = true := by
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] at d
  obtain ⟨⟨a1,a2,a3,a4⟩,⟨a5,a6,a7⟩,⟨a8,a9⟩,a10,_⟩ := d
  simp only [last,pulse_eq,Bool.and_eq_true] at h
  simp [walk,Grid.rest,a1,a1.ne,a1.ne',not_lt.mpr a1.le,a2,a2.ne,a2.ne',not_lt.mpr a2.le,a3,a3.ne,a3.ne',not_lt.mpr a3.le,a4,a4.ne,a4.ne',not_lt.mpr a4.le,a5,a5.ne,a5.ne',not_lt.mpr a5.le,a6,a6.ne,a6.ne',not_lt.mpr a6.le,a7,a7.ne,a7.ne',not_lt.mpr a7.le,a8,a8.ne,a8.ne',not_lt.mpr a8.le,a9,a9.ne,a9.ne',not_lt.mpr a9.le,a10,a10.ne,a10.ne',not_lt.mpr a10.le]
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩ := h
  repeat' first | apply And.intro | apply g; assumption
theorem shared (p : ℕ → Bool) (g : ∀ x, fast x = true → p x = true)
    (k : ℕ) (L : Free) (x : ℕ) (e : a &&& b &&& x ≠ 0) :
    walk p k L x = true := by
  induction k generalizing L x with
  | zero => exact g _ (by simp [fast,e])
  | succ k ih =>
    cases L with
    | nil => rfl
    | cons z L =>
      rw [walk]
      apply List.all_eq_true.mpr
      intro i _
      apply List.all_eq_true.mpr
      intro j _
      split
      · apply ih
        rw [Nat.and_or_distrib_left]
        exact fun u => e (Nat.or_eq_zero_iff.mp u).1
      · rfl

def tails (l : Free) (x : ℕ) := match l with
 | [z,i,j,k,r,m] => last z i j k r m x
 | _ => false

def visit : ℕ → Free → ℕ → Bool
 | 0,l,x => if a &&& b &&& x = 0 then tails l x else true
 | _+1,[],_ => true
 | n+1,z::L,x => L.all fun i => L.all fun j =>
    if i < j then visit n (Grid.rest L i j) (x ||| triple z i j) else true

theorem sound (p : ℕ → Bool) (g : ∀ x, fast x = true → p x = true)
    (n : ℕ) (L : Free) (x : ℕ) (s : L.Pairwise (· < ·)) (h : visit n L x = true) :
    walk p (n+2) L x=true := by
  induction n generalizing L x with
  | zero =>
    rw [visit] at h
    split at h
    case isFalse e => exact shared p g _ _ _ e
    unfold tails at h
    split at h
    · exact finish p g _ _ _ _ _ _ x (List.pairwise_cons.mp s).2 h
    · contradiction
  | succ n ih =>
    cases L with
    | nil => rfl
    | cons z L =>
      rw [visit] at h
      rw [walk]
      apply List.all_eq_true.mpr
      intro i a
      apply List.all_eq_true.mpr
      intro j b
      have u := List.all_eq_true.mp (List.all_eq_true.mp h i a) j b
      split
      next t => exact ih _ _ ((List.pairwise_cons.mp s).2.filter _) (by simpa [t] using u)
      next => rfl

def stage (i : Index) :=
  let t := (List.finRange 12).tail
  t.all fun j => if i < j then visit 1 (Grid.rest t i j) (0 ||| triple 0 i j) else true

theorem join (s : ∀ i ∈ (List.finRange 12).tail, stage i = true) :
    covers Bank.safe = true ∧ covers Ordered16.guardD = true := by
  have h : visit 2 (List.finRange 12) 0 = true := List.all_eq_true.mpr s
  have d := (List.sortedLT_finRange 12).pairwise
  exact ⟨sound _ (fun x a => (result x a).1) 2 _ _ d h,
         sound _ (fun x a => (result x a).2) 2 _ _ d h⟩
end Fall38

namespace Fall38
set_option maxHeartbeats 4000000
theorem block1 : stage 1 = true := by decide +kernel
theorem block2 : stage 2 = true := by decide +kernel
theorem block3 : stage 3 = true := by decide +kernel
theorem block4 : stage 4 = true := by decide +kernel
theorem block5 : stage 5 = true := by decide +kernel
theorem block6 : stage 6 = true := by decide +kernel
theorem block7 : stage 7 = true := by decide +kernel
theorem block8 : stage 8 = true := by decide +kernel
theorem block9 : stage 9 = true := by decide +kernel
theorem block10 : stage 10 = true := by decide +kernel
theorem block11 : stage 11 = true := by decide +kernel
theorem full : Grid.covers Bank.safe = true ∧ Grid.covers Ordered16.guardD = true := by
  apply Fall38.join
  rw [show (List.finRange 12).tail = [1,2,3,4,5,6,7,8,9,10,11] by decide]
  intro i h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> subst i
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
end Fall38

namespace Ordered16
theorem full : Grid.covers Bank.safe = true ∧ Grid.covers Ordered16.guardD = true := Fall38.full
end Ordered16

namespace Bank
theorem verified : Grid.covers safe = true := Ordered16.full.1

theorem inside {T : Rows.Pattern} (m : T ∈ Rows.tiles 4 Finset.univ)
    (e : eligible (Packed.num T) = true) :
    lookup (Packed.num T) < 1776 ∧ column (lookup (Packed.num T)) = Packed.num T := by
  have g := Grid.covered verified m
  simpa only [safe,e,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using g
end Bank

end
