import Boundless.Problems.Curated.GreedyPlusPlusConvergence
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Finset Boundless.Problems.Curated.GreedyPlusPlusConvergence
namespace Trap
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n

-- Short chords in the dense prefix, doubling chords outside it.
def jump (i : ℕ) := if i < 12 then i+2 else 2*i+2
def edge (i j : ℕ) := j = i+1 ∨ j = jump i
def arcs (R : Finset (V n)) := (R ×ˢ R).filter (fun p => decide (p.2.val = p.1.val+1 ∨ p.2.val = jump p.1.val))
def pair (p : V n × V n) := s(p.1,p.2)
def graph (n : ℕ) := (arcs (univ : Finset (V n))).image pair

lemma memArc (R : Finset (V n)) (p : V n × V n) :
    p ∈ arcs R ↔ p.1 ∈ R ∧ p.2 ∈ R ∧ edge p.1.val p.2.val := by
  simp [arcs,edge,and_assoc]

lemma adj (x y : V n) :
    s(x,y) ∈ graph n ↔ edge x.val y.val ∨ edge y.val x.val := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hm,e⟩ := mem_image.mp h
    have ar := ((memArc _ _).mp hm).2.2
    rcases Sym2.eq_iff.mp (show s(a,b) = s(x,y) from e) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ar
    · exact .inr ar
  · rintro (h|h)
    · exact mem_image.mpr ⟨(x,y),(memArc _ _).mpr ⟨mem_univ _,mem_univ _,h⟩,rfl⟩
    · exact mem_image.mpr ⟨(y,x),(memArc _ _).mpr ⟨mem_univ _,mem_univ _,h⟩,Sym2.eq_swap⟩

lemma simple (e : Sym2 (V n)) (h : e ∈ graph n) : ¬ e.IsDiag := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [Sym2.mk_isDiag_iff]
    rintro rfl
    simp [adj,edge,jump] at h
    split at h <;> omega

lemma inside (R : Finset (V n)) :
    graph n ∩ R.sym2 = (arcs R).image pair := by
  ext z
  constructor
  · intro h
    obtain ⟨hg,hr⟩ := mem_inter.mp h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    exact mem_image.mpr ⟨p,(memArc _ _).mpr ⟨mem_sym2_iff.mp hr _ (by simp [pair]),
      mem_sym2_iff.mp hr _ (by simp [pair]),((memArc _ _).mp hp).2.2⟩,rfl⟩
  · intro h
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨a,b,c⟩ := (memArc _ _).mp hp
    refine mem_inter.mpr ⟨(adj i j).mpr (.inl c),mem_sym2_iff.mpr ?_⟩
    intro x hx
    simp [pair] at hx
    rcases hx with rfl|rfl <;> assumption

def small (R : Finset (V n)) := R.filter fun i => i.val < 12

-- Charge path edges to odd endpoints and long doubling chords to even targets.
lemma sparse (R : Finset (V n)) :
    2*(graph n ∩ R.sym2).card ≤ 3*R.card+2*(small R).card := by
  let P := (arcs R).filter (fun p => p.2.val = p.1.val+1)
  let J := (arcs R).filter (fun p => ¬p.2.val = p.1.val+1)
  let B := J.filter (fun p => p.1.val < 12)
  let L := J.filter (fun p => ¬p.1.val < 12)
  let O := R.filter (fun x => x.val % 2 = 1)
  let E := R.filter (fun x => ¬ x.val % 2 = 1)
  have pc : P.card + J.card = (arcs R).card := card_filter_add_card_filter_not _
  have jc : B.card + L.card = J.card := card_filter_add_card_filter_not _
  have oc : O.card + E.card = R.card := card_filter_add_card_filter_not _
  have ps (p) (hp : p ∈ P) : p.1 ∈ R ∧ p.2 ∈ R ∧ p.2.val = p.1.val+1 := by
    obtain ⟨h,k⟩ := mem_filter.mp hp
    exact ⟨((memArc _ _).mp h).1,((memArc _ _).mp h).2.1,k⟩
  have js (p) (hp : p ∈ J) : p.1 ∈ R ∧ p.2 ∈ R ∧ p.2.val = jump p.1.val := by
    obtain ⟨h,k⟩ := mem_filter.mp hp
    obtain ⟨a,b,c⟩ := (memArc _ _).mp h
    exact ⟨a,b,Or.resolve_left c k⟩
  have pp : P.card ≤ R.card := by
    apply card_le_card_of_injOn Prod.fst (fun p h => (ps p h).1)
    intro p hp q hq e
    exact Prod.ext e (Fin.ext (by rw [(ps p hp).2.2,(ps q hq).2.2,e]))
  have po : P.card ≤ O.card * 2 := by
    rw [← show (univ : Finset (Fin 2)).card = 2 by simp,← card_product]
    apply card_le_card_of_injOn (fun p => if p.1.val % 2 = 1 then (p.1,0) else (p.2,1))
    · intro p hp
      obtain ⟨a,b,c⟩ := ps p hp
      dsimp only
      split
      · exact mem_product.mpr ⟨mem_filter.mpr ⟨a,by assumption⟩,mem_univ _⟩
      · exact mem_product.mpr ⟨mem_filter.mpr ⟨b,by change p.2.val % 2 = 1; omega⟩,mem_univ _⟩
    · intro p hp q hq e
      have h := (ps p hp).2.2
      have k := (ps q hq).2.2
      dsimp only at e
      split_ifs at e <;> simp at e <;> have eq := congrArg Fin.val e <;> apply Prod.ext <;> apply Fin.ext <;> omega
  have bb : B.card ≤ (small R).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(js p a).1,b⟩
    · intro p hp q hq e
      exact Prod.ext e (Fin.ext (by rw [(js p (mem_filter.mp hp).1).2.2,
        (js q (mem_filter.mp hq).1).2.2,e]))
  have ll (p) (hp : p ∈ L) : p.2 ∈ R ∧ p.2.val = 2*p.1.val+2 := by
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact ⟨(js p a).2.1,by rw [(js p a).2.2,jump,ite_eq_right b]⟩
  have lc : L.card ≤ E.card := by
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨a,b⟩ := ll p hp
      exact mem_filter.mpr ⟨a,by omega⟩
    · intro p hp q hq e
      have a := (ll p hp).2
      have b := (ll q hq).2
      rw [e] at a
      exact Prod.ext (Fin.ext (by omega)) e
  rw [inside]
  have h : ((arcs R).image pair).card ≤ (arcs R).card := card_image_le
  omega


def idx (hn : 0 < n) (i : ℕ) : V n := ⟨i%n,Nat.mod_lt _ hn⟩

lemma ix (hn : 0 < n) {i : ℕ} (hi : i < n) : (idx hn i).val = i :=
  Nat.mod_eq_of_lt hi

lemma dense (hn : 12 < n) :
    ∃ S : Finset (V n), S.Nonempty ∧ 7/4 ≤ density (graph n) S := by
  let S := Iio (⟨12,hn⟩ : Fin n)
  have sc : S.card = 12 := Fin.card_Iio _
  have h : 0 < n := by omega
  let x := fun i : ℕ => idx h (i/2)
  let y := fun i : ℕ => idx h (i/2+1+i%2)
  have val (i) (hi : i ∈ range 21) :
      (x i).val = i/2 ∧ (y i).val = i/2+1+i%2 := by
    have := mem_range.mp hi
    exact ⟨ix h (by omega),ix h (by omega)⟩
  have hc : (range 21).card ≤ (graph n ∩ S.sym2).card := by
    rw [inside]
    apply card_le_card_of_injOn (fun i => s(x i,y i))
    · intro i hi
      obtain ⟨a,b⟩ := val i hi
      have := mem_range.mp hi
      refine mem_image.mpr ⟨(x i,y i),(memArc _ _).mpr ?_,rfl⟩
      change x i ∈ S ∧ y i ∈ S ∧ edge (x i).val (y i).val
      simp only [S,mem_Iio,Fin.lt_def,edge,jump,a,b]
      split <;> omega
    · intro i hi j hj e
      obtain ⟨a,b⟩ := val i hi
      obtain ⟨c,d⟩ := val j hj
      rcases Sym2.eq_iff.mp e with ⟨u,v⟩|⟨u,v⟩ <;> rw [u] at a <;> rw [v] at b <;> omega
  rw [card_range] at hc
  refine ⟨S,card_pos.mp (by omega),?_⟩
  rw [density,sc]
  have hh : (21 : ℝ) ≤ ((graph n ∩ S.sym2).card : ℝ) := by exact_mod_cast hc
  norm_num
  linarith

-- Until the first b vertices are gone, preserve an interval ending at 2*b+2.
def State (b : ℕ) (R : Finset (V n)) :=
  (∀ x ∈ R, b ≤ x.val) ∨
    ∃ l : ℕ, l < b ∧ ∀ x : V n, x.val < 2*b+3 → (x ∈ R ↔ l ≤ x.val)

variable {b : ℕ}

lemma upper (hb : 100 ≤ b) (hn : 2*b+3 ≤ n)
    {R : Finset (V n)} (hr : R.Nonempty) (s : State b R) :
    density (graph n) R ≤ 13/8 := by
  have c : 8*(small R).card ≤ R.card := by
    rcases s with a|⟨l,hl,hs⟩
    · have z : small R = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨u,v⟩ := mem_filter.mp hx
        have := a x u
        omega
      simp [z]
    · have sc : (small R).card ≤ (range 12).card := by
        apply card_le_card_of_injOn Fin.val
        · exact fun _ h => mem_range.mpr (mem_filter.mp h).2
        · exact fun _ _ _ _ h => Fin.ext h
      have h : 0 < n := by omega
      have rc : (range 96).card ≤ R.card := by
        apply card_le_card_of_injOn (fun i => idx h (b+i))
        · intro i hi
          have := mem_range.mp hi
          have e := ix h (i := b+i) (by omega)
          exact (hs _ (by rw [e]; omega)).mpr (by rw [e]; omega)
        · intro i hi j hj e
          have u := mem_range.mp hi
          have v := mem_range.mp hj
          have a := congrArg Fin.val e
          dsimp only at a
          rw [ix h (by omega),ix h (by omega)] at a
          omega
      rw [card_range] at sc rc
      omega
  have pos : (0 : ℝ) < R.card := by exact_mod_cast card_pos.mpr hr
  rw [density,div_le_iff₀ pos]
  have hc : 8*(graph n ∩ R.sym2).card ≤ 13*R.card := by
    have := sparse R
    omega
  have hc' : 8*((graph n ∩ R.sym2).card : ℝ) ≤ 13*R.card := by exact_mod_cast hc
  linarith


variable {b l : ℕ} {R : Finset (V n)}

lemma leftDeg (hn : 2*b+3 ≤ n) (hl : l < b)
    (hs : ∀ x : V n, x.val < 2*b+3 → (x ∈ R ↔ l ≤ x.val))
    (x : V n) (hx : x.val = l) : deg (graph n) R x = 2 := by
  have j : l+1 < jump l ∧ jump l < 2*b+3 := by unfold jump; split <;> omega
  let y : V n := ⟨l+1,by omega⟩
  let z : V n := ⟨jump l,by omega⟩
  have hy : y.val = l+1 := rfl
  have hz : z.val = jump l := rfl
  refine card_eq_two.mpr ⟨y,z,by intro e; rw [e] at hy; omega,?_⟩
  ext u
  rw [mem_filter,adj,hx,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hu,ha⟩
    have lo : l ≤ u.val := by
      by_cases ht : u.val < 2*b+3
      · exact (hs u ht).mp hu
      · omega
    have jj : u.val < jump u.val := by unfold jump; split <;> omega
    rcases ha with (a|a)|(a|a)
    · exact Or.inl (Fin.ext a)
    · exact Or.inr (Fin.ext a)
    · omega
    · omega
  · rintro (rfl|rfl)
    · exact ⟨(hs _ (by omega)).mpr (by omega),.inl (.inl hy)⟩
    · exact ⟨(hs _ (by omega)).mpr (by omega),.inl (.inr hz)⟩

lemma two (x y z : V n) (hy : y ∈ R) (hz : z ∈ R)
    (ne : y ≠ z) (a : edge y.val x.val)
    (c : edge x.val z.val ∨ edge z.val x.val) : 2 ≤ deg (graph n) R x :=
  one_lt_card.mpr ⟨y,mem_filter.mpr ⟨hy,(adj _ _).mpr (.inr a)⟩,
    z,mem_filter.mpr ⟨hz,(adj _ _).mpr c⟩,ne⟩

lemma otherDeg (hb : 100 ≤ b) (hn : 2*b+3 ≤ n) (hl : l < b)
    (hs : ∀ x : V n, x.val < 2*b+3 → (x ∈ R ↔ l ≤ x.val))
    (x : V n) (hx : l < x.val) (ht : x.val < 2*b+3) : 2 ≤ deg (graph n) R x := by
  let y : V n := ⟨x.val-1,by omega⟩
  have hy : y.val = x.val-1 := rfl
  have mem := (hs y (by omega)).mpr (by omega)
  by_cases h : x.val+1 < 2*b+3
  · let z : V n := ⟨x.val+1,by omega⟩
    have hz : z.val = x.val+1 := rfl
    exact two x y z mem ((hs z h).mpr (by omega)) (by intro e; rw [e] at hy; omega)
      (.inl (by omega)) (.inl (.inl hz))
  · let z : V n := ⟨b,by omega⟩
    have hz : z.val = b := rfl
    exact two x y z mem ((hs z (by omega)).mpr (by omega)) (by intro e; rw [e] at hy; omega)
      (.inl (by omega)) (.inr (.inr (by rw [jump,hz,ite_eq_right (by omega)]; omega)))

variable {f : V n → ℕ} {L : ℕ}

def Good (b : ℕ) (f : V n → ℕ) (R : Finset (V n)) (x : V n) : Prop :=
  (∀ v ∈ R, f x + deg (graph n) R x ≤ f v + deg (graph n) R v) ∧
  (x.val < b → deg (graph n) R x = 2) ∧ density (graph n) R ≤ 13/8

-- Either take the left endpoint, or a cheaper minimizer beyond the interval.
lemma step (hb : 100 ≤ b) (hn : 2*b+3 ≤ n)
    (hf : ∀ x : V n, x.val < 2*b+3 → f x = L)
    (hr : R.Nonempty) (s : State b R) : ∃ x ∈ R, Good b f R x ∧ State b (R.erase x) := by
  have up := upper hb hn hr s
  obtain ⟨u,hu,hmin⟩ := exists_min_image R (fun x => f x + deg (graph n) R x) hr
  rcases s with doneAll|⟨l,hl,hs⟩
  · exact ⟨u,hu,⟨hmin,fun h => absurd h (not_lt.mpr (doneAll u hu)),up⟩,
      .inl fun x hx => doneAll x (mem_of_mem_erase hx)⟩
  let x : V n := ⟨l,by omega⟩
  have hx : x.val = l := rfl
  have d := leftDeg hn hl hs x hx
  by_cases h : L+2 ≤ f u + deg (graph n) R u
  · refine ⟨x,(hs x (by omega)).mpr le_rfl,⟨?_,fun _ => d,up⟩,?_⟩
    · intro v hv
      rw [hf x (by omega),d]
      exact h.trans (hmin v hv)
    · by_cases e : l+1 < b
      · refine .inr ⟨l+1,e,fun v hv => ?_⟩
        rw [mem_erase,hs v hv,Ne,Fin.ext_iff,hx]
        omega
      · left
        intro v hv
        obtain ⟨ne,m⟩ := mem_erase.mp hv
        rw [Ne,Fin.ext_iff,hx] at ne
        by_contra! hv'
        have := (hs v (by omega)).mp m
        omega
  · have late : 2*b+3 ≤ u.val := by
      by_contra! ht
      have lo := (hs u ht).mp hu
      rw [hf u ht] at h
      rcases lo.eq_or_lt with he|he
      · have := leftDeg hn hl hs u he.symm
        omega
      · have := otherDeg hb hn hl hs u he ht
        omega
    refine ⟨u,hu,⟨hmin,by intro; omega,up⟩,.inr ⟨l,hl,fun v hv => ?_⟩⟩
    rw [mem_erase,hs v hv,Ne,Fin.ext_iff]
    omega


variable {b L : ℕ} {f : V n → ℕ}

lemma peel (hb : 100 ≤ b) (hn : 2*b+3 ≤ n)
    (hf : ∀ x : V n, x.val < 2*b+3 → f x = L)
    (R : Finset (V n)) (s : State b R) :
    ∃ o : List (V n), o.Nodup ∧ o.toFinset = R ∧
      ∀ k (h : k < o.length), Good b f (R \ (o.take k).toFinset) o[k] := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl|hr
    · exact ⟨[],by simp⟩
    obtain ⟨x,hx,hg,st⟩ := step hb hn hf hr s
    obtain ⟨o,no,eo,go⟩ := ih _ (erase_ssubset hx) st
    refine ⟨x::o,List.nodup_cons.mpr ⟨?_,no⟩,?_,?_⟩
    · intro h
      have := List.mem_toFinset.mpr h
      rw [eo] at this
      exact notMem_erase _ _ this
    · rw [List.toFinset_cons,eo,insert_erase hx]
    · rintro (_|k) hk
      · simpa using hg
      · have ke : k < o.length := by simpa using hk
        have eq : R \ insert x (o.take k).toFinset = R.erase x \ (o.take k).toFinset := by
          ext
          simp only [mem_sdiff,mem_insert,mem_erase]
          tauto
        simp only [List.take_succ_cons,List.toFinset_cons,List.getElem_cons_succ,eq]
        exact go k ke

lemma pass (hb : 100 ≤ b) (hn : 2*b+3 ≤ n)
    (hf : ∀ x : V n, x.val < 2*b+3 → f x = L) :
    ∃ o : List (V n), ValidPass (graph n) f o ∧
      (∀ x : V n, x.val < b → newLoads (graph n) f o x = L+2) ∧
      ∀ k < n, density (graph n) (remaining o k) ≤ 13/8 := by
  obtain ⟨o,no,eo,go⟩ := peel hb hn hf univ (.inr ⟨0,by omega,by simp⟩)
  have len : o.length = n := by
    rw [← List.toFinset_card_of_nodup no,eo,card_univ,Fintype.card_fin]
  refine ⟨o,⟨no,len,fun k h => (go k h).1⟩,?_,fun k h => (go k (by omega)).2.2⟩
  intro x hx
  have hm : x ∈ o := List.mem_toFinset.mp (by rw [eo]; exact mem_univ _)
  have g := go (o.idxOf x) (List.idxOf_lt_length_iff.mpr hm)
  rw [List.getElem_idxOf] at g
  rw [newLoads,hf x (by omega),remaining,g.2.1 hx]

def sz : ℕ → ℕ
  | 0 => 100
  | t+1 => 2*sz t+3

lemma big (t : ℕ) : 100 ≤ sz t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [sz]; omega

-- Shrink the uniform-load prefix by one scale per pass.
lemma run (t : ℕ) (hn : sz t ≤ n) (hf : ∀ x : V n, x.val < sz t → f x = L) :
    ∃ os : List (List (V n)), os.length = t ∧ ValidRun (graph n) f os ∧
      ∀ o ∈ os, ∀ k < n, density (graph n) (remaining o k) ≤ 13/8 := by
  induction t generalizing L f with
  | zero => exact ⟨[],by simp [ValidRun]⟩
  | succ t ih =>
    rw [sz] at hn
    obtain ⟨o,vo,ho,do'⟩ := pass (big t) hn hf
    obtain ⟨os,le',vs,ds⟩ := ih (by omega) ho
    refine ⟨o::os,by simp [le'],?_,?_⟩
    · rw [ValidRun]
      exact ⟨vo,vs⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|a
      · exact do'
      · exact ds _ a

end Trap
open Trap

theorem BR.disproof : ¬ (Boundless.Problems.Curated.GreedyPlusPlusConvergence.Goal) := by
  rintro ⟨C,hC,H⟩
  obtain ⟨t,ht⟩ := exists_nat_gt ((13*C)^2)
  have tp : 0 < (t : ℝ) := lt_of_le_of_lt (sq_nonneg _) ht
  have r := Real.sqrt_pos.mpr tp
  have h : 13*C < Real.sqrt t := by
    nlinarith [Real.sq_sqrt tp.le]
  have smallC : C / Real.sqrt t < 1/13 := (div_lt_iff₀ r).mpr (by linarith)
  have ht' : 0 < t := by exact_mod_cast tp
  have n := big t
  obtain ⟨os,lo,vo,up⟩ := run (n := sz t) (L := 0) (f := fun _ => 0) t le_rfl (by simp)
  obtain ⟨o,ho,k,hk,bound⟩ := H (sz t) (by omega) (graph _) simple os (by omega) vo
  obtain ⟨S,hs,ds⟩ := dense (n := sz t) (by omega)
  have a := bound S hs
  rw [lo] at a
  have b := mul_le_mul_of_nonneg_left (up o ho k hk)
    (show 0 ≤ 1+C/Real.sqrt t from add_nonneg zero_le_one (div_nonneg hC.le r.le))
  linarith

theorem BR.solution : ¬ (Boundless.Problems.Curated.GreedyPlusPlusConvergence.Goal) := by
  exact BR.disproof
