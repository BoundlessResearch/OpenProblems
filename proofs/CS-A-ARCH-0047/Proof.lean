import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Boundless.Problems.Curated.CS_A_ARCH_0047
/- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex. OP-AS3633. -/
namespace Traffic
open Finset
abbrev Op := ℕ × ℕ × ℕ
def x (t : Op) := (t.1,t.2.1)
def w (t : Op) := (t.2.1,t.2.2)
def y (t : Op) := (t.1,t.2.2)

theorem projection (s : Finset Op) :
    s.card^2 ≤ (s.image y).card * ((s.image x).card * (s.image w).card) := by
  let Y := s.image y
  let F := fun a => s.filter (fun t => y t = a)
  let P := fun a => F a ×ˢ F a
  have sf : s.card = ∑ a ∈ Y, (F a).card :=
    card_eq_sum_card_fiberwise (f := y) (fun _ h => mem_image_of_mem _ h)
  have cs := sum_mul_sq_le_sq_mul_sq Y (fun _ => (1:ℕ)) (fun a => (F a).card)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at cs
  rw [sf]
  apply cs.trans
  apply Nat.mul_le_mul_left
  have pairs : (Y.biUnion P).card = ∑ a ∈ Y, (F a).card^2 := by
    rw [card_biUnion]
    · simp only [P,card_product,sq]
    · intro a _ b _ ne
      apply disjoint_left.mpr
      intro z ha hb
      exact ne ((mem_filter.mp (mem_product.mp ha).1).2.symm.trans
        (mem_filter.mp (mem_product.mp hb).1).2)
  rw [← pairs,← card_product]
  apply card_le_card_of_injOn (fun z : Op × Op => (x z.1,w z.2))
  · intro z hz
    obtain ⟨a,_,h⟩ := mem_biUnion.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_filter.mp (mem_product.mp h).1).1,
      mem_image_of_mem _ (mem_filter.mp (mem_product.mp h).2).1⟩
  · intro u hu v hv eq
    have same (z : Op × Op) (hz : z ∈ Y.biUnion P) : y z.1 = y z.2 := by
      obtain ⟨a,_,h⟩ := mem_biUnion.mp hz
      exact (mem_filter.mp (mem_product.mp h).1).2.trans
        (mem_filter.mp (mem_product.mp h).2).2.symm
    have a := same u hu
    have b := same v hv
    simp only [x,w,y,Prod.mk.injEq] at a b eq
    exact Prod.ext (Prod.ext eq.1.1 (Prod.ext eq.1.2 (a.2.trans (eq.2.2.trans b.2.symm))))
      (Prod.ext (a.1.symm.trans (eq.1.1.trans b.1)) (Prod.ext eq.2.1 eq.2.2))

def phase (A W H : ℕ) (s : Finset Op) :=
  A*(s.image x).card ≤ 3*H ∧ W*(s.image w).card ≤ 3*H ∧ A*(s.image y).card ≤ 3*H

theorem localBound {A W H : ℕ} {s : Finset Op} (h : phase A W H s) :
    A^2*W*s.card^2 ≤ (3*H)^3 := by
  apply le_trans (Nat.mul_le_mul_left _ (projection s))
  calc
    _ = (A*(s.image y).card)*((A*(s.image x).card)*(W*(s.image w).card)) := by ring
    _ ≤ (3*H)*((3*H)*(3*H)) := Nat.mul_le_mul h.2.2 (Nat.mul_le_mul h.1 h.2.1)
    _ = _ := by ring

theorem globalBound {A W H M Q : ℕ} {jobs : Finset Op}
    (parts : Finset ℕ) (ops : ℕ → Finset Op)
    (cover : jobs ⊆ parts.biUnion ops)
    (sizes : ∀ i ∈ parts, phase A W H (ops i))
    (budget : parts.card*H ≤ 2*Q) (cap : H ≤ M) :
    A^2*W*jobs.card^2 ≤ 108*M*Q^2 := by
  have num := (card_le_card cover).trans card_biUnion_le
  have cs := sum_mul_sq_le_sq_mul_sq parts (fun _ => (1:ℕ)) (fun i => (ops i).card)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at cs
  apply le_trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left num 2).trans cs))
  rw [mul_left_comm,Finset.mul_sum]
  have u := sum_le_card_nsmul parts (fun i => A^2*W*(ops i).card^2) ((3*H)^3)
    (fun i hi => localBound (sizes i hi))
  simp only [nsmul_eq_mul,Nat.cast_id] at u
  apply le_trans (Nat.mul_le_mul_left _ u)
  calc
    _ = 27*H*(parts.card*H)^2 := by ring
    _ ≤ 27*M*(2*Q)^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ cap) (Nat.pow_le_pow_left budget 2)
    _ = _ := by ring

theorem pairBound {A W H : ℕ} {s : Finset Op} (h : phase A W H s) :
    A^2*s.card ≤ 9*H^2 := by
  have inj : s.card ≤ ((s.image x) ×ˢ (s.image y)).card := by
    apply card_le_card_of_injOn (fun t => (x t,y t))
    · intro t ht
      exact mem_product.mpr ⟨mem_image_of_mem _ ht,mem_image_of_mem _ ht⟩
    · intro a _ b _ e
      simp only [x,y,Prod.mk.injEq] at e
      exact Prod.ext e.1.1 (Prod.ext e.1.2 e.2.2)
  rw [card_product] at inj
  apply le_trans (Nat.mul_le_mul_left _ inj)
  calc
    _ = A*(s.image x).card*(A*(s.image y).card) := by ring
    _ ≤ 3*H*(3*H) := Nat.mul_le_mul h.1 h.2.2
    _ = _ := by ring

theorem activationBound {A W H M Q : ℕ} {jobs : Finset Op}
    (parts : Finset ℕ) (ops : ℕ → Finset Op)
    (cover : jobs ⊆ parts.biUnion ops)
    (sizes : ∀ i ∈ parts, phase A W H (ops i))
    (budget : parts.card*H ≤ 2*Q) (cap : H ≤ M) :
    A^2*jobs.card ≤ 18*M*Q := by
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le))
  rw [mul_sum]
  have u := sum_le_card_nsmul parts (fun i => A^2*(ops i).card) (9*H^2)
    (fun i hi => pairBound (sizes i hi))
  simp only [nsmul_eq_mul,Nat.cast_id] at u
  apply u.trans
  calc
    _ = 9*H*(parts.card*H) := by ring
    _ ≤ 9*M*(2*Q) := Nat.mul_le_mul (Nat.mul_le_mul_left _ cap) budget
    _ = _ := by ring
end Traffic
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset

theorem everResident (get : Frame → Finset Pair) (l : List Frame) (prev : Frame) :
    (l.toFinset.biUnion get \ get prev).card ≤
    (((prev :: l).zip l).map (fun e => (get e.2 \ get e.1).card)).sum := by
  induction l generalizing prev with
  | nil => simp
  | cons a l ih =>
    simp only [List.toFinset_cons,biUnion_insert,List.zip_cons_cons,List.map_cons,List.sum_cons]
    have sub : (get a ∪ l.toFinset.biUnion get) \ get prev ⊆
        (get a \ get prev) ∪ (l.toFinset.biUnion get \ get a) := by
      intro u hu
      simp only [mem_union,mem_sdiff] at hu ⊢
      tauto
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (ih a) _))

theorem coldRuns (get : Frame → Finset Pair) (h : get empty = ∅) (l : List Frame) :
    (l.toFinset.biUnion get).card ≤ runs get l := by
  simpa only [h,sdiff_empty,runs,edges] using everResident get l empty

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

def lanes (m : Mask s) (g : ℕ) :=
  (range s.N).biUnion (fun n => m.atGroup (g,n))
def coords (m : Mask s) :=
  (range s.groups).biUnion (fun g => (lanes m g).image (fun a => g*span s+a))

theorem laneLt {g a : ℕ} (hg : g ∈ range s.groups) (ha : a ∈ lanes mask g) :
    a < span s := by
  obtain ⟨n,hn,h⟩ := mem_biUnion.mp ha
  exact mem_range.mp ((mask.valid g n (mem_range.mp hg) (mem_range.mp hn)).1 h)

theorem coordLt {g a : ℕ} (ha : a < span s) :
    g*span s + a < (g+1)*span s := by rw [add_mul,one_mul];omega

theorem coordSub (m : Mask s) : coords m ⊆ range (K s) := by
  intro i h
  obtain ⟨g,hg,p⟩ := mem_biUnion.mp h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp p
  exact mem_range.mpr ((coordLt (laneLt hg ha)).trans_le
    (Nat.mul_le_mul_right _ (mem_range.mp hg)))

theorem coordCard (m : Mask s) : (coords m).card = used m := by
  unfold coords used
  rw [card_biUnion]
  · apply sum_congr rfl
    intro i _
    exact card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  · intro i hi j hj ne
    apply disjoint_left.mpr
    intro k a b
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    obtain ⟨y,hy,eq⟩ := mem_image.mp b
    rcases lt_or_gt_of_ne ne with l|l
    · have := (coordLt (g:=i) (laneLt hi hx)).trans_le (Nat.mul_le_mul_right _ l)
      omega
    · have := (coordLt (g:=j) (laneLt hj hy)).trans_le (Nat.mul_le_mul_right _ l)
      omega

theorem getEdge {f : Frame} (hf : f ∈ l) (prev : Frame) :
    ∃ u, (u,f) ∈ (prev :: l).zip l := by
  induction l generalizing prev with
  | nil => contradiction
  | cons a l ih =>
    rw [List.zip_cons_cons]
    rcases List.mem_cons.mp hf with rfl|h
    · exact ⟨prev,List.mem_cons_self⟩
    obtain ⟨u,b⟩ := ih h a
    exact ⟨u,List.mem_cons_of_mem _ b⟩

theorem packedBefore {p : Pair} {prev : Frame}
    (ok : ∀ e ∈ (prev :: l).zip l, ready mask e.1 e.2)
    (hd : p ∈ l.toFinset.biUnion Frame.d) (no : p ∉ prev.d) :
    p ∈ l.toFinset.biUnion Frame.p := by
  induction l generalizing prev with
  | nil => simp at hd
  | cons a l ih =>
    simp only [List.toFinset_cons,biUnion_insert,mem_union] at hd ⊢
    rw [List.zip_cons_cons] at ok
    by_cases h : p ∈ a.d
    · exact Or.inl ((ok _ List.mem_cons_self).2.2.2.2.2.1 (mem_sdiff.mpr ⟨h,no⟩))
    exact Or.inr (ih (fun e he => ok e (List.mem_cons_of_mem _ he)) (hd.resolve_left h) h)

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

theorem operands (h : schedule mask l) {i g n : ℕ}
    (hi : i ∈ range s.B) (hg : g ∈ range s.groups) (hn : n ∈ range s.N) :
    (g,n) ∈ l.toFinset.biUnion Frame.d ∧ (i,n) ∈ l.toFinset.biUnion Frame.y ∧
    ∀ a ∈ mask.atGroup (g,n), (i,g*span s+a) ∈ l.toFinset.biUnion Frame.x := by
  have t : (i,g,n) ∈ l.toFinset.biUnion Frame.work := by
    rw [h.2.1];exact mem_product.mpr ⟨hi,mem_product.mpr ⟨hg,hn⟩⟩
  obtain ⟨f,hf,b⟩ := mem_biUnion.mp t
  obtain ⟨prev,he⟩ := getEdge (List.mem_toFinset.mp hf) empty
  obtain ⟨d,y,x⟩ := (h.1 _ he).2.2.2.2.2.2 _ b
  exact ⟨mem_biUnion.mpr ⟨f,hf,d⟩,mem_biUnion.mpr ⟨f,hf,y⟩,
    fun a ha => mem_biUnion.mpr ⟨f,hf,x a ha⟩⟩

theorem coldLower (h : schedule mask l) :
    necessary mask ≤ bits s l ∧ values s ≤ decodes s l := by
  have wd : range s.groups ×ˢ range s.N ⊆ l.toFinset.biUnion Frame.d := by
    rintro ⟨g,n⟩ he
    obtain ⟨a,b⟩ := mem_product.mp he
    exact (operands h (mem_range.mpr s.pos.1) a b).1
  have wp : range s.groups ×ˢ range s.N ⊆ l.toFinset.biUnion Frame.p :=
    fun _ hx => packedBefore (prev:=empty) h.1 (wd hx) (by simp [empty])
  have wy : range s.B ×ˢ range s.N ⊆ l.toFinset.biUnion Frame.y := by
    rintro ⟨i,n⟩ he
    obtain ⟨a,b⟩ := mem_product.mp he
    exact (operands h a (mem_range.mpr s.pos.2.1) b).2.1
  have wx : range s.B ×ˢ coords mask ⊆ l.toFinset.biUnion Frame.x := by
    rintro ⟨i,j⟩ he
    obtain ⟨a,b⟩ := mem_product.mp he
    obtain ⟨g,hg,c⟩ := mem_biUnion.mp b
    obtain ⟨z,hz,eq⟩ := mem_image.mp c
    obtain ⟨n,hn,t⟩ := mem_biUnion.mp hz
    change g * span s + z = j at eq
    exact eq ▸ (operands h a hg hn).2.2 z t
  have x := (card_le_card wx).trans (coldRuns Frame.x rfl l)
  have y := (card_le_card wy).trans (coldRuns Frame.y rfl l)
  have p := (card_le_card wp).trans (coldRuns Frame.p rfl l)
  have d := (card_le_card wd).trans (coldRuns Frame.d rfl l)
  simp only [card_product,card_range,coordCard] at x y p d
  constructor
  · rw [necessary,bits,mul_assoc s.A,mul_assoc (packed s),mul_add s.B]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add x (by omega)))
      (Nat.mul_le_mul_left _ p)
  · rw [values,decodes,mul_comm]
    exact Nat.mul_le_mul_left _ d

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

def whole (m : Mask s) : Frame :=
  ⟨range s.B ×ˢ coords m, range s.groups ×ˢ range s.N,range s.groups ×ˢ range s.N,
    range s.B ×ˢ range s.N,jobs s⟩

theorem wholeOk (m : Mask s) (h : resident s) : schedule m [whole m] := by
  have left : (whole m).x ⊆ range s.B ×ˢ range (K s) := by
    intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨a,coordSub m b⟩
  have fits : footprint s (whole m) ≤ s.M := by
    have l := card_le_card (coordSub m)
    rw [card_range] at l
    simp only [footprint,whole,card_product,card_range]
    apply le_trans _ h
    unfold cold
    calc
      _ ≤ s.A*(s.B*K s+s.B*s.N)+packed s*(s.groups*s.N)+expanded s*(s.groups*s.N) := by
        gcongr
      _ = _ := by ring
  refine ⟨?_,by simp [whole],by simp [whole]⟩
  intro e he
  simp [edges] at he
  subst e
  refine ⟨fits,left,Subset.rfl,Subset.rfl,Subset.rfl,sdiff_subset,?_⟩
  rintro ⟨i,g,n⟩ hj
  obtain ⟨hi,t⟩ := mem_product.mp hj
  obtain ⟨hg,hn⟩ := mem_product.mp t
  refine ⟨t,mem_product.mpr ⟨hi,hn⟩,?_⟩
  intro a ha
  exact mem_product.mpr ⟨hi,mem_biUnion.mpr ⟨g,hg,mem_image.mpr
    ⟨a,mem_biUnion.mpr ⟨n,hn,ha⟩,rfl⟩⟩⟩

theorem wholeCost (m : Mask s) :
    bits s [whole m] = necessary m ∧ decodes s [whole m] = values s := by
  simp only [bits,decodes,runs,edges,empty,whole,List.zip_cons_cons,List.zip_nil_right,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,sdiff_empty,
    card_product,card_range,coordCard,necessary,values]
  rw [show 2*(s.B*s.N) - s.B*s.N = s.B*s.N by omega]
  constructor <;> ring

theorem best (r : Rates) (h : schedule mask l) :
    score s r [whole mask] ≤ score s r l := by
  obtain ⟨x,y⟩ := coldLower h
  obtain ⟨a,b⟩ := wholeCost mask
  have hb := a.le.trans x
  have hd := b.le.trans y
  obtain ⟨u,v,_,z⟩ := r.pos
  unfold score port
  gcongr

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

theorem residentRule (m : Mask s) (r : Rates) (h : resident s) :
    memory m r ↔
      max (((necessary m : ℝ) + s.A*(5*(macs s : ℝ)+4*values s))/r.R)
        (max (macs s / r.F) (values s / r.D)) ≤ necessary m / r.H := by
  have alt : memory m r ↔ score s r [whole m] = bits s [whole m] / r.H := by
    constructor
    · rintro ⟨t,ht,eq,p⟩
      have a := p _ (wholeOk m h)
      have e := le_antisymm a.1 (best r ht)
      rw [← e,eq,le_antisymm (a.2 e) ((wholeCost m).1.le.trans (coldLower ht).1)]
    · exact fun e => ⟨_,wholeOk m h,e,fun _ ht =>
        ⟨best r ht,fun _ => (wholeCost m).1.le.trans (coldLower ht).1⟩⟩
  rw [alt,score,max_eq_left_iff,port,(wholeCost m).1,(wholeCost m).2]
  push_cast
  rfl

def dense (d : ℕ) (h : 0 < d) : Layer :=
  ⟨3,d,d,16,4,65536,false,by omega⟩

def denseMask (d : ℕ) (h : 0 < d) : Mask (dense d h) :=
  ⟨fun _ => {0},by intros;simp [span,live,dense]⟩

theorem denseUsed (d : ℕ) (h : 0 < d) : used (denseMask d h) = d := by
  have e : (range d).biUnion (fun _ => ({0} : Finset ℕ)) = {0} := by
    ext i
    simp only [mem_biUnion,mem_singleton]
    exact ⟨fun ⟨_,_,b⟩ => b,fun a => ⟨0,mem_range.mpr h,a⟩⟩
  simp [used,denseMask,dense,e]

noncomputable def testRates : Rates := ⟨1,10000,1/4,1,by norm_num⟩

theorem boundaryAnswer : Boundary := by
  refine ⟨?_,fun _ m r h => residentRule m r h⟩
  rintro ⟨f,p⟩
  have u (d : ℕ) (hd : 0 < d) (hr : resident (dense d hd)) :
      (3 : WithTop ℕ) ≤ f 4 16 65536 (testRates.F/testRates.H) ↔
      max (((((16*3*(d+d)+4*d*d : ℕ) : ℝ)) +
        16*(5*(3*((d:ℝ)*d))+4*((d:ℝ)*d)))/10000)
        (max ((3*((d:ℝ)*d))/(1/4)) ((d:ℝ)*d)) ≤ ((16*3*(d+d)+4*d*d : ℕ) : ℝ) := by
    have q := (p _ (denseMask d hd) testRates (by norm_num [room,max_def,packed,expanded,live,dense])).symm.trans
      (residentRule _ _ hr)
    unfold necessary at q
    rw [denseUsed] at q
    norm_num [dense,testRates,macs,values,packed,live] at q ⊢
    exact q
  have a := u 8 (by decide) (by unfold resident;decide)
  have b := u 16 (by decide) (by unfold resident;decide)
  have e := a.symm.trans b
  norm_num [max_def] at e

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

def inputs (m : Mask s) (t : Job) :=
  (m.atGroup (t.2.1,t.2.2)).image (fun a => (t.1,t.2.1*span s+a))
theorem inputSize (m : Mask s) {t : Job} (ht : t ∈ jobs s) :
    (inputs m t).card = live s := by
  obtain ⟨g,n⟩ := mem_product.mp (mem_product.mp ht).2
  unfold inputs
  rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel (Prod.mk.inj h).2)]
  exact (m.valid _ _ (mem_range.mp g) (mem_range.mp n)).2

theorem oneDecode {p : Pair} {prev : Frame}
    (ok : ∀ e ∈ (prev :: l).zip l, ready mask e.1 e.2)
    (hd : p ∈ l.toFinset.biUnion Frame.d) (no : p ∉ prev.d) :
    packed s + expanded s ≤ s.M := by
  induction l generalizing prev with
  | nil => simp at hd
  | cons a l ih =>
    simp only [List.toFinset_cons,biUnion_insert,mem_union] at hd
    rw [List.zip_cons_cons] at ok
    by_cases h : p ∈ a.d
    · have q : ready mask prev a := ok _ List.mem_cons_self
      have b := q.2.2.2.2.2.1 (mem_sdiff.mpr ⟨h,no⟩)
      have pd : 1 ≤ a.d.card := card_pos.mpr ⟨_,h⟩
      have pp : 1 ≤ a.p.card := card_pos.mpr ⟨_,b⟩
      apply le_trans _ q.1
      unfold footprint
      have z := Nat.mul_le_mul_left (expanded s) pd
      have y := Nat.mul_le_mul_left (packed s) pp
      simp only [mul_one] at z y
      omega
    exact ih (fun e he => ok e (List.mem_cons_of_mem _ he)) (hd.resolve_left h) h

theorem roomNeeded (h : schedule mask l) : room s := by
  have hj : (0,0,0) ∈ jobs s := mem_product.mpr ⟨mem_range.mpr s.pos.1,
    mem_product.mpr ⟨mem_range.mpr s.pos.2.1,mem_range.mpr s.pos.2.2.1⟩⟩
  have ht := hj
  rw [← h.2.1] at ht
  obtain ⟨a,ha,t⟩ := mem_biUnion.mp ht
  obtain ⟨prev,he⟩ := getEdge (List.mem_toFinset.mp ha) empty
  have q : ready mask prev a := h.1 _ he
  obtain ⟨d,y,x⟩ := q.2.2.2.2.2.2 _ t
  have sub : inputs mask (0,0,0) ⊆ a.x := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact x _ hv
  have wx := card_le_card sub
  rw [inputSize mask hj] at wx
  have wy : 1 ≤ a.y.card := card_pos.mpr ⟨_,y⟩
  have wd : 1 ≤ a.d.card := card_pos.mpr ⟨_,d⟩
  refine max_le (oneDecode (prev:=empty) h.1 (mem_biUnion.mpr ⟨a,ha,d⟩) (by simp [empty])) ?_
  apply le_trans _ q.1
  unfold footprint
  have z := Nat.mul_le_mul_left (expanded s) wd
  rw [mul_one] at z
  have := Nat.mul_le_mul_left s.A (Nat.add_le_add wx wy)
  omega

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

def loadOne (t : Job) : Frame :=
  ⟨∅,{(t.2.1,t.2.2)},{(t.2.1,t.2.2)},∅,∅⟩
def computeOne (m : Mask s) (t : Job) : Frame :=
  ⟨inputs m t,∅,{(t.2.1,t.2.2)},{(t.1,t.2.2)},{t}⟩
def direct (m : Mask s) (v : List Job) :=
  v.flatMap (fun t => [loadOne t,computeOne m t])

theorem directTrace (m : Mask s) (h : room s) (v : List Job)
    (hv : ∀ t ∈ v, t ∈ jobs s) (prev : Frame) :
    (∀ e ∈ (prev :: direct m v).zip (direct m v), ready m e.1 e.2) ∧
    (direct m v).toFinset.biUnion Frame.work = v.toFinset ∧
    ((direct m v).map (fun f => f.work.card)).sum = v.length := by
  induction v generalizing prev with
  | nil => simp [direct]
  | cons t v ih =>
    obtain ⟨p,q,r⟩ := ih (fun u hu => hv u (List.mem_cons_of_mem _ hu)) (computeOne m t)
    have ht := hv t List.mem_cons_self
    obtain ⟨i,gn⟩ := mem_product.mp ht
    obtain ⟨g,n⟩ := mem_product.mp gn
    have a : ready m prev (loadOne t) := by
      refine ⟨?_,empty_subset _,empty_subset _,singleton_subset_iff.mpr gn,
        singleton_subset_iff.mpr gn,sdiff_subset,by simp [loadOne]⟩
      simpa [loadOne,footprint] using (max_le_iff.mp h).1
    have b : ready m (loadOne t) (computeOne m t) := by
      refine ⟨?_,?_,singleton_subset_iff.mpr (mem_product.mpr ⟨i,n⟩),
        empty_subset _,singleton_subset_iff.mpr gn,by simp [loadOne,computeOne],?_⟩
      · simpa [footprint,computeOne,inputSize m ht,add_comm] using (max_le_iff.mp h).2
      · intro u hu
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
        exact mem_product.mpr ⟨i,coordSub m (mem_biUnion.mpr
          ⟨_,g,mem_image.mpr ⟨z,mem_biUnion.mpr ⟨_,n,hz⟩,rfl⟩⟩)⟩
      · intro j hj
        have eq : j = t := mem_singleton.mp hj
        subst j
        exact ⟨mem_singleton_self _,mem_singleton_self _,fun _ hu => mem_image_of_mem _ hu⟩
    rw [show direct m (t::v) = loadOne t :: computeOne m t :: direct m v by simp [direct]]
    refine ⟨?_,?_,?_⟩
    · simp only [List.zip_cons_cons,List.forall_mem_cons]
      exact ⟨a,b,p⟩
    · simp only [List.toFinset_cons,biUnion_insert,q]
      simp [loadOne,computeOne]
    · simp only [List.map_cons,List.sum_cons,r,List.length_cons]
      simp [loadOne,computeOne,Nat.add_comm]

theorem roomAnswer (s : Layer) (m : Mask s) : room s ↔ ∃ l, schedule m l := by
  constructor
  · intro h
    obtain ⟨a,b,c⟩ := directTrace m h (jobs s).toList (by simp) empty
    exact ⟨_,a,by simpa using b,by simpa using c⟩
  · rintro ⟨l,hl⟩
    exact roomNeeded hl

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

structure Box where
  X : Finset Pair
  W : Finset Pair
  Y : Finset Pair

def Box.size (b : Box) (s : Layer) (p : ℕ) :=
  s.A*(b.X.card+b.Y.card) + p*b.W.card

def Box.join (b c : Box) : Box := ⟨b.X ∪ c.X,b.W ∪ c.W,b.Y ∪ c.Y⟩

def Box.holds (b : Box) (f : Frame) (p w : ℕ) :=
  f.x ⊆ b.X ∧ f.y ⊆ b.Y ∧ f.d ⊆ b.W ∧ (p = w → f.p ⊆ b.W)

def box (s : Layer) (p : ℕ) (f : Frame) : Box :=
  ⟨f.x,if p = s.w then f.p ∪ f.d else f.d,f.y⟩

def fee (s : Layer) (p : ℕ) (u v : Frame) :=
  s.A*((v.x \ u.x).card + (v.y \ u.y).card) +
    if p = s.w then p*(v.p \ u.p).card else p*(v.d \ u.d).card

theorem boxHolds (s : Layer) (p : ℕ) (f : Frame) : (box s p f).holds f p s.w := by
  simp only [box,Box.holds]
  split <;> simp_all

theorem boxFits {p : ℕ} {u v : Frame} (hp : p ≤ s.A) (h : ready mask u v) :
    (box s p v).size s p ≤ s.M := by
  have d : p ≤ expanded s := by unfold expanded live;split <;> omega
  apply le_trans _ h.1
  simp only [Box.size,box,footprint]
  split
  · next e =>
    have a : p ≤ packed s := by unfold packed live;split <;> omega
    rw [add_assoc]
    apply Nat.add_le_add_left
    exact (Nat.mul_le_mul_left p (card_union_le _ _)).trans (by
      rw [mul_add];exact Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_right _ d))
  · have := Nat.mul_le_mul_right v.d.card d
    omega

theorem boxStep {p : ℕ} {u v : Frame} {b : Box} (hb : b.holds u p s.w)
    (h : ready mask u v) :
    (b.join (box s p v)).size s p ≤ b.size s p + fee s p u v := by
  have inc (a c t : Finset Pair) (sub : c ⊆ a) :
      (a ∪ t).card ≤ a.card + (t \ c).card := by
    apply le_trans _ (card_union_le a (t \ c))
    apply card_le_card
    intro i hi
    simp only [mem_union,mem_sdiff] at hi ⊢
    by_cases k : i ∈ c
    · exact Or.inl (sub k)
    · tauto
  have q := Nat.mul_le_mul_left s.A (Nat.add_le_add (inc _ _ v.x hb.1) (inc _ _ v.y hb.2.1))
  simp only [Box.size,Box.join,box,fee]
  split
  · next e =>
    have sub : b.W ∪ (v.p ∪ v.d) ⊆ b.W ∪ v.p := by
      intro i hi
      by_cases k : i ∈ u.d
      · exact mem_union_left _ (hb.2.2.1 k)
      have t : i ∈ v.d → i ∈ v.p := fun z => h.2.2.2.2.2.1 (mem_sdiff.mpr ⟨z,k⟩)
      simp only [mem_union] at hi ⊢
      tauto
    have z := Nat.mul_le_mul_left p ((card_le_card sub).trans (inc _ _ v.p (hb.2.2.2 e)))
    simp only [mul_add] at z q ⊢
    omega
  · have z := Nat.mul_le_mul_left p (inc _ _ v.d hb.2.2.1)
    simp only [mul_add] at z q ⊢
    omega

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

def serves (s : Layer) (b : Box) (t : Job) :=
  (t.2.1,t.2.2) ∈ b.W ∧ (t.1,t.2.2) ∈ b.Y ∧
    ∃ a < span s, (t.1,t.2.1*span s+a) ∈ b.X

theorem servesFrame {u v : Frame} (p : ℕ) (h : ready mask u v)
    (sub : v.work ⊆ jobs s) : ∀ t ∈ v.work, serves s (box s p v) t := by
  intro t ht
  obtain ⟨w,y,x⟩ := h.2.2.2.2.2.2 t ht
  obtain ⟨g,n⟩ := mem_product.mp (mem_product.mp (sub ht)).2
  obtain ⟨st,c⟩ := mask.valid _ _ (mem_range.mp g) (mem_range.mp n)
  have l : 0 < live s := by unfold live;split <;> decide
  obtain ⟨a,ha⟩ := card_pos.mp (c.symm ▸ l : 0 < (mask.atGroup (t.2.1,t.2.2)).card)
  exact ⟨(boxHolds s p v).2.2.1 w,y,a,mem_range.mp (st ha),x a ha⟩

def volume (s : Layer) (p : ℕ) (prev : Frame) (v : List Frame) :=
  (((prev :: v).zip v).map (fun e => fee s p e.1 e.2)).sum

theorem divideTrace {p : ℕ} (hp : p ≤ s.A) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (small : ∀ (B : Box) (S : Finset Job), B.size s p ≤ 3*s.M →
      (∀ t ∈ S, serves s B t) → a*S.card ≤ b*B.size s p)
    (prev : Frame) (L : List Frame) (B : Box) (S : Finset Job)
    (held : B.holds prev p s.w) (cap : B.size s p ≤ 2*s.M)
    (covered : ∀ t ∈ S, serves s B t)
    (ok : ∀ e ∈ (prev :: L).zip L, ready mask e.1 e.2)
    (valid : ∀ v ∈ L, v.work ⊆ jobs s) :
    a*(S ∪ L.toFinset.biUnion Frame.work).card ≤
      2*b*((B.size s p : ℝ) + volume s p prev L) := by
  induction L generalizing prev B S with
  | nil =>
    simp only [List.toFinset_nil,biUnion_empty,union_empty,volume,List.zip_nil_right,
      List.map_nil,List.sum_nil,Nat.cast_zero,add_zero]
    have r := small B S (by omega) covered
    linarith [mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) (B.size s p))]
  | cons v L ih =>
    rw [List.zip_cons_cons] at ok
    have h : ready mask prev v := ok _ List.mem_cons_self
    let D := box s p v
    have cost := boxStep held h
    have fit : D.size s p ≤ s.M := boxFits hp h
    have union : (B.join D).size s p ≤ 3*s.M := by
      have u : (B.join D).size s p ≤ B.size s p + D.size s p := by
        unfold Box.size Box.join
        simp only
        have l := Nat.mul_le_mul_left s.A (Nat.add_le_add (card_union_le B.X D.X) (card_union_le B.Y D.Y))
        have k := Nat.mul_le_mul_left p (card_union_le B.W D.W)
        simp only [mul_add] at l k ⊢
        omega
      omega
    have stage : ∀ t ∈ S ∪ v.work, serves s (B.join D) t := by
      intro t ht
      rcases mem_union.mp ht with e|e
      · obtain ⟨w,y,i,lt,x⟩ := covered t e
        exact ⟨mem_union_left _ w,mem_union_left _ y,i,lt,mem_union_left _ x⟩
      · obtain ⟨w,y,i,lt,x⟩ := servesFrame p h (valid v List.mem_cons_self) t e
        exact ⟨mem_union_right _ w,mem_union_right _ y,i,lt,mem_union_right _ x⟩
    have cont := fun B' S' h₁ h₂ h₃ => ih v B' S' h₁ h₂ h₃
      (fun e he => ok e (List.mem_cons_of_mem _ he)) (fun _ hv => valid _ (List.mem_cons_of_mem _ hv))
    have eq : volume s p prev (v::L) = fee s p prev v + volume s p v L := rfl
    rw [List.toFinset_cons,biUnion_insert,← union_assoc,eq,Nat.cast_add]
    have pay : ((B.join D).size s p : ℝ) ≤ B.size s p + (fee s p prev v : ℝ) := by exact_mod_cast cost
    by_cases c : (B.join D).size s p ≤ 2*s.M
    · have hh := boxHolds s p v
      have u : (B.join D).holds v p s.w :=
        ⟨subset_union_right.trans' hh.1,subset_union_right.trans' hh.2.1,
         subset_union_right.trans' hh.2.2.1,fun e => subset_union_right.trans' (hh.2.2.2 e)⟩
      apply (cont _ _ u c stage).trans
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have t := cont D ∅ (boxHolds s p v) (by omega) (by simp)
      rw [empty_union] at t
      have q : 2*(D.size s p : ℝ) ≤ (B.join D).size s p := by exact_mod_cast (show 2*D.size s p ≤ (B.join D).size s p by omega)
      have k := small _ _ union stage
      have z := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_union_le (S ∪ v.work)
        (L.toFinset.biUnion Frame.work)) : (_ : ℝ) ≤ _) ha
      rw [Nat.cast_add] at z
      linarith [mul_le_mul_of_nonneg_left q hb,mul_le_mul_of_nonneg_left pay hb]

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

theorem phaseBox (B : Box) (S : Finset Job) (p : ℕ)
    (h : ∀ t ∈ S, serves s B t) :
    s.A*(S.image Traffic.x).card ≤ B.size s p ∧
    s.A*(S.image Traffic.y).card ≤ B.size s p ∧
    p*(S.image Traffic.w).card ≤ B.size s p := by
  have x : S.image Traffic.x ⊆ B.X.image (fun a => (a.1,a.2/span s)) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨a,ha,xa⟩ := (h t ht).2.2
    refine mem_image.mpr ⟨_,xa,?_⟩
    simp only [Traffic.x,mul_comm t.2.1, Nat.mul_add_div (show 0 < span s by omega),
      Nat.div_eq_of_lt ha,add_zero]
  have y : S.image Traffic.y ⊆ B.Y := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    exact (h t ht).2.1
  have w : S.image Traffic.w ⊆ B.W := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    exact (h t ht).1
  have a := Nat.mul_le_mul_left s.A ((card_le_card x).trans card_image_le)
  have b := Nat.mul_le_mul_left s.A (card_le_card y)
  have c := Nat.mul_le_mul_left p (card_le_card w)
  rw [Box.size,mul_add]
  omega

theorem phaseWork (B : Box) (S : Finset Job) (p : ℕ)
    (h : ∀ t ∈ S, serves s B t) :
    s.A^2*p*S.card^2 ≤ (B.size s p)^3 ∧ s.A^2*S.card ≤ (B.size s p)^2 := by
  obtain ⟨x,y,w⟩ := phaseBox B S p h
  constructor
  · apply (Nat.mul_le_mul_left _ (Traffic.projection S)).trans
    calc
      _ = (s.A*(S.image Traffic.y).card)*((s.A*(S.image Traffic.x).card)*(p*(S.image Traffic.w).card)) := by ring
      _ ≤ _ := by rw [show (B.size s p)^3 = B.size s p*(B.size s p*B.size s p) by ring]
                  exact Nat.mul_le_mul y (Nat.mul_le_mul x w)
  · have inj : S.card ≤ ((S.image Traffic.x) ×ˢ (S.image Traffic.y)).card := by
      apply card_le_card_of_injOn (fun t => (Traffic.x t,Traffic.y t))
      · intro t ht
        exact mem_product.mpr ⟨mem_image_of_mem _ ht,mem_image_of_mem _ ht⟩
      · intro a _ b _ e
        simp only [Traffic.x,Traffic.y,Prod.mk.injEq] at e
        exact Prod.ext e.1.1 (Prod.ext e.1.2 e.2.2)
    rw [card_product] at inj
    apply (Nat.mul_le_mul_left _ inj).trans
    rw [sq,sq,mul_mul_mul_comm]
    exact Nat.mul_le_mul x y

theorem localPrice {p : ℕ} (B : Box) (S : Finset Job) (lim : B.size s p ≤ 3*s.M)
    (h : ∀ t ∈ S, serves s B t) :
    (s.A : ℝ)*max (s.A/(s.M : ℝ)) (Real.sqrt (p/(s.M : ℝ)))*S.card ≤ 3*B.size s p := by
  have hm : (0:ℝ) < s.M := by exact_mod_cast s.pos.2.2.2.2.2
  have l : (B.size s p : ℝ) ≤ 3*s.M := by exact_mod_cast lim
  have a : (s.A : ℝ)^2*p*S.card^2 ≤ (B.size s p : ℝ)^3 := by exact_mod_cast (phaseWork B S p h).1
  have b : (s.A : ℝ)^2*S.card ≤ (B.size s p : ℝ)^2 := by exact_mod_cast (phaseWork B S p h).2
  rw [mul_max_of_nonneg _ _ (by positivity),max_mul_of_nonneg _ _ (by positivity)]
  apply max_le
  · apply (mul_le_mul_iff_left₀ hm).mp
    rw [mul_right_comm, mul_assoc _ _ (s.M : ℝ), div_mul_cancel₀ _ hm.ne']
    linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) (B.size s p))]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    apply (mul_le_mul_iff_left₀ hm).mp
    rw [mul_right_comm, mul_assoc _ _ (s.M : ℝ), div_mul_cancel₀ _ hm.ne']
    linarith [mul_le_mul_of_nonneg_left l (sq_nonneg (B.size s p : ℝ)),
      mul_nonneg (sq_nonneg (B.size s p : ℝ)) hm.le]

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

theorem yEnough (h : schedule mask l) : s.B*s.N ≤ runs Frame.y l := by
  have wy : range s.B ×ˢ range s.N ⊆ l.toFinset.biUnion Frame.y := by
    rintro ⟨i,n⟩ e
    obtain ⟨a,b⟩ := mem_product.mp e
    exact (operands h a (mem_range.mpr s.pos.2.1) b).2.1
  simpa only [card_product,card_range] using (card_le_card wy).trans (coldRuns Frame.y rfl l)

theorem volumeBound (h : schedule mask l) (p : ℕ) :
    volume s p empty l ≤ bits s l + (if p = s.w then 0 else p*decodes s l) := by
  have a : s.A*(runs Frame.x l + runs Frame.y l) ≤
       s.A*(runs Frame.x l+(2*runs Frame.y l - s.B*s.N)) :=
    Nat.mul_le_mul_left _ (by have := yEnough h;omega)
  have b : s.w ≤ packed s := by unfold packed live;split <;> omega
  have d : runs Frame.d l ≤ decodes s l := by
    unfold decodes live;split <;> omega
  have v : volume s p empty l = s.A*(runs Frame.x l + runs Frame.y l) +
      (if p = s.w then p*runs Frame.p l else p*runs Frame.d l) := by
    unfold volume runs edges
    generalize (empty :: l).zip l = es
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold fee
      split <;> ring
  rw [v,bits]
  split
  · next e =>
    rw [e,add_zero]
    exact Nat.add_le_add a (Nat.mul_le_mul_right _ b)
  · exact Nat.add_le_add (a.trans (Nat.le_add_right _ _)) (Nat.mul_le_mul_left _ d)

theorem usedEnough (m : Mask s) : K s ≤ 2*used m := by
  have u : s.groups*live s ≤ used m := by
    unfold used
    have h := sum_le_sum (s:=range s.groups) (f:=fun _ => live s)
      (g:=fun i => (lanes m i).card) (by
        intro i hi
        rw [← (m.valid i 0 (mem_range.mp hi) s.pos.2.2.1).2]
        exact card_le_card (fun _ hx => mem_biUnion.mpr ⟨0,mem_range.mpr s.pos.2.2.1,hx⟩))
    simpa only [sum_const,card_range,smul_eq_mul,lanes] using h
  unfold K span
  unfold live at u
  split <;> simp_all <;> omega

theorem coldTwice (h : schedule mask l) : cold s ≤ 2*bits s l := by
  apply le_trans _ (Nat.mul_le_mul_left 2 (coldLower h).1)
  unfold cold necessary
  have := Nat.mul_le_mul_left (s.A*s.B) (usedEnough mask)
  linarith [Nat.zero_le (s.A*s.B*s.N),Nat.zero_le (packed s*s.groups*s.N)]

theorem natLaw (h : schedule mask l) {p : ℕ} (hp : p ≤ s.A) :
    law s p ≤ 14*(bits s l : ℝ) + 12*(if p = s.w then 0 else (p:ℝ)*decodes s l) := by
  let a := (s.A : ℝ)*max (s.A/(s.M : ℝ)) (Real.sqrt (p/(s.M : ℝ)))
  have b := divideTrace (mask:=mask) hp (a:=a) (b:=3) (by unfold a;positivity) (by norm_num)
    (localPrice (p:=p)) empty l (box s p empty) ∅ (boxHolds s p empty)
    (by simp [box,Box.size,empty]) (by simp) h.1 (by
      intro v hv j hj
      rw [← h.2.1]
      exact mem_biUnion.mpr ⟨v,List.mem_toFinset.mpr hv,hj⟩)
  rw [empty_union,h.2.1] at b
  have z : (box s p empty).size s p = 0 := by simp [box,Box.size,empty]
  rw [z,Nat.cast_zero,zero_add] at b
  have q : macs s ≤ 2*(jobs s).card := by
    simp only [macs,values,jobs,card_product,card_range,live]
    split <;> linarith [Nat.zero_le (s.B*s.groups*s.N)]
  have d := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr q : (macs s : ℝ) ≤ _) (show 0 ≤ a by unfold a;positivity)
  have c : (cold s : ℝ) ≤ 2*bits s l := by exact_mod_cast coldTwice h
  have v : (volume s p empty l : ℝ) ≤ bits s l +
      (if p = s.w then 0 else (p:ℝ)*decodes s l) := by exact_mod_cast volumeBound h p
  push_cast at d
  unfold law
  unfold a at d b
  linarith

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

theorem bitsLower (h : schedule mask l) : law s s.w ≤ 14*(bits s l : ℝ) := by
  simpa using natLaw h s.pos.2.2.2.2.1.le

theorem lawMono {u v : ℝ} (h : u ≤ v) : law s u ≤ law s v := by
  unfold law
  gcongr

theorem timeLower (r : Rates) (h : schedule mask l) :
    predicted s r ≤ 38*score s r l := by
  obtain ⟨hH,hR,hF,hD⟩ := r.pos
  have a : (bits s l : ℝ)/r.H ≤ score s r l := le_max_left _ _
  have b : (port s l : ℝ)/r.R ≤ score s r l := (le_max_left _ _).trans (le_max_right _ _)
  have c : (macs s : ℝ)/r.F ≤ score s r l :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have d : (decodes s l : ℝ)/r.D ≤ score s r l :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have st : 0 ≤ score s r l := (by positivity : (0:ℝ) ≤ (bits s l : ℝ)/r.H).trans a
  have up : score s r l ≤ 38*score s r l := by linarith
  refine max_le ?_ (max_le (le_trans ?_ (b.trans up)) (max_le (c.trans up)
    (le_trans ?_ (d.trans up))))
  · let e := min (s.A : ℝ) (r.H/r.D)
    let p := max s.w ⌈e⌉₊
    have hp : p ≤ s.A := max_le s.pos.2.2.2.2.1.le (Nat.ceil_le.mpr (min_le_left _ _))
    have q : max (s.w : ℝ) e ≤ (p : ℝ) := by
      unfold p
      rw [Nat.cast_max]
      exact max_le_max le_rfl (Nat.le_ceil _)
    have v := (lawMono q).trans (natLaw h hp)
    have emax : (if p = s.w then (0:ℝ) else (p:ℝ)*decodes s l) ≤
        2*(score s r l*r.H) := by
      split
      · positivity
      · next ne =>
        have g : s.w < ⌈e⌉₊ := lt_of_not_ge (fun z => ne (max_eq_left z))
        have one : (1:ℝ) ≤ s.w := by exact_mod_cast s.pos.2.2.2.1
        have el : (s.w:ℝ) < e := by
          by_contra! z
          exact g.not_ge (Nat.ceil_le.mpr z)
        have pp : (p:ℝ) ≤ 2*(r.H/r.D) := by
          unfold p
          rw [max_eq_right g.le]
          linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ e),show e ≤ r.H/r.D from min_le_right _ _]
        apply le_trans (mul_le_mul_of_nonneg_right pp (Nat.cast_nonneg _))
        have y := mul_le_mul_of_nonneg_left d hH.le
        rw [← mul_div_assoc,mul_comm r.H, mul_div_assoc, mul_comm r.H] at y
        rw [mul_assoc,mul_comm (r.H/r.D)]
        linarith
    apply (div_le_iff₀ hH).mpr
    linarith [(div_le_iff₀ hH).mp a]
  · apply div_le_div_of_nonneg_right _ hR.le
    norm_cast
    unfold port
    exact le_trans (Nat.mul_le_mul_left _ (by omega : macs s ≤ 5*macs s + 4*decodes s l))
      (Nat.le_add_left _ _)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (coldLower h).2) hD.le

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

def chain (m : Mask s) (prev : Frame) (v : List Frame) :=
  ∀ e ∈ (prev::v).zip v, ready m e.1 e.2

def visits (get : Frame → Finset Pair) (u : Frame) (v : List Frame) :=
  (((u::v).zip v).map (fun e => (get e.2 \ get e.1).card)).sum

theorem appendChain {m : Mask s} {u : Frame} {x y : List Frame} (a : chain m u x)
    (b : ∀ f, chain m f y) : chain m u (x ++ y) := by
  induction x generalizing u with
  | nil => exact b u
  | cons f x ih =>
    unfold chain at a ⊢
    simp only [List.cons_append,List.zip_cons_cons,List.forall_mem_cons] at a ⊢
    exact ⟨a.1,ih a.2⟩

theorem appendVisits (get : Frame → Finset Pair) (u : Frame) (x y : List Frame)
    (z : get empty = ∅) :
    visits get u (x ++ y) ≤ visits get u x + runs get y := by
  induction x generalizing u with
  | nil =>
    cases y with
    | nil => exact le_rfl
    | cons f y =>
      change (get f \ get u).card + visits get f y ≤ 0 + ((get f \ get empty).card + visits get f y)
      rw [z,sdiff_empty,zero_add]
      exact Nat.add_le_add_right (card_le_card sdiff_subset) _
  | cons f x ih =>
    change (get f \ get u).card + visits get f (x ++ y) ≤
      (get f \ get u).card + visits get f x + runs get y
    rw [add_assoc]
    exact Nat.add_le_add_left (ih f) _

theorem fixedVisits (get : Frame → Finset Pair) (v : List Frame) (a : Finset Pair)
    (h : ∀ f ∈ v, get f = a) (u : Frame) : visits get u v ≤ (a \ get u).card := by
  induction v generalizing u with
  | nil => exact Nat.zero_le _
  | cons f v ih =>
    have t := ih (fun _ b => h _ (List.mem_cons_of_mem _ b)) f
    change (get f \ get u).card + visits get f v ≤ _
    rw [h f List.mem_cons_self] at t ⊢
    simpa using t

def Plan (m : Mask s) (P : Frame → Prop) (J : Finset Job) (k x y w : ℕ) :=
  ∃ v : List Frame, (∀ u, chain m u v) ∧ (∀ f ∈ v, P f) ∧
    v.toFinset.biUnion Frame.work = J ∧ (v.map (fun f => f.work.card)).sum = k ∧
    runs Frame.x v ≤ x ∧ runs Frame.y v ≤ y ∧ runs Frame.p v ≤ w ∧ runs Frame.d v ≤ w

theorem combine {P : Frame → Prop} {J L : Finset Job} {k x y w a b c d : ℕ}
    (p : Plan mask P J k x y w) (q : Plan mask P L a b c d) :
    Plan mask P (J ∪ L) (k+a) (x+b) (y+c) (w+d) := by
  obtain ⟨v,hv,pv,jv,kv,xv,yv,wv,dv⟩ := p
  obtain ⟨t,ht,pt,jt,kt,xt,yt,wt,dt⟩ := q
  refine ⟨v++t,fun u => appendChain (hv u) ht,?_,?_,?_,
    (appendVisits Frame.x empty v t rfl).trans (Nat.add_le_add xv xt),
    (appendVisits Frame.y empty v t rfl).trans (Nat.add_le_add yv yt),
    (appendVisits Frame.p empty v t rfl).trans (Nat.add_le_add wv wt),
    (appendVisits Frame.d empty v t rfl).trans (Nat.add_le_add dv dt)⟩
  · intro f e
    exact (List.mem_append.mp e).elim (pv f) (pt f)
  · simp [List.toFinset_append,union_biUnion,jv,jt]
  · simp [kv,kt]

theorem gather {α : Type} (I : Finset α) (P : Frame → Prop) (J : α → Finset Job)
    (k x y w : α → ℕ) (p : ∀ i ∈ I, Plan mask P (J i) (k i) (x i) (y i) (w i)) :
    Plan mask P (I.biUnion J) (∑ i ∈ I, k i) (∑ i ∈ I, x i)
      (∑ i ∈ I, y i) (∑ i ∈ I, w i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty,sum_empty]
    exact ⟨[],by simp [chain],by simp,by simp,rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
  | @insert a I ha ih =>
    simp only [biUnion_insert,sum_insert ha]
    exact combine (p _ (mem_insert_self _ _)) (ih (fun _ h => p _ (mem_insert_of_mem h)))

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

abbrev Axis := Finset ℕ
def block (I G C : Axis) := I ×ˢ G ×ˢ C
def strips (s : Layer) (G : Axis) :=
  G.biUnion (fun g => (range (span s)).image (fun a => g*span s+a))

theorem stripBound (s : Layer) (G : Axis) : (strips s G).card ≤ G.card*span s := by
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul G
    (fun g => ((range (span s)).image (fun a => g*span s+a)).card)
    (span s) (fun _ _ => card_image_le.trans (card_range _).le)

def slab (s : Layer) (I G C D : Axis) : Frame :=
  ⟨I ×ˢ strips s G, G ×ˢ C,G ×ˢ C,I ×ˢ D,block I G C⟩

theorem slabOk (m : Mask s) {I G C D : Axis} (i : I ⊆ range s.B)
    (g : G ⊆ range s.groups) (c : C ⊆ D) (d : D ⊆ range s.N)
    (size : s.A*(I.card*(G.card*span s)+I.card*D.card) +
      (packed s+expanded s)*(G.card*C.card) ≤ s.M) (u : Frame) :
    ready m u (slab s I G C D) := by
  have sub : G ×ˢ C ⊆ range s.groups ×ˢ range s.N := product_subset_product g (c.trans d)
  refine ⟨?_,product_subset_product i ?_,product_subset_product i d,sub,sub,sdiff_subset,?_⟩
  · simp only [footprint,slab,card_product]
    rw [add_mul,← add_assoc] at size
    have := stripBound s G
    exact le_trans (by gcongr) size
  · intro j hj
    obtain ⟨a,ha,e⟩ := mem_biUnion.mp hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp e
    exact mem_range.mpr ((coordLt (mem_range.mp hz)).trans_le
      (Nat.mul_le_mul_right _ (mem_range.mp (g ha))))
  · intro t ht
    obtain ⟨hi,hgn⟩ := mem_product.mp ht
    obtain ⟨hg,hn⟩ := mem_product.mp hgn
    refine ⟨hgn,mem_product.mpr ⟨hi,c hn⟩,?_⟩
    intro a ha
    have h := (m.valid _ _ (mem_range.mp (g hg)) (mem_range.mp (d (c hn)))).1 ha
    exact mem_product.mpr ⟨hi,mem_biUnion.mpr ⟨_,hg,mem_image.mpr ⟨a,h,rfl⟩⟩⟩

theorem singlePlan {P : Frame → Prop} {f : Frame} (a : ∀ u, ready mask u f) (b : P f) :
    Plan mask P f.work f.work.card f.x.card f.y.card (max f.p.card f.d.card) := by
  refine ⟨[f],?_,by simpa,by simp,by simp,?_⟩
  · simp [chain,a]
  · simp [runs,edges,empty]

theorem singleAxis (I G C : Axis) :
    C.biUnion (fun n => block I G {n}) = block I G C := by
  ext ⟨i,g,n⟩
  simp only [block,mem_biUnion,mem_product,mem_singleton];grind

theorem singleGroup (I G C : Axis) :
    G.biUnion (fun g => block I {g} C) = block I G C := by
  ext ⟨i,g,n⟩
  simp only [block,mem_biUnion,mem_product,mem_singleton];grind

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

def anyFrame (_ : Frame) : Prop := 0 = (0 : ℕ)

theorem outGroup (m : Mask s) {I C : Axis} (i : I ⊆ range s.B) (c : C ⊆ range s.N)
    (sz : s.A*(I.card*span s+I.card*C.card)+(packed s+expanded s) ≤ s.M)
    (g : ℕ) (hg : g ∈ range s.groups) :
    Plan m (fun f => f.y = I ×ˢ C) (block I {g} C) (C.card*I.card)
      (I.card*span s) (C.card*(I.card*C.card)) C.card := by
  let P := fun f : Frame => f.y = I ×ˢ C ∧ f.x = I ×ˢ strips s {g}
  have row (n : ℕ) (hn : n ∈ C) :
      Plan m P (block I {g} {n}) I.card (I.card*(strips s {g}).card)
        (I.card*C.card) 1 := by
    have a := slabOk m i (singleton_subset_iff.mpr hg) (singleton_subset_iff.mpr hn) c
      (by simpa using sz)
    simpa only [slab,block,card_product,card_singleton,mul_one,max_self] using
      (singlePlan (P:=P) a ⟨rfl,rfl⟩)
  have z := gather C P (fun n => block I {g} {n}) (fun _ => I.card)
    (fun _ => I.card*(strips s {g}).card) (fun _ => I.card*C.card) (fun _ => 1) row
  rw [singleAxis] at z
  simp only [sum_const,smul_eq_mul,mul_one] at z
  obtain ⟨v,h,p,j,k,_,y,w,d⟩ := z
  refine ⟨v,h,fun _ e => (p _ e).1,j,k,?_,y,w,d⟩
  have a := fixedVisits Frame.x v (I ×ˢ strips s {g}) (fun _ e => (p _ e).2) empty
  have l := stripBound s {g}
  simp only [empty,sdiff_empty,card_product,card_singleton,one_mul] at a l
  exact a.trans (Nat.mul_le_mul_left _ l)

theorem outTile (m : Mask s) {I C : Axis} (i : I ⊆ range s.B) (c : C ⊆ range s.N)
    (sz : s.A*(I.card*span s+I.card*C.card)+(packed s+expanded s) ≤ s.M) :
    Plan m anyFrame (block I (range s.groups) C) (I.card*s.groups*C.card)
      (I.card*K s) (I.card*C.card) (s.groups*C.card) := by
  have z := gather (range s.groups) (fun f => f.y = I ×ˢ C)
    (fun g => block I {g} C) (fun _ => C.card*I.card) (fun _ => I.card*span s)
    (fun _ => C.card*(I.card*C.card)) (fun _ => C.card) (outGroup m i c sz)
  rw [singleGroup] at z
  simp only [sum_const,smul_eq_mul,card_range] at z
  obtain ⟨v,h,p,j,k,x,_,w,d⟩ := z
  refine ⟨v,h,fun _ _ => rfl,j,k.trans (by ring),?_,?_,w,d⟩
  · unfold K;exact x.trans_eq (by ring)
  · have a := fixedVisits Frame.y v (I ×ˢ C) p empty
    simp only [empty,sdiff_empty,card_product] at a
    exact a

theorem weightTile (m : Mask s) {G C : Axis} (g : G ⊆ range s.groups) (c : C ⊆ range s.N)
    (sz : s.A*(G.card*span s+C.card)+(packed s+expanded s)*(G.card*C.card) ≤ s.M) :
    Plan m anyFrame (block (range s.B) G C) (s.B*(G.card*C.card))
      (s.B*(G.card*span s)) (s.B*C.card) (G.card*C.card) := by
  let P := fun f : Frame => f.p = G ×ˢ C ∧ f.d = G ×ˢ C
  have row (i : ℕ) (hi : i ∈ range s.B) :
      Plan m P (block {i} G C) (G.card*C.card) (strips s G).card C.card (G.card*C.card) := by
    have a := slabOk m (singleton_subset_iff.mpr hi) g Subset.rfl c (by simpa using sz)
    simpa only [slab,block,card_product,card_singleton,one_mul,max_self] using
      (singlePlan (P:=P) a ⟨rfl,rfl⟩)
  have z := gather (range s.B) P (fun i => block {i} G C) (fun _ => G.card*C.card)
    (fun _ => (strips s G).card) (fun _ => C.card) (fun _ => G.card*C.card) row
  have eq : (range s.B).biUnion (fun i => block {i} G C) = block (range s.B) G C := by
    ext t; simp only [block,mem_biUnion,mem_product,mem_singleton];grind
  rw [eq] at z
  simp only [sum_const,smul_eq_mul,card_range] at z
  obtain ⟨v,h,p,j,k,x,y,_,_⟩ := z
  refine ⟨v,h,fun _ _ => rfl,j,k,x.trans (Nat.mul_le_mul_left _ (stripBound s G)),y,?_,?_⟩
  · have a := fixedVisits Frame.p v (G ×ˢ C) (fun _ e => (p _ e).1) empty
    simp only [empty,sdiff_empty,card_product] at a
    exact a
  · have a := fixedVisits Frame.d v (G ×ˢ C) (fun _ e => (p _ e).2) empty
    simp only [empty,sdiff_empty,card_product] at a
    exact a

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

def bins (n k : ℕ) := range (n/k+1)
def part (n k i : ℕ) := (range n).filter (fun j => j/k = i)

theorem partSub (n k i : ℕ) : part n k i ⊆ range n := filter_subset _ _
theorem partSize (n k i : ℕ) (h : 0 < k) : (part n k i).card ≤ k := by
  apply le_trans _ (card_range k).le
  apply card_le_card_of_injOn (fun j => j%k)
  · intro j _
    exact mem_range.mpr (Nat.mod_lt _ h)
  · intro a ha b hb e
    have u := Nat.mod_add_div a k
    have v := Nat.mod_add_div b k
    rw [(mem_filter.mp ha).2] at u
    rw [(mem_filter.mp hb).2] at v
    exact u.symm.trans ((congrArg (fun z => z+k*i) e).trans v)

theorem partIndex {j n : ℕ} (a : j ∈ range n) (k : ℕ) : j/k ∈ bins n k :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp a).le))

theorem partSum (n k : ℕ) : ∑ i ∈ bins n k, (part n k i).card = n := by
  exact (card_eq_sum_card_fiberwise (f:=fun j => j/k) (s:=range n) (t:=bins n k)
    (fun _ hj => partIndex hj k)).symm.trans (card_range _)

theorem collectC (I G : Axis) (n k : ℕ) :
    (bins n k).biUnion (fun j => block I G (part n k j)) = block I G (range n) := by
  ext t
  simp only [block,mem_biUnion,mem_product,part,mem_filter]
  exact ⟨fun ⟨_,_,a,b,c,_⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨_,partIndex c k,a,b,c,rfl⟩⟩

theorem collectI (G C : Axis) (n k : ℕ) :
    (bins n k).biUnion (fun j => block (part n k j) G C) = block (range n) G C := by
  ext t
  simp only [block,mem_biUnion,mem_product,part,mem_filter]
  exact ⟨fun ⟨_,_,⟨a,_⟩,b,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨_,partIndex a k,⟨a,rfl⟩,b,c⟩⟩

theorem collectG (I C : Axis) (n k : ℕ) :
    (bins n k).biUnion (fun j => block I (part n k j) C) = block I (range n) C := by
  ext t
  simp only [block,mem_biUnion,mem_product,part,mem_filter]
  exact ⟨fun ⟨_,_,a,⟨b,_⟩,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨_,partIndex b k,a,⟨b,rfl⟩,c⟩⟩

def Budget (m : Mask s) (x y w : ℕ) :=
  ∃ v, schedule m v ∧ runs Frame.x v ≤ x ∧ runs Frame.y v ≤ y ∧
    runs Frame.p v ≤ w ∧ runs Frame.d v ≤ w

theorem finishPlan {x y w k : ℕ} (p : Plan mask anyFrame (jobs s) k x y w)
    (e : k = s.B*s.groups*s.N) : Budget mask x y w := by
  obtain ⟨v,h,_,j,z,b⟩ := p
  exact ⟨v,⟨h empty,j,z.trans (by rw [e];simp [jobs,mul_assoc])⟩,b⟩

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

theorem outputPlan (m : Mask s) {i c : ℕ} (hi : 0 < i) (hc : 0 < c)
    (sz : s.A*(i*span s+i*c)+(packed s+expanded s) ≤ s.M) :
    Budget m (s.B*((s.N/c+1)*K s)) (s.B*s.N) ((s.B/i+1)*(s.groups*s.N)) := by
  let I := part s.B i
  let C := part s.N c
  have row (b : ℕ) (_ : b ∈ bins s.B i) :
      Plan m anyFrame (block (I b) (range s.groups) (range s.N))
        ((I b).card*s.groups*s.N) ((I b).card*((s.N/c+1)*K s))
        ((I b).card*s.N) (s.groups*s.N) := by
    have z := gather (bins s.N c) anyFrame (fun j => block (I b) (range s.groups) (C j))
      (fun j => (I b).card*s.groups*(C j).card) (fun _ => (I b).card*K s)
      (fun j => (I b).card*(C j).card) (fun j => s.groups*(C j).card) (mask:=m) (by
        intro j _
        apply outTile m (partSub _ _ _) (partSub _ _ _)
        have a := partSize s.B i b hi
        have d := partSize s.N c j hc
        apply le_trans _ sz
        gcongr)
    unfold C at z
    rw [collectC,← mul_sum,← mul_sum,← mul_sum,partSum,sum_const,smul_eq_mul,
      show (bins s.N c).card = s.N/c+1 by exact card_range _,
      ← mul_sum,partSum] at z
    exact z
  have z := gather (bins s.B i) anyFrame (fun b => block (I b) (range s.groups) (range s.N))
    (fun b => (I b).card*s.groups*s.N) (fun b => (I b).card*((s.N/c+1)*K s))
    (fun b => (I b).card*s.N) (fun _ => s.groups*s.N) row
  unfold I at z
  rw [collectI,← sum_mul,← sum_mul,← sum_mul,← sum_mul,partSum,sum_const,smul_eq_mul,
    show (bins s.B i).card = s.B/i+1 by exact card_range _] at z
  exact finishPlan z rfl

theorem weightPlan (m : Mask s) {c : ℕ} (hc : 0 < c)
    (sz : s.A*(c*span s+c)+(packed s+expanded s)*(c*c) ≤ s.M) :
    Budget m ((s.N/c+1)*(s.B*K s)) ((s.groups/c+1)*(s.B*s.N)) (s.groups*s.N) := by
  let G := part s.groups c
  let C := part s.N c
  have row (b : ℕ) (_ : b ∈ bins s.groups c) :
      Plan m anyFrame (block (range s.B) (G b) (range s.N))
        (s.B*((G b).card*s.N)) ((s.N/c+1)*(s.B*((G b).card*span s)))
        (s.B*s.N) ((G b).card*s.N) := by
    have z := gather (bins s.N c) anyFrame (fun j => block (range s.B) (G b) (C j))
      (fun j => s.B*((G b).card*(C j).card)) (fun _ => s.B*((G b).card*span s))
      (fun j => s.B*(C j).card) (fun j => (G b).card*(C j).card) (mask:=m) (by
        intro j _
        apply weightTile m (partSub _ _ _) (partSub _ _ _)
        have a := partSize s.groups c b hc
        have d := partSize s.N c j hc
        apply le_trans _ sz
        gcongr)
    unfold C at z
    simp only [collectC,← mul_sum,partSum,sum_const,smul_eq_mul] at z
    rw [show (bins s.N c).card = s.N/c+1 by exact card_range _] at z
    rw [mul_left_comm (s.N/c+1),mul_left_comm (s.N/c+1)]
    exact z
  have z := gather (bins s.groups c) anyFrame (fun b => block (range s.B) (G b) (range s.N))
    (fun b => s.B*((G b).card*s.N)) (fun b => (s.N/c+1)*(s.B*((G b).card*span s)))
    (fun _ => s.B*s.N) (fun b => (G b).card*s.N) row
  unfold G at z
  rw [collectG,← mul_sum,← mul_sum,← mul_sum,← sum_mul,← sum_mul,partSum,sum_const,
    smul_eq_mul,show (bins s.groups c).card = s.groups/c+1 by exact card_range _] at z
  exact finishPlan z (by ring)

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

def dotRows (m : Mask s) (a : Pair) (v : List ℕ) :=
  v.map (fun i => computeOne m (i,a))

theorem dotTrace (m : Mask s) (h : room s) (a : Pair) (ha : a ∈ range s.groups ×ˢ range s.N)
    (v : List ℕ) (hv : ∀ i ∈ v, i ∈ range s.B) (u : Frame) (d : a ∈ u.d) :
    let z := dotRows m a v
    chain m u z ∧ z.toFinset.biUnion Frame.work = v.toFinset ×ˢ {a} ∧
      (z.map (fun f => f.work.card)).sum = v.length ∧
      visits Frame.x u z ≤ v.length*live s ∧ visits Frame.y u z ≤ v.length ∧
      visits Frame.p u z = 0 ∧ visits Frame.d u z = 0 := by
  induction v generalizing u with
  | nil => simp [dotRows,chain,visits]
  | cons i v ih =>
    let f := computeOne m (i,a)
    have b : ready m u f := by
      have hj : (i,a) ∈ jobs s := mem_product.mpr ⟨hv _ List.mem_cons_self,ha⟩
      have e := (directTrace m h [(i,a)] (by simpa) u).1
      have r : ready m (loadOne (i,a)) f :=
        e (loadOne (i,a),f) (by simp [direct,f])
      refine ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,?_,r.2.2.2.2.2.2⟩
      simp [f,computeOne,sdiff_eq_empty_iff_subset,d]
    have mem : a ∈ f.d := mem_singleton_self _
    obtain ⟨ok,c,k,x,y,p,t⟩ := ih (fun j h => hv j (List.mem_cons_of_mem _ h)) f mem
    have eq : dotRows m a (i::v) = f :: dotRows m a v := rfl
    dsimp only
    rw [eq]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · unfold chain;rw [List.zip_cons_cons,List.forall_mem_cons];exact ⟨b,ok⟩
    · rw [List.toFinset_cons,biUnion_insert,c,List.toFinset_cons]
      ext z
      simp only [mem_union,mem_product,mem_insert,f,computeOne,mem_singleton]
      grind
    · rw [List.map_cons,List.sum_cons,k];simp [f,computeOne,add_comm]
    · have hx : f.x.card = live s := inputSize m (mem_product.mpr ⟨hv _ List.mem_cons_self,ha⟩)
      change (f.x \ u.x).card + visits Frame.x f _ ≤ _
      rw [List.length_cons,add_mul,one_mul,add_comm _ (live s)]
      exact Nat.add_le_add ((card_le_card sdiff_subset).trans hx.le) x
    · change (f.y \ u.y).card + visits Frame.y f _ ≤ _
      rw [List.length_cons,add_comm v.length]
      exact Nat.add_le_add ((card_le_card sdiff_subset).trans (card_singleton _).le) y
    · change (f.p \ u.p).card + visits Frame.p f _ = _
      rw [p];simp [f,computeOne]
    · change (f.d \ u.d).card + visits Frame.d f _ = _
      have sub : f.d ⊆ u.d := singleton_subset_iff.mpr d
      rw [t,sdiff_eq_empty_iff_subset.mpr sub];rfl

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

theorem tinyPlan (m : Mask s) (h : room s) :
    Budget m ((s.groups*s.N)*(s.B*live s)) ((s.groups*s.N)*s.B) (s.groups*s.N) := by
  have unit (a : Pair) (ha : a ∈ range s.groups ×ˢ range s.N) :
      Plan m anyFrame (range s.B ×ˢ {a}) s.B (s.B*live s) s.B 1 := by
    let u := loadOne (0,a)
    have ok (prev) : ready m prev u := by
      refine ⟨?_,empty_subset _,empty_subset _,singleton_subset_iff.mpr ha,
        singleton_subset_iff.mpr ha,sdiff_subset,by simp [u,loadOne]⟩
      simpa [u,loadOne,footprint] using (max_le_iff.mp h).1
    let v := dotRows m a (range s.B).toList
    obtain ⟨r,j,k,x,y,p,d⟩ := dotTrace m h a ha (range s.B).toList (by simp) u (mem_singleton_self _)
    simp only [length_toList,card_range,toList_toFinset] at j k x y
    refine ⟨u::v,?_,fun _ _ => rfl,?_,?_,?_,?_,?_,?_⟩
    · intro prev
      unfold chain;rw [List.zip_cons_cons,List.forall_mem_cons];exact ⟨ok prev,r⟩
    · unfold v;rw [List.toFinset_cons,biUnion_insert,j];simp [u,loadOne]
    · unfold v;rw [List.map_cons,List.sum_cons,k];simp [u,loadOne]
    · change 0 + visits Frame.x u v ≤ _
      rw [zero_add];exact x
    · change 0 + visits Frame.y u v ≤ _
      rw [zero_add];exact y
    · change (u.p \ empty.p).card + visits Frame.p u v ≤ 1
      unfold v;rw [p];simp [u,loadOne,empty]
    · change (u.d \ empty.d).card + visits Frame.d u v ≤ 1
      unfold v;rw [d];simp [u,loadOne,empty]
  have z := gather (range s.groups ×ˢ range s.N) anyFrame (fun a => range s.B ×ˢ {a})
    (fun _ => s.B) (fun _ => s.B*live s) (fun _ => s.B) (fun _ => 1) unit
  have eq : (range s.groups ×ˢ range s.N).biUnion (fun a => range s.B ×ˢ {a}) = jobs s := by
    ext t
    simp only [jobs,mem_biUnion,mem_product,mem_singleton]
    grind
  simp only [eq,sum_const,smul_eq_mul,card_product,card_range,mul_one] at z
  exact finishPlan z (by ring)

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

noncomputable def slope (s : Layer) (p : ℝ) :=
  max (s.A/(s.M:ℝ)) (Real.sqrt (p/s.M))

theorem sizes (s : Layer) :
    0 < s.A ∧ 1 ≤ live s ∧ span s ≤ 4 ∧ span s ≤ 2*live s ∧
    packed s ≤ 5*s.w ∧ packed s + expanded s ≤ 10*s.A := by
  have := s.pos
  unfold packed expanded span live
  split <;> omega

theorem chooseWidth {p : ℝ} (pw : (s.w:ℝ) ≤ p) (pa : p ≤ s.A)
    (big : 32*s.A ≤ s.M) :
    ∃ c : ℕ, 1 ≤ c ∧ 32*s.A*c ≤ s.M ∧ 32*p*(c:ℝ)^2 ≤ s.M ∧
      1 ≤ 64*(c:ℝ)*slope s p := by
  classical
  have a := (sizes s).1
  have hm : (0:ℝ) < s.M := by exact_mod_cast s.pos.2.2.2.2.2
  have hp : 0 ≤ p := (Nat.cast_nonneg _).trans pw
  let P := fun c : ℕ => 32*s.A*c ≤ s.M ∧ 32*p*(c:ℝ)^2 ≤ s.M
  have h1 : P 1 := by
    have z : 32*(s.A:ℝ) ≤ s.M := by exact_mod_cast big
    exact ⟨by simpa,by push_cast;linarith⟩
  let c := Nat.findGreatest P s.M
  have b : 1 ≤ s.M := by omega
  have hc : 1 ≤ c := Nat.le_findGreatest b h1
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  have fit : P c := Nat.findGreatest_spec b h1
  have mx : ¬P (c+1) := by
    intro bad
    have le := (show c+1 ≤ 32*s.A*(c+1) by nlinarith).trans bad.1
    exact Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self c) le bad
  refine ⟨c,hc,fit.1,fit.2,?_⟩
  unfold slope
  rw [mul_max_of_nonneg _ _ (by positivity)]
  by_cases l : 32*s.A*(c+1) ≤ s.M
  · apply le_max_of_le_right
    have v : (s.M:ℝ) < 32*p*((c:ℝ)+1)^2 := by
      have u := lt_of_not_ge (fun t => mx ⟨l,t⟩)
      push_cast at u
      exact u
    have w : ((c:ℝ)+1)^2 ≤ 4*(c:ℝ)^2 := by nlinarith
    have j : 1 ≤ 4096*(c:ℝ)^2*(p/s.M) := by
      rw [← mul_div_assoc,le_div_iff₀ hm]
      linarith [mul_le_mul_of_nonneg_left w hp,mul_nonneg (sq_nonneg (c:ℝ)) hp]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  · apply le_max_of_le_left
    rw [← mul_div_assoc,le_div_iff₀ hm]
    have y : (s.M:ℝ) < 32*s.A*((c:ℝ)+1) := by exact_mod_cast lt_of_not_ge l
    nlinarith [mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (α:=ℝ) s.A)]

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

theorem quotSlope {p : ℝ} {c : ℕ} (_hc : 1 ≤ c) (l : 1 ≤ 64*(c:ℝ)*slope s p)
    (n : ℕ) : ((n/c:ℕ):ℝ) ≤ 64*n*slope s p := by
  have x : ((n/c:ℕ):ℝ)*c ≤ n := by exact_mod_cast Nat.div_mul_le_self n c
  have a : 0 ≤ slope s p := le_max_of_le_right (Real.sqrt_nonneg _)
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) (n/c)),
    mul_le_mul_of_nonneg_right x a]

theorem chooseRows {p : ℝ} {c : ℕ} (hc : 1 ≤ c)
    (h : 32*s.A*c ≤ s.M) (u : 32*p*(c:ℝ)^2 ≤ s.M)
    (v : 1 ≤ 64*(c:ℝ)*slope s p) :
    ∃ i : ℕ, 0 < i ∧ s.A*(i*span s+i*c)+(packed s+expanded s) ≤ s.M ∧
      p*((s.B/i:ℕ):ℝ) ≤ 64*s.A*s.B*slope s p := by
  obtain ⟨a,_,g,_,_,t⟩ := sizes s
  let i := s.M / (8*s.A*c)
  have d : 0 < 8*s.A*c := by positivity
  have hi : 1 ≤ i := (Nat.le_div_iff_mul_le d).mpr (by nlinarith)
  have fit : i*(8*s.A*c) ≤ s.M := Nat.div_mul_le_self _ _
  have large : s.M < (i+1)*(8*s.A*c) :=
    (Nat.div_lt_iff_lt_mul d).mp (Nat.lt_succ_self _)
  refine ⟨i,hi,?_,?_⟩
  · have ac := Nat.mul_le_mul_left s.A hc
    have gs := Nat.mul_le_mul_left (s.A*i) (show span s ≤ 4*c by omega)
    linarith
  · have e : p*c ≤ (s.A:ℝ)*i := by
      have z : s.M < ((i:ℝ)+1)*(8*s.A*c) := by exact_mod_cast large
      have k : (1:ℝ) ≤ i := by exact_mod_cast hi
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < c)
      linarith [mul_le_mul_of_nonneg_left k (show 0 ≤ (s.A:ℝ)*c by positivity),
        show 0 ≤ (s.A:ℝ)*c by positivity]
    have r : ((s.B/i:ℕ):ℝ)*i ≤ s.B := by exact_mod_cast Nat.div_mul_le_self _ _
    have w : (0:ℝ) ≤ slope s p := le_max_of_le_right (Real.sqrt_nonneg _)
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < c)
    linarith [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) (s.B/i)),
      mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) s.A),
      mul_le_mul_of_nonneg_left v (show 0 ≤ (s.A:ℝ)*s.B by positivity)]

theorem weightFits {c : ℕ} (hc : 1 ≤ c) (h : 32*(s.A:ℝ)*(c:ℝ)^2 ≤ s.M) :
    s.A*(c*span s+c)+(packed s+expanded s)*(c*c) ≤ s.M := by
  have sz : 32*s.A*c^2 ≤ s.M := by exact_mod_cast h
  obtain ⟨_,_,g,_,_,t⟩ := sizes s
  have l : c*span s+c ≤ 5*(c*c) := by nlinarith
  linarith [Nat.mul_le_mul_left s.A l,Nat.mul_le_mul_right (c*c) t,Nat.zero_le (s.A*c*c)]

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

noncomputable def extra (s : Layer) (p : ℝ) := (s.A:ℝ)*macs s*slope s p

def Good (m : Mask s) (p e : ℝ) := ∃ v, schedule m v ∧
  (bits s v:ℝ) ≤ 2*cold s + 600*extra s p ∧
  e*decodes s v ≤ e*values s + 64*extra s p ∧ decodes s v ≤ 2*macs s

theorem workSize (s : Layer) :
    s.B*s.groups*s.N ≤ macs s ∧ s.B*K s*s.N ≤ 2*macs s ∧
    cold s ≤ 8*s.A*macs s ∧ values s ≤ macs s := by
  obtain ⟨b,g,n,_,w,_⟩ := s.pos
  obtain ⟨_,u,_,v,t,_⟩ := sizes s
  have a : s.B*s.groups*s.N ≤ macs s := by
    unfold macs values
    linarith [Nat.mul_le_mul_left (s.B*s.groups*s.N) u]
  have d : s.B*K s*s.N ≤ 2*macs s := by
    unfold K macs values
    linarith [Nat.mul_le_mul_left (s.B*s.groups*s.N) v]
  refine ⟨a,d,?_,by unfold macs; simpa using Nat.mul_le_mul_right (values s) b⟩
  have x : s.B*K s ≤ 2*macs s := by linarith [Nat.mul_le_mul_left (s.B*K s) n]
  have y : s.B*s.N ≤ macs s := by linarith [Nat.mul_le_mul_left (s.B*s.N) g]
  have z : s.groups*s.N ≤ macs s := by linarith [Nat.mul_le_mul_left (s.groups*s.N) b]
  unfold cold
  linarith [Nat.mul_le_mul_left s.A x,Nat.mul_le_mul_left s.A y,
    Nat.mul_le_mul_left s.A z,Nat.mul_le_mul_right (s.groups*s.N)
      (show packed s ≤ 5*s.A by omega)]

theorem budgetCost {x y w : ℕ} (h : Budget mask x y w) :
    ∃ v, schedule mask v ∧ bits s v ≤ s.A*(x+2*y)+packed s*w ∧
      decodes s v ≤ live s*w := by
  obtain ⟨v,a,b,c,d,f⟩ := h
  refine ⟨v,a,?_,Nat.mul_le_mul_left _ f⟩
  unfold bits
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add b (by omega)))
    (Nat.mul_le_mul_left _ d)

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

theorem tileCost {p e : ℝ} (pe : 0 ≤ e) (pw : (s.w:ℝ) ≤ p)
    {q t r : ℕ} (h : Budget mask ((q+1)*(s.B*K s)) ((t+1)*(s.B*s.N))
    ((r+1)*(s.groups*s.N)))
    (hq : (q:ℝ) ≤ 64*s.N*slope s p) (ht : (t:ℝ) ≤ 64*s.groups*slope s p)
    (hr : r ≤ s.B) (hp : p*r ≤ 64*s.A*s.B*slope s p)
    (he : e*r ≤ 64*s.A*s.B*slope s p) : Good mask p e := by
  obtain ⟨v,a,b,d⟩ := budgetCost h
  obtain ⟨u,k,_,f⟩ := workSize s
  have z : 0 ≤ slope s p := le_max_of_le_right (Real.sqrt_nonneg _)
  have uk : (s.B:ℝ)*K s*s.N ≤ 2*macs s := by exact_mod_cast k
  have uu : (s.B:ℝ)*s.groups*s.N ≤ macs s := by exact_mod_cast u
  have w : (packed s:ℝ) ≤ 5*p := by
    have j : (packed s:ℝ) ≤ 5*s.w := by exact_mod_cast (sizes s).2.2.2.2.1
    linarith
  have dv : decodes s v ≤ (r+1)*values s := by unfold values; linarith
  refine ⟨v,a,?_,?_,by unfold macs at *; linarith [Nat.mul_le_mul_right (values s) hr]⟩
  · have bb := Nat.cast_le (α:=ℝ) |>.mpr b
    push_cast at bb
    unfold cold extra
    push_cast
    have az : 0 ≤ (s.A:ℝ)*slope s p := by positivity
    linarith only [bb, mul_le_mul_of_nonneg_right uk az,mul_le_mul_of_nonneg_right uu az,
      mul_le_mul_of_nonneg_right hq (show 0 ≤ (s.A:ℝ)*s.B*K s by positivity),
      mul_le_mul_of_nonneg_right ht (show 0 ≤ (s.A:ℝ)*s.B*s.N by positivity),
      mul_le_mul_of_nonneg_right hp (show 0 ≤ (s.groups:ℝ)*s.N by positivity),
      mul_le_mul_of_nonneg_right w (show 0 ≤ (r:ℝ)*s.groups*s.N by positivity),
      show 0 ≤ (s.A:ℝ)*s.B*K s by positivity,
      show 0 ≤ (packed s:ℝ)*s.groups*s.N by positivity,
      show 0 ≤ (s.A:ℝ)*macs s*slope s p by positivity]
  · have dd := Nat.cast_le (α:=ℝ) |>.mpr dv
    push_cast at dd
    unfold extra macs
    push_cast
    linarith only [mul_le_mul_of_nonneg_left dd pe,
      mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) (values s))]

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

theorem buildGood (m : Mask s) (h : room s) {p e : ℝ} (pe : 0 ≤ e)
    (pw : (s.w:ℝ) ≤ p) (pa : p ≤ s.A) (ep : e ≤ p ∨ p = s.A) : Good m p e := by
  have z : 0 ≤ slope s p := le_max_of_le_right (Real.sqrt_nonneg _)
  by_cases big : 32*s.A ≤ s.M
  · obtain ⟨c,hc,x,y,v⟩ := chooseWidth pw pa big
    rcases ep with a|a
    · obtain ⟨i,hi,f,g⟩ := chooseRows hc x y v
      have b := outputPlan m hi hc f
      rw [show s.B*((s.N/c+1)*K s) = (s.N/c+1)*(s.B*K s) by ring] at b
      exact tileCost (t:=0) pe pw (by simpa using b) (quotSlope hc v _) (by positivity)
        (Nat.div_le_self _ _) g ((mul_le_mul_of_nonneg_right a (by positivity)).trans g)
    · subst p
      have b := weightPlan m hc (weightFits hc y)
      exact tileCost (r:=0) pe pw (by simpa using b) (quotSlope hc v s.N)
        (quotSlope hc v s.groups) (by omega) (by simp; positivity) (by simp; positivity)
  obtain ⟨v,a,b,d⟩ := budgetCost (tinyPlan m h)
  obtain ⟨u,_,_,f⟩ := workSize s
  have dv : decodes s v ≤ values s := by unfold values; linarith
  have t : bits s v ≤ cold s + 3*s.A*macs s := by
    unfold cold
    unfold macs values at u ⊢
    linarith [Nat.mul_le_mul_left s.A u,Nat.zero_le (s.A*s.B*K s),Nat.zero_le (s.A*s.B*s.N)]
  have sl : 1/32 ≤ slope s p := by
    have mp := s.pos.2.2.2.2.2
    apply le_max_of_le_left
    apply (le_div_iff₀ (by positivity : (0:ℝ) < s.M)).mpr
    have lt : (s.M:ℝ) < 32*s.A := by exact_mod_cast Nat.lt_of_not_ge big
    linarith
  have tt := (Nat.cast_le (α:=ℝ)).mpr t
  push_cast at tt
  refine ⟨v,a,?_,?_,by omega⟩
  · unfold extra
    linarith [mul_le_mul_of_nonneg_left sl (show 0 ≤ (s.A:ℝ)*macs s by positivity),
      Nat.cast_nonneg (α:=ℝ) (cold s),show 0 ≤ (s.A:ℝ)*macs s by positivity]
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr dv) pe).trans
      (le_add_of_nonneg_right (by unfold extra; positivity))

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

theorem goodUpper {p e : ℝ} (h : room s) (pa : p ≤ s.A) (g : Good mask p e) :
    ∃ v, schedule mask v ∧ (bits s v:ℝ) ≤ 600*law s p ∧
      (port s v:ℝ) ≤ 630*s.A*macs s ∧ e*decodes s v ≤ e*values s + 64*law s p := by
  obtain ⟨v,a,b,d,t⟩ := g
  have mp := s.pos.2.2.2.2.2
  have am : (s.A:ℝ) ≤ s.M := by
    unfold room at h
    have k := Nat.mul_le_mul_left s.A (show 1 ≤ live s + 1 by omega)
    exact_mod_cast (show s.A ≤ s.M by omega)
  have sl : slope s p ≤ 1 := by
    apply max_le ((div_le_one (by positivity : (0:ℝ) < s.M)).mpr am)
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by rw [one_pow]; exact
      (div_le_one (by positivity : (0:ℝ) < s.M)).mpr (pa.trans am)⟩)
  have l : law s p = cold s + extra s p := rfl
  have c := Nat.cast_nonneg (α:=ℝ) (cold s)
  refine ⟨v,a,by linarith,?_,by linarith⟩
  have u := (Nat.cast_le (α:=ℝ)).mpr (workSize s).2.2.1
  have tt := (Nat.cast_le (α:=ℝ)).mpr t
  push_cast at u tt
  unfold port
  push_cast
  unfold extra at b
  linarith [mul_le_mul_of_nonneg_left sl (show 0 ≤ (s.A:ℝ)*macs s by positivity),
    mul_le_mul_of_nonneg_left tt (Nat.cast_nonneg (α:=ℝ) s.A),
    show 0 ≤ (s.A:ℝ)*macs s by positivity]

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

theorem timePlan (m : Mask s) (h : room s) (r : Rates) :
    ∃ v, schedule m v ∧ score s r v ≤ 630*predicted s r := by
  obtain ⟨hh,hr,hf,hd⟩ := r.pos
  let p := max (s.w:ℝ) (min (s.A:ℝ) (r.H/r.D))
  have pa : p ≤ s.A := max_le (by exact_mod_cast s.pos.2.2.2.2.1.le) (min_le_left _ _)
  have ep : r.H/r.D ≤ p ∨ p = s.A := by
    rcases le_total (r.H/r.D) (s.A:ℝ) with k|k
    · exact Or.inl (le_max_of_le_right (le_min k le_rfl))
    · exact Or.inr (le_antisymm pa (le_max_of_le_right (le_min le_rfl k)))
  obtain ⟨v,a,b,c,d⟩ := goodUpper h pa (buildGood m h (by positivity) (le_max_left _ _) pa ep)
  let T := predicted s r
  have x : law s p/r.H ≤ T := le_max_left _ _
  have y : (s.A:ℝ)*macs s/r.R ≤ T := le_max_of_le_right (le_max_left _ _)
  have z : (macs s:ℝ)/r.F ≤ T := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have w : (values s:ℝ)/r.D ≤ T := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have t : 0 ≤ T := le_trans (by positivity) z
  refine ⟨v,a,max_le ?_ (max_le ?_ (max_le ?_ ?_))⟩
  · change _ ≤ 630*T
    apply (div_le_iff₀ hh).mpr
    linarith [(div_le_iff₀ hh).mp x,mul_nonneg t hh.le]
  · change _ ≤ 630*T
    apply (div_le_iff₀ hr).mpr
    linarith [(div_le_iff₀ hr).mp y]
  · change _ ≤ 630*T
    linarith
  · change _ ≤ 630*T
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div, mul_div_assoc,mul_div_assoc] at d
    apply le_of_mul_le_mul_left _ hh
    linarith [(div_le_iff₀ hh).mp x,mul_le_mul_of_nonneg_left w hh.le,mul_nonneg t hh.le]

end Boundless.Curated.CS_A_ARCH_0047
namespace Boundless.Curated.CS_A_ARCH_0047
open Finset
variable {s : Layer} {mask : Mask s} {l : List Frame}

theorem tightAnswer : Tight := by
  refine ⟨630,by norm_num,fun s m => ⟨roomAnswer s m,fun h => ⟨?_,?_,?_⟩⟩⟩
  · intro v a
    linarith [bitsLower a,Nat.cast_nonneg (α:=ℝ) (bits s v)]
  · have pa : (s.w:ℝ) ≤ s.A := by exact_mod_cast s.pos.2.2.2.2.1.le
    obtain ⟨v,a,b,_,_⟩ := goodUpper h pa
      (buildGood m h (e:=0) le_rfl le_rfl pa (Or.inl (by positivity)))
    exact ⟨v,a,by linarith [Nat.cast_nonneg (α:=ℝ) (bits s v)]⟩
  · intro r
    refine ⟨?_,timePlan m h r⟩
    intro v a
    have hh := r.pos.1
    have z : 0 ≤ score s r v := le_max_of_le_left (by positivity)
    linarith [timeLower r a]

end Boundless.Curated.CS_A_ARCH_0047

open Boundless.Curated.CS_A_ARCH_0047 in
theorem BR.solution : Boundless.Curated.CS_A_ARCH_0047.OpenProblem := by
  exact ⟨tightAnswer, boundaryAnswer⟩
