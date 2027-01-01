import Mathlib.Analysis.Real.Sqrt
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393, assisted by OpenAI Codex.
namespace SplitWave
open Finset
variable {I : Type} [Fintype I]

def Two (L : I → ℕ) (W : ℕ) : Prop :=
  ∃ k : I → ℕ, (∀ i, 1 ≤ k i ∧ k i ≤ L i ∧ L i ≤ 2*k i) ∧
    (∑ i,k i) ≤ 2*W ∧ (∑ i, if k i < L i then k i else 0) ≤ W

def One (L : I → ℕ) (W : ℕ) : Prop :=
  ∃ k : I → ℕ, (∀ i, 1 ≤ k i ∧ k i ≤ L i ∧ L i ≤ 3*k i) ∧ (∑ i,k i) ≤ W

theorem noOne {L : I → ℕ} {W : ℕ} (vol : ∑ i,L i = 3*W)
    (tag : ∃ i, L i = 2) : ¬ One L W := by
  obtain ⟨i,hi⟩ := tag
  rintro ⟨k,h,b⟩
  have t := sum_lt_sum (s := univ) (f := L) (g := fun j => 3*k j)
    (fun j _ => (h j).2.2) ⟨i,mem_univ _,by have := (h i).1;omega⟩
  rw [← mul_sum] at t
  omega

theorem twoIff {L : I → ℕ} {W : ℕ} (vol : ∑ i,L i = 3*W)
    (pos : ∀ i, 1 ≤ L i) (evenL : ∀ i, 2 ∣ L i) :
    Two L W ↔ ∃ s : Finset I, ∑ i ∈ s,L i = W := by
  classical
  constructor
  · rintro ⟨k,h,b,c⟩
    let D := univ.filter fun i => k i < L i
    change (∑ i, if k i < L i then k i else 0) ≤ W at c
    rw [← sum_filter] at c
    change ∑ i ∈ D,k i ≤ W at c
    have a := sum_le_sum (s:=D) fun i _ => (h i).2.2
    rw [← mul_sum] at a
    have e : ∑ i ∈ Dᶜ,L i = ∑ i ∈ Dᶜ,k i := by
      apply sum_congr rfl
      intro i hi
      have t : ¬ k i < L i := fun p => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,p⟩)
      exact le_antisymm (le_of_not_gt t) (h i).2.1
    exact ⟨Dᶜ,by have := sum_add_sum_compl D L;have := sum_add_sum_compl D k;omega⟩
  · rintro ⟨s,hs⟩
    let k := fun i => if i ∈ s then L i else L i / 2
    have ks : ∑ i ∈ s,k i = W := by
      rw [← hs];exact sum_congr rfl fun i hi => by simp [k,hi]
    have kc : ∑ i ∈ sᶜ,k i = W := by
      have e : ∑ i ∈ sᶜ,L i = 2*∑ i ∈ sᶜ,k i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        simp [k,mem_compl.mp hi]
        have := evenL i
        omega
      have := sum_add_sum_compl s L
      omega
    refine ⟨k,?_,by have := sum_add_sum_compl s k;omega,?_⟩
    · intro i
      have := pos i
      have := evenL i
      unfold k
      split <;> omega
    · rw [← sum_filter,← kc]
      apply sum_le_sum_of_subset
      intro i hi
      apply mem_compl.mpr
      intro h
      have g := (mem_filter.mp hi).2
      simp [k,h] at g

def tiles (a : I → ℕ) (A : ℕ) : Option (Option I) → ℕ
  | none => 2
  | some none => 6*A+4
  | some (some i) => 6*a i

theorem gapReduction (a : I → ℕ) (A : ℕ) (ha : ∀ i, 0 < a i) (tot : ∑ i,a i = 2*A) :
    (One (tiles a A) (6*A+2) ∨ Two (tiles a A) (6*A+2)) ↔
    ∃ s : Finset I, ∑ i ∈ s,a i = A := by
  classical
  have vol : ∑ i, tiles a A i = 3*(6*A+2) := by
    rw [Fintype.sum_option,Fintype.sum_option]
    simp only [tiles,← mul_sum,tot]
    omega
  have pos : ∀ i, 1 ≤ tiles a A i := by
    rintro (_|(_|i))
    · simp [tiles]
    · simp [tiles]
    · simp only [tiles];have := ha i;omega
  have ev : ∀ i, 2 ∣ tiles a A i := by
    rintro (_|(_|i)) <;> simp only [tiles] <;> omega
  rw [or_iff_right (noOne vol ⟨none,rfl⟩),twoIff vol pos ev]
  have eval (s : Finset (Option (Option I))) :
      ∑ i ∈ s, tiles a A i =
        (if none ∈ s then 2 else 0) + ((if some none ∈ s then 6*A+4 else 0) +
          6 * ∑ i ∈ univ.filter (fun i => some (some i) ∈ s),a i) := by
    have e : s = univ.filter (fun i => i ∈ s) := by simp
    conv_lhs => rw [e]
    simp only [sum_filter,Fintype.sum_option,tiles,mul_sum,mul_ite,mul_zero]
  constructor
  · rintro ⟨s,hs⟩
    rw [eval] at hs
    refine ⟨univ.filter (fun i => some (some i) ∈ s),?_⟩
    split at hs <;> split at hs <;> omega
  · rintro ⟨s,hs⟩
    refine ⟨insert none (s.image fun i => some (some i)),?_⟩
    rw [eval]
    simp [hs,add_comm]

-- c t bounds the number of waves containing a block of height above t.
def Budget8 (L : I → ℕ) (W : ℕ) : Prop :=
  ∃ k : I → ℕ, ∃ c : ℕ → ℕ, (∀ i, 1 ≤ k i ∧ k i ≤ L i) ∧
    (∑ i,k i) ≤ c 0 * W ∧
    (∀ t, (∑ i, if t*k i < L i then k i else 0) ≤ c t * W) ∧
    c 0 + 2 * ∑ t ∈ range ((∑ i,L i)+4), c t ≤ 8

theorem lowProfile {L : I → ℕ} {W : ℕ} (tag : ∃ i, L i = 2)
    (h : Budget8 L W) : One L W ∨ Two L W := by
  classical
  obtain ⟨k,c,valid,blocks,cap,b⟩ := h
  have u := sum_le_sum_of_subset (f:=c)
    (range_mono (show 4 ≤ (∑ i,L i)+4 by omega))
  rw [show ∑ t ∈ range 4,c t = c 0+c 1+c 2+c 3 by norm_num [sum_range_succ]] at u
  have bound (t : ℕ) (z : c t = 0) (i) : L i ≤ t*k i := by
    by_contra! g
    have h' := single_le_sum (s:=univ) (f:=fun j => if t*k j < L j then k j else 0)
      (fun j _ => Nat.zero_le _) (mem_univ i)
    simp only [g, ↓reduceIte] at h'
    have v := cap t
    rw [z,zero_mul] at v
    have := (valid i).1
    omega
  obtain ⟨i,_⟩ := tag
  have p : 0 < c 0 := by
    by_contra! no
    have v := bound 0 (by omega) i
    have := valid i
    omega
  by_cases one : c 0 = 1
  · left
    refine ⟨k,fun j => ⟨(valid j).1,(valid j).2,?_⟩,by simpa [one] using blocks⟩
    by_cases z : c 3 = 0
    · exact bound 3 z j
    by_cases y : c 2 = 0
    · have := bound 2 y j;omega
    have := bound 1 (by omega) j
    omega
  right
  have two : c 0 = 2 := by omega
  refine ⟨k,fun j => ⟨(valid j).1,(valid j).2,?_⟩,by rwa [two] at blocks,?_⟩
  · by_cases z : c 2 = 0
    · exact bound 2 z j
    have := bound 1 (by omega) j
    omega
  · have v := cap 1
    simp only [one_mul] at v
    exact v.trans (by simpa using Nat.mul_le_mul_right W (show c 1 ≤ 1 by omega))

theorem realize {L : I → ℕ} {W : ℕ} (h : Two L W) : Budget8 L W := by
  obtain ⟨k,v,b,d⟩ := h
  let c := fun t : ℕ => if t = 0 then 2 else if t = 1 then 1 else 0
  refine ⟨k,c,fun i => ⟨(v i).1,(v i).2.1⟩,b,?_,?_⟩
  · intro t
    match t with
    | 0 =>
      have p (i) : 0 < L i := (v i).1.trans (v i).2.1
      simpa [c,p] using b
    | 1 => simpa [c] using d
    | t+2 =>
      have q (i) : ¬ (t+2)*k i < L i :=
        not_lt.mpr ((v i).2.2.trans (Nat.mul_le_mul_right _ (by omega)))
      simp [q]
  · rw [show (∑ i,L i)+4 = 2+((∑ i,L i)+2) by omega,sum_range_add]
    simp [sum_range_succ,c,show ∀ i : ℕ, 2+i ≠ 1 by omega]

theorem partitionIff (a : I → ℕ) (A : ℕ) (ha : ∀ i, 0 < a i) (tot : ∑ i,a i = 2*A) :
    Budget8 (tiles a A) (6*A+2) ↔ ∃ s : Finset I, ∑ i ∈ s,a i = A := by
  rw [← gapReduction a A ha tot]
  constructor
  · exact lowProfile ⟨none,rfl⟩
  rintro (h|h)
  · have vol : ∑ i, tiles a A i = 3*(6*A+2) := by
      rw [Fintype.sum_option,Fintype.sum_option]
      simp only [tiles,← mul_sum,tot]
      omega
    exact (noOne vol ⟨none,rfl⟩ h).elim
  exact realize h
end SplitWave

namespace SplitProbe

-- Long and short sequence split counts are encoded with offsets of one.
abbrev Plan := Fin 19 × Fin 4

def waves (n : ℕ) := (n+2)/3

def profile (p : Plan) : ℕ × ℕ × ℕ :=
  let k := p.1.val+1
  let l := p.2.val+1
  let h := (19+k-1)/k
  let j := (4+l-1)/l
  let w := waves (k+l)
  let tiles := if j ≤ h then h*waves k+j*(w-waves k)
    else j*waves l+h*(w-waves l)
  (w,tiles,if max k l = 1 then 0 else max k l)

def base (p : Plan) : ℕ :=
  let f := profile p
  f.1 + 2*f.2.1 + (if f.2.2 = 0 then 0 else 16 + f.2.2)

theorem minCost : ∀ p : Plan, 39 ≤ base p := by decide

theorem witnesses :
    profile (0,0) = (1,19,0) ∧ profile (1,0) = (1,10,2) ∧
    profile (4,0) = (2,8,5) ∧ profile (2,2) = (2,9,3) := by decide

def slope (p : Plan) (x y z : ℚ) : ℚ :=
  let f := profile p
  f.1*x + f.2.1*y + f.2.2*z

def good (c : Plan → ℚ) (v : ℚ) := ∀ p, 240*v ≤ 241*c p

theorem narrow (x y z u v : ℚ) (huv : 78 ≤ u+v)
    (hp : good (fun p => base p + slope p x y z) u)
    (hm : good (fun p => base p - slope p x y z) v) :
    -1/2 < x ∧ x < 1/2 ∧ -1/2 < y ∧ y < 1/2 ∧ -1/2 < z ∧ z < 1/2 := by
  have bound (p q : Plan) (w : base q = 39) (b : base p = 39) :
      -78 ≤ 241*(slope p x y z - slope q x y z) ∧
      241*(slope p x y z - slope q x y z) ≤ 78 := by
    have a := hp p
    have c := hm p
    have d := hp q
    have e := hm q
    dsimp only at a c d e
    rw [b] at a c
    rw [w] at d e
    push_cast at a c d e
    constructor <;> linarith
  have a := bound (1,0) (0,0) (by decide) (by decide)
  have b := bound (4,0) (0,0) (by decide) (by decide)
  have c := bound (2,2) (0,0) (by decide) (by decide)
  have h := bound (2,2) (1,0) (by decide) (by decide)
  have j := bound (2,2) (4,0) (by decide) (by decide)
  obtain ⟨d,e,f,g⟩ := witnesses
  simp only [slope,d,e,f,g] at a b c h j
  push_cast at a b c h j
  constructor
  · linarith
  repeat' first | constructor | linarith

structure Query where
  a : ℚ
  b : ℚ
  c : ℚ
  offset : ℚ
  pos : 0 < a

def readout (p : Query) (x y z : ℚ) := p.offset + (p.a*x + p.b*y + p.c*z)

theorem blind (p q : Query) :
    ∃ x y z : ℚ, p.a*x+p.b*y+p.c*z = 0 ∧ q.a*x+q.b*y+q.c*z = 0 ∧
      max |x| (max |y| |z|) = 1/2 := by
  let b := p.a*q.b-q.a*p.b
  let c := p.a*q.c-q.a*p.c
  obtain ⟨u,v,h,nz⟩ : ∃ u v : ℚ, b*u+c*v = 0 ∧ (u ≠ 0 ∨ v ≠ 0) := by
    by_cases t : b = 0
    · exact ⟨1,0,by simp [t],Or.inl one_ne_zero⟩
    exact ⟨c,-b,by ring,Or.inr (neg_ne_zero.mpr t)⟩
  let X := -(p.b*u+p.c*v)
  let Y := p.a*u
  let Z := p.a*v
  let M := max |X| (max |Y| |Z|)
  have m : 0 < M := by
    unfold M
    apply lt_of_lt_of_le _ (le_max_right _ _)
    rcases nz with t|t
    · exact lt_of_lt_of_le (abs_pos.mpr (mul_ne_zero p.pos.ne' t)) (le_max_left _ _)
    · exact lt_of_lt_of_le (abs_pos.mpr (mul_ne_zero p.pos.ne' t)) (le_max_right _ _)
  refine ⟨X/(2*M),Y/(2*M),Z/(2*M),?_,?_,?_⟩
  · unfold X Y Z
    ring
  · rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
    have t : q.a*X+q.b*Y+q.c*Z = 0 := by
      unfold X Y Z
      unfold b c at h
      linarith
    rw [t,zero_div]
  · have d : 0 < 2*M := by positivity
    simp only [abs_div,abs_of_pos d]
    have f (a b : ℚ) : max (a/(2*M)) (b/(2*M)) = max a b / (2*M) := by
      rcases le_total a b with t|t
      · rw [max_eq_right t,max_eq_right (div_le_div_of_nonneg_right t d.le)]
      rw [max_eq_left t,max_eq_left (div_le_div_of_nonneg_right t d.le)]
    rw [f,f]
    change M/(2*M) = _
    field_simp

def price (x y z : ℚ) (p : Plan) := (base p : ℚ) + slope p x y z

theorem twoInsufficient (first : Query) (second : ℚ → Query) (out : ℚ → ℚ → Plan) :
    ¬ ∀ x y z : ℚ, 0 < 1+x → 0 < 2+y → 0 < 1+z →
      let u := readout first x y z
      let v := readout (second u) x y z
      good (price x y z) (price x y z (out u v)) := by
  intro h
  obtain ⟨x,y,z,b,c,m⟩ := blind first (second first.offset)
  have t : max |x| (max |y| |z|) ≤ 1/2 := m.le
  simp only [max_le_iff,abs_le] at t
  have a := h x y z (by linarith) (by linarith) (by linarith)
  have d := h (-x) (-y) (-z) (by linarith) (by linarith) (by linarith)
  have rev (p : Query) (s : p.a*x+p.b*y+p.c*z = 0) :
      readout p (-x) (-y) (-z) = p.offset := by unfold readout;linarith
  have fwd (p : Query) (s : p.a*x+p.b*y+p.c*z = 0) :
      readout p x y z = p.offset := by simp [readout,s]
  simp only [fwd first b,fwd _ c] at a
  simp only [rev first b,rev _ c] at d
  have eq : price (-x) (-y) (-z) = fun p => (base p : ℚ) - slope p x y z := by
    funext p
    unfold price slope
    ring
  rw [eq] at d
  let j := out first.offset (second first.offset).offset
  have floorCost : (39:ℚ) ≤ base j := by exact_mod_cast minCost j
  have l : 78 ≤ price x y z j + ((base j:ℚ) - slope j x y z) := by
    unfold price;linarith
  obtain ⟨u,v,w,r,s,o⟩ := narrow x y z _ _ l a d
  have bad : max |x| (max |y| |z|) < 1/2 := by
    simp only [max_lt_iff,abs_lt]
    constructor <;> repeat' first | constructor | linarith
  exact m.not_lt bad

-- Two unsplit singletons of lengths 1 and 2, then length 2 split twice.
def calibrate (g w t₁ t₂ t₃ : ℚ) : ℚ × ℚ × ℚ :=
  (2*t₁-t₂,t₂-t₁,(t₃-w*t₁-g)/2)

theorem threeSuffice (a b g d w : ℚ) :
    calibrate g w (a+b) (a+2*b) (w*(a+b)+g+2*d) = (a,b,d) := by
  unfold calibrate
  simp only [Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring
end SplitProbe
