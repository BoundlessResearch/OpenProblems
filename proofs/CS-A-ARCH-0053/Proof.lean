import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Boundless.Problems.Curated.CS_A_ARCH_0053

/- CS-A-ARCH-0053. Bin Huang (@benny108), ORCID 0009-0003-6759-8393.
   Assisted by OpenAI Codex. The target is the curated synchronous wave model. -/
set_option exponentiation.threshold 50000

namespace Boundless.Curated.CS_A_ARCH_0053
open Finset
theorem finiteFailure (b : Batch) (g ε : ℝ) (n : ℕ) (S : Set Hardware)
    (bad : ¬ works b g ε n S) :
    ∃ T : Finset Hardware, ↑T ⊆ S ∧ T.card ≤ (∏ i,b.L i)^(n+1) ∧
      ¬ works b g ε n ↑T := by
  classical
  have plans : Fintype.card (Plan b) = ∏ i,b.L i := by
    simp [Plan,Fintype.card_pi]
  induction n generalizing S with
  | zero =>
    have counter (p : Plan b) : ∃ h ∈ S, ∃ q : Plan b,
        (1+ε)*cost b g h q < cost b g h p := by
      by_contra! c
      exact bad ⟨.output p,fun h hs q => c h hs q⟩
    choose h hs q hq using counter
    refine ⟨univ.image h,?_,?_,?_⟩
    · intro v hv
      obtain ⟨p,_,rfl⟩ := mem_image.mp hv
      exact hs p
    · simpa [plans] using (card_image_le (s:=univ) (f:=h))
    · rintro ⟨f,hf⟩
      cases f with
      | output p => exact (hq p).not_ge (hf (h p) (mem_image_of_mem h (mem_univ p)) (q p))
  | succ n ih =>
    let fiber (p : Plan b) (t : ℝ) := {h ∈ S | cost b g h p = t}
    have branch (p : Plan b) : ∃ t, ¬ works b g ε n (fiber p t) := by
      by_contra! c
      unfold works at c
      choose f hf using c
      exact bad ⟨.ask p f,fun h hs q => hf (cost b g h p) h ⟨hs,rfl⟩ q⟩
    choose t ht using branch
    choose T sub size fail using fun p => ih (fiber p (t p)) (ht p)
    refine ⟨univ.biUnion T,?_,?_,?_⟩
    · intro v hv
      obtain ⟨p,_,hp⟩ := mem_biUnion.mp hv
      exact (sub p hp).1
    · apply le_trans card_biUnion_le
      have h := sum_le_sum (s:=univ) fun p _ => size p
      rw [sum_const,card_univ,plans,smul_eq_mul,mul_comm,← pow_succ] at h
      exact h
    · rintro ⟨f,hf⟩
      cases f with
      | ask p next =>
        apply fail p
        refine ⟨next (t p),?_⟩
        intro h hh q
        have r := hf h (mem_biUnion.mpr ⟨p,mem_univ _,hh⟩) q
        simp only [run,(sub p hh).2] at r
        exact r

theorem finiteTest (b : Batch) (g ε : ℝ) (n : ℕ) :
    works b g ε n Set.univ ↔ ∀ S : Finset Hardware,
      S.card ≤ (∏ i,b.L i)^(n+1) → works b g ε n ↑S := by
  constructor
  · rintro ⟨f,hf⟩ S _
    exact ⟨f,fun h _ q => hf h (Set.mem_univ h) q⟩
  · intro h
    by_contra bad
    obtain ⟨S,_,size,no⟩ := finiteFailure b g ε n Set.univ bad
    exact no (h S size)
end Boundless.Curated.CS_A_ARCH_0053

namespace Boundless.Curated.CS_A_ARCH_0053
open Finset
theorem ceilSpec {d : ℕ} (hd : 0 < d) (a m : ℕ) :
    ceilQ a d ≤ m ↔ a ≤ m*d := by
  unfold ceilQ
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hd,Nat.succ_mul]
  omega

theorem volume (L k N : ℕ) (hk : 0 < k) (h : L ≤ N) :
    L ≤ ∑ t ∈ range N, if t*k < L then k else 0 := by
  have u : ceilQ L k ≤ N := (ceilSpec hk _ _).mpr (by nlinarith)
  apply le_trans _ (sum_le_sum_of_subset (range_mono u))
  have e (t : ℕ) (ht : t ∈ range (ceilQ L k)) : t*k < L := by
    by_contra! z
    exact (mem_range.mp ht).not_ge ((ceilSpec hk _ _).mpr z)
  rw [sum_congr rfl (g:=fun _ => k) (fun t ht => by simp [e t ht]),sum_const,
    card_range,smul_eq_mul]
  exact (ceilSpec hk _ _).mp le_rfl

theorem floorHeight (b : Batch) (p : Plan b) :
    ceilQ (∑ i,b.L i) b.W ≤ heightSum b p := by
  apply (ceilSpec b.widthPos _ _).mpr
  unfold heightSum
  rw [sum_mul]
  have u := sum_le_sum (s:=univ) fun i _ => volume (b.L i) (count p i) (∑ j,b.L j)
    (Nat.succ_pos _) (single_le_sum (fun j _ => Nat.zero_le (b.L j)) (mem_univ i))
  rw [sum_comm] at u
  exact u.trans (sum_le_sum fun t _ => (ceilSpec b.widthPos _ _).mp le_rfl)

def tiled (b : Batch) : Plan b := fun i => ⟨b.L i-1,by have := b.lengthsPos i;omega⟩

theorem tiledHeight (b : Batch) :
    heightSum b (tiled b) = ceilQ (∑ i,b.L i) b.W := by
  have c (i) : count (tiled b) i = b.L i := Nat.sub_add_cancel (b.lengthsPos i)
  have a : Fin b.B := ⟨0,b.batchPos⟩
  have pos := lt_of_lt_of_le (b.lengthsPos a)
    (single_le_sum (f:=b.L) (fun _ _ => Nat.zero_le _) (mem_univ a))
  unfold heightSum
  rw [sum_eq_single_of_mem 0 (mem_range.mpr pos)]
  · simp [layer,c,b.lengthsPos]
  intro t _ ht
  have neg (i) : ¬ t*b.L i < b.L i := by
    have : 1 ≤ t := by omega
    nlinarith
  simp only [layer,c,neg,↓reduceIte,sum_const_zero]
  exact Nat.eq_zero_of_le_zero ((ceilSpec b.widthPos _ _).mpr (by simp))

theorem launchMin (b : Batch) (p : Plan b) :
    layer b (noSplit b) 0 ≤ layer b p 0 := by
  unfold layer
  simp only [zero_mul,b.lengthsPos,↓reduceIte]
  apply (ceilSpec b.widthPos _ _).mpr
  apply le_trans _ ((ceilSpec b.widthPos _ _).mp le_rfl)
  exact sum_le_sum fun i _ => Nat.succ_le_succ (Nat.zero_le (p i).val)

theorem noCharge (b : Batch) : ¬ 1 < fan b (noSplit b) :=
  not_lt.mpr (Finset.sup_le fun _ _ => le_rfl)

theorem splitCharge (b : Batch) (p : Plan b) (ne : p ≠ noSplit b) :
    1 < fan b p := by
  by_contra! h
  apply ne
  funext i
  apply Fin.ext
  have u : count p i ≤ 1 := (le_sup (f:=count p) (mem_univ i)).trans h
  change (p i).val = 0
  unfold count at u
  omega

theorem compareSlope (a b c d : ℝ) (h : ∀ t : ℝ, 0 < t → a*t+c ≤ b*t+d) : a ≤ b := by
  by_contra! u
  let t := (|d-c|+1)/(a-b)
  have p : 0 < a-b := by linarith
  have ht : 0 < t := by unfold t;positivity
  have e : (a-b)*t = |d-c|+1 := mul_div_cancel₀ _ p.ne'
  linarith [h t ht,le_abs_self (d-c)]

theorem onlyUnsplit (b : Batch) (g R : ℝ) (p : Plan b)
    (h : ∀ h : Hardware, ∀ q : Plan b, cost b g h p ≤ R * cost b g h q) :
    p = noSplit b := by
  by_contra ne
  have c := splitCharge b p ne
  have z : (fan b p : ℝ) ≤ 0 := by
    apply compareSlope _ _ ((layer b p 0:ℝ) + heightSum b p + g)
      (R*((layer b (noSplit b) 0:ℝ)+heightSum b (noSplit b)))
    intro t ht
    have v := h ⟨1,1,t,one_pos,one_pos,ht⟩ (noSplit b)
    simp only [cost,c,noCharge,↓reduceIte,one_mul] at v
    linarith
  have : (1:ℝ) < fan b p := by exact_mod_cast c
  linarith

theorem zeroSharp : ZeroRatio := by
  intro b g ε hg he
  constructor
  · rintro ⟨f,hf⟩
    cases f with
    | output p =>
      have h (h : Hardware) (q : Plan b) : cost b g h p ≤ (1+ε)*cost b g h q :=
        hf h (Set.mem_univ _) q
      have eq := onlyUnsplit b g (1+ε) p h
      subst p
      let c : ℝ := if 1 < fan b (tiled b) then g + fan b (tiled b) else 0
      apply compareSlope _ _ (layer b (noSplit b) 0) ((1+ε)*((layer b (tiled b) 0:ℝ)+c))
      intro t ht
      have v := h ⟨1,t,1,one_pos,ht,one_pos⟩ (tiled b)
      simp only [cost,noCharge,↓reduceIte,one_mul,tiledHeight] at v
      unfold c
      linarith
  · intro bound
    refine ⟨.output (noSplit b),?_⟩
    intro h _ q
    change cost b g h (noSplit b) ≤ _
    have a : (layer b (noSplit b) 0:ℝ) ≤ (1+ε)*layer b q 0 := by
      have z : (layer b (noSplit b) 0:ℝ) ≤ layer b q 0 := by exact_mod_cast launchMin b q
      nlinarith [mul_nonneg he (Nat.cast_nonneg (α:=ℝ) (layer b q 0))]
    have v : (heightSum b (noSplit b):ℝ) ≤ (1+ε)*heightSum b q :=
      bound.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (floorHeight b q)) (by linarith))
    have d : 0 ≤ (1+ε)*(if 1 < fan b q then g + h.slope * fan b q else 0) := by
      have := h.positive.2.2
      split <;> positivity
    simp only [cost,noCharge,↓reduceIte]
    linarith [mul_le_mul_of_nonneg_left a h.positive.1.le,
      mul_le_mul_of_nonneg_left v h.positive.2.1.le]
end Boundless.Curated.CS_A_ARCH_0053

namespace Boundless.Curated.CS_A_ARCH_0053
open Finset
noncomputable def row (b : Batch) (p : Plan b) : Fin 3 → ℝ :=
  ![layer b p 0, heightSum b p, if 1 < fan b p then (fan b p:ℝ) else 0]

noncomputable def params (h : Hardware) : Fin 3 → ℝ :=
  ![h.launch,h.stream,h.slope]

theorem linearTime (b : Batch) (g : ℝ) (h : Hardware) (p : Plan b) :
    cost b g h p = row b p ⬝ᵥ params h + if 1 < fan b p then g else 0 := by
  simp [cost,row,params,dotProduct,Fin.sum_univ_succ]
  split <;> ring

theorem basisPlans (b : Batch) (g : ℝ) :
    ∃ Q : Fin 3 → Plan b, ∀ h h' : Hardware,
      (∀ i, cost b g h (Q i) = cost b g h' (Q i)) →
      ∀ p, cost b g h p = cost b g h' p := by
  classical
  obtain ⟨S,sub,span,ind⟩ := exists_linearIndependent ℝ (Set.range (row b))
  let := ind.finite
  let := Fintype.ofFinite S
  have hcard : Fintype.card S ≤ Fintype.card (Fin 3) := by
    simpa only [Module.finrank_pi] using ind.fintype_card_le_finrank
  let e : S ↪ Fin 3 := (Function.Embedding.nonempty_of_card_le hcard).some
  have pre (v : S) : ∃ p, row b p = v.val := sub v.property
  choose f hf using pre
  let Q := Function.extend e f (fun _ => noSplit b)
  refine ⟨Q,?_⟩
  intro h h' eq p
  simp only [linearTime,add_left_inj] at eq ⊢
  have mem : row b p ∈ Submodule.span ℝ S := by
    rw [span]
    exact Submodule.subset_span (Set.mem_range_self p)
  generalize row b p = v at mem ⊢
  induction mem using Submodule.span_induction with
  | mem x hx =>
    let v : S := ⟨x,hx⟩
    have z := eq (e v)
    unfold Q at z
    rw [e.injective.extend_apply,hf] at z
    exact z
  | zero => simp
  | add x y _ _ a c => rw [add_dotProduct,add_dotProduct,a,c]
  | smul t x _ a => rw [smul_dotProduct,smul_dotProduct,a]

theorem sameBatchThree (b : Batch) (g ε : ℝ) (hg : 0 < g) (he : 0 ≤ ε) :
    works b g ε 3 Set.univ := by
  classical
  obtain ⟨Q,sep⟩ := basisPlans b g
  let answer (h : Hardware) := fun i => cost b g h (Q i)
  have pick (v : Fin 3 → ℝ) : ∃ p, ∀ h, answer h = v → ∀ q, cost b g h p ≤ cost b g h q := by
    by_cases h : ∃ h, answer h = v
    · obtain ⟨h,eq⟩ := h
      obtain ⟨p,_,best⟩ := exists_min_image univ (cost b g h) ⟨noSplit b,mem_univ _⟩
      refine ⟨p,?_⟩
      intro u hu q
      have z := sep u h (fun i => congrFun (hu.trans eq.symm) i)
      rw [z,z]
      exact best q (mem_univ _)
    exact ⟨noSplit b,fun u hu => (h ⟨u,hu⟩).elim⟩
  choose f hf using pick
  refine ⟨.ask (Q 0) (fun a => .ask (Q 1) (fun c => .ask (Q 2)
    (fun d => .output (f ![a,c,d])))),?_⟩
  intro h _ q
  have eq : answer h = ![answer h 0,answer h 1,answer h 2] := by
    funext i;fin_cases i <;> rfl
  apply le_trans (hf _ h eq q)
  have pos : 0 ≤ cost b g h q := by
    obtain ⟨u,v,w⟩ := h.positive
    unfold cost
    split <;> positivity
  nlinarith
end Boundless.Curated.CS_A_ARCH_0053

namespace Boundless.Curated.CS_A_ARCH_0053
open Finset
def demo : Batch where
  B := 2
  W := 3
  L := ![19,4]
  batchPos := by decide
  widthPos := by decide
  lengthsPos := by decide
  sorted := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

def demoPlan (i : Fin 19) (j : Fin 4) : Plan demo := by
  exact fun t => Fin.cases (motive := fun i : Fin 2 => Fin (demo.L i)) i
    (fun w => Fin.cases (motive := fun z : Fin 1 => Fin (demo.L z.succ)) j
      (fun z => Fin.elim0 z) w) t

def info (p : Plan demo) : ℕ × ℕ × ℕ :=
  (layer demo p 0, heightSum demo p, if 1 < fan demo p then fan demo p else 0)

def center (p : Plan demo) : ℕ :=
  let f := info p
  f.1 + 2*f.2.1 + (if f.2.2 = 0 then 0 else 16+f.2.2)

theorem demoRows :
    info (demoPlan 0 0) = (1,19,0) ∧ info (demoPlan 1 0) = (1,10,2) ∧
    info (demoPlan 4 0) = (2,8,5) ∧ info (demoPlan 2 2) = (2,9,3) := by decide

theorem demoFloor (p : Plan demo) : 39 ≤ center p := by
  have all : ∀ i : Fin 19, ∀ j : Fin 4, 39 ≤ center (demoPlan i j) := by decide
  have eq : p = demoPlan (p (0 : Fin 2)) (p (1 : Fin 2)) := by
    funext i
    change Fin 2 at i
    fin_cases i <;> rfl
  rw [eq];exact all (p (0 : Fin 2)) (p (1 : Fin 2))
noncomputable def slope (p : Plan demo) (x y z : ℝ) : ℝ :=
  let f := info p
  f.1*x + f.2.1*y + f.2.2*z

def good (c : Plan demo → ℝ) (v : ℝ) := ∀ p, 240*v ≤ 241*c p

theorem narrow (x y z u v : ℝ) (huv : 78 ≤ u+v)
    (hp : good (fun p => center p + slope p x y z) u)
    (hm : good (fun p => center p - slope p x y z) v) :
    -1/2 < x ∧ x < 1/2 ∧ -1/2 < y ∧ y < 1/2 ∧ -1/2 < z ∧ z < 1/2 := by
  have bound (p q : Plan demo) (w : center q = 39) (b : center p = 39) :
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
  have a := bound (demoPlan 1 0) (demoPlan 0 0) (by decide) (by decide)
  have b := bound (demoPlan 4 0) (demoPlan 0 0) (by decide) (by decide)
  have c := bound (demoPlan 2 2) (demoPlan 0 0) (by decide) (by decide)
  have h := bound (demoPlan 2 2) (demoPlan 1 0) (by decide) (by decide)
  have j := bound (demoPlan 2 2) (demoPlan 4 0) (by decide) (by decide)
  obtain ⟨d,e,f,g⟩ := demoRows
  simp only [slope,d,e,f,g] at a b c h j
  push_cast at a b c h j
  constructor
  · linarith
  repeat' first | constructor | linarith

structure Query where
  a : ℝ
  b : ℝ
  c : ℝ
  offset : ℝ
  pos : 0 < a

noncomputable def readout (p : Query) (x y z : ℝ) := p.offset + (p.a*x + p.b*y + p.c*z)

theorem blind (p q : Query) :
    ∃ x y z : ℝ, p.a*x+p.b*y+p.c*z = 0 ∧ q.a*x+q.b*y+q.c*z = 0 ∧
      max |x| (max |y| |z|) = 1/2 := by
  let b := p.a*q.b-q.a*p.b
  let c := p.a*q.c-q.a*p.c
  obtain ⟨u,v,h,nz⟩ : ∃ u v : ℝ, b*u+c*v = 0 ∧ (u ≠ 0 ∨ v ≠ 0) := by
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
    have f (a b : ℝ) : max (a/(2*M)) (b/(2*M)) = max a b / (2*M) := by
      rcases le_total a b with t|t
      · rw [max_eq_right t,max_eq_right (div_le_div_of_nonneg_right t d.le)]
      rw [max_eq_left t,max_eq_left (div_le_div_of_nonneg_right t d.le)]
    rw [f,f]
    change M/(2*M) = _
    field_simp


noncomputable def query (p : Plan demo) : Query :=
  ⟨(info p).1,(info p).2.1,(info p).2.2,center p,by
    change (0:ℝ) < layer demo p 0
    have t : 0 < layer demo p 0 := by
      unfold layer
      by_contra! u
      have b := (ceilSpec demo.widthPos _ _).mp u
      have l := single_le_sum (s:=univ) (f:=fun i => if 0*count p i < demo.L i then count p i else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ (0 : Fin 2))
      simp only [zero_mul,demo.lengthsPos,↓reduceIte] at b l
      have z : 0 < count p (0 : Fin 2) := Nat.succ_pos _
      exact z.not_ge (l.trans b)
    exact_mod_cast t⟩

noncomputable def world (s x y z : ℝ) (hs : 0 < s)
    (hx : 0 < 1+x) (hy : 0 < 2+y) (hz : 0 < 1+z) : Hardware :=
  ⟨s*(1+x),s*(2+y),s*(1+z),mul_pos hs hx,mul_pos hs hy,mul_pos hs hz⟩

theorem worldTime (s x y z : ℝ) (hs : 0 < s)
    (hx : 0 < 1+x) (hy : 0 < 2+y) (hz : 0 < 1+z) (p : Plan demo) :
    cost demo (16*s) (world s x y z hs hx hy hz) p =
      s*((center p:ℝ)+slope p x y z) := by
  simp only [cost,world,center,slope,info]
  have algebra (a b f : ℕ) :
      s*(1+x)*a + s*(2+y)*b + (if 1 < f then 16*s+s*(1+z)*f else 0) =
        s*((↑(a+2*b+(if (if 1 < f then f else 0) = 0 then 0 else 16+(if 1 < f then f else 0))) : ℝ)
        + (a*x+b*y+↑(if 1 < f then f else 0)*z)) := by
    by_cases t : 1 < f
    · have ne : f ≠ 0 := by omega
      simp [t,ne]
      ring
    simp [t]
    ring
  exact algebra _ _ _

theorem shrink (g ε s : ℝ) (hs : 0 < s) (he : 240*ε ≤ 1) (hg : 0 < g)
    (h : Hardware) (c : Plan demo → ℝ) (eq : ∀ p, cost demo g h p = s*c p)
    (p : Plan demo) (ok : ∀ q, cost demo g h p ≤ (1+ε)*cost demo g h q) :
    good c (c p) := by
  intro q
  have pos : 0 ≤ cost demo g h q := by
    obtain ⟨a,b,d⟩ := h.positive
    unfold cost
    split <;> positivity
  apply le_of_mul_le_mul_left _ hs
  have t := mul_le_mul_of_nonneg_right he pos
  have k := ok q
  rw [eq] at t
  rw [eq,eq] at k
  linarith

theorem sameBatchLower (g ε : ℝ) (hg : 0 < g) (he : 240*ε ≤ 1) :
    ¬ works demo g ε 2 Set.univ := by
  obtain ⟨s,hs,rfl⟩ : ∃ s : ℝ, 0 < s ∧ g = 16*s := ⟨g/16,by positivity,by ring⟩
  rintro ⟨f,hf⟩
  cases f with
  | ask p next =>
    let u := s*(center p:ℝ)
    obtain ⟨q,out,eq⟩ : ∃ q out, next u = Policy.ask q out := by
      cases next u with
      | ask q out => exact ⟨q,out,rfl⟩
    obtain ⟨x,y,z,b,c,m⟩ := blind (query p) (query q)
    change slope p x y z = 0 at b
    change slope q x y z = 0 at c
    have t : max |x| (max |y| |z|) ≤ 1/2 := m.le
    simp only [max_le_iff,abs_le] at t
    let plus := world s x y z hs (by linarith) (by linarith) (by linarith)
    let minus := world s (-x) (-y) (-z) hs (by linarith) (by linarith) (by linarith)
    have pp (j) : cost demo (16*s) plus j = s*((center j:ℝ)+slope j x y z) :=
      worldTime _ _ _ _ _ _ _ _ _
    have mm (j) : cost demo (16*s) minus j = s*((center j:ℝ)-slope j x y z) := by
      unfold minus
      rw [worldTime]
      unfold slope
      ring
    have agree (h : Hardware) (a : cost demo (16*s) h p = u)
        (d : cost demo (16*s) h q = s*(center q:ℝ)) :
        ∀ j, cost demo (16*s) h (run (16*s) h (out (s*center q))) ≤
          (1+ε)*cost demo (16*s) h j := by
      intro j
      have w := hf h (Set.mem_univ _) j
      simp only [run,a,eq,d] at w
      exact w
    obtain ⟨j,ej⟩ : ∃ j, out (s*center q) = Policy.output j := by
      cases out (s*center q) with
      | output j => exact ⟨j,rfl⟩
    have hp := agree plus (by rw [pp,b,add_zero]) (by rw [pp,c,add_zero])
    have hm := agree minus (by rw [mm,b,sub_zero]) (by rw [mm,c,sub_zero])
    rw [ej] at hp hm
    have a := shrink _ _ _ hs he hg plus _ pp j hp
    have d := shrink _ _ _ hs he hg minus _ mm j hm
    have fl : (39:ℝ) ≤ center j := by exact_mod_cast demoFloor j
    obtain ⟨l,r,k,w,o,i⟩ := narrow x y z _ _ (by linarith) a d
    have bad : max |x| (max |y| |z|) < 1/2 := by
      simp only [max_lt_iff,abs_lt]
      constructor <;> repeat' first | constructor | linarith
    exact m.not_lt bad

theorem onlineAnswer : ZeroRatio ∧ ProbeCount :=
  ⟨zeroSharp,fun b g ε hg he => ⟨sameBatchThree b g ε hg he,finiteTest b g ε⟩,
    fun g ε hg _ he => ⟨demo,sameBatchLower g ε hg he⟩⟩
end Boundless.Curated.CS_A_ARCH_0053

namespace Boundless.Curated.CS_A_ARCH_0053
open Finset

theorem exactVolume (L k N : ℕ) (hk : 0 < k) (h : L ≤ N) :
    (∑ t ∈ range N, if t*k < L then k else 0) = ceilQ L k * k := by
  have u : ceilQ L k ≤ N := (ceilSpec hk _ _).mpr (by nlinarith)
  have sets : (range N).filter (fun t => t*k < L) = range (ceilQ L k) := by
    ext t
    simp only [mem_filter,mem_range]
    have := ceilSpec hk L t
    omega
  rw [← sum_filter,sets,sum_const,card_range,smul_eq_mul]

def above (b : Batch) (p : Plan b) (t : ℕ) :=
  ∑ i, if t*count p i < b.L i then count p i else 0

theorem saturated (b : Batch) (p : Plan b)
    (tight : heightSum b p * b.W ≤ ∑ i,b.L i) :
    (∀ i, ceilQ (b.L i) (count p i) * count p i = b.L i) ∧
    (∀ t, above b p t = layer b p t * b.W) := by
  let N := ∑ i,b.L i
  have item (i) : b.L i ≤ ceilQ (b.L i) (count p i) * count p i :=
    (ceilSpec (show 0 < count p i from Nat.succ_pos _) _ _).mp le_rfl
  have cap (t) : above b p t ≤ layer b p t * b.W :=
    (ceilSpec b.widthPos _ _).mp le_rfl
  have eq : (∑ t ∈ range N, above b p t) =
      ∑ i, ceilQ (b.L i) (count p i) * count p i := by
    unfold above
    rw [sum_comm]
    exact sum_congr rfl fun i _ => exactVolume _ _ _ (Nat.succ_pos _)
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  unfold heightSum at tight
  rw [sum_mul] at tight
  have v := sum_le_sum (s:=univ) fun i _ => item i
  have w := sum_le_sum (s:=range N) fun t _ => cap t
  change (∑ t ∈ range N,layer b p t*b.W) ≤ N at tight
  change N ≤ _ at v
  constructor
  · intro i
    by_contra ne
    have z := sum_lt_sum (s:=univ) (fun j _ => item j)
      ⟨i,mem_univ _,lt_of_le_of_ne (item i) (Ne.symm ne)⟩
    exact z.not_ge (eq ▸ w.trans tight)
  intro t
  by_cases ht : t ∈ range N
  · by_contra ne
    have z := sum_lt_sum (s:=range N) (fun j _ => cap j)
      ⟨t,ht,lt_of_le_of_ne (cap t) ne⟩
    rw [eq] at z
    exact z.not_ge (tight.trans v)
  have ge : N ≤ t := le_of_not_gt (fun h => ht (mem_range.mpr h))
  have zero : above b p t = 0 := by
    apply sum_eq_zero
    intro i _
    have h : b.L i ≤ N := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h' : 1 ≤ count p i := Nat.succ_pos _
    have z : ¬ t*count p i < b.L i := by nlinarith
    simp [z]
  change above b p t = ceilQ (above b p t) b.W * b.W
  rw [zero,Nat.eq_zero_of_le_zero ((ceilSpec b.widthPos 0 0).mpr (by simp)),zero_mul]

def blocksAt (b : Batch) (p : Plan b) (t : ℕ) :=
  ∑ i, if ceilQ (b.L i) (count p i) = t+1 then count p i else 0

theorem fullBins (b : Batch) (p : Plan b)
    (tight : heightSum b p * b.W ≤ ∑ i,b.L i) (t : ℕ) :
    b.W ∣ blocksAt b p t := by
  have eq : blocksAt b p t + above b p (t+1) = above b p t := by
    unfold blocksAt above
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have pos : 0 < count p i := Nat.succ_pos _
    have a := ceilSpec pos (b.L i) t
    have d := ceilSpec pos (b.L i) (t+1)
    split_ifs <;> omega
  rw [(saturated b p tight).2,(saturated b p tight).2] at eq
  exact (Nat.dvd_add_iff_left (dvd_mul_left b.W (layer b p (t+1)))).mpr
    (eq.symm ▸ dvd_mul_left b.W (layer b p t))

theorem deadlineForces (b : Batch) (p : Plan b) (K H m : ℕ)
    (vol : ∑ i,b.L i = H*b.W)
    (bound : cost b 1 ⟨K+2,((m:ℝ)+2)*(K+2),1,by
      exact ⟨by positivity,by positivity,one_pos⟩⟩ p ≤
      ((m:ℝ)+2)*(K+2)*H + (m+1:ℝ)*(K+2)+K+1) :
    heightSum b p = H ∧ layer b p 0 ≤ m+1 := by
  have lo := (ceilSpec b.widthPos _ _).mp (floorHeight b p)
  rw [vol] at lo
  have hlo := Nat.le_of_mul_le_mul_right lo b.widthPos
  have non : 0 ≤ (if 1 < fan b p then (1:ℝ)+1*fan b p else 0) := by split <;> positivity
  simp only [cost] at bound
  have hhi : heightSum b p ≤ H := by
    by_contra! bad
    have a : (H:ℝ)+1 ≤ heightSum b p := by exact_mod_cast bad
    have u := mul_le_mul_of_nonneg_left a (show 0 ≤ ((m:ℝ)+2)*(K+2) by positivity)
    have v : 0 ≤ ((K:ℝ)+2)*layer b p 0 := by positivity
    linarith
  have eq := le_antisymm hhi hlo
  refine ⟨eq,?_⟩
  rw [eq] at bound
  by_contra! bad
  have a : (m:ℝ)+1+1 ≤ layer b p 0 := by exact_mod_cast bad
  linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ (K:ℝ)+2 by positivity)]

theorem anchorCount {m W : ℕ} (p r : Fin (m+1) → ℕ)
    (large : ∀ i, W < p i * r i)
    (load : Fin (m+1) → ℕ) (spare : ℕ)
    (full : ∀ i, W ∣ load i)
    (missing : ∑ i, (if load i = 0 then p i * r i else 0) ≤ spare)
    (cap : (∑ i,load i) + spare ≤ (m+1)*W) :
    spare = 0 ∧ ∀ i, load i = W := by
  let f := fun i => if load i = 0 then p i*r i else 0
  have floorLoad (i) : W ≤ load i + f i := by
    unfold f
    split
    · exact (large i).le.trans (Nat.le_add_left _ _)
    next h => simpa using Nat.le_of_dvd (Nat.pos_of_ne_zero h) (full i)
  have le : (∑ i,(load i + f i)) ≤ ∑ _ : Fin (m+1),W := by
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact (Nat.add_le_add_left missing _).trans cap
  have eq (i) : load i = W := by
    have same : W = load i + f i := by
      by_contra ne
      exact (sum_lt_sum (s:=univ) (fun j _ => floorLoad j)
        ⟨i,mem_univ _,lt_of_le_of_ne (floorLoad i) ne⟩).not_ge le
    unfold f at same
    split at same
    · have := large i;omega
    omega
  simp only [eq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at cap
  exact ⟨by omega,eq⟩
end Boundless.Curated.CS_A_ARCH_0053
namespace Boundless.Curated.CS_A_ARCH_0053
open Finset
variable {I : Type} [Fintype I]

def bucket (f w : I → ℕ) (h : ℕ) := ∑ i ∈ univ.filter (fun i => f i = h),w i

theorem fillAll (P : Finset ℕ) (f w : I → ℕ) (W : ℕ) (pos : ∀ i, 0 < w i)
    (lo : ∀ h ∈ P, W ≤ bucket f w h) (cap : ∑ i,w i ≤ P.card*W) :
    (∀ h ∈ P, bucket f w h = W) ∧ ∀ i, f i ∈ P := by
  have total : ∑ h ∈ P, bucket f w h = ∑ i, if f i ∈ P then w i else 0 := by
    simp only [bucket,sum_filter]
    rw [sum_comm]
    simp [sum_ite_eq]
  have bound (i) (_ : i ∈ (univ : Finset I)) : (if f i ∈ P then w i else 0) ≤ w i := by
    split <;> simp
  have a := sum_le_sum bound
  have b := sum_le_sum lo
  have u : (∑ _ ∈ P,W) = P.card*W := by simp
  have eq : ∑ _ ∈ P,W = ∑ h ∈ P,bucket f w h :=
    le_antisymm b (by rw [total,u];exact a.trans cap)
  refine ⟨fun h hh => ((sum_eq_sum_iff_of_le lo).mp eq h hh).symm,?_⟩
  intro i
  have c := (sum_eq_sum_iff_of_le bound).mp
    (le_antisymm a (by rw [← total,← eq,u];exact cap)) i (mem_univ i)
  by_contra no
  simp [no] at c
  have := pos i
  omega

def ExactBins (b : Batch) (P : Finset ℕ) : Prop :=
  ∃ f : Fin b.B → ℕ, (∀ i, f i ∈ P ∧ f i ∣ b.L i) ∧ ∀ h ∈ P, bucket f b.L h = h*b.W

theorem forcedBins (b : Batch) (P : Finset ℕ) (prime : ∀ h ∈ P,Nat.Prime h)
    (anchors : ∀ h ∈ P, b.W < bucket b.L (fun _ => h) h)
    (p : Plan b) (tight : heightSum b p * b.W ≤ ∑ i,b.L i)
    (cap : layer b p 0 ≤ P.card) : ExactBins b P := by
  let a := fun i => ceilQ (b.L i) (count p i)
  let load := bucket a (count p)
  have div (i) : a i ∣ b.L i := ⟨count p i,((saturated b p tight).1 i).symm⟩
  have regular (h) (hh : h ∈ P) : b.W ∣ load h := by
    have pos := (prime h hh).pos
    have z : h-1+1 = h := by omega
    have r := fullBins b p tight (h-1)
    simp only [blocksAt,z] at r
    simpa only [load,bucket,sum_filter,a] using r
  let f := fun i => if a i = 1 ∧ load (b.L i) = 0 then b.L i else a i
  have redirected (h) (hh : h ∈ P) (zero : load h = 0) :
      b.W < bucket f (count p) h := by
    apply lt_of_lt_of_le (anchors h hh)
    simp only [bucket,sum_filter]
    apply sum_le_sum
    intro i _
    by_cases eq : b.L i = h
    · have ai : a i = 1 := by
        rcases (Nat.dvd_prime (prime h hh)).mp (eq ▸ div i : a i ∣ h) with v|v
        · exact v
        have le : count p i ≤ load h :=
          single_le_sum (f:=count p) (fun _ _ => Nat.zero_le _)
            (mem_filter.mpr ⟨mem_univ _,v⟩)
        have pos : 0 < count p i := Nat.succ_pos _
        omega
      have t : a i * count p i = b.L i := (saturated b p tight).1 i
      rw [ai,one_mul,eq] at t
      simp [f,ai,eq,zero,t]
    simp [eq]
  have lower (h) (hh : h ∈ P) : load h ≤ bucket f (count p) h := by
    unfold load bucket
    apply sum_le_sum_of_subset
    intro i hi
    have x := (mem_filter.mp hi).2
    have y := (prime h hh).one_lt
    simp [f,x,show h ≠ 1 by omega]
  have lo (h) (hh : h ∈ P) : b.W ≤ bucket f (count p) h := by
    by_cases z : load h = 0
    · exact (redirected h hh z).le
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero z) (regular h hh)).trans (lower h hh)
  have limit : ∑ i,count p i ≤ P.card*b.W := by
    apply (ceilSpec b.widthPos _ _).mp
    simpa only [layer,zero_mul,b.lengthsPos,↓reduceIte] using cap
  obtain ⟨full,mem⟩ := fillAll P f (count p) b.W (fun _ => Nat.succ_pos _) lo limit
  have nonzero (h) (hh : h ∈ P) : load h ≠ 0 :=
    fun z => (redirected h hh z).ne (full h hh).symm
  have same : f = a := by
    funext i
    have t := mem i
    unfold f at t ⊢
    split <;> rename_i c
    · simp only [c] at t
      exact (nonzero _ t c.2).elim
    rfl
  rw [same] at full mem
  refine ⟨a,fun i => ⟨mem i,div i⟩,?_⟩
  intro h hh
  rw [← full h hh]
  unfold bucket
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact ((saturated b p tight).1 i).symm

theorem fromBins (b : Batch) (P : Finset ℕ) (prime : ∀ h ∈ P,Nat.Prime h)
    (bins : ExactBins b P) :
    ∃ p : Plan b, heightSum b p ≤ ∑ h ∈ P,h ∧ layer b p 0 ≤ P.card := by
  obtain ⟨f,valid,full⟩ := bins
  have pos (i) := (prime _ (valid i).1).pos
  have mul (i) : f i * (b.L i / f i) = b.L i := Nat.mul_div_cancel' (valid i).2
  have kp (i) : 1 ≤ b.L i / f i := Nat.div_pos (Nat.le_of_dvd (b.lengthsPos i) (valid i).2) (pos i)
  let p : Plan b := fun i => ⟨b.L i/f i-1,by
    have := kp i
    have := Nat.div_le_self (b.L i) (f i)
    omega⟩
  have cm (i) : f i * count p i = b.L i := by
    unfold count p
    simp only [Nat.sub_add_cancel (kp i),mul]
  have slot (h) (hh : h ∈ P) : bucket f (count p) h = b.W := by
    apply Nat.eq_of_mul_eq_mul_left (prime h hh).pos
    rw [← full h hh]
    unfold bucket
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [← (mem_filter.mp hi).2];exact cm i
  have bound (t : ℕ) : layer b p t ≤ (P.filter fun h => t < h).card := by
    apply (ceilSpec b.widthPos _ _).mpr
    apply le_of_eq
    have h (i) : t * count p i < b.L i ↔ t < f i := by
      have u : 0 < count p i := Nat.succ_pos _
      exact (cm i) ▸ (Nat.mul_lt_mul_right u : t * count p i < f i * count p i ↔ t < f i)
    calc
      _ = ∑ i, if t < f i then count p i else 0 := by simp only [h]
      _ = ∑ j ∈ P.filter (fun j => t < j),bucket f (count p) j := by
        unfold bucket
        simp only [sum_filter (fun i => f i = _) (count p)]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        simp [sum_ite_eq,(valid i).1]
      _ = (P.filter fun j => t < j).card * b.W := by
        rw [sum_congr rfl (g:=fun _ => b.W) (fun j hj => slot j (mem_filter.mp hj).1)]
        simp
  refine ⟨p,?_,(bound 0).trans (card_filter_le _ _)⟩
  unfold heightSum
  apply le_trans (sum_le_sum fun t _ => bound t)
  have z (t : ℕ) : (P.filter fun j => t < j).card = ∑ j ∈ P, if t < j then 1 else 0 := by simp
  simp only [z]
  rw [sum_comm]
  apply sum_le_sum
  intro h _
  rw [sum_boole,Nat.cast_id]
  exact le_trans (card_le_card (show _ ⊆ range h from fun _ u =>
    mem_range.mpr (mem_filter.mp u).2)) (card_range h).le

theorem scheduleIff (b : Batch) (P : Finset ℕ) (prime : ∀ h ∈ P,Nat.Prime h)
    (anchors : ∀ h ∈ P, b.W < bucket b.L (fun _ => h) h)
    (K m : ℕ) (kmax : ∀ i, b.L i ≤ K) (size : P.card = m+1)
    (vol : ∑ i,b.L i = (∑ h ∈ P,h)*b.W) :
    (∃ p : Plan b, cost b 1 ⟨K+2,((m:ℝ)+2)*(K+2),1,by
      exact ⟨by positivity,by positivity,one_pos⟩⟩ p ≤
      ((m:ℝ)+2)*(K+2)*(∑ h ∈ P,h : ℕ) + (m+1:ℝ)*(K+2)+K+1) ↔ ExactBins b P := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨height,cap⟩ := deadlineForces b p K _ m vol h
    exact forcedBins b P prime anchors p (by rw [height,vol]) (by rwa [size])
  intro bins
  obtain ⟨p,height,cap⟩ := fromBins b P prime bins
  rw [size] at cap
  have u : fan b p ≤ K := Finset.sup_le fun i _ => (p i).isLt.trans_le (kmax i)
  have d : (if 1 < fan b p then (1:ℝ)+1*fan b p else 0) ≤ (K:ℝ)+1 := by
    have z : (fan b p:ℝ) ≤ K := by exact_mod_cast u
    split <;> linarith
  refine ⟨p,?_⟩
  simp only [cost]
  have a : (layer b p 0:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast cap
  have t : (heightSum b p:ℝ) ≤ (↑(∑ h ∈ P,h : ℕ):ℝ) := by exact_mod_cast height
  linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ (K:ℝ)+2 by positivity),
    mul_le_mul_of_nonneg_left t (show 0 ≤ ((m:ℝ)+2)*(K+2) by positivity)]
end Boundless.Curated.CS_A_ARCH_0053
namespace Boundless.Curated.CS_A_ARCH_0053
open Finset
variable {V A : Type} [Fintype V] [Fintype A]

def covers (D : Finset ℕ) (E : ℕ → Finset V) : Prop :=
  ∃ f : V → ℕ, (∀ v, f v ∈ D) ∧ ∀ h ∈ D,
    (univ.filter fun v => f v = h) = E h ∨ (univ.filter fun v => f v = h) = ∅

def mass (E : ℕ → Finset V) (w : V → ℕ) (h : ℕ) := ∑ i ∈ E h,w i

omit [Fintype V] in
theorem allOrNone (w : V → ℕ) (pos : ∀ v, 0 < w v)
    (S T : Finset V) (sub : S ⊆ T)
    (h : (∑ v ∈ S,w v) = ∑ v ∈ T,w v ∨ (∑ v ∈ S,w v) = 0) :
    S = T ∨ S = ∅ := by
  classical
  rcases h with h|h
  · left
    have a := sum_sdiff (f:=w) sub
    apply Subset.antisymm sub
    intro v hv
    by_contra no
    have z := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _)
      (show v ∈ T \ S from mem_sdiff.mpr ⟨hv,no⟩)
    have := pos v
    omega
  right
  apply eq_empty_of_forall_notMem
  intro v hv
  have z := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hv
  have := pos v
  omega

theorem binCover (b : Batch) (D : Finset ℕ) (out : 3 ∉ D)
    (E : ℕ → Finset V) (w : V → ℕ) (a : A → ℕ)
    (e : (V ⊕ (↥D ⊕ A)) ≃ Fin b.B)
    (vl : ∀ v, b.L (e (.inl v)) = w v)
    (dl : ∀ j, b.L (e (.inr (.inl j))) = mass E w j.val)
    (al : ∀ i, b.L (e (.inr (.inr i))) = a i)
    (prime : ∀ h ∈ insert 3 D, Nat.Prime h)
    (anchor : ∀ i, a i ∈ insert 3 D)
    (element : ∀ v, ¬ 3 ∣ w v)
    (inc : ∀ v, ∀ h ∈ D, h ∣ w v ↔ v ∈ E h)
    (dummy : ∀ j ∈ D, 3 ∣ mass E w j ∧ ∀ h ∈ D, h ∣ mass E w j ↔ h = j)
    (space : ∀ h ∈ D, bucket a a h + mass E w h = h*b.W)
    (sink : bucket a a 3 + (∑ v,w v) = 3*b.W) :
    ExactBins b (insert 3 D) ↔ covers D E := by
  classical
  let P := insert 3 D
  have wp (v) : 0 < w v := by rw [← vl];exact b.lengthsPos _
  have ne (j : ↥D) : j.val ≠ 3 := fun h => out (h ▸ j.property)
  have split (u : Fin b.B → ℕ)
      (f : V → ℕ) (d : ↥D → ℕ)
      (fv : ∀ v, u (e (.inl v)) = f v)
      (fd : ∀ j, u (e (.inr (.inl j))) = d j)
      (fa : ∀ i, u (e (.inr (.inr i))) = a i) (h : ℕ) :
      bucket u b.L h = bucket f w h + (bucket d (fun j => mass E w j.val) h + bucket a a h) := by
    simp only [bucket,sum_filter]
    rw [← Equiv.sum_comp e,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [fv,fd,fa,vl,dl,al]
  have localSum (d : ↥D → ℕ) (legal : ∀ j,d j = 3 ∨ d j = j.val) (j : ↥D) :
      bucket d (fun i => mass E w i.val) j.val =
      if d j = j.val then mass E w j.val else 0 := by
    unfold bucket
    rw [sum_filter,sum_eq_single_of_mem j (mem_univ _)]
    intro i _ hij
    have aux : d i ≠ j.val := by
      rcases legal i with h|h
      · exact h ▸ (ne j).symm
      rw [h]
      exact fun eq => hij (Subtype.ext eq)
    simp [aux]
  constructor
  · rintro ⟨u,valid,full⟩
    let f := fun v => u (e (.inl v))
    let d := fun j => u (e (.inr (.inl j)))
    have fs (v) : f v ∈ D ∧ f v ∣ w v := by
      have z := valid (e (.inl v))
      rw [vl] at z
      exact ⟨(mem_insert.mp z.1).resolve_left (fun t => element v (t ▸ z.2)),z.2⟩
    have ds (j : ↥D) : d j = 3 ∨ d j = j.val := by
      have z := valid (e (.inr (.inl j)))
      rw [dl] at z
      exact (mem_insert.mp z.1).imp_right fun h => ((dummy _ j.property).2 _ h).mp z.2
    have fa (i) : u (e (.inr (.inr i))) = a i := by
      have z := valid (e (.inr (.inr i)))
      rw [al] at z
      exact ((Nat.dvd_prime (prime _ (anchor i))).mp z.2).resolve_left
        (prime _ z.1).one_lt.ne'
    refine ⟨f,fun v => (fs v).1,?_⟩
    intro h hh
    apply allOrNone w wp
    · intro v hv
      have hv' : f v = h := (mem_filter.mp hv).2
      exact (inc v h hh).mp (hv' ▸ (fs v).2)
    have z := full h (mem_insert_of_mem hh)
    rw [split u f d (fun _ => rfl) (fun _ => rfl) fa,localSum d ds ⟨h,hh⟩] at z
    have t := space h hh
    change bucket f w h = mass E w h ∨ bucket f w h = 0
    change bucket f w h + ((if d ⟨h,hh⟩ = h then mass E w h else 0) + bucket a a h) = h*b.W at z
    split at z
    · right;omega
    · left;omega
  · rintro ⟨f,mem,cover⟩
    let F := fun h => univ.filter fun v => f v = h
    let d := fun j : ↥D => if F j.val = E j.val then 3 else j.val
    let u := fun i : Fin b.B => Sum.elim f (Sum.elim d a) (e.symm i)
    have fv (v) : u (e (.inl v)) = f v := by simp [u]
    have fd (j) : u (e (.inr (.inl j))) = d j := by simp [u]
    have fa (i) : u (e (.inr (.inr i))) = a i := by simp [u]
    have legal (j) : d j = 3 ∨ d j = j.val := by unfold d;split <;> simp
    have rest (j : ↥D) (q : F j.val ≠ E j.val) : F j.val = ∅ :=
      (cover _ j.property).resolve_left q
    refine ⟨u,?_,?_⟩
    · intro i
      obtain ⟨v,rfl⟩ := e.surjective i
      rcases v with v|j|i
      · rw [fv,vl]
        have h : v ∈ F (f v) := mem_filter.mpr ⟨mem_univ _,rfl⟩
        have eq : F (f v) = E (f v) := (cover _ (mem v)).resolve_right
          (fun t => (notMem_empty v) (t ▸ h))
        rw [eq] at h
        exact ⟨mem_insert_of_mem (mem v),(inc v _ (mem v)).mpr h⟩
      · rw [fd,dl]
        rcases legal j with t|t
        · rw [t]
          exact ⟨mem_insert_self _ _,(dummy _ j.property).1⟩
        rw [t]
        exact ⟨mem_insert_of_mem j.property,((dummy _ j.property).2 _ j.property).mpr rfl⟩
      rw [fa,al]
      exact ⟨anchor i,dvd_refl _⟩
    intro h hh
    rw [split u f d fv fd fa]
    rcases mem_insert.mp hh with rfl|hD
    · have z : bucket f w 3 = 0 := by
        apply sum_eq_zero
        intro v hv
        have t : f v = 3 := (mem_filter.mp hv).2
        exact (out (t ▸ mem v)).elim
      have total : bucket d (fun j => mass E w j.val) 3 = ∑ v,w v := by
        have t : (∑ v,w v) = ∑ j : ↥D, bucket f w j.val := by
          rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=D) (g:=f) (fun v _ => mem v) w]
          exact (sum_attach D (bucket f w)).symm
        rw [t]
        unfold bucket
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        change (if d j = 3 then mass E w j.val else 0) = ∑ v ∈ F j.val,w v
        by_cases h : F j.val = E j.val
        · simp [d,h,mass]
        rw [rest j h]
        simp [d,h,ne j]
      rw [z,total]
      omega
    let j : ↥D := ⟨h,hD⟩
    rw [localSum d legal j]
    have t := space h hD
    by_cases ht : F h = E h
    · have mt : bucket f w h = mass E w h := congrArg (fun s => ∑ v ∈ s,w v) ht
      have dj : d j ≠ h := by simp [d,j,ht,(ne j).symm]
      change bucket f w h + ((if d j = h then mass E w h else 0) + bucket a a h) = _
      simp only [mt,dj,↓reduceIte]
      omega
    have mt : bucket f w h = 0 := by
      change ∑ v ∈ F h,w v = _
      rw [rest j ht];simp
    have dj : d j = h := by simp [d,j,ht]
    change bucket f w h + ((if d j = h then mass E w h else 0) + bucket a a h) = _
    simp only [mt,dj,↓reduceIte]
    omega
theorem coverSchedule (b : Batch) (D : Finset ℕ) (out : 3 ∉ D)
    (E : ℕ → Finset V) (w : V → ℕ) (a : A → ℕ)
    (e : (V ⊕ (↥D ⊕ A)) ≃ Fin b.B)
    (vl : ∀ v, b.L (e (.inl v)) = w v)
    (dl : ∀ j, b.L (e (.inr (.inl j))) = mass E w j.val)
    (al : ∀ i, b.L (e (.inr (.inr i))) = a i)
    (prime : ∀ h ∈ insert 3 D, Nat.Prime h)
    (anchor : ∀ i, a i ∈ insert 3 D)
    (element : ∀ v, ¬ 3 ∣ w v)
    (inc : ∀ v, ∀ h ∈ D, h ∣ w v ↔ v ∈ E h)
    (dummy : ∀ j ∈ D, 3 ∣ mass E w j ∧ ∀ h ∈ D, h ∣ mass E w j ↔ h = j)
    (space : ∀ h ∈ D, bucket a a h + mass E w h = h*b.W)
    (sink : bucket a a 3 + (∑ v,w v) = 3*b.W)
    (many : ∀ h ∈ insert 3 D, b.W < bucket a a h)
    (K : ℕ) (kmax : ∀ i, b.L i ≤ K) :
    (∃ p : Plan b, cost b 1 ⟨K+2,((D.card:ℝ)+2)*(K+2),1,by
      exact ⟨by positivity,by positivity,one_pos⟩⟩ p ≤
      ((D.card:ℝ)+2)*(K+2)*(∑ h ∈ (insert 3 D),h : ℕ) + (D.card+1:ℝ)*(K+2)+K+1) ↔ covers D E := by
  have anchors (h) (hh : h ∈ insert 3 D) : b.W < bucket b.L (fun _ => h) h := by
    apply lt_of_lt_of_le (many h hh)
    simp only [bucket,sum_filter]
    rw [← Equiv.sum_comp e,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [al]
    apply le_trans _ (Nat.le_add_left _ _)
    apply le_trans _ (Nat.le_add_left _ _)
    apply sum_le_sum
    intro i _
    by_cases hi : a i = h <;> simp [hi]
  have total : (∑ h ∈ insert 3 D,bucket a a h) = ∑ i,a i :=
    sum_fiberwise_of_maps_to (g:=a) (fun i _ => anchor i) a
  have du : (∑ j : ↥D,mass E w j.val) = ∑ j ∈ D,mass E w j := sum_attach D (mass E w)
  have z := sum_congr (rfl : D = D) space
  rw [sum_add_distrib,← sum_mul] at z
  rw [sum_insert out] at total
  have vol : (∑ i,b.L i) = (∑ h ∈ insert 3 D,h)*b.W := by
    rw [← Equiv.sum_comp e,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [vl,dl,al,du]
    rw [sum_insert out,add_mul]
    omega
  exact (scheduleIff b (insert 3 D) prime anchors K D.card kmax (card_insert_of_notMem out) vol).trans
    (binCover b D out E w a e vl dl al prime anchor element inc dummy space sink)
end Boundless.Curated.CS_A_ARCH_0053

namespace Boundless.Curated.CS_A_ARCH_0053
open Finset

theorem avoidProd (p : ℕ) (hp : Nat.Prime p) (J : Finset ℕ)
    (pr : ∀ j ∈ J,Nat.Prime j) (no : p ∉ J) : ¬ p ∣ ∏ j ∈ J,j := by
  induction J using Finset.induction_on with
  | empty => simpa using hp.ne_one
  | @insert j S hj ih =>
    rw [prod_insert hj,hp.dvd_mul]
    simp only [mem_insert,not_or] at no
    exact not_or.mpr ⟨fun h => no.1 (((Nat.dvd_prime (pr j (mem_insert_self _ _))).mp h).resolve_left
      hp.ne_one),ih (fun i hi => pr i (mem_insert_of_mem hi)) no.2⟩

theorem oneBad {F c p z N : ℕ} (prime : Nat.Prime p) (big : N < p)
    (gt : 3 < p) (no : ¬ p ∣ F) :
    ((range (N+1)).filter fun t => p ∣ F*(c+3*t)+z).card ≤ 1 := by
  have aux (i j : ℕ) (a : p ∣ F*(c+3*i)+z) (b : p ∣ F*(c+3*j)+z)
      (u : i < N+1) : i ≤ j := by
    by_contra! lt
    have d := Nat.dvd_sub a b
    rw [Nat.add_sub_add_right,← Nat.mul_sub,Nat.add_sub_add_left,← Nat.mul_sub] at d
    have e := (prime.dvd_mul.mp d).resolve_left no
    have f := (prime.dvd_mul.mp e).resolve_left
      (show ¬p ∣ 3 from fun h => gt.not_ge (Nat.le_of_dvd (by decide) h))
    have := Nat.le_of_dvd (by omega : 0 < i-j) f
    omega
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨d,e⟩ := mem_filter.mp hj
  exact le_antisymm (aux i j b e (mem_range.mp a)) (aux j i e b (mem_range.mp d))

theorem nextWeight {D J : Finset ℕ} {H : ℕ} (pos : 0 < H)
    (pr : ∀ p ∈ D, Nat.Prime p ∧ 3 < p ∧ 4*D.card < p ∧ p ≤ H)
    (sub : J ⊆ D) (small : J.card ≤ 3) (old : ℕ → ℕ) :
    ∃ w : ℕ, w % 3 = 1 ∧ w ≤ H^3*(2+12*D.card) ∧
      (∀ p ∈ J,p ∣ w) ∧ (∀ p ∈ D, p ∉ J → ¬ p ∣ w ∧ ∀ j ∈ J, ¬ p ∣ w + old j) := by
  let F := ∏ j ∈ J,j
  have prime (j) (hj : j ∈ J) := (pr j (sub hj)).1
  have no : ¬3 ∣ F := avoidProd 3 Nat.prime_three J prime
    (fun h => (lt_irrefl 3) (pr 3 (sub h)).2.1)
  obtain ⟨c,hc,modc⟩ : ∃ c : ℕ, c ≤ 2 ∧ F*c % 3 = 1 := by
    by_cases h : F%3 = 1
    · exact ⟨1,by decide,by simpa using h⟩
    exact ⟨2,by decide,by omega⟩
  let checks := (D \ J) ×ˢ (insert 0 (J.image old))
  let bad := fun q : ℕ × ℕ =>
    (range (4*D.card+1)).filter fun t => q.1 ∣ F*(c+3*t)+q.2
  have bound (q) (hq : q ∈ checks) : (bad q).card ≤ 1 := by
    obtain ⟨hd,hj⟩ := mem_sdiff.mp (mem_product.mp hq).1
    obtain ⟨p,g,b,_⟩ := pr _ hd
    exact oneBad p b g (avoidProd _ p J prime hj)
  have size : checks.card ≤ 4*D.card := by
    unfold checks
    rw [card_product,mul_comm]
    apply Nat.mul_le_mul _ (card_le_card sdiff_subset)
    have a := card_insert_le 0 (J.image old)
    have b : (J.image old).card ≤ J.card := card_image_le
    omega
  have room : (checks.biUnion bad).card < (range (4*D.card+1)).card := by
    rw [card_range]
    have h := card_biUnion_le.trans (sum_le_sum bound)
    simp only [sum_const,smul_eq_mul,mul_one] at h
    omega
  obtain ⟨t,ht,ok⟩ := exists_mem_notMem_of_card_lt_card room
  have good (p) (hp : p ∈ D) (nj : p ∉ J) (z) (hz : z ∈ insert 0 (J.image old)) :
      ¬ p ∣ F*(c+3*t)+z := fun h => ok (mem_biUnion.mpr
        ⟨(p,z),mem_product.mpr ⟨mem_sdiff.mpr ⟨hp,nj⟩,hz⟩,mem_filter.mpr ⟨ht,h⟩⟩)
  refine ⟨F*(c+3*t),?_,?_,fun p hp => dvd_mul_of_dvd_left (dvd_prod_of_mem (fun i => i) hp) _,?_⟩
  · rw [mul_add,← mul_assoc,mul_comm F 3,mul_assoc,Nat.add_mul_mod_self_left]
    exact modc
  · apply Nat.mul_le_mul
    · have h := prod_le_prod (s:=J) fun j hj => (pr j (sub hj)).2.2.2
      rw [prod_const] at h
      exact h.trans (Nat.pow_le_pow_right pos small)
    have := mem_range.mp ht
    omega
  intro p hp nj
  exact ⟨by simpa using good p hp nj 0 (mem_insert_self _ _),
    fun j hj => good p hp nj _ (mem_insert_of_mem (mem_image_of_mem old hj))⟩

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem buildWeights (D : Finset ℕ) (E : ℕ → Finset V) {H : ℕ} (pos : 0 < H)
    (pr : ∀ p ∈ D, Nat.Prime p ∧ 3 < p ∧ 4*D.card < p ∧ p ≤ H)
    (diff : ∀ j ∈ D, ∀ p ∈ D, j ≠ p → ∃ v ∈ E j, v ∉ E p)
    (degree : ∀ v, (D.filter fun j => v ∈ E j).card ≤ 3)
    (S : Finset V) :
    ∃ w : V → ℕ, (∀ v ∉ S,w v = 0) ∧
      (∀ v ∈ S, w v % 3 = 1 ∧ w v ≤ H^3*(2+12*D.card) ∧
        ∀ p ∈ D, p ∣ w v ↔ v ∈ E p) ∧
      ∀ j ∈ D, ∀ p ∈ D, j ≠ p → (∀ v ∈ E j, v ∉ E p → v ∈ S) →
        ¬ p ∣ mass E w j := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,by simp,by simp,?_⟩
    intro j hj p hp ne done
    obtain ⟨v,a,b⟩ := diff j hj p hp ne
    exact (notMem_empty v (done v a b)).elim
  | @insert v S no ih =>
    obtain ⟨w,zero,valid,old⟩ := ih
    let J := D.filter fun j => v ∈ E j
    obtain ⟨a,moda,small,yes,avoid⟩ := nextWeight pos pr
      (show J ⊆ D from filter_subset _ _) (degree v) (mass E w)
    let u := fun i => (if i = v then a else 0) + w i
    have same (i) (h : i ≠ v) : u i = w i := by simp [u,h]
    have step (j : ℕ) : mass E u j = (if v ∈ E j then a else 0) + mass E w j := by
      simp only [mass,u,sum_add_distrib,sum_ite_eq']
    refine ⟨u,?_,?_,?_⟩
    · intro i h
      simp only [mem_insert,not_or] at h
      rw [same i h.1,zero i h.2]
    · intro i hi
      rcases mem_insert.mp hi with rfl|hs
      · have h : u i = a := by simp [u,zero i no]
        rw [h]
        refine ⟨moda,small,?_⟩
        intro p hp
        exact ⟨fun d => by
          by_contra m
          exact (avoid p hp (fun z => m (mem_filter.mp z).2)).1 d,
          fun t => yes p (mem_filter.mpr ⟨hp,t⟩)⟩
      rw [same i (by rintro rfl;contradiction)]
      exact valid i hs
    intro j hj p hp ne done
    rw [step]
    by_cases aE : v ∈ E j ∧ v ∉ E p
    · simp only [aE.1,↓reduceIte]
      exact (avoid p hp (fun z => aE.2 (mem_filter.mp z).2)).2 j (mem_filter.mpr ⟨hj,aE.1⟩)
    have prev := old j hj p hp ne (fun i h ni =>
      (mem_insert.mp (done i h ni)).resolve_left (by rintro rfl;exact aE ⟨h,ni⟩))
    by_cases t : v ∈ E j
    · simp only [t,↓reduceIte]
      have dv := yes p (mem_filter.mpr ⟨hp,by by_contra z;exact aE ⟨t,z⟩⟩)
      exact fun d => prev ((Nat.dvd_add_iff_right dv).mpr d)
    simpa [t] using prev

theorem primeWeights (D : Finset ℕ) (E : ℕ → Finset V) {H : ℕ} (pos : 0 < H)
    (pr : ∀ p ∈ D, Nat.Prime p ∧ 3 < p ∧ 4*D.card < p ∧ p ≤ H)
    (triples : ∀ j ∈ D, (E j).card = 3)
    (distinct : Set.InjOn E (D : Set ℕ))
    (degree : ∀ v, (D.filter fun j => v ∈ E j).card ≤ 3)
    (total : 3 ∣ Fintype.card V) :
    ∃ w : V → ℕ, (∀ v, 0 < w v ∧ w v ≤ H^3*(2+12*D.card)) ∧
      (∀ v, ¬3 ∣ w v) ∧ (∀ v, ∀ h ∈ D, h ∣ w v ↔ v ∈ E h) ∧
      (∀ j ∈ D, 3 ∣ mass E w j ∧ ∀ h ∈ D, h ∣ mass E w j ↔ h = j) ∧
      3 ∣ ∑ v,w v := by
  classical
  have diff (j) (hj : j ∈ D) (p) (hp : p ∈ D) (ne : j ≠ p) : ∃ v ∈ E j, v ∉ E p := by
    by_contra! sub
    exact ne (distinct hj hp (eq_of_subset_of_card_le (fun i hi => sub i hi)
      (by rw [triples p hp,triples j hj])))
  obtain ⟨w,_,info,ok⟩ := buildWeights D E pos pr diff degree univ
  have vinfo (v) := info v (mem_univ _)
  have sum3 (S : Finset V) (h : 3 ∣ S.card) : 3 ∣ ∑ v ∈ S,w v := by
    apply Nat.dvd_of_mod_eq_zero
    rw [sum_nat_mod]
    simp only [show ∀ i,w i % 3 = 1 from fun i => (vinfo i).1,sum_const,smul_eq_mul,
      mul_one,Nat.mod_eq_zero_of_dvd h]
  refine ⟨w,fun v => ⟨by have := (vinfo v).1;omega,(vinfo v).2.1⟩,
    fun v d => by have := Nat.mod_eq_zero_of_dvd d;have := (vinfo v).1;omega,
    fun v => (vinfo v).2.2,?_,sum3 univ (by rwa [card_univ])⟩
  intro j hj
  refine ⟨sum3 (E j) (by rw [triples j hj]),?_⟩
  intro p hp
  constructor
  · intro d
    by_contra ne
    exact ok j hj p hp (Ne.symm ne) (fun i _ _ => mem_univ i) d
  rintro rfl
  exact Finset.dvd_sum fun i hi => ((vinfo i).2.2 p hp).mpr hi
end Boundless.Curated.CS_A_ARCH_0053
namespace Boundless.Curated.CS_A_ARCH_0053
open Finset

noncomputable def orderBatch {I : Type} [Fintype I] (L : I → ℕ) (W : ℕ)
    (hi : 0 < Fintype.card I) (hw : 0 < W) (hl : ∀ i,0 < L i) : Batch :=
  let v := L ∘ (Fintype.equivFin I).symm
  ⟨Fintype.card I,W,v ∘ Tuple.sortDesc v,hi,hw,fun _ => hl _,Tuple.antitone_sortDesc v⟩

theorem orderRows {I : Type} [Fintype I] (L : I → ℕ) (W : ℕ)
    (hi : 0 < Fintype.card I) (hw : 0 < W) (hl : ∀ i,0 < L i) :
    ∃ e : I ≃ Fin (orderBatch L W hi hw hl).B,
       ∀ i, (orderBatch L W hi hw hl).L (e i) = L i := by
  let v := L ∘ (Fintype.equivFin I).symm
  refine ⟨(Fintype.equivFin I).trans (Tuple.sortDesc v).symm,?_⟩
  intro i
  change v (Tuple.sortDesc v ((Tuple.sortDesc v).symm (Fintype.equivFin I i))) = _
  simp [v]

def makeInstance (b : Batch) (P : Finset ℕ) (m K : ℕ) : Instance :=
  ⟨b,K+2,((m:ℚ)+2)*(K+2),1,1,
    ((m:ℚ)+2)*(K+2)*(∑ h ∈ P,h : ℕ) + (m+1:ℚ)*(K+2)+K+1,by
      refine ⟨by positivity,by positivity,one_pos,one_pos,by positivity⟩⟩

variable {V : Type} [Fintype V]

structure Labelling (D : Finset ℕ) (E : ℕ → Finset V) (w : V → ℕ) : Prop where
  positive : ∀ v, 0 < w v
  element : ∀ v, ¬3 ∣ w v
  inc : ∀ v, ∀ h ∈ D, h ∣ w v ↔ v ∈ E h
  dummy : ∀ j ∈ D, 3 ∣ mass E w j ∧ ∀ h ∈ D, h ∣ mass E w j ↔ h = j
  total : 3 ∣ ∑ v,w v

def reserve (E : ℕ → Finset V) (w : V → ℕ) (h : ℕ) :=
  (if h = 3 then ∑ i,w i else mass E w h) / h

def width (D : Finset ℕ) (E : ℕ → Finset V) (w : V → ℕ) :=
  3 * (insert 3 D : Finset ℕ).sup (reserve E w) + 1

abbrev Anchors (D : Finset ℕ) (E : ℕ → Finset V) (w : V → ℕ) :=
  Σ h : ↥(insert 3 D : Finset ℕ), Fin (width D E w - reserve E w h.val)

def label (D : Finset ℕ) (E : ℕ → Finset V) (w : V → ℕ) (i : Anchors D E w) :=
  i.1.val

theorem anchorMass (D : Finset ℕ) (E : ℕ → Finset V) (w : V → ℕ)
    (h : ℕ) (hh : h ∈ insert 3 D) :
    bucket (label D E w) (label D E w) h = (width D E w - reserve E w h)*h := by
  unfold bucket
  rw [sum_filter,Fintype.sum_sigma]
  let j : ↥(insert 3 D : Finset ℕ) := ⟨h,hh⟩
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp [label,j]
  intro i _ ne
  have hn : i.val ≠ h := fun x => ne (Subtype.ext x)
  simp [label,hn]

abbrev Rows (D : Finset ℕ) (E : ℕ → Finset V) (w : V → ℕ) :=
  V ⊕ (↥D ⊕ Anchors D E w)

def rowLength (D : Finset ℕ) (E : ℕ → Finset V) (w : V → ℕ) : Rows D E w → ℕ :=
  Sum.elim w (Sum.elim (fun j => mass E w j.val) (label D E w))

theorem compileLabels [Nonempty V] (D : Finset ℕ) (E : ℕ → Finset V) (w : V → ℕ)
    (lab : Labelling D E w)
    (triples : ∀ j ∈ D, (E j).card = 3)
    (pr : ∀ p ∈ D, Nat.Prime p ∧ 3 < p) :
    ∃ b : Batch, b.W = width D E w ∧
      (∃ e : Rows D E w ≃ Fin b.B, ∀ i,b.L (e i) = rowLength D E w i) ∧
      (feasible (makeInstance b (insert 3 D) D.card (univ.sup b.L)) ↔ covers D E) := by
  classical
  have out : 3 ∉ D := fun h => (lt_irrefl 3) (pr _ h).2
  have prime (h) (hh : h ∈ insert 3 D) : Nat.Prime h := by
    rcases mem_insert.mp hh with rfl|t
    · exact Nat.prime_three
    exact (pr _ t).1
  have hl (i : Rows D E w) : 0 < rowLength D E w i := by
    rcases i with v|j|a
    · exact lab.positive v
    · apply sum_pos
      · exact fun v _ => lab.positive v
      exact card_pos.mp (by rw [triples _ j.property];decide)
    exact (prime _ a.1.property).pos
  have hi : 0 < Fintype.card (Rows D E w) := Fintype.card_pos
  have hw : 0 < width D E w := Nat.succ_pos _
  let b := orderBatch (rowLength D E w) (width D E w) hi hw hl
  obtain ⟨e,eq⟩ := orderRows (rowLength D E w) (width D E w) hi hw hl
  refine ⟨b,rfl,⟨e,eq⟩,?_⟩
  let a := label D E w
  have big (h) (hh : h ∈ insert 3 D) : 3*reserve E w h < width D E w :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (le_sup hh))
  have many (h) (hh : h ∈ insert 3 D) : b.W < bucket a a h := by
    rw [anchorMass D E w h hh]
    change width D E w < _
    have t := big h hh
    have z := (prime _ hh).one_lt
    nlinarith [Nat.mul_le_mul_left (width D E w - reserve E w h) (show 2 ≤ h by omega),
      Nat.sub_add_cancel (show reserve E w h ≤ width D E w by omega)]
  have space (h) (hh : h ∈ insert 3 D) :
      bucket a a h + h * reserve E w h = h*b.W := by
    rw [anchorMass D E w h hh,mul_comm _ h,← mul_add]
    have := big h hh
    rw [Nat.sub_add_cancel (by omega : reserve E w h ≤ width D E w)]
    rfl
  have normal (h) (hh : h ∈ D) : bucket a a h + mass E w h = h*b.W := by
    have ne : h ≠ 3 := fun t => out (t ▸ hh)
    have r := space h (mem_insert_of_mem hh)
    have div := ((lab.dummy h hh).2 h hh).mpr rfl
    simpa [reserve,ne,Nat.mul_div_cancel' div] using r
  have sink : bucket a a 3 + (∑ v,w v) = 3*b.W := by
    simpa [reserve,Nat.mul_div_cancel' lab.total] using space 3 (mem_insert_self _ _)
  have res := coverSchedule b D out E w a e (fun v => eq (.inl v))
    (fun j => eq (.inr (.inl j))) (fun i => eq (.inr (.inr i))) prime
    (fun i => i.1.property) lab.element lab.inc lab.dummy normal sink many (univ.sup b.L)
    (fun i => le_sup (mem_univ i))
  simpa [feasible,time,makeInstance,cost] using res

theorem labelledReduction [Nonempty V] [DecidableEq V] (D : Finset ℕ)
    (E : ℕ → Finset V) {H : ℕ} (pos : 0 < H)
    (pr : ∀ p ∈ D, Nat.Prime p ∧ 3 < p ∧ 4*D.card < p ∧ p ≤ H)
    (triples : ∀ j ∈ D, (E j).card = 3)
    (distinct : Set.InjOn E (D : Set ℕ))
    (degree : ∀ v, (D.filter fun j => v ∈ E j).card ≤ 3)
    (total : 3 ∣ Fintype.card V) :
    ∃ w : V → ℕ, Labelling D E w ∧ (∀ v,w v ≤ H^3*(2+12*D.card)) ∧
      ∃ b : Batch, b.W = width D E w ∧
      (∃ e : Rows D E w ≃ Fin b.B, ∀ i,b.L (e i) = rowLength D E w i) ∧
      (feasible (makeInstance b (insert 3 D) D.card (univ.sup b.L)) ↔ covers D E) := by
  obtain ⟨w,sz,el,inc,dummy,sink⟩ := primeWeights D E pos pr triples distinct degree total
  have lab : Labelling D E w := ⟨fun v => (sz v).1,el,inc,dummy,sink⟩
  exact ⟨w,lab,fun v => (sz v).2,compileLabels D E w lab triples
    fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩⟩

theorem sizeBounds (D : Finset ℕ) (E : ℕ → Finset V) (w : V → ℕ)
    (b : Batch) (H M : ℕ) (top : ∀ p ∈ D,p ≤ H) (small : ∀ v,w v ≤ M)
    (bw : b.W = width D E w) (e : Rows D E w ≃ Fin b.B)
    (eq : ∀ i,b.L (e i) = rowLength D E w i) :
    b.W ≤ 3*(Fintype.card V*M)+1 ∧
    b.B ≤ Fintype.card V + (D.card + (D.card+1)*b.W) ∧
    univ.sup b.L ≤ Fintype.card V*M+H+3 := by
  have sumBound : ∑ v,w v ≤ Fintype.card V*M := by
    simpa using sum_le_sum (s:=univ) (fun v _ => small v)
  have z (h) : mass E w h ≤ Fintype.card V*M :=
    (sum_le_sum_of_subset (subset_univ (E h))).trans sumBound
  have r (h) : reserve E w h ≤ Fintype.card V*M := by
    unfold reserve
    apply (Nat.div_le_self _ _).trans
    split
    · exact sumBound
    exact z h
  refine ⟨?_,?_,?_⟩
  · rw [bw]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.sup_le (fun i _ => r i))) _
  · have c := Fintype.card_congr e
    simp only [Rows,Anchors,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,
      Fintype.card_coe] at c
    rw [← c,bw]
    apply Nat.add_le_add_left
    apply Nat.add_le_add_left
    have u := sum_le_sum (s:=univ) (fun i : ↥(insert 3 D : Finset ℕ) => fun _ =>
      Nat.sub_le (width D E w) (reserve E w i.val))
    rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at u
    exact u.trans (Nat.mul_le_mul_right _ (card_insert_le _ _))
  · apply Finset.sup_le
    intro i _
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [eq]
    rcases j with v|h|a
    · have t : w v ≤ Fintype.card V*M :=
        (single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans sumBound
      exact t.trans (by omega)
    · exact (z h.val).trans (by omega)
    change a.1.val ≤ _
    rcases mem_insert.mp a.1.property with t|t
    · omega
    exact (top _ t).trans (by omega)
end Boundless.Curated.CS_A_ARCH_0053
namespace Boundless.Curated.CS_A_ARCH_0053
open Finset

def primeLimit (s : ℕ) := 128*(s+1)^2

theorem primeSupply (s : ℕ) :
    ∃ D : Finset ℕ, D.card = s ∧
      ∀ p ∈ D, Nat.Prime p ∧ 3 < p ∧ 4*s < p ∧ p ≤ primeLimit s := by
  let n := 64*(s+1)^2
  let P := (range (2*n+1)).filter Nat.Prime
  have big : 4 ≤ n := by unfold n;nlinarith [Nat.zero_le s, Nat.zero_le (s^2)]
  have upper : n.centralBinom ≤ (2*n)^P.card := by
    let f := fun p => p ^ n.centralBinom.factorization p
    have eq : ∏ p ∈ P, f p = n.centralBinom := by
      apply Eq.trans _ (Nat.prod_pow_factorization_centralBinom n)
      apply prod_filter_of_ne
      intro p _ h
      by_contra no
      exact h (by simp [f,Nat.factorization_eq_zero_of_not_prime _ no])
    rw [← eq,← prod_const]
    exact prod_le_prod fun p _ => Nat.pow_factorization_choose_le (by omega : 0 < 2*n)
  have bound : 2*n ≤ 2^(7+2*s) := by
    rw [pow_add,mul_comm 2 s,pow_mul]
    have h : s+1 ≤ 2^s := Nat.lt_two_pow_self
    calc
      _ = 2^7*(s+1)^2 := by unfold n;ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
  have many : 5*s+4 < P.card := by
    by_contra! h
    have u : n*n.centralBinom ≤ 4^n := by
      calc
        _ ≤ 2*n * (2*n)^P.card := Nat.mul_le_mul (by omega) upper
        _ = (2*n)^(P.card+1) := by rw [pow_succ,mul_comm]
        _ ≤ (2^(7+2*s))^(5*s+5) := (Nat.pow_le_pow_left bound _).trans
          (Nat.pow_le_pow_right (by positivity) (by omega))
        _ ≤ (2^2)^n := by
          rw [← pow_mul,← pow_mul]
          apply Nat.pow_le_pow_right (by decide)
          unfold n
          nlinarith
        _ = _ := rfl
    exact (Nat.four_pow_lt_mul_centralBinom n big).not_ge u
  have enough : s ≤ (P \ range (4*s+4)).card := by
    have h := card_sdiff_add_card_inter P (range (4*s+4))
    have l : (P ∩ range (4*s+4)).card ≤ 4*s+4 :=
      (card_le_card inter_subset_right).trans (card_range _).le
    omega
  obtain ⟨D,sub,c⟩ := exists_subset_card_eq enough
  refine ⟨D,c,?_⟩
  intro p hp
  obtain ⟨u,v⟩ := mem_sdiff.mp (sub hp)
  obtain ⟨t,pr⟩ := mem_filter.mp u
  simp only [mem_range] at t v
  have e : 2*n = primeLimit s := by unfold n primeLimit;ring
  exact ⟨pr,by omega,by omega,by omega⟩

variable {V J : Type} [Fintype V] [Fintype J] [DecidableEq V]

def exactCover (F : J → Finset V) : Prop :=
  ∃ picked : J → Prop, ∀ v, ∃! j, picked j ∧ v ∈ F j


def trial (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all fun d => decide (d < 2 ∨ p % d ≠ 0)

theorem trial_spec (p : ℕ) : trial p = true ↔ Nat.Prime p := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Nat.prime_def_lt',Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,fun m b c => (h m c).resolve_left (by omega)⟩
  · rintro ⟨a,h⟩
    exact ⟨a,fun m c => or_iff_not_imp_left.mpr fun b => h m (by omega) c⟩

def primePool (s : ℕ) := (List.range (primeLimit s+1)).filter
  fun p => decide (3 < p ∧ 4*s < p) && trial p

def primeList (s : ℕ) := (primePool s).take s

theorem pool_spec (s p : ℕ) : p ∈ primePool s ↔
    Nat.Prime p ∧ 3 < p ∧ 4*s < p ∧ p ≤ primeLimit s := by
  simp only [primePool,List.mem_filter,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,trial_spec,Nat.lt_succ_iff]
  tauto

theorem primeList_sorted (s : ℕ) : (primeList s).Pairwise (· < ·) :=
  (List.pairwise_lt_range.filter _).take

theorem primeList_length (s : ℕ) : (primeList s).length = s := by
  obtain ⟨D,c,h⟩ := primeSupply s
  have sub : D ⊆ (primePool s).toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr ((pool_spec _ _).mpr (h p hp))
  have l := Finset.card_le_card sub
  rw [c,List.toFinset_card_of_nodup (show (primePool s).Nodup from List.nodup_range.filter _)] at l
  exact List.length_take_of_le l

theorem primeList_spec (s : ℕ) :
    (primeList s).toFinset.card = s ∧
    ∀ p ∈ (primeList s).toFinset, Nat.Prime p ∧ 3 < p ∧ 4*s < p ∧ p ≤ primeLimit s := by
  have nd : (primeList s).Nodup := (primeList_sorted s).imp (fun h => ne_of_lt h)
  exact ⟨(List.toFinset_card_of_nodup nd).trans (primeList_length s),
    fun p hp => (pool_spec _ _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hp))⟩

theorem assignedReduction [Nonempty V] (F : J → Finset V)
    (tri : ∀ j,(F j).card = 3) (inj : Function.Injective F)
    (deg : ∀ v,(univ.filter fun j => v ∈ F j).card ≤ 3)
    (total : 3 ∣ Fintype.card V)
    (D : Finset ℕ) (e : ↥D ≃ J)
    (pr : ∀ p ∈ D, Nat.Prime p ∧ 3 < p ∧ 4*D.card < p ∧ p ≤ primeLimit D.card) :
    ∃ E : ℕ → Finset V, (∀ p : ↥D, E p.val = F (e p)) ∧
      ∃ w : V → ℕ, Labelling D E w ∧
      (∀ v,w v ≤ (primeLimit D.card)^3*(2+12*D.card)) ∧
      ∃ b : Batch, b.W = width D E w ∧
      (∃ e : Rows D E w ≃ Fin b.B, ∀ i,b.L (e i) = rowLength D E w i) ∧
      (feasible (makeInstance b (insert 3 D) D.card (univ.sup b.L)) ↔ exactCover F) := by
  classical
  have c : D.card = Fintype.card J := by simpa using Fintype.card_congr e
  let E := fun p => if hp : p ∈ D then F (e ⟨p,hp⟩) else ∅
  have atD (p) (hp : p ∈ D) : E p = F (e ⟨p,hp⟩) := by simp [E,hp]
  have back (j) : E (e.symm j).val = F j := by
    rw [atD _ (e.symm j).property]
    simp
  have d : ∀ v,(D.filter fun p => v ∈ E p).card ≤ 3 := by
    intro v
    apply le_trans _ (deg v)
    by_cases empty : IsEmpty J
    · have z : D = ∅ := card_eq_zero.mp (by simpa using c)
      simp [z]
    have := not_isEmpty_iff.mp empty
    apply card_le_card_of_injOn (fun p => if a : p ∈ D then e ⟨p,a⟩ else Classical.arbitrary J)
    · intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      rw [atD p a] at b
      simp [a,b]
    · intro p hp q hq h
      simp only [dite_eq_left (mem_filter.mp hp).1,dite_eq_left (mem_filter.mp hq).1] at h
      exact congrArg Subtype.val (e.injective h)
  have di : Set.InjOn E (D : Set ℕ) := by
    intro p hp q hq h
    rw [atD p hp,atD q hq] at h
    exact congrArg Subtype.val (e.injective (inj h))
  obtain ⟨w,l,m,b,t,r,iff⟩ := labelledReduction D E
    (by unfold primeLimit;positivity : 0 < primeLimit D.card) pr
    (fun p hp => by rw [atD p hp];apply tri) di d total
  refine ⟨E,fun p => atD p.val p.property,w,l,m,b,t,r,iff.trans ?_⟩
  constructor
  · rintro ⟨f,fd,h⟩
    refine ⟨fun j => (univ.filter fun v => f v = (e.symm j).val) = F j,?_⟩
    intro v
    let p : ↥D := ⟨f v,fd v⟩
    have hv : v ∈ univ.filter (fun u => f u = p.val) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have eq := (h p.val p.property).resolve_right (fun z => by rw [z] at hv;simp at hv)
    rw [atD _ p.property] at eq
    refine ⟨e p,⟨by simpa using eq,eq ▸ hv⟩,?_⟩
    rintro j ⟨hj,hv'⟩
    rw [← hj] at hv'
    apply e.symm.injective
    rw [e.symm_apply_apply]
    exact Subtype.ext (mem_filter.mp hv').2.symm
  · rintro ⟨pick,h⟩
    choose g hg hu using h
    refine ⟨fun v => (e.symm (g v)).val,fun v => (e.symm (g v)).property,?_⟩
    intro p hp
    let j := e (⟨p,hp⟩ : ↥D)
    have eq (v) : (e.symm (g v)).val = p ↔ g v = j :=
      ⟨fun a => e.symm_apply_eq.mp (Subtype.ext a),fun a => by simp [a,j]⟩
    by_cases yes : pick j
    · left
      rw [atD p hp]
      ext v
      simp only [mem_filter,mem_univ,true_and,eq]
      exact ⟨fun a => by change v ∈ F j;rw [← a];exact (hg v).2,fun a => (hu v j ⟨yes,a⟩).symm⟩
    · right
      apply eq_empty_of_forall_notMem
      intro v hv
      exact yes ((eq v).mp (mem_filter.mp hv).2 ▸ (hg v).1)

theorem boundedReduction [Nonempty V] (F : J → Finset V)
    (tri : ∀ j,(F j).card = 3) (inj : Function.Injective F)
    (deg : ∀ v,(univ.filter fun j => v ∈ F j).card ≤ 3)
    (total : 3 ∣ Fintype.card V) :
    ∃ D : Finset ℕ, D.card = Fintype.card J ∧
      (∀ p ∈ D, Nat.Prime p ∧ 3 < p ∧ 4*D.card < p ∧ p ≤ primeLimit D.card) ∧
      D = (primeList D.card).toFinset ∧
      ∃ E : ℕ → Finset V, ∃ w : V → ℕ, Labelling D E w ∧
      (∀ v,w v ≤ (primeLimit D.card)^3*(2+12*D.card)) ∧
      ∃ b : Batch, b.W = width D E w ∧
      (∃ e : Rows D E w ≃ Fin b.B, ∀ i,b.L (e i) = rowLength D E w i) ∧
      (feasible (makeInstance b (insert 3 D) D.card (univ.sup b.L)) ↔ exactCover F) := by
  classical
  let D := (primeList (Fintype.card J)).toFinset
  obtain ⟨c,pr⟩ := primeList_spec (Fintype.card J)
  change D.card = Fintype.card J at c
  change ∀ p ∈ D, Nat.Prime p ∧ 3 < p ∧ 4*Fintype.card J < p ∧ p ≤ primeLimit (Fintype.card J) at pr
  have deterministic : D = (primeList D.card).toFinset := by rw [c]
  rw [← c] at pr
  let e : ↥D ≃ J := Fintype.equivOfCardEq (by simpa using c)
  obtain ⟨E,_,h⟩ := assignedReduction F tri inj deg total D e pr
  exact ⟨D,c,pr,deterministic,E,h⟩
end Boundless.Curated.CS_A_ARCH_0053
namespace Boundless.Curated.CS_A_ARCH_0053
open Finset

/-- Each private pair chooses an adjacent clone. External triples
use exactly the remaining clones. -/
def bridgeCover {n : ℕ} (outside : Fin (n+1) → Prop) : Prop :=
  ∃ f : Fin n → Fin (n+1), Function.Injective f ∧
    (∀ i, f i = i.castSucc ∨ f i = i.succ) ∧
    ∀ j, outside j ↔ j ∉ Set.range f

theorem bridgeCover_iff {n : ℕ} (outside : Fin (n+1) → Prop) :
    bridgeCover outside ↔ ∃! j, outside j := by
  classical
  constructor
  · rintro ⟨f,inj,_,free⟩
    have size : (univ.image f)ᶜ.card = 1 := by
      rw [card_compl,card_image_of_injective _ inj,card_univ]
      simp
    obtain ⟨p,hp⟩ := card_eq_one.mp size
    have eq (j) : outside j ↔ j = p := by
      rw [free,← mem_singleton,← hp]
      simp [Set.mem_range]
    exact ⟨p,(eq p).mpr rfl,fun j hj => (eq j).mp hj⟩
  · rintro ⟨p,hp,unique⟩
    refine ⟨p.succAbove,Fin.succAbove_right_injective,?_,?_⟩
    · intro i
      unfold Fin.succAbove
      split <;> simp
    · intro j
      rw [Fin.range_succAbove]
      simp only [Set.mem_compl_iff,Set.mem_singleton_iff,not_not]
      exact ⟨unique j,fun e => e.symm ▸ hp⟩

/-- Replacing all incidences by clones preserves exactly the admissible
selections of original triples, including labels occurring only once. -/
theorem cloneSelection {V J : Type} (F : J → Finset V)
    (n : V → ℕ) (occ : ∀ v, Fin (n v + 1) ≃ {j // v ∈ F j})
    (pick : J → Prop) :
    (∀ v, ∃! j, pick j ∧ v ∈ F j) ↔
    ∀ v, bridgeCover (fun i => pick ((occ v) i).val) := by
  constructor
  · intro h v
    apply (bridgeCover_iff _).mpr
    obtain ⟨j,⟨a,b⟩,u⟩ := h v
    refine ⟨(occ v).symm ⟨j,b⟩,by simpa using a,?_⟩
    intro i hi
    apply (occ v).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (u _ ⟨hi,((occ v) i).property⟩)
  · intro h v
    obtain ⟨i,hi,u⟩ := (bridgeCover_iff _).mp (h v)
    refine ⟨((occ v) i).val,⟨hi,((occ v) i).property⟩,?_⟩
    rintro j ⟨a,b⟩
    have eq := u ((occ v).symm ⟨j,b⟩) (by simpa using a)
    rw [← eq,Equiv.apply_symm_apply]
end Boundless.Curated.CS_A_ARCH_0053
namespace Boundless.Curated.CS_A_ARCH_0053
open Finset

def wire (B W K m S : ℕ) :=
  B+1+(W+1)+B*(K+1)+(K+2+3)+((m+2)*(K+2)+3)+4+4+
    ((m+2)*(K+2)*S+(m+1)*(K+2)+K+1+3)

theorem wireSize (b : Batch) (P : Finset ℕ) (m K : ℕ) (hk : univ.sup b.L ≤ K) :
    (encode unary (makeInstance b P m K)).length ≤ wire b.B b.W K m (∑ h ∈ P,h) := by
  have rows (l : List ℕ) (h : ∀ x ∈ l,x ≤ K) :
      (l.flatMap unary).length ≤ l.length*(K+1) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,add_mul,one_mul]
      have z : (unary a).length = a+1 := by simp [unary]
      have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have := h a (by simp)
      omega
  have r := rows (List.ofFn b.L) (by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (le_sup (mem_univ i)).trans hk)
  rw [List.length_ofFn] at r
  have u (n) : (unary n).length = n+1 := by simp [unary]
  simp only [encode,makeInstance,List.length_append,List.flatMap_cons,List.flatMap_nil,
    List.length_nil,u]
  norm_cast
  norm_num only [Rat.num_one,Rat.den_one,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
  unfold wire
  omega

def outputLimit (v s : ℕ) :=
  let H := primeLimit s
  let M := H^3*(2+12*s)
  let W := 3*(v*M)+1
  wire (v+(s+(s+1)*W)) W (v*M+H+3) s ((s+1)*(H+3))

theorem outputMono {v s v' s' : ℕ} (a : v ≤ v') (b : s ≤ s') :
    outputLimit v s ≤ outputLimit v' s' := by
  unfold outputLimit wire primeLimit
  dsimp only
  gcongr

theorem outputSize (b : Batch) (D : Finset ℕ) (v : ℕ)
    (top : ∀ p ∈ D,p ≤ primeLimit D.card)
    (hw : b.W ≤ 3*(v*((primeLimit D.card)^3*(2+12*D.card)))+1)
    (hb : b.B ≤ v+(D.card+(D.card+1)*b.W))
    (hk : univ.sup b.L ≤ v*((primeLimit D.card)^3*(2+12*D.card))+primeLimit D.card+3) :
    (encode unary (makeInstance b (insert 3 D) D.card (univ.sup b.L))).length ≤
      outputLimit v D.card := by
  have hs : (∑ h ∈ insert 3 D,h) ≤ (D.card+1)*(primeLimit D.card+3) := by
    calc
      _ ≤ ∑ _h ∈ insert 3 D, (primeLimit D.card+3) := by
        apply sum_le_sum
        intro i hi
        rcases mem_insert.mp hi with rfl|h
        · omega
        exact (top i h).trans (by omega)
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_insert_le _ _)
  apply (wireSize _ _ _ _ le_rfl).trans
  unfold outputLimit
  dsimp only
  have hB := hb.trans (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ hw) _) _)
  unfold wire
  gcongr
end Boundless.Curated.CS_A_ARCH_0053

namespace Boundless.Curated.CS_A_ARCH_0053
open Finset
namespace Expansion
variable {C B J : Type} [Fintype C] [DecidableEq J] [DecidableEq C] [DecidableEq B]
variable (owner : C → J) (edge : Bool → B → C)

def triple : J ⊕ (B × Bool) → Finset (C ⊕ (B × Bool))
  | .inl j => (univ.filter fun c => owner c = j).image Sum.inl
  | .inr (b,s) => {.inl (edge s b), .inr (b,false), .inr (b,true)}

@[simp] theorem cloneIn (c : C) (j : J) :
    Sum.inl c ∈ triple owner edge (.inl j) ↔ owner c = j := by simp [triple]

@[simp] theorem cloneAt (c : C) (b : B) (s : Bool) :
    Sum.inl c ∈ triple owner edge (.inr (b,s)) ↔ c = edge s b := by simp [triple]

@[simp] theorem privateAt (b d : B) (s t : Bool) :
    Sum.inr (b,t) ∈ triple owner edge (.inr (d,s)) ↔ b = d := by cases t <;> simp [triple]

theorem size (h : ∀ j,(univ.filter fun c => owner c = j).card = 3)
    (i : J ⊕ (B × Bool)) : (triple owner edge i).card = 3 := by
  rcases i with j|⟨b,s⟩
  · rw [triple,card_image_of_injective _ Sum.inl_injective,h]
  · simp [triple]

def tag : J ⊕ (B × Bool) → Option Bool
  | .inl _ => none
  | .inr (_,s) => some s

theorem degree [Fintype J] [Fintype B] (inj : ∀ s,Function.Injective (edge s))
    (x : C ⊕ (B × Bool)) :
    (univ.filter fun i => x ∈ triple owner edge i).card ≤ 3 := by
  have sz : (@univ (Option Bool) _).card = 3 := by simp
  apply le_trans _ sz.le
  apply card_le_card_of_injOn tag
  · exact fun _ _ => mem_univ _
  intro i hi k hk eq
  have a := (mem_filter.mp hi).2
  have z := (mem_filter.mp hk).2
  rcases i with j|⟨b,s⟩ <;> rcases k with l|⟨d,t⟩ <;> simp [tag] at eq
  · rcases x with c|⟨r,u⟩
    · exact congrArg Sum.inl ((cloneIn _ _ _ _ |>.mp a).symm.trans ((cloneIn _ _ _ _).mp z))
    · simp [triple] at a
  · subst t
    rcases x with c|⟨r,u⟩
    · simp only [cloneAt] at a z
      rw [inj s (a.symm.trans z)]
    · simp only [privateAt] at a z
      rw [a.symm.trans z]

theorem distinct (h : ∀ j,(univ.filter fun c => owner c = j).card = 3)
    (sep : ∀ b,Function.Injective (fun s => edge s b)) :
    Function.Injective (triple owner edge) := by
  have dis (j : J) (b : B) (s : Bool) :
      triple owner edge (.inl j) ≠ triple owner edge (.inr (b,s)) := by
    intro eq
    have a : Sum.inr (b,false) ∈ triple owner edge (.inl j) := by rw [eq];simp
    simp [triple] at a
  rintro (j|⟨b,s⟩) (k|⟨d,t⟩) eq
  · obtain ⟨c,hc⟩ := card_pos.mp (by rw [h j];decide :
        0 < (univ.filter fun c => owner c = j).card)
    have a := (mem_filter.mp hc).2
    have z : Sum.inl c ∈ triple owner edge (.inl k) := by rw [← eq];simp [a]
    simp only [cloneIn] at z
    rw [a.symm.trans z]
  · exact (dis j d t eq).elim
  · exact (dis k b s eq.symm).elim
  · have a : Sum.inr (b,false) ∈ triple owner edge (.inr (d,t)) := by rw [← eq];simp
    simp only [privateAt] at a
    subst d
    have z : Sum.inl (edge s b) ∈ triple owner edge (.inr (b,t)) := by rw [← eq];simp
    simp only [cloneAt] at z
    rw [sep b z]

variable {V : Type} (n : V → ℕ)
def endpoint (s : Bool) (b : Σ v, Fin (n v)) : Σ v, Fin (n v + 1) :=
  ⟨b.1,if s then b.2.succ else b.2.castSucc⟩

theorem endpoint_inj (s : Bool) : Function.Injective (endpoint n s) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ h
  obtain rfl : v = w := congrArg Sigma.fst h
  cases s <;> simp [endpoint] at h <;> rw [h]

theorem endpoint_sep (b : Σ v, Fin (n v)) :
    Function.Injective (fun s => endpoint n s b) := by
  intro s t h
  have e := congrArg (fun x : Σ v, Fin (n v + 1) => x.2.val) h
  cases s <;> cases t <;> simp [endpoint] at e ⊢

variable [Fintype V] (F : J → Finset V)
    (occ : ∀ v, Fin (n v + 1) ≃ {j // v ∈ F j})

def original (c : Σ v, Fin (n v + 1)) : J := ((occ c.1) c.2).val

theorem original_size (j : J) :
    (univ.filter fun c => original n F occ c = j).card = (F j).card := by
  apply card_bij (fun c _ => c.1)
  · intro c hc
    rw [← (mem_filter.mp hc).2]
    exact ((occ c.1) c.2).property
  · rintro ⟨v,i⟩ a ⟨w,k⟩ b h
    change v = w at h
    subst w
    have e := (mem_filter.mp a).2.trans (mem_filter.mp b).2.symm
    have eq : i = k := (occ v).injective (Subtype.ext e)
    rw [eq]
  · intro v hv
    refine ⟨⟨v,(occ v).symm ⟨j,hv⟩⟩,?_,rfl⟩
    apply mem_filter.mpr
    exact ⟨mem_univ _,by simp [original]⟩

theorem expandedStructure [Fintype J] [DecidableEq V] (tri : ∀ j,(F j).card = 3) :
    let T := triple (original n F occ) (endpoint n)
    (∀ i,(T i).card = 3) ∧ Function.Injective T ∧
      (∀ x,(univ.filter fun i => x ∈ T i).card ≤ 3) := by
  have h := fun j => (original_size n F occ j).trans (tri j)
  exact ⟨size _ _ h,distinct _ _ h (endpoint_sep n),degree _ _ (endpoint_inj n)⟩

theorem route [Fintype B] :
    exactCover (triple owner edge) ↔
    ∃ (pick : J → Prop) (s : B → Bool),
      Function.Injective (fun b => edge (s b) b) ∧
      ∀ c, pick (owner c) ↔ c ∉ Set.range (fun b => edge (s b) b) := by
  classical
  constructor
  · rintro ⟨p,h⟩
    have pair (b : B) : ∃! t, p (.inr (b,t)) := by
      obtain ⟨j,⟨a,z⟩,u⟩ := h (.inr (b,false))
      rcases j with j|⟨d,t⟩
      · simp [triple] at z
      simp only [privateAt] at z
      subst d
      refine ⟨t,a,fun r hr => ?_⟩
      simpa using u (.inr (b,r)) ⟨hr,by simp⟩
    choose s hs us using pair
    refine ⟨fun j => p (.inl j),s,?_,?_⟩
    · intro b d eq
      have e := (h (.inl (edge (s b) b))).unique
        (y₁ := .inr (b,s b)) (y₂ := .inr (d,s d))
        ⟨hs b,by simp⟩ ⟨hs d,by simp [eq]⟩
      exact congrArg Prod.fst (Sum.inr.inj e)
    intro c
    constructor
    · rintro a ⟨b,rfl⟩
      have bad := ((h (.inl (edge (s b) b))).unique
        (y₁ := .inl (owner (edge (s b) b))) (y₂ := .inr (b,s b))
        ⟨a,by simp⟩ ⟨hs b,by simp⟩)
      cases bad
    · intro free
      obtain ⟨j,⟨a,z⟩,_⟩ := h (.inl c)
      rcases j with j|⟨b,t⟩
      · rw [(cloneIn _ _ _ _).mp z];exact a
      · exact (free ⟨b,by dsimp;rw [← us b t a];exact ((cloneAt _ _ _ _ _).mp z).symm⟩).elim
  · rintro ⟨p,s,inj,free⟩
    refine ⟨Sum.elim p (fun x => x.2 = s x.1),?_⟩
    rintro (c|⟨b,t⟩)
    · by_cases a : p (owner c)
      · refine ⟨.inl (owner c),⟨a,by simp⟩,?_⟩
        rintro (j|⟨d,r⟩) ⟨z,m⟩
        · rw [(cloneIn _ _ _ _).mp m]
        · change r = s d at z
          subst r
          exact ((free c).mp a ⟨d,((cloneAt _ _ _ _ _).mp m).symm⟩).elim
      · obtain ⟨b,rfl⟩ := not_not.mp (mt (free c).mpr a)
        refine ⟨.inr (b,s b),⟨rfl,by simp⟩,?_⟩
        rintro (j|⟨d,r⟩) ⟨z,m⟩
        · rw [(cloneIn _ _ _ _).mp m] at a
          exact (a z).elim
        · change r = s d at z
          subst r
          rw [inj ((cloneAt _ _ _ _ _).mp m)]
    · refine ⟨.inr (b,s b),⟨rfl,by simp⟩,?_⟩
      rintro (j|⟨d,r⟩) ⟨z,m⟩
      · simp [triple] at m
      · change r = s d at z
        rw [z,(privateAt _ _ _ _ _ _).mp m]

def liftEdge (f : ∀ v, Fin (n v) → Fin (n v+1)) (b : Σ v, Fin (n v)) :
    Σ v, Fin (n v+1) := ⟨b.1,f b.1 b.2⟩

omit [Fintype V] in
theorem liftRange (f : ∀ v, Fin (n v) → Fin (n v+1)) (v : V) (i : Fin (n v+1)) :
    (⟨v,i⟩ : Σ v, Fin (n v+1)) ∈ Set.range (liftEdge n f) ↔ i ∈ Set.range (f v) := by
  constructor
  · rintro ⟨⟨w,k⟩,e⟩
    obtain rfl : w = v := congrArg Sigma.fst e
    exact ⟨k,by simpa [liftEdge] using e⟩
  · rintro ⟨k,rfl⟩
    exact ⟨⟨v,k⟩,rfl⟩

theorem expandedCover [DecidableEq V] :
    exactCover (triple (original n F occ) (endpoint n)) ↔ exactCover F := by
  classical
  rw [route]
  constructor
  · rintro ⟨pick,s,inj,free⟩
    refine ⟨pick,(cloneSelection F n occ pick).mpr ?_⟩
    let f := fun v (i : Fin (n v)) => if s ⟨v,i⟩ then i.succ else i.castSucc
    change Function.Injective (liftEdge n f) at inj
    intro v
    refine ⟨f v,?_,?_,?_⟩
    · intro i j e
      have a : (⟨v,i⟩ : Σ v,Fin (n v)) = ⟨v,j⟩ := inj (by simp [liftEdge,e])
      simpa using a
    · intro i
      unfold f
      split <;> simp
    · intro i
      rw [← liftRange n f v i]
      exact free ⟨v,i⟩
  · rintro ⟨pick,h⟩
    choose f inj adj free using (cloneSelection F n occ pick).mp h
    let s := fun b : Σ v,Fin (n v) => decide (f b.1 b.2 = b.2.succ)
    have eq : (fun b => endpoint n (s b) b) = liftEdge n f := by
      funext b
      rcases b with ⟨v,i⟩
      rcases adj v i with e|e <;> simp [endpoint,liftEdge,s,e]
      exact Eq.symm
    refine ⟨pick,s,?_⟩
    rw [eq]
    constructor
    · rintro ⟨v,i⟩ ⟨w,k⟩ e
      obtain rfl : v = w := congrArg Sigma.fst e
      have a : f v i = f v k := by simpa [liftEdge] using e
      rw [inj v a]
    · rintro ⟨v,i⟩
      rw [liftRange]
      exact free v i

theorem expandedCard :
    Fintype.card ((Σ v, Fin (n v+1)) ⊕ ((Σ v, Fin (n v)) × Bool)) =
      Fintype.card V + 3 * ∑ v, n v := by
  simp [Fintype.card_sigma,Finset.sum_add_distrib]
  omega

include occ in
theorem unrestrictedDegree [DecidableEq V] [Fintype J] [Nonempty V]
    (tri : ∀ j,(F j).card = 3) (dv : 3 ∣ Fintype.card V) :
    ∃ D : Finset ℕ, D.card = Fintype.card J + (∑ v,n v)*2 ∧
      (∀ p ∈ D, Nat.Prime p ∧ 3 < p ∧ 4*D.card < p ∧ p ≤ primeLimit D.card) ∧
      D = (primeList D.card).toFinset ∧
      ∃ b : Batch,
        (encode unary (makeInstance b (insert 3 D) D.card (univ.sup b.L))).length ≤
          outputLimit (Fintype.card V + 3 * ∑ v,n v) D.card ∧
        (feasible (makeInstance b (insert 3 D) D.card (univ.sup b.L)) ↔
        exactCover F) := by
  let _ : Nonempty (Σ v,Fin (n v+1)) := ⟨⟨Classical.arbitrary V,0⟩⟩
  obtain ⟨t,i,d⟩ := expandedStructure n F occ tri
  obtain ⟨D,c,p,deterministic,E,w,_,small,b,bw,⟨r,eq⟩,e⟩ :=
    boundedReduction _ t i d (by rw [expandedCard];exact dvd_add dv (dvd_mul_right _ _))
  have top := fun q h => (p q h).2.2.2
  obtain ⟨hw,hb,hk⟩ := sizeBounds D E w b _ _ top small bw r eq
  rw [expandedCard] at hw hb hk
  exact ⟨D,by simpa [Fintype.card_sigma] using c,p,deterministic,b,outputSize b D _ top hw hb hk,e.trans (expandedCover n F occ)⟩
end Expansion
end Boundless.Curated.CS_A_ARCH_0053

namespace Boundless.Curated.CS_A_ARCH_0053
open Finset
namespace Triples
variable (t : Triples)

def labels := (univ : Finset (Fin (3*t.m) × Fin (3*t.m) × Fin (3*t.m))).image
  fun x => ({x.1,x.2.1,x.2.2} : Finset _)

def candidates := t.labels.filter
  fun S => S.card = 3 ∧ ∑ i ∈ S,t.item i = t.target

theorem mem_candidates (S : Finset (Fin (3*t.m))) :
    S ∈ t.candidates ↔ S.card = 3 ∧ ∑ i ∈ S,t.item i = t.target := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨x,y,z,_,_,_,e⟩ := card_eq_three.mp h.1
  exact mem_image.mpr ⟨(x,y,z),mem_univ _,e.symm⟩

theorem candidateBound : t.candidates.card ≤ (3*t.m)^3 := by
  apply (card_filter_le _ _).trans
  unfold labels
  apply card_image_le.trans
  simp [pow_succ,mul_assoc]

theorem incidenceCount :
    (∑ v : Fin (3*t.m), Fintype.card {j : ↥t.candidates // v ∈ j.val}) =
      3 * t.candidates.card := by
  classical
  calc
    _ = ∑ v : Fin (3*t.m), ∑ j : ↥t.candidates, if v ∈ j.val then 1 else 0 := by
      apply sum_congr rfl
      intro v _
      rw [← sum_filter]
      simp [Fintype.card_subtype]
    _ = ∑ _j : ↥t.candidates, 3 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      simpa using ((t.mem_candidates _).mp j.property).1
    _ = _ := by simp [mul_comm]
theorem binSize (S : Finset (Fin (3*t.m))) (h : ∑ i ∈ S,t.item i = t.target) :
    S.card = 3 := by
  have pos := (t.size ⟨0,by have := t.many;omega⟩).2
  have ne : S.Nonempty := by
    by_contra! e
    rw [e,sum_empty] at h
    omega
  have a := sum_lt_sum_of_nonempty ne (fun i _ => (t.size i).1)
  have b := sum_lt_sum_of_nonempty ne (fun i _ => (t.size i).2)
  rw [← mul_sum,h,sum_const,smul_eq_mul] at a b
  have x : S.card < 4 := by nlinarith
  have y : 2 < S.card := by nlinarith
  omega

theorem candidateCover : packs t ↔ exactCover (fun j : ↥t.candidates => j.val) := by
  classical
  constructor
  · rintro ⟨f,h⟩
    let S := fun j => univ.filter fun i => f i = j
    have a (j) : S j ∈ t.candidates := by
      have e : ∑ i ∈ S j,t.item i = t.target := by unfold S;rw [sum_filter,h]
      exact (t.mem_candidates _).mpr ⟨t.binSize _ e,e⟩
    refine ⟨fun c => ∃ j,c.val = S j,fun i => ?_⟩
    refine ⟨⟨S (f i),a _⟩,⟨⟨f i,rfl⟩,by simp [S]⟩,?_⟩
    rintro c ⟨⟨j,e⟩,u⟩
    change i ∈ c.val at u
    rw [e] at u
    exact Subtype.ext (e.trans (congrArg S (mem_filter.mp u).2.symm))
  · rintro ⟨p,h⟩
    choose g hg u using h
    let A := univ.filter p
    have ga (i) : g i ∈ A := mem_filter.mpr ⟨mem_univ _,(hg i).1⟩
    have fiber (c : ↥A) : (univ.filter fun i => g i = c.val) = c.val.val := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun e => by rw [← e];exact (hg i).2,
        fun m => (u i c.val ⟨(mem_filter.mp c.property).2,m⟩).symm⟩
    have count := card_eq_sum_card_fiberwise (s:=univ) (t:=A) (f:=g) (fun i _ => ga i)
    have ca : Fintype.card ↥A = t.m := by
      have z : ∀ c ∈ A,(univ.filter fun i => g i = c).card = 3 := by
        intro c hc
        rw [fiber ⟨c,hc⟩]
        exact (mem_filter.mp c.property).2.1
      rw [sum_congr rfl z,card_univ,Fintype.card_fin,sum_const,smul_eq_mul] at count
      rw [Fintype.card_coe]
      omega
    let e : ↥A ≃ Fin t.m := Fintype.equivOfCardEq (by simpa using ca)
    refine ⟨fun i => e ⟨g i,ga i⟩,fun j => ?_⟩
    rw [← sum_filter]
    have eq : (univ.filter fun i => e ⟨g i,ga i⟩ = j) = (e.symm j).val.val := by
      rw [← fiber]
      ext i
      simp only [mem_filter,mem_univ,true_and,← Equiv.eq_symm_apply,Subtype.ext_iff]
    rw [eq]
    exact (mem_filter.mp (e.symm j).val.property).2.2

def reject : Instance :=
  ⟨⟨1,1,fun _ => 1,by decide,by decide,fun _ => by decide,fun _ _ _ => le_rfl⟩,
    1,1,1,1,1,by norm_num⟩

theorem reject_infeasible : ¬ feasible reject := by
    rintro ⟨p,h⟩
    have a (i) : (p i).val = 0 := by have z := (p i).isLt;change _ < 1 at z;omega
    have l (i) : reject.b.L i = 1 := rfl
    have y : layer reject.b p 0 = 1 := by
      simp [layer,count,a,l,ceilQ]
      rfl
    have z : heightSum reject.b p = 1 := by
      have m : (∑ i,reject.b.L i) = 1 := by simp [l];rfl
      rw [heightSum,m,sum_range_one,y]
    unfold time cost at h
    rw [y,z] at h
    have r : reject.a = 1 ∧ reject.v = 1 ∧ reject.d = 1 ∧ reject.g = 1 ∧ reject.M = 1 :=
      ⟨rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨ra,rv,rd,rg,rm⟩ := r
    norm_num [ra,rv,rd,rg,rm] at h
    split at h <;> linarith [Nat.cast_nonneg (α:=ℝ) (fan reject.b p)]

theorem reduction :
    ∃ x : Instance, (packs t ↔ feasible x) ∧
      (x = reject ∨ ∃ D : Finset ℕ,
        (∀ p ∈ D, Nat.Prime p ∧ 3 < p ∧ 4*D.card < p ∧ p ≤ primeLimit D.card) ∧
      D = (primeList D.card).toFinset ∧
        D.card + 2*(3*t.m) = 7*t.candidates.card ∧
        D.card ≤ 7*(3*t.m)^3 ∧
        (encode unary x).length ≤ outputLimit (9*(3*t.m)^3) (7*(3*t.m)^3) ∧
        x = makeInstance x.b (insert 3 D) D.card (univ.sup x.b.L)) := by
  classical
  let F := fun j : ↥t.candidates => j.val
  by_cases all : ∀ v, ∃ j,v ∈ F j
  · let O := fun v => {j // v ∈ F j}
    let n := fun v => Fintype.card (O v) - 1
    have occ (v) : Nonempty (Fin (n v + 1) ≃ O v) := by
      obtain ⟨j,hj⟩ := all v
      have pos := Fintype.card_pos_iff.mpr (show Nonempty (O v) from ⟨⟨j,hj⟩⟩)
      exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin];unfold n;omega)⟩
    let _ : Nonempty (Fin (3*t.m)) := ⟨⟨0,by have := t.many;omega⟩⟩
    obtain ⟨D,dc,pr,deterministic,b,len,e⟩ := Expansion.unrestrictedDegree n F
      (fun v => Classical.choice (occ v)) (fun j => (mem_filter.mp j.property).2.1)
      (by rw [Fintype.card_fin];exact dvd_mul_right _ _)
    have total : (∑ v,n v) + 3*t.m = 3*t.candidates.card := by
      have one (v) : n v + 1 = Fintype.card (O v) := by
        simpa using Fintype.card_congr (Classical.choice (occ v))
      have h := sum_congr (s₁:=univ) rfl (fun v _ => one v)
      rw [sum_add_distrib] at h
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
      exact h.trans t.incidenceCount
    rw [Fintype.card_coe] at dc
    have bound := t.candidateBound
    rw [Fintype.card_fin] at len
    have out := len.trans (outputMono (v':=9*(3*t.m)^3) (s':=7*(3*t.m)^3)
      (by omega) (by omega))
    exact ⟨_,t.candidateCover.trans e.symm,Or.inr ⟨D,pr,deterministic,by omega,by omega,out,rfl⟩⟩
  · have no : ¬ packs t := by
      intro pack
      obtain ⟨p,h⟩ := t.candidateCover.mp pack
      exact all fun v => ((h v).exists.imp fun _ a => a.2)
    refine ⟨reject,iff_of_false no ?_,Or.inl rfl⟩
    exact reject_infeasible

theorem boundedOutput :
    ∃ x : Instance, (packs t ↔ feasible x) ∧
      (encode unary x).length ≤ 26 + outputLimit (9*(3*t.m)^3) (7*(3*t.m)^3) := by
  obtain ⟨x,e,h⟩ := t.reduction
  refine ⟨x,e,?_⟩
  rcases h with rfl|⟨_,_,_,_,_,l,_⟩
  · have f : (encode unary reject).length = 26 := by decide
    rw [f]
    exact Nat.le_add_right _ _
  exact l.trans (Nat.le_add_left _ _)

end Triples
end Boundless.Curated.CS_A_ARCH_0053
namespace Boundless.Curated.CS_A_ARCH_0053
namespace StackCode
abbrev Heads := Fin 3 → Option Bool
def heads (s : Stacks) : Heads := fun i => (s i).head?
def applyTop (f : Heads → Stacks) (s : Stacks) : Stacks :=
  fun i => f (heads s) i ++ (s i).tail
def keep (h : Heads) : Stacks := fun i => (h i).toList
@[simp] theorem unchanged (s : Stacks) : applyTop keep s = s := by
  funext i
  simp only [applyTop,keep,heads]
  cases s i <;> rfl

inductive Code
| atom (f : Heads → Stacks)
| seq (a b : Code)
| loop (guard : Heads → Bool) (body : Code)

inductive Runs : Code → Stacks → Stacks → ℕ → Prop
| atom (f s) : Runs (.atom f) s (applyTop f s) 1
| seq {a b s t u n k} : Runs a s t n → Runs b t u k → Runs (.seq a b) s u (n+k)
| stop {g : Heads → Bool} {a s} : g (heads s) = false → Runs (.loop g a) s s 1
| more {g : Heads → Bool} {a s t u n k} : g (heads s) = true →
    Runs a s t n → Runs (.loop g a) t u k → Runs (.loop g a) s u (1+n+k)

def size : Code → ℕ
| .atom _ => 1
| .seq a b => size a + size b
| .loop _ a => 1 + size a

abbrev Table := ℕ → Heads → ℕ × Stacks
def assemble : Code → ℕ → ℕ → Table
| .atom f, _, exit => fun _ h => (exit,f h)
| .seq a b, pc, exit => fun i =>
    if i < pc + size a then assemble a pc (pc + size a) i
    else assemble b (pc + size a) exit i
| .loop g a, pc, exit => fun i =>
    if i = pc then fun h => (if g h then pc+1 else exit, keep h)
    else assemble a (pc+1) pc i

def step (T : Table) (q : ℕ × Stacks) : ℕ × Stacks :=
  let r := T q.1 (heads q.2)
  (r.1,fun i => r.2 i ++ (q.2 i).tail)

def Fits (T : Table) (a : Code) (pc exit : ℕ) :=
  ∀ i, pc ≤ i → i < pc + size a → T i = assemble a pc exit i

theorem run {a s t n} (r : Runs a s t n) (T : Table) (pc exit : ℕ)
    (fit : Fits T a pc exit) : (step T)^[n] (pc,s) = (exit,t) := by
  induction r generalizing pc exit with
  | atom f s =>
    have h := fit pc le_rfl (by simp [size])
    simp only [Function.iterate_one,step,h,assemble]
    rfl
  | @seq a b s t u n k _ _ ia ib =>
    simp only [Fits,size] at fit
    rw [add_comm n,Function.iterate_add_apply,ia pc (pc+size a) (by
      intro i l h
      rw [fit i l (by omega)];simp [assemble,h])]
    apply ib
    intro i l h
    rw [fit i (by omega) (by omega)];simp [assemble,show ¬ i < pc + size a by omega]
  | stop z =>
    have h := fit pc le_rfl (by simp [size])
    simp only [Function.iterate_one,step,h,assemble,ite_true,z,Bool.false_eq_true,ite_false]
    exact congrArg (fun w => (exit,w)) (unchanged _)
  | @more g a s t u n k z _ _ ia ib =>
    have h := fit pc le_rfl (by simp [size])
    have start : step T (pc,s) = (pc+1,s) := by
      simp only [step,h,assemble,ite_true,z]
      exact congrArg (fun w => (pc+1,w)) (unchanged _)
    rw [add_comm (1+n),Function.iterate_add_apply,add_comm 1,
      Function.iterate_add_apply,Function.iterate_one,start,ia (pc+1) pc (by
        intro i l hi
        rw [fit i (by omega) (by simp only [size];omega)];simp [assemble,show i ≠ pc by omega])]
    exact ib pc exit fit

def addr (a : Code) (i : ℕ) : Fin (size a + 1) := ⟨min i (size a),by omega⟩

def table (a : Code) : Table := fun i h =>
  if i < size a then assemble a 0 (size a) i h else (size a,keep h)

def compile (a : Code) : Machine :=
  ⟨size a+1,addr a 0,addr a (size a),fun i h =>
    let r := table a i.val h
    (addr a r.1,r.2)⟩

def project (a : Code) (q : ℕ × Stacks) : Fin (compile a).states × Stacks :=
  (addr a q.1,q.2)

theorem simulate (a : Code) :
    Function.Semiconj (project a) (step (table a)) (tick (compile a)) := by
  rintro ⟨i,s⟩
  by_cases l : i < size a
  · have ne : addr a i ≠ addr a (size a) := by
      intro eq
      have := congrArg Fin.val eq
      simp [addr] at this
      omega
    have v : (addr a i).val = i := min_eq_left l.le
    simp only [project,step,tick,compile,ne,ite_false,v]
    rfl
  · have eq : addr a i = addr a (size a) := Fin.ext (by simp [addr];omega)
    simp only [project,step,tick,compile,eq,ite_true,table,l,ite_false]
    exact congrArg (fun w => (addr a (size a),w)) (unchanged s)

theorem correct (a : Code) (d : ℕ) (input : Word) (out : Stacks) (n : ℕ)
    (r : Runs a (fun i => if i = 0 then input else []) out n)
    (bound : n ≤ (input.length+2)^d) :
    computes (compile a) d input (out 0) := by
  let init : Stacks := fun i => if i = 0 then input else []
  have fit : Fits (table a) a 0 (size a) := by
    intro i _ h
    simp only [zero_add] at h
    funext u
    simp [table,h]
  have e := (simulate a).iterate_right n (0,init)
  rw [show (step (table a))^[n] (0,init) = (size a,out) from run r _ _ _ fit] at e
  have fixed : tick (compile a) (project a (size a,out)) = project a (size a,out) := by
    simp [tick,project,compile]
  change ((tick (compile a))^[((input.length+2)^d)] (project a (0,init))).1 = _ ∧
    ((tick (compile a))^[((input.length+2)^d)] (project a (0,init))).2 0 = _
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le bound
  rw [hk,add_comm n,Function.iterate_add_apply,← e,Function.iterate_fixed fixed]
  exact ⟨rfl,rfl⟩

def readField : Code :=
  .seq (.loop (fun h => h 0 == some true)
    (.atom (fun h => ![[],true :: keep h 1,keep h 2])))
    (.atom (fun h => ![[],keep h 1,keep h 2]))

theorem readField_run (n : ℕ) (rest acc aux : Word) :
    Runs readField ![unary n ++ rest,acc,aux]
      ![rest,List.replicate n true ++ acc,aux] (2*n+2) := by
  have scan (k : ℕ) (a : Word) :
      Runs (.loop (fun h => h 0 == some true)
        (.atom (fun h => ![[],true :: keep h 1,keep h 2])))
        ![unary k ++ rest,a,aux] ![false :: rest,List.replicate k true ++ a,aux] (2*k+1) := by
    induction k generalizing a with
    | zero => exact Runs.stop rfl
    | succ k ih =>
      rw [show 2*(k+1)+1 = 1+1+(2*k+1) by omega]
      apply Runs.more (by simp [heads,unary,List.replicate_succ]) (Runs.atom _ _)
      have stepEq : applyTop (fun h => ![[],true :: keep h 1,keep h 2])
          ![unary (k+1) ++ rest,a,aux] = ![unary k ++ rest,true :: a,aux] := by
        funext i
        fin_cases i
        · simp [applyTop,unary,List.replicate_succ]
        · cases a <;> rfl
        · cases aux <;> rfl
      rw [stepEq,List.replicate_succ',List.append_assoc]
      exact ih (true :: a)
  refine Runs.seq (k:=1) (scan n acc) ?_
  generalize List.replicate n true ++ acc = w
  have e : applyTop (fun h => ![[],keep h 1,keep h 2]) ![false :: rest,w,aux] =
      ![rest,w,aux] := by
    funext i
    fin_cases i
    · rfl
    · cases w <;> rfl
    · cases aux <;> rfl
  exact e ▸ Runs.atom _ _

end StackCode
end Boundless.Curated.CS_A_ARCH_0053
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def transfer (copy : Bool) : Code :=
  .loop (fun h => h 0 == some true)
    (.atom (fun h => ![[],if copy then true :: keep h 1 else keep h 1,true :: keep h 2]))

theorem transfer_run (copy : Bool) (n : ℕ) (r a b : Word) :
    Runs (transfer copy) ![unary n ++ r,a,b]
      ![false :: r,if copy then List.replicate n true ++ a else a,List.replicate n true ++ b]
      (2*n+1) := by
  induction n generalizing a b with
  | zero => cases copy <;> exact Runs.stop rfl
  | succ n ih =>
    unfold transfer
    rw [show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    apply Runs.more (by simp [heads,unary,List.replicate_succ]) (Runs.atom _ _)
    have e : applyTop (fun h => ![[],if copy then true :: keep h 1 else keep h 1,true :: keep h 2])
        ![unary (n+1) ++ r,a,b] = ![unary n ++ r,if copy then true :: a else a,true :: b] := by
      funext i
      fin_cases i
      · simp [applyTop,unary,List.replicate_succ]
      · cases copy <;> cases a <;> rfl
      · cases b <;> rfl
    rw [e]
    cases copy <;> simp only [List.replicate_succ',List.append_assoc] <;> apply ih

def skip : Code :=
  .loop (fun h => h 1 == some true)
    (.seq (transfer false) (.atom (fun h => ![[],[],false :: keep h 2])))

theorem skip_run (xs : List ℕ) (r a b : Word) :
    Runs skip ![xs.flatMap unary ++ r,unary xs.length ++ a,b]
      ![r,false :: a,(xs.flatMap unary).reverse ++ b]
      (2*(xs.flatMap unary).length+xs.length+1) := by
  induction xs generalizing b with
  | nil => exact Runs.stop rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_cons,List.reverse_append,List.append_assoc,
      List.length_append]
    have l : (unary x).length = x+1 := by simp [unary]
    rw [show 2*((unary x).length+(xs.flatMap unary).length)+(xs.length+1)+1 =
      1+(2*x+1+1)+(2*(xs.flatMap unary).length+xs.length+1) by omega]
    unfold skip
    have e : unary (xs.length+1) ++ a = true :: (unary xs.length ++ a) := by
      simp [unary,List.replicate_succ]
    rw [e]
    have pop (u v w : Word) :
        Runs (.atom (fun h => ![[],[],false :: keep h 2]))
          ![false :: u,true :: v,w] ![u,v,false :: w] 1 := by
      have eq : applyTop (fun h => ![[],[],false :: keep h 2]) ![false :: u,true :: v,w] =
          ![u,v,false :: w] := by
        funext i
        fin_cases i <;> cases w <;> rfl
      exact eq ▸ Runs.atom _ _
    refine Runs.more rfl (Runs.seq (transfer_run false x _ _ _) (pop _ _ _)) ?_
    have rev : (unary x).reverse ++ b = false :: (List.replicate x true ++ b) := by
      simp [unary]
    rw [rev]
    exact ih _

def restore : Code :=
  .loop (fun h => (h 2).isSome)
    (.atom (fun h => ![keep h 2 ++ keep h 0,keep h 1,[]]))

theorem restore_run (w r a : Word) :
    Runs restore ![r,a,w] ![w.reverse ++ r,a,[]] (2*w.length+1) := by
  induction w generalizing r with
  | nil => exact Runs.stop rfl
  | cons x w ih =>
    rw [List.length_cons,show 2*(w.length+1)+1 = 1+1+(2*w.length+1) by omega]
    unfold restore
    apply Runs.more rfl (Runs.atom _ _)
    have eq : applyTop (fun h => ![keep h 2 ++ keep h 0,keep h 1,[]]) ![r,a,x :: w] =
        ![x :: r,a,w] := by
      funext i
      fin_cases i <;> cases r <;> cases a <;> rfl
    rw [eq,List.reverse_cons,List.append_assoc]
    exact ih _

def lookup : Code := .seq skip (.seq (transfer true) restore)

theorem lookup_run (xs : List ℕ) (n : ℕ) (r a : Word) :
    Runs lookup ![xs.flatMap unary ++ (unary n ++ r),unary xs.length ++ a,[]]
      ![xs.flatMap unary ++ (unary n ++ r),unary n ++ a,[]]
      (4*((xs.flatMap unary).length+n)+xs.length+3) := by
  let w := List.replicate n true ++ ((xs.flatMap unary).reverse ++ [])
  have len : w.length = n+(xs.flatMap unary).length := by simp [w]
  rw [show 4*((xs.flatMap unary).length+n)+xs.length+3 =
    (2*(xs.flatMap unary).length+xs.length+1)+(2*n+1+(2*w.length+1)) by omega]
  refine Runs.seq (skip_run xs _ _ _) (Runs.seq (transfer_run true n _ _ _) ?_)
  simpa [w,unary,List.append_assoc] using restore_run w (false :: r) (unary n ++ a)

theorem lookup_list (l : List ℕ) (i : ℕ) (h : i < l.length) (a : Word) :
    ∃ k ≤ 5*(l.flatMap unary).length,
      Runs lookup ![l.flatMap unary,unary i ++ a,[]]
        ![l.flatMap unary,unary l[i] ++ a,[]] k := by
  have split : l = l.take i ++ (l[i] :: l.drop (i+1)) := by
    rw [← List.drop_eq_getElem_cons h,List.take_append_drop]
  have e := congrArg (List.flatMap unary) split
  simp only [List.flatMap_append,List.flatMap_cons] at e
  have len : ∀ xs : List ℕ,xs.length ≤ (xs.flatMap unary).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons,List.flatMap_cons,List.length_append]
      have : (unary x).length = x+1 := by simp [unary]
      omega
  have p := len (l.take i)
  have q : (unary l[i]).length = l[i]+1 := by simp [unary]
  refine ⟨4*(((l.take i).flatMap unary).length+l[i])+(l.take i).length+3,?_,?_⟩
  · rw [e,List.length_append,List.length_append];omega
  · rw [e]
    simpa only [List.length_take_of_le h.le] using
      lookup_run (l.take i) l[i] ((l.drop (i+1)).flatMap unary) a

theorem lookup_item (t : Triples) (i : Fin (3*t.m)) (a : Word) :
    let input := unary t.m ++ unary t.target ++ (List.ofFn t.item).flatMap unary
    ∃ k ≤ 5*input.length, Runs lookup ![input,unary (i.val+2) ++ a,[]]
      ![input,unary (t.item i) ++ a,[]] k := by
  have h : i.val+2 < (t.m :: t.target :: List.ofFn t.item).length := by
    simp only [List.length_cons,List.length_ofFn];omega
  simpa [List.flatMap_cons,List.append_assoc] using
    lookup_list (t.m :: t.target :: List.ofFn t.item) (i.val+2) h a

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def cancel : Code :=
  .loop (fun h => h 1 == some true && h 2 == some true)
    (.atom fun h => ![keep h 0,[],[]])

theorem cancel_run (x y : ℕ) (r a : Word) :
    Runs cancel ![r,unary x ++ a,unary y]
      ![r,unary (x-y) ++ a,unary (y-x)] (2*min x y+1) := by
  induction x generalizing y with
  | zero =>
    simp only [Nat.zero_sub,Nat.sub_zero,Nat.zero_min,mul_zero]
    exact Runs.stop rfl
  | succ x ih =>
    cases y with
    | zero =>
      simp only [Nat.zero_sub,Nat.sub_zero,Nat.min_zero,mul_zero]
      exact Runs.stop (by simp [heads,unary,List.replicate_succ])
    | succ y =>
      rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub,
        show 2*min (x+1) (y+1)+1 = 1+1+(2*min x y+1) by omega]
      unfold cancel
      apply Runs.more (by simp [heads,unary,List.replicate_succ]) (Runs.atom _ _)
      have e : applyTop (fun h => ![keep h 0,[],[]]) ![r,unary (x+1) ++ a,unary (y+1)] =
          ![r,unary x ++ a,unary y] := by
        funext i
        fin_cases i
        · cases r <;> rfl
        all_goals simp [applyTop,unary,List.replicate_succ]
      rw [e]
      exact ih _

def drain : Code :=
  .loop (fun h => h 1 == some true || h 2 == some true)
    (.atom fun h => ![keep h 0,if h 1 == some true then [] else keep h 1,
      if h 2 == some true then [] else keep h 2])

theorem drain_run (x y : ℕ) (r a : Word) :
    Runs drain ![r,unary x ++ a,unary y] ![r,false :: a,[false]] (2*max x y+1) := by
  by_cases z : x = 0 ∧ y = 0
  · obtain ⟨rfl,rfl⟩ := z
    exact Runs.stop rfl
  rw [show 2*max x y+1 = 1+1+(2*max (x-1) (y-1)+1) by omega]
  unfold drain
  apply Runs.more (by cases x <;> cases y <;> simp_all [heads,unary,List.replicate_succ]) (Runs.atom _ _)
  have e : applyTop (fun h => ![keep h 0,if h 1 == some true then [] else keep h 1,
      if h 2 == some true then [] else keep h 2]) ![r,unary x ++ a,unary y] =
      ![r,unary (x-1) ++ a,unary (y-1)] := by
    funext i
    fin_cases i
    · cases r <;> rfl
    · cases x <;> simp [applyTop,keep,heads,unary,List.replicate_succ]
    · cases y <;> simp [applyTop,keep,heads,unary,List.replicate_succ]
  rw [e]
  exact drain_run _ _ _ _
termination_by x+y
decreasing_by omega

def flag (h : Heads) : Stacks :=
  ![(h 1 == some false && h 2 == some false) :: keep h 0,keep h 1,keep h 2]

def compareFields : Code :=
  .seq cancel (.seq (.atom flag) (.seq drain (.atom fun h => ![keep h 0,[],[]])))

theorem compare_run (x y : ℕ) (r a : Word) :
    Runs compareFields ![r,unary x ++ a,unary y] ![decide (x=y) :: r,a,[]]
      (2*max x y+4) := by
  have eq : applyTop flag ![r,unary (x-y) ++ a,unary (y-x)] =
      ![decide (x=y) :: r,unary (x-y) ++ a,unary (y-x)] := by
    have test (n : ℕ) (b : Word) :
        ((unary n ++ b).head? == some false) = decide (n=0) := by
      cases n <;> simp [unary,List.replicate_succ]
    have h := test (y-x) []
    rw [List.append_nil] at h
    have e : (decide (x-y=0) && decide (y-x=0)) = decide (x=y) := by
      by_cases q : x = y
      · simp [q]
      rcases lt_or_gt_of_ne q with l|l
      · simp [q,show y-x ≠ 0 by omega]
      · simp [q,show x-y ≠ 0 by omega]
    funext i
    fin_cases i
    · change ((((unary (x-y) ++ a).head? == some false) && ((unary (y-x)).head? == some false)) :: r.head?.toList) ++ r.tail = decide (x=y) :: r
      rw [test,h,e]
      cases r <;> rfl
    · exact congrFun (unchanged ![r,unary (x-y) ++ a,unary (y-x)]) 1
    · exact congrFun (unchanged ![r,unary (x-y) ++ a,unary (y-x)]) 2
  rw [show 2*max x y+4 = 2*min x y+1+(1+(2*max (x-y) (y-x)+1+1)) by omega]
  refine Runs.seq (cancel_run x y r a) (Runs.seq (Runs.atom _ _) ?_)
  rw [eq]
  refine Runs.seq (drain_run _ _ _ _) ?_
  have pop (b : Bool) : applyTop (fun h => ![keep h 0,[],[]]) ![b :: r,false :: a,[false]] = ![b :: r,a,[]] := by
    funext i;fin_cases i <;> rfl
  exact pop (decide (x=y)) ▸ Runs.atom _ _

def sumTest : Code := .seq readField (.seq readField (.seq readField compareFields))

theorem sumTest_run (x y z t : ℕ) (r a : Word) :
    Runs sumTest ![unary x ++ (unary y ++ (unary z ++ r)),false :: a,unary t]
      ![decide (x+y+z=t) :: r,a,[]] (2*(x+y+z)+2*max (x+y+z) t+10) := by
  rw [show 2*(x+y+z)+2*max (x+y+z) t+10 =
    2*x+2+(2*y+2+(2*z+2+(2*max (x+y+z) t+4))) by omega]
  refine Runs.seq (readField_run x _ _ _) (Runs.seq (readField_run y _ _ _)
    (Runs.seq (readField_run z _ _ _) ?_))
  have e : List.replicate z true ++ (List.replicate y true ++ (List.replicate x true ++ (false :: a))) =
      unary (x+y+z) ++ a := by
    rw [show x+y+z=z+(y+x) by omega]
    simp only [unary,List.replicate_add,List.append_assoc,List.cons_append,List.nil_append]
  rw [e]
  exact compare_run _ _ _ _

theorem candidate_run (t : Triples) (i j k : Fin (3*t.m))
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (r a : Word) :
    ∃ n ≤ 6*t.target+10,
      Runs sumTest ![unary (t.item i) ++ (unary (t.item j) ++ (unary (t.item k) ++ r)),
        false :: a,unary t.target]
        ![decide ({i,j,k} ∈ t.candidates) :: r,a,[]] n := by
  have h : ({i,j,k} : Finset _) ∈ t.candidates ↔
      t.item i + t.item j + t.item k = t.target := by
    rw [Triples.mem_candidates]
    have c : ({i,j,k} : Finset _).card = 3 :=
      Finset.card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩
    simp [c,ij,ik,jk,add_assoc]
  have hi := (t.size i).2
  have hj := (t.size j).2
  have hk := (t.size k).2
  have e : decide ({i,j,k} ∈ t.candidates) =
      decide (t.item i + t.item j + t.item k = t.target) := by simp [h]
  rw [e]
  exact ⟨_,by omega,sumTest_run _ _ _ _ _ _⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def push (x y z : Word) : Code :=
  .atom fun h => ![x ++ keep h 0,y ++ keep h 1,z ++ keep h 2]

theorem push_run (x y z r a b : Word) :
    Runs (push x y z) ![r,a,b] ![x ++ r,y ++ a,z ++ b] 1 := by
  have e : applyTop (fun h => ![x ++ keep h 0,y ++ keep h 1,z ++ keep h 2]) ![r,a,b] =
      ![x ++ r,y ++ a,z ++ b] := by
    funext i
    fin_cases i <;> cases r <;> cases a <;> cases b <;> simp [applyTop,keep,heads]
  exact e ▸ Runs.atom _ _

def marks (aux : Bool) : Code :=
  .loop (fun h => h 1 == some true) (.atom fun h =>
    ![if aux then keep h 0 else true :: keep h 0,[],
      if aux then true :: keep h 2 else keep h 2])

theorem marks_run (aux : Bool) (n : ℕ) (r a b : Word) :
    Runs (marks aux) ![r,unary n ++ a,b]
      ![if aux then r else List.replicate n true ++ r,false :: a,
        if aux then List.replicate n true ++ b else b] (2*n+1) := by
  induction n generalizing r b with
  | zero => cases aux <;> exact Runs.stop rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    unfold marks
    apply Runs.more (by simp [heads,unary,List.replicate_succ]) (Runs.atom _ _)
    have e : applyTop (fun h => ![if aux then keep h 0 else true :: keep h 0,[],
        if aux then true :: keep h 2 else keep h 2]) ![r,unary (n+1) ++ a,b] =
        ![if aux then r else true :: r,unary n ++ a,if aux then true :: b else b] := by
      funext i
      fin_cases i
      · cases aux <;> cases r <;> rfl
      · simp [applyTop,unary,List.replicate_succ]
      · cases aux <;> cases b <;> rfl
    rw [e]
    cases aux <;> simp only [List.replicate_succ',List.append_assoc] <;> apply ih

def stageItem (d : ℕ) := Code.seq (push [] (List.replicate (d+2) true) [])
  (.seq lookup (.seq (push [false] [] []) (.seq (marks false)
    (.atom fun h => ![keep h 0,[],keep h 2]))))

def raw (t : Triples) := t.m :: t.target :: List.ofFn t.item
def dataWord (t : Triples) := (raw t).flatMap unary

theorem stage_run (t : Triples) (i : Fin (3*t.m)) (xs : List ℕ) (a : Word) :
    let w := xs.flatMap unary ++ dataWord t
    ∃ n ≤ 5*w.length + 2*t.item i + 4,
      Runs (stageItem xs.length) ![w,unary i.val ++ a,[]]
        ![unary (t.item i) ++ w,a,[]] n := by
  let l := xs ++ raw t
  have h : xs.length + (i.val+2) < l.length := by
    simp only [l,raw,List.length_append,List.length_cons,List.length_ofFn];omega
  obtain ⟨k,b,r⟩ := lookup_list l _ h a
  have e : l[xs.length+(i.val+2)] = t.item i := by
    simp [l,List.getElem_append_right,raw]
  rw [e] at r
  simp only [l,List.flatMap_append] at r b
  have add : List.replicate (xs.length+2) true ++ (unary i.val ++ a) =
      unary (xs.length+(i.val+2)) ++ a := by
    rw [show xs.length+(i.val+2)=xs.length+2+i.val by omega]
    simp only [unary,List.replicate_add,List.append_assoc]
  dsimp only [dataWord]
  refine ⟨1+(k+(1+(2*t.item i+1+1))),by omega,?_⟩
  refine Runs.seq (push_run _ _ _ _ _ _) ?_
  simp only [List.nil_append,add]
  refine Runs.seq r (Runs.seq (push_run _ _ _ _ _ _) (Runs.seq (marks_run false _ _ _ _) ?_))
  have pop (u : Word) : applyTop (fun h => ![keep h 0,[],keep h 2]) ![u,false :: a,[]] =
      ![u,a,[]] := by funext j;fin_cases j <;> cases u <;> rfl
  simp only [Bool.false_eq_true,ite_false,List.cons_append,List.nil_append]
  simp only [unary,List.append_assoc,List.cons_append,List.nil_append]
  exact pop _ ▸ Runs.atom _ _

def stageTarget := Code.seq (push [] (unary 4) [])
  (.seq lookup (.seq (push [] [] [false]) (marks true)))

theorem target_run (t : Triples) (x y z : ℕ) (a : Word) :
    let w := unary x ++ (unary y ++ (unary z ++ dataWord t))
    ∃ n ≤ 5*w.length + 2*t.target + 3,
      Runs stageTarget ![w,a,[]] ![w,false :: a,unary t.target] n := by
  obtain ⟨k,b,r⟩ := lookup_list (x :: y :: z :: raw t) 4 (by simp [raw]) a
  simp only [raw,List.flatMap_cons,List.getElem_cons_succ,List.getElem_cons_zero] at b r
  dsimp only [dataWord,raw,List.flatMap_cons]
  refine ⟨1+(k+(1+(2*t.target+1))),by simp only [List.flatMap_cons];omega,?_⟩
  refine Runs.seq (push_run _ _ _ _ _ _) (Runs.seq r (Runs.seq (push_run _ _ _ _ _ _) ?_))
  exact marks_run true _ _ _ _

def testIndices := Code.seq (stageItem 0) (.seq (stageItem 1)
  (.seq (stageItem 2) (.seq stageTarget sumTest)))

theorem testIndices_run (t : Triples) (i j k : Fin (3*t.m))
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a : Word) :
    ∃ n ≤ 46*(dataWord t).length+55,
      Runs testIndices ![dataWord t,unary k.val ++ (unary j.val ++ (unary i.val ++ a)),[]]
        ![decide ({i,j,k} ∈ t.candidates) :: dataWord t,a,[]] n := by
  obtain ⟨u,hu,ru⟩ := stage_run t k [] (unary j.val ++ (unary i.val ++ a))
  obtain ⟨v,hv,rv⟩ := stage_run t j [t.item k] (unary i.val ++ a)
  obtain ⟨w,hw,rw'⟩ := stage_run t i [t.item j,t.item k] a
  obtain ⟨d,hd,rd⟩ := target_run t (t.item i) (t.item j) (t.item k) a
  obtain ⟨e,he,re⟩ := candidate_run t i j k ij ik jk (dataWord t) a
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append,List.append_assoc] at *
  refine ⟨_,?_,Runs.seq ru (Runs.seq rv (Runs.seq rw' (Runs.seq rd re)))⟩
  have l (m : ℕ) : (unary m).length = m+1 := by simp [unary]
  have ht : t.target ≤ (dataWord t).length := by
    simp only [dataWord,raw,List.flatMap_cons,List.length_append,l];omega
  have hi := (t.size i).2
  have hj := (t.size j).2
  have hk := (t.size k).2
  simp only [List.length_append,l] at hv hw hd
  omega

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def shuttle (back : Bool) : Code :=
  .loop (fun h => (h (if back then 2 else 1)).isSome)
    (.atom fun h => ![keep h 0,if back then keep h 2 ++ keep h 1 else [],
      if back then [] else keep h 1 ++ keep h 2])

theorem shuttle_run (back : Bool) (r a b : Word) :
    Runs (shuttle back) ![r,if back then b else a,if back then a else b]
      ![r,if back then a.reverse ++ b else [],if back then [] else a.reverse ++ b]
      (2*a.length+1) := by
  induction a generalizing b with
  | nil => cases back <;> exact Runs.stop rfl
  | cons x a ih =>
    rw [List.length_cons,show 2*(a.length+1)+1 = 1+1+(2*a.length+1) by omega]
    unfold shuttle
    apply Runs.more (by cases back <;> rfl) (Runs.atom _ _)
    have e : applyTop (fun h => ![keep h 0,if back then keep h 2 ++ keep h 1 else [],
        if back then [] else keep h 1 ++ keep h 2])
        ![r,if back then b else x :: a,if back then x :: a else b] =
        ![r,if back then x :: b else a,if back then a else x :: b] := by
      funext i
      fin_cases i <;> cases back <;> cases r <;> cases b <;> rfl
    rw [e,List.reverse_cons,List.append_assoc]
    exact ih _

def saveBit := Code.seq (shuttle false) (.seq (.atom fun h => ![[],keep h 0,keep h 2])
  (shuttle true))

theorem saveBit_run (x : Bool) (r a : Word) :
    Runs saveBit ![x :: r,a,[]] ![r,a ++ [x],[]] (4*a.length+3) := by
  have e : applyTop (fun h => ![[],keep h 0,keep h 2]) ![x :: r,[],a.reverse] =
      ![r,[x],a.reverse] := by
    funext i
    fin_cases i <;> cases a.reverse <;> rfl
  rw [show 4*a.length+3 = 2*a.length+1+(1+(2*a.reverse.length+1)) by
    rw [List.length_reverse];omega]
  refine Runs.seq (shuttle_run false _ _ _) (Runs.seq (Runs.atom _ _) ?_)
  simp only [Bool.false_eq_true,ite_false,List.append_nil,e]
  simpa using shuttle_run true r a.reverse [x]

structure Query (t : Triples) where
  i : Fin (3*t.m)
  j : Fin (3*t.m)
  k : Fin (3*t.m)
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

variable {t : Triples}
def frame (q : Query t) : Word :=
  true :: (unary q.k.val ++ (unary q.j.val ++ unary q.i.val))
def answer (q : Query t) := decide ({q.i,q.j,q.k} ∈ t.candidates)
def stream (qs : List (Query t)) (a : Word) := qs.flatMap frame ++ (false :: a)

def batchTest := Code.loop (fun h => h 1 == some true)
  (.seq (.atom fun h => ![keep h 0,[],keep h 2]) (.seq testIndices saveBit))

theorem batch_run (qs : List (Query t)) (a : Word) :
    ∃ n ≤ qs.length*(46*(dataWord t).length+60+4*(stream qs a).length)+1,
      Runs batchTest ![dataWord t,stream qs a,[]]
        ![dataWord t,false :: (a ++ qs.map answer),[]] n := by
  induction qs generalizing a with
  | nil => simp only [List.map_nil,List.append_nil];exact ⟨1,by simp,Runs.stop rfl⟩
  | cons q qs ih =>
    obtain ⟨n,b,r⟩ := testIndices_run t q.i q.j q.k q.ij q.ik q.jk (stream qs a)
    obtain ⟨m,c,s⟩ := ih (a ++ [answer q])
    have l : (stream qs (a ++ [answer q])).length ≤ (stream (q :: qs) a).length := by
      simp [stream,frame];omega
    have l' : (stream qs a).length ≤ (stream (q :: qs) a).length := by
      simp [stream]
    refine ⟨1+(1+(n+(4*(stream qs a).length+3)))+m,?_,?_⟩
    · rw [List.length_cons,add_mul,one_mul]
      have := Nat.mul_le_mul_left qs.length
        (Nat.add_le_add_left (Nat.mul_le_mul_left 4 l) (46*(dataWord t).length+60))
      omega
    have pop (v : Word) : applyTop (fun h => ![keep h 0,[],keep h 2])
        ![dataWord t,true :: v,[]] = ![dataWord t,v,[]] := by
      funext i;fin_cases i <;> cases dataWord t <;> rfl
    have eq : stream (q :: qs) a = true :: (unary q.k.val ++ (unary q.j.val ++
        (unary q.i.val ++ stream qs a))) := by simp [stream,frame,List.append_assoc]
    rw [eq]
    unfold batchTest
    refine Runs.more (t:=![dataWord t,stream qs a ++ [answer q],[]]) rfl (Runs.seq (Runs.atom _ _) ?_) ?_
    · rw [pop]
      exact Runs.seq r (saveBit_run _ _ _)
    · simpa [stream,List.append_assoc,batchTest] using s

def distinctTuples (t : Triples) :=
  (Finset.univ : Finset (Fin (3*t.m) × Fin (3*t.m) × Fin (3*t.m))).filter
    fun x => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2

def fromTuple (x : ↥(distinctTuples t)) : Query t :=
  let h := (Finset.mem_filter.mp x.property).2
  ⟨x.val.1,x.val.2.1,x.val.2.2,h.1,h.2.1,h.2.2⟩

noncomputable def queries (t : Triples) :=
  (distinctTuples t).attach.toList.map fromTuple

theorem queries_cover (S : Finset (Fin (3*t.m))) :
    S ∈ t.candidates ↔ ∃ q ∈ queries t, answer q = true ∧ S = {q.i,q.j,q.k} := by
  constructor
  · intro h
    obtain ⟨i,j,k,a,b,c,rfl⟩ := Finset.card_eq_three.mp ((t.mem_candidates _).mp h).1
    let x : ↥(distinctTuples t) :=
      ⟨(i,j,k),Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b,c⟩⟩
    exact ⟨fromTuple x,List.mem_map.mpr ⟨x,by simp,rfl⟩,decide_eq_true h,rfl⟩
  · rintro ⟨q,_,a,rfl⟩
    exact of_decide_eq_true a

theorem fullBatch (t : Triples) :
    let N := 3*t.m
    ∃ n ≤ N^3*(46*(dataWord t).length+60+4*(N^3*(3*N+1)+1))+1,
      Runs batchTest ![dataWord t,stream (queries t) [],[]]
        ![dataWord t,false :: (queries t).map answer,[]] n := by
  have count : (queries t).length ≤ (3*t.m)^3 := by
    simp only [queries,List.length_map,Finset.length_toList,Finset.card_attach]
    apply (Finset.card_filter_le _ _).trans
    simp [pow_succ,mul_assoc]
  have size (l : List (Query t)) : (l.flatMap frame).length ≤ l.length*(3*(3*t.m)+1) := by
    induction l with
    | nil => simp
    | cons q l ih =>
      have f : (frame q).length ≤ 3*(3*t.m)+1 := by
        simp [frame,unary];omega
      rw [List.flatMap_cons,List.length_append,List.length_cons,add_mul,one_mul]
      omega
  obtain ⟨n,b,r⟩ := batch_run (queries t) []
  refine ⟨n,b.trans ?_,r⟩
  have len : (stream (queries t) []).length ≤ (3*t.m)^3*(3*(3*t.m)+1)+1 := by
    rw [stream,List.length_append]
    exact Nat.add_le_add_right ((size _).trans (Nat.mul_le_mul_right _ count)) 1
  gcongr
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def dropHead := Code.atom fun h => ![[],keep h 1,keep h 2]

theorem drop_run (x : Bool) (r a : Word) :
    Runs dropHead ![x :: r,a,[]] ![r,a,[]] 1 := by
  have e : applyTop (fun h => ![[],keep h 1,keep h 2]) ![x :: r,a,[]] =
      ![r,a,[]] := by funext i;fin_cases i <;> cases a <;> rfl
  exact e ▸ Runs.atom _ _

def duplicate := Code.seq (push [] [false] []) (.seq (transfer true)
  (.seq restore (.seq (push [false] [] []) (.seq (marks false)
    (.atom fun h => ![keep h 0,[],keep h 2])))))

theorem duplicate_run (n : ℕ) (r a : Word) :
    Runs duplicate ![unary n ++ r,a,[]] ![unary n ++ (unary n ++ r),a,[]] (6*n+6) := by
  let w := List.replicate n true
  have len : w.length = n := List.length_replicate
  rw [show 6*n+6 = 1+(2*n+1+(2*w.length+1+(1+(2*n+1+1)))) by omega]
  refine Runs.seq (push_run _ _ _ _ _ _) (Runs.seq (transfer_run true n r _ _) ?_)
  simp only [ite_true,List.nil_append,List.append_nil,List.cons_append]
  have restoreEq : w.reverse ++ (false :: r) = unary n ++ r := by simp [w,unary]
  have step := restore_run w (false :: r) (unary n ++ a)
  rw [restoreEq] at step
  have e : List.replicate n true ++ (false :: a) = unary n ++ a := by simp [unary]
  rw [e]
  refine Runs.seq step (Runs.seq (push_run _ _ _ _ _ _) (Runs.seq (marks_run false n _ _ _) ?_))
  have pop (u : Word) : applyTop (fun h => ![keep h 0,[],keep h 2]) ![u,false :: a,[]] =
      ![u,a,[]] := by funext i;fin_cases i <;> cases u <;> rfl
  simp only [unary,List.append_assoc,List.cons_append,List.nil_append,Bool.false_eq_true,ite_false]
  exact pop _ ▸ Runs.atom _ _

def down (body : Code) := Code.seq
  (.loop (fun h => h 0 == some true) (.seq dropHead body)) dropHead

theorem down_run (body : Code) (n limit : ℕ) (r : Word) (emit : ℕ → Word)
    (step : ∀ i < n, ∀ a, ∃ k ≤ limit,
      Runs body ![unary i ++ r,a,[]] ![unary i ++ r,emit i ++ a,[]] k)
    (a : Word) :
    ∃ k ≤ n*(limit+2)+2, Runs (down body) ![unary n ++ r,a,[]]
      ![r,(List.range n).flatMap emit ++ a,[]] k := by
  have go (m : ℕ) (h : m ≤ n) (b : Word) :
      ∃ k ≤ m*(limit+2)+1, Runs (.loop (fun h => h 0 == some true) (.seq dropHead body))
        ![unary m ++ r,b,[]] ![false :: r,(List.range m).flatMap emit ++ b,[]] k := by
    induction m generalizing b with
    | zero => exact ⟨1,by simp,Runs.stop rfl⟩
    | succ m ih =>
      obtain ⟨k,bk,rk⟩ := step m h b
      obtain ⟨j,bj,rj⟩ := ih (by omega) (emit m ++ b)
      have e : unary (m+1) ++ r = true :: (unary m ++ r) := by simp [unary,List.replicate_succ]
      rw [e,List.range_succ,List.flatMap_append]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
      exact ⟨_,by rw [Nat.succ_mul];omega,Runs.more rfl (Runs.seq (drop_run _ _ _) rk) rj⟩
  obtain ⟨k,bk,rk⟩ := go n le_rfl a
  exact ⟨_,by omega,Runs.seq rk (drop_run _ _ _)⟩

def fetch (d : ℕ) := Code.seq (push [] (unary d) []) lookup

theorem fetch_run (xs : List ℕ) (n : ℕ) (r a : Word) :
    let w := xs.flatMap unary ++ (unary n ++ r)
    Runs (fetch xs.length) ![w,a,[]] ![w,unary n ++ a,[]]
      (1+(4*((xs.flatMap unary).length+n)+xs.length+3)) :=
  Runs.seq (push_run _ _ _ _ _ _) (lookup_run xs n r a)

def emitFrame := Code.seq (fetch 0) (.seq (fetch 1) (.seq (fetch 2) (push [] [true] [])))
def tripleBits (k j i : ℕ) := true :: (unary k ++ (unary j ++ unary i))
def blockBits (k j : ℕ) := (List.range j).flatMap (tripleBits k j)
def rowBits (k : ℕ) := (List.range k).flatMap (blockBits k)
def allBits (n : ℕ) := (List.range n).flatMap rowBits

theorem emit_run (k j i : ℕ) (r a : Word) (ij : i < j) (jk : j < k) :
    let w := unary i ++ (unary j ++ (unary k ++ r))
    ∃ c ≤ 24*k+28, Runs emitFrame ![w,a,[]] ![w,tripleBits k j i ++ a,[]] c := by
  have x := fetch_run [] i (unary j ++ (unary k ++ r)) a
  have y := fetch_run [i] j (unary k ++ r) (unary i ++ a)
  have z := fetch_run [i,j] k r (unary j ++ (unary i ++ a))
  simp only [List.flatMap_nil,List.flatMap_cons,List.nil_append,List.append_nil,
    List.append_assoc,List.length_nil,List.length_cons] at x y z
  have l (m) : (unary m).length = m+1 := by simp [unary]
  simp only [tripleBits,List.cons_append,List.append_assoc]
  refine ⟨_,?_,Runs.seq x (Runs.seq y (Runs.seq z (push_run [] [true] [] _ _ _)))⟩
  simp only [List.length_append,l];omega

def nest (body : Code) := Code.seq duplicate (down body)

theorem nest_run (body : Code) (n limit : ℕ) (r : Word) (emit : ℕ → Word)
    (step : ∀ i < n, ∀ a, ∃ k ≤ limit,
      Runs body ![unary i ++ (unary n ++ r),a,[]]
        ![unary i ++ (unary n ++ r),emit i ++ a,[]] k) (a : Word) :
    ∃ k ≤ 6*n+6+(n*(limit+2)+2), Runs (nest body) ![unary n ++ r,a,[]]
      ![unary n ++ r,(List.range n).flatMap emit ++ a,[]] k := by
  obtain ⟨k,b,h⟩ := down_run body n limit _ emit step a
  exact ⟨_,by omega,Runs.seq (duplicate_run _ _ _) h⟩

def generate := down (nest (nest emitFrame))
def nestCost (n c : ℕ) := 6*n+6+(n*(c+2)+2)

theorem generate_run (n : ℕ) (r a : Word) :
    ∃ c ≤ n*(nestCost n (nestCost n (24*n+28))+2)+2,
      Runs generate ![unary n ++ r,a,[]] ![r,allBits n ++ a,[]] c := by
  apply down_run
  intro k kn b
  obtain ⟨c,h,u⟩ := nest_run (nest emitFrame) k (nestCost n (24*n+28)) r (blockBits k) (by
    intro j jk d
    obtain ⟨m,mh,v⟩ := nest_run emitFrame j (24*n+28) (unary k ++ r) (tripleBits k j) (by
      intro i ij e
      obtain ⟨p,ph,z⟩ := emit_run k j i r e ij jk
      exact ⟨p,by omega,z⟩) d
    exact ⟨m,mh.trans (by unfold nestCost;gcongr <;> omega),v⟩) b
  exact ⟨c,h.trans (by unfold nestCost;gcongr),u⟩

def timesThree := Code.loop (fun h => h 1 == some true)
  (.atom fun h => ![true :: true :: true :: keep h 0,[],[]])

theorem timesThree_run (m : ℕ) (r : Word) :
    Runs timesThree ![r,unary m,[]] ![List.replicate (3*m) true ++ r,[false],[]]
      (2*m+1) := by
  induction m generalizing r with
  | zero => exact Runs.stop rfl
  | succ m ih =>
    rw [show 2*(m+1)+1=1+1+(2*m+1) by omega]
    unfold timesThree
    apply Runs.more (by simp [heads,unary,List.replicate_succ]) (Runs.atom _ _)
    have e : applyTop (fun h => ![true :: true :: true :: keep h 0,[],[]])
        ![r,unary (m+1),[]] = ![true :: true :: true :: r,unary m,[]] := by
      funext i
      fin_cases i
      · cases r <;> rfl
      · simp [applyTop,unary,List.replicate_succ]
      · rfl
    rw [e,Nat.mul_succ,List.replicate_add,List.append_assoc]
    exact ih _

def buildStream := Code.seq (push [] [false] []) (.seq (transfer true)
  (.seq restore (.seq (push [false] [] []) (.seq timesThree generate))))

theorem build_run (t : Triples) :
    let n := 3*t.m
    ∃ c ≤ 6*t.m+5+(n*(nestCost n (nestCost n (24*n+28))+2)+2),
      Runs buildStream ![dataWord t,[],[]] ![dataWord t,allBits n ++ [false],[]] c := by
  let r := unary t.target ++ (List.ofFn t.item).flatMap unary
  have e : dataWord t = unary t.m ++ r := rfl
  obtain ⟨c,h,u⟩ := generate_run (3*t.m) (dataWord t) [false]
  have g := restore_run (List.replicate t.m true) (false :: r) (unary t.m)
  rw [List.reverse_replicate,List.length_replicate] at g
  have z : List.replicate t.m true ++ (false :: r) = dataWord t := by rw [e];simp [unary]
  rw [z] at g
  refine ⟨1+(2*t.m+1+(2*t.m+1+(1+(2*t.m+1+c)))),by omega,?_⟩
  refine Runs.seq (push_run _ _ _ _ _ _) (Runs.seq (transfer_run true t.m r _ _) ?_)
  simp only [ite_true,List.append_nil]
  refine Runs.seq g (Runs.seq (push_run _ _ _ _ _ _) (Runs.seq (timesThree_run _ _) ?_))
  simpa [unary] using u
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def ordered (k : Fin (3*t.m)) (j : Fin k.val) (i : Fin j.val) : Query t :=
  ⟨⟨i.val,by omega⟩,⟨j.val,by omega⟩,k,
    fun e => (ne_of_lt i.isLt) (congrArg Fin.val e),
    fun e => (ne_of_lt (lt_trans i.isLt j.isLt)) (congrArg Fin.val e),
    fun e => (ne_of_lt j.isLt) (congrArg Fin.val e)⟩

def canonical (t : Triples) :=
  (List.finRange (3*t.m)).flatMap fun k =>
    (List.finRange k.val).flatMap fun j =>
      (List.finRange j.val).map (ordered (t:=t) k j)

theorem range_val (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

theorem framed (t : Triples) : stream (canonical t) [] = allBits (3*t.m) ++ [false] := by
  simp only [canonical,stream,allBits,rowBits,blockBits,range_val,List.flatMap_map,
    List.flatMap_assoc]
  rfl

theorem sortedThree {α : Type} [LinearOrder α] (S : Finset α) (h : S.card = 3) :
    ∃ i j k, i < j ∧ j < k ∧ S = {i,j,k} := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp h
  have perm (x y z : α) : ({x,y,z} : Finset α) = {x,z,y} := by
    ext; simp [or_comm]
  have swap (x y z : α) : ({x,y,z} : Finset α) = {y,x,z} := Finset.insert_comm _ _ _
  rcases lt_or_gt_of_ne ab with u|u
  · rcases lt_or_gt_of_ne bc with v|v
    · exact ⟨a,b,c,u,v,rfl⟩
    rcases lt_or_gt_of_ne ac with w|w
    · exact ⟨a,c,b,w,v,perm _ _ _⟩
    exact ⟨c,a,b,w,u,(perm _ _ _).trans (swap _ _ _)⟩
  · rcases lt_or_gt_of_ne ac with v|v
    · exact ⟨b,a,c,u,v,swap _ _ _⟩
    rcases lt_or_gt_of_ne bc with w|w
    · exact ⟨b,c,a,w,v,(swap _ _ _).trans (perm _ _ _)⟩
    exact ⟨c,b,a,w,u,(swap _ _ _).trans ((perm _ _ _).trans (swap _ _ _))⟩

theorem canonical_cover (S : Finset (Fin (3*t.m))) :
    S ∈ t.candidates ↔ ∃ q ∈ canonical t,answer q = true ∧ S = {q.i,q.j,q.k} := by
  constructor
  · intro h
    obtain ⟨i,j,k,a,b,rfl⟩ := sortedThree S ((t.mem_candidates _).mp h).1
    let y : Fin k.val := ⟨j.val,b⟩
    let x : Fin y.val := ⟨i.val,a⟩
    refine ⟨ordered k y x,?_,decide_eq_true h,rfl⟩
    exact List.mem_flatMap.mpr ⟨k,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨y,List.mem_finRange _,List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩⟩⟩
  · rintro ⟨q,_,a,rfl⟩
    exact of_decide_eq_true a

theorem flatBound {α β : Type} (l : List α) (f : α → List β) (b : ℕ)
    (h : ∀ x,(f x).length ≤ b) : (l.flatMap f).length ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,add_mul,one_mul]
    have := h x
    omega

theorem canonical_count (t : Triples) : (canonical t).length ≤ (3*t.m)^3 := by
  unfold canonical
  apply (flatBound _ _ ((3*t.m)^2) (by
    intro k
    apply (flatBound _ _ (3*t.m) (by
      intro j
      rw [List.length_map,List.length_finRange];omega)).trans
    rw [List.length_finRange,pow_two]
    exact Nat.mul_le_mul_right _ k.isLt.le)).trans
  rw [List.length_finRange,pow_succ _ 2,mul_comm]

def scan := Code.seq buildStream batchTest

def scanCost (m L : ℕ) :=
  let n := 3*m
  6*m+5+(n*(nestCost n (nestCost n (24*n+28))+2)+2) +
    (n^3*(46*L+60+4*(n^3*(3*n+1)+1))+1)

theorem scan_run (t : Triples) :
    ∃ c ≤ scanCost t.m (dataWord t).length, Runs scan ![dataWord t,[],[]]
      ![dataWord t,false :: (canonical t).map answer,[]] c := by
  obtain ⟨v,bv,rv⟩ := build_run t
  obtain ⟨w,bw,rw'⟩ := batch_run (canonical t) []
  rw [← framed] at rv
  have count := canonical_count t
  have len : (stream (canonical t) []).length ≤ (3*t.m)^3*(3*(3*t.m)+1)+1 := by
    rw [stream,List.length_append]
    apply Nat.add_le_add_right
    apply (flatBound _ _ (3*(3*t.m)+1) (by
      intro q
      simp [frame,unary];omega)).trans
    exact Nat.mul_le_mul_right _ count
  refine ⟨_,Nat.add_le_add bv (bw.trans ?_),Runs.seq rv rw'⟩
  gcongr

def exportFlags := Code.seq scan (.seq (shuttle false) restore)

theorem export_run (t : Triples) :
    ∃ c ≤ scanCost t.m (dataWord t).length + (4*(3*t.m)^3+6),
      Runs exportFlags ![dataWord t,[],[]]
        ![(false :: (canonical t).map answer) ++ dataWord t,[],[]] c := by
  obtain ⟨c,b,r⟩ := scan_run t
  let w := false :: (canonical t).map answer
  have len : w.length ≤ (3*t.m)^3+1 := by
    simp only [w,List.length_cons,List.length_map]
    exact Nat.add_le_add_right (canonical_count t) _
  refine ⟨c+(2*w.length+1+(2*w.reverse.length+1)),by rw [List.length_reverse];omega,?_⟩
  refine Runs.seq r (Runs.seq (shuttle_run false _ w []) ?_)
  simpa [w] using restore_run w.reverse (dataWord t) []

theorem clockBound (m L : ℕ) (h : m ≤ L) :
    scanCost m L + (4*(3*m)^3+6) ≤ (L+2)^14 := by
  have a : scanCost m L + (4*(3*m)^3+6) ≤ scanCost L L + (4*(3*L)^3+6) := by
    unfold scanCost nestCost
    dsimp only
    gcongr
  apply a.trans
  unfold scanCost nestCost
  ring_nf
  omega

theorem flags_computed (t : Triples) :
    computes (compile exportFlags) 14 (dataWord t)
      ((false :: (canonical t).map answer) ++ dataWord t) := by
  obtain ⟨c,b,r⟩ := export_run t
  have eq : (fun i : Fin 3 => if i = 0 then dataWord t else []) =
      ![dataWord t,[],[]] := by funext i;fin_cases i <;> rfl
  rw [← eq] at r
  exact correct _ _ _ _ _ r (b.trans (clockBound _ _ (by
    simp only [dataWord,raw,List.flatMap_cons,List.length_append,unary,List.length_replicate]
    omega)))
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def members (q : Query t) : Finset (Fin (3*t.m)) := {q.i,q.j,q.k}

theorem canonical_unique (t : Triples) : (canonical t).Nodup := by
  unfold canonical
  refine List.nodup_flatMap.mpr ⟨fun k _ => ?_,List.Pairwise.imp ?_ (List.nodup_finRange _)⟩
  · refine List.nodup_flatMap.mpr ⟨fun j _ => ?_,List.Pairwise.imp ?_ (List.nodup_finRange _)⟩
    · apply List.Nodup.map _ (List.nodup_finRange _)
      intro i l e
      exact Fin.ext (congrArg (fun q => q.i.val) e)
    · intro j l ne
      apply List.disjoint_left.mpr
      intro q a b
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
      obtain ⟨u,_,e⟩ := List.mem_map.mp b
      exact ne (Fin.ext (congrArg (fun q => q.j.val) e.symm))
  · intro k l ne
    apply List.disjoint_left.mpr
    intro q a b
    obtain ⟨j,_,a⟩ := List.mem_flatMap.mp a
    obtain ⟨p,_,b⟩ := List.mem_flatMap.mp b
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨u,_,e⟩ := List.mem_map.mp b
    exact ne (congrArg Query.k e.symm)

theorem increasing {q : Query t} (h : q ∈ canonical t) : q.i < q.j ∧ q.j < q.k := by
  obtain ⟨k,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨i.isLt,j.isLt⟩

theorem members_inj (q : Query t) (a : q ∈ canonical t)
    (p : Query t) (b : p ∈ canonical t) (e : members q = members p) : q = p := by
  obtain ⟨u,v⟩ := increasing a
  obtain ⟨w,z⟩ := increasing b
  have h (i) := Finset.ext_iff.mp e i
  have x := h q.i
  have y := h q.j
  have l := h q.k
  simp [members] at x y l
  have eq : q.i = p.i ∧ q.j = p.j ∧ q.k = p.k := by omega
  cases q;cases p;simp_all

def hit (v : Fin (3*t.m)) (q : Query t) := decide (v ∈ members q)
def selected (v : Fin (3*t.m)) := (canonical t).filter fun q => answer q && hit v q

theorem selected_eq (v : Fin (3*t.m)) :
    ((selected v).map members).toFinset = t.candidates.filter (fun S => v ∈ S) := by
  ext S
  simp only [List.mem_toFinset,List.mem_map,selected,List.mem_filter,Bool.and_eq_true,
    hit,decide_eq_true_eq,Finset.mem_filter,canonical_cover]
  unfold members
  grind

theorem incidences (v : Fin (3*t.m)) :
    (selected v).length = (t.candidates.filter fun S => v ∈ S).card := by
  rw [← selected_eq,List.toFinset_card_of_nodup,List.length_map]
  exact List.Nodup.map_on (fun q a p b => members_inj q (List.mem_filter.mp a).1 p
    (List.mem_filter.mp b).1) ((canonical_unique t).filter _)

def tally := Code.loop (fun h => (h 1).isSome)
  (.atom fun h => ![[],[],if h 0 == some true && h 1 == some true then
    true :: keep h 2 else keep h 2])

theorem tally_run (v : Fin (3*t.m)) (qs : List (Query t)) (r a : Word) :
    Runs tally ![qs.map answer ++ r,qs.map (hit v),a]
      ![r,[],List.replicate (qs.filter fun q => answer q && hit v q).length true ++ a]
      (2*qs.length+1) := by
  induction qs generalizing a with
  | nil => exact Runs.stop rfl
  | cons q qs ih =>
    rw [List.length_cons,show 2*(qs.length+1)+1 = 1+1+(2*qs.length+1) by omega]
    simp only [List.map_cons,List.cons_append]
    unfold tally
    apply Runs.more rfl (Runs.atom _ _)
    have e : applyTop (fun h => ![[],[],if h 0 == some true && h 1 == some true then
        true :: keep h 2 else keep h 2])
        ![answer q :: (qs.map answer ++ r),hit v q :: qs.map (hit v),a] =
        ![qs.map answer ++ r,qs.map (hit v),if answer q && hit v q then true :: a else a] := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · cases a <;> cases h : answer q <;> cases z : hit v q <;> rfl
    rw [e,List.filter_cons]
    split
    · rw [List.length_cons,List.replicate_succ',List.append_assoc]
      exact ih _
    exact ih _

def degreeOf (v : Fin (3*t.m)) := (t.candidates.filter fun S => v ∈ S).card

theorem degree_run (v : Fin (3*t.m)) :
    Runs tally ![(canonical t).map answer ++ dataWord t,(canonical t).map (hit v),[false]]
      ![dataWord t,[],unary (degreeOf v)] (2*(canonical t).length+1) := by
  unfold unary degreeOf
  rw [← incidences]
  exact tally_run _ _ _ _

theorem absent_reject (v : Fin (3*t.m)) (zero : degreeOf v = 0) : ¬ packs t := by
  intro h
  obtain ⟨p,c⟩ := t.candidateCover.mp h
  obtain ⟨j,⟨_,a⟩,_⟩ := c v
  have m : j.val ∈ t.candidates.filter (fun S => v ∈ S) := Finset.mem_filter.mpr ⟨j.property,a⟩
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,m⟩)) zero

def clearInput := Code.loop (fun h => (h 0).isSome) dropHead

theorem clear_run (r : Word) :
    Runs clearInput ![r,[],[]] ![[],[],[]] (2*r.length+1) := by
  induction r with
  | nil => exact Runs.stop rfl
  | cons x r ih =>
    rw [List.length_cons,show 2*(r.length+1)+1 = 1+1+(2*r.length+1) by omega]
    exact Runs.more rfl (drop_run _ _ _) ih

def onZero := Code.loop (fun h => h 2 == some false)
  (.seq (.atom fun h => ![keep h 0,[],[]])
    (.seq clearInput (push (encode unary Triples.reject) [] [])))

theorem onZero_run (r : Word) :
    Runs onZero ![r,[],[false]] ![encode unary Triples.reject,[],[]] (2*r.length+5) := by
  have pop : applyTop (fun h => ![keep h 0,[],[]]) ![r,[],[false]] = ![r,[],[]] := by
    funext i;fin_cases i <;> cases r <;> rfl
  rw [show 2*r.length+5 = 1+(1+(2*r.length+1+1))+1 by omega]
  refine Runs.more (t:=![encode unary Triples.reject,[],[]]) rfl
    (Runs.seq (Runs.atom _ _) ?_) (Runs.stop rfl)
  rw [pop]
  refine Runs.seq (clear_run r) ?_
  simpa using push_run (encode unary Triples.reject) [] [] [] [] []

theorem onPositive_run (r : Word) (d : ℕ) (pos : 0 < d) :
    Runs onZero ![r,[],unary d] ![r,[],unary d] 1 := by
  cases d with
  | zero => omega
  | succ d => exact Runs.stop (by simp [heads,unary,List.replicate_succ])

theorem reject_run (v : Fin (3*t.m)) (z : degreeOf v = 0) :
    ¬ packs t ∧ Runs (.seq tally onZero)
      ![(canonical t).map answer ++ dataWord t,(canonical t).map (hit v),[false]]
      ![encode unary Triples.reject,[],[]]
      (2*(canonical t).length+1+(2*(dataWord t).length+5)) := by
  have h := degree_run v
  rw [z] at h
  exact ⟨absent_reject v z,Runs.seq h (onZero_run _)⟩
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def toAux := Code.seq (push [] [] [false]) (.seq (marks true)
  (.atom fun h => ![keep h 0,[],keep h 2]))

theorem toAux_run (n : ℕ) (r a : Word) :
    Runs toAux ![r,unary n ++ a,[]] ![r,a,unary n] (2*n+3) := by
  rw [show 2*n+3=1+(2*n+1+1) by omega]
  refine Runs.seq (push_run _ _ _ _ _ _) (Runs.seq (marks_run true n r a [false]) ?_)
  have e : applyTop (fun h => ![keep h 0,[],keep h 2]) ![r,false :: a,unary n] =
      ![r,a,unary n] := by
    funext i;fin_cases i <;> cases r <;> cases unary n <;> rfl
  exact e ▸ Runs.atom _ _

def mergeBit := Code.atom fun h => ![[],[h 0 == some true || h 1 == some true],[]]

theorem merge_run (x y : Bool) (r a : Word) :
    Runs mergeBit ![x :: r,y :: a,[]] ![r,(x || y) :: a,[]] 1 := by
  have e : applyTop (fun h => ![[],[h 0 == some true || h 1 == some true],[]])
      ![x :: r,y :: a,[]] = ![r,(x || y) :: a,[]] := by
    funext i;fin_cases i <;> cases x <;> cases y <;> rfl
  exact e ▸ Runs.atom _ _

def matchAt (d : ℕ) := Code.seq (fetch d) (.seq (fetch 3)
  (.seq toAux (.seq compareFields mergeBit)))

theorem match_run (w : Word) (x v d N : ℕ) (a : Word) (b : Bool)
    (hx : x ≤ N) (hv : v ≤ N)
    (first : ∀ z, ∃ k ≤ 16*N+19, Runs (fetch d) ![w,z,[]] ![w,unary x ++ z,[]] k)
    (last : ∀ z, ∃ k ≤ 16*N+19, Runs (fetch 3) ![w,z,[]] ![w,unary v ++ z,[]] k) :
    ∃ k ≤ 36*N+46, Runs (matchAt d) ![w,b :: a,[]]
      ![w,(decide (x=v) || b) :: a,[]] k := by
  obtain ⟨_,u,p⟩ := first (b :: a)
  obtain ⟨_,z,q⟩ := last (unary x ++ (b :: a))
  exact ⟨_,by omega,Runs.seq p (Runs.seq q (Runs.seq (toAux_run _ _ _)
    (Runs.seq (compare_run _ _ _ _) (merge_run _ _ _ _))))⟩

def emitHit := Code.seq (push [] [false] []) (.seq (matchAt 2) (.seq (matchAt 1) (matchAt 0)))
def maskBit (v k j i : ℕ) := [decide (i=v) || (decide (j=v) || decide (k=v))]

theorem hit_run (N v k j i : ℕ) (r a : Word) (hv : v < N)
    (hk : k < N) (hj : j < k) (hi : i < j) :
    let w := unary i ++ (unary j ++ (unary k ++ (unary v ++ r)))
    ∃ c ≤ 108*N+139, Runs emitHit ![w,a,[]] ![w,maskBit v k j i ++ a,[]] c := by
  let w := unary i ++ (unary j ++ (unary k ++ (unary v ++ r)))
  have l (m) : (unary m).length = m+1 := by simp [unary]
  have last : ∀ z, ∃ c ≤ 16*N+19, Runs (fetch 3) ![w,z,[]] ![w,unary v ++ z,[]] c := by
    intro z
    have p := fetch_run [i,j,k] v r z
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
      List.length_append,List.length_cons,List.length_nil,l] at p
    exact ⟨_,by omega,p⟩
  obtain ⟨_,u,p⟩ := match_run w k v 2 N a false (by omega) hv.le (by
    intro z
    have f := fetch_run [i,j] k (unary v ++ r) z
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
      List.length_append,List.length_cons,List.length_nil,l] at f
    exact ⟨_,by omega,f⟩) last
  obtain ⟨_,b,q⟩ := match_run w j v 1 N a (decide (k=v) || false) (by omega) hv.le (by
    intro z
    have f := fetch_run [i] j (unary k ++ (unary v ++ r)) z
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_cons,List.length_nil,l] at f
    exact ⟨_,by omega,f⟩) last
  obtain ⟨_,d,s⟩ := match_run w i v 0 N a (decide (j=v) || (decide (k=v) || false))
    (by omega) hv.le (by
      intro z
      have f := fetch_run [] i (unary j ++ (unary k ++ (unary v ++ r))) z
      simp only [List.flatMap_nil,List.nil_append,List.length_nil] at f
      exact ⟨_,by omega,f⟩) last
  simp only [Bool.or_false] at p q s
  exact ⟨_,by omega,Runs.seq (push_run [] [false] [] w a []) (Runs.seq p (Runs.seq q s))⟩

def mask (v n : ℕ) := (List.range n).flatMap fun k =>
  (List.range k).flatMap fun j => (List.range j).flatMap (maskBit v k j)
def generateMask := down (nest (nest emitHit))
def maskCost (n : ℕ) := n*(nestCost n (nestCost n (108*n+139))+2)+2

theorem mask_run (n v : ℕ) (hv : v < n) (r a : Word) :
    ∃ c ≤ maskCost n, Runs generateMask ![unary n ++ (unary v ++ r),a,[]]
      ![unary v ++ r,mask v n ++ a,[]] c := by
  unfold maskCost mask generateMask
  apply down_run
  intro k kn b
  obtain ⟨c,h,u⟩ := nest_run (nest emitHit) k (nestCost n (108*n+139)) (unary v ++ r)
    (fun j => (List.range j).flatMap (maskBit v k j)) (by
    intro j jk d
    obtain ⟨m,mh,z⟩ := nest_run emitHit j (108*n+139) (unary k ++ (unary v ++ r))
      (maskBit v k j) (by
      intro i ij e
      exact hit_run n v k j i r e hv kn jk ij) d
    exact ⟨m,mh.trans (by unfold nestCost;gcongr <;> omega),z⟩) b
  exact ⟨c,h.trans (by unfold nestCost;gcongr),u⟩

variable {t : Triples}
theorem aligned (v : Fin (3*t.m)) :
    mask v.val (3*t.m) = (canonical t).map (hit v) := by
  simp only [mask,range_val,List.flatMap_map,canonical,List.map_flatMap,List.map_map]
  congr 1
  funext k
  congr 1
  funext j
  generalize List.finRange j.val = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_cons,ih]
    simp [maskBit,Function.comp,hit,members,ordered,Fin.ext_iff,eq_comm]

def discard := down (.atom keep)
theorem discard_run (n : ℕ) (r a : Word) :
    ∃ k ≤ n*3+2, Runs discard ![unary n ++ r,a,[]] ![r,a,[]] k := by
  have e := down_run (.atom keep) n 1 r (fun _ => []) (by
    intro i _ b
    exact ⟨1,le_rfl,by simpa using Runs.atom keep ![unary i ++ r,b,[]]⟩) a
  have h (l : List ℕ) : l.flatMap (fun _ => ([] : Word)) = [] := by induction l <;> simp_all
  simpa [discard,h] using e

def countLabel := Code.seq generateMask (.seq discard (.seq (push [] [] [false]) tally))
def countCost (n : ℕ) := maskCost n + (3*n+2+(1+(2*n^3+1)))

def countInput (v : Fin (3*t.m)) :=
  unary (3*t.m) ++ (unary v.val ++ ((canonical t).map answer ++ dataWord t))

theorem countLabel_run (v : Fin (3*t.m)) :
    ∃ k ≤ countCost (3*t.m), Runs countLabel ![countInput v,[],[]]
      ![dataWord t,[],unary (degreeOf v)] k := by
  obtain ⟨c,h,r⟩ := mask_run _ _ v.isLt ((canonical t).map answer ++ dataWord t) []
  rw [List.append_nil,aligned v] at r
  obtain ⟨d,z,u⟩ := discard_run v.val ((canonical t).map answer ++ dataWord t)
    ((canonical t).map (hit v))
  have b := canonical_count t
  refine ⟨_,?_,Runs.seq r (Runs.seq u (Runs.seq (push_run [] [] [false] _ _ _) (degree_run v)))⟩
  unfold countCost
  omega

theorem countReject_run (v : Fin (3*t.m)) (zero : degreeOf v = 0) :
    ¬ packs t ∧ ∃ k ≤ countCost (3*t.m) + (2*(dataWord t).length+5),
      Runs (.seq countLabel onZero) ![countInput v,[],[]] ![encode unary Triples.reject,[],[]] k := by
  obtain ⟨c,b,r⟩ := countLabel_run v
  rw [zero] at r
  exact ⟨absent_reject v zero,_,by omega,Runs.seq r (onZero_run _)⟩
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def flagged (qs : List (Query t)) (r : Word) :=
  qs.flatMap (fun q => [true,answer q]) ++ (false :: r)

def forward := Code.loop (fun h => h 0 == some true)
  (.seq (.atom fun h => ![[],keep h 1,keep h 2])
    (.atom fun h => ![[],[],true :: (h 0 == some true) ::
      (h 0 == some true && h 1 == some true) :: keep h 2]))

def rewind := Code.loop (fun h => h 2 == some true)
  (.seq (.atom fun h => ![keep h 0,keep h 1,[]])
    (.seq (.atom fun h => ![true :: keep h 2 ++ keep h 0,keep h 1,[]])
      (.atom fun h => ![keep h 0,if h 2 == some true then true :: keep h 1 else keep h 1,[]])))

def recordBits (x y : Bool) (b : Word) := true :: x :: (x && y) :: b

theorem atomEq {f s u} (e : applyTop f s = u) : Runs (.atom f) s u 1 := e ▸ Runs.atom _ _

theorem forwardStep (x y : Bool) (r a b : Word) :
    Runs (.seq (.atom fun h => ![[],keep h 1,keep h 2])
      (.atom fun h => ![[],[],true :: (h 0 == some true) ::
        (h 0 == some true && h 1 == some true) :: keep h 2]))
      ![true :: x :: r,y :: a,b] ![r,a,recordBits x y b] 2 := by
  refine Runs.seq (k:=1) (Runs.atom _ _) ?_
  apply atomEq;funext i;fin_cases i <;> cases b <;> cases x <;> cases y <;> rfl

theorem backStep (x y : Bool) (r a b : Word) :
    Runs (.seq (.atom fun h => ![keep h 0,keep h 1,[]])
      (.seq (.atom fun h => ![true :: keep h 2 ++ keep h 0,keep h 1,[]])
        (.atom fun h => ![keep h 0,if h 2 == some true then true :: keep h 1 else keep h 1,[]])))
      ![r,a,recordBits x y b] ![true :: x :: r,if x && y then true :: a else a,b] 3 := by
  refine Runs.seq (k:=2) (Runs.atom _ _) (Runs.seq (k:=1) (Runs.atom _ _) ?_)
  apply atomEq;funext i;fin_cases i <;> cases r <;> cases a <;> cases x <;> cases y <;> rfl

def logBits (v : Fin (3*t.m)) (qs : List (Query t)) (b : Word) :=
  qs.foldl (fun z q => recordBits (answer q) (hit v q) z) b

theorem forward_run (v : Fin (3*t.m)) (qs : List (Query t)) (r a b : Word) :
    Runs forward ![flagged qs r,qs.map (hit v) ++ a,b]
      ![false :: r,a,logBits v qs b] (3*qs.length+1) := by
  induction qs generalizing b with
  | nil => exact Runs.stop rfl
  | cons q qs ih =>
    rw [List.length_cons,show 3*(qs.length+1)+1 = 1+2+(3*qs.length+1) by omega]
    exact Runs.more rfl (forwardStep (answer q) (hit v q) (flagged qs r)
      (qs.map (hit v) ++ a) b) (ih _)

theorem rewind_run (v : Fin (3*t.m)) (qs : List (Query t)) (r a b : Word) :
    Runs rewind ![r,a,logBits v qs (false :: b)]
      ![qs.flatMap (fun q => [true,answer q]) ++ r,
        List.replicate (qs.filter fun q => answer q && hit v q).length true ++ a,
        false :: b] (4*qs.length+1) := by
  induction qs using List.reverseRecOn generalizing a r with
  | nil => exact Runs.stop rfl
  | append_singleton qs q ih =>
    have e : logBits v (qs ++ [q]) (false :: b) =
        recordBits (answer q) (hit v q) (logBits v qs (false :: b)) := by simp [logBits]
    rw [e,List.length_append,List.length_singleton,
      show 4*(qs.length+1)+1 = 1+3+(4*qs.length+1) by omega]
    refine Runs.more rfl (backStep _ _ _ _ _) ?_
    rw [List.flatMap_append,List.append_assoc,List.filter_append,List.length_append,
      List.replicate_add,List.append_assoc]
    have h : List.replicate ([q].filter fun u => answer u && hit v u).length true ++ a =
        if answer q && hit v q then true :: a else a := by
      cases e' : (answer q && hit v q) <;> simp [e']
    rw [h]
    exact ih _ _

def sweep := Code.seq (push [] (unary 2) []) (.seq skip
  (.seq (.atom fun h => ![keep h 0,[],false :: keep h 2])
    (.seq forward (.seq (push [] [false] []) (.seq rewind
      (.seq (.atom fun h => ![keep h 0,keep h 1,[]]) restore))))))

def deck (t : Triples) (r : Word) := unary (3*t.m) ++ flagged (canonical t) r

theorem sweep_run (v : Fin (3*t.m)) (r a : Word) :
    let w := unary v.val ++ deck t r
    ∃ c ≤ 8*(3*t.m)+7*(3*t.m)^3+18,
      Runs sweep ![w,(canonical t).map (hit v) ++ a,[]] ![w,unary (degreeOf v) ++ a,[]] c := by
  let p := [v.val,3*t.m].flatMap unary
  let qs := canonical t
  let z := qs.map (hit v) ++ a
  have h : p.length = v.val + 3*t.m + 2 := by simp [p,unary];omega
  have w : unary v.val ++ deck t r = p ++ flagged qs r := by
    simp [deck,p,qs,List.append_assoc]
  have first : Runs (.atom fun h => ![keep h 0,[],false :: keep h 2])
      ![flagged qs r,false :: z,p.reverse ++ []] ![flagged qs r,z,false :: p.reverse] 1 := by
    apply atomEq
    rw [List.append_nil]
    funext i;fin_cases i <;> cases flagged qs r <;> cases p.reverse <;> rfl
  have last (u y b : Word) : Runs (.atom fun h => ![keep h 0,keep h 1,[]])
      ![u,y,false :: b] ![u,y,b] 1 := by
    apply atomEq;funext i;fin_cases i <;> cases u <;> cases y <;> rfl
  have endRun := restore_run p.reverse (flagged qs r) (unary (degreeOf v) ++ a)
  rw [List.reverse_reverse,List.length_reverse] at endRun
  have f := rewind_run v qs (false :: r) (false :: a) p.reverse
  have deg : (qs.filter fun q => answer q && hit v q).length = degreeOf v := incidences v
  rw [deg,show List.replicate (degreeOf v) true ++ (false :: a) = unary (degreeOf v) ++ a
    by simp [unary]] at f
  have count : qs.length ≤ (3*t.m)^3 := canonical_count t
  dsimp only
  rw [w]
  refine ⟨_,?_,Runs.seq (push_run [] (unary 2) [] _ _ _) (Runs.seq
    (skip_run [v.val,3*t.m] (flagged qs r) z []) (Runs.seq first
    (Runs.seq (forward_run v qs r a (false :: p.reverse)) (Runs.seq (push_run [] [false] [] _ _ _)
    (Runs.seq f (Runs.seq (last _ _ _) endRun))))))⟩
  change 1+(2*p.length+2+1+(1+(3*qs.length+1+(1+(4*qs.length+1+(1+(2*p.length+1))))))) ≤ _
  omega

def copySecond := Code.seq (fetch 1) (.seq (push [false] [] []) (.seq (marks false)
  (.atom fun h => ![keep h 0,[],keep h 2])))

theorem copySecond_run (x y : ℕ) (r a : Word) :
    let w := unary x ++ (unary y ++ r)
    ∃ c ≤ 4*x+6*y+12, Runs copySecond ![w,a,[]] ![unary y ++ w,a,[]] c := by
  have f := fetch_run [x] y r a
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,List.length_nil] at f
  have l : (unary x).length = x+1 := by simp [unary]
  refine ⟨_,?_,Runs.seq f (Runs.seq (push_run [false] [] [] _ _ _)
    (Runs.seq (k:=1) (marks_run false y _ _ _) ?_))⟩
  · omega
  · apply atomEq
    have pop (u : Word) : applyTop (fun h => ![keep h 0,[],keep h 2]) ![u,false :: a,[]] =
        ![u,a,[]] := by funext i;fin_cases i <;> cases u <;> rfl
    simp only [Bool.false_eq_true,ite_false,List.cons_append,List.nil_append,pop,unary,List.append_assoc]

def degreeBody := Code.seq copySecond (.seq generateMask sweep)
def degreeCost (N : ℕ) := 10*N+12+(maskCost N+(8*N+7*N^3+18))

theorem degreeBody_run (v : Fin (3*t.m)) (r a : Word) :
    ∃ c ≤ degreeCost (3*t.m), Runs degreeBody ![unary v.val ++ deck t r,a,[]]
      ![unary v.val ++ deck t r,unary (degreeOf v) ++ a,[]] c := by
  obtain ⟨_,h,p⟩ := copySecond_run v.val (3*t.m) (flagged (canonical t) r) a
  obtain ⟨_,b,q⟩ := mask_run _ _ v.isLt (deck t r) a
  rw [aligned v] at q
  obtain ⟨_,z,s⟩ := sweep_run v r a
  exact ⟨_,by unfold degreeCost;omega,Runs.seq p (Runs.seq q s)⟩

theorem degrees_run (t : Triples) (r a : Word) :
    let N := 3*t.m
    ∃ c ≤ N*(degreeCost N+2)+2, Runs (down degreeBody) ![unary N ++ deck t r,a,[]]
      ![deck t r,(List.finRange N).flatMap (fun v => unary (degreeOf (t:=t) v)) ++ a,[]] c := by
  let emit := fun i => if h : i < 3*t.m then unary (degreeOf (t:=t) ⟨i,h⟩) else []
  have g := down_run degreeBody (3*t.m) (degreeCost (3*t.m)) (deck t r) emit (by
    intro i h b
    simpa [emit,h] using degreeBody_run (t:=t) ⟨i,h⟩ r b) a
  rw [range_val,List.flatMap_map] at g
  simpa [emit] using g
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def popOne := Code.atom fun h => ![keep h 0,[],keep h 2]
theorem popOne_run (r a : Word) :
    Runs popOne ![r,false :: a,[]] ![r,a,[]] 1 := by
  apply atomEq
  funext i;fin_cases i <;> cases r <;> rfl

def packFlags := Code.loop (fun h => (h 2).isSome)
  (.atom fun h => ![true :: keep h 2 ++ keep h 0,keep h 1,[]])

theorem packFlags_run (l : Word) (r a : Word) :
    Runs packFlags ![r,a,l.reverse]
      ![l.flatMap (fun x => [true,x]) ++ r,a,[]] (2*l.length+1) := by
  induction l using List.reverseRecOn generalizing r with
  | nil => exact Runs.stop rfl
  | append_singleton l x ih =>
    rw [List.reverse_append,List.length_append,List.length_singleton,
      show 2*(l.length+1)+1 = 1+1+(2*l.length+1) by omega,List.flatMap_append,List.append_assoc]
    refine Runs.more (t:=![true :: x :: r,a,l.reverse]) rfl ?_ (ih _)
    apply atomEq
    funext i;fin_cases i <;> cases r <;> cases a <;> rfl

def prepare := Code.seq duplicate (.seq popOne (.seq (shuttle false)
  (.seq (push [] [false] []) (.seq readField (.seq (push [false] [] [])
    (.seq packFlags (.seq (push [false] [] []) (.seq timesThree popOne))))))))

theorem prepare_run (m : ℕ) (r l : Word) :
    Runs prepare ![unary m ++ r,false :: l,[]]
      ![unary (3*m) ++ (l.flatMap (fun x => [true,x]) ++ (false :: (unary m ++ r))),[],[]]
      (10*m+4*l.length+16) := by
  let w := unary m ++ r
  let f := l.flatMap (fun x => [true,x]) ++ (false :: w)
  rw [show 10*m+4*l.length+16 = 6*m+6+(1+(2*l.length+1+(1+(2*m+2+
    (1+(2*l.length+1+(1+(2*m+1+1)))))))) by omega]
  refine Runs.seq (duplicate_run _ _ _) (Runs.seq (popOne_run _ _)
    (Runs.seq (shuttle_run false _ l []) (Runs.seq (push_run [] [false] [] _ _ _)
      (Runs.seq (readField_run m w [false] _) ?_))))
  simp only [List.append_nil]
  refine Runs.seq (push_run [false] [] [] _ _ _) (Runs.seq (packFlags_run l (false :: w) _)
    (Runs.seq (push_run [false] [] [] _ _ _) (Runs.seq (timesThree_run m (false :: f)) ?_)))
  simpa [unary,f,w] using popOne_run (unary (3*m) ++ f) []

def degreeWord (t : Triples) :=
  (List.finRange (3*t.m)).flatMap (fun v => unary (degreeOf (t:=t) v))

def census := Code.seq scan (.seq prepare (.seq duplicate (down degreeBody)))

def censusCost (m L : ℕ) :=
  let n := 3*m
  scanCost m L + (10*m+4*n^3+16+(6*n+6+(n*(degreeCost n+2)+2)))

theorem census_run (t : Triples) :
    ∃ c ≤ censusCost t.m (dataWord t).length, Runs census ![dataWord t,[],[]]
      ![deck t (dataWord t),degreeWord t,[]] c := by
  obtain ⟨u,h,r⟩ := scan_run t
  have e := prepare_run t.m (unary t.target ++ (List.ofFn t.item).flatMap unary)
    ((canonical t).map answer)
  rw [List.flatMap_map,List.length_map] at e
  obtain ⟨v,b,p⟩ := degrees_run t (dataWord t) []
  rw [List.append_nil] at p
  have z := canonical_count t
  refine ⟨_,?_,Runs.seq r (Runs.seq e (Runs.seq
    (duplicate_run (3*t.m) (flagged (canonical t) (dataWord t)) []) p))⟩
  unfold censusCost
  dsimp only
  omega

theorem degreeWord_bound (t : Triples) :
    (degreeWord t).length ≤ 3*t.m*((3*t.m)^3+1) := by
  unfold degreeWord
  apply (flatBound _ _ ((3*t.m)^3+1) (by
    intro v
    have h := (Finset.card_filter_le t.candidates (fun S => v ∈ S)).trans t.candidateBound
    simp only [degreeOf,unary,List.length_append,List.length_replicate,List.length_singleton]
    omega)).trans
  rw [List.length_finRange]

def exportCensus := Code.seq census (.seq (shuttle false) restore)
theorem exportCensus_run (t : Triples) :
    let n := 3*t.m
    ∃ c ≤ censusCost t.m (dataWord t).length + (4*(n*(n^3+1))+2),
      Runs exportCensus ![dataWord t,[],[]]
        ![degreeWord t ++ deck t (dataWord t),[],[]] c := by
  obtain ⟨c,b,r⟩ := census_run t
  have len := degreeWord_bound t
  refine ⟨c+(2*(degreeWord t).length+1+(2*(degreeWord t).reverse.length+1)),
    by rw [List.length_reverse];omega,?_⟩
  refine Runs.seq r (Runs.seq (shuttle_run false _ (degreeWord t) []) ?_)
  simpa using restore_run (degreeWord t).reverse (deck t (dataWord t)) []

theorem censusClock (m L : ℕ) (h : m ≤ L) :
    censusCost m L + (4*((3*m)*((3*m)^3+1))+2) ≤ (L+2)^16 := by
  have a : censusCost m L + (4*((3*m)*((3*m)^3+1))+2) ≤
      censusCost L L + (4*((3*L)*((3*L)^3+1))+2) := by
    unfold censusCost scanCost degreeCost maskCost nestCost
    dsimp only
    gcongr
  apply a.trans
  unfold censusCost scanCost degreeCost maskCost nestCost
  ring_nf
  omega

theorem census_computed (t : Triples) :
    computes (compile exportCensus) 16 (dataWord t) (degreeWord t ++ deck t (dataWord t)) := by
  obtain ⟨c,b,r⟩ := exportCensus_run t
  have eq : (fun i : Fin 3 => if i = 0 then dataWord t else []) =
      ![dataWord t,[],[]] := by funext i;fin_cases i <;> rfl
  rw [← eq] at r
  exact correct _ _ _ _ _ r (b.trans (censusClock _ _ (by
    simp only [dataWord,raw,List.flatMap_cons,List.length_append,unary,List.length_replicate]
    omega)))

open Finset in
theorem degreeWord_length (t : Triples) :
    (degreeWord t).length = 3*t.candidates.card + 3*t.m := by
  have total : (∑ v : Fin (3*t.m),degreeOf (t:=t) v) = 3*t.candidates.card := by
    calc
      _ = ∑ v : Fin (3*t.m), ∑ S ∈ t.candidates, if v ∈ S then 1 else 0 := by
        apply sum_congr rfl
        intro v _
        rw [← sum_filter]
        simp [degreeOf]
      _ = ∑ _S ∈ t.candidates, 3 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro S h
        rw [← sum_filter]
        simpa using ((t.mem_candidates _).mp h).1
      _ = _ := by simp [mul_comm]
  unfold degreeWord
  rw [List.length_flatMap,← List.ofFn_eq_map,List.sum_ofFn]
  simp [unary,sum_add_distrib,total]
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def shiftMarks := Code.loop (fun h => h 1 == some true)
  (.atom fun h => ![keep h 0,[],true :: keep h 2])

theorem shiftMarks_run (n : ℕ) (r a b : Word) :
    Runs shiftMarks ![r,unary n ++ a,b] ![r,false :: a,List.replicate n true ++ b] (2*n+1) := by
  induction n generalizing b with
  | zero => exact Runs.stop rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = 1+1+(2*n+1) by omega,List.replicate_succ',List.append_assoc]
    refine Runs.more (t:=![r,unary n ++ a,true :: b]) (by simp [heads,unary,List.replicate_succ])
      ?_ (ih _)
    apply atomEq
    funext i
    fin_cases i
    · cases r <;> rfl
    · simp [applyTop,unary,List.replicate_succ]
    · cases b <;> rfl

def checkFields := Code.loop (fun h => h 1 == some true)
  (.seq shiftMarks (.atom fun h => ![keep h 0,[],false :: keep h 2]))

theorem check_run (xs : List ℕ) (r b : Word) :
    ∃ k ≤ 3*(xs.flatMap unary).length+1, ∃ a z : Word,
      Runs checkFields ![r,xs.flatMap unary,b] ![r,a,z] k ∧
      a.length + z.length = (xs.flatMap unary).length + b.length ∧
      (if 0 ∈ xs then a.head? = some false else a = [] ∧ z = (xs.flatMap unary).reverse ++ b) := by
  induction xs generalizing b with
  | nil => exact ⟨1,by simp,[],b,Runs.stop rfl,by simp,by simp⟩
  | cons n xs ih =>
    rw [List.flatMap_cons]
    cases n with
    | zero => exact ⟨1,by omega,false :: xs.flatMap unary,b,Runs.stop rfl,by simp [unary],by simp⟩
    | succ n =>
      let u := false :: (List.replicate (n+1) true ++ b)
      obtain ⟨k,h,a,z,p,e,f⟩ := ih u
      have l : (unary (n+1)).length = n+2 := by simp [unary]
      have m : u.length = n+2+b.length := by simp [u];omega
      refine ⟨1+(2*(n+1)+1+1)+k,by rw [List.length_append];omega,a,z,?_,
        by rw [List.length_append];omega,?_⟩
      · refine Runs.more (by simp [heads,unary,List.replicate_succ])
          (Runs.seq (shiftMarks_run _ _ _ _) ?_) p
        apply atomEq
        unfold u
        generalize List.replicate (n+1) true ++ b = w
        funext i;fin_cases i <;> cases r <;> cases w <;> rfl
      · simpa [u,unary,List.append_assoc] using f

def abortMissing := Code.loop (fun h => h 1 == some false)
  (.seq (shuttle false) (.seq restore (.seq clearInput (push (encode unary Triples.reject) [] []))))

theorem abort_run (r a : Word) (h : a.head? = some false) :
    Runs abortMissing ![r,a,[]] ![encode unary Triples.reject,[],[]]
      (6*a.length+2*r.length+6) := by
  have s := restore_run a.reverse r []
  rw [List.reverse_reverse,List.length_reverse] at s
  rw [show 6*a.length+2*r.length+6 =
    1+(2*a.length+1+(2*a.length+1+(2*(a++r).length+1+1)))+1 by rw [List.length_append];omega]
  refine Runs.more (t:=![encode unary Triples.reject,[],[]]) (by simp [heads,h])
    (Runs.seq (shuttle_run false r a []) ?_) (Runs.stop rfl)
  simp only [Bool.false_eq_true,ite_false,List.append_nil]
  refine Runs.seq s (Runs.seq (clear_run _) ?_)
  simpa using push_run (encode unary Triples.reject) [] [] [] [] []

def dispatch := Code.seq checkFields (.seq restore abortMissing)

theorem dispatch_run (xs : List ℕ) (r : Word) :
    ∃ k ≤ 9*(xs.flatMap unary).length+2*r.length+8,
      Runs dispatch ![r,xs.flatMap unary,[]]
        ![if 0 ∈ xs then encode unary Triples.reject else xs.flatMap unary ++ r,[],[]] k := by
  obtain ⟨c,h,a,z,p,e,f⟩ := check_run xs r []
  rw [List.length_nil] at e
  split
  · rename_i m
    rw [ite_eq_left m] at f
    refine ⟨_,?_,Runs.seq p (Runs.seq (restore_run z r a) (abort_run _ _ f))⟩
    rw [List.length_append,List.length_reverse];omega
  · rename_i m
    rw [ite_eq_right m] at f
    obtain ⟨rfl,rfl⟩ := f
    have u := restore_run ((xs.flatMap unary).reverse ++ []) r []
    simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at u
    rw [List.append_nil] at p
    exact ⟨_,by omega,Runs.seq p (Runs.seq u (Runs.stop rfl))⟩

def counts (t : Triples) := (List.finRange (3*t.m)).map (fun v => degreeOf (t:=t) v)
def checked (t : Triples) := if 0 ∈ counts t then encode unary Triples.reject
  else degreeWord t ++ deck t (dataWord t)
def preprocess := Code.seq census dispatch

theorem missing_iff (t : Triples) :
    0 ∈ counts t ↔ ∃ v : Fin (3*t.m), degreeOf (t:=t) v = 0 := by
  simp [counts]

theorem missing_sound (t : Triples) (h : 0 ∈ counts t) : ¬ packs t := by
  obtain ⟨v,hv⟩ := (missing_iff t).mp h
  exact absent_reject v hv

theorem deckSize (t : Triples) :
    (deck t (dataWord t)).length ≤ 3*t.m+2+2*(3*t.m)^3+(dataWord t).length := by
  have s := flatBound (canonical t) (fun q => [true,answer q]) 2 (fun _ => le_rfl)
  have b := canonical_count t
  simp only [deck,flagged,unary,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate]
  omega

def preCost (m L : ℕ) :=
  let n := 3*m
  censusCost m L + (9*(n*(n^3+1))+2*(n+2+2*n^3+L)+8)

theorem preprocess_run (t : Triples) :
    ∃ k ≤ preCost t.m (dataWord t).length, Runs preprocess ![dataWord t,[],[]]
      ![checked t,[],[]] k := by
  obtain ⟨c,b,p⟩ := census_run t
  obtain ⟨k,h,q⟩ := dispatch_run (counts t) (deck t (dataWord t))
  have e : (counts t).flatMap unary = degreeWord t := by rw [counts,List.flatMap_map];rfl
  rw [e] at h q
  have l := degreeWord_bound t
  have d := deckSize t
  exact ⟨_,by unfold preCost;dsimp only;omega,Runs.seq p q⟩

theorem preClock (m L : ℕ) (h : m ≤ L) : preCost m L ≤ (L+2)^16 := by
  have a : preCost m L ≤ preCost L L := by
    unfold preCost censusCost scanCost degreeCost maskCost nestCost
    dsimp only
    gcongr
  apply a.trans
  unfold preCost censusCost scanCost degreeCost maskCost nestCost
  ring_nf
  omega

theorem preprocess_computed (t : Triples) :
    computes (compile preprocess) 16 (dataWord t) (checked t) := by
  obtain ⟨c,b,r⟩ := preprocess_run t
  have eq : (fun i : Fin 3 => if i = 0 then dataWord t else []) =
      ![dataWord t,[],[]] := by funext i;fin_cases i <;> rfl
  rw [← eq] at r
  exact correct _ _ _ _ _ r (b.trans (preClock _ _ (by
    simp only [dataWord,raw,List.flatMap_cons,List.length_append,unary,List.length_replicate]
    omega)))

theorem continues_iff (t : Triples) :
    0 ∉ counts t ↔ ∀ v : Fin (3*t.m), ∃ j : ↥t.candidates, v ∈ j.val := by
  rw [missing_iff,not_exists]
  apply forall_congr'
  intro v
  change degreeOf (t:=t) v ≠ 0 ↔ _
  rw [← Nat.pos_iff_ne_zero,degreeOf,Finset.card_pos]
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    exact ⟨⟨s,a⟩,b⟩
  · rintro ⟨j,h⟩
    exact ⟨j.val,Finset.mem_filter.mpr ⟨j.property,h⟩⟩

theorem missing_computed (t : Triples) (h : 0 ∈ counts t) :
    computes (compile preprocess) 16 (dataWord t) (encode unary Triples.reject) ∧
      (packs t ↔ feasible Triples.reject) := by
  refine ⟨by simpa [checked,h] using preprocess_computed t,iff_of_false (missing_sound t h) ?_⟩
  exact Triples.reject_infeasible
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

theorem accepted_count (t : Triples) :
    ((canonical t).filter answer).length = t.candidates.card := by
  have e : (((canonical t).filter answer).map members).toFinset = t.candidates := by
    ext S
    simp only [List.mem_toFinset,List.mem_map,List.mem_filter,canonical_cover,members]
    grind
  rw [← e,List.toFinset_card_of_nodup,List.length_map]
  exact List.Nodup.map_on (fun q a p b => members_inj q (List.mem_filter.mp a).1 p
    (List.mem_filter.mp b).1) ((canonical_unique t).filter _)

def addSeven := Code.atom fun h =>
  ![[],(if h 0 == some true then List.replicate 7 true else []) ++ keep h 1,
    recordBits (h 0 == some true) false (keep h 2)]

def weigh := Code.loop (fun h => h 0 == some true) (.seq dropHead addSeven)

theorem weigh_step (x : Bool) (r a b : Word) :
    Runs (.seq dropHead addSeven) ![true :: x :: r,a,b]
      ![r,(if x then List.replicate 7 true else []) ++ a,recordBits x false b] 2 := by
  refine Runs.seq (k:=1) (t:=![x :: r,a,b]) ?_ ?_
  · apply atomEq;funext i;fin_cases i <;> cases a <;> cases b <;> rfl
  apply atomEq;funext i;fin_cases i <;> cases x <;> cases a <;> cases b <;> rfl

theorem weigh_run (qs : List (Query t)) (r a b : Word) :
    ∃ z, Runs weigh ![flagged qs r,a,b]
      ![false :: r,List.replicate (7*(qs.filter answer).length) true ++ a,z] (3*qs.length+1) ∧
      ∀ u w c, Runs rewind ![flagged qs r,u,b] w c →
        Runs rewind ![false :: r,u,z] w (4*qs.length+c) := by
  induction qs generalizing a b with
  | nil => exact ⟨b,Runs.stop rfl,fun _ _ _ h => by simpa [flagged] using h⟩
  | cons q qs ih =>
    let x := answer q
    let y := if x then List.replicate 7 true else []
    obtain ⟨z,h,g⟩ := ih (y ++ a) (recordBits x false b)
    refine ⟨z,?_,?_⟩
    · rw [List.length_cons,show 3*(qs.length+1)+1=1+2+(3*qs.length+1) by omega]
      refine Runs.more rfl (weigh_step x (flagged qs r) a b) ?_
      have e : List.replicate (7*((q :: qs).filter answer).length) true ++ a =
          List.replicate (7*(qs.filter answer).length) true ++ (y ++ a) := by
        unfold y x
        cases hx : answer q <;> simp only [List.filter_cons,hx,Bool.false_eq_true,
          ite_false,ite_true,List.length_cons,Nat.mul_succ,List.replicate_add,
          List.append_assoc,List.nil_append]
      rw [e]
      exact h
    · intro u w c p
      rw [List.length_cons,show 4*(qs.length+1)+c=4*qs.length+(1+3+c) by omega]
      apply g
      have e := backStep x false (flagged qs r) u b
      simp only [Bool.and_false,Bool.false_eq_true,ite_false] at e
      exact Runs.more rfl e p

def subtractPairs := Code.loop (fun h => h 2 == some true)
  (.seq (.atom fun h => ![true :: keep h 0,[],[]])
    (.atom fun h => ![keep h 0,[],keep h 2]))

theorem subtract_run (n : ℕ) (r a : Word) :
    Runs subtractPairs ![r,List.replicate (2*n) true ++ a,List.replicate n true]
      ![List.replicate n true ++ r,a,[]] (3*n+1) := by
  induction n generalizing r with
  | zero => exact Runs.stop rfl
  | succ n ih =>
    rw [show 3*(n+1)+1=1+(1+1)+(3*n+1) by omega,Nat.mul_succ,
      List.replicate_succ (n:=n),List.replicate_succ (n:=2*n+1),
      List.replicate_succ (n:=2*n)]
    have e : (true :: List.replicate n true) ++ r = List.replicate n true ++ (true :: r) := by
      rw [← List.replicate_succ,List.replicate_succ',List.append_assoc];rfl
    rw [e]
    refine Runs.more rfl (Runs.seq (Runs.atom _ _) ?_) (ih _)
    apply atomEq;funext i;fin_cases i <;> cases r <;> cases List.replicate n true <;> rfl

def labelsNeeded (t : Triples) := 7*t.candidates.card - 2*(3*t.m)

theorem label_count (h : 0 ∉ counts t) :
    2*(3*t.m) + labelsNeeded t = 7*t.candidates.card := by
  have lower (l : List ℕ) (p : 0 ∉ l) : 2*l.length ≤ (l.flatMap unary).length := by
    induction l with
    | nil => simp
    | cons n l ih =>
      simp only [List.mem_cons,not_or] at p
      have := ih p.2
      simp only [List.length_cons,List.flatMap_cons,List.length_append,unary,List.length_replicate]
      omega
  have l := lower (counts t) h
  have e : (counts t).flatMap unary = degreeWord t := by rw [counts,List.flatMap_map];rfl
  rw [e,degreeWord_length,counts,List.length_map,List.length_finRange] at l
  unfold labelsNeeded
  omega

def liftSep := Code.atom fun h => ![[],keep h 1,false :: keep h 2]
def lowerSep := Code.atom fun h => ![false :: keep h 0,keep h 1,[]]

theorem liftSep_run (r a b : Word) :
    Runs liftSep ![false :: r,a,b] ![r,a,false :: b] 1 := by
  apply atomEq;funext i;fin_cases i <;> cases a <;> cases b <;> rfl

theorem lowerSep_run (r a b : Word) :
    Runs lowerSep ![r,a,false :: b] ![false :: r,a,b] 1 := by
  apply atomEq;funext i;fin_cases i <;> cases r <;> cases a <;> rfl

def countLabels := Code.seq (push [] [false] []) (.seq (transfer false)
  (.seq liftSep (.seq weigh (.seq rewind (.seq lowerSep subtractPairs)))))

theorem countLabels_run (h : 0 ∉ counts t) (r a : Word) :
    let n := 3*t.m
    Runs countLabels ![deck t r,a,[]] ![deck t r,unary (labelsNeeded t) ++ a,[]]
      (5*n+7*(canonical t).length+7) := by
  let n := 3*t.m
  let qs := canonical t
  let b := List.replicate n true
  obtain ⟨z,p,g⟩ := weigh_run qs r (false :: a) (false :: b)
  let u := List.replicate (7*(qs.filter answer).length) true ++ (false :: a)
  have back := g u ![flagged qs r,u,false :: b] 1 (Runs.stop rfl)
  have e : u = List.replicate (2*n) true ++ (unary (labelsNeeded t) ++ a) := by
    unfold u qs
    rw [accepted_count,← label_count h,List.replicate_add]
    simp only [n,unary,List.append_assoc,List.cons_append,List.nil_append]
  have s := subtract_run n (false :: flagged qs r) (unary (labelsNeeded t) ++ a)
  rw [← e] at s
  have eq : List.replicate n true ++ (false :: flagged qs r) = deck t r := by
    simp [deck,n,qs,unary]
  rw [eq] at s
  change Runs _ _ _ (5*n+7*qs.length+7)
  rw [show 5*n+7*qs.length+7 =
    1+(2*n+1+(1+(3*qs.length+1+(4*qs.length+1+(1+(3*n+1)))))) by omega]
  refine Runs.seq (push_run [] [false] [] _ _ _) (Runs.seq (transfer_run false n
    (flagged qs r) (false :: a) []) ?_)
  simp only [Bool.false_eq_true,ite_false,List.append_nil]
  exact Runs.seq (liftSep_run _ _ _) (Runs.seq p (Runs.seq back (Runs.seq (lowerSep_run _ _ _) s)))


def censusLabels := Code.seq census countLabels

theorem censusLabels_run (h : 0 ∉ counts t) :
    let n := 3*t.m
    ∃ c ≤ censusCost t.m (dataWord t).length + (5*n+7*n^3+7),
      Runs censusLabels ![dataWord t,[],[]]
        ![deck t (dataWord t),unary (labelsNeeded t) ++ degreeWord t,[]] c := by
  obtain ⟨k,b,p⟩ := census_run t
  have z := canonical_count t
  exact ⟨_,by omega,Runs.seq p (countLabels_run h _ _)⟩

theorem labelExpansion (h : 0 ∉ counts t) :
    labelsNeeded t = t.candidates.card + 2 * ((counts t).map (fun d => d-1)).sum := by
  have e (l : List ℕ) (p : 0 ∉ l) :
      (l.flatMap unary).length = (l.map (fun d => d-1)).sum + 2*l.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.mem_cons,not_or] at p
      have := ih p.2
      rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,List.length_cons]
      have a : (unary x).length = x+1 := by simp [unary]
      omega
  have a := e _ h
  have b : (counts t).flatMap unary = degreeWord t := by rw [counts,List.flatMap_map];rfl
  have l : (counts t).length = 3*t.m := by simp [counts]
  rw [b,degreeWord_length,l] at a
  have := label_count h
  omega
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def labelWord (t : Triples) := unary (labelsNeeded t) ++ degreeWord t
def liveOutput (t : Triples) := labelWord t ++ deck t (dataWord t)
def routed (t : Triples) :=
  if 0 ∈ counts t then encode unary Triples.reject else liveOutput t

def liveBranch (body : Code) := Code.loop (fun h => (h 1).isNone && (h 2).isSome)
  (.seq (shuttle true) (.seq countLabels body))

theorem live_run (h : 0 ∉ counts t) (body : Code) (out : Word) (k : ℕ)
    (p : Runs body ![deck t (dataWord t),labelWord t,[]] ![out,[],[]] k) :
    Runs (liveBranch body) ![deck t (dataWord t),[],(degreeWord t).reverse]
      ![out,[],[]] (1+(2*(degreeWord t).length+1+
        (5*(3*t.m)+7*(canonical t).length+7+k))+1) := by
  have s := shuttle_run true (deck t (dataWord t)) (degreeWord t).reverse []
  simp only [ite_true,List.reverse_reverse,List.append_nil,List.length_reverse] at s
  refine Runs.more ?_ (Runs.seq s (Runs.seq (countLabels_run h _ _) p)) (Runs.stop rfl)
  have pos : 0 < (degreeWord t).reverse.length := by
    rw [List.length_reverse,degreeWord_length];have := t.many;omega
  cases e : (degreeWord t).reverse with
  | nil => simp [e] at pos
  | cons => rfl

def routeWith (body : Code) := Code.seq census (.seq checkFields
  (.seq (liveBranch body) (.seq restore abortMissing)))

def routeCost (m L : ℕ) := preCost m L + 5*(3*m)+7*(3*m)^3+12

theorem route_run (t : Triples) (body : Code) (out : Word) (limit : ℕ)
    (p : 0 ∉ counts t → ∃ k ≤ limit, Runs body ![deck t (dataWord t),labelWord t,[]]
      ![out,[],[]] k) :
    ∃ k ≤ routeCost t.m (dataWord t).length + limit,
      Runs (routeWith body) ![dataWord t,[],[]]
        ![if 0 ∈ counts t then encode unary Triples.reject else out,[],[]] k := by
  obtain ⟨c,b,r⟩ := census_run t
  obtain ⟨d,z,a,w,s,e,f⟩ := check_run (counts t) (deck t (dataWord t)) []
  have eq : (counts t).flatMap unary = degreeWord t := by rw [counts,List.flatMap_map];rfl
  rw [eq] at z s e f
  have len := degreeWord_bound t
  have hd := deckSize t
  have hc := canonical_count t
  unfold routeCost preCost
  dsimp only
  split
  · rename_i m
    rw [ite_eq_left m] at f
    have stop : Runs (liveBranch body) ![deck t (dataWord t),a,w] ![deck t (dataWord t),a,w] 1 :=
      Runs.stop (by simp [heads,f])
    refine ⟨_,?_,Runs.seq r (Runs.seq s (Runs.seq stop
      (Runs.seq (restore_run w _ a) (abort_run _ _ f))))⟩
    rw [List.length_append,List.length_reverse];simp only [List.length_nil] at e;omega
  · rename_i m
    rw [ite_eq_right m] at f
    obtain ⟨rfl,rfl⟩ := f
    rw [List.append_nil] at s
    obtain ⟨k,l,u⟩ := p m
    exact ⟨_,by omega,Runs.seq r (Runs.seq s (Runs.seq (live_run m body out k u)
      (Runs.seq (Runs.stop rfl) (Runs.stop rfl))))⟩

theorem routeClock (m L : ℕ) (h : m ≤ L) :
    routeCost m L + (4*(7*(3*m)^3+1+3*m*((3*m)^3+1))+2) ≤ (L+2)^16 := by
  have a : routeCost m L + (4*(7*(3*m)^3+1+3*m*((3*m)^3+1))+2) ≤
      routeCost L L + (4*(7*(3*L)^3+1+3*L*((3*L)^3+1))+2) := by
    unfold routeCost preCost censusCost scanCost degreeCost maskCost nestCost
    dsimp only
    gcongr
  apply a.trans
  unfold routeCost preCost censusCost scanCost degreeCost maskCost nestCost
  ring_nf
  omega

theorem raw_size (t : Triples) : t.m ≤ (dataWord t).length := by
  simp only [dataWord,raw,List.flatMap_cons,List.length_append,unary,List.length_replicate]
  omega

theorem raw_correct {code : Code} {out : Word} {k d : ℕ}
    (r : Runs code ![dataWord t,[],[]] ![out,[],[]] k)
    (h : k ≤ ((dataWord t).length+2)^d) :
    computes (compile code) d (dataWord t) out := by
  have eq : (fun i : Fin 3 => if i = 0 then dataWord t else []) =
      ![dataWord t,[],[]] := by funext i;fin_cases i <;> rfl
  rw [← eq] at r
  exact correct _ _ _ _ _ r h

def exportLabels := Code.seq (shuttle false) restore

theorem routed_computed (t : Triples) :
    computes (compile (routeWith exportLabels)) 16 (dataWord t) (routed t) := by
  obtain ⟨c,b,r⟩ := route_run t exportLabels (liveOutput t) (4*(labelWord t).length+2) (by
    intro _
    let w := labelWord t
    refine ⟨2*w.length+1+(2*w.reverse.length+1),by rw [List.length_reverse];unfold w;omega,?_⟩
    refine Runs.seq (shuttle_run false _ w []) ?_
    simpa [liveOutput,w] using restore_run w.reverse (deck t (dataWord t)) [])
  apply raw_correct r
  have l := degreeWord_bound t
  have e := t.candidateBound
  have z := routeClock _ _ (raw_size t)
  simp only [labelWord,List.length_append,unary,List.length_replicate,List.length_singleton,
    labelsNeeded] at b
  omega

theorem strong_of_live (body : Code) (d : ℕ)
    (live : ∀ t : Triples, 0 ∉ counts t → ∃ (x : Instance) (k : ℕ),
      k ≤ ((dataWord t).length+2)^d ∧
      Runs body ![deck t (dataWord t),labelWord t,[]] ![encode unary x,[],[]] k ∧
      (packs t ↔ feasible x)) : StrongHard := by
  refine ⟨compile (routeWith body),max 16 d + 1,fun t => ?_⟩
  have ex : ∃ x : Instance, (packs t ↔ feasible x) ∧
      (0 ∈ counts t → x = Triples.reject) ∧
      (0 ∉ counts t → ∃ k ≤ ((dataWord t).length+2)^d,
        Runs body ![deck t (dataWord t),labelWord t,[]] ![encode unary x,[],[]] k) := by
    by_cases m : 0 ∈ counts t
    · exact ⟨Triples.reject,(missing_computed t m).2,fun _ => rfl,fun h => (h m).elim⟩
    obtain ⟨x,k,b,r,e⟩ := live t m
    exact ⟨x,e,fun h => (m h).elim,fun _ => ⟨k,b,r⟩⟩
  obtain ⟨x,e,u,p⟩ := ex
  obtain ⟨c,b,r⟩ := route_run t body _ _ p
  have eq : (if 0 ∈ counts t then encode unary Triples.reject else encode unary x) =
      encode unary x := by split <;> simp_all
  rw [eq] at r
  refine ⟨x,?_,e⟩
  rw [List.append_assoc]
  apply raw_correct (t:=t) r
  let L := (dataWord t).length+2
  have a : routeCost t.m (dataWord t).length ≤ L^16 :=
    (Nat.le_add_right _ _).trans (routeClock _ _ (raw_size t))
  have l : 2 ≤ L := by unfold L;omega
  rw [pow_succ]
  apply b.trans
  calc
    _ ≤ L^(max 16 d) + L^(max 16 d) := Nat.add_le_add
      (a.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    _ ≤ _ := by rw [← mul_two];exact Nat.mul_le_mul_left _ l
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def refill := Code.loop (fun h => h 1 == some false) (shuttle true)
def consume := Code.seq (.atom fun h => ![[],[],true :: keep h 2]) refill
def modulo := Code.loop (fun h => h 0 == some true) consume

def residue (d u : ℕ) (r a : Word) : Stacks :=
  ![r,unary (d-u) ++ a,List.replicate u true]

theorem remainder_step (d u : ℕ) (h : u < d) (r a : Word) :
    Runs (.atom fun h => ![[],[],true :: keep h 2])
      (residue d u (true :: r) a) (residue d (u+1) r a) 1 := by
  apply atomEq
  have e : unary (d-u) ++ a = true :: (unary (d-(u+1)) ++ a) := by
    rw [show d-u = d-(u+1)+1 by omega]
    simp [unary,List.replicate_succ]
  unfold residue
  rw [e,List.replicate_succ]
  funext i
  fin_cases i <;> cases List.replicate u true <;> rfl

theorem refill_run (d : ℕ) (h : 0 < d) (r a : Word) :
    Runs refill (residue d d r a) (residue d 0 r a) (2*d+3) := by
  have s := shuttle_run true r (List.replicate d true) (false :: a)
  simp only [ite_true,List.reverse_replicate,List.length_replicate] at s
  have e : List.replicate d true ++ (false :: a) = unary d ++ a := by simp [unary]
  rw [e] at s
  rw [show 2*d+3=1+(2*d+1)+1 by omega]
  unfold residue
  rw [Nat.sub_self,Nat.sub_zero]
  refine Runs.more rfl s (Runs.stop ?_)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  simp [heads,unary,List.replicate_succ]

theorem mod_run (d n u : ℕ) (h : u < d) (r a : Word) :
    ∃ k, k + 2*((u+n)%d) ≤ 7*n + 2*u + 1 ∧
      Runs modulo (residue d u (unary n ++ r) a)
        (residue d ((u+n)%d) (false :: r) a) k := by
  induction n generalizing u with
  | zero =>
    rw [Nat.add_zero,Nat.mod_eq_of_lt h]
    exact ⟨1,by omega,Runs.stop rfl⟩
  | succ n ih =>
    have e : unary (n+1) ++ r = true :: (unary n ++ r) := by simp [unary,List.replicate_succ]
    rw [e,show u+(n+1)=u+1+n by omega]
    have p := remainder_step d u h (unary n ++ r) a
    by_cases full : u+1=d
    · obtain ⟨k,b,g⟩ := ih 0 (by omega)
      rw [Nat.zero_add] at b g
      rw [full,Nat.add_mod_left]
      rw [full] at p
      exact ⟨_,by omega,Runs.more rfl (Runs.seq p (refill_run d (by omega) _ _)) g⟩
    · obtain ⟨k,b,g⟩ := ih (u+1) (by omega)
      have z : Runs refill (residue d (u+1) (unary n ++ r) a)
          (residue d (u+1) (unary n ++ r) a) 1 := by
        apply Runs.stop
        have l : 0 < d-(u+1) := by omega
        obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
        simp [heads,residue,eq,unary,List.replicate_succ]
      exact ⟨_,by omega,Runs.more rfl (Runs.seq p z) g⟩

def remainderFlag := Code.atom fun h => ![[(h 2).isSome],keep h 1,keep h 2]
def finishMod := Code.seq remainderFlag (.seq (shuttle true)
  (.seq (push [] [] [false]) (.seq drain (.atom fun h => ![keep h 0,[],[]]))))
def nondivisor := Code.seq modulo finishMod

theorem finish_run (d u : ℕ) (h : u < d) (r a : Word) :
    Runs finishMod (residue d u (false :: r) a)
      ![decide (u ≠ 0) :: r,a,[]] (2*u+2*d+5) := by
  let w := decide (u ≠ 0) :: r
  have f : Runs remainderFlag (residue d u (false :: r) a) (residue d u w a) 1 := by
    apply atomEq
    funext i
    fin_cases i
    · cases u <;> simp [w,residue,applyTop,heads,unary,List.replicate_succ]
    · exact congrFun (unchanged (residue d u (false :: r) a)) 1
    · exact congrFun (unchanged (residue d u (false :: r) a)) 2
  have s := shuttle_run true w (List.replicate u true) (unary (d-u) ++ a)
  simp only [ite_true,List.length_replicate,List.reverse_replicate] at s
  have e : List.replicate u true ++ (unary (d-u) ++ a) = unary d ++ a := by
    simp only [unary,List.append_assoc]
    rw [← List.append_assoc,List.replicate_append_replicate,show u+(d-u)=d by omega]
  rw [e] at s
  have z := drain_run d 0 w a
  rw [Nat.max_zero] at z
  rw [show 2*u+2*d+5=1+(2*u+1+(1+(2*d+1+1))) by omega]
  refine Runs.seq f (Runs.seq s (Runs.seq (push_run [] [] [false] _ _ _) (Runs.seq z ?_)))
  apply atomEq;funext i;fin_cases i <;> rfl

theorem nondivisor_run (p d : ℕ) (hd : 0 < d) (r a : Word) :
    ∃ k ≤ 7*p+2*d+6, Runs nondivisor ![unary p ++ r,unary d ++ a,[]]
      ![decide (p % d ≠ 0) :: r,a,[]] k := by
  obtain ⟨k,h,g⟩ := mod_run d p 0 hd r a
  rw [Nat.zero_add] at h g
  exact ⟨_,by omega,Runs.seq g (finish_run d _ (Nat.mod_lt _ hd) _ _)⟩

def andBit := Code.atom fun h => ![[],[h 0 == some true && h 1 == some true],[]]

def testFactor := Code.seq (fetch 0) (.seq copySecond
  (.seq (push [true,true] [true,true] []) (.seq nondivisor andBit)))

theorem factor_run (p i : ℕ) (hi : i < p) (r a : Word) (b : Bool) :
    let w := unary i ++ (unary p ++ r)
    ∃ k ≤ 23*p+41, Runs testFactor ![w,b :: a,[]]
      ![w,(decide ((p+2)%(i+2) ≠ 0) && b) :: a,[]] k := by
  let w := unary i ++ (unary p ++ r)
  have f := fetch_run [] i (unary p ++ r) (b :: a)
  simp only [List.flatMap_nil,List.nil_append,List.length_nil] at f
  obtain ⟨_,h,g⟩ := copySecond_run i p r (unary i ++ (b :: a))
  obtain ⟨_,l,z⟩ := nondivisor_run (p+2) (i+2) (by omega) w (b :: a)
  have e (n : ℕ) (u : Word) : unary (n+2) ++ u = [true,true] ++ (unary n ++ u) := by
    simp [unary,List.replicate_succ]
  rw [e p,e i] at z
  have m (x : Bool) : Runs andBit ![x :: w,b :: a,[]] ![w,(x && b) :: a,[]] 1 := by
    apply atomEq;funext j;fin_cases j <;> cases x <;> cases b <;> rfl
  exact ⟨_,by omega,Runs.seq f (Runs.seq g (Runs.seq (push_run _ _ [] _ _ _) (Runs.seq z (m _))))⟩

def factors := down testFactor
def passes (p n : ℕ) := (List.range n).all fun i => decide ((p+2)%(i+2) ≠ 0)

theorem factors_run (p n : ℕ) (h : n ≤ p) (r a : Word) (b : Bool) :
    ∃ k ≤ n*(23*p+43)+2,
      Runs factors ![unary n ++ (unary p ++ r),b :: a,[]]
        ![unary p ++ r,(passes p n && b) :: a,[]] k := by
  have aux (m : ℕ) (hm : m ≤ p) (x : Bool) :
      ∃ k ≤ m*(23*p+43)+1,
        Runs (.loop (fun h => h 0 == some true) (.seq dropHead testFactor))
          ![unary m ++ (unary p ++ r),x :: a,[]]
          ![false :: (unary p ++ r),(passes p m && x) :: a,[]] k := by
    induction m generalizing x with
    | zero => cases x <;> exact ⟨1,by simp,Runs.stop rfl⟩
    | succ m ih =>
      obtain ⟨k,u,g⟩ := factor_run p m hm r a x
      obtain ⟨j,z,q⟩ := ih (by omega) (decide ((p+2)%(m+2) ≠ 0) && x)
      have e : unary (m+1) ++ (unary p ++ r) = true :: (unary m ++ (unary p ++ r)) := by
        simp [unary,List.replicate_succ]
      rw [e,show (passes p (m+1) && x) = (passes p m && (decide ((p+2)%(m+2) ≠ 0) && x))
        by simp [passes,List.range_succ,Bool.and_assoc]]
      exact ⟨_,by rw [Nat.succ_mul];omega,Runs.more rfl (Runs.seq (drop_run _ _ _) g) q⟩
  obtain ⟨_,l,g⟩ := aux n h b
  exact ⟨_,by omega,Runs.seq g (drop_run _ _ _)⟩

theorem passes_spec (p : ℕ) : passes p p = true ↔ Nat.Prime (p+2) := by
  simp only [passes,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    Nat.prime_def_lt',Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    refine ⟨by omega,fun d lo hi => ?_⟩
    have e := h (d-2) (by omega)
    rwa [Nat.sub_add_cancel lo] at e
  · rintro ⟨_,h⟩ i l
    exact h _ (by omega) (by omega)

def primeTest := Code.seq dropHead (.seq dropHead (.seq duplicate
  (.seq (push [] [true] []) (.seq factors (push [true,true] [] [])))))

theorem primeTest_run (n : ℕ) (hn : 2 ≤ n) (r a : Word) :
    ∃ k ≤ n*(23*n+49)+12, Runs primeTest ![unary n ++ r,a,[]]
      ![unary n ++ r,trial n :: a,[]] k := by
  obtain ⟨p,rfl⟩ : ∃ p,n=p+2 := ⟨n-2,by omega⟩
  have eq : passes p p = trial (p+2) := by
    exact Bool.eq_iff_iff.mpr ((passes_spec p).trans (trial_spec _).symm)
  obtain ⟨k,b,g⟩ := factors_run p p le_rfl r a true
  rw [eq,Bool.and_true] at g
  have e : unary (p+2) ++ r = true :: true :: (unary p ++ r) := by simp [unary,List.replicate_succ]
  rw [e]
  refine ⟨_,?_,Runs.seq (drop_run _ _ _) (Runs.seq (drop_run _ _ _) (Runs.seq
    (duplicate_run p r a) (Runs.seq (push_run [] [true] [] _ _ _)
      (Runs.seq g (push_run [true,true] [] [] _ _ _)))))⟩
  nlinarith

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def branchCopy := Code.seq (.atom fun h => ![keep h 1 ++ keep h 0,[],[]])
  (.seq (.loop (fun h => h 0 == some true)
    (.seq dropHead (.seq (fetch 0) (push [false] [] [])))) dropHead)

theorem branchCopy_run (n : ℕ) (b : Bool) (r a : Word) :
    ∃ c ≤ 4*n+10, Runs branchCopy ![unary n ++ r,b :: a,[]]
      ![unary n ++ r,(if b then unary n else []) ++ a,[]] c := by
  let w := unary n ++ r
  have m : Runs (.atom fun h => ![keep h 1 ++ keep h 0,[],[]])
      ![w,b :: a,[]] ![b :: w,a,[]] 1 := by
    apply atomEq;funext i;fin_cases i <;> cases w <;> rfl
  have f := fetch_run [] n r a
  simp only [List.flatMap_nil,List.nil_append,List.length_nil] at f
  cases b
  · exact ⟨_,by omega,Runs.seq m (Runs.seq (Runs.stop rfl) (drop_run _ _ _))⟩
  · exact ⟨_,by omega,Runs.seq m (Runs.seq (Runs.more rfl
      (Runs.seq (drop_run _ _ _) (Runs.seq f (push_run [false] [] [] _ _ _)))
      (Runs.stop rfl)) (drop_run _ _ _))⟩

def offsetTop := Code.seq duplicate (.seq (fetch 2)
  (.seq (marks false) (.seq popOne (push [true] [] []))))

theorem offset_run (i d : ℕ) (r a : Word) :
    let w := unary i ++ (unary d ++ r)
    ∃ c ≤ 14*i+6*d+24, Runs offsetTop ![w,a,[]] ![unary (d+1+i) ++ w,a,[]] c := by
  let w := unary i ++ (unary d ++ r)
  have f := fetch_run [i,i] d r a
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,
    List.length_nil,List.length_append,List.append_assoc] at f
  have l : (unary i).length = i+1 := by simp [unary]
  have eq : unary (d+1+i) ++ w = [true] ++ (List.replicate d true ++ (unary i ++ w)) := by
    rw [show d+1+i=d+i+1 by omega]
    simp only [unary,List.replicate_succ,List.replicate_add,List.append_assoc,List.cons_append,
      List.nil_append]
  change ∃ c ≤ _, Runs _ _ ![unary (d+1+i) ++ w,a,[]] c
  rw [eq]
  exact ⟨_,by omega,Runs.seq (duplicate_run i _ _) (Runs.seq f (Runs.seq
    (marks_run false d (unary i ++ w) a []) (Runs.seq (popOne_run _ _) (push_run _ [] [] _ _ _))))⟩

def scanOne := Code.seq offsetTop (.seq primeTest (.seq branchCopy discard))
def scanPrimes := down scanOne
def scanWord (d m : ℕ) := (List.range m).flatMap fun i =>
  if trial (d+1+i) then unary (d+1+i) else []

theorem scanPrimes_run (d m : ℕ) (hd : 0 < d) (r a : Word) :
    let H := d+m
    ∃ c ≤ m*(H*(23*H+75)+50)+2,
      Runs scanPrimes ![unary m ++ (unary d ++ r),a,[]]
        ![unary d ++ r,scanWord d m ++ a,[]] c := by
  let H := d+m
  unfold scanWord scanPrimes
  apply down_run (limit:=H*(23*H+75)+48)
  intro i hi b
  let w := unary i ++ (unary d ++ r)
  let p := d+1+i
  have le : p ≤ H := by unfold p H;omega
  obtain ⟨_,x,f⟩ := offset_run i d r b
  obtain ⟨_,y,g⟩ := primeTest_run p (by unfold p;omega) w b
  obtain ⟨_,z,h⟩ := branchCopy_run p (trial p) w b
  obtain ⟨_,u,v⟩ := discard_run p w ((if trial p then unary p else []) ++ b)
  refine ⟨_,?_,Runs.seq f (Runs.seq g (Runs.seq h v))⟩
  have big : p*(23*p+49) ≤ H*(23*H+49) := by gcongr
  unfold H at *
  nlinarith

theorem scanWord_pool (s : ℕ) (hs : 0 < s) :
    scanWord (4*s) (primeLimit s-4*s) = (primePool s).flatMap unary := by
  have big : 4*s ≤ primeLimit s := by unfold primeLimit;nlinarith [Nat.zero_le (s^2)]
  let ok := fun p => decide (3 < p ∧ 4*s < p) && trial p
  have e : (List.range (4*s+1)).filter ok = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    rw [List.mem_range] at hx
    simp [ok,show ¬4*s < x by omega]
  change _ = ((List.range (primeLimit s+1)).filter ok).flatMap unary
  rw [show primeLimit s+1 = (4*s+1)+(primeLimit s-4*s) by omega,
    List.range_add,List.filter_append,e,List.nil_append]
  unfold scanWord
  generalize List.range (primeLimit s-4*s) = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    have z : ok (4*s+1+i) = trial (4*s+1+i) := by
      simp [ok,show 3 < 4*s+1+i by omega,show 4*s < 4*s+1+i by omega]
    rw [List.flatMap_cons,List.map_cons,List.filter_cons,z,ih]
    split <;> simp

def capture := Code.loop (fun h => h 0 == some true)
  (.seq dropHead (.seq shiftMarks (.atom fun h => ![keep h 0,[],false :: keep h 2])))

theorem capture_run (xs : List ℕ) (r a b : Word) :
    Runs capture ![unary xs.length ++ r,xs.flatMap unary ++ a,b]
      ![false :: r,a,(xs.flatMap unary).reverse ++ b]
      (2*(xs.flatMap unary).length+2*xs.length+1) := by
  induction xs generalizing b with
  | nil => exact Runs.stop rfl
  | cons x xs ih =>
    have e : unary (xs.length+1) ++ r = true :: (unary xs.length ++ r) := by
      simp [unary,List.replicate_succ]
    simp only [List.length_cons,List.flatMap_cons,List.length_append,List.reverse_append,
      List.append_assoc,e]
    have l : (unary x).length = x+1 := by simp [unary]
    rw [show 2*((unary x).length+(xs.flatMap unary).length)+2*(xs.length+1)+1 =
      1+(1+(2*x+1+1))+(2*(xs.flatMap unary).length+2*xs.length+1) by omega]
    refine Runs.more rfl (Runs.seq ?_ (Runs.seq (shiftMarks_run x (unary xs.length ++ r)
      (xs.flatMap unary ++ a) b) ?_)) (ih ((unary x).reverse ++ b))
    · apply atomEq
      generalize unary x ++ (xs.flatMap unary ++ a) = w
      funext i;fin_cases i <;> cases w <;> cases b <;> rfl
    · apply atomEq
      have z : (unary x).reverse ++ b = false :: (List.replicate x true ++ b) := by simp [unary]
      rw [z]
      generalize List.replicate x true ++ b = w
      generalize unary xs.length ++ r = u
      funext i;fin_cases i <;> cases w <;> cases u <;> rfl

def wipeOne := Code.loop (fun h => (h 1).isSome) popOne

theorem wipe_run (r a b : Word) :
    Runs wipeOne ![r,a,b] ![r,[],b] (2*a.length+1) := by
  induction a with
  | nil => exact Runs.stop rfl
  | cons x a ih =>
    rw [List.length_cons,show 2*(a.length+1)+1 = 1+1+(2*a.length+1) by omega]
    refine Runs.more rfl ?_ ih
    apply atomEq;funext i;fin_cases i <;> cases r <;> cases b <;> rfl

def selectPrefix := Code.seq capture (.seq wipeOne (.seq dropHead restore))

theorem select_run (xs : List ℕ) (r a : Word) :
    Runs selectPrefix ![unary xs.length ++ r,xs.flatMap unary ++ a,[]]
      ![xs.flatMap unary ++ r,[],[]]
      (4*(xs.flatMap unary).length+2*xs.length+2*a.length+4) := by
  let w := xs.flatMap unary
  have e := restore_run w.reverse r []
  rw [List.reverse_reverse,List.length_reverse] at e
  have h := capture_run xs r a []
  rw [List.append_nil] at h
  rw [show 4*(xs.flatMap unary).length+2*xs.length+2*a.length+4 =
    2*(xs.flatMap unary).length+2*xs.length+1+(2*a.length+1+(1+(2*(xs.flatMap unary).length+1))) by omega]
  refine Runs.seq h (Runs.seq (wipe_run _ _ _) (Runs.seq ?_ e))
  apply atomEq;funext i;fin_cases i <;> cases w.reverse <;> rfl

def collect := Code.seq scanPrimes (.seq discard selectPrefix)
def poolCost (s : ℕ) :=
  let H := primeLimit s
  H*(H*(23*H+75)+50)+2+(4*s*3+2+(4*((H+1)*(H+1))+2*s+4))

theorem collect_run (s : ℕ) (hs : 0 < s) (r : Word) :
    ∃ k ≤ poolCost s,
      Runs collect ![unary (primeLimit s-4*s) ++ (unary (4*s) ++ (unary s ++ r)),[],[]]
        ![(primeList s).flatMap unary ++ r,[],[]] k := by
  let H := primeLimit s
  have big : 4*s ≤ primeLimit s := by unfold primeLimit;nlinarith [Nat.zero_le (s^2)]
  obtain ⟨_,b,p⟩ := scanPrimes_run (4*s) (primeLimit s-4*s) (by omega) (unary s ++ r) []
  rw [Nat.add_sub_of_le big] at b
  rw [scanWord_pool s hs,List.append_nil] at p
  let a := ((primePool s).drop s).flatMap unary
  have eq : (primePool s).flatMap unary = (primeList s).flatMap unary ++ a := by
    unfold primeList a
    rw [← List.flatMap_append,List.take_append_drop]
  obtain ⟨_,d,q⟩ := discard_run (4*s) (unary s ++ r) ((primePool s).flatMap unary)
  have u := select_run (primeList s) r a
  rw [primeList_length,← eq] at u
  have len : ((primePool s).flatMap unary).length ≤ (H+1)*(H+1) := by
    have g (l : List ℕ) (z : ∀ i ∈ l,i ≤ H) :
        (l.flatMap unary).length ≤ l.length*(H+1) := by
      induction l with
      | nil => simp
      | cons i l ih =>
        have := ih (fun j hj => z j (List.mem_cons_of_mem _ hj))
        have := z i (by simp)
        rw [List.flatMap_cons,List.length_cons,List.length_append,add_mul,one_mul]
        have : (unary i).length = i+1 := by simp [unary]
        omega
    apply (g _ (fun i hi => ((pool_spec _ _).mp hi).2.2.2)).trans
    apply Nat.mul_le_mul_right
    exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  rw [eq,List.length_append] at len
  refine ⟨_,?_,Runs.seq p (Runs.seq q u)⟩
  have top := Nat.mul_le_mul_right (H*(23*H+75)+50) (Nat.sub_le H (4*s))
  unfold H at *
  unfold poolCost
  dsimp only
  omega
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

theorem repeatedMarks (n k : ℕ) :
    (List.range n).flatMap (fun _ => List.replicate k true) =
      List.replicate (k*n) true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih,Nat.mul_succ,List.replicate_add]
    simp

def scaleMarks (k : ℕ) := down (push [] (List.replicate k true) [])

theorem scale_run (k n : ℕ) (r a : Word) :
    ∃ c ≤ n*3+2, Runs (scaleMarks k) ![unary n ++ r,a,[]]
      ![r,List.replicate (k*n) true ++ a,[]] c := by
  rw [← repeatedMarks]
  exact down_run _ n 1 r _ (fun _ _ b => ⟨1,le_rfl,push_run _ _ _ _ b _⟩) a

def block (k l : ℕ) := Code.seq copySecond (.seq (scaleMarks k)
  (push [] (List.replicate l true) []))

theorem block_run (k l i s : ℕ) (hi : i < s) (r a : Word) :
    let w := unary i ++ (unary s ++ r)
    ∃ c ≤ 13*s+15, Runs (block k l) ![w,a,[]]
      ![w,List.replicate (l+k*s) true ++ a,[]] c := by
  obtain ⟨_,b,p⟩ := copySecond_run i s r a
  obtain ⟨_,d,q⟩ := scale_run k s (unary i ++ (unary s ++ r)) a
  rw [List.replicate_add,List.append_assoc]
  exact ⟨_,by omega,Runs.seq p (Runs.seq q (push_run [] _ [] _ _ _))⟩

def quadraticField (k l m : ℕ) :=
  Code.seq duplicate (.seq (push [] (unary m) []) (down (block k l)))

def quadCost (s : ℕ) := 6*s+6+(1+(s*(13*s+15+2)+2))

theorem quadratic_run (k l m s : ℕ) (r a : Word) :
    ∃ c ≤ quadCost s, Runs (quadraticField k l m) ![unary s ++ r,a,[]]
      ![unary s ++ r,unary ((l+k*s)*s+m) ++ a,[]] c := by
  obtain ⟨c,h,g⟩ := down_run (block k l) s (13*s+15) (unary s ++ r)
    (fun _ => List.replicate (l+k*s) true)
    (fun i hi b => block_run k l i s hi r b) (unary m ++ a)
  rw [repeatedMarks] at g
  have eq : unary ((l+k*s)*s+m) ++ a = List.replicate ((l+k*s)*s) true ++ (unary m ++ a) := by
    simp only [unary,List.replicate_add,List.append_assoc]
  rw [eq]
  exact ⟨_,by unfold quadCost;omega,Runs.seq (duplicate_run _ _ _)
    (Runs.seq (push_run [] _ [] _ _ _) g)⟩

def bounds := Code.seq (quadraticField 0 4 0) (quadraticField 128 252 128)
def boundWord (s : ℕ) := unary (primeLimit s-4*s) ++ unary (4*s)

theorem bounds_run (s : ℕ) (r a : Word) :
    ∃ c ≤ 2*quadCost s, Runs bounds ![unary s ++ r,a,[]]
      ![unary s ++ r,boundWord s ++ a,[]] c := by
  obtain ⟨_,b,p⟩ := quadratic_run 0 4 0 s r a
  simp only [zero_mul,add_zero] at p
  obtain ⟨_,d,q⟩ := quadratic_run 128 252 128 s r (unary (4*s) ++ a)
  have e : primeLimit s-4*s = (252+128*s)*s+128 := by
    have z : primeLimit s = (252+128*s)*s+128+4*s := by unfold primeLimit;ring
    rw [z,Nat.add_sub_cancel]
  rw [boundWord,e,List.append_assoc]
  exact ⟨_,by omega,Runs.seq p q⟩

theorem export_run_word (w r : Word) :
    Runs exportLabels ![r,w,[]] ![w ++ r,[],[]] (4*w.length+2) := by
  rw [show 4*w.length+2 = 2*w.length+1+(2*w.reverse.length+1) by rw [List.length_reverse];omega]
  refine Runs.seq (shuttle_run false _ w []) ?_
  simpa using restore_run w.reverse r []

def makePrimes := Code.seq duplicate (.seq bounds (.seq exportLabels collect))
def primeCost (s : ℕ) :=
  6*s+6+(2*quadCost s+(4*(primeLimit s+2)+2+poolCost s))

theorem makePrimes_run (s : ℕ) (hs : 0 < s) (r : Word) :
    ∃ c ≤ primeCost s, Runs makePrimes ![unary s ++ r,[],[]]
      ![(primeList s).flatMap unary ++ (unary s ++ r),[],[]] c := by
  obtain ⟨_,b,p⟩ := bounds_run s (unary s ++ r) []
  rw [List.append_nil] at p
  have q := export_run_word (boundWord s) (unary s ++ (unary s ++ r))
  have e : (boundWord s).length = primeLimit s + 2 := by
    have top : 4*s ≤ primeLimit s := by unfold primeLimit;nlinarith [Nat.zero_le (s^2)]
    simp [boundWord,unary];omega
  rw [e,boundWord,List.append_assoc] at q
  obtain ⟨_,d,g⟩ := collect_run s hs (unary s ++ r)
  exact ⟨_,by unfold primeCost;omega,Runs.seq (duplicate_run _ _ _) (Runs.seq p (Runs.seq q g))⟩

def primeStage := routeWith (.seq exportLabels makePrimes)
def primeOutput (t : Triples) :=
  if 0 ∈ counts t then encode unary Triples.reject
  else (primeList (labelsNeeded t)).flatMap unary ++ liveOutput t

theorem primeStage_run (t : Triples) :
    ∃ k ≤ routeCost t.m (dataWord t).length +
      (4*(labelWord t).length+2+primeCost (labelsNeeded t)),
      Runs primeStage ![dataWord t,[],[]] ![primeOutput t,[],[]] k := by
  apply route_run
  intro h
  have pos : 0 < labelsNeeded t := by
    have := labelExpansion h
    have := label_count h
    have := t.many
    omega
  obtain ⟨_,b,p⟩ := makePrimes_run (labelsNeeded t) pos (degreeWord t ++ deck t (dataWord t))
  have e : liveOutput t = unary (labelsNeeded t) ++ (degreeWord t ++ deck t (dataWord t)) := by
    rw [liveOutput,labelWord,List.append_assoc]
  rw [← e] at p
  exact ⟨_,by omega,Runs.seq (export_run_word _ _) p⟩

theorem primeClock (s : ℕ) : primeCost s ≤ (s+2)^30 := by
  unfold primeCost poolCost quadCost primeLimit
  ring_nf
  omega

theorem primeStage_computed (t : Triples) :
    computes (compile primeStage) 241 (dataWord t) (primeOutput t) := by
  obtain ⟨_,b,p⟩ := primeStage_run t
  apply raw_correct p
  let L := (dataWord t).length
  let s := labelsNeeded t
  have m : t.m ≤ L := raw_size t
  have a : s ≤ 7*(3*t.m)^3 := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ t.candidateBound)
  have e : s+2 ≤ (L+2)^8 := by
    have h : 7*(3*t.m)^3 ≤ 7*(3*L)^3 := by gcongr
    apply (Nat.add_le_add_right (a.trans h) 2).trans
    ring_nf
    omega
  have f : primeCost s ≤ (L+2)^240 := by
    apply (primeClock s).trans
    exact (Nat.pow_le_pow_left e 30).trans (by rw [← pow_mul])
  have g : routeCost t.m L + (4*(labelWord t).length+2) ≤ (L+2)^16 := by
    have z := routeClock _ _ m
    have l := degreeWord_bound t
    simp only [labelWord,List.length_append,unary,List.length_replicate,List.length_singleton]
    unfold s at a
    omega
  apply b.trans
  rw [← add_assoc]
  have u := g.trans (Nat.pow_le_pow_right (by omega) (by decide : 16 ≤ 240))
  apply (Nat.add_le_add u f).trans
  rw [← mul_two,pow_succ _ 240]
  exact Nat.mul_le_mul_left _ (by omega)
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def ranking {α : Type} [DecidableEq α] (l : List α) (n : ℕ) (len : l.length = n)
    (nd : l.Nodup) (all : ∀ x,x ∈ l) : Fin n ≃ α where
  toFun i := l[i.val]'(by rw [len];exact i.isLt)
  invFun x := ⟨l.idxOf x,by rw [← len];exact List.idxOf_lt_length_iff.mpr (all x)⟩
  left_inv i := Fin.ext (nd.idxOf_getElem _ _)
  right_inv x := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (all x))

def accepted (t : Triples) := ((canonical t).filter answer).map members

theorem mem_accepted (S : Finset (Fin (3*t.m))) :
    S ∈ accepted t ↔ S ∈ t.candidates := by
  simp only [accepted,List.mem_map,List.mem_filter,canonical_cover,members]
  grind

def originals (t : Triples) : List ↥t.candidates :=
  (accepted t).attachWith (· ∈ t.candidates) (fun _ h => (mem_accepted _).mp h)

theorem original_mem (j : ↥t.candidates) : j ∈ originals t :=
  (List.mem_attachWith _ j).mpr ((mem_accepted _).mpr j.property)

theorem originals_nd (t : Triples) : (originals t).Nodup := by
  apply List.nodup_attachWith.mpr
  exact List.Nodup.map_on (fun q a p b => members_inj q (List.mem_filter.mp a).1 p
    (List.mem_filter.mp b).1) ((canonical_unique t).filter _)

def occurrences (v : Fin (3*t.m)) : List {j : ↥t.candidates // v ∈ j.val} :=
  ((originals t).filter (fun j => decide (v ∈ j.val))).attachWith
    (fun j => v ∈ j.val) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

theorem occurrence_mem (v : Fin (3*t.m)) (j : {j : ↥t.candidates // v ∈ j.val}) :
    j ∈ occurrences v :=
  (List.mem_attachWith _ j).mpr (List.mem_filter.mpr ⟨original_mem _,decide_eq_true j.property⟩)

theorem occurrence_length (v : Fin (3*t.m)) : (occurrences v).length = degreeOf v := by
  let l := (originals t).filter (fun j => decide (v ∈ j.val))
  have nd : (l.map Subtype.val).Nodup :=
    List.Nodup.map Subtype.val_injective ((originals_nd t).filter _)
  have e : (l.map Subtype.val).toFinset = t.candidates.filter fun S => v ∈ S := by
    ext S
    rw [List.mem_toFinset,List.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨j,h,rfl⟩
      exact ⟨j.property,of_decide_eq_true (List.mem_filter.mp h).2⟩
    · rintro ⟨h,a⟩
      exact ⟨⟨S,h⟩,List.mem_filter.mpr ⟨original_mem _,decide_eq_true a⟩,rfl⟩
  rw [degreeOf,← e,List.toFinset_card_of_nodup nd,List.length_map,occurrences,List.length_attachWith]

def links (t : Triples) (v : Fin (3*t.m)) := degreeOf (t:=t) v - 1

def cloneOrder (h : 0 ∉ counts t) (v : Fin (3*t.m)) :
    Fin (links t v+1) ≃ {j : ↥t.candidates // v ∈ j.val} :=
  ranking (occurrences v) _ (by
    have z : degreeOf (t:=t) v ≠ 0 := fun e => h ((missing_iff t).mpr ⟨v,e⟩)
    rw [occurrence_length,links];omega)
    (List.nodup_attachWith.mpr ((originals_nd t).filter _)) (occurrence_mem v)

abbrev Bridge (t : Triples) := Σ v, Fin (links t v)
abbrev EdgeId (t : Triples) := ↥t.candidates ⊕ (Bridge t × Bool)

def bridges (t : Triples) : List (Bridge t) :=
  (List.finRange (3*t.m)).flatMap fun v => (List.finRange (links t v)).map (Sigma.mk v)

theorem bridges_nd (t : Triples) : (bridges t).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun v _ => ?_,List.Pairwise.imp ?_ (List.nodup_finRange _)⟩
  · apply List.Nodup.map _ (List.nodup_finRange _)
    intro i j e
    simpa using e
  · intro i j ne
    apply List.disjoint_left.mpr
    intro b x y
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp x
    obtain ⟨_,_,e⟩ := List.mem_map.mp y
    exact ne (congrArg Sigma.fst e.symm)

def edgeOrder (t : Triples) : List (EdgeId t) :=
  (originals t).map Sum.inl ++ (bridges t).flatMap fun b =>
    [Sum.inr (b,false),Sum.inr (b,true)]

theorem edgeOrder_nd (t : Triples) : (edgeOrder t).Nodup := by
  refine List.nodup_append.mpr ⟨(originals_nd t).map Sum.inl_injective,?_,?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨by simp,List.Pairwise.imp ?_ (bridges_nd t)⟩
    intro i j ne
    simp [Function.onFun,List.disjoint_left]
    grind
  · simp only [List.mem_map,List.mem_flatMap]
    grind

theorem edge_mem (e : EdgeId t) : e ∈ edgeOrder t := by
  rcases e with j|⟨⟨v,i⟩,a⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j,original_mem _,rfl⟩)
  · apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨⟨v,i⟩,?_,by cases a <;> simp⟩
    exact List.mem_flatMap.mpr ⟨v,List.mem_finRange _,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩

theorem edge_length (h : 0 ∉ counts t) : (edgeOrder t).length = labelsNeeded t := by
  have a : (originals t).length = t.candidates.card := by
    rw [originals,List.length_attachWith,accepted,List.length_map,accepted_count]
  have b : (bridges t).length = ((counts t).map (fun d => d-1)).sum := by
    rw [bridges,List.length_flatMap,counts,List.map_map]
    congr 2
    funext v
    rw [List.length_map,List.length_finRange];rfl
  rw [edgeOrder,List.length_append,List.length_map,a,labelExpansion h,← b]
  simp [List.length_flatMap,mul_comm]

def edgeRank (h : 0 ∉ counts t) : Fin (labelsNeeded t) ≃ EdgeId t :=
  ranking (edgeOrder t) _ (edge_length h) (edgeOrder_nd t) edge_mem

def primeOrder (s : ℕ) : List ↥(primeList s).toFinset :=
  (primeList s).attachWith (· ∈ (primeList s).toFinset) (fun _ h => List.mem_toFinset.mpr h)

def primeRank (s : ℕ) : Fin s ≃ ↥(primeList s).toFinset :=
  ranking (primeOrder s) _ (by rw [primeOrder,List.length_attachWith,primeList_length])
    (List.nodup_attachWith.mpr ((primeList_sorted s).imp fun h => ne_of_lt h))
    (fun p => (List.mem_attachWith _ _).mpr (List.mem_toFinset.mp p.property))

def assignment (h : 0 ∉ counts t) : EdgeId t ≃ ↥(primeList (labelsNeeded t)).toFinset :=
  (edgeRank h).symm.trans (primeRank (labelsNeeded t))

theorem rank_pair (h : 0 ∉ counts t) (i : Fin (labelsNeeded t)) :
    assignment h (edgeRank h i) = primeRank _ i := by simp [assignment]

def expanded (h : 0 ∉ counts t) :=
  Expansion.triple (Expansion.original (links t) (fun j : ↥t.candidates => j.val)
    (cloneOrder h)) (Expansion.endpoint (links t))

theorem expanded_iff (h : 0 ∉ counts t) : exactCover (expanded h) ↔ packs t :=
  (Expansion.expandedCover (links t) (fun j : ↥t.candidates => j.val)
    (cloneOrder h)).trans t.candidateCover.symm

theorem expanded_facts (h : 0 ∉ counts t) :
    (∀ j,(expanded h j).card = 3) ∧ Function.Injective (expanded h) ∧
    (∀ x,(Finset.univ.filter fun j => x ∈ expanded h j).card ≤ 3) :=
  Expansion.expandedStructure (links t) (fun j : ↥t.candidates => j.val) (cloneOrder h)
    (fun j => ((t.mem_candidates _).mp j.property).1)

abbrev Vertex (t : Triples) := (Σ v, Fin (links t v+1)) ⊕ (Bridge t × Bool)

theorem orderedReduction (h : 0 ∉ counts t) :
    let D := (primeList (labelsNeeded t)).toFinset
    ∃ E : ℕ → Finset (Vertex t), (∀ j, E (assignment h j).val = expanded h j) ∧
      ∃ w : Vertex t → ℕ, Labelling D E w ∧
      (∀ v,w v ≤ (primeLimit D.card)^3*(2+12*D.card)) ∧
      ∃ b : Batch, b.W = width D E w ∧
      (∃ e : Rows D E w ≃ Fin b.B, ∀ i,b.L (e i) = rowLength D E w i) ∧
      (feasible (makeInstance b (insert 3 D) D.card (Finset.univ.sup b.L)) ↔ packs t) := by
  have : Nonempty (Vertex t) := ⟨Sum.inl ⟨⟨0,by have := t.many;omega⟩,0⟩⟩
  obtain ⟨tri,inj,deg⟩ := expanded_facts h
  have dv : 3 ∣ Fintype.card (Vertex t) := by
    unfold Vertex Bridge
    rw [Expansion.expandedCard,Fintype.card_fin]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨c,pr⟩ := primeList_spec (labelsNeeded t)
  obtain ⟨E,lab,w,l,m,b,u,r,g⟩ := assignedReduction (expanded h) tri inj deg dv _
    (assignment h).symm (by rw [c];exact pr)
  refine ⟨E,fun j => ?_,w,l,m,b,u,r,g.trans (expanded_iff h)⟩
  rw [lab,Equiv.symm_apply_apply]
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

theorem rank_value (s : ℕ) (i : Fin s) :
    (primeRank s i).val = (primeList s)[i.val]'(by rw [primeList_length];exact i.isLt) := by
  simp [primeRank,ranking,primeOrder]

theorem fieldLookup (xs : List ℕ) (i : ℕ) (hi : i < xs.length) (r a : Word) :
    ∃ k ≤ 5*(xs.flatMap unary).length,
      Runs lookup ![xs.flatMap unary ++ r,unary i ++ a,[]]
        ![xs.flatMap unary ++ r,unary xs[i] ++ a,[]] k := by
  have eq : xs.flatMap unary = (xs.take i).flatMap unary ++
      (unary xs[i] ++ (xs.drop (i+1)).flatMap unary) := by
    rw [← List.flatMap_cons,← List.flatMap_append,← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have b (l : List ℕ) : l.length ≤ (l.flatMap unary).length := by
    induction l with
    | nil => simp
    | cons x l ih => simp [unary];omega
  have h := b (xs.take i)
  have l : (unary xs[i]).length = xs[i]+1 := by simp [unary]
  have p := lookup_run (xs.take i) xs[i] ((xs.drop (i+1)).flatMap unary ++ r) a
  rw [List.length_take_of_le hi.le] at p h
  rw [eq,List.append_assoc,List.append_assoc (unary xs[i])]
  exact ⟨_,by simp only [List.length_append,l];omega,p⟩

theorem tableSize (s : ℕ) :
    ((primeList s).flatMap unary).length ≤ s*(primeLimit s+1) := by
  have e (l : List ℕ) (h : ∀ p ∈ l,p ≤ primeLimit s) :
      (l.flatMap unary).length ≤ l.length*(primeLimit s+1) := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      have := h x (by simp)
      have := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      rw [List.length_cons,List.flatMap_cons,List.length_append,add_mul,one_mul]
      have : (unary x).length = x+1 := by simp [unary]
      omega
  exact (e _ (fun p hp => ((primeList_spec s).2 p (List.mem_toFinset.mpr hp)).2.2.2)).trans
    (by rw [primeList_length])

theorem assigned_lookup (h : 0 ∉ counts t) (j : EdgeId t) (a : Word) :
    let s := labelsNeeded t
    ∃ k ≤ 5*(s*(primeLimit s+1)), Runs lookup
      ![primeOutput t,unary ((edgeRank h).symm j).val ++ a,[]]
      ![primeOutput t,unary (assignment h j).val ++ a,[]] k := by
  let i := (edgeRank h).symm j
  have hi : i.val < (primeList (labelsNeeded t)).length := by rw [primeList_length];exact i.isLt
  obtain ⟨k,b,r⟩ := fieldLookup _ _ hi (liveOutput t) a
  have e : (assignment h j).val = (primeList (labelsNeeded t))[i.val] := rank_value _ i
  rw [primeOutput,ite_eq_right h,e]
  exact ⟨k,b.trans (Nat.mul_le_mul_left _ (tableSize _)),r⟩

def copyMarks := Code.seq (fetch 1) (.seq shiftMarks (.seq popOne (shuttle true)))

theorem copyMarks_run (i y : ℕ) (r a : Word) :
    let w := unary i ++ (unary y ++ r)
    Runs copyMarks ![w,a,[]] ![w,List.replicate y true ++ a,[]] (4*i+8*y+12) := by
  have f := fetch_run [i] y r a
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_nil,List.length_cons] at f
  have l : (unary i).length = i+1 := by simp [unary]
  rw [l] at f
  have g := shiftMarks_run y (unary i ++ (unary y ++ r)) a []
  rw [List.append_nil] at g
  have p : Runs popOne ![unary i ++ (unary y ++ r),false :: a,List.replicate y true]
      ![unary i ++ (unary y ++ r),a,List.replicate y true] 1 := by
    apply atomEq
    generalize unary i ++ (unary y ++ r) = w
    generalize List.replicate y true = z
    funext u;fin_cases u <;> cases w <;> cases z <;> rfl
  have q := shuttle_run true (unary i ++ (unary y ++ r)) (List.replicate y true) a
  simp only [ite_true,List.length_replicate,List.reverse_replicate] at q
  rw [show 4*i+8*y+12 = 1+(4*(i+1+y)+1+3)+(2*y+1+(1+(2*y+1))) by omega]
  exact Runs.seq f (Runs.seq g (Runs.seq p q))

def bring := Code.seq (push [false] [] []) (.seq (marks false) popOne)
theorem bring_run (x : ℕ) (r a : Word) :
    Runs bring ![r,unary x ++ a,[]] ![unary x ++ r,a,[]] (2*x+3) := by
  rw [show 2*x+3=1+(2*x+1+1) by omega]
  refine Runs.seq (push_run [false] [] [] _ _ _) (Runs.seq (marks_run false x _ _ _) ?_)
  simpa [unary] using popOne_run (unary x ++ r) a

def multiply := Code.seq (push [] [false] []) (.seq (down copyMarks) (.seq discard bring))
def mulCost (x y : ℕ) := 1+(x*(4*x+8*y+12+2)+2+(y*3+2+(2*(x*y)+3)))

theorem multiply_run (x y : ℕ) (r a : Word) :
    ∃ k ≤ mulCost x y, Runs multiply ![unary x ++ (unary y ++ r),a,[]]
      ![unary (x*y) ++ r,a,[]] k := by
  obtain ⟨_,b,p⟩ := down_run copyMarks x (4*x+8*y+12) (unary y ++ r)
    (fun _ => List.replicate y true) (fun i hi u => ⟨_,by omega,copyMarks_run i y r u⟩)
    (false :: a)
  rw [repeatedMarks,mul_comm y x,show List.replicate (x*y) true ++ (false :: a) =
    unary (x*y) ++ a by simp [unary]] at p
  obtain ⟨_,d,q⟩ := discard_run y r (unary (x*y) ++ a)
  exact ⟨_,by unfold mulCost;omega,Runs.seq (push_run [] [false] [] _ _ _)
    (Runs.seq p (Runs.seq q (bring_run _ _ _)))⟩

def multiplyRank := Code.seq (push [] [true] []) (.seq lookup (.seq bring multiply))
def stepCost (s x : ℕ) :=
  let H := primeLimit s
  1+(5*(x+1+s*(H+1))+(2*H+3+mulCost H x))

theorem multiplyRank_run (h : 0 ∉ counts t) (j : EdgeId t) (x : ℕ) (a : Word) :
    ∃ k ≤ stepCost (labelsNeeded t) x, Runs multiplyRank
      ![unary x ++ primeOutput t,unary ((edgeRank h).symm j).val ++ a,[]]
      ![unary ((assignment h j).val*x) ++ primeOutput t,a,[]] k := by
  let s := labelsNeeded t
  let i := (edgeRank h).symm j
  let p := (assignment h j).val
  have top : p ≤ primeLimit s := ((primeList_spec s).2 p (assignment h j).property).2.2.2
  have hi : i.val < (primeList s).length := by rw [primeList_length];exact i.isLt
  obtain ⟨_,b,g⟩ := fieldLookup (x :: primeList s) (i.val+1)
    (by rw [List.length_cons];omega) (liveOutput t) a
  have e : (primeList s)[i.val] = p := (rank_value s i).symm
  rw [List.getElem_cons_succ,e,List.flatMap_cons,List.append_assoc] at g
  rw [List.flatMap_cons,List.length_append,show (unary x).length=x+1 by simp [unary]] at b
  have inc : unary (i.val+1) ++ a = [true] ++ (unary i.val ++ a) := by
    simp [unary,List.replicate_succ]
  rw [inc] at g
  obtain ⟨_,d,q⟩ := multiply_run p x ((primeList s).flatMap unary ++ liveOutput t) a
  rw [primeOutput,ite_eq_right h]
  refine ⟨_,?_,Runs.seq (push_run [] [true] [] _ _ _) (Runs.seq g
    (Runs.seq (bring_run _ _ _) q))⟩
  have z : mulCost p x ≤ mulCost (primeLimit s) x := by unfold mulCost;gcongr
  have := tableSize s
  unfold stepCost
  dsimp only
  unfold s at *
  omega

def rankStream (h : 0 ∉ counts t) (js : List (EdgeId t)) (a : Word) :=
  js.flatMap (fun j => true :: unary ((edgeRank h).symm j).val) ++ (false :: a)
def factorProduct (h : 0 ∉ counts t) (js : List (EdgeId t)) :=
  (js.map fun j => (assignment h j).val).prod
def foldRanks := Code.loop (fun h => h 1 == some true) (.seq popOne multiplyRank)

theorem foldRanks_run (h : 0 ∉ counts t) (js : List (EdgeId t)) (x M : ℕ) (a : Word)
    (cap : factorProduct h js * x ≤ M) :
    ∃ k ≤ js.length*(stepCost (labelsNeeded t) M+2)+1,
      Runs foldRanks ![unary x ++ primeOutput t,rankStream h js a,[]]
        ![unary (factorProduct h js*x) ++ primeOutput t,false :: a,[]] k := by
  induction js generalizing x with
  | nil => simp only [factorProduct,List.map_nil,List.prod_nil,one_mul];exact ⟨1,by simp,Runs.stop rfl⟩
  | cons j js ih =>
    let p := (assignment h j).val
    have e : factorProduct h (j :: js)*x = factorProduct h js*(p*x) := by
      simp only [factorProduct,List.map_cons,List.prod_cons,p];ring
    rw [e] at cap ⊢
    have pos (j : EdgeId t) : 0 < (assignment h j).val :=
      ((primeList_spec _).2 _ (assignment h j).property).1.pos
    have f : 0 < factorProduct h js := by
      apply List.prod_pos
      intro m hm
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      exact pos _
    have small : x ≤ M := by
      have z : 0 < p := pos j
      exact (Nat.le_mul_of_pos_left x z).trans ((Nat.le_mul_of_pos_left _ f).trans cap)
    have cost : stepCost (labelsNeeded t) x ≤ stepCost (labelsNeeded t) M := by
      unfold stepCost mulCost;dsimp only;gcongr
    obtain ⟨_,b,q⟩ := multiplyRank_run h j x (rankStream h js a)
    obtain ⟨_,d,u⟩ := ih _ cap
    have pop (w y : Word) : Runs popOne ![w,true :: y,[]] ![w,y,[]] 1 := by
      apply atomEq;funext i;fin_cases i <;> cases w <;> rfl
    rw [List.length_cons,Nat.succ_mul,rankStream,List.flatMap_cons,List.append_assoc]
    exact ⟨_,by omega,Runs.more rfl (Runs.seq (pop _ _) q) u⟩

def incident (h : 0 ∉ counts t) (v : Vertex t) :=
  (edgeOrder t).filter fun j => decide (v ∈ expanded h j)

theorem incident_size (h : 0 ∉ counts t) (v : Vertex t) : (incident h v).length ≤ 3 := by
  have e : (incident h v).toFinset = Finset.univ.filter (fun j => v ∈ expanded h j) := by
    ext j;simp [incident,edge_mem]
  rw [← List.toFinset_card_of_nodup (show (incident h v).Nodup from (edgeOrder_nd t).filter _),e]
  exact (expanded_facts h).2.2 v

theorem vertexProduct_run (h : 0 ∉ counts t) (v : Vertex t) (a : Word) :
    let s := labelsNeeded t
    ∃ k ≤ 3*(stepCost s ((primeLimit s)^3)+2)+1,
      Runs foldRanks ![unary 1 ++ primeOutput t,rankStream h (incident h v) a,[]]
        ![unary (factorProduct h (incident h v)) ++ primeOutput t,false :: a,[]] k := by
  let H := primeLimit (labelsNeeded t)
  have bound (js : List (EdgeId t)) : factorProduct h js ≤ H^js.length := by
    induction js with
    | nil => simp [factorProduct]
    | cons j js ih =>
      rw [List.length_cons,pow_succ',factorProduct,List.map_cons,List.prod_cons]
      exact Nat.mul_le_mul (((primeList_spec _).2 _ (assignment h j).property).2.2.2) ih
  have size := incident_size h v
  have cap := (bound (incident h v)).trans (Nat.pow_le_pow_right
    (by unfold H primeLimit;positivity) size)
  obtain ⟨k,b,r⟩ := foldRanks_run h (incident h v) 1 (H^3) a (by simpa using cap)
  rw [mul_one] at r
  exact ⟨k,b.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ size) _),r⟩
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def reloadCount := Code.loop (fun h => h 2 == some true)
  (.atom fun h => ![true :: keep h 0,keep h 1,[]])

theorem reloadCount_run (n : ℕ) (r a b : Word) :
    Runs reloadCount ![r,a,unary n ++ b] ![List.replicate n true ++ r,a,false :: b] (2*n+1) := by
  induction n generalizing r with
  | zero => exact Runs.stop rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    have e : Runs (.atom fun h => ![true :: keep h 0,keep h 1,[]])
        ![r,a,unary (n+1) ++ b] ![true :: r,a,unary n ++ b] 1 := by
      apply atomEq
      funext i
      fin_cases i <;> cases a <;> cases r <;> simp [applyTop,keep,heads,unary,List.replicate_succ]
    rw [List.replicate_succ',List.append_assoc]
    exact Runs.more (by simp [heads,unary,List.replicate_succ]) e (ih _)

def emitRank := Code.loop (fun h => h 2 == some true)
  (.seq (.atom fun h => ![keep h 0,false :: keep h 1,[false]])
    (.seq (transfer true) (.seq reloadCount (push [] [true] []))))

theorem emitRank_run (n : ℕ) (r a b : Word) (x : Bool) :
    ∃ k ≤ 4*n+6, Runs emitRank ![unary n ++ r,a,x :: b]
      ![unary n ++ r,if x then true :: (unary n ++ a) else a,false :: b] k := by
  cases x with
  | false => exact ⟨1,by omega,Runs.stop rfl⟩
  | true =>
    have e : Runs (.atom fun h => ![keep h 0,false :: keep h 1,[false]])
        ![unary n ++ r,a,true :: b] ![unary n ++ r,false :: a,false :: b] 1 := by
      apply atomEq
      funext i
      generalize unary n ++ r = w
      fin_cases i <;> cases a <;> cases w <;> rfl
    have q := transfer_run true n r (false :: a) (false :: b)
    have u (w : Word) : List.replicate n true ++ false :: w = unary n ++ w := by simp [unary]
    simp only [ite_true,u] at q
    have z := reloadCount_run n (false :: r) (unary n ++ a) b
    rw [u] at z
    have p := push_run [] [true] [] (unary n ++ r) (unary n ++ a) (false :: b)
    exact ⟨_,by omega,Runs.more rfl (Runs.seq e (Runs.seq q (Runs.seq z p))) (Runs.stop rfl)⟩

def scanRanks := Code.loop (fun h => h 0 == some true)
  (.seq dropHead (.seq emitRank (.atom fun h => ![keep h 0,keep h 1,[]])))

theorem scanRanks_run (h : 0 ∉ counts t) (v : Vertex t) (r : Word)
    (n : ℕ) (hn : n ≤ (edgeOrder t).length) (a : Word) :
    let js := (edgeOrder t).take n
    let f := fun j => decide (v ∈ expanded h j)
    ∃ k ≤ n*(4*n+9)+1, Runs scanRanks ![unary n ++ r,a,(js.map f).reverse]
      ![false :: r,(js.filter f).flatMap (fun j => true :: unary ((edgeRank h).symm j).val) ++ a,[]] k := by
  induction n generalizing a with
  | zero => exact ⟨1,by omega,Runs.stop rfl⟩
  | succ n ih =>
    let f := fun j => decide (v ∈ expanded h j)
    have lt : n < (edgeOrder t).length := hn
    let j := (edgeOrder t)[n]
    let b := (((edgeOrder t).take n).map f).reverse
    let w := if f j then true :: (unary n ++ a) else a
    have d : Runs dropHead ![unary (n+1) ++ r,a,f j :: b] ![unary n ++ r,a,f j :: b] 1 := by
      apply atomEq
      funext i
      fin_cases i <;> cases a <;> simp [applyTop,keep,heads,unary,List.replicate_succ]
    obtain ⟨k,hk,q⟩ := emitRank_run n r a b (f j)
    have p : Runs (.atom fun h => ![keep h 0,keep h 1,[]])
        ![unary n ++ r,w,false :: b] ![unary n ++ r,w,b] 1 := by
      apply atomEq
      funext i
      generalize unary n ++ r = l
      fin_cases i <;> cases l <;> cases w <;> rfl
    obtain ⟨m,hm,u⟩ := ih lt.le w
    have rank : ((edgeRank h).symm j).val = n := by
      let i : Fin (labelsNeeded t) := ⟨n,by rw [← edge_length h];exact lt⟩
      exact congrArg Fin.val ((edgeRank h).symm_apply_apply i)
    dsimp only
    rw [List.take_succ_eq_append_getElem lt,List.map_append,List.reverse_append,
      List.filter_append,List.flatMap_append,List.append_assoc]
    have ew : ([j].filter f).flatMap (fun y => true :: unary ((edgeRank h).symm y).val) ++ a = w := by
      cases e : f j <;> simp [List.filter,e,w,rank]
    rw [ew]
    exact ⟨_,by nlinarith, Runs.more (by simp [heads,unary,List.replicate_succ])
      (Runs.seq d (Runs.seq q p)) u⟩

def maskProduct := Code.seq scanRanks (.seq dropHead (.seq (push (unary 1) [] []) foldRanks))

theorem maskProduct_run (h : 0 ∉ counts t) (v : Vertex t) (a : Word) :
    let s := labelsNeeded t
    ∃ k ≤ s*(4*s+9)+3+(3*(stepCost s ((primeLimit s)^3)+2)+1),
      Runs maskProduct ![unary s ++ primeOutput t,false :: a,
        ((edgeOrder t).map fun j => decide (v ∈ expanded h j)).reverse]
        ![unary (factorProduct h (incident h v)) ++ primeOutput t,false :: a,[]] k := by
  obtain ⟨k,hk,q⟩ := scanRanks_run h v (primeOutput t) (edgeOrder t).length le_rfl (false :: a)
  rw [List.take_length,edge_length h] at q
  rw [edge_length h] at hk
  obtain ⟨m,hm,u⟩ := vertexProduct_run h v a
  dsimp only
  exact ⟨_,by omega,Runs.seq q (Runs.seq (drop_run false _ _)
    (Runs.seq (push_run (unary 1) [] [] _ _ []) u))⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def markHit : ℕ → Word → Word
  | _, [] => []
  | i, false :: bs => false :: markHit i bs
  | 0, true :: bs => true :: List.replicate bs.length false
  | i+1, true :: bs => false :: markHit i bs

theorem markHit_spec {α : Type} [DecidableEq α] (f : α → Bool) (xs : List α)
    (nd : xs.Nodup) (i : ℕ) (hi : i < (xs.filter f).length) :
    markHit i (xs.map f) = xs.map (fun x => decide ((xs.filter f)[i] = x)) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hx,nd⟩ := List.nodup_cons.mp nd
    cases e : f x with
    | false =>
      simp [List.filter,e] at hi
      have ne : (xs.filter f)[i] ≠ x := by
        intro eq
        exact hx (eq ▸ List.mem_of_mem_filter (List.getElem_mem hi))
      simp [List.filter,e,markHit,ih nd i hi,ne]
    | true =>
      cases i with
      | zero =>
        simp [List.filter,e,markHit]
        clear * - hx
        induction xs with
        | nil => rfl
        | cons y ys hy =>
          simp only [List.mem_cons,not_or] at hx
          simp [List.replicate_succ,hx.1,hy hx.2]
      | succ i =>
        simp [List.filter,e] at hi
        have ne : (xs.filter f)[i] ≠ x := by
          intro eq
          exact hx (eq ▸ List.mem_of_mem_filter (List.getElem_mem hi))
        simp [List.filter,e,markHit,ih nd i hi,ne]

def baseMask (t : Triples) (v : Vertex t) : Word :=
  match v with
  | .inl c => markHit c.2.val (((canonical t).filter answer).map
      fun q => decide (c.1 = q.i ∨ c.1 = q.j ∨ c.1 = q.k))
  | .inr _ => List.replicate ((canonical t).filter answer).length false

theorem baseMask_spec (h : 0 ∉ counts t) (v : Vertex t) :
    baseMask t v = (originals t).map fun j => decide (v ∈ expanded h (.inl j)) := by
  cases v with
  | inl c =>
    let f := fun j : ↥t.candidates => decide (c.1 ∈ j.val)
    have bits : (originals t).map f = ((canonical t).filter answer).map
        (fun q => decide (c.1 = q.i ∨ c.1 = q.j ∨ c.1 = q.k)) := by
      have z : (originals t).map Subtype.val = accepted t := by simp [originals]
      change (originals t).map ((fun s : Finset (Fin (3*t.m)) => decide (c.1 ∈ s)) ∘ Subtype.val) = _
      rw [← List.map_map,z]
      simp [accepted,Function.comp_def,members]
    have hi : c.2.val < (occurrences c.1).length := by
      rw [occurrence_length]
      have z : degreeOf (t:=t) c.1 ≠ 0 := fun e => h ((missing_iff t).mpr ⟨c.1,e⟩)
      have u := c.2.isLt
      unfold links at u
      omega
    have hf : c.2.val < ((originals t).filter f).length := by
      simpa [occurrences,f] using hi
    have eq : Expansion.original (links t) (fun j : ↥t.candidates => j.val)
        (cloneOrder h) c = ((originals t).filter f)[c.2.val] := by
      change ((occurrences c.1)[c.2.val]'hi).val = _
      unfold occurrences
      exact congrArg Subtype.val (List.getElem_attachWith hi)
    simp only [baseMask]
    rw [← bits,markHit_spec f _ (originals_nd t) _ hf]
    simp [expanded,eq]
  | inr p =>
    simp [baseMask,expanded,Expansion.triple,originals,accepted]

def maskBits (t : Triples) (v : Vertex t) :=
  baseMask t v ++ (bridges t).flatMap fun b =>
    match v with
    | .inl c => [decide (c = Expansion.endpoint (links t) false b),
                 decide (c = Expansion.endpoint (links t) true b)]
    | .inr p => [decide (p.1 = b),decide (p.1 = b)]

theorem maskBits_spec (h : 0 ∉ counts t) (v : Vertex t) :
    maskBits t v = (edgeOrder t).map fun j => decide (v ∈ expanded h j) := by
  rw [maskBits,baseMask_spec h,edgeOrder,List.map_append,List.map_map,List.map_flatMap]
  rcases v with c | ⟨b,s⟩ <;> simp [Function.comp_def,expanded]

def hitCode := Code.loop (fun h => h 1 == some true)
  (.seq popOne (.atom fun h => ![if h 1 == some true then [] else keep h 0,[],
    (h 1 == some true && h 0 == some false) :: keep h 2]))

def bitTape (bs a : Word) := bs.flatMap (fun x => [true,x]) ++ false :: a

theorem hitStep (x : Bool) (r a b : Word) :
    Runs (.seq popOne (.atom fun h => ![if h 1 == some true then [] else keep h 0,[],
      (h 1 == some true && h 0 == some false) :: keep h 2]))
      ![r,true :: x :: a,b]
      ![if x then r.tail else r,a,(x && r.head? == some false) :: b] (1+1) := by
  have p : Runs popOne ![r,true :: x :: a,b] ![r,x :: a,b] 1 := by
    apply atomEq
    funext i
    fin_cases i <;> cases r <;> cases b <;> rfl
  apply Runs.seq p
  apply atomEq
  funext i
  fin_cases i <;> cases x <;> cases r <;> cases b <;> rfl

theorem hitDone (bs a b : Word) :
    Runs hitCode ![[],bitTape bs a,b] ![[],false :: a,List.replicate bs.length false ++ b]
      (3*bs.length+1) := by
  induction bs generalizing b with
  | nil => exact Runs.stop rfl
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ',List.append_assoc,
      show 3*(xs.length+1)+1 = 1+(1+1)+(3*xs.length+1) by omega]
    cases x <;> exact Runs.more rfl (hitStep _ [] (bitTape xs a) b) (ih _)

theorem hitCode_run (bs a b : Word) (i : ℕ) (hi : i < (bs.filter id).length) :
    Runs hitCode ![unary i,bitTape bs a,b] ![[],false :: a,(markHit i bs).reverse ++ b]
      (3*bs.length+1) := by
  induction bs generalizing i b with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1 = 1+(1+1)+(3*xs.length+1) by omega]
    cases x with
    | false =>
      simp at hi
      rw [markHit,List.reverse_cons,List.append_assoc]
      exact Runs.more rfl (hitStep false (unary i) (bitTape xs a) b) (ih _ i hi)
    | true =>
      cases i with
      | zero =>
        rw [markHit,List.reverse_cons,List.reverse_replicate,List.append_assoc]
        exact Runs.more rfl (hitStep true (unary 0) (bitTape xs a) b) (hitDone xs a _)
      | succ i =>
        simp at hi
        rw [markHit,List.reverse_cons,List.append_assoc]
        have q := hitStep true (unary (i+1)) (bitTape xs a) b
        rw [show unary (i+1) = true :: unary i by simp [unary,List.replicate_succ]] at q ⊢
        exact Runs.more rfl q (ih _ i hi)

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def peel := Code.atom fun h => ![keep h 0,keep h 1,[]]
def readFlag := Code.atom fun h => ![keep h 2 ++ keep h 0,keep h 1,[]]
def writeHit := Code.atom fun h => ![true :: keep h 0,
  if h 0 == some true then true :: (keep h 2 ++ keep h 1) else keep h 1,[]]
def unpack := Code.loop (fun h => h 2 == some true) (.seq peel (.seq readFlag writeHit))

theorem unpackStep (x y : Bool) (r a b : Word) :
    Runs (.seq peel (.seq readFlag writeHit)) ![r,a,recordBits x y b]
      ![true :: x :: r,if x then true :: y :: a else a,b] 3 := by
  have p : Runs peel ![r,a,recordBits x y b] ![r,a,x :: (x && y) :: b] 1 := by
    apply atomEq;funext i;fin_cases i <;> cases r <;> cases a <;> rfl
  have q : Runs readFlag ![r,a,x :: (x && y) :: b] ![x :: r,a,(x && y) :: b] 1 := by
    apply atomEq;funext i;fin_cases i <;> cases r <;> cases a <;> rfl
  refine Runs.seq p (Runs.seq q (atomEq ?_))
  funext i;fin_cases i <;> cases x <;> cases a <;> rfl

def records (v : Fin (3*t.m)) (qs : List (Query t)) :=
  (qs.filter answer).flatMap (fun q => [true,hit v q])
theorem unpack_run (v : Fin (3*t.m)) (qs : List (Query t)) (r a b : Word) :
    Runs unpack ![r,a,logBits v qs (false :: b)]
      ![qs.flatMap (fun q => [true,answer q]) ++ r,
        records v qs ++ a,
        false :: b] (4*qs.length+1) := by
  induction qs using List.reverseRecOn generalizing a r with
  | nil => exact Runs.stop rfl
  | append_singleton qs q ih =>
    have e : logBits v (qs ++ [q]) (false :: b) =
        recordBits (answer q) (hit v q) (logBits v qs (false :: b)) := by simp [logBits]
    rw [e,List.length_append,List.length_singleton,
      show 4*(qs.length+1)+1 = 1+3+(4*qs.length+1) by omega]
    refine Runs.more rfl (unpackStep _ _ _ _ _) ?_
    unfold records at *
    rw [List.flatMap_append,List.append_assoc,List.filter_append,List.flatMap_append,List.append_assoc]
    have h : (([q].filter answer).flatMap fun u => [true,hit v u]) ++ a =
        if answer q then true :: hit v q :: a else a := by
      cases e' : answer q <;> simp [e']
    rw [h]
    exact ih _ _

def collectHits := Code.seq (push [] (unary 2) []) (.seq skip
  (.seq (.atom fun h => ![keep h 0,[],false :: keep h 2])
    (.seq forward (.seq (push [] [false] []) (.seq unpack
      (.seq (.atom fun h => ![keep h 0,keep h 1,[]]) restore))))))

theorem collectHits_run (v : Fin (3*t.m)) (r a : Word) :
    let w := unary v.val ++ deck t r
    ∃ c ≤ 8*(3*t.m)+7*(3*t.m)^3+18,
      Runs collectHits ![w,(canonical t).map (hit v) ++ a,[]] ![w,records v (canonical t) ++ (false :: a),[]] c := by
  let p := [v.val,3*t.m].flatMap unary
  let qs := canonical t
  let z := qs.map (hit v) ++ a
  have h : p.length = v.val + 3*t.m + 2 := by simp [p,unary];omega
  have w : unary v.val ++ deck t r = p ++ flagged qs r := by
    simp [deck,p,qs,List.append_assoc]
  have first : Runs (.atom fun h => ![keep h 0,[],false :: keep h 2])
      ![flagged qs r,false :: z,p.reverse ++ []] ![flagged qs r,z,false :: p.reverse] 1 := by
    apply atomEq
    rw [List.append_nil]
    funext i;fin_cases i <;> cases flagged qs r <;> cases p.reverse <;> rfl
  have last (u y b : Word) : Runs (.atom fun h => ![keep h 0,keep h 1,[]])
      ![u,y,false :: b] ![u,y,b] 1 := by
    apply atomEq;funext i;fin_cases i <;> cases u <;> cases y <;> rfl
  have endRun := restore_run p.reverse (flagged qs r) (records v (canonical t) ++ (false :: a))
  rw [List.reverse_reverse,List.length_reverse] at endRun
  have f := unpack_run v qs (false :: r) (false :: a) p.reverse
  have count : qs.length ≤ (3*t.m)^3 := canonical_count t
  dsimp only
  rw [w]
  refine ⟨_,?_,Runs.seq (push_run [] (unary 2) [] _ _ _) (Runs.seq
    (skip_run [v.val,3*t.m] (flagged qs r) z []) (Runs.seq first
    (Runs.seq (forward_run v qs r a (false :: p.reverse)) (Runs.seq (push_run [] [false] [] _ _ _)
    (Runs.seq f (Runs.seq (last _ _ _) endRun))))))⟩
  change 1+(2*p.length+2+1+(1+(3*qs.length+1+(1+(4*qs.length+1+(1+(2*p.length+1))))))) ≤ _
  omega

def compareBody := Code.seq copySecond (.seq generateMask collectHits)
def compareCost (N : ℕ) := 10*N+12+(maskCost N+(8*N+7*N^3+18))

theorem compareBody_run (v : Fin (3*t.m)) (r a : Word) :
    ∃ c ≤ compareCost (3*t.m), Runs compareBody ![unary v.val ++ deck t r,a,[]]
      ![unary v.val ++ deck t r,bitTape (((canonical t).filter answer).map (hit v)) a,[]] c := by
  obtain ⟨_,h,p⟩ := copySecond_run v.val (3*t.m) (flagged (canonical t) r) a
  obtain ⟨_,b,q⟩ := mask_run _ _ v.isLt (deck t r) a
  rw [aligned v] at q
  obtain ⟨_,z,s⟩ := collectHits_run v r a
  simp only [bitTape,List.flatMap_map]
  exact ⟨_,by unfold compareCost;omega,Runs.seq p (Runs.seq q s)⟩

def comparisons (t : Triples) (v : Fin (3*t.m)) :=
  ((canonical t).filter answer).map (hit v)

theorem comparisons_count (v : Fin (3*t.m)) :
    ((comparisons t v).filter id).length = degreeOf v := by
  unfold comparisons
  rw [List.filter_map,List.length_map,List.filter_filter]
  simpa [selected,degreeOf,Function.comp_def,Bool.and_comm] using incidences v

theorem cloneSelect_run (h : 0 ∉ counts t) (v : Fin (3*t.m)) (i : Fin (links t v+1))
    (a b : Word) :
    Runs hitCode ![unary i.val,bitTape (comparisons t v) a,b]
      ![[],false :: a,(baseMask t (.inl ⟨v,i⟩)).reverse ++ b]
      (3*((canonical t).filter answer).length+1) := by
  have z : degreeOf (t:=t) v ≠ 0 := fun e => h ((missing_iff t).mpr ⟨v,e⟩)
  have u := i.isLt
  unfold links at u
  have hi : i.val < ((comparisons t v).filter id).length := by
    rw [comparisons_count];omega
  have eq : hit v = (fun q : Query t => decide (v = q.i ∨ v = q.j ∨ v = q.k)) := by
    funext q;simp [hit,members]
  simpa [baseMask,comparisons,eq] using hitCode_run _ a b i.val hi

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def stashTape := Code.loop (fun h => h 1 == some true)
  (.seq popOne (.atom fun h => ![true :: keep h 1 ++ keep h 0,[],keep h 2]))
def unStash := Code.loop (fun h => h 0 == some true)
  (.seq dropHead (.atom fun h => ![[],true :: keep h 0 ++ keep h 1,keep h 2]))

theorem stashTape_run (bs r a : Word) :
    Runs stashTape ![false :: r,bitTape bs a,[]]
      ![bitTape bs.reverse r,false :: a,[]] (3*bs.length+1) := by
  suffices aux : ∀ (xs ys : Word), Runs stashTape ![bitTape ys r,bitTape xs a,[]]
      ![bitTape (xs.reverse ++ ys) r,false :: a,[]] (3*xs.length+1) by
    simpa [bitTape] using aux bs []
  intro xs
  induction xs with
  | nil => intro ys;exact Runs.stop rfl
  | cons x xs ih =>
    intro ys
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 3*(xs.length+1)+1 = 1+(1+1)+(3*xs.length+1) by omega]
    refine Runs.more rfl (Runs.seq (t:=![bitTape ys r,x :: bitTape xs a,[]]) ?_ ?_) (ih (x :: ys))
    · apply atomEq;funext i;fin_cases i <;> cases ys <;> rfl
    · apply atomEq;funext i;fin_cases i <;> cases ys <;> rfl

theorem unStash_run (bs r a b : Word) :
    Runs unStash ![bitTape bs.reverse r,false :: a,b]
      ![false :: r,bitTape bs a,b] (3*bs.length+1) := by
  suffices aux : ∀ (xs ys : Word), Runs unStash ![bitTape xs r,bitTape ys a,b]
      ![false :: r,bitTape (xs.reverse ++ ys) a,b] (3*xs.length+1) by
    simpa [bitTape] using aux bs.reverse []
  intro xs
  induction xs with
  | nil => intro ys;exact Runs.stop rfl
  | cons x xs ih =>
    intro ys
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 3*(xs.length+1)+1 = 1+(1+1)+(3*xs.length+1) by omega]
    refine Runs.more rfl (Runs.seq (t:=![x :: bitTape xs r,bitTape ys a,b]) ?_ ?_) (ih (x :: ys))
    · apply atomEq;funext i;fin_cases i <;> cases ys <;> cases b <;> rfl
    · apply atomEq;funext i;fin_cases i <;> cases ys <;> cases b <;> rfl

def routeIndex := Code.seq (push [false] [] []) (.seq stashTape
  (.seq (.atom fun h => ![keep h 0,[],[false]]) (.seq (marks true) (.seq unStash dropHead))))

theorem routeIndex_run (bs r a : Word) (i : ℕ) :
    Runs routeIndex ![r,bitTape bs (unary i ++ a),[]]
      ![r,bitTape bs a,unary i] (1+(3*bs.length+1+(1+(2*i+1+(3*bs.length+1+1))))) := by
  let w := bitTape bs.reverse r
  have p : Runs (.atom fun h => ![keep h 0,[],[false]])
      ![w,false :: (unary i ++ a),[]] ![w,unary i ++ a,[false]] 1 := by
    apply atomEq;funext j;fin_cases j <;> cases w <;> rfl
  have q : Runs dropHead ![false :: r,bitTape bs a,unary i] ![r,bitTape bs a,unary i] 1 := by
    apply atomEq;funext j
    generalize bitTape bs a = y
    generalize unary i = z
    fin_cases j <;> cases y <;> cases z <;> rfl
  exact Runs.seq (push_run [false] [] [] r _ []) (Runs.seq (stashTape_run bs r _)
    (Runs.seq p (Runs.seq (marks_run true i w a [false]) (Runs.seq (unStash_run bs r a _) q))))

def rev3 {α : Type} (s : Fin 3 → α) : Fin 3 → α := ![s 2,s 1,s 0]
def reflectCode : Code → Code
  | .atom f => .atom fun h => rev3 (f (rev3 h))
  | .seq p q => .seq (reflectCode p) (reflectCode q)
  | .loop g p => .loop (fun h => g (rev3 h)) (reflectCode p)

theorem reflect_run {c s u k} (p : Runs c s u k) :
    Runs (reflectCode c) (rev3 s) (rev3 u) k := by
  have e (w : Stacks) : rev3 (heads (rev3 w)) = heads w := by
    funext i;fin_cases i <;> rfl
  induction p with
  | atom f s =>
    apply atomEq
    unfold applyTop
    simp only [e]
    funext i;fin_cases i <;> rfl
  | seq _ _ ih jh => exact Runs.seq ih jh
  | stop h => apply Runs.stop;simpa only [e] using h
  | more h _ _ ih jh => exact Runs.more (by rw [e];exact h) ih jh

def clonePrefix := Code.seq compareBody (.seq routeIndex (reflectCode hitCode))

theorem clonePrefix_run (h : 0 ∉ counts t) (v : Fin (3*t.m)) (i : Fin (links t v+1))
    (r a : Word) :
    let w := unary v.val ++ deck t r
    ∃ k ≤ compareCost (3*t.m) + 11*(3*t.m)^3 + 8,
      Runs clonePrefix ![w,unary i.val ++ a,[]]
        ![(baseMask t (.inl ⟨v,i⟩)).reverse ++ w,false :: a,[]] k := by
  let w := unary v.val ++ deck t r
  obtain ⟨k,hk,p⟩ := compareBody_run v r (unary i.val ++ a)
  have q := routeIndex_run (comparisons t v) w a i.val
  have z := reflect_run (cloneSelect_run h v i a w)
  have len : (comparisons t v).length = ((canonical t).filter answer).length := List.length_map _
  have cap := (List.length_filter_le answer (canonical t)).trans (canonical_count t)
  have bound := List.length_filter_le id (comparisons t v)
  rw [comparisons_count] at bound
  have u := i.isLt
  unfold links at u
  dsimp only
  exact ⟨_,by omega,Runs.seq p (Runs.seq q z)⟩

def privatePrefix := Code.seq compareBody (reflectCode hitCode)

theorem privatePrefix_run (b : Bridge t) (s : Bool) (r a : Word) :
    let w := unary b.1.val ++ deck t r
    ∃ k ≤ compareCost (3*t.m) + 3*(3*t.m)^3 + 1,
      Runs privatePrefix ![w,a,[]]
        ![(baseMask t (.inr (b,s))).reverse ++ w,false :: a,[]] k := by
  let w := unary b.1.val ++ deck t r
  obtain ⟨k,hk,p⟩ := compareBody_run b.1 r a
  have q := reflect_run (hitDone (comparisons t b.1) a w)
  have cap := (List.length_filter_le answer (canonical t)).trans (canonical_count t)
  have len : (comparisons t b.1).length = ((canonical t).filter answer).length := List.length_map _
  rw [len] at q
  simp only [baseMask,List.reverse_replicate]
  exact ⟨_,by omega,Runs.seq p q⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def pairsOf (same : Bool) (f : ℕ → Bool) (n : ℕ) : Word :=
  (List.range n).flatMap fun j => [f j,if same then f j else f (j+1)]

def slide (same : Bool) := Code.loop (fun h => h 0 == some true)
  (.atom fun h => ![[],[],keep h 1 ++ (if same then keep h 2 else keep h 1) ++ keep h 2])

def linkRow (same : Bool) := Code.seq (.atom fun h => ![[],[],keep h 1 ++ keep h 2])
  (.seq (slide same) peel)

theorem slide_run (same : Bool) (n : ℕ) (f : ℕ → Bool) (r a b : Word) :
    ∃ x, Runs (slide same) ![unary n ++ r,(List.range n).map (fun j => f (j+1)) ++ a,f 0 :: b]
      ![false :: r,a,x :: ((pairsOf same f n).reverse ++ b)] (2*n+1) := by
  induction n generalizing f b with
  | zero => exact ⟨_,Runs.stop rfl⟩
  | succ n ih =>
    let g := fun j => f (j+1)
    let z := (if same then f 0 else f 1) :: f 0 :: b
    obtain ⟨x,q⟩ := ih g z
    have u : pairsOf same f (n+1) = [f 0,if same then f 0 else f 1] ++ pairsOf same g n := by
      simp [pairsOf,List.range_succ_eq_map,g,List.flatMap_map]
    have p : Runs (.atom fun h => ![[],[],keep h 1 ++ (if same then keep h 2 else keep h 1) ++ keep h 2])
        ![unary (n+1) ++ r,(List.range (n+1)).map (fun j => f (j+1)) ++ a,f 0 :: b]
        ![unary n ++ r,(List.range n).map (fun j => g (j+1)) ++ a,g 0 :: z] 1 := by
      apply atomEq
      rw [List.range_succ_eq_map]
      funext i
      fin_cases i <;> cases same <;> simp [applyTop,keep,heads,g,z,unary,List.replicate_succ,Function.comp_def]
    rw [u,List.reverse_append,List.append_assoc,show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    exact ⟨x,Runs.more (by simp [heads,unary,List.replicate_succ]) p q⟩

theorem linkRow_run (same : Bool) (n : ℕ) (f : ℕ → Bool) (r a b : Word) :
    Runs (linkRow same) ![unary (n+1) ++ r,(List.range (n+1)).map f ++ a,b]
      ![false :: r,a,(pairsOf same f n).reverse ++ b] (1+(2*n+1+1)) := by
  obtain ⟨x,q⟩ := slide_run same n f r a b
  refine Runs.seq (atomEq ?_) (Runs.seq q (atomEq ?_))
  · rw [List.range_succ_eq_map]
    funext i
    fin_cases i <;> cases b <;> simp [applyTop,keep,heads,unary,List.replicate_succ,Function.comp_def]
  · funext i;fin_cases i <;> cases a <;> rfl

def siteBit (v : Vertex t) (u : Fin (3*t.m)) (j : ℕ) :=
  match v with
  | .inl c => decide (c.1 = u ∧ c.2.val = j)
  | .inr p => decide (p.1.1 = u ∧ p.1.2.val = j)

def bridgeBits (v : Vertex t) (u : Fin (3*t.m)) :=
  pairsOf v.isRight (siteBit v u) (links t u)

theorem site_eq {α : Type} {n : α → ℕ} (c : Σ z, Fin (n z)) (u : α) (i : Fin (n u)) :
    c = ⟨u,i⟩ ↔ c.1 = u ∧ c.2.val = i.val := by
  constructor
  · rintro rfl;exact ⟨rfl,rfl⟩
  · rcases c with ⟨w,k⟩
    rintro ⟨e,h⟩
    change w = u at e
    subst w
    rw [show k = i from Fin.ext h]

theorem bridgeBits_spec (v : Vertex t) :
    maskBits t v = baseMask t v ++ (List.finRange (3*t.m)).flatMap (bridgeBits v) := by
  have range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [maskBits,bridges,List.flatMap_assoc]
  congr 1
  apply List.flatMap_congr
  intro u _
  unfold bridgeBits pairsOf
  rw [range_eq,List.flatMap_map,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  cases v with
  | inl c => simp [Expansion.endpoint,siteBit,site_eq]
  | inr p => simp [siteBit,site_eq]

def linkScan (same : Bool) := Code.loop (fun h => h 0 == some true)
  (.seq (linkRow same) dropHead)
def sites (v : Vertex t) (u : Fin (3*t.m)) :=
  (List.range (degreeOf (t:=t) u)).map (siteBit v u)

theorem linkScan_run (h : 0 ∉ counts t) (v : Vertex t) (us : List (Fin (3*t.m))) (r a b : Word) :
    let d := us.flatMap (fun u => unary (degreeOf (t:=t) u))
    Runs (linkScan v.isRight) ![d ++ false :: r,us.flatMap (sites v) ++ a,b]
      ![false :: r,a,(us.flatMap (bridgeBits v)).reverse ++ b] (2*d.length+us.length+1) := by
  induction us generalizing b with
  | nil => exact Runs.stop rfl
  | cons u us ih =>
    have z : degreeOf (t:=t) u ≠ 0 := fun e => h ((missing_iff t).mpr ⟨u,e⟩)
    have e : degreeOf (t:=t) u = links t u + 1 := by unfold links;omega
    let w := us.flatMap (fun y => unary (degreeOf (t:=t) y)) ++ false :: r
    let y := us.flatMap (sites v) ++ a
    let out := (bridgeBits v u).reverse ++ b
    have p := linkRow_run v.isRight (links t u) (siteBit v u) w y b
    have q : Runs dropHead ![false :: w,y,out] ![w,y,out] 1 := by
      apply atomEq;funext i;fin_cases i <;> cases y <;> cases out <;> rfl
    dsimp only
    rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,List.reverse_append,
      List.length_append,List.length_cons,List.append_assoc,List.append_assoc,List.append_assoc]
    rw [show sites v u = (List.range (links t u+1)).map (siteBit v u) by unfold sites;rw [e],e]
    have len : (unary (links t u+1)).length = links t u+2 := by simp [unary]
    rw [len]
    convert Runs.more (g:=fun h => h 0 == some true)
      (by simp [heads,unary,List.replicate_succ]) (Runs.seq p q) (ih out) using 1
    all_goals first | rfl | omega

def siteTape (t : Triples) (v : Vertex t) := (List.finRange (3*t.m)).flatMap (sites v)

theorem completeMask_run (h : 0 ∉ counts t) (v : Vertex t) (r a b : Word) :
    Runs (linkScan v.isRight) ![degreeWord t ++ false :: r,siteTape t v ++ a,
      (baseMask t v).reverse ++ b]
      ![false :: r,a,((edgeOrder t).map fun j => decide (v ∈ expanded h j)).reverse ++ b]
      (2*(degreeWord t).length+3*t.m+1) := by
  rw [← maskBits_spec h,bridgeBits_spec,List.reverse_append,List.append_assoc]
  simpa only [List.length_finRange,degreeWord,siteTape] using
    linkScan_run h v (List.finRange (3*t.m)) r a ((baseMask t v).reverse ++ b)

def linkProduct (same : Bool) := Code.seq (linkScan same) (.seq dropHead maskProduct)

theorem linkProduct_run (h : 0 ∉ counts t) (v : Vertex t) (a : Word) :
    let s := labelsNeeded t
    ∃ k ≤ 2*(degreeWord t).length+3*t.m+2+
        (s*(4*s+9)+3+(3*(stepCost s ((primeLimit s)^3)+2)+1)),
      Runs (linkProduct v.isRight)
        ![degreeWord t ++ false :: (unary s ++ primeOutput t),siteTape t v ++ false :: a,
          (baseMask t v).reverse]
        ![unary (factorProduct h (incident h v)) ++ primeOutput t,false :: a,[]] k := by
  let w := unary (labelsNeeded t) ++ primeOutput t
  have p := completeMask_run h v w (false :: a) []
  simp only [List.append_nil] at p
  have q (b : Word) : Runs dropHead ![false :: w,false :: a,b] ![w,false :: a,b] 1 := by
    apply atomEq;funext i;fin_cases i <;> cases b <;> rfl
  obtain ⟨k,hk,u⟩ := maskProduct_run h v a
  dsimp only
  exact ⟨_,by omega,Runs.seq p (Runs.seq (q _) u)⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def rowOf : Vertex t → Fin (3*t.m)
  | .inl c => c.1
  | .inr p => p.1.1

def slotOf : Vertex t → ℕ
  | .inl c => c.2.val
  | .inr p => p.1.2.val

theorem siteBit_eq (v : Vertex t) (u : Fin (3*t.m)) (j : ℕ) :
    siteBit v u j = decide (rowOf v = u ∧ slotOf v = j) := by cases v <;> rfl

theorem slot_lt (h : 0 ∉ counts t) (v : Vertex t) :
    slotOf v < degreeOf (t:=t) (rowOf v) := by
  have pos (u : Fin (3*t.m)) : degreeOf (t:=t) u ≠ 0 := fun e => h ((missing_iff t).mpr ⟨u,e⟩)
  cases v with
  | inl c =>
    have e := pos c.1
    have u := c.2.isLt
    simp only [slotOf,rowOf]
    unfold links at u
    omega
  | inr p =>
    have u := p.1.2.isLt
    simp only [slotOf,rowOf]
    unfold links at u
    omega

def oneSite (l r : ℕ) := List.replicate l false ++ true :: List.replicate r false

theorem oneSite_range (i n : ℕ) (hi : i < n) :
    (List.range n).map (fun j => decide (i = j)) = oneSite i (n-i-1) := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [List.range_succ_eq_map,oneSite,Function.comp_def]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [List.range_succ_eq_map,List.map_cons,List.map_map]
      simp [Function.comp_def,ih n (by omega),oneSite,List.replicate_succ]

def rowSize (t : Triples) (us : List (Fin (3*t.m))) :=
  (us.map (fun u => degreeOf (t:=t) u)).sum

def beforeSite (t : Triples) (v : Vertex t) :=
  rowSize t ((List.finRange (3*t.m)).take (rowOf v).val) + slotOf v

def afterSite (t : Triples) (v : Vertex t) :=
  degreeOf (t:=t) (rowOf v) - slotOf v - 1 +
    rowSize t ((List.finRange (3*t.m)).drop ((rowOf v).val+1))

theorem blankSites (v : Vertex t) (us : List (Fin (3*t.m))) (h : rowOf v ∉ us) :
    us.flatMap (sites v) = List.replicate (rowSize t us) false := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.mem_cons,not_or] at h
    rw [List.flatMap_cons,ih h.2]
    have e : siteBit v u = fun _ => false := by funext j;simp [siteBit_eq,h.1]
    simp [sites,e,rowSize,List.replicate_add,-List.replicate_append_replicate]

theorem splitRows (u : Fin (3*t.m)) :
    let xs := List.finRange (3*t.m)
    xs = xs.take u.val ++ u :: xs.drop (u.val+1) := by
  let xs := List.finRange (3*t.m)
  have lt : u.val < xs.length := by simp [xs]
  have e := List.take_append_drop (u.val+1) xs
  rw [List.take_succ_eq_append_getElem lt,show xs[u.val] = u by simp [xs],List.append_assoc] at e
  exact e.symm

theorem siteTape_eq (h : 0 ∉ counts t) (v : Vertex t) :
    siteTape t v = oneSite (beforeSite t v) (afterSite t v) := by
  let u := rowOf v
  let xs := List.finRange (3*t.m)
  have nd := List.nodup_finRange (3*t.m)
  rw [splitRows (t:=t) u,List.nodup_append,List.nodup_cons] at nd
  have l : rowOf v ∉ xs.take u.val := fun e => nd.2.2 _ e u (by simp) rfl
  have r : rowOf v ∉ xs.drop (u.val+1) := nd.2.1.1
  have mid : sites v u = oneSite (slotOf v) (degreeOf (t:=t) u-slotOf v-1) := by
    have e : siteBit v u = fun j => decide (slotOf v = j) := by funext j;simp [siteBit_eq,u]
    rw [sites,e];exact oneSite_range _ _ (slot_lt h v)
  unfold siteTape
  rw [splitRows (t:=t) u,List.flatMap_append,List.flatMap_cons,blankSites _ _ l,
    blankSites _ _ r,mid]
  simp [oneSite,beforeSite,afterSite,List.replicate_add,-List.replicate_append_replicate,List.append_assoc,u,xs]

def zeroRun := Code.loop (fun h => h 0 == some true)
  (.atom fun h => ![[],false :: keep h 1,keep h 2])

theorem zeroRun_run (n : ℕ) (r a b : Word) :
    Runs zeroRun ![unary n ++ r,a,b] ![false :: r,List.replicate n false ++ a,b] (2*n+1) := by
  induction n generalizing a with
  | zero => exact Runs.stop rfl
  | succ n ih =>
    rw [List.replicate_succ',List.append_assoc,show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    refine Runs.more (by simp [heads,unary,List.replicate_succ]) (atomEq ?_) (ih (false :: a))
    funext i;fin_cases i <;> cases a <;> cases b <;> simp [applyTop,heads,keep,unary,List.replicate_succ]

def makeSite := Code.seq zeroRun (.seq (.atom fun h => ![[],true :: keep h 1,keep h 2])
  (.seq zeroRun dropHead))

theorem makeSite_run (l k : ℕ) (r a b : Word) :
    Runs makeSite ![unary k ++ (unary l ++ r),a,b]
      ![r,oneSite l k ++ a,b] (2*(l+k)+4) := by
  let y := List.replicate k false ++ a
  have p : Runs (.atom fun h => ![[],true :: keep h 1,keep h 2])
      ![false :: (unary l ++ r),y,b] ![unary l ++ r,true :: y,b] 1 := by
    apply atomEq;funext i;fin_cases i <;> cases y <;> cases b <;> rfl
  have q (w : Word) : Runs dropHead ![false :: r,w,b] ![r,w,b] 1 := by
    apply atomEq;funext i;fin_cases i <;> cases w <;> cases b <;> rfl
  rw [show 2*(l+k)+4 = 2*k+1+(1+(2*l+1+1)) by omega,oneSite,List.append_assoc]
  exact Runs.seq (zeroRun_run k _ a b) (Runs.seq p (Runs.seq (zeroRun_run l r _ b) (q _)))

theorem siteLength (h : 0 ∉ counts t) (v : Vertex t) :
    beforeSite t v + afterSite t v + 1 = (counts t).sum := by
  have e : (siteTape t v).length = (counts t).sum := by
    simp [siteTape,counts,List.length_flatMap,sites]
  rw [siteTape_eq h,oneSite,List.length_append,List.length_cons,List.length_replicate,
    List.length_replicate] at e
  omega

def siteProduct (same : Bool) := Code.seq makeSite (linkProduct same)
def siteInput (t : Triples) (v : Vertex t) :=
  unary (afterSite t v) ++ (unary (beforeSite t v) ++
    (degreeWord t ++ false :: (unary (labelsNeeded t) ++ primeOutput t)))

theorem siteProduct_run (h : 0 ∉ counts t) (v : Vertex t) (a : Word) :
    let s := labelsNeeded t
    ∃ k ≤ 2*(counts t).sum+2+(2*(degreeWord t).length+3*t.m+2+
        (s*(4*s+9)+3+(3*(stepCost s ((primeLimit s)^3)+2)+1))),
      Runs (siteProduct v.isRight)
        ![siteInput t v,false :: a,(baseMask t v).reverse]
        ![unary (factorProduct h (incident h v)) ++ primeOutput t,false :: a,[]] k := by
  obtain ⟨k,hk,q⟩ := linkProduct_run h v a
  rw [siteTape_eq h] at q
  have len := siteLength h v
  dsimp only
  exact ⟨_,by omega,Runs.seq (makeSite_run (beforeSite t v) (afterSite t v) _ _ _) q⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def sumRows (front : Bool) := Code.loop (fun h => (if front then h 1 else h 0) == some true)
  (.seq (transfer false) (.atom fun h => ![[],if front then [] else keep h 1,keep h 2]))

theorem sumRows_run (front : Bool) (xs : List ℕ) (r a b : Word)
    (pos : 0 ∉ xs) (stop : front = false → r.head? = some false) :
    Runs (sumRows front)
      ![xs.flatMap unary ++ r,if front then unary xs.length ++ a else a,b]
      ![r,if front then false :: a else a,List.replicate xs.sum true ++ b]
      (2*xs.sum+3*xs.length+1) := by
  induction xs generalizing b with
  | nil =>
    cases front
    · apply Runs.stop;simp [heads,stop rfl]
    · exact Runs.stop rfl
  | cons n xs ih =>
    have hn : 0 < n := Nat.pos_of_ne_zero (by intro e;apply pos;simp [e])
    let y := xs.flatMap unary ++ r
    let w := if front then unary xs.length ++ a else a
    let z := List.replicate n true ++ b
    have e : (if front then unary (xs.length+1) ++ a else a) =
        (if front then true :: w else w) := by cases front <;> simp [w,unary,List.replicate_succ]
    have p : Runs (.atom fun h => ![[],if front then [] else keep h 1,keep h 2])
        ![false :: y,if front then true :: w else w,z] ![y,w,z] 1 := by
      apply atomEq;funext i;fin_cases i <;> cases front <;> cases w <;> cases z <;> rfl
    rw [List.flatMap_cons,List.append_assoc,List.length_cons,e,List.sum_cons,
      Nat.add_comm n xs.sum,List.replicate_add,List.append_assoc,
      show 2*(xs.sum+n)+3*(xs.length+1)+1 = 1+(2*n+1+1)+(2*xs.sum+3*xs.length+1) by omega]
    refine Runs.more ?_ (Runs.seq (transfer_run false n y _ b) p)
      (ih z (fun h => pos (List.mem_cons_of_mem _ h)))
    cases front
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp [heads,unary,List.replicate_succ]
    · rfl

def splitSlot := Code.loop (fun h => h 1 == some true)
  (.atom fun h => ![[],[],true :: keep h 2])

theorem splitSlot_run (i j : ℕ) (r a b : Word) :
    Runs splitSlot ![unary (i+j+1) ++ r,unary i ++ a,b]
      ![true :: (unary j ++ r),false :: a,List.replicate i true ++ b] (2*i+1) := by
  induction i generalizing b with
  | zero =>
    rw [Nat.zero_add,show unary (j+1) ++ r = true :: (unary j ++ r) by simp [unary,List.replicate_succ]]
    exact Runs.stop rfl
  | succ i ih =>
    rw [List.replicate_succ',List.append_assoc,show 2*(i+1)+1 = 1+1+(2*i+1) by omega]
    refine Runs.more (by simp [heads,unary,List.replicate_succ]) (atomEq ?_) (ih (true :: b))
    rw [show i+1+j+1 = i+j+1+1 by omega]
    funext k;fin_cases k <;> cases b <;> simp [applyTop,heads,keep,unary,List.replicate_succ]

def offsets := Code.seq (push [] [] [false]) (.seq (sumRows true) (.seq popOne
  (.seq splitSlot (.seq (.atom fun h => ![[],[],false :: keep h 2])
  (.seq (transfer false) (.seq dropHead (sumRows false)))))))

theorem offsets_run (xs ys : List ℕ) (i j : ℕ) (r a b : Word)
    (hx : 0 ∉ xs) (hy : 0 ∉ ys) :
    Runs offsets ![(xs ++ (i+j+1) :: ys).flatMap unary ++ false :: r,
      unary xs.length ++ (unary i ++ a),b]
      ![false :: r,a,unary (j+ys.sum) ++ (unary (xs.sum+i) ++ b)]
      (2*(xs.sum+i+j+ys.sum)+3*(xs.length+ys.length)+8) := by
  let y := ys.flatMap unary ++ false :: r
  let w := unary (i+j+1) ++ y
  let l := List.replicate xs.sum true ++ false :: b
  let z := List.replicate i true ++ l
  have p : Runs popOne ![w,false :: (unary i ++ a),l] ![w,unary i ++ a,l] 1 := by
    apply atomEq;funext k;fin_cases k <;> cases w <;> cases l <;> rfl
  have q : Runs (.atom fun h => ![[],[],false :: keep h 2])
      ![true :: (unary j ++ y),false :: a,z] ![unary j ++ y,a,false :: z] 1 := by
    apply atomEq;funext k;fin_cases k <;> cases z <;> rfl
  have d (c : Word) : Runs dropHead ![false :: y,a,c] ![y,a,c] 1 := by
    apply atomEq;funext k;fin_cases k <;> cases a <;> cases c <;> rfl
  have u := sumRows_run false ys (false :: r) a (List.replicate j true ++ false :: z) hy (by intro;rfl)
  have eq : List.replicate ys.sum true ++ (List.replicate j true ++ false :: z) =
      unary (j+ys.sum) ++ (unary (xs.sum+i) ++ b) := by
    rw [Nat.add_comm j,Nat.add_comm xs.sum]
    simp only [unary,List.replicate_add,List.append_assoc,List.singleton_append,z,l]
  rw [eq] at u
  rw [List.flatMap_append,List.flatMap_cons,List.append_assoc,List.append_assoc]
  convert Runs.seq (push_run [] [] [false] _ _ b)
    (Runs.seq (sumRows_run true xs w (unary i ++ a) _ hx (by simp)) (Runs.seq p
      (Runs.seq (splitSlot_run i j y a l) (Runs.seq q
        (Runs.seq (transfer_run false j y a _) (Runs.seq (d _) u)))))) using 1
  all_goals first | rfl | omega

theorem offsets_vertex (h : 0 ∉ counts t) (v : Vertex t) (r a b : Word) :
    Runs offsets ![degreeWord t ++ false :: r,unary (rowOf v).val ++ (unary (slotOf v) ++ a),b]
      ![false :: r,a,unary (afterSite t v) ++ (unary (beforeSite t v) ++ b)]
      (2*(counts t).sum+3*(3*t.m)+3) := by
  let us := List.finRange (3*t.m)
  let m := (rowOf v).val
  let xs := (us.take m).map (fun u => degreeOf (t:=t) u)
  let ys := (us.drop (m+1)).map (fun u => degreeOf (t:=t) u)
  let i := slotOf v
  let j := degreeOf (t:=t) (rowOf v) - i - 1
  have e : counts t = xs ++ (i+j+1) :: ys := by
    unfold counts
    rw [splitRows (t:=t) (rowOf v),List.map_append,List.map_cons]
    have lt := slot_lt h v
    have eq : degreeOf (t:=t) (rowOf v) = i+j+1 := by unfold j i;omega
    rw [eq]
  have l : xs.length = m := by simp [xs,us,m]
  have d : degreeWord t = (counts t).flatMap unary := by
    simp [counts,degreeWord,List.flatMap_map]
  have len : xs.length + (ys.length+1) = 3*t.m := by
    rw [← List.length_cons (a:=i+j+1),← List.length_append,← e]
    simp [counts]
  have pos : 0 ∉ xs ∧ 0 ∉ ys := by
    rw [e] at h
    simp at h
    exact h
  have p := offsets_run xs ys i j r a b pos.1 pos.2
  rw [d,e,List.sum_append,List.sum_cons,← show xs.length = (rowOf v).val from l]
  convert p using 1
  all_goals first | rfl | omega

def locateSite := Code.seq offsets (.seq dropHead (reflectCode makeSite))

theorem locateSite_run (h : 0 ∉ counts t) (v : Vertex t) (r a b : Word) :
    Runs locateSite ![degreeWord t ++ false :: r,unary (rowOf v).val ++ (unary (slotOf v) ++ a),b]
      ![r,siteTape t v ++ a,b] (4*(counts t).sum+3*(3*t.m)+6) := by
  have p := offsets_vertex h v r a b
  have q (c : Word) : Runs dropHead ![false :: r,a,c] ![r,a,c] 1 := by
    apply atomEq;funext k;fin_cases k <;> cases a <;> cases c <;> rfl
  have u := reflect_run (makeSite_run (beforeSite t v) (afterSite t v) b a r)
  have len := siteLength h v
  rw [siteTape_eq h]
  convert Runs.seq p (Runs.seq (q _) u) using 1
  all_goals first | rfl | omega

def degreeProduct (same : Bool) := Code.seq locateSite (linkProduct same)

theorem degreeProduct_run (h : 0 ∉ counts t) (v : Vertex t) (a : Word) :
    let s := labelsNeeded t
    let w := degreeWord t ++ false :: (unary s ++ primeOutput t)
    ∃ k ≤ 4*(counts t).sum+3*(3*t.m)+6+(2*(degreeWord t).length+3*t.m+2+
        (s*(4*s+9)+3+(3*(stepCost s ((primeLimit s)^3)+2)+1))),
      Runs (degreeProduct v.isRight)
        ![degreeWord t ++ false :: w,unary (rowOf v).val ++ (unary (slotOf v) ++ false :: a),
          (baseMask t v).reverse]
        ![unary (factorProduct h (incident h v)) ++ primeOutput t,false :: a,[]] k := by
  obtain ⟨k,hk,q⟩ := linkProduct_run h v a
  dsimp only
  exact ⟨_,by omega,Runs.seq (locateSite_run h v _ _ _) q⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def fanRows := Code.loop (fun h => h 0 == some true)
  (.seq (transfer true) (.atom fun h => ![[],false :: keep h 1,false :: keep h 2]))

def rowTime (xs : List ℕ) := 2*xs.sum+3*xs.length+1

theorem fanRows_run (xs : List ℕ) (pos : 0 ∉ xs) (r a b : Word) :
    let w := xs.reverse.flatMap unary
    Runs fanRows ![xs.flatMap unary ++ false :: r,false :: a,false :: b]
      ![false :: r,false :: (w ++ a),false :: (w ++ b)] (rowTime xs) := by
  induction xs generalizing a b with
  | nil => exact Runs.stop rfl
  | cons n xs ih =>
    have hn : n ≠ 0 := by intro e;apply pos;simp [e]
    let y := xs.flatMap unary ++ false :: r
    have p : Runs (.atom fun h => ![[],false :: keep h 1,false :: keep h 2])
        ![false :: y,unary n ++ a,unary n ++ b]
        ![y,false :: (unary n ++ a),false :: (unary n ++ b)] 1 := by
      apply atomEq;funext i
      generalize unary n ++ a = u
      generalize unary n ++ b = v
      fin_cases i <;> cases u <;> cases v <;> rfl
    have q := transfer_run true n y (false :: a) (false :: b)
    have eq (c : Word) : List.replicate n true ++ false :: c = unary n ++ c := by simp [unary]
    simp only [ite_true,eq] at q
    dsimp only
    rw [show rowTime (n :: xs) = 1+(2*n+1+1)+rowTime xs by simp [rowTime];omega]
    simp only [List.flatMap_cons,List.reverse_cons,List.flatMap_append,List.flatMap_nil,
      List.append_nil,List.append_assoc]
    refine Runs.more ?_ (Runs.seq q p) (ih (fun e => pos (List.mem_cons_of_mem _ e)) _ _)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [heads,unary,List.replicate_succ]

def replayRows (third : Bool) := Code.loop (fun h => (if third then h 2 else h 1) == some true)
  (.seq (if third then reloadCount else marks false)
    (.atom fun h => ![false :: keep h 0,if third then keep h 1 else [],if third then [] else keep h 2]))

theorem replayRows_run (third : Bool) (xs : List ℕ) (pos : 0 ∉ xs) (r a b : Word) :
    let w := xs.flatMap unary ++ false :: a
    Runs (replayRows third) ![false :: r,if third then b else w,if third then w else b]
      ![false :: (xs.reverse.flatMap unary ++ r),if third then b else false :: a,
        if third then false :: a else b] (rowTime xs) := by
  induction xs generalizing r with
  | nil => cases third <;> exact Runs.stop rfl
  | cons n xs ih =>
    have hn : n ≠ 0 := by intro e;apply pos;simp [e]
    let y := xs.flatMap unary ++ false :: a
    let z := unary n ++ r
    have p : Runs (.atom fun h => ![false :: keep h 0,if third then keep h 1 else [],
        if third then [] else keep h 2])
        ![z,if third then b else false :: y,if third then false :: y else b]
        ![false :: z,if third then b else y,if third then y else b] 1 := by
      apply atomEq;funext i;fin_cases i <;> cases third <;> cases b <;> cases z <;> rfl
    have q : Runs (if third then reloadCount else marks false)
        ![false :: r,if third then b else unary n ++ y,if third then unary n ++ y else b]
        ![z,if third then b else false :: y,if third then false :: y else b] (2*n+1) := by
      have eq : List.replicate n true ++ false :: r = z := by simp [z,unary]
      cases third
      · simpa only [Bool.false_eq_true,ite_false,eq] using marks_run false n (false :: r) y b
      · simpa only [ite_true,eq] using reloadCount_run n (false :: r) b y
    dsimp only
    rw [show rowTime (n :: xs) = 1+(2*n+1+1)+rowTime xs by simp [rowTime];omega]
    simp only [List.flatMap_cons,List.reverse_cons,List.flatMap_append,List.flatMap_nil,
      List.append_nil,List.append_assoc]
    refine Runs.more ?_ (Runs.seq q p) (ih (fun e => pos (List.mem_cons_of_mem _ e)) z)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    cases third <;> simp [heads,unary,List.replicate_succ]

def twinRows := Code.seq (push [] [false,false] [false,false]) (.seq fanRows
  (.seq (.atom fun h => ![false :: keep h 0,[],[]]) (.seq (replayRows false)
    (.seq (push [false] [] []) (.seq (replayRows true) (.atom fun _ => ![[],[],[]]))))))

theorem twinRows_run (xs : List ℕ) (pos : 0 ∉ xs) (r a b : Word) :
    let d := xs.flatMap unary
    Runs twinRows ![d ++ false :: r,a,b] ![d ++ false :: (d ++ false :: r),a,b]
      (3*rowTime xs+4) := by
  let d := xs.flatMap unary
  let ra := xs.reverse.flatMap unary ++ false :: a
  let rb := xs.reverse.flatMap unary ++ false :: b
  have p : Runs (.atom fun h => ![false :: keep h 0,[],[]])
      ![false :: r,false :: ra,false :: rb] ![false :: false :: r,ra,rb] 1 := by
    apply atomEq;funext i;fin_cases i <;> rfl
  have rev : 0 ∉ xs.reverse := by simpa
  have e : rowTime xs.reverse = rowTime xs := by simp [rowTime]
  have q := replayRows_run false xs.reverse rev (false :: r) a rb
  have u := replayRows_run true xs.reverse rev (false :: (d ++ false :: r)) b (false :: a)
  simp only [List.reverse_reverse,e,Bool.false_eq_true,ite_false,ite_true] at q u
  have last (w : Word) : Runs (.atom fun _ => ![[],[],[]])
      ![false :: w,false :: a,false :: b] ![w,a,b] 1 := by
    apply atomEq;funext i;fin_cases i <;> rfl
  dsimp only
  rw [show 3*rowTime xs+4 = 1+(rowTime xs+(1+(rowTime xs+(1+(rowTime xs+1))))) by omega]
  exact Runs.seq (push_run [] [false,false] [false,false] _ a b)
    (Runs.seq (fanRows_run xs pos r (false :: a) (false :: b)) (Runs.seq p
      (Runs.seq q (Runs.seq (push_run [false] [] [] _ _ _) (Runs.seq u (last _))))))

def singleProduct (same : Bool) := Code.seq twinRows (degreeProduct same)

theorem singleProduct_run (h : 0 ∉ counts t) (v : Vertex t) (a : Word) :
    let s := labelsNeeded t
    ∃ k ≤ 3*rowTime (counts t)+4+(4*(counts t).sum+3*(3*t.m)+6+
      (2*(degreeWord t).length+3*t.m+2+(s*(4*s+9)+3+(3*(stepCost s ((primeLimit s)^3)+2)+1)))),
      Runs (singleProduct v.isRight)
        ![degreeWord t ++ false :: (unary s ++ primeOutput t),
          unary (rowOf v).val ++ (unary (slotOf v) ++ false :: a),(baseMask t v).reverse]
        ![unary (factorProduct h (incident h v)) ++ primeOutput t,false :: a,[]] k := by
  obtain ⟨k,hk,q⟩ := degreeProduct_run h v a
  have p := twinRows_run (counts t) h (unary (labelsNeeded t) ++ primeOutput t)
    (unary (rowOf v).val ++ (unary (slotOf v) ++ false :: a)) (baseMask t v).reverse
  have e : (counts t).flatMap unary = degreeWord t := by simp [counts,degreeWord,List.flatMap_map]
  rw [e] at p
  dsimp only
  exact ⟨_,by omega,Runs.seq p q⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def frameAux (w : Word) := w.flatMap (fun x => [true,x])
def protect (a : Word) (s : Stacks) : Stacks :=
  ![s 0,frameAux (s 1) ++ false :: true :: a,s 2]
def dataOp (f : Heads → Stacks) := Code.atom fun h =>
  ![f h 0,false :: false :: frameAux (f h 1),f h 2]
def emptyOp (f : Heads → Stacks) := Code.atom fun h =>
  let y := f ![h 0,none,h 2]
  ![y 0,false :: (frameAux (y 1) ++ [false,true]),y 2]
def protectedOp (f : Heads → Stacks) :=
  Code.seq (.loop (fun h => h 1 == some true) (.seq popOne (dataOp f)))
    (.seq popOne (.seq (.loop (fun h => h 1 == some true) (emptyOp f)) popOne))

theorem popAny (x : Bool) (r a b : Word) :
    Runs popOne ![r,x :: a,b] ![r,a,b] 1 := by
  apply atomEq;funext i;fin_cases i <;> cases r <;> cases b <;> rfl

theorem protectedOp_run (f : Heads → Stacks) (a : Word) (s : Stacks) :
    ∃ k ≤ 7, Runs (protectedOp f) (protect a s) (protect a (applyTop f s)) k := by
  let r := s 0
  let b := s 2
  let y := f (heads s)
  have src : protect a s = ![r,frameAux (s 1) ++ false :: true :: a,b] := rfl
  rw [src]
  cases e : s 1 with
  | nil =>
    have op : Runs (emptyOp f) ![r,true :: a,b]
        ![y 0 ++ r.tail,false :: (frameAux (y 1) ++ false :: true :: a),y 2 ++ b.tail] 1 := by
      apply atomEq
      have eq : ![r.head?,none,b.head?] = heads s := by
        funext i;fin_cases i <;> simp [heads,r,b,e]
      funext i
      fin_cases i <;> simp [applyTop,heads,eq,y,List.append_assoc]
    have out : protect a (applyTop f s) =
        ![y 0 ++ r.tail,frameAux (y 1) ++ false :: true :: a,y 2 ++ b.tail] := by
      simp [protect,applyTop,e,y,r,b]
    rw [out]
    exact ⟨6,by decide,Runs.seq (Runs.stop rfl) (Runs.seq (popAny false r (true :: a) b)
      (Runs.seq (Runs.more rfl op (Runs.stop rfl)) (popAny false _ _ _)))⟩
  | cons x xs =>
    let w := frameAux xs ++ false :: true :: a
    have op : Runs (dataOp f) ![r,x :: w,b]
        ![y 0 ++ r.tail,false :: false :: (frameAux (y 1) ++ w),y 2 ++ b.tail] 1 := by
      apply atomEq
      have eq : heads ![r,x :: w,b] = heads s := by
        funext i;fin_cases i <;> simp [heads,r,b,e]
      unfold applyTop
      rw [eq]
      funext i;fin_cases i <;> rfl
    have out : protect a (applyTop f s) =
        ![y 0 ++ r.tail,frameAux (y 1) ++ w,y 2 ++ b.tail] := by
      simp [protect,applyTop,e,y,r,b,frameAux,w,List.flatMap_append,List.append_assoc]
    rw [out]
    exact ⟨7,by decide,Runs.seq (Runs.more rfl (Runs.seq (popAny true r (x :: w) b) op)
      (Runs.stop rfl)) (Runs.seq (popAny false _ (false :: (frameAux (y 1) ++ w)) _)
        (Runs.seq (Runs.stop rfl) (popAny false _ _ _)))⟩

def guardOp (g : Heads → Bool) (h : Heads) : Stacks :=
  ![g h :: keep h 0,keep h 1,keep h 2]

def flagTop (x : Bool) (s : Stacks) : Stacks := ![x :: s 0,s 1,s 2]

theorem guard_run (g : Heads → Bool) (a : Word) (s : Stacks) :
    ∃ k ≤ 7, Runs (protectedOp (guardOp g)) (protect a s)
      (flagTop (g (heads s)) (protect a s)) k := by
  have eq : applyTop (guardOp g) s = flagTop (g (heads s)) s := by
    have e (i : Fin 3) : keep (heads s) i ++ (s i).tail = s i :=
      congrFun (unchanged s) i
    funext i;fin_cases i <;> simp [applyTop,guardOp,flagTop,e]
  have p := protectedOp_run (guardOp g) a s
  rw [eq] at p
  exact p

theorem dropFlag (x : Bool) (s : Stacks) : Runs dropHead (flagTop x s) s 1 := by
  apply atomEq;funext i;fin_cases i
  · rfl
  · exact congrFun (unchanged s) 1
  · exact congrFun (unchanged s) 2

def guardLoop (g : Heads → Bool) (body : Code) :=
  Code.loop (fun h => h 0 == some true) (.seq dropHead (.seq body (protectedOp (guardOp g))))

def shield : Code → Code
  | .atom f => protectedOp f
  | .seq p q => .seq (shield p) (shield q)
  | .loop g p => .seq (protectedOp (guardOp g)) (.seq (guardLoop g (shield p)) dropHead)

theorem shield_run (c : Code) (a : Word) {s u : Stacks} {k : ℕ} (run : Runs c s u k) :
    ∃ m ≤ 9*k, Runs (shield c) (protect a s) (protect a u) m := by
  induction c generalizing s u k with
  | atom f =>
    cases run
    obtain ⟨m,b,p⟩ := protectedOp_run f a s
    exact ⟨m,by omega,p⟩
  | seq p q ih jh =>
    cases run with
    | seq x y =>
      obtain ⟨_,b,e⟩ := ih x
      obtain ⟨_,d,f⟩ := jh y
      exact ⟨_,by omega,Runs.seq e f⟩
  | loop g p ih =>
    have aux (n : ℕ) (w z : Stacks) (r : Runs (.loop g p) w z n) :
        ∃ m, m+8 ≤ 9*n ∧ Runs (guardLoop g (shield p))
          (flagTop (g (heads w)) (protect a w)) (flagTop false (protect a z)) m := by
      induction n using Nat.strong_induction_on generalizing w z with
      | ind n recu =>
        cases r with
        | stop e => rw [e];exact ⟨1,by decide,Runs.stop rfl⟩
        | @more _ _ _ mid _ _ _ e x y =>
          obtain ⟨_,b,d⟩ := ih x
          obtain ⟨_,l,f⟩ := guard_run g a mid
          obtain ⟨_,j,t'⟩ := recu _ (by omega) _ _ y
          rw [e]
          exact ⟨_,by omega,Runs.more rfl (Runs.seq (dropFlag true _) (Runs.seq d f)) t'⟩
    obtain ⟨_,b,e⟩ := guard_run g a s
    obtain ⟨_,j,d⟩ := aux k s u run
    exact ⟨_,by omega,Runs.seq e (Runs.seq d (dropFlag false _))⟩

def shieldClosed (c : Code) := Code.seq (push [] [false,true] [])
  (.seq (shield c) (.seq popOne popOne))

theorem shieldClosed_run {c : Code} {r u : Word} {k : ℕ}
    (p : Runs c ![r,[],[]] ![u,[],[]] k) (a : Word) :
    ∃ m ≤ 9*k+3, Runs (shieldClosed c) ![r,a,[]] ![u,a,[]] m := by
  obtain ⟨_,b,q⟩ := shield_run c a p
  exact ⟨_,by omega,Runs.seq (push_run [] [false,true] [] r a [])
    (Runs.seq q (Runs.seq (popAny false u (true :: a) []) (popAny true u a [])))⟩

def forkAux := Code.loop (fun h => (h 2).isSome)
  (.atom fun h => ![keep h 2 ++ keep h 0,keep h 2 ++ keep h 1,[]])

theorem forkAux_run (w r a : Word) :
    Runs forkAux ![r,a,w] ![w.reverse ++ r,w.reverse ++ a,[]] (2*w.length+1) := by
  induction w generalizing r a with
  | nil => exact Runs.stop rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.append_assoc,List.length_cons,
      show 2*(xs.length+1)+1 = 1+1+(2*xs.length+1) by omega]
    refine Runs.more rfl (atomEq ?_) (ih (x :: r) (x :: a))
    funext i;fin_cases i <;> cases a <;> cases r <;> rfl

def retainLabels := Code.seq (shuttle false) forkAux

theorem retainLabels_run (w r : Word) :
    Runs retainLabels ![r,w,[]] ![w ++ r,w,[]] (4*w.length+2) := by
  have q := forkAux_run w.reverse r []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at q
  have p := shuttle_run false r w []
  simp only [Bool.false_eq_true,ite_false,List.append_nil] at p
  rw [show 4*w.length+2 = 2*w.length+1+(2*w.length+1) by omega]
  exact Runs.seq p q

def keptPrimes := Code.seq retainLabels (shieldClosed makePrimes)

theorem keptPrimes_run (h : 0 ∉ counts t) :
    ∃ k ≤ 4*(labelWord t).length+2+(9*primeCost (labelsNeeded t)+3),
      Runs keptPrimes ![deck t (dataWord t),labelWord t,[]]
        ![primeOutput t,labelWord t,[]] k := by
  have pos : 0 < labelsNeeded t := by
    have := labelExpansion h
    have := label_count h
    have := t.many
    omega
  obtain ⟨_,b,p⟩ := makePrimes_run (labelsNeeded t) pos (degreeWord t ++ deck t (dataWord t))
  have e : liveOutput t = unary (labelsNeeded t) ++ (degreeWord t ++ deck t (dataWord t)) := by
    rw [liveOutput,labelWord,List.append_assoc]
  rw [← e] at p
  obtain ⟨_,d,q⟩ := shieldClosed_run p (labelWord t)
  simp only [primeOutput,h,ite_false]
  exact ⟨_,by omega,Runs.seq (retainLabels_run _ _) q⟩

def placeLabels := Code.seq (push [false] [] []) (.seq (marks false)
  (.seq popOne (.seq (push [false] [] []) exportLabels)))

def productTable (t : Triples) :=
  degreeWord t ++ false :: (unary (labelsNeeded t) ++ primeOutput t)

theorem placeLabels_run (t : Triples) :
    Runs placeLabels ![primeOutput t,labelWord t,[]] ![productTable t,[],[]]
      (2*(labelsNeeded t)+4*(degreeWord t).length+6) := by
  let s := labelsNeeded t
  let w := unary s ++ primeOutput t
  have p := marks_run false s (false :: primeOutput t) (degreeWord t) []
  have e : List.replicate s true ++ false :: primeOutput t = w := by simp [w,unary]
  simp only [Bool.false_eq_true,ite_false,e] at p
  convert Runs.seq (push_run [false] [] [] (primeOutput t) (labelWord t) [])
    (Runs.seq p (Runs.seq (popOne_run w (degreeWord t))
      (Runs.seq (push_run [false] [] [] w (degreeWord t) []) (export_run_word _ _)))) using 1
  all_goals first | rfl | simp only [List.nil_append,s];omega

def tableStage := routeWith (.seq keptPrimes placeLabels)
def tableCost (t : Triples) := routeCost t.m (dataWord t).length +
  (4*(labelWord t).length+2+(9*primeCost (labelsNeeded t)+3)+
  (2*(labelsNeeded t)+4*(degreeWord t).length+6))

theorem tableStage_run (t : Triples) :
    ∃ k ≤ tableCost t, Runs tableStage ![dataWord t,[],[]]
      ![if 0 ∈ counts t then encode unary Triples.reject else productTable t,[],[]] k := by
  apply route_run
  intro h
  obtain ⟨_,b,p⟩ := keptPrimes_run h
  exact ⟨_,by omega,Runs.seq p (placeLabels_run t)⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def rowVertices (t : Triples) (u : Fin (3*t.m)) : List (Vertex t) :=
  ((List.finRange (links t u+1)).map fun i => Sum.inl ⟨u,i⟩) ++
  (List.finRange (links t u)).flatMap fun j =>
    [Sum.inr (⟨u,j⟩,false),Sum.inr (⟨u,j⟩,true)]

def vertexOrder (t : Triples) := (List.finRange (3*t.m)).flatMap (rowVertices t)

theorem rowVertices_mem (u : Fin (3*t.m)) (v : Vertex t) :
    v ∈ rowVertices t u ↔ rowOf v = u := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      rfl
    · obtain ⟨j,_,e⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with rfl|rfl <;> rfl
  · rcases v with ⟨w,i⟩|⟨⟨w,j⟩,s⟩
    · intro e;change w = u at e;subst w
      exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    · intro e;change w = u at e;subst w
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,by cases s <;> simp⟩)

theorem vertexOrder_mem (v : Vertex t) : v ∈ vertexOrder t :=
  List.mem_flatMap.mpr ⟨rowOf v,List.mem_finRange _,(rowVertices_mem _ _).mpr rfl⟩

theorem vertexOrder_nd (t : Triples) : (vertexOrder t).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun u _ => ?_,List.Pairwise.imp ?_ (List.nodup_finRange _)⟩
  · refine List.nodup_append.mpr ⟨?_,?_,?_⟩
    · apply List.Nodup.map _ (List.nodup_finRange _)
      intro i j e;simpa using e
    · refine List.nodup_flatMap.mpr ⟨by simp,List.Pairwise.imp ?_ (List.nodup_finRange _)⟩
      intro i j ne
      simp [Function.onFun,List.disjoint_left]
      grind
    · simp only [List.mem_map,List.mem_flatMap]
      grind
  · intro i j ne
    apply List.disjoint_left.mpr
    intro v x y
    exact ne (((rowVertices_mem _ _).mp x).symm.trans ((rowVertices_mem _ _).mp y))

def sideBit : Vertex t → Bool
  | .inl _ => false
  | .inr p => p.2

def vertexFrame (v : Vertex t) : Word :=
  true :: v.isRight :: sideBit v :: (unary (rowOf v).val ++ unary (slotOf v))
def entry (privateBit side : Bool) (i j : ℕ) := true :: privateBit :: side :: (unary i ++ unary j)
def rowStream (i d : ℕ) :=
  (List.range d).flatMap (entry false false i) ++
  (List.range (d-1)).flatMap (fun j => entry true false i j ++ entry true true i j)

theorem rowStream_eq (h : 0 ∉ counts t) (u : Fin (3*t.m)) :
    (rowVertices t u).flatMap vertexFrame = rowStream u.val (degreeOf (t:=t) u) := by
  have e : links t u+1 = degreeOf (t:=t) u := by
    have z : degreeOf (t:=t) u ≠ 0 := fun e => h ((missing_iff t).mpr ⟨u,e⟩)
    unfold links;omega
  have range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  unfold rowStream rowVertices
  rw [List.flatMap_append,List.flatMap_map,List.flatMap_assoc,← e,Nat.add_sub_cancel,
    range_eq,range_eq,List.flatMap_map,List.flatMap_map]
  simp [sideBit,vertexFrame,entry,rowOf,slotOf]

def emitEntry (p s : Bool) := Code.seq (fetch 0) (.seq (fetch 1) (push [] [true,p,s] []))

theorem emitEntry_run (p s : Bool) (i j : ℕ) (r a : Word) :
    let w := unary j ++ (unary i ++ r)
    ∃ k ≤ 8*j+4*i+14, Runs (emitEntry p s) ![w,a,[]] ![w,entry p s i j ++ a,[]] k := by
  have q := fetch_run [] j (unary i ++ r) a
  have z := fetch_run [j] i r (unary j ++ a)
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,List.length_nil,
    List.nil_append] at q z
  have e : (unary j).length = j+1 := by simp [unary]
  dsimp only
  rw [entry,List.cons_append,List.cons_append,List.cons_append,List.append_assoc]
  exact ⟨_,by omega,Runs.seq q (Runs.seq z (push_run [] [true,p,s] [] _ _ _))⟩

def readDegree := Code.seq (fetch 0) (.seq (push [] [true] []) (.seq lookup
  (.seq (push [false] [] []) (.seq (marks false) popOne))))

theorem readDegree_run (xs ys : List ℕ) (d : ℕ) (r a : Word) :
    let i := xs.length
    let w := unary i ++ ((xs ++ d :: ys).flatMap unary ++ r)
    ∃ k ≤ 13*i+4*(xs.flatMap unary).length+6*d+16,
      Runs readDegree ![w,a,[]] ![unary d ++ w,a,[]] k := by
  let i := xs.length
  let z := ys.flatMap unary ++ r
  let w := unary i ++ (xs.flatMap unary ++ (unary d ++ z))
  have p := fetch_run [] i (xs.flatMap unary ++ (unary d ++ z)) a
  have q := lookup_run (i :: xs) d z a
  simp only [List.flatMap_cons,List.flatMap_nil,List.nil_append,List.length_cons,List.length_nil,
    List.append_assoc,List.length_append] at p q
  have e : unary (xs.length+1) ++ a = true :: (unary i ++ a) := by simp [i,unary,List.replicate_succ]
  rw [e] at q
  have u := marks_run false d (false :: w) a []
  have f : List.replicate d true ++ false :: w = unary d ++ w := by simp [unary]
  simp only [Bool.false_eq_true,ite_false,f] at u
  have l : (unary i).length = i+1 := by simp [unary]
  dsimp only
  rw [List.flatMap_append,List.flatMap_cons,List.append_assoc,List.append_assoc]
  exact ⟨_,by unfold i at *;omega,Runs.seq p (Runs.seq (push_run [] [true] [] w _ [])
    (Runs.seq q (Runs.seq (push_run [false] [] [] w _ []) (Runs.seq u (popOne_run _ _)))))⟩

def emitPair := Code.seq (emitEntry true true) (emitEntry true false)
def emitRow := Code.seq readDegree (.seq dropHead (.seq (down emitPair)
  (.seq readDegree (down (emitEntry false false)))))
def rowBudget (N : ℕ) := 2*(23*N+16)+1+2*(N*(2*(12*N+14)+2)+2)

theorem emitRow_run (i d N : ℕ) (hd : 0 < d) (hi : i ≤ N) (hn : d ≤ N)
    (r a : Word) (readD : ∀ b, ∃ k ≤ 23*N+16,
      Runs readDegree ![unary i ++ r,b,[]] ![unary d ++ (unary i ++ r),b,[]] k) :
    ∃ k ≤ rowBudget N, Runs emitRow ![unary i ++ r,a,[]]
      ![unary i ++ r,rowStream i d ++ a,[]] k := by
  let w := unary i ++ r
  let pairs := fun j => entry true false i j ++ entry true true i j
  obtain ⟨_,b,p⟩ := readD a
  obtain ⟨_,c,q⟩ := down_run emitPair (d-1) (2*(12*N+14)) w pairs (by
    intro j hj y
    obtain ⟨_,l,u⟩ := emitEntry_run true true i j r y
    obtain ⟨_,m,v⟩ := emitEntry_run true false i j r (entry true true i j ++ y)
    unfold pairs;rw [List.append_assoc]
    exact ⟨_,by omega,Runs.seq u v⟩) a
  obtain ⟨_,e,f⟩ := readD ((List.range (d-1)).flatMap pairs ++ a)
  obtain ⟨_,g,z⟩ := down_run (emitEntry false false) d (2*(12*N+14)) w (entry false false i)
    (by intro j hj y;obtain ⟨_,l,u⟩ := emitEntry_run false false i j r y;exact ⟨_,by omega,u⟩)
    ((List.range (d-1)).flatMap pairs ++ a)
  have del : Runs dropHead ![unary d ++ w,a,[]] ![unary (d-1) ++ w,a,[]] 1 := by
    have eq : unary d ++ w = true :: (unary (d-1) ++ w) := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      simp [unary,List.replicate_succ]
    rw [eq];exact drop_run _ _ _
  have ub := Nat.mul_le_mul_right (2*(12*N+14)+2) ((Nat.sub_le d 1).trans hn)
  have ub' := Nat.mul_le_mul_right (2*(12*N+14)+2) hn
  rw [rowStream,List.append_assoc]
  exact ⟨_,by unfold rowBudget;omega,Runs.seq p (Runs.seq del (Runs.seq q (Runs.seq f z)))⟩

def vertexTape (t : Triples) := (vertexOrder t).flatMap vertexFrame
def vertexBudget (t : Triples) := 3*t.m*(rowBudget (3*t.m+(degreeWord t).length)+2)+2

theorem vertexTape_run (h : 0 ∉ counts t) (r a : Word) :
    ∃ k ≤ vertexBudget t, Runs (down emitRow)
      ![unary (3*t.m) ++ (degreeWord t ++ r),a,[]]
      ![degreeWord t ++ r,vertexTape t ++ a,[]] k := by
  let N := 3*t.m+(degreeWord t).length
  let emit := fun i => rowStream i ((counts t)[i]?.getD 0)
  have eq : vertexTape t = (List.range (3*t.m)).flatMap emit := by
    have er : List.range (3*t.m) = (List.finRange (3*t.m)).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [vertexTape,vertexOrder,List.flatMap_assoc,er,List.flatMap_map]
    apply List.flatMap_congr
    intro u _
    simp [emit,counts,rowStream_eq h]
  rw [eq]
  apply down_run
  intro i hi b
  let u : Fin (3*t.m) := ⟨i,hi⟩
  let xs := ((List.finRange (3*t.m)).take i).map (fun v => degreeOf (t:=t) v)
  let ys := ((List.finRange (3*t.m)).drop (i+1)).map (fun v => degreeOf (t:=t) v)
  let d := degreeOf (t:=t) u
  have len : xs.length = i := by simp [xs,Nat.min_eq_left hi.le]
  have split : counts t = xs ++ d :: ys := by
    rw [counts,splitRows (t:=t) u,List.map_append,List.map_cons]
  have w : degreeWord t = (xs ++ d :: ys).flatMap unary := by
    rw [← split];simp [counts,degreeWord,List.flatMap_map]
  have size : (degreeWord t).length = (xs.flatMap unary).length + (d+1+(ys.flatMap unary).length) := by
    rw [w,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append]
    simp [unary]
  have hd : 0 < d := Nat.pos_of_ne_zero (fun e => h ((missing_iff t).mpr ⟨u,e⟩))
  have he : emit i = rowStream i d := by
    simp [emit,counts,hi,d,u]
  rw [he]
  apply emitRow_run i d N hd (by unfold N;omega) (by unfold N;omega)
  intro y
  obtain ⟨_,z,p⟩ := readDegree_run xs ys d r y
  rw [len,← w] at p
  exact ⟨_,by unfold N;omega,p⟩


def countRowsCode := Code.loop (fun h => h 0 == some true) (.seq discard (push [] [true] []))

theorem countRowsCode_run (xs : List ℕ) (h : 0 ∉ xs) (r a : Word) :
    ∃ k ≤ 3*xs.sum+4*xs.length+1,
      Runs countRowsCode ![xs.flatMap unary ++ false :: r,false :: a,[]]
        ![false :: r,unary xs.length ++ a,[]] k := by
  suffices aux : ∀ y : Word, ∃ k ≤ 3*xs.sum+4*xs.length+1,
      Runs countRowsCode ![xs.flatMap unary ++ false :: r,y,[]]
        ![false :: r,List.replicate xs.length true ++ y,[]] k by
    simpa [unary] using aux (false :: a)
  induction xs with
  | nil => intro y;exact ⟨1,by simp,Runs.stop rfl⟩
  | cons x xs ih =>
    intro y
    obtain ⟨_,b,p⟩ := discard_run x (xs.flatMap unary ++ false :: r) y
    obtain ⟨_,d,q⟩ := ih (fun e => h (List.mem_cons_of_mem _ e)) (true :: y)
    rw [List.flatMap_cons,List.append_assoc,List.length_cons,List.sum_cons,
      List.replicate_succ',List.append_assoc]
    refine ⟨_,?_,Runs.more ?_ (Runs.seq p (push_run [] [true] [] _ _ [])) q⟩
    · omega
    · cases x with
      | zero => simp at h
      | succ x => simp [heads,unary,List.replicate_succ]

def enumerateVertices := Code.seq twinRows (.seq (push [] [false] []) (.seq countRowsCode
  (.seq (marks false) (.seq popOne (down emitRow)))))

def enumCost (t : Triples) := 3*rowTime (counts t)+4+1+
  (3*(counts t).sum+4*(3*t.m)+1)+(2*(3*t.m)+1)+1+vertexBudget t

theorem enumerateVertices_run (h : 0 ∉ counts t) (a : Word) :
    ∃ k ≤ enumCost t, Runs enumerateVertices ![productTable t,a,[]]
      ![productTable t,vertexTape t ++ a,[]] k := by
  let r := unary (labelsNeeded t) ++ primeOutput t
  let n := 3*t.m
  have e : (counts t).flatMap unary = degreeWord t := by simp [counts,degreeWord,List.flatMap_map]
  have l : (counts t).length = n := by simp [counts,n]
  have p := twinRows_run (counts t) h r a []
  rw [e] at p
  obtain ⟨_,b,q⟩ := countRowsCode_run (counts t) h (productTable t) a
  rw [e,l] at q
  rw [l] at b
  have m := marks_run false n (false :: productTable t) a []
  have eq : List.replicate n true ++ false :: productTable t = unary n ++ productTable t := by simp [unary]
  simp only [Bool.false_eq_true,ite_false,eq] at m
  obtain ⟨_,d,z⟩ := vertexTape_run h (false :: r) a
  exact ⟨_,by unfold enumCost;unfold n at *;omega,Runs.seq p (Runs.seq (push_run [] [false] [] _ a [])
    (Runs.seq q (Runs.seq m (Runs.seq (popOne_run _ _) z))))⟩

theorem rawVertices_run (h : 0 ∉ counts t) :
    ∃ k ≤ tableCost t+enumCost t, Runs (.seq tableStage enumerateVertices)
      ![dataWord t,[],[]] ![productTable t,vertexTape t,[]] k := by
  obtain ⟨_,b,p⟩ := tableStage_run t
  simp only [h,ite_false] at p
  obtain ⟨_,d,q⟩ := enumerateVertices_run h []
  rw [List.append_nil] at q
  exact ⟨_,by omega,Runs.seq p q⟩

theorem vertexKey_inj (t : Triples) :
    Function.Injective (fun v : Vertex t => (v.isRight,sideBit v,rowOf v,slotOf v)) := by
  rintro (⟨u,i⟩|⟨⟨u,i⟩,s⟩) (⟨w,j⟩|⟨⟨w,j⟩,z⟩) e <;>
    simp [sideBit,rowOf,slotOf] at e
  · obtain ⟨rfl,h⟩ := e
    rw [Fin.ext h]
  · obtain ⟨rfl,rfl,h⟩ := e
    rw [Fin.ext h]

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def seekSite := Code.loop (fun h => h 2 != some true)
  (.seq popOne (.atom fun h => ![if h 1 == some true then [] else keep h 0,[],
    (h 1 == some true && h 0 == some false) :: keep h 2]))
def fillRest := Code.loop (fun h => h 1 == some true)
  (.seq popOne (.atom fun h => ![keep h 0,[],false :: keep h 2]))

theorem fillRest_run (bs r a b : Word) :
    Runs fillRest ![r,bitTape bs a,b] ![r,false :: a,List.replicate bs.length false ++ b]
      (3*bs.length+1) := by
  induction bs generalizing b with
  | nil => exact Runs.stop rfl
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ',List.append_assoc,
      show 3*(xs.length+1)+1 = 1+(1+1)+(3*xs.length+1) by omega]
    refine Runs.more rfl (Runs.seq (popAny true r (x :: bitTape xs a) b) (atomEq ?_)) (ih _)
    funext i;fin_cases i <;> cases r <;> cases b <;> rfl

theorem seekSite_run (bs r a b : Word) (i : ℕ) (hi : i < (bs.filter id).length)
    (hb : (b.head? != some true) = true) :
    ∃ s k m, k+m = 3*bs.length+2 ∧
      Runs seekSite ![unary i ++ r,bitTape bs a,b] s k ∧
      Runs fillRest s ![r,false :: a,(markHit i bs).reverse ++ b] m := by
  induction bs generalizing i b with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.length_cons]
    cases x with
    | false =>
      simp at hi
      obtain ⟨s,k,m,e,p,q⟩ := ih (false :: b) i hi rfl
      rw [markHit,List.reverse_cons,List.append_assoc]
      exact ⟨s,_,m,by omega,Runs.more hb (hitStep false (unary i ++ r) (bitTape xs a) b) p,q⟩
    | true =>
      cases i with
      | zero =>
        rw [markHit,List.reverse_cons,List.reverse_replicate,List.append_assoc]
        exact ⟨_,_,_,by omega,Runs.more hb (hitStep true (false :: r) (bitTape xs a) b)
          (Runs.stop rfl),fillRest_run xs r a (true :: b)⟩
      | succ i =>
        simp at hi
        obtain ⟨s,k,m,e,p,q⟩ := ih (false :: b) i hi rfl
        rw [markHit,List.reverse_cons,List.append_assoc,
          show unary (i+1) ++ r = true :: (unary i ++ r) by simp [unary,List.replicate_succ]]
        exact ⟨s,_,m,by omega,Runs.more hb (hitStep true (true :: (unary i ++ r)) (bitTape xs a) b) p,q⟩

def raiseField := Code.seq (push [false] [] []) (.seq (marks false) popOne)

theorem raiseField_run (i : ℕ) (r a : Word) :
    Runs raiseField ![r,unary i ++ a,[]] ![unary i ++ r,a,[]] (1+(2*i+1+1)) := by
  have p := marks_run false i (false :: r) a []
  have e : List.replicate i true ++ false :: r = unary i ++ r := by simp [unary]
  simp only [Bool.false_eq_true,ite_false,e] at p
  exact Runs.seq (push_run [false] [] [] r _ []) (Runs.seq p (popOne_run _ _))

def unpackKey (priv : Bool) := Code.seq raiseField (.seq raiseField
  (.seq (push [] [false] []) (.seq (fetch 0) (.seq (fetch 1)
    (.seq (if priv then .atom keep else fetch 0) discard)))))

def args (priv : Bool) (i j : ℕ) (a : Word) :=
  (if priv then [] else unary j) ++ (unary i ++ (unary j ++ false :: a))

theorem unpackKey_run (priv : Bool) (i j : ℕ) (r a : Word) :
    ∃ k ≤ 6*i+17*j+26, Runs (unpackKey priv) ![r,unary i ++ (unary j ++ a),[]]
      ![unary i ++ r,args priv i j a,[]] k := by
  let w := unary j ++ (unary i ++ r)
  let y := unary i ++ (unary j ++ false :: a)
  have p := fetch_run [] j (unary i ++ r) (false :: a)
  have q := fetch_run [j] i r (unary j ++ false :: a)
  simp only [List.flatMap_cons,List.flatMap_nil,List.nil_append,List.append_nil,List.length_cons,
    List.length_nil] at p q
  have z : ∃ k ≤ 4*j+4, Runs (if priv then Code.atom keep else fetch 0)
      ![w,y,[]] ![w,args priv i j a,[]] k := by
    cases priv
    · exact ⟨_,by simp;omega,fetch_run [] j (unary i ++ r) y⟩
    · exact ⟨1,by omega,atomEq (unchanged _)⟩
  obtain ⟨_,b,u⟩ := z
  obtain ⟨_,d,f⟩ := discard_run j (unary i ++ r) (args priv i j a)
  have l : (unary j).length = j+1 := by simp [unary]
  exact ⟨_,by omega,Runs.seq (raiseField_run i _ _) (Runs.seq (raiseField_run j _ _)
    (Runs.seq (push_run [] [false] [] w a []) (Runs.seq p (Runs.seq q (Runs.seq u f)))))⟩

def eraseFlags := Code.loop (fun h => h 0 == some true) (.seq dropHead dropHead)

theorem eraseFlags_run (qs : List (Query t)) (r a : Word) :
    Runs eraseFlags ![flagged qs r,a,[]] ![false :: r,a,[]] (3*qs.length+1) := by
  induction qs with
  | nil => exact Runs.stop rfl
  | cons q qs ih =>
    rw [List.length_cons,show 3*(qs.length+1)+1 = 1+(1+1)+(3*qs.length+1) by omega]
    exact Runs.more rfl (Runs.seq (drop_run true (answer q :: flagged qs r) a)
      (drop_run (answer q) _ _)) ih

def loadComparisons := Code.seq compareBody (.seq discard (.seq discard (.seq eraseFlags dropHead)))

def loadCost (n : ℕ) := compareCost n+6*n+3*n^3+6

theorem loadComparisons_run (v : Fin (3*t.m)) (r a : Word) :
    ∃ k ≤ loadCost (3*t.m), Runs loadComparisons ![unary v.val ++ deck t r,a,[]]
      ![r,bitTape (comparisons t v) a,[]] k := by
  let y := bitTape (comparisons t v) a
  obtain ⟨_,b,p⟩ := compareBody_run v r a
  obtain ⟨_,d,q⟩ := discard_run v.val (deck t r) y
  obtain ⟨_,e,z⟩ := discard_run (3*t.m) (flagged (canonical t) r) y
  have cap := canonical_count t
  exact ⟨_,by unfold loadCost;omega,Runs.seq p (Runs.seq q (Runs.seq z
    (Runs.seq (eraseFlags_run _ _ _) (drop_run false r y))))⟩

def liftIndex := Code.seq routeIndex (.seq (push [false] [] []) (.seq reloadCount peel))

theorem liftIndex_run (bs r a : Word) (i : ℕ) :
    Runs liftIndex ![r,bitTape bs (unary i ++ a),[]]
      ![unary i ++ r,bitTape bs a,[]] (6*bs.length+4*i+9) := by
  have q := reloadCount_run i (false :: r) (bitTape bs a) []
  have e : List.replicate i true ++ false :: r = unary i ++ r := by simp [unary]
  rw [e,List.append_nil] at q
  have z (x y : Word) : Runs peel ![x,y,[false]] ![x,y,[]] 1 := by
    apply atomEq;funext j;fin_cases j <;> cases x <;> cases y <;> rfl
  convert Runs.seq (routeIndex_run bs r a i) (Runs.seq (push_run [false] [] [] r _ _)
    (Runs.seq q (z _ _))) using 1
  all_goals first | rfl | omega

def selectPrefixBits (priv : Bool) :=
  if priv then fillRest else Code.seq liftIndex (.seq seekSite fillRest)

def ids (v : Vertex t) (a : Word) :=
  unary (rowOf v).val ++ (unary (slotOf v) ++ false :: a)

theorem selectPrefixBits_run (h : 0 ∉ counts t) (v : Vertex t) (r a : Word) :
    ∃ k ≤ 13*(3*t.m)^3+12, Runs (selectPrefixBits v.isRight)
      ![r,bitTape (comparisons t (rowOf v))
        (args v.isRight (rowOf v).val (slotOf v) a),[]]
      ![r,false :: ids v a,(baseMask t v).reverse] k := by
  have cap (u : Fin (3*t.m)) : (comparisons t u).length ≤ (3*t.m)^3 := by
    unfold comparisons;rw [List.length_map]
    exact (List.length_filter_le _ _).trans (canonical_count t)
  cases v with
  | inr p =>
    have q := fillRest_run (comparisons t p.1.1) r (ids (.inr p) a) []
    have l := cap p.1.1
    rw [List.append_nil] at q
    refine ⟨3*(comparisons t p.1.1).length+1,by omega,?_⟩
    simpa [selectPrefixBits,baseMask,ids,args,rowOf,slotOf,comparisons] using q
  | inl c =>
    let y := ids (t:=t) (.inl c) a
    let bs := comparisons t c.1
    have hi : c.2.val < (bs.filter id).length := by
      rw [comparisons_count]
      exact slot_lt h (.inl c)
    have l : bs.length ≤ (3*t.m)^3 := cap _
    have j := List.length_filter_le id bs
    obtain ⟨s,k,m,e,p,q⟩ := seekSite_run bs r y [] c.2.val hi rfl
    have eq : markHit c.2.val bs = baseMask t (.inl c) := by
      have z : hit c.1 = (fun q : Query t => decide (c.1 = q.i ∨ c.1 = q.j ∨ c.1 = q.k)) := by
        funext q;simp [hit,members]
      simp [bs,comparisons,baseMask,z]
    rw [eq,List.append_nil] at q
    exact ⟨_,by omega,Runs.seq (liftIndex_run bs r y c.2.val) (Runs.seq p q)⟩

def productCost (t : Triples) :=
  let s := labelsNeeded t
  3*rowTime (counts t)+4+(4*(counts t).sum+3*(3*t.m)+6+
    (2*(degreeWord t).length+3*t.m+2+(s*(4*s+9)+3+(3*(stepCost s ((primeLimit s)^3)+2)+1))))

def vertexBody (priv : Bool) := Code.seq (unpackKey priv) (.seq loadComparisons
  (.seq (selectPrefixBits priv) (.seq popOne (singleProduct priv))))

def vertexCost (t : Triples) :=
  let n := 3*t.m
  6*n+17*n^3+26+loadCost n+(13*n^3+12)+1+productCost t

theorem vertexBody_run (h : 0 ∉ counts t) (v : Vertex t) (a : Word) :
    ∃ k ≤ vertexCost t, Runs (vertexBody v.isRight)
      ![deck t (productTable t),unary (rowOf v).val ++ (unary (slotOf v) ++ a),[]]
      ![unary (factorProduct h (incident h v)) ++ primeOutput t,false :: a,[]] k := by
  obtain ⟨_,b,p⟩ := unpackKey_run v.isRight (rowOf v).val (slotOf v) (deck t (productTable t)) a
  obtain ⟨_,d,q⟩ := loadComparisons_run (rowOf v) (productTable t)
    (args v.isRight (rowOf v).val (slotOf v) a)
  obtain ⟨_,e,z⟩ := selectPrefixBits_run h v (productTable t) a
  obtain ⟨_,g,u⟩ := singleProduct_run h v a
  have bound := (slot_lt h v).trans_le ((Finset.card_filter_le t.candidates
    (fun S => rowOf v ∈ S)).trans t.candidateBound)
  exact ⟨_,by unfold vertexCost productCost;dsimp only;omega,Runs.seq p (Runs.seq q
    (Runs.seq z (Runs.seq (popAny false _ _ _) u)))⟩

def privateCase := Code.loop (fun h => h 1 == some true) (.seq popOne (.seq popOne
  (.seq (vertexBody true) (push [] [false,true] []))))
def cloneCase := Code.loop (fun h => h 1 == some false) (.seq popOne
  (.seq (vertexBody false) (push [] [true] [])))
def consumeVertex := Code.seq popOne (.seq privateCase (.seq popOne (.seq cloneCase
  (.seq popOne popOne))))

theorem consumeVertex_run (h : 0 ∉ counts t) (v : Vertex t) (a : Word) :
    ∃ k ≤ vertexCost t+10, Runs consumeVertex
      ![deck t (productTable t),vertexFrame v ++ a,[]]
      ![unary (factorProduct h (incident h v)) ++ primeOutput t,a,[]] k := by
  let r := deck t (productTable t)
  let w := unary (factorProduct h (incident h v)) ++ primeOutput t
  let y := unary (rowOf v).val ++ (unary (slotOf v) ++ a)
  obtain ⟨k,b,p⟩ := vertexBody_run h v a
  have finish := Runs.seq (popAny true w (false :: a) []) (popAny false w a [])
  simp only [vertexFrame,List.cons_append,List.append_assoc]
  cases v with
  | inl c =>
    have skip : Runs privateCase ![r,false :: false :: y,[]] ![r,false :: false :: y,[]] 1 :=
      Runs.stop rfl
    have q : Runs cloneCase ![r,false :: y,[]] ![w,true :: false :: a,[]] (1+(1+(k+1))+1) :=
      Runs.more rfl (Runs.seq (popAny false r y []) (Runs.seq p (push_run [] [true] [] w _ []))) (Runs.stop rfl)
    exact ⟨_,by omega,Runs.seq (popAny true r _ []) (Runs.seq skip
      (Runs.seq (popAny false r _ []) (Runs.seq q finish)))⟩
  | inr x =>
    have q : Runs privateCase ![r,true :: x.2 :: y,[]] ![w,false :: true :: false :: a,[]]
        (1+(1+(1+(k+1)))+1) := Runs.more rfl (Runs.seq (popAny true r _ [])
          (Runs.seq (popAny x.2 r y []) (Runs.seq p (push_run [] [false,true] [] w _ [])))) (Runs.stop rfl)
    have skip : Runs cloneCase ![w,true :: false :: a,[]] ![w,true :: false :: a,[]] 1 :=
      Runs.stop rfl
    exact ⟨_,by omega,Runs.seq (popAny true r _ []) (Runs.seq q
      (Runs.seq (popAny false w _ []) (Runs.seq skip finish)))⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def saveFlags := Code.loop (fun h => h 0 == some true)
  (.seq dropHead (.atom fun h => ![[],keep h 1,keep h 0 ++ true :: keep h 2]))

theorem saveFlags_run (qs : List (Query t)) (r b : Word) :
    Runs saveFlags ![flagged qs r,[],b]
      ![false :: r,[],(qs.flatMap fun q => [true,answer q]).reverse ++ b]
      (3*qs.length+1) := by
  induction qs generalizing b with
  | nil => exact Runs.stop rfl
  | cons q qs ih =>
    rw [List.length_cons,List.flatMap_cons,List.reverse_append,List.append_assoc,
      show 3*(qs.length+1)+1 = 1+(1+1)+(3*qs.length+1) by omega]
    have p : Runs dropHead ![flagged (q :: qs) r,[],b] ![answer q :: flagged qs r,[],b] 1 := by
      apply atomEq;funext i;fin_cases i <;> cases b <;> rfl
    refine Runs.more rfl (Runs.seq p (atomEq ?_)) (ih (answer q :: true :: b))
    funext i;fin_cases i <;> cases b <;> rfl

def takeDeck := Code.seq (transfer false)
  (.seq (.atom fun h => ![[],[],false :: keep h 2])
    (.seq saveFlags (.seq (.atom fun h => ![[],[],false :: keep h 2]) (shuttle true))))

theorem takeDeck_run (t : Triples) (r : Word) :
    Runs takeDeck ![deck t r,[],[]] ![r,deck t [],[]]
      (2*(3*t.m)+3*(canonical t).length+2*(deck t []).length+5) := by
  let n := 3*t.m
  let qs := canonical t
  let z := qs.flatMap (fun q => [true,answer q])
  let u := List.replicate n true
  have sep (w b : Word) : Runs (.atom fun h => ![[],[],false :: keep h 2])
      ![false :: w,[],b] ![w,[],false :: b] 1 := by
    apply atomEq;funext i;fin_cases i <;> cases b <;> rfl
  have p := shuttle_run true r (deck t []).reverse []
  rw [List.reverse_reverse,List.length_reverse,List.append_nil] at p
  have e : (deck t []).reverse = false :: (z.reverse ++ false :: u) := by
    simp [deck,flagged,unary,z,u,n,qs,List.append_assoc]
  rw [e] at p
  have q := transfer_run false n (flagged qs r) [] []
  simp only [Bool.false_eq_true,ite_false,List.append_nil] at q
  convert Runs.seq q (Runs.seq (sep _ _) (Runs.seq (saveFlags_run qs r (false :: u))
    (Runs.seq (sep _ _) p))) using 1
  all_goals first | rfl | unfold n qs;omega

def prepareWork := Code.seq scan (.seq prepare (.seq takeDeck
  (.seq (shieldClosed tableStage) exportLabels)))

def workCost (t : Triples) :=
  scanCost t.m (dataWord t).length + (10*t.m+4*(canonical t).length+16+
    (2*(3*t.m)+3*(canonical t).length+2*(deck t []).length+5+
      (9*tableCost t+3+(4*(deck t []).length+2))))

def workTable (t : Triples) := deck t (productTable t)

theorem prepareWork_run (h : 0 ∉ counts t) :
    ∃ k ≤ workCost t, Runs prepareWork ![dataWord t,[],[]] ![workTable t,[],[]] k := by
  obtain ⟨_,b,p⟩ := scan_run t
  have e := prepare_run t.m (unary t.target ++ (List.ofFn t.item).flatMap unary)
    ((canonical t).map answer)
  rw [List.flatMap_map,List.length_map] at e
  obtain ⟨_,d,q⟩ := tableStage_run t
  simp only [h,ite_false] at q
  obtain ⟨_,l,f⟩ := shieldClosed_run q (deck t [])
  have z := export_run_word (deck t []) (productTable t)
  have eq : deck t [] ++ productTable t = workTable t := by
    simp [deck,flagged,workTable,List.append_assoc]
  rw [eq] at z
  exact ⟨_,by unfold workCost;omega,Runs.seq p (Runs.seq e
    (Runs.seq (takeDeck_run t (dataWord t)) (Runs.seq f z)))⟩

def permCode (σ : Fin 3 → Fin 3) : Code → Code
  | .atom f => .atom fun h => (f (h ∘ σ)) ∘ σ
  | .seq p q => .seq (permCode σ p) (permCode σ q)
  | .loop g p => .loop (fun h => g (h ∘ σ)) (permCode σ p)

theorem perm_run (σ : Fin 3 → Fin 3) (hs : Function.Involutive σ)
    {c s u k} (p : Runs c s u k) : Runs (permCode σ c) (s ∘ σ) (u ∘ σ) k := by
  have e (w : Stacks) : heads (w ∘ σ) ∘ σ = heads w := by
    funext i;simp [heads,hs i]
  induction p with
  | atom f s =>
    apply atomEq
    unfold applyTop
    dsimp only
    rw [e]
    rfl
  | seq _ _ ih jh => exact Runs.seq ih jh
  | stop h => apply Runs.stop;simpa only [e] using h
  | more h _ _ ih jh => exact Runs.more (by rw [e];exact h) ih jh

def flip01 : Fin 3 → Fin 3 := ![1,0,2]
def flip12 : Fin 3 → Fin 3 := ![0,2,1]
theorem flip01_inv : Function.Involutive flip01 := by intro i;fin_cases i <;> rfl
theorem flip12_inv : Function.Involutive flip12 := by intro i;fin_cases i <;> rfl

def spareMain (c : Code) := permCode flip01 (shield (permCode flip01 c))
def spareLast (c : Code) := permCode flip12 (shield (permCode flip12 c))
def wrap (r w : Word) := frameAux w ++ false :: true :: r

theorem spareMain_run {c r a b x y z k} (p : Runs c ![r,a,b] ![x,y,z] k) (w : Word) :
    ∃ m ≤ 9*k, Runs (spareMain c) ![wrap w r,a,b] ![wrap w x,y,z] m := by
  obtain ⟨_,d,q⟩ := shield_run _ w (perm_run _ flip01_inv p)
  have eq (l m n : Word) : protect w (![l,m,n] ∘ flip01) ∘ flip01 = ![wrap w l,m,n] := by funext i;fin_cases i <;> rfl
  have z1 := perm_run _ flip01_inv q
  rw [eq,eq] at z1
  exact ⟨_,d,z1⟩

theorem spareLast_run {c r a x y k} (p : Runs c ![r,a,[]] ![x,y,[]] k) (w : Word) :
    ∃ m ≤ 9*k+3, Runs (.seq (push [] [] [false,true]) (.seq (spareLast c) (.seq peel peel)))
      ![r,a,w] ![x,y,w] m := by
  obtain ⟨_,d,q⟩ := shield_run _ w (perm_run _ flip12_inv p)
  have u (v : Bool) (l : Word) : Runs peel ![x,y,v :: l] ![x,y,l] 1 := by
    apply atomEq;funext i;fin_cases i <;> cases x <;> cases y <;> rfl
  have eq (l m : Word) : protect w (![l,m,[]] ∘ flip12) ∘ flip12 = ![l,m,false :: true :: w] := by funext i;fin_cases i <;> rfl
  have z1 := perm_run _ flip12_inv q
  rw [eq,eq] at z1
  exact ⟨_,by omega,Runs.seq (push_run [] [] [false,true] r a w)
    (Runs.seq z1 (Runs.seq (u false _) (u true _)))⟩

def backupMain := Code.seq (reflectCode restore) (.seq forkAux
  (.seq (shuttle false) (.seq (push [false,true] [] []) packFlags)))

theorem backupMain_run (w : Word) :
    Runs backupMain ![w,[],[]] ![wrap w w,[],[]] (8*w.length+5) := by
  have p := reflect_run (restore_run w [] [])
  rw [List.append_nil] at p
  have q := forkAux_run w.reverse [] []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at q
  have z := shuttle_run false w w []
  simp only [Bool.false_eq_true,ite_false,List.append_nil] at z
  exact (show 2*w.length+1+(2*w.length+1+(2*w.length+1+(1+(2*w.length+1)))) =
    8*w.length+5 by omega) ▸ Runs.seq p (Runs.seq q (Runs.seq z
      (Runs.seq (push_run [false,true] [] [] w [] _) (packFlags_run w (false :: true :: w) []))))

def clearMain := permCode flip01 wipeOne
theorem clearMain_run (r a b : Word) :
    Runs clearMain ![r,a,b] ![[],a,b] (2*r.length+1) := by
  have e (x y z : Word) : ![x,y,z] ∘ flip01 = ![y,x,z] := by funext i;fin_cases i <;> rfl
  have p := perm_run _ flip01_inv (wipe_run a r b)
  rw [e,e] at p
  exact p

def replayMain (c : Code) := Code.seq (shieldClosed backupMain)
  (.seq (spareMain (.seq c clearMain)) (.seq dropHead dropHead))

theorem replayMain_run {c r a b x y z k} (p : Runs c ![r,a,b] ![x,y,z] k) (hb : b = []) :
    ∃ m ≤ 9*(8*r.length+5)+3+9*(k+(2*x.length+1))+2,
      Runs (replayMain c) ![r,a,b] ![r,y,z] m := by
  subst b
  obtain ⟨_,d,q⟩ := shieldClosed_run (backupMain_run r) a
  obtain ⟨_,l,u⟩ := spareMain_run (Runs.seq p (clearMain_run x y z)) r
  have del (i : Bool) (w : Word) : Runs dropHead ![i :: w,y,z] ![w,y,z] 1 := by
    apply atomEq;funext j;fin_cases j <;> cases y <;> cases z <;> rfl
  exact ⟨_,by omega,Runs.seq q (Runs.seq u (Runs.seq (del false _) (del true _)))⟩

def emitProduct := Code.seq consumeVertex
  (.seq (push [] [] [false]) (.seq (transfer false) dropHead))

def emitBudget (t : Triples) :=
  vertexCost t+10+(1+(2*(primeLimit (labelsNeeded t))^3+1+1))

theorem emitProduct_run (h : 0 ∉ counts t) (v : Vertex t) (a : Word) :
    ∃ k ≤ emitBudget t, Runs emitProduct ![workTable t,vertexFrame v ++ a,[]]
      ![primeOutput t,a,unary (factorProduct h (incident h v))] k := by
  let H := primeLimit (labelsNeeded t)
  have bound (js : List (EdgeId t)) : factorProduct h js ≤ H^js.length := by
    induction js with
    | nil => simp [factorProduct]
    | cons j js ih =>
      rw [List.length_cons,pow_succ',factorProduct,List.map_cons,List.prod_cons]
      exact Nat.mul_le_mul (((primeList_spec _).2 _ (assignment h j).property).2.2.2) ih
  have cap := (bound (incident h v)).trans (Nat.pow_le_pow_right
    (by unfold H primeLimit;positivity) (incident_size h v))
  obtain ⟨_,b,p⟩ := consumeVertex_run h v a
  let n := factorProduct h (incident h v)
  have q := transfer_run false n (primeOutput t) a [false]
  have del (w : Word) : Runs dropHead ![false :: primeOutput t,a,w] ![primeOutput t,a,w] 1 := by
    apply atomEq;funext i;fin_cases i <;> cases a <;> cases w <;> rfl
  exact ⟨_,by unfold emitBudget;unfold n H at *;omega,Runs.seq p
    (Runs.seq (push_run [] [] [false] _ a []) (Runs.seq q (del _)))⟩

def batchBody := Code.seq (push [] [] [false,true]) (spareLast (replayMain emitProduct))
def batchBudget (t : Triples) :=
  1+9*(9*(8*(workTable t).length+5)+3+9*(emitBudget t+(2*(primeOutput t).length+1))+2)

def encodedProduct (h : 0 ∉ counts t) (v : Vertex t) :=
  wrap [] (unary (factorProduct h (incident h v)))

theorem batchBody_run (h : 0 ∉ counts t) (v : Vertex t) (a b : Word) :
    ∃ k ≤ batchBudget t, Runs batchBody ![workTable t,vertexFrame v ++ a,b]
      ![workTable t,a,encodedProduct h v ++ b] k := by
  obtain ⟨_,d,p⟩ := emitProduct_run h v a
  obtain ⟨_,l,q⟩ := replayMain_run p rfl
  obtain ⟨_,z,u⟩ := shield_run _ b (perm_run _ flip12_inv q)
  have e (x y w : Word) : protect b (![x,y,w] ∘ flip12) ∘ flip12 =
      ![x,y,wrap b w] := by funext i;fin_cases i <;> rfl
  have g := perm_run _ flip12_inv u
  rw [e,e] at g
  have eq : encodedProduct h v ++ b = wrap b (unary (factorProduct h (incident h v))) := by
    simp [encodedProduct,wrap,List.append_assoc]
  rw [eq]
  exact ⟨_,by unfold batchBudget;omega,Runs.seq (push_run [] [] [false,true] _ _ b) g⟩

def allProducts := Code.loop (fun h => h 1 == some true) batchBody

theorem allProducts_run (h : 0 ∉ counts t) (vs : List (Vertex t)) (b : Word) :
    ∃ k ≤ vs.length*(batchBudget t+1)+1,
      Runs allProducts ![workTable t,vs.flatMap vertexFrame,b]
        ![workTable t,[],vs.reverse.flatMap (encodedProduct h) ++ b] k := by
  induction vs generalizing b with
  | nil => exact ⟨1,by simp,Runs.stop rfl⟩
  | cons v vs ih =>
    obtain ⟨_,d,p⟩ := batchBody_run h v (vs.flatMap vertexFrame) b
    obtain ⟨_,e,q⟩ := ih (encodedProduct h v ++ b)
    rw [List.length_cons,add_mul,one_mul,List.flatMap_cons,List.reverse_cons,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    exact ⟨_,by omega,Runs.more rfl p q⟩

def rawProducts := Code.seq (replayMain (.seq tableStage enumerateVertices))
  (.seq (shieldClosed prepareWork) allProducts)
def rawProductCost (t : Triples) :=
  9*(8*(dataWord t).length+5)+3+9*(tableCost t+enumCost t+(2*(productTable t).length+1))+2+
    (9*workCost t+3+((vertexOrder t).length*(batchBudget t+1)+1))

theorem rawProducts_run (h : 0 ∉ counts t) :
    ∃ k ≤ rawProductCost t, Runs rawProducts ![dataWord t,[],[]]
      ![workTable t,[],(vertexOrder t).reverse.flatMap (encodedProduct h)] k := by
  obtain ⟨_,b,p⟩ := rawVertices_run h
  obtain ⟨_,d,q⟩ := replayMain_run p rfl
  obtain ⟨_,e,z⟩ := prepareWork_run h
  obtain ⟨_,l,f⟩ := shieldClosed_run z (vertexTape t)
  obtain ⟨_,g,u⟩ := allProducts_run h (vertexOrder t) []
  rw [List.append_nil] at u
  exact ⟨_,by unfold rawProductCost;omega,Runs.seq q (Runs.seq f u)⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

theorem primeTape_bound (s : ℕ) :
    ((primeList s).flatMap unary).length ≤ s*(primeLimit s+1) := by
  have aux (xs : List ℕ) (h : ∀ p ∈ xs,p ≤ primeLimit s) :
      (xs.flatMap unary).length ≤ xs.length*(primeLimit s+1) := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      have a := h p (by simp)
      have b := ih (fun y e => h y (List.mem_cons_of_mem _ e))
      rw [List.flatMap_cons,List.length_append,List.length_cons,add_mul,one_mul]
      have l : (unary p).length = p+1 := by simp [unary]
      omega
  simpa only [primeList_length] using aux (primeList s)
    (fun p hp => ((primeList_spec s).2 p (List.mem_toFinset.mpr hp)).2.2.2)

theorem sumDegree_le (t : Triples) : (counts t).sum ≤ (degreeWord t).length := by
  have aux (xs : List ℕ) : xs.sum ≤ (xs.flatMap unary).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.sum_cons,List.flatMap_cons,List.length_append]
      have e : (unary x).length = x+1 := by simp [unary]
      omega
  have e : (counts t).flatMap unary = degreeWord t := by simp [counts,degreeWord,List.flatMap_map]
  rw [← e];exact aux _

theorem vertices_le (t : Triples) :
    (vertexOrder t).length ≤ 3*t.m*(3*(3*t.m)^3+1) := by
  have q := flatBound (List.finRange (3*t.m)) (rowVertices t) (3*(3*t.m)^3+1) (by
    intro v
    have e := flatBound (List.finRange (links t v))
      (fun j => [Sum.inr (α:=Σ u, Fin (links t u+1)) ((⟨v,j⟩ : Bridge t),false),
        Sum.inr ((⟨v,j⟩ : Bridge t),true)]) 2 (fun _ => le_rfl)
    have z : links t v ≤ (3*t.m)^3 := (Nat.sub_le _ _).trans
      ((Finset.card_filter_le t.candidates _).trans t.candidateBound)
    rw [rowVertices,List.length_append,List.length_map,List.length_finRange]
    rw [List.length_finRange] at e
    omega)
  simpa [vertexOrder] using q

def envelope (t : Triples) := ((dataWord t).length+2)^32

theorem tableEnvelope (h : 0 ∉ counts t) :
    let B := envelope t
    (workTable t).length ≤ B ∧ (productTable t).length ≤ B ∧ (primeOutput t).length ≤ B ∧
    (labelWord t).length ≤ B ∧ (degreeWord t).length ≤ B ∧ (counts t).sum ≤ B ∧
    (deck t []).length ≤ B ∧ (canonical t).length ≤ B ∧ (vertexOrder t).length ≤ B ∧
    labelsNeeded t ≤ B ∧ primeLimit (labelsNeeded t) ≤ B ∧ 3*t.m ≤ B ∧
    (dataWord t).length ≤ B := by
  let L := (dataWord t).length
  let n := 3*t.m
  let s := labelsNeeded t
  have hm := raw_size t
  have hs : s ≤ 7*n^3 := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ t.candidateBound)
  have z := primeTape_bound s
  have hg : s*(primeLimit s+1) ≤ 7*n^3*(primeLimit (7*n^3)+1) := by
    unfold primeLimit;gcongr
  have hp : primeLimit s ≤ primeLimit (7*n^3) := by unfold primeLimit;gcongr
  let F := fun x : ℕ => (7*x^3+1)*(primeLimit (7*x^3)+1) +
    10*(x*(3*x^3+1)+7*x^3+x+2+2*x^3+L+1)
  have env : F n ≤ envelope t := by
    have e : F n ≤ F (3*L) := by
      have le : n ≤ 3*L := Nat.mul_le_mul_left _ hm
      unfold F primeLimit;gcongr
    apply e.trans
    change F (3*L) ≤ (L+2)^32
    unfold F primeLimit
    ring_nf
    omega
  have eq : (deck t (dataWord t)).length = (deck t []).length + L := by
    simp [deck,flagged,L];omega
  have ew : (workTable t).length = (deck t []).length + (productTable t).length := by
    simp [workTable,deck,flagged];omega
  have ep : (primeOutput t).length = ((primeList s).flatMap unary).length +
      ((labelWord t).length+(deck t (dataWord t)).length) := by
    simp [primeOutput,h,liveOutput,s]
  have et : (productTable t).length = (degreeWord t).length+1+(s+1)+(primeOutput t).length := by
    simp [productTable,s,unary];omega
  have el : (labelWord t).length = s+1+(degreeWord t).length := by simp [labelWord,s,unary];omega
  have d := degreeWord_bound t
  have c := canonical_count t
  have k := deckSize t
  have a := vertices_le t
  have u := sumDegree_le t
  unfold F at env
  rw [add_mul (7*n^3) 1,one_mul] at env
  have aux : n*(n^3+1) ≤ n*(3*n^3+1) := by gcongr;omega
  dsimp only
  unfold n s L at *
  omega

def enumUpper (B : ℕ) :=
  3*(2*B+3*B+1)+4+1+(3*B+4*B+1)+(2*B+1)+1+(B*(rowBudget (B+B)+2)+2)
def tableUpper (B : ℕ) :=
  B+(4*B+2+(9*(B+2)^30+3)+(2*B+4*B+6))
def workUpper (B : ℕ) :=
  B+(10*B+4*B+16+(2*B+3*B+2*B+5+(9*tableUpper B+3+(4*B+2))))
def emitUpper (B : ℕ) :=
  let step := 1+(5*(B^3+1+B*(B+1))+(2*B+3+mulCost B (B^3)))
  let prod := 3*(2*B+3*B+1)+4+(4*B+3*B+6+
    (2*B+B+2+(B*(4*B+9)+3+(3*(step+2)+1))))
  6*B+17*B^3+26+loadCost B+(13*B^3+12)+1+prod+10+(1+(2*B^3+1+1))
def rawUpper (B : ℕ) :=
  let batch := 1+9*(9*(8*B+5)+3+9*(emitUpper B+(2*B+1))+2)
  9*(8*B+5)+3+9*(tableUpper B+enumUpper B+(2*B+1))+2+
    (9*workUpper B+3+(B*(batch+1)+1))

theorem rawUpper_bound (B : ℕ) : rawUpper B ≤ (B+2)^50 := by
  unfold rawUpper tableUpper enumUpper workUpper
  unfold emitUpper rowBudget tableUpper loadCost compareCost maskCost nestCost mulCost
  dsimp only
  ring_nf
  omega

theorem rawUpper_ok (h : 0 ∉ counts t) : rawProductCost t ≤ rawUpper (envelope t) := by
  obtain ⟨w,p,q,l,d,s,f,c,v,j,z,n,r⟩ := tableEnvelope h
  have m : t.m ≤ envelope t := (raw_size t).trans r
  have len : (counts t).length ≤ envelope t := by simpa [counts] using n
  have route : routeCost t.m (dataWord t).length ≤ envelope t := by
    apply (Nat.le_add_right _ _).trans (routeClock _ _ (raw_size t)) |>.trans
    exact Nat.pow_le_pow_right (by omega) (by decide : 16 ≤ 32)
  have scanB : scanCost t.m (dataWord t).length ≤ envelope t := by
    unfold routeCost preCost censusCost at route
    dsimp only at route
    omega
  have primeB : primeCost (labelsNeeded t) ≤ (envelope t+2)^30 := by
    apply (primeClock _).trans;gcongr
  have e : enumCost t ≤ enumUpper (envelope t) := by
    unfold enumCost enumUpper rowTime vertexBudget rowBudget
    gcongr
  have tb : tableCost t ≤ tableUpper (envelope t) := by
    unfold tableCost tableUpper;gcongr
  have wb : workCost t ≤ workUpper (envelope t) := by
    unfold workCost workUpper;gcongr
  have eb : emitBudget t ≤ emitUpper (envelope t) := by
    unfold emitBudget vertexCost productCost rowTime emitUpper stepCost mulCost
    unfold loadCost compareCost maskCost nestCost
    dsimp only
    gcongr
  unfold rawProductCost rawUpper batchBudget
  dsimp only
  gcongr

theorem rawProductClock (h : 0 ∉ counts t) :
    rawProductCost t ≤ ((dataWord t).length+2)^1650 := by
  apply (rawUpper_ok h).trans
  apply (rawUpper_bound _).trans
  have b : 2 ≤ envelope t := by
    have e := Nat.pow_le_pow_right (n:=(dataWord t).length+2) (by omega) (by decide : 1 ≤ 32)
    rw [pow_one] at e
    exact (show 2 ≤ (dataWord t).length+2 by omega).trans e
  have x : envelope t+2 ≤ ((dataWord t).length+2)^33 := by
    rw [pow_succ _ 32]
    apply (show envelope t+2 ≤ envelope t*2 by omega).trans
    exact Nat.mul_le_mul_left _ (by omega)
  exact (Nat.pow_le_pow_left x 50).trans (by rw [← pow_mul])

def readPairs := Code.loop (fun h => h 2 == some true)
  (.seq peel (.atom fun h => ![if h 2 == some true then true :: keep h 0 else keep h 0,[],[]]))

theorem readPairs_run (n : ℕ) (r b : Word) :
    Runs readPairs ![false :: r,[],wrap b (unary n)]
      ![unary n ++ r,[],false :: true :: b] (3*n+4) := by
  have pop (x : Bool) (a c : Word) : Runs peel ![a,[],x :: c] ![a,[],c] 1 := by
    apply atomEq;funext i;fin_cases i <;> cases a <;> rfl
  suffices aux : ∀ a : Word, Runs readPairs ![a,[],wrap b (unary n)]
      ![List.replicate n true ++ a,[],false :: true :: b] (3*n+4) by
    simpa [unary] using aux (false :: r)
  induction n with
  | zero =>
    intro a
    refine Runs.more (n:=1+1) (k:=1) rfl (Runs.seq (pop true a (false :: false :: true :: b))
      (atomEq ?_)) (Runs.stop rfl)
    funext i;fin_cases i <;> cases a <;> rfl
  | succ n ih =>
    intro a
    have e : wrap b (unary (n+1)) = true :: true :: wrap b (unary n) := by
      simp [wrap,frameAux,unary,List.replicate_succ]
    rw [e,List.replicate_succ',List.append_assoc,show 3*(n+1)+4 = 1+(1+1)+(3*n+4) by omega]
    refine Runs.more rfl (Runs.seq (pop true a _) (atomEq ?_)) (ih (true :: a))
    funext i;fin_cases i <;> cases a <;> rfl

def unpackProducts := Code.loop (fun h => (h 2).isSome)
  (.seq (push [false] [] []) (.seq readPairs (.seq peel peel)))

def productWord (h : 0 ∉ counts t) (vs : List (Vertex t)) :=
  vs.flatMap (fun v => unary (factorProduct h (incident h v)))

theorem unpackProducts_run (h : 0 ∉ counts t) (vs : List (Vertex t)) (r : Word) :
    ∃ k ≤ vs.length*(3*(primeLimit (labelsNeeded t))^3+8)+1,
      Runs unpackProducts ![r,[],vs.reverse.flatMap (encodedProduct h)]
        ![productWord h vs ++ r,[],[]] k := by
  let H := primeLimit (labelsNeeded t)
  have bound (js : List (EdgeId t)) : factorProduct h js ≤ H^js.length := by
    induction js with
    | nil => simp [factorProduct]
    | cons j js ih =>
      rw [List.length_cons,pow_succ',factorProduct,List.map_cons,List.prod_cons]
      exact Nat.mul_le_mul (((primeList_spec _).2 _ (assignment h j).property).2.2.2) ih
  induction vs using List.reverseRecOn generalizing r with
  | nil => exact ⟨1,by simp,Runs.stop rfl⟩
  | append_singleton xs v ih =>
    let n := factorProduct h (incident h v)
    let b := xs.reverse.flatMap (encodedProduct h)
    have cap : n ≤ H^3 := (bound (incident h v)).trans (Nat.pow_le_pow_right
      (by unfold H primeLimit;positivity) (incident_size h v))
    obtain ⟨_,d,p⟩ := ih (unary n ++ r)
    have del (x : Bool) (w a : Word) : Runs peel ![w,[],x :: a] ![w,[],a] 1 := by
      apply atomEq;funext i;fin_cases i <;> cases w <;> rfl
    have eq : (xs ++ [v]).reverse.flatMap (encodedProduct h) = wrap b (unary n) := by
      simp [List.reverse_append,encodedProduct,wrap,b,n,List.append_assoc]
    have nonempty : (wrap b (unary n)).head?.isSome = true := by
      cases n <;> simp [wrap,frameAux,unary,List.replicate_succ]
    rw [eq,List.length_append,List.length_singleton,add_mul,one_mul]
    simp only [productWord,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc]
    exact ⟨_,by unfold H at cap;omega,Runs.more nonempty
      (Runs.seq (push_run [false] [] [] r [] _) (Runs.seq (readPairs_run n r b)
      (Runs.seq (del false _ _) (del true _ _)))) p⟩

def productMachine := Code.seq rawProducts (.seq clearMain unpackProducts)

theorem productMachine_computed (h : 0 ∉ counts t) :
    computes (compile productMachine) 1651 (dataWord t) (productWord h (vertexOrder t)) := by
  obtain ⟨_,b,p⟩ := rawProducts_run h
  obtain ⟨_,d,q⟩ := unpackProducts_run h (vertexOrder t) []
  rw [List.append_nil] at q
  apply raw_correct (Runs.seq p (Runs.seq (clearMain_run _ _ _) q))
  obtain ⟨w,_,_,_,_,_,_,_,v,_,z,_,_⟩ := tableEnvelope h
  let B := envelope t
  have aux : 2*(workTable t).length+1+((vertexOrder t).length*
      (3*(primeLimit (labelsNeeded t))^3+8)+1) ≤ 2*B+1+(B*(3*B^3+8)+1) := by gcongr
  have small : 2*B+1+(B*(3*B^3+8)+1) ≤ B^50 := by
    have e : 2 ≤ B := by
      unfold B envelope
      exact (show 2 ≤ ((dataWord t).length+2)^1 by simp).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le e
    rw [hx];ring_nf;omega
  have last : B^50 ≤ ((dataWord t).length+2)^1650 := by
    have le : B ≤ ((dataWord t).length+2)^33 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 32 ≤ 33)
    exact (Nat.pow_le_pow_left le 50).trans (by rw [← pow_mul])
  have t1 := b.trans (rawProductClock h)
  have t2 := aux.trans (small.trans last)
  rw [pow_succ _ 1650]
  apply le_trans _ (Nat.mul_le_mul_left _ (show 2 ≤ (dataWord t).length+2 by omega))
  omega

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
open Finset

def prior (ws : List ℕ) (j : ℕ) := (ws.map fun x => if j ∣ x then x else 0).sum
def allowed (ds ws : List ℕ) (F a : ℕ) : Bool :=
  decide (a % 3 = 1) && ds.all fun p =>
    if p ∣ F then true else
      decide (¬ p ∣ a) && ds.all fun j => decide (j ∣ F → ¬ p ∣ a + prior ws j)

def pickWeight (ds ws : List ℕ) (F : ℕ) :=
  let ts := List.range (12*ds.length+3)
  F * ((ts.find? fun k => allowed ds ws F (F*k)).getD 0)

def runWeights (ds : List ℕ) : List ℕ → List ℕ
  | [] => []
  | F :: fs => let ws := runWeights ds fs; pickWeight ds ws F :: ws


theorem multExists {D J : Finset ℕ} {H : ℕ}
    (pr : ∀ p ∈ D, Nat.Prime p ∧ 3 < p ∧ 4*D.card < p ∧ p ≤ H)
    (sub : J ⊆ D) (small : J.card ≤ 3) (old : ℕ → ℕ) :
    let F := ∏ j ∈ J,j
    ∃ k ≤ 12*D.card+2, F*k % 3 = 1 ∧
      ∀ p ∈ D, p ∉ J → ¬ p ∣ F*k ∧ ∀ j ∈ J, ¬ p ∣ F*k + old j := by
  let F := ∏ j ∈ J,j
  have prime (j) (hj : j ∈ J) := (pr j (sub hj)).1
  have no : ¬3 ∣ F := avoidProd 3 Nat.prime_three J prime
    (fun h => (lt_irrefl 3) (pr 3 (sub h)).2.1)
  obtain ⟨c,hc,modc⟩ : ∃ c : ℕ, c ≤ 2 ∧ F*c % 3 = 1 := by
    by_cases h : F%3 = 1
    · exact ⟨1,by decide,by simpa using h⟩
    exact ⟨2,by decide,by omega⟩
  let checks := (D \ J) ×ˢ (insert 0 (J.image old))
  let bad := fun q : ℕ × ℕ =>
    (range (4*D.card+1)).filter fun t => q.1 ∣ F*(c+3*t)+q.2
  have bound (q) (hq : q ∈ checks) : (bad q).card ≤ 1 := by
    obtain ⟨hd,hj⟩ := mem_sdiff.mp (mem_product.mp hq).1
    obtain ⟨p,g,b,_⟩ := pr _ hd
    exact oneBad p b g (avoidProd _ p J prime hj)
  have size : checks.card ≤ 4*D.card := by
    unfold checks
    rw [card_product,mul_comm]
    apply Nat.mul_le_mul _ (card_le_card sdiff_subset)
    have a := card_insert_le 0 (J.image old)
    have b : (J.image old).card ≤ J.card := card_image_le
    omega
  have room : (checks.biUnion bad).card < (range (4*D.card+1)).card := by
    rw [card_range]
    have h := card_biUnion_le.trans (sum_le_sum bound)
    simp only [sum_const,smul_eq_mul,mul_one] at h
    omega
  obtain ⟨t,ht,ok⟩ := exists_mem_notMem_of_card_lt_card room
  have good (p) (hp : p ∈ D) (nj : p ∉ J) (z) (hz : z ∈ insert 0 (J.image old)) :
      ¬ p ∣ F*(c+3*t)+z := fun h => ok (mem_biUnion.mpr
        ⟨(p,z),mem_product.mpr ⟨mem_sdiff.mpr ⟨hp,nj⟩,hz⟩,mem_filter.mpr ⟨ht,h⟩⟩)
  have := mem_range.mp ht
  refine ⟨c+3*t,by omega,?_,?_⟩
  · rw [mul_add,← mul_assoc,mul_comm F 3,mul_assoc,Nat.add_mul_mod_self_left]
    exact modc
  intro p hp nj
  exact ⟨by simpa using good p hp nj 0 (mem_insert_self _ _),
    fun j hj => good p hp nj _ (mem_insert_of_mem (mem_image_of_mem old hj))⟩

theorem pickWeight_spec (ds ws : List ℕ) (nd : ds.Nodup) {J : Finset ℕ} {H : ℕ}
    (pos : 0 < H)
    (pr : ∀ p ∈ ds.toFinset, Nat.Prime p ∧ 3 < p ∧ 4*ds.toFinset.card < p ∧ p ≤ H)
    (sub : J ⊆ ds.toFinset) (small : J.card ≤ 3) :
    let a := pickWeight ds ws (∏ j ∈ J,j)
    a % 3 = 1 ∧ a ≤ H^3*(2+12*ds.toFinset.card) ∧
    (∀ p ∈ J,p ∣ a) ∧
    ∀ p ∈ ds.toFinset,p ∉ J → ¬ p ∣ a ∧ ∀ j ∈ J, ¬ p ∣ a + prior ws j := by
  let F := ∏ j ∈ J,j
  have iffD (p : ℕ) (hp : p ∈ ds) : p ∣ F ↔ p ∈ J := by
    refine ⟨fun d => ?_,fun e => dvd_prod_of_mem (fun i => i) e⟩
    by_contra e
    exact avoidProd p (pr p (List.mem_toFinset.mpr hp)).1 J
      (fun j hj => (pr j (sub hj)).1) e d
  have card := List.toFinset_card_of_nodup nd
  obtain ⟨k,hk,md,ok⟩ := multExists pr sub small (prior ws)
  let test := fun i => allowed ds ws F (F*i)
  have yes : test k = true := by
    simp only [test,allowed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨md,?_⟩
    intro p hp
    split
    · rfl
    · rename_i hn
      obtain ⟨a,b⟩ := ok p (List.mem_toFinset.mpr hp) (mt (iffD p hp).mpr hn)
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
      exact ⟨a,fun j hj d => b j ((iffD j hj).mp d)⟩
  cases e : (List.range (12*ds.length+3)).find? test with
  | none => exact (List.find?_eq_none.mp e k (List.mem_range.mpr (by omega)) yes).elim
  | some i =>
    have hit := List.find?_some e
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some e)
    simp only [test,allowed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hit
    have eq : pickWeight ds ws F = F*i := by unfold pickWeight;change F * ((List.range _).find? test).getD 0 = _;rw [e];rfl
    change pickWeight ds ws F % 3 = 1 ∧ _
    rw [eq]
    refine ⟨hit.1,?_,fun p hp => dvd_mul_of_dvd_left (dvd_prod_of_mem (fun j => j) hp) _,?_⟩
    · apply Nat.mul_le_mul _ (by omega)
      have z := prod_le_prod (s:=J) fun j hj => (pr j (sub hj)).2.2.2
      rw [prod_const] at z
      exact z.trans (Nat.pow_le_pow_right pos small)
    · intro p hp hn
      have y := hit.2 p (List.mem_toFinset.mp hp)
      rw [ite_eq_right (mt (iffD p (List.mem_toFinset.mp hp)).mp hn)] at y
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at y
      exact ⟨y.1,fun j hj => y.2 j (List.mem_toFinset.mp (sub hj)) ((iffD j (List.mem_toFinset.mp (sub hj))).mpr hj)⟩

variable {V : Type} [DecidableEq V]
def factorAt (ds : List ℕ) (E : ℕ → Finset V) (v : V) :=
  ∏ j ∈ ds.toFinset.filter (fun j => v ∈ E j), j

theorem deterministicWeights (ds : List ℕ) (nd : ds.Nodup) (E : ℕ → Finset V) {H : ℕ} (pos : 0 < H)
    (pr : ∀ p ∈ ds.toFinset, Nat.Prime p ∧ 3 < p ∧ 4*ds.toFinset.card < p ∧ p ≤ H)
    (diff : ∀ j ∈ ds.toFinset, ∀ p ∈ ds.toFinset, j ≠ p → ∃ v ∈ E j, v ∉ E p)
    (degree : ∀ v, (ds.toFinset.filter fun j => v ∈ E j).card ≤ 3)
    (vs : List V) (nv : vs.Nodup) :
    let S := vs.toFinset
    let ws := runWeights ds (vs.map (factorAt ds E))
    ∃ w : V → ℕ, vs.map w = ws ∧ (∀ j ∈ ds.toFinset, prior ws j = mass E w j) ∧ (∀ v ∉ S,w v = 0) ∧
      (∀ v ∈ S, w v % 3 = 1 ∧ w v ≤ H^3*(2+12*ds.toFinset.card) ∧
        ∀ p ∈ ds.toFinset, p ∣ w v ↔ v ∈ E p) ∧
      ∀ j ∈ ds.toFinset, ∀ p ∈ ds.toFinset, j ≠ p → (∀ v ∈ E j, v ∉ E p → v ∈ S) →
        ¬ p ∣ mass E w j := by
  induction vs with
  | nil =>
    refine ⟨fun _ => 0,by simp [runWeights],by simp [runWeights,prior,mass],by simp,by simp,?_⟩
    intro j hj p hp ne done
    obtain ⟨v,a,b⟩ := diff j hj p hp ne
    exact (notMem_empty v (done v a b)).elim
  | cons v vs ih =>
    let S := vs.toFinset
    let ws := runWeights ds (vs.map (factorAt ds E))
    have no : v ∉ S := by simpa [S] using (List.nodup_cons.mp nv).1
    obtain ⟨w,mapped,acc,zero,valid,old⟩ := ih (List.nodup_cons.mp nv).2
    let J := ds.toFinset.filter fun j => v ∈ E j
    let a := pickWeight ds ws (factorAt ds E v)
    obtain ⟨moda,small,yes,avoid⟩ := pickWeight_spec ds ws nd pos pr
      (show J ⊆ ds.toFinset from filter_subset _ _) (degree v)
    let u := fun i => (if i = v then a else 0) + w i
    have same (i) (h : i ≠ v) : u i = w i := by simp [u,h]
    have step (j : ℕ) : mass E u j = (if v ∈ E j then a else 0) + mass E w j := by
      simp only [mass,u,sum_add_distrib,sum_ite_eq']
    simp only [List.toFinset_cons,List.map_cons,runWeights]
    refine ⟨u,?_,?_,?_,?_,?_⟩
    · rw [show u v = a by simp [u,zero v no]]
      congr 1
      rw [← mapped]
      exact List.map_congr_left fun i hi => same i (by
        intro e;subst i;exact no (List.mem_toFinset.mpr hi))
    · intro j hj
      rw [step]
      change prior (a :: ws) j = _
      have div : j ∣ a ↔ v ∈ E j := by
        refine ⟨fun d => ?_,fun e => yes j (mem_filter.mpr ⟨hj,e⟩)⟩
        by_contra m
        exact (avoid j hj (fun z => m (mem_filter.mp z).2)).1 d
      have ac : prior ws j = mass E w j := acc j hj
      rw [← ac]
      simp [prior,div]
    · intro i h
      simp only [mem_insert,not_or] at h
      rw [same i h.1,zero i h.2]
    · intro i hi
      rcases mem_insert.mp hi with rfl|hs
      · have h : u i = a := by simp [u,zero i no]
        rw [h]
        refine ⟨moda,small,?_⟩
        intro p hp
        exact ⟨fun d => by
          by_contra m
          exact (avoid p hp (fun z => m (mem_filter.mp z).2)).1 d,
          fun t => yes p (mem_filter.mpr ⟨hp,t⟩)⟩
      rw [same i (by rintro rfl;contradiction)]
      exact valid i hs
    intro j hj p hp ne done
    rw [step]
    by_cases aE : v ∈ E j ∧ v ∉ E p
    · simp only [aE.1,↓reduceIte]
      rw [← acc j hj]
      exact (avoid p hp (fun z => aE.2 (mem_filter.mp z).2)).2 j (mem_filter.mpr ⟨hj,aE.1⟩)
    have prev := old j hj p hp ne (fun i h ni =>
      (mem_insert.mp (done i h ni)).resolve_left (by rintro rfl;exact aE ⟨h,ni⟩))
    by_cases t : v ∈ E j
    · simp only [t,↓reduceIte]
      have dv := yes p (mem_filter.mpr ⟨hp,by by_contra z;exact aE ⟨t,z⟩⟩)
      exact fun d => prev ((Nat.dvd_add_iff_right dv).mpr d)
    simpa [t] using prev


theorem deterministicLabelling [Fintype V] (ds : List ℕ) (nd : ds.Nodup) (E : ℕ → Finset V)
    {H : ℕ} (pos : 0 < H) (vs : List V) (nv : vs.Nodup) (allV : vs.toFinset = univ)
    (total : 3 ∣ Fintype.card V) :
    let D := ds.toFinset
    (∀ p ∈ D, Nat.Prime p ∧ 3 < p ∧ 4*D.card < p ∧ p ≤ H) →
    (∀ j ∈ D,(E j).card = 3) → Set.InjOn E (D : Set ℕ) →
    (∀ v,(D.filter fun j => v ∈ E j).card ≤ 3) →
    ∃ w : V → ℕ, vs.map w = runWeights ds (vs.map (factorAt ds E)) ∧
      (∀ v,w v ≤ H^3*(2+12*D.card)) ∧ Labelling D E w := by
  intro D pr triples distinct degree
  have diff (j) (hj : j ∈ D) (p) (hp : p ∈ D) (ne : j ≠ p) : ∃ v ∈ E j, v ∉ E p := by
    by_contra! sub
    exact ne (distinct hj hp (eq_of_subset_of_card_le (fun i hi => sub i hi)
      (by rw [triples p hp,triples j hj])))
  obtain ⟨w,eq,_,_,info,ok⟩ := deterministicWeights ds nd E pos pr diff degree vs nv
  rw [allV] at info ok
  have vinfo (v) := info v (mem_univ _)
  have sum3 (S : Finset V) (h : 3 ∣ S.card) : 3 ∣ ∑ v ∈ S,w v := by
    apply Nat.dvd_of_mod_eq_zero
    rw [sum_nat_mod]
    simp only [show ∀ i,w i % 3 = 1 from fun i => (vinfo i).1,sum_const,smul_eq_mul,
      mul_one,Nat.mod_eq_zero_of_dvd h]
  refine ⟨w,eq,fun v => (vinfo v).2.1,⟨fun v => by have := (vinfo v).1;omega,
    fun v d => by have := Nat.mod_eq_zero_of_dvd d;have := (vinfo v).1;omega,
    fun v => (vinfo v).2.2,?_,sum3 univ (by rwa [card_univ])⟩⟩
  intro j hj
  refine ⟨sum3 (E j) (by rw [triples j hj]),?_⟩
  intro p hp
  constructor
  · intro d
    by_contra ne
    exact ok j hj p hp (Ne.symm ne) (fun i _ _ => mem_univ i) d
  rintro rfl
  exact Finset.dvd_sum fun i hi => ((vinfo i).2.2 p hp).mpr hi

variable {t : Triples}
def deterministicList (h : 0 ∉ counts t) :=
  runWeights (primeList (labelsNeeded t))
    ((vertexOrder t).map fun v => factorProduct h (incident h v))

theorem deterministicList_spec (h : 0 ∉ counts t) :
    let D := (primeList (labelsNeeded t)).toFinset
    ∃ E : ℕ → Finset (Vertex t), (∀ j, E (assignment h j).val = expanded h j) ∧
      ∃ w : Vertex t → ℕ, (vertexOrder t).map w = deterministicList h ∧
        (∀ v,w v ≤ (primeLimit D.card)^3*(2+12*D.card)) ∧ Labelling D E w := by
  let ds := primeList (labelsNeeded t)
  let D := ds.toFinset
  obtain ⟨E,ag,_⟩ := orderedReduction h
  have repr (p : ℕ) (hp : p ∈ D) : ∃ j, (assignment h j).val = p :=
    ⟨(assignment h).symm ⟨p,hp⟩,by simp⟩
  obtain ⟨tri,inj,_⟩ := expanded_facts h
  have sz (p) (hp : p ∈ D) : (E p).card = 3 := by
    obtain ⟨j,rfl⟩ := repr p hp
    rw [ag];exact tri j
  have distinct : Set.InjOn E (D : Set ℕ) := by
    intro p hp q hq e
    obtain ⟨i,rfl⟩ := repr p hp
    obtain ⟨j,rfl⟩ := repr q hq
    rw [ag,ag] at e
    rw [inj e]
  let f := fun j => (assignment h j).val
  have sub (v : Vertex t) :
      D.filter (fun p => v ∈ E p) = ((incident h v).map f).toFinset := by
    ext p
    simp only [mem_filter,List.mem_toFinset,List.mem_map,incident,List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hp,hv⟩
      obtain ⟨j,rfl⟩ := repr p hp
      rw [ag] at hv
      exact ⟨j,⟨edge_mem j,hv⟩,rfl⟩
    · rintro ⟨j,⟨_,hv⟩,rfl⟩
      exact ⟨(assignment h j).property,by unfold f;rw [ag];exact hv⟩
  have nd (v : Vertex t) : ((incident h v).map f).Nodup :=
    ((edgeOrder_nd t).filter _).map (fun _ _ e => (assignment h).injective (Subtype.ext e))
  have deg (v : Vertex t) : (D.filter fun p => v ∈ E p).card ≤ 3 := by
    rw [sub,List.toFinset_card_of_nodup (nd v),List.length_map]
    exact incident_size h v
  have eq : factorAt ds E = fun v => factorProduct h (incident h v) := by
    funext v
    unfold factorAt
    rw [sub,List.prod_toFinset _ (nd v)]
    simp [factorProduct,f,Function.comp_def]
  have dv : 3 ∣ Fintype.card (Vertex t) := by
    unfold Vertex Bridge
    rw [Expansion.expandedCard,Fintype.card_fin]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  have av : (vertexOrder t).toFinset = univ := by ext v;simp [vertexOrder_mem]
  have dn : ds.Nodup := (primeList_sorted _).imp (fun z => ne_of_lt z)
  obtain ⟨c,pr⟩ := primeList_spec (labelsNeeded t)
  have pr' : ∀ p ∈ D, Nat.Prime p ∧ 3 < p ∧ 4*D.card < p ∧ p ≤ primeLimit D.card := by
    unfold D ds;rw [c];exact pr
  obtain ⟨w,ew,b,l⟩ := deterministicLabelling ds dn E (by unfold primeLimit;positivity)
    (vertexOrder t) (vertexOrder_nd t) av dv pr' sz distinct deg
  rw [eq] at ew
  exact ⟨E,ag,w,ew,b,l⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def blankMiss := Code.loop (fun h => h 0 == some true)
  (.seq dropHead (.seq discard (push [false,false] [] [])))
def postWeight := Code.seq blankMiss (.seq dropHead (.seq (permCode flip01 (marks false)) dropHead))

theorem postWeight_run (x d : ℕ) (r a : Word) :
    ∃ k ≤ 3*x+9, Runs postWeight ![decide (x%d ≠ 0) :: (unary x ++ r),a,[]]
      ![r,List.replicate (if d ∣ x then x else 0) true ++ a,[]] k := by
  let y := if d ∣ x then x else 0
  have p : ∃ k ≤ 3*x+6, Runs blankMiss ![decide (x%d ≠ 0) :: (unary x ++ r),a,[]]
      ![false :: (unary y ++ r),a,[]] k ∧ k+2*y ≤ 3*x+6 := by
    by_cases e : d ∣ x
    · simp only [y,e,ite_true,Nat.mod_eq_zero_of_dvd e,ne_eq,not_true_eq_false,decide_false]
      exact ⟨1,by omega,Runs.stop rfl,by omega⟩
    · have ne : x%d ≠ 0 := mt Nat.dvd_of_mod_eq_zero e
      simp only [y,e,ite_false,decide_eq_true ne]
      obtain ⟨_,b,q⟩ := discard_run x r a
      exact ⟨_,by omega,Runs.more rfl (Runs.seq (drop_run true _ _) (Runs.seq q
        (push_run [false,false] [] [] r a []))) (Runs.stop rfl),by omega⟩
  obtain ⟨_,_,q,z⟩ := p
  have sw (u v : Word) : ![u,v,([] : Word)] ∘ flip01 = ![v,u,[]] := by funext i;fin_cases i <;> rfl
  have m := perm_run _ flip01_inv (marks_run false y a r [])
  simp only [Bool.false_eq_true,ite_false,sw] at m
  exact ⟨_,by omega,Runs.seq q (Runs.seq (drop_run false _ _) (Runs.seq m (drop_run false _ _)))⟩

def addWeight := Code.seq (fetch 2) (.seq duplicate (.seq nondivisor postWeight))
theorem addWeight_run (x i d : ℕ) (hd : 0 < d) (r a : Word) :
    let w := unary i ++ (unary d ++ r)
    ∃ k ≤ 20*x+4*i+6*d+35, Runs addWeight ![unary x ++ w,a,[]]
      ![w,List.replicate (if d ∣ x then x else 0) true ++ a,[]] k := by
  let w := unary i ++ (unary d ++ r)
  have f := fetch_run [x,i] d r a
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
    List.length_cons,List.length_nil,List.length_append] at f
  obtain ⟨_,b,p⟩ := nondivisor_run x d hd (unary x ++ w) a
  obtain ⟨_,c,q⟩ := postWeight_run x d w a
  have lx : (unary x).length = x+1 := by simp [unary]
  have li : (unary i).length = i+1 := by simp [unary]
  exact ⟨_,by omega,Runs.seq f (Runs.seq (duplicate_run x w _) (Runs.seq p q))⟩

def indexedField (n : ℕ) := Code.seq (fetch 0)
  (.seq (push [] (List.replicate (n+1) true) []) (.seq lookup raiseField))

theorem indexedField_run (xs ws : List ℕ) (i : ℕ) (hi : i < ws.length) (r a : Word) :
    let w := unary i ++ (xs.flatMap unary ++ (ws.flatMap unary ++ r))
    ∃ k ≤ 10*i+4*(xs.flatMap unary).length+6*(ws.flatMap unary).length+xs.length+16,
      Runs (indexedField xs.length) ![w,a,[]] ![unary ws[i] ++ w,a,[]] k := by
  let pre := i :: (xs ++ ws.take i)
  let tail := (ws.drop (i+1)).flatMap unary ++ r
  let w := unary i ++ (xs.flatMap unary ++ (ws.flatMap unary ++ r))
  have split : ws.take i ++ ws[i] :: ws.drop (i+1) = ws := by
    have e := List.take_append_drop (i+1) ws
    rw [List.take_succ_eq_append_getElem hi,List.append_assoc] at e
    exact e
  have u : (ws.take i).flatMap unary ++ (unary ws[i] ++ (ws.drop (i+1)).flatMap unary) =
      ws.flatMap unary := by
    rw [← List.flatMap_cons,← List.flatMap_append,split]
  have l := congrArg List.length u
  simp only [List.length_append] at l
  have e : pre.flatMap unary ++ (unary ws[i] ++ tail) = w := by
    unfold pre tail w
    rw [List.flatMap_cons,List.flatMap_append,List.append_assoc,List.append_assoc,
      ← List.append_assoc (unary ws[i]),← List.append_assoc ((ws.take i).flatMap unary),u]
  have n : pre.length = xs.length+1+i := by
    simp [pre,Nat.min_eq_left hi.le];omega
  have eq : unary pre.length ++ a = List.replicate (xs.length+1) true ++ (unary i ++ a) := by
    simp only [n,unary,List.replicate_add,List.append_assoc]
  have p := lookup_run pre ws[i] tail a
  rw [e,eq] at p
  have f := fetch_run [] i (xs.flatMap unary ++ (ws.flatMap unary ++ r)) a
  have m : (pre.flatMap unary).length = i+1+((xs.flatMap unary).length+((ws.take i).flatMap unary).length) := by
    simp [pre,unary,List.flatMap_append];omega
  have li : (unary ws[i]).length = ws[i]+1 := by simp [unary]
  exact ⟨_,by simp only [List.flatMap_nil,List.length_nil];omega,Runs.seq f
    (Runs.seq (push_run [] (List.replicate (xs.length+1) true) [] w _ [])
    (Runs.seq p (raiseField_run _ _ _)))⟩

def priorScan := Code.seq (push [] [false] []) (down (.seq (indexedField 1) addWeight))
def priorBudget (ws : List ℕ) (d : ℕ) :=
  ws.length*(14*ws.length+10*d+26*(ws.flatMap unary).length+58)+3

theorem priorScan_run (ws : List ℕ) (d : ℕ) (hd : 0 < d) (r a : Word) :
    let w := unary d ++ (ws.flatMap unary ++ r)
    ∃ k ≤ priorBudget ws d, Runs priorScan ![unary ws.length ++ w,a,[]]
      ![w,unary (prior ws d) ++ a,[]] k := by
  let w := unary d ++ (ws.flatMap unary ++ r)
  let emit := fun x : ℕ => List.replicate (if d ∣ x then x else 0) true
  let get := fun i : ℕ => ws[i]?.getD 0
  have eq : (List.range ws.length).map get = ws := by
    apply List.ext_getElem
    · simp
    · intro i _ hi;simp [get,hi]
  have acc (l : List ℕ) : l.flatMap emit = List.replicate (prior l d) true := by
    induction l with
    | nil => simp [prior]
    | cons x l ih =>
      rw [List.flatMap_cons,ih,show prior (x :: l) d = (if d ∣ x then x else 0)+prior l d by simp [prior],
        List.replicate_add]
  have e : (List.range ws.length).flatMap (emit ∘ get) ++ false :: a = unary (prior ws d) ++ a := by
    unfold Function.comp;rw [← List.flatMap_map get emit,eq,acc];simp [unary]
  obtain ⟨_,b,p⟩ := down_run (.seq (indexedField 1) addWeight) ws.length
    (14*ws.length+10*d+26*(ws.flatMap unary).length+56) w (emit ∘ get) (by
      intro i hi y
      obtain ⟨_,l,u⟩ := indexedField_run [d] ws i hi r y
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,List.length_nil] at l u
      obtain ⟨_,m,v⟩ := addWeight_run ws[i] i d hd (ws.flatMap unary ++ r) y
      have z : ws[i] ≤ (ws.flatMap unary).length := by
        rw [List.length_flatMap]
        have h := List.single_le_sum (l:=ws.map (fun x => (unary x).length))
          (by intro x _;exact Nat.zero_le _) _ (List.mem_map_of_mem (f:=fun x => (unary x).length) (List.getElem_mem hi))
        exact le_trans (by simp [unary]) h
      have ld : (unary d).length = d+1 := by simp [unary]
      rw [Function.comp_apply,show get i = ws[i] by simp [get,hi]]
      exact ⟨_,by omega,Runs.seq u v⟩) (false :: a)
  rw [e] at p
  exact ⟨_,by unfold priorBudget;rw [Nat.add_assoc _ 56 2,show (56:ℕ)+2=58 by decide] at b;omega,Runs.seq (push_run [] [false] [] _ a []) p⟩

def checkMass := Code.seq priorScan (.seq raiseField
  (.seq (marks false) (.seq popOne nondivisor)))

theorem checkMass_run (ws : List ℕ) (j p x : ℕ) (hj : 0 < j) (hp : 0 < p)
    (r a : Word) :
    let w := unary j ++ (ws.flatMap unary ++ r)
    ∃ k ≤ priorBudget ws j + 9*(x+prior ws j)+2*p+11,
      Runs checkMass ![unary ws.length ++ w,unary x ++ (unary p ++ a),[]]
        ![decide (¬ p ∣ x + prior ws j) :: w,a,[]] k := by
  let w := unary j ++ (ws.flatMap unary ++ r)
  let z := prior ws j
  obtain ⟨_,b,q⟩ := priorScan_run ws j hj r (unary x ++ (unary p ++ a))
  have u := marks_run false x (unary z ++ w) (unary p ++ a) []
  have e : List.replicate x true ++ (unary z ++ w) = unary (x+z) ++ w := by
    simp only [unary,List.replicate_add,List.append_assoc]
  simp only [Bool.false_eq_true,ite_false,e] at u
  obtain ⟨_,d,f⟩ := nondivisor_run (x+z) p hp w a
  have eq : (x+z)%p ≠ 0 ↔ ¬ p ∣ x+z := not_congr Nat.dvd_iff_mod_eq_zero.symm
  rw [show decide ((x+z)%p ≠ 0) = decide (¬ p ∣ x+z) by simp only [eq]] at f
  exact ⟨_,by unfold z at *;omega,Runs.seq q (Runs.seq (raiseField_run z w _)
    (Runs.seq u (Runs.seq (popOne_run _ _) f)))⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def grab : List ℕ → Code
  | [] => .atom keep
  | i :: is => .seq (grab is) (fetch i)

theorem grab_run (ns : List ℕ) (w : Word) (a : Word) (is : List ℕ)
    (ok : ∀ i ∈ is, i < ns.length) :
    ∃ k ≤ is.length*(5*(ns.flatMap unary).length+4)+1,
      Runs (grab is) ![ns.flatMap unary ++ w,a,[]]
        ![ns.flatMap unary ++ w,(is.map (fun i => ns[i]?.getD 0)).flatMap unary ++ a,[]] k := by
  induction is with
  | nil => exact ⟨1,by simp,atomEq (unchanged _)⟩
  | cons i is ih =>
    obtain ⟨_,b,p⟩ := ih (fun j h => ok _ (List.mem_cons_of_mem _ h))
    have hi := ok i (by simp)
    let pre := ns.take i
    let tail := ns.drop (i+1)
    have e : pre ++ ns[i] :: tail = ns := by
      have u := List.take_append_drop (i+1) ns
      rw [List.take_succ_eq_append_getElem hi,List.append_assoc] at u
      exact u
    have l : pre.length = i := by simp [pre,Nat.min_eq_left hi.le]
    have eq : pre.flatMap unary ++ (unary ns[i] ++ tail.flatMap unary) = ns.flatMap unary := by
      rw [← List.flatMap_cons,← List.flatMap_append,e]
    have len := congrArg List.length eq
    rw [List.length_append,List.length_append,show (unary ns[i]).length = ns[i]+1 by simp [unary]] at len
    have bound : pre.length ≤ (pre.flatMap unary).length := by simp [unary]
    let y := (is.map (fun j => ns[j]?.getD 0)).flatMap unary ++ a
    have q := fetch_run pre ns[i] (tail.flatMap unary ++ w) y
    rw [← List.append_assoc (unary ns[i]),← List.append_assoc (pre.flatMap unary),eq,l] at q
    rw [List.map_cons,List.flatMap_cons,List.append_assoc,List.length_cons,add_mul,one_mul,
      show ns[i]?.getD 0 = ns[i] by simp [hi]]
    exact ⟨_,by omega,Runs.seq p q⟩

def clearFields : ℕ → Code
  | 0 => .atom keep
  | n+1 => .seq discard (clearFields n)

theorem clearFields_run (ns : List ℕ) (r a : Word) :
    ∃ k ≤ 3*(ns.flatMap unary).length+1, Runs (clearFields ns.length)
      ![ns.flatMap unary ++ r,a,[]] ![r,a,[]] k := by
  induction ns with
  | nil => exact ⟨1,by simp,atomEq (unchanged _)⟩
  | cons n ns ih =>
    obtain ⟨_,b,p⟩ := ih
    obtain ⟨_,d,q⟩ := discard_run n (ns.flatMap unary ++ r) a
    rw [List.flatMap_cons,List.append_assoc,List.length_append,List.length_cons]
    have : (unary n).length = n+1 := by simp [unary]
    exact ⟨_,by omega,Runs.seq q p⟩

def passBit := Code.atom fun h => ![[],keep h 0 ++ keep h 1,[]]
theorem passBit_run (b : Bool) (r a : Word) :
    Runs passBit ![b :: r,a,[]] ![r,b :: a,[]] 1 := by
  apply atomEq;funext i;fin_cases i <;> cases a <;> rfl

def conditionalMass := Code.seq (grab [3,0]) (.seq raiseField (.seq nondivisor (.seq passBit
  (.seq (grab [0,6,4,2]) (.seq (clearFields 7) (.seq raiseField (.seq raiseField
    (.seq checkMass mergeBit))))))))

def pairFields (j i p F x s n : ℕ) := [j,i,p,F,x,s,n]
def pairLimit (j i p F x s : ℕ) (ws : List ℕ) :=
  50*((pairFields j i p F x s ws.length).flatMap unary).length+60+
    priorBudget ws j+9*(x+prior ws j)+2*p+11

theorem conditionalMass_run (ws : List ℕ) (j i p F x s : ℕ) (hj : 0 < j) (hp : 0 < p)
    (r a : Word) :
    let ns := pairFields j i p F x s ws.length
    let w := ws.flatMap unary ++ r
    ∃ k ≤ pairLimit j i p F x s ws, Runs conditionalMass ![ns.flatMap unary ++ w,a,[]]
      ![unary j ++ w,decide (j ∣ F → ¬ p ∣ x + prior ws j) :: a,[]] k := by
  let ns := pairFields j i p F x s ws.length
  let w := ws.flatMap unary ++ r
  let l := ns.flatMap unary ++ w
  let b := decide (F%j ≠ 0)
  obtain ⟨_,g,u⟩ := grab_run ns w a [3,0] (by simp [ns,pairFields])
  obtain ⟨_,d,v⟩ := nondivisor_run F j hj l a
  obtain ⟨_,m,y⟩ := grab_run ns w (b :: a) [0,6,4,2] (by simp [ns,pairFields])
  obtain ⟨_,z,q⟩ := clearFields_run ns w
    (unary j ++ (unary ws.length ++ (unary x ++ (unary p ++ b :: a))))
  obtain ⟨_,t,e⟩ := checkMass_run ws j p x hj hp r (b :: a)
  have eq : decide (j ∣ F → ¬ p ∣ x + prior ws j) =
      (decide (¬ p ∣ x + prior ws j) || b) := by
    apply Bool.eq_iff_iff.mpr
    simp [b,Nat.dvd_iff_mod_eq_zero];tauto
  dsimp only
  rw [eq]
  have len : (ns.flatMap unary).length = j+i+p+F+x+s+ws.length+7 := by
    simp [ns,pairFields,unary];omega
  have eu : ([3,0].map (fun k : ℕ => ns[k]?.getD 0)).flatMap unary ++ a = unary F ++ (unary j ++ a) := by simp [ns,pairFields,List.append_assoc]
  have ey : ([0,6,4,2].map (fun k : ℕ => ns[k]?.getD 0)).flatMap unary ++ (b :: a) = unary j ++ (unary ws.length ++ (unary x ++ (unary p ++ b :: a))) := by simp [ns,pairFields,List.append_assoc]
  rw [eu] at u
  rw [ey] at y
  refine ⟨_,?_,Runs.seq u (Runs.seq (raiseField_run F l (unary j ++ a))
    (Runs.seq v (Runs.seq (passBit_run b l a) (Runs.seq y (Runs.seq q
      (Runs.seq (raiseField_run j w _) (Runs.seq (raiseField_run ws.length _ _)
        (Runs.seq e (merge_run _ _ _ _)))))))))⟩
  simp only [List.length_cons,List.length_nil] at g m
  unfold pairLimit
  unfold ns at *
  omega
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def labelAt (k : ℕ) := Code.seq (grab [k+1,0]) (.seq raiseField
  (.seq (marks false) (.seq popOne (.seq (push [] (unary (k+2)) [])
    (.seq readField (.seq lookup raiseField))))))

def labelInput (i : ℕ) (xs ws ds : List ℕ) (r : Word) :=
  (i :: xs ++ [ws.length]).flatMap unary ++ (ws.flatMap unary ++ (ds.flatMap unary ++ r))

theorem labelAt_run (xs ws ds : List ℕ) (i : ℕ) (hi : i < ds.length) (r a : Word) :
    let w := labelInput i xs ws ds r
    ∃ k ≤ 40*w.length+30, Runs (labelAt xs.length) ![w,a,[]]
      ![unary ds[i] ++ w,a,[]] k := by
  let ns := i :: xs ++ [ws.length]
  let tail := ws.flatMap unary ++ (ds.flatMap unary ++ r)
  let w := ns.flatMap unary ++ tail
  have size : ns.length = xs.length+2 := by simp [ns]
  obtain ⟨_,g,p⟩ := grab_run ns tail a [xs.length+1,0] (by simp [size])
  have eg : ([xs.length+1,0].map (fun k => ns[k]?.getD 0)).flatMap unary ++ a =
      unary ws.length ++ (unary i ++ a) := by
    simp [ns,List.append_assoc]
  rw [eg] at p
  have m := marks_run false i (unary ws.length ++ w) a []
  have e : List.replicate i true ++ (unary ws.length ++ w) = unary (i+ws.length) ++ w := by
    simp only [unary,List.append_assoc,List.replicate_add]
  simp only [Bool.false_eq_true,ite_false,e] at m
  let pre := ns ++ ws ++ ds.take i
  let z := (ds.drop (i+1)).flatMap unary ++ r
  have split : ds.take i ++ ds[i] :: ds.drop (i+1) = ds := by
    have h := List.take_append_drop (i+1) ds
    rw [List.take_succ_eq_append_getElem hi,List.append_assoc] at h
    exact h
  have qw : pre.flatMap unary ++ (unary ds[i] ++ z) = w := by
    have h : pre ++ ds[i] :: ds.drop (i+1) = ns ++ (ws ++ ds) := by
      simp [pre,List.append_assoc]
    have f := congrArg (fun l => l.flatMap unary ++ r) h
    simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc,w,tail,z] using f
  have lp : pre.length = i+ws.length+(xs.length+2) := by
    simp [pre,size,Nat.min_eq_left hi.le];omega
  have q := lookup_run pre ds[i] z a
  rw [qw] at q
  have v := readField_run (i+ws.length) w (unary (xs.length+2) ++ a) []
  have ep : List.replicate (i+ws.length) true ++ (unary (xs.length+2) ++ a) =
      unary pre.length ++ a := by simp only [lp,unary,List.replicate_add,List.append_assoc]
  rw [ep] at v
  dsimp only
  refine ⟨_,?_,Runs.seq p (Runs.seq (raiseField_run _ w _) (Runs.seq m (Runs.seq
    (popOne_run _ _) (Runs.seq (push_run [] (unary (xs.length+2)) [] _ a [])
      (Runs.seq v (Runs.seq q (raiseField_run _ _ _)))))))⟩
  change _ ≤ 40*w.length+30
  have l := congrArg List.length qw
  rw [List.length_append,List.length_append,show (unary ds[i]).length = ds[i]+1 by simp [unary]] at l
  have ll : pre.length ≤ (pre.flatMap unary).length := by simp [unary]
  have ln : (ns.flatMap unary).length ≤ w.length := by simp [w]
  simp only [List.length_cons,List.length_nil] at g
  omega

def combineTop := Code.seq (.atom fun h => ![keep h 1 ++ keep h 0,[],[]]) andBit
theorem combineTop_run (x y : Bool) (w a : Word) :
    Runs combineTop ![w,x :: y :: a,[]] ![w,(x && y) :: a,[]] (1+1) := by
  refine Runs.seq (t:=![x :: w,y :: a,[]]) (atomEq ?_) (atomEq ?_)
  · funext i;fin_cases i <;> cases w <;> rfl
  · funext i;fin_cases i <;> rfl

def everyLabel (k : ℕ) (test : Code) :=
  down (.seq (labelAt k) (.seq (replayMain test) (.seq discard combineTop)))

def labelTail (xs ws ds : List ℕ) (r : Word) :=
  (xs ++ [ws.length]).flatMap unary ++ (ws.flatMap unary ++ (ds.flatMap unary ++ r))

theorem everyLabel_run (xs ws ds : List ℕ) (r a : Word) (b : Bool)
    (test : Code) (f : ℕ → Bool) (C : ℕ)
    (step : ∀ i (hi : i < ds.length) (z : Word), ∃ k u, k+2*u.length ≤ C ∧
      Runs test ![unary ds[i] ++ labelInput i xs ws ds r,z,[]] ![u,f ds[i] :: z,[]] k) :
    let w := labelTail xs ws ds r
    let N := ds.length+w.length+2
    ∃ k ≤ ds.length*(300*N+9*C+110)+2, Runs (everyLabel xs.length test)
      ![unary ds.length ++ w,b :: a,[]] ![w,(ds.all f && b) :: a,[]] k := by
  let w := labelTail xs ws ds r
  let N := ds.length+w.length+2
  let get := fun i : ℕ => ds[i]?.getD 0
  let body := Code.seq (labelAt xs.length) (.seq (replayMain test) (.seq discard combineTop))
  have one (i : ℕ) (hi : i < ds.length) (y : Bool) :
      ∃ k ≤ 300*N+9*C+108, Runs body ![unary i ++ w,y :: a,[]]
        ![unary i ++ w,(f (get i) && y) :: a,[]] k := by
    have e : labelInput i xs ws ds r = unary i ++ w := by simp [labelInput,w,labelTail,List.append_assoc]
    obtain ⟨_,g,p⟩ := labelAt_run xs ws ds i hi r (y :: a)
    obtain ⟨_,u,l,q⟩ := step i hi (y :: a)
    obtain ⟨_,m,v⟩ := replayMain_run q rfl
    obtain ⟨_,d,z⟩ := discard_run ds[i] (labelInput i xs ws ds r) (f ds[i] :: y :: a)
    have len : ds[i] ≤ w.length := by
      have h := List.single_le_sum (l:=ds.map (fun x => (unary x).length))
        (by intro x _;exact Nat.zero_le _) _ (List.mem_map_of_mem (f:=fun x => (unary x).length) (List.getElem_mem hi))
      have lt : (ds.flatMap unary).length ≤ w.length := by simp only [w,labelTail,List.length_append];omega
      rw [List.length_flatMap] at lt
      exact le_trans (by simp [unary]) (h.trans lt)
    rw [← e,show get i = ds[i] by simp [get,hi]]
    refine ⟨_,?_,Runs.seq p (Runs.seq v (Runs.seq z (combineTop_run _ _ _ _)))⟩
    rw [e,List.length_append,show (unary i).length = i+1 by simp [unary]] at g
    rw [e,List.length_append,List.length_append,show (unary i).length = i+1 by simp [unary],
      show (unary ds[i]).length = ds[i]+1 by simp [unary]] at m
    unfold N;omega
  have aux (n : ℕ) (hn : n ≤ ds.length) (x : Bool) :
      ∃ k ≤ n*(300*N+9*C+110)+1,
        Runs (.loop (fun h => h 0 == some true) (.seq dropHead body))
          ![unary n ++ w,x :: a,[]]
          ![false :: w,((List.range n).all (f ∘ get) && x) :: a,[]] k := by
    induction n generalizing x with
    | zero => cases x <;> exact ⟨1,by simp,Runs.stop rfl⟩
    | succ n ih =>
      obtain ⟨_,g,p⟩ := one n hn x
      obtain ⟨_,m,q⟩ := ih (by omega) (f (get n) && x)
      rw [show unary (n+1) ++ w = true :: (unary n ++ w) by simp [unary,List.replicate_succ],
        List.range_succ,List.all_append,Nat.succ_mul]
      simp only [List.all_cons,List.all_nil,Function.comp_apply,Bool.and_true,Bool.and_assoc]
      exact ⟨_,by omega,Runs.more rfl (Runs.seq (drop_run _ _ _) p) q⟩
  obtain ⟨_,g,p⟩ := aux ds.length le_rfl b
  have eg : (List.range ds.length).map get = ds := by
    apply List.ext_getElem
    · simp
    · intro i _ hi;simp [get,hi]
  have ea : (List.range ds.length).all (f ∘ get) = ds.all f := by
    simpa [List.all_map] using congrArg (fun l => l.all f) eg
  rw [ea] at p
  exact ⟨_,by unfold N w at g;omega,Runs.seq p (drop_run _ _ _)⟩

def edgeChecks := everyLabel 4 conditionalMass
def edgePass (ds ws : List ℕ) (p F x : ℕ) :=
  ds.all fun j => decide (j ∣ F → ¬ p ∣ x + prior ws j)
def edgeBound (N : ℕ) := 50*(7*N+7)+60+(N*(50*N+58)+3)+9*(N+N)+2*N+11+2*(N+1+N)

theorem edgeChecks_run (ds ws : List ℕ) (p F x s : ℕ) (hp : 0 < p)
    (pos : ∀ j ∈ ds,0 < j) (r a : Word) (b : Bool) :
    let w := labelTail [p,F,x,s] ws ds r
    let N := ds.length+w.length+2
    ∃ k ≤ ds.length*(300*N+9*edgeBound N+110)+2, Runs edgeChecks
      ![unary ds.length ++ w,b :: a,[]] ![w,(edgePass ds ws p F x && b) :: a,[]] k := by
  let w := labelTail [p,F,x,s] ws ds r
  let N := ds.length+w.length+2
  apply everyLabel_run [p,F,x,s] ws ds r a b conditionalMass
    (fun j => decide (j ∣ F → ¬ p ∣ x + prior ws j)) (edgeBound N)
  intro i hi z
  let j := ds[i]
  let y := ds.flatMap unary ++ r
  obtain ⟨_,l,q⟩ := conditionalMass_run ws j i p F x s (pos _ (List.getElem_mem hi)) hp y z
  have e : unary j ++ labelInput i [p,F,x,s] ws ds r =
      (pairFields j i p F x s ws.length).flatMap unary ++ (ws.flatMap unary ++ y) := by
    simp [pairFields,labelInput,y,List.append_assoc]
  rw [e]
  refine ⟨_,_,?_,q⟩
  have hj : j ≤ (ds.flatMap unary).length := by
    rw [List.length_flatMap]
    have h := List.single_le_sum (l:=ds.map (fun n => (unary n).length))
      (by intro n _;exact Nat.zero_le _) _ (List.mem_map_of_mem (f:=fun n => (unary n).length) (List.getElem_mem hi))
    exact le_trans (by simp [j,unary]) h
  have lp : prior ws j ≤ (ws.flatMap unary).length := by
    clear * - ws j
    induction ws with
    | nil => simp [prior]
    | cons u us ih =>
      simp only [prior,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append] at *
      have : (unary u).length = u+1 := by simp [unary]
      split <;> omega
  have size : N = ds.length+(p+F+x+s+ws.length+5+(ws.flatMap unary).length+y.length)+2 := by
    simp [N,w,labelTail,y,unary];omega
  have lj : (ds.flatMap unary).length ≤ y.length := by simp [y]
  have len : ((pairFields j i p F x s ws.length).flatMap unary).length ≤ 7*N+7 := by
    simp [pairFields,unary];omega
  apply (Nat.add_le_add_right l _).trans
  unfold pairLimit priorBudget edgeBound
  rw [List.length_append,List.length_append,show (unary j).length = j+1 by simp [unary]]
  gcongr <;> omega

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def implyTop := Code.seq (.atom fun h => ![keep h 1 ++ keep h 0,[],[]])
  (.atom fun h => ![[],[h 0 == some true || h 1 == some false],[]])

theorem implyTop_run (x y : Bool) (r a : Word) :
    Runs implyTop ![r,x :: y :: a,[]] ![r,(x || !y) :: a,[]] (1+1) := by
  refine Runs.seq (t:=![x :: r,y :: a,[]]) (atomEq ?_) (atomEq ?_)
  · funext i;fin_cases i <;> cases r <;> rfl
  · funext i;fin_cases i <;> cases y <;> rfl

def divGrab (i : ℕ) := Code.seq (grab [i,0]) (.seq raiseField (.seq nondivisor passBit))

theorem divGrab_run (ns : List ℕ) (i x p : ℕ) (hi : i < ns.length) (hp : 0 < p)
    (hx : ns[i]?.getD 0 = x) (hz : ns[0]?.getD 0 = p) (r a : Word) :
    let w := ns.flatMap unary ++ r
    ∃ k ≤ 10*(ns.flatMap unary).length+9*x+2*p+19, Runs (divGrab i) ![w,a,[]]
      ![w,decide (x%p ≠ 0) :: a,[]] k := by
  obtain ⟨_,b,g⟩ := grab_run ns r a [i,0] (by simp;omega)
  have e : ([i,0].map (fun j => ns[j]?.getD 0)).flatMap unary ++ a =
      unary x ++ (unary p ++ a) := by simp [hx,hz,List.append_assoc]
  rw [e] at g
  obtain ⟨_,d,q⟩ := nondivisor_run x p hp (ns.flatMap unary ++ r) a
  simp only [List.length_cons,List.length_nil] at b
  exact ⟨_,by omega,Runs.seq g (Runs.seq (raiseField_run _ _ _) (Runs.seq q (passBit_run _ _ _)))⟩

def outerBody := Code.seq (divGrab 2) (.seq (divGrab 3) (.seq (grab [0,4])
  (.seq (clearFields 2) (.seq raiseField (.seq raiseField (.seq edgeChecks implyTop))))))

def modPass (ds ws : List ℕ) (F x p : ℕ) :=
  if p ∣ F then true else decide (¬ p ∣ x) && edgePass ds ws p F x

def outerLimit (N : ℕ) := 250*N+160+N*(300*(2*N+1)+9*edgeBound (2*N+1)+110)+2

theorem outerBody_run (ds ws : List ℕ) (F x i : ℕ) (hi : i < ds.length)
    (pos : ∀ j ∈ ds,0 < j) (r a : Word) :
    let p := ds[i]
    let w := labelTail [F,x,ds.length] ws ds r
    let N := ds.length+w.length+2
    ∃ k u, k+2*u.length ≤ outerLimit N ∧ Runs outerBody
      ![unary p ++ labelInput i [F,x,ds.length] ws ds r,a,[]]
      ![u,modPass ds ws F x p :: a,[]] k := by
  let p := ds[i]
  let s := ds.length
  let ns := [p,i,F,x,s]
  let y := unary ws.length ++ (ws.flatMap unary ++ (ds.flatMap unary ++ r))
  let w := labelTail [F,x,s] ws ds r
  let N := s+w.length+2
  let z := labelTail [p,F,x,s] ws ds r
  let b := decide (F%p ≠ 0)
  let c := decide (x%p ≠ 0)
  have hp : 0 < p := pos _ (List.getElem_mem hi)
  obtain ⟨_,b1,q1⟩ := divGrab_run ns 2 F p (by simp [ns]) hp rfl rfl y a
  obtain ⟨_,b2,q2⟩ := divGrab_run ns 3 x p (by simp [ns]) hp rfl rfl y (b :: a)
  obtain ⟨_,b3,q3⟩ := grab_run ns y (c :: b :: a) [0,4] (by simp [ns])
  have eq : ([0,4].map (fun j => ns[j]?.getD 0)).flatMap unary ++ (c :: b :: a) =
      unary p ++ (unary s ++ c :: b :: a) := by simp [ns,List.append_assoc]
  rw [eq] at q3
  obtain ⟨_,b4,q4⟩ := clearFields_run [p,i] w (unary p ++ (unary s ++ c :: b :: a))
  have layout : ns.flatMap unary ++ y = [p,i].flatMap unary ++ w := by
    simp [ns,y,w,labelTail,List.append_assoc]
  rw [← layout] at q4
  have ez : z = unary p ++ w := by simp [z,w,labelTail,List.append_assoc]
  obtain ⟨_,b5,q5⟩ := edgeChecks_run ds ws p F x s hp pos r (b :: a) c
  change Runs edgeChecks ![unary s ++ z,_,_] ![z,_,_] _ at q5
  have q6 := raiseField_run p w (unary s ++ c :: b :: a)
  rw [← ez] at q6
  have out : modPass ds ws F x p = ((edgePass ds ws p F x && c) || !b) := by
    by_cases e : p ∣ F
    · simp [modPass,b,e,Nat.mod_eq_zero_of_dvd e]
    · have h := mt Nat.dvd_of_mod_eq_zero e
      simp [modPass,b,c,e,h,Nat.dvd_iff_mod_eq_zero,Bool.and_comm]
  have src : unary p ++ labelInput i [F,x,s] ws ds r = ns.flatMap unary ++ y := by
    simp [ns,y,labelInput,List.append_assoc]
  dsimp only
  rw [src,out]
  refine ⟨_,z,?_,Runs.seq q1 (Runs.seq q2 (Runs.seq q3 (Runs.seq q4 (Runs.seq q6
    (Runs.seq (raiseField_run s z _) (Runs.seq q5 (implyTop_run _ _ _ _)))))))⟩
  have lp : p ≤ (ds.flatMap unary).length := by
    rw [List.length_flatMap]
    have h := List.single_le_sum (l:=ds.map (fun n => (unary n).length))
      (by intro n _;exact Nat.zero_le _) _ (List.mem_map_of_mem (f:=fun n => (unary n).length) (List.getElem_mem hi))
    exact le_trans (by simp [p,unary]) h
  have lw : w.length = F+x+s+ws.length+4+(ws.flatMap unary).length+(ds.flatMap unary).length+r.length := by
    simp [w,labelTail,unary];omega
  have lz : z.length = p+1+w.length := by rw [ez];simp [unary];omega
  have ln : (ns.flatMap unary).length = p+i+F+x+s+5 := by simp [ns,unary];omega
  have ld : ([p,i].flatMap unary).length = p+i+2 := by simp [unary];omega
  have scale : ds.length+z.length+2 ≤ 2*N+1 := by unfold N s at *;omega
  have cap : ds.length*(300*(ds.length+z.length+2)+9*edgeBound (ds.length+z.length+2)+110)
      ≤ N*(300*(2*N+1)+9*edgeBound (2*N+1)+110) := by
    have sl : ds.length ≤ N := by unfold N s;omega
    unfold edgeBound;gcongr
  simp only [List.length_cons,List.length_nil] at b3
  change _ ≤ ds.length*(300*(ds.length+z.length+2)+9*edgeBound (ds.length+z.length+2)+110)+2 at b5
  change _ ≤ outerLimit N
  unfold outerLimit
  have defN : N = ds.length+w.length+2 := rfl
  have defs : s = ds.length := rfl
  omega


def testThird := Code.seq copySecond (.seq (push [true,true] (unary 3) [])
  (.seq nondivisor (.atom fun h => ![[],(h 0 == some false) :: keep h 1,[]])))

theorem testThird_run (F x : ℕ) (r a : Word) :
    let w := unary F ++ (unary x ++ r)
    ∃ k ≤ 4*F+13*x+40, Runs testThird ![w,a,[]] ![w,decide (x%3=1) :: a,[]] k := by
  let w := unary F ++ (unary x ++ r)
  obtain ⟨_,b,p⟩ := copySecond_run F x r a
  obtain ⟨_,d,q⟩ := nondivisor_run (x+2) 3 (by decide) w a
  rw [show unary (x+2) ++ w = [true,true] ++ (unary x ++ w) by simp [unary,List.replicate_succ]] at q
  have e : (decide ((x+2)%3 ≠ 0) == false) = decide (x%3=1) := by
    apply Bool.eq_iff_iff.mpr
    simp;omega
  have z : Runs (.atom fun h => ![[],(h 0 == some false) :: keep h 1,[]])
      ![decide ((x+2)%3 ≠ 0) :: w,a,[]] ![w,decide (x%3=1) :: a,[]] 1 := by
    rw [← e]
    apply atomEq;funext i;fin_cases i <;> cases a <;> cases decide ((x+2)%3 ≠ 0) <;> rfl
  exact ⟨_,by omega,Runs.seq p (Runs.seq (push_run [true,true] (unary 3) [] _ a [])
    (Runs.seq q z))⟩

def weightTest := Code.seq testThird (.seq (fetch 2) (.seq raiseField (everyLabel 3 outerBody)))
def testBudget (s F x N : ℕ) :=
  4*F+13*x+40+(1+(4*(F+x+2+s)+2+3)+(1+(2*s+1+1)+(s*(300*N+9*outerLimit N+110)+2)))

theorem weightTest_run (ds ws : List ℕ) (F x : ℕ) (pos : ∀ p ∈ ds,0 < p) (r a : Word) :
    let w := labelTail [F,x,ds.length] ws ds r
    ∃ k ≤ testBudget ds.length F x (ds.length+w.length+2),
      Runs weightTest ![w,a,[]] ![w,allowed ds ws F x :: a,[]] k := by
  let y := unary ws.length ++ (ws.flatMap unary ++ (ds.flatMap unary ++ r))
  let w := labelTail [F,x,ds.length] ws ds r
  let b := decide (x%3=1)
  obtain ⟨_,l,p⟩ := testThird_run F x (unary ds.length ++ y) a
  have u := fetch_run [F,x] ds.length y (b :: a)
  have len : ([F,x].flatMap unary).length = F+x+2 := by simp [unary];omega
  rw [len] at u
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
    List.length_cons,List.length_nil] at u
  obtain ⟨_,d,q⟩ := everyLabel_run [F,x,ds.length] ws ds r a b outerBody (modPass ds ws F x)
    (outerLimit (ds.length+w.length+2)) (fun i hi z => outerBody_run ds ws F x i hi pos r z)
  have e : (ds.all (modPass ds ws F x) && b) = allowed ds ws F x := by
    rw [Bool.and_comm];rfl
  rw [e] at q
  have eq : unary F ++ (unary x ++ (unary ds.length ++ y)) = w := by
    simp [w,labelTail,y,List.append_assoc]
  rw [eq] at p u
  exact ⟨_,by unfold testBudget;unfold w at *;omega,Runs.seq p (Runs.seq u
    (Runs.seq (raiseField_run ds.length w _) q))⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def replaceBest := Code.seq (.loop (fun h => h 1 == some true)
  (.seq popOne (.seq (permCode flip01 discard) (.seq (fetch 0) (push [] [false] []))))) popOne

theorem replaceBest_run (i j : ℕ) (r a : Word) (b : Bool) :
    let w := unary i ++ r
    ∃ k ≤ 4*i+3*j+12, Runs replaceBest ![w,b :: (unary j ++ a),[]]
      ![w,unary (if b then i else j) ++ a,[]] k := by
  let w := unary i ++ r
  cases b with
  | false => exact ⟨_,by omega,Runs.seq (Runs.stop rfl) (popOne_run _ _)⟩
  | true =>
    have p : Runs popOne ![w,true :: (unary j ++ a),[]] ![w,unary j ++ a,[]] 1 := by
      apply atomEq;funext t;fin_cases t <;> unfold w <;> cases unary i <;> cases r <;> rfl
    obtain ⟨_,l,d⟩ := discard_run j a w
    have q := perm_run _ flip01_inv d
    have e (x y z : Word) : ![x,y,z] ∘ flip01 = ![y,x,z] := by funext i;fin_cases i <;> rfl
    rw [e,e] at q
    have u := fetch_run [] i r a
    simp only [List.flatMap_nil,List.nil_append,List.length_nil] at u
    exact ⟨_,by omega,Runs.seq (Runs.more rfl (Runs.seq p (Runs.seq q
      (Runs.seq u (push_run [] [false] [] w _ [])))) (Runs.stop rfl)) (popOne_run _ _)⟩

def selectFirst (test : Code) := down (.seq test replaceBest)

theorem selectFirst_run (test : Code) (f : ℕ → Bool) (n C : ℕ) (r a : Word)
    (step : ∀ i < n, ∀ z : Word, ∃ k ≤ C, Runs test ![unary i ++ r,z,[]]
      ![unary i ++ r,f i :: z,[]] k) :
    ∃ k ≤ n*(C+7*n+14)+2, Runs (selectFirst test) ![unary n ++ r,unary 0 ++ a,[]]
      ![r,unary (((List.range n).find? f).getD 0) ++ a,[]] k := by
  have aux (m : ℕ) (hm : m ≤ n) (j : ℕ) (hj : j ≤ n) :
      ∃ k ≤ m*(C+7*n+14)+1,
        Runs (.loop (fun h => h 0 == some true) (.seq dropHead (.seq test replaceBest)))
          ![unary m ++ r,unary j ++ a,[]]
          ![false :: r,unary (((List.range m).find? f).getD j) ++ a,[]] k := by
    induction m generalizing j with
    | zero => exact ⟨1,by simp,Runs.stop rfl⟩
    | succ m ih =>
      obtain ⟨_,g,p⟩ := step m hm (unary j ++ a)
      obtain ⟨_,l,q⟩ := replaceBest_run m j r a (f m)
      obtain ⟨_,d,u⟩ := ih (by omega) (if f m then m else j) (by split <;> omega)
      have eq : ((List.range (m+1)).find? f).getD j =
          ((List.range m).find? f).getD (if f m then m else j) := by
        rw [List.range_succ,List.find?_append]
        cases (List.range m).find? f <;> cases h : f m <;> simp [h]
      rw [eq,show unary (m+1) ++ r = true :: (unary m ++ r) by simp [unary,List.replicate_succ],
        Nat.succ_mul]
      exact ⟨_,by omega,Runs.more rfl (Runs.seq (drop_run _ _ _) (Runs.seq p q)) u⟩
  obtain ⟨_,l,p⟩ := aux n le_rfl 0 (by omega)
  exact ⟨_,by omega,Runs.seq p (drop_run _ _ _)⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def makePair := Code.seq (grab [1,0,1]) (.seq discard (.seq discard
  (.seq raiseField (.seq raiseField (.seq multiply raiseField)))))

theorem makePair_run (i F : ℕ) (r a : Word) :
    ∃ k ≤ 25*(i+F+3)+mulCost i F, Runs makePair ![unary i ++ (unary F ++ r),a,[]]
      ![unary F ++ (unary (F*i) ++ r),a,[]] k := by
  obtain ⟨_,g,p⟩ := grab_run [i,F] r a [1,0,1] (by simp)
  have e : ([i,F].flatMap unary).length = i+F+2 := by simp [unary];omega
  rw [e] at g
  simp at g
  simp [List.append_assoc] at p
  obtain ⟨_,d,q⟩ := discard_run i (unary F ++ r) (unary F ++ (unary i ++ (unary F ++ a)))
  obtain ⟨_,l,u⟩ := discard_run F r (unary F ++ (unary i ++ (unary F ++ a)))
  obtain ⟨_,b,v⟩ := multiply_run i F r (unary F ++ a)
  rw [Nat.mul_comm F i]
  exact ⟨_,by omega,Runs.seq p (Runs.seq q (Runs.seq u (Runs.seq (raiseField_run F r _)
    (Runs.seq (raiseField_run i _ _) (Runs.seq v (raiseField_run F _ _))))))⟩

def tryCost (s F n L : ℕ) :=
  let U := F+n+2+L
  let V := F+F*n+2+L
  9*(8*U+5)+3+9*(25*(n+F+3)+mulCost n F+testBudget s F (F*n) (s+V+2)+(2*V+1))+2

def chooseK := selectFirst (replayMain (.seq makePair weightTest))

theorem chooseK_run (ds ws : List ℕ) (F n : ℕ) (pos : ∀ p ∈ ds,0 < p) (r a : Word) :
    let t := labelTail [ds.length] ws ds r
    let j := ((List.range n).find? fun i => allowed ds ws F (F*i)).getD 0
    ∃ k ≤ n*(tryCost ds.length F n t.length+7*n+14)+2,
      Runs chooseK ![unary n ++ (unary F ++ t),unary 0 ++ a,[]]
        ![unary F ++ t,unary j ++ a,[]] k := by
  let t := labelTail [ds.length] ws ds r
  apply selectFirst_run _ (fun i => allowed ds ws F (F*i))
  intro i hi z
  obtain ⟨_,l,p⟩ := makePair_run i F t z
  obtain ⟨_,d,q⟩ := weightTest_run ds ws F (F*i) pos r z
  have e : labelTail [F,F*i,ds.length] ws ds r = unary F ++ (unary (F*i) ++ t) := by
    simp [t,labelTail,List.append_assoc]
  rw [e] at q d
  obtain ⟨_,m,u⟩ := replayMain_run (Runs.seq p q) rfl
  refine ⟨_,m.trans ?_,u⟩
  simp only [List.length_append,show ∀ x, (unary x).length = x+1 by simp [unary]] at d ⊢
  have h := Nat.mul_le_mul_left F hi.le
  have v : F+1+(F*i+1+t.length) ≤ F+F*n+2+t.length := by omega
  have w : i+1+(F+1+t.length) ≤ F+n+2+t.length := by omega
  have g : mulCost i F ≤ mulCost n F := by unfold mulCost;gcongr
  have b : testBudget ds.length F (F*i) (ds.length+(F+1+(F*i+1+t.length))+2) ≤
      testBudget ds.length F (F*n) (ds.length+(F+F*n+2+t.length)+2) := by
    unfold testBudget outerLimit edgeBound
    gcongr
  change _ ≤ tryCost ds.length F n t.length
  unfold tryCost
  dsimp only
  omega

def chooseWeight := Code.seq (push [] [false] []) (.seq chooseK (.seq raiseField multiply))

def chooseCost (s F L : ℕ) :=
  let n := 12*s+3
  1+(n*(tryCost s F n L+7*n+14)+2+(1+(2*n+1+1)+mulCost n F))

theorem chooseWeight_run (ds ws : List ℕ) (F : ℕ) (pos : ∀ p ∈ ds,0 < p) (r a : Word) :
    let t := labelTail [ds.length] ws ds r
    ∃ k ≤ chooseCost ds.length F t.length,
      Runs chooseWeight ![unary (12*ds.length+3) ++ (unary F ++ t),a,[]]
        ![unary (pickWeight ds ws F) ++ t,a,[]] k := by
  let t := labelTail [ds.length] ws ds r
  let n := 12*ds.length+3
  let f := fun i => allowed ds ws F (F*i)
  let j := ((List.range n).find? f).getD 0
  have hj : j ≤ n := by
    unfold j
    cases e : (List.range n).find? f with
    | none => exact Nat.zero_le _
    | some i => exact (List.mem_range.mp (List.mem_of_find?_eq_some e)).le
  obtain ⟨_,l,p⟩ := chooseK_run ds ws F n pos r a
  obtain ⟨_,d,q⟩ := multiply_run j F t a
  have g : mulCost j F ≤ mulCost n F := by unfold mulCost;gcongr
  rw [show pickWeight ds ws F = j*F from Nat.mul_comm F j]
  refine ⟨_,?_,Runs.seq (push_run [] [false] [] _ a []) (Runs.seq p
    (Runs.seq (raiseField_run j _ a) q))⟩
  unfold chooseCost
  dsimp only
  unfold n t at *
  omega

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def setRange := Code.seq (fetch 1) (.seq raiseField (.seq (push (unary 12) [] [])
  (.seq multiply (push [true,true,true] [] []))))

theorem setRange_run (F s : ℕ) (r a : Word) :
    let w := unary F ++ (unary s ++ r)
    ∃ k ≤ 10*(F+s+2)+mulCost 12 s, Runs setRange ![w,a,[]]
      ![unary (12*s+3) ++ w,a,[]] k := by
  let w := unary F ++ (unary s ++ r)
  have p := fetch_run [F] s r a
  simp at p
  rw [show (unary F).length = F+1 by simp [unary]] at p
  obtain ⟨_,l,q⟩ := multiply_run 12 s w a
  dsimp only
  rw [show unary (12*s+3) ++ w = [true,true,true] ++ (unary (12*s) ++ w) by
    simp [unary,List.replicate_succ]]
  exact ⟨_,by omega,Runs.seq p (Runs.seq (raiseField_run s w a)
    (Runs.seq (push_run (unary 12) [] [] _ a []) (Runs.seq q
    (push_run [true,true,true] [] [] _ a []))))⟩

def insertWeight := Code.seq (grab [0,2,1]) (.seq discard (.seq discard (.seq discard
  (.seq raiseField (.seq raiseField (.seq (push [true] [] []) raiseField))))))

theorem insertWeight_run (x s n : ℕ) (r a : Word) :
    ∃ k ≤ 25*(x+s+n+4), Runs insertWeight ![unary x ++ (unary s ++ (unary n ++ r)),a,[]]
      ![unary s ++ (unary (n+1) ++ (unary x ++ r)),a,[]] k := by
  obtain ⟨_,l,p⟩ := grab_run [x,s,n] r a [0,2,1] (by simp)
  rw [show ([x,s,n].flatMap unary).length = x+s+n+3 by simp [unary];omega] at l
  simp at l
  simp [List.append_assoc] at p
  let b := unary x ++ (unary n ++ (unary s ++ a))
  obtain ⟨_,d,q⟩ := discard_run x (unary s ++ (unary n ++ r)) b
  obtain ⟨_,g,u⟩ := discard_run s (unary n ++ r) b
  obtain ⟨_,m,v⟩ := discard_run n r b
  rw [show unary (n+1) ++ (unary x ++ r) = [true] ++ (unary n ++ (unary x ++ r)) by
    simp [unary,List.replicate_succ]]
  exact ⟨_,by omega,Runs.seq p (Runs.seq q (Runs.seq u (Runs.seq v
    (Runs.seq (raiseField_run x r _) (Runs.seq (raiseField_run n _ _)
    (Runs.seq (push_run [true] [] [] _ _ []) (raiseField_run s _ a)))))))⟩


def weightTable (ds ws : List ℕ) (r : Word) := labelTail [ds.length] ws ds r
def putOne := Code.seq setRange (.seq chooseWeight insertWeight)

def putCost (ds ws : List ℕ) (F : ℕ) (r : Word) :=
  10*(F+ds.length+2)+mulCost 12 ds.length+
  (chooseCost ds.length F (weightTable ds ws r).length+
    25*(pickWeight ds ws F+ds.length+ws.length+4))

theorem putOne_run (ds ws : List ℕ) (F : ℕ) (pos : ∀ p ∈ ds,0 < p) (r : Word) :
    ∃ k ≤ putCost ds ws F r, Runs putOne ![unary F ++ weightTable ds ws r,[],[]]
      ![weightTable ds (pickWeight ds ws F :: ws) r,[],[]] k := by
  let y := ws.flatMap unary ++ (ds.flatMap unary ++ r)
  have eq : weightTable ds ws r = unary ds.length ++ (unary ws.length ++ y) := by
    simp [weightTable,labelTail,y,List.append_assoc]
  obtain ⟨_,l,p⟩ := setRange_run F ds.length (unary ws.length ++ y) []
  rw [← eq] at p
  obtain ⟨_,d,q⟩ := chooseWeight_run ds ws F pos r []
  obtain ⟨_,g,u⟩ := insertWeight_run (pickWeight ds ws F) ds.length ws.length y []
  rw [← eq,show unary ds.length ++ (unary (ws.length+1) ++ (unary (pickWeight ds ws F) ++ y)) =
    weightTable ds (pickWeight ds ws F :: ws) r by simp [weightTable,labelTail,y,List.append_assoc]] at u
  exact ⟨_,Nat.add_le_add l (Nat.add_le_add d g),Runs.seq p (Runs.seq q u)⟩

def weightLoop := Code.loop (fun h => (h 2).isSome)
  (.seq (push [false] [] []) (.seq readPairs (.seq peel (.seq peel
    (.seq (push [] [] [false,true]) (.seq (spareLast putOne) (.seq peel peel)))))))

def streamCost (ds : List ℕ) (r : Word) : List ℕ → List ℕ → ℕ
  | [],_ => 1
  | F :: fs,ws => 3*F+12+9*putCost ds ws F r + streamCost ds r fs (pickWeight ds ws F :: ws)

def foldWeight (ds ws : List ℕ) (F : ℕ) := pickWeight ds ws F :: ws

theorem weightLoop_run (ds fs ws : List ℕ) (pos : ∀ p ∈ ds,0 < p) (r : Word) :
    ∃ k ≤ streamCost ds r fs ws, Runs weightLoop
      ![weightTable ds ws r,[],fs.flatMap (fun F => wrap [] (unary F))]
      ![weightTable ds (fs.foldl (foldWeight ds) ws) r,[],[]] k := by
  induction fs generalizing ws with
  | nil => exact ⟨1,le_rfl,Runs.stop rfl⟩
  | cons F fs ih =>
    let b := fs.flatMap (fun F => wrap [] (unary F))
    let w := weightTable ds ws r
    have del (x : Bool) (v a : Word) : Runs peel ![v,[],x :: a] ![v,[],a] 1 := by
      apply atomEq;funext i;fin_cases i <;> cases v <;> rfl
    have eq : (F::fs).flatMap (fun F => wrap [] (unary F)) = wrap b (unary F) := by
      simp [wrap,b,List.append_assoc]
    have h : (wrap b (unary F)).head?.isSome = true := by
      cases F <;> simp [wrap,frameAux,unary,List.replicate_succ]
    obtain ⟨_,g,p⟩ := putOne_run ds ws F pos r
    obtain ⟨_,l,q⟩ := spareLast_run p b
    obtain ⟨_,m,u⟩ := ih (pickWeight ds ws F :: ws)
    rw [eq,streamCost,List.foldl_cons]
    exact ⟨_,by omega,Runs.more h (Runs.seq (push_run [false] [] [] w [] _)
      (Runs.seq (readPairs_run F w b) (Runs.seq (del false _ _) (Runs.seq (del true _ _) q)))) u⟩

theorem batchWeights_run (ds fs : List ℕ) (pos : ∀ p ∈ ds,0 < p) (r : Word) :
    ∃ k ≤ streamCost ds r fs.reverse [], Runs weightLoop
      ![weightTable ds [] r,[],fs.reverse.flatMap (fun F => wrap [] (unary F))]
      ![weightTable ds (runWeights ds fs) r,[],[]] k := by
  have e : fs.reverse.foldl (foldWeight ds) [] = runWeights ds fs := by
    induction fs with
    | nil => rfl
    | cons F fs ih => simp [List.foldl_append,ih,runWeights,foldWeight]
  rw [← e]
  exact weightLoop_run ds fs.reverse [] pos r

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
variable {t : Triples}

def removeDegrees := Code.loop (fun h => h 0 == some true) discard

theorem removeDegrees_run (xs : List ℕ) (h : 0 ∉ xs) (r : Word) :
    ∃ k ≤ 3*xs.sum+3*xs.length+1, Runs removeDegrees
      ![xs.flatMap unary ++ false :: r,[],[]] ![false :: r,[],[]] k := by
  induction xs with
  | nil => exact ⟨1,by simp,Runs.stop rfl⟩
  | cons x xs ih =>
    simp at h
    obtain ⟨_,l,p⟩ := discard_run x (xs.flatMap unary ++ false :: r) []
    obtain ⟨_,d,q⟩ := ih h.2
    have e : (unary x ++ (xs.flatMap unary ++ false :: r)).head? = some true := by
      cases x <;> simp_all [unary,List.replicate_succ]
    rw [List.flatMap_cons,List.append_assoc,List.sum_cons,List.length_cons]
    exact ⟨_,by omega,Runs.more (by change ((unary x ++ (xs.flatMap unary ++ false :: r)).head? == some true) = true;rw [e];rfl) p q⟩

def initWeights := Code.seq discard (.seq eraseFlags (.seq dropHead (.seq removeDegrees
  (.seq dropHead (.seq (push [] [false] []) (.seq readField (.seq (push [false] [] []) raiseField)))))))

def initCost (t : Triples) := 3*(3*t.m)+3*(canonical t).length+3*(counts t).sum+
  3*(counts t).length+4*labelsNeeded t+16

theorem initWeights_run (h : 0 ∉ counts t) :
    ∃ k ≤ initCost t, Runs initWeights ![workTable t,[],[]]
      ![weightTable (primeList (labelsNeeded t)) [] (liveOutput t),[],[]] k := by
  let s := labelsNeeded t
  let y := primeOutput t
  obtain ⟨_,l,p⟩ := discard_run (3*t.m) (flagged (canonical t) (productTable t)) []
  obtain ⟨_,d,q⟩ := removeDegrees_run (counts t) h (unary s ++ y)
  rw [show (counts t).flatMap unary = degreeWord t by simp [counts,degreeWord,List.flatMap_map]] at q
  have u := readField_run s y [false] []
  rw [show List.replicate s true ++ [false] = unary s ++ [] by simp [unary]] at u
  have e : weightTable (primeList (labelsNeeded t)) [] (liveOutput t) =
      unary s ++ (false :: y) := by
    simp [weightTable,labelTail,primeList_length,y,primeOutput,h,s,List.append_assoc]
    rfl
  rw [e]
  refine ⟨_,?_,Runs.seq p (Runs.seq (eraseFlags_run _ _ _) (Runs.seq (drop_run false _ _)
    (Runs.seq q (Runs.seq (drop_run false _ _) (Runs.seq (push_run [] [false] [] _ [] [])
    (Runs.seq u (Runs.seq (push_run [false] [] [] _ _ []) (raiseField_run s _ []))))))))⟩
  unfold initCost
  unfold s at *
  omega


def weightMachine := Code.seq rawProducts (.seq
  (.seq (push [] [] [false,true]) (.seq (spareLast initWeights) (.seq peel peel))) weightLoop)

def incidentFactors (h : 0 ∉ counts t) :=
  (vertexOrder t).map fun v => factorProduct h (incident h v)

def weightCost (h : 0 ∉ counts t) := rawProductCost t + (9*initCost t+3+
  streamCost (primeList (labelsNeeded t)) (liveOutput t) (incidentFactors h).reverse [])

def weightedOutput (h : 0 ∉ counts t) :=
  weightTable (primeList (labelsNeeded t)) (deterministicList h) (liveOutput t)

theorem weightMachine_run (h : 0 ∉ counts t) :
    ∃ k ≤ weightCost h, Runs weightMachine ![dataWord t,[],[]] ![weightedOutput h,[],[]] k := by
  obtain ⟨_,l,p⟩ := rawProducts_run h
  obtain ⟨_,d,q⟩ := initWeights_run h
  obtain ⟨_,m,u⟩ := spareLast_run q ((vertexOrder t).reverse.flatMap (encodedProduct h))
  have pos (j) (hj : j ∈ primeList (labelsNeeded t)) : 0 < j :=
    ((primeList_spec _).2 j (List.mem_toFinset.mpr hj)).1.pos
  obtain ⟨_,g,v⟩ := batchWeights_run _ (incidentFactors h) pos (liveOutput t)
  have e : (incidentFactors h).reverse.flatMap (fun F => wrap [] (unary F)) =
      (vertexOrder t).reverse.flatMap (encodedProduct h) := by
    rw [incidentFactors,← List.map_reverse,List.flatMap_map];rfl
  rw [e] at v
  exact ⟨_,by unfold weightCost;omega,Runs.seq p (Runs.seq u v)⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def maxPick (B : ℕ) := B^3*(12*B+3)
def tableCap (B : ℕ) := 2*B+2+B*(maxPick B+2)
def stepCap (B : ℕ) := 3*B^3+12+9*(10*(B^3+B+2)+mulCost 12 B+
  (chooseCost B (B^3) (tableCap B)+25*(maxPick B+B+B+4)))

theorem pickLimit (ds ws : List ℕ) (F B : ℕ) (s : ds.length ≤ B) (u : F ≤ B^3) :
    pickWeight ds ws F ≤ maxPick B := by
  unfold pickWeight maxPick
  dsimp only
  apply Nat.mul_le_mul u
  cases e : (List.range (12*ds.length+3)).find? (fun k => allowed ds ws F (F*k)) with
  | none => exact Nat.zero_le _
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some e)
    change i ≤ _
    omega

theorem streamLimit (ds fs ws : List ℕ) (r : Word) (B : ℕ) (s : ds.length ≤ B)
    (u : ∀ F ∈ fs,F ≤ B^3) (n : fs.length+ws.length ≤ B)
    (l : (weightTable ds ws r).length+fs.length*(maxPick B+2) ≤ tableCap B) :
    streamCost ds r fs ws ≤ fs.length*stepCap B+1 := by
  induction fs generalizing ws with
  | nil => simp [streamCost]
  | cons F fs ih =>
    have f := u F (by simp)
    have p := pickLimit ds ws F B s f
    rw [List.length_cons] at n l
    have w : ws.length ≤ B := by omega
    have y : (weightTable ds ws r).length ≤ tableCap B := by omega
    have d : (weightTable ds (pickWeight ds ws F :: ws) r).length =
        (weightTable ds ws r).length + pickWeight ds ws F + 2 := by
      simp [weightTable,labelTail,unary];omega
    have z := ih (pickWeight ds ws F :: ws) (fun x hx => u x (by simp [hx]))
      (by rw [List.length_cons];omega) (by rw [d];rw [Nat.succ_mul] at l;omega)
    have a : chooseCost ds.length F (weightTable ds ws r).length ≤
        chooseCost B (B^3) (tableCap B) := by
      unfold chooseCost tryCost testBudget outerLimit edgeBound mulCost
      dsimp only
      gcongr
    have b : mulCost 12 ds.length ≤ mulCost 12 B := by unfold mulCost;gcongr
    rw [streamCost,List.length_cons,Nat.succ_mul fs.length]
    unfold putCost
    unfold stepCap at *
    omega


def weightingUpper (B : ℕ) := 9*(16*B+16)+3+(B*stepCap B+1)
set_option maxHeartbeats 2000000 in
theorem weightingUpper_bound (B : ℕ) : weightingUpper B ≤ (B+2)^65 := by
  unfold weightingUpper stepCap tableCap maxPick chooseCost tryCost testBudget outerLimit edgeBound mulCost
  dsimp only
  ring_nf
  omega

variable {t : Triples}

theorem weightClock (h : 0 ∉ counts t) :
    weightCost h ≤ ((dataWord t).length+2)^2146 := by
  obtain ⟨_,_,q,_,_,s,_,c,v,j,z,n,_⟩ := tableEnvelope h
  let B := envelope t
  let ds := primeList (labelsNeeded t)
  let fs := (incidentFactors h).reverse
  have len : ds.length ≤ B := by simpa [ds,primeList_length] using j
  have fl : fs.length ≤ B := by simpa [fs,incidentFactors] using v
  have bound (js : List (EdgeId t)) : factorProduct h js ≤ B^js.length := by
    induction js with
    | nil => simp [factorProduct]
    | cons i js ih =>
      rw [List.length_cons,pow_succ',factorProduct,List.map_cons,List.prod_cons]
      exact Nat.mul_le_mul ((((primeList_spec _).2 _ (assignment h i).property).2.2.2).trans z) ih
  have b : 2 ≤ B := by
    unfold B envelope
    exact (show 2 ≤ ((dataWord t).length+2)^1 by simp).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have u : ∀ F ∈ fs,F ≤ B^3 := by
    intro F hf
    simp only [fs,List.mem_reverse,incidentFactors,List.mem_map] at hf
    obtain ⟨i,_,rfl⟩ := hf
    exact (bound _).trans (Nat.pow_le_pow_right (by omega) (incident_size h i))
  have l : (weightTable ds [] (liveOutput t)).length ≤ 2*B+2 := by
    have e : weightTable ds [] (liveOutput t) = unary ds.length ++ (false :: primeOutput t) := by
      simp [weightTable,labelTail,primeOutput,h,ds,List.append_assoc];rfl
    rw [e,List.length_append,List.length_cons,show (unary ds.length).length = ds.length+1 by simp [unary]]
    unfold B at *
    omega
  have w := streamLimit ds fs [] (liveOutput t) B len u (by simpa using fl)
    (Nat.add_le_add l (Nat.mul_le_mul_right _ fl))
  have a : initCost t ≤ 16*B+16 := by
    unfold initCost B
    rw [counts,List.length_map,List.length_finRange]
    unfold counts at s
    omega
  have small : weightCost h ≤ rawProductCost t + weightingUpper B := by
    unfold weightCost weightingUpper
    exact Nat.add_le_add_left (Nat.add_le_add (by omega)
      (w.trans (Nat.add_le_add (Nat.mul_le_mul_right _ fl) le_rfl))) _
  have x : B+2 ≤ ((dataWord t).length+2)^33 := by
    rw [pow_succ _ 32]
    exact (show B+2 ≤ B*2 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  have y : weightingUpper B ≤ ((dataWord t).length+2)^2145 :=
    (weightingUpper_bound B).trans ((Nat.pow_le_pow_left x 65).trans (by rw [← pow_mul]))
  have r : rawProductCost t ≤ ((dataWord t).length+2)^2145 :=
    (rawProductClock h).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 1650 ≤ 2145))
  rw [pow_succ _ 2145]
  apply le_trans _ (Nat.mul_le_mul_left _ (show 2 ≤ (dataWord t).length+2 by omega))
  omega

theorem weightMachine_computed (h : 0 ∉ counts t) :
    computes (compile weightMachine) 2146 (dataWord t) (weightedOutput h) := by
  obtain ⟨_,l,p⟩ := weightMachine_run h
  exact raw_correct p (l.trans (weightClock h))

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
open Finset

def rowQuota (ws : List ℕ) (p : ℕ) :=
  ws.sum+1 - (if p = 3 then ws.sum else prior ws p) / p

def rawRows (ds ws : List ℕ) := ws ++ ds.map (prior ws) ++
  (3::ds).flatMap (fun p => List.replicate (rowQuota ws p) p)

variable {V : Type} [Fintype V] [DecidableEq V] {D : Finset ℕ} {E : ℕ → Finset V} {w : V → ℕ}

omit [DecidableEq V] in theorem width_total (lab : Labelling D E w) (pr : ∀ p ∈ D,3 < p) :
    width D E w = (∑ v,w v)+1 := by
  have eq : (insert 3 D : Finset ℕ).sup (reserve E w) = (∑ v,w v)/3 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro p hp
      rcases mem_insert.mp hp with rfl|a
      · simp [reserve]
      rw [reserve,ite_eq_right (pr p a).ne']
      exact (Nat.div_le_div_left (pr p a).le (by decide)).trans
        (Nat.div_le_div_right (sum_le_sum_of_subset (subset_univ _)))
    · simp [reserve]
  rw [width,eq,Nat.mul_div_cancel' lab.total]

theorem row_sums (vs : List V) (nd : vs.Nodup) (all : vs.toFinset = univ)
    (lab : Labelling D E w) :
    (vs.map w).sum = ∑ v,w v ∧ ∀ p ∈ D,prior (vs.map w) p = mass E w p := by
  constructor
  · rw [← List.sum_toFinset w nd,all]
  intro p hp
  rw [prior,List.map_map,← List.sum_toFinset _ nd,all,mass]
  have e : E p = univ.filter (fun v => p ∣ w v) := by ext v;simp [lab.inc v p hp]
  rw [e,sum_filter];rfl

theorem countBlock {α : Type} (l : List α) (f : α → List ℕ) (a : ℕ) :
    (l.flatMap f).count a = (l.map fun i => (f i).count a).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem countValues {α : Type} (l : List α) (f : α → ℕ) (a : ℕ) :
    (l.map f).count a = (l.map fun i => if f i = a then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.count_cons,ih,add_comm]

theorem rowsPerm (ds : List ℕ) (dn : ds.Nodup) (de : ds.toFinset = D)
    (vs : List V) (nd : vs.Nodup) (all : vs.toFinset = univ)
    (lab : Labelling D E w) (pr : ∀ p ∈ D,3 < p)
    (b : Batch) (e : Rows D E w ≃ Fin b.B) (he : ∀ i,b.L (e i) = rowLength D E w i) :
    (rawRows ds (vs.map w)).Perm (List.ofFn b.L) := by
  obtain ⟨tot,m⟩ := row_sums vs nd all lab
  have dn' : (3::ds).Nodup := List.nodup_cons.mpr ⟨fun h =>
    (lt_irrefl 3) (pr 3 (by rw [← de];exact List.mem_toFinset.mpr h)),dn⟩
  have eq : (3::ds).toFinset = insert 3 D := by simp [de]
  apply List.perm_iff_count.mpr
  intro a
  rw [rawRows,List.count_append,List.count_append,countValues,countValues,countBlock,
    ← List.sum_toFinset _ nd,← List.sum_toFinset _ dn,← List.sum_toFinset _ dn',
    all,de,eq,List.count_ofFn,← show (∑ i, if b.L i = a then 1 else 0 : ℕ) = (univ.filter fun i => b.L i = a).card by rw [sum_boole,Nat.cast_id],← Equiv.sum_comp e]
  simp only [he,Fintype.sum_sum_type,rowLength,Sum.elim_inl,Sum.elim_inr,Fintype.sum_sigma,
    label,add_assoc]
  congr 1
  congr 1
  · rw [← sum_attach D]
    apply sum_congr rfl
    intro j _
    rw [m _ j.property];rfl
  · rw [← sum_attach (insert 3 D)]
    apply sum_congr rfl
    intro j _
    have z : rowQuota (vs.map w) j.val = width D E w - reserve E w j.val := by
      rw [rowQuota,width_total lab pr,reserve,tot]
      rcases mem_insert.mp j.property with h|h
      · simp [h]
      · rw [m _ h]
    rw [z]
    by_cases hj : j.val = a <;> simp [hj,List.count_replicate]

def descending (l : List ℕ) := l.mergeSort (fun a b => decide (b ≤ a))

theorem descending_eq (l : List ℕ) (b : Batch) (p : l.Perm (List.ofFn b.L)) :
    descending l = List.ofFn b.L := by
  apply List.Perm.eq_of_pairwise (le:=fun a b => b ≤ a) (fun _ _ _ _ x y => le_antisymm y x)
  · have u := List.pairwise_mergeSort (le:=fun a b : ℕ => decide (b ≤ a))
      (by simp;intros;omega) (by simp;intros;omega) l
    simpa [descending] using u
  · exact List.pairwise_ofFn.mpr fun _ _ h => b.sorted h.le
  · exact (List.mergeSort_perm _ _).trans p

omit [DecidableEq V] in
theorem reindexCover {J : Type} [Fintype J] (F : J → Finset V) (e : ↥D ≃ J)
    (atD : ∀ p (hp : p ∈ D), E p = F (e ⟨p,hp⟩)) :
    covers D E ↔ exactCover F := by
  classical
  constructor
  · rintro ⟨f,fd,h⟩
    refine ⟨fun j => (univ.filter fun v => f v = (e.symm j).val) = F j,?_⟩
    intro v
    let p : ↥D := ⟨f v,fd v⟩
    have hv : v ∈ univ.filter (fun u => f u = p.val) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have eq := (h p.val p.property).resolve_right (fun z => by rw [z] at hv;simp at hv)
    rw [atD _ p.property] at eq
    refine ⟨e p,⟨by simpa using eq,eq ▸ hv⟩,?_⟩
    rintro j ⟨hj,hv'⟩
    rw [← hj] at hv'
    apply e.symm.injective
    rw [e.symm_apply_apply]
    exact Subtype.ext (mem_filter.mp hv').2.symm
  · rintro ⟨pick,h⟩
    choose g hg hu using h
    refine ⟨fun v => (e.symm (g v)).val,fun v => (e.symm (g v)).property,?_⟩
    intro p hp
    let j := e (⟨p,hp⟩ : ↥D)
    have eq (v) : (e.symm (g v)).val = p ↔ g v = j :=
      ⟨fun a => e.symm_apply_eq.mp (Subtype.ext a),fun a => by simp [a,j]⟩
    by_cases yes : pick j
    · left
      rw [atD p hp]
      ext v
      simp only [mem_filter,mem_univ,true_and,eq]
      exact ⟨fun a => by change v ∈ F j;rw [← a];exact (hg v).2,fun a => (hu v j ⟨yes,a⟩).symm⟩
    · right
      apply eq_empty_of_forall_notMem
      intro v hv
      exact yes ((eq v).mp (mem_filter.mp hv).2 ▸ (hg v).1)

theorem sortedReduction {t : Triples} (h : 0 ∉ counts t) :
    let ds := primeList (labelsNeeded t)
    let ws := deterministicList h
    ∃ b : Batch, b.W = ws.sum+1 ∧ List.ofFn b.L = descending (rawRows ds ws) ∧
      (feasible (makeInstance b (insert 3 ds.toFinset) ds.length (univ.sup b.L)) ↔ packs t) := by
  let ds := primeList (labelsNeeded t)
  let D := ds.toFinset
  have : Nonempty (Vertex t) := ⟨Sum.inl ⟨⟨0,by have := t.many;omega⟩,0⟩⟩
  obtain ⟨E,ag,w,ew,_,lab⟩ := deterministicList_spec h
  have atD (p) (hp : p ∈ D) : E p = expanded h ((assignment h).symm ⟨p,hp⟩) := by
    rw [← ag,Equiv.apply_symm_apply]
  have pr (p) (hp : p ∈ D) : Nat.Prime p ∧ 3 < p :=
    ⟨((primeList_spec _).2 p hp).1,((primeList_spec _).2 p hp).2.1⟩
  obtain ⟨b,bw,⟨e,he⟩,ok⟩ := compileLabels D E w lab
    (fun p hp => by rw [atD p hp];exact (expanded_facts h).1 _) pr
  have dn : ds.Nodup := (primeList_sorted _).imp (fun z => ne_of_lt z)
  have av : (vertexOrder t).toFinset = univ := by ext v;simp [vertexOrder_mem]
  have perm := rowsPerm ds dn rfl _ (vertexOrder_nd t) av lab (fun p hp => (pr p hp).2) b e he
  have tot := (row_sums _ (vertexOrder_nd t) av lab).1
  rw [ew] at perm tot
  refine ⟨b,?_,(descending_eq _ b perm).symm,?_⟩
  · rw [bw,width_total lab (fun p hp => (pr p hp).2),tot]
  · rw [← List.toFinset_card_of_nodup dn]
    exact ok.trans ((reindexCover _ (assignment h).symm atD).trans (expanded_iff h))

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def ltFlag (h : Heads) : Stacks := ![(h 2 == some true) :: keep h 0,keep h 1,keep h 2]
def ltFields : Code :=
  .seq cancel (.seq (.atom ltFlag) (.seq drain (.atom fun h => ![keep h 0,[],[]])))

theorem ltFields_run (x y : ℕ) (r a : Word) :
    Runs ltFields ![r,unary x ++ a,unary y] ![decide (x<y) :: r,a,[]]
      (2*max x y+4) := by
  have eq : applyTop ltFlag ![r,unary (x-y) ++ a,unary (y-x)] =
      ![decide (x<y) :: r,unary (x-y) ++ a,unary (y-x)] := by
    have test (n : ℕ) : ((unary n).head? == some true) = decide (0<n) := by
      cases n <;> simp [unary,List.replicate_succ]
    funext i
    fin_cases i
    · change (((unary (y-x)).head? == some true) :: r.head?.toList) ++ r.tail = decide (x<y) :: r
      rw [test,show decide (0 < y-x) = decide (x < y) by apply Bool.eq_iff_iff.mpr;simp]
      cases r <;> rfl
    · exact congrFun (unchanged ![r,unary (x-y) ++ a,unary (y-x)]) 1
    · exact congrFun (unchanged ![r,unary (x-y) ++ a,unary (y-x)]) 2
  rw [show 2*max x y+4 = 2*min x y+1+(1+(2*max (x-y) (y-x)+1+1)) by omega]
  refine Runs.seq (cancel_run x y r a) (Runs.seq (Runs.atom _ _) ?_)
  rw [eq]
  refine Runs.seq (drain_run _ _ _ _) ?_
  apply atomEq;funext i;fin_cases i <;> rfl

def nextLarger := Code.seq (grab [1,0]) (.seq (push [] [] [false])
  (.seq (marks true) (.seq popOne ltFields)))

theorem nextLarger_run (x y : ℕ) (r a : Word) :
    let w := unary x ++ (unary y ++ r)
    ∃ k ≤ 15*(x+y+3), Runs nextLarger ![w,a,[]] ![decide (x<y) :: w,a,[]] k := by
  let w := unary x ++ (unary y ++ r)
  obtain ⟨_,l,p⟩ := grab_run [x,y] r a [1,0] (by simp)
  rw [show ([x,y].flatMap unary).length = x+y+2 by simp [unary];omega] at l
  simp at l
  simp [List.append_assoc] at p
  have q := marks_run true y w (unary x ++ a) [false]
  simp only [ite_true] at q
  have u : Runs popOne ![w,false :: (unary x ++ a),unary y] ![w,unary x ++ a,unary y] 1 := by
    apply atomEq;funext i;fin_cases i <;> unfold w <;> cases x <;> cases y <;> simp [unary,List.replicate_succ,applyTop,keep,heads]
  exact ⟨_,by omega,Runs.seq p (Runs.seq (push_run [] [] [false] w _ [])
    (Runs.seq q (Runs.seq u (ltFields_run x y w a))))⟩

def advanceRow := Code.seq (grab [0,1]) (.seq discard (.seq discard raiseField))

theorem advanceRow_run (x y : ℕ) (r a : Word) :
    ∃ k ≤ 16*(x+y+3), Runs advanceRow ![unary x ++ (unary y ++ r),a,[]]
      ![unary x ++ r,unary y ++ a,[]] k := by
  obtain ⟨_,l,p⟩ := grab_run [x,y] r a [0,1] (by simp)
  rw [show ([x,y].flatMap unary).length = x+y+2 by simp [unary];omega] at l
  simp at l
  simp [List.append_assoc] at p
  obtain ⟨_,d,q⟩ := discard_run x (unary y ++ r) (unary x ++ (unary y ++ a))
  obtain ⟨_,g,u⟩ := discard_run y r (unary x ++ (unary y ++ a))
  exact ⟨_,by omega,Runs.seq p (Runs.seq q (Runs.seq u (raiseField_run x r _)))⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def rowTape (xs : List ℕ) (r : Word) := xs.flatMap unary ++ false :: r
def beforeRow (x y : ℕ) := y ≤ x
instance : DecidableRel beforeRow := fun x y => inferInstanceAs (Decidable (y ≤ x))

def seekRow := Code.loop (fun h => h 0 == some true)
  (.seq dropHead (.seq advanceRow nextLarger))

theorem lookRow (x : ℕ) (xs : List ℕ) (r a : Word) :
    ∃ k ≤ 15*(x+xs.headD 0+3), Runs nextLarger ![unary x ++ rowTape xs r,a,[]]
      ![decide (x<xs.headD 0) :: (unary x ++ rowTape xs r),a,[]] k := by
  cases xs with
  | nil => exact nextLarger_run x 0 r a
  | cons y ys =>
    rw [show rowTape (y::ys) r = unary y ++ rowTape ys r by simp [rowTape,List.append_assoc]]
    exact nextLarger_run x y _ a

theorem seekRow_run (x : ℕ) (xs : List ℕ) (r a : Word) (B : ℕ)
    (bx : x ≤ B) (bd : ∀ y ∈ xs,y ≤ B) :
    ∃ us vs : List ℕ, us ++ vs = xs ∧ us ++ x::vs = xs.orderedInsert beforeRow x ∧
      ∃ k ≤ xs.length*(32*(2*B+3)+2)+1, Runs seekRow
        ![decide (x<xs.headD 0) :: (unary x ++ rowTape xs r),a,[]]
        ![false :: (unary x ++ rowTape vs r),us.reverse.flatMap unary ++ a,[]] k := by
  induction xs generalizing a with
  | nil =>
    simp only [List.headD_nil, Nat.not_lt_zero,decide_false]
    exact ⟨[],[],rfl,rfl,1,by simp,Runs.stop rfl⟩
  | cons y ys ih =>
    simp only [List.headD_cons]
    by_cases h : x < y
    · have by' := bd y (by simp)
      have bz : ys.headD 0 ≤ B := by
        cases ys with
        | nil => exact Nat.zero_le _
        | cons z zs => exact bd z (by simp)
      obtain ⟨us,vs,e,f,_,m,u⟩ := ih (unary y ++ a) (fun z hz => bd z (by simp [hz]))
      obtain ⟨_,d,p⟩ := advanceRow_run x y (rowTape ys r) a
      obtain ⟨_,g,q⟩ := lookRow x ys r (unary y ++ a)
      refine ⟨y::us,vs,by simp [e],?_,?_⟩
      · rw [List.orderedInsert_of_not_le beforeRow ys (not_le_of_gt h)]
        simp [f]
      simp only [h,decide_true];rw [show rowTape (y::ys) r = unary y ++ rowTape ys r by simp [rowTape,List.append_assoc],
        List.length_cons,Nat.succ_mul ys.length]
      simp only [List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.append_assoc]
      exact ⟨_,by omega,Runs.more rfl (Runs.seq (drop_run _ _ _) (Runs.seq p q)) u⟩
    · simp only [h,decide_false]
      exact ⟨[],y::ys,rfl,by simp [List.orderedInsert,beforeRow,le_of_not_gt h],1,by omega,Runs.stop rfl⟩


def rewindRows := Code.loop (fun h => (h 1).isSome) raiseField
theorem rewindRows_run (us : List ℕ) (r : Word) (B : ℕ) (bd : ∀ x ∈ us,x ≤ B) :
    ∃ k ≤ us.length*(2*B+4)+1, Runs rewindRows ![r,us.reverse.flatMap unary ++ [],[]]
      ![us.flatMap unary ++ r,[],[]] k := by
  induction us using List.reverseRecOn generalizing r with
  | nil => exact ⟨1,by simp,Runs.stop rfl⟩
  | append_singleton xs y ih =>
    have by' := bd y (by simp)
    obtain ⟨_,l,p⟩ := ih (unary y ++ r) (fun z hz => bd z (by simp [hz]))
    have e (w : Word) : (unary y ++ w).head?.isSome = true := by
      cases y <;> simp [unary,List.replicate_succ]
    rw [List.length_append,List.length_singleton,Nat.succ_mul xs.length]
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.flatMap_cons,
      List.flatMap_append,List.flatMap_nil,List.append_nil,List.append_assoc]
    rw [List.append_nil] at p
    exact ⟨_,by omega,Runs.more (e _) (raiseField_run y r _) p⟩

def insertRow := Code.seq nextLarger (.seq seekRow (.seq dropHead rewindRows))
def insertionCost (n B : ℕ) := 15*(2*B+3)+(n*(32*(2*B+3)+2)+1+(1+(n*(2*B+4)+1)))

theorem insertRow_run (x : ℕ) (xs : List ℕ) (r : Word) (B : ℕ)
    (bx : x ≤ B) (bd : ∀ y ∈ xs,y ≤ B) :
    ∃ k ≤ insertionCost xs.length B, Runs insertRow ![unary x ++ rowTape xs r,[],[]]
      ![rowTape (xs.orderedInsert beforeRow x) r,[],[]] k := by
  have h : xs.headD 0 ≤ B := by
    cases xs with
    | nil => exact Nat.zero_le _
    | cons z zs => exact bd z (by simp)
  obtain ⟨_,l,p⟩ := lookRow x xs r []
  obtain ⟨us,vs,e,f,_,m,q⟩ := seekRow_run x xs r [] B bx bd
  obtain ⟨_,d,u⟩ := rewindRows_run us (unary x ++ rowTape vs r) B
    (fun y hy => bd y (by rw [← e];simp [hy]))
  have v : us.length*(2*B+4) ≤ xs.length*(2*B+4) :=
    Nat.mul_le_mul_right _ (by rw [← e,List.length_append];omega)
  rw [← f,show rowTape (us ++ x::vs) r = us.flatMap unary ++ (unary x ++ rowTape vs r)
    by simp [rowTape,List.append_assoc]]
  exact ⟨_,by unfold insertionCost;omega,Runs.seq p (Runs.seq q (Runs.seq (drop_run _ _ _) u))⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

local instance : Std.Total beforeRow := ⟨fun a b => le_total b a⟩
local instance : IsTrans ℕ beforeRow := ⟨fun _ _ _ h g => le_trans g h⟩

def sortLoop := Code.loop (fun h => (h 2).isSome)
  (.seq (push [false] [] []) (.seq readPairs (.seq peel (.seq peel
    (.seq (push [] [] [false,true]) (.seq (spareLast insertRow) (.seq peel peel)))))))
def sortStep (N B : ℕ) := 3*B+12+9*insertionCost N B

theorem sortLoop_run (xs ys : List ℕ) (r : Word) (N B : ℕ)
    (len : xs.length+ys.length ≤ N) (bd : ∀ y ∈ xs ++ ys,y ≤ B) (ord : ys.Pairwise beforeRow) :
    ∃ zs : List ℕ, zs.Perm (xs.reverse ++ ys) ∧ zs.Pairwise beforeRow ∧
    ∃ k ≤ xs.length*sortStep N B+1, Runs sortLoop
      ![rowTape ys r,[],xs.flatMap (fun x => wrap [] (unary x))]
      ![rowTape zs r,[],[]] k := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,by simp,ord,1,by simp,Runs.stop rfl⟩
  | cons x xs ih =>
    let b := xs.flatMap (fun x => wrap [] (unary x))
    let w := rowTape ys r
    have bx := bd x (by simp)
    have del (x : Bool) (v a : Word) : Runs peel ![v,[],x :: a] ![v,[],a] 1 := by
      apply atomEq;funext i;fin_cases i <;> cases v <;> rfl
    have eq : (x::xs).flatMap (fun x => wrap [] (unary x)) = wrap b (unary x) := by
      simp [wrap,b,List.append_assoc]
    have h : (wrap b (unary x)).head?.isSome = true := by
      cases x <;> simp [wrap,frameAux,unary,List.replicate_succ]
    obtain ⟨_,g,p⟩ := insertRow_run x ys r B bx (fun y hy => bd y (by simp [hy]))
    obtain ⟨_,l,q⟩ := spareLast_run p b
    rw [List.length_cons] at len
    have perm := List.perm_orderedInsert beforeRow x ys
    obtain ⟨zs,e,o,_,m,u⟩ := ih (ys.orderedInsert beforeRow x)
      (by rw [List.orderedInsert_length];omega)
      (by intro y hy;apply bd;simp only [List.mem_append,perm.mem_iff,List.mem_cons] at *;tauto)
      (List.Pairwise.orderedInsert x ys ord)
    refine ⟨zs,by simpa [List.append_assoc] using e.trans (perm.append_left xs.reverse),o,?_⟩
    have cap : insertionCost ys.length B ≤ insertionCost N B := by
      unfold insertionCost;gcongr <;> omega
    rw [eq,List.length_cons,Nat.succ_mul xs.length]
    exact ⟨_,by unfold sortStep at *;omega,Runs.more h (Runs.seq (push_run [false] [] [] w [] _)
      (Runs.seq (readPairs_run x w b) (Runs.seq (del false _ _) (Runs.seq (del true _ _) q)))) u⟩

theorem sortRows_run (xs : List ℕ) (r : Word) (B : ℕ) (bd : ∀ y ∈ xs,y ≤ B) :
    ∃ k ≤ xs.length*sortStep xs.length B+1, Runs sortLoop
      ![false :: r,[],xs.flatMap (fun x => wrap [] (unary x))]
      ![rowTape (descending xs) r,[],[]] k := by
  obtain ⟨zs,e,o,_,l,p⟩ := sortLoop_run xs [] r xs.length B (by simp) (by simpa) (by simp)
  rw [List.append_nil] at e
  have u := List.pairwise_mergeSort (le:=fun a b : ℕ => decide (b ≤ a))
    (by simp;intros;omega) (by simp;intros;omega) xs
  have eq : zs = descending xs := List.Perm.eq_of_pairwise (le:=beforeRow)
    (fun _ _ _ _ x y => le_antisymm y x) o (by simp only [decide_eq_true_eq] at u;exact u)
    ((e.trans (List.reverse_perm xs)).trans (List.mergeSort_perm _ _).symm)
  rw [← eq]
  exact ⟨_,l,p⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

theorem emitMapped (xs : List ℕ) (f : ℕ → ℕ) (body : Code) (C : ℕ) (r a : Word)
    (step : ∀ i (hi : i < xs.length) (z : Word), ∃ k ≤ C,
      Runs body ![unary i ++ r,z,[]] ![unary i ++ r,unary (f xs[i]) ++ z,[]] k) :
    ∃ k ≤ xs.length*(C+2)+2, Runs (down body) ![unary xs.length ++ r,a,[]]
      ![r,(xs.map f).flatMap unary ++ a,[]] k := by
  let get := fun i : ℕ => xs[i]?.getD 0
  have eq : (List.range xs.length).map get = xs := by
    apply List.ext_getElem
    · simp
    · intro i _ hi;simp [get,hi]
  obtain ⟨_,l,p⟩ := down_run body xs.length C r ((unary ∘ f) ∘ get)
    (fun i hi z => by simpa [get,hi] using step i hi z) a
  unfold Function.comp at p;rw [← List.flatMap_map get (fun x => unary (f x)),eq,← List.flatMap_map f unary] at p
  exact ⟨_,l,p⟩

theorem fieldCap (xs : List ℕ) (x : ℕ) (h : x ∈ xs) : x ≤ (xs.flatMap unary).length := by
  have u := List.single_le_sum (l:=xs.map (fun y => (unary y).length))
    (by intro i _;exact Nat.zero_le _) _ (List.mem_map_of_mem (f:=fun y => (unary y).length) h)
  rw [List.length_flatMap]
  exact le_trans (by simp [unary]) u

def emitVertices := down (.seq (indexedField 0) (.seq (push [] [false] []) readField))

theorem emitVertices_run (ws : List ℕ) (r a : Word) :
    let w := ws.flatMap unary ++ r
    ∃ k ≤ ws.length*(10*ws.length+8*(ws.flatMap unary).length+22)+2,
      Runs emitVertices ![unary ws.length ++ w,a,[]] ![w,ws.flatMap unary ++ a,[]] k := by
  let w := ws.flatMap unary ++ r
  have f (i : ℕ) (hi : i < ws.length) (z : Word) :
      ∃ k ≤ 10*ws.length+8*(ws.flatMap unary).length+20,
        Runs (.seq (indexedField 0) (.seq (push [] [false] []) readField))
          ![unary i ++ w,z,[]] ![unary i ++ w,unary ws[i] ++ z,[]] k := by
    obtain ⟨_,l,p⟩ := indexedField_run [] ws i hi r z
    simp only [List.flatMap_nil,List.nil_append,List.length_nil] at p l
    have b := fieldCap ws ws[i] (List.getElem_mem hi)
    have u := readField_run ws[i] (unary i ++ w) (false :: z) []
    rw [show List.replicate ws[i] true ++ false :: z = unary ws[i] ++ z by simp [unary]] at u
    exact ⟨_,by omega,Runs.seq p (Runs.seq (push_run [] [false] [] _ z []) u)⟩
  simpa [emitVertices,w] using emitMapped ws id _ _ w a f

def massBody := replayMain (.seq (labelAt 0) (.seq (grab [0,2]) (.seq (clearFields 3)
  (.seq raiseField (.seq raiseField priorScan)))))

theorem massBody_run (ws ds : List ℕ) (i : ℕ) (hi : i < ds.length) (pos : 0 < ds[i]) (r a : Word) :
    let w := labelInput i [] ws ds r
    let N := w.length
    ∃ k ≤ 1000*N+900+9*priorBudget ws ds[i],
      Runs massBody ![w,a,[]] ![w,unary (prior ws ds[i]) ++ a,[]] k := by
  let y := ds.flatMap unary ++ r
  let t := ws.flatMap unary ++ y
  let w := labelInput i [] ws ds r
  let p := ds[i]
  obtain ⟨_,l,u⟩ := labelAt_run [] ws ds i hi r a
  obtain ⟨_,m,v⟩ := grab_run [p,i,ws.length] t a [0,2] (by simp)
  obtain ⟨_,d,q⟩ := clearFields_run [p,i,ws.length] t (unary p ++ (unary ws.length ++ a))
  have eq : [p,i,ws.length].flatMap unary ++ t = unary p ++ w := by
    simp [w,labelInput,t,y,List.append_assoc]
  rw [eq] at v q
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.append_assoc] at v q
  obtain ⟨_,g,z⟩ := priorScan_run ws p pos y a
  obtain ⟨_,b,j⟩ := replayMain_run (Runs.seq u (Runs.seq v (Runs.seq q
    (Runs.seq (raiseField_run p t _) (Runs.seq (raiseField_run ws.length _ a) z))))) rfl
  have c := fieldCap ds p (List.getElem_mem hi)
  have len : ([p,i,ws.length].flatMap unary).length = p+i+ws.length+3 := by simp [unary];omega
  rw [len] at m d
  simp only [List.length_cons,List.length_nil] at m
  refine ⟨_,?_,j⟩
  simp [labelInput,y,unary] at c l b ⊢
  unfold p at *
  omega

def massCost (N : ℕ) := 1000*N+900+9*(N*(50*N+58)+3)
def plainRows := Code.seq (down massBody) emitVertices

theorem plainRows_run (ws ds : List ℕ) (pos : ∀ p ∈ ds,0 < p) (r a : Word) :
    let w := weightTable ds ws r
    let N := w.length
    ∃ k ≤ ds.length*(massCost N+2)+2+(ws.length*(10*ws.length+8*(ws.flatMap unary).length+22)+2),
      Runs plainRows ![w,a,[]] ![ws.flatMap unary ++ (ds.flatMap unary ++ r),
        (ws ++ ds.map (prior ws)).flatMap unary ++ a,[]] k := by
  let w := weightTable ds ws r
  let t := unary ws.length ++ (ws.flatMap unary ++ (ds.flatMap unary ++ r))
  have e : w = unary ds.length ++ t := by simp [w,t,weightTable,labelTail,List.append_assoc]
  have step (i : ℕ) (hi : i < ds.length) (z : Word) :
      ∃ k ≤ massCost w.length, Runs massBody ![unary i ++ t,z,[]]
        ![unary i ++ t,unary (prior ws ds[i]) ++ z,[]] k := by
    obtain ⟨_,l,p⟩ := massBody_run ws ds i hi (pos _ (List.getElem_mem hi)) r z
    rw [show labelInput i [] ws ds r = unary i ++ t by simp [labelInput,t,List.append_assoc]] at l p
    have u := fieldCap ds ds[i] (List.getElem_mem hi)
    have len : w.length = ds.length+1+(ws.length+1+((ws.flatMap unary).length+
        ((ds.flatMap unary).length+r.length))) := by rw [e];simp [t,unary];omega
    have v : (unary i ++ t).length ≤ w.length := by
      rw [e];simp only [List.length_append,show ∀ x, (unary x).length = x+1 by simp [unary]];omega
    refine ⟨_,l.trans ?_,p⟩
    unfold massCost priorBudget
    have g : ws.length*(14*ws.length+10*ds[i]+26*(ws.flatMap unary).length+58) ≤
        w.length*(50*w.length+58) := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨_,l,p⟩ := emitMapped ds (prior ws) massBody _ t a step
  rw [← e] at p
  obtain ⟨_,d,q⟩ := emitVertices_run ws (ds.flatMap unary ++ r) ((ds.map (prior ws)).flatMap unary ++ a)
  rw [List.flatMap_append,List.append_assoc]
  exact ⟨_,Nat.add_le_add l d,Runs.seq p q⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def packMarks := Code.loop (fun h => h 1 == some true)
  (.atom fun h => ![keep h 0,[],true :: true :: keep h 2])

theorem packMarks_run (x : ℕ) (r a b : Word) :
    Runs packMarks ![r,unary x ++ a,true :: false :: false :: true :: b]
      ![r,false :: a,wrap b (unary x)] (2*x+1) := by
  suffices aux : ∀ j : ℕ, Runs packMarks ![r,unary x ++ a,wrap b (unary j)]
      ![r,false :: a,wrap b (unary (x+j))] (2*x+1) by exact aux 0
  induction x with
  | zero => intro j;rw [Nat.zero_add];exact Runs.stop rfl
  | succ x ih =>
    intro j
    have e (n) : wrap b (unary (n+1)) = true :: true :: wrap b (unary n) := by
      simp [wrap,frameAux,unary,List.replicate_succ]
    rw [show unary (x+1) ++ a = true :: (unary x ++ a) by simp [unary,List.replicate_succ],
      show x+1+j = x+(j+1) by omega,show 2*(x+1)+1 = 1+1+(2*x+1) by omega]
    refine Runs.more rfl (atomEq ?_) (ih (j+1))
    rw [e]
    funext i;fin_cases i <;> cases r <;> cases wrap b (unary j) <;> rfl

def packRows := Code.loop (fun h => (h 1).isSome)
  (.seq (push [] [] [true,false,false,true]) (.seq packMarks popOne))

theorem packRows_run (xs : List ℕ) (r b : Word) :
    ∃ k ≤ 2*xs.sum+4*xs.length+1, Runs packRows ![r,xs.flatMap unary,b]
      ![r,[],xs.reverse.flatMap (fun x => wrap [] (unary x)) ++ b] k := by
  induction xs generalizing b with
  | nil => exact ⟨1,by simp,Runs.stop rfl⟩
  | cons x xs ih =>
    obtain ⟨_,l,p⟩ := ih (wrap b (unary x))
    have q : Runs popOne ![r,false :: xs.flatMap unary,wrap b (unary x)]
        ![r,xs.flatMap unary,wrap b (unary x)] 1 := by
      apply atomEq;funext i;fin_cases i <;> cases r <;> cases wrap b (unary x) <;> rfl
    have e : (unary x ++ xs.flatMap unary).head?.isSome = true := by
      cases x <;> simp [unary,List.replicate_succ]
    rw [List.flatMap_cons,List.reverse_cons,List.flatMap_append,List.append_assoc,
      show [x].flatMap (fun x => wrap [] (unary x)) ++ b = wrap b (unary x) by simp [wrap,List.append_assoc],
      List.length_cons,List.sum_cons]
    exact ⟨_,by omega,Runs.more e (Runs.seq (push_run [] [] [true,false,false,true] r _ b)
      (Runs.seq (packMarks_run x r _ b) q)) p⟩

def sortFields := Code.seq packRows (.seq (push [false] [] []) sortLoop)

theorem sortFields_run (xs : List ℕ) (r : Word) :
    ∃ k ≤ 2*xs.sum+4*xs.length+1+(1+(xs.length*sortStep xs.length xs.sum+1)),
      Runs sortFields ![r,xs.flatMap unary,[]] ![rowTape (descending xs) r,[],[]] k := by
  obtain ⟨_,d,p⟩ := packRows_run xs r []
  rw [List.append_nil] at p
  have bd (y : ℕ) (hy : y ∈ xs.reverse) : y ≤ xs.sum :=
    List.single_le_sum (by intro i _;exact Nat.zero_le _) _ (List.mem_reverse.mp hy)
  obtain ⟨zs,e,o,_,l,q⟩ := sortLoop_run xs.reverse [] r xs.length xs.sum
    (by simp) (by simpa using bd) (by simp)
  rw [List.reverse_reverse,List.append_nil] at e
  have u := List.pairwise_mergeSort (le:=fun a b : ℕ => decide (b ≤ a))
    (by simp;intros;omega) (by simp;intros;omega) xs
  have eq : zs = descending xs := List.Perm.eq_of_pairwise (le:=beforeRow)
    (fun _ _ _ _ x y => le_antisymm y x) o (by simp only [decide_eq_true_eq] at u;exact u)
    (e.trans (List.mergeSort_perm _ _).symm)
  rw [eq] at q
  rw [List.length_reverse] at l
  exact ⟨_,by omega,Runs.seq p (Runs.seq (push_run [false] [] [] r [] _) q)⟩

def anchorValues (ds ws : List ℕ) :=
  (3::ds).flatMap (fun p => List.replicate (rowQuota ws p) p)

def assembleRows := Code.seq (replayMain plainRows) sortFields

theorem assembleRows_run (ws ds : List ℕ) (pos : ∀ p ∈ ds,0 < p) (r : Word) :
    let w := weightTable ds ws r
    let N := w.length
    let xs := rawRows ds ws
    let c := ds.length*(massCost N+2)+2+(ws.length*(10*ws.length+8*(ws.flatMap unary).length+22)+2)
    ∃ k ≤ 9*(8*N+5)+3+9*(c+(2*N+1))+2+
      (2*xs.sum+4*xs.length+1+(1+(xs.length*sortStep xs.length xs.sum+1))),
      Runs assembleRows ![w,(anchorValues ds ws).flatMap unary,[]]
        ![rowTape (descending xs) w,[],[]] k := by
  obtain ⟨_,l,p⟩ := plainRows_run ws ds pos r ((anchorValues ds ws).flatMap unary)
  obtain ⟨_,m,q⟩ := replayMain_run p rfl
  rw [← List.flatMap_append] at q
  obtain ⟨_,g,u⟩ := sortFields_run (rawRows ds ws) (weightTable ds ws r)
  have d : (ws.flatMap unary ++ (ds.flatMap unary ++ r)).length ≤ (weightTable ds ws r).length := by
    unfold weightTable labelTail
    simp only [List.length_append]
    omega
  exact ⟨_,Nat.add_le_add (by omega) g,Runs.seq q u⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def consumeBlock := Code.loop (fun h => h 1 == some true)
  (.atom fun h => ![[],[],true :: keep h 2])

theorem consumeBlock_run (d : ℕ) (r a b : Word) :
    Runs consumeBlock ![List.replicate d true ++ r,unary d ++ a,b]
      ![r,false :: a,List.replicate d true ++ b] (2*d+1) := by
  induction d generalizing b with
  | zero => exact Runs.stop rfl
  | succ d ih =>
    have e : List.replicate (d+1) true ++ b = List.replicate d true ++ (true :: b) := by
      rw [List.replicate_succ',List.append_assoc];rfl
    rw [show 2*(d+1)+1 = 1+1+(2*d+1) by omega,e,List.replicate_succ,List.cons_append,
      show unary (d+1) ++ a = true :: (unary d ++ a) by simp [unary,List.replicate_succ]]
    refine Runs.more rfl (atomEq ?_) (ih (true :: b))
    funext i;fin_cases i <;> cases b <;> rfl

def chargeQuota := Code.loop (fun h => h 0 == some true)
  (.seq consumeBlock (.seq popOne (.seq popOne (.seq (push [] [false] []) (shuttle true)))))

theorem chargeQuota_run (d q W : ℕ) (hd : 0 < d) (hq : q ≤ W) (r a : Word) :
    Runs chargeQuota ![unary (q*d) ++ r,unary d ++ (unary W ++ a),[]]
      ![false :: r,unary d ++ (unary (W-q) ++ a),[]] (q*(4*d+6)+1) := by
  induction q generalizing W with
  | zero => simp only [Nat.zero_mul,Nat.sub_zero];exact Runs.stop rfl
  | succ q ih =>
    cases W with
    | zero => omega
    | succ W =>
      let v := unary (q*d) ++ r
      let u := unary W ++ a
      let b := List.replicate d true
      have e : unary ((q+1)*d) ++ r = List.replicate d true ++ v := by
        rw [Nat.succ_mul,Nat.add_comm];simp only [v,unary,List.replicate_add,List.append_assoc]
      have pop (x : Bool) (z : Word) : Runs popOne ![v,x :: z,b] ![v,z,b] 1 := by
        apply atomEq;funext i;fin_cases i <;> cases v <;> cases b <;> rfl
      have s := shuttle_run true v b (false :: u)
      simp only [ite_true, List.reverse_replicate,List.length_replicate,b] at s
      rw [show List.replicate d true ++ false :: u = unary d ++ u by simp [unary]] at s
      have c := consumeBlock_run d v (true :: u) []
      rw [List.append_nil] at c
      have test : (List.replicate d true ++ v).head? == some true := by
        cases d with
        | zero => omega
        | succ d => simp [List.replicate_succ]
      rw [e,show unary (W+1) ++ a = true :: u by simp [u,unary,List.replicate_succ],
        Nat.succ_sub_succ_eq_sub,show (q+1)*(4*d+6)+1 =
        1+(2*d+1+(1+(1+(1+(2*d+1)))) )+(q*(4*d+6)+1) by rw [Nat.succ_mul];omega]
      exact Runs.more test (Runs.seq c (Runs.seq (pop false _) (Runs.seq (pop true _)
        (Runs.seq (push_run [] [false] [] v u b) s)))) (ih W (by omega))

def issueCopies := Code.seq chargeQuota (.seq dropHead (.seq raiseField
  (.seq raiseField (down (fetch 1)))))

theorem issueCopies_run (d n W : ℕ) (hd : 0 < d) (div : d ∣ n) (cap : n/d ≤ W) (r a : Word) :
    ∃ k ≤ W*(8*d+4*W+20)+2*d+10, Runs issueCopies
      ![unary n ++ r,unary d ++ (unary W ++ a),[]]
      ![unary d ++ r,(List.replicate (W-n/d) d).flatMap unary ++ a,[]] k := by
  let m := W-n/d
  have p := chargeQuota_run d (n/d) W hd cap r a
  rw [Nat.div_mul_cancel div] at p
  obtain ⟨_,l,u⟩ := down_run (fetch 1) m (4*(W+d)+10) (unary d ++ r) (fun _ => unary d)
    (by
      intro i hi z
      have f := fetch_run [i] d r z
      simp at f
      rw [show (unary i).length = i+1 by simp [unary]] at f
      exact ⟨_,by have hm : m ≤ W := Nat.sub_le _ _;omega,f⟩) a
  have eq (j : ℕ) : (List.range j).flatMap (fun _ => unary d) =
      (List.replicate j d).flatMap unary := by
    induction j with
    | zero => simp
    | succ j ih => rw [List.range_succ,List.replicate_succ',List.flatMap_append,List.flatMap_append,ih];rfl
  rw [eq] at u
  have b := Nat.mul_le_mul_right (4*d+6) cap
  have c := Nat.mul_le_mul_right (4*(W+d)+10+2) (show m ≤ W from Nat.sub_le _ _)
  refine ⟨_,?_,Runs.seq p (Runs.seq (drop_run _ _ _) (Runs.seq (raiseField_run d r _)
    (Runs.seq (raiseField_run m _ _) u)))⟩
  have g : m ≤ W := Nat.sub_le _ _
  rw [show W*(8*d+4*W+20) = W*(4*d+6)+W*(4*(W+d)+10+2)+2*W by ring]
  omega

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def totalField := replayMain (.seq discard (.seq (push [] [false] []) (.seq readField
  (.seq (push (unary 1) [] []) (.seq raiseField priorScan)))))

theorem totalField_run (i : ℕ) (ws : List ℕ) (r a : Word) :
    let w := unary i ++ (unary ws.length ++ (ws.flatMap unary ++ r))
    ∃ k ≤ 200*w.length+200+9*priorBudget ws 1, Runs totalField ![w,a,[]]
      ![w,unary ws.sum ++ a,[]] k := by
  let t := ws.flatMap unary ++ r
  obtain ⟨_,l,p⟩ := discard_run i (unary ws.length ++ t) a
  have q := readField_run ws.length t (false :: a) []
  rw [show List.replicate ws.length true ++ false :: a = unary ws.length ++ a by simp [unary]] at q
  obtain ⟨_,d,u⟩ := priorScan_run ws 1 (by decide) r a
  rw [show prior ws 1 = ws.sum by simp [prior]] at u
  obtain ⟨_,m,v⟩ := replayMain_run (Runs.seq p (Runs.seq (push_run [] [false] [] _ a [])
    (Runs.seq q (Runs.seq (push_run (unary 1) [] [] t _ [])
    (Runs.seq (raiseField_run ws.length _ a) u))))) rfl
  refine ⟨_,?_,v⟩
  simp only [t,List.length_append,show ∀ x, (unary x).length = x+1 by simp [unary]] at m ⊢
  omega

theorem priorFacts (ws : List ℕ) (p : ℕ) : p ∣ prior ws p ∧ prior ws p ≤ ws.sum := by
  induction ws with
  | nil => simp [prior]
  | cons x xs ih =>
    rw [show prior (x::xs) p = (if p ∣ x then x else 0)+prior xs p by simp [prior],List.sum_cons]
    split
    · exact ⟨dvd_add (by assumption) ih.1,Nat.add_le_add_left ih.2 _⟩
    · exact ⟨dvd_add (dvd_zero _) ih.1,Nat.add_le_add (Nat.zero_le _) ih.2⟩

def issueField := Code.seq raiseField (.seq issueCopies discard)

theorem issueField_run (d n W : ℕ) (hd : 0 < d) (div : d ∣ n) (cap : n ≤ W) (r a : Word) :
    ∃ k ≤ W*(8*d+4*W+22)+5*d+15, Runs issueField
      ![r,unary n ++ (unary d ++ (unary W ++ a)),[]]
      ![r,(List.replicate (W-n/d) d).flatMap unary ++ a,[]] k := by
  obtain ⟨_,l,p⟩ := issueCopies_run d n W hd div ((Nat.div_le_self _ _).trans cap) r a
  obtain ⟨_,m,q⟩ := discard_run d r ((List.replicate (W-n/d) d).flatMap unary ++ a)
  rw [show W*(8*d+4*W+22) = W*(8*d+4*W+20)+2*W by ring]
  exact ⟨_,by omega,Runs.seq (raiseField_run n r _) (Runs.seq p q)⟩

def anchorBody := Code.seq totalField (.seq (push [] [true] []) (.seq (labelAt 0)
  (.seq (push [] [false] []) (.seq readField (.seq massBody issueField)))))

def anchorCost (N : ℕ) := 2*massCost N+N*(8*N+4*N+22)+8*N+50

theorem anchorBody_run (ws ds : List ℕ) (i : ℕ) (hi : i < ds.length) (hp : 3 < ds[i]) (r a : Word) :
    let w := labelInput i [] ws ds r
    ∃ k ≤ anchorCost w.length, Runs anchorBody ![w,a,[]]
      ![w,(List.replicate (rowQuota ws ds[i]) ds[i]).flatMap unary ++ a,[]] k := by
  let w := labelInput i [] ws ds r
  let p := ds[i]
  let W := ws.sum+1
  obtain ⟨_,l,u⟩ := totalField_run i ws (ds.flatMap unary ++ r) a
  rw [show unary i ++ (unary ws.length ++ (ws.flatMap unary ++ (ds.flatMap unary ++ r))) = w by
    simp [w,labelInput,List.append_assoc]] at u l
  obtain ⟨_,d,q⟩ := labelAt_run [] ws ds i hi r (unary W ++ a)
  have v := readField_run p w (false :: (unary W ++ a)) []
  rw [show List.replicate p true ++ false :: (unary W ++ a) = unary p ++ (unary W ++ a) by simp [unary]] at v
  obtain ⟨_,g,z⟩ := massBody_run ws ds i hi (by omega) r (unary p ++ (unary W ++ a))
  have h := priorFacts ws p
  obtain ⟨_,b,j⟩ := issueField_run p (prior ws p) W (by unfold p;omega) h.1 (by unfold W;omega) w a
  have e : [true] ++ (unary ws.sum ++ a) = unary W ++ a := by simp [W,unary,List.replicate_succ]
  have y := push_run [] [true] [] w (unary ws.sum ++ a) []
  rw [e] at y
  dsimp only
  rw [rowQuota,ite_eq_right hp.ne']
  refine ⟨_,?_,Runs.seq u (Runs.seq y (Runs.seq q (Runs.seq (push_run [] [false] [] _ _ [])
    (Runs.seq v (Runs.seq z j)))))⟩
  have cp := fieldCap ds p (List.getElem_mem hi)
  have len : w.length = i+1+(ws.length+1+((ws.flatMap unary).length+((ds.flatMap unary).length+r.length))) := by
    simp [w,labelInput,unary];omega
  have sum : ws.sum ≤ (ws.flatMap unary).length := by simp [unary]
  have m (x : ℕ) (hx : x ≤ w.length) : priorBudget ws x ≤ w.length*(50*w.length+58)+3 := by
    unfold priorBudget
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) le_rfl
  have m1 := m 1 (by omega)
  have mp := m p (by omega)
  have mw : W*(8*p+4*W+22) ≤ w.length*(8*w.length+4*w.length+22) := by
    unfold W;exact Nat.mul_le_mul (by omega) (by omega)
  unfold anchorCost massCost
  unfold W p w at *
  omega

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def thirdAnchor := Code.seq totalField (.seq (push [] (unary 3 ++ [true]) [])
  (.seq totalField issueField))
def anchorsCode := Code.seq (replayMain (down anchorBody)) thirdAnchor

def allAnchorCost (N : ℕ) := 9*(8*N+5)+3+9*(N*(anchorCost N+2)+2+(2*N+1))+2+
  (2*(200*N+200+9*(N*(50*N+68)+3))+1+(N*(24+4*N+22)+30))

theorem anchorsCode_run (ws ds : List ℕ) (pr : ∀ p ∈ ds,3 < p) (div : 3 ∣ ws.sum) (r a : Word) :
    let w := weightTable ds ws r
    ∃ k ≤ allAnchorCost w.length, Runs anchorsCode ![w,a,[]]
      ![w,(anchorValues ds ws).flatMap unary ++ a,[]] k := by
  let w := weightTable ds ws r
  let N := w.length
  let t := unary ws.length ++ (ws.flatMap unary ++ (ds.flatMap unary ++ r))
  let W := ws.sum+1
  let emit := fun p => (List.replicate (rowQuota ws p) p).flatMap unary
  let get := fun i : ℕ => ds[i]?.getD 0
  have eq : (List.range ds.length).map get = ds := by
    apply List.ext_getElem
    · simp
    · intro i _ hi;simp [get,hi]
  have e : w = unary ds.length ++ t := by simp [w,t,weightTable,labelTail,List.append_assoc]
  obtain ⟨_,l,p⟩ := down_run anchorBody ds.length (anchorCost N) t (emit ∘ get)
    (by
      intro i hi z
      obtain ⟨_,b,u⟩ := anchorBody_run ws ds i hi (pr _ (List.getElem_mem hi)) r z
      rw [show labelInput i [] ws ds r = unary i ++ t by simp [labelInput,t,List.append_assoc]] at b u
      have h : (unary i ++ t).length ≤ N := by
        unfold N;rw [e];simp only [List.length_append,show ∀ x, (unary x).length = x+1 by simp [unary]];omega
      rw [Function.comp_apply,show get i = ds[i] by simp [get,hi]]
      exact ⟨_,b.trans (by unfold anchorCost massCost;gcongr),u⟩) a
  rw [← e] at p
  unfold Function.comp at p
  rw [← List.flatMap_map get emit,eq] at p
  obtain ⟨_,d,q⟩ := replayMain_run p rfl
  let z := ds.flatMap emit ++ a
  obtain ⟨_,g,v⟩ := totalField_run ds.length ws (ds.flatMap unary ++ r) z
  obtain ⟨_,m,u⟩ := totalField_run ds.length ws (ds.flatMap unary ++ r) (unary 3 ++ (unary W ++ z))
  change ∃ k ≤ allAnchorCost N, Runs anchorsCode ![w,a,[]] ![w,(anchorValues ds ws).flatMap unary ++ a,[]] k
  have et : unary ds.length ++ (unary ws.length ++ (ws.flatMap unary ++ (ds.flatMap unary ++ r))) = w := e.symm
  rw [et] at v g u m
  have y := push_run [] (unary 3 ++ [true]) [] w (unary ws.sum ++ z) []
  rw [show (unary 3 ++ [true]) ++ (unary ws.sum ++ z) = unary 3 ++ (unary W ++ z)
    by simp [W,unary,List.replicate_succ]] at y
  obtain ⟨_,b,j⟩ := issueField_run 3 ws.sum W (by decide) div (by unfold W;omega) w z
  have out : (anchorValues ds ws).flatMap unary ++ a =
      (List.replicate (W-ws.sum/3) 3).flatMap unary ++ z := by
    simp only [anchorValues,List.flatMap_cons,List.flatMap_append,List.append_assoc,z,
      List.flatMap_assoc,emit,rowQuota,ite_true,W]
  rw [out]
  refine ⟨_,?_,Runs.seq q (Runs.seq v (Runs.seq y (Runs.seq u j)))⟩
  have len : N = ds.length+1+t.length := by unfold N;rw [e,List.length_append];simp [unary]
  have cap : ws.length+1+(ws.flatMap unary).length ≤ t.length := by
    simp [t,unary];omega
  have sum : ws.sum ≤ (ws.flatMap unary).length := by simp [unary]
  have c : priorBudget ws 1 ≤ N*(50*N+68)+3 := by
    unfold priorBudget;exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) le_rfl
  have f : W*(8*3+4*W+22) ≤ N*(24+4*N+22) := by unfold W;exact Nat.mul_le_mul (by omega) (by omega)
  have h := Nat.mul_le_mul_right (anchorCost N+2) (show ds.length ≤ N by omega)
  unfold allAnchorCost
  unfold N at *
  omega

def buildRows := Code.seq anchorsCode assembleRows
def buildCost (ds ws : List ℕ) (r : Word) :=
  let N := (weightTable ds ws r).length
  let xs := rawRows ds ws
  let c := ds.length*(massCost N+2)+2+(ws.length*(10*ws.length+8*(ws.flatMap unary).length+22)+2)
  allAnchorCost N + (9*(8*N+5)+3+9*(c+(2*N+1))+2+
    (2*xs.sum+4*xs.length+1+(1+(xs.length*sortStep xs.length xs.sum+1))))

theorem buildRows_run (ws ds : List ℕ) (pr : ∀ p ∈ ds,3 < p) (div : 3 ∣ ws.sum) (r : Word) :
    let w := weightTable ds ws r
    ∃ k ≤ buildCost ds ws r, Runs buildRows ![w,[],[]]
      ![rowTape (descending (rawRows ds ws)) w,[],[]] k := by
  obtain ⟨_,l,p⟩ := anchorsCode_run ws ds pr div r []
  rw [List.append_nil] at p
  obtain ⟨_,m,q⟩ := assembleRows_run ws ds (fun j hj => lt_trans (by decide : 0 < 3) (pr j hj)) r
  exact ⟨_,Nat.add_le_add l m,Runs.seq p q⟩

def rowsMachine := Code.seq weightMachine buildRows

theorem rowsMachine_run {t : Triples} (h : 0 ∉ counts t) :
    let ds := primeList (labelsNeeded t)
    let ws := deterministicList h
    ∃ b : Batch, b.W = ws.sum+1 ∧
      (feasible (makeInstance b (insert 3 ds.toFinset) ds.length (Finset.univ.sup b.L)) ↔ packs t) ∧
      ∃ k ≤ weightCost h + buildCost ds ws (liveOutput t), Runs rowsMachine ![dataWord t,[],[]]
        ![rowTape (List.ofFn b.L) (weightedOutput h),[],[]] k := by
  obtain ⟨_,_,w,ew,_,lab⟩ := deterministicList_spec h
  have av : (vertexOrder t).toFinset = Finset.univ := by ext v;simp [vertexOrder_mem]
  have div := lab.total
  rw [← (row_sums _ (vertexOrder_nd t) av lab).1,ew] at div
  obtain ⟨b,bw,eq,ok⟩ := sortedReduction h
  obtain ⟨_,l,p⟩ := weightMachine_run h
  obtain ⟨_,m,q⟩ := buildRows_run (deterministicList h) (primeList (labelsNeeded t))
    (fun j hj => ((primeList_spec _).2 j (List.mem_toFinset.mpr hj)).2.1) div (liveOutput t)
  rw [← eq] at q
  exact ⟨b,bw,ok,_,Nat.add_le_add l m,Runs.seq p q⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

theorem listSumCap (xs : List ℕ) (M : ℕ) (h : ∀ x ∈ xs,x ≤ M) : xs.sum ≤ xs.length*M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul xs.length,add_comm]
    exact Nat.add_le_add (ih fun y hy => h y (by simp [hy])) (h x (by simp))

theorem weightedCap {t : Triples} (h : 0 ∉ counts t) :
    (weightedOutput h).length ≤ tableCap (envelope t) := by
  obtain ⟨_,_,q,_,_,_,_,_,v,j,z,_,_⟩ := tableEnvelope h
  obtain ⟨_,_,w,ew,b,_⟩ := deterministicList_spec h
  have c := (primeList_spec (labelsNeeded t)).1
  rw [c] at b
  have bx (x : ℕ) (hx : x ∈ deterministicList h) : x ≤ maxPick (envelope t) := by
    rw [← ew] at hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact (b y).trans (Nat.mul_le_mul (Nat.pow_le_pow_left z 3) (by omega))
  have n : (deterministicList h).length ≤ envelope t := by rw [← ew,List.length_map];exact v
  have u := listSumCap _ _ bx
  have m := Nat.mul_le_mul_right (maxPick (envelope t)) n
  rw [primeOutput,ite_eq_right h,List.length_append] at q
  unfold weightedOutput weightTable labelTail tableCap
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,
    List.length_append,primeList_length,show ∀ x, (unary x).length = x+1 by simp [unary]]
  rw [show ((deterministicList h).flatMap unary).length =
    (deterministicList h).sum+(deterministicList h).length by simp [unary],Nat.mul_add]
  omega

def maxRows (N : ℕ) := 2*N+(N+1)*(N+1)
def maxRowSum (N : ℕ) := maxRows N*(N+3)

theorem rawCaps (ds ws : List ℕ) (r : Word) :
    let N := (weightTable ds ws r).length
    (rawRows ds ws).length ≤ maxRows N ∧ (rawRows ds ws).sum ≤ maxRowSum N := by
  let N := (weightTable ds ws r).length
  have e : N = ds.length+1+(ws.length+1+(ws.sum+ws.length+(ds.sum+ds.length+r.length))) := by
    simp [N,weightTable,labelTail,unary];omega
  have a : (rawRows ds ws).length ≤ maxRows N := by
    unfold rawRows maxRows
    rw [List.length_append,List.length_append,List.length_map]
    apply Nat.add_le_add (by omega)
    apply (flatBound _ _ (N+1) (by
      intro p
      rw [List.length_replicate,rowQuota]
      exact (Nat.sub_le _ _).trans (by omega))).trans
    exact Nat.mul_le_mul_right _ (by rw [List.length_cons];omega)
  refine ⟨a,(listSumCap _ (N+3) ?_).trans (Nat.mul_le_mul_right _ a)⟩
  intro x hx
  simp only [rawRows,List.mem_append,List.mem_map,List.mem_flatMap] at hx
  rcases hx with (hx|⟨p,_,rfl⟩)|⟨p,hp,ha⟩
  · have u : x ≤ ws.sum := List.single_le_sum (by intro i _;exact Nat.zero_le _) _ hx
    omega
  · have u := (priorFacts ws p).2
    omega
  · have ex : x = p := (List.mem_replicate.mp ha).2
    rcases List.mem_cons.mp hp with rfl|hp
    · omega
    · have u : p ≤ ds.sum := List.single_le_sum (by intro i _;exact Nat.zero_le _) _ hp
      omega


def rowUpper (N : ℕ) :=
  let X := maxRows N
  let Y := maxRowSum N
  let c := N*(massCost N+2)+2+(N*(10*N+8*N+22)+2)
  allAnchorCost N + (9*(8*N+5)+3+9*(c+(2*N+1))+2+
    (2*Y+4*X+1+(1+(X*sortStep X Y+1))))

theorem buildCap (ds ws : List ℕ) (r : Word) :
    buildCost ds ws r ≤ ((weightTable ds ws r).length+2)^26 := by
  let N := (weightTable ds ws r).length
  have e : N = ds.length+1+(ws.length+1+((ws.flatMap unary).length+((ds.flatMap unary).length+r.length))) := by
    simp [N,weightTable,labelTail,unary];omega
  obtain ⟨a,b⟩ := rawCaps ds ws r
  have u : ws.length ≤ N := by omega
  have v : ds.length ≤ N := by omega
  have w : (ws.flatMap unary).length ≤ N := by omega
  apply le_trans (b:=rowUpper N)
  · unfold buildCost rowUpper sortStep insertionCost
    dsimp only
    unfold N at *
    gcongr
  · unfold rowUpper maxRowSum maxRows allAnchorCost anchorCost massCost sortStep insertionCost
    dsimp only
    change _ ≤ (N+2)^26
    ring_nf
    omega

theorem rowsClock {t : Triples} (h : 0 ∉ counts t) :
    weightCost h + buildCost (primeList (labelsNeeded t)) (deterministicList h) (liveOutput t)
      ≤ ((dataWord t).length+2)^7723 := by
  let B := envelope t
  have b : 2 ≤ B := by
    unfold B envelope
    exact (show 2 ≤ ((dataWord t).length+2)^1 by simp).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have x : B+2 ≤ ((dataWord t).length+2)^33 := by
    rw [pow_succ _ 32]
    exact (show B+2 ≤ B*2 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  have y : tableCap B+2 ≤ (B+2)^9 := by unfold tableCap maxPick;ring_nf;omega
  have z : (weightedOutput h).length+2 ≤ ((dataWord t).length+2)^297 :=
    ((Nat.add_le_add_right (weightedCap h) 2).trans y).trans
      ((Nat.pow_le_pow_left x 9).trans (by rw [← pow_mul]))
  have d : buildCost (primeList (labelsNeeded t)) (deterministicList h) (liveOutput t) ≤
      ((dataWord t).length+2)^7722 :=
    (buildCap _ _ _).trans ((Nat.pow_le_pow_left z 26).trans (by rw [← pow_mul]))
  have l : weightCost h ≤ ((dataWord t).length+2)^7722 :=
    (weightClock h).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2146 ≤ 7722))
  rw [pow_succ _ 7722]
  apply le_trans _ (Nat.mul_le_mul_left _ (show 2 ≤ (dataWord t).length+2 by omega))
  rw [mul_two]
  exact Nat.add_le_add l d

theorem rowsMachine_computed {t : Triples} (h : 0 ∉ counts t) :
    let ds := primeList (labelsNeeded t)
    ∃ b : Batch, b.W = (deterministicList h).sum+1 ∧
      (feasible (makeInstance b (insert 3 ds.toFinset) ds.length (Finset.univ.sup b.L)) ↔ packs t) ∧
      computes (compile rowsMachine) 7723 (dataWord t) (rowTape (List.ofFn b.L) (weightedOutput h)) := by
  obtain ⟨b,bw,ok,_,l,p⟩ := rowsMachine_run h
  exact ⟨b,bw,ok,raw_correct p (l.trans (rowsClock h))⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
open Finset

def parameterFields (K m S : ℕ) :=
  let A := K+2
  let V := (m+2)*A
  [A,1,V,1,1,1,1,1,V*(S+4)-1,1]

theorem parameterWire (b : Batch) (ds : List ℕ) (dn : ds.Nodup) (out : 3 ∉ ds) (K : ℕ) :
    encode unary (makeInstance b (insert 3 ds.toFinset) ds.length K) =
    unary b.B ++ (unary b.W ++ ((List.ofFn b.L).flatMap unary ++
      (parameterFields K ds.length ds.sum).flatMap unary)) := by
  have e : (∑ j ∈ insert 3 ds.toFinset,j) = 3+ds.sum := by
    rw [sum_insert (by simpa using out),List.sum_toFinset _ dn];simp
  have f : (ds.length+2)*(K+2)*(3+ds.sum)+(ds.length+1)*(K+2)+K+1 =
      (ds.length+2)*(K+2)*(ds.sum+4)-1 := by
    apply Nat.eq_sub_of_add_eq
    ring
  simp only [encode,makeInstance,e,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil]
  norm_cast
  norm_num only [Rat.num_one,Rat.den_one,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
  rw [f]
  simp [parameterFields]

theorem maxRowHead (b : Batch) :
    (List.ofFn b.L).headD 0 = univ.sup b.L := by
  let i : Fin b.B := ⟨0,b.batchPos⟩
  have aux (xs : List ℕ) (h : 0 < xs.length) : xs.headD 0 = xs[0] := by cases xs with | nil => simp at h | cons _ _ => rfl
  rw [aux _ (by simpa using b.batchPos),List.getElem_ofFn]
  exact le_antisymm (Finset.le_sup (mem_univ _)) (Finset.sup_le fun j _ => b.sorted
    (show i ≤ j from Nat.zero_le _))

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def scaleHead (j c : ℕ) := Code.seq (grab [0,j]) (.seq raiseField (.seq raiseField
  (.seq (push (List.replicate c true) [] []) multiply)))

def scaleCost (L x y c : ℕ) := 2*(5*L+4)+1+(1+(2*x+1+1)+(1+(2*y+1+1)+(1+mulCost (c+y) x)))

theorem scaleHead_run (ns : List ℕ) (x y j c : ℕ) (hj : j < ns.length)
    (hx : ns[0]?.getD 0 = x) (hy : ns[j]?.getD 0 = y) (r a : Word) :
    let w := ns.flatMap unary ++ r
    ∃ k ≤ scaleCost (ns.flatMap unary).length x y c, Runs (scaleHead j c)
      ![w,a,[]] ![unary ((c+y)*x) ++ w,a,[]] k := by
  let w := ns.flatMap unary ++ r
  obtain ⟨_,l,p⟩ := grab_run ns r a [0,j] (by simp;omega)
  simp only [List.length_cons,List.length_nil] at l
  simp only [List.map_cons,List.map_nil,hx,hy,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc] at p
  obtain ⟨_,d,q⟩ := multiply_run (c+y) x w a
  rw [show unary (c+y) ++ (unary x ++ w) = List.replicate c true ++
    (unary y ++ (unary x ++ w)) by simp only [unary,List.replicate_add,List.append_assoc]] at q
  exact ⟨_,by unfold scaleCost;omega,Runs.seq p (Runs.seq (raiseField_run x w _)
    (Runs.seq (raiseField_run y _ _) (Runs.seq (push_run (List.replicate c true) [] [] _ a []) q)))⟩

def makeParameters := Code.seq (push [true,true] [] []) (.seq (scaleHead 1 2) (scaleHead 3 4))

def paramCost (K m S : ℕ) :=
  let A := K+2
  let V := (m+2)*A
  1+(scaleCost (A+m+S+3) A m 2 + scaleCost (V+A+m+S+4) V S 4)

theorem makeParameters_run (K m S : ℕ) (r a : Word) :
    let A := K+2
    let V := (m+2)*A
    ∃ k ≤ paramCost K m S, Runs makeParameters
      ![unary K ++ (unary m ++ (unary S ++ r)),a,[]]
      ![unary (V*(S+4)) ++ (unary V ++ (unary A ++ (unary m ++ (unary S ++ r)))),a,[]] k := by
  let A := K+2
  let V := (m+2)*A
  obtain ⟨_,l,p⟩ := scaleHead_run [A,m,S] A m 1 2 (by simp) rfl rfl r a
  obtain ⟨_,d,q⟩ := scaleHead_run [V,A,m,S] V S 3 4 (by simp) rfl rfl r a
  rw [show ([A,m,S].flatMap unary).length = A+m+S+3 by simp [unary];omega] at l
  rw [show ([V,A,m,S].flatMap unary).length = V+A+m+S+4 by simp [unary];omega] at d
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] at p q
  rw [Nat.add_comm 2 m] at p
  rw [Nat.add_comm 4 S,Nat.mul_comm (S+4) V] at q
  have u := push_run [true,true] [] [] (unary K ++ (unary m ++ (unary S ++ r))) a []
  rw [show [true,true] ++ (unary K ++ (unary m ++ (unary S ++ r))) =
    unary A ++ (unary m ++ (unary S ++ r)) by simp [A,unary,List.replicate_succ]] at u
  exact ⟨_,Nat.add_le_add le_rfl (Nat.add_le_add l d),Runs.seq u (Runs.seq p q)⟩

def emitNumber (tail : List ℕ) := Code.seq (push [] (false :: tail.flatMap unary) []) readField

theorem emitNumber_run (x : ℕ) (tail : List ℕ) (r a : Word) :
    Runs (emitNumber tail) ![unary x ++ r,a,[]]
      ![r,unary x ++ (tail.flatMap unary ++ a),[]] (1+(2*x+2)) := by
  have u := readField_run x r ((false :: tail.flatMap unary) ++ a) []
  rw [show List.replicate x true ++ ((false :: tail.flatMap unary) ++ a) =
    unary x ++ (tail.flatMap unary ++ a) by simp [unary]] at u
  exact Runs.seq (push_run [] (false :: tail.flatMap unary) [] _ a []) u

def parameterCode := Code.seq makeParameters (.seq dropHead (.seq (emitNumber [1])
  (.seq (emitNumber [1,1,1,1,1]) (.seq (emitNumber [1]) (.seq discard discard)))))

def parameterCost (K m S : ℕ) :=
  let A := K+2
  let V := (m+2)*A
  paramCost K m S + 2*(V*(S+4)+V+A)+3*(m+S)+14

theorem parameterCode_run (K m S : ℕ) (r a : Word) :
    ∃ k ≤ parameterCost K m S, Runs parameterCode
      ![unary K ++ (unary m ++ (unary S ++ r)),a,[]]
      ![r,(parameterFields K m S).flatMap unary ++ a,[]] k := by
  let A := K+2
  let V := (m+2)*A
  let M := V*(S+4)-1
  let t := unary m ++ (unary S ++ r)
  obtain ⟨_,l,p⟩ := makeParameters_run K m S r a
  have eq : unary (V*(S+4)) = true :: unary M := by
    have h : 0 < V*(S+4) := by unfold V A;positivity
    have e : V*(S+4) = M+1 := by unfold M;omega
    rw [e];simp [unary,List.replicate_succ]
  rw [eq,List.cons_append] at p
  let b := unary M ++ ([1].flatMap unary ++ a)
  let c := unary V ++ ([1,1,1,1,1].flatMap unary ++ b)
  let d := unary A ++ ([1].flatMap unary ++ c)
  obtain ⟨_,g,u⟩ := discard_run m (unary S ++ r) d
  obtain ⟨_,j,v⟩ := discard_run S r d
  rw [show (parameterFields K m S).flatMap unary ++ a = d by
    simp [d,c,b,M,V,A,parameterFields,List.append_assoc]]
  refine ⟨_,?_,Runs.seq p (Runs.seq (drop_run true _ a)
    (Runs.seq (emitNumber_run M [1] (unary V ++ (unary A ++ t)) a)
    (Runs.seq (emitNumber_run V [1,1,1,1,1] (unary A ++ t) b)
    (Runs.seq (emitNumber_run A [1] t c) (Runs.seq u v)))))⟩
  unfold parameterCost
  dsimp only
  unfold M V A
  omega

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def skipRows := Code.seq (push [] [false] []) (.seq countRowsCode (.seq dropHead
  (permCode flip01 discard)))

theorem skipRows_run (xs : List ℕ) (pos : 0 ∉ xs) (r a : Word) :
    ∃ k ≤ 3*xs.sum+7*xs.length+5, Runs skipRows ![rowTape xs r,a,[]] ![r,a,[]] k := by
  obtain ⟨_,l,p⟩ := countRowsCode_run xs pos r a
  obtain ⟨_,d,q⟩ := discard_run xs.length a r
  have e (x y z : Word) : ![x,y,z] ∘ flip01 = ![y,x,z] := by funext i;fin_cases i <;> rfl
  have u := perm_run _ flip01_inv q
  rw [e,e] at u
  exact ⟨_,by omega,Runs.seq (push_run [] [false] [] _ a [])
    (Runs.seq p (Runs.seq (drop_run _ _ _) u))⟩

def skipCounted := Code.seq (emitNumber []) (.seq skip (.seq (permCode flip12 wipeOne) popOne))

theorem skipCounted_run (xs : List ℕ) (r a : Word) :
    ∃ k ≤ 4*(xs.flatMap unary).length+3*xs.length+6, Runs skipCounted
      ![unary xs.length ++ (xs.flatMap unary ++ r),a,[]] ![r,a,[]] k := by
  have p := skip_run xs r a []
  rw [List.append_nil] at p
  have q := perm_run _ flip12_inv (wipe_run r (xs.flatMap unary).reverse (false :: a))
  have e (x y z : Word) : ![x,y,z] ∘ flip12 = ![x,z,y] := by funext i;fin_cases i <;> rfl
  rw [e,e,List.length_reverse] at q
  exact ⟨_,by omega,Runs.seq (emitNumber_run xs.length [] _ a)
    (Runs.seq p (Runs.seq q (popOne_run r a)))⟩

def paramInput := Code.seq skipRows (.seq (emitNumber []) (.seq skipCounted
  (.seq raiseField (.seq (fetch 0) (.seq (push [false] [] []) totalField)))))

def dataCost (N : ℕ) := 300*N+300+9*(N*(50*N+68)+3)

theorem paramInput_run (xs ws ds : List ℕ) (pos : 0 ∉ xs) (r a : Word) :
    let w := rowTape xs (weightTable ds ws r)
    let y := false :: (unary ds.length ++ (ds.flatMap unary ++ r))
    ∃ k ≤ dataCost w.length, Runs paramInput ![w,a,[]]
      ![y,unary ds.sum ++ (unary ds.length ++ a),[]] k := by
  let y := ds.flatMap unary ++ r
  let v := weightTable ds ws r
  let w := rowTape xs v
  obtain ⟨_,l,p⟩ := skipRows_run xs pos v a
  obtain ⟨_,d,q⟩ := skipCounted_run ws y (unary ds.length ++ a)
  have u := fetch_run [] ds.length y a
  simp only [List.flatMap_nil,List.nil_append,List.length_nil] at u
  obtain ⟨_,m,t⟩ := totalField_run 0 ds r (unary ds.length ++ a)
  have e : v = unary ds.length ++ (unary ws.length ++ (ws.flatMap unary ++ y)) := by
    simp [v,weightTable,labelTail,y,List.append_assoc]
  have f := emitNumber_run ds.length [] (unary ws.length ++ (ws.flatMap unary ++ y)) a
  rw [← e] at f
  refine ⟨_,?_,Runs.seq p (Runs.seq f (Runs.seq q (Runs.seq (raiseField_run ds.length y a)
    (Runs.seq u (Runs.seq (push_run [false] [] [] _ _ []) t)))))⟩
  have h : ds.length*(14*ds.length+10*1+26*(ds.flatMap unary).length+58) ≤
      w.length*(50*w.length+68) := by
    apply Nat.mul_le_mul <;> simp [w,rowTape,e,y,unary] <;> omega
  unfold dataCost
  change _ ≤ 300*w.length+300+9*(w.length*(50*w.length+68)+3)
  unfold priorBudget at m
  simp [w,rowTape,e,y,unary] at m h d ⊢
  omega

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def writeParams := Code.seq (fetch 0) (.seq (replayMain paramInput)
  (.seq raiseField (.seq raiseField (.seq raiseField parameterCode))))

def writeCost (N K m S : ℕ) := 4*K+4+(9*(8*N+5)+3+9*(dataCost N+(2*N+1))+2+
  (1+(2*S+1+1)+(1+(2*m+1+1)+(1+(2*K+1+1)+parameterCost K m S))))

theorem writeParams_run (xs ws ds : List ℕ) (pos : 0 ∉ xs) (ne : xs ≠ []) (r a : Word) :
    let w := rowTape xs (weightTable ds ws r)
    let K := xs.headD 0
    ∃ k ≤ writeCost w.length K ds.length ds.sum, Runs writeParams ![w,a,[]]
      ![w,(parameterFields K ds.length ds.sum).flatMap unary ++ a,[]] k := by
  let w := rowTape xs (weightTable ds ws r)
  let K := xs.headD 0
  have p : Runs (fetch 0) ![w,a,[]] ![w,unary K ++ a,[]] (4*K+4) := by
    cases xs with
    | nil => contradiction
    | cons x ys =>
      have f := fetch_run [] x (rowTape ys (weightTable ds ws r)) a
      simp only [List.flatMap_nil,List.nil_append,List.length_nil] at f
      rw [show 1+(4*(0+x)+0+3) = 4*x+4 by omega] at f;simpa [K,w,rowTape,List.append_assoc] using f
  obtain ⟨_,l,q⟩ := paramInput_run xs ws ds pos r (unary K ++ a)
  obtain ⟨_,m,u⟩ := replayMain_run q rfl
  obtain ⟨_,d,v⟩ := parameterCode_run K ds.length ds.sum w a
  have e : (false :: (unary ds.length ++ (ds.flatMap unary ++ r))).length ≤ w.length := by
    simp [w,rowTape,weightTable,labelTail,unary];omega
  have cap : _ := Nat.add_le_add l (Nat.add_le_add (Nat.mul_le_mul_left 2 e) (le_refl 1))
  refine ⟨_,Nat.add_le_add le_rfl (Nat.add_le_add (m.trans ?_)
    (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl d)))),
    Runs.seq p (Runs.seq u (Runs.seq (raiseField_run ds.sum w _)
      (Runs.seq (raiseField_run ds.length _ _) (Runs.seq (raiseField_run K _ a) v))))⟩
  exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 9 cap)) le_rfl

def loadCount := Code.seq (replayMain (.seq (push [] [false] []) countRowsCode)) raiseField

theorem loadCount_run (xs : List ℕ) (pos : 0 ∉ xs) (r a : Word) :
    let w := rowTape xs r
    ∃ k ≤ 150*w.length+100, Runs loadCount ![w,a,[]] ![unary xs.length ++ w,a,[]] k := by
  obtain ⟨_,l,p⟩ := countRowsCode_run xs pos r a
  obtain ⟨_,m,q⟩ := replayMain_run (Runs.seq (push_run [] [false] [] _ a []) p) rfl
  refine ⟨_,?_,Runs.seq q (raiseField_run xs.length _ a)⟩
  simp [rowTape,unary] at m ⊢
  omega

def loadWidth := Code.seq discard (.seq skipRows (.seq totalField (push [] [true] [])))

theorem loadWidth_run (xs ws ds : List ℕ) (pos : 0 ∉ xs) (r a : Word) :
    let w := rowTape xs (weightTable ds ws r)
    ∃ k ≤ dataCost w.length, Runs loadWidth ![unary xs.length ++ w,a,[]]
      ![weightTable ds ws r,unary (ws.sum+1) ++ a,[]] k := by
  let v := weightTable ds ws r
  let w := rowTape xs v
  obtain ⟨_,l,p⟩ := discard_run xs.length w a
  obtain ⟨_,d,q⟩ := skipRows_run xs pos v a
  obtain ⟨_,m,u⟩ := totalField_run ds.length ws (ds.flatMap unary ++ r) a
  rw [show unary ds.length ++ (unary ws.length ++ (ws.flatMap unary ++ (ds.flatMap unary ++ r))) = v by
    simp [v,weightTable,labelTail,List.append_assoc]] at m u
  rw [show unary (ws.sum+1) ++ a = [true] ++ (unary ws.sum ++ a) by simp [unary,List.replicate_succ]]
  refine ⟨_,?_,Runs.seq p (Runs.seq q (Runs.seq u (push_run [] [true] [] _ _ [])))⟩
  have h : ws.length*(14*ws.length+10*1+26*(ws.flatMap unary).length+58) ≤
      w.length*(50*w.length+68) := by
    apply Nat.mul_le_mul <;> simp [w,rowTape,v,weightTable,labelTail,unary] <;> omega
  unfold priorBudget at m
  unfold dataCost
  simp [w,rowTape,v,weightTable,labelTail,unary] at m h ⊢
  omega

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def flushFields := Code.seq clearMain (.seq (shuttle false) restore)

theorem flushFields_run (r a : Word) :
    ∃ k ≤ 2*r.length+4*a.length+3, Runs flushFields ![r,a,[]] ![a,[],[]] k := by
  have p := shuttle_run false [] a []
  simp only [Bool.false_eq_true,ite_false,List.append_nil] at p
  have q := restore_run a.reverse [] []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at q
  exact ⟨_,by omega,Runs.seq (clearMain_run _ _ _) (Runs.seq p q)⟩

def replayBound (N C : ℕ) := 9*(8*N+5)+3+9*(C+(2*N+1))+2
def headCode := Code.seq loadCount (.seq (replayMain emitVertices)
  (.seq (replayMain loadWidth) (fetch 0)))

def headCost (N : ℕ) :=
  150*N+100+(replayBound (2*N+1) (N*(10*N+8*N+22)+2)+
    (replayBound (2*N+1) (dataCost N)+(4*N+4)))

theorem headCode_run (xs ws ds : List ℕ) (pos : 0 ∉ xs) (r a : Word) :
    let w := rowTape xs (weightTable ds ws r)
    ∃ k ≤ headCost w.length, Runs headCode ![w,a,[]]
      ![unary xs.length ++ w,unary xs.length ++ (unary (ws.sum+1) ++ (xs.flatMap unary ++ a)),[]] k := by
  let v := weightTable ds ws r
  let w := rowTape xs v
  let N := w.length
  obtain ⟨_,l,p⟩ := loadCount_run xs pos v a
  obtain ⟨_,d,q⟩ := emitVertices_run xs (false :: v) a
  obtain ⟨_,m,u⟩ := replayMain_run q rfl
  obtain ⟨_,g,z⟩ := loadWidth_run xs ws ds pos r (xs.flatMap unary ++ a)
  obtain ⟨_,b,y⟩ := replayMain_run z rfl
  have f := fetch_run [] xs.length w (unary (ws.sum+1) ++ (xs.flatMap unary ++ a))
  simp only [List.flatMap_nil,List.nil_append,List.length_nil] at f
  have e : xs.length ≤ N := by simp [N,w,rowTape,unary];omega
  have h : (xs.flatMap unary).length ≤ N := by simp [N,w,rowTape]
  have c : v.length ≤ N := by simp [N,w,rowTape];omega
  have j : (unary xs.length ++ w).length ≤ 2*N+1 := by
    rw [List.length_append,show (unary xs.length).length = xs.length+1 by simp [unary]]
    unfold N at *;omega
  have t : xs.length*(10*xs.length+8*(xs.flatMap unary).length+22) ≤ N*(10*N+8*N+22) := by gcongr
  refine ⟨_,?_,Runs.seq p (Runs.seq u (Runs.seq y f))⟩
  change _ ≤ headCost N
  unfold headCost replayBound
  unfold N w v rowTape at *
  omega

def finishRows := Code.seq writeParams (.seq headCode flushFields)
def finalFields (xs ws ds : List ℕ) := unary xs.length ++ (unary (ws.sum+1) ++
  (xs.flatMap unary ++ (parameterFields (xs.headD 0) ds.length ds.sum).flatMap unary))

def finishCost (xs ws ds : List ℕ) (r : Word) :=
  let N := (rowTape xs (weightTable ds ws r)).length
  writeCost N (xs.headD 0) ds.length ds.sum + (headCost N+
    (2*(xs.length+1+N)+4*(finalFields xs ws ds).length+3))

theorem finishRows_run (xs ws ds : List ℕ) (pos : 0 ∉ xs) (ne : xs ≠ []) (r : Word) :
    ∃ k ≤ finishCost xs ws ds r, Runs finishRows ![rowTape xs (weightTable ds ws r),[],[]]
      ![finalFields xs ws ds,[],[]] k := by
  obtain ⟨_,l,p⟩ := writeParams_run xs ws ds pos ne r []
  rw [List.append_nil] at p
  obtain ⟨_,d,q⟩ := headCode_run xs ws ds pos r ((parameterFields (xs.headD 0) ds.length ds.sum).flatMap unary)
  obtain ⟨_,m,u⟩ := flushFields_run (unary xs.length ++ rowTape xs (weightTable ds ws r)) (finalFields xs ws ds)
  rw [List.length_append,show (unary xs.length).length = xs.length+1 by simp [unary]] at m
  exact ⟨_,Nat.add_le_add l (Nat.add_le_add d m),Runs.seq p (Runs.seq q u)⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
open Finset

def finalUpper (N : ℕ) :=
  let A := N+2
  let V := (N+2)*A
  writeCost N N N N+(headCost N+(2*(N+1+N)+4*(N+1+(N+2+(N+(A+V+V*(N+4)+17))))+3))

theorem finishCap (xs ws ds : List ℕ) (r : Word) :
    finishCost xs ws ds r ≤ ((rowTape xs (weightTable ds ws r)).length+2)^26 := by
  let N := (rowTape xs (weightTable ds ws r)).length
  have len : N = xs.sum+xs.length+1+(ds.length+1+(ws.length+1+
      (ws.sum+ws.length+(ds.sum+ds.length+r.length)))) := by
    simp [N,rowTape,weightTable,labelTail,unary];omega
  have hx : xs.headD 0 ≤ N := by
    have y : xs.headD 0 ≤ xs.sum := by cases xs <;> simp
    omega
  have x : xs.length ≤ N := by omega
  have d : ds.length ≤ N := by omega
  have s : ds.sum ≤ N := by omega
  have v : ws.sum ≤ N := by omega
  have a : (xs.flatMap unary).length ≤ N := by simp [unary];omega
  have f : (finalFields xs ws ds).length ≤
      N+1+(N+2+(N+(N+2+(N+2)*(N+2)+(N+2)*(N+2)*(N+4)+17))) := by
    have z : (ds.length+2)*(xs.headD 0+2) ≤ (N+2)*(N+2) := by gcongr
    have u := Nat.mul_le_mul z (Nat.add_le_add s (le_refl 4))
    have l := Nat.sub_le ((ds.length+2)*(xs.headD 0+2)*(ds.sum+4)) 1
    simp only [finalFields,parameterFields,List.flatMap_cons,List.flatMap_nil,List.length_append,
      List.length_nil,show ∀ n, (unary n).length = n+1 by simp [unary]]
    omega
  apply le_trans (b:=finalUpper N)
  · unfold finishCost finalUpper writeCost parameterCost paramCost scaleCost mulCost
    dsimp only
    unfold N at *
    gcongr
  · change finalUpper N ≤ (N+2)^26
    unfold finalUpper writeCost headCost replayBound dataCost parameterCost paramCost scaleCost mulCost
    dsimp only
    ring_nf
    omega

theorem tapeCap (ds ws : List ℕ) (r : Word) :
    (rowTape (descending (rawRows ds ws)) (weightTable ds ws r)).length + 2 ≤
      ((weightTable ds ws r).length+2)^6 := by
  let N := (weightTable ds ws r).length
  obtain ⟨l,u⟩ := rawCaps ds ws r
  have p : (descending (rawRows ds ws)).Perm (rawRows ds ws) := List.mergeSort_perm _ _
  have h : maxRowSum N + maxRows N + 1 + N + 2 ≤ (N+2)^6 := by
    unfold maxRowSum maxRows;ring_nf;omega
  rw [rowTape,List.length_append,List.length_cons,
    show ((descending (rawRows ds ws)).flatMap unary).length =
      (descending (rawRows ds ws)).sum+(descending (rawRows ds ws)).length by simp [unary],
    p.sum_eq,p.length_eq]
  unfold N at *
  omega

theorem encodeFinal (b : Batch) (ws ds : List ℕ) (bw : b.W = ws.sum+1)
    (dn : ds.Nodup) (out : 3 ∉ ds) :
    finalFields (List.ofFn b.L) ws ds =
      encode unary (makeInstance b (insert 3 ds.toFinset) ds.length (univ.sup b.L)) := by
  rw [finalFields,List.length_ofFn,maxRowHead,parameterWire b ds dn out,bw]

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
open Finset
variable {t : Triples}

theorem lastClock (h : 0 ∉ counts t) :
    let ds := primeList (labelsNeeded t)
    let ws := deterministicList h
    finishCost (descending (rawRows ds ws)) ws ds (liveOutput t) ≤
      ((dataWord t).length+2)^46332 := by
  let B := envelope t
  have b : 2 ≤ B := by
    unfold B envelope
    exact (show 2 ≤ ((dataWord t).length+2)^1 by simp).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have x : B+2 ≤ ((dataWord t).length+2)^33 := by
    rw [pow_succ _ 32]
    exact (show B+2 ≤ B*2 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  have y : tableCap B+2 ≤ (B+2)^9 := by unfold tableCap maxPick;ring_nf;omega
  have z : (weightedOutput h).length+2 ≤ ((dataWord t).length+2)^297 :=
    ((Nat.add_le_add_right (weightedCap h) 2).trans y).trans
      ((Nat.pow_le_pow_left x 9).trans (by rw [← pow_mul]))
  apply (finishCap _ _ _ _).trans
  apply (Nat.pow_le_pow_left ((tapeCap _ _ _).trans (Nat.pow_le_pow_left z 6)) 26).trans
  rw [← pow_mul,← pow_mul]

def liveMachine := Code.seq wipeOne (.seq discard (.seq eraseFlags (.seq dropHead
  (.seq rowsMachine finishRows))))

theorem growClock (L a b : ℕ) (h : a ≤ b) : (L+2)^a ≤ (L+2)^b :=
  Nat.pow_le_pow_right (Nat.succ_pos _) h

theorem liveMachine_run (h : 0 ∉ counts t) :
    ∃ (x : Instance) (k : ℕ), k ≤ ((dataWord t).length+2)^46334 ∧
      Runs liveMachine ![deck t (dataWord t),labelWord t,[]] ![encode unary x,[],[]] k ∧
      (packs t ↔ feasible x) := by
  let ds := primeList (labelsNeeded t)
  let ws := deterministicList h
  have pr (j) (hj : j ∈ ds) := ((primeList_spec _).2 j (List.mem_toFinset.mpr hj)).2.1
  have dn : ds.Nodup := (primeList_sorted _).imp (fun z => ne_of_lt z)
  have out : 3 ∉ ds := fun hj => (lt_irrefl 3) (pr _ hj)
  obtain ⟨_,_,w,ew,_,lab⟩ := deterministicList_spec h
  have av : (vertexOrder t).toFinset = univ := by ext v;simp [vertexOrder_mem]
  have div := lab.total
  rw [← (row_sums _ (vertexOrder_nd t) av lab).1,ew] at div
  obtain ⟨b,bw,eq,ok⟩ := sortedReduction h
  obtain ⟨_,l,p⟩ := weightMachine_run h
  obtain ⟨_,m,q⟩ := buildRows_run ws ds pr div (liveOutput t)
  change List.ofFn b.L = descending (rawRows ds ws) at eq
  rw [← eq] at q
  have pos : 0 ∉ List.ofFn b.L := by
    intro hyp
    obtain ⟨i,e⟩ := List.mem_ofFn.mp hyp
    exact (b.lengthsPos i).ne' e
  have ne : List.ofFn b.L ≠ [] := by
    intro e
    have a := congrArg List.length e
    rw [List.length_ofFn,List.length_nil] at a
    exact b.batchPos.ne' a
  obtain ⟨_,d,u⟩ := finishRows_run (List.ofFn b.L) ws ds pos ne (liveOutput t)
  rw [encodeFinal b ws ds bw dn out] at u
  obtain ⟨_,g,v⟩ := discard_run (3*t.m) (flagged (canonical t) (dataWord t)) []
  refine ⟨_,_,?_,Runs.seq (wipe_run (deck t (dataWord t)) (labelWord t) [])
    (Runs.seq v (Runs.seq (eraseFlags_run _ _ _) (Runs.seq (drop_run false _ _)
      (Runs.seq (Runs.seq p q) u)))),ok.symm⟩
  rw [eq] at d
  let L := (dataWord t).length
  have a := ((Nat.add_le_add l m).trans (rowsClock h)).trans (growClock L 7723 46332 (by decide))
  have f := d.trans (lastClock h)
  obtain ⟨_,_,_,lablen,_,_,_,c,_,_,_,n,_⟩ := tableEnvelope h
  have small : 2*(labelWord t).length+1+(3*t.m*3+2+(3*(canonical t).length+1+1)) ≤ (L+2)^46332 := by
    have j : 8*envelope t+5 ≤ (L+2)^36 := by
      have z : 1 ≤ envelope t := Nat.one_le_pow _ _ (by omega)
      rw [show 36 = 32+4 by decide,pow_add]
      have y := Nat.pow_le_pow_left (show 2 ≤ L+2 by omega) 4
      exact le_trans (show 8*envelope t+5 ≤ envelope t*2^4 by omega) (Nat.mul_le_mul_left _ y)
    exact (show 2*(labelWord t).length+1+(3*t.m*3+2+(3*(canonical t).length+1+1)) ≤ 8*envelope t+5 by omega).trans (j.trans (growClock L 36 46332 (by decide)))
  change _ ≤ (L+2)^46334
  rw [show 46334 = 46332+2 by decide,pow_add]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2 ≤ L+2 by omega) 2))
  unfold L at *;omega

theorem strongMachine : StrongHard := strong_of_live liveMachine 46334 (fun _ h => liveMachine_run h)

end Boundless.Curated.CS_A_ARCH_0053.StackCode
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393, assisted by OpenAI Codex.
namespace BinaryWave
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
  | some none => 8*A+4
  | some (some i) => 8*a i

theorem gapReduction (a : I → ℕ) (A : ℕ) (ha : ∀ i, 0 < a i) (tot : ∑ i,a i = 2*A) :
    (One (tiles a A) (8*A+2) ∨ Two (tiles a A) (8*A+2)) ↔
    ∃ s : Finset I, ∑ i ∈ s,a i = A := by
  classical
  have vol : ∑ i, tiles a A i = 3*(8*A+2) := by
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
        (if none ∈ s then 2 else 0) + ((if some none ∈ s then 8*A+4 else 0) +
          8 * ∑ i ∈ univ.filter (fun i => some (some i) ∈ s),a i) := by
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
    Budget8 (tiles a A) (8*A+2) ↔ ∃ s : Finset I, ∑ i ∈ s,a i = A := by
  rw [← gapReduction a A ha tot]
  constructor
  · exact lowProfile ⟨none,rfl⟩
  rintro (h|h)
  · have vol : ∑ i, tiles a A i = 3*(8*A+2) := by
      rw [Fintype.sum_option,Fintype.sum_option]
      simp only [tiles,← mul_sum,tot]
      omega
    exact (noOne vol ⟨none,rfl⟩ h).elim
  exact realize h
end BinaryWave
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
open Finset BinaryWave
variable {I : Type} [Fintype I]

def waveBase (b : Batch) (p : Plan b) := layer b p 0 + 2*heightSum b p

theorem budgetBridge (b : Batch) (L : I → ℕ) (e : I ≃ Fin b.B) (he : ∀ i,b.L (e i) = L i) :
    Budget8 L b.W ↔ ∃ p : Plan b, waveBase b p ≤ 8 := by
  have vol : (∑ i,b.L i) = ∑ i,L i := by rw [← Equiv.sum_comp e];simp [he]
  have bound (p : Plan b) (t : ℕ) (ht : (∑ i,b.L i) ≤ t) : layer b p t = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply (ceilSpec b.widthPos _ _).mpr
    rw [zero_mul]
    apply le_of_eq
    apply sum_eq_zero
    intro i _
    have h : b.L i ≤ t := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ht
    have u : t ≤ t*count p i := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp [not_lt.mpr (h.trans u)]
  constructor
  · rintro ⟨k,c,hk,_,hc,h⟩
    let p : Plan b := fun j => ⟨k (e.symm j)-1,by
      have y := hk (e.symm j)
      rw [← he,Equiv.apply_symm_apply] at y
      omega⟩
    have f (i) : count p (e i) = k i := by
      simp only [count,p,Equiv.symm_apply_apply]
      exact Nat.sub_add_cancel (hk i).1
    have u (t) : layer b p t ≤ c t := by
      apply (ceilSpec b.widthPos _ _).mpr
      rw [← Equiv.sum_comp e]
      simp only [he,f]
      exact hc t
    have y : heightSum b p ≤ ∑ t ∈ range ((∑ i,L i)+4),c t := by
      rw [heightSum,vol]
      exact (sum_le_sum (fun i _ => u i)).trans (sum_le_sum_of_subset (range_mono (by omega)))
    exact ⟨p,(Nat.add_le_add (u 0) (Nat.mul_le_mul_left _ y)).trans h⟩
  · rintro ⟨p,h⟩
    have cap (t : ℕ) : (∑ i, if t*count p (e i) < L i then count p (e i) else 0) ≤
        layer b p t*b.W := by
      simp only [← he]
      rw [Equiv.sum_comp e (fun j => if t*count p j < b.L j then count p j else 0)]
      exact (ceilSpec b.widthPos _ _).mp le_rfl
    refine ⟨fun i => count p (e i),layer b p,fun i => ⟨Nat.succ_pos _,?_⟩,?_,cap,?_⟩
    · rw [← he];exact (p (e i)).isLt
    · have pos (i) : 0 < L i := he i ▸ b.lengthsPos (e i)
      simpa [pos] using cap 0
    · rw [← vol,show (∑ t ∈ range ((∑ i,b.L i)+4),layer b p t) = heightSum b p by
        exact (sum_subset (range_mono (Nat.le_add_right _ 4))
          (fun t _ ht => bound p t (not_lt.mp (mt mem_range.mpr ht)))).symm]
      exact h

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
open Finset BinaryWave

theorem roomBits (n : ℕ) : n < 2^n.bits.length := by
  induction n using Nat.binaryRec' with
  | zero => decide
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h,List.length_cons,pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

def slackBits (A : ℕ) := A.bits.length+5
def gapScale (A k : ℕ) := 2^(slackBits A+k)

def gapInstance (b : Batch) (A k : ℕ) : Instance :=
  ⟨b,gapScale A k,2*(gapScale A k : ℚ),1,1,8*(gapScale A k : ℚ)+2^slackBits A,by
    unfold gapScale;exact ⟨by positivity,by positivity,one_pos,one_pos,by positivity⟩⟩

theorem gapTime (b : Batch) (A k : ℕ) (p : Plan b) :
    time (gapInstance b A k) p = (gapScale A k : ℝ)*waveBase b p +
      if 1 < fan b p then 1+(fan b p : ℝ) else 0 := by
  simp [time,cost,gapInstance,waveBase]
  ring

theorem chooseScale (ρ : ℚ) (h : 8*ρ < 9) :
    ∃ k : ℕ, (ρ:ℝ)*(8*2^k+1) < 9*2^k := by
  have u : 8*(ρ:ℝ) < 9 := by exact_mod_cast h
  obtain ⟨k,hk⟩ := exists_nat_gt ((ρ:ℝ)/(9-8*ρ))
  have a : (k:ℝ) < 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k))
  have d := (div_lt_iff₀ (by linarith : 0 < 9-8*(ρ:ℝ))).mp (hk.trans a)
  exact ⟨k,by linarith⟩

theorem gapCosts (b : Batch) (A k : ℕ) (ρ : ℚ)
    (vol : (∑ i,b.L i) = 3*(8*A+2)) (hk : (ρ:ℝ)*(8*2^k+1) < 9*2^k) :
    ((∃ p : Plan b,waveBase b p ≤ 8) → feasible (gapInstance b A k)) ∧
    (¬ (∃ p : Plan b,waveBase b p ≤ 8) →
      ∀ p : Plan b,(ρ:ℝ)*(gapInstance b A k).M < time (gapInstance b A k) p) := by
  have M : ((gapInstance b A k).M : ℝ) = 8*(gapScale A k : ℝ)+2^slackBits A := by
    simp [gapInstance]
  constructor
  · rintro ⟨p,hp⟩
    have f : fan b p ≤ 3*(8*A+2) := by
      rw [← vol]
      apply Finset.sup_le
      intro i hi
      exact le_trans (show count p i ≤ b.L i from (p i).isLt)
        (single_le_sum (fun _ _ => Nat.zero_le _) hi)
    have c : 1+fan b p ≤ 2^slackBits A := by
      rw [slackBits,pow_add];have := roomBits A;omega
    have d : 1+(fan b p : ℝ) ≤ 2^slackBits A := by exact_mod_cast c
    refine ⟨p,?_⟩
    rw [gapTime,M,mul_comm (gapScale A k : ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity))
      (by split <;> first | exact d | positivity)
  · intro no p
    have g : 9 ≤ waveBase b p := by
      by_contra! h;exact no ⟨p,by omega⟩
    have l := mul_lt_mul_of_pos_right hk (by positivity : (0:ℝ) < 2^slackBits A)
    rw [M,gapTime]
    apply lt_of_lt_of_le (b:=(gapScale A k : ℝ)*9)
    · simp only [gapScale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add];linarith
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by exact_mod_cast g) (by positivity))
      (by split <;> positivity)

def gapRows (A : ℕ) (xs : List ℕ) := 2 :: (8*A+4) :: xs.map (fun x => 8*x)

theorem gapBatch {n : ℕ} (a : Fin n → ℕ) (A : ℕ) (ha : ∀ i,0 < a i)
    (tot : (∑ i,a i) = 2*A) :
    ∃ b : Batch, b.B = n+2 ∧ b.W = 8*A+2 ∧
      List.ofFn b.L = descending (gapRows A (List.ofFn a)) ∧
      (∑ i,b.L i) = 3*(8*A+2) ∧
      ((∃ p : Plan b,waveBase b p ≤ 8) ↔ ∃ s : Finset (Fin n), (∑ i ∈ s,a i) = A) := by
  have pos : ∀ j,0 < tiles a A j := by
    rintro (_|(_|i)) <;> simp [tiles,ha]
  have c : 0 < Fintype.card (Option (Option (Fin n))) := by simp
  let b := orderBatch (tiles a A) (8*A+2) c (by omega) pos
  obtain ⟨e,he⟩ := orderRows (tiles a A) (8*A+2) c (by omega) pos
  change ∀ i,b.L (e i) = tiles a A i at he
  refine ⟨b,by simp [b,orderBatch],rfl,?_,?_,(budgetBridge b _ e he).symm.trans (partitionIff a A ha tot)⟩
  · symm
    apply descending_eq
    apply List.perm_iff_count.mpr
    intro x
    rw [gapRows,List.count_cons,List.count_cons,countValues,List.map_ofFn,List.sum_ofFn,
      List.count_ofFn,← show (∑ i, if b.L i = x then 1 else 0 : ℕ) = (univ.filter fun i => b.L i = x).card by
        rw [sum_boole,Nat.cast_id],← Equiv.sum_comp e]
    simp only [he,Fintype.sum_option,tiles,beq_iff_eq,Function.comp_apply];omega
  · rw [← Equiv.sum_comp e]
    simp only [he,Fintype.sum_option,tiles,← mul_sum,tot]
    omega

def gapFields (A k : ℕ) :=
  [gapScale A k,1,2*gapScale A k,1,1,1,1,1,8*gapScale A k+2^slackBits A,1]

def gapWord (A k : ℕ) (xs : List ℕ) :=
  binary (xs.length+2) ++ (binary (8*A+2) ++
    ((descending (gapRows A xs)).flatMap binary ++ (gapFields A k).flatMap binary))

theorem gapEncoding (b : Batch) (code : ℕ → Word) (A k : ℕ) :
    encode code (gapInstance b A k) = code b.B ++ (code b.W ++
      ((List.ofFn b.L).flatMap code ++ (gapFields A k).flatMap code)) := by
  simp only [encode,gapInstance,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil]
  norm_cast
  norm_num only [Rat.num_one,Rat.den_one,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
  simp [gapFields]

theorem gapWire {n : ℕ} (a : Fin n → ℕ) (A k : ℕ) (ha : ∀ i,0 < a i)
    (tot : (∑ i,a i) = 2*A) (ρ : ℚ) (hk : (ρ:ℝ)*(8*2^k+1) < 9*2^k) :
    ∃ x : Instance, encode binary x = gapWord A k (List.ofFn a) ∧
      let yes := ∃ s : Finset (Fin n), (∑ i ∈ s,a i) = A
      (yes → feasible x) ∧ (¬yes → ∀ p, (ρ:ℝ)*x.M < time x p) := by
  obtain ⟨b,bl,bw,rows,vol,eq⟩ := gapBatch a A ha tot
  obtain ⟨u,v⟩ := gapCosts b A k ρ vol hk
  refine ⟨gapInstance b A k,?_,fun h => u (eq.mpr h),fun h => v (mt eq.mp h)⟩
  rw [gapEncoding,rows,bl,bw,gapWord,List.length_ofFn]

theorem gapOfCompiler (compiler : ∀ k : ℕ, ∃ (m : Machine) (d : ℕ),
    ∀ (n A : ℕ) (a : Fin n → ℕ), 0 < n → (∀ i, 0 < a i) → (∑ i,a i) = 2*A →
      computes m d (binary n ++ binary A ++ (List.ofFn a).flatMap binary)
        (gapWord A k (List.ofFn a))) : Gap := by
  intro ρ _ h
  obtain ⟨k,hk⟩ := chooseScale ρ h
  obtain ⟨m,d,run⟩ := compiler k
  refine ⟨m,d,?_⟩
  intro n A a hn ha tot
  obtain ⟨x,enc,ok⟩ := gapWire a A k ha tot ρ hk
  exact ⟨x,by rw [enc];exact run n A a hn ha tot,ok⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def digitWord (bs : Word) := frameAux bs ++ [false]
def digitRow (x : ℕ) := digitWord x.bits

theorem digitCons (b : Bool) (bs r : Word) :
    digitWord (b::bs) ++ r = true :: b :: (digitWord bs ++ r) := by
  simp [digitWord,frameAux]

def takeBits := Code.loop (fun h => h 1 == some true)
  (.atom fun h => ![[],[],keep h 0 ++ keep h 2])

theorem takeBits_run (bs r a b : Word) :
    Runs takeBits ![bs ++ r,unary bs.length ++ a,b]
      ![r,false :: a,bs.reverse ++ b] (2*bs.length+1) := by
  induction bs generalizing b with
  | nil => exact Runs.stop rfl
  | cons x xs ih =>
    rw [List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc,
      show unary (xs.length+1) ++ a = true :: (unary xs.length ++ a) by simp [unary,List.replicate_succ],
      show 2*(xs.length+1)+1 = 1+1+(2*xs.length+1) by omega]
    refine Runs.more rfl (atomEq ?_) (ih (x::b))
    funext i;fin_cases i <;> cases b <;> rfl

def unpackBinary := Code.seq (emitNumber []) takeBits

theorem unpackBinary_run (x : ℕ) (r a : Word) :
    Runs unpackBinary ![binary x ++ r,a,[]]
      ![r,false :: a,x.bits.reverse] (4*x.bits.length+4) := by
  have q := takeBits_run x.bits r a []
  rw [List.append_nil] at q
  rw [binary,List.append_assoc,show 4*x.bits.length+4 =
    1+(2*x.bits.length+2)+(2*x.bits.length+1) by omega]
  exact Runs.seq (emitNumber_run _ [] _ _) q

def frameBinary (low : Word) := Code.seq unpackBinary
  (.seq (permCode flip01 packFlags) (push [] (frameAux low) []))

theorem frameBinary_run (x : ℕ) (low r a : Word) :
    Runs (frameBinary low) ![binary x ++ r,a,[]]
      ![r,digitWord (low ++ x.bits) ++ a,[]] (6*x.bits.length+6) := by
  have q := perm_run _ flip01_inv (packFlags_run x.bits (false :: a) r)
  have e (x y z : Word) : ![x,y,z] ∘ flip01 = ![y,x,z] := by funext i;fin_cases i <;> rfl
  rw [e,e] at q
  rw [show 6*x.bits.length+6 = 4*x.bits.length+4+(2*x.bits.length+1+1) by omega,
    show digitWord (low ++ x.bits) ++ a = frameAux low ++ (frameAux x.bits ++ false :: a)
      by simp [digitWord,frameAux,List.flatMap_append,List.append_assoc]]
  exact Runs.seq (unpackBinary_run x r a) (Runs.seq q (push_run [] (frameAux low) [] r _ []))

theorem shiftThree (x : ℕ) (hx : 0 < x) (b c d : Bool) :
    (Nat.bit b (Nat.bit c (Nat.bit d x))).bits = b::c::d::x.bits := by
  rw [Nat.bits_append_bit _ _ (by cases c <;> cases d <;> simp [Nat.bit,hx.ne']),
    Nat.bits_append_bit _ _ (by cases c <;> cases d <;> simp [Nat.bit,hx.ne']),
    Nat.bits_append_bit _ _ (by omega)]

theorem octupleBits (x : ℕ) (hx : 0 < x) :
    (8*x).bits = [false,false,false] ++ x.bits ∧
    (8*x+2).bits = [false,true,false] ++ x.bits ∧
    (8*x+4).bits = [false,false,true] ++ x.bits := by
  have u := shiftThree x hx false false false
  have v := shiftThree x hx false true false
  have w := shiftThree x hx false false true
  simp only [Nat.bit] at u v w
  rw [show 8*x = 2*(2*(2*x)) by ring,show 2*(2*(2*x))+2 = 2*(2*(2*x)+1) by ring,
    show 2*(2*(2*x))+4 = 2*(2*(2*x+1)) by ring]
  exact ⟨u,v,w⟩


def frameItems := Code.loop (fun h => (h 0).isSome) (frameBinary [false,false,false])
def digitStream (xs : List ℕ) := xs.reverse.flatMap digitRow

theorem frameItems_run (xs : List ℕ) (pos : ∀ x ∈ xs,0 < x) (a : Word) :
    ∃ k ≤ 7*(xs.flatMap binary).length+1, Runs frameItems ![xs.flatMap binary,a,[]]
      ![[],digitStream (xs.map fun x => 8*x) ++ a,[]] k := by
  induction xs generalizing a with
  | nil => exact ⟨1,by simp,Runs.stop rfl⟩
  | cons x xs ih =>
    obtain ⟨_,l,p⟩ := ih (fun i hi => pos i (by simp [hi])) (digitRow (8*x) ++ a)
    have u := frameBinary_run x [false,false,false] (xs.flatMap binary) a
    rw [← (octupleBits x (pos x (by simp))).1] at u
    have e : (binary x ++ xs.flatMap binary).head?.isSome = true := by
      unfold binary unary
      cases x.bits.length <;> simp [List.replicate_succ]
    have h : (binary x).length = 2*x.bits.length+1 := by simp [binary,unary];omega
    rw [List.flatMap_cons,List.length_append,h,List.map_cons,digitStream,List.reverse_cons,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    exact ⟨_,by omega,Runs.more e u p⟩

def frameBatch := Code.seq (push [] (digitRow 2) [])
  (.seq (frameBinary [false,false,true]) frameItems)

theorem frameBatch_run (A : ℕ) (ha : 0 < A) (xs : List ℕ) (pos : ∀ x ∈ xs,0 < x) :
    ∃ k ≤ 7*(binary A ++ xs.flatMap binary).length+2, Runs frameBatch
      ![binary A ++ xs.flatMap binary,[],[]] ![[],digitStream (gapRows A xs),[]] k := by
  have u := frameBinary_run A [false,false,true] (xs.flatMap binary) (digitRow 2 ++ [])
  rw [← (octupleBits A ha).2.2] at u
  obtain ⟨_,l,p⟩ := frameItems_run xs pos (digitRow (8*A+4) ++ (digitRow 2 ++ []))
  have eq : digitStream (gapRows A xs) =
      digitStream (xs.map fun x => 8*x) ++ (digitRow (8*A+4) ++ (digitRow 2 ++ [])) := by
    simp [digitStream,gapRows,List.append_assoc]
  rw [eq,List.length_append,show (binary A).length = 2*A.bits.length+1 by simp [binary,unary];omega]
  exact ⟨_,by omega,Runs.seq (push_run [] (digitRow 2) [] _ [] []) (Runs.seq u p)⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def digitUpdate (x y f : Bool) := if x == y then f else y

def digitLess : Word → Word → Bool → Bool
  | [],[],f => f
  | [],_::_,_ => true
  | _::_,[],_ => false
  | x::xs,y::ys,f => digitLess xs ys (digitUpdate x y f)

theorem digitLess_spec (x y : ℕ) (f : Bool) :
    digitLess x.bits y.bits f = (decide (x<y) || (decide (x=y) && f)) := by
  induction x using Nat.binaryRec' generalizing y f with
  | zero =>
    induction y using Nat.binaryRec' with
    | zero => rfl
    | bit b y h =>
      rw [Nat.bits_append_bit _ _ h]
      cases b <;> simp [digitLess,Nat.bit]; (simp at h;omega)
  | bit b x hx ih =>
    rw [Nat.bits_append_bit _ _ hx]
    induction y using Nat.binaryRec' with
    | zero => cases b <;> simp [digitLess,Nat.bit]; (simp at hx;omega)
    | bit c y hy =>
      rw [Nat.bits_append_bit _ _ hy,digitLess,ih]
      apply Bool.eq_iff_iff.mpr
      cases b <;> cases c <;> cases f <;> simp [Nat.bit,digitUpdate] <;> omega

def compareDigits := Code.loop (fun h => h 0 == some true && h 1 == some true)
  (.seq (.atom fun h => ![[],[],keep h 2])
    (.atom fun h => ![[],[],[digitUpdate (h 0 |>.getD false) (h 1 |>.getD false) (h 2 |>.getD false)]]))

def endCompare := Code.atom fun h => ![keep h 0,keep h 1,
  [if h 0 == some true then false else if h 1 == some true then true else (h 2).getD false]]

theorem compareDigits_run (xs ys : Word) (f : Bool) (r a : Word) :
    ∃ k u v, k+(digitWord u ++ r).length+(digitWord v ++ a).length ≤ 4*(xs.length+ys.length)+r.length+a.length+4 ∧
      Runs (.seq compareDigits endCompare) ![digitWord xs ++ r,digitWord ys ++ a,[f]]
        ![digitWord u ++ r,digitWord v ++ a,[digitLess xs ys f]] k := by
  induction xs generalizing ys f with
  | nil =>
    cases ys with
    | nil => exact ⟨1+1,[],[],by simp [digitWord,frameAux];omega,Runs.seq (Runs.stop rfl)
        (by apply atomEq;funext i;fin_cases i <;> rfl)⟩
    | cons y ys =>
      rw [digitCons]
      exact ⟨1+1,[],y::ys,
        by simp [digitWord,frameAux,List.length_flatMap];omega,
        Runs.seq (Runs.stop rfl) (by apply atomEq;funext i;fin_cases i <;> rfl)⟩
  | cons x xs ih =>
    rw [digitCons]
    cases ys with
    | nil =>
      exact ⟨1+1,x::xs,[],
        by simp [digitWord,frameAux,List.length_flatMap];omega,
        Runs.seq (Runs.stop rfl) (by apply atomEq;funext i;fin_cases i <;> rfl)⟩
    | cons y ys =>
      rw [digitCons,digitLess]
      obtain ⟨k,u,v,l,p⟩ := ih ys (digitUpdate x y f)
      cases p with
      | seq p q =>
        rw [List.length_cons,List.length_cons]
        refine ⟨_,u,v,?_,Runs.seq (Runs.more rfl (Runs.seq (t:=![x :: (digitWord xs ++ r),y :: (digitWord ys ++ a),[f]]) (atomEq ?_) (atomEq ?_)) p) q⟩
        · omega
        · funext i;fin_cases i <;> rfl
        · funext i;fin_cases i <;> rfl

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def stripDigits := Code.loop (fun h => h 0 == some true)
  (.seq dropHead (.atom fun h => ![[],keep h 1,keep h 0 ++ keep h 2]))

theorem stripDigits_run (bs r a b : Word) :
    Runs stripDigits ![digitWord bs ++ r,a,b]
      ![false :: r,a,bs.reverse ++ b] (3*bs.length+1) := by
  induction bs generalizing b with
  | nil => exact Runs.stop rfl
  | cons x xs ih =>
    rw [digitCons,List.length_cons,List.reverse_cons,List.append_assoc,
      show 3*(xs.length+1)+1 = 1+(1+1)+(3*xs.length+1) by omega]
    refine Runs.more rfl (Runs.seq (t:=![x :: (digitWord xs ++ r),a,b]) (atomEq ?_) (atomEq ?_)) (ih (x::b))
    · funext i;fin_cases i <;> cases a <;> cases b <;> rfl
    · funext i;fin_cases i <;> cases a <;> cases b <;> rfl

def moveDigits := Code.seq stripDigits (.seq (.atom fun h => ![[],false :: keep h 1,keep h 2])
  (permCode flip01 packFlags))

theorem moveDigits_run (bs r a : Word) :
    Runs moveDigits ![digitWord bs ++ r,a,[]] ![r,digitWord bs ++ a,[]] (5*bs.length+3) := by
  have p := stripDigits_run bs r a []
  rw [List.append_nil] at p
  have q := perm_run _ flip01_inv (packFlags_run bs (false :: a) r)
  have e (x y z : Word) : ![x,y,z] ∘ flip01 = ![y,x,z] := by funext i;fin_cases i <;> rfl
  rw [e,e] at q
  rw [show 5*bs.length+3 = 3*bs.length+1+(1+(2*bs.length+1)) by omega,
    show digitWord bs ++ a = frameAux bs ++ false :: a by simp [digitWord,List.append_assoc]]
  refine Runs.seq p (Runs.seq (atomEq ?_) q)
  funext i;fin_cases i <;> cases a <;> cases bs.reverse <;> rfl

def cleanDigitTail := Code.loop (fun h => h 1 == some true) (.seq popOne popOne)
theorem cleanDigitTail_run (xs r a b : Word) :
    Runs cleanDigitTail ![r,digitWord xs ++ a,b] ![r,false :: a,b] (3*xs.length+1) := by
  induction xs with
  | nil => exact Runs.stop rfl
  | cons x xs ih =>
    rw [digitCons,List.length_cons,show 3*(xs.length+1)+1 = 1+(1+1)+(3*xs.length+1) by omega]
    exact Runs.more rfl (Runs.seq (popAny true _ _ _) (popAny x _ _ _)) ih

def checkDigitOrder := Code.seq moveDigits (.seq (push [] [] [false])
  (.seq (permCode flip01 (.seq compareDigits endCompare)) (.seq cleanDigitTail
    (.atom fun h => ![keep h 0,keep h 2,[]]))))

theorem digitSize (bs : Word) : (digitWord bs).length = 2*bs.length+1 := by
  simp [digitWord,frameAux,List.length_flatMap];omega

theorem checkDigitOrder_run (x y : ℕ) (r a : Word) :
    let w := digitRow x ++ (digitRow y ++ r)
    ∃ k ≤ 300*w.length+300, Runs (replayMain checkDigitOrder)
      ![w,a,[]] ![w,decide (x<y) :: a,[]] k := by
  obtain ⟨_,u,v,l,p⟩ := compareDigits_run x.bits y.bits false a r
  rw [digitLess_spec,Bool.and_false,Bool.or_false] at p
  have q := perm_run _ flip01_inv p
  have e (i j z : Word) : ![i,j,z] ∘ flip01 = ![j,i,z] := by funext i;fin_cases i <;> rfl
  rw [e,e] at q
  have z : Runs (.atom fun h => ![keep h 0,keep h 2,[]])
      ![digitWord v ++ r,false :: a,[decide (x<y)]] ![digitWord v ++ r,decide (x<y) :: a,[]] 1 := by
    apply atomEq;funext i;fin_cases i <;> cases digitWord v ++ r <;> rfl
  have j : ∃ k, Runs checkDigitOrder ![digitRow x ++ (digitRow y ++ r),a,[]]
      ![digitWord v ++ r,decide (x<y) :: a,[]] k ∧ k+2*(digitWord v ++ r).length ≤
        20*(x.bits.length+y.bits.length+r.length)+30 := by
    refine ⟨_,Runs.seq (moveDigits_run x.bits _ a) (Runs.seq (push_run [] [] [false] _ _ [])
      (Runs.seq q (Runs.seq (cleanDigitTail_run u _ _ _) z))),?_⟩
    simp only [List.length_append,digitSize] at l ⊢
    omega
  obtain ⟨_,c,d⟩ := j
  obtain ⟨_,m,t⟩ := replayMain_run c rfl
  refine ⟨_,?_,t⟩
  simp only [digitRow,List.length_append,digitSize] at d m ⊢
  omega

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def skipDigit := Code.seq (permCode flip01 cleanDigitTail) dropHead
theorem skipDigit_run (bs r a : Word) :
    Runs skipDigit ![digitWord bs ++ r,a,[]] ![r,a,[]] (3*bs.length+1+1) := by
  have q := perm_run _ flip01_inv (cleanDigitTail_run bs a r [])
  have e (i j z : Word) : ![i,j,z] ∘ flip01 = ![j,i,z] := by funext i;fin_cases i <;> rfl
  rw [e,e] at q
  exact Runs.seq q (drop_run _ _ _)

def backDigit := permCode flip01 moveDigits
theorem backDigit_run (bs r a : Word) :
    Runs backDigit ![r,digitWord bs ++ a,[]] ![digitWord bs ++ r,a,[]] (5*bs.length+3) := by
  have q := perm_run _ flip01_inv (moveDigits_run bs a r)
  have e (i j z : Word) : ![i,j,z] ∘ flip01 = ![j,i,z] := by funext i;fin_cases i <;> rfl
  rw [e,e] at q
  exact q

def advanceDigit := Code.seq (replayMain (.seq skipDigit moveDigits))
  (.seq moveDigits (.seq skipDigit backDigit))

theorem advanceDigit_run (x y : ℕ) (r a : Word) :
    let w := digitRow x ++ (digitRow y ++ r)
    ∃ k ≤ 200*w.length+150, Runs advanceDigit ![w,a,[]]
      ![digitRow x ++ r,digitRow y ++ a,[]] k := by
  obtain ⟨_,m,p⟩ := replayMain_run (Runs.seq (skipDigit_run x.bits _ a)
    (moveDigits_run y.bits r a)) rfl
  refine ⟨_,?_,Runs.seq p (Runs.seq (moveDigits_run x.bits _ _)
    (Runs.seq (skipDigit_run y.bits r _) (backDigit_run x.bits r _)))⟩
  simp only [digitRow,List.length_append,digitSize] at m ⊢
  omega

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def digitTape (xs : List ℕ) := xs.flatMap digitRow ++ [false]
def seekBitRow := Code.loop (fun h => h 1 == some true)
  (.seq popOne (.seq advanceDigit (replayMain checkDigitOrder)))

theorem tapeCons (x : ℕ) (xs : List ℕ) :
    digitTape (x::xs) = digitRow x ++ digitTape xs := by simp [digitTape,List.append_assoc]

theorem lookBit (x : ℕ) (xs : List ℕ) (a : Word) :
    let w := digitRow x ++ digitTape xs
    ∃ k ≤ 300*w.length+300, Runs (replayMain checkDigitOrder) ![w,a,[]]
      ![w,decide (x<xs.headD 0) :: a,[]] k := by
  cases xs with
  | nil => exact checkDigitOrder_run x 0 [] a
  | cons y ys => rw [tapeCons];exact checkDigitOrder_run x y _ a

theorem seekBitRow_run (x : ℕ) (xs : List ℕ) (a : Word) (B : ℕ)
    (bd : (digitRow x ++ digitTape xs).length ≤ B) :
    ∃ us vs : List ℕ, us ++ vs = xs ∧ us ++ x::vs = xs.orderedInsert beforeRow x ∧
      ∃ k ≤ xs.length*(500*B+452)+1, Runs seekBitRow
        ![digitRow x ++ digitTape xs,decide (x<xs.headD 0) :: a,[]]
        ![digitRow x ++ digitTape vs,false :: (us.reverse.flatMap digitRow ++ a),[]] k := by
  induction xs generalizing a with
  | nil =>
    simp only [List.headD_nil,Nat.not_lt_zero,decide_false]
    exact ⟨[],[],rfl,rfl,1,by simp,Runs.stop rfl⟩
  | cons y ys ih =>
    simp only [List.headD_cons]
    by_cases h : x < y
    · rw [tapeCons] at bd
      have bs : (digitRow x ++ digitTape ys).length ≤ B := by
        simp only [List.length_append] at bd ⊢;omega
      obtain ⟨us,vs,e,f,_,m,u⟩ := ih (digitRow y ++ a) bs
      obtain ⟨_,d,p⟩ := advanceDigit_run x y (digitTape ys) a
      obtain ⟨_,g,q⟩ := lookBit x ys (digitRow y ++ a)
      refine ⟨y::us,vs,by simp [e],?_,?_⟩
      · rw [List.orderedInsert_of_not_le beforeRow ys (not_le_of_gt h)]
        simp [f]
      simp only [h,decide_true,tapeCons,List.length_cons,Nat.succ_mul ys.length,
        List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
      exact ⟨_,by omega,Runs.more rfl (Runs.seq (popAny true _ _ _) (Runs.seq p q)) u⟩
    · simp only [h,decide_false]
      exact ⟨[],y::ys,rfl,by simp [List.orderedInsert,beforeRow,le_of_not_gt h],1,by omega,Runs.stop rfl⟩

def rewindBits := Code.loop (fun h => (h 1).isSome) backDigit

theorem digitNonempty (x : ℕ) (a : Word) : (digitRow x ++ a).head?.isSome = true := by
  unfold digitRow
  cases x.bits <;> simp [digitWord,frameAux]

theorem rewindBits_run (us : List ℕ) (r : Word) :
    ∃ k ≤ 4*(us.flatMap digitRow).length+1, Runs rewindBits ![r,us.reverse.flatMap digitRow,[]]
      ![us.flatMap digitRow ++ r,[],[]] k := by
  induction us using List.reverseRecOn generalizing r with
  | nil => exact ⟨1,by simp,Runs.stop rfl⟩
  | append_singleton xs y ih =>
    obtain ⟨_,l,p⟩ := ih (digitRow y ++ r)
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.flatMap_cons,
      List.flatMap_append,List.flatMap_nil,List.append_nil,List.append_assoc,List.length_append]
    refine ⟨_,?_,Runs.more (digitNonempty y _) (backDigit_run y.bits r _) p⟩
    rw [digitRow,digitSize];omega

def insertDigit := Code.seq (replayMain checkDigitOrder) (.seq seekBitRow (.seq popOne rewindBits))

theorem insertDigit_run (x : ℕ) (xs : List ℕ) (B : ℕ)
    (bd : (digitRow x ++ digitTape xs).length ≤ B) :
    ∃ k ≤ 300*B+300+(xs.length*(500*B+452)+1+(1+(4*B+1))),
      Runs insertDigit ![digitRow x ++ digitTape xs,[],[]]
        ![digitTape (xs.orderedInsert beforeRow x),[],[]] k := by
  obtain ⟨_,l,p⟩ := lookBit x xs []
  obtain ⟨us,vs,e,f,_,m,q⟩ := seekBitRow_run x xs [] B bd
  rw [List.append_nil] at q
  obtain ⟨_,d,u⟩ := rewindBits_run us (digitRow x ++ digitTape vs)
  have v : (us.flatMap digitRow).length ≤ B := by
    rw [← e,digitTape,List.flatMap_append] at bd
    simp only [List.length_append] at bd;omega
  rw [← f,show digitTape (us ++ x::vs) = us.flatMap digitRow ++ (digitRow x ++ digitTape vs)
    by simp [digitTape,List.append_assoc]]
  exact ⟨_,by omega,Runs.seq p (Runs.seq q (Runs.seq (popOne_run _ _) u))⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
local instance : Std.Total beforeRow := ⟨fun a b => le_total b a⟩
local instance : IsTrans ℕ beforeRow := ⟨fun _ _ _ h g => le_trans g h⟩

def digitSort := Code.loop (fun h => (h 1).isSome) (.seq backDigit (shieldClosed insertDigit))
def digitStep (B : ℕ) := 5*B+7+9*(300*B+300+(B*(500*B+452)+1+(1+(4*B+1))))

theorem flatPerm {α : Type} {xs ys : List α} (p : xs.Perm ys) (f : α → Word) :
    (xs.flatMap f).length = (ys.flatMap f).length := by
  rw [List.length_flatMap,List.length_flatMap]
  exact (p.map _).sum_eq

theorem digitCount (xs : List ℕ) : xs.length ≤ (xs.flatMap digitRow).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append,digitRow,digitSize];omega

theorem digitSort_run (xs ys : List ℕ) (B : ℕ)
    (bd : (xs.flatMap digitRow).length+(digitTape ys).length ≤ B) (ord : ys.Pairwise beforeRow) :
    ∃ zs : List ℕ, zs.Perm (xs.reverse ++ ys) ∧ zs.Pairwise beforeRow ∧
    ∃ k ≤ xs.length*digitStep B+1, Runs digitSort
      ![digitTape ys,xs.flatMap digitRow,[]] ![digitTape zs,[],[]] k := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,by simp,ord,1,by simp,Runs.stop rfl⟩
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append] at bd
    have bx : (digitRow x ++ digitTape ys).length ≤ B := by rw [List.length_append];omega
    have sz : x.bits.length ≤ B := by rw [digitRow,digitSize] at bd;omega
    obtain ⟨_,g,p⟩ := insertDigit_run x ys B bx
    obtain ⟨_,l,q⟩ := shieldClosed_run p (xs.flatMap digitRow)
    have perm := List.perm_orderedInsert beforeRow x ys
    have cap : (xs.flatMap digitRow).length+(digitTape (ys.orderedInsert beforeRow x)).length ≤ B := by
      unfold digitTape at *
      rw [List.length_append,flatPerm perm,List.flatMap_cons,List.length_append]
      rw [List.length_append] at bd;omega
    obtain ⟨zs,e,o,_,m,u⟩ := ih (ys.orderedInsert beforeRow x) cap (List.Pairwise.orderedInsert x ys ord)
    refine ⟨zs,by simpa [List.append_assoc] using e.trans (perm.append_left xs.reverse),o,?_⟩
    have h : ys.length ≤ B := by
      have y := digitCount ys
      rw [digitTape,List.length_append] at bd;omega
    have d := Nat.mul_le_mul_right (500*B+452) h
    rw [List.flatMap_cons,List.length_cons,Nat.succ_mul xs.length]
    exact ⟨_,by unfold digitStep at *;omega,Runs.more (digitNonempty x _)
      (Runs.seq (backDigit_run x.bits _ _) q) u⟩

theorem sortedBits_run (xs : List ℕ) :
    let B := (xs.flatMap digitRow).length+1
    ∃ k ≤ xs.length*digitStep B+1, Runs digitSort ![[false],digitStream xs,[]]
      ![digitTape (descending xs),[],[]] k := by
  obtain ⟨zs,e,o,_,l,p⟩ := digitSort_run xs.reverse [] ((xs.flatMap digitRow).length+1)
    (by rw [flatPerm (List.reverse_perm xs)];simp [digitTape]) (by simp)
  rw [List.reverse_reverse,List.append_nil] at e
  have u := List.pairwise_mergeSort (le:=fun a b : ℕ => decide (b ≤ a))
    (by simp;intros;omega) (by simp;intros;omega) xs
  have eq : zs = descending xs := List.Perm.eq_of_pairwise (le:=beforeRow)
    (fun _ _ _ _ x y => le_antisymm y x) o (by simp only [decide_eq_true_eq] at u;exact u)
    (e.trans (List.mergeSort_perm _ _).symm)
  rw [eq] at p
  rw [List.length_reverse] at l
  exact ⟨_,l,p⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def reverseDigits := Code.loop (fun h => h 0 == some true) moveDigits

theorem reverseDigits_run (xs : List ℕ) (pos : ∀ x ∈ xs,0 < x) (a : Word) :
    ∃ k ≤ 4*(xs.flatMap digitRow).length+1, Runs reverseDigits ![digitTape xs,a,[]]
      ![[false],digitStream xs ++ a,[]] k := by
  induction xs generalizing a with
  | nil => exact ⟨1,by simp,Runs.stop rfl⟩
  | cons x xs ih =>
    obtain ⟨_,l,p⟩ := ih (fun y hy => pos y (by simp [hy])) (digitRow x ++ a)
    have e : (digitRow x ++ digitTape xs).head? = some true := by
      have d := roomBits x
      have h := pos x (by simp)
      unfold digitRow
      cases eq : x.bits with
      | nil => rw [eq,List.length_nil,pow_zero] at d;omega
      | cons b bs => rw [digitCons];rfl
    rw [tapeCons,List.flatMap_cons,List.length_append,digitStream,List.reverse_cons,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    refine ⟨_,?_,Runs.more (by change ((digitRow x ++ digitTape xs).head? == some true) = true;rw [e];rfl)
      (moveDigits_run x.bits _ _) p⟩
    rw [digitRow,digitSize];omega

def countDigits := Code.loop (fun h => h 0 == some true)
  (.seq dropHead (.atom fun h => ![[],true :: keep h 1,keep h 2]))

theorem countDigits_run (bs r a : Word) :
    Runs countDigits ![digitWord bs ++ r,a,[]]
      ![false :: r,List.replicate bs.length true ++ a,[]] (3*bs.length+1) := by
  induction bs generalizing a with
  | nil => exact Runs.stop rfl
  | cons x xs ih =>
    rw [digitCons,List.length_cons,show 3*(xs.length+1)+1 = 1+(1+1)+(3*xs.length+1) by omega,
      List.replicate_succ',List.append_assoc]
    refine Runs.more rfl (Runs.seq (drop_run _ _ _) (atomEq ?_)) (ih (true::a))
    funext i;fin_cases i <;> cases a <;> rfl

def emitBinary := Code.seq (replayMain (.seq stripDigits (shuttle true)))
  (.seq (push [] [false] []) (.seq countDigits dropHead))

theorem emitBinary_run (x : ℕ) (r a : Word) :
    ∃ k ≤ 300*(digitRow x ++ r).length+150, Runs emitBinary ![digitRow x ++ r,a,[]]
      ![r,binary x ++ a,[]] k := by
  have p := stripDigits_run x.bits r a []
  rw [List.append_nil] at p
  have q := shuttle_run true (false :: r) x.bits.reverse a
  simp only [ite_true,List.reverse_reverse,List.length_reverse] at q
  obtain ⟨_,l,u⟩ := replayMain_run (Runs.seq p q) rfl
  have v := countDigits_run x.bits r (false :: (x.bits ++ a))
  rw [show List.replicate x.bits.length true ++ false :: (x.bits ++ a) = binary x ++ a by
    simp [binary,unary,List.append_assoc]] at v
  refine ⟨_,?_,Runs.seq u (Runs.seq (push_run [] [false] [] _ _ []) (Runs.seq v (drop_run _ _ _)))⟩
  simp only [digitRow,List.length_append,digitSize,List.length_cons] at l ⊢
  omega

def emitAllBits := Code.loop (fun h => (h 0).isSome) emitBinary

theorem emitAllBits_run (xs : List ℕ) (a : Word) (B : ℕ) (bd : (xs.flatMap digitRow).length ≤ B) :
    ∃ k ≤ xs.length*(300*B+151)+1, Runs emitAllBits ![xs.flatMap digitRow,a,[]]
      ![[],xs.reverse.flatMap binary ++ a,[]] k := by
  induction xs generalizing a with
  | nil => exact ⟨1,by simp,Runs.stop rfl⟩
  | cons x xs ih =>
    rw [List.flatMap_cons] at bd
    obtain ⟨_,l,p⟩ := emitBinary_run x (xs.flatMap digitRow) a
    obtain ⟨_,d,q⟩ := ih (binary x ++ a) (by rw [List.length_append] at bd;omega)
    rw [List.flatMap_cons,List.length_cons,Nat.succ_mul xs.length,List.reverse_cons,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    exact ⟨_,by omega,Runs.more (digitNonempty x _) p q⟩

def serializeDigits := Code.seq reverseDigits (.seq dropHead (permCode flip01 emitAllBits))

theorem serializeDigits_run (xs : List ℕ) (pos : ∀ x ∈ xs,0 < x) :
    let B := (xs.flatMap digitRow).length
    ∃ k ≤ 4*B+1+(1+(xs.length*(300*B+151)+1)), Runs serializeDigits ![digitTape xs,[],[]]
      ![xs.flatMap binary,[],[]] k := by
  obtain ⟨_,l,p⟩ := reverseDigits_run xs pos []
  rw [List.append_nil] at p
  obtain ⟨_,d,q⟩ := emitAllBits_run xs.reverse [] _ (flatPerm (List.reverse_perm xs) digitRow).le
  rw [List.length_reverse] at d
  rw [List.reverse_reverse,List.append_nil] at q
  have u := perm_run _ flip01_inv q
  have e (i j z : Word) : ![i,j,z] ∘ flip01 = ![j,i,z] := by funext i;fin_cases i <;> rfl
  rw [e,e] at u
  exact ⟨_,Nat.add_le_add l (Nat.add_le_add le_rfl d),Runs.seq p (Runs.seq (drop_run _ _ _) u)⟩

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

theorem digitExpansion (xs : List ℕ) (pos : ∀ x ∈ xs,0 < x) :
    ((xs.map fun x => 8*x).flatMap digitRow).length ≤ 7*(xs.flatMap binary).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have d := ih fun y hy => pos y (by simp [hy])
    rw [List.map_cons,List.flatMap_cons,List.length_append,digitRow,digitSize,
      (octupleBits x (pos x (by simp))).1,List.length_append,List.flatMap_cons,List.length_append,
      show (binary x).length = 2*x.bits.length+1 by simp [binary,unary];omega]
    simp only [List.length_cons,List.length_nil];omega

theorem gapRowSize (A : ℕ) (ha : 0 < A) (xs : List ℕ) (pos : ∀ x ∈ xs,0 < x) :
    ((gapRows A xs).flatMap digitRow).length+1 ≤ 7*(binary A ++ xs.flatMap binary).length+10 := by
  have d := digitExpansion xs pos
  rw [gapRows,List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,
    show (digitRow 2).length = 5 by decide,digitRow,digitSize,(octupleBits A ha).2.2,
    List.length_append,List.length_append,show (binary A).length = 2*A.bits.length+1 by simp [binary,unary];omega]
  simp only [List.length_cons,List.length_nil];omega

def sortedGapCode := Code.seq frameBatch (.seq (push [false] [] []) (.seq digitSort serializeDigits))
def sortedGapCost (N : ℕ) :=
  let B := 7*N+10
  7*N+2+(1+(B*digitStep B+1+(4*B+1+(1+(B*(300*B+151)+1)))))

theorem sortedGap_run (A : ℕ) (ha : 0 < A) (xs : List ℕ) (pos : ∀ x ∈ xs,0 < x) :
    let w := binary A ++ xs.flatMap binary
    ∃ k ≤ sortedGapCost w.length, Runs sortedGapCode ![w,[],[]]
      ![(descending (gapRows A xs)).flatMap binary,[],[]] k := by
  let ys := gapRows A xs
  let B := 7*(binary A ++ xs.flatMap binary).length+10
  have perm : (descending ys).Perm ys := List.mergeSort_perm _ _
  have pz (x : ℕ) (hx : x ∈ descending ys) : 0 < x := by
    have h := perm.mem_iff.mp hx
    simp only [ys,gapRows,List.mem_cons,List.mem_map] at h
    rcases h with rfl|rfl|⟨j,hj,rfl⟩
    · decide
    · omega
    · have := pos j hj;omega
  obtain ⟨_,l,p⟩ := frameBatch_run A ha xs pos
  obtain ⟨_,d,q⟩ := sortedBits_run ys
  obtain ⟨_,m,u⟩ := serializeDigits_run _ pz
  rw [flatPerm perm,perm.length_eq] at m
  have cap : (ys.flatMap digitRow).length+1 ≤ B := gapRowSize A ha xs pos
  have len : ys.length ≤ B := (digitCount ys).trans (by omega)
  have size : (ys.flatMap digitRow).length ≤ B := by omega
  refine ⟨_,Nat.add_le_add l (Nat.add_le_add le_rfl (Nat.add_le_add (d.trans ?_) (m.trans ?_))),
    Runs.seq p (Runs.seq (push_run [false] [] [] [] _ []) (Runs.seq q u))⟩
  · unfold digitStep
    unfold B at *
    gcongr
  · unfold B at *
    gcongr

theorem sortedGap_bound (N : ℕ) : sortedGapCost N ≤ (N+2)^28 := by
  unfold sortedGapCost digitStep
  dsimp only
  ring_nf
  omega

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def exposeBit := Code.atom fun h => ![if h 0 == some true then [] else [false,false],keep h 1,keep h 2]
def carryBits := Code.loop (fun h => h 0 == some true)
  (.seq (.atom fun h => ![[],keep h 1,true :: keep h 2]) exposeBit)
def restoreZeros := Code.loop (fun h => h 2 == some true)
  (.atom fun h => ![true :: false :: keep h 0,keep h 1,[]])
def bump := Code.seq exposeBit (.seq carryBits (.seq
  (.atom fun h => ![[true,true],keep h 1,keep h 2]) restoreZeros))

def expose : Word → Word
  | [] => [false,false]
  | x::xs => x :: digitWord xs

theorem expose_run (bs r a b : Word) :
    Runs exposeBit ![digitWord bs ++ r,a,b] ![expose bs ++ r,a,b] 1 := by
  apply atomEq;funext i;fin_cases i <;> cases bs <;> cases a <;> cases b <;> rfl

theorem restoreZeros_run (n : ℕ) (bs r a : Word) :
    Runs restoreZeros ![digitWord bs ++ r,a,List.replicate n true]
      ![digitWord (List.replicate n false ++ bs) ++ r,a,[]] (2*n+1) := by
  induction n generalizing bs with
  | zero => exact Runs.stop rfl
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ',List.append_assoc,
      show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    refine Runs.more rfl (atomEq ?_) (ih (false :: bs))
    rw [digitCons]
    funext i;fin_cases i <;> cases digitWord bs ++ r <;> cases a <;> rfl

theorem carryBits_run (x : ℕ) (r a b : Word) :
    ∃ n ys, n ≤ x.bits.length ∧ (x+1).bits = List.replicate n false ++ true :: ys ∧
      Runs carryBits ![expose x.bits ++ r,a,b]
        ![false :: (digitWord ys ++ r),a,List.replicate n true ++ b] (3*n+1) := by
  induction x using Nat.binaryRec' generalizing b with
  | zero => exact ⟨0,[],by simp,by decide,Runs.stop rfl⟩
  | bit d x h ih =>
    rw [Nat.bits_append_bit _ _ h]
    cases d with
    | false =>
      rw [show Nat.bit false x+1 = Nat.bit true x by simp [Nat.bit],Nat.bits_append_bit _ _ (by simp)]
      exact ⟨0,x.bits,by simp,rfl,Runs.stop rfl⟩
    | true =>
      obtain ⟨n,ys,l,e,p⟩ := ih (true::b)
      refine ⟨n+1,ys,by simpa,?_,?_⟩
      · rw [show Nat.bit true x+1 = Nat.bit false (x+1) by simp [Nat.bit];omega,
          Nat.bits_append_bit _ _ (by simp),e,List.replicate_succ];rfl
      rw [List.replicate_succ',List.append_assoc,show 3*(n+1)+1 = 1+(1+1)+(3*n+1) by omega]
      refine Runs.more rfl (Runs.seq (atomEq ?_) (expose_run x.bits r a (true::b))) p
      funext i;fin_cases i <;> cases a <;> cases b <;> rfl

theorem bump_run (x : ℕ) (r a : Word) :
    ∃ k ≤ 5*x.bits.length+4, Runs bump ![digitRow x ++ r,a,[]] ![digitRow (x+1) ++ r,a,[]] k := by
  obtain ⟨n,ys,l,e,p⟩ := carryBits_run x r a []
  rw [List.append_nil] at p
  unfold digitRow;rw [e]
  refine ⟨_,by omega,Runs.seq (expose_run x.bits r a [])
    (Runs.seq p (Runs.seq (atomEq ?_) (restoreZeros_run n (true::ys) r a)))⟩
  rw [digitCons]
  funext i;fin_cases i <;> cases a <;> cases List.replicate n true <;> rfl

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

theorem bitSuccLen (x : ℕ) : (x+1).bits.length ≤ x.bits.length+1 := by
  induction x using Nat.binaryRec' with
  | zero => decide
  | bit b x h ih =>
    rw [Nat.bits_append_bit _ _ h]
    cases b with
    | false =>
      rw [show Nat.bit false x+1 = Nat.bit true x by simp [Nat.bit],Nat.bits_append_bit _ _ (by simp)]
      simp
    | true =>
      rw [show Nat.bit true x+1 = Nat.bit false (x+1) by simp [Nat.bit];omega,
        Nat.bits_append_bit _ _ (by simp),List.length_cons,List.length_cons]
      omega

def skipBinary := Code.seq unpackBinary (.seq popOne (permCode flip12 wipeOne))
theorem skipBinary_run (x : ℕ) (r a : Word) :
    Runs skipBinary ![binary x ++ r,a,[]] ![r,a,[]] (6*x.bits.length+6) := by
  have q := perm_run _ flip12_inv (wipe_run r x.bits.reverse a)
  have e (i j z : Word) : ![i,j,z] ∘ flip12 = ![i,z,j] := by funext i;fin_cases i <;> rfl
  rw [e,e,List.length_reverse] at q
  rw [show 6*x.bits.length+6 = 4*x.bits.length+4+(1+(2*x.bits.length+1)) by omega]
  exact Runs.seq (unpackBinary_run x r a) (Runs.seq (popAny _ _ _ _) q)

def writeCount := Code.seq (frameBinary []) (.seq backDigit (.seq bump (.seq bump emitBinary)))
theorem writeCount_run (x : ℕ) (r a : Word) :
    ∃ k ≤ 700*(binary x ++ r).length+2000, Runs writeCount
      ![binary x ++ r,a,[]] ![r,binary (x+2) ++ a,[]] k := by
  obtain ⟨_,l,p⟩ := bump_run x r a
  obtain ⟨_,m,q⟩ := bump_run (x+1) r a
  obtain ⟨_,d,u⟩ := emitBinary_run (x+2) r a
  refine ⟨_,?_,Runs.seq (frameBinary_run x [] r a) (Runs.seq (backDigit_run x.bits r a)
    (Runs.seq p (Runs.seq q u)))⟩
  have := bitSuccLen x
  have := bitSuccLen (x+1)
  rw [show x+2=x+1+1 by omega] at d
  simp only [digitRow,List.length_append,digitSize,binary] at d ⊢
  omega

def writeWidth := Code.seq skipBinary (.seq (frameBinary [false,true,false]) (.seq backDigit emitBinary))
theorem writeWidth_run (x A : ℕ) (ha : 0 < A) (r a : Word) :
    let w := binary x ++ (binary A ++ r)
    ∃ k ≤ 700*w.length+3000, Runs writeWidth ![w,a,[]] ![r,binary (8*A+2) ++ a,[]] k := by
  have p := frameBinary_run A [false,true,false] r a
  rw [← (octupleBits A ha).2.1] at p
  obtain ⟨_,d,q⟩ := emitBinary_run (8*A+2) r a
  refine ⟨_,?_,Runs.seq (skipBinary_run x _ a) (Runs.seq p
    (Runs.seq (backDigit_run (8*A+2).bits r a) q))⟩
  simp only [digitRow,List.length_append,digitSize,binary,(octupleBits A ha).2.1,
    List.length_cons,List.length_nil] at d ⊢
  omega

def gapHeader := Code.seq (replayMain writeWidth) writeCount
theorem gapHeader_run (n A : ℕ) (ha : 0 < A) (r a : Word) :
    let w := binary n ++ (binary A ++ r)
    ∃ k ≤ 8000*w.length+30000, Runs gapHeader ![w,a,[]]
      ![binary A ++ r,binary (n+2) ++ (binary (8*A+2) ++ a),[]] k := by
  obtain ⟨_,l,p⟩ := writeWidth_run n A ha r a
  obtain ⟨_,m,q⟩ := replayMain_run p rfl
  obtain ⟨_,d,u⟩ := writeCount_run n (binary A ++ r) (binary (8*A+2) ++ a)
  refine ⟨_,?_,Runs.seq q u⟩
  simp only [List.length_append] at l m d ⊢;omega

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
def zeroField : Code :=
  .seq (.loop (fun h => h 0 == some true)
    (.atom (fun h => ![[],false :: keep h 1,keep h 2])))
    (.atom (fun h => ![[],keep h 1,keep h 2]))

theorem zeroField_run (n : ℕ) (rest acc aux : Word) :
    Runs zeroField ![unary n ++ rest,acc,aux]
      ![rest,List.replicate n false ++ acc,aux] (2*n+2) := by
  have scan (k : ℕ) (a : Word) :
      Runs (.loop (fun h => h 0 == some true)
        (.atom (fun h => ![[],false :: keep h 1,keep h 2])))
        ![unary k ++ rest,a,aux] ![false :: rest,List.replicate k false ++ a,aux] (2*k+1) := by
    induction k generalizing a with
    | zero => exact Runs.stop rfl
    | succ k ih =>
      rw [show 2*(k+1)+1 = 1+1+(2*k+1) by omega]
      apply Runs.more (by simp [heads,unary,List.replicate_succ]) (Runs.atom _ _)
      have stepEq : applyTop (fun h => ![[],false :: keep h 1,keep h 2])
          ![unary (k+1) ++ rest,a,aux] = ![unary k ++ rest,false :: a,aux] := by
        funext i
        fin_cases i
        · simp [applyTop,unary,List.replicate_succ]
        · cases a <;> rfl
        · cases aux <;> rfl
      rw [stepEq,List.replicate_succ',List.append_assoc]
      exact ih (false :: a)
  refine Runs.seq (k:=1) (scan n acc) ?_
  generalize List.replicate n false ++ acc = w
  have e : applyTop (fun h => ![[],keep h 1,keep h 2]) ![false :: rest,w,aux] =
      ![rest,w,aux] := by
    funext i
    fin_cases i
    · rfl
    · cases w <;> rfl
    · cases aux <;> rfl
  exact e ▸ Runs.atom _ _

theorem shiftDigits (c l : ℕ) (hc : 0 < c) :
    (c*2^l).bits = List.replicate l false ++ c.bits := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show c*2^(l+1) = Nat.bit false (c*2^l) by simp [Nat.bit,pow_succ];ring,
      Nat.bits_append_bit _ _ (by have : 0 < c*2^l := by positivity
                                  simp [this.ne']),ih,List.replicate_succ]
    rfl

def scaledField (c : ℕ) := replayMain (.seq (push [] c.bits []) (.seq (replayMain zeroField)
  (.seq (push [] (unary c.bits.length) []) readField)))

theorem scaledField_run (c A : ℕ) (hc : 0 < c) (r a : Word) :
    let w := binary A ++ r
    ∃ k ≤ 1500*w.length+1200, Runs (scaledField c) ![w,a,[]]
      ![w,binary (c*2^A.bits.length) ++ a,[]] k := by
  obtain ⟨_,d,p⟩ := replayMain_run (zeroField_run A.bits.length (A.bits ++ r) (c.bits ++ a) []) rfl
  have q := Runs.seq (push_run [] c.bits [] _ a []) (Runs.seq p
    (Runs.seq (push_run [] (unary c.bits.length) [] _ _ []) (readField_run A.bits.length (A.bits ++ r) _ [])))
  obtain ⟨t,m,u⟩ := replayMain_run q rfl
  change Runs _ ![unary A.bits.length ++ (A.bits ++ r),a,[]] ![unary A.bits.length ++ (A.bits ++ r),_,[]] t at u
  change t ≤ 9*(8*(unary A.bits.length ++ (A.bits ++ r)).length+5)+3+9*(_+(2*(A.bits ++ r).length+1))+2 at m
  refine ⟨t,?_,?_⟩
  · simp only [binary,unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at d m ⊢
    omega
  · simp only [binary,shiftDigits c _ hc,List.length_append,List.length_replicate,unary,
      List.replicate_add,List.append_assoc] at u ⊢
    exact u
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode

def factorK (k : ℕ) : ℕ := 2^(5+k)
def fiveUnits := [1,1,1,1,1].flatMap binary
def fieldCode (k : ℕ) :=
  let c := factorK k
  replayMain (.seq skipBinary (.seq (push [] (binary 1) []) (.seq (scaledField (8*c+32))
    (.seq (push [] fiveUnits []) (.seq (scaledField (2*c))
      (.seq (push [] (binary 1) []) (scaledField c)))))))

theorem fieldCode_run (k n A : ℕ) (r : Word) :
    let w := binary n ++ (binary A ++ r)
    ∃ t ≤ 50000*w.length+40000, Runs (fieldCode k) ![w,[],[]]
      ![w,(gapFields A k).flatMap binary,[]] t := by
  let c := factorK k
  have hc : 0 < c := by unfold c factorK;positivity
  obtain ⟨_,d,p⟩ := scaledField_run (8*c+32) A (by omega) r (binary 1 ++ [])
  obtain ⟨_,e,q⟩ := scaledField_run (2*c) A (by omega) r
    (fiveUnits ++ (binary ((8*c+32)*2^A.bits.length) ++ (binary 1 ++ [])))
  obtain ⟨_,f,u⟩ := scaledField_run c A hc r
    (binary 1 ++ (binary (2*c*2^A.bits.length) ++ (fiveUnits ++
      (binary ((8*c+32)*2^A.bits.length) ++ (binary 1 ++ [])))))
  have v := Runs.seq (skipBinary_run n (binary A ++ r) [])
    (Runs.seq (push_run [] (binary 1) [] _ [] []) (Runs.seq p
      (Runs.seq (push_run [] fiveUnits [] _ _ []) (Runs.seq q
        (Runs.seq (push_run [] (binary 1) [] _ _ []) u)))))
  obtain ⟨t,m,h⟩ := replayMain_run v rfl
  refine ⟨t,?_,?_⟩
  · simp only [binary,List.length_append] at m d e f ⊢
    omega
  · have sc : gapScale A k = c*2^A.bits.length := by
      unfold gapScale slackBits c factorK
      rw [show A.bits.length+5+k=5+k+A.bits.length by omega,pow_add]
    have dl : 8*gapScale A k+2^slackBits A = (8*c+32)*2^A.bits.length := by
      rw [sc,slackBits,pow_add];ring
    rw [gapFields,dl,sc,← mul_assoc]
    simp only [List.flatMap_cons,List.flatMap_nil,fiveUnits,List.append_assoc] at h ⊢
    exact h

end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
theorem binSize (x : ℕ) : (binary x).length = 2*x.bits.length+1 := by
  simp [binary,unary];omega

theorem rowBound (A : ℕ) (ha : 0 < A) (xs : List ℕ) (pos : ∀ x ∈ xs,0 < x) :
    ((descending (gapRows A xs)).flatMap binary).length ≤
      7*(binary A ++ xs.flatMap binary).length+10 := by
  have e (ys : List ℕ) : (ys.flatMap binary).length = (ys.flatMap digitRow).length := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.flatMap_cons,List.length_append,ih,binSize,digitRow,digitSize]
  rw [descending,flatPerm (List.mergeSort_perm _ _) binary,e]
  exact le_trans (Nat.le_succ _) (gapRowSize A ha xs pos)

def emitRows := replayMain (.seq skipBinary (.seq (shieldClosed sortedGapCode)
  (.seq (reflectCode restore) (shuttle true))))

theorem emitRows_run (n A : ℕ) (ha : 0 < A) (xs : List ℕ) (pos : ∀ x ∈ xs,0 < x) (a : Word) :
    let w := binary n ++ (binary A ++ xs.flatMap binary)
    ∃ t ≤ 81*(w.length+2)^28+500*w.length+600, Runs emitRows ![w,a,[]]
      ![w,(descending (gapRows A xs)).flatMap binary ++ a,[]] t := by
  let ys := (descending (gapRows A xs)).flatMap binary
  obtain ⟨_,d,p⟩ := sortedGap_run A ha xs pos
  obtain ⟨_,e,q⟩ := shieldClosed_run p a
  have u := reflect_run (restore_run ys [] a)
  have v := shuttle_run true [] ys.reverse a
  simp only [rev3,List.append_nil,List.reverse_reverse,List.length_reverse,ite_true] at u v
  have h := Runs.seq (skipBinary_run n _ a) (Runs.seq q (Runs.seq u v))
  obtain ⟨_,m,s⟩ := replayMain_run h rfl
  refine ⟨_,?_,s⟩
  have b : ys.length ≤ _ := rowBound A ha xs pos
  have z := d.trans (sortedGap_bound _)
  rw [List.length_append]
  have l := Nat.pow_le_pow_left (show (binary A ++ xs.flatMap binary).length+2 ≤
    (binary n).length+(binary A ++ xs.flatMap binary).length+2 by omega) 28
  rw [List.length_append] at m
  have := binSize n
  simp only [List.length_nil] at m
  omega
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
def overheadK (k : ℕ) := (factorK k).bits.length + (2*factorK k).bits.length +
  (8*factorK k+32).bits.length

theorem fieldLength (A k : ℕ) :
    ((gapFields A k).flatMap binary).length ≤ 6*A.bits.length+2*overheadK k+30 := by
  let c := factorK k
  have hc : 0 < c := by unfold c factorK;positivity
  have sc : gapScale A k = c*2^A.bits.length := by
    unfold gapScale slackBits c factorK
    rw [show A.bits.length+5+k=5+k+A.bits.length by omega,pow_add]
  have dl : 8*gapScale A k+2^slackBits A = (8*c+32)*2^A.bits.length := by
    rw [sc,slackBits,pow_add];ring
  rw [gapFields,dl,sc,← mul_assoc]
  simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,binSize,
    shiftDigits c _ hc,shiftDigits (2*c) _ (by omega),shiftDigits (8*c+32) _ (by omega),
    List.length_replicate,List.length_nil,show Nat.bits 1 = [true] by decide,List.length_cons]
  unfold overheadK
  unfold c
  omega

def finalCode (k : ℕ) := Code.seq (fieldCode k) (.seq emitRows (.seq gapHeader flushFields))

theorem final_run (k A : ℕ) (ha : 0 < A) (xs : List ℕ) (pos : ∀ x ∈ xs,0 < x) :
    let w := binary xs.length ++ (binary A ++ xs.flatMap binary)
    ∃ t ≤ 81*(w.length+2)^28+60000*w.length+80000+8*overheadK k,
      Runs (finalCode k) ![w,[],[]] ![gapWord A k xs,[],[]] t := by
  obtain ⟨_,l,p⟩ := fieldCode_run k xs.length A (xs.flatMap binary)
  obtain ⟨_,m,q⟩ := emitRows_run xs.length A ha xs pos ((gapFields A k).flatMap binary)
  obtain ⟨_,d,u⟩ := gapHeader_run xs.length A ha (xs.flatMap binary)
    ((descending (gapRows A xs)).flatMap binary ++ (gapFields A k).flatMap binary)
  obtain ⟨_,e,v⟩ := flushFields_run (binary A ++ xs.flatMap binary) (gapWord A k xs)
  refine ⟨_,?_,Runs.seq p (Runs.seq q (Runs.seq u v))⟩
  have b := rowBound A ha xs pos
  have f := fieldLength A k
  have g : (xs.length+2).bits.length ≤ xs.length.bits.length+2 := by
    rw [show xs.length+2=xs.length+1+1 by omega]
    have := bitSuccLen xs.length
    have := bitSuccLen (xs.length+1)
    omega
  simp only [gapWord,List.length_append,binSize,(octupleBits A ha).2.1,List.length_cons,List.length_nil] at l m d e b ⊢
  omega
end Boundless.Curated.CS_A_ARCH_0053.StackCode
namespace Boundless.Curated.CS_A_ARCH_0053.StackCode
theorem rawBinary_correct {input : Word} {code : Code} {out : Word} {k d : ℕ}
    (r : Runs code ![input,[],[]] ![out,[],[]] k)
    (h : k ≤ ((input).length+2)^d) :
    computes (compile code) d (input) out := by
  have eq : (fun i : Fin 3 => if i = 0 then input else []) =
      ![input,[],[]] := by funext i;fin_cases i <;> rfl
  rw [← eq] at r
  exact correct _ _ _ _ _ r h

theorem final_clock (N C : ℕ) :
    81*(N+2)^28+60000*N+80000+8*C ≤ (N+2)^(28+(150000+8*C)) := by
  rw [pow_add]
  have h := growClock N 1 28 (by decide)
  rw [pow_one] at h
  have b := (Nat.lt_two_pow_self : 150000+8*C < 2^(150000+8*C)).le.trans
    (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) _)
  apply le_trans _ (Nat.mul_le_mul_left _ b)
  have y := Nat.mul_le_mul_right C (show 1 ≤ (N+2)^28 by omega)
  rw [one_mul] at y
  rw [mul_add,mul_comm _ 150000,← mul_assoc, mul_comm _ 8,mul_assoc]
  omega

theorem gapMachine : Gap := by
  apply gapOfCompiler
  intro k
  refine ⟨compile (finalCode k),28+(150000+8*overheadK k),?_⟩
  intro n A a hn ha tot
  have p : 0 < A := by
    have l := Finset.single_le_sum (f := a) (fun i _ => Nat.zero_le (a i))
      (Finset.mem_univ (⟨0,hn⟩ : Fin n))
    have := ha ⟨0,hn⟩
    omega
  obtain ⟨_,d,q⟩ := final_run k A p (List.ofFn a) (by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact ha i)
  rw [List.length_ofFn] at d q
  rw [List.append_assoc]
  exact rawBinary_correct q (d.trans (final_clock _ _))
end Boundless.Curated.CS_A_ARCH_0053.StackCode

open Boundless.Curated.CS_A_ARCH_0053 in
theorem BR.solution : Boundless.Curated.CS_A_ARCH_0053.OpenProblem := by
  exact ⟨Or.inl StackCode.strongMachine, StackCode.gapMachine, onlineAnswer⟩
