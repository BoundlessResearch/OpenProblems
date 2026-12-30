import Boundless.Problems.Curated.CS_J_FAIR_0032
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-J-FAIR-0032, Boundless Research OP-D1.


namespace Boundless.Curated.CS_J_FAIR_0032

def pairModel (i : Fin 2) (_ : Text) : Text → Rat
  | [b] => if b = (i.val == 1) then 3/4 else 1/4
  | _ => 1/2

def pairMenu : Library 2 2 where
  model := pairModel
  prob := by
    intro i x h
    cases h with
    | nil => simp only [pairModel]; decide +kernel
    | cons b h =>
      cases h with
      | nil => simp only [pairModel]; split <;> decide +kernel
      | cons => simp only [pairModel]; decide +kernel
  grade := fun _ => rubric
  depth := 3

theorem genuine : restricted pairMenu := by
  refine ⟨rfl,fun _ _ => rfl,?_,?_⟩
  · intro i x h
    cases h with
    | nil => simp only [pairMenu,pairModel]; decide +kernel
    | cons b h =>
      cases h with
      | nil => simp only [pairMenu,pairModel]; split <;> decide +kernel
      | cons => simp only [pairMenu,pairModel]; decide +kernel
  · intro i x
    simp only [pairMenu,pairModel]
    cases (i.val == 1) <;> decide +kernel

theorem pairCuts :
    response pairMenu 0 [] 0 = 3/8 ∧ response pairMenu 0 [] 1 = 7/8 ∧
    response pairMenu 1 [] 0 = 1/8 ∧ response pairMenu 1 [] 1 = 5/8 := by
  decide +kernel
end Boundless.Curated.CS_J_FAIR_0032

namespace Boundless.Curated.CS_J_FAIR_0032
variable {m g k q : Nat}
def sumOn {α : Type} (xs : List α) (f : α → Rat) := (xs.map f).sum

section
variable {α β : Type}
theorem addOn (xs : List α) (f g : α → Rat) :
    sumOn xs (fun a => f a + g a) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => simp [sumOn]; grind
  | cons a xs ih =>
    unfold sumOn at *
    simp only [List.map_cons,List.sum_cons,ih]
    grind
theorem scaleOn (xs : List α) (c : Rat) (f : α → Rat) :
    sumOn xs (fun a => c*f a) = c*sumOn xs f := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih =>
    unfold sumOn at *
    simp only [List.map_cons,List.sum_cons,ih]
    grind
theorem constOn (xs : List α) (c : Rat) :
    sumOn xs (fun _ => c) = xs.length*c := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih =>
    unfold sumOn at *
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Rat.natCast_add]
    grind
theorem leOn (xs : List α) (f g : α → Rat) (h : ∀ i, f i ≤ g i) :
    sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    unfold sumOn at *
    simp only [List.map_cons,List.sum_cons]
    have := h a
    grind
theorem swapOn (xs : List α) (ys : List β) (f : α → β → Rat) :
    sumOn xs (fun i => sumOn ys (f i)) = sumOn ys (fun j => sumOn xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    have z (g : α → Rat) : sumOn [] g = 0 := rfl
    simp only [z,constOn,Rat.mul_zero]
  | cons a xs ih =>
    have h (g : α → Rat) : sumOn (a::xs) g = g a + sumOn xs g := by simp [sumOn]
    simp only [h,addOn,ih]
theorem absOn (xs : List α) (f : α → Rat) :
    max (sumOn xs f) (-sumOn xs f) ≤ sumOn xs (fun a => max (f a) (-f a)) := by
  have h := leOn xs f (fun a => max (f a) (-f a)) (by intro; grind)
  have b := leOn xs (fun a => (-1)*f a) (fun a => max (f a) (-f a)) (by intro; grind)
  rw [scaleOn] at b
  grind
theorem countOn (xs : List α) (p : α → Bool) (c : Rat) :
    sumOn xs (fun a => if p a then c else 0) = (xs.filter p).length*c := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih =>
    unfold sumOn at *
    cases e : p a <;> simp [e,ih,Rat.natCast_add] <;> grind
end

theorem foldBound (xs : List Rat) (c : Rat) :
    c ≤ xs.foldl max c ∧ ∀ y ∈ xs, y ≤ xs.foldl max c := by
  induction xs generalizing c with
  | nil => simp
  | cons a xs ih =>
    have h := ih (max c a)
    rw [List.foldl_cons]
    constructor
    · grind
    intro y hy
    rcases List.mem_cons.mp hy with e | e
    · grind
    exact h.2 y e

theorem constantBound (p : Library m k) (w : Fin m → Rat) (b : Record k) (j : Fin (k+1)) :
    distance p w b (List.replicate b.missing j) ≤ loss p w b := by
  apply (foldBound _ 0).2
  exact List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩

variable (p : Library m k) (w : Fin m → Rat) (b : Record k)

def deviation (u : List (Fin (k+1))) (r : Fin k) : Rat :=
  let ys := b.observed ++ u
  output p w b.prompt r -
    ((ys.filter fun y => decide (y.val ≤ r.val)).length : Rat) / ys.length

theorem barycenter (u : List (Fin (k+1))) (h : u.length = b.missing) (r : Fin k) :
    sumOn u (fun j => deviation p w b (List.replicate b.missing j) r) =
    b.missing * deviation p w b u r := by
  let test := fun y : Fin (k+1) => decide (y.val ≤ r.val)
  let a := ((b.observed.filter test).length : Rat)
  let inv := ((b.observed.length + b.missing : Nat) : Rat)⁻¹
  let base := output p w b.prompt r - a*inv
  have atom (j : Fin (k+1)) :
      deviation p w b (List.replicate b.missing j) r =
        base + (if test j then -(b.missing:Rat)*inv else 0) := by
    unfold deviation base a inv test
    simp only [List.filter_append,List.filter_replicate,List.length_append,List.length_replicate,
      Rat.div_def]
    split <;> simp only [List.length_replicate,List.length_nil,Rat.natCast_add] <;> grind
  simp only [atom,addOn,constOn,countOn,h]
  unfold deviation base a inv test
  simp only [List.filter_append,List.length_append,h,Rat.div_def,Rat.natCast_add]
  grind

def magnitude (u : List (Fin (k+1))) (r : Fin k) :=
  max (deviation p w b u r) (-deviation p w b u r)

theorem magLe (u : List (Fin (k+1))) (h : u.length = b.missing) (r : Fin k) :
    b.missing*magnitude p w b u r ≤
    sumOn u (fun j => magnitude p w b (List.replicate b.missing j) r) := by
  have a := absOn u (fun j => deviation p w b (List.replicate b.missing j) r)
  rw [barycenter p w b u h r] at a
  unfold magnitude
  have z : (0:Rat) ≤ b.missing := by grind
  grind

theorem distanceSum (u : List (Fin (k+1))) :
    distance p w b u = (k:Rat)⁻¹ * sumOn (List.finRange k) (magnitude p w b u) := by
  unfold distance
  dsimp only
  rw [Rat.div_def,Rat.mul_comm]
  rfl

theorem mixtureBound (hk : 0 < k) (u : List (Fin (k+1))) (h : u.length = b.missing) :
    b.missing*distance p w b u ≤
      sumOn u (fun j => distance p w b (List.replicate b.missing j)) := by
  have v := leOn (List.finRange k) _ _ (magLe p w b u h)
  rw [scaleOn,← swapOn u (List.finRange k)
    (fun j => magnitude p w b (List.replicate b.missing j))] at v
  have pos := Rat.inv_pos.mpr (Rat.natCast_pos.mpr hk)
  have a := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ (k:Rat)⁻¹ by grind)
  simp only [distanceSum,scaleOn]
  grind

theorem completionBound (hk : 0 < k) (u : List (Fin (k+1))) (h : u.length = b.missing) :
    distance p w b u ≤ loss p w b := by
  by_cases z : b.missing = 0
  · have u0 : u = [] := List.eq_nil_of_length_eq_zero (h.trans z)
    have a := constantBound p w b 0
    simpa [z,u0] using a
  have a := leOn u _ (fun _ => loss p w b) (constantBound p w b)
  rw [constOn,h] at a
  have c := Rat.le_trans (mixtureBound p w b hk u h) a
  by_cases e : distance p w b u ≤ loss p w b
  · exact e
  have := Rat.mul_pos (Rat.natCast_pos.mpr (show 0 < b.missing by omega))
    (show 0 < distance p w b u-loss p w b by grind)
  grind

theorem robustCompletion :
    ∀ m k : Nat, 0 < m → 0 < k → ∀ (p : Library m k) (w : Router m)
    (b : Record k) (u : List (Fin (k+1))), u.length = b.missing →
    distance p w.val b u ≤ loss p w.val b := by
  intro m k _ hk p w b u h
  exact completionBound p w.val b hk u h

theorem peakAttained (xs : List Rat) (c : Rat) :
    xs.foldl max c = c ∨ xs.foldl max c ∈ xs := by
  induction xs generalizing c with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    rw [List.foldl_cons,List.mem_cons]
    have := ih (max c a)
    grind

theorem nonnegDist (hk : 0 < k) (u : List (Fin (k+1))) : 0 ≤ distance p w b u := by
  have a := leOn (List.finRange k) (fun _ => 0) (magnitude p w b u)
    (by intro r; unfold magnitude; grind)
  rw [constOn,Rat.mul_zero] at a
  rw [distanceSum]
  have h := Rat.inv_pos.mpr (Rat.natCast_pos.mpr hk)
  exact Rat.mul_nonneg (by grind) a

theorem worstGrade (hk : 0 < k) :
    ∃ j : Fin (k+1), distance p w b (List.replicate b.missing j) = loss p w b ∧
      ∀ u : List (Fin (k+1)), u.length = b.missing →
        distance p w b u ≤ distance p w b (List.replicate b.missing j) := by
  have attain : ∃ j : Fin (k+1), distance p w b (List.replicate b.missing j) = loss p w b := by
    let f := fun j => distance p w b (List.replicate b.missing j)
    rcases peakAttained ((List.finRange (k+1)).map f) 0 with h | h
    · change loss p w b = 0 at h
      have a := constantBound p w b 0
      have z := nonnegDist p w b hk (List.replicate b.missing 0)
      exact ⟨0,by grind⟩
    · obtain ⟨j,_,e⟩ := List.mem_map.mp h
      exact ⟨j,e⟩
  obtain ⟨j,e⟩ := attain
  refine ⟨j,e,?_⟩
  rw [e]
  exact completionBound p w b hk

def unit (x : Rat) := 0 ≤ x ∧ x ≤ 1

theorem responseUnit (i : Fin m) (x : Text) (r : Fin k) : unit (response p i x r) := by
  have h (n : Nat) (y : Text) : unit (expectation (p.model i) x
      (fun h => if (p.grade x h).val ≤ r.val then 1 else 0) n y) := by
    induction n generalizing y with
    | zero => rw [expectation]; unfold unit; split <;> grind
    | succ n ih =>
      rw [expectation]
      have a := ih (y ++ [false])
      have b := ih (y ++ [true])
      have u := p.prob i x y
      have v : 0 ≤ 1-p.model i x y := by grind
      have l := Rat.mul_nonneg v a.1
      have t := Rat.mul_nonneg u.1 b.1
      have s := Rat.mul_le_mul_of_nonneg_left a.2 v
      have z := Rat.mul_le_mul_of_nonneg_left b.2 u.1
      unfold unit
      grind
  exact h _ _

theorem outputUnit (hw : law w) (x : Text) (r : Fin k) : unit (output p w x r) := by
  have a := leOn (List.finRange m) (fun _ => 0) (fun i => w i * response p i x r)
    (fun i => Rat.mul_nonneg (hw.1 i) (responseUnit p i x r).1)
  have b := leOn (List.finRange m) (fun i => w i * response p i x r) w
    (by
      intro i
      have := Rat.mul_le_mul_of_nonneg_left (responseUnit p i x r).2 (hw.1 i)
      grind)
  rw [constOn,Rat.mul_zero] at a
  change _ ≤ total w at b
  rw [hw.2] at b
  exact ⟨a,b⟩

theorem empiricalUnit (ys : List (Fin (k+1))) (hy : 0 < ys.length) (r : Fin k) :
    unit (((ys.filter fun y => decide (y.val ≤ r.val)).length : Rat) / ys.length) := by
  have a := List.length_filter_le (fun y : Fin (k+1) => decide (y.val ≤ r.val)) ys
  have h := Rat.natCast_pos.mpr hy
  have u := Rat.inv_pos.mpr h
  rw [Rat.div_def]
  unfold unit
  refine ⟨Rat.mul_nonneg (by grind) (by grind),?_⟩
  have v := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr a)
    (show 0 ≤ (ys.length:Rat)⁻¹ by grind)
  rw [Rat.mul_inv_cancel _ (by grind)] at v
  exact v

theorem lossUnit (hw : law w) (hk : 0 < k) : unit (loss p w b) := by
  obtain ⟨j,e,_⟩ := worstGrade p w b hk
  rw [← e]
  refine ⟨nonnegDist p w b hk _,?_⟩
  let u := List.replicate b.missing j
  have a : 0 < (b.observed ++ u).length := by simpa [u] using b.population
  have l (r : Fin k) : magnitude p w b u r ≤ 1 := by
    have v := empiricalUnit (b.observed ++ u) a r
    have s := outputUnit p w hw b.prompt r
    unfold unit at v s
    unfold magnitude deviation
    grind
  have v := leOn (List.finRange k) _ _ l
  rw [constOn,List.length_finRange,Rat.mul_one] at v
  have h := Rat.natCast_pos.mpr hk
  have s := Rat.inv_pos.mpr h
  have t := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ (k:Rat)⁻¹ by grind)
  rw [Rat.inv_mul_cancel _ (by grind)] at t
  rw [distanceSum]
  exact t

theorem tvOne (a b : Fin q → Rat) (ha : law a) (hb : law b)
    (f : Fin q → Rat) (hf : ∀ i, unit (f i)) (δ : Rat)
    (h : total (fun i => max (a i-b i) (-(a i-b i))) ≤ 2*δ) :
    total (fun i => a i*f i) ≤ total (fun i => b i*f i) + δ := by
  have pt (i) : 2*(a i*f i) + ((-2)*(b i*f i) + ((-1)*a i + b i)) ≤
      max (a i-b i) (-(a i-b i)) := by
    by_cases v : a i ≤ b i
    · have := Rat.mul_nonneg (show 0 ≤ b i-a i by grind) (hf i).1
      grind
    · have := Rat.mul_le_mul_of_nonneg_left (hf i).2 (show 0 ≤ a i-b i by grind)
      grind
  have e := leOn (List.finRange q) _ _ pt
  simp only [addOn,scaleOn] at e
  have x : sumOn (List.finRange q) a = 1 := ha.2
  have y : sumOn (List.finRange q) b = 1 := hb.2
  rw [x,y] at e
  have r := Rat.le_trans e h
  change sumOn (List.finRange q) _ ≤ sumOn (List.finRange q) _ + δ
  grind

theorem peakLe (xs : List Rat) (v : Rat) (hv : 0 ≤ v) (h : ∀ x ∈ xs, x ≤ v) :
    peak xs ≤ v := by
  rcases peakAttained xs 0 with e | e
  · unfold peak; rw [e]; exact hv
  · exact h _ e

def trainingRisk (z : World g k q) (w : Fin m → Rat) :=
  peak ((List.finRange g).map fun a =>
    total fun i => z.source a i * loss p w (z.record a i))

theorem peakTransfer (x y : Fin g → Rat) (δ : Rat) (hd : 0 ≤ δ)
    (h : ∀ a, x a ≤ y a + δ) :
    peak ((List.finRange g).map x) ≤ peak ((List.finRange g).map y) + δ := by
  have a := foldBound ((List.finRange g).map y) 0
  apply peakLe
  · unfold peak; grind
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  have v := a.2 (y i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
  have := h i
  unfold peak
  grind

theorem riskShift (hw : law w) (hk : 0 < k) (z : World g k q) (δ : Rat)
    (hd : 0 ≤ δ) (h : shift z δ) :
    risk p z w ≤ trainingRisk p z w + δ ∧ trainingRisk p z w ≤ risk p z w + δ := by
  have bound (a i) := lossUnit p w (z.record a i) hw hk
  constructor
  · apply peakTransfer _ _ _ hd
    intro a
    apply tvOne _ _ (z.dstLaw a) (z.srcLaw a) _ (bound a)
    have e : (fun i => max (z.future a i-z.source a i) (-(z.future a i-z.source a i))) =
        (fun i => max (z.source a i-z.future a i) (-(z.source a i-z.future a i))) := by
      funext i; grind
    rw [e]
    exact h a
  · apply peakTransfer _ _ _ hd
    intro a
    exact tvOne _ _ (z.srcLaw a) (z.dstLaw a) _ (bound a) δ (h a)
end Boundless.Curated.CS_J_FAIR_0032

namespace Boundless.Curated.CS_J_FAIR_0032
variable {m g k q : Nat}

theorem drawTransfer (z : World g k q) (f g' : Data g k → Rat) (d : Rat)
    (h : ∀ s, f s ≤ g' s + d) (groups : List (Fin g)) (data : Data g k) :
    draw z f groups data ≤ draw z g' groups data + d := by
  induction groups generalizing data with
  | nil => exact h data
  | cons a xs ih =>
    have v := leOn (List.finRange q)
      (fun i => z.source a i * draw z f xs ((a,z.record a i)::data))
      (fun i => z.source a i * draw z g' xs ((a,z.record a i)::data) + d*z.source a i)
      (by
        intro i
        have := Rat.mul_le_mul_of_nonneg_left (ih ((a,z.record a i)::data)) ((z.srcLaw a).1 i)
        grind)
    rw [addOn,scaleOn (List.finRange q) d] at v
    have b : sumOn (List.finRange q) (z.source a) = 1 := (z.srcLaw a).2
    rw [b,Rat.mul_one] at v
    exact v

def sourceTest (n : Nat) (p : Library m k) (z : World g k q) (A : Learner m g k) :=
  draw z (fun s => trainingRisk p z (A s).val)
    ((List.finRange g).flatMap fun a => List.replicate n a) []

theorem excessTransfer (n : Nat) (p : Library m k) (hk : 0 < k)
    (z : World g k q) (A : Learner m g k) (w : Router m) (δ : Rat)
    (hd : 0 ≤ δ) (h : shift z δ) :
    testRisk n p z A - risk p z w.val ≤
      sourceTest n p z A - trainingRisk p z w.val + 2*δ := by
  have a : testRisk n p z A ≤ sourceTest n p z A + δ :=
    drawTransfer z _ _ _ (fun s => (riskShift p _ (A s).property hk z δ hd h).1) _ _
  have b := (riskShift p _ w.property hk z δ hd h).2
  grind
end Boundless.Curated.CS_J_FAIR_0032

namespace Boundless.Curated.CS_J_FAIR_0032
variable {m g : Nat}

def kind (i : Fin m) : Fin 2 := if i.val = 0 then 0 else 1

def menu (m : Nat) : Library m 2 where
  model := fun i => pairMenu.model (kind i)
  prob := fun i => pairMenu.prob (kind i)
  grade := pairMenu.grade
  depth := pairMenu.depth

theorem menuValid (m : Nat) : restricted (menu m) :=
  ⟨rfl,fun _ _ => rfl,fun i => genuine.2.2.1 (kind i),fun i => genuine.2.2.2 (kind i)⟩

def single (y : Fin 3) : Record 2 := ⟨[],[y],0,by simp⟩

theorem two (f : Fin 2 → Rat) : total f = f 0 + f 1 := by
  have e : List.finRange 2 = [0,1] := by decide +kernel
  simp [total,e,Rat.add_zero]

theorem cutGap (w : Router m) :
    output (menu m) w.val [] 1 = 1/2 + output (menu m) w.val [] 0 := by
  have e (i : Fin m) : w.val i * response (menu m) i [] 1 =
      (1/2)*w.val i + w.val i*response (menu m) i [] 0 := by
    change w.val i * response pairMenu (kind i) [] 1 = (1/2)*w.val i +
      w.val i*response pairMenu (kind i) [] 0
    have := pairCuts
    unfold kind
    split <;> grind
  change sumOn (List.finRange m) _ = 1/2 + output (menu m) w.val [] 0
  have h : sumOn (List.finRange m) w.val = 1 := w.property.2
  simp only [e,addOn,scaleOn,h,Rat.mul_one]
  rfl

theorem completeSingle (w : Router m) (y : Fin 3) :
    loss (menu m) w.val (single y) = distance (menu m) w.val (single y) [] := by
  obtain ⟨j,e,_⟩ := worstGrade (menu m) w.val (single y) (by decide)
  exact e.symm

theorem threeLoss (w : Router m) :
    loss (menu m) w.val (single 1) = 1/4 ∧
    loss (menu m) w.val (single 0) = 3/4-output (menu m) w.val [] 0 ∧
    loss (menu m) w.val (single 2) = 1/4+output (menu m) w.val [] 0 := by
  have a := outputUnit (menu m) w.val w.property [] 0
  have b := outputUnit (menu m) w.val w.property [] 1
  have c := cutGap w
  unfold unit at a b
  simp only [completeSingle,distance,two]
  simp [single]
  grind

def fixed (j : Fin m) : Router m := by
  refine ⟨fun i => if j = i then 1 else 0,?_,?_⟩
  · intro i; dsimp only; split <;> grind
  · have aux (xs : List (Fin m)) (nd : xs.Nodup) :
        sumOn xs (fun i => if j = i then 1 else 0) = if j ∈ xs then 1 else 0 := by
      induction xs with
      | nil => simp [sumOn]
      | cons a xs ih =>
        have u := ih (List.nodup_cons.mp nd).2
        have v := (List.nodup_cons.mp nd).1
        unfold sumOn at *
        simp only [List.map_cons,List.sum_cons,u,List.mem_cons]
        grind
    exact (aux (List.finRange m) (List.nodup_finRange m)).trans (by simp)

theorem fixedCut (j : Fin m) :
    output (menu m) (fixed j).val [] 0 = response pairMenu (kind j) [] 0 := by
  let c := response pairMenu (kind j) [] 0
  have e (i : Fin m) : (fixed j).val i * response (menu m) i [] 0 = c * (fixed j).val i := by
    change (if j = i then (1:Rat) else 0)*response pairMenu (kind i) [] 0 =
      c * (if j = i then (1:Rat) else 0)
    unfold c
    split <;> grind
  have h : sumOn (List.finRange m) (fixed j).val = 1 := (fixed j).property.2
  change sumOn (List.finRange m) _ = c
  simp only [e,scaleOn,h,Rat.mul_one]

def binaryLaw (δ : Rat) (i : Fin 2) := if i.val = 0 then 1-δ else δ

theorem binaryValid (δ : Rat) (hd : unit δ) : law (binaryLaw δ) := by
  unfold unit at hd
  constructor
  · intro i; unfold binaryLaw; split <;> grind
  · rw [two]; simp [binaryLaw]; grind

def shifted (g : Nat) (δ : Rat) (hd : unit δ) (y : Fin 3) : World g 2 2 where
  record := fun _ i => single (if i.val = 0 then 1 else y)
  source := fun _ => binaryLaw 0
  future := fun _ => binaryLaw δ
  srcLaw := fun _ => binaryValid _ (by unfold unit; grind)
  dstLaw := fun _ => binaryValid _ hd

theorem shiftedTV (g : Nat) (δ : Rat) (hd : unit δ) (y : Fin 3) :
    shift (shifted g δ hd y) δ := by
  intro a
  rw [two]
  unfold unit at hd
  simp [shifted,binaryLaw]
  grind

theorem shiftedRisk (hg : 0 < g) (δ : Rat) (hd : unit δ) (y : Fin 3) (w : Router m) :
    risk (menu m) (shifted g δ hd y) w.val =
      (1-δ)*(1/4) + δ*loss (menu m) w.val (single y) := by
  let c := (1-δ)*(1/4) + δ*loss (menu m) w.val (single y)
  have v := (lossUnit (menu m) w.val (single y) w.property (by decide)).1
  have l := Rat.mul_nonneg hd.1 v
  have u := hd.2
  have pos : 0 ≤ c := by unfold c; grind
  have e (a : Fin g) : total (fun i => (shifted g δ hd y).future a i *
      loss (menu m) w.val ((shifted g δ hd y).record a i)) = c := by
    rw [two]
    simp [shifted,binaryLaw,c,(threeLoss w).1]
  unfold risk
  simp only [e]
  have h : c ∈ (List.finRange g).map (fun _ => c) :=
    List.mem_map.mpr ⟨⟨0,hg⟩,List.mem_finRange _,rfl⟩
  have a := (foldBound _ 0).2 c h
  have b := peakLe c pos (by intro z hz; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; exact Rat.le_refl)
    (xs := (List.finRange g).map (fun _ => c))
  change peak ((List.finRange g).map (fun _ => c)) = c
  unfold peak at *
  grind

def middleSample (as : List (Fin g)) (s : Data g 2) :=
  as.foldl (fun xs a => (a,single 1)::xs) s

theorem shiftedDraw (δ : Rat) (hd : unit δ) (y : Fin 3) (f : Data g 2 → Rat)
    (as : List (Fin g)) (s : Data g 2) :
    draw (shifted g δ hd y) f as s = f (middleSample as s) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [draw,two,ih,ih]
    simp [shifted,binaryLaw,middleSample,Rat.add_zero]
    <;> grind

theorem shiftLower (n : Nat) (hm : 2 ≤ m) (hg : 0 < g) (δ : Rat) (hd : unit δ) :
    ∃ p : Library m 2, restricted p ∧ ∀ A : Learner m g 2,
      ∃ z : World g 2 2, shift z δ ∧
        (∀ a i, (z.record a i).missing = 0) ∧
        ∃ w : Router m, δ/8 ≤ testRisk n p z A - risk p z w.val := by
  refine ⟨menu m,menuValid m,?_⟩
  intro A
  let u := A (middleSample ((List.finRange g).flatMap fun a => List.replicate n a) [])
  have eq (y : Fin 3) (w : Router m) :
      testRisk n (menu m) (shifted g δ hd y) A - risk (menu m) (shifted g δ hd y) w.val =
      δ*(loss (menu m) u.val (single y) - loss (menu m) w.val (single y)) := by
    unfold testRisk
    rw [shiftedDraw]
    change risk (menu m) _ u.val - _ = _
    rw [shiftedRisk hg,shiftedRisk hg]
    grind
  by_cases h : output (menu m) u.val [] 0 ≤ 1/4
  · let i : Fin m := ⟨0,by omega⟩
    refine ⟨shifted g δ hd 0,shiftedTV _ _ _ _,fun _ _ => rfl,fixed i,?_⟩
    rw [eq,(threeLoss u).2.1,(threeLoss (fixed i)).2.1,fixedCut]
    have a : response pairMenu (kind i) [] 0 = 3/8 := pairCuts.1
    have := Rat.mul_le_mul_of_nonneg_left h hd.1
    rw [a]
    grind
  · let i : Fin m := ⟨1,by omega⟩
    refine ⟨shifted g δ hd 2,shiftedTV _ _ _ _,fun _ _ => rfl,fixed i,?_⟩
    rw [eq,(threeLoss u).2.2,(threeLoss (fixed i)).2.2,fixedCut]
    have a : response pairMenu (kind i) [] 0 = 1/8 := pairCuts.2.2.1
    have := Rat.mul_le_mul_of_nonneg_left (show 1/4 ≤ output (menu m) u.val [] 0 by grind) hd.1
    rw [a]
    grind
end Boundless.Curated.CS_J_FAIR_0032

namespace Boundless.Curated.CS_J_FAIR_0032
namespace Groups
variable {g m : Nat}

-- A common preference, or one group with the opposite preference.
structure Bias where
  e : Rat
  pos : 0 < e
  small : e ≤ 1/2

variable (b : Bias)
def lo := (1-b.e)/2
def hi := (1+b.e)/2
theorem loPos : 0 < lo b := by have := b.small; unfold lo; grind
theorem hiPos : 0 < hi b := by have := b.pos; unfold hi; grind

def probTwo (j : Option (Fin g)) (a : Fin g) := if j = some a then hi b else lo b
theorem probUnit (j : Option (Fin g)) (a : Fin g) : unit (probTwo b j a) := by
  have := b.pos
  have := b.small
  unfold probTwo unit hi lo
  split <;> grind

def pop (j : Option (Fin g)) : World g 2 2 where
  record := fun _ i => single (if i.val = 0 then 0 else 2)
  source := fun a => binaryLaw (probTwo b j a)
  future := fun a => binaryLaw (probTwo b j a)
  srcLaw := fun a => binaryValid _ (probUnit b j a)
  dstLaw := fun a => binaryValid _ (probUnit b j a)

abbrev Sample (g : Nat) := Data g 2
def obs (a : Fin g) (y : Fin 3) (s : Sample g) : Sample g := (a,single y)::s
def ev (j : Option (Fin g)) (f : Sample g → Rat) (xs : List (Fin g)) (s : Sample g) :=
  draw (pop b j) f xs s
theorem step (j : Option (Fin g)) (f : Sample g → Rat) (a : Fin g)
    (xs : List (Fin g)) (s : Sample g) :
    ev b j f (a::xs) s =
      (1-probTwo b j a)*ev b j f xs (obs a 0 s) +
      probTwo b j a*ev b j f xs (obs a 2 s) := by
  unfold ev
  rw [draw,two]
  simp only [pop,binaryLaw,Fin.val_zero,ite_true,obs]
  rfl

theorem evConst (j : Option (Fin g)) (x : Rat) (xs : List (Fin g)) (s : Sample g) :
    ev b j (fun _ => x) xs s = x := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => rw [step,ih,ih]; grind
theorem evScale (j : Option (Fin g)) (x : Rat) (f : Sample g → Rat) (xs : List (Fin g)) (s : Sample g) :
    ev b j (fun t => x*f t) xs s = x*ev b j f xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => rw [step,ih,ih,step]; grind
theorem evAdd (j : Option (Fin g)) (f h : Sample g → Rat) (xs : List (Fin g)) (s : Sample g) :
    ev b j (fun t => f t+h t) xs s = ev b j f xs s + ev b j h xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => rw [step,ih,ih,step,step]; grind
theorem evLe (j : Option (Fin g)) (f h : Sample g → Rat) (u : ∀ s, f s ≤ h s)
    (xs : List (Fin g)) (s : Sample g) : ev b j f xs s ≤ ev b j h xs s := by
  have a := drawTransfer (pop b j) f h 0 (by intro t; have := u t; grind) xs s
  unfold ev
  grind

def lr (i : Fin g) : Sample g → Rat
  | [] => 1
  | (a,r)::s =>
    (if i = a then if r.observed = [0] then lo b / hi b else hi b / lo b else 1) * lr i s

theorem changeLaw (i : Fin g) (f : Sample g → Rat) (xs : List (Fin g)) (s : Sample g) :
    ev b none (fun t => lr b i t*f t) xs s =
    lr b i s * ev b (some i) f xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [step,ih,ih,step]
    have u : 1-lo b = hi b := by unfold lo hi; grind
    have v : 1-hi b = lo b := by unfold lo hi; grind
    by_cases e : i = a
    · have r : hi b * (lo b / hi b) = lo b := by
        rw [Rat.mul_comm,Rat.div_mul_cancel (show hi b ≠ 0 by have := hiPos b; grind)]
      have t : lo b * (hi b / lo b) = hi b := by
        rw [Rat.mul_comm,Rat.div_mul_cancel (show lo b ≠ 0 by have := loPos b; grind)]
      subst a
      simp [probTwo,obs,lr,single,u,v]
      grind
    · simp [probTwo,obs,lr,single,e]
      grind

def growth := lo b*(lo b/hi b)+hi b*(hi b/lo b)
theorem lrMean (i : Fin g) (xs : List (Fin g)) (s : Sample g) :
    ev b none (lr b i) xs s = lr b i s := by
  have u := changeLaw b i (fun _ => 1) xs s
  simpa only [Rat.mul_one,evConst] using u

theorem lrTilt (i j : Fin g) (xs : List (Fin g)) (s : Sample g) :
    ev b (some i) (lr b j) xs s =
    (if i = j then (growth b)^(xs.count j) else 1) * lr b j s := by
  induction xs generalizing s with
  | nil => simp only [List.count_nil,Rat.pow_zero,ite_self,Rat.one_mul]; rfl
  | cons a xs ih =>
    rw [step,ih,ih,List.count_cons]
    by_cases h : j = a
    · subst a
      by_cases e : i = j
      · subst i
        have v : 1-hi b = lo b := by unfold lo hi; grind
        simp [probTwo,obs,lr,single,v,Rat.pow_succ,growth]
        grind
      · have v : 1-lo b = hi b := by unfold lo hi; grind
        have r : hi b * (lo b / hi b) = lo b := by
          rw [Rat.mul_comm,Rat.div_mul_cancel (show hi b ≠ 0 by have := hiPos b; grind)]
        have t : lo b * (hi b / lo b) = hi b := by
          rw [Rat.mul_comm,Rat.div_mul_cancel (show lo b ≠ 0 by have := loPos b; grind)]
        simp [probTwo,e,obs,lr,single,v]
        grind
    · simp [obs,lr,h,Ne.symm h]
      grind

def schedule (g n : Nat) := (List.finRange g).flatMap fun a => List.replicate n a
theorem times (n : Nat) (i : Fin g) : (schedule g n).count i = n := by
  have aux (l : List (Fin g)) (nd : l.Nodup) :
      (l.flatMap fun a => List.replicate n a).count i = if i ∈ l then n else 0 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have v := (List.nodup_cons.mp nd).1
      simp only [List.flatMap_cons,List.count_append,List.count_replicate,beq_iff_eq,
        ih (List.nodup_cons.mp nd).2,List.mem_cons]
      grind
  exact (aux _ (List.nodup_finRange g)).trans (by simp)

def mean (n : Nat) (j : Option (Fin g)) (f : Sample g → Rat) := ev b j f (schedule g n) []
theorem cross (n : Nat) (i j : Fin g) :
    mean b n none (fun t => lr b i t*lr b j t) =
    if i = j then (growth b)^n else 1 := by
  rw [mean,changeLaw,lrTilt,times,lr,lr,Rat.one_mul,Rat.mul_one]

theorem evSum {α : Type} (j : Option (Fin g)) (l : List α) (f : Sample g → α → Rat)
    (xs : List (Fin g)) (s : Sample g) :
    ev b j (fun t => sumOn l (f t)) xs s = sumOn l (fun i => ev b j (fun t => f t i) xs s) := by
  induction l with
  | nil =>
    have z (u : α → Rat) : sumOn [] u = 0 := rfl
    simp only [z,evConst]
  | cons a l ih =>
    have u (v : α → Rat) : sumOn (a::l) v = v a + sumOn l v := by simp [sumOn]
    simp only [u,evAdd,ih]

def mass (t : Sample g) := sumOn (List.finRange g) (fun i => lr b i t)
theorem massChange (n : Nat) (f : Sample g → Rat) :
    mean b n none (fun t => mass b t*f t) =
      sumOn (List.finRange g) (fun i => mean b n (some i) f) := by
  have e (t : Sample g) : mass b t*f t =
      sumOn (List.finRange g) (fun i => lr b i t*f t) := by
    rw [Rat.mul_comm,mass,← scaleOn]
    congr 1
    funext i; grind
  simp only [e,mean,evSum,changeLaw,lr,Rat.one_mul]

theorem massSecond (n : Nat) (g : Nat) :
    mean b n none (fun t : Sample g => mass b t*mass b t) =
      g * (((growth b)^n - 1) + g) := by
  rw [massChange]
  have e (i : Fin g) : mean b n (some i) (mass b) = ((growth b)^n - 1) + g := by
    unfold mean mass
    rw [evSum]
    have a (j : Fin g) : ev b (some i) (lr b j) (schedule g n) [] =
        ((growth b)^n - 1) * (fixed i).val j + 1 := by
      rw [lrTilt,times,lr,Rat.mul_one]
      change _ = _ * (if i = j then (1:Rat) else 0) + 1
      split <;> grind
    have h : sumOn (List.finRange g) (fixed i).val = 1 := (fixed i).property.2
    simp only [a,addOn,scaleOn,h,constOn,List.length_finRange,Rat.mul_one]
  simp only [e,constOn,List.length_finRange]

theorem massFirst (n g : Nat) : mean b n (none : Option (Fin g)) (mass b) = g := by
  unfold mean mass
  simp only [evSum,lrMean,lr,constOn,List.length_finRange,Rat.mul_one]

theorem sq (x : Rat) : 0 ≤ x^2 := by
  rw [Rat.pow_succ,Rat.pow_one]
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
  grind

theorem point (G S x : Rat) (h : -1 ≤ x ∧ x ≤ 1) :
    G*(G*x + (-1)*(S*x)) ≤ S*S + ((-2*G)*S + (G*G + G*G/4)) := by
  have a := sq (G-S-G*x/2)
  have z := Rat.mul_nonneg (sq G)
    (Rat.mul_nonneg (show 0 ≤ 1-x by grind) (show 0 ≤ 1+x by grind))
  grind

theorem indistinguishable (n : Nat) (f : Sample g → Rat)
    (hf : ∀ s, -1 ≤ f s ∧ f s ≤ 1) (hg : 0 < g)
    (small : 4*((growth b)^n - 1) ≤ (g:Rat)) :
    (g:Rat) * mean b n none f -
      sumOn (List.finRange g) (fun i => mean b n (some i) f) ≤ (g:Rat)/2 := by
  have a := evLe b none _ _ (fun s => point (g:Rat) (mass b s) (f s) (hf s)) (schedule g n) []
  simp only [evScale,evAdd,evConst] at a
  have x := massSecond b n g
  have y := massFirst b n g
  have z := massChange b n f
  unfold mean at *
  rw [x,y,z] at a
  have gp := Rat.natCast_pos.mpr hg
  have u := Rat.mul_le_mul_of_nonneg_left small (show 0 ≤ (g:Rat) by grind)
  by_cases e : (g:Rat) * ev b none f (schedule g n) [] -
      sumOn (List.finRange g) (fun i => ev b (some i) f (schedule g n) []) ≤ (g:Rat)/2
  · exact e
  have := Rat.mul_pos gp (show 0 < (g:Rat) * ev b none f (schedule g n) [] -
      sumOn (List.finRange g) (fun i => ev b (some i) f (schedule g n) []) - (g:Rat)/2 by grind)
  grind

def act (w : Router m) := 8*output (menu m) w.val [] 0 - 2
theorem actBound (w : Router m) : -1 ≤ act w ∧ act w ≤ 1 := by
  have pt (i : Fin m) : 1/8 ≤ response (menu m) i [] 0 ∧ response (menu m) i [] 0 ≤ 3/8 := by
    change 1/8 ≤ response pairMenu (kind i) [] 0 ∧ response pairMenu (kind i) [] 0 ≤ 3/8
    have := pairCuts
    unfold kind
    split <;> decide +kernel
  let f := fun i => w.val i * response (menu m) i [] 0
  have l := leOn (List.finRange m) (fun i => (1/8)*w.val i) f (by
    intro i
    have := Rat.mul_le_mul_of_nonneg_left (pt i).1 (w.property.1 i)
    unfold f; grind)
  have u := leOn (List.finRange m) f (fun i => (3/8)*w.val i) (by
    intro i
    have := Rat.mul_le_mul_of_nonneg_left (pt i).2 (w.property.1 i)
    unfold f; grind)
  have norm : sumOn (List.finRange m) w.val = 1 := w.property.2
  rw [scaleOn,norm] at l u
  change -1 ≤ 8*sumOn (List.finRange m) f - 2 ∧ 8*sumOn (List.finRange m) f - 2 ≤ 1
  grind

theorem comparators (hm : 2 ≤ m) :
    (∃ w : Router m, act w = 1) ∧ (∃ w : Router m, act w = 0) := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  let v := fixed i
  let w := fixed j
  have a : output (menu m) v.val [] 0 = 3/8 := (fixedCut i).trans pairCuts.1
  have c : output (menu m) w.val [] 0 = 1/8 := (fixedCut j).trans pairCuts.2.2.1
  let x := fun k => (1/2)*v.val k + (1/2)*w.val k
  have norm : law x := by
    constructor
    · intro k
      have := v.property.1 k
      have := w.property.1 k
      unfold x; grind
    · have hv : sumOn (List.finRange m) v.val = 1 := v.property.2
      have hw : sumOn (List.finRange m) w.val = 1 := w.property.2
      change sumOn (List.finRange m) x = 1
      unfold x
      rw [addOn,scaleOn,scaleOn,hv,hw]
      grind
  refine ⟨⟨v,by unfold act; grind⟩,⟨⟨x,norm⟩,?_⟩⟩
  let r := fun k => response (menu m) k [] 0
  have e (k) : x k*r k = (1/2)*(v.val k*r k)+(1/2)*(w.val k*r k) := by unfold x; grind
  change 8*sumOn (List.finRange m) (fun k => x k*r k) - 2 = 0
  simp only [e,addOn,scaleOn]
  change sumOn (List.finRange m) (fun k => v.val k*r k) = 3/8 at a
  change sumOn (List.finRange m) (fun k => w.val k*r k) = 1/8 at c
  grind

def groupLoss (j : Option (Fin g)) (w : Router m) (a : Fin g) :=
  total fun i => (pop b j).future a i * loss (menu m) w.val ((pop b j).record a i)
theorem groupFormula (j : Option (Fin g)) (w : Router m) (a : Fin g) :
    groupLoss b j w a = 1/2 + (if j = some a then b.e/8 else -b.e/8)*act w := by
  unfold groupLoss
  rw [two]
  simp [pop,binaryLaw,(threeLoss w).2.1,(threeLoss w).2.2,probTwo,hi,lo,act]
  split <;> grind

theorem baseline (hg : 0 < g) (w : Router m) :
    risk (menu m) (pop b (none : Option (Fin g))) w.val = 1/2 + (-b.e/8)*act w := by
  let r := 1/2 + (-b.e/8)*act w
  let xs := (List.finRange g).map (groupLoss b none w)
  have eq (a : Fin g) : groupLoss b none w a = r := by
    rw [groupFormula]; rfl
  have pos : 0 ≤ r := by
    have := Rat.mul_le_mul_of_nonneg_left (actBound w).2 (show 0 ≤ b.e by have := b.pos; grind)
    have := b.small
    unfold r; grind
  have u := peakLe xs r pos (by
    intro y hy; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy; rw [eq]; exact Rat.le_refl)
  have l : r ≤ peak xs := (foldBound xs 0).2 _ (List.mem_map.mpr
    ⟨⟨0,hg⟩,List.mem_finRange _,eq _⟩)
  change peak xs = r
  grind

theorem exceptional (i : Fin g) (w : Router m) :
    1/2 + (b.e/8)*act w ≤ risk (menu m) (pop b (some i)) w.val := by
  apply (foldBound _ 0).2
  refine List.mem_map.mpr ⟨i,List.mem_finRange _,?_⟩
  change groupLoss b (some i) w i = _
  rw [groupFormula]
  simp

theorem balanced (j : Option (Fin g)) (w : Router m) (h : act w = 0) :
    risk (menu m) (pop b j) w.val ≤ 1/2 := by
  apply peakLe _ _ (by grind)
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  change groupLoss b j w i ≤ _
  rw [groupFormula,h]
  grind

theorem hardChoice (n : Nat) (f : Sample g → Rat) (hf : ∀ s, -1 ≤ f s ∧ f s ≤ 1)
    (hg : 0 < g) (small : 4*((growth b)^n-1) ≤ (g:Rat)) :
    mean b n none f ≤ 3/4 ∨ ∃ i, 1/4 ≤ mean b n (some i) f := by
  have a := indistinguishable b n f hf hg small
  by_cases h : mean b n none f ≤ 3/4
  · exact Or.inl h
  right
  by_cases e : ∃ i, 1/4 ≤ mean b n (some i) f
  · exact e
  have v := leOn (List.finRange g) (fun i => mean b n (some i) f) (fun _ => 1/4)
    (by intro i; by_cases z : 1/4 ≤ mean b n (some i) f
        · exact False.elim (e ⟨i,z⟩)
        · grind)
  rw [constOn,List.length_finRange] at v
  have := Rat.mul_pos (Rat.natCast_pos.mpr hg) (show 0 < mean b n none f-3/4 by grind)
  grind

theorem groupGap (n : Nat) (A : Learner m g 2) (hm : 2 ≤ m) (hg : 0 < g)
    (small : 4*((growth b)^n-1) ≤ (g:Rat)) :
    ∃ j : Option (Fin g), ∃ w : Router m,
      b.e/32 ≤ testRisk n (menu m) (pop b j) A - risk (menu m) (pop b j) w.val := by
  obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := comparators hm
  let f := fun s => act (A s)
  have pos : 0 ≤ b.e := by have := b.pos; grind
  rcases hardChoice b n f (fun s => actBound (A s)) hg small with h | ⟨i,h⟩
  · refine ⟨none,v,?_⟩
    have e : testRisk n (menu m) (pop b none) A = 1/2 + (-b.e/8)*mean b n none f := by
      change ev b none (fun s => risk (menu m) (pop b (none : Option (Fin g))) (A s).val)
        (schedule g n) [] = _
      simp only [baseline b hg,evAdd,evScale,evConst]
      rfl
    rw [e,baseline b hg,hv]
    have := Rat.mul_le_mul_of_nonneg_left h pos
    grind
  · refine ⟨some i,w,?_⟩
    have e := evLe b (some i) _ _ (fun s => exceptional b i (A s)) (schedule g n) []
    rw [evAdd,evConst,evScale] at e
    change 1/2 + b.e/8*mean b n (some i) f ≤ testRisk n (menu m) (pop b (some i)) A at e
    have a := balanced b (some i) w hw
    have := Rat.mul_le_mul_of_nonneg_left h pos
    grind

theorem growthEq : (growth b-1)*(lo b*hi b) = b.e^2 := by
  have r : hi b * (lo b / hi b) = lo b := by
    rw [Rat.mul_comm,Rat.div_mul_cancel (show hi b ≠ 0 by have := hiPos b; grind)]
  have t : lo b * (hi b / lo b) = hi b := by
    rw [Rat.mul_comm,Rat.div_mul_cancel (show lo b ≠ 0 by have := loPos b; grind)]
  calc
    _ = lo b*lo b*(hi b*(lo b/hi b)) + hi b*hi b*(lo b*(hi b/lo b)) - lo b*hi b := by
      unfold growth; grind
    _ = _ := by rw [r,t]; unfold hi lo; grind

theorem growthSize : 1 ≤ growth b ∧ growth b ≤ 1 + 8*b.e^2 := by
  have e := growthEq b
  have u : 1/4 ≤ lo b := by have := b.small; unfold lo; grind
  have v : 1/2 ≤ hi b := by have := b.pos; unfold hi; grind
  have h := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ lo b by have := loPos b; grind)
  have l : 1/8 ≤ lo b*hi b := by grind
  have x := Rat.mul_pos (loPos b) (hiPos b)
  have z := sq b.e
  constructor
  · by_cases a : 1 ≤ growth b
    · exact a
    have := Rat.mul_pos (show 0 < 1-growth b by grind) x
    grind
  · by_cases a : growth b ≤ 1 + 8*b.e^2
    · exact a
    have := Rat.mul_le_mul_of_nonneg_left l (show 0 ≤ growth b-1 by grind)
    grind

theorem powLinear (i : Nat) (x : Rat) (hx : 0 ≤ x) (h : 2*i*x ≤ 1) :
    (1+x)^i ≤ 1+2*i*x := by
  induction i with
  | zero => simp [Rat.pow_zero]; grind
  | succ i ih =>
    rw [Rat.natCast_add] at h
    have a := ih (by grind)
    have v := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ 1+x by grind)
    have u := Rat.mul_le_mul_of_nonneg_right (show 2*i*x ≤ 1 by grind) hx
    rw [Rat.pow_succ,Rat.natCast_add]
    grind

theorem monoPow (x y : Rat) (a : 0 ≤ x) (b : x ≤ y) (n : Nat) : x^n ≤ y^n := by
  induction n with
  | zero => rw [Rat.pow_zero,Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    have u : 0 ≤ y^n := by
      by_cases h : 0 < y
      · have : 0 < y^n := Rat.pow_pos h
        grind
      have e : y = 0 := by grind
      subst y
      cases n <;> simp [Rat.pow_succ,Rat.pow_zero] <;> grind
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih a) (Rat.mul_le_mul_of_nonneg_left b u)

theorem expMono (x : Rat) (h : 1 ≤ x) (n m : Nat) (a : n ≤ m) : x^n ≤ x^m := by
  induction m with
  | zero => rw [show n = 0 by omega]; exact Rat.le_refl
  | succ m ih =>
    by_cases v : n = m+1
    · subst n; exact Rat.le_refl
    have q := ih (by omega)
    have u : 0 < x^m := Rat.pow_pos (by grind)
    have := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ x^m by grind)
    rw [Rat.pow_succ]
    grind

theorem expProd (x : Rat) (n m : Nat) : x^(n*m) = (x^n)^m := by
  have add (i j : Nat) : x^(i+j) = x^i*x^j := by
    induction j with
    | zero => simp [Rat.pow_zero,Rat.mul_one]
    | succ j ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ x j]; grind
  induction m with
  | zero => simp [Rat.pow_zero]
  | succ m ih => rw [Nat.mul_succ,add,ih,Rat.pow_succ]

theorem growthSmall (n t : Nat) (hg : 2 ≤ g) (h : n ≤ t^2*g.log2)
    (size : 64*(t:Rat)^2*b.e^2 ≤ 1) :
    4*((growth b)^n-1) ≤ (g:Rat) := by
  have gb := growthSize b
  have z := sq b.e
  have y : (growth b)^(t^2*4) ≤ 2 := by
    have u := monoPow _ _ (show 0 ≤ growth b by grind) gb.2 (t^2*4)
    have s : 2*((t^2*4:Nat):Rat)*(8*b.e^2) ≤ 1 := by
      rw [Rat.natCast_mul,Rat.natCast_pow]
      grind
    have v := powLinear _ _ (by grind) s
    grind
  have e : ((growth b)^n)^4 ≤ (g:Rat) := by
    rw [← expProd]
    have u := expMono _ gb.1 (n*4) ((t^2*4)*g.log2) (by
      rw [Nat.mul_assoc,Nat.mul_comm 4]
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_right 4 h)
    rw [expProd _ (t^2*4)] at u
    have v := monoPow _ _ (show 0 ≤ (growth b)^(t^2*4) by
      have : 0 < (growth b)^(t^2*4) := Rat.pow_pos (by grind)
      grind) y g.log2
    have a := Rat.natCast_le_natCast.mpr (Nat.log2_self_le (show g ≠ 0 by omega))
    rw [Rat.natCast_pow] at a
    exact Rat.le_trans u (Rat.le_trans v a)
  have u := sq ((growth b)^n-1)
  have v := sq (((growth b)^n)^2-1)
  grind

theorem blockSize (n l : Nat) (hn : 0 < n) (hl : 0 < l) :
    ∃ t : Nat, 0 < t ∧ n ≤ t^2*l ∧ (t = 1 ∨ t^2*l ≤ 4*n) := by
  have aux (m : Nat) (bound : n ≤ m^2*l) :
      ∃ t : Nat, 0 < t ∧ n ≤ t^2*l ∧ (t = 1 ∨ t^2*l ≤ 4*n) := by
    induction m with
    | zero => simp at bound; omega
    | succ m ih =>
      by_cases h : n ≤ m^2*l
      · exact ih h
      refine ⟨m+1,by omega,bound,?_⟩
      by_cases z : m = 0
      · left; omega
      right
      have a := Nat.mul_le_mul (show m+1 ≤ 2*m by omega) (show m+1 ≤ 2*m by omega)
      have u : (m+1)^2 ≤ 4*m^2 := by
        rw [Nat.pow_two,Nat.pow_two]
        exact Nat.le_trans a (by rw [Nat.mul_mul_mul_comm]; exact Nat.le_refl _)
      have c := Nat.mul_le_mul_right l u
      rw [Nat.mul_assoc 4] at c
      omega
  apply aux n
  have a := Nat.mul_le_mul_left n hn
  have u := Nat.mul_le_mul_left (n^2) hl
  rw [Nat.pow_two] at *
  omega

theorem rateScale (n t : Nat) (hn : 0 < n) (hg : 2 ≤ g)
    (h : t = 1 ∨ t^2*g.log2 ≤ 4*n) :
    (t:Rat)^2 * rate n 2 g 0 ≤ 8 := by
  have l : 1 ≤ g.log2 := (Nat.le_log2 (by omega)).mpr hg
  rcases h with rfl | h
  · unfold rate
    simp only [Rat.pow_succ,Rat.pow_zero]
    grind
  have u := Nat.mul_le_mul_left (t^2) (show Nat.log2 2 + g.log2 ≤ 2*g.log2 by
    rw [show Nat.log2 2 = 1 by decide]; omega)
  rw [← Nat.mul_assoc,Nat.mul_comm (t^2) 2,Nat.mul_assoc] at u
  have v := Rat.natCast_le_natCast.mpr
    (show t^2*(Nat.log2 2 + g.log2) ≤ 8*n by omega)
  rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_mul 8] at v
  have a := Rat.natCast_pos.mpr hn
  have w := Rat.mul_le_mul_of_nonneg_right v (show 0 ≤ (n:Rat)⁻¹ by
    have := Rat.inv_pos.mpr a; grind)
  rw [Rat.mul_assoc ((8:Nat):Rat),Rat.mul_inv_cancel _ (by grind)] at w
  have s : rate n 2 g 0 ≤ ((Nat.log2 2 + g.log2 : Nat):Rat) / n := by
    unfold rate; grind
  have q := Rat.mul_le_mul_of_nonneg_left s (sq (t:Rat))
  rw [Rat.div_def] at q
  grind

theorem chooseBias (n : Nat) (hn : 0 < n) (hg : 2 ≤ g) :
    ∃ b : Bias, 4*((growth b)^n-1) ≤ (g:Rat) ∧ rate n 2 g 0 ≤ 512*b.e^2 := by
  have l : 1 ≤ g.log2 := (Nat.le_log2 (by omega)).mpr hg
  obtain ⟨t,ht,h,v⟩ := blockSize n g.log2 hn l
  have tp := Rat.natCast_pos.mpr ht
  have p : 0 < 8*(t:Rat) := by grind
  have s := Rat.inv_pos.mpr p
  have u := Rat.mul_inv_cancel (8*(t:Rat)) (by grind)
  let x : Bias := ⟨(8*(t:Rat))⁻¹,s,by
    have a := Rat.natCast_le_natCast.mpr (show 1 ≤ t by omega)
    have := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ (8*(t:Rat))⁻¹ by grind)
    grind⟩
  have eq : 64*(t:Rat)^2*x.e^2 = 1 := by
    change 64*(t:Rat)^2*((8*(t:Rat))⁻¹)^2 = 1
    have a := congrArg (fun y : Rat => y^2) u
    grind
  refine ⟨x,growthSmall x n t hg h (by grind),?_⟩
  have w := Rat.mul_le_mul_of_nonneg_right (rateScale n t hn hg v) (sq x.e)
  rw [Rat.mul_comm ((t:Rat)^2),Rat.mul_assoc] at w
  have q := congrArg (fun y : Rat => rate n 2 g 0*y) eq
  grind

theorem lower (n m g : Nat) (hn : 0 < n) (hm : 2 ≤ m) (hg : 2 ≤ g)
    (A : Learner m g 2) :
    ∃ z : World g 2 2, z.source = z.future ∧
      (∀ a i, (z.record a i).prompt = [] ∧
        (z.record a i).missing = 0 ∧
        (z.record a i).observed = [if i.val = 0 then 0 else 2]) ∧
      ∃ w : Router m,
        let e := testRisk n (menu m) z A - risk (menu m) z w.val
        0 ≤ e ∧ (1/524288:Rat) * rate n 2 g 0 ≤ e^2 := by
  obtain ⟨x,small,r⟩ := chooseBias n hn hg
  obtain ⟨j,w,h⟩ := groupGap x n A hm (by omega) small
  refine ⟨pop x j,rfl,fun _ _ => ⟨rfl,rfl,rfl⟩,w,?_⟩
  let e := testRisk n (menu m) (pop x j) A - risk (menu m) (pop x j) w.val
  change x.e/32 ≤ e at h
  have u := x.pos
  have a := Rat.mul_nonneg (show 0 ≤ e-x.e/32 by grind) (show 0 ≤ e+x.e/32 by grind)
  change 0 ≤ e ∧ (1/524288:Rat)*rate n 2 g 0 ≤ e^2
  grind

theorem groupLower (n g : Nat) (hn : 0 < n) (hg : 2 ≤ g) :
    ∃ p : Library 2 2, restricted p ∧ ∀ A : Learner 2 g 2,
      ∃ z : World g 2 2, z.source = z.future ∧
        (∀ a i, (z.record a i).prompt = [] ∧
          (z.record a i).missing = 0 ∧
          (z.record a i).observed = [if i.val = 0 then 0 else 2]) ∧
        ∃ w : Router 2,
          let e := testRisk n p z A - risk p z w.val
          0 ≤ e ∧ (1/524288:Rat) * rate n 2 g 0 ≤ e^2 :=
  ⟨menu 2,menuValid _,lower n 2 g hn (by decide) hg⟩
end Groups
end Boundless.Curated.CS_J_FAIR_0032

namespace Boundless.Curated.CS_J_FAIR_0032
namespace Groups
theorem rateCompare (n m g : Nat) (hn : 0 < n)
    (order : m.log2 ≤ g.log2) (δ : Rat) :
    rate n m g δ ≤ δ^2 + 2*rate n 2 g 0 := by
  have a := Rat.natCast_le_natCast.mpr (show m.log2 + g.log2 ≤ 2*(Nat.log2 2 + g.log2) by omega)
  rw [Rat.natCast_mul] at a
  have p := Rat.inv_pos.mpr (Rat.natCast_pos.mpr hn)
  have b := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ (n:Rat)⁻¹ by grind)
  have := sq δ
  unfold rate
  simp only [Rat.div_def]
  grind

theorem groupDominant (n m g : Nat) (δ : Rat) (hn : 0 < n) (hm : 2 ≤ m) (hg : 2 ≤ g)
    (hd : unit δ) (order : m.log2 ≤ g.log2 ∨ rate n m g δ ≤ 2*δ^2) :
    ∃ p : Library m 2, restricted p ∧ ∀ A : Learner m g 2,
      ∃ q : Nat, ∃ z : World g 2 q, shift z δ ∧
        (∀ a i, (z.record a i).missing = 0) ∧
        ∃ w : Router m,
          let e := testRisk n p z A - risk p z w.val
          0 ≤ e ∧ (1/2097152:Rat) * rate n m g δ ≤ e^2 := by
  by_cases h : rate n m g δ ≤ 2*δ^2
  · obtain ⟨p,v,t⟩ := shiftLower n hm (show 0 < g by omega) δ hd
    refine ⟨p,v,?_⟩
    intro A
    obtain ⟨z,s,u,w,a⟩ := t A
    refine ⟨2,z,s,u,w,?_⟩
    let e := testRisk n p z A - risk p z w.val
    change δ/8 ≤ e at a
    have := hd.1
    have := sq δ
    have b := Rat.mul_nonneg (show 0 ≤ e-δ/8 by grind) (show 0 ≤ e+δ/8 by grind)
    change 0 ≤ e ∧ (1/2097152:Rat) * rate n m g δ ≤ e^2
    grind
  refine ⟨menu m,menuValid _,?_⟩
  intro A
  obtain ⟨z,eq,v,w,a⟩ := lower n m g hn hm hg A
  have s : shift z δ := by
    intro i
    have zero (x : Rat) : max (x-x) (-(x-x)) = 0 := by grind
    simp only [eq,zero]
    change sumOn (List.finRange 2) (fun _ => 0) ≤ 2*δ
    rw [constOn,Rat.mul_zero]
    have := hd.1
    grind
  refine ⟨2,z,s,fun i j => (v i j).2.1,w,a.1,?_⟩
  have c := rateCompare n m g hn (order.resolve_right h) δ
  have := a.2
  grind
end Groups
end Boundless.Curated.CS_J_FAIR_0032

namespace Boundless.Curated.CS_J_FAIR_0032
namespace Menus
open Groups
variable {m g q : Nat}

def cube : Nat → List Text
  | 0 => [[]]
  | n+1 => (cube n).map (false :: ·) ++ (cube n).map (true :: ·)

def bit (i : Nat) (x : Text) : Rat := if x[i]? = some true then 1 else -1

theorem cardPos (n : Nat) : 0 < (cube n).length := by
  induction n with
  | zero => decide
  | succ n ih => simp [cube]; omega

theorem splitCube (n : Nat) (f : Text → Rat) :
    sumOn (cube (n+1)) f =
    sumOn (cube n) (fun x => f (false::x)) + sumOn (cube n) (fun x => f (true::x)) := by
  simp [cube,sumOn,List.sum_append,Function.comp_def]

theorem signMean (i : Fin m) : sumOn (cube m) (bit i.val) = 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [splitCube]
    cases i using Fin.cases with
    | zero => simp [bit,constOn]; grind
    | succ i =>
      have h (a : Bool) : (fun x => bit i.succ.val (a::x)) = bit i.val := by
        funext x; simp [bit]
      rw [h,h,ih]; grind

theorem signCross (i j : Fin m) :
    sumOn (cube m) (fun x => bit i.val x * bit j.val x) =
    if i = j then ((cube m).length:Rat) else 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [splitCube]
    have z (a : Bool) (x : Text) : bit 0 (a::x) = if a then 1 else -1 := by
      cases a <;> simp [bit]
    have u (k : Fin m) (a : Bool) (x : Text) : bit k.succ.val (a::x) = bit k.val x := by
      simp [bit]
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [z,constOn,cube,Rat.natCast_add]; grind
    · next j =>
        simp only [Fin.val_zero,u,z,Bool.false_eq_true,ite_false,ite_true,scaleOn,signMean,
          (Fin.succ_ne_zero j).symm]
        grind
    · next i =>
        have a (x : Text) (t : Rat) : bit i.val x*t = t*bit i.val x := Rat.mul_comm _ _
        simp only [Fin.val_zero,u,z,Bool.false_eq_true,ite_false,ite_true,a,scaleOn,signMean,
          Fin.succ_ne_zero]
        grind
    · next i j =>
        simp only [u,ih,Fin.succ_inj]
        simp only [cube,List.length_append,List.length_map,Rat.natCast_add]
        split <;> grind

def size (m : Nat) := (cube m).length
def prompt (i : Fin (size m)) := (cube m).get i

theorem indexSum (xs : List Text) (f : Text → Rat) :
    total (fun i => f (xs.get i)) = sumOn xs f := by
  have e : (List.finRange xs.length).map xs.get = xs := by
    apply List.ext_getElem
    · simp
    intro i h h'
    simp [List.getElem_finRange]
  unfold total sumOn
  exact (show _ = ((List.finRange xs.length).map xs.get |>.map f).sum by
    simp [Function.comp_def]).trans (by rw [e])

theorem tAdd (f h : Fin q → Rat) :
    total (fun i => f i + h i) = total f + total h := addOn _ _ _
theorem tScale (c : Rat) (f : Fin q → Rat) :
    total (fun i => c*f i) = c*total f := scaleOn _ _ _
theorem tConst (c : Rat) : total (fun _ : Fin q => c) = q*c := by
  have h := constOn (List.finRange q) c
  rw [List.length_finRange] at h
  exact h
theorem tLe (f h : Fin q → Rat) (a : ∀ i, f i ≤ h i) : total f ≤ total h := leOn _ _ _ a

def coord (i : Fin m) (r : Fin (size m)) := bit i.val (prompt r)
theorem center (i : Fin m) : total (coord i) = 0 :=
  (indexSum (cube m) (bit i.val)).trans (signMean i)
theorem ortho (i j : Fin m) :
    total (fun r => coord i r * coord j r) = if i = j then (size m:Rat) else 0 :=
  (indexSum (cube m) (fun x => bit i.val x * bit j.val x)).trans (signCross i j)

def uniform (m : Nat) (_ : Fin (size m)) : Rat := (size m:Rat)⁻¹

theorem uniLaw (m : Nat) : law (uniform m) := by
  have h : (0:Rat) < size m := Rat.natCast_pos.mpr (cardPos m)
  constructor
  · intro i; unfold uniform; have := Rat.inv_pos.mpr h; grind
  · unfold uniform
    rw [tConst,Rat.mul_inv_cancel _ (by grind)]

variable (b : Bias)
def mult (i : Fin m) (r : Fin (size m)) := 1 + b.e * coord i r
def tilted (i : Fin m) (r : Fin (size m)) := uniform m r * mult b i r

theorem tiltLaw (i : Fin m) : law (tilted b i) := by
  constructor
  · intro r
    apply Rat.mul_nonneg ((uniLaw m).1 r)
    have := b.pos
    have := b.small
    unfold mult coord bit
    split <;> grind
  · unfold tilted mult uniform
    rw [tScale,tAdd,tConst,tScale,center]
    have h : (0:Rat) < size m := Rat.natCast_pos.mpr (cardPos m)
    have := Rat.mul_inv_cancel (size m:Rat) (by grind)
    grind

theorem tiltedMean (i j : Fin m) :
    total (fun r => tilted b i r * coord j r) = if i = j then b.e else 0 := by
  have e (r) : tilted b i r * coord j r =
      (size m:Rat)⁻¹ * (coord j r + b.e*(coord i r*coord j r)) := by
    unfold tilted uniform mult
    grind
  simp only [e,tScale,tAdd,center,ortho]
  have h : (0:Rat) < size m := Rat.natCast_pos.mpr (cardPos m)
  have := Rat.mul_inv_cancel (size m:Rat) (by grind)
  split <;> grind

theorem second (i : Fin m) :
    total (fun r => uniform m r * (mult b i r)^2) = 1 + b.e^2 := by
  have e (r) : uniform m r * (mult b i r)^2 =
      tilted b i r + b.e*(tilted b i r * coord i r) := by
    unfold tilted mult; grind
  simp only [e,tAdd,tScale,tiltedMean,ite_true,(tiltLaw b i).2]
  grind

def pickType (i : Fin m) (x : Text) : Fin 2 := if x[i.val]? = some true then 0 else 1
def bank (m : Nat) : Library m 2 where
  model := fun i x => pairMenu.model (pickType i x) []
  prob := fun i x => pairMenu.prob (pickType i x) []
  grade := pairMenu.grade
  depth := pairMenu.depth

theorem bankValid (m : Nat) : restricted (bank m) :=
  ⟨rfl,fun _ _ => rfl,fun i x => genuine.2.2.1 (pickType i x) [],
    fun i x => genuine.2.2.2 (pickType i x) []⟩

def record (r : Fin (size m)) (y : Fin 3) : Record 2 := ⟨prompt r,[y],0,by simp⟩

theorem cuts (i : Fin m) (r : Fin (size m)) :
    response (bank m) i (prompt r) 0 = 1/4 + (1/8)*coord i r ∧
    response (bank m) i (prompt r) 1 = 3/4 + (1/8)*coord i r := by
  change response pairMenu (pickType i (prompt r)) [] 0 = _ ∧
    response pairMenu (pickType i (prompt r)) [] 1 = _
  unfold pickType coord bit
  split <;> simp only [pairCuts.1,pairCuts.2.1,pairCuts.2.2.1,pairCuts.2.2.2] <;> decide +kernel

def mix (w : Router m) (r : Fin (size m)) := total fun i => w.val i * coord i r
theorem outputCuts (w : Router m) (r : Fin (size m)) :
    output (bank m) w.val (prompt r) 0 = 1/4+(1/8)*mix w r ∧
    output (bank m) w.val (prompt r) 1 = 3/4+(1/8)*mix w r := by
  have aux (k : Fin 2) (a : Rat) (h : ∀ i, response (bank m) i (prompt r) k = a + (1/8)*coord i r) :
      output (bank m) w.val (prompt r) k = a + (1/8)*mix w r := by
    have u (i) : w.val i*response (bank m) i (prompt r) k =
        a*w.val i + (1/8)*(w.val i*coord i r) := by rw [h]; grind
    simp only [output,u,tAdd,tScale,w.property.2,Rat.mul_one,mix]
  exact ⟨aux _ _ (fun i => (cuts i r).1),aux _ _ (fun i => (cuts i r).2)⟩

theorem losses (w : Router m) (r : Fin (size m)) :
    loss (bank m) w.val (record r 0) = 1/2 + (-1/8)*mix w r ∧
    loss (bank m) w.val (record r 1) = 1/4 := by
  have e (y : Fin 3) : loss (bank m) w.val (record r y) =
      distance (bank m) w.val (record r y) [] := by
    obtain ⟨j,h,_⟩ := worstGrade (bank m) w.val (record r y) (by decide)
    exact h.symm
  have a := outputUnit (bank m) w.val w.property (prompt r) 0
  have c := outputUnit (bank m) w.val w.property (prompt r) 1
  have := outputCuts w r
  unfold unit at a c
  simp only [e,distance,two]
  simp [record]
  grind

theorem pickTotal (i : Fin m) (f : Fin m → Rat) :
    total (fun j => if i = j then f j else 0) = f i := by
  have h (j) : (if i = j then f j else 0) = f i*(fixed i).val j := by
    change _ = f i * (if i = j then 1 else 0)
    split <;> grind
  simp only [h,tScale,(fixed i).property.2,Rat.mul_one]

theorem mixMean (i : Fin m) (w : Router m) :
    total (fun r => tilted b i r * mix w r) = b.e * w.val i := by
  have t (r) : tilted b i r * mix w r =
      total (fun j => w.val j * (tilted b i r * coord j r)) := by
    unfold mix
    rw [← tScale]; congr 1; funext j; grind
  simp only [t]
  have sw := swapOn (List.finRange (size m)) (List.finRange m)
    (fun r j => w.val j*(tilted b i r*coord j r))
  refine sw.trans ?_
  change total (fun j => total (fun r => w.val j*(tilted b i r*coord j r))) = _
  simp only [tScale,tiltedMean]
  refine Eq.trans ?_ (pickTotal i (fun j => b.e*w.val j))
  congr 1; funext j; split <;> grind

theorem weightUnit (w : Router m) (i : Fin m) : unit (w.val i) := by
  have h := tLe (fun j => if i = j then w.val j else 0) w.val
    (by intro j; have := w.property.1 j; split <;> grind)
  rw [pickTotal,w.property.2] at h
  exact ⟨w.property.1 i,h⟩

variable (a : Fin g)
def panel (i : Fin m) : World g 2 (size m) where
  record := fun j r => record r (if j = a then 0 else 1)
  source := fun j => if j = a then tilted b i else uniform m
  future := fun j => if j = a then tilted b i else uniform m
  srcLaw := by intro j; split; exact tiltLaw b i; exact uniLaw m
  dstLaw := by intro j; split; exact tiltLaw b i; exact uniLaw m

def refPanel (m : Nat) : World g 2 (size m) where
  record := fun j r => record r (if j = a then 0 else 1)
  source := fun _ => uniform m
  future := fun _ => uniform m
  srcLaw := fun _ => uniLaw m
  dstLaw := fun _ => uniLaw m

theorem riskEq (i : Fin m) (w : Router m) :
    risk (bank m) (panel b a i) w.val = 1/2 + (-b.e/8)*w.val i := by
  let c := 1/2 + (-b.e/8)*w.val i
  let f := fun j => total fun r => (panel b a i).future j r *
    loss (bank m) w.val ((panel b a i).record j r)
  have h : f a = c := by
    have e (r) : (panel b a i).future a r * loss (bank m) w.val ((panel b a i).record a r) =
        (1/2)*tilted b i r + (-1/8)*(tilted b i r*mix w r) := by
      simp only [panel,ite_true,(losses w r).1]
      grind
    simp only [f,e,tAdd,tScale,(tiltLaw b i).2,mixMean,c]
    grind
  have l : 1/4 ≤ c := by
    have := Rat.mul_le_mul_of_nonneg_left (weightUnit w i).2 (show 0 ≤ b.e by have := b.pos; grind)
    have := b.small
    unfold c; grind
  have e (j : Fin g) : f j ≤ c := by
    by_cases eq : j = a
    · rw [eq,h]; exact Rat.le_refl
    have d (r) : (panel b a i).future j r * loss (bank m) w.val ((panel b a i).record j r) =
        (1/4)*uniform m r := by
      simp only [panel,eq,ite_false,(losses w r).2]
      grind
    simp only [f,d,tScale,(uniLaw m).2,Rat.mul_one]
    exact l
  have v := peakLe ((List.finRange g).map f) c (by grind) (by
    intro x hx; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx; exact e j)
  have u : c ≤ peak ((List.finRange g).map f) :=
    (foldBound _ 0).2 _ (List.mem_map.mpr ⟨a,List.mem_finRange _,h⟩)
  change peak ((List.finRange g).map f) = c
  grind

def ratio (i : Fin m) (j : Fin g) (r : Fin (size m)) := if j = a then mult b i r else 1

theorem density (i : Fin m) (j : Fin g) (r : Fin (size m)) :
    (panel b a i).source j r = uniform m r * ratio b a i j r := by
  simp only [panel,ratio]
  split <;> simp [tilted,Rat.mul_one]

theorem ratioSecond (i : Fin m) (j : Fin g) :
    total (fun r => uniform m r * (ratio b a i j r)^2) =
    if j = a then 1+b.e^2 else 1 := by
  by_cases h : j = a
  · simp only [ratio,h,ite_true,second]
  · simp only [ratio,h,ite_false,Rat.pow_succ,Rat.pow_zero,Rat.mul_one,(uniLaw m).2]

theorem drawConst (z : World g 2 q) (c : Rat) (xs : List (Fin g)) (s : Sample g) :
    draw z (fun _ => c) xs s = c := by
  induction xs generalizing s with
  | nil => rfl
  | cons j xs ih =>
    rw [draw]
    simp only [ih,Rat.mul_comm _ c,tScale,(z.srcLaw j).2,Rat.mul_one]

theorem drawLinear (z : World g 2 q) (u v : Rat) (f : Sample g → Rat)
    (xs : List (Fin g)) (s : Sample g) :
    draw z (fun t => u + v*f t) xs s = u + v*draw z f xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons j xs ih =>
    rw [draw,draw]
    have e (r) : z.source j r * (u+v*draw z f xs ((j,z.record j r)::s)) =
        u*z.source j r + v*(z.source j r*draw z f xs ((j,z.record j r)::s)) := by grind
    simp only [ih,e,tAdd,tScale,(z.srcLaw j).2,Rat.mul_one]

-- Integrate a quadratic majorant of the decision against the common reference law.
theorem compareDraw (i : Fin m) (f : Sample g → Rat) (h : ∀ s, unit (f s))
    (xs : List (Fin g)) (s : Sample g) (u t : Rat) :
    u*t*draw (panel b a i) f xs s ≤
    u^2*(1+b.e^2)^(xs.count a) + (t^2/4)*draw (refPanel a m) f xs s := by
  induction xs generalizing s u with
  | nil =>
    have p := Rat.mul_nonneg (sq t)
      (Rat.mul_nonneg (h s).1 (show 0 ≤ 1-f s by have := (h s).2; grind))
    have z := sq (u-t*f s/2)
    rw [draw,draw,List.count_nil,Rat.pow_zero]
    grind
  | cons j xs ih =>
    let tail := fun r => (j,(panel b a i).record j r)::s
    let d := fun r => draw (panel b a i) f xs (tail r)
    let v := fun r => draw (refPanel a m) f xs (tail r)
    let C := u^2*(1+b.e^2)^(xs.count a)
    have hstep (r : Fin (size m)) :
        (u*t)*((panel b a i).source j r*d r) ≤
        C*(uniform m r*(ratio b a i j r)^2) + t^2/4*(uniform m r*v r) := by
      have y := Rat.mul_le_mul_of_nonneg_left (ih (tail r) (u*ratio b a i j r)) ((uniLaw m).1 r)
      rw [density]
      unfold d v C
      grind
    have w := tLe _ _ hstep
    rw [tScale,tAdd,tScale,tScale (t^2/4),ratioSecond] at w
    rw [draw,draw,List.count_cons]
    change u*t*total (fun r => (panel b a i).source j r*d r) ≤
      u^2*(1+b.e^2)^(xs.count a + if j == a then 1 else 0) +
        t^2/4*total (fun r => uniform m r*v r)
    unfold C at w
    by_cases eq : j = a
    · simp only [eq,beq_self_eq_true,ite_true,Rat.pow_succ] at w ⊢
      grind
    · simp only [beq_iff_eq,eq,ite_false,Nat.add_zero,Rat.mul_one] at w ⊢
      exact w

theorem drawRouter (z : World g 2 q) (A : Learner m g 2) (xs : List (Fin g)) (s : Sample g) :
    law (fun i => draw z (fun t => (A t).val i) xs s) := by
  induction xs generalizing s with
  | nil => exact (A s).property
  | cons j xs ih =>
    constructor
    · intro i
      dsimp only
      rw [draw]
      have l := tLe (fun _ : Fin q => 0)
        (fun r => z.source j r * draw z (fun t => (A t).val i) xs ((j,z.record j r)::s))
        (fun r => Rat.mul_nonneg ((z.srcLaw j).1 r) ((ih _).1 i))
      rw [tConst,Rat.mul_zero] at l
      exact l
    · simp only [draw]
      have v := swapOn (List.finRange m) (List.finRange q)
        (fun i r => z.source j r * draw z (fun t => (A t).val i) xs ((j,z.record j r)::s))
      refine v.trans ?_
      change total (fun r => total (fun i => z.source j r * draw z (fun t => (A t).val i)
        xs ((j,z.record j r)::s))) = 1
      simp only [tScale,(ih _).2,Rat.mul_one,(z.srcLaw j).2]

theorem lowWeight (w : Router m) (hm : 0 < m) : ∃ i, m*w.val i ≤ (1:Rat) := by
  by_cases e : ∃ i, m*w.val i ≤ (1:Rat)
  · exact e
  have h (i : Fin m) : 1 < (m:Rat)*w.val i := by
    by_cases z : (m:Rat)*w.val i ≤ 1
    · exact False.elim (e ⟨i,z⟩)
    grind
  let i : Fin m := ⟨0,hm⟩
  let u := fun j => if i = j then (m:Rat)*w.val j - 1 else 0
  have y := tLe (fun j => 1 + u j) (fun j => (m:Rat)*w.val j)
    (by intro j; have := h j; unfold u; split <;> grind)
  rw [tAdd,tConst,tScale,w.property.2] at y
  have z : total u = (m:Rat)*w.val i-1 := pickTotal i (fun j => (m:Rat)*w.val j-1)
  have := h i
  grind

theorem multSmall (n : Nat) (hm : 4 ≤ m) (small : 4*((growth b)^n-1) ≤ (m:Rat)) :
    (1+b.e^2)^n ≤ (m:Rat)/2 := by
  have x := (growthSize b).1
  have y := growthEq b
  have l : lo b * hi b ≤ 1 := by
    have := sq b.e
    unfold lo hi; grind
  have t := Rat.mul_le_mul_of_nonneg_left l (show 0 ≤ growth b-1 by grind)
  have z := sq b.e
  have u := monoPow (1+b.e^2) (growth b) (by grind) (by grind) n
  have p := Rat.natCast_le_natCast.mpr hm
  grind

theorem missedIndex (n : Nat) (A : Learner m g 2) (hm : 4 ≤ m)
    (small : 4*((growth b)^n-1) ≤ (m:Rat)) :
    ∃ i : Fin m, draw (panel b a i) (fun s => (A s).val i) (schedule g n) [] ≤ 3/4 := by
  let xs := schedule g n
  let w : Router m := ⟨_,drawRouter (refPanel a m) A xs []⟩
  obtain ⟨i,h⟩ := lowWeight w (by omega)
  refine ⟨i,?_⟩
  have l := compareDraw b a i (fun s => (A s).val i) (fun s => weightUnit (A s) i)
    (schedule g n) [] 1 (m:Rat)
  rw [times] at l
  have z := multSmall b n hm small
  have pos := Rat.natCast_pos.mpr (show 0 < m by omega)
  have u := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ (m:Rat) by grind)
  let d := draw (panel b a i) (fun s => (A s).val i) (schedule g n) []
  change 1*(m:Rat)*d ≤ (1:Rat)^2*(1+b.e^2)^n + (m:Rat)^2/4*w.val i at l
  change d ≤ 3/4
  by_cases e : d ≤ 3/4
  · exact e
  have := Rat.mul_pos pos (show 0 < d-3/4 by grind)
  grind

theorem menuGap (n : Nat) (A : Learner m g 2) (hm : 4 ≤ m)
    (small : 4*((growth b)^n-1) ≤ (m:Rat)) :
    ∃ i : Fin m, b.e/32 ≤ testRisk n (bank m) (panel b a i) A -
      risk (bank m) (panel b a i) (fixed i).val := by
  obtain ⟨i,h⟩ := missedIndex b a n A hm small
  refine ⟨i,?_⟩
  have e : (fixed i).val i = 1 := by
    change (if i = i then (1:Rat) else 0) = 1
    simp
  have v := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ b.e by have := b.pos; grind)
  unfold testRisk
  simp only [riskEq,drawLinear,e]
  unfold schedule at v
  grind

theorem fullLower (n m g : Nat) (δ : Rat) (hn : 0 < n) (hm : 2 ≤ m)
    (hg : 2 ≤ g) (hd : unit δ) :
    ∃ p : Library m 2, restricted p ∧ ∀ A : Learner m g 2,
      ∃ q : Nat, ∃ z : World g 2 q, shift z δ ∧
        (∀ a i, (z.record a i).missing = 0) ∧
        ∃ w : Router m,
          let e := testRisk n p z A - risk p z w.val
          0 ≤ e ∧ (1/2097152:Rat) * rate n m g δ ≤ e^2 := by
  by_cases h : m.log2 ≤ g.log2 ∨ rate n m g δ ≤ 2*δ^2
  · exact groupDominant n m g δ hn hm hg hd h
  have u : 1 ≤ g.log2 := (Nat.le_log2 (by omega)).mpr hg
  have v : 4 ≤ m := (Nat.le_log2 (show m ≠ 0 by omega) (k:=2)).mp (by omega)
  have hi : g.log2 ≤ m.log2 := by omega
  have r := rateCompare n g m hn hi δ
  have t : rate n g m δ = rate n m g δ := by unfold rate; rw [Nat.add_comm]
  rw [t] at r
  obtain ⟨x,small,scale⟩ := chooseBias n hn hm
  let a : Fin g := ⟨0,by omega⟩
  refine ⟨bank m,bankValid m,?_⟩
  intro A
  obtain ⟨i,l⟩ := menuGap x a n A v small
  have sh : shift (panel x a i) δ := by
    intro j
    have z (c : Rat) : max (c-c) (-(c-c)) = 0 := by grind
    simp only [panel,z,tConst,Rat.mul_zero]
    have := hd.1
    grind
  refine ⟨size m,panel x a i,sh,fun _ _ => rfl,fixed i,?_⟩
  let e := testRisk n (bank m) (panel x a i) A - risk (bank m) (panel x a i) (fixed i).val
  change x.e/32 ≤ e at l
  have := x.pos
  have y := Rat.mul_nonneg (show 0 ≤ e-x.e/32 by grind) (show 0 ≤ e+x.e/32 by grind)
  change 0 ≤ e ∧ (1/2097152:Rat)*rate n m g δ ≤ e^2
  grind
end Menus
end Boundless.Curated.CS_J_FAIR_0032

namespace Boundless.Curated.CS_J_FAIR_0032
namespace Learn
open Menus
variable {m g k q : Nat}

def bounded (x : Rat) := -1 ≤ x ∧ x ≤ 1

def dot (w : Router m) (f : Fin m → Rat) := total fun i => w.val i * f i

theorem dotConst (w : Router m) (c : Rat) : dot w (fun _ => c) = c := by
  unfold dot
  simp only [Rat.mul_comm _ c,tScale,w.property.2,Rat.mul_one]

theorem dotAdd (w : Router m) (f h : Fin m → Rat) :
    dot w (fun i => f i + h i) = dot w f + dot w h := by
  simp only [dot,Rat.mul_add,tAdd]

theorem dotScale (w : Router m) (c : Rat) (f : Fin m → Rat) :
    dot w (fun i => c*f i) = c*dot w f := by
  have e (i) : w.val i * (c*f i) = c*(w.val i*f i) := by grind
  simp only [dot,e,tScale]

theorem dotLe (w : Router m) (f h : Fin m → Rat) (a : ∀ i, f i ≤ h i) :
    dot w f ≤ dot w h :=
  tLe _ _ fun i => Rat.mul_le_mul_of_nonneg_left (a i) (w.property.1 i)

theorem dotBound (w : Router m) (f : Fin m → Rat) (h : ∀ i, bounded (f i)) :
    bounded (dot w f) := by
  have a := dotLe w (fun _ => -1) f (fun i => (h i).1)
  have b := dotLe w f (fun _ => 1) (fun i => (h i).2)
  rw [dotConst] at a b
  exact ⟨a,b⟩

theorem dotTotal (w : Router m) (f : Fin m → Fin q → Rat) :
    dot w (fun i => total (f i)) = total (fun j => dot w (fun i => f i j)) := by
  unfold dot
  simp only [← tScale]
  exact swapOn (List.finRange m) (List.finRange q) (fun i j => w.val i*f i j)

theorem dotSwap (w : Router m) (v : Router q) (f : Fin m → Fin q → Rat) :
    dot w (fun i => dot v (f i)) = dot v (fun j => dot w (fun i => f i j)) := by
  change dot w (fun i => total (fun j => v.val j * f i j)) = _
  rw [dotTotal w (fun i j => v.val j * f i j)]
  simp only [dotScale]
  rfl

theorem dotBind (w : Router m) (v : Fin m → Router q) (f : Fin q → Rat) :
    dot w (fun i => dot (v i) f) = total (fun j => dot w (fun i => (v i).val j) * f j) := by
  unfold dot
  simp only [← tScale]
  have s := swapOn (List.finRange m) (List.finRange q)
    (fun i j => w.val i*((v i).val j * f j))
  refine s.trans ?_
  change total (fun j => total (fun i => w.val i*((v i).val j*f j))) = _
  congr 1
  funext j
  rw [Rat.mul_comm _ (f j),← tScale]
  congr 1; funext i; grind

variable (p : Library m k) (b : Record k)

def empirical (u : List (Fin (k+1))) (r : Fin k) : Rat :=
  let ys := b.observed ++ u
  ((ys.filter fun y => decide (y.val ≤ r.val)).length : Rat) / ys.length

def signAt (x : Rat) : Rat := if 0 ≤ x then 1 else -1
def prices (u : List (Fin (k+1))) (s : Fin k → Rat) (i : Fin m) :=
  (k:Rat)⁻¹ * total fun r => s r * (response p i b.prompt r - empirical b u r)

theorem evaluate (w : Router m) (u : List (Fin (k+1))) (s : Fin k → Rat) :
    dot w (prices p b u s) =
      (k:Rat)⁻¹ * total (fun r => s r * deviation p w.val b u r) := by
  unfold prices
  rw [dotScale,dotTotal w (fun i r => s r * (response p i b.prompt r - empirical b u r))]
  congr 2
  funext r
  rw [dotScale]
  have e (i : Fin m) : response p i b.prompt r - empirical b u r =
      response p i b.prompt r + (-empirical b u r) := by grind
  simp only [e,dotAdd,dotConst]
  change _ * (output p w.val b.prompt r + -empirical b u r) = _
  unfold deviation empirical
  grind

theorem supporting (hk : 0 < k) (w : Router m) :
    ∃ f : Fin m → Rat, (∀ i, bounded (f i)) ∧
      dot w f = loss p w.val b ∧ ∀ v : Router m, dot v f ≤ loss p v.val b := by
  obtain ⟨j,e,_⟩ := worstGrade p w.val b hk
  let u := List.replicate b.missing j
  let s := fun r => signAt (deviation p w.val b u r)
  have kp := Rat.natCast_pos.mpr hk
  have ip := Rat.inv_pos.mpr kp
  have z : 0 ≤ (k:Rat)⁻¹ := by grind
  refine ⟨prices p b u s,?_,?_,?_⟩
  · intro i
    let t := fun r => s r * (response p i b.prompt r - empirical b u r)
    have h (r) : bounded (t r) := by
      have x := responseUnit p i b.prompt r
      have y : unit (empirical b u r) :=
        empiricalUnit (b.observed ++ u) (by simpa [u] using b.population) r
      unfold unit at x y
      unfold t s signAt bounded
      split <;> grind
    have l := Rat.mul_le_mul_of_nonneg_left (tLe (fun _ => -1) t (fun r => (h r).1)) z
    have a := Rat.mul_le_mul_of_nonneg_left (tLe t (fun _ => 1) (fun r => (h r).2)) z
    rw [tConst,← Rat.mul_assoc,Rat.inv_mul_cancel _ (by grind)] at l a
    change bounded ((k:Rat)⁻¹ * total t)
    unfold bounded; grind
  · rw [evaluate,← e,distanceSum]
    have h (r) : s r * deviation p w.val b u r = magnitude p w.val b u r := by
      unfold s signAt magnitude; split <;> grind
    simp only [h]
    rfl
  · intro v
    rw [evaluate]
    apply Rat.le_trans _ (constantBound p v.val b j)
    rw [distanceSum]
    apply Rat.mul_le_mul_of_nonneg_left _ z
    apply tLe
    intro r
    change s r * deviation p v.val b u r ≤ magnitude p v.val b u r
    unfold magnitude s signAt
    split <;> grind

noncomputable def slope (hk : 0 < k) (w : Router m) : Fin m → Rat :=
  Classical.choose (supporting p b hk w)

theorem slopeSpec (hk : 0 < k) (w : Router m) :
    (∀ i, bounded (slope p b hk w i)) ∧
    dot w (slope p b hk w) = loss p w.val b ∧
    ∀ v : Router m, dot v (slope p b hk w) ≤ loss p v.val b :=
  Classical.choose_spec (supporting p b hk w)

def combine (u : Router g) (w : Fin g → Router m) : Router m := by
  refine ⟨fun i => dot u (fun a => (w a).val i),?_,?_⟩
  · intro i
    have a := dotLe u (fun _ => 0) (fun a => (w a).val i) (fun a => (w a).property.1 i)
    rw [dotConst] at a
    exact a
  · rw [← dotTotal u (fun a => (w a).val)]
    simp only [(w _).property.2,dotConst]

theorem lossConvex (hk : 0 < k) (u : Router g) (w : Fin g → Router m) :
    loss p (combine u w).val b ≤ dot u (fun a => loss p (w a).val b) := by
  obtain ⟨f,_,e,h⟩ := supporting p b hk (combine u w)
  have a := dotLe u (fun i => dot (w i) f) (fun i => loss p (w i).val b) (fun i => h (w i))
  rw [dotBind] at a
  rw [← e]
  exact a

noncomputable def gradient (hk : 0 < k) (w : Router m) (u : Router g)
    (batch : Fin g → Record k) (i : Fin m) :=
  dot u (fun a => slope p (batch a) hk w i)

theorem batchSupport (hk : 0 < k) (w : Router m) (u : Router g)
    (batch : Fin g → Record k) :
    (∀ i, bounded (gradient p hk w u batch i)) ∧
    dot w (gradient p hk w u batch) = dot u (fun a => loss p w.val (batch a)) ∧
    ∀ v : Router m, dot v (gradient p hk w u batch) ≤
      dot u (fun a => loss p v.val (batch a)) := by
  have e (v : Router m) : dot v (gradient p hk w u batch) =
      dot u (fun a => dot v (slope p (batch a) hk w)) :=
    dotSwap v u (fun i a => slope p (batch a) hk w i)
  refine ⟨fun i => dotBound u _ (fun a => (slopeSpec p (batch a) hk w).1 i),?_,?_⟩
  · rw [e]
    congr 1; funext a; exact (slopeSpec p (batch a) hk w).2.1
  · intro v; rw [e]
    exact dotLe u _ _ (fun a => (slopeSpec p (batch a) hk w).2.2 v)
end Learn
end Boundless.Curated.CS_J_FAIR_0032

namespace Boundless.Curated.CS_J_FAIR_0032.Learn
open Groups Menus

-- A rational power potential gives a finite-horizon experts guarantee.
theorem quadraticPower (n : Nat) (x : Rat) (lo : -1 ≤ x) (hi : (n:Rat)*x ≤ 1) :
    (1+x)^n ≤ 1 + (n:Rat)*x + ((n:Rat)*x)^2 := by
  induction n with
  | zero => simp [Rat.pow_zero]; grind
  | succ n ih =>
    rw [Rat.natCast_add] at hi
    have h : (n:Rat)*x ≤ 1 := by
      by_cases a : 0 ≤ x
      · grind
      have := Rat.mul_nonneg (show (0:Rat) ≤ n by grind) (show 0 ≤ -x by grind)
      grind
    have a := Rat.mul_le_mul_of_nonneg_right (ih h) (show 0 ≤ 1+x by grind)
    have b := Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat) ≤ n by grind) (sq x))
      (show 0 ≤ 1-(n:Rat)*x by grind)
    have := sq x
    rw [Rat.pow_succ,Rat.natCast_add]
    grind

theorem powProduct (a b : Rat) (n : Nat) : (a*b)^n = a^n*b^n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Rat.pow_succ,ih,Rat.pow_succ a n,Rat.pow_succ b n]
    grind

theorem powerStep (d : Nat) (y x η z : Rat) (hy : 1/2 ≤ y)
    (gain : -2 ≤ z ∧ z ≤ 2) (small : 0 < η ∧ η ≤ 1/32)
    (step : ((d+1:Nat):Rat)*x = η*z - 18*η^2) :
    (y+x)^(d+1) ≤ y^(d+1) + η*(y^d*z) := by
  let N : Rat := ((d+1:Nat):Rat)
  let D := η*z - 18*η^2
  have bound : -3*η ≤ D ∧ D ≤ 3*η := by
    have := Rat.mul_le_mul_of_nonneg_left small.2 (show 0 ≤ η by grind)
    have := Rat.mul_le_mul_of_nonneg_left gain.1 (show 0 ≤ η by grind)
    have := Rat.mul_le_mul_of_nonneg_left gain.2 (show 0 ≤ η by grind)
    have := sq η
    unfold D; grind
  have ny : 1 ≤ N := by unfold N; rw [Rat.natCast_add]; grind
  let r := x/y
  have eq : r*y = x := Rat.div_mul_cancel (by grind)
  have u : N*r*y = D := by rw [Rat.mul_assoc,eq]; exact step
  have a : -1 ≤ r := by
    by_cases h : -1 ≤ r
    · exact h
    have e := Rat.mul_le_mul_of_nonneg_left (show r ≤ -1 by grind) (show 0 ≤ N by grind)
    have f := Rat.mul_le_mul_of_nonneg_right e (show 0 ≤ y by grind)
    have := Rat.mul_le_mul_of_nonneg_right ny (show 0 ≤ y by grind)
    grind
  have b : N*r ≤ 1 := by
    by_cases h : N*r ≤ 1
    · exact h
    have := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ N*r by grind) (show 0 ≤ y by grind)
    grind
  have c : D^2 ≤ 9*η^2 := by
    have := Rat.mul_nonneg (show 0 ≤ 3*η-D by grind) (show 0 ≤ 3*η+D by grind)
    grind
  have t : y*(N*r)^2 ≤ 18*η^2 := by
    have v := Rat.mul_le_mul_of_nonneg_right hy
      (Rat.mul_nonneg (show 0 ≤ y by grind) (sq (N*r)))
    rw [show y*(y*(N*r)^2) = (N*r*y)^2 by grind, u] at v
    have aux (A B C : Rat) (l : 1/2*A ≤ B) (t : B ≤ 9*C) : A ≤ 18*C := by grind
    exact aux _ _ _ v c
  have f := Rat.mul_le_mul_of_nonneg_left (quadraticPower (d+1) r a b) (show 0 ≤ y by grind)
  have h : y*(1+r)^(d+1) ≤ y + η*z := by
    change y*(1+r)^(d+1) ≤ y*(1+N*r+(N*r)^2) at f
    unfold D at u
    grind
  have pos : 0 < y^d := Rat.pow_pos (by grind)
  have h' := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ y^d by grind)
  rw [show y+x=y*(1+r) by grind,powProduct,Rat.pow_succ y d]
  grind

variable {m : Nat}
abbrev Vec (m : Nat) := Fin m → Rat
def base (d : Nat) (s : Vec m) (i : Fin m) := 1+s i/((d+1:Nat):Rat)
def mass (d : Nat) (s : Vec m) (i : Fin m) := (base d s i)^d
def cert (d t : Nat) (s : Vec m) :=
  (∀ i, -(t:Rat)/2 ≤ s i) ∧ total (fun i => (base d s i)^(d+1)) ≤ (m:Rat)

theorem initCert (d : Nat) : cert d 0 (fun _ : Fin m => 0) := by
  constructor
  · intro; grind
  · have one (n : Nat) : (1:Rat)^n = 1 := by
      induction n with
      | zero => exact Rat.pow_zero _
      | succ n ih => rw [Rat.pow_succ,ih,Rat.mul_one]
    have e (i : Fin m) : base d (fun _ => 0) i = 1 := by unfold base; grind
    simp only [e,one,tConst,Rat.mul_one]; exact Rat.le_refl

theorem level (d t : Nat) (s : Vec m) (h : cert d t s) (ht : t ≤ d+1) (i : Fin m) :
    1/2 ≤ base d s i := by
  have N := Rat.natCast_pos.mpr (show 0 < d+1 by omega)
  have a := Rat.natCast_le_natCast.mpr ht
  have b := h.1 i
  have c := Rat.div_mul_cancel (a:=s i) (show ((d+1:Nat):Rat) ≠ 0 by grind)
  unfold base
  by_cases e : 1/2 ≤ 1 + s i/((d+1:Nat):Rat)
  · exact e
  have := Rat.mul_pos (show 0 < 1/2-(1+s i/((d+1:Nat):Rat)) by grind) N
  grind

theorem coordLe (f : Vec m) (h : ∀ i, 0 ≤ f i) (i : Fin m) : f i ≤ total f := by
  rw [← pickTotal i f]
  apply tLe
  intro j; split <;> have := h j <;> grind

def decision (hm : 0 < m) (d : Nat) (s : Vec m) : Router m :=
  let w := mass d s
  if h : (∀ i, 0 ≤ w i) ∧ 0 < total w then
    ⟨fun i => (total w)⁻¹*w i,fun i => Rat.mul_nonneg
      (show 0 ≤ (total w)⁻¹ by have := Rat.inv_pos.mpr h.2; grind) (h.1 i),
      by rw [tScale,Rat.inv_mul_cancel _ (by have := h.2; grind)]⟩
  else fixed ⟨0,hm⟩

theorem centered (hm : 0 < m) (d t : Nat) (s z : Vec m)
    (h : cert d t s) (ht : t ≤ d+1) :
    total (fun i => mass d s i * (z i - dot (decision hm d s) z)) = 0 := by
  let w := mass d s
  have hp (i) : 0 < w i := Rat.pow_pos (by have := level d t s h ht i; grind)
  have hn (i) : 0 ≤ w i := by have := hp i; grind
  have u := coordLe w hn ⟨0,hm⟩
  have pt : 0 < total w := by have := hp ⟨0,hm⟩; grind
  have e (i) : (decision hm d s).val i = (total w)⁻¹*w i := by
    have c : (∀ i, 0 ≤ mass d s i) ∧ 0 < total (mass d s) := ⟨hn,pt⟩
    simp [decision,c,w]
  have a : total w * dot (decision hm d s) z = total (fun i => w i*z i) := by
    unfold dot
    rw [← tScale]
    congr 1; funext i
    rw [e,← Rat.mul_assoc,← Rat.mul_assoc,Rat.mul_inv_cancel _ (by grind),Rat.one_mul]
  let c := dot (decision hm d s) z
  have b (i) : mass d s i * (z i-c) = w i*z i + (-c)*w i := by unfold w; grind
  change total (fun i => mass d s i * (z i-c)) = 0
  simp only [b,tAdd,tScale]
  unfold c
  grind

def update (hm : 0 < m) (d : Nat) (η : Rat) (s z : Vec m) : Vec m :=
  fun i => s i + (η*(z i - dot (decision hm d s) z) - 18*η^2)

theorem maintain (hm : 0 < m) (d t : Nat) (η : Rat) (s z : Vec m)
    (h : cert d t s) (ht : t ≤ d+1) (small : 0 < η ∧ η ≤ 1/32)
    (hz : ∀ i, bounded (z i)) : cert d (t+1) (update hm d η s z) := by
  let u := fun i => z i - dot (decision hm d s) z
  have hu (i) : -2 ≤ u i ∧ u i ≤ 2 := by
    have a := dotBound (decision hm d s) z hz
    have b := hz i
    unfold bounded at a b
    unfold u; grind
  constructor
  · intro i
    have := Rat.mul_le_mul_of_nonneg_left (hu i).1 (show 0 ≤ η by grind)
    have := Rat.mul_le_mul_of_nonneg_left small.2 (show 0 ≤ η by grind)
    have := h.1 i
    change -((t+1:Nat):Rat)/2 ≤ s i + (η*u i - 18*η^2)
    rw [Rat.natCast_add]
    grind
  have pt (i) : (base d (update hm d η s z) i)^(d+1) ≤
      (base d s i)^(d+1) + η*(mass d s i*u i) := by
    let x := (η*u i-18*η^2)/((d+1:Nat):Rat)
    have e : base d (update hm d η s z) i = base d s i + x := by
      unfold base update x u
      simp only [Rat.div_def]; grind
    rw [e]
    apply powerStep d _ _ _ _ (level d t s h ht i) (hu i) small
    have := Rat.natCast_pos.mpr (show 0 < d+1 by omega)
    unfold x
    rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]
  have v := tLe _ _ pt
  have a : total (fun i => mass d s i*u i) = 0 := centered hm d t s z h ht
  rw [tAdd,tScale,a,Rat.mul_zero,Rat.add_zero] at v
  exact Rat.le_trans v h.2

theorem bernoulli (x : Rat) (hx : 0 ≤ x) (n : Nat) : 1 + (n:Rat)*x ≤ (1+x)^n := by
  induction n with
  | zero => rw [Rat.pow_zero]; grind
  | succ n ih =>
    have := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by grind)
    have := Rat.mul_nonneg (show (0:Rat) ≤ n by grind) (sq x)
    rw [Rat.pow_succ,Rat.natCast_add]
    grind

def degree (n m : Nat) := (n+1)*(m.log2+1)-1
theorem degEq (n m : Nat) : degree n m + 1 = (n+1)*(m.log2+1) := by
  have := Nat.mul_pos (show 0 < n+1 by omega) (show 0 < m.log2+1 by omega)
  unfold degree; omega
theorem degLarge (n m : Nat) : n ≤ degree n m + 1 := by
  rw [degEq,Nat.mul_add]; omega

theorem cap (n : Nat) (s : Vec m) (h : cert (degree n m) n s) (i : Fin m) :
    s i ≤ ((m.log2+1:Nat):Rat) := by
  let d := degree n m
  have p (j) : 0 < base d s j := by have := level d n s h (degLarge n m) j; grind
  have a := coordLe (fun j => (base d s j)^(d+1)) (fun j => by
    have : 0 < (base d s j)^(d+1) := Rat.pow_pos (p j)
    grind) i
  have b := Rat.le_trans a h.2
  by_cases c : s i ≤ ((m.log2+1:Nat):Rat)
  · exact c
  let x := s i / ((d+1:Nat):Rat)
  have l := Rat.natCast_pos.mpr (show 0 < m.log2+1 by omega)
  have v := Rat.natCast_pos.mpr (show 0 < d+1 by omega)
  have xp : 0 ≤ x := by
    unfold x; rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (by have := Rat.inv_pos.mpr v; grind)
  have e : x*((d+1:Nat):Rat) = s i := Rat.div_mul_cancel (by grind)
  rw [show d+1 = (n+1)*(m.log2+1) from degEq n m,Rat.natCast_mul] at e
  have y : 1 ≤ ((n+1:Nat):Rat)*x := by
    by_cases r : 1 ≤ ((n+1:Nat):Rat)*x
    · exact r
    have := Rat.mul_le_mul_of_nonneg_right (show ((n+1:Nat):Rat)*x ≤ 1 by grind)
      (show (0:Rat) ≤ ((m.log2+1:Nat):Rat) by grind)
    grind
  have u := bernoulli x xp (n+1)
  have q := monoPow 2 ((1+x)^(n+1)) (by grind) (by grind) (m.log2+1)
  rw [show d+1 = (n+1)*(m.log2+1) from degEq n m,expProd] at b
  have r := Rat.le_trans q b
  have z := (Nat.log2_lt (show m ≠ 0 by have := i.isLt; omega) (k:=m.log2+1)).mp (by omega)
  have w := Rat.natCast_lt_natCast.mpr z
  rw [Rat.natCast_pow] at w
  grind

/-- Gains are stored newest first. The decision for a round sees only the tail. -/
def state (hm : 0 < m) (d : Nat) (η : Rat) : List (Vec m) → Vec m
  | [] => fun _ => 0
  | z::zs => update hm d η (state hm d η zs) z

def play (hm : 0 < m) (d : Nat) (η : Rat) (zs : List (Vec m)) :=
  decision hm d (state hm d η zs)

def received (hm : 0 < m) (d : Nat) (η : Rat) : List (Vec m) → Rat
  | [] => 0
  | z::zs => dot (play hm d η zs) z + received hm d η zs

def actual (v : Router m) (zs : List (Vec m)) := sumOn zs (fun z => dot v z)

theorem stateCert (hm : 0 < m) (d : Nat) (η : Rat) (zs : List (Vec m))
    (ht : zs.length ≤ d+1) (small : 0 < η ∧ η ≤ 1/32)
    (hz : ∀ z ∈ zs, ∀ i, bounded (z i)) :
    cert d zs.length (state hm d η zs) := by
  induction zs with
  | nil => exact initCert d
  | cons z zs ih =>
    have h : zs.length ≤ d+1 := by simp only [List.length_cons] at ht; omega
    exact maintain hm d zs.length η _ z (ih h (fun v hv => hz v (List.mem_cons_of_mem _ hv)))
      h small (hz z (by simp))

theorem account (hm : 0 < m) (d : Nat) (η : Rat) (zs : List (Vec m)) (v : Router m) :
    dot v (state hm d η zs) = η*(actual v zs - received hm d η zs) -
      18*(zs.length:Rat)*η^2 := by
  induction zs with
  | nil => simp [state,dotConst,actual,sumOn,received]; grind
  | cons z zs ih =>
    have a : actual v (z::zs) = dot v z + actual v zs := by simp [actual,sumOn]
    rw [state,received,a,List.length_cons,Rat.natCast_add]
    have e : update hm d η (state hm d η zs) z =
        fun i => state hm d η zs i + (η*z i + (-(η*dot (play hm d η zs) z) - 18*η^2)) := by
      funext i; unfold update play; grind
    rw [e,dotAdd,dotAdd,dotScale,dotConst,ih]
    grind

theorem regret (hm : 0 < m) (n : Nat) (η : Rat) (zs : List (Vec m)) (v : Router m)
    (len : zs.length = n) (small : 0 < η ∧ η ≤ 1/32)
    (hz : ∀ z ∈ zs, ∀ i, bounded (z i)) :
    η*(actual v zs - received hm (degree n m) η zs) ≤
      ((m.log2+1:Nat):Rat) + 18*(n:Rat)*η^2 := by
  subst n
  have c := stateCert hm _ η zs (degLarge zs.length m) small hz
  have a := dotLe v _ _ (cap zs.length _ c)
  rw [dotConst,account] at a
  grind
end Boundless.Curated.CS_J_FAIR_0032.Learn

namespace Boundless.Curated.CS_J_FAIR_0032.Learn
open Menus Groups
variable {m g k q : Nat}

def blend (t : Nat) (v w : Router m) : Router m := by
  let a := (t:Rat)+1
  have pos : 0 < a := by unfold a; grind
  have ip := Rat.inv_pos.mpr pos
  refine ⟨fun i => a⁻¹*((t:Rat)*v.val i+w.val i),?_,?_⟩
  · intro i
    have := Rat.mul_nonneg (show (0:Rat) ≤ t by grind) (v.property.1 i)
    have := w.property.1 i
    exact Rat.mul_nonneg (by grind) (by grind)
  · rw [tScale,tAdd,tScale,v.property.2,w.property.2,Rat.mul_one]
    exact Rat.inv_mul_cancel _ (by grind)

theorem blendDot (t : Nat) (v w : Router m) (f : Vec m) :
    ((t:Rat)+1)*dot (blend t v w) f = (t:Rat)*dot v f + dot w f := by
  let a := (t:Rat)+1
  have pos : 0 < a := by unfold a; grind
  have e (i) : a*((blend t v w).val i*f i) = (t:Rat)*(v.val i*f i)+w.val i*f i := by
    change a*(a⁻¹*((t:Rat)*v.val i+w.val i)*f i) = _
    rw [← Rat.mul_assoc,← Rat.mul_assoc,Rat.mul_inv_cancel _ (by grind)]
    grind
  change a*total _ = _
  rw [← tScale]
  simp only [e,tAdd,tScale,dot]

theorem blendLoss (p : Library m k) (hk : 0 < k) (b : Record k) (t : Nat) (v w : Router m) :
    ((t:Rat)+1)*loss p (blend t v w).val b ≤ (t:Rat)*loss p v.val b + loss p w.val b := by
  obtain ⟨f,_,e,h⟩ := supporting p b hk (blend t v w)
  rw [← e,blendDot]
  have := Rat.mul_le_mul_of_nonneg_left (h v) (show (0:Rat) ≤ t by grind)
  have := h w
  grind

theorem dotUnit (v : Router m) (f : Vec m) (h : ∀ i, unit (f i)) : unit (dot v f) := by
  have a := dotLe v (fun _ => 0) f (fun i => (h i).1)
  have b := dotLe v f (fun _ => 1) (fun i => (h i).2)
  rw [dotConst] at a b
  exact ⟨a,b⟩

def truth (p : Library m k) (z : World g k q) (w : Router m) (i : Fin g) :=
  dot ⟨z.source i,z.srcLaw i⟩ (fun j => loss p w.val (z.record i j))

theorem truthUnit (p : Library m k) (hk : 0 < k) (z : World g k q) (w : Router m) (i : Fin g) :
    unit (truth p z w i) := dotUnit _ _ (fun _ => lossUnit _ _ _ w.property hk)

theorem blendTruth (p : Library m k) (hk : 0 < k) (z : World g k q)
    (t : Nat) (v w : Router m) (i : Fin g) :
    ((t:Rat)+1)*truth p z (blend t v w) i ≤ (t:Rat)*truth p z v i + truth p z w i := by
  have h := dotLe (⟨z.source i,z.srcLaw i⟩ : Router q) _ _
    (fun j => blendLoss p hk (z.record i j) t v w)
  rw [dotScale,dotAdd,dotScale] at h
  exact h

theorem updateDot (hm : 0 < m) (d : Nat) (η : Rat) (s z : Vec m) (v : Router m) :
    dot v (update hm d η s z) =
      dot v s + (η*(dot v z - dot (decision hm d s) z) - 18*η^2) := by
  have e : update hm d η s z =
      fun i => s i + (η*z i + (-(η*dot (decision hm d s) z)-18*η^2)) := by
    funext i; unfold update; grind
  rw [e,dotAdd,dotAdd,dotScale,dotConst]
  grind

structure Config (m g k : Nat) where
  p : Library m k
  hm : 0 < m
  hg : 0 < g
  hk : 0 < k
  n : Nat
  η : Rat
  small : 0 < η ∧ η ≤ 1/32

abbrev Batch (g k : Nat) := Fin g → Record k
abbrev Rows (g k : Nat) := Fin g → List (Record k)
def top (r : Rows g k) : Batch g k := fun a =>
  (r a).headD ⟨[],[],1,by simp⟩
def rest (r : Rows g k) : Rows g k := fun a => (r a).tail

structure Player (m g : Nat) where
  x : Vec m
  y : Vec g
  avg : Router m

variable (C : Config m g k)

def policy (s : Player m g) := decision C.hm (degree C.n m) s.x
def adversary (s : Player m g) := decision C.hg (degree C.n g) s.y
def obsLoss (w : Router m) (b : Batch g k) : Vec g := fun i => loss C.p w.val (b i)
noncomputable def gain (s : Player m g) (b : Batch g k) : Vec m :=
  fun i => (-1)*gradient C.p C.hk (policy C s) (adversary C s) b i

noncomputable def advance (t : Nat) (s : Player m g) (b : Batch g k) : Player m g :=
  ⟨update C.hm (degree C.n m) C.η s.x (gain C s b),
   update C.hg (degree C.n g) C.η s.y (obsLoss C (policy C s) b),
   blend t s.avg (policy C s)⟩

noncomputable def fit : Nat → Rows g k → Player m g
  | 0,_ => ⟨fun _ => 0,fun _ => 0,fixed ⟨0,C.hm⟩⟩
  | t+1,r => advance C t (fit t (rest r)) (top r)

variable (z : World g k q)

def noise (s : Player m g) (b : Batch g k) : Vec g :=
  fun i => truth C.p z (policy C s) i - obsLoss C (policy C s) b i

-- This auxiliary score uses the true source law only in the analysis.
noncomputable def ghost : Nat → Rows g k → Vec g
  | 0,_ => fun _ => 0
  | t+1,r => update C.hg (degree C.n g) C.η (ghost t (rest r))
      (noise C z (fit C t (rest r)) (top r))

def adjustment (v : Router m) (s : Player m g) (h : Vec g) (b : Batch g k) :=
  dot (adversary C s) (obsLoss C v b) +
    dot (decision C.hg (degree C.n g) h) (noise C z s b)

noncomputable def bill (v : Router m) : Nat → Rows g k → Rat
  | 0,_ => 0
  | t+1,r => bill v t (rest r) +
      adjustment C z v (fit C t (rest r)) (ghost C z t (rest r)) (top r)

theorem advanceScore (s : Player m g) (b : Batch g k) (h : Vec g)
    (v : Router m) (i : Fin g) (t : Nat) :
    C.η * (truth C.p z (policy C s) i - adjustment C z v s h b) ≤
      dot v (advance C t s b).x - dot v s.x + ((advance C t s b).y i - s.y i) +
      (update C.hg (degree C.n g) C.η h (noise C z s b) i - h i) + 54*C.η^2 := by
  have a := batchSupport C.p C.hk (policy C s) (adversary C s) b
  have eq : dot (policy C s) (gain C s b) =
      (-1)*dot (adversary C s) (obsLoss C (policy C s) b) := by
    unfold gain
    rw [dotScale,a.2.1]; rfl
  have l : (-1)*dot v (gain C s b) ≤ dot (adversary C s) (obsLoss C v b) := by
    unfold gain
    rw [dotScale]
    have u := a.2.2 v
    unfold obsLoss
    grind
  have u := Rat.mul_le_mul_of_nonneg_left l (show 0 ≤ C.η by have := C.small; grind)
  simp only [advance,updateDot]
  unfold policy adversary at eq u
  unfold adjustment policy adversary
  simp only [update]
  have r : noise C z s b i =
      truth C.p z (policy C s) i - obsLoss C (policy C s) b i := rfl
  unfold policy at r
  rw [eq,r]
  grind

theorem trajectory (v : Router m) (i : Fin g) (t : Nat) (r : Rows g k) :
    C.η * ((t:Rat)*truth C.p z (fit C t r).avg i - bill C z v t r) ≤
      dot v (fit C t r).x + (fit C t r).y i + ghost C z t r i + 54*(t:Rat)*C.η^2 := by
  induction t generalizing r with
  | zero => simp only [fit,bill,ghost,dotConst]; grind
  | succ t ih =>
    have a := ih (rest r)
    have b := advanceScore C z (fit C t (rest r)) (top r) (ghost C z t (rest r)) v i t
    have l := Rat.mul_le_mul_of_nonneg_left
      (blendTruth C.p C.hk z t (fit C t (rest r)).avg (policy C (fit C t (rest r))) i)
      (show 0 ≤ C.η by have := C.small; grind)
    rw [fit,bill,ghost,Rat.natCast_add]
    have eq (s : Player m g) (b : Batch g k) :
        (advance C t s b).avg = blend t s.avg (policy C s) := rfl
    rw [eq]
    grind

theorem certificates (t : Nat) (r : Rows g k) (hn : t ≤ C.n) :
    cert (degree C.n m) t (fit C t r).x ∧ cert (degree C.n g) t (fit C t r).y ∧
    cert (degree C.n g) t (ghost C z t r) := by
  induction t generalizing r with
  | zero => exact ⟨initCert _,initCert _,initCert _⟩
  | succ t ih =>
    obtain ⟨x,y,h⟩ := ih (rest r) (by omega)
    have d (l : Nat) : t ≤ degree C.n l + 1 := by have := degLarge C.n l; omega
    let s := fit C t (rest r)
    have a (i) : unit (obsLoss C (policy C s) (top r) i) :=
      lossUnit C.p _ _ (policy C s).property C.hk
    have u (i) : bounded (gain C s (top r) i) := by
      have l := (batchSupport C.p C.hk (policy C s) (adversary C s) (top r)).1 i
      unfold bounded at l
      unfold gain bounded
      grind
    have w (i) : bounded (obsLoss C (policy C s) (top r) i) := by
      have := a i
      unfold unit at this
      unfold bounded; grind
    have j (i) : bounded (noise C z s (top r) i) := by
      have l := truthUnit C.p C.hk z (policy C s) i
      have b := a i
      unfold unit at l b
      unfold noise bounded; grind
    exact ⟨maintain C.hm _ _ _ _ _ x (d _) C.small u,
      maintain C.hg _ _ _ _ _ y (d _) C.small w,maintain C.hg _ _ _ _ _ h (d _) C.small j⟩

def budget := ((m.log2+1:Nat):Rat) + 2*((g.log2+1:Nat):Rat) + 54*(C.n:Rat)*C.η^2

theorem perGroup (v : Router m) (r : Rows g k) (i : Fin g) :
    C.η*((C.n:Rat)*truth C.p z (fit C C.n r).avg i - bill C z v C.n r) ≤ budget C := by
  obtain ⟨x,y,h⟩ := certificates C z C.n r (Nat.le_refl _)
  have a := dotLe v _ _ (cap C.n _ x)
  rw [dotConst] at a
  have b := cap C.n _ y i
  have c := cap C.n _ h i
  have := trajectory C z v i C.n r
  unfold budget
  grind

theorem truthMax (p : Library m k) (hk : 0 < k) (w : Router m) (hg : 0 < g) :
    ∃ i, trainingRisk p z w.val = truth p z w i := by
  let xs := (List.finRange g).map (truth p z w)
  rcases peakAttained xs 0 with a | a
  · let i : Fin g := ⟨0,hg⟩
    have b := (truthUnit p hk z w i).1
    have c := (foldBound xs 0).2 _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    refine ⟨i,?_⟩
    change xs.foldl max 0 = truth p z w i
    grind
  · obtain ⟨i,_,h⟩ := List.mem_map.mp a
    exact ⟨i,h.symm⟩

def pool : Data g k → Rows g k
  | [] => fun _ => []
  | (i,b)::s => fun j => if j = i then b :: pool s j else pool s j

noncomputable def learner : Learner m g k := fun s => (fit C C.n (pool s)).avg

theorem pathwise (v : Router m) (s : Data g k) :
    C.η*((C.n:Rat)*trainingRisk C.p z (learner C s).val - bill C z v C.n (pool s)) ≤ budget C := by
  obtain ⟨i,e⟩ := truthMax z C.p C.hk (learner C s) C.hg
  rw [e]
  exact perGroup C z v (pool s) i

theorem drawPlus (f h : Data g k → Rat) (xs : List (Fin g)) (s : Data g k) :
    draw z (fun t => f t + h t) xs s = draw z f xs s + draw z h xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => rw [draw,draw,draw]; simp only [ih,Rat.mul_add,tAdd]

theorem drawTimes (c : Rat) (f : Data g k → Rat) (xs : List (Fin g)) (s : Data g k) :
    draw z (fun t => c*f t) xs s = c*draw z f xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [draw,draw,← tScale c]
    congr 1; funext i; rw [ih]; grind

theorem drawValue (c : Rat) (xs : List (Fin g)) (s : Data g k) :
    draw z (fun _ => c) xs s = c := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [draw]
    simp only [ih,Rat.mul_comm _ c,tScale,(z.srcLaw a).2,Rat.mul_one]

theorem drawDot (w : Router m) (f : Data g k → Vec m) (xs : List (Fin g)) (s : Data g k) :
    draw z (fun t => dot w (f t)) xs s = dot w (fun i => draw z (fun t => f t i) xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [draw,ih]
    exact dotSwap (⟨z.source a,z.srcLaw a⟩ : Router q) w
      (fun j i => draw z (fun t => f t i) xs ((a,z.record a j)::s))

theorem drawMono (f h : Data g k → Rat) (a : ∀ t, f t ≤ h t)
    (xs : List (Fin g)) (s : Data g k) : draw z f xs s ≤ draw z h xs s := by
  have u := drawTransfer z f h 0 (by intro t; have := a t; grind) xs s
  rw [Rat.add_zero] at u; exact u

theorem drawJoin (f : Data g k → Rat) (xs ys : List (Fin g)) (s : Data g k) :
    draw z f (xs ++ ys) s = draw z (fun t => draw z f ys t) xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,draw,ih]

theorem drawPool (f : Rows g k → Rat) (xs : List (Fin g)) (s t : Data g k) (h : pool s = pool t) :
    draw z (fun r => f (pool r)) xs s = draw z (fun r => f (pool r)) xs t := by
  induction xs generalizing s t with
  | nil => simp only [draw,h]
  | cons a xs ih =>
    rw [draw,draw]
    congr 1; funext i
    rw [ih ((a,z.record a i)::s) ((a,z.record a i)::t) (by simp only [pool,h])]

theorem permute (f : Rows g k → Rat) (xs ys : List (Fin g)) (p : xs.Perm ys) (s : Data g k) :
    draw z (fun r => f (pool r)) xs s = draw z (fun r => f (pool r)) ys s := by
  induction p generalizing s with
  | nil => rfl
  | cons a _ ih => simp only [draw,ih]
  | trans _ _ ih jh => rw [ih,jh]
  | swap i j xs =>
    by_cases e : i = j
    · subst j; rfl
    simp only [draw]
    refine (dotSwap (⟨z.source j,z.srcLaw j⟩ : Router q) (⟨z.source i,z.srcLaw i⟩ : Router q)
      (fun u v => draw z (fun r => f (pool r)) xs ((i,z.record i v)::(j,z.record j u)::s))).trans ?_
    simp only [dot]
    congr 1; funext v
    congr 1
    congr 1; funext u
    congr 1
    apply drawPool
    funext a
    simp only [pool]
    split <;> split <;> grind

theorem scheduleStep (t : Nat) : (schedule g (t+1)).Perm (schedule g t ++ List.finRange g) := by
  apply List.perm_iff_count.mpr
  intro a
  have h := times 1 a
  simp [schedule] at h
  rw [List.count_append,times,times,h]

theorem discard (f : Rows g k → Data g k → Rat) (xs : List (Fin g)) (r : Rows g k)
    (s : Data g k) (nd : xs.Nodup)
    (inv : ∀ i, (if i ∈ xs then pool s i else (pool s i).tail) = r i) :
    draw z (fun t => f (rest (pool t)) t) xs s = draw z (f r) xs s := by
  induction xs generalizing s with
  | nil =>
    have h : rest (pool s) = r := by funext i; simpa [rest] using inv i
    rw [draw,draw,h]
  | cons a xs ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    rw [draw,draw]
    congr 1; funext j
    congr 1
    apply ih _ nd
    intro i
    by_cases e : i = a
    · subst i; simpa [pool,na] using inv a
    · simpa [pool,e] using inv i

theorem topLaw (w : Router m) (i : Fin g) (xs : List (Fin g)) (s : Data g k) :
    draw z (fun t => obsLoss C w (top (pool t)) i) xs s =
      if i ∈ xs then truth C.p z w i else obsLoss C w (top (pool s)) i := by
  induction xs generalizing s with
  | nil => simp [draw]
  | cons a xs ih =>
    rw [draw]
    simp only [ih]
    by_cases u : i ∈ xs
    · simp only [List.mem_cons,u,or_true,ite_true,Rat.mul_comm _ (truth C.p z w i),tScale,
        (z.srcLaw a).2,Rat.mul_one]
    by_cases v : i = a
    · subst a
      simp only [u,ite_false,List.mem_cons,ite_true,true_or,obsLoss,top,pool,List.headD_cons]
      rfl
    · have e (j : Fin q) : obsLoss C w (top (pool ((a,z.record a j)::s))) i =
          obsLoss C w (top (pool s)) i := by simp [obsLoss,top,pool,v]
      simp only [u,v,List.mem_cons,ite_false,or_false,e,
        Rat.mul_comm _ (obsLoss C w (top (pool s)) i),tScale,(z.srcLaw a).2,Rat.mul_one]

theorem fresh (v : Router m) (p : Player m g) (h : Vec g) (s : Data g k) :
    draw z (fun t => adjustment C z v p h (top (pool t))) (List.finRange g) s =
      dot (adversary C p) (truth C.p z v) := by
  unfold adjustment
  rw [drawPlus,drawDot,drawDot]
  have u (i : Fin g) : draw z (fun t => noise C z p (top (pool t)) i) (List.finRange g) s = 0 := by
    have e (t : Data g k) : noise C z p (top (pool t)) i =
        truth C.p z (policy C p) i + (-1)*obsLoss C (policy C p) (top (pool t)) i := by
      unfold noise; grind
    simp only [e,drawPlus,drawTimes,drawValue,topLaw,List.mem_finRange,ite_true]
    grind
  simp only [u,topLaw,List.mem_finRange,ite_true,dotConst,Rat.add_zero]

theorem batchBill (v : Router m) (t : Nat) (s : Data g k) :
    draw z (fun u => bill C z v (t+1) (pool u)) (List.finRange g) s ≤
    bill C z v t (pool s) + trainingRisk C.p z v.val := by
  let f := fun (r : Rows g k) (u : Data g k) => bill C z v t r +
    adjustment C z v (fit C t r) (ghost C z t r) (top (pool u))
  change draw z (fun u => f (rest (pool u)) u) (List.finRange g) s ≤ _
  rw [discard z f _ (pool s) s (List.nodup_finRange g) (by intro i; simp)]
  unfold f
  rw [drawPlus,drawValue,fresh]
  have b (i : Fin g) : truth C.p z v i ≤ trainingRisk C.p z v.val :=
    (foldBound ((List.finRange g).map (truth C.p z v)) 0).2 _
      (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  have h := dotLe (adversary C (fit C t (pool s))) _ _ b
  rw [dotConst] at h
  grind

theorem billMean (v : Router m) (t : Nat) :
    draw z (fun u => bill C z v t (pool u)) (schedule g t) [] ≤
      (t:Rat)*trainingRisk C.p z v.val := by
  induction t with
  | zero =>
    simp only [bill,drawValue]; grind
  | succ t ih =>
    rw [permute z (bill C z v (t+1)) _ _ (scheduleStep t),drawJoin]
    have u := drawMono z _ _ (batchBill C z v t) (schedule g t) []
    rw [drawPlus,drawValue] at u
    rw [Rat.natCast_add]
    grind

theorem sourceUpper (v : Router m) :
    C.η * ((C.n:Rat)*(sourceTest C.n C.p z (learner C) - trainingRisk C.p z v.val)) ≤
      budget C := by
  have h (s : Data g k) :
      C.η*((C.n:Rat)*trainingRisk C.p z (learner C s).val + (-1)*bill C z v C.n (pool s))
      ≤ budget C := by have := pathwise C z v s; grind
  have a := drawMono z _ (fun _ => budget C) h (schedule g C.n) []
  rw [drawTimes,drawPlus,drawTimes,drawTimes _ (-1),drawValue] at a
  have b := Rat.mul_le_mul_of_nonneg_left (billMean C z v C.n)
    (show 0 ≤ C.η by have := C.small; grind)
  change C.η * ((C.n:Rat)*sourceTest C.n C.p z (learner C) +
    (-1)*draw z (fun u => bill C z v C.n (pool u)) (schedule g C.n) []) ≤ budget C at a
  grind

theorem riskUnit (p : Library m k) (hk : 0 < k) (w : Router m) : unit (risk p z w.val) := by
  constructor
  · exact (foldBound _ 0).1
  · apply peakLe _ _ (by grind)
    intro x h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact (dotUnit (⟨z.future i,z.dstLaw i⟩ : Router q)
      (fun j => loss p w.val (z.record i j)) (fun _ => lossUnit p _ _ w.property hk)).2

theorem easy (n : Nat) (p : Library m k) (hk : 0 < k) (A : Learner m g k) (w : Router m) :
    (max (testRisk n p z A-risk p z w.val) 0)^2 ≤ 1 := by
  have a := drawMono z _ (fun _ => 1) (fun s => (riskUnit z p hk (A s)).2)
    (schedule g n) []
  rw [drawValue] at a
  change testRisk n p z A ≤ 1 at a
  have b := (riskUnit z p hk w).1
  let e := max (testRisk n p z A-risk p z w.val) 0
  have u : 0 ≤ e := by unfold e; grind
  have v : e ≤ 1 := by unfold e; grind
  have := Rat.mul_le_mul_of_nonneg_left v u
  change e^2 ≤ 1
  grind

theorem scaledBound (v : Router m) (δ : Rat) (hd : 0 ≤ δ) (h : shift z δ) :
    C.η * ((C.n:Rat)*(testRisk C.n C.p z (learner C) - risk C.p z v.val - 2*δ))
      ≤ budget C := by
  have a := excessTransfer C.n C.p C.hk z (learner C) v δ hd h
  have u := Rat.mul_le_mul_of_nonneg_left a (Rat.mul_nonneg
    (show 0 ≤ C.η by have := C.small; grind) (show (0:Rat) ≤ C.n by grind))
  have := sourceUpper C z v
  grind

theorem tune (N L T η X : Rat) (hn : 0 < N) (ht : 1 ≤ T)
    (step : 32*T*η = 1) (size : T^2*L ≤ 4*N)
    (bound : η*(N*X) ≤ 4*L + 54*N*η^2) : T*X ≤ 520 := by
  have pos : 0 < T := by grind
  have a := Rat.mul_le_mul_of_nonneg_left bound (Rat.mul_nonneg
    (show 0 ≤ 32* T by grind) (show 0 ≤ T by grind))
  have e : (32*T*T)*(η*(N*X)) = N*(T*X) := by
    calc
      _ = (32*T*η)*(N*(T*X)) := by grind
      _ = _ := by rw [step,Rat.one_mul]
  have r : 32*T*T*(54*N*η^2) ≤ 2*N := by
    have u : 32*(32*T*T*(54*N*η^2)) = 54*N*(32*T*η)^2 := by grind
    rw [step] at u
    grind
  rw [e,Rat.mul_add] at a
  by_cases h : T*X ≤ 520
  · exact h
  have := Rat.mul_pos hn (show 0 < T*X-520 by grind)
  grind

theorem finishBound (N L T e δ : Rat) (hn : 0 < N) (hl : 0 < L) (ht : 1 ≤ T)
    (h : N ≤ T^2*L) (hd : 0 ≤ δ) (a : T*(e-2*δ) ≤ 520) :
    (max e 0)^2 ≤ 600000*(δ^2+L/N) := by
  have u : 0 < T := by grind
  have v := Rat.inv_pos.mpr hn
  have r := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ N⁻¹ by grind)
  rw [Rat.mul_inv_cancel _ (by grind),Rat.mul_assoc,← Rat.div_def] at r
  have y : 0 ≤ L/N := by rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (by grind)
  have x : 0 ≤ 520 + 2*T*δ := by have := Rat.mul_nonneg (show 0 ≤ T by grind) hd; grind
  have l : 0 ≤ T*max e 0 := Rat.mul_nonneg (by grind) (by grind)
  have b : T*max e 0 ≤ 520+2*T*δ := by
    by_cases c : e ≤ 0
    · rw [show max e 0 = 0 by grind]; grind
    rw [show max e 0 = e by grind]; grind
  have f := Rat.mul_nonneg (show 0 ≤ 520+2*T*δ - T*max e 0 by grind)
    (show 0 ≤ 520+2*T*δ + T*max e 0 by grind)
  have := sq (520-2*T*δ)
  have := sq (T*δ)
  have p : T^2*(max e 0)^2 ≤ 600000*(T^2*(δ^2+L/N)) := by grind
  by_cases c : (max e 0)^2 ≤ 600000*(δ^2+L/N)
  · exact c
  have := Rat.mul_pos (Rat.mul_pos u u) (show 0 < (max e 0)^2 - 600000*(δ^2+L/N) by grind)
  grind

theorem populationUpper (n m g : Nat) (δ : Rat) (hn : 0 < n) (hm : 2 ≤ m) (hg : 2 ≤ g)
    (hd : 0 ≤ δ) (k : Nat) (hk : 0 < k) (p : Library m k) :
    ∃ A : Learner m g k, ∀ q : Nat, ∀ z : World g k q, shift z δ → ∀ w : Router m,
      let e := testRisk n p z A - risk p z w.val
      (max e 0)^2 ≤ 600000 * rate n m g δ := by
  let l := m.log2 + g.log2
  have lm : 1 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr hm
  have lg : 1 ≤ g.log2 := (Nat.le_log2 (by omega)).mpr hg
  have hl : 0 < l := by unfold l; omega
  have pos := Rat.natCast_pos.mpr hn
  by_cases big : 1 ≤ δ^2 + (l:Rat)/n
  · refine ⟨fun _ => fixed ⟨0,by omega⟩,?_⟩
    intro q z _ w
    have e := easy z n p hk (fun _ => fixed ⟨0,by omega⟩) w
    change _ ≤ 600000*min 1 (δ^2 + (l:Rat)/n)
    grind
  have order : l ≤ n := by
    by_cases c : l ≤ n
    · exact c
    have h := Rat.natCast_le_natCast.mpr (show n ≤ l by omega)
    have u := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ (n:Rat)⁻¹ by have := Rat.inv_pos.mpr pos; grind)
    rw [Rat.mul_inv_cancel _ (by grind),← Rat.div_def] at u
    have := sq δ
    grind
  obtain ⟨t,ht,a,b⟩ := blockSize n l hn hl
  have upper : t^2*l ≤ 4*n := by
    rcases b with rfl | h
    · simp; omega
    exact h
  have u := Rat.natCast_le_natCast.mpr upper
  have v := Rat.natCast_le_natCast.mpr a
  rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_mul] at u
  rw [Rat.natCast_mul,Rat.natCast_pow] at v
  have ht' : 1 ≤ (t:Rat) := Rat.natCast_le_natCast.mpr (show 1 ≤ t by omega)
  let η := (32*(t:Rat))⁻¹
  have zp : 0 < 32*(t:Rat) := by grind
  have ep : 0 < η := Rat.inv_pos.mpr zp
  have step : 32*(t:Rat)*η = 1 := Rat.mul_inv_cancel _ (by grind)
  have small : η ≤ 1/32 := by
    have := Rat.mul_le_mul_of_nonneg_right ht' (show 0 ≤ η by grind)
    grind
  let D : Config m g k := ⟨p,by omega,by omega,hk,n,η,ep,small⟩
  refine ⟨learner D,?_⟩
  intro q z h w
  let e := testRisk n p z (learner D) - risk p z w.val
  have c := scaledBound D z w δ hd h
  have cost : budget D ≤ 4*(l:Rat)+54*(n:Rat)*η^2 := by
    have r := Rat.natCast_le_natCast.mpr
      (show m.log2+1+2*(g.log2+1) ≤ 4*l by unfold l; omega)
    rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul] at r
    change ((m.log2+1:Nat):Rat) + 2*((g.log2+1:Nat):Rat) + 54*(n:Rat)*η^2 ≤ _
    grind
  have x := tune n l t η (e-2*δ) pos ht' step u (Rat.le_trans c cost)
  have y := finishBound n l t e δ pos (Rat.natCast_pos.mpr hl) ht' v hd x
  change (max e 0)^2 ≤ 600000*min 1 (δ^2+(l:Rat)/n)
  rw [show min 1 (δ^2+(l:Rat)/n) = δ^2+(l:Rat)/n by grind]
  exact y

theorem solved : OpenProblem := by
  refine ⟨robustCompletion,1/2097152,600000,by decide +kernel,by decide +kernel,?_⟩
  intro n m g δ hn hm hg hd h1
  refine ⟨populationUpper n m g δ hn hm hg hd,fullLower n m g δ hn hm hg ⟨hd,h1⟩,?_⟩
  obtain ⟨p,h,u⟩ := groupLower n g hn hg
  refine ⟨p,h,?_⟩
  intro A
  obtain ⟨z,e,b,w,v⟩ := u A
  refine ⟨z,e,b,w,v.1,?_⟩
  have a := v.2
  have := sq (testRisk n p z A - risk p z w.val)
  grind
end Boundless.Curated.CS_J_FAIR_0032.Learn

theorem BR.solution : Boundless.Curated.CS_J_FAIR_0032.OpenProblem := by
  exact Boundless.Curated.CS_J_FAIR_0032.Learn.solved

#print axioms BR.solution
