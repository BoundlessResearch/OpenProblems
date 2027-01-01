import Mathlib.Tactic.FinCases
import Boundless.Problems.Curated.CS_A_ARCH_0050
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex. OP-AR1717. -/
namespace Boundless.Curated.CS_A_ARCH_0050
namespace Progressive
open Finset
noncomputable section
variable {ι : Type} [Fintype ι]
theorem expand (w x y : ι → ℝ) (a : ℝ) :
    loss w x y a = mass w x + a^2 * mass w y - 2*a*cross w x y := by
  unfold loss mass cross
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem positiveMass (w x y : ι → ℝ) (h : ∀ i, 0 ≤ w i)
    (c : 0 < cross w x y) : 0 < mass w y := by
  by_contra! t
  apply c.not_ge
  apply sum_nonpos
  intro i _
  have z : w i * (y i)^2 ≤ 0 :=
    (single_le_sum (f:=fun j => w j * (y j)^2)
      (fun j _ => mul_nonneg (h j) (sq_nonneg _)) (mem_univ i)).trans t
  have e := le_antisymm z (mul_nonneg (h i) (sq_nonneg _))
  rcases mul_eq_zero.mp e with g | g
  · simp [g]
  · simp [sq_eq_zero_iff.mp g]

theorem minimize (w x y : ι → ℝ) (h : ∀ i, 0 ≤ w i) (a : ℝ) (ha : 0 < a) :
    loss w x (fun _ => 0) 1 ≤ loss w x y a ∨
    (0 < cross w x y / mass w y ∧
      loss w x y (cross w x y / mass w y) ≤ loss w x y a) := by
  by_cases c : 0 < cross w x y
  · have p := positiveMass w x y h c
    right
    refine ⟨div_pos c p,?_⟩
    rw [expand,expand]
    let r := cross w x y / mass w y
    have e : cross w x y = r * mass w y := (div_mul_cancel₀ _ p.ne').symm
    change mass w x + r^2 * mass w y - 2*r*cross w x y ≤ _
    rw [e]
    linarith only [mul_nonneg (sq_nonneg (a-r)) p.le]
  · left
    have m : 0 ≤ mass w y := sum_nonneg fun i _ => mul_nonneg (h i) (sq_nonneg _)
    rw [expand,expand]
    simp only [mass,cross,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      sum_const_zero,add_zero,sub_zero]
    unfold mass cross at *
    linarith [mul_nonneg (sq_nonneg a) m,mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt c)]

theorem atRatio (w x y : ι → ℝ) (h : ∀ i, 0 ≤ w i) (c : 0 < cross w x y) :
    loss w x y (cross w x y / mass w y) = mass w x - gain w x y := by
  have p := positiveMass w x y h c
  rw [expand,gain,ite_eq_left c]
  have e := div_mul_cancel₀ (cross w x y) p.ne'
  have f := congrArg (fun t => t * (cross w x y / mass w y)) e
  rw [sq (cross w x y),mul_div_assoc]
  linarith only [f]

theorem floorLoss (w x y : ι → ℝ) (h : ∀ i, 0 ≤ w i) (a : ℝ) (ha : 0 < a) :
    mass w x - gain w x y ≤ loss w x y a := by
  have z : loss w x (fun _ => 0) 1 = mass w x := by simp [loss,mass]
  rcases minimize w x y h a ha with l|⟨u,v⟩
  · rw [z] at l
    have nn : 0 ≤ gain w x y := by
      unfold gain
      split
      · exact div_nonneg (sq_nonneg _) (positiveMass w x y h (by assumption)).le
      · exact le_rfl
    linarith
  · have m : 0 ≤ mass w y := sum_nonneg fun i _ => mul_nonneg (h i) (sq_nonneg _)
    have c : 0 < cross w x y := by
      by_contra! t
      exact u.not_ge (div_nonpos_of_nonpos_of_nonneg t m)
    rwa [atRatio w x y h c] at v

theorem gapAnswer : Gap := by
  classical
  intro k d w x h pos hz
  obtain ⟨i,hi⟩ := hz
  have mem (t : Bool) : (fun _ => i) ∈ tables t k d := by
    unfold tables
    exact mem_filter.mpr ⟨mem_univ _,Prod.fst,fun _ => ⟨Equiv.refl _,fun _ => rfl⟩,
      fun _ => i,rfl⟩
  have ne (t : Bool) : (tables t k d).Nonempty := ⟨_,mem t⟩
  let F := fun y : Label k d → Label k d => gain w x (x ∘ y)
  let G := fun t => (tables t k d).sup' (ne t) F
  have mono : G true ≤ G false := by
    apply (sup'_le_iff _ _).mpr
    intro y m
    apply le_sup' F
    unfold tables at *
    obtain ⟨f,_,g,e⟩ := (mem_filter.mp m).2
    exact mem_filter.mpr ⟨mem_univ _,f,by simp [allowed],g,e⟩
  refine ⟨ne,?_,div_nonneg (sub_nonneg.mpr mono) pos.le,?_⟩
  · intro t
    change optimum w x t ((mass w x - (tables t k d).sup' (ne t) F) / mass w x)
    constructor
    · obtain ⟨y,m,e⟩ := exists_mem_eq_sup' (ne t) F
      rw [e]
      by_cases c : 0 < cross w x (x ∘ y)
      · exact ⟨y,m,_,div_pos c (positiveMass _ _ _ h c),
          congrArg (fun v => v / mass w x) (atRatio _ _ _ h c)⟩
      · refine ⟨_,mem t,1,one_pos,?_⟩
        unfold F gain
        rw [ite_eq_right c]
        simp [hi,loss,mass]
    · intro y m a ha
      apply div_le_div_of_nonneg_right _ pos.le
      exact (sub_le_sub_left (le_sup' F m) _).trans (floorLoss _ _ _ h a ha)
  · change (G false - G true) / mass w x = 0 ↔ _
    rw [div_eq_zero_iff,or_iff_left pos.ne',sub_eq_zero]
    constructor
    · intro e
      obtain ⟨y,m,z⟩ := exists_mem_eq_sup' (ne true) F
      exact ⟨y,m,z.symm.trans e.symm⟩
    · rintro ⟨y,m,e⟩
      exact le_antisymm (e.ge.trans (le_sup' F m)) mono

end
end Progressive
end Boundless.Curated.CS_A_ARCH_0050
namespace Boundless.Curated.CS_A_ARCH_0050
namespace Nibble
noncomputable section
def encode : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 8
  | 8 => 1
  | 9 => 9
  | 10 => 10
  | 11 => 11
  | 12 => 12
  | 13 => 14
  | 14 => 15
  | 15 => 13
  | _ => 0
def decode : ℕ → ℕ
  | 0 => 0
  | 1 => 8
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 6
  | 8 => 7
  | 9 => 9
  | 10 => 10
  | 11 => 11
  | 12 => 12
  | 13 => 15
  | 14 => 13
  | 15 => 14
  | _ => 0
theorem lossless : ∀ i : Fin 16, decode (encode i.val) = i.val ∧ encode (decode i.val) = i.val := by decide
def native2 : ℕ → ℝ
  | 0 => 1
  | 1 => 6
  | 2 => -3
  | 3 => -8
  | _ => 0
theorem better2 (r : ℕ → ℝ) :
    loss (fun i => (2/3)*native2 (encode i / 4)) < loss (fun i => r (i / 4)) := by
  norm_num [loss,encode,native2]
  linarith only [sq_nonneg (r 0 - (1536:ℝ)/1376),
    sq_nonneg (r 1 - (1164:ℝ)/225),
    sq_nonneg (r 2 - (-1536:ℝ)/1376),
    sq_nonneg (r 3 - (-1164:ℝ)/225)]
def native3 : ℕ → ℝ
  | 0 => 0
  | 1 => 3
  | 2 => 6
  | 3 => 12
  | 4 => -2
  | 5 => -4
  | 6 => -8
  | 7 => -12
  | _ => 0
theorem better3 (r : ℕ → ℝ) :
    loss (fun i => (1/2)*native3 (encode i / 2)) < loss (fun i => r (i / 2)) := by
  norm_num [loss,encode,native3]
  linarith only [sq_nonneg (r 0 - (384:ℝ)/896),
    sq_nonneg (r 1 - (1152:ℝ)/480),
    sq_nonneg (r 2 - (896:ℝ)/192),
    sq_nonneg (r 3 - (268:ℝ)/33),
    sq_nonneg (r 4 - (-384:ℝ)/896),
    sq_nonneg (r 5 - (-1152:ℝ)/480),
    sq_nonneg (r 6 - (-896:ℝ)/192),
    sq_nonneg (r 7 - (-268:ℝ)/33)]

theorem strictAnswer : Strict := by
  refine ⟨encode,decode,native2,native3,by decide,?_,?_,better2,better3⟩
  · intro i
    fin_cases i <;> norm_num [native,native2]
  · intro i
    fin_cases i <;> norm_num [native,native3]
end
end Nibble
namespace SpillFree
open Finset
variable {S I : Type}
variable (step : S → I → S) (start : S) (ok : S → Prop)

variable [Fintype I] [DecidableEq S] in
def ball : ℕ → Finset S
  | 0 => {start}
  | t+1 => ball t ∪ (ball t).biUnion fun s => univ.image (step s)

theorem sound {k : ℕ} (h : lower step start ok k) {j : ℕ}
    (r : hit step start ok j) : k ≤ j := by
  obtain ⟨p,a,b,c⟩ := h
  obtain ⟨l,rfl,z⟩ := r
  have aux (v : List I) (s : S) : p (v.foldl step s) ≤ p s + v.length := by
    induction v generalizing s with
    | nil => simp
    | cons i v ih =>
      simp only [List.foldl_cons,List.length_cons]
      have := ih (step s i)
      have := b s i
      omega
  exact (c _ z).trans (by simpa [a] using aux l start)

variable [Fintype I] [DecidableEq S]
theorem grows (k : ℕ) : ball step start k ⊆ ball step start (k+1) := by
  rw [ball]
  exact subset_union_left

theorem extend {s : S} {k : ℕ} (h : s ∈ ball step start k) (i : I) :
    step s i ∈ ball step start (k+1) := by
  rw [ball]
  exact mem_union_right _ (mem_biUnion.mpr ⟨s,h,mem_image_of_mem _ (mem_univ i)⟩)

theorem extract {s : S} {k : ℕ} (h : s ∈ ball step start k) :
    ∃ l : List I, l.length ≤ k ∧ l.foldl step start = s := by
  induction k generalizing s with
  | zero =>
    simp only [ball,mem_singleton] at h
    exact ⟨[],le_rfl,h.symm⟩
  | succ k ih =>
    rw [ball] at h
    rcases mem_union.mp h with h|h
    · obtain ⟨v,e,z⟩ := ih h
      exact ⟨v,by omega,z⟩
    · obtain ⟨t,m,u⟩ := mem_biUnion.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp u
      obtain ⟨v,e,z⟩ := ih m
      exact ⟨v++[i],by simpa using e,by simp [List.foldl_append,z]⟩

theorem certify (k : ℕ) (h : ∀ j < k, ∀ s ∈ ball step start j, ¬ ok s) :
    lower step start ok k := by
  classical
  have e (s : S) : ∃ j, s ∈ ball step start j ∨ j = k := ⟨k,Or.inr rfl⟩
  let p := fun s => Nat.find (e s)
  have spec (s) : s ∈ ball step start (p s) ∨ p s = k := Nat.find_spec (e s)
  have cap (s) : p s ≤ k := Nat.find_min' (e s) (Or.inr rfl)
  refine ⟨p,Nat.eq_zero_of_le_zero (Nat.find_min' (e start) (Or.inl (by simp [ball]))),?_,?_⟩
  · intro s i
    rcases spec s with m|m
    · exact Nat.find_min' (e _) (Or.inl (extend step start m i))
    · rw [m]
      exact (cap _).trans (Nat.le_succ _)
  · intro s z
    by_contra! t
    exact h _ t s ((spec s).resolve_right t.ne) z

theorem tight [Fintype S] :
    (∃ k < Fintype.card S, hit step start ok k ∧ lower step start ok k) ∨
    (∃ U : Finset S, start ∈ U ∧ (∀ s ∈ U, ∀ i, step s i ∈ U) ∧
      ∀ s ∈ U, ¬ ok s) := by
  classical
  let N := Fintype.card S
  have stable : ∃ t < N, ball step start (t+1) ⊆ ball step start t := by
    by_contra! bad
    have big (j : ℕ) (a : j ≤ N) : j+1 ≤ (ball step start j).card := by
      induction j with
      | zero => simp [ball]
      | succ j ih =>
        have lt := card_lt_card (show ball step start j ⊂ ball step start (j+1) from
          ⟨grows step start j,bad j a⟩)
        have prev := ih (by omega)
        omega
    exact (Nat.not_succ_le_self N) ((big N le_rfl).trans (card_le_univ _))
  obtain ⟨t,lt,sub⟩ := stable
  by_cases found : ∃ k, k ≤ t ∧ hit step start ok k
  · left
    let k := Nat.find found
    obtain ⟨u,v⟩ := Nat.find_spec found
    refine ⟨k,lt_of_le_of_lt u lt,v,certify step start ok k ?_⟩
    intro j hj s hs z
    obtain ⟨l,le,e⟩ := extract step start hs
    have b : k ≤ l.length := Nat.find_min' found
      ⟨le.trans (hj.le.trans u),l,rfl,by rw [e];exact z⟩
    exact (not_le_of_gt hj) (b.trans le)
  · right
    have init (i : ℕ) : start ∈ ball step start i := by
      induction i with
      | zero => simp [ball]
      | succ i ih => exact grows step start i ih
    refine ⟨ball step start t,init t,fun s h i => sub (extend step start h i),?_⟩
    intro s h z
    obtain ⟨l,u,e⟩ := extract step start h
    exact found ⟨l.length,u,l,rfl,by rw [e];exact z⟩

end SpillFree
namespace Packed32
open SpillFree
variable {r : ℕ} {X : Type}
theorem projected {Y : Type} (sample : Y → X) (v : X → Reg r) (target : X → Word)
    {k j : ℕ} (h : lower run (v ∘ sample) (goal (target ∘ sample)) k)
    (a : hit run v (goal target) j) : k ≤ j := by
  obtain ⟨l,rfl,i,u⟩ := a
  have eq (p : List (Cmd r)) (s : X → Reg r) :
      p.foldl run (s ∘ sample) = (p.foldl run s) ∘ sample := by
    induction p generalizing s with
    | nil => rfl
    | cons c p ih => exact ih (run s c)
  apply sound _ _ _ h
  refine ⟨l,rfl,i,?_⟩
  rw [eq]
  exact fun y => u (sample y)

theorem exactCount [Fintype X] [DecidableEq X] (v : X → Reg r) (target : X → Word) :
    (∃ k < Fintype.card (X → Reg r), hit run v (goal target) k ∧ lower run v (goal target) k) ∨
    (∃ U : Finset (X → Reg r), v ∈ U ∧ (∀ s ∈ U, ∀ i, run s i ∈ U) ∧
      ∀ s ∈ U, ¬ goal target s) := by
  classical
  exact tight run v (goal target)
end Packed32
namespace Packed32
open SpillFree
variable {r : ℕ}
theorem noSingle (v : Bool → Reg r) (q : quiet v) (o : Op r) :
    eval (v false) o 0 = eval (v true) o 0 ∨
    eval (v false) o 2 = eval (v true) o 2 := by
  have read2 (a : Source r) : read (v false) a 2 = read (v true) a 2 := by
    cases a with
    | inl i => exact q i 2 (by decide)
    | inr => rfl
  rcases o with ⟨a,b,c,f⟩|⟨a,l,k⟩|⟨a,b,sel⟩
  · right
    simp only [eval,read2]
  · have same (i : Fin 32) (ne : k ≠ i) :
        eval (v false) (.inr (.inl (a,l,k))) i =
        eval (v true) (.inr (.inl (a,l,k))) i := by
      simp only [eval]
      split
      · split
        · apply q; intro eq; have z := congrArg Fin.val eq; simp only [Fin.val_zero] at z; omega
        · rfl
      · split
        · apply q; intro eq; have z := congrArg Fin.val eq; simp only [Fin.val_zero] at z; omega
        · rfl
    by_cases h : k = 0
    · exact Or.inr (same 2 (by rw [h]; decide))
    · exact Or.inl (same 0 h)
  · right
    simp only [eval]
    apply q
    simp

theorem twoNeeded (v : Bool → Reg r) (q : quiet v) (y : Bool → Word)
    (d : y false 0 ≠ y true 0) (e : y false 2 ≠ y true 2)
    {j : ℕ} (h : hit run v (goal y) j) : 2 ≤ j := by
  obtain ⟨l,rfl,i,t⟩ := h
  have ne (a : Fin 32) (u : y false a ≠ y true a) :
      l.foldl run v false i a ≠ l.foldl run v true i a := by rw [t,t];exact u
  have m := ne 0 d
  have n := ne 2 e
  rcases l with _|⟨c,_|⟨b,l⟩⟩
  · exact (n (q i 2 (by decide))).elim
  · by_cases h : i = c.1
    · simp only [List.foldl_cons,List.foldl_nil,run,h,ite_true] at m n
      exact ((noSingle v q c.2).elim m n).elim
    · simp only [List.foldl_cons,List.foldl_nil,run,h,ite_false] at n
      exact (n (q i 2 (by decide))).elim
  · simp
end Packed32
namespace Packed32
open SpillFree
theorem prefixWitness {r j : ℕ} (v : Bool → Reg r) (q : quiet v)
    (y : Bool → Word) (lo : ∀ b (i : Fin 32), i.val < 4 → y b i = nativeTest b i)
    (h : hit run v (goal y) j) : 2 ≤ j := by
  apply twoNeeded v q y _ _ h
  · rw [lo false 0 (by decide),lo true 0 (by decide)]
    decide
  · rw [lo false 2 (by decide),lo true 2 (by decide)]
    decide

theorem exactAnswer : Exact := by
  refine ⟨?_,fun _ _ v q y h a => prefixWitness v q y h a⟩
  intro r X _ _ v target
  exact ⟨fun _ _ h a => sound _ _ _ h a,exactCount v target⟩
end Packed32
end Boundless.Curated.CS_A_ARCH_0050

open Boundless.Curated.CS_A_ARCH_0050 in
theorem BR.solution : Boundless.Curated.CS_A_ARCH_0050.OpenProblem := by
  exact ⟨Progressive.gapAnswer,Nibble.strictAnswer,Packed32.exactAnswer⟩
