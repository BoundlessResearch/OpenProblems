import Boundless.Problems.Curated.CS_A_SYS_0045
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Boundless.Curated.CS_A_SYS_0045
namespace Lease

-- Maximum final length is u+1. Positive integer appends imply unfinished
-- prefixes lie in [1,u]. A completed prefix is immediately released.
theorem load (u : ℕ) (xs : List ℕ) (h : unfinished u xs) :
    xs.length ≤ xs.sum ∧ xs.sum ≤ xs.length*u := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    rw [List.length_cons,List.sum_cons,Nat.add_mul,one_mul]
    omega

theorem full (n u : ℕ) :
    (List.replicate n u).sum = n*u := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.add_mul,one_mul,Nat.add_comm]

theorem threshold (B u n : ℕ) (hu : 0 < u) :
    safe B u n ↔ (n+1)*u+1 ≤ B := by
  rw [Nat.add_mul,one_mul]
  constructor
  · intro h
    have valid : unfinished u (List.replicate n u) := by
      intro x hx
      have e := (List.mem_replicate.mp hx).2
      subst x
      exact ⟨hu,le_rfl⟩
    have b := h _ (List.length_replicate ..) valid (u+1) le_rfl
    rw [full] at b
    omega
  · intro h xs len v y hy
    have b := (load u xs v).2
    rw [len] at b
    omega

theorem headroom (B u : ℕ) (xs : List ℕ) (v : unfinished u xs)
    (live : xs ≠ []) (hu : 0 < u) :
    safe B u (xs.length-1) ↔ xs.sum + slack u xs ≤ B := by
  rw [threshold B u _ hu, Nat.sub_add_cancel (show 1 ≤ xs.length by
    cases xs with
    | nil => contradiction
    | cons => simp)]
  have h := (load u xs v).2
  unfold slack
  omega

theorem slots (B u n : ℕ) (hu : 0 < u) (hb : 0 < B) :
    safe B u n ↔ n+1 ≤ (B-1)/u := by
  rw [threshold B u n hu,Nat.le_div_iff_mul_le hu]
  omega

theorem peakGap (n u : ℕ) :
    (n+1)*(u+1) = (n+1)*u+1+n := by
  rw [Nat.mul_add,mul_one]
  omega
-- A scheduler allowed to block ready turns can select a focus and run it
-- to completion. xs lists the parked prefixes and x is a largest prefix.
theorem focus (B M x : ℕ) (xs : List ℕ) (largest : ∀ y ∈ xs, y ≤ x) :
    canStart B M (x::xs) ↔ xs.sum + M ≤ B := by
  constructor
  · rintro ⟨y,hy,h⟩
    have le : y ≤ x := by
      rcases List.mem_cons.mp hy with e|i
      · exact e.le
      · exact largest y i
    rw [List.sum_cons] at h
    omega
  · intro h
    exact ⟨x,by simp,by rw [List.sum_cons]; omega⟩

theorem invariant (B M : ℕ) (xs : List ℕ) (h : xs.sum+M ≤ B) :
    (∀ y ≤ M, xs.sum+y ≤ B) ∧
    (∀ ys : List ℕ, ys.sum ≤ xs.sum → ys.sum+M ≤ B) := by
  constructor
  · intro y hy
    omega
  · intro ys hy
    omega

theorem separate :
    canStart 4 3 [2,1] ∧ ¬ safe 4 2 1 := by
  constructor
  · exact ⟨2,by simp,by decide⟩
  · rw [threshold 4 2 1 (by decide)]
    decide

end Lease
namespace Expiry

-- z is residual think time. Wait on ties. d is the waiting job's work,
-- c the returning job's last turn and r the cost of restoring its prefix.
theorem monotone (d c r t x y : ℕ) (h : x ≤ y) :
    finish d c r t x ≤ finish d c r t y := by
  unfold finish
  split <;> split <;> omega

-- F is an integer-valued delay CDF evaluated in rational probability.
-- A monotone image crosses the target at exactly the image of its quantile.
theorem quantile (d c r t q : ℕ) (F : ℕ → ℚ) (p : ℚ) (hq : rank p F q)
    (deadline : ℕ) :
    (∃ z, p ≤ F z ∧ finish d c r t z ≤ deadline) ↔
    finish d c r t q ≤ deadline := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact (monotone d c r t q z ((hq z).mp hz)).trans h
  · exact fun h => ⟨q,(hq q).mpr le_rfl,h⟩

theorem optimal (d c r a q : ℕ) :
    a ≤ choice d r a q ∧
    finish d c r (choice d r a q) q = min (q+c+d) (max q (a+d)+r+c) ∧
    ∀ t, a ≤ t → finish d c r (choice d r a q) q ≤ finish d c r t q := by
  unfold finish choice
  split <;> constructor
  all_goals try omega
  all_goals
    constructor
    · split <;> omega
    · intro t ht
      split <;> split <;> omega
end Expiry
namespace Mixture
open Finset
variable {I : Type}

theorem support (s : Finset I) (r g : I → ℚ) (e u : ℚ)
    (ok : tests s r g e u) :
    ∃ t : ℚ, 0 ≤ t ∧ ∀ i ∈ s, g i-u ≤ t*(r i-e) := by
  classical
  let high := s.filter fun j => e < r j
  let rate := fun j => (g j-u)/(r j-e)
  let prices := insert (0 : ℚ) (high.image rate)
  have hn : prices.Nonempty := ⟨0,mem_insert_self ..⟩
  let t := prices.max' hn
  have ht : 0 ≤ t := le_max' prices 0 (mem_insert_self ..)
  refine ⟨t,ht,?_⟩
  intro i hi
  rcases lt_trichotomy (r i) e with h|h|h
  · have hm : t ∈ prices := max'_mem _ _
    rcases mem_insert.mp hm with z|p
    · rw [z,zero_mul]
      exact sub_nonpos.mpr (ok.1 i hi h.le)
    obtain ⟨j,hj,hjt⟩ := mem_image.mp p
    obtain ⟨js,gt⟩ := mem_filter.mp hj
    have b : rate j * (r j-e) = g j-u :=
      div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr gt))
    rw [hjt] at b
    apply le_of_mul_le_mul_right _ (sub_pos.mpr gt)
    have k := ok.2 i hi j js h gt
    rw [← b] at k
    linarith
  · rw [h,sub_self,mul_zero]
    exact sub_nonpos.mpr (ok.1 i hi h.le)
  · exact (div_le_iff₀ (sub_pos.mpr h)).mp
      (show rate i ≤ t from le_max' prices _ (mem_insert_of_mem
        (mem_image_of_mem rate (mem_filter.mpr ⟨hi,h⟩))))

theorem upper (s : Finset I) (r g : I → ℚ) (e u : ℚ)
    (ok : tests s r g e u) (w : I → ℚ) (pos : ∀ i ∈ s, 0 ≤ w i)
    (mass : ∑ i ∈ s, w i = 1) (budget : ∑ i ∈ s, w i*r i ≤ e) :
    ∑ i ∈ s, w i*g i ≤ u := by
  obtain ⟨t,ht,h⟩ := support s r g e u ok
  have bound : ∑ i ∈ s, (w i*g i-w i*u) ≤
      ∑ i ∈ s, t*(w i*r i-w i*e) := by
    apply sum_le_sum
    intro i hi
    linarith [mul_le_mul_of_nonneg_left (h i hi) (pos i hi)]
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,mass] at bound
  linarith [mul_le_mul_of_nonneg_left budget ht]
end Mixture
namespace Flow

-- Charge each restoration to its distinct remaining distance to the
-- final prefix. Here xs itself records reverse chronological spilled lengths.
theorem triangular (L : ℕ) (xs : List ℕ) (ok : valid L xs) :
    xs.length < L ∨ L = 0 := by
  induction xs generalizing L with
  | nil => simp; omega
  | cons x xs ih =>
    obtain ⟨h,k⟩ := ok
    obtain ⟨w,p⟩ := List.pairwise_cons.mp h
    have a := k x (by simp)
    have z := ih x ⟨p,fun y hy => ⟨(k y (by simp [hy])).1,w y hy⟩⟩
    simp only [List.length_cons]
    omega

theorem traffic (L : ℕ) (xs : List ℕ) (ok : valid L xs) :
    2*xs.sum + L ≤ L*L := by
  induction xs generalizing L with
  | nil => simp; nlinarith
  | cons x xs ih =>
    obtain ⟨h,k⟩ := ok
    obtain ⟨w,p⟩ := List.pairwise_cons.mp h
    have a := k x (by simp)
    have z := ih x ⟨p,fun y hy => ⟨(k y (by simp [hy])).1,w y hy⟩⟩
    simp only [List.sum_cons]
    nlinarith [a.2]

theorem charge (c₀ c₁ L M : ℕ) (xs : List ℕ) (ok : valid L xs)
    (bound : L ≤ M) :
    2*M*work c₀ c₁ L xs ≤ (M*(M+1)*c₁+2*(M-1)*c₀)*L := by
  obtain h|h := triangular L xs ok
  · have a : M*xs.length ≤ (M-1)*L := by
      have b : M-1+1=M := by omega
      have d := Nat.mul_le_mul_left M (show xs.length+1 ≤ L by omega)
      nlinarith [congrArg (fun x => x*L) b]
    have b : 2*xs.sum+L ≤ M*L := (traffic L xs ok).trans (Nat.mul_le_mul_right L bound)
    unfold work
    linarith [Nat.mul_le_mul_left (2*c₀) a,Nat.mul_le_mul_left (M*c₁) b]
  · cases xs with
    | nil => simp [work,h]
    | cons x xs => have a := ok.2 x (by simp); omega

theorem serial (durations : List ℕ) (opt : ℕ)
    (lower : ∀ x ∈ durations, x ≤ opt) :
    durations.sum ≤ durations.length*opt := by
  induction durations with
  | nil => simp
  | cons x xs ih =>
    have b := ih (fun y hy => lower y (by simp [hy]))
    have a := lower x (by simp)
    rw [List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem sharp (N : ℕ) (r : ℚ) (hr : r < N) :
    ∃ D : ℕ, r*((D : ℚ)+4*N) < N*(D : ℚ) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (4*r*N/((N:ℚ)-r))
  exact ⟨D,by linarith [(div_lt_iff₀ (sub_pos.mpr hr)).mp hD]⟩
end Flow
namespace Policy
theorem exactValue (t : Tree) :
    costs t (value t) ∧ ∀ x, costs t x → value t ≤ x := by
  induction t with
  | terminal r => simp [costs,value]
  | decide a b i j =>
    simp only [value,costs]
    constructor
    · rcases le_total (value a) (value b) with h|h
      · rw [min_eq_left h]; exact Or.inl i.1
      · rw [min_eq_right h]; exact Or.inr j.1
    · rintro x (h|h)
      · exact (min_le_left _ _).trans (i.2 x h)
      · exact (min_le_right _ _).trans (j.2 x h)
  | observe a b i j =>
    simp only [value,costs]
    refine ⟨⟨_,_,i.1,j.1,rfl⟩,?_⟩
    rintro x ⟨y,z,hy,hz,rfl⟩
    exact max_le_max (i.2 y hy) (j.2 z hz)
end Policy
theorem combined : OpenProblem :=
  ⟨@Lease.headroom,
   @Lease.slots,
   @Lease.peakGap,
   @Lease.focus,
   @Lease.invariant,
   @Expiry.quantile,
   @Expiry.optimal,
   @Mixture.upper,
   @Flow.charge,
   @Flow.serial,
   @Flow.sharp,
   @Policy.exactValue⟩
end Boundless.Curated.CS_A_SYS_0045

theorem BR.solution : Boundless.Curated.CS_A_SYS_0045.OpenProblem := Boundless.Curated.CS_A_SYS_0045.combined
