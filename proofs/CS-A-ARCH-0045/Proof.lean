import Boundless.Problems.Curated.CS_A_ARCH_0045
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Boundless.Curated.CS_A_ARCH_0045
namespace Escape
variable {E : Type} [DecidableEq E]
theorem greedy (r w : List E) (x : E) :
    r.Sublist (x::w) ↔ (advance x r).Sublist w := by
  cases r with
  | nil => simp [advance]
  | cons y ys =>
    by_cases e : x = y
    · subst y
      simp [advance]
    · rw [List.sublist_cons_iff]
      simp [advance,e,Ne.symm e]

theorem residual (G : List (List (List E))) (w : List E) (x : E) :
    serves G (x::w) ↔ serves (G.map (List.map (advance x))) w := by
  simp only [serves,List.forall_mem_map,greedy]
  constructor
  · intro h g hg
    obtain ⟨r,hr,e⟩ := h g hg
    exact ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,e⟩
  · intro h g hg
    obtain ⟨r,hr,e⟩ := h g hg
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact ⟨v,hv,e⟩

theorem done (G : Groups E) : finished G = true ↔ serves G [] := by
  simp [finished,serves]

theorem exactSearch (n : ℕ) (G : Groups E) (cap : List E) :
    search n G cap = true ↔ ∃ w, w.length ≤ n ∧ List.Subperm w cap ∧ serves G w := by
  induction n generalizing G cap with
  | zero =>
    simp [search,done]
  | succ n ih =>
    rw [search,Bool.or_eq_true,done,List.any_eq_true]
    constructor
    · rintro (e|⟨x,hx,h⟩)
      · exact ⟨[],by simp,List.nil_subperm,e⟩
      obtain ⟨w,l,c,s⟩ := (ih _ _).mp h
      exact ⟨x::w,by simpa using l,((List.subperm_cons x).mpr c).trans
        (List.perm_cons_erase hx).symm.subperm,(residual G w x).mpr s⟩
    · rintro ⟨w,l,c,s⟩
      cases w with
      | nil => exact Or.inl s
      | cons x w =>
        have hx := c.subset List.mem_cons_self
        refine Or.inr ⟨x,hx,(ih _ _).mpr ⟨w,by simpa using l,?_,(residual G w x).mp s⟩⟩
        exact (List.subperm_cons x).mp (c.trans (List.perm_cons_erase hx).subperm)

theorem budget (G : Groups E) (cap : List E) :
    search cap.length G cap = true ↔
    ∃ w, (∀ x, List.count x w ≤ cap.count x) ∧ serves G w := by
  rw [exactSearch]
  constructor
  · rintro ⟨w,_,c,s⟩
    exact ⟨w,List.subperm_iff_count.mp c,s⟩
  · rintro ⟨w,c,s⟩
    have h := List.subperm_iff_count.mpr c
    exact ⟨w,h.length_le,h,s⟩
theorem minimum (G : Groups E) (cap : ℕ → List E)
    (growth : ∀ i j, i ≤ j → ∀ x, (cap i).count x ≤ (cap j).count x)
    (possible : ∃ k, accepts G cap k) :
    ∃ k, ∀ j, accepts G cap j ↔ k ≤ j := by
  classical
  refine ⟨Nat.find possible,fun j => ⟨fun h => Nat.find_min' possible h,?_⟩⟩
  intro le
  obtain ⟨w,c,s⟩ := (budget G _).mp (Nat.find_spec possible)
  exact (budget G _).mpr ⟨w,fun x => Nat.le_trans (c x) (growth _ _ le x),s⟩

theorem missing (G : Groups E) (cap : List E) (h : [] ∈ G) :
    search cap.length G cap = false := by
  cases e : search cap.length G cap with
  | false => rfl
  | true =>
    obtain ⟨_,_,s⟩ := (budget G cap).mp e
    obtain ⟨r,hr,_⟩ := s [] h
    simp at hr
theorem hardware (G : Groups E) (cap : List E) :
    search cap.length G cap = true ↔ assigned G cap := by
  rw [budget]
  constructor
  · rintro ⟨w,c,s⟩
    let slots := w.zip (List.range w.length)
    have a : slots.map Prod.fst = w := List.map_fst_zip (by simp)
    have b : slots.map Prod.snd = List.range w.length := List.map_snd_zip (by simp)
    have order : (slots.map Prod.snd).Pairwise (· < ·) := by
      rw [b]
      exact List.pairwise_lt_range
    refine ⟨slots,by rw [a]; exact List.subperm_iff_count.mpr c,order,?_⟩
    intro g hg
    obtain ⟨r,hr,h⟩ := s g hg
    rw [← a] at h
    obtain ⟨p,hp,rfl⟩ := List.sublist_map_iff.mp h
    exact ⟨p,hp,hr,order.sublist (hp.map Prod.snd)⟩
  · rintro ⟨slots,c,_,h⟩
    refine ⟨_,List.subperm_iff_count.mp c,?_⟩
    intro g hg
    obtain ⟨p,hp,hr,_⟩ := h g hg
    exact ⟨_,hr,hp.map Prod.fst⟩
end Escape
namespace Hub
variable {V : Type}
theorem turn (d : V → ℕ) (a b c : V) (h : radial d a b c) :
    rank d a b < rank d b c := by
  unfold radial at h
  unfold rank
  split <;> split <;> omega

theorem acyclic {H : Type} (d : H → V → ℕ) (u : H × V × V) :
    ¬ Reach d u u := by
  let order := fun t : H × V × V => rank (d t.1) t.2.1 t.2.2
  have rise : ∀ {x y}, Reach d x y → order x < order y := by
    intro x y e
    induction e with
    | one h => exact turn _ _ _ _ h
    | more _ _ a b => exact Int.lt_trans a b
  intro h
  exact (Int.lt_irrefl _ (rise h))

-- Reflect westbound routes first, so horizontal steps always increase x.
theorem gridTurn (n x y a b : ℤ) (_lo : 0 ≤ y) (hi : y < n)
    (lo' : 0 ≤ y+a) (hi' : y+a < n)
    (_first : a = -1 ∨ a = 0 ∨ a = 1)
    (_second : b = -1 ∨ b = 0 ∨ b = 1)
    (ok : a = 0 ∨ b = 0 ∨ a = b) :
    gridRank n x y a < gridRank n (if a = 0 then x+1 else x) (y+a) b := by
  unfold gridRank
  by_cases e : a = 0
  · rw [ite_eq_left e,ite_eq_left e,Int.mul_add,Int.mul_one]
    split <;> (try split) <;> omega
  · rw [ite_eq_right e,ite_eq_right e]
    split <;> split <;> (try split) <;> omega
end Hub
namespace Remap
open Finset
variable {P D E : Type} [Fintype D]
theorem approx (ok : P → Prop) (candidate : P → D → E → ℚ)
    (score : P → ℚ) (best : P) (minim : ∀ p, ok p → score best ≤ score p)
    (upper : ∀ i e, candidate best i e ≤ score best)
    (p : P) (hp : ok p) (other : D → E → ℚ)
    (pos : ∀ i e, 0 ≤ other i e)
    (lower : ∀ t, (∀ i e, other i e ≤ t) → score p ≤ t)
    (opt : ℚ) (bound : congestion other opt) :
    congestion (candidate best) ((Fintype.card D : ℚ)*opt) := by
  have h : score best ≤ opt := by
    apply (minim p hp).trans
    apply lower
    intro i e
    exact (single_le_sum (f := fun j => other j e) (fun j _ => pos j e)
      (mem_univ i)).trans (bound e)
  intro e
  calc
    _ ≤ ∑ _i : D, opt := sum_le_sum fun i _ => (upper i e).trans h
    _ = _ := by simp

omit [Fintype D] in
theorem widest {R : Type} (paths : D → Finset R)
    (live : ∀ i, (paths i).Nonempty) (cost : D → R → ℚ) :
    ∃ route : D → R, (∀ i, route i ∈ paths i) ∧
      ∀ i r, r ∈ paths i → cost i (route i) ≤ cost i r := by
  classical
  have h (i : D) := exists_min_image (paths i) (cost i) (live i)
  exact ⟨fun i => (h i).choose,fun i => (h i).choose_spec.1,
    fun i => (h i).choose_spec.2⟩

theorem select [Fintype E] [Nonempty E] [Nonempty D] {R : Type}
    (places : Finset P) (hp : places.Nonempty)
    (paths : P → D → Finset R) (live : ∀ p ∈ places, ∀ i, (paths p i).Nonempty)
    (load : P → D → R → E → ℚ) (pos : ∀ p i r e, 0 ≤ load p i r e) :
    ∃ p ∈ places, ∃ route : D → R, (∀ i, route i ∈ paths p i) ∧
      ∀ q ∈ places, ∀ alt : D → R, (∀ i, alt i ∈ paths q i) →
        ∀ t, congestion (fun i => load q i (alt i)) t →
          congestion (fun i => load p i (route i)) ((Fintype.card D : ℚ)*t) := by
  classical
  let c := fun p i r => univ.sup' univ_nonempty (load p i r)
  let f := fun p : {p // p ∈ places} =>
    (widest (paths p.val) (live _ p.property) (c p.val)).choose
  have spec (p : {p // p ∈ places}) :=
    (widest (paths p.val) (live _ p.property) (c p.val)).choose_spec
  let score := fun p => univ.sup' univ_nonempty (fun i => c p.val i (f p i))
  have ne : places.attach.Nonempty := by
    obtain ⟨p,h⟩ := hp
    exact ⟨⟨p,h⟩,mem_attach _ _⟩
  obtain ⟨p,_,low⟩ := exists_min_image places.attach score ne
  refine ⟨p.val,p.property,f p,(spec p).1,?_⟩
  intro q hq alt ha t ht
  let v : {p // p ∈ places} := ⟨q,hq⟩
  apply approx (fun a => a ∈ places.attach) (fun a i => load a.val i (f a i)) score p low
    _ v (mem_attach _ _) (fun i => load q i (alt i)) (fun i e => pos _ _ _ e) _ t ht
  · intro i e
    have h : load p.val i (f p i) e ≤ c p.val i (f p i) :=
      le_sup' (f := load p.val i (f p i)) (mem_univ e)
    exact h.trans (le_sup' (f := fun j => c p.val j (f p j)) (mem_univ i))
  · intro z hz
    apply sup'_le
    intro i _
    exact ((spec v).2 i (alt i) (ha i)).trans (sup'_le _ _ (fun e _ => hz i e))
end Remap
namespace Panel
open Finset
variable {E : Type} [Fintype E]
theorem cut (flow cap : E → ℚ) (d r : ℚ) (hr : 0 ≤ r)
    (cross : d ≤ ∑ i, flow i) (fit : ∀ i, flow i*r ≤ cap i) :
    d*r ≤ ∑ i, cap i := by
  calc
    _ ≤ (∑ i, flow i)*r := mul_le_mul_of_nonneg_right cross hr
    _ = ∑ i, flow i*r := Finset.sum_mul _ _ _
    _ ≤ _ := sum_le_sum fun i _ => fit i

theorem mesh (b h : ℚ) (hb : 0 ≤ b) (hh : 0 ≤ h) (ub : b ≤ 1) :
    (0 ≤ rate b h ∧ rate b h ≤ h ∧ 1024*rate b h ≤ b ∧ 1024*rate b h ≤ 1) ∧
    ∀ (load : Fin 16 → ℚ) (r : ℚ), 0 ≤ r → r ≤ h →
      16384 ≤ ∑ i, load i → (∀ i, load i*r ≤ b) → r ≤ rate b h := by
  constructor
  · unfold rate
    have l := min_le_left (b/1024) h
    exact ⟨le_min (by linarith) hh,min_le_right _ _,by linarith,by linarith⟩
  intro load r hr th demand fit
  have g := cut load (fun _ => b) 16384 r hr demand fit
  have eq : (∑ _ : Fin 16, b) = 16*b := by simp
  rw [eq] at g
  exact le_min (by linarith) th

theorem reduction (b h r : ℚ) (ub : 16*b ≤ 1)
    :
    (r ≤ h ∧ r/16 ≤ b ∧ r ≤ 1) ↔ r ≤ min (16*b) h := by
  rw [le_min_iff]
  constructor
  · rintro ⟨l,g,_⟩
    exact ⟨by linarith,l⟩
  rintro ⟨l,g⟩
  exact ⟨g,by linarith,by linarith⟩
theorem loss (e : ℚ) (he : 0 < e) :
    ∃ b : ℚ, 0 < b ∧ b ≤ 1 ∧ 1024*rate b 1 < e ∧ 16*b < e := by
  let b := min (e/32) (1/32)
  have hb : 0 < b := lt_min (by linarith) (by norm_num)
  have small : b ≤ e/32 := min_le_left _ _
  have ub : b ≤ 1/32 := min_le_right _ _
  have h := (mesh b 1 hb.le (by norm_num) (by linarith)).1.2.2.1
  exact ⟨b,hb,by linarith,by linarith,by linarith⟩
end Panel
namespace Design
variable {E : Type} [DecidableEq E]
theorem test (p : Plan E) (T r : ℚ) (H k : ℕ)
    (ok : ∀ h ∈ p.heat, 0 ≤ h.2) :
    check p T r H k = true ↔ fits p T r H k := by
  have nonneg : ∀ x ∈ constraints p T, 0 ≤ x.1 := by
    intro x hx
    rcases List.mem_append.mp hx with a|b
    · obtain ⟨h,l,rfl⟩ := List.mem_map.mp a
      exact ok h l
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp b
      exact Nat.cast_nonneg _
  simp only [check, Bool.and_eq_true,decide_eq_true_eq,Escape.hardware, fits,
    and_assoc,clip,List.all_eq_true,limits]
  have splitEq : ∀ x ∈ constraints p T,
      (if x.1 = 0 then 0 ≤ x.2 else r ≤ x.2/x.1) ↔ x.1*r ≤ x.2 := by
    intro x hx
    split
    · rename_i e
      simp [e]
    · rename_i e
      rw [le_div_iff₀ (lt_of_le_of_ne (nonneg x hx) (Ne.symm e)),mul_comm]
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun hx => splitEq x hx))

theorem robust (scenarios : List (List (Plan E))) (T r : ℚ) (H k : ℕ)
    (ok : ∀ ps ∈ scenarios, ∀ p ∈ ps, ∀ h ∈ p.heat, 0 ≤ h.2) :
    (scenarios.all fun ps => ps.any fun p => check p T r H k) = true ↔
      ∀ ps ∈ scenarios, ∃ p ∈ ps, fits p T r H k := by
  simp only [List.all_eq_true,List.any_eq_true]
  constructor
  · intro f ps hs
    obtain ⟨p,hp,c⟩ := f ps hs
    exact ⟨p,hp,(test p T r H k (ok ps hs p hp)).mp c⟩
  · intro f ps hs
    obtain ⟨p,hp,c⟩ := f ps hs
    exact ⟨p,hp,(test p T r H k (ok ps hs p hp)).mpr c⟩
end Design
theorem combined : OpenProblem :=
  ⟨@Escape.minimum,
   @Escape.missing,
   @Escape.hardware,
   @Hub.acyclic,
   @Hub.gridTurn,
   @Remap.select,
   @Panel.mesh,
   @Panel.reduction,
   @Panel.loss,
   @Design.robust⟩
end Boundless.Curated.CS_A_ARCH_0045

theorem BR.solution : Boundless.Curated.CS_A_ARCH_0045.OpenProblem := Boundless.Curated.CS_A_ARCH_0045.combined
