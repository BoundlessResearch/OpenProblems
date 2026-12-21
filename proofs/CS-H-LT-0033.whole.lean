import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Boundless.Problems.Curated.SortingFromCounterexamplesGap
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Finset Boundless.Problems.Curated.SortingFromCounterexamplesGap
namespace Stair
abbrev SeqZ := ℕ → ℤ
def diff (w : SeqZ) (j : ℕ) := w (j+1) - w j
def D (w : SeqZ) : ℕ → SeqZ
  | 0 => w
  | t+1 => diff (diff (D w t))
def pref (w : SeqZ) (j : ℕ) : ℤ := ∑ i ∈ range j, w i
lemma dp (w : SeqZ) : diff (pref w) = w := by
  funext i; simp [diff,pref,sum_range_succ]

variable {n : ℕ}
abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
abbrev Lab (n : ℕ) := ℕ → ℕ → Fin n
def Rich (G : PermN n → Prop) (a : Lab n) (t h : ℕ) (S : Finset ℕ) :=
  ∀ w : SeqZ, ∃ p, G p ∧ ∀ r < h, ∀ i ∈ S, ∀ j ∈ S, D w r i < D w r j →
    p.symm (a (t+r) i) < p.symm (a (t+r) j)
def Before (s i j : ℕ) := (i < s ∧ j < s ∧ i < j) ∨
    (s ≤ i ∧ s ≤ j ∧ i < j) ∨ (s ≤ i ∧ j < s)
def Cycle (a : Lab n) (t : ℕ) (S : Finset ℕ) (s : ℕ) (p : PermN n) :=
  ∀ i ∈ S, ∀ j ∈ S, Before s i j → p.symm (a t i) < p.symm (a t j)

lemma locality (x y : SeqZ) (h j : ℕ) (eq : ∀ i, j ≤ i → i ≤ j+2*h → x i = y i) :
    D x h j = D y h j := by
  induction h generalizing j with
  | zero => exact eq _ le_rfl (by omega)
  | succ h ih =>
    simp only [D,diff]
    rw [ih j (by intros;apply eq <;> omega),ih (j+1) (by intros;apply eq <;> omega),
        ih (j+1+1) (by intros;apply eq <;> omega)]

lemma shift (w : SeqZ) (h : ℕ) : D w (h+1) = D (diff (diff w)) h := by
  induction h with
  | zero => rfl
  | succ h ih => change diff (diff (D w (h+1))) = _; rw [ih];rfl

lemma descend {G : PermN n → Prop} {a : Lab n} {t h : ℕ} {S : Finset ℕ}
    (rich : Rich G a t (h+1) S) (s : ℕ) :
    ∃ S' : Finset ℕ, S.card ≤ S'.card + 2*(h+1) ∧
      Rich (fun p => G p ∧ Cycle a t S s p) a (t+1) h S' := by
  let E := Ico (s-2*(h+1)) s
  refine ⟨S \ E,?_,?_⟩
  · have c : E.card ≤ 2*(h+1) := by unfold E;rw [Nat.card_Ico];omega
    have := card_le_card (show S ⊆ (S \ E) ∪ E from by
      intro i hi;by_cases e : i ∈ E <;> simp [e,hi])
    have := card_union_le (S \ E) E
    omega
  intro w
  let b := pref (pref w)
  let A := S.sup (fun i => (b i).natAbs)
  let B := S.sup id
  let step : ℤ := 2*(A:ℤ)+1
  let x := fun i : ℕ => b i + step * (i:ℤ) + (if i < s then step * ((B:ℤ)+1) else 0)
  obtain ⟨p,hp,hp'⟩ := rich x
  refine ⟨p,⟨hp,?_⟩,?_⟩
  · intro i hi j hj e
    have bi : (b i).natAbs ≤ A := le_sup (f := fun l => (b l).natAbs) hi
    have bj : (b j).natAbs ≤ A := le_sup (f := fun l => (b l).natAbs) hj
    have im : i ≤ B := le_sup (f := id) hi
    apply hp' 0 (by omega) i hi j hj
    change x i < x j
    have pos : 0 < step := by unfold step;omega
    have gap : b i < b j + step := by unfold step;omega
    unfold x
    rcases e with ⟨l,r,k⟩|⟨l,r,k⟩|⟨l,r⟩
    · rw [ite_eq_left l,ite_eq_left r]
      linarith [mul_le_mul_of_nonneg_left (by omega : (i:ℤ)+1 ≤ j) pos.le]
    · rw [ite_eq_right (not_lt.mpr l),ite_eq_right (not_lt.mpr r)]
      linarith [mul_le_mul_of_nonneg_left (by omega : (i:ℤ)+1 ≤ j) pos.le]
    · rw [ite_eq_right (not_lt.mpr l),ite_eq_left r]
      linarith [mul_le_mul_of_nonneg_left (by omega : (i:ℤ) ≤ B+j) pos.le]
  · have same (r : ℕ) (hr : r < h) (i : ℕ) (hi : i ∈ S \ E) :
        D x (r+1) i = D w r i := by
      rw [shift]
      apply locality
      intro l hl hu
      have e := (mem_sdiff.mp hi).2
      simp only [E,mem_Ico] at e
      have z : diff (diff b) l = w l := by unfold b; rw [dp,dp]
      rw [← z]
      simp only [diff,x]
      split_ifs <;> first | omega | (push_cast;ring)
    intro r hr i hi j hj e
    rw [show t+1+r=t+(r+1) by omega]
    apply hp' _ (by omega) _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1
    rw [same _ hr _ hi,same _ hr _ hj];exact e

lemma predecessor (A : Finset ℕ) (j : ℕ) (hj : j ∈ A) (_ha : 1 < A.card) :
    ∃ i ∈ A, ∀ s ∈ A, s ≠ j → Before s i j := by
  by_cases h : (A.filter (· < j)).Nonempty
  · let i := (A.filter (· < j)).max' h
    have e := mem_filter.mp (max'_mem _ h)
    refine ⟨i,e.1,?_⟩
    intro s hs ne
    by_cases l : s < j
    · exact Or.inr (Or.inl ⟨le_max' _ s (mem_filter.mpr ⟨hs,l⟩),l.le,e.2⟩)
    · exact Or.inl ⟨by omega,by omega,e.2⟩
  · have ne : A.Nonempty := ⟨j,hj⟩
    refine ⟨A.max' ne,max'_mem _ ne,?_⟩
    intro s hs neq
    have ns : ¬s < j := fun e => h ⟨s,mem_filter.mpr ⟨hs,e⟩⟩
    exact Or.inr (Or.inr ⟨le_max' _ s hs,by omega⟩)

lemma eliminate (T : CounterexampleTree n) (a : Lab n) (t : ℕ) (S : Finset ℕ)
    (G : PermN n → Prop) (K : ℕ)
    (wit : ∀ s ∈ S, ∃ p, G p ∧ Cycle a t S s p)
    (lb : ∀ s ∈ S, ∀ U : CounterexampleTree n,
      (∀ p, G p ∧ Cycle a t S s p → TreeSucceedsFor p U) → K ≤ U.depth)
    (A : Finset ℕ) (ha : A.Nonempty) (sub : A ⊆ S)
    (ok : ∀ s ∈ A, ∀ p, G p ∧ Cycle a t S s p → TreeSucceedsFor p T) :
    K + A.card ≤ T.depth + 1 := by
  induction T generalizing A with
  | done g =>
    obtain ⟨j,hj,hmin⟩ := exists_min_image A (fun i => g.symm (a t i)) ha
    have b := lb j (sub hj) _ (ok j hj)
    by_cases h : 1 < A.card
    · obtain ⟨i,hi,pre⟩ := predecessor A j hj h
      obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (A.erase j).card by rw [card_erase_of_mem hj];omega)
      obtain ⟨ne,mem⟩ := mem_erase.mp hs
      obtain ⟨p,hp⟩ := wit s (sub mem)
      have eq : g = p := by simpa only [TreeSucceedsFor] using ok s mem p hp
      subst p
      exact (not_lt.mpr (hmin i hi) (hp.2 _ (sub hi) _ (sub hj) (pre _ mem ne))).elim
    · omega
  | query g next ih =>
    obtain ⟨j,hj,hmin⟩ := exists_min_image A (fun i => g.symm (a t i)) ha
    by_cases h : 1 < A.card
    · obtain ⟨i,hi,pre⟩ := predecessor A j hj h
      have c := card_erase_of_mem hj
      have step := ih (a t i,a t j) (A.erase j) (card_pos.mp (by omega))
        ((erase_subset _ _).trans sub) (by
          intro s hs p hp
          obtain ⟨ne,mem⟩ := mem_erase.mp hs
          have e := hp.2 _ (sub hi) _ (sub hj) (pre _ mem ne)
          have m := hmin i hi
          have z := ok s mem p hp
          rw [TreeSucceedsFor] at z
          rcases z with eq|z
          · subst p; exact (not_lt.mpr m e).elim
          · exact z _ _ e (lt_of_le_of_ne m (fun eq => e.ne (congrArg p.symm (g.symm.injective eq.symm)))) )
      have l := le_sup (s := univ) (f := fun u => (next u).depth) (mem_univ (a t i,a t j))
      rw [CounterexampleTree.depth]
      omega
    · have b := lb j (sub hj) _ (ok j hj)
      omega

lemma many (h m : ℕ) (a : Lab n) (t : ℕ) (S : Finset ℕ)
    (G : PermN n → Prop) (rich : Rich G a t h S)
    (size : m+1+h*(h+1) ≤ S.card) (T : CounterexampleTree n)
    (ok : ∀ p, G p → TreeSucceedsFor p T) : h*m ≤ T.depth := by
  induction h generalizing t S G T with
  | zero => simp
  | succ h ih =>
    have wit (s) (_ : s ∈ S) : ∃ p, G p ∧ Cycle a t S s p := by
      obtain ⟨_,_,r⟩ := descend rich s
      obtain ⟨p,hp,_⟩ := r (fun _ => 0)
      exact ⟨p,hp⟩
    have b := eliminate T a t S G (h*m) wit (by
      intro s _ U hu
      obtain ⟨B,hb,r⟩ := descend rich s
      exact ih _ B _ r (by nlinarith) U hu) S (card_pos.mp (by omega)) (Subset.refl _)
        (fun _ _ p hp => ok p hp.1)
    nlinarith

lemma linear (d t j : ℕ) (h : j+2*t < d) :
    ∃ v : Fin d → ℝ, ∀ w : SeqZ,
      ∑ i, (w i.val : ℝ) * v i = (D w t j : ℝ) := by
  induction t generalizing j with
  | zero =>
    refine ⟨fun i => if i = (⟨j,by omega⟩ : Fin d) then 1 else 0,fun w => ?_⟩
    simp [mul_ite,D]
  | succ t ih =>
    obtain ⟨u,hu⟩ := ih j (by omega)
    obtain ⟨v,hv⟩ := ih (j+1) (by omega)
    obtain ⟨z,hz⟩ := ih (j+1+1) (by omega)
    refine ⟨fun i => z i - v i - (v i - u i),fun w => ?_⟩
    simp only [mul_sub,sum_sub_distrib,hu,hv,hz,D,diff,Int.cast_sub]

lemma realize {d : ℕ} (v : Fin n → Fin d → ℝ) (z : Fin n → ℤ)
    (u : Fin d → ℝ) (hz : ∀ i, ∑ l, u l * v i l = (z i : ℝ)) :
    ∃ p : PermN n, (∃ w, InducesRanking (fun i => Fin.cons (i.val:ℝ) (v i)) w p) ∧
        ∀ i j, z i < z j → p.symm i < p.symm j := by
  let g := fun i : Fin n => (i.val:ℤ) + (n:ℤ) * z i
  have less (i j : Fin n) (h : z i < z j) : g i < g j := by
    unfold g
    have e := mul_le_mul_of_nonneg_left (show z i + 1 ≤ z j by omega) (Int.natCast_nonneg n)
    linarith [show (i.val:ℤ) < n by omega,show 0 ≤ (j.val:ℤ) by omega]
  have inj : Function.Injective g := by
    intro i j e
    rcases lt_trichotomy (z i) (z j) with h|h|h
    · exact ((less _ _ h).ne e).elim
    · unfold g at e;rw [h] at e;exact Fin.ext (by omega)
    · exact ((less _ _ h).ne e.symm).elim
  let p := Tuple.sort g
  have mono : StrictMono (g ∘ p) := (Tuple.monotone_sort g).strictMono_of_injective
    (inj.comp p.injective)
  let w : Fin (d+1) → ℝ := Fin.cons 1 (fun l => (n:ℝ) * u l)
  have dot (i : Fin n) : ∑ l, w l * (Fin.cons (i.val:ℝ) (v i) : Fin (d+1) → ℝ) l = (g i:ℝ) := by
    rw [Fin.sum_univ_succ]
    simp [w,g,mul_assoc,← mul_sum,hz]
  refine ⟨p,⟨w,?_⟩,?_⟩
  · intro i j h
    rw [dot,dot]
    exact_mod_cast (show g (p i) < g (p j) from mono h)
  · intro i j h
    apply mono.lt_iff_lt.mp
    simpa using less i j h

lemma construction (m h : ℕ) (hm : 0 < m) (hh : 0 < h) :
    ∃ P : Fin (h*m) → Fin (m+2*h+1) → ℝ, ∃ a : Lab (h*m),
      Rich (fun p => ∃ w, InducesRanking P w p) a 0 h (range m) := by
  let e : Fin (h*m) ≃ Fin h × Fin m := finProdFinEquiv.symm
  have lin (i : Fin (h*m)) := linear (m+2*h) (e i).1.val (e i).2.val (by omega)
  choose v hv using lin
  let a : Lab (h*m) := fun r i => if ok : r < h ∧ i < m then
    e.symm (⟨r,ok.1⟩,⟨i,ok.2⟩) else ⟨0,Nat.mul_pos hh hm⟩
  refine ⟨fun i => Fin.cons (i.val:ℝ) (v i),a,?_⟩
  intro w
  let z := fun i => D w (e i).1.val (e i).2.val
  obtain ⟨p,hp,l⟩ := realize v z (fun i => (w i.val:ℝ)) (fun i => hv i w)
  refine ⟨p,hp,?_⟩
  intro r hr i hi j hj lt
  apply l
  simp [z,a,hr,mem_range.mp hi,mem_range.mp hj,lt]

lemma hard (h : ℕ) (hh : 2 ≤ h) :
    ∃ P : Fin (h*(4*h^2)) → Fin (4*h^2+2*h+1) → ℝ,
      ∀ T : CounterexampleTree (h*(4*h^2)),
      (∀ w p, InducesRanking P w p → TreeSucceedsFor p T) → h*h^2 ≤ T.depth := by
  obtain ⟨P,a,r⟩ := construction (4*h^2) h (by positivity) (by omega)
  refine ⟨P,fun T ok => many h (h^2) a 0 _ _ r ?_ T ?_⟩
  · rw [card_range];nlinarith
  · rintro p ⟨w,hw⟩; exact ok w p hw

lemma growth (C : ℝ) (hc : 0 < C) :
    ∃ h : ℕ, 2 ≤ h ∧ C * ((4*h^2+2*h+1 : ℕ):ℝ) *
      Real.log ((h*(4*h^2) : ℕ):ℝ) < ((h*h^2 : ℕ):ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (70*C+2)
  have hk' : (2:ℝ) < k := by linarith
  have hn : 2 < k := by exact_mod_cast hk'
  have hh : 2 ≤ k^2 := by nlinarith
  refine ⟨k^2,hh,?_⟩
  push_cast
  have two : (2:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hh
  have lg : Real.log ((k:ℝ)^2 * (4*((k:ℝ)^2)^2)) ≤ 10 * k := by
    calc
      _ ≤ Real.log ((k:ℝ)^10) := by
        apply Real.log_le_log (by positivity)
        have h4 : 4 ≤ (k:ℝ)^4 := by nlinarith [sq_nonneg ((k:ℝ)^2-2)]
        nlinarith only [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (k:ℝ)^6)]
      _ ≤ _ := by
        rw [Real.log_pow]
        norm_num
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < (k:ℝ))]
  have bd : 4*((k:ℝ)^2)^2+2*(k:ℝ)^2+1 ≤ 7*((k:ℝ)^2)^2 := by
    nlinarith [sq_nonneg ((k:ℝ)^2-2)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left lg (by positivity))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bd hc.le)
    (by positivity : 0 ≤ 10*(k:ℝ)))
  nlinarith only [mul_lt_mul_of_pos_right (show 70*C < (k:ℝ) by linarith)
    (by positivity : 0 < (k:ℝ)^5)]

end Stair

theorem BR.disproof : ¬ (Boundless.Problems.Curated.SortingFromCounterexamplesGap.Goal) := by
  rintro ⟨C,hc,alg⟩
  obtain ⟨h,hh,gap⟩ := Stair.growth C hc
  obtain ⟨P,hp⟩ := Stair.hard h hh
  obtain ⟨T,small,ok⟩ := alg _ _ (by nlinarith [show 1 ≤ h^2 by nlinarith]) (by omega) P
  have big := hp T ok
  exact (not_lt.mpr (show ((h*h^2 : ℕ):ℝ) ≤ T.depth by exact_mod_cast big)) (small.trans_lt gap)

theorem BR.solution : ¬ (Boundless.Problems.Curated.SortingFromCounterexamplesGap.Goal) := by
  exact BR.disproof
