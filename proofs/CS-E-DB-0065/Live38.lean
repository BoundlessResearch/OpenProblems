import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.WholeCut
open Bank Packed Plane Rows SIMD Missing Transfer Finset Quota
namespace Live38
variable {P : Col → Pattern} {K : List ℕ} {n r z : ℕ} {s : Load}

def dropBits (m bits : ℕ) := m ^^^ (m &&& bits)

theorem survives {m i bits : ℕ} (h : m.testBit i = true) (d : bits.testBit i = false) :
    (dropBits m bits).testBit i = true := by
  rw [dropBits,Nat.testBit_xor,Nat.testBit_and,h,d]
  rfl

theorem select (table : ℕ → Cut) (m : r < 66) (c : complete z (univ.image P))
    (l : state (univ.image P) z K s) (b0 : b ∈ K) (z0 : z ∈ K)
    (h : twice (univ.image P)) (u : (used (a::K)).testBit r = false)
    (ph : feasible P) (v : within (univ.image P) (a::K)) (d : (a::K).Nodup)
    (t : (a::K).length + n = 11) (k q bits : ℕ)
    (ok : ∀ i j, actual (univ.image P) z i → actual (univ.image P) z j →
      column i ∉ a::K → column j ∉ a::K → column i ≠ column j →
      bits.testBit i = false ∨ bits.testBit j = false) :
    let M := prune table n (used (a::K)) (both (a::K)) k (avail s r) q
    ∃ i, actual (univ.image P) z i ∧ column i ∉ K ∧ (dropBits M bits).testBit i = true := by
  obtain ⟨x,hx,y,hy,dxy,p,w⟩ := h r m
  have no (x : ℕ) (e : x.testBit r = true) : x ∉ a::K :=
    fun he => Bool.false_ne_true (u.symm.trans (usage.mpr ⟨_,he,e⟩))
  obtain ⟨i,hi,rfl,a1⟩ := showBit m c l b0 z0 hx p (no x p)
  obtain ⟨j,hj,rfl,a2⟩ := showBit m c l b0 z0 hy w (no y w)
  rcases ok i j hi hj (no _ p) (no _ w) dxy with left|right
  · exact ⟨i,hi,fun e => no _ p (List.mem_cons_of_mem _ e),
      survives (safe table k q ph v d t hi.1 hx (no _ p) a1) left⟩
  · exact ⟨j,hj,fun e => no _ w (List.mem_cons_of_mem _ e),
      survives (safe table k q ph v d t hj.1 hy (no _ w) a2) right⟩

theorem edge (g : good (univ.image P)) (v : within (univ.image P) K)
    {f : ℕ} (hf : f < 66) (active : (used K).testBit f = true)
    (i j : ℕ) (hi : actual (univ.image P) z i) (hj : actual (univ.image P) z j)
    (pi : column i ∉ K) (pj : column j ∉ K) (ne : column i ≠ column j) :
    (row f).testBit i = false ∨ (row f).testBit j = false := by
  have h := congrArg (fun x : ℕ => x.testBit f) (noneShared g v hi.2.1 pi hj.2.1 pj ne)
  simp only [Nat.testBit_and,active,Nat.zero_testBit,Bool.true_and] at h
  rw [Plane.correct hf hi.1,Plane.correct hf hj.1]
  exact Bool.and_eq_false_iff.mp h

def halfMask (n U V : ℕ) (c : Cut) :=
  let r := spare n U V c
  if r ≤ 2 then c.three else if r ≤ 4 then c.four else 0

theorem cut (ph : feasible P) (v : within (univ.image P) K) (d : K.Nodup)
    (t : K.length + n = 11) (c : Cut)
    (i j : ℕ) (hi : actual (univ.image P) z i) (hj : actual (univ.image P) z j)
    (pi : column i ∉ K) (pj : column j ∉ K) (ne : column i ≠ column j) :
    (halfMask n (used K) (both K) c).testBit i = false ∨
    (halfMask n (used K) (both K) c).testBit j = false := by
  obtain ⟨S,e,a1,a2,a3,a4⟩ := c.spec
  have bd := Adaptive.filterStep (.inr e) ph (extend hi.2.1 v) hj.2.1
    (by simp [ne.symm,pj])
  rw [Adaptive.spend,List.toFinset_cons,sum_insert (by simpa),← Adaptive.spend] at bd
  have obs : Adaptive.measured S (used K) + Adaptive.measured S (both K) ≤
      Adaptive.spend S K + K.length * (S.card-4) := by
    obtain ⟨U,V,a',b',h1,h2,h3⟩ := Adaptive.exposure (.inr e) ph v d
    rw [h1,h2,Adaptive.counts (.inr e) a',Adaptive.counts (.inr e) b']
    exact h3
  unfold Adaptive.measured at obs
  unfold Adaptive.unitCost at bd
  rw [e,← a1] at bd obs
  have fi := Plane.full i hi.1 a2
  have fj := Plane.full j hj.1 a2
  rw [Nat.and_comm c.key] at fi fj
  have mi := Quota.mono (column i &&& c.key) 4 66 (by decide)
  have mj := Quota.mono (column j &&& c.key) 4 66 (by decide)
  unfold halfMask
  rw [eqUsed _ _ _ ph v d]
  by_cases tiny : Quota.room n (used K) (both K) c ≤ 2
  · simp only [ite_eq_left tiny,a3]
    unfold Quota.room at tiny
    by_contra! bad
    have := fi.2.2.1.mp (by simpa using bad.1)
    have := fj.2.2.1.mp (by simpa using bad.2)
    omega
  simp only [ite_eq_right tiny]
  by_cases small : Quota.room n (used K) (both K) c ≤ 4
  · simp only [ite_eq_left small,a4]
    unfold Quota.room at small
    by_contra! bad
    have := fi.2.2.2.mp (by simpa using bad.1)
    have := fj.2.2.2.mp (by simpa using bad.2)
    omega
  simp [small]
end Live38
