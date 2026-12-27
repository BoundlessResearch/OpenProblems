import Boundless.Problems.Curated.BwiTuringFixedPointCombinator

namespace BR.BwiTuringAux
open Boundless.Problems.Curated.BwiTuringFixedPointCombinator

abbrev RT := Relation.ReflTransGen Step

/-! Counting `var 0` and variable occurrence -/

def cnt : Term → Nat
  | .var 0 => 1
  | .var (_ + 1) => 0
  | .combB => 0
  | .combW => 0
  | .combI => 0
  | .app a b => cnt a + cnt b

def NoV (n : Nat) : Term → Prop
  | .var i => i ≠ n
  | .combB => True
  | .combW => True
  | .combI => True
  | .app a b => NoV n a ∧ NoV n b

theorem cnt_mono {t t' : Term} (h : Step t t') : cnt t ≤ cnt t' := by
  induction h <;> simp only [cnt] at * <;> omega

theorem cnt_mono_rt {t t' : Term} (h : RT t t') : cnt t ≤ cnt t' := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans ih (cnt_mono hs)

theorem noV_step {n : Nat} {t t' : Term} (h : Step t t') : NoV n t → NoV n t' := by
  induction h with
  | redB x y z =>
    intro hn
    obtain ⟨⟨⟨-, hx⟩, hy⟩, hz⟩ := hn
    exact ⟨hx, hy, hz⟩
  | redW x y =>
    intro hn
    obtain ⟨⟨-, hx⟩, hy⟩ := hn
    exact ⟨⟨hx, hy⟩, hy⟩
  | redI x =>
    intro hn
    obtain ⟨-, hx⟩ := hn
    exact hx
  | congL _ ih =>
    intro hn
    obtain ⟨h1, h2⟩ := hn
    exact ⟨ih h1, h2⟩
  | congR _ ih =>
    intro hn
    obtain ⟨h1, h2⟩ := hn
    exact ⟨h1, ih h2⟩

theorem noV_rt {n : Nat} {t t' : Term} (h : RT t t') (hn : NoV n t) : NoV n t' := by
  induction h with
  | refl => exact hn
  | tail _ hs ih => exact noV_step hs ih

theorem closed_cnt : ∀ {t : Term}, t.IsClosed → cnt t = 0
  | .var _, h => False.elim h
  | .combB, _ => rfl
  | .combW, _ => rfl
  | .combI, _ => rfl
  | .app a b, h => by
    have h' : a.IsClosed ∧ b.IsClosed := h
    simp only [cnt, closed_cnt h'.1, closed_cnt h'.2]

theorem closed_noV (n : Nat) : ∀ {t : Term}, t.IsClosed → NoV n t
  | .var _, h => False.elim h
  | .combB, _ => trivial
  | .combW, _ => trivial
  | .combI, _ => trivial
  | .app a b, h => by
    have h' : a.IsClosed ∧ b.IsClosed := h
    exact ⟨closed_noV n h'.1, closed_noV n h'.2⟩

/-! Congruence -/

theorem rt_appL {a a' b : Term} (h : RT a a') : RT (.app a b) (.app a' b) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (.congL hs)

theorem rt_appR {a b b' : Term} (h : RT b b') : RT (.app a b) (.app a b') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (.congR hs)

/-! Combs -/

def comb : List Term → Term → Term
  | [], t => t
  | e :: L, t => .app e (comb L t)

theorem rt_comb (L : List Term) {t t' : Term} (h : RT t t') : RT (comb L t) (comb L t') := by
  induction L with
  | nil => exact h
  | cons e L ih => exact rt_appR ih

theorem cnt_comb_ge (L : List Term) (t : Term) : cnt t ≤ cnt (comb L t) := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons e L ih => simp only [comb, cnt]; omega

theorem cnt_comb_x (L : List Term) : 1 ≤ cnt (comb L (.var 0)) :=
  cnt_comb_ge L (.var 0)

theorem comb_x_not_closed : ∀ (G : List Term), ¬ (comb G (.var 0)).IsClosed
  | [], h => h
  | e :: G, h => by
    have h' : e.IsClosed ∧ (comb G (.var 0)).IsClosed := h
    exact comb_x_not_closed G h'.2

/-! Lemma OS: one step on an x-comb -/

theorem os : ∀ (L : List Term) (w : Term), Step (comb L (.var 0)) w →
    (∃ L', w = comb L' (.var 0) ∧ ∀ v, RT (comb L v) (comb L' v)) ∨
    (∃ L1 a L2, w = comb L1 (.app (.app a (comb L2 (.var 0))) (comb L2 (.var 0)))
      ∧ cnt (comb L (.var 0)) < cnt w) := by
  intro L
  induction L with
  | nil => intro w h; cases h
  | cons e L ih =>
    intro w h
    simp only [comb] at h ⊢
    generalize hR : comb L (.var 0) = R at h
    cases h with
    | redB p q r =>
      subst hR
      exact Or.inl ⟨p :: q :: L, rfl, fun v => .single (Step.redB _ _ _)⟩
    | redW p r =>
      subst hR
      refine Or.inr ⟨[], p, L, rfl, ?_⟩
      have := cnt_comb_x L
      simp only [cnt]
      omega
    | redI r =>
      subst hR
      exact Or.inl ⟨L, rfl, fun v => .single (Step.redI _)⟩
    | congL hs =>
      subst hR
      exact Or.inl ⟨_ :: L, rfl, fun v => .single (Step.congL hs)⟩
    | congR hs =>
      subst hR
      rcases ih _ hs with ⟨L', rfl, hv⟩ | ⟨L1, a, L2, rfl, hc⟩
      · exact Or.inl ⟨e :: L', rfl, fun v => rt_appR (hv v)⟩
      · refine Or.inr ⟨e :: L1, a, L2, rfl, ?_⟩
        simp only [cnt]
        omega

/-! Lemma A -/

theorem lemA {L : List Term} {u : Term} (h : RT (comb L (.var 0)) u) :
    (∃ L', u = comb L' (.var 0) ∧ ∀ v, RT (comb L v) (comb L' v)) ∨
    (∃ L1 a L2, RT (comb L1 (.app (.app a (comb L2 (.var 0))) (comb L2 (.var 0)))) u) := by
  induction h with
  | refl => exact Or.inl ⟨L, rfl, fun v => .refl⟩
  | tail _ hs ih =>
    rcases ih with ⟨L', rfl, hv⟩ | ⟨L1, a, L2, hr⟩
    · rcases os L' _ hs with ⟨L'', rfl, hv'⟩ | ⟨L1, a, L2, rfl, _⟩
      · exact Or.inl ⟨L'', rfl, fun v => (hv v).trans (hv' v)⟩
      · exact Or.inr ⟨L1, a, L2, .refl⟩
    · exact Or.inr ⟨L1, a, L2, hr.tail hs⟩

/-! Lemma B -/

theorem stepB : ∀ (P G F : List Term) (w : Term),
    Step (comb P (.app (comb G (.var 0)) (comb F (.var 0)))) w →
    cnt w ≤ cnt (comb P (.app (comb G (.var 0)) (comb F (.var 0)))) →
    ∃ P' G' F', w = comb P' (.app (comb G' (.var 0)) (comb F' (.var 0))) ∧
      (∀ v, RT (comb P (.app (comb G (.var 0)) v)) (comb P' (.app (comb G' (.var 0)) v))) ∧
      (∀ v, RT (comb F v) (comb F' v)) := by
  intro P
  induction P with
  | nil =>
    intro G F w h hc
    simp only [comb] at h hc ⊢
    generalize hE : comb G (.var 0) = E at h
    generalize hR : comb F (.var 0) = R at h
    cases h with
    | redB p q r =>
      cases G with
      | nil => simp [comb] at hE
      | cons g G0 =>
        simp only [comb, Term.app.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        subst hR
        exact ⟨[p], G0, F, rfl, fun v => .single (Step.redB _ _ _), fun v => .refl⟩
    | redW p r =>
      exfalso
      have h1 := cnt_comb_x F
      rw [hE, hR] at hc
      rw [hR] at h1
      simp only [cnt] at hc
      omega
    | redI r =>
      cases G with
      | nil => simp [comb] at hE
      | cons g G0 => simp [comb] at hE
    | congL hs =>
      subst hE hR
      rcases os G _ hs with ⟨G'', rfl, _⟩ | ⟨L1, a, L2, rfl, hlt⟩
      · exact ⟨[], G'', F, rfl, fun v => .single (Step.congL hs), fun v => .refl⟩
      · exfalso
        simp only [cnt] at hc
        omega
    | congR hs =>
      subst hE hR
      rcases os F _ hs with ⟨F'', rfl, hv⟩ | ⟨L1, a, L2, rfl, hlt⟩
      · exact ⟨[], G, F'', rfl, fun v => .refl, hv⟩
      · exfalso
        simp only [cnt] at hc
        omega
  | cons e P ih =>
    intro G F w h hc
    simp only [comb] at h hc ⊢
    generalize hRest : comb P (.app (comb G (.var 0)) (comb F (.var 0))) = Rest at h
    cases h with
    | redB p q r =>
      subst hRest
      exact ⟨p :: q :: P, G, F, rfl, fun v => .single (Step.redB _ _ _), fun v => .refl⟩
    | redW p r =>
      exfalso
      have h1 := cnt_comb_ge P (.app (comb G (.var 0)) (comb F (.var 0)))
      have h2 := cnt_comb_x G
      rw [hRest] at hc h1
      simp only [cnt] at hc h1
      omega
    | redI r =>
      subst hRest
      exact ⟨P, G, F, rfl, fun v => .single (Step.redI _), fun v => .refl⟩
    | congL hs =>
      subst hRest
      exact ⟨_ :: P, G, F, rfl, fun v => .single (Step.congL hs), fun v => .refl⟩
    | congR hs =>
      subst hRest
      simp only [cnt] at hc
      obtain ⟨P', G', F', rfl, hp, hf⟩ := ih G F _ hs (by omega)
      exact ⟨e :: P', G', F', rfl, fun v => rt_appR (hp v), hf⟩

theorem lemB {P G F : List Term} {u : Term}
    (h : RT (comb P (.app (comb G (.var 0)) (comb F (.var 0)))) u)
    (hc : cnt u ≤ cnt (comb P (.app (comb G (.var 0)) (comb F (.var 0))))) :
    ∃ P' G' F', u = comb P' (.app (comb G' (.var 0)) (comb F' (.var 0))) ∧
      (∀ v, RT (comb P (.app (comb G (.var 0)) v)) (comb P' (.app (comb G' (.var 0)) v))) ∧
      (∀ v, RT (comb F v) (comb F' v)) := by
  revert hc
  induction h with
  | refl => intro _; exact ⟨P, G, F, rfl, fun v => .refl, fun v => .refl⟩
  | tail hab hs ih =>
    intro hc
    have h1 := cnt_mono_rt hab
    have h2 := cnt_mono hs
    obtain ⟨P', G', F', rfl, hp, hf⟩ := ih (by omega)
    obtain ⟨P'', G'', F'', rfl, hp', hf'⟩ := stepB P' G' F' _ hs (by omega)
    exact ⟨P'', G'', F'', rfl, fun v => (hp v).trans (hp' v), fun v => (hf v).trans (hf' v)⟩

theorem shape {Θ : Term} (hΘ : Θ.IsClosed) {P G F : List Term}
    (h : Term.app (.var 0) (.app Θ (.var 0)) =
      comb P (.app (comb G (.var 0)) (comb F (.var 0)))) :
    P = [] ∧ G = [] ∧ F = [Θ] := by
  cases P with
  | nil =>
    simp only [comb, Term.app.injEq] at h
    obtain ⟨hG, hF⟩ := h
    cases G with
    | cons g G0 => simp [comb] at hG
    | nil =>
      cases F with
      | nil => simp [comb] at hF
      | cons f F0 =>
        simp only [comb, Term.app.injEq] at hF
        obtain ⟨rfl, hF0⟩ := hF
        cases F0 with
        | nil => exact ⟨rfl, rfl, rfl⟩
        | cons f1 F1 => simp [comb] at hF0
  | cons p P0 =>
    simp only [comb, Term.app.injEq] at h
    obtain ⟨_, h⟩ := h
    cases P0 with
    | nil =>
      simp only [comb, Term.app.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact absurd hΘ (comb_x_not_closed G)
    | cons q P1 =>
      simp only [comb, Term.app.injEq] at h
      obtain ⟨_, h⟩ := h
      cases P1 with
      | nil => simp [comb] at h
      | cons r P2 => simp [comb] at h

/-! Parallel reduction and Church–Rosser -/

inductive Par : Term → Term → Prop
  | refl (t : Term) : Par t t
  | app {a a' b b' : Term} : Par a a' → Par b b' → Par (.app a b) (.app a' b')
  | redB {x x' y y' z z' : Term} : Par x x' → Par y y' → Par z z' →
      Par (.app (.app (.app .combB x) y) z) (.app x' (.app y' z'))
  | redW {x x' y y' : Term} : Par x x' → Par y y' →
      Par (.app (.app .combW x) y) (.app (.app x' y') y')
  | redI {x x' : Term} : Par x x' → Par (.app .combI x) x'

theorem par_rt {t s : Term} (h : Par t s) : RT t s := by
  induction h with
  | refl => exact .refl
  | app _ _ iha ihb => exact (rt_appL iha).trans (rt_appR ihb)
  | redB _ _ _ ihx ihy ihz =>
    exact ((rt_appL (rt_appL (rt_appR ihx))).trans
      ((rt_appL (rt_appR ihy)).trans (rt_appR ihz))).tail (Step.redB _ _ _)
  | redW _ _ ihx ihy =>
    exact ((rt_appL (rt_appR ihx)).trans (rt_appR ihy)).tail (Step.redW _ _)
  | redI _ ihx => exact (rt_appR ihx).tail (Step.redI _)

theorem step_par {t s : Term} (h : Step t s) : Par t s := by
  induction h with
  | redB x y z => exact .redB (.refl _) (.refl _) (.refl _)
  | redW x y => exact .redW (.refl _) (.refl _)
  | redI x => exact .redI (.refl _)
  | congL _ ih => exact .app ih (.refl _)
  | congR _ ih => exact .app (.refl _) ih

theorem inv_B {s : Term} (h : Par .combB s) : s = .combB := by
  cases h; rfl

theorem inv_W {s : Term} (h : Par .combW s) : s = .combW := by
  cases h; rfl

theorem inv_I {s : Term} (h : Par .combI s) : s = .combI := by
  cases h; rfl

theorem inv_Bx {x s : Term} (h : Par (.app .combB x) s) :
    ∃ x', s = .app .combB x' ∧ Par x x' := by
  cases h with
  | refl => exact ⟨x, rfl, .refl _⟩
  | app ha hb => cases ha; exact ⟨_, rfl, hb⟩

theorem inv_Wx {x s : Term} (h : Par (.app .combW x) s) :
    ∃ x', s = .app .combW x' ∧ Par x x' := by
  cases h with
  | refl => exact ⟨x, rfl, .refl _⟩
  | app ha hb => cases ha; exact ⟨_, rfl, hb⟩

theorem inv_Bxy {x y s : Term} (h : Par (.app (.app .combB x) y) s) :
    ∃ x' y', s = .app (.app .combB x') y' ∧ Par x x' ∧ Par y y' := by
  cases h with
  | refl => exact ⟨x, y, rfl, .refl _, .refl _⟩
  | app ha hb =>
    obtain ⟨x', rfl, hx⟩ := inv_Bx ha
    exact ⟨x', _, rfl, hx, hb⟩

theorem par_diamond {t s1 : Term} (h1 : Par t s1) :
    ∀ {s2 : Term}, Par t s2 → ∃ d, Par s1 d ∧ Par s2 d := by
  induction h1 with
  | refl t => intro s2 h2; exact ⟨s2, h2, .refl _⟩
  | @app a a1 b b1 ha hb iha ihb =>
    intro s2 h2
    cases h2 with
    | refl => exact ⟨_, .refl _, .app ha hb⟩
    | app ha2 hb2 =>
      obtain ⟨da, hda1, hda2⟩ := iha ha2
      obtain ⟨db, hdb1, hdb2⟩ := ihb hb2
      exact ⟨_, .app hda1 hdb1, .app hda2 hdb2⟩
    | @redB x x2 y y2 z z2 hx2 hy2 hz2 =>
      obtain ⟨da, hda1, hda2⟩ := iha (.app (.app (.refl _) hx2) hy2)
      obtain ⟨db, hdb1, hdb2⟩ := ihb hz2
      obtain ⟨x3, y3, rfl, hx3, hy3⟩ := inv_Bxy hda2
      obtain ⟨x1, y1, rfl, hx1, hy1⟩ := inv_Bxy ha
      obtain ⟨x4, y4, he, hx4, hy4⟩ := inv_Bxy hda1
      cases he
      exact ⟨_, .redB hx4 hy4 hdb1, .app hx3 (.app hy3 hdb2)⟩
    | @redW x x2 y y2 hx2 hy2 =>
      obtain ⟨da, hda1, hda2⟩ := iha (.app (.refl _) hx2)
      obtain ⟨db, hdb1, hdb2⟩ := ihb hy2
      obtain ⟨x3, rfl, hx3⟩ := inv_Wx hda2
      obtain ⟨x1, rfl, hx1⟩ := inv_Wx ha
      obtain ⟨x4, he, hx4⟩ := inv_Wx hda1
      cases he
      exact ⟨_, .redW hx4 hdb1, .app (.app hx3 hdb2) hdb2⟩
    | @redI x x2 hx2 =>
      obtain ⟨db, hdb1, hdb2⟩ := ihb hx2
      have := inv_I ha
      subst this
      exact ⟨_, .redI hdb1, hdb2⟩
  | @redB x x1 y y1 z z1 hx hy hz ihx ihy ihz =>
    intro s2 h2
    cases h2 with
    | refl => exact ⟨_, .refl _, .redB hx hy hz⟩
    | app ha2 hb2 =>
      obtain ⟨x2, y2, rfl, hx2, hy2⟩ := inv_Bxy ha2
      obtain ⟨dx, h1x, h2x⟩ := ihx hx2
      obtain ⟨dy, h1y, h2y⟩ := ihy hy2
      obtain ⟨dz, h1z, h2z⟩ := ihz hb2
      exact ⟨_, .app h1x (.app h1y h1z), .redB h2x h2y h2z⟩
    | redB hx2 hy2 hz2 =>
      obtain ⟨dx, h1x, h2x⟩ := ihx hx2
      obtain ⟨dy, h1y, h2y⟩ := ihy hy2
      obtain ⟨dz, h1z, h2z⟩ := ihz hz2
      exact ⟨_, .app h1x (.app h1y h1z), .app h2x (.app h2y h2z)⟩
  | @redW x x1 y y1 hx hy ihx ihy =>
    intro s2 h2
    cases h2 with
    | refl => exact ⟨_, .refl _, .redW hx hy⟩
    | app ha2 hb2 =>
      obtain ⟨x2, rfl, hx2⟩ := inv_Wx ha2
      obtain ⟨dx, h1x, h2x⟩ := ihx hx2
      obtain ⟨dy, h1y, h2y⟩ := ihy hb2
      exact ⟨_, .app (.app h1x h1y) h1y, .redW h2x h2y⟩
    | redW hx2 hy2 =>
      obtain ⟨dx, h1x, h2x⟩ := ihx hx2
      obtain ⟨dy, h1y, h2y⟩ := ihy hy2
      exact ⟨_, .app (.app h1x h1y) h1y, .app (.app h2x h2y) h2y⟩
  | @redI x x1 hx ihx =>
    intro s2 h2
    cases h2 with
    | refl => exact ⟨_, .refl _, .redI hx⟩
    | app ha2 hb2 =>
      have := inv_I ha2
      subst this
      obtain ⟨dx, h1x, h2x⟩ := ihx hb2
      exact ⟨_, h1x, .redI h2x⟩
    | redI hx2 =>
      obtain ⟨dx, h1x, h2x⟩ := ihx hx2
      exact ⟨_, h1x, h2x⟩

theorem rtpar_rt {t s : Term} (h : Relation.ReflTransGen Par t s) : RT t s := by
  induction h with
  | refl => exact .refl
  | tail _ hp ih => exact ih.trans (par_rt hp)

theorem rt_rtpar {t s : Term} (h : RT t s) : Relation.ReflTransGen Par t s := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (step_par hs)

theorem cr {a b c : Term} (hab : RT a b) (hac : RT a c) : ∃ d, RT b d ∧ RT c d := by
  obtain ⟨d, hbd, hcd⟩ := Relation.church_rosser
    (fun a b c (h1 : Par a b) (h2 : Par a c) => by
      obtain ⟨d, hd1, hd2⟩ := par_diamond h1 h2
      exact ⟨d, Relation.ReflGen.single hd1, Relation.ReflTransGen.single hd2⟩)
    (rt_rtpar hab) (rt_rtpar hac)
  exact ⟨d, rtpar_rt hbd, rtpar_rt hcd⟩

/-! Persistence of an applied `var 0` -/

def Good : Term → Prop
  | .var _ => False
  | .combB => False
  | .combW => False
  | .combI => False
  | .app a b => (a = .var 0 ∧ NoV 1 b) ∨ Good a ∨ Good b

theorem good_step {t t' : Term} (h : Step t t') : Good t → Good t' := by
  induction h with
  | redB x y z =>
    intro hg
    rcases hg with ⟨h, _⟩ | ⟨⟨h, _⟩ | ⟨⟨h, _⟩ | h | h⟩ | h⟩ | h
    · cases h
    · cases h
    · cases h
    · exact False.elim h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  | redW x y =>
    intro hg
    rcases hg with ⟨h, _⟩ | ⟨⟨h, _⟩ | h | h⟩ | h
    · cases h
    · cases h
    · exact False.elim h
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr h)
  | redI x =>
    intro hg
    rcases hg with ⟨h, _⟩ | h | h
    · cases h
    · exact False.elim h
    · exact h
  | congL hs ih =>
    intro hg
    rcases hg with ⟨rfl, _⟩ | h | h
    · cases hs
    · exact Or.inr (Or.inl (ih h))
    · exact Or.inr (Or.inr h)
  | congR hs ih =>
    intro hg
    rcases hg with ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨h1, noV_step hs h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (ih h))

theorem good_rt {t t' : Term} (h : RT t t') (hg : Good t) : Good t' := by
  induction h with
  | refl => exact hg
  | tail _ hs ih => exact good_step hs ih

theorem good_comb (L : List Term) {t : Term} (h : Good t) : Good (comb L t) := by
  induction L with
  | nil => exact h
  | cons e L ih => exact Or.inr (Or.inr ih)

theorem not_good_xz : ¬ Good (.app (.var 0) (.var 1)) := by
  simp [Good, NoV]

theorem xz_normal {R : Term} (h : RT (.app (.var 0) (.var 1)) R) :
    R = .app (.var 0) (.var 1) := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    subst ih
    cases hs with
    | congL h => cases h
    | congR h => cases h

/-! Main theorem -/

theorem main : ¬ Goal := by
  rintro ⟨Θ, hΘ, hred⟩
  have hred' : RT (comb [Θ] (.var 0)) (.app (.var 0) (.app Θ (.var 0))) := hred
  rcases lemA hred' with ⟨L', hL, hv⟩ | ⟨L1, a, L2, hr⟩
  · have h0 : NoV 0 (comb L' (.var 1)) :=
      noV_rt (hv (.var 1)) ⟨closed_noV 0 hΘ, by simp [comb, NoV]⟩
    cases L' with
    | nil => simp [comb] at hL
    | cons e L0 =>
      simp only [comb, Term.app.injEq] at hL
      obtain ⟨rfl, -⟩ := hL
      simp [comb, NoV] at h0
  · have hr' : RT (comb L1 (.app (comb (a :: L2) (.var 0)) (comb L2 (.var 0))))
        (.app (.var 0) (.app Θ (.var 0))) := hr
    have hc : cnt (.app (.var 0) (.app Θ (.var 0))) ≤
        cnt (comb L1 (.app (comb (a :: L2) (.var 0)) (comb L2 (.var 0)))) := by
      have h1 := cnt_comb_ge L1 (.app (comb (a :: L2) (.var 0)) (comb L2 (.var 0)))
      have h2 := cnt_comb_x L2
      have h3 := closed_cnt hΘ
      simp only [comb, cnt] at h1 ⊢
      omega
    obtain ⟨P', G', F', hu, hp, hf⟩ := lemB hr' hc
    obtain ⟨rfl, rfl, rfl⟩ := shape hΘ hu
    have hS : RT (comb L2 (.var 0)) (.app (.var 0) (.app Θ (.var 0))) :=
      (hf (.var 0)).trans hred
    have hT : RT (comb L1 (.app (.app a (comb L2 (.var 0))) (.var 1)))
        (.app (.var 0) (.var 1)) := hp (.var 1)
    have hT' : RT (comb L1 (.app (.app a (comb L2 (.var 0))) (.var 1)))
        (comb L1 (.app (.app a (.app (.var 0) (.app Θ (.var 0)))) (.var 1))) :=
      rt_comb L1 (rt_appL (rt_appR hS))
    obtain ⟨R, h1, h2⟩ := cr hT hT'
    have hR := xz_normal h1
    subst hR
    have hg : Good (comb L1 (.app (.app a (.app (.var 0) (.app Θ (.var 0)))) (.var 1))) :=
      good_comb L1 (Or.inr (Or.inl (Or.inr (Or.inr
        (Or.inl ⟨rfl, closed_noV 1 hΘ, by simp [NoV]⟩)))))
    exact not_good_xz (good_rt h2 hg)

end BR.BwiTuringAux

theorem BR.solution : ¬ Boundless.Problems.Curated.BwiTuringFixedPointCombinator.Goal :=
  BR.BwiTuringAux.main
