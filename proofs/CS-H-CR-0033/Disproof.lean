import Boundless.Problems.CR40.LearningExtensions
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

namespace BR.CR0033

inductive P (k : Nat) where
  | F : P k
  | T : P k
  | z : Fin k → P k
  | c : Fin k → P k
  | w : (Fin k → Bool) → P k
  | v : (Fin k → Bool) → P k
  deriving DecidableEq, Fintype

variable {k : Nat}

def hf (j : Fin k → Bool) : P k → Bool
  | .F => false
  | .T => true
  | .z t => j t
  | .c _ => true
  | .w i => decide (i ≠ j)
  | .v i => decide (i = j)

def base : P k → P k → Bool
  | .z _, .F => true
  | .c t, .z t' => decide (t = t')
  | .c _, .T => true
  | .w _, .F => true
  | .v _, .T => true
  | _, _ => false

def blk (i : Fin k → Bool) : P k → P k → Bool
  | .z _, .w j => decide (j = i)
  | .c _, .v j => decide (j = i)
  | _, _ => false

def ge (i : Fin k → Bool) (a b : P k) : Bool :=
  decide (a = b) || base a b || blk i a b

theorem no_split (i j j' : Fin k → Bool) (a0 a1 b : P k)
    (h0 : ge i a0 b = true) (h1 : ge i a1 b = true)
    (c0 : ∀ y, ge i a0 y = true → hf j y = false)
    (c1 : ∀ y, ge i a1 y = true → hf j' y = true) : False := by
  have b0 := c0 b h0
  have b1 := c1 b h1
  have nT : ge i a0 .T = false := by
    cases h : ge i a0 .T
    · rfl
    · have := c0 .T h; simp [hf] at this
  have nF : ge i a1 .F = false := by
    cases h : ge i a1 .F
    · rfl
    · have := c1 .F h; simp [hf] at this
  cases b with
  | F => simp [hf] at b1
  | T => simp [hf] at b0
  | z t =>
    have cw := c0 (.w i)
    have cv := c1 (.v i)
    cases a0 <;> cases a1 <;> simp_all [ge, base, blk, hf]
  | c t =>
    cases a0 <;> cases a1 <;> simp_all [hf]
  | w a =>
    cases a0 <;> cases a1 <;> simp_all [ge, base, blk, hf]
  | v a =>
    cases a0 <;> cases a1 <;> simp_all [ge, base, blk, hf]
theorem uniq (a b c : Fin k → Bool) (p q : P k)
    (ha : ge a p q = true) (hb : ge b p q = true) (hc : ge c p q = false) : a = b := by
  cases p <;> cases q <;> simp_all [ge, base, blk]

open CertifiedRobustness.LearningExtensions

abbrev N (k : Nat) : Nat := Fintype.card (P k)

noncomputable def E (k : Nat) : Fin (N k) ≃ P k := (Fintype.equivFin (P k)).symm

def Hc (k : Nat) : Class (N k) := fun h => ∃ j, h = fun x => hf j (E k x)

def Gc (k : Nat) : GraphClass (N k) := fun g => ∃ i, g = fun p => ge i (E k p.1) (E k p.2)

theorem litG : LitAtMost (Gc k) 1 := by
  intro hs
  simp only [treeShatters] at hs
  obtain ⟨p, ⟨q0, ⟨g0, ⟨⟨c, rfl⟩, hc⟩, _⟩, _⟩, ⟨q, ⟨ga, ⟨⟨⟨a, rfl⟩, hap⟩, haq⟩⟩, ⟨gb, ⟨⟨⟨b, rfl⟩, hbp⟩, hbq⟩⟩⟩⟩ := hs
  have := uniq a b c _ _ hap hbp hc
  subst this
  simp_all

theorem robG (i : Fin k → Bool) :
    RobustLitAtMost (Hc k) (relationOf (fun p => ge i (E k p.1) (E k p.2))) 0 := by
  rintro ⟨x0, x1, z, h0, h1, ⟨h, ⟨j, rfl⟩, c0⟩, ⟨h', ⟨j', rfl⟩, c1⟩⟩
  refine no_split i j j' (E k x0) (E k x1) (E k z) h0 h1 ?_ ?_
  · intro y hy
    have := c0 ((E k).symm y) (by simpa [relationOf] using hy)
    simpa using this
  · intro y hy
    have := c1 ((E k).symm y) (by simpa [relationOf] using hy)
    simpa using this

theorem refl_ge (i : Fin k → Bool) :
    Reflexive (relationOf (fun p : Point (N k) × Point (N k) => ge i (E k p.1) (E k p.2))) := by
  intro x; simp [relationOf, ge]

noncomputable def obs (t : Fin k) (b : Bool) : Observation (N k) :=
  ⟨(E k).symm (.z t), if b then (E k).symm (.c t) else (E k).symm (.z t), b⟩

noncomputable def gen (A : OnlineLearner (N k)) :
    List (Fin k) → List (Observation (N k)) → List (Observation (N k))
  | [], _ => []
  | t :: ts, h => obs t (!(A h ((E k).symm (.z t)))) ::
      gen A ts (h ++ [obs t (!(A h ((E k).symm (.z t))))])

theorem gen_mist (A : OnlineLearner (N k)) (ts : List (Fin k)) (h : List (Observation (N k))) :
    onlineMistakes A h (gen A ts h) = ts.length := by
  induction ts generalizing h with
  | nil => simp [gen, onlineMistakes]
  | cons t ts ih =>
    simp only [gen, onlineMistakes, ih]
    cases hA : A h ((E k).symm (.z t)) <;> simp [obs, hA] <;> omega

theorem gen_mem (A : OnlineLearner (N k)) (ts : List (Fin k)) (h : List (Observation (N k)))
    (o : Observation (N k)) (ho : o ∈ gen A ts h) : ∃ t, ∃ b, o = obs t b := by
  induction ts generalizing h with
  | nil => simp [gen] at ho
  | cons t ts ih =>
    simp only [gen, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact ⟨_, _, rfl⟩
    · exact ih _ ho

theorem gen_map (A : OnlineLearner (N k)) (ts : List (Fin k)) (h : List (Observation (N k))) :
    (gen A ts h).map (·.perturbed) = ts.map (fun t => (E k).symm (.z t)) := by
  induction ts generalizing h with
  | nil => simp [gen]
  | cons t ts ih => simp [gen, ih, obs]

theorem main : ¬ StructuredPerturbationOnlineBound := by
  classical
  rintro ⟨C, K, _, hB⟩
  let k := C * 2 ^ K + 1
  obtain ⟨A, hA⟩ := hB (N k) 0 1 (Hc k) (Gc k) litG
    (by rintro g ⟨i, rfl⟩; exact ⟨refl_ge i, robG i⟩)
  let S := gen A (List.finRange k) []
  let i : Fin k → Bool := fun t => decide (obs t true ∈ S)
  have hnd : (S.map (·.perturbed)).Nodup := by
    rw [gen_map]
    refine List.Nodup.map ?_ (List.nodup_finRange k)
    intro a b hab
    simpa using hab
  have hlab : ∀ t b, obs t b ∈ S → b = i t := by
    intro t b hb
    cases b with
    | true => simp [i, hb]
    | false =>
      by_contra hne
      have h2 : obs t true ∈ S := by simpa [i] using (Ne.symm hne)
      have := List.inj_on_of_nodup_map hnd hb h2 (by simp [obs])
      simp [obs] at this
  have hle := hA _ ⟨i, rfl⟩ S ?_ ?_
  · rw [gen_mist] at hle
    simp at hle
    exact Nat.not_succ_le_self _ hle
  · intro o ho
    obtain ⟨t, b, rfl⟩ := gen_mem _ _ _ _ ho
    cases b <;> simp [relationOf, obs, ge, base]
  · refine ⟨fun x => hf i (E k x), ⟨i, rfl⟩, ?_⟩
    intro o ho
    obtain ⟨t, b, rfl⟩ := gen_mem _ _ _ _ ho
    have hb := hlab t b ho
    intro y hy
    simp only [relationOf] at hy
    generalize hq : E k y = q at hy ⊢
    cases b with
    | true =>
      simp [obs] at hy ⊢
      cases q <;> simp_all [ge, base, blk, hf]
    | false =>
      simp [obs] at hy ⊢
      cases q <;> simp_all [ge, base, blk, hf]

end BR.CR0033

theorem BR.solution :
    ¬ CertifiedRobustness.LearningExtensions.StructuredPerturbationOnlineBound :=
  BR.CR0033.main
