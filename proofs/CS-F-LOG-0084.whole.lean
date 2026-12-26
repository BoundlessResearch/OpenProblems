import Boundless.Problems.Curated.RelationalConnectorKantorovich

namespace CS_F_LOG_0084_Proof

open Boundless.Problems.Curated.RelationalConnectorKantorovich

/-- Right `n`-ary monotone predicate lifting induced by `L` and a finite generator `a0 : F (Fin n)`. -/
def rightLifting {F G : SetFunctor} (L : RelConnector F G)
    (n : Nat) (a0 : F.obj (Fin n)) : PredLifting G n where
  eval Y B b := L.lift (fun i y => B i y) a0 b
  mono hAB b h := L.mono (fun i y hBy => hAB i y hBy) a0 b h
  nat g B b := by
    have hnat := L.nat (id : Fin n → Fin n) g (fun i y => B i y) a0 b
    rw [F.map_id] at hnat
    exact hnat

/-- Left `n`-ary monotone predicate lifting adjoint to `rightLifting L n a0`,
quantified strictly over finite codomains `Fin m` using finitariness of `G`. -/
def leftLifting {F G : SetFunctor} (L : RelConnector F G)
    (n : Nat) (a0 : F.obj (Fin n)) : PredLifting F n where
  eval X A a :=
    ∀ (m : Nat) (r : X → Fin m → Prop) (b0 : G.obj (Fin m)),
      L.lift r a b0 → L.lift (fun i k => ∃ x, A i x ∧ r x k) a0 b0
  mono hAB a h m r b0 hr :=
    L.mono (fun _ _ ⟨x, hAx, hrx⟩ => ⟨x, hAB _ _ hAx, hrx⟩) a0 b0 (h m r b0 hr)
  nat f A a := by
    constructor
    · intro h m r b0 hr
      have hr' : L.lift (fun x' k => r (f x') k) a b0 := by
        have hnat := L.nat f (id : Fin m → Fin m) r a b0
        rw [G.map_id] at hnat
        exact hnat.mpr hr
      have hres := h m (fun x' k => r (f x') k) b0 hr'
      exact L.mono (fun _ _ ⟨x', hAx', hrx'⟩ => ⟨f x', hAx', hrx'⟩) a0 b0 hres
    · intro h m r' b0 hr'
      let r : _ → Fin m → Prop := fun x k => ∃ x', f x' = x ∧ r' x' k
      have hr_pull : L.lift (fun x' k => r (f x') k) a b0 :=
        L.mono (fun x' k hxk => ⟨x', rfl, hxk⟩) a b0 hr'
      have hr : L.lift r (F.map f a) b0 := by
        have hnat := L.nat f (id : Fin m → Fin m) r a b0
        rw [G.map_id] at hnat
        exact hnat.mp hr_pull
      have hres := h m r b0 hr
      exact L.mono
        (fun i k ⟨x, hAx, ⟨x', hfx, hrx'⟩⟩ => by subst hfx; exact ⟨x', hAx, hrx'⟩)
        a0 b0 hres

/-- The canonical arity-preserving lifting pair indexed by `(n, a0)`. -/
def canonicalPair {F G : SetFunctor} (L : RelConnector F G)
    (n : Nat) (a0 : F.obj (Fin n)) : LiftingPair F G where
  arity := n
  left := leftLifting L n a0
  right := rightLifting L n a0

/-- Soundness of the canonical pair on arbitrary codomains `Y` using finitariness of `G`. -/
theorem canonicalPair_sound {F G : SetFunctor} (hG : G.Finitary) (L : RelConnector F G)
    (n : Nat) (a0 : F.obj (Fin n))
    (X Y : Type) (r : X → Y → Prop) (a : F.obj X) (b : G.obj Y)
    (hr : L.lift r a b)
    (A : Fin n → X → Prop)
    (hLeft : (leftLifting L n a0).eval X A a) :
    (rightLifting L n a0).eval Y (fun i y => ∃ x, A i x ∧ r x y) b := by
  rcases hG Y b with ⟨m, j, b0, hb0⟩
  subst hb0
  have hr0 : L.lift (fun x k => r x (j k)) a b0 := by
    have hnat := L.nat (id : X → X) j r a b0
    rw [F.map_id] at hnat
    exact hnat.mpr hr
  have hres0 := hLeft m (fun x k => r x (j k)) b0 hr0
  have hnat2 := L.nat (id : Fin n → Fin n) j (fun i y => ∃ x, A i x ∧ r x y) a0 b0
  rw [F.map_id] at hnat2
  exact hnat2.mp hres0

/-- Every finite generator `a0` satisfies its own canonical left lifting at the singleton predicates. -/
theorem leftLifting_self {F G : SetFunctor} (L : RelConnector F G)
    (n : Nat) (a0 : F.obj (Fin n)) {X : Type} (ι : Fin n → X) :
    (leftLifting L n a0).eval X (fun i x => x = ι i) (F.map ι a0) := by
  have hnat := (leftLifting L n a0).nat ι (fun i x => x = ι i) a0
  apply hnat.mp
  intro m r b0 hr
  exact L.mono (fun i k hik => ⟨i, rfl, hik⟩) a0 b0 hr

/-- Every relational connector between finitary set functors is Kantorovich. -/
theorem every_finitary_relConnector_kantorovich :
    Boundless.Problems.Curated.RelationalConnectorKantorovich.Goal := by
  intro F G hF hG L
  refine ⟨fun μ => ∃ (n : Nat) (a0 : F.obj (Fin n)), μ = canonicalPair L n a0, ?_⟩
  intro X Y r a b
  constructor
  · intro hr μ hμ A hLeft
    rcases hμ with ⟨n, a0, rfl⟩
    exact canonicalPair_sound hG L n a0 X Y r a b hr A hLeft
  · intro hAll
    rcases hF X a with ⟨n, ι, a0, ha0⟩
    subst ha0
    have hRight :=
      hAll (canonicalPair L n a0) ⟨n, a0, rfl⟩ (fun i x => x = ι i)
        (leftLifting_self L n a0 ι)
    have hPull : L.lift (fun i y => r (ι i) y) a0 b :=
      L.mono (fun _ _ ⟨x, hx, hxy⟩ => hx ▸ hxy) a0 b hRight
    have hnat := L.nat ι (id : Y → Y) r a0 b
    rw [G.map_id] at hnat
    exact hnat.mp hPull

end CS_F_LOG_0084_Proof

theorem BR.solution : Boundless.Problems.Curated.RelationalConnectorKantorovich.Goal :=
  CS_F_LOG_0084_Proof.every_finitary_relConnector_kantorovich
