import Boundless.Problems.Curated.BinarySidonSetSize
import Mathlib.FieldTheory.Finite.GaloisField

open Boundless.Problems.Curated.BinarySidonSetSize

theorem BR.cube_id {F : Type*} [CommRing F] [CharP F 2] (x y z : F) :
    x ^ 3 + y ^ 3 + z ^ 3 + (x + y + z) ^ 3 = (x + y) * (y + z) * (z + x) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have key : x ^ 3 + y ^ 3 + z ^ 3 + (x + y + z) ^ 3 - (x + y) * (y + z) * (z + x) =
      2 * (x ^ 3 + y ^ 3 + z ^ 3 + 2 * x * y * z + x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z
        + z ^ 2 * x + z ^ 2 * y) := by ring
  rw [h2, zero_mul, sub_eq_zero] at key
  exact key

theorem BR.add_eq_zero_char2 {F : Type*} [CommRing F] [CharP F 2] {x y : F} (h : x + y = 0) :
    x = y := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have : x - y = x + y - 2 * y := by ring
  rw [h, h2] at this
  simpa [sub_eq_zero] using this

/-- the cube map has an APN-type property in characteristic two -/
theorem BR.cube_apn {F : Type*} [Field F] [CharP F 2] (a b c d : F)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : a + b = c + d) (h3 : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) : False := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hd : d = a + b + c := by
    have : d = a + b - c := by rw [h1]; ring
    rw [this]
    have : a + b - c = a + b + c - 2 * c := by ring
    rw [this, h2]; ring
  subst hd
  have e : a ^ 3 + b ^ 3 + c ^ 3 + (a + b + c) ^ 3 = 0 := by
    have : a ^ 3 + b ^ 3 + c ^ 3 + (a + b + c) ^ 3
        = (a ^ 3 + b ^ 3) - (c ^ 3 + (a + b + c) ^ 3) + 2 * (c ^ 3 + (a + b + c) ^ 3) := by ring
    rw [this, h3, h2]; ring
  rw [BR.cube_id] at e
  rcases mul_eq_zero.1 e with e | e
  · rcases mul_eq_zero.1 e with e | e
    · exact hab (BR.add_eq_zero_char2 e)
    · exact hbc (BR.add_eq_zero_char2 e)
  · exact hac (BR.add_eq_zero_char2 e).symm

theorem BR.sidon_of_field (m : ℕ) (F : Type*) [Field F] [CharP F 2] [Fintype F]
    (hcard : Fintype.card F = 2 ^ m)
    (φ : (F × F) →+ (Fin (2 * m) → ZMod 2)) (hφ : Function.Injective φ) :
    ∃ M : Finset (Fin (2 * m) → ZMod 2), IsSidon M ∧ M.card = 2 ^ m := by
  classical
  let g : F → (Fin (2 * m) → ZMod 2) := fun x => φ (x, x ^ 3)
  have hg : Function.Injective g := by
    intro x y h
    have := hφ h
    exact (Prod.mk.inj this).1
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · intro p hp q hq r hr s hs hpq hpr hps hqr hqs hrs hsum
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp hq hr hs
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    obtain ⟨c, rfl⟩ := hr
    obtain ⟨d, rfl⟩ := hs
    have hab : a ≠ b := fun h => hpq (by rw [h])
    have hac : a ≠ c := fun h => hpr (by rw [h])
    have hbc : b ≠ c := fun h => hqr (by rw [h])
    have hsum' : φ ((a, a ^ 3) + (b, b ^ 3)) = φ ((c, c ^ 3) + (d, d ^ 3)) := by
      rw [map_add, map_add]; exact hsum
    have := hφ hsum'
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at this
    exact (BR.cube_apn a b c d hab hac hbc this.1 this.2).elim
  · rw [Finset.card_image_of_injective _ hg, Finset.card_univ, hcard]

theorem BR.solution : Lower := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨{0}, ?_, by simp⟩
    intro a ha b hb _ _ _ _ hab _ _ _ _ _
    simp only [Finset.mem_singleton] at ha hb
    exact (hab (ha.trans hb.symm)).elim
  · have hm0 : m ≠ 0 := hm.ne'
    let F := GaloisField 2 m
    let _ : Fintype F := Fintype.ofFinite F
    have hcard : Fintype.card F = 2 ^ m := by
      rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 m hm0
    have hrank : Module.finrank (ZMod 2) (F × F) = 2 * m := by
      rw [Module.finrank_prod, GaloisField.finrank 2 hm0]; ring
    let b := Module.finBasisOfFinrankEq (ZMod 2) (F × F) hrank
    let e := b.equivFun
    exact BR.sidon_of_field m F hcard e.toLinearMap.toAddMonoidHom e.injective
