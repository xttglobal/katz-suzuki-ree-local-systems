/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.BorelAction
import Suzuki.TameBaseField

/-! The full Galois group of the constructed local tower over the tame
fixed subfield. Both the degree and the automorphism exhaustion are proved.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ) (c : SuzukiField n →+* k)

instance secondTameBase_finiteDimensional : FiniteDimensional (TameBaseField k n c) (SecondExtension k n) :=
  FiniteDimensional.trans (TameBaseField k n c) (LaurentSeries k) (SecondExtension k n)

theorem secondTameBase_finrank : Module.finrank (TameBaseField k n c) (SecondExtension k n) = q n ^ 2 * (q n - 1) := by
  rw [← Module.finrank_mul_finrank (TameBaseField k n c) (LaurentSeries k) (SecondExtension k n),
    tameBase_finrank, secondExtension_finrank k n c, Nat.mul_comm]

noncomputable def secondBorelGaloisHom : BorelGroup n →* (SecondExtension k n ≃ₐ[TameBaseField k n c] SecondExtension k n) where
  toFun b := { (secondBorelHom k n c b).toRingEquiv with
    commutes' x := by
      change secondBorelHom k n c b (algebraMap (LaurentSeries k) (SecondExtension k n) (x : LaurentSeries k)) =
        algebraMap (LaurentSeries k) (SecondExtension k n) (x : LaurentSeries k)
      rw [secondBorelHom_base, (tameFixedField_mem_iff k n c x).mp x.property b.right⁻¹] }
  map_one' := by
    ext x
    change secondBorelHom k n c 1 x = x
    rw [map_one]
    rfl
  map_mul' b d := by
    ext x
    change secondBorelHom k n c (b * d) x = secondBorelHom k n c b (secondBorelHom k n c d x)
    rw [map_mul, AlgEquiv.mul_apply]

theorem secondBorelGaloisHom_injective : Function.Injective (secondBorelGaloisHom k n c) := by
  intro b d hbd
  apply secondBorelHom_injective k n c
  ext x
  exact DFunLike.congr_fun hbd x

theorem secondBorelGaloisHom_bijective : Function.Bijective (secondBorelGaloisHom k n c) := by
  apply (secondBorelGaloisHom_injective k n c).bijective_of_nat_card_le
  rw [borelGroup_card, ← secondTameBase_finrank k n c]
  simpa only [Nat.card_eq_fintype_card] using (AlgEquiv.card_le (F := TameBaseField k n c) (K := SecondExtension k n))

noncomputable def secondBorelGaloisEquiv : BorelGroup n ≃* (SecondExtension k n ≃ₐ[TameBaseField k n c] SecondExtension k n) :=
  MulEquiv.ofBijective (secondBorelGaloisHom k n c) (secondBorelGaloisHom_bijective k n c)

theorem secondBorel_aut_card : Nat.card (SecondExtension k n ≃ₐ[TameBaseField k n c] SecondExtension k n) = q n ^ 2 * (q n - 1) := by
  rw [← Nat.card_congr (secondBorelGaloisEquiv k n c).toEquiv, borelGroup_card]

instance secondBorelExtension_isGalois : IsGalois (TameBaseField k n c) (SecondExtension k n) := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [secondBorel_aut_card, secondTameBase_finrank]

theorem secondBorelGaloisEquiv_apply (b : BorelGroup n) (x : SecondExtension k n) :
    secondBorelGaloisEquiv k n c b x = secondBorelHom k n c b x := rfl

theorem secondBorelGaloisEquiv_base (b : BorelGroup n) (x : LaurentSeries k) :
    secondBorelGaloisEquiv k n c b (algebraMap (LaurentSeries k) (SecondExtension k n) x) =
      algebraMap (LaurentSeries k) (SecondExtension k n) (tameBase k n c b.right⁻¹ x) := secondBorelHom_base k n c b x

theorem secondBorelGaloisEquiv_R (b : BorelGroup n) :
    secondBorelGaloisEquiv k n c b (secondR k n) = secondConstants k n c (↑b.right⁻¹ : SuzukiField n) *
      (secondR k n + secondConstants k n c b.left.a) := by
  rw [secondBorelGaloisEquiv_apply, secondBorelHom_apply, AlgEquiv.mul_apply, secondTame_R,
    map_mul, secondWild_constants, secondWild_R]

theorem secondBorelGaloisEquiv_Z (b : BorelGroup n) :
    secondBorelGaloisEquiv k n c b (secondZ k n) = secondConstants k n c (↑b.right⁻¹ : SuzukiField n) ^ (h n + 1) *
      (secondZ k n + secondConstants k n c b.left.a ^ h n * secondR k n +
        secondConstants k n c (b.left.b + b.left.a ^ h n * b.left.a)) := by
  rw [secondBorelGaloisEquiv_apply, secondBorelHom_apply, AlgEquiv.mul_apply, secondTame_Z,
    map_mul, map_pow, secondWild_constants, secondWild_Z]

theorem secondBorelGaloisEquiv_quotient (b : BorelGroup n) :
    secondBorelGaloisEquiv k n c b (secondS k n ^ (q n - 1)) = secondS k n ^ (q n - 1) := by
  have he := (secondBorelGaloisEquiv k n c b).commutes (tameQuotientS k n c)
  change secondBorelGaloisEquiv k n c b (algebraMap (LaurentSeries k) (SecondExtension k n) (tameQuotientS k n c : LaurentSeries k)) =
    algebraMap (LaurentSeries k) (SecondExtension k n) (tameQuotientS k n c : LaurentSeries k) at he
  rw [tameQuotientS_coe, map_pow] at he
  exact he

theorem geometric_secondBorel_finrank (n : ℕ) :
    Module.finrank (TameBaseField GeometricConstants n (geometricFiniteEmbedding n))
      (SecondExtension GeometricConstants n) = q n ^ 2 * (q n - 1) :=
  secondTameBase_finrank GeometricConstants n (geometricFiniteEmbedding n)

noncomputable def geometricSecondBorelGaloisEquiv (n : ℕ) :
    BorelGroup n ≃* (SecondExtension GeometricConstants n ≃ₐ[TameBaseField GeometricConstants n (geometricFiniteEmbedding n)]
      SecondExtension GeometricConstants n) := secondBorelGaloisEquiv GeometricConstants n (geometricFiniteEmbedding n)

end Suzuki
