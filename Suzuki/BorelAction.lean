/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.BorelGroup
import Suzuki.SecondTame

/-! A faithful action of the explicit Borel semidirect product on the
constructed local field. Coordinate pullbacks reverse point composition;
the tame factor therefore uses the inverse scaling parameter.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ) (c : SuzukiField n →+* k)

noncomputable def secondWild : TwoGroup n (SuzukiField n) →* (SecondExtension k n ≃ₐ[k] SecondExtension k n) where
  toFun g := { (secondGaloisEquiv k n c g).toRingEquiv with
    commutes' r := (secondGaloisEquiv k n c g).commutes (algebraMap k (LaurentSeries k) r) }
  map_one' := by ext x; change secondGaloisEquiv k n c 1 x = x; rw [map_one]; rfl
  map_mul' g f := by
    ext x
    change secondGaloisEquiv k n c (g * f) x = secondGaloisEquiv k n c g (secondGaloisEquiv k n c f x)
    rw [map_mul, AlgEquiv.mul_apply]

theorem secondWild_R (g : TwoGroup n (SuzukiField n)) :
    secondWild k n c g (secondR k n) = secondR k n + secondConstants k n c g.a := secondGaloisEquiv_apply_R k n c g

theorem secondWild_Z (g : TwoGroup n (SuzukiField n)) :
    secondWild k n c g (secondZ k n) = secondZ k n + secondConstants k n c g.a ^ h n * secondR k n +
      secondConstants k n c (g.b + g.a ^ h n * g.a) := secondGaloisEquiv_apply_Z k n c g

theorem secondWild_base (g : TwoGroup n (SuzukiField n)) (x : LaurentSeries k) :
    secondWild k n c g (algebraMap (LaurentSeries k) (SecondExtension k n) x) =
      algebraMap (LaurentSeries k) (SecondExtension k n) x := (secondGaloisEquiv k n c g).commutes x

theorem secondWild_constants (g : TwoGroup n (SuzukiField n)) (a : SuzukiField n) :
    secondWild k n c g (secondConstants k n c a) = secondConstants k n c a := (secondWild k n c g).commutes (c a)

theorem secondWild_injective : Function.Injective (secondWild k n c) := by
  intro g f hgf
  apply (secondGaloisEquiv k n c).injective
  ext x
  exact DFunLike.congr_fun hgf x

theorem secondWild_tame_commutation (η : (SuzukiField n)ˣ) (g : TwoGroup n (SuzukiField n)) :
    secondWild k n c g * secondTame k n c η =
      secondTame k n c η * secondWild k n c (TwoGroup.scaleAut η g) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply second_coefficient_algHom_ext k n c
  · intro x
    change secondWild k n c g (secondTame k n c η (algebraMap (LaurentSeries k) (SecondExtension k n) x)) =
      secondTame k n c η (secondWild k n c (TwoGroup.scaleAut η g) (algebraMap (LaurentSeries k) (SecondExtension k n) x))
    rw [secondTame_base, secondWild_base, secondWild_base, secondTame_base]
  · change secondWild k n c g (secondTame k n c η (secondR k n)) =
      secondTame k n c η (secondWild k n c (TwoGroup.scaleAut η g) (secondR k n))
    rw [secondTame_R, map_mul, secondWild_constants, secondWild_R, secondWild_R,
      map_add, secondTame_R, secondTame_constants, TwoGroup.scaleAut_a, map_mul]
    ring
  · change secondWild k n c g (secondTame k n c η (secondZ k n)) =
      secondTame k n c η (secondWild k n c (TwoGroup.scaleAut η g) (secondZ k n))
    simp only [secondTame_Z, map_mul, map_pow, secondWild_constants, secondWild_Z, map_add,
      secondTame_constants, secondTame_R, TwoGroup.scaleAut_a, TwoGroup.scaleAut_b, mul_pow, pow_succ]
    ring

theorem secondTame_inv (η : (SuzukiField n)ˣ) : secondTame k n c η⁻¹ = (secondTame k n c η)⁻¹ :=
  map_inv (secondTameHomGroup k n c) η

theorem secondTame_conjugation (η : (SuzukiField n)ˣ) (g : TwoGroup n (SuzukiField n)) :
    secondTame k n c η⁻¹ * secondWild k n c g * secondTame k n c η =
      secondWild k n c (TwoGroup.scaleAut η g) := by
  rw [secondTame_inv, mul_assoc, secondWild_tame_commutation, inv_mul_cancel_left]

noncomputable def secondTameInverseHom : (SuzukiField n)ˣ →* (SecondExtension k n ≃ₐ[k] SecondExtension k n) where
  toFun η := secondTame k n c η⁻¹
  map_one' := by rw [inv_one, secondTame_one]
  map_mul' η θ := by rw [mul_inv, secondTame_mul]

noncomputable def secondBorelHom : BorelGroup n →* (SecondExtension k n ≃ₐ[k] SecondExtension k n) :=
  SemidirectProduct.lift (secondWild k n c) (secondTameInverseHom k n c) (by
    intro η
    apply MonoidHom.ext
    intro g
    change secondWild k n c (TwoGroup.scaleAut η g) =
      secondTame k n c η⁻¹ * secondWild k n c g * (secondTame k n c η⁻¹)⁻¹
    rw [secondTame_inv, inv_inv]
    exact (secondTame_conjugation k n c η g).symm.trans (by rw [secondTame_inv]))

theorem secondBorelHom_apply (b : BorelGroup n) :
    secondBorelHom k n c b = secondWild k n c b.left * secondTame k n c b.right⁻¹ := rfl

theorem secondBorelHom_base (b : BorelGroup n) (x : LaurentSeries k) :
    secondBorelHom k n c b (algebraMap (LaurentSeries k) (SecondExtension k n) x) =
      algebraMap (LaurentSeries k) (SecondExtension k n) (tameBase k n c b.right⁻¹ x) := by
  rw [secondBorelHom_apply, AlgEquiv.mul_apply, secondTame_base, secondWild_base]

theorem secondBorelHom_parameter (b : BorelGroup n) :
    secondBorelHom k n c b (algebraMap (LaurentSeries k) (SecondExtension k n) (localParameter k)) =
      secondConstants k n c (b.right : SuzukiField n) * algebraMap (LaurentSeries k) (SecondExtension k n) (localParameter k) := by
  rw [secondBorelHom_base, tameBase_parameter, inv_inv, map_mul]
  rfl

theorem secondBorelHom_injective : Function.Injective (secondBorelHom k n c) := by
  intro b d hbd
  have he := congrArg (fun f : SecondExtension k n ≃ₐ[k] SecondExtension k n =>
    f (algebraMap (LaurentSeries k) (SecondExtension k n) (localParameter k))) hbd
  rw [secondBorelHom_parameter, secondBorelHom_parameter] at he
  have hu : algebraMap (LaurentSeries k) (SecondExtension k n) (localParameter k) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (localParameter_ne_zero k)
  have hr : b.right = d.right := Units.ext ((secondConstants k n c).injective (mul_right_cancel₀ hu he))
  rw [secondBorelHom_apply, secondBorelHom_apply, hr] at hbd
  exact SemidirectProduct.ext (secondWild_injective k n c (mul_right_cancel hbd)) hr

theorem secondBorelHom_wild (g : TwoGroup n (SuzukiField n)) :
    secondBorelHom k n c (borelWild n g) = secondWild k n c g := SemidirectProduct.lift_inl _ _ _ g

theorem secondBorelHom_tame (η : (SuzukiField n)ˣ) :
    secondBorelHom k n c (borelTame n η) = secondTame k n c η⁻¹ := SemidirectProduct.lift_inr _ _ _ η

end Suzuki
