/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeLineSectionChartIdeal
import Ladic.NativeIdealSheafStalkPowers

/-! A line section with stalk coordinate v*g^k, v a unit, has the kth
ideal power as its intrinsic zero ideal. The ideal equality is an
equality of full stalk ideals. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem lineSectionQuotient_annihilator_unit_pow
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) (s : M) (v g : R) (hv : IsUnit v) (k : ℕ)
    (hs : e s = v * g ^ k) :
    Module.annihilator R (M ⧸ Submodule.span R {s}) = Ideal.span {g} ^ k := by
  rw [lineSectionQuotient_annihilator e s, hs,
    Ideal.span_singleton_mul_left_unit hv, Ideal.span_singleton_pow]

theorem nativeGlobalLineSection_zeroIdeal_unit_pow {X : Scheme}
    (M : X.Modules) (s : Γ(M, ⊤)) (x : X) (I : X.IdealSheafData)
    (e : M.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x)
    (v g : X.presheaf.stalk x) (hv : IsUnit v) (k : ℕ)
    (hI : idealSheafStalk I x = Ideal.span {g})
    (hs : e (M.presheaf.germ ⊤ x trivial s) = v * g ^ k) :
    nativeGlobalLineSectionZeroIdeal M s x = idealSheafStalk (I ^ k) x := by
  rw [idealSheafStalk_pow, hI]
  exact lineSectionQuotient_annihilator_unit_pow e
    (M.presheaf.germ ⊤ x trivial s) v g hv k hs

end Ladic
