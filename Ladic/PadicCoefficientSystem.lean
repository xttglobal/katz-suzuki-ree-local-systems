/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PadicCoefficientSections
public import Ladic.IntegralSheaf

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic

/-- A continuous homomorphism of coefficient rings induces a morphism of the
continuous-function sheaves on the pro-étale site. -/
noncomputable def coefficientRingHom (X : Scheme.{u}) {K L : Type v}
    [CommRing K] [CommRing L] [TopologicalSpace K] [TopologicalSpace L]
    [IsTopologicalRing K] [IsTopologicalRing L]
    (φ : K →+* L) (hφ : Continuous φ) : coefficientRing X K ⟶ coefficientRing X L where
  hom := {
    app U := RingCat.ofHom (continuousMapCoefficientHom φ hφ)
    naturality U V g := by ext r; rfl }

variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

/-- Finite continuous coefficients with the canonical reduction maps. -/
noncomputable def padicCoefficientSystem : ℕᵒᵖ ⥤ Sheaf (ProEt.topology X) RingCat.{u} where
  obj n := coefficientRing X (ZMod (p ^ n.unop))
  map {n m} f := coefficientRingHom X
    (ZMod.castHom (pow_dvd_pow p (leOfHom f.unop)) _) continuous_of_discreteTopology
  map_id n := by
    ext U r
    change C(U.unop.left, ZMod (p ^ n.unop)) at r
    apply ContinuousMap.ext
    intro x
    exact RingHom.congr_fun
      (Subsingleton.elim (ZMod.castHom dvd_rfl (ZMod (p ^ n.unop)))
        (RingHom.id (ZMod (p ^ n.unop)))) (r x)
  map_comp {n m k} f g := by
    ext U r
    change C(U.unop.left, ZMod (p ^ n.unop)) at r
    apply ContinuousMap.ext
    intro x
    exact RingHom.congr_fun
      (Subsingleton.elim
        (ZMod.castHom (pow_dvd_pow p (leOfHom (f ≫ g).unop)) (ZMod (p ^ k.unop)))
        ((ZMod.castHom (pow_dvd_pow p (leOfHom g.unop)) (ZMod (p ^ k.unop))).comp
          (ZMod.castHom (pow_dvd_pow p (leOfHom f.unop)) (ZMod (p ^ m.unop))))) (r x)

/-- The integral coefficient sheaf maps compatibly to every finite level. -/
noncomputable def padicCoefficientCone : Cone (padicCoefficientSystem X p) where
  pt := integralCoefficients X p
  π := {
    app n := coefficientRingHom X (PadicInt.toZModPow n.unop)
      (continuous_padicReduction p n.unop)
    naturality n m f := by
      ext U r
      change C(U.unop.left, ℤ_[p]) at r
      apply ContinuousMap.ext
      intro x
      exact (RingHom.congr_fun
        (PadicInt.zmod_cast_comp_toZModPow m.unop n.unop (leOfHom f.unop)) (r x)).symm }

end Ladic
