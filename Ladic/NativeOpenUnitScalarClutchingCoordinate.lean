/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeModuleScalarEndomorphisms

/-! Multiplication by a unit of an open has the original unit as its
coefficient after pushforward to that same open. This retains the top
ring Iso and structural ring map. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
universe u
variable {X : Scheme.{u}} (U : X.Opens)

 def nativeOpenUnitScalarAutomorphism (a : (Γ(X, U))ˣ) :
    Aut (SheafOfModules.unit U.toScheme.ringCatSheaf) :=
  Aut.unitsEndEquivAut _
    (Units.map
      (nativeModuleEndScalarAction U.toScheme (RingHom.id Γ(U.toScheme, ⊤))
        (SheafOfModules.unit U.toScheme.ringCatSheaf)).toMonoidHom
      (Units.map U.topIso.commRingCatIsoToRingEquiv.symm.toMonoidHom a))

 theorem nativeOpenGlobalUnitSection_coordinate (a : Γ(X, U)) :
    structuralConstantSection U.toScheme (RingHom.id Γ(U.toScheme, ⊤))
      (U.ι ⁻¹ᵁ U) (U.topIso.inv a) = U.ι.app U a := by
  change U.toScheme.presheaf.map
    (homOfLE (le_top : U.ι ⁻¹ᵁ U ≤ ⊤)).op
      (X.presheaf.map (eqToHom U.ι_image_top).op a) =
    X.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op a
  rw [Scheme.Opens.toScheme_presheaf_map]
  have hm := ConcreteCategory.congr_hom (X.presheaf.map_comp
    (eqToHom U.ι_image_top).op
    (U.ι.opensFunctor.map
      (homOfLE (le_top : U.ι ⁻¹ᵁ U ≤ ⊤))).op) a
  have hc : (eqToHom U.ι_image_top).op ≫
      (U.ι.opensFunctor.map
        (homOfLE (le_top : U.ι ⁻¹ᵁ U ≤ ⊤))).op =
      (homOfLE (U.ι.image_preimage_le U)).op := Subsingleton.elim _ _
  exact hm.symm.trans
    (ConcreteCategory.congr_hom (congrArg X.presheaf.map hc) a)

 theorem nativeOpenUnitScalarAutomorphism_coefficient (a : (Γ(X, U))ˣ) :
    ((Scheme.Modules.pushforward U.ι).map
      (nativeOpenUnitScalarAutomorphism U a).hom).app U (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U)) =
    U.ι.app U a.val := by
  change structuralConstantSection U.toScheme (RingHom.id Γ(U.toScheme, ⊤))
    (U.ι ⁻¹ᵁ U) (U.topIso.inv a.val) • (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U)) = _
  rw [smul_eq_mul, mul_one]
  exact nativeOpenGlobalUnitSection_coordinate U a.val

end Ladic
