/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineModulePresheafHom
public import Ladic.NativeDifferentialSheaf
public import Mathlib.RingTheory.Etale.Kaehler

/-! The differential presheaf on an affine scheme receives the original
ring differential module, and its basic-open maps are localized-module
maps. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Functor AlgebraicGeometry TopologicalSpace Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K R : CommRingCat.{u}} (k : K ⟶ R)

def affineDifferentialConstants : K →+* Γ(Spec R, ⊤) :=
  (k ≫ (Scheme.ΓSpecIso R).inv).hom

def affineDifferentialPresheaf : (Spec R).PresheafOfModules :=
  nativeDifferentialPresheaf (Spec R) K (affineDifferentialConstants k)

def affineDifferentialSectionMap (U : (Spec R).Opens) :
    CommRingCat.KaehlerDifferential k ⟶
      (affineModulePresheafCoefficients (affineDifferentialPresheaf k)).obj (.op U) :=
  CommRingCat.KaehlerDifferential.map
    (f := k) (g := 𝟙 K) (g' := CommRingCat.ofHom (algebraMap R Γ(Spec R, U)))
    (f' := (schemeConstantPresheafMap (Spec R) K
      (affineDifferentialConstants k)).app (.op U)) (by
        apply CommRingCat.hom_ext
        rfl)

theorem affineDifferentialSectionMap_d (U : (Spec R).Opens) (a : R) :
    affineDifferentialSectionMap k U (CommRingCat.KaehlerDifferential.d a) =
      CommRingCat.KaehlerDifferential.d (algebraMap R Γ(Spec R, U) a) :=
  CommRingCat.KaehlerDifferential.map_d (by
    apply CommRingCat.hom_ext
    rfl) a

def affineDifferentialGlobalMap :
    (Functor.const (Spec R).Opensᵒᵖ).obj (CommRingCat.KaehlerDifferential k) ⟶
      affineModulePresheafCoefficients (affineDifferentialPresheaf k) where
  app U := affineDifferentialSectionMap k U.unop
  naturality := by
    intro U V i
    apply CommRingCat.KaehlerDifferential.ext
    intro a
    simp only [Functor.const_obj_map, ModuleCat.comp_apply]
    change affineDifferentialSectionMap k V.unop (CommRingCat.KaehlerDifferential.d a) =
      (affineDifferentialPresheaf k).map i
        (affineDifferentialSectionMap k U.unop (CommRingCat.KaehlerDifferential.d a))
    rw [affineDifferentialSectionMap_d, affineDifferentialSectionMap_d]
    exact (PresheafOfModules.DifferentialsConstruction.relativeDifferentials'_map_d
      (schemeConstantPresheafMap (Spec R) K (affineDifferentialConstants k)) i
      (algebraMap R Γ(Spec R, U.unop) a)).symm

theorem affineDifferentialSectionMap_localized (r : R) :
    IsLocalizedModule (.powers r)
      (affineDifferentialSectionMap k (PrimeSpectrum.basicOpen r)).hom := by
  letI : Algebra K R := k.hom.toAlgebra
  letI : Algebra K Γ(Spec R, PrimeSpectrum.basicOpen r) :=
    ((schemeConstantPresheafMap (Spec R) K (affineDifferentialConstants k)).app
    (.op (PrimeSpectrum.basicOpen r))).hom.toAlgebra
  haveI : IsScalarTower K R Γ(Spec R, PrimeSpectrum.basicOpen r) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let e : KaehlerDifferential K Γ(Spec R, PrimeSpectrum.basicOpen r) ≃ₗ[R]
      (affineModulePresheafCoefficients (affineDifferentialPresheaf k)).obj
        (.op (PrimeSpectrum.basicOpen r)) :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        change a • x = algebraMap R Γ(Spec R, PrimeSpectrum.basicOpen r) a • x
        exact (IsScalarTower.algebraMap_smul Γ(Spec R, PrimeSpectrum.basicOpen r) a x).symm }
  let L := KaehlerDifferential.map K K R Γ(Spec R, PrimeSpectrum.basicOpen r)
  have hh := IsLocalizedModule.of_linearEquiv (.powers r) L e
  have he : ModuleCat.ofHom
      (X := CommRingCat.KaehlerDifferential k)
      (Y := (affineModulePresheafCoefficients (affineDifferentialPresheaf k)).obj
        (.op (PrimeSpectrum.basicOpen r))) (e.toLinearMap.comp L) =
        affineDifferentialSectionMap k (PrimeSpectrum.basicOpen r) := by
    apply CommRingCat.KaehlerDifferential.ext
    intro a
    change e (L (KaehlerDifferential.D K R a)) = _
    rw [KaehlerDifferential.map_D, affineDifferentialSectionMap_d]
    rfl
  rw [← he]
  exact hh

end Ladic
