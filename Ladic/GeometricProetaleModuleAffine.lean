/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricProetaleModuleSheaf
public import Ladic.ProetaleLargeStructureRing
public import Ladic.ModuleLineFrameSheaf

@[expose] public noncomputable section

universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R]

/-- The base-ring action on regular functions of a pro-etale object over
Spec R, through its structural scheme morphism. -/
instance affineProetaleGlobalFunctionsAlgebra (U : (Spec (.of R)).ProEt) :
    Algebra R Γ(U.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ U.hom.appTop).hom.toAlgebra

/-- Regular functions, including their R-algebra structures. -/
def affineProetaleSmallAlgebraPresheaf :
    (Spec (.of R)).ProEtᵒᵖ ⥤ CommAlgCat.{u} R where
  obj U := CommAlgCat.of R Γ(U.unop.left, ⊤)
  map {U V} f := CommAlgCat.ofHom
    { __ := f.unop.left.appTop.hom
      commutes' r := by
        change f.unop.left.appTop (((Scheme.ΓSpecIso (.of R)).inv ≫ U.unop.hom.appTop) r) =
          ((Scheme.ΓSpecIso (.of R)).inv ≫ V.unop.hom.appTop) r
        have h := congrArg Scheme.Hom.appTop f.unop.w
        rw [Scheme.Hom.comp_appTop] at h
        exact congrArg (fun k => k ((Scheme.ΓSpecIso (.of R)).inv r)) h }
  map_id U := by
    ext r
    change Scheme.Hom.appTop (𝟙 U.unop.left) r = r
    rw [Scheme.Hom.id_appTop]
    rfl
  map_comp f g := by
    ext r
    change Scheme.Hom.appTop (g.unop.left ≫ f.unop.left) r =
      g.unop.left.appTop (f.unop.left.appTop r)
    rfl

/-- Universe-raised regular functions as R-algebras. -/
def affineProetaleAlgebraPresheaf :
    (Spec (.of R)).ProEtᵒᵖ ⥤ CommAlgCat.{u + 1} R :=
  affineProetaleSmallAlgebraPresheaf R ⋙ CommAlgCat.uliftFunctor.{u + 1, u, u} R

theorem affineProetaleAlgebraPresheaf_isSheaf :
    Presheaf.IsSheaf (ProEt.topology (Spec (.of R)))
      (affineProetaleAlgebraPresheaf R ⋙ forget (CommAlgCat.{u + 1} R)) := by
  exact Presheaf.isSheaf_comp_of_isSheaf (ProEt.topology (Spec (.of R)))
    (largeProetaleStructureRing (Spec (.of R))).obj (forget CommRingCat.{u + 1})
    (largeProetaleStructureRing (Spec (.of R))).property

variable (M : Type u) [AddCommGroup M] [Module R M]

/-- The structural presheaf of an R-module on the pro-etale site: its
sections are lifted regular functions tensored with M. -/
def affineProetaleModulePresheaf :
    PresheafOfModules.{u + 1}
      (frameCoefficientRing (largeProetaleStructureRing (Spec (.of R)))).obj :=
  algebraTensorPresheaf (affineProetaleAlgebraPresheaf R) M

/-- Finite projectivity proves the pro-etale sheaf condition. The
presheaf is retained, rather than sheafified. -/
def affineProetaleModule [Module.Finite R M] [Module.Projective R M] :
    SheafOfModules.{u + 1}
      (frameCoefficientRing (largeProetaleStructureRing (Spec (.of R)))) where
  val := affineProetaleModulePresheaf R M
  isSheaf := algebraTensorPresheaf_isSheaf _ (affineProetaleAlgebraPresheaf R) M
    (affineProetaleAlgebraPresheaf_isSheaf R)

@[simp] theorem affineProetaleModulePresheaf_map_tmul
    {U V : (Spec (.of R)).ProEtᵒᵖ} (f : U ⟶ V)
    (a : ULift.{u + 1} Γ(U.unop.left, ⊤)) (m : M) :
    (affineProetaleModulePresheaf R M).map f (a ⊗ₜ[R] m) =
      ULift.up (f.unop.left.appTop a.down) ⊗ₜ[R] m := rfl

end Ladic
