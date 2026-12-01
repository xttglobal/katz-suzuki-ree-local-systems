/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricProetaleModuleIsoReflection
public import Ladic.GmTorsorZariskiAffineComparison
public import Ladic.ProetaleH1ZariskiLineClassification
public import Ladic.TildeInvertibleLocallyFree

/-! The class in Mathlib's Picard group of the algebraic module
descended from an Ext-defined pro-etale H1(Gm) class. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R]

/-- The algebraization of the torsor representing an H1 class. -/
def affineH1Algebraization
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1) :=
  affineGmTorsorGeometricAlgebraization R
    (proetaleH1FiberTorsor (Spec (.of R))
      (largeProetaleMultiplicativeGroup (Spec (.of R))) x)

/-- Its descended invertible R-module. -/
def affineH1AlgebraicModule
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1) :
    ModuleCat.{u} R :=
  (affineH1Algebraization R x).algebraicModule

instance affineH1AlgebraicModule_invertible
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1) :
    Module.Invertible R (affineH1AlgebraicModule R x) :=
  (affineH1Algebraization R x).invertible

/-- The chosen algebraic module realizes the original associated line. -/
def affineH1AlgebraicModuleAssociatedIso
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1) :
    proetaleH1AssociatedLine (Spec (.of R)) x ≅
      geometricProetaleModule R (affineH1AlgebraicModule R x) :=
  (affineH1Algebraization R x).associatedIso

/-- Its tilde sheaf is the original H1 line. -/
def affineH1AlgebraicModuleZariskiIso
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1) :
    proetaleH1ZariskiLine (Spec (.of R)) x ≅
      tilde (R := CommRingCat.of R) (affineH1AlgebraicModule R x) :=
  affineGmTorsorZariskiIso R
    (proetaleH1FiberTorsor (Spec (.of R))
      (largeProetaleMultiplicativeGroup (Spec (.of R))) x)

/-- The Picard class, using the `CommRing.Pic.mk`. -/
def affineH1PicardClass
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1) :
    CommRing.Pic R :=
  CommRing.Pic.mk R (affineH1AlgebraicModule R x)

theorem affineH1PicardClass_injective : Function.Injective (affineH1PicardClass R) := by
  intro x y h
  obtain ⟨e⟩ := CommRing.Pic.mk_eq_mk_iff.mp h
  exact proetaleH1AssociatedLine_class_eq_of_iso (Spec (.of R)) x y
    (affineH1AlgebraicModuleAssociatedIso R x ≪≫
      geometricProetaleModuleLinearIso R e ≪≫
        (affineH1AlgebraicModuleAssociatedIso R y).symm)

/-- Every invertible R-module occurs, proved through its singleton local
bases and full faithfulness of the tilde functor. -/
theorem affineH1AlgebraicModule_exists_linearEquiv
    (M : ModuleCat.{u} R) [Module.Invertible R M] :
    ∃ x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1,
      Nonempty (affineH1AlgebraicModule R x ≃ₗ[R] M) := by
  obtain ⟨q, hq, _, hI⟩ := tildeInvertible_exists_rankOneLocalGenerators
    (R := CommRingCat.of R) M
  obtain ⟨x, ⟨e⟩⟩ := proetaleH1ZariskiLine_exists_class (Spec (.of R))
    (tilde (R := CommRingCat.of R) M) q hq hI
  exact ⟨x, ⟨((tilde.fullyFaithfulFunctor (R := CommRingCat.of R)).preimageIso
    ((affineH1AlgebraicModuleZariskiIso R x).symm ≪≫ e)).toLinearEquiv⟩⟩

theorem affineH1PicardClass_surjective : Function.Surjective (affineH1PicardClass R) := by
  intro p
  obtain ⟨x, ⟨e⟩⟩ := affineH1AlgebraicModule_exists_linearEquiv R (ModuleCat.of R p)
  exact ⟨x, CommRing.Pic.mk_eq_iff.mpr ⟨e⟩⟩

end Ladic
