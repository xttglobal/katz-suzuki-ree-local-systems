/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.CategoryTheory.Preadditive.Basic

/-! Transport a forward map of short complexes through a natural square
of coefficient and underlying-sheaf functors. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits
variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D]
  (P : C ⥤ C) (U : C ⥤ D) (Q : D ⥤ D)
  [P.PreservesZeroMorphisms] [U.PreservesZeroMorphisms] [Q.PreservesZeroMorphisms]
  (δ : P ⋙ U ≅ U ⋙ Q)

theorem functorForwardSquare_comm {A B : C} (f : A ⟶ B)
    (a : A ⟶ P.obj A) (b : B ⟶ P.obj B)
    (h : a ≫ P.map f = f ≫ b) :
    (U.map a ≫ δ.hom.app A) ≫ Q.map (U.map f) =
      U.map f ≫ (U.map b ≫ δ.hom.app B) := by
  calc
    _ = U.map a ≫ (δ.hom.app A ≫ Q.map (U.map f)) := Category.assoc _ _ _
    _ = U.map a ≫ (U.map (P.map f) ≫ δ.hom.app B) :=
      congrArg (fun k => U.map a ≫ k) (δ.hom.naturality f).symm
    _ = (U.map a ≫ U.map (P.map f)) ≫ δ.hom.app B :=
      (Category.assoc _ _ _).symm
    _ = U.map (a ≫ P.map f) ≫ δ.hom.app B :=
      congrArg (fun k => k ≫ δ.hom.app B) (U.map_comp a (P.map f)).symm
    _ = U.map (f ≫ b) ≫ δ.hom.app B :=
      congrArg (fun k => U.map k ≫ δ.hom.app B) h
    _ = (U.map f ≫ U.map b) ≫ δ.hom.app B :=
      congrArg (fun k => k ≫ δ.hom.app B) (U.map_comp f b)
    _ = _ := Category.assoc _ _ _

def shortComplexForwardFunctorSquare (S : ShortComplex C) (φ : S ⟶ S.map P) :
    S.map U ⟶ (S.map U).map Q where
  τ₁ := U.map φ.τ₁ ≫ δ.hom.app S.X₁
  τ₂ := U.map φ.τ₂ ≫ δ.hom.app S.X₂
  τ₃ := U.map φ.τ₃ ≫ δ.hom.app S.X₃
  comm₁₂ := functorForwardSquare_comm P U Q δ S.f φ.τ₁ φ.τ₂ φ.comm₁₂
  comm₂₃ := functorForwardSquare_comm P U Q δ S.g φ.τ₂ φ.τ₃ φ.comm₂₃

end Ladic
