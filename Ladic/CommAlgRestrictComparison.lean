/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgBaseChange
public import Ladic.TensorCechPushout

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Scalar restriction agrees with the original R-algebra in a scalar tower,
through an explicit identity-on-elements algebra isomorphism. -/
noncomputable def commAlgRestrictIso (R B A : Type u)
    [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A] [Algebra B A] [IsScalarTower R B A] :
    (commAlgRestrict R B).obj (CommAlgCat.of B A) ≅ CommAlgCat.of R A := by
  let X := (commAlgRestrict R B).obj (CommAlgCat.of B A)
  let e : X ≃ₐ[R] A :=
    { RingEquiv.refl A with
      commutes' := fun r => (IsScalarTower.algebraMap_apply R B A r).symm }
  exact CommAlgCat.isoMk (X := X) (Y := A) e

/-- The comparison retains the scalar arrow. -/
theorem commAlgRestrictIso_unit (R B A : Type u)
    [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A] [Algebra B A] [IsScalarTower R B A] :
    (commAlgRestrictIso R B B).hom ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom R B A) =
      (commAlgRestrict R B).map (commAlgUnit B (CommAlgCat.of B A)) ≫
        (commAlgRestrictIso R B A).hom := by
  ext x
  rfl

/-- Tensor descent over B is descent for the original scalar map as an
R-algebra arrow, including its overlap maps. -/
noncomputable def tensorCechFork_originalIsLimitEquiv (R B A : Type u)
    [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
    (Q : CommAlgCat.{u} R ⥤ Type (u + 1)) :
    IsLimit (tensorCechFork B (commAlgRestrict R B ⋙ Q) (CommAlgCat.of B A)) ≃
      IsLimit (pushoutCechFork Q (CommAlgCat.ofHom (IsScalarTower.toAlgHom R B A))) :=
  (tensorCechFork_restrictIsLimitEquiv R B Q (CommAlgCat.of B A)).trans
    (pushoutCechFork_isoIsLimitEquiv Q _ _
      (commAlgRestrictIso R B B) (commAlgRestrictIso R B A)
      (commAlgRestrictIso_unit R B A))

end Ladic
