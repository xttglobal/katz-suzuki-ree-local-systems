/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.GmTorsorDescentRecoveryAffineLinear
public import Ladic.GeometricProetaleModuleAffine
public import Ladic.AlgebraTensorGlobalSections

/-! The affine terminal object and scalar identification needed to extend
recovered global sections to a structural module-sheaf morphism. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R]

/-- The affine descent base has identity structural morphism. -/
theorem affineDescentBase_hom :
    ((indEtaleAlgebraSpec R).obj (op (affineDescentBase R))).hom =
      𝟙 (Spec (.of R)) := by
  change Spec.map (CommRingCat.ofHom (algebraMap R R)) = _
  exact Spec.map_id (.of R)

/-- The affine object used for recovered sections is terminal in the
pro-etale site, not merely isomorphic to a stipulated terminal. -/
def affineDescentBaseIsTerminal :
    IsTerminal ((indEtaleAlgebraSpec R).obj (op (affineDescentBase R))) :=
  IsTerminal.ofUniqueHom
    (fun U => MorphismProperty.Over.homMk U.hom (by
      rw [affineDescentBase_hom]
      exact Category.comp_id U.hom))
    (by
      intro U f
      apply MorphismProperty.Over.Hom.ext
      calc
        f.left = f.left ≫ 𝟙 (Spec (.of R)) := (Category.comp_id f.left).symm
        _ = f.left ≫ ((indEtaleAlgebraSpec R).obj (op (affineDescentBase R))).hom :=
          congrArg (fun k => f.left ≫ k) (affineDescentBase_hom R).symm
        _ = U.hom := MorphismProperty.Over.w f)

/-- The scalar action used in the recovered affine sections is the
structural R-algebra action. This is ΓSpec inverse naturality. -/
theorem affineAssociatedScalarMap_eq (A : IndEtaleAlgebra R) :
    affineAssociatedScalarMap R A =
      algebraMap R ((affineProetaleAlgebraPresheaf R).obj
        ((indEtaleAlgebraSpec R).rightOp.obj A)) := by
  apply RingHom.ext
  intro r
  apply ULift.ext
  change (ΓSpecIso (.of A.obj)).inv (algebraMap R A.obj r) =
    (Spec.map (CommRingCat.ofHom (algebraMap R A.obj))).appTop
      ((ΓSpecIso (.of R)).inv r)
  exact congrArg (fun k : CommRingCat.of R ⟶ _ => k r)
    (ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A.obj)))

variable (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))))

/-- Identity on section elements, with the previously recovered R-action
identified with restriction of the structural scalar action. -/
def affineAssociatedSectionsBaseLinearEquiv (A : IndEtaleAlgebra R) :
    affineAssociatedModuleSections R P A ≃ₗ[R]
      algebraModuleSectionsOverBase (affineProetaleAlgebraPresheaf R)
        (torsorAssociatedLine.{u+1,u} (largeProetaleStructureRing (Spec (.of R)))
          (P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R))))).val
        ((indEtaleAlgebraSpec R).rightOp.obj A) where
  toEquiv := Equiv.refl _
  map_add' _ _ := rfl
  map_smul' r x := by
    let y : affineAssociatedModuleSections R P A := x
    change affineAssociatedScalarMap R A r • y =
      algebraMap R ((affineProetaleAlgebraPresheaf R).obj
        ((indEtaleAlgebraSpec R).rightOp.obj A)) r • y
    exact congrArg (fun a : (largeProetaleStructureRing (Spec (.of R))).obj.obj
        ((indEtaleAlgebraSpec R).rightOp.obj A) => a • y)
      (congrArg (fun k => k r) (affineAssociatedScalarMap_eq R A))

end Ladic
