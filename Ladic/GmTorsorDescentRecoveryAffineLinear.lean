/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorDescentRecoveryAffine
public import Ladic.GmTorsorDescentRecoveryLinear

/-! R-linear recovery of associated-line sections from effective
unit-cocycle descent. Scalar compatibility follows from the affine ΓSpec
maps; linearity is proved, never supplied as a comparison hypothesis. -/

@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R]
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))))

/-- Module sections of the associated line on an affine object. -/
abbrev affineAssociatedModuleSections (A : IndEtaleAlgebra R) :=
  torsorAssociatedLineSections.{u + 1, u} (largeProetaleStructureRing (Spec (.of R)))
    (P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R))))
    ((indEtaleAlgebraSpec R).rightOp.obj A)

/-- The canonical R-action on affine regular functions, written through the
ΓSpec isomorphism and the specified algebra structure. -/
def affineAssociatedScalarMap (A : IndEtaleAlgebra R) :
    R →+* ULift.{u + 1} Γ(Spec (.of A.obj), ⊤) :=
  (affineLargeRingCoordinate (.of A.obj)).symm.toRingHom.comp (algebraMap R A.obj)

instance affineAssociatedModuleSections_module (A : IndEtaleAlgebra R) :
    Module R (affineAssociatedModuleSections R P A) :=
  Module.compHom (affineAssociatedModuleSections R P A) (affineAssociatedScalarMap R A)

/-- Restricting a base scalar along an affine arrow gives its specified
algebra image at the target. -/
theorem affineAssociatedScalarMap_restrict {A B : IndEtaleAlgebra R}
    (f : A ⟶ B) (r : R) :
    affineLargeRingCoordinate (.of B.obj)
      ((largeProetaleStructureRing (Spec (.of R))).obj.map
        ((indEtaleAlgebraSpec R).map f.op).op (affineAssociatedScalarMap R A r)) =
      algebraMap R B.obj r := by
  have h := affineLargeRingCoordinate_naturality
    (CommRingCat.ofHom f.hom.hom.toRingHom) (affineAssociatedScalarMap R A r)
  have ha : affineLargeRingCoordinate (.of A.obj) (affineAssociatedScalarMap R A r) =
      algebraMap R A.obj r := (affineLargeRingCoordinate (.of A.obj)).apply_symm_apply _
  exact h.trans ((congrArg f.hom.hom ha).trans (f.hom.hom.commutes r))

/-- Evaluation after restriction to a chosen local frame is R-linear. This
is the scalar coordinate map used by the set-level descent recovery. -/
def affineAssociatedCoverValue {A B : IndEtaleAlgebra R} (f : A ⟶ B)
    (p : (affineGmTorsorSections R P).obj B) :
    affineAssociatedModuleSections R P A →ₗ[R] B.obj where
  toFun x := affineLargeRingCoordinate (.of B.obj)
    (x.val (Over.mk ((indEtaleAlgebraSpec R).map f.op)) p)
  map_add' x y := (affineLargeRingCoordinate (.of B.obj)).map_add _ _
  map_smul' r x := by
    let q := (indEtaleAlgebraSpec R).map f.op
    let O := largeProetaleStructureRing (Spec (.of R))
    let z : O.obj.obj ((indEtaleAlgebraSpec R).rightOp.obj B) := x.val (Over.mk q) p
    let b : O.obj.obj ((indEtaleAlgebraSpec R).rightOp.obj B) :=
      O.obj.map q.op (affineAssociatedScalarMap R A r)
    let e := affineLargeRingCoordinate (.of B.obj)
    change e (b * z) = r • e z
    exact (e.map_mul b z).trans
      ((congrArg (fun c : B.obj => c * e z) (affineAssociatedScalarMap_restrict R f r)).trans
        (Algebra.smul_def r (e z)).symm)

variable (S : Type u) [CommRing S] [Algebra R S] (hS : IsIndEtale R S)
  [Module.FaithfullyFlat R S]
  (p : (affineGmTorsorSections R P).obj (IndEtaleCech.single R S hS))

/-- The already established matching equivalence, with the source expressed
as the module-section subtype rather than equivariant functions. -/
def affineAssociatedModuleMatchingEquiv :
    affineAssociatedModuleSections R P (affineDescentBase R) ≃
      CechUnitMatchingScalars R S ((affineGmTorsorCechCocycle R S hS P p).inverse R S) :=
  (torsorAssociatedLineSectionsEquiv.{u + 1, u}
    (largeProetaleStructureRing (Spec (.of R)))
    (P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R))))
    ((indEtaleAlgebraSpec R).rightOp.obj (affineDescentBase R))).trans
      (affineAssociatedSectionsMatchingEquiv R S hS P p)

/-- Its scalar projection is exactly restriction followed by frame evaluation;
no new bijection is selected for the linear upgrade. -/
theorem affineAssociatedModuleMatchingEquiv_val
    (x : affineAssociatedModuleSections R P (affineDescentBase R)) :
    (affineAssociatedModuleMatchingEquiv R P S hS p x).val =
      affineAssociatedCoverValue R P (affineDescentCoverMap R S hS) p x := by
  let q := (indEtaleAlgebraSpec R).map (affineDescentCoverMap R S hS).op
  let V := (indEtaleAlgebraSpec R).obj (.op (IndEtaleCech.single R S hS))
  change affineLargeRingCoordinate (.of S) (x.val (Over.mk ((𝟙 V) ≫ q)) p) =
    affineLargeRingCoordinate (.of S) (x.val (Over.mk q) p)
  exact congrArg (fun k : V ⟶ (indEtaleAlgebraSpec R).obj (.op (affineDescentBase R)) =>
    affineLargeRingCoordinate (.of S) (x.val (Over.mk k) p)) (Category.id_comp q)

/-- The associated-line section module is R-linearly the matching scalar
submodule, with precisely the previously verified underlying map. -/
def affineAssociatedModuleMatchingLinearEquiv :
    affineAssociatedModuleSections R P (affineDescentBase R) ≃ₗ[R]
      cechUnitMatchingSubmodule R S ((affineGmTorsorCechCocycle R S hS P p).inverse R S) where
  toEquiv := affineAssociatedModuleMatchingEquiv R P S hS p
  map_add' x y := by
    apply Subtype.ext
    change (affineAssociatedModuleMatchingEquiv R P S hS p (x + y)).val =
      (affineAssociatedModuleMatchingEquiv R P S hS p x).val +
        (affineAssociatedModuleMatchingEquiv R P S hS p y).val
    rw [affineAssociatedModuleMatchingEquiv_val, affineAssociatedModuleMatchingEquiv_val,
      affineAssociatedModuleMatchingEquiv_val]
    exact (affineAssociatedCoverValue R P (affineDescentCoverMap R S hS) p).map_add x y
  map_smul' r x := by
    apply Subtype.ext
    change (affineAssociatedModuleMatchingEquiv R P S hS p (r • x)).val =
      r • (affineAssociatedModuleMatchingEquiv R P S hS p x).val
    rw [affineAssociatedModuleMatchingEquiv_val, affineAssociatedModuleMatchingEquiv_val]
    exact (affineAssociatedCoverValue R P (affineDescentCoverMap R S hS) p).map_smul r x

/-- R-linear recovery of the associated module's affine-base sections from
the module constructed by faithfully flat descent. -/
def affineGmTorsorDescentSectionLinearEquiv :
    cechUnitDescendedModule R S ((affineGmTorsorCechCocycle R S hS P p).inverse R S) ≃ₗ[R]
      affineAssociatedModuleSections R P (affineDescentBase R) :=
  (cechUnitDescendedModuleMatchingLinearEquiv R S _).trans
    (affineAssociatedModuleMatchingLinearEquiv R P S hS p).symm

/-- Forgetting the linear structure returns the original affine section
recovery, followed by its established associated-module section equivalence. -/
theorem affineGmTorsorDescentSectionLinearEquiv_toEquiv :
    (affineGmTorsorDescentSectionLinearEquiv R P S hS p).toEquiv =
      (affineGmTorsorDescentSectionEquiv R S hS P p).trans
        (torsorAssociatedLineSectionsEquiv.{u + 1, u}
          (largeProetaleStructureRing (Spec (.of R)))
          (P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R))))
          ((indEtaleAlgebraSpec R).rightOp.obj (affineDescentBase R))).symm := rfl

end Ladic
