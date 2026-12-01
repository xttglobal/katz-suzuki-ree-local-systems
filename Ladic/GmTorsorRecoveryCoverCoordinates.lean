/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorDescentRecoveryAffineLinear
public import Ladic.CechUnitDescentMatchingTrivialization

/-! The affine section recovery preserves the chosen torsor frame. Its
evaluation on the trivializing cover is the effective-descent counit. -/

@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R]
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))))
  (S : Type u) [CommRing S] [Algebra R S] (hS : IsIndEtale R S)
  [Module.FaithfullyFlat R S]
  (p : (affineGmTorsorSections R P).obj (IndEtaleCech.single R S hS))

/-- The recovery map has the already verified matching coordinates. -/
theorem affineGmTorsorDescentSection_coverValue
    (m : cechUnitDescendedModule R S
      ((affineGmTorsorCechCocycle R S hS P p).inverse R S)) :
    affineAssociatedCoverValue R P (affineDescentCoverMap R S hS) p
      (affineGmTorsorDescentSectionLinearEquiv R P S hS p m) =
        (cechUnitDescendedModuleMatchingLinearEquiv R S
          ((affineGmTorsorCechCocycle R S hS P p).inverse R S) m).val := by
  let e := affineAssociatedModuleMatchingLinearEquiv R P S hS p
  let n := cechUnitDescendedModuleMatchingLinearEquiv R S
    ((affineGmTorsorCechCocycle R S hS P p).inverse R S) m
  have he : (affineAssociatedModuleMatchingEquiv R P S hS p (e.symm n)).val = n.val :=
    congrArg Subtype.val (e.apply_symm_apply n)
  exact (affineAssociatedModuleMatchingEquiv_val R P S hS p (e.symm n)).symm.trans he

/-- Sheaf restriction followed by frame evaluation has precisely the same
scalar as the previously constructed cover-value map. -/
theorem affineAssociatedCoverEvaluation_eq
    (x : affineAssociatedModuleSections R P (affineDescentBase R)) :
    affineLargeRingCoordinate (.of S)
      (torsorAssociatedLineEvaluation.{u + 1, u} (largeProetaleStructureRing (Spec (.of R)))
        (P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R)))) p
        ((torsorAssociatedLine.{u + 1, u} (largeProetaleStructureRing (Spec (.of R)))
          (P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R))))).val.map
          ((indEtaleAlgebraSpec R).map (affineDescentCoverMap R S hS).op).op x)) =
      affineAssociatedCoverValue R P (affineDescentCoverMap R S hS) p x := by
  let q := (indEtaleAlgebraSpec R).map (affineDescentCoverMap R S hS).op
  let V := (indEtaleAlgebraSpec R).obj (.op (IndEtaleCech.single R S hS))
  change affineLargeRingCoordinate (.of S) (x.val (Over.mk ((𝟙 V) ≫ q)) p) =
    affineLargeRingCoordinate (.of S) (x.val (Over.mk q) p)
  exact congrArg (fun k : V ⟶ (indEtaleAlgebraSpec R).obj (.op (affineDescentBase R)) =>
    affineLargeRingCoordinate (.of S) (x.val (Over.mk k) p)) (Category.id_comp q)

/-- Recovery of global sections agrees with the original effective-descent
trivialization after restriction to the cover and torsor evaluation. -/
theorem affineGmTorsorDescentSection_coverEvaluation
    (m : cechUnitDescendedModule R S
      ((affineGmTorsorCechCocycle R S hS P p).inverse R S)) :
    affineLargeRingCoordinate (.of S)
      (torsorAssociatedLineEvaluation.{u + 1, u} (largeProetaleStructureRing (Spec (.of R)))
        (P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R)))) p
        ((torsorAssociatedLine.{u + 1, u} (largeProetaleStructureRing (Spec (.of R)))
          (P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R))))).val.map
          ((indEtaleAlgebraSpec R).map (affineDescentCoverMap R S hS).op).op
          (affineGmTorsorDescentSectionLinearEquiv R P S hS p m))) =
      cechUnitDescentLinearEquiv R S
        ((affineGmTorsorCechCocycle R S hS P p).inverse R S) ((1 : S) ⊗ₜ[R] m) :=
  (affineAssociatedCoverEvaluation_eq R P S hS p _).trans
    ((affineGmTorsorDescentSection_coverValue R P S hS p m).trans
      (cechUnitDescentLinearEquiv_one_tmul R S _ m).symm)

end Ladic
