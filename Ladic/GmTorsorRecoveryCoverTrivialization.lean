/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorAffineRecoveryMap
public import Ladic.GmTorsorRecoveryCoverCoordinates
public import Ladic.ScalarExtensionLineTrivialization
public import Ladic.ProetaleTorsorAssociatedLine

/-! On the faithfully flat affine cover, the canonical recovery map is the
chosen effective-descent trivialization in the original torsor frame. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

variable (R : Type u) [CommRing R]
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))))
  (S : Type u) [CommRing S] [Algebra R S] (hS : IsIndEtale R S)
  [Module.FaithfullyFlat R S]
  (p : (affineGmTorsorSections R P).obj (IndEtaleCech.single R S hS))

local notation "V" => (indEtaleAlgebraSpec R).obj (op (IndEtaleCech.single R S hS))
local notation "B" => (affineProetaleAlgebraPresheaf R).obj (op V)
local notation "g" => (affineGmTorsorCechCocycle R S hS P p).inverse R S
local notation "D" => cechUnitDescendedModule R S g
local notation "O" => largeProetaleStructureRing (Spec (.of R))
local notation "Q" => P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R)))
local notation "L" => proetaleTorsorAssociatedLine (Spec (.of R)) P

local instance : Algebra S B :=
  (affineLargeRingCoordinate (.of S)).symm.toRingHom.toAlgebra

local instance : IsScalarTower R S B :=
  IsScalarTower.of_algebraMap_eq (fun r => by
    change algebraMap R B r = (affineLargeRingCoordinate (.of S)).symm (algebraMap R S r)
    exact (congrArg (fun f => f r)
      (affineAssociatedScalarMap_eq R (IndEtaleCech.single R S hS))).symm)

/-- The descent trivialization extended to the cover's large structural
coefficient ring. -/
def affineGmTorsorRecoveryCoverTrivialization : B ⊗[R] D ≃ₗ[B] B :=
  scalarExtensionLineTrivialization R S B D (cechUnitDescentLinearEquiv R S g)

/-- Evaluation in the chosen torsor frame identifies the canonical recovery
map with its scalar-extension trivialization. -/
theorem affineGmTorsorRecoveryCover_evaluation_eq :
    (torsorAssociatedLineEvaluation.{u + 1, u} O Q p).toLinearMap.comp
      ((affineGmTorsorRecoveryMap R P S hS p).val.app (op V)).hom =
        (affineGmTorsorRecoveryCoverTrivialization R P S hS p).toLinearMap := by
  let ev : (L).val.obj (op V) ≃ₗ[B] B :=
    torsorAssociatedLineEvaluation.{u + 1, u} O Q p
  let q := (indEtaleAlgebraSpec R).map (affineDescentCoverMap R S hS).op
  have hq : (affineDescentBaseIsTerminal R).from V = q :=
    (affineDescentBaseIsTerminal R).hom_ext _ _
  have hv (m : D) :
      ev ((L).val.map ((affineDescentBaseIsTerminal R).from V).op
        (affineGmTorsorDescentSectionLinearEquiv R P S hS p m)) =
      (affineLargeRingCoordinate (.of S)).symm
        (cechUnitDescentLinearEquiv R S g ((1 : S) ⊗ₜ[R] m)) := by
    have hc := affineGmTorsorDescentSection_coverEvaluation R P S hS p m
    have hlocal : ev ((L).val.map q.op
        (affineGmTorsorDescentSectionLinearEquiv R P S hS p m)) =
        (affineLargeRingCoordinate (.of S)).symm
          (cechUnitDescentLinearEquiv R S g ((1 : S) ⊗ₜ[R] m)) :=
      (affineLargeRingCoordinate (.of S)).injective
        (hc.trans ((affineLargeRingCoordinate (.of S)).apply_symm_apply _).symm)
    exact (congrArg (fun k : V ⟶ (indEtaleAlgebraSpec R).obj (op (affineDescentBase R)) =>
      ev ((L).val.map k.op (affineGmTorsorDescentSectionLinearEquiv R P S hS p m))) hq).trans hlocal
  apply AlgebraTensorModule.ext (R := R) (A := B) (M := B) (N := D) (P := B)
  intro b m
  change ev ((affineGmTorsorRecoveryMap R P S hS p).val.app (op V) (b ⊗ₜ[R] m)) =
    scalarExtensionLineTrivialization R S B D (cechUnitDescentLinearEquiv R S g) (b ⊗ₜ[R] m)
  let x : (L).val.obj (op V) :=
    (L).val.map ((affineDescentBaseIsTerminal R).from V).op
      (affineGmTorsorDescentSectionLinearEquiv R P S hS p m)
  let v : B := ev x
  let c : B := (affineLargeRingCoordinate (.of S)).symm
    (cechUnitDescentLinearEquiv R S g ((1 : S) ⊗ₜ[R] m))
  have hvc : v = c := hv m
  calc
    _ = ev (b • x) :=
      congrArg ev (affineGmTorsorRecoveryMap_tmul R P S hS p (op V) b m)
    _ = b * v := ev.map_smul b x
    _ = b * c := congrArg (fun z : B => b * z) hvc
    _ = _ := (scalarExtensionLineTrivialization_tmul R S B D
      (cechUnitDescentLinearEquiv R S g) b m).symm

/-- Elementwise form of the frame comparison, on the unchanged
underlying module presheaf. -/
theorem affineGmTorsorRecoveryCoverTrivialization_evaluation (x : B ⊗[R] D) :
    torsorAssociatedLineEvaluation.{u + 1, u} O Q p
      ((affineGmTorsorRecoveryPresheafMap R P S hS p).app (op V) x) =
        affineGmTorsorRecoveryCoverTrivialization R P S hS p x :=
  LinearMap.congr_fun (affineGmTorsorRecoveryCover_evaluation_eq R P S hS p) x

/-- The canonical recovery is bijective on the trivializing cover. -/
theorem affineGmTorsorRecoveryCover_bijective :
    Function.Bijective ((affineGmTorsorRecoveryMap R P S hS p).val.app (op V)) := by
  let ev : (L).val.obj (op V) ≃ₗ[B] B :=
    torsorAssociatedLineEvaluation.{u + 1, u} O Q p
  have h : Function.Bijective (ev ∘
      (affineGmTorsorRecoveryMap R P S hS p).val.app (op V)) := by
    change Function.Bijective
      ((ev.toLinearMap.comp ((affineGmTorsorRecoveryMap R P S hS p).val.app (op V)).hom))
    rw [affineGmTorsorRecoveryCover_evaluation_eq]
    exact (affineGmTorsorRecoveryCoverTrivialization R P S hS p).bijective
  exact h.of_comp_left ev.injective

end Ladic
