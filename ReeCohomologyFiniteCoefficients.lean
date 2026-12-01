/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoefficientAbInjectives
import Ladic.ContinuousRationalCohomologyPullback
import Ladic.ContinuousCoefficientModuleCentralScalars
import Ladic.CoefficientModuleUnitExtNaturality
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Finite coefficient extension in pro-étale sheaf cohomology. Only the
general coefficient results are needed here. -/
noncomputable section
namespace Katz.FiniteCoefficients
open Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev continuousFieldCoefficient (X : Scheme.{0}) (L : Type) [CommRing L]
    [TopologicalSpace L] [IsTopologicalRing L] : Sheaf (ProEt.topology X) Ab.{1} :=
  (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{1})).obj
    (coefficientRing X (ULift.{1} L))

abbrev ContinuousFieldCohomology (X : Scheme.{0}) (L : Type) [CommRing L]
    [TopologicalSpace L] [IsTopologicalRing L] (degree : ℕ) :=
  Sheaf.H.{1,1} (continuousFieldCoefficient X L) degree

def continuousFieldScalar (X : Scheme.{0}) (L : Type) [CommRing L]
    [TopologicalSpace L] [IsTopologicalRing L] :
    L →+* End (continuousFieldCoefficient X L) :=
  (continuousCoefficientScalarAction X (ULift.{1} L)).comp ULift.ringEquiv.symm.toRingHom

instance continuousFieldCohomologyModule (X : Scheme.{0}) (L : Type) [CommRing L]
    [TopologicalSpace L] [IsTopologicalRing L] (degree : ℕ) :
    Module L (ContinuousFieldCohomology X L degree) :=
  additiveFunctorScalarModule (Sheaf.functorH.{1,1} (ProEt.topology X) degree)
    _ (continuousFieldScalar X L)

section Extension
variable (X : Scheme.{0}) (p : ℕ) [Fact p.Prime]
  (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]

local instance coefficientRestrictedModule (degree : ℕ) :
    Module ℚ_[p] (ContinuousFieldCohomology X L degree) :=
  Module.compHom _ (algebraMap ℚ_[p] L)
local instance coefficientRestrictedTower (degree : ℕ) :
    IsScalarTower ℚ_[p] L (ContinuousFieldCohomology X L degree) :=
  ⟨fun a b x => by
    change ((a • b) • x) = (algebraMap ℚ_[p] L a) • (b • x)
    rw [Algebra.smul_def, mul_smul]⟩

def continuousFieldInclusion :
    continuousRationalCoefficient X p ⟶ continuousFieldCoefficient X L :=
  (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{1})).map
    (coefficientRingHom X (algebraMap ℚ_[p] L).ulift
      (continuous_uliftUp.comp ((continuous_algebraMap ℚ_[p] L).comp continuous_uliftDown)))

def continuousFieldCoordinate (f : L →L[ℚ_[p]] ℚ_[p]) :
    continuousFieldCoefficient X L ⟶ continuousRationalCoefficient X p where
  hom := {
    app V := AddCommGrpCat.ofHom (X := C(V.unop.left, ULift.{1} L))
      (Y := C(V.unop.left, ULift.{1} ℚ_[p])) {
      toFun s := ⟨fun x => ULift.up (f (s x).down),
        continuous_uliftUp.comp (f.continuous.comp (continuous_uliftDown.comp s.continuous))⟩
      map_zero' := by
        apply ContinuousMap.ext
        intro x
        exact congrArg ULift.up f.map_zero
      map_add' s t := by
        apply ContinuousMap.ext
        intro x
        exact congrArg ULift.up (f.map_add (s x).down (t x).down) }
    naturality V W g := by
      ext s
      rfl }

private theorem inclusion_scalar (c : ℚ_[p]) :
    continuousRationalCoefficientScalarAction X p c ≫ continuousFieldInclusion X p L =
      continuousFieldInclusion X p L ≫ continuousFieldScalar X L (algebraMap ℚ_[p] L c) := by
  ext V s
  change C(V.unop.left, ULift.{1} ℚ_[p]) at s
  apply ContinuousMap.ext
  intro x
  apply ULift.ext
  exact map_mul (algebraMap ℚ_[p] L) c (s x).down

private theorem coordinate_scalar (f : L →L[ℚ_[p]] ℚ_[p]) (c : ℚ_[p]) :
    continuousFieldScalar X L (algebraMap ℚ_[p] L c) ≫ continuousFieldCoordinate X p L f =
      continuousFieldCoordinate X p L f ≫ continuousRationalCoefficientScalarAction X p c := by
  ext V s
  change C(V.unop.left, ULift.{1} L) at s
  apply ContinuousMap.ext
  intro x
  apply ULift.ext
  change f (algebraMap ℚ_[p] L c * (s x).down) = c * f (s x).down
  rw [← Algebra.smul_def, f.map_smul, smul_eq_mul]

def continuousFieldInclusionH (degree : ℕ) :
    ContinuousRationalCohomology X p degree →ₗ[ℚ_[p]] ContinuousFieldCohomology X L degree where
  __ := Sheaf.H.map (continuousFieldInclusion X p L) degree
  map_smul' := additiveFunctorScalarModule_map_smul
    (Sheaf.functorH.{1,1} (ProEt.topology X) degree)
    (continuousRationalCoefficientScalarAction X p)
    ((continuousFieldScalar X L).comp (algebraMap ℚ_[p] L))
    (continuousFieldInclusion X p L) (inclusion_scalar X p L)

def continuousFieldCoordinateH (f : L →L[ℚ_[p]] ℚ_[p]) (degree : ℕ) :
    ContinuousFieldCohomology X L degree →ₗ[ℚ_[p]] ContinuousRationalCohomology X p degree where
  __ := Sheaf.H.map (continuousFieldCoordinate X p L f) degree
  map_smul' := additiveFunctorScalarModule_map_smul
    (Sheaf.functorH.{1,1} (ProEt.topology X) degree)
    ((continuousFieldScalar X L).comp (algebraMap ℚ_[p] L))
    (continuousRationalCoefficientScalarAction X p)
    (continuousFieldCoordinate X p L f) (coordinate_scalar X p L f)

/-- The canonical coefficient-extension map, using multiplication on the
continuous L coefficient sheaf. -/
def continuousFiniteCoefficientComparisonMap (degree : ℕ) :
    L ⊗[ℚ_[p]] ContinuousRationalCohomology X p degree →ₗ[L]
      ContinuousFieldCohomology X L degree :=
  TensorProduct.AlgebraTensorModule.lift {
    toFun := fun a => a • continuousFieldInclusionH X p L degree
    map_add' := fun a b => add_smul a b _
    map_smul' := fun a b => by
      change (a * b) • continuousFieldInclusionH X p L degree =
        a • (b • continuousFieldInclusionH X p L degree)
      exact (smul_smul _ _ _).symm }

theorem continuousFiniteCoefficientComparisonMap_tmul (degree : ℕ) (a : L)
    (x : ContinuousRationalCohomology X p degree) :
    continuousFiniteCoefficientComparisonMap X p L degree (a ⊗ₜ[ℚ_[p]] x) =
      a • continuousFieldInclusionH X p L degree x := rfl

private theorem coordinate_inclusion_scalar (f : L →L[ℚ_[p]] ℚ_[p]) (a : L) :
    continuousFieldInclusion X p L ≫ continuousFieldScalar X L a ≫
      continuousFieldCoordinate X p L f = continuousRationalCoefficientScalarAction X p (f a) := by
  ext V s
  change C(V.unop.left, ULift.{1} ℚ_[p]) at s
  apply ContinuousMap.ext
  intro x
  apply ULift.ext
  change f (a * algebraMap ℚ_[p] L (s x).down) = f a * (s x).down
  rw [mul_comm a, ← Algebra.smul_def, f.map_smul]
  exact mul_comm _ _

private theorem coordinateH_scaled_inclusion (f : L →L[ℚ_[p]] ℚ_[p]) (degree : ℕ)
    (a : L) (x : ContinuousRationalCohomology X p degree) :
    continuousFieldCoordinateH X p L f degree (a • continuousFieldInclusionH X p L degree x) =
      f a • x := by
  change Sheaf.H.map (continuousFieldCoordinate X p L f) degree
      (Sheaf.H.map (continuousFieldScalar X L a) degree
        (Sheaf.H.map (continuousFieldInclusion X p L) degree x)) =
    Sheaf.H.map (continuousRationalCoefficientScalarAction X p (f a)) degree x
  rw [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply,
    coordinate_inclusion_scalar]

variable [FiniteDimensional ℚ_[p] L]

private theorem coefficient_basis_identity :
    let B := Module.finBasis ℚ_[p] L
    (∑ i : Fin (Module.finrank ℚ_[p] L),
      continuousFieldCoordinate X p L (B.coord i).toContinuousLinearMap ≫
        continuousFieldInclusion X p L ≫ continuousFieldScalar X L (B i)) =
      𝟙 (continuousFieldCoefficient X L) := by
  classical
  let B := Module.finBasis ℚ_[p] L
  ext V s
  change C(V.unop.left, ULift.{1} L) at s
  apply ContinuousMap.ext
  intro x
  apply ULift.ext
  let ev : End (continuousFieldCoefficient X L) →+ L := {
    toFun g := by
      let v : C(V.unop.left, ULift.{1} L) := (g.hom.app V).hom s
      exact (v x).down
    map_zero' := rfl
    map_add' _ _ := rfl }
  change ev (∑ i, continuousFieldCoordinate X p L (B.coord i).toContinuousLinearMap ≫
      continuousFieldInclusion X p L ≫ continuousFieldScalar X L (B i)) = (s x).down
  rw [map_sum]
  change (∑ i, B i * algebraMap ℚ_[p] L (B.coord i (s x).down)) = (s x).down
  simpa only [Module.Basis.coord_apply, Algebra.smul_def, mul_comm] using B.sum_repr (s x).down

private def coefficientBasisBack (degree : ℕ) :
    ContinuousFieldCohomology X L degree →ₗ[ℚ_[p]]
      L ⊗[ℚ_[p]] ContinuousRationalCohomology X p degree :=
  ∑ i : Fin (Module.finrank ℚ_[p] L),
    (TensorProduct.mk ℚ_[p] L (ContinuousRationalCohomology X p degree)
      (Module.finBasis ℚ_[p] L i)).comp
        (continuousFieldCoordinateH X p L
          ((Module.finBasis ℚ_[p] L).coord i).toContinuousLinearMap degree)

private theorem coefficientBasisBack_forward (degree : ℕ) :
    Function.LeftInverse (coefficientBasisBack X p L degree)
      (continuousFiniteCoefficientComparisonMap X p L degree) := by
  classical
  intro z
  let B := Module.finBasis ℚ_[p] L
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add z w hz hw => rw [map_add, map_add, hz, hw]
  | tmul a x =>
    rw [continuousFiniteCoefficientComparisonMap_tmul]
    simp only [coefficientBasisBack, LinearMap.sum_apply, LinearMap.comp_apply]
    change (∑ i, B i ⊗ₜ[ℚ_[p]]
      continuousFieldCoordinateH X p L (B.coord i).toContinuousLinearMap degree
        (a • continuousFieldInclusionH X p L degree x)) = a ⊗ₜ[ℚ_[p]] x
    simp only [coordinateH_scaled_inclusion]
    calc
      (∑ i, B i ⊗ₜ[ℚ_[p]] (B.repr a i • x)) =
          (∑ i, (B.repr a i • B i)) ⊗ₜ[ℚ_[p]] x := by
        rw [TensorProduct.sum_tmul]
        apply Finset.sum_congr rfl
        intro i _
        exact (TensorProduct.smul_tmul _ _ _).symm
      _ = a ⊗ₜ[ℚ_[p]] x := congrArg (fun q => q ⊗ₜ[ℚ_[p]] x) (B.sum_repr a)

private theorem coefficientBasisBack_reverse (degree : ℕ) :
    Function.RightInverse (coefficientBasisBack X p L degree)
      (continuousFiniteCoefficientComparisonMap X p L degree) := by
  classical
  intro y
  let B := Module.finBasis ℚ_[p] L
  let H := Sheaf.functorH.{1,1} (ProEt.topology X) degree
  let maps (i : Fin (Module.finrank ℚ_[p] L)) :=
    continuousFieldCoordinate X p L (B.coord i).toContinuousLinearMap ≫
      continuousFieldInclusion X p L ≫ continuousFieldScalar X L (B i)
  have hh := congrArg (fun q => H.map q y) (coefficient_basis_identity X p L)
  have hsum : (∑ i, Sheaf.H.map (maps i) degree y) = y := by
    change (∑ i, H.map (maps i) y) = y
    let ev : End (H.obj (continuousFieldCoefficient X L)) →+
        H.obj (continuousFieldCoefficient X L) := {
      toFun := fun q => q.hom y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    rw [H.map_sum, H.map_id] at hh
    change ev (∑ i, H.map (maps i)) = y at hh
    exact (map_sum ev (fun i => H.map (maps i)) Finset.univ).symm.trans hh
  simp only [coefficientBasisBack, LinearMap.sum_apply, LinearMap.comp_apply]
  change continuousFiniteCoefficientComparisonMap X p L degree
    (∑ i, B i ⊗ₜ[ℚ_[p]] continuousFieldCoordinateH X p L
      (B.coord i).toContinuousLinearMap degree y) = y
  rw [map_sum]
  calc
    _ = ∑ i, Sheaf.H.map (maps i) degree y := by
      apply Finset.sum_congr rfl
      intro i _
      rw [continuousFiniteCoefficientComparisonMap_tmul]
      change Sheaf.H.map (continuousFieldScalar X L (B i)) degree
          (Sheaf.H.map (continuousFieldInclusion X p L) degree
            (Sheaf.H.map (continuousFieldCoordinate X p L (B.coord i).toContinuousLinearMap)
              degree y)) = _
      rw [Sheaf.H.map_comp_apply, Sheaf.H.map_comp_apply]
    _ = y := hsum

/-- Finite coefficient exchange is bijective in every degree. -/
def continuousFiniteCoefficientEquiv (degree : ℕ) :
    L ⊗[ℚ_[p]] ContinuousRationalCohomology X p degree ≃ₗ[L]
      ContinuousFieldCohomology X L degree :=
  LinearEquiv.ofBijective (continuousFiniteCoefficientComparisonMap X p L degree)
    ⟨(coefficientBasisBack_forward X p L degree).injective,
      (coefficientBasisBack_reverse X p L degree).surjective⟩

end Extension

section Pullback
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  (L : Type) [NormedField L]

def continuousFieldCoefficientInverseImageMap :
    (proetaleAbInverseImage f).obj (continuousFieldCoefficient Y L) ⟶
      continuousFieldCoefficient X L :=
  ((proetaleAbInverseImageAdjunction f).homEquiv _ _).symm
    (continuousCoefficientAbBaseChange f (ULift.{1} L))

private theorem continuousFieldCoefficientInverseImageMap_scalar (a : L) :
    (proetaleAbInverseImage f).map (continuousFieldScalar Y L a) ≫
      continuousFieldCoefficientInverseImageMap f L =
    continuousFieldCoefficientInverseImageMap f L ≫ continuousFieldScalar X L a :=
  (proetaleAbInverseImageAdjunction f).homEquiv_naturality_right_square
    (continuousFieldScalar Y L a)
    (continuousCoefficientAbBaseChange f (ULift.{1} L))
    (continuousCoefficientAbBaseChange f (ULift.{1} L))
    (continuousFieldScalar X L a)
    (continuousCoefficientAbBaseChange_scalar f (ULift.{1} L) (ULift.up a))

def continuousFieldCohomologyPullback (degree : ℕ) :
    ContinuousFieldCohomology Y L degree →+ ContinuousFieldCohomology X L degree :=
  (Sheaf.H.map (continuousFieldCoefficientInverseImageMap f L) degree).comp
    (proetaleCohomologyPullback f (continuousFieldCoefficient Y L) degree)

def continuousFieldCohomologyPullbackLinearMap (degree : ℕ) :
    ContinuousFieldCohomology Y L degree →ₗ[L] ContinuousFieldCohomology X L degree where
  __ := continuousFieldCohomologyPullback f L degree
  map_smul' a x := (proetaleCohomologyPullback_coefficient_square f
    (continuousFieldScalar Y L a) (continuousFieldScalar X L a)
    (continuousFieldCoefficientInverseImageMap f L)
    (continuousFieldCoefficientInverseImageMap f L)
    (continuousFieldCoefficientInverseImageMap_scalar f L a) degree x).symm

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]

attribute [local instance] coefficientRestrictedModule coefficientRestrictedTower

private theorem continuousFieldInclusion_inverseImage :
    (proetaleAbInverseImage f).map (continuousFieldInclusion Y p L) ≫
      continuousFieldCoefficientInverseImageMap f L =
    continuousRationalCoefficientInverseImageMap f p ≫ continuousFieldInclusion X p L :=
  (proetaleAbInverseImageAdjunction f).homEquiv_naturality_right_square
    (continuousFieldInclusion Y p L)
    (continuousCoefficientAbBaseChange f (ULift.{1} L))
    (continuousRationalCoefficientBaseChange f p)
    (continuousFieldInclusion X p L)
    (continuousCoefficientAbBaseChange_coefficient f (algebraMap ℚ_[p] L).ulift
      (continuous_uliftUp.comp ((continuous_algebraMap ℚ_[p] L).comp continuous_uliftDown)))

/-- Naturality follows from the inverse-image coefficient square, not
from transporting the geometric pullback. -/
theorem continuousFiniteCoefficientComparisonMap_pullback (degree : ℕ) :
    (continuousFiniteCoefficientComparisonMap X p L degree).comp
      ((continuousRationalCohomologyPullbackLinearMap f p degree).baseChange L) =
    (continuousFieldCohomologyPullbackLinearMap f L degree).comp
      (continuousFiniteCoefficientComparisonMap Y p L degree) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  rw [LinearMap.comp_apply, LinearMap.baseChange_tmul,
    continuousFiniteCoefficientComparisonMap_tmul, LinearMap.comp_apply,
    continuousFiniteCoefficientComparisonMap_tmul, map_smul]
  exact congrArg (fun y => a • y)
    (proetaleCohomologyPullback_coefficient_square f
      (continuousFieldInclusion Y p L) (continuousFieldInclusion X p L)
      (continuousRationalCoefficientInverseImageMap f p)
      (continuousFieldCoefficientInverseImageMap f L)
      (continuousFieldInclusion_inverseImage f L p) degree x)

end Pullback
end Katz.FiniteCoefficients
