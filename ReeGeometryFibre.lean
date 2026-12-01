/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecialization
import Ree.OriginalLocalFourierProductCurve
import Ree.ReeCurveSmooth
import Ree.ReeCurveDeckAction

/-! The explicit proper compactification of the descended Ree product cover
and its two deck actions, in the compact-pair coordinates used by the
specialization comparison. -/
noncomputable section
namespace Ree.LaurentTower
open Polynomial Ladic CategoryTheory AlgebraicGeometry Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

variable {L : Type} [Field L] [CharP L 3] (n : ℕ) (s : L) (hs : s ≠ 0)

local notation "A" => OriginalLocalFourierProductAlgebra n s
local notation "B" => QuadraticLocalCurveAlgebra n s
local notation "P" => InfinityChart.gluedCurve n s hs

/-- The product affine cover identified with the affine chart of the proper
cubic Fourier curve. -/
def originalGeometryFibreAffineIso : Spec (.of A) ≅ quadraticLocalCurve n s := by
  letI := quadraticCurveQuotientAlgebra n s
  let e := originalLocalFourierProductCurveEquiv n s hs
  exact (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).symm

def originalGeometryFibreOpen : Spec (.of A) ⟶ P :=
  (originalGeometryFibreAffineIso n s hs).hom ≫ InfinityChart.affineInclusion n s hs

instance originalGeometryFibreOpen_isOpen : IsOpenImmersion (originalGeometryFibreOpen n s hs) := by
  letI := (InfinityChart.chartInclusions_open n s hs).1
  unfold originalGeometryFibreOpen
  infer_instance

instance originalGeometryFibreStructure_proper :
    IsProper (InfinityChart.gluedStructure n s hs) :=
  InfinityChart.gluedStructure_proper n s hs

/-- The compactification is over the very same coefficient field as the
original product algebra. -/
theorem originalGeometryFibre_structureSquare :
    originalGeometryFibreOpen n s hs ≫ InfinityChart.gluedStructure n s hs =
      Spec.map (CommRingCat.ofHom ((algebraMap L[X] A).comp Polynomial.C)) := by
  letI := quadraticCurveQuotientAlgebra n s
  let e := originalLocalFourierProductCurveEquiv n s hs
  have base (x : L) : e (algebraMap L[X] A (C x)) = algebraMap L[X] B (C x) := by
    change e (algebraMap (LocalQuotientCurveAlgebra n s) A
      (algebraMap L[X] (LocalQuotientCurveAlgebra n s) (C x))) = _
    rw [e.commutes]
    exact (quadraticCurveQuotientHom n s).commutes x
  rw [originalGeometryFibreOpen, Category.assoc, InfinityChart.affineInclusion_structure]
  change Spec.map (CommRingCat.ofHom e.toRingEquiv.symm.toRingHom) ≫
    (Spec.map (CommRingCat.ofHom (algebraMap L[X] B)) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : L →+* L[X]))) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of L ⟶ CommRingCat.of A => Spec.map f)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change e.symm (algebraMap L[X] B (C x)) = algebraMap L[X] A (C x)
  exact e.symm_apply_eq.mpr (base x).symm

private def transportFibreAut (a : quadraticLocalCurve n s ≅ quadraticLocalCurve n s)
    (b : P ≅ P) (square : a.hom ≫ InfinityChart.affineInclusion n s hs =
      InfinityChart.affineInclusion n s hs ≫ b.hom) :
    CompactPairAut (originalGeometryFibreOpen n s hs) := by
  let e := originalGeometryFibreAffineIso n s hs
  refine ⟨e ≪≫ a ≪≫ e.symm, b, ?_⟩
  change (e.hom ≫ a.hom ≫ e.inv) ≫ e.hom ≫ InfinityChart.affineInclusion n s hs =
    (e.hom ≫ InfinityChart.affineInclusion n s hs) ≫ b.hom
  simp only [Category.assoc, Iso.inv_hom_id_assoc, square]

/-- The quadratic deck involution on the full affine product and its proper
compactification. -/
def originalGeometryFibreQuadraticDeck :
    CompactPairAut (originalGeometryFibreOpen n s hs) :=
  transportFibreAut n s hs (InfinityChart.specIso (quadraticLocalCurveReflection n s))
    (InfinityChart.globalReflectionIso n s hs)
    (InfinityChart.globalReflectionIso_affine n s hs).symm

/-- The cubic deck translation on the full affine product and its proper
compactification. -/
def originalGeometryFibreCubicDeck (d : ZMod 3) :
    CompactPairAut (originalGeometryFibreOpen n s hs) :=
  transportFibreAut n s hs
    (InfinityChart.specIso (quadraticLocalCurveCubicAction n s (Multiplicative.ofAdd d)))
    (InfinityChart.globalCubicIso n s hs d)
    (InfinityChart.globalCubicIso_affine n s hs d).symm

/-- The compact H¹ of the full affine product inside the original proper
curve. -/
abbrev OriginalGeometryCompactHOne (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E] :=
  CompactHOne E (originalGeometryFibreOpen n s hs)

/-- The simultaneous eigenvectors for the specified cubic character and
the negative quadratic deck character on the original geometric fibre. -/
def originalGeometryCharacter (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    (ψ : E) : Submodule E (OriginalGeometryCompactHOne n s hs E) :=
  LinearMap.ker (compactHOneAction E (originalGeometryFibreQuadraticDeck n s hs) +
    LinearMap.id) ⊓
  LinearMap.ker (compactHOneAction E (originalGeometryFibreCubicDeck n s hs 1) -
    ψ • LinearMap.id)

end Ree.LaurentTower
