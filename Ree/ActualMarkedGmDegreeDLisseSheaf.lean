/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualMarkedGmFiniteEtaleTorsor
public import Ree.MatrixDegreeDExists
public import Ladic.AssociatedVectorLocal
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! A rank-D continuous coefficient sheaf on the original marked Gm,
constructed from its equation torsor and the produced faithful irreducible
degree-D representation. Separately, the finite-etale quotient produces a
faithful degree-D Ree image. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Suzuki
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (n ℓ : ℕ) [Fact ℓ.Prime]
local instance : Fintype (ReeField n) := Fintype.ofFinite _

/-- The finite-dimensional degree-D linear action, with continuity proved
by the finite-dimensional module theorem. -/
def reeMarkedDegreeDContinuousAction : ReeMatrixGroup n →*
    ((Fin (D n) → PadicComplex ℓ) ≃L[PadicComplex ℓ] (Fin (D n) → PadicComplex ℓ)) where
  toFun g := (Matrix.GeneralLinearGroup.toLin
    (matrixDegreeDRep (E := PadicComplex ℓ) n g)).toLinearEquiv.toContinuousLinearEquiv
  map_one' := by
    apply ContinuousLinearEquiv.ext
    funext v
    change (Matrix.GeneralLinearGroup.toLin
      (matrixDegreeDRep (E := PadicComplex ℓ) n 1)).toLinearEquiv v = v
    rw [map_one, map_one]
    rfl
  map_mul' g h := by
    apply ContinuousLinearEquiv.ext
    funext v
    change (Matrix.GeneralLinearGroup.toLin
      (matrixDegreeDRep (E := PadicComplex ℓ) n (g * h))).toLinearEquiv v =
      (Matrix.GeneralLinearGroup.toLin
        (matrixDegreeDRep (E := PadicComplex ℓ) n g)).toLinearEquiv
        ((Matrix.GeneralLinearGroup.toLin
          (matrixDegreeDRep (E := PadicComplex ℓ) n h)).toLinearEquiv v)
    rw [map_mul, map_mul]
    rfl

/-- The coefficient object is a sheaf of modules on the original marked
scheme's pro-etale site. -/
def reeMarkedDegreeDLisseSheaf (hn : 1 ≤ n) :
    SheafOfModules (coefficientRing (actualGm n) (PadicComplex ℓ)) :=
  associatedVectorSheaf (D n) (reeActualGmProetaleAction hn)
    (reeMarkedDegreeDContinuousAction n ℓ)

theorem reeMarkedDegreeDLisseSheaf_isLisse (hn : 1 ≤ n) :
    IsLisseOfRank (reeMarkedDegreeDLisseSheaf n ℓ hn) (D n) := by
  letI := reeActualGmDeckMap_isIso hn
  exact associatedVectorSheaf_isLisse (D n) (reeActualGmProetaleAction hn)
    (reeMarkedDegreeDContinuousAction n ℓ) (reeActualGmProetale_coversTop hn)

/-- The local trivialization is on the original equation cover. -/
def reeMarkedDegreeDLisseSheaf_torsorTrivialization (hn : 1 ≤ n) :
    (reeMarkedDegreeDLisseSheaf n ℓ hn).over (reeActualGmProetaleObject hn) ≅
      (coefficientVectorModule (X := actualGm n) (K := PadicComplex ℓ) (D n)).over
        (reeActualGmProetaleObject hn) := by
  letI := reeActualGmDeckMap_isIso hn
  exact associatedVectorTrivialization (D n) (reeActualGmProetaleAction hn)
    (reeMarkedDegreeDContinuousAction n ℓ)

/-- A finite-etale representation from the original marked torsor's
produced surjective quotient. -/
def reeMarkedDegreeDNativeRepresentation (hn : 1 ≤ n) :
    FiniteEtaleFundamentalGroup (reeMarkedGmBasePoint hn) →*
      Matrix.GeneralLinearGroup (Fin (D n)) (PadicComplex ℓ) :=
  (matrixDegreeDRep (E := PadicComplex ℓ) n).comp (reeMarkedGmMonodromy hn)

theorem reeMarkedDegreeDNativeRepresentation_image (hn : 1 ≤ n) :
    (reeMarkedDegreeDNativeRepresentation n ℓ hn).range =
      (matrixDegreeDRep (E := PadicComplex ℓ) n).range :=
by
  ext x
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨reeMarkedGmMonodromy hn α, rfl⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨α, hα⟩ := reeMarkedGmMonodromy_surjective hn g
    exact ⟨α, congrArg (matrixDegreeDRep (E := PadicComplex ℓ) n) hα⟩

theorem reeMarkedDegreeDNativeRepresentation_isIrreducible (hn : 1 ≤ n) :
    IsIrreducibleMatrixRep (reeMarkedDegreeDNativeRepresentation n ℓ hn) :=
by
  intro W hW
  apply matrixDegreeDRep_isIrreducible (E := PadicComplex ℓ) n hn W
  intro g v hv
  obtain ⟨α, hα⟩ := reeMarkedGmMonodromy_surjective hn g
  have h := hW α v hv
  change (matrixDegreeDRep (E := PadicComplex ℓ) n
    (reeMarkedGmMonodromy hn α) : Matrix (Fin (D n)) (Fin (D n)) (PadicComplex ℓ)).mulVec v ∈ W at h
  rw [hα] at h
  exact h

/-- This is the finite matrix image; its source is the Ree matrix group,
with faithfulness proved. -/
def reeMarkedDegreeDMatrixImageEquivalence (hn : 1 ≤ n) :
    ReeMatrixGroup n ≃* (matrixDegreeDRep (E := PadicComplex ℓ) n).range :=
  MonoidHom.ofInjective (matrixDegreeDRep_injective (E := PadicComplex ℓ) n hn)

end Ree.RationalEquationField
