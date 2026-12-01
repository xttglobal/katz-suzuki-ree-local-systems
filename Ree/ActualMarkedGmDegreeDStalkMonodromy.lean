/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualMarkedGmDegreeDLisseSheaf
public import Ladic.FiniteEtaleAssociatedVectorStalkEquivalence
public import Mathlib.RingTheory.Polynomial.Basic

/-! The original marked degree-D coefficient sheaf has an identified
finite-etale section stalk. Its fundamental group action is the original
faithful irreducible matrix representation. This identifies the constructed
sheaf's geometric monodromy. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Suzuki
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (n ℓ : ℕ) [Fact ℓ.Prime]
local instance : Fintype (ReeField n) := Fintype.ofFinite _
local instance : IsNoetherianRing (LaurentPolynomial (LaurentTower.Constants n)) :=
  IsLocalization.isNoetherianRing
    (Submonoid.powers (Polynomial.X : Polynomial (LaurentTower.Constants n)))
    (LaurentPolynomial (LaurentTower.Constants n)) inferInstance

/-- This identifies the two deck actions by their original scheme
arrows, rather than supplying a sheaf or stalk correspondence. -/
theorem reeMarkedGmFiniteEtaleProetaleAction (hn : 1 ≤ n) :
    finiteEtaleAssociatedProetaleAction (reeMarkedGmFiniteEtaleObject hn)
      (reeMarkedGmDeckAction hn) = reeActualGmProetaleAction hn := by
  apply MonoidHom.ext
  intro g
  apply Iso.ext
  apply MorphismProperty.Over.Hom.ext
  rfl

/-- The vector fiber is constructed from sections and clopen finite-etale
refinements at the original marked geometric point. -/
def reeMarkedDegreeDLisseStalkEquivalence (hn : 1 ≤ n) :
    finiteEtaleCoefficientSheafGeometricStalk (reeMarkedGmBasePoint hn)
      (reeMarkedDegreeDLisseSheaf n ℓ hn) ≃ (Fin (D n) → PadicComplex ℓ) := by
  letI : IsIso (proetaleDeckMap
      (finiteEtaleAssociatedProetaleAction (reeMarkedGmFiniteEtaleObject hn)
        (reeMarkedGmDeckAction hn))) := by
    rw [reeMarkedGmFiniteEtaleProetaleAction]
    exact reeActualGmDeckMap_isIso hn
  exact finiteEtaleAssociatedVectorStalkEquivalence (reeMarkedGmBasePoint hn)
      (reeMarkedGmFiniteEtaleObject hn) (reeMarkedGmDeckAction hn) (D n)
      (reeMarkedDegreeDContinuousAction n ℓ) (reeMarkedGmFiberPoint hn)

/-- The action on the coefficient stalk is the original degree-D matrix
action under the constructed fiber. -/
theorem reeMarkedDegreeDLisseStalkEquivalence_nativeAction (hn : 1 ≤ n)
    (α : FiniteEtaleFundamentalGroup (reeMarkedGmBasePoint hn))
    (v : finiteEtaleCoefficientSheafGeometricStalk (reeMarkedGmBasePoint hn)
      (reeMarkedDegreeDLisseSheaf n ℓ hn)) :
    reeMarkedDegreeDLisseStalkEquivalence n ℓ hn
      (finiteEtaleCoefficientSheafGeometricStalkAction (reeMarkedGmBasePoint hn)
        (reeMarkedDegreeDLisseSheaf n ℓ hn) α v) =
      (reeMarkedDegreeDNativeRepresentation n ℓ hn α :
        Matrix (Fin (D n)) (Fin (D n)) (PadicComplex ℓ)).mulVec
          (reeMarkedDegreeDLisseStalkEquivalence n ℓ hn v) := by
  letI : IsIso (proetaleDeckMap
      (finiteEtaleAssociatedProetaleAction (reeMarkedGmFiniteEtaleObject hn)
        (reeMarkedGmDeckAction hn))) := by
    rw [reeMarkedGmFiniteEtaleProetaleAction]
    exact reeActualGmDeckMap_isIso hn
  have h := finiteEtaleAssociatedVectorStalkEquivalence_nativeAction
    (reeMarkedGmBasePoint hn) (reeMarkedGmFiniteEtaleObject hn)
    (reeMarkedGmDeckAction hn) (D n) (reeMarkedDegreeDContinuousAction n ℓ)
    (reeMarkedGmFiberPoint hn) (reeMarkedGmFiber_regular hn) α v
  change reeMarkedDegreeDLisseStalkEquivalence n ℓ hn
      (finiteEtaleCoefficientSheafGeometricStalkAction (reeMarkedGmBasePoint hn)
        (reeMarkedDegreeDLisseSheaf n ℓ hn) α v) =
    reeMarkedDegreeDContinuousAction n ℓ (reeMarkedGmMonodromy hn α)
      (reeMarkedDegreeDLisseStalkEquivalence n ℓ hn v) at h
  refine h.trans ?_
  change (reeMarkedDegreeDContinuousAction n ℓ (reeMarkedGmMonodromy hn α))
      (reeMarkedDegreeDLisseStalkEquivalence n ℓ hn v) =
    (matrixDegreeDRep (E := PadicComplex ℓ) n (reeMarkedGmMonodromy hn α) :
      Matrix (Fin (D n)) (Fin (D n)) (PadicComplex ℓ)).mulVec
      (reeMarkedDegreeDLisseStalkEquivalence n ℓ hn v)
  change (Matrix.GeneralLinearGroup.toLin
      (matrixDegreeDRep (E := PadicComplex ℓ) n (reeMarkedGmMonodromy hn α))).toLinearEquiv.toContinuousLinearEquiv
        (reeMarkedDegreeDLisseStalkEquivalence n ℓ hn v) = _
  simp only [
    LinearEquiv.coe_toContinuousLinearEquiv',
    LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
    Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply]

/-- The geometric stalk action has exactly the Ree matrix image; every
matrix action is realized by a produced fundamental-group element. -/
theorem reeMarkedDegreeDLisseStalkAction_image (hn : 1 ≤ n) :
    Set.range (fun α : FiniteEtaleFundamentalGroup (reeMarkedGmBasePoint hn) =>
      fun v : Fin (D n) → PadicComplex ℓ =>
        reeMarkedDegreeDLisseStalkEquivalence n ℓ hn
          (finiteEtaleCoefficientSheafGeometricStalkAction (reeMarkedGmBasePoint hn)
            (reeMarkedDegreeDLisseSheaf n ℓ hn) α
            ((reeMarkedDegreeDLisseStalkEquivalence n ℓ hn).symm v))) =
      Set.range (fun g : ReeMatrixGroup n => fun v : Fin (D n) → PadicComplex ℓ =>
        (matrixDegreeDRep (E := PadicComplex ℓ) n g :
          Matrix (Fin (D n)) (Fin (D n)) (PadicComplex ℓ)).mulVec v) := by
  ext f
  constructor
  · rintro ⟨α, rfl⟩
    refine ⟨reeMarkedGmMonodromy hn α, ?_⟩
    funext v
    have h := reeMarkedDegreeDLisseStalkEquivalence_nativeAction n ℓ hn α
      ((reeMarkedDegreeDLisseStalkEquivalence n ℓ hn).symm v)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  · rintro ⟨g, rfl⟩
    obtain ⟨α, hα⟩ := reeMarkedGmMonodromy_surjective hn g
    refine ⟨α, ?_⟩
    funext v
    dsimp only
    rw [reeMarkedDegreeDLisseStalkEquivalence_nativeAction, Equiv.apply_symm_apply]
    change (matrixDegreeDRep (E := PadicComplex ℓ) n (reeMarkedGmMonodromy hn α) :
      Matrix (Fin (D n)) (Fin (D n)) (PadicComplex ℓ)).mulVec v = _
    rw [hα]

/-- Irreducibility is now a statement about the coefficient stalk's
action, with its vector fiber identified. -/
theorem reeMarkedDegreeDLisseStalkAction_isIrreducible (hn : 1 ≤ n)
    (W : Submodule (PadicComplex ℓ) (Fin (D n) → PadicComplex ℓ))
    (hW : ∀ α : FiniteEtaleFundamentalGroup (reeMarkedGmBasePoint hn),
      ∀ v ∈ W, reeMarkedDegreeDLisseStalkEquivalence n ℓ hn
        (finiteEtaleCoefficientSheafGeometricStalkAction (reeMarkedGmBasePoint hn)
          (reeMarkedDegreeDLisseSheaf n ℓ hn) α
          ((reeMarkedDegreeDLisseStalkEquivalence n ℓ hn).symm v)) ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  apply reeMarkedDegreeDNativeRepresentation_isIrreducible n ℓ hn W
  intro α v hv
  have h := hW α v hv
  rw [reeMarkedDegreeDLisseStalkEquivalence_nativeAction, Equiv.apply_symm_apply] at h
  exact h

end Ree.RationalEquationField
