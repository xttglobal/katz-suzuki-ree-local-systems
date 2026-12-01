/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualFreeTorsorFieldPoint
public import Ree.RationalEquationGalois

/-! The Laurent algebraic closure, its absolute Galois quotient to the
completed Borel cover, and the induced free geometric point. Identifying
this absolute Galois group with topological local inertia and comparing
geometric basepoints are separate statements. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic

abbrev reeLaurentClosure (n : ℕ) := AlgebraicClosure (LaurentTower.Extension n)

instance reeLaurentClosureExtensionAlgebra (n : ℕ) :
    Algebra (LaurentTower.Extension n) (reeLaurentClosure n) :=
  AlgebraicClosure.instAlgebra (LaurentTower.Extension n)

instance reeLaurentClosureBaseAlgebra (n : ℕ) :
    Algebra (LaurentTower.Base n) (reeLaurentClosure n) :=
  AlgebraicClosure.instAlgebra (LaurentTower.Extension n)

instance reeLaurentClosureExtensionSMul (n : ℕ) :
    SMul (LaurentTower.Extension n) (reeLaurentClosure n) :=
  (reeLaurentClosureExtensionAlgebra n).toSMul

instance reeLaurentClosureBaseSMul (n : ℕ) :
    SMul (LaurentTower.Base n) (reeLaurentClosure n) :=
  (reeLaurentClosureBaseAlgebra n).toSMul

instance reeLaurentClosureTower (n : ℕ) :
    IsScalarTower (LaurentTower.Base n) (LaurentTower.Extension n) (reeLaurentClosure n) :=
  inferInstanceAs (IsScalarTower (LaurentTower.Base n) (LaurentTower.Extension n)
    (AlgebraicClosure (LaurentTower.Extension n)))

instance reeLaurentClosureNormal (n : ℕ) : Normal (LaurentTower.Base n) (reeLaurentClosure n) where
  toIsAlgebraic := by
    letI : Algebra.IsAlgebraic (LaurentTower.Extension n) (reeLaurentClosure n) :=
      AlgebraicClosure.isAlgebraic (LaurentTower.Extension n)
    exact Algebra.IsAlgebraic.trans (LaurentTower.Base n) (LaurentTower.Extension n)
      (reeLaurentClosure n)
  splits' _ := (AlgebraicClosure.isAlgClosed (LaurentTower.Extension n)).splits _

abbrev ReeLaurentAbsoluteGaloisGroup (n : ℕ) :=
  reeLaurentClosure n ≃ₐ[LaurentTower.Base n] reeLaurentClosure n

def reeLaurentInertiaQuotient (n : ℕ) : ReeLaurentAbsoluteGaloisGroup n →* BorelGroup n :=
  (LaurentTower.borelGaloisEquiv n).symm.toMonoidHom.comp
    (AlgEquiv.restrictNormalHom (LaurentTower.Extension n))

theorem reeLaurentInertiaQuotient_surjective (n : ℕ) :
    Function.Surjective (reeLaurentInertiaQuotient n) :=
  (LaurentTower.borelGaloisEquiv n).symm.surjective.comp
    (AlgEquiv.restrictNormalHom_surjective (reeLaurentClosure n))

def reeEquationToLaurentClosure (n : ℕ) : embeddedField n →+* reeLaurentClosure n :=
  (algebraMap (LaurentTower.Extension n) (reeLaurentClosure n)).comp
    (embeddedField n).val.toRingHom

def reeLaurentFreePoint (n : ℕ) :
    Spec (.of (reeLaurentClosure n)) ⟶ (reeFreeSourceOpen n).toScheme :=
  reeFreeFieldPoint n (reeEquationToLaurentClosure n)

def reeLaurentFreeFundamentalGroup (n : ℕ) :=
  FiniteEtaleFundamentalGroup (reeFreeFiberBasePoint n (reeLaurentFreePoint n))

instance reeLaurentFreeFundamentalGroup_group (n : ℕ) :
    Group (reeLaurentFreeFundamentalGroup n) := inferInstanceAs
      (Group (FiniteEtaleFundamentalGroup (reeFreeFiberBasePoint n (reeLaurentFreePoint n))))

def reeLaurentFreeMonodromy (n : ℕ) :
    reeLaurentFreeFundamentalGroup n →* ReeMatrixGroup n :=
  reeFreeTorsorMonodromy n (reeLaurentFreePoint n)

theorem reeLaurentInertiaQuotient_action (n : ℕ) (σ : ReeLaurentAbsoluteGaloisGroup n)
    (x : embeddedField n) :
    reeEquationToLaurentClosure n
        (matrixFieldAction n (matrixGroupBorel n (reeLaurentInertiaQuotient n σ)) x) =
      σ (reeEquationToLaurentClosure n x) := by
  have hq : LaurentTower.borelGaloisEquiv n (reeLaurentInertiaQuotient n σ) =
      AlgEquiv.restrictNormalHom (LaurentTower.Extension n) σ :=
    (LaurentTower.borelGaloisEquiv n).apply_symm_apply _
  change algebraMap (LaurentTower.Extension n) (reeLaurentClosure n)
      (matrixFieldAction n (matrixGroupBorel n (reeLaurentInertiaQuotient n σ)) x :
        LaurentTower.Extension n) =
    σ (algebraMap (LaurentTower.Extension n) (reeLaurentClosure n) (x : LaurentTower.Extension n))
  rw [matrixFieldAction_borel]
  change algebraMap (LaurentTower.Extension n) (reeLaurentClosure n)
      (restriction n (LaurentTower.borelGaloisEquiv n (reeLaurentInertiaQuotient n σ)) x :
        LaurentTower.Extension n) = _
  rw [restriction_commutes, hq]
  exact AlgEquiv.restrictNormal_commutes σ (LaurentTower.Extension n) (x : LaurentTower.Extension n)

end Ree.RationalEquationField
