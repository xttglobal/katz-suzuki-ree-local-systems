/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeArithmeticFourierStalk
import ReeArithmeticCoefficientTopology

/-! Entrywise continuity of the normalized defining-field action, in the
same coordinates used for the representation equivalence. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial
open Suzuki.GrossMonodromy Ree.DefiningField
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000

variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ
local notation "Ebar" => AlgebraicClosure T
local notation "xA" => reeOriginalFourierPoint (reeOriginalKummerPoint hn)
local notation "Γq" => FiniteEtaleFundamentalGroup (xA ≫ reeAffineDefiningFieldProjection n)
local instance : TopologicalSpace Γq :=
  fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber (xA ≫ reeAffineDefiningFieldProjection n))

def extendedWeilCharacter (χ : Γq →* Tˣ) : Γq →* Ebarˣ :=
  (Units.map (algebraMap T Ebar).toMonoidHom).comp χ

def normalizedDefiningFieldAction (std : PointedLisseFunctoriality ℓ T)
    (ell : IsUnit (ℓ : Polynomial (FieldOf n)))
    (lisseQ : IsLisseOfRank (reeDefiningFieldFourierSheaf (n := n) ℓ) (D n))
    (χ : Γq →* Tˣ) : Representation Ebar Γq (Fin (D n) → Ebar) :=
  twistByCharacter (definingFieldFourierAction hn ℓ std ell lisseQ) (extendedWeilCharacter hn ℓ χ)

theorem normalizedDefiningField_entries (std : PointedLisseFunctoriality ℓ T)
    (ell : IsUnit (ℓ : Polynomial (FieldOf n)))
    (lisseQ : IsLisseOfRank (reeDefiningFieldFourierSheaf (n := n) ℓ) (D n))
    (χ : Γq →* Tˣ) (χcont : Continuous fun g => (χ g : T))
    [TopologicalSpace Ebar] (embed : Continuous (algebraMap T Ebar)) :
    ∀ i c, Continuous (fun g => (LinearMap.toMatrixAlgEquiv'
      (normalizedDefiningFieldAction hn ℓ std ell lisseQ χ g)) i c) := by
  intro i c
  let a := definingFieldRealizedPointed hn ℓ std ell lisseQ
  have entry (g : Γq) : (LinearMap.toMatrixAlgEquiv' (normalizedDefiningFieldAction hn ℓ std ell lisseQ χ g)) i c =
      algebraMap T Ebar ((χ g : T) * a.basis.repr (a.action g (a.basis c)) i) := by
    rw [LinearMap.toMatrixAlgEquiv'_apply, ← Pi.basisFun_apply Ebar (Fin (D n)) c]
    change ((extendedWeilCharacter hn ℓ χ g : Ebar) •
      (scalarExtension Ebar a.basis a.action g (Pi.basisFun Ebar (Fin (D n)) c))) i = _
    rw [Pi.smul_apply, smul_eq_mul, scalarExtension_entry, map_mul]
    rfl
  exact (embed.comp (χcont.mul (a.continuousEntries i c))).congr fun g => (entry g).symm

end Ree.RationalEquationField
