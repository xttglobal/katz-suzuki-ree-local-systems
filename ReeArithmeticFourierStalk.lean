/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeKatzArithmeticApplication
import PointedLissePullback

/-! The defining-field Fourier action is realized at the same geometric
point as the affine comparison. A constant normalization is geometrically
trivial. The geometric comparison is an intertwiner in independent bases. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial
open Suzuki.GrossMonodromy Ree.DefiningField
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def twistByCharacter {E Γ V : Type*} [Field E] [Group Γ] [AddCommGroup V] [Module E V]
    (A : Representation E Γ V) (c : Γ →* Eˣ) : Representation E Γ V where
  toFun g := (c g : E) • A g
  map_one' := by simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply, End.mul_apply, map_smul,
      smul_smul, mul_comm (c h : E) (c g : E)]

variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : LaurentTower.Constants n)]
local notation "T" => primeCoefficientField 3 ℓ
local notation "Ebar" => AlgebraicClosure T
local notation "Fq" => FieldOf n
local notation "x₀" => reeOriginalKummerPoint hn
local notation "xA" => reeOriginalFourierPoint x₀
local notation "j" => reeAffineDefiningFieldProjection n
local notation "ιG" => finiteEtaleBaseChangeFundamentalGroupMap j xA
local notation "Γq" => FiniteEtaleFundamentalGroup (xA ≫ j)

variable (lisse : IsLisseOfRank (reeKatzAffineSheaf (n := n) ℓ) (D n))

abbrev reeDefiningFieldFourierSheaf := fourierCoefficientCohomologySheaf (K := Fq) ℓ n 1

def definingFieldRealizedPointed (std : PointedLisseFunctoriality ℓ (primeCoefficientField 3 ℓ))
    (ell : IsUnit (ℓ : Polynomial (FieldOf n)))
    (lisseQ : IsLisseOfRank (reeDefiningFieldFourierSheaf (n := n) ℓ) (D n)) :
    ContinuousPointedLisseAction (primeCoefficientField 3 ℓ) (xA ≫ j) (reeDefiningFieldFourierSheaf ℓ) (D n) :=
  PointedLisseFunctoriality.realization std (xA ≫ j) (reeDefiningFieldFourierSheaf ℓ) (D n) ell lisseQ

def definingFieldFourierAction (std : PointedLisseFunctoriality ℓ (primeCoefficientField 3 ℓ))
    (ell : IsUnit (ℓ : Polynomial (FieldOf n)))
    (lisseQ : IsLisseOfRank (reeDefiningFieldFourierSheaf (n := n) ℓ) (D n)) :
    Representation Ebar Γq (Fin (D n) → Ebar) :=
  scalarExtension Ebar (definingFieldRealizedPointed hn ℓ std ell lisseQ).basis
    (definingFieldRealizedPointed hn ℓ std ell lisseQ).action

/-- Applied to the Fourier sheaf over the defining field itself. The only
sheaf comparison here is ordinary geometric base change for this Fourier
family. The normalization character is trivial on the geometric group. -/
theorem definingFieldFourier_geometricPullback (std : PointedLisseFunctoriality ℓ (primeCoefficientField 3 ℓ)) (ell : IsUnit (ℓ : Polynomial (FieldOf n)))
    (lisseQ : IsLisseOfRank (reeDefiningFieldFourierSheaf (n := n) ℓ) (D n))
    (base : (largeCoefficientPullback T j).obj (reeDefiningFieldFourierSheaf ℓ) ≅ reeKatzAffineSheaf ℓ)
    (c : Γq →* Ebarˣ) (constant : ∀ g, c (ιG g) = 1) :
    let a := realizedOriginalAffine ℓ std lisse x₀
    Nonempty (Representation.Equiv
      ((twistByCharacter (definingFieldFourierAction hn ℓ std ell lisseQ) c).comp ιG)
      (scalarExtension Ebar a.basis a.action)) := by
  let u := definingFieldRealizedPointed hn ℓ std ell lisseQ
  let a := realizedOriginalAffine ℓ std lisse x₀
  have ellK : IsUnit (ℓ : Polynomial (LaurentTower.Constants n)) := by
    rw [← map_natCast (Polynomial.C : LaurentTower.Constants n →+* Polynomial (LaurentTower.Constants n))]
    exact ((isUnit_iff_ne_zero).mpr (NeZero.ne (ℓ : LaurentTower.Constants n))).map Polynomial.C
  obtain ⟨e⟩ := std.onePullback j xA _ _ (D n) ell ellK lisseQ lisse base
  let geom := reeScalarExtensionEquiv (F := Ebar) (u.action.comp ιG) a.action u.basis a.basis e
  have h : (twistByCharacter (definingFieldFourierAction hn ℓ std ell lisseQ) c).comp ιG =
      scalarExtension Ebar u.basis (u.action.comp ιG) := by
    apply MonoidHom.ext
    intro g
    change (c (ιG g) : Ebar) • (definingFieldFourierAction hn ℓ std ell lisseQ (ιG g)) = _
    rw [constant, Units.val_one, one_smul]
    rfl
  rw [h]
  exact ⟨geom⟩

end Ree.RationalEquationField
