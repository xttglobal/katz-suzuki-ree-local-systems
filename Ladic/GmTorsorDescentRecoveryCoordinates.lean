/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorDescentRecoverySections
public import Ladic.AffineGmTorsorCechCocycle
public import Ladic.CechUnitInverse
public import Ladic.GmTorsorDescentRecoveryCoordinateTools
public import Ladic.ProetaleLargeStructureRing
public import Ladic.AbelianSheafTorsorTransport

/-! Affine coordinates of the associated line. Its frame transition is
proved to be exactly the inverse of the unit used in torsor cocycle
extraction, tying the two independent descent constructions together. -/

@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R]
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))))

/-- Coordinate transport takes the lifted-ring torsor difference to
exactly the affine unit already used in extracting the cocycle. -/
theorem affineAssociatedDifference_coordinate (A : IndEtaleAlgebra R)
    (p q : (affineGmTorsorSections R P).obj A) :
    Units.mapEquiv (affineLargeRingCoordinate (.of A.obj)).toMulEquiv
      (torsorUnitDifference (largeProetaleStructureRing (Spec (.of R)))
        (P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R)))) p q) =
      affineGmTorsorDifference R P A p q := by
  let U := (indEtaleAlgebraSpec R).rightOp.obj A
  let O := largeProetaleStructureRing (Spec (.of R))
  let Q := P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R)))
  let d : (O.obj.obj U)ˣ := torsorUnitDifference O Q p q
  have hd := restrictedUnitTorsor_difference O P
    (largeProetaleStructureUnitsIso (Spec (.of R))) p q
  change Units.mapEquiv (affineLargeRingCoordinate (.of A.obj)).toMulEquiv d =
    (affineGmCoordinate (.of A.obj) (P.difference p q)).toMul
  rw [hd]
  apply Units.ext
  rfl

/-- The associated-line function sheaf restricted to the affine site. -/
def affineAssociatedFunctions : IndEtaleAlgebra R ⥤ Type (u + 1) :=
  (indEtaleAlgebraSpec R).rightOp ⋙
    (torsorEquivariantFunctionSheaf.{u + 1, u} (largeProetaleStructureRing (Spec (.of R)))
      (P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R))))).obj

/-- In a chosen torsor frame, associated-line sections are precisely regular
affine scalars, using the ΓSpec isomorphism. -/
def affineAssociatedCoordinate (A : IndEtaleAlgebra R)
    (p : (affineGmTorsorSections R P).obj A) :
    (affineAssociatedFunctions R P).obj A ≃ A.obj :=
  (torsorEquivariantFunctionEvaluationEquiv.{u + 1, u}
    (largeProetaleStructureRing (Spec (.of R)))
    (P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R)))) p).trans
      (affineLargeRingCoordinate (.of A.obj)).toEquiv

/-- Restriction in a restricted frame is the ordinary affine ring map. -/
theorem affineAssociatedCoordinate_naturality {A B : IndEtaleAlgebra R}
    (f : A ⟶ B) (p : (affineGmTorsorSections R P).obj A)
    (x : (affineAssociatedFunctions R P).obj A) :
    affineAssociatedCoordinate R P B ((affineGmTorsorSections R P).map f p)
      ((affineAssociatedFunctions R P).map f x) =
    f.hom.hom (affineAssociatedCoordinate R P A p x) := by
  have h := associatedFunctionEvaluation_restrict.{u + 1, u}
    (largeProetaleStructureRing (Spec (.of R)))
    (P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R))))
    ((indEtaleAlgebraSpec R).map f.op) p x
  exact (congrArg (affineLargeRingCoordinate (.of B.obj)) h).trans
    (affineLargeRingCoordinate_naturality (CommRingCat.ofHom f.hom.hom.toRingHom) _)

/-- The scalar transition of the associated line is the inverse of the precise
forward cocycle unit, so effective descent has the correct sign. -/
theorem affineAssociatedCoordinate_transition (A : IndEtaleAlgebra R)
    (p q : (affineGmTorsorSections R P).obj A)
    (x : (affineAssociatedFunctions R P).obj A) :
    affineAssociatedCoordinate R P A q x =
      (↑((affineGmTorsorDifference R P A p q)⁻¹) : A.obj) *
        affineAssociatedCoordinate R P A p x := by
  let O := largeProetaleStructureRing (Spec (.of R))
  let Q := P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R)))
  let U := (indEtaleAlgebraSpec R).rightOp.obj A
  let d : (O.obj.obj U)ˣ := torsorUnitDifference O Q p q
  let e := affineLargeRingCoordinate (.of A.obj)
  have hd := affineAssociatedDifference_coordinate R P A p q
  have hi : e ((d⁻¹).val) = (↑((affineGmTorsorDifference R P A p q)⁻¹) : A.obj) :=
    congrArg (fun a : A.objˣ => a.val) (congrArg (fun a : A.objˣ => a⁻¹) hd)
  have h := congrArg e (associatedFunctionEvaluation_transition.{u + 1, u} O Q p q x)
  change e (torsorFunctionApply.{u + 1, u} O Q x.1 (𝟙 U.unop) q) =
    e ((d⁻¹).val * torsorFunctionApply.{u + 1, u} O Q x.1 (𝟙 U.unop) p) at h
  exact h.trans ((e.map_mul _ _).trans (congrArg
    (fun a : A.obj => a * e (torsorFunctionApply.{u + 1, u} O Q x.1 (𝟙 U.unop) p)) hi))

/-- On the double affine overlap, associated-line matching is exactly the
 equalizer equation for the inverse cocycle used in descent. -/
theorem affineAssociatedCech_matching_iff (S : Type u) [CommRing S] [Algebra R S]
    (hS : IsIndEtale R S)
    (p : (affineGmTorsorSections R P).obj (IndEtaleCech.single R S hS))
    (x : (affineAssociatedFunctions R P).obj (IndEtaleCech.single R S hS)) :
    (affineAssociatedFunctions R P).map (IndEtaleCech.left R S hS) x =
        (affineAssociatedFunctions R P).map (IndEtaleCech.right R S hS) x ↔
      ((show S from affineAssociatedCoordinate R P (IndEtaleCech.single R S hS) p x) ⊗ₜ[R] (1 : S)) *
        (((affineGmTorsorCechCocycle R S hS P p).inverse R S).unit : S ⊗[R] S) =
      (1 : S) ⊗ₜ[R] (show S from affineAssociatedCoordinate R P (IndEtaleCech.single R S hS) p x) := by
  let A := IndEtaleCech.single R S hS
  let B := IndEtaleCech.double R S hS
  let l := IndEtaleCech.left R S hS
  let r := IndEtaleCech.right R S hS
  let p₁ := (affineGmTorsorSections R P).map l p
  let p₂ := (affineGmTorsorSections R P).map r p
  let e := affineAssociatedCoordinate R P B p₂
  let a : S := affineAssociatedCoordinate R P A p x
  let d : (S ⊗[R] S)ˣ := affineGmTorsorDifference R P B p₁ p₂
  have hl : e ((affineAssociatedFunctions R P).map l x) =
      (↑(d⁻¹) : S ⊗[R] S) * (a ⊗ₜ[R] (1 : S)) :=
    (affineAssociatedCoordinate_transition R P B p₁ p₂
      ((affineAssociatedFunctions R P).map l x)).trans
      (congrArg (fun z : S ⊗[R] S => (↑(d⁻¹) : S ⊗[R] S) * z)
        (affineAssociatedCoordinate_naturality R P l p x))
  have hr : e ((affineAssociatedFunctions R P).map r x) = (1 : S) ⊗ₜ[R] a :=
    affineAssociatedCoordinate_naturality R P r p x
  change _ ↔ (a ⊗ₜ[R] (1 : S)) * (↑(d⁻¹) : S ⊗[R] S) = (1 : S) ⊗ₜ[R] a
  constructor
  · intro h
    exact (mul_comm (a ⊗ₜ[R] (1 : S)) (↑(d⁻¹) : S ⊗[R] S)).trans
      (hl.symm.trans ((congrArg e h).trans hr))
  · intro h
    apply e.injective
    exact hl.trans ((mul_comm (↑(d⁻¹) : S ⊗[R] S) (a ⊗ₜ[R] (1 : S))).trans
      (h.trans hr.symm))

end Ladic
