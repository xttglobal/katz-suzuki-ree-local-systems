/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianTorsorDifference
public import Ladic.IndEtaleAlgebraSpecBasic
public import Ladic.KummerSheafExact
public import Mathlib.Algebra.Group.Units.Equiv

/-! Affine transition units of a structural Gm torsor. The coordinate map is
the global-functions/Spec equivalence and respects restriction. -/

@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Structural Gm coordinates on an affine scheme, retaining their group law. -/
def affineGmCoordinate (A : CommRingCat.{u}) :
    ULift.{u + 1} (Additive Γ(Spec A, ⊤)ˣ) ≃+ Additive Aˣ :=
  AddEquiv.ulift.trans
    (Units.mapEquiv (ΓSpecIso A).commRingCatIsoToRingEquiv.toMulEquiv).toAdditive

/-- Restriction of regular units is the algebra homomorphism on units. -/
theorem affineGmCoordinate_naturality {A B : CommRingCat.{u}} (f : A ⟶ B)
    (a : ULift.{u + 1} (Additive Γ(Spec A, ⊤)ˣ)) :
    (affineGmCoordinate B
      (ULift.up (Additive.ofMul (Units.map (Spec.map f).appTop.hom.toMonoidHom
        a.down.toMul)))).toMul =
      Units.map f.hom.toMonoidHom ((affineGmCoordinate A a).toMul) := by
  apply Units.ext
  exact congrArg (fun k => k.hom a.down.toMul.val) (ΓSpecIso_naturality f)

variable (R : Type u) [CommRing R]
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))))

/-- The torsor carrier restricted to ind-etale affine schemes. -/
def affineGmTorsorSections : IndEtaleAlgebra R ⥤ Type (u + 1) :=
  (indEtaleAlgebraSpec R).rightOp ⋙ P.carrier.obj

/-- The affine unit carrying one local torsor section to another. -/
def affineGmTorsorDifference (A : IndEtaleAlgebra R)
    (p q : (affineGmTorsorSections R P).obj A) : A.objˣ :=
  (affineGmCoordinate (.of A.obj) (P.difference p q)).toMul

/-- The unit is oriented from p to q under the geometric action. -/
theorem affineGmTorsorDifference_act (A : IndEtaleAlgebra R)
    (p q : (affineGmTorsorSections R P).obj A) :
    P.act (U := (indEtaleAlgebraSpec R).rightOp.obj A)
      ((affineGmCoordinate (.of A.obj)).symm
      (Additive.ofMul (affineGmTorsorDifference R P A p q))) p = q := by
  change P.act (U := (indEtaleAlgebraSpec R).rightOp.obj A)
      ((affineGmCoordinate (.of A.obj)).symm
    (affineGmCoordinate (.of A.obj) (P.difference p q))) p = q
  rw [AddEquiv.symm_apply_apply]
  exact P.difference_act p q

@[simp] theorem affineGmTorsorDifference_self (A : IndEtaleAlgebra R)
    (p : (affineGmTorsorSections R P).obj A) : affineGmTorsorDifference R P A p p = 1 := by
  change (affineGmCoordinate (.of A.obj) (P.difference p p)).toMul = 1
  rw [P.difference_self, map_zero]
  rfl

/-- Three local sections give the ordinary multiplicative transition equation. -/
theorem affineGmTorsorDifference_trans (A : IndEtaleAlgebra R)
    (p q r : (affineGmTorsorSections R P).obj A) :
    affineGmTorsorDifference R P A p r =
      affineGmTorsorDifference R P A p q * affineGmTorsorDifference R P A q r := by
  change (affineGmCoordinate (.of A.obj) (P.difference p r)).toMul = _
  rw [P.difference_trans, map_add]
  rfl

/-- These transition units pull back by the algebra maps. -/
theorem affineGmTorsorDifference_naturality {A B : IndEtaleAlgebra R} (f : A ⟶ B)
    (p q : (affineGmTorsorSections R P).obj A) :
    Units.map f.hom.hom.toRingHom.toMonoidHom (affineGmTorsorDifference R P A p q) =
      affineGmTorsorDifference R P B ((affineGmTorsorSections R P).map f p)
        ((affineGmTorsorSections R P).map f q) := by
  have h := P.difference_naturality ((indEtaleAlgebraSpec R).map f.op).op p q
  calc
    _ = (affineGmCoordinate (.of B.obj)
        ((largeProetaleMultiplicativeGroup (Spec (.of R))).obj.map
          ((indEtaleAlgebraSpec R).map f.op).op (P.difference p q))).toMul :=
      (affineGmCoordinate_naturality (CommRingCat.ofHom f.hom.hom.toRingHom)
        (P.difference p q)).symm
    _ = _ := congrArg (fun a => (affineGmCoordinate (.of B.obj) a).toMul) h

end Ladic
