/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.StructuralAdditiveSheaf
public import Ladic.SheafCohomologyCoefficientModule

/-! Multiplication by global functions on the structural additive sheaf.
These endomorphisms give its cohomology its coefficient scalar
structure, independently of any Čech presentation. -/

@[expose] public noncomputable section
universe u t
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u}) {R : Type t} [CommRing R] (k : R →+* Γ(X, ⊤))

def structuralConstantSection (U : X.Opens) : R →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp k

theorem structuralConstantSection_res {U V : X.Opens} (i : U ⟶ V) (a : R) :
    X.presheaf.map i.op (structuralConstantSection X k V a) =
      structuralConstantSection X k U a := by
  change X.presheaf.map i.op (X.presheaf.map (homOfLE le_top).op (k a)) = _
  rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]
  rfl

def structuralAdditiveScalarMap (a : R) :
    structuralAdditiveSheaf X ⟶ structuralAdditiveSheaf X :=
  ⟨{ app U := AddCommGrpCat.ofHom (show Γ(X, U.unop) →+ Γ(X, U.unop) from
       { toFun x := structuralConstantSection X k U.unop a * x
         map_zero' := mul_zero _
         map_add' x y := mul_add _ x y })
     naturality := by
       intro U V i
       ext x
       change Γ(X, U.unop) at x
       change structuralConstantSection X k V.unop a * (X.presheaf.map i x) =
         X.presheaf.map i (structuralConstantSection X k U.unop a * x)
       rw [map_mul]
       exact congrArg (fun z => z * X.presheaf.map i x)
         (structuralConstantSection_res X k i.unop a).symm }⟩

def structuralAdditiveScalarAction : R →+* End (structuralAdditiveSheaf X) where
  toFun := structuralAdditiveScalarMap X k
  map_one' := by
    change structuralAdditiveScalarMap X k 1 = 𝟙 _
    ext U x
    change Γ(X, U.unop) at x
    change structuralConstantSection X k U.unop 1 * x = x
    rw [map_one, one_mul]
  map_mul' a b := by
    change structuralAdditiveScalarMap X k (a * b) =
      structuralAdditiveScalarMap X k b ≫ structuralAdditiveScalarMap X k a
    ext U x
    change Γ(X, U.unop) at x
    change structuralConstantSection X k U.unop (a * b) * x =
      structuralConstantSection X k U.unop a * (structuralConstantSection X k U.unop b * x)
    rw [map_mul, mul_assoc]
  map_zero' := by
    change structuralAdditiveScalarMap X k 0 = 0
    ext U x
    change Γ(X, U.unop) at x
    change structuralConstantSection X k U.unop 0 * x = 0
    rw [map_zero, zero_mul]
  map_add' a b := by
    change structuralAdditiveScalarMap X k (a + b) =
      structuralAdditiveScalarMap X k a + structuralAdditiveScalarMap X k b
    ext U x
    change Γ(X, U.unop) at x
    change structuralConstantSection X k U.unop (a + b) * x =
      structuralConstantSection X k U.unop a * x + structuralConstantSection X k U.unop b * x
    rw [map_add, add_mul]

theorem structuralAdditiveScalarAction_apply (a : R) (U : X.Opens) (x : Γ(X, U)) :
    (structuralAdditiveScalarAction X k a).hom.app (op U) x =
      structuralConstantSection X k U a * x := rfl

end Ladic
