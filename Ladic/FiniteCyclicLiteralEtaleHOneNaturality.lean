/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.FiniteCyclicLiteralEtaleHOneEquiv
import Ladic.ConstantAbelianEtaleHOneCoefficientNaturality

/-! The affine native/etale H1 equivalence commutes with the original
finite cyclic coefficient map, including noninvertible reduction. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem finiteCyclicLiteralEtaleHOneAddEquiv_naturality
    (R : Type u) [CommRing R] (m n : ℕ)
    (f : AddCommGrpCat.of (ULift.{u+1} (ZMod m)) ⟶
      AddCommGrpCat.of (ULift.{u+1} (ZMod n)))
    (x : Sheaf.H.{u+1,u+1}
      ((constantSheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) 1) :
    finiteCyclicLiteralEtaleHOneAddEquiv R n
        (Sheaf.H.map ((constantSheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}).map f) 1 x) =
      Sheaf.H.map ((constantSheaf (smallEtaleTopology (Spec (.of R))) Ab.{u+1}).map f) 1
        (finiteCyclicLiteralEtaleHOneAddEquiv R m x) := by
  let A := AddCommGrpCat.of (ULift.{u+1} (ZMod m))
  let B := AddCommGrpCat.of (ULift.{u+1} (ZMod n))
  let P := constantSheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}
  let E := constantSheaf (smallEtaleTopology (Spec (.of R))) Ab.{u+1}
  let K := (etaleToProetale (Spec (.of R))).sheafPushforwardContinuous Ab.{u+1}
    (smallEtaleTopology _) (ProEt.topology _)
  let e := etaleAbelianRestrictionConstantIso R
  let y := constantAbelianEtaleHOneRestriction R
    (constantAbelianSheaf_underlying_isConstant (Spec (.of R)) A) x
  have hn := constantAbelianEtaleHOneRestriction_coefficient_naturality R
    (constantAbelianSheaf_underlying_isConstant (Spec (.of R)) A)
    (constantAbelianSheaf_underlying_isConstant (Spec (.of R)) B) (P.map f) x
  calc
    _ = Sheaf.H.map (e.hom.app B) 1
        (constantAbelianEtaleHOneRestriction R
          (constantAbelianSheaf_underlying_isConstant (Spec (.of R)) B)
          (Sheaf.H.map (P.map f) 1 x)) :=
      finiteCyclicLiteralEtaleHOneAddEquiv_apply R n _
    _ = Sheaf.H.map (e.hom.app B) 1 (Sheaf.H.map (K.map (P.map f)) 1 y) :=
      congrArg (Sheaf.H.map (e.hom.app B) 1) hn
    _ = Sheaf.H.map (K.map (P.map f) ≫ e.hom.app B) 1 y :=
      (Sheaf.H.map_comp_apply _ _ y).symm
    _ = Sheaf.H.map (e.hom.app A ≫ E.map f) 1 y :=
      congrArg (fun a => Sheaf.H.map a 1 y) (e.hom.naturality f)
    _ = Sheaf.H.map (E.map f) 1 (Sheaf.H.map (e.hom.app A) 1 y) :=
      Sheaf.H.map_comp_apply _ _ y
    _ = _ := congrArg (Sheaf.H.map (E.map f) 1)
      (finiteCyclicLiteralEtaleHOneAddEquiv_apply R m x).symm

end Ladic
