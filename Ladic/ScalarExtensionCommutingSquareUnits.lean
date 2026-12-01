/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Ladic.LaurentCoefficientMapNaturality

/-! The scalar-extension comparison for a commuting coefficient square
preserves the original adjunction-unit sections. Both polynomial charts,
including the reciprocal infinity chart, satisfy the square under every
coefficient homomorphism. -/
noncomputable section
namespace Ladic
open CategoryTheory
open scoped ChangeOfRings
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

private def scalarExtensionCongrObjectIso (f g : R →+* U) (h : f = g)
    (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars f).obj M ≅ (ModuleCat.extendScalars g).obj M :=
  eqToIso (congrArg (fun z => (ModuleCat.extendScalars z).obj M) h)

private theorem scalarExtensionCongrObjectIso_unit (f g : R →+* U) (h : f = g)
    (M : ModuleCat.{u} R) (x : M) :
    (scalarExtensionCongrObjectIso f g h M).hom
      ((ModuleCat.extendRestrictScalarsAdj f).unit.app M x) =
        (ModuleCat.extendRestrictScalarsAdj g).unit.app M x := by
  subst g
  rfl

def scalarExtensionCommutingSquareIso
    (f : R →+* S) (g : R →+* T) (s : S →+* U) (t : T →+* U)
    (h : s.comp f = t.comp g) (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars s).obj ((ModuleCat.extendScalars f).obj M) ≅
      (ModuleCat.extendScalars t).obj ((ModuleCat.extendScalars g).obj M) :=
  (ModuleCat.extendScalarsComp f s).symm.app M ≪≫
    scalarExtensionCongrObjectIso (s.comp f) (t.comp g) h M ≪≫
      (ModuleCat.extendScalarsComp g t).app M

theorem scalarExtensionCommutingSquareIso_unit
    (f : R →+* S) (g : R →+* T) (s : S →+* U) (t : T →+* U)
    (h : s.comp f = t.comp g) (M : ModuleCat.{u} R) (x : M) :
    (scalarExtensionCommutingSquareIso f g s t h M).hom
      ((ModuleCat.extendRestrictScalarsAdj s).unit.app ((ModuleCat.extendScalars f).obj M)
        ((ModuleCat.extendRestrictScalarsAdj f).unit.app M x)) =
    (ModuleCat.extendRestrictScalarsAdj t).unit.app ((ModuleCat.extendScalars g).obj M)
      ((ModuleCat.extendRestrictScalarsAdj g).unit.app M x) := by
  have hf := ModuleCat.extendScalarsComp_hom_app_one_tmul f s M x
  have hg := ModuleCat.extendScalarsComp_hom_app_one_tmul g t M x
  change (ModuleCat.extendScalarsComp f s).hom.app M
      ((ModuleCat.extendRestrictScalarsAdj (s.comp f)).unit.app M x) =
    (ModuleCat.extendRestrictScalarsAdj s).unit.app ((ModuleCat.extendScalars f).obj M)
      ((ModuleCat.extendRestrictScalarsAdj f).unit.app M x) at hf
  change (ModuleCat.extendScalarsComp g t).hom.app M
      ((ModuleCat.extendRestrictScalarsAdj (t.comp g)).unit.app M x) =
    (ModuleCat.extendRestrictScalarsAdj t).unit.app ((ModuleCat.extendScalars g).obj M)
      ((ModuleCat.extendRestrictScalarsAdj g).unit.app M x) at hg
  let F := (ModuleCat.extendScalarsComp f s).app M
  let G := (ModuleCat.extendScalarsComp g t).app M
  let E := scalarExtensionCongrObjectIso (s.comp f) (t.comp g) h M
  have hF : F.inv
      ((ModuleCat.extendRestrictScalarsAdj s).unit.app ((ModuleCat.extendScalars f).obj M)
        ((ModuleCat.extendRestrictScalarsAdj f).unit.app M x)) =
      (ModuleCat.extendRestrictScalarsAdj (s.comp f)).unit.app M x :=
    (congrArg F.inv hf.symm).trans (Iso.hom_inv_id_apply F _)
  change G.hom (E.hom (F.inv
    ((ModuleCat.extendRestrictScalarsAdj s).unit.app ((ModuleCat.extendScalars f).obj M)
      ((ModuleCat.extendRestrictScalarsAdj f).unit.app M x)))) = _
  exact (congrArg (fun z => G.hom (E.hom z)) hF).trans
    ((congrArg G.hom (scalarExtensionCongrObjectIso_unit
      (s.comp f) (t.comp g) h M x)).trans hg)

theorem laurentPositiveCoefficientSquare (φ : R →+* S) :
    (laurentCoefficientMap φ).comp (Polynomial.toLaurent : Polynomial R →+* LaurentPolynomial R) =
    (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S).comp
      (Polynomial.mapRingHom φ) := by
  apply RingHom.ext
  intro p
  exact laurentCoefficientMap_toLaurent φ p

theorem laurentCoefficientMap_invert (φ : R →+* S) (p : LaurentPolynomial R) :
    laurentCoefficientMap φ (LaurentPolynomial.invert p) =
      LaurentPolynomial.invert (laurentCoefficientMap φ p) := by
  apply LaurentPolynomial.ext
  intro i
  simp only [laurentCoefficientMap, AddMonoidAlgebra.coeff_mapRingHom,
    LaurentPolynomial.invert_apply]

theorem laurentNegativeCoefficientSquare (φ : R →+* S) :
    (laurentCoefficientMap φ).comp
      (LaurentPolynomial.invert.toRingHom.comp
        (Polynomial.toLaurent : Polynomial R →+* LaurentPolynomial R)) =
    (LaurentPolynomial.invert.toRingHom.comp
      (Polynomial.toLaurent : Polynomial S →+* LaurentPolynomial S)).comp
        (Polynomial.mapRingHom φ) := by
  apply RingHom.ext
  intro p
  exact (laurentCoefficientMap_invert φ p.toLaurent).trans
    (congrArg LaurentPolynomial.invert (laurentCoefficientMap_toLaurent φ p))

end Ladic
