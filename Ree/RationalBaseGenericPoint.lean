/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalFunctionFieldMap
public import Ree.RationalCurveExtension
public import Ree.RationalConstantsScheme
public import Ladic.SchemeGenericAutomorphism

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace

def baseGenericIso (n : ℕ) :
    Spec (.of (Base n)) ≅ Spec (gluedBaseScheme n).functionField :=
  Scheme.Spec.mapIso (baseFunctionFieldEquiv n).toCommRingCatIso.op

def baseGenericPoint (n : ℕ) : Spec (.of (Base n)) ⟶ gluedBaseScheme n :=
  (baseGenericIso n).hom ≫ (gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n))

set_option backward.isDefEq.respectTransparency false in
private theorem affineChart_genericMap {R : CommRingCat} {K : Type}
    [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme} [IsIntegral X] (i : Spec R ⟶ X) [IsOpenImmersion i] :
    Spec.map (CommRingCat.ofHom
        (Ladic.functionFieldEquivOfAffineChart (K := K) i).toRingHom) ≫
      X.fromSpecStalk (genericPoint X) =
        Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ i := by
  let e := IsFractionRing.ringEquivOfRingEquiv
    (K := (Spec R).functionField) (L := K) (RingEquiv.refl R)
  have he : (CommRingCat.ofHom (algebraMap R (Spec R).functionField)) ≫
      CommRingCat.ofHom e.toRingHom = CommRingCat.ofHom (algebraMap R K) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (RingEquiv.refl R) r
  have hi := Ladic.functionFieldMap_fromSpecStalk i (genericPoint_eq_of_isOpenImmersion i)
  rw [Ladic.functionFieldMap_open] at hi
  calc
    _ = (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Ladic.functionFieldEquivOfOpenImmersion i).toRingHom)) ≫
        X.fromSpecStalk (genericPoint X) := by
      rw [← Spec.map_comp]
      rfl
    _ = Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        ((Spec R).fromSpecStalk (genericPoint (Spec R)) ≫ i) := by
      rw [Category.assoc, hi]
    _ = _ := by
      rw [Spec.fromSpecStalk_eq', ← Category.assoc, ← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom (algebraMap R (Spec R).functionField) ≫
        CommRingCat.ofHom e.toRingHom) ≫ i = _
      rw [he]

theorem baseGenericPoint_chart (n : ℕ) :
    baseGenericPoint n =
      Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))) ≫
        affineBaseToGlued n := by
  letI : IsOpenImmersion (X := Spec (.of (PolynomialBase n))) (affineBaseToGlued n) :=
    affineBaseToGlued_open n
  exact affineChart_genericMap (affineBaseToGlued n) (K := Base n)

set_option backward.isDefEq.respectTransparency false in
theorem baseGenericPoint_constants (n : ℕ) :
    baseGenericPoint n ≫ baseStructure n =
      Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (Base n))) := by
  rw [baseGenericPoint_chart, Category.assoc, affineBase_structure]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1

end Ree.RationalEquationField
