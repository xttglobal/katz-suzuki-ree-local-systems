/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalEquationQFrobeniusInvariantAction
import Ree.RationalReeCurveAction
import Ree.GrossBorelFixedLocus
import Ree.GrossMarkedOrbitFixedLocus
import Ladic.SchemeSemilinearGenericAutomorphism

/-! Canonical coefficient semilinearity realized on the same proper equation
curve. Its q-Frobenius commutes with every Ree curve automorphism and fixes
the original marked point, proved using a geometric fixed-locus
factorization. Topological fixedness at the generic point is not used. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option autoImplicit false

theorem originalEquationSemilinearCurve_exists (n : ℕ)
    (a : LaurentTower.Constants n ≃+* LaurentTower.Constants n) :
    ∃ E : gluedScheme n ≅ gluedScheme n,
      equationGenericPoint n ≫ E.hom =
        Spec.map (CommRingCat.ofHom (originalEquationConstantSemilinear n a).toRingHom) ≫
          equationGenericPoint n ∧
      E.hom ≫ equationStructure n = equationStructure n ≫
        Spec.map (CommRingCat.ofHom a.toRingHom) := by
  apply Ladic.proper_identifiedGenericIso_semilinear_extends (equationStructure n)
    (gluedScheme_stalk_valuationRing n) (equationGenericIso n)
    (Scheme.Spec.mapIso (originalEquationConstantSemilinear n a).toCommRingCatIso.op)
    (Scheme.Spec.mapIso a.toCommRingCatIso.op)
  change Spec.map (CommRingCat.ofHom (originalEquationConstantSemilinear n a).toRingHom) ≫
      (equationGenericPoint n ≫ equationStructure n) =
    (equationGenericPoint n ≫ equationStructure n) ≫ Spec.map (CommRingCat.ofHom a.toRingHom)
  rw [equationGenericPoint_constants]
  change (Spec.map (CommRingCat.ofHom (originalEquationConstantSemilinear n a).toRingHom) :
      Spec (.of (embeddedField n)) ⟶ Spec (.of (embeddedField n))) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (embeddedField n))) :
          Spec (.of (embeddedField n)) ⟶ Spec (.of (LaurentTower.Constants n))) =
    (Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (embeddedField n))) :
      Spec (.of (embeddedField n)) ⟶ Spec (.of (LaurentTower.Constants n))) ≫
        (Spec.map (CommRingCat.ofHom a.toRingHom) : Spec (.of (LaurentTower.Constants n)) ⟶
          Spec (.of (LaurentTower.Constants n)))
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact originalEquationConstantSemilinear_constant n a

def originalEquationSemilinearCurve (n : ℕ)
    (a : LaurentTower.Constants n ≃+* LaurentTower.Constants n) :
    gluedScheme n ≅ gluedScheme n :=
  (originalEquationSemilinearCurve_exists n a).choose

theorem originalEquationSemilinearCurve_generic (n : ℕ)
    (a : LaurentTower.Constants n ≃+* LaurentTower.Constants n) :
    equationGenericPoint n ≫ (originalEquationSemilinearCurve n a).hom =
      Spec.map (CommRingCat.ofHom (originalEquationConstantSemilinear n a).toRingHom) ≫
        equationGenericPoint n :=
  (originalEquationSemilinearCurve_exists n a).choose_spec.1

theorem originalEquationSemilinearCurve_base (n : ℕ)
    (a : LaurentTower.Constants n ≃+* LaurentTower.Constants n) :
    (originalEquationSemilinearCurve n a).hom ≫ equationStructure n =
      equationStructure n ≫ Spec.map (CommRingCat.ofHom a.toRingHom) :=
  (originalEquationSemilinearCurve_exists n a).choose_spec.2

def originalEquationQFrobeniusCurve (n : ℕ) : gluedScheme n ≅ gluedScheme n :=
  originalEquationSemilinearCurve n (originalEquationQFrobeniusConstants n)

theorem originalEquationQFrobeniusCurve_commutes (n : ℕ) (g : ReeMatrixGroup n) :
    (originalEquationQFrobeniusCurve n).hom ≫ (matrixCurveAction n g).hom =
      (matrixCurveAction n g).hom ≫ (originalEquationQFrobeniusCurve n).hom := by
  apply Ladic.hom_eq_of_iso_generic_eq (equationGenericIso n)
  let f := Spec.map (CommRingCat.ofHom (originalEquationQFrobenius n).toRingHom)
  let t := Spec.map (CommRingCat.ofHom (matrixFieldAction n g)⁻¹.toRingEquiv.toRingHom)
  have hf : equationGenericPoint n ≫ (originalEquationQFrobeniusCurve n).hom =
      f ≫ equationGenericPoint n :=
    originalEquationSemilinearCurve_generic n (originalEquationQFrobeniusConstants n)
  have ht : equationGenericPoint n ≫ (matrixCurveAction n g).hom =
      t ≫ equationGenericPoint n := matrixCurveAction_generic n g
  have hft : f ≫ t = t ≫ f := by
    dsimp only [f, t]
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    have he := originalEquationQFrobenius_commutes n g⁻¹ x
    rw [map_inv] at he
    exact he
  change equationGenericPoint n ≫
    ((originalEquationQFrobeniusCurve n).hom ≫ (matrixCurveAction n g).hom) =
      equationGenericPoint n ≫
        ((matrixCurveAction n g).hom ≫ (originalEquationQFrobeniusCurve n).hom)
  calc
    _ = (equationGenericPoint n ≫ (originalEquationQFrobeniusCurve n).hom) ≫
      (matrixCurveAction n g).hom := (Category.assoc _ _ _).symm
    _ = (f ≫ equationGenericPoint n) ≫ (matrixCurveAction n g).hom :=
      congrArg (fun k => k ≫ (matrixCurveAction n g).hom) hf
    _ = f ≫ (t ≫ equationGenericPoint n) := by rw [Category.assoc, ht]
    _ = t ≫ (f ≫ equationGenericPoint n) := by rw [← Category.assoc, hft, Category.assoc]
    _ = t ≫ (equationGenericPoint n ≫ (originalEquationQFrobeniusCurve n).hom) :=
      congrArg (fun k => t ≫ k) hf.symm
    _ = (equationGenericPoint n ≫ (matrixCurveAction n g).hom) ≫
      (originalEquationQFrobeniusCurve n).hom := by rw [← Category.assoc, ← ht]
    _ = _ := Category.assoc _ _ _

theorem originalEquationQFrobeniusCurve_markedPoint (n : ℕ) :
    (originalEquationQFrobeniusCurve n).hom (markedPoint n) = markedPoint n := by
  let u : ThreeGroup n (ReeField n) := ThreeGroup.central 1
  have hu : u ≠ 1 := by
    intro he
    exact one_ne_zero (show (1 : ReeField n) = 0 from congrArg ThreeGroup.C he)
  have hb : borelWild n u ≠ 1 := by
    intro he
    have hc := congrArg SemidirectProduct.left he
    exact hu hc
  let p := markedGeometricPoint n ≫ (originalEquationQFrobeniusCurve n).hom
  have hp : p ≫ (matrixCurveAction n (matrixGroupBorel n (borelWild n u))).hom =
      p ≫ 𝟙 (gluedScheme n) := by
    change (markedGeometricPoint n ≫ (originalEquationQFrobeniusCurve n).hom) ≫ _ = _
    rw [Category.assoc, originalEquationQFrobeniusCurve_commutes, ← Category.assoc,
      matrixCurveAction_borel_fixes_markedGeometricPoint, Category.comp_id]
  let z : constantsScheme n := IsLocalRing.closedPoint (LaurentTower.Constants n)
  have hfixed : (originalEquationQFrobeniusCurve n).hom (markedPoint n) ∈
      reeFixedLocus n (matrixGroupBorel n (borelWild n u)) := by
    refine ⟨(equalizer.lift p hp) z, ?_⟩
    have h := congrArg (fun k : constantsScheme n ⟶ gluedScheme n => k z)
      (equalizer.lift_ι p hp)
    exact h.trans (congrArg (originalEquationQFrobeniusCurve n).hom
      (markedGeometricPoint_value n z))
  have horbit := reeBorel_fixedLocus_subset_markedOrbit n (borelWild n u) hb hfixed
  apply (reeWildMatrix_fixed_on_markedOrbit_iff n u hu _ horbit).mp
  exact reeFixedLocus_fixed n _ _ hfixed

end Ree.RationalEquationField
