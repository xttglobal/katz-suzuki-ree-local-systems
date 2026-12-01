/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalValuativeCharts
public import Ladic.SchemeValuativeCharts

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem baseStructure_valuative_existence (n : ℕ) :
    ValuativeCriterion.Existence (baseStructure n) := by
  intro S
  obtain ⟨β, hβ⟩ := Spec.map_surjective S.i₂
  rcases Ladic.fieldPoint_factors_binary (affineBaseToGlued n) (infinityBaseToGlued n)
      (gluedBaseScheme_covered n) S.i₁ with ⟨a, ha⟩ | ⟨b, hb⟩
  · obtain ⟨α, rfl⟩ := Spec.map_surjective a
    let a' : Spec (.of S.K) ⟶ affineBase n := Spec.map α
    have ha' : a' ≫ affineBaseToGlued n = S.i₁ := ha
    have hw : a' ≫ affineBaseConstants n =
        Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ Spec.map β := by
      calc
        a' ≫ affineBaseConstants n =
            (a' ≫ affineBaseToGlued n) ≫ baseStructure n := by
          rw [Category.assoc, affineBase_structure]
        _ = S.i₁ ≫ baseStructure n := congrArg (fun f => f ≫ baseStructure n) ha'
        _ = Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ S.i₂ := S.commSq.w
        _ = _ := congrArg
          (fun f : Spec (.of S.R) ⟶ constantsScheme n =>
            Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ f) hβ.symm
    have hc := Ladic.ring_compatibility_of_spec_square
      (algebraMap (LaurentTower.Constants n) (PolynomialBase n))
      α.hom β.hom (algebraMap S.R S.K) hw
    obtain ⟨l, hl, hr⟩ := Ladic.scheme_lift_of_ring_alternative
      (algebraMap (LaurentTower.Constants n) (PolynomialBase n))
      (algebraMap (LaurentTower.Constants n) (infinityBase n))
      (algebraMap (PolynomialBase n) (overlapBase n))
      (algebraMap (infinityBase n) (overlapBase n))
      (affineBaseToGlued n) (infinityBaseToGlued n) (baseStructure n)
      (affineBase_structure n) (infinityBase_structure n)
      (pushout.condition (f := overlapBaseToAffine n) (g := overlapBaseToInfinity n))
      α.hom β.hom (algebraMap S.R S.K) (affine_valuative_alternative n α.hom β.hom hc)
    exact ⟨⟨⟨l, hl.trans ha, hr.trans hβ⟩⟩⟩
  · obtain ⟨α, rfl⟩ := Spec.map_surjective b
    let b' : Spec (.of S.K) ⟶ infinityBaseScheme n := Spec.map α
    have hb' : b' ≫ infinityBaseToGlued n = S.i₁ := hb
    have hw : b' ≫ infinityBaseConstants n =
        Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ Spec.map β := by
      calc
        b' ≫ infinityBaseConstants n =
            (b' ≫ infinityBaseToGlued n) ≫ baseStructure n := by
          rw [Category.assoc, infinityBase_structure]
        _ = S.i₁ ≫ baseStructure n := congrArg (fun f => f ≫ baseStructure n) hb'
        _ = Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ S.i₂ := S.commSq.w
        _ = _ := congrArg
          (fun f : Spec (.of S.R) ⟶ constantsScheme n =>
            Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ f) hβ.symm
    have hc := Ladic.ring_compatibility_of_spec_square
      (algebraMap (LaurentTower.Constants n) (infinityBase n))
      α.hom β.hom (algebraMap S.R S.K) hw
    obtain ⟨l, hl, hr⟩ := Ladic.scheme_lift_of_ring_alternative
      (algebraMap (LaurentTower.Constants n) (infinityBase n))
      (algebraMap (LaurentTower.Constants n) (PolynomialBase n))
      (algebraMap (infinityBase n) (overlapBase n))
      (algebraMap (PolynomialBase n) (overlapBase n))
      (infinityBaseToGlued n) (affineBaseToGlued n) (baseStructure n)
      (infinityBase_structure n) (affineBase_structure n)
      (pushout.condition (f := overlapBaseToAffine n) (g := overlapBaseToInfinity n)).symm
      α.hom β.hom (algebraMap S.R S.K) (infinity_valuative_alternative n α.hom β.hom hc)
    exact ⟨⟨⟨l, hl.trans hb, hr.trans hβ⟩⟩⟩

instance baseStructure_proper (n : ℕ) : IsProper (baseStructure n) :=
  IsProper.of_valuativeCriterion _
    (ValuativeCriterion.iff.mpr ⟨baseStructure_valuative_existence n,
      IsSeparated.valuativeCriterion _⟩)

instance equationStructure_proper (n : ℕ) : IsProper (equationStructure n) :=
  inferInstanceAs (IsProper (gluedCoverMap n ≫ baseStructure n))

end Ree.RationalEquationField
