/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecialization
import SuzukiGeometricCompactCover
import SuzukiPointDescent
import Ladic.SuzukiActualAiryCohomology

/-! Compact-support base change for the full finite cover, including the
semilinear action. The external comparison is uniform in the finite étale
cover, the geometric point, its cartesian square and compactification.
Its application uses the original two-variable Witt torsor. -/

noncomputable section
namespace Suzuki.FiniteCoverStalk
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
open Katz.GaussChartSpecialization Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev relative (ℓ : ℕ) [Fact ℓ.Prime] {X S : Scheme} (p : X ⟶ S)
    (c : ProetaleCompactification p) (U : X.ProEt) :=
  (smallRelativeCompactificationCohomologyFunctor (K := fourthCoefficientField ℓ) p c 1).obj
    (coveringModule (coefficientRing X (fourthCoefficientField ℓ)) U)

/-- Finite pushforward and proper base change for an affine-line family
of finite étale covers. Naturality for changes of geometric point and
covering automorphisms refers to a single comparison. -/
def FiniteCoverBaseChange (ℓ : ℕ) [Fact ℓ.Prime] :=
  ∀ {k F : Type} [Field k] [Field F] [CharP k 2] [CharP F 2] [IsAlgClosed F],
    ℓ ≠ 2 → (U : (Spec (.of k[X][X])).ProEt) → [IsFinite U.hom] → [Etale U.hom] →
    (b : Spec (.of F) ⟶ Spec (.of k[X])) → {V P : Scheme} →
    (u : V ⟶ U.left) → (j : V ⟶ P) → [IsOpenImmersion j] →
    (p : P ⟶ Spec (.of F)) → [IsProper p] →
    IsPullback u (j ≫ p) (U.hom ≫ actualAiryProjection) b →
    let E := fourthCoefficientField ℓ
    let C := relative ℓ actualAiryProjection actualAiryCompactification U
    let S := pointSections E b
    let H := CompactHOne E j
    ∃ compare : S.obj C ≃ₗ[E] H,
      (∀ (g : Spec (.of F) ≅ Spec (.of F)) (hg : g.hom ≫ b = b)
        (a : CompactPairAut j), a.affine.hom ≫ u = u →
        a.proper.hom ≫ p = p ≫ g.hom → ∀ x,
          compare (((pointSectionsAction E b g.hom hg).app C) x) =
            compactHOneAction E a (compare x)) ∧
      (∀ (d : U ≅ U) (a : CompactPairAut j), a.affine.hom ≫ u = u ≫ d.hom.left →
        a.proper.hom ≫ p = p → ∀ x,
          compare (S.map ((smallRelativeCompactificationCohomologyFunctor
              (K := E) actualAiryProjection actualAiryCompactification 1).map
                (coveringMap (coefficientRing _ E) U d.hom)) x) = compactHOneAction E a (compare x))

variable {k K F : Type} [Field k] [CharP k 2] [Field K] [CharP K 2] [Algebra k K]
    [Field F] [CharP F 2] [Algebra K F] [IsAlgClosed F]

def geometricPair (n : ℕ) (a : K) (σ : F ≃ₐ[K] F) :
    CompactPairAut (originalAiryPositiveCoefficientChartInclusion (B := F) n a) where
  affine := Scheme.Spec.mapIso (coverTensorAut n a σ).toRingEquiv.toCommRingCatIso.op
  proper := coverProperFieldAut n a σ
  square := coverFieldAut_openSquare n a σ

private abbrev U (n : ℕ) := wittProetaleObject (actualAiryFamilyPhase (K := k) n)

abbrev geometricFieldIso (σ : F ≃ₐ[K] F) := Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op

omit [CharP k 2] [CharP K 2] [CharP F 2] [IsAlgClosed F] in
theorem parameterPoint_fixed (a : K) (σ : F ≃ₐ[K] F) :
    (geometricFieldIso σ).hom ≫ coverParameterPoint (k := k) (F := F) a = coverParameterPoint (k := k) a := by
  have h : (geometricFieldIso σ).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K F)) =
      Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext σ.toAlgHom.comp_algebraMap)
  exact (Category.assoc _ _ _).symm.trans (congrArg
    (· ≫ Spec.map (CommRingCat.ofHom ((aeval a : k[X] →ₐ[k] K).toRingHom))) h)

/-- On the geometric fibre the action of every field automorphism over the
parameter field agrees, under one isomorphism, with its action on compact
cohomology of the affine Witt cover in its proper model. -/
theorem originalCoverStalk_equivariant (n ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    (compare : FiniteCoverBaseChange ℓ) (a : K) :
    let E := fourthCoefficientField ℓ
    let b := coverParameterPoint (k := k) (F := F) a
    let C := relative ℓ actualAiryProjection actualAiryCompactification (U (k := k) n)
    ∃ e : (pointSections E b).obj C ≃ₗ[E]
        CompactHOne E (originalAiryPositiveCoefficientChartInclusion (B := F) n a),
      ∀ (σ : F ≃ₐ[K] F) x,
        e (((pointSectionsAction E b (geometricFieldIso σ).hom (parameterPoint_fixed (k := k) a σ)).app C) x) =
          compactHOneAction E (geometricPair n a σ) (e x) := by
  let R := U (k := k) n
  letI : IsFinite R.hom := inferInstanceAs (IsFinite (wittCoverMap (actualAiryFamilyPhase (K := k) n)))
  letI : Etale R.hom := inferInstanceAs (Etale (wittCoverMap (actualAiryFamilyPhase (K := k) n)))
  letI : IsProper (originalAiryNormalCoefficientFamilyStructure n a F) :=
    (originalAiryNormalCoefficientFamily_smooth_proper n a F).2
  obtain ⟨e, semilinear, _⟩ := compare hℓ R (coverParameterPoint (k := k) (F := F) a)
    (coverGeometricProjection (k := k) (F := F) n a)
    (originalAiryPositiveCoefficientChartInclusion (B := F) n a)
    (originalAiryNormalCoefficientFamilyStructure n a F) (coverTotalFibre_cartesian (k := k) n a)
  exact ⟨e, fun σ => semilinear (geometricFieldIso σ) (parameterPoint_fixed (k := k) a σ) (geometricPair n a σ)
    (coverFieldAut_overTotal (k := k) n a σ) (coverFieldAut_structure n a σ)⟩

end Suzuki.FiniteCoverStalk
