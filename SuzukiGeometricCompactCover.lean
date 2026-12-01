/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryCoefficientProjectionCover
import Ladic.WittCoverBaseChange
import Ladic.SuzukiActualAiryFamily
import Ladic.AffineLineBaseChange
import Mathlib.RingTheory.TensorProduct.Maps

/-! The semilinear field action on the original Airy cover after extension
of its parameter field. The proper scheme is the base change of the
original smooth proper model. The affine algebra is its polynomial tensor
chart. The two actions are constructed independently. -/

noncomputable section
namespace Suzuki
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Polynomial Ladic
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K F : Type} [Field K] [Field F] [Algebra K F]
local instance : Algebra K[X] F[X] := (Polynomial.mapRingHom (algebraMap K F)).toAlgebra

private theorem polyTower : IsScalarTower K[X] K[X] F[X] :=
  IsScalarTower.of_algebraMap_eq' (by simp)

private def coeffPolyAut (σ : F ≃ₐ[K] F) : F[X] ≃ₐ[K[X]] F[X] where
  __ := Polynomial.mapEquiv σ.toRingEquiv
  commutes' p := by
    change (p.map (algebraMap K F)).map σ.toRingHom = p.map (algebraMap K F)
    rw [Polynomial.map_map]
    exact congrArg (fun f => p.map f) σ.toAlgHom.comp_algebraMap

/-- A coefficient automorphism preserves the original Witt algebra and
acts on polynomial coefficients in the geometric tensor chart. -/
def coverTensorAut [CharP K 2] (n : ℕ) (a : K) (σ : F ≃ₐ[K] F) :
    OriginalAiryPositiveCoefficientChartAlgebra (B := F) n a ≃ₐ[K[X]]
      OriginalAiryPositiveCoefficientChartAlgebra (B := F) n a := by
  letI := polyTower (K := K) (F := F)
  exact Algebra.TensorProduct.congr (R := K[X]) (S := K[X]) (coeffPolyAut σ)
    (AlgEquiv.refl : OriginalAiryAffineAlgebra n a ≃ₐ[K[X]] OriginalAiryAffineAlgebra n a)

private abbrev fieldPoint (σ : F ≃ₐ[K] F) := Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op
private abbrev fieldBase := Spec.map (CommRingCat.ofHom (algebraMap K F))

private theorem fieldPoint_over (σ : F ≃ₐ[K] F) :
    (fieldPoint σ).hom ≫ fieldBase (K := K) (F := F) = fieldBase := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext σ.toAlgHom.comp_algebraMap)

private def baseForward {Y : Scheme} (p : Y ⟶ Spec (.of K)) (σ : F ≃ₐ[K] F) :
    pullback p (fieldBase (K := K) (F := F)) ⟶ pullback p (fieldBase (K := K) (F := F)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (fieldPoint σ).hom)
    (by rw [Category.assoc, fieldPoint_over, pullback.condition])

private theorem baseForward_inverse {Y : Scheme} (p : Y ⟶ Spec (.of K)) (σ : F ≃ₐ[K] F) :
    baseForward p σ ≫ baseForward p σ.symm = 𝟙 _ := by
  apply pullback.hom_ext
  · simp [baseForward]
  · have hi : (fieldPoint σ).hom ≫ (fieldPoint σ.symm).hom = 𝟙 _ := (fieldPoint σ).hom_inv_id
    simp only [baseForward, Category.assoc, pullback.lift_snd, Category.id_comp,
      pullback.lift_snd_assoc, hi]
    exact Category.comp_id _

def coverProperFieldAut [CharP K 2] (n : ℕ) (a : K) (σ : F ≃ₐ[K] F) :
    originalAiryNormalCoefficientFamily n a F ≅ originalAiryNormalCoefficientFamily n a F where
  hom := baseForward (originalAiryNormalGlobalStructureMap n a) σ
  inv := baseForward (originalAiryNormalGlobalStructureMap n a) σ.symm
  hom_inv_id := baseForward_inverse _ σ
  inv_hom_id := baseForward_inverse _ σ.symm

section Fibre
variable [CharP K 2] (n : ℕ) (a : K) (σ : F ≃ₐ[K] F)

private abbrev Aff := OriginalAiryPositiveCoefficientChartAlgebra (B := F) n a
private abbrev orig : OriginalAiryAffineAlgebra n a →+* Aff (F := F) n a :=
  (Algebra.TensorProduct.includeRight (R := K[X]) (A := F[X])).toRingHom
private abbrev scalar : F →+* Aff (F := F) n a :=
  (algebraMap F[X] (Aff (F := F) n a)).comp Polynomial.C

private theorem tensor_orig : (coverTensorAut n a σ).toRingHom.comp (orig (F := F) n a) = orig n a := by
  apply RingHom.ext
  intro u
  change (coverTensorAut n a σ) (1 ⊗ₜ[K[X]] u) = 1 ⊗ₜ[K[X]] u
  simp [coverTensorAut]

private theorem tensor_coeff :
    (coverTensorAut n a σ).toRingHom.comp (scalar (F := F) n a) = (scalar n a).comp σ.toRingHom := by
  apply RingHom.ext
  intro x
  change (coverTensorAut n a σ) (C x ⊗ₜ[K[X]] (1 : OriginalAiryAffineAlgebra n a)) =
    C (σ x) ⊗ₜ[K[X]] (1 : OriginalAiryAffineAlgebra n a)
  simp [coverTensorAut, coeffPolyAut]

private theorem inclusion_fst :
    originalAiryPositiveCoefficientChartInclusion (B := F) n a ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (orig (F := F) n a)) ≫ originalAiryNormalAffineToGlobal n a :=
  pullback.lift_fst _ _ _

private theorem inclusion_snd :
    originalAiryPositiveCoefficientChartInclusion (B := F) n a ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (scalar (F := F) n a)) := by
  exact (pullback.lift_snd _ _ _).trans (Spec.map_comp _ _).symm

/-- The original affine tensor action extends to the proper scheme
automorphism over the same field automorphism. Thus the compact cohomology
action may be computed on this pair for every element of the local
Galois group which fixes the field of the Fourier parameter. -/
theorem coverFieldAut_openSquare :
    Spec.map (CommRingCat.ofHom (coverTensorAut n a σ).toRingHom) ≫
        originalAiryPositiveCoefficientChartInclusion (B := F) n a =
      originalAiryPositiveCoefficientChartInclusion (B := F) n a ≫ (coverProperFieldAut n a σ).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc, inclusion_fst, ← Category.assoc, ← Spec.map_comp]
    rw [show CommRingCat.ofHom (orig (F := F) n a) ≫ CommRingCat.ofHom (coverTensorAut n a σ).toRingHom =
      CommRingCat.ofHom (orig n a) from CommRingCat.hom_ext (tensor_orig n a σ)]
    change _ = (_ ≫ pullback.lift _ _ _) ≫ _
    rw [Category.assoc, pullback.lift_fst, inclusion_fst]
  · rw [Category.assoc, inclusion_snd]
    change _ = (_ ≫ pullback.lift _ _ _) ≫ _
    rw [Category.assoc, pullback.lift_snd, ← Category.assoc, inclusion_snd]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (tensor_coeff n a σ))

theorem coverFieldAut_structure :
    (coverProperFieldAut n a σ).hom ≫ originalAiryNormalCoefficientFamilyStructure n a F =
      originalAiryNormalCoefficientFamilyStructure n a F ≫ (fieldPoint σ).hom :=
  pullback.lift_snd _ _ _

variable {k : Type} [Field k] [CharP k 2] [Algebra k K]
private abbrev phaseMap (a : K) : k[X][X] →+* K[X] :=
  Polynomial.mapRingHom (geval a : k[X] →+* K)
where
  geval (x : K) := (aeval x).toRingHom

omit [CharP K 2] [CharP k 2] in
private theorem phaseAfterEval (n : ℕ) (a : K) :
    W₂.map (phaseMap (k := k) a) (actualAiryFamilyPhase (K := k) n) =
      actualAiryParameterPhase n a := by
  simp [phaseMap, phaseMap.geval, actualAiryFamilyPhase, actualAiryParameterPhase, map_Q]

/-- The projection from the one-parameter cover to the total Witt cover
over the original field of definition. -/
def coverAtParameterMap (n : ℕ) (a : K) :
    originalAiryAffineScheme n a ⟶ wittCover (actualAiryFamilyPhase (K := k) n) := by
  letI : Algebra k[X][X] K[X] := (phaseMap (k := k) a).toAlgebra
  let d := eqToIso (congrArg wittCover (phaseAfterEval (k := k) n a).symm)
  exact d.hom ≫ wittCoverBaseChangeMap (B := K[X]) (actualAiryFamilyPhase (K := k) n)

theorem coverAtParameter_cartesian (n : ℕ) (a : K) :
    IsPullback (coverAtParameterMap (k := k) n a) (originalAiryAffineCoverMap n a)
      (wittCoverMap (actualAiryFamilyPhase (K := k) n))
      (Spec.map (CommRingCat.ofHom (phaseMap (k := k) a))) := by
  letI : Algebra k[X][X] K[X] := (phaseMap (k := k) a).toAlgebra
  let f := actualAiryFamilyPhase (K := k) n
  let d := eqToIso (congrArg wittCover (phaseAfterEval (k := k) n a).symm)
  let e := d ≪≫ wittCoverBaseChangeIso (B := K[X]) f
  have fst : e.hom ≫ pullback.fst _ _ = coverAtParameterMap (k := k) n a := by
    simp only [e, Iso.trans_hom, Category.assoc, wittCoverBaseChangeIso_fst]
    rfl
  have snd : e.hom ≫ pullback.snd _ _ = originalAiryAffineCoverMap n a := by
    simp only [e, Iso.trans_hom, Category.assoc, wittCoverBaseChangeIso_snd]
    change (eqToIso _).hom ≫ wittCoverMap _ = wittCoverMap _
    have castMap {u v : W₂ K[X]} (h : u = v) :
        (eqToIso (congrArg wittCover h)).hom ≫ wittCoverMap v = wittCoverMap u := by
      cases h
      exact Category.id_comp _
    exact castMap (phaseAfterEval (k := k) n a).symm
  refine IsPullback.of_iso_pullback ⟨?_⟩ e fst snd
  rw [← fst, ← snd]
  simp only [Category.assoc]
  exact congrArg (e.hom ≫ ·) (pullback.condition (f := wittCoverMap f)
    (g := Spec.map (CommRingCat.ofHom (phaseMap (k := k) a))))

abbrev coverGeometricProjection :=
  Spec.map (CommRingCat.ofHom (orig (F := F) n a)) ≫ coverAtParameterMap (k := k) n a

theorem coverGeometric_cartesian :
    IsPullback (coverGeometricProjection (k := k) (F := F) n a)
      (Spec.map (CommRingCat.ofHom (algebraMap F[X] (Aff (F := F) n a))))
      (wittCoverMap (actualAiryFamilyPhase (K := k) n))
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K F))) ≫
        Spec.map (CommRingCat.ofHom (phaseMap (k := k) a))) :=
  (originalAiryPositiveCoefficientChart_cartesian (B := F) n a).paste_horiz
    (coverAtParameter_cartesian (k := k) n a)

omit [CharP k 2] in
theorem coverFieldAut_overTotal :
    Spec.map (CommRingCat.ofHom (coverTensorAut n a σ).toRingHom) ≫
        coverGeometricProjection (k := k) (F := F) n a =
      coverGeometricProjection (k := k) (F := F) n a := by
  dsimp only [coverGeometricProjection]
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map f ≫ coverAtParameterMap (k := k) n a)
    (CommRingCat.hom_ext (tensor_orig n a σ))

abbrev coverParameterPoint := fieldBase (K := K) (F := F) ≫
  Spec.map (CommRingCat.ofHom ((aeval a : k[X] →ₐ[k] K).toRingHom))

/-- The whole proper pair compactifies the geometric fibre of the family
projected to its parameter line over the field of definition. -/
theorem coverTotalFibre_cartesian :
    IsPullback (coverGeometricProjection (k := k) (F := F) n a)
      (originalAiryPositiveCoefficientChartInclusion (B := F) n a ≫
        originalAiryNormalCoefficientFamilyStructure n a F)
      (wittCoverMap (actualAiryFamilyPhase (K := k) n) ≫
        Spec.map (CommRingCat.ofHom (C : k[X] →+* k[X][X])))
      (coverParameterPoint (k := k) (F := F) a) := by
  let h := (affineLineBaseChange_isPullback (algebraMap K F)).paste_horiz
    (affineLineBaseChange_isPullback ((aeval a : k[X] →ₐ[k] K).toRingHom))
  have sq := (coverGeometric_cartesian (k := k) (F := F) n a).paste_vert h
  rw [show originalAiryPositiveCoefficientChartInclusion (B := F) n a ≫
      originalAiryNormalCoefficientFamilyStructure n a F = _ from inclusion_snd n a]
  change IsPullback _ (Spec.map (CommRingCat.ofHom (scalar (F := F) n a))) _ _
  rw [show Spec.map (CommRingCat.ofHom (scalar (F := F) n a)) =
      Spec.map (CommRingCat.ofHom (algebraMap F[X] (Aff (F := F) n a))) ≫
        Spec.map (CommRingCat.ofHom (C : F →+* F[X])) from Spec.map_comp
          (CommRingCat.ofHom (C : F →+* F[X]))
          (CommRingCat.ofHom (algebraMap F[X] (Aff (F := F) n a)))]
  exact sq

end Fibre
end Suzuki
