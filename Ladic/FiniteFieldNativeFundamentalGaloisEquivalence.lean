/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleFundamentalFieldAutomorphism
public import Ladic.FiniteEtaleKrullFieldFundamentalGroup

/-! The finite-etale geometric fiber-functor automorphism group of Spec k is the
constant-field Krull Galois group. The inverse is the reconstructed field
automorphism, and agreement on every finite scheme follows from its real finite
affine global-section algebra and native naturality. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
open scoped IntermediateField
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {k Ω : Type u} [Field k] [Fintype k] [Field Ω] [IsSepClosed Ω]
  [Algebra k Ω] [Algebra.IsSeparable k Ω] [Normal k Ω]

local instance finiteSeparableIntermediateEtaleEquivalence
    (E : IntermediateField k Ω) [FiniteDimensional k E] : Algebra.Etale k E := by
  letI : Algebra.IsSeparable k E := Algebra.IsSeparable.of_algHom k Ω (IntermediateField.val E)
  letI : Algebra.FormallyEtale k E := Algebra.FormallyEtale.of_isSeparable k E
  letI : Algebra.FinitePresentation k E := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact {}

/-- Reconstructing the field automorphism recovers the original Galois
operation from its geometric-fiber action. -/
theorem finiteEtaleFundamentalFieldAutomorphism_krull
    (σ : Ω ≃ₐ[k] Ω) :
    finiteEtaleFundamentalFieldAutomorphism (finiteEtaleKrullFieldFundamentalGroupMap σ) = σ := by
  apply AlgEquiv.ext
  intro x
  let E := k⟮x⟯
  letI : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsSeparable.isSeparable k x).isIntegral
  have h := (finiteEtaleFundamentalFieldAutomorphism_embeddingAction
    (finiteEtaleKrullFieldFundamentalGroupMap σ) (IntermediateField.val E)).trans
      (finiteEtaleKrullFieldFundamentalGroupMap_embeddingAction σ (IntermediateField.val E))
  exact AlgHom.congr_fun h (IntermediateField.AdjoinSimple.gen k x)

/-- Reconstructing and then acting on finite-etale geometric fibers recovers
every fiber-functor automorphism. The affine ring and its finite etale algebra
structure are derived from the test scheme. -/
theorem finiteEtaleKrullFieldFundamentalGroupMap_reconstructed
    (α : FiniteEtaleFundamentalGroup (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))) :
    finiteEtaleKrullFieldFundamentalGroupMap (finiteEtaleFundamentalFieldAutomorphism α) = α := by
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let F := finiteEtaleGeometricFiber ξ
  let β := finiteEtaleKrullFieldFundamentalGroupMap (finiteEtaleFundamentalFieldAutomorphism α)
  apply Iso.ext
  apply NatTrans.ext
  funext Y
  apply ConcreteCategory.hom_ext
  intro v
  apply Subtype.ext
  let t : Y.left ⟶ Spec (.of k) := Y.hom
  letI : IsFinite t := Y.prop.1
  letI : Etale t := Y.prop.2
  letI : IsAffine Y.left := isAffine_of_isAffineHom
    (X := Y.left) (Y := Spec (.of k)) (t : Y.left ⟶ Spec (.of k))
  letI : IsAffine ((𝟭 Scheme).obj Y.left) := show IsAffine Y.left from inferInstance
  letI : Algebra k Γ(Y.left, ⊤) := finiteFieldSchemeAlgebra t
  have hf : (finiteFieldSchemeScalarHom t).Finite := by
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (finiteFieldSchemeScalarHom t))).mp
    rw [finiteFieldSchemeScalarHom_fac]
    infer_instance
  letI : Module.Finite k Γ(Y.left, ⊤) := hf
  have he : (finiteFieldSchemeScalarHom t).Etale := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    rw [Spec.map_preimage]
    infer_instance
  letI : Algebra.Etale k Γ(Y.left, ⊤) := RingHom.etale_algebraMap.mp he
  let T := finiteEtaleAlgebraSpecObject k Γ(Y.left, ⊤)
  let a : T ⟶ Y := MorphismProperty.Over.homMk Y.left.isoSpec.inv (by
    change Y.left.isoSpec.inv ≫ t =
      Spec.map (CommRingCat.ofHom (finiteFieldSchemeScalarHom t))
    exact (finiteFieldSchemeScalarHom_fac t).symm)
  let q := finiteFieldSchemeAffinePointEquiv t v
  have hq : F.map a q = v := by
    apply Subtype.ext
    change (v.val ≫ Y.left.isoSpec.hom) ≫ Y.left.isoSpec.inv = v.val
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hT : β.hom.app T q = α.hom.app T q := by
    apply finiteAlgebraSchemePointEquiv.injective
    have h := (finiteEtaleKrullFieldFundamentalGroupMap_embeddingAction
      (finiteEtaleFundamentalFieldAutomorphism α) (finiteAlgebraSchemePointEquiv q)).trans
        (finiteEtaleFundamentalFieldAutomorphism_embeddingAction α (finiteAlgebraSchemePointEquiv q))
    unfold finiteEtaleFundamentalAlgebraEmbeddingAction at h
    rw [finiteAlgebraSchemePointEquiv.symm_apply_apply] at h
    exact h
  have hβ := ConcreteCategory.congr_hom (β.hom.naturality a) q
  change β.hom.app Y (F.map a q) = F.map a (β.hom.app T q) at hβ
  rw [hq, hT] at hβ
  have hα := ConcreteCategory.congr_hom (α.hom.naturality a) q
  change α.hom.app Y (F.map a q) = F.map a (α.hom.app T q) at hα
  rw [hq] at hα
  exact congrArg Subtype.val (hβ.trans hα.symm)

theorem finiteEtaleKrullFieldFundamentalGroupMap_bijective :
    Function.Bijective (finiteEtaleKrullFieldFundamentalGroupMap (k := k) (Ω := Ω)) := by
  constructor
  · intro σ τ h
    have hh := congrArg finiteEtaleFundamentalFieldAutomorphism h
    simpa only [finiteEtaleFundamentalFieldAutomorphism_krull] using hh
  · intro α
    exact ⟨finiteEtaleFundamentalFieldAutomorphism α,
      finiteEtaleKrullFieldFundamentalGroupMap_reconstructed α⟩

/-- The finite-field Galois group and the finite-etale fundamental group are
canonically isomorphic, with no supplied group comparison. -/
def finiteFieldNativeFundamentalGaloisEquivalence :
    (Ω ≃ₐ[k] Ω) ≃*
      FiniteEtaleFundamentalGroup (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) :=
  MulEquiv.ofBijective finiteEtaleKrullFieldFundamentalGroupMap
    finiteEtaleKrullFieldFundamentalGroupMap_bijective

end Ladic
