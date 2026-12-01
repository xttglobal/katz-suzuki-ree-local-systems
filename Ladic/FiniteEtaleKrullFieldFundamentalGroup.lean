/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleFundamentalFieldEmbeddingAction
public import Ladic.FiniteEtaleKrullMonodromy

/-! The constant-field Krull Galois group acts continuously on the finite-etale
geometric fiber functor over Spec k. Its monoid-hom law follows from Spec map
composition, and its finite-algebra action is postcomposition on algebra
embeddings. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {k Ω : Type u} [Field k] [Field Ω] [IsSepClosed Ω] [Algebra k Ω]

def krullFieldSpecIso (σ : Ω ≃ₐ[k] Ω) : Spec (.of Ω) ≅ Spec (.of Ω) :=
  Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op

theorem krullFieldSpecIso_base (σ : Ω ≃ₐ[k] Ω) :
    (krullFieldSpecIso σ).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k Ω)) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact σ.toAlgHom.comp_algebraMap

def finiteEtaleKrullFieldFundamentalGroupMap :
    (Ω ≃ₐ[k] Ω) →*
      FiniteEtaleFundamentalGroup (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) where
  toFun σ := finiteEtaleFiberPrecompose _ (krullFieldSpecIso σ) (krullFieldSpecIso_base σ)
  map_one' := by
    apply Iso.ext
    apply NatTrans.ext
    funext Y
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    change Spec.map (𝟙 (CommRingCat.of Ω)) ≫ v.val = v.val
    rw [Spec.map_id, Category.id_comp]
  map_mul' σ τ := by
    apply Iso.ext
    apply NatTrans.ext
    funext Y
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom (σ * τ).toRingHom) ≫ v.val =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ v.val)
    rw [← Category.assoc, ← Spec.map_comp]
    rfl

/-- The Galois-to-native-fundamental-group map acts on algebra points by
postcomposition with the original Galois automorphism. -/
theorem finiteEtaleKrullFieldFundamentalGroupMap_embeddingAction
    {A : Type u} [CommRing A] [Algebra k A] [Module.Finite k A] [Algebra.Etale k A]
    (σ : Ω ≃ₐ[k] Ω) (f : A →ₐ[k] Ω) :
    finiteEtaleFundamentalAlgebraEmbeddingAction
      (finiteEtaleKrullFieldFundamentalGroupMap σ) f = σ.toAlgHom.comp f := by
  have hp : ((finiteEtaleKrullFieldFundamentalGroupMap σ).hom.app
      (finiteEtaleAlgebraSpecObject k A) (finiteAlgebraSchemePointEquiv.symm f)) =
      finiteAlgebraSchemePointEquiv.symm (σ.toAlgHom.comp f) := by
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom (σ.toAlgHom.comp f).toRingHom)
    rw [← Spec.map_comp]
    rfl
  change finiteAlgebraSchemePointEquiv _ = σ.toAlgHom.comp f
  rw [hp]
  exact finiteAlgebraSchemePointEquiv.apply_symm_apply _

/-- Krull continuity is inherited from the accepted finite scheme
pullback-point continuity theorem; every fiber is the original fiber. -/
theorem finiteEtaleKrullFieldFundamentalGroupMap_continuous
    [IsAlgClosed Ω] [Algebra.IsIntegral k Ω] :
    @Continuous (Ω ≃ₐ[k] Ω)
      (FiniteEtaleFundamentalGroup (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
      inferInstance (fiberFunctorAutomorphismTopology
        (finiteEtaleGeometricFiber (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))))
      finiteEtaleKrullFieldFundamentalGroupMap := by
  apply finiteEtaleKrullFiberAutomorphism_continuous_at_factorization (𝟙 (Spec (.of k)))
    (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) (Category.comp_id _)
  intro σ Y v
  rfl

end Ladic
