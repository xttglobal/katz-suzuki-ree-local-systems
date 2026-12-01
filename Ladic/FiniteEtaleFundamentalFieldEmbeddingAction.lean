/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleKrullFiberAction
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.RingHom.Etale

/-! An automorphism of the finite-etale fiber functor acts on field-valued
finite etale algebra embeddings. Naturality is proved for every algebra
morphism, providing the compatible finite-subfield embeddings needed to
reconstruct the arithmetic constant-field Galois automorphism. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {k Ω A B : Type u} [Field k] [Field Ω] [IsSepClosed Ω]
  [Algebra k Ω] [CommRing A] [Algebra k A] [Module.Finite k A] [Algebra.Etale k A]
  [CommRing B] [Algebra k B] [Module.Finite k B] [Algebra.Etale k B]

def finiteEtaleAlgebraSpecObject (k A : Type u) [Field k] [CommRing A]
    [Algebra k A] [Module.Finite k A] [Algebra.Etale k A] :
    FiniteEtaleOver (Spec (.of k)) := by
  have hf : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have he : Etale (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  exact MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom (algebraMap k A))) ⟨hf, he⟩

def finiteEtaleAlgebraSpecMap (φ : A →ₐ[k] B) :
    finiteEtaleAlgebraSpecObject k B ⟶ finiteEtaleAlgebraSpecObject k A :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k B))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact φ.comp_algebraMap)

def finiteEtaleFundamentalAlgebraEmbeddingAction
    (α : FiniteEtaleFundamentalGroup (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
    (f : A →ₐ[k] Ω) : A →ₐ[k] Ω :=
  finiteAlgebraSchemePointEquiv
    (α.hom.app (finiteEtaleAlgebraSpecObject k A) (finiteAlgebraSchemePointEquiv.symm f))

/-- The fundamental-group action is compatible with every finite etale
algebra map. -/
theorem finiteEtaleFundamentalAlgebraEmbeddingAction_natural
    (α : FiniteEtaleFundamentalGroup (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
    (φ : A →ₐ[k] B) (f : B →ₐ[k] Ω) :
    finiteEtaleFundamentalAlgebraEmbeddingAction α (f.comp φ) =
      (finiteEtaleFundamentalAlgebraEmbeddingAction α f).comp φ := by
  let F := finiteEtaleGeometricFiber (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
  let a := finiteEtaleAlgebraSpecMap φ
  let v := finiteAlgebraSchemePointEquiv.symm f
  have hv : F.map a v = finiteAlgebraSchemePointEquiv.symm (f.comp φ) := by
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom φ.toRingHom) =
      Spec.map (CommRingCat.ofHom (f.comp φ).toRingHom)
    rw [← Spec.map_comp]
    rfl
  have hn := ConcreteCategory.congr_hom (α.hom.naturality a) v
  change α.hom.app (finiteEtaleAlgebraSpecObject k A) (F.map a v) =
    F.map a (α.hom.app (finiteEtaleAlgebraSpecObject k B) v) at hn
  rw [hv] at hn
  have hnv := congrArg Subtype.val hn
  change (α.hom.app (finiteEtaleAlgebraSpecObject k A)
      (finiteAlgebraSchemePointEquiv.symm (f.comp φ))).val =
    (α.hom.app (finiteEtaleAlgebraSpecObject k B) v).val ≫
      Spec.map (CommRingCat.ofHom φ.toRingHom) at hnv
  have hr := congrArg Spec.preimage hnv
  rw [Spec.preimage_comp, Spec.preimage_map] at hr
  apply AlgHom.ext
  intro x
  exact congrArg (fun h : CommRingCat.of A ⟶ CommRingCat.of Ω => h x) hr

end Ladic
