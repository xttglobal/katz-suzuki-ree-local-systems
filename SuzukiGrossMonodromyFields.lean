/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyGeometry
import Ladic.FiniteFieldSchemeKrullAction
import Ladic.FiniteEtaleKrullMonodromy
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The completed field attached to a geometric point of a finite cover.
It is the image of the affine global section ring of the fibre. The
point factorization and structure map follow from the canonical affine
scheme isomorphism. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits Ladic

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {X : Scheme} (f : X ⟶ Spec (.of K))
    (p : FiniteFieldSchemePoints (Ω := Ω) f)

structure FieldFactorAtPoint where
  L : Type
  [field : Field L]
  [algebra : Algebra K L]
  [finite : FiniteDimensional K L]
  embedding : L →ₐ[K] Ω
  inclusion : Spec (.of L) ⟶ X
  [mono : Mono inclusion]
  liesOver : inclusion ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L))
  factors : Spec.map (CommRingCat.ofHom embedding.toRingHom) ≫ inclusion = p.val

attribute [instance] FieldFactorAtPoint.field FieldFactorAtPoint.algebra
  FieldFactorAtPoint.finite FieldFactorAtPoint.mono

/-- For a finite scheme over (K), the image of the affine ring at (p)
is a field because it is an integral domain finite over (K). -/
def finiteFieldFactor [IsFinite f] : FieldFactorAtPoint f p := by
  letI : IsAffine X := isAffine_of_isAffineHom f
  let A := Γ(X, ⊤)
  letI : Algebra K A := finiteFieldSchemeAlgebra f
  have hfinite : (finiteFieldSchemeScalarHom f).Finite := by
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (finiteFieldSchemeScalarHom f))).mp
    rw [finiteFieldSchemeScalarHom_fac]
    infer_instance
  letI : Module.Finite K A := hfinite
  let g : A →ₐ[K] Ω := finiteAlgebraSchemePointEquiv (finiteFieldSchemeAffinePointEquiv f p)
  let L := g.range
  let q : A →ₐ[K] L := g.rangeRestrict
  have hq : Function.Surjective q := g.rangeRestrict_surjective
  letI : Module.Finite K L := Module.Finite.of_surjective q.toLinearMap hq
  letI : Field L := fieldOfFiniteDimensional K L
  let i : L →ₐ[K] Ω := g.range.val
  let z := Spec.map (CommRingCat.ofHom q.toRingHom) ≫ X.isoSpec.inv
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom q.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hq
  refine
    { L := ↥L
      field := inferInstance
      algebra := inferInstance
      finite := inferInstance
      embedding := i
      inclusion := z
      mono := inferInstance
      liesOver := ?_
      factors := ?_ }
  · change (Spec.map (CommRingCat.ofHom q.toRingHom) ≫ X.isoSpec.inv) ≫ f = _
    rw [Category.assoc, ← finiteFieldSchemeScalarHom_fac, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext q.comp_algebraMap)
  · change Spec.map (CommRingCat.ofHom i.toRingHom) ≫
      Spec.map (CommRingCat.ofHom q.toRingHom) ≫ X.isoSpec.inv = _
    rw [← Category.assoc, ← Spec.map_comp]
    have h : CommRingCat.ofHom q.toRingHom ≫ CommRingCat.ofHom i.toRingHom =
        CommRingCat.ofHom g.toRingHom := rfl
    rw [h]
    have hg : Spec.map (CommRingCat.ofHom g.toRingHom) = p.val ≫ X.isoSpec.hom :=
      congrArg Subtype.val (finiteAlgebraSchemePointEquiv.symm_apply_apply
        (finiteFieldSchemeAffinePointEquiv f p))
    rw [hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {k : Type} [Field k] [Algebra k K] [IsAlgClosed Ω]
    (u : Kˣ) (Y : FiniteEtaleOver (multiplicativeLine k))
    (y : (finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)).obj Y)

abbrev completedFibreStructure :
    pullback Y.hom (multiplicativeLinePoint k K u) ⟶ Spec (.of K) := pullback.snd _ _

instance completedFibreStructure_finite : IsFinite (completedFibreStructure u Y) := by
  letI : IsFinite Y.hom := Y.prop.1
  unfold completedFibreStructure
  infer_instance

abbrev completedFibrePoint : FiniteFieldSchemePoints (Ω := Ω) (completedFibreStructure u Y) :=
  finiteEtaleFieldFiberPointEquiv (multiplicativeLinePoint k K u) Y y

/-- The canonical field factor of the finite cover at the completed
point. It supplies the algebraic field map and the two projection
identities used by the geometric inertia calculation. -/
def completedCoverFieldFactor : FieldFactorAtPoint
    (completedFibreStructure u Y) (completedFibrePoint u Y y) :=
  finiteFieldFactor _ _

set_option backward.isDefEq.respectTransparency false in
theorem completedCoverFieldFactor_lift :
    let L := completedCoverFieldFactor u Y y
    Spec.map (CommRingCat.ofHom L.embedding.toRingHom) ≫ L.inclusion ≫
      pullback.fst Y.hom (multiplicativeLinePoint k K u) = y.val := by
  let L := completedCoverFieldFactor u Y y
  change Spec.map (CommRingCat.ofHom L.embedding.toRingHom) ≫ L.inclusion ≫
    pullback.fst Y.hom (multiplicativeLinePoint k K u) = y.val
  rw [← Category.assoc, L.factors]
  exact pullback.lift_fst _ _ _

end Suzuki.GrossMonodromy
