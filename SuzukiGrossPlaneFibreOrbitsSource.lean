/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneEmbeddingOrbitsSource
import SuzukiGrossMonodromyRamification

/-! Components and inertia orbits agree for every finite étale torus
cover on every Laurent chart in the given completed algebraic closure.
The only valued-field inputs are the underlying valuation theory and
extension of isometric field automorphisms. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  GrossMonodromy Suzuki.ChartInertia Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

section FiniteScheme
variable {F Ω A : Type} [Field F] [Field Ω] [Algebra F Ω] [CommRing A] [Algebra F A]
    {X : Scheme} (f : X ⟶ Spec (.of F))
    (d : X ≅ Spec (.of A)) (hd : d.inv ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F A)))

private theorem affinePoints_action (p : A →ₐ[F] Ω) (g : Ω ≃ₐ[F] Ω) :
    (affineFiberPointsEquiv f d hd (g.toAlgHom.comp p)).val =
      (krullFieldSpecIso g).hom ≫ (affineFiberPointsEquiv f d hd p).val := by
  change Spec.map (CommRingCat.ofHom (g.toAlgHom.comp p).toRingHom) ≫ d.inv =
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom p.toRingHom) ≫ d.inv
  rw [←Category.assoc,←Spec.map_comp]
  rfl

theorem finiteSchemeRangeOrbits [IsFinite f] (H : Subgroup (Ω ≃ₐ[F] Ω)) (transitive : FiniteEmbeddingOrbits H)
    (p q : FiniteFieldSchemePoints (Ω := Ω) f) : Set.range p.val = Set.range q.val ↔
      ∃ g : H, (krullFieldSpecIso g.val).hom ≫ p.val = q.val := by
  letI : IsAffine X := isAffine_of_isAffineHom f
  let A := Γ(X,⊤)
  letI : Algebra F A := finiteFieldSchemeAlgebra f
  have hf : (finiteFieldSchemeScalarHom f).Finite := by
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (finiteFieldSchemeScalarHom f))).mp
    rw [finiteFieldSchemeScalarHom_fac]
    infer_instance
  letI : Module.Finite F A := hf
  let d := X.isoSpec
  have hd : d.inv ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F A)) := (finiteFieldSchemeScalarHom_fac f).symm
  let E := affineFiberPointsEquiv (Ω := Ω) f d hd
  obtain ⟨i,rfl⟩ := E.surjective p
  obtain ⟨j,rfl⟩ := E.surjective q
  rw [affineFiberPoints_range,finite_algebra_orbits H transitive]
  apply exists_congr
  intro g
  rw [←affinePoints_action f d hd i g.val]
  exact ⟨fun h => congrArg (fun z => (E z).val) h,fun h => E.injective (Subtype.ext h)⟩
end FiniteScheme

section LaurentPoint
variable {k F Ω : Type} [Field k] [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra k F] [Algebra F Ω]
    (u : Fˣ) (Y : FiniteEtaleOver (multiplicativeLine k))
    (p q : (finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)).obj Y)

private theorem native_point_val (g : Ω ≃ₐ[F] Ω) :
    ((nativeInertia (k := k) u g).hom.app Y p).val = (krullFieldSpecIso g).hom ≫ p.val := by
  have hbase : (krullFieldSpecIso g).hom ≫ descendedPoint (k := k) (Ω := Ω) u = descendedPoint (k := k) (Ω := Ω) u := by
    change _ ≫ Spec.map _ ≫ _ = _; rw [←Category.assoc,krullFieldSpecIso_base]
  have he : nativeInertia (k := k) u g = finiteEtaleFiberPrecompose _ (krullFieldSpecIso g) hbase :=
    finiteEtaleBaseChangeFundamentalGroupMap_precompose _ _ _ (krullFieldSpecIso_base g)
  rw [he]; rfl

private theorem completed_action_iff (g : Ω ≃ₐ[F] Ω) :
    (krullFieldSpecIso g).hom ≫ (completedFibrePoint u Y p).val = (completedFibrePoint u Y q).val ↔
      (nativeInertia (k := k) u g).hom.app Y p = q := by
  constructor
  · intro h
    apply Subtype.ext
    rw [native_point_val]
    have hf := congrArg (· ≫ pullback.fst Y.hom (multiplicativeLinePoint k F u)) h
    simpa [completedFibrePoint,finiteEtaleFieldFiberPointEquiv] using hf
  · intro h
    have hv := (native_point_val u Y p g).symm.trans (congrArg Subtype.val h)
    apply pullback.hom_ext
    · simpa [completedFibrePoint,finiteEtaleFieldFiberPointEquiv] using hv
    · change ((krullFieldSpecIso g).hom ≫ pullback.lift _ _ _) ≫ _ = pullback.lift _ _ _ ≫ _
      rw [Category.assoc,pullback.lift_snd,pullback.lift_snd,krullFieldSpecIso_base]

theorem completeFibreOrbitsOfEmbeddings (v : Valuation Ω NNReal)
    (transitive : FiniteEmbeddingOrbits (preserving (B := F) v)) : CompleteFibreInertiaOrbits (k := k) u v := by
  intro Z p₁ p₂
  exact (finiteSchemeRangeOrbits (completedFibreStructure u Z) _ transitive
    (completedFibrePoint u Z p₁) (completedFibrePoint u Z p₂)).trans
    (exists_congr fun g => completed_action_iff u Z p₁ p₂ g.val)
end LaurentPoint

theorem closureCompleteFibreOrbits (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
    (valued : CompleteValuationTheory) (extend : IsometricAutomorphismExtension)
    (u : (LaurentSeries GeometricConstants)ˣ) :
    CompleteFibreInertiaOrbits (k := GeometricConstants) u C.value :=
  completeFibreOrbitsOfEmbeddings u C.value (closure_embedding_orbits n C valued extend)

end Suzuki.GrossPlane
