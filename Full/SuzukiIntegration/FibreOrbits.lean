/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneEmbeddingOrbitsSource
import SuzukiGrossMonodromyRamification
import SuzukiGrossPlaneFibreOrbitsSource
import Full.SuzukiIntegration.EmbeddingOrbits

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

end LaurentPoint

theorem closureCompleteFibreOrbits_free (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
    (u : (LaurentSeries GeometricConstants)ˣ) :
    CompleteFibreInertiaOrbits (k := GeometricConstants) u C.value :=
  completeFibreOrbitsOfEmbeddings u C.value (closure_embedding_orbits_free n C)

end Suzuki.GrossPlane

/-! Generated copy for `Full/SuzukiIntegration`: the declarations above are those of `SuzukiGrossPlaneFibreOrbitsSource.lean` with `CompleteValuationTheory` / `IsometricAutomorphismExtension` removed and the `_free` replacements threaded through (suffix `_free`). -/
