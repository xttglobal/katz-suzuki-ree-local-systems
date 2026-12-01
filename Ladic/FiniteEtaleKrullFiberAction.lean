/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KrullFiniteAlgebraPointAction
public import Ladic.FiniteEtaleGeometricFiber
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! Translate finite-algebra Krull continuity to field-valued scheme
points. This affine comparison uses the fully faithful Spec functor,
including the original scalar maps, rather than a surrogate finite set. The
extension to every finite-etale fiber requires its affine base-change
comparison and is a further step. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable {K Ω A : Type u} [Field K] [Field Ω] [CommRing A]
  [Algebra K Ω] [Algebra K A]
set_option backward.isDefEq.respectTransparency false

abbrev FiniteAlgebraSchemePoints :=
  {p : Spec (.of Ω) ⟶ Spec (.of A) //
    p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) =
      Spec.map (CommRingCat.ofHom (algebraMap K Ω))}

def finiteAlgebraSchemePointAlgHom (p : FiniteAlgebraSchemePoints (K := K) (Ω := Ω) (A := A)) :
    A →ₐ[K] Ω where
  toRingHom := (Spec.preimage p.val).hom
  commutes' k := by
    have h := congrArg Spec.preimage p.property
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at h
    exact congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of Ω => f k) h

def finiteAlgebraSchemePointEquiv :
    FiniteAlgebraSchemePoints (K := K) (Ω := Ω) (A := A) ≃ (A →ₐ[K] Ω) where
  toFun := finiteAlgebraSchemePointAlgHom
  invFun f := ⟨Spec.map (CommRingCat.ofHom f.toRingHom), by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact f.comp_algebraMap⟩
  left_inv p := by
    apply Subtype.ext
    exact Spec.map_preimage p.val
  right_inv f := by
    apply AlgHom.ext
    intro a
    exact congrArg (fun g : CommRingCat.of A ⟶ CommRingCat.of Ω => g a)
      (Spec.preimage_map (CommRingCat.ofHom f.toRingHom))

def finiteAlgebraKrullSchemePointAction (σ : Ω ≃ₐ[K] Ω)
    (p : FiniteAlgebraSchemePoints (K := K) (Ω := Ω) (A := A)) :
    FiniteAlgebraSchemePoints (K := K) (Ω := Ω) (A := A) :=
  finiteAlgebraSchemePointEquiv.symm
    (krullAlgebraPointAction σ (finiteAlgebraSchemePointEquiv p))

theorem finiteAlgebraKrullSchemePointAction_val (σ : Ω ≃ₐ[K] Ω)
    (p : FiniteAlgebraSchemePoints (K := K) (Ω := Ω) (A := A)) :
    (finiteAlgebraKrullSchemePointAction σ p).val =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ p.val := by
  change Spec.map (CommRingCat.ofHom
      (σ.toAlgHom.comp (finiteAlgebraSchemePointAlgHom p)).toRingHom) = _
  rw [show CommRingCat.ofHom (σ.toAlgHom.comp (finiteAlgebraSchemePointAlgHom p)).toRingHom =
      Spec.preimage p.val ≫ CommRingCat.ofHom σ.toRingHom from rfl]
  rw [Spec.map_comp, Spec.map_preimage]

theorem finiteAlgebraKrullSchemePointAction_continuous [Algebra.IsIntegral K Ω]
    [Module.Finite K A]
    (p : FiniteAlgebraSchemePoints (K := K) (Ω := Ω) (A := A)) :
    @Continuous (Ω ≃ₐ[K] Ω) (FiniteAlgebraSchemePoints (K := K) (Ω := Ω) (A := A))
      inferInstance ⊥ (fun σ => finiteAlgebraKrullSchemePointAction σ p) := by
  letI : TopologicalSpace (A →ₐ[K] Ω) := ⊥
  letI : DiscreteTopology (A →ₐ[K] Ω) := ⟨rfl⟩
  letI : TopologicalSpace (FiniteAlgebraSchemePoints (K := K) (Ω := Ω) (A := A)) := ⊥
  exact continuous_of_discreteTopology.comp
    (krullFiniteAlgebraPointAction_continuous (finiteAlgebraSchemePointEquiv p))

end Ladic
