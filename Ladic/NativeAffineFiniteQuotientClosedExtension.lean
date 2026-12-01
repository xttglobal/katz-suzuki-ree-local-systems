/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Ladic.IdealSheafSupportStalk
import Ladic.OpenIdealSheafGluing

/-! A finite affine zero scheme in an open chart of a separated scheme
over a field is already closed in the whole scheme. Its kernel ideal
extends the affine kernel ideal and is the unit ideal at every point
outside that chart. This uses the finite/proper morphisms, not a support
or divisor surrogate. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {X : Scheme} (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
variable (g : X ⟶ Spec (CommRingCat.of K)) [IsSeparated g]
variable (hj : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K R)))
variable (I : Ideal R) [hfinite : Module.Finite K (R ⧸ I)]

def nativeAffineFiniteQuotientInclusion : Spec (CommRingCat.of (R ⧸ I)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ j

include g hj hfinite

theorem nativeAffineFiniteQuotientInclusion_isProper :
    IsProper (nativeAffineFiniteQuotientInclusion j I) := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let s := Spec.map (CommRingCat.ofHom (algebraMap K (R ⧸ I)))
  have hs : IsFinite s := by
    rw [IsFinite.SpecMap_iff]
    change (algebraMap K (R ⧸ I)).Finite
    exact RingHom.finite_algebraMap.mpr hfinite
  letI := hs
  have he : (q ≫ j) ≫ g = s := by
    rw [Category.assoc, hj, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (algebraMap K R) ≫
      CommRingCat.ofHom (Ideal.Quotient.mk I)) =
        Spec.map (CommRingCat.ofHom (algebraMap K (R ⧸ I)))
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun _ => rfl)))
  letI : IsProper ((q ≫ j) ≫ g) := by
    rw [he]
    infer_instance
  exact IsProper.of_comp (q ≫ j) g

theorem nativeAffineFiniteQuotientInclusion_isClosedImmersion :
    IsClosedImmersion (nativeAffineFiniteQuotientInclusion j I) := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  letI : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  letI := nativeAffineFiniteQuotientInclusion_isProper j g hj I
  letI : IsPreimmersion (nativeAffineFiniteQuotientInclusion j I) := by
    change IsPreimmersion (q ≫ j)
    infer_instance
  apply IsClosedImmersion.of_isPreimmersion
  exact (nativeAffineFiniteQuotientInclusion j I).isClosedMap.isClosed_range

theorem nativeAffineFiniteQuotient_kernel_support :
    ((nativeAffineFiniteQuotientInclusion j I).ker.support : Set X) =
      Set.range (nativeAffineFiniteQuotientInclusion j I) := by
  letI := nativeAffineFiniteQuotientInclusion_isProper j g hj I
  rw [Scheme.Hom.support_ker]
  exact (nativeAffineFiniteQuotientInclusion j I).isClosedMap.isClosed_range.closure_eq

theorem nativeAffineFiniteQuotient_kernel_stalk_top (x : X) (hx : x ∉ Set.range j) :
    idealSheafStalk (nativeAffineFiniteQuotientInclusion j I).ker x = ⊤ := by
  by_contra h
  have hp := (idealSheaf_support_iff_stalk_ne_top _ x).mpr h
  change x ∈ ((nativeAffineFiniteQuotientInclusion j I).ker.support : Set X) at hp
  rw [nativeAffineFiniteQuotient_kernel_support j g hj I] at hp
  obtain ⟨y, hy⟩ := hp
  exact hx ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) y, hy⟩

end Ladic
