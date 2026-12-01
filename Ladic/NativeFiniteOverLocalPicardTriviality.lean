/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeAffineGCDPicardTriviality
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! Line modules and native geometric lines over a finite algebra above
a local base are trivial. The semilocality is proved from the finite
prime fiber and integral contraction of maximal ideals. This supplies
the line-frame triviality at base localizations needed for direct-image
norm torsors. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u v
variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [hAlg : Algebra R S]
  [hLocal : IsLocalRing R] [hFinite : Module.Finite R S]
include R hAlg hLocal hFinite

theorem finiteOverLocal_finiteMaximalSpectrum : Finite (MaximalSpectrum S) := by
  let P : PrimeSpectrum R := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  let F : Set (PrimeSpectrum S) := PrimeSpectrum.comap (algebraMap R S) ⁻¹' {P}
  have hf : F.Finite := Algebra.QuasiFinite.finite_comap_preimage_singleton P
  letI : Finite F := hf.to_subtype
  let f : MaximalSpectrum S → F := fun Q =>
    ⟨Q.toPrimeSpectrum, by
      change PrimeSpectrum.comap (algebraMap R S) Q.toPrimeSpectrum = P
      apply PrimeSpectrum.ext
      exact IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) Q.asIdeal)⟩
  exact Finite.of_injective f (fun Q Q' h =>
    MaximalSpectrum.toPrimeSpectrum_injective (congrArg Subtype.val h))

def finiteOverLocal_invertibleEquiv
    (M : Type*) [AddCommGroup M] [Module S M] [Module.Invertible S M] : M ≃ₗ[S] S := by
  letI := finiteOverLocal_finiteMaximalSpectrum R S
  exact (Module.Invertible.free_iff_linearEquiv.mp (inferInstance : Module.Free S M)).some

theorem finiteOverLocal_nativeGeometricPicard_subsingleton :
    Subsingleton (NativeGeometricPicard (Spec (CommRingCat.of S))) := by
  letI := finiteOverLocal_finiteMaximalSpectrum R S
  exact nativeAffineGeometricPicard_subsingleton_of_ringPicard_subsingleton S

theorem finiteOverLocal_nativeGeometricLine_trivial
    (L : NativeGeometricLine (Spec (CommRingCat.of S))) :
    Nonempty (L.val ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf) := by
  letI := finiteOverLocal_finiteMaximalSpectrum R S
  exact nativeAffineGeometricLine_trivial_of_ringPicard_subsingleton S L

end Ladic
