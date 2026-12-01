/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualFiniteFreeSpecBasicUnitNorm
import Ladic.ActualDualNumberSpecBasicOpenNaturality

/-! Determinant norms on all affine principal-open section rings commute
with every structure-sheaf restriction between them. Localization
multiplicative extensionality reduces the statement to original
constants. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable [Module.Free R S] [Module.Finite R S]

def actualFiniteFreeSpecBasicNormMonoidHom (r : R) :
    actualFiniteFreeSpecSourceSections R S r →*
      actualFiniteFreeSpecBaseSections R r := by
  letI := actualFiniteFreeSpecBasicAlgebra R S r
  exact Algebra.norm (actualFiniteFreeSpecBaseSections R r)

theorem actualFiniteFreeSpecBasicNormMonoidHom_generator (r : R) (z : S) :
    actualFiniteFreeSpecBasicNormMonoidHom R S r
        (algebraMap S (actualFiniteFreeSpecSourceSections R S r) z) =
      algebraMap R (actualFiniteFreeSpecBaseSections R r) (Algebra.norm R z) := by
  letI := actualFiniteFreeSpecBasicAlgebra R S r
  exact actualFiniteFreeSpecBasicNorm_generator R S r z

omit [Module.Free R S] [Module.Finite R S] in
theorem actualFiniteFreeSpecBasicSourceOpen_le {r q : R}
    (h : PrimeSpectrum.basicOpen q ≤ PrimeSpectrum.basicOpen r) :
    PrimeSpectrum.basicOpen (algebraMap R S q) ≤
      PrimeSpectrum.basicOpen (algebraMap R S r) :=
  Opens.comap_mono
    ⟨PrimeSpectrum.comap (algebraMap R S), PrimeSpectrum.continuous_comap (algebraMap R S)⟩ h

theorem actualFiniteFreeSpecBasicNormMonoidHom_naturality (r q : R)
    (h : PrimeSpectrum.basicOpen q ≤ PrimeSpectrum.basicOpen r) :
    (actualFiniteFreeSpecBasicNormMonoidHom R S q).comp
        (actualAffineStructuralRestriction S
          (PrimeSpectrum.basicOpen (algebraMap R S r))
          (PrimeSpectrum.basicOpen (algebraMap R S q))
          (actualFiniteFreeSpecBasicSourceOpen_le R S h)).toMonoidHom =
      (actualAffineStructuralRestriction R
        (PrimeSpectrum.basicOpen r) (PrimeSpectrum.basicOpen q) h).toMonoidHom.comp
          (actualFiniteFreeSpecBasicNormMonoidHom R S r) := by
  apply IsLocalization.monoidHom_ext (Submonoid.powers (algebraMap R S r))
  apply MonoidHom.ext
  intro z
  change actualFiniteFreeSpecBasicNormMonoidHom R S q
      (actualAffineStructuralRestriction S _ _ _
        (algebraMap S (actualFiniteFreeSpecSourceSections R S r) z)) =
    actualAffineStructuralRestriction R _ _ h
      (actualFiniteFreeSpecBasicNormMonoidHom R S r
        (algebraMap S (actualFiniteFreeSpecSourceSections R S r) z))
  rw [actualAffineStructuralRestriction_generators,
    actualFiniteFreeSpecBasicNormMonoidHom_generator,
    actualFiniteFreeSpecBasicNormMonoidHom_generator,
    actualAffineStructuralRestriction_generators]

theorem actualFiniteFreeSpecBasicUnitNorm_naturality (r q : R)
    (h : PrimeSpectrum.basicOpen q ≤ PrimeSpectrum.basicOpen r)
    (z : (actualFiniteFreeSpecSourceSections R S r)ˣ) :
    actualFiniteFreeSpecBasicUnitNorm R S q
        (Units.map (actualAffineStructuralRestriction S
          (PrimeSpectrum.basicOpen (algebraMap R S r))
          (PrimeSpectrum.basicOpen (algebraMap R S q))
          (actualFiniteFreeSpecBasicSourceOpen_le R S h)).toMonoidHom z) =
      Units.map (actualAffineStructuralRestriction R
        (PrimeSpectrum.basicOpen r) (PrimeSpectrum.basicOpen q) h).toMonoidHom
          (actualFiniteFreeSpecBasicUnitNorm R S r z) := by
  apply Units.ext
  exact congrArg (fun F => F z.val)
    (actualFiniteFreeSpecBasicNormMonoidHom_naturality R S r q h)

end Ladic
