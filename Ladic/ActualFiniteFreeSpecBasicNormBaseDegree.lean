/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualFiniteFreeSpecBasicNormNaturality

/-! On every principal section ring, the determinant norm of the
structural pullback of a base section is its power by the original
finite free rank. This is proved on every section via localization,
without a base-degree hypothesis. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable [Module.Free R S] [Module.Finite R S] (r : R)

theorem actualFiniteFreeSpecBasicNorm_base :
    (actualFiniteFreeSpecBasicNormMonoidHom R S r).comp
        (actualFiniteFreeSpecBasicCoefficientMap R S r).toMonoidHom =
      powMonoidHom (Module.finrank R S) := by
  apply IsLocalization.monoidHom_ext (Submonoid.powers r)
  apply MonoidHom.ext
  intro z
  change actualFiniteFreeSpecBasicNormMonoidHom R S r
      (actualFiniteFreeSpecBasicCoefficientMap R S r
        (algebraMap R (actualFiniteFreeSpecBaseSections R r) z)) =
    (algebraMap R (actualFiniteFreeSpecBaseSections R r) z) ^ Module.finrank R S
  have hc := RingHom.congr_fun (actualFiniteFreeSpecBasicCoefficientMap_comp R S r) z
  change actualFiniteFreeSpecBasicCoefficientMap R S r
      (algebraMap R (actualFiniteFreeSpecBaseSections R r) z) =
    algebraMap S (actualFiniteFreeSpecSourceSections R S r) (algebraMap R S z) at hc
  rw [hc, actualFiniteFreeSpecBasicNormMonoidHom_generator, Algebra.norm_algebraMap, map_pow]

theorem actualFiniteFreeSpecBasicUnitNorm_base
    (z : (actualFiniteFreeSpecBaseSections R r)ˣ) :
    actualFiniteFreeSpecBasicUnitNorm R S r
        (Units.map (actualFiniteFreeSpecBasicCoefficientMap R S r).toMonoidHom z) =
      z ^ Module.finrank R S := by
  apply Units.ext
  exact congrArg (fun F => F z.val) (actualFiniteFreeSpecBasicNorm_base R S r)

end Ladic
