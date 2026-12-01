/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualFiniteFreeAffineUnitSheafNorm
import Ladic.ActualFiniteFreeSpecBasicNormBaseDegree
import Mathlib.Topology.Sheaves.Abelian

/-! The affine unit sheaf norm composed with original geometric
structural pullback is multiplication by the original free rank. The
identity is verified on every principal section ring and then extended
to the whole sheaf using the basis. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable [Module.Free R S] [Module.Finite R S]

def actualFiniteFreeAffineUnitBaseChange :
    ringUnitsSheaf (Spec (CommRingCat.of R)).sheaf ⟶
      actualFiniteFreeAffineUnitPushforward R S :=
  ⟨Functor.whiskerRight (actualFiniteFreeAffineProjection R S).c ringUnitsAdditiveFunctor⟩

theorem actualFiniteFreeAffineUnitNorm_base_basicOpen (r : R)
    (z : (actualFiniteFreeSpecBaseSections R r)ˣ) :
    (actualFiniteFreeAffineUnitSheafNorm R S).hom.app (op (PrimeSpectrum.basicOpen r))
        ((actualFiniteFreeAffineUnitBaseChange R S).hom.app
          (op (PrimeSpectrum.basicOpen r)) (Additive.ofMul z)) =
      Module.finrank R S • Additive.ofMul z := by
  rw [actualFiniteFreeAffineUnitSheafNorm_basicOpen]
  change Additive.ofMul (actualFiniteFreeSpecBasicUnitNorm R S r
      (Units.map (actualFiniteFreeSpecBasicCoefficientMap R S r).toMonoidHom z)) =
    Module.finrank R S • Additive.ofMul z
  rw [actualFiniteFreeSpecBasicUnitNorm_base]
  rfl

theorem actualFiniteFreeAffineUnitNorm_base :
    actualFiniteFreeAffineUnitBaseChange R S ≫ actualFiniteFreeAffineUnitSheafNorm R S =
      Module.finrank R S • 𝟙 (ringUnitsSheaf (Spec (CommRingCat.of R)).sheaf) := by
  apply Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext
    (ringUnitsSheaf (Spec (CommRingCat.of R)).sheaf).obj
    (ringUnitsSheaf (Spec (CommRingCat.of R)).sheaf)
    PrimeSpectrum.isBasis_basic_opens
  intro r
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  change (actualFiniteFreeAffineUnitSheafNorm R S).hom.app (op (PrimeSpectrum.basicOpen r))
      ((actualFiniteFreeAffineUnitBaseChange R S).hom.app
        (op (PrimeSpectrum.basicOpen r)) z) = Module.finrank R S • z
  exact actualFiniteFreeAffineUnitNorm_base_basicOpen R S r z.toMul

end Ladic
