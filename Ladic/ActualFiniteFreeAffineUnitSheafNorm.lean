/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualFiniteFreeSpecBasicNormNaturality
import Ladic.KummerSheafStructure
import Mathlib.Topology.Sheaves.Functors

/-! A norm from the pushforward unit sheaf of an affine finite free
algebra. It is uniquely extended from the determinant norms on every
original principal section ring, whose restriction squares were proved. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable [Module.Free R S] [Module.Finite R S]

def actualFiniteFreeAffineProjection :
    Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

def actualFiniteFreeAffineUnitPushforward :
    TopCat.Sheaf Ab.{u} (Spec (CommRingCat.of R)) :=
  (TopCat.Sheaf.pushforward Ab.{u} (actualFiniteFreeAffineProjection R S).base).obj
    (ringUnitsSheaf (Spec (CommRingCat.of S)).sheaf)

def actualFiniteFreeAffineUnitNormBasis :
    (inducedFunctor (@PrimeSpectrum.basicOpen R _)).op ⋙
        (actualFiniteFreeAffineUnitPushforward R S).obj ⟶
      (inducedFunctor (@PrimeSpectrum.basicOpen R _)).op ⋙
        (ringUnitsSheaf (Spec (CommRingCat.of R)).sheaf).obj where
  app r := AddCommGrpCat.ofHom (actualFiniteFreeSpecBasicUnitNorm R S r.unop).toAdditive
  naturality {r q} f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    change Additive.ofMul
      (actualFiniteFreeSpecBasicUnitNorm R S q.unop
        (Units.map (actualAffineStructuralRestriction S _ _
          (actualFiniteFreeSpecBasicSourceOpen_le R S f.unop.hom.le)).toMonoidHom z.toMul)) =
      Additive.ofMul (Units.map (actualAffineStructuralRestriction R _ _ f.unop.hom.le).toMonoidHom
        (actualFiniteFreeSpecBasicUnitNorm R S r.unop z.toMul))
    exact congrArg Additive.ofMul
      (actualFiniteFreeSpecBasicUnitNorm_naturality R S r.unop q.unop f.unop.hom.le z.toMul)

def actualFiniteFreeAffineUnitSheafNorm :
    actualFiniteFreeAffineUnitPushforward R S ⟶
      ringUnitsSheaf (Spec (CommRingCat.of R)).sheaf where
  hom := TopCat.Sheaf.restrictHomEquivHom
    (actualFiniteFreeAffineUnitPushforward R S).obj
    (ringUnitsSheaf (Spec (CommRingCat.of R)).sheaf)
    PrimeSpectrum.isBasis_basic_opens (actualFiniteFreeAffineUnitNormBasis R S)

theorem actualFiniteFreeAffineUnitSheafNorm_basicOpen (r : R) :
    (actualFiniteFreeAffineUnitSheafNorm R S).hom.app (op (PrimeSpectrum.basicOpen r)) =
      AddCommGrpCat.ofHom (actualFiniteFreeSpecBasicUnitNorm R S r).toAdditive :=
  TopCat.Sheaf.extend_hom_app
    (actualFiniteFreeAffineUnitPushforward R S).obj
    (ringUnitsSheaf (Spec (CommRingCat.of R)).sheaf)
    PrimeSpectrum.isBasis_basic_opens (actualFiniteFreeAffineUnitNormBasis R S) r

end Ladic
