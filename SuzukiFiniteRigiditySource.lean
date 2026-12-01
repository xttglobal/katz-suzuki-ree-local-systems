/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiKatzOriginalAffineEndpoint
import SuzukiInverseKummerOpen
import Ladic.FiberFunctorMonodromyTopology
import Ladic.FiniteEtaleArithmeticQuotientTopology
import Ladic.FiberFunctorIsoTopology
import Ladic.FiberFunctorProfiniteTopology
import Ladic.FiniteEtaleFiberFiniteness

/-! Continuity of every finite Gross competitor on the original affine
line from its equality on the punctured Kummer source. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
local notation "k" => GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
    (P : PublishedSuzukiCover n C.value) (subgroup : ConnectedRegularCoverSubgroup)
    (invariance : FrobeniusFactorEtaleInvariance)
local notation "Dgm" => closureKummerRigidityDiagram n C K subgroup
local notation "y" => closureKummerAffinePoint n C K
local notation "deck" => closureKummerDeck n C K
local notation "gross" => closureGrossQuotient n C P

theorem closureOriginalCompetitor_continuous (normal : NormalOpenFundamentalSurjectivity)
    (γ : kˣ) [TopologicalSpace (G n)] (gA : FiniteEtaleFundamentalGroup y →* G n)
    (hg : gA.comp (Dgm).fillKernel = (gross).comp (deck).ker.subtype) :
    Continuous (gA.comp (closureAffinePowerEquiv n C K invariance γ).symm.toMonoidHom) := by
  let φ := closureAffinePowerEquiv n C K invariance γ
  let p := φ.toMonoidHom.comp (Dgm).fill
  let g := gA.comp φ.symm.toMonoidHom
  have eq : g.comp p = (gross).comp (Dgm).cover := by
    apply MonoidHom.ext
    intro a
    have he := DFunLike.congr_fun hg ((Dgm).identify a)
    change gA ((Dgm).fill ((Dgm).identify.symm ((Dgm).identify a))) = _ at he
    rw [MulEquiv.symm_apply_apply] at he
    change gA (φ.symm (φ ((Dgm).fill a))) = _
    rw [MulEquiv.symm_apply_apply]
    exact he.trans (congrArg (gross) (DFunLike.congr_fun (Dgm).overCover a))
  letI : CompactSpace (FiniteEtaleFundamentalGroup K.point.val) := fiberFunctorAutomorphism_compact _
  letI : T2Space (closureOriginalAffineGroup n C K γ) := fiberFunctorAutomorphism_t2 _
  have hp : Continuous p :=
    (finiteEtaleBaseChangeFundamentalGroupMap_continuous (affineKummerOriginalMap k n γ) y).comp
      (finiteEtaleBaseChangeFundamentalGroupMap_continuous (inverseKummerAffineInclusion k) K.point.val)
  have onto : Function.Surjective p := φ.surjective.comp (inverseKummerFundamental_onto k normal K.point.val)
  apply (hp.isClosedMap.isQuotientMap hp onto).continuous_iff.mpr
  change Continuous (g.comp p)
  rw [eq]
  exact (torsorFiberMonodromy_continuous _ P.Y P.action P.p P.regular).comp
    ((fiberFunctorIso_aut_continuous (eqToIso (congrArg finiteEtaleGeometricFiber K.point.property))).comp
      (finiteEtaleBaseChangeFundamentalGroupMap_continuous (kummerCover k n).hom K.point.val))

end Suzuki.GrossMonodromy
