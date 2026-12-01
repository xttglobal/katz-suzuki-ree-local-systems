/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeKatzOriginalAffineEndpoint
import Ree.ActualFreeTorsorContinuousMonodromy
import Ladic.FiniteEtaleArithmeticQuotientTopology
import Ladic.FiberFunctorProfiniteTopology
import Ladic.FiniteEtaleFiberFiniteness

/-! The competitor in the one-puncture comparison is a continuous finite
quotient, onto the Ree group, in its irreducible degree-D
representation. These properties follow from its specified restriction
along the Kummer cover and the open affine fundamental group quotient. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 1≤n) (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
variable (hx : x ≫ reeMarkedKummerToFree hn=reeFreeGroupPoint n)
variable (deck : reeFreeGeometricFundamentalGroup n →* reeKummerRoots n)
variable (inj : Function.Injective (reeMarkedKummerFundamentalMap hn x hx))
variable (hsub : (reeMarkedKummerFundamentalMap hn x hx).range=deck.ker)
local notation "fill" => reeOriginalFourierFillMap hn x hx deck hsub inj
local notation "Γ" => FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x)
variable (gA : FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x) →* ReeMatrixGroup n)
variable (hg : gA.comp (reeOriginalFourierFillMap hn x hx deck hsub inj)=(reeFreeGeometricMonodromy n).comp deck.ker.subtype)
include hg

theorem reeRigidCompetitor_onto : Function.Surjective gA := by
  intro g
  obtain ⟨v,hv⟩ := grossMonodromyUpstairs_surjective n hn deck g
  exact ⟨fill v,(DFunLike.congr_fun hg v).trans hv⟩

theorem reeRigidCompetitor_continuous [TopologicalSpace (ReeMatrixGroup n)]
    (frob : AffinePowerFundamentalInvariance) (openSurj : AffineOpenFundamentalSurjectivity) : Continuous gA := by
  let j := reeOriginalFourierFundamentalMap x
  let K := reeMarkedKummerSubgroupEquiv hn x hx deck hsub inj
  have eq : gA.comp j=(reeFreeGeometricMonodromy n).comp (reeMarkedKummerFundamentalMap hn x hx) := by
    apply MonoidHom.ext
    intro s
    have he := DFunLike.congr_fun hg (K s)
    change gA (j (K.symm (K s)))=reeFreeGeometricMonodromy n (reeMarkedKummerFundamentalMap hn x hx s) at he
    rw [K.symm_apply_apply] at he
    exact he
  letI : CompactSpace (FiniteEtaleFundamentalGroup x) := fiberFunctorAutomorphism_compact (finiteEtaleGeometricFiber x)
  letI : T2Space Γ := fiberFunctorAutomorphism_t2 _
  have hj : Continuous j := (finiteEtaleBaseChangeFundamentalGroupMap_continuous (reeAffineFourierFrobenius n)
    (x ≫ multiplicativeLineInclusion (LaurentTower.Constants n))).comp
    (finiteEtaleBaseChangeFundamentalGroupMap_continuous (multiplicativeLineInclusion (LaurentTower.Constants n)) x)
  have qmap := hj.isClosedMap.isQuotientMap hj (reeOriginalFourierFundamentalMap_onto x frob openSurj)
  apply qmap.continuous_iff.mpr
  change Continuous (gA.comp j)
  rw [eq]
  exact (reeFreeGeometricMonodromy_continuous n).comp
    ((fiberFunctorIso_aut_continuous (eqToIso (congrArg finiteEtaleGeometricFiber hx))).comp
      (finiteEtaleBaseChangeFundamentalGroupMap_continuous (reeMarkedKummerToFree hn) x))

open Suzuki
local instance (i : ℕ) : Fintype (ReeField i) := Fintype.ofFinite _

theorem reeRigidCompetitor_irreducible {E : Type} [Field E] [CharZero E] [IsAlgClosed E] :
    IsIrreducibleMatrixRep ((matrixDegreeDRep (E := E) n).comp gA) := by
  intro W hW
  apply matrixDegreeDRep_isIrreducible (E := E) n hn W
  intro g v hv
  obtain ⟨s,rfl⟩ := reeRigidCompetitor_onto hn x hx deck inj hsub gA hg g
  exact hW s v hv

end Ree.RationalEquationField
