/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePowerCoverGroups
import ReeFourierGrossTameFill

/-! Physical rigidity of the original affine Fourier stalk, applied after
finite tame Kummer filling. The signed chart comparison is the only local
representation comparison. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module
open Suzuki.GrossMonodromy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {n : ℕ} (hn : 1 ≤ n)
variable (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
variable (hx : x ≫ reeMarkedKummerToFree hn = reeFreeGroupPoint n)
variable (deck : reeFreeGeometricFundamentalGroup n →* reeKummerRoots n)
variable (inj : Function.Injective (reeMarkedKummerFundamentalMap hn x hx))
variable (hsub : (reeMarkedKummerFundamentalMap hn x hx).range = deck.ker)

theorem reeOrbitTameFill_originalAffine
    (tame : FiniteTamePowerFilling) (frob : AffinePowerFundamentalInvariance) :
    ∃ gA : FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x) →* ReeMatrixGroup n,
      gA.comp (reeOriginalFourierFillMap hn x hx deck hsub inj) =
        (reeFreeGeometricMonodromy n).comp deck.ker.subtype := by
  obtain ⟨a, ha⟩ := reeOrbitTameFill hn x hx tame
  let F := reeAffineFrobeniusFundamentalEquiv x frob
  let K := reeMarkedKummerSubgroupEquiv hn x hx deck hsub inj
  refine ⟨a.comp F.symm.toMonoidHom, MonoidHom.ext fun y => ?_⟩
  have hy : (K (K.symm y)).val = y.val := congrArg Subtype.val (K.apply_symm_apply y)
  change a (F.symm (F (finiteEtaleBaseChangeFundamentalGroupMap
    (multiplicativeLineInclusion (LaurentTower.Constants n)) x (K.symm y)))) =
    reeFreeGeometricMonodromy n y.val
  rw [F.symm_apply_apply]
  exact (DFunLike.congr_fun ha (K.symm y)).trans (congrArg (reeFreeGeometricMonodromy n) hy)

section AffineRigidity
variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
variable {V A : Type*} [AddCommGroup V] [Module E V] [AddCommGroup A] [Module E A]

private def repPullback {I G E V W : Type*} [Group I] [Group G] [Field E]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    {r : Representation E G V} {s : Representation E G W}
    (h : I →* G) (e : Representation.Equiv r s) : Representation.Equiv (r.comp h) (s.comp h) :=
  Representation.Equiv.mk e.toLinearEquiv fun i => e.toIntertwiningMap.isIntertwining' (h i)

variable (r : Representation E (reeFreeGeometricFundamentalGroup n) V)
variable (a : Representation E (FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x)) A)
local notation "fill" => reeOriginalFourierFillMap
local notation "gmat" => Ladic.matrixRepresentation

/-- Katz's physical rigidity of the original lisse affine system, for the
finite lisse Gross competitor. The inertia on the affine line is the
pointed restriction of the degree-e Kummer cover at infinity. -/
def OriginalAffineRigidOnReeCover : Prop :=
  ∀ gA : FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x) →* ReeMatrixGroup n,
    gA.comp (fill hn x hx deck hsub inj) = (reeFreeGeometricMonodromy n).comp deck.ker.subtype →
    let j := (fill hn x hx deck hsub inj).comp (reeCoverInertiaUp n deck)
    let s := (gmat (matrixDegreeDRep (E := E) n)).comp gA
    Nonempty (Representation.Equiv (a.comp j) (s.comp j)) → Nonempty (Representation.Equiv a s)

def reeOriginalAffineCompare
    (tame : FiniteTamePowerFilling) (frob : AffinePowerFundamentalInvariance)
    (phase : Representation.Equiv (r.comp deck.ker.subtype) (a.comp (fill hn x hx deck hsub inj)))
    (localMatch : Representation.Equiv (r.comp (reeLaurentInertiaToGlobalFundamentalGroup n))
      ((reeActualGlobalDegreeDLinearRepresentation (E := E) n).comp (reeLaurentInertiaToGlobalFundamentalGroup n)))
    (rigid : OriginalAffineRigidOnReeCover hn x hx deck inj hsub a) :
    Representation.Equiv (r.comp deck.ker.subtype)
      ((reeActualGlobalDegreeDLinearRepresentation (E := E) n).comp deck.ker.subtype) := by
  let j := reeCoverInertiaUp n deck
  let f := fill hn x hx deck hsub inj
  let m := gmat (matrixDegreeDRep (E := E) n)
  let gA := (reeOrbitTameFill_originalAffine hn x hx deck inj hsub tame frob).choose
  let s := m.comp gA
  have hg := (reeOrbitTameFill_originalAffine hn x hx deck inj hsub tame frob).choose_spec
  have ht : s.comp f = (reeActualGlobalDegreeDLinearRepresentation (E := E) n).comp deck.ker.subtype :=
    MonoidHom.ext fun y => congrArg m (DFunLike.congr_fun hg y)
  have localEq : Nonempty (Representation.Equiv (a.comp (f.comp j)) (s.comp (f.comp j))) := by
    rw [← MonoidHom.comp_assoc, ← MonoidHom.comp_assoc, ht]
    exact ⟨(repPullback j phase).symm.trans
      (repPullback (deck.comp (reeLaurentInertiaToGlobalFundamentalGroup n)).ker.subtype localMatch)⟩
  let global := (rigid gA hg localEq).some
  rw [← ht]
  exact phase.trans (repPullback f global)

end AffineRigidity

end Ree.RationalEquationField
