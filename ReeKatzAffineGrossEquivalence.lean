/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeKatzOriginalAffineEndpoint

/-! Compare the affine geometric representations themselves. The finite
homomorphism in the conclusion restricts to the Gross Kummer cover in the
orbit coordinate on the equation curve. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module
open Suzuki.GrossMonodromy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private def restrictEquiv {E G H V W : Type*} [Field E] [Group G] [Group H]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    {r : Representation E G V} {s : Representation E G W} (e : r.Equiv s) (p : H →* G) :
    Representation.Equiv (r.comp p) (s.comp p) :=
  Representation.Equiv.mk e.toLinearEquiv fun g => e.toIntertwiningMap.isIntertwining' (p g)

private theorem compareFilled {n : ℕ} (hn : 1 ≤ n)
    (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
    (hx : x ≫ reeMarkedKummerToFree hn = reeFreeGroupPoint n)
    (d : reeFreeGeometricFundamentalGroup n →* reeKummerRoots n)
    (inj : Function.Injective (reeMarkedKummerFundamentalMap hn x hx))
    (hsub : (reeMarkedKummerFundamentalMap hn x hx).range = d.ker)
    {T : Type} {V W : Type*} [Field T] [CharZero T] [IsAlgClosed T]
    [AddCommGroup V] [Module T V] [AddCommGroup W] [Module T W]
    (r : Representation T (reeFreeGeometricFundamentalGroup n) V)
    (a : Representation T (FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x)) W)
    (tame : FiniteTamePowerFilling) (frob : AffinePowerFundamentalInvariance)
    (phaseK : Representation.Equiv (r.comp d.ker.subtype)
      (a.comp (reeOriginalFourierFillMap hn x hx d hsub inj)))
    (localMatch : Representation.Equiv (r.comp (reeLaurentInertiaToGlobalFundamentalGroup n))
      ((reeActualGlobalDegreeDLinearRepresentation (E := T) n).comp (reeLaurentInertiaToGlobalFundamentalGroup n)))
    (rigid : OriginalAffineRigidOnReeCover hn x hx d inj hsub a) :
    ∃ g : FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x) →* ReeMatrixGroup n,
      g.comp (reeOriginalFourierFundamentalMap x) =
        (reeFreeGeometricMonodromy n).comp (reeMarkedKummerFundamentalMap hn x hx) ∧
      Nonempty (Representation.Equiv a ((matrixRepresentation (matrixDegreeDRep (E := T) n)).comp g)) := by
  let f := reeOriginalFourierFillMap hn x hx d hsub inj
  let j := reeCoverInertiaUp n d
  let K := reeMarkedKummerSubgroupEquiv hn x hx d hsub inj
  obtain ⟨g, hg⟩ := reeOrbitTameFill_originalAffine hn x hx d inj hsub tame frob
  let rep := matrixRepresentation (matrixDegreeDRep (E := T) n)
  let s := rep.comp g
  have hs : s.comp f = (reeActualGlobalDegreeDLinearRepresentation (E := T) n).comp d.ker.subtype :=
    MonoidHom.ext fun y => congrArg rep (DFunLike.congr_fun hg y)
  refine ⟨g, MonoidHom.ext (fun y => ?_), rigid g hg ?_⟩
  · have e := DFunLike.congr_fun hg (K y)
    change g (reeOriginalFourierFundamentalMap x (K.symm (K y))) =
      reeFreeGeometricMonodromy n (reeMarkedKummerFundamentalMap hn x hx y) at e
    change g (reeOriginalFourierFundamentalMap x y) =
      reeFreeGeometricMonodromy n (reeMarkedKummerFundamentalMap hn x hx y)
    rw [K.symm_apply_apply] at e
    exact e
  · change Nonempty (Representation.Equiv (a.comp (f.comp j)) (s.comp (f.comp j)))
    rw [← MonoidHom.comp_assoc, ← MonoidHom.comp_assoc, hs]
    exact ⟨(restrictEquiv phaseK j).symm.trans
      (restrictEquiv localMatch (d.comp (reeLaurentInertiaToGlobalFundamentalGroup n)).ker.subtype)⟩

private theorem compareAffineRepresentations {n : ℕ} (hn : 1 ≤ n)
    (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
    (hx : x ≫ reeMarkedKummerToFree hn = reeFreeGroupPoint n)
    {T : Type} [Field T] [CharZero T] {V W : Type*} [AddCommGroup V] [Module T V]
    [AddCommGroup W] [Module T W]
    (r : Representation T (reeFreeGeometricFundamentalGroup n) V)
    (a : Representation T (FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x)) W)
    (rb : Basis (Fin (D n)) T V) (ab : Basis (Fin (D n)) T W)
    (tame : FiniteTamePowerFilling) (subgroup : PointedPowerCoverSubgroup)
    (frob : AffinePowerFundamentalInvariance)
    (phase : Representation.Equiv (r.comp (reeMarkedKummerFundamentalMap hn x hx))
      (a.comp (reeOriginalFourierFundamentalMap x)))
    (localMatch : Representation.Equiv
      ((scalarExtension (AlgebraicClosure T) rb r).comp (reeLaurentInertiaToGlobalFundamentalGroup n))
      ((reeActualGlobalDegreeDLinearRepresentation (E := AlgebraicClosure T) n).comp
        (reeLaurentInertiaToGlobalFundamentalGroup n)))
    (rigid : ∀ (deck : reeFreeGeometricFundamentalGroup n →* reeKummerRoots n)
      (inj : Function.Injective (reeMarkedKummerFundamentalMap hn x hx))
      (hsub : (reeMarkedKummerFundamentalMap hn x hx).range = deck.ker),
      OriginalAffineRigidOnReeCover hn x hx deck inj hsub (scalarExtension (AlgebraicClosure T) ab a)) :
    ∃ g : FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x) →* ReeMatrixGroup n,
      g.comp (reeOriginalFourierFundamentalMap x) =
        (reeFreeGeometricMonodromy n).comp (reeMarkedKummerFundamentalMap hn x hx) ∧
      Nonempty (Representation.Equiv (scalarExtension (AlgebraicClosure T) ab a)
        ((matrixRepresentation (matrixDegreeDRep (E := AlgebraicClosure T) n)).comp g)) := by
  let p := reeMarkedKummerFundamentalMap hn x hx
  let j := reeOriginalFourierFundamentalMap x
  obtain ⟨d, inj, hsub⟩ := reeMarkedKummer_subgroup hn x hx subgroup
  let rL := scalarExtension (AlgebraicClosure T) rb r
  let aL := scalarExtension (AlgebraicClosure T) ab a
  have ep : Representation.Equiv (rL.comp p) (aL.comp j) :=
    reeScalarExtensionEquiv (F := AlgebraicClosure T) (r.comp p) (a.comp j) rb ab phase
  let ek := reeOriginalFourier_phaseOverKummer hn x hx d hsub inj rL aL ep
  exact compareFilled hn x hx d inj hsub rL aL tame frob ek localMatch (rigid d inj hsub)

variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : LaurentTower.Constants n)]
variable (std : PointedLisseFunctoriality ℓ (primeCoefficientField 3 ℓ))
variable (lisse : IsLisseOfRank (reeKatzAffineSheaf (n := n) ℓ) (D n))
local notation "x₀" => reeOriginalKummerPoint hn
local notation "Ebar" => AlgebraicClosure (primeCoefficientField 3 ℓ)

theorem katzReeAffineGrossEquivalence (hℓ : ℓ ≠ 3) (valued : LaurentCompletionTheory)
    (cohom : ReeLocalComparisonAt hn valued ℓ) (tame : FiniteTamePowerFilling)
    (subgroup : PointedPowerCoverSubgroup) (frob : AffinePowerFundamentalInvariance)
    (rigid : reeKatzAffineOnePunctureRigidity hn ℓ std lisse) :
    let a := realizedOriginalAffine ℓ std lisse x₀
    let hx := (reeMarkedKummer_point_exists hn).choose_spec
    ∃ g : FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x₀) →* ReeMatrixGroup n,
      g.comp (reeOriginalFourierFundamentalMap x₀) =
        (reeFreeGeometricMonodromy n).comp (reeMarkedKummerFundamentalMap hn x₀ hx) ∧
      Nonempty (Representation.Equiv (scalarExtension Ebar a.basis a.action)
        ((matrixRepresentation (matrixDegreeDRep (E := Ebar) n)).comp g)) := by
  intro a hx
  let ι := (reeSignedCompletion hn valued).embed
  haveI := reeGoodCoefficientPrime ℓ (reeSignedCompletion hn valued).L hℓ
  let m := realizedSignedFourier hn ℓ std lisse ι
  let phase := (realizedFourierComparison hn ℓ std lisse ι x₀ hx).some
  exact compareAffineRepresentations hn x₀ hx (m.global hn ι ℓ) a.action m.basis a.basis
    tame subgroup frob phase (reeKatzGrossInertia hn valued ℓ hℓ m cohom).some rigid

end Ree.RationalEquationField
