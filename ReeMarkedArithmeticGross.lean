/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeMarkedArithmeticPath
import ReeMarkedArithmeticLabels
import Mathlib.Topology.Instances.Matrix

/-! The degree-D arithmetic action and the semilinear Gross lift descend
the geometric Gross quotient to the defining-field affine line. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial MarkedArithmetic
open Suzuki.GrossMonodromy Ree.DefiningField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : LaurentTower.Constants n)]
variable (std : PointedLisseFunctoriality ℓ (primeCoefficientField 3 ℓ))
variable (lisse : IsLisseOfRank (reeKatzAffineSheaf (n := n) ℓ) (D n))
local notation "x₀" => reeOriginalKummerPoint hn
local notation "x₁" => markedPointOne n
local notation "xA" => reeOriginalFourierPoint x₀
local notation "Route" => finiteEtaleGeometricFiber x₁ ≅ finiteEtaleGeometricFiber x₀
local notation "Γq" => FiniteEtaleFundamentalGroup (xA ≫ reeAffineDefiningFieldProjection n)
local notation "ιG" => finiteEtaleBaseChangeFundamentalGroupMap (reeAffineDefiningFieldProjection n) xA
local notation "j" => reeOriginalFourierFundamentalMap x₀
local notation "Ebar" => AlgebraicClosure (primeCoefficientField 3 ℓ)
local notation "W" => Fin (D n) → Ebar
local notation "rep" => matrixRepresentation (matrixDegreeDRep (E := Ebar) n)
local instance (n : ℕ) : DecidableEq (FieldOf n) := Classical.decEq _
local instance (n : ℕ) : Fintype (FieldOf n) := Fintype.ofFinite _
local instance : TopologicalSpace Γq :=
  fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber (xA ≫ reeAffineDefiningFieldProjection n))
local instance (n : ℕ) : TopologicalSpace (ReeMatrixGroup n) := ⊥

private theorem implements_at_rational_mark {T : Type*} [Group T] (r : Route)
    (A : Γq →* T) (R : ReeMatrixGroup n →* T) (subgroup : PointedPowerCoverSubgroup)
    (base : ∀ s, A (markedGeometricMap hn r s)=R (markedKummerMonodromy hn r s)) :
    Implements A R (markedArithmeticFrobenius hn r) (markedArithmeticDeck hn r) := by
  intro z
  obtain ⟨s,rfl⟩ := markedKummerMonodromy_surjective hn r subgroup z
  let F := markedArithmeticFrobenius hn r
  let J := markedGeometricMap hn r
  let μ := markedKummerMonodromy hn r
  let u := markedArithmeticDeck hn r
  let α := MarkedWeil.geometricTwist x₁ (markedGmFrobenius n) (markedConstantFrobenius n) (markedPointOne_frobenius n)
  have hf : F*J s=J (α s)*F := markedArithmeticFrobenius_conjugation hn r s
  have hu : u*μ s=μ (α s)*u := markedArithmeticDeck_conjugation hn r s
  calc
    A F * R (μ s) * (A F)⁻¹ = A (F*J s) * (A F)⁻¹ := by rw [map_mul,base]
    _ = R (μ (α s)) := by rw [hf,map_mul,mul_inv_cancel_right,base]
    _ = R (u*μ s*u⁻¹) := congrArg R (mul_inv_eq_iff_eq_mul.mpr hu).symm

/-- The finite arithmetic quotient restricts to the original Kummer-Gross
monodromy, and takes rational Frobenius at one to its deck label. -/
theorem markedArithmeticGross (hℓ : ℓ ≠ 3) (valued : LaurentCompletionTheory)
    (cohom : ReeLocalComparisonAt hn valued ℓ) (tame : FiniteTamePowerFilling)
    (subgroup : PointedPowerCoverSubgroup) (frobInv : AffinePowerFundamentalInvariance)
    (openSurj : AffineOpenFundamentalSurjectivity)
    (rigid : reeKatzAffineOnePunctureRigidity hn ℓ std lisse)
    (A : Representation Ebar Γq W) (r : Route)
    (baseFourier : let a := realizedOriginalAffine ℓ std lisse x₀
      Nonempty (Representation.Equiv (A.comp ιG) (scalarExtension Ebar a.basis a.action)))
    [TopologicalSpace Ebar] [T2Space Ebar] [IsTopologicalRing Ebar]
    (continuousA : ∀ i k, Continuous (fun γ => (LinearMap.toMatrixAlgEquiv' (A γ)) i k))
    (dense : Dense (Subgroup.closure (((ιG).range : Set Γq) ∪ {markedArithmeticFrobenius hn r}) : Set Γq)) :
    ∃ B : Γq →* ReeMatrixGroup n, Continuous B ∧ Function.Surjective B ∧
      (B.comp ιG).comp j =
        (reeFreeGeometricMonodromy n).comp (reeMarkedKummerFundamentalMap hn x₀ (reeMarkedKummer_point_exists hn).choose_spec) ∧
      B (markedArithmeticFrobenius hn r) = markedArithmeticDeck hn r := by
  classical
  let a := realizedOriginalAffine ℓ std lisse x₀
  obtain ⟨g,hg,⟨geo⟩⟩ := katzReeAffineGrossEquivalence hn ℓ std lisse hℓ valued cohom tame subgroup frobInv rigid
  obtain ⟨pull⟩ := baseFourier
  let e := pull.trans geo
  let R : Representation Ebar (ReeMatrixGroup n) W := e.toLinearEquiv.symm.conjRingEquiv.toMonoidHom.comp rep
  let J := markedGeometricMap hn r
  let μ := markedKummerMonodromy hn r
  let F := markedArithmeticFrobenius hn r
  let u := markedArithmeticDeck hn r
  have μpath (s : FiniteEtaleFundamentalGroup x₁) : μ s = g (j (Aut.autMulEquivOfIso r s)) :=
    (markedKummerMonodromy_path hn r s).trans (DFunLike.congr_fun hg _).symm
  have base (s : FiniteEtaleFundamentalGroup x₁) : A.asGroupHom (J s)=R.asGroupHom (μ s) := by
    apply Units.ext
    have he := e.conj_apply_self (j (Aut.autMulEquivOfIso r s))
    change e.toLinearEquiv.conj (A (J s))=rep (g (j (Aut.autMulEquivOfIso r s))) at he
    change A (J s)=e.toLinearEquiv.symm.conj (rep (μ s))
    rw [μpath,← he]
    apply LinearMap.ext
    intro v
    change A (J s) v=e.toLinearEquiv.symm (e.toLinearEquiv (A (J s) (e.toLinearEquiv.symm (e.toLinearEquiv v))))
    rw [e.toLinearEquiv.symm_apply_apply,e.toLinearEquiv.symm_apply_apply]
  have inj : Function.Injective R.asGroupHom := by
    intro k t h
    apply matrixRepresentation_injective (matrixDegreeDRep_injective (E := Ebar) n hn)
    exact e.toLinearEquiv.symm.conjRingEquiv.injective (congrArg Units.val h)
  let toM : (End Ebar W)ˣ →* Matrix (Fin (D n)) (Fin (D n)) Ebar :=
    LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp (Units.coeHom _)
  have closed (a : ReeMatrixGroup n) : IsClosed {γ | Implements A.asGroupHom R.asGroupHom γ a} := by
    apply implements_closed A.asGroupHom R.asGroupHom toM
      (LinearMap.toMatrixAlgEquiv'.injective.comp Units.val_injective)
    exact continuous_pi fun i => continuous_pi fun k => continuousA i k
  have sameRange : J.range=(ιG).range := by
    ext v
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨j (Aut.autMulEquivOfIso r s),rfl⟩
    · rintro ⟨s,rfl⟩
      obtain ⟨t,rfl⟩ := reeOriginalFourierFundamentalMap_onto x₀ frobInv openSurj s
      refine ⟨(Aut.autMulEquivOfIso r).symm t,?_⟩
      change ιG (j (Aut.autMulEquivOfIso r ((Aut.autMulEquivOfIso r).symm t))) = _
      rw [MulEquiv.apply_symm_apply]
  have hd : Dense (Subgroup.closure ((J.range : Set Γq) ∪ {F}) : Set Γq) := by rwa [sameRange]
  obtain ⟨B,hB,hF,labels⟩ := exists_arithmetic_labels A.asGroupHom R.asGroupHom inj (ree_conj_injective hn)
    J μ base F u (implements_at_rational_mark hn r _ _ subgroup base) hd closed
  refine ⟨B,labels_continuous _ _ B inj (ree_conj_injective hn) labels closed,?_,?_,hF⟩
  · intro k
    obtain ⟨t,ht⟩ := markedKummerMonodromy_surjective hn r subgroup k
    exact ⟨J t,(DFunLike.congr_fun hB t).trans ht⟩
  · apply MonoidHom.ext
    intro t
    let s := (Aut.autMulEquivOfIso r).symm t
    have hs : Aut.autMulEquivOfIso r s = t := MulEquiv.apply_symm_apply _ _
    have h := (DFunLike.congr_fun hB s).trans (markedKummerMonodromy_path hn r s)
    change B (ιG (j (Aut.autMulEquivOfIso r s))) = _ at h
    rwa [hs] at h

/-- Any arithmetic descent of the same pointed finite Gross quotient has
this homomorphism. Normality is the geometric subgroup statement of the
étale fundamental exact sequence. -/
theorem markedArithmeticGross_unique (subgroup : PointedPowerCoverSubgroup)
    (frobInv : AffinePowerFundamentalInvariance) (openSurj : AffineOpenFundamentalSurjectivity)
    [(ιG).range.Normal] (B C : Γq →* ReeMatrixGroup n)
    (baseB : (B.comp ιG).comp j =
      (reeFreeGeometricMonodromy n).comp (reeMarkedKummerFundamentalMap hn x₀ (reeMarkedKummer_point_exists hn).choose_spec))
    (baseC : (C.comp ιG).comp j =
      (reeFreeGeometricMonodromy n).comp (reeMarkedKummerFundamentalMap hn x₀ (reeMarkedKummer_point_exists hn).choose_spec)) :
    B=C := by
  have ongeom (t : Γq) (ht : t∈(ιG).range) : B t=C t := by
    obtain ⟨s,rfl⟩ := ht
    obtain ⟨z,rfl⟩ := reeOriginalFourierFundamentalMap_onto x₀ frobInv openSurj s
    exact DFunLike.congr_fun (baseB.trans baseC.symm) z
  apply MonoidHom.ext
  intro y
  apply ree_conj_injective hn
  apply MulEquiv.ext
  intro k
  obtain ⟨s,hs⟩ := reeMarkedKummerGross_surjective hn x₀ (reeMarkedKummer_point_exists hn).choose_spec subgroup k
  let t := ιG (j s)
  have ht : t∈(ιG).range := ⟨j s,rfl⟩
  have hB : B t = k := (DFunLike.congr_fun baseB s).trans hs
  have hC : C t = k := (DFunLike.congr_fun baseC s).trans hs
  have h := ongeom (y*t*y⁻¹) (Subgroup.Normal.conj_mem inferInstance t ht y)
  change B y*k*(B y)⁻¹=C y*k*(C y)⁻¹
  simpa only [map_mul,map_inv,hB,hC] using h

end Ree.RationalEquationField
