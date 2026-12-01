/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeMarkedGeometricImage
import ReeArithmeticTraceDescent

/-! Arithmetic descent on the fundamental group of the defining-field affine
line. The two base-change statements refer separately to the Fourier stalk
and the finite orbit-normalized Gross cover. The geometric intertwiner is
constructed by the affine comparison. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial
open Suzuki.GrossMonodromy Ree.DefiningField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : LaurentTower.Constants n)]
variable (std : PointedLisseFunctoriality ℓ (primeCoefficientField 3 ℓ))
variable (lisse : IsLisseOfRank (reeKatzAffineSheaf (n := n) ℓ) (D n))

def reeAffineDefiningFieldProjection (n : ℕ) :
    Spec (.of (Polynomial (LaurentTower.Constants n))) ⟶ Spec (.of (Polynomial (FieldOf n))) :=
  Spec.map (CommRingCat.ofHom (mapRingHom (algebraMap (FieldOf n) (LaurentTower.Constants n))))

local notation "x₀" => reeOriginalKummerPoint hn
local notation "xA" => reeOriginalFourierPoint x₀
local notation "Γq" => FiniteEtaleFundamentalGroup (xA ≫ reeAffineDefiningFieldProjection n)
local notation "ιG" => finiteEtaleBaseChangeFundamentalGroupMap (reeAffineDefiningFieldProjection n) xA
local notation "Ebar" => AlgebraicClosure (primeCoefficientField 3 ℓ)
local notation "W" => Fin (D n) → Ebar
local notation "rep" => matrixRepresentation (matrixDegreeDRep (E := Ebar) n)

local instance (n : ℕ) : DecidableEq (FieldOf n) := Classical.decEq _
local instance (n : ℕ) : Fintype (FieldOf n) := Fintype.ofFinite _

local instance : TopologicalSpace Γq :=
  fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber (xA ≫ reeAffineDefiningFieldProjection n))

theorem katzReeArithmeticAffineEquivalence (hℓ : ℓ ≠ 3) (valued : LaurentCompletionTheory)
    (cohom : ReeLocalComparisonAt hn valued ℓ) (tame : FiniteTamePowerFilling)
    (subgroup : PointedPowerCoverSubgroup) (frobInv : AffinePowerFundamentalInvariance)
    (openSurj : AffineOpenFundamentalSurjectivity)
    (rigid : reeKatzAffineOnePunctureRigidity hn ℓ std lisse)
    (A : Representation Ebar Γq W) (B : Γq →* ReeMatrixGroup n)
    (baseFourier : let a := realizedOriginalAffine ℓ std lisse x₀
      Nonempty (Representation.Equiv (A.comp ιG) (scalarExtension Ebar a.basis a.action)))
    (baseGross : let hx := (reeMarkedKummer_point_exists hn).choose_spec
      (B.comp ιG).comp (reeOriginalFourierFundamentalMap x₀) =
        (reeFreeGeometricMonodromy n).comp (reeMarkedKummerFundamentalMap hn x₀ hx))
    [normal : (ιG).range.Normal]
    (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0) (F : Γq) (frob : FieldOf n → Γq)
    (degreeOne : ∀ t, frob t * F⁻¹ ∈ (ιG).range)
    (fourier : ∀ t (z : ℤ), normalizedTrace n φ t = (z : ℂ) →
      LinearMap.trace Ebar W (A (frob t)) = (z : Ebar))
    (ward : ∀ g : ReeMatrixGroup n, ∃ z ∈ wardValues n, LinearMap.trace Ebar W (rep g) = (z : Ebar))
    (dense : Dense (Subgroup.closure (((ιG).range : Set Γq) ∪ {F}) : Set Γq))
    (closedEqualizer : ∀ u : W ≃ₗ[Ebar] W, IsClosed {g : Γq | A g = u.conj (rep (B g))}) :
    Nonempty (Representation.Equiv A ((rep).comp B)) := by
  let a := realizedOriginalAffine ℓ std lisse x₀
  let aL := scalarExtension Ebar a.basis a.action
  let j := reeOriginalFourierFundamentalMap x₀
  obtain ⟨g, hg, ⟨geometric⟩⟩ := katzReeAffineGrossEquivalence hn ℓ std lisse hℓ valued cohom tame subgroup frobInv rigid
  have sameGross : B.comp ιG = g := by
    apply MonoidHom.ext
    intro s
    obtain ⟨t, rfl⟩ := reeOriginalFourierFundamentalMap_onto x₀ frobInv openSurj s
    exact DFunLike.congr_fun (baseGross.trans hg.symm) t
  obtain ⟨fourierPull⟩ := baseFourier
  let e := fourierPull.trans geometric
  let C : Γq →* End Ebar W := e.toLinearEquiv.symm.conjRingEquiv.toMonoidHom.comp ((rep).comp B)
  have eqN : ∀ s ∈ (ιG).range, A s = C s := by
    rintro _ ⟨s, rfl⟩
    have he := e.conj_apply_self s
    change e.toLinearEquiv.conj (A (ιG s)) = rep (g s) at he
    change A (ιG s) = e.toLinearEquiv.symm.conj (rep (B (ιG s)))
    have Bs : B (ιG s) = g s := DFunLike.congr_fun sameGross s
    rw [Bs, ← he]
    apply LinearMap.ext
    intro x
    change A (ιG s) x = e.toLinearEquiv.symm (e.toLinearEquiv (A (ιG s) (e.toLinearEquiv.symm (e.toLinearEquiv x))))
    rw [e.toLinearEquiv.symm_apply_apply, e.toLinearEquiv.symm_apply_apply]
  have vals (t : FieldOf n) : ∃ z ∈ wardValues n, LinearMap.trace Ebar W (C (frob t)) = (z : Ebar) := by
    obtain ⟨z,hz,h⟩ := ward (B (frob t))
    exact ⟨z, hz, (LinearMap.trace_conj' _ e.toLinearEquiv.symm).trans h⟩
  haveI : Nonempty (Fin (D n)) := ⟨⟨0, by rw [D_sub_one]; omega⟩⟩
  have covers (g₀ : ReeMatrixGroup n) : ∃ s ∈ (ιG).range, B s = g₀ := by
    let hx := (reeMarkedKummer_point_exists hn).choose_spec
    obtain ⟨z, hz⟩ := reeMarkedKummerGross_surjective hn x₀ hx subgroup g₀
    exact ⟨ιG (j z), ⟨j z, rfl⟩, (DFunLike.congr_fun baseGross z).trans hz⟩
  have irr := reeArithmeticGeometricIrreducibility hn (ιG).range A B e.toLinearEquiv covers eqN
  have weil := katz_ree_weil_descent hn φ hp (ιG).range A C eqN irr F frob degreeOne fourier vals
  have full (g : Γq) : A g = C g := closure_minimal weil (closedEqualizer e.toLinearEquiv.symm) (dense g)
  refine ⟨Representation.Equiv.mk e.toLinearEquiv fun g => ?_⟩
  apply LinearMap.ext
  intro x
  change e.toLinearEquiv (A g x) = rep (B g) (e.toLinearEquiv x)
  rw [full g]
  change e.toLinearEquiv (e.toLinearEquiv.symm (rep (B g) (e.toLinearEquiv x))) = _
  exact e.toLinearEquiv.apply_symm_apply _

end Ree.RationalEquationField
