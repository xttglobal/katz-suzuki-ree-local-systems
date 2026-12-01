/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SuzukiQuadraticCechCoordinates
import Ladic.AffineOpenStructuralHOne
import Ladic.SheafCohomologyTerminalComparison

/-! The original curve cohomology is presented by the common
normalization ring modulo the sum of the two chart images. -/

noncomputable section
namespace Suzuki
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
variable {K : Type} [Field K] (n : ℕ)

-- Cache the overlap group before introducing its quotient instance.
local instance : AddCommGroup (QuadraticAffineOverlap K n) :=
  inferInstanceAs (AddCommGroup (QuadraticAffineOverlap K n))

/-- Images of the two normalization chart rings in their common overlap. -/
def quadraticCechBoundaries : AddSubgroup (QuadraticAffineOverlap K n) :=
  AddMonoidHom.range (quadraticCoherentAffineToOverlap (K := K) n).toAddMonoidHom ⊔
    AddMonoidHom.range (quadraticCoherentInfinityToOverlap (K := K) n).toAddMonoidHom

abbrev QuadraticCechQuotient := QuadraticAffineOverlap K n ⧸ quadraticCechBoundaries (K := K) n

instance quadraticCechQuotient_addCommGroup : AddCommGroup (QuadraticCechQuotient (K := K) n) :=
  @QuotientAddGroup.Quotient.addCommGroup (QuadraticAffineOverlap K n)
    (inferInstanceAs (AddCommGroup (QuadraticAffineOverlap K n))) (quadraticCechBoundaries (K := K) n)

set_option backward.isDefEq.respectTransparency false in
theorem quadraticCoherentFromBiprod_coordinate
    (a : (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)).H'.{0} 0
      (quadraticCoherentAffineOpen (K := K) n))
    (b : (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)).H'.{0} 0
      (quadraticCoherentInfinityOpen (K := K) n)) :
    quadraticCoherentOverlapZeroEquiv (K := K) n
      ((quadraticCoherentMayerVietorisSquare (K := K) n).fromBiprod
        (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)) 0
        ((AddCommGrpCat.biprodIsoProd _ _).inv (a, b))) =
      quadraticCoherentAffineToOverlap (K := K) n (quadraticCoherentAffineZeroEquiv (K := K) n a) -
        quadraticCoherentInfinityToOverlap (K := K) n (quadraticCoherentInfinityZeroEquiv (K := K) n b) := by
  let F := structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)
  let S := quadraticCoherentMayerVietorisSquare (K := K) n
  let u : F.H'.{0} 0 (quadraticCoherentOverlapOpen (K := K) n) :=
    (F.cohomologyPresheaf 0).map S.f₁₂.op a
  let v : F.H'.{0} 0 (quadraticCoherentOverlapOpen (K := K) n) :=
    (F.cohomologyPresheaf 0).map S.f₁₃.op b
  have h : S.fromBiprod F 0 ((AddCommGrpCat.biprodIsoProd _ _).inv (a,b)) = u - v :=
    CategoryTheory.GrothendieckTopology.MayerVietorisSquare.fromBiprod_biprodIsoProd_inv_apply S F a b
  have hm : quadraticCoherentOverlapZeroEquiv (K := K) n (u-v) =
      quadraticCoherentOverlapZeroEquiv (K := K) n u - quadraticCoherentOverlapZeroEquiv (K := K) n v :=
    map_sub (quadraticCoherentOverlapZeroEquiv (K := K) n).toAddMonoidHom u v
  exact (congrArg (quadraticCoherentOverlapZeroEquiv (K := K) n) h).trans
    (hm.trans (congrArg₂ (fun x y : QuadraticAffineOverlap K n => x - y)
      (quadraticCoherentZero_restrict_affine (K := K) n a)
      (quadraticCoherentZero_restrict_infinity (K := K) n b)))

theorem quadraticCoherentOverlapBoundary_eq_zero_iff (x : QuadraticAffineOverlap K n) :
    quadraticCoherentOverlapBoundary (K := K) n x = 0 ↔ x ∈ quadraticCechBoundaries (K := K) n := by
  let S := quadraticCoherentMayerVietorisSquare (K := K) n
  let F := structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)
  let e := quadraticCoherentOverlapZeroEquiv (K := K) n
  have hker (y : F.H'.{0} 0 S.X₁) :
      S.δ F 0 1 rfl y = 0 ↔ ∃ z, S.fromBiprod F 0 z = y := by
    exact (SetLike.ext_iff.mp (mayerVietoris_boundary_kernel S F) y).symm
  change S.δ F 0 1 rfl (e.symm x) = 0 ↔ _
  rw [hker]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨⟨a, b⟩, rfl⟩ :=
      (AddCommGrpCat.biprodIsoProd (F.H' 0 S.X₂) (F.H' 0 S.X₃)).addCommGroupIsoToAddEquiv.symm.surjective z
    have he : quadraticCoherentAffineToOverlap (K := K) n (quadraticCoherentAffineZeroEquiv (K := K) n a) -
        quadraticCoherentInfinityToOverlap (K := K) n (quadraticCoherentInfinityZeroEquiv (K := K) n b) = x :=
      (quadraticCoherentFromBiprod_coordinate (K := K) n a b).symm.trans
        ((congrArg e hz).trans (e.apply_symm_apply x))
    rw [← he]
    exact (quadraticCechBoundaries (K := K) n).sub_mem
      (AddSubgroup.mem_sup_left ⟨_, rfl⟩) (AddSubgroup.mem_sup_right ⟨_, rfl⟩)
  · intro hx
    change x ∈ AddMonoidHom.range (quadraticCoherentAffineToOverlap (K := K) n).toAddMonoidHom ⊔
      AddMonoidHom.range (quadraticCoherentInfinityToOverlap (K := K) n).toAddMonoidHom at hx
    obtain ⟨a', ⟨a, rfl⟩, b', ⟨b, rfl⟩, hsum⟩ := AddSubgroup.mem_sup.mp hx
    refine ⟨(AddCommGrpCat.biprodIsoProd _ _).inv
      ((quadraticCoherentAffineZeroEquiv (K := K) n).symm a,
        (quadraticCoherentInfinityZeroEquiv (K := K) n).symm (-b)), ?_⟩
    apply e.injective
    have hneg : quadraticCoherentInfinityToOverlap (K := K) n (-b) = -(quadraticCoherentInfinityToOverlap (K := K) n b) :=
      map_neg (quadraticCoherentInfinityToOverlap (K := K) n).toAddMonoidHom b
    exact (quadraticCoherentFromBiprod_coordinate (K := K) n _ _).trans (by
      simp only [AddEquiv.apply_symm_apply]
      rw [hneg, sub_neg_eq_add]
      exact hsum)

theorem quadraticCoherentOverlapBoundary_kernel :
    (quadraticCoherentOverlapBoundary (K := K) n).ker = quadraticCechBoundaries (K := K) n := by
  ext x
  exact quadraticCoherentOverlapBoundary_eq_zero_iff (K := K) n x

/-- Affine-open vanishing applies to the original normalization charts. -/
theorem quadraticCoherentOverlapBoundary_surjective :
    Function.Surjective (quadraticCoherentOverlapBoundary (K := K) n) := by
  let F := structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)
  let S := quadraticCoherentMayerVietorisSquare (K := K) n
  letI : Subsingleton (F.H'.{0} 1 S.X₂) :=
    affineOpen_structureSheaf_HOne_subsingleton (quadraticGluedCurve (K := K) n)
      (quadraticCoherentAffineOpen (K := K) n) (quadraticCoherentAffineOpen_isAffine (K := K) n)
  letI : Subsingleton (F.H'.{0} 1 S.X₃) :=
    affineOpen_structureSheaf_HOne_subsingleton (quadraticGluedCurve (K := K) n)
      (quadraticCoherentInfinityOpen (K := K) n) (quadraticCoherentInfinityOpen_isAffine (K := K) n)
  intro x
  obtain ⟨y, hy⟩ := mayerVietoris_boundary_surjective S F x
  refine ⟨quadraticCoherentOverlapZeroEquiv (K := K) n y, ?_⟩
  change S.δ F 0 1 rfl ((quadraticCoherentOverlapZeroEquiv (K := K) n).symm
    (quadraticCoherentOverlapZeroEquiv (K := K) n y)) = x
  rw [AddEquiv.symm_apply_apply]
  exact hy

/-- The quotient comparison is induced by the Ext boundary. -/
def quadraticCechHOneAddEquiv : QuadraticCechQuotient (K := K) n ≃+ QuadraticCoherentHOne (K := K) n :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (quadraticCoherentOverlapBoundary_kernel (K := K) n).symm).trans
    (@QuotientAddGroup.quotientKerEquivOfSurjective
      (QuadraticAffineOverlap K n) (inferInstanceAs (AddGroup (QuadraticAffineOverlap K n)))
      (QuadraticCoherentHOne (K := K) n) (inferInstanceAs (AddGroup (QuadraticCoherentHOne (K := K) n)))
      (quadraticCoherentOverlapBoundary (K := K) n) (quadraticCoherentOverlapBoundary_surjective (K := K) n))

set_option backward.isDefEq.respectTransparency false in
theorem quadraticCechHOneAddEquiv_mk (x : QuadraticAffineOverlap K n) :
    quadraticCechHOneAddEquiv (K := K) n (QuotientAddGroup.mk x) =
      quadraticCoherentOverlapBoundary (K := K) n x := rfl

end Suzuki
