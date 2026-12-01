/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteNativeBigEtaleComparison
import ReeResidueFiniteCompactLift
import Ladic.NativeSepClosedPointDirectImageHOneVanishing
import Ladic.ExtOneProductComparison
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! The finite boundary of the proper Gaussian residue curve contributes
zero in degree one on the big étale site. The remaining localization
input is the ordinary *sheaf-level* short exact sequence on this specific
open immersion and its rational boundary sections. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  AlgebraicGeometry.Scheme Ladic Opposite
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 70000
local notation "A" => Ab.{1}
local notation "K(" X ")" => Scheme.etaleTopology.over X
local notation "Z" => AddCommGrpCat.of (ULift.{1} ℤ)
local instance bigBoundaryGroth (X : Scheme.{0}) : IsGrothendieckAbelian.{1} (Sheaf K(X) A) := by
  have : EssentiallySmall.{1} (Over X) := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

variable {k : Type} [Field k] [IsSepClosed k] {P : Scheme.{0}}
local notation "Q" => Spec (CommRingCat.of k)

def finiteBoundaryDirectImage (p : Q ⟶ P) (Λ : A) : Sheaf K(P) A :=
  ((Over.map p).sheafPushforwardCocontinuous A K(Q) K(P)).obj ((constantSheaf K(Q) A).obj Λ)

def finiteBoundaryRestriction (p : Q ⟶ P) (Λ : A) :
    (constantSheaf K(P) A).obj Λ ⟶ finiteBoundaryDirectImage p Λ :=
  (reductionAdjunction (Over.map p) K(Q) K(P) A).unit.app _ ≫
    ((Over.map p).sheafPushforwardCocontinuous A K(Q) K(P)).map
      ((reductionConstantIso (Over.map p) K(Q) K(P) A).hom.app Λ)

theorem finiteBoundaryDirectImage_HOne_zero (p : Q ⟶ P) (Λ : A)
    (x : (finiteBoundaryDirectImage p Λ).H.{1} 1) : x = 0 := by
  let L := reductionInverseImage (Over.map p) K(Q) K(P) A
  let R := (Over.map p).sheafPushforwardCocontinuous A K(Q) K(P)
  let a := reductionAdjunction (Over.map p) K(Q) K(P) A
  letI : R.IsRightAdjoint := a.isRightAdjoint
  letI : R.Additive := Functor.additive_of_preserves_binary_products R
  letI : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms a
  let e := (reductionConstantIso (Over.map p) K(Q) K(P) A).app Z
  let Y := (constantSheaf K(Q) A).obj Λ
  have point_zero (y : Y.H.{1} 1) : y = 0 := by
    apply nativeBigEtaleHOne_injective Q Λ
    letI : Subsingleton (((constantSheaf (ProEt.topology Q) A).obj Λ).H.{1} 1) :=
      sepClosedNativeAbCohomology_succ_subsingleton k _ 0
    exact Subsingleton.elim _ _
  apply extOne_leftExactRightAdjoint_eq_zero L R a ((constantSheaf K(P) A).obj Z) Y _ x
  intro z
  apply (Katz.FiniteCoefficients.preIso_ext_zero_iff e.inv 1 _).mp
  exact point_zero _

theorem finiteBoundaryProduct_HOne_zero {ι : Type} [Finite ι] (s : ι → (Q ⟶ P)) (Λ : A)
    (x : (∏ᶜ fun i => finiteBoundaryDirectImage (s i) Λ).H.{1} 1) : x = 0 := by
  letI : HasFiniteBiproducts (Sheaf K(P) A) := HasFiniteBiproducts.of_hasFiniteProducts
  letI : HasExactLimitsOfShape (Discrete ι) (Sheaf K(P) A) :=
    hasExactLimitsOfShape_discrete_finite (Sheaf K(P) A)
  let g := extOneProductComparison ((constantSheaf K(P) A).obj Z) (fun i => finiteBoundaryDirectImage (s i) Λ)
  have hx : g x = 0 := funext (fun i => finiteBoundaryDirectImage_HOne_zero (s i) Λ _)
  exact extOneProductComparison_injective _ _ (hx.trans (map_zero g).symm)

/-- Apply exactness to the compact-support counit, with the product of
point restriction maps. -/
theorem finiteCompactForget_surjective_of_pointSequence {U : Scheme.{0}} (j : U ⟶ P) [Mono j]
    {ι : Type} [Finite ι] (s : ι → (Q ⟶ P)) (Λ : A)
    (hg : (supportToConstant K(P) (Over.mk j) (algebraicOpen_subterminal j)).app Λ ≫
      Pi.lift (fun i => finiteBoundaryRestriction (s i) Λ) = 0)
    (h : (ShortComplex.mk _ _ hg).ShortExact) :
    Function.Surjective (Sheaf.H.map ((supportToConstant K(P) (Over.mk j) (algebraicOpen_subterminal j)).app Λ) 1) := by
  intro y
  let Z₀ := (constantSheaf K(P) A).obj Z
  let S := ShortComplex.mk _ _ hg
  have zero : y.comp (Ext.mk₀ S.g) (add_zero 1) = 0 :=
    finiteBoundaryProduct_HOne_zero s Λ _
  obtain ⟨z,hz⟩ := Ext.covariant_sequence_exact₂ Z₀ h y zero
  exact ⟨z,hz⟩

end Katz.AnalyticSite

namespace Ree.LaurentTower
set_option quotPrecheck false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
  GaussianProper Katz.AnalyticSite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (n : ℕ) (k : Type) [Field k] [CharP k 3] [IsAlgClosed k]

private theorem gaussianInfinity_closed :
    IsClosed ({infinityPoint (K := k)} : Set (curve (K := k))) := by
  have e : ({infinityPoint (K := k)} : Set (curve (K := k))) =
      (Set.range (affineInclusion (K := k)))ᶜ := by
    ext p
    constructor
    · rintro rfl
      exact infinityPoint_not_mem_affine
    · exact fun h => curve_eq_infinity_of_not_affine _ h
  rw [e]
  exact (affineInclusion (K := k)).isOpenEmbedding.isOpen_range.isClosed_compl

/-- The rational point removed from the indicated Gaussian component. -/
def reeResidueBoundarySection (i : ReeGaussianLabels n) :
    Spec (.of k) ⟶ reeResidueProper n k :=
  pointOfClosedPoint (structureMap (K := k)) infinityPoint (gaussianInfinity_closed k) ≫
    Sigma.ι (reeResidueComponents n k) i

local notation "P" => reeResidueProper n k
local notation "J" => Scheme.etaleTopology.over P
local notation "j" => reeResidueOpen n k
local notation "Y" => Over.mk (reeResidueOpen n k)
local notation "Λ(" l "," r ")" => AddCommGrpCat.of (ULift.{1} (ZMod (l ^ r)))

/-- The sheaf-level étale localization sequence at the removed rational
points, with both arrows fixed. -/
def ReeResiduePointLocalizationSequence (ℓ r : ℕ) : Prop :=
  let f := (supportToConstant J Y (algebraicOpen_subterminal j)).app Λ(ℓ,r)
  let g := Pi.lift fun i => finiteBoundaryRestriction (reeResidueBoundarySection n k i) Λ(ℓ,r)
  ∃ zero : f ≫ g = 0, (ShortComplex.mk f g zero).ShortExact

theorem reeResidueFiniteCompactLift_of_pointSequence (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (finite : ∀ t, Finite (ellAdicFiniteHOne P ℓ t))
    (sequence : ReeResiduePointLocalizationSequence n k ℓ r) :
    Function.Surjective (finiteCompactToNative j ℓ r) := by
  obtain ⟨zero,exactness⟩ := sequence
  exact (finiteBigEtaleComparison_of_finite P ℓ finite r).surjective.comp
    (finiteCompactForget_surjective_of_pointSequence j (reeResidueBoundarySection n k) Λ(ℓ,r) zero exactness)

end Ree.LaurentTower
