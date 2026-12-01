/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProductBezoutFlat
public import Ladic.WeaklyEtaleBezoutClosure
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Localization.Pi
public import Mathlib.LinearAlgebra.Prod

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (A K : Type u) [CommRing A] [Field K] [Algebra A K]

/-- All valuation subrings of K containing the image of A. -/
abbrev ValuationCoverIndex :=
  {V : ValuationSubring K // ∀ a : A, algebraMap A K a ∈ V}

/-- The canonical A-algebra structure on each containing valuation ring. -/
instance valuationCoverAlgebra (i : ValuationCoverIndex A K) : Algebra A i.1 :=
  (RingHom.codRestrict (algebraMap A K) i.1.toSubring i.2).toAlgebra

instance valuationCoverTower (i : ValuationCoverIndex A K) : IsScalarTower A i.1 K :=
  .of_algebraMap_eq fun _ ↦ rfl

abbrev ValuationCoverRing := ∀ i : ValuationCoverIndex A K, i.1
abbrev ValuationCoverFields := ValuationCoverIndex A K → K

instance valuationCoverProductTower :
    IsScalarTower A (ValuationCoverRing A K) (ValuationCoverFields A K) :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- The diagonal map from K to the product of its copies. -/
def valuationCoverDiagonal : K →ₐ[A] ValuationCoverFields A K :=
  Pi.constAlgHom A (ValuationCoverIndex A K) K

/-- The coordinatewise inclusion of valuation rings into their fields. -/
def valuationCoverInclusion : ValuationCoverRing A K →ₐ[A] ValuationCoverFields A K :=
  IsScalarTower.toAlgHom A (ValuationCoverRing A K) (ValuationCoverFields A K)

theorem valuationCoverInclusion_injective :
    Function.Injective (valuationCoverInclusion A K) := by
  intro v w h
  funext i
  exact Subtype.ext (congrFun h i)

/-- The lower horizontal map in the valuation square is a localization,
including for an infinite family. This uses mathlib's product instance. -/
theorem valuationCover_isLocalization :
    IsLocalization (Submonoid.pi Set.univ fun i : ValuationCoverIndex A K ↦
      nonZeroDivisors i.1) (ValuationCoverFields A K) := inferInstance

theorem valuationCover_flat :
    Module.Flat (ValuationCoverRing A K) (ValuationCoverFields A K) :=
  IsLocalization.flat _ (Submonoid.pi Set.univ fun i : ValuationCoverIndex A K ↦
    nonZeroDivisors i.1)

theorem valuationCover_isEpi :
    Algebra.IsEpi (ValuationCoverRing A K) (ValuationCoverFields A K) :=
  localization_isEpi _ _ (Submonoid.pi Set.univ fun i : ValuationCoverIndex A K ↦
    nonZeroDivisors i.1)

theorem valuationCover_fg_ideal_flat (I : Ideal (ValuationCoverRing A K)) (hI : I.FG) :
    Module.Flat (ValuationCoverRing A K) I :=
  product_fg_ideal_flat (fun i : ValuationCoverIndex A K ↦ i.1) I hI

/-- An element lying in every containing valuation ring belongs to the
base image when A is integrally closed in K. -/
theorem valuationCover_intersection [IsIntegrallyClosedIn A K] (x : K)
    (hx : ∀ i : ValuationCoverIndex A K, x ∈ i.1) :
    ∃ a : A, algebraMap A K a = x := by
  apply IsIntegrallyClosedIn.algebraMap_eq_of_integral
  change x ∈ integralClosure A K
  by_contra h
  obtain ⟨V, hV, hxV⟩ :=
    Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure A K).toSubring) h
  exact hxV (hx ⟨V, fun a ↦ hV ((integralClosure A K).algebraMap_mem a)⟩)

/-- The square A → K, V → L is cartesian: compatible elements have a
unique common preimage in A. No fraction-field hypothesis is needed for
this stronger relative integral-closure statement. -/
theorem valuationCover_cartesian [IsIntegrallyClosedIn A K]
    (x : K) (v : ValuationCoverRing A K)
    (h : valuationCoverDiagonal A K x = valuationCoverInclusion A K v) :
    ∃! a : A, algebraMap A K a = x ∧ algebraMap A (ValuationCoverRing A K) a = v := by
  obtain ⟨a, ha⟩ := valuationCover_intersection A K x fun i ↦ by
    have hi : x = (v i : K) := congrFun h i
    exact hi.symm ▸ (v i).property
  refine ⟨a, ⟨ha, ?_⟩, ?_⟩
  · funext i
    apply Subtype.ext
    change algebraMap A K a = (v i : K)
    exact ha.trans (congrFun h i)
  · intro b hb
    exact (IsIntegralClosure.algebraMap_injective A A K) (hb.1.trans ha.symm)

/-- The additive exact sequence associated with the valuation square.
This form is suited to flat tensor base change. -/
theorem valuationCover_exact [IsIntegrallyClosedIn A K] :
    Function.Exact
      ((Algebra.linearMap A K).prod (Algebra.linearMap A (ValuationCoverRing A K)))
      ((valuationCoverDiagonal A K).toLinearMap.coprod
        (-(valuationCoverInclusion A K).toLinearMap)) := by
  intro p
  simp only [LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro h
    obtain ⟨a, ha, _⟩ := valuationCover_cartesian A K p.1 p.2 h
    exact ⟨a, Prod.ext ha.1 ha.2⟩
  · rintro ⟨a, rfl⟩
    rfl

/-- The valuation square for any normal domain and chosen fraction field. -/
theorem normalDomain_valuationCover_cartesian [IsDomain A] [IsIntegrallyClosed A]
    [IsFractionRing A K] (x : K) (v : ValuationCoverRing A K)
    (h : valuationCoverDiagonal A K x = valuationCoverInclusion A K v) :
    ∃! a : A, algebraMap A K a = x ∧ algebraMap A (ValuationCoverRing A K) a = v := by
  haveI : IsIntegrallyClosedIn A K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance
  exact valuationCover_cartesian A K x v h

end Ladic
