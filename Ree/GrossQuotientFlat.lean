/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossQuotientFinite
public import Ree.RationalCurveStalks
public import Ladic.SchemeStalkFunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public noncomputable section

/-! The full Ree quotient morphism is finite and faithfully flat. Its stalk
maps inject into the function-field inclusion. The base curve's
valuation-ring stalks then give flatness because a torsion-free module over
a valuation ring is flat.

The same flatness holds on the previously constructed free open. Every
affine open of the quotient has a finite faithfully flat section algebra,
and the finite-flat degree is positive and constant on the base. In
particular, freeness has not been converted into formal unramifiedness or an
étale torsor, and the free open has not been identified with Gm. These are
standard algebraic-geometry arguments, not new results.

A concrete route to the missing étale conclusion is to identify this
constant scheme degree with the already constructed generic extension
degree `reeOrder n`. Over an algebraically closed field, freeness supplies
an orbit of `reeOrder n` distinct points in each nonempty geometric fiber.
A finite algebra of dimension `reeOrder n` with that many distinct points
is reduced; the finite-flat geometric-fiber criterion then gives étaleness.
This avoids assuming transitivity or a quotient-invariants statement:
the dimension count itself forces one orbit and no infinitesimal thickness.
The generic-fiber comparison, exact scheme degree, finite-algebra dimension
argument, and scheme-level étale criterion still need Lean proofs.
-/

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry TopologicalSpace

private theorem flat_of_injective_from_valuationRing
    {R S : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [CommRing S] [IsDomain S] (f : R →+* S) (hf : Function.Injective f) :
    f.Flat := by
  letI : Algebra R S := f.toAlgebra
  change Module.Flat R S
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r s hrs
  change f r * s = 0 at hrs
  rcases mul_eq_zero.mp hrs with hr | hs
  · exact Or.inl (hf (hr.trans (map_zero f).symm))
  · exact Or.inr hs

/-- The quotient stalk maps are injective. The proof compares them with
the generic stalk map, rather than declaring an algebra structure from an
unrelated field embedding. -/
theorem reeQuotientCurve_stalkMap_injective (n : ℕ) (x : gluedScheme n) :
    Function.Injective ((reeQuotientCurve n).stalkMap x).hom := by
  let f := reeQuotientCurve n
  have hg : f (genericPoint (gluedScheme n)) = genericPoint (gluedBaseScheme n) :=
    Ladic.genericPoint_eq_of_surjective f f.surjective
  let j := Ladic.functionFieldMap f hg
  have hsq := Ladic.functionFieldMap_stalk f hg x
  intro a b hab
  apply IsFractionRing.injective
    ((gluedBaseScheme n).presheaf.stalk (f x)) (gluedBaseScheme n).functionField
  apply j.injective
  calc
    j (algebraMap _ (gluedBaseScheme n).functionField a) =
        algebraMap _ (gluedScheme n).functionField ((f.stalkMap x).hom a) :=
      RingHom.congr_fun hsq a
    _ = algebraMap _ (gluedScheme n).functionField ((f.stalkMap x).hom b) :=
      congrArg (algebraMap _ (gluedScheme n).functionField) hab
    _ = j (algebraMap _ (gluedBaseScheme n).functionField b) :=
      (RingHom.congr_fun hsq b).symm

/-- Flatness of the full Ree quotient, including the ramified points:
integral source stalks are torsion-free over valuation base stalks. -/
instance reeQuotientCurve_flat (n : ℕ) : Flat (reeQuotientCurve n) := by
  apply Flat.of_stalkMap
  intro x
  exact flat_of_injective_from_valuationRing
    ((reeQuotientCurve n).stalkMap x).hom
    (reeQuotientCurve_stalkMap_injective n x)

instance reeFreeCover_flat (n : ℕ) : Flat (reeFreeCover n) :=
  inferInstanceAs (Flat (reeQuotientCurve n ∣_ reeFreeBaseOpen n))

/-- Affine coordinate algebras of the quotient are finite and faithfully
flat. This includes every affine chart in the free base open. -/
theorem reeQuotientCurve_affine_finite_faithfullyFlat (n : ℕ)
    (U : (gluedBaseScheme n).Opens) (hU : IsAffineOpen U) :
    (reeQuotientCurve n ∣_ U).appTop.hom.Finite ∧
      (reeQuotientCurve n ∣_ U).appTop.hom.FaithfullyFlat := by
  letI : IsAffine U.toScheme := hU
  let f := reeQuotientCurve n ∣_ U
  letI : IsAffine (reeQuotientCurve n ⁻¹ᵁ U).toScheme :=
    isAffine_of_isAffineHom f
  haveI : Surjective f := by
    constructor
    intro y
    obtain ⟨x, hx⟩ := (reeQuotientCurve n).surjective y.val
    have hxm : x ∈ reeQuotientCurve n ⁻¹ᵁ U := by
      change reeQuotientCurve n x ∈ U
      rw [hx]
      exact y.property
    refine ⟨⟨x, hxm⟩, Subtype.ext ?_⟩
    exact (morphismRestrict_base_coe (reeQuotientCurve n) U ⟨x, hxm⟩).trans hx
  exact ⟨f.finite_appTop,
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine f).mp
      ⟨inferInstance, inferInstance⟩⟩

/-- The finite-flat degree is constant over the entire rational quotient
curve, including branch points. -/
theorem reeQuotientCurve_finrank_constant (n : ℕ) (y z : gluedBaseScheme n) :
    (reeQuotientCurve n).finrank y = (reeQuotientCurve n).finrank z :=
  (reeQuotientCurve n).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y z

theorem reeQuotientCurve_finrank_pos (n : ℕ) (y : gluedBaseScheme n) :
    0 < (reeQuotientCurve n).finrank y := by
  exact (reeQuotientCurve n).one_le_finrank_iff_surjective.mpr inferInstance y

end Ree.RationalEquationField
