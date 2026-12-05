/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ASProper

/-! # A second Artin–Schreier level over a two-chart scheme

Generic construction. Let `X = Spec A ∪_{Spec L} Spec B` (`coverBase`) be glued along ring maps
`u : A → L`, `v : B → L` which are localisations at `a₀ : A`, `b₀ : B`, and let `s : B` be
invertible in `L`. For `G : A`, `G' : B` and `M : ℕ` with `v G' = (v s)^{pM} · u G`, glue

* `A[Y]/(Y^p − Y − G)` (`coverARing`) and
* `B[V]/(V^p − s^{(p−1)M} V − G')` (`coverBRing`)

along `L[Y]/(Y^p − Y − u G)` (`coverCRing`), with `V = s^M Y`. The result `coverScheme` is finite
over `X` (`coverProjection_finite`). No characteristic assumption is made.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false

section Generic

variable {A B L : Type} [CommRing A] [CommRing B] [CommRing L] [Nontrivial A] [Nontrivial L]
  (u : A →+* L) (v : B →+* L)
  (a₀ : A) (hu : letI := u.toAlgebra; IsLocalization.Away a₀ L)
  (b₀ : B) (hv : letI := v.toAlgebra; IsLocalization.Away b₀ L)
  (p : ℕ) [Fact p.Prime] (s : B) (hs : IsUnit (v s)) (M : ℕ)
  (G : A) (G' : B) (hG : v G' = v s ^ (p * M) * u G)

/-! ## Rings -/

/-- `V^p − s^{(p−1)M} V − G'` over `B`. -/
def coverPoly : B[X] := X ^ p - C (s ^ ((p - 1) * M)) * X - C G'

/-- `A[Y]/(Y^p − Y − G)`. -/
abbrev coverARing := PrimeASAlgebra p G

/-- `B[V]/(V^p − s^{(p−1)M} V − G')`. -/
abbrev coverBRing := AdjoinRoot (coverPoly p s M G')

/-- `L[Y]/(Y^p − Y − u G)`. -/
abbrev coverCRing := PrimeASAlgebra p (u G)

theorem coverPoly_monic : (coverPoly p s M G').Monic := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [coverPoly, sub_sub]
  apply monic_X_pow_sub
  exact lt_of_le_of_lt degree_linear_le (by exact_mod_cast hp)

instance coverBRing_finite : Module.Finite B (coverBRing p s M G') :=
  (AdjoinRoot.powerBasis' (coverPoly_monic p s M G')).finite

include hG in
theorem coverPoly_map :
    (coverPoly p s M G').map v = scaledASPolynomial p (u G) (hs.unit ^ M) := by
  have hz : ((hs.unit ^ M : Lˣ) : L) = v s ^ M := by simp
  have e1 : v s ^ ((p - 1) * M) = (v s ^ M) ^ (p - 1) := by rw [← pow_mul, mul_comm]
  have e2 : v s ^ (p * M) * u G = (v s ^ M) ^ p * u G := by rw [← pow_mul, mul_comm M p]
  rw [scaledASPolynomial, hz, coverPoly, Polynomial.map_sub, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_C, map_pow v s ((p - 1) * M), hG, e1, e2]

/-! ## The overlap maps -/

/-- `L ⊗[A] A[Y]/(…) ≃ L[Y]/(…)`. -/
def coverATensorEquiv :
    letI := u.toAlgebra
    L ⊗[A] coverARing p G ≃ₐ[L] coverCRing u p G := by
  letI := u.toAlgebra
  exact primeASBaseChangeEquiv p (B := L) G

/-- `L ⊗[B] B[V]/(…) ≃ L[Y]/(…)`, `V ↦ s^M Y`. -/
def coverBTensorEquiv :
    letI := v.toAlgebra
    L ⊗[B] coverBRing p s M G' ≃ₐ[L] coverCRing u p G := by
  letI := v.toAlgebra
  exact (Ree.InfinityChart.rootBaseChange (B := L) (coverPoly p s M G')).trans
    ((AdjoinRoot.algEquivOfEq _ _ _ (coverPoly_map u v p s hs M G G' hG)).trans
      (scaledASEquiv p (u G) (hs.unit ^ M)))

/-- `Y ↦ Y` over `u`. -/
def coverAOverlap : coverARing p G →+* coverCRing u p G := by
  letI := u.toAlgebra
  exact (coverATensorEquiv u p G).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

/-- `V ↦ s^M Y` over `v`. -/
def coverBOverlap : coverBRing p s M G' →+* coverCRing u p G := by
  letI := v.toAlgebra
  exact (coverBTensorEquiv u v p s hs M G G' hG).toRingHom.comp
    Algebra.TensorProduct.includeRight.toRingHom

theorem coverAOverlap_base :
    (coverAOverlap u p G).comp (algebraMap A (coverARing p G)) =
      (algebraMap L (coverCRing u p G)).comp u := by
  letI := u.toAlgebra
  apply RingHom.ext
  intro q
  change (coverATensorEquiv u p G)
      (Algebra.TensorProduct.includeRight (algebraMap A (coverARing p G) q)) = _
  rw [AlgHom.commutes]
  change (coverATensorEquiv u p G)
      (algebraMap L (L ⊗[A] coverARing p G) (u q)) = _
  exact (coverATensorEquiv u p G).commutes _

theorem coverBOverlap_base :
    (coverBOverlap u v p s hs M G G' hG).comp (algebraMap B (coverBRing p s M G')) =
      (algebraMap L (coverCRing u p G)).comp v := by
  letI := v.toAlgebra
  apply RingHom.ext
  intro q
  change (coverBTensorEquiv u v p s hs M G G' hG)
      (Algebra.TensorProduct.includeRight (algebraMap B (coverBRing p s M G') q)) = _
  rw [AlgHom.commutes]
  change (coverBTensorEquiv u v p s hs M G G' hG)
      (algebraMap L (L ⊗[B] coverBRing p s M G') (v q)) = _
  exact (coverBTensorEquiv u v p s hs M G G' hG).commutes _

include hu in
theorem coverAOverlap_localization :
    letI := (coverAOverlap u p G).toAlgebra
    IsLocalization.Away (algebraMap A (coverARing p G) a₀) (coverCRing u p G) := by
  letI := u.toAlgebra
  letI : IsLocalization.Away a₀ L := hu
  letI := Algebra.TensorProduct.rightAlgebra (R := A) (A := L) (B := coverARing p G)
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (Submonoid.powers (algebraMap A (coverARing p G) a₀))
      (coverATensorEquiv u p G).toRingEquiv).mp
        (inferInstanceAs (IsLocalization.Away
          (algebraMap A (coverARing p G) a₀) (L ⊗[A] coverARing p G)))

include hv in
theorem coverBOverlap_localization :
    letI := (coverBOverlap u v p s hs M G G' hG).toAlgebra
    IsLocalization.Away (algebraMap B (coverBRing p s M G') b₀) (coverCRing u p G) := by
  letI := v.toAlgebra
  letI : IsLocalization.Away b₀ L := hv
  letI := Algebra.TensorProduct.rightAlgebra (R := B) (A := L) (B := coverBRing p s M G')
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (Submonoid.powers (algebraMap B (coverBRing p s M G') b₀))
      (coverBTensorEquiv u v p s hs M G G' hG).toRingEquiv).mp
        (inferInstanceAs (IsLocalization.Away
          (algebraMap B (coverBRing p s M G') b₀) (L ⊗[B] coverBRing p s M G')))

/-! ## Spectra and open immersions -/

/-- The cover overlap into the first chart. -/
def coverToA : Spec (.of (coverCRing u p G)) ⟶ Spec (.of (coverARing p G)) :=
  Spec.map (CommRingCat.ofHom (coverAOverlap u p G))

/-- The cover overlap into the second chart. -/
def coverToB : Spec (.of (coverCRing u p G)) ⟶ Spec (.of (coverBRing p s M G')) :=
  Spec.map (CommRingCat.ofHom (coverBOverlap u v p s hs M G G' hG))

include hu in
theorem coverBase_leftOpen : IsOpenImmersion (Spec.map (CommRingCat.ofHom u)) := by
  letI := u.toAlgebra
  letI : IsLocalization.Away a₀ L := hu
  exact IsOpenImmersion.of_isLocalization a₀

include hv in
theorem coverBase_rightOpen : IsOpenImmersion (Spec.map (CommRingCat.ofHom v)) := by
  letI := v.toAlgebra
  letI : IsLocalization.Away b₀ L := hv
  exact IsOpenImmersion.of_isLocalization b₀

include hu in
theorem coverToA_open : IsOpenImmersion (coverToA u p G) := by
  letI := (coverAOverlap u p G).toAlgebra
  letI := coverAOverlap_localization u a₀ hu p G
  exact IsOpenImmersion.of_isLocalization (algebraMap A (coverARing p G) a₀)

include hv in
theorem coverToB_open : IsOpenImmersion (coverToB u v p s hs M G G' hG) := by
  letI := (coverBOverlap u v p s hs M G G' hG).toAlgebra
  letI := coverBOverlap_localization u v b₀ hv p s hs M G G' hG
  exact IsOpenImmersion.of_isLocalization (algebraMap B (coverBRing p s M G') b₀)

/-! ## The base `Spec A ∪_{Spec L} Spec B` -/

/-- The base `Spec A ∪_{Spec L} Spec B` (the pushout along `Spec u`, `Spec v`). -/
def coverBase : Scheme := by
  haveI := coverBase_leftOpen u a₀ hu
  haveI := coverBase_rightOpen v b₀ hv
  exact pushout (Spec.map (CommRingCat.ofHom u)) (Spec.map (CommRingCat.ofHom v))

/-- The chart `Spec A` of the base. -/
def coverBaseA : Spec (.of A) ⟶ coverBase u v a₀ hu b₀ hv := by
  haveI := coverBase_leftOpen u a₀ hu
  haveI := coverBase_rightOpen v b₀ hv
  exact pushout.inl _ _

/-- The chart `Spec B` of the base. -/
def coverBaseB : Spec (.of B) ⟶ coverBase u v a₀ hu b₀ hv := by
  haveI := coverBase_leftOpen u a₀ hu
  haveI := coverBase_rightOpen v b₀ hv
  exact pushout.inr _ _

theorem coverBase_glue :
    Spec.map (CommRingCat.ofHom u) ≫ coverBaseA u v a₀ hu b₀ hv =
      Spec.map (CommRingCat.ofHom v) ≫ coverBaseB u v a₀ hu b₀ hv := by
  haveI := coverBase_leftOpen u a₀ hu
  haveI := coverBase_rightOpen v b₀ hv
  exact pushout.condition

instance coverBaseA_open : IsOpenImmersion (coverBaseA u v a₀ hu b₀ hv) := by
  haveI := coverBase_leftOpen u a₀ hu
  haveI := coverBase_rightOpen v b₀ hv
  exact (binaryGluing_open _ _).1

instance coverBaseB_open : IsOpenImmersion (coverBaseB u v a₀ hu b₀ hv) := by
  haveI := coverBase_leftOpen u a₀ hu
  haveI := coverBase_rightOpen v b₀ hv
  exact (binaryGluing_open _ _).2

theorem coverBase_covered (z : (coverBase u v a₀ hu b₀ hv).carrier) :
    (∃ x, coverBaseA u v a₀ hu b₀ hv x = z) ∨ (∃ y, coverBaseB u v a₀ hu b₀ hv y = z) := by
  haveI := coverBase_leftOpen u a₀ hu
  haveI := coverBase_rightOpen v b₀ hv
  exact binaryGluing_jointly_surjective _ _ z

/-! ## The glued second level -/

/-- **The second Artin–Schreier level**, glued from the two cover charts. -/
def coverScheme : Scheme := by
  haveI := coverToA_open u a₀ hu p G
  haveI := coverToB_open u v b₀ hv p s hs M G G' hG
  exact pushout (coverToA u p G) (coverToB u v p s hs M G G' hG)

/-- The chart `Spec A[Y]/(Y^p − Y − G)`. -/
def coverAChart : Spec (.of (coverARing p G)) ⟶ coverScheme u v a₀ hu b₀ hv p s hs M G G' hG := by
  haveI := coverToA_open u a₀ hu p G
  haveI := coverToB_open u v b₀ hv p s hs M G G' hG
  exact pushout.inl _ _

/-- The chart `Spec B[V]/(V^p − s^{(p−1)M} V − G')`. -/
def coverBChart :
    Spec (.of (coverBRing p s M G')) ⟶ coverScheme u v a₀ hu b₀ hv p s hs M G G' hG := by
  haveI := coverToA_open u a₀ hu p G
  haveI := coverToB_open u v b₀ hv p s hs M G G' hG
  exact pushout.inr _ _

instance coverAChart_open : IsOpenImmersion (coverAChart u v a₀ hu b₀ hv p s hs M G G' hG) := by
  haveI := coverToA_open u a₀ hu p G
  haveI := coverToB_open u v b₀ hv p s hs M G G' hG
  exact (binaryGluing_open _ _).1

instance coverBChart_open : IsOpenImmersion (coverBChart u v a₀ hu b₀ hv p s hs M G G' hG) := by
  haveI := coverToA_open u a₀ hu p G
  haveI := coverToB_open u v b₀ hv p s hs M G G' hG
  exact (binaryGluing_open _ _).2

theorem coverCharts_cover (z : (coverScheme u v a₀ hu b₀ hv p s hs M G G' hG).carrier) :
    (∃ x, coverAChart u v a₀ hu b₀ hv p s hs M G G' hG x = z) ∨
      (∃ y, coverBChart u v a₀ hu b₀ hv p s hs M G G' hG y = z) := by
  haveI := coverToA_open u a₀ hu p G
  haveI := coverToB_open u v b₀ hv p s hs M G G' hG
  exact binaryGluing_jointly_surjective _ _ z

theorem coverCharts_agree :
    coverToA u p G ≫ coverAChart u v a₀ hu b₀ hv p s hs M G G' hG =
      coverToB u v p s hs M G G' hG ≫ coverBChart u v a₀ hu b₀ hv p s hs M G G' hG := by
  haveI := coverToA_open u a₀ hu p G
  haveI := coverToB_open u v b₀ hv p s hs M G G' hG
  exact pushout.condition

/-! ## The projection to the base -/

/-- First cover chart to `Spec A`. -/
def coverAProjection : Spec (.of (coverARing p G)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (coverARing p G)))

/-- Second cover chart to `Spec B`. -/
def coverBProjection : Spec (.of (coverBRing p s M G')) ⟶ Spec (.of B) :=
  Spec.map (CommRingCat.ofHom (algebraMap B (coverBRing p s M G')))

/-- The cover overlap to `Spec L`. -/
def coverCProjection : Spec (.of (coverCRing u p G)) ⟶ Spec (.of L) :=
  Spec.map (CommRingCat.ofHom (algebraMap L (coverCRing u p G)))

theorem coverToA_projection :
    coverToA u p G ≫ coverAProjection p G =
      coverCProjection u p G ≫ Spec.map (CommRingCat.ofHom u) := by
  simp only [coverToA, coverAProjection, coverCProjection, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, coverAOverlap_base]

theorem coverToB_projection :
    coverToB u v p s hs M G G' hG ≫ coverBProjection p s M G' =
      coverCProjection u p G ≫ Spec.map (CommRingCat.ofHom v) := by
  simp only [coverToB, coverBProjection, coverCProjection, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, coverBOverlap_base]

theorem coverProjection_gluing :
    coverToA u p G ≫ (coverAProjection p G ≫ coverBaseA u v a₀ hu b₀ hv) =
      coverToB u v p s hs M G G' hG ≫ (coverBProjection p s M G' ≫ coverBaseB u v a₀ hu b₀ hv) := by
  rw [← Category.assoc, coverToA_projection, ← Category.assoc, coverToB_projection,
    Category.assoc, Category.assoc, coverBase_glue]

/-- **The projection** of the second level to the base. -/
def coverProjection :
    coverScheme u v a₀ hu b₀ hv p s hs M G G' hG ⟶ coverBase u v a₀ hu b₀ hv := by
  haveI := coverToA_open u a₀ hu p G
  haveI := coverToB_open u v b₀ hv p s hs M G G' hG
  exact pushout.desc (coverAProjection p G ≫ coverBaseA u v a₀ hu b₀ hv)
    (coverBProjection p s M G' ≫ coverBaseB u v a₀ hu b₀ hv)
    (coverProjection_gluing u v a₀ hu b₀ hv p s hs M G G' hG)

@[simp] theorem coverAChart_projection :
    coverAChart u v a₀ hu b₀ hv p s hs M G G' hG ≫ coverProjection u v a₀ hu b₀ hv p s hs M G G' hG =
      coverAProjection p G ≫ coverBaseA u v a₀ hu b₀ hv := by
  haveI := coverToA_open u a₀ hu p G
  haveI := coverToB_open u v b₀ hv p s hs M G G' hG
  exact pushout.inl_desc _ _ _

@[simp] theorem coverBChart_projection :
    coverBChart u v a₀ hu b₀ hv p s hs M G G' hG ≫ coverProjection u v a₀ hu b₀ hv p s hs M G G' hG =
      coverBProjection p s M G' ≫ coverBaseB u v a₀ hu b₀ hv := by
  haveI := coverToA_open u a₀ hu p G
  haveI := coverToB_open u v b₀ hv p s hs M G G' hG
  exact pushout.inr_desc _ _ _

theorem coverAProjection_finite : IsFinite (coverAProjection p G) := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A (coverARing p G))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

theorem coverBProjection_finite : IsFinite (coverBProjection p s M G') := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap B (coverBRing p s M G'))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

/-! ## Cartesian squares and finiteness -/

include hu in
theorem coverA_cartesian :
    IsPullback (coverToA u p G) (coverCProjection u p G)
      (coverAProjection p G) (Spec.map (CommRingCat.ofHom u)) := by
  letI := u.toAlgebra
  letI : Algebra (coverARing p G) (coverCRing u p G) := (coverAOverlap u p G).toAlgebra
  letI : Algebra A (coverCRing u p G) := ((algebraMap L (coverCRing u p G)).comp u).toAlgebra
  letI : Module A (coverCRing u p G) := Algebra.toModule
  letI : SMul A (coverCRing u p G) := Algebra.toSMul
  letI : SMul L (coverCRing u p G) := Algebra.toSMul
  letI : IsScalarTower A L (coverCRing u p G) := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower A (coverARing p G) (coverCRing u p G) :=
    IsScalarTower.of_algebraMap_eq' (coverAOverlap_base u p G).symm
  letI : IsLocalization.Away a₀ L := hu
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (coverARing p G) (Submonoid.powers a₀))
      (coverCRing u p G) := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      coverAOverlap_localization u a₀ hu p G
  letI : Algebra.IsPushout A (coverARing p G) L (coverCRing u p G) :=
    Algebra.isPushout_of_isLocalization (Submonoid.powers a₀) L (coverARing p G)
      (coverCRing u p G)
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout A (coverARing p G) L (coverCRing u p G))

include hv in
theorem coverB_cartesian :
    IsPullback (coverToB u v p s hs M G G' hG) (coverCProjection u p G)
      (coverBProjection p s M G') (Spec.map (CommRingCat.ofHom v)) := by
  letI := v.toAlgebra
  letI : Algebra (coverBRing p s M G') (coverCRing u p G) :=
    (coverBOverlap u v p s hs M G G' hG).toAlgebra
  letI : Algebra B (coverCRing u p G) := ((algebraMap L (coverCRing u p G)).comp v).toAlgebra
  letI : Module B (coverCRing u p G) := Algebra.toModule
  letI : SMul B (coverCRing u p G) := Algebra.toSMul
  letI : SMul L (coverCRing u p G) := Algebra.toSMul
  letI : IsScalarTower B L (coverCRing u p G) := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower B (coverBRing p s M G') (coverCRing u p G) :=
    IsScalarTower.of_algebraMap_eq' (coverBOverlap_base u v p s hs M G G' hG).symm
  letI : IsLocalization.Away b₀ L := hv
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (coverBRing p s M G') (Submonoid.powers b₀))
      (coverCRing u p G) := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      coverBOverlap_localization u v b₀ hv p s hs M G G' hG
  letI : Algebra.IsPushout B (coverBRing p s M G') L (coverCRing u p G) :=
    Algebra.isPushout_of_isLocalization (Submonoid.powers b₀) L (coverBRing p s M G')
      (coverCRing u p G)
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout B (coverBRing p s M G') L (coverCRing u p G))

theorem coverProjection_affine_cartesian :
    IsPullback (coverAChart u v a₀ hu b₀ hv p s hs M G G' hG) (coverAProjection p G)
      (coverProjection u v a₀ hu b₀ hv p s hs M G G' hG) (coverBaseA u v a₀ hu b₀ hv) := by
  haveI := coverBase_leftOpen u a₀ hu
  haveI := coverBase_rightOpen v b₀ hv
  haveI := coverToA_open u a₀ hu p G
  haveI := coverToB_open u v b₀ hv p s hs M G G' hG
  exact binaryGluing_pullback_left (coverToA u p G) (coverToB u v p s hs M G G' hG)
    (Spec.map (CommRingCat.ofHom u)) (Spec.map (CommRingCat.ofHom v))
    (coverAProjection p G) (coverBProjection p s M G') (coverCProjection u p G)
    (coverProjection u v a₀ hu b₀ hv p s hs M G G' hG)
    (coverAChart_projection u v a₀ hu b₀ hv p s hs M G G' hG)
    (coverBChart_projection u v a₀ hu b₀ hv p s hs M G G' hG)
    (coverB_cartesian u v b₀ hv p s hs M G G' hG)

theorem coverProjection_infinity_cartesian :
    IsPullback (coverBChart u v a₀ hu b₀ hv p s hs M G G' hG) (coverBProjection p s M G')
      (coverProjection u v a₀ hu b₀ hv p s hs M G G' hG) (coverBaseB u v a₀ hu b₀ hv) := by
  haveI := coverBase_leftOpen u a₀ hu
  haveI := coverBase_rightOpen v b₀ hv
  haveI := coverToA_open u a₀ hu p G
  haveI := coverToB_open u v b₀ hv p s hs M G G' hG
  exact binaryGluing_pullback_right (coverToA u p G) (coverToB u v p s hs M G G' hG)
    (Spec.map (CommRingCat.ofHom u)) (Spec.map (CommRingCat.ofHom v))
    (coverAProjection p G) (coverBProjection p s M G') (coverCProjection u p G)
    (coverProjection u v a₀ hu b₀ hv p s hs M G G' hG)
    (coverAChart_projection u v a₀ hu b₀ hv p s hs M G G' hG)
    (coverBChart_projection u v a₀ hu b₀ hv p s hs M G G' hG)
    (coverA_cartesian u a₀ hu p G)

/-- **The second level is finite over the base.** -/
instance coverProjection_finite :
    IsFinite (coverProjection u v a₀ hu b₀ hv p s hs M G G' hG) :=
  property_of_binary_pullbacks (@IsFinite) (coverBaseA u v a₀ hu b₀ hv)
    (coverBaseB u v a₀ hu b₀ hv) (coverBase_covered u v a₀ hu b₀ hv)
    (coverProjection u v a₀ hu b₀ hv p s hs M G G' hG)
    (coverAChart u v a₀ hu b₀ hv p s hs M G G' hG) (coverBChart u v a₀ hu b₀ hv p s hs M G G' hG)
    (coverAProjection p G) (coverBProjection p s M G')
    (coverProjection_affine_cartesian u v a₀ hu b₀ hv p s hs M G G' hG)
    (coverProjection_infinity_cartesian u v a₀ hu b₀ hv p s hs M G G' hG)
    (coverAProjection_finite p G) (coverBProjection_finite p s M G')

end Generic

end Katz.ComponentModel
