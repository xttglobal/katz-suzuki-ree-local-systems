/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiNuScheme
import Full.CurveModel.Extension
import Suzuki.QuadraticGluedProper
import Suzuki.QuadraticGluedFiniteType
import Suzuki.QuadraticInfinityLocalRing
import Suzuki.QuadraticGluedChartPoints

/-! # Automorphisms of the Suzuki leaf curve from automorphisms of its affine algebra

`E = quadraticGluedCurve (K := K) n` (any field `K` of characteristic 2), affine chart
`iA = quadraticGluedAffineInclusion n : Spec LA ⟶ E`, `LA = ASAlgebra (quadraticASPolynomial n)`.

For `σ : LA ≃ₐ[K] LA`, `leafDeck σ : E ≅ E` is the unique automorphism with

  `leafDeck_affine : iA ≫ (leafDeck σ).hom = Spec.map (ofHom σ) ≫ iA`.

**Variance.** On the affine chart, `(leafDeck σ).hom` is `Spec σ`: pulling back functions by it is
`σ`. So `σ ↦ leafDeck σ` is contravariant: `leafDeck (σ.trans τ) = leafDeck τ ≪≫ leafDeck σ`
(`leafDeck_trans`); `(leafDeck σ).inv = (leafDeck σ.symm).hom` (`leafDeck_inv`).

Route (no formula at infinity): `Spec σ ≫ iA` extends from the dense open affine chart to `E`
(`Full.CurveModel.exists_extension`; `E` is integral and proper over `K`, and the only point
outside the chart is `∞`, whose local ring is a DVR, `quadraticInfinityLocalRing_discrete`).
Both composites with the extension for `σ⁻¹` agree with the identity on the affine chart, hence
are the identity (`ext_of_isDominant_of_isSeparated`). The automorphism fixes the `K`-point `∞`,
the only point outside the chart (`leafDeck_infinity`).
-/
noncomputable section
namespace Suzuki.ComponentModel.Deck
open Suzuki Polynomial Ladic Katz.ComponentModel CategoryTheory CategoryTheory.Limits
  AlgebraicGeometry
open Suzuki.ComponentModel.Nu (E iA LA infinity_mem_affine infinity_of_affine)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [CharP K 2] (n : ℕ)

instance leaf_isIntegral : IsIntegral (E (K := K) n) := quadraticGluedCurve_integral n

/-- The structure map of the leaf. -/
abbrev sE : E (K := K) n ⟶ Spec (.of K) := quadraticGluedCurveStructureMap n

/-- The chart at infinity of the leaf. -/
abbrev jI : Spec (.of (QuadraticInfinityAlgebra K n)) ⟶ E (K := K) n :=
  quadraticGluedInfinityInclusion n

instance jI_open : IsOpenImmersion (jI (K := K) n) :=
  quadraticGluedInfinityInclusion_isOpenImmersion n

/-- `Spec σ` on the affine chart. -/
abbrev deckSpec (σ : LA K n ≃ₐ[K] LA K n) :
    Spec (.of (LA K n)) ⟶ Spec (.of (LA K n)) :=
  Spec.map (CommRingCat.ofHom (σ : LA K n →+* LA K n))

/-! ## Points outside the affine chart -/

/-- A point outside the affine chart is `∞`: in the chart at infinity, at the prime `(z, w)`. -/
theorem not_affine (x : E (K := K) n) (hx : x ∉ Set.range (iA (K := K) n)) :
    ∃ y : Spec (.of (QuadraticInfinityAlgebra K n)), jI n y = x ∧
      y.asIdeal = quadraticInfinityIdeal n := by
  rcases binaryGluing_jointly_surjective (quadraticCurveOverlapToAffine (K := K) n)
    (quadraticCurveOverlapToInfinity n) x with ⟨y, hy⟩ | ⟨y, rfl⟩
  · exact absurd ⟨y, hy⟩ hx
  · refine ⟨y, rfl, ?_⟩
    by_cases hz : Nu.zB K n ∈ y.asIdeal
    · exact quadraticInfinity_prime_above_zero n y.asIdeal hz
    · obtain ⟨x', hx'⟩ := infinity_mem_affine n y hz
      exact absurd ⟨x', hx'⟩ hx

/-- `∞` is not in the affine chart. -/
theorem infinity_not_affine (y : Spec (.of (QuadraticInfinityAlgebra K n)))
    (hy : y.asIdeal = quadraticInfinityIdeal n) : jI n y ∉ Set.range (iA (K := K) n) := by
  rintro ⟨x, hx⟩
  apply infinity_of_affine n x y hx
  rw [hy, quadraticInfinityIdeal_eq_span]
  exact Ideal.subset_span (by simp)

/-- The local ring at `∞` is a valuation ring. -/
theorem stalk_valuationRing_infinity (y : Spec (.of (QuadraticInfinityAlgebra K n)))
    (hy : y.asIdeal = quadraticInfinityIdeal n) :
    ValuationRing ((E (K := K) n).presheaf.stalk (jI n y)) := by
  obtain rfl : y = ⟨quadraticInfinityIdeal n, inferInstance⟩ := PrimeSpectrum.ext hy
  let e : (E (K := K) n).presheaf.stalk (jI n ⟨quadraticInfinityIdeal n, inferInstance⟩) ≃+*
      QuadraticInfinityLocalRing K n :=
    (asIso ((jI n).stalkMap _) ≪≫
      Spec.stalkIso (.of (QuadraticInfinityAlgebra K n)) _).commRingCatIsoToRingEquiv
  haveI : IsDiscreteValuationRing ((E (K := K) n).presheaf.stalk
      (jI n ⟨quadraticInfinityIdeal n, inferInstance⟩)) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
  infer_instance

/-! ## The extension -/

theorem deckSpec_structure (σ : LA K n ≃ₐ[K] LA K n) :
    deckSpec n σ ≫ iA n ≫ sE n = iA n ≫ sE n := by
  rw [quadraticGluedAffineInclusion_over, quadraticASCurveStructureMap, deckSpec, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro k
  exact σ.commutes k

theorem deckSpec_symm (σ : LA K n ≃ₐ[K] LA K n) :
    deckSpec n σ ≫ deckSpec n σ.symm = 𝟙 _ := by
  rw [deckSpec, deckSpec, ← Spec.map_comp]
  convert Spec.map_id (CommRingCat.of (LA K n))
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact σ.apply_symm_apply x

/-- The generic point of the affine chart. -/
def affinePoint : quadraticASCurve (K := K) n :=
  letI := quadraticASAlgebra_isDomain (K := K) n
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (LA K n))

instance iA_isDominant : IsDominant (iA (K := K) n) := by
  exact ⟨(iA n).opensRange.2.dense ⟨_, affinePoint n, rfl⟩⟩

theorem exists_deck (σ : LA K n ≃ₐ[K] LA K n) :
    ∃ g : E (K := K) n ⟶ E (K := K) n, iA n ≫ g = deckSpec n σ ≫ iA n ∧ g ≫ sE n = sE n := by
  haveI := quadraticGluedCurveStructureMap_locallyOfFiniteType (K := K) n
  haveI := quadraticGluedCurveStructureMap_isSeparated (K := K) n
  obtain ⟨g, hg, hs⟩ := Full.CurveModel.exists_extension (sE n) (sE n)
    (quadraticGluedCurveStructureMap_existence n) (iA n).opensRange
    ⟨iA n (affinePoint n), _, rfl⟩ ((iA n).isoOpensRange.inv ≫ deckSpec n σ ≫ iA n)
    (by rw [Category.assoc, Category.assoc, deckSpec_structure,
      ← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc])
    (fun x hx => by
      obtain ⟨y, rfl, hy⟩ := not_affine n x (fun h => hx h)
      exact stalk_valuationRing_infinity n y hy)
  refine ⟨g, ?_, hs⟩
  calc iA n ≫ g = (iA n).isoOpensRange.hom ≫ ((iA n).opensRange.ι ≫ g) := by
        rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
    _ = _ := by rw [hg, Iso.hom_inv_id_assoc]

/-- The extension of `Spec σ ≫ iA`. -/
def leafExt (σ : LA K n ≃ₐ[K] LA K n) : E (K := K) n ⟶ E (K := K) n :=
  Classical.choose (exists_deck n σ)

theorem leafExt_affine (σ : LA K n ≃ₐ[K] LA K n) :
    iA n ≫ leafExt n σ = deckSpec n σ ≫ iA n :=
  (Classical.choose_spec (exists_deck n σ)).1

theorem leafExt_structure (σ : LA K n ≃ₐ[K] LA K n) : leafExt n σ ≫ sE n = sE n :=
  (Classical.choose_spec (exists_deck n σ)).2

/-- A `K`-endomorphism of the leaf is determined by its restriction to the affine chart. -/
theorem ext_affine {f g : E (K := K) n ⟶ E (K := K) n} (hf : f ≫ sE n = sE n)
    (hg : g ≫ sE n = sE n) (h : iA n ≫ f = iA n ≫ g) : f = g := by
  haveI := quadraticGluedCurveStructureMap_isSeparated (K := K) n
  exact ext_of_isDominant_of_isSeparated (sE n) (hf.trans hg.symm) (iA n) h

theorem leafExt_symm (σ : LA K n ≃ₐ[K] LA K n) : leafExt n σ ≫ leafExt n σ.symm = 𝟙 _ := by
  refine ext_affine n ?_ (Category.id_comp _) ?_
  · rw [Category.assoc, leafExt_structure, leafExt_structure]
  · rw [← Category.assoc, leafExt_affine, Category.assoc, leafExt_affine, ← Category.assoc,
      deckSpec_symm]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- **The automorphism of the leaf induced by `σ`.** -/
def leafDeck (σ : LA K n ≃ₐ[K] LA K n) : E (K := K) n ≅ E (K := K) n where
  hom := leafExt n σ
  inv := leafExt n σ.symm
  hom_inv_id := leafExt_symm n σ
  inv_hom_id := by
    have h := leafExt_symm n σ.symm
    rwa [AlgEquiv.symm_symm] at h

theorem leafDeck_hom (σ : LA K n ≃ₐ[K] LA K n) : (leafDeck n σ).hom = leafExt n σ := rfl

theorem leafDeck_inv (σ : LA K n ≃ₐ[K] LA K n) :
    (leafDeck n σ).inv = (leafDeck n σ.symm).hom := rfl

/-- **On the affine chart `leafDeck σ` is `Spec σ`.** -/
theorem leafDeck_affine (σ : LA K n ≃ₐ[K] LA K n) :
    quadraticGluedAffineInclusion n ≫ (leafDeck n σ).hom =
      Spec.map (CommRingCat.ofHom (σ : LA K n →+* LA K n)) ≫ quadraticGluedAffineInclusion n :=
  leafExt_affine n σ

/-- **`leafDeck σ` is over `K`.** -/
theorem leafDeck_structure (σ : LA K n ≃ₐ[K] LA K n) :
    (leafDeck n σ).hom ≫ quadraticGluedCurveStructureMap n = quadraticGluedCurveStructureMap n :=
  leafExt_structure n σ

/-- Uniqueness: a `K`-endomorphism which is `Spec σ` on the affine chart is `leafDeck σ`. -/
theorem leafDeck_unique (σ : LA K n ≃ₐ[K] LA K n) (g : E (K := K) n ⟶ E (K := K) n)
    (hg : quadraticGluedAffineInclusion n ≫ g =
      Spec.map (CommRingCat.ofHom (σ : LA K n →+* LA K n)) ≫ quadraticGluedAffineInclusion n)
    (hs : g ≫ quadraticGluedCurveStructureMap n = quadraticGluedCurveStructureMap n) :
    g = (leafDeck n σ).hom :=
  ext_affine n hs (leafDeck_structure n σ) (hg.trans (leafDeck_affine n σ).symm)

theorem leafDeck_refl : (leafDeck n (AlgEquiv.refl : LA K n ≃ₐ[K] LA K n)).hom = 𝟙 _ := by
  refine (leafDeck_unique n _ _ ?_ (Category.id_comp _)).symm
  have h : Spec.map (CommRingCat.ofHom
      ((AlgEquiv.refl : LA K n ≃ₐ[K] LA K n) : LA K n →+* LA K n)) = 𝟙 (Spec (.of (LA K n))) := by
    rw [← Spec.map_id]
    rfl
  rw [h, Category.comp_id]
  exact (Category.id_comp _).symm

/-- Contravariance: `(leafDeck (σ.trans τ)).hom = (leafDeck τ).hom ≫ (leafDeck σ).hom`. -/
theorem leafDeck_trans (σ τ : LA K n ≃ₐ[K] LA K n) :
    (leafDeck n (σ.trans τ)).hom = (leafDeck n τ).hom ≫ (leafDeck n σ).hom := by
  refine (leafDeck_unique n _ _ ?_ ?_).symm
  · rw [← Category.assoc, leafDeck_affine, Category.assoc, leafDeck_affine, ← Category.assoc,
      ← Spec.map_comp]
    rfl
  · rw [Category.assoc, leafDeck_structure, leafDeck_structure]

/-! ## The point at infinity -/

/-- The rational point at infinity `(z, w) = (0, 0)` of the chart at infinity. -/
abbrev infinityPt : Spec (CommRingCat.of K) ⟶ quadraticGluedCurve (K := K) n :=
  quadraticGluedInfinityChartPoint n (quadraticInfinityPoint n (0 : K) 0 (by simp))

theorem spec_field_subsingleton (z w : Spec (CommRingCat.of K)) : z = w :=
  PrimeSpectrum.ext ((Ideal.eq_bot_of_prime _).trans (Ideal.eq_bot_of_prime _).symm)

/-- A ring map `R → K` sending the point of `Spec K` to `p` kills `p`. -/
theorem kill {R : Type} [CommRing R] (φ : CommRingCat.of R ⟶ CommRingCat.of K)
    (p : Spec (.of R)) (hp : Spec.map φ (IsLocalRing.closedPoint K) = p) (x : R)
    (hx : x ∈ p.asIdeal) : φ.hom x = 0 := by
  rw [← hp] at hx
  have h' : φ.hom x ∈ (IsLocalRing.closedPoint K).asIdeal := hx
  rwa [Ideal.eq_bot_of_prime (IsLocalRing.closedPoint K).asIdeal, Ideal.mem_bot] at h'

/-- A `K`-point of the leaf at `∞` is `infinityPt`. -/
theorem eq_infinityPt (g : Spec (CommRingCat.of K) ⟶ E (K := K) n)
    (hg : g ≫ sE n = 𝟙 _)
    (y : Spec (.of (QuadraticInfinityAlgebra K n))) (hy : y.asIdeal = quadraticInfinityIdeal n)
    (hgy : g (IsLocalRing.closedPoint K) = jI n y) : g = infinityPt n := by
  let pt : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  have hr : Set.range g ⊆ Set.range (jI n) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨y, by rw [spec_field_subsingleton z pt]; exact hgy.symm⟩
  set l := IsOpenImmersion.lift (jI n) g hr
  have hl : l ≫ jI n = g := IsOpenImmersion.lift_fac _ _ _
  have hlpt : l pt = y := (jI n).isOpenEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply, hl]; exact hgy)
  set φ := Spec.preimage l
  have hφ : Spec.map φ = l := Spec.map_preimage l
  have hK : CommRingCat.ofHom (algebraMap K (QuadraticInfinityAlgebra K n)) ≫ φ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ, Spec.map_id, ← hg, ← hl, Category.assoc,
      quadraticGluedInfinityInclusion_over]
    rfl
  let ψ : QuadraticInfinityAlgebra K n →ₐ[K] K :=
    { φ.hom with
      commutes' := fun k => by
        have := congrArg (fun f => f.hom k) hK
        simpa using this }
  have hψ : ψ = quadraticInfinityPoint n (0 : K) 0 (by simp) := by
    have hmem : ∀ x ∈ quadraticInfinityIdeal (K := K) n, φ.hom x = 0 := fun x hx =>
      kill φ y (by rw [hφ]; exact hlpt) x (by rw [hy]; exact hx)
    rw [quadraticInfinityIdeal_eq_span] at hmem
    apply quadraticInfinity_algHom_ext
    · rw [quadraticInfinityPoint_Z]
      exact hmem _ (Ideal.subset_span (by simp))
    · rw [quadraticInfinityPoint_W]
      exact hmem _ (Ideal.subset_span (by simp))
  rw [← hl, ← hφ]
  change _ = Spec.map _ ≫ _
  rw [← hψ]
  rfl

/-- `∞` as a point of the chart at infinity. -/
theorem infinityPt_apply :
    ∃ y : Spec (.of (QuadraticInfinityAlgebra K n)),
      y.asIdeal = quadraticInfinityIdeal n ∧ infinityPt n (IsLocalRing.closedPoint K) = jI n y := by
  refine ⟨Spec.map (CommRingCat.ofHom
    (quadraticInfinityPoint (K := K) n (0 : K) 0 (by simp)).toRingHom)
    (IsLocalRing.closedPoint K), ?_, rfl⟩
  apply quadraticInfinity_prime_above_zero
  have h : (quadraticInfinityPoint (K := K) n (0 : K) 0 (by simp)) (quadraticInfinityZ n) ∈
      (IsLocalRing.closedPoint K).asIdeal := by
    rw [quadraticInfinityPoint_Z]
    exact Ideal.zero_mem _
  exact h

/-- **`leafDeck σ` fixes the point at infinity.** -/
theorem leafDeck_infinity (σ : LA K n ≃ₐ[K] LA K n) :
    infinityPt n ≫ (leafDeck n σ).hom = infinityPt n := by
  obtain ⟨y, hy, hpy⟩ := infinityPt_apply (K := K) n
  have hout : (leafDeck n σ).hom (jI n y) ∉ Set.range (iA (K := K) n) := by
    rintro ⟨a, ha⟩
    apply infinity_not_affine n y hy
    refine ⟨deckSpec n σ.symm a, ?_⟩
    have h1 : (leafDeck n σ).inv ((leafDeck n σ).hom (jI n y)) = jI n y := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    have h2 := congrArg (fun f => f a) (leafDeck_affine n σ.symm)
    calc iA n (deckSpec n σ.symm a) = (iA n ≫ (leafDeck n σ.symm).hom) a := h2.symm
      _ = (leafDeck n σ).inv (iA n a) := rfl
      _ = jI n y := by rw [ha, h1]
  obtain ⟨y', hy', hy'y⟩ := not_affine n _ hout
  have hyy : y' = y := PrimeSpectrum.ext (hy'y.trans hy.symm)
  apply eq_infinityPt n _ ?_ y hy
  · rw [Scheme.Hom.comp_apply, hpy, ← hy', hyy]
  · rw [Category.assoc, leafDeck_structure]
    exact (quadraticGluedInfinityChartPoint_over n _).trans (by rw [← Spec.map_id]; rfl)

end Suzuki.ComponentModel.Deck

#print axioms Suzuki.ComponentModel.Deck.leafDeck
#print axioms Suzuki.ComponentModel.Deck.leafDeck_affine
#print axioms Suzuki.ComponentModel.Deck.leafDeck_structure
#print axioms Suzuki.ComponentModel.Deck.leafDeck_unique
#print axioms Suzuki.ComponentModel.Deck.leafDeck_trans
#print axioms Suzuki.ComponentModel.Deck.leafDeck_infinity
