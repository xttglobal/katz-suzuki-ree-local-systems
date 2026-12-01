/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossInvariantMaps
import ReeFourierGrossTotalProjection

/-! The affine semilinear lift and the geometric-point lift on the
Cartesian Fourier cover have the same action on the common open. -/

noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
open Katz.GaussChartSpecialization Ree.InfinityChart Ree.LaurentTower
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private theorem specMap_fixed {A B : Type} [CommRing A] [CommRing B]
    (r : A →+* B) (σ : B →+* B) (h : σ.comp r = r) :
    Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (CommRingCat.ofHom r) =
      Spec.map (CommRingCat.ofHom r) := by
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

variable {F K : Type} [Field F] [CharP F 3] [Field K] [CharP K 3] [Algebra F K]
variable (n : ℕ) (s η : Kˣ) (σ : K ≃+* K)
variable (hs : σ (s : K) = ((η * s : Kˣ) : K)) (hη : η ^ (q n - 1) = 1)

private abbrev U₀ := (originalLocalFourierProductCover n s).left
private abbrev j := originalGeometryFibreOpen n (s : K) s.ne_zero
private abbrev l := (originalLocalFourierProductProperCommonOpenIso n s).hom
private abbrev α := originalGeometryProductRingAction n σ s η hs hη

private theorem toTotal_quadratic :
    localProductToTotal (F := F) n s ≫ (prod.fst : totalQ F n ⨯ totalY F n ⟶ totalQ F n).left =
      l n s ≫ Spec.map (CommRingCat.ofHom (originalOverlapQuadraticTotalRingMap (F := F) n s)) := by
  have project := localQuadraticTotalRingMap_projection (F := F) n s
  unfold QuadProjection at project
  rw [localProductToTotal_fst]
  unfold localQuadraticFibreIso totalQ integrationMorphism
  rw [project, ← overlapQuadratic_projection, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  unfold originalOverlapQuadraticTotalRingMap localQuadraticTotalRingMap
  rfl

private theorem toTotal_cubic :
    localProductToTotal (F := F) n s ≫ (prod.snd : totalQ F n ⨯ totalY F n ⟶ totalY F n).left =
      l n s ≫ Spec.map (CommRingCat.ofHom (originalOverlapCubicTotalRingMap (F := F) n s)) := by
  rw [localProductToTotal_snd, localCubicTotalRingMap_projection, ← overlapCubic_projection,
    Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

private theorem commutingProjection {U O T B : Scheme}
    (a : U ⟶ U) (l : U ⟶ O) (σ : O ⟶ O) (g : U ⟶ T) (π : T ⟶ B) (r : O ⟶ B)
    (h₀ : a ≫ l = l ≫ σ) (h₁ : g ≫ π = l ≫ r) (h₂ : σ ≫ r = r) :
    (a ≫ g) ≫ π = g ≫ π := by
  rw [Category.assoc, h₁, ← Category.assoc, h₀, Category.assoc, h₂]

theorem originalOpenInertia_toTotal (fixedF : ∀ x : F, σ (algebraMap F K x) = algebraMap F K x)
    (a : CompactPairAut (j n s))
    (ha : a.affine.hom = Spec.map (CommRingCat.ofHom (α n s η σ hs hη).toRingHom))
    (a₀ : U₀ n s ≅ U₀ n s)
    (h₀ : a₀.hom ≫ fillingOpen n s = fillingOpen n s ≫ a.affine.hom) :
    a₀.hom ≫ localProductToTotal (F := F) n s = localProductToTotal (F := F) n s := by
  let Q := totalQ F n
  let Y := totalY F n
  have hAct := overlapInertiaRingMap_action n s η σ hs hη a ha a₀ h₀
  have hQ := commutingProjection a₀.hom (l n s) _ (localProductToTotal (F := F) n s)
    (prod.fst : Q ⨯ Y ⟶ Q).left _ hAct (toTotal_quadratic (F := F) n s)
    (specMap_fixed _ _ (originalOverlapQuadraticTotalRingMap_fixed n s η σ hs hη fixedF))
  have hY := commutingProjection a₀.hom (l n s) _ (localProductToTotal (F := F) n s)
    (prod.snd : Q ⨯ Y ⟶ Y).left _ hAct (toTotal_cubic (F := F) n s)
    (specMap_fixed _ _ (originalOverlapCubicTotalRingMap_fixed n s η σ hs hη fixedF))
  apply (cancel_mono (proetaleProdIsoPullback Q Y).hom).mp
  apply pullback.hom_ext
  · simpa only [Category.assoc, proetaleProdIsoPullback_hom_fst] using hQ
  · simpa only [Category.assoc, proetaleProdIsoPullback_hom_snd] using hY

end Ree.FourierGrossStalk
