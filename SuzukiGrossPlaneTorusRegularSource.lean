/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTorusDeckSource
import SuzukiGrossPlaneGenericPointsSource

/-! The ordinary faithful field action gives a regular action on the
wild geometric fiber of the explicit connected torus cover. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory AlgebraicGeometry GrossMonodromy Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem embeddingsRegular {Q K Ω : Type} [Field Q] [Field K] [Field Ω]
    [Algebra Q K] [Algebra Q Ω] [Normal Q K] (i : K →ₐ[Q] Ω) :
    Function.Bijective (fun σ : K ≃ₐ[Q] K => i.comp σ.symm.toAlgHom) := by
  letI : Algebra K Ω := i.toRingHom.toAlgebra
  letI : IsScalarTower Q K Ω := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  let d := (Normal.algHomEquivAut (E := K) Q Ω).symm
  exact d.bijective.comp (Equiv.inv (K ≃ₐ[Q] K)).bijective

local notation "k" => GeometricConstants
local notation "F" => LaurentSeries k
variable (n : ℕ) {Ω : Type} [Field Ω] [Algebra F Ω]
local notation "Q" => quotientField n
local notation "K" => FieldModel n
local notation "Y₀" => planeTorusCover n
local instance : Algebra Q F := quotientCompletionAlgebra n
abbrev wildTargetAlgebra : Algebra Q Ω := ((algebraMap F Ω).comp (algebraMap Q F)).toAlgebra
local instance : Algebra Q Ω := wildTargetAlgebra n
local notation "ξ" => wildPoint («k» := k) (Ω := Ω)

theorem wildTargetPoint : Spec.map (CommRingCat.ofHom (algebraMap Q Ω)) ≫ quotientGenericPoint n = ξ := by
  change Spec.map (CommRingCat.ofHom (algebraMap Q F) ≫ CommRingCat.ofHom (algebraMap F Ω)) ≫ _ = _
  rw [Spec.map_comp,Category.assoc,complete_generic_point]

def wildEmbeddingEquiv : (K →ₐ[Q] Ω) ≃ (torusFiber ξ).obj Y₀ :=
  genericPointEquiv Y₀ (quotientGenericPoint n) (planeGenericPoint n) (planeGenericSquare n) ξ (wildTargetPoint n)

theorem wildEmbeddingEquiv_deck (f : K →ₐ[Q] Ω) (g : K ≃ₐ[Q] K) :
    (torusFiber ξ).map (planeFieldDeck n g).hom (wildEmbeddingEquiv n f) =
      wildEmbeddingEquiv n (f.comp g.symm.toAlgHom) := by
  apply Subtype.ext
  change (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ planeGenericPoint n) ≫ _ =
    Spec.map (CommRingCat.ofHom (f.comp g.symm.toAlgHom).toRingHom) ≫ _
  rw [Category.assoc,planeFieldDeck_generic,←Category.assoc,←Spec.map_comp]
  rfl

theorem planeTorusRegular (hn : 1 ≤ n) (a : G n →* (K ≃ₐ[Q] K)) (faithful : Function.Injective a)
    (p : (torusFiber ξ).obj Y₀) : torsorRegular ξ Y₀ ((planeFieldDeck n).comp a) p := by
  letI := planeAction_galois n a faithful hn
  let f := (wildEmbeddingEquiv n).symm p
  have hp : wildEmbeddingEquiv n f = p := (wildEmbeddingEquiv n).apply_symm_apply p
  have hb := (wildEmbeddingEquiv n).bijective.comp ((embeddingsRegular f).comp (planeAction_bijective n a faithful hn))
  apply (congrArg Function.Bijective (funext (fun g : G n => ?_))).mp hb
  change wildEmbeddingEquiv n (f.comp (a g).symm.toAlgHom) = (torusFiber ξ).map (planeFieldDeck n (a g)).hom p
  rw [←wildEmbeddingEquiv_deck,hp]

end Suzuki.GrossPlane
