/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTorusNormalizationSource
import Suzuki.BruhatDecomposition

/-! A faithful action of the matrix Suzuki group on the explicit
quotient field extension gives the entire Galois group. Restriction
to the integral closure gives the deck action on the affine cover. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory AlgebraicGeometry Ladic GrossMonodromy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "k" => GeometricConstants
local notation "T" => LaurentPolynomial k
local notation "t₀" => inverseTorusUnit k
variable (n : ℕ)
local notation "Q" => quotientField n
local notation "K" => FieldModel n
local notation "S" => EtaleMonicEquation.Ring (zStage n t₀)
local notation "Y₀" => planeTorusCover n

local instance : Algebra T K := torusPlaneAlgebra n

private def chartDeckIso (σ : S ≃ₐ[T] S) : Aut Y₀ :=
  MorphismProperty.Over.isoMk (Scheme.Spec.mapIso σ.symm.toRingEquiv.toCommRingCatIso.op) (by
    change Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫ planeTorusMap n t₀ = planeTorusMap n t₀
    rw [planeTorusMap_spec,←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext σ.symm.toAlgHom.comp_algebraMap))

def chartDeckAction : (S ≃ₐ[T] S) →* Aut Y₀ where
  toFun := chartDeckIso n
  map_one' := by
    apply Iso.ext
    apply MorphismProperty.Over.Hom.ext
    exact Spec.map_id _
  map_mul' a b := by
    apply Iso.ext
    apply MorphismProperty.Over.Hom.ext
    change Spec.map (CommRingCat.ofHom (a*b).symm.toRingHom) =
      Spec.map (CommRingCat.ofHom b.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom a.symm.toRingHom)
    rw [←Spec.map_comp]
    rfl

def planeFieldDeck : (K ≃ₐ[Q] K) →* Aut Y₀ :=
  (chartDeckAction n).comp (restrictPlaneAutomorphism n).toMonoidHom

theorem planeFieldDeck_generic (σ : K ≃ₐ[Q] K) :
    planeGenericPoint n ≫ (planeFieldDeck n σ).hom.left =
      Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫ planeGenericPoint n := by
  change Spec.map (CommRingCat.ofHom (evalZStage n).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (restrictPlaneAutomorphism n σ).symm.toRingHom) =
    Spec.map _ ≫ Spec.map _
  rw [←Spec.map_comp,←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (congrArg (evalZStage n) (DFunLike.congr_fun (map_inv (restrictPlaneAutomorphism n) σ).symm x)).trans
    (restrictPlaneAutomorphism_apply n σ⁻¹ x)

variable (a : G n →* (FieldModel n ≃ₐ[quotientField n] FieldModel n)) (faithful : Function.Injective a)

include faithful in
theorem planeAction_card (hn : 1 ≤ n) : Nat.card (K ≃ₐ[Q] K) = Module.finrank Q K := by
  apply le_antisymm (by rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le)
  have h := Nat.card_le_card_of_injective a faithful
  rw [quotient_degree]
  rw [suzukiSimpleGroup_card hn] at h
  simpa only [mul_comm (q n ^ 2 + 1) (q n ^ 2)] using h

include faithful in
theorem planeAction_galois (hn : 1 ≤ n) : IsGalois Q K := IsGalois.of_card_aut_eq_finrank Q K (planeAction_card n a faithful hn)

include faithful in
theorem planeAction_bijective (hn : 1 ≤ n) : Function.Bijective a := by
  have hcard : Nat.card (G n) = Nat.card (K ≃ₐ[Q] K) := by
    rw [planeAction_card n a faithful hn,quotient_degree,suzukiSimpleGroup_card hn]
    ring
  exact (Nat.bijective_iff_injective_and_card a).mpr ⟨faithful,hcard⟩

end Suzuki.GrossPlane
