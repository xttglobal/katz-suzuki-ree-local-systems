/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NeighborhoodEtaleRetraction
public import Ladic.StrictHenselianEtaleSection
public import Ladic.HenselianWStrictAscent

@[expose] public section
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Arbitrary products of fields have coordinatewise generalized inverses. -/
theorem fieldProduct_generalized_inverses {ι : Type u} (K : ι → Type u)
    [∀ i, Field (K i)] (a : ∀ i, K i) : ∃ b : ∀ i, K i, a * a * b = a := by
  refine ⟨fun i => (a i)⁻¹, ?_⟩
  funext i
  change a i * a i * (a i)⁻¹ = a i
  by_cases hi : a i = 0
  · simp only [hi, mul_zero, zero_mul]
  · rw [mul_assoc, mul_inv_cancel₀ hi, mul_one]

/-- The neighborhood colimit of a product of separably closed fields is
w-strictly local. The product itself need not be flat over R. -/
theorem etaleNeighborhoodColimit_fieldProduct_wStrictLocal (R : Type u) [CommRing R]
    {ι : Type u} (K : ι → Type u) [∀ i, Field (K i)] [∀ i, Algebra R (K i)]
    [∀ i, IsSepClosed (K i)] : IsWStrictLocalRing (etaleNeighborhoodColimit R (∀ i, K i)) := by
  classical
  let S := ∀ i, K i
  let H := etaleNeighborhoodColimit R S
  let ev := (etaleNeighborhoodEvaluation R S).hom
  have hS : IsWLocalRing S := isWLocalRing_of_pure_ideals S
    (pure_ideals_of_generalized_inverses S (fieldProduct_generalized_inverses K))
  refine ⟨etaleNeighborhoodColimit_wLocal_of_generalized_inverses R S
    (fieldProduct_generalized_inverses K), ?_⟩
  intro A _ _ _ _
  letI : Algebra R A := Algebra.compHom A (algebraMap R H)
  haveI : IsScalarTower R H A := .of_algebraMap_eq (fun _ => rfl)
  let φ (i : ι) : H →ₐ[R] K i := (Pi.evalAlgHom R K i).comp ev
  letI (i : ι) : Algebra H (K i) := (φ i).toRingHom.toAlgebra
  haveI (i : ι) : IsScalarTower R H (K i) :=
    .of_algebraMap_eq (fun r => ((φ i).commutes r).symm)
  have hp (i : ι) : Nonempty (A →ₐ[H] K i) := by
    obtain ⟨g⟩ := sepClosed_etale_nonempty_algHom (K i) ((K i) ⊗[H] A)
    exact ⟨(g.restrictScalars H).comp Algebra.TensorProduct.includeRight⟩
  let g (i : ι) : A →ₐ[H] K i := Classical.choice (hp i)
  let f : A →ₐ[R] S := AlgHom.pi (fun i => (g i).restrictScalars R)
  apply etaleNeighborhood_etale_retraction_of_point R S A hS.2 f
  ext x i
  exact (g i).commutes x

end Ladic
