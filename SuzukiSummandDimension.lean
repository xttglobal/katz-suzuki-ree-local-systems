/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiFourierCoverInclusion
import SuzukiOuterCodimension

/-! Apply the intersection argument to a geometric-point summand.
The index can be any family of geometric automorphisms of the point. -/
noncomputable section
namespace Suzuki.CoverInclusion
open CategoryTheory AlgebraicGeometry Ladic Polynomial

variable {k : Type} [Field k] [CharP k 2] {Y : Scheme}
  (f : W₂ k[X][X]) (ℓ : ℕ) [Fact ℓ.Prime] (b : Y ⟶ Spec (.of k[X]))
local notation "E" => (fourthCoefficientField ℓ : Type)
def geomV := (pointSections E b).obj (V f ℓ)

def geometricEnd (g : Y ⟶ Y) (hg : g ≫ b = b) : Module.End E (geomV f ℓ b) :=
  ((pointAction ℓ b g hg).app (V f ℓ)).hom

theorem fixed_by_dimension (n : ℕ) (hn : 1 ≤ n)
    {G : Type*} [Group G] (ρ : Representation E G (geomV f ℓ b)) [ρ.IsIrreducible]
    (N : Subgroup G) [N.Normal] {ι : Type*} (index : N → ι)
    (g : ι → (Y ⟶ Y)) (hg : ∀ s, g s ≫ b = b)
    {H : Type*} [AddCommGroup H] [Module E H] (T : ι → Module.End E H)
    (onPoint : ∀ a : N, ρ a.val = geometricEnd f ℓ b (g (index a)) (hg (index a)))
    (embed : Embeds f ℓ b g hg T) (rank : Module.finrank E (geomV f ℓ b) = D n)
    (ambient : FiniteDimensional E H ∧ Module.finrank E H = 2 * D n + (e n - 1))
    (geometric : ι → Prop) (lifts : ∀ a : N, geometric (index a))
    (outer : ∃ W : Submodule E H, Module.finrank E W = 2 * D n ∧
      ∀ i, geometric i → ∀ y ∈ W, T i y = y) :
    ∀ (a : N) (x : geomV f ℓ b), ρ a.val x = x := by
  obtain ⟨W, hW, fixed⟩ := outer
  exact fixed_of_restricted_embeddings n hn ρ N index (fun a => geometricEnd f ℓ b (g a) (hg a))
    T onPoint embed ⟨W, hW, fun a => fixed _ (lifts a)⟩ rank ambient

end Suzuki.CoverInclusion
