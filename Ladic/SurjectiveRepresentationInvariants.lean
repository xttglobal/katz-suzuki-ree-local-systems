/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RepresentationTheory.Invariants

/-! Surjective change of acting group preserves the invariant subspace,
including the conjugation action on linear homomorphisms. -/

@[expose] public noncomputable section
namespace Ladic
open Representation
variable {k G H V W : Type*} [CommRing k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem representationInvariants_comp_surjective (ρ : Representation k G V)
    (φ : H →* G) (hφ : Function.Surjective φ) :
    Representation.invariants (ρ.comp φ) = Representation.invariants ρ := by
  ext v
  change (∀ h, ρ (φ h) v = v) ↔ ∀ g, ρ g v = v
  constructor
  · intro hv g
    obtain ⟨h, rfl⟩ := hφ g
    exact hv h
  · intro hv h
    exact hv (φ h)

theorem representationLinHom_comp (ρ : Representation k G V) (σ : Representation k G W)
    (φ : H →* G) :
    Representation.linHom (ρ.comp φ) (σ.comp φ) = (Representation.linHom ρ σ).comp φ := by
  apply MonoidHom.ext
  intro h
  apply LinearMap.ext
  intro f
  simp only [Representation.linHom_apply, MonoidHom.comp_apply, map_inv]

theorem representationLinHomInvariants_comp_surjective
    (ρ : Representation k G V) (σ : Representation k G W)
    (φ : H →* G) (hφ : Function.Surjective φ) :
    Representation.invariants (Representation.linHom (ρ.comp φ) (σ.comp φ)) =
      Representation.invariants (Representation.linHom ρ σ) := by
  rw [representationLinHom_comp]
  exact representationInvariants_comp_surjective _ φ hφ

end Ladic
