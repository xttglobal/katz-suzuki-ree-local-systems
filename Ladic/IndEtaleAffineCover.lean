/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineProetalePresentation

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- An object represented by an ind-étale algebra, allowing isomorphism
in the small site rather than a chosen spectrum. -/
def IsIndEtaleAffineObject (R : Type u) [CommRing R] (U : (Spec (.of R)).ProEt) : Prop :=
  ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (hi : IsIndEtale R B),
    letI := indEtale_weaklyEtale R B hi
    Nonempty (U ≅ affineProetaleObject R B)

/-- Every affine small-site object over an affine base has a singleton
covering refinement by an ind-étale affine object. -/
theorem proetale_affine_exists_indEtale_cover (R : Type u) [CommRing R]
    (U : (Spec (.of R)).ProEt) [IsAffine U.left] :
    ∃ (V : (Spec (.of R)).ProEt) (f : V ⟶ U), IsIndEtaleAffineObject R V ∧
      Sieve.generate (Presieve.singleton f) ∈ ProEt.topology (Spec (.of R)) U := by
  obtain ⟨B, hB, hRB, hwB, ⟨e⟩⟩ := proetale_affine_exists_algebra R U
  letI := hB
  letI := hRB
  haveI := hwB
  obtain ⟨T, hT, hRT, hBT, ht, hi, hBi, hf, hw, hc⟩ := affineProetale_exists_indEtale_cover R B
  letI := hT
  letI := hRT
  letI := hBT
  haveI := ht
  haveI := indEtale_weaklyEtale R T hi
  let V := affineProetaleObject R T
  let g := affineProetaleMap R B T
  have hc' : Sieve.ofArrows (fun _ : Unit => V) (fun _ => g) ∈
      ProEt.topology (Spec (.of R)) (affineProetaleObject R B) := by
    change Sieve.generate (Presieve.ofArrows _ _) ∈ _
    rw [Presieve.ofArrows_of_unique]
    exact hc
  have hpull := (ProEt.topology (Spec (.of R))).pullback_stable e.hom hc'
  rw [Sieve.pullback_ofArrows_of_iso] at hpull
  refine ⟨V, g ≫ e.inv, ⟨T, hT, hRT, hi, ⟨Iso.refl _⟩⟩, ?_⟩
  change Sieve.generate (Presieve.ofArrows _ _) ∈ _ at hpull
  rw [Presieve.ofArrows_of_unique] at hpull
  exact hpull

end Ladic
