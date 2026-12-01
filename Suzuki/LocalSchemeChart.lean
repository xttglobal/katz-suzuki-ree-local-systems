/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.OpenPushoutPoints

/-! A morphism from the spectrum of a local ring lies in any open chart
containing the image of its closed point. In particular, maps to an open
pushout factor through one of its two charts. -/

namespace Suzuki

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {X Y : Scheme.{u}}

theorem specLocal_range_subset_open (f : Spec (CommRingCat.of R) ⟶ X) (U : X.Opens)
    (hf : f (IsLocalRing.closedPoint R) ∈ U) : Set.range f ⊆ U := by
  rintro _ ⟨x, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint x).map f.continuous).mem_open U.isOpen hf

theorem specLocal_range_subset_openImmersion (j : Y ⟶ X) [IsOpenImmersion j]
    (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : f (IsLocalRing.closedPoint R) ∈ Set.range j) : Set.range f ⊆ Set.range j :=
  specLocal_range_subset_open f ⟨Set.range j, j.isOpenEmbedding.isOpen_range⟩ hf

theorem specLocal_factors_openImmersion (j : Y ⟶ X) [IsOpenImmersion j]
    (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : f (IsLocalRing.closedPoint R) ∈ Set.range j) :
    ∃ g : Spec (CommRingCat.of R) ⟶ Y, g ≫ j = f :=
  ⟨IsOpenImmersion.lift j f (specLocal_range_subset_openImmersion j f hf),
    IsOpenImmersion.lift_fac _ _ _⟩

theorem specLocal_openPushout_factor {U X Y : Scheme.{u}}
    (f : U ⟶ X) (g : U ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]
    (k : Spec (CommRingCat.of R) ⟶ pushout f g) :
    (∃ a : Spec (CommRingCat.of R) ⟶ X, a ≫ pushout.inl f g = k) ∨
    (∃ b : Spec (CommRingCat.of R) ⟶ Y, b ≫ pushout.inr f g = k) := by
  haveI : IsOpenImmersion (pushout.inl f g) := by
    change IsOpenImmersion (colimit.ι (span f g) WalkingSpan.left)
    infer_instance
  haveI : IsOpenImmersion (pushout.inr f g) := by
    change IsOpenImmersion (colimit.ι (span f g) WalkingSpan.right)
    infer_instance
  obtain ha | hb := openPushout_point_cases f g (k (IsLocalRing.closedPoint R))
  · exact Or.inl (specLocal_factors_openImmersion (pushout.inl f g) k ha)
  · exact Or.inr (specLocal_factors_openImmersion (pushout.inr f g) k hb)

end Suzuki
