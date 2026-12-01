/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AffineEtaleObjectsCover

/-! Spec-valued etale objects cover the entire small etale site. Every
object is refined using its affine open cover, whose source schemes are
spectra. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def specEtaleObjectsCover (X : Scheme.{u}) :
    (Σ R : CommRingCat.{u}, {U : X.Etale // U.left = Spec R}) → X.Etale :=
  fun i => i.2.val

theorem specEtaleObjectsCover_coversTop (X : Scheme.{u}) :
    (smallEtaleTopology X).CoversTop (specEtaleObjectsCover X) := by
  intro U
  let C := U.left.affineCover
  let V (i : C.I₀) : X.Etale := Etale.mk (C.f i ≫ U.hom)
  let f (i : C.I₀) : V i ⟶ U := MorphismProperty.Over.homMk (C.f i)
  have hc : Sieve.ofArrows V f ∈ smallEtaleTopology X U := by
    apply (ofArrows_mem_smallEtaleTopology_iff f).mpr
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, y, hy⟩ := C.exists_eq x
    exact Set.mem_iUnion.mpr ⟨i, y, hy⟩
  apply (smallEtaleTopology X).superset_covering _ hc
  apply (Sieve.generate_le_iff _ _).mpr
  rintro W g ⟨i⟩
  have hs : ∃ R : CommRingCat.{u}, (V i).left = Spec R := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ := hs
  exact ⟨⟨R, ⟨V i, hR⟩⟩, ⟨𝟙 (V i)⟩⟩

end Ladic
