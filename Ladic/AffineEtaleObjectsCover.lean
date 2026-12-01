/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.EtaleSliceEquivalence
import Mathlib.CategoryTheory.Sites.CoversTop.Basic

/-! Affine etale objects cover the small etale site of every scheme. The
cover of each object is constructed from that object's affine open cover. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def affineEtaleObjectsCover (X : Scheme.{u}) :
    {U : X.Etale // IsAffine U.left} → X.Etale := Subtype.val

instance affineEtaleObjectsCover_isAffine (X : Scheme.{u})
    (i : {U : X.Etale // IsAffine U.left}) :
    IsAffine (affineEtaleObjectsCover X i).left := i.property

theorem affineEtaleObjectsCover_coversTop (X : Scheme.{u}) :
    (smallEtaleTopology X).CoversTop (affineEtaleObjectsCover X) := by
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
  haveI : IsAffine (V i).left := inferInstanceAs (IsAffine (C.X i))
  exact ⟨⟨V i, inferInstance⟩, ⟨𝟙 (V i)⟩⟩

end Ladic
