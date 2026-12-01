/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic

/-! Epimorphisms of abelian sheaves can be checked on covering slices. -/

@[expose] public noncomputable section
open CategoryTheory Limits Opposite
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

theorem abSheaf_over_preservesEpimorphisms (U : C) :
    (J.overPullback Ab.{max u v} U).PreservesEpimorphisms := by
  constructor
  intro F G φ hφ
  letI : Sheaf.IsLocallySurjective φ :=
    (Sheaf.isLocallySurjective_iff_epi' Ab.{max u v} φ).mpr hφ
  letI : Sheaf.IsLocallySurjective ((J.overPullback Ab.{max u v} U).map φ) := by
    constructor
    intro V s
    exact J.overEquiv_symm_mem_over V (Presheaf.imageSieve φ.hom s)
      (Presheaf.imageSieve_mem J φ.hom s)
  infer_instance

/-- Local surjectivity on a family of slices covering the terminal sheaf
implies local surjectivity on the entire site. -/
theorem abSheaf_epi_of_coversTop {ι : Type*} {U : ι → C}
    (hU : J.CoversTop U) {F G : Sheaf J Ab.{max u v}} (φ : F ⟶ G)
    (hφ : ∀ i, Epi ((J.overPullback Ab.{max u v} (U i)).map φ)) : Epi φ := by
  apply (Sheaf.isLocallySurjective_iff_epi' Ab.{max u v} φ).mp
  constructor
  intro V s
  apply J.transitive (hU V) (Presheaf.imageSieve φ.hom s)
  rintro W f ⟨i, ⟨g⟩⟩
  rw [Presheaf.pullback_imageSieve]
  let ψ := (J.overPullback Ab.{max u v} (U i)).map φ
  letI : Sheaf.IsLocallySurjective ψ :=
    (Sheaf.isLocallySurjective_iff_epi' Ab.{max u v} ψ).mpr (hφ i)
  have hs := Presheaf.imageSieve_mem (J.over (U i)) ψ.hom
    (U := op (Over.mk g)) (G.obj.map f.op s)
  change (Sieve.overEquiv (Over.mk g)).symm
    (Presheaf.imageSieve φ.hom (G.obj.map f.op s)) ∈ J.over (U i) (Over.mk g) at hs
  have hs' := (J.mem_over_iff _).mp hs
  rw [OrderIso.apply_symm_apply] at hs'
  exact hs'

end Ladic
