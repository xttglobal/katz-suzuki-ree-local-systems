/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleCoverGeneration
public import Ladic.IndEtaleLocalization
public import Ladic.ClosedNeighborhoodSplitCover

@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The finite closed-neighborhood cover on the ind-etale algebra site
over the original base. One piece is split and its extended closed ideal
is Jacobson; the other pieces lie entirely off the closed locus. This
packages the cover used in Stacks 0987 and the closed localization
argument, without changing the ambient base ring. -/
theorem indEtale_closedNeighborhood_cover (R : Type u) [CommRing R]
    (I : Ideal R) (hI : I.FG) (A : IndEtaleAlgebra R)
    (hA : HasSplitWeaklyEtaleCovers A.obj) :
    ∃ (κ : Type u) (_ : Finite κ) (B : κ → IndEtaleAlgebra R) (q : ∀ i, A ⟶ B i),
      Sieve.ofArrows (fun i => op (B i)) (fun i => (q i).op) ∈
        indEtaleAlgebraTopology R (op A) ∧
      ∀ i, (HasSplitWeaklyEtaleCovers (B i).obj ∧
          I.map (algebraMap R (B i).obj) ≤ Ideal.jacobson ⊥) ∨
        I.map (algebraMap R (B i).obj) = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := hI
  change Ideal.span (s : Set R) = I at hs
  let ι := ↥s
  let f : ι → R := fun i => i.val
  have hgen : I = Ideal.span (Set.range f) := by
    rw [← hs]
    congr 1
    ext x
    change x ∈ s ↔ ∃ y : ι, f y = x
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, hy⟩
      exact hy ▸ y.property
  have hmem (i : ι) : f i ∈ I := by
    rw [hgen]
    exact Ideal.subset_span ⟨i, rfl⟩
  let g : ι → A.obj := fun i => algebraMap R A.obj (f i)
  let J : Ideal A.obj := Ideal.span (Set.range g)
  have hJ : I.map (algebraMap R A.obj) = J := by
    simpa only [J, g, Ideal.map_span, ← Set.range_comp, Function.comp_def] using
      congrArg (Ideal.map (algebraMap R A.obj)) hgen
  let S : Option ι → Submonoid A.obj
    | none => closedNeighborhoodSubmonoid J
    | some i => Submonoid.powers (g i)
  let C (i : Option ι) := Localization (S i)
  haveI (i : Option ι) : IsScalarTower R A.obj (C i) := inferInstance
  let B (i : Option ι) : IndEtaleAlgebra R :=
    ⟨CommAlgCat.of R (C i), indEtale_isLocalization R A.obj (C i) (S i) A.property⟩
  let q (i : Option ι) : A ⟶ B i :=
    ObjectProperty.homMk (CommAlgCat.ofHom (IsScalarTower.toAlgHom R A.obj (C i)))
  have hsurj : ∀ x : Spec (.of A.obj), ∃ i,
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (q i).hom.hom.toRingHom)) := by
    intro x
    obtain ⟨i, hi⟩ := closedNeighborhoodCoverMap_jointlySurjective g x
    refine ⟨i, ?_⟩
    cases i with
    | none => exact hi
    | some i => exact hi
  refine ⟨Option ι, inferInstance, B, q, ?_, ?_⟩
  · apply (indEtaleAlgebraTopology_mem_iff_finite_family R A _).mpr
    exact ⟨Option ι, inferInstance, B, q, fun i => Sieve.ofArrows_mk _ _ i, hsurj⟩
  · intro i
    cases i with
    | none =>
      left
      constructor
      · exact closedNeighborhood_splitCovers A.obj hA J
          (Submodule.fg_span (Set.finite_range g))
      · change I.map (algebraMap R (C none)) ≤ Ideal.jacobson ⊥
        have he : I.map (algebraMap R (C none)) = J.map (algebraMap A.obj (C none)) := by
          rw [← hJ, Ideal.map_map, ← IsScalarTower.algebraMap_eq R A.obj (C none)]
        rw [he]
        exact closedNeighborhood_map_le_jacobson J
    | some i =>
      right
      apply Ideal.eq_top_of_isUnit_mem (I.map (algebraMap R (B (some i)).obj))
        (Ideal.mem_map_of_mem (algebraMap R (B (some i)).obj) (hmem i))
      change IsUnit (algebraMap R (C (some i)) (f i))
      rw [IsScalarTower.algebraMap_apply R A.obj (C (some i))]
      exact IsLocalization.Away.algebraMap_isUnit (g i)

end Ladic
