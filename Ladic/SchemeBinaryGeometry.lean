/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeBinaryDescent
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory AlgebraicGeometry

universe u

theorem irreducibleSpace_of_binaryCover {A B Z : Scheme.{u}}
    (i : A ⟶ Z) (j : B ⟶ Z) [IsOpenImmersion i] [IsOpenImmersion j]
    [IrreducibleSpace A] [IrreducibleSpace B]
    (cover : ∀ z : Z, (∃ a, i a = z) ∨ (∃ b, j b = z))
    (meet : ∃ a b, i a = j b) : IrreducibleSpace Z := by
  have hi : IsIrreducible (Set.range i) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ A).image i i.continuous.continuousOn
  have hj : IsIrreducible (Set.range j) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ B).image j j.continuous.continuousOn
  obtain ⟨a, b, hab⟩ := meet
  have hmeet : (Set.range j ∩ Set.range i).Nonempty :=
    ⟨i a, ⟨b, hab.symm⟩, ⟨a, rfl⟩⟩
  have hb : Set.range j ⊆ closure (Set.range i) :=
    (subset_closure_inter_of_isPreirreducible_of_isOpen hj.2
      (IsOpenImmersion.isOpen_range i) hmeet).trans
        (closure_mono Set.inter_subset_right)
  have hdense : closure (Set.range i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    rcases cover z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact subset_closure ⟨a, rfl⟩
    · exact hb ⟨b, rfl⟩
  apply (irreducibleSpace_def Z).mpr
  change IsIrreducible (Set.univ : Set Z)
  simpa only [hdense] using hi.closure

theorem integral_of_binaryCover {A B Z : Scheme.{u}}
    (i : A ⟶ Z) (j : B ⟶ Z) [IsOpenImmersion i] [IsOpenImmersion j]
    [IsIntegral A] [IsIntegral B]
    (cover : ∀ z : Z, (∃ a, i a = z) ∨ (∃ b, j b = z))
    (meet : ∃ a b, i a = j b) : IsIntegral Z := by
  let C := binaryOpenCover i j cover
  letI : ∀ b : C.I₀, IsReduced (C.X b) := by
    intro b
    cases b
    · exact inferInstanceAs (IsReduced A)
    · exact inferInstanceAs (IsReduced B)
  letI : IsReduced Z := IsReduced.of_openCover Z C
  letI : IrreducibleSpace Z := irreducibleSpace_of_binaryCover i j cover meet
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

theorem regularLocalRing_spec_stalk (R : Type u) [CommRing R] [IsRegularRing R]
    (x : Spec (.of R)) : IsRegularLocalRing ((Spec (.of R)).presheaf.stalk x) := by
  letI : IsRegularLocalRing (Localization.AtPrime x.asIdeal) := inferInstance
  exact IsRegularLocalRing.of_ringEquiv
    (Spec.stalkIso (.of R) x).commRingCatIsoToRingEquiv.symm

theorem regularStalks_of_binaryCover {A B Z : Scheme.{u}}
    (i : A ⟶ Z) (j : B ⟶ Z) [IsOpenImmersion i] [IsOpenImmersion j]
    (cover : ∀ z : Z, (∃ a, i a = z) ∨ (∃ b, j b = z))
    (ha : ∀ a : A, IsRegularLocalRing (A.presheaf.stalk a))
    (hb : ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b))
    (z : Z) : IsRegularLocalRing (Z.presheaf.stalk z) := by
  rcases cover z with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · letI := ha a
    exact IsRegularLocalRing.of_ringEquiv
      (asIso (i.stalkMap a)).commRingCatIsoToRingEquiv.symm
  · letI := hb b
    exact IsRegularLocalRing.of_ringEquiv
      (asIso (j.stalkMap b)).commRingCatIsoToRingEquiv.symm

end Ladic
