/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianLocalEtaleEquiv
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.FieldTheory.IsSepClosed

@[expose] public section
open IsLocalRing
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A henselian local ring with separably closed residue field (Stacks 04GF). -/
class StrictHenselianLocalRing (R : Type u) [CommRing R] extends HenselianLocalRing R : Prop where
  residue_isSepClosed : IsSepClosed (ResidueField R)

attribute [instance] StrictHenselianLocalRing.residue_isSepClosed

/-- A local unramified algebra of essentially finite type has a residue-field
point over a separably closed base residue field. -/
theorem local_unramified_nonempty_residuePoint (R A : Type u) [CommRing R] [CommRing A]
    [IsLocalRing R] [IsLocalRing A] [Algebra R A] [IsLocalHom (algebraMap R A)]
    [Algebra.EssFiniteType R A] [Algebra.FormallyUnramified R A]
    [IsSepClosed (ResidueField R)] : Nonempty (A →ₐ[R] R ⧸ maximalIdeal R) := by
  let e : ResidueField R ≃ₐ[ResidueField R] ResidueField A :=
    AlgEquiv.ofBijective (Algebra.ofId (ResidueField R) (ResidueField A))
      (IsSepClosed.algebraMap_bijective _ _)
  exact ⟨(e.symm.restrictScalars R).toAlgHom.comp
    (IsScalarTower.toAlgHom R A (ResidueField A))⟩

/-- Local étale maps from strictly henselian local rings are isomorphisms. -/
theorem strictHenselianLocal_etale_nonempty_algEquiv (R A : Type u)
    [CommRing R] [CommRing A] [StrictHenselianLocalRing R] [IsLocalRing A]
    [Algebra R A] [IsLocalHom (algebraMap R A)] [Algebra.Etale R A] :
    Nonempty (R ≃ₐ[R] A) := by
  obtain ⟨f⟩ := local_unramified_nonempty_residuePoint R A
  exact henselianLocal_etale_nonempty_algEquiv R A f

end Ladic
