/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleConstantRootLocalBijective
public import Ladic.AbUliftLocalBijective

/-!
The structural μ_n sheaf over a separably closed field is the constant
abelian sheaf with value μ_n(K), when n is positive and invertible in K.
The specified map preserves the group law and is proved locally bijective
using the finite etale root algebra's idempotent partition. This
identifies roots with field-valued locally constant roots, not with one
constant on every disconnected site object. A choice of primitive root is
still needed to replace μ_n(K) by Z/n.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem largeProetaleConstantRootPresheafMap_locallyBijective
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : K)) :
    Presheaf.IsLocallyInjective (ProEt.topology X) (largeProetaleConstantRootPresheafMap f n) ∧
      Presheaf.IsLocallySurjective (ProEt.topology X) (largeProetaleConstantRootPresheafMap f n) := by
  letI := proetaleConstantRootPresheafMap_locallyInjective f n
  letI := proetaleConstantRootPresheafMap_locallySurjective f n hn hnUnit
  letI : Presheaf.IsLocallyInjective (ProEt.topology X)
      (Functor.whiskerRight (proetaleConstantRootPresheafMap f n)
        AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
    abUlift_locallyInjective (ProEt.topology X) (proetaleConstantRootPresheafMap f n)
  letI : Presheaf.IsLocallySurjective (ProEt.topology X)
      (Functor.whiskerRight (proetaleConstantRootPresheafMap f n)
        AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
    abUlift_locallySurjective (ProEt.topology X) (proetaleConstantRootPresheafMap f n)
  unfold largeProetaleConstantRootPresheafMap
  constructor <;> infer_instance

/-- Group-compatible constant-coefficient identification for the large
categorical root sheaf used in `Sheaf.H`. -/
def largeProetaleConstantRootSheafIso
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : K)) :
    (constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (Additive (rootsOfUnity n K)))) ≅
        largeProetaleRootsOfUnity X n := by
  have h := largeProetaleConstantRootPresheafMap_locallyBijective f n hn hnUnit
  letI := h.1
  letI := h.2
  haveI : IsIso ((presheafToSheaf (ProEt.topology X) Ab.{u + 1}).map
      (largeProetaleConstantRootPresheafMap f n)) :=
    ((ProEt.topology X).W_iff _).mp ((ProEt.topology X).W_of_isLocallyBijective _)
  exact asIso ((presheafToSheaf (ProEt.topology X) Ab.{u + 1}).map
    (largeProetaleConstantRootPresheafMap f n)) ≪≫
      (sheafificationIso (largeProetaleRootsOfUnity X n)).symm

/-- The isomorphism extends the specified map of constant root sections. -/
theorem largeProetaleConstantRootSheafIso_unit
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : K)) :
    toSheafify (ProEt.topology X) _ ≫
      (largeProetaleConstantRootSheafIso f n hn hnUnit).hom.hom =
        largeProetaleConstantRootPresheafMap f n := by
  change toSheafify _ _ ≫ sheafifyMap _ (largeProetaleConstantRootPresheafMap f n) ≫
    (isoSheafify _ (largeProetaleRootsOfUnity X n).property).inv = _
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc]
  rw [← isoSheafify_hom (ProEt.topology X) (largeProetaleRootsOfUnity X n).property,
    Iso.hom_inv_id, Category.comp_id]

theorem largeProetaleConstantRootSheafIso_hom
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : K)) :
    (largeProetaleConstantRootSheafIso f n hn hnUnit).hom =
      largeProetaleConstantRootSheafMap f n := by
  apply ObjectProperty.hom_ext
  apply sheafify_hom_ext _ _ _ (largeProetaleRootsOfUnity X n).property
  rw [largeProetaleConstantRootSheafIso_unit, largeProetaleConstantRootSheafMap_unit]

end Ladic
