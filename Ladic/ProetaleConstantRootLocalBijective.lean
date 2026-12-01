/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleConstantRootLocal
public import Mathlib.CategoryTheory.Sites.LocallyBijective

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem proetaleConstantRootPresheafMap_app_root
    {K : Type u} [CommRing K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (n : ℕ) (U : X.ProEt)
    (a : Additive (rootsOfUnity n K)) :
    ((proetaleRootsOfUnitySectionsIso X n U).hom
      ((proetaleConstantRootPresheafMap f n).app (op U) a)).toMul =
        rootsOfUnityRingMap ((proetaleStructureConstantMap f).app (op U)).hom n a.toMul := by
  change ((proetaleRootsOfUnitySectionsIso X n U).hom
    ((proetaleRootsOfUnitySectionsIso X n U).inv
      (Additive.ofMul (rootsOfUnityRingMap
        ((proetaleStructureConstantMap f).app (op U)).hom n a.toMul)))).toMul = _
  rw [Iso.inv_hom_id_apply]
  rfl

/-- Distinct constant roots cannot agree on a nonempty site object.
The empty object is handled by its empty covering sieve. -/
theorem proetaleConstantRootPresheafMap_locallyInjective
    {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (n : ℕ) :
    Presheaf.IsLocallyInjective (ProEt.topology X) (proetaleConstantRootPresheafMap f n) where
  equalizerSieve_mem {U} a b h := by
    classical
    by_cases hU : Nonempty U.unop.left
    · letI := hU
      letI : Nonempty (⊤ : U.unop.left.Opens) := ⟨⟨Classical.choice hU, trivial⟩⟩
      have hab : a = b := by
        have he := congrArg
          (fun z => ((proetaleRootsOfUnitySectionsIso X n U.unop).hom z).toMul) h
        rw [proetaleConstantRootPresheafMap_app_root,
          proetaleConstantRootPresheafMap_app_root] at he
        apply Additive.ext
        apply Subtype.ext
        apply Units.ext
        let c : K →+* Γ(U.unop.left, ⊤) := ((proetaleStructureConstantMap f).app U).hom
        apply c.injective
        exact congrArg (fun z : rootsOfUnity n Γ(U.unop.left, ⊤) => (z.val : Γ(U.unop.left, ⊤))) he
      subst b
      simpa only [Presheaf.equalizerSieve_self_eq_top] using (ProEt.topology X).top_mem U.unop
    · letI : IsEmpty U.unop.left := not_nonempty_iff.mp hU
      exact (ProEt.topology X).superset_covering bot_le (ProEt.bot_mem_topology U.unop)

/-- The finite idempotent partition makes the constant-root map locally
surjective on the full small pro-etale site. -/
theorem proetaleConstantRootPresheafMap_locallySurjective
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : K)) :
    Presheaf.IsLocallySurjective (ProEt.topology X) (proetaleConstantRootPresheafMap f n) where
  imageSieve_mem {U} z := by
    let x := ((proetaleRootsOfUnitySectionsIso X n U).hom z).toMul
    obtain ⟨I, W, g, ζ, hcover, hroot⟩ :=
      proetaleRoot_exists_constant_cover f n hn hnUnit U x
    apply (ProEt.topology X).superset_covering _ hcover
    apply (Sieve.generate_le_iff _ _).mpr
    rintro V g' ⟨i⟩
    refine ⟨Additive.ofMul (ζ i), ?_⟩
    apply (proetaleRootsOfUnitySectionsIso X n (W i)).addCommGroupIsoToAddEquiv.injective
    apply Additive.ext
    change ((proetaleRootsOfUnitySectionsIso X n (W i)).hom
      ((proetaleConstantRootPresheafMap f n).app (op (W i)) (Additive.ofMul (ζ i)))).toMul =
        ((proetaleRootsOfUnitySectionsIso X n (W i)).hom
          ((proetaleRootsOfUnity X n).obj.map (g i).op z)).toMul
    rw [proetaleConstantRootPresheafMap_app_root]
    apply Subtype.ext
    have hnat := ringRootsOfUnitySectionsIso_naturality_val
      (proetaleStructureRing X) n (g i).op z
    exact (congrArg Subtype.val (hroot i)).symm.trans hnat.symm

end Ladic
