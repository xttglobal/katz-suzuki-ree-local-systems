/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ConstantRootPresheafMap
public import Ladic.KummerRootsConstantPartition
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Properties

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped BigOperators
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- A global function is a unit on its basic-open subscheme. -/
theorem basicOpen_ι_appTop_isUnit (X : Scheme.{u}) (d : Γ(X, ⊤)) :
    IsUnit ((X.basicOpen d).ι.appTop.hom d) := by
  have h := (X.toRingedSpace.isUnit_res_basicOpen d).map (X.basicOpen d).topIso.inv.hom
  have hm : X.presheaf.map (homOfLE (X.basicOpen_le d)).op ≫
      (X.basicOpen d).topIso.inv = (X.basicOpen d).ι.appTop := by
    simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appTop, ← Functor.map_comp]
    exact congrArg X.presheaf.map (Subsingleton.elim _ _)
  have h' : IsUnit ((X.presheaf.map (homOfLE (X.basicOpen_le d)).op ≫
      (X.basicOpen d).topIso.inv).hom d) := h
  rw [hm] at h'
  exact h'

/-- A root section over a separably closed base becomes a base-field root
on a finite family of open subschemes covering the site object. -/
theorem proetaleRoot_exists_constant_cover
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : K))
    (U : X.ProEt) (x : rootsOfUnity n Γ(U.left, ⊤)) :
    ∃ (I : Type u) (W : I → X.ProEt) (g : ∀ i, W i ⟶ U)
      (ζ : I → rootsOfUnity n K),
      Sieve.ofArrows W g ∈ ProEt.topology X U ∧
        ∀ i, rootsOfUnityRingMap (g i).left.appTop.hom n x =
          rootsOfUnityRingMap ((proetaleStructureConstantMap f).app (op (W i))).hom n (ζ i) := by
  classical
  let c : K →+* Γ(U.left, ⊤) := ((proetaleStructureConstantMap f).app (op U)).hom
  letI : Algebra K Γ(U.left, ⊤) := c.toAlgebra
  obtain ⟨I, hI, d, ζ, hd, _, hx⟩ :=
    rootsOfUnity_exists_constant_idempotent_partition K Γ(U.left, ⊤) n hn hnUnit x
  letI := hI
  let V : I → U.left.Opens := fun i => U.left.basicOpen (d i)
  let W : I → X.ProEt := fun i => ProEt.mk ((V i).ι ≫ U.hom)
  let g : ∀ i, W i ⟶ U := fun i => MorphismProperty.Over.homMk (V i).ι rfl
  have hspan : Ideal.span (Set.range d) = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    rw [← hd]
    exact sum_mem fun i _ => Ideal.subset_span (Set.mem_range_self i)
  have hcover : (⨆ i, V i) = ⊤ := by
    simpa only [V, iSup_range] using
      iSup_basicOpen_of_span_eq_top (X := U.left) ⊤ (Set.range d) hspan
  haveI (i : I) : Etale (g i).left := inferInstanceAs (Etale (V i).ι)
  refine ⟨I, W, g, ζ, proetale_etale_family_cover g ?_, ?_⟩
  · intro y
    have hy : y ∈ ⨆ i, V i := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    exact ⟨i, ⟨⟨y, hi⟩, rfl⟩⟩
  · intro i
    apply Subtype.ext
    apply Units.ext
    have hi := congrArg (g i).left.appTop.hom (hx i)
    simp only [map_mul] at hi
    have he := (basicOpen_ι_appTop_isUnit U.left (d i)).mul_left_cancel hi
    have hc := ConcreteCategory.congr_hom
      ((proetaleStructureConstantMap f).naturality (g i).op) ((ζ i).val : K)
    exact he.trans hc.symm

end Ladic
