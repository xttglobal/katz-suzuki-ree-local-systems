/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AbelianSheafTorsor
import Ladic.IndEtaleCoverRefinement
import Ladic.ProetaleClosedNeighborhoodCover
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.CategoryTheory.Sites.CoversTop.Basic

/-! On a qcqs scheme, every coefficient torsor admits a finite affine
pro-etale trivializing cover. The cover is extracted from its original
section sieve by the geometric quasi-compact refinement. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem proetale_qc_cover_finite_affine_refinement {X : Scheme.{u}}
    (T : X.ProEt) [CompactSpace T.left]
    (S : Sieve T) (hS : S ∈ ProEt.topology X T) :
    ∃ (I : Type u) (_ : Finite I) (U : I → X.ProEt)
      (f : ∀ i, U i ⟶ T),
      (∀ i, IsAffine (U i).left) ∧ (∀ i, S (f i)) ∧
        ∀ x : T.left, ∃ i, x ∈ Set.range (f i).left := by
  classical
  haveI : (ProEt.precoverage X).IsStableUnderComposition := by
    unfold ProEt.precoverage
    infer_instance
  haveI : (ProEt.precoverage X).IsStableUnderBaseChange := by
    unfold ProEt.precoverage
    infer_instance
  haveI : (ProEt.precoverage X).HasIsos := by
    unfold ProEt.precoverage
    infer_instance
  obtain ⟨A, hA, hAS⟩ := Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp hS
  obtain ⟨E, rfl⟩ := Precoverage.mem_iff_exists_zeroHypercover.mp hA
  let G := ProEt.forget X ⋙ Over.forget X
  let D : T.left.Cover proetalePrecoverage := E.map G le_rfl
  obtain ⟨V, a, hV, ha⟩ := QuasiCompactCover.exists_hom D.forgetQc
  letI := hV
  haveI (i : V.I₀) : WeaklyEtale (V.f i) := V.map_prop i
  let W (i : V.I₀) : X.ProEt := ProEt.mk (V.f i ≫ T.hom)
  let f (i : V.I₀) : W i ⟶ T := MorphismProperty.Over.homMk (V.f i)
  letI : Fintype V.I₀ := Fintype.ofFinite _
  let I := ULift.{u} (Fin (Fintype.card V.I₀))
  let e : I ≃ V.I₀ := Equiv.ulift.trans (Fintype.equivFin V.I₀).symm
  refine ⟨I, inferInstance, fun i => W (e i), fun i => f (e i), ?_, ?_, ?_⟩
  · intro i
    exact inferInstanceAs (IsAffine (V.cover.X (e i)))
  · intro i
    let j := e i
    let t : W j ⟶ E.X (a.s₀ j) := MorphismProperty.Over.homMk (a.h₀ j) (by
      change a.h₀ j ≫ (E.X (a.s₀ j)).hom = V.f j ≫ T.hom
      rw [← MorphismProperty.Over.w (E.f (a.s₀ j)), ← Category.assoc]
      exact congrArg (fun q => q ≫ T.hom) (a.w₀ j))
    have ht : t ≫ E.f (a.s₀ j) = f j := by
      apply MorphismProperty.Over.Hom.ext
      exact a.w₀ j
    change S (f j)
    rw [← ht]
    exact S.downward_closed (hAS _ _ ⟨a.s₀ j⟩) t
  · intro x
    obtain ⟨j, y, hy⟩ := V.cover.exists_eq x
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨i, y, hy⟩

theorem qcqsProetaleTorsor_exists_finite_affine_sections
    (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    {F : Sheaf (ProEt.topology X) Ab.{w}} (P : AbelianSheafTorsor F) :
    ∃ (I : Type u) (_ : Finite I) (U : I → X.ProEt),
      (∀ i, IsAffine (U i).left) ∧ (ProEt.topology X).CoversTop U ∧
        ∀ i, Nonempty (P.carrier.obj.obj (op (U i))) := by
  let T : X.ProEt := ProEt.mk (𝟙 X)
  haveI : CompactSpace T.left := by
    change CompactSpace X
    infer_instance
  haveI : QuasiSeparatedSpace T.left := by
    change QuasiSeparatedSpace X
    infer_instance
  have hT : IsTerminal T := IsTerminal.ofUniqueHom
    (fun V => MorphismProperty.Over.homMk V.hom) (by
      intro V f
      apply MorphismProperty.Over.Hom.ext
      simpa [T] using MorphismProperty.Over.w f)
  obtain ⟨I, hI, U, f, hA, hp, hc⟩ :=
    proetale_qc_cover_finite_affine_refinement T _ (P.locally_nonempty T)
  letI := hI
  letI (i : I) : IsAffine (U i).left := hA i
  haveI (i : I) : WeaklyEtale (f i).left := by
    have he : (f i).left = (U i).hom := by simpa [T] using MorphismProperty.Over.w (f i)
    rw [he]
    infer_instance
  haveI (i : I) : QuasiCompact (f i).left := inferInstance
  have hcover : (ProEt.topology X).CoversTop U := by
    apply ((ProEt.topology X).coversTop_iff_of_isTerminal T hT U).mpr
    apply (ProEt.topology X).superset_covering _ (proetale_quasiCompact_finite_family_cover f hc)
    rintro V g ⟨W, a, b, ⟨i⟩, rfl⟩
    exact ⟨i, ⟨a⟩⟩
  exact ⟨I, hI, U, hA, hcover, hp⟩

end Ladic
