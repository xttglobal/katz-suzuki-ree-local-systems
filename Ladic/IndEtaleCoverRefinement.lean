/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleSurjectiveRefinement
public import Ladic.IndEtaleProductCover

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A covering sieve on an affine target contains a finite, jointly
surjective family of ind-étale affine objects. -/
theorem proetale_affine_cover_finite_indEtale_refinement
    (R : Type u) [CommRing R] (U : (Spec (.of R)).ProEt) [IsAffine U.left]
    (S : Sieve U) (hS : S ∈ ProEt.topology (Spec (.of R)) U) :
    ∃ (K : Type u) (_ : Finite K) (B : K → IndEtaleAlgebra R)
      (f : ∀ k, (indEtaleAlgebraSpec R).obj (.op (B k)) ⟶ U),
      (∀ k, S (f k)) ∧ ∀ x : U.left, ∃ k, x ∈ Set.range (f k).left := by
  classical
  haveI : (ProEt.precoverage (Spec (.of R))).IsStableUnderComposition := by
    unfold ProEt.precoverage
    infer_instance
  haveI : (ProEt.precoverage (Spec (.of R))).IsStableUnderBaseChange := by
    unfold ProEt.precoverage
    infer_instance
  haveI : (ProEt.precoverage (Spec (.of R))).HasIsos := by
    unfold ProEt.precoverage
    infer_instance
  obtain ⟨T, hT, hTS⟩ :=
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp hS
  obtain ⟨E, rfl⟩ := Precoverage.mem_iff_exists_zeroHypercover.mp hT
  let G := ProEt.forget (Spec (.of R)) ⋙ Over.forget (Spec (.of R))
  let C : U.left.Cover proetalePrecoverage := E.map G le_rfl
  obtain ⟨V, a, hV, ha⟩ := QuasiCompactCover.exists_hom C.forgetQc
  letI := hV
  haveI (k : V.I₀) : WeaklyEtale (V.f k) := V.map_prop k
  let W (k : V.I₀) : (Spec (.of R)).ProEt := ProEt.mk (V.f k ≫ U.hom)
  let v (k : V.I₀) : W k ⟶ U := MorphismProperty.Over.homMk (V.f k)
  haveI (k : V.I₀) : IsAffine (W k).left := inferInstanceAs (IsAffine (V.cover.X k))
  choose B b hb using fun k => proetale_affine_exists_indEtale_surjective R (W k)
  letI : Fintype V.I₀ := Fintype.ofFinite _
  let K := ULift.{u} (Fin (Fintype.card V.I₀))
  let e : K ≃ V.I₀ := Equiv.ulift.trans (Fintype.equivFin V.I₀).symm
  refine ⟨K, inferInstance, fun k => B (e k), fun k => b (e k) ≫ v (e k), ?_, ?_⟩
  · intro l
    let k := e l
    change S (b k ≫ v k)
    let t : W k ⟶ E.X (a.s₀ k) := MorphismProperty.Over.homMk (a.h₀ k) (by
      change a.h₀ k ≫ (E.X (a.s₀ k)).hom = V.f k ≫ U.hom
      rw [← MorphismProperty.Over.w (E.f (a.s₀ k)), ← Category.assoc]
      exact congrArg (fun q => q ≫ U.hom) (a.w₀ k))
    have hv : t ≫ E.f (a.s₀ k) = v k := by
      apply MorphismProperty.Over.Hom.ext
      exact a.w₀ k
    rw [← hv]
    simpa only [Category.assoc] using
      S.downward_closed (hTS _ _ ⟨a.s₀ k⟩) (b k ≫ t)
  · intro x
    obtain ⟨k, y, hy⟩ := V.cover.exists_eq x
    obtain ⟨l, rfl⟩ := e.surjective k
    obtain ⟨z, hz⟩ := (hb (e l)).surj y
    exact ⟨l, z, by change (V.f (e l)) ((b (e l)).left z) = x; rw [hz]; exact hy⟩

end Ladic
