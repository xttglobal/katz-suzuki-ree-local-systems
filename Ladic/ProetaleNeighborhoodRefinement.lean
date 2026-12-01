/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ClosedNeighborhoodRefinement
public import Ladic.ProetaleSliceEquivalence

/-! # Closed-part refinements of pro-étale covering sieves

Every covering sieve of an affine small-site object contains a finite
affine weakly étale family. Localizing its members along the closed part
gives a further covering in that sieve. Each new member is either empty
or admits no map into the disjoint object. This proves the refinement
step of Stacks Lemma 61.26.3 (tag 09AG), including empty members.
-/

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u v

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Ladic

variable {X : Scheme.{u}} (V : X.ProEt) (Z : Set V.left)
  {ι : Type v} (A : ι → CommRingCat.{u}) (f : ∀ i, Spec (A i) ⟶ V.left)
  [∀ i, WeaklyEtale (f i)]

def proetaleClosedRefinement (i : ι) : X.ProEt :=
  ProEt.mk (affineClosedRefinementMap (f i) Z ≫ V.hom)

def proetaleClosedRefinementMap (i : ι) : proetaleClosedRefinement V Z A f i ⟶ V :=
  MorphismProperty.Over.homMk (affineClosedRefinementMap (f i) Z)

theorem proetaleClosedRefinement_cover [Finite ι] [IsAffine V.left]
    (hsp : ∀ p : V.left, ∃ q ∈ Z, p ⤳ q)
    (hf : ∀ p : V.left, ∃ i, p ∈ Set.range (f i)) :
    Sieve.ofArrows (proetaleClosedRefinement V Z A f) (proetaleClosedRefinementMap V Z A f) ∈
      ProEt.topology X V := by
  haveI (i : ι) : WeaklyEtale (proetaleClosedRefinementMap V Z A f i).left :=
    affineClosedRefinementMap_weaklyEtale (f i) Z
  haveI (i : ι) : QuasiCompact (proetaleClosedRefinementMap V Z A f i).left := by
    change QuasiCompact (affineClosedRefinementMap (f i) Z)
    infer_instance
  apply proetale_quasiCompact_finite_family_cover
  apply flat_family_jointlySurjective_of_specializes (fun i => affineClosedRefinementMap (f i) Z) Z hsp
  intro p hp
  obtain ⟨i, hi⟩ := hf p
  exact ⟨i, affineClosedRefinementMap_covers_closed (f i) Z hp hi⟩

/-- The geometric refinement remains in every sieve containing the original family. -/
theorem proetaleClosedRefinementMap_mem (S : Sieve V)
    (g : ∀ i, ProEt.mk (f i ≫ V.hom) ⟶ V)
    (hg : ∀ i, (g i).left = f i) (hS : ∀ i, S (g i)) (i : ι) :
    S (proetaleClosedRefinementMap V Z A f i) := by
  let k : proetaleClosedRefinement V Z A f i ⟶ ProEt.mk (f i ≫ V.hom) :=
    MorphismProperty.Over.homMk (affineClosedRefinementInclusion (f i) Z)
  have he : k ≫ g i = proetaleClosedRefinementMap V Z A f i := by
    apply MorphismProperty.Over.Hom.ext
    change affineClosedRefinementInclusion (f i) Z ≫ (g i).left = _
    rw [hg i]
    rfl
  exact he ▸ S.downward_closed (hS i) k

theorem proetaleClosedRefinement_no_hom (U : X.ProEt) (hZ : IsClosed Z)
    (hdis : Disjoint (Set.range U.hom) (V.hom '' Z)) (i : ι)
    [Nonempty (proetaleClosedRefinement V Z A f i).left] :
    IsEmpty (proetaleClosedRefinement V Z A f i ⟶ U) := by
  refine ⟨fun g => ?_⟩
  obtain ⟨q, hq, _⟩ := affineClosedRefinement_specializes (f i) Z hZ
    (Classical.arbitrary (proetaleClosedRefinement V Z A f i).left)
  have hleft : V.hom (affineClosedRefinementMap (f i) Z q) ∈ Set.range U.hom :=
    ⟨g.left q, congrArg (fun h : (proetaleClosedRefinement V Z A f i).left ⟶ X => h q) g.w⟩
  exact Set.disjoint_left.mp hdis hleft ⟨_, hq, rfl⟩

section FiniteAffineRefinement

variable {X : Scheme.{u}}

/-- An affine weakly étale cover, regarded as arrows of the ambient small site. -/
def proetaleAffineCoverMap (V : X.ProEt) (E : V.left.AffineCover @WeaklyEtale) (i : E.I₀) :
    @ProEt.mk X _ (E.f i ≫ V.hom) (by
      haveI := E.map_prop i
      infer_instance) ⟶ V :=
  MorphismProperty.Over.homMk (E.f i)

theorem proetale_cover_has_finite_affine_refinement (V : X.ProEt) [IsAffine V.left]
    (S : Sieve V) (hS : S ∈ ProEt.topology X V) :
    ∃ E : Scheme.AffineCover.{u + 1} @WeaklyEtale V.left,
      Finite E.I₀ ∧ ∀ i, S (proetaleAffineCoverMap V E i) := by
  haveI : (ProEt.precoverage X).IsStableUnderComposition := by
    unfold ProEt.precoverage
    infer_instance
  haveI : (ProEt.precoverage X).HasIsos := by
    unfold ProEt.precoverage
    infer_instance
  obtain ⟨R, hR, hRS⟩ :=
    (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition
      (J := ProEt.precoverage X)).mp hS
  obtain ⟨E, rfl⟩ := Precoverage.mem_iff_exists_zeroHypercover.mp hR
  let F := ProEt.forget X ⋙ Over.forget X
  let E' : V.left.Cover Scheme.proetalePrecoverage := {
    __ := E.toPreZeroHypercover.map F
    mem₀ := by
      rw [PreZeroHypercover.presieve₀_map]
      exact E.mem₀ }
  haveI : QuasiCompactCover E'.forgetQc.toPreZeroHypercover :=
    Scheme.presieve₀_mem_qcPrecoverage_iff.mp E'.mem₀.1
  obtain ⟨D, g, hfin, hg⟩ := QuasiCompactCover.exists_hom E'.forgetQc
  refine ⟨D, hfin, fun i => ?_⟩
  let k : (@ProEt.mk X _ (D.f i ≫ V.hom) (by
      haveI := D.map_prop i
      infer_instance)) ⟶ E.X (g.s₀ i) :=
    MorphismProperty.Over.homMk (g.h₀ i) (by
      have h := congrArg (fun z => z ≫ V.hom) (g.w₀ i)
      change g.h₀ i ≫ (E.f (g.s₀ i)).left ≫ V.hom = D.f i ≫ V.hom at h
      change g.h₀ i ≫ (E.X (g.s₀ i)).hom = D.f i ≫ V.hom
      simpa only [Category.assoc, MorphismProperty.Over.w] using h)
  have he : k ≫ E.f (g.s₀ i) = proetaleAffineCoverMap V D i := by
    apply MorphismProperty.Over.Hom.ext
    exact g.w₀ i
  exact he ▸ S.downward_closed (hRS _ _ ⟨g.s₀ i⟩) k

end FiniteAffineRefinement

theorem proetale_cover_has_closed_refinement {X : Scheme.{u}} (V U : X.ProEt)
    [IsAffine V.left] (Z : Set V.left) (hZ : IsClosed Z)
    (hdis : Disjoint (Set.range U.hom) (V.hom '' Z))
    (hsp : ∀ p : V.left, ∃ q ∈ Z, p ⤳ q)
    (S : Sieve V) (hS : S ∈ ProEt.topology X V) :
    ∃ (ι : Type (u + 1)) (_ : Finite ι) (W : ι → X.ProEt) (g : ∀ i, W i ⟶ V),
      Sieve.ofArrows W g ∈ ProEt.topology X V ∧
      ∀ i, S (g i) ∧ (IsEmpty (W i).left ∨ IsEmpty (W i ⟶ U)) := by
  classical
  obtain ⟨E, hfin, hE⟩ := proetale_cover_has_finite_affine_refinement V S hS
  letI := hfin
  haveI (i : E.I₀) : WeaklyEtale (E.f i) := E.map_prop i
  refine ⟨E.I₀, hfin, proetaleClosedRefinement V Z E.X E.f,
    proetaleClosedRefinementMap V Z E.X E.f,
    proetaleClosedRefinement_cover V Z E.X E.f hsp (fun p => ⟨E.idx p, E.covers p⟩), ?_⟩
  intro i
  refine ⟨proetaleClosedRefinementMap_mem V Z E.X E.f S
    (proetaleAffineCoverMap V E) (fun _ => rfl) hE i, ?_⟩
  cases isEmpty_or_nonempty (proetaleClosedRefinement V Z E.X E.f i).left with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr (proetaleClosedRefinement_no_hom V Z E.X E.f U hZ hdis i)

end Ladic
