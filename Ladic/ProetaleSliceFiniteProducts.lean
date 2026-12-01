/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleFiniteProducts
public import Ladic.ProetaleSliceEquivalence

@[expose] public section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic.FiniteCover
variable {X : Scheme.{u}} (U : X.ProEt)

noncomputable def sliceInitial : Over U := Over.mk (initial.to U)

noncomputable def sliceInitialIsInitial : IsInitial (sliceInitial U) :=
  IsInitial.ofUniqueHom (fun V => Over.homMk (initial.to V.left))
    (fun V f => Over.OverMorphism.ext (initialIsInitial.hom_ext _ _))

noncomputable def sliceInitialUnderlyingIsInitial : IsInitial (⊥_ Over U).left.left :=
  proetaleInitialUnderlyingIsInitial.ofIso
    (((Over.forget U ⋙ ProEt.forget X ⋙ Over.forget X).mapIso
      (initialIsoIsInitial (sliceInitialIsInitial U))).symm)

noncomputable def sliceCofanIsColimit {I : Type w} {V : I → Over U}
    (c : Cofan V)
    (hc : IsColimit (Cofan.mk c.pt.left.left (fun i => (c.inj i).left.left))) :
    IsColimit c := by
  apply isColimitOfReflects (Over.forget U)
  exact (Cofan.isColimitMapCoconeEquiv (Over.forget U) _ _).symm
    (proetaleCofanIsColimit (Cofan.mk c.pt.left (fun i => (c.inj i).left)) hc)

theorem sliceCofan_cover {I : Type w} [Finite I] {V : I → Over U}
    (c : Cofan V)
    (hc : IsColimit (Cofan.mk c.pt.left.left (fun i => (c.inj i).left.left))) :
    Sieve.ofArrows V c.inj ∈ (ProEt.topology X).over U c.pt := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact proetaleCofan_cover (Cofan.mk c.pt.left (fun i => (c.inj i).left)) hc

theorem sliceCofan_disjoint {I : Type w} [Finite I] {V : I → Over U}
    (c : Cofan V)
    (hc : IsColimit (Cofan.mk c.pt.left.left (fun i => (c.inj i).left.left))) :
    Pairwise fun i j => IsPullback (initial.to (V i)) (initial.to (V j)) (c.inj i) (c.inj j) := by
  intro i j hij
  apply IsPullback.of_map (Over.forget U ⋙ ProEt.forget X ⋙ Over.forget X) (by simp)
  have h := CoproductDisjoint.isPullback_of_isInitial hc
    (sliceInitialUnderlyingIsInitial U) hij
  change IsPullback (initial.to (V i)).left.left (initial.to (V j)).left.left
    (c.inj i).left.left (c.inj j).left.left
  convert h using 1 <;> first | rfl | exact (sliceInitialUnderlyingIsInitial U).hom_ext _ _

/-- Every sheaf on the slice site sends the finite disjoint unions of
schemes to products. This applies to arbitrary module sheaves, not only
continuous coefficient functions. -/
theorem sliceSheaf_preservesProduct {I : Type w} [Finite I] {V : I → Over U}
    (c : Cofan V)
    (hc : IsColimit (Cofan.mk c.pt.left.left (fun i => (c.inj i).left.left)))
    (F : (Over U)ᵒᵖ ⥤ Type v) (hF : Presieve.IsSheaf ((ProEt.topology X).over U) F) :
    PreservesLimit (Discrete.functor (fun i => op (V i))) F := by
  haveI (i : I) : Mono (c.inj i) := by
    haveI : Mono (c.inj i).left.left := Mono.of_coproductDisjoint hc i
    exact (Over.forget U ⋙ ProEt.forget X ⋙ Over.forget X).mono_of_mono_map
      (inferInstanceAs (Mono (c.inj i).left.left))
  refine Presieve.preservesProduct_of_isSheafFor F ?_ (sliceInitialIsInitial U)
    c (sliceCofanIsColimit U c hc) (sliceCofan_disjoint U c hc) ?_
  · haveI : IsEmpty (sliceInitial U).left.left :=
      (isInitial_iff_isEmpty.mp ⟨proetaleInitialUnderlyingIsInitial⟩)
    have hb : (⊥ : Sieve (sliceInitial U)) ∈ (ProEt.topology X).over U (sliceInitial U) := by
      rw [GrothendieckTopology.mem_over_iff]
      simpa using ProEt.bot_mem_topology (sliceInitial U).left
    apply hF.isSheafFor
    convert hb using 1
    rw [eq_bot_iff]
    rintro Y f ⟨Z, g, k, ⟨i⟩, hk⟩
    exact i.elim
  · exact hF.isSheafFor _ (sliceCofan_cover U c hc)

noncomputable def sliceSheafCofanEquiv {I : Type w} [Finite I] {V : I → Over U}
    (c : Cofan V)
    (hc : IsColimit (Cofan.mk c.pt.left.left (fun i => (c.inj i).left.left)))
    (F : (Over U)ᵒᵖ ⥤ Type v) (hF : Presieve.IsSheaf ((ProEt.topology X).over U) F) :
    F.obj (op c.pt) ≃ (∀ i, F.obj (op (V i))) := by
  letI := sliceSheaf_preservesProduct U c hc F hF
  let h := isLimitOfPreserves F (Cofan.IsColimit.op (sliceCofanIsColimit U c hc))
  exact (Types.isLimitEquivSections h).trans {
    toFun := fun s i => s.val ⟨i⟩
    invFun := fun s => ⟨fun i => s i.as, by
      intro ⟨i⟩ ⟨j⟩ f
      obtain rfl := Discrete.eq_of_hom f
      simp⟩
    left_inv := fun s => by rfl
    right_inv := fun s => by rfl }

@[simp] theorem sliceSheafCofanEquiv_apply {I : Type w} [Finite I] {V : I → Over U}
    (c : Cofan V)
    (hc : IsColimit (Cofan.mk c.pt.left.left (fun i => (c.inj i).left.left)))
    (F : (Over U)ᵒᵖ ⥤ Type v) (hF : Presieve.IsSheaf ((ProEt.topology X).over U) F)
    (s : F.obj (op c.pt)) (i : I) :
    sliceSheafCofanEquiv U c hc F hF s i = F.map (c.inj i).op s := rfl

end Ladic.FiniteCover
