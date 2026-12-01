/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Limits

/-! Proper maps into a common scheme are closed under finite disjoint
union. The folding map is finite by base change from Spec ℤ. -/
noncomputable section
namespace Katz.FiniteProperCoproduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
variable {I : Type} [Fintype I]

private def fold (I : Type) [Fintype I] (P : Scheme) : (∐ fun _ : I => P) ⟶ P := Sigma.desc (fun _ => 𝟙 P)

private theorem affineFold_finite (R : CommRingCat) : IsFinite (fold I (Spec R)) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap R (I → R)))
  let e := sigmaSpec (fun _ : I => R)
  have eq : fold I (Spec R) = e ≫ g := by
    apply Sigma.hom_ext
    intro i
    rw [fold,Sigma.ι_desc,← Category.assoc,ι_sigmaSpec,← Spec.map_comp]
    change 𝟙 _ = Spec.map (𝟙 R)
    simp
  haveI : IsFinite g := IsFinite.SpecMap_iff _ |>.mpr (show Module.Finite R (I → R) from inferInstance)
  rw [eq]
  infer_instance

private theorem foldPullback {P Q : Scheme} (f : P ⟶ Q) :
    IsPullback (fold I P) (Limits.Sigma.map (fun _ : I => f)) f (fold I Q) := by
  let c := Cofan.mk _ (Sigma.ι (fun _ : I => Q))
  let h := FinitaryPreExtensive.isUniversal_finiteCoproducts (coproductIsCoproduct (fun _ : I => Q))
  let hsq (i : I) : IsPullback (𝟙 P) f f (𝟙 Q) := IsPullback.id_horiz f
  exact h.isPullback_of_isColimit_left (fun _ => 𝟙 Q) (fold I Q) f (fun _ => 𝟙 P)
    (fun _ => f) hsq (coproductIsCoproduct (fun _ : I => P)) (fun i => by simp [fold])

theorem fold_finite (P : Scheme) : IsFinite (fold I P) := by
  have sq := foldPullback (I := I) (specZIsTerminal.from P)
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip (affineFold_finite (I := I) (.of ℤ))

private theorem component_square {X Y : I → Scheme} (f : ∀ i, X i ⟶ Y i) (i : I) :
    IsPullback (Sigma.ι X i) (f i) (Limits.Sigma.map f) (Sigma.ι Y i) := by
  apply IsPullback.flip
  refine IsOpenImmersion.isPullback _ _ _ _ (by simp) ?_
  ext z
  obtain ⟨⟨j,z⟩,rfl⟩ := (sigmaMk X).surjective z
  simp only [sigmaMk_mk]
  change (∃ y, Sigma.ι Y i y = (Limits.Sigma.map f) (Sigma.ι X j z)) ↔ ∃ x, Sigma.ι X i x = Sigma.ι X j z
  rw [← Scheme.Hom.comp_apply, Sigma.ι_map, Scheme.Hom.comp_apply]
  constructor
  · rintro ⟨y,h⟩
    have idx := congrArg Sigma.fst ((sigmaι_eq_iff Y i j _ _).mp h)
    change i = j at idx
    subst j
    exact ⟨z,rfl⟩
  · rintro ⟨x,h⟩
    exact ⟨f i x, by simpa only [← Scheme.Hom.comp_apply,Sigma.ι_map] using congrArg (Limits.Sigma.map f) h⟩

theorem finiteCoproduct_proper {P : Scheme} (X : I → Scheme) (f : ∀ i, X i ⟶ P)
    (proper : ∀ i, IsProper (f i)) : IsProper (Sigma.desc f) := by
  let g := Limits.Sigma.map (g := fun _ : I => P) f
  haveI : IsProper g := by
    apply IsZariskiLocalAtTarget.of_openCover (P := @IsProper) (sigmaOpenCover (fun _ : I => P))
    intro i
    let sq := component_square (Y := fun _ : I => P) f i
    change IsProper (pullback.snd g (Sigma.ι _ i))
    have eq : pullback.snd g (Sigma.ι _ i) = sq.isoPullback.inv ≫ f i := by simp [g]
    rw [eq]
    infer_instance
  haveI : IsFinite (fold I P) := fold_finite P
  have fac : Sigma.desc f = g ≫ fold I P := by ext i; simp [g,fold]
  rw [fac]
  infer_instance

end Katz.FiniteProperCoproduct
