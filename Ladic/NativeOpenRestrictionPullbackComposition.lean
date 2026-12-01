/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique

/-! Open restriction and native pullback have the same canonical
composition comparison. The proof retains the pushforward mate; it does
not choose a replacement transition on an overlap. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

theorem nativeOpenRestrictionHom_app {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] {M N : Y.Modules}
    (p : M ⟶ N) (U : X.Opens) :
    ((Scheme.Modules.restrictFunctor f).map p).app U = p.app (f ''ᵁ U) := rfl

theorem nativeOpenRestrictionPullbackMate {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
      (Scheme.Modules.restrictAdjunction f)
      (Scheme.Modules.restrictFunctorIsoPullback f).hom =
      𝟙 (Scheme.Modules.pushforward f) := by
  simp [Scheme.Modules.restrictFunctorIsoPullback, Adjunction.leftAdjointUniq]

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
  [IsOpenImmersion f] [IsOpenImmersion g]

theorem nativeOpenRestrictionCompMate :
    conjugateEquiv
      ((Scheme.Modules.restrictAdjunction g).comp
        (Scheme.Modules.restrictAdjunction f))
      (Scheme.Modules.restrictAdjunction (f ≫ g))
      (Scheme.Modules.restrictFunctorComp f g).hom =
      (Scheme.Modules.pushforwardComp f g).hom := by
  apply NatTrans.ext
  funext M
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro (x : Γ(M, f ⁻¹ᵁ g ⁻¹ᵁ U))
  rw [conjugateEquiv_apply_app]
  simp only [Adjunction.comp_counit_app, Functor.comp_obj, Functor.comp_map,
    Functor.map_comp,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    nativeOpenRestrictionHom_app, Scheme.Modules.restrictAdjunction_unit_app_app,
    Scheme.Modules.restrictAdjunction_counit_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforward_obj_presheaf_map,
    Scheme.Modules.restrict_map,
    ConcreteCategory.comp_apply, ConcreteCategory.id_apply,
    ← Functor.map_comp]
  have hid (a : op (f ⁻¹ᵁ g ⁻¹ᵁ U) ⟶ op (f ⁻¹ᵁ g ⁻¹ᵁ U)) :
      M.presheaf.map a x = x := by
    have ha : a = 𝟙 _ := Subsingleton.elim _ _
    rw [ha, M.presheaf.map_id]
    rfl
  exact hid _

def nativeOpenRestrictionCompositePullbackComparison :
    Scheme.Modules.restrictFunctor (f ≫ g) ≅
      Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f :=
  Scheme.Modules.restrictFunctorComp f g ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback g)
      (Scheme.Modules.restrictFunctor f) ≪≫
    Functor.isoWhiskerLeft (Scheme.Modules.pullback g)
      (Scheme.Modules.restrictFunctorIsoPullback f)

theorem nativeOpenRestrictionCompositePullbackComparison_hom :
    (nativeOpenRestrictionCompositePullbackComparison f g).hom =
      (Scheme.Modules.restrictFunctorIsoPullback (f ≫ g)).hom ≫
        (Scheme.Modules.pullbackComp f g).inv := by
  let a₀ := Scheme.Modules.restrictAdjunction (f ≫ g)
  let a₁ := (Scheme.Modules.restrictAdjunction g).comp
    (Scheme.Modules.restrictAdjunction f)
  let a₂ := (Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.restrictAdjunction f)
  let a₃ := (Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)
  let a₄ := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  have h₀₁ : conjugateEquiv a₁ a₀
      (Scheme.Modules.restrictFunctorComp f g).hom =
      (Scheme.Modules.pushforwardComp f g).hom := nativeOpenRestrictionCompMate f g
  have h₁₂ : conjugateEquiv a₂ a₁
      (Functor.whiskerRight (Scheme.Modules.restrictFunctorIsoPullback g).hom
        (Scheme.Modules.restrictFunctor f)) = 𝟙 _ := by
    rw [conjugateEquiv_whiskerRight, nativeOpenRestrictionPullbackMate]
    rfl
  have h₂₃ : conjugateEquiv a₃ a₂
      (Functor.whiskerLeft (Scheme.Modules.pullback g)
        (Scheme.Modules.restrictFunctorIsoPullback f).hom) = 𝟙 _ := by
    rw [conjugateEquiv_whiskerLeft, nativeOpenRestrictionPullbackMate]
    rfl
  apply (conjugateEquiv a₃ a₀).injective
  simp only [nativeOpenRestrictionCompositePullbackComparison,
    Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    ← Category.assoc]
  rw [← conjugateEquiv_comp a₃ a₂ a₀,
    ← conjugateEquiv_comp a₂ a₁ a₀, h₂₃, h₁₂, h₀₁,
    ← conjugateEquiv_comp a₃ a₄ a₀,
    Scheme.Modules.conjugateEquiv_pullbackComp_inv,
    nativeOpenRestrictionPullbackMate]
  simp only [Category.id_comp, Category.comp_id]

end Ladic
