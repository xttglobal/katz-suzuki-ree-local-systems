/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ShortExactSheafFiberDifference
public import Ladic.SheafIntegerSections

/-! Faithfulness on classes of the forward H1-to-torsor construction. An
equivariant morphism forces equality of the input H1 classes. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
namespace Ladic

private theorem shortExact_boundary_eq_of_difference_lift
    {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
    (S : ShortComplex D) (hS : S.ShortExact) (Z : D) (q r : Z ⟶ S.X₃)
    (a : Z ⟶ S.X₂) (ha : a ≫ S.g = r - q) :
    (Ext.mk₀ q).comp hS.extClass (by rfl : 0 + 1 = 1) =
      (Ext.mk₀ r).comp hS.extClass (by rfl : 0 + 1 = 1) := by
  have hr : r = a ≫ S.g + q := (eq_sub_iff_add_eq.mp ha).symm
  rw [hr, Ext.mk₀_add, Ext.add_comp, ← Ext.mk₀_comp_mk₀_assoc,
    hS.comp_extClass, Ext.comp_zero]
  exact (zero_add _).symm

section Site
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]

/-- Fiber morphisms identify the boundaries of their defining integer
sheaf morphisms, by descending the difference of local points. -/
theorem shortExactSheafFiberHom_boundary_eq
    (S : ShortComplex (Sheaf J Ab.{max u v})) (hS : S.ShortExact)
    (q r : constantIntegerSheaf (J := J) ⟶ S.X₃)
    (s t : ∀ U : Cᵒᵖ, S.X₃.obj.obj U)
    (hs : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (s U) = s V)
    (ht : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (t U) = t V)
    (hq : ∀ U, q.hom.app U (constantIntegerSheafOne U) = s U)
    (hr : ∀ U, r.hom.app U (constantIntegerSheafOne U) = t U)
    (φ : AbelianSheafTorsor.Hom (shortExactSheafFiberTorsor S hS s hs)
      (shortExactSheafFiberTorsor S hS t ht)) :
    (Ext.mk₀ q).comp hS.extClass (by rfl : 0 + 1 = 1) =
      (Ext.mk₀ r).comp hS.extClass (by rfl : 0 + 1 = 1) := by
  obtain ⟨b, hb, hg⟩ := shortExactSheafFiberHom_exists_difference_lift S hS s t hs ht φ
  let a := integerSheafHomOfSections S.X₂ b hb
  apply shortExact_boundary_eq_of_difference_lift S hS _ q r a
  apply integerSheafHom_ext
  intro U
  change S.g.hom.app U
      ((integerSheafHomOfSections S.X₂ b hb).hom.app U (constantIntegerSheafOne U)) =
    r.hom.app U (constantIntegerSheafOne U) - q.hom.app U (constantIntegerSheafOne U)
  rw [integerSheafHomOfSections_apply, hq U, hr U]
  exact hg U

variable [EnoughInjectives (Sheaf J Ab.{max u v})]

/-- The forward construction reflects cohomology classes: every
equivariant sheaf morphism between the resulting torsors forces x=y. -/
theorem sheafH1FiberTorsor_class_eq_of_hom (F : Sheaf J Ab.{max u v})
    (x y : Sheaf.H.{max u v, max u v} F 1)
    (φ : AbelianSheafTorsor.Hom (sheafH1FiberTorsor F x) (sheafH1FiberTorsor F y)) :
    x = y :=
  (sheafH1PresentationMap_boundary F x).symm.trans
    ((shortExactSheafFiberHom_boundary_eq (injectiveCokernelSequence F)
      (injectiveCokernelSequence_shortExact F)
      (sheafH1PresentationMap F x) (sheafH1PresentationMap F y)
      (sheafH1CokernelSection F x) (sheafH1CokernelSection F y)
      (sheafH1CokernelSection_naturality F x) (sheafH1CokernelSection_naturality F y)
      (fun _ => rfl) (fun _ => rfl) φ).trans (sheafH1PresentationMap_boundary F y))

end Site

/-- Equality reflection on the pro-etale site. -/
theorem proetaleH1FiberTorsor_class_eq_of_hom (X : Scheme.{u})
    (F : Sheaf (ProEt.topology X) Ab.{u + 1})
    (x y : Sheaf.H.{u + 1, u + 1} F 1)
    (φ : AbelianSheafTorsor.Hom (proetaleH1FiberTorsor X F x)
      (proetaleH1FiberTorsor X F y)) : x = y :=
  sheafH1FiberTorsor_class_eq_of_hom F x y φ

end Ladic
