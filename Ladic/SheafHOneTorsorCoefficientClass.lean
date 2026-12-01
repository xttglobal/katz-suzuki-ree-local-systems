/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ShortExactSheafFiberCoefficientBoundary
import Ladic.ExactFunctorExtensionPresentation
import Ladic.SheafH1TorsorClass

/-! A coefficient-equivariant map of the original fiber torsors computes
the H1 coefficient morphism. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Abelian Opposite
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem sheafHOneFiberTorsor_coefficient_class_eq
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [EnoughInjectives (Sheaf J Ab.{max u v})]
    [HasExt.{max u v} (Sheaf J Ab.{max u v})]
    (F G : Sheaf J Ab.{max u v}) (f : F ⟶ G)
    (x : Sheaf.H.{max u v,max u v} F 1)
    (y : Sheaf.H.{max u v,max u v} G 1)
    (φ : AbelianSheafTorsor.CoefficientHom f
      (sheafH1FiberTorsor F x) (sheafH1FiberTorsor G y)) :
    Sheaf.H.map f 1 x = y := by
  let d := shortExactToInjectiveCokernel (injectiveCokernelSequence F)
    (injectiveCokernelSequence_shortExact F) G f
  have h := shortExactSheafFiberCoefficientHom_boundary
    (injectiveCokernelSequence F) (injectiveCokernelSequence G)
    (injectiveCokernelSequence_shortExact F) (injectiveCokernelSequence_shortExact G) d
    (sheafH1PresentationMap F x) (sheafH1PresentationMap G y)
    (sheafH1CokernelSection F x) (sheafH1CokernelSection G y)
    (sheafH1CokernelSection_naturality F x) (sheafH1CokernelSection_naturality G y)
    (fun _ => rfl) (fun _ => rfl) φ
  change x.comp (Ext.mk₀ f) (add_zero 1) = y
  exact (congrArg (fun z : Sheaf.H.{max u v,max u v} F 1 =>
    z.comp (Ext.mk₀ f) (add_zero 1)) (sheafH1PresentationMap_boundary F x)).symm.trans
      (h.trans (sheafH1PresentationMap_boundary G y))

end Ladic
