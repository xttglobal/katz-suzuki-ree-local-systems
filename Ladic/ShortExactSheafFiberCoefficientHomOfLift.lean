/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AbelianTorsorCoefficientHom
import Ladic.ShortExactSheafFiberTorsor
import Mathlib.Tactic.Abel

/-! A compatible lift of the presentation difference constructs the
coefficient-equivariant map, with the original coefficient morphism. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def shortExactSheafFiberCoefficientHomOfLift
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (S T : ShortComplex (Sheaf J Ab.{max u v})) (hS : S.ShortExact) (hT : T.ShortExact)
    (ψ : S ⟶ T)
    (s : ∀ U : Cᵒᵖ, S.X₃.obj.obj U) (t : ∀ U : Cᵒᵖ, T.X₃.obj.obj U)
    (hs : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (s U) = s V)
    (ht : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), T.X₃.obj.map f (t U) = t V)
    (b : ∀ U : Cᵒᵖ, T.X₂.obj.obj U)
    (hb : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), T.X₂.obj.map f (b U) = b V)
    (hg : ∀ U, T.g.hom.app U (b U) = t U - ψ.τ₃.hom.app U (s U)) :
    AbelianSheafTorsor.CoefficientHom ψ.τ₁
      (shortExactSheafFiberTorsor S hS s hs) (shortExactSheafFiberTorsor T hT t ht) where
  hom := { hom := {
    app U := ↾fun p =>
      let vp : S.X₂.obj.obj U := p.val
      ⟨ψ.τ₂.hom.app U vp + b U, by
        have hc := ConcreteCategory.congr_hom
          (congrArg (fun f : S.X₂ ⟶ T.X₃ => f.hom.app U) ψ.comm₂₃) vp
        have hp : S.g.hom.app U vp = s U := p.property
        change T.g.hom.app U (ψ.τ₂.hom.app U vp + b U) = t U
        change T.g.hom.app U (ψ.τ₂.hom.app U vp) =
          ψ.τ₃.hom.app U (S.g.hom.app U vp) at hc
        rw [map_add, hc, hp, hg U]
        abel⟩
    naturality := by
      intro U V f
      apply ConcreteCategory.ext_apply
      intro p
      apply Subtype.ext
      let vp : S.X₂.obj.obj U := p.val
      change ψ.τ₂.hom.app V (S.X₂.obj.map f vp) + b V =
        T.X₂.obj.map f (ψ.τ₂.hom.app U vp + b U)
      rw [map_add, hb f]
      exact congrArg (fun a => a + b V)
        (ConcreteCategory.congr_hom (ψ.τ₂.hom.naturality f) vp) } }
  equivariant {U} a p := by
    apply Subtype.ext
    let vp : S.X₂.obj.obj U := p.val
    have hc := ConcreteCategory.congr_hom
      (congrArg (fun f : S.X₁ ⟶ T.X₂ => f.hom.app U) ψ.comm₁₂.symm) a
    change ψ.τ₂.hom.app U (S.f.hom.app U a + vp) + b U =
      T.f.hom.app U (ψ.τ₁.hom.app U a) + (ψ.τ₂.hom.app U vp + b U)
    change ψ.τ₂.hom.app U (S.f.hom.app U a) =
      T.f.hom.app U (ψ.τ₁.hom.app U a) at hc
    rw [map_add, hc, add_assoc]

end Ladic
