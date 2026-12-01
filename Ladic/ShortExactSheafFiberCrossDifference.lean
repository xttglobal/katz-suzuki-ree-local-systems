/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AbelianTorsorCoefficientHom
import Ladic.ShortExactSheafFiberTorsor
import Ladic.SheafLocallyConstantDescent

/-! A coefficient-equivariant map of fibers gives a lift of the target
presentation minus the specified source presentation. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

def shortExactSheafFiberCrossDifference
  (S T : ShortComplex (Sheaf J Ab.{max u v})) (hS : S.ShortExact) (hT : T.ShortExact)
  (ψ : S ⟶ T)
  (q : ∀ U : Cᵒᵖ, S.X₃.obj.obj U) (r : ∀ U : Cᵒᵖ, T.X₃.obj.obj U)
  (hq : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (q U) = q V)
  (hr : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), T.X₃.obj.map f (r U) = r V)
  (φ : AbelianSheafTorsor.CoefficientHom ψ.τ₁
    (shortExactSheafFiberTorsor S hS q hq) (shortExactSheafFiberTorsor T hT r hr))
 :
    (shortExactSheafFiber S q hq).obj ⟶ T.X₂.obj ⋙ forget Ab.{max u v} where
  app U := ↾fun p =>
    let vp : S.X₂.obj.obj U := p.val
    let vφ : T.X₂.obj.obj U := (φ.hom.hom.app U p).val
    let vm : T.X₂.obj.obj U := ψ.τ₂.hom.app U vp
    vφ - vm
  naturality {U V} f := by
    ext p
    have hφ := congrArg Subtype.val
      (ConcreteCategory.congr_hom (φ.hom.hom.naturality f) p)
    have hψ := ConcreteCategory.congr_hom (ψ.τ₂.hom.naturality f) p.val
    let vp : S.X₂.obj.obj U := p.val
    let vφ : T.X₂.obj.obj U := (φ.hom.hom.app U p).val
    let vfφ : T.X₂.obj.obj V :=
      (φ.hom.hom.app V ((shortExactSheafFiber S q hq).obj.map f p)).val
    change vfφ = T.X₂.obj.map f vφ at hφ
    change ψ.τ₂.hom.app V (S.X₂.obj.map f vp) =
      T.X₂.obj.map f (ψ.τ₂.hom.app U vp) at hψ
    change vfφ - ψ.τ₂.hom.app V (S.X₂.obj.map f vp) =
      T.X₂.obj.map f (vφ - ψ.τ₂.hom.app U vp)
    rw [map_sub]
    exact congrArg₂ (fun a b => a - b) hφ hψ

theorem shortExactSheafFiberCrossDifference_constant
  (S T : ShortComplex (Sheaf J Ab.{max u v})) (hS : S.ShortExact) (hT : T.ShortExact)
  (ψ : S ⟶ T)
  (q : ∀ U : Cᵒᵖ, S.X₃.obj.obj U) (r : ∀ U : Cᵒᵖ, T.X₃.obj.obj U)
  (hq : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (q U) = q V)
  (hr : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), T.X₃.obj.map f (r U) = r V)
  (φ : AbelianSheafTorsor.CoefficientHom ψ.τ₁
    (shortExactSheafFiberTorsor S hS q hq) (shortExactSheafFiberTorsor T hT r hr))
 (U : Cᵒᵖ)
    (p t : (shortExactSheafFiber S q hq).obj.obj U) :
    (shortExactSheafFiberCrossDifference S T hS hT ψ q r hq hr φ).app U p =
      (shortExactSheafFiberCrossDifference S T hS hT ψ q r hq hr φ).app U t := by
  obtain ⟨a, ha, _⟩ := (shortExactSheafFiberTorsor S hS q hq).existsUnique_act p t
  rw [← ha]
  have hφ := congrArg Subtype.val (φ.equivariant a p)
  have hψ := ConcreteCategory.congr_hom (congrArg (fun f : S.X₁ ⟶ T.X₂ => f.hom.app U) ψ.comm₁₂.symm) a
  let vp : S.X₂.obj.obj U := p.val
  let vφ : T.X₂.obj.obj U := (φ.hom.hom.app U p).val
  let vaφ : T.X₂.obj.obj U :=
    (φ.hom.hom.app U (shortExactSheafFiberAct S q hq a p)).val
  change vφ - ψ.τ₂.hom.app U vp = vaφ - ψ.τ₂.hom.app U (S.f.hom.app U a + vp)
  change vaφ = T.f.hom.app U (ψ.τ₁.hom.app U a) + vφ at hφ
  change ψ.τ₂.hom.app U (S.f.hom.app U a) =
    T.f.hom.app U (ψ.τ₁.hom.app U a) at hψ
  rw [hφ, map_add, hψ, add_sub_add_left_eq_sub]

theorem shortExactSheafFiberCrossHom_exists_difference_lift
  (S T : ShortComplex (Sheaf J Ab.{max u v})) (hS : S.ShortExact) (hT : T.ShortExact)
  (ψ : S ⟶ T)
  (q : ∀ U : Cᵒᵖ, S.X₃.obj.obj U) (r : ∀ U : Cᵒᵖ, T.X₃.obj.obj U)
  (hq : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (q U) = q V)
  (hr : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), T.X₃.obj.map f (r U) = r V)
  (φ : AbelianSheafTorsor.CoefficientHom ψ.τ₁
    (shortExactSheafFiberTorsor S hS q hq) (shortExactSheafFiberTorsor T hT r hr))
 :
    ∃ b : ∀ U : Cᵒᵖ, T.X₂.obj.obj U,
      (∀ {U V : Cᵒᵖ} (f : U ⟶ V), T.X₂.obj.map f (b U) = b V) ∧
      ∀ U, T.g.hom.app U (b U) = r U - ψ.τ₃.hom.app U (q U) := by
  let P := shortExactSheafFiberTorsor S hS q hq
  let B := (sheafCompose J (forget Ab.{max u v})).obj T.X₂
  obtain ⟨b, hb, hval⟩ := sheaf_locallyConstantMap_exists_sections P.carrier B
    P.locally_nonempty (shortExactSheafFiberCrossDifference S T hS hT ψ q r hq hr φ)
    (shortExactSheafFiberCrossDifference_constant S T hS hT ψ q r hq hr φ)
  refine ⟨b, hb, ?_⟩
  intro U
  have hQ : Presieve.IsSheaf J (T.X₃.obj ⋙ forget Ab.{max u v}) :=
    (isSheaf_iff_isSheaf_of_type J _).mp
      ((sheafCompose J (forget Ab.{max u v})).obj T.X₃).property
  apply (hQ _ (P.locally_nonempty U.unop)).isSeparatedFor.ext
  intro V f hf
  obtain ⟨p⟩ := hf
  have hp : S.g.hom.app (op V) p.val = q (op V) := p.property
  have hφ : T.g.hom.app (op V) (φ.hom.hom.app (op V) p).val = r (op V) :=
    (φ.hom.hom.app (op V) p).property
  have hψ := ConcreteCategory.congr_hom
    (congrArg (fun a : S.X₂ ⟶ T.X₃ => a.hom.app (op V)) ψ.comm₂₃.symm) p.val
  change ψ.τ₃.hom.app (op V) (S.g.hom.app (op V) p.val) =
    T.g.hom.app (op V) (ψ.τ₂.hom.app (op V) p.val) at hψ
  have hn := ConcreteCategory.congr_hom (ψ.τ₃.hom.naturality f.op) (q U)
  let vp : S.X₂.obj.obj (op V) := p.val
  let vφ : T.X₂.obj.obj (op V) := (φ.hom.hom.app (op V) p).val
  have hv : b (op V) = vφ - ψ.τ₂.hom.app (op V) vp := by
    have hd := hval (op V) p
    change vφ - ψ.τ₂.hom.app (op V) vp = b (op V) at hd
    exact hd.symm
  change T.X₃.obj.map f.op (T.g.hom.app U (b U)) =
    T.X₃.obj.map f.op (r U - ψ.τ₃.hom.app U (q U))
  rw [map_sub, hr f.op]
  have hqψ : T.X₃.obj.map f.op (ψ.τ₃.hom.app U (q U)) =
      ψ.τ₃.hom.app (op V) (q (op V)) :=
    hn.symm.trans (congrArg (ψ.τ₃.hom.app (op V)) (hq f.op))
  rw [hqψ]
  calc
    _ = T.g.hom.app (op V) (T.X₂.obj.map f.op (b U)) :=
      (ConcreteCategory.congr_hom (T.g.hom.naturality f.op) (b U)).symm
    _ = T.g.hom.app (op V) (b (op V)) := congrArg (T.g.hom.app (op V)) (hb f.op)
    _ = T.g.hom.app (op V)
        (vφ - ψ.τ₂.hom.app (op V) vp) :=
      congrArg (T.g.hom.app (op V)) hv
    _ = _ := by rw [map_sub, hφ, ← hψ, hp]

end Ladic
