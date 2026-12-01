/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ShortExactSheafFiberTorsor
public import Ladic.SheafLocallyConstantDescent

/-! An equivariant morphism between two fibers gives a global lift of
the difference of their defining sections. This is the injectivity
argument in the classical H1-torsor correspondence, Stacks 03AG. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (S : ShortComplex (Sheaf J Ab.{max u v})) (hS : S.ShortExact)
  (q r : ∀ U : Cᵒᵖ, S.X₃.obj.obj U)
  (hq : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (q U) = q V)
  (hr : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (r U) = r V)
  (φ : AbelianSheafTorsor.Hom (shortExactSheafFiberTorsor S hS q hq)
    (shortExactSheafFiberTorsor S hS r hr))

/-- The difference between a point and its image in another fiber. -/
def shortExactSheafFiberDifference :
    (shortExactSheafFiber S q hq).obj ⟶ S.X₂.obj ⋙ forget Ab.{max u v} where
  app U := ↾fun p =>
    let vp : S.X₂.obj.obj U := p.val
    let vφ : S.X₂.obj.obj U := (φ.hom.hom.app U p).val
    vφ - vp
  naturality {U V} f := by
    ext p
    change {b : S.X₂.obj.obj U // S.g.hom.app U b = q U} at p
    let vp : S.X₂.obj.obj U := p.val
    let vφ : S.X₂.obj.obj U := (φ.hom.hom.app U p).val
    let vfφ : S.X₂.obj.obj V :=
      (φ.hom.hom.app V ((shortExactSheafFiber S q hq).obj.map f p)).val
    have h := congrArg Subtype.val
      (ConcreteCategory.congr_hom (φ.hom.hom.naturality f) p)
    change vfφ = S.X₂.obj.map f vφ at h
    change vfφ - S.X₂.obj.map f vp = (S.X₂.obj.map f).hom (vφ - vp)
    rw [map_sub, h]

/-- Equivariance makes the difference independent of the chosen local point. -/
theorem shortExactSheafFiberDifference_constant (U : Cᵒᵖ)
    (p t : (shortExactSheafFiber S q hq).obj.obj U) :
    (shortExactSheafFiberDifference S hS q r hq hr φ).app U p =
      (shortExactSheafFiberDifference S hS q r hq hr φ).app U t := by
  change {b : S.X₂.obj.obj U // S.g.hom.app U b = q U} at p t
  obtain ⟨a, ha, _⟩ := (shortExactSheafFiberTorsor S hS q hq).existsUnique_act p t
  rw [← ha]
  let vp : S.X₂.obj.obj U := p.val
  let vφ : S.X₂.obj.obj U := (φ.hom.hom.app U p).val
  let vaφ : S.X₂.obj.obj U :=
    (φ.hom.hom.app U (shortExactSheafFiberAct S q hq a p)).val
  have h := congrArg Subtype.val (φ.equivariant a p)
  change vaφ = S.f.hom.app U a + vφ at h
  change vφ - vp = vaφ - (S.f.hom.app U a + vp)
  rw [h, add_sub_add_left_eq_sub]

include hS hq hr φ in
/-- The local differences glue to a compatible global lift of r-q.
No choice of global point of either torsor is required. -/
theorem shortExactSheafFiberHom_exists_difference_lift :
    ∃ b : ∀ U : Cᵒᵖ, S.X₂.obj.obj U,
      (∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₂.obj.map f (b U) = b V) ∧
      ∀ U, S.g.hom.app U (b U) = r U - q U := by
  let P := shortExactSheafFiberTorsor S hS q hq
  let B := (sheafCompose J (forget Ab.{max u v})).obj S.X₂
  obtain ⟨b, hb, hval⟩ := sheaf_locallyConstantMap_exists_sections P.carrier B
    P.locally_nonempty (shortExactSheafFiberDifference S hS q r hq hr φ)
    (shortExactSheafFiberDifference_constant S hS q r hq hr φ)
  refine ⟨b, hb, ?_⟩
  intro U
  have hQ : Presieve.IsSheaf J (S.X₃.obj ⋙ forget Ab.{max u v}) :=
    (isSheaf_iff_isSheaf_of_type J _).mp
      ((sheafCompose J (forget Ab.{max u v})).obj S.X₃).property
  apply (hQ _ (P.locally_nonempty U.unop)).isSeparatedFor.ext
  intro V f hf
  obtain ⟨p⟩ := hf
  change {b : S.X₂.obj.obj (op V) // S.g.hom.app (op V) b = q (op V)} at p
  change S.X₃.obj.map f.op (S.g.hom.app U (b U)) =
    (S.X₃.obj.map f.op).hom (r U - q U)
  rw [map_sub, hr f.op, hq f.op]
  let vp : S.X₂.obj.obj (op V) := p.val
  let vφ : S.X₂.obj.obj (op V) := (φ.hom.hom.app (op V) p).val
  have hp : S.g.hom.app (op V) vp = q (op V) := p.property
  have hφ : S.g.hom.app (op V) vφ = r (op V) :=
    (φ.hom.hom.app (op V) p).property
  calc
    _ = S.g.hom.app (op V) (S.X₂.obj.map f.op (b U)) :=
      (ConcreteCategory.congr_hom (S.g.hom.naturality f.op) (b U)).symm
    _ = S.g.hom.app (op V) (b (op V)) := congrArg (S.g.hom.app (op V)) (hb f.op)
    _ = S.g.hom.app (op V) (vφ - vp) :=
      congrArg (S.g.hom.app (op V)) (hval (op V) p).symm
    _ = r (op V) - q (op V) := by rw [map_sub, hφ, hp]

end Ladic
