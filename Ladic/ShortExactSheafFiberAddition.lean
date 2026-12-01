/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianSheafTorsorPairing
public import Ladic.ShortExactSheafFiberTranslation

@[expose] public noncomputable section

universe u v
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Fibers
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (S : ShortComplex (Sheaf J Ab.{max u v})) (hS : S.ShortExact)
  (s t : ∀ U : Cᵒᵖ, S.X₃.obj.obj U)
  (hs : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (s U) = s V)
  (ht : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (t U) = t V)

include hs ht in
theorem shortExactSheafFiberSum_naturality {U V : Cᵒᵖ} (f : U ⟶ V) :
    S.X₃.obj.map f (s U + t U) = s V + t V :=
  (map_add _ _ _).trans (congrArg₂ (· + ·) (hs f) (ht f))

/-- The fiber over the sum of two compatible quotient sections. -/
def shortExactSheafSumFiberTorsor : AbelianSheafTorsor S.X₁ :=
  shortExactSheafFiberTorsor S hS (fun U => s U + t U)
    (shortExactSheafFiberSum_naturality S s t hs ht)

/-- Addition in the middle sheaf gives a natural torsor pairing into the
fiber over the sum. -/
def shortExactSheafFiberAddPairing : AbelianSheafTorsor.Pairing
    (shortExactSheafFiberTorsor S hS s hs) (shortExactSheafFiberTorsor S hS t ht)
    (shortExactSheafSumFiberTorsor S hS s t hs ht) where
  app {U} p q := by
    change {a : S.X₂.obj.obj U // S.g.hom.app U a = s U} at p
    change {a : S.X₂.obj.obj U // S.g.hom.app U a = t U} at q
    refine ⟨p.1 + q.1, ?_⟩
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) p.2 q.2)
  naturality {U V} f p q := by
    apply Subtype.ext
    change {a : S.X₂.obj.obj U // S.g.hom.app U a = s U} at p
    change {a : S.X₂.obj.obj U // S.g.hom.app U a = t U} at q
    exact (S.X₂.obj.map f).hom.map_add p.1 q.1
  equivariant {U} a b p q := by
    apply Subtype.ext
    change {a : S.X₂.obj.obj U // S.g.hom.app U a = s U} at p
    change {a : S.X₂.obj.obj U // S.g.hom.app U a = t U} at q
    change (S.f.hom.app U a + p.1) + (S.f.hom.app U b + q.1) =
      S.f.hom.app U (a + b) + (p.1 + q.1)
    rw [map_add]
    abel

/-- Translate a sum fiber to a third fiber whenever its Ext boundary is
the sum of the first two boundaries. -/
def shortExactSheafFiberAddPairingOfBoundary
    [HasExt.{max u v} (Sheaf J Ab.{max u v})]
    (z : ∀ U : Cᵒᵖ, S.X₃.obj.obj U)
    (hz : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (z U) = z V)
    (a b c : constantIntegerSheaf (J := J) ⟶ S.X₃)
    (ha : ∀ U, a.hom.app U (constantIntegerSheafOne U) = s U)
    (hb : ∀ U, b.hom.app U (constantIntegerSheafOne U) = t U)
    (hc : ∀ U, c.hom.app U (constantIntegerSheafOne U) = z U)
    (h : (Ext.mk₀ a).comp hS.extClass (by rfl : 0 + 1 = 1) +
      (Ext.mk₀ b).comp hS.extClass (by rfl : 0 + 1 = 1) =
      (Ext.mk₀ c).comp hS.extClass (by rfl : 0 + 1 = 1)) :
    AbelianSheafTorsor.Pairing (shortExactSheafFiberTorsor S hS s hs)
      (shortExactSheafFiberTorsor S hS t ht) (shortExactSheafFiberTorsor S hS z hz) := by
  have he : (Ext.mk₀ (a + b)).comp hS.extClass (by rfl : 0 + 1 = 1) =
      (Ext.mk₀ c).comp hS.extClass (by rfl : 0 + 1 = 1) := by
    rw [Ext.mk₀_add, Ext.add_comp]
    exact h
  have hab : ∀ U, (a + b).hom.app U (constantIntegerSheafOne U) = s U + t U := by
    intro U
    exact congrArg₂ (· + ·) (ha U) (hb U)
  exact (shortExactSheafFiberAddPairing S hS s t hs ht).postcomp
    (Classical.choice (shortExactSheafFiberHom_of_boundary_eq S hS (a + b) c
      (fun U => s U + t U) z (shortExactSheafFiberSum_naturality S s t hs ht) hz
      hab hc he))

end Fibers
end Ladic
