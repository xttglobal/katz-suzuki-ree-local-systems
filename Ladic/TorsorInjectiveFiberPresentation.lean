/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorAffineEnvelopeSheaf
public import Ladic.ShortExactSheafFiberTorsor
public import Ladic.SheafLocallyConstantDescent

/-! The quotient of an equivariant map into an extension is constant on
torsor fibers and descends to global sections. For an injective embedding
this presents every torsor by the same cokernel used in the forward H1
construction. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- An equivariant map to an extension presents the torsor as a fiber
over a compatible global quotient section. -/
theorem torsor_equivariantMap_exists_fiber
    (S : ShortComplex (Sheaf J Ab.{max u v})) (hS : S.ShortExact)
    (P : AbelianSheafTorsor S.X₁)
    (α : P.carrier.obj ⟶ S.X₂.obj ⋙ forget Ab.{max u v})
    (hα : ∀ (U : Cᵒᵖ) (a : S.X₁.obj.obj U) (p : P.carrier.obj.obj U),
      let v : S.X₂.obj.obj U := α.app U p
      α.app U (P.act a p) = S.f.hom.app U a + v) :
    ∃ s : ∀ U : Cᵒᵖ, S.X₃.obj.obj U,
      ∃ hs : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (s U) = s V,
        Nonempty (AbelianSheafTorsor.Hom P (shortExactSheafFiberTorsor S hS s hs)) := by
  let β := α ≫ Functor.whiskerRight S.g.hom (forget Ab.{max u v})
  have hβ : ∀ U (p q : P.carrier.obj.obj U), β.app U p = β.app U q := by
    intro U p q
    obtain ⟨a, ha, _⟩ := P.existsUnique_act p q
    rw [← ha]
    let v : S.X₂.obj.obj U := α.app U p
    have he : α.app U (P.act a p) = S.f.hom.app U a + v := hα U a p
    have hz : S.g.hom.app U (S.f.hom.app U a) = 0 :=
      ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app U) S.zero) a
    change S.g.hom.app U v = S.g.hom.app U (α.app U (P.act a p))
    rw [he, map_add, hz, zero_add]
  obtain ⟨s, hs, hval⟩ := sheaf_locallyConstantMap_exists_sections P.carrier
    ((sheafCompose J (forget Ab.{max u v})).obj S.X₃) P.locally_nonempty β hβ
  refine ⟨s, hs, ⟨{
    hom := ObjectProperty.homMk {
      app U := ↾fun p => ⟨α.app U p, hval U p⟩
      naturality {U V} f := by
        ext p
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (α.naturality f) p }
    equivariant := ?_ }⟩⟩
  intro U a p
  apply Subtype.ext
  exact hα U a p

end Ladic
