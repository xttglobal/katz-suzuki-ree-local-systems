/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorInjectiveFiberPresentation
public import Ladic.ShortExactSheafFiberTranslation
public import Ladic.SheafH1FiberEquality

/-! Surjectivity and uniqueness for the H1-to-torsor construction. The
proof uses the affine envelope to map the given torsor into an injective
sheaf, descends its quotient section, takes the Ext boundary, and
translates to the fixed forward presentation. This is the classical
correspondence of Stacks 03AG, Lemma 21.4.3. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
section Site
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [EnoughInjectives (Sheaf J Ab.{max u v})]
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]

/-- Every additive torsor is represented by a first sheaf cohomology
class. The displayed morphism is automatically an isomorphism. -/
theorem sheafH1FiberTorsor_exists_class (F : Sheaf J Ab.{max u v})
    (P : AbelianSheafTorsor F) :
    ∃ x : Sheaf.H.{max u v, max u v} F 1,
      Nonempty (AbelianSheafTorsor.Hom P (sheafH1FiberTorsor F x)) := by
  obtain ⟨s, hs, ⟨ψ⟩⟩ := torsor_equivariantMap_exists_fiber
    (injectiveCokernelSequence F) (injectiveCokernelSequence_shortExact F) P
    (torsorMapToInjective F P (Injective.under F) (Injective.ι F))
    (torsorMapToInjective_equivariant F P (Injective.under F) (Injective.ι F))
  let q := integerSheafHomOfSections (cokernel (Injective.ι F)) s hs
  let x : Sheaf.H.{max u v, max u v} F 1 := (Ext.mk₀ q).comp
    (injectiveCokernelSequence_shortExact F).extClass (by rfl : 0 + 1 = 1)
  obtain ⟨τ⟩ := shortExactSheafFiberHom_of_boundary_eq
    (injectiveCokernelSequence F) (injectiveCokernelSequence_shortExact F)
    q (sheafH1PresentationMap F x) s (sheafH1CokernelSection F x)
    hs (sheafH1CokernelSection_naturality F x)
    (integerSheafHomOfSections_apply (cokernel (Injective.ι F)) s hs)
    (fun _ => rfl) (sheafH1PresentationMap_boundary F x).symm
  exact ⟨x, ⟨ψ.comp τ⟩⟩

/-- The essential-surjectivity statement includes an equivariant sheaf
morphism together with its proved isomorphism property. -/
theorem sheafH1FiberTorsor_exists_equivariant_iso (F : Sheaf J Ab.{max u v})
    (P : AbelianSheafTorsor F) :
    ∃ x : Sheaf.H.{max u v, max u v} F 1,
      ∃ φ : AbelianSheafTorsor.Hom P (sheafH1FiberTorsor F x), IsIso φ.hom := by
  obtain ⟨x, ⟨φ⟩⟩ := sheafH1FiberTorsor_exists_class F P
  exact ⟨x, φ, φ.isIso⟩

end Site

/-- On the pro-etale site, no extra existence/classification hypotheses
are needed: its injective and Ext instances suffice. -/
theorem proetaleH1FiberTorsor_exists_equivariant_iso (X : Scheme.{u})
    (F : Sheaf (ProEt.topology X) Ab.{u + 1}) (P : AbelianSheafTorsor F) :
    ∃ x : Sheaf.H.{u + 1, u + 1} F 1,
      ∃ φ : AbelianSheafTorsor.Hom P (proetaleH1FiberTorsor X F x), IsIso φ.hom :=
  sheafH1FiberTorsor_exists_equivariant_iso F P

end Ladic
