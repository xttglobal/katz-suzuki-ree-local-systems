/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafH1TorsorClassification

/-! Every additive torsor has exactly one H1 class, up to an equivariant
sheaf isomorphism. -/

@[expose] public noncomputable section
open CategoryTheory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The inverse of an equivariant torsor morphism is equivariant. -/
def AbelianSheafTorsor.Hom.inv {F : Sheaf J Ab.{max u v}}
    {P Q : AbelianSheafTorsor F} (f : AbelianSheafTorsor.Hom P Q) :
    AbelianSheafTorsor.Hom Q P := by
  letI := f.isIso
  refine { hom := CategoryTheory.inv f.hom, equivariant := ?_ }
  intro U a q
  apply f.app_injective U
  have hi (t : Q.carrier.obj.obj U) :
      f.hom.hom.app U ((CategoryTheory.inv f.hom).hom.app U t) = t :=
    congrArg (fun g : Q.carrier ⟶ Q.carrier => g.hom.app U t)
      (IsIso.inv_hom_id f.hom)
  change f.hom.hom.app U ((CategoryTheory.inv f.hom).hom.app U (Q.act a q)) =
    f.hom.hom.app U (P.act a ((CategoryTheory.inv f.hom).hom.app U q))
  rw [hi, f.equivariant, hi]

/-- Exact classification without quotienting the torsor type: every
torsor has one and only one class admitting an equivariant isomorphism. -/
theorem sheafH1FiberTorsor_existsUnique_class
    [EnoughInjectives (Sheaf J Ab.{max u v})]
    [HasExt.{max u v} (Sheaf J Ab.{max u v})]
    (F : Sheaf J Ab.{max u v}) (P : AbelianSheafTorsor F) :
    ∃! x : Sheaf.H.{max u v, max u v} F 1,
      Nonempty (AbelianSheafTorsor.Hom P (sheafH1FiberTorsor F x)) := by
  obtain ⟨x, ⟨φ⟩⟩ := sheafH1FiberTorsor_exists_class F P
  refine ⟨x, ⟨φ⟩, ?_⟩
  rintro y ⟨ψ⟩
  exact sheafH1FiberTorsor_class_eq_of_hom F y x (ψ.inv.comp φ)

/-- The full unique-class statement for pro-etale H1. -/
theorem proetaleH1FiberTorsor_existsUnique_class (X : Scheme.{u})
    (F : Sheaf (ProEt.topology X) Ab.{u + 1}) (P : AbelianSheafTorsor F) :
    ∃! x : Sheaf.H.{u + 1, u + 1} F 1,
      Nonempty (AbelianSheafTorsor.Hom P (proetaleH1FiberTorsor X F x)) :=
  sheafH1FiberTorsor_existsUnique_class F P

end Ladic
