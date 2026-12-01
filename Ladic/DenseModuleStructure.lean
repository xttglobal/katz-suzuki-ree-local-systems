/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.DenseModuleRestriction
public import Mathlib.Algebra.Module.TransferInstance

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
universe v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section
variable {D : Type*} [Category* D] {K : GrothendieckTopology D}
    (R : Sheaf K RingCat.{v}) (N : Sheaf K Ab.{v})

/-- The presheaf of a scalar paired with an additive section. -/
def moduleScalarPairs : Dᵒᵖ ⥤ Type v where
  obj U := R.obj.obj U × N.obj.obj U
  map f := ↾fun x => (R.obj.map f x.1, N.obj.map f x.2)
  map_id U := by ext x <;> simp
  map_comp f g := by ext x <;> simp

end

section
variable {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) (K : GrothendieckTopology D)
    [G.IsCoverDense K] [G.IsLocallyFull K]
    [K.HasSheafCompose (forget Ab.{v})]
    (R : Sheaf K RingCat.{v}) (N : Sheaf K Ab.{v})
    (β : G.op ⋙ moduleScalarPairs R N ⟶ G.op ⋙ N.obj ⋙ forget Ab.{v})

/-- Glue scalar multiplication from the dense subsite into the abelian sheaf.
The source is merely a presheaf; only the target needs descent. -/
noncomputable def denseScalarAction (U : Dᵒᵖ) (r : R.obj.obj U) (m : N.obj.obj U) :
    N.obj.obj U :=
  (Functor.IsCoverDense.Types.presheafHom
    (ℱ' := (sheafCompose K (forget Ab.{v})).obj N) β).app U (r, m)

theorem denseScalarAction_restrict (U : Dᵒᵖ) (V : Cᵒᵖ) (f : U ⟶ G.op.obj V)
    (r : R.obj.obj U) (m : N.obj.obj U) :
    N.obj.map f (denseScalarAction G K R N β U r m) =
      β.app V (R.obj.map f r, N.obj.map f m) := by
  exact Functor.IsCoverDense.Types.appHom_restrict
    (ℱ := moduleScalarPairs R N) (ℱ' := (sheafCompose K (forget Ab.{v})).obj N) β f (r, m)

theorem denseScalarAction_image (V : Cᵒᵖ) (r : R.obj.obj (G.op.obj V))
    (m : N.obj.obj (G.op.obj V)) :
    denseScalarAction G K R N β (G.op.obj V) r m = β.app V (r, m) := by
  simpa using denseScalarAction_restrict G K R N β (G.op.obj V) V (𝟙 _) r m

variable (localModule : ∀ V : Cᵒᵖ, Module (R.obj.obj (G.op.obj V)) (N.obj.obj (G.op.obj V)))
    (hβ : ∀ V r m, β.app V (r, m) =
      @SMul.smul _ _ (localModule V).toSMul r m)

/-- The module laws descend from the dense subsite because equality of
sections of the abelian sheaf can be tested there. -/
noncomputable abbrev denseModuleStructure (U : Dᵒᵖ) : Module (R.obj.obj U) (N.obj.obj U) := by
  letI : SMul (R.obj.obj U) (N.obj.obj U) := ⟨denseScalarAction G K R N β U⟩
  letI (k : StructuredArrow U G.op) :
      Module (R.obj.obj U) (N.obj.obj (G.op.obj k.right)) := by
    letI := localModule k.right
    exact Module.compHom _ (R.obj.map k.hom).hom
  let q : N.obj.obj U →+ ∀ k : StructuredArrow U G.op, N.obj.obj (G.op.obj k.right) := {
    toFun := fun m k => N.obj.map k.hom m
    map_zero' := by funext k; exact (N.obj.map k.hom).hom.map_zero
    map_add' := fun m n => by funext k; exact (N.obj.map k.hom).hom.map_add m n }
  have hq : Function.Injective q := by
    intro m n h
    apply Functor.IsCoverDense.ext G ((sheafCompose K (forget Ab.{v})).obj N) U.unop
    intro V f
    exact congrFun h (StructuredArrow.mk f.op)
  exact Function.Injective.module (R.obj.obj U) q hq (fun r m => by
    funext k
    exact (denseScalarAction_restrict G K R N β U k.right k.hom r m).trans
      (hβ k.right (R.obj.map k.hom r) (N.obj.map k.hom m)))

/-- Restriction remains semilinear for the descended module structures. -/
theorem denseModuleStructure_map_smul {U V : Dᵒᵖ} (f : U ⟶ V)
    (r : R.obj.obj U) (m : N.obj.obj U) :
    N.obj.map f (denseScalarAction G K R N β U r m) =
      denseScalarAction G K R N β V (R.obj.map f r) (N.obj.map f m) :=
  congrArg (fun z => z (r, m))
    ((Functor.IsCoverDense.Types.presheafHom
      (ℱ' := (sheafCompose K (forget Ab.{v})).obj N) β).naturality f).symm

/-- The descended scalar action is compatible with the original restriction maps. -/
noncomputable def denseModulePresheaf : PresheafOfModules.{v} R.obj where
  obj := fun U => by
      letI := denseModuleStructure G K R N β localModule hβ U
      exact ModuleCat.of (R.obj.obj U) (N.obj.obj U)
  map := fun {U V} f => by
      letI := denseModuleStructure G K R N β localModule hβ U
      letI := denseModuleStructure G K R N β localModule hβ V
      exact ModuleCat.ofHom (X := ModuleCat.of (R.obj.obj U) (N.obj.obj U))
        (Y := (ModuleCat.restrictScalars (R.obj.map f).hom).obj
          (ModuleCat.of (R.obj.obj V) (N.obj.obj V))) {
        toAddHom := (N.obj.map f).hom.toAddHom
        map_smul' := fun r m => denseModuleStructure_map_smul G K R N β f r m }
  map_id := fun U => by
    letI := denseModuleStructure G K R N β localModule hβ U
    apply ConcreteCategory.hom_ext
    intro m
    exact congrArg (fun z => z m) (N.obj.map_id U)
  map_comp := fun {U V W} f g => by
    letI := denseModuleStructure G K R N β localModule hβ U
    letI := denseModuleStructure G K R N β localModule hβ V
    letI := denseModuleStructure G K R N β localModule hβ W
    apply ConcreteCategory.hom_ext
    intro m
    exact congrArg (fun z => z m) (N.obj.map_comp f g)

/-- An abelian sheaf with module structures and compatible scalar action on
the dense subsite extends to a module sheaf on the ambient site. -/
noncomputable def denseModuleSheaf : SheafOfModules.{v} R where
  val := denseModulePresheaf G K R N β localModule hβ
  isSheaf := N.property

end
end Ladic
