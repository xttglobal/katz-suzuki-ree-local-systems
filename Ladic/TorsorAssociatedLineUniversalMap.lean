/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorAssociatedLineFrames

/-! A natural family of module vectors with the torsor's weight-one action
extends canonically to a map from its associated line. The extension is
constructed by sheaf gluing on the torsor's local-section sieve. -/

@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v})
  (P : AbelianSheafTorsor (ringUnitsSheaf R))
  (N : SheafOfModules.{max u v} (frameCoefficientRing R))

structure TorsorModuleFamily where
  app {U : Cᵒᵖ} : P.carrier.obj.obj U → N.val.obj U
  naturality {U V : Cᵒᵖ} (f : U ⟶ V) (p : P.carrier.obj.obj U) :
    (N.val.map f (app p) : N.val.obj V) = app (P.carrier.obj.map f p)
  equivariant {U : Cᵒᵖ} (a : (R.obj.obj U)ˣ) (p : P.carrier.obj.obj U) :
    app (P.act (Additive.ofMul a) p) = (a : R.obj.obj U) • app p

namespace TorsorModuleFamily
variable {R P N} (μ : TorsorModuleFamily R P N)

def localValue {U : Cᵒᵖ} (p : P.carrier.obj.obj U) :
    (torsorAssociatedLine R P).val.obj U →ₗ[R.obj.obj U] N.val.obj U :=
  (LinearMap.toSpanSingleton (R.obj.obj U) (N.val.obj U) (μ.app p)).comp
    (torsorAssociatedLineEvaluation R P p).toLinearMap

theorem localValue_apply {U : Cᵒᵖ} (p : P.carrier.obj.obj U)
    (x : (torsorAssociatedLine R P).val.obj U) :
    μ.localValue p x = torsorAssociatedLineEvaluation R P p x • μ.app p := rfl

theorem localValue_independent {U : Cᵒᵖ} (p q : P.carrier.obj.obj U)
    (x : (torsorAssociatedLine R P).val.obj U) : μ.localValue p x = μ.localValue q x := by
  obtain ⟨a, ha, _⟩ := P.existsUnique_act p q
  subst q
  let a' : (R.obj.obj U)ˣ := (a : Additive ((R.obj.obj U)ˣ)).toMul
  have he : torsorAssociatedLineEvaluation R P (P.act (Additive.ofMul a') p) x =
      (↑(a'⁻¹) : R.obj.obj U) * torsorAssociatedLineEvaluation R P p x :=
    x.2.2 (Over.mk (𝟙 U.unop)) a' p
  change torsorAssociatedLineEvaluation R P p x • μ.app p =
    torsorAssociatedLineEvaluation R P (P.act (Additive.ofMul a') p) x •
      μ.app (P.act (Additive.ofMul a') p)
  rw [he, μ.equivariant, smul_smul]
  congr 1
  rw [mul_right_comm, a'.inv_mul, one_mul]

theorem localValue_restrict {U V : Cᵒᵖ} (f : U ⟶ V)
    (p : P.carrier.obj.obj U) (x : (torsorAssociatedLine R P).val.obj U) :
    (N.val.map f (μ.localValue p x) : N.val.obj V) =
      μ.localValue (P.carrier.obj.map f p) ((torsorAssociatedLine R P).val.map f x) := by
  change (N.val.map f (torsorAssociatedLineEvaluation R P p x • μ.app p) : N.val.obj V) = _
  exact (N.val.map_smul f _ _).trans
    (congrArg₂ (fun (r : R.obj.obj V) (z : N.val.obj V) => r • z)
      (torsorAssociatedLineEvaluation_restrict R P f.unop p x).symm
      (μ.naturality f p))

private theorem target_isSheaf : Presieve.IsSheaf J (moduleFrameUnderlying R N) :=
  (isSheaf_iff_isSheaf_of_type J _).mp
    (Presheaf.isSheaf_comp_of_isSheaf J N.val.presheaf (forget Ab) N.isSheaf)

theorem existsUnique_section {U : C} (x : (torsorAssociatedLine R P).val.obj (op U)) :
    ∃! y : N.val.obj (op U), ∀ (V : C) (f : V ⟶ U) (p : P.carrier.obj.obj (op V)),
      (N.val.map f.op y : N.val.obj (op V)) =
        μ.localValue p ((torsorAssociatedLine R P).val.map f.op x) := by
  classical
  let S := sheafSectionsSieve P.carrier U
  have hS : S ∈ J U := P.locally_nonempty U
  let a : Presieve.FamilyOfElements (moduleFrameUnderlying R N) (S : Presieve U) :=
    fun _ f hf => μ.localValue (Classical.choice hf) ((torsorAssociatedLine R P).val.map f.op x)
  have hav {V : C} (f : V ⟶ U) (hf : S f) (p : P.carrier.obj.obj (op V)) :
      a f hf = μ.localValue p ((torsorAssociatedLine R P).val.map f.op x) :=
    μ.localValue_independent _ p _
  have ha : a.Compatible := by
    intro V W Z g h f k hf hk hfk
    change (N.val.map g.op (μ.localValue (Classical.choice hf)
      ((torsorAssociatedLine R P).val.map f.op x)) : N.val.obj (op Z)) =
      N.val.map h.op (μ.localValue (Classical.choice hk) ((torsorAssociatedLine R P).val.map k.op x))
    rw [μ.localValue_restrict, μ.localValue_restrict]
    have hx : ((torsorAssociatedLine R P).val.map g.op
        ((torsorAssociatedLine R P).val.map f.op x) :
          (torsorAssociatedLine R P).val.obj (op Z)) =
        (torsorAssociatedLine R P).val.map h.op ((torsorAssociatedLine R P).val.map k.op x) :=
      ((torsorAssociatedLine R P).val.map_comp_apply f.op g.op x).symm.trans
        (((torsorAssociatedLine R P).val.congr_map_apply
          (congrArg Quiver.Hom.op hfk) x).trans
          ((torsorAssociatedLine R P).val.map_comp_apply k.op h.op x))
    exact (congrArg (μ.localValue (P.carrier.obj.map g.op (Classical.choice hf))) hx).trans
      (μ.localValue_independent _ _ _)
  let y := (target_isSheaf (R := R) (N := N) S hS).amalgamate a ha
  refine ⟨y, ?_, ?_⟩
  · intro V f p
    exact ((target_isSheaf (R := R) (N := N) S hS).valid_glue ha f ⟨p⟩).trans
      (hav f ⟨p⟩ p)
  · intro y' hy'
    apply (target_isSheaf (R := R) (N := N) S hS).isSeparatedFor.ext
    intro V f hf
    exact (hy' V f (Classical.choice hf)).trans
      ((target_isSheaf (R := R) (N := N) S hS).valid_glue ha f hf).symm

def sectionMap {U : Cᵒᵖ} (x : (torsorAssociatedLine R P).val.obj U) : N.val.obj U :=
  (μ.existsUnique_section x).choose

theorem sectionMap_restrict {U V : C} (f : V ⟶ U)
    (p : P.carrier.obj.obj (op V)) (x : (torsorAssociatedLine R P).val.obj (op U)) :
    (N.val.map f.op (μ.sectionMap x) : N.val.obj (op V)) =
      μ.localValue p ((torsorAssociatedLine R P).val.map f.op x) :=
  (μ.existsUnique_section x).choose_spec.1 V f p

theorem sectionMap_value {U : Cᵒᵖ} (p : P.carrier.obj.obj U)
    (x : (torsorAssociatedLine R P).val.obj U) : μ.sectionMap x = μ.localValue p x := by
  have h := μ.sectionMap_restrict (𝟙 U.unop) p x
  have hN := ConcreteCategory.congr_hom (N.val.presheaf.map_id U) (μ.sectionMap x)
  have hM := ConcreteCategory.congr_hom ((torsorAssociatedLine R P).val.presheaf.map_id U) x
  exact hN.symm.trans (h.trans (congrArg (μ.localValue p) hM))

theorem sectionMap_naturality {U V : Cᵒᵖ} (f : U ⟶ V)
    (x : (torsorAssociatedLine R P).val.obj U) :
    (N.val.map f (μ.sectionMap x) : N.val.obj V) =
      μ.sectionMap ((torsorAssociatedLine R P).val.map f x) := by
  apply (μ.existsUnique_section ((torsorAssociatedLine R P).val.map f x)).choose_spec.2
  intro W g p
  exact (N.val.map_comp_apply f g.op (μ.sectionMap x)).symm.trans
    ((μ.sectionMap_restrict (g ≫ f.unop) p x).trans
      (congrArg (μ.localValue p) ((torsorAssociatedLine R P).val.map_comp_apply f g.op x)))

def sectionLinearMap (U : Cᵒᵖ) :
    (torsorAssociatedLine R P).val.obj U →ₗ[R.obj.obj U] N.val.obj U where
  toFun := μ.sectionMap
  map_add' x y := by
    symm
    apply (μ.existsUnique_section (x + y)).choose_spec.2
    intro V f p
    exact ((N.val.map f.op).hom.map_add _ _).trans
      ((congrArg₂ (· + ·) (μ.sectionMap_restrict f p x) (μ.sectionMap_restrict f p y)).trans
        (((μ.localValue p).map_add _ _).symm.trans
          (congrArg (μ.localValue p)
            (((torsorAssociatedLine R P).val.map f.op).hom.map_add x y).symm)))
  map_smul' r x := by
    symm
    apply (μ.existsUnique_section (r • x)).choose_spec.2
    intro V f p
    exact (N.val.map_smul f.op r (μ.sectionMap x)).trans
      ((congrArg (fun z : N.val.obj (op V) => (R.obj.map f.op r) • z)
        (μ.sectionMap_restrict f p x)).trans
        (((μ.localValue p).map_smul (R.obj.map f.op r) _).symm.trans
          (congrArg (μ.localValue p) ((torsorAssociatedLine R P).val.map_smul f.op r x).symm)))

/-- The module-sheaf morphism obtained by gluing the local linear maps. -/
def hom : torsorAssociatedLine R P ⟶ N where
  val :=
    { app := fun U => by
        change ModuleCat.of (R.obj.obj U) (torsorAssociatedLineSections R P U) ⟶ N.val.obj U
        exact ModuleCat.ofHom
          (show torsorAssociatedLineSections R P U →ₗ[R.obj.obj U] N.val.obj U from
            μ.sectionLinearMap U)
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (μ.sectionMap_naturality f x).symm }

theorem hom_value {U : Cᵒᵖ} (p : P.carrier.obj.obj U)
    (x : (torsorAssociatedLine R P).val.obj U) :
    μ.hom.val.app U x = torsorAssociatedLineEvaluation R P p x • μ.app p :=
  μ.sectionMap_value p x

end TorsorModuleFamily
end Ladic
