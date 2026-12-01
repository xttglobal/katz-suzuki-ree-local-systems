/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorEquivariantFunctions
public import Ladic.ModuleLineFrameSheaf
public import Mathlib.Algebra.Module.Submodule.Basic

@[expose] public noncomputable section

universe u v
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v}) (P : AbelianSheafTorsor (ringUnitsSheaf R))

abbrev torsorFunctionFamily (U : Cᵒᵖ) :=
  ∀ V : Over U.unop, P.carrier.obj.obj (op V.left) → R.obj.obj (op V.left)

def torsorFunctionFamilyScalars (U : Cᵒᵖ) :
    R.obj.obj U →+* torsorFunctionFamily R P U where
  toFun r V _ := R.obj.map V.hom.op r
  map_zero' := by ext; exact map_zero _
  map_one' := by ext; exact map_one _
  map_add' r s := by ext; exact map_add _ _ _
  map_mul' r s := by ext; exact map_mul _ _ _

instance torsorFunctionFamily_module (U : Cᵒᵖ) :
    Module (R.obj.obj U) (torsorFunctionFamily R P U) :=
  Module.compHom (torsorFunctionFamily R P U) (torsorFunctionFamilyScalars R P U)

/-- The associated line consists of natural, weight-minus-one functions.
It is a submodule of the product of scalar-valued function spaces. -/
def torsorAssociatedLineSections (U : Cᵒᵖ) :
    Submodule (R.obj.obj U) (torsorFunctionFamily R P U) where
  carrier := {t |
    (∀ (V W : Over U.unop) (f : W ⟶ V) (q : P.carrier.obj.obj (op V.left)),
      R.obj.map f.left.op (t V q) = t W (P.carrier.obj.map f.left.op q)) ∧
    (∀ (V : Over U.unop) (a : (R.obj.obj (op V.left))ˣ)
      (q : P.carrier.obj.obj (op V.left)),
      t V (P.act (Additive.ofMul a) q) = (↑(a⁻¹) : R.obj.obj (op V.left)) * t V q)}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' {x y} hx hy := by
    constructor
    · intro V W f q
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hx.1 V W f q) (hy.1 V W f q))
    · intro V a q
      exact (congrArg₂ (· + ·) (hx.2 V a q) (hy.2 V a q)).trans (mul_add _ _ _).symm
  smul_mem' r x hx := by
    constructor
    · intro V W f q
      change R.obj.map f.left.op (R.obj.map V.hom.op r * x V q) =
        R.obj.map W.hom.op r * x W (P.carrier.obj.map f.left.op q)
      rw [map_mul, hx.1, ← CommRingCat.comp_apply, ← R.obj.map_comp, ← op_comp, Over.w f]
    · intro V a q
      change R.obj.map V.hom.op r * x V (P.act (Additive.ofMul a) q) =
        (↑(a⁻¹) : R.obj.obj (op V.left)) * (R.obj.map V.hom.op r * x V q)
      rw [hx.2]
      ac_rfl

def torsorAssociatedLineRestriction {U V : Cᵒᵖ} (f : U ⟶ V)
    (x : torsorAssociatedLineSections R P U) : torsorAssociatedLineSections R P V :=
  ⟨fun W => x.1 ((Over.map f.unop).obj W),
    ⟨fun W Z g q => x.2.1 _ _ ((Over.map f.unop).map g) q,
      fun W a q => x.2.2 ((Over.map f.unop).obj W) a q⟩⟩

private theorem torsorFunctionFamily_congr {U V : C}
    (x : torsorFunctionFamily R P (op U)) {f g : V ⟶ U} (h : f = g)
    (q : P.carrier.obj.obj (op V)) : x (Over.mk f) q = x (Over.mk g) q := by
  subst g
  rfl

/-- Additive restrictions are packaged before scalar restriction, so the
functor laws do not repeatedly expand dependent change-of-rings maps. -/
def torsorAssociatedLineAbPresheaf : Cᵒᵖ ⥤ Ab.{max u v} where
  obj U := AddCommGrpCat.of (torsorAssociatedLineSections R P U)
  map f := AddCommGrpCat.ofHom
    { toFun := torsorAssociatedLineRestriction R P f
      map_zero' := rfl
      map_add' x y := rfl }
  map_id U := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    funext V q
    exact torsorFunctionFamily_congr R P x.1 (Category.comp_id V.hom) q
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    funext V q
    exact torsorFunctionFamily_congr R P x.1 (Category.assoc V.hom g.unop f.unop).symm q

/-- The presheaf of modules associated to a structural-unit torsor. The
established `ofPresheaf` constructor supplies change-of-rings coherence. -/
def torsorAssociatedLinePresheaf : PresheafOfModules.{max u v} (frameCoefficientRing R).obj := by
  letI : ∀ U : Cᵒᵖ, Module ((frameCoefficientRing R).obj.obj U)
      ((torsorAssociatedLineAbPresheaf R P).obj U) := fun U =>
    inferInstanceAs (Module (R.obj.obj U) (torsorAssociatedLineSections R P U))
  refine PresheafOfModules.ofPresheaf (R := (frameCoefficientRing R).obj)
    (torsorAssociatedLineAbPresheaf R P) ?_
  intro U V f r x
  change (torsorAssociatedLineRestriction R P f
      (r • (x : torsorAssociatedLineSections R P U)) : torsorAssociatedLineSections R P V) =
    (R.obj.map f r) • (torsorAssociatedLineRestriction R P f x :
      torsorAssociatedLineSections R P V)
  apply Subtype.ext
  funext W q
  have hc : (R.obj.map (((Over.map f.unop).obj W).hom).op r :
      R.obj.obj (op W.left)) = R.obj.map W.hom.op (R.obj.map f r) :=
    congrArg (fun k : R.obj.obj U ⟶ R.obj.obj (op W.left) => k r)
      (R.obj.map_comp f W.hom.op)
  let t : R.obj.obj (op W.left) := x.1 ((Over.map f.unop).obj W) q
  exact congrArg (fun z : R.obj.obj (op W.left) => z * t) hc

/-- The module-section construction is exactly the previously constructed
equivariant internal-Hom sheaf, not a replacement cohomology object. -/
def torsorAssociatedLineSectionsEquiv (U : Cᵒᵖ) :
    torsorAssociatedLineSections R P U ≃ (torsorEquivariantFunctionSheaf R P).obj.obj U where
  toFun x := ⟨{
    app := fun V => ↾(x.1 V.unop)
    naturality := by
      intro V W f
      ext q
      exact (x.2.1 V.unop W.unop f.unop q).symm },
    fun V f a q => x.2.2 (Over.mk f) a q⟩
  invFun φ := ⟨fun V q => φ.1.app (op V) q,
    ⟨fun V W f q => (congrArg (fun k => k q) (φ.1.naturality f.op)).symm,
      fun V a q => φ.2 V.left V.hom a q⟩⟩
  left_inv x := rfl
  right_inv φ := by apply Subtype.ext; rfl

def torsorAssociatedLineUnderlyingIso :
    (torsorAssociatedLinePresheaf R P).presheaf ⋙ forget Ab ≅
      (torsorEquivariantFunctionSheaf R P).obj :=
  NatIso.ofComponents (fun U => (torsorAssociatedLineSectionsEquiv R P U).toIso)
    (by intro U V f; ext x; rfl)

/-- The line attached to a torsor is a sheaf of modules over the given ring
sheaf. The sheaf property is inherited from equivariant internal Hom. -/
def torsorAssociatedLine : SheafOfModules.{max u v} (frameCoefficientRing R) where
  val := torsorAssociatedLinePresheaf R P
  isSheaf := Presheaf.isSheaf_of_isSheaf_comp J _ (forget Ab)
    ((Presheaf.isSheaf_of_iso_iff (torsorAssociatedLineUnderlyingIso R P)).mpr
      (torsorEquivariantFunctionSheaf R P).property)

/-- Evaluation at a local torsor section is linear and bijective. -/
def torsorAssociatedLineEvaluation {U : C} (p : P.carrier.obj.obj (op U)) :
    (torsorAssociatedLine R P).val.obj (op U) ≃ₗ[R.obj.obj (op U)] R.obj.obj (op U) := by
  let ev : torsorAssociatedLineSections R P (op U) → R.obj.obj (op U) :=
    fun x => x.1 (Over.mk (𝟙 U)) p
  let lin : torsorAssociatedLineSections R P (op U) →ₗ[R.obj.obj (op U)] R.obj.obj (op U) :=
    { toFun := ev
      map_add' x y := rfl
      map_smul' r x := by
        let t : R.obj.obj (op U) := x.1 (Over.mk (𝟙 U)) p
        have hr : R.obj.map (𝟙 U).op r = r :=
          congrArg (fun k : R.obj.obj (op U) ⟶ R.obj.obj (op U) => k r)
            (R.obj.map_id (op U))
        exact congrArg (fun z : R.obj.obj (op U) => z * t) hr }
  exact LinearEquiv.ofBijective lin
    (((torsorEquivariantFunctionEvaluationEquiv R P p).bijective).comp
      (torsorAssociatedLineSectionsEquiv R P (op U)).bijective)

end Ladic
