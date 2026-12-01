/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleFrameAlgebra
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.Limits

@[expose] public noncomputable section

universe u v w
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem frameRing_reflectsLimit {D : Type w} [Category.{v} D]
    (F : D ⥤ RingCat.{u}) : ReflectsLimit F (forget RingCat.{u}) where
  reflects {c} hc := ⟨by
    haveI : HasLimit (F ⋙ forget RingCat.{u}) := ⟨_, hc⟩
    haveI : Small.{u} (F ⋙ forget RingCat.{u}).sections :=
      (Types.hasLimit_iff_small_sections _).mp inferInstance
    haveI : PreservesLimit F (forget RingCat.{u}) :=
      preservesLimit_of_preserves_limit_cone (RingCat.limitConeIsLimit F)
        (Types.Small.limitConeIsLimit _)
    haveI := reflectsLimit_of_reflectsIsomorphisms F (forget RingCat.{u})
    exact isLimitOfReflects (forget RingCat.{u}) hc⟩

local instance : ReflectsLimitsOfSize.{v, w} (forget RingCat.{u}) where
  reflectsLimitsOfShape := { reflectsLimit := frameRing_reflectsLimit _ }

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}

/-- The underlying ring sheaf of a commutative ring sheaf. -/
abbrev frameCoefficientRing (R : Sheaf J CommRingCat.{u}) : Sheaf J RingCat.{u} :=
  ⟨R.obj ⋙ forget₂ _ _, Presheaf.isSheaf_of_isSheaf_comp J _ (forget RingCat.{u})
    (Presheaf.isSheaf_comp_of_isSheaf J R.obj (forget CommRingCat.{u}) R.property)⟩

variable (R : Sheaf J CommRingCat.{u})
  (M : SheafOfModules.{u} (frameCoefficientRing R))

abbrev moduleFrameUnderlying : Cᵒᵖ ⥤ Type u := M.val.presheaf ⋙ forget Ab
abbrev moduleFrameScalars : Cᵒᵖ ⥤ Type u := R.obj ⋙ forget CommRingCat

private theorem moduleFrameUnderlying_isSheaf :
    Presieve.IsSheaf J (moduleFrameUnderlying R M) :=
  (isSheaf_iff_isSheaf_of_type J _).mp
    (Presheaf.isSheaf_comp_of_isSheaf J M.val.presheaf (forget Ab) M.isSheaf)

private theorem moduleFrameScalars_isSheaf :
    Presieve.IsSheaf J (moduleFrameScalars R) :=
  (isSheaf_iff_isSheaf_of_type J _).mp
    (Presheaf.isSheaf_comp_of_isSheaf J R.obj (forget CommRingCat) R.property)

/-- A frame is a section which is a basis of rank one on every refinement.
This is a property of the section, not additional chosen descent data. -/
def IsSheafModuleFrame (U : Cᵒᵖ) (x : M.val.obj U) : Prop :=
  ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V),
    @IsModuleFrame (R.obj.obj V) (M.val.obj V) inferInstance
      (M.val.obj V).isAddCommGroup (M.val.obj V).isModule (M.val.map f x)

theorem IsSheafModuleFrame.restrict {U V : Cᵒᵖ} {x : M.val.obj U}
    (hx : IsSheafModuleFrame R M U x) (f : U ⟶ V) :
    IsSheafModuleFrame R M V (M.val.map f x) := by
  intro W g
  simpa only [M.val.map_comp_apply] using hx (f ≫ g)

theorem IsSheafModuleFrame.self {U : Cᵒᵖ} {x : M.val.obj U}
    (hx : IsSheafModuleFrame R M U x) : IsModuleFrame (R := R.obj.obj U) x := by
  have hmap : (M.val.map (𝟙 U) x : M.val.obj U) = x := by
    change M.val.presheaf.map (𝟙 U) x = x
    simp
  have h := hx (𝟙 U)
  rw [hmap] at h
  exact h

private theorem frame_map_smul {U V : Cᵒᵖ} (f : U ⟶ V)
    (r : R.obj.obj U) (x : M.val.obj U) :
    (M.val.map f (r • x) : M.val.obj V) =
      R.obj.map f r • (M.val.map f x : M.val.obj V) :=
  M.val.map_smul f r x

/-- The presheaf of rank-one frames, as a subpresheaf of M. -/
def moduleFrameSubfunctor : Subfunctor (moduleFrameUnderlying R M) where
  obj U := {x | IsSheafModuleFrame R M U x}
  map := by
    intro U V f x hx
    exact hx.restrict R M f

private theorem scalar_frame_of_cover {U : C} (S : Sieve U) (hS : S ∈ J U)
    (x : M.val.obj (op U))
    (hx : ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      IsModuleFrame (R := R.obj.obj (op V)) (M := M.val.obj (op V)) (M.val.map f.op x)) :
    IsModuleFrame (R := R.obj.obj (op U)) x := by
  constructor
  · intro r t hrt
    apply ((moduleFrameScalars_isSheaf R) S hS).isSeparatedFor.ext
    intro V f hf
    apply (hx f hf).1
    change R.obj.map f.op r • M.val.map f.op x =
      R.obj.map f.op t • M.val.map f.op x
    exact (frame_map_smul R M f.op r x).symm.trans
      ((congrArg (fun z : M.val.obj (op U) => (M.val.map f.op z : M.val.obj (op V))) hrt).trans
        (frame_map_smul R M f.op t x))
  · intro y
    choose a ha using fun (V : C) (f : V ⟶ U) (hf : S f) =>
      (hx f hf).2 (M.val.map f.op y)
    let a' : Presieve.FamilyOfElements (moduleFrameScalars R) S.arrows :=
      fun V f hf => a V f hf
    have hcompat : a'.Compatible := by
      intro V W Z g h f k hf hk heq
      apply (hx (g ≫ f) (S.downward_closed hf g)).1
      change R.obj.map g.op (a V f hf) • M.val.map (g ≫ f).op x =
        R.obj.map h.op (a W k hk) • M.val.map (g ≫ f).op x
      calc
        _ = M.val.map g.op (M.val.map f.op y) := by
          rw [op_comp, M.val.map_comp_apply]
          exact (frame_map_smul R M g.op (a V f hf)
            (M.val.map f.op x : M.val.obj (op V))).symm.trans
              (congrArg (fun z : M.val.obj (op V) => (M.val.map g.op z : M.val.obj (op Z)))
                (ha V f hf))
        _ = M.val.map h.op (M.val.map k.op y) := by
          rw [← M.val.map_comp_apply, ← M.val.map_comp_apply, ← op_comp, ← op_comp, heq]
        _ = _ := by
          rw [heq, op_comp, M.val.map_comp_apply]
          exact (congrArg (fun z : M.val.obj (op W) => (M.val.map h.op z : M.val.obj (op Z)))
            (ha W k hk).symm).trans
              (frame_map_smul R M h.op (a W k hk) (M.val.map k.op x : M.val.obj (op W)))
    obtain ⟨r, hr, _⟩ := (moduleFrameScalars_isSheaf R) S hS a' hcompat
    refine ⟨r, ?_⟩
    apply ((moduleFrameUnderlying_isSheaf R M) S hS).isSeparatedFor.ext
    intro V f hf
    change M.val.map f.op (r • x) = M.val.map f.op y
    rw [frame_map_smul R M]
    exact (congrArg (fun t : R.obj.obj (op V) => t • M.val.map f.op x)
      (hr f hf)).trans (ha V f hf)

/-- The basis property descends along a covering sieve. -/
theorem isSheafModuleFrame_of_cover {U : C} (S : Sieve U) (hS : S ∈ J U)
    (x : M.val.obj (op U))
    (hx : ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      IsSheafModuleFrame R M (op V) (M.val.map f.op x)) :
    IsSheafModuleFrame R M (op U) x := by
  intro V f
  apply scalar_frame_of_cover R M (S.pullback f.unop) (J.pullback_stable f.unop hS)
  intro W g hg
  have h := (hx (g ≫ f.unop) hg).self R M
  simpa only [op_comp, M.val.map_comp_apply, Quiver.Hom.op_unop] using h

/-- Frames form a sheaf: both injectivity and surjectivity of the scalar
coordinate map can be checked on covers, by uniqueness and gluing of scalars. -/
theorem moduleFrameSubfunctor_isSheaf :
    Presieve.IsSheaf J (moduleFrameSubfunctor R M).toFunctor := by
  apply (Subfunctor.isSheaf_iff _ (moduleFrameUnderlying_isSheaf R M)).mpr
  intro U x hx
  exact isSheafModuleFrame_of_cover R M
    ((moduleFrameSubfunctor R M).sieveOfSection x) hx x (fun _ _ hf => hf)

/-- The sheaf of trivializing sections of a rank-one module sheaf. -/
def moduleLineFrameSheaf : Sheaf J (Type u) :=
  ⟨(moduleFrameSubfunctor R M).toFunctor,
    (isSheaf_iff_isSheaf_of_type J _).mpr (moduleFrameSubfunctor_isSheaf R M)⟩

theorem IsSheafModuleFrame.unit_smul {U : Cᵒᵖ} {x : M.val.obj U}
    (hx : IsSheafModuleFrame R M U x) (a : (R.obj.obj U)ˣ) :
    IsSheafModuleFrame R M U ((a : R.obj.obj U) • x) := by
  intro V f
  rw [frame_map_smul R M]
  exact (hx f).unit_smul (Units.map (R.obj.map f).hom.toMonoidHom a)

/-- Scalar multiplication by units acts on the frame sheaf. -/
def moduleFrameUnitAction (U : Cᵒᵖ) (a : (R.obj.obj U)ˣ)
    (x : (moduleLineFrameSheaf R M).obj.obj U) : (moduleLineFrameSheaf R M).obj.obj U := by
  let x' : M.val.obj U := x.1
  let y : M.val.obj U := (a : R.obj.obj U) • x'
  exact ⟨y, x.2.unit_smul R M a⟩

theorem moduleFrameUnitAction_one (U : Cᵒᵖ)
    (x : (moduleLineFrameSheaf R M).obj.obj U) : moduleFrameUnitAction R M U 1 x = x := by
  apply Subtype.ext
  let x' : M.val.obj U := x.1
  have h : (1 : R.obj.obj U) • x' = x' := one_smul _ _
  exact h

theorem moduleFrameUnitAction_mul (U : Cᵒᵖ) (a b : (R.obj.obj U)ˣ)
    (x : (moduleLineFrameSheaf R M).obj.obj U) :
    moduleFrameUnitAction R M U (a * b) x =
      moduleFrameUnitAction R M U a (moduleFrameUnitAction R M U b x) := by
  apply Subtype.ext
  let x' : M.val.obj U := x.1
  have h : ((a : R.obj.obj U) * (b : R.obj.obj U)) • x' =
      (a : R.obj.obj U) • ((b : R.obj.obj U) • x') := mul_smul _ _ _
  exact h

theorem moduleFrameUnitAction_restrict {U V : Cᵒᵖ} (f : U ⟶ V)
    (a : (R.obj.obj U)ˣ) (x : (moduleLineFrameSheaf R M).obj.obj U) :
    (moduleLineFrameSheaf R M).obj.map f (moduleFrameUnitAction R M U a x) =
      moduleFrameUnitAction R M V (Units.map (R.obj.map f).hom.toMonoidHom a)
        ((moduleLineFrameSheaf R M).obj.map f x) := by
  apply Subtype.ext
  let x' : M.val.obj U := x.1
  have h := frame_map_smul R M f (a : R.obj.obj U) x'
  exact h

/-- The unit action is simply transitive wherever frames exist. -/
theorem moduleFrameUnitAction_existsUnique (U : Cᵒᵖ)
    (x y : (moduleLineFrameSheaf R M).obj.obj U) :
    ∃! a : (R.obj.obj U)ˣ, moduleFrameUnitAction R M U a x = y := by
  obtain ⟨a, ha, hau⟩ := IsModuleFrame.existsUnique_unit_smul
    (R := R.obj.obj U) (M := M.val.obj U) (x := x.1) (y := y.1)
    (x.2.self R M) (y.2.self R M)
  refine ⟨a, ?_, ?_⟩
  · apply Subtype.ext
    exact ha
  · intro b hb
    apply hau b
    exact congrArg Subtype.val hb

end Ladic
