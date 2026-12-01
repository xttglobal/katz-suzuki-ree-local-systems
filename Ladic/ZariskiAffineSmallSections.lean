/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Logic.Small.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! Affine smallness implies smallness on every Zariski open. The proof uses
the affine-open covering sieve and sheaf separatedness, embedding the
section set into a small product of affine section sets. -/

@[expose] public noncomputable section
universe u v w t s
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Sections of a sheaf embed in the product of sections on any covering
family. Consequently a small covering family with small sections gives small
sections on its target. -/
theorem sheaf_sections_small_of_cover
    {C : Type t} [Category.{s} C] {J : GrothendieckTopology C}
    (F : Sheaf J (Type v)) {U : C} {I : Type w} [Small.{u} I]
    (V : I → C) (f : ∀ i, V i ⟶ U)
    (hf : Sieve.ofArrows V f ∈ J U)
    [∀ i, Small.{u} (F.obj.obj (op (V i)))] : Small.{u} (F.obj.obj (op U)) := by
  let r : F.obj.obj (op U) → ∀ i, F.obj.obj (op (V i)) :=
    fun x i => F.obj.map (f i).op x
  apply small_of_injective (f := r)
  intro x y hxy
  have hs : Presieve.IsSeparatedFor F.obj (Presieve.ofArrows V f) :=
    Presieve.isSeparatedFor_iff_generate.mpr
      (((isSheaf_iff_isSheaf_of_type J F.obj).mp F.property).isSeparated _ hf)
  apply hs.ext
  rintro _ _ ⟨i⟩
  exact congrFun hxy i

/-- The affine opens contained in U form a covering family of U. -/
theorem affineOpensWithin_cover (X : Scheme.{u}) (U : X.Opens) :
    Sieve.ofArrows
      (fun V : {V : X.Opens // IsAffineOpen V ∧ V ≤ U} => V.val)
      (fun V => homOfLE V.property.2) ∈ Opens.grothendieckTopology X U := by
  intro x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  exact ⟨V, homOfLE hVU,
    Sieve.ofArrows_mk
      (fun W : {W : X.Opens // IsAffineOpen W ∧ W ≤ U} => W.val)
      (fun W => homOfLE W.property.2) ⟨V, hV, hVU⟩, hxV⟩

/-- Zariski sheaf sections are small on every open as soon as they are
small on affine opens. -/
theorem zariskiSheaf_sections_small_of_affine (X : Scheme.{u})
    (F : Sheaf (Opens.grothendieckTopology X) (Type v))
    (hF : ∀ V : X.Opens, IsAffineOpen V → Small.{u} (F.obj.obj (op V)))
    (U : X.Opens) : Small.{u} (F.obj.obj (op U)) := by
  let I := {V : X.Opens // IsAffineOpen V ∧ V ≤ U}
  letI : ∀ V : I, Small.{u} (F.obj.obj (op V.val)) :=
    fun V => hF V.val V.property.1
  exact sheaf_sections_small_of_cover F (fun V : I => V.val)
    (fun V => homOfLE V.property.2) (affineOpensWithin_cover X U)

/-- The same smallness result for sections of a structural module sheaf.
Only its proved underlying sheaf condition is used. -/
theorem zariskiModule_sections_small_of_affine (X : Scheme.{u})
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{v})
    (M : SheafOfModules.{w} O)
    (hM : ∀ V : X.Opens, IsAffineOpen V → Small.{u} (M.val.obj (op V)))
    (U : X.Opens) : Small.{u} (M.val.obj (op U)) := by
  let F : Sheaf (Opens.grothendieckTopology X) (Type w) :=
    ⟨M.val.presheaf ⋙ forget Ab,
      Presheaf.isSheaf_comp_of_isSheaf (Opens.grothendieckTopology X)
        M.val.presheaf (forget Ab) M.isSheaf⟩
  exact zariskiSheaf_sections_small_of_affine X F hM U

end Ladic
