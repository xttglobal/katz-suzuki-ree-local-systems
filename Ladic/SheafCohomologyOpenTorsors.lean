/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafCohomologyRepresentableLift
public import Ladic.ShortExactSheafFiberTorsor
public import Ladic.SheafSliceEpiDetection
public import Mathlib.Topology.Sheaves.Over
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.Pullback

/-! Degree-one cohomology on an open vanishes when additive torsors on that
open split. The proof restricts an injective-cokernel presentation, forms
its fiber torsor, and lifts its section. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TopologicalSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : TopCat.{0}) (U : Opens X)

instance openSheafRestrict_preservesZeroMorphisms :
    (U.sheafRestrict (X := X) (C := AddCommGrpCat.{0})).PreservesZeroMorphisms where
  map_zero := by intros; rfl

theorem openSheafRestrict_preservesEpimorphisms :
    (U.sheafRestrict (X := X) (C := AddCommGrpCat.{0})).PreservesEpimorphisms := by
  letI := abSheaf_over_preservesEpimorphisms (Opens.grothendieckTopology X) U
  change ((Opens.grothendieckTopology X).overPullback AddCommGrpCat.{0} U ⋙
    U.sheafEquivOver.functor).PreservesEpimorphisms
  infer_instance

theorem openSheafRestrict_shortExact
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})) (hS : S.ShortExact) :
    letI := openSheafRestrict_preservesZeroMorphisms X U
    (S.map (U.sheafRestrict (X := X) (C := AddCommGrpCat.{0}))).ShortExact := by
  letI := openSheafRestrict_preservesEpimorphisms X U
  letI : PreservesFiniteLimits (U.sheafRestrict (X := X) (C := AddCommGrpCat.{0})) := by
    change PreservesFiniteLimits
      ((Opens.grothendieckTopology X).overPullback AddCommGrpCat.{0} U ⋙
        U.sheafEquivOver.functor)
    infer_instance
  letI := hS.mono_f
  letI := hS.epi_g
  exact {
    exact := hS.exact.map_of_mono_of_preservesKernel (U.sheafRestrict (X := X))
      hS.mono_f inferInstance
    mono_f := by
      change Mono ((U.sheafRestrict (X := X)).map S.f)
      infer_instance
    epi_g := by
      change Epi ((U.sheafRestrict (X := X)).map S.g)
      infer_instance }

/-- A section over U restricts to a compatible family on opens of U. -/
def openSheafSectionFamily (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (s : F.obj.obj (op U)) (V : (Opens U)ᵒᵖ) :
    ((U.sheafRestrict (X := X)).obj F).obj.obj V :=
  F.obj.map (U.overEquivalence.inverse.obj V.unop).hom.op s

theorem openSheafSectionFamily_naturality (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (s : F.obj.obj (op U)) {V W : (Opens U)ᵒᵖ} (f : V ⟶ W) :
    ((U.sheafRestrict (X := X)).obj F).obj.map f (openSheafSectionFamily X U F s V) =
      openSheafSectionFamily X U F s W := by
  change F.obj.map (U.overEquivalence.inverse.map f.unop).left.op
      (F.obj.map (U.overEquivalence.inverse.obj V.unop).hom.op s) =
    F.obj.map (U.overEquivalence.inverse.obj W.unop).hom.op s
  rw [← Functor.map_comp_apply, ← op_comp, Over.w]

theorem openSheafRestrictionTop_isIso :
    IsIso (U.overEquivalence.inverse.obj (⊤ : Opens U)).hom := by
  have he : (U.overEquivalence.inverse.obj (⊤ : Opens U)).left = U := by
    ext x
    simp [Opens.overEquivalence]
  have hh : (U.overEquivalence.inverse.obj (⊤ : Opens U)).hom = eqToHom he :=
    Subsingleton.elim _ _
  rw [hh]
  infer_instance

/-- Splitting the restricted fiber torsors makes the quotient map of any
short exact sequence surjective on sections over U. -/
theorem openSheaf_sections_surjective_of_torsors
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})) (hS : S.ShortExact)
    (hs : ∀ P : AbelianSheafTorsor ((U.sheafRestrict (X := X)).obj S.X₁),
      Nonempty (P.carrier.obj.obj (op (⊤ : Opens U)))) :
    Function.Surjective (S.g.hom.app (op U)) := by
  letI := openSheafRestrict_preservesZeroMorphisms X U
  intro s
  let T := U.overEquivalence.inverse.obj (⊤ : Opens U)
  let P := shortExactSheafFiberTorsor (S.map (U.sheafRestrict (X := X)))
    (openSheafRestrict_shortExact X U S hS)
    (openSheafSectionFamily X U S.X₃ s)
    (openSheafSectionFamily_naturality X U S.X₃ s)
  have hp := hs P
  change Nonempty {b : S.X₂.obj.obj (op T.left) //
    S.g.hom.app (op T.left) b = S.X₃.obj.map T.hom.op s} at hp
  obtain ⟨⟨b, hb⟩⟩ := hp
  letI : IsIso T.hom := openSheafRestrictionTop_isIso X U
  refine ⟨S.X₂.obj.map (inv T.hom).op b, ?_⟩
  calc
    _ = S.X₃.obj.map (inv T.hom).op (S.g.hom.app (op T.left) b) :=
      ConcreteCategory.congr_hom (S.g.hom.naturality (inv T.hom).op) b
    _ = S.X₃.obj.map (inv T.hom).op (S.X₃.obj.map T.hom.op s) :=
      congrArg (S.X₃.obj.map (inv T.hom).op) hb
    _ = s := by
      rw [← Functor.map_comp_apply, ← op_comp, IsIso.inv_hom_id, op_id, S.X₃.obj.map_id]
      rfl

/-- Vanishing of the ambient H′¹(U,F), proved from splitting torsors on
U rather than postulating the missing slice-Ext comparison. -/
theorem sheafRepresentableHOne_subsingleton_of_open_torsors
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (hs : ∀ P : AbelianSheafTorsor ((U.sheafRestrict (X := X)).obj F),
      Nonempty (P.carrier.obj.obj (op (⊤ : Opens U)))) :
    Subsingleton (F.H'.{0} 1 U) := by
  apply sheafRepresentableHOne_subsingleton_of_cokernel_surjective
  exact openSheaf_sections_surjective_of_torsors X U (injectiveCokernelSequence F)
    (injectiveCokernelSequence_shortExact F) hs

end Ladic
