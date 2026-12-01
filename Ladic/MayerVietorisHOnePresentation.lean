/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Ladic.SheafCohomologyRepresentableSections

/-! The Mayer–Vietoris boundary presents derived H¹ as a quotient when
the two degree-one restriction groups vanish. All groups and maps are
those of Mathlib's Ext long exact sequence. -/

@[expose] public noncomputable section
universe w v u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type v)] [HasSheafify J AddCommGrpCat.{v}]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]
  (S : J.MayerVietorisSquare) (F : Sheaf J AddCommGrpCat.{v})

theorem mayerVietoris_boundary_kernel :
    AddMonoidHom.range (S.fromBiprod F 0).hom =
      AddMonoidHom.ker (S.δ F 0 1 rfl).hom := by
  ext x
  change (∃ y, S.fromBiprod F 0 y = x) ↔ S.δ F 0 1 rfl x = 0
  constructor
  · rintro ⟨y, rfl⟩
    exact ConcreteCategory.congr_hom (S.fromBiprod_δ F 0 1 rfl) y
  · intro hx
    exact (ShortComplex.ab_exact_iff _).mp
      ((S.sequence_exact F 0 1 rfl).exact 1) x hx

theorem mayerVietoris_boundary_surjective
    [Subsingleton (F.H' 1 S.X₂)] [Subsingleton (F.H' 1 S.X₃)] :
    Function.Surjective (S.δ F 0 1 rfl) := by
  intro x
  apply (ShortComplex.ab_exact_iff _).mp
    ((S.sequence_exact F 0 1 rfl).exact 2) x
  apply (AddCommGrpCat.biprodIsoProd (F.H' 1 S.X₂)
    (F.H' 1 S.X₃)).addCommGroupIsoToAddEquiv.injective
  exact Subsingleton.elim _ _

/-- The quotient by the degree-zero difference map, with its canonical
map into derived H¹ supplied by the Ext boundary. -/
def mayerVietorisHOneQuotientEquiv
    [Subsingleton (F.H' 1 S.X₂)] [Subsingleton (F.H' 1 S.X₃)] :
    (F.H' 0 S.X₁ ⧸ AddMonoidHom.range (S.fromBiprod F 0).hom) ≃+
      F.H' 1 S.X₄ :=
  (QuotientAddGroup.quotientAddEquivOfEq (mayerVietoris_boundary_kernel S F)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (S.δ F 0 1 rfl).hom
      (mayerVietoris_boundary_surjective S F))

theorem mayerVietorisHOneQuotientEquiv_mk
    [Subsingleton (F.H' 1 S.X₂)] [Subsingleton (F.H' 1 S.X₃)]
    (x : F.H' 0 S.X₁) :
    mayerVietorisHOneQuotientEquiv S F (QuotientAddGroup.mk x) =
      S.δ F 0 1 rfl x := rfl

end Ladic
