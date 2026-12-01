/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgFilteredColimit
public import Ladic.CommAlgBaseChange
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

@[expose] public section
open CategoryTheory CategoryTheory.Limits TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R]

/-- A filtered colimit of nonzero commutative algebras is nonzero. -/
theorem commAlg_nontrivial_filtered_colimit {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{u} R) [∀ j, Nontrivial (F.obj j)] : Nontrivial ↑(colimit F) := by
  classical
  let i : J := Classical.choice (IsFiltered.nonempty (C := J))
  refine ⟨(colimit.ι F i).hom 0, (colimit.ι F i).hom 1, fun h => ?_⟩
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (forget (CommAlgCat R)) (colimit.isColimit F))
    (0 : F.obj i) (1 : F.obj i)).mp h
  exact zero_ne_one (((F.map f).hom.map_zero.symm.trans hf).trans (F.map f).hom.map_one)

/-- Faithful flatness survives arbitrary small filtered colimits of
commutative algebras; transition maps need not be faithfully flat. -/
theorem commAlg_faithfullyFlat_filtered_colimit {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{u} R) [∀ j, Module.FaithfullyFlat R (F.obj j)] :
    Module.FaithfullyFlat R ↑(colimit F) := by
  haveI (j : J) : Module.Flat R (F.obj j) := inferInstance
  haveI := commAlg_flat_filtered_colimit R F
  constructor
  intro m hm
  haveI := hm
  let G := F ⋙ commAlgBaseChange R (R ⧸ m)
  haveI (j : J) : Nontrivial (G.obj j) :=
    inferInstanceAs (Nontrivial ((R ⧸ m) ⊗[R] F.obj j))
  haveI := commAlg_nontrivial_filtered_colimit (R ⧸ m) G
  let E := CommAlgCat.algEquivOfIso (preservesColimitIso (commAlgBaseChange R (R ⧸ m)) F)
  haveI : Nontrivial ((R ⧸ m) ⊗[R] ↑(colimit F)) := E.toEquiv.nontrivial
  haveI : Nontrivial (↑(colimit F) ⧸ (m • (⊤ : Submodule R ↑(colimit F)))) :=
    (TensorProduct.quotTensorEquivQuotSMul ↑(colimit F) m).symm.toEquiv.nontrivial
  exact Submodule.Quotient.nontrivial_iff.mp inferInstance

end Ladic
