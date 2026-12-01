/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleCoreflection
public import Ladic.IndEtaleComposition
public import Ladic.IndEtaleBaseChange
public import Ladic.CommAlgConnectedColimits

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Tensor scalar extension on ind-étale algebras. -/
noncomputable def indEtaleAlgebraBaseChange (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] :
    IndEtaleAlgebra R ⥤ IndEtaleAlgebra B :=
  ObjectProperty.lift _ (indEtaleAlgebraInclusion R ⋙ commAlgBaseChange R B)
    (fun A => indEtale_baseChange R A.obj B A.property)

/-- Scalar restriction, for an ind-étale extension of base rings. -/
noncomputable def indEtaleAlgebraRestrict (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B) :
    IndEtaleAlgebra B ⥤ IndEtaleAlgebra R :=
  ObjectProperty.lift _ (indEtaleAlgebraInclusion B ⋙ commAlgRestrict R B)
    (fun A => by
      letI : Algebra R A.obj := Algebra.compHom A.obj (algebraMap R B)
      haveI : IsScalarTower R B A.obj := .of_algebraMap_eq (fun _ => rfl)
      exact indEtale_comp R B A.obj hB A.property)

/-- Scalar extension preserves the underlying filtered presentation. -/
noncomputable def indEtaleAlgebraBaseChange_isColimit (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B]
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ IndEtaleAlgebra R} (c : Cocone F)
    (hc : IsColimit ((indEtaleAlgebraInclusion R).mapCocone c)) :
    IsColimit ((indEtaleAlgebraInclusion B).mapCocone
      ((indEtaleAlgebraBaseChange R B).mapCocone c)) :=
  isColimitOfPreserves (commAlgBaseChange R B) hc

/-- Scalar restriction preserves the underlying filtered presentation. -/
noncomputable def indEtaleAlgebraRestrict_isColimit (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B)
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ IndEtaleAlgebra B} (c : Cocone F)
    (hc : IsColimit ((indEtaleAlgebraInclusion B).mapCocone c)) :
    IsColimit ((indEtaleAlgebraInclusion R).mapCocone
      ((indEtaleAlgebraRestrict R B hB).mapCocone c)) :=
  isColimitOfPreserves (commAlgRestrict R B) hc

end Ladic
