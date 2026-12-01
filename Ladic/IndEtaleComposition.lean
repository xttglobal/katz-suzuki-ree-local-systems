/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleEtaleExtension
public import Ladic.IndEtaleColimits
public import Ladic.CommAlgBaseChange

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Restriction of algebra scalars preserves filtered colimits. -/
instance commAlgRestrict_preservesFilteredColimits (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] :
    PreservesFilteredColimits (commAlgRestrict R B) where
  preserves_filtered_colimits J _ _ := by
    haveI : IsConnected J := IsFiltered.isConnected J
    let U := forget₂ (CommAlgCat R) CommRingCat
    let G := (commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙
      Under.forget (CommRingCat.of R)
    haveI : ReflectsColimitsOfShape J G := by dsimp [G]; infer_instance
    haveI : ReflectsColimitsOfShape J U :=
      reflectsColimitsOfShape_of_natIso (show G ≅ U from Iso.refl _)
    haveI : PreservesColimitsOfShape J (commAlgRestrict R B ⋙ U) :=
      preservesColimitsOfShape_of_natIso
        (show forget₂ (CommAlgCat B) CommRingCat ≅ commAlgRestrict R B ⋙ U from Iso.refl _)
    exact preservesColimitsOfShape_of_reflects_of_preserves (commAlgRestrict R B) U

/-- Ind-étale ring maps are closed under composition (the ind-étale
composition assertion of BS Proposition 2.3.3(4)). -/
theorem indEtale_comp (R B A : Type u)
    [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
    (hB : IsIndEtale R B) (hA : IsIndEtale B A) : IsIndEtale R A := by
  obtain ⟨J, hJ, hf, F, hF, ⟨e⟩⟩ := hA
  letI := hJ
  haveI := hf
  let G := commAlgRestrict R B
  have hG (j : J) : IsIndEtale R ((F ⋙ G).obj j) := by
    letI : Algebra R (F.obj j) := Algebra.compHom (F.obj j) (algebraMap R B)
    haveI : IsScalarTower R B (F.obj j) := .of_algebraMap_eq (fun _ => rfl)
    haveI := hF j
    exact indEtale_etale_extension R B (F.obj j) hB
  have ht := indEtale_colimit R (F ⋙ G) hG
  letI : Algebra R ↑(colimit F) := Algebra.compHom ↑(colimit F) (algebraMap R B)
  haveI : IsScalarTower R B ↑(colimit F) := .of_algebraMap_eq (fun _ => rfl)
  let a := (CommAlgCat.algEquivOfIso e).restrictScalars R
  exact indEtale_of_algEquiv R
    ((CommAlgCat.algEquivOfIso (preservesColimitIso G F).symm).trans a) ht

end Ladic
