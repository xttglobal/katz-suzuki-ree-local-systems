/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleNeighborhoodColimit
public import Ladic.CommAlgFinitePresentable

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The colimit identifies any neighborhood map with the corresponding stage inclusion. -/
theorem etaleNeighborhood_factor_through_stage (N : EtaleNeighborhood R S)
    (j : SmallEtaleNeighborhood R S)
    (f : N ⟶ (equivSmallModel (EtaleNeighborhood R S)).inverse.obj j) :
    ((equivSmallModel (EtaleNeighborhood R S)).unitIso.app N).hom.left.hom ≫
        colimit.ι (etaleNeighborhoodDiagram R S)
          ((equivSmallModel (EtaleNeighborhood R S)).functor.obj N) =
      f.left.hom ≫ colimit.ι (etaleNeighborhoodDiagram R S) j := by
  let E := equivSmallModel (EtaleNeighborhood R S)
  let D := CostructuredArrow.proj (etaleAlgebraInclusion R) (CommAlgCat.of R S) ⋙
    etaleAlgebraInclusion R
  let t := E.inverse.preimage ((E.unitIso.app N).inv ≫ f)
  have ht : D.map (E.unitIso.app N).hom ≫ (etaleNeighborhoodDiagram R S).map t =
      f.left.hom := by
    change D.map (E.unitIso.app N).hom ≫
      D.map (E.inverse.map (E.inverse.preimage ((E.unitIso.app N).inv ≫ f))) = f.left.hom
    rw [E.inverse.map_preimage, ← D.map_comp, Iso.hom_inv_id_assoc]
    rfl
  change D.map (E.unitIso.app N).hom ≫ _ = _
  rw [← colimit.w (etaleNeighborhoodDiagram R S) t, ← Category.assoc, ht]

/-- Maps from any étale algebra to the target factor uniquely through the
neighborhood colimit. Finite presentation is used for uniqueness. -/
theorem etaleNeighborhoodEvaluation_bijective (A : CommAlgCat.{u} R) [Algebra.Etale R A] :
    Function.Bijective (fun f : A ⟶ etaleNeighborhoodColimit R S =>
      f ≫ etaleNeighborhoodEvaluation R S) := by
  let E := equivSmallModel (EtaleNeighborhood R S)
  let F := etaleNeighborhoodDiagram R S
  constructor
  · intro f g hfg
    obtain ⟨i, fi, hi⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
      (colimit.isColimit F) f
    obtain ⟨j, gj, hj⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
      (colimit.isColimit F) g
    let N : EtaleNeighborhood R S := CostructuredArrow.mk
      (Y := ⟨A, inferInstance⟩) (f ≫ etaleNeighborhoodEvaluation R S)
    have hfi : fi ≫ (E.inverse.obj i).hom = N.hom := by
      rw [← etaleNeighborhoodEvaluation_fac R S i, ← Category.assoc]
      exact congrArg (fun t => t ≫ etaleNeighborhoodEvaluation R S) hi
    have hgj : gj ≫ (E.inverse.obj j).hom = N.hom := by
      rw [← etaleNeighborhoodEvaluation_fac R S j, ← Category.assoc]
      exact (congrArg (fun t => t ≫ etaleNeighborhoodEvaluation R S) hj).trans hfg.symm
    let ui : N ⟶ E.inverse.obj i := CostructuredArrow.homMk (ObjectProperty.homMk fi) hfi
    let uj : N ⟶ E.inverse.obj j := CostructuredArrow.homMk (ObjectProperty.homMk gj) hgj
    exact hi.symm.trans ((etaleNeighborhood_factor_through_stage R S N i ui).symm.trans
      ((etaleNeighborhood_factor_through_stage R S N j uj).trans hj))
  · intro f
    let N : EtaleNeighborhood R S := CostructuredArrow.mk
      (Y := (⟨A, inferInstance⟩ : EtaleAlgebra R)) (show A ⟶ CommAlgCat.of R S from f)
    let j := E.functor.obj N
    refine ⟨(E.unitIso.app N).hom.left.hom ≫ colimit.ι F j, ?_⟩
    exact (Category.assoc _ _ _).trans
      ((congrArg ((E.unitIso.app N).hom.left.hom ≫ ·)
        (etaleNeighborhoodEvaluation_fac R S j)).trans
        (CostructuredArrow.w (E.unitIso.app N).hom))

end Ladic
