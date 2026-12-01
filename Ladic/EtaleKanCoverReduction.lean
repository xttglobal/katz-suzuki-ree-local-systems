/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleKanEtaleCover
public import Ladic.EtaleKanIndCover
public import Ladic.IndEtaleColimits

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- For an ind-étale R-algebra B, descent of the affine étale presheaf
extension along every faithfully flat ind-étale B-algebra reduces to
descent on classical étale R-algebras. The classical-stage sheaf
hypothesis remains explicit. -/
noncomputable def etaleKan_cover_descent_from_classical
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    (P : EtaleAlgebra R ⥤ Type (u + 1)) (hB : IsIndEtale R B)
    (C : CommAlgCat.{u} B) [Module.FaithfullyFlat B C] (hC : IsIndEtale B C)
    (h : ∀ (X Y : CommAlgCat.{u} R), Algebra.Etale R X → Algebra.Etale R Y →
      ∀ q : X ⟶ Y, q.hom.toRingHom.Etale → q.hom.toRingHom.FaithfullyFlat →
        IsLimit (pushoutCechFork ((etaleAlgebraInclusion R).leftKanExtension P) q)) :
    IsLimit (tensorCechFork B (commAlgRestrict R B ⋙
      (etaleAlgebraInclusion R).leftKanExtension P) C) := by
  let G := commAlgRestrict R B
  have hAlg : Algebra.compHom B (algebraMap R B) = (inferInstance : Algebra R B) :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  let eB : G.obj (CommAlgCat.of B B) ≅ CommAlgCat.of R B :=
    eqToIso (congrArg (fun a : Algebra R B => @CommAlgCat.of R _ B _ a) hAlg)
  have hb : IsIndEtale R (G.obj (CommAlgCat.of B B)) :=
    indEtale_of_algEquiv R (CommAlgCat.algEquivOfIso eB).symm hB
  apply etaleKan_indEtale_cover_isLimit R B P C hC
  intro A he hf
  have ht := etaleKan_indBase_etale_cover_isLimit R P
    (G.obj (CommAlgCat.of B B)) (G.obj A) hb (G.map (commAlgUnit B A))
    (show (algebraMap B A).Etale from RingHom.etale_algebraMap.mpr he)
    (show (algebraMap B A).FaithfullyFlat from RingHom.faithfullyFlat_algebraMap_iff.mpr hf) h
  exact (tensorCechFork_restrictIsLimitEquiv R B _ A).symm ht

end Ladic
