/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleTensorCover
public import Ladic.IndEtaleFilteredContinuity
public import Ladic.FilteredEqualizerDescent
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The tensor descent fork, using the two iterated-unit maps. -/
noncomputable def indEtaleTensorCechFork (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B)
    (P : IndEtaleAlgebra R ⥤ Type (u + 1)) (A : IndEtaleAlgebra R) :
    Fork (P.map ((indEtaleTensorUnit R B hB).app ((indEtaleTensor R B hB).obj A)))
      (P.map ((indEtaleTensor R B hB).map ((indEtaleTensorUnit R B hB).app A))) :=
  Fork.ofι (P.map ((indEtaleTensorUnit R B hB).app A)) (by
    rw [← P.map_comp, ← P.map_comp]
    exact congrArg P.map ((indEtaleTensorUnit R B hB).naturality
      ((indEtaleTensorUnit R B hB).app A)))

/-- Every sheaf on the affine site has the faithfully flat tensor
equalizer, with its two restriction maps. -/
noncomputable def indEtaleTensorCechFork_isLimit (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B)
    (hf : (algebraMap R B).FaithfullyFlat)
    (S : Sheaf (indEtaleAlgebraTopology R) (Type (u + 1))) (A : IndEtaleAlgebra R) :
    IsLimit (indEtaleTensorCechFork R B hB (opOp (IndEtaleAlgebra R) ⋙ S.obj) A) := by
  let f := (indEtaleTensorUnit R B hB).app A
  have hs := ((isSheaf_iff_isSheaf_of_type _ _).mp S.property).isSheafFor
    (Presieve.singleton f.op)
    (indEtaleAlgebra_faithfullyFlat_cover R f (indEtaleTensorUnit_faithfullyFlat R B hB hf A))
  exact ((Equalizer.Presieve.isSheafFor_singleton_iff _
    (indEtaleTensorUnit_isPullback R B hB A).isLimit).mp hs).some

/-- Canonical filtered presentation continuity descends through a
faithfully flat ind-étale extension of the affine base. -/
theorem indEtaleTensor_presentationContinuous_descends (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B)
    (hf : (algebraMap R B).FaithfullyFlat)
    (S : Sheaf (indEtaleAlgebraTopology R) (Type (u + 1)))
    (h : EtalePresentationContinuous B (indEtaleAlgebraRestrict R B hB ⋙
      opOp (IndEtaleAlgebra R) ⋙ S.obj)) :
    EtalePresentationContinuous R (opOp (IndEtaleAlgebra R) ⋙ S.obj) := by
  intro J _ _ F c hc
  let P := opOp (IndEtaleAlgebra R) ⋙ S.obj
  let K := indEtaleTensor R B hB
  let η := indEtaleTensorUnit R B hB
  let D := F ⋙ etaleToIndEtale R
  let a₀ : P ⟶ K ⋙ P := Functor.whiskerRight η P
  let b₀ : K ⋙ P ⟶ K ⋙ K ⋙ P := Functor.whiskerRight (Functor.whiskerLeft K η) P
  let g₀ : K ⋙ P ⟶ K ⋙ K ⋙ P := Functor.whiskerRight (Functor.whiskerRight η K) P
  have w₀ : a₀ ≫ b₀ = a₀ ≫ g₀ := by
    apply NatTrans.ext
    funext A
    exact (indEtaleTensorCechFork R B hB P A).condition
  let α := Functor.whiskerLeft D a₀
  let β := Functor.whiskerLeft D b₀
  let γ := Functor.whiskerLeft D g₀
  have w : α ≫ β = α ≫ γ := by
    apply NatTrans.ext
    funext j
    exact NatTrans.congr_app w₀ (D.obj j)
  have h₁ := EtalePresentationContinuous.isColimit B
    (indEtaleAlgebraRestrict R B hB ⋙ P) h
    ((indEtaleAlgebraBaseChange R B).mapCocone c)
    (indEtaleAlgebraBaseChange_isColimit R B c hc)
  have hcK := indEtaleAlgebraRestrict_isColimit R B hB
    ((indEtaleAlgebraBaseChange R B).mapCocone c)
    (indEtaleAlgebraBaseChange_isColimit R B c hc)
  have h₂ := EtalePresentationContinuous.isColimit B
    (indEtaleAlgebraRestrict R B hB ⋙ P) h
    ((indEtaleAlgebraBaseChange R B).mapCocone (K.mapCocone c))
    (indEtaleAlgebraBaseChange_isColimit R B (K.mapCocone c) hcK)
  exact ⟨filteredEqualizerDescent α β γ w
    (fun j => indEtaleTensorCechFork_isLimit R B hB hf S (D.obj j))
    (P.mapCocone c) ((K ⋙ P).mapCocone c) ((K ⋙ K ⋙ P).mapCocone c)
    h₁ h₂ (a₀.app c.pt) (b₀.app c.pt) (g₀.app c.pt) (NatTrans.congr_app w₀ c.pt)
    (fun j => a₀.naturality (c.ι.app j))
    (fun j => b₀.naturality (c.ι.app j))
    (fun j => g₀.naturality (c.ι.app j))
    (indEtaleTensorCechFork_isLimit R B hB hf S c.pt)⟩

end Ladic
