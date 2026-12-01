/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleTensorFamilyCover
public import Ladic.IndEtaleFilteredContinuity
public import Ladic.FiniteLimitColimitDescent

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Canonical presentation continuity descends from every member of
a finite jointly surjective ind-étale affine covering family. -/
theorem indEtaleTensorFamily_presentationContinuous_descends
    (R : Type u) [CommRing R] {K : Type u} [Finite K] (B : K → IndEtaleAlgebra R)
    (hs : ∀ x : Spec (.of R), ∃ k,
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (B k).obj))))
    (S : Sheaf (indEtaleAlgebraTopology R) (Type (u + 1)))
    (h : ∀ k, EtalePresentationContinuous (B k).obj
      (indEtaleAlgebraRestrict R (B k).obj (B k).property ⋙
        opOp (IndEtaleAlgebra R) ⋙ S.obj)) :
    EtalePresentationContinuous R (opOp (IndEtaleAlgebra R) ⋙ S.obj) := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  letI : Fintype (MulticospanShape.prod K).L := inferInstanceAs (Fintype K)
  letI : Fintype (MulticospanShape.prod K).R := inferInstanceAs (Fintype (K × K))
  haveI : FinCategory (WalkingMulticospan (MulticospanShape.prod K)) := inferInstance
  intro J _ _ F c hc
  let P := opOp (IndEtaleAlgebra R) ⋙ S.obj
  let W := (Functor.whiskeringRight (IndEtaleAlgebra R) (IndEtaleAlgebra R)
    (Type (u + 1))).obj P
  refine ⟨finiteLimitColimitDescent
    ((indEtaleTensorFamilyIndex R B).multicospan ⋙ W)
    (W.mapCone (indEtaleTensorFamilyCone R B))
    (indEtaleTensorFamily_isLimit R B hs S) c ?_⟩
  rintro (k | k)
  · exact EtalePresentationContinuous.isColimit (B k).obj
      (indEtaleAlgebraRestrict R (B k).obj (B k).property ⋙ P) (h k)
      ((indEtaleAlgebraBaseChange R (B k).obj).mapCocone c)
      (indEtaleAlgebraBaseChange_isColimit R (B k).obj c hc)
  · let L := indEtaleTensor R (B k.1).obj (B k.1).property
    have hcL := indEtaleAlgebraRestrict_isColimit R (B k.1).obj (B k.1).property
      ((indEtaleAlgebraBaseChange R (B k.1).obj).mapCocone c)
      (indEtaleAlgebraBaseChange_isColimit R (B k.1).obj c hc)
    exact EtalePresentationContinuous.isColimit (B k.2).obj
      (indEtaleAlgebraRestrict R (B k.2).obj (B k.2).property ⋙ P) (h k.2)
      ((indEtaleAlgebraBaseChange R (B k.2).obj).mapCocone (L.mapCocone c))
      (indEtaleAlgebraBaseChange_isColimit R (B k.2).obj (L.mapCocone c) hcL)

end Ladic
