/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleTensorFamily
public import Ladic.IndEtaleProductCover

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A jointly surjective finite family remains a covering family after
tensor scalar extension to any ind-étale algebra. -/
theorem indEtaleTensorFamily_cover (R : Type u) [CommRing R]
    {K : Type u} [Finite K] (B : K → IndEtaleAlgebra R)
    (hs : ∀ x : Spec (.of R), ∃ k,
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (B k).obj))))
    (A : IndEtaleAlgebra R) :
    Sieve.ofArrows
      (fun k => Opposite.op ((indEtaleTensor R (B k).obj (B k).property).obj A))
      (fun k => ((indEtaleTensorUnit R (B k).obj (B k).property).app A).op) ∈
      indEtaleAlgebraTopology R (.op A) := by
  let O : IndEtaleAlgebra R := ⟨CommAlgCat.of R R, etale_isIndEtale R R⟩
  let f (k : K) : O ⟶ B k := ObjectProperty.homMk (commAlgUnit R (B k).obj)
  let g : O ⟶ A := ObjectProperty.homMk (commAlgUnit R A.obj)
  have hc : Sieve.ofArrows (fun k => Opposite.op (B k)) (fun k => (f k).op) ∈
      indEtaleAlgebraTopology R (.op O) :=
    indEtale_finiteFamily_mem_of_singleton_zariski R (indEtaleAlgebraTopology R)
      (indEtaleAlgebra_faithfullyFlat_cover R)
      (fun T => indEtaleAlgebra_zariski_cover R T (indEtaleAlgebraPiProj R T)
        (indEtaleAlgebraPi_zariskiCover R T)) B f hs
  let l (k : K) : B k ⟶ (indEtaleTensor R (B k).obj (B k).property).obj A :=
    ObjectProperty.homMk (commAlgScalarLeft R (B k).obj A.obj)
  have hp (k : K) : IsPullback
      ((indEtaleTensorUnit R (B k).obj (B k).property).app A).op (l k).op
      g.op (f k).op := by
    apply IsPullback.of_map_of_faithful (indEtaleAlgebraSpec R)
    exact (indEtaleAlgebraSpec_isPullback R g (f k) _ (l k)
      (commAlgScalarUnit_isPushout R (B k).obj A.obj)).flip
  rw [Sieve.ofArrows_eq_pullback_of_isPullback (fun k => (f k).op) hp]
  exact (indEtaleAlgebraTopology R).pullback_stable g.op hc

/-- The sheaf condition gives the entire tensor-family Čech limit in the
functor category, including every mixed overlap. -/
noncomputable def indEtaleTensorFamily_isLimit (R : Type u) [CommRing R]
    {K : Type u} [Finite K] (B : K → IndEtaleAlgebra R)
    (hs : ∀ x : Spec (.of R), ∃ k,
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (B k).obj))))
    (S : Sheaf (indEtaleAlgebraTopology R) (Type (u + 1))) :
    IsLimit (((Functor.whiskeringRight (IndEtaleAlgebra R) (IndEtaleAlgebra R)
      (Type (u + 1))).obj (opOp (IndEtaleAlgebra R) ⋙ S.obj)).mapCone
        (indEtaleTensorFamilyCone R B)) := by
  apply evaluationJointlyReflectsLimits
  intro A
  let E := (evaluation (IndEtaleAlgebra R) (IndEtaleAlgebra R)).obj A
  let d := E.mapCone (indEtaleTensorFamilyCone R B)
  have hcov := indEtaleTensorFamily_cover R B hs A
  have hsheaf := ((isSheaf_iff_isSheaf_of_type _ _).mp S.property).isSheafFor _ hcov
  exact sheaf_multifork_isLimit S.obj
    ((indEtaleTensorFamilyIndex R B).multicospan ⋙ E ⋙ opOp (IndEtaleAlgebra R))
    ((opOp (IndEtaleAlgebra R)).mapCone d)
    (indEtaleTensorFamily_isPullback R B A) hsheaf

end Ladic
