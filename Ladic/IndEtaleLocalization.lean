/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleEvaluationSection
public import Ladic.HenselizationLocal

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Localization of an ind-étale algebra is again ind-étale over the original
base, using evaluation's universal property and unit reflection. -/
theorem indEtale_isLocalization (R B C : Type u) [CommRing R] [CommRing B]
    [CommRing C] [Algebra R B] [Algebra R C] [Algebra B C] [IsScalarTower R B C]
    (M : Submonoid B) [IsLocalization M C] (hB : IsIndEtale R B) :
    IsIndEtale R C := by
  let U := etaleNeighborhoodColimit R C
  let ev := (etaleNeighborhoodEvaluation R C).hom
  obtain ⟨g, hg⟩ := (indEtaleNeighborhoodEvaluation_algHom_bijective R C B hB).surjective
    (IsScalarTower.toAlgHom R B C)
  letI : Algebra B U := g.toRingHom.toAlgebra
  haveI : IsScalarTower R B U := .of_algebraMap_eq (fun r => (g.commutes r).symm)
  let evB : U →ₐ[B] C :=
    { ev.toRingHom with commutes' := fun b => DFunLike.congr_fun hg b }
  have hu (m : M) : IsUnit (algebraMap B U m) := by
    apply IsUnit.of_map ev.toRingHom
    change IsUnit (ev (g m))
    have hm : ev (g (m : B)) = algebraMap B C m := DFunLike.congr_fun hg (m : B)
    rw [hm]
    exact IsLocalization.map_units C m
  let k : C →ₐ[B] U := IsLocalization.liftAlgHom (S := C) (f := Algebra.ofId B U) hu
  apply indEtale_of_evaluation_section R C (k.restrictScalars R)
  have hk : evB.comp k = AlgHom.id B C := (IsLocalization.algHom_subsingleton M).elim _ _
  exact AlgHom.ext (fun c => DFunLike.congr_fun hk c)

end Ladic
