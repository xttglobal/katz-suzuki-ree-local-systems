/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleFiniteStageModel
public import Ladic.IndEtaleRelativeTensor
public import Ladic.CommAlgSpecLimit

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- General étale extensions of ind-étale algebras are ind-étale over
the original base. -/
theorem indEtale_etale_extension (R B A : Type u)
    [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
    [Algebra.Etale B A] (hB : IsIndEtale R B) : IsIndEtale R A := by
  obtain ⟨J, hJ, hf, F, hF, ⟨e⟩⟩ := hB
  letI := hJ
  haveI := hf
  obtain ⟨i, A₀, hA₀, hAlg, he, ⟨a⟩⟩ :=
    @etale_exists_stage_model J hJ hf
      (F ⋙ forget₂ (CommAlgCat R) CommRingCat)
      ((forget₂ (CommAlgCat R) CommRingCat).mapCocone
        ((colimit.cocone F).extend e.hom))
      (isColimitOfPreserves (forget₂ (CommAlgCat R) CommRingCat)
        (IsColimit.extendIso e.hom (colimit.isColimit F))) A inferInstance
      (inferInstanceAs (Algebra B A)) (inferInstanceAs (Algebra.Etale B A))
  let c := (colimit.cocone F).extend e.hom
  letI := hA₀
  letI : Algebra (F.obj i) A₀ := hAlg
  haveI : Algebra.Etale (F.obj i) A₀ := he
  letI : Algebra (F.obj i) B := (c.ι.app i).hom.toRingHom.toAlgebra
  change A ≃ₐ[B] B ⊗[F.obj i] A₀ at a
  haveI : IsScalarTower R (F.obj i) B :=
    .of_algebraMap_eq (fun r => ((c.ι.app i).hom.commutes r).symm)
  letI : Algebra R A₀ := Algebra.compHom A₀ (algebraMap R (F.obj i))
  haveI : IsScalarTower R (F.obj i) A₀ := .of_algebraMap_eq (fun _ => rfl)
  haveI := hF i
  haveI : Algebra.Etale R A₀ := Algebra.Etale.comp R (F.obj i) A₀
  have hb : IsIndEtale R B := ⟨J, hJ, hf, F, hF, ⟨e⟩⟩
  have ht := indEtale_relativeTensor R (F.obj i) B A₀
    (etale_isIndEtale R (F.obj i)) hb (etale_isIndEtale R A₀)
  exact indEtale_of_algEquiv R (a.restrictScalars R).symm ht

end Ladic
