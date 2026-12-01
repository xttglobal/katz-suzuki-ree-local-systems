/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleTensorFamily
public import Ladic.EtaleNeighborhoods
public import Ladic.AbsolutelyFlatSpectrum
public import Ladic.AbsolutelyFlatWeaklyEtale

@[expose] public section
open CategoryTheory CategoryTheory.Limits TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R]

/-- Faithfully flat étale algebras over the base, with their algebra maps. -/
abbrev FaithfullyFlatEtaleAlgebra := (FaithfullyFlatEtaleProperty R).FullSubcategory

instance faithfullyFlatEtaleAlgebra_essentiallySmall :
    EssentiallySmall.{u} (FaithfullyFlatEtaleAlgebra R) := by
  let h : FaithfullyFlatEtaleProperty R ≤
      (fun A : CommAlgCat.{u} R => Algebra.Etale R A) := fun _ hA => hA.1
  exact essentiallySmall_of_fully_faithful (ObjectProperty.ιOfLE h)

/-- The tensor family of a small collection representing all faithfully flat
étale algebras over R. This definition does not assert w-strict locality. -/
noncomputable def etaleCoverEnvelope : CommAlgCat.{u} R :=
  ∐ fun i : SmallModel.{u} (FaithfullyFlatEtaleAlgebra R) =>
    ((equivSmallModel (FaithfullyFlatEtaleAlgebra R)).inverse.obj i).obj

theorem etaleCoverEnvelope_isIndEtale_faithfullyFlat :
    IsIndEtale R (etaleCoverEnvelope R) ∧ Module.FaithfullyFlat R (etaleCoverEnvelope R) :=
  coproduct_isIndEtale_faithfullyFlat R _ (fun i =>
    ((equivSmallModel (FaithfullyFlatEtaleAlgebra R)).inverse.obj i).property)

/-- Every faithfully flat étale algebra over the original base maps to the envelope. -/
noncomputable def etaleCoverEnvelope_map (A : Type u) [CommRing A] [Algebra R A]
    [Algebra.Etale R A] [Module.FaithfullyFlat R A] : A →ₐ[R] etaleCoverEnvelope R := by
  let X : FaithfullyFlatEtaleAlgebra R := ⟨CommAlgCat.of R A, inferInstance, inferInstance⟩
  let E := equivSmallModel (FaithfullyFlatEtaleAlgebra R)
  exact ((E.unitIso.app X).hom.hom ≫ Sigma.ι (fun i => (E.inverse.obj i).obj) (E.functor.obj X)).hom

/-- After base change to the envelope, every faithfully flat étale algebra
over the original base has an algebra section. -/
noncomputable def etaleCoverEnvelope_section (A : Type u) [CommRing A] [Algebra R A]
    [Algebra.Etale R A] [Module.FaithfullyFlat R A] :
    (etaleCoverEnvelope R ⊗[R] A) →ₐ[etaleCoverEnvelope R] etaleCoverEnvelope R :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (etaleCoverEnvelope_map R A)
    (fun _ _ => Commute.all _ _)

/-- Over an absolutely flat base, the envelope has a w-local spectrum. -/
theorem etaleCoverEnvelope_wLocal
    (hR : ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Flat R M) :
    IsWLocalRing (etaleCoverEnvelope R) := by
  haveI := indEtale_weaklyEtale R (etaleCoverEnvelope R)
    (etaleCoverEnvelope_isIndEtale_faithfullyFlat R).1
  exact isWLocalRing_of_pure_ideals _
    (weaklyEtale_pure_of_absolutelyFlat R (etaleCoverEnvelope R) hR)

end Ladic
