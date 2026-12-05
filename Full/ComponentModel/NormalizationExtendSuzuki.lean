/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.NormalizationExtendEtale
import SuzukiOuterGeometricCompactification

/-! # Extending maps to the normalization of the outer Suzuki compactification

`Q = (outerGeometricProperOpen n p j hOver).normalization` is the relative normalization of the
proper `P_Ω` in `X_Ω = Spec (OuterGeometricAlgebra n Ω)`. `OuterGeometricAlgebra n Ω` is finite
étale over `(Polynomial Ω)` (base change of the length-two Witt algebra), so
`normalization_extend_of_etale` applies once it is a domain (`[IsDomain …]`, the geometric
irreducibility of the outer cover, is an explicit hypothesis here; `outerGeometricAlgebra_isDomain`
in `OuterDomain.lean` supplies it).
-/
noncomputable section
namespace Katz.ComponentModel
open Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Suzuki
open Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

variable (n : ℕ) {Ω : Type} [Field Ω] [Algebra (OuterChartField n) Ω]

instance outerGeometricAlgebra_finite : Module.Finite (Polynomial Ω) (OuterGeometricAlgebra n Ω) := by
  letI : Algebra (Polynomial (OuterChartField n)) (Polynomial Ω) :=
    (Polynomial.mapRingHom (algebraMap (OuterChartField n) Ω)).toAlgebra
  exact inferInstanceAs (Module.Finite (Polynomial Ω) ((Polynomial Ω) ⊗[(Polynomial (OuterChartField n))] OuterOriginalAlgebra n))

instance outerGeometricAlgebra_etale : Algebra.Etale (Polynomial Ω) (OuterGeometricAlgebra n Ω) := by
  letI : Algebra (Polynomial (OuterChartField n)) (Polynomial Ω) :=
    (Polynomial.mapRingHom (algebraMap (OuterChartField n) Ω)).toAlgebra
  exact inferInstanceAs
    (Algebra.Etale (Polynomial Ω) ((Polynomial Ω) ⊗[(Polynomial (OuterChartField n))] OuterOriginalAlgebra n))

instance outerGeometricAlgebra_free : Module.Free (Polynomial Ω) (OuterGeometricAlgebra n Ω) := by
  letI : Algebra (Polynomial (OuterChartField n)) (Polynomial Ω) :=
    (Polynomial.mapRingHom (algebraMap (OuterChartField n) Ω)).toAlgebra
  exact inferInstanceAs
    (Module.Free (Polynomial Ω) ((Polynomial Ω) ⊗[(Polynomial (OuterChartField n))] OuterOriginalAlgebra n))

set_option backward.isDefEq.respectTransparency true in
theorem outerGeometricProperOpen_isQuasiCompact {P : Scheme.{0}}
    (p : P ⟶ Spec (.of (OuterChartField n)))
    (j : Spec (.of (OuterOriginalAlgebra n)) ⟶ P) (hOver : j ≫ p = outerAffineStructure n)
    [IsProper p] : QuasiCompact (outerGeometricProperOpen n (Ω := Ω) p j hOver) := by
  haveI : IsAffineHom (outerGeometricProperOpen n (Ω := Ω) p j hOver ≫
      outerGeometricProperStructure n (Ω := Ω) p) := isAffineHom_of_isAffine _
  exact QuasiCompact.of_comp _ (outerGeometricProperStructure n (Ω := Ω) p)

/-- **Maps out of the outer geometric curve extend to its normalization in `P_Ω`.**
For any `O →+* Ω` and any `Y → Spec O` locally of finite type, separated, with the existence
part of the valuative criterion, every `f : X_Ω → Y` over `Spec O` factors as
`f = j₁ ≫ g` with `j₁ = (outerGeometricProperOpen …).toNormalization`, and `g` lies over `Spec O`. -/
theorem outerNormalization_extend [IsDomain (OuterGeometricAlgebra n Ω)] {P : Scheme.{0}}
    (p : P ⟶ Spec (.of (OuterChartField n)))
    (j : Spec (.of (OuterOriginalAlgebra n)) ⟶ P) (hOver : j ≫ p = outerAffineStructure n)
    [IsProper p] [IsOpenImmersion j]
    {O : Type} [CommRing O] (ψ : O →+* Ω)
    {Y : Scheme.{0}} (π : Y ⟶ Spec (.of O)) [LocallyOfFiniteType π] [IsSeparated π]
    (hY : ValuativeCriterion.Existence π) (f : Spec (.of (OuterGeometricAlgebra n Ω)) ⟶ Y)
    (hf : f ≫ π = outerGeometricAffineStructure n ≫ Spec.map (CommRingCat.ofHom ψ)) :
    haveI := outerGeometricProperOpen_isQuasiCompact n (Ω := Ω) p j hOver
    ∃ g : (outerGeometricProperOpen n (Ω := Ω) p j hOver).normalization ⟶ Y,
      (outerGeometricProperOpen n (Ω := Ω) p j hOver).toNormalization ≫ g = f ∧
      g ≫ π = (outerGeometricProperOpen n (Ω := Ω) p j hOver).fromNormalization ≫
        outerGeometricProperStructure n (Ω := Ω) p ≫ Spec.map (CommRingCat.ofHom ψ) := by
  haveI := outerGeometricProperOpen_isQuasiCompact n (Ω := Ω) p j hOver
  exact normalization_extend_of_etale Ω (OuterGeometricAlgebra n Ω)
    (outerGeometricProperStructure n (Ω := Ω) p) (outerGeometricProperOpen n (Ω := Ω) p j hOver)
    (outerGeometricProperOpen_over n p j hOver) ψ π hY f hf

/-- As `outerNormalization_extend`, for `Y` proper over `Spec O`. -/
theorem outerNormalization_extend_of_isProper [IsDomain (OuterGeometricAlgebra n Ω)]
    {P : Scheme.{0}} (p : P ⟶ Spec (.of (OuterChartField n)))
    (j : Spec (.of (OuterOriginalAlgebra n)) ⟶ P) (hOver : j ≫ p = outerAffineStructure n)
    [IsProper p] [IsOpenImmersion j]
    {O : Type} [CommRing O] (ψ : O →+* Ω)
    {Y : Scheme.{0}} (π : Y ⟶ Spec (.of O)) [IsProper π]
    (f : Spec (.of (OuterGeometricAlgebra n Ω)) ⟶ Y)
    (hf : f ≫ π = outerGeometricAffineStructure n ≫ Spec.map (CommRingCat.ofHom ψ)) :
    haveI := outerGeometricProperOpen_isQuasiCompact n (Ω := Ω) p j hOver
    ∃ g : (outerGeometricProperOpen n (Ω := Ω) p j hOver).normalization ⟶ Y,
      (outerGeometricProperOpen n (Ω := Ω) p j hOver).toNormalization ≫ g = f ∧
      g ≫ π = (outerGeometricProperOpen n (Ω := Ω) p j hOver).fromNormalization ≫
        outerGeometricProperStructure n (Ω := Ω) p ≫ Spec.map (CommRingCat.ofHom ψ) :=
  outerNormalization_extend n p j hOver ψ π (universallyClosed_existence π) f hf

end Katz.ComponentModel

#print axioms Katz.ComponentModel.outerNormalization_extend
#print axioms Katz.ComponentModel.outerNormalization_extend_of_isProper
