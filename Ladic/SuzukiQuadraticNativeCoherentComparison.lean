/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SuzukiQuadraticCechScalars
import Ladic.NativeDerivedCanonicalComparison

/-! The Suzuki coherent cohomology is compared with right-derived global
sections in the O-module category. The scalar comparison is canonical; no
scalar action or rank is transported into the definition of either
cohomology group. -/
noncomputable section
namespace Suzuki
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
variable {K : Type} [Field K]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev QuadraticNativeStructureDerivedCohomology (n i : ℕ) :=
  (((nativeModuleSectionsFunctor (quadraticGluedCurve (K := K) n)
    (quadraticGluedCurve (K := K) n).ringCatSheaf ⊤).rightDerived i).obj
    (SheafOfModules.unit (quadraticGluedCurve (K := K) n).ringCatSheaf))

instance quadraticNativeStructureDerived_module (n i : ℕ) :
    Module K (QuadraticNativeStructureDerivedCohomology (K := K) n i) :=
  nativeDerivedCohomologyScalarModule (quadraticGluedCurve (K := K) n)
    (quadraticCoherentConstantsMap (K := K) n)
    (SheafOfModules.unit (quadraticGluedCurve (K := K) n).ringCatSheaf) i

def quadraticCoherentNativeDerivedLinearEquiv (n i : ℕ) :
    (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)).H'.{0} i ⊤ ≃ₗ[K]
      QuadraticNativeStructureDerivedCohomology (K := K) n i := by
  let X := quadraticGluedCurve (K := K) n
  let M := SheafOfModules.unit X.ringCatSheaf
  let k := quadraticCoherentConstantsMap (K := K) n
  letI := nativeModuleCohomologyModule X k M i
  exact (sheafCohomologyTerminalLinearEquiv (Opens.grothendieckTopology X)
    (IsTerminal.ofUniqueHom
      (fun U => homOfLE (le_top : U ≤ (⊤ : X.Opens)))
      (fun _ _ => Subsingleton.elim _ _))
    (structuralAdditiveSheaf X) (quadraticCoherentScalarAction (K := K) n) i).trans
      (nativeModuleRightDerivedCanonicalLinearEquiv X k M i)

end Suzuki
