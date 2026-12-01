/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOpenChartIdealModuleGlobalCoordinates
import Ladic.CartierNativeGeometricLine
import Ladic.NativeGeometricPicardPullback
import Ladic.NativeAffineModuleInvertible

/-! A Cartier ideal on an open affine chart algebraizes to the original
ring ideal under Mathlib's tilde-Gamma adjunction. Singleton local bases
supply invertibility, rather than an assumed free generator of the affine
ideal. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
variable {R : Type} [CommRing R] {X : Scheme}
variable (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
variable (D : EffectiveCartierDivisorData X)

theorem nativeOpenCartierIdealModule_rankOne :
    ∃ q : ((idealSheafModule D.idealSheaf).restrict j).LocalGeneratorsData.{0},
      q.IsLocallyFreeData ∧ ∀ i, (q.generators i).I = PUnit.{1} := by
  let L := nativeGeometricLinePullback j (effectiveCartierNativeLine D)
  let e := (Scheme.Modules.restrictFunctorIsoPullback j).app (idealSheafModule D.idealSheaf)
  exact moduleSheaf_rankOneLocalGenerators_of_iso.{0, 0, 0, 0} e.symm L.property

variable (I : Ideal R)
variable (hD : D.idealSheaf.comap j = affineIdealSheaf (CommRingCat.of R) I)

def nativeOpenCartierIdealModuleTildeIso :
    tilde (R := CommRingCat.of R) (ModuleCat.of R I) ≅
      (idealSheafModule D.idealSheaf).restrict j := by
  let M := (idealSheafModule D.idealSheaf).restrict j
  let q := (nativeOpenCartierIdealModule_rankOne j D).choose
  have hq : q.IsLocallyFreeData := (nativeOpenCartierIdealModule_rankOne j D).choose_spec.1
  letI : q.IsLocallyFreeData := hq
  letI : M.IsLocallyFree := q.isLocallyFree
  letI : M.IsQuasicoherent := inferInstance
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := CommRingCat.of R) M
  let e : (moduleSpecΓFunctor (R := CommRingCat.of R)).obj M ≅ ModuleCat.of R I :=
    (nativeOpenChartIdealModuleGlobalEquiv j D.idealSheaf I hD).toModuleIso
  let ε : tilde ((moduleSpecΓFunctor (R := CommRingCat.of R)).obj M) ⟶ M :=
    Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M
  letI : IsIso ε :=
    inferInstanceAs (IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M))
  exact (tilde.functor (CommRingCat.of R)).mapIso e.symm ≪≫ asIso ε

include j D hD in
theorem nativeOpenCartierIdeal_invertible : Module.Invertible R I := by
  apply nativeAffineModule_invertible R (ModuleCat.of R I)
  exact moduleSheaf_rankOneLocalGenerators_of_iso.{0, 0, 0, 0}
    (nativeOpenCartierIdealModuleTildeIso j D I hD).symm
    (nativeOpenCartierIdealModule_rankOne j D)

end Ladic
