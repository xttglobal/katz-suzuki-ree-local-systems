/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeCartierIdealPowers
public import Ladic.NativePrincipalIdealFrameCoefficient
public import Ladic.NativeIdealTensorFrameFactorization
public import Ladic.NativeModuleOverMonomorphism
public import Ladic.ConcreteSheafKernelExact

/-! Tensor multiplication identifies powered Cartier ideal-module sheaves
with the ideal power of the sum, with no supplied power or local
factorization compatibility. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeCartierPowerTensorIso_exists {X : Scheme.{u}}
    (D : EffectiveCartierDivisorData X) (a b : ℕ) :
    ∃ e : moduleTensor (R := X.sheaf.obj)
        (idealSheafModule (D.idealSheaf ^ a)) (idealSheafModule (D.idealSheaf ^ b)) ≅
        idealSheafModule (D.idealSheaf ^ (a + b)),
      e.hom ≫ idealSheafModuleι (D.idealSheaf ^ (a + b)) =
        nativeIdealTensorMultiply (D.idealSheaf ^ a) (D.idealSheaf ^ b) := by
  choose U hx g hg hspan using D.locally_principal_regular
  let hpower (k : ℕ) (x : X) : (D.idealSheaf ^ k).ideal (U x) =
      Ideal.span {(g x) ^ k} :=
    nativeIdealSheaf_power_principalChart D.idealSheaf (U x) (g x) (hspan x) k
  let e (k : ℕ) (x : X) := nativePrincipalIdealOverFrameIso (D.idealSheaf ^ k)
    (U x) ((g x) ^ k) (pow_mem (hg x) k) (hpower k x)
  let E (x : X) :=
    moduleTensorLocalTrivialization (R := X.sheaf.obj) (U x).1 (e a x) (e b x) ≪≫
      (e (a + b) x).symm
  letI : Mono (idealSheafModuleι (D.idealSheaf ^ (a + b))) := by
    change Mono (sheafConcreteKernelι
      (schemeStructureModuleMap (D.idealSheaf ^ (a + b)).subschemeι))
    infer_instance
  apply nativeOverCoverSectionFactorization_of_mono (fun x => (U x).1)
    (fun x => ⟨x, hx x⟩) (idealSheafModuleι (D.idealSheaf ^ (a + b)))
    (nativeIdealTensorMultiply (D.idealSheaf ^ a) (D.idealSheaf ^ b)) E
  intro x
  have hc : nativeOverUnitEndomorphismCoefficient (U x).1
        ((e (a + b) x).inv ≫ (idealSheafModuleι (D.idealSheaf ^ (a + b))).over (U x).1) =
      nativeOverUnitEndomorphismCoefficient (U x).1
        ((e a x).inv ≫ (idealSheafModuleι (D.idealSheaf ^ a)).over (U x).1) *
      nativeOverUnitEndomorphismCoefficient (U x).1
        ((e b x).inv ≫ (idealSheafModuleι (D.idealSheaf ^ b)).over (U x).1) := by
    calc
      _ = (g x) ^ (a + b) := nativePrincipalIdealOverFrameCoefficient _ _ _ _ _
      _ = (g x) ^ a * (g x) ^ b := pow_add _ _ _
      _ = _ := congrArg₂ (fun r s : Γ(X, (U x).1) => r * s)
        (nativePrincipalIdealOverFrameCoefficient _ _ _ _ _).symm
        (nativePrincipalIdealOverFrameCoefficient _ _ _ _ _).symm
  change ((moduleTensorLocalTrivialization (R := X.sheaf.obj) (U x).1 (e a x) (e b x)).hom ≫
    (e (a + b) x).inv) ≫ (idealSheafModuleι (D.idealSheaf ^ (a + b))).over (U x).1 = _
  exact (Category.assoc _ _ _).trans (nativeIdealTensorFrame_factorization
    (D.idealSheaf ^ a) (D.idealSheaf ^ b) (D.idealSheaf ^ (a + b))
    (U x).1 (e a x) (e b x) (e (a + b) x) hc)

def nativeCartierPowerTensorIso {X : Scheme.{u}}
    (D : EffectiveCartierDivisorData X) (a b : ℕ) :
    moduleTensor (R := X.sheaf.obj)
      (idealSheafModule (D.idealSheaf ^ a)) (idealSheafModule (D.idealSheaf ^ b)) ≅
      idealSheafModule (D.idealSheaf ^ (a + b)) :=
  (nativeCartierPowerTensorIso_exists D a b).choose

end Ladic
