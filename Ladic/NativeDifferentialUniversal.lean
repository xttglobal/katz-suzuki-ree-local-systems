/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeDifferentialSheaf

/-! The sheaf represents derivations by postcomposition with its universal
derivative, naturally in the coefficient module. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) (K : Type u) [CommRing K] (k : K →+* Γ(X, ⊤))

theorem nativeDifferentialSheafHomEquiv_naturality (M N : X.Modules)
    (f : nativeDifferentialModuleSheaf X K k ⟶ M) (g : M ⟶ N) :
    nativeDifferentialSheafHomEquiv X K k N (f ≫ g) =
      (nativeDifferentialSheafHomEquiv X K k M f).postcomp
        ((Scheme.Modules.toPresheafOfModules X).map g) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  have h := adj.homEquiv_naturality_right f g
  change (nativeDifferentialPresheafDerivation X K k).postcomp
      (adj.homEquiv _ _ (f ≫ g)) = _
  rw [h]
  ext U x
  rfl

theorem nativeDifferentialSheafHomEquiv_eq_postcomp (M : X.Modules)
    (f : nativeDifferentialModuleSheaf X K k ⟶ M) :
    nativeDifferentialSheafHomEquiv X K k M f =
      (nativeDifferentialSheafDerivation X K k).postcomp
        ((Scheme.Modules.toPresheafOfModules X).map f) := by
  simpa only [Category.id_comp, nativeDifferentialSheafDerivation] using
    nativeDifferentialSheafHomEquiv_naturality X K k
    (nativeDifferentialModuleSheaf X K k) M (𝟙 _) f

theorem nativeDifferentialSheaf_universal (M : X.Modules)
    (d : M.val.Derivation' (schemeConstantPresheafMap X K k)) :
    ∃! f : nativeDifferentialModuleSheaf X K k ⟶ M,
      (nativeDifferentialSheafDerivation X K k).postcomp
        ((Scheme.Modules.toPresheafOfModules X).map f) = d := by
  simpa only [← nativeDifferentialSheafHomEquiv_eq_postcomp] using
    nativeDifferentialSheaf_existsUnique X K k M d

end Ladic
