/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenDifferentialSheafComparison

/-! Explicit transport of the open differential comparison through a
proved equality of constant maps, preserving universal derivatives. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
  (K : Type u) [CommRing K] (k : K →+* Γ(Y, ⊤))
  (k' : K →+* Γ(X, ⊤))
  (h : openImmersionDifferentialConstants f K k = k')

def nativeDifferentialOpenIsoOfConstants :
    nativeDifferentialModuleSheaf X K k' ≅
      (Scheme.Modules.restrictFunctor f).obj (nativeDifferentialModuleSheaf Y K k) :=
  eqToIso (congrArg (nativeDifferentialModuleSheaf X K) h.symm) ≪≫
    nativeDifferentialOpenIso f K k

theorem nativeDifferentialOpenIsoOfConstants_d (U : X.Opens) (a : Γ(X, U)) :
    (Scheme.Modules.Hom.app (nativeDifferentialOpenIsoOfConstants f K k k' h).hom U)
      ((nativeDifferentialSheafDerivation X K k').d (X := .op U) a) =
        (nativeDifferentialSheafDerivation Y K k).d (X := .op (f ''ᵁ U))
          ((f.appIso U).inv a) := by
  subst k'
  simpa only [nativeDifferentialOpenIsoOfConstants, eqToIso_refl, Iso.refl_trans] using
    nativeDifferentialOpenIso_d f K k U a

end Ladic
