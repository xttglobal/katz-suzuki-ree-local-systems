/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenModuleSheafificationComparison
public import Ladic.NativeDifferentialRingIso
public import Ladic.NativeDifferentialSheaf

/-! Differential presheaves and canonical derivatives transported
through the structural section isomorphisms of an open immersion. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
  (K : Type u) [CommRing K] (k : K →+* Γ(Y, ⊤))

def openImmersionDifferentialConstants : K →+* Γ(X, ⊤) := f.appTop.hom.comp k

theorem openImmersion_section_global (U : X.Opens) :
    Y.presheaf.map (homOfLE (le_top : f ''ᵁ U ≤ ⊤)).op ≫ (f.appIso U).hom =
      f.appTop ≫ X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appTop,
    f.app_eq_appLE, Scheme.Hom.appLE_map]

theorem openDifferentialConstantsSquare (U : X.Opens) :
    (schemeConstantPresheafMap Y K k).app (.op (f ''ᵁ U)) ≫ (f.appIso U).hom =
      (schemeConstantPresheafMap X K (openImmersionDifferentialConstants f K k)).app
        (.op U) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (f.appIso U).hom
    (Y.presheaf.map (homOfLE le_top).op (k a)) =
      X.presheaf.map (homOfLE le_top).op (f.appTop (k a))
  exact congrArg (fun j => j (k a)) (openImmersion_section_global f U)

def openDifferentialSectionIso (U : X.Opens) :
    ((openModulePresheafRestriction f).obj (nativeDifferentialPresheaf Y K k)).obj (.op U) ≅
      (nativeDifferentialPresheaf X K (openImmersionDifferentialConstants f K k)).obj
        (.op U) :=
  (differentialRingIso
    ((schemeConstantPresheafMap X K (openImmersionDifferentialConstants f K k)).app (.op U))
    ((schemeConstantPresheafMap Y K k).app (.op (f ''ᵁ U))) (f.appIso U).symm
    (differentialRingIso_inverse_square _ _ _ (openDifferentialConstantsSquare f K k U))).symm

theorem openDifferentialSectionIso_inv_d (U : X.Opens) (a : Γ(X, U)) :
    (openDifferentialSectionIso f K k U).inv (CommRingCat.KaehlerDifferential.d a) =
      CommRingCat.KaehlerDifferential.d ((f.appIso U).inv a) :=
  differentialRingIso_d
    ((schemeConstantPresheafMap X K (openImmersionDifferentialConstants f K k)).app (.op U))
    ((schemeConstantPresheafMap Y K k).app (.op (f ''ᵁ U))) (f.appIso U).symm
    (differentialRingIso_inverse_square _ _ _ (openDifferentialConstantsSquare f K k U)) a

theorem openDifferentialSectionIso_d (U : X.Opens) (a : Γ(Y, f ''ᵁ U)) :
    (openDifferentialSectionIso f K k U).hom (CommRingCat.KaehlerDifferential.d a) =
      CommRingCat.KaehlerDifferential.d ((f.appIso U).hom a) := by
  change (CommRingCat.KaehlerDifferential.map
    (f := (schemeConstantPresheafMap Y K k).app (.op (f ''ᵁ U)))
    (f' := (schemeConstantPresheafMap X K
      (openImmersionDifferentialConstants f K k)).app (.op U))
    (g := 𝟙 (CommRingCat.of K)) (g' := (f.appIso U).hom)
    (by exact (Category.id_comp _).trans (openDifferentialConstantsSquare f K k U).symm))
      (CommRingCat.KaehlerDifferential.d a) = _
  exact CommRingCat.KaehlerDifferential.map_d _ a

def openDifferentialRestrictedDerivation :
    ((openModulePresheafRestriction f).obj (nativeDifferentialPresheaf Y K k)).Derivation'
      (schemeConstantPresheafMap X K (openImmersionDifferentialConstants f K k)) where
  d {U} :=
    { toFun a := CommRingCat.KaehlerDifferential.d
        (f := (schemeConstantPresheafMap Y K k).app (.op (f ''ᵁ U.unop)))
        ((f.appIso U.unop).inv a)
      map_zero' := by
        rw [map_zero]
        simpa only [map_zero] using ModuleCat.Derivation.d_map
          (CommRingCat.KaehlerDifferential.D
            ((schemeConstantPresheafMap Y K k).app (.op (f ''ᵁ U.unop)))) (0 : K)
      map_add' := by
        intro a b
        rw [map_add]
        exact ModuleCat.Derivation.d_add _ _ _ }
  d_mul a b := by
    change CommRingCat.KaehlerDifferential.d ((f.appIso _).inv (a * b)) =
      (f.appIso _).inv a • CommRingCat.KaehlerDifferential.d ((f.appIso _).inv b) +
      (f.appIso _).inv b • CommRingCat.KaehlerDifferential.d ((f.appIso _).inv a)
    rw [map_mul]
    exact ModuleCat.Derivation.d_mul _ _ _
  d_map {U V} i a := by
    have hn := congrArg (fun j => j a) (f.appIso_inv_naturality i)
    change (f.appIso V.unop).inv (X.presheaf.map i a) =
      Y.presheaf.map (f.opensFunctor.op.map i) ((f.appIso U.unop).inv a) at hn
    change CommRingCat.KaehlerDifferential.d ((f.appIso V.unop).inv
      (X.presheaf.map i a)) =
      (nativeDifferentialPresheaf Y K k).map (f.opensFunctor.op.map i)
        (CommRingCat.KaehlerDifferential.d ((f.appIso U.unop).inv a))
    rw [hn]
    exact (PresheafOfModules.DifferentialsConstruction.relativeDifferentials'_map_d
      (schemeConstantPresheafMap Y K k) (f.opensFunctor.op.map i)
        ((f.appIso U.unop).inv a)).symm
  d_app {U} a := by
    have hs := differentialRingIso_inverse_square _ _ _
      (openDifferentialConstantsSquare f K k U.unop)
    have hv := congrArg (fun j => j a) hs
    change (f.appIso U.unop).inv
      ((schemeConstantPresheafMap X K (openImmersionDifferentialConstants f K k)).app U a) =
      (schemeConstantPresheafMap Y K k).app (.op (f ''ᵁ U.unop)) a at hv
    change CommRingCat.KaehlerDifferential.d ((f.appIso U.unop).inv
      ((schemeConstantPresheafMap X K (openImmersionDifferentialConstants f K k)).app U a)) = 0
    rw [hv]
    exact ModuleCat.Derivation.d_map _ a

def openDifferentialPresheafMap :
    nativeDifferentialPresheaf X K (openImmersionDifferentialConstants f K k) ⟶
      (openModulePresheafRestriction f).obj (nativeDifferentialPresheaf Y K k) :=
  (nativeDifferentialPresheafUniversal X K (openImmersionDifferentialConstants f K k)).desc
    (openDifferentialRestrictedDerivation f K k)

theorem openDifferentialPresheafMap_app (U : X.Opens) :
    (openDifferentialPresheafMap f K k).app (.op U) =
      (openDifferentialSectionIso f K k U).inv := by
  apply CommRingCat.KaehlerDifferential.ext
  intro a
  have h := congrArg (fun d => d.d (X := .op U) a)
    ((nativeDifferentialPresheafUniversal X K
      (openImmersionDifferentialConstants f K k)).fac (openDifferentialRestrictedDerivation f K k))
  change (openDifferentialPresheafMap f K k).app (.op U)
    (CommRingCat.KaehlerDifferential.d a) =
      CommRingCat.KaehlerDifferential.d ((f.appIso U).inv a) at h
  exact h.trans (openDifferentialSectionIso_inv_d f K k U a).symm

def openDifferentialPresheafIso :
    (openModulePresheafRestriction f).obj (nativeDifferentialPresheaf Y K k) ≅
      nativeDifferentialPresheaf X K (openImmersionDifferentialConstants f K k) :=
  (PresheafOfModules.isoMk
    (R := X.ringCatSheaf.obj)
    (M₁ := nativeDifferentialPresheaf X K (openImmersionDifferentialConstants f K k))
    (M₂ := (openModulePresheafRestriction f).obj (nativeDifferentialPresheaf Y K k))
    (fun U => (openDifferentialSectionIso f K k U.unop).symm) (by
      intro U V i
      have h := (openDifferentialPresheafMap f K k).naturality i
      erw [openDifferentialPresheafMap_app, openDifferentialPresheafMap_app] at h
      exact h)).symm

end Ladic
