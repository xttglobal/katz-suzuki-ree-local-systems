/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeDifferentialUniversal

/-! The differential sheaf map induced by a scheme morphism. Its target is the
module pushforward, with the structural scalar action. The constant square,
derivation laws and all-open derivative formula are proved. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (K : Type u) [CommRing K] (k : K →+* Γ(Y, ⊤))

def schemeDifferentialPullbackConstants : K →+* Γ(X, ⊤) := f.appTop.hom.comp k

theorem schemeMorphism_section_global (U : Y.Opens) :
    Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ f.app U =
      f.appTop ≫ X.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op := by
  exact f.naturality (homOfLE (le_top : U ≤ ⊤)).op

theorem schemeDifferentialConstantsSquare (U : Y.Opens) :
    (schemeConstantPresheafMap Y K k).app (.op U) ≫ f.app U =
      (schemeConstantPresheafMap X K (schemeDifferentialPullbackConstants f K k)).app
        (.op (f ⁻¹ᵁ U)) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change f.app U (Y.presheaf.map (homOfLE le_top).op (k a)) =
    X.presheaf.map (homOfLE le_top).op (f.appTop (k a))
  exact congrArg (fun j => j (k a)) (schemeMorphism_section_global f U)

def nativeDifferentialPushforwardDerivation :
    (((Scheme.Modules.pushforward f).obj
      (nativeDifferentialModuleSheaf X K (schemeDifferentialPullbackConstants f K k))).val).Derivation' (schemeConstantPresheafMap Y K k) where
  d {U} :=
    ((nativeDifferentialSheafDerivation X K (schemeDifferentialPullbackConstants f K k)).d
      (X := .op (f ⁻¹ᵁ U.unop))).comp (f.app U.unop).hom.toAddMonoidHom
  d_mul a b := by
    change (nativeDifferentialSheafDerivation X K
      (schemeDifferentialPullbackConstants f K k)).d (f.app _ (a * b)) =
      f.app _ a • (nativeDifferentialSheafDerivation X K
        (schemeDifferentialPullbackConstants f K k)).d (f.app _ b) +
      f.app _ b • (nativeDifferentialSheafDerivation X K
        (schemeDifferentialPullbackConstants f K k)).d (f.app _ a)
    rw [map_mul]
    exact PresheafOfModules.Derivation.d_mul _ _ _
  d_map {U V} i a := by
    have hn := congrArg (fun j => j a) (f.naturality i)
    change f.app V.unop (Y.presheaf.map i a) =
      X.presheaf.map ((TopologicalSpace.Opens.map f.base).map i.unop).op
        (f.app U.unop a) at hn
    change (nativeDifferentialSheafDerivation X K
      (schemeDifferentialPullbackConstants f K k)).d
        (f.app V.unop (Y.presheaf.map i a)) =
      (nativeDifferentialModuleSheaf X K (schemeDifferentialPullbackConstants f K k)).val.map
        ((TopologicalSpace.Opens.map f.base).map i.unop).op
        ((nativeDifferentialSheafDerivation X K
          (schemeDifferentialPullbackConstants f K k)).d (f.app U.unop a))
    rw [hn]
    exact PresheafOfModules.Derivation.d_map _ _ _
  d_app {U} a := by
    have hc := congrArg (fun j => j a) (schemeDifferentialConstantsSquare f K k U.unop)
    change f.app U.unop ((schemeConstantPresheafMap Y K k).app U a) =
      (schemeConstantPresheafMap X K (schemeDifferentialPullbackConstants f K k)).app
        (.op (f ⁻¹ᵁ U.unop)) a at hc
    change (nativeDifferentialSheafDerivation X K
      (schemeDifferentialPullbackConstants f K k)).d
        (f.app U.unop ((schemeConstantPresheafMap Y K k).app U a)) = 0
    rw [hc]
    exact PresheafOfModules.Derivation'.d_app
      (nativeDifferentialSheafDerivation X K (schemeDifferentialPullbackConstants f K k))
      (X := .op (f ⁻¹ᵁ U.unop)) a

def nativeDifferentialPushforwardMap :
    nativeDifferentialModuleSheaf Y K k ⟶
      (Scheme.Modules.pushforward f).obj
        (nativeDifferentialModuleSheaf X K (schemeDifferentialPullbackConstants f K k)) :=
  (nativeDifferentialSheafHomEquiv Y K k _).symm
    (nativeDifferentialPushforwardDerivation f K k)

theorem nativeDifferentialPushforwardMap_d (U : Y.Opens) (a : Γ(Y, U)) :
    (nativeDifferentialPushforwardMap f K k).app U
      ((nativeDifferentialSheafDerivation Y K k).d (X := .op U) a) =
        (nativeDifferentialSheafDerivation X K
          (schemeDifferentialPullbackConstants f K k)).d
            (X := .op (f ⁻¹ᵁ U)) (f.app U a) := by
  have h := (nativeDifferentialSheafHomEquiv Y K k
    ((Scheme.Modules.pushforward f).obj
      (nativeDifferentialModuleSheaf X K (schemeDifferentialPullbackConstants f K k)))).apply_symm_apply
    (nativeDifferentialPushforwardDerivation f K k)
  rw [nativeDifferentialSheafHomEquiv_eq_postcomp] at h
  exact PresheafOfModules.Derivation.congr_d h a

theorem nativeDifferentialPushforwardMap_unique
    (g : nativeDifferentialModuleSheaf Y K k ⟶
      (Scheme.Modules.pushforward f).obj
        (nativeDifferentialModuleSheaf X K (schemeDifferentialPullbackConstants f K k)))
    (h : ∀ (U : Y.Opens) (a : Γ(Y, U)),
      g.app U ((nativeDifferentialSheafDerivation Y K k).d (X := .op U) a) =
        (nativeDifferentialSheafDerivation X K
          (schemeDifferentialPullbackConstants f K k)).d
            (X := .op (f ⁻¹ᵁ U)) (f.app U a)) :
    g = nativeDifferentialPushforwardMap f K k := by
  apply (nativeDifferentialSheafHomEquiv Y K k _).injective
  rw [nativeDifferentialSheafHomEquiv_eq_postcomp,
    nativeDifferentialSheafHomEquiv_eq_postcomp]
  ext U a
  exact (h U.unop a).trans (nativeDifferentialPushforwardMap_d f K k U.unop a).symm

end Ladic
