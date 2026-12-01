/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOpenModuleUnitStructuralSquare
import Ladic.IsoClutchingMatchingDiagram
import Ladic.NativeOpenUnitScalarClutchingCoordinate

/-! Matching coefficients recover the clutching unit. The module and
matching projections remain parameters, so this calculation does not
expand a concrete glued geometric line at each composition. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u

 theorem nativeOpenUnitMatchingCoefficient_injective {X : Scheme.{u}} (W : X.Opens) :
    Function.Injective (W.ι.app W) := by
  letI : IsIso (W.ι.app W) := W.ι.isIso_app W (by
    rw [Scheme.Opens.opensRange_ι])
  exact (asIso (W.ι.app W)).commRingCatIsoToRingEquiv.injective

 theorem nativeOpenUnitMatchingCoefficient {X : Scheme.{u}}
    (U V : X.Opens) (a : (Γ(X, U ⊓ V))ˣ) (M : X.Modules)
    (f : M ⟶ (Scheme.Modules.pushforward U.ι).obj
      (SheafOfModules.unit U.toScheme.ringCatSheaf))
    (g : M ⟶ (Scheme.Modules.pushforward V.ι).obj
      (SheafOfModules.unit V.toScheme.ringCatSheaf))
    (hmatch :
      (f ≫ nativeOpenModuleRestrictionMap U (U ⊓ V) inf_le_left
        (SheafOfModules.unit U.toScheme.ringCatSheaf)) ≫
          (Scheme.Modules.pushforward (U ⊓ V).ι).map
            ((Scheme.Modules.restrictUnitIso (X.homOfLE inf_le_left)) ≪≫
              nativeOpenUnitScalarAutomorphism (U ⊓ V) a ≪≫
              (Scheme.Modules.restrictUnitIso (X.homOfLE inf_le_right)).symm).hom =
      g ≫ nativeOpenModuleRestrictionMap V (U ⊓ V) inf_le_right
        (SheafOfModules.unit V.toScheme.ringCatSheaf))
    (q : Γ(M, U ⊓ V)) (r : Γ(X, U ⊓ V))
    (hU : f.app (U ⊓ V) q = U.ι.app (U ⊓ V) (1 : Γ(X, U ⊓ V)))
    (hV : g.app (U ⊓ V) q = V.ι.app (U ⊓ V) r) : r = a.val := by
  let W := U ⊓ V
  let MU := SheafOfModules.unit U.toScheme.ringCatSheaf
  let MV := SheafOfModules.unit V.toScheme.ringCatSheaf
  let τU := Scheme.Modules.restrictUnitIso (X.homOfLE (inf_le_left : W ≤ U))
  let τV := Scheme.Modules.restrictUnitIso (X.homOfLE (inf_le_right : W ≤ V))
  let A := nativeOpenUnitScalarAutomorphism W a
  let P := Scheme.Modules.pushforward W.ι
  let bU := nativeOpenModuleRestrictionMap U W inf_le_left MU
  let bV := nativeOpenModuleRestrictionMap V W inf_le_right MV
  have hSU : nativeOpenUnitStructureMap U.ι ≫ bU ≫ P.map τU.hom =
      nativeOpenUnitStructureMap W.ι := nativeOpenModuleUnitStructuralSquare U W inf_le_left
  have hsU₀ := congrArg (fun t : SheafOfModules.unit X.ringCatSheaf ⟶
      P.obj (SheafOfModules.unit W.toScheme.ringCatSheaf) =>
    (Scheme.Modules.Hom.app (X := X) t W).hom
    (1 : Γ(X, W))) hSU
  have hsU : (P.map τU.hom).app W (bU.app W (U.ι.app W 1)) = W.ι.app W 1 :=
    (congrArg (fun x => (P.map τU.hom).app W (bU.app W x))
      (nativeOpenUnitStructureMap_coefficient U.ι W 1)).symm.trans
      (hsU₀.trans (nativeOpenUnitStructureMap_coefficient W.ι W 1))
  have hSV : nativeOpenUnitStructureMap V.ι ≫ bV ≫ P.map τV.hom =
      nativeOpenUnitStructureMap W.ι := nativeOpenModuleUnitStructuralSquare V W inf_le_right
  have hsV₀ := congrArg (fun t : SheafOfModules.unit X.ringCatSheaf ⟶
      P.obj (SheafOfModules.unit W.toScheme.ringCatSheaf) =>
    (Scheme.Modules.Hom.app (X := X) t W).hom r) hSV
  have hsV : (P.map τV.hom).app W (bV.app W (V.ι.app W r)) = W.ι.app W r :=
    (congrArg (fun x => (P.map τV.hom).app W (bV.app W x))
      (nativeOpenUnitStructureMap_coefficient V.ι W r)).symm.trans
      (hsV₀.trans (nativeOpenUnitStructureMap_coefficient W.ι W r))
  have hc' : f ≫ bU ≫ P.map τU.hom ≫ P.map A.hom = g ≫ bV ≫ P.map τV.hom := by
    simpa only [Category.assoc] using
      isoClutchingMatchingDiagram P τU τV A (f ≫ bU) (g ≫ bV) hmatch
  have hq := ConcreteCategory.congr_hom (congrArg (fun t => t.app W) hc') q
  change (P.map A.hom).app W ((P.map τU.hom).app W (bU.app W (f.app W q))) =
    (P.map τV.hom).app W (bV.app W (g.app W q)) at hq
  have hleft : (P.map A.hom).app W ((P.map τU.hom).app W (bU.app W (f.app W q))) =
      (P.map A.hom).app W (W.ι.app W 1) :=
    (congrArg (fun z => (P.map A.hom).app W ((P.map τU.hom).app W (bU.app W z))) hU).trans
      (congrArg ((P.map A.hom).app W) hsU)
  have hright : (P.map τV.hom).app W (bV.app W (g.app W q)) = W.ι.app W r :=
    (congrArg (fun z => (P.map τV.hom).app W (bV.app W z)) hV).trans hsV
  have hline : (P.map A.hom).app W (W.ι.app W 1) = W.ι.app W r :=
    hleft.symm.trans (hq.trans hright)
  have hone : W.ι.app W (1 : Γ(X, W)) =
      (1 : Γ(W.toScheme, W.ι ⁻¹ᵁ W)) := (W.ι.app W).hom.map_one
  have hscalar : (P.map A.hom).app W
      (1 : Γ(W.toScheme, W.ι ⁻¹ᵁ W)) = W.ι.app W r :=
    (congrArg ((P.map A.hom).app W) hone).symm.trans hline
  have hr : r = a.val := by
    apply nativeOpenUnitMatchingCoefficient_injective W
    exact hscalar.symm.trans (nativeOpenUnitScalarAutomorphism_coefficient W a)
  exact hr

end Ladic
