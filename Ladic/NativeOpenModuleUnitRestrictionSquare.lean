/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeBinaryOpenModuleMatching
import Ladic.NativeOpenUnitStructureComposition

/-! The original module restriction map sends the structural unit
coefficient through the smaller-open structural map. This is the unit
square required to compute the original clutching line. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable {X : Scheme.{u}} (U W : X.Opens) (h : W ≤ U)

 def nativeOpenModuleUnitRestriction_square := by
  let j := X.homOfLE h
  let P := Scheme.Modules.pushforward U.ι
  let Q := Scheme.Modules.pushforward j
  let R := Scheme.Modules.pushforward W.ι
  let T := SheafOfModules.unit U.toScheme.ringCatSheaf
  let N := (Scheme.Modules.restrictFunctor j).obj T
  let S := SheafOfModules.unit W.toScheme.ringCatSheaf
  let η : T ⟶ Q.obj N := (Scheme.Modules.restrictAdjunction j).unit.app T
  let τ : N ⟶ S := (Scheme.Modules.restrictUnitIso j).hom
  let H : Q ⋙ P ≅ R := Scheme.Modules.pushforwardComp j U.ι ≪≫
    Scheme.Modules.pushforwardCongr (X.homOfLE_ι h)
  have hn : (Q ⋙ P).map τ ≫ H.hom.app S = H.hom.app N ≫ R.map τ :=
    H.hom.naturality τ
  have h₁ := congrArg (fun t => P.map η ≫ t) hn.symm
  have h₂ : P.map η ≫ ((Q ⋙ P).map τ ≫ H.hom.app S) =
      P.map (η ≫ Q.map τ) ≫ H.hom.app S :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (fun t => t ≫ H.hom.app S) (P.map_comp η (Q.map τ)).symm)
  have hp := h₁.trans h₂
  have hc := (congrArg
    (fun t => t ≫ (Scheme.Modules.pushforwardCongr (X.homOfLE_ι h)).hom.app S)
    (nativeOpenUnitStructureMap_comp j U.ι)).trans
      (nativeOpenUnitStructureMap_congr (X.homOfLE_ι h))
  have ht := congrArg (fun t => nativeOpenUnitStructureMap U.ι ≫ t) hp
  simp only [H, P, Q, R, N, S, T, η, τ, nativeOpenUnitStructureMap,
    Adjunction.homEquiv_unit, Iso.trans_hom, NatTrans.comp_app, Functor.comp_map,
    Category.assoc] at ht hc
  exact ht.trans hc

end Ladic
