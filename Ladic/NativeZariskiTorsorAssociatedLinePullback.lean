/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeZariskiUnitCohomologyPullback
public import Ladic.TorsorAssociatedLineUniversalMap
public import Ladic.NativeModulePullbackFrameIso
public import Ladic.ModuleFrameTrivializationValue

/-! An equivariant morphism of Zariski unit torsors induces a
scheme-module pullback isomorphism of their associated lines. The map is
defined by local frames and proved invertible on the source torsor's own
proved local-section cover. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
  nativeOpensPullback_preservesFiniteLimits

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (P : AbelianSheafTorsor (ringUnitsSheaf Y.sheaf))
  (Q : AbelianSheafTorsor (ringUnitsSheaf X.sheaf))
  (h : P.carrier ⟶
    ((Opens.map f.base).sheafPushforwardContinuous (Type u)
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj Q.carrier)
  (hh : ∀ (U : Y.Opensᵒᵖ) (a : (ringUnitsSheaf Y.sheaf).obj.obj U)
    (p : P.carrier.obj.obj U), h.hom.app U (P.act a p) =
      Q.act ((nativeZariskiUnitBaseChange f).hom.app U a) (h.hom.app U p))

def nativeZariskiTorsorAssociatedLineFrameFamily :
    TorsorModuleFamily Y.sheaf P
      ((Scheme.Modules.pushforward f).obj (torsorAssociatedLine X.sheaf Q)) where
  app {U} p := (torsorAssociatedLineFrame X.sheaf Q (h.hom.app U p)).val
  naturality {U V} k p := by
    have he := congrArg Subtype.val
      (torsorAssociatedLineFrame_restrict X.sheaf Q ((Opens.map f.base).map k.unop)
        (h.hom.app U p))
    have hn : Q.carrier.obj.map ((Opens.map f.base).op.map k) (h.hom.app U p) =
        h.hom.app V (P.carrier.obj.map k p) :=
      (congrArg (fun z => z p) (h.hom.naturality k)).symm
    exact he.trans (congrArg (fun q => (torsorAssociatedLineFrame X.sheaf Q q).val) hn)
  equivariant {U} a p := by
    let a' := Units.map (f.app U.unop).hom.toMonoidHom a
    have he : h.hom.app U (P.act (Additive.ofMul a) p) =
        Q.act (Additive.ofMul a') (h.hom.app U p) := hh U (Additive.ofMul a) p
    exact (congrArg (fun q => (torsorAssociatedLineFrame X.sheaf Q q).val) he).trans
      (congrArg Subtype.val
        (torsorAssociatedLineFrame_equivariant X.sheaf Q a' (h.hom.app U p)))

def nativeZariskiTorsorAssociatedLineSemilinearMap :
    torsorAssociatedLine Y.sheaf P ⟶
      (Scheme.Modules.pushforward f).obj (torsorAssociatedLine X.sheaf Q) :=
  (nativeZariskiTorsorAssociatedLineFrameFamily f P Q h hh).hom

theorem nativeZariskiTorsorAssociatedLineSemilinearMap_frame (U : Y.Opens)
    (p : P.carrier.obj.obj (op U)) :
    (nativeZariskiTorsorAssociatedLineSemilinearMap f P Q h hh).val.app (op U)
        (torsorAssociatedLineFrame Y.sheaf P p).val =
      (torsorAssociatedLineFrame X.sheaf Q (h.hom.app (op U) p)).val := by
  let RY : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u} := Y.sheaf
  let RX : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u} := X.sheaf
  let N : SheafOfModules (frameCoefficientRing RY) :=
    (Scheme.Modules.pushforward f).obj (torsorAssociatedLine RX Q)
  let μ : TorsorModuleFamily RY P N :=
    nativeZariskiTorsorAssociatedLineFrameFamily f P Q h hh
  let zp : (torsorAssociatedLine RY P).val.obj (op U) :=
    (torsorAssociatedLineFrame RY P p).val
  let zq : N.val.obj (op U) :=
    (torsorAssociatedLineFrame RX Q (h.hom.app (op U) p)).val
  let e := torsorAssociatedLineEvaluation RY P p
  have he : e zp = 1 := e.apply_symm_apply 1
  have hv : μ.hom.val.app (op U) zp = e zp • zq := μ.hom_value p zp
  have hs : e zp • zq = zq :=
    (congrArg (fun r : RY.obj.obj (op U) => r • zq) he).trans (one_smul _ _)
  exact hv.trans hs

def nativeZariskiTorsorAssociatedLinePullbackMap :
    (Scheme.Modules.pullback f).obj (torsorAssociatedLine Y.sheaf P) ⟶
      torsorAssociatedLine X.sheaf Q :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (nativeZariskiTorsorAssociatedLineSemilinearMap f P Q h hh)

theorem nativeZariskiTorsorAssociatedLinePullbackMap_over_isIso (U : Y.Opens)
    (p : P.carrier.obj.obj (op U)) :
    IsIso ((nativeZariskiTorsorAssociatedLinePullbackMap f P Q h hh).over (f ⁻¹ᵁ U)) := by
  let zp := torsorAssociatedLineFrame Y.sheaf P p
  let zq := torsorAssociatedLineFrame X.sheaf Q (h.hom.app (op U) p)
  let e := (moduleFrameTrivialization Y.sheaf (torsorAssociatedLine Y.sheaf P) U zp).symm
  let e' := (moduleFrameTrivialization X.sheaf (torsorAssociatedLine X.sheaf Q)
    (f ⁻¹ᵁ U) zq).symm
  apply nativeModulePullback_frame_isIso f
    (torsorAssociatedLine Y.sheaf P) (torsorAssociatedLine X.sheaf Q) U
    (nativeZariskiTorsorAssociatedLineSemilinearMap f P Q h hh) e e'
  have hp : e.inv.val.app (op (Over.mk (𝟙 U)))
      (1 : Y.ringCatSheaf.obj.obj (op U)) = zp.val :=
    moduleFrameTrivialization_one Y.sheaf (torsorAssociatedLine Y.sheaf P) U zp
  have hq : e'.inv.val.app (op (Over.mk (𝟙 (f ⁻¹ᵁ U))))
      (1 : X.ringCatSheaf.obj.obj (op (f ⁻¹ᵁ U))) = zq.val :=
    moduleFrameTrivialization_one X.sheaf (torsorAssociatedLine X.sheaf Q) (f ⁻¹ᵁ U) zq
  exact (congrArg ((nativeZariskiTorsorAssociatedLineSemilinearMap f P Q h hh).val.app
    (op U)) hp).trans
    ((nativeZariskiTorsorAssociatedLineSemilinearMap_frame f P Q h hh U p).trans hq.symm)

theorem nativeZariskiTorsorAssociatedLinePullbackMap_isIso :
    IsIso (nativeZariskiTorsorAssociatedLinePullbackMap f P Q h hh) := by
  let t := torsorAssociatedLineTrivializationData Y.sheaf P
  apply module_isIso_of_coversTop (coversTop_baseChange (Opens.map f.base) t.coversTop)
    (nativeZariskiTorsorAssociatedLinePullbackMap f P Q h hh)
  intro i
  exact nativeZariskiTorsorAssociatedLinePullbackMap_over_isIso f P Q h hh i.1 i.2

def nativeZariskiTorsorAssociatedLinePullbackIso :
    (Scheme.Modules.pullback f).obj (torsorAssociatedLine Y.sheaf P) ≅
      torsorAssociatedLine X.sheaf Q := by
  letI := nativeZariskiTorsorAssociatedLinePullbackMap_isIso f P Q h hh
  exact asIso (nativeZariskiTorsorAssociatedLinePullbackMap f P Q h hh)

end Ladic
