/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorZariskiSemilinear
public import Ladic.NativeModulePullbackFrameIso
public import Ladic.ModuleFrameTrivializationValue
public import Ladic.GmTorsorZariskiLocalNonempty

/-! The semilinear torsor map transposes to a module pullback isomorphism.
Isomorphy is checked on the inverse images of a proved Zariski
torsor-section cover. -/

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
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup Y))
  (Q : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))
  (h : P.carrier ⟶
    ((proetaleBaseChange f).sheafPushforwardContinuous (Type (u+1))
      (ProEt.topology Y) (ProEt.topology X)).obj Q.carrier)
  (hh : ∀ (U : Y.ProEtᵒᵖ) (a : (largeProetaleMultiplicativeGroup Y).obj.obj U)
    (p : P.carrier.obj.obj U), h.hom.app U (P.act a p) =
      Q.act ((proetaleGmBaseChange f).hom.app U a) (h.hom.app U p))

/-- The map is the transpose under the scheme-module adjunction. -/
def gmTorsorZariskiPullbackMap :
    (Scheme.Modules.pullback f).obj (gmTorsorZariskiModule Y P) ⟶
      gmTorsorZariskiModule X Q :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (gmTorsorZariskiSemilinearMap f P Q h hh)

theorem gmTorsorZariskiPullbackMap_adjoint :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        (gmTorsorZariskiPullbackMap f P Q h hh) =
      gmTorsorZariskiSemilinearMap f P Q h hh :=
  Equiv.apply_symm_apply _ _

theorem gmTorsorZariskiPullbackMap_over_isIso (U : Y.Opens)
    (p : P.carrier.obj.obj (op (ProEt.mk U.ι))) :
    IsIso ((gmTorsorZariskiPullbackMap f P Q h hh).over (f ⁻¹ᵁ U)) := by
  let zp := gmTorsorZariskiFrame Y P U p
  let zq := gmTorsorZariskiFrame X Q (f ⁻¹ᵁ U)
    (gmTorsorOpenPullbackPoint f P Q h U p)
  let e := (moduleFrameTrivialization Y.sheaf (gmTorsorZariskiModule Y P) U zp).symm
  let e' := (moduleFrameTrivialization X.sheaf (gmTorsorZariskiModule X Q)
    (f ⁻¹ᵁ U) zq).symm
  apply nativeModulePullback_frame_isIso f
    (gmTorsorZariskiModule Y P) (gmTorsorZariskiModule X Q) U
    (gmTorsorZariskiSemilinearMap f P Q h hh) e e'
  have hp : e.inv.val.app (op (Over.mk (𝟙 U)))
      (1 : Y.ringCatSheaf.obj.obj (op U)) = zp.val :=
    moduleFrameTrivialization_one Y.sheaf (gmTorsorZariskiModule Y P) U zp
  have hq : e'.inv.val.app (op (Over.mk (𝟙 (f ⁻¹ᵁ U))))
      (1 : X.ringCatSheaf.obj.obj (op (f ⁻¹ᵁ U))) = zq.val :=
    moduleFrameTrivialization_one X.sheaf (gmTorsorZariskiModule X Q) (f ⁻¹ᵁ U) zq
  exact (congrArg ((gmTorsorZariskiSemilinearMap f P Q h hh).val.app (op U)) hp).trans
    ((gmTorsorZariskiSemilinearMap_frame f P Q h hh U p).trans hq.symm)

theorem gmTorsorZariskiPullbackMap_isIso :
    IsIso (gmTorsorZariskiPullbackMap f P Q h hh) := by
  obtain ⟨I, U, hU, hp⟩ := gmTorsor_exists_zariski_open_sections Y P
  have hc : (Opens.grothendieckTopology Y).CoversTop U :=
    (Opens.coversTop_iff (Y : Type u) U).mpr hU
  apply module_isIso_of_coversTop (coversTop_baseChange (Opens.map f.base) hc)
    (gmTorsorZariskiPullbackMap f P Q h hh)
  intro i
  exact gmTorsorZariskiPullbackMap_over_isIso f P Q h hh (U i) (hp i).some

def gmTorsorZariskiPullbackIso :
    (Scheme.Modules.pullback f).obj (gmTorsorZariskiModule Y P) ≅
      gmTorsorZariskiModule X Q := by
  letI := gmTorsorZariskiPullbackMap_isIso f P Q h hh
  exact asIso (gmTorsorZariskiPullbackMap f P Q h hh)

end Ladic
