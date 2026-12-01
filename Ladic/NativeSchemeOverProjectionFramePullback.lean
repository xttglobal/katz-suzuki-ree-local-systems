/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricLineFramePullbackMap
import Ladic.NativeSchemeOverProjectionUnitEnd
import Ladic.NativeContinuousTorsorDirectImage
import Ladic.AbelianTorsorCoefficientHom

/-! Pullback of line frames by a scheme map over the original
projection. Its coefficient is precisely the independent scheme appLE
unit endomorphism on the inverse base opens. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {Y X : Scheme.{u}} (p : Y ⟶ X) (b : Y ⟶ Y) (hb : b ≫ p = p)

include hb in
theorem nativeFrameOverProjectionOpen (U : X.Opens) :
    p ⁻¹ᵁ U ≤ b ⁻¹ᵁ (p ⁻¹ᵁ U) := by
  intro y hy
  have h := congrArg (fun q : Y ⟶ X => q y) hb
  change p (b y) = p y at h
  change p (b y) ∈ U
  exact h.symm ▸ hy

variable (L : NativeGeometricLine Y)

def nativeSchemeOverProjectionFramePullbackMap :
    (TopCat.Sheaf.pushforward (Type u) p.base).obj
      (nativeGeometricLineFrameTorsor Y L).carrier ⟶
    (TopCat.Sheaf.pushforward (Type u) p.base).obj
      (nativeGeometricLineFrameTorsor Y (nativeGeometricLinePullback b L)).carrier where
  hom := {
    app U := ↾fun x =>
      (nativeGeometricLineFrameTorsor Y (nativeGeometricLinePullback b L)).carrier.obj.map
        (homOfLE (nativeFrameOverProjectionOpen p b hb U.unop)).op
        ((nativeGeometricLineFramePullbackMap b L).hom.app (op (p ⁻¹ᵁ U.unop)) x)
    naturality {U V} i := by
      apply ConcreteCategory.hom_ext
      intro x
      let Q := (nativeGeometricLineFrameTorsor Y (nativeGeometricLinePullback b L)).carrier
      let t := (Opens.map p.base).map i.unop
      let eU := homOfLE (nativeFrameOverProjectionOpen p b hb U.unop)
      let eV := homOfLE (nativeFrameOverProjectionOpen p b hb V.unop)
      have hn := ConcreteCategory.congr_hom
        ((nativeGeometricLineFramePullbackMap b L).hom.naturality t.op) x
      change (nativeGeometricLineFramePullbackMap b L).hom.app (op (p ⁻¹ᵁ V.unop))
          ((nativeGeometricLineFrameTorsor Y L).carrier.obj.map t.op x) =
        Q.obj.map ((Opens.map b.base).map t).op
          ((nativeGeometricLineFramePullbackMap b L).hom.app (op (p ⁻¹ᵁ U.unop)) x) at hn
      change Q.obj.map eV.op
          ((nativeGeometricLineFramePullbackMap b L).hom.app (op (p ⁻¹ᵁ V.unop))
            ((nativeGeometricLineFrameTorsor Y L).carrier.obj.map t.op x)) =
        Q.obj.map t.op (Q.obj.map eU.op
          ((nativeGeometricLineFramePullbackMap b L).hom.app (op (p ⁻¹ᵁ U.unop)) x))
      rw [hn, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
      exact congrArg (fun k => Q.obj.map k
        ((nativeGeometricLineFramePullbackMap b L).hom.app (op (p ⁻¹ᵁ U.unop)) x))
        (Subsingleton.elim _ _) }

theorem nativeSchemeOverProjectionFramePullbackMap_equivariant
    (U : X.Opensᵒᵖ)
    (a : ((TopCat.Sheaf.pushforward Ab.{u} p.base).obj
      (ringUnitsSheaf Y.sheaf)).obj.obj U)
    (x : ((TopCat.Sheaf.pushforward (Type u) p.base).obj
      (nativeGeometricLineFrameTorsor Y L).carrier).obj.obj U) :
    (nativeSchemeOverProjectionFramePullbackMap p b hb L).hom.app U
      ((nativeGeometricLineFrameTorsor Y L).act a x) =
    (nativeGeometricLineFrameTorsor Y (nativeGeometricLinePullback b L)).act
      ((nativeSchemeOverProjectionUnitEnd p b hb).hom.app U a)
      ((nativeSchemeOverProjectionFramePullbackMap p b hb L).hom.app U x) := by
  let Q := nativeGeometricLineFrameTorsor Y (nativeGeometricLinePullback b L)
  let e := (homOfLE (nativeFrameOverProjectionOpen p b hb U.unop)).op
  let t := (nativeGeometricLineFramePullbackMap b L).hom.app (op (p ⁻¹ᵁ U.unop)) x
  have hc : (ringUnitsSheaf Y.sheaf).obj.map e
      ((nativeZariskiUnitBaseChange b).hom.app (op (p ⁻¹ᵁ U.unop)) a) =
        (nativeSchemeOverProjectionUnitEnd p b hb).hom.app U a := rfl
  change Q.carrier.obj.map e
    ((nativeGeometricLineFramePullbackMap b L).hom.app (op (p ⁻¹ᵁ U.unop))
      ((nativeGeometricLineFrameTorsor Y L).act a x)) =
    Q.act ((nativeSchemeOverProjectionUnitEnd p b hb).hom.app U a)
      (Q.carrier.obj.map e t)
  exact (congrArg (Q.carrier.obj.map e)
    (nativeGeometricLineFramePullbackMap_equivariant b L _ a x)).trans
    ((Q.act_naturality e _ t).trans
      (congrArg (fun c => Q.act c (Q.carrier.obj.map e t)) hc))

def nativeSchemeOverProjectionFramePullbackCoefficientHom
    (hL : ∀ U : X.Opens, sheafSectionsSieve
      ((TopCat.Sheaf.pushforward (Type u) p.base).obj
        (nativeGeometricLineFrameTorsor Y L).carrier) U ∈ Opens.grothendieckTopology X U)
    (hbL : ∀ U : X.Opens, sheafSectionsSieve
      ((TopCat.Sheaf.pushforward (Type u) p.base).obj
        (nativeGeometricLineFrameTorsor Y (nativeGeometricLinePullback b L)).carrier) U ∈
          Opens.grothendieckTopology X U) :
    AbelianSheafTorsor.CoefficientHom (nativeSchemeOverProjectionUnitEnd p b hb)
      (nativeContinuousTorsorDirectImage p.base (ringUnitsSheaf Y.sheaf)
        (nativeGeometricLineFrameTorsor Y L) hL)
      (nativeContinuousTorsorDirectImage p.base (ringUnitsSheaf Y.sheaf)
        (nativeGeometricLineFrameTorsor Y (nativeGeometricLinePullback b L)) hbL) where
  hom := nativeSchemeOverProjectionFramePullbackMap p b hb L
  equivariant := fun {U} a x =>
    nativeSchemeOverProjectionFramePullbackMap_equivariant p b hb L U a x

end Ladic
