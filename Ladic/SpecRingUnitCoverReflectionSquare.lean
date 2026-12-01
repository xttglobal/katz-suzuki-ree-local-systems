/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeUnitCoverReflectionSquare

/-! Ring equations construct the entire Scheme reflection square. This
producer has no sheaf or coefficient type in its result; unit covariance is
supplied by the separately checked Scheme-level theorem. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeSpecRingComposite (f : T →+* R) (g : R →+* S) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (g.comp f)) := by
  rw [← Spec.map_comp]
  rfl

def specRingUnitCoverReflectionSquare (e : R ≃+* S)
    (q : T →+* R) (r : T →+* S) (h : e.toRingHom.comp q = r)
    (a : R →+* R) (b : S →+* S)
    (ha : a.comp q = q) (hb : b.comp r = r)
    (hc : e.toRingHom.comp a = b.comp e.toRingHom) :
    NativeUnitCoverReflectionSquare.{u} where
  X := Spec (.of S)
  Y := Spec (.of R)
  Z := Spec (.of T)
  e := Scheme.Spec.mapIso e.toCommRingCatIso.op
  q := Spec.map (CommRingCat.ofHom q)
  r := Spec.map (CommRingCat.ofHom r)
  triangle := (nativeSpecRingComposite q e.toRingHom).trans
    (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h)
  a := Spec.map (CommRingCat.ofHom a)
  b := Spec.map (CommRingCat.ofHom b)
  fixedSource := (nativeSpecRingComposite q a).trans
    (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) ha)
  fixedTarget := (nativeSpecRingComposite r b).trans
    (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) hb)
  commutativity := (nativeSpecRingComposite a e.toRingHom).trans
    ((congrArg (fun f => Spec.map (CommRingCat.ofHom f)) hc).trans
      (nativeSpecRingComposite e.toRingHom b).symm)

end Ladic
