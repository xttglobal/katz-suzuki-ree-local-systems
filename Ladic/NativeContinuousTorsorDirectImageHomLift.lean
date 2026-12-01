/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeContinuousTorsorDirectImage
import Ladic.AbelianTorsorBasisCoefficientGluing

/-! When the pushed carrier is locally nonempty, any
coefficient-equivariant direct-image torsor Hom lifts to the original
torsors. Source sections on inverse base neighborhoods are refined to a
source-space basis; original local differences and native sheaf basis
extension construct the map. Thus original frame direct image can
reflect Picard class equalities. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite TopologicalSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  {F : Sheaf (Opens.grothendieckTopology X) Ab.{u}}
  (P Q : AbelianSheafTorsor F)
  (hP : ∀ U : Opens Y, sheafSectionsSieve
    ((TopCat.Sheaf.pushforward (Type u) f).obj P.carrier) U ∈ Opens.grothendieckTopology Y U)
  (hQ : ∀ U : Opens Y, sheafSectionsSieve
    ((TopCat.Sheaf.pushforward (Type u) f).obj Q.carrier) U ∈ Opens.grothendieckTopology Y U)
  (h : AbelianSheafTorsor.Hom (nativeContinuousTorsorDirectImage f F P hP)
    (nativeContinuousTorsorDirectImage f F Q hQ))

def nativeDirectImageTorsorFrameBasisIndex :=
  Σ U : Opens Y, Σ V : Opens X,
    {_p : P.carrier.obj.obj (op ((Opens.map f).obj U)) // V ≤ (Opens.map f).obj U}

def nativeDirectImageTorsorFrameBasis
    (i : nativeDirectImageTorsorFrameBasisIndex f P) : Opens X := i.2.1

include hP in
theorem nativeDirectImageTorsorFrameBasis_isBasis :
    Opens.IsBasis (Set.range (nativeDirectImageTorsorFrameBasis f P)) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro W x hx
  obtain ⟨U, _, ⟨p⟩, hxU⟩ := hP ⊤ (f x) trivial
  let V := W ⊓ (Opens.map f).obj U
  let i : nativeDirectImageTorsorFrameBasisIndex f P := ⟨U,V,⟨p,inf_le_right⟩⟩
  exact ⟨V,⟨i,rfl⟩,⟨hx,hxU⟩,inf_le_left⟩

def nativeDirectImageTorsorSourceFrame (i : nativeDirectImageTorsorFrameBasisIndex f P) :
    P.carrier.obj.obj (op (nativeDirectImageTorsorFrameBasis f P i)) :=
  P.carrier.obj.map (homOfLE i.2.2.property).op i.2.2.val

def nativeDirectImageTorsorTargetFrame (i : nativeDirectImageTorsorFrameBasisIndex f P) :
    Q.carrier.obj.obj (op (nativeDirectImageTorsorFrameBasis f P i)) :=
  Q.carrier.obj.map (homOfLE i.2.2.property).op (h.hom.hom.app (op i.1) i.2.2.val)

theorem nativeDirectImageTorsorFrames_transition
    (i j : nativeDirectImageTorsorFrameBasisIndex f P)
    (e : nativeDirectImageTorsorFrameBasis f P j ⟶ nativeDirectImageTorsorFrameBasis f P i) :
    (𝟙 F : F ⟶ F).hom.app (op (nativeDirectImageTorsorFrameBasis f P j))
      (P.difference (P.carrier.obj.map e.op (nativeDirectImageTorsorSourceFrame f P i))
        (nativeDirectImageTorsorSourceFrame f P j)) =
      Q.difference (Q.carrier.obj.map e.op (nativeDirectImageTorsorTargetFrame f P Q hP hQ h i))
        (nativeDirectImageTorsorTargetFrame f P Q hP hQ h j) := by
  let U := i.1 ⊓ j.1
  let S := (Opens.map f).obj U
  let a : U ⟶ i.1 := homOfLE inf_le_left
  let b : U ⟶ j.1 := homOfLE inf_le_right
  let aa := (Opens.map f).map a
  let bb := (Opens.map f).map b
  let pi := P.carrier.obj.map aa.op i.2.2.val
  let pj := P.carrier.obj.map bb.op j.2.2.val
  let qi := Q.carrier.obj.map aa.op (h.hom.hom.app (op i.1) i.2.2.val)
  let qj := Q.carrier.obj.map bb.op (h.hom.hom.app (op j.1) j.2.2.val)
  have hi : h.hom.hom.app (op U) pi=qi :=
    ConcreteCategory.congr_hom (h.hom.hom.naturality a.op) i.2.2.val
  have hj : h.hom.hom.app (op U) pj=qj :=
    ConcreteCategory.congr_hom (h.hom.hom.naturality b.op) j.2.2.val
  have hd : Q.difference qi qj=P.difference pi pj := by
    apply Q.difference_eq
    calc
      _ = Q.act (P.difference pi pj) (h.hom.hom.app (op U) pi) :=
        congrArg (Q.act (P.difference pi pj)) hi.symm
      _ = h.hom.hom.app (op U) (P.act (P.difference pi pj) pi) :=
        (h.equivariant (P.difference pi pj) pi).symm
      _ = h.hom.hom.app (op U) pj :=
        congrArg (h.hom.hom.app (op U)) (P.difference_act pi pj)
      _ = qj := hj
  have hv : nativeDirectImageTorsorFrameBasis f P j ≤ S := by
    intro x hx
    exact ⟨i.2.2.property (e.le hx), j.2.2.property hx⟩
  let k : nativeDirectImageTorsorFrameBasis f P j ⟶ S := homOfLE hv
  have hc (T : Sheaf (Opens.grothendieckTopology X) (Type u))
      {A B C : (Opens X)ᵒᵖ} (v : A ⟶ B) (w : B ⟶ C) (x : T.obj.obj A) :
      T.obj.map w (T.obj.map v x) = T.obj.map (v ≫ w) x := by
    have ht := ConcreteCategory.congr_hom (T.obj.map_comp v w) x
    change T.obj.map (v ≫ w) x = T.obj.map w (T.obj.map v x) at ht
    exact ht.symm
  let ei := (homOfLE i.2.2.property).op
  let ej := (homOfLE j.2.2.property).op
  have hpi : P.carrier.obj.map k.op pi =
      P.carrier.obj.map e.op (nativeDirectImageTorsorSourceFrame f P i) :=
    (hc P.carrier aa.op k.op i.2.2.val).trans
      ((congrArg (fun v => P.carrier.obj.map v i.2.2.val)
        (Subsingleton.elim (aa.op ≫ k.op) (ei ≫ e.op))).trans
          (hc P.carrier ei e.op i.2.2.val).symm)
  have hpj : P.carrier.obj.map k.op pj = nativeDirectImageTorsorSourceFrame f P j :=
    (hc P.carrier bb.op k.op j.2.2.val).trans
      (congrArg (fun v => P.carrier.obj.map v j.2.2.val)
        (Subsingleton.elim (bb.op ≫ k.op) ej))
  have hqi : Q.carrier.obj.map k.op qi =
      Q.carrier.obj.map e.op (nativeDirectImageTorsorTargetFrame f P Q hP hQ h i) :=
    (hc Q.carrier aa.op k.op (h.hom.hom.app (op i.1) i.2.2.val)).trans
      ((congrArg (fun v => Q.carrier.obj.map v (h.hom.hom.app (op i.1) i.2.2.val))
        (Subsingleton.elim (aa.op ≫ k.op) (ei ≫ e.op))).trans
          (hc Q.carrier ei e.op (h.hom.hom.app (op i.1) i.2.2.val)).symm)
  have hqj : Q.carrier.obj.map k.op qj = nativeDirectImageTorsorTargetFrame f P Q hP hQ h j :=
    (hc Q.carrier bb.op k.op (h.hom.hom.app (op j.1) j.2.2.val)).trans
      (congrArg (fun v => Q.carrier.obj.map v (h.hom.hom.app (op j.1) j.2.2.val))
        (Subsingleton.elim (bb.op ≫ k.op) ej))
  have hh : P.difference (P.carrier.obj.map k.op pi) (P.carrier.obj.map k.op pj) =
      Q.difference (Q.carrier.obj.map k.op qi) (Q.carrier.obj.map k.op qj) :=
    (P.difference_naturality k.op pi pj).symm.trans
      ((congrArg (F.obj.map k.op) hd.symm).trans (Q.difference_naturality k.op qi qj))
  change P.difference (P.carrier.obj.map e.op (nativeDirectImageTorsorSourceFrame f P i))
      (nativeDirectImageTorsorSourceFrame f P j) =
    Q.difference (Q.carrier.obj.map e.op (nativeDirectImageTorsorTargetFrame f P Q hP hQ h i))
      (nativeDirectImageTorsorTargetFrame f P Q hP hQ h j)
  exact (congrArg₂ P.difference hpi hpj).symm.trans
    (hh.trans (congrArg₂ Q.difference hqi hqj))

def nativeContinuousTorsorDirectImageHomLift : AbelianSheafTorsor.Hom P Q := by
  let a := torsorBasisCoefficientHom (nativeDirectImageTorsorFrameBasis f P)
    (nativeDirectImageTorsorFrameBasis_isBasis f P hP) (𝟙 F) P Q
    (nativeDirectImageTorsorSourceFrame f P)
    (nativeDirectImageTorsorTargetFrame f P Q hP hQ h)
    (nativeDirectImageTorsorFrames_transition f P Q hP hQ h)
  exact ⟨a.hom, fun {U} b p => a.equivariant b p⟩

end Ladic
