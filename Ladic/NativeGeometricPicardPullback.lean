/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeGeometricPicardCore
public import Ladic.NativeGeometricLinePullback

/-! Pullback on the geometric Picard quotient. On every representative
this is Scheme.Modules.pullback; functoriality and tensor compatibility
are proved from module-sheaf isomorphisms. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)

def nativeGeometricLinePullback (M : NativeGeometricLine Y) : NativeGeometricLine X :=
  ⟨(Scheme.Modules.pullback f).obj M.val, by
    obtain ⟨q, hq, hI⟩ := M.property
    letI := hq
    exact nativeModulePullback_exists_rankOneLocalGenerators f M.val q hI⟩

/-- The quotient map of scheme-module inverse image. -/
def nativeGeometricPicardPullback : NativeGeometricPicard Y → NativeGeometricPicard X :=
  Quotient.map (nativeGeometricLinePullback f) (by
    intro M N h
    obtain ⟨e⟩ := h
    exact ⟨(Scheme.Modules.pullback f).mapIso e⟩)

@[simp] theorem nativeGeometricPicardPullback_mk (M : NativeGeometricLine Y) :
    nativeGeometricPicardPullback f (nativeGeometricPicardMk Y M) =
      nativeGeometricPicardMk X (nativeGeometricLinePullback f M) := rfl

theorem nativeGeometricPicardPullback_add (a b : NativeGeometricPicard Y) :
    nativeGeometricPicardPullback f (a + b) =
      nativeGeometricPicardPullback f a + nativeGeometricPicardPullback f b := by
  refine Quotient.inductionOn₂ a b fun M N => ?_
  obtain ⟨qM, hM, hMI⟩ := M.property
  obtain ⟨qN, hN, hNI⟩ := N.property
  letI := hM
  letI := hN
  exact Quotient.sound ⟨nativeModulePullbackTensorIso f M.val N.val
    (nativeRankOneModuleTrivializations Y M.val qM hMI)
    (nativeRankOneModuleTrivializations Y N.val qN hNI)⟩

@[simp] theorem nativeGeometricPicardPullback_zero :
    nativeGeometricPicardPullback f 0 = 0 :=
  Quotient.sound ⟨nativeModulePullbackUnitIso f⟩

@[simp] theorem nativeGeometricPicardPullback_id (a : NativeGeometricPicard X) :
    nativeGeometricPicardPullback (𝟙 X) a = a := by
  refine Quotient.inductionOn a fun M => ?_
  exact Quotient.sound ⟨(Scheme.Modules.pullbackId X).app M.val⟩

theorem nativeGeometricPicardPullback_comp (g : Y ⟶ Z) (a : NativeGeometricPicard Z) :
    nativeGeometricPicardPullback (f ≫ g) a =
      nativeGeometricPicardPullback f (nativeGeometricPicardPullback g a) := by
  refine Quotient.inductionOn a fun M => ?_
  exact Quotient.sound ⟨((Scheme.Modules.pullbackComp f g).app M.val).symm⟩

end Ladic
