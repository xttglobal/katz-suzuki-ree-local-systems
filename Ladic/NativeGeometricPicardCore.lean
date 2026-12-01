/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeRankOneTensor

/-! The line subtype, geometric isomorphism quotient, and sheaf tensor
operation, independently of the cohomological classification. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

/-- Scheme modules with proved singleton local bases. -/
def NativeGeometricLine (X : Scheme.{u}) :=
  { M : X.Modules // ∃ q : M.LocalGeneratorsData.{u}, q.IsLocallyFreeData ∧
    ∀ i, (q.generators i).I = PUnit.{u+1} }

/-- Isomorphism of the underlying geometric module sheaves. -/
def nativeGeometricLineSetoid (X : Scheme.{u}) : Setoid (NativeGeometricLine X) where
  r M N := Nonempty (M.val ≅ N.val)
  iseqv := ⟨fun M => ⟨Iso.refl M.val⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

/-- The geometric line isomorphism quotient, independent of cohomology. -/
def NativeGeometricPicard (X : Scheme.{u}) := Quotient (nativeGeometricLineSetoid X)

def nativeGeometricPicardMk (X : Scheme.{u}) (M : NativeGeometricLine X) :
    NativeGeometricPicard X := Quotient.mk _ M

theorem nativeGeometricPicardMk_eq_iff (X : Scheme.{u}) (M N : NativeGeometricLine X) :
    nativeGeometricPicardMk X M = nativeGeometricPicardMk X N ↔ Nonempty (M.val ≅ N.val) :=
  Quotient.eq

/-- Tensor is defined on line representatives using sheafification of the
sectionwise tensor, together with its proved local rank-one bases. -/
def nativeGeometricLineTensor (X : Scheme.{u}) (M N : NativeGeometricLine X) :
    NativeGeometricLine X :=
  ⟨moduleTensor (R := X.sheaf.obj) M.val N.val, by
    obtain ⟨qM, hM, hMI⟩ := M.property
    obtain ⟨qN, hN, hNI⟩ := N.property
    letI := hM
    letI := hN
    exact nativeLine_exists_rankOneLocalGenerators X _
      (nativeTensorLineTrivializations X M.val N.val
        (nativeRankOneModuleTrivializations X M.val qM hMI)
        (nativeRankOneModuleTrivializations X N.val qN hNI))⟩

def nativeGeometricLineUnit (X : Scheme.{u}) : NativeGeometricLine X :=
  ⟨SheafOfModules.unit X.ringCatSheaf,
    nativeLine_exists_rankOneLocalGenerators X _ (nativeUnitLineTrivializations X)⟩

instance nativeGeometricPicardAdd (X : Scheme.{u}) : Add (NativeGeometricPicard X) where
  add := Quotient.map₂ (nativeGeometricLineTensor X) (by
    intro M M' hM N N' hN
    obtain ⟨eM⟩ := hM
    obtain ⟨eN⟩ := hN
    exact ⟨moduleTensorIso (R := X.sheaf.obj) eM eN⟩)

instance nativeGeometricPicardZero (X : Scheme.{u}) : Zero (NativeGeometricPicard X) :=
  ⟨nativeGeometricPicardMk X (nativeGeometricLineUnit X)⟩

@[simp] theorem nativeGeometricPicardMk_tensor (X : Scheme.{u})
    (M N : NativeGeometricLine X) :
    nativeGeometricPicardMk X (nativeGeometricLineTensor X M N) =
      nativeGeometricPicardMk X M + nativeGeometricPicardMk X N := rfl

end Ladic
