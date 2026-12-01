/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeGeometricPicard
public import Ladic.AdditiveTorsionTateEquiv

/-! Tensor powers and torsion in the geometric Picard group, and its
canonical Tate-system comparison with H¹(Gₘ). -/

@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

def nativeGeometricLineTensorPower (X : Scheme.{u}) (M : NativeGeometricLine X) (n : ℕ) :
    NativeGeometricLine X :=
  ⟨moduleLineTensorPower X.sheaf M.val n, by
    obtain ⟨q, hq, hI⟩ := M.property
    letI := hq
    exact nativeTensorPower_exists_rankOneLocalGenerators X M.val q hI n⟩

/-- Integer multiples in the quotient are represented by iterated sheaf
tensor powers, not by a redefined cohomological tensor operation. -/
theorem nativeGeometricPicardMk_tensorPower (X : Scheme.{u})
    (M : NativeGeometricLine X) (n : ℕ) :
    nativeGeometricPicardMk X (nativeGeometricLineTensorPower X M n) =
      n • nativeGeometricPicardMk X M := by
  induction n with
  | zero => rw [zero_nsmul]; rfl
  | succ n ih =>
      change nativeGeometricPicardMk X
        (nativeGeometricLineTensor X (nativeGeometricLineTensorPower X M n) M) = _
      rw [nativeGeometricPicardMk_tensor, ih, succ_nsmul]

/-- Picard torsion is exactly triviality of the tensor power. -/
theorem nativeGeometricPicard_torsion_iff (X : Scheme.{u})
    (M : NativeGeometricLine X) (n : ℕ) :
    n • nativeGeometricPicardMk X M = 0 ↔
      Nonempty (moduleLineTensorPower X.sheaf M.val n ≅
        SheafOfModules.unit X.ringCatSheaf) := by
  rw [← nativeGeometricPicardMk_tensorPower]
  exact nativeGeometricPicardMk_eq_iff X
    (nativeGeometricLineTensorPower X M n) (nativeGeometricLineUnit X)

/-- The Tate system of structural H¹ is the Tate system of geometric line
isomorphism classes, on every scheme. -/
def proetaleHOneGeometricPicardTateEquiv (X : Scheme.{u}) (ℓ : ℕ) :
    additiveTorsionTate (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) ℓ ≃+
      additiveTorsionTate (NativeGeometricPicard X) ℓ :=
  additiveTorsionTateEquiv (proetaleHOneGeometricPicardAddEquiv X) ℓ

end Ladic
