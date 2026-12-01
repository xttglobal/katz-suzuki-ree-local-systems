/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeGeometricPicardCore
public import Ladic.KummerSheafExact
import Ladic.ProetaleH1ZariskiLineClassification
import Ladic.ProetaleH1ZariskiLineAdd
import Ladic.ProetaleH1ZariskiLineZero

/-! The geometric Picard group of a scheme, formed from isomorphism classes of
its module sheaves with singleton local bases. Addition is the sheaf tensor
product. The H¹ classification proves the group laws; it does not define the
tensor operation or the underlying quotient. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

/-- The line of a class in Mathlib's H¹. -/
@[no_expose] def nativeGeometricLineOfHOne (X : Scheme.{u})
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) :
    NativeGeometricLine X :=
  ⟨proetaleH1ZariskiLine X x, proetaleH1ZariskiLine_rankOne X x⟩

def proetaleHOneGeometricPicardClass (X : Scheme.{u})
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) :
    NativeGeometricPicard X :=
  nativeGeometricPicardMk X (nativeGeometricLineOfHOne X x)

theorem proetaleHOneGeometricPicardClass_injective (X : Scheme.{u}) :
    Function.Injective (proetaleHOneGeometricPicardClass X) := by
  intro x y h
  obtain ⟨e⟩ := Quotient.exact h
  exact proetaleH1ZariskiLine_class_eq_of_iso X x y e

theorem proetaleHOneGeometricPicardClass_surjective (X : Scheme.{u}) :
    Function.Surjective (proetaleHOneGeometricPicardClass X) := by
  intro a
  refine Quotient.inductionOn a (fun M => ?_)
  obtain ⟨q, hq, hI⟩ := M.property
  obtain ⟨x, ⟨e⟩⟩ := proetaleH1ZariskiLine_exists_class X M.val q hq hI
  exact ⟨x, Quotient.sound ⟨e⟩⟩

def proetaleHOneGeometricPicardEquiv (X : Scheme.{u}) :
    Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1 ≃ NativeGeometricPicard X :=
  Equiv.ofBijective (proetaleHOneGeometricPicardClass X)
    ⟨proetaleHOneGeometricPicardClass_injective X,
      proetaleHOneGeometricPicardClass_surjective X⟩

theorem proetaleHOneGeometricPicardClass_add (X : Scheme.{u})
    (x y : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) :
    proetaleHOneGeometricPicardClass X (x + y) =
      proetaleHOneGeometricPicardClass X x + proetaleHOneGeometricPicardClass X y :=
  Quotient.sound ⟨proetaleH1ZariskiLineAddIso X x y⟩

theorem proetaleHOneGeometricPicardClass_zero (X : Scheme.{u}) :
    proetaleHOneGeometricPicardClass X 0 = 0 :=
  Quotient.sound ⟨proetaleH1ZariskiLineZeroIso X⟩

/-- The inverse is represented by the line of the negative unique
cohomology class. Its tensor-inverse property is proved below. -/
instance nativeGeometricPicardNeg (X : Scheme.{u}) : Neg (NativeGeometricPicard X) where
  neg a := proetaleHOneGeometricPicardClass X
    (-((proetaleHOneGeometricPicardEquiv X).symm a))

theorem proetaleHOneGeometricPicardClass_neg (X : Scheme.{u})
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) :
    proetaleHOneGeometricPicardClass X (-x) = -proetaleHOneGeometricPicardClass X x := by
  change _ = proetaleHOneGeometricPicardClass X
    (-((proetaleHOneGeometricPicardEquiv X).symm
      ((proetaleHOneGeometricPicardEquiv X) x)))
  rw [Equiv.symm_apply_apply]

/-- Group laws for the tensor quotient, using the proved classification only
to establish the laws of the already-defined tensor operation. -/
instance nativeGeometricPicardAddCommGroup (X : Scheme.{u}) :
    AddCommGroup (NativeGeometricPicard X) where
  add_assoc a b c := by
    obtain ⟨x, rfl⟩ := proetaleHOneGeometricPicardClass_surjective X a
    obtain ⟨y, rfl⟩ := proetaleHOneGeometricPicardClass_surjective X b
    obtain ⟨z, rfl⟩ := proetaleHOneGeometricPicardClass_surjective X c
    simp only [← proetaleHOneGeometricPicardClass_add, add_assoc]
  zero_add a := by
    obtain ⟨x, rfl⟩ := proetaleHOneGeometricPicardClass_surjective X a
    rw [← proetaleHOneGeometricPicardClass_zero,
      ← proetaleHOneGeometricPicardClass_add, zero_add]
  add_zero a := by
    obtain ⟨x, rfl⟩ := proetaleHOneGeometricPicardClass_surjective X a
    rw [← proetaleHOneGeometricPicardClass_zero,
      ← proetaleHOneGeometricPicardClass_add, add_zero]
  add_comm a b := by
    obtain ⟨x, rfl⟩ := proetaleHOneGeometricPicardClass_surjective X a
    obtain ⟨y, rfl⟩ := proetaleHOneGeometricPicardClass_surjective X b
    rw [← proetaleHOneGeometricPicardClass_add,
      ← proetaleHOneGeometricPicardClass_add, add_comm x y]
  neg_add_cancel a := by
    obtain ⟨x, rfl⟩ := proetaleHOneGeometricPicardClass_surjective X a
    rw [← proetaleHOneGeometricPicardClass_neg,
      ← proetaleHOneGeometricPicardClass_add, neg_add_cancel,
      proetaleHOneGeometricPicardClass_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- H¹(Gₘ) is additively equivalent to the tensor Picard quotient on
every scheme, including non-affine proper curves. -/
def proetaleHOneGeometricPicardAddEquiv (X : Scheme.{u}) :
    Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1 ≃+
      NativeGeometricPicard X where
  __ := proetaleHOneGeometricPicardEquiv X
  map_add' := proetaleHOneGeometricPicardClass_add X

/-- A representative of the inverse is a line bundle. -/
def nativeGeometricLineInverse (X : Scheme.{u}) (M : NativeGeometricLine X) :
    NativeGeometricLine X :=
  nativeGeometricLineOfHOne X
    (-((proetaleHOneGeometricPicardEquiv X).symm (nativeGeometricPicardMk X M)))

/-- The inverse comes with a tensor-to-structure-sheaf isomorphism. -/
def nativeGeometricLineInverseTensorIso (X : Scheme.{u}) (M : NativeGeometricLine X) :
    moduleTensor (R := X.sheaf.obj) (nativeGeometricLineInverse X M).val M.val ≅
      SheafOfModules.unit X.ringCatSheaf :=
  Classical.choice ((nativeGeometricPicardMk_eq_iff X
    (nativeGeometricLineTensor X (nativeGeometricLineInverse X M) M)
    (nativeGeometricLineUnit X)).mp (by
      change -nativeGeometricPicardMk X M + nativeGeometricPicardMk X M = 0
      exact neg_add_cancel _))

end Ladic
