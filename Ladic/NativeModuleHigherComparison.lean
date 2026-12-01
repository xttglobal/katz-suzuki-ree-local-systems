/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeModuleCohomologyComparison
public import Mathlib.Algebra.FiveLemma

/-! The native-to-abelian represented Ext comparison is bijective in every
degree, by injective acyclicity and exact sequences. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

theorem nativeRepresentableCohomologyComparison_postcomp (U : Opens X)
    {M N : SheafOfModules.{u} R} {a b c : ℕ}
    (α : Ext.{u} ((nativeFreeRepresentableFunctor X R).obj U) M a)
    (β : Ext.{u} M N b) (h : a + b = c) :
    nativeRepresentableCohomologyComparison X R U N c (α.comp β h) =
      (nativeRepresentableCohomologyComparison X R U M a α).comp
        (β.mapExactFunctor (SheafOfModules.toSheaf R)) h := by
  change (Ext.mk₀ (nativeRepresentableIntegerMap X R U)).comp
    ((α.comp β h).mapExactFunctor (SheafOfModules.toSheaf R)) (zero_add c) = _
  rw [Ext.mapExactFunctor_comp]
  exact (Ext.comp_assoc _ _ _ (zero_add a) h (by simpa using h)).symm

theorem nativeRepresentableCohomologyComparison_bijective (U : Opens X)
    (M : SheafOfModules.{u} R) (i : ℕ) :
    Function.Bijective (nativeRepresentableCohomologyComparison X R U M i) := by
  induction i generalizing M with
  | zero => exact nativeRepresentableCohomologyComparison_zero_bijective X R U M
  | succ i hi =>
    let I : InjectivePresentation M := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    let F := SheafOfModules.toSheaf R
    let A := (nativeFreeRepresentableFunctor X R).obj U
    let B := (freeAbelianRepresentableFunctor (Opens.grothendieckTopology X)).obj U
    letI : Injective S.X₂ := I.injective
    letI : Subsingleton (Ext.{u} A S.X₂ (i + 1)) := Ext.subsingleton_of_injective A S.X₂ i
    letI : Subsingleton (Ext.{u} B (S.map F).X₂ (i + 1)) :=
      topologicalFlasque_HPrime_succ_subsingleton X (F.obj S.X₂) i U
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
      ((Ext.mk₀ S.g).postcomp A (add_zero i))
      (hS.extClass.postcomp A rfl)
      ((Ext.mk₀ (F.map S.g)).postcomp B (add_zero i))
      ((hS.map_of_exact F).extClass.postcomp B rfl)
      (nativeRepresentableCohomologyComparison X R U S.X₂ i)
      (nativeRepresentableCohomologyComparison X R U S.X₃ i)
      (nativeRepresentableCohomologyComparison X R U S.X₁ (i + 1))
      (by
        ext x
        change (nativeRepresentableCohomologyComparison X R U S.X₂ i x).comp
          (Ext.mk₀ (F.map S.g)) (add_zero i) = _
        rw [← Ext.mapExactFunctor_mk₀]
        exact (nativeRepresentableCohomologyComparison_postcomp X R U x (Ext.mk₀ S.g) _).symm)
      (by
        ext x
        change (nativeRepresentableCohomologyComparison X R U S.X₃ i x).comp
          (hS.map_of_exact F).extClass rfl = _
        rw [← Ext.mapExactFunctor_extClass]
        exact (nativeRepresentableCohomologyComparison_postcomp X R U x hS.extClass _).symm)
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' A hS i (i + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' B (hS.map_of_exact F) i (i + 1) rfl))
      (hi _).surjective (hi _)
      (fun x => Ext.covariant_sequence_exact₁ A hS x (by subsingleton) rfl)
      (fun x => Ext.covariant_sequence_exact₁ B (hS.map_of_exact F) x (by subsingleton) rfl)

def nativeRepresentableCohomologyAddEquiv (U : Opens X)
    (M : SheafOfModules.{u} R) (i : ℕ) :
    Ext.{u} ((nativeFreeRepresentableFunctor X R).obj U) M i ≃+
      Sheaf.H'.{u} ((SheafOfModules.toSheaf R).obj M) i U :=
  AddEquiv.ofBijective (nativeRepresentableCohomologyComparison X R U M i)
    (nativeRepresentableCohomologyComparison_bijective X R U M i)

end Ladic
