/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AffineH1Picard
import Ladic.NativeGeometricPicardRepresentative
import Ladic.TildeInvertibleLocallyFree

/-! The ring Picard class of an invertible module corresponds to its
tilde line, using the H1 classification. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
variable (R : Type) [CommRing R]

def nativeAffineRingPicardEquiv : Additive (CommRing.Pic R) ≃+
    NativeGeometricPicard (Spec (CommRingCat.of R)) :=
  (affineH1PicardEquiv R).symm.trans
    (proetaleHOneGeometricPicardAddEquiv (Spec (CommRingCat.of R)))

def nativeAffineInvertibleModuleLine (M : ModuleCat R) [Module.Invertible R M] :
    NativeGeometricLine (Spec (CommRingCat.of R)) :=
  ⟨tilde (R := CommRingCat.of R) M, by
    obtain ⟨q, hq, _, hI⟩ := tildeInvertible_exists_rankOneLocalGenerators
      (R := CommRingCat.of R) M
    exact ⟨q, hq, hI⟩⟩

theorem nativeAffineRingPicardEquiv_mk (M : ModuleCat R) [Module.Invertible R M] :
    nativeAffineRingPicardEquiv R (Additive.ofMul (CommRing.Pic.mk R M)) =
      nativeGeometricPicardMk (Spec (CommRingCat.of R))
        (nativeAffineInvertibleModuleLine R M) := by
  let p := Additive.ofMul (CommRing.Pic.mk R M)
  let x := (affineH1PicardEquiv R).symm p
  have hx : affineH1PicardClass R x = CommRing.Pic.mk R M :=
    congrArg Additive.toMul ((affineH1PicardEquiv R).apply_symm_apply p)
  obtain ⟨e⟩ := CommRing.Pic.mk_eq_mk_iff.mp hx
  let e' : proetaleH1ZariskiLine (Spec (CommRingCat.of R)) x ≅
      tilde (R := CommRingCat.of R) M :=
    affineH1AlgebraicModuleZariskiIso R x ≪≫
      (tilde.functor (CommRingCat.of R)).mapIso e.toModuleIso
  change nativeGeometricPicardMk _ (nativeGeometricLineOfHOne _ x) = _
  apply Quotient.sound
  refine ⟨?_⟩
  rw [nativeGeometricLineOfHOne_val]
  exact e'

end Ladic
