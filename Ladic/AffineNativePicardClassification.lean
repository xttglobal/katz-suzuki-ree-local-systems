/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleH1ZariskiLineClassification
public import Ladic.GmTorsorZariskiAffineComparison
public import Mathlib.RingTheory.PicardGroup

/-! Geometric lines on Spec R are classified by Mathlib's ring Picard group,
using the tilde functor and effective algebraization. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

variable (R : Type u) [CommRing R]

/-- Every geometric line on the affine scheme comes from a unique element
of the ring Picard group under the tilde functor. -/
theorem nativeAffineLine_existsUnique_picard
    (M : (Spec (.of R)).Modules) (q : M.LocalGeneratorsData.{u})
    (hq : q.IsLocallyFreeData) (hI : ∀ i, (q.generators i).I = PUnit.{u+1}) :
    ∃! p : CommRing.Pic R,
      Nonempty (tilde (R := CommRingCat.of R) (ModuleCat.of R p) ≅ M) := by
  let X := Spec (CommRingCat.of R)
  obtain ⟨x, ⟨e⟩⟩ := proetaleH1ZariskiLine_exists_class X M q hq hI
  let A := affineGmTorsorGeometricAlgebraization R
    (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X) x)
  let p := CommRing.Pic.mk R A.algebraicModule
  let ep : tilde (R := CommRingCat.of R) (ModuleCat.of R p) ≅ M :=
    (tilde.functor (CommRingCat.of R)).mapIso
      (CommRing.Pic.mk.linearEquiv R A.algebraicModule).toModuleIso ≪≫
        A.zariskiIso.symm ≪≫ e
  refine ⟨p, ⟨ep⟩, ?_⟩
  rintro p' ⟨ep'⟩
  exact CommRing.Pic.ext_iff.mpr
    ⟨((tilde.fullyFaithfulFunctor (R := CommRingCat.of R)).preimageIso
      (ep' ≪≫ ep.symm)).toLinearEquiv⟩

/-- The original Picard classes are distinguished by their geometric lines. -/
theorem picard_eq_iff_tilde_isomorphic (p q : CommRing.Pic R) :
    p = q ↔ Nonempty (tilde (R := CommRingCat.of R) (ModuleCat.of R p) ≅
      tilde (R := CommRingCat.of R) (ModuleCat.of R q)) := by
  constructor
  · rintro rfl
    exact ⟨Iso.refl _⟩
  · rintro ⟨e⟩
    exact CommRing.Pic.ext_iff.mpr
      ⟨((tilde.fullyFaithfulFunctor (R := CommRingCat.of R)).preimageIso e).toLinearEquiv⟩

end Ladic
