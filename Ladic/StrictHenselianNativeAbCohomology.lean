/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SplitCoverAbEvaluation
import Ladic.StrictHenselianSplitCover
import Ladic.SepClosedCoefficientEvaluation
import Ladic.ProetaleSheafCohomologySections

/-! Positive-degree pro-etale cohomology on a strictly henselian local
affine scheme vanishes for every original abelian sheaf. The proof uses
splitting of weakly etale covers, exact terminal evaluation, and the
Ext/right-derived-sections comparison. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u

private theorem nativeAbEvaluation_preservesEpimorphisms_of_eq
    (R : Type u) [CommRing R] (U V : (Spec (.of R)).ProEt) (hUV : U = V)
    (hU : ((sheafSections (ProEt.topology (Spec (.of R))) Ab.{u+1}).obj
      (op U)).PreservesEpimorphisms) :
    ((sheafSections (ProEt.topology (Spec (.of R))) Ab.{u+1}).obj
      (op V)).PreservesEpimorphisms := by
  subst V
  exact hU

theorem splitWeaklyEtaleNativeAbSections_preservesHomology
    (R : Type u) [CommRing R] (hR : HasSplitWeaklyEtaleCovers R) :
    ((sheafSections (ProEt.topology (Spec (.of R))) Ab.{u+1}).obj
      (op (ProEt.mk (𝟙 (Spec (.of R)))))).PreservesHomology := by
  let A : IndEtaleAlgebra R := ⟨CommAlgCat.of R R, etale_isIndEtale R R⟩
  let E := (sheafSections (ProEt.topology (Spec (.of R))) Ab.{u+1}).obj
    (op (ProEt.mk (𝟙 (Spec (.of R)))))
  have hA : ((sheafSections (ProEt.topology (Spec (.of R))) Ab.{u+1}).obj
      (op ((indEtaleAlgebraSpec R).obj (.op A)))).PreservesEpimorphisms :=
    splitCoverAbEvaluation_preservesEpimorphisms R A hR
  letI : E.PreservesEpimorphisms := nativeAbEvaluation_preservesEpimorphisms_of_eq R
    ((indEtaleAlgebraSpec R).obj (.op A)) (ProEt.mk (𝟙 (Spec (.of R))))
    (indEtaleAlgebraSpec_self R) hA
  letI : E.Additive := ⟨by intros; rfl⟩
  letI : PreservesLimits E := preservesLimits_of_natIso
    (sheafSectionsNatIsoEvaluation (ProEt.topology (Spec (.of R))) Ab.{u+1}).symm
  exact Functor.preservesHomology_of_preservesEpis_and_kernels E

theorem strictHenselianNativeAbCohomology_succ_subsingleton
    (R : Type u) [CommRing R] [StrictHenselianLocalRing R]
    (M : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}) (n : ℕ) :
    Subsingleton (Sheaf.H.{u+1,u+1} M (n+1)) := by
  let E := (sheafSections (ProEt.topology (Spec (.of R))) Ab.{u+1}).obj
    (op (ProEt.mk (𝟙 (Spec (.of R)))))
  letI : E.Additive := ⟨by intros; rfl⟩
  letI : E.PreservesHomology := splitWeaklyEtaleNativeAbSections_preservesHomology R
    (strictHenselianLocal_splitCovers R)
  let I := injectiveResolution M
  have hz := (I.cocomplex_exactAt_succ n).isZero_homology
  have hE : IsZero ((E.rightDerived (n+1)).obj M) :=
    (E.map_isZero hz).of_iso
      (I.isoRightDerivedObj E (n+1) ≪≫ (exactFunctorHomologyIso E (n+1)).app I.cocomplex)
  have hM : IsZero ((Sheaf.functorH.{u+1,u+1}
      (ProEt.topology (Spec (.of R))) (n+1)).obj M) :=
    hE.of_iso (proetaleSheafCohomologySectionsObjIso (Spec (.of R)) M (n+1))
  exact AddCommGrpCat.isZero_iff_subsingleton.mp hM

theorem sepClosedNativeAbCohomology_succ_subsingleton
    (K : Type u) [Field K] [IsSepClosed K]
    (M : Sheaf (ProEt.topology (Spec (.of K))) Ab.{u+1}) (n : ℕ) :
    Subsingleton (Sheaf.H.{u+1,u+1} M (n+1)) := by
  letI : StrictHenselianLocalRing K := sepClosed_strictHenselianLocal K
  exact strictHenselianNativeAbCohomology_succ_subsingleton K M n

end Ladic
