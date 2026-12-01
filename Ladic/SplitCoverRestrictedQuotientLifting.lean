/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NeighborhoodRestrictedUniversal
public import Ladic.SplitCoverQuotientNeighborhood

@[expose] public section
open CategoryTheory
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Jacobson quotient lifting remains valid for maps linear over any
smaller coefficient ring. The tested algebra is ind-etale over that
smaller ring, rather than over the split target. -/
theorem splitCover_restricted_quotient_postcomp_bijective
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (hA : HasSplitWeaklyEtaleCovers A) (J : Ideal A) (hJ : J ≤ Ideal.jacobson ⊥)
    (B : Type u) [CommRing B] [Algebra R B] (hB : IsIndEtale R B) :
    Function.Bijective (fun g : B →ₐ[R] A => (Ideal.Quotient.mkₐ R J).comp g) := by
  let H := etaleNeighborhoodColimit A (A ⧸ J)
  letI : Algebra R H := Algebra.compHom H (algebraMap R A)
  letI : IsScalarTower R A H := IsScalarTower.of_algebraMap_eq' rfl
  let e := splitCoverQuotientNeighborhoodIso A hA J hJ
  let ea := (CommAlgCat.algEquivOfIso e).restrictScalars R
  let t := AlgEquiv.arrowCongr (AlgEquiv.refl : B ≃ₐ[R] B) ea.symm
  let ev := (etaleNeighborhoodEvaluation A (A ⧸ J)).hom.restrictScalars R
  have hb := etaleNeighborhoodEvaluation_restrictScalars_bijective
    R A (A ⧸ J) B hB
  have hi : (etaleNeighborhoodEvaluation A (A ⧸ J)).hom.comp e.inv.hom =
      Ideal.Quotient.mkₐ A J := Subsingleton.elim _ _
  have ht : (fun g : B →ₐ[R] A => (Ideal.Quotient.mkₐ R J).comp g) =
      (fun g : B →ₐ[R] H => ev.comp g) ∘ t := by
    funext g
    apply AlgHom.ext
    intro b
    exact (congrArg (fun f : A →ₐ[A] A ⧸ J => f (g b)) hi).symm
  rw [ht]
  exact hb.comp t.bijective

end Ladic
