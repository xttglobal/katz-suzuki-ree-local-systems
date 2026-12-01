/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeMarkedFrobeniusCoordinates
import ReeMarkedWeilTorsor

/-! The q-semilinear action on the free Ree cover and its pullback along
the branch-normalized Kummer parameter. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (hn : 1 ≤ n)

include hn in
private theorem freeFrobenius_preserves (x : (reeFreeSourceOpen n).toScheme) :
    (originalEquationQFrobeniusCurve n).hom x.val ∈ reeFreeSourceOpen n := by
  let d := originalQuotientQFrobeniusCurve n
  let t := originalOrbitTameBranch hn
  let y := reeQuotientCurve n x.val
  have p := originalOrbitTameBranch_profile hn
  have hy : y ∉ reeFixedImageSet n := x.property
  rw [reeFixedImageSet_eq_differential_branch, p.2] at hy
  have eq : reeQuotientCurve n ((originalEquationQFrobeniusCurve n).hom x.val) = d.hom y :=
    congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f x.val) (originalQuotientQFrobeniusCurve_cover n)
  change reeQuotientCurve n _ ∉ reeFixedImageSet n
  rw [eq, reeFixedImageSet_eq_differential_branch, p.2]
  intro h
  rcases h with h | h
  · exact hy (Or.inl (d.hom.isOpenEmbedding.injective (h.trans (originalQuotientQFrobeniusCurve_wild n).symm)))
  · exact hy (Or.inr (d.hom.isOpenEmbedding.injective (h.trans (originalQuotientQFrobeniusCurve_tame n t p.1 p.2).symm)))

def markedFreeFrobenius : (reeFreeSourceOpen n).toScheme ⟶ (reeFreeSourceOpen n).toScheme :=
  IsOpenImmersion.lift (reeFreeSourceOpen n).ι
    ((reeFreeSourceOpen n).ι ≫ (originalEquationQFrobeniusCurve n).hom) (by
      rintro _ ⟨x,rfl⟩
      exact ⟨⟨_,freeFrobenius_preserves hn x⟩,rfl⟩)

@[reassoc] theorem markedFreeFrobenius_fac :
    markedFreeFrobenius hn ≫ (reeFreeSourceOpen n).ι =
      (reeFreeSourceOpen n).ι ≫ (originalEquationQFrobeniusCurve n).hom :=
  IsOpenImmersion.lift_fac _ _ _

theorem markedFreeFrobenius_deck (g : ReeMatrixGroup n) :
    reeFreeActionHom n g ≫ markedFreeFrobenius hn = markedFreeFrobenius hn ≫ reeFreeActionHom n g := by
  apply (cancel_mono (reeFreeSourceOpen n).ι).mp
  simp only [Category.assoc, markedFreeFrobenius_fac, reeFreeActionHom_fac,
    reeFreeActionHom_fac_assoc, markedFreeFrobenius_fac_assoc, originalEquationQFrobeniusCurve_commutes]

def markedFreeBaseFrobenius : (reeFreeBaseOpen n).toScheme ≅ (reeFreeBaseOpen n).toScheme :=
  originalOrbitBranchGmIso hn ≪≫ markedGmFrobenius n ≪≫ (originalOrbitBranchGmIso hn).symm

private theorem markedFreeFrobenius_branchCover :
    markedFreeFrobenius hn ≫ originalOrbitBranchMarkedCover hn =
      originalOrbitBranchMarkedCover hn ≫ (markedGmFrobenius n).hom := by
  letI : IsOpenImmersion (baseStandardGmImmersion n) :=
    inferInstanceAs (IsOpenImmersion ((baseOverlapGmIso n).inv ≫ baseOverlapImmersion n))
  apply (cancel_mono (baseStandardGmImmersion n)).mp
  rw [Category.assoc, Category.assoc, markedGmImmersion_frobenius, originalOrbitBranchMarkedCover_full]
  change markedFreeFrobenius hn ≫ (reeFreeSourceOpen n).ι ≫ originalOrbitNormalizedProperCover hn =
    originalOrbitBranchMarkedCover hn ≫ baseStandardGmImmersion n ≫ (originalOrbitCoefficientQFrobeniusCurve n).hom
  rw [markedFreeFrobenius_fac_assoc, ← Category.assoc (originalOrbitBranchMarkedCover hn),
    originalOrbitBranchMarkedCover_qFrobenius_proper]

theorem markedFreeFrobenius_cover :
    markedFreeFrobenius hn ≫ reeFreeCover n = reeFreeCover n ≫ (markedFreeBaseFrobenius hn).hom := by
  apply (cancel_mono (originalOrbitBranchGmIso hn).hom).mp
  change (markedFreeFrobenius hn ≫ reeFreeCover n) ≫ _ =
    (reeFreeCover n ≫ (originalOrbitBranchGmIso hn).hom ≫ (markedGmFrobenius n).hom ≫
       (originalOrbitBranchGmIso hn).inv) ≫ (originalOrbitBranchGmIso hn).hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (markedFreeFrobenius_branchCover hn).trans (Category.assoc _ _ _)

theorem markedKummerFrobenius_square :
    (markedGmFrobenius n).hom ≫ reeMarkedKummerToFree hn =
      reeMarkedKummerToFree hn ≫ (markedFreeBaseFrobenius hn).hom := by
  change (markedGmFrobenius n).hom ≫ (fourierDegreeEParameterMap _ n ≫ (originalOrbitBranchGmIso hn).inv) =
    (fourierDegreeEParameterMap _ n ≫ (originalOrbitBranchGmIso hn).inv) ≫
      ((originalOrbitBranchGmIso hn).hom ≫ (markedGmFrobenius n).hom ≫ (originalOrbitBranchGmIso hn).inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, show (markedGmFrobenius n).hom ≫ fourierDegreeEParameterMap _ n =
    _ from markedGmFrobenius_power n (e n), Category.assoc]
  rfl

abbrev markedKummerTorsor := (finiteEtaleBaseChange (reeMarkedKummerToFree hn)).obj (reeFreeFiniteEtaleObject n)

def markedKummerDeck : ReeMatrixGroup n →* Aut (markedKummerTorsor hn) :=
  ((finiteEtaleBaseChange (reeMarkedKummerToFree hn)).mapAut _).comp (reeFreeFiniteEtaleDeckAction n)

def markedKummerFrobenius : (markedKummerTorsor hn).left ⟶ (markedKummerTorsor hn).left :=
  pullback.lift (pullback.fst (reeFreeCover n) (reeMarkedKummerToFree hn) ≫ markedFreeFrobenius hn)
    (pullback.snd _ _ ≫ (markedGmFrobenius n).hom) (by
      change (pullback.fst (reeFreeCover n) (reeMarkedKummerToFree hn) ≫ markedFreeFrobenius hn) ≫ reeFreeCover n =
        (pullback.snd (reeFreeCover n) (reeMarkedKummerToFree hn) ≫ _) ≫ reeMarkedKummerToFree hn
      simp only [Category.assoc, markedFreeFrobenius_cover, markedKummerFrobenius_square]
      rw [pullback.condition_assoc])

theorem markedKummerFrobenius_cover :
    markedKummerFrobenius hn ≫ (markedKummerTorsor hn).hom =
      (markedKummerTorsor hn).hom ≫ (markedGmFrobenius n).hom := pullback.lift_snd _ _ _

theorem markedKummerFrobenius_deck (g : ReeMatrixGroup n) :
    (markedKummerDeck hn g).hom.hom.left ≫ markedKummerFrobenius hn =
      markedKummerFrobenius hn ≫ (markedKummerDeck hn g).hom.hom.left := by
  change pullback.lift (pullback.fst _ _ ≫ reeFreeActionHom n g) (pullback.snd _ _) _ ≫
      pullback.lift (pullback.fst _ _ ≫ markedFreeFrobenius hn) (pullback.snd _ _ ≫ _) _ =
    pullback.lift (pullback.fst _ _ ≫ markedFreeFrobenius hn) (pullback.snd _ _ ≫ _) _ ≫
      pullback.lift (pullback.fst _ _ ≫ reeFreeActionHom n g) (pullback.snd _ _) _
  apply pullback.hom_ext <;> simp [markedFreeFrobenius_deck]

end Ree.RationalEquationField
