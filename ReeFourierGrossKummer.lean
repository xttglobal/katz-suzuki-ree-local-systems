/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossSignedMonodromy
import ReeFourierGrossScalars
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Pullback from the exact degree-e Kummer cover of the marked Gm.
The image is computed as the image of the kernel of its deck quotient.
The pointed subgroup statement is the standard connected finite étale
cover part of SGA 1, Exposé V. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic
open Representation Module
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- The archive's Kummer cover of the retained marked line, viewed over
the free-open equation quotient. -/
def reeMarkedKummerToFree {n : ℕ} (hn : 1 ≤ n) :
    actualGm n ⟶ (reeFreeBaseOpen n).toScheme :=
  fourierDegreeEParameterMap (LaurentTower.Constants n) n ≫
    (originalOrbitBranchGmIso hn).inv

instance reeMarkedKummerToFree_finite {n : ℕ} (hn : 1 ≤ n) :
    IsFinite (reeMarkedKummerToFree hn) := by
  letI := fourierDegreeEParameterMap_finite (LaurentTower.Constants n) n
  unfold reeMarkedKummerToFree
  infer_instance

instance reeMarkedKummerToFree_etale {n : ℕ} (hn : 1 ≤ n) :
    Etale (reeMarkedKummerToFree hn) := by
  letI := fourierDegreeEParameterMap_etale (LaurentTower.Constants n) n
  unfold reeMarkedKummerToFree
  infer_instance

abbrev reeFreeGroupPoint (n : ℕ) := reeFreeFiberBasePoint n (reeFreeGenericPoint n)

/-- On the pointed cover, this is the exact finite étale pullback map. -/
def reeMarkedKummerFundamentalMap {n : ℕ} (hn : 1 ≤ n)
    (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
    (hx : x ≫ reeMarkedKummerToFree hn = reeFreeGroupPoint n) :
    FiniteEtaleFundamentalGroup x →* reeFreeGeometricFundamentalGroup n :=
  (Aut.autMulEquivOfIso (eqToIso
    (congrArg finiteEtaleGeometricFiber hx))).toMonoidHom.comp
      (finiteEtaleBaseChangeFundamentalGroupMap (reeMarkedKummerToFree hn) x)

/-- The restriction to the pointed Kummer cover has the same image as
restriction to the kernel of its cyclic deck character. This is just
transport along the fundamental-group map. -/
def reeMarkedKummer_imageEquiv {n : ℕ} (hn : 1 ≤ n)
    (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
    (hx : x ≫ reeMarkedKummerToFree hn = reeFreeGroupPoint n)
    {C T V : Type*} [CommGroup C] [Field T] [AddCommGroup V] [Module T V]
    (deck : reeFreeGeometricFundamentalGroup n →* C)
    (hsub : (reeMarkedKummerFundamentalMap hn x hx).range = deck.ker)
    (ρ : Representation T (reeFreeGeometricFundamentalGroup n) V) :
    (Representation.asGroupHom (ρ.comp (reeMarkedKummerFundamentalMap hn x hx))).range ≃*
      (Representation.asGroupHom (ρ.comp deck.ker.subtype)).range := by
  let p := reeMarkedKummerFundamentalMap hn x hx
  apply MulEquiv.subgroupCongr
  ext z
  constructor
  · rintro ⟨g, hg⟩
    have hp : p g ∈ deck.ker := by
      rw [← hsub]
      exact ⟨g, rfl⟩
    exact ⟨⟨p g, hp⟩, hg⟩
  · rintro ⟨g, hg⟩
    have hg' : (g : reeFreeGeometricFundamentalGroup n) ∈ p.range := by
      rw [hsub]
      exact g.property
    obtain ⟨y, hy⟩ := hg'
    refine ⟨y, ?_⟩
    change ρ.asGroupHom (p y) = z
    rw [hy]
    exact hg

/-- The cyclic deck group of the degree-e Kummer cover. -/
abbrev reeKummerRoots (n : ℕ) := rootsOfUnity (e n) (LaurentTower.Constants n)

instance reeKummerRoots_fintype (n : ℕ) : Fintype (reeKummerRoots n) := by
  letI : NeZero (e n) := ⟨Nat.ne_of_gt (e_pos n)⟩
  exact Fintype.ofFinite _

theorem reeKummerRoots_order (n : ℕ) : Fintype.card (reeKummerRoots n) = e n := by
  letI : NeZero (e n) := ⟨Nat.ne_of_gt (e_pos n)⟩
  have he : (e n : LaurentTower.Constants n) = 1 := by
    simpa only [Nat.cast_one] using
      natCast_of_mod_three (k := LaurentTower.Constants n) (e_mod_three n)
  letI : NeZero (e n : LaurentTower.Constants n) := ⟨by rw [he]; exact one_ne_zero⟩
  rw [Fintype.card_eq_nat_card]
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity (LaurentTower.Constants n) (e n)

end Ree.RationalEquationField
