/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyDeckEigen

/-! Geometric-point base change for the unprojected finite cover implies
the character comparison used for the original Ree Fourier family. -/
noncomputable section
namespace Katz.CoverCharacter
open CategoryTheory AlgebraicGeometry Ladic Ree Ree.FourierGrossStalk
open Katz.GaussChartSpecialization
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
  [FiniteDimensional ℚ_[ℓ] E]

/-- Geometric-point base change in degree one for the pushforward of the
unit along a finite étale cover. Its single comparison is natural for
automorphisms of the finite cover and for automorphisms of the geometric
point. Deligne, SGA 4 XVII, Thm. 5.2.6 and Prop. 5.2.8 (torsion);
Bhatt–Scholze, *The pro-étale topology for schemes*, Lemmas 6.7.5 and
6.7.10 (completed coefficients), followed by inversion of ℓ. This predicate
records the comparison for the specified coefficient implementation. -/
structure FiniteCoverCompactBaseChange : Prop where
  compare :
    ∀ {K F R : Type} [Field K] [IsAlgClosed K] [NeZero (ℓ : K)]
      [Field F] [NeZero (ℓ : F)] [CommRing R] [Algebra F R] [Algebra.FiniteType F R]
      {X Xplus : Scheme} (j : X ⟶ Xplus) [IsOpenImmersion j] (p : Xplus ⟶ Spec (.of R))
      (c : ProetaleCompactification p) (U : X.ProEt) [IsFinite U.hom] [Etale U.hom]
      (b : Spec (.of K) ⟶ Spec (.of R)) {W P : Scheme}
      (u : W ⟶ U.left) (j₀ : W ⟶ P) [IsOpenImmersion j₀]
      (p₀ : P ⟶ Spec (.of K)) [IsProper p₀],
      IsPullback u (j₀ ≫ p₀) (U.hom ≫ j ≫ p) b →
      let M := coveringModule (coefficientRing X E) U
      let T := coverFibreFunctor E j p c b 1
      let H := coefficientModuleLiftFunctor X E ⋙ largeCoefficientOpenExtension E j ⋙
        relativeCompactificationCohomologyFunctor E p c 1
      ∃ e : T.obj M ≃ₗ[E] CompactHOne E j₀,
        (∀ (d : Aut U) (a : CompactPairAut j₀),
          a.affine.hom ≫ u = u ≫ d.inv.left → a.affine.hom ≫ j₀ ≫ p₀ = j₀ ≫ p₀ →
          ∀ x, e (T.map (coveringAut (coefficientRing X E) U d).hom x) = compactHOneAction E a (e x)) ∧
        (∀ (σ : Spec (.of K) ≅ Spec (.of K)) (hb : σ.hom ≫ b = b) (a : CompactPairAut j₀),
          a.affine.hom ≫ u = u → a.proper.hom ≫ p₀ = p₀ ≫ σ.hom →
          ∀ x, e (((Suzuki.pointSectionsAction E b σ.hom hb).app (H.obj M)) x) =
            compactHOneAction E a (e x))

theorem openCoverCharacterBaseChange (bc : FiniteCoverCompactBaseChange ℓ E) :
    OpenCoverCharacterBaseChange ℓ E where
  compare := by
    letI : CharZero E := Algebra.charZero_of_charZero ℚ_[ℓ] E
    intro K F R _ _ _ _ _ _ _ _ X Xplus j _ p c U _ _ deck χ hs b W P u j₀ _ p₀ _
      cart r t ur ut br bt
    obtain ⟨e, maps, descent⟩ := bc.compare (F := F) j p c U b u j₀ p₀ cart
    let T := coverFibreFunctor E j p c b 1
    let H := coefficientModuleLiftFunctor X E ⋙ largeCoefficientOpenExtension E j ⋙
      relativeCompactificationCohomologyFunctor E p c 1
    let M := coveringModule (coefficientRing X E) U
    let D := coveringGroupAction (coefficientRing X E) U deck
    have hr (x : T.obj M) : e (T.map (D sign).hom x) = compactHOneAction E r (e x) :=
      maps (deck sign) r ur br x
    have ht (x : T.obj M) : e (T.map (D cubic).hom x) = compactHOneAction E t (e x) :=
      maps (deck cubic) t ut bt x
    constructor
    · intro x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [← ht, ← hr, ← hr, ← ht]
      let d := (Functor.mapAut M T).comp D
      have h : d sign * d cubic = d cubic * d sign := by rw [← map_mul, ← map_mul, mul_comm]
      exact congrArg e (ConcreteCategory.congr_hom (congrArg Iso.hom h) y)
    · refine ⟨selectedEquiv j p c b deck χ j₀ r t e hs hr ht, ?_⟩
      intro σ hb a hu hp x
      let m := characterSheafι deck χ
      let η := Suzuki.pointSectionsAction E b σ.hom hb
      change e (T.map m (η.app (H.obj (characterSheaf deck χ)) x)) =
        compactHOneAction E a (e (T.map m x))
      have natural := ConcreteCategory.congr_hom (η.naturality (H.map m)).symm x
      exact (congrArg e natural).trans (descent σ hb a hu hp (T.map m x))

end Katz.CoverCharacter
