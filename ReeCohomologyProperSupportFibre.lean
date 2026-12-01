/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyCoverBaseChange
import ReeCohomologyGeometricCover
import Ladic.CoefficientOpenComposition

/-! The published proper-support stalk formula on a single compactification
implies the comparison in the original Fourier presentation. On the source the
coefficient is the ordinary direct image of the constant line on a finite étale
scheme. Both its coefficient action and geometric-point action are explicit. -/
noncomputable section
namespace Katz.CoverCharacter
open CategoryTheory AlgebraicGeometry Ladic Ree.FourierGrossStalk Katz.GaussChartSpecialization
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

variable (E : Type) [NormedField E]
abbrev compactImage {X P S : Scheme} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (i : ℕ) :=
  largeCoefficientOpenExtension E j ⋙ largeCoefficientHigherDirectImage E p i

variable (ℓ : ℕ) [Fact ℓ.Prime] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]

/-- The degree-one proper-support stalk formula for a finite étale π with its
constant coefficient. For the geometric square shown, the stalk of R¹p_*j_!π_*E
is H¹_c(W,E). Naturality uses pullback of functions under a map of the finite
cover and pullback under an automorphism of the base geometric point.

SGA 4 XVII, §§5.1–5.2, especially 5.2.6 and 5.2.8, give compactification
independence, composition, and base change for torsion coefficients.
Bhatt–Scholze, *The pro-étale topology for schemes*, Definition 6.7.6 and Lemmas
6.7.7 and 6.7.10, give the constructible adic version. Use the integral lattice
in the permutation sheaf π_*E and invert ℓ. The scalar-extended coefficient
pullback is taken at the specified algebraically closed point. -/
structure ProperSupportFibreTheorem : Prop where
  compare : ∀ {F R K : Type} [Field F] [NeZero (ℓ : F)] [CommRing R] [Algebra F R]
      [Algebra.FiniteType F R] [Field K] [IsAlgClosed K] [NeZero (ℓ : K)]
      {X P : Scheme} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of R)) [IsProper p]
      (U : X.ProEt) [IsFinite U.hom] [Etale U.hom] (b : Spec (.of K) ⟶ Spec (.of R))
      {W Q : Scheme} (u : W ⟶ U.left) (k : W ⟶ Q) [IsOpenImmersion k]
      (q : Q ⟶ Spec (.of K)) [IsProper q],
      IsPullback u (k ≫ q) (U.hom ≫ j ≫ p) b →
      let M := directImageUnit E U
      let H := compactImage E j p 1
      let T := H ⋙ Suzuki.pointSections E b
      ∃ e : T.obj M ≃ₗ[E] CompactHOne E k,
        (∀ (d : Aut U) (a : CompactPairAut k),
          a.affine.hom ≫ u = u ≫ d.inv.left → a.affine.hom ≫ k ≫ q = k ≫ q →
          ∀ z, e (T.map (geometricDeckMap E U d) z) = compactHOneAction E a (e z)) ∧
        (∀ (σ : Spec (.of K) ≅ Spec (.of K)) (h : σ.hom ≫ b = b) (a : CompactPairAut k),
          a.affine.hom ≫ u = u → a.proper.hom ≫ q = q ≫ σ.hom →
          ∀ z, e (((Suzuki.pointSectionsAction E b σ.hom h).app (H.obj M)) z) = compactHOneAction E a (e z))

section
variable {X Xplus S : Scheme} (j : X ⟶ Xplus) [IsOpenImmersion j] (p : Xplus ⟶ S)
  (c : ProetaleCompactification p) (U : X.ProEt)
local notation "old" => coefficientModuleLiftFunctor X E ⋙ largeCoefficientOpenExtension E j ⋙
    relativeCompactificationCohomologyFunctor E p c 1
local notation "new" => compactImage E (j ≫ c.inclusion) c.structureMap 1
local notation "L" => coefficientModuleLiftFunctor X E
local notation "M" => coveringModule (coefficientRing X E) U
local notation "D" => directImageUnit E U
local notation "G" => largeCoefficientHigherDirectImage E c.structureMap 1

/-- Transport the downstairs nested compactification to one open immersion in
its proper ambient and replace the covering presentation by π_*E. -/
def directCompactificationIso : (old).obj M ≅ (new).obj D :=
  (G).mapIso ((largeCoefficientOpenExtensionCompIso E j c.inclusion).app ((L).obj M)) ≪≫
    (new).mapIso (geometricCoverIso E U)

theorem directCompactification_deck (d : Aut U) :
    (old).map (coveringAut (coefficientRing X E) U d).hom ≫ (directCompactificationIso E j p c U).hom =
      (directCompactificationIso E j p c U).hom ≫ (new).map (geometricDeckMap E U d) := by
  let a := (L).map (coveringAut (coefficientRing X E) U d).hom
  let i := (largeCoefficientOpenExtensionCompIso E j c.inclusion).hom
  let e := (geometricCoverIso E U).hom
  let F := largeCoefficientOpenExtension E j ⋙ largeCoefficientOpenExtension E c.inclusion
  let J := largeCoefficientOpenExtension E (j ≫ c.inclusion)
  have nat : F.map a ≫ i.app ((L).obj M) = i.app ((L).obj M) ≫ J.map a := i.naturality a
  have deck : a ≫ e = e ≫ geometricDeckMap E U d := by
    simp only [e,geometricDeckMap,Iso.hom_inv_id_assoc,a]
  change (G).map (F.map a) ≫ (G).map (i.app _) ≫ (G).map (J.map e) =
    ((G).map (i.app _) ≫ (G).map (J.map e)) ≫ (G).map (J.map (geometricDeckMap E U d))
  simp only [← (G).map_comp,Category.assoc]
  rw [← Category.assoc,nat,Category.assoc,← J.map_comp,deck,J.map_comp]
end

theorem finiteCoverCompactBaseChange (bc : ProperSupportFibreTheorem E ℓ) : FiniteCoverCompactBaseChange ℓ E where
  compare := by
    intro K F R _ _ _ _ _ _ _ _ X Xplus j _ p c U _ _ b W P u j₀ _ p₀ _ cart
    have cart' : IsPullback u (j₀ ≫ p₀) (U.hom ≫ (j ≫ c.inclusion) ≫ c.structureMap) b := by
      simpa only [Category.assoc,c.fac] using cart
    obtain ⟨e,deck,point⟩ := bc.compare (F := F) (j ≫ c.inclusion) c.structureMap U b u j₀ p₀ cart'
    let I := directCompactificationIso E j p c U
    let S := Suzuki.pointSections E b
    let α := S.mapIso I
    let φ := α.toLinearEquiv.trans e
    refine ⟨φ,?_,?_⟩
    · intro d a hu hb z
      apply Eq.trans _ (deck d a hu hb (α.hom z))
      apply congrArg e
      have h := S.congr_map (directCompactification_deck E j p c U d)
      rw [S.map_comp,S.map_comp] at h
      exact ConcreteCategory.congr_hom h z
    · intro σ hb a hu hp z
      apply Eq.trans _ (point σ hb a hu hp (α.hom z))
      apply congrArg e
      exact ConcreteCategory.congr_hom ((Suzuki.pointSectionsAction E b σ.hom hb).naturality I.hom).symm z
end Katz.CoverCharacter
