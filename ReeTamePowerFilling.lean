/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossTameBranch

/-! The finite-torsor form of tame Kummer filling for the affine line.
The hypothesis is phrased on the stabilizers in a finite regular model,
and the conclusion on the pointed finite étale action. -/

noncomputable section
namespace Katz
open CategoryTheory AlgebraicGeometry Ladic Polynomial Ree
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedVariables false

abbrev affineParameter (k : Type) [Field k] := Spec (.of k[X])
abbrev multiplicativeParameter (k : Type) [Field k] := Spec (.of (LaurentPolynomial k))

def affineParameterZero (k : Type) [Field k] : affineParameter k :=
  (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))) (IsLocalRing.closedPoint k)

/-- The pointed map associated to any specified morphism of schemes and
an identification of its base point. -/
def pointedPullback {X Y : Scheme} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y) (h : x ≫ f = y) :
    FiniteEtaleFundamentalGroup x →* FiniteEtaleFundamentalGroup y :=
  (Aut.autMulEquivOfIso (eqToIso (congrArg finiteEtaleGeometricFiber h))).toMonoidHom.comp
    (finiteEtaleBaseChangeFundamentalGroupMap f x)

/-- This is the usual tame form of Abhyankar's lemma and SGA 1's
finite-cover equivalence. The model is a finite map of integral curves,
regular on the source, with a chosen affine coordinate chart around
zero on the base. The finite stabilizers over zero have orders dividing
the invertible power (m). Normalize the affine power pullback in its
finite étale restriction to the punctured line. Tame ramification is
removed by the power map, so the normalization is finite étale there.
Its deck action is the pullback of the original finite action. -/
def FiniteTamePowerFilling : Prop :=
  ∀ {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω]
    {Y P : Scheme} [IsIntegral Y] [IsLocallyNoetherian Y] [IsIntegral P]
    (f : Y ⟶ P) [IsFinite f]
    (pY : Y ⟶ Spec (.of k)) (pP : P ⟶ Spec (.of k)) (overBase : f ≫ pP = pY)
    (regularY : ∀ z : Y, IsRegularLocalRing (Y.presheaf.stalk z))
    (j : affineParameter k ⟶ P) [IsOpenImmersion j]
    (jOver : j ≫ pP = Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
    (U : P.Opens) (c : U.toScheme ≅ multiplicativeParameter k)
    (hU : c.hom ≫ multiplicativeLineInclusion k ≫ j = U.ι)
    (T : FiniteEtaleOver U.toScheme)
    (model : T.left ≅ (f ⁻¹ᵁ U).toScheme) (hT : model.hom ≫ (f ∣_ U) = T.hom)
    {H : Type} [Group H] [Finite H] (properDeck : H →* Aut Y)
    (inv : ∀ h, (properDeck h).hom ≫ f = f)
    (deck : H →* Aut T)
    (deckOver : ∀ h, ((deck h).hom.left ≫ model.hom) ≫ (f ⁻¹ᵁ U).ι =
      (model.hom ≫ (f ⁻¹ᵁ U).ι) ≫ (properDeck h).hom)
    (y : Spec (.of Ω) ⟶ U.toScheme) (z : (finiteEtaleGeometricFiber y).obj T)
    (free : Function.Bijective (fun h : H => (finiteEtaleGeometricFiber y).map (deck h).hom z))
    (m : ℕ) (positive : 0 < m) (nonzero : (m : k) ≠ 0)
    (power : ∀ (p : Spec (.of k) ⟶ Y), p ≫ pY = 𝟙 _ →
      f (p (IsLocalRing.closedPoint k)) = j (affineParameterZero k) →
      ∀ h : H, p ≫ (properDeck h).hom = p → h ^ m = 1)
    (x : Spec (.of Ω) ⟶ multiplicativeParameter k)
    (hx : x ≫ laurentPowerSchemeMap k m ≫ c.inv = y),
    ∃ a : FiniteEtaleFundamentalGroup (x ≫ multiplicativeLineInclusion k) →* H,
      a.comp (finiteEtaleBaseChangeFundamentalGroupMap (multiplicativeLineInclusion k) x) =
        (torsorFiberMonodromy (finiteEtaleGeometricFiber y) T deck z free).comp
          (pointedPullback (laurentPowerSchemeMap k m ≫ c.inv) x y
            ((Category.assoc x (laurentPowerSchemeMap k m) c.inv).trans hx))

end Katz
