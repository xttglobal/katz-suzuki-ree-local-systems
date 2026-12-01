/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianCompactReflection
import ReeGaussianCharacterCoordinates

/-! Scalars on a single compact Gaussian sheet. The deck generator
acts by its chosen cubic eigenvalue, and the reflection acts by negation. -/
noncomputable section
namespace Ree.LaurentTower
open AlgebraicGeometry CategoryTheory Ladic Ladic.GaussianProper Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Identity and contravariant composition on compactly supported cohomology.
The affine maps are determined by the proper maps, since the boundary
inclusion is a monomorphism. -/
def CompactPullbackFunctoriality (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E] : Prop :=
  ∀ {U P : Scheme} (j : U ⟶ P) [IsOpenImmersion j],
    (∀ a : CompactPairAut j, a.proper.hom = 𝟙 P → ∀ x, compactHOneAction E a x = x) ∧
    (∀ a b c : CompactPairAut j, a.proper.hom ≫ b.proper.hom = c.proper.hom →
      ∀ x, compactHOneAction E c x = compactHOneAction E a (compactHOneAction E b x))

variable {k : Type} [Field k] [CharP k 3] [IsAlgClosed k]
  (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
local notation "j" => affineInclusion (K := k)
local notation "gen" => (Multiplicative.ofAdd (1 : ZMod 3))

/-- Identity and composition on the Gaussian sheet automorphisms (reflection and the three cubic translations). -/
structure GaussianDeckPullbackLaws : Prop where
  identity : ∀ x : CompactHOne E j, compactHOneAction E (reeGaussianCompactPair false 1) x = x
  compose : ∀ (r s t : Bool) (a b c : Multiplicative (ZMod 3)),
    (reeGaussianCompactPair (k := k) r a).proper.hom ≫ (reeGaussianCompactPair s b).proper.hom =
      (reeGaussianCompactPair t c).proper.hom →
    ∀ x : CompactHOne E j, compactHOneAction E (reeGaussianCompactPair t c) x =
      compactHOneAction E (reeGaussianCompactPair r a) (compactHOneAction E (reeGaussianCompactPair s b) x)

theorem GaussianDeckPullbackLaws.of_global (laws : CompactPullbackFunctoriality E) :
    GaussianDeckPullbackLaws (k := k) E where
  identity := (laws j).1 _ cubicDeck_one
  compose := fun _ _ _ _ _ _ h => (laws j).2 _ _ _ h

abbrev gaussianGenerator := compactHOneAction E (reeGaussianCompactPair (k := k) false gen)

theorem gaussianCompact_cubic (laws : GaussianDeckPullbackLaws (k := k) E)
    (ψ : E) (x : CompactHOne E j) (hx : gaussianGenerator E x = ψ • x) (d : ZMod 3) :
    compactHOneAction E (reeGaussianCompactPair false (Multiplicative.ofAdd d)) x =
      ψ ^ d.val • x := by
  have cases₃ : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases₃ d with rfl | rfl | rfl
  · change compactHOneAction E (reeGaussianCompactPair false 1) x = ψ ^ 0 • x
    rw [pow_zero, one_smul]
    exact laws.identity x
  · change gaussianGenerator E x = ψ ^ 1 • x
    simpa only [pow_one] using hx
  · have h₂ := laws.compose false false false gen gen (gen * gen) (cubicDeck_mul gen gen) x
    change compactHOneAction E (reeGaussianCompactPair false (gen * gen)) x = ψ ^ 2 • x
    change _ = gaussianGenerator E (gaussianGenerator E x) at h₂
    rw [h₂, hx, map_smul, hx, smul_smul, pow_two]

theorem gaussianCompact_scalar (laws : GaussianDeckPullbackLaws (k := k) E)
    (negative : ∀ z : CompactHOne E j, compactHOneAction E (reeGaussianCompactPair true 1) z = -z)
    (ψ : E) (x : CompactHOne E j) (hx : gaussianGenerator E x = ψ • x) (s : Bool) (d : ZMod 3) :
    compactHOneAction E (reeGaussianCompactPair s (Multiplicative.ofAdd d)) x =
      ψ ^ d.val • GaussianCharacter.reflect s x := by
  cases s
  · exact gaussianCompact_cubic E laws ψ x hx d
  · let c := reeGaussianCompactPair (k := k) false (Multiplicative.ofAdd d)
    have comp : (reeGaussianCompactPair (k := k) true 1).proper.hom ≫ c.proper.hom =
        (reeGaussianCompactPair (k := k) true (Multiplicative.ofAdd d)).proper.hom := by
      change (reflection ≫ cubicDeck (1 : Multiplicative (ZMod 3))) ≫ cubicDeck _ = _
      rw [cubicDeck_one, Category.comp_id]
      rfl
    rw [laws.compose true false true 1 (Multiplicative.ofAdd d) (Multiplicative.ofAdd d) comp, negative, gaussianCompact_cubic E laws ψ x hx]
    exact (smul_neg _ _).symm

end Ree.LaurentTower
