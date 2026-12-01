/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometryExhaustion
import ReeGaussianCompactActions

/-! Compact cohomology on a finite disjoint union, with each component's
pullback under an automorphism of the pair. The external input is
functoriality of the finite coproduct decomposition of cohomology. -/
noncomputable section
namespace Ree.LaurentTower
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def FiniteCompactCoproductCoordinates (E : Type) [Field E] [TopologicalSpace E]
    [IsTopologicalRing E] : Prop :=
  ∀ {I : Type} [Fintype I] {U P Y : Scheme} (j : U ⟶ P) [IsOpenImmersion j]
    (e : (∐ fun _ : I => U) ≅ Y) (i : Y ⟶ ∐ fun _ : I => P) [IsOpenImmersion i],
    (∀ b, Sigma.ι (fun _ : I => U) b ≫ e.hom ≫ i = j ≫ Sigma.ι (fun _ : I => P) b) →
    ∃ f : CompactHOne E i ≃ₗ[E] (I → CompactHOne E j),
      ∀ (a : CompactPairAut i) (p : Equiv.Perm I) (c : I → CompactPairAut j),
      (∀ b, Sigma.ι (fun _ : I => U) b ≫ e.hom ≫ a.affine.hom =
        (c b).affine.hom ≫ Sigma.ι (fun _ : I => U) (p b) ≫ e.hom) →
      (∀ b, Sigma.ι (fun _ : I => P) b ≫ a.proper.hom =
        (c b).proper.hom ≫ Sigma.ι (fun _ : I => P) (p b)) →
      ∀ x b, f (compactHOneAction E a x) b = compactHOneAction E (c b) (f x (p b))

variable (n : ℕ) (k : Type) [Field k] [CharP k 3]
  (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
local notation "U" => Ladic.GaussianProper.affine (K := k)
local notation "P" => Ladic.GaussianProper.curve (K := k)
local notation "j" => Ladic.GaussianProper.affineInclusion (K := k)
local notation "I" => ReeGaussianLabels n

/-- The component evaluation uses the flattening isomorphism of the
residue rings and the open immersion of every Gaussian sheet. -/
theorem reeCompactCoordinates (compare : FiniteCompactCoproductCoordinates E) :
    ∃ f : CompactHOne E (reeResidueOpen n k) ≃ₗ[E] (I → CompactHOne E j),
      ∀ (a : CompactPairAut (reeResidueOpen n k)) (p : Equiv.Perm I) (c : I → CompactPairAut j),
      (∀ b, Sigma.ι (fun _ : I => U) b ≫ (reeResidueAffineUnion n k).hom ≫ a.affine.hom =
        (c b).affine.hom ≫ Sigma.ι (fun _ : I => U) (p b) ≫ (reeResidueAffineUnion n k).hom) →
      (∀ b, Sigma.ι (fun _ : I => P) b ≫ a.proper.hom =
        (c b).proper.hom ≫ Sigma.ι (fun _ : I => P) (p b)) →
      ∀ x b, f (compactHOneAction E a x) b = compactHOneAction E (c b) (f x (p b)) :=
  compare j (reeResidueAffineUnion n k) (reeResidueOpen n k) (reeResidueAffineUnion_ι n k)

theorem reeCompactCoordinates_action (compare : FiniteCompactCoproductCoordinates E) :
    ∃ f : CompactHOne E (reeResidueOpen n k) ≃ₗ[E] (I → CompactHOne E j),
      ∀ (p : Equiv.Perm I) (s : I → Bool) (d : I → Multiplicative (ZMod 3)) x b,
        f (compactHOneAction E (reeResidueCompactPair n p s d) x) b =
          compactHOneAction E (reeGaussianCompactPair (s b) (d b)) (f x (p b)) := by
  obtain ⟨f, natural⟩ := reeCompactCoordinates n k E compare
  refine ⟨f, fun p s d => ?_⟩
  exact natural (reeResidueCompactPair n p s d) p (fun b => reeGaussianCompactPair (s b) (d b))
    (reeResidueCompactPair_affine_ι n p s d) (reeResidueCompactPair_proper_ι n p s d)

end Ree.LaurentTower
