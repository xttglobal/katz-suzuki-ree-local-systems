/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeResidueCompactification

/-! The residue ring automorphisms extend to the proper
compactification. The input is extension of rational maps on smooth
proper curves, applied componentwise. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The componentwise form of the extension of rational maps to proper
curves. A dense open has one connected open in each integral component,
so an affine automorphism first permutes these components and then extends
along each normal proper curve. Stacks Project, Lemma 53.2.2 (0BXZ). -/
def ExtendDisjointProperCurveAut (k : Type) [Field k] [CharP k 3] : Prop :=
  ∀ {ι : Type} [Fintype ι] (P : ι → Scheme) [∀ i, IsIntegral (P i)]
    (p : ∀ i, P i ⟶ Spec (.of k)) [∀ i, IsProper (p i)] [∀ i, Smooth (p i)]
    (f : ∀ i, P i ⟶ Ree.InfinityChart.RationalBase.base (K := k)) [∀ i, IsFinite (f i)],
    (∀ i, f i ≫ Ree.InfinityChart.RationalBase.structureMap = p i) →
    ∀ {U : Scheme} (j : U ⟶ ∐ P) [IsOpenImmersion j],
    DenseRange j →
    ∀ a : U ≅ U, a.hom ≫ j ≫ Sigma.desc p = j ≫ Sigma.desc p →
    ∃ b : (∐ P) ≅ (∐ P), a.hom ≫ j = j ≫ b.hom

variable (n : ℕ) {k : Type} [Field k] [CharP k 3]
local notation "R" => ReeChartResidueProduct n k

/-- A residual ring automorphism preserving the coefficient field lifts
to a compact pair with precisely that affine map. -/
theorem reeResidueRingAction_compactPair
    (extend : ExtendDisjointProperCurveAut k)
    (ρ : R ≃+* R)
    (hρ : ∀ x : k, ρ (fun i => algebraMap k[X] (ReeChartResidue n k i) (C x)) =
      fun i => algebraMap k[X] (ReeChartResidue n k i) (C x)) :
    ∃ a : CompactPairAut (reeResidueOpen n k),
      a.affine.hom = Spec.map (CommRingCat.ofHom ρ.toRingHom) := by
  let a := Scheme.Spec.mapIso ρ.toCommRingCatIso.op
  let P := reeResidueComponents n k
  let p (_ : ReeGaussianLabels n) : Ladic.GaussianProper.curve (K := k) ⟶ Spec (.of k) :=
    Ladic.GaussianProper.structureMap
  let f (_ : ReeGaussianLabels n) : Ladic.GaussianProper.curve (K := k) ⟶
      Ree.InfinityChart.RationalBase.base (K := k) := Ladic.GaussianProper.projection
  have h : a.hom ≫ reeResidueOpen n k ≫ Sigma.desc p = reeResidueOpen n k ≫ Sigma.desc p := by
    change Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫
      reeResidueOpen n k ≫ reeResidueStructure n k = reeResidueOpen n k ≫ reeResidueStructure n k
    rw [reeResidueOpen_structure, ← Spec.map_comp]
    apply congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of R => Spec.map f)
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact hρ
  letI (i : ReeGaussianLabels n) : IsIntegral (P i) := Ladic.GaussianProper.curve_integral
  letI (i : ReeGaussianLabels n) : IsProper (p i) := Ladic.GaussianProper.structureMap_proper
  letI (i : ReeGaussianLabels n) : Smooth (p i) := Ladic.GaussianProper.structureMap_smooth
  letI (i : ReeGaussianLabels n) : IsFinite (f i) := Ladic.GaussianProper.projection_finite
  obtain ⟨b, hb⟩ := extend P p f (fun _ => rfl) (reeResidueOpen n k) (reeResidueOpen_dense n k) a h
  exact ⟨⟨a, b, hb⟩, rfl⟩

end Ree.LaurentTower
