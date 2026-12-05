/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ChartModel.ReeContraction
import AlgebraicChartReductionAction

/-! # Ree assembly: the residue charts followed by the component contractions

`P₀ = ∐_k E_k` (`reeResidueProper`), `j₀ = reeResidueOpen`, `c_k = reeComponentContraction n k`.
For a residue chart `i` and a Gaussian label `k`, the composite
`algebraicResidueInclusion j₀ i ≫ c_k` is computed:

* `gaussian_residueOpen`: the Gaussian factor `l` of `Spec R` (`R = ∏ D_i`) maps into
  `P₀` by the affine chart of `E_l`;
* `gaussian_contraction_self`, `gaussian_contraction_ne`: followed by `c_k` it is the
  affine chart (`k = l`) or the constant point at infinity (`k ≠ l`);
* `originResidue_contraction_self` (`i = k = origin`), `originResidue_contraction_ne`
  (`i = origin`, `k ≠ origin`), `criticalResidue_contraction_ne` (`i = some p`, `k` not a
  sheet of `p`): the composites used by `reduce_comm`.
-/
noncomputable section
namespace Ree.ComponentModel.Assembly
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ree.LaurentTower
  Katz.FiniteCoefficients Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (n : ℕ)

local notation "k" => LaurentTower.Constants n
local notation "B" => Ladic.QuadraticASCurveAlgebra k
local notation "R" => ReeChartResidueProduct n k

/-- The Gaussian factor `l` of `R = ∏ D_i`. -/
def gaussianFactor (l : ReeGaussianLabels n) : R →+* B :=
  (Pi.evalRingHom (fun _ : ReeGaussianLabels n => B) l).comp (reeResiduesGaussian n k).toRingHom

/-- `Spec B ⟶ Spec (AffineAlgebra)`: the identification of the Gaussian chart. -/
abbrev gaussianChartIso : Spec (CommRingCat.of B) ⟶ GaussianProper.affine (K := k) :=
  Spec.map (CommRingCat.ofHom (GaussianProper.asAffineEquiv (K := k)).symm.toAlgHom.toRingHom)

theorem gaussianFactor_union (l : ReeGaussianLabels n) :
    Spec.map (CommRingCat.ofHom (gaussianFactor n l)) =
      gaussianChartIso n ≫
        Sigma.ι (fun _ : ReeGaussianLabels n => GaussianProper.affine (K := k)) l ≫
          (reeResidueAffineUnion n k).hom := by
  simp only [reeResidueAffineUnion, Iso.trans_hom, asIso_hom]
  let C₀ : ReeGaussianLabels n → CommRingCat := fun _ =>
    CommRingCat.of (Ladic.GaussianProper.AffineAlgebra k)
  let f := (reeResiduesGaussian n k).trans (RingEquiv.piCongrRight
    (fun _ : ReeGaussianLabels n => (Ladic.GaussianProper.asAffineEquiv (K := k)).toRingEquiv))
  change _ = gaussianChartIso n ≫ Sigma.ι (fun i => Spec (C₀ i)) l ≫ sigmaSpec C₀ ≫
    Spec.map (CommRingCat.ofHom f.toRingHom)
  rw [ι_sigmaSpec_assoc, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of B => Spec.map f)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change reeResiduesGaussian n k x l = (GaussianProper.asAffineEquiv (K := k)).symm
    ((GaussianProper.asAffineEquiv (K := k)) (reeResiduesGaussian n k x l))
  rw [AlgEquiv.symm_apply_apply]

theorem gaussian_residueOpen (l : ReeGaussianLabels n) :
    Spec.map (CommRingCat.ofHom (gaussianFactor n l)) ≫ reeResidueOpen n k =
      gaussianChartIso n ≫ GaussianProper.affineInclusion ≫
        Sigma.ι (reeResidueComponents n k) l := by
  rw [gaussianFactor_union, Category.assoc, Category.assoc, reeResidueAffineUnion_ι]

open scoped Classical in
theorem gaussian_contraction_self (l : ReeGaussianLabels n) :
    Spec.map (CommRingCat.ofHom (gaussianFactor n l)) ≫ reeResidueOpen n k ≫
        reeComponentContraction n l =
      gaussianChartIso n ≫ GaussianProper.affineInclusion := by
  rw [← Category.assoc, gaussian_residueOpen, Category.assoc, Category.assoc,
    reeComponentContraction, Katz.ChartModel.ι_componentContraction_self, Category.comp_id]

open scoped Classical in
theorem gaussian_contraction_ne {l c : ReeGaussianLabels n} (h : l ≠ c) :
    Spec.map (CommRingCat.ofHom (gaussianFactor n l)) ≫ reeResidueOpen n k ≫
        reeComponentContraction n c =
      Spec.map (CommRingCat.ofHom (algebraMap k B)) ≫ gaussianInfinityPoint := by
  rw [← Category.assoc, gaussian_residueOpen, Category.assoc, Category.assoc,
    reeComponentContraction, Katz.ChartModel.ι_componentContraction_ne _ _ _ _ h,
    ← Category.assoc, Category.assoc (gaussianChartIso n)]
  have hs : GaussianProper.affineInclusion (K := k) ≫ GaussianProper.structureMap ≫
      gaussianInfinityPoint = Spec.map (CommRingCat.ofHom (algebraMap k
        (GaussianProper.AffineAlgebra k))) ≫ gaussianInfinityPoint := by
    rw [← Category.assoc, GaussianProper.affineInclusion_structure]
  erw [hs]
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change (GaussianProper.asAffineEquiv (K := k)).symm (algebraMap k _ x) = algebraMap k B x
  exact (GaussianProper.asAffineEquiv (K := k)).symm.commutes x

/-! ## The residue charts -/

local notation "j₀" => reeResidueOpen n k

/-- The origin residue algebra is the Gaussian algebra. -/
abbrev originResidueChart : Spec (CommRingCat.of (ReeChartResidue n k none)) ⟶
    Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (originResidueGaussianEquiv k).symm.toAlgHom.toRingHom)

theorem originResidue_eval :
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom (ReeChartResidue n k) none)) =
      originResidueChart n ≫ Spec.map (CommRingCat.ofHom (gaussianFactor n none)) := by
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change x none = (originResidueGaussianEquiv k).symm (originResidueGaussianEquiv k (x none))
  rw [AlgEquiv.symm_apply_apply]

theorem originResidue_contraction_self :
    algebraicResidueInclusion j₀ none ≫ reeComponentContraction n none =
      originResidueChart n ≫ gaussianChartIso n ≫ GaussianProper.affineInclusion := by
  rw [algebraicResidueInclusion, originResidue_eval, Category.assoc, Category.assoc,
    gaussian_contraction_self]

theorem originResidue_contraction_ne {c : ReeGaussianLabels n} (h : none ≠ c) :
    algebraicResidueInclusion j₀ none ≫ reeComponentContraction n c =
      Spec.map (CommRingCat.ofHom ((algebraMap k[X] (ReeChartResidue n k none)).comp Polynomial.C)) ≫
        gaussianInfinityPoint := by
  rw [algebraicResidueInclusion, originResidue_eval, Category.assoc, Category.assoc,
    gaussian_contraction_ne n h, ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change (originResidueGaussianEquiv k).symm (algebraMap k B x) =
    algebraMap k[X] (OriginResidue k) (algebraMap k k[X] x)
  rw [← IsScalarTower.algebraMap_apply]
  exact (originResidueGaussianEquiv k).symm.commutes x

theorem criticalResidue_contraction_ne (p : (FiniteConstants n)ˣ × FiniteConstants n)
    {c : ReeGaussianLabels n} (h₀ : some (p, false) ≠ c) (h₁ : some (p, true) ≠ c) :
    algebraicResidueInclusion j₀ (some p) ≫ reeComponentContraction n c =
      Spec.map (CommRingCat.ofHom ((algebraMap k[X] (ReeChartResidue n k (some p))).comp Polynomial.C)) ≫
        gaussianInfinityPoint := by
  rw [← cancel_epi (coprodSpec B B)]
  apply coprod.hom_ext
  · rw [coprodSpec_inl_assoc, coprodSpec_inl_assoc, algebraicResidueInclusion]
    simp only [Category.assoc]
    rw [← Category.assoc (Spec.map _) (Spec.map _), ← Spec.map_comp]
    have e : CommRingCat.ofHom (Pi.evalRingHom (ReeChartResidue n k) (some p)) ≫
        CommRingCat.ofHom (RingHom.fst B B) =
        CommRingCat.ofHom (gaussianFactor n (some (p, false))) := rfl
    rw [e, gaussian_contraction_ne n h₀, ← Category.assoc, ← Spec.map_comp]
    rfl
  · rw [coprodSpec_inr_assoc, coprodSpec_inr_assoc, algebraicResidueInclusion]
    simp only [Category.assoc]
    rw [← Category.assoc (Spec.map _) (Spec.map _), ← Spec.map_comp]
    have e : CommRingCat.ofHom (Pi.evalRingHom (ReeChartResidue n k) (some p)) ≫
        CommRingCat.ofHom (RingHom.snd B B) =
        CommRingCat.ofHom (gaussianFactor n (some (p, true))) := rfl
    rw [e, gaussian_contraction_ne n h₁, ← Category.assoc, ← Spec.map_comp]
    rfl

end Ree.ComponentModel.Assembly

#print axioms Ree.ComponentModel.Assembly.originResidue_contraction_self
#print axioms Ree.ComponentModel.Assembly.originResidue_contraction_ne
#print axioms Ree.ComponentModel.Assembly.criticalResidue_contraction_ne
