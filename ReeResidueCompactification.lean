/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometryCharts
import Ladic.QuadraticASProperSmooth
import Ladic.QuadraticASProperSpecialFiberOpen
import Ladic.QuadraticASProperInfinityPoint
import Ladic.QuadraticASProperIdealCartier

/-! The compactification of the finite union of Ree chart reductions. -/

noncomputable section
namespace Ree.LaurentTower

open AlgebraicGeometry Scheme CategoryTheory CategoryTheory.Limits Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 210000
set_option synthInstance.maxHeartbeats 50000

abbrev ReeGaussianLabels (n : ℕ) :=
  Option (((FiniteConstants n)ˣ × FiniteConstants n) × Bool)

variable (n : ℕ) (k : Type) [Field k] [CharP k 3]
local notation "B" => Ladic.QuadraticASCurveAlgebra k
abbrev ReeChartResidueProduct := (i : ChartLabels n) → ReeChartResidue n k i
local notation "R" => ReeChartResidueProduct n k

/-- Flatten the exact product of chart algebras into the Gaussian components. -/
def reeResiduesGaussian : R ≃+* (ReeGaussianLabels n → B) := by
  let f (i : ReeGaussianLabels n) : R →+* B :=
    match i with
    | none => (originResidueGaussianEquiv k).toRingHom.comp (Pi.evalRingHom _ none)
    | some (i, false) => (RingHom.fst B B).comp (Pi.evalRingHom _ (some i))
    | some (i, true) => (RingHom.snd B B).comp (Pi.evalRingHom _ (some i))
  let g (i : ChartLabels n) : (ReeGaussianLabels n → B) →+* ReeChartResidue n k i :=
    match i with
    | none => (originResidueGaussianEquiv k).symm.toRingHom.comp (Pi.evalRingHom _ none)
    | some i => (Pi.evalRingHom (fun _ => B) (some (i, false))).prod
      (Pi.evalRingHom (fun _ => B) (some (i, true)))
  refine
    { RingHom.pi f with
      invFun := RingHom.pi g
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    funext i
    cases i with
    | none =>
      change (originResidueGaussianEquiv k).symm ((originResidueGaussianEquiv k) (x none)) = x none
      exact (originResidueGaussianEquiv k).symm_apply_apply (x none)
    | some i => rfl
  · intro x
    funext i
    obtain _ | ⟨i, b⟩ := i
    · change (originResidueGaussianEquiv k) ((originResidueGaussianEquiv k).symm (x none)) = x none
      exact (originResidueGaussianEquiv k).apply_symm_apply (x none)
    · cases b <;> rfl

abbrev reeResidueComponents (_ : ReeGaussianLabels n) : Scheme :=
  Ladic.GaussianProper.curve (K := k)

abbrev reeResidueProper : Scheme := ∐ reeResidueComponents n k

def reeResidueAffineUnion :
    (∐ fun _ : ReeGaussianLabels n => Ladic.GaussianProper.affine (K := k)) ≅ Spec (.of R) := by
  let e := (reeResiduesGaussian n k).trans (RingEquiv.piCongrRight
    (fun _ : ReeGaussianLabels n => (Ladic.GaussianProper.asAffineEquiv (K := k)).toRingEquiv))
  exact asIso (sigmaSpec (fun _ : ReeGaussianLabels n =>
    CommRingCat.of (Ladic.GaussianProper.AffineAlgebra k))) ≪≫
      Scheme.Spec.mapIso e.toCommRingCatIso.op

private def gaussianToResidue (i : ReeGaussianLabels n) :
    Ladic.GaussianProper.affine (K := k) ⟶ reeResidueProper n k :=
  Ladic.GaussianProper.affineInclusion (K := k) ≫ Sigma.ι (reeResidueComponents n k) i

def reeResidueOpen : Spec (.of R) ⟶ reeResidueProper n k :=
  (reeResidueAffineUnion n k).inv ≫ Sigma.desc (gaussianToResidue n k)

instance reeResidueOpen_open : IsOpenImmersion (reeResidueOpen n k) := by
  unfold reeResidueOpen
  letI (i : ReeGaussianLabels n) : IsOpenImmersion (gaussianToResidue n k i) := by
    unfold gaussianToResidue
    infer_instance
  letI : IsOpenImmersion (Sigma.desc (gaussianToResidue n k)) := by
    apply isOpenImmersion_sigmaDesc
    intro i j h
    refine Set.disjoint_iff_forall_ne.mpr ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ he
    exact h (by
      simpa only [Sigma.mk.injEq] using congrArg Sigma.fst
        ((sigmaι_eq_iff (reeResidueComponents n k) i j
          (Ladic.GaussianProper.affineInclusion (K := k) x)
          (Ladic.GaussianProper.affineInclusion (K := k) y)).mp he))
  infer_instance

def reeResidueStructure : reeResidueProper n k ⟶ Spec (.of k) :=
  Sigma.desc fun _ => Ladic.GaussianProper.structureMap

theorem reeResidueAffineUnion_ι (i : ReeGaussianLabels n) :
    Sigma.ι (fun _ : ReeGaussianLabels n => Ladic.GaussianProper.affine (K := k)) i ≫
      (reeResidueAffineUnion n k).hom ≫ reeResidueOpen n k =
    Ladic.GaussianProper.affineInclusion ≫ Sigma.ι (reeResidueComponents n k) i := by
  simp only [reeResidueOpen, Iso.hom_inv_id_assoc, Sigma.ι_desc, gaussianToResidue]

/-- Each component's affine chart is dense in the product model. -/
theorem reeResidueOpen_dense : DenseRange (reeResidueOpen n k) := by
  intro y
  obtain ⟨⟨i, z⟩, rfl⟩ := (sigmaMk (reeResidueComponents n k)).surjective y
  rw [sigmaMk_mk]
  have hz := Ladic.GaussianProper.affineInclusion_denseRange (K := k) z
  apply (Sigma.ι (reeResidueComponents n k) i).continuous.closure_preimage_subset _
  apply closure_mono _ hz
  rintro _ ⟨x, rfl⟩
  let f : ReeGaussianLabels n → Scheme := fun _ => Ladic.GaussianProper.affine (K := k)
  use (reeResidueAffineUnion n k).hom (Sigma.ι f i x)
  change ((reeResidueAffineUnion n k).hom ≫ reeResidueOpen n k) (Sigma.ι f i x) = _
  simp only [reeResidueOpen, Category.assoc, Iso.hom_inv_id_assoc]
  change (Sigma.ι f i ≫ Sigma.desc (gaussianToResidue n k)) x = _
  rw [Sigma.ι_desc]
  change (Ladic.GaussianProper.affineInclusion (K := k) ≫ Sigma.ι (reeResidueComponents n k) i) x = _
  exact Scheme.Hom.comp_apply _ _ _

instance reeResidueStructure_smooth : Smooth (reeResidueStructure n k) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth)
    (sigmaOpenCover (reeResidueComponents n k))]
  intro i
  change Smooth (Sigma.ι (reeResidueComponents n k) i ≫ reeResidueStructure n k)
  rw [reeResidueStructure, Sigma.ι_desc]
  infer_instance

/-- The base point of each Gaussian chart is the same residue field point. -/
theorem reeResidueOpen_structure :
    reeResidueOpen n k ≫ reeResidueStructure n k = Spec.map (CommRingCat.ofHom
      (RingHom.pi fun i : ChartLabels n =>
        (algebraMap k[X] (ReeChartResidue n k i)).comp Polynomial.C)) := by
  apply (cancel_epi (reeResidueAffineUnion n k).hom).mp
  simp only [reeResidueOpen, Category.assoc, Iso.hom_inv_id_assoc]
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_desc_assoc, gaussianToResidue, Category.assoc, reeResidueStructure,
    Sigma.ι_desc, Ladic.GaussianProper.affineInclusion_structure]
  simp only [reeResidueAffineUnion, Iso.trans_hom, asIso_hom, Category.assoc]
  let C₀ : ReeGaussianLabels n → CommRingCat := fun _ =>
    CommRingCat.of (Ladic.GaussianProper.AffineAlgebra k)
  let f := (reeResiduesGaussian n k).trans (RingEquiv.piCongrRight
    (fun _ : ReeGaussianLabels n => (Ladic.GaussianProper.asAffineEquiv (K := k)).toRingEquiv))
  change Spec.map _ = Sigma.ι (fun i => Spec (C₀ i)) i ≫ sigmaSpec C₀ ≫
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ _
  rw [ι_sigmaSpec_assoc, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of
    (Ladic.GaussianProper.AffineAlgebra k) => Spec.map f)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change algebraMap k (Ladic.GaussianProper.AffineAlgebra k) x =
    (Ladic.GaussianProper.asAffineEquiv (K := k))
      ((reeResiduesGaussian n k) (fun j => algebraMap k[X] (ReeChartResidue n k j) (C x)) i)
  rw [← (Ladic.GaussianProper.asAffineEquiv (K := k)).commutes x]
  congr 1
  obtain _ | ⟨p, b⟩ := i
  · change algebraMap k B x = (originResidueGaussianEquiv k) (algebraMap k (OriginResidue k) x)
    exact ((originResidueGaussianEquiv k).commutes x).symm
  · cases b <;> rfl

/-- Origin plus both sheets at each nonzero critical centre. -/
theorem reeGaussianLabels_card : Fintype.card (ReeGaussianLabels n) = 2 * D n - 1 := by
  classical
  simp only [ReeGaussianLabels, Fintype.card_option, Fintype.card_prod,
    Fintype.card_units, finiteConstants_card, Fintype.card_bool, D_sub_one]
  rw [mul_comm (q n - 1) (q n)]
  omega

end Ree.LaurentTower
