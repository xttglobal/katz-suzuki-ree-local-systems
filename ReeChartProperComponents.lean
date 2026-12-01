/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeResidualCompactCompatibility
import ReeProperRationalExhaustion
/-! A single signed residue chart compactifies by adding one rational
infinity on each of its sheets. Its embedding in the proper residue
curve commutes with the original evaluation on the residue product. -/
noncomputable section
namespace Ree.LaurentTower
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Ladic Ladic.GaussianProper
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 3500
variable (n : ℕ) (k : Type) [Field k] [CharP k 3]
abbrev ReeChartSheets : ChartLabels n → Type
  | none => Unit
  | some _ => Bool
instance (i : ChartLabels n) : Fintype (ReeChartSheets n i) := by
  cases i with
  | none => exact inferInstanceAs (Fintype Unit)
  | some i => exact inferInstanceAs (Fintype Bool)
def chartSheetLabel : (i : ChartLabels n) → ReeChartSheets n i → ReeGaussianLabels n
  | none,_ => none
  | some a,b => some (a,b)

private def chartResidueToSheets (i : ChartLabels n) :
    ReeChartResidue n k i ≃+* (ReeChartSheets n i → QuadraticASCurveAlgebra k) := by
  cases i with
  | none =>
    let a := (originResidueGaussianEquiv k).toRingEquiv
    exact { toFun := fun x _ => a x,invFun := fun y => a.symm (y ())
            left_inv := a.symm_apply_apply,right_inv := fun y => funext fun _ => a.apply_symm_apply _
            map_add' := fun x y => funext fun _ => a.map_add _ _,map_mul' := fun x y => funext fun _ => a.map_mul _ _ }
  | some i =>
    exact { toFun := fun x b => if (b : Bool) then x.2 else x.1,invFun := fun y => (y false,y true)
            left_inv := fun x => rfl,right_inv := fun y => funext fun b => by cases b <;> rfl
            map_add' := fun x y => funext fun b => by cases b <;> rfl
            map_mul' := fun x y => funext fun b => by cases b <;> rfl }

variable (i : ChartLabels n)
local notation "F" => fun _ : ReeChartSheets n i => affine (K := k)
local notation "Cs" => fun _ : ReeChartSheets n i => curve (K := k)
local notation "full" => fun _ : ReeGaussianLabels n => affine (K := k)
def sheetAffineIso : (∐ F) ≅ Spec (.of (ReeChartResidue n k i)) :=
  let e := (chartResidueToSheets n k i).trans (RingEquiv.piCongrRight fun _ => (asAffineEquiv (K := k)).toRingEquiv)
  asIso (sigmaSpec (fun _ : ReeChartSheets n i => CommRingCat.of (AffineAlgebra k))) ≪≫
    Scheme.Spec.mapIso e.toCommRingCatIso.op

abbrev sheetProper := ∐ Cs
def sheetProperMap : sheetProper n k i ⟶ reeResidueProper n k :=
  Sigma.desc (fun b => Sigma.ι (reeResidueComponents n k) (chartSheetLabel n i b))

def sheetOpen : Spec (.of (ReeChartResidue n k i)) ⟶ sheetProper n k i :=
  (sheetAffineIso n k i).inv ≫ Sigma.desc (fun b => affineInclusion (K := k) ≫ Sigma.ι Cs b)

theorem sheetOpen_commutes :
    sheetOpen n k i ≫ sheetProperMap n k i = 
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (ReeChartResidue n k) i)) ≫ reeResidueOpen n k := by
  apply (cancel_epi (sheetAffineIso n k i).hom).mp
  apply Sigma.hom_ext
  intro b
  simp only [sheetOpen,Category.assoc,Iso.hom_inv_id_assoc,Sigma.ι_desc_assoc,sheetProperMap,Sigma.ι_desc]
  rw [← reeResidueAffineUnion_ι n k (chartSheetLabel n i b)]
  simp only [← Category.assoc]
  apply congrArg (fun f => f ≫ reeResidueOpen n k)
  rw [reeResidueAffineUnion_ι_spec]
  let E := (chartResidueToSheets n k i).trans (RingEquiv.piCongrRight fun _ => (asAffineEquiv (K := k)).toRingEquiv)
  let R := fun _ : ReeChartSheets n i => CommRingCat.of (AffineAlgebra k)
  change _ = (Sigma.ι (fun b => Spec (R b)) b ≫ sigmaSpec R ≫ Spec.map (CommRingCat.ofHom E.toRingHom)) ≫ _
  rw [ι_sigmaSpec_assoc,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  dsimp only [E,R]
  cases i with
  | none => cases b; rfl
  | some i => cases b <;> rfl

instance : IsOpenImmersion (sheetOpen n k i) := by
  unfold sheetOpen
  let f := fun b : ReeChartSheets n i => affineInclusion (K := k) ≫ Sigma.ι Cs b
  letI : IsOpenImmersion (Sigma.desc f) := by
    apply isOpenImmersion_sigmaDesc
    intro b c h
    refine Set.disjoint_iff_forall_ne.mpr ?_
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
    have w := (sigmaι_eq_iff Cs b c (affineInclusion x) (affineInclusion y)).mp eq
    exact h (congrArg Sigma.fst w)
  change IsOpenImmersion ((sheetAffineIso n k i).inv ≫ Sigma.desc f)
  infer_instance

theorem sheetOpen_finiteBoundary : (Set.range (sheetOpen n k i))ᶜ.Finite := by
  let z := fun b : ReeChartSheets n i => Sigma.ι Cs b (infinityPoint (K := k))
  apply (Set.finite_range z).subset
  intro y hy
  obtain ⟨⟨b,s⟩,rfl⟩ := (sigmaMk Cs).surjective y
  rw [sigmaMk_mk] at hy ⊢
  by_cases inside : s ∈ Set.range (affineInclusion (K := k))
  · obtain ⟨a,rfl⟩ := inside
    exfalso
    apply hy
    refine ⟨(sheetAffineIso n k i).hom (Sigma.ι F b a),?_⟩
    change (Sigma.ι F b ≫ (sheetAffineIso n k i).hom ≫ sheetOpen n k i) a = _
    simp only [sheetOpen,Iso.hom_inv_id_assoc,Sigma.ι_desc]
    rfl
  · exact ⟨b,congrArg (Sigma.ι Cs b) (curve_eq_infinity_of_not_affine s inside).symm⟩

def sheetStructure : sheetProper n k i ⟶ Spec (.of k) :=
  Sigma.desc fun _ => structureMap

instance : IsProper (sheetStructure n k i) :=
  Katz.FiniteProperCoproduct.finiteCoproduct_proper Cs (fun _ => structureMap) (fun _ => inferInstance)

instance : Smooth (sheetStructure n k i) := by
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth) (sigmaOpenCover Cs)
  intro b
  change Smooth (Sigma.ι Cs b ≫ sheetStructure n k i)
  rw [sheetStructure,Sigma.ι_desc]
  infer_instance

theorem sheetProperMap_structure : sheetProperMap n k i ≫ reeResidueStructure n k = sheetStructure n k i := by
  apply Sigma.hom_ext
  intro b
  simp only [sheetProperMap,sheetStructure,reeResidueStructure,Sigma.ι_desc_assoc,Sigma.ι_desc]

theorem sheetOpen_structure :
    sheetOpen n k i ≫ sheetStructure n k i =
      Spec.map (CommRingCat.ofHom ((algebraMap (Polynomial k) (ReeChartResidue n k i)).comp Polynomial.C)) := by
  rw [← sheetProperMap_structure,← Category.assoc,sheetOpen_commutes,Category.assoc,reeResidueOpen_structure,← Spec.map_comp]
  rfl

end Ree.LaurentTower
