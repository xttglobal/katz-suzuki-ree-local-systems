/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeResidueCompactification
import Ladic.QuadraticASProperCubicDeck

/-! Compact-pair actions on the disjoint union of all Gaussian
reductions. Each component uses the proper Gaussian deck maps. -/

noncomputable section
namespace Ree.LaurentTower
open AlgebraicGeometry Scheme CategoryTheory CategoryTheory.Limits Ladic.GaussianProper Polynomial
open Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {k : Type} [Field k] [CharP k 3]
local notation "U" => affine (K := k)
local notation "P" => curve (K := k)
local notation "j" => affineInclusion (K := k)

private def gaussianCubicPair (d : Multiplicative (ZMod 3)) : CompactPairAut j := by
  let g : P ≅ P := ⟨cubicDeck d, cubicDeck d⁻¹, by rw [cubicDeck_mul, mul_inv_cancel, cubicDeck_one],
    by rw [cubicDeck_mul, inv_mul_cancel, cubicDeck_one]⟩
  have square (x : Multiplicative (ZMod 3)) : affineCubicDeck (K := k) x ≫ j =
      j ≫ cubicDeck x := (affineInclusion_cubicDeck x).symm
  let f : U ≅ U := by
    refine ⟨affineCubicDeck d, affineCubicDeck d⁻¹, ?_, ?_⟩
    · apply (cancel_mono j).mp
      rw [Category.assoc, square, ← Category.assoc, square,
        Category.assoc, cubicDeck_mul, mul_inv_cancel, cubicDeck_one, Category.comp_id,
        Category.id_comp]
    · apply (cancel_mono j).mp
      rw [Category.assoc, square, ← Category.assoc, square,
        Category.assoc, cubicDeck_mul, inv_mul_cancel, cubicDeck_one, Category.comp_id,
        Category.id_comp]
  exact ⟨f, g, square d⟩

private def gaussianReflectionPair : CompactPairAut j := by
  let g : P ≅ P := ⟨reflection, reflection, reflection_square, reflection_square⟩
  have ha : affineReflection (K := k) ≫ affineReflection = 𝟙 _ := by
    apply (cancel_mono j).mp
    rw [Category.assoc, ← affineInclusion_reflection, ← Category.assoc,
      ← affineInclusion_reflection, Category.assoc, reflection_square, Category.comp_id,
      Category.id_comp]
  let f : U ≅ U := ⟨affineReflection, affineReflection, ha, ha⟩
  exact ⟨f, g, affineInclusion_reflection.symm⟩

private def composePairs {V X : Scheme} {i : V ⟶ X} (a b : CompactPairAut i) :
    CompactPairAut i :=
  ⟨a.affine ≪≫ b.affine, a.proper ≪≫ b.proper, by
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, b.square, ← Category.assoc, a.square, Category.assoc]⟩

/-- A Gaussian sheet's coordinate reflection and cubic translation act on
the affine open and its proper completion. -/
def reeGaussianCompactPair (sign : Bool) (d : Multiplicative (ZMod 3)) : CompactPairAut j :=
  if sign then composePairs (gaussianReflectionPair (k := k)) (gaussianCubicPair d)
  else gaussianCubicPair d

section Union
variable {ι : Type} (X : Scheme)
variable (perm : Equiv.Perm ι) (a : ι → (X ≅ X))

private def componentCoproductIso : (∐ fun _ : ι => X) ≅ ∐ fun _ : ι => X := by
  let C := fun _ : ι => X
  let iota : ι → (X ⟶ ∐ C) := fun i => Sigma.ι C i
  refine
    { hom := Sigma.desc (fun i => (a i).hom ≫ Sigma.ι C (perm i))
      inv := Sigma.desc (fun i => (a (perm.symm i)).inv ≫ Sigma.ι C (perm.symm i))
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply Sigma.hom_ext
    intro i
    simp only [Category.assoc, Sigma.ι_desc_assoc, Equiv.symm_apply_apply, Sigma.ι_desc,
      Iso.hom_inv_id_assoc, Category.comp_id]
    exact congrArg iota (perm.symm_apply_apply i)
  · apply Sigma.hom_ext
    intro i
    simp only [Category.assoc, Sigma.ι_desc_assoc, Equiv.apply_symm_apply, Sigma.ι_desc,
      Iso.inv_hom_id_assoc, Category.comp_id]
    exact congrArg iota (perm.apply_symm_apply i)

private theorem componentCoproductIso_ι (i : ι) :
    Sigma.ι (fun _ : ι => X) i ≫ (componentCoproductIso X perm a).hom =
      (a i).hom ≫ Sigma.ι (fun _ : ι => X) (perm i) := Sigma.ι_desc _ _

end Union

/-- The residual actions on the compact pair, for an arbitrary
permutation of its Gaussian components and the specified local signs and
translations. -/
def reeResidueCompactPair (n : ℕ) (perm : Equiv.Perm (ReeGaussianLabels n))
    (sign : ReeGaussianLabels n → Bool) (d : ReeGaussianLabels n → Multiplicative (ZMod 3)) :
    CompactPairAut (reeResidueOpen n k) := by
  let c (i : ReeGaussianLabels n) : CompactPairAut j := reeGaussianCompactPair (sign i) (d i)
  let e := reeResidueAffineUnion n k
  let f := componentCoproductIso U perm (fun i => (c i).affine)
  let g := componentCoproductIso P perm (fun i => (c i).proper)
  refine ⟨e.symm ≪≫ f ≪≫ e, g, ?_⟩
  apply (cancel_epi e.hom).mp
  have diagram (i : ReeGaussianLabels n) := reeResidueAffineUnion_ι n k i
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  apply Sigma.hom_ext
  intro i
  change Sigma.ι (fun _ : ReeGaussianLabels n => U) i ≫ f.hom ≫ e.hom ≫ reeResidueOpen n k =
    Sigma.ι (fun _ : ReeGaussianLabels n => U) i ≫ e.hom ≫ reeResidueOpen n k ≫ g.hom
  rw [← Category.assoc (Sigma.ι _ i) f.hom, componentCoproductIso_ι,
    Category.assoc, diagram (perm i), ← Category.assoc, (c i).square]
  have di : Sigma.ι (fun _ : ReeGaussianLabels n => U) i ≫ (e.hom ≫ reeResidueOpen n k) =
      j ≫ Sigma.ι (reeResidueComponents n k) i := diagram i
  have di' := congrArg (fun h => h ≫ g.hom) di
  calc
    _ = (j ≫ Sigma.ι (reeResidueComponents n k) i) ≫ g.hom := by
      change (j ≫ (c i).proper.hom) ≫ Sigma.ι (fun _ : ReeGaussianLabels n => P) (perm i) =
        (j ≫ Sigma.ι (fun _ : ReeGaussianLabels n => P) i) ≫ g.hom
      rw [Category.assoc, Category.assoc, componentCoproductIso_ι]
    _ = _ := by simpa only [Category.assoc] using di'.symm

/-- The affine map of the coproduct action on the component inclusion,
followed by the identification with the residue spectrum. -/
theorem reeResidueCompactPair_affine_ι (n : ℕ)
    (perm : Equiv.Perm (ReeGaussianLabels n)) (sign : ReeGaussianLabels n → Bool)
    (d : ReeGaussianLabels n → Multiplicative (ZMod 3)) (i : ReeGaussianLabels n) :
    Sigma.ι (fun _ : ReeGaussianLabels n => U) i ≫ (reeResidueAffineUnion n k).hom ≫
      (reeResidueCompactPair (k := k) n perm sign d).affine.hom =
    (reeGaussianCompactPair (k := k) (sign i) (d i)).affine.hom ≫
      Sigma.ι (fun _ : ReeGaussianLabels n => U) (perm i) ≫ (reeResidueAffineUnion n k).hom := by
  let e := reeResidueAffineUnion n k
  let f := componentCoproductIso U perm
    (fun i => (reeGaussianCompactPair (k := k) (sign i) (d i)).affine)
  change Sigma.ι _ i ≫ e.hom ≫ e.inv ≫ f.hom ≫ e.hom = _
  simp only [Iso.hom_inv_id_assoc]
  rw [← Category.assoc (Sigma.ι _ i) f.hom, componentCoproductIso_ι, Category.assoc]

/-- The proper map of the same coproduct action on each component inclusion. -/
theorem reeResidueCompactPair_proper_ι (n : ℕ)
    (perm : Equiv.Perm (ReeGaussianLabels n)) (sign : ReeGaussianLabels n → Bool)
    (d : ReeGaussianLabels n → Multiplicative (ZMod 3)) (i : ReeGaussianLabels n) :
    Sigma.ι (reeResidueComponents n k) i ≫
      (reeResidueCompactPair (k := k) n perm sign d).proper.hom =
    (reeGaussianCompactPair (k := k) (sign i) (d i)).proper.hom ≫
      Sigma.ι (reeResidueComponents n k) (perm i) :=
  componentCoproductIso_ι P perm
    (fun i => (reeGaussianCompactPair (k := k) (sign i) (d i)).proper) i

/-- The ring map underlying the affine part of the proper Gaussian action. -/
def reeGaussianCompactRingAction (sign : Bool) (d : Multiplicative (ZMod 3)) :
    AffineAlgebra k →+* AffineAlgebra k :=
  if sign then (Ladic.quadraticKummerDeckEquiv (Polynomial.X ^ 3 - Polynomial.X : k[X]) (-1)).toRingHom.comp
    (affineCubicDeckRing d).toRingHom
  else (affineCubicDeckRing d).toRingHom

theorem reeGaussianCompactPair_affine (sign : Bool) (d : Multiplicative (ZMod 3)) :
    (reeGaussianCompactPair (k := k) sign d).affine.hom =
      Spec.map (CommRingCat.ofHom (reeGaussianCompactRingAction (k := k) sign d)) := by
  cases sign
  · rfl
  · change affineReflection (K := k) ≫ affineCubicDeck d = _
    rw [affineReflection, affineCubicDeck, ← Spec.map_comp]
    rfl

end Ree.LaurentTower
