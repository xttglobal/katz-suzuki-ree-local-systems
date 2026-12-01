/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AffinoidEtaleSite
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! Reduction of arbitrary affinoid-valued points on a formal affine chart.
The ring of integral elements of the test pair is reduced modulo the
radical of the image of the parameter. This yields scheme-valued tests of
the special fiber and its étale neighborhoods. -/
noncomputable section
namespace Katz.Affinoid.TatePair
open AlgebraicGeometry CategoryTheory
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

def Hom.plusMap {V M : TatePair.{0}} (f : V ⟶ M) : V.plus →+* M.plus :=
  (f.map.comp V.plus.subtype).codRestrict M.plus (fun b => f.integral b b.property)

variable {B D : Type} [CommRing B] [CommRing D] (V : TatePair.{0}) (b : B →+* V.plus) (π : B)
local notation "mapB" => fun (M : Under V) => (Hom.plusMap M.hom).comp b
def reductionIdeal (M : Under V) : Ideal M.right.plus := (Ideal.span {(mapB M) π}).radical
abbrev testResidue (M : Under V) := M.right.plus ⧸ reductionIdeal V b π M

private theorem reduce_map_le {M N : Under V} (f : M ⟶ N) :
    (reductionIdeal V b π M).map (Hom.plusMap f.right) ≤ reductionIdeal V b π N := by
  have eq : Hom.plusMap f.right ((mapB M) π) = (mapB N) π := by
    apply Subtype.ext
    exact RingHom.congr_fun (congrArg Hom.map (Under.w f)) _
  refine (Ideal.map_radical_le _).trans ?_
  rw [Ideal.map_span,Set.image_singleton,eq]
  exact le_rfl

def residueMap {M N : Under V} (f : M ⟶ N) : testResidue V b π M →+* testResidue V b π N :=
  Ideal.quotientMap _ (Hom.plusMap f.right) (Ideal.map_le_iff_le_comap.mp (reduce_map_le V b π f))

def testReduction : Under V ⥤ CommRingCat where
  obj M := .of (testResidue V b π M)
  map f := CommRingCat.ofHom (residueMap V b π f)
  map_id M := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  map_comp f g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl

variable (q : B →+* D) (s : D →+* B) (split : q.comp s = RingHom.id D)
    (ker : RingHom.ker q ≤ (Ideal.span {π}).radical)
def testResidueMap (M : Under V) : D →+* testResidue V b π M := (Ideal.Quotient.mk _).comp ((mapB M).comp s)

include split ker in
theorem testResidueMap_square (M : Under V) :
    (testResidueMap V b π s M).comp q = (Ideal.Quotient.mk _).comp (mapB M) := by
  apply RingHom.ext
  intro x
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  change (mapB M) (s (q x)) - (mapB M) x ∈ _
  rw [← map_sub]
  have hx : s (q x) - x ∈ RingHom.ker q := by
    change q (s (q x) - x) = 0
    rw [map_sub,show q (s (q x)) = q x from RingHom.congr_fun split (q x),sub_self]
  have h := Ideal.mem_map_of_mem (mapB M) (ker hx)
  have hle : ((Ideal.span {π}).radical).map (mapB M) ≤ reductionIdeal V b π M := by
    refine (Ideal.map_radical_le _).trans ?_
    rw [Ideal.map_span,Set.image_singleton]
    exact le_rfl
  exact hle h

theorem testResidueMap_natural {M N : Under V} (f : M ⟶ N) :
    (residueMap V b π f).comp (testResidueMap V b π s M) = testResidueMap V b π s N := by
  apply RingHom.ext
  intro x
  apply congrArg (Ideal.Quotient.mk _)
  apply Subtype.ext
  exact RingHom.congr_fun (congrArg Hom.map (Under.w f)) _

def reductionToSpecial : (Under V)ᵒᵖ ⥤ Over (Spec (.of D)) :=
  ((testReduction V b π).op ⋙ Scheme.Spec).toOver (Spec (.of D))
    (fun M => Spec.map (CommRingCat.ofHom (R := D) (S := testResidue V b π M.unop)
      (testResidueMap V b π s M.unop))) (by
      intro M N f
      change Spec.map (CommRingCat.ofHom (R := testResidue V b π N.unop) (S := testResidue V b π M.unop) (residueMap V b π f.unop)) ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (testResidueMap_natural V b π s f.unop)))

end Katz.Affinoid.TatePair
