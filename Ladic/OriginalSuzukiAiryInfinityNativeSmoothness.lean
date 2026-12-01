/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryInfinityNativeStalk
import Ladic.OriginalSuzukiAiryInfinityFormalLifting
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian

/-! Formal smoothness of the same proper-curve stalk at the infinity
centre. The coefficient face is derived from its proper structure square
before cancelling either ring isomorphism. Formal smoothness comes from
direct nilpotent lifting on the nested DVR; finite presentation then
produces a smooth affine neighborhood. -/
noncomputable section
namespace Suzuki
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 2]

private theorem field_toStalk_isIso (x : Spec (.of K)) :
    IsIso (StructureSheaf.toStalk K x) := by
  have hx : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  subst x
  have he : (stalkClosedPointIso (CommRingCat.of K)).inv =
      StructureSheaf.toStalk K (IsLocalRing.closedPoint K) :=
    stalkClosedPointIso_inv (CommRingCat.of K)
  exact (congrArg (fun f => IsIso f) he).mp
    (inferInstance : IsIso (stalkClosedPointIso (CommRingCat.of K)).inv)

private theorem structureCoefficient_stalkClosedPointTo {R : Type} [CommRing R]
    [IsLocalRing R] [Algebra K R] {X : Scheme} (g : Spec (.of R) ⟶ X)
    (s : X ⟶ Spec (.of K)) (h : g ≫ s = Spec.map (CommRingCat.ofHom (algebraMap K R))) :
    StructureSheaf.toStalk K (s (g (IsLocalRing.closedPoint R))) ≫
      s.stalkMap (g (IsLocalRing.closedPoint R)) ≫ Scheme.stalkClosedPointTo g =
      CommRingCat.ofHom (algebraMap K R) := by
  have hh := congrArg (fun z : Spec (.of R) ⟶ Spec (.of K) =>
    StructureSheaf.toStalk K (z (IsLocalRing.closedPoint R)) ≫
      Scheme.stalkClosedPointTo z) h
  have hs : StructureSheaf.toStalk K
      ((Spec.map (CommRingCat.ofHom (algebraMap K R))) (IsLocalRing.closedPoint R)) ≫
      Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom (algebraMap K R))) =
      CommRingCat.ofHom (algebraMap K R) := by
    let φ : CommRingCat.of K ⟶ CommRingCat.of R := CommRingCat.ofHom (algebraMap K R)
    let x : Spec (CommRingCat.of K) := Spec.map φ (IsLocalRing.closedPoint R)
    have he : StructureSheaf.toStalk K x =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          (Spec (CommRingCat.of K)).presheaf.germ ⊤ x trivial := rfl
    have hg : (Spec (CommRingCat.of K)).presheaf.germ ⊤ x trivial ≫
        Scheme.stalkClosedPointTo (Spec.map φ) =
          (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ φ :=
      Scheme.germ_stalkClosedPointTo_Spec φ
    calc
      StructureSheaf.toStalk K x ≫ Scheme.stalkClosedPointTo (Spec.map φ) =
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
            (Spec (CommRingCat.of K)).presheaf.germ ⊤ x trivial) ≫
              Scheme.stalkClosedPointTo (Spec.map φ) :=
        congrArg (fun k => k ≫ Scheme.stalkClosedPointTo (Spec.map φ)) he
      _ = (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          ((Spec (CommRingCat.of K)).presheaf.germ ⊤ x trivial ≫
            Scheme.stalkClosedPointTo (Spec.map φ)) := Category.assoc _ _ _
      _ = (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          ((Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ φ) :=
        congrArg (fun k => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ k) hg
      _ = φ := (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id_assoc φ
  have hc := hh.trans hs
  have ht := Scheme.stalkClosedPointTo_comp g s
  have hface : StructureSheaf.toStalk K ((g ≫ s) (IsLocalRing.closedPoint R)) ≫
      s.stalkMap (g (IsLocalRing.closedPoint R)) ≫ Scheme.stalkClosedPointTo g =
        CommRingCat.ofHom (algebraMap K R) :=
    (congrArg (fun k => StructureSheaf.toStalk K
      ((g ≫ s) (IsLocalRing.closedPoint R)) ≫ k) ht).symm.trans hc
  exact hface

theorem originalAiryInfinityNativeStructureStalk_formallySmooth (n : ℕ) (a : K) :
    ((originalAiryNormalGlobalStructureMap n a).stalkMap
      (originalAiryInfinityProperCentre n a
        (IsLocalRing.closedPoint (OriginalAirySecondInfinityLocalRing K n a)))).hom.FormallySmooth := by
  let R := OriginalAirySecondInfinityLocalRing K n a
  let X := originalAiryNormalGlobalScheme n a
  let g := originalAiryInfinityProperCentre (K := K) n a
  let s := originalAiryNormalGlobalStructureMap (K := K) n a
  let c := g (IsLocalRing.closedPoint R)
  let l := StructureSheaf.toStalk K (s c)
  let f := Scheme.stalkClosedPointTo g
  letI : IsIso l := field_toStalk_isIso (s c)
  letI : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr
    (originalAiryInfinityNativeStalk_bijective n a)
  have hc : l ≫ s.stalkMap c ≫ f = CommRingCat.ofHom (algebraMap K R) :=
    structureCoefficient_stalkClosedPointTo g s (originalAiryInfinityProperCentre_structure n a)
  have hformal : ((l ≫ s.stalkMap c) ≫ f).hom.FormallySmooth := by
    letI : Algebra.FormallySmooth K R := originalAirySecondInfinityLocalRing_formallySmooth_direct n a
    rw [Category.assoc, hc]
    exact RingHom.formallySmooth_algebraMap.mpr inferInstance
  have hmiddle : (l ≫ s.stalkMap c).hom.FormallySmooth :=
    (RingHom.FormallySmooth.respectsIso.cancel_right_isIso (l ≫ s.stalkMap c) f).mp hformal
  exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso l (s.stalkMap c)).mp hmiddle

theorem originalAiryInfinity_exists_smooth_affineNeighborhood (n : ℕ) (a : K) :
    ∃ (U : (Spec (.of K)).Opens) (_ : IsAffineOpen U)
      (V : (originalAiryNormalGlobalScheme n a).Opens) (_ : IsAffineOpen V)
      (hVU : V ≤ originalAiryNormalGlobalStructureMap n a ⁻¹ᵁ U),
      originalAiryInfinityProperCentre n a
        (IsLocalRing.closedPoint (OriginalAirySecondInfinityLocalRing K n a)) ∈ V ∧
      ((originalAiryNormalGlobalStructureMap n a).appLE U V hVU).hom.Smooth := by
  let s := originalAiryNormalGlobalStructureMap (K := K) n a
  letI : LocallyOfFinitePresentation s := inferInstance
  exact exists_smooth_of_formallySmooth_stalk s _
    (originalAiryInfinityNativeStructureStalk_formallySmooth n a)

end Suzuki
