/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeValuativeStalkExtension
public import Mathlib.AlgebraicGeometry.Birational.RationalMap

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem partialMap_generic_restriction {X Y : Scheme.{u}} [IsIntegral X]
    (p : X.PartialMap Y) (x : X) (hx : x ∈ p.domain) :
    Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
      p.fromSpecStalkOfMem hx = p.fromFunctionField := by
  change _ ≫ (p.domain.fromSpecStalkOfMem x hx ≫ p.hom) =
    p.domain.fromSpecStalkOfMem (genericPoint X) _ ≫ p.hom
  rw [← Category.assoc]
  congr 1
  apply (cancel_mono p.domain.ι).mp
  rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι, specStalkFieldMap_fromSpecStalk]

theorem proper_genericMap_domain_top {X Y S : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sY]
    (hvaluation : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (f : Spec X.functionField ⟶ Y)
    (hf : f ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX) :
    (Scheme.RationalMap.ofFunctionField sX sY f hf).domain = ⊤ := by
  apply top_unique
  intro x _
  letI := hvaluation x
  obtain ⟨g, hg, hgS⟩ := proper_genericMap_extends_stalk sX sY f hf x
  let p := Scheme.PartialMap.ofFromSpecStalk sX sY g hgS
  have hx : x ∈ p.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY g hgS
  have hp : p.fromFunctionField = f := by
    rw [← partialMap_generic_restriction p x hx]
    change _ ≫ (Scheme.PartialMap.ofFromSpecStalk sX sY g hgS).fromSpecStalkOfMem _ = f
    rw [Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk]
    exact hg
  apply Scheme.RationalMap.mem_domain.mpr
  refine ⟨p, hx, ?_⟩
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  exact hp.trans (Scheme.RationalMap.fromFunctionField_ofFunctionField sX sY f hf).symm

theorem partialMap_of_domain_top {X Y : Scheme.{u}} (p : X.PartialMap Y)
    (htop : p.domain = ⊤) : ∃ g : X ⟶ Y, g.toPartialMap = p := by
  rcases p with ⟨U, hU, p⟩
  dsimp only at htop
  subst U
  refine ⟨X.topIso.inv ≫ p, ?_⟩
  apply Scheme.PartialMap.ext (X.topIso.inv ≫ p).toPartialMap ⟨⊤, hU, p⟩ rfl
  change X.topIso.hom ≫ (X.topIso.inv ≫ p) =
    (X.isoOfEq (rfl : (⊤ : X.Opens) = ⊤)).hom ≫ p
  simp only [Scheme.isoOfEq_rfl, Iso.refl_hom, Category.id_comp, Iso.hom_inv_id_assoc]

theorem hom_eq_of_generic_eq {X Y : Scheme.{u}} [IsIntegral X] [Y.IsSeparated]
    (f g : X ⟶ Y)
    (h : X.fromSpecStalk (genericPoint X) ≫ f =
      X.fromSpecStalk (genericPoint X) ≫ g) : f = g := by
  have he : f.toPartialMap.equiv g.toPartialMap :=
    Scheme.PartialMap.equiv_of_fromSpecStalkOfMem_eq f.toPartialMap g.toPartialMap
      (x := genericPoint X) trivial trivial (by simpa using h)
  have hp : f.toPartialMap = g.toPartialMap :=
    (Scheme.PartialMap.equiv_iff_of_domain_eq_of_isSeparated
      (S := ⊤_ Scheme) (f := f.toPartialMap) (g := g.toPartialMap) rfl).mp he
  obtain ⟨e, heq⟩ := (Scheme.PartialMap.ext_iff f.toPartialMap g.toPartialMap).mp hp
  apply (cancel_epi X.topIso.hom).mp
  change X.topIso.hom ≫ f =
    (X.isoOfEq (rfl : (⊤ : X.Opens) = ⊤)).hom ≫ (X.topIso.hom ≫ g) at heq
  simpa only [Scheme.isoOfEq_rfl, Iso.refl_hom, Category.id_comp] using heq

/-- Extension of a generic map from an integral scheme with valuation stalks
to a proper separated target, with uniqueness and preservation of the base map. -/
theorem proper_genericMap_extends_unique {X Y S : Scheme.{u}} [IsIntegral X]
    [Y.IsSeparated] [S.IsSeparated]
    (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sY]
    (hvaluation : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (f : Spec X.functionField ⟶ Y)
    (hf : f ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX) :
    ∃! g : X ⟶ Y, X.fromSpecStalk (genericPoint X) ≫ g = f ∧ g ≫ sY = sX := by
  let r := Scheme.RationalMap.ofFunctionField sX sY f hf
  have hr : r.domain = ⊤ := proper_genericMap_domain_top sX sY hvaluation f hf
  obtain ⟨g, hg⟩ := partialMap_of_domain_top r.toPartialMap hr
  have hgr : g.toRationalMap = r :=
    (congrArg Scheme.PartialMap.toRationalMap hg).trans r.toRationalMap_toPartialMap
  have hgf : X.fromSpecStalk (genericPoint X) ≫ g = f := by
    have he := congrArg Scheme.RationalMap.fromFunctionField hgr
    simpa only [Scheme.Hom.toRationalMap, Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.PartialMap.fromFunctionField, Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap,
      r, Scheme.RationalMap.fromFunctionField_ofFunctionField] using he
  have hgS : g ≫ sY = sX := by
    apply hom_eq_of_generic_eq
    rw [← Category.assoc, hgf]
    exact hf
  refine ⟨g, ⟨hgf, hgS⟩, ?_⟩
  intro g' hg'
  exact hom_eq_of_generic_eq g' g (hg'.1.trans hgf.symm)

end Ladic
