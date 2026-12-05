/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.FunctionField

/-! Extension of a morphism from a dense open of an integral scheme whose
local rings outside it are valuation rings, to a target satisfying the
existence part of the valuative criterion (Stacks 0BX5), as in the proof of
Stacks 0BXZ: spread out the valuative lift at each missing point and glue via
the domain of definition of the rational map. -/
noncomputable section
namespace Full.CurveModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

lemma specMap_stalkSpecializes_fromSpecStalkOfMem {X : Scheme.{u}} (U : X.Opens) {x y : X}
    (h : y ⤳ x) (hx : x ∈ U) (hy : y ∈ U) :
    Spec.map (X.presheaf.stalkSpecializes h) ≫ U.fromSpecStalkOfMem x hx =
      U.fromSpecStalkOfMem y hy := by
  rw [← cancel_mono U.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

set_option backward.isDefEq.respectTransparency false in
theorem valuative_lift_at_stalk {X Y S : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X]
    (hY : ValuativeCriterion.Existence sY) (x : X) [ValuationRing (X.presheaf.stalk x)]
    (a : Spec X.functionField ⟶ Y) (ha : a ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX) :
    ∃ l : Spec (X.presheaf.stalk x) ⟶ Y,
      Spec.map (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)) ≫ l = a ∧
      l ≫ sY = X.fromSpecStalk x ≫ sX := by
  have hηx : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have hsq : CommSq a (Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)))
      sY (X.fromSpecStalk x ≫ sX) := ⟨by
    rw [ha]
    change _ = Spec.map (X.presheaf.stalkSpecializes hηx) ≫ X.fromSpecStalk x ≫ sX
    rw [← Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]⟩
  let sq : ValuativeCommSq sY :=
    { R := X.presheaf.stalk x
      domain := inferInstanceAs (IsDomain (X.presheaf.stalk x))
      valuationRing := inferInstanceAs (ValuationRing (X.presheaf.stalk x))
      K := X.functionField
      algebra := inferInstanceAs (Algebra (X.presheaf.stalk x) X.functionField)
      isFractionRing := inferInstanceAs (IsFractionRing (X.presheaf.stalk x) X.functionField)
      i₁ := a
      i₂ := X.fromSpecStalk x ≫ sX
      commSq := hsq }
  obtain ⟨l⟩ := (hY sq).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_extension {X Y S : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X]
    [LocallyOfFiniteType sY] [IsSeparated sY] [S.IsSeparated]
    (hY : ValuativeCriterion.Existence sY) (V : X.Opens) (hV : (V : Set X).Nonempty)
    (f : V.toScheme ⟶ Y) (hf : f ≫ sY = V.ι ≫ sX)
    (hval : ∀ x : X, x ∉ V → ValuationRing (X.presheaf.stalk x)) :
    ∃ g : X ⟶ Y, V.ι ≫ g = f ∧ g ≫ sY = sX := by
  have hVd : Dense (V : Set X) := V.2.dense hV
  have hYsep : Y.IsSeparated := ⟨by
    rw [show terminal.from Y = sY ≫ terminal.from S from terminal.hom_ext _ _]
    infer_instance⟩
  let φ₀ : X.PartialMap Y := ⟨V, hVd, f⟩
  let φ := φ₀.toRationalMap
  have hgen : genericPoint X ∈ V :=
    (genericPoint_spec X).specializes trivial |>.mem_open V.2 hV.some_mem
  have hdom : φ.domain = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x ∈ V
    · exact φ₀.le_domain_toRationalMap hx
    · haveI := hval x hx
      have hηx : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
      obtain ⟨l, hl1, hl2⟩ := valuative_lift_at_stalk sX sY hY x φ₀.fromFunctionField (by
        change (V.fromSpecStalkOfMem _ _ ≫ f) ≫ sY = _
        rw [Category.assoc, hf, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι])
      let ψ := Scheme.PartialMap.ofFromSpecStalk sX sY (x := x) l hl2
      have hxψ : x ∈ ψ.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY _ _
      have hψ : ψ.toRationalMap = φ := by
        apply Scheme.RationalMap.eq_of_fromFunctionField_eq
        rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
          Scheme.RationalMap.fromFunctionField_toRationalMap]
        have hl := Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk sX sY (x := x) l hl2
        change ψ.domain.fromSpecStalkOfMem _ _ ≫ ψ.hom = φ₀.fromFunctionField
        rw [← specMap_stalkSpecializes_fromSpecStalkOfMem ψ.domain hηx hxψ, Category.assoc]
        change Spec.map _ ≫ ψ.fromSpecStalkOfMem hxψ = _
        rw [hl]
        exact hl1
      exact Scheme.RationalMap.mem_domain.mpr ⟨ψ, hxψ, hψ⟩
  let D := φ.toPartialMap
  have hD : D.domain = ⊤ := hdom
  haveI : IsIso D.domain.ι := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
    have : x ∈ D.domain := by rw [hD]; trivial
    exact ⟨⟨x, this⟩, rfl⟩
  let g : X ⟶ Y := inv D.domain.ι ≫ D.hom
  have hle : V ≤ D.domain := φ₀.le_domain_toRationalMap
  have hres := φ₀.toPartialMap_toRationalMap_restrict
  have hVg : V.ι ≫ g = f := by
    have e : V.ι ≫ inv D.domain.ι = X.homOfLE hle := by
      rw [IsIso.comp_inv_eq, Scheme.homOfLE_ι]
    change V.ι ≫ inv D.domain.ι ≫ D.hom = f
    rw [← Category.assoc, e]
    exact hres
  refine ⟨g, hVg, ?_⟩
  haveI := AlgebraicGeometry.Opens.isDominant_ι hVd
  refine ext_of_isDominant_of_isSeparated (terminal.from S) (terminal.hom_ext _ _) V.ι ?_
  rw [← Category.assoc, hVg, hf]
