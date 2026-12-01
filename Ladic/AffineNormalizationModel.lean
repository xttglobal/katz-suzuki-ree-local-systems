/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ValuationModelComparison
public import Ladic.DedekindModelGeneric
public import Ladic.OpenGenericModel
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Comparison of a finite Dedekind model in the given function field
with the affine preimage in a proper curve with valuation stalks. The
comparison retains both the base map and the specified generic map. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
universe u

set_option backward.isDefEq.respectTransparency false in
theorem proper_affine_normalization_iso
    (R B : CommRingCat.{u}) (K : Type u) [Field K] [IsDedekindDomain B]
    [Algebra R B] [Module.Finite R B] [Algebra R K] [Algebra B K]
    [IsScalarTower R B K] [IsFractionRing B K]
    {X Y : Scheme.{u}} [IsIntegral X] [X.IsSeparated] [Y.IsSeparated]
    (f : X ⟶ Y) [IsProper f] (j : Spec R ⟶ Y) [IsOpenImmersion j]
    (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (d : Spec (.of K) ≅ Spec X.functionField)
    (he : (d.hom ≫ X.fromSpecStalk (genericPoint X)) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ j) :
    ∃ E : pullback f j ≅ Spec B,
      E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) = pullback.snd f j ∧
      pullback.lift (d.hom ≫ X.fromSpecStalk (genericPoint X))
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) he ≫ E.hom =
          Spec.map (CommRingCat.ofHom (algebraMap B K)) := by
  let t := pullback.lift (d.hom ≫ X.fromSpecStalk (genericPoint X))
    (Spec.map (CommRingCat.ofHom (algebraMap R K))) he
  letI : Nonempty (pullback f j : Scheme) := ⟨t (IsLocalRing.closedPoint K)⟩
  letI : IsIntegral (pullback f j) := isIntegral_of_isOpenImmersion (pullback.fst f j)
  letI : (pullback f j).IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from (pullback.snd f j)]
    infer_instance
  let sB := Spec.map (CommRingCat.ofHom (algebraMap R B))
  letI : IsFinite sB := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let dP := openGenericIso (pullback.fst f j) d
  let dB := fractionGenericIso B K
  have hdP : dP.hom ≫ (pullback f j).fromSpecStalk (genericPoint (pullback f j : Scheme)) = t := by
    apply (cancel_mono (pullback.fst f j)).mp
    exact (openGenericIso_chart (pullback.fst f j) d).trans (pullback.lift_fst _ _ _).symm
  have hPbase : (dP.hom ≫ (pullback f j).fromSpecStalk (genericPoint (pullback f j : Scheme))) ≫
      pullback.snd f j = Spec.map (CommRingCat.ofHom (algebraMap R K)) :=
    (congrArg (fun a => a ≫ pullback.snd f j) hdP).trans (pullback.lift_snd _ _ _)
  have hBbase : (dB.hom ≫ (Spec B).fromSpecStalk (genericPoint (Spec B))) ≫ sB =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [fractionGenericIso_chart]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    exact congrArg (fun a => Spec.map (CommRingCat.ofHom a)) (IsScalarTower.algebraMap_eq R B K).symm
  obtain ⟨E, hE, hS⟩ := proper_identified_models_iso (pullback.snd f j) sB
    (open_stalk_valuation (pullback.fst f j) hX) (dedekindSpec_stalk_valuation B)
    dP dB (hPbase.trans hBbase.symm)
  refine ⟨E, hS, ?_⟩
  exact (congrArg (fun a => a ≫ E.hom) hdP).symm.trans
    (hE.trans (fractionGenericIso_chart B K))

end Ladic
