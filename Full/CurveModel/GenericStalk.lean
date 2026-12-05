/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.CurveModel.SmoothStalk
import Full.CurveModel.OmegaRank
import Full.CurveModel.CompactCurveStalks

/-! The generic local ring of a scheme `P` sharing a dense open with
`compactCurve k L` is `k`-isomorphic to `L`, so its differentials over `k`
form a line. -/
noncomputable section
namespace Full.CurveModel
open CategoryTheory AlgebraicGeometry Polynomial Ladic KaehlerDifferential
open Ree.DefiningField.PrymModel Ree.InfinityChart
universe u

section
variable {k : Type u} [Field k]

/-- The `k`-structure on a stalk, as a morphism of commutative rings. -/
def strHom {Z : Scheme.{u}} (s : Z ⟶ Spec (.of k)) (z : Z) :
    CommRingCat.of k ⟶ Z.presheaf.stalk z :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop ≫ Z.presheaf.germ ⊤ z trivial

lemma strHom_hom {Z : Scheme.{u}} (s : Z ⟶ Spec (.of k)) (z : Z) :
    (strHom s z).hom = stalkRingHom s z := rfl

lemma strHom_stalkMap {Z W : Scheme.{u}} (f : Z ⟶ W) (s : W ⟶ Spec (.of k)) (z : Z) :
    strHom s (f z) ≫ f.stalkMap z = strHom (f ≫ s) z := by
  simp only [strHom, Category.assoc, Scheme.Hom.germ_stalkMap, Scheme.Hom.comp_appTop]
  rfl

lemma strHom_stalkCongr {Z : Scheme.{u}} (s : Z ⟶ Spec (.of k)) {x y : Z} (e : Inseparable x y) :
    strHom s x ≫ (Z.presheaf.stalkCongr e).hom = strHom s y := by
  simp [strHom]

lemma strHom_spec {N : CommRingCat.{u}} (φ : CommRingCat.of k ⟶ N) (z : PrimeSpectrum N) :
    strHom (Spec.map φ) z ≫ (Spec.stalkIso N z).hom =
      φ ≫ CommRingCat.ofHom (algebraMap N (Localization.AtPrime z.asIdeal)) := by
  simp only [strHom, Category.assoc, Spec.germ_stalkMapIso_hom]
  calc (Scheme.ΓSpecIso (.of k)).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso N).hom ≫
        CommRingCat.ofHom (algebraMap N (Localization.AtPrime z.asIdeal))
      = ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec.map φ).appTop) ≫ (Scheme.ΓSpecIso N).hom ≫
        CommRingCat.ofHom (algebraMap N (Localization.AtPrime z.asIdeal)) := by
          simp only [Category.assoc]
    _ = (φ ≫ (Scheme.ΓSpecIso N).inv) ≫ (Scheme.ΓSpecIso N).hom ≫
        CommRingCat.ofHom (algebraMap N (Localization.AtPrime z.asIdeal)) := by
          rw [Scheme.ΓSpecIso_inv_naturality]
    _ = _ := by simp
end

variable (k : Type) [Field k] [CharP k 3]
local notation "Q" => RatFunc k

set_option backward.isDefEq.respectTransparency false in
theorem generic_finrank_kaehler (L : Type) [Field L] [Algebra (RatFunc k) L]
    [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L]
    {U P : Scheme.{0}} (i : U ⟶ compactCurve k L) [IsOpenImmersion i]
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of k)) [IrreducibleSpace U]
    (hcomm : i ≫ (cover k L ≫ RationalBase.structureMap) = j ≫ p) :
    letI := (stalkRingHom p (j (genericPoint U))).toAlgebra
    Module.Free (P.presheaf.stalk (j (genericPoint U))) Ω[P.presheaf.stalk (j (genericPoint U))⁄k] →
    Module.finrank (P.presheaf.stalk (j (genericPoint U)))
      Ω[P.presheaf.stalk (j (genericPoint U))⁄k] = 1 := by
  letI : Algebra k (P.presheaf.stalk (j (genericPoint U))) := (stalkRingHom p _).toAlgebra
  intro hfree
  let X := compactCurve k L
  let sX : X ⟶ Spec (.of k) := cover k L ≫ RationalBase.structureMap
  let f := genericMorphism k L
  let φc := chartRingMap k L (AlgEquiv.refl : Q ≃ₐ[k] Q)
  have hp : Spec.map (CommRingCat.ofHom φc) ≫ RationalBase.affine = f := by
    change Spec.map (CommRingCat.ofHom (algebraMap k[X] Q) ≫ CommRingCat.ofHom (algebraMap Q L)) ≫ _ = _
    rw [Spec.map_comp, Category.assoc]; rfl
  letI : Algebra k[X] L := φc.toAlgebra
  let N := integralClosure k[X] L
  let c := Katz.NormalizedCurve.affineChart φc RationalBase.affine f hp
  haveI : IsDomain N := inferInstance
  let z0 : Spec (.of N) := (⊥ : PrimeSpectrum N)
  haveI : IrreducibleSpace X := inferInstance
  have hc : c z0 = genericPoint X := by
    rw [← genericPoint_eq_of_isOpenImmersion c]
    exact congrArg c (genericPoint_eq_bot_of_affine (.of N)).symm
  have hi : i (genericPoint U) = genericPoint X := genericPoint_eq_of_isOpenImmersion i
  have e : Inseparable (i (genericPoint U)) (c z0) := Inseparable.of_eq (hi.trans hc.symm)
  -- the structure of the chart over `k`
  let φk : CommRingCat.of k ⟶ CommRingCat.of N :=
    CommRingCat.ofHom ((algebraMap k[X] N).comp Polynomial.C)
  have hcX : c ≫ sX = Spec.map φk := by
    change c ≫ (genericMorphism k L).fromNormalization ≫ RationalBase.structureMap = _
    rw [← Category.assoc, Katz.NormalizedCurve.affineChart_over, Category.assoc,
      RationalBase.affine_structure]
    change _ ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = _
    rw [← Spec.map_comp]
    rfl
  -- the fraction field
  haveI : IsScalarTower k[X] Q L := IsScalarTower.of_algebraMap_eq' rfl
  haveI hfr : IsFractionRing N L := integralClosure.isFractionRing_of_finite_extension Q L
  haveI : IsLocalization (⊥ : Ideal N).primeCompl L := by
    rw [Ideal.primeCompl_bot]; exact hfr
  let ψ : Localization.AtPrime z0.asIdeal ≃ₐ[N] L :=
    IsLocalization.algEquiv (⊥ : Ideal N).primeCompl _ L
  let Φ : P.presheaf.stalk (j (genericPoint U)) ⟶ CommRingCat.of L :=
    j.stalkMap (genericPoint U) ≫ inv (i.stalkMap (genericPoint U)) ≫
      (X.presheaf.stalkCongr e).hom ≫ c.stalkMap z0 ≫ (Spec.stalkIso (.of N) z0).hom ≫
      ψ.toRingEquiv.toCommRingCatIso.hom
  haveI : IsIso Φ := by dsimp only [Φ]; infer_instance
  have hΦ : strHom p (j (genericPoint U)) ≫ Φ =
      CommRingCat.ofHom ((algebraMap Q L).comp (algebraMap k Q)) := by
    dsimp only [Φ]
    rw [reassoc_of% strHom_stalkMap j p (genericPoint U), ← hcomm,
      ← strHom_stalkMap i sX (genericPoint U)]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, reassoc_of% strHom_stalkCongr sX e,
      reassoc_of% strHom_stalkMap c sX z0, hcX, reassoc_of% strHom_spec φk z0]
    ext a
    change ψ (algebraMap N _ (algebraMap k[X] N (Polynomial.C a))) = _
    rw [AlgEquiv.commutes]
    change φc (Polynomial.C a) = _
    change algebraMap Q L (algebraMap k[X] Q (algebraMap k k[X] a)) = _
    rw [← IsScalarTower.algebraMap_apply k k[X] Q a]
    rfl
  -- transfer the rank of differentials
  letI : Algebra k L := ((algebraMap Q L).comp (algebraMap k Q)).toAlgebra
  letI : Algebra (P.presheaf.stalk (j (genericPoint U))) L := Φ.hom.toAlgebra
  haveI : IsScalarTower k (P.presheaf.stalk (j (genericPoint U))) L :=
    IsScalarTower.of_algebraMap_eq fun a => (congrArg (fun φ => φ.hom a) hΦ).symm
  haveI : Algebra.FormallyEtale (P.presheaf.stalk (j (genericPoint U))) L :=
    Algebra.FormallyEtale.of_equiv (AlgEquiv.ofBijective
      (Algebra.ofId (P.presheaf.stalk (j (genericPoint U))) L)
      (ConcreteCategory.bijective_of_isIso Φ))
  have h1 := finrank_kaehler_of_separable k L
  rw [finrank_baseChange_of_formallyEtale k (P.presheaf.stalk (j (genericPoint U))) L] at h1
  exact h1

end Full.CurveModel
