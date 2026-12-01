/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossGenericFiber
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Etale.Pi

@[expose] public noncomputable section

/-! For every field-valued point of the free source open, construct the full
quotient's fiber over its image and split its coordinate algebra into
copies of the field indexed by the concrete Ree group. The splitting
consists of evaluation at the Ree orbit. Freeness gives distinct
evaluations, Artin independence makes them independent, and the already
derived exact degree makes them a basis of the dual. Thus evaluation is
bijective: there is neither another orbit nor any infinitesimal thickness
in this fiber. The pointed fiber is reduced and its projection to the
field is étale.

The field-valued point is the input to this construction. Passage to
every unpointed geometric fiber and the global étale/torsor conclusions
require further proofs. These arguments are standard finite-algebra and
scheme theory.
-/

namespace Ree.RationalEquationField

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem evaluation_bijective_of_degree
    {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] [Fintype ι]
    (χ : ι → A →ₐ[K] K) (hχ : Function.Injective χ)
    (hd : Module.finrank K A = Fintype.card ι) :
    Function.Bijective (AlgHom.pi χ) := by
  have hlin : LinearIndependent K (fun i => (χ i).toLinearMap) :=
    (linearIndependent_algHom_toLinearMap K A K).comp χ hχ
  have hspan : Submodule.span K (Set.range (fun i => (χ i).toLinearMap)) = ⊤ := by
    apply hlin.span_eq_top_of_card_eq_finrank'
    rw [Module.finrank_linearMap_self, hd]
  have hi : Function.Injective (AlgHom.pi χ).toLinearMap := by
    apply (injective_iff_map_eq_zero (AlgHom.pi χ).toLinearMap).mpr
    intro a ha
    apply (Module.forall_dual_apply_eq_zero_iff K a).mp
    intro φ
    let ev : Module.Dual K A →ₗ[K] K :=
      { toFun := fun ψ => ψ a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hs : Submodule.span K (Set.range (fun i => (χ i).toLinearMap)) ≤
        LinearMap.ker ev := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact congrFun ha i
    have hφ : φ ∈ LinearMap.ker ev := hs (by rw [hspan]; trivial)
    exact hφ
  refine ⟨hi, ?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (AlgHom.pi χ).toLinearMap) ?_).mp hi
  rw [Module.finrank_fintype_fun_eq_card, hd]

variable (n : ℕ) (K : Type) [Field K]
    (p : Spec (.of K) ⟶ (reeFreeSourceOpen n).toScheme)

def reePointedBasePoint : Spec (.of K) ⟶ gluedBaseScheme n :=
  (p ≫ (reeFreeSourceOpen n).ι) ≫ reeQuotientCurve n

def reePointedFiber : Scheme :=
  pullback (reeQuotientCurve n) (reePointedBasePoint n K p)

def reePointedFiberCover : reePointedFiber n K p ⟶ Spec (.of K) :=
  pullback.snd _ _

instance reePointedFiberCover_finite : IsFinite (reePointedFiberCover n K p) :=
  inferInstanceAs (IsFinite (pullback.snd (reeQuotientCurve n) (reePointedBasePoint n K p)))

instance reePointedFiberCover_flat : Flat (reePointedFiberCover n K p) :=
  inferInstanceAs (Flat (pullback.snd (reeQuotientCurve n) (reePointedBasePoint n K p)))

instance reePointedFiber_affine : IsAffine (reePointedFiber n K p) :=
  isAffine_of_isAffineHom (reePointedFiberCover n K p)

/-- The orbit points are sections of the fiber projection. -/
def reePointedFiberOrbit (g : ReeMatrixGroup n) :
    Spec (.of K) ⟶ reePointedFiber n K p :=
  pullback.lift ((p ≫ (reeFreeSourceOpen n).ι) ≫ (matrixCurveAction n g).hom)
    (𝟙 _) (by
      rw [Category.assoc, reeQuotientCurve_invariant, Category.id_comp]
      rfl)

@[reassoc]
theorem reePointedFiberOrbit_cover (g : ReeMatrixGroup n) :
    reePointedFiberOrbit n K p g ≫ reePointedFiberCover n K p = 𝟙 _ :=
  pullback.lift_snd _ _ _

theorem reePointedFiberOrbit_injective : Function.Injective (reePointedFiberOrbit n K p) := by
  intro g h he
  have he' : (p ≫ (reeFreeSourceOpen n).ι) ≫ (matrixCurveAction n g).hom =
      (p ≫ (reeFreeSourceOpen n).ι) ≫ (matrixCurveAction n h).hom := by
    have hh := congrArg (fun t => t ≫ pullback.fst (reeQuotientCurve n)
      (reePointedBasePoint n K p)) he
    simpa only [reePointedFiberOrbit, pullback.lift_fst] using hh
  have hh : h⁻¹ * g = 1 := reeFreeCover_no_fixed_testPoint n p (h⁻¹ * g) (by
    rw [map_mul, map_inv]
    change (p ≫ (reeFreeSourceOpen n).ι) ≫
      ((matrixCurveAction n g).hom ≫ (matrixCurveAction n h).inv) = _
    rw [← Category.assoc, he', Category.assoc, Iso.hom_inv_id, Category.comp_id])
  exact (inv_mul_eq_one.mp hh).symm

def reePointedFiberRing : CommRingCat := Γ(reePointedFiber n K p, ⊤)

/-- The algebra structure comes from the projection to `Spec K`. -/
def reePointedFiberScalar : K →+* reePointedFiberRing n K p :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ (reePointedFiberCover n K p).appTop).hom

instance reePointedFiberAlgebra : Algebra K (reePointedFiberRing n K p) :=
  (reePointedFiberScalar n K p).toAlgebra

theorem reePointedFiber_SpecMap :
    Spec.map (CommRingCat.ofHom (reePointedFiberScalar n K p)) =
      (reePointedFiber n K p).isoSpec.inv ≫ reePointedFiberCover n K p := by
  change Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫
    (reePointedFiberCover n K p).appTop) = _
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, Scheme.isoSpec_inv_naturality]

instance reePointedFiberRing_finite : FiniteDimensional K (reePointedFiberRing n K p) := by
  have hf : (reePointedFiberScalar n K p).Finite :=
    ((reePointedFiberCover n K p).finite_appTop).comp
      (.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (.of K)).inv).surjective)
  exact hf

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate algebra of this fiber has exactly full Ree dimension. -/
theorem reePointedFiberRing_degree :
    Module.finrank K (reePointedFiberRing n K p) = reeOrder n := by
  let z := IsLocalRing.closedPoint K
  have h := (Scheme.Hom.finrank_SpecMap_algebraMap K (reePointedFiberRing n K p) z)
  rw [Module.rankAtStalk_eq_finrank_of_free] at h
  change (Spec.map (CommRingCat.ofHom (reePointedFiberScalar n K p))).finrank z = _ at h
  rw [reePointedFiber_SpecMap, Scheme.Hom.finrank_comp_left_of_isIso] at h
  change (reePointedFiberCover n K p).finrank z =
    Module.finrank K (reePointedFiberRing n K p) at h
  rw [← h]
  change (pullback.snd (reeQuotientCurve n) (reePointedBasePoint n K p)).finrank z = _
  rw [Scheme.Hom.finrank_pullback_snd]
  exact reeQuotientCurve_degree n _

/-- Evaluate sections at a specific orbit section of the fiber. -/
def reePointedFiberCharacter (g : ReeMatrixGroup n) :
    reePointedFiberRing n K p →ₐ[K] K where
  __ := ((reePointedFiberOrbit n K p g).appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
  commutes' c := by
    have he : (Scheme.ΓSpecIso (.of K)).inv ≫
        (reePointedFiberCover n K p).appTop ≫
        (reePointedFiberOrbit n K p g).appTop ≫ (Scheme.ΓSpecIso (.of K)).hom = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop_assoc, reePointedFiberOrbit_cover]
      simp
    exact congrArg (fun t : CommRingCat.of K ⟶ CommRingCat.of K => t c) he

theorem reePointedFiberCharacter_injective :
    Function.Injective (reePointedFiberCharacter n K p) := by
  intro g h he
  apply reePointedFiberOrbit_injective n K p
  apply ext_of_isAffine
  apply (cancel_mono (Scheme.ΓSpecIso (.of K)).hom).mp
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom he

/-- The orbit evaluations split the entire fiber algebra. This also
rules out nilpotents and additional geometric orbit components. -/
def reePointedFiberSplit :
    reePointedFiberRing n K p ≃ₐ[K] (ReeMatrixGroup n → K) := by
  letI := Fintype.ofFinite (ReeMatrixGroup n)
  apply AlgEquiv.ofBijective (AlgHom.pi (reePointedFiberCharacter n K p))
  apply evaluation_bijective_of_degree _ (reePointedFiberCharacter_injective n K p)
  rw [reePointedFiberRing_degree, ← Nat.card_eq_fintype_card, matrixGroup_card]

instance reePointedFiberRing_reduced : _root_.IsReduced (reePointedFiberRing n K p) :=
  isReduced_of_injective (reePointedFiberSplit n K p).toRingHom
    (reePointedFiberSplit n K p).injective

instance reePointedFiber_reduced : IsReduced (reePointedFiber n K p) := by
  letI : _root_.IsReduced Γ(reePointedFiber n K p, ⊤) :=
    reePointedFiberRing_reduced n K p
  exact isReduced_of_isAffine_isReduced (reePointedFiber n K p)

instance reePointedFiberRing_etale : Algebra.Etale K (reePointedFiberRing n K p) :=
  Algebra.Etale.of_equiv (reePointedFiberSplit n K p).symm

/-- Étaleness is a conclusion for this pointed fiber, derived from its
Ree orbit and degree. -/
instance reePointedFiberCover_etale : Etale (reePointedFiberCover n K p) := by
  have hSpec : Etale (Spec.map (CommRingCat.ofHom (reePointedFiberScalar n K p))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    change Algebra.Etale K (reePointedFiberRing n K p)
    infer_instance
  haveI : Etale ((reePointedFiber n K p).isoSpec.inv ≫ reePointedFiberCover n K p) := by
    rw [← reePointedFiber_SpecMap]
    exact hSpec
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @Etale)
    (reePointedFiber n K p).isoSpec.inv (reePointedFiberCover n K p)).mp inferInstance

end Ree.RationalEquationField
