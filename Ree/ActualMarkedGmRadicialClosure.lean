/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualMarkedGmGenericField
public import Ladic.RationalRelativeFrobeniusClosureFactory

/-! The relative q-power map on the retained marked global quotient
coordinate extends to the equation-field algebraic closure. The
coefficient twist is explicit; the old Borel rational-field algebra is
not used as the scalar structure here. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def reeMarkedRationalInvariantEquiv {n : ℕ} (hn : 1 ≤ n) :
    RatFunc (LaurentTower.Constants n) ≃+* reeInvariantField n :=
  (reeStandardGmFunctionFieldEquiv n).symm.trans (reeMarkedGmInvariantFieldEquiv hn)

def reeMarkedRationalClosureEmbedding {n : ℕ} (hn : 1 ≤ n) :
    RatFunc (LaurentTower.Constants n) →+* reeGenericClosure n :=
  (algebraMap (reeInvariantField n) (reeGenericClosure n)).comp
    (reeMarkedRationalInvariantEquiv hn).toRingHom

@[reducible] def reeMarkedRationalClosureAlgebra {n : ℕ} (hn : 1 ≤ n) :
    Algebra (RatFunc (LaurentTower.Constants n)) (reeGenericClosure n) :=
  (reeMarkedRationalClosureEmbedding hn).toAlgebra

theorem reeMarkedRationalClosure_isAlgClosure {n : ℕ} (hn : 1 ≤ n) :
    letI := reeMarkedRationalClosureAlgebra hn
    letI : Module.IsTorsionFree (RatFunc (LaurentTower.Constants n)) (reeGenericClosure n) :=
      (Module.isTorsionFree_iff_algebraMap_injective).mpr
        (reeMarkedRationalClosureEmbedding hn).injective
    IsAlgClosure (RatFunc (LaurentTower.Constants n)) (reeGenericClosure n) := by
  letI := reeMarkedRationalClosureAlgebra hn
  letI : Module.IsTorsionFree (RatFunc (LaurentTower.Constants n)) (reeGenericClosure n) :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr
      (reeMarkedRationalClosureEmbedding hn).injective
  have he : (reeMarkedRationalClosureEmbedding hn).comp
      (reeMarkedRationalInvariantEquiv hn).symm.toRingHom =
        (RingHom.id (reeGenericClosure n)).comp
          (algebraMap (reeInvariantField n) (reeGenericClosure n)) := by
    apply RingHom.ext
    intro x
    simp [reeMarkedRationalClosureEmbedding]
  haveI : Algebra.IsAlgebraic (RatFunc (LaurentTower.Constants n)) (reeGenericClosure n) :=
    Algebra.IsAlgebraic.ringHom_of_comp_eq
      (reeMarkedRationalInvariantEquiv hn).symm.toRingHom
      (RingHom.id (reeGenericClosure n))
      (reeMarkedRationalInvariantEquiv hn).symm.injective Function.surjective_id he
  exact ⟨inferInstance, inferInstance⟩

def reeMarkedGmRadicialClosureEquiv {n : ℕ} (hn : 1 ≤ n) :
    reeGenericClosure n ≃+* reeGenericClosure n :=
  (rationalRelativeFrobeniusClosureFactory (LaurentTower.Constants n) 3 (2 * n + 1)
    (reeGenericClosure n) (reeMarkedRationalClosureEmbedding hn)
    (reeMarkedRationalClosure_isAlgClosure hn)).val

private theorem closureFactory_ringHom
    (k : Type*) [Field k] (p r : ℕ) [ExpChar k p] [PerfectRing k p]
    (Ω : Type*) [Field Ω] [ExpChar Ω p] [PerfectRing Ω p]
    (j : RatFunc k →+* Ω)
    (h : letI := j.toAlgebra
      letI : Module.IsTorsionFree (RatFunc k) Ω :=
        (Module.isTorsionFree_iff_algebraMap_injective).mpr j.injective
      IsAlgClosure (RatFunc k) Ω) :
    (rationalRelativeFrobeniusClosureFactory k p r Ω j h).val.toRingHom.comp j =
      j.comp (rationalRelativeFrobenius k p r).toRingHom := by
  apply RingHom.ext
  intro x
  exact rationalRelativeFrobeniusClosureFactory_restrict k p r Ω j h x

/-- The exact restriction square, stated as a ring-map equality. -/
theorem reeMarkedGmRadicialClosureEquiv_restrict {n : ℕ} (hn : 1 ≤ n) :
    (reeMarkedGmRadicialClosureEquiv hn).toRingHom.comp
      (reeMarkedRationalClosureEmbedding hn) =
        (reeMarkedRationalClosureEmbedding hn).comp
          (rationalRelativeFrobenius (LaurentTower.Constants n) 3 (2 * n + 1)).toRingHom :=
  closureFactory_ringHom (LaurentTower.Constants n) 3 (2 * n + 1)
    (reeGenericClosure n) (reeMarkedRationalClosureEmbedding hn)
    (reeMarkedRationalClosure_isAlgClosure hn)

def reeMarkedRationalGmGeometricPoint {n : ℕ} (hn : 1 ≤ n) :
    Spec (.of (reeGenericClosure n)) ⟶ actualGm n :=
  Spec.map (CommRingCat.ofHom (reeMarkedRationalClosureEmbedding hn)) ≫
    reeStandardGmCanonicalGenericPoint n

theorem reeMarkedRationalGmGeometricPoint_power_fac {n : ℕ} (hn : 1 ≤ n) :
    reeMarkedRationalGmGeometricPoint hn ≫ reeStandardGmPowerMap n =
      Spec.map (CommRingCat.ofHom (reeMarkedGmRadicialClosureEquiv hn).toRingHom) ≫
        reeMarkedRationalGmGeometricPoint hn := by
  have he := reeMarkedGmRadicialClosureEquiv_restrict hn
  rw [reeMarkedRationalGmGeometricPoint, Category.assoc,
    reeStandardGmCanonicalGenericPoint_power_fac, ← Category.assoc,
    ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  apply congrArg (fun φ => Spec.map (CommRingCat.ofHom φ) ≫
    reeStandardGmCanonicalGenericPoint n)
  exact he.symm

end Ree.RationalEquationField
