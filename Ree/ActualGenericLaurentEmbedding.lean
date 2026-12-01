/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleFiberFieldExtension
public import Ree.ActualFreeTorsorMonodromySurjective
public import Ree.ActualLaurentInertiaMonodromy

/-! Compare the global generic geometric point and the Laurent closure
point of the original free Ree cover. The embedding of fields is
constructed using the algebraic closure universal property; all
finite-etale fiber components are proved bijective by the geometric
field-extension theorem. This supplies the corrected local-to-global map
without a section of the finite Borel quotient. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

instance reeLaurentClosureEquationAlgebra (n : ℕ) :
    Algebra (embeddedField n) (reeLaurentClosure n) :=
  (reeEquationToLaurentClosure n).toAlgebra

instance reeLaurentClosureEquationSMul (n : ℕ) :
    SMul (embeddedField n) (reeLaurentClosure n) :=
  (reeLaurentClosureEquationAlgebra n).toSMul

def liftAlgebraicClosure {K L : Type} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed L] : AlgebraicClosure K →ₐ[K] L :=
  IsAlgClosed.lift (R := K) (S := AlgebraicClosure K) (M := L)

private theorem spec_algHom_triangle {K S L : Type} [CommRing K] [CommRing S]
    [CommRing L] [Algebra K S] [Algebra K L] (f : S →ₐ[K] L) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K S)) =
        Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  rw [← Spec.map_comp]
  apply congrArg (fun t : CommRingCat.of K ⟶ CommRingCat.of L => Spec.map t)
  apply CommRingCat.hom_ext
  exact f.comp_algebraMap

def reeGenericToLaurentClosure (n : ℕ) :
    reeGenericClosure n →ₐ[embeddedField n] reeLaurentClosure n :=
  liftAlgebraicClosure (K := embeddedField n) (L := reeLaurentClosure n)

theorem reeGenericToLaurentClosure_freePoint (n : ℕ) :
    Spec.map (CommRingCat.ofHom (reeGenericToLaurentClosure n).toRingHom) ≫
      reeFreeGenericPoint n = reeLaurentFreePoint n := by
  apply (cancel_mono (reeFreeSourceOpen n).ι).mp
  rw [Category.assoc, reeFreeGenericPoint_fac]
  change Spec.map (CommRingCat.ofHom (reeGenericToLaurentClosure n).toRingHom) ≫
      reeFreeGenericCurvePoint n =
    reeFreeFieldPoint n (reeEquationToLaurentClosure n) ≫ (reeFreeSourceOpen n).ι
  rw [reeFreeFieldPoint_fac]
  change Spec.map (CommRingCat.ofHom (reeGenericToLaurentClosure n).toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (embeddedField n) (reeGenericClosure n))) ≫
        equationGenericPoint n) =
    Spec.map (CommRingCat.ofHom (reeEquationToLaurentClosure n)) ≫ equationGenericPoint n
  rw [← Category.assoc, spec_algHom_triangle]
  rfl

theorem reeGenericToLaurentClosure_freeBase (n : ℕ) :
    Spec.map (CommRingCat.ofHom (reeGenericToLaurentClosure n).toRingHom) ≫
      reeFreeFiberBasePoint n (reeFreeGenericPoint n) =
    reeFreeFiberBasePoint n (reeLaurentFreePoint n) := by
  rw [reeFreeFiberBasePoint, ← Category.assoc, reeGenericToLaurentClosure_freePoint]
  rfl

end Ree.RationalEquationField
