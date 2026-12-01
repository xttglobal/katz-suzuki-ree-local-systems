/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleGeometricFiber
public import Ladic.TorsorFiberMonodromy
public import Ree.GrossFreeTorsor
public import Ree.GrossInvariantField

/-! The monodromy map of the free Ree torsor, from automorphisms of the
finite-étale geometric fiber functor. The source is defined from schemes
and a geometric point; it is not replaced by the Ree group. Surjectivity
and the Gm / Deligne-Lusztig identification are separate. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic

def reeFreeFiniteEtaleObject (n : ℕ) :
    FiniteEtaleOver (reeFreeBaseOpen n).toScheme :=
  MorphismProperty.Over.mk ⊤ (reeFreeCover n) ⟨inferInstance, inferInstance⟩

def reeFreeFiniteEtaleDeckAction (n : ℕ) :
    ReeMatrixGroup n →* Aut (reeFreeFiniteEtaleObject n) where
  toFun g := MorphismProperty.Over.isoMk (reeFreeAction n g)
    (reeFreeActionHom_cover n g)
  map_one' := by
    apply Iso.ext
    apply MorphismProperty.Over.Hom.ext
    exact reeFreeActionHom_one n
  map_mul' g h := by
    apply Iso.ext
    apply MorphismProperty.Over.Hom.ext
    exact reeFreeActionHom_mul n g h

variable (n : ℕ) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (p : Spec (.of Ω) ⟶ (reeFreeSourceOpen n).toScheme)

def reeFreeFiberBasePoint : Spec (.of Ω) ⟶ (reeFreeBaseOpen n).toScheme :=
  p ≫ reeFreeCover n

def reeFreeFiberPoint :
    (finiteEtaleGeometricFiber (reeFreeFiberBasePoint n p)).obj
      (reeFreeFiniteEtaleObject n) := ⟨p, rfl⟩

theorem reeFreeFiniteEtaleFiber_regular : Function.Bijective
    (fun g : ReeMatrixGroup n =>
      (finiteEtaleGeometricFiber (reeFreeFiberBasePoint n p)).map
        (reeFreeFiniteEtaleDeckAction n g).hom (reeFreeFiberPoint n p)) := by
  constructor
  · intro g h he
    have he' : p ≫ reeFreeActionHom n g = p ≫ reeFreeActionHom n h :=
      congrArg Subtype.val he
    have he'' : (p ≫ (reeFreeSourceOpen n).ι) ≫ (matrixCurveAction n g).hom =
        (p ≫ (reeFreeSourceOpen n).ι) ≫ (matrixCurveAction n h).hom := by
      simpa only [Category.assoc, reeFreeActionHom_fac] using
        congrArg (fun t => t ≫ (reeFreeSourceOpen n).ι) he'
    have hh : h⁻¹ * g = 1 := reeFreeCover_no_fixed_testPoint n p (h⁻¹ * g) (by
      rw [map_mul, map_inv]
      change (p ≫ (reeFreeSourceOpen n).ι) ≫
        ((matrixCurveAction n g).hom ≫ (matrixCurveAction n h).inv) = _
      rw [← Category.assoc, he'', Category.assoc, Iso.hom_inv_id, Category.comp_id])
    exact (inv_mul_eq_one.mp hh).symm
  · intro r
    obtain ⟨g, hg⟩ := reeFreeAction_fieldPoint_transitive n Ω p r.val r.property
    exact ⟨g, Subtype.ext hg.symm⟩

def reeFreeTorsorMonodromy :
    FiniteEtaleFundamentalGroup (reeFreeFiberBasePoint n p) →* ReeMatrixGroup n :=
  torsorFiberMonodromy (finiteEtaleGeometricFiber (reeFreeFiberBasePoint n p))
    (reeFreeFiniteEtaleObject n) (reeFreeFiniteEtaleDeckAction n)
    (reeFreeFiberPoint n p) (reeFreeFiniteEtaleFiber_regular n p)

theorem reeFreeTorsorMonodromy_fiber (α :
    FiniteEtaleFundamentalGroup (reeFreeFiberBasePoint n p)) :
    (α.hom.app (reeFreeFiniteEtaleObject n) (reeFreeFiberPoint n p)).val =
      p ≫ reeFreeActionHom n (reeFreeTorsorMonodromy n p α)⁻¹ := by
  change _ = (torsorFiberEquiv
    (finiteEtaleGeometricFiber (reeFreeFiberBasePoint n p))
    (reeFreeFiniteEtaleObject n) (reeFreeFiniteEtaleDeckAction n)
    (reeFreeFiberPoint n p) (reeFreeFiniteEtaleFiber_regular n p)
    (reeFreeTorsorMonodromy n p α)⁻¹).val
  simp only [reeFreeTorsorMonodromy, torsorFiberMonodromy_apply, inv_inv,
    Equiv.apply_symm_apply]

end Ree.RationalEquationField
