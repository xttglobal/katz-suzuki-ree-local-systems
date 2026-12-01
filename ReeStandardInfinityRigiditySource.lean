/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeLaurentRigiditySource
import ReeLaurentPowerRigiditySource

/-! A standard pointed model for the entire inertia group of infinity on
the affine line over an algebraically closed field. The complete local
field is k((w)), the affine coordinate is a nonzero constant times w⁻¹,
and the geometric field is an algebraic closure of that completed field. -/
noncomputable section
namespace Katz.PolynomialFourier
open CategoryTheory AlgebraicGeometry Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {k K L : Type} [Field k] [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] [Algebra k L]

structure InfinityChart (x : Spec (.of K) ⟶ Spec (.of (Polynomial k))) (i : CommRingCat.of K ⟶ CommRingCat.of L) where
  series : LaurentSeries k →ₐ[k] L
  algebraic : Algebra.IsAlgebraic series.fieldRange L
  scalar : kˣ
  evaluation : Spec.map i ≫ x=Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k L)
    (algebraMap k L (scalar : k)*series (Ree.RigidityLaurent.parameter k))⁻¹))

namespace InfinityChart
variable {x : Spec (.of K) ⟶ Spec (.of (Polynomial k))} {i : CommRingCat.of K ⟶ CommRingCat.of L}
variable (C : InfinityChart x i)

omit [IsAlgClosed K] [IsAlgClosed L] in
theorem fixed (s : L ≃ₐ[C.series.fieldRange] L) :
    (Scheme.Spec.mapIso s.toRingEquiv.toCommRingCatIso.op).hom ≫ Spec.map i ≫ x=Spec.map i ≫ x := by
  rw [C.evaluation]
  change Spec.map (CommRingCat.ofHom s.toRingEquiv.toRingHom) ≫ Spec.map _=_
  rw [←Spec.map_comp,←CommRingCat.ofHom_comp]
  apply congrArg (fun g => Spec.map (CommRingCat.ofHom g))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
    exact s.commutes ⟨algebraMap k L c,C.series.fieldRange.algebraMap_mem c⟩
  · simp only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,map_inv₀,map_mul]
    have hc := s.commutes (⟨algebraMap k L (C.scalar : k),C.series.fieldRange.algebraMap_mem _⟩ : C.series.fieldRange)
    have hp := s.commutes (C.series.equivFieldRange (Ree.RigidityLaurent.parameter k))
    exact congrArg Inv.inv (congrArg₂ (·*·) hc hp)

def loop (s : L ≃ₐ[C.series.fieldRange] L) : FiniteEtaleFundamentalGroup x :=
  Ree.RigidityInertia.fieldLoop x i (Spec.map i ≫ x) rfl
    (Scheme.Spec.mapIso s.toRingEquiv.toCommRingCatIso.op) (C.fixed s)

end InfinityChart
end Katz.PolynomialFourier
