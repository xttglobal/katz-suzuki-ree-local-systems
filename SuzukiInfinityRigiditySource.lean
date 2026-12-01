/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeLaurentPowerRigiditySource
import Ladic.FiniteEtaleFiberExtensionTransport
import Ladic.FiniteEtaleKrullFieldFundamentalGroup

/-! A standard algebraic local geometric point, followed by extension
to a larger algebraically closed geometric field. This allows the same
absolute inertia group to act at a completed geometric point. -/
noncomputable section
namespace Katz.PolynomialFourier
open AlgebraicGeometry CategoryTheory Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k L Ω : Type} [Field k] [Field L] [Field Ω] [IsAlgClosed L] [IsAlgClosed Ω] [Algebra k L]
variable (x : Spec (.of Ω) ⟶ Spec (.of (Polynomial k))) (i : CommRingCat.of L ⟶ CommRingCat.of Ω)

structure AlgebraicLaurentChart (y : Spec (.of L) ⟶ Spec (.of (Polynomial k))) where
  series : LaurentSeries k →ₐ[k] L
  algebraic : Algebra.IsAlgebraic series.fieldRange L
  scalar : kˣ
  evaluation : y = Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k L)
    (algebraMap k L (scalar : k) * series (Ree.RigidityLaurent.parameter k))⁻¹))

structure ExtendedInfinityChart where
  point : Spec (.of L) ⟶ Spec (.of (Polynomial k))
  liesOver : Spec.map i ≫ point = x
  chart : AlgebraicLaurentChart point

namespace ExtendedInfinityChart
variable {x i} (D : ExtendedInfinityChart x i)

omit [IsAlgClosed Ω] [IsAlgClosed L] in
theorem fixesPoint (s : L ≃ₐ[D.chart.series.fieldRange] L) :
    (krullFieldSpecIso s).hom ≫ D.point = D.point := by
  refine (congrArg (fun p => (krullFieldSpecIso s).hom ≫ p) D.chart.evaluation).trans (Eq.trans ?_ D.chart.evaluation.symm)
  change Spec.map (CommRingCat.ofHom s.toRingHom) ≫ Spec.map _ = _
  rw [←Spec.map_comp,←CommRingCat.ofHom_comp]
  apply congrArg (fun g => Spec.map (CommRingCat.ofHom g))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
    exact s.commutes ⟨algebraMap k L c,D.chart.series.fieldRange.algebraMap_mem c⟩
  · simp only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,map_inv₀,map_mul]
    have hc := s.commutes (⟨algebraMap k L (D.chart.scalar : k),D.chart.series.fieldRange.algebraMap_mem _⟩ : D.chart.series.fieldRange)
    have hw := s.commutes (D.chart.series.equivFieldRange (Ree.RigidityLaurent.parameter k))
    exact congrArg Inv.inv (congrArg₂ (·*·) hc hw)

/-- Action of every element of the absolute Galois group of the
Laurent field in the original affine coordinate. -/
def loop (s : L ≃ₐ[D.chart.series.fieldRange] L) : FiniteEtaleFundamentalGroup x :=
  Aut.autMulEquivOfIso (finiteEtaleFiberExtensionTransport D.point i x D.liesOver)
    (finiteEtaleFiberPrecompose D.point (krullFieldSpecIso s) (D.fixesPoint s))

theorem loop_eq_precompose (s : L ≃ₐ[D.chart.series.fieldRange] L)
    (t : Spec (.of Ω) ≅ Spec (.of Ω)) (ht : t.hom ≫ x = x)
    (hs : t.hom ≫ Spec.map i = Spec.map i ≫ (krullFieldSpecIso s).hom) :
    D.loop s = finiteEtaleFiberPrecompose x t ht := by
  let e := finiteEtaleFiberExtensionTransport D.point i x D.liesOver
  apply Iso.ext
  apply NatTrans.ext
  funext Y
  apply ConcreteCategory.hom_ext
  intro p
  obtain ⟨q,rfl⟩ := (e.app Y).toEquiv.surjective p
  change (e.app Y).toEquiv ((finiteEtaleFiberPrecompose D.point _ _).hom.app Y
    ((e.app Y).toEquiv.symm ((e.app Y).toEquiv q))) = _
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  change (e.hom.app Y _).val = t.hom ≫ (e.hom.app Y q).val
  rw [finiteEtaleFiberExtensionTransport_apply,finiteEtaleFiberExtensionTransport_apply]
  change Spec.map i ≫ (krullFieldSpecIso s).hom ≫ q.val = t.hom ≫ Spec.map i ≫ q.val
  rw [←Category.assoc t.hom,hs,Category.assoc]

end ExtendedInfinityChart
end Katz.PolynomialFourier
