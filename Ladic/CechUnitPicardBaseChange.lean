/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CechUnitDescentArbitraryBaseChange
public import Ladic.CechUnitInverse
public import Mathlib.RingTheory.PicardGroup

/-! The Picard class of an effectively descended unit cocycle commutes
with arbitrary base change. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A]

theorem CechUnitCocycle.inverse_baseChange (g : CechUnitCocycle R S) :
    (g.inverse R S).baseChange R S A = (g.baseChange R S A).inverse A (A ⊗[R] S) := by
  have hext (g g' : CechUnitCocycle A (A ⊗[R] S)) (h : g.unit = g'.unit) : g = g' := by
    cases g
    cases g'
    cases h
    rfl
  apply hext
  change Units.map (cechUnitBaseChangeMap R S A).toMonoidHom g.unit⁻¹ =
    (Units.map (cechUnitBaseChangeMap R S A).toMonoidHom g.unit)⁻¹
  exact map_inv _ _

variable [Module.FaithfullyFlat R S]

/-- The class in the Picard group, using the descended module and its
proved invertibility. -/
def cechUnitPicardClass (g : CechUnitCocycle R S) : CommRing.Pic R := by
  letI := cechUnitDescendedModule_invertible R S g
  exact CommRing.Pic.mk R (cechUnitDescendedModule R S g)

theorem cechUnitPicardClass_baseChange (g : CechUnitCocycle R S) :
    CommRing.Pic.mapAlgebra R A (cechUnitPicardClass R S g) =
      cechUnitPicardClass A (A ⊗[R] S) (g.baseChange R S A) := by
  let D := cechUnitDescendedModule R S g
  let D' := cechUnitDescendedModule A (A ⊗[R] S) (g.baseChange R S A)
  letI : Module.Invertible R D := cechUnitDescendedModule_invertible R S g
  letI : Module.Invertible A D' := cechUnitDescendedModule_invertible A (A ⊗[R] S) _
  change CommRing.Pic.mk A (A ⊗[R] (CommRing.Pic.mk R D)) = CommRing.Pic.mk A D'
  exact CommRing.Pic.mk_eq_mk_iff.mpr
    ⟨(AlgebraTensorModule.congr (LinearEquiv.refl A A)
      (CommRing.Pic.mk.linearEquiv R D)).trans
      (cechUnitDescentArbitraryBaseChangeEquiv R S A g)⟩

end Ladic
