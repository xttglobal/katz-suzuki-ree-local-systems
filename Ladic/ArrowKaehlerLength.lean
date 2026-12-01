/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.RingTheory.Length

/-! Differential length is invariant under an isomorphism of ring maps.
This transports local algebra computations to scheme stalk maps without
replacing either map by an unspecified algebra structure. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory
universe u
variable {A B A' B' : CommRingCat.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}

def arrowKaehlerMap (a : Arrow.mk f ⟶ Arrow.mk f') :
    CommRingCat.KaehlerDifferential f →ₛₗ[(show B →+* B' from a.right.hom)]
      CommRingCat.KaehlerDifferential f' where
  toFun := CommRingCat.KaehlerDifferential.map a.w
  map_add' := (CommRingCat.KaehlerDifferential.map a.w).hom.map_add
  map_smul' r x := (CommRingCat.KaehlerDifferential.map a.w).hom.map_smul r x

theorem arrowKaehlerMap_d (a : Arrow.mk f ⟶ Arrow.mk f') (b : B) :
    arrowKaehlerMap a (CommRingCat.KaehlerDifferential.d (f := f) b) =
      CommRingCat.KaehlerDifferential.d (f := f') (a.right b) :=
  CommRingCat.KaehlerDifferential.map_d a.w b

set_option backward.isDefEq.respectTransparency false in
theorem arrowKaehlerMap_leftInverse (e : Arrow.mk f ≅ Arrow.mk f') :
    Function.LeftInverse (arrowKaehlerMap e.inv) (arrowKaehlerMap e.hom) := by
  intro x
  have hr (b : B) : e.inv.right (e.hom.right b) = b := by
    exact congrArg (fun a : Arrow.mk f ⟶ Arrow.mk f => a.right b) e.hom_inv_id
  letI := f.hom.toAlgebra
  have hx : x ∈ Submodule.span B (Set.range (_root_.KaehlerDifferential.D A B)) := by
    rw [_root_.KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨b, rfl⟩
    change arrowKaehlerMap e.inv
      (arrowKaehlerMap e.hom (CommRingCat.KaehlerDifferential.d (f := f) b)) = _
    rw [arrowKaehlerMap_d, arrowKaehlerMap_d, hr]
    rfl
  · rw [map_zero, map_zero]
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy]
  · intro r x _ hx
    rw [map_smulₛₗ, map_smulₛₗ]
    change e.inv.right (e.hom.right r) • _ = _
    rw [hr, hx]

theorem arrowKaehlerMap_bijective (e : Arrow.mk f ≅ Arrow.mk f') :
    Function.Bijective (arrowKaehlerMap e.hom) :=
  ⟨(arrowKaehlerMap_leftInverse e).injective,
    (arrowKaehlerMap_leftInverse e.symm).surjective⟩

set_option backward.isDefEq.respectTransparency false in
theorem arrowKaehler_length_eq (e : Arrow.mk f ≅ Arrow.mk f') :
    Module.length B (CommRingCat.KaehlerDifferential f) =
      Module.length B' (CommRingCat.KaehlerDifferential f') := by
  have hs : Function.Surjective e.hom.right.hom := by
    intro b
    refine ⟨e.inv.right b, ?_⟩
    exact congrArg (fun a : Arrow.mk f' ⟶ Arrow.mk f' => a.right b) e.inv_hom_id
  letI : RingHomSurjective (show B →+* B' from e.hom.right.hom) := ⟨hs⟩
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective
      (arrowKaehlerMap e.hom) (arrowKaehlerMap_bijective e))]

end Ladic
