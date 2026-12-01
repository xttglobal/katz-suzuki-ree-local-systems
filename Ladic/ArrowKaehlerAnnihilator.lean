/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ArrowKaehlerLength
public import Mathlib.RingTheory.Ideal.Maps

/-! Intrinsic differential annihilators commute with isomorphisms of ring maps. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory
universe u

theorem semilinear_annihilator_map {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (e : R ≃+* S) (g : M →ₛₗ[e.toRingHom] N) (hg : Function.Bijective g) :
    (Module.annihilator R M).map e = Module.annihilator S N := by
  apply Ideal.ext
  intro s
  obtain ⟨r, rfl⟩ := e.surjective s
  rw [Ideal.apply_mem_of_equiv_iff, Module.mem_annihilator, Module.mem_annihilator]
  constructor
  · intro h n
    obtain ⟨m, rfl⟩ := hg.surjective n
    change e.toRingHom r • g m = 0
    rw [← g.map_smulₛₗ, h, g.map_zero]
  · intro h m
    apply hg.injective
    rw [g.map_smulₛₗ, g.map_zero]
    exact h (g m)

def arrowKaehlerAnnihilator {A B : CommRingCat.{u}} (f : A ⟶ B) : Ideal B :=
  Module.annihilator B (CommRingCat.KaehlerDifferential f)

set_option backward.isDefEq.respectTransparency false in
theorem arrowKaehlerAnnihilator_map {A B A' B' : CommRingCat.{u}}
    {f : A ⟶ B} {f' : A' ⟶ B'} (e : Arrow.mk f ≅ Arrow.mk f') :
    (arrowKaehlerAnnihilator f).map e.hom.right.hom = arrowKaehlerAnnihilator f' := by
  let er : B ≃+* B' := (Arrow.rightFunc.mapIso e).commRingCatIsoToRingEquiv
  exact semilinear_annihilator_map er (arrowKaehlerMap e.hom) (arrowKaehlerMap_bijective e)

end Ladic
