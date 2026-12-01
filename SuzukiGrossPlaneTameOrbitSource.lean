/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyTame
import SuzukiGrossMonodromyRamification

/-! At any chosen local geometric point of a regular cover, the size
of its inertia orbit equals the order of the monodromy image at any
common point, for every choice of path. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory AlgebraicGeometry Ladic GrossMonodromy Suzuki.ChartInertia
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Orbit
universe u v₀
variable {C : Type u} [Category.{v₀} C] {F E : C ⥤ Type} {G A : Type} [Group G] [Group A]
    (Y : C) (deck : G →* Aut Y) (p : F.obj Y)
    (regular : Function.Bijective (fun g => F.map (deck g).hom p)) (path : E ≅ F)
    (v : A →* Aut E) (y : E.obj Y)
theorem transportedOrbitCard : Nat.card ((torsorFiberMonodromy F Y deck p regular).comp
    ((Aut.autMulEquivOfIso path).toMonoidHom.comp v)).range =
    Nat.card {z : E.obj Y // ∃ s : A, (v s).hom.app Y y = z} := by
  let I := (Aut.autMulEquivOfIso path).toMonoidHom.comp v
  let r := torsorFiberMonodromy F Y deck p regular
  let e := torsorFiberEquiv F Y deck p regular
  let b := (path.app Y).toEquiv
  let h := e.symm (b y)
  let d := (Equiv.inv G).trans ((Equiv.mulLeft h).trans (e.trans b.symm))
  have action (s : A) : d ((r.comp I) s) = (v s).hom.app Y y := by
    apply b.injective
    change b (b.symm (e (h * ((torsorFiberTranslation F Y deck p regular (I s))⁻¹)⁻¹))) = _
    rw [b.apply_symm_apply,inv_inv,←torsorFiberTranslation_action]
    change (I s).hom.app Y (e (e.symm (b y))) = _
    rw [e.apply_symm_apply]
    change b ((v s).hom.app Y (b.symm (b y))) = _
    rw [b.symm_apply_apply]
  apply Nat.card_congr
  refine Equiv.subtypeEquiv d (fun g => ?_)
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s,(action s).symm⟩
  · rintro ⟨s,hs⟩
    exact ⟨s,d.injective ((action s).trans hs)⟩
end Orbit

variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra k K] [Algebra K Ω]
    (u w : Kˣ) (v : Valuation Ω NNReal) (n : ℕ) (Y : FiniteEtaleOver (multiplicativeLine k))
    (deck : G n →* Aut Y) (p : (torusFiber (descendedPoint (k := k) (Ω := Ω) w)).obj Y)
    (regular : torsorRegular _ Y deck p)
    (path : torusFiber (descendedPoint (k := k) (Ω := Ω) u) ≅ torusFiber (descendedPoint (k := k) (Ω := Ω) w))
    (y : (torusFiber (descendedPoint (k := k) (Ω := Ω) u)).obj Y)

theorem geometricComponentOrder (orbits : CompleteFibreInertiaOrbits (k := k) u v) :
    Nat.card ((nativeGrossQuotient n w Y deck p regular).comp (torusBranchMap u v path)).range =
    Nat.card {z : (torusFiber (descendedPoint (k := k) (Ω := Ω) u)).obj Y //
      Set.range (completedFibrePoint u Y y).val = Set.range (completedFibrePoint u Y z).val} := by
  exact (transportedOrbitCard Y deck p regular path (chartInertiaToGeometric (k := k) u (preserving (B := K) v)) y).trans
    (Nat.card_congr (Equiv.subtypeEquivRight (fun z => (orbits Y y z).symm)))

end Suzuki.GrossPlane
