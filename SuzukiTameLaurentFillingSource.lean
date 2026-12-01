/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiAffineInertiaFillingSource
import SuzukiKummerChartRigiditySource
import ReeFullInertiaRigiditySource

/-! A local Laurent parameter on the Kummer line at b⁻¹=0.
The chosen upper boundary point maps to the standard tame Gross point
on the algebraic core. Every upper local automorphism fixes the lower
Laurent field, and has a valuation-preserving lift to the completion. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic Ree.RigidityLaurent
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
local notation "A" => closureAlgebraicCore n C
local instance : Algebra k A := closureCoreConstants n C

def closureCoreLaurentMap : F →ₐ[k] A :=
  { algebraMap F A with commutes' := fun _ => rfl }

abbrev coreTame := tamePoint (Ω := A) («k» := GeometricConstants)

private theorem boundaryPoint_power (j : F →ₐ[k] A)
    (hj : ∀ y,j (powerChart k (e n) (e_pos n) y) = closureCoreLaurentMap n C y) :
    inverseBoundaryPoint j ≫ laurentPowerSchemeMap k (e n) = coreTame n C := by
  have hp := hj (parameter k)
  rw [powerChart_parameter,map_pow] at hp
  change (Spec.map _ ≫ Spec.map _) ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [←Spec.map_comp,←Spec.map_comp,←Spec.map_comp,←CommRingCat.ofHom_comp,
    ←CommRingCat.ofHom_comp,←CommRingCat.ofHom_comp]
  apply congrArg (fun r : LaurentPolynomial k →+* A => Spec.map (CommRingCat.ofHom r))
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial k))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_C,
      laurentPowerRingHom,LaurentPolynomial.eval₂_C]
    exact j.commutes c
  · simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_X,
      laurentPowerRingHom_variable,map_pow,LaurentPolynomial.eval₂_T,zpow_one,Units.val_inv_eq_inv_val,
      map_inv₀]
    rw [inv_pow]
    change (j (localParameter k) ^ e n)⁻¹ = (closureCoreLaurentMap n C (localParameter k))⁻¹
    rw [localParameter_eq_single]
    exact congrArg Inv.inv hp

theorem closureTameBoundaryChart :
    ∃ j : F →ₐ[k] A, Algebra.IsAlgebraic j.fieldRange A ∧
      inverseBoundaryPoint j ≫ laurentPowerSchemeMap k (e n) = coreTame n C ∧
      ∀ (s : A ≃ₐ[j.fieldRange] A) (x : F),s (algebraMap F A x) = algebraMap F A x := by
  obtain ⟨j,hj⟩ := extend_powerChart (e n) (e_pos n) (closureCoreLaurentMap n C)
  have mem (x : F) : algebraMap F A x ∈ j.fieldRange :=
    ⟨powerChart k (e n) (e_pos n) x,hj x⟩
  exact ⟨j,algebraic_larger (B := F) j.fieldRange.toSubfield mem,boundaryPoint_power n C j hj,
    fun s x => s.commutes ⟨_,mem x⟩⟩

theorem closureCoreTame_over :
    Spec.map (CommRingCat.ofHom (algebraMap A C.Ω)) ≫ coreTame n C = closureTamePoint n C := by
  change Spec.map _ ≫ Spec.map _ ≫ _ = Spec.map _ ≫ _
  rw [←Category.assoc,←Spec.map_comp,←CommRingCat.ofHom_comp]
  rfl

theorem closureTameRingSpec_lift {B : Type} [Field B] [Algebra B A]
    (s : A ≃ₐ[B] A) (t : C.Ω ≃ₐ[F] C.Ω) (lift : ∀ a : A,t (a : C.Ω) = (s a : C.Ω)) :
    (krullFieldSpecIso t).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A C.Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap A C.Ω)) ≫ (krullFieldSpecIso s).hom := by
  change Spec.map (CommRingCat.ofHom t.toRingHom) ≫ _ = _ ≫ Spec.map (CommRingCat.ofHom s.toRingHom)
  rw [←Spec.map_comp,←Spec.map_comp,←CommRingCat.ofHom_comp,←CommRingCat.ofHom_comp]
  exact congrArg (fun r : A →+* C.Ω => Spec.map (CommRingCat.ofHom r)) (RingHom.ext lift)

end Suzuki.GrossMonodromy
