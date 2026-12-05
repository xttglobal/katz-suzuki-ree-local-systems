/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiLaurentInertiaRigiditySource
import SuzukiInertiaActionRigiditySource
import SuzukiFullInertiaRigiditySource
import Full.Mathlib.IsometricExtensionUses

/-! The full inertia image for the original Suzuki parameter on the
inverse Kummer affine chart. This statement is independent of
coefficients, sheaves, and the finite monodromy candidate. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic Katz.PolynomialFourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
local notation "A" => closureAlgebraicCore n C
local instance freeFullInertiaInst0 : Algebra k A := closureCoreConstants n C
local notation "i" => CommRingCat.ofHom (algebraMap A C.Ω)
local notation "I" => ChartInertia.preserving (B := F) C.value
local notation "iInf" => closureInertiaMap n C
local notation "deck" => closureKummerDeck n C K

private theorem coreSpec_commutes {L Ω : Type} [Field L] [Field Ω]
    {B E : Type} [Field B] [Field E] [Algebra B L] [Algebra E Ω] [IsAlgClosed L] [IsAlgClosed Ω]
    (j : L →+* Ω) (s : L ≃ₐ[B] L) (t : Ω ≃ₐ[E] Ω) (hs : ∀ z,t (j z) = j (s z)) :
    (krullFieldSpecIso t).hom ≫ Spec.map (CommRingCat.ofHom j) =
      Spec.map (CommRingCat.ofHom j) ≫ (krullFieldSpecIso s).hom := by
  change Spec.map (CommRingCat.ofHom t.toRingHom) ≫ _ = _ ≫ Spec.map (CommRingCat.ofHom s.toRingHom)
  rw [←Spec.map_comp,←Spec.map_comp,←CommRingCat.ofHom_comp,←CommRingCat.ofHom_comp]
  exact congrArg (fun g : L →+* Ω => Spec.map (CommRingCat.ofHom g)) (RingHom.ext hs)

/-- Image of Gal(L/k((u))) at the original affine geometric point,
where L is the algebraic closure inside the completed field and 1/u
is the original parameter up to a constant. -/
theorem closureOriginalFullInertiaRange_free (γ : kˣ) :
    ∃ D : ExtendedInfinityChart (closureKummerAffinePoint n C K ≫ affineKummerOriginalMap k n γ) i,
      Set.range D.loop = (closureOriginalInertiaMap n C K subgroup invariance γ).range := by
  obtain ⟨D,_,fixed⟩ := closureOriginalLaurentChart n C K γ
  refine ⟨D,Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨s,rfl⟩
    have hs (y : F) : s.toRingEquiv (D.chart.series y) = D.chart.series y :=
      s.commutes (D.chart.series.equivFieldRange y)
    obtain ⟨hF,hu⟩ := (fixed s.toRingEquiv).mp hs
    let r : A ≃ₐ[F] A := { s.toRingEquiv with commutes' := hF }
    obtain ⟨t,ht⟩ := closureAlgebraicCore_lift_free n C r
    have ha : t.val (closureUpperUnit n C K : C.Ω) = (closureUpperUnit n C K : C.Ω) :=
      (ht (closureUpperCore n C K)).trans (congrArg Subtype.val hu)
    have hk := (closureInertiaKernel n C K t).mpr ((closureUpperPoint_fixed n C K t.val).mpr ha)
    refine ⟨⟨t,hk⟩,?_⟩
    rw [closureOriginalInertia_precompose]
    exact (D.loop_eq_precompose s (krullFieldSpecIso t.val) _
      (coreSpec_commutes (algebraMap A C.Ω) s t.val ht)).symm
  · rintro z ⟨t,rfl⟩
    let r := t.val.val.algebraicClosure
    have hr (a : A) : t.val.val (a : C.Ω) = (r a : C.Ω) := rfl
    have ha := (closureUpperPoint_fixed n C K t.val.val).mp
      ((closureInertiaKernel n C K t.val).mp t.property)
    have hu : r.toRingEquiv (closureUpperCore n C K) = closureUpperCore n C K :=
      Subtype.ext ((hr (closureUpperCore n C K)).symm.trans ha)
    have hs := (fixed r.toRingEquiv).mpr ⟨r.commutes,hu⟩
    let s : A ≃ₐ[D.chart.series.fieldRange] A :=
      { r.toRingEquiv with
        commutes' := fun a => by
          obtain ⟨z,hz⟩ := a.property
          change r.toRingEquiv (a : A) = (a : A)
          rw [←hz]
          exact hs z }
    refine ⟨s,?_⟩
    rw [closureOriginalInertia_precompose]
    exact D.loop_eq_precompose s (krullFieldSpecIso t.val.val) _
      (coreSpec_commutes (algebraMap A C.Ω) s t.val.val hr)

end Suzuki.GrossMonodromy

/-! Generated copy for `Full/SuzukiIntegration`: the declarations above are those of `SuzukiFullInertiaRigiditySource.lean` with `CompleteValuationTheory` / `IsometricAutomorphismExtension` removed and the `_free` replacements threaded through (suffix `_free`). -/
