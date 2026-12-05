/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiTameLaurentFillingSource
import SuzukiInertiaActionRigiditySource
import SuzukiTamePathFillingSource
import Full.Mathlib.IsometricExtensionUses

/-! The pushforward of a full upper tame-boundary inertia loop along the
marked power cover. Paths can start over the algebraic core and end at
the chosen complete geometric point. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
    (subgroup : ConnectedRegularCoverSubgroup)
local notation "A" => closureAlgebraicCore n C
local instance freeTamePathInst0 : Algebra k A := closureCoreConstants n C
local notation "f" => laurentPowerSchemeMap k (e n)
local notation "Dgm" => closureKummerRigidityDiagram n C K subgroup
local notation "i" => CommRingCat.ofHom (algebraMap A C.Ω)

private theorem localTame_fixed {L : Type} [Field L] [IsAlgClosed L] [Algebra F L] (s : L ≃ₐ[F] L) :
    (krullFieldSpecIso s).hom ≫ tamePoint (Ω := L) («k» := k) = tamePoint (Ω := L) («k» := k) := by
  change _ ≫ Spec.map _ ≫ _ = _
  rw [←Category.assoc,krullFieldSpecIso_base]

private theorem localTame_precompose {L : Type} [Field L] [IsAlgClosed L] [Algebra F L] (s : L ≃ₐ[F] L) :
    nativeInertia («k» := k) (wildInverseCoordinate («k» := k))⁻¹ s =
      finiteEtaleFiberPrecompose _ (krullFieldSpecIso s) (localTame_fixed s) :=
  finiteEtaleBaseChangeFundamentalGroupMap_precompose _ _ _ (krullFieldSpecIso_base s)

theorem closureTamePath_image_free (j : F →ₐ[k] A)
    (hj : inverseBoundaryPoint j ≫ f = coreTame n C)
    (fixes : ∀ (s : A ≃ₐ[j.fieldRange] A) (x : F), s (algebraMap F A x) = algebraMap F A x)
    (path : torusFiber (inverseBoundaryPoint j) ≅ torusFiber K.point.val)
    (s : A ≃ₐ[j.fieldRange] A) :
    ∃ (down : torusFiber (closureTamePoint n C) ≅ torusFiber (closureWildPoint n C))
      (t : ChartInertia.preserving (B := F) C.value),
      (Dgm).cover (Aut.autMulEquivOfIso path (inverseBoundaryLoop j s)) =
        torusBranchMap (wildInverseCoordinate («k» := k))⁻¹ C.value down t := by
  let u := coreTame n C
  let a := inverseBoundaryPoint j
  let r : A ≃ₐ[F] A := { s.toRingEquiv with commutes' := fixes s }
  obtain ⟨t,ht⟩ := closureAlgebraicCore_lift_free n C r
  let e := finiteEtaleFiberExtensionTransport u i (closureTamePoint n C) (closureCoreTame_over n C)
  let p := fillingPathImage f a K.point.val u (closureWildPoint n C) hj K.point.property path
  let down := e.symm ≪≫ p
  refine ⟨down,t,?_⟩
  have ha : fillingPointedMap f a u hj (inverseBoundaryLoop j s) =
      finiteEtaleFiberPrecompose u (krullFieldSpecIso r) (localTame_fixed r) :=
    fillingPointed_precompose f a u hj (krullFieldSpecIso r) (inverseBoundary_fixed j s) (localTame_fixed r)
  have he : Aut.autMulEquivOfIso e (finiteEtaleFiberPrecompose u (krullFieldSpecIso r) (localTame_fixed r)) =
      finiteEtaleFiberPrecompose (closureTamePoint n C) (krullFieldSpecIso t.val) (localTame_fixed t.val) :=
    fillingExtension_precompose u i _ (closureCoreTame_over n C) _ _ _ _ (closureTameRingSpec_lift n C r t.val ht)
  have hpath : e ≪≫ down = p := by
    apply Iso.ext
    change e.hom ≫ e.inv ≫ p.hom = p.hom
    rw [Iso.hom_inv_id_assoc]
  change fillingPointedMap f K.point.val (closureWildPoint n C) K.point.property
      (Aut.autMulEquivOfIso path (inverseBoundaryLoop j s)) =
    Aut.autMulEquivOfIso down (nativeInertia _ t.val)
  rw [fillingPathImage_action,ha,localTame_precompose,←he,←pathAut_trans,hpath]

end Suzuki.GrossMonodromy

/-! Generated copy for `Full/SuzukiIntegration`: the declarations above are those of `SuzukiTamePathFillingSource.lean` with `CompleteValuationTheory` / `IsometricAutomorphismExtension` removed and the `_free` replacements threaded through (suffix `_free`). -/
