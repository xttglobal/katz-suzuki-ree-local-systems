/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiKatzOriginalAffineEndpoint

/-! The inertia map used in the Suzuki rigidity diagram acts by the
field automorphism on the inverse Kummer affine chart. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
local notation "I" => ChartInertia.preserving (B := F) C.value
local notation "iInf" => closureInertiaMap n C
local notation "deck" => closureKummerDeck n C K
local notation "Dgm" => closureKummerRigidityDiagram n C K subgroup
local notation "x" => closureWildPoint n C

private theorem nativePointed_precompose {X : Scheme} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (p : Spec (.of Ω) ⟶ X) (Y : FiniteEtaleOver X) (q : (finiteEtaleGeometricFiber p).obj Y)
    (t : Spec (.of Ω) ≅ Spec (.of Ω)) (hq : t.hom ≫ q.val = q.val) (hp : t.hom ≫ p = p) :
    nativePointedCoverFundamentalMap p Y q (finiteEtaleFiberPrecompose q.val t hq) =
      finiteEtaleFiberPrecompose p t hp := by
  obtain ⟨q,h⟩ := q
  subst p
  exact finiteEtaleBaseChangeFundamentalGroupMap_precompose _ q t hq

theorem closureWildPoint_fixed (s : I) : (krullFieldSpecIso s.val).hom ≫ x = x := by
  change _ ≫ (Spec.map _ ≫ _) = _
  rw [←Category.assoc,krullFieldSpecIso_base]

theorem closureInertia_precompose (s : I) : iInf s =
    finiteEtaleFiberPrecompose x (krullFieldSpecIso s.val) (closureWildPoint_fixed n C s) :=
  finiteEtaleBaseChangeFundamentalGroupMap_precompose _ _ _ (krullFieldSpecIso_base s.val)

theorem closureInertiaKernel (s : I) :
    s ∈ ((deck).comp iInf).ker ↔ (krullFieldSpecIso s.val).hom ≫ K.point.val = K.point.val := by
  let fibre := torusFiber x
  let B := torsorFiberEquiv fibre (kummerCover k n) K.action K.point K.regular
  have hp : B 1 = K.point := by
    change fibre.map (K.action 1).hom K.point = _
    rw [map_one]
    change fibre.map (𝟙 _) K.point = _
    rw [fibre.map_id]
    rfl
  change (B.symm ((iInf s).hom.app _ K.point))⁻¹ = 1 ↔ _
  rw [closureInertia_precompose,inv_eq_one,←hp,Equiv.symm_apply_eq]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

abbrev closureOriginalInertiaMap (γ : kˣ) :=
  (closureAffinePowerEquiv n C K invariance γ).toMonoidHom.comp
    ((Dgm).fillKernel.comp (kummerInertia deck iInf))

theorem closureOriginalInertia_precompose (γ : kˣ) (g : ((deck).comp iInf).ker) :
    closureOriginalInertiaMap n C K subgroup invariance γ g =
      finiteEtaleFiberPrecompose (closureKummerAffinePoint n C K ≫ affineKummerOriginalMap k n γ)
        (krullFieldSpecIso g.val.val) (by
          have h := (closureInertiaKernel n C K g.val).mp g.property
          change _ ≫ (K.point.val ≫ _) ≫ _ = _
          rw [←Category.assoc,←Category.assoc,h]) := by
  have h := (closureInertiaKernel n C K g.val).mp g.property
  let up := finiteEtaleFiberPrecompose K.point.val (krullFieldSpecIso g.val.val) h
  have cov : (Dgm).cover up = iInf g.val :=
    (nativePointed_precompose x _ _ _ h (closureWildPoint_fixed n C g.val)).trans
      (closureInertia_precompose n C g.val).symm
  have hid : (Dgm).identify up = kummerInertia deck iInf g := by
    apply Subtype.ext
    exact (DFunLike.congr_fun (Dgm).overCover up).trans cov
  have hq : (Dgm).identify.symm (kummerInertia deck iInf g) = up := by rw [←hid,MulEquiv.symm_apply_apply]
  change finiteEtaleBaseChangeFundamentalGroupMap _ _ (finiteEtaleBaseChangeFundamentalGroupMap
    (inverseKummerAffineInclusion k) K.point.val ((Dgm).identify.symm (kummerInertia deck iInf g))) = _
  rw [hq]
  change finiteEtaleBaseChangeFundamentalGroupMap _ _ (finiteEtaleBaseChangeFundamentalGroupMap
    (inverseKummerAffineInclusion k) K.point.val (finiteEtaleFiberPrecompose _ _ _)) = _
  rw [finiteEtaleBaseChangeFundamentalGroupMap_precompose,finiteEtaleBaseChangeFundamentalGroupMap_precompose]

end Suzuki.GrossMonodromy
