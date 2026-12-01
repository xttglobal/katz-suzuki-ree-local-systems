/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteFieldNativeFundamentalGaloisEquivalence
public import Ladic.FiniteEtaleArithmeticQuotientTopology
public import Ladic.FiniteFieldKrullFrobeniusDensity
public import Ladic.FiberFunctorProfiniteTopology
public import Mathlib.FieldTheory.Galois.Profinite

/-! The constant-field comparison is topological, and the arithmetic quotient of
a scheme with a rational point is the Krull Galois group. Arithmetic Frobenius
density is derived from the finite-field theorem. The identification of the
kernel with geometric base change remains separate. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Topology AlgebraicGeometry
open scoped Ladic
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {k Ω : Type u} [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω]
  [Algebra k Ω] [Algebra.IsSeparable k Ω] [Normal k Ω] [Algebra.IsIntegral k Ω]

/-- The field fundamental group comparison is a homeomorphism in its
component topology and the Krull topology. -/
def finiteFieldNativeFundamentalGaloisHomeomorph :
    (Ω ≃ₐ[k] Ω) ≃ₜ*
      FiniteEtaleFundamentalGroup (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) := by
  letI : IsGalois k Ω := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  letI : T2Space (FiniteEtaleFundamentalGroup
      (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))) :=
    fiberFunctorAutomorphism_t2 _
  let e := finiteFieldNativeFundamentalGaloisEquivalence (k := k) (Ω := Ω)
  have hc : Continuous e := finiteEtaleKrullFieldFundamentalGroupMap_continuous
  let h := e.toEquiv.toHomeomorphOfContinuousClosed hc hc.isClosedMap
  exact { e with continuous_toFun := hc, continuous_invFun := h.symm.continuous }

variable {X : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) (s : Spec (.of k) ⟶ X) (hsp : s ≫ p = 𝟙 _)

/-- The arithmetic constant quotient is the Galois group of the finite
constants, derived without a supplied quotient comparison. -/
def finiteFieldNativeArithmeticQuotientGaloisHomeomorph :
    (FiniteEtaleFundamentalGroup
        (Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ s) ⧸
      (rationalPointArithmeticFundamentalGroupMap p s hsp
        (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))).ker) ≃ₜ* (Ω ≃ₐ[k] Ω) :=
  (rationalPointArithmeticQuotientHomeomorph p s hsp
    (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))).trans
      finiteFieldNativeFundamentalGaloisHomeomorph.symm

/-- Arithmetic Frobenius generates a dense cyclic subgroup of the
constant quotient. Density is proved. -/
theorem finiteFieldNativeArithmeticQuotient_frobenius_dense :
    Dense (Subgroup.zpowers
      ((finiteFieldNativeArithmeticQuotientGaloisHomeomorph p s hsp).symm
        (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω))).carrier := by
  let e := (finiteFieldNativeArithmeticQuotientGaloisHomeomorph (k := k) (Ω := Ω) p s hsp).symm
  have hd := e.surjective.denseRange.dense_image e.continuous
    (finiteFieldKrullFrobenius_zpowers_dense k Ω)
  apply hd.mono
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
  rw [map_zpow]
  exact Subgroup.zpow_mem_zpowers _ _

end Ladic
