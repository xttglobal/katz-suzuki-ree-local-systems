/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTorusIntegralSource
import Mathlib.RingTheory.Unramified.Dedekind
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-! The affine chart is the integral closure of the Laurent polynomial
ring in the plane function field. Every quotient-field automorphism
therefore restricts to an automorphism of the chart. -/
noncomputable section
namespace Suzuki.GrossPlane
open Polynomial IntermediateField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem fraction_of_generators {A L k : Type} [CommRing A] [IsDomain A] [Field L] [Field k]
    [Algebra k L] [Algebra A L] (inj : Function.Injective (algebraMap A L))
    (C : ∀ a : k, ∃ b : A, algebraMap A L b = algebraMap k L a)
    (generates : ∀ D : IntermediateField k L, (∀ b : A, algebraMap A L b ∈ D) → D = ⊤) :
    IsFractionRing A L := by
  let f : FractionRing A →ₐ[A] L := IsFractionRing.liftAlgHom (g := Algebra.ofId A L) inj
  let V := f.toRingHom.fieldRange
  have hb (b : A) : algebraMap A L b ∈ V := ⟨algebraMap A _ b,f.commutes b⟩
  let D := V.toIntermediateField (fun a => by obtain ⟨b,h⟩ := C a; exact h ▸ hb b)
  have top := generates D hb
  apply IsFractionRing.of_algEquiv (R := A) (K := FractionRing A)
  exact AlgEquiv.ofBijective f ⟨f.injective,fun x => (show x ∈ D by rw [top]; trivial)⟩

local notation "k" => GeometricConstants
local notation "T" => LaurentPolynomial k
local notation "t₀" => inverseTorusUnit k
variable (n : ℕ)
local notation "Q" => quotientField n
local notation "K" => FieldModel n
local notation "U₀" => EtaleMonicEquation.Ring (uStage n t₀)
local notation "R₀" => EtaleMonicEquation.Ring (rStage n t₀)
local notation "S" => EtaleMonicEquation.Ring (zStage n t₀)
local instance : Algebra T Q := torusGenericAlgebra n
local instance : Algebra T K := torusPlaneAlgebra n

abbrev chartPlaneAlgebra : Algebra S K := (evalZStage n).toRingHom.toAlgebra
local instance : Algebra S K := chartPlaneAlgebra n
instance chartPlaneTower : IsScalarTower T S K := IsScalarTower.of_algebraMap_eq fun a => ((evalZStage n).commutes a).symm

private theorem generic_constant (a : k) : algebraMap T Q (LaurentPolynomial.C a) = algebraMap k Q a :=
  LaurentPolynomial.eval₂_C ..

instance torusFractionField : IsFractionRing T Q := by
  apply fraction_of_generators («k» := k) (torusGeneric_injective n) (fun a => ⟨_,generic_constant n a⟩)
  intro D hD
  have hbase : baseCoordinate n ∈ D := torusGeneric_coordinate n ▸ hD (t₀ : T)
  let a := (quotientMap n).equivFieldRange
  have hx : RatFunc.X ∈ D.comap a.toAlgHom := hbase
  have htop : D.comap a.toAlgHom = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X («K» := k)]
    exact adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
  apply top_unique
  intro b _
  obtain ⟨z,rfl⟩ := a.surjective b
  exact (show z ∈ D.comap a.toAlgHom by rw [htop]; trivial)

instance chartFractionField : IsFractionRing S K := by
  apply fraction_of_generators («k» := k) (evalZStage_injective n)
  · intro a
    refine ⟨algebraMap T S (LaurentPolynomial.C a),?_⟩
    rw [←IsScalarTower.algebraMap_apply T S K]
    exact (congrArg (algebraMap Q K) (generic_constant n a)).trans ((IsScalarTower.algebraMap_apply k Q K a).symm)
  · intro D hD
    apply top_unique
    rw [←coordinates_generate n]
    apply adjoin_le_iff.mpr
    exact Set.insert_subset (evalZStage_R n ▸ hD _) (Set.singleton_subset_iff.mpr (evalZStage_Z n ▸ hD _))

instance chartFinite : Module.Finite T S := by
  letI : Module.Finite T R₀ := Module.Finite.trans U₀ _
  exact Module.Finite.trans R₀ _

instance chartEtale : Algebra.Etale T S := by
  letI : Algebra.Etale T R₀ := Algebra.Etale.comp T U₀ R₀
  exact Algebra.Etale.comp T R₀ S

instance chartDedekind : IsDedekindDomain S := by
  letI : IsDedekindDomain T := IsLocalization.isDedekindDomain k[X]
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero : (X : k[X]) ≠ 0)) T
  exact isDedekindDomain.of_formallyUnramified T S

instance chartIntegralClosure : IsIntegralClosure S T K := IsIntegralClosure.of_isIntegrallyClosed S T K

instance planeFiniteDimensional : FiniteDimensional Q K := .of_finrank_pos (by
  rw [quotient_degree]
  have hq := q_gt_one n
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)) (by omega))

def restrictPlaneAutomorphism : (K ≃ₐ[Q] K) ≃* (S ≃ₐ[T] S) := galRestrict T Q K S

theorem restrictPlaneAutomorphism_apply (g : K ≃ₐ[Q] K) (x : S) :
    evalZStage n (restrictPlaneAutomorphism n g x) = g (evalZStage n x) :=
  algebraMap_galRestrict_apply T g x

end Suzuki.GrossPlane
