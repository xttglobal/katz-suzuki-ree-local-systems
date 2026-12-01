/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A rational point of a base affine ring has a unique rational lift
when there is exactly one prime above it and its residue degree is one. -/
noncomputable section
namespace Katz.NormalizedCurve
variable {R S k : Type*} [CommRing R] [CommRing S] [Algebra R S] [Field k]

theorem residueDegreeOneLiftTo {K : Type*} [Field K] (i : k →+* K) (ρ : R →+* k) (onto : Function.Surjective ρ)
    (P : Ideal S) [P.IsPrime] [P.LiesOver (RingHom.ker ρ)]
    (only : ∀ J : Ideal S, J.IsPrime → J.LiesOver (RingHom.ker ρ) → J = P)
    (degree : (RingHom.ker ρ).inertiaDeg' P = 1) :
    ∃! ψ : S →+* K, ψ.comp (algebraMap R S) = i.comp ρ := by
  classical
  let p := RingHom.ker ρ
  letI : p.IsMaximal := RingHom.ker_isMaximal_of_surjective ρ onto
  letI : Field (R ⧸ p) := Ideal.Quotient.field p
  let h := (Ideal.inertiaDeg'_algebraMap p P).symm.trans degree
  let a := algebraMap (R ⧸ p) (S ⧸ P)
  let e := RingEquiv.ofBijective a (Module.Free.bijective_algebraMap_of_finrank_eq_one h)
  let c : R ⧸ p ≃+* k := ρ.quotientKerEquivOfSurjective onto
  let ψ := i.comp (c.toRingHom.comp (e.symm.toRingHom.comp (Ideal.Quotient.mk P)))
  have square (r : R) : Ideal.Quotient.mk P (algebraMap R S r) = e (Ideal.Quotient.mk p r) := rfl
  have base : ψ.comp (algebraMap R S) = i.comp ρ := by
    apply RingHom.ext
    intro r
    change i (c (e.symm (Ideal.Quotient.mk P (algebraMap R S r)))) = i (ρ r)
    rw [square, e.symm_apply_apply]
    exact congrArg i (RingHom.quotientKerEquivOfSurjective_apply_mk onto r)
  refine ⟨ψ,base,?_⟩
  intro τ ext
  have over : (RingHom.ker τ).LiesOver p := by
    constructor
    change RingHom.ker ρ = Ideal.comap (algebraMap R S) (RingHom.ker τ)
    ext r
    change ρ r = 0 ↔ τ (algebraMap R S r) = 0
    rw [show τ (algebraMap R S r) = i (ρ r) from RingHom.congr_fun ext r, map_eq_zero i]
  have ker := only (RingHom.ker τ) (RingHom.ker_isPrime τ) over
  let aτ := Ideal.Quotient.lift P τ (fun z hz => RingHom.mem_ker.mp (ker.symm ▸ hz))
  apply RingHom.ext
  intro z
  obtain ⟨b,hb⟩ := e.surjective (Ideal.Quotient.mk P z)
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
  have eq : Ideal.Quotient.mk P (algebraMap R S r) = Ideal.Quotient.mk P z := (square r).trans hb
  calc τ z = aτ (Ideal.Quotient.mk P z) := rfl
       _ = aτ (Ideal.Quotient.mk P (algebraMap R S r)) := congrArg aτ eq.symm
       _ = i (ρ r) := RingHom.congr_fun ext r
       _ = ψ (algebraMap R S r) := (RingHom.congr_fun base r).symm
       _ = ψ z := congrArg (fun x => i (c (e.symm x))) eq

theorem residueDegreeOneLift (ρ : R →+* k) (onto : Function.Surjective ρ)
    (P : Ideal S) [P.IsPrime] [P.LiesOver (RingHom.ker ρ)]
    (only : ∀ J : Ideal S, J.IsPrime → J.LiesOver (RingHom.ker ρ) → J = P)
    (degree : (RingHom.ker ρ).inertiaDeg' P = 1) :
    ∃! ψ : S →+* k, ψ.comp (algebraMap R S) = ρ := by
  simpa only [RingHom.id_comp] using residueDegreeOneLiftTo (RingHom.id k) ρ onto P only degree

end Katz.NormalizedCurve
