/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossEndpoint

/-! Transport physical rigidity from the affine lisse Fourier system to
the Kummer subgroup after filling zero. The only competitor is the
matrix representation of the finite Gross cover. -/

noncomputable section
namespace Ree.RationalEquationField
open Representation Module
set_option autoImplicit false

variable {n : ℕ} {E V : Type} [Field E] [CharZero E]
variable [AddCommGroup V] [Module E V]
variable {C Z ΓA : Type} [CommGroup C] [Group Z] [Group ΓA]
variable (deck : reeFreeGeometricFundamentalGroup n →* C)
variable (zeroInertia : Z →* deck.ker) (fill : deck.ker →* ΓA)

private def pullRep {Γ H E V W : Type*} [Group Γ] [Group H] [Field E]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    {r : Representation E Γ V} {s : Representation E Γ W}
    (e : Representation.Equiv r s) (h : H →* Γ) :
    Representation.Equiv (r.comp h) (s.comp h) :=
  Representation.Equiv.mk e.toLinearEquiv fun x => e.toIntertwiningMap.isIntertwining' (h x)

local notation "ιK" => reeCoverInertiaUp

/-- For the affine lisse realization `rA`, the published physical
rigidity only needs to compare with pushouts of the finite étale Gross
torsor after filling zero. `fill` is the pointed open inclusion. The
factorization of the finite Gross action follows by the inertia criterion
for normalization over the omitted smooth point. -/
theorem reeCoverPhysicalRigidity_of_affine (hn : 1 ≤ n)
    {VA : Type} [AddCommGroup VA] [Module E VA]
    (r : Representation E (reeFreeGeometricFundamentalGroup n) V)
    (rA : Representation E ΓA VA)
    (phase : Representation.Equiv (r.comp deck.ker.subtype) (rA.comp fill))
    (extend : (∀ z, reeFreeGeometricMonodromy n (zeroInertia z : deck.ker) = 1) →
      ∃ gA : ΓA →* ReeMatrixGroup n,
        gA.comp fill = (reeFreeGeometricMonodromy n).comp deck.ker.subtype)
    (physicallyRigid : ∀ gA : ΓA →* ReeMatrixGroup n,
      gA.comp fill = (reeFreeGeometricMonodromy n).comp deck.ker.subtype →
      let sA := (Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n)).comp gA
      Nonempty (Representation.Equiv (rA.comp (fill.comp (ιK n deck)))
        (sA.comp (fill.comp (ιK n deck)))) →
      Nonempty (Representation.Equiv rA sA)) :
    ReeCoverPhysicalRigidity n deck zeroInertia r := by
  intro trivialAtZero matchedAtInfinity
  let mat := Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n)
  let s := reeActualGlobalDegreeDLinearRepresentation (E := E) n
  have ht : ∀ z, reeFreeGeometricMonodromy n (zeroInertia z : deck.ker) = 1 := by
    intro z
    have h := trivialAtZero z
    change mat (reeFreeGeometricMonodromy n (zeroInertia z : deck.ker)) = 1 at h
    rw [← map_one mat] at h
    exact Ladic.matrixRepresentation_injective (matrixDegreeDRep_injective n hn) h
  obtain ⟨gA, hgA⟩ := extend ht
  let sA := mat.comp gA
  have hS : sA.comp fill = s.comp deck.ker.subtype := by
    apply MonoidHom.ext
    intro x
    exact congrArg mat (DFunLike.congr_fun hgA x)
  let f := ιK n deck
  have hLocal : Nonempty (Representation.Equiv (rA.comp (fill.comp f))
      (sA.comp (fill.comp f))) := by
    rw [← MonoidHom.comp_assoc, ← MonoidHom.comp_assoc, hS]
    exact ⟨(pullRep phase f).symm.trans matchedAtInfinity.some⟩
  obtain ⟨global⟩ := physicallyRigid gA hgA hLocal
  rw [← hS]
  exact ⟨phase.trans (pullRep global fill)⟩

end Ree.RationalEquationField
