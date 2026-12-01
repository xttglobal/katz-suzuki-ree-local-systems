/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixFaithful
public import Ree.MatrixRestriction

@[expose] public noncomputable section

/-! # The lower bound q²-q+1 for nontrivial Ree representations

The proof uses the concrete Borel module and its nontrivial determinant.
Existence of a full-group representation attaining the bound is.
-/

namespace Ree

open Representation Module

variable (n : ℕ) (hn : 1 ≤ n)
  {E V : Type} [Field E] [CharZero E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [Fintype (ReeField n)]
  (ψ : AddChar (ReeField n) E) (hψ : ψ.IsPrimitive)

include hn hψ

theorem matrixGroup_finrank_ge_D_of_faithful
    (ρ : Representation E (ReeMatrixGroup n) V) (hρ : Function.Injective ρ) :
    D n ≤ finrank E V := by
  classical
  let τ := ρ.comp (matrixGroupBorel n)
  have ht : Function.Injective τ := hρ.comp (matrixGroupBorel_injective n)
  obtain ⟨f,hf⟩ := borel_exists_surjective_intertwiner n ψ hψ τ
    (borel_central_action_of_faithful n τ ht)
  have hle := LinearMap.finrank_le_finrank_of_surjective hf
  rw [borelRepresentation_finrank] at hle
  rw [D_sub_one]
  by_contra hh
  have heq : finrank E V = q n * (q n-1) := by omega
  have hdim : finrank E V = finrank E (((ReeField n)ˣ × ReeField n) → E) := by
    rw [borelRepresentation_finrank]
    exact heq
  have hi : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hf
  let e := f.ofBijective ⟨hi,hf⟩
  obtain ⟨t,ht⟩ := quadraticChar_exists_neg_one' (F := ReeField n)
    (by rw [ringChar.eq (ReeField n) 3]; norm_num)
  have hd := Ladic.representationEquiv_det e (borelTame n t)
  rw [borelRepresentation_tame_det,ht] at hd
  have hd1 : LinearMap.det (τ (borelTame n t)) = 1 :=
    matrixGroup_representation_det n hn ρ _
  rw [hd1] at hd
  norm_num at hd

theorem matrixGroup_finrank_ge_D
    (ρ : Representation E (ReeMatrixGroup n) V)
    {g : ReeMatrixGroup n} (hg : ρ g ≠ 1) : D n ≤ finrank E V :=
  matrixGroup_finrank_ge_D_of_faithful n hn ψ hψ ρ
    (matrixGroup_representation_injective n hn ρ hg)

end Ree
