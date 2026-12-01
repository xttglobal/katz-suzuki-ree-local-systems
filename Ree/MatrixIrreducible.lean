/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixDegreeBound

@[expose] public noncomputable section

/-! The lower degree bound and Maschke prove irreducibility at degree D. -/

namespace Ree

open Representation Module

variable (n : ℕ) (hn : 1 ≤ n)
  {E V : Type} [Field E] [CharZero E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [Fintype (ReeField n)]
  (ψ : AddChar (ReeField n) E) (hψ : ψ.IsPrimitive)

include hn hψ

theorem matrixGroup_subrepresentation_trivial_of_finrank_lt
    (ρ : Representation E (ReeMatrixGroup n) V) (W : Subrepresentation ρ)
    (hdim : finrank E W.toSubmodule < D n) (g : ReeMatrixGroup n) :
    W.toRepresentation g = 1 := by
  by_contra hh
  exact (not_le_of_gt hdim) (matrixGroup_finrank_ge_D n hn ψ hψ W.toRepresentation hh)

theorem matrixGroup_proper_subrepresentation_fixed
    (ρ : Representation E (ReeMatrixGroup n) V) (hdim : finrank E V = D n)
    (S : Subrepresentation ρ) (hS : S ≠ ⊤) (g : ReeMatrixGroup n)
    (v : V) (hv : v ∈ S.toSubmodule) : ρ g v = v := by
  have hs : S.toSubmodule ≠ ⊤ := fun h => hS (Subrepresentation.toSubmodule_injective h)
  have hlt : finrank E S.toSubmodule < D n := by
    rw [← hdim]
    exact Submodule.finrank_lt hs
  have he := matrixGroup_subrepresentation_trivial_of_finrank_lt n hn ψ hψ ρ S hlt g
  exact congrArg Subtype.val (DFunLike.congr_fun he ⟨v,hv⟩)

theorem matrixGroup_degreeD_isIrreducible
    (ρ : Representation E (ReeMatrixGroup n) V)
    (hdim : finrank E V = D n) {g : ReeMatrixGroup n} (hg : ρ g ≠ 1) :
    ρ.IsIrreducible := by
  have hpos : 0 < finrank E V := by rw [hdim,D_sub_one]; omega
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  letI : NeZero (Nat.card (ReeMatrixGroup n) : E) :=
    ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  haveI : IsSemisimpleRepresentation ρ := inferInstance
  have hnt : Nontrivial (Subrepresentation ρ) :=
    ⟨⟨⊥,⊤,fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩⟩
  refine ⟨fun W => ?_⟩
  by_contra hh
  obtain ⟨hb,ht⟩ := not_or.mp hh
  obtain ⟨W',hc⟩ := ComplementedLattice.exists_isCompl W
  have ht' : W' ≠ ⊤ := by
    intro heq
    apply hb
    have hx := hc.disjoint
    rw [heq,disjoint_top] at hx
    exact hx
  apply hg
  apply LinearMap.ext
  intro v
  have hv : v ∈ W.toSubmodule ⊔ W'.toSubmodule := by
    have he := congrArg Subrepresentation.toSubmodule hc.sup_eq_top
    rw [← Subrepresentation.toSubmodule_sup,he]
    trivial
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add, matrixGroup_proper_subrepresentation_fixed n hn ψ hψ ρ hdim W ht g x hx,
    matrixGroup_proper_subrepresentation_fixed n hn ψ hψ ρ hdim W' ht' g y hy]
  rfl

end Ree
