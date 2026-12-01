/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IncidenceMoments

@[expose] public noncomputable section

/-! # Vanishing variance outside an embedded diagonal incidence set -/

namespace Ree

open scoped BigOperators Classical

theorem sum_embedding_complement {I P : Type*} [Fintype I] [Fintype P]
    (e : I → P) (he : Function.Injective e) (f : P → ℤ) :
    (∑ i, f (e i))+(∑ p : {p : P // p ∉ Set.range e}, f p.1) = ∑ p, f p := by
  letI : Fintype (Set.range e) := Subtype.fintype (fun p => p ∈ Set.range e)
  have hh := Fintype.sum_subtype_add_sum_subtype (fun p => p ∈ Set.range e) f
  have hsum : (∑ p : Set.range e, f p.1) = ∑ i, f (e i) := by
    exact (_root_.Equiv.sum_comp (Equiv.ofInjective e he) (fun p => f p.1)).symm
  calc
    _ = (∑ p : Set.range e, f p.1)+(∑ p : {p : P // p ∉ Set.range e}, f p.1) := by rw [hsum]
    _ = _ := hh

theorem incidence_outside_constant {I P : Type*} [Fintype I] [Fintype P]
    (R : P → I → Prop) (e : I → P) (he : Function.Injective e)
    (hdiag : ∀ i j, R (e i) j ↔ i = j) (m : ℤ)
    (hsq : (∑ p, (incidenceRow R p-m)^2) = (Fintype.card I : ℤ)*(1-m)^2)
    (p : P) (hp : p ∉ Set.range e) : incidenceRow R p = m := by
  have hd (i : I) : incidenceRow R (e i) = 1 := by simp [incidenceRow,hdiag]
  have hh := sum_embedding_complement e he (fun p => (incidenceRow R p-m)^2)
  simp only [hd,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hsq] at hh
  have hz : (∑ p : {p : P // p ∉ Set.range e}, (incidenceRow R p.1-m)^2) = 0 := by
    linarith
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun (p : {p : P // p ∉ Set.range e}) _ =>
    sq_nonneg (incidenceRow R p.1-m))).mp hz ⟨p,hp⟩ (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ha)

end Ree
