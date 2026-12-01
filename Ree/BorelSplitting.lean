/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BorelDeterminant
public import Ree.BorelQuadraticLine
public import Ladic.RepresentationSplitting

@[expose] public noncomputable section

/-! # Degree-D representations of the concrete Borel group

Nontrivial action of the wild centre supplies a nonzero map onto W.
Maschke splits it; degree D forces its kernel to be a line. If the
representation has determinant one, that line is the quadratic character.
-/

namespace Ree

open Representation ThreeGroup Module
open scoped Classical

variable (n : ℕ) {E : Type} [Field E] [CharZero E] [Fintype (ReeField n)]
  (ψ : AddChar (ReeField n) E) (hψ : ψ.IsPrimitive)
  {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  (τ : Representation E (BorelGroup n) V)

include hψ in
/-- Nontrivial wild-central action forces W as a quotient. -/
theorem borel_exists_surjective_intertwiner
    (hnt : ∃ c v, τ (borelWild n (central c)) v ≠ v) :
    ∃ f : IntertwiningMap τ (borelRepresentation n ψ), Function.Surjective f := by
  letI : (borelRepresentation n ψ).IsIrreducible :=
    borelRepresentation_isIrreducible n ψ hψ
  have hproper : Representation.invariants (τ.comp (borelCentral n)) ≠ ⊤ := by
    obtain ⟨c,v,hv⟩ := hnt
    intro heq
    have hmem : v ∈ Representation.invariants (τ.comp (borelCentral n)) := by
      rw [heq]; trivial
    exact hv ((Representation.mem_invariants _ v).mp hmem (Multiplicative.ofAdd c))
  have hlt := Submodule.finrank_lt hproper
  have hdim := borel_intertwining_finrank_mul_add n ψ hψ τ
  have hpositive : 0 < finrank E (IntertwiningMap τ (borelRepresentation n ψ)) := by
    by_contra hzero
    have hz : finrank E (IntertwiningMap τ (borelRepresentation n ψ)) = 0 := by omega
    rw [hz, mul_zero, zero_add] at hdim
    omega
  letI : Nontrivial (IntertwiningMap τ (borelRepresentation n ψ)) :=
    Module.nontrivial_of_finrank_pos hpositive
  obtain ⟨f,hf⟩ := exists_ne (0 : IntertwiningMap τ (borelRepresentation n ψ))
  exact ⟨f, Ladic.intertwiner_surjective f hf⟩

include hψ in
/-- The line and the product equivalence are conclusions. -/
theorem borel_exists_line_prod_equiv (hdim : finrank E V = D n)
    (hnt : ∃ c v, τ (borelWild n (central c)) v ≠ v) :
    ∃ ε : Representation E (BorelGroup n) E,
      Nonempty ((ε.prod (borelRepresentation n ψ)).Equiv τ) := by
  obtain ⟨f,hf⟩ := borel_exists_surjective_intertwiner n ψ hψ τ hnt
  letI : NeZero (Nat.card (BorelGroup n) : E) :=
    ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨s,hs⟩ := Ladic.intertwiner_exists_section f hf
  have hk : finrank E f.ker.toSubmodule = 1 := by
    have h := f.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hf, finrank_top,
      borelRepresentation_finrank, hdim, D_sub_one] at h
    change finrank E f.toLinearMap.ker = 1
    omega
  obtain ⟨l⟩ := nonempty_linearEquiv_of_finrank_eq_one hk
  let ε := Ladic.transportRepresentation f.ker.toRepresentation l.symm
  let el : f.ker.toRepresentation.Equiv ε :=
    Ladic.transportRepresentationEquiv _ l.symm
  exact ⟨ε, ⟨(Ladic.representationProdEquiv el.symm
    (Representation.Equiv.refl (borelRepresentation n ψ))).trans
      (Ladic.intertwinerSplitEquiv f s hs)⟩⟩

include hψ in
/-- The degree-D, nontrivial-centre, determinant-one data force the complete
Borel type, without assuming a line or a decomposition. -/
theorem borel_equiv_quadratic_prod (hn : 1 ≤ n) (hdim : finrank E V = D n)
    (hnt : ∃ c v, τ (borelWild n (central c)) v ≠ v)
    (hdet : ∀ g, LinearMap.det (τ g) = 1) :
    Nonempty (((borelQuadraticLine (E := E) n).prod (borelRepresentation n ψ)).Equiv τ) := by
  obtain ⟨ε,⟨e⟩⟩ := borel_exists_line_prod_equiv n ψ hψ τ hdim hnt
  have hd : ∀ g, LinearMap.det ((ε.prod (borelRepresentation n ψ)) g) = 1 :=
    fun g => (Ladic.representationEquiv_det e g).trans (hdet g)
  have heq : ε = borelQuadraticLine (E := E) n := by
    apply MonoidHom.ext
    intro g
    exact borel_line_of_prod_det_one n ψ hn ε hd g
  subst ε
  exact ⟨e⟩

end Ree
