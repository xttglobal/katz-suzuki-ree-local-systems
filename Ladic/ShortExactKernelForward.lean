/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! A commuting forward morphism on the middle object and its quotient
restricts canonically to the kernel. The kernel universal property
constructs the missing source morphism. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits
variable {C : Type*} [Category* C] [Abelian C]
  (P : C ⥤ C) [P.Additive] [P.PreservesHomology] [P.PreservesMonomorphisms]
  (S : ShortComplex C) (hS : S.ShortExact)
  (d₂ : S.X₂ ⟶ P.obj S.X₂) (d₃ : S.X₃ ⟶ P.obj S.X₃)
  (h : d₂ ≫ P.map S.g = S.g ≫ d₃)
set_option backward.defeqAttrib.useBackward true
include hS

def shortExactKernelForward : S.X₁ ⟶ P.obj S.X₁ := by
  letI : Mono S.f := hS.mono_f
  letI : Mono (S.map P).f := inferInstanceAs (Mono (P.map S.f))
  exact (hS.exact.map P).lift (S.f ≫ d₂) (by
    change (S.f ≫ d₂) ≫ P.map S.g = 0
    rw [Category.assoc, h, ← Category.assoc, S.zero, zero_comp])

theorem shortExactKernelForward_comm :
    shortExactKernelForward P S hS d₂ d₃ h ≫ P.map S.f = S.f ≫ d₂ := by
  letI : Mono S.f := hS.mono_f
  letI : Mono (S.map P).f := inferInstanceAs (Mono (P.map S.f))
  dsimp only [shortExactKernelForward]
  exact (hS.exact.map P).lift_f _ _

def shortExactKernelForwardSequenceMap : S ⟶ S.map P where
  τ₁ := shortExactKernelForward P S hS d₂ d₃ h
  τ₂ := d₂
  τ₃ := d₃
  comm₁₂ := shortExactKernelForward_comm P S hS d₂ d₃ h
  comm₂₃ := h

end Ladic
