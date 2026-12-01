/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Kaehler.Basic

/-! The relative Kaehler annihilator, with its canonical module
structure elaborated for arbitrary rings before specializing to
integral-closure rings. -/

@[expose] public noncomputable section
namespace Ladic
abbrev kaehlerAnnihilator (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] : Ideal B :=
  Module.annihilator B Ω[B⁄A]
end Ladic
