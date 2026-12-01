/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrincipalRoot
public import Mathlib.Algebra.Field.Subfield.Basic

@[expose] public section

/-! Principal-root recovery in a Henselian subfield. The Henselian assumption
is on the restricted valuation ring, not merely the ambient field. -/

namespace Ladic

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem principal_root_mem_subfield (v : Valuation K Γ) (L : Subfield K)
    [HenselianLocalRing (v.comap L.subtype).valuationSubring]
    (p r : ℕ) [Fact p.Prime] [CharP K p] (hq : 1 < p ^ r) {b u : K}
    (hbL : b ∈ L) (hb : v b < 1) (hu : u ^ (p ^ r - 1) = 1 + b)
    (hnear : v (u-1) < 1) : u ∈ L := by
  letI : CharP L p := L.subtype.charP Subtype.val_injective p
  let bL : L := ⟨b, hbL⟩
  obtain ⟨w, hw, hn, _⟩ := valued_principal_root_exists (v.comap L.subtype) p r hq bL hb
  have he : (w : K) ^ (p ^ r - 1) = 1 + b :=
    congrArg (fun z : L => (z : K)) hw
  have hn' : v ((w : K)-1) < 1 := hn
  have heq : u = (w : K) := principal_root_unique v p r hq hu he hnear hn' hb
  rw [heq]
  exact w.property

end Ladic
