/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IdealSheafStalkLength

/-! The ideal-sheaf closed support is detected by its stalk ideal and
quotient length. This holds without DVR or finite-length inputs. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem idealSheaf_support_iff_stalk_ne_top {X : Scheme.{u}}
    (D : X.IdealSheafData) (x : X) :
    x ∈ D.support ↔ idealSheafStalk D x ≠ ⊤ := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  rw [D.mem_support_iff_of_mem (U := ⟨U, hU⟩) hx,
    idealSheafStalk_eq_map_germ D ⟨U, hU⟩ x hx, Scheme.mem_zeroLocus_iff]
  constructor
  · intro h
    have hl : (D.ideal ⟨U, hU⟩).map (X.presheaf.germ U x hx).hom ≤
        IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
      rw [Ideal.map_le_iff_le_comap]
      intro s hs
      exact (IsLocalRing.mem_maximalIdeal _).mpr
        ((mem_nonunits_iff).mpr (fun hu => h s hs ((X.mem_basicOpen s x hx).mpr hu)))
    exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top hl
  · intro h s hs hu
    have hmem := Ideal.mem_map_of_mem (X.presheaf.germ U x hx).hom hs
    exact h (Ideal.eq_top_of_isUnit_mem _ hmem ((X.mem_basicOpen s x hx).mp hu))

theorem idealSheafStalkQuotientLength_eq_zero_iff {X : Scheme.{u}}
    (D : X.IdealSheafData) (x : X) :
    idealSheafStalkQuotientLength D x = 0 ↔ idealSheafStalk D x = ⊤ := by
  rw [idealSheafStalkQuotientLength, Module.length_eq_zero_iff,
    Ideal.Quotient.subsingleton_iff]

theorem idealSheaf_support_eq_quotientLength_support {X : Scheme.{u}}
    (D : X.IdealSheafData) :
    (D.support : Set X) = Function.support (idealSheafStalkQuotientLength D) := by
  ext x
  change x ∈ D.support ↔ idealSheafStalkQuotientLength D x ≠ 0
  rw [idealSheaf_support_iff_stalk_ne_top]
  exact (not_congr (idealSheafStalkQuotientLength_eq_zero_iff D x)).symm

end Ladic
