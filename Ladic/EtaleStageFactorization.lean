/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselizationSurjective

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A map from a finitely presented algebra into an ind-étale algebra factors
through an étale stage where any specified element in its kernel already vanishes. -/
theorem indEtale_factor_killing (S B : Type u) [CommRing S] [CommRing B] [Algebra S B]
    (h : IsIndEtale S B) (A : CommAlgCat.{u} S) [Algebra.FinitePresentation S A]
    (f : A ⟶ CommAlgCat.of S B) (x : A) (hx : f.hom x = 0) :
    ∃ (D : CommAlgCat.{u} S), Algebra.Etale S D ∧
      ∃ (g : A ⟶ D) (p : D ⟶ CommAlgCat.of S B), g ≫ p = f ∧ g.hom x = 0 := by
  obtain ⟨J, hJ, hfiltered, F, hF, ⟨e⟩⟩ := h
  letI := hJ
  haveI := hfiltered
  obtain ⟨i, fi, hi⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (colimit.isColimit F) (f ≫ e.inv)
  have hz : (colimit.ι F i).hom (fi.hom x) = (colimit.ι F i).hom 0 := by
    have hh := congrArg (fun t : A ⟶ colimit F => t.hom x) hi
    change (colimit.ι F i).hom (fi.hom x) = e.inv.hom (f.hom x) at hh
    rw [hh, hx, map_zero, map_zero]
  obtain ⟨j, a, ha⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (forget (CommAlgCat S)) (colimit.isColimit F))
    (fi.hom x) (0 : F.obj i)).mp hz
  refine ⟨F.obj j, hF j, fi ≫ F.map a, colimit.ι F j ≫ e.hom, ?_, ?_⟩
  · calc
      (fi ≫ F.map a) ≫ colimit.ι F j ≫ e.hom =
          (fi ≫ colimit.ι F i) ≫ e.hom := by
            rw [Category.assoc, colimit.w_assoc, Category.assoc]
      _ = (f ≫ e.inv) ≫ e.hom := congrArg (· ≫ e.hom) hi
      _ = f := by simp only [Category.assoc, e.inv_hom_id, Category.comp_id]
  · change (F.map a).hom (fi.hom x) = 0
    exact ha.trans ((F.map a).hom.map_zero)

end Ladic
