/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartEtaleLevels
import GaussChartAdicComplete
import Ladic.HenselianNilIdeal

/-! Henselianity for the residue homomorphism of a smooth chart. Its
kernel can strictly contain the principal ideal of definition. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Polynomial Ladic

/-- A nil thickening or thinning of the closed fibre of a Henselian pair is
again Henselian, when the new ideal contains the original one. -/
theorem henselian_between_radical {R : Type*} [CommRing R] (I J : Ideal R)
    [hi : HenselianRing R I] (hIJ : I ≤ J) (hJI : J ≤ I.radical) :
    HenselianRing R J := by
  let q := Ideal.Quotient.mk I
  let N := J.map q
  have hj : J ≤ Ideal.jacobson ⊥ := hJI.trans ((Ideal.isRadical_jacobson _).radical_le_iff.mpr hi.jac)
  have nil : N ≤ nilradical (R ⧸ I) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨n,hn⟩ := hJI hx
    exact mem_nilradical.mpr ⟨n,(map_pow q x n).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hn)⟩
  have hN := henselianPair_of_le_nilradical _ N nil
  have back {x : R} (h : q x ∈ N) : x ∈ J := by
    change x ∈ (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) at h
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at h
    have ker : Ideal.comap (Ideal.Quotient.mk I) ⊥ = I := Ideal.mk_ker
    rwa [ker,sup_eq_left.mpr hIJ] at h
  refine ⟨hj,?_⟩
  intro f monic a ha hd
  letI : IsLocalHom (Ideal.Quotient.mk J) := isLocalHom_of_le_jacobson_bot J hj
  have du : IsUnit (f.derivative.eval a) := IsUnit.of_map (Ideal.Quotient.mk J) _ hd
  have ev : (f.map q).eval (q a) ∈ N := by
    rw [Polynomial.eval_map_apply]
    exact Ideal.mem_map_of_mem q ha
  have deriv : IsUnit ((Ideal.Quotient.mk N) ((f.map q).derivative.eval (q a))) := by
    rw [Polynomial.derivative_map,Polynomial.eval_map_apply]
    exact (du.map q).map _
  obtain ⟨z,root,dz⟩ := hN.is_henselian (f.map q) (monic.map q) (q a) ev deriv
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
  have close : w-a ∈ J := back (by simpa only [map_sub] using dz)
  have hw : f.eval w ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ((Polynomial.eval_map_apply ..).symm.trans root)
  have dw : IsUnit (f.derivative.eval w) := by
    apply IsUnit.of_map (Ideal.Quotient.mk J)
    rw [← Polynomial.eval_map_apply,Ideal.Quotient.eq.mpr close,Polynomial.eval_map_apply]
    exact hd
  obtain ⟨y,hy,yw⟩ := hi.is_henselian f monic w hw (dw.map q)
  exact ⟨y,hy,by simpa only [sub_add_sub_cancel] using J.add_mem (hIJ yw) close⟩

variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D]
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1)

include nz small in
theorem boundedChartReduction_henselian :
    HenselianRing (boundedConstantPullback v c unit D)
      (RingHom.ker (canonicalChartModel v c a r A D unit red model).reduce) := by
  letI := boundedChart_complete v c unit D π nz small
  apply henselian_between_radical (Ideal.span {chartUniformizer v c unit D π small})
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (canonicalChart_uniformizer_reduces red model π small))
  · exact canonicalChart_ker_le_radical red model π nz small

end Katz.GaussChartSpecialization
