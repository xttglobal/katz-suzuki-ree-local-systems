/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalMarkedStabilizer

@[expose] public noncomputable section

/-! Concrete coordinates on the marked orbit in the matrix-curve action. The
unique big-cell parameters identify its complement of the marked point with the
wild subgroup. This is an orbit computation, not a claim that every ramified
point belongs to this orbit. -/

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def reeMarkedOrbit (n : ℕ) : Set (gluedScheme n) :=
  Set.range (fun g : ReeMatrixGroup n => (matrixCurveAction n g).hom (markedPoint n))

def reeWildMatrix (n : ℕ) : ThreeGroup n (ReeField n) →* ReeMatrixGroup n :=
  (matrixGroupBorel n).comp (borelWild n)

theorem reeWildMatrix_injective (n : ℕ) : Function.Injective (reeWildMatrix n) :=
  (matrixGroupBorel_injective n).comp SemidirectProduct.inl_injective

def reeMarkedBigRepresentative (n : ℕ) (u : ThreeGroup n (ReeField n)) :
    ReeMatrixGroup n :=
  reeWildMatrix n u * ⟨reeWeylGL n, reeWeyl_mem n⟩

def reeMarkedBigPoint (n : ℕ) (u : ThreeGroup n (ReeField n)) : gluedScheme n :=
  (matrixCurveAction n (reeMarkedBigRepresentative n u)).hom (markedPoint n)

theorem matrixCurveAction_mul_apply (n : ℕ) (g h : ReeMatrixGroup n)
    (x : gluedScheme n) :
    (matrixCurveAction n (g * h)).hom x =
      (matrixCurveAction n g).hom ((matrixCurveAction n h).hom x) := by
  simp only [map_mul, Aut.Aut_mul_def, Iso.trans_hom, Scheme.Hom.comp_apply]

theorem reeMarkedBigRepresentative_mul_borel_val (n : ℕ)
    (u : ThreeGroup n (ReeField n)) (b : BorelGroup n) :
    (reeMarkedBigRepresentative n u * matrixGroupBorel n b).val =
      matrixBigParam n (u, b) := by
  change klmBorelGL n (borelWild n u) * reeWeylGL n * klmBorelGL n b = _
  simp only [klmBorelGL_wild, matrixBigParam]

theorem reeMarkedBigPoint_ne_markedPoint (n : ℕ)
    (u : ThreeGroup n (ReeField n)) : reeMarkedBigPoint n u ≠ markedPoint n := by
  apply matrixCurveAction_bigCell_moves_markedPoint
  refine ⟨(u, 1), ?_⟩
  simpa only [map_one, mul_one] using
    (reeMarkedBigRepresentative_mul_borel_val n u 1).symm

theorem reeMarkedBigPoint_injective (n : ℕ) :
    Function.Injective (reeMarkedBigPoint n) := by
  intro u v huv
  let gu := reeMarkedBigRepresentative n u
  let gv := reeMarkedBigRepresentative n v
  have hfix : (matrixCurveAction n (gv⁻¹ * gu)).hom (markedPoint n) =
      markedPoint n := by
    apply (matrixCurveAction n gv).hom.homeomorph.injective
    calc
      _ = (matrixCurveAction n (gv * (gv⁻¹ * gu))).hom (markedPoint n) :=
        (matrixCurveAction_mul_apply n gv (gv⁻¹ * gu) (markedPoint n)).symm
      _ = (matrixCurveAction n gu).hom (markedPoint n) := by rw [mul_inv_cancel_left]
      _ = (matrixCurveAction n gv).hom (markedPoint n) := huv
  obtain ⟨b, hb⟩ := (matrixCurveAction_fixes_markedPoint_iff n _).mp hfix
  have he : gv * matrixGroupBorel n b = gu := by
    rw [hb, mul_inv_cancel_left]
  have he' : matrixBigParam n (v, b) = matrixBigParam n (u, 1) := by
    calc
      _ = (gv * matrixGroupBorel n b).val :=
        (reeMarkedBigRepresentative_mul_borel_val n v b).symm
      _ = gu.val := congrArg Subtype.val he
      _ = matrixBigParam n (u, 1) := by
        simpa only [map_one, mul_one] using
          reeMarkedBigRepresentative_mul_borel_val n u 1
  exact (congrArg Prod.fst (matrixBigParam_injective n he')).symm

theorem markedPoint_mem_reeMarkedOrbit (n : ℕ) : markedPoint n ∈ reeMarkedOrbit n := by
  refine ⟨matrixGroupBorel n 1, ?_⟩
  exact matrixCurveAction_borel_fixes_markedPoint n 1

theorem reeMarkedOrbit_eq (n : ℕ) :
    reeMarkedOrbit n = insert (markedPoint n) (Set.range (reeMarkedBigPoint n)) := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    change (matrixCurveAction n g).hom (markedPoint n) ∈ _
    have hg : g.val ∈ matrixBruhatCells n := by
      rw [← matrixGroup_eq_bruhatCells]
      exact g.property
    rcases hg with ⟨b, hb⟩ | ⟨⟨u, b⟩, hb⟩
    · have he : g = matrixGroupBorel n b := Subtype.ext hb.symm
      rw [he, matrixCurveAction_borel_fixes_markedPoint]
      exact Set.mem_insert _ _
    · have he : g = reeMarkedBigRepresentative n u * matrixGroupBorel n b := by
        apply Subtype.ext
        exact hb.symm.trans (reeMarkedBigRepresentative_mul_borel_val n u b).symm
      apply Set.mem_insert_of_mem
      refine ⟨u, ?_⟩
      rw [he, matrixCurveAction_mul_apply, matrixCurveAction_borel_fixes_markedPoint]
      rfl
  · intro hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨u, rfl⟩
    · exact markedPoint_mem_reeMarkedOrbit n
    · exact ⟨reeMarkedBigRepresentative n u, rfl⟩

theorem reeWildMatrix_markedBigPoint (n : ℕ)
    (a u : ThreeGroup n (ReeField n)) :
    (matrixCurveAction n (reeWildMatrix n a)).hom (reeMarkedBigPoint n u) =
      reeMarkedBigPoint n (a * u) := by
  unfold reeMarkedBigPoint
  rw [← matrixCurveAction_mul_apply]
  apply congrArg (fun g : ReeMatrixGroup n => (matrixCurveAction n g).hom (markedPoint n))
  change reeWildMatrix n a * (reeWildMatrix n u * ⟨reeWeylGL n, reeWeyl_mem n⟩) =
    reeWildMatrix n (a * u) * ⟨reeWeylGL n, reeWeyl_mem n⟩
  rw [map_mul, mul_assoc]

/-- On the entire marked orbit, a nonidentity wild element fixes only the
marked point. -/
theorem reeWildMatrix_fixed_on_markedOrbit_iff (n : ℕ)
    (a : ThreeGroup n (ReeField n)) (ha : a ≠ 1)
    (x : gluedScheme n) (hx : x ∈ reeMarkedOrbit n) :
    (matrixCurveAction n (reeWildMatrix n a)).hom x = x ↔ x = markedPoint n := by
  constructor
  · intro hfix
    rw [reeMarkedOrbit_eq] at hx
    rcases Set.mem_insert_iff.mp hx with h | ⟨u, rfl⟩
    · exact h
    · rw [reeWildMatrix_markedBigPoint] at hfix
      have hu := reeMarkedBigPoint_injective n hfix
      exact False.elim (ha (mul_right_cancel (hu.trans (one_mul u).symm)))
  · rintro rfl
    exact matrixCurveAction_borel_fixes_markedPoint n (borelWild n a)

end Ree.RationalEquationField
