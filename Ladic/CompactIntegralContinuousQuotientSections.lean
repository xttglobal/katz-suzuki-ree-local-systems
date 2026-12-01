/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.IntegralContinuousRationalCoefficientQuotient
import Ladic.FiniteContinuousRationalCoefficientSectionLift
import Ladic.QcProetaleFiniteAffineEpiSectionLift

/-! A quotient-coefficient section on a compact quasi-separated pro-etale
object is killed by a p-power. Local quotient lifts and finite compact
denominators are constructed; vanishing descends by the original quotient
sheaf's separatedness. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

theorem compactIntegralContinuousQuotient_section_power_torsion
    (T : X.ProEt) [CompactSpace T.left] [QuasiSeparatedSpace T.left]
    (a : (integralContinuousRationalCoefficientQuotient X p).obj.obj (op T)) :
    ∃ n : ℕ, (p^n) • a = 0 := by
  classical
  let φ := integralRationalCoefficientMap X p
  let K := integralContinuousRationalCoefficientQuotient X p
  let q : continuousRationalCoefficient X p ⟶ K := cokernel.π φ
  letI : Epi q := inferInstanceAs (Epi (cokernel.π φ))
  obtain ⟨I, hI, U, f, b, hA, hb, hc⟩ :=
    proetaleEpi_exists_finite_affine_section_lifts q T a
  letI := hI
  letI (i : I) : IsAffine (U i).left := hA i
  obtain ⟨n, hn⟩ := finiteContinuousRationalCoefficient_sections_integral_lift X p U b
  have hlocal (i : I) : K.obj.map (f i).op ((p^n) • a) = 0 := by
    obtain ⟨z, hz⟩ := hn i
    have hzero : q.hom.app (op (U i)) (φ.hom.app (op (U i)) z) = 0 := by
      have h := ConcreteCategory.congr_hom
        (congrArg (fun r => r.hom.app (op (U i))) (cokernel.condition φ)) z
      exact h
    calc
      _ = (p^n) • K.obj.map (f i).op a :=
        map_nsmul (K.obj.map (f i).op).hom (p^n) a
      _ = (p^n) • q.hom.app (op (U i)) (b i) :=
        congrArg (fun z => (p^n) • z) (hb i).symm
      _ = q.hom.app (op (U i)) ((p^n) • b i) :=
        (map_nsmul (q.hom.app (op (U i))).hom (p^n) (b i)).symm
      _ = 0 := (congrArg (q.hom.app (op (U i))) hz.symm).trans hzero
  haveI (i : I) : WeaklyEtale (f i).left := by
    let α : (U i).left ⟶ T.left := (f i).left
    let β : T.left ⟶ X := T.hom
    have hαβ : WeaklyEtale (α ≫ β) := by
      change WeaklyEtale ((f i).left ≫ T.hom)
      rw [MorphismProperty.Over.w (f i)]
      exact (U i).prop
    exact @WeaklyEtale.of_comp (U i).left T.left X α β hαβ T.prop
  haveI (i : I) : QuasiCompact (f i).left := quasiCompact_of_compactSpace (f i).left
  have hcover := proetale_quasiCompact_finite_family_cover f hc
  let B := K.obj ⋙ forget Ab.{u+1}
  have hB : Presheaf.IsSheaf (ProEt.topology X) B :=
    ((sheafCompose (ProEt.topology X) (forget Ab.{u+1})).obj K).property
  have he : (↾fun (_ : PUnit) => (p^n) • a : PUnit ⟶ B.obj (op T)) =
      (↾fun (_ : PUnit) => (0 : K.obj.obj (op T)) : PUnit ⟶ B.obj (op T)) := by
    apply hB.hom_ext_ofArrows f hcover
    intro i
    ext z
    exact (hlocal i).trans (map_zero (K.obj.map (f i).op).hom).symm
  exact ⟨n, ConcreteCategory.congr_hom he PUnit.unit⟩

end Ladic
