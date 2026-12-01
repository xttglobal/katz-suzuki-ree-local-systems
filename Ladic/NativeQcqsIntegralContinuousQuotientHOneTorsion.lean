/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CompactIntegralContinuousQuotientSections
import Ladic.NativeCoefficientZeroTransitionGluing
import Ladic.SheafHOneTorsorVanishing
import Ladic.FinitePowerTorsionBound
import Ladic.SheafCohomologyNsmulIdentity
import Ladic.NativeCoefficientFiberExactTools
import Ladic.QcProetaleCompactPullbacks

/-! Every original H1 class of the integral-to-continuous coefficient
cokernel is killed by a p-power. Covers and transition annihilators are
derived on the original compact quasi-separated scheme. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
  (p : ℕ) [Fact p.Prime]

theorem nativeQcqsIntegralContinuousQuotient_HOne_power_torsion
    (x : Sheaf.H.{u+1,u+1} (integralContinuousRationalCoefficientQuotient X p) 1) :
    ∃ n : ℕ, (p^n) • x = 0 := by
  classical
  let K := integralContinuousRationalCoefficientQuotient X p
  let P := sheafH1FiberTorsor K x
  obtain ⟨I, hI, U, hA, hU, hs⟩ :=
    qcqsProetaleTorsor_exists_finite_affine_sections X P
  letI := hI
  letI (i : I) : IsAffine (U i).left := hA i
  let s : ∀ i, P.carrier.obj.obj (op (U i)) := fun i => (hs i).some
  let d (ij : I × I) : K.obj.obj (op (U ij.1 ⨯ U ij.2)) :=
    P.difference
      (P.carrier.obj.map (prod.fst : U ij.1 ⨯ U ij.2 ⟶ U ij.1).op (s ij.1))
      (P.carrier.obj.map (prod.snd : U ij.1 ⨯ U ij.2 ⟶ U ij.2).op (s ij.2))
  have hd (ij : I × I) : ∃ n : ℕ, (p^n) • d ij = 0 :=
    compactIntegralContinuousQuotient_section_power_torsion X p _ (d ij)
  obtain ⟨n, hn⟩ := finite_power_nsmul_zero_uniform
    (fun ij : I × I => K.obj.obj (op (U ij.1 ⨯ U ij.2))) p d hd
  let ψ : K ⟶ K := (p^n) • (𝟙 K)
  let y : Sheaf.H.{u+1,u+1} K 1 := Sheaf.H.map ψ 1 x
  let Q := sheafH1FiberTorsor K y
  let k := nativeSheafHOneCoefficientFiberMap K K ψ x
  have hz : ∀ i j, ψ.hom.app (op (U i ⨯ U j))
      (P.difference
        (P.carrier.obj.map (prod.fst : U i ⨯ U j ⟶ U i).op (s i))
        (P.carrier.obj.map (prod.snd : U i ⨯ U j ⟶ U j).op (s j))) = 0 := by
    intro i j
    exact (sheaf_nsmul_identity_app K (p^n) _ (d (i,j))).trans (hn (i,j))
  obtain ⟨r, hr, _⟩ :=
    nativeCoefficientTorsorImages_exists_compatible_section ψ P Q k U s hz hU
  obtain ⟨r₀, hr₀⟩ := nativeSheafHOneZeroFiberSections K 0 rfl
  have hy : y = 0 := sheafH1FiberTorsor_class_eq_of_hom K y 0
    (Q.homOfCompatibleSections (sheafH1FiberTorsor K 0) r r₀ hr hr₀)
  exact ⟨n, (sheafH_map_nsmul_identity K (p^n) 1 x).symm.trans hy⟩

end Ladic
