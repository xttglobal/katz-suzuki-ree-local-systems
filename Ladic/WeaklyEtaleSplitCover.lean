/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleFieldPoint
public import Ladic.WeaklyEtaleRefinement
public import Ladic.IndEtaleEvaluationSection
public import Ladic.IndEtaleComposition

@[expose] public section
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Every faithfully flat weakly étale algebra over R admits an R-algebra retraction. -/
def HasSplitWeaklyEtaleCovers (R : Type u) [CommRing R] : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra.WeaklyEtale R B]
    [Module.FaithfullyFlat R B], Nonempty (B →ₐ[R] R)

/-- The neighborhood ring of a product of separably closed fields splits all
faithfully flat weakly étale covers, including ones without finite presentation. -/
theorem etaleNeighborhoodColimit_fieldProduct_splitCovers (R : Type u) [CommRing R]
    {ι : Type u} (K : ι → Type u) [∀ i, Field (K i)] [∀ i, Algebra R (K i)]
    [∀ i, IsSepClosed (K i)] :
    HasSplitWeaklyEtaleCovers (etaleNeighborhoodColimit R (∀ i, K i)) := by
  classical
  let S := ∀ i, K i
  let H := etaleNeighborhoodColimit R S
  let ev := (etaleNeighborhoodEvaluation R S).hom
  intro B _ _ _ _
  obtain ⟨T, hring, hHT, hBT, htower, hiHT, _, hflat, _⟩ :=
    weaklyEtale_exists_faithfullyFlat_indEtale H B
  letI := hring
  letI := hHT
  letI := hBT
  haveI := htower
  haveI := hflat
  letI : Algebra R T := Algebra.compHom T (algebraMap R H)
  haveI : IsScalarTower R H T := .of_algebraMap_eq (fun _ => rfl)
  haveI : Module.FaithfullyFlat H T := Module.FaithfullyFlat.trans H B T
  haveI : Algebra.WeaklyEtale H T := indEtale_weaklyEtale H T hiHT
  let φ (i : ι) : H →ₐ[R] K i := (Pi.evalAlgHom R K i).comp ev
  letI (i : ι) : Algebra H (K i) := (φ i).toRingHom.toAlgebra
  haveI (i : ι) : IsScalarTower R H (K i) :=
    .of_algebraMap_eq (fun r => ((φ i).commutes r).symm)
  have hp (i : ι) : Nonempty (T →ₐ[H] K i) := by
    obtain ⟨g⟩ := sepClosed_weaklyEtale_nonempty_algHom (K i) ((K i) ⊗[H] T)
    exact ⟨(g.restrictScalars H).comp Algebra.TensorProduct.includeRight⟩
  let g (i : ι) : T →ₐ[H] K i := Classical.choice (hp i)
  let f : T →ₐ[R] S := AlgHom.pi (fun i => (g i).restrictScalars R)
  have hiH := etaleNeighborhoodColimit_isIndEtale R S
  have hiT := indEtale_comp R H T hiH hiHT
  obtain ⟨r, hr⟩ :=
    (indEtaleNeighborhoodEvaluation_algHom_bijective R S T hiT).surjective f
  change ev.comp r = f at hr
  have hretract : r.comp (IsScalarTower.toAlgHom R H T) = AlgHom.id R H := by
    apply (indEtaleNeighborhoodEvaluation_algHom_bijective R S H hiH).injective
    change ev.comp (r.comp (IsScalarTower.toAlgHom R H T)) = ev.comp (AlgHom.id R H)
    rw [← AlgHom.comp_assoc, hr, AlgHom.comp_id]
    ext x i
    exact (g i).commutes x
  let rH : T →ₐ[H] H :=
    { r.toRingHom with
      commutes' := fun x => DFunLike.congr_fun hretract x }
  exact ⟨rH.comp (IsScalarTower.toAlgHom H B T)⟩

/-- The specified faithfully flat ind-étale cover already splits every
faithfully flat weakly étale algebra cover. -/
theorem wStrictCover_splitCovers (R : Type u) [CommRing R] :
    HasSplitWeaklyEtaleCovers (wStrictCover R) := by
  let K (p : PrimeSpectrum R) := SeparableClosure p.asIdeal.ResidueField
  letI (p : PrimeSpectrum R) : Algebra R (K p) :=
    Algebra.compHom (K p) (algebraMap R p.asIdeal.ResidueField)
  exact etaleNeighborhoodColimit_fieldProduct_splitCovers R K

/-- Weakly contractible affine covers, in their algebraic splitting form. -/
theorem exists_faithfullyFlat_indEtale_splitCover (R : Type u) [CommRing R] :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T),
      IsIndEtale R T ∧ Module.FaithfullyFlat R T ∧ HasSplitWeaklyEtaleCovers T :=
  ⟨wStrictCover R, inferInstance, inferInstance, (wStrictCover_properties R).1,
    (wStrictCover_properties R).2.1, wStrictCover_splitCovers R⟩

end Ladic
