/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleSplitCover

@[expose] public section
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Splitting of weakly étale covers is invariant under ring isomorphism. -/
theorem splitWeaklyEtaleCovers_of_ringEquiv {R S : Type u}
    [CommRing R] [CommRing S] (e : R ≃+* S) (hR : HasSplitWeaklyEtaleCovers R) :
    HasSplitWeaklyEtaleCovers S := by
  intro B _ _ _ _
  letI : Algebra S R := e.symm.toRingHom.toAlgebra
  obtain ⟨g⟩ := hR (R ⊗[S] B)
  let eS : R →ₐ[S] S :=
    { e.toRingHom with commutes' := fun s => e.apply_symm_apply s }
  exact ⟨eS.comp ((g.restrictScalars S).comp Algebra.TensorProduct.includeRight)⟩

/-- Arbitrary products of rings splitting weakly étale covers again split them. -/
theorem splitWeaklyEtaleCovers_pi {ι : Type u} (K : ι → Type u)
    [∀ i, CommRing (K i)] (hK : ∀ i, HasSplitWeaklyEtaleCovers (K i)) :
    HasSplitWeaklyEtaleCovers (∀ i, K i) := by
  classical
  let S := ∀ i, K i
  intro B _ _ _ _
  letI (i : ι) : Algebra S (K i) := (Pi.evalRingHom K i).toAlgebra
  have hp (i : ι) : Nonempty (B →ₐ[S] K i) := by
    obtain ⟨g⟩ := hK i ((K i) ⊗[S] B)
    exact ⟨(g.restrictScalars S).comp Algebra.TensorProduct.includeRight⟩
  let g (i : ι) : B →ₐ[S] K i := Classical.choice (hp i)
  exact ⟨AlgHom.pi g⟩

/-- The ind-étale neighborhood construction preserves splitting of weakly
étale covers. A section after evaluation lifts uniquely through its universal property. -/
theorem etaleNeighborhoodColimit_splitCovers (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] (hS : HasSplitWeaklyEtaleCovers S) :
    HasSplitWeaklyEtaleCovers (etaleNeighborhoodColimit R S) := by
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
  letI : Algebra H S := ev.toRingHom.toAlgebra
  haveI : IsScalarTower R H S := .of_algebraMap_eq (fun r => (ev.commutes r).symm)
  obtain ⟨g⟩ := hS (S ⊗[H] T)
  let fH : T →ₐ[H] S := (g.restrictScalars H).comp Algebra.TensorProduct.includeRight
  let f := fH.restrictScalars R
  have hiH := etaleNeighborhoodColimit_isIndEtale R S
  have hiT := indEtale_comp R H T hiH hiHT
  obtain ⟨r, hr⟩ :=
    (indEtaleNeighborhoodEvaluation_algHom_bijective R S T hiT).surjective f
  change ev.comp r = f at hr
  have hretract : r.comp (IsScalarTower.toAlgHom R H T) = AlgHom.id R H := by
    apply (indEtaleNeighborhoodEvaluation_algHom_bijective R S H hiH).injective
    change ev.comp (r.comp (IsScalarTower.toAlgHom R H T)) = ev.comp (AlgHom.id R H)
    rw [← AlgHom.comp_assoc, hr, AlgHom.comp_id]
    ext x
    exact fH.commutes x
  let rH : T →ₐ[H] H :=
    { r.toRingHom with commutes' := fun x => DFunLike.congr_fun hretract x }
  exact ⟨rH.comp (IsScalarTower.toAlgHom H B T)⟩

end Ladic
