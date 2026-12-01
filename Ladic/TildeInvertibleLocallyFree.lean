/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TildeRestrictAway
public import Ladic.SchemeRankOneLocalTrivializations
public import Mathlib.RingTheory.PicardGroup

/-! An invertible module gives a locally free rank-one structural sheaf on
Spec R. The local trivializations are morphisms of scheme module sheaves,
obtained by restricting tilde to principal affine opens. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R) [Module.Invertible R M]

/-- An invertible module which is free after localizing at f yields a
structural-module trivialization on the principal open D(f). -/
def tildeInvertibleBasicOpenUnitIso (f : R)
    [Module.Free (Localization.Away f) (LocalizedModule.Away f M)] :
    (tilde M).restrict (Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen f)) ≅
      SheafOfModules.unit
        (Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen f)).ringCatSheaf := by
  let S := Localization.Away f
  let ψ := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let e := basicOpenIsoSpecAway f
  let m : ModuleCat.of S (LocalizedModule.Away f M) ≅ ModuleCat.of S S :=
    (Module.Invertible.free_iff_linearEquiv.mp
      (inferInstance : Module.Free S (LocalizedModule.Away f M))).some.toModuleIso
  let h : (tilde M).restrict ψ ≅ SheafOfModules.unit (Spec (.of S)).ringCatSheaf :=
    tildeRestrictAwayIso M f ≪≫ (tilde.functor (.of S)).mapIso m ≪≫ tildeSelf
  exact ((Scheme.Modules.restrictFunctorCongr
      (basicOpenIsoSpecAway_hom_SpecMap f)).app (tilde M)).symm ≪≫
    (Scheme.Modules.restrictFunctorComp e.hom ψ).app (tilde M) ≪≫
    (Scheme.Modules.restrictFunctor e.hom).mapIso h ≪≫
    Scheme.Modules.restrictUnitIso e.hom

private theorem finiteRankOneLocalGeneratorsOfTrivializations
    {X : Scheme.{u}} (N : X.Modules) {I : Type u} [Finite I]
    (U : I → X.Opens) (hU : IsOpenCover U)
    (e : ∀ i, N.restrict (U i).ι ≅ SheafOfModules.unit (U i).toScheme.ringCatSheaf) :
    ∃ q : N.LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ Finite q.I ∧
        ∀ i, (q.generators i).I = PUnit.{u + 1} := by
  let q : N.LocalGeneratorsData.{u} := schemeRankOneLocalGenerators N U hU e
  refine ⟨q, schemeRankOneLocalGenerators_isLocallyFreeData N U hU e, ?_, ?_⟩
  · exact inferInstanceAs (Finite I)
  · intro i
    exact schemeRankOneLocalGenerators_basis N U hU e i

/-- A finite principal-open cover carries singleton local bases of the tilde
sheaf. This retains rank one in the local-generator data. -/
theorem tildeInvertible_exists_rankOneLocalGenerators :
    ∃ q : (tilde M).LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ Finite q.I ∧
        ∀ i, (q.generators i).I = PUnit.{u + 1} := by
  classical
  have hcover : ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧
      ∀ f ∈ s, Module.Free (Localization.Away f) (LocalizedModule.Away f M) :=
    Module.Invertible.exists_finset_free_localization R M
  obtain ⟨s, hs, hfree⟩ := hcover
  let I : Type u := { f : R // f ∈ s }
  let U : I → (Spec R).Opens := fun i => PrimeSpectrum.basicOpen i.val
  have hU : IsOpenCover U := by
    change (⨆ i : I, PrimeSpectrum.basicOpen i.val) = ⊤
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr
    have hrange : Set.range (fun i : I => i.val) = (s : Set R) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact i.property
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [hrange]
    exact hs
  let e (i : I) : (tilde M).restrict (U i).ι ≅
      SheafOfModules.unit (U i).toScheme.ringCatSheaf := by
    haveI : Module.Free (Localization.Away i.val) (LocalizedModule.Away i.val M) :=
      hfree i.val i.property
    exact tildeInvertibleBasicOpenUnitIso M i.val
  haveI : Finite I := inferInstanceAs (Finite { f : R // f ∈ s })
  exact finiteRankOneLocalGeneratorsOfTrivializations (tilde M) U hU e

/-- Invertible algebraic modules give Mathlib's locally free geometric
sheaves. The preceding theorem records the stronger rank-one local bases. -/
theorem tildeInvertible_isLocallyFree : (tilde M).IsLocallyFree := by
  obtain ⟨q, hq, _, _⟩ := tildeInvertible_exists_rankOneLocalGenerators M
  haveI : q.IsLocallyFreeData := hq
  exact q.isLocallyFree

end Ladic
