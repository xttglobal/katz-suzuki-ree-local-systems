/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HomComplexDerivedCocycleComparison

/-! Source precomposition on Hom complexes and their independent
homology. The K-injective localization comparison sends this map to
precomposition by the localized source morphism. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits CochainComplex HomologicalComplex
variable {C : Type*} [Category* C] [Abelian C]
  {K L : CochainComplex C ℤ} (φ : K ⟶ L) (M : CochainComplex C ℤ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def homComplexPrecomp : HomComplex L M ⟶ HomComplex K M where
  f n := AddCommGrpCat.ofHom
    { toFun α := (HomComplex.Cochain.ofHom φ).comp α (zero_add n)
      map_zero' := by simp
      map_add' α β := by simp }
  comm' i j _ := by
    ext α
    change HomComplex.δ i j
        ((HomComplex.Cochain.ofHom φ).comp α (zero_add i)) =
      (HomComplex.Cochain.ofHom φ).comp (HomComplex.δ i j α) (zero_add j)
    exact HomComplex.δ_ofHom_comp φ α j

def homComplexCocyclePrecomp (n : ℤ) :
    HomComplex.Cocycle L M n →+ HomComplex.Cocycle K M n where
  toFun z := z.precomp φ
  map_zero' := by ext; simp [HomComplex.Cocycle.precomp]
  map_add' z w := by ext; simp [HomComplex.Cocycle.precomp]

def homComplexCohomologyPrecomp (n : ℤ) :
    HomComplex.CohomologyClass L M n →+ HomComplex.CohomologyClass K M n :=
  HomComplex.CohomologyClass.descAddMonoidHom
    ((HomComplex.CohomologyClass.mkAddMonoidHom K M n).comp
      (homComplexCocyclePrecomp φ M n)) (by
        rintro z ⟨m, hm, β, hβ⟩
        change HomComplex.CohomologyClass.mk (z.precomp φ) = 0
        rw [HomComplex.CohomologyClass.mk_eq_zero_iff]
        refine ⟨m, hm, (HomComplex.Cochain.ofHom φ).comp β (zero_add m), ?_⟩
        rw [HomComplex.δ_ofHom_comp, hβ]
        rfl)

theorem homComplexCohomologyPrecomp_mk (n : ℤ) (z : HomComplex.Cocycle L M n) :
    homComplexCohomologyPrecomp φ M n (HomComplex.CohomologyClass.mk z) =
      HomComplex.CohomologyClass.mk (z.precomp φ) := rfl

def homComplexPrecompLeftHomologyMapData (n : ℤ) :
    ShortComplex.LeftHomologyMapData
      ((shortComplexFunctor AddCommGrpCat (.up ℤ) n).map (homComplexPrecomp φ M))
      (HomComplex.leftHomologyData L M n) (HomComplex.leftHomologyData K M n) where
  φK := AddCommGrpCat.ofHom (homComplexCocyclePrecomp φ M n)
  φH := AddCommGrpCat.ofHom (homComplexCohomologyPrecomp φ M n)
  commi := by ext z; rfl
  commf' := by
    apply (cancel_mono (HomComplex.leftHomologyData K M n).i).mp
    have hi : AddCommGrpCat.ofHom (homComplexCocyclePrecomp φ M n) ≫
        (HomComplex.leftHomologyData K M n).i =
      (HomComplex.leftHomologyData L M n).i ≫ (homComplexPrecomp φ M).f n := by
      ext z
      rfl
    rw [Category.assoc, hi, ← Category.assoc, ShortComplex.LeftHomologyData.f'_i,
      Category.assoc, ShortComplex.LeftHomologyData.f'_i]
    exact ((shortComplexFunctor AddCommGrpCat (.up ℤ) n).map
      (homComplexPrecomp φ M)).comm₁₂.symm
  commπ := by ext z; rfl

theorem homComplexHomologyAddEquiv_precomp
    (n : ℤ) (x : (HomComplex L M).homology n) :
    HomComplex.homologyAddEquiv K M n (homologyMap (homComplexPrecomp φ M) n x) =
      homComplexCohomologyPrecomp φ M n (HomComplex.homologyAddEquiv L M n x) :=
  ConcreteCategory.congr_hom (homComplexPrecompLeftHomologyMapData φ M n).homologyMap_comm x

theorem homComplexDerivedHomAddEquiv_precomp [HasDerivedCategory C]
    [CochainComplex.IsKInjective M] (n : ℤ) (x : (HomComplex L M).homology n) :
    homComplexDerivedHomAddEquiv K M n (homologyMap (homComplexPrecomp φ M) n x) =
      DerivedCategory.Q.map φ ≫ homComplexDerivedHomAddEquiv L M n x := by
  let e := HomComplex.homologyAddEquiv L M n
  obtain ⟨z, hz⟩ := HomComplex.CohomologyClass.mk_surjective (e x)
  have hx : x = e.symm (HomComplex.CohomologyClass.mk z) :=
    e.injective (hz.symm.trans (e.apply_symm_apply _).symm)
  subst x
  have hy : homologyMap (homComplexPrecomp φ M) n
      (e.symm (HomComplex.CohomologyClass.mk z)) =
      (HomComplex.homologyAddEquiv K M n).symm
        (HomComplex.CohomologyClass.mk (z.precomp φ)) := by
    apply (HomComplex.homologyAddEquiv K M n).injective
    exact (homComplexHomologyAddEquiv_precomp φ M n _).trans
      ((congrArg (homComplexCohomologyPrecomp φ M n) (e.apply_symm_apply _)).trans
        ((homComplexCohomologyPrecomp_mk φ M n z).trans
          ((HomComplex.homologyAddEquiv K M n).apply_symm_apply _).symm))
  rw [hy, homComplexDerivedHomAddEquiv_cocycle,
    homComplexDerivedHomAddEquiv_cocycle,
    HomComplex.Cocycle.equivHomShift_symm_precomp,
    DerivedCategory.Q.map_comp, Category.assoc]

end Ladic
