/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtInjectiveResolutionComparison

/-! Postcomposition on the Hom complex, its cohomology classes, and the
comparison with shifted morphisms in the homotopy category. -/
@[expose] public noncomputable section
universe v u
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CochainComplex HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : CochainComplex C ℤ) {L M : CochainComplex C ℤ} (φ : L ⟶ M)

def homComplexPostcomp : HomComplex K L ⟶ HomComplex K M where
  f n := AddCommGrpCat.ofHom
    { toFun α := α.comp (HomComplex.Cochain.ofHom φ) (add_zero n)
      map_zero' := by simp
      map_add' α β := by simp }
  comm' i j _ := by
    ext α
    change HomComplex.δ i j (α.comp (HomComplex.Cochain.ofHom φ) (add_zero i)) =
      (HomComplex.δ i j α).comp (HomComplex.Cochain.ofHom φ) (add_zero j)
    simp

def homComplexCocyclePostcomp (n : ℤ) :
    HomComplex.Cocycle K L n →+ HomComplex.Cocycle K M n where
  toFun z := z.postcomp φ
  map_zero' := by ext; simp [HomComplex.Cocycle.postcomp]
  map_add' z w := by ext; simp [HomComplex.Cocycle.postcomp]

def homComplexCohomologyPostcomp (n : ℤ) :
    HomComplex.CohomologyClass K L n →+ HomComplex.CohomologyClass K M n :=
  HomComplex.CohomologyClass.descAddMonoidHom
    ((HomComplex.CohomologyClass.mkAddMonoidHom K M n).comp
      (homComplexCocyclePostcomp K φ n)) (by
        rintro z ⟨m, hm, β, hβ⟩
        change HomComplex.CohomologyClass.mk (z.postcomp φ) = 0
        rw [HomComplex.CohomologyClass.mk_eq_zero_iff]
        refine ⟨m, hm, β.comp (HomComplex.Cochain.ofHom φ) (add_zero m), ?_⟩
        rw [HomComplex.δ_comp_ofHom, hβ]
        rfl)

theorem homComplexCohomologyPostcomp_mk (n : ℤ) (z : HomComplex.Cocycle K L n) :
    homComplexCohomologyPostcomp K φ n (HomComplex.CohomologyClass.mk z) =
      HomComplex.CohomologyClass.mk (z.postcomp φ) := rfl

def homComplexPostcompLeftHomologyMapData (n : ℤ) :
    ShortComplex.LeftHomologyMapData
      ((shortComplexFunctor AddCommGrpCat (.up ℤ) n).map (homComplexPostcomp K φ))
      (HomComplex.leftHomologyData K L n) (HomComplex.leftHomologyData K M n) where
  φK := AddCommGrpCat.ofHom (homComplexCocyclePostcomp K φ n)
  φH := AddCommGrpCat.ofHom (homComplexCohomologyPostcomp K φ n)
  commi := by ext z; rfl
  commf' := by
    apply (cancel_mono (HomComplex.leftHomologyData K M n).i).mp
    have hi : AddCommGrpCat.ofHom (homComplexCocyclePostcomp K φ n) ≫
        (HomComplex.leftHomologyData K M n).i =
      (HomComplex.leftHomologyData K L n).i ≫ (homComplexPostcomp K φ).f n := by
      ext z
      rfl
    rw [Category.assoc, hi, ← Category.assoc, ShortComplex.LeftHomologyData.f'_i,
      Category.assoc, ShortComplex.LeftHomologyData.f'_i]
    exact ((shortComplexFunctor AddCommGrpCat (.up ℤ) n).map
      (homComplexPostcomp K φ)).comm₁₂.symm
  commπ := by ext z; rfl

theorem homComplexHomologyAddEquiv_postcomp (n : ℤ) (x : (HomComplex K L).homology n) :
    HomComplex.homologyAddEquiv K M n (homologyMap (homComplexPostcomp K φ) n x) =
      homComplexCohomologyPostcomp K φ n (HomComplex.homologyAddEquiv K L n x) :=
  ConcreteCategory.congr_hom (homComplexPostcompLeftHomologyMapData K φ n).homologyMap_comm x

theorem homComplexCohomologyHomAddEquiv_postcomp (n : ℤ)
    (x : HomComplex.CohomologyClass K L n) :
    HomComplex.CohomologyClass.homAddEquiv (homComplexCohomologyPostcomp K φ n x) =
      HomComplex.CohomologyClass.homAddEquiv x ≫
        (HomotopyCategory.quotient C (.up ℤ)).map (φ⟦n⟧') := by
  obtain ⟨z, rfl⟩ := HomComplex.CohomologyClass.mk_surjective x
  change (HomotopyCategory.quotient C (.up ℤ)).map
    (HomComplex.Cocycle.equivHomShift.symm (z.postcomp φ)) = _
  rw [HomComplex.Cocycle.equivHomShift_symm_postcomp, Functor.map_comp]
  rfl

theorem homComplexSingleCoyonedaIso_naturality (X : C) :
    homComplexPostcomp ((CochainComplex.singleFunctor C 0).obj X) φ ≫
      (homComplexSingleCoyonedaIso X M).hom =
    (homComplexSingleCoyonedaIso X L).hom ≫
      ((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (.up ℤ)).map φ := by
  ext n α
  obtain ⟨f, rfl⟩ := HomComplex.Cochain.fromSingleMk_surjective α n (zero_add n)
  change HomComplex.Cochain.fromSingleEquiv (zero_add n)
    ((HomComplex.Cochain.fromSingleMk f (zero_add n)).comp
      (HomComplex.Cochain.ofHom φ) (add_zero n)) =
    HomComplex.Cochain.fromSingleEquiv (zero_add n)
      (HomComplex.Cochain.fromSingleMk f (zero_add n)) ≫ φ.f n
  rw [← HomComplex.Cochain.fromSingleMk_postcomp]
  simp

end Ladic
