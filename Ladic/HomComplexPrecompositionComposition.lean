/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HomComplexPrecomposition
public import Ladic.HomComplexPostcomposition

/-! Composition and target naturality of the independent source maps on
Hom complexes. These use zero-degree cochain composition. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits CochainComplex HomologicalComplex
variable {C : Type*} [Category* C] [Abelian C]
  {K L N M M' : CochainComplex C ℤ}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem homComplexPrecomp_comp (f : K ⟶ L) (g : L ⟶ N) (M : CochainComplex C ℤ) :
    homComplexPrecomp g M ≫ homComplexPrecomp f M = homComplexPrecomp (f ≫ g) M := by
  ext n α
  change (HomComplex.Cochain.ofHom f).comp
      ((HomComplex.Cochain.ofHom g).comp α (zero_add n)) (zero_add n) =
    (HomComplex.Cochain.ofHom (f ≫ g)).comp α (zero_add n)
  rw [HomComplex.Cochain.ofHom_comp,
    HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]

theorem homComplexPostcomp_precomp (f : K ⟶ L) (t : M ⟶ M') :
    homComplexPostcomp L t ≫ homComplexPrecomp f M' =
      homComplexPrecomp f M ≫ homComplexPostcomp K t := by
  ext n α
  change (HomComplex.Cochain.ofHom f).comp
      (α.comp (HomComplex.Cochain.ofHom t) (add_zero n)) (zero_add n) =
    ((HomComplex.Cochain.ofHom f).comp α (zero_add n)).comp
      (HomComplex.Cochain.ofHom t) (add_zero n)
  rw [HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]

end Ladic
