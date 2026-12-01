/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeProetaleAbelianTorsorRestriction
import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! Restriction to a weakly etale scheme is exact on the original
abelian sheaves. Quotient local lifts are inherited through the slice
topology and equivalence of small sites. -/

noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w w'

theorem nativeAbelianOverPullback_preservesEpimorphisms
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C) :
    (J.overPullback Ab.{max u v} U).PreservesEpimorphisms := by
  constructor
  intro F G φ hφ
  letI : Sheaf.IsLocallySurjective φ :=
    (Sheaf.isLocallySurjective_iff_epi' Ab.{max u v} φ).mpr hφ
  letI : Sheaf.IsLocallySurjective ((J.overPullback Ab.{max u v} U).map φ) := by
    constructor
    intro V s
    exact J.overEquiv_symm_mem_over V (Presheaf.imageSieve φ.hom s)
      (Presheaf.imageSieve_mem J φ.hom s)
  infer_instance

def nativeProetaleWeaklyEtaleAbelianRestriction {X : Scheme.{u}} (U : X.ProEt) :
    Sheaf (ProEt.topology X) Ab.{u+1} ⥤
      Sheaf (ProEt.topology U.left) Ab.{u+1} :=
  nativeProetaleAbelianRestrictionFunctor U

def nativeProetaleAbelianRestrictionSliceIso {X : Scheme.{u}} (U : X.ProEt) :
    letI : WeaklyEtale U.hom := U.prop
    (ProEt.topology X).overPullback Ab.{u+1} (nativeProetaleCanonicalObject U) ⋙
      (proetaleSliceSheafEquivalence (nativeProetaleCanonicalObject U) Ab.{u+1}).functor ≅
        nativeProetaleWeaklyEtaleAbelianRestriction U := by
  letI : WeaklyEtale U.hom := U.prop
  letI : (proetaleCompose U.hom).IsContinuous (ProEt.topology U.left) (ProEt.topology X) :=
    proetaleCompose_continuous U.hom
  letI : (proetaleSliceInverse (nativeProetaleCanonicalObject U)).IsContinuous
      (ProEt.topology U.left) ((ProEt.topology X).over (nativeProetaleCanonicalObject U)) :=
    proetaleSliceInverse_continuous (nativeProetaleCanonicalObject U)
  exact Functor.sheafPushforwardContinuousComp
    (proetaleSliceInverse (nativeProetaleCanonicalObject U)) (Over.forget (nativeProetaleCanonicalObject U)) Ab.{u+1}
    (ProEt.topology U.left) ((ProEt.topology X).over (nativeProetaleCanonicalObject U)) (ProEt.topology X)

instance nativeProetaleWeaklyEtaleAbelianRestriction_additive
    {X : Scheme.{u}} (U : X.ProEt) :
    (nativeProetaleWeaklyEtaleAbelianRestriction U).Additive where
  map_add {_ _ f g} := by
    letI : WeaklyEtale U.hom := U.prop
    letI : (proetaleCompose U.hom).IsContinuous (ProEt.topology U.left) (ProEt.topology X) :=
      proetaleCompose_continuous U.hom
    ext V : 2
    rfl

theorem nativeProetaleAbelianRestriction_preservesEpimorphisms
    {X : Scheme.{u}} (U : X.ProEt) :
    (nativeProetaleWeaklyEtaleAbelianRestriction U).PreservesEpimorphisms := by
  letI : WeaklyEtale U.hom := U.prop
  letI : (proetaleCompose U.hom).IsContinuous (ProEt.topology U.left) (ProEt.topology X) :=
    proetaleCompose_continuous U.hom
  let Q := (ProEt.topology X).overPullback Ab.{u+1} (nativeProetaleCanonicalObject U)
  letI : Q.PreservesEpimorphisms :=
    nativeAbelianOverPullback_preservesEpimorphisms (ProEt.topology X) (nativeProetaleCanonicalObject U)
  let e := proetaleSliceSheafEquivalence (nativeProetaleCanonicalObject U) Ab.{u+1}
  letI : e.functor.PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction e.toAdjunction
  letI : (Q ⋙ e.functor).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_comp Q e.functor
  exact @Functor.preservesEpimorphisms.of_iso _ _ _ _
    (Q ⋙ e.functor) (nativeProetaleWeaklyEtaleAbelianRestriction U)
    (Functor.preservesEpimorphisms_comp Q e.functor)
    (nativeProetaleAbelianRestrictionSliceIso U)

instance nativeProetaleAbelianRestriction_preservesLimitsOfShape
    {X : Scheme.{u}} (U : X.ProEt) (I : Type w) [Category.{w'} I] [HasLimitsOfShape I Ab.{u+1}] :
    PreservesLimitsOfShape I (nativeProetaleWeaklyEtaleAbelianRestriction U) := by
  letI : WeaklyEtale U.hom := U.prop
  letI : (proetaleCompose U.hom).IsContinuous (ProEt.topology U.left) (ProEt.topology X) :=
    proetaleCompose_continuous U.hom
  let R := nativeProetaleWeaklyEtaleAbelianRestriction U
  let G := sheafToPresheaf (ProEt.topology U.left) Ab.{u+1}
  haveI : PreservesLimitsOfShape I (R ⋙ G) := by
    change PreservesLimitsOfShape I
      (sheafToPresheaf (ProEt.topology X) Ab.{u+1} ⋙
        (Functor.whiskeringLeft _ _ _).obj (proetaleCompose U.hom).op)
    letI : PreservesLimitsOfShape I
        ((Functor.whiskeringLeft U.left.ProEtᵒᵖ X.ProEtᵒᵖ Ab.{u+1}).obj
          (proetaleCompose U.hom).op) :=
      whiskeringLeft_preservesLimitsOfShape (D := Ab.{u+1}) I (proetaleCompose U.hom).op
    exact comp_preservesLimitsOfShape _ _
  exact preservesLimitsOfShape_of_reflects_of_preserves R G

theorem nativeProetaleAbelianRestriction_preservesHomology
    {X : Scheme.{u}} (U : X.ProEt) :
    (nativeProetaleWeaklyEtaleAbelianRestriction U).PreservesHomology := by
  letI : WeaklyEtale U.hom := U.prop
  letI : (proetaleCompose U.hom).IsContinuous (ProEt.topology U.left) (ProEt.topology X) :=
    proetaleCompose_continuous U.hom
  let R := nativeProetaleWeaklyEtaleAbelianRestriction U
  letI : R.PreservesEpimorphisms := nativeProetaleAbelianRestriction_preservesEpimorphisms U
  exact Functor.preservesHomology_of_preservesEpis_and_kernels R

end Ladic
