/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QcProetaleFiniteAffineTorsorCover
import Ladic.ExtExactFunctorHigherCoherence
import Mathlib.CategoryTheory.Sites.EpiMono

/-! Epimorphism sections on compact pro-etale objects lift on
constructed finite affine covers. In particular this applies to the
injective-cokernel quotient used to present Ext2. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable {X : Scheme.{u}}

theorem proetaleEpi_exists_finite_affine_section_lifts
    {F G : Sheaf (ProEt.topology X) Ab.{u+1}} (q : F ⟶ G) [Epi q]
    (T : X.ProEt) [CompactSpace T.left] (a : G.obj.obj (op T)) :
    ∃ (I : Type u) (_ : Finite I) (U : I → X.ProEt) (f : ∀ i, U i ⟶ T)
      (b : ∀ i, F.obj.obj (op (U i))),
      (∀ i, IsAffine (U i).left) ∧
      (∀ i, q.hom.app (op (U i)) (b i) = G.obj.map (f i).op a) ∧
      ∀ t : T.left, ∃ i, t ∈ Set.range (f i).left := by
  classical
  letI : Sheaf.IsLocallySurjective q :=
    (Sheaf.isLocallySurjective_iff_epi' Ab.{u+1} q).mpr inferInstance
  have hS : Presheaf.imageSieve q.hom a ∈ ProEt.topology X T :=
    Presheaf.imageSieve_mem (ProEt.topology X) q.hom a
  obtain ⟨I, hI, U, f, hA, hl, hc⟩ :=
    proetale_qc_cover_finite_affine_refinement T _ hS
  refine ⟨I, hI, U, f, fun i => (hl i).choose, hA, ?_, hc⟩
  intro i
  exact (hl i).choose_spec

theorem proetaleInjectiveCokernel_exists_finite_affine_section_lifts
    (F : Sheaf (ProEt.topology X) Ab.{u+1})
    (T : X.ProEt) [CompactSpace T.left]
    (a : (injectiveCokernelSequence F).X₃.obj.obj (op T)) :
    ∃ (I : Type u) (_ : Finite I) (U : I → X.ProEt) (f : ∀ i, U i ⟶ T)
      (b : ∀ i, (injectiveCokernelSequence F).X₂.obj.obj (op (U i))),
      (∀ i, IsAffine (U i).left) ∧
      (∀ i, (injectiveCokernelSequence F).g.hom.app (op (U i)) (b i) =
        (injectiveCokernelSequence F).X₃.obj.map (f i).op a) ∧
      ∀ t : T.left, ∃ i, t ∈ Set.range (f i).left := by
  letI : Epi (injectiveCokernelSequence F).g :=
    (injectiveCokernelSequence_shortExact F).epi_g
  exact proetaleEpi_exists_finite_affine_section_lifts
    (injectiveCokernelSequence F).g T a

end Ladic
