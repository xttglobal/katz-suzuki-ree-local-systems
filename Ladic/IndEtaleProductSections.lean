/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleDisjointSections
public import Ladic.IndEtaleProductCover

@[expose] public section
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Sheaf sections on the factors of a finite ring product glue uniquely
over its spectrum, with each projection equation retained. -/
theorem indEtaleProductSheaf_glue (R : Type u) [CommRing R]
    {K : Type u} [Finite K] (B : K → IndEtaleAlgebra R)
    (F : Sheaf (ProEt.topology (Spec (.of R))) (Type v))
    (s : ∀ k, F.obj.obj (op ((indEtaleAlgebraSpec R).obj (.op (B k))))) :
    ∃! t : F.obj.obj (op ((indEtaleAlgebraSpec R).obj (.op (indEtaleAlgebraPi R B)))),
      ∀ k, F.obj.map ((indEtaleAlgebraSpec R).map (indEtaleAlgebraPiProj R B k).op).op t = s k := by
  let f (k : K) := (indEtaleAlgebraSpec R).map (indEtaleAlgebraPiProj R B k).op
  haveI (k : K) : IsOpenImmersion (f k).left :=
    AlgebraicGeometry.instIsOpenImmersionMapOfHomForallEvalRingHom.{u, u}
      k (fun k => (B k).obj)
  haveI (k : K) : Mono (f k) :=
    (ProEt.forget _ ⋙ Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (f k).left))
  have hc := proetale_etale_family_cover f (fun x => by
    obtain ⟨k, y, hy⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq x
    exact ⟨k, y, hy⟩)
  apply proetaleSheaf_disjoint_glue F f hc
  intro i j hij
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ he
  have he' : (⟨i, x⟩ : Σ k, PrimeSpectrum (B k).obj) = ⟨j, y⟩ := by
    apply PrimeSpectrum.sigmaToPi_injective (fun k => (B k).obj)
    exact he
  exact hij (congrArg Sigma.fst he')

end Ladic
