/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WStrictLocalImages
public import Ladic.CompatibleWeaklyEtaleCovers

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Bhatt–Scholze Theorem 2.3.4 with a specified refinement ring. The
faithfully flat ind-étale strict cover of B is ind-étale over every base
R for which R→B is weakly étale. -/
theorem weaklyEtale_wStrictCover_isIndEtale (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] [Algebra.WeaklyEtale R B] :
    letI : Algebra R (wStrictCover B) := Algebra.compHom (wStrictCover B) (algebraMap R B)
    IsIndEtale R (wStrictCover B) := by
  let T := wStrictCover B
  let C := compatibleStrictSource R B
  letI : Algebra R T := Algebra.compHom T (algebraMap R B)
  obtain ⟨g, hg, hw, hclosed⟩ := compatibleStrictCovers_weaklyEtale R B
  letI : Algebra C T := g.toAlgebra
  haveI : IsScalarTower R C T := .of_algebraMap_eq
    (fun r => (DFunLike.congr_fun hg r).symm)
  haveI : Algebra.WeaklyEtale C T := hw
  exact indEtale_of_wStrictLocal_intermediate R C T
    (compatibleStrictSource_properties R B).1
    (compatibleStrictSource_properties R B).2.2
    (wStrictCover_properties B).2.2.1.2 hclosed

/-- The full refinement theorem: a weakly étale map R→B admits a
faithfully flat ind-étale B-algebra which is ind-étale over R. The
witnesses include the algebra structure and scalar tower. -/
theorem weaklyEtale_exists_faithfullyFlat_indEtale (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] [Algebra.WeaklyEtale R B] :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (_ : Algebra B T),
      IsScalarTower R B T ∧ IsIndEtale R T ∧ IsIndEtale B T ∧
        Module.FaithfullyFlat B T ∧ IsWStrictLocalRing T := by
  let T := wStrictCover B
  letI : Algebra R T := Algebra.compHom T (algebraMap R B)
  haveI : IsScalarTower R B T := .of_algebraMap_eq (fun _ => rfl)
  exact ⟨T, inferInstance, inferInstance, inferInstance, inferInstance,
    weaklyEtale_wStrictCover_isIndEtale R B, wStrictCover_properties B⟩

end Ladic
