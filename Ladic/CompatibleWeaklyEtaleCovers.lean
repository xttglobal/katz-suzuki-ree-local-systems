/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleCancellation
public import Ladic.CompatibleStrictCovers

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- In the compatible strict covers of a weakly étale ring map, the
induced vertical map is weakly étale and preserves closed points.
This is the square preceding the ind-Zariski step in BS Theorem 2.3.4. -/
theorem compatibleStrictCovers_weaklyEtale (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] [Algebra.WeaklyEtale R B] :
    ∃ g : compatibleStrictSource R B →+* wStrictCover B,
      g.comp (algebraMap R (compatibleStrictSource R B)) =
        (algebraMap B (wStrictCover B)).comp (algebraMap R B) ∧
      RingHomWeaklyEtale g ∧
      ∀ (q : Ideal (wStrictCover B)), q.IsMaximal → (q.comap g).IsMaximal := by
  obtain ⟨g, hg, hclosed⟩ := compatibleStrictCover_map R B
  refine ⟨g, hg, ?_, hclosed⟩
  let S := compatibleStrictSource R B
  let T := wStrictCover B
  letI : Algebra R T := Algebra.compHom T (algebraMap R B)
  haveI : IsScalarTower R B T := .of_algebraMap_eq (fun _ => rfl)
  letI : Algebra S T := g.toAlgebra
  haveI : IsScalarTower R S T := .of_algebraMap_eq (fun r =>
    (DFunLike.congr_fun hg r).symm)
  haveI : Algebra.WeaklyEtale R S :=
    indEtale_weaklyEtale R S (compatibleStrictSource_properties R B).1
  haveI : Algebra.WeaklyEtale B T :=
    indEtale_weaklyEtale B T (wStrictCover_properties B).1
  haveI : Algebra.WeaklyEtale R T := Algebra.WeaklyEtale.trans R B T
  exact weaklyEtale_of_restrictScalars R S T

end Ladic
