/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgProducts
public import Ladic.IndEtaleBaseChange
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Finite ring products of ind-étale algebras are ind-étale. The witness is
a filtered diagram of finite products of étale stages. -/
theorem indEtale_pi (R : Type u) [CommRing R] {K : Type u} [Finite K]
    (B : K → Type u) [∀ k, CommRing (B k)] [∀ k, Algebra R (B k)]
    (hB : ∀ k, IsIndEtale R (B k)) : IsIndEtale R (∀ k, B k) := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  choose J hJ hj F hF he using hB
  letI (k : K) := hJ k
  haveI (k : K) := hj k
  let G (k : K) : (∀ k, J k) ⥤ CommAlgCat R := Pi.eval J k ⋙ F k
  let P : (∀ k, J k) ⥤ CommAlgCat R := ∏ᶜ G
  refine ⟨(∀ k, J k), inferInstance, inferInstance, P, ?_, ⟨?_⟩⟩
  · intro j
    haveI (k : K) : Algebra.Etale R ((G k).obj j) := hF k (j k)
    let e : P.obj j ≅ CommAlgCat.of R (∀ k, (G k).obj j) :=
      piObjIso G j ≪≫ commAlgPiIso R (fun k => (G k).obj j)
    exact Algebra.Etale.of_equiv (CommAlgCat.algEquivOfIso e).symm
  · let e (k : K) : colimit (G k) ≅ CommAlgCat.of R (B k) :=
      Functor.Final.colimitIso (Pi.eval J k) (F k) ≪≫ Classical.choice (he k)
    exact PreservesProduct.iso (colim : ((∀ k, J k) ⥤ CommAlgCat R) ⥤ _) G ≪≫
      Pi.mapIso e ≪≫ commAlgPiIso R (fun k => CommAlgCat.of R (B k))

end Ladic
