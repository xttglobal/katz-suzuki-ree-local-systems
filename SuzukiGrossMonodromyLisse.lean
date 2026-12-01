/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyGeometry
import SuzukiPointDescent

/-! The geometric monodromy of the descended sheaf and its local action
on the same Fourier stalk. The lisse stalk functor comparison is the
general equivalence of SGA 1, Exposé V §7, applied at the finite
coefficient levels and then to the coefficient field. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic
set_option autoImplicit false

/-- Standard lisse monodromy on the supplied geometric stalk, with its
geometric-point functoriality. Here the lisse sheaf on `X` is the
pullback of `A` along `f`, and `y = x ≫ f` identifies its stalk. -/
structure LisseStalkMonodromy {E Ω : Type} [Field E] [TopologicalSpace E]
    [IsTopologicalRing E] [Field Ω] [IsAlgClosed Ω] {X S : Scheme}
    (f : X ⟶ S) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ S)
    (identify : x ≫ f = y)
    (A : SheafOfModules.{1} (largeCoefficientRing S E)) where
  action : Representation E (FiniteEtaleFundamentalGroup x) ((pointSections E y).obj A)
  geometricPoint (g : FiniteEtaleFundamentalGroup x)
      (s : Spec (.of Ω) ≅ Spec (.of Ω)) (hs : s.hom ≫ x = x)
      (hg : g = finiteEtaleFiberPrecompose x s hs)
      (t : Spec (.of Ω) ⟶ Spec (.of Ω)) (ht : t ≫ y = y) (he : s.hom = t) :
    action g = ((pointSectionsAction E y t ht).app A).hom

/-- Precomposing a geometric fibre uses only the given point isomorphism. -/
theorem fibrePrecompose_congr {Ω : Type} [Field Ω] [IsAlgClosed Ω] {X : Scheme}
    (ξ : Spec (.of Ω) ⟶ X) (s t : Spec (.of Ω) ≅ Spec (.of Ω))
    (hs : s.hom ≫ ξ = ξ) (ht : t.hom ≫ ξ = ξ) (h : s = t) :
    finiteEtaleFiberPrecompose ξ s hs = finiteEtaleFiberPrecompose ξ t ht := by
  subst t
  rfl

end Suzuki.GrossMonodromy
