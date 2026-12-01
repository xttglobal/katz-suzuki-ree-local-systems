/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyLisse

/-! Pullback through the map on geometric products of finite-etale fibres
preserves the lisse realization on the same stalk. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic
set_option autoImplicit false

def LisseStalkMonodromy.pullback {E Ω : Type} [Field E] [TopologicalSpace E]
    [IsTopologicalRing E] [Field Ω] [IsAlgClosed Ω] {X S Z : Scheme}
    (g : Z ⟶ X) (z : Spec (.of Ω) ⟶ Z)
    {f : X ⟶ S} {y : Spec (.of Ω) ⟶ S}
    {upper : (z ≫ g) ≫ f = y} (lower : z ≫ (g ≫ f) = y)
    {A : SheafOfModules.{1} (largeCoefficientRing S E)}
    (r : LisseStalkMonodromy f (z ≫ g) y upper A) :
    LisseStalkMonodromy (g ≫ f) z y lower A where
  action := r.action.comp (finiteEtaleBaseChangeFundamentalGroupMap g z)
  geometricPoint h s hs he t ht hst := by
    let α := finiteEtaleBaseChangeFundamentalGroupMap g z
    have hs' : s.hom ≫ (z ≫ g) = z ≫ g :=
      (Category.assoc s.hom z g).symm.trans (congrArg (· ≫ g) hs)
    have hα : α h = finiteEtaleFiberPrecompose (z ≫ g) s hs' :=
      (congrArg (fun p => α p) he).trans
        (finiteEtaleBaseChangeFundamentalGroupMap_precompose g z s hs)
    exact r.geometricPoint (α h) s hs' hα t ht hst

end Suzuki.GrossMonodromy
