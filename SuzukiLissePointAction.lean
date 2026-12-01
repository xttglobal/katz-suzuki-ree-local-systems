/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PointedLisseFunctoriality
import SuzukiGrossMonodromyLisse

noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic Katz
set_option autoImplicit false

private theorem identifySectionsAction {E Ω : Type} [NormedField E] [Field Ω] {X : Scheme}
    (x : Spec (.of Ω) ⟶ X) (s t : Spec (.of Ω) ⟶ Spec (.of Ω))
    (hs : s ≫ x = x) (ht : t ≫ x = x) (e : s = t) :
    pointSectionsAction E x s hs = pointSectionsAction E x t ht := by
  cases e
  rfl

def identityLisseAction {E Ω : Type} [NormedField E] [Field Ω] [IsAlgClosed Ω] {X : Scheme}
    (x : Spec (.of Ω) ⟶ X) (A : SheafOfModules (largeCoefficientRing X E)) (d : ℕ)
    (p : ContinuousPointedLisseAction E x A d) :
    LisseStalkMonodromy (𝟙 X) x x (Category.comp_id x) A where
  action := p.action
  geometricPoint g s hs hg t ht he :=
    (congrArg p.action hg).trans ((p.atPoint s hs).trans
      (congrArg (fun η : pointSections E x ⟶ pointSections E x => (η.app A).hom)
        (identifySectionsAction (E := E) x s.hom t hs ht he)))

end Suzuki.GrossMonodromy
