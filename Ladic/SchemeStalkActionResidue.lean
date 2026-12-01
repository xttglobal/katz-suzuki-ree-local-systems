/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeStalkAction

/-! Fixing a field-valued point forces the local action to be trivial on
the residue field, including at non-rational points. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u v

theorem schemeStalkAction_residue {G : Type v} [Group G] {X : Scheme.{u}}
    (A : G →* Aut X) {K : Type u} [Field K] (p : Spec (.of K) ⟶ X)
    (hgeom : ∀ g : G, p ≫ (A g).hom = p) (z : Spec (.of K))
    (hfix : ∀ g : G, (A g).hom (p z) = p z) (g : G) (a : X.presheaf.stalk (p z)) :
    residue _ (schemeStalkAction A (p z) hfix g a) = residue _ a := by
  let ψ : X.presheaf.stalk (p z) →+* (Spec (.of K)).residueField z :=
    (residue _).comp (p.stalkMap z).hom
  have hs : stalkMapAt (A g⁻¹).hom (p z) (p z) (hfix g⁻¹) ≫ p.stalkMap z = p.stalkMap z :=
    (stalkMapAt_comp p (A g⁻¹).hom z (p z) (p z) rfl (hfix g⁻¹)).symm.trans
      (stalkMapAt_congr _ _ (hgeom g⁻¹) z (p z) _ rfl)
  letI : IsLocalHom (p.stalkMap z).hom := p.prop z
  letI : IsLocalHom ψ := RingHom.isLocalHom_comp (residue _) (p.stalkMap z).hom
  apply (IsLocalRing.ResidueField.lift ψ).injective
  simp only [IsLocalRing.ResidueField.lift_residue_apply, schemeStalkAction_apply]
  exact congrArg (residue _) (congrArg
    (fun k : X.presheaf.stalk (p z) ⟶ (Spec (.of K)).presheaf.stalk z => k a) hs)

end Ladic
