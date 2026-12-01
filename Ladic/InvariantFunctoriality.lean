/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.InvariantSheaf

@[expose] public section

/-! Equivariant maps and isomorphisms induce maps and isomorphisms of fixed sheaves. -/
open CategoryTheory Limits
universe v w w' z
namespace Ladic
variable {C : Type w} [Category.{w'} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{v}} {G : Type z} [Group G] [Finite G]
  {M N P : SheafOfModules.{v} R}
  (ρ : G →* Aut M) (σ : G →* Aut N)

noncomputable def invariantSheafMap (f : M ⟶ N)
    (hf : ∀ g, (ρ g).hom ≫ f = f ≫ (σ g).hom) :
    invariantSheaf ρ ⟶ invariantSheaf σ :=
  invariantSheafLift σ (invariantSheafι ρ ≫ f) (fun g => by
    rw [Category.assoc, ← hf g, ← Category.assoc, invariantSheafι_fixed])

@[reassoc (attr := simp)]
theorem invariantSheafMap_ι (f : M ⟶ N)
    (hf : ∀ g, (ρ g).hom ≫ f = f ≫ (σ g).hom) :
    invariantSheafMap ρ σ f hf ≫ invariantSheafι σ = invariantSheafι ρ ≫ f :=
  invariantSheafLift_ι _ _ _

noncomputable def invariantSheafIso (e : M ≅ N)
    (he : ∀ g, (ρ g).hom ≫ e.hom = e.hom ≫ (σ g).hom) :
    invariantSheaf ρ ≅ invariantSheaf σ where
  hom := invariantSheafMap ρ σ e.hom he
  inv := invariantSheafMap σ ρ e.inv (fun g => by
    apply (cancel_mono e.hom).mp
    simp only [Category.assoc, e.inv_hom_id, Category.comp_id]
    rw [he g, e.inv_hom_id_assoc])
  hom_inv_id := by
    apply invariantSheaf_hom_ext ρ
    simp
  inv_hom_id := by
    apply invariantSheaf_hom_ext σ
    simp
end Ladic
