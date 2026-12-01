/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.Grp.Colimits

/-! The colimit scalar action on a module stalk is uniquely determined by
simultaneous ring and module germs on any open-chart basis. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable instance nativeSchemeStalkModule {Y : Scheme.{u}} (M : Y.Modules) (y : Y) :
    Module (Y.presheaf.stalk y) (M.presheaf.stalk y) := by
  change Module (Y.presheaf.stalk y) ↑(TopCat.Presheaf.stalk (C := Ab) M.val.presheaf y)
  infer_instance

def nativeSchemeStalkSMul {Y : Scheme.{u}} (M : Y.Modules) (y : Y) :
    Y.presheaf.stalk y → M.presheaf.stalk y → M.presheaf.stalk y :=
  fun r ω => r • ω

theorem nativeSchemeStalkSMul_germ {Y : Scheme.{u}} (M : Y.Modules) (y : Y)
    (U : Y.Opens) (hy : y ∈ U) (r : Γ(Y, U)) (ω : Γ(M, U)) :
    nativeSchemeStalkSMul M y (Y.presheaf.germ U y hy r) (M.presheaf.germ U y hy ω) =
      M.presheaf.germ U y hy (r • ω) :=
  (PresheafOfModules.germ_smul M.val y U hy r ω).symm

theorem nativeOpenStalkScalarActions_eq_of_germs {X Y : Scheme.{u}}
    (g : X ⟶ Y) [IsOpenImmersion g] (M : Y.Modules) (x : X)
    (a b : Y.presheaf.stalk (g x) → M.presheaf.stalk (g x) → M.presheaf.stalk (g x))
    (h : ∀ (V : X.Opens) (hx : x ∈ V) (r : Γ(Y, g ''ᵁ V)) (ω : Γ(M, g ''ᵁ V)),
      a (Y.presheaf.germ (g ''ᵁ V) (g x) (by simpa) r)
        (M.presheaf.germ (g ''ᵁ V) (g x) (by simpa) ω) =
      b (Y.presheaf.germ (g ''ᵁ V) (g x) (by simpa) r)
        (M.presheaf.germ (g ''ᵁ V) (g x) (by simpa) ω)) : a = b := by
  funext r ω
  obtain ⟨U, hxU, r, rfl⟩ := Y.presheaf.exists_germ_eq r
  obtain ⟨V, hxV, ω, rfl⟩ := M.presheaf.exists_germ_eq ω
  let W := g ⁻¹ᵁ (U ⊓ V)
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  let jr : g ''ᵁ W ⟶ U := homOfLE ((g.image_preimage_le (U ⊓ V)).trans inf_le_left)
  let jm : g ''ᵁ W ⟶ V := homOfLE ((g.image_preimage_le (U ⊓ V)).trans inf_le_right)
  have hr := Y.presheaf.germ_res_apply jr (g x) (by simpa using hxW) r
  have hm := M.presheaf.germ_res_apply jm (g x) (by simpa using hxW) ω
  rw [← hr, ← hm]
  exact h W hxW (Y.presheaf.map jr.op r) (M.presheaf.map jm.op ω)

end Ladic
