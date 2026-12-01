/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Local lifts through a module monomorphism glue uniquely to a global
module section. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry TopCat TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeModuleMap_restrict {X : Scheme.{u}} {M N : X.Modules}
    (a : M ⟶ N) {U V : X.Opens} (i : V ⟶ U) (s : Γ(M, U)) :
    a.app V (M.presheaf.map i.op s) = N.presheaf.map i.op (a.app U s) := by
  simpa only [AddCommGrpCat.comp_apply, Scheme.Modules.mapPresheaf_app] using
    (ConcreteCategory.congr_hom (a.mapPresheaf.naturality i.op) s)

theorem nativeModuleSection_of_local_lifts {X : Scheme.{u}} {M N : X.Modules}
    (a : M ⟶ N) (ha : ∀ U : X.Opens, Function.Injective (a.app U))
    {ι : Type u} (U : ι → X.Opens) (hcover : ∀ x : X, ∃ i, x ∈ U i)
    (p : Γ(N, ⊤)) (s : ∀ i, Γ(M, U i))
    (hs : ∀ i, a.app (U i) (s i) = N.presheaf.map (homOfLE le_top).op p) :
    ∃! t : Γ(M, ⊤), a.app ⊤ t = p := by
  have hc : Presheaf.IsCompatible M.presheaf U s := by
    intro i j
    apply ha (U i ⊓ U j)
    rw [nativeModuleMap_restrict, nativeModuleMap_restrict, hs i, hs j]
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← N.presheaf.map_comp, ← N.presheaf.map_comp]
    rfl
  have htop : (⊤ : X.Opens) ≤ iSup U := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨M.presheaf, Scheme.Modules.isSheaf M⟩ : TopCat.Sheaf Ab X)
    U ⊤ (fun _ => homOfLE le_top) htop s hc
  have hat : a.app ⊤ t = p := by
    apply (Scheme.Modules.isSheaf N).section_ext
    intro x hx
    obtain ⟨i, hi⟩ := hcover x
    refine ⟨U i, le_top, hi, ?_⟩
    exact (nativeModuleMap_restrict a (homOfLE le_top) t).symm.trans
      ((congrArg (a.app (U i)) (ht i)).trans (hs i))
  exact ⟨t, hat, fun z hz => ha ⊤ (hz.trans hat.symm)⟩

end Ladic
