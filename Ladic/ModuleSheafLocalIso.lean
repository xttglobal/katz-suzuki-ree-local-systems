/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Sites.LocalProperties

/-! A morphism of module sheaves is an isomorphism when its section maps
are bijective over a covering family. The singleton version applies to a
chosen trivializing cover of a terminal object, without asking for global
bijectivity or choosing global inverses. -/

@[expose] public noncomputable section
universe u v w z
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J RingCat.{w}}

/-- Local bijectivity on every object over a covering family detects an
isomorphism of module sheaves. The underlying sheaf theorem constructs the
inverse by sheaf amalgamation. -/
theorem moduleSheaf_isIso_of_coversTop
    {I : Type*} {V : I → C} (hV : J.CoversTop V)
    {F G : SheafOfModules.{z} O} (φ : F ⟶ G)
    (hφ : ∀ (i : I) (W : C) (_ : W ⟶ V i),
      Function.Bijective (φ.val.app (op W))) : IsIso φ := by
  let α := (SheafOfModules.toSheaf O).map φ
  haveI : IsIso α := by
    apply Sheaf.isIso_of_coversTop hV
    intro i
    rw [← ObjectProperty.isIso_hom_iff, NatTrans.isIso_iff_isIso_app]
    intro W
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact hφ i W.unop.left W.unop.hom
  exact isIso_of_reflects_iso φ (SheafOfModules.toSheaf O)

/-- A covering singleton into a terminal object covers every object in the
sense used by the sheaf-local isomorphism theorem. -/
theorem coversTop_of_singleton_terminal
    {T V : C} (hT : IsTerminal T) (q : V ⟶ T)
    (hq : Sieve.generate (Presieve.singleton q) ∈ J T) :
    J.CoversTop (fun _ : Unit => V) := by
  apply (J.coversTop_iff_of_isTerminal T hT (fun _ : Unit => V)).mpr
  apply J.superset_covering _ hq
  rw [Sieve.generate_le_iff]
  intro W f hf
  cases hf
  exact ⟨(), ⟨𝟙 V⟩⟩

/-- It suffices to check a module-sheaf morphism on objects mapping to one
covering object of the terminal object. -/
theorem moduleSheaf_isIso_of_singleton_cover
    {T V : C} (hT : IsTerminal T) (q : V ⟶ T)
    (hq : Sieve.generate (Presieve.singleton q) ∈ J T)
    {F G : SheafOfModules.{z} O} (φ : F ⟶ G)
    (hφ : ∀ (W : C) (_ : W ⟶ V),
      Function.Bijective (φ.val.app (op W))) : IsIso φ :=
  moduleSheaf_isIso_of_coversTop
    (coversTop_of_singleton_terminal hT q hq) φ (fun _ W f => hφ W f)

end Ladic
