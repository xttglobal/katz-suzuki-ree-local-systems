/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AbelianSheafHomDescent
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology

/-! Forgetting an abelian group preserves sheafification by preserving
local sections and local equality. Hence the constant abelian
coefficient sheaf has the same constant underlying set sheaf. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
set_option backward.isDefEq.respectTransparency false

def abForgetSetPreservesSheafification {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C)
    [J.WEqualsLocallyBijective Ab.{w}]
    [J.WEqualsLocallyBijective (Type w)] :
    J.PreservesSheafification (forget Ab.{w}) where
  le P Q f hf := by
    change J.W (Functor.whiskerRight f (forget Ab.{w}))
    obtain ⟨hi, hs⟩ := (J.W_iff_isLocallyBijective f).mp hf
    letI := hi
    letI := hs
    letI : Presheaf.IsLocallyInjective J
        (Functor.whiskerRight f (forget Ab.{w})) := {
      equalizerSieve_mem x y h := Presheaf.equalizerSieve_mem J f x y h }
    letI : Presheaf.IsLocallySurjective J
        (Functor.whiskerRight f (forget Ab.{w})) := {
      imageSieve_mem s := Presheaf.imageSieve_mem J f s }
    exact J.W_of_isLocallyBijective _

theorem constantAbelianSheaf_underlying_isConstant (X : Scheme.{u})
    (G : Ab.{u+1}) :
    Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj
        ((constantSheaf (ProEt.topology X) Ab.{u+1}).obj G)) := by
  letI : (ProEt.topology X).PreservesSheafification (forget Ab.{u+1}) :=
    abForgetSetPreservesSheafification (ProEt.topology X)
  letI : Sheaf.IsConstant (ProEt.topology X)
      ((constantSheaf (ProEt.topology X) Ab.{u+1}).obj G) :=
    ⟨G, ⟨Iso.refl _⟩⟩
  exact inferInstance

end Ladic
