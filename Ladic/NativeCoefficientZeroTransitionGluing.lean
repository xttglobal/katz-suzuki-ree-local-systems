/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AbelianTorsorCoefficientHom
import Ladic.AbelianTorsorDifference
import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-! Zero images of torsor transition differences glue target sections. The
resulting vanishing is in the H1. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w t
variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]
  {J : GrothendieckTopology C} {F G : Sheaf J Ab.{w}}
  (φ : F ⟶ G) (P : AbelianSheafTorsor F) (Q : AbelianSheafTorsor G)
  (k : AbelianSheafTorsor.CoefficientHom φ P Q)
  {I : Type t} (U : I → C) (s : ∀ i, P.carrier.obj.obj (op (U i)))
  (hzero : ∀ i j, φ.hom.app (op (U i ⨯ U j))
    (P.difference (P.carrier.obj.map (prod.fst : U i ⨯ U j ⟶ U i).op (s i))
      (P.carrier.obj.map (prod.snd : U i ⨯ U j ⟶ U j).op (s j))) = 0)

include hzero

theorem nativeCoefficientTorsorImages_compatible :
    Presheaf.FamilyOfElementsOnObjects.IsCompatible
      (F := Q.carrier.obj) (Y := U) (fun i => k.hom.hom.app _ (s i)) := by
  intro Z i j f g
  let a := P.carrier.obj.map (prod.fst : U i ⨯ U j ⟶ U i).op (s i)
  let b := P.carrier.obj.map (prod.snd : U i ⨯ U j ⟶ U j).op (s j)
  have he : k.hom.hom.app (op (U i ⨯ U j)) a =
      k.hom.hom.app (op (U i ⨯ U j)) b := by
    calc
      _ = Q.act 0 (k.hom.hom.app _ a) := (Q.zero_act _).symm
      _ = Q.act (φ.hom.app _ (P.difference a b)) (k.hom.hom.app _ a) :=
        congrArg (fun d => Q.act d (k.hom.hom.app _ a)) (hzero i j).symm
      _ = k.hom.hom.app _ (P.act (P.difference a b) a) :=
        (k.equivariant (P.difference a b) a).symm
      _ = _ := congrArg (k.hom.hom.app _) (P.difference_act a b)
  have hn₁ := ConcreteCategory.congr_hom
    (k.hom.hom.naturality (prod.fst : U i ⨯ U j ⟶ U i).op) (s i)
  have hn₂ := ConcreteCategory.congr_hom
    (k.hom.hom.naturality (prod.snd : U i ⨯ U j ⟶ U j).op) (s j)
  have hp : Q.carrier.obj.map (prod.fst : U i ⨯ U j ⟶ U i).op
        (k.hom.hom.app _ (s i)) =
      Q.carrier.obj.map (prod.snd : U i ⨯ U j ⟶ U j).op
        (k.hom.hom.app _ (s j)) := hn₁.symm.trans (he.trans hn₂)
  have h := congrArg (Q.carrier.obj.map (prod.lift f g).op) hp
  simpa only [← Functor.map_comp_apply, ← op_comp, prod.lift_fst, prod.lift_snd] using h

theorem nativeCoefficientTorsorImages_exists_compatible_section
    (hU : J.CoversTop U) :
    ∃ r : ∀ V : Cᵒᵖ, Q.carrier.obj.obj V,
      (∀ {V W : Cᵒᵖ} (f : V ⟶ W), Q.carrier.obj.map f (r V) = r W) ∧
        ∀ i, r (op (U i)) = k.hom.hom.app _ (s i) := by
  obtain ⟨r, hr, _⟩ :=
    (nativeCoefficientTorsorImages_compatible φ P Q k U s hzero).existsUnique_section
      hU Q.carrier.property
  exact ⟨r.1, r.2, hr⟩

end Ladic
