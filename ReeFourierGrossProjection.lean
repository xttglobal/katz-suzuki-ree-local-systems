/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossStalk

/-! The two projections from the Cartesian local product back to the
original two relative torsors. -/

noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {F K : Type} [Field F] [CharP F 3] [Field K] [CharP K 3] [Algebra F K]
variable (n : ℕ) (s : Kˣ)

abbrev totalQ (F : Type) [Field F] [CharP F 3] (n : ℕ) :=
  quadraticKummerProetaleObject (quadraticParameter (F := F) n)

abbrev totalY (F : Type) [Field F] [CharP F 3] (n : ℕ) :=
  primeASProetaleObject 3 (cubicParameter (F := F) n)

abbrev localQCover (s : Kˣ) := quadraticKummerProetaleObject (localQ s)
abbrev localYCover (n : ℕ) (s : Kˣ) := primeASProetaleObject 3 (localAS n s)

theorem localProductToTotal_fst :
    localProductToTotal (F := F) n s ≫ (prod.fst : totalQ F n ⨯ totalY F n ⟶ totalQ F n).left =
    (prod.fst : localQCover s ⨯ localYCover n s ⟶ localQCover s).left ≫
      (localQuadraticFibreIso (F := F) n s).hom.left ≫
        pullback.fst (totalQ F n).hom (integrationMorphism (F := F) n s) := by
  let f := integrationMorphism (F := F) n s
  let B := proetaleBaseChange f
  let Q := totalQ F n
  let Y := totalY F n
  let q₀ := localQuadraticFibreIso (F := F) n s
  let y₀ := localCubicFibreIso (F := F) n s
  let i := (localProductFibreIso (F := F) n s).hom
  let π := (prod.fst : Q ⨯ Y ⟶ Q)
  have h₁ : i ≫ B.map π = prod.fst ≫ q₀.hom := by
    change (prod.map q₀.hom y₀.hom ≫ inv (prodComparison B Q Y)) ≫ B.map π = _
    rw [Category.assoc, inv_prodComparison_map_fst, prod.map_fst]
  have h₂ : (B.map π).left ≫ pullback.fst Q.hom f =
      pullback.fst (Q ⨯ Y).hom f ≫ π.left :=
    (proetaleBaseChangeProjection f).naturality π
  have h₃ := congrArg (fun g => g.left) h₁
  change (i.left ≫ pullback.fst (Q ⨯ Y).hom f) ≫ π.left = _
  rw [Category.assoc, ← h₂, ← Category.assoc]
  exact congrArg (· ≫ pullback.fst Q.hom f) h₃ |>.trans (Category.assoc _ _ _)

theorem localProductToTotal_snd :
    localProductToTotal (F := F) n s ≫ (prod.snd : totalQ F n ⨯ totalY F n ⟶ totalY F n).left =
    (prod.snd : localQCover s ⨯ localYCover n s ⟶ localYCover n s).left ≫
      (localCubicFibreIso (F := F) n s).hom.left ≫
        pullback.fst (totalY F n).hom (integrationMorphism (F := F) n s) := by
  let f := integrationMorphism (F := F) n s
  let B := proetaleBaseChange f
  let Q := totalQ F n
  let Y := totalY F n
  let q₀ := localQuadraticFibreIso (F := F) n s
  let y₀ := localCubicFibreIso (F := F) n s
  let i := (localProductFibreIso (F := F) n s).hom
  let π := (prod.snd : Q ⨯ Y ⟶ Y)
  have h₁ : i ≫ B.map π = prod.snd ≫ y₀.hom := by
    change (prod.map q₀.hom y₀.hom ≫ inv (prodComparison B Q Y)) ≫ B.map π = _
    rw [Category.assoc, inv_prodComparison_map_snd, prod.map_snd]
  have h₂ : (B.map π).left ≫ pullback.fst Y.hom f =
      pullback.fst (Q ⨯ Y).hom f ≫ π.left :=
    (proetaleBaseChangeProjection f).naturality π
  have h₃ := congrArg (fun g => g.left) h₁
  change (i.left ≫ pullback.fst (Q ⨯ Y).hom f) ≫ π.left = _
  rw [Category.assoc, ← h₂, ← Category.assoc]
  exact congrArg (· ≫ pullback.fst Y.hom f) h₃ |>.trans (Category.assoc _ _ _)

end Ree.FourierGrossStalk
