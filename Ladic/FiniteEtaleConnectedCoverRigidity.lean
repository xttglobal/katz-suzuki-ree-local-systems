/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleGeometricFiber
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.Topology.Connected.Clopen

/-! On a connected source, two maps to the same finite étale cover coincide
if they coincide at one geometric point. The relative equalizer is the
pullback of the open-and-closed diagonal. This gives the equality and
distinctness equations needed on a connected finite frame cover. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X W : Scheme.{u}} [ConnectedSpace W] (Y : FiniteEtaleOver X)
  (f g : W ⟶ Y.left) (hfg : f ≫ Y.hom = g ≫ Y.hom)
  {Ω : Type u} [Field Ω] (q : Spec (.of Ω) ⟶ W)

include hfg in
/-- One geometric equality forces equality of the entire two cover
morphisms on the connected source. -/
theorem finiteEtaleConnected_hom_eq_of_geometricPoint_eq
    (hq : q ≫ f = q ≫ g) : f = g := by
  letI : IsFinite Y.hom := Y.prop.1
  letI : Etale Y.hom := Y.prop.2
  let b : W ⟶ pullback Y.hom Y.hom := pullback.lift f g hfg
  let d : Y.left ⟶ pullback Y.hom Y.hom := pullback.diagonal Y.hom
  let e : pullback b d ⟶ W := pullback.fst b d
  letI : IsOpenImmersion d := inferInstance
  letI : IsClosedImmersion d := inferInstance
  letI : IsOpenImmersion e := inferInstance
  letI : IsClosedImmersion e := inferInstance
  have hqd : q ≫ b = (q ≫ f) ≫ d := by
    apply pullback.hom_ext
    · simp only [b, d, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
    · simp only [b, d, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id]
      exact hq.symm
  let z : Spec (.of Ω) ⟶ pullback b d := pullback.lift q (q ≫ f) hqd
  have hz : z ≫ e = q := pullback.lift_fst _ _ _
  have hnonempty : (Set.range e).Nonempty :=
    ⟨e (z (IsLocalRing.closedPoint Ω)), Set.mem_range_self _⟩
  have hclopen : IsClopen (Set.range e) :=
    ⟨e.isClosedEmbedding.isClosed_range, e.isOpenEmbedding.isOpen_range⟩
  have hsurj : Function.Surjective e := Set.range_eq_univ.mp (hclopen.eq_univ hnonempty)
  letI : Surjective e := ⟨hsurj⟩
  letI : IsIso e := (isIso_iff_isOpenImmersion_and_surjective e).mpr
    ⟨inferInstance, inferInstance⟩
  apply (cancel_epi e).mp
  have hc := pullback.condition (f := b) (g := d)
  have hfst := congrArg (fun k => k ≫ pullback.fst Y.hom Y.hom) hc
  have hsnd := congrArg (fun k => k ≫ pullback.snd Y.hom Y.hom) hc
  have hf : e ≫ f = pullback.snd b d := by
    simpa only [e, b, d, Category.assoc, pullback.lift_fst, pullback.diagonal_fst,
      Category.comp_id] using hfst
  have hg : e ≫ g = pullback.snd b d := by
    simpa only [e, b, d, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
      Category.comp_id] using hsnd
  exact hf.trans hg.symm

include hfg in
/-- A distinct pair of frame projections stays distinct at every
geometric point of the connected component. -/
theorem finiteEtaleConnected_geometricPoint_ne_of_hom_ne
    (h : f ≠ g) : q ≫ f ≠ q ≫ g := by
  intro he
  exact h (finiteEtaleConnected_hom_eq_of_geometricPoint_eq Y f g hfg q he)

end Ladic
