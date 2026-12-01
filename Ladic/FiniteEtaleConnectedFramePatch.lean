/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteFiberNaturalityCompactness
public import Ladic.FiniteEtaleConnectedCoverRigidity
public import Ladic.FiniteEtaleFiberFiniteness

/-! A connected geometric frame supplies a finite patch of permutations
of the original fibre functor. Naturality and distinctness are
consequences of the open-and-closed relative diagonal. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (ξ : Spec (.of Ω) ⟶ X)

abbrev FiniteEtaleFrameIndex (S : Finset (FiniteEtaleOver X)) :=
  Σ Z : {Z : FiniteEtaleOver X // Z ∈ S}, (finiteEtaleGeometricFiber ξ).obj Z.val

/-- Transport an entire finite frame between two points of a connected
cover. This proves all finite naturality equations, rather than assuming
that a permutation is already natural. -/
theorem finiteEtaleConnectedFrame_patch
    (Y : FiniteEtaleOver X) (p q : (finiteEtaleGeometricFiber ξ).obj Y)
    (ns : Finset (FiberNaturalityConstraint (finiteEtaleGeometricFiber ξ)))
    (S : Finset (FiniteEtaleOver X)) (hY : Y ∈ S)
    (hends : ∀ n ∈ ns, n.1.left ∈ S ∧ n.1.right ∈ S)
    (C : Scheme.{u}) [ConnectedSpace C] (h : C ⟶ Y.left)
    (z w : Spec (.of Ω) ⟶ C) (hz : z ≫ h = p.val) (hw : w ≫ h = q.val)
    (π : ∀ i : FiniteEtaleFrameIndex ξ S, C ⟶ i.1.val.left)
    (hπ : ∀ i, π i ≫ i.1.val.hom = h ≫ Y.hom)
    (hzπ : ∀ i, z ≫ π i = i.2.val) :
    ∃ a : ∀ V, Aut ((finiteEtaleGeometricFiber ξ).obj V),
      (a Y).hom p = q ∧
        ∀ n ∈ ns, (a n.1.right).hom ((finiteEtaleGeometricFiber ξ).map n.1.hom n.2) =
          (finiteEtaleGeometricFiber ξ).map n.1.hom ((a n.1.left).hom n.2) := by
  classical
  let F := finiteEtaleGeometricFiber ξ
  let b (V : FiniteEtaleOver X) (hV : V ∈ S) (x : F.obj V) : F.obj V :=
    ⟨w ≫ π ⟨⟨V, hV⟩, x⟩, by
      rw [Category.assoc, hπ, ← Category.assoc, hw, q.property]⟩
  have hb (V : FiniteEtaleOver X) (hV : V ∈ S) : Function.Injective (b V hV) := by
    intro x y he
    have hew : w ≫ π ⟨⟨V, hV⟩, x⟩ = w ≫ π ⟨⟨V, hV⟩, y⟩ :=
      congrArg Subtype.val he
    have heπ : π ⟨⟨V, hV⟩, x⟩ = π ⟨⟨V, hV⟩, y⟩ :=
      finiteEtaleConnected_hom_eq_of_geometricPoint_eq V _ _
        ((hπ _).trans (hπ _).symm) w hew
    apply Subtype.ext
    exact (hzπ _).symm.trans ((congrArg (fun f => z ≫ f) heπ).trans (hzπ _))
  have hpq : b Y hY p = q := by
    have heπ : π ⟨⟨Y, hY⟩, p⟩ = h :=
      finiteEtaleConnected_hom_eq_of_geometricPoint_eq Y _ _ (hπ _) z
        ((hzπ _).trans hz.symm)
    apply Subtype.ext
    exact (congrArg (fun f => w ≫ f) heπ).trans hw
  have hn (n : FiberNaturalityConstraint F) (hn : n ∈ ns) :
      b n.1.right (hends n hn).2 (F.map n.1.hom n.2) =
        F.map n.1.hom (b n.1.left (hends n hn).1 n.2) := by
    let i : FiniteEtaleFrameIndex ξ S :=
      ⟨⟨n.1.left, (hends n hn).1⟩, n.2⟩
    let j : FiniteEtaleFrameIndex ξ S :=
      ⟨⟨n.1.right, (hends n hn).2⟩, F.map n.1.hom n.2⟩
    have hbase : π j ≫ n.1.right.hom = (π i ≫ n.1.hom.hom.left) ≫ n.1.right.hom := by
      rw [hπ, Category.assoc, MorphismProperty.Over.w, hπ]
    have hez : z ≫ π j = z ≫ (π i ≫ n.1.hom.hom.left) := by
      rw [← Category.assoc, hzπ, hzπ]
      rfl
    have heπ : π j = π i ≫ n.1.hom.hom.left :=
      finiteEtaleConnected_hom_eq_of_geometricPoint_eq n.1.right _ _ hbase z hez
    apply Subtype.ext
    change w ≫ π j = (w ≫ π i) ≫ n.1.hom.hom.left
    exact (congrArg (fun f => w ≫ f) heπ).trans
      (Category.assoc w (π i) n.1.hom.hom.left).symm
  exact finiteFiberFrames_patch F Y p q ns S hY hends b hb hpq hn

end Ladic
