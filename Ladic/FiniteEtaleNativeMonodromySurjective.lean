/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleGeometricPointProduct
public import Ladic.FiniteEtaleConnectedFramePatch
public import Ladic.NativeFiniteEtaleConnectedComponentLift
public import Ladic.TorsorFiberMonodromy
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sets

/-! Connected Noetherian finite étale covers have transitive
fundamental-group fibres. Finite naturality is proved by frame covers;
compactness yields a whole-category natural automorphism. For a regular
torsor fibre this proves monodromy surjectivity. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (ξ : Spec (.of Ω) ⟶ X) (Y : FiniteEtaleOver X)
  [ConnectedSpace Y.left] [IsNoetherian Y.left]

/-- The required finite naturality permutations come from connected
components of simultaneous original geometric-point products. -/
theorem finiteEtaleConnected_nativeFiniteFrame_exists
    (p q : (finiteEtaleGeometricFiber ξ).obj Y)
    (ns : Finset (FiberNaturalityConstraint (finiteEtaleGeometricFiber ξ))) :
    ∃ a : ∀ V, Aut ((finiteEtaleGeometricFiber ξ).obj V),
      (a Y).hom p = q ∧
        ∀ n ∈ ns, (a n.1.right).hom ((finiteEtaleGeometricFiber ξ).map n.1.hom n.2) =
          (finiteEtaleGeometricFiber ξ).map n.1.hom ((a n.1.left).hom n.2) := by
  classical
  let S : Finset (FiniteEtaleOver X) :=
    insert Y (ns.image (fun n => n.1.left) ∪ ns.image (fun n => n.1.right))
  have hY : Y ∈ S := Finset.mem_insert_self _ _
  have hends : ∀ n ∈ ns, n.1.left ∈ S ∧ n.1.right ∈ S := by
    intro n hn
    constructor
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨n, hn, rfl⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨n, hn, rfl⟩))
  let I := FiniteEtaleFrameIndex ξ S
  letI : Fintype {V : FiniteEtaleOver X // V ∈ S} := Finset.fintypeCoeSort S
  letI : Fintype I := Fintype.ofFinite I
  let V (i : I) : FiniteEtaleOver X := i.1.val
  let r (i : I) : (finiteEtaleGeometricFiber ξ).obj (V i) := i.2
  obtain ⟨Z, h, hhFinite, hhEtale, z, hz, π, hπ, hzπ⟩ :=
    finiteEtaleGeometricPointProduct_exists ξ Y p V r (Finset.univ : Finset I)
  letI : IsFinite h := hhFinite
  letI : Etale h := hhEtale
  letI : IsNoetherian Z := finiteCoverSource_isNoetherian h
  obtain ⟨C, i, hC, hiFinite, hiEtale, hikFinite, hikEtale, hikSurj,
    ⟨zC, hzC⟩, hlift⟩ := nativeFiniteEtale_connectedComponent_geometricLift h z
  letI : ConnectedSpace C := hC
  obtain ⟨w, hw⟩ := hlift q.val
  let τ (j : I) : C ⟶ (V j).left := i ≫ π j (Finset.mem_univ j)
  have hτ (j : I) : τ j ≫ (V j).hom = (i ≫ h) ≫ Y.hom := by
    calc
      (i ≫ π j _) ≫ (V j).hom = i ≫ (π j _ ≫ (V j).hom) := Category.assoc _ _ _
      _ = i ≫ (h ≫ Y.hom) := congrArg (fun f => i ≫ f) (hπ j _)
      _ = (i ≫ h) ≫ Y.hom := (Category.assoc _ _ _).symm
  have hzτ (j : I) : zC ≫ τ j = (r j).val := by
    calc
      zC ≫ (i ≫ π j _) = (zC ≫ i) ≫ π j _ := (Category.assoc _ _ _).symm
      _ = z ≫ π j _ := congrArg (fun f => f ≫ π j _) hzC
      _ = (r j).val := hzπ j _
  have hzCh : zC ≫ (i ≫ h) = p.val := by
    calc
      zC ≫ (i ≫ h) = (zC ≫ i) ≫ h := (Category.assoc _ _ _).symm
      _ = z ≫ h := congrArg (fun f => f ≫ h) hzC
      _ = p.val := hz
  exact finiteEtaleConnectedFrame_patch ξ Y p q ns S hY hends C (i ≫ h)
    zC w hzCh hw τ hτ hzτ

/-- Fibre automorphisms act transitively on the geometric fibre of every
connected Noetherian finite étale cover. -/
theorem finiteEtaleConnected_nativeFiber_transitive
    (p q : (finiteEtaleGeometricFiber ξ).obj Y) :
    ∃ α : FiniteEtaleFundamentalGroup ξ, α.hom.app Y p = q :=
  fiberFunctorAutomorphism_exists_of_finiteFrames (finiteEtaleGeometricFiber ξ) Y p q
    (finiteEtaleConnected_nativeFiniteFrame_exists ξ Y p q)

/-- A regular torsor fibre over a connected Noetherian cover has
surjective monodromy. -/
theorem finiteEtaleConnected_nativeTorsorMonodromy_surjective
    {G : Type u} [Group G] (a : G →* Aut Y)
    (p : (finiteEtaleGeometricFiber ξ).obj Y)
    (ht : Function.Bijective (fun g : G => (finiteEtaleGeometricFiber ξ).map (a g).hom p)) :
    Function.Surjective (torsorFiberMonodromy (finiteEtaleGeometricFiber ξ) Y a p ht) := by
  intro g
  let e := torsorFiberEquiv (finiteEtaleGeometricFiber ξ) Y a p ht
  obtain ⟨α, hα⟩ := finiteEtaleConnected_nativeFiber_transitive ξ Y p (e g⁻¹)
  refine ⟨α, ?_⟩
  change (e.symm (α.hom.app Y p))⁻¹ = g
  rw [hα, e.symm_apply_apply, inv_inv]

end Ladic
