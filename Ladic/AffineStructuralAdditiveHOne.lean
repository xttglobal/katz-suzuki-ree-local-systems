/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineTorsorPrincipalCover
public import Ladic.AdditiveTorsorCechCocycle
public import Ladic.AffineAdditiveCechCoboundary
public import Ladic.SheafHOneTorsorVanishing

/-! Affine Zariski H¹(O) vanishing. Local sections of an arbitrary additive
structural torsor yield a finite principal-open cocycle; the proved affine
coboundary calculation corrects these sections so that they glue.
Faithfulness of the Ext-to-torsor construction then gives H¹=0. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u}) [IsAffine X]

/-- Every torsor for the additive structure sheaf of an affine scheme
has a global section. -/
theorem affine_structuralAdditiveTorsor_nonempty
    (P : AbelianSheafTorsor (structuralAdditiveSheaf X)) :
    Nonempty (P.carrier.obj.obj (op (⊤ : X.Opens))) := by
  classical
  obtain ⟨I, hI, f, hfcover, hfspan, hp⟩ :=
    affineTorsor_exists_finite_principal_sections X P
  letI : Fintype I := hI
  let U : I → X.Opens := fun i => X.basicOpen (f i)
  let p : ∀ i, P.carrier.obj.obj (op (U i)) := fun i => (hp i).some
  let c : ∀ i j, Γ(X, U i ⊓ U j) :=
    fun i j => additiveTorsorCechDifference.{u,0} P U p i j
  have hc (i j k : I) :
      AffineAdditiveCech.res (inf_le_left : (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U j) (c i j) +
        AffineAdditiveCech.res
          (inf_le_inf (inf_le_right : U i ⊓ U j ≤ U j) le_rfl) (c j k) =
        AffineAdditiveCech.res
          (inf_le_inf (inf_le_left : U i ⊓ U j ≤ U i) le_rfl) (c i k) :=
    additiveTorsorCechDifference_cocycle.{u,0} P U p i j k ((U i ⊓ U j) ⊓ U k)
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right
  obtain ⟨a, ha⟩ := AffineAdditiveCech.coboundary f hfspan c hc
  exact additiveTorsor_globalSection_of_coboundary.{u,0}
    (structuralAdditiveSheaf X) P U hfcover p a ha

/-- The first sheaf cohomology group of the structural additive sheaf on
an affine scheme is zero. -/
theorem affine_structureSheaf_HOne_subsingleton :
    Subsingleton (Sheaf.H.{u,u} (structuralAdditiveSheaf X) 1) := by
  let hT : IsTerminal (⊤ : X.Opens) :=
    IsTerminal.ofUniqueHom (fun U => homOfLE le_top)
      (fun U f => Subsingleton.elim _ _)
  exact sheafHOne_subsingleton_of_torsor_sections
    (structuralAdditiveSheaf X) hT (affine_structuralAdditiveTorsor_nonempty X)

theorem affine_structureSheaf_HOne_eq_zero
    (x : Sheaf.H.{u,u} (structuralAdditiveSheaf X) 1) : x = 0 := by
  letI := affine_structureSheaf_HOne_subsingleton X
  exact Subsingleton.elim _ _

end Ladic
