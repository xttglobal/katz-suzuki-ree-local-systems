/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.StructuralAdditiveSheaf
public import Ladic.AbelianSheafTorsor

/-! An additive torsor on an affine Zariski site has local sections on a
finite principal cover whose defining functions generate the unit ideal. -/

@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u}) [IsAffine X]
  {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{v}}
  (P : AbelianSheafTorsor F)

theorem affineTorsor_exists_finite_principal_sections :
    ∃ (I : Type u) (_ : Fintype I) (f : I → Γ(X, ⊤)),
      (⨆ i, X.basicOpen (f i)) = ⊤ ∧ Ideal.span (Set.range f) = ⊤ ∧
        ∀ i, Nonempty (P.carrier.obj.obj (op (X.basicOpen (f i)))) := by
  classical
  have hlocal (x : X) : ∃ r : Γ(X, ⊤),
      x ∈ X.basicOpen r ∧ Nonempty (P.carrier.obj.obj (op (X.basicOpen r))) := by
    obtain ⟨U, i, ⟨p⟩, hx⟩ := (P.locally_nonempty ⊤) x (by trivial)
    obtain ⟨V, ⟨W, ⟨r, rfl⟩, rfl⟩, hxr, hrU⟩ :=
      (isBasis_basicOpen X).exists_subset_of_mem_open hx U.isOpen
    exact ⟨r, hxr, ⟨P.carrier.obj.map (homOfLE hrU).op p⟩⟩
  choose f hf hp using hlocal
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (X.basicOpen (f x) : Set X))
    (fun x => (X.basicOpen (f x)).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hf x⟩)
  let g : t → Γ(X, ⊤) := fun i => f i.val
  have hc : (⨆ i, X.basicOpen (g i)) = ⊤ := by
    apply top_le_iff.mp
    intro x _
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact (le_iSup (fun j : t => X.basicOpen (g j)) ⟨i, hi⟩) hxi
  have hs : Ideal.span (Set.range g) = ⊤ := by
    apply (isAffineOpen_top X).iSup_basicOpen_eq_self_iff.mp
    have hrange : (⨆ r : Set.range g, X.basicOpen r.val) =
        ⨆ i, X.basicOpen (g i) := by
      apply le_antisymm
      · apply iSup_le
        intro r
        obtain ⟨i, hi⟩ := r.property
        exact le_iSup_of_le i (by rw [hi])
      · exact iSup_le fun i => le_iSup_of_le ⟨g i, ⟨i, rfl⟩⟩ le_rfl
    exact hrange.trans hc
  exact ⟨t, inferInstance, g, hc, hs, fun i => hp i.val⟩

end Ladic
