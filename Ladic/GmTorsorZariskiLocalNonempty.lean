/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineGmTorsorZariskiSections
public import Ladic.GmTorsorZariskiOpenGeometry
public import Ladic.SchemeRankOneLocalGluing

/-! Structural multiplicative torsors are Zariski locally nonempty on
arbitrary schemes. The proof uses the constructed affine algebraization. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Transport a section on an open of a restricted torsor to the image
open in the original scheme. -/
def proetaleTorsorImageOpenPoint {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X)) (V : Y.Opens)
    (p : (proetaleTorsorRestriction j P).carrier.obj.obj (op (ProEt.mk V.ι))) :
    P.carrier.obj.obj (op (ProEt.mk (j ''ᵁ V).ι)) :=
  P.carrier.obj.map (openImmersionProetaleImageIso j V).inv.op p

/-- A finite principal cover on the canonical spectrum gives a Zariski
cover with torsor points on any affine scheme. -/
theorem affineSchemeGmTorsor_exists_open_sections (X : Scheme.{u}) [IsAffine X]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X)) :
    ∃ (I : Type u) (U : I → X.Opens), IsOpenCover U ∧
      ∀ i, Nonempty (P.carrier.obj.obj (op (ProEt.mk (U i).ι))) := by
  classical
  let j := X.isoSpec.inv
  let Q := proetaleTorsorRestriction j P
  obtain ⟨s, hs, hp⟩ := affineGmTorsor_exists_principal_sections Γ(X, ⊤) Q
  let I : Type u := { f : Γ(X, ⊤) // f ∈ s }
  let V : I → (Spec (.of Γ(X, ⊤))).Opens := fun i => PrimeSpectrum.basicOpen i.val
  have hV : (⨆ i, V i) = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr
    have h : Set.range (fun i : I => i.val) = (s : Set Γ(X, ⊤)) := by
      ext f
      constructor
      · rintro ⟨i, rfl⟩
        exact i.property
      · intro hf
        exact ⟨⟨f, hf⟩, rfl⟩
    rw [h]
    exact hs
  refine ⟨I, fun i => j ''ᵁ V i, ?_, ?_⟩
  · change (⨆ i, j ''ᵁ V i) = ⊤
    exact (j.image_iSup V).symm.trans
      ((congrArg (fun W => j ''ᵁ W) hV).trans
        (j.image_top_eq_opensRange.trans j.opensRange_of_isIso))
  · intro i
    exact (hp i.val i.property).map (proetaleTorsorImageOpenPoint j P (V i))

/-- Every structural Gm torsor has sections on a Zariski open cover.
There is no quasi-compactness or finite-cover hypothesis. -/
theorem gmTorsor_exists_zariski_open_sections (X : Scheme.{u})
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X)) :
    ∃ (I : Type u) (U : I → X.Opens), IsOpenCover U ∧
      ∀ i, Nonempty (P.carrier.obj.obj (op (ProEt.mk (U i).ι))) := by
  classical
  have hlocal (V : X.affineOpens) :
      ∃ (I : Type u) (U : I → (Scheme.Opens.toScheme (X := X) V.1).Opens),
        IsOpenCover U ∧
        ∀ i, Nonempty ((proetaleTorsorRestriction (Scheme.Opens.ι (X := X) V.1) P).carrier.obj.obj
          (op (ProEt.mk (U i).ι))) := by
    letI : IsAffine (Scheme.Opens.toScheme (X := X) V.1) := V.property
    exact affineSchemeGmTorsor_exists_open_sections (Scheme.Opens.toScheme (X := X) V.1)
      (proetaleTorsorRestriction (Scheme.Opens.ι (X := X) V.1) P)
  choose I U hU hp using hlocal
  refine ⟨Σ V : X.affineOpens, I V,
    fun i => (Scheme.Opens.ι (X := X) i.1.1) ''ᵁ U i.1 i.2, ?_, ?_⟩
  · exact schemeNestedOpenCover (fun V : X.affineOpens => V.1)
      (iSup_affineOpens_eq_top X) U hU
  · intro i
    exact (hp i.1 i.2).map
      (proetaleTorsorImageOpenPoint (Scheme.Opens.ι (X := X) i.1.1) P (U i.1 i.2))

end Ladic
