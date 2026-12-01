/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SplitCoverPresheaf
public import Ladic.IndEtaleProductSections
public import Ladic.IndEtaleHenselization
public import Mathlib.CategoryTheory.Adjunction.Limits

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable def indEtaleAlgebraPiFan_isLimit (R : Type u) [CommRing R]
    {K : Type u} [Finite K] (B : K → IndEtaleAlgebra R) :
    IsLimit (Fan.mk (indEtaleAlgebraPi R B) (indEtaleAlgebraPiProj R B)) := by
  refine Fan.IsLimit.mk _ (fun s => indEtaleAlgebraPiMap R (fun k => s.proj k))
    (fun _ _ => rfl) ?_
  intro s m hm
  apply ObjectProperty.hom_ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  funext k
  exact DFunLike.congr_fun (congrArg (fun f => f.hom.hom) (hm k)) x

/-- Henselization preserves the finite algebra product, with its
specified projections, because it is the constructed right adjoint. -/
noncomputable def indEtaleHenselizationProductIso (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    {K : Type u} [Finite K] (B : K → IndEtaleAlgebra S) :
    (indEtaleHenselization R S).obj (indEtaleAlgebraPi S B) ≅
      indEtaleAlgebraPi R (fun k => (indEtaleHenselization R S).obj (B k)) := by
  let H := indEtaleHenselization R S
  letI : H.IsRightAdjoint := (indEtaleHenselizationAdjunction R S).isRightAdjoint
  let c := Fan.mk (indEtaleAlgebraPi S B) (indEtaleAlgebraPiProj S B)
  let hc := (Fan.isLimitMapConeEquiv H B c)
    (isLimitOfPreserves H (indEtaleAlgebraPiFan_isLimit S B))
  exact hc.conePointUniqueUpToIso (indEtaleAlgebraPiFan_isLimit R (fun k => H.obj (B k)))

theorem indEtaleHenselizationProductIso_hom_proj (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    {K : Type u} [Finite K] (B : K → IndEtaleAlgebra S) (k : K) :
    (indEtaleHenselizationProductIso R S B).hom ≫
      indEtaleAlgebraPiProj R (fun k => (indEtaleHenselization R S).obj (B k)) k =
        (indEtaleHenselization R S).map (indEtaleAlgebraPiProj S B k) := by
  unfold indEtaleHenselizationProductIso
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk k)

/-- The affine presheaf obtained by evaluating the original geometric sheaf
on the constructed henselization of each ind-étale algebra. -/
noncomputable def henselizationAffinePresheaf (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    (F : Sheaf (ProEt.topology (Spec (.of R))) (Type v)) :
    ((IndEtaleAlgebra S)ᵒᵖ)ᵒᵖ ⥤ Type v :=
  (indEtaleHenselization R S).op.op ⋙ (indEtaleAlgebraSpec R).op ⋙ F.obj

/-- Henselization presheaves satisfy finite-product section gluing, including
the empty product. Sheafification on split objects therefore adds no sections. -/
theorem henselizationAffinePresheaf_productSections (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    (F : Sheaf (ProEt.topology (Spec (.of R))) (Type v)) :
    IndEtaleProductSections S (henselizationAffinePresheaf R S F) := by
  intro K hK B
  let H := indEtaleHenselization R S
  let L := (indEtaleAlgebraSpec R).rightOp ⋙ F.obj
  let e := indEtaleHenselizationProductIso R S B
  have hp (k : K) : e.hom ≫ indEtaleAlgebraPiProj R (fun k => H.obj (B k)) k =
      H.map (indEtaleAlgebraPiProj S B k) := indEtaleHenselizationProductIso_hom_proj R S B k
  have hprod : Function.Bijective (fun z : L.obj (indEtaleAlgebraPi R (fun k => H.obj (B k))) =>
      fun k => L.map (indEtaleAlgebraPiProj R (fun k => H.obj (B k)) k) z) := by
    constructor
    · intro x y hxy
      obtain ⟨z, hz, hu⟩ := indEtaleProductSheaf_glue R (fun k => H.obj (B k)) F
        (fun k => L.map (indEtaleAlgebraPiProj R (fun k => H.obj (B k)) k) x)
      exact (hu x (fun _ => rfl)).trans (hu y (fun k => (congrFun hxy k).symm)).symm
    · intro t
      obtain ⟨z, hz, _⟩ := indEtaleProductSheaf_glue R (fun k => H.obj (B k)) F t
      exact ⟨z, funext hz⟩
  change Function.Bijective (fun z : L.obj (H.obj (indEtaleAlgebraPi S B)) =>
    fun k => L.map (H.map (indEtaleAlgebraPiProj S B k)) z)
  have he : Function.Bijective (L.map e.hom) :=
    ConcreteCategory.bijective_of_isIso (L.map e.hom)
  convert hprod.comp he using 1
  funext z k
  rw [Function.comp_apply, ← comp_apply, ← L.map_comp, hp]

theorem henselizationAffinePresheaf_toSheafify_bijective (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    (F : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)))
    (B : IndEtaleAlgebra S) (hB : HasSplitWeaklyEtaleCovers B.obj) :
    Function.Bijective
      ((toSheafify (indEtaleAlgebraTopology S) (henselizationAffinePresheaf R S F)).app
        (op (.op B))) :=
  splitCoverPresheaf_toSheafify_bijective S B hB _
    (henselizationAffinePresheaf_productSections R S F)

end Ladic
