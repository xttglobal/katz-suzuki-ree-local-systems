/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FlatRingColimit
public import Ladic.TensorSquareColimit
public import Ladic.IndEtale
public import Mathlib.RingTheory.Etale.Weakly

@[expose] public section
open CategoryTheory CategoryTheory.Limits TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R]

instance commAlgToRing_preservesFilteredColimits :
    PreservesFilteredColimits (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) where
  preserves_filtered_colimits J _ _ := by
    haveI : IsConnected J := IsFiltered.isConnected J
    let G := (commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙
      Under.forget (CommRingCat.of R)
    haveI : PreservesColimitsOfShape J G := by
      dsimp [G]
      infer_instance
    exact preservesColimitsOfShape_of_natIso
      (show G ≅ forget₂ (CommAlgCat R) CommRingCat from Iso.refl _)

/-- The multiplication map on a filtered algebra colimit is flat when the
stagewise multiplication maps are flat. -/
theorem diagonal_flat_filtered_colimit {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{u} R)
    (h : ∀ j, (Algebra.TensorProduct.lmul' R (S := F.obj j)).Flat) :
    (Algebra.TensorProduct.lmul' R (S := ↑(colimit F))).Flat := by
  let U := forget₂ (CommAlgCat.{u} R) CommRingCat.{u}
  let c := colimit.cocone F
  let α := Functor.whiskerRight (Functor.whiskerLeft F (tensorSquareMultiply R)) U
  apply flat_ring_colimit α (U.mapCocone ((tensorSquare R).mapCocone c))
    (U.mapCocone c)
    (isColimitOfPreserves U (tensorSquareIsColimit R F c (colimit.isColimit F)))
    (isColimitOfPreserves U (colimit.isColimit F))
    (U.map ((tensorSquareMultiply R).app c.pt))
  · intro j
    change U.map ((tensorSquareMultiply R).app (F.obj j)) ≫ U.map (c.ι.app j) =
      U.map ((tensorSquare R).map (c.ι.app j)) ≫ U.map ((tensorSquareMultiply R).app c.pt)
    rw [← U.map_comp, ← U.map_comp]
    exact congrArg U.map ((tensorSquareMultiply R).naturality (c.ι.app j)).symm
  · exact h

/-- Weakly étale algebras are closed under small filtered colimits. -/
theorem weaklyEtale_filtered_colimit {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{u} R) [∀ j, Algebra.WeaklyEtale R (F.obj j)] :
    Algebra.WeaklyEtale R ↑(colimit F) where
  flat := commAlg_flat_filtered_colimit R F
  flat_lmul' := diagonal_flat_filtered_colimit R F
    (fun j => Algebra.WeaklyEtale.flat_lmul' R (F.obj j))

/-- Transport both flatness conditions along an algebra equivalence. -/
theorem weaklyEtale_of_algEquiv {S T : Type u} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (e : S ≃ₐ[R] T) [Algebra.WeaklyEtale R S] :
    Algebra.WeaklyEtale R T where
  flat := Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  flat_lmul' := by
    let d := Algebra.TensorProduct.congr e e
    apply (RingHom.Flat.comp_iff_of_bijective_right d.bijective).mp
    have heq : (Algebra.TensorProduct.lmul' R (S := T)).toRingHom.comp d.toRingHom =
        e.toRingHom.comp (Algebra.TensorProduct.lmul' R (S := S)).toRingHom := by
      ext <;> simp [d]
    exact (congrArg RingHom.Flat heq).mpr
      ((Algebra.WeaklyEtale.flat_lmul' R S).comp (RingHom.Flat.of_bijective e.bijective))

/-- Bhatt–Scholze Proposition 2.3.3(1), from the ind-étale presentation. -/
theorem indEtale_weaklyEtale (S : Type u) [CommRing S] [Algebra R S]
    (h : IsIndEtale R S) : Algebra.WeaklyEtale R S := by
  obtain ⟨J, hJ, hfiltered, F, hF, ⟨e⟩⟩ := h
  letI := hJ
  haveI := hfiltered
  haveI := hF
  haveI (j : J) : Algebra.WeaklyEtale R (F.obj j) := inferInstance
  haveI := weaklyEtale_filtered_colimit R F
  exact weaklyEtale_of_algEquiv R (CommAlgCat.algEquivOfIso e)

end Ladic
