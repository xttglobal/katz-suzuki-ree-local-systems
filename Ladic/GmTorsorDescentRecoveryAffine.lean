/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorDescentRecoveryCoordinates
public import Ladic.GmTorsorDescentRecoveryAlgebra
public import Ladic.TensorModelPushout
public import Ladic.IndEtaleAlgebraSpecBasic
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition

/-! Affine associated-line sections and effective descent have the same
matching local scalars, hence the same section set. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def equalizerCoordinateEquiv {X Y Z T : Type*}
    (ι : X → Y) (f g : Y → Z) (w : ∀ x, f (ι x) = g (ι x))
    (h : ∀ y, f y = g y → ∃! x, ι x = y)
    (e : Y ≃ T) (M : T → Prop) (he : ∀ y, f y = g y ↔ M (e y)) :
    X ≃ {t : T // M t} :=
  Equiv.ofBijective (fun x => ⟨e (ι x), (he _).mp (w x)⟩) (by
    constructor
    · intro x y hxy
      have hi : ι x = ι y := e.injective (congrArg Subtype.val hxy)
      obtain ⟨z, _, hz⟩ := h (ι y) (w y)
      exact (hz x hi).trans (hz y rfl).symm
    · intro t
      have ht : f (e.symm t.val) = g (e.symm t.val) :=
        (he _).mpr (by simpa only [e.apply_symm_apply] using t.property)
      obtain ⟨x, hx, _⟩ := h (e.symm t.val) ht
      refine ⟨x, Subtype.ext ?_⟩
      exact (congrArg e hx).trans (e.apply_symm_apply t.val))

/-- The base affine object. -/
def affineDescentBase (R : Type u) [CommRing R] : IndEtaleAlgebra R :=
  IndEtaleCech.single R R (etale_isIndEtale R R)

/-- The map of algebras underlying the chosen affine trivialization. -/
def affineDescentCoverMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (hS : IsIndEtale R S) : affineDescentBase R ⟶ IndEtaleCech.single R S hS :=
  ObjectProperty.homMk (CommAlgCat.ofHom (IsScalarTower.toAlgHom R R S))

/-- The Čech tensor double is the self-pullback in the pro-etale site. -/
theorem affineDescentCover_isPullback (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] (hS : IsIndEtale R S) :
    IsPullback
      ((indEtaleAlgebraSpec R).map (IndEtaleCech.left R S hS).op)
      ((indEtaleAlgebraSpec R).map (IndEtaleCech.right R S hS).op)
      ((indEtaleAlgebraSpec R).map (affineDescentCoverMap R S hS).op)
      ((indEtaleAlgebraSpec R).map (affineDescentCoverMap R S hS).op) :=
  (indEtaleAlgebraSpec_isPullback R
    (affineDescentCoverMap R S hS) (affineDescentCoverMap R S hS)
    (IndEtaleCech.left R S hS) (IndEtaleCech.right R S hS)
    (commAlg_tensor_isPushout R R S S)).flip

/-- Faithful flatness is used as a covering assertion. -/
theorem affineDescentCover_cover (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] (hS : IsIndEtale R S)
    [Module.FaithfullyFlat R S] :
    Sieve.generate (Presieve.singleton
      ((indEtaleAlgebraSpec R).map (affineDescentCoverMap R S hS).op)) ∈
      ProEt.topology (Spec (.of R)) ((indEtaleAlgebraSpec R).obj (.op (affineDescentBase R))) := by
  let f := (indEtaleAlgebraSpec R).map (affineDescentCoverMap R S hS).op
  haveI : QuasiCompact f.left :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  haveI : Surjective f.left :=
    ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R S))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).2
  haveI : WeaklyEtale f.left := inferInstanceAs
    (WeaklyEtale ((indEtaleAlgebraSpec R).obj (.op (IndEtaleCech.single R S hS))).hom)
  apply Precoverage.generate_mem_toGrothendieck
  change (Presieve.singleton f).map (ProEt.forget (Spec (.of R)) ⋙
    Over.forget (Spec (.of R))) ∈ Scheme.proetalePrecoverage _
  rw [Presieve.map_singleton]
  change Presieve.singleton f.left ∈ Scheme.propQCPrecoverage (@WeaklyEtale) _
  exact Scheme.Hom.singleton_mem_propQCPrecoverage
    (inferInstanceAs (WeaklyEtale f.left))

/-- Associated-line sections on the affine base are exactly the matching
scalars for the extracted inverse unit cocycle. -/
def affineAssociatedSectionsMatchingEquiv (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] (hS : IsIndEtale R S)
    [Module.FaithfullyFlat R S]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))))
    (p : (affineGmTorsorSections R P).obj (IndEtaleCech.single R S hS)) :
    (affineAssociatedFunctions R P).obj (affineDescentBase R) ≃
      CechUnitMatchingScalars R S ((affineGmTorsorCechCocycle R S hS P p).inverse R S) := by
  let F := torsorEquivariantFunctionSheaf.{u + 1, u} (largeProetaleStructureRing (Spec (.of R)))
    (P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R))))
  let q := (indEtaleAlgebraSpec R).map (affineDescentCoverMap R S hS).op
  let hp := affineDescentCover_isPullback R S hS
  have hs := ((isSheaf_iff_isSheaf_of_type _ _).mp F.property).isSheafFor
    (Presieve.singleton q) (affineDescentCover_cover R S hS)
  let hl := ((Equalizer.Presieve.isSheafFor_singleton_iff _ hp.isLimit).mp hs).some
  let G := affineAssociatedFunctions R P
  let ι := G.map (affineDescentCoverMap R S hS)
  let f := G.map (IndEtaleCech.left R S hS)
  let g := G.map (IndEtaleCech.right R S hS)
  have hw : ι ≫ f = ι ≫ g := by
    change F.obj.map q.op ≫
        F.obj.map ((indEtaleAlgebraSpec R).map (IndEtaleCech.left R S hS).op).op =
      F.obj.map q.op ≫
        F.obj.map ((indEtaleAlgebraSpec R).map (IndEtaleCech.right R S hS).op).op
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hp.w]
  exact equalizerCoordinateEquiv ι f g
    (fun x => ConcreteCategory.congr_hom hw x)
    (Types.unique_of_type_equalizer _ _ hl)
    (affineAssociatedCoordinate R P (IndEtaleCech.single R S hS) p)
    (fun a : S => (a ⊗ₜ[R] (1 : S)) *
      (((affineGmTorsorCechCocycle R S hS P p).inverse R S).unit : S ⊗[R] S) =
        (1 : S) ⊗ₜ[R] a)
    (affineAssociatedCech_matching_iff R P S hS p)

/-- The effectively descended module recovers associated-line sections on the
affine base, with the same transition equation on both sides. -/
def affineGmTorsorDescentSectionEquiv (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] (hS : IsIndEtale R S)
    [Module.FaithfullyFlat R S]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))))
    (p : (affineGmTorsorSections R P).obj (IndEtaleCech.single R S hS)) :
    cechUnitDescendedModule R S ((affineGmTorsorCechCocycle R S hS P p).inverse R S) ≃
      (affineAssociatedFunctions R P).obj (affineDescentBase R) :=
  (cechUnitDescendedModuleMatchingEquiv R S _).trans
    (affineAssociatedSectionsMatchingEquiv R S hS P p).symm

end Ladic
