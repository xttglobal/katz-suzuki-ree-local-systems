/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeFiniteAlgebraLineBaseOpenTrivialization
import Ladic.NativeOpenImmersionPullbackFrameOnRange

/-! Frames above base neighborhoods in a finite Cartesian chart. The
source line, coefficient projection, open chart maps and frame sheaf are
retained. Local nonemptiness follows from finite-algebra frame
spreading. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [hFinite : Module.Finite R S]
  {X Y : Scheme.{u}}
include hFinite

theorem nativeFiniteChartLine_baseOpenFrameSection
    (p : X ⟶ Y) (i : Spec (CommRingCat.of R) ⟶ Y) [IsOpenImmersion i]
    (b : Spec (CommRingCat.of S) ⟶ X) [IsOpenImmersion b]
    (H : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R S))) b i p)
    (L : NativeGeometricLine X) (z : Ideal R) [z.IsPrime] :
    ∃ a ∉ z, Nonempty ((moduleLineFrameSheaf X.sheaf L.val).obj.obj
      (op (p ⁻¹ᵁ (i ''ᵁ PrimeSpectrum.basicOpen a)))) := by
  obtain ⟨a, ha, ⟨e⟩⟩ := nativeFiniteAlgebraLine_baseOpenTrivialization R S
    (nativeGeometricLinePullback b L) z
  let l := Spec.map (CommRingCat.ofHom
    (algebraMap S (Localization.Away (algebraMap R S a))))
  let e' : (Scheme.Modules.pullback (l ≫ b)).obj L.val ≅
      SheafOfModules.unit (Spec (CommRingCat.of
        (Localization.Away (algebraMap R S a)))).ringCatSheaf :=
    ((Scheme.Modules.pullbackComp l b).app L.val).symm ≪≫ e
  let F := moduleLineFrameSheaf X.sheaf L.val
  let t : F.obj.obj (op (l ≫ b).opensRange) :=
    nativeModuleFrameOnRangeOfPullback (l ≫ b) L.val e'
  have h : (l ≫ b).opensRange = p ⁻¹ᵁ (i ''ᵁ PrimeSpectrum.basicOpen a) := by
    calc
      _ = b ''ᵁ l.opensRange := Scheme.Hom.opensRange_comp l b
      _ = b ''ᵁ PrimeSpectrum.basicOpen (algebraMap R S a) :=
        congrArg (fun W => b ''ᵁ W)
          (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of S) (algebraMap R S a))
      _ = b ''ᵁ (Spec.map (CommRingCat.ofHom (algebraMap R S)) ⁻¹ᵁ
          PrimeSpectrum.basicOpen a) :=
        congrArg (fun W => b ''ᵁ W)
          (SpecMap_preimage_basicOpen (CommRingCat.ofHom (algebraMap R S)) a).symm
      _ = _ := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H _
  exact ⟨a, ha, ⟨F.obj.map (eqToHom h.symm).op t⟩⟩

end Ladic
