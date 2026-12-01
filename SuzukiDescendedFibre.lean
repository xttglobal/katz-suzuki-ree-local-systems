/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGeometricCompactCover
import Ladic.SuzukiActualAiryVariableChange
import Ladic.SuzukiActualAiryCohomology

/-! The descended family written on the inverse parameter line. Its
geometric fibre at the Borel chart parameter is the tensor algebra on
which all the chosen outer discs were constructed. -/
noncomputable section
namespace Suzuki.DescendedFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Polynomial Ladic
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option autoImplicit false

variable {k K F : Type} [Field k] [CharP k 2] [Field K] [CharP K 2] [Algebra k K]
  [Field F] [Algebra K F]
local instance : Algebra K[X] F[X] := (Polynomial.mapRingHom (algebraMap K F)).toAlgebra

def family (n : ℕ) : W₂ (k[X][X]) :=
  Q n (C (X : k[X]) * (X : k[X][X]) ^ e n) + W₂.pair 0 (X : k[X][X])

private abbrev evalPhase (a : K) : k[X][X] →+* K[X] :=
  Polynomial.mapRingHom (aeval a : k[X] →ₐ[k] K).toRingHom

omit [CharP K 2] [CharP k 2] in
theorem fibrePhase (n : ℕ) (t : Kˣ) :
    W₂.map (evalPhase (k := k) (↑t⁻¹ : K)) (family (k := k) n) =
    actualDescendedParameterPhase n t := by
  simp [evalPhase, family, actualDescendedParameterPhase, map_Q]

def fibreMap (n : ℕ) (t : Kˣ) :
    wittCover (actualDescendedParameterPhase n t) ⟶ wittCover (family (k := k) n) := by
  letI : Algebra k[X][X] K[X] := (evalPhase (k := k) (↑t⁻¹ : K)).toAlgebra
  let d := eqToIso (congrArg wittCover (fibrePhase (k := k) n t).symm)
  exact d.hom ≫ wittCoverBaseChangeMap (B := K[X]) (family (k := k) n)

theorem fibreSquare (n : ℕ) (t : Kˣ) :
    IsPullback (fibreMap (k := k) n t) (wittCoverMap (actualDescendedParameterPhase n t))
      (wittCoverMap (family (k := k) n))
      (Spec.map (CommRingCat.ofHom (evalPhase (k := k) (↑t⁻¹ : K)))) := by
  letI : Algebra k[X][X] K[X] := (evalPhase (k := k) (↑t⁻¹ : K)).toAlgebra
  let f := family (k := k) n
  let d := eqToIso (congrArg wittCover (fibrePhase (k := k) n t).symm)
  let g := d ≪≫ wittCoverBaseChangeIso (B := K[X]) f
  have fst : g.hom ≫ pullback.fst _ _ = fibreMap (k := k) n t := by
    simp only [g, Iso.trans_hom, Category.assoc, wittCoverBaseChangeIso_fst]
    rfl
  have snd : g.hom ≫ pullback.snd _ _ = wittCoverMap (actualDescendedParameterPhase n t) := by
    simp only [g, Iso.trans_hom, Category.assoc, wittCoverBaseChangeIso_snd]
    have castMap {u v : W₂ K[X]} (h : u = v) :
        (eqToIso (congrArg wittCover h)).hom ≫ wittCoverMap v = wittCoverMap u := by
      cases h
      exact Category.id_comp _
    exact castMap (fibrePhase (k := k) n t).symm
  refine IsPullback.of_iso_pullback ⟨?_⟩ g fst snd
  rw [← fst, ← snd]
  simp only [Category.assoc]
  exact congrArg (g.hom ≫ ·) (pullback.condition (f := wittCoverMap f)
    (g := Spec.map (CommRingCat.ofHom (evalPhase (k := k) (↑t⁻¹ : K)))))

abbrev Tensor (n : ℕ) (t : Kˣ) := F[X] ⊗[K[X]] WittAlgebra (actualDescendedParameterPhase n t)
private abbrev fromFibre (n : ℕ) (t : Kˣ) :=
  (Algebra.TensorProduct.includeRight (R := K[X]) (A := F[X])
    (B := WittAlgebra (actualDescendedParameterPhase n t))).toRingHom

abbrev geometricMap (n : ℕ) (t : Kˣ) :=
  Spec.map (CommRingCat.ofHom (fromFibre (F := F) n t)) ≫ fibreMap (k := k) n t

omit [CharP k 2] in
theorem tensorOverTotal (n : ℕ) (t : Kˣ) (g : Tensor (F := F) n t ≃+* Tensor (F := F) n t)
    (hg : ∀ x, g (1 ⊗ₜ[K[X]] x) = 1 ⊗ₜ[K[X]] x) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ geometricMap (k := k) n t =
      geometricMap (k := k) n t := by
  dsimp only [geometricMap]
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map f ≫ fibreMap (k := k) n t)
    (CommRingCat.hom_ext (RingHom.ext hg))

theorem geometricSquare (n : ℕ) (t : Kˣ) :
    IsPullback (geometricMap (k := k) (F := F) n t)
      (Spec.map (CommRingCat.ofHom ((algebraMap F[X] (Tensor (F := F) n t)).comp C)))
      (wittCoverMap (family (k := k) n) ≫ actualAiryProjection)
      (coverParameterPoint (k := k) (F := F) (↑t⁻¹ : K)) := by
  let h := (affineLineBaseChange_isPullback (algebraMap K F)).paste_horiz
    (affineLineBaseChange_isPullback ((aeval (↑t⁻¹ : K) : k[X] →ₐ[k] K).toRingHom))
  have coefficientSquare : IsPullback
      (Spec.map (CommRingCat.ofHom (fromFibre (F := F) n t)))
      (Spec.map (CommRingCat.ofHom (algebraMap F[X] (Tensor (F := F) n t))))
      (wittCoverMap (actualDescendedParameterPhase n t))
      (Spec.map (CommRingCat.ofHom (algebraMap K[X] F[X]))) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct K[X] F[X]
        (WittAlgebra (actualDescendedParameterPhase n t)))).flip
  have sq := (coefficientSquare.paste_horiz (fibreSquare (k := k) n t)).paste_vert h
  rw [show Spec.map (CommRingCat.ofHom ((algebraMap F[X] (Tensor (F := F) n t)).comp C)) =
      Spec.map (CommRingCat.ofHom (algebraMap F[X] (Tensor (F := F) n t))) ≫
        Spec.map (CommRingCat.ofHom (C : F →+* F[X])) from Spec.map_comp
          (CommRingCat.ofHom (C : F →+* F[X]))
          (CommRingCat.ofHom (algebraMap F[X] (Tensor (F := F) n t)))]
  exact sq

end Suzuki.DescendedFibre
