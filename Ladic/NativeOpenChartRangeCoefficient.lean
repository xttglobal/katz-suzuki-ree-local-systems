/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOpenChartRingCoefficientNaturality
import Ladic.NativeOverFrameOpenTransport
import Ladic.OpenAffineChartSections

/- Affine chart coefficients on the opensRange, including the structural
pullback map. Equality transports between image-top and range are
confined to this generic geometric calculation. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R T : Type} [CommRing R] [CommRing T] {X Y : Scheme}

private theorem chartAppLE_congr {C D : Scheme} {f g : C ⟶ D} (h : f = g)
    (U : D.Opens) (V : C.Opens) (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V e = g.appLE U V e' := by
  subst g
  rfl

def nativeOpenChartRangeRingEquiv (j : Spec (.of R) ⟶ X) [IsOpenImmersion j] :
    R ≃+* Γ(X, j.opensRange) :=
  (openAffineChartSectionsIso j).symm.commRingCatIsoToRingEquiv

theorem nativeOpenChartRangeCoefficient_naturality
    (jR : Spec (.of R) ⟶ Y) [IsOpenImmersion jR]
    (jT : Spec (.of T) ⟶ X) [IsOpenImmersion jT]
    (f : X ⟶ Y) (α : R →+* T)
    (h : jT ≫ f = Spec.map (CommRingCat.ofHom α) ≫ jR)
    (hV : jT.opensRange ≤ f ⁻¹ᵁ jR.opensRange) (r : R) :
    (f.appLE jR.opensRange jT.opensRange hV) (nativeOpenChartRangeRingEquiv jR r) =
      nativeOpenChartRangeRingEquiv jT (α r) := by
  let k := Spec.map (CommRingCat.ofHom α)
  have hi : (⊤ : (Spec (.of R)).Opens) ≤ jR ⁻¹ᵁ jR.opensRange := by
    intro x _
    exact ⟨x, rfl⟩
  have hj : (⊤ : (Spec (.of T)).Opens) ≤ jT ⁻¹ᵁ jT.opensRange := by
    intro x _
    exact ⟨x, rfl⟩
  have he : (⊤ : (Spec (.of T)).Opens) ≤ k ⁻¹ᵁ (⊤ : (Spec (.of R)).Opens) := le_top
  have hk : k.appLE ⊤ ⊤ he = k.appTop := k.appLE_eq_app
  have hc : f.appLE jR.opensRange jT.opensRange hV ≫
      jT.appLE jT.opensRange ⊤ hj = jR.appLE jR.opensRange ⊤ hi ≫ k.appTop := by
    rw [Scheme.Hom.appLE_comp_appLE]
    have hh : jT ≫ f = k ≫ jR := h
    have hr : (⊤ : (Spec (.of T)).Opens) ≤ (k ≫ jR) ⁻¹ᵁ jR.opensRange := by
      intro x _
      exact ⟨k x, rfl⟩
    rw [chartAppLE_congr hh _ _ _ hr]
    exact (Scheme.Hom.appLE_comp_appLE k jR jR.opensRange ⊤ ⊤ hi he).symm.trans
      (congrArg (fun m => jR.appLE jR.opensRange ⊤ hi ≫ m) hk)
  have hh : f.appLE jR.opensRange jT.opensRange hV ≫
      (openAffineChartSectionsIso jT).hom =
        (openAffineChartSectionsIso jR).hom ≫ CommRingCat.ofHom α := by
    change f.appLE jR.opensRange jT.opensRange hV ≫
      (IsOpenImmersion.ΓIsoTop jT).inv ≫ (Scheme.ΓSpecIso (.of T)).hom =
        (IsOpenImmersion.ΓIsoTop jR).inv ≫ (Scheme.ΓSpecIso (.of R)).hom ≫
          CommRingCat.ofHom α
    rw [openImmersionGammaIsoTop_inv, openImmersionGammaIsoTop_inv,
      ← Category.assoc, hc, Category.assoc, Scheme.ΓSpecIso_naturality]
  apply (openAffineChartSectionsIso jT).commRingCatIsoToRingEquiv.injective
  have hx := ConcreteCategory.congr_hom hh (nativeOpenChartRangeRingEquiv jR r)
  exact hx.trans ((congrArg α (Iso.inv_hom_id_apply (openAffineChartSectionsIso jR) r)).trans
    (Iso.inv_hom_id_apply (openAffineChartSectionsIso jT) (α r)).symm)

theorem nativeOverFrameTransport_coefficient {M : X.Modules}
    (ι : M ⟶ SheafOfModules.unit X.ringCatSheaf) {U V : X.Opens} (h : U = V)
    (e : M.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)) :
    nativeOverUnitEndomorphismCoefficient U ((nativeOverFrameOpenTransport h e).inv ≫ ι.over U) =
      X.presheaf.map (eqToHom h).op
        (nativeOverUnitEndomorphismCoefficient V (e.inv ≫ ι.over V)) := by
  subst V
  simp only [nativeOverFrameOpenTransport, eqToHom_refl, op_id]
  exact (ConcreteCategory.congr_hom (X.presheaf.map_id (op U))
    (nativeOverUnitEndomorphismCoefficient U (e.inv ≫ ι.over U))).symm

theorem nativeOpenChartRangeRingEquiv_coefficient
    (j : Spec (.of R) ⟶ X) [IsOpenImmersion j] (r : R) :
    X.presheaf.map (eqToHom j.image_top_eq_opensRange.symm).op
      (nativeOpenChartRingEquiv j r) = nativeOpenChartRangeRingEquiv j r := by
  rfl

end Ladic
