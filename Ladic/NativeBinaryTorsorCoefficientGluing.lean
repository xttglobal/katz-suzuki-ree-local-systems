/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeBinaryOpenSheafHomGluing
import Ladic.AbelianTorsorLocalCoefficientOrbit

/-! An equality of the original two-open transition differences produces a
coefficient-equivariant morphism of the original torsor sheaves. The global
map is obtained by the checked binary sheaf morphism gluing. -/
noncomputable section
namespace Ladic
open CategoryTheory TopologicalSpace Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X : TopCat.{u}} {F G : Sheaf (Opens.grothendieckTopology X) Ab.{u}}
  (φ : F ⟶ G) (P : AbelianSheafTorsor F) (Q : AbelianSheafTorsor G)

def nativeTorsorSubopenCoefficientOrbit (U : Opens X)
    (p : P.carrier.obj.obj (op U)) (q : Q.carrier.obj.obj (op U)) :
    (nativeSubopenInclusion U).op ⋙ P.carrier.obj ⟶
      (nativeSubopenInclusion U).op ⋙ Q.carrier.obj where
  app W := ↾fun x => torsorCoefficientOrbit φ P Q
    (P.carrier.obj.map (homOfLE W.unop.property).op p)
    (Q.carrier.obj.map (homOfLE W.unop.property).op q) x
  naturality {W Z} i := by
    apply ConcreteCategory.hom_ext
    intro x
    change torsorCoefficientOrbit φ P Q
      (P.carrier.obj.map (homOfLE Z.unop.property).op p)
      (Q.carrier.obj.map (homOfLE Z.unop.property).op q)
      (P.carrier.obj.map i.unop.hom.op x) =
      Q.carrier.obj.map i.unop.hom.op
        (torsorCoefficientOrbit φ P Q
          (P.carrier.obj.map (homOfLE W.unop.property).op p)
          (Q.carrier.obj.map (homOfLE W.unop.property).op q) x)
    have hi : i.unop.hom ≫ homOfLE W.unop.property =
        homOfLE Z.unop.property := Subsingleton.elim _ _
    have h := torsorCoefficientOrbit_restrict φ P Q i.unop.hom.op
      (P.carrier.obj.map (homOfLE W.unop.property).op p)
      (Q.carrier.obj.map (homOfLE W.unop.property).op q) x
    simpa only [← Functor.map_comp_apply, ← op_comp, hi] using h.symm

theorem nativeBinaryTorsorCoefficientTransition_refine (U V W : Opens X)
    (hU : W ≤ U) (hV : W ≤ V)
    (pU : P.carrier.obj.obj (op U)) (pV : P.carrier.obj.obj (op V))
    (qU : Q.carrier.obj.obj (op U)) (qV : Q.carrier.obj.obj (op V))
    (ht : φ.hom.app (op (U ⊓ V))
      (P.difference (P.carrier.obj.map (homOfLE inf_le_right).op pV)
        (P.carrier.obj.map (homOfLE inf_le_left).op pU)) =
      Q.difference (Q.carrier.obj.map (homOfLE inf_le_right).op qV)
        (Q.carrier.obj.map (homOfLE inf_le_left).op qU)) :
    φ.hom.app (op W)
      (P.difference (P.carrier.obj.map (homOfLE hV).op pV)
        (P.carrier.obj.map (homOfLE hU).op pU)) =
      Q.difference (Q.carrier.obj.map (homOfLE hV).op qV)
        (Q.carrier.obj.map (homOfLE hU).op qU) := by
  let k : W ⟶ U ⊓ V := homOfLE (le_inf hU hV)
  let d := P.difference (P.carrier.obj.map (homOfLE inf_le_right).op pV)
    (P.carrier.obj.map (homOfLE inf_le_left).op pU)
  have hn : G.obj.map k.op (φ.hom.app (op (U ⊓ V)) d) =
      φ.hom.app (op W) (F.obj.map k.op d) :=
    (ConcreteCategory.congr_hom (φ.hom.naturality k.op) d).symm
  have h := hn.symm.trans (congrArg (G.obj.map k.op) ht)
  have hkU : k ≫ homOfLE (inf_le_left : U ⊓ V ≤ U) = homOfLE hU :=
    Subsingleton.elim _ _
  have hkV : k ≫ homOfLE (inf_le_right : U ⊓ V ≤ V) = homOfLE hV :=
    Subsingleton.elim _ _
  simpa only [d, P.difference_naturality, Q.difference_naturality,
    ← Functor.map_comp_apply, ← op_comp, hkU, hkV] using h

theorem nativeBinaryTorsorCoefficientOrbit_compatible (U V : Opens X)
    (pU : P.carrier.obj.obj (op U)) (pV : P.carrier.obj.obj (op V))
    (qU : Q.carrier.obj.obj (op U)) (qV : Q.carrier.obj.obj (op V))
    (ht : φ.hom.app (op (U ⊓ V))
      (P.difference (P.carrier.obj.map (homOfLE inf_le_right).op pV)
        (P.carrier.obj.map (homOfLE inf_le_left).op pU)) =
      Q.difference (Q.carrier.obj.map (homOfLE inf_le_right).op qV)
        (Q.carrier.obj.map (homOfLE inf_le_left).op qU)) :
    ∀ W (hU : W ≤ U) (hV : W ≤ V),
      (nativeTorsorSubopenCoefficientOrbit φ P Q U pU qU).app (op ⟨W, hU⟩) =
        (nativeTorsorSubopenCoefficientOrbit φ P Q V pV qV).app (op ⟨W, hV⟩) := by
  intro W hU hV
  apply ConcreteCategory.hom_ext
  intro x
  exact (torsorCoefficientOrbit_changeOrigin φ P Q
    (P.carrier.obj.map (homOfLE hV).op pV) (P.carrier.obj.map (homOfLE hU).op pU)
    (Q.carrier.obj.map (homOfLE hV).op qV) (Q.carrier.obj.map (homOfLE hU).op qU)
    (nativeBinaryTorsorCoefficientTransition_refine φ P Q U V W hU hV pU pV qU qV ht)
    x).symm

def nativeBinaryTorsorCoefficientHom (U V : Opens X) (hcover : U ⊔ V = ⊤)
    (pU : P.carrier.obj.obj (op U)) (pV : P.carrier.obj.obj (op V))
    (qU : Q.carrier.obj.obj (op U)) (qV : Q.carrier.obj.obj (op V))
    (ht : φ.hom.app (op (U ⊓ V))
      (P.difference (P.carrier.obj.map (homOfLE inf_le_right).op pV)
        (P.carrier.obj.map (homOfLE inf_le_left).op pU)) =
      Q.difference (Q.carrier.obj.map (homOfLE inf_le_right).op qV)
        (Q.carrier.obj.map (homOfLE inf_le_left).op qU)) :
    AbelianSheafTorsor.CoefficientHom φ P Q := by
  let αU := nativeTorsorSubopenCoefficientOrbit φ P Q U pU qU
  let αV := nativeTorsorSubopenCoefficientOrbit φ P Q V pV qV
  let hc := nativeBinaryTorsorCoefficientOrbit_compatible φ P Q U V pU pV qU qV ht
  let α := nativeBinaryOpenSheafHom_glue P.carrier.obj Q.carrier U V αU αV hc hcover
  refine ⟨ObjectProperty.homMk α, ?_⟩
  intro W a z
  change α.app W (P.act a z) = Q.act (φ.hom.app W a) (α.app W z)
  apply TopCat.Presheaf.IsSheaf.section_ext (F := Q.carrier.obj) Q.carrier.property
  intro x hx
  have hcov : x ∈ U ⊔ V := hcover.symm ▸ (show x ∈ (⊤ : Opens X) from trivial)
  have hn (Z : Opens X) (hZ : Z ≤ W.unop) (y : P.carrier.obj.obj W) :
      Q.carrier.obj.map (homOfLE hZ).op (α.app W y) =
        α.app (op Z) (P.carrier.obj.map (homOfLE hZ).op y) :=
    (ConcreteCategory.congr_hom (α.naturality (homOfLE hZ).op) y).symm
  have hφ (Z : Opens X) (hZ : Z ≤ W.unop) :
      G.obj.map (homOfLE hZ).op (φ.hom.app W a) =
        φ.hom.app (op Z) (F.obj.map (homOfLE hZ).op a) :=
    (ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE hZ).op) a).symm
  rcases Opens.mem_sup.mp hcov with hU | hV
  · let Z := W.unop ⊓ U
    refine ⟨Z, inf_le_left, ⟨hx, hU⟩, ?_⟩
    rw [hn Z inf_le_left, P.act_naturality, Q.act_naturality, hφ Z inf_le_left, hn Z inf_le_left]
    rw [nativeBinaryOpenSheafHom_glue_left P.carrier.obj Q.carrier U V αU αV hc hcover Z inf_le_right]
    exact torsorCoefficientOrbit_action φ P Q
      (P.carrier.obj.map (homOfLE (inf_le_right : Z ≤ U)).op pU)
      (Q.carrier.obj.map (homOfLE (inf_le_right : Z ≤ U)).op qU)
      (F.obj.map (homOfLE (inf_le_left : Z ≤ W.unop)).op a)
      (P.carrier.obj.map (homOfLE (inf_le_left : Z ≤ W.unop)).op z)
  · let Z := W.unop ⊓ V
    refine ⟨Z, inf_le_left, ⟨hx, hV⟩, ?_⟩
    rw [hn Z inf_le_left, P.act_naturality, Q.act_naturality, hφ Z inf_le_left, hn Z inf_le_left]
    rw [nativeBinaryOpenSheafHom_glue_right P.carrier.obj Q.carrier U V αU αV hc hcover Z inf_le_right]
    exact torsorCoefficientOrbit_action φ P Q
      (P.carrier.obj.map (homOfLE (inf_le_right : Z ≤ V)).op pV)
      (Q.carrier.obj.map (homOfLE (inf_le_right : Z ≤ V)).op qV)
      (F.obj.map (homOfLE (inf_le_left : Z ≤ W.unop)).op a)
      (P.carrier.obj.map (homOfLE (inf_le_left : Z ≤ W.unop)).op z)

end Ladic
