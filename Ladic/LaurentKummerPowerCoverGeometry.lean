/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LaurentKummerPowerCover

/-! Finite etale surjective Laurent power morphism, constructed through
the universal root cover. These properties are proved from the retained
scalar square. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (k : Type) [CommRing k]

def laurentPowerSchemeMap (m : ℕ) :
    Spec (.of (LaurentPolynomial k)) ⟶ Spec (.of (LaurentPolynomial k)) :=
  Spec.map (CommRingCat.ofHom (laurentPowerRingHom k m))

def laurentPowerKummerSchemeIso (m : ℕ) (hm : 0 < m) :
    Spec (.of (LaurentPolynomial k)) ≅ kummerRootCover m (laurentPowerVariableUnit k) :=
  Scheme.Spec.mapIso (laurentKummerPowerEquiv k m hm).toCommRingCatIso.op

theorem laurentPowerKummerSchemeIso_factor (m : ℕ) (hm : 0 < m) :
    (laurentPowerKummerSchemeIso k m hm).hom ≫
      kummerRootCoverMap m (laurentPowerVariableUnit k) = laurentPowerSchemeMap k m := by
  change Spec.map (CommRingCat.ofHom (laurentKummerPowerEquiv k m hm).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial k)
      (KummerRootAlgebra m (laurentPowerVariableUnit k)))) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact laurentKummerPowerEquiv_scalar k m hm

theorem laurentPowerSchemeMap_finite (m : ℕ) (hm : 0 < m) :
    IsFinite (laurentPowerSchemeMap k m) := by
  letI := kummerRootCover_finite m hm (laurentPowerVariableUnit k)
  rw [← laurentPowerKummerSchemeIso_factor k m hm]
  infer_instance

theorem laurentPowerSchemeMap_etale (m : ℕ) (hm : 0 < m)
    (hmUnit : IsUnit (m : LaurentPolynomial k)) : Etale (laurentPowerSchemeMap k m) := by
  letI := kummerRootCover_etale m hm (laurentPowerVariableUnit k) hmUnit
  rw [← laurentPowerKummerSchemeIso_factor k m hm]
  infer_instance

theorem laurentPowerSchemeMap_surjective (m : ℕ) (hm : 0 < m) :
    Surjective (laurentPowerSchemeMap k m) := by
  letI := kummerRootCover_surjective m hm (laurentPowerVariableUnit k)
  rw [← laurentPowerKummerSchemeIso_factor k m hm]
  infer_instance

def laurentPowerProetaleObject (m : ℕ) (hm : 0 < m)
    (hmUnit : IsUnit (m : LaurentPolynomial k)) :
    (Spec (.of (LaurentPolynomial k))).ProEt :=
  letI := laurentPowerSchemeMap_etale k m hm hmUnit
  ProEt.mk (laurentPowerSchemeMap k m)

theorem laurentPowerProetaleObject_coversTop (m : ℕ) (hm : 0 < m)
    (hmUnit : IsUnit (m : LaurentPolynomial k)) :
    (ProEt.topology (Spec (.of (LaurentPolynomial k)))).CoversTop
      (fun _ : Unit => laurentPowerProetaleObject k m hm hmUnit) := by
  letI : Etale (laurentPowerProetaleObject k m hm hmUnit).hom :=
    laurentPowerSchemeMap_etale k m hm hmUnit
  letI : Surjective (laurentPowerProetaleObject k m hm hmUnit).hom :=
    laurentPowerSchemeMap_surjective k m hm
  exact proetale_etale_surjective_coversTop _

end Ladic
