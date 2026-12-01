/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleAffineOpenEpiDetection
public import Ladic.ProetaleExactProductsAffine

/-! Exact countable products on the pro-etale site of every scheme. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

theorem proetaleAb_product_preservesEpimorphisms (X : Scheme.{u}) (I : Type) :
    (lim (J := Discrete I) (C := Sheaf (ProEt.topology X) Ab.{u + 1})).PreservesEpimorphisms := by
  constructor
  intro F G φ hφ
  letI := hφ
  apply proetaleAb_epi_of_affineOpenRestrictions X
  intro i
  let E := proetaleOpenRestriction (X.affineCover.f i)
  letI : E.PreservesEpimorphisms :=
    proetaleOpenRestriction_preservesEpimorphisms (X.affineCover.f i)
  letI : PreservesLimitsOfShape (Discrete I) E :=
    proetaleOpenRestriction_preservesProducts (X.affineCover.f i) I
  have hAffine : ∃ R : CommRingCat.{u}, X.affineCover.X i = Spec R := ⟨_, rfl⟩
  have hExact : HasExactLimitsOfShape (Discrete I)
      (Sheaf (ProEt.topology (X.affineCover.X i)) Ab.{u + 1}) := by
    obtain ⟨R, hR⟩ := hAffine
    rw [hR]
    exact affineProetaleAb_hasExactProducts R I
  letI := hExact
  exact @limitMap_epi_after_evaluation (Discrete I)
    (Sheaf (ProEt.topology X) Ab.{u + 1})
    (Sheaf (ProEt.topology (X.affineCover.X i)) Ab.{u + 1})
    (inferInstance : Category.{0} (Discrete I))
    (inferInstance : Category.{u + 1} (Sheaf (ProEt.topology X) Ab.{u + 1}))
    (inferInstance : Category.{u + 1}
      (Sheaf (ProEt.topology (X.affineCover.X i)) Ab.{u + 1}))
    inferInstance inferInstance inferInstance inferInstance E inferInstance inferInstance F G φ hφ

theorem proetaleAb_hasExactProducts (X : Scheme.{u}) (I : Type) :
    HasExactLimitsOfShape (Discrete I) (Sheaf (ProEt.topology X) Ab.{u + 1}) := by
  letI := proetaleAb_product_preservesEpimorphisms X I
  exact hasExactLimitsOfShape_of_preservesEpi (Sheaf (ProEt.topology X) Ab.{u + 1}) (Discrete I)

theorem proetaleAb_countableAB4Star (X : Scheme.{u}) :
    CountableAB4Star (Sheaf (ProEt.topology X) Ab.{u + 1}) := by
  letI := proetaleAb_hasExactProducts X ℕ
  exact CountableAB4Star.of_hasExactLimitsOfShape_nat (Sheaf (ProEt.topology X) Ab.{u + 1})

end Ladic
