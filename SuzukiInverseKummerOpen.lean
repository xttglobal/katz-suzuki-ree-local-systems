/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyKummerSubgroup

/-! The inverse Kummer coordinate is a dense open in the normal affine
line. Surjectivity on the fundamental group is the usual normal-base
dense-open theorem (Stacks, Tag 0BQI, which needs no noetherian hypothesis). -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic Polynomial
set_option backward.isDefEq.respectTransparency false

def NormalOpenFundamentalSurjectivity : Prop :=
  ∀ {R S Ω : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Field Ω] [IsAlgClosed Ω]
    (j : Spec (.of S) ⟶ Spec (.of R)) [IsOpenImmersion j]
    (x : Spec (.of Ω) ⟶ Spec (.of S)), Function.Surjective (finiteEtaleBaseChangeFundamentalGroupMap j x)

variable (k : Type) [Field k]
private def invertTorus : multiplicativeLine k ≅ multiplicativeLine k :=
  Scheme.Spec.mapIso (LaurentPolynomial.invert (R := k)).toRingEquiv.toCommRingCatIso.op

theorem inverseKummerAffineInclusion_open : IsOpenImmersion (inverseKummerAffineInclusion k) := by
  let ι : multiplicativeLine k ⟶ Spec (.of k[X]) := Spec.map (CommRingCat.ofHom (toLaurent : k[X] →+* LaurentPolynomial k))
  letI : IsOpenImmersion ι := IsOpenImmersion.of_isLocalization (X : k[X])
  have eq : (invertTorus k).hom ≫ ι = inverseKummerAffineInclusion k := by
    change Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := k)).toRingHom) ≫ Spec.map _ =
      Spec.map (CommRingCat.ofHom (eval₂RingHom (LaurentPolynomial.C : k →+* LaurentPolynomial k)
        (↑((laurentPowerVariableUnit k)⁻¹) : LaurentPolynomial k)))
    rw [← Spec.map_comp]
    apply congrArg (fun g : k[X] →+* LaurentPolynomial k => Spec.map (CommRingCat.ofHom g))
    apply Polynomial.ringHom_ext
    · intro c
      change LaurentPolynomial.invert (toLaurent (C c)) = _
      simp
    · change LaurentPolynomial.invert (toLaurent (X : k[X])) = _
      simp [laurentPowerVariableUnit]
  rw [← eq]
  infer_instance

theorem inverseKummerFundamental_onto (normal : NormalOpenFundamentalSurjectivity)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ multiplicativeLine k) :
    Function.Surjective (finiteEtaleBaseChangeFundamentalGroupMap (inverseKummerAffineInclusion k) x) := by
  letI := inverseKummerAffineInclusion_open k
  exact normal (inverseKummerAffineInclusion k) x

end Suzuki.GrossMonodromy
