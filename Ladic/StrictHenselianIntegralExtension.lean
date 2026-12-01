/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianIntegralExtension
public import Ladic.StrictHenselianLocal
public import Mathlib.FieldTheory.PurelyInseparable.Basic

@[expose] public section
open IsLocalRing
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Integral maps of local rings induce integral residue-field extensions. -/
theorem integral_local_residue_isIntegral (R : Type u) (B : Type v)
    [CommRing R] [IsLocalRing R] [CommRing B] [IsLocalRing B]
    [Algebra R B] [Algebra.IsIntegral R B] [IsLocalHom (algebraMap R B)] :
    Algebra.IsIntegral (ResidueField R) (ResidueField B) := by
  haveI : Algebra.IsIntegral R (ResidueField B) :=
    .of_surjective (IsScalarTower.toAlgHom R B (ResidueField B)) residue_surjective
  exact .tower_top R

/-- The residue conclusion of Stacks 092X. Locality follows from the
preceding integral-domain theorem when the target is an integral domain. -/
theorem strictHenselian_integral_residue_purelyInseparable (R : Type u) (B : Type v)
    [CommRing R] [StrictHenselianLocalRing R] [CommRing B] [IsLocalRing B]
    [Algebra R B] [Algebra.IsIntegral R B] [IsLocalHom (algebraMap R B)] :
    IsPurelyInseparable (ResidueField R) (ResidueField B) := by
  haveI := integral_local_residue_isIntegral R B
  infer_instance

/-- Arbitrary integral domain algebras over strictly henselian local
rings are strictly henselian, with no module-finiteness assumption (092X). -/
theorem strictHenselian_integral_domain_extension (R : Type u) (B : Type v)
    [CommRing R] [StrictHenselianLocalRing R] [CommRing B] [IsDomain B]
    [Algebra R B] [Algebra.IsIntegral R B] : StrictHenselianLocalRing B := by
  haveI : HenselianLocalRing B := henselian_integral_domain_extension R B
  haveI : IsLocalHom (algebraMap R B) := integral_domain_local_map R B
  haveI := integral_local_residue_isIntegral R B
  exact { residue_isSepClosed := Algebra.IsAlgebraic.isSepClosed (F := ResidueField R) }

/-- All conclusions of Stacks 092X in the strict case, with the required
local structures and residue algebra supplied by the construction. -/
theorem strictHenselian_integral_domain (R : Type u) (B : Type v)
    [CommRing R] [StrictHenselianLocalRing R] [CommRing B] [IsDomain B]
    [Algebra R B] [Algebra.IsIntegral R B] :
    letI := henselian_integral_domain_extension R B
    letI := integral_domain_local_map R B
    StrictHenselianLocalRing B ∧ IsPurelyInseparable (ResidueField R) (ResidueField B) := by
  letI := henselian_integral_domain_extension R B
  letI := integral_domain_local_map R B
  exact ⟨strictHenselian_integral_domain_extension R B,
    strictHenselian_integral_residue_purelyInseparable R B⟩

end Ladic
