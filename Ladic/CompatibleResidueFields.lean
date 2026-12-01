/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WStrictCover

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Enlarge the source coordinate family by all target residue-field
coordinates. This allows compatibility by projection, without choosing
embeddings between separable closures. -/
abbrev compatibleResidueField (R B : Type u) [CommRing R] [CommRing B] :
    PrimeSpectrum R ⊕ PrimeSpectrum B → Type u
  | .inl p => SeparableClosure p.asIdeal.ResidueField
  | .inr q => SeparableClosure q.asIdeal.ResidueField

noncomputable instance compatibleResidueField_field (R B : Type u)
    [CommRing R] [CommRing B] (i : PrimeSpectrum R ⊕ PrimeSpectrum B) :
    Field (compatibleResidueField R B i) := by
  cases i <;> dsimp only [compatibleResidueField] <;> infer_instance

noncomputable instance compatibleResidueField_algebra (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B]
    (i : PrimeSpectrum R ⊕ PrimeSpectrum B) : Algebra R (compatibleResidueField R B i) := by
  cases i with
  | inl p =>
      exact Algebra.compHom (SeparableClosure p.asIdeal.ResidueField)
        (algebraMap R p.asIdeal.ResidueField)
  | inr q =>
      exact Algebra.compHom (SeparableClosure q.asIdeal.ResidueField)
        ((algebraMap B q.asIdeal.ResidueField).comp (algebraMap R B))

instance compatibleResidueField_isSepClosed (R B : Type u)
    [CommRing R] [CommRing B] (i : PrimeSpectrum R ⊕ PrimeSpectrum B) :
    IsSepClosed (compatibleResidueField R B i) := by
  cases i <;> dsimp only [compatibleResidueField] <;> infer_instance

end Ladic
