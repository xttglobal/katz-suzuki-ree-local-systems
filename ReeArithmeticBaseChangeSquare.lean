/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometricExactSequence
import Ladic.AffineLineBaseChange

/-! Application of the geometric–arithmetic fundamental exact sequence
to the coefficient extension of Katz's parameter line. The published
input concerns arbitrary affine schemes over a field. See the Stacks
Project, Lemma 58.14.3 (Tag 0BTX). -/
noncomputable section
namespace Katz
open CategoryTheory AlgebraicGeometry Ladic

/-- Middle exactness of the geometric fundamental sequence, restricted
to affine schemes. The geometric fibre is required to be connected and
the square is required to be Cartesian. -/
def AffineGeometricFundamentalExactness : Prop :=
  ∀ {k Ω K : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    [Field K] [IsAlgClosed K] {X Y : Scheme} [IsAffine X] [ConnectedSpace Y]
    (i : Y ⟶ X) (s : Y ⟶ Spec (.of Ω)) (p : X ⟶ Spec (.of k)),
    IsPullback i s p (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) →
    ∀ y : Spec (.of K) ⟶ Y,
      (finiteEtaleBaseChangeFundamentalGroupMap i y).range =
        (finiteEtaleBaseChangeFundamentalGroupMap p (y ≫ i)).ker

/-- Existence of étale paths on a connected scheme, including pairs
of geometric points whose algebraically closed fields differ.
Stacks, Tag 0BNB (Galois category), with Tags 0BN4 and 0BMV (fibre
functors are isomorphic); SGA 1, Exposé V, §5. -/
def ConnectedGeometricPointPaths : Prop :=
  ∀ {X : Scheme} [ConnectedSpace X] {K L : Type} [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L]
    (x : Spec (.of K) ⟶ X) (y : Spec (.of L) ⟶ X),
    Nonempty (finiteEtaleGeometricFiber x ≅ finiteEtaleGeometricFiber y)

end Katz
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Polynomial
open Ree.DefiningField
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {K : Type} [Field K] [IsAlgClosed K]

theorem fourierDefiningFieldSquare : IsPullback (reeAffineDefiningFieldProjection n)
    (Spec.map (CommRingCat.ofHom (C : LaurentTower.Constants n →+* Polynomial _)))
    (reeAffineStructureMap n) (Spec.map (CommRingCat.ofHom (algebraMap (FieldOf n) (LaurentTower.Constants n)))) :=
  affineLineBaseChange_isPullback _

theorem fourierDefiningFieldExact (standard : AffineGeometricFundamentalExactness)
    (y : Spec (.of K) ⟶ Spec (.of (Polynomial (LaurentTower.Constants n)))) :
    (finiteEtaleBaseChangeFundamentalGroupMap (reeAffineDefiningFieldProjection n) y).range =
      (finiteEtaleBaseChangeFundamentalGroupMap (reeAffineStructureMap n)
        (y ≫ reeAffineDefiningFieldProjection n)).ker := by
  letI : ConnectedSpace (Spec (.of (Polynomial (LaurentTower.Constants n)))) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (Polynomial (LaurentTower.Constants n))))
  exact standard _ _ _ fourierDefiningFieldSquare y

end Ree.RationalEquationField
