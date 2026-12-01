/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveRationalKummer
public import Ladic.RationalGmTateRepresentation

/-! Representation intertwining for automorphisms over the geometric coefficient
field. This does not assert arithmetic twist compatibility. -/

public noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]

theorem properCubicRationalKummerEquiv_intertwines
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3)
    (e : Aut (properCubicScheme n s hs))
    (he : e.hom ≫ properCubicStructure n s hs = properCubicStructure n s hs) :
    (properCubicRationalKummerEquiv n s hs ℓ hℓ3).toLinearMap.comp
        (ellAdicRationalAutRepresentation ℓ (properCubicScheme n s hs) e) =
      (rationalGmTateRepresentation (properCubicScheme n s hs) ℓ e).comp
        (properCubicRationalKummerEquiv n s hs ℓ hℓ3).toLinearMap := by
  have hi : e.inv ≫ properCubicStructure n s hs = properCubicStructure n s hs :=
    (congrArg (fun f => e.inv ≫ f) he.symm).trans
      ((Category.assoc e.inv e.hom (properCubicStructure n s hs)).symm.trans
        ((congrArg (fun f => f ≫ properCubicStructure n s hs) e.inv_hom_id).trans
          (Category.id_comp (properCubicStructure n s hs))))
  exact (congrArg
    (fun f => (properCubicRationalKummerEquiv n s hs ℓ hℓ3).toLinearMap.comp f)
    (ellAdicRationalAutRepresentation_eq_pullback (properCubicScheme n s hs) ℓ e)).trans
    ((properCubicRationalKummerEquiv_pullback e.inv hi ℓ hℓ3).trans
      (congrArg (fun f => f.comp (properCubicRationalKummerEquiv n s hs ℓ hℓ3).toLinearMap)
        (rationalGmTateRepresentation_eq_pullback (properCubicScheme n s hs) ℓ e).symm))

end Ree.InfinityChart
