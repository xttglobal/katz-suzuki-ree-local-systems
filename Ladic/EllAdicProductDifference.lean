/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.InverseTowerDifferenceSheaf
public import Ladic.EllAdicConstantLimit
public import Ladic.EllAdicFiniteSectionsSurjective

/-! The ell-adic coefficient sheaf occurs in the short exact
product-difference sequence of finite cyclic constant coefficient sheaves.
Surjectivity is proved on every object's sections, and hence on H⁰. -/

@[expose] public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.Abelian
universe u
namespace Ladic
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

/-- The first object is the same lifted `X.ellAdicSheaf p` used by Mathlib
to define ell-adic cohomology. The remaining objects are countable products
of the finite constant sheaves. -/
def ellAdicProductDifferenceComplex : ShortComplex (Sheaf (ProEt.topology X) Ab.{u + 1}) :=
  inverseTowerDifferenceComplex (ellAdicFiniteConstantSystem X p) (ellAdicConstantCone X p)

theorem ellAdicProductDifference_shortExact :
    (ellAdicProductDifferenceComplex X p).ShortExact :=
  inverseTowerDifferenceSheaf_shortExact (ProEt.topology X)
    (ellAdicFiniteConstantSystem X p) (ellAdicConstantCone X p)
    (ellAdicConstantConeIsLimit X p)
    (fun n U => ellAdicFiniteConstantSystem_sections_surjective X p
      (homOfLE (Nat.le_succ n)).op U)

/-- The first map has precisely the previously verified coefficient reductions
as its projections. -/
@[reassoc]
theorem ellAdicProductDifference_inclusion_π (n : ℕ) :
    (ellAdicProductDifferenceComplex X p).f ≫
      Pi.π (fun n : ℕ => (ellAdicFiniteConstantSystem X p).obj (op n)) n =
        (ellAdicConstantCone X p).π.app (op n) :=
  inverseTowerConeInclusion_π _ _ n

@[reassoc]
theorem ellAdicProductDifference_π (n : ℕ) :
    (ellAdicProductDifferenceComplex X p).g ≫
      Pi.π (fun n : ℕ => (ellAdicFiniteConstantSystem X p).obj (op n)) n =
        Pi.π _ n - Pi.π _ (n + 1) ≫
          (ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op :=
  inverseTowerDifference_π _ n

/-- The recursive solution works on all site objects; no connectedness or
properness assumption is necessary for this coefficient statement. -/
theorem ellAdicProductDifference_sections_surjective (U : X.ProEtᵒᵖ) :
    Function.Surjective ((ellAdicProductDifferenceComplex X p).g.hom.app U) := by
  let E := sheafToPresheaf (ProEt.topology X) Ab.{u + 1} ⋙
    (CategoryTheory.evaluation X.ProEtᵒᵖ Ab.{u + 1}).obj U
  have h : Epi (E.map (inverseTowerDifference (ellAdicFiniteConstantSystem X p))) :=
    inverseTowerDifference_epi_after_evaluation E (ellAdicFiniteConstantSystem X p)
      (fun n => ellAdicFiniteConstantSystem_sections_surjective X p
        (homOfLE (Nat.le_succ n)).op U)
  exact (AddCommGrpCat.epi_iff_surjective _).mp h

theorem ellAdicProductDifference_hZero_surjective :
    Function.Surjective (Sheaf.H.map.{u + 1, u + 1}
      (ellAdicProductDifferenceComplex X p).g 0) :=
  sheafHZero_map_surjective_of_terminal (proetaleIdentityIsTerminal X) _
    (ellAdicProductDifference_sections_surjective X p _)

/-- The exact lifting statement required by the Ext long exact sequence,
with its constant-integer source. -/
theorem ellAdicProductDifference_hom_surjective :
    Function.Surjective (fun f :
      (constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶
        (ellAdicProductDifferenceComplex X p).X₂ =>
      f ≫ (ellAdicProductDifferenceComplex X p).g) := by
  intro f
  obtain ⟨x, hx⟩ := ellAdicProductDifference_hZero_surjective X p
    (Ext.addEquiv₀.symm f)
  refine ⟨Ext.addEquiv₀ x, ?_⟩
  calc
    Ext.addEquiv₀ x ≫ (ellAdicProductDifferenceComplex X p).g =
        Ext.addEquiv₀ (Sheaf.H.map.{u + 1, u + 1}
          (ellAdicProductDifferenceComplex X p).g 0 x) :=
      (Sheaf.H.addEquiv₀_map _ x).symm
    _ = f := by rw [hx, AddEquiv.apply_symm_apply]

end Ladic
