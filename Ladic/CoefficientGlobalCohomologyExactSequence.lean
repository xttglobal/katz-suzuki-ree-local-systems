/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.TorsionFreeCoefficientGlobalCohomologyNaturality
import Ladic.SheafCohomologyExactSequence
import Ladic.ModuleSheafExact
import Ladic.ModuleForgetNatIsoAddEquiv

/-! The long exact sequence for the module-valued coefficient RΓ. The
accepted natural comparison with Ext-defined Sheaf.H transports its
connecting map and exactness. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem addEquivExactTransport
    {A B C A' B' C' : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    [AddGroup A'] [AddGroup B'] [AddGroup C']
    (eA : A ≃+ A') (eB : B ≃+ B') (eC : C ≃+ C')
    (f : A → B) (g : B → C) (f' : A' → B') (g' : B' → C')
    (hf : ∀ x, eB (f x) = f' (eA x))
    (hg : ∀ y, eC (g y) = g' (eB y))
    (h : Function.Exact f' g') : Function.Exact f g := by
  intro y
  constructor
  · intro hy
    have hy' : g' (eB y) = 0 := by rw [← hg, hy, map_zero]
    obtain ⟨x', hx'⟩ := (h (eB y)).mp hy'
    refine ⟨eA.symm x', eB.injective ?_⟩
    rw [hf, AddEquiv.apply_symm_apply, hx']
  · rintro ⟨x, rfl⟩
    apply eC.injective
    rw [map_zero, hg, hf]
    exact h.apply_apply_eq_zero (eA x)

variable (L : Type u) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] (X : Scheme.{u})

def coefficientGlobalCohomologyExtAddEquiv
    (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (i : ℕ) :
    (largeCoefficientGlobalCohomology L X i).obj M ≃+
      Sheaf.H ((SheafOfModules.toSheaf (largeCoefficientRing X L)).obj M) i :=
  moduleForgetNatIsoAddEquiv (largeCoefficientGlobalCohomology L X i)
    (SheafOfModules.toSheaf (largeCoefficientRing X L) ⋙
      Sheaf.functorH.{u+1,u+1} (ProEt.topology X) i)
    (torsionFreeGlobalCohomologyForgetNatIso L X i) M

theorem coefficientGlobalCohomologyForget_naturality
    {M N : SheafOfModules.{u+1} (largeCoefficientRing X L)} (f : M ⟶ N)
    (i : ℕ) (x : (largeCoefficientGlobalCohomology L X i).obj M) :
    coefficientGlobalCohomologyExtAddEquiv L X N i
        ((largeCoefficientGlobalCohomology L X i).map f x) =
      Sheaf.H.map ((SheafOfModules.toSheaf (largeCoefficientRing X L)).map f) i
        (coefficientGlobalCohomologyExtAddEquiv L X M i x) :=
  moduleForgetNatIsoAddEquiv_naturality (largeCoefficientGlobalCohomology L X i)
    (SheafOfModules.toSheaf (largeCoefficientRing X L) ⋙
      Sheaf.functorH.{u+1,u+1} (ProEt.topology X) i)
    (torsionFreeGlobalCohomologyForgetNatIso L X i) f x

variable (S : ShortComplex (SheafOfModules.{u+1} (largeCoefficientRing X L)))
  (hS : S.ShortExact)

def coefficientGlobalCohomologyBoundary (i : ℕ) :
    (largeCoefficientGlobalCohomology L X i).obj S.X₃ →+
      (largeCoefficientGlobalCohomology L X (i+1)).obj S.X₁ :=
  (coefficientGlobalCohomologyExtAddEquiv L X S.X₁ (i+1)).symm.toAddMonoidHom.comp
    ((sheafCohomologyBoundary
      (S.map (SheafOfModules.toSheaf (largeCoefficientRing X L)))
      ((moduleToSheaf_shortExact_iff (largeCoefficientRing X L) S).mpr hS) i).comp
        (coefficientGlobalCohomologyExtAddEquiv L X S.X₃ i).toAddMonoidHom)

include hS in
theorem coefficientGlobalCohomology_exact_at_middle (i : ℕ) :
    Function.Exact ((largeCoefficientGlobalCohomology L X i).map S.f)
      ((largeCoefficientGlobalCohomology L X i).map S.g) :=
  addEquivExactTransport
    (coefficientGlobalCohomologyExtAddEquiv L X S.X₁ i)
    (coefficientGlobalCohomologyExtAddEquiv L X S.X₂ i)
    (coefficientGlobalCohomologyExtAddEquiv L X S.X₃ i)
    ((largeCoefficientGlobalCohomology L X i).map S.f)
    ((largeCoefficientGlobalCohomology L X i).map S.g)
    (Sheaf.H.map ((SheafOfModules.toSheaf (largeCoefficientRing X L)).map S.f) i)
    (Sheaf.H.map ((SheafOfModules.toSheaf (largeCoefficientRing X L)).map S.g) i)
    (coefficientGlobalCohomologyForget_naturality L X S.f i)
    (coefficientGlobalCohomologyForget_naturality L X S.g i)
    (sheafCohomology_exact_at_middle _
      ((moduleToSheaf_shortExact_iff (largeCoefficientRing X L) S).mpr hS) i)

theorem coefficientGlobalCohomology_exact_at_quotient (i : ℕ) :
    Function.Exact ((largeCoefficientGlobalCohomology L X i).map S.g)
      (coefficientGlobalCohomologyBoundary L X S hS i) := by
  apply addEquivExactTransport
    (coefficientGlobalCohomologyExtAddEquiv L X S.X₂ i)
    (coefficientGlobalCohomologyExtAddEquiv L X S.X₃ i)
    (coefficientGlobalCohomologyExtAddEquiv L X S.X₁ (i+1))
    ((largeCoefficientGlobalCohomology L X i).map S.g)
    (coefficientGlobalCohomologyBoundary L X S hS i)
    (Sheaf.H.map ((SheafOfModules.toSheaf (largeCoefficientRing X L)).map S.g) i)
    (sheafCohomologyBoundary (S.map (SheafOfModules.toSheaf (largeCoefficientRing X L)))
      ((moduleToSheaf_shortExact_iff (largeCoefficientRing X L) S).mpr hS) i)
    (coefficientGlobalCohomologyForget_naturality L X S.g i)
  · intro y
    exact AddEquiv.apply_symm_apply _ _
  · exact sheafCohomology_exact_at_quotient _
      ((moduleToSheaf_shortExact_iff (largeCoefficientRing X L) S).mpr hS) i

theorem coefficientGlobalCohomology_exact_at_boundary (i : ℕ) :
    Function.Exact (coefficientGlobalCohomologyBoundary L X S hS i)
      ((largeCoefficientGlobalCohomology L X (i+1)).map S.f) := by
  apply addEquivExactTransport
    (coefficientGlobalCohomologyExtAddEquiv L X S.X₃ i)
    (coefficientGlobalCohomologyExtAddEquiv L X S.X₁ (i+1))
    (coefficientGlobalCohomologyExtAddEquiv L X S.X₂ (i+1))
    (coefficientGlobalCohomologyBoundary L X S hS i)
    ((largeCoefficientGlobalCohomology L X (i+1)).map S.f)
    (sheafCohomologyBoundary (S.map (SheafOfModules.toSheaf (largeCoefficientRing X L)))
      ((moduleToSheaf_shortExact_iff (largeCoefficientRing X L) S).mpr hS) i)
    (Sheaf.H.map ((SheafOfModules.toSheaf (largeCoefficientRing X L)).map S.f) (i+1))
  · intro x
    exact AddEquiv.apply_symm_apply _ _
  · exact coefficientGlobalCohomologyForget_naturality L X S.f (i+1)
  · exact sheafCohomology_exact_at_boundary _
      ((moduleToSheaf_shortExact_iff (largeCoefficientRing X L) S).mpr hS) i

end Ladic
