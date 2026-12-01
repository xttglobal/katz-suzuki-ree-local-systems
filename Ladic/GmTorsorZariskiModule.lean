/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.GmTorsorZariskiModuleCoefficients
public import Ladic.AffineGmTorsorSmallSections
public import Ladic.ZariskiAffineSmallSections
public import Ladic.SmallModuleSheaf

/-! A scheme module associated to every structural pro-etale Gm torsor. Affine
algebraization proves section smallness, and Zariski separatedness propagates
it to arbitrary opens. Shrinking preserves the section modules and restrictions
up to the displayed linear equivalence. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u})
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))

/-- The associated module on Zariski opens, with scheme coefficients but
still in the large universe. -/
def gmTorsorZariskiLargeModule : SheafOfModules.{u+1} X.ringCatSheaf :=
  (proetaleZariskiNativeModuleRestriction X).obj (proetaleTorsorAssociatedLine X P)

/-- All its sections are small, by proved affine algebraization and the
sheaf separatedness on the affine-open covering family. -/
instance gmTorsorZariskiLargeModule_sections_small (U : X.Opensᵒᵖ) :
    Small.{u} ((gmTorsorZariskiLargeModule X P).val.obj U) := by
  apply zariskiModule_sections_small_of_affine X X.ringCatSheaf
    (gmTorsorZariskiLargeModule X P) _ U.unop
  intro V hV
  letI : IsAffine (ProEt.mk V.ι).left := hV
  exact proetaleTorsorAssociatedLine_sections_small_of_affine X P (ProEt.mk V.ι)

/-- The associated O_X-module. Its sections have the same linear content as
the original associated pro-etale line, without a supplied smallness or
geometric comparison hypothesis. -/
def gmTorsorZariskiModule : X.Modules :=
  smallModuleSheaf (gmTorsorZariskiLargeModule X P)

/-- The small section module is canonically linearly equivalent to the
original associated-line sections with the scalar action. -/
def gmTorsorZariskiSectionEquiv (U : X.Opens) :
    (gmTorsorZariskiModule X P).val.obj (op U) ≃ₗ[Γ(X, U)]
      (gmTorsorZariskiLargeModule X P).val.obj (op U) :=
  smallModulePresheafEquiv (gmTorsorZariskiLargeModule X P).val (op U)

/-- Section equivalences commute with the original pro-etale restrictions
along open inclusions, not with stipulated replacement maps. -/
theorem gmTorsorZariskiSectionEquiv_naturality {U V : X.Opens} (f : U ⟶ V)
    (x : (gmTorsorZariskiModule X P).val.obj (op V)) :
    gmTorsorZariskiSectionEquiv X P U ((gmTorsorZariskiModule X P).val.map f.op x) =
      (proetaleTorsorAssociatedLine X P).val.map ((opensToProetale X).map f).op
        (gmTorsorZariskiSectionEquiv X P V x) :=
  smallModulePresheafEquiv_naturality (gmTorsorZariskiLargeModule X P).val f.op x

end Ladic
