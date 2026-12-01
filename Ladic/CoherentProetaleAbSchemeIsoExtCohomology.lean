/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoherentCoefficientPushforwardAbTerminalSections
import Ladic.RepresentedRightDerivedExactFunctorTransport

/-! The constant-integer source and terminal sections on the original
pro-etale sites supply the ordinary represented square. Consequently the
all-degree Ext map agrees with the right-derived terminal-sections
transport for a scheme Iso. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}}

def proetaleAbIntegerDirectImageSource (f : X ⟶ Y) :
    constantIntegerSheaf (J := ProEt.topology Y) ⟶
      (proetaleAbPushforward f).obj
        (constantIntegerSheaf (J := ProEt.topology X)) :=
  continuousIntegerDirectImageSource
    (J := ProEt.topology Y) (K := ProEt.topology X) (proetaleBaseChange f)

theorem proetaleAbIntegerDirectImage_represented_square (f : X ⟶ Y) :
    (constantIntCoyonedaSectionsIso (ProEt.topology X)
      (proetaleIdentityIsTerminal X)).hom ≫
        (proetaleAbPushforwardGlobalSectionsIso f).inv =
      exactFunctorCoyonedaTransport (proetaleAbPushforward f)
        (proetaleAbIntegerDirectImageSource f) ≫
      Functor.whiskerLeft (proetaleAbPushforward f)
        (constantIntCoyonedaSectionsIso (ProEt.topology Y)
          (proetaleIdentityIsTerminal Y)).hom := by
  apply NatTrans.ext
  funext M
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro q
  change (proetaleAbPushforwardGlobalSectionsIso f).inv.app M
      ((constantIntCoyonedaSectionsIso (ProEt.topology X)
        (proetaleIdentityIsTerminal X)).hom.app M q) =
    (constantIntCoyonedaSectionsIso (ProEt.topology Y)
      (proetaleIdentityIsTerminal Y)).hom.app ((proetaleAbPushforward f).obj M)
        (proetaleAbIntegerDirectImageSource f ≫ (proetaleAbPushforward f).map q)
  exact (continuousIntegerDirectImageSource_terminal_transport
    (J := ProEt.topology Y) (K := ProEt.topology X) (proetaleBaseChange f)
    (proetaleIdentityIsTerminal Y)
    (IsTerminal.isTerminalObj (proetaleBaseChange f) (ProEt.mk (𝟙 Y))
      (proetaleIdentityIsTerminal Y)) (proetaleIdentityIsTerminal X) M q).symm

theorem proetaleAbSchemeIsoExtCohomology_transport
    (e : X ≅ Y) (M : Sheaf (ProEt.topology X) Ab.{u+1}) (n : ℕ) (x : M.H n) :
    sheafCohomologyRightDerivedSectionsAddEquiv
      (ProEt.topology Y) (proetaleIdentityIsTerminal Y)
      ((proetaleAbPushforward e.hom).obj M) n
      (exactFunctorSourceExtTransport (proetaleAbPushforward e.hom)
        (proetaleAbIntegerDirectImageSource e.hom) M n x) =
    (((proetaleAbPushforwardGlobalSectionsIso e.hom).inv.rightDerived n).app M ≫
      (exactPrecompRightDerivedIso (proetaleAbPushforward e.hom)
        ((sheafSections (ProEt.topology Y) Ab.{u+1}).obj
          (op (ProEt.mk (𝟙 Y)))) n).inv.app M)
      (sheafCohomologyRightDerivedSectionsAddEquiv
        (ProEt.topology X) (proetaleIdentityIsTerminal X) M n x) := by
  exact representedExtRightDerived_sourceExactFunctor
    (proetaleAbPushforward e.hom) (proetaleAbIntegerDirectImageSource e.hom)
    ((sheafSections (ProEt.topology X) Ab.{u+1}).obj (op (ProEt.mk (𝟙 X))))
    ((sheafSections (ProEt.topology Y) Ab.{u+1}).obj (op (ProEt.mk (𝟙 Y))))
    (constantIntCoyonedaSectionsIso (ProEt.topology X) (proetaleIdentityIsTerminal X))
    (constantIntCoyonedaSectionsIso (ProEt.topology Y) (proetaleIdentityIsTerminal Y))
    (proetaleAbPushforwardGlobalSectionsIso e.hom).inv
    (proetaleAbIntegerDirectImage_represented_square e.hom) n M x

end Ladic
