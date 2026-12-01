/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualLaurentInertiaGlobalDiagram
public import Ree.DegreeDLocalEnd
public import Ladic.SurjectiveRepresentationInvariants

/-! Linear representations of the global fiber-functor group and Laurent
inertia. The local endomorphism-invariant dimension is two by the
original Borel representation and the surjective inertia quotient. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open Representation Module
set_option backward.isDefEq.respectTransparency false

private theorem representation_comp_factorization
    {k G H I B V : Type*} [CommRing k] [Group G] [Group H] [Group I] [Group B]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (α : H →* G) (β : I →* H) (δ : B →* G) (γ : I →* B)
    (h : α.comp β = δ.comp γ) :
    (ρ.comp α).comp β = (ρ.comp δ).comp γ :=
  congrArg (fun φ : I →* G => ρ.comp φ) h

variable (n : ℕ) {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
local instance degreeDFieldFintype : Fintype (ReeField n) := Fintype.ofFinite _

def reeActualGlobalDegreeDLinearRepresentation :
    Representation E (reeFreeGeometricFundamentalGroup n) (Fin (D n) → E) :=
  (Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n)).comp
    (reeFreeGeometricMonodromy n)

def reeActualLaurentDegreeDLinearRepresentation :
    Representation E (ReeLaurentAbsoluteGaloisGroup n) (Fin (D n) → E) :=
  (reeActualGlobalDegreeDLinearRepresentation (E := E) n).comp
    (reeLaurentInertiaToGlobalFundamentalGroup n)

theorem reeActualLaurentDegreeDLinearRepresentation_borel :
    reeActualLaurentDegreeDLinearRepresentation (E := E) n =
      ((Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n)).comp
        (matrixGroupBorel n)).comp (reeLaurentInertiaQuotient n) := by
  change (((Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n)).comp
    (reeFreeGeometricMonodromy n)).comp
      (reeLaurentInertiaToGlobalFundamentalGroup n)) = _
  exact representation_comp_factorization
    (Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n))
    (reeFreeGeometricMonodromy n) (reeLaurentInertiaToGlobalFundamentalGroup n)
    (matrixGroupBorel n) (reeLaurentInertiaQuotient n)
    (reeLaurentInertiaToGlobalFundamentalGroup_quotient n)

theorem reeActualLaurentDegreeDLocalEnd_finrank (hn : 1 ≤ n) :
    finrank E (Representation.invariants (Representation.linHom
      (reeActualLaurentDegreeDLinearRepresentation (E := E) n)
      (reeActualLaurentDegreeDLinearRepresentation (E := E) n))) = 2 := by
  rw [reeActualLaurentDegreeDLinearRepresentation_borel]
  rw [Ladic.representationLinHomInvariants_comp_surjective _ _
    (reeLaurentInertiaQuotient n) (reeLaurentInertiaQuotient_surjective n)]
  exact matrixDegreeDRep_borel_hom_invariants_finrank (E := E) n hn

end Ree.RationalEquationField
