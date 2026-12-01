/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricModuleSectionIso

/-! Evaluate restriction maps before specializing the module sheaf. This
keeps coefficient restriction and geometric sections separate in the
kernel's definitional comparisons. -/

@[expose] public noncomputable section
universe u v w
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

/-- Coefficient restriction preserves the underlying restriction map,
also when its result is evaluated in an unrelated type. -/
theorem proetaleZariskiNativeRestriction_evaluate
    (X : Scheme.{u})
    (N : SheafOfModules.{v} (frameCoefficientRing (largeProetaleStructureRing X)))
    {U V : X.Opens} (f : U ⟶ V)
    (x : ((proetaleZariskiNativeModuleRestriction X).obj N).val.obj (op V))
    {T : Type w} (q : N.val.obj (op (ProEt.mk U.ι)) → T)
    (y : N.val.obj (op (ProEt.mk U.ι)))
    (h : N.val.map ((opensToProetale X).map f).op x = y) :
    q (((proetaleZariskiNativeModuleRestriction X).obj N).val.map f.op x) = q y :=
  congrArg q ((proetaleZariskiNativeModuleRestriction_map X N f x).trans h)

end Ladic
