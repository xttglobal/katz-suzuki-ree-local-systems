/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FaithfullyFlatColimit
public import Ladic.FiniteEtaleTensorFamily
public import Mathlib.CategoryTheory.Limits.Constructions.Filtered

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.CoproductsFromFiniteFiltered
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R] {ι : Type u} (A : ι → CommAlgCat.{u} R)
  (hA : ∀ i, FaithfullyFlatEtaleProperty R (A i))

include hA in
/-- An arbitrary tensor family of faithfully flat étale algebras is a
small filtered colimit of faithfully flat étale algebras. -/
theorem coproduct_isIndEtale_faithfullyFlat :
    IsIndEtale R ↑(∐ A) ∧ Module.FaithfullyFlat R ↑(∐ A) := by
  let F := liftToFinsetObj (Discrete.functor A)
  have hF (s : Finset (Discrete ι)) : FaithfullyFlatEtaleProperty R (F.obj s) :=
    finite_coproduct_faithfullyFlat_etale R _ (fun i => hA i.val.as)
  haveI (s : Finset (Discrete ι)) : Module.FaithfullyFlat R (F.obj s) := (hF s).2
  haveI := commAlg_faithfullyFlat_filtered_colimit R F
  let e : colimit F ≅ ∐ A :=
    colimit.isoColimitCocone ⟨_, isColimitFiniteSubproductsCocone A⟩
  exact ⟨⟨Finset (Discrete ι), inferInstance, inferInstance, F, fun s => (hF s).1, ⟨e⟩⟩,
    Module.FaithfullyFlat.of_linearEquiv R ↑(colimit F) (CommAlgCat.algEquivOfIso e).symm.toLinearEquiv⟩

/-- Each original algebra has its specified structural map to the constructed tensor family. -/
noncomputable def etaleTensorFamily_map (i : ι) : A i →ₐ[R] ↑(∐ A) := (Sigma.ι A i).hom

end Ladic
