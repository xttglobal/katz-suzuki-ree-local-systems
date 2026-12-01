/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgBaseChange
public import Ladic.IndEtaleWeaklyEtale

@[expose] public section
open CategoryTheory CategoryTheory.Limits TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R]

/-- Transport the ind-étale presentation along an algebra equivalence. -/
theorem indEtale_of_algEquiv {S T : Type u} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (e : S ≃ₐ[R] T) (h : IsIndEtale R S) : IsIndEtale R T := by
  obtain ⟨J, hJ, hfiltered, F, hF, ⟨i⟩⟩ := h
  letI := hJ
  exact ⟨J, hJ, hfiltered, F, hF, ⟨i ≪≫ CommAlgCat.isoMk e⟩⟩

/-- Base change of an ind-étale algebra, with the tensor-product presentation constructed. -/
theorem indEtale_baseChange (S T : Type u) [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (h : IsIndEtale R S) : IsIndEtale T (T ⊗[R] S) := by
  obtain ⟨J, hJ, hfiltered, F, hF, ⟨e⟩⟩ := h
  letI := hJ
  haveI := hfiltered
  haveI := hF
  refine ⟨J, hJ, hfiltered, F ⋙ commAlgBaseChange R T, ?_, ?_⟩
  · intro j
    exact inferInstanceAs (Algebra.Etale T (T ⊗[R] F.obj j))
  · exact ⟨(preservesColimitIso (commAlgBaseChange R T) F).symm ≪≫
      (commAlgBaseChange R T).mapIso e⟩

end Ladic
