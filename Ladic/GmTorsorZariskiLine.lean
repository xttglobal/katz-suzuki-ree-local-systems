/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorZariskiAffineLine
public import Ladic.GmTorsorZariskiOpenIso
public import Ladic.SchemeRankOneIsoDescent

/-! Every structural pro-etale multiplicative torsor has a Zariski line
bundle. Affine algebraization, open restriction and geometric gluing
supply the local bases; none is a hypothesis. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] schemeOpenOverWeakSheafify schemeOpenOverLocallyBijective

/-- Rank-one bases on any affine scheme, transported from its canonical
spectrum isomorphism. -/
theorem gmTorsorZariski_exists_rankOneLocalGenerators_of_isAffine
    (X : Scheme.{u}) [IsAffine X]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X)) :
    ∃ q : (gmTorsorZariskiModule X P).LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ ∀ i, (q.generators i).I = PUnit.{u+1} := by
  let j := X.isoSpec.inv
  let Q := proetaleTorsorRestriction j P
  obtain ⟨q, hq, _, hI⟩ := gmTorsorZariskiAffine_exists_rankOneLocalGenerators Γ(X, ⊤) Q
  have h : ∃ q : ((gmTorsorZariskiModule X P).restrict j).LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ ∀ i, (q.generators i).I = PUnit.{u+1} :=
    moduleSheaf_rankOneLocalGenerators_of_iso
      (gmTorsorZariskiRestrictionIso j P).symm ⟨q, hq, hI⟩
  exact scheme_rankOneLocalGenerators_of_restrictIso j (gmTorsorZariskiModule X P) h

/-- Every structural multiplicative torsor gives singleton local bases on the
scheme's Zariski module category, for an arbitrary scheme. -/
theorem gmTorsorZariski_exists_rankOneLocalGenerators (X : Scheme.{u})
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X)) :
    ∃ q : (gmTorsorZariskiModule X P).LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ ∀ i, (q.generators i).I = PUnit.{u+1} := by
  apply scheme_exists_rankOneLocalGenerators_of_openCover (gmTorsorZariskiModule X P)
    (fun U : X.affineOpens => (U : X.Opens)) (iSup_affineOpens_eq_top X)
  intro U
  let V : X.Opens := U
  letI : IsAffine V.toScheme := U.property
  exact moduleSheaf_rankOneLocalGenerators_of_iso
    (gmTorsorZariskiRestrictionIso V.ι P).symm
    (gmTorsorZariski_exists_rankOneLocalGenerators_of_isAffine V.toScheme
      (proetaleTorsorRestriction V.ι P))

/-- The associated module is locally free. The preceding theorem retains
the stronger assertion that every local basis has rank one. -/
theorem gmTorsorZariski_isLocallyFree (X : Scheme.{u})
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X)) :
    (gmTorsorZariskiModule X P).IsLocallyFree := by
  obtain ⟨q, hq, _⟩ := gmTorsorZariski_exists_rankOneLocalGenerators X P
  letI : q.IsLocallyFreeData := hq
  exact q.isLocallyFree

end Ladic
