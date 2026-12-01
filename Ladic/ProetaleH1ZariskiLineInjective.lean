/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorZariskiRecoveryIso
public import Ladic.GmTorsorZariskiLine
public import Ladic.ProetaleH1LineInjective

/-! Ext-defined H1(Gm) injects into isomorphism classes of rank-one scheme
modules. Recovery, and not an assumed Picard comparison, reflects equality
of the original cohomology classes. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] schemeOpenOverWeakSheafify schemeOpenOverLocallyBijective

attribute [local irreducible] gmTorsorZariskiRecoveryIso schemeModuleProetaleRealization

variable (X : Scheme.{u})

/-- An isomorphism of the constructed geometric lines recovers an
equivariant map between the original structural torsors. Such maps are
automatically isomorphisms by the torsor laws. -/
def proetaleTorsorHomOfZariskiLineIso
    (P Q : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))
    (e : gmTorsorZariskiModule X P ≅ gmTorsorZariskiModule X Q) :
    AbelianSheafTorsor.Hom P Q :=
  proetaleTorsorHomOfAssociatedLineIso X P Q
    ((gmTorsorZariskiRecoveryIso X P).symm ≪≫
      (schemeModuleProetaleRealization X).mapIso e ≪≫
        gmTorsorZariskiRecoveryIso X Q)

/-- The scheme module of a cohomology class. -/
def proetaleH1ZariskiLine
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) : X.Modules :=
  gmTorsorZariskiModule X
    (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X) x)

/-- Every line in the image has singleton local bases in the scheme's
module category. -/
theorem proetaleH1ZariskiLine_rankOne
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) :
    ∃ q : (proetaleH1ZariskiLine X x).LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ ∀ i, (q.generators i).I = PUnit.{u+1} :=
  gmTorsorZariski_exists_rankOneLocalGenerators X
    (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X) x)

/-- Geometric line isomorphism reflects equality in the Ext-defined
cohomology group. -/
theorem proetaleH1ZariskiLine_class_eq_of_iso
    (x y : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1)
    (e : proetaleH1ZariskiLine X x ≅ proetaleH1ZariskiLine X y) : x = y :=
  proetaleH1FiberTorsor_class_eq_of_hom X (largeProetaleMultiplicativeGroup X) x y
    (proetaleTorsorHomOfZariskiLineIso X _ _ e)

theorem proetaleH1ZariskiLine_isomorphic_iff
    (x y : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) :
    Nonempty (proetaleH1ZariskiLine X x ≅ proetaleH1ZariskiLine X y) ↔ x = y := by
  constructor
  · rintro ⟨e⟩
    exact proetaleH1ZariskiLine_class_eq_of_iso X x y e
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- The target is the scheme-module isomorphism quotient. -/
def proetaleH1ZariskiLineIsoClass
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) :
    Quotient (isIsomorphicSetoid X.Modules) :=
  Quotient.mk _ (proetaleH1ZariskiLine X x)

theorem proetaleH1ZariskiLineIsoClass_injective :
    Function.Injective (proetaleH1ZariskiLineIsoClass X) := by
  intro x y h
  obtain ⟨e⟩ := Quotient.exact h
  exact proetaleH1ZariskiLine_class_eq_of_iso X x y e

end Ladic
