/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.Sites.Continuous

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v r
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Maps from a fixed ring into global functions are represented by its
affine spectrum. This is the Γ–Spec adjunction. -/
def globalFunctionsCoyonedaIso (R : CommRingCat.{u}) :
    Scheme.Γ ⋙ coyoneda.obj (op R) ≅ yoneda.obj (Spec R) :=
  NatIso.ofComponents (fun U =>
    ((opEquiv (op (Scheme.Γ.obj U)) (op R)).symm.trans
      (ΓSpec.adjunction.homEquiv U.unop (op R))).toIso) (by
    intro U V f
    ext g
    exact ΓSpec.adjunction.homEquiv_naturality_left f.unop g.op)

/-- Global regular functions form a ring-valued sheaf on the big pro-etale
site. Subcanonicity and Γ–Spec prove descent. -/
def proetaleGlobalFunctionsSheaf : Sheaf proetaleTopology CommRingCat.{u} :=
  ⟨Scheme.Γ, fun R =>
    Presieve.isSheaf_iso proetaleTopology (globalFunctionsCoyonedaIso R).symm
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
        (yoneda.obj (Spec R)))⟩

/-- The structure-ring sheaf on the small pro-etale site. Its sections
on U are Γ(U,⊤), with restriction given by the scheme morphism. -/
def proetaleStructureRing (X : Scheme.{u}) :
    Sheaf (ProEt.topology X) CommRingCat.{u} :=
  ((ProEt.forget X ⋙ Over.forget X).sheafPushforwardContinuous
    CommRingCat (ProEt.topology X) proetaleTopology).obj proetaleGlobalFunctionsSheaf

section Units
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

local instance : CommGrpCat.toAddCommGrp.{r}.IsEquivalence :=
  commGroupAddCommGroupEquivalence.isEquivalence_functor

/-- Additive notation for the multiplicative group of a ring. All three
functors preserve limits: forgetting to commutative monoids, taking units,
and the additive/multiplicative equivalence. -/
abbrev ringUnitsAdditiveFunctor : CommRingCat.{r} ⥤ Ab.{r} :=
  forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp

/-- The multiplicative-group abelian sheaf of a ring sheaf. -/
def ringUnitsSheaf (R : Sheaf J CommRingCat.{r}) : Sheaf J Ab.{r} :=
  ⟨R.obj ⋙ ringUnitsAdditiveFunctor.{r},
    Presheaf.isSheaf_comp_of_isSheaf J R.obj ringUnitsAdditiveFunctor.{r} R.property⟩

end Units

/-- The multiplicative group on the pro-etale site, in additive notation
so that its kernels and cohomology use the abelian-sheaf APIs. -/
def proetaleMultiplicativeGroup (X : Scheme.{u}) : Sheaf (ProEt.topology X) Ab.{u} :=
  ringUnitsSheaf (proetaleStructureRing X)

theorem proetaleMultiplicativeGroup_obj (X : Scheme.{u}) (U : X.ProEt) :
    (proetaleMultiplicativeGroup X).obj.obj (op U) =
      AddCommGrpCat.of (Additive Γ(U.left, ⊤)ˣ) := rfl

theorem proetaleMultiplicativeGroup_map (X : Scheme.{u}) {U V : X.ProEt}
    (f : V ⟶ U) (a : Γ(U.left, ⊤)ˣ) :
    (proetaleMultiplicativeGroup X).obj.map f.op (Additive.ofMul a) =
      Additive.ofMul (Units.map f.left.appTop.hom.toMonoidHom a) := rfl

end Ladic
