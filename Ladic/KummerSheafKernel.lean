/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerSheafStructure
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.RingTheory.RootsOfUnity.Basic

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v r
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section General
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{r})

/-- The nth-power morphism on the unit sheaf. -/
def ringUnitsPower (n : ℕ) : ringUnitsSheaf R ⟶ ringUnitsSheaf R :=
  ObjectProperty.homMk {
    app U := AddCommGrpCat.ofHom (powMonoidHom (α := (R.obj.obj U)ˣ) n).toAdditive
    naturality {U V} f := by
      ext a
      let a' : Additive ((R.obj.obj U)ˣ) := a
      change Additive.ofMul ((Units.map (R.obj.map f).hom.toMonoidHom a'.toMul) ^ n) =
        Additive.ofMul (Units.map (R.obj.map f).hom.toMonoidHom (a'.toMul ^ n))
      exact congrArg (Additive.ofMul : (R.obj.obj V)ˣ → Additive ((R.obj.obj V)ˣ))
        (map_pow (Units.map (R.obj.map f).hom.toMonoidHom) a'.toMul n).symm }

/-- Roots of unity as the categorical kernel of nth power. -/
def ringRootsOfUnitySheaf (n : ℕ) : Sheaf J Ab.{r} := kernel (ringUnitsPower R n)

def ringRootsOfUnityInclusion (n : ℕ) :
    ringRootsOfUnitySheaf R n ⟶ ringUnitsSheaf R := kernel.ι (ringUnitsPower R n)

instance ringRootsOfUnityInclusion_mono (n : ℕ) :
    Mono (ringRootsOfUnityInclusion R n) := by
  unfold ringRootsOfUnityInclusion
  infer_instance

theorem ringRootsOfUnityInclusion_power (n : ℕ) :
    ringRootsOfUnityInclusion R n ≫ ringUnitsPower R n = 0 :=
  kernel.condition _

/-- The concrete additive kernel of power consists exactly of nth roots
of unity in the ring; this applies also to n=0. -/
def unitsPowerKernelEquiv (A : CommRingCat.{r}) (n : ℕ) :
    (powMonoidHom (α := Aˣ) n).toAdditive.ker ≃+ Additive (rootsOfUnity n A) where
  toFun a := Additive.ofMul ⟨a.val.toMul, by
    rw [mem_rootsOfUnity]
    exact a.property⟩
  invFun a := ⟨Additive.ofMul a.toMul.val, by
    exact (mem_rootsOfUnity n a.toMul.val).mp a.toMul.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Evaluating the sheaf kernel gives the usual group of roots of unity
in the section ring. This is proved by preservation of kernels, not by
defining a replacement cohomology or assuming a Kummer sequence. -/
def ringRootsOfUnitySectionsIso (n : ℕ) (U : Cᵒᵖ) :
    (ringRootsOfUnitySheaf R n).obj.obj U ≅
      AddCommGrpCat.of (Additive (rootsOfUnity n (R.obj.obj U))) := by
  let E : Sheaf J Ab.{r} ⥤ Ab.{r} :=
    sheafToPresheaf J Ab.{r} ⋙ (evaluation Cᵒᵖ Ab.{r}).obj U
  let f : E.obj (ringUnitsSheaf R) ⟶ E.obj (ringUnitsSheaf R) :=
    E.map (ringUnitsPower R n)
  exact PreservesKernel.iso E (ringUnitsPower R n) ≪≫
    (kernelIsKernel f).conePointUniqueUpToIso (AddCommGrpCat.kernelIsLimit f) ≪≫
    (unitsPowerKernelEquiv (R.obj.obj U) n).toAddCommGrpIso

end General

def proetaleMultiplicativePower (X : Scheme.{u}) (n : ℕ) :
    proetaleMultiplicativeGroup X ⟶ proetaleMultiplicativeGroup X :=
  ringUnitsPower (proetaleStructureRing X) n

def proetaleRootsOfUnity (X : Scheme.{u}) (n : ℕ) : Sheaf (ProEt.topology X) Ab.{u} :=
  ringRootsOfUnitySheaf (proetaleStructureRing X) n

def proetaleRootsOfUnityInclusion (X : Scheme.{u}) (n : ℕ) :
    proetaleRootsOfUnity X n ⟶ proetaleMultiplicativeGroup X :=
  ringRootsOfUnityInclusion (proetaleStructureRing X) n

instance proetaleRootsOfUnityInclusion_mono (X : Scheme.{u}) (n : ℕ) :
    Mono (proetaleRootsOfUnityInclusion X n) := by
  unfold proetaleRootsOfUnityInclusion
  infer_instance

theorem proetaleMultiplicativePower_app (X : Scheme.{u}) (n : ℕ) (U : X.ProEt)
    (a : Γ(U.left, ⊤)ˣ) :
    (proetaleMultiplicativePower X n).hom.app (op U) (Additive.ofMul a) =
      Additive.ofMul (a ^ n) := rfl

/-- Pointwise identification for the pro-etale root-of-unity sheaf. -/
def proetaleRootsOfUnitySectionsIso (X : Scheme.{u}) (n : ℕ) (U : X.ProEt) :
    (proetaleRootsOfUnity X n).obj.obj (op U) ≅
      AddCommGrpCat.of (Additive (rootsOfUnity n Γ(U.left, ⊤))) :=
  ringRootsOfUnitySectionsIso (proetaleStructureRing X) n (op U)

end Ladic
