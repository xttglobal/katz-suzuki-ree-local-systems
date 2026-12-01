/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientVectorModule
public import Ladic.CharacterLocal

/-! The associated vector coefficient sheaf as equivariant continuous
sections on a finite pro-etale torsor. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u w
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} {K : Type u} [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] {G : Type w} [Group G]
  (r : ℕ) {U : X.ProEt} (a : G →* Aut U)
  (ρ : G →* ((Fin r → K) ≃L[K] (Fin r → K)))

def associatedVectorAction : G →* Aut (coveringVectorModule (K := K) r U) where
  toFun g := coveringVectorValuesAction r U (ρ g) * coveringVectorDeckAction r U a g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, map_mul, map_mul]
    exact (coveringVectorValues_deck_commute r U a g (ρ h)).mul_mul_mul_comm _ _

variable [Finite G]

def associatedVectorSheaf : SheafOfModules.{u} (coefficientRing X K) :=
  invariantSheaf (associatedVectorAction r a ρ)

def associatedVectorSheafι :
    associatedVectorSheaf r a ρ ⟶ coveringVectorModule (K := K) r U :=
  invariantSheafι (associatedVectorAction r a ρ)

def associatedVectorSection (V : X.ProEt)
    (s : (associatedVectorSheaf r a ρ).val.obj (Opposite.op V)) :
    C((U ⨯ V).left, Fin r → K) :=
  (associatedVectorSheafι r a ρ).val.app (Opposite.op V) s

theorem associatedVectorSection_equivariance (V : X.ProEt)
    (s : (associatedVectorSheaf r a ρ).val.obj (Opposite.op V)) (g : G) :
    coefficientVectorValues r (ρ g) ((associatedVectorSection r a ρ V s).comp
      (prod.map (a g).inv (𝟙 V)).left.base.hom) = associatedVectorSection r a ρ V s := by
  have h := invariantSheafι_fixed (associatedVectorAction r a ρ) g
  exact congrArg (fun f => (show C((U ⨯ V).left, Fin r → K) from
    f.val.app (Opposite.op V) s)) h

variable [IsIso (proetaleDeckMap a)] {V : X.ProEt} (f : V ⟶ U)

def localAssociatedVectorFunction (t : C(V.left, Fin r → K)) :
    C((U ⨯ V).left, Fin r → K) :=
  localCoefficientGlue a f (fun g => coefficientVectorValues r (ρ g) t)

theorem localAssociatedVectorFunction_on_graph (t : C(V.left, Fin r → K))
    (g : G) (x : V.left) :
    localAssociatedVectorFunction r a ρ f t ((localDeckGraph a f g).left x) = ρ g (t x) :=
  congrArg (fun s : C(V.left, Fin r → K) => s x) (localCoefficientGlue_comp a f _ g)

theorem localAssociatedVectorFunction_equivariant (t : C(V.left, Fin r → K)) (h : G) :
    coefficientVectorValues r (ρ h) ((localAssociatedVectorFunction r a ρ f t).comp
      (prod.map (a h).inv (𝟙 V)).left.base.hom) = localAssociatedVectorFunction r a ρ f t := by
  apply localCoefficient_ext a f
  intro g
  ext x i
  have he := congrArg (fun z => z.left x) (localDeckGraph_comp_action a f g h)
  change (prod.map (a h).inv (𝟙 V)).left ((localDeckGraph a f g).left x) = _ at he
  change (ρ h (localAssociatedVectorFunction r a ρ f t
      ((prod.map (a h).inv (𝟙 V)).left ((localDeckGraph a f g).left x)))) i =
    (localAssociatedVectorFunction r a ρ f t ((localDeckGraph a f g).left x)) i
  rw [he, localAssociatedVectorFunction_on_graph, localAssociatedVectorFunction_on_graph]
  have hr := congrArg (fun e : (Fin r → K) ≃L[K] (Fin r → K) => e (t x))
    (show ρ h * ρ (h⁻¹ * g) = ρ g by rw [← map_mul]; simp)
  exact congrFun hr i

end Ladic
