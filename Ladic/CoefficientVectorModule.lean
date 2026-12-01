/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PadicCoefficientSystem
public import Ladic.CoveringModule
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Topology.Algebra.Module.Equiv

/-! Continuous vector-valued coefficient modules on the pro-etale site.
Scalars act diagonally. Linear automorphisms act on the values of sections;
these are sheaf morphisms, rather than untopologized group packages. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} {K : Type u} [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (r : ℕ)

def coefficientVectorDiagonal : K →+* (Fin r → K) :=
  RingHom.pi (fun _ => RingHom.id K)

theorem coefficientVectorDiagonal_continuous : Continuous (coefficientVectorDiagonal r (K := K)) :=
  continuous_pi (fun _ => continuous_id)

def coefficientVectorRingMap : coefficientRing X K ⟶ coefficientRing X (Fin r → K) :=
  coefficientRingHom X (coefficientVectorDiagonal r) (coefficientVectorDiagonal_continuous r)

def coefficientVectorModule : SheafOfModules.{u} (coefficientRing X K) :=
  (SheafOfModules.restrictScalars (coefficientVectorRingMap (X := X) (K := K) r)).obj
    (SheafOfModules.unit (coefficientRing X (Fin r → K)))

def coveringVectorModule (U : X.ProEt) : SheafOfModules.{u} (coefficientRing X K) :=
  (SheafOfModules.restrictScalars (coefficientVectorRingMap (X := X) (K := K) r)).obj
    (coveringModule (coefficientRing X (Fin r → K)) U)

def coefficientVectorValues (e : (Fin r → K) ≃L[K] (Fin r → K))
    {T : Type u} [TopologicalSpace T] (s : C(T, Fin r → K)) : C(T, Fin r → K) :=
  ⟨fun x => e (s x), e.continuous.comp s.continuous⟩

def coveringVectorValues (U : X.ProEt) (e : (Fin r → K) ≃L[K] (Fin r → K)) :
    coveringVectorModule (K := K) r U ⟶ coveringVectorModule (K := K) r U where
  val.app V := by
    let M := (coveringVectorModule (K := K) r U).val.obj V
    letI : Module (C(V.unop.left, K)) M := M.isModule
    exact @ModuleCat.ofHom (C(V.unop.left, K)) _ M M _ M.isModule _ M.isModule {
      toFun := fun s => coefficientVectorValues r e s
      map_add' := by
        intro s t
        let s' : C((U ⨯ V.unop).left, Fin r → K) := s
        let t' : C((U ⨯ V.unop).left, Fin r → K) := t
        apply ContinuousMap.ext
        intro x
        change e (s' x + t' x) = e (s' x) + e (t' x)
        exact e.map_add _ _
      map_smul' := by
        intro c s
        let s' : C((U ⨯ V.unop).left, Fin r → K) := s
        apply ContinuousMap.ext
        intro x
        change e (c ((prod.snd : U ⨯ V.unop ⟶ V.unop).left x) • s' x) =
          c ((prod.snd : U ⨯ V.unop ⟶ V.unop).left x) • e (s' x)
        exact e.map_smul _ _ }
  val.naturality {V W} f := by
    ext s
    apply ContinuousMap.ext
    intro x
    rfl

theorem coveringVectorValues_one (U : X.ProEt) :
    coveringVectorValues (K := K) r U 1 = 𝟙 _ := by
  ext V s
  apply ContinuousMap.ext
  intro x
  rfl

theorem coveringVectorValues_mul (U : X.ProEt)
    (e f : (Fin r → K) ≃L[K] (Fin r → K)) :
    coveringVectorValues r U (e * f) = coveringVectorValues r U f ≫ coveringVectorValues r U e := by
  ext V s
  apply ContinuousMap.ext
  intro x
  rfl

def coveringVectorValuesAut (U : X.ProEt) (e : (Fin r → K) ≃L[K] (Fin r → K)) :
    Aut (coveringVectorModule (K := K) r U) where
  hom := coveringVectorValues r U e
  inv := coveringVectorValues r U e⁻¹
  hom_inv_id := by rw [← coveringVectorValues_mul, inv_mul_cancel, coveringVectorValues_one]
  inv_hom_id := by rw [← coveringVectorValues_mul, mul_inv_cancel, coveringVectorValues_one]

def coveringVectorValuesAction (U : X.ProEt) :
    ((Fin r → K) ≃L[K] (Fin r → K)) →* Aut (coveringVectorModule (K := K) r U) where
  toFun := coveringVectorValuesAut r U
  map_one' := Iso.ext (coveringVectorValues_one r U)
  map_mul' e f := Iso.ext (coveringVectorValues_mul r U e f)

def coveringVectorDeckAction {G : Type*} [Group G] (U : X.ProEt) (a : G →* Aut U) :
    G →* Aut (coveringVectorModule (K := K) r U) :=
  (Functor.mapAut (X := coveringModule (coefficientRing X (Fin r → K)) U)
    (SheafOfModules.restrictScalars (coefficientVectorRingMap (X := X) (K := K) r))).comp
    (coveringGroupAction (coefficientRing X (Fin r → K)) U a)

theorem coveringVectorValues_deck_commute {G : Type*} [Group G]
    (U : X.ProEt) (a : G →* Aut U) (g : G)
    (e : (Fin r → K) ≃L[K] (Fin r → K)) :
    Commute (coveringVectorValuesAut r U e) (coveringVectorDeckAction (K := K) r U a g) := by
  apply Iso.ext
  ext V s
  apply ContinuousMap.ext
  intro x
  rfl

end Ladic
