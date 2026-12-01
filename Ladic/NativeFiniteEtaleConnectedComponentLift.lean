/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Connected.Clopen

/-! Connected components of Noetherian finite étale covers, including the
selected geometric-point factorization and lifts of every geometric point of
the connected target. These are scheme morphisms. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Set TopologicalSpace
universe u

theorem nativeNoetherian_connectedComponent_isOpen
    {T : Type u} [TopologicalSpace T] [NoetherianSpace T] (z : T) :
    IsOpen (connectedComponent z) := by
  let S : Set (Set T) :=
    {W | W ∈ irreducibleComponents T ∧ Disjoint W (connectedComponent z)}
  have hfin : S.Finite := NoetherianSpace.finite_irreducibleComponents.subset
    (fun _ h => h.1)
  have heq : (connectedComponent z)ᶜ = ⋃ W ∈ S, W := by
    ext y
    constructor
    · intro hy
      have hd : Disjoint (irreducibleComponent y) (connectedComponent z) := by
        apply Set.disjoint_left.mpr
        intro x hx hxz
        have hyx : y ∈ connectedComponent x :=
          isIrreducible_irreducibleComponent.2.isPreconnected.subset_connectedComponent
            hx mem_irreducibleComponent
        rw [← connectedComponent_eq hxz] at hyx
        exact hy hyx
      exact Set.mem_iUnion.mpr ⟨irreducibleComponent y,
        Set.mem_iUnion.mpr ⟨⟨irreducibleComponent_mem_irreducibleComponents y, hd⟩,
          mem_irreducibleComponent⟩⟩
    · intro hy
      obtain ⟨W, hy⟩ := Set.mem_iUnion.mp hy
      obtain ⟨hW, hyW⟩ := Set.mem_iUnion.mp hy
      exact fun hyz => Set.disjoint_left.mp hW.2 hyW hyz
  have hc : IsClosed (connectedComponent z)ᶜ := by
    rw [heq]
    exact hfin.isClosed_biUnion fun W hW =>
      isClosed_of_mem_irreducibleComponents W hW.1
  exact isClosed_compl_iff.mp hc

def nativeConnectedComponentOpen (Z : Scheme.{u}) [NoetherianSpace Z]
    (z : Z) : Z.Opens :=
  ⟨connectedComponent z, nativeNoetherian_connectedComponent_isOpen z⟩

theorem nativeConnectedComponentOpen_connected (Z : Scheme.{u})
    [NoetherianSpace Z] (z : Z) :
    ConnectedSpace (nativeConnectedComponentOpen Z z).toScheme :=
  Subtype.connectedSpace isConnected_connectedComponent

theorem nativeConnectedComponentOpen_closedImmersion (Z : Scheme.{u})
    [NoetherianSpace Z] (z : Z) :
    IsClosedImmersion (nativeConnectedComponentOpen Z z).ι := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [Scheme.Opens.range_ι]
  exact isClosed_connectedComponent

theorem nativeConnectedComponentOpen_surjective
    {Z Y : Scheme.{u}} [NoetherianSpace Z] [ConnectedSpace Y]
    (h : Z ⟶ Y) [IsFinite h] [Etale h] (z : Z) :
    Surjective ((nativeConnectedComponentOpen Z z).ι ≫ h) := by
  let U := nativeConnectedComponentOpen Z z
  letI : IsClosedImmersion U.ι := nativeConnectedComponentOpen_closedImmersion Z z
  let f := U.ι ≫ h
  have hc : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  have ho : IsOpen (Set.range f) := by
    simpa only [Set.image_univ] using f.isOpenMap Set.univ isOpen_univ
  have hn : (Set.range f).Nonempty :=
    ⟨f ⟨z, mem_connectedComponent⟩, ⟨⟨z, mem_connectedComponent⟩, rfl⟩⟩
  exact ⟨Set.range_eq_univ.mp (IsClopen.eq_univ ⟨hc, ho⟩ hn)⟩

theorem nativeSurjectiveFinite_geometricPoint_lift
    {C Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (f : C ⟶ Y) [IsFinite f] [Surjective f]
    (q : Spec (.of Ω) ⟶ Y) :
    ∃ r : Spec (.of Ω) ⟶ C, r ≫ f = q := by
  let P := pullback f q
  let s : P ⟶ Spec (.of Ω) := pullback.snd f q
  letI : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨x, hx⟩ := s.surjective (IsLocalRing.closedPoint Ω)
  obtain ⟨w, hw⟩ := nonempty_inter_closedPoints
    (Z := (Set.univ : Set P)) ⟨x, Set.mem_univ x⟩ isClosed_univ.isLocallyClosed
  let a : Spec (.of Ω) ⟶ P := pointOfClosedPoint s w hw.2
  have ha : a ≫ s = 𝟙 _ := pointOfClosedPoint_comp s w hw.2
  refine ⟨a ≫ pullback.fst f q, ?_⟩
  calc
    (a ≫ pullback.fst f q) ≫ f = a ≫ (s ≫ q) := by
      rw [Category.assoc, pullback.condition]
    _ = q := by rw [← Category.assoc, ha, Category.id_comp]

theorem nativeFiniteEtale_connectedComponent_geometricLift
    {Z Y : Scheme.{u}} [NoetherianSpace Z] [ConnectedSpace Y]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (h : Z ⟶ Y) [IsFinite h] [Etale h]
    (z : Spec (.of Ω) ⟶ Z) :
    ∃ (C : Scheme.{u}) (i : C ⟶ Z),
      ConnectedSpace C ∧ IsFinite i ∧ Etale i ∧
      IsFinite (i ≫ h) ∧ Etale (i ≫ h) ∧ Surjective (i ≫ h) ∧
      (∃ zC : Spec (.of Ω) ⟶ C, zC ≫ i = z) ∧
      ∀ q : Spec (.of Ω) ⟶ Y, ∃ qC : Spec (.of Ω) ⟶ C, qC ≫ i ≫ h = q := by
  let U := nativeConnectedComponentOpen Z (z (IsLocalRing.closedPoint Ω))
  letI : IsClosedImmersion U.ι := nativeConnectedComponentOpen_closedImmersion Z _
  letI : Surjective (U.ι ≫ h) := nativeConnectedComponentOpen_surjective h _
  have hz : Set.range z ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨a, rfl⟩
    change z a ∈ connectedComponent (z (IsLocalRing.closedPoint Ω))
    rw [Subsingleton.elim a (IsLocalRing.closedPoint Ω)]
    exact mem_connectedComponent
  refine ⟨U.toScheme, U.ι, nativeConnectedComponentOpen_connected Z _,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨IsOpenImmersion.lift U.ι z hz, IsOpenImmersion.lift_fac U.ι z hz⟩, ?_⟩
  intro q
  obtain ⟨qC, hqC⟩ := nativeSurjectiveFinite_geometricPoint_lift (U.ι ≫ h) q
  exact ⟨qC, hqC⟩

end Ladic
