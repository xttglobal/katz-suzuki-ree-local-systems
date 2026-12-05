/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossFillingSource
import SuzukiTamePathFillingSource
import Ladic.FiberFunctorIsoTopology
import Ladic.FiniteEtaleArithmeticQuotientTopology
import SuzukiOrdinaryGrossFillingSource
import Full.SuzukiIntegration.TamePath

/-! Fill the finite Gross candidate by the ordinary one-puncture inertia
theorem. All comparisons of the two punctured curves, their local
fields, and their pointed fundamental groups are explicit. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Changing the étale path conjugates a loop. Its image in the
kernel of any group homomorphism is therefore path independent. -/
private theorem path_kernel_iff {V : Type*} [Category V] {X Y : V} {H : Type*} [Group H]
    (g : Aut Y →* H) (a b : X ≅ Y) (s : Aut X) :
    g (Aut.autMulEquivOfIso a s) = 1 ↔ g (Aut.autMulEquivOfIso b s) = 1 := by
  let t : Aut Y := a.symm ≪≫ b
  have h : a ≪≫ t = b := by
    apply Iso.ext
    exact a.hom_inv_id_assoc _
  have hc (z : Aut Y) : Aut.autMulEquivOfIso t z = t * z * t⁻¹ := by
    apply Iso.ext
    change t.inv ≫ z.hom ≫ t.hom = t.inv ≫ z.hom ≫ t.hom
    rfl
  rw [←h,pathAut_trans,hc,map_mul,map_mul,map_inv]
  constructor
  · intro he
    rw [he,mul_one,mul_inv_cancel]
  · intro he
    have eq := congrArg (fun v => (g t)⁻¹ * v * g t) he
    simpa [mul_assoc] using eq

local notation "k" => GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
    (P : PublishedSuzukiCover n C.value) (subgroup : ConnectedRegularCoverSubgroup)
local notation "Dgm" => closureKummerRigidityDiagram n C K subgroup
local notation "deck" => closureKummerDeck n C K
local notation "gross" => closureGrossQuotient n C P
local notation "iZero" => closureTameInertia n C K
local instance freeGrossFillingInst0 : Algebra k (closureAlgebraicCore n C) := closureCoreConstants n C

theorem closureGrossFilling_of_affineInertia_free (normal : NormalOpenFundamentalSurjectivity)
    (boundary : AffineBoundaryInertiaGeneration) : closureGrossFilling n C K P subgroup := by
  intro unramified
  letI : TopologicalSpace (G n) := ⊥
  letI : DiscreteTopology (G n) := ⟨rfl⟩
  let f := (gross).comp (Dgm).cover
  have cont : Continuous f := (torsorFiberMonodromy_continuous _ P.Y P.action P.p P.regular).comp
    ((fiberFunctorIso_aut_continuous (eqToIso (congrArg finiteEtaleGeometricFiber K.point.property))).comp
      (finiteEtaleBaseChangeFundamentalGroupMap_continuous (kummerCover k n).hom K.point.val))
  have op : IsOpen f.ker.carrier := cont.isOpen_preimage {1} (isOpen_discrete _)
  obtain ⟨j,alg,hj,fixes⟩ := closureTameBoundaryChart n C
  have ker : (Dgm).fill.ker ≤ f.ker := by
    apply boundary j alg K.point.val f.ker inferInstance op
    intro path s
    let a := Aut.autMulEquivOfIso path (inverseBoundaryLoop j s)
    obtain ⟨down,t,ht⟩ := closureTamePath_image_free n C K subgroup j hj fixes path s
    let localLoop := chartInertiaToGeometric («k» := k) (wildInverseCoordinate («k» := k))⁻¹
      (ChartInertia.preserving (B := LaurentSeries k) C.value) t
    have hk : (deck) ((Dgm).cover a) = 1 := by
      rw [←DFunLike.congr_fun (Dgm).overCover a]
      exact ((Dgm).identify a).property
    change (Dgm).cover a = Aut.autMulEquivOfIso down localLoop at ht
    rw [ht] at hk
    have hk' : t ∈ ((deck).comp iZero).ker := (path_kernel_iff (deck) down K.path localLoop).mp hk
    have hu : (gross) (Aut.autMulEquivOfIso K.path localLoop) = 1 := unramified ⟨t,hk'⟩
    change (gross) ((Dgm).cover a) = 1
    rw [ht]
    exact (path_kernel_iff (gross) K.path down localLoop).mp hu
  obtain ⟨g,hg⟩ := finiteActionExtension (Dgm).fill f (inverseKummerFundamental_onto k normal K.point.val) ker
  refine ⟨g,MonoidHom.ext fun a => ?_⟩
  let u := (Dgm).identify.symm a
  have he := (DFunLike.congr_fun (Dgm).overCover u).symm
  change (Dgm).cover u = ((Dgm).identify ((Dgm).identify.symm a)).val at he
  rw [MulEquiv.apply_symm_apply] at he
  exact (DFunLike.congr_fun hg u).trans (congrArg (gross) he)

/-- On every published marked Suzuki cover the finite affine extension
exists. The Gross-specific input is the cyclic tame inertia order in
the published cover. The ordinary curve theorem has no group, Kummer
map, degree, or finite sheaf in its statement. -/
theorem closureGrossAffineExtension_of_affineInertia_free
    (normal : NormalOpenFundamentalSurjectivity) (boundary : AffineBoundaryInertiaGeneration)
    (ramification : LaurentKummerRamification) :
    ∃ gA : FiniteEtaleFundamentalGroup (closureKummerAffinePoint n C K) →* G n,
      gA.comp (Dgm).fillKernel = (gross).comp (deck).ker.subtype := by
  letI := closure_extends_laurent n C
  have tame := suzukiKummerBranchInputs («k» := k) C.value C.dense n K.path K.action K.point K.regular
    ramification P.Y P.action P.p P.regular (P.tame K.path)
  exact closureGrossFilling_of_affineInertia_free n C K P subgroup normal boundary tame.1

end Suzuki.GrossMonodromy

/-! Generated copy for `Full/SuzukiIntegration`: the declarations above are those of `SuzukiOrdinaryGrossFillingSource.lean` with `CompleteValuationTheory` / `IsometricAutomorphismExtension` removed and the `_free` replacements threaded through (suffix `_free`). -/
