/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteEtaleBoundaryExactness
import Full.Etale.OverSite

/-! # The open/closed exact sequence on the big étale site

We prove `Katz.AnalyticSite.EtaleFinitePointOpenClosedExactness`: for an open immersion
`j : U ⟶ Y` whose complement is a finite set of rational points `s i : Spec k ⟶ Y`
(closed immersions, `k` algebraically closed), and any abelian group `Λ`, the sequence
`0 → j_!Λ → Λ → ∏ s_{i*}Λ → 0` of abelian sheaves on `Scheme.etaleTopology.over Y`
(with the library's maps) is short exact (Stacks 095L).

The proof is elementary: sections of the three sheaves are locally constant, constants
are detected by the sheaf of locally constant functions, étale maps are open and the
fibres over the points `s i` are closed embeddings. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Opposite Katz.FullEtale
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

local notation "K(" X ")" => Scheme.etaleTopology.over X

/-! ### The boundary restriction on constants -/
section Boundary
variable {k : Type} [Field k] [IsSepClosed k] {Y : Scheme.{0}} (s : Spec (.of k) ⟶ Y)
  (Λ : Ab.{1})

theorem boundaryRestriction_toSheafify :
    toSheafify K(Y) ((Functor.const (Over Y)ᵒᵖ).obj Λ) ≫ (finiteBoundaryRestriction s Λ).hom =
      ((Over.map s).op.ranAdjunction Ab.{1}).unit.app ((Functor.const (Over Y)ᵒᵖ).obj Λ) ≫
        (Over.map s).op.ran.map
          (toSheafify K(Spec (.of k)) ((Functor.const (Over (Spec (.of k)))ᵒᵖ).obj Λ)) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    ((sheafificationAdjunction K(Y) Ab.{1}).comp
      (reductionAdjunction (Over.map s) K(Spec (.of k)) K(Y) Ab.{1}))
    (((Over.map s).op.ranAdjunction Ab.{1}).comp
      (sheafificationAdjunction K(Spec (.of k)) Ab.{1}))
    ((Functor.const (Over Y)ᵒᵖ).obj Λ)
  simp only [Adjunction.comp_unit_app, sheafificationAdjunction_unit_app] at h
  simp only [finiteBoundaryRestriction, reductionConstantIso]
  exact h

theorem boundaryRestriction_const (T : Over Y) (c : ToType Λ) :
    ranEval s ((constantSheaf K(Spec (.of k)) Ab.{1}).obj Λ).obj T
      ((finiteBoundaryRestriction s Λ).hom.app (op T)
        ((toSheafify K(Y) ((Functor.const (Over Y)ᵒᵖ).obj Λ)).app (op T) c)) =
    (toSheafify K(Spec (.of k)) ((Functor.const (Over (Spec (.of k)))ᵒᵖ).obj Λ)).app
      (op (fib s T)) c := by
  have e := ConcreteCategory.congr_hom
    (congr_app (boundaryRestriction_toSheafify s Λ) (op T)) c
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at e
  erw [e, ranEval_ranMap, ranEval_unit]
  rfl

end Boundary

/-! ### Extension by zero on constants -/
section Open
variable {U Y : Scheme.{0}} (j : U ⟶ Y) [IsOpenImmersion j] (Λ : Ab.{1})

/-- The unit of the open extension adjunction at the constant sheaf on `Over (Over.mk j)`. -/
def iota (W : Over (Over.mk j)) :=
  ((openExtensionSheafAdjunction.{1, 0, 1} (Over.mk j) (algebraicOpen_subterminal j) K(Y)).unit.app
    ((constantSheaf (K(Y).over (Over.mk j)) Ab.{1}).obj Λ)).hom.app (op W)

theorem iota_eq (W : Over (Over.mk j))
    (e : ToType (((constantSheaf (K(Y).over (Over.mk j)) Ab.{1}).obj Λ).obj.obj (op W))) :
    iota j Λ W e = (toSheafify K(Y) (openExtensionPresheaf (Over.mk j)
      (algebraicOpen_subterminal j) ((constantSheaf (K(Y).over (Over.mk j)) Ab.{1}).obj Λ).obj)).app
        (op W.left) ((openExtensionRestrictionIso (Over.mk j) (algebraicOpen_subterminal j)
          ((constantSheaf (K(Y).over (Over.mk j)) Ab.{1}).obj Λ).obj).inv.app (op W) e) := by
  rfl

theorem supportToConstant_iota (W : Over (Over.mk j)) (c : ToType Λ) :
    ((supportToConstant K(Y) (Over.mk j) (algebraicOpen_subterminal j)).app Λ).hom.app
        (op W.left)
      (iota j Λ W ((toSheafify (K(Y).over (Over.mk j))
        ((Functor.const (Over (Over.mk j))ᵒᵖ).obj Λ)).app (op W) c)) =
    (toSheafify K(Y) ((Functor.const (Over Y)ᵒᵖ).obj Λ)).app (op W.left) c := by
  let adj := supportedConstantsAdj (Over.mk j) (algebraicOpen_subterminal j) K(Y)
  let fj := (supportToConstant K(Y) (Over.mk j) (algebraicOpen_subterminal j)).app Λ
  let ΛV := (constantSheaf (K(Y).over (Over.mk j)) Ab.{1}).obj Λ
  let tV := toSheafify (K(Y).over (Over.mk j)) ((Functor.const (Over (Over.mk j))ᵒᵖ).obj Λ)
  let tY := toSheafify K(Y) ((Functor.const (Over Y)ᵒᵖ).obj Λ)
  let uO := (openExtensionSheafAdjunction.{1, 0, 1} (Over.mk j) (algebraicOpen_subterminal j) K(Y)).unit.app ΛV
  have hf : adj.homEquiv _ _ fj = tY.app (op (Over.mk j)) :=
    (adj.homEquiv _ _).apply_symm_apply _
  rw [Adjunction.homEquiv_unit] at hf
  have hc := ConcreteCategory.congr_hom hf c
  simp only [adj, supportedConstantsAdj, Adjunction.comp_unit_app] at hc
  have hc' : (fj).hom.app (op (Over.mk j)) (uO.hom.app (op (Over.mk (𝟙 (Over.mk j))))
      (tV.app (op (Over.mk (𝟙 (Over.mk j)))) c)) = tY.app (op (Over.mk j)) c := hc
  let b : W ⟶ Over.mk (𝟙 (Over.mk j)) := Over.homMk W.hom
  have s1 : tV.app (op W) c = ΛV.obj.map b.op (tV.app (op (Over.mk (𝟙 (Over.mk j)))) c) :=
    NatTrans.naturality_apply tV b.op c
  change (fj).hom.app (op W.left) (uO.hom.app (op W) (tV.app (op W) c)) = tY.app (op W.left) c
  rw [s1]
  erw [NatTrans.naturality_apply uO.hom b.op]
  erw [NatTrans.naturality_apply (fj).hom]
  erw [hc']
  exact (NatTrans.naturality_apply tY b.left.op c).symm

end Open

/-! ### The main theorem -/
section Main
variable {k : Type} [Field k] [IsAlgClosed k] {U Y : Scheme.{0}} (j : U ⟶ Y)
    [IsOpenImmersion j] {ι : Type} [Finite ι] (s : ι → (Spec (.of k) ⟶ Y))
    [∀ i, IsClosedImmersion (s i)] (Λ : Ab.{1})

local notation "Λk" => (constantSheaf K(Spec (.of k)) Ab.{1}).obj Λ
local notation "ΛY" => (constantSheaf K(Y) Ab.{1}).obj Λ
local notation "toY" => toSheafify K(Y) ((Functor.const (Over Y)ᵒᵖ).obj Λ)
local notation "tok" => toSheafify K(Spec (.of k)) ((Functor.const (Over (Spec (.of k)))ᵒᵖ).obj Λ)
local notation "fj" => (supportToConstant K(Y) (Over.mk j) (algebraicOpen_subterminal j)).app Λ

include j in
omit [IsOpenImmersion j] [Finite ι] [∀ i, IsClosedImmersion (s i)] in
theorem point_cases
    (hrange : Set.range (fun i => s i (IsLocalRing.closedPoint k)) = (Set.range j)ᶜ)
    (y : Y) : y ∈ Set.range j ∨ ∃ i, y = s i (IsLocalRing.closedPoint k) := by
  by_cases h : y ∈ Set.range j
  · exact Or.inl h
  · right
    rw [← Set.mem_compl_iff, ← hrange] at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, hi.symm⟩

omit [Finite ι] [∀ i, IsClosedImmersion (s i)] in
theorem range_ne_point
    (hrange : Set.range (fun i => s i (IsLocalRing.closedPoint k)) = (Set.range j)ᶜ)
    {y : Y} (hy : y ∈ Set.range j) (i : ι) (q : Spec (.of k)) : y ≠ s i q := by
  rintro rfl
  rw [Subsingleton.elim q (IsLocalRing.closedPoint k)] at hy
  have : s i (IsLocalRing.closedPoint k) ∈ (Set.range j)ᶜ := hrange ▸ ⟨i, rfl⟩
  exact this hy

omit [Finite ι] [∀ i, IsClosedImmersion (s i)] in
theorem point_ne_point
    (hinj : Function.Injective (fun i => s i (IsLocalRing.closedPoint k)))
    {i l : ι} (hil : l ≠ i) (q : Spec (.of k)) :
    s l q ≠ s i (IsLocalRing.closedPoint k) := by
  intro h
  rw [Subsingleton.elim q (IsLocalRing.closedPoint k)] at h
  exact hil (hinj h)

/-- A constant whose boundary restriction vanishes near a boundary point is zero. -/
theorem const_eq_zero_of_boundary (i : ι) (W : Over Y) (w : W.left)
    (hw : W.hom w = s i (IsLocalRing.closedPoint k)) (c : ToType Λ)
    (h : (finiteBoundaryRestriction (s i) Λ).hom.app (op W) ((toY).app (op W) c) = 0) :
    c = 0 := by
  have e := boundaryRestriction_const (s i) Λ W c
  rw [h, map_zero] at e
  have e2 := ev_toSheafify (Spec (.of k)) Λ (fib (s i) W) c
  rw [← e, map_zero] at e2
  obtain ⟨z⟩ := fib_nonempty (s i) W w _ hw
  exact (congrArg (fun φ : C((fib (s i) W).left, Disc Λ) => φ z) e2).symm

/-- Over an object avoiding the `i`-th point, the `i`-th boundary sheaf has one section. -/
theorem boundary_eq_of_avoid (i : ι) (W : Over Y)
    (h : ∀ (w : W.left) (q : Spec (.of k)), W.hom w ≠ s i q)
    (a b : ToType ((finiteBoundaryDirectImage (s i) Λ).obj.obj (op W))) : a = b :=
  ranEval_injective (s i) (Λk).obj W
    (eq_of_isEmpty Λk (fib_isEmpty (s i) W h) _ _)

/-! #### Injectivity of `j_!Λ → Λ` -/

theorem supportToConstant_injective (T : Over Y) : Function.Injective ((fj).hom.app (op T)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let G := (supportedConstants (Over.mk j) (algebraicOpen_subterminal j) K(Y)).obj Λ
  let ΛV := (constantSheaf (K(Y).over (Over.mk j)) Ab.{1}).obj Λ
  let P := openExtensionPresheaf (Over.mk j) (algebraicOpen_subterminal j) ΛV.obj
  let R := openExtensionRestrictionIso (Over.mk j) (algebraicOpen_subterminal j) ΛV.obj
  let S : Sieve T :=
    { arrows := fun W a => G.obj.map a.op x = 0
      downward_closed := by
        intro W W' a ha b
        change G.obj.map (b ≫ a).op x = 0
        rw [op_comp, G.obj.map_comp, ConcreteCategory.comp_apply]
        rw [show G.obj.map a.op x = 0 from ha, map_zero] }
  apply Sheaf.isSeparated G T S _ x 0
  · intro W a ha
    rw [ha, map_zero]
  apply mem_of_points
  intro t
  obtain ⟨W1, a1, ⟨e1, he1⟩, het1, w1, rfl⟩ :=
    points_of_mem (Presheaf.imageSieve_mem K(Y) (toSheafify K(Y) P) (U := op T) x) t
  by_cases h : Nonempty (W1 ⟶ Over.mk j)
  · let W' : Over (Over.mk j) := supportedObject (Over.mk j) W1 h
    let e'' : ToType (ΛV.obj.obj (op W')) := R.hom.app (op W') e1
    have he'' : R.inv.app (op W') e'' = e1 :=
      ConcreteCategory.congr_hom (R.hom_inv_id_app (op W')) e1
    have h2 := (GrothendieckTopology.mem_over_iff _ _).1
      (Presheaf.imageSieve_mem (K(Y).over (Over.mk j))
        (toSheafify (K(Y).over (Over.mk j)) ((Functor.const (Over (Over.mk j))ᵒᵖ).obj Λ))
        (U := op W') e'')
    obtain ⟨W2, a2, ha2, het2, w2, hw2⟩ := points_of_mem h2 w1
    rw [Sieve.overEquiv_iff] at ha2
    obtain ⟨c, hc⟩ := ha2
    let b : Over.mk (a2 ≫ W'.hom) ⟶ W' := Over.homMk a2
    have key : G.obj.map (a2 ≫ a1).op x = iota j Λ (Over.mk (a2 ≫ W'.hom))
        ((toSheafify (K(Y).over (Over.mk j))
          ((Functor.const (Over (Over.mk j))ᵒᵖ).obj Λ)).app _ c) := by
      rw [hc, iota_eq]
      erw [op_comp, G.obj.map_comp, ConcreteCategory.comp_apply]
      erw [← he1, ← he'']
      erw [← NatTrans.naturality_apply (toSheafify K(Y) P)]
      congr 1
      exact (NatTrans.naturality_apply R.inv b.op e'').symm
    refine ⟨W2, a2 ≫ a1, ?_, ?_, w2, ?_⟩
    · change G.obj.map (a2 ≫ a1).op x = 0
      have hf := supportToConstant_iota j Λ (Over.mk (a2 ≫ W'.hom)) c
      erw [← key, NatTrans.naturality_apply (fj).hom, hx, map_zero] at hf
      have e2 := ev_toSheafify Y Λ W2 c
      erw [← hf, map_zero] at e2
      have hc0 : c = 0 := (congrArg (fun φ : C(W2.left, Disc Λ) => φ w2) e2).symm
      rw [key, hc0, map_zero, map_zero]
    · change Etale (a2.left ≫ a1.left)
      infer_instance
    · change a1.left (a2.left w2) = _
      rw [hw2]
  · have hz : IsZero (P.obj (op W1)) := by
      simpa [P, openExtensionPresheaf, openExtensionObj, h] using isZero_zero Ab.{1}
    have he0 : e1 = 0 := by
      simpa using ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) e1
    refine ⟨W1, a1, ?_, het1, w1, rfl⟩
    change G.obj.map a1.op x = 0
    erw [← he1, he0, map_zero]

/-! #### Exactness in the middle -/

theorem exact_local
    (hrange : Set.range (fun i => s i (IsLocalRing.closedPoint k)) = (Set.range j)ᶜ)
    (T : Over Y) (y : ToType ((ΛY).obj.obj (op T)))
    (hy : ∀ i, (finiteBoundaryRestriction (s i) Λ).hom.app (op T) y = 0) :
    Presheaf.imageSieve (fj).hom y ∈ K(Y) T := by
  apply mem_of_points
  intro t
  rcases point_cases j s hrange (T.hom t) with ht | ⟨i, ht⟩
  · let O : T.left.Opens := T.hom ⁻¹ᵁ j.opensRange
    have htO : t ∈ O := ht
    let a := restrι T O
    have hW : Nonempty (restr T O ⟶ Over.mk j) := by
      refine ⟨Over.homMk (IsOpenImmersion.lift j (O.ι ≫ T.hom) ?_) ?_⟩
      · rintro _ ⟨w, rfl⟩
        exact w.2
      · exact IsOpenImmersion.lift_fac _ _ _
    obtain ⟨w, hw⟩ : t ∈ Set.range a.left := (range_restrι T O).symm ▸ htO
    obtain ⟨W2, a2, ⟨c, hc⟩, het2, w2, rfl⟩ :=
      points_of_mem (Presheaf.imageSieve_mem K(Y) toY (U := op (restr T O))
        ((ΛY).obj.map a.op y)) w
    let W2' : Over (Over.mk j) := Over.mk (a2 ≫ Classical.choice hW)
    refine ⟨W2, a2 ≫ a, ⟨iota j Λ W2' ((toSheafify (K(Y).over (Over.mk j))
      ((Functor.const (Over (Over.mk j))ᵒᵖ).obj Λ)).app (op W2') c), ?_⟩, ?_, w2, ?_⟩
    · erw [supportToConstant_iota j Λ W2' c]
      erw [hc, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      rfl
    · change Etale (a2.left ≫ a.left)
      infer_instance
    · change a.left (a2.left w2) = _
      rw [hw]
  · obtain ⟨W2, a2, ⟨c, hc⟩, het2, w2, rfl⟩ :=
      points_of_mem (Presheaf.imageSieve_mem K(Y) toY (U := op T) y) t
    have hzero : (finiteBoundaryRestriction (s i) Λ).hom.app (op W2) ((toY).app (op W2) c) = 0 := by
      erw [hc, NatTrans.naturality_apply, hy i, map_zero]
    have hw2 : W2.hom w2 = s i (IsLocalRing.closedPoint k) := by
      rw [← ht, ← Over.w a2]
      rfl
    have hc0 := const_eq_zero_of_boundary s Λ i W2 w2 hw2 c hzero
    refine ⟨W2, a2, ⟨0, ?_⟩, het2, w2, rfl⟩
    rw [map_zero]
    erw [← hc, hc0, map_zero]

/-! #### Local surjectivity onto the boundary -/

theorem boundary_local
    (hinj : Function.Injective (fun i => s i (IsLocalRing.closedPoint k)))
    (hrange : Set.range (fun i => s i (IsLocalRing.closedPoint k)) = (Set.range j)ᶜ)
    (T : Over Y)
    (σ : ToType ((∏ᶜ fun i => finiteBoundaryDirectImage (s i) Λ).obj.obj (op T))) :
    Presheaf.imageSieve (Pi.lift fun i => finiteBoundaryRestriction (s i) Λ).hom σ ∈ K(Y) T := by
  let D := fun i => finiteBoundaryDirectImage (s i) Λ
  let g := Pi.lift fun i => finiteBoundaryRestriction (s i) Λ
  have gπ : ∀ (i : ι) (W : Over Y) (z : ToType ((ΛY).obj.obj (op W))),
      (Pi.π D i).hom.app (op W) (g.hom.app (op W) z) =
        (finiteBoundaryRestriction (s i) Λ).hom.app (op W) z := by
    intro i W z
    have e := congrArg (fun φ => φ.hom.app (op W)) (Pi.lift_π (fun i => finiteBoundaryRestriction (s i) Λ) i)
    exact ConcreteCategory.congr_hom e z
  apply mem_of_points
  intro t
  rcases point_cases j s hrange (T.hom t) with ht | ⟨i, ht⟩
  · let O : T.left.Opens := T.hom ⁻¹ᵁ j.opensRange
    have htO : t ∈ O := ht
    obtain ⟨w, hw⟩ : t ∈ Set.range (restrι T O).left := (range_restrι T O).symm ▸ htO
    refine ⟨restr T O, restrι T O, ⟨0, ?_⟩, inferInstance, w, hw⟩
    apply pi_sections_ext D (restr T O)
    intro l
    apply boundary_eq_of_avoid s Λ l (restr T O)
    intro v q
    exact range_ne_point j s hrange (show (restr T O).hom v ∈ Set.range j from v.2) l q
  · let σi := (Pi.π D i).hom.app (op T) σ
    let σ' := ranEval (s i) (Λk).obj T σi
    obtain ⟨z0, hz0, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := T.hom) (g := s i)
      t (IsLocalRing.closedPoint k) ht
    obtain ⟨V0, a0, ⟨c, hc⟩, het0, v0, hv0⟩ :=
      points_of_mem (Presheaf.imageSieve_mem K(Spec (.of k)) tok (U := op (fib (s i) T)) σ') z0
    have hopen : IsOpen (Set.range a0.left) := a0.left.isOpenMap.isOpen_range
    obtain ⟨O', hO', hpre⟩ :=
      (pullback.fst T.hom (s i)).isClosedEmbedding.isInducing.isOpen_iff.1 hopen
    let A : Set Y := (⋃ l ∈ {l | l ≠ i}, Set.range (s l))ᶜ
    have hA : IsOpen A := (Set.Finite.isClosed_biUnion (Set.toFinite _)
      (fun l _ => (s l).isClosedEmbedding.isClosed_range)).isOpen_compl
    let O : T.left.Opens := ⟨O' ∩ T.hom ⁻¹' A, hO'.inter (hA.preimage T.hom.continuous)⟩
    have htO : t ∈ O := by
      refine ⟨?_, ?_⟩
      · have : z0 ∈ pullback.fst T.hom (s i) ⁻¹' O' := hpre ▸ ⟨v0, hv0⟩
        rw [← hz0]
        exact this
      · simp only [A, Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        rintro l hl ⟨q, hq⟩
        exact point_ne_point s hinj hl q (hq.trans ht)
    obtain ⟨w, hw⟩ : t ∈ Set.range (restrι T O).left := (range_restrι T O).symm ▸ htO
    refine ⟨restr T O, restrι T O, ⟨(toY).app (op (restr T O)) c, ?_⟩, inferInstance, w, hw⟩
    apply pi_sections_ext D (restr T O)
    intro l
    rw [gπ]
    erw [NatTrans.naturality_apply (Pi.π D l).hom]
    by_cases hl : l = i
    · subst hl
      apply ranEval_injective (s l) (Λk).obj (restr T O)
      rw [boundaryRestriction_const]
      erw [ConcreteCategory.congr_hom (ranEval_naturality (s l) (Λk).obj (restrι T O)) σi]
      apply ev_injective (Spec (.of k)) Λ
      erw [ev_toSheafify, NatTrans.naturality_apply (ev (Spec (.of k)) Λ)]
      refine ContinuousMap.ext (fun m => ?_)
      have hm : (fibMap (s l) (restrι T O)).left m ∈ Set.range a0.left := by
        rw [← hpre]
        show pullback.fst T.hom (s l) ((fibMap (s l) (restrι T O)).left m) ∈ O'
        rw [fibMap_fst]
        exact ((pullback.fst (restr T O).hom (s l)) m).2.1
      obtain ⟨v, hv⟩ := hm
      have e := ev_toSheafify (Spec (.of k)) Λ V0 c
      erw [hc, NatTrans.naturality_apply (ev (Spec (.of k)) Λ)] at e
      have hev := congrArg (fun φ : C(V0.left, Disc Λ) => φ v) e
      change _ = (show C((fib (s l) T).left, Disc Λ) from
        (ev (Spec (.of k)) Λ).app (op (fib (s l) T)) σ') ((fibMap (s l) (restrι T O)).left m)
      rw [← hv]
      exact hev.symm
    · apply boundary_eq_of_avoid s Λ l (restr T O)
      intro v q hvq
      have hA' : (restr T O).hom v ∈ A := v.2.2
      apply hA'
      simp only [Set.mem_iUnion]
      exact ⟨l, hl, q, hvq.symm⟩

/-! #### Assembly -/

theorem supportToConstant_comp_boundary_eq_zero
    (hrange : Set.range (fun i => s i (IsLocalRing.closedPoint k)) = (Set.range j)ᶜ)
    (i : ι) : fj ≫ finiteBoundaryRestriction (s i) Λ = 0 := by
  let adj := supportedConstantsAdj (Over.mk j) (algebraicOpen_subterminal j) K(Y)
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  have hf : adj.homEquiv _ _ fj = (toY).app (op (Over.mk j)) :=
    (adj.homEquiv _ _).apply_symm_apply _
  rw [hf]
  ext c
  apply boundary_eq_of_avoid s Λ i (Over.mk j)
  intro w q
  exact range_ne_point j s hrange ⟨w, rfl⟩ i q

end Main

/-- `EtaleFinitePointOpenClosedExactness` holds. -/
theorem etaleFinitePointOpenClosedExactness : EtaleFinitePointOpenClosedExactness := by
  intro k _ _ U Y j _ ι _ s _ hinj hrange Λ
  intro f g
  have zero : f ≫ g = 0 := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_π, zero_comp]
    exact supportToConstant_comp_boundary_eq_zero j s Λ hrange i
  refine ⟨zero, ?_⟩
  have hmono : Mono f := sheaf_mono_of_injective f (supportToConstant_injective j Λ)
  have hepi : Epi g := sheaf_epi_of_locallySurjective g (boundary_local j s Λ hinj hrange)
  refine { exact := ?_, mono_f := hmono, epi_g := hepi }
  apply sheaf_exact_of_local
  intro T y hy
  apply exact_local j s Λ hrange T y
  intro i
  have e := congrArg (fun φ => φ.hom.app (op T)) (Pi.lift_π (fun i => finiteBoundaryRestriction (s i) Λ) i)
  have e2 := ConcreteCategory.congr_hom e y
  refine e2.symm.trans ?_
  change (Pi.π (fun i => finiteBoundaryDirectImage (s i) Λ) i).hom.app (op T)
    (g.hom.app (op T) y) = 0
  rw [hy, map_zero]

/-- `SmoothFiniteBoundaryLocalization`, the finite-boundary localization input of the version-1
Ree route, with no hypothesis. -/
theorem smoothFiniteBoundaryLocalization (ℓ : ℕ) : SmoothFiniteBoundaryLocalization ℓ :=
  smoothFiniteBoundaryLocalization_of_etaleExactness ℓ etaleFinitePointOpenClosedExactness

end Katz.AnalyticSite

#print axioms Katz.AnalyticSite.etaleFinitePointOpenClosedExactness
#print axioms Katz.AnalyticSite.smoothFiniteBoundaryLocalization
