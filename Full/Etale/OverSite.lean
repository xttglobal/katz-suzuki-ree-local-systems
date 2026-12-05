/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! Elementary facts about the big étale site `Scheme.etaleTopology.over X` on `Over X`:
a point criterion for covering sieves, the sheaf of locally constant functions and the
injective comparison of the constant sheaf with it, vanishing of sheaves over empty
objects, and the evaluation of a right Kan extension along `Over.map p` at a fibre
product. -/
noncomputable section
namespace Katz.FullEtale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "K(" X ")" => Scheme.etaleTopology.over X

section Points
variable {X : Scheme.{0}}

/-- A sieve on `T` is an étale covering sieve as soon as every point of `T` is in the
image of an étale arrow of the sieve. -/
theorem mem_of_points {T : Over X} (S : Sieve T)
    (h : ∀ x : T.left, ∃ (W : Over X) (a : W ⟶ T), S a ∧ Etale a.left ∧
      x ∈ Set.range a.left) :
    S ∈ K(X) T := by
  rw [GrothendieckTopology.mem_over_iff, Scheme.mem_grothendieckTopology_iff]
  choose W a ha he hx using h
  refine ⟨Scheme.Cover.mkOfCovers T.left (fun x => (W x).left) (fun x => (a x).left)
    (fun x => by obtain ⟨y, hy⟩ := hx x; exact ⟨x, y, hy⟩) he, ?_⟩
  rintro _ _ ⟨x⟩
  rw [Sieve.overEquiv_iff]
  let b : Over.mk ((a x).left ≫ T.hom) ⟶ W x :=
    Over.homMk (𝟙 (W x).left) (by erw [Category.id_comp]; exact (Over.w (a x)).symm)
  have key : b ≫ a x = (Over.homMk (a x).left : Over.mk ((a x).left ≫ T.hom) ⟶ T) := by
    apply Over.OverMorphism.ext
    exact Category.id_comp _
  have := S.downward_closed (ha x) b
  rw [key] at this
  exact this

/-- Conversely every point of `T` is in the image of an étale arrow of a covering sieve. -/
theorem points_of_mem {T : Over X} {S : Sieve T} (hS : S ∈ K(X) T) (x : T.left) :
    ∃ (W : Over X) (a : W ⟶ T), S a ∧ Etale a.left ∧ x ∈ Set.range a.left := by
  rw [GrothendieckTopology.mem_over_iff, Scheme.mem_grothendieckTopology_iff] at hS
  obtain ⟨𝒰, hle⟩ := hS
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
  have hi := hle _ _ (Presieve.ofArrows.mk i)
  rw [Sieve.overEquiv_iff] at hi
  exact ⟨_, _, hi, 𝒰.map_prop i, y, hy⟩

/-- Over an empty scheme every sheaf has only one section. -/
theorem eq_of_isEmpty (F : Sheaf K(X) Ab.{1}) {T : Over X} (hT : IsEmpty T.left)
    (x y : ToType (F.obj.obj (op T))) : x = y := by
  apply Sheaf.isSeparated F T ⊥ (mem_of_points ⊥ (fun t => hT.elim t))
  intro _ _ h
  exact h.elim

end Points

section LocallyConstant

/-- A discrete copy of a type, used as coefficient space for continuous maps. -/
def Disc (A : Type 1) : Type 1 := A

instance (A : Type 1) [AddCommGroup A] : AddCommGroup (Disc A) := inferInstanceAs (AddCommGroup A)
instance (A : Type 1) : TopologicalSpace (Disc A) := ⊥
instance (A : Type 1) : DiscreteTopology (Disc A) := ⟨rfl⟩
instance (A : Type 1) [AddCommGroup A] : IsTopologicalAddGroup (Disc A) where

variable (X : Scheme.{0}) (Λ : Ab.{1})

/-- The presheaf `T ↦ C(T, Λ)` with `Λ` discrete, on `Over X`. -/
def lcPresheaf : (Over X)ᵒᵖ ⥤ Ab.{1} :=
  (Over.forget X).op ⋙ continuousMapPresheafAb.{1, 0} (Disc Λ)

theorem lcPresheaf_isSheaf : Presheaf.IsSheaf K(X) (lcPresheaf X Λ) := by
  have h : Presheaf.IsSheaf Scheme.etaleTopology (continuousMapPresheafAb.{1, 0} (Disc Λ)) :=
    (isSheaf_fpqcTopology_continuousMapPresheafAb _).of_le
      (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)
  exact Functor.op_comp_isSheaf (Over.forget X) K(X) Scheme.etaleTopology ⟨_, h⟩

/-- Constants as constant functions. -/
def constToLc : (Functor.const (Over X)ᵒᵖ).obj Λ ⟶ lcPresheaf X Λ where
  app T := AddCommGrpCat.ofHom
    { toFun := fun c => ContinuousMap.const _ (show Disc Λ from c)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  naturality _ _ _ := rfl

/-- The comparison from the constant sheaf to locally constant functions. -/
def ev : ((constantSheaf K(X) Ab.{1}).obj Λ).obj ⟶ lcPresheaf X Λ :=
  sheafifyLift K(X) (constToLc X Λ) (lcPresheaf_isSheaf X Λ)

theorem ev_toSheafify (T : Over X) (c : ToType Λ) :
    (ev X Λ).app (op T) ((toSheafify K(X) ((Functor.const (Over X)ᵒᵖ).obj Λ)).app (op T) c) =
      ContinuousMap.const _ (show Disc Λ from c) := by
  have := toSheafify_sheafifyLift K(X) (constToLc X Λ) (lcPresheaf_isSheaf X Λ)
  exact congrArg (fun φ => (φ.app (op T)) c) this

theorem ev_injective (T : Over X) : Function.Injective ((ev X Λ).app (op T)) := by
  let F := (constantSheaf K(X) Ab.{1}).obj Λ
  rw [injective_iff_map_eq_zero]
  intro x hx
  let S : Sieve T :=
    { arrows := fun W a => F.obj.map a.op x = 0
      downward_closed := by
        intro W W' a ha b
        change F.obj.map (b ≫ a).op x = 0
        rw [op_comp, F.obj.map_comp, ConcreteCategory.comp_apply]
        rw [show F.obj.map a.op x = 0 from ha, map_zero] }
  apply Sheaf.isSeparated F T S _ x 0
  · intro W a ha
    rw [ha, map_zero]
  · apply mem_of_points
    intro t
    have hsurj := Presheaf.imageSieve_mem K(X)
      (toSheafify K(X) ((Functor.const (Over X)ᵒᵖ).obj Λ)) (U := op T) x
    obtain ⟨W, a, ⟨c, hc⟩, he, w, rfl⟩ := points_of_mem hsurj t
    refine ⟨W, a, ?_, he, w, rfl⟩
    change F.obj.map a.op x = 0
    have h1 := ev_toSheafify X Λ W c
    rw [hc] at h1
    have h2 := NatTrans.naturality_apply (ev X Λ) a.op x
    rw [hx, map_zero] at h2
    have hc0 : c = 0 := by
      have := congrArg (fun φ : C(W.left, Disc Λ) => φ w) (h1.symm.trans h2)
      exact this
    exact hc.symm.trans ((congrArg _ hc0).trans (map_zero _))

end LocallyConstant

section RanEvaluation
variable {Q X : Scheme.{0}} (p : Q ⟶ X)

/-- The fibre product `T ×_X Q` as an object over `Q`. -/
def fib (T : Over X) : Over Q := Over.mk (pullback.snd T.hom p)

/-- The projection from the fibre product, as a map over `X`. -/
def fibProj (T : Over X) : (Over.map p).obj (fib p T) ⟶ T :=
  Over.homMk (pullback.fst T.hom p) (by exact pullback.condition)

/-- The map of fibre products induced by a map over `X`. -/
def fibMap {T' T : Over X} (h : T' ⟶ T) : fib p T' ⟶ fib p T :=
  Over.homMk (pullback.lift (pullback.fst T'.hom p ≫ h.left) (pullback.snd T'.hom p)
    (by rw [Category.assoc, Over.w h]; exact pullback.condition))
    (by exact pullback.lift_snd _ _ _)

theorem fibMap_fibProj {T' T : Over X} (h : T' ⟶ T) :
    (Over.map p).map (fibMap p h) ≫ fibProj p T = fibProj p T' ≫ h := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _

/-- Every map from the image of an object over `Q` factors through the fibre product. -/
def fibLift {W : Over Q} {T : Over X} (k : (Over.map p).obj W ⟶ T) : W ⟶ fib p T :=
  Over.homMk (pullback.lift k.left W.hom (by exact Over.w k)) (by exact pullback.lift_snd _ _ _)

theorem fibLift_fibProj {W : Over Q} {T : Over X} (k : (Over.map p).obj W ⟶ T) :
    (Over.map p).map (fibLift p k) ≫ fibProj p T = k := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _

variable (F : (Over Q)ᵒᵖ ⥤ Ab.{1})

/-- Evaluation of the right Kan extension along `Over.map p` at the fibre product. -/
def ranEval (T : Over X) :
    ((Over.map p).op.ran.obj F).obj (op T) ⟶ F.obj (op (fib p T)) :=
  ((Over.map p).op.ran.obj F).map (fibProj p T).op ≫
    ((Over.map p).op.ranCounit.app F).app (op (fib p T))

theorem ranEval_comp_map {W : Over Q} {T : Over X} (k : (Over.map p).obj W ⟶ T) :
    ((Over.map p).op.ran.obj F).map k.op ≫ ((Over.map p).op.ranCounit.app F).app (op W) =
      ranEval p F T ≫ F.map (fibLift p k).op := by
  have e := ((Over.map p).op.ranCounit.app F).naturality (fibLift p k).op
  have hk : k.op = (fibProj p T).op ≫ (Over.map p).op.map (fibLift p k).op := by
    conv_lhs => rw [← fibLift_fibProj p k]
    rfl
  rw [hk, Functor.map_comp, Category.assoc]
  erw [e]
  rfl

theorem ranEval_naturality {T' T : Over X} (h : T' ⟶ T) :
    ((Over.map p).op.ran.obj F).map h.op ≫ ranEval p F T' =
      ranEval p F T ≫ F.map (fibMap p h).op := by
  have e := ranEval_comp_map p F (fibProj p T' ≫ h)
  have hl : fibLift p (fibProj p T' ≫ h) = fibMap p h := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  rw [hl] at e
  rw [← e]
  simp only [ranEval, op_comp, Functor.map_comp, Category.assoc]

theorem ranEval_injective (T : Over X) : Function.Injective (ranEval p F T) := by
  intro x y hxy
  apply (ConcreteCategory.injective_of_mono_of_preservesPullback
    ((Over.map p).op.ranObjObjIsoLimit F (op T)).hom)
  apply Limits.Concrete.limit_ext
  rintro ⟨⟨⟨⟩⟩, ⟨W⟩, k⟩
  obtain ⟨k, rfl⟩ : ∃ k' : (Over.map p).obj W ⟶ T, k = k'.op := ⟨k.unop, rfl⟩
  have e := ((Over.map p).op.ranObjObjIsoLimit_hom_π F (op T)
    (StructuredArrow.mk (Y := op W) k.op)).trans (ranEval_comp_map p F k)
  have ex := ConcreteCategory.congr_hom e x
  have ey := ConcreteCategory.congr_hom e y
  exact ex.trans ((congrArg (ConcreteCategory.hom (F.map (fibLift p k).op)) hxy).trans ey.symm)

theorem ranEval_unit (P : (Over X)ᵒᵖ ⥤ Ab.{1}) (T : Over X) (z : ToType (P.obj (op T))) :
    ranEval p ((Over.map p).op ⋙ P) T
        ((((Over.map p).op.ranAdjunction Ab.{1}).unit.app P).app (op T) z) =
      P.map (fibProj p T).op z := by
  have e := (((Over.map p).op.ranAdjunction Ab.{1}).unit.app P).naturality (fibProj p T).op
  have e2 := (Over.map p).op.ranCounit_app_app_ranAdjunction_unit_app_app P (op (fib p T))
  have key : (((Over.map p).op.ranAdjunction Ab.{1}).unit.app P).app (op T) ≫
      ranEval p ((Over.map p).op ⋙ P) T = P.map (fibProj p T).op := by
    unfold ranEval
    rw [← Category.assoc]
    erw [← e]
    rw [Category.assoc]
    erw [e2]
    exact Category.comp_id _
  exact ConcreteCategory.congr_hom key z

theorem ranEval_ranMap {F₁ F₂ : (Over Q)ᵒᵖ ⥤ Ab.{1}} (φ : F₁ ⟶ F₂) (T : Over X)
    (z : ToType (((Over.map p).op.ran.obj F₁).obj (op T))) :
    ranEval p F₂ T (((Over.map p).op.ran.map φ).app (op T) z) =
      φ.app (op (fib p T)) (ranEval p F₁ T z) := by
  have e := congr_app ((Over.map p).op.ranCounit.naturality φ) (op (fib p T))
  simp only [NatTrans.comp_app] at e
  have key : ((Over.map p).op.ran.map φ).app (op T) ≫ ranEval p F₂ T =
      ranEval p F₁ T ≫ φ.app (op (fib p T)) := by
    unfold ranEval
    rw [← Category.assoc]
    erw [← ((Over.map p).op.ran.map φ).naturality]
    rw [Category.assoc]
    erw [e]
    rfl
  exact ConcreteCategory.congr_hom key z

end RanEvaluation

section Geometry
variable {Q X : Scheme.{0}} (p : Q ⟶ X)

theorem fib_nonempty (T : Over X) (t : T.left) (q : Q) (h : T.hom t = p q) :
    Nonempty (fib p T).left := by
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := T.hom) (g := p) t q h
  exact ⟨z⟩

theorem fib_isEmpty (T : Over X) (h : ∀ (t : T.left) (q : Q), T.hom t ≠ p q) :
    IsEmpty (fib p T).left := by
  refine ⟨fun z => h (pullback.fst T.hom p z) (pullback.snd T.hom p z) ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]

theorem fibProj_apply (T : Over X) (z : (fib p T).left) :
    (fibProj p T).left z = pullback.fst T.hom p z := rfl

theorem fibMap_fst {T' T : Over X} (h : T' ⟶ T) (z : (fib p T').left) :
    pullback.fst T.hom p ((fibMap p h).left z) = h.left (pullback.fst T'.hom p z) := by
  have e := congrArg (fun φ => φ z) (pullback.lift_fst (pullback.fst T'.hom p ≫ h.left)
    (pullback.snd T'.hom p) (by rw [Category.assoc, Over.w h]; exact pullback.condition))
  simp only [Scheme.Hom.comp_apply] at e
  exact e

/-- The open subobject of `T` given by an open subset of `T.left`. -/
def restr (T : Over X) (O : T.left.Opens) : Over X := Over.mk (O.ι ≫ T.hom)

/-- Its inclusion. -/
def restrι (T : Over X) (O : T.left.Opens) : restr T O ⟶ T := Over.homMk O.ι rfl

instance (T : Over X) (O : T.left.Opens) : Etale (restrι T O).left := by
  change Etale O.ι
  infer_instance

theorem range_restrι (T : Over X) (O : T.left.Opens) :
    Set.range (restrι T O).left = O := O.range_ι

end Geometry

section Criteria
variable {X : Scheme.{0}}

theorem sheaf_mono_of_injective {F G : Sheaf K(X) Ab.{1}} (φ : F ⟶ G)
    (h : ∀ T : Over X, Function.Injective (φ.hom.app (op T))) : Mono φ := by
  have : Mono φ.hom := by
    have : ∀ T : (Over X)ᵒᵖ, Mono (φ.hom.app T) := fun T =>
      (AddCommGrpCat.mono_iff_injective _).2 (h T.unop)
    exact NatTrans.mono_of_mono_app _
  exact Sheaf.Hom.mono_of_presheaf_mono (J := K(X)) (A := Ab.{1}) φ

theorem sheaf_injective_of_mono {F G : Sheaf K(X) Ab.{1}} (φ : F ⟶ G) [Mono φ]
    (T : Over X) : Function.Injective (φ.hom.app (op T)) := by
  have : Mono ((sheafToPresheaf K(X) Ab.{1}).map φ) := inferInstance
  have : Mono (φ.hom.app (op T)) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective _).1 this

theorem sheaf_epi_of_locallySurjective {F G : Sheaf K(X) Ab.{1}} (φ : F ⟶ G)
    (h : ∀ (T : Over X) (y : ToType (G.obj.obj (op T))),
      Presheaf.imageSieve φ.hom y ∈ K(X) T) : Epi φ := by
  have : Sheaf.IsLocallySurjective φ := ⟨fun y => h _ y⟩
  exact (Sheaf.isLocallySurjective_iff_epi' (φ := φ)).1 this

/-- Exactness of a short complex of abelian sheaves on the big étale site from the local
lifting of cycles. -/
theorem sheaf_exact_of_local {S : ShortComplex (Sheaf K(X) Ab.{1})}
    (h : ∀ (T : Over X) (y : ToType (S.X₂.obj.obj (op T))), S.g.hom.app (op T) y = 0 →
      Presheaf.imageSieve S.f.hom y ∈ K(X) T) : S.Exact := by
  rw [S.exact_iff_epi_kernel_lift]
  apply sheaf_epi_of_locallySurjective
  intro T z
  let ι := kernel.ι S.g
  have hι : ∀ T : Over X, Function.Injective (ι.hom.app (op T)) :=
    sheaf_injective_of_mono ι
  have hz : S.g.hom.app (op T) (ι.hom.app (op T) z) = 0 := by
    have e := congrArg (fun φ => φ.hom.app (op T)) (kernel.condition S.g)
    exact (ConcreteCategory.congr_hom e z).trans (by rfl)
  apply K(X).superset_covering _ (h T _ hz)
  rintro W a ⟨w, hw⟩
  refine ⟨w, hι W ?_⟩
  have e1 := congrArg (fun φ => φ.hom.app (op W)) (kernel.lift_ι S.g S.f S.zero)
  have e2 := NatTrans.naturality_apply ι.hom a.op z
  exact ((ConcreteCategory.congr_hom e1 w).trans hw).trans e2.symm

theorem pi_sections_ext {ι : Type} [Finite ι] (F : ι → Sheaf K(X) Ab.{1}) (T : Over X)
    (a b : ToType ((∏ᶜ F).obj.obj (op T)))
    (h : ∀ i, (Pi.π F i).hom.app (op T) a = (Pi.π F i).hom.app (op T) b) : a = b := by
  let E := sheafToPresheaf K(X) Ab.{1} ⋙ (evaluation (Over X)ᵒᵖ Ab.{1}).obj (op T)
  let hl := isLimitOfPreserves E (limit.isLimit (Discrete.functor F))
  exact Limits.Concrete.isLimit_ext _ hl a b (fun ⟨i⟩ => h i)

example (Q X : Scheme.{0}) (T : Over X) (p : Q ⟶ X) [IsClosedImmersion p] :
    Topology.IsInducing (pullback.fst T.hom p) :=
  (pullback.fst T.hom p).isClosedEmbedding.isInducing

end Criteria
end Katz.FullEtale
