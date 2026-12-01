/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorSplitting
public import Mathlib.CategoryTheory.Sites.Preserves
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
@[expose] public section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic.FiniteCover
variable {X : Scheme.{u}}

/-- The empty scheme, considered as an object of the small pro-étale site. -/
noncomputable def proetaleInitial : X.ProEt := ProEt.mk (initial.to X)

noncomputable def proetaleInitialIsInitial : IsInitial (proetaleInitial (X := X)) :=
  IsInitial.ofUniqueHom (fun V => MorphismProperty.Over.homMk (initial.to V.left))
    (fun V f => MorphismProperty.Over.Hom.ext (initialIsInitial.hom_ext _ _))

noncomputable instance proetaleHasInitial : HasInitial X.ProEt :=
  proetaleInitialIsInitial.hasInitial

/-- A coproduct of underlying schemes also exhibits the given small-site cofan as a coproduct. -/
noncomputable def proetaleCofanIsColimit {I : Type w} {V : I → X.ProEt}
    (c : Cofan V)
    (hc : IsColimit (Cofan.mk c.pt.left (fun i => (c.inj i).left))) : IsColimit c := by
  apply isColimitOfReflects (ProEt.forget X ⋙ Over.forget X)
  exact (Cofan.isColimitMapCoconeEquiv (ProEt.forget X ⋙ Over.forget X) _ _).symm hc

noncomputable def localDeckProetaleCofanIsColimit {U V : X.ProEt}
    {G : Type w} [Group G] [Finite G] (a : G →* Aut U)
    [IsIso (proetaleDeckMap a)] (f : V ⟶ U) :
    IsColimit (Cofan.mk (U ⨯ V) (localDeckGraph a f)) :=
  proetaleCofanIsColimit _ (localDeckCofanIsColimit a f)

noncomputable def proetaleInitialUnderlyingIsInitial :
    IsInitial (⊥_ X.ProEt).left :=
  initialIsInitial.ofIso
    (((ProEt.forget X ⋙ Over.forget X).mapIso
      (initialIsoIsInitial (proetaleInitialIsInitial (X := X)))).symm)

/-- Finite coproduct diagrams of schemes give covering families in the small site. -/
theorem proetaleCofan_cover {I : Type w} [Finite I] {V : I → X.ProEt}
    (c : Cofan V)
    (hc : IsColimit (Cofan.mk c.pt.left (fun i => (c.inj i).left))) :
    Sieve.ofArrows V c.inj ∈ ProEt.topology X c.pt := by
  let d := Cofan.mk c.pt.left (fun i => (c.inj i).left)
  haveI : IsIso (Sigma.desc d.inj) :=
    (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc d).mp ⟨hc⟩
  haveI (i : I) : Etale (c.inj i).left := by
    rw [show (c.inj i).left = Sigma.ι (fun i => (V i).left) i ≫ Sigma.desc d.inj from
      (Sigma.ι_desc d.inj i).symm]
    infer_instance
  apply proetale_etale_family_cover
  intro x
  obtain ⟨⟨i⟩, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (Scheme.forgetToTop ⋙ forget TopCat) hc) x
  exact ⟨i, y, hy⟩

/-- Distinct summands of a scheme coproduct remain disjoint in the small site. -/
theorem proetaleCofan_disjoint {I : Type w} [Finite I] {V : I → X.ProEt}
    (c : Cofan V)
    (hc : IsColimit (Cofan.mk c.pt.left (fun i => (c.inj i).left))) :
    Pairwise fun i j => IsPullback (initial.to (V i)) (initial.to (V j)) (c.inj i) (c.inj j) := by
  intro i j hij
  apply IsPullback.of_map (ProEt.forget X ⋙ Over.forget X) (by simp)
  have h := CoproductDisjoint.isPullback_of_isInitial hc
    (proetaleInitialUnderlyingIsInitial (X := X)) hij
  change IsPullback (initial.to (V i)).left (initial.to (V j)).left
    (c.inj i).left (c.inj j).left
  convert h using 1 <;> first | rfl | exact proetaleInitialUnderlyingIsInitial.hom_ext _ _

/-- Every type-valued pro-étale sheaf carries a finite coproduct to a product. -/
theorem proetaleSheaf_preservesProduct {I : Type w} [Finite I] {V : I → X.ProEt}
    (c : Cofan V)
    (hc : IsColimit (Cofan.mk c.pt.left (fun i => (c.inj i).left)))
    (F : X.ProEtᵒᵖ ⥤ Type v) (hF : Presieve.IsSheaf (ProEt.topology X) F) :
    PreservesLimit (Discrete.functor (fun i => op (V i))) F := by
  haveI (i : I) : Mono (c.inj i) := by
    haveI : Mono (c.inj i).left := Mono.of_coproductDisjoint hc i
    exact (ProEt.forget X ⋙ Over.forget X).mono_of_mono_map (inferInstanceAs (Mono (c.inj i).left))
  refine Presieve.preservesProduct_of_isSheafFor F ?_ proetaleInitialIsInitial
    c (proetaleCofanIsColimit c hc) (proetaleCofan_disjoint c hc) ?_
  · haveI : IsEmpty (proetaleInitial (X := X)).left := inferInstanceAs (IsEmpty (⊥_ Scheme))
    apply hF.isSheafFor
    convert ProEt.bot_mem_topology (proetaleInitial (X := X)) using 1
    rw [eq_bot_iff]
    rintro Y f ⟨Z, g, k, ⟨i⟩, hk⟩
    exact i.elim
  · exact hF.isSheafFor _ (proetaleCofan_cover c hc)

/-- Sections of a sheaf on a finite disjoint union are independent sections on its summands. -/
noncomputable def proetaleSheafCofanEquiv {I : Type w} [Finite I] {V : I → X.ProEt}
    (c : Cofan V)
    (hc : IsColimit (Cofan.mk c.pt.left (fun i => (c.inj i).left)))
    (F : X.ProEtᵒᵖ ⥤ Type v) (hF : Presieve.IsSheaf (ProEt.topology X) F) :
    F.obj (op c.pt) ≃ (∀ i, F.obj (op (V i))) := by
  letI := proetaleSheaf_preservesProduct c hc F hF
  let h := isLimitOfPreserves F (Cofan.IsColimit.op (proetaleCofanIsColimit c hc))
  exact (Types.isLimitEquivSections h).trans {
    toFun := fun s i => s.val ⟨i⟩
    invFun := fun s => ⟨fun i => s i.as, by
      intro ⟨i⟩ ⟨j⟩ f
      obtain rfl := Discrete.eq_of_hom f
      simp⟩
    left_inv := fun s => by rfl
    right_inv := fun s => by rfl }

@[simp]
theorem proetaleSheafCofanEquiv_apply {I : Type w} [Finite I] {V : I → X.ProEt}
    (c : Cofan V)
    (hc : IsColimit (Cofan.mk c.pt.left (fun i => (c.inj i).left)))
    (F : X.ProEtᵒᵖ ⥤ Type v) (hF : Presieve.IsSheaf (ProEt.topology X) F)
    (s : F.obj (op c.pt)) (i : I) :
    proetaleSheafCofanEquiv c hc F hF s i = F.map (c.inj i).op s := rfl

/-- Arbitrary sheaf sections split over the local sheets of a finite torsor. -/
noncomputable def localDeckSheafEquiv {U V : X.ProEt} {G : Type w} [Group G] [Finite G]
    (a : G →* Aut U) [IsIso (proetaleDeckMap a)] (f : V ⟶ U)
    (F : X.ProEtᵒᵖ ⥤ Type v) (hF : Presieve.IsSheaf (ProEt.topology X) F) :
    F.obj (op (U ⨯ V)) ≃ (G → F.obj (op V)) :=
  proetaleSheafCofanEquiv (Cofan.mk (U ⨯ V) (localDeckGraph a f))
    (localDeckCofanIsColimit a f) F hF

@[simp]
theorem localDeckSheafEquiv_apply {U V : X.ProEt} {G : Type w} [Group G] [Finite G]
    (a : G →* Aut U) [IsIso (proetaleDeckMap a)] (f : V ⟶ U)
    (F : X.ProEtᵒᵖ ⥤ Type v) (hF : Presieve.IsSheaf (ProEt.topology X) F)
    (s : F.obj (op (U ⨯ V))) (g : G) :
    localDeckSheafEquiv a f F hF s g = F.map (localDeckGraph a f g).op s := rfl

end Ladic.FiniteCover
