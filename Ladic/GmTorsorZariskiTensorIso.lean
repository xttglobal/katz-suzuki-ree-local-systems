/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorZariskiTensorFrames
public import Ladic.GmTorsorZariskiLocalNonempty
public import Ladic.ModuleSheafLocalIso

/-! The canonical tensor map is an isomorphism whenever the original
structural tensor map is. Zariski torsor points provide the common local
frames. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

variable (X : Scheme.{u})
  (P Q T : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))
  (b : moduleTensor (R := (largeProetaleStructureRing X).obj)
    (proetaleTorsorAssociatedLine X P) (proetaleTorsorAssociatedLine X Q) ⟶
      proetaleTorsorAssociatedLine X T) [IsIso b]

theorem gmTorsorZariskiTensorMap_isIso : IsIso (gmTorsorZariskiTensorMap X P Q T b) := by
  classical
  obtain ⟨IP, UP, hUP, hp⟩ := gmTorsor_exists_zariski_open_sections X P
  obtain ⟨IQ, UQ, hUQ, hq⟩ := gmTorsor_exists_zariski_open_sections X Q
  let J := Opens.grothendieckTopology X
  have hP : J.CoversTop UP := (Opens.coversTop_iff (X : Type u) UP).mpr hUP
  have hQ : J.CoversTop UQ := (Opens.coversTop_iff (X : Type u) UQ).mpr hUQ
  let I := Σ U : X.Opens, P.carrier.obj.obj (op (ProEt.mk U.ι)) ×
    Q.carrier.obj.obj (op (ProEt.mk U.ι))
  let U : I → X.Opens := fun i => i.1
  have hU : J.CoversTop U := by
    intro V
    apply J.superset_covering _ (J.intersection_covering (hP V) (hQ V))
    rintro W f ⟨⟨i, ⟨g⟩⟩, ⟨j, ⟨h⟩⟩⟩
    let pW := P.carrier.obj.map ((opensToProetale X).map g).op (hp i).some
    let qW := Q.carrier.obj.map ((opensToProetale X).map h).op (hq j).some
    exact ⟨⟨W, pW, qW⟩, ⟨𝟙 W⟩⟩
  apply moduleSheaf_isIso_of_coversTop hU (gmTorsorZariskiTensorMap X P Q T b)
  intro i W f
  exact gmTorsorZariskiTensorMap_bijective_of_points X P Q T b W
    (P.carrier.obj.map ((opensToProetale X).map f).op i.2.1)
    (Q.carrier.obj.map ((opensToProetale X).map f).op i.2.2)

def gmTorsorZariskiTensorIso :
    moduleTensor (R := X.sheaf.obj) (gmTorsorZariskiModule X P) (gmTorsorZariskiModule X Q) ≅
      gmTorsorZariskiModule X T :=
  letI := gmTorsorZariskiTensorMap_isIso X P Q T b
  asIso (gmTorsorZariskiTensorMap X P Q T b)

end Ladic
