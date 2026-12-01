/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneWeylSource

/-! Matrix lifts on the four generic projective coordinates. Their
pullbacks compose contravariantly and are unique, since R and A
determine Z on the plane. -/
noncomputable section
namespace Suzuki.GrossPlane
open Matrix GrossMonodromy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable (n : ℕ)
local notation "k" => GeometricConstants
local notation "K" => FieldModel n
local notation "κ" => SuzukiField n
local notation "GL₄" => GL (Fin 4) κ

def planeColumn : Fin 4 → K := ![1,R n,auxiliaryA n,auxiliaryB n]

def columnAction (g : GL₄) (v : Fin 4 → K) : Fin 4 → K := g.val.map (finiteConstants n) *ᵥ v

theorem column_row (g : GL₄) (i : Fin 4) : columnAction n g (planeColumn n) i = planeRow n (g.val i) := by
  simp [columnAction,planeColumn,planeRow,Matrix.mulVec,dotProduct,Fin.sum_univ_four]

theorem commutes_constant (f : K →ₐ[k] K) (c : κ) : f (finiteConstants n c) = finiteConstants n c :=
  f.commutes (geometricFiniteEmbedding n c)

theorem column_map (f : K →ₐ[k] K) (g : GL₄) (v : Fin 4 → K) :
    columnAction n g (f ∘ v) = f ∘ columnAction n g v := by
  funext i
  simp only [columnAction,Matrix.mulVec,dotProduct,Function.comp_apply,map_sum,map_mul,
    Matrix.map_apply,commutes_constant]

theorem column_mul (g l : GL₄) (v : Fin 4 → K) :
    columnAction n (g*l) v = columnAction n g (columnAction n l v) := by
  unfold columnAction
  rw [Units.val_mul,Matrix.map_mul,Matrix.mulVec_mulVec]

theorem column_one (v : Fin 4 → K) : columnAction n 1 v = v := by
  simp [columnAction]

structure ProjectiveLift (g : GL₄) where
  hom : K →ₐ[k] K
  scale : K
  nz : scale ≠ 0
  column : columnAction n g (planeColumn n) = scale • (hom ∘ planeColumn n)

namespace ProjectiveLift
variable {n : ℕ} {g l : GL (Fin 4) (SuzukiField n)} (a : ProjectiveLift n g)

def one (n : ℕ) : ProjectiveLift n 1 where
  hom := AlgHom.id _ _
  scale := 1
  nz := one_ne_zero
  column := by rw [column_one,one_smul]; rfl

def mul (b : ProjectiveLift n l) : ProjectiveLift n (g*l) where
  hom := b.hom.comp a.hom
  scale := b.scale * b.hom a.scale
  nz := mul_ne_zero b.nz ((map_ne_zero _).mpr a.nz)
  column := by
    rw [column_mul,b.column]
    change g.val.map (finiteConstants n) *ᵥ (b.scale • (b.hom ∘ planeColumn n)) = _
    rw [Matrix.mulVec_smul]
    change b.scale • columnAction n g (b.hom ∘ planeColumn n) = _
    rw [column_map,a.column]
    funext i
    simp [Function.comp_def,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem scale_eq : a.scale = columnAction n g (planeColumn n) 0 := by
  simpa [planeColumn,Function.comp_def] using (congrFun a.column 0).symm

theorem coordinate (i : Fin 4) : a.hom (planeColumn n i) =
    columnAction n g (planeColumn n) i / columnAction n g (planeColumn n) 0 := by
  rw [←a.scale_eq]
  apply (eq_div_iff a.nz).mpr
  exact (mul_comm ..).trans (congrFun a.column i).symm

theorem hom_unique (b : ProjectiveLift n g) : a.hom = b.hom := by
  have eqn (i : Fin 4) : a.hom (planeColumn n i) = b.hom (planeColumn n i) :=
    (a.coordinate i).trans (b.coordinate i).symm
  have hr : a.hom (R n) = b.hom (R n) := eqn 1
  have hA : a.hom (auxiliaryA n) = b.hom (auxiliaryA n) := eqn 2
  apply coordinates_ext n hr
  rw [recover_Z,map_add,map_add,map_pow,map_pow,map_pow,map_pow,hr,hA]

theorem hom_R (g : G n) (a : ProjectiveLift n g.val) :
    a.hom (R n) = matrixCoordinate n g := by
  have eqn := a.coordinate 1
  rw [column_row,column_row] at eqn
  simpa [planeColumn,matrixCoordinate] using eqn

end ProjectiveLift

def weylLift : ProjectiveLift n (suzukiWeyl n) where
  hom := weylPlaneMap n
  scale := auxiliaryB n
  nz := auxiliaryB_nonzero n
  column := by
    funext i
    change (_ *ᵥ _) i = auxiliaryB n * weylPlaneMap n (planeColumn n i)
    fin_cases i <;> simp [planeColumn,suzukiWeyl,suzukiWeylMatrix,Matrix.mulVec,dotProduct,
      Fin.sum_univ_four,weylPlaneMap_R,weylPlaneMap_A,weylPlaneMap_B,auxiliaryB_nonzero] <;> field_simp [auxiliaryB_nonzero]

end Suzuki.GrossPlane
