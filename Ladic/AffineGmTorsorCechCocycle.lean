/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineGmTorsorDifference
public import Ladic.IndEtaleCechDiagram

/-! A local section of a structural Gm torsor produces its normalized unit
Čech cocycle on the affine double and triple overlaps. -/

@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Extract the transition cocycle from a torsor section on an ind-etale
affine object. The cover need not be faithful for this construction. -/
def affineGmTorsorCechCocycle
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (hS : IsIndEtale R S)
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))))
    (p : (affineGmTorsorSections R P).obj (IndEtaleCech.single R S hS)) :
    CechUnitCocycle R S := by
  let F := affineGmTorsorSections R P
  let p1 := F.map (IndEtaleCech.left R S hS) p
  let p2 := F.map (IndEtaleCech.right R S hS) p
  let g := affineGmTorsorDifference R P (IndEtaleCech.double R S hS) p1 p2
  refine { unit := g, diagonal := ?_, cocycle := ?_ }
  · have hd := affineGmTorsorDifference_naturality R P
      (IndEtaleCech.diagonal R S hS) p1 p2
    change Units.map (IndEtaleCech.diagonal R S hS).hom.hom.toRingHom.toMonoidHom g =
      affineGmTorsorDifference R P (IndEtaleCech.single R S hS)
        (F.map (IndEtaleCech.diagonal R S hS) p1)
        (F.map (IndEtaleCech.diagonal R S hS) p2) at hd
    simp only [p1, p2, ← Functor.map_comp_apply, IndEtaleCech.left_diagonal,
      IndEtaleCech.right_diagonal, Functor.map_id_apply,
      affineGmTorsorDifference_self] at hd
    exact congrArg (fun a : Sˣ => a.val) hd
  · have h12 := affineGmTorsorDifference_naturality R P
      (IndEtaleCech.edge12 R S hS) p1 p2
    have h13 := affineGmTorsorDifference_naturality R P
      (IndEtaleCech.edge13 R S hS) p1 p2
    have h23 := affineGmTorsorDifference_naturality R P
      (IndEtaleCech.edge23 R S hS) p1 p2
    change Units.map (IndEtaleCech.edge12 R S hS).hom.hom.toRingHom.toMonoidHom g =
      affineGmTorsorDifference R P (IndEtaleCech.triple R S hS)
        (F.map (IndEtaleCech.edge12 R S hS) p1)
        (F.map (IndEtaleCech.edge12 R S hS) p2) at h12
    change Units.map (IndEtaleCech.edge13 R S hS).hom.hom.toRingHom.toMonoidHom g =
      affineGmTorsorDifference R P (IndEtaleCech.triple R S hS)
        (F.map (IndEtaleCech.edge13 R S hS) p1)
        (F.map (IndEtaleCech.edge13 R S hS) p2) at h13
    change Units.map (IndEtaleCech.edge23 R S hS).hom.hom.toRingHom.toMonoidHom g =
      affineGmTorsorDifference R P (IndEtaleCech.triple R S hS)
        (F.map (IndEtaleCech.edge23 R S hS) p1)
        (F.map (IndEtaleCech.edge23 R S hS) p2) at h23
    simp only [p1, p2, ← Functor.map_comp_apply,
      IndEtaleCech.left_edge12, IndEtaleCech.right_edge12] at h12
    simp only [p1, p2, ← Functor.map_comp_apply,
      IndEtaleCech.left_edge13, IndEtaleCech.right_edge13] at h13
    simp only [p1, p2, ← Functor.map_comp_apply,
      IndEtaleCech.left_edge23, IndEtaleCech.right_edge23] at h23
    have hc := h13.trans ((affineGmTorsorDifference_trans R P (IndEtaleCech.triple R S hS)
      (F.map (IndEtaleCech.vertex1 R S hS) p)
      (F.map (IndEtaleCech.vertex2 R S hS) p)
      (F.map (IndEtaleCech.vertex3 R S hS) p)).trans
        (congrArg₂ (fun a b : (S ⊗[R] (S ⊗[R] S))ˣ => a * b) h12.symm h23.symm))
    exact congrArg (fun a : (S ⊗[R] (S ⊗[R] S))ˣ => a.val) hc

/-- The stored forward transition is precisely the unit carrying the first
pullback of the specified section to the second pullback. -/
theorem affineGmTorsorCechCocycle_unit
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (hS : IsIndEtale R S)
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))))
    (p : (affineGmTorsorSections R P).obj (IndEtaleCech.single R S hS)) :
    (affineGmTorsorCechCocycle R S hS P p).unit =
      affineGmTorsorDifference R P (IndEtaleCech.double R S hS)
        ((affineGmTorsorSections R P).map (IndEtaleCech.left R S hS) p)
        ((affineGmTorsorSections R P).map (IndEtaleCech.right R S hS) p) := rfl

end Ladic
