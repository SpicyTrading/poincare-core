/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Data.Finset.Card
import PoincareCore.Part281
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw.axt
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
theorem muW (A : axt v g B C) :
    Nat.card A.a67 = Nat.card A.aE1 + Nat.card A.aLu :=
  Nat.card_sum
def zW7 (A : axt v g B C) : A.a67 ≃ {D // D ∈ A.caps} := by
  let f : A.a67 → {D // D ∈ A.caps} := Sum.elim Subtype.val Subtype.val
  apply Equiv.ofBijective f
  constructor
  · rintro (D | D) (E | E) heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · have hcenter := congrArg (fun D : {D // D ∈ A.caps} => D.1.center) heq
      have hD := D.2
      have hE := E.2
      have ahw := A.bwz
      dsimp [f] at hcenter
      exfalso
      linarith
    · have hcenter := congrArg (fun D : {D // D ∈ A.caps} => D.1.center) heq
      have hD := D.2
      have hE := E.2
      have ahw := A.bwz
      dsimp [f] at hcenter
      exfalso
      linarith
    · exact congrArg Sum.inr (Subtype.ext heq)
  · intro D
    rcases A.ezN D D.property with hl | hu
    · exact ⟨Sum.inl ⟨D, hl⟩, rfl⟩
    · exact ⟨Sum.inr ⟨D, hu⟩, rfl⟩
theorem zW8 (A : axt v g B C) : A.caps.Nodup := by
  apply A.eYt.imp
  intro D E hDE heq
  subst E
  have hzero : D.chart 0 ∈ D.chart '' closedBall (0 : E2) 1 :=
    mem_image_of_mem D.chart (by simp)
  exact disjoint_left.mp hDE hzero hzero
theorem mrk (A : axt v g B C) :
    Nat.card A.a67 = A.caps.length := by
  classical
  let E : {D // D ∈ A.caps} ≃ ↥A.caps.toFinset :=
    Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm)
  calc
    Nat.card A.a67 = Nat.card {D // D ∈ A.caps} := Nat.card_congr A.zW7
    _ = Nat.card ↥A.caps.toFinset := Nat.card_congr E
    _ = A.caps.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = A.caps.length := List.toFinset_card_of_nodup A.zW8
theorem zW9 (A : axt v g B C)
    (aKZ : (Nat.card A.aE1 = 1 ∧ Nat.card A.aLu = 2) ∨
      (Nat.card A.aE1 = 2 ∧ Nat.card A.aLu = 1)) :
    Nat.card A.a67 = 3 := by
  rw [A.muW]
  rcases aKZ with ⟨hl, hu⟩ | ⟨hl, hu⟩ <;> rw [hl, hu]
theorem qAB (A : axt v g B C)
    (aKZ : (Nat.card A.aE1 = 1 ∧ Nat.card A.aLu = 2) ∨
      (Nat.card A.aE1 = 2 ∧ Nat.card A.aLu = 1)) :
    A.caps.length = 3 :=
  A.mrk.symm.trans (A.zW9 aKZ)
end Poincare.Manifold.kG.adw.axt
end
end
