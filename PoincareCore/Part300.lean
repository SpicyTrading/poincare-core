/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part295
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem zNX (data : ayn M P p e) :
    Nonempty data.ends.aE1 ∧ Nonempty data.ends.aLu := by
  have yT : Real.sqrt data.eta ≤ data.r := by
    have hs := Real.sq_sqrt data.aIP.le
    nlinarith [data.r_pos, data.dWi, data.eYz, Real.sqrt_nonneg data.eta]
  have oW (i : Fin 2) :
      {q : S2 | inner Real (M.v : E3) (g q) =
        inner Real (M.v : E3) (g p) + (if i = 0 then -data.eta else data.eta)}.Nonempty := by
    let x : E2 := EuclideanSpace.single i (Real.sqrt data.eta)
    let t : Real := if i = 0 then -data.eta else data.eta
    have ht : t ∈ Icc (-data.delta) data.delta := by
      dsimp [t]
      split_ifs <;> constructor <;> linarith [data.aIP, data.dWi]
    have hxs : x ∈ agC data.r := by
      fin_cases i <;> simp [x, agC, abs_of_nonneg (Real.sqrt_nonneg _),
        yT, data.r_pos.le]
    have hxt : -(x 0)^2 + (x 1)^2 = t := by
      fin_cases i <;> simp [x, t, Real.sq_sqrt data.aIP.le]
    have hmem : (data.D ∘ g) (e x) ∈
        (data.D ∘ g) '' {q : S2 | inner Real (M.v : E3) (g q) =
          inner Real (M.v : E3) (g p) + t} := by
      rw [(data.eeL t ht).2.1]
      exact Or.inl ⟨x, ⟨hxs, hxt⟩, rfl⟩
    obtain ⟨q, hq, _⟩ := hmem
    exact ⟨q, hq⟩
  constructor
  · obtain ⟨q, hq⟩ := oW 0
    have j8 : q ∈ {q : S2 | inner Real (M.v : E3) (g q) = data.ends.adT} := by
      simpa [data.bYi, sub_eq_add_neg] using hq
    rw [← data.ends.ezM] at j8
    obtain ⟨i, _⟩ := mem_iUnion.mp j8
    exact ⟨i⟩
  · obtain ⟨q, hq⟩ := oW 1
    have j8 : q ∈ {q : S2 | inner Real (M.v : E3) (g q) = data.ends.adM} := by
      simpa [data.bYj] using hq
    rw [← data.ends.gNX] at j8
    obtain ⟨i, _⟩ := mem_iUnion.mp j8
    exact ⟨i⟩
theorem qw6 (data : ayn M P p e) :
    (Nat.card data.ends.aE1 = 1 ∧ Nat.card data.ends.aLu = 2) ∨
      (Nat.card data.ends.aE1 = 2 ∧ Nat.card data.ends.aLu = 1) := by
  obtain ⟨hl, hu⟩ := zNX data
  let := hl
  let := hu
  have bsA : 0 < Nat.card data.ends.aE1 := Nat.card_pos
  have hupos : 0 < Nat.card data.ends.aLu := Nat.card_pos
  have ajC : Nat.card data.ends.a67 = 3 := by
    rw [← Nat.card_congr data.labels]
    simp
  rw [data.ends.muW] at ajC
  omega
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
