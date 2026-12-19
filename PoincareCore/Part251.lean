/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part242
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem ko3 (phi : C(H, H)) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < p) :
    wQ phi a b ∪ wQ phi b (a + p) = R ∧
    wQ phi a b ∩ wQ phi b (a + p) =
      v7 phi (a : C) ∪ v7 phi (b : C) := by
  let q : C(R, C) := (aZi phi).comp
    ⟨aoO (Fin 1) (Fin 2) L,
      (aoO (Fin 1) (Fin 2) L).continuous⟩
  have hc := AddCircle.iZz p ha hab hb
  have hf := AddCircle.dJZ p ha hab.le hb
  have hclosed := (AddCircle.br5 p a b).isClosed
  constructor
  · apply Subset.antisymm
    · exact union_subset (a7n phi a b) (a7n phi b (a + p))
    · intro x hx
      let x' : R := ⟨x, hx⟩
      by_cases hq : q x' ∈ interior (AddCircle.nV p a b)
      · exact Or.inl ((bw1 phi a b x').mpr (interior_subset hq))
      · exact Or.inr ((bw1 phi b (a + p) x').mpr (hc ▸ hq))
  · ext x
    constructor
    · intro hx
      let x' : R := ⟨x, a7n phi a b hx.1⟩
      have hq := (bw1 phi a b x').mp hx.1
      have hqc := (bw1 phi b (a + p) x').mp hx.2
      have hqf : q x' ∈ frontier (AddCircle.nV p a b) := by
        rw [frontier, hclosed.closure_eq]
        exact ⟨hq, show q x' ∈ (interior (AddCircle.nV p a b))ᶜ from
          hc.symm ▸ hqc⟩
      rw [hf] at hqf
      rcases hqf with hqa | hqb
      · exact Or.inl ((beJ phi (a : C) x').mpr hqa)
      · exact Or.inr ((beJ phi (b : C) x').mpr hqb)
    · intro hx
      have hxR : x ∈ R := hx.elim (fun h => bw0 phi (a : C) h)
        (fun h => bw0 phi (b : C) h)
      let x' : R := ⟨x, hxR⟩
      have hqf : q x' ∈ frontier (AddCircle.nV p a b) := by
        rw [hf]
        rcases hx with hx | hx
        · exact Or.inl ((beJ phi (a : C) x').mp hx)
        · exact Or.inr ((beJ phi (b : C) x').mp hx)
      rw [frontier, hclosed.closure_eq] at hqf
      exact ⟨(bw1 phi a b x').mpr hqf.1,
        (bw1 phi b (a + p) x').mpr (hc ▸ hqf.2)⟩
theorem m73 (phi : C(H, H)) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < p) :
    Disjoint (v7 phi (a : C)) (v7 phi (b : C)) := by
  apply disjoint_left.mpr
  intro x hxA hxB
  let x' : R := ⟨x, bw0 phi (a : C) hxA⟩
  have heq : (a : C) = (b : C) :=
    ((beJ phi (a : C) x').mp hxA).symm.trans
      ((beJ phi (b : C) x').mp hxB)
  have haI : a ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith
  have hbI : b ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith
  exact (ne_of_lt hab) ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp heq)
end PoincareMT.aY.acr
end
