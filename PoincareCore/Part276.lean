/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part272
import PoincareCore.Part273
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem aa8.ab5r
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {D S : Set X0} (b : adW e D S)
    (lower upper : ℝ) (jG : 0 < lower) (horder : lower ≤ upper) (j4 : upper < p)
    (fq : ∀ x ∈ S, aau phi x ∈
      AddCircle.nV p lower upper) :
    ∃ (psi : C(H0, H0)) (G : C(unitInterval × X0, X0)),
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ x, G (1, x) = q5 psi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior D →
        G (t, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0),
        (Q0 (G (t, x))).2 = rG phi x) ∧
      (∀ (t : unitInterval) (x : X0),
        (Q0 (G (t, x))).1.2 = (Q0 (q5 phi x)).1.2) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      rG psi = rG phi ∧
      wM psi = wM phi ∧
      (∀ x ∈ D, aau psi x ∈
        AddCircle.nV p lower upper) ∧
      (∀ c : C0, c ∉ AddCircle.nV p lower upper →
        (aau psi ⁻¹' {c}) =
          (aau phi ⁻¹' {c}) \ D) := by
  let f := q5 phi
  let q : C({x : D | (x : X0) ∈ S}, C0) :=
    ⟨fun x => aau phi x,
      (aau phi).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)⟩
  obtain ⟨boundary, naK, cFa⟩ :=
    AddCircle.m8M p q lower upper jG j4
      (fun x => fq x x.property)
  obtain ⟨g, T, jU, atG, hrange⟩ :=
    ab5l b f boundary
      (by intro x; simpa only [q, ContinuousMap.coe_mk,
        bBy] using naK x)
      lower upper horder cFa
  let psi := bda g
  let G := T.toHomotopy.toContinuousMap
  have hzero (x : X0) : G (0, x) = q5 phi x := T.apply_zero x
  have j6 : (⟨fun x => G (1, x),
      G.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(X0, X0)) = g := by
    exact ContinuousMap.ext (fun x => T.apply_one x)
  have hH : Nonempty (phi.HomotopyRel psi B0) := by
    have H := cdv phi G hzero
    rw [j6] at H
    exact ⟨H⟩
  have hone (x : X0) : G (1, x) = q5 psi x := by
    rw [bRj]
    exact T.apply_one x
  have hq2 (x : X0) : aau psi x = (Q0 (g x)).1.1 := by
    rw [bBy, bRj]
  have nT (x : X0) (hx : x ∉ interior D) :
      q5 psi x = q5 phi x := by
    rw [← hone]
    exact T.eq_fst 1 hx
  refine ⟨psi, G, hzero, hone, fun t x hx => T.eq_fst t hx, ?_,
    fun t x => (jU t x).1, ?_, hH, ⟨F.trans hH.some⟩, ?_, ?_, ?_, ?_⟩
  · intro t x
    rw [← bw3]
    exact (jU t x).2
  · rw [dKb]
    exact jw.ab5q hd lower upper g atG
  · apply ContinuousMap.ext
    intro x
    rw [← bw3, ← bw3,
      bRj]
    simpa only [T.apply_one] using (jU 1 x).2
  · apply ContinuousMap.ext
    intro x
    rw [bnI, bnI,
      bRj]
    simpa only [T.apply_one] using (jU 1 x).1
  · intro x hx
    rw [hq2]
    exact hrange x hx
  · intro c hc
    ext x
    by_cases hx : x ∈ D
    · have hnew : aau psi x ≠ c := by
        intro h
        exact hc (h ▸ (hq2 x ▸ hrange x hx))
      simp only [mem_preimage, mem_singleton_iff, hnew, mem_sdiff, hx,
        not_true_eq_false, and_false]
    · have heq : aau psi x = aau phi x := by
        rw [bBy, bBy,
          nT x (fun hi => hx (interior_subset hi))]
      simp only [mem_preimage, mem_singleton_iff, heq, mem_sdiff, hx,
        not_false_eq_true, and_true]
end PoincareMT.aY
end
