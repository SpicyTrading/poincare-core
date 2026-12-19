/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part489
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem otn : otr := by
  intro delta r K hdelta aGb hr
  have bov : delta < 1 := aGb.trans (by norm_num)
  obtain ⟨q, alpha, hq, hqr, _, oq, erx, aal, cQ, cll⟩ :=
    uCq K hdelta aGb hr
  obtain ⟨R0, hR0, _, hnormal⟩ :=
    uCr K hdelta bov erx
  obtain ⟨h, mu, hh, hhq, uCs, hmu, k5U, aed⟩ :=
    uCt K aGb hq hR0
  refine ⟨mu, hmu, ?_⟩
  intro N hK fO aqn aeW
  obtain ⟨normal, e, height, _, he, ju, _, _, _, hn, hbase, hderiv,
      hstop, ajU, d7⟩ := hnormal h hh uCs N hK
  have horth (p : ℝ) : N.metric.inner (r9 1 p)
      (deriv (r9 1) p) (normal p) = 0 := by
    rw [N.metric.symm]
    simpa only [a4e] using (hn p).2.1
  have ow (p : ℝ) :
      N.metric.og (fun t => e !₂[p, t]) (Icc 0 (height p)) := by
    obtain ⟨S, I, _, _, hp, hsub, beR⟩ := ajU p
    exact fun t ht => beR p hp t (hsub ht)
  have himage (p : ℝ) : ∀ t ∈ Icc 0 (height p), e !₂[p, t] ∈ ap4 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with ht0 | htpos
    · rw [← ht0, hbase p]
      change 1 ≤ ‖r9 1 p‖ ∧ ‖r9 1 p‖ ≤ 2
      rw [bg7]
      exact ⟨le_rfl, by norm_num⟩
    · rcases lt_or_eq_of_le ht.2 with bLf | hteq
      · exact ⟨((hstop p).2.2.1 t ⟨htpos, bLf⟩).1.le,
          ((hstop p).2.2.1 t ⟨htpos, bLf⟩).2.le⟩
      · simpa only [hteq] using (hstop p).2.2.2.1
  exact (uCu N hK hdelta aGb
    hq hqr hh hhq aqn aal.symm.le cQ cll (hqr.trans_lt fO)
    aeW aed oq (aeW.trans_le k5U) e he normal height ju hbase hderiv
    (fun p => (hn p).1) horth (fun p => (hn p).2.2)
    (fun p => ⟨(hstop p).1, (hstop p).2.2.2.2⟩) (fun p => (hstop p).2.1)
    (fun p => (hstop p).2.2.1) himage ow (fun p hp t ht => (d7 p hp t ht).1)).le
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem xeK :
    fM3.{u} := by
  let A : aKf.{u} := Classical.choice gF0
  apply xeL
    (fun M _ _ _ _ _ _ => gAR (n := 3) (M := M))
    aXQ A lMN
    (jA3 ⟨aXQ, ⟨A⟩⟩)
    pBk pBl
end PoincareMT
end
