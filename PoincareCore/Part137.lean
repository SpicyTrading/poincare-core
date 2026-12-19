/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part132
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev P2 := Real × E2
theorem zG2
    {r R l u : Real} (hr : 0 < r) (hrR : r < R)
    {U : Set E2} (hU : IsOpen U) (f : Real × Real → E2)
    {W : Set (Real × Real)} (hW : IsOpen W)
    (afm : Icc (-r) r ×ˢ Icc l u ⊆ W)
    (hf : ContDiffOn Real ∞ f W)
    (hinj : ∀ t ∈ Icc (-r) r, InjOn (fun s => f (t, s)) (Icc l u))
    (hder : ∀ t ∈ Icc (-r) r, ∀ s ∈ Icc l u,
      deriv (fun y => f (t, y)) s ≠ 0)
    (htrace : ∀ t ∈ Icc (-r) r, ∀ s ∈ Icc l u, f (t, s) ∈ U) :
    ∃ K : Set E2, IsCompact K ∧ K ⊆ U ∧
      ∃ F : Diffeomorph 𝓘(Real, P2) 𝓘(Real, P2) P2 P2 ∞,
        (∀ z, (F z).1 = z.1) ∧
        (∀ x, F (0, x) = (0, x)) ∧
        (∀ z ∉ closedBall (0 : Real) R ×ˢ K, F z = z) ∧
        ∀ t ∈ Icc (-r) r, ∀ s ∈ Icc l u,
          F (t, f (0, s)) = (t, f (t, s)) := by
  obtain ⟨K, hK, hKU, dQ, _, hs, hfix, aR1⟩ :=
    zG0
      hU f hW afm hf hinj hder htrace
  let Psi (t : Real) := (dQ 0).symm.trans (dQ t)
  have aMq : ContDiff Real ∞ (fun z : P2 => Psi z.1 z.2) :=
    hs.comp (contDiff_fst.prodMk ((dQ 0).symm.contMDiff.contDiff.comp contDiff_snd))
  have bWb (x : E2) : Psi 0 x = x := (dQ 0).apply_symm_apply x
  have eYh (t : Real) (x : E2) (hx : x ∉ K) : Psi t x = x := by
    have hsymm : (dQ 0).symm x = x := by
      apply (dQ 0).injective
      change dQ 0 ((dQ 0).symm x) = dQ 0 x
      rw [(dQ 0).apply_symm_apply, hfix 0 x hx]
    change dQ t ((dQ 0).symm x) = x
    rw [hsymm, hfix t x hx]
  obtain ⟨F, ju, hF, _, arE⟩ :=
    msL Psi aMq bWb hK eYh hr hrR
  refine ⟨K, hK, hKU, F, ju, ?_, arE, ?_⟩
  · intro x
    rw [hF 0 (mem_closedBall_self hr.le), bWb]
  · intro t ht s hs
    have htb : t ∈ closedBall (0 : Real) r := by
      simpa only [mem_closedBall, Real.dist_eq, sub_zero] using abs_le.mpr ht
    rw [hF t htb]
    congr 1
    change dQ t ((dQ 0).symm (f (0, s))) = f (t, s)
    rw [← aR1 0 (by constructor <;> linarith) s hs, (dQ 0).symm_apply_apply]
    exact aR1 t ht s hs
end Poincare.Manifold.kG
end
end
