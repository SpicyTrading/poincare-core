/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part119
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private def eYP (s : Real) : E2 := WithLp.toLp 2 ![s, 0]
private theorem zGp : Continuous eYP := by
  have h : ContDiff Real ∞ eYP := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiff_id
    · exact contDiff_const
  exact h.continuous
theorem zGq
    {a b l u : Real} {U : Set E2} (hU : IsOpen U)
    (f : Real × Real -> E2) (hf : ContDiff Real ∞ f)
    (hinj : ∀ t ∈ Icc a b, InjOn (fun s => f (t, s)) (Icc l u))
    (hder : ∀ t ∈ Icc a b, ∀ s ∈ Icc l u, deriv (fun y => f (t, y)) s ≠ 0)
    (htrace : ∀ t ∈ Icc a b, ∀ s ∈ Icc l u, f (t, s) ∈ U) :
    ∃ K : Set E2, IsCompact K ∧ K ⊆ U ∧
      ∃ dQ : Real -> Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
      (∀ x, dQ a x = x) ∧
      ContDiff Real ∞ (fun z : Real × E2 => dQ z.1 z.2) ∧
      (∀ t x, x ∉ K -> dQ t x = x) ∧
      ∀ t ∈ Icc a b, ∀ s ∈ Icc l u, dQ t (f (a, s)) = f (t, s) := by
  let K := eYP '' Icc l u
  have hK : IsCompact K := isCompact_Icc.image zGp
  have heq (t s : Real) : dWp f (t, eYP s) = f (t, s) := by
    simp [dWp, eYP]
  have bqU : ∀ t ∈ Icc a b, InjOn (fun x => dWp f (t, x)) K := by
    intro t ht
    rintro x ⟨s, hs, rfl⟩ y ⟨v, hv, rfl⟩ he
    simp only [heq] at he
    exact congrArg eYP (hinj t ht hs hv he)
  have djs : ∀ t ∈ Icc a b, ∀ x ∈ K,
      Function.Bijective (fderiv Real (fun y => dWp f (t, y)) x) := by
    intro t ht
    rintro x ⟨s, hs, rfl⟩
    exact qs8 hf t (eYP s) rfl
      (hder t ht s hs)
  obtain ⟨S, hS, hSU, dQ, hi, hs, hfix, aR1⟩ :=
    zGr hK hU
      (dWp f) (qs9 hf) bqU djs (by
        intro t ht
        rintro x ⟨s, hs, rfl⟩
        rw [heq]
        exact htrace t ht s hs)
  refine ⟨S, hS, hSU, dQ, hi, hs, hfix, fun t ht s hs => ?_⟩
  simpa only [heq] using aR1 t ht (eYP s) (mem_image_of_mem eYP hs)
end Poincare.Manifold.kG
end
end
