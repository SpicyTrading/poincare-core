/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part305
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem mqZ
    {h : S2 → Real} (hh : Continuous h) {U : Set S2}
    (hU : IsOpen U) (hne : U.Nonempty) {c : Real}
    (hbelow : ∀ q ∈ U, h q < c) (cW : ∀ q ∈ frontier U, h q = c) :
    ∃ q ∈ U, IsLocalMin h q := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨q, hq, hmin⟩ := isClosed_closure.isCompact.exists_isMinOn
    ⟨x, subset_closure hx⟩ hh.continuousOn
  have hlt : h q < c := (hmin (subset_closure hx)).trans_lt (hbelow x hx)
  have hqU : q ∈ U := by
    by_contra hout
    have hqf : q ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨hq, hout⟩
    exact (ne_of_lt hlt) (cW q hqf)
  exact ⟨q, hqU, hmin.isLocalMin
    (Filter.mem_of_superset (hU.mem_nhds hqU) subset_closure)⟩
private theorem zAY (i : Fin 3) :
    ∃ q ∈ Saddle.Nested.fq2 i,
      IsLocalMin Saddle.Nested.height q ∨ IsLocalMax Saddle.Nested.height q := by
  open Saddle.Nested in
    have o9 : dr2 ⊆ height ⁻¹' {(1 : Real)} := by
      rw [ezD]
      exact subset_union_left
    have hinner : dr3 ⊆ height ⁻¹' {(1 : Real)} := by
      rw [ezD]
      exact subset_union_right
    fin_cases i
    · obtain ⟨q, hq, hmin⟩ := mqZ bYb.continuous
        mq0 qqE (fun q hq => hq.1)
        (fun q hq => o9 (qqF hq))
      exact ⟨q, hq, Or.inl hmin⟩
    · obtain ⟨q, hq, hmin⟩ := mqZ bYb.continuous
        mq1 qqG (fun q hq => hq.1)
        (fun q hq => hinner (qqH hq))
      exact ⟨q, hq, Or.inl hmin⟩
    · obtain ⟨q, hq, hmin⟩ := mqZ bYb.continuous.neg
        mq2 qqI (c := -(13 / 10))
        (fun q hq => neg_lt_neg (show 13 / 10 < height q from hq))
        (fun q hq => congrArg Neg.neg (show height q = 13 / 10 from qqJ hq))
      refine ⟨q, hq, Or.inr ?_⟩
      simpa only [Pi.neg_apply, neg_neg] using hmin.neg
theorem zAZ
    {q : S2} (hq : q ∉ Saddle.Nested.fq3)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.Nested.height q = 0) :
    IsLocalMin Saddle.Nested.height q ∨ IsLocalMax Saddle.Nested.height q := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (Saddle.Nested.qqK.superset
    (show q ∈ Saddle.Nested.fq3ᶜ from hq))
  obtain ⟨p, hp⟩ := Saddle.Nested.zA0
  obtain ⟨x, hx, hext⟩ := zAY i
  have hxc : mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.Nested.height x = 0 := by
    rcases hext with hmin | hmax
    · exact Poincare.Geometry.Manifold.b8N
        Saddle.Nested.bYb hmin
    · have hn := Poincare.Geometry.Manifold.b8N
        Saddle.Nested.bYb.neg hmax.neg
      change mfderiv (𝓡 2) 𝓘(Real, Real) (-Saddle.Nested.height) x = 0 at hn
      simpa only [mfderiv_neg, neg_eq_zero] using hn
  have hqx : q = x := ((hp i).2.2 q hi hc).trans ((hp i).2.2 x hx hxc).symm
  exact hqx ▸ hext
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem qqL
    (d : alJ M P p e) (oq : d.model = Saddle.Nested.shear (3 / 10))
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    d.ap8 0 ∈ Saddle.Nested.fq3 := by
  have hc := eeP d zF
  have mq3 := zAd d zF
  have mq4 := zAe d zF
  rw [oq] at hc mq3 mq4
  change mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.Nested.height (d.ap8 0) = 0 at hc
  change ¬ IsLocalMin Saddle.Nested.height (d.ap8 0) at mq3
  change ¬ IsLocalMax Saddle.Nested.height (d.ap8 0) at mq4
  by_contra hout
  exact (zAZ hout hc).elim mq3 mq4
theorem f3b
    (d : alJ M P p e) (oq : d.model = Saddle.Nested.shear (3 / 10))
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    (d.ap8 0 : E3) 2 ∈ Ioo (3 / 5 : Real) (5 / 8) := by
  have hc := eeP d zF
  rw [oq] at hc
  exact Saddle.Nested.qqM hc
    (qqL d oq zF)
end Poincare.Manifold.kG.akl.Terminal
end
end
