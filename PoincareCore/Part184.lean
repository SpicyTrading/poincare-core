/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Thickening
import PoincareCore.Part180
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
noncomputable section
namespace PoincareMT.q6
universe u
private abbrev Plane := EuclideanSpace ℝ (Fin 2)
variable {M : Type u} [TopologicalSpace M] [T3Space M] [CompactSpace M]
  [ChartedSpace Plane M] [IsManifold (𝓡 2) ∞ M]
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem sND
    (g : RiemannianMetric 2 M) (D : _root_.PoincareMT.aO g) (p : M) :
    ∃ (F : M → ℝ) (hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ F)
      (e : OpenPartialHomeomorph Plane M) (a : Plane) (U : Set Plane),
      IsOpen U ∧ a ∈ U ∧ U ⊆ e.source ∧ e a = p ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      ∀ x ∈ U, ∀ v w : Plane,
        (M36.aHK g (fun y => Real.exp (-2 * F y))
          (M36.be1 hF) (fun _ => Real.exp_pos _)).c7 e x v w =
            inner ℝ v w := by
  obtain ⟨e, a, lambda, ha, hpa, hes, gm1, aq3, bsA, d7⟩ :=
    kL1 g D p
  have hp : p ∈ e.target := hpa ▸ e.map_source ha
  let f : M → ℝ := fun y => Real.log (lambda (e.symm y)) / 2
  have hf : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ f e.target := by
    intro y hy
    have hz := e.map_target hy
    have hlog := (aq3.contDiffAt (e.open_source.mem_nhds hz)).log (bsA _ hz).ne'
    apply ContMDiffAt.contMDiffWithinAt
    exact ((contMDiffAt_iff_contDiffAt.mpr hlog).comp y
      (gm1.contMDiffAt (e.open_target.mem_nhds hy))).div_const 2
  obtain ⟨oF, -, alb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) p).mem_iff.mp
    (e.open_target.mem_nhds hp)
  let F : M → ℝ := fun y => oF y * f y
  have hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ F := by
    apply contMDiff_of_tsupport
    intro y hy
    have hy' : y ∈ e.target := alb (tsupport_mul_subset_left hy)
    exact oF.contMDiffAt.mul (hf.contMDiffAt (e.open_target.mem_nhds hy'))
  have iJ : F =ᶠ[𝓝 p] f := by
    filter_upwards [oF.eventuallyEq_one] with y hy
    change oF y * f y = f y
    rw [hy, Pi.one_apply, one_mul]
  have hEc : Tendsto e (𝓝 a) (𝓝 p) := by
    rw [← hpa]
    exact e.continuousAt ha
  have hlocal : ∀ᶠ x in 𝓝 a, x ∈ e.source ∧ F (e x) = Real.log (lambda x) / 2 := by
    filter_upwards [iJ.comp_tendsto hEc, e.open_source.mem_nhds ha] with x hx hxs
    refine ⟨hxs, ?_⟩
    simpa only [f, Function.comp_def, e.left_inv hxs] using hx
  obtain ⟨U, hUsub, hU, haU⟩ := mem_nhds_iff.mp hlocal
  refine ⟨F, hF, e, a, U, hU, haU, fun x hx => (hUsub hx).1, hpa, hes, gm1, ?_⟩
  intro x hx v w
  change Real.exp (-2 * F (e x)) * g.c7 e x v w = _
  rw [d7 x (hUsub hx).1, (hUsub hx).2]
  have hexp : Real.exp (-2 * (Real.log (lambda x) / 2)) * lambda x = 1 := by
    rw [show -2 * (Real.log (lambda x) / 2) = -Real.log (lambda x) by ring,
      Real.exp_neg, Real.exp_log (bsA x (hUsub hx).1)]
    exact inv_mul_cancel₀ (bsA x (hUsub hx).1).ne'
  rw [← mul_assoc, hexp, one_mul]
end PoincareMT.q6
end
end
section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
theorem zIP
    {D K : Set E} (hD : IsCompact D) (hK : IsCompact K) (hdisjoint : Disjoint D K)
    (v : E) (hv : ‖v‖ ≤ 1) :
    ∃ δ : Real, 0 < δ ∧ ∃ W : Set E, IsOpen W ∧ D ⊆ W ∧
      ∀ y ∈ W, ∀ t ∈ Icc (-δ) δ, y + t • v ∉ K := by
  obtain ⟨d, hd, hthick⟩ := hD.exists_thickening_subset_open hK.isClosed.isOpen_compl
    (fun y hy hyK => disjoint_left.mp hdisjoint hy hyK)
  refine ⟨d / 2, by positivity, thickening (d / 2) D, isOpen_thickening,
    self_subset_thickening (by positivity) D, ?_⟩
  intro y hy t ht
  apply hthick
  obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.mp hy
  refine mem_thickening_iff.mpr ⟨z, hz, ?_⟩
  have hnorm : ‖t • v‖ ≤ d / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |t| * ‖v‖ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      _ ≤ d / 2 := by simpa only [mul_one] using abs_le.mpr ht
  have hdist : dist (y + t • v) y ≤ d / 2 := by
    simpa only [dist_eq_norm, add_sub_cancel_left] using hnorm
  exact (dist_triangle (y + t • v) y z).trans_lt (by linarith)
theorem zIQ
    {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {f : M -> E} (hf : Continuous f) (hinj : Function.Injective f)
    {U : Set M} (hU : IsOpen U) {D : Set E} (hD : IsCompact D)
    (a8f : D ∩ range f ⊆ f '' U) (v : E) (hv : ‖v‖ ≤ 1) :
    ∃ δ : Real, 0 < δ ∧ ∃ W : Set E, IsOpen W ∧ D ⊆ W ∧
      ∀ y ∈ W, ∀ t ∈ Icc (-δ) δ, ∀ x, f x = y + t • v -> x ∈ U := by
  have hK : IsCompact (f '' Uᶜ) := hU.isClosed_compl.isCompact.image hf
  have hdisjoint : Disjoint D (f '' Uᶜ) := by
    apply disjoint_left.mpr
    rintro y hy ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := a8f ⟨hy, mem_range_self x⟩
    exact hx (hinj hzx ▸ hz)
  obtain ⟨δ, hδ, W, hW, hDW, kO⟩ :=
    zIP hD hK hdisjoint v hv
  refine ⟨δ, hδ, W, hW, hDW, ?_⟩
  intro y hy t ht x heq
  by_contra hx
  exact kO y hy t ht ⟨x, hx, heq⟩
end Poincare.Topology
namespace Poincare.Manifold.kG
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : EuclideanSpace Real (Fin 2)) 1
private abbrev S2 := sphere (0 : E3) 1
theorem qtZ
    {f : S2 -> E3} (hf : Continuous f) (hinj : Function.Injective f)
    {v : E3} (hv : ‖v‖ = 1) {c ε r : Real} (hr : 0 < r) (hrε : r < ε)
    (F : OpenPartialHomeomorph (S1 × Real) S2)
    (hsource : F.source = univ ×ˢ Ioo (-ε) ε)
    {C : Set S2} (hcenter : range (fun q : S1 => F (q, 0)) = C)
    {D : Set E3} (hD : IsCompact D)
    (adH : D ⊆ {y : E3 | inner Real v y = c})
    (a8f : D ∩ range f = f '' C) :
    ∃ δ : Real, 0 < δ ∧ δ ≤ r ∧
      ∃ W : Set {y : E3 | inner Real v y = c},
        IsOpen W ∧ D ⊆ Subtype.val '' W ∧
        ((fun z : {y : E3 | inner Real v y = c} × Real => (z.1 : E3) + z.2 • v) ''
          (W ×ˢ Icc (-δ) δ)) ∩ range f ⊆
            f '' (F '' (univ ×ˢ Ioo (-r) r)) := by
  let U := F '' (univ ×ˢ Ioo (-r) r)
  have hU : IsOpen U := by
    apply F.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
    rw [hsource]
    intro z hz
    exact ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hCU : C ⊆ U := by
    rw [← hcenter]
    rintro x ⟨q, rfl⟩
    exact ⟨(q, 0), ⟨mem_univ _, by constructor <;> linarith⟩, rfl⟩
  have hDU : D ∩ range f ⊆ f '' U := by
    rw [a8f]
    exact image_mono hCU
  obtain ⟨d, hd, V, hV, hDV, aSe⟩ :=
    Poincare.Topology.zIQ
      hf hinj hU hD hDU v hv.le
  let W : Set {y : E3 | inner Real v y = c} := Subtype.val ⁻¹' V
  refine ⟨min d r, lt_min hd hr, min_le_right _ _, W,
    hV.preimage continuous_subtype_val, ?_, ?_⟩
  · intro y hy
    exact ⟨⟨y, adH hy⟩, hDV hy, rfl⟩
  · rintro y ⟨⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩, ⟨x, hx⟩⟩
    refine ⟨x, aSe z hz t ?_ x hx, hx⟩
    exact ⟨(neg_le_neg (min_le_left d r)).trans ht.1,
      ht.2.trans (min_le_left d r)⟩
end Poincare.Manifold.kG
end
