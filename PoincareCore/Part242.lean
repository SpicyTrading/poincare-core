/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Connected.Clopen
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import PoincareCore.Part236
import PoincareCore.Part237
import PoincareCore.Part238
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => IsCompact
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => Continuous
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => IsSimplyConnected
local notation:max "Qi" => EuclideanSpace
local notation:max "Qj" => FundamentalGroup
local notation:max "Qk" => MetricSpace
local notation:max "Ql" => IsCoveringMap
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    ChartedSpace (Qi ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    IsManifold (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
variable {M : Type u} [Qb M]
  [ChartedSpace (Qi ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T3Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem wO4
    (p : ℕ → (G).point) (hp : ∀ k, 0 < (G).scalar (p k))
    (hd : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9 (bo4 (G) p hp hd) J)
    (k : ℕ) {coordinate : e8 → C.limit.rS.carrier}
    {z : e8}
    (apV : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z)
    (hz : coordinate z ∈ C.exhaustion.space k) (v w : aiK z) :
    let h := M13.ado (F.metric (p (C.subsequence k)).1)
      ((G).scalar (p (C.subsequence k))) (hp (C.subsequence k))
    oP h (dpY R p hp hd C k ∘ coordinate) z v w =
      avJ (C.embedding k) coordinate 0 z v w := by
  let e := dpY R p hp hd C k
  have h0 : (0 : ℝ) ∈ Icc (-C.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
  have he : MDifferentiableAt (𝓡 3) (𝓡 3) e (coordinate z) :=
    ((psr R p hp hd C k).1.contMDiffAt
      ((C.exhaustion.ak0 k).mem_nhds hz)).mdifferentiableAt (by simp)
  have hb := pss R p hp hd C k hz
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z w)
  simp only [oP, avJ, dif_pos h0,
    Function.comp_apply]
  rw [mfderiv_comp z he apV]
  exact hb.symm
end PoincareMT.nD
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qi Real (Fin 2)
private abbrev E3 := Qi Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
namespace adw
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem zXA
    (D : adw v g B)
    (hg : ContMDiff (𝓡 2) (𝓡 3) ∞ g) (hs : 0 < D.scale)
    (hreg : ∀ p ∈ D.chart '' sphere (0 : E2) 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p ≠ 0) :
    ∃ p : S2, p ∉ D.chart '' closedBall (0 : E2) 1 ∧
      inner Real v (g p) < D.center ∧
      IsMinOn (fun q => inner Real v (g q)) univ p ∧
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p = 0 := by
  let h : S2 → Real := fun q => inner Real v (g q)
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h := (innerSL Real v).contMDiff.comp hg
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hh.continuous.continuousOn
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := E2)).mpr
    (show (0 : Real) ≤ 1 by norm_num)
  have fq : h (D.chart x) = D.center := D.cv4 _ (mem_image_of_mem _ hx)
  have hlt : h p < D.center := by
    apply lt_of_le_of_ne (fq ▸ hp (mem_univ (D.chart x)))
    intro heq
    have hmin : IsMinOn h univ (D.chart x) := by
      intro y hy
      rw [fq, ← heq]
      exact hp hy
    exact hreg _ (mem_image_of_mem _ hx)
      (Poincare.Geometry.Manifold.b8N hh
        (hmin.isLocalMin univ_mem))
  refine ⟨p, ?_, hlt, hp,
    Poincare.Geometry.Manifold.b8N hh (hp.isLocalMin univ_mem)⟩
  rintro ⟨y, hy, hyp⟩
  have hnonneg := mul_nonneg (D.ezO hy) hs.le
  rw [div_mul_cancel₀ _ D.aIq] at hnonneg
  have heq : h p = inner Real v (D.parametrization y) := by
    rw [← hyp]
    exact congrArg (inner Real v) (D.bGJ y hy)
  rw [heq] at hlt
  linarith
theorem zXB
    (D : adw v g B)
    (hg : ContMDiff (𝓡 2) (𝓡 3) ∞ g) (hs : D.scale < 0)
    (hreg : ∀ p ∈ D.chart '' sphere (0 : E2) 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p ≠ 0) :
    ∃ p : S2, p ∉ D.chart '' closedBall (0 : E2) 1 ∧
      D.center < inner Real v (g p) ∧
      IsMaxOn (fun q => inner Real v (g q)) univ p ∧
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p = 0 := by
  let h : S2 → Real := fun q => inner Real v (g q)
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h := (innerSL Real v).contMDiff.comp hg
  have aqb {q : S2} (hq : IsLocalMax h q) :
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 := by
    have hn := Poincare.Geometry.Manifold.b8N hh.neg hq.neg
    change mfderiv (𝓡 2) 𝓘(Real, Real) (-h) q = 0 at hn
    simpa only [mfderiv_neg, neg_eq_zero] using hn
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hh.continuous.continuousOn
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := E2)).mpr
    (show (0 : Real) ≤ 1 by norm_num)
  have fq : h (D.chart x) = D.center := D.cv4 _ (mem_image_of_mem _ hx)
  have hlt : D.center < h p := by
    apply lt_of_le_of_ne (fq ▸ hp (mem_univ (D.chart x)))
    intro heq
    have hmax : IsMaxOn h univ (D.chart x) := by
      intro y hy
      rw [fq, heq]
      exact hp hy
    exact hreg _ (mem_image_of_mem _ hx) (aqb (hmax.isLocalMax univ_mem))
  refine ⟨p, ?_, hlt, hp, aqb (hp.isLocalMax univ_mem)⟩
  rintro ⟨y, hy, hyp⟩
  have atw := mul_nonpos_of_nonneg_of_nonpos (D.ezO hy) hs.le
  rw [div_mul_cancel₀ _ D.aIq] at atw
  have heq : h p = inner Real v (D.parametrization y) := by
    rw [← hyp]
    exact congrArg (inner Real v) (D.bGJ y hy)
  rw [heq] at hlt
  linarith
end adw
namespace ama
variable {f : S2 → E3} (M : ama f)
private theorem qAH {g : S2 → E3}
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    {B : Set Real} (D : adw (M.v : E3) g B)
    (lP : P.core = (D.chart '' ball (0 : E2) 1)ᶜ) :
    ∀ p ∈ D.chart '' sphere (0 : E2) 1, mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p ≠ 0 := by
  have cW : frontier P.core = D.chart '' sphere (0 : E2) 1 := by
    rw [lP, frontier_compl, bBe.dcV zero_lt_one D.chart
      D.source D.smooth D.bru]
  simpa only [cW] using P.zVK hP
theorem zXC {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    {B : Set Real} (D : adw (M.v : E3) g B)
    (lP : P.core = (D.chart '' ball (0 : E2) 1)ᶜ) (hs : 0 < D.scale) :
    ∃ p ∈ interior P.core,
      inner Real (M.v : E3) (g p) < D.center ∧
      IsMinOn (fun q => inner Real (M.v : E3) (g q)) univ p ∧
      (∀ q ∈ P.core, mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (M.v : E3) (g y)) q = 0 → q = p) ∧
      ∃ e : Qa E2 S2,
        0 ∈ e.source ∧ e 0 = p ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
        e.target ⊆ interior P.core ∧
        ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
          inner Real (M.v : E3) (g p) + ‖x‖ ^ 2 := by
  obtain ⟨p, hp, hpb, hmin, hc⟩ := D.zXA
    (M.tree.bhS hg).contMDiff hs (M.qAH P hP D lP)
  have hpK : p ∈ P.core := by
    rw [lP]
    exact fun h => hp (image_mono ball_subset_closedBall h)
  have hpi := P.iJA hP hpK hc
  obtain ⟨e, σ, hσ, he0, hep, he, hei, het, zF⟩ :=
    M.j8K P hP hpK hc
  have hsign : ∀ i, σ i = 1 := f3F
    (h := fun q => inner Real (M.v : E3) (g q))
    e he0 σ hσ (by simpa only [hep] using zF)
      (by simpa only [hep] using hmin.isLocalMin univ_mem)
  refine ⟨p, hpi, hpb, hmin,
    fun q hq hqc => M.f39 hg P ⟨hq, hqc⟩ ⟨hpK, hc⟩,
    e, he0, hep, he, hei, het, ?_⟩
  intro x hx
  simpa only [hsign, one_mul, ← EuclideanSpace.real_norm_sq_eq] using zF x hx
theorem zXy {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    {B : Set Real} (D : adw (M.v : E3) g B)
    (lP : P.core = (D.chart '' ball (0 : E2) 1)ᶜ) (hs : D.scale < 0) :
    ∃ p ∈ interior P.core,
      D.center < inner Real (M.v : E3) (g p) ∧
      IsMaxOn (fun q => inner Real (M.v : E3) (g q)) univ p ∧
      (∀ q ∈ P.core, mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (M.v : E3) (g y)) q = 0 → q = p) ∧
      ∃ e : Qa E2 S2,
        0 ∈ e.source ∧ e 0 = p ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
        e.target ⊆ interior P.core ∧
        ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
          inner Real (M.v : E3) (g p) - ‖x‖ ^ 2 := by
  obtain ⟨p, hp, hpb, hmax, hc⟩ := D.zXB
    (M.tree.bhS hg).contMDiff hs (M.qAH P hP D lP)
  have hpK : p ∈ P.core := by
    rw [lP]
    exact fun h => hp (image_mono ball_subset_closedBall h)
  have hpi := P.iJA hP hpK hc
  obtain ⟨e, σ, hσ, he0, hep, he, hei, het, zF⟩ :=
    M.j8K P hP hpK hc
  have j8L : ∀ x ∈ e.source, -inner Real (M.v : E3) (g (e x)) =
      -inner Real (M.v : E3) (g (e 0)) + ∑ i : Fin 2, (-σ i) * x i ^ 2 := by
    intro x hx
    rw [zF x hx, hep]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  have hsign : ∀ i, -σ i = 1 := f3F
    e he0 (fun i => -σ i) (fun i => by rcases hσ i with h | h <;> simp [h])
    j8L (by simpa only [hep] using (hmax.isLocalMax univ_mem).neg)
  refine ⟨p, hpi, hpb, hmax,
    fun q hq hqc => M.f39 hg P ⟨hq, hqc⟩ ⟨hpK, hc⟩,
    e, he0, hep, he, hei, het, ?_⟩
  intro x hx
  have h := j8L x hx
  simp only [hsign, one_mul, ← EuclideanSpace.real_norm_sq_eq, hep] at h
  linarith
end ama
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw
private abbrev E2 := Qi Real (Fin 2)
private abbrev E3 := Qi Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private instance : ConnectedSpace S1 :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by simp [← Module.finrank_eq_rank, E2]) (0 : E2) zero_le_one)
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem zWv
    (D : adw v g B) (hs : 0 < D.scale)
    {h : S2 → Real} (hh : Qf h)
    (F : Qa (S1 × Real) S2) {l u : Real}
    (hFs : F.source = univ ×ˢ Ioo l u)
    (ju : ∀ q t, t ∈ Ioo l u → h (F (q, t)) = t)
    (hc : D.center ∈ Ioo l u)
    (fq : ∀ p ∈ D.chart '' sphere (0 : E2) 1, h p = D.center)
    {p : S2} (hp : p ∈ D.chart '' sphere (0 : E2) 1)
    (hpF : p ∈ F.target)
    (acP : h =ᶠ[𝓝 p] (fun q => inner Real v (g q))) :
    F '' (univ ×ˢ Ioo D.center u) ⊆ D.chart '' ball 0 1 := by
  let V := F '' (univ ×ˢ Ioo D.center u)
  have hsub : univ ×ˢ Ioo D.center u ⊆ F.source := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    exact hFs ▸ ⟨mem_univ _, hc.1.trans ht.1, ht.2⟩
  have hV : IsPreconnected V :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image _
      (F.continuousOn.mono hsub)
  have cW : Disjoint V (frontier (D.chart '' ball 0 1)) := by
    rw [bBe.dcV zero_lt_one D.chart D.source D.smooth D.bru]
    apply Set.disjoint_left.mpr
    rintro z ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩ hz
    have heq := fq _ hz
    rw [ju q t ⟨hc.1.trans ht.1, ht.2⟩] at heq
    exact (ne_of_gt ht.1) heq
  have a4g : p ∈ closure (D.chart '' ball 0 1) := by
    rw [bBe.cnm zero_lt_one D.chart D.source]
    exact image_mono sphere_subset_closedBall hp
  have mxh : F.target ∩ h ⁻¹' Iio u ∩
      {q | h q = inner Real v (g q)} ∈ 𝓝 p := by
    apply Filter.inter_mem
    · apply Filter.inter_mem (F.open_target.mem_nhds hpF)
      exact (hh.isOpen_preimage _ isOpen_Iio).mem_nhds (by
        change h p < u
        rw [fq p hp]
        exact hc.2)
    · exact acP
  obtain ⟨W, hWsub, amu, hpW⟩ := _root_.mem_nhds_iff.mp mxh
  obtain ⟨z, hzW, hzD⟩ := mem_closure_iff.mp a4g W amu hpW
  have hz := hWsub hzW
  have hzpos := mul_pos (D.f4a hzD) hs
  rw [div_mul_cancel₀ _ D.aIq, ← hz.2] at hzpos
  have zWO : D.center < h z := by linarith
  have bwr := F.map_target hz.1.1
  have hzt := ju (F.symm z).1 (F.symm z).2 (hFs ▸ bwr).2
  rw [F.right_inv hz.1.1] at hzt
  have hzV : z ∈ V := by
    refine ⟨F.symm z, ⟨mem_univ _, ?_⟩, F.right_inv hz.1.1⟩
    rw [← hzt]
    exact ⟨zWO, hz.1.2⟩
  exact Poincare.Topology.c3I
    (D.chart.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans D.source)) hV cW ⟨z, hzV, hzD⟩
theorem qAl
    (D : adw v g B) (hs : D.scale < 0)
    {h : S2 → Real} (hh : Qf h)
    (F : Qa (S1 × Real) S2) {l u : Real}
    (hFs : F.source = univ ×ˢ Ioo l u)
    (ju : ∀ q t, t ∈ Ioo l u → h (F (q, t)) = t)
    (hc : D.center ∈ Ioo l u)
    (fq : ∀ p ∈ D.chart '' sphere (0 : E2) 1, h p = D.center)
    {p : S2} (hp : p ∈ D.chart '' sphere (0 : E2) 1)
    (hpF : p ∈ F.target)
    (acP : h =ᶠ[𝓝 p] (fun q => inner Real v (g q))) :
    F '' (univ ×ˢ Ioo l D.center) ⊆ D.chart '' ball 0 1 := by
  let V := F '' (univ ×ˢ Ioo l D.center)
  have hsub : univ ×ˢ Ioo l D.center ⊆ F.source := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    exact hFs ▸ ⟨mem_univ _, ht.1, ht.2.trans hc.2⟩
  have hV : IsPreconnected V :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image _
      (F.continuousOn.mono hsub)
  have cW : Disjoint V (frontier (D.chart '' ball 0 1)) := by
    rw [bBe.dcV zero_lt_one D.chart D.source D.smooth D.bru]
    apply Set.disjoint_left.mpr
    rintro z ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩ hz
    have heq := fq _ hz
    rw [ju q t ⟨ht.1, ht.2.trans hc.2⟩] at heq
    exact (ne_of_lt ht.2) heq
  have a4g : p ∈ closure (D.chart '' ball 0 1) := by
    rw [bBe.cnm zero_lt_one D.chart D.source]
    exact image_mono sphere_subset_closedBall hp
  have mxh : F.target ∩ h ⁻¹' Ioi l ∩
      {q | h q = inner Real v (g q)} ∈ 𝓝 p := by
    apply Filter.inter_mem
    · apply Filter.inter_mem (F.open_target.mem_nhds hpF)
      exact (hh.isOpen_preimage _ isOpen_Ioi).mem_nhds (by
        change l < h p
        rw [fq p hp]
        exact hc.1)
    · exact acP
  obtain ⟨W, hWsub, amu, hpW⟩ := _root_.mem_nhds_iff.mp mxh
  obtain ⟨z, hzW, hzD⟩ := mem_closure_iff.mp a4g W amu hpW
  have hz := hWsub hzW
  have bLR := mul_neg_of_pos_of_neg (D.f4a hzD) hs
  rw [div_mul_cancel₀ _ D.aIq, ← hz.2] at bLR
  have zWP : h z < D.center := by linarith
  have bwr := F.map_target hz.1.1
  have hzt := ju (F.symm z).1 (F.symm z).2 (hFs ▸ bwr).2
  rw [F.right_inv hz.1.1] at hzt
  have hzV : z ∈ V := by
    refine ⟨F.symm z, ⟨mem_univ _, ?_⟩, F.right_inv hz.1.1⟩
    rw [← hzt]
    exact ⟨hz.1.2, zWP⟩
  exact Poincare.Topology.c3I
    (D.chart.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans D.source)) hV cW ⟨z, hzV, hzD⟩
end Poincare.Manifold.kG.adw
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.aAp
open Poincare.Geometry.Euclidean
private abbrev E2 := Qi Real (Fin 2)
private abbrev E3 := Qi Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 -> E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem zT6 {u : Real} (hu : 0 < u) (hus : u ≤ S.s) :
    ∃ J : Set E3, Qc J ∧
      Disjoint J ((fun p => S.D (f p)) '' (S.ap9 '' closedBall 0 1)) ∧
      ∃ H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ J, H y = y) ∧
        (∀ y ∈ (fun p => S.D (f p)) '' (S.ap9 '' closedBall 0 1), H y = y) ∧
        H '' range S.ayM =
          (agE S.avY (c + S.a) u hu.ne' S.A ''
            ah3 v) ∪
          {y : E3 | inner Real v y ∈ Icc (c - S.a) (c + S.a) ∧
            (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} ∪
          ((fun p => S.D (f p)) '' (S.ap9 '' closedBall 0 1)) := by
  let P := (fun p => S.D (f p)) '' (S.ap9 '' closedBall 0 1)
  have hP : IsClosed P :=
    (((isCompact_closedBall (0 : E2) 1).image_of_continuousOn
      (S.ap9.continuousOn.mono S.cDi)).image
      S.ezZ.contMDiff.continuous).isClosed
  have kO (q : Hemisphere.Plane v) (hq : ‖q‖ ≤ 1)
      (z : Real) (hz : z ∈ Icc (1 / 4 : Real) 2) (t : Real) (ht : t ∈ Icc (0 : Real) 1) :
      (c - S.a + S.s * ((1 - t) * z + t * (2 * S.a / S.s + (u / S.s) * z))) • v +
        (S.A q : E3) ∉ P := by
    let h := c - S.a + S.s * ((1 - t) * z + t * (2 * S.a / S.s + (u / S.s) * z))
    have heq : h = (1 - t) * (c - S.a + S.s * z) + t * (c + S.a + u * z) := by
      dsimp [h]
      field_simp [S.s_pos.ne']
      ring
    have hzero : c - S.a + S.s * z ∈ Ioc (c - S.a) (c + 2 * S.a) := by
      constructor
      · nlinarith [S.s_pos, hz.1]
      · nlinarith [mul_le_mul_of_nonneg_left hz.2 S.s_pos.le, S.ccG, S.a_pos]
    have hone : c + S.a + u * z ∈ Ioc (c - S.a) (c + 2 * S.a) := by
      constructor
      · nlinarith [mul_nonneg hu.le (show 0 ≤ z by linarith [hz.1]), S.a_pos]
      · nlinarith [mul_le_mul_of_nonneg_left hz.2 hu.le, S.ccG, S.a_pos]
    have hbound : h ∈ Ioc (c - S.a) (c + 2 * S.a) := by
      rw [heq]
      exact (convex_Ioc (c - S.a) (c + 2 * S.a)) hzero hone
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hh : inner Real v (h • v + (S.A q : E3)) = h := by
      simp [inner_add_right, inner_smul_right, S.avY,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (S.A q).property]
    apply S.zUu
    · rw [hh]
      exact abs_le.mpr ⟨by linarith [hbound.1, S.a_pos], by linarith [hbound.2]⟩
    · have hp : (Hemisphere.Plane v).orthogonalProjectionOnto
          (h • v + (S.A q : E3)) = S.A q := by simp [Hemisphere.Plane]
      rw [hp]
      exact mem_image_of_mem S.A (mem_closedBall_zero_iff.mpr hq)
    · rw [hh]
      exact hbound.1
  obtain ⟨J, hJ, hJP, H, hfix, ec1, hcap⟩ := Reverse.qzJ S.avY
    (c - S.a) S.s S.s_pos.ne' S.A
    (d := 2 * S.a / S.s) (k := u / S.s)
    (div_nonneg (by linarith [S.a_pos]) S.s_pos.le) (div_pos hu S.s_pos) P hP kO
  have hb : c - S.a + S.s * (2 * S.a / S.s) = c + S.a := by field_simp [S.s_pos.ne']; ring
  have hs : S.s * (u / S.s) = u := by field_simp [S.s_pos.ne']
  have aAA : {y : E3 | (inner Real v y - (c - S.a)) / S.s ∈ Icc 0 (2 * S.a / S.s) ∧
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} =
      {y : E3 | inner Real v y ∈ Icc (c - S.a) (c + S.a) ∧
        (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} := by
    ext y
    simp only [mem_ofPred_eq]
    apply and_congr_left
    intro _
    constructor
    · intro h
      have h0 := (le_div_iff₀ S.s_pos).mp h.1
      have h1 := (div_le_div_iff_of_pos_right S.s_pos).mp h.2
      exact ⟨by linarith, by linarith⟩
    · intro h
      exact ⟨(le_div_iff₀ S.s_pos).mpr (by linarith [h.1]),
        (div_le_div_iff_of_pos_right S.s_pos).mpr (by linarith [h.2])⟩
  simp only [hb, hs, aAA] at hcap
  have hg : S.aKt '' closedBall (0 : E2) 1 =
      agE S.avY (c - S.a) S.s S.s_pos.ne' S.A ''
        ah3 v := S.frb
  have hret : H '' P = P := by
    calc
      H '' P = id '' P := image_congr ec1
      _ = P := image_id _
  refine ⟨J, hJ, hJP, H, hfix, ec1, ?_⟩
  rw [S.ez2, image_union, hg, hcap]
  exact congrArg (fun T : Set E3 => _ ∪ T) hret
end Poincare.Manifold.kG.aAp
end
end
section
open Set Metric Geometry unitInterval
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem j3.abvu
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {K Y F : Set X}
    (hK : j3 e K) (hY : IsOpen Y) (hF : Qc F)
    (hFne : F.Nonempty) (j8 : Y ∩ frontier K = F)
    (gamma : C(Q, F)) (initial : C(D, Y))
    (z5 : ∀ u : Q,
      (initial ⟨u, sphere_subset_closedBall u.property⟩ : X) = (gamma u : X))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map gamma.continuous)) ≠ 1) :
    ∃ (f : C(D, Y)) (rim : C(Q, F)),
      (∀ u : Q, (f ⟨u, sphere_subset_closedBall u.property⟩ : X) = (rim u : X)) ∧
      (∀ x : D, (f x : X) ∈ F ↔ (x : V2) ∈ Q) ∧
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1 := by
  obtain ⟨g, S, A, B, hg, hgY, hS, am5, hdisj, hcover, hsub,
    hA0, hAB, hB1, egD, dbr, _⟩ :=
    hK.abvv hY hF hFne j8 gamma initial z5
  rcases hK.abu4 hY hF hFne j8
      g hg.continuousOn hgY hS am5 hdisj hcover hsub with
      kZ | ⟨g', hg', e3R, nT, kO⟩
  · exact kZ
  · let residual : C(D, Y) :=
      ⟨fun x => ⟨g' x, e3R x.property⟩, hg'.domRestrict.subtype_mk _⟩
    have hB1' (u : Q) : B (1, u) = residual ⟨u, sphere_subset_closedBall u.property⟩ := by
      apply Subtype.ext
      exact (hB1 u).trans (nT (by
        rw [frontier_closedBall _ one_ne_zero]
        exact u.property)).symm
    obtain ⟨f, hf, _, _, kZ⟩ :=
      hK.abva j8 gamma residual A B
        hA0 hAB hB1' (fun x => kO x x.property) egD dbr
    exact ⟨f, gamma, hf, kZ, anv⟩
theorem j3.abvh
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {N F R C : Set X}
    (he : j3 e N) (hN : Qc N)
    (hF : Qc F) (hFne : F.Nonempty) (hFR : F ⊆ R)
    (hBF : Disjoint (frontier R) F) (cW : frontier N = frontier R ∪ F)
    (hC : Qc C) (hBC : frontier R ⊆ C)
    (aHb : (Subtype.val : R → X) ⁻¹' C ⊆
      interior ((Subtype.val : R → X) ⁻¹' N))
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' N) =
      (Subtype.val : R → X) ⁻¹' F)
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) :
    ∃ (n : ℕ) (S : Fin n → Set X), 0 < n ∧ (⋃ i, S i) = F ∧
      (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, Qc (S i) ∧ IsConnected (S i) ∧ S i ⊆ F ∧
        ∀ x ∈ S i, _root_.connectedComponentIn F x = S i) ∧
      ∀ i, Nonempty (oG e (S i)) ∨
        ∃ (f : C(D, (R \ C : Set X))) (rim : C(Q, F)),
          (∀ u : Q, (f ⟨u, sphere_subset_closedBall u.property⟩ : X) = (rim u : X)) ∧
          (∀ x : D, (f x : X) ∈ F ↔ (x : V2) ∈ Q) ∧
          FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1 := by
  obtain ⟨hY, hFY, j8⟩ :=
    Set.eiM hC.isClosed hBC hFR aHb hrel cW
  have bg0 : N.Nonempty := by
    obtain ⟨x, hx⟩ := hFne
    refine ⟨x, he.closed.frontier_subset ?_⟩
    rw [cW]
    exact Or.inr hx
  obtain ⟨n, S, hn, hcover, hdisj, aqt, halt⟩ :=
    he.abvx hN bg0 isClosed_frontier
      hF.isClosed hBF cW hFne hFY hloops
  refine ⟨n, S, hn, hcover, hdisj, aqt, ?_⟩
  intro i
  rcases halt i with aaW | ⟨_, gamma, initial, _, _, _, _, anv, z5⟩
  · exact Or.inl aaW
  · exact Or.inr (he.abvu
      hY hF hFne j8 gamma initial z5 anv)
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abxj
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R P : Set X}
    (hR : j3 e R) (beF : IsConnected R) (j6 : bKn R)
    (hP : IsClosed P) (hPR : P ⊆ R) (hBP : frontier R ⊆ P) :
    ∀ n : ℕ, 0 < n → ∀ L : Set X,
      j3 e L → Qc L → IsConnected L → L ⊆ R →
      (Subtype.val : R → X) ⁻¹' P ⊆ interior ((Subtype.val : R → X) ⁻¹' L) →
      IsConnected (((Subtype.val : R → X) ⁻¹' L)ᶜ) →
      ∀ S : Fin n → Set X,
      (∀ i, Nonempty (oG e (S i))) →
      (Pairwise fun i j => Disjoint (S i) (S j)) →
      (∀ i, S i ⊆ interior R) →
      frontier L = frontier R ∪ (⋃ i, S i) →
      frontier ((Subtype.val : R → X) ⁻¹' L) =
        (Subtype.val : R → X) ⁻¹' (⋃ i, S i) →
      ∃ M T : Set X, Qc M ∧ IsConnected M ∧ L ⊆ M ∧ M ⊆ R ∧
        j3 e M ∧ Nonempty (oG e T) ∧ T ⊆ interior R ∧
        Disjoint (frontier R) T ∧ frontier M = frontier R ∪ T ∧
        frontier ((Subtype.val : R → X) ⁻¹' M) = (Subtype.val : R → X) ⁻¹' T ∧
        (Subtype.val : R → X) ⁻¹' P ⊆ interior ((Subtype.val : R → X) ⁻¹' M) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn L hL hLc bQU hLR aHb hcompl S hS hdisjoint aVG cW hrel
    by_cases hn1 : n = 1
    · subst n
      have hunion : (⋃ i : Fin 1, S i) = S 0 := by
        apply Subset.antisymm
        · intro x hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          have hi0 : i = 0 := Subsingleton.elim _ _
          simpa only [hi0] using hi
        · exact fun _ hx => mem_iUnion.mpr ⟨0, hx⟩
      refine ⟨L, S 0, hLc, bQU, subset_rfl, hLR, hL, hS 0, aVG 0, ?_, ?_, ?_, aHb⟩
      · exact disjoint_left.mpr fun _ hxB hxS => hxB.2 (aVG 0 hxS)
      · simpa only [hunion] using cW
      · simpa only [hunion] using hrel
    · have hn2 : 2 ≤ n := by omega
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      have hab : a ≠ b := by
        intro h
        have hv := congrArg Fin.val h
        change (0 : ℕ) = 1 at hv
        omega
      obtain ⟨cpS, m, bnq, hm, fJX, m1C, m1D, abxk, m1E,
        m1F, f5A, abxl, abxm, m1G, m1H, m1I, m1J⟩ :=
        abxn hR beF j6 hL hLc bQU hLR
          hP hPR hBP aHb hcompl S hS hdisjoint aVG cW a b hab
      have hmn : m < n := by simpa only [Nat.card_fin] using fJX
      obtain ⟨M, T, hMc, bNd, abxo, hMR, hM, hT, bO7, hBT, iV9, iWa, iWb⟩ :=
        ih m hmn hm cpS m1F m1C m1D m1E m1J m1I
          bnq f5A abxl abxm m1G m1H
      exact ⟨M, T, hMc, bNd, abxk.trans abxo, hMR, hM, hT, bO7,
        hBT, iV9, iWa, iWb⟩
theorem abtP
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} {R K P : Set X}
    (hR : j3 e R) (beF : IsConnected R) (j6 : bKn R)
    (hK : j3 e K) (hKc : Qc K) (a89 : IsConnected K) (hKR : K ⊆ R)
    (hP : IsClosed P) (hPR : P ⊆ R) (hBP : frontier R ⊆ P)
    (aHb : (Subtype.val : R → X) ⁻¹' P ⊆
      interior ((Subtype.val : R → X) ⁻¹' K))
    (S : κ → Set X) (hS : ∀ i, Nonempty (oG e (S i)))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (aVG : ∀ i, S i ⊆ interior R)
    (cW : frontier K = frontier R ∪ ⋃ i, S i) :
    ∃ M T : Set X, Qc M ∧ IsConnected M ∧ K ⊆ M ∧ M ⊆ R ∧
      j3 e M ∧ Nonempty (oG e T) ∧ T ⊆ interior R ∧
      Disjoint (frontier R) T ∧ frontier M = frontier R ∪ T ∧
      frontier ((Subtype.val : R → X) ⁻¹' M) = (Subtype.val : R → X) ⁻¹' T ∧
      (Subtype.val : R → X) ⁻¹' P ⊆ interior ((Subtype.val : R → X) ⁻¹' M) := by
  have hrel : frontier ((Subtype.val : R → X) ⁻¹' K) =
      (Subtype.val : R → X) ⁻¹' (⋃ i, S i) :=
    kmu hR.closed hK.closed hKR
      (iUnion_subset aVG) (fun _ hx => aHb (hBP hx)) cW
  obtain ⟨L, n, pick, hn, _, hLc, bQU, hKL, hLR, hL, dGN, m1B, hcompl, cVb⟩ :=
    reU hR beF j6 hK hKc a89 hKR
      S hS hdisjoint aVG cW hrel hBP aHb
  obtain ⟨M, T, hMc, bNd, hLM, hMR, hM, hT, bO7, hBT, iV9, iWa, iWb⟩ :=
    abxj hR beF j6 hP hPR hBP
      n hn L hL hLc bQU hLR cVb hcompl (fun i => S (pick i))
      (fun i => hS (pick i)) (fun _ _ hij => hdisjoint (fun h => hij (pick.injective h)))
      (fun i => aVG (pick i)) dGN m1B
  exact ⟨M, T, hMc, bNd, hKL.trans hLM, hMR, hM, hT, bO7,
    hBT, iV9, iWa, iWb⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem abzV
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {L U F anW S : Set X} {j : V2 → X}
    (P : uY e L j)
    (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (hnew : anW = (F \ P.acw) ∪ P.agy)
    (xO : ∀ y ∈ S, connectedComponentIn anW y = S)
    (b : Bool) (hcap : P.adB b ⊆ S) :
    P.map ((dO.ajf : V2), if b then (3 / 4 : ℝ) else -(3 / 4)) ∈
      S \ P.adB b := by
  let height : Icc (0 : ℝ) 1 → ℝ :=
    fun t => if b then 1 / 2 + t / 4 else -(1 / 2 + t / 4)
  have ju (t : Icc (0 : ℝ) 1) : height t ∈ Icc (-1 : ℝ) 1 := by
    have h0 := t.property.1
    have h1 := t.property.2
    cases b <;> simp only [height, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
  let coords : Icc (0 : ℝ) 1 → (D ×ˢ Icc (-1 : ℝ) 1 : Set (V2 × ℝ)) :=
    fun t => ⟨(dO.ajf, height t),
      sphere_subset_closedBall dO.ajf.property, ju t⟩
  have hc : Qf coords := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk continuous_const
    dsimp [height]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  let path : Icc (0 : ℝ) 1 → X := fun t => P.map (coords t)
  have hp : Qf path := P.embedding.continuous.comp hc
  have abf : range path ⊆ anW := by
    rintro y ⟨t, rfl⟩
    apply hnew.symm.subset
    refine Or.inl ⟨(P.eD4 j8 cQ _ (coords t).property).mpr
      dO.ajf.property, ?_⟩
    rintro ⟨w, hw, heq⟩
    have bYA : w ∈ D ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have ht := congrArg Prod.snd (P.injective bYA (coords t).property heq)
    change w.2 = height t at ht
    have h0 := t.property.1
    cases b <;> simp only [height, Bool.false_eq_true, ↓reduceIte] at ht <;>
      linarith [hw.2.1, hw.2.2]
  let zero : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let one : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hzero : path zero ∈ S := by
    apply hcap
    refine ⟨(dO.ajf, height zero), ?_, rfl⟩
    refine ⟨sphere_subset_closedBall dO.ajf.property, ?_⟩
    cases b <;> simp [height, zero]
  have hrange : range path ⊆ S :=
    ((isConnected_range hp).isPreconnected.subset_connectedComponentIn
      (mem_range_self zero) abf).trans (xO (path zero) hzero).subset
  have hone : path one =
      P.map ((dO.ajf : V2), if b then (3 / 4 : ℝ) else -(3 / 4)) := by
    dsimp [path, coords, height, one]
    congr 1
    cases b <;> norm_num
  rw [← hone]
  refine ⟨hrange (mem_range_self one), ?_⟩
  rintro ⟨w, hw, heq⟩
  have fhX : w.2 = if b then (1 / 2 : ℝ) else -(1 / 2) := hw.2
  have bYA : w ∈ D ×ˢ Icc (-1 : ℝ) 1 := by
    refine ⟨hw.1, ?_⟩
    rw [fhX]
    cases b <;> norm_num
  have ht := congrArg Prod.snd (P.injective bYA (coords one).property heq)
  change w.2 = height one at ht
  cases b <;> simp [height, one] at fhX ht <;> linarith
theorem abzj
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {L U F anW S : Set X} {j : V2 → X}
    (P : uY e L j)
    (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (hnew : anW = (F \ P.acw) ∪ P.agy)
    (xO : ∀ y ∈ S, connectedComponentIn anW y = S)
    (b : Bool) (hcap : P.adB b ⊆ S) :
    (S \ P.adB b).Nonempty :=
  ⟨_, P.abzV j8 cQ hnew xO b hcap⟩
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {L : Set X} {j : V2 → X}
noncomputable def b7B (P : uY e L j) (b : Bool) : V2 → X :=
  P.slice (if b then (1 / 2 : ℝ) else -(1 / 2))
theorem f5N (P : uY e L j) (b : Bool) :
    e5 e (P.b7B b) D :=
  P.gSy (by cases b <;> norm_num)
theorem kb5 (P : uY e L j) (b : Bool) :
    Topology.IsEmbedding (fun z : D => P.b7B b z) :=
  P.ke2 (by cases b <;> norm_num)
theorem cDX (P : uY e L j) (b : Bool) :
    P.b7B b '' D = P.adB b := P.d6S _
theorem iMh (P : uY e L j) (b : Bool) :
    P.b7B b '' Q = P.aw0 b := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(z, if b then (1 / 2 : ℝ) else -(1 / 2)), ⟨hz, rfl⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    have ht : z.2 = if b then (1 / 2 : ℝ) else -(1 / 2) := hz.2
    refine ⟨z.1, hz.1, ?_⟩
    change P.map (z.1, if b then (1 / 2 : ℝ) else -(1 / 2)) = P.map z
    rw [← ht]
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X (Fin 3 → ℝ)}
  {L U F : Set X} {j : (Fin 2 → ℝ) → X}
theorem abAD (P : uY e L j) :
    (F \ P.acw) ∪ (F ∩ P.wR) = F := by
  have hopen : P.acw ⊆ P.wR :=
    image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  ext x
  constructor
  · rintro (hx | hx) <;> exact hx.1
  · intro hx
    by_cases ho : x ∈ P.acw
    · exact Or.inr ⟨hx, hopen ho⟩
    · exact Or.inl ⟨hx, ho⟩
theorem abAE (P : uY e L j) :
    (F \ P.acw) ∩ (F ∩ P.wR) =
      (F \ P.acw) ∩ P.agy := by
  rw [← P.b7A]
  ext x
  simp only [mem_inter_iff, mem_sdiff]
  tauto
theorem abAF (P : uY e L j)
    (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (closedBall 0 1 ×ˢ Icc (-1 : ℝ) 1) U) (b : Bool) :
    (F \ P.acw) ∩ P.adB b = P.aw0 b := by
  have j53 : P.adB b ⊆ P.agy := by
    rw [P.aZb]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  ext y
  constructor
  · rintro ⟨hy, z, hz, rfl⟩
    exact ⟨z, ⟨(P.eD4 j8 cQ z (b7z b hz)).mp hy.1,
      hz.2⟩, rfl⟩
  · intro hy
    have hcap := P.cwi b hy
    have j6 := j53 hcap
    rw [← P.b7A] at j6
    exact ⟨⟨P.rfW j8 cQ b hy, j6.2⟩, hcap⟩
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem rgh
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {L U F : Set X} {j : V2 → X}
    (P : uY e L j)
    (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U) (b : Bool) :
    P.aw0 b ⊆ closure (F \ P.wR) := by
  rintro x ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
  have hs' : s = if b then (1 / 2 : ℝ) else -(1 / 2) := hs
  subst s
  let height : ℝ → ℝ := fun t => if b then 1 / 2 + t / 4 else -(1 / 2 + t / 4)
  let coords : ℝ → V2 × ℝ := fun t => (u, height t)
  have hc : Qf coords := by
    dsimp [coords, height]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have kL : MapsTo coords (Icc (0 : ℝ) 1) (D ×ˢ Icc (-1 : ℝ) 1) := by
    intro t ht
    refine ⟨sphere_subset_closedBall hu, ?_⟩
    cases b <;> simp only [coords, height, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith [ht.1, ht.2]
  have hp : Qg (P.map ∘ coords) (Icc (0 : ℝ) 1) :=
    P.polyhedral.continuousOn.comp hc.continuousOn kL
  have hmaps : MapsTo (P.map ∘ coords) (Ioc (0 : ℝ) 1) (F \ P.wR) := by
    intro t ht
    have aTf : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    refine ⟨(P.eD4 j8 cQ _ (kL aTf)).mpr hu, ?_⟩
    rintro ⟨w, hw, heq⟩
    have bYA : w ∈ D ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have hh := congrArg Prod.snd (P.injective bYA (kL aTf) heq)
    change w.2 = height t at hh
    cases b <;> simp only [height, Bool.false_eq_true, ↓reduceIte] at hh <;>
      linarith [hw.2.1, hw.2.2, ht.1]
  have hzero : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  have hm := ((hp 0 (by norm_num)).mono Ioc_subset_Icc_self).mem_closure hzero hmaps
  simpa [Function.comp_def, coords, height] using hm
theorem abAA
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {L U F : Set X} {j : V2 → X}
    (P : uY e L j) (hF : Qc F)
    (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (ahi : IsOpen ((Subtype.val : frontier L → X) ⁻¹'
      (P.map '' (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2))))) :
    F \ P.acw = closure (F \ P.wR) := by
  have hpre : IsOpen ((Subtype.val : F → X) ⁻¹' P.acw) := by
    have heq : (Subtype.val : F → X) ⁻¹' P.acw =
        (Subtype.val : F → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2))) := by
      ext x
      constructor
      · rintro ⟨z, hz, heq⟩
        have aP5 : z ∈ D ×ˢ Icc (-1 : ℝ) 1 :=
          ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
        exact ⟨z, ⟨(P.eD4 j8 cQ z aP5).mp
          (heq.symm ▸ x.property), hz.2⟩, heq⟩
      · rintro ⟨z, hz, heq⟩
        exact ⟨z, ⟨sphere_subset_closedBall hz.1, hz.2⟩, heq⟩
    rw [heq]
    exact rfT j8 ahi
  have hclosed : IsClosed (F \ P.acw) := by
    have h := hF.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hpre.isClosed_compl
    have heq : (Subtype.val : F → X) '' ((Subtype.val : F → X) ⁻¹' P.acw)ᶜ =
        F \ P.acw := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, hy⟩
      · rintro ⟨hx, hn⟩
        exact ⟨⟨x, hx⟩, hn, rfl⟩
    exact heq ▸ h
  apply Subset.antisymm
  · intro x hx
    by_cases hb : x ∈ P.wR
    · rcases hb with ⟨z, hz, rfl⟩
      have aP5 : z ∈ D ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      have hq := (P.eD4 j8 cQ z aP5).mp hx.1
      have ht : z.2 = -(1 / 2 : ℝ) ∨ z.2 = 1 / 2 := by
        by_contra hn
        push Not at hn
        exact hx.2 ⟨z, ⟨hz.1, lt_of_le_of_ne hz.2.1 hn.1.symm,
          lt_of_le_of_ne hz.2.2 hn.2⟩, rfl⟩
      rcases ht with ht | ht
      · exact P.rgh j8 cQ false
          ⟨z, ⟨hq, ht⟩, rfl⟩
      · exact P.rgh j8 cQ true
          ⟨z, ⟨hq, ht⟩, rfl⟩
    · exact subset_closure ⟨hx.1, hb⟩
  · apply closure_minimal _ hclosed
    intro x hx
    refine ⟨hx.1, ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact hx.2 ⟨z, ⟨hz.1, hz.2.1.le, hz.2.2.le⟩, rfl⟩
theorem abAB
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qb E] [T2Space E]
    {e : ι → Qa X V3} {L U F : Set X} {j : V2 → X}
    (P : uY e L j) (hF : Qc F)
    (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (ahi : IsOpen ((Subtype.val : frontier L → X) ⁻¹'
      (P.map '' (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))))
    (phi : X → E) (jw : Qf phi) :
    closure (phi '' (F \ P.wR)) = phi '' (F \ P.acw) := by
  have heq := P.abAA hF j8 cQ ahi
  have hcl : closure (F \ P.wR) ⊆ F :=
    closure_minimal sdiff_subset hF.isClosed
  have hc : Qc (closure (F \ P.wR)) :=
    hF.of_isClosed_subset isClosed_closure hcl
  rw [heq]
  exact Subset.antisymm
    (closure_minimal (image_mono subset_closure) (hc.image jw).isClosed)
    (image_closure_subset_closure_image jw)
theorem abAC
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qb E] [T2Space E]
    {e : ι → Qa X V3} {L U F : Set X} {j : V2 → X}
    (P : uY e L j) (hF : Qc F)
    (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (ahi : IsOpen ((Subtype.val : frontier L → X) ⁻¹'
      (P.map '' (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))))
    (phi : X → E) (jw : Qf phi) (hinj : InjOn phi F) :
    closure (phi '' F \ phi '' (F ∩ P.wR)) = phi '' (F \ P.acw) := by
  rw [← hinj.image_sdiff]
  exact P.abAB hF j8 cQ ahi phi jw
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem uY.rfS
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {L F : Set X} {j : V2 → X}
    (P : uY e L j) :
    (F \ P.acw) ∪ P.agy ⊆ F ∪ P.wR := by
  rintro x (hx | ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩)
  · exact Or.inl hx.1
  · refine Or.inr ⟨(z, t), ⟨hz, ?_⟩, rfl⟩
    rcases ht with ht | ht
    · rw [ht]
      norm_num
    · rw [mem_singleton_iff.mp ht]
      norm_num
theorem uY.m2c
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {L U R C F : Set X} {j : V2 → X}
    (P : uY e L j) (hF : Qc F)
    (j8 : U ∩ frontier L = F) (hUY : U ⊆ R \ C)
    (cQ : MapsTo P.map (D ×ˢ I) U)
    (ahi : IsOpen ((Subtype.val : frontier L → X) ⁻¹'
      (P.map '' (Q ×ˢ Ioo (-(3 / 4 : ℝ)) (3 / 4)))))
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) :
    ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' ((F \ P.acw) ∪ P.agy)) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C := by
  have hFY : F ⊆ R \ C := (j8.symm.subset.trans inter_subset_left).trans hUY
  have hPY : MapsTo P.map (D ×ˢ I) (R \ C) := fun z hz => hUY (cQ hz)
  have hZ := P.iXD hFY hPY
  have hnew := P.rfS (F := F)
  apply (rfa (hnew.trans hZ)).mpr
  intro x p
  have aag := P.abzC hF (P.eD4 j8 cQ)
    (rfT j8 ahi) hFY hPY
    ((rfa hFY).mp hloops)
    ((ContinuousMap.inclusion hnew) x) (p.map (ContinuousMap.inclusion hnew).continuous)
  exact aag
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem uY.rfP
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {K F anW : Set X} {j : V2 → X}
    (P : uY e K j)
    (hnew : anW = (F \ P.acw) ∪ P.agy) :
    anW \ P.wR = F \ P.wR := by
  have hopen : P.acw ⊆ P.wR :=
    image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  rw [hnew, ← P.b7A]
  ext x
  constructor
  · rintro ⟨hx | hx, hn⟩
    · exact ⟨hx.1, hn⟩
    · exact False.elim (hn hx.1)
  · rintro ⟨hx, hn⟩
    exact ⟨Or.inl ⟨hx, fun ho => hn (hopen ho)⟩, hn⟩
end PoincareMT.aY
namespace Set
theorem rfQ
    {X κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {F anW B : Set X} (hB : IsClosed B) (S : κ → Set X)
    (hcompact : ∀ i, Qc (S i)) (hconn : ∀ i, IsConnected (S i))
    (hcover : (⋃ i, S i) = F)
    (xO : ∀ i, ∀ x ∈ S i, connectedComponentIn F x = S i)
    (aHg : anW \ B = F \ B) :
    ∀ i, Disjoint (S i) B →
      S i ⊆ anW ∧
      IsClopen ((Subtype.val : anW → X) ⁻¹' S i) ∧
      ∀ x ∈ S i, connectedComponentIn anW x = S i := by
  classical
  intro i hdisj
  let others := ⋃ k : {k : κ // S k ≠ S i}, S k.val
  let rest := others ∪ B
  have cUt : IsClosed others := isClosed_iUnion_of_finite (fun k => (hcompact k.val).isClosed)
  have hrest : IsClosed rest := cUt.union hB
  have m05 : S i ⊆ F := fun _ hx => hcover.subset (mem_iUnion.mpr ⟨i, hx⟩)
  have abzp : Disjoint (S i) others := by
    apply disjoint_left.mpr
    intro x hx bcD
    obtain ⟨k, hk⟩ := mem_iUnion.mp bcD
    exact k.property ((xO k.val x hk).symm.trans (xO i x hx))
  have m2g : Disjoint (S i) rest := disjoint_union_right.mpr ⟨abzp, hdisj⟩
  have fxb : S i ⊆ anW := by
    intro x hx
    have abzq : x ∈ F \ B := ⟨m05 hx, fun hb => disjoint_left.mp hdisj hx hb⟩
    exact (aHg.symm ▸ abzq).1
  have dgM : anW ⊆ S i ∪ rest := by
    intro x hx
    by_cases hb : x ∈ B
    · exact Or.inr (Or.inr hb)
    · have hxF : x ∈ F := (aHg ▸ (show x ∈ anW \ B from ⟨hx, hb⟩)).1
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover.symm.subset hxF)
      by_cases hki : S k = S i
      · exact Or.inl (hki ▸ hk)
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨k, hki⟩, hk⟩))
  have hclopen : IsClopen ((Subtype.val : anW → X) ⁻¹' S i) := by
    refine ⟨(hcompact i).isClosed.preimage continuous_subtype_val, ?_⟩
    have heq : ((Subtype.val : anW → X) ⁻¹' S i)ᶜ =
        (Subtype.val : anW → X) ⁻¹' rest := by
      ext x
      constructor
      · intro hx
        exact (dgM x.property).resolve_left hx
      · exact fun hx hs => disjoint_left.mp m2g hs hx
    apply isClosed_compl_iff.mp
    rw [heq]
    exact hrest.preimage continuous_subtype_val
  refine ⟨fxb, hclopen, ?_⟩
  intro x hx
  apply Subset.antisymm
  · have kH := isPreconnected_iff_subset_of_disjoint_closed.mp
      (isConnected_connectedComponentIn_iff.mpr (fxb hx)).isPreconnected
      (S i) rest (hcompact i).isClosed hrest
      ((connectedComponentIn_subset anW x).trans dgM)
      (by rw [disjoint_iff_inter_eq_empty.mp m2g, inter_empty])
    rcases kH with hs | hr
    · exact hs
    · exact False.elim (disjoint_left.mp m2g hx (hr (mem_connectedComponentIn (fxb hx))))
  · exact (hconn i).isPreconnected.subset_connectedComponentIn hx fxb
end Set
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem uY.abzb
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} {K F anW : Set X} {j : V2 → X}
    (P : uY e K j) (S : κ → Set X)
    (hcompact : ∀ i, Qc (S i)) (hconn : ∀ i, IsConnected (S i))
    (hcover : (⋃ i, S i) = F)
    (xO : ∀ i, ∀ x ∈ S i, connectedComponentIn F x = S i)
    (hnew : anW = (F \ P.acw) ∪ P.agy) :
    ∀ i, Disjoint (S i) P.wR →
      S i ⊆ anW ∧
      IsClopen ((Subtype.val : anW → X) ⁻¹' S i) ∧
      ∀ x ∈ S i, connectedComponentIn anW x = S i :=
  Set.rfQ
    (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)).isClosed
    S hcompact hconn hcover xO (P.rfP hnew)
theorem uY.abzf
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} {K F anW : Set X} {j : V2 → X}
    (P : uY e K j) (S : κ → Set X)
    (hcompact : ∀ i, Qc (S i)) (hconn : ∀ i, IsConnected (S i))
    (hcover : (⋃ i, S i) = anW)
    (xO : ∀ i, ∀ x ∈ S i, connectedComponentIn anW x = S i)
    (hnew : anW = (F \ P.acw) ∪ P.agy) :
    ∀ i, Disjoint (S i) P.agy →
      S i ⊆ F ∧
      IsClopen ((Subtype.val : F → X) ⁻¹' S i) ∧
      ∀ x ∈ S i, connectedComponentIn F x = S i := by
  intro i adJ
  have fxb : S i ⊆ anW := fun _ hx => hcover.subset (mem_iUnion.mpr ⟨i, hx⟩)
  have aPN : Disjoint (S i) P.wR := by
    apply disjoint_left.mpr
    intro x hx hb
    exact disjoint_left.mp adJ hx ((P.rfL hnew).subset ⟨fxb hx, hb⟩)
  exact Set.rfQ
    (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)).isClosed
    S hcompact hconn hcover xO (P.rfP hnew).symm i aPN
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ (V1 × V2)} {f : (V1 × V2) → M}
  {r : M → ℝ} {C : Set M} {s t : Stage e S f r C}
theorem Step.abeU (step : Step s t)
    {R : Set M} (he : PoincareMT.aY.j3 e R)
    (hS : S.space = afx.source) (hSf : S.faces.Finite)
    {j : (V1 × V2) → t.Carrier} (hj : e5 t.charts j S.space)
    (hji : IsEmbedding (fun x : S.space ↦ j x))
    (hjR : MapsTo j S.space (t.projection ⁻¹' R))
    (kZ : ∀ x ∈ S.space, j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ Q)
    (ae5 : ∀ (b : Bool) (u : sphere (0 : V2) 1),
      j (endpoint b, u) = t.aRB hS b u)
    (hinj : ∀ b : Bool, Function.Injective
      (fun u : sphere (0 : V2) 1 ↦ f (endpoint b, u)))
    (hdis : Disjoint (range (fun u : sphere (0 : V2) 1 ↦ f (endpoint false, u)))
      (range (fun u : sphere (0 : V2) 1 ↦ f (endpoint true, u)))) :
    ∃ D : a9E step S j R Q,
      (∀ (b : Bool) (u : sphere (0 : V2) 1),
        D.endpoint (endpoint b, u) = t.aRB hS b u) ∧
      (∀ (b : Bool) (u : sphere (0 : V2) 1),
        D.projected (endpoint b, u) = s.aRB hS b u) ∧
      (∀ a ∈ D.source.faces, a.card ≤ 3) ∧
      ∃ (O : Set s.Carrier) (ε : ℝ), IsOpen O ∧ D.projected '' Q ⊆ O ∧ 0 < ε ∧
        cthickening ε Q ⊆ (aac D.projected S.space)ᶜ ∧
        S.space ∩ D.projected ⁻¹' O = S.space \ aac D.projected S.space ∧
        ∀ x ∈ S.space, x ∈ cthickening ε Q →
          ∀ y ∈ S.space, D.projected x = D.projected y → x = y := by
  have hQK : Q ⊆ S.space := by
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    exact hS.symm.subset ⟨sphere_subset_closedBall hx, hu⟩
  have oL : EqOn (t.projection ∘ j) f Q := by
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    obtain ⟨b, rfl⟩ := (ehS x).mp hx
    change t.projection (j (endpoint b, u)) = _
    rw [ae5 b ⟨u, hu⟩, t.e2L hS]
  have lW : InjOn (t.projection ∘ j) Q := by
    intro x hx y hy hxy
    apply q7h f hinj hdis hx hy
    rw [← oL hx, ← oL hy]
    exact hxy
  have hb : Qc Q :=
    (isCompact_sphere (0 : V1) 1).prod (isCompact_sphere (0 : V2) 1)
  obtain ⟨D⟩ := step.abeV he S hSf hj hji hjR
    Q hb hQK kZ lW
  refine ⟨D, ?_, ?_, ?_, D.abeW hSf hb lW⟩
  · intro b u
    exact (D.iTN ⟨aOb b, u.property⟩).trans (ae5 b u)
  · intro b u
    rw [D.mV1 ⟨aOb b, u.property⟩]
    change step.projection (step.inclusion (j (endpoint b, u))) = _
    rw [ae5 b u]
    exact step.source_eq _ (hS.symm.subset
      ⟨sphere_subset_closedBall (aOb b), u.property⟩)
  · intro a ha
    exact D.fvQ (fun a ha ↦ q7i S hS ha) ha
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*} [Qd U] [Qe ℝ U]
  [Qd V] [Qe ℝ V] [FiniteDimensional ℝ V]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ V} {j : V → t.Carrier} {R : Set M} {boundary : Set V}
namespace a9E
variable (D : a9E step K j R boundary)
def e3g (i : Fin D.length) : Set V3 :=
  interior (D.aP8 i).support.space ∩ (D.motions i).eDv.spaceᶜ
omit [FiniteDimensional ℝ V] in
theorem mWG (i : Fin D.length) : IsOpen (D.e3g i) :=
  isOpen_interior.inter ((D.motions i).eDv.adC
    (D.motions i).f9N).isClosed.isOpen_compl
omit [FiniteDimensional ℝ V] in
theorem mWN (i : Fin D.length) :
    EqOn D.endpoint ((D.motions i).ambient 1 ∘ (D.states i.val).map)
      (D.prior (i.val + 1)).space := by
  intro x hx
  exact (D.stable (i.val + 1) D.length (by omega) le_rfl hx).trans
    (congrFun (D.transition i) x)
omit [FiniteDimensional ℝ V] in
theorem abfp (i : Fin D.length) {x : V}
    (hx : x ∈ convexHull ℝ (D.face i : Set V)) (ajL : x ∉ (D.prior i.val).space) :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (D.face i : Set V)) := by
  by_contra hn
  apply ajL (D.q7s i ?_)
  rw [← intrinsicClosure_sdiff_intrinsicInterior]
  exact ⟨subset_intrinsicClosure hx, hn⟩
omit [FiniteDimensional ℝ V] in
theorem mWO (i : Fin D.length) {x : V}
    (hx : x ∈ convexHull ℝ (D.face i : Set V)) :
    (D.aP8 i).upper (D.endpoint x) = (D.motions i).coordinates.map 1
      ((D.aP8 i).upper ((D.states i.val).map x)) := by
  have alI := (D.states i.val).retained
    ⟨D.face i, (D.cMC.subset ⟨i, rfl⟩).1⟩ hx
  have hsupport := (D.aP8 i).iTW alI
  exact (D.motions i).c48 (D.aP8 i).aTZ
    (D.mWN i) ((D.fkX i).symm.subset (Or.inr hx))
    hsupport.1 (interior_subset hsupport.2)
omit [FiniteDimensional ℝ V] in
theorem abfo (i : Fin D.length) {x : V}
    (hx : x ∈ convexHull ℝ (D.face i : Set V)) (ajL : x ∉ (D.prior i.val).space) :
    (D.aP8 i).upper (D.endpoint x) ∈ D.e3g i := by
  have hxK := D.source.convexHull_subset_space (D.cMC.subset ⟨i, rfl⟩).1 hx
  have alI := (D.states i.val).retained
    ⟨D.face i, (D.cMC.subset ⟨i, rfl⟩).1⟩ hx
  have hsupport := (D.aP8 i).iTW alI
  have jU := D.mWO i hx
  refine ⟨?_, ?_⟩
  · rw [jU]
    have himage := ((D.motions i).coordinates.map 1).image_interior
      (D.aP8 i).support.space
    have bgY := himage.trans (congrArg interior ((D.motions i).coordinates.carrier 1))
    exact bgY.subset (mem_image_of_mem _ hsupport.2)
  · intro hw
    have nT := (D.motions i).coordinates.a4Q 1 _ hw
    have aap := ((D.motions i).coordinates.map 1).injective
      (jU.symm.trans nT.symm)
    rw [(D.motions i).ci5] at hw
    obtain ⟨⟨_, ⟨⟨y, hy, rfl⟩, hyQ⟩, bx2⟩, _⟩ := hw
    have iUl := (D.aP8 i).upper.injOn hsupport.1 hyQ (aap.trans bx2.symm)
    have hxy : x = y := congrArg Subtype.val ((D.states i.val).embedding.injective
      (a₁ := ⟨x, hxK⟩)
      (a₂ := ⟨y, SimplicialComplex.zV (D.fvU i.val) hy⟩) iUl)
    exact ajL (hxy.symm ▸ hy)
omit [FiniteDimensional ℝ V] in
theorem mWH (i : Fin D.length) {z : V3} (hz : z ∈ D.e3g i) :
    z ∈ (D.motions i).coordinates.map 1 '' (D.motions i).aJV.space ↔
      z ∈ (D.aP8 i).lower ''
        (D.projected '' convexHull ℝ (D.face i : Set V) ∩ (D.aP8 i).lower.source) := by
  let m := D.motions i
  let box := D.aP8 i
  rw [m.dux]
  constructor
  · rintro ⟨w, hw, hwz⟩
    rw [m.ayU] at hw
    obtain ⟨⟨_, ⟨⟨q, cMD, rfl⟩, hqQ⟩, hqw⟩, hwJ⟩ := hw
    have bEZ : q ∉ (D.prior i.val).space := by
      intro d6A
      have aZh : w ∈ m.eDv.space := by
        rw [m.ci5]
        exact ⟨⟨(D.states i.val).map q,
          ⟨mem_image_of_mem _ d6A, hqQ⟩, hqw⟩, hwJ⟩
      exact hz.2 ((m.coordinates.a4Q 1 w aZh).symm.trans hwz ▸ aZh)
    have aRd := ((D.fkX i).subset cMD).resolve_left bEZ
    have biv : box.upper (D.endpoint q) = z :=
      (D.mWO i aRd).trans ((congrArg (m.coordinates.map 1) hqw).trans hwz)
    have mWP : D.endpoint q ∈ box.upper.source :=
      ((D.states D.length).retained
        ⟨D.face i, (D.cMC.subset ⟨i, rfl⟩).1⟩ aRd).1
    exact ⟨D.projected q, ⟨mem_image_of_mem _ aRd, box.kj6 mWP⟩,
      (box.gVc (D.endpoint q)).symm.trans biv⟩
  · rintro ⟨_, ⟨⟨q, aRd, rfl⟩, _⟩, hqz⟩
    have cMD := (D.fkX i).symm.subset (Or.inr aRd)
    have alI := (D.states i.val).retained
      ⟨D.face i, (D.cMC.subset ⟨i, rfl⟩).1⟩ aRd
    have hsupport := box.iTW alI
    have jU : m.coordinates.map 1 (box.upper ((D.states i.val).map q)) = z :=
      (D.mWO i aRd).symm.trans
        ((box.gVc (D.endpoint q)).trans hqz)
    refine ⟨box.upper ((D.states i.val).map q), ?_, jU⟩
    rw [m.ayU]
    exact ⟨⟨(D.states i.val).map q, ⟨mem_image_of_mem _ cMD, hsupport.1⟩, rfl⟩,
      interior_subset hsupport.2⟩
omit [FiniteDimensional ℝ V] in
theorem mWI (i : Fin D.length) (old : (D.prior i.val).faces)
    {z : V3} (hz : z ∈ D.e3g i) :
    z ∈ ((D.motions i).targets old).space ↔
      z ∈ (D.aP8 i).lower ''
        (D.projected '' convexHull ℝ (old.val : Set V) ∩ (D.aP8 i).lower.source) := by
  rw [(D.motions i).dII
    (D.stable i.val D.length i.isLt.le le_rfl) old]
  exact and_iff_left (interior_subset hz.1)
end a9E
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem iSL
    {E Y X ι : Type*} [Qb E] [Qb Y] [T2Space Y]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : E → X} {g : Y → X}
    {K S U : Set E} {T V : Set Y} {R : Set X}
    (hKS : K ⊆ S) (hK : IsClosed K) (hS : Qc S) (hT : Qc T)
    (hG : Qc (aac f S))
    (p : aac f S → aac f S) (hp : Qf p)
    (hvalue : ∀ x, f (p x) = f x) (hfree : ∀ x, (p x : E) ≠ x)
    (hunique : ∀ (x : aac f S) (y : E), y ∈ S →
      f x = f y → (x : E) ≠ y → y = (p x : E))
    (hinterior : MapsTo f (aac f S) (interior R))
    (mD : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y →
      Nonempty (arZ e f S R x y))
    (j : K → Y) (hji : Function.Injective j) (hjc : Qf j)
    (eDh : ∀ x, g (j x) = f x)
    (hrel : {v : Y × Y | v.1 ∈ T ∧ v.2 ∈ T ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
      (fun v : K × K ↦ (j v.1, j v.2)) ''
        {v | f v.1 = f v.2 ∧ (v.1 : E) ≠ v.2})
    (hnew : aac g T =
      j '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y})
    (hUS : U ⊆ S) (hVT : V ⊆ T)
    (hU : IsOpen ((Subtype.val : S → E) ⁻¹' U))
    (hV : IsOpen ((Subtype.val : T → Y) ⁻¹' V))
    (hf : Qg f S) (hg : Qg g T)
    (H : U ≃ₜ V) (bNs : ∀ x : U, g (H x) = f x)
    (an4 : aac g T ⊆ V) :
    Qc (aac g T) ∧ IsClosed (aac g T) ∧
      MapsTo g (aac g T) (interior R) ∧
      (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
        x ≠ y → x ≠ z → g x = g y → g x = g z → y = z) ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → g x = g y →
        Nonempty (arZ e g T R x y)) ∧
      IsLocallyInjective (fun x : T ↦ g x) := by
  have hc := mTQ hKS hK hG p hp hvalue hfree
    hunique j hjc hnew
  have z8 : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → g x = g y →
      Nonempty (arZ e g T R x y) := by
    intro x hx y hy hne hxy
    exact iSJ hS hT hUS hVT hU hV hf hg H
      bNs p hunique an4 (fun a ha b hb hab hne ↦ mD a ha b hb hne hab)
      x hx y hy hxy hne
  refine ⟨hc, hc.isClosed, ?_, ?_, z8,
    iSM hc.isClosed z8⟩
  · intro x hx
    obtain ⟨a, ⟨b, hab, hne⟩, rfl⟩ := hnew.subset hx
    rw [eDh]
    exact hinterior ⟨hKS a.property, b, hKS b.property, hab, hne⟩
  · intro x hx y hy z hz hxy hxz heq₁ heq₂
    apply mTT hKS j hji hrel
      (fun a ha b hb c hc hab hac hnab hnac ↦ ?_) x y z hx hy hz heq₁ heq₂ hxy hxz
    let a' : aac f S := ⟨a, ha, b, hb, hab, hnab⟩
    exact (hunique a' b hb hab hnab).trans (hunique a' c hc hac hnac).symm
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
theorem abbl
    {E X : Type*} [Qb E] {f g : E → X} {S T C : Set E}
    (hT : IsClosed T) (htrace : aac f S ∩ T = C)
    (lU : C ⊆ interior T) (aas : EqOn g f (S \ interior T))
    (hnew : aac g S = aac f (S \ interior T)) :
    IsOpen ((Subtype.val : S → E) ⁻¹' (S \ T)) ∧
      EqOn g f (S \ T) ∧ aac g S ⊆ S \ T := by
  have hopen : IsOpen ((Subtype.val : S → E) ⁻¹' (S \ T)) := by
    have heq : (Subtype.val : S → E) ⁻¹' (S \ T) =
        ((Subtype.val : S → E) ⁻¹' T)ᶜ := by
      ext x
      exact and_iff_right x.property
    rw [heq]
    exact (hT.preimage continuous_subtype_val).isOpen_compl
  refine ⟨hopen, fun x hx ↦ aas ⟨hx.1, fun h ↦ hx.2 (interior_subset h)⟩, ?_⟩
  intro x hx
  obtain ⟨hxK, y, hyK, hxy, hne⟩ := hnew.subset hx
  refine ⟨hxK.1, ?_⟩
  intro hxT
  exact hxK.2 (lU (htrace.subset ⟨⟨hxK.1, y, hyK.1, hxy, hne⟩, hxT⟩))
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem anM.abiK
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R) (hf : e5 e f D2)
    (he : j3 e R) (i : old.Index) (hi : old.mate i ≠ i)
    (S : SimplicialComplex ℝ V2) (hS : S.faces.Finite) (hSs : S.space = old.pieces i)
    {W : Set X} (hW : IsOpen W) (hAW : f '' old.pieces i ⊆ W) :
    ∃ D : aT0 old i, D.target ⊆ W := by
  classical
  obtain ⟨P, Q, U, V, O₀, B₀, hP, hQ, hPD, hQD, hPQ, hU, hV,
      hiU, hmV, hUP, hVQ, hiP, hmQ, hPi, hQi, bpB, akn,
      hO₀, hAO₀, abiM, duE, hB₀⟩ := old.kkw hf i hi
  let O := O₀ ∩ W
  let B (y : f '' old.pieces i) := (B₀ y).restrOpen W hW
  have hO : IsOpen O := hO₀.inter hW
  have hAO : f '' old.pieces i ⊆ O := fun y hy ↦ ⟨hAO₀ hy, hAW hy⟩
  have kL (x : V2) (hx : x ∈ D2) (hfx : f x ∈ O) :
      x ∈ P.space ∪ Q.space := abiM x hx hfx.1
  have hinter : O ∩ (f '' P.space ∩ f '' Q.space) = f '' old.pieces i := by
    apply Subset.antisymm
    · intro y hy
      exact duE.subset ⟨hy.1.1, hy.2⟩
    · intro y hy
      exact ⟨hAO hy, (duE.symm.subset hy).2⟩
  have hB (y : f '' old.pieces i) :
      (y : X) ∈ (B y).source ∧ (B y).source ⊆ O ∧
      (∀ k, (e k).symm.trans (B y) ∈ jz V3) ∧
      (∀ z ∈ (B y).source, z ∈ f '' P.space ↔ B y z 0 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ (B y).source, z ∈ f '' Q.space ↔ B y z 1 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ (B y).source,
        z ∈ f '' old.pieces i ↔ z ∈ R ∧ B y z 0 = 0 ∧ B y z 1 = 0) ∧
      ((B y).source ⊆ interior R ∨
        ((∀ z ∈ (B y).source, z ∈ R ↔ 0 ≤ B y z 2) ∧
          ∀ z ∈ (B y).source, z ∈ frontier R ↔ B y z 2 = 0)) := by
    refine ⟨⟨(hB₀ y).1, hAW y.property⟩,
      fun z hz ↦ ⟨(hB₀ y).2.1 hz.1, hz.2⟩, ?_,
      fun z hz ↦ (hB₀ y).2.2.2.1 z hz.1,
      fun z hz ↦ (hB₀ y).2.2.2.2.1 z hz.1,
      fun z hz ↦ (hB₀ y).2.2.2.2.2.1 z hz.1, ?_⟩
    · intro k
      apply (amL _).mpr
      exact ((amL _).mp ((hB₀ y).2.2.1 k)).mono
        ((e k).symm.trans (B y)).open_source (fun z hz ↦ ⟨hz.1, hz.2.1⟩)
    · rcases (hB₀ y).2.2.2.2.2.2 with hin | ⟨hr, hfr⟩
      · exact Or.inl (fun z hz ↦ hin hz.1)
      · exact Or.inr ⟨fun z hz ↦ hr z hz.1, fun z hz ↦ hfr z hz.1⟩
  let source : Fin 3 → SimplicialComplex ℝ V2 := ![P, Q, S]
  have hsource : ∀ j, (source j).faces.Finite := by
    intro j
    fin_cases j <;> assumption
  have hSD : S.space ⊆ D2 := fun x hx ↦ (old.aDw i (hSs ▸ hx)).1
  have cGA : ∀ j, (source j).space ⊆ D2 := by
    intro j
    fin_cases j <;> assumption
  have iUX := hf.restrict_finite S hS hSD
  have duo : ∀ j, e5 e f (source j).space := by
    intro j
    fin_cases j <;> assumption
  have hAc : Qc (f '' old.pieces i) :=
    (old.compact i).image_of_continuousOn
      (hf.continuousOn.mono (fun x hx ↦ (old.aDw i hx).1))
  have hAn : (f '' old.pieces i).Nonempty := (old.connected i).nonempty.image f
  obtain ⟨s, F, C, K0, J, H0, g, T, hC, hAC, hCO, hFc, akw, hsep, hK0,
      hJ, aGr, hJR, hJF, bQh, hT, hH0, hgc, hg, abw, r8⟩ :=
    iTf he hAc hAn hO hAO (fun _ : Fin 3 ↦ V2)
      source hsource (fun _ ↦ f) duo
  have htrace (Z : Set X) :
      K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' Z = F '' (C ∩ Z) := by
    ext z
    constructor
    · rintro ⟨hz, hgz⟩
      refine ⟨g z, ⟨(g z).property, hgz⟩, ?_⟩
      exact (congrArg F (hg ⟨z, hz⟩)).trans ((hH0 (H0.symm ⟨z, hz⟩)).symm.trans
        (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩)))
    · rintro ⟨x, hx, rfl⟩
      have hxK : F x ∈ K0.space := aGr.symm ▸ mem_image_of_mem F hx.1
      refine ⟨hxK, ?_⟩
      have hv : (g (F x) : X) = x := by
        simpa only [hH0, H0.symm_apply_apply] using hg (H0 ⟨x, hx.1⟩)
      change (g (F x) : X) ∈ Z
      rw [hv]
      exact hx.2
  let G (q : (K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) : Set _)) :=
    B ⟨g q, q.property.2⟩
  have hJa : (J (.inr 2)).space =
      K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) := by
    rw [bQh, htrace]
    change F '' (C ∩ (f '' S.space)) = _
    rw [hSs]
  have hJK (j : Sum Bool (Fin 3)) : (J j).space ⊆ K0.space := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := SimplicialComplex.mem_space_iff.mp hz
    exact K0.convexHull_subset_space ((hJ j).1 ht) hzt
  obtain ⟨K, L, hK, asp, hL, ac6⟩ := f5W
    e he.compatible he.cover K0 hK0 abw hAc.isClosed G
      (fun q k ↦ (hB ⟨g q, q.property.2⟩).2.2.1 k)
      (fun q ↦ (hB ⟨g q, q.property.2⟩).1)
      J (fun j ↦ (hJ j).2.1) hJK (.inr 2) hJa
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr asp.aaN.symm)
  refine ⟨{
    gam := hi
    source := source
    a9B := hsource
    ayI := cGA
    dY8 := duo
    dJx := hSs
    eC7 := hiP
    eC8 := hmQ
    disjoint := hPQ
    brY := hPi
    brZ := hQi
    bEg := U
    bEh := V
    kkx := hU
    kky := hV
    kkz := hiU
    kkA := hmV
    kkB := hUP
    kkC := hVQ
    target := O
    dFM := hO
    kkD := hAO
    b3s := kL
    intersection := hinter
    charts := B
    eDm := fun y ↦ (hB y).1
    eWK := fun y ↦ (hB y).2.1
    eDn := fun y ↦ (hB y).2.2.1
    gan := fun y ↦ (hB y).2.2.2.1
    gao := fun y ↦ (hB y).2.2.2.2.1
    dJb := fun y ↦ (hB y).2.2.2.2.2.1
    gaq := fun y ↦ (hB y).2.2.2.2.2.2
    sample := s
    graph := F
    core := C
    complex := K
    marks := L
    homeomorph := H
    inverse := g
    clips := T
    b6I := hC
    bEi := hAC
    bem := hCO
    b7Y := hFc
    dYd := akw
    bgq := hsep
    aJU := hK
    bh6 := fun j ↦ ⟨(hL j).1, hK.subset (hL j).1, (hL j).2.2⟩
    iUZ := asp.aaN.trans aGr
    duF := (hL (.inl false)).2.1.trans hJR
    dJy := (hL (.inl true)).2.1.trans hJF
    cWk := fun j ↦ (hL (.inr j)).2.1.trans (bQh j)
    bbw := fun j ↦ ⟨(hT j).1, (hT j).2.1, (hT j).2.2.1,
      (hT j).2.2.2.trans (hL (.inr j)).2.1.symm⟩
    bnB := hH0
    b6b := asp.aaN.symm ▸ hgc
    aU4 := fun z ↦ hg ⟨z, asp.aaN.subset z.property⟩
    bbs := asp.aaN.symm ▸ abw
    kkE := r8
    dJc := ?_
  }, fun _ hz ↦ hz.2⟩
  intro p hp
  obtain ⟨q, hq⟩ := ac6 p hp
  exact ⟨⟨g q, q.property.2⟩, hq⟩
theorem anM.abiN
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R) (hf : e5 e f D2)
    (he : j3 e R) (hin : MapsTo f D2 R)
    (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : old.Index) (hi : old.mate i ≠ i)
    {n : ℕ} (P : Polygon V2 (n + 3)) (hP : P.vH)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i)
    (hQ : Disjoint (old.pieces i) Q2) :
    ∃ (D : aT0 old i) (a : Q2 ≃ₜ old.pieces i),
      a.f8 ∧ D.target ⊆ interior R ∧ D.core ⊆ interior R ∧
      (∀ y, (D.charts y).source ⊆ interior R) ∧
      (D.source 2).space = P.boundary ℝ ∧ (D.clips 2).space = P.boundary ℝ ∧
      (D.marks (.inr 2)).space = (D.graph ∘ f) '' P.boundary ℝ ∧
      (D.marks (.inl true)).space = ∅ ∧
      (D.marks (.inl false)).space = D.complex.space ∧
      D2 ∩ f ⁻¹' D.core = (D.clips 0).space ∪ (D.clips 1).space := by
  obtain ⟨a, _, circle, ha, _, _, _, _, _, himage, lU, _⟩ :=
    old.abif hf hin cW i hi P hP hPi hPs hQ
  have fqU : f '' old.pieces i ⊆ interior R := by
    rw [← himage]
    rintro _ ⟨x, hx, rfl⟩
    exact lU hx
  obtain ⟨D, htarget⟩ := old.abiK hf he i hi
    (P.aSn hP) (P.bew hP)
    ((P.a69 hP).trans hPs) isOpen_interior fqU
  have lP : D.core ⊆ interior R := D.bem.trans htarget
  have aeG : (D.marks (.inr 2)).space = (D.graph ∘ f) '' P.boundary ℝ := by
    rw [← (D.bbw 2).2.2.2, D.e3s, hPs]
  have afW : (D.marks (.inl true)).space = ∅ := by
    rw [D.dJy]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨x, hx, _⟩
    exact disjoint_left.mp disjoint_interior_frontier (lP hx.1) hx.2
  have wD : (D.marks (.inl false)).space = D.complex.space := by
    rw [D.duF, D.iUZ,
      inter_eq_left.mpr (lP.trans interior_subset)]
  refine ⟨D, a, ha, htarget, lP, fun y ↦ (D.eWK y).trans htarget,
    D.dJx.trans hPs.symm, D.e3s.trans hPs.symm,
    aeG, afW, wD, ?_⟩
  rw [(D.bbw 0).2.1, (D.bbw 1).2.1]
  ext x
  constructor
  · rintro ⟨hx, hfx⟩
    rcases D.b3s x hx (D.bem hfx) with h0 | h1
    · exact Or.inl ⟨h0, hfx⟩
    · exact Or.inr ⟨h1, hfx⟩
  · rintro (h0 | h1)
    · exact ⟨D.ayI 0 h0.1, h0.2⟩
    · exact ⟨D.ayI 1 h1.1, h1.2⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem q50
    {E F : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qd F] [Qe ℝ F]
    [FiniteDimensional ℝ F] {S : Set E} {f : E → F}
    (hf : fF f S)
    (K : SimplicialComplex ℝ F) (hK : K.faces.Finite) :
    ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = S ∩ f ⁻¹' K.space := by
  classical
  let : Finite K.faces := hK.to_subtype
  have aqP (s : K.faces) : ∃ T : SimplicialComplex ℝ E,
      T.faces.Finite ∧ T.space = S ∩ f ⁻¹' convexHull ℝ (s.val : Set F) := by
    obtain ⟨cuts, ahw⟩ := s.val.cLO (K.indep s.property)
    obtain ⟨T, hT, hTs⟩ := hf.f73 cuts
    refine ⟨T, hT, hTs.trans ?_⟩
    rw [ahw]
    rfl
  choose T hT hTs using aqP
  obtain ⟨L, hL, hLs, _⟩ := SimplicialComplex.bcW T hT
  refine ⟨L, hL, hLs.trans ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨s, hs⟩ := mem_iUnion.mp hz
    rw [hTs s] at hs
    exact ⟨hs.1, K.convexHull_subset_space s.property hs.2⟩
  · intro hz
    obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz.2
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, (hTs ⟨s, hs⟩).symm ▸ ⟨hz.1, hzs⟩⟩
theorem aU6.iS8
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X} {x y : V2}
    (C : aU6 e f R x y) (K : SimplicialComplex ℝ V2)
    (hKD : K.space ⊆ D2) (hKC : MapsTo f K.space C.chart.source)
    (s : Finset V2) (hs : s ∈ K.faces) :
    convexHull ℝ (s : Set V2) ⊆ C.left ∨ convexHull ℝ (s : Set V2) ⊆ C.right := by
  let A := convexHull ℝ (s : Set V2)
  have hAD : A ⊆ D2 := (K.convexHull_subset_space hs).trans hKD
  have hAi : (Subtype.val : D2 → V2) '' (Subtype.val ⁻¹' A) = A := by
    ext z
    exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun hz => ⟨⟨z, hAD hz⟩, hz, rfl⟩⟩
  have hconn : IsPreconnected ((Subtype.val : D2 → V2) ⁻¹' A) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [hAi]
    exact (convex_convexHull ℝ _).isPreconnected
  have hcover : (Subtype.val : D2 → V2) ⁻¹' A ⊆
      Subtype.val ⁻¹' C.left ∪ Subtype.val ⁻¹' C.right := by
    intro z hz
    exact C.aS1.subset ⟨z.property, hKC (K.convexHull_subset_space hs hz)⟩
  have hdis : Disjoint ((Subtype.val : D2 → V2) ⁻¹' C.left) (Subtype.val ⁻¹' C.right) :=
    C.disjoint.preimage Subtype.val
  rcases hconn.subset_or_subset C.bEg C.bEh hdis hcover with hL | hR
  · exact Or.inl (fun z hz => hL (a := ⟨z, hAD hz⟩) hz)
  · exact Or.inr (fun z hz => hR (a := ⟨z, hAD hz⟩) hz)
theorem aU6.mUj
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X} {x y : V2}
    (C : aU6 e f R x y) (K : SimplicialComplex ℝ V2)
    (hKD : K.space ⊆ D2) (hKC : MapsTo f K.space C.chart.source) :
    (K.ayT C.left).space = K.space ∩ C.left ∧
    (K.ayT C.right).space = K.space ∩ C.right := by
  have kH (A B : Set V2) (hdis : Disjoint A B)
      (q7 : ∀ s ∈ K.faces, convexHull ℝ (s : Set V2) ⊆ A ∨
        convexHull ℝ (s : Set V2) ⊆ B) : (K.ayT A).space = K.space ∩ A := by
    ext z
    constructor
    · intro hz
      obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz
      refine ⟨K.convexHull_subset_space hs.1 hzs, ?_⟩
      rcases q7 s hs.1 with hA | hB
      · exact hA hzs
      · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs.1
        exact (disjoint_left.mp hdis (hs.2 v hv) (hB (subset_convexHull ℝ _ hv))).elim
    · rintro ⟨hz, hzA⟩
      obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz
      have hsA : convexHull ℝ (s : Set V2) ⊆ A :=
        (q7 s hs).resolve_right (fun hB => disjoint_left.mp hdis hzA (hB hzs))
      exact SimplicialComplex.mem_space_iff.mpr ⟨s,
        ⟨hs, fun v hv => hsA (subset_convexHull ℝ _ hv)⟩, hzs⟩
  exact ⟨kH C.left C.right C.disjoint (C.iS8 K hKD hKC),
    kH C.right C.left C.disjoint.symm (fun s hs => (C.iS8 K hKD hKC s hs).symm)⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
noncomputable def avw (j : Fin 2) : P2 →L[ℝ] P2 × ℝ :=
  if j = 0 then
    ((0 : P2 →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  else
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : P2 →L[ℝ] ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
theorem aVY (j : Fin 2) (x : P2) :
    avw j x = ((if j = 0 then (0, x.1) else (x.1, 0)), x.2) := by
  fin_cases j <;> rfl
theorem aXB {a b : ℝ} (j : Fin 2)
    {x : P2} (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
    avw j x ∈ oN ×ˢ Icc a b := by
  rw [aVY]
  refine ⟨?_, hx.2⟩
  rw [bQK]
  fin_cases j <;> simpa using (abs_le.mpr hx.1)
theorem gQ1 {a b : ℝ} (j : Fin 2)
    {x : P2} (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
    (avw j x).1 ∈ alP j := by
  rw [bBn _ (aXB j hx).1]
  fin_cases j <;> simp [aVY]
theorem f5R {a b : ℝ} (hab : a < b) (j : Fin 2) :
    fF (avw j) (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    gVE.kkK (show (0 : ℝ) < 1 by norm_num) hab
  exact ⟨K, hK, hKs, K.wY
    (avw j).toContinuousAffineMap⟩
theorem qM9
    {E : Type*} [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} (hab : a < b) (sigma : P2 × ℝ → E) (closing : Fin 2 → Bool)
    (hPL : fF sigma (oN ×ˢ Icc a b))
    (abD : ∀ x y : ↥(oN ×ˢ Icc a b),
      sigma x = sigma y ↔ x = y ∨
        ((x : P2 × ℝ).2 = a ∧ (y : P2 × ℝ).2 = b ∧
          bcX closing (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
        ((y : P2 × ℝ).2 = a ∧ (x : P2 × ℝ).2 = b ∧
          bcX closing (y : P2 × ℝ).1 = (x : P2 × ℝ).1))
    (S : Fin 2 → Set E) (C : Fin 2 → Set V2) (A : Set E)
    (u : ∀ j, S j ≃ₜ C j) (hu : ∀ j, (u j).f8)
    (n : Fin 2 → ℕ) (P : ∀ j, Polygon V2 (n j + 3))
    (hP : ∀ j, (P j).vH) (amM : ∀ j, Function.Injective (P j))
    (aer : ∀ j (x : ↥(oN ×ˢ Icc a b)),
      sigma x ∈ S j ↔ (x : P2 × ℝ).1 ∈ alP j)
    (mJ : ∀ x : ↥(oN ×ˢ Icc a b),
      sigma x ∈ A ↔ (x : P2 × ℝ).1 = (0, 0))
    (gva : ∀ j (z : S j), (u j z : V2) ∈ (P j).boundary ℝ ↔ (z : E) ∈ A) :
    ∀ j, closing j = true := by
  have hsign (j : Fin 2) : closing j.rev = true := by
    obtain ⟨v, hv, hvalue⟩ := hu j
    let f : P2 → V2 := v ∘ sigma ∘ avw j
    have hS (x : P2) (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
        sigma (avw j x) ∈ S j :=
      (aer j ⟨_, aXB j hx⟩).mpr (gQ1 j hx)
    have hfv (x : P2) (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
        f x = (u j ⟨sigma (avw j x), hS x hx⟩ : V2) :=
      (hvalue ⟨sigma (avw j x), hS x hx⟩).symm
    have hf : fF f (Icc (-1 : ℝ) 1 ×ˢ Icc a b) :=
      hv.comp (hPL.comp (f5R hab j)
        (fun _ hx => aXB j hx)) hS
    have hi : InjOn f (Ioo (-1 : ℝ) 1 ×ˢ Ioo a b) := by
      intro x hx y hy hxy
      have hx' : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
        ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2.1.le, hx.2.2.le⟩
      have hy' : y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
        ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2.1.le, hy.2.2.le⟩
      have hz : sigma (avw j x) = sigma (avw j y) := by
        rw [hfv x hx', hfv y hy'] at hxy
        exact congrArg Subtype.val ((u j).injective (Subtype.ext hxy))
      rcases (abD ⟨_, aXB j hx'⟩
        ⟨_, aXB j hy'⟩).mp hz with heq | heq | heq
      · have heq' := congrArg Subtype.val heq
        apply Prod.ext
        · have hh := congrArg (fun z : P2 × ℝ => if j = 0 then z.1.2 else z.1.1) heq'
          fin_cases j <;> simpa [aVY] using hh
        · simpa [aVY] using congrArg Prod.snd heq'
      · exact (hx.2.1.ne' (by simpa [aVY] using heq.1)).elim
      · exact (hy.2.1.ne' (by simpa [aVY] using heq.1)).elim
    have hfa (x : P2) (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
        f x ∈ (P j).boundary ℝ ↔ x.1 = 0 := by
      rw [hfv x hx, gva j, mJ ⟨_, aXB j hx⟩]
      fin_cases j <;> simp [aVY]
    have hc : f (1, a) = f ((if closing j.rev then 1 else -1), b) := by
      have hx : (1, a) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
        ⟨⟨by norm_num, le_rfl⟩, le_rfl, hab.le⟩
      have hy : ((if closing j.rev then 1 else -1), b) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b := by
        constructor
        · split <;> norm_num
        · exact ⟨hab.le, le_rfl⟩
      apply congrArg v
      apply (abD ⟨_, aXB j hx⟩
        ⟨_, aXB j hy⟩).mpr
      apply Or.inr ∘ Or.inl
      refine ⟨by simp [aVY], by simp [aVY], ?_⟩
      fin_cases j <;> simp [aVY, egb,
        Fin.rev]
    exact (P j).q9q
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) (hP j) (amM j)
      (by norm_num) hab hf hi hfa (closing j.rev) hc
  intro j
  simpa using hsign j.rev
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
theorem aT0.abjC
    (D : aT0 old i)
    (u : ∀ j : Fin 2, (D.marks (.inr j.castSucc)).space ≃ₜ (D.clips j.castSucc).space)
    (hu : ∀ (j : Fin 2) (z : (D.marks (.inr j.castSucc)).space),
      f (u j z) = (D.inverse z : X))
    (j : Fin 2) (z : (D.marks (.inr j.castSucc)).space) :
    (u j z : V2) ∈ old.pieces (if j = 0 then i else old.mate i) ↔
      (z : D.sample → ℝ × V3) ∈ (D.marks (.inr 2)).space := by
  have htrace := D.bRa (D.cWk 2) z
    (SimplicialComplex.zV (D.bh6 (.inr j.castSucc)).1 z.property)
  rw [D.dJx, ← hu j z] at htrace
  have hsource : (u j z : V2) ∈ (D.source j.castSucc).space := by
    exact ((D.bbw j.castSucc).2.1.subset (u j z).property).1
  have himage : f '' old.pieces (if j = 0 then i else old.mate i) =
      f '' old.pieces i := by
    fin_cases j
    · rfl
    · exact old.gVr i
  have an4 : old.pieces (if j = 0 then i else old.mate i) ⊆
      (D.source j.castSucc).space := by
    fin_cases j
    · exact D.eC7
    · exact D.eC8
  have hinj : InjOn f (D.source j.castSucc).space := by
    have hh : Topology.IsEmbedding (fun x : (D.source j.castSucc).space => f x) := by
      fin_cases j
      · exact D.brY
      · exact D.brZ
    intro x hx y hy hxy
    exact congrArg Subtype.val (hh.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  rw [htrace]
  constructor
  · exact fun hx => himage.subset (mem_image_of_mem f hx)
  · intro hx
    obtain ⟨w, hw, hval⟩ := himage.symm.subset hx
    exact hinj (an4 hw) hsource hval ▸ hw
theorem aT0.kjE
    (D : aT0 old i) {a b : ℝ} (hab : a < b)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3)) (closing : Fin 2 → Bool)
    (hPL : fF sigma (oN ×ˢ Icc a b))
    (abD : ∀ x y : ↥(oN ×ˢ Icc a b),
      sigma x = sigma y ↔ x = y ∨
        ((x : P2 × ℝ).2 = a ∧ (y : P2 × ℝ).2 = b ∧
          bcX closing (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
        ((y : P2 × ℝ).2 = a ∧ (x : P2 × ℝ).2 = b ∧
          bcX closing (y : P2 × ℝ).1 = (x : P2 × ℝ).1))
    (n : Fin 2 → ℕ) (P : ∀ j, Polygon V2 (n j + 3))
    (hP : ∀ j, (P j).vH) (amM : ∀ j, Function.Injective (P j))
    (fq : ∀ j, (P j).boundary ℝ = old.pieces (if j = 0 then i else old.mate i))
    (aer : ∀ (j : Fin 2) (x : ↥(oN ×ˢ Icc a b)),
      sigma x ∈ (D.marks (.inr j.castSucc)).space ↔
        (x : P2 × ℝ).1 ∈ alP j)
    (mJ : ∀ x : ↥(oN ×ˢ Icc a b),
      sigma x ∈ (D.marks (.inr 2)).space ↔ (x : P2 × ℝ).1 = (0, 0)) :
    ∃ phi : Fin 2 → P2 → V2,
      (∀ j, closing j = true) ∧
      (∀ j, fF (phi j) (Icc (-1 : ℝ) 1 ×ˢ Icc a b)) ∧
      (∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b, phi j x ∈ (D.clips j.castSucc).space) ∧
      (∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
        f (phi j x) = (D.inverse (sigma (avw j x)) : X)) ∧
      (∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
        D.graph (f (phi j x)) = sigma (avw j x)) ∧
      (∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
        phi j x ∈ (P j).boundary ℝ ↔ x.1 = 0) ∧
      ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
        phi j x = phi j y ↔ x.1 = y.1 ∧
          (x.2 = y.2 ∨ (x.2 = a ∧ y.2 = b) ∨ (y.2 = a ∧ x.2 = b)) := by
  classical
  obtain ⟨u, hu, dZw, abjD, _, _, _⟩ := D.abjE
  have q9D (j : Fin 2) (z : (D.marks (.inr j.castSucc)).space) :
      (u j z : V2) ∈ (P j).boundary ℝ ↔
        (z : D.sample → ℝ × V3) ∈ (D.marks (.inr 2)).space := by
    rw [fq j]
    exact D.abjC u dZw j z
  have bzc := qM9 hab sigma closing hPL abD
    (fun j : Fin 2 => (D.marks (.inr j.castSucc)).space)
    (fun j : Fin 2 => (D.clips j.castSucc).space) (D.marks (.inr 2)).space
    u (fun j => (hu j).1) n P hP amM aer mJ q9D
  choose v hv hvalue using fun j => (hu j).1
  let phi : Fin 2 → P2 → V2 := fun j => v j ∘ sigma ∘ avw j
  have hS (j : Fin 2) (x : P2) (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
      sigma (avw j x) ∈ (D.marks (.inr j.castSucc)).space :=
    (aer j ⟨_, aXB j hx⟩).mpr (gQ1 j hx)
  have jw (j : Fin 2) (x : P2) (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
      phi j x = (u j ⟨sigma (avw j x), hS j x hx⟩ : V2) :=
    (hvalue j ⟨sigma (avw j x), hS j x hx⟩).symm
  refine ⟨phi, bzc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (hv j).comp (hPL.comp (f5R hab j)
      (fun _ hx => aXB j hx)) (hS j)
  · intro j x hx
    rw [jw j x hx]
    exact (u j ⟨_, hS j x hx⟩).property
  · intro j x hx
    rw [jw j x hx]
    exact dZw j _
  · intro j x hx
    rw [jw j x hx]
    exact abjD j _
  · intro j x hx
    rw [jw j x hx, q9D, mJ ⟨_, aXB j hx⟩]
    fin_cases j <;> simp [aVY]
  · intro j x hx y hy
    have heq : phi j x = phi j y ↔
        sigma (avw j x) = sigma (avw j y) := by
      rw [jw j x hx, jw j y hy]
      constructor
      · intro h
        exact congrArg Subtype.val ((u j).injective (Subtype.ext h))
      · intro h
        exact congrArg (fun z => (u j z : V2)) (Subtype.ext h)
    rw [heq, abD ⟨_, aXB j hx⟩ ⟨_, aXB j hy⟩]
    simp only [Subtype.ext_iff, egb, bzc, ↓reduceIte,
      one_mul, aVY]
    fin_cases j <;> simp [Prod.mk.injEq, and_or_left, and_comm, and_assoc, eq_comm]
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
theorem anM.mZv
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R) (hf : e5 e f D2)
    (he : j3 e R) (i : old.Index)
    (hball : c8 ℝ (old.pieces i) (old.pieces i ∩ Q2))
    (hin : MapsTo f D2 R) (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2) :
    ∃ D : aT0 old i,
      letI : ∀ j, Fintype (D.marks j).faces := fun j ↦ (D.bh6 j).2.1.fintype
      ∃ (a : I01 ≃ₜ old.pieces i)
      (b : I01 ≃ₜ (D.marks (.inr 2)).space)
      (iG : ↥(oN ×ˢ I01) ≃ₜ
        ((D.marks (.inl false)).ai9 (D.marks (.inr 2))).space),
      a.f8 ∧ b.f8 ∧ iG.f8 ∧
      (∀ t : I01, (b t : D.sample → ℝ × V3) = D.graph (f (a t))) ∧
      (∀ t : I01, (D.inverse (b t) : X) = f (a t)) ∧
      (∀ t : I01, (iG ⟨((0, 0), t), axu 0 false
        (left_mem_segment ℝ _ _), t.property⟩ : D.sample → ℝ × V3) = b t) ∧
      (∀ j (x : ↥(oN ×ˢ I01)),
        (x : (ℝ × ℝ) × ℝ).1 ∈ alP j ↔
          (iG x : D.sample → ℝ × V3) ∈ (D.marks (.inr j.castSucc)).space) ∧
      ∀ x : ↥(oN ×ˢ I01),
        (iG x : D.sample → ℝ × V3) ∈ (D.marks (.inl true)).space ↔
          (x : (ℝ × ℝ) × ℝ).2 = 0 ∨ (x : (ℝ × ℝ) × ℝ).2 = 1 := by
  classical
  obtain ⟨D⟩ := old.mZw hf he i hball hin cW
  obtain ⟨a, b, ha, hb, atC, hgb, kS⟩ := D.mZx hf hin cW hball
  let _ : Fintype D.complex.faces := D.aJU.fintype
  let _ (j) : Fintype (D.marks j).faces := (D.bh6 j).2.1.fintype
  have hAR : f '' old.pieces i ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    exact hin (old.aDw i hx).1
  have hAF : ((f '' old.pieces i) ∩ frontier R).Finite := by
    obtain ⟨p, q, _, hpq⟩ := hball.brT
    have hfin : (old.pieces i ∩ Q2).Finite := hpq.symm ▸ (Set.toFinite {p, q})
    apply (hfin.image f).subset
    rintro y ⟨⟨x, hx, rfl⟩, hxf⟩
    exact ⟨x, ⟨hx, (cW x (old.aDw i hx).1).mp hxf⟩, rfl⟩
  have afn (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) :
      z ∈ (D.marks (.inr 2)).space ↔ (D.inverse z : X) ∈ f '' old.pieces i := by
    have h := D.bRa (D.cWk 2) z hz
    simpa only [D.dJx] using h
  choose point hmap n8 using fun p : (D.marks (.inr 2)).vertices ↦
    D.dJc p p.property
  let B (p : (D.marks (.inr 2)).vertices) := D.charts (point p)
  have hB (p : (D.marks (.inr 2)).vertices) :
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space (B p).source ∧
      (D.complex.jZ p).n9 (fun z ↦ B p (D.inverse z)) ∧
      (∀ y ∈ (B p).source, y ∈ f '' old.pieces i ↔
        y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ j : Fin 2, ∀ y ∈ (B p).source,
        y ∈ f '' (D.source j.castSucc).space ↔ y ∈ R ∧ B p y j.castSucc = 0 := by
    refine ⟨hmap p, n8 p, D.dJb (point p), ?_⟩
    intro j y hy
    fin_cases j
    · exact (D.gan (point p) y hy).trans and_comm
    · exact (D.gao (point p) y hy).trans and_comm
  obtain ⟨iG, ajU, mJ, aer, rP⟩ := mEd
    D.bEi hAR hAF (fun j : Fin 2 ↦ f '' (D.source j.castSucc).space)
    D.complex D.graph D.b7Y D.homeomorph D.bnB
    D.inverse D.aU4 D.bbs D.marks
    (fun j ↦ (D.bh6 j).1) (fun j ↦ (D.bh6 j).2.2)
    (.inl false) (.inl true) (.inr 2) (fun j : Fin 2 ↦ .inr j.castSucc)
    (D.bRa D.duF) (D.bRa D.dJy) afn
    (fun j ↦ D.bRa (D.cWk j.castSucc)) B (by
      convert hB using 1
      have hdec : (fun a b : D.sample → ℝ × V3 ↦ Fintype.decidablePiFintype a b) =
          Classical.decEq _ := Subsingleton.elim _ _
      rw [hdec])
    (fun p ↦ D.gaq (point p)) b hb kS
  exact ⟨D, a, b, iG, ha, hb, ajU, atC, hgb, mJ, aer, rP⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
set_option maxHeartbeats 1600000 in
theorem bny.q0v
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    {base : wS} {aEH : Subgroup (Qj wS base)}
    {old : aSq t R wS base aEH}
    (data : bny step old)
    (a : D) (w : a3z (step.projection ∘ step.inclusion))
    (c : V3 ≃L[ℝ] C3) (Q : Qa s.Carrier V3)
    (J K : SimplicialComplex ℝ V3)
    (hJQ : J.space ⊆ Q.target)
    (akn : ∀ k, (s.charts k).symm.trans Q ∈ jz V3)
    (hQzero : Q (step.projection (step.inclusion (data.initial.map a))) = 0)
    (hKs : K.space = (w.right.trans Q) ''
      (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space)
    (adH : ∀ y ∈ Q.source,
      y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
        0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0)
    (hbad : ∀ y ∈ Q.source,
      y ∈ (fun z : V2 × V2 =>
        step.projection (step.inclusion (data.initial.map z.1))) '' data.exceptional →
      y = step.projection (step.inclusion (data.initial.map a)))
    (v : V3) (hvK : v ∈ K.space) (hvJ : v ∈ interior J.space)
    (dOQ : 0 < (c v).1.1) (aom : (c v).2 = 0) :
    ∃ T : Qa V3 C3,
      (0 : V3) ∈ T.source ∧ T 0 = 0 ∧ k7 T.symm T.target ∧
      (∀ z ∈ T.source, z ∈ (fun x : V3 => -v + x) '' K.space ↔ (T z).1.1 = 0) ∧
      ∀ z ∈ T.source, (c z).2 = 0 ↔ (T z).2 = 0 := by
  classical
  let initial := data.initial
  let p := step.projection ∘ step.inclusion
  let lower := p ∘ initial.map
  let bad := (fun z : V2 × V2 => lower z.1) '' data.exceptional
  have hv0 : v ≠ 0 := by
    intro heq
    simp [heq] at dOQ
  let y := Q.symm v
  have hyQ : y ∈ Q.source := Q.map_target (hJQ (interior_subset hvJ))
  have hQy : Q y = v := Q.right_inv (hJQ (interior_subset hvJ))
  obtain ⟨xr, ⟨⟨ur, hur, hru⟩, hxr⟩, hrv⟩ := (hKs.subset hvK).1
  have hyr : p xr = y := by
    have iQG : w.right xr ∈ Q.source := hxr.2
    rw [congrFun w.arF xr] at iQG
    apply Q.injOn iQG hyQ
    change Q (w.right xr) = v at hrv
    rw [congrFun w.arF xr] at hrv
    exact hrv.trans hQy.symm
  have hleft : y ∈ p '' (initial.map '' D ∩ w.left.source) :=
    (adH y hyQ).mpr (by rw [hQy]; exact ⟨dOQ.le, aom⟩)
  obtain ⟨xl, ⟨⟨ul, hul, hlu⟩, hxl⟩, hly⟩ := hleft
  let al : D := ⟨ul, hul⟩
  let ar : D := ⟨ur, hur⟩
  have mON : al ≠ ar := by
    intro heq
    have he : xl = xr :=
      hlu.symm.trans ((congrArg initial.map (congrArg Subtype.val heq)).trans hru)
    exact w.disjoint.ne_of_mem hxl hxr.1 he
  have jG : lower al = y := (congrArg p hlu).trans hly
  have j4 : lower ar = y := (congrArg p hru).trans hyr
  have mOO : ((al : V2), (ar : V2)) ∉ data.exceptional := by
    intro hmem
    have bZA : y ∈ bad := ⟨((al : V2), (ar : V2)), hmem, jG⟩
    have f8c : y = lower a := hbad y hyQ bZA
    exact hv0 (hQy.symm.trans ((congrArg Q f8c).trans hQzero))
  obtain ⟨a', b', w', c', T, horder, ha', hb', hyT, _hTinside, aGz,
    aw1, _hTbranches, _hTwhole, iQH, iQI⟩ :=
    data.crossings al ar mON (jG.trans j4.symm) mOO Q.source Q.open_source
      (by change lower al ∈ Q.source; rw [jG]; exact hyQ)
  have iQJ : y ∈ T.source := by
    change lower al ∈ T.source at hyT
    exact jG ▸ hyT
  have hTy : T y = 0 := by
    change T (lower al) = 0 at aGz
    simpa only [jG] using aGz
  obtain ⟨left, right, coord, mOP, mOQ, hleq, hreq,
    e18, e19⟩ :
      ∃ (left right : Qa t.Carrier s.Carrier)
        (coord : V3 ≃L[ℝ] C3),
        xl ∈ left.source ∧ xr ∈ right.source ∧
        (left : t.Carrier → s.Carrier) = p ∧
        (right : t.Carrier → s.Carrier) = p ∧
        (∀ x ∈ T.source, x ∈ p '' (initial.map '' D ∩ left.source) ↔
          (coord (T x)).2 = 0) ∧
        ∀ x ∈ T.source, x ∈ p '' (initial.map '' D ∩ right.source) ↔
          (coord (T x)).1.1 = 0 := by
    rcases horder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨w'.left, w'.right, c', hlu ▸ ha', hru ▸ hb',
        w'.aU2, w'.arF, iQH, iQI⟩
    · let perm : C3 ≃ₗ[ℝ] C3 :=
        { toFun := fun z => ((z.2, z.1.2), z.1.1)
          invFun := fun z => ((z.2, z.1.2), z.1.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact ⟨w'.right, w'.left, c'.trans perm.toContinuousLinearEquiv,
        hlu ▸ hb', hru ▸ ha', w'.arF, w'.aU2, iQI, iQH⟩
  let V₀ := (w.left.target ∩ w.left.symm ⁻¹' left.source) ∩
    (w.right.target ∩ w.right.symm ⁻¹' right.source)
  have hV₀ : IsOpen V₀ := (w.left.symm.isOpen_inter_preimage left.open_source).inter
    (w.right.symm.isOpen_inter_preimage right.open_source)
  have hyV₀ : y ∈ V₀ := by
    have f8d : w.left xl = y := by rw [congrFun w.aU2 xl]; exact hly
    have f4z : w.right xr = y := by rw [congrFun w.arF xr]; exact hyr
    refine ⟨⟨f8d ▸ w.left.map_source hxl, ?_⟩,
      ⟨f4z ▸ w.right.map_source hxr.1, ?_⟩⟩
    · change w.left.symm y ∈ left.source
      rw [← f8d, w.left.left_inv hxl]
      exact mOP
    · change w.right.symm y ∈ right.source
      rw [← f4z, w.right.left_inv hxr.1]
      exact mOQ
  let V := V₀ ∩ (Q.source ∩ Q ⁻¹' {x | 0 < (c x).1.1})
  have aa1G : IsOpen {x : V3 | 0 < (c x).1.1} :=
    isOpen_lt continuous_const (c.continuous.fst.fst)
  have hV : IsOpen V := hV₀.inter (Q.isOpen_inter_preimage aa1G)
  have hyV : y ∈ V := ⟨hyV₀, hyQ, by
    change 0 < (c (Q y)).1.1
    rw [hQy]
    exact dOQ⟩
  have dtZ (A B : Qa t.Carrier s.Carrier)
      (hA : (A : t.Carrier → s.Carrier) = p)
      (hB : (B : t.Carrier → s.Carrier) = p) (x : s.Carrier)
      (hx : x ∈ A.target ∩ A.symm ⁻¹' B.source) :
      (x ∈ p '' (initial.map '' D ∩ A.source) ↔
        x ∈ p '' (initial.map '' D ∩ B.source)) := by
    have hp : p (A.symm x) = x := by rw [← hA]; exact A.right_inv hx.1
    have hAx := A.map_target hx.1
    constructor
    · rintro ⟨u, ⟨hu, huA⟩, hux⟩
      have heu : u = A.symm x := A.injOn huA hAx (by rw [hA]; exact hux.trans hp.symm)
      exact ⟨u, ⟨hu, heu.symm ▸ hx.2⟩, hux⟩
    · rintro ⟨u, ⟨hu, huB⟩, hux⟩
      have heu : u = A.symm x := B.injOn huB hx.2 (by rw [hB]; exact hux.trans hp.symm)
      exact ⟨u, ⟨hu, heu.symm ▸ hAx⟩, hux⟩
  obtain ⟨i, hyi⟩ := s.cover y
  let A := (s.charts i).symm.trans Q
  let B := (s.charts i).symm.trans T
  let F := A.symm.trans B
  have hF : F ∈ jz V3 :=
    (jz V3).trans ((jz V3).symm (akn i)) (aw1 i)
  have mOR : v ∈ A.target := ⟨hJQ (interior_subset hvJ), hyi⟩
  have mOS : A.symm v ∈ B.source := by
    refine ⟨(s.charts i).map_source hyi, ?_⟩
    change (s.charts i).symm ((s.charts i) y) ∈ T.source
    rw [(s.charts i).left_inv hyi]
    exact iQJ
  have hvF : v ∈ F.source := ⟨mOR, mOS⟩
  have cpA (z : V3) (hz : z ∈ F.source) : F z = T (Q.symm z) := by
    change T ((s.charts i).symm ((s.charts i) (Q.symm z))) = T (Q.symm z)
    rw [(s.charts i).left_inv hz.1.2]
  let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
  have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
  have dt0 : shift.symm 0 = v := by rw [← hshift, shift.symm_apply_apply]
  let b7S := coord.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv
  let H₀ := shift.symm.toHomeomorph.toOpenPartialHomeomorph.trans
    (F.trans b7S.toHomeomorph.toOpenPartialHomeomorph)
  let O := shift '' (interior J.space ∩ (Q.target ∩ Q.symm ⁻¹' V))
  have hO : IsOpen O := shift.toHomeomorph.isOpenMap _
    (isOpen_interior.inter (Q.symm.isOpen_inter_preimage hV))
  let H := H₀.restrOpen O hO
  have a6S : (0 : V3) ∈ H.source := by
    refine ⟨⟨mem_univ _, ?_, mem_univ _⟩, ?_⟩
    · change shift.symm 0 ∈ F.source
      rw [dt0]
      exact hvF
    · exact ⟨v, ⟨hvJ, hJQ (interior_subset hvJ), hyV⟩, hshift⟩
  have bkv : H 0 = 0 := by
    change b7S (F (shift.symm 0)) = 0
    rw [dt0, cpA v hvF, hTy]
    exact map_zero coord
  have aNc : k7 H.symm H.target := by
    have fO := hF.2.comp
      (adV b7S.symm.toContinuousAffineMap isOpen_univ)
    have kJ := (adV
      shift.toContinuousAffineMap isOpen_univ).comp fO
    apply kJ.mono H.open_target
    intro z hz
    exact ⟨⟨mem_univ _, hz.1.1.2⟩, mem_univ _⟩
  have a58 := K.wY shift.toContinuousAffineMap
  let aDF := a58.afc shift.injective.injOn
  have bKh : aDF.space = shift '' K.space :=
    a58.akX shift.injective.injOn
  let height : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  have ju (z : V3) : height (shift z) = (c z).2 := by
    change (c (-v + z)).2 = (c z).2
    rw [map_add, map_neg]
    change -(c v).2 + (c z).2 = (c z).2
    rw [aom, neg_zero, zero_add]
  have aqU (z : V3) (hz : z ∈ H.source) :
      (z ∈ aDF.space ↔ (H z).1.1 = 0) ∧
        (height z = 0 ↔ (H z).2 = 0) := by
    let x := shift.symm z
    let y' := Q.symm x
    have hxF : x ∈ F.source := hz.1.2.1
    have hxJ : x ∈ interior J.space := by
      obtain ⟨a, ha, haz⟩ := hz.2
      change shift.symm z ∈ interior J.space
      rw [← haz, shift.symm_apply_apply]
      exact ha.1
    have gTy : y' ∈ V := by
      obtain ⟨a, ha, haz⟩ := hz.2
      change Q.symm (shift.symm z) ∈ V
      rw [← haz, shift.symm_apply_apply]
      exact ha.2.2
    have f8e : y' ∈ Q.source := Q.map_target (hJQ (interior_subset hxJ))
    have iQK : y' ∈ T.source := by
      have h := hxF.2.2
      change (s.charts i).symm ((s.charts i) y') ∈ T.source at h
      rwa [(s.charts i).left_inv hxF.1.2] at h
    have fuJ : Q y' = x := Q.right_inv (hJQ (interior_subset hxJ))
    have e2a : x ∈ K.space ↔
        y' ∈ p '' (initial.map '' D ∩ w.right.source) := by
      rw [hKs]
      constructor
      · rintro ⟨⟨u, ⟨hu, huT⟩, hux⟩, _⟩
        refine ⟨u, ⟨hu, huT.1⟩, ?_⟩
        have huQ : w.right u ∈ Q.source := huT.2
        rw [congrFun w.arF u] at huQ
        apply Q.injOn huQ f8e
        change Q (w.right u) = x at hux
        rw [congrFun w.arF u] at hux
        exact hux.trans fuJ.symm
      · rintro ⟨u, ⟨hu, huw⟩, huy⟩
        refine ⟨⟨u, ⟨hu, huw, ?_⟩, ?_⟩, interior_subset hxJ⟩
        · change w.right u ∈ Q.source
          rw [congrFun w.arF u]
          change p u ∈ Q.source
          rw [huy]
          exact f8e
        · change Q (w.right u) = x
          rw [congrFun w.arF u]
          change Q (p u) = x
          rw [huy, fuJ]
    have f8l : 0 < (c x).1.1 := by
      have hh := gTy.2.2
      change 0 < (c (Q y')).1.1 at hh
      rwa [fuJ] at hh
    have dXK : (c x).2 = 0 ↔
        y' ∈ p '' (initial.map '' D ∩ w.left.source) := by
      simpa only [fuJ, and_iff_right f8l.le] using (adH y' f8e).symm
    have wL : z ∈ aDF.space ↔ x ∈ K.space := by
      rw [bKh]
      constructor
      · rintro ⟨u, hu, huz⟩
        change shift.symm z ∈ K.space
        rwa [← huz, shift.symm_apply_apply]
      · intro h
        exact ⟨x, h, shift.apply_symm_apply z⟩
    have e2b : height z = (c x).2 := by
      have hh := ju x
      change height (shift (shift.symm z)) = (c x).2 at hh
      simpa only [shift.apply_symm_apply] using hh
    have anh : H z = coord (T y') := by
      change b7S (F x) = coord (T y')
      rw [cpA x hxF]
      rfl
    constructor
    · rw [wL, e2a, dtZ w.right right w.arF hreq y' gTy.1.2,
        e19 y' iQK, anh]
    · rw [e2b, dXK, dtZ w.left left w.aU2 hleq y' gTy.1.1,
        e18 y' iQK, anh]
  refine ⟨H, a6S, bkv, aNc, ?_, fun z hz => (aqU z hz).2⟩
  intro z hz
  change z ∈ shift '' K.space ↔ (H z).1.1 = 0
  rw [← bKh]
  exact (aqU z hz).1
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex Topology unitInterval
open scoped Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
set_option maxHeartbeats 1600000 in
theorem bny.aa1B
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    {base : wS} {aEH : Subgroup (FundamentalGroup wS base)}
    (old : aSq t R wS base aEH)
    (data : bny step old) :
    let initial := data.initial
    ∀ a b : D, a ≠ b → (a : V2) ∈ Rim →
        step.projection (step.inclusion (initial.map a)) =
          step.projection (step.inclusion (initial.map b)) →
        ∀ U : Set s.Carrier, IsOpen U →
          step.projection (step.inclusion (initial.map a)) ∈ U →
          ∀ ε : ℝ, 0 < ε →
          ∃ (w : a3z (step.projection ∘ step.inclusion))
            (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
            (J C₀ B K : SimplicialComplex ℝ V3) (q : V3 → V2)
            (H : aCl J.space C₀.space ε)
            (G : I → t.Carrier ≃ₜ t.Carrier)
            (new : aSq t R wS base aEH)
            (eta : initial.rim.Homotopy new.rim),
            initial.map a ∈ w.left.source ∧ initial.map b ∈ w.right.source ∧
            step.projection (step.inclusion (initial.map a)) ∈ Q.source ∧
            Q (step.projection (step.inclusion (initial.map a))) = 0 ∧
            Q.source ⊆ U ∩ w.target ∧ J.faces.Finite ∧ J.space ⊆ Q.target ∧
            (∀ k, (s.charts k).symm.trans Q ∈ jz V3) ∧
            (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
              (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3) ∧
            (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
              (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
            Continuous (fun z : I × t.Carrier => G z.1 z.2) ∧
            Continuous (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
            (∀ x, G 0 x = x) ∧
            (∀ u, EqOn (G u)
              ((w.right.trans Q).symm ∘ H.map u ∘ (w.right.trans Q))
                (w.right.trans Q).source) ∧
            (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' J.space)ᶜ) ∧
            (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' C₀.space)) ∧
            (∀ u, EqOn (G u) id w.left.source) ∧
            (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
              (G u) ⁻¹' frontier (t.projection ⁻¹' R) = frontier (t.projection ⁻¹' R) ∧
              (G u) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS) ∧
            (∀ u k l, (t.charts k).symm.trans
              ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz V3) ∧
            (∀ x, new.map x = G 1 (initial.map x)) ∧
            new.aFh = initial.aFh.trans (eta.evalAt ajf) ∧
            B.faces.Finite ∧ K.faces.Finite ∧ K ≤ B ∧
            B.space = (w.right.trans Q) ''
              (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
            K.space = (w.right.trans Q) ''
              (new.map '' Rim ∩ (w.right.trans Q).source) ∩ J.space ∧
            K.space = B.space ∩ {z | (c z).1.1 = 0} ∧
            B.n9 q ∧ InjOn q B.space ∧ MapsTo q B.space D ∧
            (∀ z ∈ B.space, z ∈ K.space ↔ q z ∈ Rim) ∧
            (∀ v ∈ K.vertices, (c v).2 ≠ 0) ∧
            (∀ z ∈ K.space, z ∈ interior J.space → (c z).2 = 0 →
              ∀ W : Set s.Carrier, IsOpen W → Q.symm z ∈ W →
                ∃ T : OpenPartialHomeomorph s.Carrier V3,
                  Q.symm z ∈ T.source ∧ T (Q.symm z) = 0 ∧ T.source ⊆ W ∩ Q.source ∧
                  (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
                  (step.projection ∘ step.inclusion) ⁻¹' T.source =
                    (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                      (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                  (∀ y ∈ T.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (T y)).2) ∧
                  (∀ y ∈ T.source,
                    y ∈ frontier (s.projection ⁻¹' R) ↔ (c (T y)).2 = 0) ∧
                  (∀ y ∈ T.source,
                    y ∈ (step.projection ∘ step.inclusion) ''
                      (new.map '' D ∩ w.left.source) ↔
                        0 ≤ (c (T y)).2 ∧ (c (T y)).1.1 = 0) ∧
                  ∀ y ∈ T.source,
                    y ∈ (step.projection ∘ step.inclusion) ''
                      (new.map '' D ∩ w.right.source) ↔
                        0 ≤ (c (T y)).2 ∧ (c (T y)).1.2 = 0) ∧
            Nonempty (gTE initial.map (w.right.trans Q) c J C₀ B q ε H) ∧
            (∀ y ∈ Q.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1) ∧
            (∀ y ∈ Q.source,
              y ∈ (step.projection ∘ step.inclusion) '' (initial.map '' D ∩ w.left.source) ↔
                0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) ∧
            (∀ y ∈ Q.source,
              y ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.left.source) ↔
                0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) ∧
            (∀ y ∈ Q.source,
              y ∈ (fun z : V2 × V2 ↦
                step.projection (step.inclusion (initial.map z.1))) '' data.exceptional →
              y = step.projection (step.inclusion (initial.map a))) ∧
            ∃ (Z : SimplicialComplex ℝ (V2 × V2)) (E : SimplicialComplex ℝ V2)
              (first : Z.space ≃ₜ E.space),
              Z.faces.Finite ∧ E.faces.Finite ∧
              Z.space = {z | z.1 ∈ D ∧ z.2 ∈ D ∧
                step.projection (step.inclusion (new.map z.1)) =
                  step.projection (step.inclusion (new.map z.2)) ∧ z.1 ≠ z.2} ∧
              E.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
                step.projection (step.inclusion (new.map x)) =
                  step.projection (step.inclusion (new.map y))} ∧
              first.f8 ∧ first.symm.f8 ∧
              ∀ z : Z.space, (first z : V2) = z.val.1 := by
  classical
  dsimp only
  let initial := data.initial
  let As := data.A
  let E₀ := data.exceptional
  have aa1Y := data.iQ1
  have q0Y := data.bh4
  have hZ₀s := data.e2e
  have hE₀ := data.iQF
  have khx := data.iQX
  let p := step.projection ∘ step.inclusion
  let lower := p ∘ initial.map
  let bad := (fun z : V2 × V2 => lower z.1) '' E₀
  have hbad : bad.Finite := hE₀.image _
  have aa10 (x y : D) (hxy : x ≠ y) (hx : (x : V2) ∈ Rim)
      (heq : lower x = lower y) : ((x : V2), (y : V2)) ∈ E₀ := by
    obtain ⟨face, n8, aGG⟩ := mem_space_iff.mp (q0Y.symm.subset hx)
    have hcard : face.card ≤ 2 := by
      have hint : interior As.space = ∅ := by rw [q0Y, interior_sphere']
      simpa using As.fsQ hint n8
    apply khx.symm.subset
    refine ⟨hZ₀s.symm.subset ⟨x.property, y.property, heq, ?_⟩,
      face, aa1Y n8, hcard, Or.inl aGG⟩
    exact fun h => hxy (Subtype.ext h)
  intro a b hab bG7 hpair U hU haU ε hε
  let W₀ := U \ (bad \ {lower a})
  have hW₀ : IsOpen W₀ := hU.sdiff (hbad.subset sdiff_subset).isClosed
  have haW₀ : lower a ∈ W₀ := ⟨haU, fun h => h.2 rfl⟩
  obtain ⟨w, c, Q, J, B₀, P, C₀, K₀, K₁, B, K, q, ρ, H, G, new, eta,
    ha, hb, haQ, hQzero, hQW, akn, bfn, wD, cW,
    hJ, hJQ, bQY, hρ, _hball, hPr, a35, mPM, _hK₀s, ehk,
    _hKfaces, mPE, hzero, oL, hG, apS, aoQ, _hformula,
    anQ, _hGprotected, bU0, bEa, anu, b3n, abf,
    iQ0, e2d, hB, hK, hKB, hBs, hKs, a0F, hqB, hqi,
    hqD, cMh, k9, history, relation⟩ :=
    step.aa1U he hF hopen initial a b hab bG7 hpair
      hW₀ haW₀ hε
  have aa12 (y : s.Carrier) (hy : y ∈ Q.source) (bZA : y ∈ bad) :
      y = lower a := by
    by_contra hn
    exact (hQW hy).1.2 ⟨bZA, hn⟩
  have auI (v : V3) (hv : v ∈ K₁.vertices) : (c v).2 ≠ 0 := by
    intro aom
    have q0Z := ehk.subset (K₁.vertices_subset_space hv)
    have hvP := q0Z.1
    have hvJ := (hPr.subset hvP).2
    have hv0 : v ≠ 0 := by
      intro heq
      rcases q0Z.2 with hC | cW
      · exact (mPM.subset hC).2 (heq.symm ▸ mem_ball_self hρ)
      · exact cW.2 (heq.symm ▸ bQY)
    let y := Q.symm v
    have hyQ : y ∈ Q.source := Q.map_target (hJQ hvJ)
    have hQy : Q y = v := Q.right_inv (hJQ hvJ)
    obtain ⟨xr, ⟨⟨ur, hur, hru⟩, hxr⟩, hrv⟩ := (hPr.subset hvP).1
    have hyr : p xr = y := by
      have hxQ : p xr ∈ Q.source := by
        have h : w.right xr ∈ Q.source := hxr.2
        rw [congrFun w.arF xr] at h
        exact h
      apply Q.injOn hxQ hyQ
      change Q (w.right xr) = v at hrv
      rw [congrFun w.arF xr] at hrv
      exact hrv.trans hQy.symm
    have efi : y ∈ p '' (initial.map '' D ∩ w.left.source) :=
      (iQ0 y hyQ).mpr ⟨by
          have hvh : (c v).1.1 = 0 := (a35.subset hvP).2
          rw [hQy]
          exact le_of_eq hvh.symm,
        by rw [hQy]; exact aom⟩
    obtain ⟨xl, ⟨⟨ul, hul, hlu⟩, hxl⟩, hly⟩ := efi
    have mPN : ur ∈ D := sphere_subset_closedBall hur
    let ar : D := ⟨ur, mPN⟩
    let al : D := ⟨ul, hul⟩
    have mEi : ar ≠ al := by
      intro heq
      have he : xr = xl :=
        hru.symm.trans ((congrArg initial.map (congrArg Subtype.val heq)).trans hlu)
      exact w.disjoint.ne_of_mem hxl hxr.1 he.symm
    have jG : lower ar = y := (congrArg p hru).trans hyr
    have erX : lower al = y := (congrArg p hlu).trans hly
    have bZA : y ∈ bad :=
      ⟨((ar : V2), (al : V2)), aa10 ar al mEi hur (jG.trans erX.symm), jG⟩
    have f8c : y = lower a := by
      by_contra hn
      exact (hQW hyQ).1.2 ⟨bZA, hn⟩
    exact hv0 (hQy.symm.trans ((congrArg Q f8c).trans hQzero))
  have aeu (v : V3) (hv : v ∈ K.vertices) : (c v).2 ≠ 0 := by
    obtain ⟨u, hu, rfl⟩ := mPE.subset hv
    intro hz
    obtain ⟨hu₁, hu0⟩ := (hzero u hu).mp hz
    exact auI u hu₁ hu0
  have hqK : K.n9 q := fun face n8 => hqB face (hKB n8)
  have eN1 : InjOn q K.space := hqi.mono (zV hKB)
  have mPO : q '' K.space ⊆ Rim := by
    rintro _ ⟨x, hx, rfl⟩
    exact (cMh x (zV hKB hx)).mp hx
  have ciH (face : Finset V3) (n8 : face ∈ K.faces) : face.card ≤ 2 := by
    have hint : interior (q '' K.space) = ∅ := by
      apply Set.subset_empty_iff.mp
      simpa only [interior_sphere'] using interior_mono mPO
    simpa using hqK.mPP eN1 hint n8
  let height : V3 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap)
  let ell : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  have iQ5 (z : V3) (hz : z ∈ B.space) : 0 ≤ height z := by
    obtain ⟨⟨u, ⟨⟨x, hx, hxu⟩, huT⟩, huz⟩, _⟩ := hBs.subset hz
    have huQ : p u ∈ Q.source := by
      have h : w.right u ∈ Q.source := huT.2
      rw [congrFun w.arF u] at h
      exact h
    have huR : p u ∈ s.projection ⁻¹' R := by
      change s.projection (step.projection (step.inclusion u)) ∈ R
      rw [← step.bKi]
      exact hxu ▸ new.inside hx
    have hh := (wD (p u) huQ).mp huR
    change Q (w.right u) = z at huz
    rw [congrFun w.arF u] at huz
    exact huz ▸ hh
  refine ⟨w, c, Q, J, C₀, B, K, q, H, G, new, eta, ha, hb, haQ, hQzero,
    (fun _ hy => ⟨(hQW hy).1.1, (hQW hy).2⟩), hJ, hJQ, akn, bfn,
    oL, hG, apS, aoQ, _hformula, anQ, _hGprotected,
    bU0, bEa, anu, b3n, abf,
    hB, hK, hKB, hBs, hKs, a0F, hqB, hqi, hqD, cMh, aeu, ?_, history, wD, iQ0, e2d, aa12, relation⟩
  intro z hzK hzJ hz0 W hW hzW
  have hzh : height z = 0 := (a0F.subset hzK).2
  have hze : ell z = 0 := hz0
  obtain ⟨edge, u6, e2k⟩ := K.aYl hK hzK
  have he2 : edge.card = 2 := by
    have hlo := Finset.card_pos.mpr (K.nonempty_of_mem_faces u6)
    have hhi := ciH edge u6
    by_contra hn
    have hone : edge.card = 1 := by omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
    have hzv : z = v := by
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
        intrinsicInterior_subset e2k
    exact aeu v u6 (hzv ▸ hz0)
  obtain ⟨face, n8, hef, hf3, _hexhaust, acP⟩ :=
    k9 edge u6 he2 z e2k hzJ
  obtain ⟨u, v, _huv, b3p, hu, hv⟩ :
      ∃ u v : V3, u ≠ v ∧ edge = {u, v} ∧ ell u < 0 ∧ 0 < ell v := by
    obtain ⟨u, v, huv, b3p⟩ := Finset.card_eq_two.mp he2
    have huK : u ∈ K.vertices := K.ala u6
      (b3p.symm ▸ Finset.mem_insert_self _ _)
    have hvK : v ∈ K.vertices := K.ala u6
      (b3p.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨wt, hwt, _, hval⟩ :=
      (K.indep u6).e0Y e2k
    have hwu := hwt u (b3p.symm ▸ Finset.mem_insert_self _ _)
    have hwv := hwt v (b3p.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have bqz : wt u * ell u + wt v * ell v = 0 := by
      simpa only [b3p, Finset.sum_pair huv, map_add, map_smul, smul_eq_mul, hze]
        using congrArg ell hval
    rcases lt_or_gt_of_ne (show ell u ≠ 0 from aeu u huK) with hu | hu
    · have hv : 0 < ell v := by
        by_contra hn
        have h₁ := mul_neg_of_pos_of_neg hwu hu
        have h₂ := mul_nonpos_of_nonneg_of_nonpos hwv.le (not_lt.mp hn)
        linarith
      exact ⟨u, v, huv, b3p, hu, hv⟩
    · have hv : ell v < 0 := by
        by_contra hn
        have h₁ := mul_pos hwu hu
        have h₂ := mul_nonneg hwv.le (not_lt.mp hn)
        linarith
      exact ⟨v, u, huv.symm, b3p.trans (Finset.pair_comm _ _), hv, hu⟩
  have hue : u ∈ edge := b3p.symm ▸ Finset.mem_insert_self _ _
  have hve : v ∈ edge := b3p.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have huf : u ∈ face := hef hue
  have hvf : v ∈ face := hef hve
  have huh : height u = 0 := (a0F.subset (K.subset_space u6 hue)).2
  have hvh : height v = 0 := (a0F.subset (K.subset_space u6 hve)).2
  obtain ⟨w₃, _hw₃e, f8r⟩ := Finset.exists_eq_insert_iff.mpr ⟨hef, by omega⟩
  have iQ6 : w₃ ∈ face := f8r ▸ Finset.mem_insert_self _ _
  have ehl : 0 < height w₃ := by
    have hnonneg := iQ5 w₃ (B.subset_space n8 iQ6)
    apply lt_of_le_of_ne hnonneg
    intro heq
    have dYJ : convexHull ℝ (face : Set V3) ⊆ {x | height x = 0} := by
      apply convexHull_min ?_ ((convex_singleton (0 : ℝ)).linear_preimage height.toLinearMap)
      intro x hx
      rw [← f8r, b3p] at hx
      change x ∈ (insert w₃ ({u, v} : Finset V3)) at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact heq.symm
      · exact huh
      · exact hvh
    have hne : (convexHull ℝ (face : Set V3)).Nonempty :=
      convexHull_nonempty_iff.mpr (B.nonempty_of_mem_faces n8).to_set
    obtain ⟨x, hx⟩ := hne.intrinsicInterior (convex_convexHull ℝ _)
    have hxK : x ∈ K.space := a0F.symm.subset
      ⟨B.convexHull_subset_space n8 (intrinsicInterior_subset hx),
        dYJ (intrinsicInterior_subset hx)⟩
    obtain ⟨other, abZ, bcD⟩ := mem_space_iff.mp hxK
    have hsub := B.aIr n8 (hKB abZ) hx bcD
    have hlo := Finset.card_le_card hsub
    have hhi := ciH other abZ
    omega
  let plane := affineSpan ℝ (face : Set V3)
  have eho : z ∈ plane := convexHull_subset_affineSpan (s := (face : Set V3))
    (convexHull_mono hef (intrinsicInterior_subset e2k))
  have ehp : u ∈ plane := subset_affineSpan ℝ _ huf
  have iOn : v ∈ plane := subset_affineSpan ℝ _ hvf
  have eB7 : w₃ ∈ plane := subset_affineSpan ℝ _ iQ6
  have hdim : Module.finrank ℝ plane.direction = 2 :=
    B.bzb n8 hf3
  obtain ⟨F, avB, f8s, cVo⟩ := plane.eBV
    (by simp) hdim ell.toLinearMap.toAffineMap
    ⟨u, ehp, z, eho, by change ell u ≠ ell z; rw [hze]; exact hu.ne⟩ eho
  have csZ (x : C3) : ell (F x) = x.1.1 := by
    have h := f8s x
    change ell (F x) = ell z + x.1.1 at h
    simpa only [hze, zero_add] using h
  let cc6 : C3 →ₗ[ℝ] ℝ := height.toLinearMap.comp F.toAffineEquiv.linear.toLinearMap
  have cCZ (x : C3) : cc6 x = height (F x) := by
    have hlin := F.toAffineEquiv.toAffineMap.linearMap_vsub x 0
    change F.toAffineEquiv.linear (x - 0) = F x - F 0 at hlin
    rw [sub_zero, avB] at hlin
    change height (F.toAffineEquiv.linear x) = height (F x)
    rw [hlin, map_sub, hzh, sub_zero]
  let α := cc6 ((1, 0), 0)
  let β := cc6 ((0, 1), 0)
  let γ := cc6 ((0, 0), 1)
  have aj7 (x : C3) : cc6 x = α * x.1.1 + β * x.1.2 + γ * x.2 := by
    have hx : x = x.1.1 • (((1, 0), 0) : C3) +
        x.1.2 • (((0, 1), 0) : C3) + x.2 • (((0, 0), 1) : C3) := by
      ext <;> simp
    conv_lhs => rw [hx]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    change x.1.1 * α + x.1.2 * β + x.2 * γ = _
    ring
  have mPQ : (F.symm u).2 = 0 := (cVo _).mp (by simpa using ehp)
  have mPR : (F.symm w₃).2 = 0 := (cVo _).mp (by simpa using eB7)
  have mPS : (F.symm u).1.1 = ell u := by simpa using (csZ (F.symm u)).symm
  have hβ : β ≠ 0 := by
    intro hb₀
    have hu₀ : cc6 (F.symm u) = 0 := by rw [cCZ, F.apply_symm_apply, huh]
    have hαu : α * ell u = 0 := by
      simpa only [aj7, hb₀, mPQ, mPS, zero_mul, mul_zero, add_zero] using hu₀
    have hα : α = 0 := (mul_eq_zero.mp hαu).resolve_right hu.ne
    have hw₀ : height w₃ = 0 := calc
      height w₃ = cc6 (F.symm w₃) := by
        rw [cCZ, F.apply_symm_apply]
      _ = 0 := by rw [aj7, hα, hb₀, mPR]; ring
    exact ehl.ne' hw₀
  let X := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let Z := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  let L := (Z.prod cc6).prod X
  let eL : C3 ≃ₗ[ℝ] C3 :=
    { L with
      invFun := fun x => ((x.2, (x.1.2 - α * x.2 - γ * x.1.1) / β), x.1.1)
      left_inv := by
        intro x
        change ((x.1.1, (cc6 x - α * x.1.1 - γ * x.2) / β), x.2) = x
        rw [aj7]
        ext <;> dsimp
        field_simp [hβ]
        ring
      right_inv := by
        intro x
        change ((x.1.1, cc6 ((x.2,
          (x.1.2 - α * x.2 - γ * x.1.1) / β), x.1.1)), x.2) = x
        rw [aj7]
        ext <;> dsimp
        field_simp [hβ]
        ring }
  let A := F.symm.trans eL.toAffineEquiv.toContinuousAffineEquiv
  have a5e : A z = 0 := by
    change eL (F.symm z) = 0
    rw [← avB, F.symm_apply_apply, map_zero]
  have f8t (x : V3) : (A x).1.1 = 0 ↔ x ∈ plane := by
    change (F.symm x).2 = 0 ↔ x ∈ plane
    simpa only [F.apply_symm_apply] using (cVo (F.symm x)).symm
  have b5H (x : V3) : (A x).1.2 = height x := by
    change cc6 (F.symm x) = height x
    rw [cCZ, F.apply_symm_apply]
  have cEz (x : V3) : (A x).2 = ell x := by
    change (F.symm x).1.1 = ell x
    simpa only [F.apply_symm_apply] using (csZ (F.symm x)).symm
  have hAu : A u = ((0, 0), ell u) :=
    Prod.ext (Prod.ext ((f8t u).mpr ehp) ((b5H u).trans huh)) (cEz u)
  have hAv : A v = ((0, 0), ell v) :=
    Prod.ext (Prod.ext ((f8t v).mpr iOn) ((b5H v).trans hvh)) (cEz v)
  have hAw : A w₃ = ((0, height w₃), ell w₃) :=
    Prod.ext (Prod.ext ((f8t w₃).mpr eB7) (b5H w₃)) (cEz w₃)
  have dXl : A '' convexHull ℝ (face : Set V3) =
      convexHull ℝ ({((0, 0), ell u), ((0, 0), ell v),
        ((0, height w₃), ell w₃)} : Set C3) := by
    change A.toAffineEquiv.toAffineMap '' convexHull ℝ (face : Set V3) = _
    rw [A.toAffineEquiv.toAffineMap.image_convexHull]
    change convexHull ℝ (A '' (face : Set V3)) = _
    rw [← f8r, b3p]
    simp only [Finset.coe_insert, Finset.coe_singleton, image_insert_eq,
      image_singleton, hAu, hAv, hAw]
    congr 1
    ext x
    simp [or_comm, or_assoc]
  have b5C : ((0, height w₃) : ℝ × ℝ) ≠ 0 := by
    intro heq
    exact ehl.ne' (congrArg Prod.snd heq)
  obtain ⟨N, hN, dbS, adp⟩ := dXT b5C hu hv (ell w₃)
  let O := interior J.space ∩ (Q.target ∩ Q.symm ⁻¹' W)
  have hO : IsOpen O := isOpen_interior.inter (Q.symm.isOpen_inter_preimage hW)
  have hzO : z ∈ O := ⟨hzJ, hJQ (interior_subset hzJ), hzW⟩
  obtain ⟨V, hV, hzV, hVO, mPT⟩ := acP O hO hzO
  let N₀ := V ∩ A ⁻¹' N
  have hN₀ : IsOpen N₀ := hV.inter (hN.preimage A.continuous)
  have iQ7 : z ∈ N₀ := ⟨hzV, by change A z ∈ N; rw [a5e]; exact dbS⟩
  have hlocal (x : V3) (hx : x ∈ N₀) :
      x ∈ B.space ↔ 0 ≤ height x ∧ (A x).1.1 = 0 := by
    rw [mPT x hx.1, ← A.injective.mem_set_image, dXl]
    change A x ∈ convexHull ℝ ({(0, ell u), (0, ell v),
      ((0, height w₃), ell w₃)} : Set C3) ↔ _
    rw [adp _ hx.2]
    constructor
    · rintro ⟨u, hu, heq⟩
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      refine ⟨?_, ?_⟩
      · rw [← b5H x, hs]
        exact mul_nonneg hu ehl.le
      · simpa using hf
    · rintro ⟨hh, hx0⟩
      refine ⟨height x / height w₃, div_nonneg hh ehl.le, ?_⟩
      apply Prod.ext
      · simpa using hx0
      · change (A x).1.2 = height x / height w₃ * height w₃
        rw [b5H, div_mul_cancel₀ _ ehl.ne']
  let perm : C3 ≃ₗ[ℝ] C3 :=
    { toFun := fun x => ((x.2, x.1.1), x.1.2)
      invFun := fun x => ((x.1.2, x.2), x.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let coord := (A.trans perm.toAffineEquiv.toContinuousAffineEquiv).trans
    c.symm.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv
  let T := Q.trans (coord.toHomeomorph.toOpenPartialHomeomorph.restrOpen N₀ hN₀)
  have hzT : Q.symm z ∈ T.source := by
    refine ⟨Q.map_target (hJQ (interior_subset hzJ)), mem_univ _, ?_⟩
    change Q (Q.symm z) ∈ N₀
    rw [Q.right_inv (hJQ (interior_subset hzJ))]
    exact iQ7
  have hvalue (y : s.Carrier) : c (T y) = ((ell (Q y), (A (Q y)).1.1), height (Q y)) := by
    change c (c.symm (perm (A (Q y)))) = _
    rw [c.apply_symm_apply]
    change (((A (Q y)).2, (A (Q y)).1.1), (A (Q y)).1.2) = _
    rw [cEz, b5H]
  have hsource (y : s.Carrier) (hy : y ∈ T.source) : y ∈ W ∩ Q.source := by
    have xQ := (hVO hy.2.2.1).1
    have hyW := xQ.2.2
    change Q.symm (Q y) ∈ W at hyW
    rw [Q.left_inv hy.1] at hyW
    exact ⟨hyW, hy.1⟩
  have aw1 (k : s.Index) : (s.charts k).symm.trans T ∈ jz V3 := by
    apply (amL _).mpr
    exact ((adV coord.toContinuousAffineMap isOpen_univ).comp
      (akn k).1).mono ((s.charts k).symm.trans T).open_source
        (fun x hx => ⟨⟨hx.1, hx.2.1⟩, mem_univ _⟩)
  refine ⟨T, hzT, ?_, hsource, aw1, ?_, ?_, ?_, ?_, ?_⟩
  · change c.symm (perm (A (Q (Q.symm z)))) = 0
    rw [Q.right_inv (hJQ (interior_subset hzJ)), a5e, map_zero, map_zero]
  · ext x
    constructor
    · intro hx
      rcases w.aS1.subset ((hQW hx.1).2) with hl | hr
      · exact Or.inl ⟨hl, hx⟩
      · exact Or.inr ⟨hr, hx⟩
    · exact fun hx => hx.elim And.right And.right
  · intro y hy
    rw [hvalue]
    exact wD y hy.1
  · intro y hy
    rw [hvalue]
    exact cW y hy.1
  · intro y hy
    rw [hvalue]
    exact e2d y hy.1
  · intro y hy
    have hyJ := interior_subset (hVO hy.2.2.1).2
    have hright : y ∈ p '' (new.map '' D ∩ w.right.source) ↔ Q y ∈ B.space := by
      rw [hBs]
      constructor
      · rintro ⟨x, ⟨hxD, hxw⟩, hxy⟩
        refine ⟨⟨x, ⟨hxD, hxw, ?_⟩, ?_⟩, hyJ⟩
        · change w.right x ∈ Q.source
          rw [congrFun w.arF x]
          change p x ∈ Q.source
          rw [hxy]
          exact hy.1
        · change Q (w.right x) = Q y
          rw [congrFun w.arF x]
          exact congrArg Q hxy
      · rintro ⟨⟨x, ⟨hxD, hxT⟩, hxy⟩, _⟩
        refine ⟨x, ⟨hxD, hxT.1⟩, ?_⟩
        have hxQ : p x ∈ Q.source := by
          have h : w.right x ∈ Q.source := hxT.2
          rw [congrFun w.arF x] at h
          exact h
        apply Q.injOn hxQ hy.1
        change Q (w.right x) = Q y at hxy
        rw [congrFun w.arF x] at hxy
        exact hxy
    rw [hright, hvalue]
    exact hlocal (Q y) hy.2.2
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Filter unitInterval
open scoped Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem bny.aa1c
    {s t : Stage e S f r C} {step : Step s t} {R wS : Set M}
    {base : wS} {aEH : Subgroup (Qj wS base)}
    {old : aSq t R wS base aEH}
    (data : bny step old)
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (_hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS)) :
  ∀ a b : D, a ≠ b → (a : V2) ∉ Rim →
    step.projection (step.inclusion (data.initial.map a)) =
      step.projection (step.inclusion (data.initial.map b)) →
    ∀ U : Set s.Carrier, IsOpen U →
      step.projection (step.inclusion (data.initial.map a)) ∈ U →
      ∃ (w : a3z (step.projection ∘ step.inclusion))
        (c : V3 ≃L[ℝ] C3) (Q : Qa s.Carrier V3)
        (J P P₀ R₀ K K₀ L : SimplicialComplex ℝ V3)
        (q : V3 → ℝ × ℝ) (ρ δ : ℝ),
        data.initial.map a ∈ w.left.source ∧ data.initial.map b ∈ w.right.source ∧
        step.projection (step.inclusion (data.initial.map a)) ∈ Q.source ∧
        Q (step.projection (step.inclusion (data.initial.map a))) = 0 ∧
        Q.source ⊆ U ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
        (∀ k, (s.charts k).symm.trans Q ∈ jz V3) ∧
        (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
          (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3) ∧
        (∀ y ∈ Q.source,
          y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
            (c (Q y)).2 = 0) ∧
        J.faces.Finite ∧ J.space ⊆ Q.target ∧ (0 : V3) ∈ interior J.space ∧
        0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
        closedBall (0 : V3) ρ ⊆ interior J.space ∧
        P.space = (w.right.trans Q) ''
          (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
        P₀.space = P.space \ ball (0 : V3) ρ ∧
        R₀.faces.Finite ∧ R₀.aqi J ∧ K ≤ R₀ ∧ K.space = P.space ∧
        K.n9 q ∧ InjOn q K.space ∧ K₀ ≤ K ∧ K₀.space = P₀.space ∧
        (∀ z ∈ P.space, z ∈ interior J.space → q z ∈ interior (q '' P.space)) ∧
        (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
          (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
        (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
          ∃ T : Qa V3 C3,
            (0 : V3) ∈ T.source ∧ T 0 = 0 ∧
            k7 T.symm T.target ∧
            (∀ z ∈ T.source, z ∈ (fun x : V3 => -v + x) '' K.space ↔
              (T z).1.1 = 0) ∧
            ∀ z ∈ T.source, (c z).2 = 0 ↔ (T z).2 = 0) ∧
        (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
          v ∈ closure (K.space ∩ {z | 0 < (c z).2}) ∧
          v ∈ closure (K.space ∩ {z | (c z).2 < 0})) ∧
        (∀ v ∈ K₀.vertices, v ∈ interior J.space → (c v).2 = 0 →
          ((K.link v).space ∩ {z | (c z).2 = 0}).ncard = 2 ∧
          (∃ z ∈ (K.link v).space, 0 < (c z).2) ∧
          ∃ z ∈ (K.link v).space, (c z).2 < 0) ∧
        (∀ v ∈ K.vertices, v ∈ interior J.space →
          ∃ (n : ℕ) (T : Polygon V3 (n + 3)), Function.Injective T ∧
            T.vH ∧ T.boundary ℝ = (K.link v).space) ∧
        L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).2 = 0} ∧
        0 < δ ∧ (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → δ ≤ |(c v).2|) ∧
        ∀ ε : ℝ, 0 < ε → ∃ H : aCl J.space P₀.space ε,
          R₀.n9 (H.map 1) ∧
          (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → ∀ u,
            (0 < (c (H.map u v)).2 ↔ 0 < (c v).2) ∧
            ((c (H.map u v)).2 < 0 ↔ (c v).2 < 0)) ∧
          (∀ v ∈ K.vertices,
            (c (H.map 1 v)).2 = 0 ↔ v ∈ K₀.vertices ∧ (c v).2 = 0) ∧
          (∀ face ∈ K.faces, (∀ v ∈ face, (c (H.map 1 v)).2 = 0) ↔
            face ∈ K₀.faces ∧ ∀ v ∈ face, (c v).2 = 0) ∧
          (∀ face ∈ K.faces, face ∉ K₀.faces → ∀ other ∈ L.faces,
            affineSpan ℝ (H.map 1 '' (face : Set V3) ∪ (other : Set V3)) = ⊤ ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (face : Set V3))))
                (convexHull ℝ (other : Set V3))) ∧
          ∃ brX aFk : SimplicialComplex ℝ V3,
            brX.faces.Finite ∧ brX.space = J.space ∧ aFk ≤ brX ∧
            aFk.space = H.map 1 '' P.space ∧ K₀ ≤ aFk ∧
            aFk.n9 (q ∘ (H.map 1).symm) ∧
            InjOn (q ∘ (H.map 1).symm) aFk.space ∧
            (∀ v ∈ K.vertices,
              (aFk.link (H.map 1 v)).space = H.map 1 '' (K.link v).space ∧
              (aFk.jZ (H.map 1 v)).space = H.map 1 '' (K.jZ v).space) ∧
            (∀ v ∈ K.vertices, v ∈ interior J.space →
              ∃ (n : ℕ) (T : Polygon V3 (n + 3)), Function.Injective T ∧
                T.vH ∧ T.boundary ℝ = (aFk.link (H.map 1 v)).space) ∧
          ∃ (G : I → t.Carrier ≃ₜ t.Carrier)
            (new : aSq t R wS base aEH),
            Qf (fun z : I × t.Carrier => G z.1 z.2) ∧
            Qf (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
            (∀ x, G 0 x = x) ∧
            (∀ u, EqOn (G u)
              ((w.right.trans Q).symm ∘ H.map u ∘ (w.right.trans Q))
                (w.right.trans Q).source) ∧
            (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' J.space)ᶜ) ∧
            (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' P₀.space)) ∧
            (∀ u, EqOn (G u) id w.left.source) ∧
            (∀ u, EqOn (G u) id (frontier (t.projection ⁻¹' R))) ∧
            (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R) ∧
            (∀ u k l, (t.charts k).symm.trans
              ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz V3) ∧
            (∀ x, new.map x = G 1 (data.initial.map x)) ∧ new.rim = data.initial.rim ∧
            HEq new.aFh data.initial.aFh ∧
            (∀ x : Rim, new.map x = data.initial.map x) ∧
            (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
              H.map 1 '' P.space ∧
            ∃ (Z : SimplicialComplex ℝ (V2 × V2)) (E : SimplicialComplex ℝ V2)
              (first : Z.space ≃ₜ E.space),
              Z.faces.Finite ∧ E.faces.Finite ∧
              Z.space = {z | z.1 ∈ D ∧ z.2 ∈ D ∧
                step.projection (step.inclusion (new.map z.1)) =
                  step.projection (step.inclusion (new.map z.2)) ∧ z.1 ≠ z.2} ∧
              E.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
                step.projection (step.inclusion (new.map x)) =
                  step.projection (step.inclusion (new.map y))} ∧
              first.f8 ∧ first.symm.f8 ∧
              ∀ z : Z.space, (first z : V2) = z.val.1 := by
  classical
  let initial := data.initial
  let E := data.exceptional
  have hE := data.iQF
  have mD := data.crossings
  let p := step.projection ∘ step.inclusion
  let lower := p ∘ initial.map
  let bad := (fun z : V2 × V2 => lower z.1) '' E
  have hbad : bad.Finite := hE.image _
  intro a b hab aRV hpair U hU haU
  let W := U \ (bad \ {lower a})
  have hW : IsOpen W := hU.sdiff (hbad.subset sdiff_subset).isClosed
  have haW : lower a ∈ W := ⟨haU, fun h => h.2 rfl⟩
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQW, hQw, akn, bfn, adH,
    hJ, _hcv, hJQ, bQY, hρ, hball, hclosed, _hP, _hP₀, hPs, a55,
    _hbB, _hzeroP, _hq, hqi, aEo, hR₀, dtQ, hKR, hKs, hqK,
    brl, aw5, hL, hLs, abz, oL, hδ, aby, cpz⟩ :=
    step.aa1d
      he hF initial a b hab aRV hpair hW haW
  have hK : K.faces.Finite := hR₀.subset hKR
  have mOM (v : V3) (fuI : v ∈ P₀.space) (hvJ : v ∈ interior J.space)
      (aom : (c v).2 = 0) :
      ∃ T : Qa V3 C3,
        (0 : V3) ∈ T.source ∧ T 0 = 0 ∧ k7 T.symm T.target ∧
        (∀ z ∈ T.source, z ∈ (fun x : V3 => -v + x) '' K.space ↔ (T z).1.1 = 0) ∧
        ∀ z ∈ T.source, (c z).2 = 0 ↔ (T z).2 = 0 := by
    have hvP : v ∈ P.space := (a55.subset fuI).1
    have hv0 : v ≠ 0 := by
      intro heq
      exact (a55.subset fuI).2 (heq.symm ▸ mem_ball_self hρ)
    let y := Q.symm v
    have hyQ : y ∈ Q.source := Q.map_target (hJQ (interior_subset hvJ))
    have hQy : Q y = v := Q.right_inv (hJQ (interior_subset hvJ))
    obtain ⟨xr, ⟨⟨ur, hur, hru⟩, hxr⟩, hrv⟩ := (hPs.subset hvP).1
    have hyr : p xr = y := by
      have iQG : w.right xr ∈ Q.source := hxr.2
      rw [congrFun w.arF xr] at iQG
      apply Q.injOn iQG hyQ
      change Q (w.right xr) = v at hrv
      rw [congrFun w.arF xr] at hrv
      exact hrv.trans hQy.symm
    have hleft : y ∈ p '' (initial.map '' D ∩ w.left.source) :=
      (adH y hyQ).mpr (by rw [hQy]; exact aom)
    obtain ⟨xl, ⟨⟨ul, hul, hlu⟩, hxl⟩, hly⟩ := hleft
    let al : D := ⟨ul, hul⟩
    let ar : D := ⟨ur, hur⟩
    have mON : al ≠ ar := by
      intro heq
      have he : xl = xr :=
        hlu.symm.trans ((congrArg initial.map (congrArg Subtype.val heq)).trans hru)
      exact w.disjoint.ne_of_mem hxl hxr.1 he
    have jG : lower al = y := (congrArg p hlu).trans hly
    have j4 : lower ar = y := (congrArg p hru).trans hyr
    have mOO : ((al : V2), (ar : V2)) ∉ E := by
      intro hmem
      have bZA : y ∈ bad := ⟨((al : V2), (ar : V2)), hmem, jG⟩
      have hyW := (hQW hyQ).1
      have f8c : y = lower a := by
        by_contra hn
        exact hyW.2 ⟨bZA, hn⟩
      exact hv0 (hQy.symm.trans ((congrArg Q f8c).trans hQzero))
    obtain ⟨a', b', w', c', T, horder, ha', hb', hyT, _hTinside, aGz,
      aw1, _hTbranches, _hTwhole, iQH, iQI⟩ :=
      mD al ar mON (jG.trans j4.symm) mOO Q.source Q.open_source
        (by change lower al ∈ Q.source; rw [jG]; exact hyQ)
    have iQJ : y ∈ T.source := by
      change lower al ∈ T.source at hyT
      exact jG ▸ hyT
    have hTy : T y = 0 := by
      change T (lower al) = 0 at aGz
      simpa only [jG] using aGz
    obtain ⟨left, right, coord, mOP, mOQ, hleq, hreq,
      e18, e19⟩ :
        ∃ (left right : Qa t.Carrier s.Carrier)
          (coord : V3 ≃L[ℝ] C3),
          xl ∈ left.source ∧ xr ∈ right.source ∧
          (left : t.Carrier → s.Carrier) = p ∧
          (right : t.Carrier → s.Carrier) = p ∧
          (∀ x ∈ T.source, x ∈ p '' (initial.map '' D ∩ left.source) ↔
            (coord (T x)).2 = 0) ∧
          ∀ x ∈ T.source, x ∈ p '' (initial.map '' D ∩ right.source) ↔
            (coord (T x)).1.1 = 0 := by
      rcases horder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨w'.left, w'.right, c', hlu ▸ ha', hru ▸ hb',
          w'.aU2, w'.arF, iQH, iQI⟩
      · let perm : C3 ≃ₗ[ℝ] C3 :=
          { toFun := fun z => ((z.2, z.1.2), z.1.1)
            invFun := fun z => ((z.2, z.1.2), z.1.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact ⟨w'.right, w'.left, c'.trans perm.toContinuousLinearEquiv,
          hlu ▸ hb', hru ▸ ha', w'.arF, w'.aU2, iQI, iQH⟩
    let V := (w.left.target ∩ w.left.symm ⁻¹' left.source) ∩
      (w.right.target ∩ w.right.symm ⁻¹' right.source)
    have hV : IsOpen V := (w.left.symm.isOpen_inter_preimage left.open_source).inter
      (w.right.symm.isOpen_inter_preimage right.open_source)
    have hyV : y ∈ V := by
      have f8d : w.left xl = y := by rw [congrFun w.aU2 xl]; exact hly
      have f4z : w.right xr = y := by rw [congrFun w.arF xr]; exact hyr
      refine ⟨⟨f8d ▸ w.left.map_source hxl, ?_⟩,
        ⟨f4z ▸ w.right.map_source hxr.1, ?_⟩⟩
      · change w.left.symm y ∈ left.source
        rw [← f8d, w.left.left_inv hxl]
        exact mOP
      · change w.right.symm y ∈ right.source
        rw [← f4z, w.right.left_inv hxr.1]
        exact mOQ
    have dtZ (A B : Qa t.Carrier s.Carrier)
        (hA : (A : t.Carrier → s.Carrier) = p)
        (hB : (B : t.Carrier → s.Carrier) = p) (x : s.Carrier)
        (hx : x ∈ A.target ∩ A.symm ⁻¹' B.source) :
        (x ∈ p '' (initial.map '' D ∩ A.source) ↔
          x ∈ p '' (initial.map '' D ∩ B.source)) := by
      have hp : p (A.symm x) = x := by rw [← hA]; exact A.right_inv hx.1
      have hAx := A.map_target hx.1
      constructor
      · rintro ⟨u, ⟨hu, huA⟩, hux⟩
        have heu : u = A.symm x := A.injOn huA hAx (by rw [hA]; exact hux.trans hp.symm)
        exact ⟨u, ⟨hu, heu.symm ▸ hx.2⟩, hux⟩
      · rintro ⟨u, ⟨hu, huB⟩, hux⟩
        have heu : u = A.symm x := B.injOn huB hx.2 (by rw [hB]; exact hux.trans hp.symm)
        exact ⟨u, ⟨hu, heu.symm ▸ hAx⟩, hux⟩
    obtain ⟨i, hyi⟩ := s.cover y
    let A := (s.charts i).symm.trans Q
    let B := (s.charts i).symm.trans T
    let F := A.symm.trans B
    have hF : F ∈ jz V3 :=
      (jz V3).trans ((jz V3).symm (akn i)) (aw1 i)
    have mOR : v ∈ A.target := ⟨hJQ (interior_subset hvJ), hyi⟩
    have mOS : A.symm v ∈ B.source := by
      refine ⟨(s.charts i).map_source hyi, ?_⟩
      change (s.charts i).symm ((s.charts i) y) ∈ T.source
      rw [(s.charts i).left_inv hyi]
      exact iQJ
    have hvF : v ∈ F.source := ⟨mOR, mOS⟩
    have cpA (z : V3) (hz : z ∈ F.source) : F z = T (Q.symm z) := by
      change T ((s.charts i).symm ((s.charts i) (Q.symm z))) = T (Q.symm z)
      rw [(s.charts i).left_inv hz.1.2]
    let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
    have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
    have dt0 : shift.symm 0 = v := by rw [← hshift, shift.symm_apply_apply]
    let b7S := coord.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv
    let H₀ := shift.symm.toHomeomorph.toOpenPartialHomeomorph.trans
      (F.trans b7S.toHomeomorph.toOpenPartialHomeomorph)
    let O := shift '' (interior J.space ∩ (Q.target ∩ Q.symm ⁻¹' V))
    have hO : IsOpen O := shift.toHomeomorph.isOpenMap _
      (isOpen_interior.inter (Q.symm.isOpen_inter_preimage hV))
    let H := H₀.restrOpen O hO
    have a6S : (0 : V3) ∈ H.source := by
      refine ⟨⟨mem_univ _, ?_, mem_univ _⟩, ?_⟩
      · change shift.symm 0 ∈ F.source
        rw [dt0]
        exact hvF
      · exact ⟨v, ⟨hvJ, hJQ (interior_subset hvJ), hyV⟩, hshift⟩
    have bkv : H 0 = 0 := by
      change b7S (F (shift.symm 0)) = 0
      rw [dt0, cpA v hvF, hTy]
      exact map_zero coord
    have aNc : k7 H.symm H.target := by
      have fO := hF.2.comp
        (adV b7S.symm.toContinuousAffineMap isOpen_univ)
      have kJ := (adV
        shift.toContinuousAffineMap isOpen_univ).comp fO
      apply kJ.mono H.open_target
      intro z hz
      exact ⟨⟨mem_univ _, hz.1.1.2⟩, mem_univ _⟩
    have a58 := K.wY shift.toContinuousAffineMap
    let aDF := a58.afc shift.injective.injOn
    have bKh : aDF.space = shift '' K.space :=
      a58.akX shift.injective.injOn
    let height : V3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
    have ju (z : V3) : height (shift z) = (c z).2 := by
      change (c (-v + z)).2 = (c z).2
      rw [map_add, map_neg]
      change -(c v).2 + (c z).2 = (c z).2
      rw [aom, neg_zero, zero_add]
    have aqU (z : V3) (hz : z ∈ H.source) :
        (z ∈ aDF.space ↔ (H z).1.1 = 0) ∧
          (height z = 0 ↔ (H z).2 = 0) := by
      let x := shift.symm z
      let y' := Q.symm x
      have hxF : x ∈ F.source := hz.1.2.1
      have hxJ : x ∈ interior J.space := by
        obtain ⟨a, ha, haz⟩ := hz.2
        change shift.symm z ∈ interior J.space
        rw [← haz, shift.symm_apply_apply]
        exact ha.1
      have gTy : y' ∈ V := by
        obtain ⟨a, ha, haz⟩ := hz.2
        change Q.symm (shift.symm z) ∈ V
        rw [← haz, shift.symm_apply_apply]
        exact ha.2.2
      have f8e : y' ∈ Q.source := Q.map_target (hJQ (interior_subset hxJ))
      have iQK : y' ∈ T.source := by
        have h := hxF.2.2
        change (s.charts i).symm ((s.charts i) y') ∈ T.source at h
        rwa [(s.charts i).left_inv hxF.1.2] at h
      have fuJ : Q y' = x := Q.right_inv (hJQ (interior_subset hxJ))
      have e2a : x ∈ K.space ↔
          y' ∈ p '' (initial.map '' D ∩ w.right.source) := by
        rw [hKs, hPs]
        constructor
        · rintro ⟨⟨u, ⟨hu, huT⟩, hux⟩, _⟩
          refine ⟨u, ⟨hu, huT.1⟩, ?_⟩
          have huQ : w.right u ∈ Q.source := huT.2
          rw [congrFun w.arF u] at huQ
          apply Q.injOn huQ f8e
          change Q (w.right u) = x at hux
          rw [congrFun w.arF u] at hux
          exact hux.trans fuJ.symm
        · rintro ⟨u, ⟨hu, huw⟩, huy⟩
          refine ⟨⟨u, ⟨hu, huw, ?_⟩, ?_⟩, interior_subset hxJ⟩
          · change w.right u ∈ Q.source
            rw [congrFun w.arF u]
            change p u ∈ Q.source
            rw [huy]
            exact f8e
          · change Q (w.right u) = x
            rw [congrFun w.arF u]
            change Q (p u) = x
            rw [huy, fuJ]
      have dXK : (c x).2 = 0 ↔
          y' ∈ p '' (initial.map '' D ∩ w.left.source) := by
        simpa only [fuJ] using (adH y' f8e).symm
      have wL : z ∈ aDF.space ↔ x ∈ K.space := by
        rw [bKh]
        constructor
        · rintro ⟨u, hu, huz⟩
          change shift.symm z ∈ K.space
          rwa [← huz, shift.symm_apply_apply]
        · intro h
          exact ⟨x, h, shift.apply_symm_apply z⟩
      have e2b : height z = (c x).2 := by
        have hh := ju x
        change height (shift (shift.symm z)) = (c x).2 at hh
        simpa only [shift.apply_symm_apply] using hh
      have anh : H z = coord (T y') := by
        change b7S (F x) = coord (T y')
        rw [cpA x hxF]
        rfl
      constructor
      · rw [wL, e2a, dtZ w.right right w.arF hreq y' gTy.2,
          e19 y' iQK, anh]
      · rw [e2b, dXK, dtZ w.left left w.aU2 hleq y' gTy.1,
          e18 y' iQK, anh]
    refine ⟨H, a6S, bkv, aNc, ?_, fun z hz => (aqU z hz).2⟩
    intro z hz
    change z ∈ shift '' K.space ↔ (H z).1.1 = 0
    rw [← bKh]
    exact (aqU z hz).1
  have bt7 (v : V3) (fuI : v ∈ P₀.space) (hvJ : v ∈ interior J.space)
      (aom : (c v).2 = 0) :
      v ∈ closure (K.space ∩ {z | 0 < (c z).2}) ∧
      v ∈ closure (K.space ∩ {z | (c z).2 < 0}) := by
    obtain ⟨H, a6S, bkv, _hHinv, aer, hflat⟩ := mOM v fuI hvJ aom
    let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
    have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
    have a58 := K.wY shift.toContinuousAffineMap
    let aDF := a58.afc shift.injective.injOn
    have bKh : aDF.space = shift '' K.space :=
      a58.akX shift.injective.injOn
    let height : V3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
    have ju (z : V3) : height (shift z) = (c z).2 := by
      change (c (-v + z)).2 = (c z).2
      rw [map_add, map_neg]
      change -(c v).2 + (c z).2 = (c z).2
      rw [aom, neg_zero, zero_add]
    have ajv := eCH aDF height
      (c.symm ((0, 0), 1)) (by change (c (c.symm ((0, 0), 1))).2 = 1; rw [c.apply_symm_apply])
      H a6S bkv hflat (fun z hz => by rw [bKh]; exact aer z hz)
    have pull (test : ℝ → Prop)
        (hcl : (0 : V3) ∈ closure (aDF.space ∩ {x | test (height x)})) :
        v ∈ closure (K.space ∩ {x | test ((c x).2)}) := by
      apply _root_.mem_closure_iff.mpr
      intro O hO hvO
      obtain ⟨z, hzO, hzK, hzt⟩ := _root_.mem_closure_iff.mp hcl (shift '' O)
        (shift.toHomeomorph.isOpenMap _ hO) ⟨v, hvO, hshift⟩
      obtain ⟨x, xQ, rfl⟩ := hzO
      have hxK : x ∈ K.space := shift.injective.mem_set_image.mp (bKh.subset hzK)
      have e2c : test ((c x).2) := by
        rw [← ju x]
        exact hzt
      exact ⟨x, xQ, hxK, e2c⟩
    exact ⟨pull (fun x => 0 < x) ajv.1, pull (fun x => x < 0) ajv.2⟩
  have hcount (v : V3) (hv : v ∈ K₀.vertices) (hvJ : v ∈ interior J.space)
      (aom : (c v).2 = 0) :
      ((K.link v).space ∩ {z | (c z).2 = 0}).ncard = 2 ∧
      (∃ z ∈ (K.link v).space, 0 < (c z).2) ∧
      ∃ z ∈ (K.link v).space, (c z).2 < 0 := by
    have hvK : v ∈ K.vertices := brl hv
    have fuI : v ∈ P₀.space := aw5.subset (K₀.vertices_subset_space hv)
    obtain ⟨H, a6S, bkv, aNc, aer, hflat⟩ := mOM v fuI hvJ aom
    let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
    have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
    have a58 := K.wY shift.toContinuousAffineMap
    let aDF := a58.afc shift.injective.injOn
    have cIJ : aDF.faces.Finite := a58.apx shift.injective.injOn hK
    have bKh : aDF.space = shift '' K.space :=
      a58.akX shift.injective.injOn
    have dt1 : (0 : V3) ∈ aDF.vertices := by
      rw [a58.aTS shift.injective.injOn]
      exact ⟨v, hvK, hshift⟩
    let height : V3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
    have ju (z : V3) : height (shift z) = (c z).2 := by
      change (c (-v + z)).2 = (c z).2
      rw [map_add, map_neg]
      change -(c v).2 + (c z).2 = (c z).2
      rw [aom, neg_zero, zero_add]
    have aqU (z : V3) (hz : z ∈ H.source) :
        (z ∈ aDF.space ↔ (H z).1.1 = 0) ∧ (height z = 0 ↔ (H z).2 = 0) := by
      refine ⟨?_, hflat z hz⟩
      rw [bKh]
      exact aer z hz
    have cEx := iQL aDF cIJ dt1
      height.toLinearMap
      H a6S bkv aNc (fun z hz => and_congr (aqU z hz).1 (aqU z hz).2)
    have awY := eCH aDF height
      (c.symm ((0, 0), 1)) (by change (c (c.symm ((0, 0), 1))).2 = 1; rw [c.apply_symm_apply])
      H a6S bkv (fun z hz => (aqU z hz).2) (fun z hz => (aqU z hz).1)
    have ajv := aDF.f8f
      cIJ dt1 height.toLinearMap awY.1 awY.2
    have ace : (aDF.link 0).space = shift '' (K.link v).space := by
      have h := a58.blI shift.injective.injOn hvK
      change (aDF.link (shift v)).space = shift '' (K.link v).space at h
      simpa only [hshift] using h
    have aUI : shift '' ((K.link v).space ∩ {z | (c z).2 = 0}) =
        (aDF.link 0).space ∩ {z | height z = 0} := by
      rw [ace]
      ext x
      constructor
      · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
        exact ⟨mem_image_of_mem shift hz, (ju z).trans hz0⟩
      · rintro ⟨⟨z, hz, rfl⟩, hz0⟩
        exact ⟨z, ⟨hz, (ju z).symm.trans hz0⟩, rfl⟩
    change ((aDF.link 0).space ∩ {z | height z = 0}).ncard = 2 at cEx
    rw [← aUI, shift.injective.injOn.ncard_image] at cEx
    obtain ⟨⟨u, hu, hupos⟩, v', hv', ceM⟩ := ajv
    obtain ⟨u', hu', rfl⟩ := ace.subset hu
    obtain ⟨v'', hv'', rfl⟩ := ace.subset hv'
    exact ⟨cEx, ⟨u', hu', by
      calc
        0 < height (shift u') := hupos
        _ = (c u').2 := ju u'⟩,
      v'', hv'', by
        calc
          (c v'').2 = height (shift v'') := (ju v'').symm
          _ < 0 := ceM⟩
  refine ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, fun x hx => ⟨(hQW hx).1.1, (hQW hx).2⟩,
    hQw, akn, bfn, adH, hJ, hJQ, bQY, hρ, hball, hclosed, hPs, a55, hR₀, dtQ,
    hKR, hKs, hqK, hqi.mono hKs.subset, brl, aw5, aEo, oL,
    mOM, bt7, hcount, abz,
    hL, hLs, hδ, aby, cpz⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem bny.iQW
    {s t : Stage e S f r C} {step : Step s t} {R wS : Set M}
    {base : wS} {aEH : Subgroup (FundamentalGroup wS base)}
    {old : aSq t R wS base aEH}
    (data : bny step old) :
  let B := (fun z : V2 × V2 ↦
    step.projection (step.inclusion (data.initial.map z.1))) '' data.exceptional
  ∃ (n : ℕ) (q : Fin n ≃ B)
    (w : Fin n → a3z (step.projection ∘ step.inclusion))
    (V : Fin n → Set s.Carrier),
    (∀ k, IsOpen (V k) ∧ (q k : s.Carrier) ∈ V k ∧
      IsCompact (closure (V k)) ∧ closure (V k) ⊆ (w k).target ∧
      B ∩ closure (V k) = {(q k : s.Carrier)} ∧
      ∃ a b : D2, a ≠ b ∧ ((a : V2), (b : V2)) ∈ data.exceptional ∧
        data.initial.map a ∈ (w k).left.source ∧ data.initial.map b ∈ (w k).right.source ∧
        step.projection (step.inclusion (data.initial.map a)) = (q k : s.Carrier)) ∧
    Pairwise (fun k l ↦ Disjoint (closure (V k)) (closure (V l))) ∧
    Pairwise (fun k l ↦
      Disjoint ((step.projection ∘ step.inclusion) ⁻¹' closure (V k))
        ((step.projection ∘ step.inclusion) ⁻¹' closure (V l))) ∧
    ∀ k a b,
      (t.charts a).symm.trans ((w k).left.trans (s.charts b)) ∈
        jz V3 ∧
      (t.charts a).symm.trans ((w k).right.trans (s.charts b)) ∈
        jz V3 := by
  classical
  let initial := data.initial
  let E := data.exceptional
  have hE := data.iQF
  have hEs := data.iQX
  have hZ := data.e2e
  let p := step.projection ∘ step.inclusion
  let lower := p ∘ initial.map
  let B := (fun z : V2 × V2 ↦ lower z.1) '' E
  have hB : B.Finite := hE.image _
  have z4 (x : B) : ∃ (a b : D2) (w : a3z p),
      a ≠ b ∧ ((a : V2), (b : V2)) ∈ E ∧
      initial.map a ∈ w.left.source ∧ initial.map b ∈ w.right.source ∧
      lower a = (x : s.Carrier) := by
    obtain ⟨z, hzE, hzx⟩ := x.property
    have hz := hZ.subset (hEs.subset hzE).1
    let a : D2 := ⟨z.1, hz.1⟩
    let b : D2 := ⟨z.2, hz.2.1⟩
    have hab : a ≠ b := fun heq ↦ hz.2.2.2 (congrArg Subtype.val heq)
    have mPV : initial.map a ≠ initial.map b := fun heq ↦
      hab (initial.embedding.injective heq)
    obtain ⟨w, ha, hb⟩ := step.dt3.eCO
      (fun y ↦ (step.cc7 y).1)
      (fun y ↦ (step.cc7 y).2) hz.2.2.1 mPV
    exact ⟨a, b, w, hab, hzE, ha, hb, hzx⟩
  choose a b w hab hpair ha hb hvalue using z4
  have hxW (x : B) : (x : s.Carrier) ∈ (w x).target := by
    rw [← hvalue x, ← (w x).dIL]
    change p (initial.map (a x)) ∈ (w x).left.target
    exact (congrFun (w x).aU2 _) ▸ (w x).left.map_source (ha x)
  obtain ⟨n, q, V, hV, hdis⟩ := mPW hB
    (fun x ↦ (w x).target) (fun x ↦ (w x).open_target) hxW
  refine ⟨n, q, w ∘ q, V,
    ?_, hdis, mPX p V hdis, ?_⟩
  · intro k
    exact ⟨(hV k).1, (hV k).2.1, (hV k).2.2.1, (hV k).2.2.2.1,
      (hV k).2.2.2.2, a (q k), b (q k), hab _, hpair _, ha _, hb _, hvalue _⟩
  · intro k a b
    exact ⟨step.e2l (w (q k)).left
      (fun x _ ↦ congrFun (w (q k)).aU2 x) a b,
      step.e2l (w (q k)).right
      (fun x _ ↦ congrFun (w (q k)).arF x) a b⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D2" => closedBall (0 : V2) 1
private def aa1x : C3 ≃L[ℝ] V3 where
  toFun z := ![z.2, z.1.1, z.1.2]
  invFun z := ((z 1, z 2), z 0)
  left_inv := fun _ ↦ rfl
  right_inv := by intro z; ext i; fin_cases i <;> rfl
  map_add' := by intro x y; ext i; fin_cases i <;> rfl
  map_smul' := by intro a x; ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t} {R wS : Set M}
  {base : wS} {aEH : Subgroup (Qj wS base)}
  {old : aSq t R wS base aEH}
theorem bny.aa1y
    (data : bny step old)
    (a b : D2) (hab : a ≠ b)
    (hpair : step.projection (step.inclusion (data.initial.map a)) =
      step.projection (step.inclusion (data.initial.map b)))
    (hex : ((a : V2), (b : V2)) ∉ data.exceptional)
    (W : Set s.Carrier) (hW : IsOpen W)
    (haW : step.projection (step.inclusion (data.initial.map a)) ∈ W) :
    ∃ B : dYH s.charts
      (step.projection ∘ step.inclusion) data.initial.map
      (s.projection ⁻¹' R) a b, B.chart.source ⊆ W := by
  obtain ⟨a', b', w, c, T, hperm, hleft, hright, hpoint, hsource, _hzero,
    hPL, _hbranches, _hpre, fNp, iiz⟩ :=
    data.crossings a b hab hpair hex W hW haW
  let L := c.trans aa1x
  let B := T.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hBs : B.source = T.source := by ext z; simp [B]
  have lV (k : s.Index) : (s.charts k).symm.trans B ∈ jz V3 := by
    apply (amL _).mpr
    have hcomp := (adV
      L.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp (hPL k).1
    exact hcomp.mono ((s.charts k).symm.trans B).open_source
      (fun z hz ↦ ⟨⟨hz.1, hBs.subset hz.2⟩, mem_univ _⟩)
  have ae0 :
      (data.initial.map a ∈ w.left.source ∧ data.initial.map b ∈ w.right.source) ∨
      (data.initial.map a ∈ w.right.source ∧ data.initial.map b ∈ w.left.source) := by
    rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hleft, hright⟩
    · exact Or.inr ⟨hright, hleft⟩
  exact ⟨{
    window := w
    chart := B
    labels := ae0
    point := hBs.symm ▸ hpoint
    source := fun z hz ↦ (hsource (hBs.subset hz)).2.2
    compatible := lV
    blR := fun z hz ↦ (fNp z (hBs.subset hz)).trans
      ⟨fun h ↦ ⟨h, interior_subset (hsource (hBs.subset hz)).2.1⟩, And.left⟩
    blS := fun z hz ↦ (iiz z (hBs.subset hz)).trans
      ⟨fun h ↦ ⟨h, interior_subset (hsource (hBs.subset hz)).2.1⟩, And.left⟩
    region := Or.inl (fun z hz ↦ (hsource (hBs.subset hz)).2.1) },
    fun z hz ↦ (hsource (hBs.subset hz)).1⟩
end Geometry.aaU
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaLZ
    {E ι : Type*} [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {W : Set E} (e : ι → Qa W V3)
    (hcover : ∀ x : W, ∃ i, x ∈ (e i).source)
    (hrep : ∀ i, ∃ (A : Set E) (g : E → V3), fF g A ∧
      ∀ x ∈ (e i).source, (x : E) ∈ A ∧ e i x = g x)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (f : E → W)
    (hval : ∀ x ∈ K.space, (f x : E) = x) :
    e5 e f K.space := by
  have hfc : Qf (fun x : K.space => f x) := by
    apply continuous_induced_rng.mpr
    convert (continuous_subtype_val : Continuous (fun x : K.space => (x : E))) using 1
    funext x
    exact hval x x.property
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr hfc,?_⟩
  intro x
  obtain ⟨i,hi⟩ := hcover (f x)
  let O : Set K.space := (fun y => f y) ⁻¹' (e i).source
  have hO : IsOpen O := (e i).open_source.preimage hfc
  obtain ⟨J,V,hJ,hJK,hV,hxV,hVJ,hJO⟩ := K.a7f hK x hO hi
  have hmap : MapsTo f J.space (e i).source :=
    fun y hy => hJO (show (⟨y,hJK hy⟩ : K.space) ∈ Subtype.val ⁻¹' J.space from hy)
  obtain ⟨A,g,hg,hgv⟩ := hrep i
  have hJA : J.space ⊆ A := by
    intro y hy
    simpa only [hval y (hJK hy)] using (hgv (f y) (hmap hy)).1
  refine ⟨i,J,V,hJ,hJK,hV,hxV,hVJ,hmap,?_⟩
  apply (hg.restrict J hJ hJA).congr
  intro y hy
  change g y = e i (f y)
  rw [(hgv (f y) (hmap hy)).2,hval y (hJK hy)]
theorem mKV
    {E ι : Type*} [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {W D B : Set E} (e : ι → Qa W V3)
    (hcover : ∀ x : W, ∃ i, x ∈ (e i).source)
    (hrep : ∀ i, ∃ (A : Set E) (g : E → V3), fF g A ∧
      ∀ x ∈ (e i).source, (x : E) ∈ A ∧ e i x = g x)
    (hD : c8 V3 D B) (hDW : D ⊆ W) :
    Nonempty (adW e ((Subtype.val : W → E) ⁻¹' D)
      ((Subtype.val : W → E) ⁻¹' B)) := by
  classical
  obtain ⟨p,hp,_⟩ := hD.sdiff_nonempty
  let f : E → W := fun x => if hx : x ∈ W then ⟨x,hx⟩ else ⟨p,hDW hp⟩
  have hval (x : E) (hx : x ∈ D) : (f x : E) = x := by
    simp only [f,dif_pos (hDW hx)]
  have hcopy := hD
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hcopy
  have hf : e5 e f D := by
    rw [←hKs]
    exact aaLZ e hcover hrep K hK f
      (fun x hx => hval x (hKs.subset hx))
  have hfi : InjOn f D := by
    intro x hx y hy hxy
    simpa only [hval x hx,hval y hy] using congrArg Subtype.val hxy
  have him (A : Set E) (hAD : A ⊆ D) : f '' A = (Subtype.val : W → E) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change (f y : E) ∈ A
      rwa [hval y (hAD hy)]
    · intro hx
      refine ⟨x,hx,Subtype.ext (hval x (hAD hx))⟩
  simpa only [him D subset_rfl,him B hD.1] using
    bUI hD (ContinuousLinearEquiv.refl ℝ V3) hf subset_rfl hfi
end PoincareMT.aY
end
section
open Set Metric Geometry Geometry.dgc
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Icc (-1 : ℝ) 1
theorem aaLd
    {X ι κ : Type*} [MetricSpace X] [Fintype κ] [DecidableEq κ]
    {e : ι → OpenPartialHomeomorph X V3} {R U : Set X}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hR : IsCompact R) (he : j3 e R)
    (hSR : ∀ i, S i ⊆ interior R) (hU : IsOpen U) (hSU : ∀ i, S i ⊆ U) :
    ∃ (t₀ : κ → Finset R)
      (N : ∀ i, SimplicialComplex ℝ (t₀ i → ℝ × V3))
      (HB : ∀ i, (N i).space ≃ₜ S i)
      (c : ∀ i, (t₀ i → ℝ × V3) × ℝ → X) (δ : κ → ℝ),
      let Q := R \ ⋃ i, c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2))
      let B : κ × Bool → Set X := fun b => c b.1 '' ((N b.1).space ×ˢ
        ({if b.2 then δ b.1 / 2 else -(δ b.1 / 2)} : Set ℝ))
      ∃ (H : ∀ b, S b.1 ≃ₜ B b) (_sB : ∀ b, oG e (B b))
        (t : Finset Q) (F : X → (t → ℝ × V3))
        (K : SimplicialComplex ℝ (t → ℝ × V3)) (HQ : Q ≃ₜ K.space)
        (C : SimplicialComplex ℝ ((t → ℝ × V3) × ((κ × Bool) → ℝ))),
        (∀ i, (N i).faces.Finite ∧
          e5 e (c i) ((N i).space ×ˢ J) ∧
          Topology.IsEmbedding (fun z : ((N i).space ×ˢ J :
            Set ((t₀ i → ℝ × V3) × ℝ)) => c i z) ∧
          (∀ x : (N i).space, c i ((x : t₀ i → ℝ × V3), 0) = HB i x) ∧
          0 < δ i ∧ δ i ≤ 1 / 2 ∧
          MapsTo (c i) ((N i).space ×ˢ Icc (-δ i) (δ i)) (U ∩ interior R)) ∧
        (∀ i, IsOpen (c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2)))) ∧
        Pairwise (fun i j => Disjoint
          (c i '' ((N i).space ×ˢ Icc (-(δ i / 2)) (δ i / 2)))
          (c j '' ((N j).space ×ˢ Icc (-(δ j / 2)) (δ j / 2)))) ∧
        (∀ b (x : S b.1), (H b x : X) =
          c b.1 (((HB b.1).symm x : t₀ b.1 → ℝ × V3),
            if b.2 then δ b.1 / 2 else -(δ b.1 / 2))) ∧
        IsCompact Q ∧ j3 e Q ∧
        frontier Q = frontier R ∪ ⋃ b, B b ∧
        Pairwise (fun b a => Disjoint (B b) (B a)) ∧
        (⋃ b, B b) ⊆ U ∩ interior R ∧
        frontier R ⊆ Q ∧ Q \ U = R \ U ∧ Disjoint (⋃ i, S i) Q ∧
        Continuous F ∧
        (∀ j, k7 (F ∘ (e j).symm) (e j).target) ∧
        InjOn F Q ∧ K.faces.Finite ∧ K.space = F '' Q ∧
        (∀ x : Q, (HQ x : t → ℝ × V3) = F x) ∧
        (∀ x ∈ Q, ∃ (j : ι) (V : Set X) (a : (t → ℝ × V3) →ᴬ[ℝ] V3),
          IsOpen V ∧ x ∈ V ∧ V ⊆ (e j).source ∧ EqOn (a ∘ F) (e j) V) ∧
        (∀ b, c8 V3 (cap b (F '' B b)) (lift '' (F '' B b))) ∧
        (∀ b, cap b (F '' B b) ∩ lift '' K.space = lift '' (F '' B b)) ∧
        Pairwise (fun b a => Disjoint (cap b (F '' B b)) (cap a (F '' B a))) ∧
        Disjoint (lift '' (F '' frontier R)) (⋃ b, cap b (F '' B b)) ∧
        C.faces.Finite ∧ C.space = lift '' K.space ∪ ⋃ b, cap b (F '' B b) ∧
        let W := C.space \ lift '' (F '' frontier R)
        ∃ atlas : W → OpenPartialHomeomorph W V3,
          (∀ p : W, p ∈ (atlas p).source) ∧ j3 atlas Set.univ ∧
          ∀ p : W, ∃ (A : Set ((t → ℝ × V3) × ((κ × Bool) → ℝ)))
            (f : ((t → ℝ × V3) × ((κ × Bool) → ℝ)) → V3)
            (g : V3 → ((t → ℝ × V3) × ((κ × Bool) → ℝ))),
            fF f A ∧
            fF g (closedBall (0 : V3) 1) ∧
            (∀ x ∈ (atlas p).source, (x : (t → ℝ × V3) × ((κ × Bool) → ℝ)) ∈ A ∧
              atlas p x = f x) ∧
            (atlas p).target ⊆ interior (closedBall (0 : V3) 1) ∧
            ∀ y ∈ (atlas p).target,
              ((atlas p).symm y : (t → ℝ × V3) × ((κ × Bool) → ℝ)) = g y := by
  classical
  obtain ⟨t₀, N, HB, c, δ, d, PB, sB, t, F, K, L, HQ, C,
    oq, bvf, coP, hd, hPB, hQ, akn, bd0, avM, iOg,
    hfinite, gxW, aMH⟩ :=
    aaLj S sS hdis hR he hSR hU hSU
  let Q := R \ ⋃ i, c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2))
  let B : κ × Bool → Set X := fun b => c b.1 '' ((N b.1).space ×ˢ
    ({if b.2 then δ b.1 / 2 else -(δ b.1 / 2)} : Set ℝ))
  obtain ⟨hFc, hF, hFi, hK, _, _, hKs, _, hHQ, _, _, r8, _, _,
    hball, aph, e1D, hC, hCs⟩ := hfinite
  let H : ∀ b, S b.1 ≃ₜ B b := fun b => (HB b.1).symm.trans (PB b)
  have dso (b : κ × Bool) (x : S b.1) :
      (H b x : X) = c b.1 (((HB b.1).symm x : t₀ b.1 → ℝ × V3),
        if b.2 then δ b.1 / 2 else -(δ b.1 / 2)) := hPB b ((HB b.1).symm x)
  have hold : frontier R ⊆ Q := by
    intro x hx
    apply hQ.isClosed.frontier_subset
    rw [bd0]
    exact Or.inl hx
  have kfi (i : κ) :
      c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2)) ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, _, _, _, hδ, _, lU⟩ := oq i
    exact (lU ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩).1
  have abY : Q \ U = R \ U := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2⟩
    · intro hx
      refine ⟨⟨hx.1, ?_⟩, hx.2⟩
      intro hi
      obtain ⟨i, hi⟩ := mem_iUnion.mp hi
      exact hx.2 (kfi i hi)
  have hSQ : Disjoint (⋃ i, S i) Q := by
    apply disjoint_left.mpr
    intro x hx hqx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    let y := (HB i).symm ⟨x, hxi⟩
    obtain ⟨_, _, _, hc0, hδ, _, _⟩ := oq i
    apply hqx.2
    exact mem_iUnion.mpr ⟨i, ⟨((y : t₀ i → ℝ × V3), 0),
      ⟨y.property, by constructor <;> linarith⟩,
      (hc0 y).trans (congrArg Subtype.val ((HB i).apply_symm_apply ⟨x, hxi⟩))⟩⟩
  let E := (t → ℝ × V3) × ((κ × Bool) → ℝ)
  let P : Set E := lift '' K.space
  let caps : κ × Bool → Set E := fun b => cap b (F '' B b)
  let bases : κ × Bool → Set E := fun b => lift '' (F '' B b)
  let Z : Set E := lift '' (F '' frontier R)
  let T : Set E := P ∪ ⋃ b, caps b
  let W : Set E := C.space \ Z
  have hBsub (b : κ × Bool) : B b ⊆ Q := by
    intro x hx
    apply hQ.isClosed.frontier_subset
    rw [bd0]
    exact Or.inr (mem_iUnion.mpr ⟨b, hx⟩)
  have aaLk : Disjoint Z (⋃ b, caps b) := by
    apply disjoint_left.mpr
    rintro z ⟨_, ⟨x, hx, rfl⟩, rfl⟩ hz
    obtain ⟨b, hb⟩ := mem_iUnion.mp hz
    have hxK : F x ∈ K.space := hKs.symm ▸ mem_image_of_mem F (hold hx)
    have brx := (aph b).subset ⟨hb, mem_image_of_mem lift hxK⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := brx
    have hyx : y = x := hFi (hBsub b hy) (hold hx) (congrArg Prod.fst hxy)
    exact hx.2 (iOg (mem_iUnion.mpr ⟨b, hyx ▸ hy⟩)).2
  let FL : X → E := fun x => lift (F x)
  let aL : (t → ℝ × V3) →ᴬ[ℝ] E :=
    (ContinuousAffineMap.id ℝ _).prod (ContinuousAffineMap.const ℝ _ 0)
  have haL : fF aL K.space :=
    ⟨K, hK, rfl, K.wY aL⟩
  obtain ⟨HL, _, hHL⟩ := haL.akI
    (fun _ _ _ _ h => congrArg Prod.fst h)
  let HP : Q ≃ₜ P := HQ.trans HL
  have hHP (x : Q) : (HP x : E) = FL x := by
    change (HL (HQ x) : E) = _
    rw [hHL, hHQ]
    rfl
  have hFL : ∀ j, k7 (FL ∘ (e j).symm) (e j).target := by
    intro j
    exact (hF j).prod_mk (adV
      (ContinuousAffineMap.const ℝ V3 (0 : (κ × Bool) → ℝ)) (e j).open_target)
  have iPj : InjOn FL Q := fun x hx y hy h => hFi hx hy (congrArg Prod.fst h)
  have b4N : IsClosed Z := by
    have cW := hR.of_isClosed_subset isClosed_frontier hR.isClosed.frontier_subset
    exact ((cW.image hFc).image
      (continuous_id.prodMk continuous_const : Continuous (lift : (t → ℝ × V3) → E))).isClosed
  have fq : FL '' frontier Q ⊆ Z ∪ ⋃ b, bases b := by
    rintro _ ⟨x, hx, rfl⟩
    rw [bd0] at hx
    rcases hx with hx | hx
    · exact Or.inl (mem_image_of_mem lift (mem_image_of_mem F hx))
    · obtain ⟨b, hb⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨b, mem_image_of_mem lift (mem_image_of_mem F hb)⟩)
  have hWT : W ⊆ T := fun _ hx => hCs.subset hx.1
  have amu : IsOpen ((Subtype.val : T → E) ⁻¹' W) := by
    have heq : (Subtype.val : T → E) ⁻¹' W =
        ((Subtype.val : T → E) ⁻¹' Z)ᶜ := by
      ext x
      exact and_iff_right (hCs.symm.subset x.property)
    rw [heq]
    exact (b4N.preimage continuous_subtype_val).isOpen_compl
  have hcol : ∀ b, ∃ (g : E × ℝ → E)
      (G : (bases b ×ˢ Icc (0 : ℝ) 1 : Set (E × ℝ)) ≃ₜ
        g '' (bases b ×ˢ Icc (0 : ℝ) 1)),
      G.f8 ∧ (∀ z, (G z : E) = g z) ∧
      MapsTo g (bases b ×ˢ Icc (0 : ℝ) 1) P ∧
      (∀ x ∈ bases b, g (x, 0) = x) ∧
      (∀ z ∈ bases b ×ˢ Icc (0 : ℝ) 1, g z ∈ bases b ↔ z.2 = 0) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        IsOpen ((Subtype.val : P → E) ⁻¹' (g '' (bases b ×ˢ Ico 0 ε))) := by
    intro b
    obtain ⟨g, G, hG, hGv, hgP, hg0, hgB, _, edc⟩ := aMH b
    exact ⟨g, G, hG, hGv, hgP, hg0, hgB, edc⟩
  have hpoint (p : W) := aaLl
    akn FL hFL iPj HP hHP gxW.isClosed caps bases
    (fun b => (hball b).isCompact.isClosed) e1D hball
    (fun b => (inter_comm P (caps b)).trans (aph b)) fq hcol
    ⟨p, hWT p.property⟩ p.property.2
  choose A charts f g hAT ewL hsource htarget hf hg yI yQ using hpoint
  obtain ⟨atlas, hcenter, lV, dnY, fEh, aaLm, aaLn⟩ :=
    OpenPartialHomeomorph.aaLo
      hWT amu charts A (fun _ => closedBall (0 : V3) 1) f g
      ewL hf hg hsource htarget yI yQ
  have bIQ : j3 atlas Set.univ := by
    refine ⟨(fun x => ⟨x, hcenter x⟩), lV, isClosed_univ, ?_⟩
    simp
  refine ⟨t₀, N, HB, c, δ, H, sB, t, F, K, HQ, C, oq, bvf, coP, dso,
    hQ, akn, bd0, avM, iOg, hold, abY, hSQ,
    hFc, hF, hFi, hK, hKs, hHQ, r8, hball, aph, e1D, aaLk,
    hC, hCs, atlas, hcenter, bIQ, ?_⟩
  intro p
  refine ⟨A p, f p, g p, hf p, hg p, ?_, ?_, aaLn p⟩
  · intro x hx
    exact ⟨hsource p _ ((dnY p) ▸ hx), aaLm p x hx⟩
  · intro y hy
    exact htarget p (((fEh p) ▸ hy).1)
end PoincareMT.aY
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aapQ
    (P : Fin 3 → SimplicialComplex ℝ V3) (hP : ∀ i, (P i).faces.Finite)
    (A : Set V3) (p : Fin 2 → V3) (hPa : (P 2).space = A)
    (hd : c8 ℝ A {p 0, p 1}) (hpne : p 0 ≠ p 1)
    (W : Set V3) (hW : IsOpen W) (hAW : A ⊆ W)
    (aZ6 : ∀ x ∈ W, x ∈ A ↔ x ∈ (P 0).space ∧ x ∈ (P 1).space)
    (B : Fin 2 → Qa V3 V3)
    (hB : ∀ i, B i ∈ jz V3)
    (hpB : ∀ i, p i ∈ (B i).source) (hBp : ∀ i, B i (p i) = 0)
    (adp : ∀ i x, x ∈ (B i).source →
      (x ∈ (P 0).space ↔ B i x 0 = 0 ∧ 0 ≤ B i x 2))
    (aaW : ∀ i x, x ∈ (B i).source → (x ∈ (P 1).space ↔ B i x 1 = 0))
    (C : ↥(A \ {p 0, p 1}) → Qa V3 V3)
    (hC : ∀ q, C q ∈ jz V3)
    (hqC : ∀ q, (q : V3) ∈ (C q).source)
    (mD : ∀ q (i : Fin 2) x, x ∈ (C q).source →
      (x ∈ (P i.castSucc).space ↔ C q x i.castSucc = 0)) :
    ∃ (R : Set V3) (E : Fin 2 → Qa V3 V3)
      (V : Fin 2 → Set V3) (T : Set V3) (b : I ≃ₜ A)
      (iG : ↥(dO.oN ×ˢ I) ≃ₜ T),
      IsClosed R ∧ A ⊆ R ∧ A ∩ frontier R = {p 0, p 1} ∧
      A \ {p 0, p 1} ⊆ interior R ∧
      (∀ i, E i ∈ jz V3 ∧ p i ∈ (E i).source ∧
        (E i).source ⊆ W ∧ E i (p i) = 0) ∧
      Pairwise (fun i j => Disjoint (E i).source (E j).source) ∧
      (∀ i x, x ∈ (E i).source →
        (x ∈ (P 0).space ↔ E i x 0 = 0 ∧ 0 ≤ E i x 2)) ∧
      (∀ i x, x ∈ (E i).source → (x ∈ (P 1).space ↔ E i x 1 = 0)) ∧
      (∀ i, IsOpen (V i) ∧ p i ∈ V i ∧ V i ⊆ (E i).source ∩ W ∧
        (∀ x ∈ V i, x ∈ R ↔ 0 ≤ E i x 2) ∧
        (∀ x ∈ V i, x ∈ frontier R ↔ E i x 2 = 0)) ∧
      T ⊆ R ∩ W ∧ T ⊆ (⋃ i, V i) ∪ interior R ∧
      b.f8 ∧ (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : V3) = p 0 ∧
      (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : V3) = p 1 ∧ iG.f8 ∧
      (∀ t : I, (iG ⟨((0, 0), t), dO.axu 0 false
        (left_mem_segment ℝ _ _), t.property⟩ : V3) = b t) ∧
      (∀ (i : Fin 2) (x : ↥(dO.oN ×ˢ I)),
        (x : P2 × ℝ).1 ∈ dO.alP i ↔ (iG x : V3) ∈ (P i.castSucc).space) ∧
      (∀ x : ↥(dO.oN ×ˢ I),
        (iG x : V3) ∈ frontier R ↔ (x : P2 × ℝ).2 = 0 ∨ (x : P2 × ℝ).2 = 1) := by
  classical
  obtain ⟨R, K, M, E, V, G, hR, hAR, hAF, hAI, hK, hAK, hKW, hKV,
    hE, hdis, kcp, c1Y, hV, hM, hreg, hfr, _, afn, aer, hG⟩ :=
    aapM P hP A p hPa hd hpne W hW hAW aZ6 B hB hpB hBp
      adp aaW C hC hqC mD
  let S : Fin 2 → Set V3 := fun i => R ∩ (P i.castSucc).space
  obtain ⟨N, L, hN, hL, hNK, ajU⟩ := aapR K hK hd hpne hAK hAR
    hAF S M (fun i => (hM i).1) (.inl false) (.inl true) (.inr 2)
    (fun i => .inr i.castSucc) hreg hfr afn aer (by
      intro x hx
      obtain ⟨hq, _, anu, hGA, hGS, hGR⟩ := hG ⟨x, hx⟩
      exact ⟨G ⟨x, hx⟩, hq, anu, hGA, hGS, hGR⟩)
  let : Fintype N.faces := hN.fintype
  let : ∀ i, Fintype (L i).faces := fun i => (hN.subset (hL i).1).fintype
  obtain ⟨aGs, iG, bNg, hb0, hb1, ef9, aapS, aapT, dbF⟩ := ajU
  let T := ((L (.inl false)).ai9 (L (.inr 2))).space
  have hLA : (L (.inr 2)).space = A := (hL (.inr 2)).2.1.trans afn
  let b : I ≃ₜ A := aGs.trans (Homeomorph.setCongr hLA)
  have hb : b.f8 := bNg.trans
    (Homeomorph.cD4 hLA (L (.inr 2)) (hN.subset (hL (.inr 2)).1) rfl)
  have kcq : T ⊆ K.space ∩ R := by
    intro x hx
    have hxL : x ∈ (L (.inl false)).space :=
      (L (.inl false)).azA.aaN.subset
        (zV ((L (.inl false)).bJ4 (L (.inr 2))) hx)
    exact hreg.subset ((hL (.inl false)).2.1.subset hxL)
  refine ⟨R, E, V, T, b, iG, hR, hAR, hAF, hAI, hE, hdis, kcp, c1Y, hV,
    (fun x hx => ⟨(kcq hx).2, hKW (kcq hx).1⟩),
    (fun x hx => hKV (kcq hx).1), hb, hb0, hb1, ef9, aapS, ?_, dbF⟩
  intro i x
  exact (aapT i x).trans (and_iff_right (kcq (iG x).property).2)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem aaYi
    {X ι G : Type*} [Qb X]
    [Qd G] [Qe ℝ G] [FiniteDimensional ℝ G]
    {e : ι → Qa X V3} {R N : Set X} {j : V2 → X}
    (P : uY e R j) (F : X → G)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F N) (hPN : MapsTo P.map (Disk ×ˢ Icc (-1 : ℝ) 1) N) :
    ∃ H : (F '' (P.map '' (Rim ×ˢ J))) ≃ₜ
        ((F '' (P.map '' (Rim ×ˢ {-(1/2 : ℝ)}))) ×ˢ I : Set (G × ℝ)),
      H.f8 ∧
      ∀ (b : Bool) (x : F '' (P.map '' (Rim ×ˢ J))),
        (x : G) ∈ F '' (P.map '' (Rim ×ˢ {if b then (1/2 : ℝ) else -(1/2)})) ↔
          (H x : G × ℝ) ∈
            (F '' (P.map '' (Rim ×ˢ {-(1/2 : ℝ)}))) ×ˢ {if b then (1 : ℝ) else 0} := by
  obtain ⟨K,hK,hKs⟩ := a2d (ι := Fin 2)
  obtain ⟨_,_,_,_,_,_,⟨_,⟨KI,hKI,aXA,_⟩,_⟩,_⟩ :=
    aa2 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨L,hL,hLs,_⟩ := K.bwJ KI hK hKI
  rw [aXA] at hLs
  let A : (V2 × ℝ) →ᴬ[ℝ] (V2 × ℝ) :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
      ((ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ (V2 × ℝ) (1/2))
  have a53 (z : V2 × ℝ) : A z = (z.1,z.2-1/2) := rfl
  let c := P.map ∘ A
  have kL (z : V2 × ℝ) (hz : z ∈ K.space ×ˢ I) :
      A z ∈ Disk ×ˢ Icc (-1 : ℝ) 1 := by
    rw [a53]
    exact ⟨sphere_subset_closedBall (hKs.subset hz.1),
      by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hc : e5 e c (K.space ×ˢ I) := by
    rw [←hLs]
    exact P.polyhedral.afH L hL
      ⟨L,hL,rfl,L.wY A⟩
      (fun z hz => kL z (hLs.subset hz))
  have hci : InjOn c (K.space ×ˢ I) := by
    intro z hz w hw hzw
    have hh := P.injective (kL z hz) (kL w hw) hzw
    rw [a53,a53] at hh
    injection hh with hfst hsnd
    exact Prod.ext hfst (by linarith)
  obtain ⟨D,hD,_,bvi,_⟩ := qNn K hK c hc hci
    (fun z hz => hPN (kL z hz)) F hF hFi
  have hbase : (fun x => F (c (x,0))) '' K.space =
      F '' (P.map '' (Rim ×ˢ {-(1/2 : ℝ)})) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨P.map (x,-(1/2)),⟨(x,-(1/2)),⟨hKs.subset hx,rfl⟩,rfl⟩,?_⟩
      simp [c,a53]
    · rintro ⟨_,⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩,rfl⟩
      change t = -(1/2 : ℝ) at ht
      subst t
      refine ⟨x,hKs.symm.subset hx,?_⟩
      simp [c,a53]
  have htarget : (F ∘ c) '' (K.space ×ˢ I) = F '' (P.map '' (Rim ×ˢ J)) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨P.map (A z),⟨A z,?_,rfl⟩,rfl⟩
      rw [a53]
      exact ⟨hKs.subset hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      refine ⟨(z.1,z.2+1/2),⟨hKs.symm.subset hz.1,
        by linarith [hz.2.1],by linarith [hz.2.2]⟩,?_⟩
      change F (P.map (A (z.1,z.2+1/2))) = F (P.map z)
      rw [a53]
      simp
  let H := (Homeomorph.setCongr htarget.symm).trans
    (D.symm.trans (Homeomorph.setCongr (congrArg (fun Z => Z ×ˢ I) hbase)))
  have hH : H.f8 := hD.symm.setCongr htarget
    (congrArg (fun Z => Z ×ˢ I) hbase)
  have anh (z : V2 × ℝ) (hz : z ∈ Rim ×ˢ J) :
      (H ⟨F (P.map z),⟨P.map z,⟨z,hz,rfl⟩,rfl⟩⟩ : G × ℝ).2 = z.2+1/2 := by
    let x : K.space := ⟨z.1,hKs.symm.subset hz.1⟩
    let t : I := ⟨z.2+1/2,by linarith [hz.2.1],by linarith [hz.2.2]⟩
    have hv := bvi x t
    have heq : c ((x : V2),(t : ℝ)) = P.map z := by
      change P.map (A (z.1,z.2+1/2)) = P.map z
      rw [a53]
      simp
    rw [heq] at hv
    let u : ((fun x => F (c (x,0))) '' K.space) ×ˢ I :=
      ⟨(F (c ((x : V2),0)),(t : ℝ)),⟨mem_image_of_mem _ x.property,t.property⟩⟩
    let y : (F ∘ c) '' (K.space ×ˢ I) :=
      ⟨F (P.map z),htarget.symm.subset ⟨P.map z,⟨z,hz,rfl⟩,rfl⟩⟩
    have huv : D u = y := Subtype.ext hv
    have hpre : D.symm y = u := by rw [←huv,D.symm_apply_apply]
    change (D.symm y : G × ℝ).2 = z.2+1/2
    rw [hpre]
  refine ⟨H,hH,?_⟩
  intro b ⟨x,hx⟩
  obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := hx
  have aP5 : z ∈ Disk ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨sphere_subset_closedBall hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hmem : F (P.map z) ∈
      F '' (P.map '' (Rim ×ˢ {if b then (1/2 : ℝ) else -(1/2)})) ↔
      z.2 = if b then (1/2 : ℝ) else -(1/2) := by
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,hwz⟩
      have bYA : w ∈ Disk ×ˢ Icc (-1 : ℝ) 1 := by
        refine ⟨sphere_subset_closedBall hw.1,?_⟩
        have hwt : w.2 = if b then (1/2 : ℝ) else -(1/2) := hw.2
        rw [hwt]
        cases b <;> norm_num
      have hzw := P.injective bYA aP5 (hFi (hPN bYA) (hPN aP5) hwz)
      exact (congrArg Prod.snd hzw).symm.trans hw.2
    · intro ht
      exact ⟨P.map z,⟨z,⟨hz.1,ht⟩,rfl⟩,rfl⟩
  change _ ↔ (H _ : G × ℝ).1 ∈ _ ∧ (H _ : G × ℝ).2 = _
  rw [hmem,anh z hz]
  have l2w := (H ⟨F (P.map z),⟨P.map z,⟨z,hz,rfl⟩,rfl⟩⟩).property.1
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, and_iff_right l2w] <;> constructor <;> intro h <;> linarith
end PoincareMT.aY.uY
end
section
open Set Geometry Geometry.aSp
namespace Set
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
open PoincareMT.aY.a57
theorem aaYb
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Finite ι]
    {B S : Set E} {T : Set F} (hB : c8 V3 B S)
    (a r : ι → Set E) (ha : ∀ j, c8 V3 (a j) (r j))
    (haB : ∀ j, a j ⊆ B \ S) (hdis : Pairwise fun j k => Disjoint (a j) (a k))
    (H : B ≃ₜ T) (hH : H.f8) (f : E → F)
    (hf : fF f B) (hfi : InjOn f B)
    (hval : ∀ x : B, (H x : F) = f x) :
    let p := B \ ⋃ j, a j \ r j
    let Q := T \ ⋃ j, (f '' a j) \ (f '' r j)
    ∃ e : p ≃ₜ Q, e.f8 ∧ (∀ x : p, (e x : F) = f x) ∧
      ∀ j (x : p), (x : E) ∈ r j ↔ (e x : F) ∈ f '' r j := by
  dsimp only
  have hmarked (c : Set E) (hc : c ⊆ B) (x : B) :
      (x : E) ∈ c ↔ (H x : F) ∈ f '' c := by
    rw [hval]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      exact hfi (hc hy) x.property hyx ▸ hy
  have hopen : IsOpen ((Subtype.val : B → E) ⁻¹' (⋃ j, a j \ r j)) := by
    rw [preimage_iUnion]
    exact isOpen_iUnion fun j => hB.mNL
      (ha j) ((haB j).trans sdiff_subset)
  have himage : (Subtype.val : B → E) ''
      (((Subtype.val : B → E) ⁻¹' (⋃ j, a j \ r j))ᶜ) = B \ ⋃ j, a j \ r j := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  have hclosed : IsClosed (B \ ⋃ j, a j \ r j) := by
    rw [← himage]
    exact hB.isCompact.isClosed.isClosedMap_subtype_val _ hopen.isClosed_compl
  obtain ⟨K, hK, hKs, _⟩ := hf
  obtain ⟨_, L, _, _, _, _, _, hL, hLs, _, _⟩ :=
    K.mNy hK a r ha
      (fun j => (haB j).trans (sdiff_subset.trans hKs.symm.subset)) hdis
      (hKs.symm ▸ hclosed)
  have bQL : L.space = B \ ⋃ j, a j \ r j := by simpa only [hKs] using hLs
  have cJI (x : B) : (x : E) ∈ B \ ⋃ j, a j \ r j ↔
      (H x : F) ∈ T \ ⋃ j, (f '' a j) \ (f '' r j) := by
    have bYw : (x : E) ∈ ⋃ j, a j \ r j ↔
        (H x : F) ∈ ⋃ j, (f '' a j) \ (f '' r j) := by
      simp only [mem_iUnion, mem_sdiff,
        ← hmarked (a _) ((haB _).trans sdiff_subset),
        ← hmarked (r _) ((ha _).1.trans ((haB _).trans sdiff_subset))]
    simp only [mem_sdiff, x.property, (H x).property, true_and, bYw]
  exact ⟨H.aqz sdiff_subset sdiff_subset cJI,
    hH.aqz sdiff_subset sdiff_subset cJI L hL bQL,
    (fun x => hval ⟨x, x.property.1⟩),
    fun j x => hmarked (r j) ((ha j).1.trans ((haB j).trans sdiff_subset))
      ⟨x, x.property.1⟩⟩
end Set
end
section
open Set Metric Geometry CategoryTheory AlgebraicTopology
universe u v
namespace PoincareMT.aY.a2b
variable {K : Type v} [Ring K] (A : ModuleCat.{u} K)
  {X Y : Type u} [Qb X] [Qb Y]
noncomputable def eB4 (f : C(X, Y)) (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of X)).homology A n ⟶
      (TopCat.toSSet.obj (TopCat.of Y)).homology A n :=
  HomologicalComplex.homologyMap
    (((singularChainComplexFunctor (ModuleCat.{u} K)).obj A).map (TopCat.ofHom f)) n
set_option backward.isDefEq.respectTransparency false in
theorem mHW (q : C(X, Y)) (s : C(Y, X))
    (H : (q.comp s).Homotopic (ContinuousMap.id Y)) (n : ℕ) :
    eB4 A s n ≫ eB4 A q n =
      𝟙 ((TopCat.toSSet.obj (TopCat.of Y)).homology A n) := by
  obtain ⟨H⟩ := H
  let HT : TopCat.Homotopy (TopCat.ofHom s ≫ TopCat.ofHom q)
      (𝟙 (TopCat.of Y)) := H
  have hh := HT.congr_homologyMap_singularChainComplexFunctor A n
  unfold eB4
  rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
  calc
    _ = HomologicalComplex.homologyMap
        (((singularChainComplexFunctor (ModuleCat.{u} K)).obj A).map (𝟙 (TopCat.of Y))) n := hh
    _ = _ := by
      rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
      rfl
theorem qQX (q : C(X, Y)) (s : C(Y, X))
    (H : (q.comp s).Homotopic (ContinuousMap.id Y)) (n : ℕ) :
    Function.Injective (eB4 A s n) := by
  have hm : Mono (eB4 A s n) :=
    mono_of_mono_fac (mHW A q s H n)
  exact (ModuleCat.mono_iff_injective _).mp hm
end PoincareMT.aY.a2b
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem qLK
    {X ι κ : Type*} [Qk X] [Finite κ]
    {e : ι → Qa X (Fin 3 → ℝ)} {R U : Set X}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hR : Qc R) (he : j3 e R)
    (hSR : ∀ i, S i ⊆ interior R) (hU : IsOpen U) (hSU : ∀ i, S i ⊆ U) :
    ∃ (Q : Set X) (B : κ × Bool → Set X) (H : ∀ b, S b.1 ≃ₜ B b)
      (_sB : ∀ b, oG e (B b)) (O : κ → Set X)
      (W : ∀ i, (S i × unitInterval) ≃ₜ closure (O i)) (r : X → X),
      Q = R \ ⋃ i, O i ∧ Qc Q ∧ j3 e Q ∧
      (∀ i, IsOpen (O i) ∧ Qc (closure (O i)) ∧
        IsConnected (closure (O i)) ∧ closure (O i) ⊆ U ∩ interior R) ∧
      Pairwise (fun i j => Disjoint (closure (O i)) (closure (O j))) ∧
      (∀ i, closure (O i) ∩ Q = B (i,false) ∪ B (i,true)) ∧
      Pairwise (fun b d => Disjoint (B b) (B d)) ∧
      frontier Q = frontier R ∪ ⋃ b, B b ∧
      (∀ i x, (W i (x,0) : X) = H (i,false) x ∧
        (W i (x,1) : X) = H (i,true) x) ∧
      (∀ i x, (W i (x,⟨(1 / 2 : ℝ),by norm_num⟩) : X) = x) ∧
      (∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
      (∀ i z, (W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1 / 2) ∧
      (∀ i, S i ⊆ closure (O i)) ∧
      Qg r (R \ ⋃ i, S i) ∧ MapsTo r (R \ ⋃ i, S i) Q ∧ EqOn r id Q ∧
      (∀ x ∈ R \ ⋃ i, S i, r x ∈ connectedComponentIn (R \ ⋃ i, S i) x) ∧
      (∀ x ∈ Q, connectedComponentIn Q x = connectedComponentIn (R \ ⋃ i, S i) x ∩ Q) ∧
      ∀ x ∈ R \ ⋃ i, S i,
        connectedComponentIn Q (r x) = connectedComponentIn (R \ ⋃ i, S i) x ∩ Q := by
  obtain ⟨Q,B,H,sB,O,_,_,_,aoW,hQ,akn,hO,hCC,hinc,_,_,hBB,
    _,_,_,_,_,_,_,W,hW,hcenter⟩ :=
    aamf S sS hdis hR he hSR hU hSU
  have hCR (i : κ) : closure (O i) ⊆ R :=
    (hO i).2.2.2.trans (inter_subset_right.trans interior_subset)
  have hOi := mC3 R Q O B W (fun i b => H (i,b))
    aoW hCR hCC hinc hW
  have hSi (i : κ) (z : S i × unitInterval) :
      (W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1 / 2 := by
    have hh := mC2 (W i) (Homeomorph.refl (S i))
      ⟨(1 / 2 : ℝ),by norm_num⟩ (hcenter i) z
    exact hh.trans Subtype.ext_iff
  have hSC (i : κ) : S i ⊆ closure (O i) := by
    intro x hx
    have hh := (W i (⟨x,hx⟩,⟨(1 / 2 : ℝ),by norm_num⟩)).property
    simpa only [hcenter] using hh
  obtain ⟨_,_,hQf,hif,_⟩ := cU4 hR
    (fun i => (hO i).1) (fun i => (hO i).2.2.2.trans inter_subset_right) hCC
  rw [←aoW] at hQf hif
  have cW : frontier Q = frontier R ∪ ⋃ b, B b := by
    rw [hQf]
    congr 1
    have hf (i : κ) : frontier (O i) = B (i,false) ∪ B (i,true) :=
      (hif i).symm.trans (hinc i)
    ext x
    simp only [hf,mem_iUnion,mem_union]
    constructor
    · rintro ⟨i,hi | hi⟩
      · exact ⟨(i,false),hi⟩
      · exact ⟨(i,true),hi⟩
    · rintro ⟨⟨i,b⟩,hi⟩
      refine ⟨i,?_⟩
      cases b
      · exact Or.inl hi
      · exact Or.inr hi
  obtain ⟨r,hrc,hrQ,a2N,cQy,hcomp,f4L⟩ := f5B
    R Q O S W aoW hQ.isClosed hCR hCC hOi hSi hSC
  exact ⟨Q,B,H,sB,O,W,r,aoW,hQ,akn,hO,hCC,hinc,hBB,cW,hW,hcenter,
    hOi,hSi,hSC,hrc,hrQ,a2N,cQy,hcomp,f4L⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem j3.aamd
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X} {w : ℝ}
    (hR : j3 e R)
    (hw : 0 < w) (f : (V2 × ℝ) → X)
    (hf : e5 e f (D2 ×ˢ Icc (-w) w))
    (hinj : InjOn f (D2 ×ˢ Icc (-w) w))
    (lU : MapsTo f (D2 ×ˢ Icc (-w) w) R)
    (kZ : ∀ x ∈ D2 ×ˢ Icc (-w) w,
      f x ∈ frontier R ↔ x.1 ∈ Q2) :
    IsOpen ((Subtype.val : R → X) ⁻¹' (f '' (D2 ×ˢ Ioo (-w) w))) := by
  let C : Set (V2 × ℝ) := D2 ×ˢ Icc (-w) w
  let T : Set (V2 × ℝ) := D2 ×ˢ Ioo (-w) w
  let Z0 : Set (V2 × ℝ) := D2 ×ˢ ({-w, w} : Set ℝ)
  let B := f '' C
  let Z := f '' Z0
  have oT : -w < w := by linarith
  have hTC : T ⊆ C := fun _ hx => ⟨hx.1, hx.2.1.le, hx.2.2.le⟩
  have hZC : Z0 ⊆ C := by
    rintro x ⟨hx, ht⟩
    change x.2 = -w ∨ x.2 = w at ht
    rcases ht with ht | ht
    · refine ⟨hx, ?_⟩
      rw [ht]
      exact left_mem_Icc.mpr oT.le
    · refine ⟨hx, ?_⟩
      rw [ht]
      exact right_mem_Icc.mpr oT.le
  have hpair : c8 (V2 × ℝ) C
      ((Q2 ×ˢ Icc (-w) w) ∪ Z0) :=
    (arl (ι := Fin 2)).prod (aa2 oT)
  obtain ⟨ball⟩ := bUI hpair
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) :
      (V2 × ℝ) ≃L[ℝ] V3) hf subset_rfl hinj
  have aCk : frontier B = f '' ((Q2 ×ˢ Icc (-w) w) ∪ Z0) := ball.frontier_eq
  have bLL : closure (interior B) = B := ball.aJn
  have hZ : Qc Z :=
    ((isCompact_closedBall (0 : V2) 1).prod
      (isCompact_singleton.insert (-w))).image_of_continuousOn
      (hf.continuousOn.mono hZC)
  have cW : frontier B ⊆ frontier R ∪ Z := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := aCk.subset hy
    rcases hx with hx | hx
    · exact Or.inl ((kZ x ⟨sphere_subset_closedBall hx.1, hx.2⟩).mpr hx.1)
    · exact Or.inr (mem_image_of_mem f hx)
  have bL2 : f '' T = B \ Z := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨mem_image_of_mem f (hTC hx), ?_⟩
      rintro ⟨z, hz, hzx⟩
      have he : z = x := hinj (hZC hz) (hTC hx) hzx
      subst z
      have ht := hz.2
      change x.2 = -w ∨ x.2 = w at ht
      rcases ht with he | he
      · exact (ne_of_gt hx.2.1) he
      · exact (ne_of_lt hx.2.2) he
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      refine ⟨x, ⟨hx.1, ?_, ?_⟩, rfl⟩
      · by_contra h
        have he : x.2 = -w := le_antisymm (not_lt.mp h) hx.2.1
        exact hn (mem_image_of_mem f (show x ∈ Z0 from ⟨hx.1, Or.inl he⟩))
      · by_contra h
        have he : x.2 = w := le_antisymm hx.2.2 (not_lt.mp h)
        exact hn (mem_image_of_mem f (show x ∈ Z0 from ⟨hx.1, Or.inr he⟩))
  have hBR : B ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    exact lU hx
  have hopen := hR.gQI bLL hBR hZ.isClosed cW
  rwa [← bL2] at hopen
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem oG.qMn
    {X ι T : Type*} [Qk X]
    [Qb T] [CompactSpace T] [PreconnectedSpace T]
    {e : ι → Qa X V3} {R S U : Set X}
    (s : oG e S) (hR : Qc R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hU : IsOpen U) (hSU : S ⊆ U)
    (j : V2 × T → X) (hj : Qf (fun z : Disk × T => j (z.1,z.2)))
    (kZ : ∀ z ∈ Disk, ∀ t : T, j (z,t) ∈ S ↔ z ∈ Rim) :
    ∃ (t : Finset R) (N : SimplicialComplex ℝ (t → ℝ × V3))
      (C : (t → ℝ × V3) × ℝ → X) (K B : Set X),
      N.faces.Finite ∧ e5 e C (N.space ×ˢ I) ∧
      InjOn C (N.space ×ˢ I) ∧
      K = C '' (N.space ×ˢ J) ∧
      S = C '' (N.space ×ˢ ({1 / 2} : Set ℝ)) ∧
      B = C '' (N.space ×ˢ ({-(1 / 2)} : Set ℝ)) ∧
      Qc K ∧ j3 e K ∧ K ⊆ U ∩ interior R ∧
      Nonempty (oG e B) ∧ Disjoint B S ∧
      frontier K = B ∪ S ∧ K ∩ (j '' (Disk ×ˢ (univ : Set T))) = j '' (Rim ×ˢ (univ : Set T)) ∧
      ∃ (c : (t → ℝ × V3) × ℝ → X) (ε : ℝ) (positive : Bool),
        e5 e c (N.space ×ˢ I) ∧ InjOn c (N.space ×ˢ I) ∧
        0 < ε ∧ ε ≤ 1 / 4 ∧ IsConnected N.space ∧
        S = c '' (N.space ×ˢ ({0} : Set ℝ)) ∧
        MapsTo c (N.space ×ˢ Icc (-ε) ε) (U ∩ interior R) ∧
        IsOpen (c '' (N.space ×ˢ Ioo (-ε) ε)) ∧
        K = c '' (N.space ×ˢ (if positive then Icc (-ε) 0 else Icc 0 ε)) ∧
        interior K = c '' (N.space ×ˢ (if positive then Ioo (-ε) 0 else Ioo 0 ε)) ∧
        ∃ F : X → (t → ℝ × V3),
          (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
          InjOn F S ∧ N.space = F '' S := by
  let E₂ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hnorm (z : P2) : ‖E₂.symm z‖ = ‖z‖ := by
    change ‖![z.1,z.2]‖ = ‖z‖
    simp [Pi.norm_def,Fin.univ_succ,Prod.norm_def]
  have aSZ (z : P2) : E₂.symm z ∈ Disk ↔ z ∈ closedBall (0 : P2) 1 := by
    simp only [mem_closedBall,dist_zero_right,hnorm]
  have bgg (z : P2) : E₂.symm z ∈ Rim ↔ z ∈ sphere (0 : P2) 1 := by
    simp only [mem_sphere,dist_zero_right,hnorm]
  let p : P2 × T → X := fun z => j (E₂.symm z.1,z.2)
  have hpc : Qf (fun z : closedBall (0 : P2) 1 × T => p (z.1,z.2)) := by
    exact hj.comp (((E₂.symm.continuous.comp
      (continuous_subtype_val.comp continuous_fst)).subtype_mk
      (fun z => (aSZ z.1).mpr z.1.property)).prodMk continuous_snd)
  have a3J (z : P2) (hz : z ∈ closedBall (0 : P2) 1) (t : T) :
      p (z,t) ∈ S ↔ z ∈ sphere (0 : P2) 1 :=
    (kZ (E₂.symm z) ((aSZ z).mpr hz) t).trans (bgg z)
  have himage (A : Set P2) (B : Set V2)
      (hAB : ∀ z, E₂.symm z ∈ B ↔ z ∈ A) :
      p '' (A ×ˢ (univ : Set T)) = j '' (B ×ˢ (univ : Set T)) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      exact ⟨(E₂.symm z,t),⟨(hAB z).mpr hz,ht⟩,rfl⟩
    · rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      refine ⟨(E₂ z,t),⟨(hAB (E₂ z)).mp ?_,ht⟩,?_⟩
      · simpa only [E₂.symm_apply_apply] using hz
      · simp only [p,E₂.symm_apply_apply]
  have kL := himage (closedBall (0 : P2) 1) Disk aSZ
  have ahi := himage (sphere (0 : P2) 1) Rim bgg
  simpa only [kL,ahi] using
    s.aamX hR he hSR hU hSU p hpc a3J
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem qNW
    {X : Type*} [Qb X] [T2Space X] {D S : Set X}
    (hD : Qc D) (cW : frontier D = S) (hp : aPk V3 D S) :
    IsConnected (interior D) ∧ closure (interior D) = D := by
  obtain ⟨_, e, heb⟩ := hp
  have hiff (x : D) : (x : X) ∈ interior D ↔ (e x : V3) ∈ ball (0 : V3) 1 := by
    rw [← self_sdiff_frontier D, cW, mem_ball_zero_iff]
    change ((x : X) ∈ D ∧ (x : X) ∉ S) ↔ ‖(e x : V3)‖ < 1
    have hle := mem_closedBall_zero_iff.mp (e x).property
    simp only [x.property, true_and]
    rw [heb x, mem_sphere_zero_iff_norm]
    exact ⟨fun h => lt_of_le_of_ne hle h, fun h => ne_of_lt h⟩
  let q : interior D ≃ₜ ball (0 : V3) 1 :=
    e.aqz interior_subset ball_subset_closedBall hiff
  have hconn : IsConnected (interior D) := by
    let : ConnectedSpace (ball (0 : V3) 1) := isConnected_iff_connectedSpace.mp
      ((convex_ball (0 : V3) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩)
    let : ConnectedSpace (interior D) := q.connectedSpace_iff.mpr inferInstance
    exact isConnected_iff_connectedSpace.mpr inferInstance
  let I : Set (closedBall (0 : V3) 1) := Subtype.val ⁻¹' ball (0 : V3) 1
  have e0o : (Subtype.val : closedBall (0 : V3) 1 → V3) '' I = ball (0 : V3) 1 :=
    image_preimage_eq_of_subset (by
      intro x hx
      exact ⟨⟨x, ball_subset_closedBall hx⟩, rfl⟩)
  have e0p : closure I = univ := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, e0o,
      closure_ball (0 : V3) one_ne_zero]
    ext x
    simp only [mem_preimage, x.property, mem_univ]
  let g : closedBall (0 : V3) 1 → X := fun y => e.symm y
  have hg : Qf g := continuous_subtype_val.comp e.symm.continuous
  have hgI : g '' I = interior D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : (y : V3) ∈ ball (0 : V3) 1 := hy
      exact (hiff (e.symm y)).mpr (by simpa only [e.apply_symm_apply] using hy')
    · intro hx
      exact ⟨e ⟨x, interior_subset hx⟩, (hiff _).mp hx,
        congrArg Subtype.val (e.symm_apply_apply _)⟩
  refine ⟨hconn, Subset.antisymm (closure_minimal interior_subset hD.isClosed) ?_⟩
  intro x hx
  have him : x ∈ g '' closure I := by
    rw [e0p]
    exact ⟨e ⟨x, hx⟩, mem_univ _, congrArg Subtype.val (e.symm_apply_apply _)⟩
  rw [← hgI]
  exact image_closure_subset_closure_image hg him
private theorem qNY
    {X Y : Type*} [Qb X] [Qb Y] [T2Space Y]
    {D S : Set X} (hD : Qc D) (hpair : aPk V3 D S)
    {f : X → Y} (hf : Qf f) (hi : InjOn f D) :
    aPk V3 (f '' D) (f '' S) := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let q := Equiv.Set.imageOfInjOn f D hi
  have hq : Qf q := (hf.comp continuous_subtype_val).subtype_mk _
  let H : D ≃ₜ f '' D := hq.homeoOfEquivCompactToT2
  apply hpair.bnm (image_mono hpair.1) H.symm
  intro y
  have hy : f (H.symm y) = (y : Y) :=
    congrArg Subtype.val (H.apply_symm_apply y)
  constructor
  · rintro ⟨x, hx, hxy⟩
    have heq := hi (hpair.1 hx) (H.symm y).property (hxy.trans hy.symm)
    exact heq ▸ hx
  · intro hx
    exact ⟨H.symm y, hx, hy⟩
theorem oG.qNL
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L]
    {e : α → Qa (lY ι κ L) V3}
    {S : Set (lY ι κ L)}
    (s : oG e S)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (hSR : S ⊆ interior (p7 ι κ L)) :
    ∃ Q : Set (lY ι κ L), Qc Q ∧ frontier Q = S ∧
      aPk V3 Q S ∧ Q ⊆ interior (p7 ι κ L) ∧
      ∃ U : Set ((ι → ℝ) × (κ → ℝ)), IsOpen U ∧ IsConnected U ∧
        Qc (closure U) ∧ IsConnected (frontier U) ∧
        Q = (fun z : (ι → ℝ) × (κ → ℝ) =>
          (z.1, (QuotientAddGroup.mk z.2 : (κ → ℝ) ⧸ L.toAddSubgroup))) '' closure U ∧
        S = (fun z : (ι → ℝ) × (κ → ℝ) =>
          (z.1, (QuotientAddGroup.mk z.2 : (κ → ℝ) ⧸ L.toAddSubgroup))) '' frontier U := by
  classical
  let V := (ι → ℝ) × (κ → ℝ)
  let a : V ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq (by
    simpa only [V, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_fin] using hdim)
  let p : V →+ lY ι κ L :=
    (AddMonoidHom.id (ι → ℝ)).prodMap (QuotientAddGroup.mk' L.toAddSubgroup)
  have hp : IsLocalHomeomorph p :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap.id_prod.isLocalHomeomorph
  obtain ⟨l, hli, hl⟩ := s.iMS ι κ L
  have hpl (x : sphere (0 : V3) 1) :
      p (l x) = (s.parametrization x : lY ι κ L) := hl x
  let l' : C(sphere (0 : V3) 1, V3) := ⟨fun x => a (l x), a.continuous.comp l.continuous⟩
  have hl' (x : sphere (0 : V3) 1) :
      (p ∘ a.symm) (l' x) = (s.parametrization x : lY ι κ L) := by
    simpa only [Function.comp_apply, l', ContinuousMap.coe_mk, a.symm_apply_apply] using hpl x
  obtain ⟨hflat⟩ := s.mEr he.compatible (fun x _ => he.cover x)
    (hp.comp a.symm.toHomeomorph.isLocalHomeomorph) l' (a.injective.comp hli) hl'
  obtain ⟨D₀, hD₀, aJg, djI⟩ := qNZ _ ⟨hflat⟩
  obtain ⟨dRA, d2N⟩ :=
    qNW hD₀ aJg djI
  let U := a.symm '' interior D₀
  have hU : IsOpen U := a.symm.toHomeomorph.isOpenMap _ isOpen_interior
  have hUc : IsConnected U := dRA.image a.symm a.symm.continuous.continuousOn
  have hcl : closure U = a.symm '' D₀ := by
    change closure (a.symm.toHomeomorph '' interior D₀) = _
    rw [← a.symm.toHomeomorph.image_closure, d2N]
    rfl
  have hcompact : Qc (closure U) := hcl ▸ hD₀.image a.symm.continuous
  have hrange : a.symm '' range l' = range l := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, (a.symm_apply_apply _).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨a (l z), ⟨z,rfl⟩, a.symm_apply_apply _⟩
  have cW : frontier U = range l := by
    change frontier (a.symm.toHomeomorph '' interior D₀) = _
    rw [← a.symm.toHomeomorph.image_frontier]
    have hfi : frontier (interior D₀) = frontier D₀ := by
      rw [frontier, d2N, interior_interior, hD₀.isClosed.frontier_eq]
    rw [hfi, aJg]
    exact hrange
  have f54 : frontier (closure U) = range l := by
    rw [hcl]
    change frontier (a.symm.toHomeomorph '' D₀) = _
    rw [← a.symm.toHomeomorph.image_frontier, aJg]
    exact hrange
  have hpT : InjOn p (range l) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    exact congrArg l (s.parametrization.injective
      (Subtype.ext ((hpl x).symm.trans (hxy.trans (hpl y)))))
  have hTc : IsConnected (range l) := by
    let : ConnectedSpace (sphere (0 : V3) 1) :=
      isConnected_iff_connectedSpace.mp (isConnected_sphere (by simp) (0 : V3) zero_le_one)
    exact isConnected_range l.continuous
  have bMK : InjOn p (closure U) :=
    kcE p hU
      (hcompact.isBounded.subset subset_closure) hUc (cW ▸ hTc) (cW ▸ hpT)
  have himage : p '' range l = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      rw [hpl]
      exact (s.parametrization z).property
    · intro hx
      obtain ⟨z, hz⟩ := s.parametrization.surjective ⟨x,hx⟩
      exact ⟨l z, mem_range_self z, (hpl z).trans (congrArg Subtype.val hz)⟩
  have hpair : aPk V3 (closure U) (range l) := by
    rw [hcl, ← hrange]
    exact qNY hD₀ djI a.symm.continuous a.symm.injective.injOn
  refine ⟨p '' closure U, hcompact.image hp.continuous, ?_, ?_, ?_,
    U, hU, hUc, hcompact, cW ▸ hTc, rfl, ?_⟩
  · rw [mEv hp hcompact bMK, f54, himage]
  · rw [← himage]
    exact qNY hcompact hpair hp.continuous bMK
  · rintro _ ⟨x,hx,rfl⟩
    rw [p7, interior_prod_eq, interior_univ,
      interior_closedBall _ one_ne_zero]
    refine ⟨mem_ball_zero_iff.mpr ?_, mem_univ _⟩
    change ‖x.1‖ < 1
    rw [pi_norm_lt_iff zero_lt_one]
    intro i
    let : Nonempty ι := ⟨i⟩
    have dlR (y : V) (hy : y ∈ frontier U) : |y.1 i| < 1 := by
      have hyS : p y ∈ S := himage ▸ mem_image_of_mem p (cW ▸ hy)
      have hyR := hSR hyS
      rw [p7, interior_prod_eq, interior_univ,
        interior_closedBall _ one_ne_zero] at hyR
      have hnorm : ‖y.1‖ < 1 := mem_ball_zero_iff.mp hyR.1
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm y.1 i).trans_lt hnorm
    let A : V →ᵃ[ℝ] ℝ :=
      ((LinearMap.proj i).comp (LinearMap.fst ℝ (ι → ℝ) (κ → ℝ))).toAffineMap
    have hv : 0 < A.linear (Pi.single i 1, 0) := by simp [A]
    have j4 : x.1 i < 1 := dO.kcF hU
      (hcompact.isBounded.subset subset_closure) A _ hv
      (fun y hy => (abs_lt.mp (dlR y hy)).2) x hx
    have hnv : 0 < (-A).linear (-(Pi.single i 1, 0)) := by
      change 0 < -(A.linear (-((Pi.single i 1, 0) : V)))
      rw [map_neg, neg_neg]
      exact hv
    have hneg := dO.kcF hU
      (hcompact.isBounded.subset subset_closure) (-A) _ hnv
      (a := 1) (fun y hy => by
        change -y.1 i < 1
        linarith [(abs_lt.mp (dlR y hy)).1]) x hx
    change -x.1 i < 1 at hneg
    rw [Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith, j4⟩
  · change S = p '' frontier U
    rw [cW, himage]
theorem oG.aare
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L]
    {e : α → Qa (lY ι κ L) V3}
    {S : Set (lY ι κ L)}
    (s : oG e S)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (hSR : S ⊆ interior (p7 ι κ L)) :
    ∃ Q : Set (lY ι κ L), Qc Q ∧ frontier Q = S ∧
      aPk V3 Q S ∧ Q ⊆ interior (p7 ι κ L) := by
  obtain ⟨Q,hQ,cW,hpair,lU,_⟩ := s.qNL L he hdim hSR
  exact ⟨Q,hQ,cW,hpair,lU⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem aaPI
    {X ι : Type*} [Qb X] [T2Space X] [Nonempty X]
    (e : ι → Qa X V3)
    {R S M : Set X} (he : j3 e R) (hS : Qc S) (hSne : S.Nonempty)
    (hlocal : ∀ x ∈ S, ∃ T : Qa X V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ M ↔ ell (T y) = 0 ∧ psi (T y) = 0)) :
    ∃ (s : Finset S) (F : X → (s → ℝ × V3))
      (K B : SimplicialComplex ℝ (s → ℝ × V3)) (g : (s → ℝ × V3) → X),
      Qf F ∧ InjOn F S ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧ B ≤ K ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ B.vertices) → t ∈ B.faces) ∧
      K.space = F '' S ∧ B.space = F '' (S ∩ M) ∧
      e5 e g K.space ∧ InjOn g K.space ∧
      (∀ z ∈ K.space, F (g z) = z) ∧ g '' K.space = S ∧
      (∀ t ∈ K.faces, ∃ q ∈ K.faces, q.card = 3 ∧ t ⊆ q) ∧
      (∀ t ∈ K.faces, t.card = 2 →
        {q : Finset (s → ℝ × V3) | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard =
          if t ∈ B.faces then 1 else 2) ∧
      (∀ v ∈ K.vertices, IsConnected (K.link v).space) ∧
      asa B.space := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨s, F, N, A, G, hN, mLI, _, hA, hFc, hF, hG, r8⟩ :=
    OpenPartialHomeomorph.dgH
      e he.compatible he.cover hS isOpen_univ (subset_univ _)
  have hSN : S ⊆ N := mLI.trans interior_subset
  have hFN : InjOn F N := by
    intro x hx y hy hxy
    have hGG : G ⟨x, hx⟩ = G ⟨y, hy⟩ := by
      apply Subtype.ext
      rw [hG, hG]
      exact hxy
    exact congrArg Subtype.val (G.injective hGG)
  have hAs : A.space = F '' N := by
    ext z
    constructor
    · intro hz
      exact ⟨G.symm ⟨z, hz⟩, (G.symm ⟨z, hz⟩).property,
        (hG (G.symm ⟨z, hz⟩)).symm.trans
          (congrArg Subtype.val (G.apply_symm_apply ⟨z, hz⟩))⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hG ⟨x, hx⟩]
      exact (G ⟨x, hx⟩).property
  have abp : ∀ x ∈ S,
      ∃ (T : Qa X V3) (V : Set X)
        (cuts marks : Finset (V3 →ᵃ[ℝ] ℝ)),
        IsOpen V ∧ x ∈ V ∧ V ⊆ T.source ∧
        (∀ i, (e i).symm.trans T ∈ jz V3) ∧
        (∀ y ∈ V, y ∈ S ↔ ∀ a ∈ cuts, a (T y) ≤ 0) ∧
        ∀ y ∈ V, y ∈ M ↔ ∀ a ∈ marks, a (T y) ≤ 0 := by
    intro x hx
    obtain ⟨T, hxT, lV, ayi⟩ := hlocal x hx
    rcases ayi with ⟨ell, _, _, adH, hdis⟩ |
      ⟨ell, psi, _, _, _, _, _, kF, hmark⟩
    · refine ⟨T, T.source, {ell.toAffineMap, -ell.toAffineMap},
        {AffineMap.const ℝ V3 (1 : ℝ)}, T.open_source, hxT, Subset.rfl, lV, ?_, ?_⟩
      · intro y hy
        rw [adH y hy]
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        change ell (T y) = 0 ↔ ell (T y) ≤ 0 ∧ -ell (T y) ≤ 0
        rw [neg_nonpos]
        exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
      · intro y hy
        have hyM : y ∉ M := fun h => disjoint_left.mp hdis hy h
        simp [hyM]
    · refine ⟨T, T.source, {ell.toAffineMap, -ell.toAffineMap, -psi.toAffineMap},
        {ell.toAffineMap, -ell.toAffineMap, psi.toAffineMap, -psi.toAffineMap},
        T.open_source, hxT, Subset.rfl, lV, ?_, ?_⟩
      · intro y hy
        rw [kF y hy]
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        change (ell (T y) = 0 ∧ 0 ≤ psi (T y)) ↔
          ell (T y) ≤ 0 ∧ -ell (T y) ≤ 0 ∧ -psi (T y) ≤ 0
        simp only [neg_nonpos]
        exact ⟨fun h => ⟨h.1.le, h.1.ge, h.2⟩,
          fun h => ⟨le_antisymm h.1 h.2.1, h.2.2⟩⟩
      · intro y hy
        rw [hmark y hy]
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        change (ell (T y) = 0 ∧ psi (T y) = 0) ↔
          ell (T y) ≤ 0 ∧ -ell (T y) ≤ 0 ∧ psi (T y) ≤ 0 ∧ -psi (T y) ≤ 0
        simp only [neg_nonpos]
        exact ⟨fun h => ⟨h.1.le, h.1.ge, h.2.le, h.2.ge⟩,
          fun h => ⟨le_antisymm h.1 h.2.1, le_antisymm h.2.2.1 h.2.2.2⟩⟩
  obtain ⟨P, Q, hP, hQ, hPs, hQs⟩ :=
    acr.mLJ e he.cover hF hS
      (hFN.mono hSN) abp
  have hPA : P.space ⊆ A.space := by
    rw [hPs, hAs]
    exact image_mono hSN
  have hQP : Q.space ⊆ P.space := by rw [hQs, hPs]; exact image_mono inter_subset_left
  obtain ⟨x, hxS⟩ := hSne
  let xN : N := ⟨x, hSN hxS⟩
  obtain ⟨g0, hgc, hg0, abw⟩ :=
    c4w e A hA G F (Subset.refl N) xN hG r8
  let g : (s → ℝ × V3) → X := fun z => g0 z
  have hFg (z : s → ℝ × V3) (hz : z ∈ A.space) : F (g z) = z := by
    change F (g0 z) = z
    rw [hg0 ⟨z, hz⟩, ← hG (G.symm ⟨z, hz⟩), G.apply_symm_apply]
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let HS : S ≃ₜ P.space :=
    (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn F S (hFN.mono hSN))
      ((hFc.comp continuous_subtype_val).subtype_mk _)).trans (Homeomorph.setCongr hPs.symm)
  have hHS (x : S) : (HS x : s → ℝ × V3) = F x := rfl
  have dIr (z : P.space) : (HS.symm z : X) = g z := by
    apply hFN (hSN (HS.symm z).property) (g0 z).property
    have hval : F (HS.symm z) = (z : s → ℝ × V3) :=
      (hHS (HS.symm z)).symm.trans (congrArg Subtype.val (HS.apply_symm_apply z))
    exact hval.trans (hFg z (hPA z.property)).symm
  have hgP : e5 e g P.space := abw.restrict_finite P hP hPA
  have hQM (z : s → ℝ × V3) (hz : z ∈ P.space) : g z ∈ M ↔ z ∈ Q.space := by
    rw [hQs]
    have hgS : g z ∈ S := by rw [← dIr ⟨z, hz⟩]; exact (HS.symm ⟨z, hz⟩).property
    constructor
    · intro hzM
      exact ⟨g z, ⟨hgS, hzM⟩, hFg z (hPA hz)⟩
    · rintro ⟨x, hx, hFx⟩
      have hxg := hFN (hSN hx.1) (g0 z).property (hFx.trans (hFg z (hPA hz)).symm)
      change (g0 z : X) ∈ M
      exact hxg ▸ hx.2
  obtain ⟨K, B, hK, hKP, hBK, hBs, kL, hpure, aKZ, abz, bYG⟩ :=
    qSI
      e P Q hP hQ hQP HS.symm g dIr hgP hQM hlocal
  have hKsub : K.space ⊆ A.space := hKP.aaN.subset.trans hPA
  refine ⟨s, F, K, B, g, hFc, hFN.mono hSN, hF, hK, hBK, kL,
    hKP.aaN.trans hPs, hBs.trans hQs,
    abw.restrict_finite K hK hKsub, ?_, fun z hz => hFg z (hKsub hz), ?_, ?_,
    aKZ, abz, bYG⟩
  · intro z hz w hw hzw
    exact (hFg z (hKsub hz)).symm.trans ((congrArg F hzw).trans (hFg w (hKsub hw)))
  · apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      rw [← dIr ⟨z, hKP.aaN ▸ hz⟩]
      exact (HS.symm ⟨z, hKP.aaN ▸ hz⟩).property
    · intro x hx
      refine ⟨HS ⟨x, hx⟩, hKP.aaN.symm ▸ (HS ⟨x, hx⟩).property, ?_⟩
      have h := dIr (HS ⟨x, hx⟩)
      simpa only [HS.symm_apply_apply] using h.symm
  · intro t ht
    obtain ⟨q, hq, htq, hqc⟩ := hpure t ht
    exact ⟨q, hq, hqc, htq⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem aaPB
    {X : Type*} [Qb X] {S : Set X}
    (D : C(unitInterval × X, X)) (hzero : ∀ x, D (0, x) = x)
    (hpres : ∀ t, MapsTo (fun x => D (t, x)) S S)
    (f7z : ∀ t, MapsTo (fun x => D (t, x)) (interior S) (interior S))
    (j6 : MapsTo (fun x => D (1, x)) S (interior S)) :
    Nonempty (ContinuousMap.HomotopyEquiv S (interior S)) := by
  let r : C(S, interior S) :=
    ⟨fun x => ⟨D (1, x), j6 x.property⟩,
      (D.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  let inc : C(interior S, S) :=
    ⟨Set.inclusion interior_subset, continuous_inclusion _⟩
  let H : (ContinuousMap.id S).Homotopy (inc.comp r) := {
    toFun := fun z => ⟨D (z.1, z.2), hpres z.1 z.2.property⟩
    continuous_toFun := (D.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (hzero x)
    map_one_left := fun _ => rfl }
  let H' : (ContinuousMap.id (interior S)).Homotopy (r.comp inc) := {
    toFun := fun z => ⟨D (z.1, z.2), f7z z.1 z.2.property⟩
    continuous_toFun := (D.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (hzero x)
    map_one_left := fun _ => rfl }
  exact ⟨{
    toFun := r
    invFun := inc
    left_inv := ⟨H.symm⟩
    right_inv := ⟨H'.symm⟩ }⟩
theorem aaPC
    {X : Type*} [Qk X] {S O : Set X}
    (hS : IsClosed S) (hO : IsClosed O) (hcover : S ∪ O = univ)
    (hcompact : Qc (S ∩ O)) (hne : (S ∩ O).Nonempty)
    (hlocal : ∀ x : ↥(S ∩ O),
      ∃ T : Qa X (ℝ × ℝ), (x : X) ∈ T.source ∧
        (∀ y ∈ T.source, y ∈ S ↔ 0 ≤ (T y).2) ∧
        ∀ y ∈ T.source, y ∈ O ↔ (T y).2 ≤ 0) :
    Nonempty (ContinuousMap.HomotopyEquiv S (interior S)) := by
  obtain ⟨cW, abZ, U, hU, _, H, hbase, hpos, hneg, _⟩ :=
    acr.mLH
      hS hO hcover hcompact hne hlocal
  have cev : ∀ z, (H z : X) ∈ (interior S)ᶜ ↔ (z.2 : ℝ) ≤ 0 := by
    simpa only [abZ] using hneg
  obtain ⟨D, hzero, hpres, f7z, j6⟩ :=
    acr.qV7 hS
      (cW.symm ▸ hcompact) hU H hbase hpos cev
  exact aaPB D hzero hpres f7z j6
theorem aaPD
    {X : Type*} [Qk X] {S O : Set X}
    (hS : IsClosed S) (hO : IsClosed O) (hcover : S ∪ O = univ)
    (hcompact : Qc (S ∩ O)) (hne : (S ∩ O).Nonempty)
    (hlocal : ∀ x : ↥(S ∩ O),
      ∃ T : Qa X (ℝ × ℝ), (x : X) ∈ T.source ∧
        (∀ y ∈ T.source, y ∈ S ↔ 0 ≤ (T y).2) ∧
        ∀ y ∈ T.source, y ∈ O ↔ (T y).2 ≤ 0)
    (hsc : Qh (interior S)) : Qh S := by
  obtain ⟨H⟩ := aaPC
    hS hO hcover hcompact hne hlocal
  let : SimplyConnectedSpace (interior S) := hsc
  exact H.simplyConnectedSpace
theorem aaEV
    {X : Type*} [Qk X] {U : Set X}
    (hU : IsOpen U) (hcompact : Qc (frontier U))
    (hne : (frontier U).Nonempty)
    (cW : frontier (closure U) = frontier U)
    (hlocal : ∀ x : ↥(frontier U),
      ∃ T : Qa X (ℝ × ℝ), (x : X) ∈ T.source ∧
        (∀ y ∈ T.source, y ∈ closure U ↔ 0 ≤ (T y).2) ∧
        ∀ y ∈ T.source, y ∈ Uᶜ ↔ (T y).2 ≤ 0)
    (hsc : Qh U) : Qh (closure U) := by
  have hint : interior (closure U) = U := by
    rw [← self_sdiff_frontier, cW, closure_sdiff_frontier, hU.interior_eq]
  have lW : closure U ∩ Uᶜ = frontier U := by
    rw [hU.frontier_eq]
    rfl
  have hcover : closure U ∪ Uᶜ = univ := by
    exact eq_univ_of_subset (union_subset_union_left _ subset_closure)
      (union_compl_self U)
  apply aaPD
    isClosed_closure hU.isClosed_compl hcover (lW.symm ▸ hcompact)
    (lW.symm ▸ hne) ?_ (hint.symm ▸ hsc)
  intro x
  exact hlocal ⟨x, lW.subset x.property⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem aaBL
    {κ : Type*} [Finite κ] (T : κ → Set V3)
    (h : ∀i,asa (T i))
    (hdis : Pairwise fun i j => Disjoint (T i) (T j)) :
    asa (⋃i,T i) := by
  classical
  choose m n L hL hcover hpair using h
  let A := (i : κ) × Fin (m i)
  refine egz
    (fun x : A => n x.1 x.2) (fun x : A => L x.1 x.2) (fun x => hL x.1 x.2) ?_ ?_
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp ((hcover i).subset hi)
      exact mem_iUnion.mpr ⟨⟨i,a⟩,ha⟩
    · intro hx
      obtain ⟨⟨i,a⟩,ha⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,(hcover i).symm.subset (mem_iUnion.mpr ⟨a,ha⟩)⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ hne
    by_cases hij : i=j
    · subst j
      exact hpair i (fun hab => hne (by change a=b at hab; exact congrArg (fun z => (⟨i,z⟩ : A)) hab))
    · exact (hdis hij).mono
        (by intro x hx; rw [hcover]; exact mem_iUnion.mpr ⟨a,hx⟩)
        (by intro x hx; rw [hcover]; exact mem_iUnion.mpr ⟨b,hx⟩)
theorem aaBM
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (s : ∀i,oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (Q : Qa X V3)
    (hQ : ∀i,(e i).symm.trans Q∈jz V3)
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJQ : J.space⊆Q.target)
    (A : V3 →ᵃ[ℝ] ℝ) {a b : ℝ} (hab : a<b)
    (sW : ∀x∈Q '' ((⋃i,S i)∩Q.source)∩J.space,A x∈Ioo a b → x∈interior J.space) :
    ∃t∈Ioo a b,
      (∀i,asa ((Q '' (S i∩Q.source)∩J.space)∩{x | A x=t})) ∧
      asa ((Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | A x=t}) ∧
      ∀w∈(Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | A x=t},
        ∀O : Set V3,IsOpen O → w∈O →
          ∃B : Qa V3 P3,
            w∈B.source ∧ B.source⊆O∩interior J.space ∧ B w=0 ∧
            k7 B B.source ∧ k7 B.symm B.target ∧
            (∀x∈B.source,Q.symm x∈⋃i,S i ↔ (B x).2=0) ∧
            ∀x∈B.source,A x-t=(B x).1.1 := by
  classical
  choose P hP hPs hbound hlocal using fun i => (s i).dHM Q hQ J hJ hJQ
  have aeu : (⋃i,(P i).vertices).Finite := finite_iUnion fun i =>
    (P i).asy (hP i)
  obtain ⟨t,ht,lrS⟩ := (Ioo_infinite hab).exists_notMem_finite (aeu.image A)
  have hreg (i : κ) : ∀v∈(P i).vertices,A v≠t :=
    fun v hv h => lrS ⟨v,mem_iUnion.mpr ⟨i,hv⟩,h⟩
  let T : κ → Set V3 := fun i => (Q '' (S i∩Q.source)∩J.space)∩{x | A x=t}
  have hTi (i : κ) : T i⊆(Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | A x=t} :=
    inter_subset_inter_left _ (inter_subset_inter_left _ (image_mono
      (inter_subset_inter_left _ (subset_iUnion S i))))
  have hT (i : κ) : asa (T i) := by
    have hh := (s i).aaBF Q hQ J (P i) hJ hJQ (hP i)
      (hPs i) (hbound i) A t (hreg i) (fun x hx =>
        sW x (hTi i ⟨(hPs i).subset hx.1,hx.2⟩).1 (hx.2 ▸ ht))
    simpa only [hPs] using hh
  have e0e : Pairwise fun i j => Disjoint (T i) (T j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨⟨⟨y,hy,hyx⟩,_⟩,_⟩ ⟨⟨⟨z,hz,hzx⟩,_⟩,_⟩
    have heq := Q.injOn hy.2 hz.2 (hyx.trans hzx.symm)
    exact disjoint_left.mp (hdis hij) hy.1 (heq.symm ▸ hz.1)
  have gR0 : ((Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | A x=t})=⋃i,T i := by
    ext x
    constructor
    · rintro ⟨⟨⟨y,⟨hy,hyQ⟩,hyx⟩,hxJ⟩,hxt⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨i,⟨⟨y,⟨hi,hyQ⟩,hyx⟩,hxJ⟩,hxt⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hTi i hi
  refine ⟨t,ht,hT,gR0.symm ▸ aaBL T hT e0e,?_⟩
  intro w hw O hO hwO
  obtain ⟨i,hwi⟩ := mem_iUnion.mp (gR0.subset hw)
  have hwJ : w∈interior J.space := sW w hw.1 (hw.2 ▸ ht)
  have hwQ := hJQ (interior_subset hwJ)
  have hwS : Q.symm w∈S i := by
    obtain ⟨y,hy,hyw⟩ := hwi.1.1
    rw [←hyw,Q.left_inv hy.2]
    exact hy.1
  let others := ⋃j : {j : κ // j≠i},S j.val
  have iNU : IsClosed others := isClosed_iUnion_of_finite fun j => (s j.val).isCompact.isClosed
  have aaBN : Q.symm w∉others := by
    intro hh
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    exact disjoint_left.mp (hdis (Ne.symm j.property)) hwS hj
  let V := O∩(Q.target∩Q.symm ⁻¹' othersᶜ)
  have hV : IsOpen V := hO.inter (Q.symm.isOpen_inter_preimage iNU.isOpen_compl)
  let aaBO : V3 →ᵃ[ℝ] ℝ := A-AffineMap.const ℝ V3 t
  obtain ⟨B,hwB,hBV,hBw,hB,hBi,hBS,hBA⟩ :=
    (s i).aaBP Q hQ J (P i) hJ hJQ (hP i) (hPs i)
      aaBO (fun v hv hz => hreg i v hv (sub_eq_zero.mp hz))
      ((hPs i).symm.subset hwi.1) hwJ (sub_eq_zero.mpr hw.2) hV ⟨hwO,hwQ,aaBN⟩
  refine ⟨B,hwB,fun x hx => ⟨(hBV hx).1.1,(hBV hx).2⟩,hBw,hB,hBi,?_,hBA⟩
  intro x hx
  have hmem : Q.symm x∈⋃i,S i ↔ Q.symm x∈S i := by
    constructor
    · intro hh
      obtain ⟨j,hj⟩ := mem_iUnion.mp hh
      by_cases hji : j=i
      · exact hji ▸ hj
      · exact ((hBV hx).1.2.2 (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)).elim
    · exact fun hh => mem_iUnion.mpr ⟨i,hh⟩
  exact hmem.trans (hBS x hx)
theorem aaBQ
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (s : ∀i,oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (Q : Qa X V3)
    (J : SimplicialComplex ℝ V3) (hJQ : J.space⊆Q.target)
    (bze : Convex ℝ J.space) (H : V3 ≃ᴬ[ℝ] P3) (t : ℝ)
    (hpres : asa
      ((Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | (H x).2=t}))
    (lU : ((Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | (H x).2=t})⊆interior J.space)
    (mD : ∀w∈(Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | (H x).2=t},
      ∀O : Set V3,IsOpen O → w∈O →
        ∃B : Qa V3 P3,
          w∈B.source ∧ B.source⊆O∩interior J.space ∧ B w=0 ∧
          k7 B B.source ∧ k7 B.symm B.target ∧
          (∀x∈B.source,Q.symm x∈⋃i,S i ↔ (B x).2=0) ∧
          ∀x∈B.source,(H x).2-t=(B x).1.1)
    (hne : ((Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | (H x).2=t}).Nonempty) :
        ∃(i : κ) (n : ℕ) (L : Polygon V3 (n+3)) (D U : Set V3),
          Function.Injective L ∧ L.vH ∧
          c8 (ℝ × ℝ) D (L.boundary ℝ) ∧
          D⊆interior J.space∩{x | (H x).2=t} ∧
          D∩Q '' ((⋃i,S i)∩Q.source)=L.boundary ℝ ∧
          D∩Q '' (S i∩Q.source)=L.boundary ℝ ∧
          Qc (((Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | (H x).2=t})\L.boundary ℝ) ∧
          IsOpen U ∧ D⊆U ∧ U⊆interior J.space ∧
          (∀j,j≠i → Disjoint (Q.symm '' U) (S j)) ∧
          (∀x∈U,x∈L.boundary ℝ ↔ Q.symm x∈S i ∧ (H x).2=t) ∧
          ∀w∈L.boundary ℝ,∀O : Set V3,IsOpen O → w∈O →
            ∃B : Qa V3 P3,
              w∈B.source ∧ B.source⊆O∩interior J.space ∧ B w=0 ∧
              k7 B B.source ∧ k7 B.symm B.target ∧
              (∀x∈B.source,Q.symm x∈S i ↔ (B x).2=0) ∧
              ∀x∈B.source,(H x).2-t=(B x).1.1 := by
  classical
  let F : (ℝ × ℝ) →ᴬ[ℝ] V3 := H.symm.toContinuousAffineMap.comp
    ((ContinuousAffineMap.id ℝ (ℝ × ℝ)).prod (ContinuousAffineMap.const ℝ (ℝ × ℝ) t))
  let G : V3 →ᴬ[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap.comp H.toContinuousAffineMap
  have hF (z : ℝ × ℝ) : F z=H.symm (z,t) := rfl
  have hG (x : V3) : G x=(H x).1 := rfl
  have hleft : Function.LeftInverse G F := by intro z; rw [hG,hF,H.apply_symm_apply]
  have hright : LeftInvOn F G {x | (H x).2=t} := by
    intro x hx
    rw [hF,hG,←hx]
    exact H.symm_apply_apply x
  have adH : MapsTo F univ {x | (H x).2=t} := by
    intro z _
    change (H (F z)).2=t
    rw [hF,H.apply_symm_apply]
  obtain ⟨n,L,D,hLi,hL,hD,aBz,kS,awd⟩ :=
    aaBG hpres bze
      lU F G hleft hright adH hne
  have hDQ : D⊆Q.target := (fun x hx => hJQ (interior_subset (aBz hx).1))
  have hrQ : L.boundary ℝ⊆Q.target := hD.1.trans hDQ
  have aar (x : V3) (hx : x∈Q.target) :
      Q.symm x∈⋃i,S i ↔ x∈Q '' ((⋃i,S i)∩Q.source) := by
    constructor
    · exact fun h => ⟨Q.symm x,⟨h,Q.map_target hx⟩,Q.right_inv hx⟩
    · rintro ⟨y,hy,hyx⟩
      rw [←hyx,Q.left_inv hy.2]
      exact hy.1
  have hD2 := hD.blH (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  have hconn := hD2.mDt.image Q.symm (Q.continuousOn_symm.mono hrQ)
  obtain ⟨i,hri,_⟩ := qPu S s hdis
    hconn.nonempty hconn.isPreconnected (by
      rintro _ ⟨x,hx,rfl⟩
      exact (aar x (hrQ hx)).mpr (kS.symm.subset hx).2)
  have bb2 : D∩Q '' (S i∩Q.source)=L.boundary ℝ := by
    apply Subset.antisymm
    · exact fun x hx => kS.subset ⟨hx.1,
        image_mono (inter_subset_inter_left _ (subset_iUnion S i)) hx.2⟩
    · intro x hx
      exact ⟨hD.1 hx,Q.symm x,⟨hri ⟨x,hx,rfl⟩,Q.map_target (hrQ hx)⟩,Q.right_inv (hrQ hx)⟩
  let others := ⋃j : {j : κ // j≠i},S j.val
  have iNU : IsClosed others := isClosed_iUnion_of_finite fun j => (s j.val).isCompact.isClosed
  have fsR (x : V3) (hx : x∈D) : Q.symm x∉others := by
    intro hh
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    have hxl : x∈L.boundary ℝ := kS.subset ⟨hx,
      (aar x (hDQ hx)).mp (mem_iUnion.mpr ⟨j.val,hj⟩)⟩
    exact disjoint_left.mp (hdis (Ne.symm j.property)) (hri ⟨x,hxl,rfl⟩) hj
  let rest := ((Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | (H x).2=t})\L.boundary ℝ
  let U := (interior J.space\rest)∩(Q.target∩Q.symm ⁻¹' othersᶜ)
  have hU : IsOpen U := (isOpen_interior.sdiff awd.isClosed).inter
    (Q.symm.isOpen_inter_preimage iNU.isOpen_compl)
  have hDU : D⊆U := fun x hx =>
    ⟨⟨(aBz hx).1,fun hc => hc.2 (kS.subset ⟨hx,hc.1.1.1⟩)⟩,hDQ hx,fsR x hx⟩
  have hUJ : U⊆interior J.space := fun x hx => hx.1.1
  refine ⟨i,n,L,D,U,hLi,hL,hD,aBz,kS,bb2,awd,hU,hDU,hUJ,?_,?_,?_⟩
  · intro j hji
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hxj
    exact hx.2.2 (mem_iUnion.mpr ⟨⟨j,hji⟩,hxj⟩)
  · intro x hx
    constructor
    · intro h
      exact ⟨hri ⟨x,h,rfl⟩,(aBz (hD.1 h)).2⟩
    · intro h
      by_contra hn
      exact hx.1.2 ⟨⟨⟨(aar x hx.2.1).mp (mem_iUnion.mpr ⟨i,h.1⟩),
        interior_subset hx.1.1⟩,h.2⟩,hn⟩
  · intro w hw O hO hwO
    have aaBR : w∈(Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | (H x).2=t} :=
      ⟨⟨(kS.symm.subset hw).2,interior_subset (aBz (hD.1 hw)).1⟩,(aBz (hD.1 hw)).2⟩
    obtain ⟨B,hwB,hBO,hBw,hB,hBi,hBS,hBA⟩ := mD w aaBR (O∩U)
      (hO.inter hU) ⟨hwO,hDU (hD.1 hw)⟩
    refine ⟨B,hwB,fun x hx => ⟨(hBO hx).1.1,(hBO hx).2⟩,hBw,hB,hBi,?_,hBA⟩
    intro x hx
    have hmem : Q.symm x∈S i ↔ Q.symm x∈⋃j,S j := by
      constructor
      · exact fun hh => mem_iUnion.mpr ⟨i,hh⟩
      · intro hh
        obtain ⟨j,hj⟩ := mem_iUnion.mp hh
        by_cases hji : j=i
        · exact hji ▸ hj
        · exact ((hBO hx).1.2.2.2 (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)).elim
    exact hmem.trans (hBS x hx)
end PoincareMT.aY
end
section
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem adW.kej
    {X α A : Type*} [Qb X] [T2Space X]
    [Qd A] [Qe ℝ A] [FiniteDimensional ℝ A]
    {e : α → Qa X V3} {R B U S T : Set X}
    (he : j3 e R) (hR : Qc R)
    (b : adW e B S) (u : adW e U T)
    (hBR : B ⊆ R) (hUR : U ⊆ R)
    {d q : Set A} (hd : c8 P2 d q)
    (p : A → X) (hp : e5 e p d) (hpi : InjOn p d)
    (hdS : p '' d ⊆ S) (hdT : p '' d ⊆ T)
    (bYQ : (S \ p '' d).Nonempty) (bpp : (T \ p '' d).Nonempty)
    (hBU : B ∩ U = p '' d) :
    Nonempty (adW e (B ∪ U)
      ((S \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q)))) := by
  classical
  have hSne := bYQ
  obtain ⟨x,hxS,_⟩ := hSne
  obtain ⟨M⟩ := he.keu hR ⟨x,hBR (b.aoY hxS)⟩
  let F := M.coordinates
  let g : (M.vertices → ℝ × V3) → X := fun z => M.inverse z
  have hSR : S ⊆ R := b.aoY.trans hBR
  have hTR : T ⊆ R := u.aoY.trans hUR
  have hdR : p '' d ⊆ R := hdS.trans hSR
  have hqR : p '' q ⊆ R := (image_mono hd.1).trans hdR
  let v : V3 ≃L[ℝ] P3 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hb := (b.e0b hBR F M.c4K M.cwB).blH v
  have hu := (u.e0b hUR F M.c4K M.cwB).blH v
  have hd' := iMg hd hp subset_rfl hpi
    (fun z hz => hdR (mem_image_of_mem p hz)) M.c4K M.cwB
  have hout {Z : Set X} (hZR : Z ⊆ R) (hout : (Z \ p '' d).Nonempty) :
      (F '' Z \ F '' (p '' d)).Nonempty := by
    obtain ⟨z,hz,hzd⟩ := hout
    refine ⟨F z,mem_image_of_mem F hz,?_⟩
    rintro ⟨y,hy,hyz⟩
    exact hzd (M.cwB (hdR hy) (hZR hz) hyz ▸ hy)
  have nZ : F '' B ∩ F '' U = F '' (p '' d) := by
    apply Subset.antisymm
    · rintro z ⟨⟨x,hx,rfl⟩,y,hy,hxy⟩
      have h := M.cwB (hUR hy) (hBR hx) hxy
      exact mem_image_of_mem F (hBU.subset ⟨hx,h ▸ hy⟩)
    · intro z hz
      exact ⟨image_mono (hBU.symm.subset.trans inter_subset_left) hz,
        image_mono (hBU.symm.subset.trans inter_subset_right) hz⟩
  have hball := hb.f7j hu hd' (image_mono hdS) (image_mono hdT)
    (hout hSR bYQ) (hout hTR bpp) nZ
  have hdiff {Z W : Set X} (hZR : Z ⊆ R) (hWR : W ⊆ R) :
      F '' (Z \ W) = F '' Z \ F '' W := by
    ext z
    constructor
    · rintro ⟨x,⟨hx,hxn⟩,rfl⟩
      refine ⟨mem_image_of_mem F hx,?_⟩
      rintro ⟨y,hy,hyx⟩
      exact hxn (M.cwB (hWR hy) (hZR hx) hyx ▸ hy)
    · rintro ⟨⟨x,hx,rfl⟩,hxn⟩
      exact ⟨x,⟨hx,fun h => hxn (mem_image_of_mem F h)⟩,rfl⟩
  have fq :
      (F '' S \ (F '' (p '' d) \ F '' (p '' q))) ∪
        (F '' T \ (F '' (p '' d) \ F '' (p '' q))) =
      F '' ((S \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q))) := by
    rw [image_union,hdiff hSR (sdiff_subset.trans hdR),
      hdiff hTR (sdiff_subset.trans hdR),hdiff hdR hqR]
  rw [fq,←image_union] at hball
  have hsub : F '' (B ∪ U) ⊆ M.complex.space := by
    rintro _ ⟨x,hx,rfl⟩
    exact M.gSb ((union_subset hBR hUR) hx)
  have hgi : InjOn g M.complex.space := by
    intro x hx y hy hxy
    have hh : M.homeomorph.symm ⟨x,hx⟩ = M.homeomorph.symm ⟨y,hy⟩ :=
      Subtype.ext ((M.inverse_eq ⟨x,hx⟩).symm.trans (hxy.trans (M.inverse_eq ⟨y,hy⟩)))
    exact congrArg Subtype.val (M.homeomorph.symm.injective hh)
  have himage {Z : Set X} (hZR : Z ⊆ R) : g '' (F '' Z) = Z := by
    rw [image_image]
    simpa only [image_id'] using image_congr (fun x hx => M.iOE x (hZR hx))
  obtain ⟨joined⟩ := bUI hball v.symm M.iOD hsub hgi
  rw [himage (union_subset hBR hUR),
    himage (union_subset (sdiff_subset.trans hSR) (sdiff_subset.trans hTR))] at joined
  exact ⟨joined⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "Square" => Set.prod (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)
local notation "Box" => Set.prod Square (Icc (-1 : ℝ) 1)
local notation "Minus" => Set.prod Square (Icc (-1 : ℝ) 0)
local notation "Plus" => Set.prod Square (Icc (0 : ℝ) 1)
local notation "Base" => Set.prod Square ({0} : Set ℝ)
theorem aaC3
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {d r : Set C3} (hd : c8 C3 d r)
    {f : C3 → X} (hf : e5 e f d) (hfi : InjOn f d)
    (A : V3 ≃L[ℝ] C3) :
    ∃ Q : Qa X V3,
      Q.source = f '' interior d ∧ Q.target = A ⁻¹' interior d ∧
      (∀ z,Q.symm z = f (A z)) ∧
      (∀ z ∈ interior d,Q (f z) = A.symm z) ∧
      ∀ i,(e i).symm.trans Q ∈ jz V3 := by
  classical
  obtain ⟨b⟩ := bUI hd A.symm hf subset_rfl hfi
  have hint : interior (f '' d) = f '' interior d := by
    rw [b.dH8,hd.aYn rfl,hfi.image_sdiff_subset hd.1]
  let : CompactSpace d := isCompact_iff_compactSpace.mp hd.isCompact
  let G : d ≃ₜ (f '' d) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn f d hfi) (hf.continuousOn.domRestrict.subtype_mk _)
  let q : X → C3 := fun x => if hx : x ∈ f '' d then (G.symm ⟨x,hx⟩ : C3) else 0
  have abR (x : f '' d) : q x = (G.symm x : C3) := by simp only [q,dif_pos x.property]
  have aMB {x : X} (hx : x ∈ f '' d) : q x ∈ d := by
    rw [abR ⟨x,hx⟩]
    exact (G.symm ⟨x,hx⟩).property
  have hqf (z : C3) (hz : z ∈ d) : q (f z) = z := by
    rw [abR ⟨f z,⟨z,hz,rfl⟩⟩]
    exact congrArg Subtype.val (G.symm_apply_apply ⟨z,hz⟩)
  have hfq {x : X} (hx : x ∈ f '' d) : f (q x) = x := by
    rw [abR ⟨x,hx⟩]
    exact congrArg Subtype.val (G.apply_symm_apply ⟨x,hx⟩)
  have hqc : Qg q (f '' d) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert continuous_subtype_val.comp G.symm.continuous using 1
    funext x
    exact abR x
  have hsource {x : X} (hx : x ∈ f '' interior d) : q x ∈ interior d := by
    rcases hx with ⟨z,hz,rfl⟩
    rw [hqf z (interior_subset hz)]
    exact hz
  let Q0 : Qa X C3 := {
    toFun := q
    invFun := f
    source := f '' interior d
    target := interior d
    map_source' := fun _ hx => hsource hx
    map_target' := fun z hz => ⟨z,hz,rfl⟩
    left_inv' := fun _ hx => hfq ((image_mono interior_subset) hx)
    right_inv' := fun z hz => hqf z (interior_subset hz)
    open_source := hint ▸ isOpen_interior
    open_target := isOpen_interior
    continuousOn_toFun := hqc.mono (image_mono interior_subset)
    continuousOn_invFun := hf.continuousOn.mono interior_subset }
  let Q := Q0.trans A.symm.toHomeomorph.toOpenPartialHomeomorph
  have hQs : Q.source = f '' interior d := by
    change (f '' interior d) ∩ q ⁻¹' univ = f '' interior d
    rw [preimage_univ,inter_univ]
  have hQt : Q.target = A ⁻¹' interior d := by
    change univ ∩ A ⁻¹' interior d = A ⁻¹' interior d
    rw [univ_inter]
  refine ⟨Q,hQs,hQt,fun _ => rfl,?_,?_⟩
  · intro z hz
    change A.symm (q (f z)) = A.symm z
    rw [hqf z (interior_subset hz)]
  · intro i
    let T := (e i).symm.trans Q
    have hlocal : k7 (fun z => A (T z)) T.source :=
      hf.gRy hfi (e i) (he i)
        (adV (ContinuousAffineMap.id ℝ V3) T.open_source)
        (A.continuous.comp_continuousOn T.continuousOn)
        (fun y hy => interior_subset (hQt.subset (Q.map_source hy.2)))
        (fun _ hy => hy.1) (fun y hy => Q.left_inv hy.2)
    have hAi := adV
      A.symm.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ
    apply (amL _).mpr
    change k7 T T.source
    simpa [Function.comp_def] using hAi.comp hlocal
theorem aaC4
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {u v : C3 → X} {E : Set X}
    (hu : e5 e u Minus) (hui : InjOn u Minus)
    (hv : e5 e v Plus) (hvi : InjOn v Plus)
    (huE : u '' Minus ⊆ E)
    (hvE : ∀ z ∈ Plus,v z ∈ E ↔ z.2 = 0)
    (huv : EqOn u v Base) (A : V3 ≃L[ℝ] C3) :
    ∃ (f : C3 → X) (Q : Qa X V3),
      e5 e f Box ∧ InjOn f Box ∧
      EqOn f u Minus ∧ EqOn f v Plus ∧
      Q.source = f '' interior Box ∧ Q.target = A ⁻¹' interior Box ∧
      (∀ z,Q.symm z = f (A z)) ∧
      (∀ z ∈ interior Box,Q (f z) = A.symm z) ∧
      u 0 ∈ Q.source ∧ Q (u 0) = 0 ∧
      ∀ i,(e i).symm.trans Q ∈ jz V3 := by
  have hi := aa2 (by norm_num : (-1 : ℝ) < 1)
  have hm := (hi.prod hi).prod (aa2 (by norm_num : (-1 : ℝ) < 0))
  have hp := (hi.prod hi).prod (aa2 (by norm_num : (0 : ℝ) < 1))
  have hb := (hi.prod hi).prod hi
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hm
  obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLs,_⟩,_⟩,_⟩ := hp
  change K.space = Minus at hKs
  change L.space = Plus at hLs
  have nZ : Minus ∩ Plus = Base := by
    ext z
    simp only [mem_inter_iff]
    constructor
    · rintro ⟨hm,hp⟩
      exact ⟨hm.1,le_antisymm hm.2.2 hp.2.1⟩
    · intro h
      exact ⟨⟨h.1,by rw [h.2]; norm_num⟩,⟨h.1,by rw [h.2]; norm_num⟩⟩
  obtain ⟨f,hf,hfu,hfv⟩ := _root_.dO.bJ8 he K L hK hL
    (hKs.symm ▸ hu) (hLs.symm ▸ hv)
    (fun z hz hz' => huv (nZ.subset ⟨hKs.subset hz,hLs.subset hz'⟩))
  have aqU : Minus ∪ Plus = Box := by
    ext z
    constructor
    · rintro (h | h)
      · exact ⟨h.1,⟨h.2.1,by linarith [h.2.2]⟩⟩
      · exact ⟨h.1,⟨by linarith [h.2.1],h.2.2⟩⟩
    · intro h
      by_cases ht : z.2 ≤ 0
      · exact Or.inl ⟨h.1,⟨h.2.1,ht⟩⟩
      · exact Or.inr ⟨h.1,⟨(lt_of_not_ge ht).le,h.2.2⟩⟩
  have hf' : e5 e f Box := by simpa only [hKs,hLs,aqU] using hf
  have hfu' : EqOn f u Minus := hKs ▸ hfu
  have hfv' : EqOn f v Plus := hLs ▸ hfv
  have mD (z w : C3) (hz : z ∈ Minus) (hw : w ∈ Plus) (heq : f z = f w) : z = w := by
    have iOq : u z = v w := (hfu' hz).symm.trans (heq.trans (hfv' hw))
    have hvwE : v w ∈ E := iOq ▸ huE ⟨z,hz,rfl⟩
    have hw0 := (hvE w hw).mp hvwE
    have hwM : w ∈ Minus := ⟨hw.1,by rw [hw0]; norm_num⟩
    exact hui hz hwM (iOq.trans (huv ⟨hw.1,hw0⟩).symm)
  have hfi : InjOn f Box := by
    intro z hz w hw heq
    rcases aqU.symm.subset hz with hz | hz <;> rcases aqU.symm.subset hw with hw | hw
    · exact hui hz hw ((hfu' hz).symm.trans (heq.trans (hfu' hw)))
    · exact mD z w hz hw heq
    · exact (mD w z hw hz heq.symm).symm
    · exact hvi hz hw ((hfv' hz).symm.trans (heq.trans (hfv' hw)))
  obtain ⟨Q,hQs,hQt,hQi,hQf,hQ⟩ := aaC3 he hb hf' hfi A
  have h0 : (0 : C3) ∈ interior Box := by
    change (0 : C3) ∈ interior ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1)
    simp only [interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]
    norm_num
  have hf0 : f 0 = u 0 := hfu' ⟨⟨by norm_num,by norm_num⟩,by norm_num⟩
  refine ⟨f,Q,hf',hfi,hfu',hfv',hQs,hQt,hQi,hQf,?_,?_,hQ⟩
  · rw [hQs,←hf0]
    exact ⟨0,h0,rfl⟩
  · rw [←hf0,hQf 0 h0,map_zero]
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem aaEA
    {X Y : Type*} [Qb X] [Qb Y]
    {f : X → Y} (hf : Topology.IsEmbedding f) {O : Set X}
    (hO : IsOpen O) (hint : f '' O ⊆ interior (range f)) : IsOpen (f '' O) := by
  obtain ⟨V,hV,rfl⟩ := hf.isInducing.isOpen_iff.mp hO
  have heq : f '' (f ⁻¹' V) = V ∩ interior (range f) := by
    apply Subset.antisymm
    · exact fun _ hx => ⟨(image_preimage_subset f V) hx,hint hx⟩
    · rintro y ⟨hy,hyr⟩
      obtain ⟨x,rfl⟩ := interior_subset hyr
      exact ⟨x,hy,rfl⟩
  rw [heq]
  exact hV.inter isOpen_interior
theorem aaEB
    {X Y : Type*} [Qb X] [Qb Y]
    {f : X → Y} (hf : Topology.IsClosedEmbedding f) {O : Set X}
    (hO : IsOpen O) (hK : Qc (closure O)) (hsc : Qh O)
    (hint : f '' O ⊆ interior (range f)) :
    IsOpen (f '' O) ∧ Qc (closure (f '' O)) ∧ Qh (f '' O) ∧
      closure (f '' O) = f '' closure O ∧ frontier (f '' O) = f '' frontier O := by
  have hopen := aaEA hf.isEmbedding hO hint
  have hcl := hf.closure_image_eq O
  refine ⟨hopen,hcl ▸ hK.image hf.continuous,
    hf.isEmbedding.isSimplyConnected_image.mpr hsc,hcl,?_⟩
  rw [hopen.frontier_eq,hcl,hO.frontier_eq,Set.image_sdiff hf.injective]
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Circle" => sphere (0 : Plane) 1
local notation "CY" => sphere (0 : Fin 2 → ℝ) 1
theorem aaDt
    {Z κ : Type*} [Qb Z] [Fintype κ]
    (hk : Fintype.card κ = 2) (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L]
    (F : C(Z,(κ → ℝ) ⧸ L.toAddSubgroup)) (hFi : Function.Injective F)
    (J : C(Z,κ → ℝ)) (hJi : Function.Injective J)
    (hJ : ∀ z, QuotientAddGroup.mk (J z) = F z)
    (gamma delta : C(CY,Z))
    (kN : Function.Injective gamma) (hdelta : Function.Injective delta)
    {W C0 C1 : Set Z} (hg : range gamma = W ∪ C0) (hd : range delta = W ∪ C1)
    (hC0 : ∀ z ∈ C0, ‖J z‖ = (3/4 : ℝ))
    (hC1 : ∀ z ∈ C1, ‖J z‖ = (3/4 : ℝ))
    (cGU : C0.Nonempty) (hne1 : C1.Nonempty)
    (hdiff : range gamma ≠ range delta)
    (kO : ∀ z, F z ∉ (QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) ''
      ball 0 (3/4)) :
    ∃ U : Set ((κ → ℝ) ⧸ L.toAddSubgroup), IsOpen U ∧ Qc (closure U) ∧
      Qh U ∧
      (frontier U = range (F.comp gamma) ∨ frontier U = range (F.comp delta)) ∧
      Disjoint (closure U)
        ((QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) '' ball 0 (3/4)) := by
  let a : Plane ≃L[ℝ] (κ → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hk])
  let c : (Fin 2 → ℝ) ≃L[ℝ] Plane := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let C := PoincareMT.Proofs.M02.Topology.b8J c
  let sigma : C(Circle,CY) := ⟨C.symm,C.symm.continuous⟩
  let j : C(Z,Plane) := ⟨fun z => a.symm (J z),a.symm.continuous.comp J.continuous⟩
  let g := j.comp (gamma.comp sigma)
  let d := j.comp (delta.comp sigma)
  have hji : Function.Injective j := a.symm.injective.comp hJi
  have hgi : Function.Injective g := hji.comp (kN.comp C.symm.injective)
  have hdi : Function.Injective d := hji.comp (hdelta.comp C.symm.injective)
  have hgr : range g = j '' range gamma := by
    change range ((j ∘ gamma) ∘ C.symm) = _
    rw [C.symm.surjective.range_comp,Set.range_comp]
  have hdr : range d = j '' range delta := by
    change range ((j ∘ delta) ∘ C.symm) = _
    rw [C.symm.surjective.range_comp,Set.range_comp]
  let p : Plane →+ ((κ → ℝ) ⧸ L.toAddSubgroup) :=
    (QuotientAddGroup.mk' L.toAddSubgroup).comp a.toLinearEquiv.toAddEquiv.toAddMonoidHom
  have hp : Ql p :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm DiscreteTopology.isDiscrete).isCoveringMap
      |>.comp_homeomorph a.toHomeomorph
  have hpj (z : Z) : p (j z) = F z := by
    change QuotientAddGroup.mk (a (a.symm (J z))) = _
    rw [a.apply_symm_apply,hJ]
  let T := a ⁻¹' ball (0 : κ → ℝ) (3/4)
  have hT : IsPreconnected T := a.toHomeomorph.isPreconnected_preimage.mpr
    (convex_ball (0 : κ → ℝ) (3/4)).isPreconnected
  have e1n : closure T = a ⁻¹' closedBall (0 : κ → ℝ) (3/4) := by
    change closure (a.toHomeomorph ⁻¹' ball 0 (3/4)) = _
    rw [←a.toHomeomorph.preimage_closure,closure_ball _ (by norm_num : (3/4 : ℝ) ≠ 0)]
    rfl
  have hpT : p '' T =
      (QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) '' ball 0 (3/4) := by
    change (QuotientAddGroup.mk ∘ a) '' (a ⁻¹' ball 0 (3/4)) = _
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨a x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨a.symm x,by simpa using hx,by simp⟩
  have hpi : InjOn p (range g ∪ range d) := by
    rw [hgr,hdr,←image_union]
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ hh
    exact congrArg j (hFi (by simpa only [hpj] using hh))
  have hav : Disjoint (p '' (range g ∪ range d)) (p '' T) := by
    rw [hgr,hdr,←image_union,hpT]
    apply disjoint_left.mpr
    rintro _ ⟨_,⟨z,_,rfl⟩,rfl⟩ hh
    exact kO z (hpj z ▸ hh)
  have h0 : j '' C0 ⊆ closure T := by
    rintro _ ⟨z,hz,rfl⟩
    rw [e1n]
    change a (a.symm (J z)) ∈ closedBall 0 (3/4)
    rw [a.apply_symm_apply,mem_closedBall_zero_iff,hC0 z hz]
  have h1 : j '' C1 ⊆ closure T := by
    rintro _ ⟨z,hz,rfl⟩
    rw [e1n]
    change a (a.symm (J z)) ∈ closedBall 0 (3/4)
    rw [a.apply_symm_apply,mem_closedBall_zero_iff,hC1 z hz]
  have cpc : (range g ∩ closure T).Nonempty := by
    obtain ⟨z,hz⟩ := cGU
    exact ⟨j z,hgr.symm ▸ mem_image_of_mem j (hg.symm ▸ Or.inr hz),h0 (mem_image_of_mem j hz)⟩
  have cLV : (range d ∩ closure T).Nonempty := by
    obtain ⟨z,hz⟩ := hne1
    exact ⟨j z,hdr.symm ▸ mem_image_of_mem j (hd.symm ▸ Or.inr hz),h1 (mem_image_of_mem j hz)⟩
  have hdiff' : range g ≠ range d := by
    rw [hgr,hdr]
    exact fun hh => hdiff (Set.image_injective.mpr hji hh)
  obtain ⟨U,hU,hUc,hK,hsc,hreg,cW,hKi,hdis,hopen,hscq,hcl,hfr⟩ :=
    aaFd p hp g d hgi hdi hpi hT hav
      (by rw [hgr,hg,image_union]) (by rw [hdr,hd,image_union]) h0 h1 cpc cLV hdiff'
  have hpg : p '' range g = range (F.comp gamma) := by
    rw [hgr,image_image]
    change (fun z => p (j z)) '' range gamma = range (F ∘ gamma)
    simp only [hpj,Set.range_comp]
  have hpd : p '' range d = range (F.comp delta) := by
    rw [hdr,image_image]
    change (fun z => p (j z)) '' range delta = range (F ∘ delta)
    simp only [hpj,Set.range_comp]
  refine ⟨p '' U,hopen,hcl ▸ hK.image hp.continuous,hscq,?_,?_⟩
  · rcases cW with hh | hh
    · exact Or.inl (hfr.trans ((congrArg (p '' ·) hh).trans hpg))
    · exact Or.inr (hfr.trans ((congrArg (p '' ·) hh).trans hpd))
  · simpa only [←hcl,hpT] using hdis
end PoincareMT.aY
end
section
open Set Geometry Filter
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem kcK
    {E X : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qa X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {w : V3} (hw : w ∈ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))) :
    ∃ a : Finset E, a ∈ K.faces ∧ a ⊆ s ∧ a.card = 2 ∧
      w ∈ (Q ∘ g) '' convexHull ℝ (a : Set E) ∧ w ∈ Q.target ∧
      Q.symm w ∈ g '' convexHull ℝ (a : Set E) := by
  classical
  have hclosed : IsClosed (convexHull ℝ (A '' (s : Set E))) :=
    ((s.finite_toSet.image A).isCompact_convexHull ℝ).isClosed
  rw [← closure_sdiff_intrinsicInterior, hclosed.closure_eq] at hw
  have hAi : InjOn A (convexHull ℝ (s : Set E)) := by
    intro x hx y hy hxy
    exact hgi (K.convexHull_subset_space hs hx) (K.convexHull_subset_space hs hy)
      (Q.injOn (hmap hx) (hmap hy) ((hA hx).trans (hxy.trans (hA hy).symm)))
  have cLJ := A.toAffineMap.bYI
    (convex_convexHull ℝ _) (K.nonempty_of_mem_faces hs).to_set.convexHull hAi
  have himage : A '' convexHull ℝ (s : Set E) = convexHull ℝ (A '' (s : Set E)) :=
    A.toAffineMap.image_convexHull _
  obtain ⟨u, hu, huw⟩ := himage.symm.subset hw.1
  have huint : u ∉ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
    intro hui
    apply hw.2
    have hh : w ∈ A.toAffineMap '' intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
      ⟨u, hui, huw⟩
    rw [← A.toAffineMap.eBJ _ cLJ] at hh
    change w ∈ intrinsicInterior ℝ (A '' convexHull ℝ (s : Set E)) at hh
    rwa [himage] at hh
  have etN : u ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
    rw [← closure_sdiff_intrinsicInterior]
    exact ⟨subset_closure hu, huint⟩
  obtain ⟨i, hi, hui⟩ := (AffineIndependent.bYE
    (K.nonempty_of_mem_faces hs) (K.indep hs) u).mp etN
  have hi2 : (s.erase i).card = 2 := by rw [Finset.card_erase_of_mem hi, hs3]
  have hiK : s.erase i ∈ K.faces := K.down_closed hs (Finset.erase_subset _ _)
    (Finset.card_pos.mp (by omega))
  have mEG : Q (g u) = w := (hA hu).trans huw
  have hgu : g u = Q.symm w := (Q.left_inv (hmap hu)).symm.trans (congrArg Q.symm mEG)
  exact ⟨s.erase i, hiK, Finset.erase_subset _ _, hi2, ⟨u, hui, mEG⟩,
    mEG ▸ Q.map_source (hmap hu), u, hui, hgu⟩
theorem qN9
    {E X : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3) (S : Set X)
    (alO : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      (S ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (Q : Qa X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (dQ : X ≃ₜ X) {W : Set X}
    (cLK : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      g '' convexHull ℝ (a : Set E) ⊆ W)
    (hagree : dQ '' S ∩ W = S ∩ W)
    (aar : Q.symm '' G.space = dQ '' S ∩ (g '' convexHull ℝ (s : Set E))) :
    (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite := by
  classical
  let F := s.powerset.filter (fun a => a ∈ K.faces ∧ a.card = 2)
  have hfinite : (⋃ a ∈ F, Q '' (S ∩ (g '' convexHull ℝ (a : Set E)))).Finite := by
    apply F.finite_toSet.biUnion
    intro a ha
    obtain ⟨haF, haK, ha2⟩ := Finset.mem_filter.mp ha
    exact (alO a haK (Finset.mem_powerset.mp haF) ha2).image Q
  apply hfinite.subset
  rintro x ⟨hxG, ag8⟩
  obtain ⟨a, ha, has, ha2, _, hxQ, dHW⟩ :=
    kcK K g hgi hs hs3 Q A hmap hA ag8
  have hyW : Q.symm x ∈ W := cLK a ha has ha2 dHW
  have f59 : Q.symm x ∈ dQ '' S := (aar.subset ⟨x, hxG, rfl⟩).1
  have hyS : Q.symm x ∈ S := (hagree.subset ⟨f59, hyW⟩).1
  exact mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr has, ha, ha2⟩,
    Q.symm x, ⟨hyS, dHW⟩, Q.right_inv hxQ⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem uY.mES
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R S F circle : Set X} {j : V2 → X}
    (P : uY e R j) (ret : Bool → Set X)
    (dXt : Disjoint (ret true) (ret false))
    (f6c : ∀ b, ret b ∩ P.wR = P.aw0 b)
    (hcover : (ret true ∪ ret false) ∪ P.map '' (Rim ×ˢ J) = S)
    (kZ : ∀ z ∈ Disk ×ˢ Icc (-1 : ℝ) 1, P.map z ∈ S ↔ z.1 ∈ Rim)
    (cLz : ∀ b, Disjoint (P.adB b) F)
    (b4n : (P.map '' (Rim ×ˢ J)) ∩ F = circle) :
    Disjoint (ret true ∪ P.adB true) (ret false ∪ P.adB false) ∧
      ((ret true ∪ P.adB true) ∪ (ret false ∪ P.adB false)) \ P.wR =
        S \ P.wR ∧
      ((ret true ∪ P.adB true) ∪ (ret false ∪ P.adB false)) ∩ F =
        (S ∩ F) \ circle ∧
      P.wR ∩ (S ∩ F) = circle ∧
      Qc P.wR := by
  have iL4 (b : Bool) : P.adB b ⊆ P.wR := by
    apply Subset.trans _ P.b7y
    rw [P.aZb]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have mFz : P.map '' (Rim ×ˢ J) ⊆ P.wR :=
    image_mono (prod_mono sphere_subset_closedBall subset_rfl)
  have bDT (b : Bool) : ret b ⊆ S := by
    intro x hx
    apply hcover.subset
    cases b
    · exact Or.inl (Or.inr hx)
    · exact Or.inl (Or.inl hx)
  have qOM (b : Bool) : Disjoint (ret b) (P.adB (!b)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp (P.dXq b)
      (P.cwi b ((f6c b).subset ⟨hx,iL4 (!b) hy⟩)) hy
  have ldY : P.wR ∩ S = P.map '' (Rim ×ˢ J) := by
    apply Subset.antisymm
    · rintro x ⟨⟨z,hz,rfl⟩,hs⟩
      have hzI : z ∈ Disk ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
      exact ⟨z,⟨(kZ z hzI).mp hs,hz.2⟩,rfl⟩
    · intro x hx
      exact ⟨mFz hx,hcover.subset (Or.inr hx)⟩
  have qON (b : Bool) : Disjoint (ret b) circle := by
    apply disjoint_left.mpr
    intro x hx hc
    have hh := b4n.symm.subset hc
    exact disjoint_left.mp (cLz b)
      (P.cwi b ((f6c b).subset ⟨hx,mFz hh.1⟩)) hh.2
  refine ⟨disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨dXt,qOM true⟩,
    disjoint_union_right.mpr ⟨(qOM false).symm,P.dXq true⟩⟩,?_,?_,?_,
    P.brI (by norm_num : (1/2 : ℝ) ≤ 1)⟩
  · ext x
    constructor
    · rintro ⟨(hx | hx),hout⟩ <;> rcases hx with hx | hx
      · exact ⟨bDT true hx,hout⟩
      · exact (hout (iL4 true hx)).elim
      · exact ⟨bDT false hx,hout⟩
      · exact (hout (iL4 false hx)).elim
    · rintro ⟨hx,hout⟩
      rcases hcover.symm.subset hx with (hx | hx) | hx
      · exact ⟨Or.inl (Or.inl hx),hout⟩
      · exact ⟨Or.inr (Or.inl hx),hout⟩
      · exact (hout (mFz hx)).elim
  · ext x
    constructor
    · rintro ⟨(hx | hx),hF⟩ <;> rcases hx with hx | hx
      · exact ⟨⟨bDT true hx,hF⟩,fun hc => disjoint_left.mp (qON true) hx hc⟩
      · exact (disjoint_left.mp (cLz true) hx hF).elim
      · exact ⟨⟨bDT false hx,hF⟩,fun hc => disjoint_left.mp (qON false) hx hc⟩
      · exact (disjoint_left.mp (cLz false) hx hF).elim
    · rintro ⟨⟨hx,hF⟩,hout⟩
      rcases hcover.symm.subset hx with (hx | hx) | hx
      · exact ⟨Or.inl (Or.inl hx),hF⟩
      · exact ⟨Or.inr (Or.inl hx),hF⟩
      · exact (hout (b4n.subset ⟨hx,hF⟩)).elim
  · rw [← inter_assoc,ldY,b4n]
end PoincareMT.aY
end
section
open Set Geometry Module Filter
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem aasV
    {E X ι : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {s a : Finset E}
    (sS : oG e S) (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (has : a ⊆ s) (ha2 : a.card = 2)
    (h : apP e S K g a)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {y : X} (hy : y ∈ S ∩ (g '' convexHull ℝ (a : Set E))) :
    ∃ U : Set V3, IsOpen U ∧ Q y ∈ U ∧ U ⊆ Q.target ∧
      ∀ x ∈ (Q '' (S ∩ Q.source) ∩
          intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E)))) ∩ U,
        ∃ u v : V3, u ≠ x ∧ v ≠ x ∧ segment ℝ x u ∩ segment ℝ x v ⊆ {x} ∧
          ∀ᶠ z in 𝓝 x,
            z ∈ Q '' (S ∩ Q.source) ∩ convexHull ℝ (A '' (s : Set E)) ↔
              z ∈ segment ℝ x u ∪ segment ℝ x v := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp ha2
  obtain ⟨w, hw, rfl⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨has, by rw [Finset.card_pair hpq, hs3]⟩
  have hwp : w ≠ p := fun he => hw (he.symm ▸ Finset.mem_insert_self _ _)
  have hwq : w ≠ q := fun he => hw (he.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _))
  simp only [Finset.coe_insert, Finset.coe_singleton] at hmap hA ⊢
  have hy' : y ∈ S ∩ (g '' segment ℝ p q) := by
    simpa only [Finset.coe_pair, convexHull_pair] using hy
  exact h.aasW
    sS hgi hSV hpq hwp hwq hs hy' Q hQ A hmap hA
private theorem aasX
    {E X ι κ : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {K : SimplicialComplex ℝ E} {g : E → X} {s a : Finset E}
    (hs : s ∈ K.faces) (hs3 : s.card = 3) (has : a ⊆ s) (ha2 : a.card = 2)
    (h : ∀ i, apP e (S i) K g a)
    (hgi : InjOn g K.space) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {y : X} (hy : y ∈ (⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))) :
    ∃ U : Set V3, IsOpen U ∧ Q y ∈ U ∧ U ⊆ Q.target ∧
      ∀ x ∈ (Q '' ((⋃ i, S i) ∩ Q.source) ∩
          intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E)))) ∩ U,
        ∃ u v : V3, u ≠ x ∧ v ≠ x ∧ segment ℝ x u ∩ segment ℝ x v ⊆ {x} ∧
          ∀ᶠ z in 𝓝 x,
            z ∈ Q '' ((⋃ i, S i) ∩ Q.source) ∩ convexHull ℝ (A '' (s : Set E)) ↔
              z ∈ segment ℝ x u ∪ segment ℝ x v := by
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hy.1
  have hyQ : y ∈ Q.source := by
    obtain ⟨z, hz, rfl⟩ := hy.2
    exact hmap (convexHull_mono has hz)
  obtain ⟨O, hO, hyO, _, hOi⟩ := mFc S sS hdis Q i hyi hyQ
  obtain ⟨U, hU, hyU, hUQ, acP⟩ := aasV
    (sS i) hs hs3 has ha2 (h i) hgi (hSV.mono_left (subset_iUnion S i))
    Q hQ A hmap hA ⟨hyi, hy.2⟩
  refine ⟨U ∩ O, hU.inter hO, ⟨hyU, hyO⟩, inter_subset_left.trans hUQ, ?_⟩
  rintro x ⟨⟨hxS, hxt⟩, hxU, xQ⟩
  obtain ⟨u, v, hu, hv, hinter, hg⟩ := acP x ⟨⟨(hOi x xQ).mp hxS, hxt⟩, hxU⟩
  refine ⟨u, v, hu, hv, hinter, ?_⟩
  filter_upwards [hg, hO.mem_nhds xQ] with z hzg hzO
  exact (and_congr_left (fun _ => hOi z hzO)).trans hzg
theorem aasY
    {E X ι κ : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j)) (K : SimplicialComplex ℝ E) (g : E → X)
    (hgi : InjOn g K.space) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (alO : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ i, ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      apP e (S i) K g a)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E))) :
    ∃ (t : Finset V3) (T J P : SimplicialComplex ℝ V3) (Z Ω : Set V3)
      (L : V3 →ᵃ[ℝ] ℝ),
      t = s.image A ∧ t.card = 3 ∧ T.faces.Finite ∧ t ∈ T.faces ∧
      T.space = convexHull ℝ (t : Set V3) ∧
      J.faces.Finite ∧ Convex ℝ J.space ∧ T.space ⊆ interior J.space ∧
      J.space ⊆ Q.target ∧ P.faces.Finite ∧
      P.space = Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space ∧
      (∀ a ∈ P.faces, a.card ≤ 3) ∧ Disjoint P.space T.vertices ∧
      (∀ a ∈ T.faces, a.card = 2 → (P.space ∩ convexHull ℝ (a : Set V3)).Finite) ∧
      Z = (⋃ a ∈ T.faces, ⋃ (_ : a.card = 2), convexHull ℝ (a : Set V3)) ∪
        frontier J.space ∧ IsClosed Z ∧ frontier J.space ⊆ Z ∧
      (∀ x ∈ P.space ∩ Z ∩ convexHull ℝ (t : Set V3),
        ∃ U : Set V3, IsOpen U ∧ x ∈ U ∧
          ∃ B : Finset (AffineSubspace ℝ V3),
            (∀ H ∈ B, finrank ℝ H.direction ≤ 1) ∧
            ∀ y ∈ P.space ∩ convexHull ℝ (t : Set V3) ∩ U, ∃ H ∈ B, y ∈ H) ∧
      L.linear ≠ 0 ∧ (∀ x, L x = 0 ↔ x ∈ affineSpan ℝ (t : Set V3)) ∧
      IsOpen Ω ∧ Ω ⊆ interior J.space ∧ P.space ∩ Z ∩ convexHull ℝ (t : Set V3) ⊆ Ω ∧
      ∀ x ∈ (P.space ∩ intrinsicInterior ℝ (convexHull ℝ (t : Set V3))) ∩ Ω,
        (∃ u v : V3, u ≠ x ∧ v ≠ x ∧ segment ℝ x u ∩ segment ℝ x v ⊆ {x} ∧
          ∀ᶠ z in 𝓝 x, z ∈ P.space ∩ {z | L z = 0} ↔
            z ∈ segment ℝ x u ∪ segment ℝ x v) ∧
        x ∈ closure (P.space ∩ {z | L z < 0}) ∧
        x ∈ closure (P.space ∩ {z | 0 < L z}) := by
  classical
  obtain ⟨t, T, J, P, Z, bAn, ht3, hT, ht, hTs, hJ, hcv, hTJ, hJQ,
      hP, hPs, hPc, hPv, hPe, b9l, hZ, cW, hcover⟩ :=
    aasZ S sS hdis K g hgi hSV hs hs3 alO
      k9 Q hQ A hmap hA
  have mFd : finrank ℝ (affineSpan ℝ (t : Set V3)).direction = 2 := by
    rw [direction_affineSpan]
    have hrange : range ((↑) : t → V3) = (t : Set V3) := by ext x; simp
    have hh := (T.indep ht).finrank_vectorSpan (n := 2) (by simpa using ht3)
    rw [hrange] at hh
    exact hh
  obtain ⟨L, hL, bUD⟩ :=
    (affineSpan ℝ (t : Set V3)).f5Z
      (by simp) mFd ((T.nonempty_of_mem_faces ht).to_set.mono (subset_affineSpan ℝ _))
  have ed1 : ∀ x, L x = 0 ↔ x ∈ affineSpan ℝ (A '' (s : Set E)) := by
    simpa only [bAn, Finset.coe_image] using bUD
  have aJQ : convexHull ℝ (t : Set V3) = convexHull ℝ (A '' (s : Set E)) := by
    rw [bAn, Finset.coe_image]
  let Good (x : V3) : Prop :=
    (∃ u v : V3, u ≠ x ∧ v ≠ x ∧ segment ℝ x u ∩ segment ℝ x v ⊆ {x} ∧
      ∀ᶠ z in 𝓝 x, z ∈ P.space ∩ {z | L z = 0} ↔
        z ∈ segment ℝ x u ∪ segment ℝ x v) ∧
      x ∈ closure (P.space ∩ {z | L z < 0}) ∧ x ∈ closure (P.space ∩ {z | 0 < L z})
  have l7 (a : Finset E) (ha : a ∈ K.faces) (has : a ⊆ s) (ha2 : a.card = 2)
      (y : X) (hy : y ∈ (⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))) :
      ∃ U : Set V3, IsOpen U ∧ Q y ∈ U ∧ U ⊆ interior J.space ∧
        ∀ x ∈ (P.space ∩ intrinsicInterior ℝ (convexHull ℝ (t : Set V3))) ∩ U,
          Good x := by
    obtain ⟨Ug, hUg, mFe, _, acP⟩ := aasX
      S sS hdis hs hs3 has ha2 (fun i => k9 i a ha has ha2) hgi hSV Q hQ A hmap hA hy
    obtain ⟨Us, hUs, mFf, _, ajv⟩ :=
      (qLc S sS hdis K g a
        (fun i => k9 i a ha has ha2)).qOv hs hs3 has ha2
        hgi hSV hy Q A hmap hA L hL ed1
    have hyJ : Q y ∈ interior J.space := by
      obtain ⟨z, hz, hzy⟩ := hy.2
      have hzS := convexHull_mono has hz
      have hzA : A z ∈ convexHull ℝ (t : Set V3) := by
        rw [aJQ]
        exact (A.toAffineMap.image_convexHull (s : Set E)).subset ⟨z, hzS, rfl⟩
      have hyA : Q y = A z := (congrArg Q hzy).symm.trans (hA hzS)
      rw [hyA]
      exact hTJ (hTs.symm.subset hzA)
    refine ⟨Ug ∩ Us ∩ interior J.space, (hUg.inter hUs).inter isOpen_interior,
      ⟨⟨mFe, mFf⟩, hyJ⟩, inter_subset_right, ?_⟩
    intro x hx
    have hxQ : x ∈ Q '' ((⋃ i, S i) ∩ Q.source) := (hPs.subset hx.1.1).1
    have hxi : x ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) :=
      aJQ ▸ hx.1.2
    obtain ⟨u, v, hu, hv, hinter, hg⟩ := acP x ⟨⟨hxQ, hxi⟩, hx.2.1.1⟩
    have hsg := ajv x ⟨⟨hxQ, hxi⟩, hx.2.1.2⟩
    have adH := fsL hx.1.2
    simp only [affineSpan_convexHull] at adH
    refine ⟨⟨u, v, hu, hv, hinter, ?_⟩, ?_, ?_⟩
    · filter_upwards [hg, adH, isOpen_interior.mem_nhds hx.2.2] with z hzg hzp hzJ
      have heq : z ∈ P.space ∩ {z | L z = 0} ↔
          z ∈ Q '' ((⋃ i, S i) ∩ Q.source) ∩ convexHull ℝ (t : Set V3) := by
        constructor
        · rintro ⟨hzP, hzL⟩
          exact ⟨(hPs.subset hzP).1, hzp.mpr ((bUD z).mp hzL)⟩
        · rintro ⟨hzQ, hzt⟩
          exact ⟨hPs.symm.subset ⟨hzQ, interior_subset hzJ⟩,
            (bUD z).mpr (hzp.mp hzt)⟩
      exact heq.trans (by simpa only [aJQ] using hzg)
    · apply closure_mono (s := (Q '' ((⋃ i, S i) ∩ Q.source) ∩ {z | L z < 0}) ∩ interior J.space)
        (t := P.space ∩ {z | L z < 0})
        (fun z hz => ⟨hPs.symm.subset ⟨hz.1.1, interior_subset hz.2⟩, hz.1.2⟩)
      exact isOpen_interior.closure_inter ⟨hsg.1, hx.2.2⟩
    · apply closure_mono (s := (Q '' ((⋃ i, S i) ∩ Q.source) ∩ {z | 0 < L z}) ∩ interior J.space)
        (t := P.space ∩ {z | 0 < L z})
        (fun z hz => ⟨hPs.symm.subset ⟨hz.1.1, interior_subset hz.2⟩, hz.1.2⟩)
      exact isOpen_interior.closure_inter ⟨hsg.2, hx.2.2⟩
  let Valid (U : Set V3) : Prop := IsOpen U ∧ U ⊆ interior J.space ∧
    ∀ x ∈ (P.space ∩ intrinsicInterior ℝ (convexHull ℝ (t : Set V3))) ∩ U, Good x
  let Ω : Set V3 := ⋃ (U : Set V3) (_ : Valid U), U
  have hΩ : IsOpen Ω := isOpen_iUnion fun U => isOpen_iUnion fun h => h.1
  have hΩJ : Ω ⊆ interior J.space := by
    intro x hx
    obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp hx
    exact hU.2.1 hxU
  have hAi : InjOn A (convexHull ℝ (s : Set E)) := by
    intro x hx y hy hxy
    exact hgi (K.convexHull_subset_space hs hx) (K.convexHull_subset_space hs hy)
      (Q.injOn (hmap hx) (hmap hy) ((hA hx).trans (hxy.trans (hA hy).symm)))
  have kS : P.space ∩ Z ∩ convexHull ℝ (t : Set V3) ⊆ Ω := by
    rintro x ⟨⟨hxP, hxZ⟩, hxt⟩
    rw [b9l] at hxZ
    have mFh := hxZ.resolve_right
      (fun ag8 => ag8.2 (hTJ (hTs.symm.subset hxt)))
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp mFh
    obtain ⟨ha2, hxa⟩ := mem_iUnion.mp hxa
    obtain ⟨z, hza⟩ := ((T.nonempty_of_mem_faces ha).to_set.convexHull).intrinsicInterior
      (convex_convexHull ℝ _)
    have hat : a ⊆ t := T.aIr ha ht hza
      (hTs.subset (T.convexHull_subset_space ha (intrinsicInterior_subset hza)))
    rw [bAn] at hat
    obtain ⟨b, hbs, hba⟩ := Finset.subset_image_iff.mp hat
    have hbi : InjOn A (b : Set E) :=
      hAi.mono ((subset_convexHull ℝ (b : Set E)).trans (convexHull_mono hbs))
    have hb2 : b.card = 2 := by
      rw [← hba, Finset.card_image_iff.mpr hbi] at ha2
      exact ha2
    have hb : b ∈ K.faces := K.down_closed hs hbs (Finset.card_pos.mp (by omega))
    have mFi : x ∈ A '' convexHull ℝ (b : Set E) := by
      rw [← hba, Finset.coe_image] at hxa
      exact (A.toAffineMap.image_convexHull (b : Set E)).symm.subset hxa
    obtain ⟨v, hv, hvx⟩ := mFi
    obtain ⟨y, ⟨hyS, hyQ⟩, hyx⟩ := (hPs.subset hxP).1
    have hgv : g v = y := Q.injOn (hmap (convexHull_mono hbs hv)) hyQ
      ((hA (convexHull_mono hbs hv)).trans (hvx.trans hyx.symm))
    obtain ⟨U, hU, hyU, hUJ, adX⟩ := l7 b hb hbs hb2 y ⟨hyS, v, hv, hgv⟩
    exact mem_iUnion₂.mpr ⟨U, ⟨hU, hUJ, adX⟩, hyx ▸ hyU⟩
  refine ⟨t, T, J, P, Z, Ω, L, bAn, ht3, hT, ht, hTs, hJ, hcv, hTJ, hJQ,
    hP, hPs, hPc, hPv, hPe, b9l, hZ, cW, hcover, hL, bUD,
    hΩ, hΩJ, kS, ?_⟩
  intro x hx
  obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp hx.2
  exact hU.2.2 x ⟨hx.1, hxU⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "Cube" => closedBall (0 : V3) 1
theorem oG.mJ1
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {S B R : Set X} (s : oG e S) (b : adW e B R)
    (hSB : S ⊆ interior B) :
    ∃ D : Set X, D ⊆ interior B ∧ Nonempty (adW e D S) := by
  classical
  have hsS (x : V3) (hx : x ∈ Sphere) : s.map x ∈ S := by
    rw [s.map_eq ⟨x,hx⟩]
    exact (s.parametrization ⟨x,hx⟩).property
  have hbi : InjOn b.map Cube := by
    intro x hx y hy hxy
    rw [b.map_eq ⟨x,hx⟩,b.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (b.parametrization.injective (Subtype.ext hxy))
  let q : V3 → V3 := fun x => if hx : x ∈ Sphere then
    b.parametrization.symm ⟨s.map x,interior_subset (hSB (hsS x hx))⟩ else 0
  have abR (x : Sphere) : q x =
      (b.parametrization.symm ⟨s.map x,interior_subset (hSB (hsS x x.property))⟩ : V3) := by
    simp only [q,dif_pos x.property]
  have dYr : MapsTo q Sphere Cube := by
    intro x hx
    rw [abR ⟨x,hx⟩]
    exact (b.parametrization.symm ⟨s.map x,interior_subset (hSB (hsS x hx))⟩).property
  have hvalue (x : V3) (hx : x ∈ Sphere) : b.map (q x) = s.map x := by
    rw [abR ⟨x,hx⟩,b.map_eq]
    exact congrArg Subtype.val (b.parametrization.apply_symm_apply _)
  have hqc : Qg q Sphere := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (b.parametrization.symm.continuous.comp
      (s.afd.continuousOn.domRestrict.subtype_mk
        (fun x => interior_subset (hSB (hsS x x.property)))))
    convert h using 1
    funext x
    exact abR x
  obtain ⟨A,hA,hAS⟩ := a2d (ι := Fin 3)
  have hq : fF q Sphere := by
    rw [←hAS]
    exact b.afd.a4T he hbi A hA
      (hqc.mono hAS.subset) (fun x hx => dYr (hAS.subset hx))
      ((s.afd.restrict_finite A hA hAS.subset).congr
        (fun x hx => (hvalue x (hAS.subset hx)).symm))
  have hqi : InjOn q Sphere := by
    intro x hx y hy hxy
    have heq := congrArg b.map hxy
    rw [hvalue x hx,hvalue y hy,s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at heq
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext heq))
  have aEo : q '' Sphere ⊆ interior Cube := by
    rintro _ ⟨x,hx,rfl⟩
    by_contra hn
    have cW : q x ∈ frontier Cube := ⟨subset_closure (dYr hx),hn⟩
    rw [frontier_closedBall _ one_ne_zero] at cW
    have hR := (b.aBy ⟨q x,dYr hx⟩).mpr cW
    rw [←b.map_eq,hvalue x hx,←b.frontier_eq] at hR
    exact hR.2 (hSB (hsS x hx))
  obtain ⟨H,hH,_⟩ := hq.akI hqi
  have lC : ∃ G : (q '' Sphere) ≃ₜ frontier Cube, G.f8 := by
    rw [frontier_closedBall _ one_ne_zero]
    exact ⟨H.symm,hH.symm⟩
  obtain ⟨G,hG⟩ := lC
  obtain ⟨K,_,hK,hKC,_,_⟩ :=
    Set.c8.aN8
      (arl (ι := Fin 3))
  obtain ⟨U,_,_,_,hUC,hUB,_⟩ := hG.egB
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ (by simp) (by simp)
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ aEo K hK hKC
  have wL : b.map '' (q '' Sphere) = S := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rw [hvalue x hx]
      exact hsS x hx
    · intro x hx
      let y := s.parametrization.symm ⟨x,hx⟩
      refine ⟨q y,⟨y,y.property,rfl⟩,?_⟩
      rw [hvalue y y.property,s.map_eq y]
      exact congrArg Subtype.val (s.parametrization.apply_symm_apply ⟨x,hx⟩)
  have hball := bUI hUB
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]))
    b.afd (hUC.trans interior_subset) hbi
  rw [wL] at hball
  refine ⟨b.map '' closure U,?_,hball⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [b.dH8,b.map_eq ⟨x,interior_subset (hUC hx)⟩]
  refine ⟨(b.parametrization ⟨x,interior_subset (hUC hx)⟩).property,?_⟩
  intro hR
  have aaW := (b.aBy ⟨x,interior_subset (hUC hx)⟩).mp hR
  rw [←frontier_closedBall _ one_ne_zero] at aaW
  exact aaW.2 (hUC hx)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem qWN
    {E X ι : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (K : SimplicialComplex ℝ E) {g : E → X}
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    {t s : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (hs : s ∈ K.faces) (hnot : ¬ t ⊆ s) :
    Disjoint (interior (g '' convexHull ℝ (t : Set E)))
      (g '' convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨ball⟩ := bUI
    (dgI t (K.indep ht) ht4)
    (ContinuousLinearEquiv.refl ℝ V3) hg (K.convexHull_subset_space ht) hgi
  apply disjoint_left.mpr
  rintro x hx ⟨y,hy,hyx⟩
  obtain ⟨z,hz,hzx⟩ := interior_subset hx
  have hyz : y = z := hgi (K.convexHull_subset_space hs hy)
    (K.convexHull_subset_space ht hz) (hyx.trans hzx.symm)
  have aaRg : z ∈ convexHull ℝ ((t ∩ s : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull ht hs ⟨hz,hyz ▸ hy⟩
  have kZ : t ∩ s ⊂ t := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left,fun h => hnot (Finset.inter_eq_left.mp h)⟩
  have avH := (K.indep ht).bGV kZ aaRg
  have ag8 : x ∈ frontier (g '' convexHull ℝ (t : Set E)) := by
    rw [ball.frontier_eq]
    exact ⟨z,avH,hzx⟩
  exact ag8.2 hx
theorem mL1
    {E X ι : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (K : SimplicialComplex ℝ E) {g : E → X}
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    {t s : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (hs : s ∈ K.faces) (hscard : s.card ≤ 3) :
    Disjoint (interior (g '' convexHull ℝ (t : Set E)))
      (g '' convexHull ℝ (s : Set E)) := by
  apply qWN K hg hgi ht ht4 hs
  intro hsub
  have hle := Finset.card_le_card hsub
  omega
theorem aaRh
    {E X ι : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (K : SimplicialComplex ℝ E) {g : E → X}
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    {t s : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (hs : s ∈ K.faces) (hs4 : s.card = 4) (hne : t ≠ s) :
    Disjoint (interior (g '' convexHull ℝ (t : Set E)))
      (g '' convexHull ℝ (s : Set E)) := by
  apply qWN K hg hgi ht ht4 hs
  intro hsub
  exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
end PoincareMT.aY
end
section
universe u
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem mLX
    {E : Type u} {X ι κ : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hS : ∀ i, S i ⊆ g '' K.space)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {t : Finset E} (ht : t ∈ K.faces) :
    ∃ γ : Type u, Finite γ ∧ ∃ (C : γ → SimplicialComplex ℝ E) (P : γ → Set X),
      (∀ c, (C c).faces.Finite ∧ IsConnected (C c).space ∧
        (C c).space ⊆ convexHull ℝ (t : Set E) ∧
        P c = g '' (C c).space ∧ e5 e g (C c).space ∧
        Qc (P c) ∧ IsConnected (P c)) ∧
      Pairwise (fun c d => Disjoint (C c).space (C d).space) ∧
      Pairwise (fun c d => Disjoint (P c) (P d)) ∧
      (⋃ c, (C c).space) = convexHull ℝ (t : Set E) ∩ g ⁻¹' (⋃ i, S i) ∧
      (⋃ c, P c) = (g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i) ∧
      (∀ c x, x ∈ P c →
        connectedComponentIn ((g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i)) x = P c) ∧
      ∀ c, ∃! i, P c ⊆ S i := by
  classical
  obtain ⟨M,hM,hMs⟩ := aaQ3 he K hK hg hgi sS hS ht
  let : Finite M.vertices := (M.asy hM).to_subtype
  let γ := M.lJ.pZ.ConnectedComponent
  let C : γ → SimplicialComplex ℝ E := M.abX
  let P : γ → Set X := fun c => g '' (C c).space
  have hfinite (c : γ) : (C c).faces.Finite := hM.subset (M.aqj c)
  have hsource (c : γ) : (C c).space ⊆ convexHull ℝ (t : Set E) :=
    (SimplicialComplex.zV (M.aqj c)).trans
      (hMs.subset.trans inter_subset_left)
  have hCK (c : γ) : (C c).space ⊆ K.space :=
    (hsource c).trans (K.convexHull_subset_space ht)
  have hconn (c : γ) : IsConnected (C c).space :=
    (M.bD4 c).isConnected
  have hc (c : γ) : Qc (P c) :=
    ((C c).adC (hfinite c)).image_of_continuousOn
      (hg.continuousOn.mono (hCK c))
  have eth (c : γ) : IsConnected (P c) :=
    (hconn c).image g (hg.continuousOn.mono (hCK c))
  have cLx : Pairwise fun c d => Disjoint (P c) (P d) := by
    intro c d hcd
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
    have he : y = x := hgi (hCK d hy) (hCK c hx) heq
    exact disjoint_left.mp (M.c4W hcd)
      hx (he ▸ hy)
  have hcover : (⋃ c, (C c).space) = convexHull ℝ (t : Set E) ∩ g ⁻¹' (⋃ i, S i) :=
    M.eCq.trans hMs
  have eAJ : (⋃ c, P c) = (g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i) := by
    dsimp only [P]
    rw [←image_iUnion,hcover,image_inter_preimage]
  have hcomp (c : γ) (x : X) (hx : x ∈ P c) :
      connectedComponentIn ((g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i)) x = P c := by
    let T := (g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i)
    have hsub (c : γ) : P c ⊆ T := (subset_iUnion P c).trans eAJ.subset
    have hxT := hsub c hx
    have hcc := isConnected_connectedComponentIn_iff.mpr hxT
    obtain ⟨d,hd,_⟩ := hcc.cDW
      P (fun c => (hc c).isClosed) cLx
      ((connectedComponentIn_subset T x).trans eAJ.symm.subset)
    have hdc : d = c := by
      by_contra hn
      exact disjoint_left.mp (cLx hn) (hd (mem_connectedComponentIn hxT)) hx
    subst d
    exact Subset.antisymm hd ((eth c).isPreconnected.subset_connectedComponentIn hx (hsub c))
  refine ⟨γ,inferInstance,C,P,?_,M.c4W,
    cLx,hcover,eAJ,hcomp,?_⟩
  · intro c
    exact ⟨hfinite c,hconn c,hsource c,rfl,
      hg.restrict_finite (C c) (hfinite c) (hCK c),hc c,eth c⟩
  · intro c
    exact qPu S sS hdis
      (eth c).nonempty (eth c).isPreconnected
      (fun x hx => (eAJ.subset (mem_iUnion.mpr ⟨c,hx⟩)).2)
end PoincareMT.aY
end
section
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem aaSY
    {X E F ι : Type*} [Qb X] [T2Space X]
    [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qd F] [Qe ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    {C r : Set E} (hCK : C ⊆ K.space) (hrK : r ⊆ K.space)
    {d q : Set F} (hd : c8 P2 d q)
    {p : F → X} (hp : e5 e p d) (hpi : InjOn p d)
    {a : P2 → X} (ha : e5 e a Ann) (hai : InjOn a Ann)
    (o7 : (p '' d) ∪ (a '' Ann) = g '' C)
    (kS : (p '' d) ∩ (a '' Ann) = p '' q)
    (hinner : ∀ x ∈ Ann, a x ∈ p '' q ↔ depth 8 x = 1)
    (hrA : g '' r ⊆ a '' Ann)
    (o9 : ∀ x ∈ Ann, a x ∈ g '' r ↔ depth 8 x = -1) :
    c8 P2 C r := by
  classical
  let D := K.space ∩ g ⁻¹' (p '' d)
  let R := K.space ∩ g ⁻¹' (p '' q)
  have hpK : p '' d ⊆ g '' K.space :=
    subset_union_left.trans (o7.subset.trans (image_mono hCK))
  have haK : a '' Ann ⊆ g '' K.space :=
    subset_union_right.trans (o7.subset.trans (image_mono hCK))
  have hgD : g '' D = p '' d := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    · intro y hy
      obtain ⟨x,hx,hxy⟩ := hpK hy
      exact ⟨x,⟨hx,show g x ∈ p '' d from hxy.symm ▸ hy⟩,hxy⟩
  have hgR : g '' R = p '' q := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    · intro y hy
      obtain ⟨x,hx,hxy⟩ := hpK (image_mono hd.1 hy)
      exact ⟨x,⟨hx,show g x ∈ p '' q from hxy.symm ▸ hy⟩,hxy⟩
  have hD : c8 P2 D R :=
    mLU he K hK hg hgi
      inter_subset_left inter_subset_left hd hp hpi hgD.symm hgR.symm
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  let B : K.space ≃ₜ (g '' K.space) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn g K.space hgi)
    (hg.continuousOn.domRestrict.subtype_mk _)
  let f : P2 → E := fun x => if hx : x ∈ Ann then
    B.symm ⟨a x,haK ⟨x,hx,rfl⟩⟩ else 0
  have aeh (x : Ann) : f x = (B.symm ⟨a x,haK ⟨x,x.property,rfl⟩⟩ : E) := by
    simp only [f,dif_pos x.property]
  have hfK : MapsTo f Ann K.space := by
    intro x hx
    rw [aeh ⟨x,hx⟩]
    exact (B.symm _).property
  have hvalue (x : P2) (hx : x ∈ Ann) : g (f x) = a x := by
    rw [aeh ⟨x,hx⟩]
    exact congrArg Subtype.val (B.apply_symm_apply _)
  have hfc : Qg f Ann := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc := continuous_subtype_val.comp (B.symm.continuous.comp
      (ha.continuousOn.domRestrict.subtype_mk (fun x => haK ⟨x,x.property,rfl⟩)))
    convert hc using 1
    funext x
    exact aeh x
  obtain ⟨J,hJ,hJs⟩ := _root_.dO.c4T
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 < 8)
  have hf : fF f Ann := by
    rw [←hJs]
    exact hg.a4T he hgi J hJ (hfc.mono hJs.subset)
      (fun x hx => hfK (hJs.subset hx))
      ((hJs.symm ▸ ha).congr (fun x hx => (hvalue x (hJs.subset hx)).symm))
  have hfi : InjOn f Ann := by
    intro x hx y hy hxy
    exact hai hx hy ((hvalue x hx).symm.trans ((congrArg g hxy).trans (hvalue y hy)))
  obtain ⟨c,hc,hcf⟩ := hf.akI hfi
  have hmem (x : P2) (hx : x ∈ Ann) {s : Set E} (hs : s ⊆ K.space) :
      f x ∈ s ↔ a x ∈ g '' s := by
    constructor
    · intro h
      exact ⟨f x,h,hvalue x hx⟩
    · rintro ⟨y,hy,hyx⟩
      exact (hgi (hs hy) (hfK hx) (hyx.trans (hvalue x hx).symm)) ▸ hy
  have kgc : D ∩ (f '' Ann) = R := by
    apply Subset.antisymm
    · rintro x ⟨hxD,⟨y,hy,hyx⟩⟩
      refine ⟨hxD.1,kS.subset ⟨hxD.2,?_⟩⟩
      exact ⟨y,hy,(hvalue y hy).symm.trans (congrArg g hyx)⟩
    · intro x hx
      obtain ⟨y,hy,hyx⟩ := (kS.symm.subset hx.2).2
      refine ⟨⟨hx.1,image_mono hd.1 hx.2⟩,y,hy,?_⟩
      exact hgi (hfK hy) hx.1 ((hvalue y hy).trans hyx)
  have cKl : r ⊆ f '' Ann := by
    intro x hx
    obtain ⟨y,hy,hyx⟩ := hrA ⟨x,hx,rfl⟩
    exact ⟨y,hy,hgi (hfK hy) (hrK hx) ((hvalue y hy).trans hyx)⟩
  have hball : c8 P2 (D ∪ f '' Ann) r := by
    apply dO.kgd hD kgc
      (by norm_num) (by norm_num) c hc ?_ cKl ?_
    · intro z
      rw [hcf]
      exact (hinner z z.property).symm.trans
        (by rw [←hgR]; exact (hmem z z.property inter_subset_left).symm)
    · intro z
      rw [hcf]
      exact (o9 z z.property).symm.trans (hmem z z.property hrK).symm
  have hsource : D ∪ f '' Ann = C := by
    apply Subset.antisymm
    · intro x hx
      have hxK : x ∈ K.space := hx.elim (fun h => h.1) (by rintro ⟨y,hy,rfl⟩; exact hfK hy)
      have aIa : g x ∈ (p '' d) ∪ (a '' Ann) := by
        rcases hx with hx | ⟨y,hy,rfl⟩
        · exact Or.inl hx.2
        · exact Or.inr ⟨y,hy,(hvalue y hy).symm⟩
      obtain ⟨y,hy,hyx⟩ := o7.subset aIa
      exact hgi (hCK hy) hxK hyx ▸ hy
    · intro x hx
      rcases o7.symm.subset ⟨x,hx,rfl⟩ with hc | ha
      · exact Or.inl ⟨hCK hx,hc⟩
      · obtain ⟨y,hy,hyx⟩ := ha
        exact Or.inr ⟨y,hy,hgi (hfK hy) (hCK hx) ((hvalue y hy).trans hyx)⟩
  exact hsource ▸ hball
theorem aaSD
    {X E F ι : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {e : ι → OpenPartialHomeomorph X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    {r : Set E} (hrT : r ⊆ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)))
    {d q : Set F} (hd : c8 P2 d q)
    {p : F → X} (hp : e5 e p d) (hpi : InjOn p d)
    {a : P2 → X} (ha : e5 e a Ann) (hai : InjOn a Ann)
    (hcap : p '' d ⊆ interior (g '' convexHull ℝ (t : Set E)))
    (haT : a '' Ann ⊆ g '' convexHull ℝ (t : Set E))
    (dfr : (a '' Ann) \ (g '' r) ⊆ interior (g '' convexHull ℝ (t : Set E)))
    (kS : (p '' d) ∩ (a '' Ann) = p '' q)
    (hinner : ∀ x ∈ Ann, a x ∈ p '' q ↔ depth 8 x = 1)
    (hrA : g '' r ⊆ a '' Ann)
    (o9 : ∀ x ∈ Ann, a x ∈ g '' r ↔ depth 8 x = -1) :
    let C := (convexHull ℝ (t : Set E)) ∩ g ⁻¹' ((p '' d) ∪ (a '' Ann))
    c8 P2 C r ∧
      C ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) = r ∧
      g '' C = (p '' d) ∪ (a '' Ann) := by
  classical
  let T := convexHull ℝ (t : Set E)
  let C := T ∩ g ⁻¹' ((p '' d) ∪ (a '' Ann))
  have c4Y : intrinsicFrontier ℝ T ⊆ T :=
    intrinsicFrontier_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hrK := hrT.trans (c4Y.trans (K.convexHull_subset_space ht))
  have himage : g '' C = (p '' d) ∪ (a '' Ann) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    · intro y hy
      have hyT : y ∈ g '' T := hy.elim (fun h => interior_subset (hcap h)) (fun h => haT h)
      obtain ⟨x,hx,hxy⟩ := hyT
      exact ⟨x,⟨hx,show g x ∈ (p '' d) ∪ (a '' Ann) from hxy.symm ▸ hy⟩,hxy⟩
  have hball : c8 P2 C r :=
    aaSY he K hK hg hgi
      (inter_subset_left.trans (K.convexHull_subset_space ht)) hrK hd hp hpi ha hai
      himage.symm kS hinner hrA o9
  obtain ⟨B⟩ := bUI
    (dgI t (K.indep ht) ht4)
    (ContinuousLinearEquiv.refl ℝ V3) hg (K.convexHull_subset_space ht) hgi
  refine ⟨hball,?_,himage⟩
  apply Subset.antisymm
  · rintro x ⟨hxC,ag8⟩
    have qXo : g x ∈ frontier (g '' T) := by
      rw [B.frontier_eq]
      exact ⟨x,ag8,rfl⟩
    have aLw : g x ∈ g '' r := by
      rcases hxC.2 with hxc | hxa
      · exact False.elim (qXo.2 (hcap hxc))
      · by_contra hn
        exact qXo.2 (dfr ⟨hxa,hn⟩)
    obtain ⟨y,hy,hyx⟩ := aLw
    exact hgi (hrK hy) (K.convexHull_subset_space ht hxC.1) hyx ▸ hy
  · intro x hx
    exact ⟨⟨c4Y (hrT hx),Or.inr (hrA ⟨x,hx,rfl⟩)⟩,hrT hx⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : P2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem oG.qRM
    {X ι : Type*} [Qk X]
    {e : ι → Qa X V3} {R S U : Set X}
    (s : oG e S) (hR : Qc R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hU : IsOpen U) (hSU : S ⊆ U)
    (j : P2 → X) (hj : e5 e j D)
    (hji : InjOn j D) (hjS : MapsTo j D S) :
    ∃ b : P2 × ℝ → X,
      e5 e b (D ×ˢ I) ∧ InjOn b (D ×ˢ I) ∧
      MapsTo b (D ×ˢ I) (U ∩ interior R) ∧
      (∀ x ∈ D, b (x, 0) = j x) ∧
      (∀ z ∈ D ×ˢ I, b z ∈ S ↔ z.2 = 0) ∧
      Nonempty (adW e (b '' (D ×ˢ I))
        (b '' ((sphere (0 : P2) 1 ×ˢ I) ∪ (D ×ˢ {-1, 1})))) ∧
      interior (b '' (D ×ˢ I)) = b '' (ball (0 : P2) 1 ×ˢ Ioo (-1) 1) := by
  classical
  obtain ⟨t, F, N, HB, c, _, _, _, _, hN, hc, hci, _, hc0, hcS,
    δ, hδ, aqC, aG1, _⟩ :=
    s.gQ3 hR he hSR hU hSU
  let E := t → ℝ × V3
  have dVr : InjOn c (N.space ×ˢ I) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hci.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)
  let q : P2 → E := fun x => if hx : x ∈ D then HB.symm ⟨j x,hjS hx⟩ else 0
  have abR (x : D) : q x = (HB.symm ⟨j x,hjS x.property⟩ : E) := by
    simp only [q,dif_pos x.property]
  have hqN : MapsTo q D N.space := by
    intro x hx
    rw [abR ⟨x,hx⟩]
    exact (HB.symm ⟨j x,hjS hx⟩).property
  have aVd : Qg q D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (HB.symm.continuous.comp
      (hj.continuousOn.domRestrict.subtype_mk (fun x => hjS x.property)))
    convert h using 1
    funext x
    exact abR x
  have cZY (x : P2) (hx : x ∈ D) : c (q x,0) = j x := by
    rw [abR ⟨x,hx⟩,hc0,HB.apply_symm_apply]
  let A : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have hA : fF A N.space := ⟨N,hN,rfl,N.wY A⟩
  have sO : e5 e (fun x => c (x,0)) N.space :=
    hc.afH N hN hA (fun x hx => ⟨hx,by norm_num⟩)
  have kf9 : InjOn (fun x => c (x,0)) N.space := by
    intro x hx y hy hxy
    exact congrArg Prod.fst (dVr ⟨hx,by norm_num⟩ ⟨hy,by norm_num⟩ hxy)
  have hD : c8 P2 D (sphere (0 : P2) 1) := by
    have h := alF.b22 (by norm_num : (0 : ℝ) < 1)
    have hbase : alF.base 1 = D := by
      ext x
      simp only [alF.base,mem_prod,mem_Icc,mem_closedBall,
        dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
    have cW := h.aGR rfl
    rw [hbase,frontier_closedBall _ one_ne_zero] at cW
    rwa [hbase,← cW] at h
  obtain ⟨K,_,hK,hKD,_,_⟩ := hD.aN8
  have hq : fF q D := by
    have hcomp : e5 e ((fun x => c (x,0)) ∘ q) D :=
      hj.congr (fun x hx => (cZY x hx).symm)
    exact hKD ▸ sO.a4T he.compatible kf9 K hK
      (aVd.mono hKD.subset) (fun _ hx => hqN (hKD.subset hx)) (hKD.symm ▸ hcomp)
  have hqi : InjOn q D := by
    intro x hx y hy hxy
    apply hji hx hy
    rw [← cZY x hx,← cZY y hy,hxy]
  let T : ℝ →ᴬ[ℝ] ℝ := δ • ContinuousAffineMap.id ℝ ℝ
  have bmv (u : ℝ) : T u = δ * u := rfl
  have hI := aa2 (by norm_num : (-1 : ℝ) < 1)
  obtain ⟨J,_,hJ,hJI,_,_⟩ := hI.aN8
  have hT : fF T I := ⟨J,hJ,hJI,J.wY T⟩
  let G := Prod.map q T
  have hG : fF G (D ×ˢ I) := hq.prodMap hT
  have mMn (u : ℝ) (hu : u ∈ I) : T u ∈ Icc (-δ) δ := by
    rw [bmv]
    constructor <;> nlinarith [hu.1,hu.2]
  have fuh (z : P2 × ℝ) (hz : z ∈ D ×ˢ I) : G z ∈ N.space ×ˢ I := by
    refine ⟨hqN hz.1,?_,?_⟩
    · change -1 ≤ T z.2
      linarith [(mMn z.2 hz.2).1]
    · change T z.2 ≤ 1
      linarith [(mMn z.2 hz.2).2]
  let b := c ∘ G
  have hb : e5 e b (D ×ˢ I) := by
    obtain ⟨L,hL,hLs,q7⟩ := hG
    rw [← hLs]
    exact hc.afH L hL ⟨L,hL,rfl,q7⟩
      (fun z hz => fuh z (hLs.subset hz))
  have hbi : InjOn b (D ×ˢ I) := by
    intro x hx y hy hxy
    have heq := dVr (fuh x hx) (fuh y hy) hxy
    apply Prod.ext
    · exact hqi hx.1 hy.1 (congrArg Prod.fst heq)
    · exact mul_left_cancel₀ hδ.ne' (congrArg Prod.snd heq)
  have hball := hD.prod hI
  have hv : (P2 × ℝ) ≃L[ℝ] V3 :=
    ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := P2 × ℝ) (F := V3)
      (by simp [Module.finrank_prod])
  obtain ⟨qXg⟩ := bUI hball hv hb subset_rfl hbi
  refine ⟨b,hb,hbi,?_,?_,?_,⟨qXg⟩,?_⟩
  · intro z hz
    exact aG1 ⟨hqN hz.1,mMn z.2 hz.2⟩
  · intro x hx
    change c (q x,δ * 0) = j x
    simpa using cZY x hx
  · intro z hz
    exact (hcS ⟨G z,fuh z hz⟩).trans (mul_eq_zero.trans (or_iff_right hδ.ne'))
  · rw [qXg.dH8,← hbi.image_sdiff_subset hball.1]
    congr 1
    rw [← hball.aYn rfl,interior_prod_eq,
      interior_closedBall _ one_ne_zero,interior_Icc]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem aaS6
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R S : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e S)
    (d : Fin 2 → Set V3) {r : Set V3}
    (hd : ∀ b, c8 (ℝ × ℝ) (d b) r)
    (oL : d 0 ∪ d 1 = Sphere) (hinter : d 0 ∩ d 1 = r)
    (sW : P.map '' (Rim ×ˢ J) ⊆ S)
    (hcenter : P.map '' (Rim ×ˢ {(0 : ℝ)}) = s.map '' r)
    (hopen : IsOpen ((Subtype.val : S → X) ⁻¹'
      (P.map '' (Rim ×ˢ Ioo (-(1/2 : ℝ)) (1/2))))) :
    ∃ side : Bool → Fin 2, side false ≠ side true ∧
      ∀ b, P.map '' (Rim ×ˢ (if b then Ioc (0 : ℝ) (1/2) else Ico (-(1/2 : ℝ)) 0))
        ⊆ (s.map '' d (side b)) \ (s.map '' r) := by
  classical
  let D : Fin 2 → Set X := fun b => s.map '' d b
  let H : Bool → Set ℝ := fun b => if b then Ioc 0 (1/2) else Ico (-(1/2)) 0
  have hdS (b : Fin 2) : d b ⊆ Sphere := by
    fin_cases b
    · exact subset_union_left.trans oL.subset
    · exact subset_union_right.trans oL.subset
  have hrS : r ⊆ Sphere := (hd 0).1.trans (hdS 0)
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have dWw (b : Fin 2) : IsClosed (D b) :=
    ((hd b).isCompact.image_of_continuousOn (s.afd.continuousOn.mono (hdS b))).isClosed
  have hDS : D 0 ∪ D 1 = S := by
    rw [←image_union,oL]
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [s.map_eq ⟨z,hz⟩]
      exact (s.parametrization ⟨z,hz⟩).property
    · intro hx
      exact ⟨s.parametrization.symm ⟨x,hx⟩,(s.parametrization.symm ⟨x,hx⟩).property,
        (s.map_eq _).trans (congrArg Subtype.val (s.parametrization.apply_symm_apply _))⟩
  have e1L : D 0 ∩ D 1 = s.map '' r := by
    rw [←image_inter_on (fun x hx y hy hxy => hsi (hdS 1 hx) (hdS 0 hy) hxy),hinter]
  have qXx (b : Bool) : Rim ×ˢ H b ⊆ Disk ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    refine ⟨sphere_subset_closedBall hx,?_⟩
    cases b <;> dsimp [H] at ht <;> constructor <;> linarith [ht.1,ht.2]
  have hHJ (b : Bool) : H b ⊆ J := by
    intro t ht
    cases b <;> dsimp [H] at ht <;> constructor <;> linarith [ht.1,ht.2]
  have kO (b : Bool) : Disjoint (P.map '' (Rim ×ˢ H b)) (s.map '' r) := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩ hm
    obtain ⟨⟨y,u⟩,⟨hy,hu⟩,heq⟩ := hcenter.symm.subset hm
    have hu0 : u = 0 := hu
    have he := P.injective ⟨sphere_subset_closedBall hy,by rw [hu0]; norm_num⟩
      (qXx b ⟨hx,ht⟩) heq
    have ht0 : t = 0 := (congrArg Prod.snd he).symm.trans hu0
    cases b <;> dsimp [H] at ht <;> rw [ht0] at ht <;> linarith [ht.1,ht.2]
  have hex (b : Bool) : ∃ v : Fin 2, P.map '' (Rim ×ˢ H b) ⊆ D v := by
    have eZ7 : IsPreconnected (H b) := by
      cases b
      · exact isPreconnected_Ico
      · exact isPreconnected_Ioc
    have hconn := ((isConnected_sphere (by simp) (0 : V2) zero_le_one).isPreconnected.prod
      eZ7).image P.map (P.polyhedral.continuousOn.mono (qXx b))
    have hcover : P.map '' (Rim ×ˢ H b) ⊆ D 0 ∪ D 1 := by
      rw [hDS]
      exact (image_mono (prod_mono Subset.rfl (hHJ b))).trans sW
    have aso : (P.map '' (Rim ×ˢ H b)) ∩ (D 0 ∩ D 1) = ∅ := by
      rw [e1L]
      exact disjoint_iff_inter_eq_empty.mp (kO b)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn
      (D 0) (D 1) (dWw 0) (dWw 1) hcover aso with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  choose side kH using hex
  refine ⟨side,?_,fun b x hx => ⟨kH b hx,disjoint_left.mp (kO b) hx⟩⟩
  intro heq
  have hboth : P.map '' (Rim ×ˢ Ioo (-(1/2 : ℝ)) (1/2)) ⊆ D (side false) := by
    rintro _ ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    rcases lt_trichotomy t 0 with hneg | hzero | hpos
    · exact kH false ⟨(x,t),⟨hx,ht.1.le,hneg⟩,rfl⟩
    · have hr := hcenter.subset ⟨(x,t),⟨hx,hzero⟩,rfl⟩
      exact image_mono (hd (side false)).1 hr
    · rw [heq]
      exact kH true ⟨(x,t),⟨hx,hpos,ht.2.le⟩,rfl⟩
  obtain ⟨x,hx⟩ := (isConnected_sphere (by simp) (0 : V2) zero_le_one).nonempty
  obtain ⟨z,hzr,bLH⟩ := hcenter.subset ⟨(x,0),⟨hx,rfl⟩,rfl⟩
  let V : Set Sphere := s.parametrization ⁻¹' ((Subtype.val : S → X) ⁻¹'
    (P.map '' (Rim ×ˢ Ioo (-(1/2 : ℝ)) (1/2))))
  have hV : IsOpen V := hopen.preimage s.parametrization.continuous
  obtain ⟨W,hW,aTi⟩ := isOpen_induced_iff.mp hV
  have hzW : z ∈ W := by
    apply (Set.ext_iff.mp aTi ⟨z,hrS hzr⟩).mpr
    change (s.parametrization ⟨z,hrS hzr⟩ : X) ∈
      P.map '' (Rim ×ˢ Ioo (-(1/2 : ℝ)) (1/2))
    rw [←s.map_eq,bLH]
    exact ⟨(x,0),⟨hx,by norm_num⟩,rfl⟩
  have gS1 : z ∈ closure (d (side false).rev \ r) := by
    rw [(hd _).closure_sdiff]
    exact (hd _).1 hzr
  obtain ⟨y,hyW,hy⟩ := mem_closure_iff.mp gS1 W hW hzW
  have cDs : s.map y ∈ P.map '' (Rim ×ˢ Ioo (-(1/2 : ℝ)) (1/2)) := by
    have hh := (Set.ext_iff.mp aTi ⟨y,hdS _ hy.1⟩).mp hyW
    change (s.parametrization ⟨y,hdS _ hy.1⟩ : X) ∈
      P.map '' (Rim ×ˢ Ioo (-(1/2 : ℝ)) (1/2)) at hh
    rwa [←s.map_eq] at hh
  obtain ⟨w,hw,mMB⟩ := hboth cDs
  have hwy := hsi (hdS _ hw) (hdS _ hy.1) mMB
  have aaS7 : y ∈ d (side false) := hwy ▸ hw
  have hint : d (side false) ∩ d (side false).rev = r := by
    generalize side false = b
    fin_cases b
    · simpa using hinter
    · simpa [inter_comm] using hinter
  exact hy.2 (hint.subset ⟨aaS7,hy.1⟩)
theorem aaSj
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R S : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e S)
    (d : Fin 2 → Set V3) {r : Set V3}
    (hd : ∀ b, c8 (ℝ × ℝ) (d b) r)
    (oL : d 0 ∪ d 1 = Sphere) (hinter : d 0 ∩ d 1 = r)
    (sW : P.map '' (Rim ×ˢ J) ⊆ S)
    (hcenter : P.map '' (Rim ×ˢ {(0 : ℝ)}) = s.map '' r)
    (hopen : IsOpen ((Subtype.val : S → X) ⁻¹'
      (P.map '' (Rim ×ˢ Ioo (-(1/2 : ℝ)) (1/2))))) :
    ∃ side : Bool → Fin 2, side false ≠ side true ∧
      (∀ b, P.map '' (Rim ×ˢ (if b then Ioc (0 : ℝ) (1/2) else Ico (-(1/2 : ℝ)) 0))
        ⊆ (s.map '' d (side b)) \ (s.map '' r)) ∧
      ∀ b, (P.map '' (Rim ×ˢ J)) ∩ (s.map '' d (side b)) =
        P.map '' (Rim ×ˢ (if b then Icc (0 : ℝ) (1/2) else Icc (-(1/2 : ℝ)) 0)) := by
  obtain ⟨side,hneq,kH⟩ := P.aaS6 s d hd
    oL hinter sW hcenter hopen
  have hdS (b : Fin 2) : d b ⊆ Sphere := by
    fin_cases b
    · exact subset_union_left.trans oL.subset
    · exact subset_union_right.trans oL.subset
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have hint : d (side false) ∩ d (side true) = r := by
    generalize side false = a at hneq ⊢
    generalize side true = b at hneq ⊢
    fin_cases a <;> fin_cases b <;> simp_all [inter_comm]
  have aar : (s.map '' d (side false)) ∩ (s.map '' d (side true)) = s.map '' r := by
    rw [←image_inter_on (fun x hx y hy hxy => hsi (hdS _ hx) (hdS _ hy) hxy),hint]
  refine ⟨side,hneq,kH,?_⟩
  intro b
  apply Subset.antisymm
  · rintro y ⟨⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩,hy⟩
    refine ⟨(x,t),⟨hx,?_⟩,rfl⟩
    cases b
    · refine ⟨ht.1,le_of_not_gt (fun hpos => ?_)⟩
      have hh := kH true ⟨(x,t),⟨hx,hpos,ht.2⟩,rfl⟩
      exact hh.2 (aar.subset ⟨hy,hh.1⟩)
    · refine ⟨le_of_not_gt (fun hneg => ?_),ht.2⟩
      have hh := kH false ⟨(x,t),⟨hx,ht.1,hneg⟩,rfl⟩
      exact hh.2 (aar.subset ⟨hh.1,hy⟩)
  · rintro y ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    refine ⟨⟨(x,t),⟨hx,?_⟩,rfl⟩,?_⟩
    · cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at ht <;>
        constructor <;> linarith [ht.1,ht.2]
    · by_cases ht0 : t = 0
      · exact image_mono (hd (side b)).1 (hcenter.subset ⟨(x,t),⟨hx,ht0⟩,rfl⟩)
      · apply (kH b _).1
        refine ⟨(x,t),⟨hx,?_⟩,rfl⟩
        cases b
        · exact ⟨ht.1,lt_of_le_of_ne ht.2 ht0⟩
        · exact ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Source" => SProd.sprod Disk (Icc (-1 : ℝ) 1)
theorem aaTc
    {X E ι : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hP : MapsTo P.map Source (g '' K.space)) :
    ∃ f : V2 × ℝ → E, fF f Source ∧ InjOn f Source ∧
      MapsTo f Source K.space ∧ (∀ z ∈ Source, g (f z) = P.map z) ∧
      (∀ A : Set (V2 × ℝ), A ⊆ Source → f '' A = K.space ∩ g ⁻¹' (P.map '' A)) ∧
      ∀ (b : Bool) (D r : Set E), c8 V2 D r → D ⊆ K.space →
        (g '' D) ∩ P.wR = P.aw0 b →
        let I := if b then Icc (0 : ℝ) (1/2) else Icc (-(1/2 : ℝ)) 0
        let t := if b then (1/2 : ℝ) else -(1/2)
        let C := (Disk ×ˢ {(0 : ℝ)}) ∪ (Rim ×ˢ I)
        ∃ H : (D ∪ f '' C : Set E) ≃ₜ (D ∪ f '' (Disk ×ˢ {t}) : Set E), H.f8 ∧
          (∀ x : D, (H ⟨x,Or.inl x.property⟩ : E) = x) ∧
          (∀ x : (D ∪ f '' C : Set E), (H x : E) ∈ D ↔ (x : E) ∈ D) := by
  obtain ⟨f,hf,hfi,hfK,hfg,o7,bxN⟩ :=
    P.aaSg he K hK hg hgi hP
  refine ⟨f,hf,hfi,hfK,hfg,o7,?_⟩
  intro b D r hD hDK kS
  let I := if b then Icc (0 : ℝ) (1/2) else Icc (-(1/2 : ℝ)) 0
  let t := if b then (1/2 : ℝ) else -(1/2)
  let C := (Disk ×ˢ {(0 : ℝ)}) ∪ (Rim ×ˢ I)
  let T := Disk ×ˢ {t}
  let Q := Rim ×ˢ {t}
  have ht : t ∈ Icc (-(1/2 : ℝ)) (1/2) := by cases b <;> norm_num [t]
  have a1B : Q ⊆ Source := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    refine ⟨sphere_subset_closedBall hx,?_⟩
    rw [show u = t from hu]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hQC : Q ⊆ C := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    refine Or.inr ⟨hx,?_⟩
    rw [show u = t from hu]
    cases b <;> norm_num [t,I]
  have hQT : Q ⊆ T := prod_mono sphere_subset_closedBall (Subset.refl _)
  have h9O : C ⊆ Disk ×ˢ Icc (-(1/2 : ℝ)) (1/2) := by
    rintro ⟨x,u⟩ (⟨hx,hu⟩ | ⟨hx,hu⟩)
    · exact ⟨hx,by rw [show u = 0 from hu]; norm_num⟩
    · refine ⟨sphere_subset_closedBall hx,?_⟩
      cases b <;> dsimp [I] at hu <;> constructor <;> linarith [hu.1,hu.2]
  have aaTj : T ⊆ Disk ×ˢ Icc (-(1/2 : ℝ)) (1/2) := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    exact ⟨hx,by simpa only [show u = t from hu] using ht⟩
  have aaTk : Disk ×ˢ Icc (-(1/2 : ℝ)) (1/2) ⊆ Source := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    exact ⟨hx,by constructor <;> linarith [hu.1,hu.2]⟩
  have hDQ : f '' Q ⊆ D := by
    intro x hx
    have hx' := (o7 Q a1B).subset hx
    have aLX : g x ∈ P.aw0 b := hx'.2
    obtain ⟨y,hy,hyx⟩ := (kS.symm.subset aLX).1
    exact (hgi (hDK hy) hx'.1 hyx) ▸ hy
  have hDA (A : Set (V2 × ℝ))
      (hA : A ⊆ Disk ×ˢ Icc (-(1/2 : ℝ)) (1/2)) (hQA : Q ⊆ A) :
      D ∩ f '' A = f '' Q := by
    apply Subset.antisymm
    · rintro x ⟨hxD,hxA⟩
      have hx' := (o7 A (hA.trans aaTk)).subset hxA
      have aLX : g x ∈ P.aw0 b :=
        kS.subset ⟨mem_image_of_mem g hxD,image_mono hA hx'.2⟩
      exact (o7 Q a1B).symm.subset ⟨hDK hxD,aLX⟩
    · exact fun x hx => ⟨hDQ hx,image_mono hQA hx⟩
  have hDC := hDA C h9O hQC
  have hDT := hDA T aaTj hQT
  obtain ⟨_,_,H,hH,auH⟩ := bxN b
  have hid : (Homeomorph.refl D).f8 := by
    obtain ⟨A,_,hA,hAs,_,_⟩ := hD.aN8
    exact ⟨id,⟨A,hA,hAs,A.wY (ContinuousAffineMap.id ℝ E)⟩,
      fun _ => rfl⟩
  obtain ⟨G,hG,efc,hGH⟩ := (Homeomorph.refl D).a8h H hid hH
    (by
      intro x
      change (x : E) ∈ f '' C ↔ (x : E) ∈ f '' T
      constructor
      · intro hx
        exact (hDT.symm.subset (hDC.subset ⟨x.property,hx⟩)).2
      · intro hx
        exact (hDC.symm.subset (hDT.subset ⟨x.property,hx⟩)).2)
    (by
      intro x hxD hxC
      exact (auH ⟨x,hxC⟩ (hDC.subset ⟨hxD,hxC⟩)).symm)
  refine ⟨G,hG,efc,?_⟩
  intro x
  constructor
  · intro hx
    have heq : G ⟨(G x : E),Or.inl hx⟩ = G x := Subtype.ext (efc ⟨G x,hx⟩)
    have := congrArg Subtype.val (G.injective heq)
    exact this ▸ hx
  · intro hx
    have heq : (G x : E) = x := efc ⟨x,hx⟩
    exact heq.symm ▸ hx
end PoincareMT.aY.uY
end
section
open Set Geometry
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
theorem rqU {ι κ : Type*}
    {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (theta : ℝ) (g : C(X0, X0))
    (ao3 : ∀ x : X0, g x = q5 phi x ∨
      g x = cp6 theta (q5 phi x)) :
    aa8 e d (bNH g) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  have hempty : aIT e d (bNH g) ∅ :=
    jw.congr_mono isOpen_empty (empty_subset _) (fun _ hx => hx.elim)
  apply ejj (E := V3) e d
    (bNH g) hempty
  intro x _
  obtain ⟨i, j, K, V, f, hK, hV, hxV, _, hVi, hVK, hKt, _, _, _⟩ :=
    jw.coordinates x (mem_univ x)
  let q : V3 → R0 := fun z =>
    ⟨(e i).symm z, br7.symm.subset (mem_univ _)⟩
  have hq : Qg q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      ((e i).symm.continuousOn.mono hKt)
  have hi : Topology.IsEmbedding (fun z : K.space => (e i).symm z) :=
    (e i).symm.isEmbedding_restrict.comp (Topology.IsEmbedding.inclusion hKt)
  have hiq : Topology.IsEmbedding (fun z : K.space => q z) :=
    hi.codRestrict R0 (fun _ => br7.symm.subset (mem_univ _))
  have hxK : e i x ∈ K.space := hVK ⟨x, hxV, rfl⟩
  let z : K.space := ⟨e i x, hxK⟩
  have hqz : q z = x := Subtype.ext ((e i).left_inv (hVi hxV))
  have cpi : V ⊆ range (fun z : K.space => q z) := by
    intro y hy
    exact ⟨⟨e i y, hVK ⟨y, hy, rfl⟩⟩, Subtype.ext ((e i).left_inv (hVi hy))⟩
  have akv : e5 e (fun z => (q z : X0)) K.space :=
    cwN K hK
      ((K.wY (ContinuousAffineMap.id ℝ V3)).afb hK) i hKt
  have h₀ := jw.cWY K hK akv
  have h₁ := hd.kpI theta h₀
  have hg : e5 d (fun z => g (q z)) K.space :=
    h₀.ejv hd.domain.cover hd.domain.compatible K hK h₁
      (g.continuous.comp_continuousOn akv.continuousOn)
      (fun z _ => ao3 (q z))
  exact ⟨K, q, z, hK, hq, hiq, hqz,
    Filter.mem_of_superset (hV.mem_nhds hxV) cpi, akv, hg⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem ab0z
    (p : (T.marked 2).vertices) {s : Finset (T.index → ℝ × V3)}
    (hps : (p : T.index → ℝ × V3) ∈ s) (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 2) :
    c8 (ℝ × ℝ) (T.ad3 s ∩ {x | T.height p x ≤ 0})
        ((T.ak6 s ∩ {x | T.height p x ≤ 0}) ∪
          (T.ad3 s ∩ (T.marked 2).space)) ∧
      c8 (ℝ × ℝ) (T.ad3 s ∩ {x | 0 ≤ T.height p x})
        ((T.ad3 s ∩ (T.marked 2).space) ∪
          (T.ak6 s ∩ {x | 0 ≤ T.height p x})) ∧
      ∃ t ∈ (T.marked 2).faces, ∃ u ∈ T.ambient.faces, ∃ v ∈ T.ambient.faces,
        s ⊆ t ∧ t.card = 3 ∧ t ⊆ u ∧ t ⊆ v ∧ u.card = 4 ∧ v.card = 4 ∧
        u.centroid ℝ id ∈ T.ak6 s ∧
        v.centroid ℝ id ∈ T.ak6 s ∧
        T.height p (u.centroid ℝ id) < 0 ∧ 0 < T.height p (v.centroid ℝ id) := by
  have hball := T.e3Y p hps hs hscard
  obtain ⟨a, z, haz, hW, lW⟩ := T.gbp hs hscard
  have hzero : T.ad3 s ∩ {x | T.height p x = 0} =
      T.ad3 s ∩ (T.marked 2).space := by
    ext x
    exact and_congr_right (fun hx => T.cpQ p hps hx)
  have ajO : T.ak6 s ∩ {x | T.height p x = 0} = {a, z} := by
    calc
      T.ak6 s ∩ {x | T.height p x = 0} =
          T.ak6 s ∩ (T.marked 2).space := by
        ext x
        exact and_congr_right (fun hx =>
          T.cpQ p hps (hball.1 hx))
      _ = {a, z} := lW
  obtain ⟨t, ht, hst, htc⟩ := T.gW1 hs
  obtain ⟨u, hu, v, hv, htu, htv, huc, hvc, gbZ, gb0, hun, hvp⟩ :=
    T.m3Q p hps hs hscard ht htc hst
  have ahw := hball.eiy (T.height p)
    (T.dZP p hps) hW haz hzero ajO
    ⟨u.centroid ℝ id, gbZ, hun⟩ ⟨v.centroid ℝ id, gb0, hvp⟩
  exact ⟨ahw.1, ahw.2, t, ht, u, hu, v, hv, hst, htc, htu, htv,
    huc, hvc, gbZ, gb0, hun, hvp⟩
end PoincareMT.aY.aoJ
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
variable {E X ι : Type*} [Qd E] [Qe ℝ E]
  [Qb X] [T2Space X] [PreconnectedSpace X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem rn5 (P : uY e R j)
    (hK : Qc P.vY)
    (cW : frontier P.vY = (frontier R \ P.acw) ∪ P.agy)
    (sph : oG e (frontier P.vY))
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (HB : L.space ≃ₜ frontier P.vY) (c : E × ℝ → X)
    (hc : e5 e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    (lU : MapsTo c (L.space ×ˢ I) P.vY)
    (hbase : ∀ z : L.space, c ((z : E), 0) = HB z)
    (kZ : ∀ z : (L.space ×ˢ I : Set (E × ℝ)),
      c z ∈ frontier P.vY ↔ (z : E × ℝ).2 = 0)
    {δ : ℝ} (hδ : 0 < δ) (aqC : δ ≤ 1 / 2)
    (hopen : ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      IsOpen ((Subtype.val : P.vY → X) ⁻¹' (c '' (L.space ×ˢ Ico 0 ε))))
    {Db : Set X} (b : adW e Db (c '' (L.space ×ˢ {δ / 2})))
    (ejI : Db ⊆ R) (cxk : c '' (L.space ×ˢ {δ / 2}) ⊆ interior P.vY) :
    Db = P.vY \ (c '' (L.space ×ˢ Ico 0 (δ / 2))) ∧
      Nonempty (adW e (P.vY \ (c '' (L.space ×ˢ Ico 0 (δ / 2))))
        (c '' (L.space ×ˢ {δ / 2}))) := by
  obtain ⟨_, hC, _⟩ := sph.ab08 hK L hL HB c hc hi lU hbase kZ
    hδ aqC hopen
  have hBC := P.ab09 cW sph L hL HB c hc hi lU hbase
    (half_pos hδ) (by linarith) b ejI cxk
  have bQU : IsConnected L.space := isConnected_iff_connectedSpace.mpr
    (HB.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp sph.isConnected))
  have hinj : InjOn c (L.space ×ˢ I) := by
    intro z hz w hw heq
    have h : (⟨z, hz⟩ : (L.space ×ˢ I : Set (E × ℝ))) = ⟨w, hw⟩ := hi.injective heq
    exact congrArg Subtype.val h
  have ab1a := (ab1b c lU kZ (by linarith : δ ≤ 1)
    (hopen δ hδ le_rfl)).1
  have heq := b.ab1d c bQU hc.continuousOn hinj
    (half_pos hδ) (by linarith : δ / 2 < δ) (by linarith : δ ≤ 1) ab1a hBC hC
  exact ⟨heq, ⟨heq ▸ b⟩⟩
end PoincareMT.aY.uY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem rs8
    {ι : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (phi eta : C(H0, H0)) {R A : Set X0} (hA : IsClosed A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 eta x = q5 phi x)
    {cut a b theta : ℝ} (ha : cut < a) (hab : a < b) (hb : b < cut + p)
    (lX : theta ∈ ({a, b} : Set ℝ))
    (hreg : bEk e R phi (theta : C0))
    {x : X0} (hx : x ∈ (R ∩ wM eta ⁻¹' {(theta : C0)}) ∩ frontier R) :
    let N := R ∩ wM eta ⁻¹' AddCircle.nV p a b
    let S := R ∩ wM eta ⁻¹' {(theta : C0)}
    ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w v : V3) (G : OpenPartialHomeomorph X0 V3),
      psi.contLinear w = 1 ∧ psi.contLinear v = 0 ∧ lambda.contLinear v = 1 ∧
      x ∈ G.source ∧ psi (G x) = 0 ∧
      (∀ i, (e i).symm.trans G ∈ jz V3) ∧
      (∀ y ∈ G.source, y ∈ N ↔ 0 ≤ psi (G y)) ∧
      (∀ y ∈ G.source, y ∈ N ∩ frontier R ↔ psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
      ∀ y ∈ G.source, y ∈ S ↔ psi (G y) = 0 ∧ lambda (G y) ≤ 0 := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  have hxA : x ∉ A := fun h => hx.2.2 (hAR h)
  have bvl (y : X0) (hy : y ∉ A) :
      wM eta y = wM phi y := by
    rw [bnI, bnI, nT y hy]
  have hxq : wM phi x = (theta : C0) :=
    (bvl x hxA).symm.trans hx.1.2
  obtain ⟨d, psi, ell, u, v, T, hd, hpu, hlv, hpv, hxT, hlx, hpx, hT, hR, hB, hq, _⟩ :=
    hreg.2 ⟨x, hx.1.1⟩ hx.2 hxq
  let T' := T.restrOpen Aᶜ hA.isOpen_compl
  have hT' (i : ι) : (e i).symm.trans T' ∈ jz V3 :=
    (e i).blG T (hT i) hA.isOpen_compl
  have hq' (y : R) (hy : (y : X0) ∈ T'.source) :
      wM eta y = ((ell (T' y) + d : ℝ) : C0) := by
    rw [bvl y hy.2]
    exact hq y hy.1
  obtain ⟨lambda, v', G, c4G, gcO, hxG, _, hpG, hG, _, hGN, hGO, hGS⟩ :=
    acr.m7V
      e p (fun y : R => wM eta y) ha hab hb lX hd
      psi ell u v T' hpu hlv hpv ⟨hxT, hxA⟩ hpx hlx hT'
      (fun y hy => hR y hy.1) (fun y hy => hB y hy.1) hq'
  refine ⟨psi, lambda, u, v', G, hpu, c4G, gcO, hxG, hpG, hG, ?_, ?_, ?_⟩
  · intro y hy
    exact (show (y ∈ R ∧ wM eta y ∈ AddCircle.nV p a b) ↔
      (∃ _hy : y ∈ R, wM eta y ∈ AddCircle.nV p a b) from
        ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h, hq⟩ => ⟨h, hq⟩⟩).trans (hGN y hy)
  · intro y hy
    apply Iff.trans _ (hGO y hy)
    exact ⟨fun h => ⟨h.2, h.1.1, h.1.2⟩, fun ⟨hB, hR, hq⟩ => ⟨⟨hR, hq⟩, hB⟩⟩
  · intro y hy
    exact (show (y ∈ R ∧ wM eta y = (theta : C0)) ↔
      (∃ _hy : y ∈ R, wM eta y = (theta : C0)) from
        ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h, hq⟩ => ⟨h, hq⟩⟩).trans (hGS y hy)
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab82
    (phi psi : C(H0, H0)) {R A : Set X0} (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    (theta : C0) :
    frontier R ∩ wM psi ⁻¹' {theta} =
      frontier R ∩ wM phi ⁻¹' {theta} := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  apply and_congr_right
  intro hx
  rw [bnI, bnI,
    nT x (fun hxA => hx.2 (hAR hxA))]
theorem rto
    (phi psi : C(H0, H0)) {R A : Set X0} (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    (theta : C0)
    (hcover : Ql (bnJ phi (frontier R) theta)) :
    Ql (bnJ psi (frontier R) theta) := by
  let H := Homeomorph.setCongr
    (ab82 phi psi hAR nT theta)
  convert hcover.comp_homeomorph H using 1
  funext x
  simp only [Function.comp_apply]
  rw [i1h, i1h]
  change (Q0 (q5 psi x)).1.1 = (Q0 (q5 phi x)).1.1
  rw [nT x (fun hxA => x.property.1.2 (hAR hxA))]
theorem ab83
    (phi psi : C(H0, H0)) {R A : Set X0} (hR : IsClosed R) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    (theta : C0)
    (hcover : Ql (bnJ phi (frontier R) theta))
    {S : Set X0} (hS : S ⊆ R ∩ wM psi ⁻¹' {theta})
    (xO : ∀ x ∈ S, connectedComponentIn
      (R ∩ wM psi ⁻¹' {theta}) x = S)
    (x : S) (hx : (x : X0) ∈ frontier R) : Nontrivial (Qj S x) := by
  have ab84 := rto
    phi psi hAR nT theta hcover
  let y : ↥(frontier R ∩ wM psi ⁻¹' {theta}) :=
    ⟨x, hx, (hS x.property).2⟩
  let : Nontrivial (Qj (R ∩ wM psi ⁻¹' {theta} : Set X0)
      ((ContinuousMap.inclusion hS) x)) :=
    (ab8L psi hR theta ab84 y).2
  exact (FundamentalGroup.abYb hS xO x).nontrivial
theorem ab8x
    (phi psi : C(H0, H0)) {R A : Set X0} (hR : IsClosed R) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    (theta : C0)
    (hcover : Ql (bnJ phi (frontier R) theta))
    {S : Set X0} (hS : S ⊆ R ∩ wM psi ⁻¹' {theta})
    (xO : ∀ x ∈ S, connectedComponentIn
      (R ∩ wM psi ⁻¹' {theta}) x = S)
    (iK4 : (S ∩ frontier R).Nonempty) :
    ∃ x : S, (x : X0) ∈ frontier R ∧ Nontrivial (Qj S x) := by
  obtain ⟨x, hxS, hxR⟩ := iK4
  exact ⟨⟨x, hxS⟩, hxR, ab83
    phi psi hR hAR nT theta hcover hS xO ⟨x, hxS⟩ hxR⟩
end PoincareMT.aY
end
section
open Set Geometry wZ
open scoped BigOperators
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
theorem ab7d
    {X ι η : Type*} [Qb X] [T2Space X] [CompactSpace X] [Fintype η]
    (e : ι → Qa X V3)
    {R : Set X} (heR : j3 e R)
    (j : η → (ℝ × ℝ) → X) (hj : ∀ i, e5 e (j i) Ann)
    (hji : ∀ i, Topology.IsEmbedding (fun z : Ann => j i z))
    (hjR : ∀ i, MapsTo (j i) Ann R)
    (lW : ∀ i, ∀ z : Ann,
      depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔ j i z ∈ frontier R)
    (hdis : Pairwise (fun i k => Disjoint (j i '' Ann) (j k '' Ann)))
    (w : η → (ℝ × ℝ) → V3) (hw : ∀ i, fF (w i) Ann)
    (hw1 : ∀ i, ∀ x ∈ Ann, w i x 1 = 0)
    (ara : ∀ i, ∀ z : Ann,
      depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 → w i z = 0) :
    ∃ W : C(X, V3),
      (∀ i, k7 (W ∘ (e i).symm) (e i).target) ∧
      (∀ i, ∀ z : Ann, W (j i z) = w i z) ∧
      (∀ x ∉ interior R, W x = 0) ∧ (∀ x, W x 1 = 0) := by
  classical
  let S (i : η) := j i '' Ann
  have hS (i : η) : Qc (S i) :=
    (hw i).isCompact.image_of_continuousOn (hj i).continuousOn
  let U (i : η) := (⋃ k : {k : η // k ≠ i}, S k)ᶜ
  have hU (i : η) : IsOpen (U i) :=
    (isClosed_iUnion_of_finite (fun k : {k : η // k ≠ i} => (hS k).isClosed)).isOpen_compl
  have hjU (i : η) (z : Ann) : j i z ∈ U i := by
    intro hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    exact disjoint_left.mp (hdis k.property.symm) ⟨z, z.property, rfl⟩ hk
  have hex (i : η) := ab7e
    e heR (hj i) (hji i) (hjR i) (lW i) (w i) (hw i) (hw1 i) (ara i)
    (U i) (hU i) (hjU i)
  choose V eEy gdr ctW hV1 cGu hVU using hex
  let W : C(X, V3) := ∑ i, V i
  have hW (x : X) : W x = ∑ i, V i x := by simp [W]
  have gOV (i k : η) (hik : k ≠ i) (z : Ann) : V k (j i z) = 0 := by
    apply hVU k
    intro hx
    exact hx (mem_iUnion.mpr ⟨⟨i, hik.symm⟩, ⟨z, z.property, rfl⟩⟩)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro a
    apply k7.pi (e a).open_target
    intro k
    have jU (i : η) : k7
        (fun z => V i ((e a).symm z) k) (e a).target := by
      have h := (adV
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).toContinuousAffineMap
        isOpen_univ).comp (eEy i a)
      rw [preimage_univ, inter_univ] at h
      exact h.congr (fun _ _ => rfl)
    have hsum := mPZ Finset.univ (e a).open_target
      (fun i z => V i ((e a).symm z) k) (fun i _ => jU i)
    apply hsum.congr
    intro z _
    simp [W]
  · intro i z
    rw [hW, Finset.sum_eq_single i]
    · exact gdr i z
    · intro k _ hki
      exact gOV i k hki z
    · simp
  · intro x hx
    rw [hW]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hxR : x ∈ R
    · exact ctW i x ⟨subset_closure hxR, hx⟩
    · exact cGu i x hxR
  · intro x
    rw [hW]
    simp only [Finset.sum_apply, hV1, Finset.sum_const_zero]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem kpX
    {X ι : Type*} [Qb X] [T2Space X] [Nonempty X]
    (e : ι → Qa X V3) (hX : Qc (univ : Set X))
    {R S M : Set X} (he : j3 e R) (hS : Qc S)
    (hlocal : ∀ x ∈ S, ∃ T : Qa X V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ M ↔ psi (T y) = 0)) :
    ∃ (s : Finset (univ : Set X)) (F : X → (s → ℝ × V3))
      (K B : SimplicialComplex ℝ (s → ℝ × V3)) (g : (s → ℝ × V3) → X),
      Qf F ∧ Function.Injective F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧ B ≤ K ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ B.vertices) → t ∈ B.faces) ∧
      K.space = F '' S ∧ B.space = F '' (S ∩ M) ∧
      e5 e g K.space ∧ InjOn g K.space ∧
      (∀ z ∈ K.space, F (g z) = z) ∧ g '' K.space = S ∧
      (∀ t ∈ K.faces, ∃ q ∈ K.faces, q.card = 3 ∧ t ⊆ q) ∧
      (∀ t ∈ K.faces, t.card = 2 →
        {q : Finset (s → ℝ × V3) | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard =
          if t ∈ B.faces then 1 else 2) ∧
      (∀ v ∈ K.vertices, IsConnected (K.link v).space) ∧
      asa B.space := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨s, F, N, A, G, hN, mLI, _, hA, hFc, hF, hG, r8⟩ :=
    OpenPartialHomeomorph.dgH
      e he.compatible he.cover hX isOpen_univ (subset_univ _)
  have hXN : (univ : Set X) ⊆ N := mLI.trans interior_subset
  have afAD : N = univ := Set.Subset.antisymm (subset_univ _) hXN
  have hFN : Function.Injective F := by
    intro x y hxy
    have hGG : G ⟨x, hXN (mem_univ _)⟩ = G ⟨y, hXN (mem_univ _)⟩ := by
      apply Subtype.ext
      rw [hG, hG]
      exact hxy
    exact congrArg Subtype.val (G.injective hGG)
  have hAs : A.space = F '' N := by
    ext z
    constructor
    · intro hz
      exact ⟨G.symm ⟨z, hz⟩, (G.symm ⟨z, hz⟩).property,
        (hG (G.symm ⟨z, hz⟩)).symm.trans
          (congrArg Subtype.val (G.apply_symm_apply ⟨z, hz⟩))⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hG ⟨x, hx⟩]
      exact (G ⟨x, hx⟩).property
  have abp : ∀ x ∈ S,
      ∃ (T : Qa X V3) (V : Set X)
        (cuts marks : Finset (V3 →ᵃ[ℝ] ℝ)),
        IsOpen V ∧ x ∈ V ∧ V ⊆ T.source ∧
        (∀ i, (e i).symm.trans T ∈ jz V3) ∧
        (∀ y ∈ V, y ∈ S ↔ ∀ a ∈ cuts, a (T y) ≤ 0) ∧
        ∀ y ∈ V, y ∈ M ↔ ∀ a ∈ marks, a (T y) ≤ 0 := by
    intro x hx
    obtain ⟨T, hxT, lV, ayi⟩ := hlocal x hx
    rcases ayi with ⟨ell, _, _, adH, hdis⟩ |
      ⟨ell, psi, _, _, _, _, _, kF, hmark⟩
    · refine ⟨T, T.source, {ell.toAffineMap, -ell.toAffineMap},
        {AffineMap.const ℝ V3 (1 : ℝ)}, T.open_source, hxT, Subset.rfl, lV, ?_, ?_⟩
      · intro y hy
        rw [adH y hy]
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        change ell (T y) = 0 ↔ ell (T y) ≤ 0 ∧ -ell (T y) ≤ 0
        rw [neg_nonpos]
        exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
      · intro y hy
        have hyM : y ∉ M := fun h => disjoint_left.mp hdis hy h
        simp [hyM]
    · refine ⟨T, T.source, {ell.toAffineMap, -ell.toAffineMap, -psi.toAffineMap},
        {psi.toAffineMap, -psi.toAffineMap}, T.open_source, hxT, Subset.rfl, lV, ?_, ?_⟩
      · intro y hy
        rw [kF y hy]
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        change (ell (T y) = 0 ∧ 0 ≤ psi (T y)) ↔
          ell (T y) ≤ 0 ∧ -ell (T y) ≤ 0 ∧ -psi (T y) ≤ 0
        simp only [neg_nonpos]
        exact ⟨fun h => ⟨h.1.le, h.1.ge, h.2⟩,
          fun h => ⟨le_antisymm h.1 h.2.1, h.2.2⟩⟩
      · intro y hy
        rw [hmark y hy]
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        change psi (T y) = 0 ↔ psi (T y) ≤ 0 ∧ -psi (T y) ≤ 0
        rw [neg_nonpos]
        exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
  obtain ⟨P, Q, hP, hQ, hPs, hQs⟩ :=
    acr.mLJ e he.cover hF hS
      hFN.injOn abp
  have hPA : P.space ⊆ A.space := by
    rw [hPs, hAs]
    exact image_mono ((subset_univ S).trans hXN)
  have hQP : Q.space ⊆ P.space := by rw [hQs, hPs]; exact image_mono inter_subset_left
  by_cases eoB : Nonempty X
  · let xN : N := ⟨Classical.choice eoB, hXN (mem_univ _)⟩
    obtain ⟨g0, hgc, hg0, abw⟩ :=
      c4w e A hA G F (Subset.refl N) xN hG r8
    let g : (s → ℝ × V3) → X := fun z => g0 z
    have hFg (z : s → ℝ × V3) (hz : z ∈ A.space) : F (g z) = z := by
      change F (g0 z) = z
      rw [hg0 ⟨z, hz⟩, ← hG (G.symm ⟨z, hz⟩), G.apply_symm_apply]
    let : CompactSpace S := isCompact_iff_compactSpace.mp hS
    let HS : S ≃ₜ P.space :=
      (Continuous.homeoOfEquivCompactToT2
        (f := Equiv.Set.imageOfInjOn F S hFN.injOn)
        ((hFc.comp continuous_subtype_val).subtype_mk _)).trans (Homeomorph.setCongr hPs.symm)
    have hHS (x : S) : (HS x : s → ℝ × V3) = F x := rfl
    have dIr (z : P.space) : (HS.symm z : X) = g z := by
      apply hFN
      have hval : F (HS.symm z) = (z : s → ℝ × V3) :=
        (hHS (HS.symm z)).symm.trans (congrArg Subtype.val (HS.apply_symm_apply z))
      exact hval.trans (hFg z (hPA z.property)).symm
    have hgP : e5 e g P.space := abw.restrict_finite P hP hPA
    have hQM (z : s → ℝ × V3) (hz : z ∈ P.space) : g z ∈ M ↔ z ∈ Q.space := by
      rw [hQs]
      have hgS : g z ∈ S := by rw [← dIr ⟨z, hz⟩]; exact (HS.symm ⟨z, hz⟩).property
      constructor
      · intro hzM
        exact ⟨g z, ⟨hgS, hzM⟩, hFg z (hPA hz)⟩
      · rintro ⟨x, hx, hFx⟩
        have hxg := hFN (hFx.trans (hFg z (hPA hz)).symm)
        exact hxg ▸ hx.2
    obtain ⟨K, B, hK, hKP, hBK, hBs, kL, hpure, aKZ, abz, bYG⟩ :=
      ab7y
        e P Q hP hQ hQP HS.symm g dIr hgP hQM hlocal
    have hKsub : K.space ⊆ A.space := hKP.aaN.subset.trans hPA
    refine ⟨s, F, K, B, g, hFc, hFN, hF, hK, hBK, kL,
      hKP.aaN.trans hPs, hBs.trans hQs,
      abw.restrict_finite K hK hKsub, ?_, fun z hz => hFg z (hKsub hz), ?_, ?_,
      aKZ, abz, bYG⟩
    · intro z hz w hw hzw
      exact (hFg z (hKsub hz)).symm.trans ((congrArg F hzw).trans (hFg w (hKsub hw)))
    · apply Subset.antisymm
      · rintro x ⟨z, hz, rfl⟩
        rw [← dIr ⟨z, hKP.aaN ▸ hz⟩]
        exact (HS.symm ⟨z, hKP.aaN ▸ hz⟩).property
      · intro x hx
        refine ⟨HS ⟨x, hx⟩, hKP.aaN.symm ▸ (HS ⟨x, hx⟩).property, ?_⟩
        have h := dIr (HS ⟨x, hx⟩)
        simpa only [HS.symm_apply_apply] using h.symm
    · intro t ht
      obtain ⟨q, hq, htq, hqc⟩ := hpure t ht
      exact ⟨q, hq, hqc, htq⟩
  · exact False.elim (eoB inferInstance)
open Classical in
theorem naf
    {X ι : Type*} [Qb X] [T2Space X] [Nonempty X]
    (e : ι → Qa X V3) (hX : Qc (univ : Set X))
    {R S M : Set X} (he : j3 e R) (hS : Qc S)
    (hlocal : ∀ x ∈ S, ∃ T : Qa X V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ M ↔ psi (T y) = 0)) :
    ∃ (s : Finset (univ : Set X)) (F : X → (s → ℝ × V3))
      (K B : SimplicialComplex ℝ (s → ℝ × V3)) (g : (s → ℝ × V3) → X),
      Qf F ∧ Function.Injective F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧ B ≤ K ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ B.vertices) → t ∈ B.faces) ∧
      K.space = F '' S ∧ B.space = F '' (S ∩ M) ∧
      e5 e g K.space ∧ InjOn g K.space ∧
      (∀ z ∈ K.space, F (g z) = z) ∧ g '' K.space = S ∧
      (∀ t ∈ K.faces, ∃ q ∈ K.faces, q.card = 3 ∧ t ⊆ q) ∧
      (∀ t ∈ K.faces, t.card = 2 →
        {q : Finset (s → ℝ × V3) | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard =
          if t ∈ B.faces then 1 else 2) ∧
      ∀ v ∈ K.vertices, IsConnected (K.link v).space := by
  obtain ⟨s, F, K, B, g, hFc, hFi, hF, hK, hBK, kL, hKs, hBs,
    hPL, hgi, hfg, hgs, hpure, aKZ, abz, _⟩ :=
    kpX e hX he hS hlocal
  exact ⟨s, F, K, B, g, hFc, hFi, hF, hK, hBK, kL, hKs, hBs,
    hPL, hgi, hfg, hgs, hpure, aKZ, abz⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
theorem bEk.gdl
    {ι : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {R : Set X0} {phi : C(H0, H0)} {theta : C0}
    (hreg : bEk e R phi theta)
    (x : X0) (hx : x ∈ R ∩ wM phi ⁻¹' {theta}) :
    let S := R ∩ wM phi ⁻¹' {theta}
    ∃ T : OpenPartialHomeomorph X0 V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source (frontier R)) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ frontier R ↔ psi (T y) = 0) := by
  classical
  let S := R ∩ wM phi ⁻¹' {theta}
  let x' : R := ⟨x, hx.1⟩
  by_cases hxB : x ∈ frontier R
  · obtain ⟨a, psi, ell, u, v, T, _, hu, hv, huv, hxT, _, _, lV,
      wD, hmark, _, oW⟩ := hreg.2 x' hxB hx.2
    refine ⟨T, hxT, lV, Or.inr ⟨ell, psi, u, v, hu, hv, huv, ?_, hmark⟩⟩
    intro y hy
    constructor
    · intro hyS
      exact ⟨(oW ⟨y, hyS.1⟩ hy).mp hyS.2, (wD y hy).mp hyS.1⟩
    · rintro ⟨hz, hpos⟩
      have hyR := (wD y hy).mpr hpos
      exact ⟨hyR, (oW ⟨y, hyR⟩ hy).mpr hz⟩
  · obtain ⟨a, ell, v, T, _, hv, hxT, _, lV, _, oW⟩ := hreg.1 x' hx.2
    let B := T.restrOpen (interior R) isOpen_interior
    have aga : x ∈ interior R := (mem_interior_iff_notMem_frontier hx.1).mpr hxB
    refine ⟨B, ⟨hxT, aga⟩, ?_, Or.inl ⟨ell, v, hv, ?_, ?_⟩⟩
    · intro i
      apply (amL _).mpr
      exact ((amL _).mp (lV i)).mono
        ((e i).symm.trans B).open_source (fun _ hy => ⟨hy.1, hy.2.1⟩)
    · intro y hy
      have hyR := interior_subset hy.2
      exact ⟨fun hyS => (oW ⟨y, hyR⟩ hy.1).mp hyS.2,
        fun hz => ⟨hyR, (oW ⟨y, hyR⟩ hy.1).mpr hz⟩⟩
    · exact disjoint_interior_frontier.mono_left (fun _ hy => hy.2)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
private theorem rsU {Z : Set C0} (hZ : Z.Finite)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ p) (hlt : lo < hi) :
    ∃ t ∈ Ioo lo hi, (t : C0) ∉ Z := by
  have hinj : InjOn (fun t : ℝ => (t : C0)) (Ioo lo hi) := by
    intro x hx y hy hxy
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      (show x ∈ Ico 0 (0 + p) by constructor <;> linarith [hx.1, hx.2])
      (show y ∈ Ico 0 (0 + p) by constructor <;> linarith [hy.1, hy.2])).mp hxy
  obtain ⟨_, ⟨t, ht, rfl⟩, htZ⟩ := ((Ioo_infinite hlt).image hinj).exists_notMem_finite hZ
  exact ⟨t, ht, htZ⟩
theorem ab6R {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {R : Set X0} (he : j3 e R) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      let q := wM phi
      let N := R ∩ q ⁻¹' AddCircle.nV p a b
      IsCompact N ∧ j3 e N ∧
      frontier N = (N ∩ frontier R) ∪ (R ∩ q ⁻¹' {(a : C0), (b : C0)}) ∧
      Disjoint (R ∩ q ⁻¹' {(a : C0)}) (R ∩ q ⁻¹' {(b : C0)}) ∧
      ∀ theta ∈ ({a, b} : Set ℝ),
        bEk e R phi (theta : C0) := by
  classical
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  let q : C(R, C0) := (wM phi).comp
    ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨Z, hZ, l7⟩ :=
    ab6T e d hd phi jw he
  obtain ⟨a, ha, haZ⟩ := rsU hZ
    (by norm_num : (0 : ℝ) ≤ p / 4) (by norm_num : p / 3 ≤ p) (by norm_num)
  obtain ⟨b, hb, hbZ⟩ := rsU hZ
    (by norm_num : (0 : ℝ) ≤ 2 * p / 3) (by norm_num : 3 * p / 4 ≤ p) (by norm_num)
  have ha0 : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have hbp : b < p := by linarith [hb.2]
  have hreg (theta : ℝ) (lX : theta ∈ ({a, b} : Set ℝ)) :
      bEk e R phi (theta : C0) := by
    rcases lX with rfl | rfl
    · exact l7 _ haZ
    · exact l7 _ hbZ
  have hR : IsCompact R :=
    a09.of_isClosed_subset he.closed (subset_univ _)
  obtain ⟨hPL, cW⟩ := acr.koY e he hR p q
    ha0 hab hbp (fun theta ht x hx => by
      obtain ⟨d0, ell, v, T, hd0, hv, hxT, hzero, hT, oA, _⟩ := (hreg theta ht).1 x hx
      exact ⟨d0, ell, v, T, hd0, hv, hxT, hzero, hT, oA⟩)
    (fun theta ht x hxB hx => by
      obtain ⟨d0, psi, ell, u, v, T, hd0, hpu, hlv, hpv, hxT, hlx, hpx,
        hT, hTR, hTB, oA, _⟩ := (hreg theta ht).2 x hxB hx
      exact ⟨d0, psi, ell, u, v, T, hd0, hpu, hlv, hpv, hxT, hlx, hpx,
        hT, hTR, hTB, oA⟩)
  have himage (S : Set C0) : Subtype.val '' (q ⁻¹' S) =
      R ∩ wM phi ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hq⟩
      exact ⟨⟨x, hx⟩, hq, rfl⟩
  rw [himage] at hPL
  rw [himage, himage] at cW
  refine ⟨a, ha, b, hb, ?_, hPL, cW, ?_, hreg⟩
  · exact hR.inter_right
      ((AddCircle.br5 p a b).isClosed.preimage
        (wM phi).continuous)
  · apply disjoint_left.mpr
    intro x hx hy
    have hcoe : (a : C0) = (b : C0) := hx.2.symm.trans hy.2
    have haI : a ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith
    have hbI : b ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith
    exact (ne_of_lt hab) ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp hcoe)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem rsc
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (c : ℝ) (i : ι) :
    let A := AddCircle.openPartialHomeomorphCoe p c
    let q := aau phi
    k7 ((A.symm ∘ q) ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' (q ⁻¹' A.target)) := by
  intro A q
  let U := (e i).target ∩ (e i).symm ⁻¹' (q ⁻¹' A.target)
  have hU : IsOpen U := (e i).symm.continuousOn.isOpen_inter_preimage
    (e i).open_target (A.open_target.preimage q.continuous)
  let B : Set ℝ := ((↑) : ℝ → C0) ⁻¹' {(c : C0)}ᶜ
  have hB : IsOpen B := isClosed_singleton.isOpen_compl.preimage (AddCircle.continuous_mk' _)
  have hmod : k7 (toIcoMod (by norm_num : 0 < p) c) B :=
    gcM                         _ c hB (fun _ h => h)
  apply k7.locality
  intro z hz
  obtain ⟨K, w, hK, hxK, _, hw, hlift⟩ :=
    ab3Y e d hd phi jw
      ((e i).symm z) (e i) (fun j => jw.bh2.compatible j i)
        ((e i).map_target hz.1)
  have hzK : z ∈ interior K.space := by rwa [(e i).right_inv hz.1] at hxK
  let V := interior K.space ∩ U
  have hV : IsOpen V := isOpen_interior.inter hU
  have hwV : k7 w V :=
    (hw.afb hK).c4Q hV inter_subset_left
  have ejg (y : V3) (hy : y ∈ V) : q ((e i).symm y) = (w y : C0) := by
    have hyi : e i ((e i).symm y) = y := (e i).right_inv hy.2.1
    have h := hlift ((e i).symm y) ((e i).map_target hy.2.1)
      (hyi.symm ▸ interior_subset hy.1)
    rwa [hyi] at h
  have hwB : MapsTo w V B := by
    intro y hy
    change (w y : C0) ≠ (c : C0)
    rw [← ejg y hy]
    exact hy.2.2
  have hlocal : k7 ((A.symm ∘ q) ∘ (e i).symm) V := by
    apply ((hmod.comp hwV).mono hV (fun y hy => ⟨hy, hwB hy⟩)).congr
    intro y hy
    change toIcoMod (by norm_num : 0 < p) c (w y) = A.symm (q ((e i).symm y))
    rw [ejg y hy]
    rfl
  exact ⟨V, ⟨hzK, hz⟩, hlocal.mono (hU.inter hV) inter_subset_right⟩
theorem ab5t
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {R : Set X0} {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (R ∩ aau phi ⁻¹'
        AddCircle.nV p a b) =
      ((R ∩ aau phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        (R ∩ aau phi ⁻¹' {(a : C0), (b : C0)})) :
    let q := aau phi
    let N := R ∩ q ⁻¹' AddCircle.nV p a b
    ∃ (f : X0 → ℝ) (U : Set X0), IsOpen U ∧ U ⊆ interior R ∧ ContinuousOn f U ∧
      (∀ i, k7 (f ∘ (e i).symm) ((e i).target ∩ (e i).symm ⁻¹' U)) ∧
      (∀ x ∈ U, q x = (a : C0) + (f x : C0)) ∧
      (∀ x ∈ U, x ∈ interior N ↔ 0 < f x) ∧
      (∀ x ∈ U, x ∈ frontier N ↔ f x = 0) ∧
      (∀ x ∈ U, |f x| < b - a) ∧
      ∀ x ∈ N, x ∉ frontier R → q x ≠ (b : C0) → x ∈ U := by
  intro q N
  let A := AddCircle.openPartialHomeomorphCoe p c
  let W := interior R ∩ q ⁻¹' A.target
  let f := fun x => A.symm (q x) - a
  have hW : IsOpen W := isOpen_interior.inter (A.open_target.preimage q.continuous)
  have hfc : ContinuousOn f W :=
    (A.symm.continuousOn.comp q.continuous.continuousOn (fun _ hx => hx.2)).sub continuousOn_const
  let U := W ∩ f ⁻¹' Ioo (-(b - a)) (b - a)
  have hU : IsOpen U := hfc.isOpen_inter_preimage hW isOpen_Ioo
  have hrep (x : X0) (hx : x ∈ W) : A.symm (q x) ∈ Ioo c (c + p) := by
    simpa only [A, AddCircle.openPartialHomeomorphCoe_source] using A.map_target hx.2
  have bvm (x : X0) (hx : x ∈ W) : ((A.symm (q x) : ℝ) : C0) = q x := A.right_inv hx.2
  have haI : a ∈ Ico c (c + p) := ⟨ha.le, by linarith⟩
  have hbI : b ∈ Ico c (c + p) := ⟨by linarith, by linarith⟩
  have hsign (x : X0) (hx : x ∈ U) :
      (x ∈ N ↔ 0 ≤ f x) ∧ (x ∈ frontier N ↔ f x = 0) := by
    have hxR : x ∈ R := interior_subset hx.1.1
    have hs := hrep x hx.1
    have hsI : A.symm (q x) ∈ Ico c (c + p) := ⟨hs.1.le, hs.2⟩
    have hsb : A.symm (q x) < b := by
      have h := hx.2.2
      change A.symm (q x) - a < b - a at h
      linarith
    have hmem : x ∈ N ↔ q x ∈ AddCircle.nV p a b := and_iff_right hxR
    have gdy : x ∈ N ↔ 0 ≤ f x := by
      rw [hmem, ← bvm x hx.1, (AddCircle.ejx p) ha.le hb hsI]
      exact ⟨fun h => sub_nonneg.mpr h.1, fun h => ⟨sub_nonneg.mp h, hsb.le⟩⟩
    have ejy : x ∉ frontier R :=
      fun h => disjoint_left.mp disjoint_interior_frontier hx.1.1 h
    refine ⟨gdy, ?_⟩
    change x ∈ frontier (R ∩ q ⁻¹' AddCircle.nV p a b) ↔ f x = 0
    rw [cW]
    simp only [mem_union, mem_inter_iff, mem_preimage, mem_insert_iff, mem_singleton_iff,
      ejy, hxR, and_false, false_or, true_and]
    rw [← bvm x hx.1, AddCircle.coe_eq_coe_iff_of_mem_Ico hsI haI,
      AddCircle.coe_eq_coe_iff_of_mem_Ico hsI hbI]
    exact ⟨fun h => sub_eq_zero.mpr (h.resolve_right hsb.ne),
      fun h => Or.inl (sub_eq_zero.mp h)⟩
  refine ⟨f, U, hU, fun _ hx => hx.1.1, hfc.mono inter_subset_left, ?_, ?_, ?_,
    fun x hx => (hsign x hx).2, fun x hx => abs_lt.mpr hx.2, ?_⟩
  · intro i
    have hlocal := rsc e d hd phi jw c i
    let ell : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ a
    have h := (adV ell isOpen_univ).comp hlocal
    rw [preimage_univ, inter_univ] at h
    have hUi : IsOpen ((e i).target ∩ (e i).symm ⁻¹' U) :=
      (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hU
    exact (h.mono hUi (fun _ hx => ⟨hx.1, hx.2.1.2⟩)).congr (fun _ _ => rfl)
  · intro x hx
    rw [← bvm x hx.1]
    change ((A.symm (q x) : ℝ) : C0) = (a : C0) + ((A.symm (q x) - a : ℝ) : C0)
    rw [AddCircle.coe_sub]
    abel
  · intro x hx
    constructor
    · intro hi
      have hnonneg := (hsign x hx).1.mp (interior_subset hi)
      apply lt_of_le_of_ne hnonneg
      intro hz
      exact disjoint_left.mp disjoint_interior_frontier hi ((hsign x hx).2.mpr hz.symm)
    · intro hp
      apply (mem_interior_iff_notMem_frontier ((hsign x hx).1.mpr hp.le)).mpr
      exact fun hf => hp.ne' ((hsign x hx).2.mp hf)
  · intro x hx ajL hxb
    have aga : x ∈ interior R := (mem_interior_iff_notMem_frontier hx.1).mpr ajL
    obtain ⟨t, ht, htq⟩ := hx.2
    have htA : t ∈ A.source := by
      change c < t ∧ t < c + p
      constructor <;> linarith [ht.1, ht.2]
    have hxW : x ∈ W := by
      refine ⟨aga, ?_⟩
      change q x ∈ A.target
      rw [← htq]
      exact A.map_source htA
    have hft : f x = t - a := by
      change A.symm (q x) - a = t - a
      rw [← htq]
      exact congrArg (fun t : ℝ => t - a) (A.left_inv htA)
    have htb : t < b := lt_of_le_of_ne ht.2
      (fun h => hxb (htq.symm.trans (congrArg (fun t : ℝ => (t : C0)) h)))
    refine ⟨hxW, ?_⟩
    change f x ∈ Ioo (-(b - a)) (b - a)
    rw [hft]
    constructor <;> linarith [ht.1]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
theorem ab3G
    {X ι : Type*} [Qb X] (e : ι → Qa X V3)
    (period : ℝ) (q : C(X, AddCircle period))
    {R : Set X} (he : j3 e R) (x : X) (hx : x ∈ frontier R)
    (hlift : ∃ (i : ι) (K : SimplicialComplex ℝ V3) (w : V3 → ℝ),
      K.faces.Finite ∧ x ∈ (e i).source ∧ e i x ∈ interior K.space ∧
      K.space ⊆ (e i).target ∧ K.n9 w ∧
      ∀ z ∈ K.space, q ((e i).symm z) = (w z : AddCircle period)) :
    ∃ (G : Qa X V3) (psi : V3 →ᴬ[ℝ] ℝ) (u : V3)
      (K : SimplicialComplex ℝ V3) (w : V3 → ℝ),
      psi.contLinear u = 1 ∧ x ∈ G.source ∧ psi (G x) = 0 ∧
      G x ∈ interior K.space ∧ K.faces.Finite ∧ K.space ⊆ G.target ∧
      K.n9 w ∧ K.aTV psi.toAffineMap ∧
      (∀ i, (e i).symm.trans G ∈ jz V3) ∧
      (∀ y ∈ G.source, y ∈ R ↔ 0 ≤ psi (G y)) ∧
      ∀ y ∈ G.source, G y ∈ K.space → q y = (w (G y) : AddCircle period) := by
  classical
  obtain ⟨psi, u, G, hu, hxG, amE, hG, hGR⟩ := he.halfspace x hx
  obtain ⟨K, w, hK, hxK, hKt, hw, hq⟩ :=
    rrg e period q x hlift G hG hxG
  let n := hK.toFinset.sup Finset.card
  have hn (s : Finset V3) (hs : s ∈ K.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨J, hJ, hJK, _, iZv⟩ :=
    K.bNi hK hn {psi.toAffineMap}
  refine ⟨G, psi, u, J, w, hu, hxG, amE, ?_, hJ, ?_,
    hJK.a50 hw, iZv psi.toAffineMap (Finset.mem_singleton_self _), hG, hGR, ?_⟩
  · simpa only [hJK.aaN] using hxK
  · rw [hJK.aaN]; exact hKt
  · intro y hyG hyJ
    exact hq y hyG (hJK.aaN.subset hyJ)
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab2y
    {E : Type*} [TopologicalSpace E]
    (phi : C(H0, H0)) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (K : Bool → Set E) (hK : ∀ s, IsCompact (K s))
    {rho : ℝ} (jD : 0 < rho) (c : Bool → E × ℝ → X0)
    (hi : ∀ s, IsEmbedding (fun z : K s ×ˢ Icc (-rho) rho => c s z))
    (hopen : ∀ s eps, 0 < eps → eps ≤ rho → IsOpen (c s '' (K s ×ˢ Ioo (-eps) eps)))
    (H : ∀ s, K s ≃ₜ
      (rG phi ⁻¹' {if s then (b : C0) else (a : C0)} : Set X0))
    (hzero : ∀ s (x : K s), c s (x, 0) = (H s x : X0))
    (g : ∀ s, C(K s, C0 × C0)) (hg : ∀ s, IsCoveringMap (g s))
    (ad7 : ∀ s (x : K s) t, t ∈ Icc (-rho) rho →
      Q0 (q5 phi (c s (x, t))) =
        (g s x, (if s then (b : C0) else (a : C0)) +
          (((if s then -1 else 1) * t : ℝ) : C0))) :
    ∃ r : ℝ, 0 < r ∧ r ≤ rho ∧ ∀ complementary : Bool,
      let l := if complementary then b else a
      let u := if complementary then a + p else b
      let R := rG phi ⁻¹' AddCircle.nV p l u
      ∃ (K' : Bool → Set E) (c' : Bool → E × ℝ → X0)
        (H' : ∀ s, K' s ≃ₜ
          (rG phi ⁻¹' {((if s then u else l : ℝ) : C0)} : Set X0))
        (g' : ∀ s, C(K' s, C0 × C0)),
        (∀ s, IsCompact (K' s)) ∧
        (∀ s, IsEmbedding (fun z : K' s ×ˢ Icc (-r) r => c' s z)) ∧
        (∀ s, IsOpen (c' s '' (K' s ×ˢ Ioo (-r) r))) ∧
        (∀ s, ∀ z ∈ K' s ×ˢ Icc (-r) r, c' s z ∈ R ↔ 0 ≤ z.2) ∧
        (∀ s, ∀ z ∈ K' s ×ˢ Icc (-r) 0, rG phi (c' s z) =
          ((if s then u - z.2 else l + z.2 : ℝ) : C0)) ∧
        (∀ s, IsCoveringMap (g' s)) ∧
        (∀ s (z : K' s), c' s (z, 0) = (H' s z : X0)) ∧
        ∀ s (z : K' s), (Q0 (q5 phi (c' s (z, 0)))).1 = g' s z := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  have hleft (z : E × ℝ) (hz : z ∈ K false ×ˢ Icc (-rho) rho) :
      rG phi (c false z) = ((a + z.2 : ℝ) : C0) := by
    have h := congrArg Prod.snd (ad7 false ⟨z.1, hz.1⟩ z.2 hz.2)
    simpa only [bw3, Bool.false_eq_true, if_false, one_mul,
      Prod.snd, AddCircle.coe_add] using h
  have hright (z : E × ℝ) (hz : z ∈ K true ×ˢ Icc (-rho) rho) :
      rG phi (c true z) = ((b - z.2 : ℝ) : C0) := by
    have h := congrArg Prod.snd (ad7 true ⟨z.1, hz.1⟩ z.2 hz.2)
    simpa only [bw3, if_true, neg_one_mul, Prod.snd,
      sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg] using h
  obtain ⟨r, hr, a2A, hra, eHC, hrpb, hsub, _, kH⟩ :=
    m9U p (rG phi) K c
      jD ha hab hb hleft hright
  have htime {t : ℝ} (ht : t ∈ Icc (-r) r) : -t ∈ Icc (-rho) rho := by
    constructor <;> linarith [ht.1, ht.2]
  have azZ (s : Bool) (z : K s) :
      (Q0 (q5 phi (c s (z, 0)))).1 = g s z :=
    congrArg Prod.fst (ad7 s z 0 ⟨by linarith, jD.le⟩)
  refine ⟨r, hr, a2A, ?_⟩
  intro complementary
  cases complementary
  · simp only [Bool.false_eq_true, if_false, apply_ite]
    refine ⟨K, c, (fun s => (H s).trans (Homeomorph.setCongr (by cases s <;> rfl))),
      g, hK, (fun s => (hi s).comp (IsEmbedding.inclusion (hsub s))),
      (fun s => hopen s r hr a2A), kH, ?_, hg, hzero, azZ⟩
    intro s z hz
    have hz' : z ∈ K s ×ˢ Icc (-rho) rho :=
      hsub s ⟨hz.1, hz.2.1, hz.2.2.trans hr.le⟩
    cases s
    · exact hleft z hz'
    · exact hright z hz'
  · dsimp only [if_true]
    let K' (s : Bool) := K (!s)
    let c' (s : Bool) (z : E × ℝ) := c (!s) (z.1, -z.2)
    let H' (s : Bool) : K' s ≃ₜ
        (rG phi ⁻¹' {((if s then a + p else b : ℝ) : C0)} : Set X0) :=
      (H (!s)).trans (Homeomorph.setCongr (by cases s <;> simp))
    let g' (s : Bool) := g (!s)
    let flip : (E × ℝ) ≃ₜ (E × ℝ) :=
      (Homeomorph.refl E).prodCongr (Homeomorph.neg ℝ)
    have hi' (s : Bool) : IsEmbedding (fun z : K' s ×ˢ Icc (-r) r => c' s z) :=
      (hi (!s)).comp ((flip.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict
        (K (!s) ×ˢ Icc (-rho) rho) (fun z => ⟨z.property.1, htime z.property.2⟩))
    have himage (s : Bool) : c' s '' (K' s ×ˢ Ioo (-r) r) =
        c (!s) '' (K (!s) ×ˢ Ioo (-r) r) := by
      ext x
      constructor
      · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
        exact ⟨(z, -t), ⟨hz, by constructor <;> linarith [ht.1, ht.2]⟩, rfl⟩
      · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
        exact ⟨(z, -t), ⟨hz, by constructor <;> linarith [ht.1, ht.2]⟩, by simp [c']⟩
    have hshift (t : ℝ) : ((a + -t : ℝ) : C0) = ((a + p - t : ℝ) : C0) := by
      rw [show a + p - t = (a + -t) + p by ring, AddCircle.coe_add_period]
    refine ⟨K', c', H', g', (fun s => hK (!s)), hi', ?_, ?_, ?_,
      (fun s => hg (!s)), ?_, ?_⟩
    · intro s
      rw [himage]
      exact hopen (!s) r hr a2A
    · intro s z hz
      have ht := htime hz.2
      cases s
      · change rG phi (c true (z.1, -z.2)) ∈
          AddCircle.nV p b (a + p) ↔ _
        rw [hright (z.1, -z.2) ⟨hz.1, ht⟩,
          AddCircle.ejx p
            (c := (a + b) / 2) (by linarith) (by linarith)
            (by constructor <;> linarith [hz.2.1, hz.2.2])]
        constructor
        · intro h; linarith [h.1]
        · intro h; constructor <;> linarith [hz.2.1, hz.2.2]
      · change rG phi (c false (z.1, -z.2)) ∈
          AddCircle.nV p b (a + p) ↔ _
        rw [hleft (z.1, -z.2) ⟨hz.1, ht⟩, hshift,
          AddCircle.ejx p
            (c := (a + b) / 2) (by linarith) (by linarith)
            (by constructor <;> linarith [hz.2.1, hz.2.2])]
        constructor
        · intro h; linarith [h.2]
        · intro h; constructor <;> linarith [hz.2.1, hz.2.2]
    · intro s z hz
      have ht := htime (show z.2 ∈ Icc (-r) r from ⟨hz.2.1, hz.2.2.trans hr.le⟩)
      cases s
      · simpa [c', sub_neg_eq_add] using hright (z.1, -z.2) ⟨hz.1, ht⟩
      · exact (hleft (z.1, -z.2) ⟨hz.1, ht⟩).trans (hshift z.2)
    · intro s z
      change c (!s) (z, -(0 : ℝ)) = (H (!s) z : X0)
      simpa only [neg_zero] using hzero (!s) z
    · intro s z
      simpa [c', g'] using azZ (!s) z
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
theorem ab6g
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3} {psi : C(H0, H0)}
    (aad : aa8 e d (acD (Fin 0) (Fin 3) L0 psi))
    (hinj : IsLocallyInjective (q5 psi)) :
    Ql psi := by
  let : T2Space H0 := ahg.isEmbedding.t2Space
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  let : CompactSpace H0 := afz.surjective.compactSpace
    afz.continuous
  have czw : IsOpen R0 := br7.symm ▸ isOpen_univ
  have ab6h : IsLocallyInjective (acD (Fin 0) (Fin 3) L0 psi) := by
    rw [← i0C]
    intro x
    obtain ⟨U, hU, hxU, hiU⟩ := hinj (x : X0)
    refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hxU, ?_⟩
    intro y hy z hz heq
    apply Subtype.ext
    exact hiU hy hz (congrArg Subtype.val heq)
  have hdomain := aad.ab6i czw czw ab6h
  let q := aoO (Fin 0) (Fin 3) L0
  have hlocal := q.isLocalHomeomorph.comp (hdomain.comp q.symm.isLocalHomeomorph)
  have hval : (q ∘ (acD (Fin 0) (Fin 3) L0 psi) ∘ q.symm) = psi := by
    funext x
    change q (q.symm (psi (q (q.symm x)))) = psi x
    rw [q.apply_symm_apply, q.apply_symm_apply]
  rw [hval] at hlocal
  exact isLocalHomeomorph_iff_isCoveringMap.mp hlocal
theorem ab59
    {ι κ : Type*} (e : ι → Qa X0 V3)
    (d : κ → Qa X0 V3) (phi psi : C(H0, H0))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (G : phi.HomotopyRel psi B0)
    (aad : aa8 e d (acD (Fin 0) (Fin 3) L0 psi))
    (hinj : IsLocallyInjective (q5 psi)) :
    ∃ g : H0 ≃ₜ H0,
      (∀ x, g x = psi x) ∧
      bbz e d (bjS (Fin 0) (Fin 3) L0 g) ∧
      Nonempty (phi.HomotopyRel ⟨g, g.continuous⟩ B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel ⟨g, g.continuous⟩ B0) :=
  ab6j L0 e d phi psi F G aad
    (ab6g aad hinj)
end PoincareMT.aY
end
section
open Set amA
namespace PoincareMT.aY.acr
private def m78
    {X : Type*} [Qb X] {R A : Set X} (hAR : A ⊆ R) :
    ((Subtype.val : R → X) ⁻¹' A) ≃ₜ A where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, hAR x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
theorem m77
    {X : Type*} [Qk X] {R N M : Set X}
    (hN : Qc N) (hM : Qc M) (hNR : N ⊆ R) (hMR : M ⊆ R)
    (hcover : N ∪ M = R) (hne : (N ∩ M).Nonempty)
    (cE8 : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) N,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_left a)
    (cWQ : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) M,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_right a)
    (dvg : ∀ x : ↥(N ∩ M), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x))
    (d0a : ∀ x : ↥(N ∩ M), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) x)) :
    (∀ x : N, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hNR) x)) ∧
    ∀ x : M, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hMR) x) := by
  let P : Set R := (Subtype.val : R → X) ⁻¹' N
  let Q : Set R := (Subtype.val : R → X) ⁻¹' M
  let HP : P ≃ₜ N := m78 hNR
  let HQ : Q ≃ₜ M := m78 hMR
  let HB : ↥(P ∩ Q) ≃ₜ ↥(N ∩ M) :=
    m78 (inter_subset_left.trans hNR)
  have hP : IsClosed P := hN.isClosed.preimage continuous_subtype_val
  have hQ : IsClosed Q := hM.isClosed.preimage continuous_subtype_val
  have asK : P ∪ Q = univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    exact hcover.symm.subset x.property
  have hcompact : Qc (P ∩ Q) := by
    let : CompactSpace ↥(N ∩ M) := isCompact_iff_compactSpace.mp (hN.inter_right hM.isClosed)
    let : CompactSpace ↥(P ∩ Q) := HB.symm.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have hne' : (P ∩ Q).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hNR hx.1⟩, hx⟩
  have m79 : ∀ x : ↥(P ∩ Q),
      ∃ c : Qa (↥(P ∩ Q) × Ico (0 : ℝ) 1) P,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_left a := by
    intro x
    obtain ⟨c, hx, hc⟩ := cE8 (HB x)
    let D := HB.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1))
    refine ⟨(D.transOpenPartialHomeomorph c).transHomeomorph HP.symm, hx, ?_⟩
    intro a ha
    change HP.symm (c (aeM (HB a))) = Set.inclusion inter_subset_left a
    rw [hc (HB a) ha]
    rfl
  have m8a : ∀ x : ↥(P ∩ Q),
      ∃ c : Qa (↥(P ∩ Q) × Ico (0 : ℝ) 1) Q,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_right a := by
    intro x
    obtain ⟨c, hx, hc⟩ := cWQ (HB x)
    let D := HB.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1))
    refine ⟨(D.transOpenPartialHomeomorph c).transHomeomorph HQ.symm, hx, ?_⟩
    intro a ha
    change HQ.symm (c (aeM (HB a))) = Set.inclusion inter_subset_right a
    rw [hc (HB a) ha]
    rfl
  have m8b : ∀ x : ↥(P ∩ Q), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x) := by
    intro x a b hab
    apply (FundamentalGroup.dgG HB.toHomotopyEquiv x).1
    change FundamentalGroup.map (⟨HB, HB.continuous⟩ : C(↥(P ∩ Q), ↥(N ∩ M))) x a =
      FundamentalGroup.map (⟨HB, HB.continuous⟩ : C(↥(P ∩ Q), ↥(N ∩ M))) x b
    apply dvg (HB x)
    have h := congrArg
      (FundamentalGroup.map (⟨HP, HP.continuous⟩ : C(P, N))
        (ContinuousMap.inclusion inter_subset_left x)) hab
    rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply] at h
    have h' : FundamentalGroup.map ((ContinuousMap.inclusion inter_subset_left).comp
        (⟨HB, HB.continuous⟩ : C(↥(P ∩ Q), ↥(N ∩ M)))) x a =
      FundamentalGroup.map ((ContinuousMap.inclusion inter_subset_left).comp
        (⟨HB, HB.continuous⟩ : C(↥(P ∩ Q), ↥(N ∩ M)))) x b := h
    rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply] at h'
    exact h'
  have hpiQ : ∀ x : ↥(P ∩ Q), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) x) := by
    intro x a b hab
    apply (FundamentalGroup.dgG HB.toHomotopyEquiv x).1
    change FundamentalGroup.map (⟨HB, HB.continuous⟩ : C(↥(P ∩ Q), ↥(N ∩ M))) x a =
      FundamentalGroup.map (⟨HB, HB.continuous⟩ : C(↥(P ∩ Q), ↥(N ∩ M))) x b
    apply d0a (HB x)
    have h := congrArg
      (FundamentalGroup.map (⟨HQ, HQ.continuous⟩ : C(Q, M))
        (ContinuousMap.inclusion inter_subset_right x)) hab
    rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply] at h
    have h' : FundamentalGroup.map ((ContinuousMap.inclusion inter_subset_right).comp
        (⟨HB, HB.continuous⟩ : C(↥(P ∩ Q), ↥(N ∩ M)))) x a =
      FundamentalGroup.map ((ContinuousMap.inclusion inter_subset_right).comp
        (⟨HB, HB.continuous⟩ : C(↥(P ∩ Q), ↥(N ∩ M)))) x b := h
    rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply] at h'
    exact h'
  have a7D := abVe hP hQ asK hcompact hne'
    m79 m8a m8b hpiQ
  constructor
  · intro x a b hab
    apply (FundamentalGroup.dgG HP.symm.toHomotopyEquiv x).1
    change FundamentalGroup.map (⟨HP.symm, HP.symm.continuous⟩ : C(N, P)) x a =
      FundamentalGroup.map (⟨HP.symm, HP.symm.continuous⟩ : C(N, P)) x b
    apply a7D P (Or.inl rfl) (HP.symm x)
    have h : FundamentalGroup.map ((VanKampen.inclusion P).comp
        (⟨HP.symm, HP.symm.continuous⟩ : C(N, P))) x a =
      FundamentalGroup.map ((VanKampen.inclusion P).comp
        (⟨HP.symm, HP.symm.continuous⟩ : C(N, P))) x b := hab
    rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply] at h
    exact h
  · intro x a b hab
    apply (FundamentalGroup.dgG HQ.symm.toHomotopyEquiv x).1
    change FundamentalGroup.map (⟨HQ.symm, HQ.symm.continuous⟩ : C(M, Q)) x a =
      FundamentalGroup.map (⟨HQ.symm, HQ.symm.continuous⟩ : C(M, Q)) x b
    apply a7D Q (Or.inr rfl) (HQ.symm x)
    have h : FundamentalGroup.map ((VanKampen.inclusion Q).comp
        (⟨HQ.symm, HQ.symm.continuous⟩ : C(M, Q))) x a =
      FundamentalGroup.map ((VanKampen.inclusion Q).comp
        (⟨HQ.symm, HQ.symm.continuous⟩ : C(M, Q))) x b := hab
    rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply] at h
    exact h
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
def wQ (phi : C(H, H)) (a b : ℝ) : Set X :=
  Subtype.val '' {x : R | aZi phi (aoO (Fin 1) (Fin 2) L x) ∈
    AddCircle.nV p a b}
theorem a7n (phi : C(H, H)) (a b : ℝ) : wQ phi a b ⊆ R := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property
theorem bw1 (phi : C(H, H)) (a b : ℝ) (x : R) :
    (x : X) ∈ wQ phi a b ↔
      aZi phi (aoO (Fin 1) (Fin 2) L x) ∈
        AddCircle.nV p a b := by
  constructor
  · rintro ⟨y, hy, heq⟩
    exact (Subtype.ext heq : y = x) ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "W" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {N : Set X} {j : V2 → X}
theorem rnV (P : uY e N j)
    (he : j3 e N) (hN : Qc N)
    (hopen : IsOpen ((Subtype.val : N → X) ⁻¹' P.acw))
    (q : W → X) {l u : ℝ} (hlu : l < u)
    (jG : ∀ z ∈ Q, q (z, l) = P.map (z, (1 / 2 : ℝ)))
    (j4 : ∀ z ∈ Q, q (z, u) = P.map (z, -(1 / 2 : ℝ)))
    (hq : e5 e q (Q ×ˢ Icc l u))
    (hqi : InjOn q (Q ×ˢ Icc l u))
    (himage : q '' (Q ×ˢ Icc l u) = frontier N \ P.acw) :
    ∃ H : aWM l u ≃ₜ frontier P.vY,
      (∀ z, (H z : X) = P.cxj q l u z) ∧
      (∀ z : D, (H ⟨(z, l), Or.inr ⟨z.property, by simp⟩⟩ : X) =
        P.map (z, (1 / 2 : ℝ))) ∧
      (∀ z : D, (H ⟨(z, u), Or.inr ⟨z.property, by simp⟩⟩ : X) =
        P.map (z, -(1 / 2 : ℝ))) ∧
      (∀ z : Q ×ˢ Icc l u, (H ⟨z, Or.inl z.property⟩ : X) = q z) ∧
      e5 e (P.cxj q l u) (aWM l u) ∧
      Nonempty (oG e (frontier P.vY)) := by
  have hqN : MapsTo q (Q ×ˢ Icc l u) (frontier N) := by
    intro z hz
    exact (himage.subset ⟨z, hz, rfl⟩).1
  have kL : P.cxj q l u '' aWM l u =
      frontier P.vY := by
    rw [P.abVU q hlu jG j4, himage,
      (P.a9y hN hopen).2.2.1]
  let f := P.cxj q l u
  have hPL := P.abVX he q hlu jG j4 hq
  obtain ⟨K, hK, hKS⟩ := fuG hlu
  have hcompact : Qc (aWM l u) := by
    rw [← hKS]
    exact K.adC hK
  let : CompactSpace (aWM l u) := isCompact_iff_compactSpace.mp hcompact
  have hc : Qf (fun z : aWM l u => f z) :=
    continuousOn_iff_continuous_domRestrict.mp hPL.continuousOn
  let H0 : aWM l u ≃ₜ f '' aWM l u :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn f _ (P.abVT q hlu
        jG j4 hqN hqi)) (hc.subtype_mk _)
  let H : aWM l u ≃ₜ frontier P.vY :=
    H0.trans (Homeomorph.setCongr kL)
  have anh (z : aWM l u) : (H z : X) = f z := rfl
  refine ⟨H, anh, ?_, ?_, ?_, hPL, ?_⟩
  · intro z
    exact P.ejl q l u z
  · intro z
    exact P.ejm q hlu z
  · intro z
    exact P.fx2 q hlu jG j4 z z.property.1
  · obtain ⟨c, g, hg, azf⟩ := kg8 hlu
    obtain ⟨J, hJ, hJQ⟩ := a2d (ι := Fin 3)
    have hgJ : fF g J.space := hJQ.symm ▸ hg
    have hmap : MapsTo g J.space (aWM l u) := by
      intro z hz
      rw [← azf ⟨z, hJQ.subset hz⟩]
      exact (c ⟨z, hJQ.subset hz⟩).property
    have hcomp := hPL.afH J hJ hgJ hmap
    refine ⟨{
      parametrization := c.trans H
      map := f ∘ g
      map_eq := ?_
      afd := hJQ ▸ hcomp }⟩
    intro z
    change f (g z) = (H (c z) : X)
    rw [← azf z, anh]
end PoincareMT.aY.uY
end
section
open Set Metric
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
noncomputable def dhS (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B) :
    ↥(v7 phi theta ∩ frontier R) ≃ₜ dJY := by
  let E := aoO (Fin 1) (Fin 2) L
  have hB (x : R) : E x ∈ B ↔ (x : X) ∈ frontier R :=
    Set.ext_iff.mp (eja (Fin 1) (Fin 2) L) x
  let f : ↥(v7 phi theta ∩ frontier R) → dJY :=
    fun z => ⟨(aKy
      (E ⟨z.val, bw0 phi theta z.property.1⟩)).1,
        ((hB ⟨z.val, bw0 phi theta z.property.1⟩).mpr z.property.2).1⟩
  let g : dJY → ↥(v7 phi theta ∩ frontier R) := fun z => by
    let x := aKy.symm (z.val, theta)
    have hxB : x ∈ B := ⟨z.property, mem_univ _⟩
    have bzu : aZi phi x = theta := by
      rw [gcI phi F x hxB]
      exact congrArg Prod.snd (aKy.apply_symm_apply (z.val, theta))
    refine ⟨E.symm x, ?_, ?_⟩
    · apply (beJ phi theta (E.symm x)).mpr
      rw [E.apply_symm_apply]
      exact bzu
    · apply (hB (E.symm x)).mp
      simpa only [E.apply_symm_apply] using hxB
  refine {
    toFun := f
    invFun := g
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := by fun_prop
    continuous_invFun := by
      apply Continuous.subtype_mk
      change Continuous (fun z : dJY =>
        (E.symm (aKy.symm (z.val, theta)) : X))
      fun_prop
  }
  · intro z
    apply Subtype.ext
    change (E.symm (aKy.symm
      ((aKy (E ⟨z.val,
        bw0 phi theta z.property.1⟩)).1, theta)) : X) = z.val
    let x : R := ⟨z.val, bw0 phi theta z.property.1⟩
    have bzu := (beJ phi theta x).mp z.property.1
    have hxB := (hB x).mpr z.property.2
    have jU : (aKy (E x)).2 = theta :=
      (gcI phi F (E x) hxB).symm.trans bzu
    have hpair : ((aKy (E x)).1, theta) =
        aKy (E x) := Prod.ext rfl jU.symm
    change (E.symm (aKy.symm
      ((aKy (E x)).1, theta)) : X) = z.val
    rw [hpair, aKy.symm_apply_apply, E.symm_apply_apply]
  · intro z
    apply Subtype.ext
    change (aKy
      (E (E.symm (aKy.symm (z.val, theta))))).1 = z.val
    rw [E.apply_symm_apply, aKy.apply_symm_apply]
end PoincareMT.aY.acr
end
section
open Set amA
namespace PoincareMT.aY.acr
theorem abYH
    {X : Type*} [Qk X] {N M : Set X}
    (hN : IsClosed N) (hM : IsClosed M) (hcover : N ∪ M = univ)
    (hcompact : Qc (N ∩ M))
    (hNp : IsPathConnected N) (hMs : Qh M)
    (hWp : IsPathConnected (N ∩ M)) (b : ↥(N ∩ M))
    (dhW : Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_left : N ∩ M ⊆ N)) b))
    (cE8 : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) N,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_left a)
    (cWQ : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) M,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_right a) :
    SimplyConnectedSpace X := by
  obtain ⟨cW, abZ, ⟨C⟩⟩ := rnI
    hN hM hcover hcompact ⟨b, b.property⟩ cE8 cWQ
  have hFW : N ∩ M ⊆ C.overlap := cW ▸ C.frontier_subset
  have hMP : M ⊆ C.negative := abZ.symm ▸ C.rpd
  have hneg : C.negative = M ∪ C.overlap := by rw [abZ]; exact C.eAW
  have kpw : ∀ t, MapsTo (fun x => C.motion (t, x)) M M :=
    abZ.symm ▸ C.kpx
  have abYI : ∀ t, MapsTo (fun x => C.motion (t, x)) (N ∩ M) (N ∩ M) :=
    fun t x hx => ⟨C.gc3 t hx.1, kpw t hx.2⟩
  have eyF : MapsTo (fun x => C.motion (1, x)) C.overlap (N ∩ M) :=
    fun x hx => cW ▸ C.gc4 hx
  have abYJ : ∀ t, MapsTo (fun x => C.motion (t, x)) C.positive C.positive := by
    intro t x hx
    rw [C.efB] at hx ⊢
    exact hx.elim (fun h => Or.inl (C.gc3 t h))
      (fun h => Or.inr (C.iZ4 t h))
  have abYK : ∀ t, MapsTo (fun x => C.motion (t, x)) C.negative C.negative := by
    intro t x hx
    rw [hneg] at hx ⊢
    exact hx.elim (fun h => Or.inl (kpw t h))
      (fun h => Or.inr (C.iZ4 t h))
  have abYL : MapsTo (fun x => C.motion (1, x)) C.positive N := by
    intro x hx
    rw [C.efB] at hx
    exact hx.elim (fun h => C.gc3 1 h) (fun h => (eyF h).1)
  have mDF : MapsTo (fun x => C.motion (1, x)) C.negative M := by
    intro x hx
    rw [hneg] at hx
    exact hx.elim (fun h => kpw 1 h) (fun h => (eyF h).2)
  obtain ⟨EP, hEP⟩ := m83 C.dDZ
    C.motion C.gXV C.gc3 abYJ abYL
  obtain ⟨EQ, _⟩ := m83 hMP
    C.motion C.gXV kpw abYK mDF
  obtain ⟨EW, _⟩ := m83 hFW
    C.motion C.gXV abYI C.iZ4 eyF
  have hPp : IsPathConnected C.positive := by
    let : PathConnectedSpace N := isPathConnected_iff_pathConnectedSpace.mp hNp
    exact isPathConnected_iff_pathConnectedSpace.mpr (gc5 EP)
  have hQs : Qh C.negative := by
    let : SimplyConnectedSpace M := hMs
    exact EQ.symm.simplyConnectedSpace
  have amu : IsPathConnected C.overlap := by
    let : PathConnectedSpace ↥(N ∩ M) := isPathConnected_iff_pathConnectedSpace.mp hWp
    exact isPathConnected_iff_pathConnectedSpace.mpr (gc5 EW)
  have hFI : N ∩ M ⊆ C.positive ∩ C.negative := by
    rw [C.inter_eq]
    exact hFW
  let bI : ↥(C.positive ∩ C.negative) := ⟨b, hFI b.property⟩
  have hgen : Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_left : C.positive ∩ C.negative ⊆ C.positive)) bI) := by
    have hsurj := (FundamentalGroup.dgG EP
      (⟨b, b.property.1⟩ : N)).2
    rw [hEP] at hsurj
    intro a
    obtain ⟨c, hc⟩ := hsurj a
    obtain ⟨d, hd⟩ := dhW c
    refine ⟨FundamentalGroup.map (ContinuousMap.inclusion hFI) b d, ?_⟩
    change FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_left : C.positive ∩ C.negative ⊆ C.positive))
      (ContinuousMap.inclusion hFI b) (FundamentalGroup.map (ContinuousMap.inclusion hFI) b d) = a
    rw [← FundamentalGroup.map_comp_apply]
    change FundamentalGroup.map ((ContinuousMap.inclusion C.dDZ).comp
      (ContinuousMap.inclusion (inter_subset_left : N ∩ M ⊆ N))) b d = a
    rw [FundamentalGroup.map_comp_apply, hd]
    exact hc
  exact abYG C.positive C.negative
    C.dZI C.eDS C.cover hPp hQs
    (C.inter_eq.symm ▸ amu) bI hgen
end PoincareMT.aY.acr
end
section
open Set Metric Geometry SignType
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem ab0R
    (p q : (T.marked 2).vertices) {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 3)
    (hps : (p : T.index → ℝ × V3) ∈ s) (hqs : (q : T.index → ℝ × V3) ∈ s) :
    let : Fintype T.ambient.faces := T.finite.fintype
    EqOn (fun x => sign (T.height p x)) (fun x => sign (T.height q x))
      (T.ambient.m6 s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  change EqOn (fun x => sign (T.height p x)) (fun x => sign (T.height q x))
    (T.ambient.m6 s).space
  intro x hx
  change sign (T.height p x) = sign (T.height q x)
  obtain ⟨t, ht, hst, hxt⟩ := T.ambient.m1A hx
  have htp : t ∈ (T.ambient.jZ p).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩
  have htq : t ∈ (T.ambient.jZ q).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hqs)] using ht⟩
  have hcard : t.card ≤ 4 := by
    simpa [Module.finrank_prod] using
      (T.bBx p).cwR (T.star_injective p) htp
  have hle := Finset.card_le_card hst
  by_cases htcard : t.card = 4
  · exact T.m9o p q hs hscard hps hqs ht htcard hst hxt
  · have hts : s = t := Finset.eq_of_subset_of_card_le hst (by omega)
    have hxD : x ∈ (T.marked 2).space :=
      (T.marked 2).convexHull_subset_space hs (hts.symm ▸ hxt)
    have hxR := T.rt8 hs hscard hx
    rw [(T.height_eq_zero_iff p
      ((T.ambient.jZ p).convexHull_subset_space htp hxt) hxR).mpr hxD,
      (T.height_eq_zero_iff q
        ((T.ambient.jZ q).convexHull_subset_space htq hxt) hxR).mpr hxD]
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY.cdw
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
open Classical in
theorem acBy {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 4 * 16)
    (he0 : j3 e ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b))
    (boM : frontier ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b) =
      (rG phi) ⁻¹' {(a : C0), (b : C0)}) :
        let f := q5 phi
        let Q := afz.trans ahg
        let q := rG phi
        let R := q ⁻¹' AddCircle.nV (4 * 16) a b
        let S := q ⁻¹' {(a : C0), (b : C0)}
        IsCompact (q ⁻¹' {(a : C0)}) ∧ (q ⁻¹' {(a : C0)}).Nonempty ∧
        IsCompact (q ⁻¹' {(b : C0)}) ∧ (q ⁻¹' {(b : C0)}).Nonempty ∧
        Disjoint (q ⁻¹' {(a : C0)}) (q ⁻¹' {(b : C0)}) ∧
        IsCompact R ∧ j3 e R ∧ frontier R = S ∧
        IsCompact (interior R)ᶜ ∧ j3 e (interior R)ᶜ ∧
        frontier (interior R)ᶜ = S ∧
        (interior R).Nonempty ∧ (interior (interior R)ᶜ).Nonempty ∧
        ∃ eta : ℝ, 0 < eta ∧ 0 < a - 2 * eta ∧
          a + 2 * eta < b - 2 * eta ∧ b + 2 * eta < 4 * 16 ∧
          ∀ U0 : Set X0, IsOpen U0 → S ⊆ U0 →
            ∃ (s : Finset R) (L : SimplicialComplex ℝ (s → ℝ × V3))
              (HB : L.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X0),
              L.faces.Finite ∧
              e5 e c (L.space ×ˢ Icc (-1 : ℝ) 1) ∧
              Topology.IsEmbedding
                (fun z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
              (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
              (∀ z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)),
                (c z ∈ frontier R ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
                (c z ∈ R ↔ 0 ≤ (z : (s → ℝ × V3) × ℝ).2) ∧
                (c z ∈ (interior R)ᶜ ↔ (z : (s → ℝ × V3) × ℝ).2 ≤ 0)) ∧
              ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
                MapsTo c (L.space ×ˢ Icc (-delta) delta) U0 ∧
                MapsTo (fun z => q (c z)) (L.space ×ˢ Icc (-delta) delta)
                  (AddCircle.bw6 (4 * 16) (a - eta) (a + eta) ∪
                    AddCircle.bw6 (4 * 16) (b - eta) (b + eta)) ∧
                (∀ eps : ℝ, 0 < eps → eps ≤ delta →
                  IsOpen (c '' (L.space ×ˢ Ioo (-eps) eps))) ∧
                ∃ v : (s → ℝ × V3) × ℝ → ℝ,
                  ContinuousOn v (L.space ×ˢ Icc (-delta) delta) ∧
                  (∀ z ∈ L.space ×ˢ Icc (-delta) delta, (v z : C0) = q (c z)) ∧
                  (∀ z ∈ L.space ×ˢ Icc (-delta) delta, v z ∈ Ioo (0 : ℝ) (4 * 16)) ∧
                  (∀ x ∈ L.space, q (c (x, 0)) ∈ ({(a : C0), (b : C0)} : Set C0)) ∧
                  (∀ x ∈ L.space,
                    (q (c (x, 0)) = (a : C0) → ∀ t ∈ Icc (-delta) delta,
                      |v (x, t) - a| < eta ∧ (v (x, t) = a ↔ t = 0) ∧
                      (a ≤ v (x, t) ↔ 0 ≤ t) ∧ (a < v (x, t) ↔ 0 < t) ∧
                      (v (x, t) < a ↔ t < 0)) ∧
                    (q (c (x, 0)) = (b : C0) → ∀ t ∈ Icc (-delta) delta,
                      |v (x, t) - b| < eta ∧ (v (x, t) = b ↔ t = 0) ∧
                      (v (x, t) ≤ b ↔ 0 ≤ t) ∧ (v (x, t) < b ↔ 0 < t) ∧
                      (b < v (x, t) ↔ t < 0))) ∧
                  ∀ r : ℝ, 0 < r → 2 * r < delta →
                    ∃ (D : C(unitInterval × X0, X0)) (w : C(unitInterval × X0, ℝ))
                      (G : C(unitInterval × X0, X0)),
                      (∀ y : X0, D (0, y) = y) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ Icc (-delta) delta →
                        D (t, c z) = c (z.1, aH4.move r t z.2)) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (x : s → ℝ × V3), x ∈ L.space →
                        D (t, c (x, 0)) = c (x, 0)) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → D (t, c z) = c z) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        D (1, c z) = c (z.1, 0)) ∧
                      (∀ y : X0, w (0, y) = 0) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ Icc (-delta) delta →
                        w (t, c z) = (t : ℝ) *
                          (if q (c (z.1, 0)) = (a : C0) then 1 else -1) *
                            aH4.displacement r z.2) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (x : s → ℝ × V3), x ∈ L.space →
                        w (t, c (x, 0)) = 0) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → w (t, c z) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), |w (t, y)| ≤ r) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        (q (c (z.1, 0)) = (a : C0) → w (1, c z) = z.2) ∧
                        (q (c (z.1, 0)) = (b : C0) → w (1, c z) = -z.2)) ∧
                      (∀ (t : unitInterval) (y : X0),
                        G (t, y) = bzv (w (t, y), f (D (t, y)))) ∧
                      (∀ y : X0, G (0, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → G (t, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → G (t, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → G (t, y) = f y) ∧
                      ∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        Q (G (1, c z)) = ((Q (f (c (z.1, 0)))).1,
                          q (c (z.1, 0)) +
                            (((if q (c (z.1, 0)) = (a : C0) then 1 else -1) * z.2 : ℝ) : C0)) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let q := rG phi
  obtain ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, acg⟩ :=
    acBw e d hd phi jw F a b ha hab hb he0 boM
  obtain ⟨eta, jh, din, csp, aam⟩ :=
    AddCircle.achb ha hab hb
  refine ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, eta, jh, din, csp, aam, ?_⟩
  intro U0 hU0 dJF
  let A : Set C0 :=
    AddCircle.bw6 (4 * 16) (a - eta) (a + eta) ∪
      AddCircle.bw6 (4 * 16) (b - eta) (b + eta)
  let U : Set X0 := U0 ∩ q ⁻¹' A
  have hA : IsOpen A :=
    (AddCircle.gYR _ _ _).union
      (AddCircle.gYR _ _ _)
  have hU : IsOpen U := hU0.inter (hA.preimage q.continuous)
  have hSU : q ⁻¹' {(a : C0), (b : C0)} ⊆ U := by
    intro y hy
    refine ⟨dJF hy, ?_⟩
    change q y ∈ A
    rcases hy with hya | hyb
    · exact Or.inl ⟨a, ⟨by linarith, by linarith⟩, hya.symm⟩
    · exact Or.inr ⟨b, ⟨by linarith, by linarith⟩, hyb.symm⟩
  obtain ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hopen, hsource⟩ := acg U hU hSU
  have b9Q : delta ≤ 1 := by linarith
  have hsub : L.space ×ˢ Icc (-delta) delta ⊆ L.space ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, (neg_le_neg b9Q).trans hz.2.1, hz.2.2.trans b9Q⟩
  have hcU0 : MapsTo c (L.space ×ˢ Icc (-delta) delta) U0 :=
    fun _ hz => (hcU hz).1
  have hcA : MapsTo (fun z => q (c z)) (L.space ×ˢ Icc (-delta) delta) A :=
    fun _ hz => (hcU hz).2
  have kH : ∀ z ∈ L.space ×ˢ Icc (-delta) delta,
      q (c z) ∈ AddCircle.nV (4 * 16) a b ↔ 0 ≤ z.2 := by
    intro z hz
    exact (hmarks ⟨z, hsub hz⟩).2.1
  have f76 : ∀ z ∈ L.space ×ˢ Icc (-delta) delta,
      q (c z) ∈ ({(a : C0), (b : C0)} : Set C0) ↔ z.2 = 0 := by
    intro z hz
    have h := (hmarks ⟨z, hsub hz⟩).1
    rw [cW] at h
    exact h
  obtain ⟨v, hvc, hval, p8, hzero, ajv⟩ :=
    AddCircle.rwX (4 * (16 : ℝ))
      jh hdelta.le din csp aam
      (q.continuous.comp_continuousOn (hc.continuousOn.mono hsub)) hcA kH f76
  refine ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU0, hcA, hopen,
    v, hvc, hval, p8, hzero, ajv, ?_⟩
  intro r hr oT
  obtain ⟨D, w, G, asP, cFk, b2u, hDS, bDS, b7F, cXc, bIX,
    ara, cM9, aZh, hwS, b5C, cLD, cMH, a8M, cyn,
    bsS, aoQ, hGS, anQ, a7m, cBA⟩ := hsource r hr oT
  refine ⟨D, w, G, asP, cFk, b2u, hDS, ?_, b7F, cXc, bIX,
    ara, cM9, aZh, hwS, ?_, cLD, cMH, a8M, cyn,
    bsS, aoQ, hGS, ?_, a7m, cBA⟩
  · intro t y hy
    exact bDS t y (fun hyU => hy hyU.1)
  · intro t y hy
    exact b5C t y (fun hyU => hy hyU.1)
  · intro t y hy
    exact anQ t y (fun hyU => hy hyU.1)
end PoincareMT.aY.cdw
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.bRr
open aef bVn Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
theorem acz1
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    {c : Bool → P2 → P2} {D T : Set P2} (E : bRr c D T)
    (N : cqc E.hole)
    (hT : Qc T) (hD : c8 P2 D (frontier D))
    {f g : P2 → X} {τ : C3 → X} {Q : Set P2} {R : Set X}
    (K : aH5 e f (T \ interior D) Q R)
    (hf : Qg f (T \ interior D)) (hg : Qg g Ann)
    (hc : ∀ j, Qg (c j) source) (hci : ∀ j, InjOn (c j) source)
    (hcS : ∀ j, MapsTo (c j) source (T \ interior D))
    (hdis : Disjoint (c false '' source) (c true '' source)) (hτ : InjOn τ iG)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (kL : (T \ interior D) ∩ f ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source)
    (aas : ∀ i (x : E.hole.aqs i), g (N.copy i x) =
      bgv f (τ ∘ aBL E.s0 E.s1) i x) :
    Qc (aac g Ann) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, ∀ z ∈ Ann,
        x ≠ y → x ≠ z → g x = g y → g x = g z → y = z) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → g x = g y →
        Nonempty (arZ e g Ann R x y)) ∧
      IsLocallyInjective (fun x : Ann ↦ g x) := by
  let j := N.bRs E.cW8 E.cW9 E.cXa
  have hji : Function.Injective j :=
    N.i2Q E.cW8 E.cW9 E.cXa
  obtain ⟨j', hj', i2P⟩ := N.ngk E.cW8 E.cW9
    E.cXa E.i2N hD
  have hj : Qf j := hj'.continuousOn.domRestrict.congr i2P
  have hK : Qc N.aUK :=
    ((E.aP1.isCompact.diff isOpen_interior).union
      (E.gZu.isCompact.diff isOpen_interior)).union
        (E.gZv.isCompact.diff isOpen_interior)
  have hτ' : InjOn (τ ∘ aBL E.s0 E.s1) iG := by
    intro x hx y hy heq
    exact iRG E.s0 E.s1
      (hτ ((brR E.s0 E.s1 x).mpr hx)
        ((brR E.s0 E.s1 y).mpr hy) heq)
  obtain ⟨cwX, c5n, cMp⟩ := E.ngl kL
  have aCa := E.ksR h0 h1
  obtain ⟨hrel, eU1⟩ := N.ngm E.cW8 E.cW9
    E.cXa aas hτ' cwX c5n cMp (fun t ↦ (aCa t).1)
      (fun t ↦ (aCa t).2.1) (fun t ↦ (aCa t).2.2.1)
      (fun t ↦ (aCa t).2.2.2)
  have hG : Qc (aac f (T \ interior D)) :=
    K.space ▸ K.graph.adC K.finite
  have hcompact : Qc (aac g Ann) :=
    mTQ E.gez hK.isClosed hG
      K.ekb K.ekb.continuous (fun x ↦ (K.ksJ x).symm)
      (fun x ↦ (K.ksK x).symm) K.geu j hj eU1
  have z8 : ∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → g x = g y →
      Nonempty (arZ e g Ann R x y) := by
    obtain ⟨U, V, H, hUK, acAc, hU, hV, _, ae5, _, an4⟩ :=
      E.acz8 N hD hc hci hcS hdis hτ h0 h1 kL aas
    have hh := iSJ (hT.diff isOpen_interior)
      dJr (hUK.trans E.gez) acAc hU hV hf hg H
      ae5 K.ekb K.geu an4
      (fun x hx y hy hxy hne ↦ K.crossings x hx y hy hne hxy)
    exact fun x hx y hy hne hxy ↦ hh x hx y hy hxy hne
  refine ⟨hcompact, ?_, z8, iSM hcompact.isClosed z8⟩
  intro x hx y hy z hz hxy hxz hfv hfw
  apply mTT E.gez j hji hrel ?_
    x y z hx hy hz hfv hfw hxy hxz
  intro a ha b hb d hd hab had hnab e2u
  let u : aac f (T \ interior D) := ⟨a, ha, b, hb, hab, hnab⟩
  exact (K.geu u b hb hab hnab).trans
    (K.geu u d hd had e2u).symm
end PoincareMT.aY.dO.bRr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
open aef Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
theorem aczK
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    {S K L : Set P2} {old g : P2 → X} {τ : C3 → X} {R : Set X}
    (c : Bool → P2 → P2)
    (hc : ∀ i, Qg (c i) source) (hcS : ∀ i, MapsTo (c i) source S)
    (hci : ∀ i, InjOn (c i) source)
    (hdis : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ iG)
    (h0 : ∀ p ∈ source, old (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, old (c true p) = τ ((p.2, -p.2), p.1))
    (kL : S ∩ old ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source)
    (H : Sq ≃ₜ K) (hL : IsClosed L) (hKS : K ⊆ S) (hKL : Disjoint K L)
    (hcover : (c false '' source ∪ c true '' source) ∪ (K ∪ L) = S)
    (sign : Bool → Bool)
    (kS : ∀ i, K ∩ (c i '' source) = c i '' arm (adl (sign i)))
    (hleft : ∀ t : I, (H ⟨(0, t), by norm_num, t.property⟩ : P2) =
      c false (t, adl (sign false)))
    (hright : ∀ t : I, (H ⟨(1, t), by norm_num, t.property⟩ : P2) =
      c true (t, adl (sign true)))
    {f : Fin 2 → P2 → X} (C : bjV f g)
    (hval : ∀ z : Sq, f 0 z = old (H z))
    (aEM : {x : P2 | x ∈ m9 8 1 ∧
        ∃ y ∈ m9 8 1, y ≠ x ∧ g y = g x} =
      (fun z : Sq ↦ (C.chart 0 z : P2)) ''
        {u : Sq | ∃ v : Sq, v ≠ u ∧ old (H v) = old (H u)})
    (hS : Qc S) (hold : Qg old S)
    (hg : Qg g (m9 8 1))
    (p : aac old S → aac old S)
    (hunique : ∀ (x : aac old S) (y : P2), y ∈ S →
      old x = old y → (x : P2) ≠ y → y = (p x : P2))
    (mD : ∀ x ∈ S, ∀ y ∈ S, old x = old y → x ≠ y →
      Nonempty (arZ e old S R x y)) :
    ∀ x ∈ m9 8 1, ∀ y ∈ m9 8 1, g x = g y → x ≠ y →
      Nonempty (arZ e g (m9 8 1) R x y) := by
  obtain ⟨U, V, J, hUK, hVT, hU, hV, _, aas, _, an4⟩ :=
    aczI c hc hcS hci hdis hτ h0 h1 kL
      H hL hKS hKL hcover sign kS hleft hright C hval aEM
  exact Annuli.iSJ hS C.aczH
    (hUK.trans hKS) hVT hU hV hold hg J aas p hunique an4 mD
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "source" => aef.source
theorem aH5.aczd
    {E X ι : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : E → X} {S : Set E} {R W : Set X}
    (Q : Bool → Set E) (mark : Bool → Set X)
    (M : aH5 e f S (Q false ∪ Q true) R)
    (hf : e5 e f S) (he : j3 e R) (i : M.Index)
    (hQ : ∀ b, IsClosed (Q b)) (bQP : Disjoint (Q false) (Q true))
    (gZq : Disjoint (mark false) (mark true))
    (hmark : ∀ b, MapsTo f (S ∩ Q b) (mark b))
    (hin : MapsTo f S R) (cW : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ Q false ∪ Q true)
    (fxJ : (M.pieces i ∩ Q false).Nonempty) (iY3 : (M.pieces i ∩ Q true).Nonempty)
    (hW : IsOpen W) (hAW : f '' M.pieces i ⊆ W) :
    ∃ (c : Bool → P2 → E) (τ : C3 → X),
      (∀ j, fF (c j) source ∧ InjOn (c j) source ∧ MapsTo (c j) source S) ∧
      Disjoint (c false '' source) (c true '' source) ∧
      e5 e τ iG ∧ InjOn τ iG ∧ MapsTo τ iG R ∧ MapsTo τ iG W ∧
      (∀ j p, p ∈ source → f (c j p) = τ (aIu j p)) ∧
      S ∩ f ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source ∧
      (∀ j, c j '' arm 0 = M.pieces (if j then M.mate i else i)) ∧
      (∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1) ∧
      (∀ j p, p ∈ source → (c j p ∈ Q false ↔ p.1 = 0)) ∧
      (∀ j p, p ∈ source → (c j p ∈ Q true ↔ p.1 = 1)) := by
  have hball := (M.fwn i).mpr
    (fxJ.mono (inter_subset_inter_right _ subset_union_left))
  obtain ⟨c, τ, hcs, hdis, hτ, nge, hτR, hτW, hval, kL, hcenter, a4U, lW⟩ :=
    M.neD hf he i hball hin cW hW hAW
  have hci (j : Bool) : InjOn (c j) source := by
    intro x hx y hy h
    exact congrArg Subtype.val ((hcs j).2.1.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  have hτi : InjOn τ iG := by
    intro x hx y hy h
    exact congrArg Subtype.val (nge.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  have hpair (t : I) : f (c false (t, 0)) = f (c true (t, 0)) := by
    rw [hval false _ ⟨t.property, by norm_num⟩, hval true _ ⟨t.property, by norm_num⟩]
    simp [aIu]
  have hm0 : (c false '' arm 0 ∩ Q false).Nonempty := by simpa [hcenter] using fxJ
  have hm1 : (c false '' arm 0 ∩ Q true).Nonempty := by simpa [hcenter] using iY3
  rcases acy1 Q mark f c (fun j ↦ (hcs j).2.2)
    bQP gZq hmark lW hpair hm0 hm1 with horder | horder
  · have hs (j : Bool) := gd0 (hcs j).1.continuousOn
      (hQ false) (hQ true) bQP (lW j) (horder j).1 (horder j).2
    exact ⟨c, τ, fun j ↦ ⟨(hcs j).1, hci j, (hcs j).2.2⟩, hdis, hτ, hτi,
      hτR, hτW, hval, kL, hcenter, a4U, fun j ↦ (hs j).1, fun j ↦ (hs j).2⟩
  · let c' (j : Bool) := c j ∘ b8h
    let τ' := τ ∘ cW6
    have hc' (j : Bool) : fF (c' j) source :=
      (hcs j).1.comp krG cp9
    have dVr (j : Bool) : InjOn (c' j) source := by
      intro x hx y hy hxy
      exact gY4.injective
        (hci j (cp9 hx) (cp9 hy) hxy)
    have hcS' (j : Bool) : MapsTo (c' j) source S :=
      (hcs j).2.2.comp cp9
    have him (j : Bool) : c' j '' source = c j '' source := by
      rw [show c' j = c j ∘ b8h from rfl, image_comp, krH]
    have bAn : τ' '' iG = τ '' iG := by
      rw [show τ' = τ ∘ cW6 from rfl, image_comp, nfK]
    have ht' : InjOn τ' iG := by
      intro x hx y hy hxy
      exact ksw.injective
        (hτi (dik hx) (dik hy) hxy)
    have b3k (j : Bool) (p : P2) (hp : p ∈ source) :
        c' j p ∈ Q false ∪ Q true ↔ p.1 = 0 ∨ p.1 = 1 := by
      change c j (b8h p) ∈ Q false ∪ Q true ↔ _
      rw [lW j _ (cp9 hp), e5o]
      dsimp only
      constructor <;> rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    have hs (j : Bool) := gd0 (hc' j).continuousOn
      (hQ false) (hQ true) bQP (b3k j)
      (show c' j (0, 0) ∈ Q false by simpa [c', e5o] using (horder j).2)
      (show c' j (1, 0) ∈ Q true by simpa [c', e5o] using (horder j).1)
    refine ⟨c', τ', fun j ↦ ⟨hc' j, dVr j, hcS' j⟩, ?_, rA4 hτ,
      ht', hτR.comp dik, hτW.comp dik,
      ?_, ?_, ?_, ?_, fun j ↦ (hs j).1, fun j ↦ (hs j).2⟩
    · simpa only [him] using hdis
    · intro j p hp
      exact hval j _ (cp9 hp)
    · simpa only [bAn, him] using kL
    · intro j
      rw [show c' j = c j ∘ b8h from rfl, image_comp, i2h]
      exact hcenter j
    · intro z hz
      change τ (cW6 z) ∈ frontier R ↔ _
      rw [a4U _ (dik hz), nfL]
      dsimp only
      constructor <;> rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
theorem krD
    {B Q A E : Set P2} (hB : c8 P2 B Q) (hQA : Q ⊆ A)
    {c : P2 → P2} (hc : fF c source) (hci : InjOn c source)
    {t : ℝ} (ht : t = 0 ∨ t = 1)
    (htrace : ∀ p ∈ source, c p ∈ Q ↔ p.1 = t)
    (hcover : E ∪ c '' source = A)
    (kS : E ∩ (c '' source) = c '' (arm (-1) ∪ arm 1)) :
    c8 ℝ (E ∩ Q) {c (t,-1),c (t,1)} := by
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl|rfl <;> norm_num
  have krE := ndZ htI
  have hm : (t,-1) ∈ source := ⟨htI,by norm_num⟩
  have hp : (t,1) ∈ source := ⟨htI,by norm_num⟩
  have hne : c (t,-1) ≠ c (t,1) := by
    intro h
    have hh := congrArg Prod.snd (hci hm hp h)
    norm_num at hh
  have hU : c8 ℝ (c '' dvC t) {c (t,-1),c (t,1)} := by
    simpa only [image_pair] using (ryd t).aqT hc krE hci
  have hUQ : c '' dvC t ⊆ Q := by
    rintro _ ⟨p,hp,rfl⟩
    exact (htrace p (krE hp)).mpr hp.1
  obtain ⟨Z,hZ,hUZ,nZ⟩ := hB.bG2 hU hUQ hne
  have acl4 : ({c (t,-1),c (t,1)} : Set P2) ⊆ E := by
    rintro x (rfl|rfl)
    · exact (kS.symm.subset ⟨(t,-1),Or.inl ⟨htI,rfl⟩,rfl⟩).1
    · exact (kS.symm.subset ⟨(t,1),Or.inr ⟨htI,rfl⟩,rfl⟩).1
  have hEU : E ∩ (c '' dvC t) ⊆ {c (t,-1),c (t,1)} := by
    rintro _ ⟨hx,⟨p,hp,rfl⟩⟩
    obtain ⟨q,hq,heq⟩ := kS.subset ⟨hx,⟨p,krE hp,rfl⟩⟩
    have hqS : q ∈ source := by
      rcases hq with h|h <;> exact ⟨h.1,by rw [show q.2 = _ from h.2]; norm_num⟩
    have emC : q = p := hci hqS (krE hp) heq
    subst q
    rcases hq with h|h
    · exact Or.inl (congrArg c (Prod.ext hp.1 h.2))
    · exact Or.inr (congrArg c (Prod.ext hp.1 h.2))
  have hEQ : E ∩ Q = Z := by
    ext x
    constructor
    · rintro ⟨hx,hxQ⟩
      rcases hUZ.symm.subset hxQ with hxU|hxZ
      · exact hZ.1 (hEU ⟨hx,hxU⟩)
      · exact hxZ
    · intro hxZ
      have hxQ := hUZ.subset (Or.inr hxZ)
      refine ⟨?_,hxQ⟩
      rcases hcover.symm.subset (hQA hxQ) with hxE|⟨p,hp,hpx⟩
      · exact hxE
      · have hpQ : c p ∈ Q := hpx.symm ▸ hxQ
        have hxU : x ∈ c '' dvC t :=
          ⟨p,⟨(htrace p hp).mp hpQ,hp.2⟩,hpx⟩
        exact acl4 (nZ.subset ⟨hxU,hxZ⟩)
  exact hEQ.symm ▸ hZ
theorem acl5
    {B₀ B₁ Q₀ Q₁ A E : Set P2}
    (hB₀ : c8 P2 B₀ Q₀) (hB₁ : c8 P2 B₁ Q₁)
    (rye : Q₀ ⊆ A) (ryf : Q₁ ⊆ A) (hdis : Disjoint Q₀ Q₁)
    {c : P2 → P2} (hc : fF c source) (hci : InjOn c source)
    (kZ : ∀ p ∈ source, c p ∈ Q₀ ∪ Q₁ ↔ p.1 = 0 ∨ p.1 = 1)
    (o9 : (c '' arm 0 ∩ Q₀).Nonempty) (hinner : (c '' arm 0 ∩ Q₁).Nonempty)
    (hcover : E ∪ c '' source = A)
    (kS : E ∩ (c '' source) = c '' (arm (-1) ∪ arm 1)) :
    ∃ t₀ t₁ : ℝ, ((t₀ = 0 ∧ t₁ = 1) ∨ (t₀ = 1 ∧ t₁ = 0)) ∧
      (∀ p ∈ source, c p ∈ Q₀ ↔ p.1 = t₀) ∧
      (∀ p ∈ source, c p ∈ Q₁ ↔ p.1 = t₁) ∧
      c8 ℝ (E ∩ Q₀) {c (t₀,-1),c (t₀,1)} ∧
      c8 ℝ (E ∩ Q₁) {c (t₁,-1),c (t₁,1)} := by
  have hQ₀ : IsClosed Q₀ := hB₀.aGR rfl ▸ isClosed_frontier
  have hQ₁ : IsClosed Q₁ := hB₁.aGR rfl ▸ isClosed_frontier
  rcases krF c hdis kZ o9 hinner with horder|horder
  · obtain ⟨h0,h1⟩ := gd0 hc.continuousOn hQ₀ hQ₁ hdis
      kZ horder.1 horder.2
    exact ⟨0,1,Or.inl ⟨rfl,rfl⟩,h0,h1,
      krD hB₀ rye hc hci (Or.inl rfl) h0 hcover kS,
      krD hB₁ ryf hc hci (Or.inr rfl) h1 hcover kS⟩
  · have hp : ∀ p ∈ source, c p ∈ Q₁ ∪ Q₀ ↔ p.1 = 0 ∨ p.1 = 1 := by
      simpa only [union_comm] using kZ
    obtain ⟨h0,h1⟩ := gd0 hc.continuousOn hQ₁ hQ₀ hdis.symm
      hp horder.1 horder.2
    exact ⟨1,0,Or.inr ⟨rfl,rfl⟩,h1,h0,
      krD hB₀ rye hc hci (Or.inr rfl) h1 hcover kS,
      krD hB₁ ryf hc hci (Or.inl rfl) h0 hcover kS⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
theorem acmg
    {S T : Set P2}
    (hS : c8 P2 S (frontier S))
    (hT : c8 P2 T (frontier T)) (hST : S ⊆ interior T)
    (c : P2 → P2) (hc : fF c source) (hci : InjOn c source)
    (hin : MapsTo c source (T \ interior S))
    (kZ : ∀ p ∈ source, c p ∈ frontier T ∪ frontier S ↔ p.1 = 0 ∨ p.1 = 1)
    (o9 : (c '' arm 0 ∩ frontier T).Nonempty)
    (hinner : (c '' arm 0 ∩ frontier S).Nonempty) :
    ∃ E : Set P2, c8 P2 E (frontier E) ∧
      E ∪ c '' source = T \ interior S ∧
      E ∩ (c '' source) = c '' (arm (-1) ∪ arm 1) ∧
      E ⊆ T \ interior S ∧
      frontier E = (E ∩ (frontier T ∪ frontier S)) ∪ c '' (arm (-1) ∪ arm 1) := by
  have hdis : Disjoint (frontier T) (frontier S) :=
    disjoint_left.mpr (fun x hxT hxS => hxT.2 (hST (hS.1 hxS)))
  rcases krF c hdis kZ o9 hinner with horder | horder
  · obtain ⟨h0,h1⟩ := gd0 hc.continuousOn isClosed_frontier
      isClosed_frontier hdis kZ horder.1 horder.2
    exact ryg hS hT hST c hc hci hin h0 h1
  · let c' := c ∘ b8h
    have hc' : fF c' source :=
      hc.comp krG cp9
    have hi' : InjOn c' source := by
      intro x hx y hy hxy
      exact gY4.injective
        (hci (cp9 hx) (cp9 hy) hxy)
    have hp' : ∀ p ∈ source, c' p ∈ frontier T ∪ frontier S ↔ p.1 = 0 ∨ p.1 = 1 := by
      intro p hp
      change c (b8h p) ∈ frontier T ∪ frontier S ↔ _
      rw [kZ _ (cp9 hp),e5o]
      dsimp only
      constructor <;> rintro (h|h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    have hzero : c' (0,0) ∈ frontier T := by
      simpa only [c',Function.comp_apply,e5o,sub_zero] using horder.2
    have hone : c' (1,0) ∈ frontier S := by
      simpa only [c',Function.comp_apply,e5o,sub_self] using horder.1
    obtain ⟨h0,h1⟩ := gd0 hc'.continuousOn isClosed_frontier
      isClosed_frontier hdis hp' hzero hone
    have hsource : c' '' source = c '' source := by
      rw [show c' = c ∘ b8h from rfl,image_comp,krH]
    have amI : c' '' (arm (-1) ∪ arm 1) = c '' (arm (-1) ∪ arm 1) := by
      rw [show c' = c ∘ b8h from rfl,image_comp,image_union,
        i2h,i2h]
    simpa only [hsource,amI] using ryg hS hT hST c' hc' hi'
      (hin.comp cp9) h0 h1
end PoincareMT.aY.dO.Annuli
end
