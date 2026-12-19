/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.MetricSpace.Thickening
import PoincareCore.Part119
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => ContDiffOn
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContDiff
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => IsManifold
local notation:max "Qh" => MDifferentiableAt
local notation:max "Qi" => MeasurableSpace
local notation:max "Qj" => HasCompactSupport
local notation:max "Qk" => ContDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace NNReal
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} {M : Type*} [Qc M]
  [Qi M] [BorelSpace M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
def aep.fbU (φ : aep D Ω) : aep D Ω :=
  ⟨fun x => φ x - D.laplacian φ x,
    φ.smooth.sub (D.bBM φ.smooth),
    φ.hasCompactSupport.sub (D.cGg φ.hasCompactSupport),
    (tsupport_sub _ _).trans (union_subset φ.support_subset
      ((D.cyq φ).trans φ.support_subset))⟩
theorem aep.toL2_oneSubLaplacianTest (φ : aep D Ω) :
    toL2 D Ω (φ.fbU : aeI D Ω) = φ.bZT := by
  rw [toL2_coe]
  apply Lp.ext
  exact φ.fbU.memLp.coeFn_toLp.trans
    φ.e9U.coeFn_toLp.symm
theorem tm4 (hΩ : IsOpen Ω) (φ : aep D Ω) :
    ceE D Ω
      (toDomainL2 D Ω (φ.fbU : aeI D Ω)) = (φ : aeI D Ω) := by
  apply ext_inner_right ℝ
  intro u
  rw [gm4, enV hΩ.measurableSet,
    φ.toL2_oneSubLaplacianTest, jg6]
theorem n7T (hΩ : IsOpen Ω) (φ : aep D Ω) :
    buZ D Ω
      (toDomainL2 D Ω (φ.fbU : aeI D Ω)) =
        toDomainL2 D Ω (φ : aeI D Ω) := by
  change toDomainL2 D Ω (ceE D Ω _) = _
  rw [tm4 hΩ]
theorem tm5 (hΩ : IsOpen Ω)
    (m : ℕ) (φ : aep D Ω) :
    ((buZ D Ω) ^ m)
      (toDomainL2 D Ω (((aep.fbU)^[m]) φ : aeI D Ω)) =
        toDomainL2 D Ω (φ : aeI D Ω) := by
  induction m generalizing φ with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Function.iterate_succ_apply, mul_apply_eq_comp,
      ih, n7T hΩ]
theorem tm6 (D : aO g)
    (hn : 0 < n) (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω)) (t : ℝ≥0) :
    Commute (bEY D Ω hn hΩ hc t) (buZ D Ω) := by
  apply ContinuousLinearMap.ext
  intro f
  apply (aWc D Ω hn hΩ hc).repr.injective
  ext i
  simp only [mul_apply_eq_comp, bEY,
    Poincare.Analysis.Dirichlet.Spectral.eKb,
    jhX D Ω hn hΩ hc]
  ring
theorem tm7 (D : aO g)
    (hn : 0 < n) (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω))
    (t : ℝ≥0) (m : ℕ) (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    bEY D Ω hn hΩ hc t (((buZ D Ω)^m) f) =
      ((buZ D Ω)^m) (bEY D Ω hn hΩ hc t f) :=
  DFunLike.congr_fun ((tm6 D hn hΩ hc t).pow_right m).eq f
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
open PoincareMT Filter Set VectorField
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Geometry.Riemannian.aIX
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
private theorem tod
    {g : RiemannianMetric n M} (D : aO g) {u : M → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (aze : ∀ x (v w : Qf (𝓡 n) x), D.k8 u x v w = g.inner x v w)
    (x : M) (v : Qf (𝓡 n) x) :
    D.connection (D.gradient u) x v = v := by
  apply (g.akx x).injective
  ext w
  rw [← D.aHf (hu x), aze]
theorem toe
    {g : RiemannianMetric n M} (D : aO g)
    {F : M → EuclideanSpace ℝ (Fin n)}
    (hF : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ F)
    (d7 : ∀ x (v w : TangentSpace (𝓡 n) x), g.inner x v w =
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w))
    {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (aze : ∀ x (v w : TangentSpace (𝓡 n) x), D.k8 u x v w = g.inner x v w) :
    let V : M → EuclideanSpace ℝ (Fin n) :=
      fun x => mfderiv (𝓡 n) (𝓡 n) F x (D.gradient u x)
    ContMDiff (𝓡 n) (𝓡 n) ∞ V ∧
      ∀ x, mfderiv (𝓡 n) (𝓡 n) V x = mfderiv (𝓡 n) (𝓡 n) F x := by
  let V : M → EuclideanSpace ℝ (Fin n) :=
    fun x => mfderiv (𝓡 n) (𝓡 n) F x (D.gradient u x)
  let gE := RiemannianMetric.aFI n
  let DE := gE.a6k
  have hlocal (x : M) : ContMDiffAt (𝓡 n) (𝓡 n) ∞ V x ∧
      mfderiv (𝓡 n) (𝓡 n) V x = mfderiv (𝓡 n) (𝓡 n) F x := by
    let e := (hF x).localInverse
    let Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      mpullback (𝓡 n) (𝓡 n) e (D.gradient u)
    have he : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e (F x) := (hF x).localInverse_contMDiffAt
    have hei (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ e.source) :
        (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible :=
      ⟨(e.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ hy).mfderivToContinuousLinearEquiv
        (by simp), rfl⟩
    have hinv : ∀ᶠ y in 𝓝 (F x), (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible :=
      Filter.mem_of_superset (e.open_source.mem_nhds (hF x).localInverse_mem_source) hei
    have cOm : ∀ᶠ y in 𝓝 (F x), ∀ v w : EuclideanSpace ℝ (Fin n),
        gE.inner y v w = g.inner (e y) (mfderiv (𝓡 n) (𝓡 n) e y v)
          (mfderiv (𝓡 n) (𝓡 n) e y w) := by
      filter_upwards [e.open_source.mem_nhds (hF x).localInverse_mem_source] with y hy v w
      have heq : F ∘ e =ᶠ[𝓝 y] id :=
        Filter.mem_of_superset (e.open_source.mem_nhds hy) (hF x).localInverse_eqOn_right
      have hd := mfderiv_comp y (hF.mdifferentiable (by simp) (e y))
        ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
      rw [heq.mfderiv_eq, mfderiv_id] at hd
      rw [d7]
      have hv := congrArg (fun L => L v) hd
      have hw := congrArg (fun L => L w) hd
      exact congrArg₂ (inner ℝ) hv hw
    have n9g : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
        (fun y => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y
          (E := TangentSpace (𝓡 n)) (Y y)) (F x) :=
      (D.aH7 (hu (e (F x)))).mpullback_vectorField_preimage
        he hinv.self_of_nhds (by simp)
    have hY : ContMDiffAt (𝓡 n) (𝓡 n) ∞ Y (F x) := by
      rw [Bundle.contMDiffAt_totalSpace] at n9g
      simpa using n9g.2
    have hYd : DifferentiableAt ℝ Y (F x) :=
      (contMDiffAt_iff_contDiffAt.mp hY).differentiableAt (by simp)
    have hDY (v : EuclideanSpace ℝ (Fin n)) : fderiv ℝ Y (F x) v = v := by
      have hconn := DE.bZP D he hinv cOm
        ((D.aH7 (hu (e (F x)))).mdifferentiableAt (by simp)) v
      rw [tod D hu aze, hinv.self_of_nhds.inverse_apply_self] at hconn
      change DE.connection Y (F x) v = v at hconn
      rw [DE.buP hYd] at hconn
      unfold aO.aeZ at hconn
      rw [DE.bbL] at hconn
      have hzero : fderiv ℝ gE.jd (F x) = 0 := by
        change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) => innerSL ℝ) (F x) = 0
        exact fderiv_const_apply _
      rw [hzero] at hconn
      simpa [asL] using hconn
    have iJ : V =ᶠ[𝓝 x] Y ∘ F := by
      filter_upwards [(hF x).localInverse_eventuallyEq_left.eventually_nhds,
        hF.contMDiff.continuous.continuousAt.eventually
          (e.open_source.mem_nhds (hF x).localInverse_mem_source)] with y hleft hy
      have bxs : e ∘ F =ᶠ[𝓝 y] id := hleft
      have hd := mfderiv_comp y
        ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
        (hF.mdifferentiable (by simp) y)
      rw [bxs.mfderiv_eq, mfderiv_id] at hd
      change mfderiv (𝓡 n) (𝓡 n) F y (D.gradient u y) =
        (mfderiv (𝓡 n) (𝓡 n) e (F y)).inverse (D.gradient u (e (F y)))
      have tof : e (F y) = y := bxs.self_of_nhds
      symm
      apply (hei (F y) hy).inverse_apply_eq.mpr
      have hg : (show EuclideanSpace ℝ (Fin n) from D.gradient u y) =
          D.gradient u (e (F y)) :=
        congrArg (fun q : M => (show EuclideanSpace ℝ (Fin n) from D.gradient u q)) tof.symm
      exact ((congrArg (fun L => L (D.gradient u y)) hd).symm.trans hg).symm
    refine ⟨(hY.comp x (hF.contMDiff x)).congr_of_eventuallyEq iJ, ?_⟩
    rw [iJ.mfderiv_eq, mfderiv_comp x (hY.mdifferentiableAt (by simp))
      (hF.mdifferentiable (by simp) x)]
    ext v
    rw [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
    exact hDY _
  exact ⟨fun x => (hlocal x).1, fun x => (hlocal x).2⟩
theorem toc
    {m : ℕ} {S : Type*} [Qc S]
    [Qe (Qa ℝ (Fin m)) S] [Qg (𝓡 m) ∞ S]
    {g : RiemannianMetric n M} (D : aO g)
    {F : M → Qa ℝ (Fin n)}
    (hF : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ F)
    (d7 : ∀ x (v w : Qf (𝓡 n) x), g.inner x v w =
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w))
    {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (aze : ∀ x (v w : Qf (𝓡 n) x), D.k8 u x v w = g.inner x v w)
    {b : S → M} (hb : ContMDiff (𝓡 m) (𝓡 n) ∞ b)
    (hunit : ∀ z, g.inner (b z) (D.gradient u (b z)) (D.gradient u (b z)) = 1) :
    ∃ N : S → Qa ℝ (Fin n), ContMDiff (𝓡 m) (𝓡 n) ∞ N ∧
      (∀ z, N z = mfderiv (𝓡 n) (𝓡 n) F (b z) (D.gradient u (b z))) ∧
      (∀ z, ‖N z‖ = 1) ∧
      ∀ z, mfderiv (𝓡 m) (𝓡 n) N z = mfderiv (𝓡 m) (𝓡 n) (F ∘ b) z := by
  obtain ⟨hV, hdV⟩ := toe D hF d7 hu aze
  let V : M → Qa ℝ (Fin n) :=
    fun x => mfderiv (𝓡 n) (𝓡 n) F x (D.gradient u x)
  refine ⟨V ∘ b, hV.comp hb, fun _ => rfl, ?_, ?_⟩
  · intro z
    have h := hunit z
    rw [d7] at h
    change inner ℝ (V (b z)) (V (b z)) = 1 at h
    rw [real_inner_self_eq_norm_sq] at h
    change ‖V (b z)‖ = 1
    nlinarith [norm_nonneg (V (b z))]
  · intro z
    rw [mfderiv_comp z (hV.mdifferentiable (by simp) (b z)) (hb.mdifferentiable (by simp) z),
      mfderiv_comp z (hF.mdifferentiable (by simp) (b z)) (hb.mdifferentiable (by simp) z), hdV]
end Poincare.Geometry.Riemannian.aIX
end
end
section
open Set MeasureTheory Filter
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qi M] [BorelSpace M] [T3Space M]
  [Qe (Qa ℝ (Fin (n + 1))) M]
  [Qg (𝓡 (n + 1)) ∞ M]
noncomputable def RiemannianMetric.aTd
    (g : RiemannianMetric (n + 1) M)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f) (t : ℝ) : ℝ :=
  (g.awL hf (g.ahS hf) (g.atu hf) t).real univ
theorem RiemannianMetric.jeR
    (g : RiemannianMetric (n + 1) M)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f) (t : ℝ) :
    0 ≤ g.aTd hf t := ENNReal.toReal_nonneg
namespace aO
variable {g : RiemannianMetric (n + 1) M} (D : aO g)
  {f : M → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
omit [Qi M] [BorelSpace M] in
private theorem ocP {I : Set ℝ} (hI : IsOpen I)
    (kZ : IsProperMap (I.restrictPreimage f))
    (hreg : ∀ x, f x ∈ I → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {t : ℝ} (ht : t ∈ I) :
    ∃ χ : M → ℝ, ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ χ ∧ Qj χ ∧
      tsupport χ ⊆ g.ahS hf ∧
      (∀ᶠ c in 𝓝 t, ∀ x, f x = c → χ =ᶠ[𝓝 x] 1) := by
  obtain ⟨a, b, -, htab, jop⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds ht)
  have hK := Poincare.bRN.dxc kZ jop
  have hKU : f ⁻¹' Icc a b ⊆ g.ahS hf := by
    intro x hx
    exact (g.cx4 hf x).mpr (hreg x (jop hx))
  obtain ⟨χ, hχ, hχc, hχs, -, awy⟩ :=
    fCo (n := n + 1) hK (g.ahS hf).isOpen hKU
  refine ⟨χ, hχ, hχc, hχs, ?_⟩
  filter_upwards [htab] with c hc
  intro x hx
  exact awy x (by change f x ∈ Icc a b; rwa [hx])
private theorem tzf {χ : M → ℝ} {t : ℝ}
    (hχ : ∀ x, f x = t → χ x = 1) :
    g.aTd hf t =
      ∫ z, χ (aai f (g.ahS hf) t z)
        ∂g.awL hf (g.ahS hf) (g.atu hf) t := by
  have heq : (fun z => χ (aai f (g.ahS hf) t z)) = fun _ => (1 : ℝ) :=
    funext fun z => hχ _ z.2
  rw [heq, integral_const]
  simp [RiemannianMetric.aTd]
include hf in
omit [Qi M] [BorelSpace M] [T3Space M] in
private theorem tzg {χ : M → ℝ} {x : M}
    (hx : mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hχ : χ =ᶠ[𝓝 x] 1) :
    D.dlB f χ x = D.a3M f x /
      g.cV x (g.gradient f x) := by
  have hq : 0 < D.aiZ f x :=
    Real.sqrt_pos.mp ((g.b8S f x).mpr hx)
  have oR : D.gradient χ x = 0 := by
    unfold gradient
    rw [Poincare.aMc hχ]
    change (g.inner x).inverse (mvfderiv (𝓡 (n + 1)) (fun _ : M => (1 : ℝ)) x) = 0
    simp [mvfderiv]
  rw [D.ocO hf x hq, oR, hχ.eq_of_nhds]
  simp only [map_zero, zero_apply, zero_div, Pi.one_apply, one_mul, zero_add]
  rfl
theorem g6M
    {I : Set ℝ} (hI : IsOpen I)
    (kZ : IsProperMap (I.restrictPreimage f))
    (hreg : ∀ x, f x ∈ I → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {t : ℝ} (ht : t ∈ I) :
    IsFiniteMeasure (g.awL hf (g.ahS hf)
      (g.atu hf) t) := by
  obtain ⟨χ, hχ, hχc, hχs, awy⟩ := ocP hf hI kZ hreg ht
  have hi := g.hM8 hf (g.ahS hf)
    (g.atu hf) t hχ.continuous hχc hχs
  have heq : (fun z => χ (aai f (g.ahS hf) t z)) = fun _ => (1 : ℝ) :=
    funext fun z => (awy.self_of_nhds _ z.2).eq_of_nhds
  change Integrable (fun z => χ (aai f (g.ahS hf) t z)) _ at hi
  rw [heq] at hi
  exact (integrable_const_iff_isFiniteMeasure (by norm_num : (1 : ℝ) ≠ 0)).mp hi
theorem fCQ
    {I : Set ℝ} (hI : IsOpen I)
    (kZ : IsProperMap (I.restrictPreimage f))
    (hreg : ∀ x, f x ∈ I → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) :
    Qb ℝ ∞ (g.aTd hf) I ∧
      ∀ t ∈ I, HasDerivAt (g.aTd hf)
        (∫ z, D.a3M f
            (aai f (g.ahS hf) t z) /
          g.cV (aai f (g.ahS hf) t z)
            (g.gradient f (aai f (g.ahS hf) t z))
          ∂g.awL hf (g.ahS hf)
            (g.atu hf) t) t := by
  have hlocal (t : ℝ) (ht : t ∈ I) :
      Qk ℝ ∞ (g.aTd hf) t ∧
      HasDerivAt (g.aTd hf)
        (∫ z, D.a3M f
            (aai f (g.ahS hf) t z) /
          g.cV (aai f (g.ahS hf) t z)
            (g.gradient f (aai f (g.ahS hf) t z))
          ∂g.awL hf (g.ahS hf)
            (g.atu hf) t) t := by
    obtain ⟨χ, hχ, hχc, hχs, awy⟩ := ocP hf hI kZ hreg ht
    have heq : g.aTd hf =ᶠ[𝓝 t]
        fun c => ∫ z, χ (aai f (g.ahS hf) c z)
          ∂g.awL hf (g.ahS hf) (g.atu hf) c := by
      filter_upwards [awy] with c hc
      exact tzf hf (fun x hx => (hc x hx).eq_of_nhds)
    refine ⟨((D.tzh hf (g.ahS hf)
      (g.atu hf) hχ hχc hχs).contDiffAt).congr_of_eventuallyEq heq, ?_⟩
    have hd := (D.kVE hf (g.ahS hf)
      (g.atu hf) hχ hχc hχs t).congr_of_eventuallyEq heq
    apply hd.congr_deriv
    apply integral_congr_ae
    filter_upwards [] with z
    exact D.tzg hf
      (g.atu hf _ z.1.2) (awy.self_of_nhds _ z.2)
  exact ⟨fun t ht => (hlocal t ht).1.contDiffWithinAt, fun t ht => (hlocal t ht).2⟩
end aO
end PoincareMT
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT.q6
open Poincare.Riemannian.aVo ah8 aRH
variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem jh7
    {f : P → E} {K O : Set P} {n : ℕ∞ω}
    (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hf : Qb ℝ n f O) (hsupp : Function.support f ⊆ K) :
    Qd ℝ n f := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ K
  · exact hf.contDiffAt (hO.mem_nhds (hKO hx))
  · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact Function.notMem_support.mp (fun hy' => hy (hsupp hy'))
variable [FiniteDimensional ℝ P] [Qi P] [BorelSpace P]
  {μ : Measure P} [Measure.IsAddHaarMeasure μ]
theorem jh8
    {q : P → ℝ} (hq : Qd ℝ ∞ q) (hqc : Qj q) (d : P) :
    ∫ x, fderiv ℝ q x d ∂μ = 0 := by
  have hqi : Integrable q μ := hq.continuous.integrable_of_hasCompactSupport hqc
  have hdi : Integrable (fun x => fderiv ℝ q x d) μ :=
    ((hq.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
      |>.integrable_of_hasCompactSupport (hqc.fderiv_apply ℝ d)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := fun _ : P => (1 : ℝ)) (g := q) (v := d)
    (by simp) (by simpa using hdi)
    (by simpa using hqi) (fun _ _ => differentiableAt_const (1 : ℝ))
    (fun x _ => hq.differentiable (by simp) x)
  simpa using h
omit [FiniteDimensional ℝ P] [Qi P] [BorelSpace P] in
theorem sPr
    (A : P → P →L[ℝ] E →L[ℝ] E) (V : P → E) (d : P) :
    Function.support (fun x => awb A V x d) ⊆ tsupport V := by
  intro x hx
  by_contra h
  have hV := image_eq_zero_of_notMem_tsupport h
  have hd := fderiv_of_notMem_tsupport (𝕜 := ℝ) h
  exact hx (by simp [awb, hV, hd])
omit [FiniteDimensional ℝ P] in
theorem kLU
    {A : P → P →L[ℝ] E →L[ℝ] E}
    {G : P → E →L[ℝ] E →L[ℝ] ℝ} {V W : P → E} {O : Set P}
    (hO : IsOpen O) (hA : Qb ℝ ∞ A O) (hG : Qb ℝ ∞ G O)
    (hV : Qb ℝ ∞ V O) (hW : Qb ℝ ∞ W O)
    (hVc : Qj V) (hVO : tsupport V ⊆ O) (d : P) :
    Integrable (fun x => G x (awb A V x d) (W x)) μ ∧
      Integrable (fun x => G x (V x) (awb A W x d)) μ := by
  have hDV : Qb ℝ ∞ (fun x => awb A V x d) O := by
    intro x hx
    exact (jh6
      (hA.contDiffAt (hO.mem_nhds hx)) (hV.contDiffAt (hO.mem_nhds hx)) d).contDiffWithinAt
  have hDW : Qb ℝ ∞ (fun x => awb A W x d) O := by
    intro x hx
    exact (jh6
      (hA.contDiffAt (hO.mem_nhds hx)) (hW.contDiffAt (hO.mem_nhds hx)) d).contDiffWithinAt
  have hsL : Function.support (fun x => G x (awb A V x d) (W x))
      ⊆ tsupport V := by
    intro x hx
    apply sPr A V d
    intro hz
    exact hx (by simp [hz])
  have hsR : Function.support (fun x => G x (V x) (awb A W x d))
      ⊆ tsupport V := by
    intro x hx
    apply subset_tsupport
    intro hz
    exact hx (by simp [hz])
  constructor
  · exact (jh7 (isClosed_tsupport V) hO hVO
      ((hG.clm_apply hDV).clm_apply hW) hsL).continuous
      |>.integrable_of_hasCompactSupport (hVc.mono' hsL)
  · exact (jh7 (isClosed_tsupport V) hO hVO
      ((hG.clm_apply hV).clm_apply hDW) hsR).continuous
      |>.integrable_of_hasCompactSupport (hVc.mono' hsR)
theorem nUt
    {A : P → P →L[ℝ] E →L[ℝ] E}
    {G : P → E →L[ℝ] E →L[ℝ] ℝ} {V W : P → E} {O : Set P}
    (hO : IsOpen O) (hA : Qb ℝ ∞ A O) (hG : Qb ℝ ∞ G O)
    (hV : Qb ℝ ∞ V O) (hW : Qb ℝ ∞ W O)
    (hVc : Qj V) (hVO : tsupport V ⊆ O)
    (lV : ∀ x ∈ O, ∀ d : P, ∀ a b : E,
      fderiv ℝ (fun z => G z a b) x d = G x (A x d a) b + G x a (A x d b))
    (d : P) :
    ∫ x, G x (awb A V x d) (W x) ∂μ =
      - ∫ x, G x (V x) (awb A W x d) ∂μ := by
  let q : P → ℝ := fun x => G x (V x) (W x)
  have hqs : Function.support q ⊆ tsupport V := by
    intro x hx
    apply subset_tsupport
    intro hz
    exact hx (by simp [q, hz])
  have hq : Qd ℝ ∞ q := jh7
    (isClosed_tsupport V) hO hVO ((hG.clm_apply hV).clm_apply hW) hqs
  have hprod (x : P) : fderiv ℝ q x d =
      G x (awb A V x d) (W x) +
        G x (V x) (awb A W x d) := by
    by_cases hx : x ∈ tsupport V
    · exact d3M
        ((hG.contDiffAt (hO.mem_nhds (hVO hx))).differentiableAt (by simp))
        ((hV.contDiffAt (hO.mem_nhds (hVO hx))).differentiableAt (by simp))
        ((hW.contDiffAt (hO.mem_nhds (hVO hx))).differentiableAt (by simp))
        (lV x (hVO hx)) d
    · have hqx : x ∉ tsupport q := fun hxq => hx (closure_minimal hqs (isClosed_tsupport V) hxq)
      have hVx := image_eq_zero_of_notMem_tsupport hx
      simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hqx,
        awb, hVx, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]
  have hi := kLU (μ := μ) hO hA hG hV hW hVc hVO d
  have hz := jh8 (μ := μ) hq (hVc.mono' hqs) d
  simp_rw [hprod] at hz
  rw [integral_add hi.1 hi.2] at hz
  linarith
theorem kMj
    {ι : Type*} [Fintype ι] (e : ι → P)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {u V : P → E} {O : Set P}
    (hO : IsOpen O) (hu : Qb ℝ ∞ u O) (hV : Qb ℝ ∞ V O)
    (hB : ∀ x ∈ O, Qk ℝ ∞ B (u x))
    (hΓ : ∀ x ∈ O, Qk ℝ ∞ Γ (u x))
    (lV : ∀ x ∈ O, cOJ B Γ (u x))
    (hVc : Qj V) (hVO : tsupport V ⊆ O) :
    Integrable (fun x => ∑ i, B (u x) (aco Γ u V (e i) x)
      (fderiv ℝ u x (e i))) μ ∧
    Integrable (fun x => B (u x) (V x)
      (∑ i, aco Γ u (fun y => fderiv ℝ u y (e i)) (e i) x)) μ ∧
    (∫ x, ∑ i, B (u x) (aco Γ u V (e i) x) (fderiv ℝ u x (e i)) ∂μ) =
      - ∫ x, B (u x) (V x)
        (∑ i, aco Γ u (fun y => fderiv ℝ u y (e i)) (e i) x) ∂μ := by
  let A := dkg Γ u
  let G : P → E →L[ℝ] E →L[ℝ] ℝ := fun x => B (u x)
  have hA : Qb ℝ ∞ A O := by
    intro x hx
    exact (jhM (hΓ x hx)
      (hu.contDiffAt (hO.mem_nhds hx))).contDiffWithinAt
  have hG : Qb ℝ ∞ G O := by
    intro x hx
    exact ((hB x hx).comp x (hu.contDiffAt (hO.mem_nhds hx))).contDiffWithinAt
  have hW (i : ι) : Qb ℝ ∞ (fun x => fderiv ℝ u x (e i)) O :=
    (hu.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
  have fEb (x : P) (hx : x ∈ O) (d : P) (a b : E) :
      fderiv ℝ (fun z => G z a b) x d = G x (A x d a) b + G x a (A x d b) := by
    simpa [bp4, G, A, dkg] using
      (enK (lV x hx) ((hB x hx).differentiableAt (by simp))
        ((hu.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
        (differentiableAt_const a) (differentiableAt_const b) d)
  have hi (i : ι) := kLU (μ := μ)
    hO hA hG hV (hW i) hVc hVO (e i)
  have heq (i : ι) := nUt (μ := μ)
    hO hA hG hV (hW i) hVc hVO fEb (e i)
  change Integrable (fun x => ∑ i, G x (awb A V x (e i))
      (fderiv ℝ u x (e i))) μ ∧
    Integrable (fun x => G x (V x)
      (∑ i, awb A (fun y => fderiv ℝ u y (e i)) x (e i))) μ ∧ _
  refine ⟨integrable_finsetSum _ (fun i _ => (hi i).1), ?_, ?_⟩
  · simp_rw [map_sum]
    exact integrable_finsetSum _ (fun i _ => (hi i).2)
  · change (∫ x, ∑ i, G x (awb A V x (e i))
        (fderiv ℝ u x (e i)) ∂μ) =
      - ∫ x, G x (V x)
        (∑ i, awb A (fun y => fderiv ℝ u y (e i)) x (e i)) ∂μ
    simp_rw [map_sum]
    rw [integral_finsetSum _ (fun i _ => (hi i).1),
      integral_finsetSum _ (fun i _ => (hi i).2)]
    simp_rw [heq]
    simp only [Finset.sum_neg_distrib]
end PoincareMT.q6
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
theorem jgT
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {f : M → ℝ} {γ : ℝ → M} {I : Set ℝ}
    (hI : IsOpen I) (sIi : IsPreconnected I)
    (hf : ∀ t ∈ I, Qh (𝓡 n) 𝓘(ℝ, ℝ) f (γ t))
    (hreg : ∀ t ∈ I, g.inner (γ t) (D.gradient f (γ t)) (D.gradient f (γ t)) ≠ 0)
    (hγ : IsMIntegralCurveOn (I := 𝓡 n) γ (D.aBx f) I)
    {a t : ℝ} (ha : a ∈ I) (ht : t ∈ I) :
    f (γ t) = f (γ a) + (t - a) := by
  have hd (s : ℝ) (hs : s ∈ I) : HasDerivAt (fun t => f (γ t)) 1 s := by
    have aak := (hγ.isMIntegralCurveAt (hI.mem_nhds hs)).hasMFDerivAt
    have hcomp := (hf s hs).hasMFDerivAt.comp s aak
    have hd' := (hasMFDerivAt_iff_hasFDerivAt.mp hcomp).hasDerivAt
    change HasDerivAt (fun t => f (γ t))
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ s) ((1 : ℝ) • D.aBx f (γ s))) s at hd'
    have he : mvfderiv (𝓡 n) f (γ s) (D.aBx f (γ s)) = 1 := by
      simp only [aBx, map_smul, smul_eq_mul, ← D.aha]
      exact inv_mul_cancel₀ (hreg s hs)
    convert hd' using 1
    simpa [mvfderiv, NormedSpace.fromTangentSpace] using he.symm
  have hr (s : ℝ) : HasDerivAt (fun t => f (γ a) + (t - a)) 1 s := by
    simpa using ((hasDerivAt_id s).sub_const a).const_add (f (γ a))
  exact hI.eqOn_of_deriv_eq sIi
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s _ => (hr s).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv.trans (hr s).deriv.symm) ha (by simp) ht
end PoincareMT.aO
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
private theorem sIe
    {n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    [Qe (Qa ℝ (Fin n)) N] [Qg (𝓡 n) ∞ N]
    {g : RiemannianMetric n M} {h : RiemannianMetric n N}
    (D : aO g) (D' : aO h)
    {F : M → N} {u : N → ℝ} {x : M}
    (hF : Qh (𝓡 n) (𝓡 n) F x)
    (hu : Qh (𝓡 n) 𝓘(ℝ, ℝ) u (F x))
    (hinv : (mfderiv (𝓡 n) (𝓡 n) F x).IsInvertible)
    (d7 : ∀ a b : Qf (𝓡 n) x, g.inner x a b =
      h.inner (F x) (mfderiv (𝓡 n) (𝓡 n) F x a)
        (mfderiv (𝓡 n) (𝓡 n) F x b)) :
    mfderiv (𝓡 n) (𝓡 n) F x (D.gradient (u ∘ F) x) = D'.gradient u (F x) := by
  rw [D.cX1 D' hF hu hinv d7]
  exact hinv.self_apply_inverse _
private theorem sIf
    {n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    [Qe (Qa ℝ (Fin n)) N] [Qg (𝓡 n) ∞ N]
    {g : RiemannianMetric n M} {h : RiemannianMetric n N}
    (D : aO g) (D' : aO h)
    {F : M → N} {u : N → ℝ} {x : M}
    (hF : Qh (𝓡 n) (𝓡 n) F x)
    (hu : Qh (𝓡 n) 𝓘(ℝ, ℝ) u (F x))
    (hinv : (mfderiv (𝓡 n) (𝓡 n) F x).IsInvertible)
    (d7 : ∀ a b : Qf (𝓡 n) x, g.inner x a b =
      h.inner (F x) (mfderiv (𝓡 n) (𝓡 n) F x a)
        (mfderiv (𝓡 n) (𝓡 n) F x b)) :
    g.cV x (D.gradient (u ∘ F) x) =
        h.cV (F x) (D'.gradient u (F x)) ∧
      mfderiv (𝓡 n) (𝓡 n) F x (D.aBx (u ∘ F) x) =
        D'.aBx u (F x) := by
  have hpush := sIe D D' hF hu hinv d7
  constructor
  · simp only [RiemannianMetric.cV, d7, hpush]
  · simp only [aBx, map_smul, d7, hpush]
end PoincareMT.aO
theorem PoincareMT.aO.nSh
    {n : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {l H : ℝ} (hl : 0 < l) (hH : 0 ≤ H)
    (oR : ∀ y ∈ U, l ≤ g.cV y (D.gradient f y))
    (agQ : ∀ y ∈ U, ∀ v : Qf (𝓡 n) y,
      mvfderiv (𝓡 n) f y v = 0 → D.k8 f y v v ≤ H * g.inner y v v)
    {x : M} (hx : x ∈ U) :
    ∃ (V : Set M) (δ : ℝ) (Φ : ℝ × M → M),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ 0 < δ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ (Ioo (-δ) δ ×ˢ V) ∧
      (∀ y ∈ V, Φ (0, y) = y) ∧
      (∀ y ∈ V, (∀ t ∈ Ioo (-δ) δ, Φ (t, y) ∈ U) ∧
        IsMIntegralCurveOn (I := 𝓡 n) (fun t => Φ (t, y))
          (D.aBx f) (Ioo (-δ) δ)) ∧
      ∀ y ∈ V, ∀ t ∈ Ico 0 δ,
        f (Φ (t, y)) = f y + t ∧
        ∀ v : Qf (𝓡 n) y, mvfderiv (𝓡 n) f y v = 0 →
          g.inner (Φ (t, y)) (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) y v)
            (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) y v) ≤
          g.inner y v v * Real.exp (2 * (H / l ^ 2) * t) := by
  let c := extChartAt (𝓡 n) x
  have hc (z : Qa ℝ (Fin n)) (hz : z ∈ c.target) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm z :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hz).contMDiffAt
      (extChartAt_target_mem_nhds' hz)
  have hi (z : Qa ℝ (Fin n)) (hz : z ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm z).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hz
  have lC : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c c.source := by
    simpa only [c, extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡 n) (x := x) (n := ∞))
  obtain ⟨gE, DE, W, hWo, hxW, b87, hE⟩ :=
    RiemannianMetric.aIZ (isOpen_extChartAt_target x)
      (mem_extChartAt_target x) (g.c7 c.symm)
      (g.apf x) (fun z _ a b => g.symm _ _ _)
      (fun z hz v hv => by
        apply g.pos (c.symm z)
        intro hzero
        apply hv
        apply (hi z hz).injective
        rw [map_zero]
        exact hzero)
  let A := W ∩ c.symm ⁻¹' U
  have hAo : IsOpen A := by
    have hcs : ContinuousOn c.symm W := fun z hz =>
      (hc z (b87 hz)).continuousAt.continuousWithinAt
    exact hcs.isOpen_inter_preimage hWo hU
  have hxA : c x ∈ A := ⟨hxW, by change c.symm (c x) ∈ U; simpa only [c.left_inv (mem_extChartAt_source x)] using hx⟩
  have bzP : A ⊆ c.target := fun z hz => b87 hz.1
  have hAU (z : Qa ℝ (Fin n)) (hz : z ∈ A) : c.symm z ∈ U := hz.2
  have d7 (z : Qa ℝ (Fin n)) (hz : z ∈ A)
      (v w : Qa ℝ (Fin n)) :
      gE.inner z v w = g.inner (c.symm z)
        (mfderiv (𝓡 n) (𝓡 n) c.symm z v) (mfderiv (𝓡 n) (𝓡 n) c.symm z w) :=
    congrArg (fun B => B v w) (hE z hz.1)
  let fE := f ∘ c.symm
  have hfE : Qb ℝ ∞ fE A := by
    intro z hz
    exact (contMDiffAt_iff_contDiffAt.mp
      ((hf.contMDiffAt (hU.mem_nhds (hAU z hz))).comp z (hc z (bzP hz)))).contDiffWithinAt
  have enA (z : Qa ℝ (Fin n)) (hz : z ∈ A) :
      gE.cV z (DE.gradient fE z) =
          g.cV (c.symm z) (D.gradient f (c.symm z)) ∧
        mfderiv (𝓡 n) (𝓡 n) c.symm z (DE.aBx fE z) =
          D.aBx f (c.symm z) :=
    sIf DE D
      ((hc z (bzP hz)).mdifferentiableAt (by simp))
      ((hf.contMDiffAt (hU.mem_nhds (hAU z hz))).mdifferentiableAt (by simp))
      (hi z (bzP hz)) (d7 z hz)
  have sIg (z : Qa ℝ (Fin n)) (hz : z ∈ A) :
      l ≤ gE.cV z (DE.gradient fE z) := by
    rw [(enA z hz).1]
    exact oR _ (hAU z hz)
  have sIh (z : Qa ℝ (Fin n)) (hz : z ∈ A)
      (v : Qa ℝ (Fin n)) (hv : mvfderiv (𝓡 n) fE z v = 0) :
      DE.k8 fE z v v ≤ H * gE.inner z v v := by
    have hinv : ∀ᶠ w in 𝓝 z, (mfderiv (𝓡 n) (𝓡 n) c.symm w).IsInvertible := by
      filter_upwards [hAo.mem_nhds hz] with w hw
      exact hi w (bzP hw)
    have hm : ∀ᶠ w in 𝓝 z, ∀ a b : Qa ℝ (Fin n),
        gE.inner w a b = g.inner (c.symm w)
          (mfderiv (𝓡 n) (𝓡 n) c.symm w a) (mfderiv (𝓡 n) (𝓡 n) c.symm w b) := by
      filter_upwards [hAo.mem_nhds hz] with w hw
      exact d7 w hw
    rw [DE.cx3 D (hc z (bzP hz)) hinv hm
      (hf.contMDiffAt (hU.mem_nhds (hAU z hz))), d7 z hz]
    apply agQ _ (hAU z hz)
    have he := congrArg (fun L => L v) (mvfderiv_comp z
      ((hf.contMDiffAt (hU.mem_nhds (hAU z hz))).mdifferentiableAt (by simp))
      ((hc z (bzP hz)).mdifferentiableAt (by simp)))
    exact he.symm.trans hv
  obtain ⟨B, δ, q, hBo, hxB, hBA, hδ, hq, hq0, bZu, bj8⟩ :=
    DE.sH5 hAo hfE hl hH sIg sIh hxA
  let V := c.source ∩ c ⁻¹' B
  have hVo : IsOpen V := lC.continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_source x) hBo
  have hxV : x ∈ V := ⟨mem_extChartAt_source x, hxB⟩
  have hVU : V ⊆ U := by
    intro y hy
    have h := hAU (c y) (hBA hy.2)
    simpa only [c.left_inv hy.1] using h
  let Φ : ℝ × M → M := fun z => c.symm (q (z.1, c z.2))
  have c7e (t : ℝ) (y : M) (hy : y ∈ V) (ht : t ∈ Ioo (-δ) δ) :
      q (t, c y) ∈ A := (bZu (c y) hy.2 t ht).1
  have hqd (t : ℝ) (y : M) (hy : y ∈ V) (ht : t ∈ Ioo (-δ) δ) :
      Qk ℝ ∞ q (t, c y) :=
    hq.contDiffAt ((isOpen_Ioo.prod hBo).mem_nhds ⟨ht, hy.2⟩)
  have hcd (y : M) (hy : y ∈ V) : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c y :=
    lC.contMDiffAt (extChartAt_source_mem_nhds' hy.1)
  have hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ (Ioo (-δ) δ ×ˢ V) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ (fun z : ℝ × M => (z.1, c z.2)) (t, y) :=
      contMDiffAt_fst.prodMk ((hcd y hy).comp (t, y) contMDiffAt_snd)
    have hqm : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ q (t, c y) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (hqd t y hy ht).contMDiffAt
    exact ((hc _ (bzP (c7e t y hy ht))).comp (t, y)
      (hqm.comp (t, y) hpair)).contMDiffWithinAt
  refine ⟨V, δ, Φ, hVo, hxV, hVU, hδ, hΦ, ?_, ?_, ?_⟩
  · intro y hy
    change c.symm (q (0, c y)) = y
    rw [hq0 _ hy.2, c.left_inv hy.1]
  · intro y hy
    refine ⟨fun t ht => hAU _ (c7e t y hy ht), ?_⟩
    intro t ht
    have htime := (bZu _ hy.2 t ht).2.hasFDerivAt.hasMFDerivAt
    have kKC := ((hc _ (bzP (c7e t y hy ht))).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have hd := kKC.comp t htime
    apply HasMFDerivAt.hasMFDerivWithinAt
    apply hd.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    change (mfderiv (𝓡 n) (𝓡 n) c.symm (q (t, c y)))
        (a • DE.aBx fE (q (t, c y))) =
      a • D.aBx f (c.symm (q (t, c y)))
    rw [map_smul, (enA _ (c7e t y hy ht)).2]
  · intro y hy t ht
    have ht' : t ∈ Ioo (-δ) δ := ⟨by linarith [ht.1], ht.2⟩
    refine ⟨?_, ?_⟩
    · have he := (bj8 (c y) hy.2 t ht).1
      simpa only [fE, Function.comp_apply, c.left_inv hy.1] using he
    · intro v hv
      let w := mfderiv (𝓡 n) (𝓡 n) c y v
      have yQ : mfderiv (𝓡 n) (𝓡 n) c.symm (c y) w = v := by
        have he := congrArg (fun L => L v)
          (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hy.1)
        simpa +instances only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using! he
      have hfinv : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (c.symm (c y)) :=
        hf.contMDiffAt (hU.mem_nhds (hAU _ (hBA hy.2)))
      have hw : mvfderiv (𝓡 n) fE (c y) w = 0 := by
        have he := congrArg (fun L => L w) (mvfderiv_comp (c y)
          (hfinv.mdifferentiableAt (by simp))
          ((hc _ (bzP (hBA hy.2))).mdifferentiableAt (by simp)))
        change mvfderiv (𝓡 n) fE (c y) w =
          mvfderiv (𝓡 n) f (c.symm (c y))
            (mfderiv (𝓡 n) (𝓡 n) c.symm (c y) w) at he
        rw [yQ] at he
        rw [c.left_inv hy.1] at he
        exact he.trans hv
      have b88 : gE.inner (c y) w w = g.inner y v v := by
        have hm := d7 (c y) (hBA hy.2) w w
        rw [yQ, c.left_inv hy.1] at hm
        exact hm
      have hqt : Qk ℝ ∞ (fun z => q (t, z)) (c y) :=
        (hqd t y hy ht').comp (c y) (contDiffAt_const.prodMk contDiffAt_id)
      have hinner : Qh (𝓡 n) (𝓡 n) (fun z => q (t, c z)) y :=
        hqt.contMDiffAt.mdifferentiableAt (by simp) |>.comp y
          ((hcd y hy).mdifferentiableAt (by simp))
      have o9 := (hc _ (bzP (c7e t y hy ht'))).mdifferentiableAt (by simp)
      have ag1 : mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) y v =
          mfderiv (𝓡 n) (𝓡 n) c.symm (q (t, c y))
            (fderiv ℝ (fun z => q (t, z)) (c y) w) := by
        have he := mfderiv_comp y o9 hinner
        have he' := mfderiv_comp y (hqt.contMDiffAt.mdifferentiableAt (by simp))
          ((hcd y hy).mdifferentiableAt (by simp))
        change mfderiv (𝓡 n) (𝓡 n) (fun z => q (t, c z)) y =
          (mfderiv (𝓡 n) (𝓡 n) (fun z => q (t, z)) (c y)).comp
            (mfderiv (𝓡 n) (𝓡 n) c y) at he'
        have hvalue := congrArg (fun L => L v) he
        rw [he'] at hvalue
        change mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) y v =
          mfderiv (𝓡 n) (𝓡 n) c.symm (q (t, c y))
            (mfderiv (𝓡 n) (𝓡 n) (fun z => q (t, z)) (c y) w) at hvalue
        rw [mfderiv_eq_fderiv] at hvalue
        exact hvalue
      have he := (bj8 (c y) hy.2 t ht).2 w hw
      rw [b88, d7 _ (c7e t y hy ht')] at he
      simpa only [ag1] using he
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sIb
    (D : aO g) (f : M → ℝ) (x : M) {l : ℝ} (hl : 0 < l)
    (oR : l ≤ g.cV x (D.gradient f x)) :
    g.cV x (D.aBx f x) ≤ 1 / l := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hn : 0 < ‖D.gradient f x‖ := hl.trans_le oR
  change ‖(inner ℝ (D.gradient f x) (D.gradient f x))⁻¹ • D.gradient f x‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, real_inner_self_eq_norm_sq,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  calc
    (‖D.gradient f x‖ ^ 2)⁻¹ * ‖D.gradient f x‖ = 1 / ‖D.gradient f x‖ := by
      field_simp
    _ ≤ 1 / l := div_le_div_of_nonneg_left zero_le_one hl oR
theorem gmk
    (D : aO g) {f : M → ℝ} {γ : ℝ → M}
    {I : Set ℝ} (hI : IsOpen I)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    (amZ : IsMIntegralCurveOn (I := 𝓡 n) γ (D.aBx f) I)
    {l a b : ℝ} (hl : 0 < l) (hab : a ≤ b) (hsub : Icc a b ⊆ I)
    (oR : ∀ t ∈ I, l ≤ g.cV (γ t) (D.gradient f (γ t))) :
    g.edist (γ a) (γ b) ≤ ENNReal.ofReal ((b - a) / l) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have oM := g.enz hI hγ
  have h := g.eIb hab ((hγ.mono hsub).of_le (by simp))
    (oM.mono hsub)
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  have hbound (t : ℝ) (ht : t ∈ Icc a b) :
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) ≤ 1 / l := by
    have hd := (amZ.isMIntegralCurveAt (hI.mem_nhds (hsub ht))).hasMFDerivAt.mfderiv
    rw [hd]
    change g.cV (γ t) ((1 : ℝ) • D.aBx f (γ t)) ≤ 1 / l
    rw [one_smul]
    exact D.sIb f (γ t) hl (oR t (hsub ht))
  have hi := intervalIntegral.integral_mono_on hab
    ((oM.mono hsub).intervalIntegrable_of_Icc hab)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => 1 / l) volume a b) hbound
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] using hi
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Topology
namespace PoincareMT
namespace aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
lemma jgP (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ} {x : Qa ℝ (Fin n)}
    (hf : Qk ℝ ∞ f x) :
    D.laplacian f x = ∑ i, D.k8 f x
      (EuclideanSpace.basisFun (Fin n) ℝ i) ((g.inner x).inverse (EuclideanSpace.proj i)) := by
  have hfm : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x := contMDiffAt_iff_contDiffAt.mpr hf
  rw [D.kKj hfm
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.aHf hfm, g.symm x]
  rw [(g.akx x).self_apply_inverse]
  rfl
lemma ens (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ} {x : Qa ℝ (Fin n)}
    (hf : Qk ℝ ∞ f x) :
    D.laplacian f x =
      (∑ i, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin n) ℝ i)
        ((g.inner x).inverse (EuclideanSpace.proj i))) -
      fderiv ℝ f x (∑ i, abq.aaZ
        g.jd x (EuclideanSpace.basisFun (Fin n) ℝ i)
        ((g.inner x).inverse (EuclideanSpace.proj i))) := by
  rw [D.jgP hf]
  simp_rw [D.cOA hf]
  rw [Finset.sum_sub_distrib, map_sum]
lemma nSe (D : aO g)
    {x : Qa ℝ (Fin n)}
    (ai3 : ∀ i : Fin n, D.laplacian (fun y : Qa ℝ (Fin n) ↦ y i) x = 0) :
    (∑ i, abq.aaZ
      g.jd x (EuclideanSpace.basisFun (Fin n) ℝ i)
      ((g.inner x).inverse (EuclideanSpace.proj i))) = 0 := by
  ext j
  have h := D.ens
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt (n := ∞) (x := x))
  have hj : D.laplacian (EuclideanSpace.proj (𝕜 := ℝ) j) x = 0 := ai3 j
  rw [hj] at h
  have hd : fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) j) =
      fun _ : Qa ℝ (Fin n) ↦ EuclideanSpace.proj j :=
    funext fun _ ↦ ContinuousLinearMap.fderiv _
  rw [hd] at h
  simpa using h
lemma kKp (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ} {x : Qa ℝ (Fin n)}
    (hf : Qk ℝ ∞ f x)
    (ai3 : ∀ i : Fin n, D.laplacian (fun y : Qa ℝ (Fin n) ↦ y i) x = 0) :
    D.laplacian f x = ∑ i, ∑ j, g.aJA x i j *
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  rw [D.ens hf,
    D.nSe ai3, map_zero, sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin n) ℝ i))
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr
      ((g.inner x).inverse (EuclideanSpace.proj i)))
  simpa only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    RiemannianMetric.aJA, PiLp.proj_apply] using h.symm
end aO
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem zpr (n : ℕ) :
    j4v.{u} n := by
  refine {
    realize := ?_,
    dno := ?_,
    zps := ?_ }
  · intro X _ _ _ A
    exact ⟨bDt.toConclusion
      (Poincare.l9.Realization.ma5 A)⟩
  · intro M _ _ _ _ _ _ g I hg
    exact ⟨Poincare.l9.Realization.zpt g I hg⟩
  · intro X _ _ _ A
    exact ⟨Poincare.l9.Realization.ma5 A⟩
theorem fOK (n : ℕ) :
    dQ5.{u} n :=
  (zpr n).toGeometryTheory
end PoincareMT
end
section
noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology
namespace Poincare.Manifold.dsF
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "v₀" => (!₂[(1 : ℝ), 0] : E₂)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
private theorem f4u
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} (hf : Qd ℝ ∞ f) (hg : Qd ℝ ∞ g) :
    Qd ℝ ∞ (fun x => (!₂[f x, g x] : E₂)) := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg
theorem mx9
    {H : P × E₂ → E₂} (hH : Qd ℝ ∞ H) (hne : ∀ p x, H (p, x) ≠ 0)
    {L R B T : ℝ}
    (hfix : ∀ p x, x 0 ≤ L ∨ R ≤ x 0 ∨ x 1 ≤ B ∨ T ≤ x 1 → H (p, x) = v₀)
    (c : ℝ) (hc : c ≤ L ∨ R ≤ c)
    {Φ : P → ℝ → E₂ → E₂}
    (hΦ : Qd ℝ ∞ (fun z : P × (ℝ × E₂) => Φ z.1 z.2.1 z.2.2))
    (an1 : ∀ p x t, HasDerivAt (fun s => Φ p s x) (H (p, Φ p t x)) t) :
    ∃ τ : P × E₂ → ℝ, Qd ℝ ∞ τ ∧
      (∀ p x, Φ p (τ (p, x)) x 0 = c) ∧
      ∀ p x t, Φ p t x 0 = c → t = τ (p, x) := by
  have hex (q : P × E₂) : ∃! t : ℝ, Φ q.1 t q.2 0 = c :=
    Poincare.ODE.Plane.z1J
      (hH.comp (contDiff_const.prodMk contDiff_id)) (hne q.1) (hfix q.1) hc (an1 q.1 q.2)
  choose τ hτ j89 using hex
  refine ⟨τ, ?_, fun p x => hτ (p, x), fun p x t => j89 (p, x) t⟩
  let f : (P × E₂) × ℝ → ℝ := fun z => Φ z.1.1 z.2 z.1.2 0
  have hf : Qd ℝ ∞ f := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (hΦ.comp
    ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))))
  apply Poincare.Analysis.qBJ hf isOpen_univ
    (fun _ => mem_univ _) hτ (d := fun _ => 1) _ (by simp) (fun q t _ => j89 q t)
  intro q
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt
    (τ q) (an1 q.1 q.2 (τ q))
  have nT : H (q.1, Φ q.1 (τ q) q.2) = v₀ := by
    apply hfix
    rcases hc with hc | hc
    · exact Or.inl ((hτ q).le.trans hc)
    · exact Or.inr (Or.inl (hc.trans (hτ q).ge))
  simpa only [EuclideanSpace.coe_proj, Function.comp_def,
    nT, Matrix.cons_val_zero] using hd
theorem z1K
    {H : P × E₂ → E₂} (hH : Qd ℝ ∞ H) (hne : ∀ p x, H (p, x) ≠ 0)
    {L R B T : ℝ}
    (hfix : ∀ p x, x 0 ≤ L ∨ R ≤ x 0 ∨ x 1 ≤ B ∨ T ≤ x 1 → H (p, x) = v₀)
    {Φ : P → ℝ → E₂ → E₂}
    (hΦ : Qd ℝ ∞ (fun z : P × (ℝ × E₂) => Φ z.1 z.2.1 z.2.2))
    (oC : ∀ p x, Φ p 0 x = x)
    (an1 : ∀ p x t, HasDerivAt (fun s => Φ p s x) (H (p, Φ p t x)) t)
    (hcomp : ∀ p s t x, Φ p (s + t) x = Φ p s (Φ p t x)) :
    ∃ D : P → Diffeomorph (𝓡 2) (𝓡 2) E₂ E₂ ∞,
      Qd ℝ ∞ (fun z : P × E₂ => D z.1 z.2) ∧
      Qd ℝ ∞ (fun z : P × E₂ => (D z.1).symm z.2) ∧
      ∀ p x, D p x = Φ p (x 0 - L) (!₂[L, x 1]) := by
  obtain ⟨τ, j9a, hτ, j89⟩ :=
    mx9 hH hne hfix L (Or.inl le_rfl) hΦ an1
  let A : P × E₂ → E₂ := fun z => Φ z.1 (z.2 0 - L) (!₂[L, z.2 1])
  let C : P × E₂ → E₂ := fun z => Φ z.1 (τ z) z.2
  let d3E : P × E₂ → E₂ := fun z => !₂[L - τ z, C z 1]
  have hA : Qd ℝ ∞ A := hΦ.comp (contDiff_fst.prodMk
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).sub contDiff_const).prodMk
      (f4u contDiff_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))))
  have hC : Qd ℝ ∞ C := hΦ.comp
    (contDiff_fst.prodMk (j9a.prodMk contDiff_snd))
  have hB : Qd ℝ ∞ d3E := f4u (contDiff_const.sub j9a)
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hC)
  have hinv (p : P) (t : ℝ) (x : E₂) : Φ p (-t) (Φ p t x) = x := by
    rw [← hcomp, neg_add_cancel, oC]
  have hleft (p : P) (x : E₂) : d3E (p, A (p, x)) = x := by
    have htime : τ (p, A (p, x)) = -(x 0 - L) := by
      symm
      apply j89
      simp only [A, hinv, Matrix.cons_val_zero]
    have wL : C (p, A (p, x)) = !₂[L, x 1] := by
      simp only [C, htime, A, hinv]
    ext i
    fin_cases i
    · simp [d3E, htime]
    · simp [d3E, wL]
  have hright (p : P) (x : E₂) : A (p, d3E (p, x)) = x := by
    have hstart : (!₂[L, C (p, x) 1] : E₂) = C (p, x) := by
      ext i
      fin_cases i
      · exact (hτ p x).symm
      · rfl
    change Φ p ((L - τ (p, x)) - L) (!₂[L, C (p, x) 1]) = x
    rw [show (L - τ (p, x)) - L = -τ (p, x) by ring, hstart]
    exact hinv p (τ (p, x)) x
  let D (p : P) : Diffeomorph (𝓡 2) (𝓡 2) E₂ E₂ ∞ := {
    toEquiv := {
      toFun := fun x => A (p, x)
      invFun := fun x => d3E (p, x)
      left_inv := hleft p
      right_inv := hright p }
    contMDiff_toFun := (hA.comp (contDiff_const.prodMk contDiff_id)).contMDiff
    contMDiff_invFun := (hB.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  exact ⟨D, hA, hB, fun _ _ => rfl⟩
end Poincare.Manifold.dsF
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private theorem zGJ
    {δ ε : Real} (hεδ : ε ≤ δ) (hε : ε < 1) {x : E2}
    (hx : |‖x‖ - 1| < ε) : x ∈ cthickening δ (sphere (0 : E2) 1) := by
  have hx0 : x ≠ 0 := by
    intro hz
    simp only [hz, norm_zero, zero_sub, abs_neg, abs_one] at hx
    linarith
  let p : S1 := ((homeomorphUnitSphereProd E2) ⟨x, hx0⟩).1
  have hxp : x = ‖x‖ • (p : E2) := by
    rw [show (p : E2) = ‖x‖⁻¹ • x from homeomorphUnitSphereProd_apply_fst_coe _ _,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
  have hdist : dist x (p : E2) = |‖x‖ - 1| := by
    calc
      dist x (p : E2) = ‖‖x‖ • (p : E2) - (p : E2)‖ := by
        rw [dist_eq_norm]
        exact congrArg (fun y : E2 => ‖y - (p : E2)‖) hxp
      _ = ‖(‖x‖ - 1) • (p : E2)‖ := by rw [sub_smul, one_smul]
      _ = |‖x‖ - 1| := by simp [norm_smul, Real.norm_eq_abs]
  exact mem_cthickening_of_dist_le x p δ _ p.property (hdist ▸ hx.le.trans hεδ)
theorem j5r
    {e : E2 -> E2} (he : Qd Real ∞ e)
    (hfix : ∀ p : S1, e p = p)
    (hnormal : ∀ p : S1, 0 < inner Real (p : E2) (fderiv Real e p p))
    {U : Set E2} (hU : IsOpen U) (dG1 : sphere (0 : E2) 1 ⊆ U) :
    ∃ ε : Real, 0 < ε ∧ ε < 1 ∧
      ∃ S : Set E2, IsCompact S ∧ S ⊆ U ∧
      ∃ G : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x ∉ S, G x = x) ∧
        (∀ x : E2, |‖x‖ - 1| < ε -> G x = e x) ∧
        (∀ p : S1, G p = p) ∧
        G '' closedBall (0 : E2) 1 = closedBall (0 : E2) 1 ∧
        G '' ball (0 : E2) 1 = ball (0 : E2) 1 := by
  let H : Real × E2 -> E2 := fun z => (1 - z.1) • z.2 + z.1 • e z.2
  have hH : Qd Real ∞ H :=
    ((contDiff_const.sub contDiff_fst).smul contDiff_snd).add
      (contDiff_fst.smul (he.comp contDiff_snd))
  have hHp (t : Real) (p : S1) : H (t, p) = p := by
    simp only [H, hfix p, ← add_smul, sub_add_cancel, one_smul]
  obtain ⟨F, hsource, heq, _, yQ⟩ :=
    f3B (a := 0) (b := 1)
      (isCompact_sphere (0 : E2) 1) H hH
      (by
        intro t _ x hx y hy hxy
        simpa only [hHp t ⟨x, hx⟩, hHp t ⟨y, hy⟩] using hxy)
      (fun t ht x hx => qtb he hfix hnormal ht ⟨x, hx⟩)
  have hopen : IsOpen (F.source ∩ H ⁻¹' U) := F.open_source.inter (hU.preimage hH.continuous)
  have htrace : Icc (0 : Real) 1 ×ˢ sphere (0 : E2) 1 ⊆ F.source ∩ H ⁻¹' U := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨hsource ⟨ht, hx⟩, ?_⟩
    change H (t, x) ∈ U
    rw [hHp t ⟨x, hx⟩]
    exact dG1 hx
  obtain ⟨T, V, _, hV, hIT, msV, hTV⟩ :=
    generalized_tube_lemma isCompact_Icc (isCompact_sphere (0 : E2) 1) hopen htrace
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_sphere (0 : E2) 1).exists_cthickening_subset_open hV msV
  let K := cthickening δ (sphere (0 : E2) 1)
  have hK : IsCompact K := (isCompact_sphere (0 : E2) 1).cthickening
  have hKF : Icc (0 : Real) 1 ×ˢ K ⊆ F.source := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact (hTV ⟨hIT ht, hδV hx⟩).1
  have msW : ∀ t ∈ Icc (0 : Real) 1, ∀ x ∈ K, F (t, x) = (t, H (t, x)) := by
    intro t ht x hx
    exact heq (hKF ⟨ht, hx⟩)
  have eRq : ∀ t ∈ Icc (0 : Real) 1, ∀ x ∈ K, H (t, x) ∈ U := by
    intro t ht x hx
    have hz : (t, x) ∈ F.source ∩ H ⁻¹' U := hTV ⟨hIT ht, hδV hx⟩
    exact hz.2
  obtain ⟨S, hS, hSU, dQ, _, _, b7n, aR1⟩ :=
    iIr (a := 0) (b := 1)
      (K := K) (U := U) hK hU H hH F hKF yQ msW eRq
  let ε := min δ (1 / 2)
  have hεpos : 0 < ε := lt_min hδ (by norm_num)
  have a1J : ε < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  have hGe (x : E2) (hx : x ∈ K) : dQ 1 x = e x := by
    simpa only [H, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] using
      aR1 1 ⟨by norm_num, le_rfl⟩ x hx
  have hGp (p : S1) : dQ 1 p = p :=
    (hGe p (self_subset_cthickening (δ := δ) (sphere (0 : E2) 1) p.property)).trans (hfix p)
  have aaW : (dQ 1).toHomeomorph '' sphere (0 : E2) 1 =
      (Homeomorph.refl E2) '' sphere (0 : E2) 1 := by
    simp only [Homeomorph.refl_apply, id_eq, image_id']
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change dQ 1 x ∈ sphere (0 : E2) 1
      rw [hGp ⟨x, hx⟩]
      exact hx
    · intro hy
      exact ⟨y, hy, hGp ⟨y, hy⟩⟩
  have hdim : 1 < Module.rank Real E2 := by rw [← Module.finrank_eq_rank]; norm_num
  have hclosed := (dQ 1).toHomeomorph.eX9
    (Homeomorph.refl E2) hdim aaW
  have hball := (dQ 1).toHomeomorph.f2G
    (Homeomorph.refl E2) hdim aaW
  refine ⟨ε, hεpos, a1J, S, hS, hSU, dQ 1, b7n 1, ?_, hGp, ?_, ?_⟩
  · intro x hx
    exact hGe x (zGJ (min_le_left δ _) a1J hx)
  · simpa using hclosed
  · simpa using hball
end Poincare.Manifold.kG
end
end
