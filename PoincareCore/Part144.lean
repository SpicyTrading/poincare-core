/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Order.WellFounded
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.LocallyFinite
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Order.WellFoundedSet
import PoincareCore.Part136
import PoincareCore.Part135
import PoincareCore.Part138
import PoincareCore.Part069
import PoincareCore.Part139
import PoincareCore.Part140
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => EuclideanSpace
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => LocallyCompactSpace
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => DecidableEq
local notation:max "Qk" => Diffeomorph
local notation:max "Ql" => MDifferentiableAt
local notation:max "Qm" => IsCompact
local notation:max "Qn" => IsLocalDiffeomorphAt
local notation:max "Qo" => Continuous
local notation:max "Qp" => SimplyConnectedSpace
local notation:max "Qq" => PathConnectedSpace
local notation:max "Qr" => TangentSpace
local notation:max "Qs" => ContinuousOn
local notation:max "Qt" => LocallyPathConnectedSpace
local notation:max "Qu" => ChartedSpace
local notation:max "Qv" => ContMDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
open aOe ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qu (Qd ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
theorem eHD
    {e : Qd ℝ (Fin n) → M} (v : Qd ℝ (Fin n)) {t : ℝ}
    (he : Ql (𝓡 n) (𝓡 n) e (t • v)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • v)) t 1 =
      mfderiv (𝓡 n) (𝓡 n) e (t • v) v := by
  have w8 : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have hd := mfderiv_comp t he w8.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hd
  have hv := congrArg (fun A => A 1) hd
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • v)) t 1 =
    mfderiv (𝓡 n) (𝓡 n) e (t • v) (fderiv ℝ (fun s : ℝ => s • v) t 1) at hv
  rw [fderiv_eq_smul_deriv, one_smul, w8.deriv] at hv
  exact hv
theorem hI6
    {q : ℝ → M} {a : M} {t : ℝ}
    (hq : Ql 𝓘(ℝ, ℝ) (𝓡 n) q t)
    (ha : q t ∈ (extChartAt (𝓡 n) a).source) :
    af5 q a (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1) t =
      deriv ((extChartAt (𝓡 n) a) ∘ q) t := by
  have hd := mfderiv_comp t (mdifferentiableAt_extChartAt
    (by simpa only [extChartAt_source] using ha)) hq
  rw [mfderiv_eq_fderiv] at hd
  exact (congrArg (fun A => A 1) hd).symm
theorem g7x
    {q : ℝ → M} {I : Set ℝ} (hI : IsOpen I)
    (hq : Qg 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I) {t : ℝ} (ht : t ∈ I)
    {a : M} (ha : q t ∈ (extChartAt (𝓡 n) a).source) :
    ContDiffAt ℝ ∞ (af5 q a (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1)) t := by
  have hqt := hq.contMDiffAt (hI.mem_nhds ht)
  have hrep : (af5 q a (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1)) =ᶠ[𝓝 t]
      deriv ((extChartAt (𝓡 n) a) ∘ q) := by
    filter_upwards [hI.mem_nhds ht, hqt.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds ha)] with s hs hsa
    exact hI6
      ((hq.contMDiffAt (hI.mem_nhds hs)).mdifferentiableAt (by simp)) hsa
  exact (((crr hqt ha).fderiv_right (by simp)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq hrep
theorem og.kIb
    {g : RiemannianMetric n M} {q : ℝ → M} {I : Set ℝ}
    (ow : g.og q I) (hI : IsOpen I)
    (hq : Qg 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I) {t : ℝ} (ht : t ∈ I) :
    afs g q (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1) 1 t = 0 := by
  have hqt := hq.contMDiffAt (hI.mem_nhds ht)
  let a := q t
  let c := extChartAt (𝓡 n) a
  let U := I ∩ q ⁻¹' c.source
  have hU : IsOpen U := hq.continuousOn.isOpen_inter_preimage hI (isOpen_extChartAt_source a)
  have htU : t ∈ U := ⟨ht, mem_extChartAt_source _⟩
  have eKK : g.og q U := fun s hs => ow s hs.1
  have hd := eKK.c73 hU a (fun s hs => hs.2) t htU
  have hrep : (af5 q a (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1)) =ᶠ[𝓝 t]
      deriv (c ∘ q) := by
    filter_upwards [hU.mem_nhds htU] with s hs
    exact hI6
      ((hq.contMDiffAt (hI.mem_nhds hs.1)).mdifferentiableAt (by simp)) hs.2
  apply (isInvertible_mfderiv_extChartAt (I := 𝓡 n) htU.2).injective
  rw [map_zero, eJq g a htU.2 hqt.continuousAt
    ((crr hqt htU.2).differentiableAt (by simp))
    ((g7x hI hq ht htU.2).differentiableAt (by simp))]
  erw [b4D _ _ hrep]
  change deriv (deriv (c ∘ q)) t +
    abq.aaZ (g.c7 c.symm)
      (c (q t)) (deriv (c ∘ q) t) (deriv (c ∘ q) t) = 0
  erw [hd.2.deriv]
  exact neg_add_cancel _
theorem jnJ
    (g : RiemannianMetric n M) {q : ℝ → M} {I : Set ℝ} {a b t : ℝ}
    (hab : a < b) (hI : IsOpen I) (ow : g.og q I)
    (hq : Qg 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I) (hsub : Icc a b ⊆ I)
    {P : ℝ → Qd ℝ (Fin n) →L[ℝ] Qd ℝ (Fin n)}
    (hPi : ∀ s ∈ Icc a b, (P s).IsInvertible)
    (hP : ∀ s ∈ Icc a b, ∀ u,
      ContDiffAt ℝ ∞ (af5 q (q s) (fun r => P r u)) s ∧
      afs g q (fun r => P r u) 1 s = 0)
    (v : Qd ℝ (Fin n))
    (hv : P a v = mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q a 1) (ht : t ∈ Icc a b) :
    P t v = mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hd (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun r => (P r).inverse (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1)) 0 s := by
    have h := bZL g hab hs hPi
      (hq.contMDiffAt (hI.mem_nhds (hsub hs))) (hP s hs)
      ((g7x hI hq (hsub hs) (mem_extChartAt_source _)).differentiableAt
        (by simp))
    rwa [ow.kIb hI hq (hsub hs), map_zero] at h
  have heq := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt)
    (C := 0) (fun _ _ => by simp) (convex_Icc a b) ha ht
  have he : (P t).inverse (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) = v := by
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, ← hv,
      (hPi a ha).inverse_apply_self] using heq
  rw [← he, (hPi t ht).self_apply_inverse]
theorem obB
    (g : RiemannianMetric n M) {q : ℝ → M} {I : Set ℝ} {a b : ℝ}
    (hab : a < b) (hI : IsOpen I)
    (hq : Qg 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I) (hsub : Icc a b ⊆ I)
    (L : Qd ℝ (Fin n) →L[ℝ] Qr (𝓡 n) (q a))
    (hL : ∀ u v, g.inner (q a) (L u) (L v) = inner ℝ u v) :
    ∃ P : ℝ → Qd ℝ (Fin n) →L[ℝ] Qd ℝ (Fin n),
      P a = L ∧
      (∀ t ∈ Icc a b, (P t).IsInvertible) ∧
      (∀ t ∈ Icc a b, ∀ u,
        ContDiffAt ℝ ∞ (af5 q (q t) (fun s => P s u)) t ∧
        afs g q (fun s => P s u) 1 t = 0) ∧
      ∀ t ∈ Icc a b, ∀ u v, g.inner (q t) (P t u) (P t v) = inner ℝ u v := by
  have hLi : Function.Injective L := by
    intro u v huv
    have h := hL (u - v) (u - v)
    rw [map_sub, huv, sub_self, map_zero] at h
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)
      (E := Qd ℝ (Fin n))).mp h.symm)
  let e := LinearEquiv.ofBijective L.toLinearMap
    ⟨hLi, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hLi⟩
  have hi : L.IsInvertible := ⟨e.toContinuousLinearEquiv, rfl⟩
  obtain ⟨Q, hQ0, hQi, hQ, hpair⟩ := jfF g hab hI hq hsub
  refine ⟨fun t => (Q t).comp L, ?_, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro u
    change Q a (L u) = L u
    rw [hQ0]
    rfl
  · intro t ht
    exact (hQi t ht).comp hi
  · intro t ht u
    exact hQ t ht (L u)
  · intro t ht u v
    exact (hpair t ht (L u) (L v)).trans (hL u v)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
namespace PoincareMT.aO
private theorem kKz
    {n : ℕ} {M : Type*} [Qc M]
    [Qu (Qd ℝ (Fin n)) M]
    {f : M → ℝ} {γ : ℝ → M} {W : (y : M) → Qr (𝓡 n) y} {s : ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) f (γ s))
    (hγ : IsMIntegralCurveAt (I := 𝓡 n) γ W s) :
    HasDerivAt (fun t => f (γ t)) (mvfderiv (𝓡 n) f (γ s) (W (γ s))) s := by
  have hd := hf.hasMFDerivAt.comp s hγ.hasMFDerivAt
  have hd' := (hasMFDerivAt_iff_hasFDerivAt.mp hd).hasDerivAt
  change HasDerivAt (fun t => f (γ t))
    (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ s) ((1 : ℝ) • W (γ s))) s at hd'
  simpa [mvfderiv, NormedSpace.fromTangentSpace] using hd'
theorem sIc
    {n : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qu (Qd ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {l H : ℝ} (hl : 0 < l) (hH : 0 ≤ H)
    (oR : ∀ y ∈ U, l ≤ g.cV y (D.gradient f y))
    (agQ : ∀ y ∈ U, ∀ v : Qr (𝓡 n) y,
      mvfderiv (𝓡 n) f y v = 0 → D.k8 f y v v ≤ H * g.inner y v v)
    {K S : Set M} (hK : Qm K) (hS : Qm S)
    (hKS : K ⊆ S) (hSU : S ⊆ U) {T : ℝ} (hT : 0 ≤ T)
    (adr : ∀ x ∈ K, ∀ y, g.edist x y ≤ ENNReal.ofReal (T / l) → y ∈ S)
    (t : ℝ) :
    ∃ (V : Set M) (Q : M → M),
      IsOpen V ∧ {y | y ∈ K ∧ f y ∈ Icc (t - T) t} ⊆ V ∧
      V ⊆ U ∧ Qg (𝓡 n) (𝓡 n) ∞ Q V ∧
      (∀ y ∈ V, Q y ∈ U ∧ f (Q y) = t ∧ (f y = t → Q y = y)) ∧
      ∀ y : M, y ∈ K → f y ∈ Icc (t - T) t →
        g.edist y (Q y) ≤ ENNReal.ofReal ((t - f y) / l) ∧
        ∀ v : Qr (𝓡 n) y,
          g.cV (Q y) (mfderiv (𝓡 n) (𝓡 n) Q y v) ≤
            Real.exp ((H / l ^ 2) * (t - f y)) * g.cV y v := by
  let : Bundle.RiemannianBundle (Qr (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hi (z : M) (v w : Qr (𝓡 n) z) : ⟪v,w⟫_ℝ = g.inner z v w := rfl
  have hqpos (y : M) (hy : y ∈ U) :
      0 < g.inner y (D.gradient f y) (D.gradient f y) := by
    rw [← hi, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (hl.trans_le (oR y hy))
  obtain ⟨W, δ, Φ, hWo, hKW, hWU, hδ, hΦ, hzero, amZ, hexp⟩ :=
    D.jgV
      hU hf hl hH oR agQ hK hS hKS hSU hT adr
  let σ : M → ℝ := fun y => t - f y
  let V : Set M := W ∩ σ ⁻¹' Ioo (-δ) (T + δ)
  let Q : M → M := fun y => Φ (σ y, y)
  have hVo : IsOpen V :=
    (continuousOn_const.sub (hf.continuousOn.mono hWU)).isOpen_inter_preimage hWo isOpen_Ioo
  have hKV : {y | y ∈ K ∧ f y ∈ Icc (t - T) t} ⊆ V := by
    rintro y ⟨hy, hfy⟩
    exact ⟨hKW hy, ⟨by dsimp only [σ]; linarith [hfy.2],
      by dsimp only [σ]; linarith [hfy.1]⟩⟩
  have hσd (y : M) (hy : y ∈ W) : Qv (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ y :=
    contMDiffAt_const.sub (hf.contMDiffAt (hU.mem_nhds (hWU hy)))
  have hΦd (y : M) (hy : y ∈ V) :
      Qv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ (σ y,y) :=
    hΦ.contMDiffAt ((isOpen_Ioo.prod hWo).mem_nhds ⟨hy.2,hy.1⟩)
  have hQd : Qg (𝓡 n) (𝓡 n) ∞ Q V := by
    intro y hy
    exact ((hΦd y hy).comp (f := fun z => (σ z,z)) y
      ((hσd y hy.1).prodMk contMDiffAt_id)).contMDiffWithinAt
  refine ⟨V, Q, hVo, hKV, (fun _ hy => hWU hy.1), hQd, ?_, ?_⟩
  · intro y hy
    refine ⟨(amZ y hy.1).1 _ hy.2, ?_, ?_⟩
    · have he := D.jgT isOpen_Ioo isPreconnected_Ioo
        (fun s hs => (hf.contMDiffAt (hU.mem_nhds ((amZ y hy.1).1 s hs))).mdifferentiableAt (by simp))
        (fun s hs => (hqpos _ ((amZ y hy.1).1 s hs)).ne')
        (amZ y hy.1).2 (show 0 ∈ Ioo (-δ) (T + δ) from ⟨by linarith,by linarith⟩) hy.2
      simpa [Q, σ, hzero y hy.1] using he
    · intro hyt
      change Φ (t-f y,y) = y
      rw [hyt, sub_self, hzero y hy.1]
  intro y hyr hfy
  have hy : y ∈ V := hKV ⟨hyr,hfy⟩
  have hs : σ y ∈ Icc 0 T := ⟨by dsimp only [σ]; linarith [hfy.2],
    by dsimp only [σ]; linarith [hfy.1]⟩
  constructor
  · have aak : Qg 𝓘(ℝ, ℝ) (𝓡 n) ∞
        (fun s => Φ (s,y)) (Ioo (-δ) (T+δ)) := by
      apply hΦ.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      exact fun s hs => ⟨hs,hy.1⟩
    have hd := D.gmk isOpen_Ioo aak
      (amZ y hy.1).2 hl hs.1
      (fun s hs' => ⟨by linarith [hs'.1], by linarith [hs'.2,hs.2]⟩)
      (fun s hs' => oR _ ((amZ y hy.1).1 s hs'))
    simpa only [hzero y hy.1,sub_zero] using hd
  intro v
  let L := mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (σ y,z)) y
  let w := v - (⟪D.gradient f y,v⟫_ℝ / ‖D.gradient f y‖ ^ 2) • D.gradient f y
  have hw : mvfderiv (𝓡 n) f y w = 0 := by
    rw [← D.aha, ← hi]
    exact Poincare.InnerProductSpace.kKs _ _
  have hwn : ‖w‖ ≤ ‖v‖ := Poincare.InnerProductSpace.kKt _ _
  have adx : L (D.aBx f y) = D.aBx f (Q y) :=
    Poincare.Manifold.kFB hU hWo
      ((D.kKu hU hf hl oR).of_le (by simp))
      (by linarith : -δ < 0) (by linarith : 0 < T+δ) (hΦ.of_le (by simp))
      hzero (fun z hz => (amZ z hz).1) (fun z hz => (amZ z hz).2) hy.1 hy.2
  have hpair : Ql (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n))
      (fun z => (σ z,z)) y := (hσd y hy.1).mdifferentiableAt (by simp) |>.prodMk mdifferentiableAt_id
  have hchain : mfderiv (𝓡 n) (𝓡 n) Q y v =
      (mvfderiv (𝓡 n) σ y v) • D.aBx f (Q y) + L v := by
    have he := congrArg (fun A => A v) (mfderiv_comp (f := fun z => (σ z,z)) y
      ((hΦd y hy).mdifferentiableAt (by simp)) hpair)
    erw [mfderiv_prodMk ((hσd y hy.1).mdifferentiableAt (by simp)) mdifferentiableAt_id,
      mfderiv_id] at he
    change mfderiv (𝓡 n) (𝓡 n) Q y v =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) Φ (σ y,y)
        (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) σ y v,v) at he
    rw [mfderiv_prod_eq_add_apply ((hΦd y hy).mdifferentiableAt (by simp)),
      ((amZ y hy.1).2.isMIntegralCurveAt (isOpen_Ioo.mem_nhds hy.2)).hasMFDerivAt.mfderiv] at he
    change mfderiv (𝓡 n) (𝓡 n) Q y v =
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) σ y v) • D.aBx f (Q y) + L v at he
    simpa [mvfderiv, NormedSpace.fromTangentSpace] using he
  have hσv : mvfderiv (𝓡 n) σ y v = -mvfderiv (𝓡 n) f y v := by
    dsimp only [σ]
    rw [mvfderiv_fun_sub mdifferentiableAt_const
      ((hf.contMDiffAt (hU.mem_nhds (hWU hy.1))).mdifferentiableAt (by simp))]
    simp only [mvfderiv_const, zero_sub, neg_apply]
  have hw' : w = v - (mvfderiv (𝓡 n) f y v) • D.aBx f y := by
    dsimp only [w, PoincareMT.aO.aBx]
    rw [← D.aha, ← hi, ← hi, real_inner_self_eq_norm_sq, smul_smul, div_eq_mul_inv]
  have hderiv : mfderiv (𝓡 n) (𝓡 n) Q y v = L w := by
    rw [hchain, hσv, hw', map_sub, map_smul, adx, neg_smul]
    module
  rw [hderiv]
  have hsq := (hexp y hy.1 (σ y) hs).2.2 w hw
  change g.inner (Q y) (L w) (L w) ≤ g.inner y w w * Real.exp (2*(H/l^2)*σ y) at hsq
  rw [← hi, ← hi, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
  have he : (Real.exp ((H/l^2)*σ y))^2 = Real.exp (2*(H/l^2)*σ y) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hnonneg : 0 ≤ Real.exp ((H/l^2)*σ y) * ‖w‖ :=
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hnorm : ‖L w‖ ≤ Real.exp ((H/l^2)*σ y) * ‖w‖ := by
    nlinarith [norm_nonneg (L w)]
  exact hnorm.trans (mul_le_mul_of_nonneg_left hwn (Real.exp_pos _).le)
theorem sId
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    {f h : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hh : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ h U)
    {l H c : ℝ} (hl : 0 < l) (hH : 0 ≤ H) (hc : 0 < c)
    (oR : ∀ y ∈ U, l ≤ g.cV y (D.gradient h y))
    (e9O : ∀ y ∈ U, g.cV y (D.gradient h y) ≤ 1)
    (ckq : ∀ y ∈ U, g.cV y (D.gradient f y) ≤ 1)
    (agQ : ∀ y ∈ U, ∀ v : TangentSpace (𝓡 n) y,
      mvfderiv (𝓡 n) h y v = 0 → D.k8 h y v v ≤ H * g.inner y v v)
    (hpair : ∀ y ∈ U, g.inner y (D.gradient f y) (D.gradient h y) ≤ -c)
    {A S : Set M} (hA : IsCompact A) (hS : IsCompact S)
    (hAS : A ⊆ S) (hSU : S ⊆ U) {T : ℝ} (hT : 0 ≤ T)
    (adr : ∀ x ∈ A, ∀ y, g.edist x y ≤ ENNReal.ofReal (T / l) → y ∈ S)
    (t : ℝ) :
    let K := {y | y ∈ A ∧ t ≤ f y ∧ f y ≤ t + c * T}
    ∃ (V : Set M) (δ : ℝ) (Φ : ℝ × M → M) (σ : M → ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ 0 < δ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ
        (Ioo (-δ) (T + δ) ×ˢ V) ∧
      (∀ y ∈ V, Φ (0, y) = y) ∧
      (∀ y ∈ V, (∀ s ∈ Ioo (-δ) (T + δ), Φ (s, y) ∈ U) ∧
        IsMIntegralCurveOn (I := 𝓡 n) (fun s => Φ (s, y))
          (D.aBx h) (Ioo (-δ) (T + δ))) ∧
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ V ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun y => Φ (σ y, y)) V ∧
      (∀ y ∈ V, σ y ∈ Ioo (-δ) (T + δ) ∧ f (Φ (σ y, y)) = t ∧
        |σ y| ≤ |f y - t| / c ∧ (0 ≤ σ y ↔ t ≤ f y) ∧
        (f y = t → Φ (σ y, y) = y)) ∧
      ∀ y ∈ K, σ y ∈ Icc 0 T ∧
        g.edist y (Φ (σ y, y)) ≤ ENNReal.ofReal ((f y - t) / (c * l)) ∧
        ∀ v : TangentSpace (𝓡 n) y,
          g.cV (Φ (σ y, y))
              (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (σ z, z)) y v) ≤
            (1 + 1 / c) * Real.exp ((H / l ^ 2) * ((f y - t) / c)) *
              g.cV y v := by
  dsimp only
  let K := {y | y ∈ A ∧ t ≤ f y ∧ f y ≤ t+c*T}
  have mD (y : M) (hy : y ∈ U) :
      mvfderiv (𝓡 n) f y (D.aBx h y) ≤ -c :=
    kKA D f h y hl hc (oR y hy) (e9O y hy) (hpair y hy)
  obtain ⟨W, δ, Φ, hWo, hBW, hWU, hδ, hΦ, hzero, amZ, hexp⟩ :=
    D.jgV
      hU hh hl hH oR agQ hA hS hAS hSU hT adr
  let F : ℝ × M → ℝ := fun q => f (Φ q)
  let F' : ℝ × M → ℝ := fun q => mvfderiv (𝓡 n) f (Φ q) (D.aBx h (Φ q))
  have bbI : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F
      (Ioo (-δ) (T+δ) ×ˢ W) :=
    hf.comp hΦ (fun q hq => (amZ q.2 hq.2).1 q.1 hq.1)
  have hder (y : M) (hy : y∈W) (s : ℝ) (hs : s∈Ioo (-δ) (T+δ)) :
      HasDerivAt (fun u => F (u,y)) (F' (s,y)) s :=
    kKz
      ((hf.contMDiffAt (hU.mem_nhds ((amZ y hy).1 s hs))).mdifferentiableAt (by simp))
      ((amZ y hy).2.isMIntegralCurveAt (isOpen_Ioo.mem_nhds hs))
  have hbound (y : M) (hy : y∈W) (s : ℝ) (hs : s∈Ioo (-δ) (T+δ)) :
      F' (s,y) ≤ -c := mD _ ((amZ y hy).1 s hs)
  obtain ⟨V, σ, hVo, hVW, hKV, hσ, bbG, avE⟩ :=
    Poincare.Manifold.nLy
      hWo hT hδ hc bbI hder hbound t
  have hK : K ⊆ V := by
    intro y hy
    apply hKV
    have hyW := hBW hy.1
    refine ⟨hyW, ?_, ?_⟩
    · simpa only [F, hzero y hyW] using hy.2.1
    · simpa only [F, hzero y hyW] using hy.2.2
  have hR : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun y => Φ (σ y,y)) V :=
    hΦ.comp (hσ.prodMk contMDiffOn_id) (fun y hy => ⟨(bbG y hy).1,hVW hy⟩)
  refine ⟨V, δ, Φ, σ, hVo, hK, hVW.trans hWU, hδ,
    hΦ.mono (prod_mono_right hVW), fun y hy => hzero y (hVW hy),
    fun y hy => amZ y (hVW hy), hσ, hR, ?_, ?_⟩
  · intro y hy
    refine ⟨(bbG y hy).1, (bbG y hy).2.1, ?_, ?_, ?_⟩
    · simpa only [F, hzero y (hVW hy)] using (bbG y hy).2.2.1
    · simpa only [F, hzero y (hVW hy)] using (bbG y hy).2.2.2.1
    · intro hfy
      have heq : F (0,y)=t := by simpa only [F,hzero y (hVW hy)] using hfy
      rw [(bbG y hy).2.2.2.2 heq,hzero y (hVW hy)]
  intro y hy
  have hyV := hK hy
  have hyW := hVW hyV
  have htime : σ y ∈ Icc 0 T := avE y hyV
    (by simpa only [F,hzero y hyW] using hy.2.1)
    (by simpa only [F,hzero y hyW] using hy.2.2)
  refine ⟨htime, ?_, ?_⟩
  · refine ((hexp y hyW (σ y) htime).2.1).trans (ENNReal.ofReal_le_ofReal ?_)
    have eIc := (bbG y hyV).2.2.1
    have hsig : σ y ≤ (f y - t) / c := by
      simpa only [F, hzero y hyW, abs_of_nonneg htime.1,
        abs_of_nonneg (sub_nonneg.mpr hy.2.1)] using eIc
    simpa only [div_div] using div_le_div_of_nonneg_right hsig hl.le
  intro v
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hi (z : M) (u w : TangentSpace (𝓡 n) z) : ⟪u,w⟫_ℝ=g.inner z u w := rfl
  let z := Φ (σ y,y)
  have hzU : z∈U := (amZ y hyW).1 _ (bbG y hyV).1
  have kKB := (hσ.contMDiffAt (hVo.mem_nhds hyV)).mdifferentiableAt (by simp)
  have hfd := (hf.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp)
  have oW : (fun q => f (Φ (σ q,q))) =ᶠ[𝓝 y] (fun _ => t) := by
    filter_upwards [hVo.mem_nhds hyV] with q hq
    exact (bbG q hq).2.1
  have hL : ∀ w : TangentSpace (𝓡 n) y, mvfderiv (𝓡 n) h y w=0 →
      g.cV z (mfderiv (𝓡 n) (𝓡 n) (fun q => Φ (σ y,q)) y w) ≤
        Real.exp ((H/l^2)*σ y)*g.cV y w := by
    intro w hw
    have he := (hexp y hyW (σ y) htime).2.2 w hw
    rw [← hi,← hi,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
    have heq : (Real.exp ((H/l^2)*σ y))^2 = Real.exp (2*(H/l^2)*σ y) := by
      rw [pow_two,←Real.exp_add]
      congr 1
      ring
    change ‖mfderiv (𝓡 n) (𝓡 n) (fun q => Φ (σ y,q)) y w‖ ≤ Real.exp ((H/l^2)*σ y)*‖w‖
    have hpos := mul_nonneg (Real.exp_pos ((H/l^2)*σ y)).le (norm_nonneg w)
    nlinarith [norm_nonneg (mfderiv (𝓡 n) (𝓡 n) (fun q => Φ (σ y,q)) y w)]
  have hd := D.nSq
    hU hWo hh hl oR (by linarith : -δ<0) (by linarith : 0<T+δ)
    hΦ hzero amZ hyW (bbG y hyV).1 kKB hfd oW hc
    (Real.exp_pos _).le (e9O z hzU) (ckq z hzU) (hpair z hzU) hL v
  apply hd.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤1+1/c)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hH (sq_nonneg l))
  have eIc := (bbG y hyV).2.2.1
  simpa only [F,hzero y hyW,abs_of_nonneg htime.1,abs_of_nonneg (sub_nonneg.mpr hy.2.1)]
    using eIc
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
open scoped Interval
namespace PoincareMT.aO
variable {S : Type*} [Qc S]
  [Qu (Qd ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {g : RiemannianMetric 2 S}
theorem s68
    (D : aO g) {x : S}
    {e₁ e₂ : (x : S) → Qr (𝓡 2) x}
    (Z : (x : S) → Qr (𝓡 2) x)
    (he₁ : Qv (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) x)
    (he₂ : Qv (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) x)
    (a6p : ∀ᶠ y in 𝓝 x, g.inner y (e₁ y) (e₁ y) = 1)
    (a8I : ∀ᶠ y in 𝓝 x, g.inner y (e₂ y) (e₂ y) = 1)
    (horth : ∀ᶠ y in 𝓝 x, g.inner y (e₁ y) (e₂ y) = 0)
    {a b : S → ℝ}
    (ha : Ql (𝓡 2) 𝓘(ℝ, ℝ) a x)
    (hb : Ql (𝓡 2) 𝓘(ℝ, ℝ) b x)
    (hab : a x ^ 2 + b x ^ 2 = 1) :
    D.bdu (a • e₁ + b • e₂) ((-b) • e₁ + a • e₂) Z x =
      D.bdu e₁ e₂ Z x +
        a x * mvfderiv (𝓡 2) b x (Z x) -
        b x * mvfderiv (𝓡 2) a x (Z x) := by
  have hd₁ := he₁.mdifferentiableAt (by simp)
  have hd₂ := he₂.mdifferentiableAt (by simp)
  have hz₁ := D.gm3 Z he₁ a6p
  have hz₂ := D.gm3 Z he₂ a8I
  have bgF := D.mvfderiv_inner Z hd₁ hd₂
  rw [Poincare.aMc horth, mvfderiv_const] at bgF
  simp only [zero_apply] at bgF
  rw [g.symm x (e₁ x) (D.aiR Z e₂ x)] at bgF
  rw [g.symm x (e₁ x) (D.aiR Z e₁ x)] at hz₁
  rw [g.symm x (e₂ x) (D.aiR Z e₂ x)] at hz₂
  have cyR : g.inner x (e₂ x) (e₁ x) = 0 := by
    rw [g.symm]
    exact horth.self_of_nhds
  unfold bdu aiR at *
  rw [D.connection.isCovariantDerivativeOn.add (ha.smul_section hd₁)
    (hb.smul_section hd₂),
    D.connection.isCovariantDerivativeOn.leibniz hd₁ ha,
    D.connection.isCovariantDerivativeOn.leibniz hd₂ hb]
  simp only [Pi.add_apply, Pi.smul_apply', Pi.neg_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_apply,
    smul_eq_mul, a6p.self_of_nhds, a8I.self_of_nhds,
    horth.self_of_nhds, cyR, hz₁, hz₂]
  linear_combination
    b x ^ 2 * bgF +
      g.inner x (D.connection e₁ x (Z x)) (e₂ x) * hab
theorem nUH
    (D : aO g) {x : S}
    {e₁ e₂ : (x : S) → Qr (𝓡 2) x}
    (Z : (x : S) → Qr (𝓡 2) x)
    (he₁ : Qv (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) x)
    (he₂ : Qv (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) x)
    (a6p : ∀ᶠ y in 𝓝 x, g.inner y (e₁ y) (e₁ y) = 1)
    (a8I : ∀ᶠ y in 𝓝 x, g.inner y (e₂ y) (e₂ y) = 1)
    (horth : ∀ᶠ y in 𝓝 x, g.inner y (e₁ y) (e₂ y) = 0)
    {θ : S → ℝ} (hθ : Ql (𝓡 2) 𝓘(ℝ, ℝ) θ x) :
    D.bdu
        ((Real.cos ∘ θ) • e₁ + (Real.sin ∘ θ) • e₂)
        ((-(Real.sin ∘ θ)) • e₁ + (Real.cos ∘ θ) • e₂) Z x =
      D.bdu e₁ e₂ Z x + mvfderiv (𝓡 2) θ x (Z x) := by
  have hc : Ql (𝓡 2) 𝓘(ℝ, ℝ) (Real.cos ∘ θ) x :=
    Real.differentiableAt_cos.mdifferentiableAt.comp x hθ
  have hs : Ql (𝓡 2) 𝓘(ℝ, ℝ) (Real.sin ∘ θ) x :=
    Real.differentiableAt_sin.mdifferentiableAt.comp x hθ
  rw [D.s68 Z he₁ he₂ a6p a8I horth hc hs
    (by simp)]
  rw [mvfderiv_comp x Real.differentiableAt_sin.mdifferentiableAt hθ,
    mvfderiv_comp x Real.differentiableAt_cos.mdifferentiableAt hθ]
  simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
  rw [(Real.hasDerivAt_sin (θ x)).hasFDerivAt.fderiv,
    (Real.hasDerivAt_cos (θ x)).hasFDerivAt.fderiv]
  change D.bdu e₁ e₂ Z x +
      Real.cos (θ x) * (mvfderiv (𝓡 2) θ x (Z x) * Real.cos (θ x)) -
      Real.sin (θ x) * (mvfderiv (𝓡 2) θ x (Z x) * -Real.sin (θ x)) =
    D.bdu e₁ e₂ Z x + mvfderiv (𝓡 2) θ x (Z x)
  linear_combination mvfderiv (𝓡 2) θ x (Z x) * Real.sin_sq_add_cos_sq (θ x)
theorem s60
    (D : aO g) {U : Set S} (hU : IsOpen U)
    {e₁ e₂ : (x : S) → TangentSpace (𝓡 2) x}
    (he₁ : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) U)
    (he₂ : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) U)
    (a6p : ∀ x ∈ U, g.inner x (e₁ x) (e₁ x) = 1)
    (a8I : ∀ x ∈ U, g.inner x (e₂ x) (e₂ x) = 1)
    (horth : ∀ x ∈ U, g.inner x (e₁ x) (e₂ x) = 0)
    {θ : S → ℝ} (hθ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ θ U)
    {γ : ℝ → S} {a b : ℝ}
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ t)
    (hγU : MapsTo γ (uIcc a b) U) :
    let e₁' := (Real.cos ∘ θ) • e₁ + (Real.sin ∘ θ) • e₂
    let e₂' := (-(Real.sin ∘ θ)) • e₁ + (Real.cos ∘ θ) • e₂
    (∫ t in a..b,
      g.inner (γ t) (D.connection e₁' (γ t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)) (e₂' (γ t)) -
        g.inner (γ t) (D.connection e₁ (γ t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)) (e₂ (γ t))) =
      θ (γ b) - θ (γ a) := by
  dsimp only
  have hφ (t : ℝ) (ht : t ∈ uIcc a b) : ContDiffAt ℝ ∞ (θ ∘ γ) t := by
    exact contMDiffAt_iff_contDiffAt.mp
      ((hθ.contMDiffAt (hU.mem_nhds (hγU ht))).comp t (hγ t ht))
  have hdiff (t : ℝ) (ht : t ∈ uIcc a b) := (hφ t ht).differentiableAt (by simp)
  have heq (t : ℝ) (ht : t ∈ uIcc a b) :
      g.inner (γ t) (D.connection
          ((Real.cos ∘ θ) • e₁ + (Real.sin ∘ θ) • e₂) (γ t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1))
          (((-(Real.sin ∘ θ)) • e₁ + (Real.cos ∘ θ) • e₂) (γ t)) -
        g.inner (γ t) (D.connection e₁ (γ t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)) (e₂ (γ t)) =
      deriv (θ ∘ γ) t := by
    have hn := hU.mem_nhds (hγU ht)
    have hθt := (hθ.contMDiffAt hn).mdifferentiableAt (by simp)
    have alH := D.nUH
      (FiberBundle.extend (EuclideanSpace ℝ (Fin 2))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1))
      (he₁.contMDiffAt hn) (he₂.contMDiffAt hn)
      (Filter.mem_of_superset hn fun y hy => a6p y hy)
      (Filter.mem_of_superset hn fun y hy => a8I y hy)
      (Filter.mem_of_superset hn fun y hy => horth y hy) hθt
    simp only [bdu, aiR,
      FiberBundle.extend_apply_self] at alH
    have hchain := congrArg (fun L => L 1)
      (mvfderiv_comp t hθt ((hγ t ht).mdifferentiableAt (by simp)))
    simp only [ContinuousLinearMap.comp_apply] at hchain
    have hderiv : mvfderiv 𝓘(ℝ, ℝ) (θ ∘ γ) t 1 = deriv (θ ∘ γ) t := by
      simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
      rfl
    rw [hderiv] at hchain
    linarith
  rw [intervalIntegral.integral_congr heq]
  apply intervalIntegral.integral_deriv_eq_sub hdiff
  apply ContinuousOn.intervalIntegrable
  intro t ht
  exact ((hφ t ht).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
end PoincareMT.aO
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qu (Qd ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem lEZ (N : d9 g) {s δ : ℝ}
    (hlo : -N.epsilon⁻¹ < s - δ) (hhi : s + δ < N.epsilon⁻¹) :
    ∃ c : Qb e8 M,
      c.source = univ ×ˢ Ioo (-δ) δ ∧ c.target = N.region (s - δ) (s + δ) ∧
      Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c c.source ∧
      Qg (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ c.symm c.target ∧
      ∀ p : e8, c p = N.cO (p.1, s + p.2) := by
  let shift : e8 ≃ₜ e8 :=
    (Homeomorph.refl aZ).prodCongr (Homeomorph.addLeft s)
  let e := shift.toOpenPartialHomeomorph.trans N.aMz
  let W : Set e8 := univ ×ˢ Ioo (-δ) δ
  let c := e.restrOpen W (isOpen_univ.prod isOpen_Ioo)
  have hW : W ⊆ e.source := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    change s + t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    constructor <;> linarith [ht.1, ht.2]
  have hsource : c.source = W := inter_eq_right.mpr hW
  have hinv (x : M) : c.symm x =
      ((N.dD x).1, (N.dD x).2 - s) := by
    change ((N.dD x).1, -s + (N.dD x).2) = _
    congr 1
    ring
  have htarget : c.target = N.region (s - δ) (s + δ) := by
    ext x
    change ((x ∈ N.carrier ∧ N.dD x ∈ univ) ∧
      e.symm x ∈ W) ↔ _
    simp only [mem_univ, and_true]
    change (x ∈ N.carrier ∧ c.symm x ∈ W) ↔ _
    rw [hinv]
    change (x ∈ N.carrier ∧ True ∧ -δ < (N.dD x).2 - s ∧
      (N.dD x).2 - s < δ) ↔
      x ∈ N.carrier ∧ s - δ < (N.dD x).2 ∧
        (N.dD x).2 < s + δ
    constructor
    · rintro ⟨hx, _, hl, hu⟩
      exact ⟨hx, by linarith, by linarith⟩
    · rintro ⟨hx, hl, hu⟩
      exact ⟨hx, trivial, by linarith, by linarith⟩
  refine ⟨c, hsource, htarget, ?_, ?_, fun _ => rfl⟩
  · apply N.acz.comp
      (contMDiff_fst.prodMk (contMDiff_const.add contMDiff_snd)).contMDiffOn
    intro p hp
    exact (hW (hsource ▸ hp)).2
  · have hsub : c.target ⊆ N.carrier := by
      rw [htarget]
      exact fun _ hx => hx.1
    have hsm := N.afX.mono hsub
    have h : Qg (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun x => ((N.dD x).1, (N.dD x).2 - s))
        c.target := (contMDiff_fst.comp_contMDiffOn hsm).prodMk
      ((contMDiff_snd.comp_contMDiffOn hsm).sub contMDiffOn_const)
    exact h.congr (fun x _ => hinv x)
end PoincareMT.d9
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric IsManifold
open scoped Manifold ContDiff
namespace Poincare.Manifold.dfz
private abbrev E2 := Qd ℝ (Fin 2)
private abbrev S2 := PoincareMT.aZ
theorem z14
    (d : Qk (𝓡 2) (𝓡 2) S2 S2 ∞) (p : S2)
    {U : Set S2} (hU : IsOpen U) (hpU : p ∈ U) (hdU : EqOn d id U) :
    ∃ g : Qk (𝓡 2) (𝓡 2) E2 E2 ∞,
      (∀ x, g x = bua (-p) (d ((bua (-p)).symm x))) ∧
      ∃ K : Set E2, Qm K ∧ ∀ x, x ∉ K → g x = x := by
  let c := bua (-p)
  have bmz : c.source = {p}ᶜ := by simp [c]
  have bW4 : c.target = univ := qCI _
  have hp : d p = p := hdU hpU
  have hip : d.symm p = p := by
    apply d.injective
    change d (d.symm p) = d p
    rw [d.apply_symm_apply, hp]
  have hd : MapsTo d c.source c.source := by
    intro q hq
    simp only [bmz, mem_compl_iff, mem_singleton_iff] at hq ⊢
    exact fun h => hq (d.injective (h.trans hp.symm))
  have hdi : MapsTo d.symm c.source c.source := by
    intro q hq
    simp only [bmz, mem_compl_iff, mem_singleton_iff] at hq ⊢
    exact fun h => hq (d.symm.injective (h.trans hip.symm))
  have hx (x : E2) : x ∈ c.target := by rw [bW4]; trivial
  have hcx (x : E2) : c.symm x ∈ c.source := c.map_target (hx x)
  have hcm := iJ7 (-p)
  have hcs := contMDiffOn_of_mem_maximalAtlas hcm
  have fao := contMDiffOn_symm_of_mem_maximalAtlas hcm
  let g : Qk (𝓡 2) (𝓡 2) E2 E2 ∞ := {
    toEquiv := {
      toFun := fun x => c (d (c.symm x))
      invFun := fun x => c (d.symm (c.symm x))
      left_inv := by
        intro x
        change c (d.symm (c.symm (c (d (c.symm x))))) = x
        rw [c.left_inv (hd (hcx x)), d.symm_apply_apply, c.right_inv (hx x)]
      right_inv := by
        intro x
        change c (d (c.symm (c (d.symm (c.symm x))))) = x
        rw [c.left_inv (hdi (hcx x)), d.apply_symm_apply, c.right_inv (hx x)] }
    contMDiff_toFun := by
      intro x
      change ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun x => c (d (c.symm x))) x
      exact (hcs.contMDiffAt (c.open_source.mem_nhds (hd (hcx x)))).comp x
        (d.contMDiff.contMDiffAt.comp x
          (fao.contMDiffAt (c.open_target.mem_nhds (hx x))))
    contMDiff_invFun := by
      intro x
      change ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun x => c (d.symm (c.symm x))) x
      exact (hcs.contMDiffAt (c.open_source.mem_nhds (hdi (hcx x)))).comp x
        (d.symm.contMDiff.contMDiffAt.comp x
          (fao.contMDiffAt (c.open_target.mem_nhds (hx x)))) }
  have hUc : Uᶜ ⊆ c.source := by
    intro q hq
    rw [bmz]
    exact fun h => hq (h ▸ hpU)
  have hcompact : Qm (c '' Uᶜ) :=
    hU.isClosed_compl.isCompact.image_of_continuousOn (hcs.continuousOn.mono hUc)
  refine ⟨g, fun _ => rfl, c '' Uᶜ, hcompact, ?_⟩
  intro x hxK
  have hxU : c.symm x ∈ U := by
    by_contra h
    exact hxK ⟨c.symm x, h, c.right_inv (hx x)⟩
  change c (d (c.symm x)) = x
  rw [hdU hxU]
  exact c.right_inv (hx x)
theorem z16
    (d : Qk (𝓡 2) (𝓡 2) S2 S2 ∞) (p : S2) (hp : d p = p)
    (F : ℝ → Qk (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hF0 : ∀ x, F 0 x = x)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ × E2 => F z.1 z.2))
    {K : Set E2} (hK : Qm K) (hfix : ∀ t x, x ∉ K → F t x = x)
    (hF1 : ∀ x, F 1 x = bua (-p) (d ((bua (-p)).symm x))) :
    ∃ Φ : ℝ → Qk (𝓡 2) (𝓡 2) S2 S2 ∞,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun z : ℝ × S2 => Φ z.1 z.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun z : ℝ × S2 => (Φ z.1).symm z.2) ∧
      (∀ q, Φ 0 q = q) ∧ (∀ q, Φ 1 q = d q) ∧ (∀ t, Φ t p = p) := by
  let c := bua (-p)
  have bmz : c.source = {p}ᶜ := by simp [c]
  have bW4 : c.target = univ := qCI _
  have hcm := iJ7 (-p)
  obtain ⟨_, hsupport, Φ, hΦ0, hΦs, bJO, z3C⟩ :=
    kG.iIs c.symm
      (contMDiffOn_symm_of_mem_maximalAtlas hcm)
      (contMDiffOn_of_mem_maximalAtlas hcm) hK
      (by simp [c]) F hF0 hFs hfix
  have hΦp (t : ℝ) : Φ t p = p := by
    apply bJO
    intro h
    have h' := hsupport h
    simp [bmz] at h'
  refine ⟨Φ, hΦs, eYp Φ hΦs, hΦ0, ?_, hΦp⟩
  intro q
  by_cases hq : q = p
  · subst q
    rw [hΦp, hp]
  have hqc : q ∈ c.source := by simpa [bmz] using hq
  have lwp : d q ∈ c.source := by
    rw [bmz]
    exact fun h => hq (d.injective (h.trans hp.symm))
  have hx : c q ∈ c.target := c.map_source hqc
  have h := z3C 1 (c q) hx
  rw [c.left_inv hqc, hF1, c.left_inv hqc, c.left_inv lwp] at h
  exact h
end Poincare.Manifold.dfz
end
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qu (Qd ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem foC {a b : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹) :
    N.cO '' (univ ×ˢ Icc a b) ⊆ N.carrier := by
  rintro x ⟨z, hz, rfl⟩
  exact N.acj ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
theorem adt2 (a b : ℝ) :
    N.carrier ⊆ N.region (-N.epsilon⁻¹) a ∪
      N.cO '' (univ ×ˢ Icc a b) ∪ N.region b N.epsilon⁻¹ := by
  intro x hx
  have hz := (N.aa3 x hx).2
  by_cases hxa : (N.dD x).2 < a
  · exact Or.inl (Or.inl ⟨hx, hz.1, hxa⟩)
  by_cases hxb : b < (N.dD x).2
  · exact Or.inr ⟨hx, hxb, hz.2⟩
  exact Or.inl (Or.inr ⟨N.dD x,
    ⟨mem_univ _, le_of_not_gt hxa, le_of_not_gt hxb⟩,
    N.aif hx⟩)
variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
theorem l7r {a b : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹) :
    frontier N.carrier ⊆ closure (N.region (-N.epsilon⁻¹) a) ∪
      closure (N.region b N.epsilon⁻¹) := by
  intro x hx
  have hxc := closure_mono (N.adt2 a b)
    (frontier_subset_closure hx)
  rw [closure_union, closure_union, (N.aOz ha hb).isClosed.closure_eq]
    at hxc
  rcases hxc with (hneg | hmid) | hpos
  · exact Or.inl hneg
  · exact False.elim ((N.rO.frontier_eq ▸ hx).2
      (N.foC ha hb hmid))
  · exact Or.inr hpos
end PoincareMT.d9
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qu (Qd ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
private theorem nmY {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (2 * t - 1) * N.epsilon⁻¹ ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
  have hε := inv_pos.mpr N.epsilon_pos
  constructor
  · nlinarith [mul_pos ht.1 hε]
  · nlinarith [mul_pos (sub_pos.mpr ht.2) hε]
private theorem rOI {t : ℝ}
    (ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    (t * N.epsilon + 1) / 2 ∈ Ioo (0 : ℝ) 1 := by
  have hlo := (mul_lt_mul_of_pos_right ht.1 N.epsilon_pos)
  have hhi := (mul_lt_mul_of_pos_right ht.2 N.epsilon_pos)
  simp only [neg_mul, inv_mul_cancel₀ N.epsilon_pos.ne'] at hlo hhi
  constructor <;> linarith
def rOJ : Ioo (0 : ℝ) 1 ≃ₜ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ where
  toFun t := ⟨(2 * t.1 - 1) * N.epsilon⁻¹, N.nmY t.2⟩
  invFun t := ⟨(t.1 * N.epsilon + 1) / 2, N.rOI t.2⟩
  left_inv t := by
    apply Subtype.ext
    dsimp
    field_simp [N.epsilon_pos.ne']
    ring
  right_inv t := by
    apply Subtype.ext
    dsimp
    field_simp [N.epsilon_pos.ne']
    ring
  continuous_toFun := by
    fun_prop
  continuous_invFun := by
    fun_prop
def fSy : ae2 N.carrier where
  homeomorph := ((Homeomorph.refl aZ).prodCongr N.rOJ).trans
    N.coordinate
  coordinate z := N.cO (z.1, (2 * z.2 - 1) * N.epsilon⁻¹)
  aLn z := N.cO_eq (z.1, N.rOJ z.2)
  av5 := by
    apply N.acz.comp
      (contMDiff_fst.prodMk
        ((((contDiff_const.mul contDiff_id).sub contDiff_const).mul
          contDiff_const).contMDiff.comp contMDiff_snd)).contMDiffOn
    intro z hz
    exact ⟨mem_univ _, N.nmY hz.2⟩
  inverse x := ((N.dD x).1, ((N.dD x).2 * N.epsilon + 1) / 2)
  auh x hx := ⟨mem_univ _,
    N.rOI (N.aa3 x hx).2⟩
  tA := by
    intro z hz
    dsimp
    rw [N.aib
      (show (z.1, (2 * z.2 - 1) * N.epsilon⁻¹) ∈ N.acG from
        ⟨mem_univ _, N.nmY hz.2⟩)]
    refine Prod.ext rfl ?_
    dsimp
    field_simp [N.epsilon_pos.ne']
    ring
  z7 := by
    intro x hx
    dsimp
    have heq : (2 * (((N.dD x).2 * N.epsilon + 1) / 2) - 1) *
        N.epsilon⁻¹ = (N.dD x).2 := by
      field_simp [N.epsilon_pos.ne']
      ring
    rw [heq]
    exact N.aif hx
  yF := by
    exact (contMDiff_fst.comp_contMDiffOn N.afX).prodMk
      ((((contDiff_id.mul contDiff_const).add contDiff_const).div_const 2).contMDiff.comp
        contMDiff_snd |>.comp_contMDiffOn N.afX)
@[simp] theorem ac6N :
    N.fSy.asu = N.lK := by
  rw [N.amF]
  apply Set.ext
  intro x
  constructor
  · rintro ⟨⟨p, t⟩, ⟨_, ht⟩, hx⟩
    have ht' : t = 1 / 2 := ht
    subst t
    refine ⟨(p, 0), ⟨mem_univ _, mem_singleton 0⟩, ?_⟩
    simpa [fSy] using hx
  · rintro ⟨⟨p, t⟩, ⟨_, ht⟩, hx⟩
    have ht' : t = 0 := ht
    subst t
    refine ⟨(p, 1 / 2), ⟨mem_univ _, mem_singleton _⟩, ?_⟩
    simpa [fSy] using hx
end PoincareMT.d9
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qu (Qd ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
def dVa : Opens e8 :=
  ⟨N.acG, N.aJf⟩
def aeb : Opens M := ⟨N.carrier, N.rO⟩
def exW : Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
    N.dVa N.aeb ∞ where
  toFun z := ⟨N.cO z, N.acj z.property⟩
  invFun x := ⟨N.dD x, N.aa3 x x.property⟩
  left_inv z := Subtype.ext (N.aib z.property)
  right_inv x := Subtype.ext (N.aif x.property)
  contMDiff_toFun := by
    rw [← ContMDiff.subtypeVal_comp_iff N.aeb]
    exact N.acz.comp_contMDiff contMDiff_subtype_val fun z => z.property
  contMDiff_invFun := by
    rw [← ContMDiff.subtypeVal_comp_iff N.dVa]
    exact N.afX.comp_contMDiff contMDiff_subtype_val fun x => x.property
@[simp] theorem afDj (z : N.dVa) :
    (N.exW z : M) = N.cO z := rfl
@[simp] theorem afDk (x : N.aeb) :
    (N.exW.symm x : e8) = N.dD x := rfl
end PoincareMT.d9
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qd Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem zHK
    (v : Qd Real (Fin 3)) (hv : ‖v‖ = 1)
    {r : Real} (hr : 0 < r)
    (f : Hemisphere.Plane v -> sphere (0 : Qd Real (Fin 3)) 1)
    (hcenter : (f 0 : Qd Real (Fin 3)) = v)
    (hinj : InjOn f (closedBall 0 r))
    (hloc : ∀ x ∈ closedBall (0 : Hemisphere.Plane v) r,
      Qn 𝓘(Real, Hemisphere.Plane v) (𝓡 2) ∞ f x) :
    ∃ F : Qk (𝓡 3) (𝓡 3)
        (Qd Real (Fin 3)) (Qd Real (Fin 3)) ∞,
      F '' closedBall 0 1 = closedBall 0 1 ∧
      ∀ x ∈ closedBall (0 : Hemisphere.Plane v) r,
        F (f x) = (Hemisphere.toSphere hv x : Qd Real (Fin 3)) := by
  obtain ⟨e, hes, _, heq, he, hei⟩ :=
    Poincare.c0q
      (isCompact_closedBall 0 r) hinj hloc
  let d := Hemisphere.chart hv
  have bdS : e 0 = d 0 := by
    apply Subtype.ext
    rw [heq (hes (mem_closedBall_self hr.le)), hcenter]
    exact (Hemisphere.cvM hv).symm
  obtain ⟨L, _, K, _, _, P, hP0, hPs, _, hP⟩ :=
    qpQ e d he hei
      (Hemisphere.j5c hv).contMDiffOn
      (Hemisphere.contMDiffOn_chart_symm hv) hr hes (mem_univ _) bdS
  obtain ⟨Q, bt4, zHL⟩ :=
    Poincare.Manifold.qtB
      (P 1) (LinearIsometryEquiv.refl Real E3) P hPs
      (fun p => congrArg Subtype.val (hP0 p)) (fun _ => rfl)
  have hQ (p : S2) : Q p = (P 1 p : E3) := by
    simpa only [one_smul] using zHL p 1 (by norm_num)
  let A := Hemisphere.ezq v L.symm
  let N := by3.neighborhood A
  let b := Q.toHomeomorph.toOpenPartialHomeomorph.trans N
  have hbs : closedBall (0 : E3) 1 ⊆ b.source := by
    intro x hx
    exact ⟨mem_univ _, by3.b2K A
      (bt4 ▸ mem_image_of_mem Q hx)⟩
  have hb : Qg (𝓡 3) (𝓡 3) ∞ b b.source :=
    (by3.iGL A).comp
      Q.contMDiff.contMDiffOn inter_subset_right
  have hbi : Qg (𝓡 3) (𝓡 3) ∞ b.symm b.target :=
    Q.symm.contMDiff.comp_contMDiffOn
      ((by3.moX A).mono inter_subset_left)
  let B : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ := {
    toPartialEquiv := b.toPartialEquiv
    open_source := b.open_source
    open_target := b.open_target
    contMDiffOn_toFun := hb
    contMDiffOn_invFun := hbi }
  obtain ⟨F, hF⟩ := iHj zero_lt_one b
    (b.injOn.mono hbs) (fun x hx => ⟨B, hbs hx, fun _ _ => rfl⟩)
  refine ⟨F, ?_, ?_⟩
  · calc
      F '' closedBall 0 1 = b '' closedBall 0 1 := image_congr (fun x hx => hF x hx)
      _ = N '' (Q '' closedBall 0 1) := (image_image N Q _).symm
      _ = closedBall 0 1 := by rw [bt4]; exact by3.image_closedBall A
  · intro x hx
    rw [hF (f x) (sphere_subset_closedBall (f x).property)]
    change N (Q (f x)) = _
    rw [hQ, ← heq (hes hx), hP x hx]
    rw [by3.iGM A (d (L x)).property]
    change ‖A (Hemisphere.chart hv (L x) : E3)‖⁻¹ •
      A (Hemisphere.chart hv (L x) : E3) = _
    rw [Hemisphere.j49 hv A L.symm
      (Hemisphere.j5a L.symm) (Hemisphere.j5b L.symm),
      L.symm_apply_apply]
    rfl
theorem qtC
    {r : Real} (hr : 0 < r)
    (f : Qd Real (Fin 2) -> S2)
    (hinj : InjOn f (closedBall 0 r))
    (hloc : ∀ x ∈ closedBall (0 : Qd Real (Fin 2)) r,
      Qn (𝓡 2) (𝓡 2) ∞ f x) :
    ∃ J : Qd Real (Fin 2) ≃ₗᵢ[Real] Hemisphere.Plane (f 0 : E3),
      ∃ F : Qk (𝓡 3) (𝓡 3) E3 E3 ∞,
        F '' closedBall 0 1 = closedBall 0 1 ∧
        ∀ x ∈ closedBall (0 : Qd Real (Fin 2)) r,
          F (f x) = (Hemisphere.toSphere (norm_eq_of_mem_sphere (f 0)) (J x) : E3) := by
  let J : Qd Real (Fin 2) ≃ₗᵢ[Real] Hemisphere.Plane (f 0 : E3) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2
      (ne_zero_of_mem_unit_sphere (f 0))).repr.symm
  let g : Hemisphere.Plane (f 0 : E3) -> S2 := f ∘ J.symm
  have hJ (x : Hemisphere.Plane (f 0 : E3)) (hx : x ∈ closedBall 0 r) :
      J.symm x ∈ closedBall 0 r := by
    simpa only [mem_closedBall, dist_zero_right, J.symm.norm_map] using hx
  obtain ⟨F, bpQ, hF⟩ := zHK (f 0)
    (norm_eq_of_mem_sphere (f 0)) hr g (by simp [g])
    (fun x hx y hy hxy => J.symm.injective (hinj (hJ x hx) (hJ y hy) hxy))
    (fun x hx => (J.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x).comp
      (𝓡 2) S2 (hloc _ (hJ x hx)))
  refine ⟨J, F, bpQ, fun x hx => ?_⟩
  have hxJ : J x ∈ closedBall 0 r := by
    simpa only [mem_closedBall, dist_zero_right, J.norm_map] using hx
  simpa only [g, Function.comp_apply, J.symm_apply_apply] using hF (J x) hxJ
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qd Real (Fin 2)
theorem zwS
    {a b l l₀ l₁ u₁ u₀ u : Real} (hab : a < b)
    (ezv : l ≤ l₀) (drV : l₀ < l₁) (ezw : l₁ ≤ u₁)
    (drW : u₁ < u₀) (ezx : u₀ ≤ u)
    {U : Set E2} (hU : IsOpen U)
    (f : Real × Real → E2) {W : Set (Real × Real)}
    (hW : IsOpen W) (afm : Icc a b ×ˢ Icc l u ⊆ W)
    (hf : ContDiffOn Real ∞ f W)
    (hinj : ∀ t ∈ Icc a b, InjOn (fun s => f (t, s)) (Icc l u))
    (hder : ∀ t ∈ Icc a b, ∀ s ∈ Icc l u, deriv (fun y => f (t, y)) s ≠ 0)
    (aX7 : ∀ t ∈ Icc a b, ∀ s ∈ Icc l l₁ ∪ Icc u₁ u,
      f (t, s) = f (a, s))
    (htrace : ∀ t ∈ Icc a b, ∀ s ∈ Icc l₁ u₁, f (t, s) ∈ U) :
    ∃ K O : Set E2, Qm K ∧ K ⊆ U ∧ IsOpen O ∧
      (fun s => f (a, s)) '' (Icc l l₀ ∪ Icc u₀ u) ⊆ O ∧ Disjoint K O ∧
      ∃ dQ : Real → Qk (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, dQ a x = x) ∧
        ContDiff Real ∞ (fun z : Real × E2 => dQ z.1 z.2) ∧
        (∀ t x, x ∉ K → dQ t x = x) ∧
        (∀ t x, x ∈ O → dQ t x = x) ∧
        ∀ t ∈ Icc a b, ∀ s ∈ Icc l u, dQ t (f (a, s)) = f (t, s) := by
  have hmid : Icc l₁ u₁ ⊆ Icc l u :=
    Icc_subset_Icc (ezv.trans drV.le) (drW.le.trans ezx)
  have j6 : Icc l l₁ ∪ Icc u₁ u ⊆ Icc l u := by
    intro s hs
    rcases hs with hs | hs
    · exact ⟨hs.1, hs.2.trans (ezw.trans (drW.le.trans ezx))⟩
    · exact ⟨(ezv.trans (drV.le.trans ezw)).trans hs.1, hs.2⟩
  have zG1 : Icc l l₀ ∪ Icc u₀ u ⊆ Icc l u := by
    intro s hs
    apply j6
    rcases hs with hs | hs
    · exact Or.inl ⟨hs.1, hs.2.trans drV.le⟩
    · exact Or.inr ⟨drW.le.trans hs.1, hs.2⟩
  obtain ⟨F, V, hF, hV, hKV, _, hFeq⟩ :=
    Poincare.Analysis.do3
      (isCompact_Icc.prod isCompact_Icc) hW afm f hf
  have heq (t : Real) (ht : t ∈ Icc a b) (s : Real) (hs : s ∈ Icc l u) :
      F (t, s) = f (t, s) := hFeq (hKV ⟨ht, hs⟩)
  have ceH (t : Real) (ht : t ∈ Icc a b) (s : Real) (hs : s ∈ Icc l u) :
      deriv (fun y => F (t, y)) s = deriv (fun y => f (t, y)) s := by
    apply Filter.EventuallyEq.deriv_eq
    have iJ : ∀ᶠ y in 𝓝 s, (t, y) ∈ V :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hV.mem_nhds (hKV ⟨ht, hs⟩))
    exact iJ.mono (fun _ hy => hFeq hy)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  obtain ⟨K, O, hK, hKU, hO, ms8, hKO, dQ, hi, hs, hfix, eYi, aR1⟩ :=
    zGX
      hab ezv drV ezw drW ezx hU F hF (by
        intro t ht s hs y hy he
        apply hinj t ht hs hy
        simpa only [heq t ht s hs, heq t ht y hy] using he) (by
        intro t ht s hs
        rw [ceH t ht s hs]
        exact hder t ht s hs) (by
        intro t ht s hs
        rw [heq t ht s (j6 hs), heq a ha s (j6 hs)]
        exact aX7 t ht s hs) (by
        intro t ht s hs
        rw [heq t ht s (hmid hs)]
        exact htrace t ht s hs)
  refine ⟨K, O, hK, hKU, hO, ?_, hKO, dQ, hi, hs, hfix, eYi, ?_⟩
  · rintro x ⟨s, hs, rfl⟩
    change f (a, s) ∈ O
    rw [← heq a ha s (zG1 hs)]
    exact ms8 (mem_image_of_mem _ hs)
  · intro t ht s hs
    simpa only [heq a ha s hs, heq t ht s hs] using aR1 t ht s hs
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qd Real (Fin 2)
private abbrev E3 := Qd Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zLp
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1) (p : S2)
    (e : Qb E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : Qg (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qg (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real v (f (e x)) =
      inner Real v (f p) - x 0 ^ 2 + x 1 ^ 2)
    {ε : Real} (hε : 0 < ε) :
    ∃ J : E2 ≃ₗᵢ[Real] (Real ∙ v)ᗮ, ∃ a > 0,
      closedBall (0 : E2) a ⊆ e.source ∧
      ∃ A : Qk 𝓘(Real, (Real ∙ v)ᗮ) 𝓘(Real, (Real ∙ v)ᗮ)
          (Real ∙ v)ᗮ (Real ∙ v)ᗮ ∞,
      ∃ D : Qk (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y : E3, inner Real v (D y) = inner Real v y) ∧
        (∀ (t : Real) (x : (Real ∙ v)ᗮ), D (t • v + (x : E3)) = t • v + (A x : E3)) ∧
        (∀ x ∈ closedBall (0 : E2) a,
          D (f (e x)) = (J x : E3) +
            (inner Real v (f p) - x 0 ^ 2 + x 1 ^ 2) • v) ∧
        ∃ r : Real, 0 < r ∧ r < ε ∧ agC r ⊆ ball (0 : E2) a ∧
          (∀ q : S2, inner Real v (f q) = inner Real v (f p) ->
            (bJR J (D (f q)) ∈ agC r ↔ q ∈ e '' agC r)) ∧
          (∀ q : S2, inner Real v (f q) = inner Real v (f p) ->
            (bJR J (D (f q)) ∈ aiU r ↔ q ∈ e '' aiU r)) ∧
          {q : S2 | inner Real v (f q) = inner Real v (f p) ∧
            bJR J (D (f q)) ∈ agC r \ aiU r} =
              range (fun i : Fin 2 × Fin 2 => e (contact r i)) ∧
          Function.Injective (fun i : Fin 2 × Fin 2 => e (contact r i)) ∧
          ∀ (α β : Real -> S2),
            Qs α (Icc (0 : Real) 1) -> Qs β (Icc (0 : Real) 1) ->
            MapsTo α (Icc (0 : Real) 1)
              ({q | inner Real v (f q) = inner Real v (f p)} \ e '' aiU r) ->
            MapsTo β (Icc (0 : Real) 1)
              ({q | inner Real v (f q) = inner Real v (f p)} \ e '' aiU r) ->
            α 0 = e (contact r (1, 1)) -> α 1 = e (contact r (0, 0)) ->
            β 0 = e (contact r (0, 1)) -> β 1 = e (contact r (1, 0)) ->
            ¬ Disjoint (α '' Icc (0 : Real) 1) (β '' Icc (0 : Real) 1) := by
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ (fun q => inner Real v (f q)) :=
    (innerSL Real v).contMDiff.comp hf.contMDiff
  have hfσ : ∀ x ∈ e.source, inner Real v (f (e x)) =
      inner Real v (f p) + ∑ i : Fin 2, (![-1, 1] i : Real) * x i ^ 2 := by
    intro x hx
    rw [zF x hx]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_one_mul, one_mul]
    ring
  have hσ : ∀ i : Fin 2, (![-1, 1] i : Real) ≠ 0 := by
    intro i
    fin_cases i <;> norm_num
  have hp : mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p = 0 := by
    rw [← hep]
    exact (qvM hh e he hei
      (inner Real v (f p)) ![-1, 1] hσ hfσ he0).mpr rfl
  obtain ⟨J, a, ha, has, A, D, axY, eYR, hD⟩ :=
    gN4
      hf hv p hp e he0 hep he hei ![-1, 1] hfσ
  have r7 : ∀ x ∈ closedBall (0 : E2) a,
      D (f (e x)) = (J x : E3) +
        (inner Real v (f p) - x 0 ^ 2 + x 1 ^ 2) • v := by
    intro x hx
    rw [hD x hx]
    congr 2
    simp [Fin.sum_univ_two]
    ring
  exact ⟨J, a, ha, has, A, D, axY, eYR, r7,
    zLq hf hv p e hep ha has J D axY r7 hε⟩
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E3 := Qd Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2+1) := ⟨by simp⟩
theorem mrF (b : Real) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun p : S2 => shear b p) := by
  have hc := contMDiff_coe_sphere (n := 2) (m := ∞) (E := E3)
  apply Poincare.Geometry.Manifold.bj0
    ((shear b).contMDiff.comp hc) ((shear b).injective.comp Subtype.val_injective)
  intro p
  rw [mfderiv_comp p (((shear b).contMDiff (p : E3)).mdifferentiableAt (by simp))
    ((hc p).mdifferentiableAt (by simp))]
  apply ((shear b).mfderivToContinuousLinearEquiv (by simp) (p : E3)).injective.comp
  convert! injective_mvfderiv_subtypeVal_sphere p
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle
private abbrev E2 := Qd Real (Fin 2)
private abbrev E3 := Qd Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private abbrev axis : E3 := EuclideanSpace.single 2 1
private abbrev gOy := (Real ∙ axis)ᗮ
private instance : Fact (Module.finrank Real E3 = 2+1) := ⟨by simp⟩
theorem mrF :
    _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun p : S2 => shear p) := by
  have hc := contMDiff_coe_sphere (n := 2) (m := ∞) (E := E3)
  apply Poincare.Geometry.Manifold.bj0
    (shear.contMDiff.comp hc) (shear.injective.comp Subtype.val_injective)
  intro p
  rw [mfderiv_comp p ((shear.contMDiff (p : E3)).mdifferentiableAt (by simp))
    ((hc p).mdifferentiableAt (by simp))]
  apply (shear.mfderivToContinuousLinearEquiv (by simp) (p : E3)).injective.comp
  convert! injective_mvfderiv_subtypeVal_sphere p
theorem zJP :
    ∃ e : Qb E2 S2,
      0 ∈ e.source ∧ e 0 = bGI ∧
      Qg (𝓡 2) (𝓡 2) ∞ e e.source ∧
      Qg (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      ∃ J : E2 ≃ₗᵢ[Real] gOy, ∃ r > 0,
        closedBall (0 : E2) r ⊆ e.source ∧
        ∃ A : Qk 𝓘(Real, gOy) 𝓘(Real, gOy)
            gOy gOy ∞,
        ∃ D : Qk (𝓡 3) (𝓡 3) E3 E3 ∞,
          (∀ y : E3, D y 2 = y 2) ∧
          (∀ (t : Real) (x : gOy),
            D (t • axis + (x : E3)) = t • axis + (A x : E3)) ∧
          (∀ p : S2, D (shear p) 2 = height p) ∧
          ∀ x ∈ closedBall (0 : E2) r,
            D (shear (e x)) = (J x : E3) + (-1-(x 0)^2+(x 1)^2) • axis := by
  obtain ⟨e, he0, hep, he, hei, zF⟩ := quK
  have mJ (y : E3) : inner Real axis y = y 2 := by
    simp [axis, PiLp.inner_apply]
  have aqb : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun p : S2 => inner Real axis (shear p)) bGI = 0 := by
    have heq : (fun p : S2 => inner Real axis (shear p)) = height :=
      funext (fun p => mJ (shear p))
    rw [heq]
    exact quL
  have hf : ∀ x ∈ e.source, inner Real axis (shear (e x)) =
      inner Real axis (shear bGI) + ∑ i : Fin 2, (![(-1 : Real), 1] i) * (x i)^2 := by
    intro x hx
    rw [mJ, mJ]
    change height (e x) = height bGI + _
    rw [zF x hx, dWh]
    simp [Fin.sum_univ_two]
    ring
  obtain ⟨J, r, hr, hrs, A, D, axY, eYR, hD⟩ :=
    gN4 mrF
      (show ‖axis‖ = 1 by simp [axis]) bGI aqb e he0 hep he hei ![-1, 1] hf
  refine ⟨e, he0, hep, he, hei, J, r, hr, hrs, A, D, ?_, eYR, ?_, ?_⟩
  · intro y
    simpa only [mJ] using axY y
  · intro p
    simpa only [mJ, height] using axY (shear p)
  · intro x hx
    rw [hD x hx, mJ]
    change (J x : E3) + (height bGI + _) • axis = _
    rw [dWh]
    congr 2
    simp [Fin.sum_univ_two]
    ring
end Poincare.Manifold.kG.Saddle
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Reverse
private abbrev E3 := Qd Real (Fin 3)
theorem zTS
    (B F : E3 ≃ₜ E3)
    (kO : Disjoint (F '' ball (0 : E3) 1) (B '' sphere (0 : E3) 1)) :
    F '' closedBall (0 : E3) 1 ⊆ B '' closedBall (0 : E3) 1 ∨
      (B '' closedBall (0 : E3) 1) ∩ (F '' closedBall (0 : E3) 1) =
        (B '' sphere (0 : E3) 1) ∩ (F '' sphere (0 : E3) 1) := by
  have bGO : IsClosed (B '' closedBall (0 : E3) 1) :=
    B.isClosedMap _ isClosed_closedBall
  have hcover : F '' ball (0 : E3) 1 ⊆
      (B '' ball (0 : E3) 1) ∪ (B '' closedBall (0 : E3) 1)ᶜ := by
    intro y hy
    by_cases hball : y ∈ B '' ball (0 : E3) 1
    · exact Or.inl hball
    right
    rintro ⟨x, hx, rfl⟩
    have hnorm : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hx)
      (le_of_not_gt fun h => hball ⟨x, mem_ball_zero_iff.mpr h, rfl⟩)
    exact disjoint_left.mp kO hy ⟨x, mem_sphere_zero_iff_norm.mpr hnorm, rfl⟩
  have hconn : IsPreconnected (F '' ball (0 : E3) 1) :=
    (convex_ball (0 : E3) 1).isPreconnected.image F F.continuous.continuousOn
  have hsep : Disjoint (B '' ball (0 : E3) 1) (B '' closedBall (0 : E3) 1)ᶜ :=
    disjoint_left.mpr fun _ hy hz => hz ((image_mono ball_subset_closedBall) hy)
  have hclosure (G : E3 ≃ₜ E3) :
      closure (G '' ball (0 : E3) 1) = G '' closedBall (0 : E3) 1 := by
    rw [← G.image_closure, closure_ball (0 : E3) (by norm_num : (1 : Real) ≠ 0)]
  rcases hconn.subset_or_subset (B.isOpenMap _ isOpen_ball) bGO.isOpen_compl
      hsep hcover with hin | hout
  · left
    simpa only [hclosure] using closure_mono hin
  right
  have dsw : F '' closedBall (0 : E3) 1 ⊆ (B '' ball (0 : E3) 1)ᶜ := by
    have h := closure_mono hout
    rwa [hclosure, closure_compl, ← B.image_interior,
      interior_closedBall (0 : E3) (by norm_num : (1 : Real) ≠ 0)] at h
  apply Subset.antisymm
  · rintro y ⟨hyB, hyF⟩
    have hsB : y ∈ B '' sphere (0 : E3) 1 := by
      obtain ⟨x, hx, rfl⟩ := hyB
      refine ⟨x, mem_sphere_zero_iff_norm.mpr ?_, rfl⟩
      exact le_antisymm (mem_closedBall_zero_iff.mp hx)
        (le_of_not_gt fun h => dsw hyF ⟨x, mem_ball_zero_iff.mpr h, rfl⟩)
    refine ⟨hsB, ?_⟩
    obtain ⟨x, hx, rfl⟩ := hyF
    refine ⟨x, mem_sphere_zero_iff_norm.mpr ?_, rfl⟩
    exact le_antisymm (mem_closedBall_zero_iff.mp hx)
      (le_of_not_gt fun h => disjoint_left.mp kO
        ⟨x, mem_ball_zero_iff.mpr h, rfl⟩ hsB)
  · exact inter_subset_inter (image_mono sphere_subset_closedBall)
      (image_mono sphere_subset_closedBall)
theorem mvI
    {v : E3}
    (A : Qk 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (F : E3 ≃ₜ E3)
    (hbound : ∀ y ∈ F '' closedBall (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1)
    {y : E3} (hy : y ∈ F '' ball (0 : E3) 1) :
    (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' ball 0 1 := by
  let P := (Hemisphere.Plane v).orthogonalProjectionOnto
  have hsurj : Surjective P := fun x => ⟨x, by simp [P]⟩
  have hopen : IsOpen (P '' (F '' ball (0 : E3) 1)) :=
    P.isOpenMap hsurj _ (F.isOpenMap _ isOpen_ball)
  have hsub : P '' (F '' ball (0 : E3) 1) ⊆ A '' closedBall 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact hbound z ((image_mono ball_subset_closedBall) hz)
  have hmem := (interior_maximal hsub hopen) (mem_image_of_mem P hy)
  change P y ∈ interior (A.toHomeomorph '' closedBall 0 1) at hmem
  rwa [← A.toHomeomorph.image_interior,
    interior_closedBall (0 : Hemisphere.Plane v) (by norm_num : (1 : Real) ≠ 0)] at hmem
end Poincare.Manifold.kG.Reverse
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.cob
private abbrev E1 := Qd Real (Fin 1)
private abbrev E2 := Qd Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
theorem qoD
    (P : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞) (p : S1) (hp : (p : E2) ∈ P.source)
    (fq : ∀ᶠ x in 𝓝 (p : E2), x ∈ sphere (0 : E2) 1 → P x ∈ sphere (0 : E2) 1) :
    ∃ f : S1 → S1, Qn (𝓡 1) (𝓡 1) ∞ f p ∧
      ∀ᶠ q in 𝓝 p, (f q : E2) = P q := by
  classical
  let f : S1 → S1 := fun q => if h : P q ∈ sphere (0 : E2) 1 then ⟨P q, h⟩ else p
  obtain ⟨U, hU, hUopen, hpU⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (P.open_source.mem_nhds hp) fq)
  let V : Opens S1 := ⟨Subtype.val ⁻¹' U, hUopen.preimage continuous_subtype_val⟩
  have hVP {q : S1} (hq : q ∈ V) : (q : E2) ∈ P.source := (hU hq).1
  have qoE {q : S1} (hq : q ∈ V) : P q ∈ sphere (0 : E2) 1 :=
    (hU hq).2 q.property
  have aeh {q : S1} (hq : q ∈ V) : (f q : E2) = P q := by
    simp only [f, dif_pos (qoE hq)]
  have liZ : ContMDiff (𝓡 1) (𝓡 2) ∞ (fun q : V => P (q : S1)) := by
    intro q
    exact (P.contMDiffOn.contMDiffAt (P.open_source.mem_nhds (hVP q.property))).comp q
      ((contMDiff_coe_sphere.comp contMDiff_subtype_val) q)
  have hfV : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun q : V => f (q : S1)) := by
    have h := liZ.codRestrict_sphere (n := 1) (fun q : V => qoE q.property)
    convert! h using 1
    funext q
    exact Subtype.ext (aeh q.property)
  have hfs : Qg (𝓡 1) (𝓡 1) ∞ f V := by
    intro q hq
    exact (contMDiffAt_subtype_iff.mp (hfV ⟨q, hq⟩)).contMDiffWithinAt
  have hbij (q : S1) (hq : q ∈ V) : Bijective (mfderiv (𝓡 1) (𝓡 1) f q) := by
    have hqf : Qv (𝓡 1) (𝓡 1) ∞ f q :=
      hfs.contMDiffAt (V.isOpen.mem_nhds hq)
    have hqP := P.contMDiffOn.contMDiffAt (P.open_source.mem_nhds (hVP hq))
    have heq : (fun z : S1 => (f z : E2)) =ᶠ[𝓝 q] (fun z : S1 => P z) := by
      filter_upwards [V.isOpen.mem_nhds hq] with z hz
      exact aeh hz
    have mpo := mfderiv_comp q
      ((contMDiff_coe_sphere (n := 1) (m := ∞) (f q)).mdifferentiableAt (by simp))
      (hqf.mdifferentiableAt (by simp))
    have mpp := mfderiv_comp q (hqP.mdifferentiableAt (by simp))
      ((contMDiff_coe_sphere (n := 1) (m := ∞) q).mdifferentiableAt (by simp))
    have aap := heq.mfderiv_eq (I := 𝓡 1) (I' := 𝓡 2)
    change mfderiv (𝓡 1) (𝓡 2) (Subtype.val ∘ f) q =
      mfderiv (𝓡 1) (𝓡 2) (P ∘ Subtype.val) q at aap
    rw [mpo, mpp] at aap
    have zv9 : Injective (mfderiv (𝓡 1) (𝓡 2) (Subtype.val : S1 → E2) q) := by
      convert! injective_mvfderiv_subtypeVal_sphere q
    have hloc : Qn (𝓡 2) (𝓡 2) ∞ P (q : E2) :=
      ⟨P, hVP hq, eqOn_refl _ _⟩
    have hPi : Injective (mfderiv (𝓡 2) (𝓡 2) P q) :=
      (hloc.mfderivToContinuousLinearEquiv (by simp)).injective
    have hfi : Injective (mfderiv (𝓡 1) (𝓡 1) f q) := by
      intro x y hxy
      apply zv9
      apply hPi
      have hh := congrArg
        (mfderiv (𝓡 1) (𝓡 2) (Subtype.val : S1 → E2) (f q)) hxy
      exact (congrArg (fun L => L x) aap).symm.trans
        (hh.trans (congrArg (fun L => L y) aap))
    exact ⟨hfi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := E1) (V₂ := E1) (f := (mfderiv (𝓡 1) (𝓡 1) f q).toLinearMap) rfl).mp hfi⟩
  refine ⟨f, Poincare.emz V.isOpen hfs hbij
    ⟨p, hpU⟩, ?_⟩
  filter_upwards [V.isOpen.mem_nhds (show p ∈ V from hpU)] with q hq
  exact aeh hq
end Poincare.Manifold.kG.cob
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Compression
private abbrev E2 := Qd Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
theorem zze
    (v : Qd Real (Fin 2)) (hv : ‖v‖ = 1)
    {r : Real} (hr : 0 < r)
    (f : Hemisphere.Plane v -> sphere (0 : Qd Real (Fin 2)) 1)
    (hcenter : (f 0 : Qd Real (Fin 2)) = v)
    (hinj : InjOn f (closedBall 0 r))
    (hloc : ∀ x ∈ closedBall (0 : Hemisphere.Plane v) r,
      Qn 𝓘(Real, Hemisphere.Plane v) (𝓡 1) ∞ f x) :
    ∃ F : Qk (𝓡 2) (𝓡 2)
        (Qd Real (Fin 2)) (Qd Real (Fin 2)) ∞,
      F '' closedBall 0 1 = closedBall 0 1 ∧
      ∀ x ∈ closedBall (0 : Hemisphere.Plane v) r,
        F (f x) = (Hemisphere.toSphere hv x : Qd Real (Fin 2)) := by
  obtain ⟨e, hes, _, heq, he, hei⟩ :=
    Poincare.c0q
      (isCompact_closedBall 0 r) hinj hloc
  let d := Hemisphere.chart hv
  have bdS : e 0 = d 0 := by
    apply Subtype.ext
    rw [heq (hes (mem_closedBall_self hr.le)), hcenter]
    exact (Hemisphere.cvM hv).symm
  obtain ⟨L, _, K, _, _, P, hP0, hPs, _, hP⟩ :=
    qpQ e d he hei
      (Hemisphere.j5c hv).contMDiffOn
      (Hemisphere.contMDiffOn_chart_symm hv) hr hes (mem_univ _) bdS
  obtain ⟨Q, hQ, bt4, _⟩ :=
    j5t (P 1)
  let A := Hemisphere.ezq v L.symm
  let N := by3.neighborhood A
  let b := Q.toHomeomorph.toOpenPartialHomeomorph.trans N
  have hbs : closedBall (0 : E2) 1 ⊆ b.source := by
    intro x hx
    exact ⟨mem_univ _, by3.b2K A
      (bt4 ▸ mem_image_of_mem Q hx)⟩
  have hb : Qg (𝓡 2) (𝓡 2) ∞ b b.source :=
    (by3.iGL A).comp
      Q.contMDiff.contMDiffOn inter_subset_right
  have hbi : Qg (𝓡 2) (𝓡 2) ∞ b.symm b.target :=
    Q.symm.contMDiff.comp_contMDiffOn
      ((by3.moX A).mono inter_subset_left)
  let B : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ := {
    toPartialEquiv := b.toPartialEquiv
    open_source := b.open_source
    open_target := b.open_target
    contMDiffOn_toFun := hb
    contMDiffOn_invFun := hbi }
  obtain ⟨F, hF⟩ := iHj zero_lt_one b
    (b.injOn.mono hbs) (fun x hx => ⟨B, hbs hx, fun _ _ => rfl⟩)
  refine ⟨F, ?_, ?_⟩
  · calc
      F '' closedBall 0 1 = b '' closedBall 0 1 := image_congr (fun x hx => hF x hx)
      _ = N '' (Q '' closedBall 0 1) := (image_image N Q _).symm
      _ = closedBall 0 1 := by rw [bt4]; exact by3.image_closedBall A
  · intro x hx
    rw [hF (f x) (sphere_subset_closedBall (f x).property)]
    change N (Q (f x)) = _
    rw [hQ, ← heq (hes hx), hP x hx]
    rw [by3.iGM A (d (L x)).property]
    change ‖A (Hemisphere.chart hv (L x) : E2)‖⁻¹ •
      A (Hemisphere.chart hv (L x) : E2) = _
    rw [Hemisphere.j49 hv A L.symm
      (Hemisphere.j5a L.symm) (Hemisphere.j5b L.symm),
      L.symm_apply_apply]
    rfl
theorem mql
    {r : Real} (hr : 0 < r)
    (f : Qd Real (Fin 1) -> S1)
    (hinj : InjOn f (closedBall 0 r))
    (hloc : ∀ x ∈ closedBall (0 : Qd Real (Fin 1)) r,
      Qn (𝓡 1) (𝓡 1) ∞ f x) :
    ∃ J : Qd Real (Fin 1) ≃ₗᵢ[Real] Hemisphere.Plane (f 0 : E2),
      ∃ F : Qk (𝓡 2) (𝓡 2) E2 E2 ∞,
        F '' closedBall 0 1 = closedBall 0 1 ∧
        ∀ x ∈ closedBall (0 : Qd Real (Fin 1)) r,
          F (f x) = (Hemisphere.toSphere (norm_eq_of_mem_sphere (f 0)) (J x) : E2) := by
  let J : Qd Real (Fin 1) ≃ₗᵢ[Real] Hemisphere.Plane (f 0 : E2) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 1
      (ne_zero_of_mem_unit_sphere (f 0))).repr.symm
  let g : Hemisphere.Plane (f 0 : E2) -> S1 := f ∘ J.symm
  have hJ (x : Hemisphere.Plane (f 0 : E2)) (hx : x ∈ closedBall 0 r) :
      J.symm x ∈ closedBall 0 r := by
    simpa only [mem_closedBall, dist_zero_right, J.symm.norm_map] using hx
  obtain ⟨F, bpQ, hF⟩ := zze (f 0)
    (norm_eq_of_mem_sphere (f 0)) hr g (by simp [g])
    (fun x hx y hy hxy => J.symm.injective (hinj (hJ x hx) (hJ y hy) hxy))
    (fun x hx => (J.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x).comp
      (𝓡 1) S1 (hloc _ (hJ x hx)))
  refine ⟨J, F, bpQ, fun x hx => ?_⟩
  have hxJ : J x ∈ closedBall 0 r := by
    simpa only [mem_closedBall, dist_zero_right, J.norm_map] using hx
  simpa only [g, Function.comp_apply, J.symm_apply_apply] using hF (J x) hxJ
namespace Normalization
private abbrev E1 := Qd Real (Fin 1)
private abbrev E2 := Qd Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
theorem zzf
    (b : Qk (𝓡 2) (𝓡 2) E2 E2 ∞)
    (g : E1 → S1)
    (hgi : InjOn g (closedBall 0 1))
    (hgl : ∀ x ∈ closedBall (0 : E1) 1,
      Qn (𝓡 1) (𝓡 1) ∞ g x) :
    ∃ J : E1 ≃ₗᵢ[Real] Hemisphere.Plane (g 0 : E2),
      ∃ H : Qk (𝓡 2) (𝓡 2) E2 E2 ∞,
        H '' (b '' closedBall 0 1) = closedBall 0 1 ∧
        H '' (b '' ball 0 1) = ball 0 1 ∧
        H '' (b '' sphere 0 1) = sphere 0 1 ∧
        (∀ x ∈ closedBall (0 : E1) 1,
          H (b (g x)) = (Hemisphere.toSphere (norm_eq_of_mem_sphere (g 0)) (J x) : E2)) ∧
        H '' ((fun x => b (g x)) '' closedBall (0 : E1) 1) =
          (fun y => (Hemisphere.toSphere (norm_eq_of_mem_sphere (g 0)) y : E2)) ''
            closedBall (0 : Hemisphere.Plane (g 0 : E2)) 1 ∧
        H '' ((fun x => b (g x)) '' ball (0 : E1) 1) =
          (fun y => (Hemisphere.toSphere (norm_eq_of_mem_sphere (g 0)) y : E2)) ''
            ball (0 : Hemisphere.Plane (g 0 : E2)) 1 ∧
        H '' ((fun x => b (g x)) '' sphere (0 : E1) 1) =
          (fun y => (Hemisphere.toSphere (norm_eq_of_mem_sphere (g 0)) y : E2)) ''
            sphere (0 : Hemisphere.Plane (g 0 : E2)) 1 := by
  obtain ⟨J, N, bJy, mqm⟩ :=
    mql zero_lt_one g hgi hgl
  let H := b.symm.trans N
  have hHb (x : E2) : H (b x) = N x := by
    change N (b.symm (b x)) = N x
    rw [b.symm_apply_apply]
  have de1 : H '' (b '' closedBall (0 : E2) 1) = closedBall 0 1 := by
    rw [image_image]
    calc
      (fun x => H (b x)) '' closedBall (0 : E2) 1 = N '' closedBall 0 1 :=
        image_congr (fun x _ => hHb x)
      _ = closedBall 0 1 := bJy
  have mqn : H '' (b '' ball (0 : E2) 1) = ball 0 1 := by
    have h := congrArg interior de1
    change interior (H.toHomeomorph '' (b.toHomeomorph '' closedBall (0 : E2) 1)) =
      interior (closedBall (0 : E2) 1) at h
    rw [← H.toHomeomorph.image_interior, ← b.toHomeomorph.image_interior,
      interior_closedBall (0 : E2) one_ne_zero] at h
    exact h
  have eYd : H '' (b '' sphere (0 : E2) 1) = sphere 0 1 := by
    have h := congrArg frontier de1
    change frontier (H.toHomeomorph '' (b.toHomeomorph '' closedBall (0 : E2) 1)) =
      frontier (closedBall (0 : E2) 1) at h
    rw [← H.toHomeomorph.image_frontier, ← b.toHomeomorph.image_frontier,
      frontier_closedBall (0 : E2) one_ne_zero] at h
    exact h
  have iHk (x : E1) (hx : x ∈ closedBall 0 1) :
      H (b (g x)) = (Hemisphere.toSphere (norm_eq_of_mem_sphere (g 0)) (J x) : E2) := by
    rw [hHb]
    exact mqm x hx
  have himage (s : Set E1) (hs : s ⊆ closedBall 0 1) :
      H '' ((fun x => b (g x)) '' s) =
        (fun y => (Hemisphere.toSphere (norm_eq_of_mem_sphere (g 0)) y : E2)) '' (J '' s) := by
    rw [image_image, image_image]
    exact image_congr (fun x hx => iHk x (hs hx))
  refine ⟨J, H, de1, mqn, eYd, iHk, ?_, ?_, ?_⟩
  · rw [himage _ Subset.rfl, J.image_closedBall]
    simp only [map_zero]
  · rw [himage _ ball_subset_closedBall, J.image_ball]
    simp only [map_zero]
  · rw [himage _ sphere_subset_closedBall, J.image_sphere]
    simp only [map_zero]
end Normalization
end Poincare.Manifold.kG.akl.Compression
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
private abbrev E2 := Qd ℝ (Fin 2)
private instance : Fact (Module.finrank ℝ E2 = 2) := ⟨by simp⟩
theorem zuO
    (e : ℂ ≃ₗᵢ[ℝ] E2) (o : Orientation ℝ E2 (Fin 2))
    {n : ℕ} (p : Polygon E2 (n + 3)) (hp : amq p) :
    ∃ d : ℝ, 0 < d ∧ d < 1 / 2 ∧
      ∀ δ : ℝ, 0 < δ → δ < d → ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ →
        (∀ s, δ ≤ |s| → ρ s = |s|) →
        (∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) → (∀ s, |deriv ρ s| ≤ 1) →
        ∃ F : E2 ≃ₘ[ℝ] E2,
          F '' sphere (0 : E2) 1 = range (aL6 ρ p) := by
  induction n with
  | zero =>
    refine ⟨2 / 9, by norm_num, by norm_num, ?_⟩
    intro δ hδ aqC ρ hρ htail hbound hder
    exact zvi e hp hδ aqC htail hbound hρ hder
  | succ n ih =>
    obtain ⟨k, _, _, had, _⟩ := hp.qn2 (by simp) (by omega) 0
    let q := bry p k 1
    have hq : amq q := hp.iGQ k had (by simp)
    let r := dGG q (finRotate (n + 4) k)
    have hr : amq r := hq.zuW _
    have hmid : r (Fin.last (n + 3)) = midpoint ℝ (r (Fin.last (n + 2)).castSucc) (r 0) :=
      zuZ q k (hp.zvg k)
    have aQu : r (Fin.last (n + 3)) ∈
        segment ℝ (r ((finRotate (n + 4)).symm (Fin.last (n + 3))))
          (r (finRotate (n + 4) (Fin.last (n + 3)))) := by
      have aeH : (finRotate (n + 4)).symm (Fin.last (n + 3)) =
          (Fin.last (n + 2)).castSucc := by
        apply (finRotate (n + 4)).injective
        rw [Equiv.apply_symm_apply]
        exact (finRotate_of_lt (Fin.last (n + 2)).isLt).symm
      rw [aeH, finRotate_last, hmid]
      exact midpoint_mem_segment _ _
    let s := cvN r (Fin.last (n + 3))
    have hs : amq s := hr.zvj _ aQu
    obtain ⟨d₀, hd₀, afuk, hpush⟩ := zvh e o hp k had
    obtain ⟨d₁, hd₁, aful, blA⟩ := zvk e o hr hmid
    obtain ⟨d₂, hd₂, afum, aC5⟩ := ih s hs
    refine ⟨min d₀ (min d₁ d₂), lt_min hd₀ (lt_min hd₁ hd₂),
      (min_le_left _ _).trans_lt (by linarith), ?_⟩
    intro δ hδ aqC ρ hρ htail hbound hder
    have hδ₀ : δ < d₀ := aqC.trans_le (min_le_left _ _)
    have hδ₁ : δ < d₁ := aqC.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hδ₂ : δ < d₂ := aqC.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨A, _, hA⟩ := hpush δ hδ hδ₀ ρ hρ htail hbound hder
    obtain ⟨B, _, hB⟩ := blA δ hδ hδ₁ ρ hρ htail hbound hder
    obtain ⟨C, hC⟩ := aC5 δ hδ hδ₂ ρ hρ htail hbound hder
    have hshift : range (aL6 ρ r) = range (aL6 ρ q) :=
      zuY ρ q _
    have hBA : (A.trans B) '' range (aL6 ρ p) =
        range (aL6 ρ s) := by
      change (fun x => B (A x)) '' _ = _
      rw [← image_image B A, hA, ← hshift]
      exact hB
    refine ⟨C.trans (A.trans B).symm, ?_⟩
    change (fun x => (A.trans B).symm (C x)) '' _ = _
    rw [← image_image (A.trans B).symm C, hC, ← hBA]
    exact (A.trans B).toEquiv.symm_image_image _
end Poincare.Manifold.kG.Plane
end
section
open Set Geometry
namespace Set
theorem abyj
    {X : Type*} [Qc X] {R L : Set X}
    (hR : IsClosed R) (hBL : frontier R ⊆ L)
    (hconn : IsConnected (((Subtype.val : R → X) ⁻¹' L)ᶜ)) :
    IsConnected (interior R \ L) := by
  have himage : (Subtype.val : R → X) '' (((Subtype.val : R → X) ⁻¹' L)ᶜ) =
      R \ L := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro x ⟨hxR, hxL⟩
      exact ⟨⟨x, hxR⟩, hxL, rfl⟩
  have hconnected : IsConnected (R \ L) := by
    rw [← himage]
    exact hconn.image Subtype.val continuous_subtype_val.continuousOn
  have heq : R \ L = interior R \ L := by
    apply Subset.antisymm
    · intro x hx
      refine ⟨?_, hx.2⟩
      by_contra hnot
      have hxB : x ∈ frontier R := by
        rw [hR.frontier_eq]
        exact ⟨hx.1, hnot⟩
      exact hx.2 (hBL hxB)
    · exact fun _ hx => ⟨interior_subset hx.1, hx.2⟩
  exact heq ▸ hconnected
end Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abxi
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {R L P : Set X}
    (hL : j3 e L) (hR : IsClosed R) (hP : IsClosed P)
    (hPR : P ⊆ R) (hBP : frontier R ⊆ P)
    (aHb : (Subtype.val : R → X) ⁻¹' P ⊆
      interior ((Subtype.val : R → X) ⁻¹' L))
    (hconn : IsConnected (((Subtype.val : R → X) ⁻¹' L)ᶜ))
    {a b : X} (ha : a ∈ frontier L) (haR : a ∈ interior R)
    (hb : b ∈ frontier L) (hbR : b ∈ interior R) (hab : a ≠ b) :
    ∃ q : ℝ → X, e5 e q (Icc (0 : ℝ) 1) ∧
      InjOn q (Icc (0 : ℝ) 1) ∧ q 0 = a ∧ q 1 = b ∧
      MapsTo q (Icc (0 : ℝ) 1) (interior R \ P) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ L ↔ t = 0 ∨ t = 1 := by
  have hPL : P ⊆ L := by
    intro x hx
    have hrel : (⟨x, hPR hx⟩ : R) ∈
        interior ((Subtype.val : R → X) ⁻¹' L) := aHb hx
    have hmem : (⟨x, hPR hx⟩ : R) ∈ (Subtype.val : R → X) ⁻¹' L :=
      interior_subset hrel
    exact hmem
  have kO {x : X} (hx : x ∈ frontier L) (hxR : x ∈ interior R) : x ∉ P := by
    intro hxP
    have hrel : (⟨x, hPR hxP⟩ : R) ∈
        interior ((Subtype.val : R → X) ⁻¹' L) := aHb hxP
    exact hx.2 ((iQp
      (⟨x, hPR hxP⟩ : R) hxR).mp hrel)
  have hW : IsOpen (interior R \ P) := isOpen_interior.sdiff hP
  have exO : IsConnected ((interior R \ P) \ L) := by
    have heq : (interior R \ P) \ L = interior R \ L := by
      ext x
      constructor
      · exact fun hx => ⟨hx.1.1, hx.2⟩
      · exact fun hx => ⟨⟨hx.1, fun hxP => hx.2 (hPL hxP)⟩, hx.2⟩
    rw [heq]
    exact abyj hR (hBP.trans hPL) hconn
  exact hL.abyk hW exO ha ⟨haR, kO ha haR⟩
    hb ⟨hbR, kO hb hbR⟩ hab
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qa E] [Qe ℝ E] [Qh E]
  (T : azB E)
open Classical in
theorem kmc {s : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hsB : s ∉ (T.marked 1).faces) :
    let : Fintype T.ambient.faces := T.finite.fintype
    (T.ambient.m6 s).space ∩ (T.marked 1).space = ∅ := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
  change (T.ambient.m6 s).space ∩ (T.marked 1).space = ∅
  rw [T.ambient.aQO
    (T.marked 1) (T.arG 1) s]
  exact (T.marked 1).bh1
    ((T.marked 2).nonempty_of_mem_faces hs) hsB
open Classical in
theorem m1u {s : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hsB : s ∉ (T.marked 1).faces) :
    let : Fintype T.ambient.faces := T.finite.fintype
    (T.ambient.m6 s).space ⊆ (T.marked 0).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  change (T.ambient.m6 s).space ⊆ (T.marked 0).space
  let N := T.ambient.m6 s
  let c := s.centroid ℝ id
  obtain ⟨p0, hp0⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let p : (T.marked 2).vertices := ⟨p0, (T.marked 2).ala hs hp0⟩
  have hps : (p : E) ∈ s := hp0
  have hNS := T.kmp p hps
  rcases T.duS p with lU | kF
  · exact hNS.trans lU.1
  · let a : E → ℝ := fun x => (T.chart p x).1.1
    have ha : ContinuousOn a N.space :=
      (((T.bBx p).continuousOn (bnr T.finite p)).fst.fst).mono hNS
    have hcN : c ∈ N.space := N.vertices_subset_space
      (T.ambient.blJ (T.arG 2 hs))
    have ab8 : N.jZ c = N :=
      T.ambient.bpt (T.arG 2 hs)
    have hcv : StarConvex ℝ c N.space := by
      have h := N.gWB {c} (p := c) (by
        simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff])
      simpa only [bUL, ab8] using h
    have hconn := (hcv.isPathConnected hcN).isConnected.isPreconnected
    have hzero : ∀ x ∈ N.space, a x ≠ 0 := by
      intro x hx he
      exact (T.kmc hs hsB).subset
        ⟨hx, (kF.2 x (hNS hx)).mpr he⟩
    have hcS : c ∈ (T.marked 2).space := (T.marked 2).convexHull_subset_space hs
      (s.centroid_mem_convexHull ((T.marked 2).nonempty_of_mem_faces hs))
    have hcpos : 0 ≤ a c := (kF.1 c (hNS hcN)).mp (T.eD1 hcS)
    intro x hx
    apply (kF.1 x (hNS hx)).mpr
    by_contra hn
    have hxneg : a x < 0 := lt_of_not_ge hn
    obtain ⟨z, hz, haz⟩ := hconn.intermediate_value hx hcN ha ⟨hxneg.le, hcpos⟩
    exact hzero z hz haz
open Classical in
theorem rey {s : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hsB : s ∉ (T.marked 1).faces) :
    let : Fintype T.ambient.faces := T.finite.fintype
    T.ad3 s = (T.ambient.m6 s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  exact inter_eq_left.mpr (T.m1u hs hsB)
open Classical in
theorem rez {s : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hsB : s ∉ (T.marked 1).faces) :
    let : Fintype T.ambient.faces := T.finite.fintype
    T.ak6 s =
      ((T.ambient.m6 s).link (s.centroid ℝ id)).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.ambient.m6 s
  have ace : (N.link (s.centroid ℝ id)).space ⊆ N.space :=
    zV (fun _ ht => ht.1)
  change ((N.link (s.centroid ℝ id)).space ∩ (T.marked 0).space) ∪
    (N.space ∩ (T.marked 1).space) = _
  rw [inter_eq_left.mpr (ace.trans (T.m1u hs hsB)),
    T.kmc hs hsB, union_empty]
end Geometry.SimplicialComplex.azB
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem j3.abyG
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {L : Set X} (he : j3 e L)
    {q : ℝ → X} (hq : e5 e q I) (hqi : InjOn q I)
    (hzero : q 0 ∈ frontier L) (hone : q 1 ∈ frontier L)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, q t ∉ L)
    {W : Set X} (hW : IsOpen W) (hqW : MapsTo q I W)
    (U : Fin 2 → Set X) (hU : ∀ i, IsOpen (U i))
    (hU0 : q 0 ∈ U 0) (hU1 : q 1 ∈ U 1) (x : X) :
    ∃ G : Qb X V3,
      x ∈ G.source ∧ (∀ i, (e i).symm.trans G ∈ jz V3) ∧
      (G.source ⊆ (q '' I)ᶜ ∨
        (G.source ⊆ W ∧
          ((G.source ⊆ Lᶜ ∧ ∃ v : V3, v ≠ 0 ∧
            ∀ y ∈ G.source, y ∈ q '' I ↔ ∃ r : ℝ, G y = r • v) ∨
          ∃ (i : Fin 2) (A : V3 →L[ℝ] ℝ) (v : V3),
            G.source ⊆ U i ∧ A v = 1 ∧
            (∀ y ∈ G.source, y ∈ L ↔ 0 ≤ A (G y)) ∧
            (∀ y ∈ G.source, y ∈ frontier L ↔ A (G y) = 0) ∧
            ∀ y ∈ G.source,
              y ∈ q '' I ↔ ∃ r : ℝ, r ≤ 0 ∧ G y = r • v))) := by
  classical
  by_cases cVE : x ∈ q '' I
  · obtain ⟨t, ht, rfl⟩ := cVE
    by_cases ht0 : t = 0
    · subst t
      obtain ⟨G, A, v, hxG, hGW, _, hv, hGe, kF, cW, afn⟩ :=
        he.rfB hq hqi hzero kZ (hW.inter (hU 0))
          ⟨hqW ⟨le_rfl, zero_le_one⟩, hU0⟩
      exact ⟨G, hxG, hGe, Or.inr ⟨fun _ hy => (hGW hy).1,
        Or.inr ⟨0, A, v, fun _ hy => (hGW hy).2, hv, kF, cW, afn⟩⟩⟩
    by_cases ht1 : t = 1
    · subst t
      obtain ⟨G, A, v, hxG, hGW, _, hv, hGe, kF, cW, afn⟩ :=
        he.abyH hq hqi hone kZ (hW.inter (hU 1))
          ⟨hqW ⟨zero_le_one, le_rfl⟩, hU1⟩
      exact ⟨G, hxG, hGe, Or.inr ⟨fun _ hy => (hGW hy).1,
        Or.inr ⟨1, A, v, fun _ hy => (hGW hy).2, hv, kF, cW, afn⟩⟩⟩
    have hti : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    obtain ⟨G, v, hv, hxG, hGW, _, hGe, afn⟩ :=
      OpenPartialHomeomorph.abyI e he.cover he.compatible
        hq hqi hti (hW.sdiff he.closed) ⟨hqW ht, kZ t hti⟩
    exact ⟨G, hxG, hGe, Or.inr ⟨fun _ hy => (hGW hy).1,
      Or.inl ⟨fun _ hy => (hGW hy).2, v, hv, afn⟩⟩⟩
  · have hclosed : IsClosed (q '' I) :=
      (isCompact_Icc.image_of_continuousOn hq.continuousOn).isClosed
    obtain ⟨i, hxi⟩ := he.cover x
    let G := (e i).restrOpen (q '' I)ᶜ hclosed.isOpen_compl
    refine ⟨G, ⟨hxi, cVE⟩, ?_, Or.inl (fun _ hy => hy.2)⟩
    intro j
    exact (e j).blG (e i)
      (he.compatible j i) hclosed.isOpen_compl
end PoincareMT.aY
end
section
open Set Topology
namespace Geometry
variable {X Y E ι : Type*} [Qc X] [Qc Y]
  [Qa E] [Qe ℝ E] [FiniteDimensional ℝ E]
theorem abDk
    (e : ι → OpenPartialHomeomorph X E)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (U : Set X) (f : C(Y, U))
    (L : C(Y, (dJM e hcover lV U).TotalSpace))
    (hL : ∀ y, (dJM e hcover lV U).proj (L y) = f y) :
    let Z := dJM e hcover lV U
    let V : ι → Set Y := fun i => {y | (f y : X) ∈ (e i).source}
    (∀ i, IsOpen (V i)) ∧
      ∃ label : ∀ i, LocallyConstant (V i) buv,
        (∀ i y, label i y = ((Z.localTriv i) (L y)).2) ∧
        ∀ i j y (hi : y ∈ V i) (hj : y ∈ V j),
          (label j ⟨y, hj⟩).val =
            a8o e lV i j ⟨f y, hi, hj⟩ *
              (label i ⟨y, hi⟩).val := by
  let Z := dJM e hcover lV U
  let V : ι → Set Y := fun i => {y | (f y : X) ∈ (e i).source}
  have hV (i : ι) : IsOpen (V i) :=
    (e i).open_source.preimage (continuous_subtype_val.comp f.continuous)
  have hsource (i : ι) (y : Y) (hy : y ∈ V i) : L y ∈ (Z.localTriv i).source := by
    change (Z.proj (L y) : X) ∈ (e i).source
    rw [hL y]
    exact hy
  have afe (i : ι) :
      Continuous (fun y : V i => ((Z.localTriv i) (L y)).2) :=
    ((Z.localTriv i).continuousOn.comp_continuous
      (L.continuous.comp continuous_subtype_val) (fun y => hsource i y y.property)).snd
  let label (i : ι) : LocallyConstant (V i) buv :=
    ⟨fun y => ((Z.localTriv i) (L y)).2,
      (IsLocallyConstant.iff_continuous _).mpr (afe i)⟩
  refine ⟨hV, label, (fun _ _ => rfl), ?_⟩
  intro i j y hi hj
  have hpair : (f y, ((Z.localTriv i) (L y)).2) = (Z.localTriv i) (L y) := by
    apply Prod.ext
    · change f y = Z.proj (L y)
      exact (hL y).symm
    · rfl
  have yQ : (Z.localTriv i).toOpenPartialHomeomorph.symm
      (f y, ((Z.localTriv i) (L y)).2) = L y := by
    rw [hpair]
    exact (Z.localTriv i).toOpenPartialHomeomorph.left_inv (hsource i y hi)
  have apo := abDV e hcover lV U i j
    (f y) hi hj (((Z.localTriv i) (L y)).2)
  dsimp only at apo
  rw [yQ] at apo
  exact apo.2
end Geometry
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abDJ
    {Y X : Type*} [Qc Y] [Qc X]
    {R C F : Set X}
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C)
    (f : C(Y, (R \ C : Set X))) (hf : ∀ y, (f y : X) ∈ F)
    (a : Y) (gamma : FundamentalGroup Y a) :
    FundamentalGroup.map f a gamma = 1 := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective gamma
  have hp := m1N
    hloops (f a) (p.map f.continuous) (fun t => hf (p t))
  rw [FundamentalGroup.map_apply, ← Path.Homotopic.Quotient.mk_map]
  exact Path.Homotopic.Quotient.eq.mpr hp
theorem abDj
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] [TopologicalSpace X]
    (e : ι → OpenPartialHomeomorph X V3)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (A : SimplicialComplex ℝ E) (hA : A.faces.Finite)
    (c : A.lJ.pZ.ConnectedComponent)
    {R C F T : Set X} (HC : (A.abX c).space ≃ₜ T)
    (hTF : T ⊆ F) (hFU : F ⊆ R \ C)
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) :
    let J := A.abX c
    let Z := dJM e hcover lV (R \ C)
    let f : C(J.space, (R \ C : Set X)) :=
      ⟨fun z => ⟨HC z, hFU (hTF (HC z).property)⟩,
        (continuous_subtype_val.comp HC.continuous).subtype_mk _⟩
    PathConnectedSpace J.space ∧ LocallyPathConnectedSpace J.space ∧
      PathConnectedSpace T ∧ LocallyPathConnectedSpace T ∧
      (∀ a gamma, FundamentalGroup.map f a gamma = 1) ∧
      ∃ (a0 : J.space) (L : C(J.space, Z.TotalSpace)),
        L a0 = (⟨f a0, (⟨1, one_ne_zero⟩ : buv)⟩ : Z.TotalSpace) ∧
        (∀ z, Z.proj (L z) = f z) ∧
        ∃ sigma : C(T, Z.TotalSpace),
          (∀ y, sigma y = L (HC.symm y)) ∧
          ∀ y, Z.proj (sigma y) = ⟨y, hFU (hTF y.property)⟩ := by
  classical
  let J := A.abX c
  let Z := dJM e hcover lV (R \ C)
  let f : C(J.space, (R \ C : Set X)) :=
    ⟨fun z => ⟨HC z, hFU (hTF (HC z).property)⟩,
      (continuous_subtype_val.comp HC.continuous).subtype_mk _⟩
  have hJ : J.faces.Finite := hA.subset (A.aqj c)
  let : PathConnectedSpace J.space :=
    isPathConnected_iff_pathConnectedSpace.mp (A.bD4 c)
  let : LocallyPathConnectedSpace J.space := J.locallyPathConnectedSpace_of_finite hJ
  have m3e : PathConnectedSpace T := HC.surjective.pathConnectedSpace HC.continuous
  have m3f : LocallyPathConnectedSpace T :=
    HC.symm.isOpenEmbedding.locallyPathConnectedSpace
  have fxk (a : J.space) (gamma : FundamentalGroup J.space a) :
      FundamentalGroup.map f a gamma = 1 :=
    abDJ hloops f
      (fun z => hTF (HC z).property) a gamma
  let a0 : J.space := Classical.arbitrary _
  let e0 : Z.TotalSpace := ⟨f a0, (⟨1, one_ne_zero⟩ : buv)⟩
  have hcov : IsCoveringMap Z.proj :=
    (abDK e hcover lV (R \ C)).1
  have he : Z.proj e0 = f a0 := rfl
  have hrange : (FundamentalGroup.map f a0).range ≤
      (FundamentalGroup.mapOfEq (x := e0) ⟨Z.proj, hcov.continuous⟩ he).range := by
    rintro z ⟨gamma, rfl⟩
    rw [fxk]
    exact ⟨1, map_one _⟩
  obtain ⟨L, ⟨iX2, hL⟩, _hunique⟩ :=
    hcov.existsUnique_continuousMap_lifts_of_range_le he hrange
  let sigma : C(T, Z.TotalSpace) := ⟨L ∘ HC.symm, L.continuous.comp HC.symm.continuous⟩
  refine ⟨inferInstance, inferInstance, m3e, m3f, fxk,
    a0, L, iX2, (fun z => congrFun hL z), sigma, (fun _ => rfl), ?_⟩
  intro y
  have h := congrFun hL (HC.symm y)
  have hbase : (Z.proj (L (HC.symm y)) : X) = (HC (HC.symm y) : X) :=
    congrArg (fun z : (R \ C : Set X) => (z : X)) h
  have hHC : (HC (HC.symm y) : X) = (y : X) :=
    congrArg (fun z : T => (z : X)) (HC.apply_symm_apply y)
  apply Subtype.ext
  exact hbase.trans hHC
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem rgN (A : E ≃ᴬ[ℝ] E)
    (hA : A.toHomeomorph.toOpenPartialHomeomorph ∈ jz E)
    (x : A.toHomeomorph.toOpenPartialHomeomorph.source) :
    aIV A.toHomeomorph.toOpenPartialHomeomorph hA x =
      SignType.sign (LinearMap.det A.toContinuousAffineMap.toAffineMap.linear) := by
  obtain ⟨B, K, hK, hxK, hKs, hf, t, ht, htc, hxt, _⟩ :=
    eDZ A.toHomeomorph.toOpenPartialHomeomorph hA x.property
  exact e3O _ _ _
    ⟨K, hK, hxK, hKs, hf, t, ht, htc, hxt, fun _ _ => rfl⟩
theorem rgO
    (h : Qb E E) (hh : h ∈ jz E)
    (ell m : E →ᴬ[ℝ] ℝ) (n n' : E) (B : E →ᴬ[ℝ] E)
    (hn : ell.contLinear n = 1) (hn' : m.contLinear n' = 1)
    (hB : ∀ y, ell y = 0 → m (B y) = 0)
    (hi : InjOn B {y | ell y = 0})
    (kH : ∀ y ∈ h.source, 0 ≤ m (h y) ↔ 0 ≤ ell y)
    (hagree : ∀ y ∈ h.source, ell y = 0 → h y = B y)
    (x : h.source) (hx : ell x = 0) :
    aIV h hh x =
      SignType.sign (LinearMap.det (du2 ell n n' B).toAffineMap.linear) := by
  obtain ⟨A, oA, ju, adH⟩ :=
    abB8 ell m n n' B hn hn' hB hi
  have hA : A.toHomeomorph.toOpenPartialHomeomorph ∈ jz E :=
    ⟨adV A.toContinuousAffineMap isOpen_univ,
      adV A.symm.toContinuousAffineMap isOpen_univ⟩
  have heq := abBX h
    A.toHomeomorph.toOpenPartialHomeomorph hh hA ell m n hn kH
    (fun y _ => by change 0 ≤ m (A y) ↔ 0 ≤ ell y; rw [ju])
    (fun y hy he => (hagree y hy.1 he).trans (adH y he).symm)
    x.property (mem_univ _) hx
  have hmaps : A.toContinuousAffineMap = du2 ell n n' B := by
    ext y
    exact oA y
  exact heq.trans ((rgN A hA ⟨x, mem_univ _⟩).trans
    (by rw [hmaps]))
end Geometry
end
section
open PreAbstractSimplicialComplex.afK AbstractSimplicialComplex
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qe ℝ E] [Qh E]
  (K : SimplicialComplex ℝ E) [Fintype K.vertices]
local notation "L" => K.lJ.toPreAbstractSimplicialComplex
noncomputable local instance : Qh K.vertices := Classical.decEq _
open Classical in
theorem abCS
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (abz : ∀ v : K.vertices,
      (K.aaQ {v.val}).lJ.pZ.Preconnected)
    (number : K.vertices ↪ ℕ)
    (p : Triangle L → Fin 3 → K.vertices) (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (aj4 : ∀ t, StrictMono (number ∘ p t))
    (sigma : Triangle L → ZMod 2)
    (hcancel : ∀ t u : Triangle L, t ≠ u → ∀ s : Edge L,
      s.val ⊆ t.val → s.val ⊆ u.val →
      (sigma t + aqM number t.val s.val) +
        (sigma u + aqM number u.val s.val) = 1)
    (k9 : ∀ e : Edge L, (azV L e).card = 2)
    (d f : br4 L)
    (hstart : cdi L p hp himage sigma d = cdi L p hp himage sigma f) :
    (cxd L p hp himage sigma * bKq L k9).SameCycle d f := by
  let rho := cxd L p hp himage sigma * bKq L k9
  let v := cdi L p hp himage sigma d
  let P (t : Triangle L) : Prop := ∃ a : br4 L,
    a.2.val = t ∧ cdi L p hp himage sigma a = v ∧ rho.SameCycle d a
  have hstep (e : Edge L) (he : v ∈ e.val) (t u : Triangle L)
      (het : e.val ⊆ t.val) (heu : e.val ⊆ u.val) (ht : P t) : P u := by
    obtain ⟨a, ha, hav, hda⟩ := ht
    obtain ⟨b, hb, hbv⟩ := rhf L p hp himage sigma u v (heu he)
    refine ⟨b, hb, hbv, hda.trans ?_⟩
    apply abCT L number p hp himage aj4 sigma hcancel
      k9 a b e v he
    · rwa [ha]
    · rwa [hb]
    · exact hav
    · exact hbv
  let a : Triangle K.toPreAbstractSimplicialComplex → Prop :=
    fun t => P ((K.aFD 3).symm t)
  have hnext (w : (K.aaQ {v.val}).vertices)
      (u z : Triangle K.toPreAbstractSimplicialComplex)
      (hwu : insert w.val {v.val} ⊆ u.val)
      (hwz : insert w.val {v.val} ⊆ z.val) : a u = a z := by
    have cEo : insert w.val {v.val} ∈ K.faces := by
      simpa only [Finset.union_singleton] using w.property.2.2
    have dgL : (insert w.val {v.val} : Finset E).card = 2 := by
      rw [Finset.card_insert_of_notMem
        (K.cwm {v.val} w.property).2, Finset.card_singleton]
    let e : Edge K.toPreAbstractSimplicialComplex := ⟨insert w.val {v.val}, cEo, dgL⟩
    let e' : Edge L := (K.aFD 2).symm e
    have hv : v ∈ e'.val := by
      apply (Finset.mem_map' (Function.Embedding.subtype _)).mp
      change v.val ∈ e'.val.map (Function.Embedding.subtype _)
      rw [show e'.val.map (Function.Embedding.subtype _) = e.val from K.bQX 2 e]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have heu : e'.val ⊆ ((K.aFD 3).symm u).val := by
      apply Finset.map_subset_map.mp
      change e'.val.map (Function.Embedding.subtype _) ⊆
        ((K.aFD 3).symm u).val.map (Function.Embedding.subtype _)
      dsimp only [e']
      rw [K.bQX, K.bQX]
      exact hwu
    have hez : e'.val ⊆ ((K.aFD 3).symm z).val := by
      apply Finset.map_subset_map.mp
      change e'.val.map (Function.Embedding.subtype _) ⊆
        ((K.aFD 3).symm z).val.map (Function.Embedding.subtype _)
      dsimp only [e']
      rw [K.bQX, K.bQX]
      exact hwz
    exact propext ⟨hstep e' hv _ _ heu hez, hstep e' hv _ _ hez heu⟩
  have hvd : v ∈ d.2.val.val := rhg L p hp himage sigma d
  have hvf : v ∈ f.2.val.val := by
    dsimp only [v]
    rw [hstart]
    exact rhg L p hp himage sigma f
  have hqd : {v.val} ⊆ (K.aFD 3 d.2.val).val := by
    apply Finset.singleton_subset_iff.mpr
    exact Finset.mem_map.mpr ⟨v, hvd, rfl⟩
  have hqf : {v.val} ⊆ (K.aFD 3 f.2.val).val := by
    apply Finset.singleton_subset_iff.mpr
    exact Finset.mem_map.mpr ⟨v, hvf, rfl⟩
  have h := K.mW9 a hpure (s := {v.val})
    (by simp) (by convert! abz v) hnext
    (K.aFD 3 d.2.val) (K.aFD 3 f.2.val) hqd hqf
  have hP : P d.2.val = P f.2.val := by
    simpa only [a, Equiv.symm_apply_apply] using h
  have hdP : P d.2.val := ⟨d, rfl, rfl, Equiv.Perm.SameCycle.rfl⟩
  obtain ⟨b, hb, hbv, hdb⟩ := hP ▸ hdP
  have hbf : b = f := gWO L p hp himage sigma b f hb
    (hbv.trans hstart)
  exact hbf ▸ hdb
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe v w z a
open Set Metric Topology Geometry
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem q4N : Qq afx.source := by
  let : Qq unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  let : Qq Q2 :=
    f9b.pathConnectedSpace acZ.continuous
  exact afx.cylinder.surjective.pathConnectedSpace
    afx.cylinder.continuous
variable {E : Type v} {M : Type w} {ι : Type z}
  [Qa E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qc M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ (V1 × V2)}
  {f : (V1 × V2) → M} {r : M → ℝ} {C : Set M}
theorem abal
    (s : Stage e S f r C) (hS : S.faces.Finite)
    (hsource : S.space = afx.source)
    (v0 : S.space) (hr : Qo r)
    (aYp : ∀ i, k7 (r ∘ (e i).symm) (e i).target)
    {Y : Type a} [Qc Y] [T2Space Y] [ConnectedSpace Y]
    {p : Y → s.Carrier} (hp : IsCoveringMap p)
    (htwo : ∀ x, (p ⁻¹' {x}).ncard = 2)
    (negative : C(Q2, Y))
    (abH : ∀ u : Q2,
      p (negative u) = s.af8 (afx.endpoint false, u)) :
    ∃ t : Stage e S f r C, Nonempty (Step s t) := by
  let : Qq afx.source := q4N
  let : Qq S.space :=
    (Homeomorph.setCongr hsource).symm.surjective.pathConnectedSpace
      (Homeomorph.setCongr hsource).symm.continuous
  obtain ⟨top, b, hb, hT2, hconn, hcover, iJS⟩ := hp.q0J htwo
  let : Qc (s.Carrier × Fin 2) := top
  let : T2Space (s.Carrier × Fin 2) := hT2
  let : ConnectedSpace (s.Carrier × Fin 2) := hconn
  let p' : s.Carrier × Fin 2 → s.Carrier := Prod.fst
  let P : C(s.Carrier × Fin 2, s.Carrier) := ⟨p', hcover.continuous⟩
  let Q : C(s.Carrier × Fin 2, M) := s.projection.comp P
  obtain ⟨c, dDR, mPk, _, bW4, azf, a6y, iQY⟩ :=
    hcover.isLocalHomeomorph.iQZ
      s.charts s.cover s.compatible
  let := ChartedSpace.cwj c dDR
  let : Qf (s.Carrier × Fin 2) :=
    ChartedSpace.locallyCompactSpace E (s.Carrier × Fin 2)
  let q4O : C(Q2, s.Carrier × Fin 2) :=
    ⟨fun u ↦ b.symm (negative u), b.symm.continuous.comp negative.continuous⟩
  have mTu (u : Q2) :
      p' (q4O u) = s.af8 (afx.endpoint false, u) := by
    have h := hb (b.symm (negative u))
    rw [b.apply_symm_apply] at h
    exact h.symm.trans (abH u)
  obtain ⟨g, hg, hpg, _⟩ := afx.abaj hcover c
    (fun i x ↦ (mPk i x).mpr)
    (fun k x _ ↦ congrFun (azf k) x) (hsource ▸ s.dYG) q4O mTu
  have hg : e5 c g S.space := hsource.symm ▸ hg
  have hpg : EqOn (p' ∘ g) s.af8 S.space := hsource.symm ▸ hpg
  have mPl : ∀ k, k7 ((r ∘ Q) ∘ (c k).symm) (c k).target := by
    intro k
    apply ((s.mPm aYp k.1).mono (c k).open_target (bW4 k)).congr
    intro y hy
    exact congrArg (r ∘ s.projection) (a6y k hy).symm
  obtain ⟨z, _, _, _, _, _, _, _, oW⟩ :=
    OpenPartialHomeomorph.mPn c iQY dDR
      S hS hg isOpen_univ (fun _ _ ↦ mem_univ _) (hr.comp Q.continuous) mPl
  obtain ⟨_, hO, hAO, _, _, a, H, ha, hpos, hzero, _⟩ :=
    oW (1 / 2) (by norm_num) (by norm_num)
  let O : Set (s.Carrier × Fin 2) := {x | (1 : ℝ) / 2 < z x}
  have hA : IsPathConnected (g '' S.space) := by
    simpa only [range_domRestrict] using isPathConnected_range hg.continuousOn.domRestrict
  have abf : Qq O := by
    apply H.toHomotopy.mPo
    rw [ha]
    exact hA.preimage_coe hAO
  let : Qf O := hO.locallyCompactSpace
  let : Qq O := abf
  obtain ⟨d, g', ch3, c5a, bQl, aSG, bzI, hg', hgf, himage⟩ :=
    hg.mPp dDR iQY S hS v0 hO
      (fun x hx ↦ hAO (mem_image_of_mem g hx))
  let j : C(O, s.Carrier × Fin 2) := ⟨Subtype.val, continuous_subtype_val⟩
  let q : C(O, M) := Q.comp j
  have hinv (k) : EqOn ((P ∘ j) ∘ (d k).symm)
      (s.charts k.1.1).symm (d k).target := by
    intro y hy
    exact (congrArg p' (bzI k hy)).trans (a6y k.1 (bQl k hy))
  have htarget (k) : (d k).target ⊆ (s.charts k.1.1).target :=
    (bQl k).trans (bW4 k.1)
  let H' : (ContinuousMap.id O).HomotopyRel a (g' '' S.space) :=
    { H.toHomotopy with prop' := fun t _ hx ↦ H.eq_fst t (himage.subset hx) }
  let t : Stage e S f r C :=
    { Carrier := O
      Index := (s.Index × (s.Carrier × Fin 2)) × O
      charts := d
      cover := ch3
      compatible := c5a
      projection := q
      e2f := s.e2f.comp
        (hcover.isLocalHomeomorph.comp hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      e2g := fun x ↦ s.e2g (p' x)
      bbv := fun k ↦ s.bbv k.1.1
      cC9 := fun k ↦ (htarget k).trans (s.cC9 k.1.1)
      ci8 := by
        intro k
        rw [aSG k, azf k.1, s.ci8 k.1.1]
        rfl
      ctO := by
        intro k y hy
        exact (congrArg s.projection (hinv k hy)).trans
          (s.ctO k.1.1 (htarget k hy))
      af8 := g'
      dYG := hg'
      source_eq := fun x hx ↦
        (congrArg s.projection ((congrArg p' (hgf hx)).trans (hpg hx))).trans
          (s.source_eq x hx)
      endpoint := a
      deformation := H'
      ci6 := ha.trans himage.symm
      mPq := hpos
      mPr := hzero }
  refine ⟨t, ⟨{
    Cover := s.Carrier × Fin 2
    projection := P
    covering := hcover
    two := iJS
    inclusion := j
    cTR := hO.isOpenEmbedding_subtypeVal
    source_eq := fun _ hx ↦ (congrArg p' (hgf hx)).trans (hpg hx)
    bKi := fun _ ↦ rfl
    bbv := fun k ↦ k.1.1
    cC9 := htarget
    ci8 := ?_
    ctO := hinv }⟩⟩
  intro k
  rw [aSG k, azf k.1]
  rfl
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Topology Geometry
namespace Geometry.aaU
variable {U E M ι : Type*}
  [Qa U] [Qe ℝ U]
  [Qa E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qc M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C}
theorem Step.dt3 (step : Step s t) :
    IsLocalHomeomorph (step.projection ∘ step.inclusion) :=
  step.covering.isLocalHomeomorph.comp step.cTR.isLocalHomeomorph
theorem Step.cc7 (step : Step s t) (y : s.Carrier) :
    ((step.projection ∘ step.inclusion) ⁻¹' {y}).Finite ∧
      ((step.projection ∘ step.inclusion) ⁻¹' {y}).ncard ≤ 2 := by
  have hf : (step.projection ⁻¹' {y}).Finite :=
    finite_of_ncard_pos (by rw [step.two y]; norm_num)
  have h := step.cTR.injective.mOm hf
  exact ⟨h.1, h.2.trans_eq (step.two y)⟩
theorem Step.e2l (step : Step s t)
    (B : Qb t.Carrier s.Carrier)
    (hB : EqOn B (step.projection ∘ step.inclusion) B.source)
    (k : t.Index) (l : s.Index) :
    (t.charts k).symm.trans (B.trans (s.charts l)) ∈ jz E := by
  let T := (t.charts k).symm.trans (B.trans (s.charts l))
  let A := (s.charts (step.bbv k)).symm.trans (s.charts l)
  have heq : EqOn T A T.source := by
    intro z hz
    change s.charts l (B ((t.charts k).symm z)) =
      s.charts l ((s.charts (step.bbv k)).symm z)
    exact congrArg (s.charts l)
      ((hB hz.2.1).trans (step.ctO k hz.1))
  have hsub : T.source ⊆ A.source := by
    intro z hz
    refine ⟨step.cC9 k hz.1, ?_⟩
    have hi : B ((t.charts k).symm z) =
        (s.charts (step.bbv k)).symm z :=
      (hB hz.2.1).trans (step.ctO k hz.1)
    change (s.charts (step.bbv k)).symm z ∈ (s.charts l).source
    rw [← hi]
    exact hz.2.2
  apply (amL T).mpr
  exact (((amL A).mp
    (s.compatible (step.bbv k) l)).mono T.open_source hsub).congr heq.symm
theorem Step.c5z (step : Step s t) (R : Set M) :
    t.projection ⁻¹' R =
      (step.projection ∘ step.inclusion) ⁻¹' (s.projection ⁻¹' R) := by
  ext x
  change t.projection x ∈ R ↔ s.projection (step.projection (step.inclusion x)) ∈ R
  rw [step.bKi]
theorem Step.frontier_preimage (step : Step s t) (R : Set M) :
    frontier (t.projection ⁻¹' R) =
      (step.projection ∘ step.inclusion) ⁻¹' frontier (s.projection ⁻¹' R) := by
  rw [t.bNu, s.bNu]
  exact step.c5z (frontier R)
end Geometry.aaU
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
structure dYY (S T : Set P2) where
  x : P2
  y : P2
  a : P2
  b : P2
  outer : Fin 2 → Set P2
  inner : Fin 2 → Set P2
  left : Set P2
  right : Set P2
  disk : Fin 2 → Set P2
  bTI : ∀ j, c8 ℝ (outer j) {x, y}
  eaQ : ∀ j, c8 ℝ (inner j) {a, b}
  duc : c8 ℝ left {x, a}
  dud : c8 ℝ right {y, b}
  xy_ne : x ≠ y
  mSt : a ≠ b
  mSu : x ≠ a
  mSv : y ≠ b
  kiu : outer 0 ∪ outer 1 = frontier T
  kiw : inner 0 ∪ inner 1 = frontier S
  gUh : outer 0 ∩ outer 1 = {x, y}
  q3g : inner 0 ∩ inner 1 = {a, b}
  mSw : ∀ j, Disjoint (outer j) (inner j)
  eg3 : Disjoint left right
  kix : ∀ j, outer j ∩ left = {x}
  kiy : ∀ j, outer j ∩ right = {y}
  kiz : ∀ j, inner j ∩ left = {a}
  kiA : ∀ j, inner j ∩ right = {b}
  cV1 : ∀ j, c8 P2 (disk j)
    ((outer j ∪ inner j) ∪ (left ∪ right))
  cMr : disk 0 ∪ disk 1 = T \ interior S
  ehK : disk 0 ∩ disk 1 = left ∪ right
private theorem q3h {S sq A U W L R : Set P2} {a b : P2}
    (hS : c8 P2 S sq)
    (hA : c8 P2 A (U ∪ ((L ∪ W) ∪ R)))
    (hD : c8 P2 (S ∩ A) (W ∪ (sq ∩ A)))
    (hW : c8 ℝ W {a, b})
    (hu : c8 ℝ (sq ∩ A) {a, b}) (hab : a ≠ b)
    (kZ : (sq ∩ A) \ {a, b} ⊆ A \ (U ∪ ((L ∪ W) ∪ R)))
    (hUS : Disjoint U S) (hLS : L ∩ S = {a}) (hRS : R ∩ S = {b})
    (hWS : W ⊆ S) (hLa : a ∈ L) (hRb : b ∈ R) :
    c8 P2 (A \ interior S) (((U ∪ (sq ∩ A)) ∪ (L ∪ R))) := by
  obtain ⟨V, _, hcover, hinter, hball, _⟩ :=
    hA.dua hD inter_subset_right hW
      (fun z hz ↦ Or.inr (Or.inl (Or.inr hz))) hu hab kZ
  have hVL : V = (U ∪ L) ∪ R := by
    ext z
    constructor
    · intro hz
      rcases hcover.subset (Or.inr hz) with hzU | (hzL | hzW) | hzR
      · exact Or.inl (Or.inl hzU)
      · exact Or.inl (Or.inr hzL)
      · rcases hinter.subset ⟨hzW, hz⟩ with rfl | rfl
        · exact Or.inl (Or.inr hLa)
        · exact Or.inr hRb
      · exact Or.inr hzR
    · intro hz
      have brL : z ∈ U ∪ ((L ∪ W) ∪ R) := by
        rcases hz with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr h)
      rcases hcover.symm.subset brL with hzW | hzV
      · have rP : z ∈ ({a, b} : Set P2) := by
          rcases hz with (h | h) | h
          · exact (disjoint_left.mp hUS h (hWS hzW)).elim
          · exact Or.inl (hLS.subset ⟨h, hWS hzW⟩)
          · exact Or.inr (hRS.subset ⟨h, hWS hzW⟩)
        exact (hinter.symm.subset rP).2
      · exact hzV
  have hset : A \ ((S ∩ A) \ (sq ∩ A)) = A \ interior S := by
    rw [hS.aYn rfl]
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [hset, hVL] at hball
  convert hball using 1
  ext z
  simp only [mem_union, mem_inter_iff]
  tauto
theorem mSx {S T : Set P2}
    (hS : c8 P2 S (frontier S))
    (hT : c8 P2 T (frontier T))
    (hST : S ⊆ interior T) : Nonempty (dYY S T) := by
  obtain ⟨a, b, x, y, L, W, R, ha, hb, hab, hx, hy, hxy, hL, hW, hR,
    hZ, hWS, hWq, hWp, hLS, hRS, hLR, hZS, hZp⟩ :=
    aa7O hS hS.isCompact
      (hS.dIt rfl).nonempty hT.isCompact hST
  have dlJ : S ⊆ T \ frontier T := by
    simpa only [hT.aYn rfl] using hST
  obtain ⟨A, B, U, V, u, v, hA, hB, hAB, mSy, hAU, hBV,
    hU, hV, hUV, gST, hu, hv, huv, mSz, huA, hvB, hSA, hSB, hup, hvp⟩ :=
    q3i hS hT dlJ hW hZ hab hxy ha hb hx hy hWp hZp hWS hZS
  have haS := hS.1 ha
  have hbS := hS.1 hb
  have hxS : x ∉ S := fun h ↦ (dlJ h).2 hx
  have hyS : y ∉ S := fun h ↦ (dlJ h).2 hy
  have hxL : x ∈ L := hL.1 (Or.inl rfl)
  have haL : a ∈ L := hL.1 (Or.inr rfl)
  have hbR : b ∈ R := hR.1 (Or.inl rfl)
  have hyR : y ∈ R := hR.1 (Or.inr rfl)
  have hLa : L ∩ frontier S = {a} := by
    apply Subset.antisymm
    · exact fun z hz ↦ hLS.subset ⟨hz.1, hS.1 hz.2⟩
    · rintro z rfl
      exact ⟨haL, ha⟩
  have hRb : R ∩ frontier S = {b} := by
    apply Subset.antisymm
    · exact fun z hz ↦ hRS.subset ⟨hz.1, hS.1 hz.2⟩
    · rintro z rfl
      exact ⟨hbR, hb⟩
  have hLx : L ∩ frontier T = {x} := by
    apply Subset.antisymm
    · intro z hz
      have he : z ∈ ({x, y} : Set P2) := by
        by_contra hn
        exact (hZp ⟨Or.inl (Or.inl hz.1), hn⟩).2 hz.2
      rcases he with rfl | rfl
      · rfl
      · exact (disjoint_left.mp hLR hz.1 hyR).elim
    · rintro z rfl
      exact ⟨hxL, hx⟩
  have hRy : R ∩ frontier T = {y} := by
    apply Subset.antisymm
    · intro z hz
      have he : z ∈ ({x, y} : Set P2) := by
        by_contra hn
        exact (hZp ⟨Or.inr hz.1, hn⟩).2 hz.2
      rcases he with rfl | rfl
      · exact (disjoint_left.mp hLR hxL hz.1).elim
      · rfl
    · rintro z rfl
      exact ⟨hyR, hy⟩
  have hUS : Disjoint U S := disjoint_left.mpr fun z hz hs ↦
    (dlJ hs).2 (hUV.subset (Or.inl hz))
  have hVS : Disjoint V S := disjoint_left.mpr fun z hz hs ↦
    (dlJ hs).2 (hUV.subset (Or.inr hz))
  have dFm := q3h hS hA (huA ▸ hSA) hW (huA ▸ hu)
    hab (huA ▸ hup) hUS hLS hRS hWS haL hbR
  have hB' : c8 P2 B (V ∪ ((L ∪ W) ∪ R)) := by
    simpa only [union_comm] using hB
  have mSA : (frontier S ∩ B) \ {a, b} ⊆ B \ (V ∪ ((L ∪ W) ∪ R)) := by
    simpa only [hvB, union_comm] using hvp
  have dWT := q3h hS hB' (hvB ▸ hSB) hW (hvB ▸ hv)
    hab mSA hVS hLS hRS hWS haL hbR
  have kH (q r : Set P2) (hq : q ⊆ r) (p : P2) (hp : p ∈ q)
      (C : Set P2) (hC : C ∩ r = {p}) : q ∩ C = {p} := by
    apply Subset.antisymm
    · exact fun z hz ↦ hC.subset ⟨hz.2, hq hz.1⟩
    · rintro z rfl
      exact ⟨hp, (hC.symm.subset rfl).1⟩
  refine ⟨{
    x := x, y := y, a := a, b := b
    outer := ![U, V], inner := ![u, v], left := L, right := R
    disk := ![A \ interior S, B \ interior S]
    bTI := ?_, eaQ := ?_, duc := hL
    dud := by simpa only [pair_comm] using hR
    xy_ne := hxy, mSt := hab
    mSu := fun h ↦ hxS (h ▸ haS), mSv := fun h ↦ hyS (h ▸ hbS)
    kiu := hUV, kiw := huv, gUh := gST, q3g := mSz
    mSw := ?_, eg3 := hLR
    kix := ?_, kiy := ?_, kiz := ?_, kiA := ?_
    cV1 := ?_, cMr := ?_, ehK := ?_ }⟩
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j
    · exact hUS.mono_right (fun z hz ↦ hS.1 (huv.subset (Or.inl hz)))
    · exact hVS.mono_right (fun z hz ↦ hS.1 (huv.subset (Or.inr hz)))
  · intro j; fin_cases j
    · exact kH U _ (subset_union_left.trans hUV.subset) x (hU.1 (Or.inl rfl)) L hLx
    · exact kH V _ (subset_union_right.trans hUV.subset) x (hV.1 (Or.inl rfl)) L hLx
  · intro j; fin_cases j
    · exact kH U _ (subset_union_left.trans hUV.subset) y (hU.1 (Or.inr rfl)) R hRy
    · exact kH V _ (subset_union_right.trans hUV.subset) y (hV.1 (Or.inr rfl)) R hRy
  · intro j; fin_cases j
    · exact kH u _ (subset_union_left.trans huv.subset) a (hu.1 (Or.inl rfl)) L hLa
    · exact kH v _ (subset_union_right.trans huv.subset) a (hv.1 (Or.inl rfl)) L hLa
  · intro j; fin_cases j
    · exact kH u _ (subset_union_left.trans huv.subset) b (hu.1 (Or.inr rfl)) R hRb
    · exact kH v _ (subset_union_right.trans huv.subset) b (hv.1 (Or.inr rfl)) R hRb
  · intro j; fin_cases j
    · change c8 P2 (A \ interior S) ((U ∪ u) ∪ (L ∪ R))
      simpa only [← huA] using dFm
    · change c8 P2 (B \ interior S) ((V ∪ v) ∪ (L ∪ R))
      simpa only [← hvB] using dWT
  · change (A \ interior S) ∪ (B \ interior S) = T \ interior S
    rw [← union_sdiff_distrib, hAB]
  · change (A \ interior S) ∩ (B \ interior S) = L ∪ R
    have hsd : (A \ interior S) ∩ (B \ interior S) = (A ∩ B) \ interior S := by
      ext z
      simp only [mem_inter_iff, mem_sdiff]
      tauto
    rw [hsd, mSy, hS.aYn rfl]
    ext z
    constructor
    · rintro ⟨(hzL | hzW) | hzR, hn⟩
      · exact Or.inl hzL
      · have bZG : z ∈ frontier S := by
          by_contra hno
          exact hn ⟨hWS hzW, hno⟩
        rcases hWq.subset ⟨hzW, bZG⟩ with rfl | rfl
        · exact Or.inl haL
        · exact Or.inr hbR
      · exact Or.inr hzR
    · intro hz
      refine ⟨hz.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr, ?_⟩
      rintro ⟨hzS, hn⟩
      rcases hz with hz | hz
      · have he := hLS.subset ⟨hz, hzS⟩
        exact hn (he ▸ ha)
      · have he := hRS.subset ⟨hz, hzS⟩
        exact hn (he ▸ hb)
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
omit [Qh E] in
theorem mSU
    (A : SimplicialComplex ℝ E) [Fintype A.faces]
    (hbound : ∀ t ∈ A.faces, t.card ≤ 3)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    {s : Finset E} (hs : s ∈ A.faces) (hsc : s.card = 2) :
    ∃ t : Bool → Finset E,
      (∀ j, t j ∈ A.faces ∧ (t j).card = 3 ∧ s ⊆ t j) ∧
      t false ≠ t true ∧
      (∀ u ∈ A.faces, u.card = 3 → s ⊆ u → u = t false ∨ u = t true) ∧
      c8 ℝ (A.m6 s).space
        {(t false).centroid ℝ id, (t true).centroid ℝ id} ∧
      (∀ j, s.centroid ℝ id ≠ (t j).centroid ℝ id) ∧
      (∀ j, c8 ℝ (segment ℝ (s.centroid ℝ id) ((t j).centroid ℝ id))
        {s.centroid ℝ id, (t j).centroid ℝ id}) ∧
      (A.m6 s).space =
        segment ℝ (s.centroid ℝ id) ((t false).centroid ℝ id) ∪
          segment ℝ (s.centroid ℝ id) ((t true).centroid ℝ id) ∧
      segment ℝ (s.centroid ℝ id) ((t false).centroid ℝ id) ∩
        segment ℝ (s.centroid ℝ id) ((t true).centroid ℝ id) = {s.centroid ℝ id} := by
  classical
  obtain ⟨t, u, htu, hset⟩ := Set.ncard_eq_two.mp (k9 s hs hsc)
  have ht : t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t := hset.symm.subset (Or.inl rfl)
  have hu : u ∈ A.faces ∧ u.card = 3 ∧ s ⊆ u := hset.symm.subset (Or.inr rfl)
  have aJ2 (v : Finset E) (hv : v ∈ A.faces) (hsv : s ⊆ v) (hvc : v.card = 3) :
      v = t ∨ v = u := hset.subset ⟨hv, hvc, hsv⟩
  obtain ⟨hI, hm⟩ := A.dgQ
    (n := 2) hbound hs ht.1 hu.1 hsc ht.2.1 hu.2.1 ht.2.2 hu.2.2 htu aJ2
  have aDQ := A.mSV hs ht.1 hu.1 ht.2.2 hu.2.2 htu hI hm
  let coface : Bool → Finset E := fun j => if j then u else t
  have hne (j : Bool) : s.centroid ℝ id ≠ (coface j).centroid ℝ id := by
    cases j
    · exact fun h => hm.2 (Or.inl h)
    · exact fun h => hm.2 (Or.inr h)
  refine ⟨coface, ?_, htu, ?_, hI, hne, ?_, aDQ⟩
  · intro j
    cases j
    · exact ht
    · exact hu
  · intro v hv hvc hsv
    exact aJ2 v hv hsv hvc
  · intro j
    have h := bNe (show (0 : ℝ) < 1 from zero_lt_one)
      (ContinuousAffineMap.lineMap (s.centroid ℝ id) ((coface j).centroid ℝ id))
      (AffineMap.lineMap_injective ℝ (hne j)).injOn
    simpa only [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, ← segment_eq_image_lineMap] using h
omit [FiniteDimensional ℝ E] in
theorem q3y
    (A L : SimplicialComplex ℝ E) [Fintype A.faces]
    (kL : ∀ t ∈ A.faces, (∀ v ∈ t, v ∈ L.vertices) → t ∈ L.faces)
    (aIs : ∀ t ∈ L.faces, t.card ≤ 2)
    {s t : Finset E} (hs : s ∈ L.faces) (ht : t ∈ L.faces)
    (hsc : s.card = 2) (htc : t.card = 2) (hst : s ≠ t) :
    Disjoint (A.m6 s).space (A.m6 t).space := by
  classical
  have hnot : s ∪ t ∉ A.faces := by
    intro n8
    have iSj := kL (s ∪ t) n8 (by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · exact L.ala hs h
      · exact L.ala ht h)
    have hsize := aIs (s ∪ t) iSj
    have hsu : s = s ∪ t := Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (by simpa only [hsc] using hsize)
    have hts : t ⊆ s := hsu.symm ▸ Finset.subset_union_right
    exact hst (Finset.eq_of_subset_of_card_le hts (by omega)).symm
  rw [Set.disjoint_iff_inter_eq_empty, A.bYL]
  exact A.bh1
    (Finset.card_pos.mp (by
      have := Finset.card_le_card (show s ⊆ s ∪ t from Finset.subset_union_left)
      omega)) hnot
omit [FiniteDimensional ℝ E] in
theorem aa8s
    (A : SimplicialComplex ℝ E) [Fintype A.faces]
    {s : Finset E} (hs : s ∈ A.faces) (hsc : s.card = 2)
    {p : E} (hp : p ∈ s) :
    (A.m6 s).space ⊆ (A.aaB.link p).space := by
  classical
  obtain ⟨q, hqp, hs'⟩ := Finset.card_eq_two.mp hsc
  rcases hs' with ⟨hqp', rfl⟩
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact fun x hx => (A.fuC
      (A.ala hs (Finset.mem_insert_self _ _))
      (A.ala hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      hqp' hx).1
  · have a5m := Finset.mem_singleton.mp hp
    subst p
    exact fun x hx => (A.fuC
      (A.ala hs (Finset.mem_insert_self _ _))
      (A.ala hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      hqp' hx).2
end PoincareMT.aY.dO
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
noncomputable def resolutionMap (b : ℝ) (a9D positive : Bool) : P2 → C3 :=
  if a9D then alternate b positive else strip b positive
def bKc : Set P2 :=
  ({0, 1} ×ˢ Icc (-1 : ℝ) 1) ∪ (Icc (0 : ℝ) 1 ×ˢ {-1, 1})
def arm (u : ℝ) : Set P2 := Icc (0 : ℝ) 1 ×ˢ {u}
theorem cVw (u : ℝ) :
    c8 ℝ (arm u) {(0, u), (1, u)} ∧
      ∃ p : I01 ≃ₜ arm u, p.f8 ∧ ∀ t : I01, (p t : P2) = ((t : ℝ), u) := by
  let A : ℝ →ᴬ[ℝ] P2 :=
    (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ u)
  have hinj : InjOn A I01 := by
    intro x _ y _ h
    exact congrArg Prod.fst h
  have himage : A '' I01 = arm u := by
    change (fun x : ℝ => (x, u)) '' I01 = I01 ×ˢ {u}
    exact (prod_singleton (s := I01) (b := u)).symm
  have hball : c8 ℝ (arm u) {(0, u), (1, u)} := by
    have h := bNe zero_lt_one A hinj
    rw [himage] at h
    exact h
  have hI := aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hI
  have hA : fF A I01 :=
    ⟨K, hK, hKs, K.wY A⟩
  have u7 := hA.akI hinj
  rw [himage] at u7
  obtain ⟨p, hp, anH⟩ := u7
  exact ⟨hball, p, hp, anH⟩
end PoincareMT.aY.dO.aef
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "TE" => segment ℝ ((0, 1) : P2) (0, 0)
theorem e2s
    {E0 E1 : Type*} [Qc E0] [Qc E1]
    {S0 W0 : Set E0} {S1 W1 : Set E1}
    (cVU : W0 ⊆ S0) (c5e : W1 ⊆ S1)
    (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL)
    (p0 : I01 ≃ₜ W0) (p1 : I01 ≃ₜ W1) (p : I01 ≃ₜ TE)
    (h0 : ∀ t : I01, (n0 ⟨p0 t, cVU (p0 t).property⟩ : P2) = p t)
    (h1 : ∀ t : I01, (n1 ⟨p1 t, c5e (p1 t).property⟩ : P2) = p t)
    (x : S0) (y : S1) :
    (n0 x : P2) = n1 y ↔ ∃ t : I01, (x : E0) = p0 t ∧ (y : E1) = p1 t := by
  constructor
  · intro hxy
    have hxE : (n0 x : P2) ∈ TE :=
      f8L.subset ⟨(n0 x).property, hxy ▸ (n1 y).property⟩
    let t : I01 := p.symm ⟨n0 x, hxE⟩
    have hpt : (p t : P2) = n0 x :=
      congrArg Subtype.val (p.apply_symm_apply ⟨n0 x, hxE⟩)
    refine ⟨t, ?_, ?_⟩
    · exact congrArg Subtype.val
        (n0.injective (Subtype.ext ((h0 t).trans hpt).symm))
    · exact congrArg Subtype.val
        (n1.injective (Subtype.ext ((h1 t).trans (hpt.trans hxy)).symm))
  · rintro ⟨t, hx, hy⟩
    have hx' : x = ⟨p0 t, cVU (p0 t).property⟩ := Subtype.ext hx
    have hy' : y = ⟨p1 t, c5e (p1 t).property⟩ := Subtype.ext hy
    rw [hx', hy', h0, h1]
theorem mQL
    {E0 E1 : Type*} [Qc E0] [Qc E1]
    {S0 W0 : Set E0} {S1 W1 : Set E1}
    (cVU : W0 ⊆ S0) (c5e : W1 ⊆ S1)
    (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL)
    (p0 : I01 ≃ₜ W0) (p1 : I01 ≃ₜ W1) (p : I01 ≃ₜ TE)
    (h0 : ∀ t : I01, (n0 ⟨p0 t, cVU (p0 t).property⟩ : P2) = p t)
    (h1 : ∀ t : I01, (n1 ⟨p1 t, c5e (p1 t).property⟩ : P2) = p t)
    (x : S0) (y : S1) (hxy : (n0 x : P2) = n1 y) :
    ∃! t : I01, (x : E0) = p0 t ∧ (y : E1) = p1 t := by
  obtain ⟨t, hx, hy⟩ :=
    (e2s cVU c5e n0 n1 p0 p1 p h0 h1 x y).mp hxy
  refine ⟨t, ⟨hx, hy⟩, ?_⟩
  intro s hs
  exact p0.injective (Subtype.ext (hs.1.symm.trans hx))
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "I" => Icc (0 : ℝ) 1
open Classical in
theorem abnt
    {E : Type*} [Qa E] [Qe ℝ E]
    [FiniteDimensional ℝ E]
    (K A Fr : SimplicialComplex ℝ E) [Fintype K.faces]
    (hAK : A ≤ K) (fwp : Fr ≤ K)
    (dht : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    (mYT : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ Fr.vertices) → s ∈ Fr.faces)
    (b : I ≃ₜ A.space) (hb : b.f8)
    (kS : A.space ∩ Fr.space =
      {(b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E),
        (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E)}) :
    ∃ (n : ℕ) (p : Fin (n + 2) → E) (t : Fin (n + 3) → I)
      (hsub : ∀ i : Fin (n + 2), Icc (t i.castSucc : ℝ) (t i.succ : ℝ) ⊆ I),
      Function.Injective p ∧ StrictMono t ∧
      t 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ∧
      t (Fin.last (n + 2)) = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ ∧
      A.vertices = range p ∧
      (∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ A.faces) ∧
      A.space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ) ∧
      (∀ i : Fin (n + 1), (b (t i.castSucc.succ) : E) =
        ({p i.castSucc, p i.succ} : Finset E).centroid ℝ id) ∧
      ∀ i : Fin (n + 2),
        ∃ axis : Icc (t i.castSucc : ℝ) (t i.succ : ℝ) ≃ₜ
          ↥((K.m6 {p i}).space ∩ A.space),
          axis.f8 ∧ ∀ x, (axis x : E) = (b ⟨x, hsub i x.property⟩ : E) := by
  classical
  obtain ⟨n, p, v, t, hp, _hv, ht, hv0, hv1, ht0, ht1, hval, am4,
    u6, hcover, hmid, _hjoint, _hfar, _hdisjoint, _havoid⟩ :=
    abnu K A Fr hAK fwp dht mYT b kS
  have hA : A.faces.Finite := (Set.toFinite K.faces).subset hAK
  let : Fintype A.faces := hA.fintype
  have agu (i : Fin (n + 2)) : p i ∈ A.vertices :=
    am4.symm.subset (mem_range_self i)
  have hne (i : Fin (n + 1)) : p i.castSucc ≠ p i.succ := by
    apply hp.ne
    intro he
    have hh := congrArg Fin.val he
    simp only [Fin.val_castSucc, Fin.val_succ] at hh
    omega
  have hcard : ∀ s ∈ A.faces, s.card ≤ 2 := by
    intro s hs
    obtain ⟨_, i, hsi⟩ := (A.klj p u6 hcover s).mp hs
    exact (Finset.card_le_card hsi).trans (by rw [Finset.card_pair (hne i)])
  have aEF (i : Fin (n + 2)) (s : Finset E) (hs : s ∈ A.faces)
      (hps : {p i} ⊆ s) (hsc : s.card = 2) :
      ∃ j : Fin (n + 1), s = {p j.castSucc, p j.succ} ∧
        (i = j.castSucc ∨ i = j.succ) := by
    obtain ⟨_, j, hsj⟩ := (A.klj p u6 hcover s).mp hs
    have he : s = {p j.castSucc, p j.succ} :=
      Finset.eq_of_subset_of_card_le hsj (by rw [hsc, Finset.card_pair (hne j)])
    refine ⟨j, he, ?_⟩
    have hmem := hsj (hps (Finset.mem_singleton_self (p i)))
    simpa only [Finset.mem_insert, Finset.mem_singleton, hp.eq_iff] using hmem
  have hp0 : p 0 = (b (t 0) : E) := by
    rw [ht0, ← hv0]
    exact (hval 0).symm
  have hp1 : p (Fin.last (n + 1)) = (b (t (Fin.last (n + 2))) : E) := by
    rw [ht1, ← hv1]
    exact (hval (Fin.last (n + 1))).symm
  let Z (i : Fin (n + 2)) := (K.m6 {p i}).space ∩ A.space
  have hZ (i : Fin (n + 2)) : c8 ℝ (Z i)
      {(b (t i.castSucc) : E), (b (t i.succ) : E)} := by
    change c8 ℝ ((K.m6 {p i}).space ∩ A.space) _
    rw [K.aQO A hAK]
    by_cases hi0 : i = 0
    · subst i
      have hco : ∀ s ∈ A.faces, {p 0} ⊆ s → s.card = 2 →
          s = {p (0 : Fin (n + 1)).castSucc, p (0 : Fin (n + 1)).succ} := by
        intro s hs hps hsc
        obtain ⟨j, rfl, hj⟩ := aEF 0 s hs hps hsc
        have hj0 : j = 0 := by
          apply Fin.ext
          change j.val = 0
          rcases hj with hj | hj
          · have hv : 0 = j.val := congrArg Fin.val hj
            omega
          · have hv : 0 = j.val + 1 := congrArg Fin.val hj
            omega
        rw [hj0]
      have hball := (A.gRH hcard (agu 0)
        (u6 0) (Finset.card_singleton _) (Finset.card_pair (hne 0))
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) hco).2.1
      simp only [Finset.centroid_singleton, id_eq] at hball
      rw [← (hmid 0).2.2] at hball
      simpa only [hp0, Fin.castSucc_zero] using hball
    by_cases c0s : i = Fin.last (n + 1)
    · subst i
      let j : Fin (n + 1) := Fin.last n
      have e3z : j.succ = Fin.last (n + 1) := Fin.ext (by simp [j])
      have gaP : j.castSucc.succ = (Fin.last (n + 1)).castSucc := Fin.ext (by simp [j])
      have hco : ∀ s ∈ A.faces, {p (Fin.last (n + 1))} ⊆ s → s.card = 2 →
          s = {p j.castSucc, p j.succ} := by
        intro s hs hps hsc
        obtain ⟨k, rfl, hk⟩ := aEF _ s hs hps hsc
        have hkj : k = j := by
          apply Fin.ext
          rcases hk with hk | hk <;> have hv := congrArg Fin.val hk <;>
            simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ] at hv <;>
            have aq1 := k.isLt <;> change k.val = n <;> omega
        rw [hkj]
      have abnv : ({p (Fin.last (n + 1))} : Finset E) ⊆
          {p j.castSucc, p j.succ} := by
        rw [← e3z]
        exact Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hball := (A.gRH hcard (agu _)
        (u6 j) (Finset.card_singleton _) (Finset.card_pair (hne j)) abnv hco).2.1
      have jDK : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.ext rfl
      simpa only [Finset.centroid_singleton, id_eq, hp1, ← (hmid j).2.2, gaP,
        jDK, Set.pair_comm (b (t (Fin.last (n + 2))) : E)] using hball
    · have iy8 : 0 < i.val := by
        by_contra hn
        apply hi0
        apply Fin.ext
        change i.val = 0
        omega
      have iVr : i.val < n + 1 := by
        by_contra hn
        apply c0s
        apply Fin.ext
        change i.val = n + 1
        have rbi := i.isLt
        omega
      let j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
      let k : Fin (n + 1) := ⟨i.val, iVr⟩
      have hj : j.succ = i := Fin.ext (by simp [j]; omega)
      have hk : k.castSucc = i := Fin.ext rfl
      have gaP : j.castSucc.succ = i.castSucc := Fin.ext (by simp [j]; omega)
      have iyf : k.castSucc.succ = i.succ := Fin.ext rfl
      have hco : ∀ s ∈ A.faces, {p i} ⊆ s → s.card = 2 →
          s = {p j.castSucc, p j.succ} ∨ s = {p k.castSucc, p k.succ} := by
        intro s hs hps hsc
        obtain ⟨l, rfl, hl⟩ := aEF i s hs hps hsc
        rcases hl with hl | hl
        · right
          have hlk : l = k := Fin.ext (congrArg Fin.val hl).symm
          rw [hlk]
        · left
          have hlj : l = j := by
            apply Fin.ext
            have hv := congrArg Fin.val hl
            change i.val = l.val + 1 at hv
            change l.val = i.val - 1
            omega
          rw [hlj]
      have hjk : ({p j.castSucc, p j.succ} : Finset E) ≠ {p k.castSucc, p k.succ} := by
        intro he
        have hmem : p j.castSucc ∈ ({p k.castSucc, p k.succ} : Finset E) :=
          he ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton, hp.eq_iff] at hmem
        rcases hmem with h | h <;> have hv := congrArg Fin.val h <;>
          simp only [Fin.val_castSucc, Fin.val_succ] at hv <;>
          change i.val - 1 = _ at hv <;> dsimp only [k] at hv <;> omega
      have hball := (A.dgQ
        hcard (agu i) (u6 j) (u6 k) (Finset.card_singleton _)
        (Finset.card_pair (hne j)) (Finset.card_pair (hne k))
        (Finset.singleton_subset_iff.mpr (by rw [← hj]; simp))
        (Finset.singleton_subset_iff.mpr (by rw [← hk]; simp)) hjk hco).1
      simpa only [← (hmid j).2.2, ← (hmid k).2.2, gaP, iyf] using hball
  have hsub (i : Fin (n + 2)) : Icc (t i.castSucc : ℝ) (t i.succ : ℝ) ⊆ I :=
    Icc_subset_Icc (t i.castSucc).property.1 (t i.succ).property.2
  refine ⟨n, p, t, hsub, hp, ht, ht0, ht1, am4, u6, hcover,
    fun i => (hmid i).2.2, ?_⟩
  intro i
  have hlt : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
  have rP : (b (t i.castSucc) : E) ≠ (b (t i.succ) : E) :=
    fun he => hlt.ne (b.injective (Subtype.ext he))
  obtain ⟨q, _hq, hq0, hq1⟩ := (hZ i).aDH rP
  let inc : Z i → A.space := fun z => ⟨z, z.property.2⟩
  have hinc : Qo inc := continuous_subtype_val.subtype_mk (fun z => z.property.2)
  let phi : I → ℝ := fun x => (b.symm (inc (q x)) : ℝ)
  have jw : Qo phi := continuous_subtype_val.comp
    (b.symm.continuous.comp (hinc.comp q.continuous))
  have aW0 : phi ⊥ = (t i.castSucc : ℝ) := by
    change (b.symm (inc (q ⊥)) : ℝ) = _
    have he : inc (q ⊥) = b (t i.castSucc) := Subtype.ext hq0
    rw [he, b.symm_apply_apply]
  have b9Y : phi ⊤ = (t i.succ : ℝ) := by
    change (b.symm (inc (q ⊤)) : ℝ) = _
    have he : inc (q ⊤) = b (t i.succ) := Subtype.ext hq1
    rw [he, b.symm_apply_apply]
  have bfy : Function.Injective phi := by
    intro x y he
    apply q.injective
    have he' := b.symm.injective (Subtype.ext he)
    exact Subtype.ext (show (q x : E) = (q y : E) from
      congrArg (fun z : A.space => (z : E)) he')
  have hmono : StrictMono phi := jw.strictMono_of_inj_boundedOrder
    (by rw [aW0, b9Y]; exact hlt.le) bfy
  have himage : range phi = Icc (t i.castSucc : ℝ) (t i.succ : ℝ) := by
    have h := jw.continuousOn.image_Icc_of_monotoneOn (show (⊥ : I) ≤ ⊤ from bot_le)
      (hmono.monotone.monotoneOn _)
    simpa only [Icc_bot_top, image_univ, aW0, b9Y] using h
  have hmem (x : I) : (x : ℝ) ∈ Icc (t i.castSucc : ℝ) (t i.succ : ℝ) ↔
      (b x : E) ∈ Z i := by
    rw [← himage]
    constructor
    · rintro ⟨y, hy⟩
      have he : b.symm (inc (q y)) = x := Subtype.ext hy
      have atC : (q y : E) = (b x : E) := by
        have hv := congrArg b he
        rw [b.apply_symm_apply] at hv
        exact congrArg Subtype.val hv
      exact atC ▸ (q y).property
    · intro hx
      obtain ⟨y, hy⟩ := q.surjective ⟨b x, hx⟩
      refine ⟨y, ?_⟩
      change (b.symm (inc (q y)) : ℝ) = x
      rw [hy]
      exact congrArg Subtype.val (b.symm_apply_apply x)
  let axis := b.aqz (hsub i) (show Z i ⊆ A.space from inter_subset_right) hmem
  have hI := aa2 (show (t i.castSucc : ℝ) < (t i.succ : ℝ) from hlt)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ := hI
  exact ⟨axis, hb.aqz (hsub i) inter_subset_right hmem L hL hLs, fun _ => rfl⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
theorem ablo
    {X Y : Type*} [Qa X] [Qe ℝ X] [FiniteDimensional ℝ X]
    [Qa Y] [Qe ℝ Y] [FiniteDimensional ℝ Y]
    {s axis outer : Set X} {t Axis Outer : Set Y}
    (d : Bool → Set X) (D : Bool → Set Y) (a c : Bool → X) (A C : Bool → Y)
    (hs : c8 (ℝ × ℝ) s (axis ∪ outer))
    (ht : c8 (ℝ × ℝ) t (Axis ∪ Outer))
    (mJ : c8 ℝ axis {a false, a true})
    (aIK : c8 ℝ Axis {A false, A true})
    (o9 : c8 ℝ outer {a false, a true})
    (hOuter : c8 ℝ Outer {A false, A true})
    (hinter : axis ∩ outer = {a false, a true})
    (aDG : Axis ∩ Outer = {A false, A true})
    (hd : ∀ i, c8 ℝ (d i) {a i, c i})
    (hD : ∀ i, c8 ℝ (D i) {A i, C i})
    (hdo : ∀ i, d i ⊆ outer) (hDO : ∀ i, D i ⊆ Outer)
    (ha : a false ≠ a true) (hA : A false ≠ A true)
    (hac : ∀ i, a i ≠ c i) (hAC : ∀ i, A i ≠ C i)
    (hdis : Disjoint (d false) (d true)) (bc2 : Disjoint (D false) (D true))
    (z : axis ≃ₜ Axis) (hz : z.f8)
    (hza : ∀ i, (z ⟨a i, mJ.1 (by cases i <;> simp)⟩ : Y) = A i)
    (e : ∀ i, d i ≃ₜ D i) (he : ∀ i, (e i).f8)
    (hea : ∀ i, (e i ⟨a i, (hd i).1 (Or.inl rfl)⟩ : Y) = A i)
    (hec : ∀ i, (e i ⟨c i, (hd i).1 (Or.inr rfl)⟩ : Y) = C i) :
    ∃ H : s ≃ₜ t, H.f8 ∧
      (∀ x : axis, (H ⟨x, hs.1 (Or.inl x.property)⟩ : Y) = z x) ∧
      (∀ i (x : d i),
        (H ⟨x, hs.1 (Or.inr (hdo i x.property))⟩ : Y) = e i x) ∧
      (∀ x : s, (x : X) ∈ axis ↔ (H x : Y) ∈ Axis) ∧
      (∀ x : s, (x : X) ∈ outer ↔ (H x : Y) ∈ Outer) ∧
      ∀ i (x : s), (x : X) ∈ d i ↔ (H x : Y) ∈ D i := by
  obtain ⟨o, ho, aas, aiE, hoa⟩ :=
    o9.mYU d D a c A C hOuter hd hD
      hdo hDO ha hA hac hAC hdis bc2 e he hea hec
  have cGo (i : Bool) (x : axis) : (z x : Y) = A i ↔ (x : X) = a i := by
    constructor
    · intro hx
      exact congrArg Subtype.val (z.injective (Subtype.ext (hx.trans (hza i).symm)))
    · intro hx
      have hxeq : x = ⟨a i, mJ.1 (by cases i <;> simp)⟩ := Subtype.ext hx
      simpa only [hxeq] using hza i
  have rbj (i : Bool) (x : outer) : (o x : Y) = A i ↔ (x : X) = a i := by
    constructor
    · intro hx
      exact congrArg Subtype.val (o.injective (Subtype.ext (hx.trans (hoa i).symm)))
    · intro hx
      have hxeq : x = ⟨a i, hdo i ((hd i).1 (Or.inl rfl))⟩ := Subtype.ext hx
      simpa only [hxeq] using hoa i
  have adq (x : axis) : (x : X) ∈ outer ↔ (z x : Y) ∈ Outer := by
    have hx : (x : X) ∈ outer ↔ (x : X) ∈ ({a false, a true} : Set X) := by
      rw [← hinter]
      simp only [mem_inter_iff, x.property, true_and]
    have hy : (z x : Y) ∈ Outer ↔ (z x : Y) ∈ ({A false, A true} : Set Y) := by
      rw [← aDG]
      simp only [mem_inter_iff, (z x).property, true_and]
    rw [hx, hy]
    simp only [mem_insert_iff, mem_singleton_iff, cGo]
  have hagree (x : X) (hx : x ∈ axis) (hy : x ∈ outer) :
      (z ⟨x, hx⟩ : Y) = o ⟨x, hy⟩ := by
    rcases hinter.subset ⟨hx, hy⟩ with hxa | hxa
    · exact ((cGo false ⟨x, hx⟩).mpr hxa).trans ((rbj false ⟨x, hy⟩).mpr hxa).symm
    · exact ((cGo true ⟨x, hx⟩).mpr hxa).trans ((rbj true ⟨x, hy⟩).mpr hxa).symm
  obtain ⟨b, hb, abnw, abnx⟩ := Homeomorph.a8h z o hz ho adq hagree
  obtain ⟨H, hH, hHb, _⟩ := hs.exists_extension ht b hb
  have rbk (x : axis) : (H ⟨x, hs.1 (Or.inl x.property)⟩ : Y) = z x :=
    (congrArg (fun y : t => (y : Y)) (hHb ⟨x, Or.inl x.property⟩)).trans (abnw x)
  have klk (x : outer) : (H ⟨x, hs.1 (Or.inr x.property)⟩ : Y) = o x :=
    (congrArg (fun y : t => (y : Y)) (hHb ⟨x, Or.inr x.property⟩)).trans (abnx x)
  have rbl (i : Bool) (x : d i) :
      (H ⟨x, hs.1 (Or.inr (hdo i x.property))⟩ : Y) = e i x :=
    (klk ⟨x, hdo i x.property⟩).trans (congrArg (fun y : Outer => (y : Y)) (aas i x))
  exact ⟨H, hH, rbk, rbl,
    H.aH0 z (fun _ hx => hs.1 (Or.inl hx))
      (fun _ hx => ht.1 (Or.inl hx)) (fun x => Subtype.ext (rbk x)),
    H.aH0 o (fun _ hx => hs.1 (Or.inr hx))
      (fun _ hx => ht.1 (Or.inr hx)) (fun x => Subtype.ext (klk x)),
    fun i => H.aH0 (e i)
      (fun _ hx => hs.1 (Or.inr (hdo i hx)))
      (fun _ hx => ht.1 (Or.inr (hDO i hx))) (fun x => Subtype.ext (rbl i x))⟩
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
variable {X ι : Type*} [Qc X] [T2Space X]
theorem q0w
    {e : ι → Qb X V3} {R : Set X} (he : j3 e R)
    (F : Set X) (hF : F ⊆ frontier R)
    (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    (f : C(D, R)) (gamma : C(Q, F))
    (hpair : ∀ x : Q,
      (f ⟨x.val, sphere_subset_closedBall x.property⟩ : X) = (gamma x : X))
    (J : Subgroup (FundamentalGroup F (gamma ajf)))
    (abY : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ∉ J) :
    ∃ (g : V2 → X) (bzi : C(Q, F)),
      e5 e g D ∧ MapsTo g D R ∧
      (∀ x : Q, g x.val = (bzi x : X)) ∧
      ∃ H : gamma.Homotopy bzi,
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((H.evalAt ajf).trans (acZ.map bzi.continuous)).trans
            (H.evalAt ajf).symm)) ∉ J := by
  classical
  obtain ⟨_, _, _, _, _, _, oq, _⟩ := arl (ι := Fin 2)
  obtain ⟨_, ⟨S, hS, hSD, _⟩, _⟩ := oq
  let inc : C(Q, D) :=
    ⟨fun x => ⟨x.val, sphere_subset_closedBall x.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let B : Set D := (Subtype.val : D → V2) ⁻¹' Q
  have hB : Qm B := (isClosed_sphere.preimage continuous_subtype_val).isCompact
  have hBF : MapsTo (fun x : D => (f x : X)) B F := by
    intro x hx
    change (f ⟨x.val, x.property⟩ : X) ∈ F
    rw [hpair ⟨x.val, hx⟩]
    exact (gamma ⟨x.val, hx⟩).property
  obtain ⟨g, a, hg, hga, eta, jh⟩ := he.q0s
    D ⟨S, hS, hSD⟩ (inc ajf) f B hB F hF aRc hBF
  have haF (x : Q) : (a (inc x) : X) ∈ F := by
    have h := jh 1 (inc x) x.property
    have hval : (eta (1, inc x) : X) = (a (inc x) : X) :=
      congrArg (fun y : R => (y : X)) (eta.map_one_left (inc x))
    exact hval ▸ h
  let bzi : C(Q, F) :=
    ⟨fun x => ⟨(a (inc x) : X), haF x⟩,
      (continuous_subtype_val.comp (a.continuous.comp inc.continuous)).subtype_mk _⟩
  let H : gamma.Homotopy bzi :=
    { toFun := fun z => ⟨(eta (z.1, inc z.2) : X), jh z.1 (inc z.2) z.2.property⟩
      continuous_toFun := (continuous_subtype_val.comp
        (eta.continuous.comp (continuous_fst.prodMk
          (inc.continuous.comp continuous_snd)))).subtype_mk _
      map_zero_left := by
        intro x
        apply Subtype.ext
        change (eta (0, inc x) : X) = (gamma x : X)
        exact (congrArg (fun y : R => (y : X)) (eta.map_zero_left (inc x))).trans (hpair x)
      map_one_left := by
        intro x
        apply Subtype.ext
        change (eta (1, inc x) : X) = (a (inc x) : X)
        exact congrArg (fun y : R => (y : X)) (eta.map_one_left (inc x)) }
  refine ⟨g, bzi, hg, ?_, ?_, H, ?_⟩
  · intro x hx
    rw [hga ⟨x, hx⟩]
    exact (a ⟨x, hx⟩).property
  · intro x
    exact hga (inc x)
  · have heq := H.mOV acZ
    change Path.Homotopic.Quotient.mk
      (((H.evalAt ajf).trans (acZ.map bzi.continuous)).trans
        (H.evalAt ajf).symm) ∉ J
    rw [← heq]
    exact abY
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
variable {M ι : Type*} [Qc M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
structure aSq
    (st : Stage e S f r C) (R wS : Set M) (base : wS)
    (J : Subgroup (FundamentalGroup wS base)) where
  map : V2 → st.Carrier
  rim : C(Q, wS)
  afd : e5 st.charts map D
  embedding : Topology.IsEmbedding (fun x : D => map x.val)
  inside : MapsTo map D (st.projection ⁻¹' R)
  brW : ∀ x : Q, st.projection (map x.val) = (rim x : M)
  bYU : ∀ x : D,
    map x.val ∈ frontier (st.projection ⁻¹' R) ↔ (x : V2) ∈ Q
  aFh : Path base (rim ajf)
  outside : aFh.auX (acZ.map rim.continuous) ∉ J
theorem q1b
    {α : Type u} {rel : α → α → Prop} {P : α → Prop}
    (back : ∀ {a b}, rel a b → P b → P a)
    {a b : α} (h : Relation.ReflTransGen rel a b) (hb : P b) : P a := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hb
  | head hab htail ih => exact back hab ih
theorem aa2v
    {s0 st : Stage e S f r C} {R wS : Set M} {base : wS}
    {J : Subgroup (FundamentalGroup wS base)}
    (hreach : Reaches s0 st)
    (terminal : Nonempty (aSq st R wS base J))
    (l86 : ∀ {s t : Stage e S f r C}, Nonempty (Step s t) →
      aSq t R wS base J → Nonempty (aSq s R wS base J)) :
    Nonempty (aSq s0 R wS base J) := by
  refine q1b (P := fun s =>
    Nonempty (aSq s R wS base J))
    (rel := fun a b => Nonempty (Step a b)) ?_ hreach terminal
  intro s t hstep bB3
  rcases bB3 with ⟨upper⟩
  exact l86 hstep upper
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u v w z a b
open Set Topology Geometry
namespace Geometry.aaU
variable {U : Type u} {E : Type v} {M : Type w} {ι : Type z}
  [Qa U] [Qe ℝ U] [FiniteDimensional ℝ U]
  [Qa E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qc M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem aa1i
    {G : Type b} [Qa G] [Qe ℝ G]
    (q : M → G) (hq : InjOn q C) (hF : fF (q ∘ f) S.space)
    (hS : S.faces.Finite)
    [Qp S.space] [Qt S.space]
    (v0 : S.space) (hr : Qo r)
    (aYp : ∀ i, k7 (r ∘ (e i).symm) (e i).target)
    (s0 : Stage e S f r C) :
    ∃ t : Stage e S f r C, Reaches s0 t ∧
      ∀ (Y : Type a) [Qc Y] [T2Space Y] [ConnectedSpace Y]
        (p : Y → t.Carrier), IsCoveringMap p →
          (∀ x, (p ⁻¹' {x}).ncard = 2) → False := by
  classical
  obtain ⟨T, _, hcount⟩ :=
    hF.q0y ⟨v0, v0.property⟩
  let m : Stage e S f r C → ℕ := fun s => T.ncard - (s.source '' T).ncard
  have aRe {s t : Stage e S f r C} (step : Step s t) : m t < m s := by
    let H : (ContinuousMap.id s.Carrier).HomotopyRel s.endpoint (range s.source) :=
      { s.deformation.toHomotopy with
        prop' := fun tau x hx => s.deformation.eq_fst tau (s.eBG.subset hx) }
    have j6 (x : s.Carrier) : s.endpoint x ∈ range s.source := by
      rw [s.eBG, ← s.ci6]
      exact mem_range_self x
    have h := hcount s.Carrier (q ∘ s.projection) (s.q0z q hq)
      step.Cover step.projection step.covering step.two t.Carrier
      step.inclusion step.cTR.injective s.source
      (fun x => congrArg q (s.source_eq x x.property)) t.source
      (fun x => step.source_eq x x.property) s.endpoint H j6
    exact h.2.2.2
  let A : Set (Stage e S f r C) := {t | Reaches s0 t}
  have hA : A.Nonempty := ⟨s0, Relation.ReflTransGen.refl⟩
  let t := Function.argminOn m A hA
  have ht : t ∈ A := Function.argminOn_mem m A hA
  refine ⟨t, ht, ?_⟩
  intro Y instTop idz mOW p hp htwo
  obtain ⟨n, ⟨step⟩⟩ := aa1j t hS v0 hr aYp hp htwo
  have hn : n ∈ A := ht.tail ⟨step⟩
  exact Function.not_lt_argminOn m A hn (aRe step)
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
variable {G M ι : Type*} [Qa G] [Qe ℝ G]
  [Qc M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem Stage.aa1f (st : Stage e S f r C)
    (hSD : S.space = D) {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.af8 '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    (wS : Set M) (bUO : wS ⊆ frontier R) (gamma : C(Q, wS))
    (hpair : ∀ x : Q, f x.val = (gamma x : M))
    (F : st.Carrier → G)
    (akw : ∀ i, k7 (F ∘ (st.charts i).symm) (st.charts i).target)
    (K A : SimplicialComplex ℝ G) (J : N ≃ₜ K.space)
    (hJF : ∀ x : N, (J x : G) = F x) (hAs : A.space = F '' frontier N) :
    fF (F ∘ st.af8) Q ∧
      (F ∘ st.af8) '' Q ⊆ A.space ∧
      ∃ j : C((F ∘ st.af8) '' Q, wS),
        ∀ x : Q, j ⟨F (st.af8 x),
          mem_image_of_mem (F ∘ st.af8) x.property⟩ = gamma x := by
  obtain ⟨_, _, _, _, _, _, oq, _⟩ := arl (ι := Fin 2)
  obtain ⟨_, ⟨B, hB, hBD, _⟩, _⟩ := oq
  let T := B.aVZ D
  have hT : T.faces.Finite := B.a8i _ hB
  have hTQ : T.space = Q := by
    rw [B.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hBD,
      frontier_closedBall _ one_ne_zero]
  have hQS : Q ⊆ S.space := fun _ hx => hSD.symm.subset (sphere_subset_closedBall hx)
  have aa1g := st.dYG.restrict_finite T hT (hTQ.subset.trans hQS)
  have hPL : fF (F ∘ st.af8) Q := by
    simpa only [hTQ] using aa1g.aQN T hT akw
  have gEJ (x : Q) : st.af8 x ∈ N :=
    hDN (mem_image_of_mem st.af8 (hQS x.property))
  have aa1h (x : Q) : st.af8 x ∈ frontier N :=
    st.gTz hN hDN hNR (hQS x.property)
      ((hpair x).symm ▸ bUO (gamma x).property)
  have gvJ : (F ∘ st.af8) '' Q ⊆ A.space := by
    rw [hAs]
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem F (aa1h ⟨x, hx⟩)
  have iPi : (F ∘ st.af8) '' Q ⊆ K.space := by
    rintro _ ⟨x, hx, rfl⟩
    change F (st.af8 x) ∈ K.space
    rw [← hJF ⟨st.af8 x, gEJ ⟨x, hx⟩⟩]
    exact (J ⟨st.af8 x, gEJ ⟨x, hx⟩⟩).property
  let inc : C((F ∘ st.af8) '' Q, K.space) :=
    ⟨fun z => ⟨z, iPi z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let back : C((F ∘ st.af8) '' Q, N) :=
    ⟨fun z => J.symm (inc z), J.symm.continuous.comp inc.continuous⟩
  have wL (x : Q) : back ⟨F (st.af8 x),
      mem_image_of_mem (F ∘ st.af8) x.property⟩ =
        ⟨st.af8 x, gEJ x⟩ := by
    apply J.injective
    change J (J.symm (inc _)) = _
    rw [J.apply_symm_apply]
    apply Subtype.ext
    exact (hJF ⟨st.af8 x, gEJ x⟩).symm
  have hmark (z : (F ∘ st.af8) '' Q) : st.projection (back z) ∈ wS := by
    obtain ⟨x, hx, heq⟩ := z.property
    have hz : z = ⟨F (st.af8 x),
        mem_image_of_mem (F ∘ st.af8) hx⟩ := Subtype.ext heq.symm
    rw [hz, wL ⟨x, hx⟩]
    change st.projection (st.af8 x) ∈ wS
    rw [st.source_eq x (hQS hx), hpair ⟨x, hx⟩]
    exact (gamma ⟨x, hx⟩).property
  let j : C((F ∘ st.af8) '' Q, wS) :=
    ⟨fun z => ⟨st.projection (back z), hmark z⟩,
      (st.projection.continuous.comp
        (continuous_subtype_val.comp back.continuous)).subtype_mk _⟩
  refine ⟨hPL, gvJ, j, ?_⟩
  intro x
  apply Subtype.ext
  change st.projection (back _) = (gamma x : M)
  rw [wL x]
  exact (st.source_eq x (hQS x.property)).trans (hpair x)
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry PreAbstractSimplicialComplex.afK
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U G M ι : Type*}
  [Qa U] [Qe ℝ U]
  [Qa G] [Qe ℝ G] [FiniteDimensional ℝ G]
  [Qh G] [Qc M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Stage.q05 (st : Stage e S f r C)
    {N : Set st.Carrier} (hDN : st.af8 '' S.space ⊆ N)
    (a : C(N, N))
    (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' (st.af8 '' S.space)))
    (ha : range a = Subtype.val ⁻¹' (st.af8 '' S.space)) : ConnectedSpace N := by
  let b : C(st.Carrier, N) := ⟨fun x =>
    ⟨st.endpoint x, hDN (st.ci6.subset (mem_range_self x))⟩,
    st.endpoint.continuous.subtype_mk _⟩
  have hb : range b = Subtype.val ⁻¹' (st.af8 '' S.space) := by
    ext n
    constructor
    · rintro ⟨x, rfl⟩
      exact st.ci6.subset (mem_range_self x)
    · intro hn
      obtain ⟨x, hx⟩ := st.ci6.symm.subset hn
      exact ⟨x, Subtype.ext hx⟩
  exact H.toHomotopy.iQ8
    ((ha.trans hb.symm).symm ▸ isConnected_range b.continuous)
end Geometry.aaU
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qh E] [Qc X]
theorem aa1S
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (A : SimplicialComplex ℝ E)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (fq : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qb X V3,
      MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    ∀ p ∈ K.vertices,
      (p ∈ A.space → ContractibleSpace (K.aaQ {p}).space) ∧
      (p ∉ A.space →
        Nonempty ((K.aaQ {p}).space ≃ₜ Metric.sphere (0 : V3) 1)) := by
  intro p hp
  obtain ⟨B, hsource, n8, wD⟩ := ac6 p hp
  constructor
  · intro hpA
    exact aa17 K hK H g hg hp
      ((fq p (K.vertices_subset_space hp)).mpr hpA) B hsource n8 wD
  · intro hpA
    exact aa18 K hK H g hg hp
      (fun h => hpA ((fq p (K.vertices_subset_space hp)).mp h)) B hsource n8 wD
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qe ℝ E]
  [Qh E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
private theorem q0e {p q x : E}
    (hp : x ∈ (K.m6 {p}).space)
    (hq : x ∈ (K.m6 {q}).space) : ({p, q} : Finset E) ∈ K.faces := by
  by_contra h
  have hx := (K.c47 p q).subset ⟨hp, hq⟩
  rw [K.bh1 (Finset.insert_nonempty p {q}) h]
    at hx
  exact hx
theorem aaZV
    {S : Set K.vertices} {p q : K.vertices} (hq : q ∈ S)
    (aSm : ∀ r ∈ S, ({p.val, r.val} : Finset E) ∈ K.faces → r = q) :
    K.aH1 S ∩ (K.m6 {p.val}).space =
      (K.m6 {p.val, q.val}).space := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hx.1
    have he := aSm r hr (K.q0e hx.2 hxr)
    subst r
    exact (K.c47 p.val q.val).subset ⟨hx.2, hxr⟩
  · intro x hx
    have hpair := (K.c47 p.val q.val).symm.subset hx
    exact ⟨mem_iUnion₂.mpr ⟨q, hq, hpair.2⟩, hpair.1⟩
variable [FiniteDimensional ℝ E]
theorem aaZW
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    {S : Set K.vertices} {p q : K.vertices} (hp : p ∉ S) (hq : q ∈ S)
    (u6 : ({p.val, q.val} : Finset E) ∈ K.faces)
    (aSm : ∀ r ∈ S, ({p.val, r.val} : Finset E) ∈ K.faces → r = q)
    (hS : c8 (ℝ × ℝ) (K.aH1 S) (K.bez S)) :
    c8 (ℝ × ℝ) (K.aH1 (insert p S))
      (K.bez (insert p S)) := by
  classical
  have hpq : p.val ≠ q.val := by
    intro h
    have he : p = q := Subtype.ext h
    exact hp (he.symm ▸ hq)
  have hbound (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ 3 := by
    obtain ⟨t, _, ht, hst⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq ht
  obtain ⟨t, _, u, _, _, _, _, _, aWL, hI, _, kS⟩ :=
    K.aaZX hbound k9 hpq u6
  have hinter := K.aaZV hq aSm
  have hpI := K.fuC p.property q.property hpq
  have aaZY : (K.m6 {p.val, q.val}).space ⊆ K.bez S := by
    intro x hx
    have hpair := hinter.symm.subset hx
    exact ⟨hpair.1, mem_iUnion₂.mpr ⟨p, hp, hpair.2⟩⟩
  have aaZZ : (K.m6 {p.val, q.val}).space ⊆
      (K.aaB.link p.val).space := fun _ hx => (hpI hx).1
  have iEX : (K.m6 {p.val, q.val}).space ∩
        K.aH1 (insert p S)ᶜ = {t.centroid ℝ id, u.centroid ℝ id} := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hx.2
      have hrv : r.val ∈ K.vertices \ ({p.val, q.val} : Set E) := by
        refine ⟨r.property, ?_⟩
        rintro (h | h)
        · exact hr (Or.inl (Subtype.ext h))
        · have he : r = q := Subtype.ext h
          exact hr (Or.inr (he.symm ▸ hq))
      exact kS.subset ⟨hx.1, mem_iUnion₂.mpr ⟨r.val, hrv, hxr⟩⟩
    · intro x hx
      have oL := kS.symm.subset hx
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp oL.2
      let rK : K.vertices := ⟨r, hr.1⟩
      have mOj : rK ∉ insert p S := by
        rintro (hrp | hrS)
        · exact hr.2 (Or.inl (congrArg Subtype.val hrp))
        · have hxp := (K.c47 p.val q.val).symm.subset oL.1
          have he := aSm rK hrS (K.q0e hxp.1 hxr)
          exact hr.2 (Or.inr (congrArg Subtype.val he))
      exact ⟨oL.1, mem_iUnion₂.mpr ⟨rK, mOj, hxr⟩⟩
  have kg4 := K.iQv
    hpure k9 p.property (abz p.val p.property)
  have a7D := hS.fum kg4 hI aaZY aaZZ aWL hinter
  have o7 : K.aH1 (insert p S) =
      K.aH1 S ∪ (K.m6 {p.val}).space := by
    rw [K.q0f, union_comm]
  rw [o7, K.aaZ0 hp hinter iEX]
  exact a7D
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry unitInterval
namespace Geometry.aaU
variable {U E M ι : Type*} [Qa U] [Qe ℝ U]
  [FiniteDimensional ℝ U] [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qc M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C R : Set M}
theorem Stage.mO1
    (s : Stage e S f r C) (hS : S.faces.Finite)
    (hfR : MapsTo f S.space R) (hR : IsClosed R)
    (hr : Continuous r)
    (aYp : ∀ i, k7 (r ∘ (e i).symm) (e i).target)
    (j8 : ∀ x ∈ C, x ∈ R ↔ 0 ≤ r x)
    (hzero : ∀ x ∈ C, x ∈ frontier R ↔ r x = 0)
    (fq : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (z : s.Carrier → ℝ) (t : ℝ), t ∈ Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) ∧
      Continuous z ∧ (∀ x ∈ s.af8 '' S.space, z x = 1) ∧
      let P : Set s.Carrier := {x | t ≤ z x}
      let N : Set s.Carrier := {x | s.projection x ∈ R ∧ t ≤ z x}
      IsCompact P ∧ IsCompact N ∧ s.af8 '' S.space ⊆ interior P ∧
        s.af8 '' S.space ⊆ N ∧
        (∃ (a : C(N, N))
          (H : (ContinuousMap.id N).HomotopyRel a
            (Subtype.val ⁻¹' (s.af8 '' S.space))),
          range a = Subtype.val ⁻¹' (s.af8 '' S.space) ∧
          ∀ (tau : I) (x : N), (x : s.Carrier) ∈ frontier (s.projection ⁻¹' R) →
            (H (tau, x) : s.Carrier) ∈ frontier (s.projection ⁻¹' R)) ∧
        (∀ x ∈ frontier N,
          ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph s.Carrier E),
            ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
            (∀ k, (s.charts k).symm.trans B ∈ jz E) ∧
            ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) ∧
        ∀ x ∈ frontier (s.projection ⁻¹' R), z x = t →
          ∃ (ell eta : E →ᴬ[ℝ] ℝ) (u v : E) (B : OpenPartialHomeomorph s.Carrier E),
            ell.contLinear u = 1 ∧ ell.contLinear v = 0 ∧ eta.contLinear v = 1 ∧
            x ∈ B.source ∧ ell (B x) = 0 ∧ eta (B x) = 0 ∧
            (∀ k, (s.charts k).symm.trans B ∈ jz E) ∧
            (∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) ∧
            (∀ y ∈ B.source,
              (y ∈ frontier (s.projection ⁻¹' R) ∧ t ≤ z y) ↔
                (ell (B y) = 0 ∧ 0 ≤ eta (B y))) ∧
            ∀ y ∈ B.source,
              (z y = t ∧ s.projection y ∈ R) ↔ (ell (B y) = 0 ∧ eta (B y) ≤ 0) := by
  have hi6 : MapsTo s.af8 S.space (s.projection ⁻¹' R) := by
    intro x hx
    change s.projection (s.af8 x) ∈ R
    rw [s.source_eq x hx]
    exact hfR hx
  have dm6 (x : s.Carrier) (_ : x ∈ (univ : Set s.Carrier)) :
      x ∈ s.projection ⁻¹' R ↔ 0 ≤ (r ∘ s.projection) x :=
    j8 (s.projection x) (s.e2g x)
  have hzero' (x : s.Carrier) (_ : x ∈ (univ : Set s.Carrier)) :
      x ∈ frontier (s.projection ⁻¹' R) ↔ (r ∘ s.projection) x = 0 := by
    rw [s.bNu R]
    exact hzero (s.projection x) (s.e2g x)
  obtain ⟨z, t, ht, hz, hzA, hP, hN, hAP, hAN, _, hT, cW, aij⟩ :=
    OpenPartialHomeomorph.abgt
      s.charts s.compatible s.cover S hS s.dYG
      isOpen_univ (fun _ _ => mem_univ _) hi6 (hR.preimage s.projection.continuous)
      (hr.comp s.projection.continuous) (s.mPm aYp) dm6 hzero'
      (s.khy fq)
  obtain ⟨T, hTN, hT0, hT1, hfix, aGz⟩ := hT
  obtain ⟨a, H, hHT, ha⟩ :=
    ContinuousMap.aa2a T hTN hT0 hT1 hfix
  refine ⟨z, t, ht, hz, hzA, hP, hN, hAP, hAN, ⟨a, H, ha, ?_⟩, cW, aij⟩
  intro tau x hx
  rw [hHT (tau, x)]
  exact aGz tau x hx
end Geometry.aaU
end
section
open Set Geometry
namespace Set
variable {E F : Type*}
  [Qa E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qe ℝ F] [FiniteDimensional ℝ F]
theorem c8.acY7
    {s q w : Set E} {t r W : Set F} {a b : E} {A B : F}
    (hs : c8 (ℝ × ℝ) s q)
    (ht : c8 (ℝ × ℝ) t r)
    (hw : c8 ℝ w {a, b})
    (hW : c8 ℝ W {A, B})
    (hab : a ≠ b) (hAB : A ≠ B)
    (ha : a ∈ q) (hb : b ∈ q) (hA : A ∈ r) (hB : B ∈ r)
    (kZ : w \ {a, b} ⊆ s \ q)
    (bwM : W \ {A, B} ⊆ t \ r)
    (e : w ≃ₜ W) (he : e.f8)
    (rP : ∀ x : w, (x : E) ∈ ({a, b} : Set E) ↔
      (e x : F) ∈ ({A, B} : Set F)) :
    ∃ H : s ≃ₜ t, H.f8 ∧
      (∀ (x : w) (hx : (x : E) ∈ s), (H ⟨x, hx⟩ : F) = e x) ∧
      (∀ x : s, (x : E) ∈ w ↔ (H x : F) ∈ W) ∧
      ∀ x : s, (x : E) ∈ q ↔ (H x : F) ∈ r := by
  obtain ⟨u, v, hu, hv, huv, gRI⟩ := hs.b3g ha hb hab
  obtain ⟨U, V, hU, hV, hUV, cpE⟩ := ht.b3g hA hB hAB
  have huq : u ⊆ q := subset_union_left.trans huv.subset
  have hUr : U ⊆ r := subset_union_left.trans hUV.subset
  have huw : u ∩ w = ({a, b} : Set E) := by
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      exact (kZ ⟨hx.2, hn⟩).2 (huq hx.1)
    · exact fun x hx => ⟨hu.1 hx, hw.1 hx⟩
  have hUW : U ∩ W = ({A, B} : Set F) := by
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      exact (bwM ⟨hx.2, hn⟩).2 (hUr hx.1)
    · exact fun x hx => ⟨hU.1 hx, hW.1 hx⟩
  obtain ⟨d, c, hd, _, hdc, _, _, _⟩ :=
    hs.ciP hu hv hw hab gRI.subset huv kZ
  obtain ⟨D, C, hD, _, hDC, _, _, _⟩ :=
    ht.ciP hU hV hW hAB cpE.subset hUV bwM
  have hds : d ⊆ s := subset_union_left.trans hdc.subset
  have hDt : D ⊆ t := subset_union_left.trans hDC.subset
  have hwd : w ⊆ d := subset_union_right.trans hd.1
  have hWD : W ⊆ D := subset_union_right.trans hD.1
  obtain ⟨ed, hed, kdG, kdF, acY8⟩ :=
    hd.c42 hD hu hU huw hUW e he rP
  obtain ⟨H, hH, hHd, _, _, hHq⟩ := hs.rIY ht
    hd hds hD hDt hu huq hw hab kZ hU hUr hW hAB bwM
    ed hed kdF acY8
  have aas (x : w) : H ⟨x, hds (hwd x.property)⟩ =
      ⟨e x, hDt (hWD (e x).property)⟩ := by
    apply Subtype.ext
    exact (congrArg (fun y : t => (y : F)) (hHd ⟨x, hwd x.property⟩)).trans
      (congrArg (fun y : D => (y : F)) (kdG x))
  refine ⟨H, hH, ?_,
    H.aH0 e (hwd.trans hds) (hWD.trans hDt) aas, hHq⟩
  intro x hx
  exact congrArg Subtype.val (aas x)
end Set
end
section
open Set Geometry
namespace Set
variable {E F : Type*}
  [Qa E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qe ℝ F] [FiniteDimensional ℝ F]
theorem c8.acRP
    {b : Set E} {r u : E → ℝ} {a c : ℝ}
    (hu : c8 ℝ (b ∩ {x | c ≤ u x}) (b ∩ {x | u x = c}))
    (hr : c8 ℝ (b ∩ {x | a ≤ r x}) (b ∩ {x | r x = a}))
    (tW : ∀ x ∈ b, a ≤ r x → c < u x)
    {f : E → F}
    (hf : fF f ((b ∩ {x | r x ≤ a}) ∩ {x | c ≤ u x}))
    (hinj : InjOn f ((b ∩ {x | r x ≤ a}) ∩ {x | c ≤ u x}))
    {D : Set F} (hD : c8 ℝ D (f '' (b ∩ {x | r x = a})))
    (hinter : D ∩ (f '' ((b ∩ {x | r x ≤ a}) ∩ {x | c ≤ u x})) =
      f '' (b ∩ {x | r x = a})) :
    c8 ℝ (D ∪ (f '' ((b ∩ {x | r x ≤ a}) ∩ {x | c ≤ u x})))
      (f '' (b ∩ {x | u x = c})) := by
  obtain ⟨hcover, hsource, o9⟩ := i4z tW
  have hs : c8 ℝ
      ((b ∩ {x | a ≤ r x}) ∪ ((b ∩ {x | r x ≤ a}) ∩ {x | c ≤ u x}))
      (b ∩ {x | u x = c}) := hcover.symm ▸ hu
  have hq : b ∩ {x | r x = a} ⊆ (b ∩ {x | r x ≤ a}) ∩ {x | c ≤ u x} :=
    hsource.symm.subset.trans inter_subset_right
  obtain ⟨e, he, heval⟩ := hf.akI hinj
  have hmem (x : ((b ∩ {x | r x ≤ a}) ∩ {x | c ≤ u x} : Set E)) :
      (x : E) ∈ b ∩ {x | r x = a} ↔ (e x : F) ∈ f '' (b ∩ {x | r x = a}) := by
    rw [heval]
    constructor
    · exact fun hx => mem_image_of_mem f hx
    · rintro ⟨y, hy, hyx⟩
      exact hinj (hq hy) x.property hyx ▸ hy
  exact (hs.kco hr hD hsource hinter o9 e he hmem heval).1
end Set
end
section
open Set Geometry
namespace Geometry
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem abPK
    {F S g d : Set E} (A : E →ₗ[ℝ] ℝ) (hA : A ≠ 0)
    (hdim : Module.finrank ℝ E = 3)
    (hd : c8 (ℝ × ℝ) d (S ∩ {x | A x = 0}))
    (aiW : d ⊆ {x | A x = 0})
    (arc : Bool × Bool → Set E) (p : Bool → E) (hp : p false ≠ p true)
    (aPM : ∀ i, c8 ℝ (arc i) {p false, p true})
    (cxh : Pairwise (fun i j => arc i ∩ arc j = {p false, p true}))
    (duH : arc (false, false) ∪ arc (false, true) = F ∩ {x | A x = 0})
    (ace : ∀ i : Bool, arc (true, i) =
      (F ∩ S) ∩ {x | if i then A x ≤ 0 else 0 ≤ A x})
    (ψ : Bool → (ℝ × ℝ) → E)
    (hinj : ∀ j, Function.Injective (ψ j)) (aV4 : ∀ j, ψ j 0 = p j)
    (r : Bool → ℝ) (hr : ∀ j, 0 < r j)
    (aec : ∀ j, cjn (ψ j) F S g (p j) (p (!j)) A (r j) (-r j))
    (aeB : ∀ j, cjn (ψ j) F S g (p j) (p (!j)) A (r j) (r j))
    (δ : Bool → ℝ) (hδ : ∀ j, 0 < δ j)
    (kH : ∀ j z, |z| ≤ δ j → (ψ j (0, z) ∈ d ↔ 0 ≤ z)) :
    ∃ i : Bool,
      arc (false, i) \ {p false, p true} ⊆ d ∧
      arc (false, !i) \ {p false, p true} ⊆ dᶜ ∧
      ∀ j : Bool,
        ψ j '' ({0} ×ˢ uIcc 0 (r j)) ⊆ arc (false, i) ∧
        ψ j '' ({0} ×ˢ uIcc 0 (-r j)) ⊆ arc (false, !i) := by
  let positive : Bool → Set E := fun j => ψ j '' ({0} ×ˢ uIcc 0 (r j))
  let negative : Bool → Set E := fun j => ψ j '' ({0} ×ˢ uIcc 0 (-r j))
  have hfalse (i : Bool) : arc (false, i) ⊆ F ∩ {x | A x = 0} := by
    cases i
    · exact subset_union_left.trans duH.subset
    · exact subset_union_right.trans duH.subset
  have kS (i : Bool) :
      arc (false, i) ∩ (S ∩ {x | A x = 0}) ⊆ {p false, p true} := by
    intro x hx
    have hxF := hfalse i hx.1
    have dtq : x ∈ arc (true, false) :=
      (ace false).symm.subset ⟨⟨hxF.1, hx.2.1⟩, hxF.2.ge⟩
    exact (cxh (show (false, i) ≠ (true, false) by
      intro h
      cases h)).subset ⟨hx.1, dtq⟩
  have ae0 (j : Bool) :
      ∃ i : Bool, positive j ⊆ arc (false, i) ∧ negative j ⊆ arc (false, !i) := by
    have hmarks : ({p j, p (!j)} : Set E) = {p false, p true} := by
      cases j
      · rfl
      · exact pair_comm _ _
    have acPV (i : Bool × Bool) : c8 ℝ (arc i) {p j, p (!j)} := by
      rw [hmarks]
      exact aPM i
    have acPW : Pairwise (fun i k => arc i ∩ arc k = {p j, p (!j)}) := by
      simpa only [hmarks] using cxh
    have hpj : p j ≠ p (!j) := by
      cases j
      · exact hp
      · exact hp.symm
    obtain ⟨i, hn, hpos⟩ := acPX (hinj j) (aV4 j)
      (hr j) (aec j) (aeB j) arc acPV hpj acPW duH
    exact ⟨!i, hpos, by simpa only [Bool.not_not] using hn⟩
  let η : Bool → ℝ := fun j => min (δ j) (r j) / 2
  have hη (j : Bool) : 0 < η j := half_pos (lt_min (hδ j) (hr j))
  have hηδ (j : Bool) : η j ≤ δ j :=
    (half_lt_self (lt_min (hδ j) (hr j))).le.trans (min_le_left _ _)
  have hηr (j : Bool) : η j ≤ r j :=
    (half_lt_self (lt_min (hδ j) (hr j))).le.trans (min_le_right _ _)
  have ieI (j : Bool) : ψ j (0, η j) ∈ positive j := by
    refine ⟨(0, η j), ⟨rfl, ?_⟩, rfl⟩
    rw [uIcc_of_le (hr j).le]
    exact ⟨(hη j).le, hηr j⟩
  have bS9 (j : Bool) : ψ j (0, -η j) ∈ negative j := by
    refine ⟨(0, -η j), ⟨rfl, ?_⟩, rfl⟩
    rw [uIcc_of_ge (neg_nonpos.mpr (hr j).le)]
    exact ⟨neg_le_neg (hηr j), neg_nonpos.mpr (hη j).le⟩
  have rJa (j : Bool) (z : ℝ) (hz : z ≠ 0)
      (hmem : ψ j (0, z) ∈ positive j ∨ ψ j (0, z) ∈ negative j) :
      ψ j (0, z) ∉ ({p false, p true} : Set E) := by
    have hself : ψ j (0, z) ≠ p j := by
      intro heq
      have hzero : (0, z) = (0 : ℝ × ℝ) := (hinj j) (heq.trans (aV4 j).symm)
      exact hz (congrArg Prod.snd hzero)
    have abZ : ψ j (0, z) ≠ p (!j) := by
      intro heq
      rcases hmem with hm | hm
      · exact (aeB j).i4r (heq ▸ hm)
      · exact (aec j).i4r (heq ▸ hm)
    cases j
    · exact fun hm => hm.elim hself abZ
    · exact fun hm => hm.elim abZ hself
  have mo (j : Bool) :
      ∃ x ∈ positive j, x ∉ ({p false, p true} : Set E) ∧ x ∈ d := by
    refine ⟨ψ j (0, η j), ieI j,
      rJa j (η j) (hη j).ne' (Or.inl (ieI j)), ?_⟩
    exact (kH j (η j) (by simpa only [abs_of_pos (hη j)] using hηδ j)).mpr (hη j).le
  have abH (j : Bool) :
      ∃ x ∈ negative j, x ∉ ({p false, p true} : Set E) ∧ x ∉ d := by
    refine ⟨ψ j (0, -η j), bS9 j,
      rJa j (-η j) (neg_ne_zero.mpr (hη j).ne') (Or.inr (bS9 j)), ?_⟩
    intro hxd
    have hnonneg := (kH j (-η j)
      (by simpa only [abs_neg, abs_of_pos (hη j)] using hηδ j)).mp hxd
    linarith [hη j]
  exact hd.acPY A.toAffineMap hA hdim aiW
    (fun i => arc (false, i)) (fun i => aPM (false, i))
    (fun i => (hfalse i).trans inter_subset_right) kS positive negative
    ae0 mo abH
end Geometry
end
section
open Set Geometry
namespace Set
variable {X Y : Type*}
  [Qa X] [Qe ℝ X] [FiniteDimensional ℝ X]
  [Qa Y] [Qe ℝ Y] [FiniteDimensional ℝ Y]
theorem c8.kdH
    {s q d u w : Set X} {t r D U W : Set Y} {a b : X} {A B : Y}
    (hs : c8 (ℝ × ℝ) s q)
    (ht : c8 (ℝ × ℝ) t r)
    (hd : c8 (ℝ × ℝ) d (u ∪ w)) (hds : d ⊆ s)
    (hD : c8 (ℝ × ℝ) D (U ∪ W)) (hDt : D ⊆ t)
    (hu : c8 ℝ u {a, b}) (huq : u ⊆ q)
    (hw : c8 ℝ w {a, b}) (hab : a ≠ b)
    (kZ : w \ {a, b} ⊆ s \ q)
    (hU : c8 ℝ U {A, B}) (hUr : U ⊆ r)
    (hW : c8 ℝ W {A, B}) (hAB : A ≠ B)
    (bwM : W \ {A, B} ⊆ t \ r)
    (e : d ≃ₜ D) (he : e.f8)
    (dvy : ∀ x : d, (x : X) ∈ u ↔ (e x : Y) ∈ U)
    (c56 : ∀ x : d, (x : X) ∈ w ↔ (e x : Y) ∈ W)
    (bnd : q ≃ₜ r) (aq1 : bnd.f8)
    (hagree : ∀ x : u, (bnd ⟨x, huq x.property⟩ : Y) =
      (e ⟨x, hd.1 (Or.inl x.property)⟩ : Y)) :
    ∃ H : s ≃ₜ t, H.f8 ∧
      (∀ x : d, H ⟨x, hds x.property⟩ = ⟨e x, hDt (e x).property⟩) ∧
      (∀ x : q, H ⟨x, hs.1 x.property⟩ = ⟨bnd x, ht.1 (bnd x).property⟩) ∧
      (∀ x : s, (x : X) ∈ d ↔ (H x : Y) ∈ D) ∧
      ∀ x : s, (x : X) ∈ q ↔ (H x : Y) ∈ r := by
  obtain ⟨E, hE, hEd, _, _, hEq⟩ := hs.rIY ht
    hd hds hD hDt hu huq hw hab kZ hU hUr hW hAB bwM e he dvy c56
  let eq := E.aqz hs.1 ht.1 hEq
  have acPz := aq1
  obtain ⟨_, ⟨K, hK, hKq, _⟩, _⟩ := acPz
  have heq : eq.f8 := hE.aqz hs.1 ht.1 hEq K hK hKq
  let g := eq.symm.trans bnd
  have hg : g.f8 := heq.symm.trans aq1
  have hfix (y : r) (hy : (y : Y) ∈ U) : g y = y := by
    have hyD : (y : Y) ∈ D := hD.1 (Or.inl hy)
    let x := e.symm ⟨y, hyD⟩
    have hexy : e x = ⟨y, hyD⟩ := e.apply_symm_apply ⟨y, hyD⟩
    have hxu : (x : X) ∈ u := (dvy x).mpr (by rwa [hexy])
    let z : q := ⟨x, huq hxu⟩
    have dPz : eq z = y := by
      apply Subtype.ext
      exact (congrArg (fun p : t => (p : Y)) (hEd x)).trans
        (congrArg (fun p : D => (p : Y)) hexy)
    have acPA : bnd z = y := by
      apply Subtype.ext
      exact (hagree ⟨x, hxu⟩).trans (congrArg (fun p : D => (p : Y)) hexy)
    change bnd (eq.symm y) = y
    rw [← dPz, eq.symm_apply_apply]
    exact acPA.trans dPz.symm
  obtain ⟨G, hG, hGD, hGr, _⟩ := ht.acPB
    hD hDt hU hUr hW hAB bwM g hg hfix
  let H := E.trans G
  have i4q (x : d) : H ⟨x, hds x.property⟩ =
      ⟨e x, hDt (e x).property⟩ := by
    change G (E ⟨x, hds x.property⟩) = _
    rw [hEd x]
    exact hGD _ (e x).property
  have fzg (x : q) : H ⟨x, hs.1 x.property⟩ =
      ⟨bnd x, ht.1 (bnd x).property⟩ := by
    have hEx : E ⟨x, hs.1 x.property⟩ =
        ⟨eq x, ht.1 (eq x).property⟩ := rfl
    change G (E ⟨x, hs.1 x.property⟩) = _
    rw [hEx, hGr]
    apply Subtype.ext
    change (bnd (eq.symm (eq x)) : Y) = (bnd x : Y)
    rw [eq.symm_apply_apply]
  exact ⟨H, hE.trans hG, i4q, fzg,
    H.aH0 e hds hDt i4q,
    H.aH0 bnd hs.1 ht.1 fzg⟩
end Set
end
section
open Set Geometry alF cwG
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem acLc
    {C S : Set E} (H : Finset (E →ₗ[ℝ] ℝ))
    (hC : C = {x | ∀ A ∈ H, A x ≤ 1})
    (e : Bool → E ≃L[ℝ] ((ℝ × ℝ) × ℝ)) (A : E →ₗ[ℝ] ℝ)
    (ju : ∀ j x, (e j x).1.1 = A x)
    (p : Bool → E) (hp : ∀ j, p j ∈ frontier C) (hpne : p false ≠ p true)
    (σ : Bool → ℝ) (hσ : ∀ j, σ j ≠ 0)
    (hep : ∀ j, e j (p j) = ((0, σ j), 0))
    (U : Bool → Set E) (hU : ∀ j, IsOpen (U j)) (hpU : ∀ j, p j ∈ U j)
    (hS : ∀ j x, x ∈ U j → (x ∈ S ↔ (e j x).2 = 0))
    (D : Set ((ℝ × ℝ) × ℝ)) (V : Bool → Set ((ℝ × ℝ) × ℝ))
    (hV : ∀ j, IsOpen (V j)) (hpV : ∀ j, e j (p j) ∈ V j)
    (fyL : Disjoint (V false) (V true))
    (cW : ∀ j, frontier D ∩ V j = (e j '' frontier C) ∩ V j)
    (ε : Bool → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ (f : Bool → (ℝ × ℝ) → ℝ) (ψ : Bool → (ℝ × ℝ) → E)
      (W : Bool → Set E) (r : Bool → ℝ),
      (∀ j, Qo (f j) ∧ f j 0 = 1 ∧
        Qo (ψ j) ∧ Function.Injective (ψ j) ∧ ψ j 0 = p j ∧
        IsOpen (W j) ∧ p j ∈ W j ∧ W j ⊆ U j ∩ (e j) ⁻¹' V j ∧
        p (!j) ∉ W j ∧ r j ∈ Ioo 0 (ε j) ∧
        fF (ψ j) (base (r j)) ∧
        ψ j '' base (r j) ⊆ frontier C ∩ W j ∧
        (∀ x, e j (ψ j x) = ((x.1, σ j * f j x), x.2)) ∧
        (∀ x, A (ψ j x) = x.1) ∧
        (∀ x ∈ base (r j), ψ j x ∈ S ↔ x.2 = 0) ∧
        c8 (ℝ × ℝ) (ψ j '' base (r j)) (ψ j '' bgk (r j)) ∧
        (∀ T ⊆ base (r j),
          (frontier C ∩ W j) ∩ (fun x => ((e j x).1.1, (e j x).2)) ⁻¹' T = ψ j '' T) ∧
        (∃ O : Set E, IsOpen O ∧ p j ∈ O ∧ frontier C ∩ O ⊆ ψ j '' base (r j)) ∧
        ∀ t z : ℝ, t ≠ 0 → z ≠ 0 → |t| ≤ r j → |z| ≤ r j →
          cjn (ψ j) (frontier C) S
            (frontier C ∩ (S ∪ {x | A x = 0})) (p j) (p (!j)) A t z) ∧
      Disjoint (W false) (W true) ∧
      (∀ j, e j '' (ψ j '' base (r j)) ⊆ frontier D ∩ V j) ∧
      (∀ j, e (!j) (p (!j)) ∉ V j) ∧
      Disjoint (ψ false '' base (r false)) (ψ true '' base (r true)) ∧
      Disjoint (e false '' (ψ false '' base (r false)))
        (e true '' (ψ true '' base (r true))) ∧
      ∀ (k l : Bool) (a b : ℝ), |a| ≤ r false → |b| ≤ r true →
        Disjoint (ψ false '' dZ6 k a) (ψ true '' dZ6 l b) ∧
          Disjoint (e false '' (ψ false '' dZ6 k a))
            (e true '' (ψ true '' dZ6 l b)) := by
  classical
  obtain ⟨Q₀, Q₁, hQ₀, hQ₁, hpQ₀, hpQ₁, bQP⟩ := t2_separation hpne
  let Q : Bool → Set E := fun j => if j then Q₁ else Q₀
  have hQ (j : Bool) : IsOpen (Q j) := by
    cases j
    · exact hQ₀
    · exact hQ₁
  have hpQ (j : Bool) : p j ∈ Q j := by
    cases j
    · exact hpQ₀
    · exact hpQ₁
  have iaO (j : Bool) : p j ≠ p (!j) := by
    cases j
    · exact hpne
    · exact hpne.symm
  let U' : Bool → Set E := fun j => (U j ∩ Q j) ∩ (e j) ⁻¹' V j
  have hU' (j : Bool) : IsOpen (U' j) :=
    ((hU j).inter (hQ j)).inter ((hV j).preimage (e j).continuous)
  have dAL (j : Bool) : p j ∈ U' j := ⟨⟨hpU j, hpQ j⟩, hpV j⟩
  have hlocal := fun j : Bool =>
    acMA H hC (e j) A (ju j)
      (hp j) (iaO j) (hσ j) (hep j) (hU' j) (dAL j)
      (fun x hx => hS j x hx.1.1) (hε j)
  choose f ψ W r hf hfzero hψ hinj aV4 hW hpW hWsub abZ hr
    hPL hbase aae dJW awY hball aAt bUS afR using hlocal
  have hWQ (j : Bool) : W j ⊆ Q j := fun x hx => (hWsub j hx).1.2
  have iJ6 : Disjoint (W false) (W true) := bQP.mono (hWQ false) (hWQ true)
  have hsource (j : Bool) : ψ j '' base (r j) ⊆ W j :=
    fun x hx => (hbase j hx).2
  have htarget (j : Bool) : e j '' (ψ j '' base (r j)) ⊆ frontier D ∩ V j := by
    rintro _ ⟨x, hx, rfl⟩
    exact (cW j).symm.subset
      ⟨⟨x, (hbase j hx).1, rfl⟩, (hWsub j (hbase j hx).2).2⟩
  have njO (j : Bool) : e j '' (ψ j '' base (r j)) ⊆ V j :=
    fun x hx => (htarget j hx).2
  have acMB (j : Bool) : e (!j) (p (!j)) ∉ V j := by
    cases j
    · intro hx
      exact disjoint_left.mp fyL hx (hpV true)
    · intro hx
      exact disjoint_left.mp fyL (hpV false) hx
  refine ⟨f, ψ, W, r, ?_, iJ6, htarget, acMB,
    iJ6.mono (hsource false) (hsource true),
    fyL.mono (njO false) (njO true), ?_⟩
  · intro j
    refine ⟨hf j, hfzero j, hψ j, hinj j, aV4 j, hW j, hpW j, ?_,
      abZ j, hr j, hPL j, hbase j, aae j, dJW j, awY j,
      hball j, aAt j, bUS j, afR j⟩
    intro x hx
    exact ⟨(hWsub j hx).1.1, (hWsub j hx).2⟩
  · intro k l a b ha hb
    exact acMC ψ e r (fun j => (hr j).1.le)
      W V iJ6 fyL hsource njO k l ha hb
end Geometry.SimplicialComplex
end
section
open Set
namespace wZ
noncomputable def depth (L : ℝ) (p : ℝ × ℝ) : ℝ :=
  min (min p.1 p.2) (min (L - p.1) (L - p.2))
theorem f87 (L : ℝ) : Qo (depth L) := by
  unfold depth
  fun_prop
theorem arO {L d : ℝ} {p : ℝ × ℝ} :
    p ∈ m9 L d ↔ depth L p ∈ Icc (-d) d := by
  constructor
  · intro hp
    rcases hp with ⟨⟨hx, hy⟩, hinner⟩
    refine ⟨le_min (le_min hx.1 hy.1)
      (le_min (by linarith [hx.2]) (by linarith [hy.2])), ?_⟩
    by_contra hn
    have h : d < depth L p := lt_of_not_ge hn
    have aae := lt_min_iff.mp h
    have hxy := lt_min_iff.mp aae.1
    have hxy' := lt_min_iff.mp aae.2
    exact hinner ⟨⟨hxy.1, by linarith [hxy'.1]⟩,
      ⟨hxy.2, by linarith [hxy'.2]⟩⟩
  · rintro ⟨nW, apz⟩
    have aae := le_min_iff.mp nW
    have hxy := le_min_iff.mp aae.1
    have hxy' := le_min_iff.mp aae.2
    refine ⟨⟨⟨hxy.1, by linarith [hxy'.1]⟩,
      ⟨hxy.2, by linarith [hxy'.2]⟩⟩, ?_⟩
    intro hinner
    have h : d < depth L p := lt_min
      (lt_min hinner.1.1 hinner.2.1)
      (lt_min (by linarith [hinner.1.2]) (by linarith [hinner.2.2]))
    exact (not_lt_of_ge apz) h
theorem acOg (L : ℝ) (i : Fin 4) (p : ℝ × ℝ) :
    depth L (bNI L i p) = depth L p := by
  fin_cases i <;>
    simp [depth, bNI, sub_sub_cancel, min_comm, min_left_comm]
theorem acOh {L s t : ℝ} (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) :
    depth L (aZk L (s, t)) = t := by
  have hu := nke ht hs
  have htd : t ≤ L - t := by linarith [le_abs_self t, abs_nonneg t]
  change min (min (coordinate L s t) t)
    (min (L - coordinate L s t) (L - t)) = t
  rw [min_eq_right hu.1]
  exact min_eq_left (le_min (by linarith [hu.2]) htd)
theorem bpu {L t : ℝ} (hL : 0 < L) (ht : 4 * |t| < L)
    (z : AddCircle (4 * L)) : depth L (aen L hL (z, t)) = t := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  let r : ℝ := AddCircle.equivIco (4 * L) 0 z
  have hr : r ∈ Icc 0 (4 * L) := by
    have h := (AddCircle.equivIco (4 * L) 0 z).property
    exact ⟨h.1, by simpa only [zero_add] using h.2.le⟩
  have nkf : (r : AddCircle (4 * L)) = z := AddCircle.coe_equivIco
  obtain ⟨i, s, hs, he⟩ := i37 hr
  rw [← nkf, bBr hL ht hr, he, dZo ht hs i,
    acOg]
  exact acOh ht hs
end wZ
end
section
open Set
namespace wZ
theorem acNT {L d : ℝ} (oT : 4 * d < L)
    {p q : ℝ × ℝ} (hp : p ∈ rectangle L d) (hq : q ∈ rectangle L d)
    (i j : Fin 4) (he : bNI L i (aZk L p) =
      bNI L j (aZk L q)) :
    ((p.1 + (i.val : ℝ) * L : ℝ) : AddCircle (4 * L)) =
      ((q.1 + (j.val : ℝ) * L : ℝ) : AddCircle (4 * L)) := by
  have ht := rId oT hp hq i j he
  have htp : 4 * |p.2| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) oT
  have hp₀ := (rIe htp hp.1).mp
  have hpL := (rIf htp hp.1).mp
  have hq₀ := (rIe htp hq.1).mp
  have hqL := (rIf htp hq.1).mp
  have aap : coordinate L p.1 p.2 = coordinate L q.1 p.2 → p.1 = q.1 :=
    (gcb htp).injOn hp.1 hq.1
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  fin_cases i <;> fin_cases j <;> dsimp [bNI, aZk] at h₁ h₂ <;>
    rw [← ht] at h₁ h₂
  · congr 1
    simpa using aap h₁
  · have hp' := hpL h₁
    have hq' := hq₀ h₂.symm
    congr 1
    norm_num [hp', hq']
  · exfalso
    linarith [le_abs_self p.2, abs_nonneg p.2]
  · have hp' := hp₀ h₁
    have hq' := hqL (by linarith)
    simpa [hp', hq', show L + 3 * L = 4 * L by ring, AddCircle.coe_zero] using
      (AddCircle.coe_period                     (4 * L)).symm
  · have hp' := hp₀ h₂
    have hq' := hqL h₁.symm
    congr 1
    norm_num [hp', hq']
  · congr 1
    have h := aap h₂
    norm_num [h]
  · have hp' := hpL h₂
    have hq' := hq₀ (by linarith)
    congr 1
    norm_num [hp', hq']; ring
  · exfalso
    linarith [le_abs_self p.2, abs_nonneg p.2]
  · exfalso
    linarith [le_abs_self p.2, abs_nonneg p.2]
  · have hp' := hp₀ (by linarith)
    have hq' := hqL h₂.symm
    congr 1
    norm_num [hp', hq']; ring
  · congr 1
    have h := aap (by linarith)
    norm_num [h]
  · have hp' := hpL (by linarith)
    have hq' := hq₀ (by linarith)
    congr 1
    norm_num [hp', hq']; ring
  · have hp' := hpL (by linarith)
    have hq' := hq₀ h₁.symm
    simp [hp', hq', show L + 3 * L = 4 * L by ring]
  · exfalso
    linarith [le_abs_self p.2, abs_nonneg p.2]
  · have hp' := hp₀ (by linarith)
    have hq' := hqL (by linarith)
    congr 1
    norm_num [hp', hq']; ring
  · congr 1
    have h := aap (by linarith)
    norm_num [h]
theorem cVJ {L d : ℝ} (hL : 0 < L) (oT : 4 * d < L) :
    Function.Injective (fun p : AddCircle (4 * L) × Icc (-d) d =>
      aen L hL (p.1, p.2)) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have hrep (z : AddCircle (4 * L)) :
      ∃ s ∈ Icc (0 : ℝ) (4 * L), (s : AddCircle (4 * L)) = z := by
    let s := AddCircle.equivIco (4 * L) 0 z
    exact ⟨s, ⟨s.property.1, by simpa only [zero_add] using s.property.2.le⟩,
      AddCircle.coe_equivIco⟩
  intro p q he
  obtain ⟨s, hs, hsp⟩ := hrep p.1
  obtain ⟨t, ht, htq⟩ := hrep q.1
  have htp : 4 * |(p.2 : ℝ)| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr p.2.property) (by norm_num)) oT
  have htq' : 4 * |(q.2 : ℝ)| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr q.2.property) (by norm_num)) oT
  have z8 : aRz L (s, p.2) = aRz L (t, q.2) := by
    rw [← bBr hL htp hs, ← bBr hL htq' ht, hsp, htq]
    exact he
  obtain ⟨i, a, ha, b56⟩ := i37 hs
  obtain ⟨j, b, hb, a2E⟩ := i37 ht
  have hp' : (a, (p.2 : ℝ)) ∈ rectangle L d := ⟨ha, p.2.property⟩
  have hq' : (b, (q.2 : ℝ)) ∈ rectangle L d := ⟨hb, q.2.property⟩
  have alH : bNI L i (aZk L (a, p.2)) =
      bNI L j (aZk L (b, q.2)) := by
    rw [← dZo htp ha i, ← dZo htq' hb j,
      ← b56, ← a2E]
    exact z8
  have agL := acNT oT hp' hq' i j alH
  change ((a + (i.val : ℝ) * L : ℝ) : AddCircle (4 * L)) =
    ((b + (j.val : ℝ) * L : ℝ) : AddCircle (4 * L)) at agL
  rw [← b56, ← a2E, hsp, htq] at agL
  exact Prod.ext agL (Subtype.ext
    (rId oT hp' hq' i j alH))
end wZ
end
section
open Set
namespace aJT
theorem rF2 {a b c d r : ℝ} (hab : a < b) (hcd : c < d) :
    aZl a b c d r = c ↔ r = a := by
  constructor
  · intro h
    apply (f72 hab hcd).injective
    exact h.trans (eg7 hab).1.symm
  · rintro rfl
    exact (eg7 hab).1
theorem rF3 {a b c d r : ℝ} (hab : a < b) (hcd : c < d) :
    aZl a b c d r = d ↔ r = b := by
  constructor
  · intro h
    apply (f72 hab hcd).injective
    exact h.trans (eg7 hab).2.symm
  · rintro rfl
    exact (eg7 hab).2
theorem niN {a b : ℕ → ℝ}
    (ha : StrictAnti a) (hb : StrictAnti b)
    (e : ∀ n, shell (a (n + 1)) (a n) ≃ₜ shell (b (n + 1)) (b n))
    (he : ∀ n (x : shell (a (n + 1)) (a n)),
      ‖(e n x : ℝ × ℝ)‖ = aZl (a (n + 1)) (a n) (b (n + 1)) (b n) ‖(x : ℝ × ℝ)‖)
    (n m : ℕ) (x : shell (a (n + 1)) (a n)) :
    (x : ℝ × ℝ) ∈ shell (a (m + 1)) (a m) ↔
      (e n x : ℝ × ℝ) ∈ shell (b (m + 1)) (b m) := by
  have o9 : ‖(x : ℝ × ℝ)‖ = a n ↔ ‖(e n x : ℝ × ℝ)‖ = b n := by
    rw [he]
    exact (rF3 (ha (Nat.lt_succ_self n))
      (hb (Nat.lt_succ_self n))).symm
  have hinner : ‖(x : ℝ × ℝ)‖ = a (n + 1) ↔ ‖(e n x : ℝ × ℝ)‖ = b (n + 1) := by
    rw [he]
    exact (rF2 (ha (Nat.lt_succ_self n))
      (hb (Nat.lt_succ_self n))).symm
  change ‖(x : ℝ × ℝ)‖ ∈ Icc (a (m + 1)) (a m) ↔
    ‖(e n x : ℝ × ℝ)‖ ∈ Icc (b (m + 1)) (b m)
  rw [ha.gZX x.property, hb.gZX (e n x).property,
    o9, hinner]
theorem niO {a b : ℕ → ℝ} (ha : StrictAnti a)
    (e : ∀ n, shell (a (n + 1)) (a n) ≃ₜ shell (b (n + 1)) (b n))
    (hinner : ∀ n (x : shell (a (n + 1)) (a n)), ‖(x : ℝ × ℝ)‖ = a (n + 1) →
      (e n x : ℝ × ℝ) = (b (n + 1) / a (n + 1)) • (x : ℝ × ℝ))
    (o9 : ∀ n (x : shell (a (n + 1)) (a n)), ‖(x : ℝ × ℝ)‖ = a n →
      (e n x : ℝ × ℝ) = (b n / a n) • (x : ℝ × ℝ))
    (n m : ℕ) (x : ℝ × ℝ) (hn : x ∈ shell (a (n + 1)) (a n))
    (hm : x ∈ shell (a (m + 1)) (a m)) :
    (e n ⟨x, hn⟩ : ℝ × ℝ) = e m ⟨x, hm⟩ := by
  rcases (ha.gZX hn).mp hm with heq | ⟨hi, hr⟩ | ⟨hi, hr⟩
  · subst m
    rfl
  · have hr' : ‖x‖ = a (m + 1) := hr.trans (congrArg a hi).symm
    rw [o9 n ⟨x, hn⟩ hr, hinner m ⟨x, hm⟩ hr']
    change (b n / a n) • x = (b (m + 1) / a (m + 1)) • x
    rw [hi]
  · have hr' : ‖x‖ = a m := hr.trans (congrArg a hi)
    rw [hinner n ⟨x, hn⟩ hr, o9 m ⟨x, hm⟩ hr']
    change (b (n + 1) / a (n + 1)) • x = (b m / a m) • x
    rw [hi]
theorem niP {a b : ℕ → ℝ} {c d : ℝ}
    (ha : StrictAnti a) (hb : StrictAnti b) (hc : ∀ n, c < a n) (hd : ∀ n, d < b n)
    (e : ∀ n, shell (a (n + 1)) (a n) ≃ₜ shell (b (n + 1)) (b n))
    (he : ∀ n (x : shell (a (n + 1)) (a n)),
      ‖(e n x : ℝ × ℝ)‖ = aZl (a (n + 1)) (a n) (b (n + 1)) (b n) ‖(x : ℝ × ℝ)‖)
    (n : ℕ) (x : shell (a (n + 1)) (a n)) :
    ‖(x : ℝ × ℝ)‖ ∈ Ioo c (a 0) ↔ ‖(e n x : ℝ × ℝ)‖ ∈ Ioo d (b 0) := by
  have rF4 : c < ‖(x : ℝ × ℝ)‖ := (hc (n + 1)).trans_le x.property.1
  have rF5 : d < ‖(e n x : ℝ × ℝ)‖ := (hd (n + 1)).trans_le (e n x).property.1
  by_cases hn : n = 0
  · subst n
    have hmono := f72 (ha (Nat.lt_succ_self 0)) (hb (Nat.lt_succ_self 0))
    have j6 := (eg7 (c := b 1) (d := b 0) (ha (Nat.lt_succ_self 0))).2
    constructor
    · intro hx
      refine ⟨rF5, ?_⟩
      calc
        ‖(e 0 x : ℝ × ℝ)‖ =
            aZl (a 1) (a 0) (b 1) (b 0) ‖(x : ℝ × ℝ)‖ := he 0 x
        _ < aZl (a 1) (a 0) (b 1) (b 0) (a 0) := hmono hx.2
        _ = b 0 := j6
    · intro hx
      refine ⟨rF4, ?_⟩
      apply hmono.lt_iff_lt.mp
      calc
        aZl (a 1) (a 0) (b 1) (b 0) ‖(x : ℝ × ℝ)‖ =
            ‖(e 0 x : ℝ × ℝ)‖ := (he 0 x).symm
        _ < b 0 := hx.2
        _ = aZl (a 1) (a 0) (b 1) (b 0) (a 0) := j6.symm
  · exact iff_of_true
      ⟨rF4, x.property.2.trans_lt (ha (Nat.pos_of_ne_zero hn))⟩
      ⟨rF5, (e n x).property.2.trans_lt (hb (Nat.pos_of_ne_zero hn))⟩
end aJT
end
section
open Set
namespace Set
variable {E F : Type*}
  [Qa E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qe ℝ F] [FiniteDimensional ℝ F]
theorem ac1d {ι : Type*} [Finite ι]
    (S : ι → Set E) (T : ι → Set F)
    (d : ι → Bool → Set E) (D : ι → Bool → Set F)
    (a : Bool → E) (A : Bool → F) (c : ι → Bool → E) (C : ι → Bool → F)
    (hS : ∀ i, c8 ℝ (S i) {a false, a true})
    (hT : ∀ i, c8 ℝ (T i) {A false, A true})
    (hSi : Pairwise (fun i j => S i ∩ S j = {a false, a true}))
    (hTi : Pairwise (fun i j => T i ∩ T j = {A false, A true}))
    (hd : ∀ i j, c8 ℝ (d i j) {a j, c i j})
    (hD : ∀ i j, c8 ℝ (D i j) {A j, C i j})
    (hds : ∀ i j, d i j ⊆ S i) (hDt : ∀ i j, D i j ⊆ T i)
    (ha : a false ≠ a true) (hA : A false ≠ A true)
    (hac : ∀ i j, a j ≠ c i j) (hAC : ∀ i j, A j ≠ C i j)
    (hdis : ∀ i, Disjoint (d i false) (d i true))
    (bc2 : ∀ i, Disjoint (D i false) (D i true))
    (e : ∀ i j, d i j ≃ₜ D i j) (he : ∀ i j, (e i j).f8)
    (hea : ∀ i j, (e i j ⟨a j, (hd i j).1 (Or.inl rfl)⟩ : F) = A j)
    (hec : ∀ i j, (e i j ⟨c i j, (hd i j).1 (Or.inr rfl)⟩ : F) = C i j) :
    ∃ H : (⋃ i, S i) ≃ₜ (⋃ i, T i), H.f8 ∧
      (∀ i j (x : d i j),
        (H ⟨x, mem_iUnion.mpr ⟨i, hds i j x.property⟩⟩ : F) = e i j x) ∧
      (∀ i (x : ⋃ i, S i), (x : E) ∈ S i ↔ (H x : F) ∈ T i) ∧
      (∀ x : ⋃ i, S i, (H x : F) = A false ↔ (x : E) = a false) ∧
      (∀ x : ⋃ i, S i, (H x : F) = A true ↔ (x : E) = a true) := by
  classical
  choose f hf aas _ rP using fun i =>
    (hS i).mYU
      (d i) (D i) a (c i) A (C i) (hT i) (hd i) (hD i) (hds i) (hDt i)
      ha hA (hac i) (hAC i) (hdis i) (bc2 i) (e i) (he i) (hea i) (hec i)
  obtain ⟨H, hH, bNs, aiE, haH, hbH⟩ :=
    ac39 S T
      (fun i => hds i false ((hd i false).1 (Or.inl rfl)))
      (fun i => hds i true ((hd i true).1 (Or.inl rfl)))
      hSi hTi f hf (fun i => rP i false) (fun i => rP i true)
  refine ⟨H, hH, ?_, aiE, haH, hbH⟩
  intro i j x
  exact (bNs i ⟨x, hds i j x.property⟩).trans
    (congrArg (fun y : T i => (y : F)) (aas i j x))
end Set
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acYL
    {B T d b U R : Set E} {upper : E → ℝ} (j4 : ∀ x ∈ B, 0 ≤ upper x)
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (hd : c8 (ℝ × ℝ) d b) (aiW : d ⊆ {x | A x = 0})
    (hcap : d ∩ T = b) (v : E) (hv : A.linear v = 1)
    (Q : SimplicialComplex ℝ E) (hQ : Q.faces.Finite) (hQd : Disjoint d Q.space)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R)
    (hdR : Disjoint d R)
    (aVp : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (C p : E) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1)
    (hU : IsOpen U) (hdU : d ⊆ U) :
    ∃ (r : E → ℝ) (p : E), fF r d ∧ p ∈ d \ b ∧
      (∀ x ∈ d, r x ∈ Icc (2 / 3) 1 ∧ (r x = 1 ↔ x ∈ b)) ∧
      r p = 2 / 3 ∧ (∀ x ∈ d, r x = 2 / 3 ↔ x = p) ∧
      ∃ g : E → ℝ, fF g T ∧ (∀ x, 0 ≤ g x) ∧
        EqOn g r d ∧ (∀ x ∈ Q.space, g x = 0) ∧ (∀ x ∈ R, g x = 0) ∧
        (∀ x, x ∉ U → g x = 0) ∧
        (∀ x (hx : x ∈ B), g (C ⟨(x, upper x), hx, j4 x hx, le_rfl⟩) = 0) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∃ H : Icc (-ε) ε → E ≃ₜ E,
          (∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
            fF (H t : E → E) L.space) ∧
          Qo (fun p : Icc (-ε) ε × E => H p.1 p.2) ∧
          Qo (fun p : Icc (-ε) ε × E => (H p.1).symm p.2) ∧
          (∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v) ∧
          ∀ t : Icc (-ε) ε,
            (∀ x ∈ R, H t x = x) ∧
            fF (H t : E → E) d ∧
            fF (H t : E → E) T ∧
            (∀ x ∈ d, A (H t x) = (t : ℝ) * r x) ∧
            c8 (ℝ × ℝ) (H t '' d) (H t '' b) ∧
            (0 < (t : ℝ) →
              (∀ c : ℝ, c < (t : ℝ) * (2 / 3) ∨ (t : ℝ) < c →
                (H t '' d) ∩ {x | A x = c} = ∅) ∧
              (H t '' d) ∩ {x | A x = (t : ℝ) * (2 / 3)} = {H t p} ∧
              (H t '' d) ∩ {x | A x = (t : ℝ)} = H t '' b ∧
              ∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
                c8 (ℝ × ℝ) ((H t '' d) ∩ {x | A x ≤ (t : ℝ) * a})
                  ((H t '' d) ∩ {x | A x = (t : ℝ) * a})) ∧
            (∀ c : ℝ, ((H t '' d) ∩ {x | A x = c}) ∩
              ((H t '' T) ∩ {x | A x = c}) = (H t '' b) ∩ {x | A x = c}) ∧
            ∀ c : ℝ,
              ∃ L : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g x) (upper x)} ≃ₜ
                  ((H t '' T) ∩ {x | A x = c} : Set E), L.f8 ∧
                (∀ x : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g x) (upper x)},
                  (L x : E) ∈ R ↔ upper x = c) ∧
                ∀ x : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g x) (upper x)},
                  ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
                    (p : E × ℝ).1 = (x : E) ∧ (L x : E) = H t (C p) ∧
                    ((t : ℝ) * g x = c ↔ (p : E × ℝ).2 = 0) ∧
                    (upper x = c ↔ (p : E × ℝ).2 = upper x) := by
  obtain ⟨W, hW, hWs⟩ := Q.a8k J hQ hJ
  have hWd : Disjoint d W.space := by
    rw [hWs, hJR]
    exact hQd.union_right hdR
  obtain ⟨f, aeh, r, p, hr, hp, hmin, hpmin, bFW, g, hgT, hgn, hgr,
      hgW, hgU, ε, hε, H, ahv, hc, hci, oA, hall⟩ :=
    hC.acSK j4 A ju hd aiW hcap v hv W hW hWd hU hdU
  have hgR (x : E) (hx : x ∈ R) : g x = 0 :=
    hgW x (hWs.symm.subset (Or.inr (hJR.symm.subset hx)))
  have hfix (t : Icc (-ε) ε) (x : E) (hx : x ∈ R) : H t x = x := by
    rw [oA, hgR x hx, mul_zero, zero_smul, add_zero]
  have hgtop (x : E) (hx : x ∈ B) :
      g (C ⟨(x, upper x), hx, j4 x hx, le_rfl⟩) = 0 :=
    hgR _ ((aVp _).mpr rfl)
  have cFp (x : E) (hx : x ∈ B) : g (f (x, 0)) = g x :=
    congrArg g ((aeh ⟨(x, 0), hx, le_rfl, j4 x hx⟩).symm.trans (acR _ rfl))
  have i4W (x : E) (hx : x ∈ B) : g (f (x, upper x)) = 0 := by
    rw [← aeh ⟨(x, upper x), hx, j4 x hx, le_rfl⟩]
    exact hgtop x hx
  refine ⟨r, p, hr, hp, hmin, hpmin, bFW, g, hgT, hgn, hgr,
    fun x hx => hgW x (hWs.symm.subset (Or.inl hx)), hgR, hgU, hgtop,
    ε, hε, H, ahv, hc, hci, oA, fun t => ?_⟩
  obtain ⟨hHd, hHT, e5K, hball, eky, hinter, ao2⟩ := hall t
  refine ⟨hfix t, hHd, hHT, e5K, hball, eky, hinter, fun c => ?_⟩
  obtain ⟨L, hL, hLp⟩ := ao2 c
  have hdomain : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g (f (x, 0)))
      (upper x + (t : ℝ) * g (f (x, upper x)))} =
      {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g x) (upper x)} := by
    ext x
    by_cases hx : x ∈ B
    · simp only [mem_ofPred_eq, hx, true_and, cFp x hx, i4W x hx,
        mul_zero, add_zero]
    · simp only [mem_ofPred_eq, hx, false_and]
  let G := (Homeomorph.setCongr hdomain.symm).trans (L.trans (Homeomorph.setCongr rfl))
  have hGp (x : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g x) (upper x)}) :
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).1 = (x : E) ∧ (G x : E) = H t (C p) ∧
        ((t : ℝ) * g x = c ↔ (p : E × ℝ).2 = 0) ∧
        (upper x = c ↔ (p : E × ℝ).2 = upper x) := by
    obtain ⟨p, aVK, anH, dvN, jw⟩ := hLp ⟨x, hdomain.symm ▸ x.property⟩
    exact ⟨p, aVK, anH, by simpa only [cFp x x.property.1] using dvN,
      by simpa only [i4W x x.property.1, mul_zero, add_zero] using jw⟩
  refine ⟨G, hL.setCongr hdomain rfl, ?_, hGp⟩
  intro x
  obtain ⟨p, aVK, anH, _, jw⟩ := hGp x
  have hmem : H t (C p) ∈ R ↔ (C p : E) ∈ R := by
    constructor
    · intro hx
      have heq : H t (C p) = C p := (H t).injective (hfix t _ hx)
      exact heq ▸ hx
    · intro hx
      rwa [hfix t _ hx]
  rw [anH, hmem, aVp, aVK]
  exact jw.symm
end Homeomorph
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acYM
    {B T d b U : Set E} {upper : E → ℝ} (j4 : ∀ x ∈ B, 0 ≤ upper x)
    (du3 : fF upper B)
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (hd : c8 (ℝ × ℝ) d b) (aiW : d ⊆ {x | A x = 0})
    (q : b) (hqB : (q : E) ∈ B) (ajO : upper q = 0)
    (hpos : ∀ x ∈ B, x ≠ q → 0 < upper x)
    (hcap : d ∩ T = b) (v : E) (hv : A.linear v = 1)
    (Q : SimplicialComplex ℝ E) (hQ : Q.faces.Finite)
    (hQd : d ∩ Q.space ⊆ {(q : E)}) (hU : IsOpen U) (hdU : d ⊆ U) :
    ∃ r : E → ℝ, fF r d ∧
      (∀ x ∈ d, r x ∈ Icc 0 2 ∧ (r x = 0 ↔ x = q)) ∧
      (∃ p ∈ b, r p = 2 ∧ ∀ x ∈ d, r x = 2 ↔ x = p) ∧
      (∀ x ∈ d,
        (0 < r x → x ∈ closure (d ∩ {y | r y < r x})) ∧
          (r x < 2 → x ∈ closure (d ∩ {y | r x < r y}))) ∧
      (∀ a : ℝ, a ∈ Ioo 0 2 →
        c8 ℝ (b ∩ {x | r x ≤ a}) (b ∩ {x | r x = a})) ∧
      (∀ a : ℝ, a ∈ Ioo 0 2 →
        c8 ℝ (b ∩ {x | a ≤ r x}) (b ∩ {x | r x = a})) ∧
      ∃ g : E → ℝ, fF g T ∧ (∀ x, 0 ≤ g x) ∧
        EqOn g r d ∧ (∀ x ∈ Q.space, g x = 0) ∧ (∀ x, x ∉ U → g x = 0) ∧
        (∀ x (hx : x ∈ B), g (C ⟨(x, upper x), hx, j4 x hx, le_rfl⟩) = 0) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∃ H : Icc (-ε) ε → E ≃ₜ E,
          (∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
            fF (H t : E → E) L.space) ∧
          Qo (fun p : Icc (-ε) ε × E => H p.1 p.2) ∧
          Qo (fun p : Icc (-ε) ε × E => (H p.1).symm p.2) ∧
          (∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v) ∧
          ∀ t : Icc (-ε) ε,
            fF (H t : E → E) d ∧
            fF (H t : E → E) T ∧
            c8 (ℝ × ℝ) (H t '' d) (H t '' b) ∧
            ((t : ℝ) ≠ 0 → ∀ a : ℝ, a ∈ Ioo 0 2 →
              c8 ℝ ((H t '' d) ∩ {x | A x = (t : ℝ) * a})
                ((H t '' b) ∩ {x | A x = (t : ℝ) * a})) ∧
            (∀ c : ℝ, ((H t '' d) ∩ {x | A x = c}) ∩
                ((H t '' T) ∩ {x | A x = c}) = (H t '' b) ∩ {x | A x = c}) ∧
            ∀ c : ℝ,
              ∃ L : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g x) (upper x)} ≃ₜ
                  ((H t '' T) ∩ {x | A x = c} : Set E), L.f8 ∧
                ∀ x : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g x) (upper x)},
                  ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
                    (p : E × ℝ).1 = (x : E) ∧ (L x : E) = H t (C p) ∧
                    ((t : ℝ) * g x = c ↔ (p : E × ℝ).2 = 0) ∧
                    (upper x = c ↔ (p : E × ℝ).2 = upper x) := by
  obtain ⟨u, J, _, _, hu, hJ, hJs, _, _, bCu⟩ :=
    hC.acTh du3 j4 A ju acR hqB ajO hpos
  obtain ⟨R, hR, hRs⟩ := Q.a8k J hQ hJ
  have hRd : d ∩ R.space ⊆ {(q : E)} := by
    intro x hx
    rcases (show x ∈ Q.space ∪ J.space from hRs ▸ hx.2) with hxQ | hxJ
    · exact hQd ⟨hx.1, hxQ⟩
    · exact bCu ▸ And.intro hxJ (aiW hx.1)
  obtain ⟨f, aeh, r, hr, hmin, hmax, ajv, aQe, fzl, g, hgT, hgn, hgr, hgR, hgU,
      ε, hε, H, ahv, hc, hci, oA, hall⟩ :=
    hC.acSq
      j4 A ju hd aiW
      q hcap v hv R hR hRd hU hdU
  have hgtop (x : E) (hx : x ∈ B) :
      g (C ⟨(x, upper x), hx, j4 x hx, le_rfl⟩) = 0 := by
    apply hgR
    rw [hRs]
    exact Or.inr (hJs.symm ▸ (show
      (C ⟨(x, upper x), hx, j4 x hx, le_rfl⟩ : E) ∈ u '' B from ⟨x, hx, hu x hx⟩))
  have cFp (x : E) (hx : x ∈ B) : g (f (x, 0)) = g x := by
    have hfx : f (x, 0) = x :=
      (aeh ⟨(x, 0), hx, le_rfl, j4 x hx⟩).symm.trans (acR _ rfl)
    exact congrArg g hfx
  have i4W (x : E) (hx : x ∈ B) : g (f (x, upper x)) = 0 := by
    rw [← aeh ⟨(x, upper x), hx, j4 x hx, le_rfl⟩]
    exact hgtop x hx
  refine ⟨r, hr, hmin, hmax, ajv, aQe, fzl, g, hgT, hgn, hgr, ?_, hgU, hgtop,
    ε, hε, H, ahv, hc, hci, oA, fun t => ?_⟩
  · intro x hx
    exact hgR x (hRs.symm ▸ Or.inl hx)
  · obtain ⟨hHd, hHT, hball, eky, hinter, ao2⟩ := hall t
    refine ⟨hHd, hHT, hball, eky, hinter, fun c => ?_⟩
    obtain ⟨L, hL, hLp⟩ := ao2 c
    have hdomain : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g (f (x, 0)))
        (upper x + (t : ℝ) * g (f (x, upper x)))} =
        {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g x) (upper x)} := by
      ext x
      by_cases hx : x ∈ B
      · simp only [mem_ofPred_eq, hx, true_and, cFp x hx, i4W x hx,
          mul_zero, add_zero]
      · simp only [mem_ofPred_eq, hx, false_and]
    let G := (Homeomorph.setCongr hdomain.symm).trans (L.trans (Homeomorph.setCongr rfl))
    refine ⟨G, hL.setCongr hdomain rfl, fun x => ?_⟩
    obtain ⟨p, aVK, anH, dvN, jw⟩ := hLp ⟨x, hdomain.symm ▸ x.property⟩
    refine ⟨p, aVK, anH, ?_, ?_⟩
    · simpa only [cFp x x.property.1] using dvN
    · simpa only [i4W x x.property.1, mul_zero, add_zero] using jw
end Homeomorph
end
section
open Set Metric Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [Qh E]
  {ι κ : Type*} [Finite ι] [Nonempty ι] [Finite κ]
theorem acJd
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hz : (0 : E) ∈ K.vertices) (hint : (0 : E) ∈ interior K.space)
    (c : E ≃L[ℝ] (ι → ℝ)) (A : κ → E →ₗ[ℝ] ℝ)
    (mo : ∃ v : E, ∀ j, 0 < A j v) :
    c8 E
      ((K.jZ 0).space ∩ {x | ∀ j, 0 ≤ A j x})
      {x | x ∈ (K.jZ 0).space ∧ (∀ j, 0 ≤ A j x) ∧
        (x ∈ (K.link 0).space ∨ ∃ j, A j x = 0)} := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let L := K.link 0
  have hL : L.faces.Finite := bGT hK 0
  let N := hL.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ L.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hL.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  let F : Finset (E →ᵃ[ℝ] ℝ) := Finset.univ.image (fun j => (A j).toAffineMap)
  obtain ⟨R, hR, hRL, _, hRA⟩ :=
    L.bNi hL hN F
  have hlin := hRL.i4s
    (fun _ hs => cLt hs)
  have hrad : InjOn (NormedSpace.normalize : E → E) R.space :=
    K.ciF.mono hRL.aaN.subset
  let J := R.aNl hlin hrad
  have hJ : J.faces.Finite := cU2 hR hlin hrad
  have bpr : J.jZ 0 = J := R.rJk hlin hrad
  have a2e : (J.link 0).space = (K.link 0).space := by
    rw [show J.link 0 = R from R.kuT hlin hrad]
    exact hRL.aaN
  have dXS : (0 : E) ∈ interior (K.jZ 0).space := by
    obtain ⟨ε, hε, hsub⟩ := K.b3e hK hz
    have hV : interior K.space ∩ ball (0 : E) ε ⊆ (K.jZ 0).space :=
      fun _ hx => hsub ⟨interior_subset hx.1, hx.2⟩
    exact interior_maximal hV (isOpen_interior.inter isOpen_ball)
      ⟨hint, mem_ball_self hε⟩
  have hne : L.space.Nonempty := by
    obtain ⟨C, _, H, hC, _, hC0, _, _, _, fq, _⟩ :=
      K.kuU hK hz hint c
    obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr
      ⟨⟨0, interior_subset hC0⟩, hC.ne_univ⟩
    exact ⟨H.symm ⟨x, hC.isClosed.frontier_subset hx⟩,
      (fq _).mpr (by simpa only [H.apply_symm_apply] using hx)⟩
  have hJs : J.space = (K.jZ 0).space := by
    rw [R.coL hlin hrad (hRL.aaN.symm ▸ hne),
      hRL.aaN, ← fsy K hz]
    exact ((K.link 0).coL
      (fun _ hs => cLt hs) K.ciF hne).symm
  have hzJ : (0 : E) ∈ J.vertices := dJm hlin hrad
  have hJA (j : κ) : (J.link 0).aTV (A j).toAffineMap := by
    rw [show J.link 0 = R from R.kuT hlin hrad]
    exact hRA _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have akj := J.acQl
    hJ hzJ (hJs.symm ▸ dXS) c A hJA mo
  simpa only [bpr, hJs, a2e] using akj
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Homeomorph
theorem ku6 {X Y : Type*}
    [Qc X] [Qc Y] {s : Set X} {t : Set Y}
    (e : s ≃ₜ t) {f : X → Y} (hf : ∀ x : s, (e x : Y) = f x) : BijOn f s t := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · rw [← hf ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  · intro x hx y hy hxy
    have heq : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hf] using hxy
    exact congrArg Subtype.val (e.injective heq)
  · intro y hy
    refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
    rw [← hf, e.apply_symm_apply]
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acRv
    {B T d b k R : Set E} {upper g r : E → ℝ} {q : E}
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (aiW : d ⊆ {x | A x = 0}) (hcap : d ∩ T = b)
    (aVp : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (C p : E) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1)
    (H : E ≃ₜ E) (hfix : ∀ x ∈ R, H x = x)
    (hB : B = b ∪ k) (ayF : b ∩ k ⊆ {q}) (ajO : upper q = 0)
    (hgr : EqOn g r b) (hgk : ∀ x ∈ k, g x = 0)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKk : K.space = k)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R)
    {t a : ℝ} (ht : 0 < t) (hc : 0 < t * a)
    (tW : ∀ x ∈ b, a ≤ r x → t * a < upper x)
    (oT : c8 ℝ (b ∩ {x | t * a ≤ upper x})
      (b ∩ {x | upper x = t * a}))
    {L : {x : E | x ∈ B ∧ t * a ∈ Icc (t * g x) (upper x)} ≃ₜ
      ((H '' T) ∩ {x | A x = t * a} : Set E)} (hL : L.f8)
    (cjF : ∀ x : {x : E | x ∈ B ∧ t * a ∈ Icc (t * g x) (upper x)},
      (L x : E) ∈ R ↔ upper x = t * a)
    (hLp : ∀ x : {x : E | x ∈ B ∧ t * a ∈ Icc (t * g x) (upper x)},
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).1 = (x : E) ∧ (L x : E) = H (C p) ∧
        (t * g x = t * a ↔ (p : E × ℝ).2 = 0) ∧
        (upper x = t * a ↔ (p : E × ℝ).2 = upper x))
    {f : E → E} (aeh : ∀ x, (L x : E) = f x)
    (hball : c8 ℝ
      (((H '' d) ∩ {x | A x = t * a}) ∪
        f '' ((b ∩ {x | r x ≤ a}) ∩ {x | t * a ≤ upper x}))
      (f '' (b ∩ {x | upper x = t * a})))
    (i4v : (((H '' d) ∩ {x | A x = t * a}) ∪
        f '' ((b ∩ {x | r x ≤ a}) ∩ {x | t * a ≤ upper x})) ∩ R =
      f '' (b ∩ {x | upper x = t * a})) :
    ∃ F : ((T ∪ R) ∩ {x | A x = t * a} : Set E) ≃ₜ
        (((H '' (d ∪ T)) ∪ R) ∩ {x | A x = t * a} : Set E),
      F.f8 ∧
      (∀ x : (R ∩ {x | A x = t * a} : Set E),
        (F ⟨x, ⟨Or.inr x.property.1, x.property.2⟩⟩ : E) = x) ∧
      (∀ (p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)})
          (_hb : (p : E × ℝ).1 ∈ b) (hz : (p : E × ℝ).2 = t * a),
        (F ⟨C p, ⟨Or.inl (C p).property, (ju p).trans hz⟩⟩ : E) ∈
          ((H '' d) ∩ {x | A x = t * a}) ∪
            f '' ((b ∩ {x | r x ≤ a}) ∩ {x | t * a ≤ upper x})) ∧
      ∀ (x : E) (hxk : x ∈ k) (hxu : t * a ≤ upper x),
        ∃ z : ((T ∪ R) ∩ {x | A x = t * a} : Set E),
          (z : E) = C ⟨(x, t * a), hB.symm.subset (Or.inr hxk), hc.le, hxu⟩ ∧
          (F z : E) = f x := by
  let S₀ : Set E := {x | x ∈ B ∧ t * a ≤ upper x}
  let S₁ : Set E := {x | x ∈ B ∧ t * a ∈ Icc (t * g x) (upper x)}
  let u : Set E := b ∩ {x | t * a ≤ upper x}
  let j : Set E := (b ∩ {x | r x ≤ a}) ∩ {x | t * a ≤ upper x}
  let w : Set E := k ∩ {x | t * a ≤ upper x}
  let e : Set E := b ∩ {x | upper x = t * a}
  let Rc : Set E := R ∩ {x | A x = t * a}
  let cap : Set E := (H '' d) ∩ {x | A x = t * a}
  obtain ⟨hS₀, hS₁, huw, hjw⟩ :=
    acR4 hB ayF ajO hgr hgk ht hc
  have hw₀ : w ⊆ S₀ := subset_union_right.trans hS₀.symm.subset
  have hw₁ : w ⊆ S₁ := subset_union_right.trans hS₁.symm.subset
  have hu₀ : u ⊆ S₀ := subset_union_left.trans hS₀.symm.subset
  have hj₁ : j ⊆ S₁ := subset_union_left.trans hS₁.symm.subset
  have he₀ : e ⊆ S₀ := oT.1.trans hu₀
  obtain ⟨_, _, heJ⟩ := i4z tW
  have he₁ : e ⊆ S₁ := heJ.trans hj₁
  obtain ⟨L₀, hL₀, d00⟩ := hC.nkP A ju hc.le
  obtain ⟨f₀, hf₀, diw⟩ := hL₀
  have gfq := L₀.ku6 diw
  have i4A := L.ku6 aeh
  obtain ⟨f', hf', acR5⟩ := hL
  have hf : fF f S₁ :=
    hf'.congr (fun x hx => (acR5 ⟨x, hx⟩).symm.trans (aeh ⟨x, hx⟩))
  have hcopy := hf₀
  obtain ⟨N, hN, hNS, _⟩ := hcopy
  obtain ⟨W, hW, hWs⟩ := N.a2f K hN hK
  have hWw : W.space = w := by
    rw [hWs, hNS, hKk]
    ext x
    change ((x ∈ B ∧ t * a ≤ upper x) ∧ x ∈ k) ↔ x ∈ k ∧ t * a ≤ upper x
    exact ⟨fun hx => ⟨hx.2, hx.1.2⟩,
      fun hx => ⟨⟨hB.symm.subset (Or.inr hx.1), hx.2⟩, hx.1⟩⟩
  obtain ⟨Jc, hJc, i4x⟩ := J.co9 hJ A (t * a)
  have i4y : Jc.space = Rc := by rw [i4x, hJR]
  have aWG (x : S₀) : f₀ x ∈ Rc ↔ upper x = t * a := by
    have oW : A (f₀ x) = t * a := by
      rw [← diw]
      exact (L₀ x).property.2
    have hmem : f₀ x ∈ R ↔ t * a = upper x := by
      rw [← diw, d00, aVp]
    exact ⟨fun hx => (hmem.mp hx.1).symm,
      fun hx => ⟨hmem.mpr hx.symm, oW⟩⟩
  have a4L (x : S₁) : f x ∈ Rc ↔ upper x = t * a := by
    have oW : A (f x) = t * a := by rw [← aeh]; exact (L x).property.2
    have hmem : f x ∈ R ↔ upper x = t * a := by rw [← aeh]; exact cjF x
    exact ⟨fun hx => hmem.mp hx.1, fun hx => ⟨hmem.mpr hx, oW⟩⟩
  have ayt (x : E) (hx₀ : x ∈ S₀) (hx₁ : x ∈ S₁)
      (hxu : upper x = t * a) : f₀ x = f x := by
    obtain ⟨p, aVK, anH, _, jw⟩ := hLp ⟨x, hx₁⟩
    have hptop := jw.mp hxu
    have hpR : (C p : E) ∈ R :=
      (aVp p).mpr (hptop.trans (congrArg upper aVK).symm)
    have hCp : (C p : E) = f₀ x := by
      rw [← diw ⟨x, hx₀⟩, d00]
      exact congrArg (fun p => (C p : E))
        (Subtype.ext (Prod.ext aVK (hptop.trans hxu)))
    exact hCp.symm.trans ((hfix _ hpR).symm.trans (anH.symm.trans (aeh ⟨x, hx₁⟩)))
  have acR6 : Disjoint cap (f '' w) := by
    apply disjoint_left.mpr
    rintro y hy ⟨x, hx, rfl⟩
    have hmem : (L ⟨x, hw₁ hx⟩ : E) ∈ H '' d := by
      rw [aeh]
      exact hy.1
    have hinc := acR7 C ju acR aiW hcap H
      (fun x => (L x : E)) (fun x => by
        obtain ⟨p, hbase, hval, hlo, _⟩ := hLp x
        exact ⟨p, hbase, hval, hlo⟩) ⟨x, hw₁ hx⟩
    have hzero := (hinc.mp hmem).2
    rw [hgk x hx.1, mul_zero] at hzero
    exact hc.ne hzero
  have huR : (f₀ '' u) ∩ Rc = f₀ '' e := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxR⟩
      exact ⟨x, ⟨hx.1, (aWG ⟨x, hu₀ hx⟩).mp hxR⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem f₀ (oT.1 hx), (aWG ⟨x, he₀ hx⟩).mpr hx.2⟩
  have acR8 : cap ∪ f '' j ⊆ {x | A x = t * a} := by
    rintro y (hy | ⟨x, hx, rfl⟩)
    · exact hy.2
    · rw [← aeh ⟨x, hj₁ hx⟩]
      exact (L ⟨x, hj₁ hx⟩).property.2
  have acR9 : (cap ∪ f '' j) ∩ Rc = f '' e := by
    change (cap ∪ f '' j) ∩ (R ∩ {x | A x = t * a}) = f '' e
    rw [← inter_assoc, inter_eq_left.mpr (inter_subset_left.trans acR8)]
    exact i4v
  obtain ⟨G, hG, hGR, hGw, hGu⟩ :=
    hf₀.acSa hf gfq.injOn i4A.injOn
      hS₀ hS₁ huw hjw acR6 oT hball huR acR9
      (fun x hx => ayt x (he₀ hx) (he₁ hx) hx.2)
      (fun x hx => (aWG ⟨x, hw₀ hx⟩).trans (a4L ⟨x, hw₁ hx⟩).symm)
      (fun x hx hxR => ayt x (hw₀ hx) (hw₁ hx) ((aWG ⟨x, hw₀ hx⟩).mp hxR))
      W hW hWw Jc hJc i4y
  have hsource : (f₀ '' S₀) ∪ Rc = (T ∪ R) ∩ {x | A x = t * a} := by
    rw [gfq.image_eq]
    exact (union_inter_distrib_right T R _).symm
  have htarget : (cap ∪ f '' S₁) ∪ Rc = ((H '' (d ∪ T)) ∪ R) ∩ {x | A x = t * a} := by
    rw [i4A.image_eq, image_union]
    simp only [cap, Rc, union_inter_distrib_right]
  let F := (Homeomorph.setCongr hsource.symm).trans
    (G.trans (Homeomorph.setCongr htarget))
  refine ⟨F, hG.setCongr hsource htarget, fun x => hGR x, ?_, ?_⟩
  · intro p hpb hpz
    have hpu : (p : E × ℝ).1 ∈ u := ⟨hpb, hpz ▸ p.property.2.2⟩
    have hCp : (C p : E) ∈ f₀ '' u := by
      refine ⟨(p : E × ℝ).1, hpu, ?_⟩
      rw [← diw ⟨(p : E × ℝ).1, hu₀ hpu⟩, d00]
      exact congrArg (fun p => (C p : E)) (Subtype.ext (Prod.ext rfl hpz.symm))
    exact (hGu ⟨C p, Or.inl (image_mono hu₀ hCp)⟩).mp hCp
  · intro x hxk hxu
    let z : ((T ∪ R) ∩ {x | A x = t * a} : Set E) :=
      ⟨f₀ x, hsource.subset (Or.inl ⟨x, hw₀ ⟨hxk, hxu⟩, rfl⟩)⟩
    refine ⟨z, ?_, hGw ⟨x, hxk, hxu⟩⟩
    exact (diw ⟨x, hw₀ ⟨hxk, hxu⟩⟩).symm.trans (d00 _)
end Homeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
theorem acRl
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    {p : E} (hp : p ∈ K.vertices) (hconn : IsConnected (K.link p).space)
    (A : E →ᵃ[ℝ] ℝ)
    (hpres : aP9 (K.space ∩ {x | A x = A p}) 0)
    (ajv : p ∈ closure ((K.space ∩ {x | A x = A p}) \ {p}) →
      p ∈ closure (K.space ∩ {x | A x < A p}) ∧
        p ∈ closure (K.space ∩ {x | A p < A x}))
    (f : E → ℝ)
    (horder : ∀ x ∈ K.vertices, ∀ y ∈ K.vertices, A x < A y → f x < f y) :
    ((K.link p).lJ.pZ.induce
      {v : (K.link p).vertices | f (v : E) < f p}).Preconnected ∧
      ((K.link p).lJ.pZ.induce
        {v : (K.link p).vertices | f p < f (v : E)}).Preconnected := by
  obtain ⟨hn, hpos, hz⟩ :=
    K.acJH hK hpure k9 hp hconn A hpres ajv
  have ace := bGT hK p
  have cs7 := (K.link p).gSF
    ace (A - AffineMap.const ℝ E (A p)) (fun x => f x - f p)
    (by change IsPreconnected ((K.link p).space ∩ {x | 0 < A x - A p})
        simpa only [sub_pos] using hpos)
    (by intro x hx hxA
        change 0 < f x - f p
        exact sub_pos.mpr (horder p hp x hx.1 (sub_pos.mp hxA)))
    (by intro x hx hxA
        change f x - f p < 0
        exact sub_neg.mpr (horder x hx.1 p hp (sub_neg.mp hxA)))
    (by intro x hx hxA
        change x ∈ closure ((K.link p).space ∩ {y | 0 < A y - A p})
        simpa only [sub_pos] using
          (hz x ((K.link p).vertices_subset_space hx) (sub_eq_zero.mp hxA)).2)
  have mYH := (K.link p).gSF
    ace (AffineMap.const ℝ E (A p) - A) (fun x => f p - f x)
    (by change IsPreconnected ((K.link p).space ∩ {x | 0 < A p - A x})
        simpa only [sub_pos] using hn)
    (by intro x hx hxA
        change 0 < f p - f x
        exact sub_pos.mpr (horder x hx.1 p hp (sub_pos.mp hxA)))
    (by intro x hx hxA
        change f p - f x < 0
        exact sub_neg.mpr (horder p hp x hx.1 (sub_neg.mp hxA)))
    (by intro x hx hxA
        change x ∈ closure ((K.link p).space ∩ {y | 0 < A p - A y})
        simpa only [sub_pos] using
          (hz x ((K.link p).vertices_subset_space hx) (sub_eq_zero.mp hxA).symm).1)
  have g0l : {v : (K.link p).vertices | 0 < f p - f (v : E)} =
      {v : (K.link p).vertices | f (v : E) < f p} := by
    ext v
    change (0 < f p - f (v : E)) ↔ f (v : E) < f p
    exact sub_pos
  have g0m : {v : (K.link p).vertices | 0 < f (v : E) - f p} =
      {v : (K.link p).vertices | f p < f (v : E)} := by
    ext v
    change (0 < f (v : E) - f p) ↔ f p < f (v : E)
    exact sub_pos
  exact ⟨g0l ▸ mYH, g0m ▸ cs7⟩
theorem abOW
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (hconn : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (A : E →ᵃ[ℝ] ℝ)
    (hpres : ∀ c, aP9 (K.space ∩ {x | A x = c}) 0)
    (ajv : ∀ p ∈ K.space,
      p ∈ closure ((K.space ∩ {x | A x = A p}) \ {p}) →
        p ∈ closure (K.space ∩ {x | A x < A p}) ∧
          p ∈ closure (K.space ∩ {x | A p < A x})) :
    ∃ B : E →ᵃ[ℝ] ℝ, InjOn B K.vertices ∧
      (∀ x ∈ K.vertices, ∀ y ∈ K.vertices, A x < A y → B x < B y) ∧
      ∀ p ∈ K.vertices,
        ((K.link p).lJ.pZ.induce
          {v : (K.link p).vertices | B (v : E) < B p}).Preconnected ∧
          ((K.link p).lJ.pZ.induce
            {v : (K.link p).vertices | B p < B (v : E)}).Preconnected := by
  obtain ⟨L, δ, hδ, _, acRm⟩ :=
    (K.asy hK).acQ6 A
      (by norm_num : (0 : ℝ) < 1)
  obtain ⟨hB, horder⟩ := acRm (δ / 2) ⟨half_pos hδ.1, half_lt_self hδ.1⟩
  refine ⟨A + (δ / 2) • L.toAffineMap, hB, horder, ?_⟩
  intro p hp
  exact K.acRl hK hpure k9 hp
    (hconn p hp) A (hpres (A p)) (ajv p (K.vertices_subset_space hp))
      (A + (δ / 2) • L.toAffineMap) horder
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace ayp
private theorem acIO {a b c d : ℝ} (hab : a < b) (hcd : c < d) (r : ℝ) :
    aJT.aZl c d a b (aJT.aZl a b c d r) = r := by
  unfold aJT.aZl
  field_simp [(sub_pos.mpr hab).ne', (sub_pos.mpr hcd).ne']
  ring
private theorem rFL {u r : ℝ} (hr : 0 ≤ r) :
    |u| = r ↔ u = -r ∨ u = r := by
  constructor
  · intro h
    rcases le_total 0 u with hu | hu
    · exact Or.inr ((abs_of_nonneg hu).symm.trans h)
    · left
      have hn := (abs_of_nonpos hu).symm.trans h
      linarith
  · rintro (rfl | rfl) <;> simp only [abs_neg, abs_of_nonneg hr]
theorem iQh {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) :
    ∃ H : shell a b ≃ₜ shell c d, H.f8 ∧
      ∀ x : shell a b,
        ‖(H x : Ambient)‖ = aJT.aZl a b c d ‖(x : Ambient)‖ ∧
        (‖(x : Ambient)‖ = a → (H x : Ambient) = (c / a) • (x : Ambient)) ∧
        (‖(x : Ambient)‖ = b → (H x : Ambient) = (d / b) • (x : Ambient)) := by
  obtain ⟨e, he, z4⟩ := aJT.rFM ha hab hc hcd
  obtain ⟨g, hg, heg⟩ := he.symm
  obtain ⟨f, hf, hef⟩ := he
  have bX9 : MapsTo f (aJT.ab0 a b) (aJT.ab0 c d) := by
    intro p hp
    rw [← hef ⟨p, hp⟩]
    exact (e ⟨p, hp⟩).property
  have kmP : MapsTo g (aJT.ab0 c d) (aJT.ab0 a b) := by
    intro p hp
    rw [← heg ⟨p, hp⟩]
    exact (e.symm ⟨p, hp⟩).property
  have niQ (p : ℝ × ℝ) (hp : p ∈ aJT.ab0 a b) :
      (f p).2 = aJT.aZl a b c d p.2 := by
    rw [← hef ⟨p, hp⟩]
    exact (z4 _).1
  have rFN (p : ℝ × ℝ) (hp : p ∈ aJT.ab0 c d) :
      (g p).2 = aJT.aZl c d a b p.2 := by
    have h := (z4 (e.symm ⟨p, hp⟩)).1
    rw [e.apply_symm_apply] at h
    rw [← heg ⟨p, hp⟩, h, acIO hab hcd]
  have u6 (p : aJT.ab0 a b) :
      |(p : ℝ × ℝ).1| = (p : ℝ × ℝ).2 ↔
        |(e p : ℝ × ℝ).1| = (e p : ℝ × ℝ).2 := by
    rw [rFL (ha.le.trans p.property.1.1),
      rFL (hc.le.trans (e p).property.1.1)]
    exact or_congr (z4 p).2.1 (z4 p).2.2.1
  have niR (p : ℝ × ℝ) (hp : p ∈ aJT.ab0 a b)
      (hed : |p.1| = p.2) : |(f p).1| = (f p).2 := by
    rw [← hef ⟨p, hp⟩]
    exact (u6 ⟨p, hp⟩).mp hed
  have rFO (p : ℝ × ℝ) (hp : p ∈ aJT.ab0 c d)
      (hed : |p.1| = p.2) : |(g p).1| = (g p).2 := by
    rw [← heg ⟨p, hp⟩]
    apply (u6 (e.symm ⟨p, hp⟩)).mpr
    simpa only [e.apply_symm_apply] using hed
  have hleft : LeftInvOn g f (aJT.ab0 a b) := by
    intro p hp
    rw [← hef ⟨p, hp⟩, ← heg, e.symm_apply_apply]
  have hright : LeftInvOn f g (aJT.ab0 c d) := by
    intro p hp
    rw [← heg ⟨p, hp⟩, ← hef, e.apply_symm_apply]
  have cfj : MapsTo (lift f) (shell a b) (shell c d) :=
    fun _ hx => rFP bX9 niQ niR hx
  have a6r : MapsTo (lift g) (shell c d) (shell a b) :=
    fun _ hx => rFP kmP rFN rFO hx
  have hGF := rFQ bX9 niQ niR hleft
  have hFG := rFQ kmP rFN rFO hright
  obtain ⟨K, hK, hKs⟩ := kgH a (ha.trans hab)
  have akw : fF (lift f) (shell a b) := by
    rw [← hKs]
    exact a4T hf K hK hKs.subset
  have bhU : lift f '' shell a b = shell c d :=
    Subset.antisymm (image_subset_iff.mpr cfj)
      (fun y hy => ⟨lift g y, a6r hy, hFG hy⟩)
  obtain ⟨H, hH, anh⟩ := akw.akI hGF.injOn
  let G := H.trans (Homeomorph.setCongr bhU)
  have anu : G.f8 := ⟨lift f, akw, anh⟩
  refine ⟨G, anu, ?_⟩
  intro x
  have axV : (G x : Ambient) = lift f x := anh x
  refine ⟨axV ▸ norm_lift bX9 niQ niR x.property, ?_, ?_⟩
  · intro hx
    have aae (i : Fin 3) :
        (f (cNb i x)).1 = (c / a) * coordinate i x := by
      let p : aJT.ab0 a b := ⟨cNb i x,
        e5G x.property i⟩
      have h := (z4 p).2.2.2.1 hx
      rw [hef] at h
      exact congrArg Prod.fst h
    rw [axV]
    change ((_, _), _) = ((_, _), _)
    exact Prod.ext (Prod.ext (aae 0) (aae 1)) (aae 2)
  · intro hx
    have aae (i : Fin 3) :
        (f (cNb i x)).1 = (d / b) * coordinate i x := by
      let p : aJT.ab0 a b := ⟨cNb i x,
        e5G x.property i⟩
      have h := (z4 p).2.2.2.2 hx
      rw [hef] at h
      exact congrArg Prod.fst h
    rw [axV]
    change ((_, _), _) = ((_, _), _)
    exact Prod.ext (Prod.ext (aae 0) (aae 1)) (aae 2)
theorem niM {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) :
    ∃ H : shell a b ≃ₜ shell c d, H.f8 ∧
      (∀ x : shell a b,
        ‖(H x : Ambient)‖ = aJT.aZl a b c d ‖(x : Ambient)‖ ∧
        (‖(x : Ambient)‖ = a → (H x : Ambient) = (c / a) • (x : Ambient)) ∧
        (‖(x : Ambient)‖ = b → (H x : Ambient) = (d / b) • (x : Ambient))) ∧
      (a = c → b = d → ∀ x : shell a b, (H x : Ambient) = x) := by
  by_cases aap : a = c ∧ b = d
  · obtain ⟨rfl, rfl⟩ := aap
    obtain ⟨K, hK, hKs⟩ := kgH a (ha.trans hab)
    have href : (Homeomorph.refl (shell a b)).f8 :=
      ⟨id, ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ Ambient)⟩,
        fun _ => rfl⟩
    refine ⟨Homeomorph.refl _, href, ?_, fun _ _ _ => rfl⟩
    intro x
    change ‖(x : Ambient)‖ = aJT.aZl a b a b ‖(x : Ambient)‖ ∧ _
    rw [aJT.rFR hab]
    exact ⟨rfl, fun _ => by simp [div_self ha.ne'],
      fun _ => by simp [div_self (ha.trans hab).ne']⟩
  · obtain ⟨H, hH, z4⟩ := iQh ha hab hc hcd
    exact ⟨H, hH, z4, fun h₁ h₂ => False.elim (aap ⟨h₁, h₂⟩)⟩
end ayp
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem abEy [Qh E]
    (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices) (hAq : A q = 0)
    (hq : q ∈ closure ((K.space ∩ {x | A x = 0}) \ {q}))
    {β : ℝ} (hβ : 0 < β)
    (hreg : ∀ z ∈ K.vertices, z ≠ q → A z < 0 ∨ β < A z) :
    ∃ (upper : E → ℝ) (T R : Set E) (J : SimplicialComplex ℝ E)
      (G : {p : E × ℝ | p.1 ∈ K.space ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T),
      G.f8 ∧
      J.faces.Finite ∧ J.space = R ∧
      T ∪ R = K.space ∩ {x | A x ∈ Icc 0 β} ∧
      R ∩ {x | A x = 0} ⊆ {q} ∧
      (∀ p : {p : E × ℝ | p.1 ∈ K.space ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (upper p.1)},
        (G p : E) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1) ∧
      (∀ c ∈ Ioo 0 β, R ∩ {x | A x = c} =
        AffineMap.homothety q (c / β) '' ((K.jZ q).space ∩ {x | A x = β})) ∧
      (∀ c ∈ Ioo 0 β, (T ∩ R) ∩ {x | A x = c} =
        AffineMap.homothety q (c / β) '' ((K.link q).space ∩ {x | A x = β})) ∧
      fF upper (K.space ∩ {x | A x = 0}) ∧
      (∀ x ∈ K.space ∩ {x | A x = 0}, upper x ∈ Icc 0 β) ∧
      upper q = 0 ∧
      (∀ x ∈ K.space ∩ {x | A x = 0}, x ≠ q → 0 < upper x) ∧
      (T ⊆ K.space ∩ {x | A x ∈ Icc 0 β}) ∧
      (∀ p, A (G p) = (p : E × ℝ).2) ∧
      (∀ p : {p : E × ℝ | p.1 ∈ K.space ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).2 = 0 → (G p : E) = (p : E × ℝ).1) ∧
      K.space ∩ {x | A x = 0} ⊆ T := by
  classical
  let ι := {s : Finset E | s ∈ K.faces ∧ s.card = 3 ∧
    ∃ x ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0}, x ≠ q}
  have hfinite : {s : Finset E | s ∈ K.faces ∧ s.card = 3 ∧
      ∃ x ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0}, x ≠ q}.Finite :=
    hK.subset fun _ hs => hs.1
  let : Fintype ι := hfinite.fintype
  let B : ι → Set E := fun i => convexHull ℝ (i.val : Set E) ∩ {x | A x = 0}
  have hB : (⋃ i, B i) = K.space ∩ {x | A x = 0} :=
    K.acV8 hK hpure A hq
  choose S T H hH apj hsource hbound hbase hdown htarget ju acR bJg u6
    mo using
    fun i : ι => K.acTd A hqK hAq hβ hreg
      i.property.1 i.property.2.1 i.property.2.2
  have hone (z : E) (hz : z ∈ K.vertices) (hAz : A z ∈ Icc 0 β) : z = q := by
    by_contra hzq
    rcases hreg z hz hzq with h | h
    · exact h.not_ge hAz.1
    · exact h.not_ge hAz.2
  obtain ⟨F, hF, bph, iQk, rNh⟩ := K.acTw
    A hAq hβ.le hone (fun i : ι => i.val) (fun i => i.property.1)
    (fun i => i.property.2.1) Subtype.val_injective S T H hH
    (fun i p => (hbound i p.property).1.1)
    (fun i p => (hbound i p.property).1.2)
    (fun i p => (hbound i p.property).2)
    htarget ju acR bJg u6
  obtain ⟨upper, du3, j4, sW, aiE⟩ :=
    K.acKY
    hK A hqK hAq hβ hone (fun i : ι => i.val) (fun i => i.property.1)
    (fun i => i.property.2.1) Subtype.val_injective S hB hsource
  let G := (Homeomorph.setCongr sW.symm).trans
    (F.trans (Homeomorph.setCongr (rfl : (⋃ i, T i) = ⋃ i, T i)))
  have bgb (p) : A (G p) = (p : E × ℝ).2 :=
    bph ⟨p, sW.symm ▸ p.property⟩
  have eeH (p : {p : E × ℝ | p.1 ∈ K.space ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (upper p.1)}) (ht : (p : E × ℝ).2 = 0) :
      (G p : E) = (p : E × ℝ).1 :=
    iQk ⟨p, sW.symm ▸ p.property⟩ ht
  have ajO : upper q = 0 := by
    have hqB : q ∈ K.space ∩ {x | A x = 0} :=
      ⟨K.vertices_subset_space hqK, hAq⟩
    have htop : (q, upper q) ∈ ⋃ i, S i := by
      rw [sW]
      exact ⟨hqB, (j4 q hqB).1, le_rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp htop
    exact bJg i ⟨(q, upper q), hi⟩ rfl
  choose a aHQ dG7 ac2p using aiE
  choose R J hJ hJR asY aFu dRf rNi rNj rNk nmj
    using fun i : ι =>
    A.acUb hAq hβ (H i) (hH i)
      (apj i) (hsource i) (ju i)
  have fq (i : ι) (p : S i) :
      (H i p : E) ∈ R i ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1 := by
    rw [nmj i (a i) (aHQ i) (dG7 i) p,
      ac2p i (hbound i p.property).1]
  let κ := {s : Finset E | s ∈ K.faces ∧ s.card = 3 ∧
    ¬∃ x ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0}, x ≠ q}
  have hκ : {s : Finset E | s ∈ K.faces ∧ s.card = 3 ∧
      ¬∃ x ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0}, x ≠ q}.Finite :=
    hK.subset fun _ hs => hs.1
  let : Fintype κ := hκ.fintype
  obtain ⟨V, hV, hVs, _⟩ := dtt
    (fun j : κ => j.val) (fun j => K.indep j.property.1)
  obtain ⟨U, hU, hUs⟩ := V.fs5 hV A 0 β
  have eDp : U.space =
      (⋃ j : κ, convexHull ℝ (j.val : Set E)) ∩ {x | A x ∈ Icc 0 β} := by
    rw [hUs, hVs]
  have cii (j : κ) : convexHull ℝ (j.val : Set E) ∩ {x | A x = 0} ⊆ {q} := by
    intro x hx
    apply mem_singleton_iff.mpr
    by_contra hxq
    exact j.property.2.2 ⟨x, hx, hxq⟩
  obtain ⟨L, hL, hLs, _⟩ := bcW J hJ
  obtain ⟨Z, hZ, hZs⟩ := L.a8k U hL hU
  have dJs : Z.space = (⋃ i, R i) ∪ U.space := by
    simpa only [hLs, hJR] using hZs
  have hzero : Z.space ∩ {x | A x = 0} ⊆ {q} := by
    intro x hx
    rcases dJs.subset hx.1 with hR | hU
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hR
      exact aFu i ⟨hi, hx.2⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (eDp.subset hU).1
      exact cii j ⟨hj, hx.2⟩
  have kL : (⋃ i, T i) ∪ Z.space = K.space ∩ {x | A x ∈ Icc 0 β} := by
    ext x
    constructor
    · rintro (hxT | hxR)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hxT
        have hx := (asY i).subset (Or.inl hi)
        exact ⟨K.convexHull_subset_space i.property.1 hx.1, hx.2⟩
      · rcases dJs.subset hxR with hR | hU
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hR
          have hx := (asY i).subset (Or.inr hi)
          exact ⟨K.convexHull_subset_space i.property.1 hx.1, hx.2⟩
        · have hx := eDp.subset hU
          obtain ⟨j, hj⟩ := mem_iUnion.mp hx.1
          exact ⟨K.convexHull_subset_space j.property.1 hj, hx.2⟩
    · intro hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx.1
      obtain ⟨t, ht, htc, hst⟩ := hpure s hs
      have hxt : x ∈ convexHull ℝ (t : Set E) := convexHull_mono hst hxs
      by_cases hnontriv : ∃ z ∈ convexHull ℝ (t : Set E) ∩ {x | A x = 0}, z ≠ q
      · let i : ι := ⟨t, ht, htc, hnontriv⟩
        rcases (asY i).symm.subset ⟨hxt, hx.2⟩ with hi | hi
        · exact Or.inl (mem_iUnion.mpr ⟨i, hi⟩)
        · exact Or.inr (dJs.symm.subset (Or.inl (mem_iUnion.mpr ⟨i, hi⟩)))
      · let j : κ := ⟨t, ht, htc, hnontriv⟩
        exact Or.inr (dJs.symm.subset (Or.inr
          (eDp.symm.subset ⟨mem_iUnion.mpr ⟨j, hxt⟩, hx.2⟩)))
  have hinter (p : {p : E × ℝ | p.1 ∈ K.space ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (upper p.1)}) :
      (G p : E) ∈ Z.space ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1 := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (sW.symm.subset p.property)
    let pi : S i := ⟨p, hi⟩
    have axV : (G p : E) = H i pi := rNh i pi
    have hxbound : A (H i pi) ∈ Icc 0 β := by
      rw [ju]
      exact (hbound i pi.property).2
    have hcol : (pi : E × ℝ).1 = q → A (H i pi) = 0 :=
      fun h => (ju i pi).trans (bJg i pi h)
    have hbot : A (H i pi) = 0 → (H i pi : E) = (pi : E × ℝ).1 :=
      fun h => acR i pi ((ju i pi).symm.trans h)
    have gwg (e : Finset E) (he : e.card = 2) (hes : e ⊆ i.val)
        (hxe : (H i pi : E) ∈ convexHull ℝ (e : Set E)) :
        (pi : E × ℝ).1 ∈ convexHull ℝ (e : Set E) := (u6 i e he hes pi).mpr hxe
    have rNl (hxq : (H i pi : E) = q) :
        (p : E × ℝ).2 = upper (p : E × ℝ).1 := by
      have ht0 : (p : E × ℝ).2 = 0 :=
        (ju i pi).symm.trans ((congrArg A hxq).trans hAq)
      have hpq : (p : E × ℝ).1 = q := (acR i pi ht0).symm.trans hxq
      rw [ht0, hpq, ajO]
    rw [axV, dJs]
    constructor
    · rintro (hxR | hxU)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hxR
        by_cases hij : i = j
        · subst j
          exact (fq i pi).mp hj
        have hxj := (asY j).subset (Or.inr hj)
        have ac2q := K.acT8 A hAq hone
          i.property.1 j.property.1 i.property.2.1 j.property.2.1
          (fun h => hij (Subtype.ext h)) (htarget i (H i pi).property) hxj.1 hxbound
          (hbound i pi.property).1.2 hcol hbot gwg
          (fun e he hej hqe hxe => dRf j e he hej hqe _ ⟨hj, hxe⟩)
        rcases ac2q with hxq | ci3
        · exact rNl hxq
        · have ht : (p : E × ℝ).2 = β := (ju i pi).symm.trans ci3
          exact le_antisymm p.property.2.2 (by rw [ht]; exact (j4 _ p.property.1).2)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp (eDp.subset hxU).1
        have hneq : i.val ≠ j.val := by
          intro heq
          apply j.property.2.2
          simpa only [← heq] using i.property.2.2
        apply rNl
        exact K.acT7 A hone
          i.property.1 j.property.1 i.property.2.1 j.property.2.1 hneq
          (htarget i (H i pi).property) hj hxbound (hbound i pi.property).1.2
          hcol hbot gwg (cii j)
    · intro ht
      exact Or.inl (mem_iUnion.mpr ⟨i, (fq i pi).mpr ht⟩)
  have ads (c : ℝ) (hc : c ∈ Ioo 0 β) : Z.space ∩ {x | A x = c} =
      AffineMap.homothety q (c / β) '' ((K.jZ q).space ∩ {x | A x = β}) := by
    ext x
    constructor
    · intro hx
      rcases dJs.subset hx.1 with hxR | hxU
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hxR
        by_cases hqi : q ∈ i.val
        · obtain ⟨y, hy, hxy⟩ := (rNj i hqi c ⟨hc.1, hc.2.le⟩).subset ⟨hi, hx.2⟩
          exact ⟨y, ⟨(K.nlg hpure q y).mpr
            ⟨i.val, i.property.1, i.property.2.1, hqi, hy.1⟩, hy.2⟩, hxy⟩
        · exact (notMem_empty x ((rNi i hqi c hc).subset ⟨hi, hx.2⟩)).elim
      · obtain ⟨j, hj⟩ := mem_iUnion.mp (eDp.subset hxU).1
        have f8l : A x ∈ Ioc 0 β := by rw [hx.2]; exact ⟨hc.1, hc.2.le⟩
        have hqj := (K.nmk
          A hqK hreg j.property.1 (cii j) hj f8l).1
        obtain ⟨y, hy, hxy⟩ := (K.nkD A hqK hAq hβ hreg
          j.property.1 j.property.2.1 (cii j) ⟨hc.1, hc.2.le⟩).subset ⟨hj, hx.2⟩
        exact ⟨y, ⟨(K.nlg hpure q y).mpr
          ⟨j.val, j.property.1, j.property.2.1, hqj, hy.1⟩, hy.2⟩, hxy⟩
    · rintro ⟨y, ⟨ac2r, hyβ⟩, rfl⟩
      obtain ⟨s, hs, hsc, hqs, hys⟩ := (K.nlg hpure q y).mp ac2r
      by_cases hnontriv : ∃ z ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0}, z ≠ q
      · let i : ι := ⟨s, hs, hsc, hnontriv⟩
        have hz := (rNj i hqs c ⟨hc.1, hc.2.le⟩).symm.subset ⟨y, ⟨hys, hyβ⟩, rfl⟩
        exact ⟨dJs.symm.subset (Or.inl (mem_iUnion.mpr ⟨i, hz.1⟩)), hz.2⟩
      · let j : κ := ⟨s, hs, hsc, hnontriv⟩
        have hz := (K.nkD A hqK hAq hβ hreg hs hsc
          (cii j) ⟨hc.1, hc.2.le⟩).symm.subset ⟨y, ⟨hys, hyβ⟩, rfl⟩
        refine ⟨dJs.symm.subset (Or.inr (eDp.symm.subset
          ⟨mem_iUnion.mpr ⟨j, hz.1⟩, ?_⟩)), hz.2⟩
        change A (AffineMap.homothety q (c / β) y) ∈ Icc 0 β
        rw [hz.2]
        exact ⟨hc.1.le, hc.2.le⟩
  have kS (c : ℝ) (hc : c ∈ Ioo 0 β) :
      ((⋃ i, T i) ∩ Z.space) ∩ {x | A x = c} =
        AffineMap.homothety q (c / β) '' ((K.link q).space ∩ {x | A x = β}) := by
    ext x
    constructor
    · intro hx
      let p := G.symm ⟨x, hx.1.1⟩
      have hGp : (G p : E) = x := congrArg Subtype.val (G.apply_symm_apply _)
      obtain ⟨i, hi⟩ := mem_iUnion.mp (sW.symm.subset p.property)
      let pi : S i := ⟨p, hi⟩
      have rNm : (H i pi : E) = x := (rNh i pi).symm.trans hGp
      have dhA : x ∈ R i := by
        rw [← rNm, fq]
        exact (hinter p).mp (hGp.symm ▸ hx.1.2)
      have hqi : q ∈ i.val := by
        by_contra h
        exact notMem_empty x ((rNi i h c hc).subset ⟨dhA, hx.2⟩)
      have hxTi : x ∈ T i := rNm ▸ (H i pi).property
      obtain ⟨y, hy, hxy⟩ := (rNk i hqi c ⟨hc.1, hc.2.le⟩).subset
        ⟨⟨hxTi, dhA⟩, hx.2⟩
      exact ⟨y, ⟨(K.gU8 hpure q y).mpr
        ⟨i.val, i.property.1, i.property.2.1, hqi, hy.1⟩, hy.2⟩, hxy⟩
    · rintro ⟨y, ⟨gZW, hyβ⟩, rfl⟩
      obtain ⟨s, hs, hsc, hqs, hys⟩ := (K.gU8 hpure q y).mp gZW
      have hnontriv : ∃ z ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0}, z ≠ q := by
        by_contra h
        have adi : convexHull ℝ (s : Set E) ∩ {x | A x = 0} ⊆ {q} := by
          intro z hz
          exact mem_singleton_iff.mpr (by by_contra hzq; exact h ⟨z, hz, hzq⟩)
        have abZ := (K.nmk
          A hqK hreg hs adi (convexHull_mono sdiff_subset hys)
          (show A y ∈ Ioc 0 β by rw [hyβ]; exact ⟨hβ, le_rfl⟩)).2
        have ac2t : β < A y := convexHull_min
          (fun z hz => abZ z hz.1 hz.2) ((convex_Ioi β).affine_preimage A) hys
        exact ac2t.ne' hyβ
      let i : ι := ⟨s, hs, hsc, hnontriv⟩
      have hx := (rNk i hqs c ⟨hc.1, hc.2.le⟩).symm.subset ⟨y, ⟨hys, hyβ⟩, rfl⟩
      exact ⟨⟨mem_iUnion.mpr ⟨i, hx.1.1⟩,
        dJs.symm.subset (Or.inl (mem_iUnion.mpr ⟨i, hx.1.2⟩))⟩, hx.2⟩
  refine ⟨upper, ⋃ i, T i, Z.space, Z, G, hF.setCongr sW rfl,
    hZ, rfl, kL, hzero, hinter, ads, kS, du3, j4, ajO, ?_, ?_,
    bgb, eeH, ?_⟩
  · intro x hx hxq
    have hxB : x ∈ ⋃ i, B i := hB.symm ▸ hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxB
    obtain ⟨t, ht, hxt⟩ := mo i x hi hxq
    have hp : (x, t) ∈ {p : E × ℝ | p.1 ∈ K.space ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (upper p.1)} := sW ▸ mem_iUnion.mpr ⟨i, hxt⟩
    exact ht.trans_le hp.2.2
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    let p := (H i).symm ⟨x, hi⟩
    have hval : (H i p : E) = x := congrArg Subtype.val ((H i).apply_symm_apply _)
    refine ⟨K.convexHull_subset_space i.property.1 (htarget i hi), ?_⟩
    change A x ∈ Icc 0 β
    rw [← hval, ju i p]
    exact (hbound i p.property).2
  · intro x hx
    let p : {p : E × ℝ | p.1 ∈ K.space ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (upper p.1)} := ⟨(x, 0), hx, le_rfl, (j4 x hx).1⟩
    have hval : (G p : E) = x := eeH p rfl
    rw [← hval]
    exact (G p).property
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
variable {X : Type*} [Qa X] [Qe ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.abPd
    {B O s I b c d q : Set (X × ℝ)} {D : Set X}
    (hdim : Module.finrank ℝ X = 3)
    (hB : c8 ((ℝ × ℝ) × ℝ) B (c ∪ d))
    (hO : c8 ((ℝ × ℝ) × ℝ) O (c ∪ d))
    (hs : c8 ((ℝ × ℝ) × ℝ) s (b ∪ d))
    (hI : c8 ((ℝ × ℝ) × ℝ) I (b ∪ d))
    (hb : c8 (ℝ × ℝ) b q)
    (hc : c8 (ℝ × ℝ) c q)
    (hd : c8 (ℝ × ℝ) d q)
    (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (hsB : s ⊆ B) (hOI : O ⊆ I)
    (hsI : s ∩ I = b ∪ d) (hBO : B ∩ O = c ∪ d) (hsO : s ∩ O = d)
    (hcover : B ∪ O = frontier (D ×ˢ Icc (-1 : ℝ) 1))
    (mtd : I ⊆ frontier (D ×ˢ Icc (-1 : ℝ) 1))
    (dxS : B ⊆ interior D ×ˢ {(1 : ℝ)}) :
    c8 ((ℝ × ℝ) × ℝ) (closure (B \ s)) (b ∪ c) := by
  have nmF := hO
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKO, _⟩, _⟩, _⟩ := nmF
  have hKI : K.space ⊆ I := hKO.subset.trans hOI
  have hKb : K.space ∩ b ⊆ q := by
    rintro x ⟨hxK, hxb⟩
    have hxd : x ∈ d := hsO.subset ⟨hs.1 (Or.inl hxb), hKO.subset hxK⟩
    exact hbd.subset ⟨hxb, hxd⟩
  obtain ⟨C, e, hCI, hC, he, hbe, hCd, hCK⟩ :=
    hI.rJY hb hd hbd K hK hKI hKb
  have hCO : C ∩ O ⊆ q := by
    simpa only [hKO] using hCK
  have hqB : q ⊆ B := fun _ hx => hsB (hs.1 (Or.inl (hb.1 hx)))
  have hCB : C ⊆ B := by
    intro x hxC
    rcases hcover.symm.subset (mtd (hCI hxC)) with hxB | xQ
    · exact hxB
    · exact hqB (hCO ⟨hxC, xQ⟩)
  have hsC : s ∩ C = b := by
    apply Subset.antisymm
    · rintro x ⟨hxs, hxC⟩
      rcases hsI.subset ⟨hxs, hCI hxC⟩ with hxb | hxd
      · exact hxb
      · exact hb.1 (hCd.subset ⟨hxC, hxd⟩)
    · intro x hxb
      exact ⟨hs.1 (Or.inl hxb), hC.1 (Or.inl hxb)⟩
  exact hB.rJ9 hdim hO hs hC hb hc hd he
    hbd hbe hcd hsC hsB hCB hBO hsO hCO
    (subset_union_left.trans hcover.subset)
    (subset_union_right.trans hcover.subset)
    ((union_subset hsB hCB).trans dxS)
end Set
end
section
open Set Geometry
namespace Set
variable {X : Type*} [Qa X] [Qe ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.abSm
    {B O s I b c d q : Set (X × ℝ)} {D : Set X}
    (hdim : Module.finrank ℝ X = 3)
    (hB : c8 ((ℝ × ℝ) × ℝ) B (c ∪ d))
    (hO : c8 ((ℝ × ℝ) × ℝ) O (c ∪ d))
    (hs : c8 ((ℝ × ℝ) × ℝ) s (b ∪ d))
    (hI : c8 ((ℝ × ℝ) × ℝ) I (b ∪ d))
    (hb : c8 (ℝ × ℝ) b q)
    (hc : c8 (ℝ × ℝ) c q)
    (hd : c8 (ℝ × ℝ) d q)
    (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (hsB : s ⊆ B) (hOI : O ⊆ I)
    (hsI : s ∩ I = b ∪ d) (hBO : B ∩ O = c ∪ d) (hsO : s ∩ O = d)
    (hcover : B ∪ O = frontier (D ×ˢ Icc (-1 : ℝ) 1))
    (hinner : s ∪ I = frontier (D ×ˢ Icc (-1 : ℝ) 1))
    (hstop : s ⊆ interior D ×ˢ {(1 : ℝ)})
    (K : SimplicialComplex ℝ X) (hK : K.faces.Finite)
    (hD : Qm D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hKD : K.space = D) :
    c8 ((ℝ × ℝ) × ℝ) (closure (B \ s)) (b ∪ c) := by
  let S := frontier (D ×ˢ Icc (-1 : ℝ) 1)
  let T := interior D ×ˢ {(1 : ℝ)}
  obtain ⟨J, hJ, hJs⟩ := K.ac2E
    hK hD hcv hne hKD
  have hJI : J.space ⊆ I := by
    intro x hxJ
    have hx := hJs.subset hxJ
    exact (hinner.symm.subset hx.1).resolve_left (fun hxs => hx.2 (hstop hxs))
  have nmF := hO
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLO, _⟩, _⟩, _⟩ := nmF
  obtain ⟨Q, hQ, hQs⟩ := L.a8k J hL hJ
  have hQI : Q.space ⊆ I := by
    rw [hQs, hLO]
    exact union_subset hOI hJI
  have hQb : Q.space ∩ b ⊆ q := by
    rintro x ⟨hxQ, hxb⟩
    rcases hQs.subset hxQ with hxL | hxJ
    · have hxd : x ∈ d := hsO.subset ⟨hs.1 (Or.inl hxb), hLO.subset hxL⟩
      exact hbd.subset ⟨hxb, hxd⟩
    · exact ((hJs.subset hxJ).2 (hstop (hs.1 (Or.inl hxb)))).elim
  obtain ⟨C, e, hCI, hC, he, hbe, hCd, hCQ⟩ :=
    hI.rJY hb hd hbd Q hQ hQI hQb
  have hCO : C ∩ O ⊆ q := by
    rintro x ⟨hxC, xQ⟩
    exact hCQ ⟨hxC, hQs.symm.subset (Or.inl (hLO.symm.subset xQ))⟩
  have hCJ : C ∩ J.space ⊆ q := by
    rintro x ⟨hxC, hxJ⟩
    exact hCQ ⟨hxC, hQs.symm.subset (Or.inr hxJ)⟩
  have hqB : q ⊆ B := fun _ hx => hsB (hs.1 (Or.inl (hb.1 hx)))
  have hqT : q ⊆ T := fun _ hx => hstop (hs.1 (Or.inl (hb.1 hx)))
  have hCS : C ⊆ S := hCI.trans (subset_union_right.trans hinner.subset)
  have hCB : C ⊆ B := by
    intro x hxC
    rcases hcover.symm.subset (hCS hxC) with hxB | xQ
    · exact hxB
    · exact hqB (hCO ⟨hxC, xQ⟩)
  have hCT : C ⊆ T := by
    intro x hxC
    by_contra hxT
    have hxJ : x ∈ J.space := hJs.symm.subset ⟨hCS hxC, hxT⟩
    exact hxT (hqT (hCJ ⟨hxC, hxJ⟩))
  have hsC : s ∩ C = b := by
    apply Subset.antisymm
    · rintro x ⟨hxs, hxC⟩
      rcases hsI.subset ⟨hxs, hCI hxC⟩ with hxb | hxd
      · exact hxb
      · exact hb.1 (hCd.subset ⟨hxC, hxd⟩)
    · intro x hxb
      exact ⟨hs.1 (Or.inl hxb), hC.1 (Or.inl hxb)⟩
  exact hB.rJ9 hdim hO hs hC hb hc hd he
    hbd hbe hcd hsC hsB hCB hBO hsO hCO
    (subset_union_left.trans hcover.subset)
    (subset_union_right.trans hcover.subset) (union_subset hstop hCT)
end Set
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
theorem qQn
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (S : Set K.vertices) (p q : K.vertices) (hpq : p ≠ q)
    (he : ({p.val, q.val} : Finset E) ∈ K.faces) (hp : p ∈ S) (hq : q ∉ S) :
    let c := ({p.val, q.val} : Finset E).centroid ℝ id
    c ≠ p.val ∧
      K.aH1 S ∩ segment ℝ p.val q.val = segment ℝ p.val c ∧
      K.bez S ∩ segment ℝ p.val q.val = {c} := by
  classical
  let e : Finset E := {p.val, q.val}
  let c := e.centroid ℝ id
  have hpq' : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
  have he2 : e.card = 2 := Finset.card_pair hpq'
  let T : SimplicialComplex ℝ E :=
    { faces := {a | a ∈ K.faces ∧ a ⊆ e}
      indep := fun ha => K.indep ha.1
      isRelLowerSet_faces := by
        intro a ha
        refine ⟨K.nonempty_of_mem_faces ha.1, ?_⟩
        intro b hba hb
        exact ⟨K.down_closed ha.1 hba hb, hba.trans ha.2⟩
      inter_subset_convexHull := fun ha hb => K.inter_subset_convexHull ha.1 hb.1 }
  have hTK : T ≤ K := fun _ ha => ha.1
  have hT : T.faces.Finite := (Set.toFinite K.faces).subset hTK
  let : Fintype T.faces := hT.fintype
  have heT : e ∈ T.faces := ⟨he, Finset.Subset.rfl⟩
  have hTs : T.space = segment ℝ p.val q.val := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
      have hh := convexHull_mono ha.2 hxa
      simpa only [e, Finset.coe_pair, convexHull_pair] using hh
    · intro x hx
      exact T.convexHull_subset_space heT (by
        simpa only [e, Finset.coe_pair, convexHull_pair] using hx)
  have hcard (a : Finset E) (ha : a ∈ T.faces) : a.card ≤ 1 + 1 :=
    (Finset.card_le_card ha.2).trans_eq he2
  have aPN {w : E} (hw : w ∈ e) :
      (T.m6 {w}).space = segment ℝ w c := by
    have hwT : ({w} : Finset E) ∈ T.faces :=
      T.down_closed heT (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty _)
    have hco (a : Finset E) (ha : a ∈ T.faces) (_ : {w} ⊆ a)
        (ha2 : a.card = 1 + 1) : a = e :=
      Finset.eq_of_subset_of_card_le ha.2 (by omega)
    have hh := (T.gRH hcard hwT heT
      (Finset.card_singleton _) he2 (Finset.singleton_subset_iff.mpr hw) hco).1
    simpa only [Finset.centroid_singleton, id_eq] using hh
  have hnot {w : E} (hw : w ∉ e) : (T.m6 {w}).space = ∅ :=
    T.bh1 (Finset.singleton_nonempty _)
      (fun h => hw (h.2 (Finset.mem_singleton_self _)))
  have arT (w : K.vertices) :
      (K.m6 {w.val}).space ∩ segment ℝ p.val q.val =
        (T.m6 {w.val}).space := by
    rw [← hTs]
    exact K.aQO T hTK _
  have hunion (A : Set K.vertices) :
      K.aH1 A ∩ segment ℝ p.val q.val =
        (⋃ (_ : p ∈ A), segment ℝ p.val c) ∪ (⋃ (_ : q ∈ A), segment ℝ q.val c) := by
    ext x
    constructor
    · rintro ⟨hx, hxe⟩
      obtain ⟨w, hwA, hxw⟩ := mem_iUnion₂.mp hx
      have hxT := (arT w).subset ⟨hxw, hxe⟩
      by_cases hwp : w = p
      · subst w
        rw [aPN (Finset.mem_insert_self _ _)] at hxT
        exact Or.inl (mem_iUnion.mpr ⟨hwA, hxT⟩)
      by_cases hwq : w = q
      · subst w
        rw [aPN (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))] at hxT
        exact Or.inr (mem_iUnion.mpr ⟨hwA, hxT⟩)
      · have hwe : w.val ∉ e := by
          simpa only [e, Finset.mem_insert, Finset.mem_singleton, not_or] using
            And.intro (fun h => hwp (Subtype.ext h)) (fun h => hwq (Subtype.ext h))
        rw [hnot hwe] at hxT
        exact hxT.elim
    · rintro (hx | hx)
      · obtain ⟨hpA, hx⟩ := mem_iUnion.mp hx
        have hxT := (aPN (Finset.mem_insert_self p.val {q.val})).symm.subset hx
        have hh := (arT p).symm.subset hxT
        exact ⟨mem_iUnion₂.mpr ⟨p, hpA, hh.1⟩, hh.2⟩
      · obtain ⟨hqA, hx⟩ := mem_iUnion.mp hx
        have hxT := (aPN (Finset.mem_insert_of_mem (Finset.mem_singleton_self q.val))).symm.subset hx
        have hh := (arT q).symm.subset hxT
        exact ⟨mem_iUnion₂.mpr ⟨q, hqA, hh.1⟩, hh.2⟩
  have aeG : K.aH1 S ∩ segment ℝ p.val q.val = segment ℝ p.val c := by
    simpa only [hp, hq, iUnion_true, iUnion_false, union_empty] using hunion S
  have abZ : K.aH1 Sᶜ ∩ segment ℝ p.val q.val = segment ℝ q.val c := by
    simpa only [mem_compl_iff, hp, hq, not_true_eq_false, not_false_eq_true,
      iUnion_true, iUnion_false, empty_union] using hunion Sᶜ
  have kL : (T.m6 e).space = {c} := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
      have b1k : (a : Set E) ⊆ {c} := by
        intro y hy
        obtain ⟨t, ht, het, hty⟩ := ha.2 y hy
        have hte : t = e := Finset.Subset.antisymm ht.2 het
        exact hty.symm.trans (congrArg (fun v : Finset E => v.centroid ℝ id) hte)
      simpa only [convexHull_singleton] using convexHull_mono b1k hxa
    · rintro x rfl
      exact (T.m6 e).vertices_subset_space
        (T.blJ heT)
  have nZ : segment ℝ p.val c ∩ segment ℝ q.val c = {c} := by
    rw [← aPN (Finset.mem_insert_self p.val {q.val}),
      ← aPN (Finset.mem_insert_of_mem (Finset.mem_singleton_self q.val)),
      T.bYL]
    simpa only [Finset.singleton_union] using kL
  have hcp : c ≠ p.val := by
    intro h
    have hpT : ({p.val} : Finset E) ∈ T.faces :=
      T.down_closed heT (by simp [e]) (Finset.singleton_nonempty _)
    have ayt : (⟨e, heT⟩ : T.faces) = ⟨{p.val}, hpT⟩ :=
      T.aGt (by simpa only [Finset.centroid_singleton, id_eq] using h)
    have hh : e = {p.val} := congrArg Subtype.val ayt
    have := congrArg Finset.card hh
    simp only [he2, Finset.card_singleton] at this
    omega
  refine ⟨hcp, aeG, ?_⟩
  change (K.aH1 S ∩ K.aH1 Sᶜ) ∩ _ = _
  rw [inter_inter_distrib_right, aeG, abZ, nZ]
end Geometry.SimplicialComplex
end
section
open Set Geometry Geometry.aSp
namespace Set
local notation "V3" => (Fin 3 → ℝ)
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.aaXX
    {ι : Type*} [Finite ι] {B S : Set E} (hB : c8 V3 B S)
    (a r : ι → Set E) (ha : ∀ i, c8 V3 (a i) (r i))
    (haB : ∀ i, a i ⊆ B \ S)
    (hdis : Pairwise fun i j => Disjoint (a i) (a j)) :
    ∃ (f : E → Fin 4 → ℝ) (H : B ≃ₜ lower), H.f8 ∧
      (∀ x : B, (H x : Fin 4 → ℝ) = f x) ∧
      (∀ x : B, (x : E) ∈ S ↔ (H x : Fin 4 → ℝ) ∈ aAh) ∧
      (∀ i, c8 V3 (f '' a i) (f '' r i)) ∧
      (∀ i, f '' a i ⊆ lower \ aAh) ∧
      (∀ i, Disjoint upper (f '' a i)) ∧
      Pairwise (fun i j => Disjoint (f '' a i) (f '' a j)) ∧
      let p := B \ ⋃ i, a i \ r i
      let P := sphere \ ((upper \ aAh) ∪ ⋃ i, (f '' a i) \ (f '' r i))
      ∃ (L : SimplicialComplex ℝ E) (F : p ≃ₜ P),
        L.faces.Finite ∧ L.space = p ∧ F.f8 ∧
        (∀ x : p, (F x : Fin 4 → ℝ) = f x) ∧
        (∀ i (x : p), (x : E) ∈ r i ↔ (F x : Fin 4 → ℝ) ∈ f '' r i) ∧
        (∀ i, (fun x : p => (F x : Fin 4 → ℝ)) ''
          ((Subtype.val : p → E) ⁻¹' r i) = f '' r i) ∧
        ((fun x : p => (F x : Fin 4 → ℝ)) ''
          ((Subtype.val : p → E) ⁻¹' S) = aAh) := by
  obtain ⟨H, hH, hHS⟩ := hB.buh dXA
  have cVx := hH
  obtain ⟨f, hf, hval⟩ := cVx
  have hfi : InjOn f B := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  have hmarked (c : Set E) (hc : c ⊆ B) (x : B) :
      (x : E) ∈ c ↔ (H x : Fin 4 → ℝ) ∈ f '' c := by
    rw [hval]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      exact hfi (hc hy) x.property hyx ▸ hy
  have ahJ (i : ι) := (ha i).aqT hf
    ((haB i).trans sdiff_subset) hfi
  have qZX (i : ι) : f '' a i ⊆ lower \ aAh := by
    rintro y ⟨x, hx, rfl⟩
    have hfx := hval ⟨x, (haB i hx).1⟩
    refine ⟨hfx ▸ (H ⟨x, (haB i hx).1⟩).property, ?_⟩
    intro hs
    exact (haB i hx).2 ((hHS ⟨x, (haB i hx).1⟩).mpr (hfx.symm ▸ hs))
  have aaY4 (i : ι) : Disjoint upper (f '' a i) := by
    apply disjoint_left.mpr
    intro x hxu hxa
    have hx := qZX i hxa
    exact hx.2 (gQQ ▸ And.intro hx.1 hxu)
  have aaY5 : Pairwise fun i j => Disjoint (f '' a i) (f '' a j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
    have hxz := hfi (haB i hx).1 (haB j hz).1 (hxy.trans hzy.symm)
    exact disjoint_left.mp (hdis hij) hx (hxz.symm ▸ hz)
  have hopen : IsOpen ((Subtype.val : B → E) ⁻¹' (⋃ i, a i \ r i)) := by
    rw [preimage_iUnion]
    exact isOpen_iUnion fun i =>
      hB.mNL (ha i) ((haB i).trans sdiff_subset)
  have himage : (Subtype.val : B → E) ''
      (((Subtype.val : B → E) ⁻¹' (⋃ i, a i \ r i))ᶜ) =
        B \ ⋃ i, a i \ r i := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  have hclosed : IsClosed (B \ ⋃ i, a i \ r i) := by
    rw [← himage]
    exact hB.isCompact.isClosed.isClosedMap_subtype_val _ hopen.isClosed_compl
  obtain ⟨K, hK, hKs, _⟩ := hf
  obtain ⟨_, L, _, _, _, _, _, hL, hLs, _, _⟩ :=
    K.mNy hK a r ha
      (fun i => (haB i).trans (sdiff_subset.trans hKs.symm.subset)) hdis
      (hKs.symm ▸ hclosed)
  have bQL : L.space = B \ ⋃ i, a i \ r i := by
    simpa only [hKs] using hLs
  let p := B \ ⋃ i, a i \ r i
  let P := lower \ ⋃ i, (f '' a i) \ (f '' r i)
  have hp : p ⊆ B := sdiff_subset
  have hP : P ⊆ lower := sdiff_subset
  have hrp (i : ι) : r i ⊆ p := by
    intro x hx
    refine ⟨(haB i ((ha i).1 hx)).1, ?_⟩
    intro bYw
    obtain ⟨j, hxj, hxr⟩ := mem_iUnion.mp bYw
    by_cases hij : i = j
    · exact hxr (hij ▸ hx)
    · exact disjoint_left.mp (hdis hij) ((ha i).1 hx) hxj
  have hSp : S ⊆ p := by
    intro x hx
    refine ⟨hB.1 hx, ?_⟩
    intro bYw
    obtain ⟨i, hxi, _⟩ := mem_iUnion.mp bYw
    exact (haB i hxi).2 hx
  have cJI (x : B) : (x : E) ∈ p ↔ (H x : Fin 4 → ℝ) ∈ P := by
    have bYw : (x : E) ∈ ⋃ i, a i \ r i ↔
        (H x : Fin 4 → ℝ) ∈ ⋃ i, (f '' a i) \ (f '' r i) := by
      simp only [mem_iUnion, mem_sdiff,
        ← hmarked (a _) ((haB _).trans sdiff_subset),
        ← hmarked (r _) ((ha _).1.trans ((haB _).trans sdiff_subset))]
    simp only [p, P, mem_sdiff, x.property, (H x).property, true_and, bYw]
  let F := H.aqz hp hP cJI
  have o9 : (fun x : p => (F x : Fin 4 → ℝ)) ''
      ((Subtype.val : p → E) ⁻¹' S) = aAh := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hHS ⟨x, hp x.property⟩).mp hx
    · intro y hy
      let x := H.symm ⟨y, dXA.1 hy⟩
      have hxS : (x : E) ∈ S := (hHS x).mpr (by simp [x, hy])
      refine ⟨⟨x, hSp hxS⟩, hxS, ?_⟩
      exact congrArg Subtype.val (H.apply_symm_apply ⟨y, dXA.1 hy⟩)
  have o7 : sphere \ ((upper \ aAh) ∪ ⋃ i, (f '' a i) \ (f '' r i)) = P := by
    have hbase : sphere \ (upper \ aAh) = lower := by
      rw [← e0c, ← gQQ]
      ext x
      simp only [mem_sdiff, mem_union, mem_inter_iff]
      tauto
    rw [← sdiff_sdiff, hbase]
  refine ⟨f, H, hH, hval, hHS, ahJ, qZX, aaY4, aaY5, ?_⟩
  dsimp only
  rw [o7]
  refine ⟨L, F, hL, bQL, hH.aqz hp hP cJI L hL bQL,
    fun x => hval ⟨x, hp x.property⟩, ?_, ?_, o9⟩
  · intro i x
    exact hmarked (r i) ((ha i).1.trans ((haB i).trans sdiff_subset)) ⟨x, hp x.property⟩
  · intro i
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hmarked (r i) ((ha i).1.trans ((haB i).trans sdiff_subset))
        ⟨x, hp x.property⟩).mp hx
    · rintro y ⟨x, hx, rfl⟩
      exact ⟨⟨x, hrp i hx⟩, hx, hval ⟨x, (hrp i hx).1⟩⟩
end Set
end
section
open Set Metric Geometry
namespace Set
local notation "V3" => (Fin 3 → ℝ)
local notation "Circle" => AddCircle (1 : ℝ)
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.aaYN {D B : Set E}
    (hD : c8 V3 D B) :
    Qm B ∧ Qp B ∧ Qt B := by
  obtain ⟨e, _, heb⟩ := hD.aXz (ContinuousLinearEquiv.refl ℝ V3)
  let b := e.aqz hD.1 isClosed_closedBall.frontier_subset heb
  let c : V3 ≃L[ℝ] Qd ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let H := b.trans ((Homeomorph.setCongr (frontier_closedBall (0 : V3) one_ne_zero)).trans
    (Poincare.Topology.b8J c))
  let : Qp (sphere (0 : Qd ℝ (Fin 3)) 1) :=
    Poincare.Topology.c2N (by simp)
  let : Qt (sphere (0 : Qd ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (H := Qd ℝ (Fin 2))
      (M := sphere (0 : Qd ℝ (Fin 3)) 1)
  let : CompactSpace B := H.symm.compactSpace
  exact ⟨isCompact_iff_compactSpace.mpr inferInstance,
    H.toHomotopyEquiv.simplyConnectedSpace, H.isOpenEmbedding.locallyPathConnectedSpace⟩
theorem c8.aaYO {D B : Set E}
    (hD : c8 V3 D B) (f : C(B, Circle)) :
    ∃ g : C(D, Circle), ∀ x : B, g ⟨x, hD.1 x.property⟩ = f x := by
  obtain ⟨hB, hsc, mNY⟩ := hD.aaYN
  let : Qp B := hsc
  let : Qt B := mNY
  let x : B := Classical.choice inferInstance
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (f x)
  obtain ⟨F, ⟨_, hF⟩, _⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts f x r hr
  obtain ⟨G, hG⟩ := F.exists_extension hB.isClosed.isClosedEmbedding_subtypeVal
  refine ⟨⟨fun y => ((G y : ℝ) : Circle),
    (AddCircle.continuous_mk' (1 : ℝ)).comp (G.continuous.comp continuous_subtype_val)⟩,
    fun y => ?_⟩
  change ((G y : ℝ) : Circle) = f y
  have hy : G y = F y := DFunLike.congr_fun hG y
  rw [hy]
  exact congrFun hF y
theorem aaYP {ι : Type*} [Finite ι]
    {P : Set E} (hP : IsClosed P) (D B : ι → Set E)
    (hD : ∀ i, c8 V3 (D i) (B i))
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (aph : ∀ i, P ∩ D i = B i) (f : C(P, Circle)) :
    ∃ g : C((P ∪ ⋃ i, D i : Set E), Circle),
      ∀ x : P, g ⟨x, Or.inl x.property⟩ = f x := by
  classical
  have hBP (i : ι) : B i ⊆ P := fun x hx => ((aph i).symm ▸ hx).1
  let fi (i : ι) : C(B i, Circle) :=
    f.comp ⟨Set.inclusion (hBP i), continuous_inclusion (hBP i)⟩
  choose g hg using fun i => (hD i).aaYO (fi i)
  let F : E → Circle := fun x => if hxP : x ∈ P then f ⟨x, hxP⟩ else
    if hx : ∃ i, x ∈ D i then g hx.choose ⟨x, hx.choose_spec⟩ else 0
  have hFP (x : P) : F x = f x := by simp [F, x.property]
  have hFD (i : ι) (x : D i) : F x = g i x := by
    by_cases hxP : (x : E) ∈ P
    · have hxB : (x : E) ∈ B i := aph i ▸ And.intro hxP x.property
      rw [show F x = f ⟨x, hxP⟩ by simp [F, hxP]]
      exact (hg i ⟨x, hxB⟩).symm
    · have hx : ∃ j, (x : E) ∈ D j := ⟨i, x.property⟩
      have hji : hx.choose = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hdis hne) hx.choose_spec x.property
      simp only [F, dif_neg hxP, dif_pos hx]
      have heq : ∀ (j : ι) (hj : (x : E) ∈ D j), j = i → g j ⟨x, hj⟩ = g i x := by
        intro j hj h
        subst j
        rfl
      exact heq _ _ hji
  have hFPc : Qs F P := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr (fun x => (hFP x).symm)
  have hFDc (i : ι) : Qs F (D i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (g i).continuous.congr (fun x => (hFD i x).symm)
  have hFU : Qs F (⋃ i, D i) :=
    (locallyFinite_of_finite D).continuousOn_iUnion
      (fun i => (hD i).isCompact.isClosed) hFDc
  refine ⟨⟨fun x => F x, (hFPc.union_of_isClosed hFU hP
    (isClosed_iUnion_of_finite fun i => (hD i).isCompact.isClosed)).domRestrict⟩, hFP⟩
theorem aaYS {ι : Type*} [Finite ι]
    {S : Set E} (D B : ι → Set E)
    (hD : ∀ i, c8 V3 (D i) (B i))
    (hDS : ∀ i, D i ⊆ S)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hclosed : IsClosed (S \ ⋃ i, D i \ B i))
    (f : C((S \ ⋃ i, D i \ B i : Set E), Circle)) :
    ∃ g : C(S, Circle),
      ∀ x : (S \ ⋃ i, D i \ B i : Set E), g ⟨x, x.property.1⟩ = f x := by
  classical
  let P := S \ ⋃ i, D i \ B i
  have c4O (i : ι) : P ∩ D i = B i := by
    ext x
    constructor
    · rintro ⟨hxP, hxi⟩
      by_contra hxB
      exact hxP.2 (mem_iUnion.mpr ⟨i, hxi, hxB⟩)
    · intro hxB
      have hxi := (hD i).1 hxB
      refine ⟨⟨hDS i hxi, ?_⟩, hxi⟩
      intro hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      by_cases hji : j = i
      · subst j
        exact hxj.2 hxB
      · exact Set.disjoint_left.mp (hdis hji) hxj.1 hxi
  have oL : P ∪ ⋃ i, D i = S := by
    apply Subset.antisymm
    · exact union_subset sdiff_subset (iUnion_subset hDS)
    · intro x hx
      by_cases h : x ∈ ⋃ i, D i
      · exact Or.inr h
      · refine Or.inl ⟨hx, ?_⟩
        intro hi
        obtain ⟨i, hxi, _⟩ := mem_iUnion.mp hi
        exact h (mem_iUnion.mpr ⟨i, hxi⟩)
  obtain ⟨g, hg⟩ := aaYP hclosed D B hD hdis c4O f
  let e := Homeomorph.setCongr oL
  refine ⟨g.comp ⟨e.symm, e.symm.continuous⟩, fun x => ?_⟩
  exact hg x
end Set
namespace Geometry.aSp
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Circle" => AddCircle (1 : ℝ)
theorem qZK : Qp sphere := by
  let c : V4 ≃L[ℝ] Qd ℝ (Fin 4) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let H := (Homeomorph.setCongr (frontier_closedBall (0 : V4) one_ne_zero)).trans
    (Poincare.Topology.b8J c)
  let : Qp (Metric.sphere (0 : Qd ℝ (Fin 4)) 1) :=
    Poincare.Topology.c2N (by simp)
  exact H.toHomotopyEquiv.simplyConnectedSpace
theorem aaYT {ι : Type*} [Finite ι]
    (D B : ι → Set V4) (hD : ∀ i, c8 V3 (D i) (B i))
    (hDS : ∀ i, D i ⊆ sphere)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hopen : ∀ i, IsOpen ((Subtype.val : sphere → V4) ⁻¹' (D i \ B i)))
    (f : C((sphere \ ⋃ i, D i \ B i : Set V4), Circle)) :
    ∃ g : C(sphere, Circle),
      ∀ x : (sphere \ ⋃ i, D i \ B i : Set V4), g ⟨x, x.property.1⟩ = f x := by
  have hU : IsOpen ((Subtype.val : sphere → V4) ⁻¹' (⋃ i, D i \ B i)) := by
    rw [preimage_iUnion]
    exact isOpen_iUnion hopen
  have himage : (Subtype.val : sphere → V4) ''
      (((Subtype.val : sphere → V4) ⁻¹' (⋃ i, D i \ B i))ᶜ) =
        sphere \ ⋃ i, D i \ B i := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  have hclosed : IsClosed (sphere \ ⋃ i, D i \ B i) := by
    rw [← himage]
    exact isClosed_frontier.isClosedMap_subtype_val _ hU.isClosed_compl
  exact Set.aaYS D B hD hDS hdis hclosed f
theorem qN0 {ι : Type*} [Finite ι]
    (D B : ι → Set V4) (hD : ∀ i, c8 V3 (D i) (B i))
    (hDS : ∀ i, D i ⊆ sphere)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hopen : ∀ i, IsOpen ((Subtype.val : sphere → V4) ⁻¹' (D i \ B i)))
    (f : C((sphere \ ⋃ i, D i \ B i : Set V4), Circle))
    (x : (sphere \ ⋃ i, D i \ B i : Set V4)) (gamma : Path x x) :
    (gamma.map f.continuous).Homotopic (Path.refl (f x)) := by
  obtain ⟨g, hg⟩ := aaYT D B hD hDS hdis hopen f
  let inc : C((sphere \ ⋃ i, D i \ B i : Set V4), sphere) :=
    ⟨fun z => ⟨z, z.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  let : Qp sphere := qZK
  have h := (SimplyConnectedSpace.paths_homotopic (gamma.map inc.continuous)
    (Path.refl (inc x))).map g
  have hgf : g.comp inc = f := by
    ext z
    exact hg z
  rw [Path.map_map] at h
  change (gamma.map (g.comp inc).continuous).Homotopic (Path.refl ((g.comp inc) x)) at h
  rwa [hgf] at h
end Geometry.aSp
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E X ι : Type*} [Qa E] [Qe ℝ E]
  [Qh E] [Qc X]
local notation "V3" => (Fin 3 → ℝ)
theorem qPz
    (K : SimplicialComplex ℝ E) (g : E → X) (hg : InjOn g K.space)
    (e : ι → Qb X V3)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qb X V3,
      MapsTo g (K.jZ p).space B.source ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      (K.jZ p).n9 (B ∘ g))
    (p q : E) (hpq : p ≠ q) (cwk : ({p, q} : Finset E) ∈ K.faces) :
    ∃ B : Qb X V3,
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      MapsTo g (segment ℝ p q) B.source ∧ B (g p) ≠ B (g q) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap (B (g p)) (B (g q)) t ∈ B.target ∧
        B.symm (AffineMap.lineMap (B (g p)) (B (g q)) t) =
          g (AffineMap.lineMap p q t)) ∧
      B.symm '' segment ℝ (B (g p)) (B (g q)) = g '' segment ℝ p q ∧
      ∀ t ∈ K.faces, ({p, q} : Finset E) ⊆ t →
        MapsTo g (convexHull ℝ (t : Set E)) B.source ∧
        ∃ A : E →ᴬ[ℝ] V3, EqOn (B ∘ g) A (convexHull ℝ (t : Set E)) := by
  obtain ⟨B, hmap, hB, n8⟩ :=
    ac6 p (K.ala cwk (Finset.mem_insert_self _ _))
  have ab8 : ({p, q} : Finset E) ∈ (K.jZ p).faces := by
    refine ⟨cwk, ?_⟩
    simpa only [Finset.insert_idem] using cwk
  have aazp : segment ℝ p q ⊆ (K.jZ p).space := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      (K.jZ p).convexHull_subset_space ab8
  have acW : segment ℝ p q ⊆ K.space := by
    simpa only [Finset.coe_pair, convexHull_pair] using K.convexHull_subset_space cwk
  have hsource : MapsTo g (segment ℝ p q) B.source := hmap.mono_left aazp
  have hpB := hsource (left_mem_segment ℝ p q)
  have hqB := hsource (right_mem_segment ℝ p q)
  have hne : B (g p) ≠ B (g q) := by
    intro h
    exact hpq (hg (acW (left_mem_segment ℝ p q)) (acW (right_mem_segment ℝ p q))
      (B.injOn hpB hqB h))
  obtain ⟨A, hA⟩ := n8 _ ab8
  have mHP : EqOn (B ∘ g) A (segment ℝ p q) := by
    simpa only [Finset.coe_pair, convexHull_pair] using hA
  have jU (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      B (g (AffineMap.lineMap p q t)) = AffineMap.lineMap (B (g p)) (B (g q)) t := by
    change (B ∘ g) (AffineMap.lineMap p q t) = _
    rw [mHP (lineMap_mem_segment ℝ p q ht)]
    change A.toAffineMap (AffineMap.lineMap p q t) = _
    rw [A.toAffineMap.apply_lineMap]
    change AffineMap.lineMap (A p) (A q) t = _
    rw [← mHP (left_mem_segment ℝ p q), ← mHP (right_mem_segment ℝ p q)]
    rfl
  have apA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      AffineMap.lineMap (B (g p)) (B (g q)) t ∈ B.target ∧
      B.symm (AffineMap.lineMap (B (g p)) (B (g q)) t) =
        g (AffineMap.lineMap p q t) := by
    rw [← jU t ht]
    have hs := hsource (lineMap_mem_segment ℝ p q ht)
    exact ⟨B.map_source hs, B.left_inv hs⟩
  refine ⟨B, hB, hsource, hne, apA, ?_, ?_⟩
  · rw [segment_eq_image_lineMap, segment_eq_image_lineMap, image_image, image_image]
    exact image_congr (fun t ht => (apA t ht).2)
  · intro t ht hpt
    have hp : p ∈ t := hpt (Finset.mem_insert_self _ _)
    have bcP : t ∈ (K.jZ p).faces :=
      ⟨ht, by simpa only [Finset.insert_eq_of_mem hp] using ht⟩
    exact ⟨hmap.mono_left ((K.jZ p).convexHull_subset_space bcP), n8 t bcP⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace PoincareMT.aY
theorem qMA
    {X : Type*} [Qc X] (G : X ≃ₜ X)
    {e S w W : Set X}
    (u6 : G '' e = (e \ w) ∪ W)
    (hfix : EqOn G id (e \ w))
    (hdisj : Disjoint W S) :
    e ∩ (G.symm '' S) = (e \ w) ∩ S := by
  ext x
  constructor
  · rintro ⟨hxe, y, hys, hyx⟩
    have hGx : G x = y := by
      apply G.injective
      simpa using (congrArg G hyx).symm
    have hsplit : G x ∈ (e \ w) ∪ W := by
      rw [← u6]
      exact ⟨x, hxe, rfl⟩
    rcases hsplit with hret | hrep
    · have atp : G (G x) = G x := hfix hret
      have hxx : G x = x := G.injective atp
      have hxy : y = x := hGx.symm.trans hxx
      exact ⟨hxx ▸ hret, hxy ▸ hys⟩
    · exact (disjoint_left.mp hdisj (hGx ▸ hrep) hys).elim
  · rintro ⟨hret, hys⟩
    refine ⟨hret.1, x, hys, ?_⟩
    apply G.injective
    simpa [hfix hret]
theorem qMD
    {X : Type*} [Qc X] (G : X ≃ₜ X)
    {A S : Set X}
    (hfix : EqOn G id A) :
    A ∩ (G.symm '' S) = A ∩ S := by
  ext x
  constructor
  · rintro ⟨hxa, y, hys, hyx⟩
    have hGx : G x = y := by
      apply G.injective
      simpa using (congrArg G hyx).symm
    have hxx : G x = x := hfix hxa
    have hxy : y = x := hGx.symm.trans hxx
    exact ⟨hxa, hxy ▸ hys⟩
  · rintro ⟨hxa, hxs⟩
    refine ⟨hxa, x, hxs, ?_⟩
    apply G.injective
    simpa [hfix hxa]
theorem aaoz
    {X : Type*} [Qc X] (G : X ≃ₜ X)
    {A S : Set X}
    (hfix : EqOn G id A) :
    (A ∩ (G.symm '' S)).ncard = (A ∩ S).ncard := by
  rw [qMD G hfix]
theorem qMB
    {X : Type*} [Qc X] (G : X ≃ₜ X)
    {e S w W : Set X} {u v : X}
    (u6 : G '' e = (e \ w) ∪ W)
    (hfix : EqOn G id (e \ w))
    (hdisj : Disjoint W S)
    (kS : (e \ w) ∩ S = (e ∩ S) \ ({u, v} : Set X))
    (hfin : (e ∩ S).Finite)
    (hu : u ∈ e ∩ S) (hv : v ∈ e ∩ S) ( huv : u ≠ v) :
    (e ∩ (G.symm '' S)).ncard = (e ∩ S).ncard - 2 := by
  rw [qMA G u6 hfix hdisj, kS]
  have hpair : ({u, v} : Set X) ⊆ e ∩ S := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv
  rw [Set.ncard_sdiff' hpair hfin]
  simp [huv]
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
  [Qa F] [Qe ℝ F] [FiniteDimensional ℝ F]
theorem aaMl
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 2)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (hPK : P.boundary ℝ = K.space)
    (A : E →ᵃ[ℝ] ℝ) (B : F →ᵃ[ℝ] ℝ) {f : E → F}
    (hf : K.n9 f)
    (hn : IsPreconnected (K.space ∩ {x | A x < 0}))
    (hp : IsPreconnected (K.space ∩ {x | 0 < A x}))
    (hpos : ∀ v ∈ K.vertices, 0 < A v → 0 < B (f v))
    (hneg : ∀ v ∈ K.vertices, A v < 0 → B (f v) < 0)
    (hzero : ∀ v ∈ K.vertices, A v = 0 →
      v ∈ closure (K.space ∩ {x | A x < 0}) ∧
        v ∈ closure (K.space ∩ {x | 0 < A x}))
    (alO : ∀ s ∈ K.faces, s.card = 2 → ∃ v ∈ s, A v ≠ 0)
    (dYj : ∃ v ∈ K.vertices, A v < 0)
    (dYk : ∃ v ∈ K.vertices, 0 < A v) :
    (K.space ∩ {x | B (f x) = 0}).ncard = 2 := by
  classical
  let g : E → E × F := fun x => (x, f x)
  have hgi : Function.Injective g := fun _ _ h => congrArg Prod.fst h
  have hg : K.n9 g := by
    intro s hs
    obtain ⟨a, ha⟩ := hf s hs
    exact ⟨(ContinuousAffineMap.id ℝ E).prod a, fun x hx => Prod.ext rfl (ha hx)⟩
  have abw := hg.afb hK
  have hgc : Qs g K.space := abw.continuousOn
  let L := hg.afc hgi.injOn
  have hL : L.faces.Finite := hg.apx hgi.injOn hK
  have hLs : L.space = g '' K.space := hg.akX hgi.injOn
  have hLv : L.vertices = g '' K.vertices := hg.aTS hgi.injOn
  have hLf : L.faces = (fun s : Finset E => s.image g) '' K.faces :=
    hg.aq0 hgi.injOn
  have biT (s : Finset (E × F)) (hs : s ∈ L.faces) : s.card ≤ 2 := by
    rw [hLf] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact Finset.card_image_le.trans (hbound t ht)
  let A' : E × F →ᵃ[ℝ] ℝ := A.comp (LinearMap.fst ℝ E F).toAffineMap
  let B' : E × F →ᵃ[ℝ] ℝ := B.comp (LinearMap.snd ℝ E F).toAffineMap
  have adi (S : Set ℝ) :
      g '' (K.space ∩ A ⁻¹' S) = L.space ∩ A' ⁻¹' S := by
    rw [hLs]
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxA⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hxA⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxA⟩
      exact ⟨x, ⟨hx, hxA⟩, rfl⟩
  have hnL : IsPreconnected (L.space ∩ {x | A' x < 0}) := by
    change IsPreconnected (L.space ∩ A' ⁻¹' Iio 0)
    rw [← adi (Iio 0)]
    exact hn.image g (hgc.mono inter_subset_left)
  have hpL : IsPreconnected (L.space ∩ {x | 0 < A' x}) := by
    change IsPreconnected (L.space ∩ A' ⁻¹' Ioi 0)
    rw [← adi (Ioi 0)]
    exact hp.image g (hgc.mono inter_subset_left)
  have hpvL (v : E × F) (hv : v ∈ L.vertices) (hvA : 0 < A' v) : 0 < B' v := by
    rw [hLv] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    exact hpos x hx hvA
  have hnvL (v : E × F) (hv : v ∈ L.vertices) (hvA : A' v < 0) : B' v < 0 := by
    rw [hLv] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    exact hneg x hx hvA
  have hzL (v : E × F) (hv : v ∈ L.vertices) (hvA : A' v = 0) :
      v ∈ closure (L.space ∩ {x | A' x < 0}) ∧
        v ∈ closure (L.space ∩ {x | 0 < A' x}) := by
    rw [hLv] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    obtain ⟨hxn, hxp⟩ := hzero x hx hvA
    have hc := hgc x (K.vertices_subset_space hx)
    constructor
    · change g x ∈ closure (L.space ∩ A' ⁻¹' Iio 0)
      rw [← adi (Iio 0)]
      exact (hc.mono inter_subset_left).mem_closure_image hxn
    · change g x ∈ closure (L.space ∩ A' ⁻¹' Ioi 0)
      rw [← adi (Ioi 0)]
      exact (hc.mono inter_subset_left).mem_closure_image hxp
  have heL (s : Finset (E × F)) (hs : s ∈ L.faces) (hsc : s.card = 2) :
      ∃ v ∈ s, A' v ≠ 0 := by
    rw [hLf] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    have htc : t.card = 2 := by
      simpa only [Finset.card_image_of_injective _ hgi] using hsc
    obtain ⟨v, hv, hvA⟩ := alO t ht htc
    exact ⟨g v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, hvA⟩
  have hnnL : ∃ v ∈ L.vertices, A' v < 0 := by
    obtain ⟨v, hv, hvA⟩ := dYj
    exact ⟨g v, hLv.symm.subset ⟨v, hv, rfl⟩, hvA⟩
  have hpnL : ∃ v ∈ L.vertices, 0 < A' v := by
    obtain ⟨v, hv, hvA⟩ := dYk
    exact ⟨g v, hLv.symm.subset ⟨v, hv, rfl⟩, hvA⟩
  obtain ⟨N, Q, hQi, hQ, hQs⟩ := P.brO hP hinj
    abw hPK.subset hgi.injOn
  have hQL : Q.boundary ℝ = L.space := by rw [hQs, hPK, hLs]
  have hcount := L.aaMq hL biT
    Q hQ hQi hQL A' B' hnL hpL hpvL hnvL hzL heL hnnL hpnL
  have hnew : L.space ∩ {x | B' x = 0} = g '' (K.space ∩ {x | B (f x) = 0}) := by
    rw [hLs]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxB⟩
      exact ⟨x, ⟨hx, hxB⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxB⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hxB⟩
  rw [hnew, Set.ncard_image_of_injective _ hgi] at hcount
  exact hcount
theorem aaMr
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 2)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (hPK : P.boundary ℝ = K.space)
    (A : E →ᵃ[ℝ] ℝ) (B : F →ᵃ[ℝ] ℝ) {f : E → F}
    (hf : K.n9 f) (hfi : InjOn f K.space)
    (hn : IsPreconnected (K.space ∩ {x | A x < 0}))
    (hp : IsPreconnected (K.space ∩ {x | 0 < A x}))
    (hpos : ∀ v ∈ K.vertices, 0 < A v → 0 < B (f v))
    (hneg : ∀ v ∈ K.vertices, A v < 0 → B (f v) < 0)
    (hzero : ∀ v ∈ K.vertices, A v = 0 →
      v ∈ closure (K.space ∩ {x | A x < 0}) ∧
        v ∈ closure (K.space ∩ {x | 0 < A x}))
    (alO : ∀ s ∈ K.faces, s.card = 2 → ∃ v ∈ s, A v ≠ 0)
    (dYj : ∃ v ∈ K.vertices, A v < 0)
    (dYk : ∃ v ∈ K.vertices, 0 < A v) :
    (f '' K.space ∩ {x | B x = 0}).ncard = 2 := by
  have hcount := K.aaMl hK hbound
    P hP hinj hPK A B hf hn hp hpos hneg hzero alO dYj dYk
  have hset : f '' K.space ∩ {x | B x = 0} = f '' (K.space ∩ {x | B (f x) = 0}) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxB⟩
      exact ⟨x, ⟨hx, hxB⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxB⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hxB⟩
  rw [hset, (hfi.mono inter_subset_left).ncard_image]
  exact hcount
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
local notation "V" => (ℝ × ℝ)
local notation "Z" => (Set.preimage (Prod.snd : (ℝ × ℝ) → ℝ) ({0} : Set ℝ))
theorem aaxf
    {ι : Type*} [Finite ι] [Nonempty ι]
    (n : ι → ℕ) (p : ∀ i, Fin (n i + 2) → V)
    (hp : ∀ i, Function.Injective (p i))
    (hinter : ∀ i (r s : Fin (n i + 1)),
      segment ℝ ((p i) r.castSucc) ((p i) r.succ) ∩
          segment ℝ ((p i) s.castSucc) ((p i) s.succ) ⊆
        convexHull ℝ (({(p i) r.castSucc, (p i) r.succ} : Set V) ∩
          {(p i) s.castSucc, (p i) s.succ}))
    (mJ : ∀ i, auJ (p i) ∩ Z = {(p i) 0, (p i) (Fin.last (n i + 1))})
    (hup : ∀ i j, 0 ≤ (p i j).2)
    (hdis : Pairwise fun i j => Disjoint (auJ (p i)) (auJ (p j))) :
    ∃ P : ∀ i, Polygon V (n i + 3),
      (∀ i, (P i).vH ∧ Function.Injective (P i)) ∧
      (∀ i j, 0 ≤ (P i j).2) ∧
      (∀ i, (P i).boundary ℝ = auJ (p i) ∪
        segment ℝ ((p i) 0) ((p i) (Fin.last (n i + 1)))) ∧
      ∃ i, c8 V (closure (P i).inside) ((P i).boundary ℝ) ∧
        closure (P i).inside ∩ Z =
          segment ℝ ((p i) 0) ((p i) (Fin.last (n i + 1))) ∧
        closure (P i).inside ∩ (⋃ j, (P j).boundary ℝ) = (P i).boundary ℝ ∧
        Disjoint (P i).inside (⋃ j, (P j).boundary ℝ) := by
  choose P hP hi hPu hb using fun i =>
    qPM (p i) (hp i) (hinter i) (mJ i) (hup i)
  refine ⟨P, fun i => ⟨hP i, hi i⟩, hPu, hb, ?_⟩
  exact aaxg n P p hP hi hPu hp hinter hb mJ hdis
end Polygon
end
section
set_option autoImplicit true
noncomputable section
open Set Metric amA
namespace PoincareMT.aY
variable {X Y : Type*} [Qc X] [Qc Y]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Unique κ]
def kfw
    (P : (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2)) ≃ₜ Y)
    (x : sphere (0 : ι → ℝ) 1) : Y :=
  P ⟨((x : ι → ℝ), fun _ => -(3 / 2 : ℝ)), x.property, by
    rw [mem_closedBall_zero_iff, pi_norm_const, Real.norm_eq_abs]
    norm_num⟩
end PoincareMT.aY
end
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem aIt.aaJQ
    {X : Type*} {K J q : Set P2} {p f : P2 → X}
    (M : aIt K J p f q)
    (hJ : c8 P2 J q)
    (awT : ∀ i, c8 ℝ (M.pieces i) (M.pieces i ∩ q))
    (hne : (J ∩ f ⁻¹' (p '' K)).Nonempty) :
    ∃ i, ∃ A U : Set P2, ∃ a b : P2,
      a ≠ b ∧ c8 P2 A (U ∪ M.pieces i) ∧
      c8 ℝ U {a,b} ∧
      c8 ℝ (M.pieces i) {a,b} ∧
      A ⊆ J ∧ A ∩ q = U ∧ U ∩ M.pieces i = {a,b} ∧
      A ∩ f ⁻¹' (p '' K) = M.pieces i ∧
      Disjoint (A \ (U ∪ M.pieces i)) (f ⁻¹' (p '' K)) := by
  classical
  let : Qh P2 := fun _ _ => Classical.propDecidable _
  let := M.dtC
  let := Fintype.ofFinite M.right.lJ.pZ.ConnectedComponent
  have rP : ∀ i, ∃ a b : P2, a ≠ b ∧ M.pieces i ∩ q = {a,b} :=
    fun i => (awT i).brT
  choose a b hab lW using rP
  have hsub (i) : M.pieces i ⊆ J := fun x hx =>
    (M.bcY.subset (M.cover.symm.subset (mem_iUnion.mpr ⟨i,hx⟩))).1
  have kZ (i) : M.pieces i \ {a i,b i} ⊆ J \ q := by
    intro x hx
    exact ⟨hsub i hx.1,fun hxq => hx.2 ((lW i).subset ⟨hx.1,hxq⟩)⟩
  have ha (i) : a i ∈ q := ((lW i).symm.subset (Or.inl rfl)).2
  have hb (i) : b i ∈ q := ((lW i).symm.subset (Or.inr rfl)).2
  have hne' : (Finset.univ : Finset M.right.lJ.pZ.ConnectedComponent).Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨i,_⟩ := mem_iUnion.mp (M.cover.subset (M.bcY.symm.subset hx))
    exact ⟨i,Finset.mem_univ i⟩
  obtain ⟨i,_,A,U,hA,hU,hAJ,hAq,hUW,kS,kO⟩ :=
    aaF4 Finset.univ M.pieces a b
      (fun i _ => (lW i) ▸ awT i) (fun i _ => hab i)
      (fun i _ j _ hij => M.disjoint hij) hJ
      (fun i _ => ha i) (fun i _ => hb i) (fun i _ => kZ i) hne'
  have hcover : (⋃ j ∈ (Finset.univ : Finset _),M.pieces j) = J ∩ f ⁻¹' (p '' K) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,hxj⟩ := mem_iUnion₂.mp hx
      exact M.bcY.subset (M.cover.symm.subset (mem_iUnion.mpr ⟨j,hxj⟩))
    · intro hx
      obtain ⟨j,hxj⟩ := mem_iUnion.mp (M.cover.subset (M.bcY.symm.subset hx))
      exact mem_iUnion₂.mpr ⟨j,Finset.mem_univ j,hxj⟩
  have kL : A ∩ f ⁻¹' (p '' K) = M.pieces i := by
    rw [hcover] at kS
    apply Subset.antisymm
    · exact fun x hx => kS.subset ⟨hx.1,hAJ hx.1,hx.2⟩
    · intro x hx
      have hh := kS.symm.subset hx
      exact ⟨hh.1,hh.2.2⟩
  refine ⟨i,A,U,a i,b i,hab i,hA,hU,(lW i) ▸ awT i,hAJ,hAq,hUW,kL,?_⟩
  exact disjoint_left.mpr fun x hx hy => hx.2 (Or.inr (kL.subset ⟨hx.1,hy⟩))
open Classical in
theorem aaJR
    {X α : Type*} [MetricSpace X]
    {e : α → Qb X V3} {E S : Set X}
    {K J q : Set P2} {p f : P2 → X}
    (M : aIt K J p f q)
    (hJ : c8 P2 J q)
    (awT : ∀ i, c8 ℝ (M.pieces i) (M.pieces i ∩ q))
    (hf : e5 e f J) (hfi : InjOn f J)
    (hfE : MapsTo f J E) (aBq : ∀ x ∈ J, f x ∈ frontier E ↔ x ∈ q)
    (himage : p '' K = S ∩ E) (hne : (f '' J ∩ S).Nonempty) :
    ∃ i, ∃ A U : Set P2, ∃ a b : P2,
      a ≠ b ∧ c8 P2 A (U ∪ M.pieces i) ∧
      c8 ℝ U {a,b} ∧
      c8 ℝ (M.pieces i) {a,b} ∧ A ⊆ J ∧
      e5 e f A ∧ InjOn f A ∧ f '' A ⊆ E ∧
      A ∩ q = U ∧ U ∩ M.pieces i = {a,b} ∧
      f '' A ∩ S = f '' M.pieces i ∧
      f '' A ∩ frontier E = f '' U ∧
      f '' (A \ (U ∪ M.pieces i)) ⊆ interior E \ S := by
  have hnonempty : (J ∩ f ⁻¹' (p '' K)).Nonempty := by
    obtain ⟨_,⟨x,hx,rfl⟩,hxS⟩ := hne
    exact ⟨x,hx,himage.symm.subset ⟨hxS,hfE hx⟩⟩
  obtain ⟨i,A,U,a,b,hab,hA,hU,hW,hAJ,hAq,hUW,kS,kO⟩ :=
    M.aaJQ hJ awT hnonempty
  have hPL : e5 e f A := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLs,_⟩,_⟩,_⟩ := hA
    simpa only [hLs] using hf.restrict_finite L hL (hLs.subset.trans hAJ)
  have iNs : ∀ x ∈ A, f x ∈ S ↔ x ∈ M.pieces i := by
    intro x hx
    constructor
    · exact fun h => kS.subset ⟨hx,himage.symm.subset ⟨h,hfE (hAJ hx)⟩⟩
    · exact fun h => (himage.subset (kS.symm.subset h).2).1
  refine ⟨i,A,U,a,b,hab,hA,hU,hW,hAJ,hPL,hfi.mono hAJ,
    image_subset_iff.mpr (fun _ hx => hfE (hAJ hx)),hAq,hUW,?_,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨⟨x,hx,rfl⟩,hxS⟩
      exact ⟨x,(iNs x hx).mp hxS,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      have hxA := hA.1 (Or.inr hx)
      exact ⟨mem_image_of_mem f hxA,(iNs x hxA).mpr hx⟩
  · apply Subset.antisymm
    · rintro _ ⟨⟨x,hx,rfl⟩,hxF⟩
      exact ⟨x,hAq.subset ⟨hx,(aBq x (hAJ hx)).mp hxF⟩,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      have hx' := hAq.symm.subset hx
      exact ⟨mem_image_of_mem f hx'.1,(aBq x (hAJ hx'.1)).mpr hx'.2⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨(mem_interior_iff_notMem_frontier (hfE (hAJ hx.1))).mpr ?_,?_⟩
    · intro hfr
      exact hx.2 (Or.inl (hAq.subset ⟨hx.1,(aBq x (hAJ hx.1)).mp hfr⟩))
    · exact fun h => hx.2 (Or.inr ((iNs x hx.1).mp h))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
theorem aaDQ
    {ι : Type*} [Finite ι] (W : ι → Set P2) (a b : ι → P2)
    (hW : ∀ i, c8 ℝ (W i) {a i,b i})
    (hab : ∀ i, a i ≠ b i) (hdis : Pairwise fun i j => Disjoint (W i) (W j))
    {K B D E U : Set P2}
    (hWK : ∀ i, W i ⊆ K) (haB : ∀ i, a i ∈ B) (hbB : ∀ i, b i ∈ B)
    (kZ : ∀ i, W i \ {a i,b i} ⊆ K \ B)
    (i : ι) (hD : c8 P2 D (U ∪ W i))
    (hU : c8 ℝ U {a i,b i})
    (hDB : D ∩ B = U)
    (hE : IsClosed E) (hcover : K ⊆ D ∪ E) (hDE : D ∩ E = W i) :
    ∃ j, ∃ A V : Set P2,
      c8 P2 A (V ∪ W j) ∧
      c8 ℝ V {a j,b j} ∧
      A ⊆ D ∧ A ∩ B = V ∧ V ∩ W j = {a j,b j} ∧
      A ∩ (⋃ k,W k) = W j ∧ ∀ k, k ≠ j → Disjoint A (W k) := by
  classical
  let := Fintype.ofFinite ι
  let I := Finset.univ.filter (fun j => j ≠ i ∧ W j ⊆ D)
  have kH (j : ι) (hji : j ≠ i) : W j ⊆ D ∨ W j ⊆ E :=
    dO.bUP (hW j).isConnected.isPreconnected
      hD.isCompact.isClosed hE ((hWK j).trans hcover) hDE (hdis hji)
  have hout (j : ι) (hji : j ≠ i) (hj : j ∉ I) : Disjoint D (W j) := by
    have hnD : ¬ W j ⊆ D := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hji,h⟩)
    have hjE := (kH j hji).resolve_left hnD
    exact disjoint_left.mpr fun x hxD hxW =>
      disjoint_left.mp (hdis hji) hxW (hDE.subset ⟨hxD,hjE hxW⟩)
  have aqP : ∀ j ∈ I, W j ⊆ D := fun _ hj => (Finset.mem_filter.mp hj).2.2
  have hne : ∀ j ∈ I, j ≠ i := fun _ hj => (Finset.mem_filter.mp hj).2.1
  have rP : ∀ j ∈ I, {a j,b j} ⊆ U := by
    intro j hj x hx
    refine hDB.subset ⟨aqP j hj ((hW j).1 hx),?_⟩
    rcases hx with rfl | rfl
    · exact haB j
    · exact hbB j
  have aaDR : ∀ j ∈ I, W j \ {a j,b j} ⊆ D \ (U ∪ W i) := by
    intro j hj x hx
    refine ⟨aqP j hj hx.1,?_⟩
    rintro (hxU | eB9)
    · exact (kZ j hx).2 (hDB.symm.subset hxU).2
    · exact disjoint_left.mp (hdis (hne j hj)) hx.1 eB9
  have ajC {j : ι} {A : Set P2} (hjA : W j ⊆ A)
      (kO : ∀ k, k ≠ j → Disjoint A (W k)) : A ∩ (⋃ k,W k) = W j := by
    apply Subset.antisymm
    · rintro x ⟨hxA,hx⟩
      obtain ⟨k,hxk⟩ := mem_iUnion.mp hx
      by_cases hkj : k = j
      · exact hkj ▸ hxk
      · exact (disjoint_left.mp (kO k hkj) hxA hxk).elim
    · exact fun x hx => ⟨hjA hx,mem_iUnion.mpr ⟨j,hx⟩⟩
  by_cases hIn : I.Nonempty
  · obtain ⟨j,hj,A,V,hA,hV,hAD,hAV,qR1,kO⟩ :=
      qR2 I W a b (fun j _ => hW j)
        (fun j _ => hab j) (fun _ _ _ _ hij => hdis hij) hD
        (fun j hj => Or.inl (rP j hj (Or.inl rfl)))
        (fun j hj => Or.inl (rP j hj (Or.inr rfl))) aaDR
        (hW i).isConnected.isPreconnected (fun _ hx => hD.1 (Or.inr hx))
        (fun j hj => hdis (hne j hj).symm) hIn
    have hAB : A ∩ B = V := by
      apply Subset.antisymm
      · intro x hx
        exact hAV.subset ⟨hx.1,Or.inl (hDB.subset ⟨hAD hx.1,hx.2⟩)⟩
      · intro x hx
        have hh := hAV.symm.subset hx
        refine ⟨hh.1,?_⟩
        rcases hh.2 with hxU | hxW
        · exact (hDB.symm.subset hxU).2
        · exact (disjoint_left.mp qR1 hh.1 hxW).elim
    have hall : ∀ k, k ≠ j → Disjoint A (W k) := by
      intro k hkj
      by_cases hki : k = i
      · exact hki ▸ qR1
      by_cases hkI : k ∈ I
      · exact kO k hkI hkj
      · exact (hout k hki hkI).mono_left hAD
    refine ⟨j,A,V,hA,hV,hAD,hAB,?_,ajC (fun _ hx => hA.1 (Or.inr hx)) hall,hall⟩
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      exact (kZ j ⟨hx.2,hn⟩).2 (hAB.symm.subset hx.1).2
    · exact fun x hx => ⟨hV.1 hx,(hW j).1 hx⟩
  · have hall : ∀ k, k ≠ i → Disjoint D (W k) :=
      fun k hki => hout k hki (fun hk => hIn ⟨k,hk⟩)
    refine ⟨i,D,U,hD,hU,Subset.rfl,hDB,?_,
      ajC (fun _ hx => hD.1 (Or.inr hx)) hall,hall⟩
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      exact (kZ i ⟨hx.2,hn⟩).2 (hDB.symm.subset hx.1).2
    · exact fun x hx => ⟨hU.1 hx,(hW i).1 hx⟩
end PoincareMT.aY
end
section
set_option maxHeartbeats 800000
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
private theorem qTX (a : ℝ) {b d : ℝ} (hbd : b < d) :
    c8 ℝ ({a} ×ˢ Icc b d : Set P2) {(a,b),(a,d)} := by
  let f : ℝ →ᴬ[ℝ] P2 :=
    (ContinuousAffineMap.const ℝ ℝ a).prod (ContinuousAffineMap.id ℝ ℝ)
  have h := (aa2 hbd).affine_image f (by
    intro x _ y _ he
    exact congrArg Prod.snd he)
  have hi : f '' Icc b d = ({a} ×ˢ Icc b d : Set P2) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨rfl,hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨x.2,hy,Prod.ext hx.symm rfl⟩
  rw [hi,image_pair] at h
  exact h
private theorem qTY (b : ℝ) {a c : ℝ} (hac : a < c) :
    c8 ℝ (Icc a c ×ˢ {b} : Set P2) {(a,b),(c,b)} := by
  let f : ℝ →ᴬ[ℝ] P2 :=
    (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ b)
  have h := (aa2 hac).affine_image f (by
    intro x _ y _ he
    exact congrArg Prod.fst he)
  have hi : f '' Icc a c = (Icc a c ×ˢ {b} : Set P2) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,rfl⟩
    · rintro ⟨hx,hy⟩
      exact ⟨x.1,hx,Prod.ext rfl hy.symm⟩
  rw [hi,image_pair] at h
  exact h
theorem aaFB
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] [Finite I]
    (n : I → ℕ) (P : ∀ k,Polygon E (n k+3))
    (hP : ∀ k,Function.Injective (P k) ∧ (P k).vH)
    (hdis : Pairwise fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))
    (i j : I) (hij : i ≠ j) (r : P2 → E)
    (hr : fF r (Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1))
    (hri : InjOn r (Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1))
    (htrace : (r '' (Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)) ∩ (⋃ k,(P k).boundary ℝ) =
      r '' (({0,1}:Set ℝ) ×ˢ Icc (-1:ℝ) 1))
    (hleft : r '' (({0}:Set ℝ) ×ˢ Icc (-1:ℝ) 1) ⊆ (P i).boundary ℝ)
    (hright : r '' (({1}:Set ℝ) ×ˢ Icc (-1:ℝ) 1) ⊆ (P j).boundary ℝ) :
    let U := r '' (({0}:Set ℝ) ×ˢ Icc (-1:ℝ) 1)
    let V := r '' (({1}:Set ℝ) ×ˢ Icc (-1:ℝ) 1)
    let W := r '' (Icc (0:ℝ) 1 ×ˢ ({1}:Set ℝ))
    let Z := r '' (Icc (0:ℝ) 1 ×ˢ ({-1}:Set ℝ))
    ∃ G : SimplicialComplex ℝ E,G.faces.Finite ∧
      G.space = ((⋃ k,(P k).boundary ℝ) \
        ((U \ {r (0,-1),r (0,1)}) ∪ (V \ {r (1,1),r (1,-1)}))) ∪ (W ∪ Z) ∧
      asa G.space ∧
      (∀ s ∈ G.faces,s.card ≤ 2) ∧
      (∀ x : G.vertices,(G.lJ.pZ.neighborSet x).ncard = 2) ∧
      Nat.card (ConnectedComponents G.space) + 1 =
        Nat.card (ConnectedComponents ↥(⋃ k,(P k).boundary ℝ)) := by
  classical
  let B : Set P2 := Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  let e0 : Set P2 := {0} ×ˢ Icc (-1:ℝ) 1
  let e1 : Set P2 := {1} ×ˢ Icc (-1:ℝ) 1
  let e2 : Set P2 := Icc (0:ℝ) 1 ×ˢ {1}
  let e3 : Set P2 := Icc (0:ℝ) 1 ×ˢ {-1}
  have he0 : e0 ⊆ B := by rintro x ⟨hx,hy⟩; exact ⟨by simp_all,hy⟩
  have he1 : e1 ⊆ B := by rintro x ⟨hx,hy⟩; exact ⟨by simp_all,hy⟩
  have he2 : e2 ⊆ B := by rintro x ⟨hx,hy⟩; exact ⟨hx,by simp_all⟩
  have he3 : e3 ⊆ B := by rintro x ⟨hx,hy⟩; exact ⟨hx,by simp_all⟩
  let v0 : Fin 4 → P2 := ![(0,-1),(0,1),(1,1),(1,-1)]
  let v : Fin 4 → E := r ∘ v0
  have hvB (k : Fin 4) : v0 k ∈ B := by fin_cases k <;> norm_num [v0,B]
  have hv0 : Function.Injective v0 := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [v0] at h
  have hvi : Function.Injective v := fun a b h => hv0 (hri (hvB a) (hvB b) h)
  have hU : c8 ℝ (r '' e0) {v 0,v 1} := by
    simpa [v,v0,e0,image_pair] using (qTX 0 (by norm_num : (-1:ℝ)<1)).aqT hr he0 hri
  have hV : c8 ℝ (r '' e1) {v 2,v 3} := by
    simpa [v,v0,e1,image_pair,pair_comm] using (qTX 1 (by norm_num : (-1:ℝ)<1)).aqT hr he1 hri
  have hW : c8 ℝ (r '' e2) {v 1,v 2} := by
    simpa [v,v0,e2,image_pair] using (qTY 1 (by norm_num : (0:ℝ)<1)).aqT hr he2 hri
  have hZ : c8 ℝ (r '' e3) {v 3,v 0} := by
    simpa [v,v0,e3,image_pair,pair_comm] using (qTY (-1) (by norm_num : (0:ℝ)<1)).aqT hr he3 hri
  have qTZ : ({0,1} ×ˢ Icc (-1:ℝ) 1 : Set P2) ⊆ B := by
    rintro x ⟨hx,hy⟩
    rcases hx with hx | hx <;> exact ⟨by simp_all [B],hy⟩
  have hWO : (r '' e2) ∩ (⋃ k,(P k).boundary ℝ) = {v 1,v 2} := by
    apply Subset.antisymm
    · rintro x ⟨⟨y,hy,rfl⟩,hx⟩
      obtain ⟨z,hz,hzy⟩ := htrace.subset ⟨⟨y,he2 hy,rfl⟩,hx⟩
      have heq := hri (qTZ hz) (he2 hy) hzy
      subst z
      rcases hz.1 with h | h
      · exact Or.inl (congrArg r (Prod.ext h hy.2))
      · exact Or.inr (congrArg r (Prod.ext h hy.2))
    · rintro x (rfl | rfl)
      · exact ⟨hW.1 (Or.inl rfl),mem_iUnion_of_mem i (hleft (hU.1 (Or.inr rfl)))⟩
      · exact ⟨hW.1 (Or.inr rfl),mem_iUnion_of_mem j (hright (hV.1 (Or.inl rfl)))⟩
  have hZO : (r '' e3) ∩ (⋃ k,(P k).boundary ℝ) = {v 3,v 0} := by
    apply Subset.antisymm
    · rintro x ⟨⟨y,hy,rfl⟩,hx⟩
      obtain ⟨z,hz,hzy⟩ := htrace.subset ⟨⟨y,he3 hy,rfl⟩,hx⟩
      have heq := hri (qTZ hz) (he3 hy) hzy
      subst z
      rcases hz.1 with h | h
      · exact Or.inr (congrArg r (Prod.ext h hy.2))
      · exact Or.inl (congrArg r (Prod.ext h hy.2))
    · rintro x (rfl | rfl)
      · exact ⟨hZ.1 (Or.inl rfl),mem_iUnion_of_mem j (hright (hV.1 (Or.inr rfl)))⟩
      · exact ⟨hZ.1 (Or.inr rfl),mem_iUnion_of_mem i (hleft (hU.1 (Or.inl rfl)))⟩
  have hWZ : Disjoint (r '' e2) (r '' e3) := by
    apply disjoint_left.mpr
    rintro x ⟨y,hy,rfl⟩ ⟨z,hz,hzy⟩
    have heq := hri (he3 hz) (he2 hy) hzy
    have hh := congrArg Prod.snd heq
    simp only [e2,e3,mem_prod,mem_singleton_iff] at hy hz
    linarith [hy.2,hz.2]
  exact aaIM n P hP hdis i j hij v hvi
    (r '' e0) (r '' e1) (r '' e2) (r '' e3) hU hV hW hZ hleft hright hWO hZO hWZ
end PoincareMT.aY
end
section
open Set Bornology Metric
namespace PoincareMT.aY
theorem aaFe
    {gamma delta : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Qd ℝ (Fin 2))}
    (kN : Function.Injective gamma) (hdelta : Function.Injective delta)
    {T W C0 C1 : Set (Qd ℝ (Fin 2))}
    (hTc : IsPreconnected T)
    (aaHO : Disjoint T (range gamma)) (fIn : Disjoint T (range delta))
    (hg : range gamma = W ∪ C0) (hd : range delta = W ∪ C1)
    (hC0 : C0 ⊆ closure T) (hC1 : C1 ⊆ closure T)
    (hdiff : range gamma ≠ range delta) :
    ∃ U : Set (Qd ℝ (Fin 2)),
      IsOpen U ∧ IsConnected U ∧ Qm (closure U) ∧
      IsSimplyConnected U ∧ interior (closure U) = U ∧
      (frontier U = range gamma ∨ frontier U = range delta) ∧
      Disjoint (closure U) T := by
  obtain ⟨U,U',hU,hU',hcU,qTA,hbU,dav,mJ5,bjv,hfU,bLD,hKU⟩ :=
    Poincare.Topology.Plane.Jordan.lbY gamma.continuous kN
  obtain ⟨V,V',hV,hV',hcV,keW,hbV,d67,iO0,dUY,hfV,daw,hKV⟩ :=
    Poincare.Topology.Plane.Jordan.lbY delta.continuous hdelta
  have f2E : closure U = U'ᶜ :=
    e1v bjv.symm mJ5 hfU
  have aaHP : closure U' = Uᶜ :=
    e1v
      (bjv.symm.trans (union_comm _ _)) mJ5.symm bLD
  have f7f : closure V = V'ᶜ :=
    e1v dUY.symm iO0 hfV
  have aaHQ : closure V' = Vᶜ :=
    e1v
      (dUY.symm.trans (union_comm _ _)) iO0.symm daw
  have hrU : interior (closure U) = U := by rw [f2E,interior_compl,aaHP,compl_compl]
  have hrV : interior (closure V) = V := by rw [f7f,interior_compl,aaHQ,compl_compl]
  have hoU : (closure U)ᶜ = U' := by rw [f2E,compl_compl]
  have hoV : (closure V)ᶜ = V' := by rw [f7f,compl_compl]
  have atG := aaHR hU hV hbU hbV hrU hrV
    (hoU.symm ▸ qTA.isConnected.isPreconnected)
    (hoV.symm ▸ keW.isConnected.isPreconnected)
    (hoU.symm ▸ dav) (hoV.symm ▸ d67) hTc
    (hfU.symm ▸ aaHO) (hfV.symm ▸ fIn)
    (hfU.trans hg) (hfV.trans hd) hC0 hC1 (by rwa [hfU,hfV])
  rcases atG with hh | hh
  · exact ⟨U,hU,hcU.isConnected,hKU,
      qTB hU hcU.isConnected hbU qTA.isConnected
        mJ5 bjv bLD,hrU,Or.inl hfU,hh⟩
  · exact ⟨V,hV,hcV.isConnected,hKV,
      qTB hV hcV.isConnected hbV keW.isConnected
        iO0 dUY daw,hrV,Or.inr hfV,hh⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace Geometry
theorem e5.iOj
    {E X V ι κ : Type*} [Qa E] [Qe ℝ E]
    [Qa V] [Qe ℝ V] [Qc X]
    {e : ι → Qb X V} {a : κ → Qb X V}
    {f : E → X} {S : Set E} {O : Set X}
    (hf : e5 e f S) (hO : IsOpen O) (hfO : MapsTo f S O)
    (r : ι → κ) (hret : ∀ i, a (r i) = (e i).restrOpen O hO) :
    e5 a f S := by
  refine ⟨hf.continuousOn, ?_⟩
  intro x
  obtain ⟨i, J, W, hJ, hJS, hW, hxW, hWJ, hfJ, hPL⟩ := hf.coordinates x
  refine ⟨r i, J, W, hJ, hJS, hW, hxW, hWJ, ?_, ?_⟩
  · intro y hy
    rw [hret i]
    exact ⟨hfJ hy, hfO (hJS hy)⟩
  · rw [hret i]
    exact hPL
end Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
def adW.iOj
    {X ι κ : Type*} [Qc X]
    {e : ι → Qb X V3} {a : κ → Qb X V3}
    {D S O : Set X} (b : adW e D S)
    (hO : IsOpen O) (hDO : D ⊆ O)
    (r : ι → κ) (hret : ∀ i, a (r i) = (e i).restrOpen O hO) :
    adW a D S where
  aoY := b.aoY
  parametrization := b.parametrization
  map := b.map
  map_eq := b.map_eq
  afd := b.afd.iOj hO (by
    intro x hx
    rw [b.map_eq ⟨x, hx⟩]
    exact hDO (b.parametrization ⟨x, hx⟩).property) r hret
  aBy := b.aBy
def aiV.iOj
    {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)}
    {e : α → Qb (lY ι κ L) V3}
    {a : β → Qb (lY ι κ L) V3}
    {D O : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (hO : IsOpen O) (hDO : D ⊆ O)
    (r : α → β) (hret : ∀ i, a (r i) = (e i).restrOpen O hO) :
    aiV ι κ L a D where
  ball := b.ball.iOj hO hDO r hret
  a0c := b.a0c
  position := b.position
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qh E] [Qc X]
theorem qZi
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (hpb : (g p : X) ∈ frontier R)
    (B : Qb X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (wD : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (C : Set V3) (A : V3 →ₗ[ℝ] ℝ) (v : V3)
      (G : (K.jZ p).space ≃ₜ (C ∩ {x | 0 ≤ A x} : Set V3)),
      A v = 1 ∧ Qm C ∧ Convex ℝ C ∧ (0 : V3) ∈ interior C ∧
      (∃ J : SimplicialComplex ℝ V3, J.faces.Finite ∧ J.space = C) ∧
      c8 V3 (K.jZ p).space
        (((K.jZ p).link p).space ∪
          ((K.jZ p).space ∩ {z | (g z : X) ∈ frontier R})) ∧
      G.f8 ∧
      (∀ x : (K.jZ p).space,
        (x : E) ∈ ((K.jZ p).link p).space ↔ (G x : V3) ∈ frontier C) ∧
      ∀ x : (K.jZ p).space, A (G x : V3) = 0 ↔ (g x : X) ∈ frontier R := by
  classical
  let N := K.jZ p
  have hpN : p ∈ N.vertices := by
    change {p} ∈ K.faces ∧ insert p {p} ∈ K.faces
    exact ⟨hp, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
      using (show {p} ∈ K.faces from hp)⟩
  have fuy := hsource (N.vertices_subset_space hpN)
  rcases wD with hinterior | ⟨ell, v, hv, kF⟩
  · exact False.elim (hpb.2 (interior_maximal hinterior B.open_source fuy))
  have hlin : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hv' : ell.toAffineMap.linear v = 1 := hv
    rw [he] at hv'
    exact zero_ne_one hv'
  have fq (z : E) (hz : z ∈ N.space) :
      (g z : X) ∈ frontier R ↔ ell (B (g z)) = 0 :=
    ((B.aN7 ell hlin kF).apply_mem_iff
      (hsource hz)).symm
  have mNt : ell (B (g p)) = 0 :=
    (fq p (N.vertices_subset_space hpN)).mp hpb
  obtain ⟨hinj, O, hO, hgpO, hOB, hOR⟩ :=
    K.gRz hK H g hg hp B hsource
  let q : V3 := B (g p)
  let t : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-q)
  let f : E → V3 := fun z => t (B (g z))
  let A : V3 →ₗ[ℝ] ℝ := ell.contLinear.toLinearMap
  have hcenter (y : V3) : A (t y) = ell y := by
    have he := ell.contLinear_map_vsub y q
    change ell.contLinear (y - q) = ell y - ell q at he
    have hq : ell q = 0 := mNt
    rw [hq, sub_zero] at he
    change ell.contLinear (-q + y) = ell y
    simpa only [sub_eq_add_neg, add_comm y (-q)] using he
  have hf : N.n9 f := n8.postcomp t.toContinuousAffineMap
  have hfi : InjOn f N.space := by
    intro x hx y hy he
    exact hinj hx hy (t.injective he)
  have hfp : f p = 0 := by change -q + q = 0; exact neg_add_cancel q
  have hself : (N.jZ p).space = N.space := by
    have he : N.jZ p = N := by
      ext s
      change ((s ∈ K.faces ∧ insert p s ∈ K.faces) ∧
        insert p s ∈ K.faces ∧ insert p (insert p s) ∈ K.faces) ↔
        s ∈ K.faces ∧ insert p s ∈ K.faces
      simp only [Finset.insert_idem]
      tauto
    rw [he]
  have kH : f '' N.space ⊆ {x | 0 ≤ A x} := by
    rintro _ ⟨z, hz, rfl⟩
    change 0 ≤ A (f z)
    rw [show f z = t (B (g z)) from rfl, hcenter]
    exact (kF (g z) (hsource hz)).mp (g z).property
  let U : Set V3 := t '' (B '' O)
  have hU : IsOpen U :=
    t.toHomeomorph.isOpenMap _ (B.isOpen_image_of_subset_source hO hOB)
  have h0U : (0 : V3) ∈ U := by
    have htq : t q = 0 := by change -q + q = 0; exact neg_add_cancel q
    exact ⟨q, mem_image_of_mem B hgpO, htq⟩
  have dtT : U ∩ {x | 0 ≤ A x} ⊆ f '' N.space := by
    rintro y ⟨⟨z, ⟨x, xQ, hxz⟩, hzy⟩, hyA⟩
    subst z
    subst y
    change 0 ≤ A (t (B x)) at hyA
    rw [hcenter] at hyA
    obtain ⟨w, hwN, hwx⟩ := hOR ⟨xQ, (kF x (hOB xQ)).mpr hyA⟩
    exact ⟨w, hwN, congrArg (fun y => t (B y)) hwx⟩
  obtain ⟨C, G, hC, hcv, hC0, am5, hpair, hG, hGb, aoQ⟩ :=
    hf.qZm (SimplicialComplex.bnr hK p)
      hfi hpN hfp hself A v (by change 0 < ell.contLinear v; rw [hv]; norm_num)
      kH hU h0U dtT (ContinuousLinearEquiv.refl ℝ V3)
  have hzero (z : E) : A (f z) = 0 ↔ ell (B (g z)) = 0 := by rw [hcenter]
  have hmarks : N.space ∩ {z | A (f z) = 0} =
      N.space ∩ {z | (g z : X) ∈ frontier R} := by
    ext z
    constructor
    · rintro ⟨hz, hz0⟩
      exact ⟨hz, (fq z hz).mpr ((hzero z).mp hz0)⟩
    · rintro ⟨hz, hzb⟩
      exact ⟨hz, (hzero z).mpr ((fq z hz).mp hzb)⟩
  rw [hmarks] at hpair
  exact ⟨C, A, v, G, hv, hC, hcv, hC0, am5, hpair, hG, hGb,
    fun z => (aoQ z).trans ((hzero z).trans (fq z z.property).symm)⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
theorem qPU
    (K P : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hPK : P ≤ K)
    {p : E} (hp : p ∈ K.vertices) {f : E → (Fin 3 → ℝ)}
    (hf : (K.jZ p).n9 f)
    (hinj : InjOn f (K.jZ p).space)
    (hzero : f p 0 = 0)
    (hint : f p ∈ interior (f '' (K.jZ p).space))
    (kH : (P.jZ p).space = (K.jZ p).space ∩ {x | 0 ≤ f x 0}) :
    ∃ (C : Set (Fin 3 → ℝ)) (v : Fin 3 → ℝ)
      (H : (P.jZ p).space ≃ₜ (C ∩ {x | 0 ≤ x 0} : Set (Fin 3 → ℝ))),
      v 0 = 1 ∧ Qm C ∧ Convex ℝ C ∧ (0 : Fin 3 → ℝ) ∈ interior C ∧
      (∃ J : SimplicialComplex ℝ (Fin 3 → ℝ), J.faces.Finite ∧ J.space = C) ∧
      c8 (Fin 3 → ℝ) (P.jZ p).space
        ((P.link p).space ∪ ((P.jZ p).space ∩ {x | f x 0 = 0})) ∧
      H.f8 ∧
      (∀ x : (P.jZ p).space,
        (x : E) ∈ (P.link p).space ↔ (H x : Fin 3 → ℝ) ∈ frontier C) ∧
      ∀ x : (P.jZ p).space, (H x : Fin 3 → ℝ) 0 = 0 ↔ f x 0 = 0 := by
  classical
  have hP : P.faces.Finite := hK.subset hPK
  have cB1 : P.jZ p ≤ K.jZ p := fun _ hs =>
    ⟨hPK hs.1, hPK hs.2⟩
  have iNX : (P.jZ p).space ⊆ (K.jZ p).space :=
    zV cB1
  have aaXz : p ∈ (K.jZ p).vertices := by
    change {p} ∈ K.faces ∧ insert p {p} ∈ K.faces
    exact ⟨hp, by
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
      exact hp⟩
  have aaXA : p ∈ (P.jZ p).space := kH.symm.subset
    ⟨(K.jZ p).vertices_subset_space aaXz, by
      change 0 ≤ f p 0
      rw [hzero]⟩
  have aaXB : p ∈ (P.jZ p).vertices := by
    obtain ⟨s, hs, hps⟩ := mem_space_iff.mp aaXA
    have mNA := (K.vertex_mem_convexHull_iff hp (hPK hs.1)).mp hps
    exact (P.jZ p).down_closed hs (Finset.singleton_subset_iff.mpr mNA)
      (Finset.singleton_nonempty p)
  have hself : ((P.jZ p).jZ p).space = (P.jZ p).space := by
    congr 1
    ext s
    change ((s ∈ P.faces ∧ insert p s ∈ P.faces) ∧
      insert p s ∈ P.faces ∧ insert p (insert p s) ∈ P.faces) ↔
      s ∈ P.faces ∧ insert p s ∈ P.faces
    simp only [Finset.insert_idem, and_self, and_assoc]
  have ace : (P.jZ p).link p = P.link p := by
    ext s
    change ((s ∈ P.faces ∧ insert p s ∈ P.faces) ∧ p ∉ s ∧
      insert p s ∈ P.faces ∧ insert p (insert p s) ∈ P.faces) ↔
      s ∈ P.faces ∧ p ∉ s ∧ insert p s ∈ P.faces
    simp only [Finset.insert_idem]
    tauto
  let a : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
    ContinuousAffineEquiv.constVAdd ℝ (Fin 3 → ℝ) (-f p)
  let g : E → (Fin 3 → ℝ) := fun x => a (f x)
  have hg : (P.jZ p).n9 g :=
    (show (P.jZ p).n9 f from fun s hs => hf s (cB1 hs)).postcomp
      a.toContinuousAffineMap
  have hginj : InjOn g (P.jZ p).space := fun _ hx _ hy he =>
    hinj (iNX hx) (iNX hy) (a.injective he)
  have hgp : g p = 0 := by
    change -f p + f p = 0
    exact neg_add_cancel _
  have b7m (x : E) : g x 0 = f x 0 := by
    change -(f p 0) + f x 0 = f x 0
    rw [hzero, neg_zero, zero_add]
  let U := interior (g '' (K.jZ p).space)
  have h0U : (0 : Fin 3 → ℝ) ∈ U := by
    change (0 : Fin 3 → ℝ) ∈ interior ((a ∘ f) '' (K.jZ p).space)
    rw [image_comp]
    change (0 : Fin 3 → ℝ) ∈ interior (a.toHomeomorph '' (f '' (K.jZ p).space))
    rw [← a.toHomeomorph.image_interior]
    exact ⟨f p, hint, hgp⟩
  let A : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  have aaXC : g '' (P.jZ p).space ⊆ {x | 0 ≤ A x} := by
    rintro y ⟨x, hx, rfl⟩
    change 0 ≤ g x 0
    rw [b7m]
    exact (kH.subset hx).2
  have kF : U ∩ {x | 0 ≤ A x} ⊆ g '' (P.jZ p).space := by
    rintro y ⟨hyU, hypos⟩
    obtain ⟨x, hx, rfl⟩ := interior_subset hyU
    refine ⟨x, kH.symm.subset ⟨hx, ?_⟩, rfl⟩
    change 0 ≤ g x 0 at hypos
    rwa [b7m] at hypos
  obtain ⟨C, H, hC, hcv, hC0, am5, hball, hH, fq, hmarks⟩ :=
    hg.qZm (bnr hP p) hginj aaXB hgp
      hself A (fun _ => 1) (by norm_num [A]) aaXC
      (show IsOpen U from isOpen_interior) h0U kF (ContinuousLinearEquiv.refl ℝ _)
  refine ⟨C, fun _ => 1, H, rfl, hC, hcv, hC0, am5, ?_, hH, ?_, ?_⟩
  · simpa only [ace, A, LinearMap.proj_apply, b7m] using hball
  · intro x
    change (x : E) ∈ (P.link p).space ↔ (H x : Fin 3 → ℝ) ∈ frontier C
    rw [← ace]
    exact fq x
  · intro x
    change (H x : Fin 3 → ℝ) 0 = 0 ↔ f x 0 = 0
    rw [← b7m]
    exact hmarks x
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qc X] [T2Space X]
theorem aaxk
    {e : ι → Qb X V3} {R D : Set X}
    (hR : Qm R) (he : j3 e R) (hDR : D ⊆ R)
    (b : adW e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R),
      Qo F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      Qs g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      (∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4) ∧
      (∀ p ∈ K.vertices, ∃ B : Qb X V3,
        MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        (K.jZ p).n9 (fun z => B (g z)) ∧
        (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) ∧
      ∀ t ∈ K.faces, t.card = 3 →
        (t ∈ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 1) ∧
        (t ∉ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 2) := by
  classical
  obtain ⟨s, F, K, A, H, g, hFc, hF, hK, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, abw, hpure, ac6⟩ := mDR hR he hDR b
  have fq : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ (A 0).space := by
    intro z hz
    rw [hBs]
    exact bUK H F g hHF hg he.closed.frontier_subset ⟨z, hz⟩
  have hinc := iNW K hK (A 0)
    (hA 0).1 (hA 0).2.2 H g hg fq hpure (by
      intro p hp
      obtain ⟨B, hsource, _, n8, wD⟩ := ac6 p hp
      exact ⟨B, hsource, n8, wD⟩)
  refine ⟨s, F, K, A, H, g, hFc, hF, hK, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, abw, hpure, ac6, ?_⟩
  intro t ht htc
  have hcount : (K.aaQ t).vertices.ncard =
      {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard := by
    simpa only [htc, Nat.reduceAdd] using K.a7d t
  obtain ⟨hone, htwo⟩ := hinc t ht htc
  exact ⟨fun h => hcount.symm.trans (hone h), fun h => hcount.symm.trans (htwo h)⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Homeomorph
variable {E F V : Type*}
  [Qa E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qe ℝ F] [FiniteDimensional ℝ F]
  [Qa V] [Qe ℝ V] [FiniteDimensional ℝ V]
theorem f8.aarr
    {s : Set E} {C : Set F} {e : s ≃ₜ frontier C} (he : e.f8)
    (hC : Qm C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ V + 1) (x : s)
    {U : Set E} (hU : IsOpen U) (hxU : (x : E) ∈ U) :
    ∃ d q : Set E, c8 V d q ∧ d ⊆ s ∩ U ∧
      (x : E) ∈ d \ q ∧ IsOpen ((Subtype.val : s → E) ⁻¹' (d \ q)) := by
  obtain ⟨D, R, hD, hDs, hxD, hopen⟩ :=
    he.iMW hC hcv hne hdim x
  obtain ⟨_, A, hA, qN3, _, g, hg, hgR⟩ := hD
  let z : A := g ⟨x, hxD.1⟩
  have hzint : (z : V) ∈ interior A := by
    by_contra hz
    exact hxD.2 ((hgR ⟨x, hxD.1⟩).mpr ⟨subset_closure z.property, hz⟩)
  let O : Set A := g.symm ⁻¹' ((Subtype.val : D → E) ⁻¹' U)
  have hO : IsOpen O := (hU.preimage continuous_subtype_val).preimage g.symm.continuous
  have hzO : z ∈ O := by simpa [O, z] using hxU
  obtain ⟨W, hW, aTi⟩ := isOpen_induced_iff.mp hO
  have hzW : (z : V) ∈ W := (Set.ext_iff.mp aTi z).mpr hzO
  obtain ⟨K, hK, dXD, hzK, hKW⟩ :=
    (isOpen_interior.inter hW).bYC ⟨hzint, hzW⟩
  have hKA : K.space ⊆ A := fun y hy => interior_subset (hKW hy).1
  have hpair : c8 V K.space (frontier K.space) :=
    dtb (K.adC hK)
      dXD ⟨z, hzK⟩ K hK rfl
  obtain ⟨f, asx, hf⟩ := hg
  let d : Set E := D ∩ f ⁻¹' K.space
  let q : Set E := D ∩ f ⁻¹' frontier K.space
  have abw : g.f8 := ⟨f, asx, hf⟩
  have hd : c8 V d q := abw.dHT hpair hKA hf
  have hdq : d \ q = D ∩ f ⁻¹' interior K.space := by
    rw [← self_sdiff_frontier K.space]
    ext y
    simp only [d, q, mem_sdiff, mem_inter_iff, mem_preimage]
    tauto
  have qN4 : d ⊆ D \ R := by
    rintro y ⟨hyD, hyK⟩
    refine ⟨hyD, ?_⟩
    intro hyR
    apply ((hgR ⟨y, hyD⟩).mp hyR).2
    rw [hf]
    exact (hKW hyK).1
  have hdU : d ⊆ U := by
    rintro y ⟨hyD, hyK⟩
    have hyO : g ⟨y, hyD⟩ ∈ O := (Set.ext_iff.mp aTi (g ⟨y, hyD⟩)).mp (by
      change (g ⟨y, hyD⟩ : V) ∈ W
      rw [hf]
      exact (hKW hyK).2)
    simpa [O] using hyO
  have hx : (x : E) ∈ d \ q := by
    rw [hdq]
    refine ⟨hxD.1, ?_⟩
    change f x ∈ interior K.space
    rw [← hf ⟨x, hxD.1⟩]
    exact hzK
  have ldw : IsOpen ((Subtype.val : D → E) ⁻¹' (d \ q)) := by
    have heq : (Subtype.val : D → E) ⁻¹' (d \ q) =
        g ⁻¹' ((Subtype.val : A → V) ⁻¹' interior K.space) := by
      rw [hdq]
      ext y
      simp only [mem_preimage, mem_inter_iff, y.property, true_and, hf]
    rw [heq]
    exact (isOpen_interior.preimage continuous_subtype_val).preimage g.continuous
  obtain ⟨N, hN, bNh⟩ := isOpen_induced_iff.mp ldw
  have cQ : (Subtype.val : s → E) ⁻¹' (d \ q) =
      (Subtype.val : s → E) ⁻¹' (D \ R) ∩ (Subtype.val : s → E) ⁻¹' N := by
    ext y
    constructor
    · intro hy
      have kcG := qN4 hy.1
      exact ⟨kcG, (Set.ext_iff.mp bNh ⟨y, kcG.1⟩).mpr hy⟩
    · rintro ⟨kcG, hyN⟩
      exact (Set.ext_iff.mp bNh ⟨y, kcG.1⟩).mp hyN
  refine ⟨d, q, hd, fun y hy => ⟨hDs (qN4 hy).1, hdU hy⟩, hx, ?_⟩
  rw [cQ]
  exact hopen.inter (hN.preimage continuous_subtype_val)
end Homeomorph
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
theorem dvh {a b : ℝ} (hab : a < b) :
    ∃ K : SimplicialComplex ℝ (V2 × ℝ),
      K.faces.Finite ∧ K.space = Q ×ˢ Icc a b := by
  obtain ⟨J, hJ, hJQ⟩ := kpD
  obtain ⟨_, _, _, _, _, q, hq, _⟩ := aa2 hab
  obtain ⟨_, ⟨C, hC, hCI, _⟩, _⟩ := hq
  obtain ⟨K, hK, hKS, _⟩ := J.bwJ C hJ hC
  refine ⟨K, hK, ?_⟩
  rw [hKS, hJQ, hCI]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X ι : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qh E] [Qc X]
open Classical in
theorem ab7y
    (e : ι → Qb X V3)
    (K0 B0 : SimplicialComplex ℝ E) (hK0 : K0.faces.Finite) (hB0 : B0.faces.Finite)
    (dty : B0.space ⊆ K0.space)
    {S M : Set X} (H0 : K0.space ≃ₜ S) (g : E → X)
    (hH0 : ∀ z : K0.space, (H0 z : X) = g z)
    (abw : e5 e g K0.space)
    (f7A : ∀ z ∈ K0.space, g z ∈ M ↔ z ∈ B0.space)
    (hlocal : ∀ x ∈ S, ∃ T : Qb X V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ M ↔ psi (T y) = 0)) :
    ∃ K B : SimplicialComplex ℝ E,
      K.faces.Finite ∧ K.aqi K0 ∧ B ≤ K ∧ B.space = B0.space ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ B.vertices) → t ∈ B.faces) ∧
      (∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3) ∧
      (∀ t ∈ K.faces, t.card = 2 →
        {q : Finset E | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard =
          if t ∈ B.faces then 1 else 2) ∧
      (∀ v ∈ K.vertices, IsConnected (K.link v).space) ∧
      asa B.space := by
  classical
  have hgS (z : K0.space) : g z ∈ S := by
    rw [← hH0 z]
    exact (H0 z).property
  choose T hpoint lV ayi using fun z : K0.space => hlocal (g z) (hgS z)
  obtain ⟨K, marks, hK, asp, hmarks, ac6⟩ :=
    abw.egu K0 hK0 T lV hpoint
      (fun _ : Unit => B0) (fun _ => hB0) (fun _ => dty)
  let B := marks ()
  let H : K.space ≃ₜ S := (Homeomorph.setCongr asp.aaN).trans H0
  have hH (z : K.space) : (H z : X) = g z := hH0 ⟨z, asp.aaN ▸ z.property⟩
  have hBM (z : E) (hz : z ∈ K.space) : g z ∈ M ↔ z ∈ B.space := by
    rw [(hmarks ()).2.1]
    exact f7A z (asp.aaN ▸ hz)
  have abp : ∀ p ∈ K.vertices, ∃ C : Qb X V3,
      MapsTo g (K.jZ p).space C.source ∧
      (K.jZ p).n9 (fun z => C (g z)) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ C.source, y ∈ S ↔ ell (C y) = 0) ∧ Disjoint C.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ C.source, y ∈ S ↔ ell (C y) = 0 ∧ 0 ≤ psi (C y)) ∧
          ∀ y ∈ C.source, y ∈ M ↔ psi (C y) = 0) := by
    intro p hp
    obtain ⟨z, hsource, n8⟩ := ac6 p hp
    exact ⟨T z, hsource, n8, ayi z⟩
  obtain ⟨hpure, aKZ, abz⟩ :=
    K.kfL B hK (hmarks ()).1
      (hmarks ()).2.2 (nbo K B hK H g hH hBM abp)
  refine ⟨K, B, hK, asp, (hmarks ()).1, (hmarks ()).2.1,
    (hmarks ()).2.2, hpure, ?_, ?_, ?_⟩
  · intro t ht htc
    have hc : (K.aaQ t).vertices.ncard =
        {q : Finset E | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard := by
      simpa only [htc] using K.a7d t
    exact hc.symm.trans (aKZ t ht htc)
  · intro v hv
    simpa only [K.aYo] using abz v hv
  · exact K.qWa B hK
      (hmarks ()).1 (hmarks ()).2.2
      (nbo K B hK H g hH hBM abp)
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Geometry
open scoped Topology
universe u
namespace Poincare.Topology.Orientation.ProjectivePlane
theorem ro7
    (O : aqA E3) (c : Qb E3 E3)
    (hc : c ∈ jz E3) [Qf c.source]
    (x : c.source) (mo : aIV c hc x = 1) :
    (O.pullback (⟨c.source.domRestrict c, c.continuousOn.domRestrict⟩ : C(c.source, E3))
      c.isOpenEmbedding_restrict).aql x =
      (O.pullback (⟨Subtype.val, continuous_subtype_val⟩ : C(c.source, E3))
        c.open_source.isOpenEmbedding_subtypeVal).aql x := by
  classical
  let P := O.pullback
    (⟨c.source.domRestrict c, c.continuousOn.domRestrict⟩ : C(c.source, E3))
    c.isOpenEmbedding_restrict
  let Q := O.pullback (⟨Subtype.val, continuous_subtype_val⟩ : C(c.source, E3))
    c.open_source.isOpenEmbedding_subtypeVal
  obtain ⟨U, hU, hxU, hconst⟩ :=
    (IsLocallyConstant.iff_exists_open _).mp (P.m81 Q) x
  obtain ⟨K, hK, hxK, hKs, hf, _, _⟩ :=
    gWn c hc x.property
  have hOU : IsOpen ((Subtype.val : c.source → E3) '' U) :=
    c.open_source.isOpenMap_subtype_val U hU
  have hxOU : (x : E3) ∈ (Subtype.val : c.source → E3) '' U := ⟨x, hxU, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hOU.inter isOpen_interior).mem_nhds ⟨hxOU, hxK⟩)
  have bSx : ball (x : E3) r ⊆ K.space := fun _ hy => interior_subset (hball hy).2
  obtain ⟨t, ht, htc, hxt⟩ := K.dZM hK hxK
  obtain ⟨y, hyt, azk⟩ :=
    (convex_convexHull ℝ (t : Set E3)).cwx
      isOpen_ball ⟨x, hxt, mem_ball_self hr⟩
  let b := (K.indep ht).bY5 htc
  have aB5 : y ∈ interior (convexHull ℝ (t : Set E3)) := by
    have h := b.eBW (by simpa [b] using hyt)
    simpa [b] using h
  obtain ⟨A, hA⟩ := hf t ht
  have hdet : 0 < LinearMap.det A.toAffineMap.linear := by
    apply sign_eq_one_iff.mp
    exact (gWo c hc K hK hKs hf isOpen_ball
      (convex_ball (x : E3) r) bSx x (mem_ball_self hr)
      ⟨t, ht, htc, x, hxt, mem_ball_self hr⟩ A hA).symm.trans mo
  have hderiv : fderiv ℝ (fun z : E3 => c z) y = A.contLinear := by
    apply HasFDerivAt.fderiv
    apply A.hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds aB5] with z hz
    exact hA (interior_subset hz)
  let y' : c.source := ⟨y, hKs (bSx azk)⟩
  have hy : P.aql y' = Q.aql y' :=
    ro8 O c y' (by
      change 0 < (fderiv ℝ (fun z : E3 => c z) y).toLinearMap.det
      rw [hderiv]
      exact hdet)
  have hyU : y' ∈ U := by
    obtain ⟨z, hz, heq⟩ := (hball azk).1
    exact (Subtype.ext heq : z = y') ▸ hz
  have hcomp := hconst y' hyU
  have hJ6 : (Q.basis y').symm (P.aql y') = 1 := by
    rw [hy, ← Q.basis_one y', LinearEquiv.symm_apply_apply]
  rw [hJ6] at hcomp
  have heq := congrArg (Q.basis x) hcomp.symm
  simpa only [LinearEquiv.apply_symm_apply, aqA.basis_one] using heq
theorem abYv
    (O : aqA E3) (c : Qb E3 E3)
    (hc : c ∈ jz E3) [Qf c.source]
    (x : c.source) (abH : aIV c hc x = -1) :
    (O.pullback (⟨c.source.domRestrict c, c.continuousOn.domRestrict⟩ : C(c.source, E3))
      c.isOpenEmbedding_restrict).aql x =
      -(O.pullback (⟨Subtype.val, continuous_subtype_val⟩ : C(c.source, E3))
        c.open_source.isOpenEmbedding_subtypeVal).aql x := by
  let d := c.transHomeomorph (Homeomorph.neg E3)
  let ro9 : E3 →ᴬ[ℝ] E3 := -ContinuousAffineMap.id ℝ E3
  have hd : d ∈ jz E3 := by
    apply (amL d).mpr
    have h := (adV ro9 isOpen_univ).comp hc.1
    exact h.mono d.open_source (fun _ hz => ⟨hz, mem_univ _⟩)
  have hpos : aIV d hd x = 1 := by
    obtain ⟨A, hA⟩ := eDZ c hc x.property
    have hsign := (e3O c hc x hA).symm.trans abH
    have hdet : LinearMap.det A.toAffineMap.linear < 0 := sign_eq_neg_one_iff.mp hsign
    obtain ⟨K, hK, hxK, hKs, hf, t, ht, htc, hxt, hAt⟩ := hA
    have hD : eiN d x (-A) :=
      ⟨K, hK, hxK, hKs, hf.postcomp ro9, t, ht, htc, hxt,
        fun z hz => congrArg Neg.neg (hAt hz)⟩
    rw [e3O d hd x hD]
    apply sign_eq_one_iff.mpr
    change 0 < LinearMap.det (-A.toAffineMap.linear)
    rw [← neg_one_smul ℝ A.toAffineMap.linear, LinearMap.det_smul]
    norm_num [E3, finrank_euclideanSpace]
    exact hdet
  let : Qf d.source := d.open_source.locallyCompactSpace
  have abYw := ro7 O d hd x hpos
  let f : C(c.source, E3) := ⟨c.source.domRestrict c, c.continuousOn.domRestrict⟩
  have hcomp := aqA.pullback_comp O f negation c.isOpenEmbedding_restrict
    (Homeomorph.neg E3).isOpenEmbedding x
  have hneg := aqA.dy2
    (O.pullback negation (Homeomorph.neg E3).isOpenEmbedding) O (-1)
    (fun y => by simpa only [neg_one_zsmul] using rpa O y)
    f c.isOpenEmbedding_restrict x
  have heq := hneg.symm.trans (hcomp.trans abYw)
  convert (congrArg Neg.neg heq) using 1 <;>
    simp only [f, d, neg_one_zsmul, neg_neg]
  rfl
namespace aqA
theorem abYx
    {X : Type*} [Qc X] (O P : aqA X) (x : X) :
    (P.basis x).symm (O.aql x) = 1 ∨
      (P.basis x).symm (O.aql x) = -1 := by
  let e : ℤ ≃ₗ[ℤ] ℤ := (O.basis x).trans (P.basis x).symm
  have hmul : e 1 * e.symm 1 = 1 := by
    have h := e.apply_symm_apply 1
    rw [show e.symm 1 = e.symm 1 • (1 : ℤ) by simp, map_smul] at h
    simpa only [smul_eq_mul, mul_comm] using h
  simpa only [e, LinearEquiv.trans_apply, basis_one] using
    Int.eq_one_or_neg_one_of_mul_eq_one hmul
theorem m82
    {X Y : Type u} [Qc X] [Qc Y]
    [T2Space X] [T2Space Y] [Qf X]
    (O P : aqA Y) (a : ℤ) (f : C(X, Y))
    (hf : _root_.Topology.IsOpenEmbedding f) (x : X)
    (h : O.aql (f x) = a • P.aql (f x)) :
    (O.pullback f hf).aql x = a • (P.pullback f hf).aql x := by
  apply (bRi f hf x 3).injective
  change aJX f hf.injective x 3 _ =
    aJX f hf.injective x 3 _
  rw [map_zsmul, map_pullback, map_pullback, h]
end aqA
theorem abYy
    (O : aqA E3) (c : Qb E3 E3)
    (hc : c ∈ jz E3) [Qf c.source]
    (x : c.source) :
    (O.pullback (⟨c.source.domRestrict c, c.continuousOn.domRestrict⟩ : C(c.source, E3))
      c.isOpenEmbedding_restrict).aql x =
      (aIV c hc x : ℤ) •
      (O.pullback (⟨Subtype.val, continuous_subtype_val⟩ : C(c.source, E3))
        c.open_source.isOpenEmbedding_subtypeVal).aql x := by
  have hn := iWe c hc x
  cases hs : aIV c hc x with
  | zero => exact (hn hs).elim
  | pos => simpa using ro7 O c hc x hs
  | neg => simpa using abYv O c hc x hs
theorem abYz
    {X : Type} [Qc X] [T2Space X] [Qf X]
    (O : aqA E3) (c : Qb E3 E3)
    (hc : c ∈ jz E3)
    (f g : C(X, E3)) (hf : _root_.Topology.IsOpenEmbedding f)
    (hg : _root_.Topology.IsOpenEmbedding g)
    (q : C(X, c.source)) (hq : _root_.Topology.IsOpenEmbedding q)
    (hsource : (⟨Subtype.val, continuous_subtype_val⟩ : C(c.source, E3)).comp q = f)
    (xg : (⟨c.source.domRestrict c, c.continuousOn.domRestrict⟩ :
      C(c.source, E3)).comp q = g) (x : X) :
    (O.pullback g hg).aql x = (aIV c hc (q x) : ℤ) •
      (O.pullback f hf).aql x := by
  let : Qf c.source := c.open_source.locallyCompactSpace
  let ci : C(c.source, E3) := ⟨Subtype.val, continuous_subtype_val⟩
  let cm : C(c.source, E3) := ⟨c.source.domRestrict c, c.continuousOn.domRestrict⟩
  have ha := aqA.m82
    (O.pullback cm c.isOpenEmbedding_restrict)
    (O.pullback ci c.open_source.isOpenEmbedding_subtypeVal)
    (aIV c hc (q x) : ℤ) q hq x (abYy O c hc (q x))
  rw [aqA.pullback_comp, aqA.pullback_comp] at ha
  exact (aqA.bsN O g (cm.comp q) hg
    (c.isOpenEmbedding_restrict.comp hq) xg.symm x).trans
    (ha.trans (congrArg ((aIV c hc (q x) : ℤ) • ·)
      (aqA.bsN O (ci.comp q) f
        (c.open_source.isOpenEmbedding_subtypeVal.comp hq) hf hsource x)))
noncomputable def gc0
    {X : Type} [Qc X] [T2Space X] [Qf X]
    (P : aqA X) (O : aqA E3)
    (c : Qb X E3) : LocallyConstant c.source ℤ := by
  let : Qf c.source := c.open_source.locallyCompactSpace
  let A := P.pullback (⟨Subtype.val, continuous_subtype_val⟩ : C(c.source, X))
    c.open_source.isOpenEmbedding_subtypeVal
  let B := O.pullback (⟨c.source.domRestrict c, c.continuousOn.domRestrict⟩ : C(c.source, E3))
    c.isOpenEmbedding_restrict
  exact ⟨fun x => (B.basis x).symm (A.aql x), A.m81 B⟩
theorem abYA
    {X : Type} [Qc X] [T2Space X] [Qf X]
    (P : aqA X) (O : aqA E3)
    (c : Qb X E3) (x : c.source) :
    gc0 P O c x = 1 ∨
      gc0 P O c x = -1 := by
  exact aqA.abYx _ _ x
theorem abYB
    {X : Type} [Qc X] [T2Space X] [Qf X]
    (P : aqA X) (O : aqA E3)
    (c d : Qb X E3)
    (hcd : c.symm.trans d ∈ jz E3)
    (x : X) (hc : x ∈ c.source) (hd : x ∈ d.source) :
    gc0 P O d ⟨x, hd⟩ =
      (aIV (c.symm.trans d) hcd
        ⟨c x, c.map_source hc, by
          change c.symm (c x) ∈ d.source
          rw [c.left_inv hc]
          exact hd⟩ : ℤ) *
      gc0 P O c ⟨x, hc⟩ := by
  let W := c.source ∩ d.source
  have hW : IsOpen W := c.open_source.inter d.open_source
  let : Qf W := hW.locallyCompactSpace
  let : Qf c.source := c.open_source.locallyCompactSpace
  let : Qf d.source := d.open_source.locallyCompactSpace
  let z : W := ⟨x, hc, hd⟩
  let wi : C(W, c.source) := ⟨fun w => ⟨w.val, w.property.1⟩,
    continuous_subtype_val.subtype_mk _⟩
  let wj : C(W, d.source) := ⟨fun w => ⟨w.val, w.property.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hwi : _root_.Topology.IsOpenEmbedding wi := by
    apply c.open_source.isOpenEmbedding_subtypeVal.of_comp wi
    exact hW.isOpenEmbedding_subtypeVal
  have hwj : _root_.Topology.IsOpenEmbedding wj := by
    apply d.open_source.isOpenEmbedding_subtypeVal.of_comp wj
    exact hW.isOpenEmbedding_subtypeVal
  let ci : C(c.source, E3) := ⟨c.source.domRestrict c, c.continuousOn.domRestrict⟩
  let cj : C(d.source, E3) := ⟨d.source.domRestrict d, d.continuousOn.domRestrict⟩
  let ii : C(c.source, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let ij : C(d.source, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let Qi := O.pullback (ci.comp wi) (c.isOpenEmbedding_restrict.comp hwi)
  let Qj := O.pullback (cj.comp wj) (d.isOpenEmbedding_restrict.comp hwj)
  let A := P.pullback (ii.comp wi) (c.open_source.isOpenEmbedding_subtypeVal.comp hwi)
  let li := gc0 P O c ⟨x, hc⟩
  let lj := gc0 P O d ⟨x, hd⟩
  have hi : A.aql z = li • Qi.aql z := by
    have h := aqA.m82
      (P.pullback ii c.open_source.isOpenEmbedding_subtypeVal)
      (O.pullback ci c.isOpenEmbedding_restrict) li wi hwi z
      (by
        rw [← aqA.basis_apply]
        exact (((O.pullback ci c.isOpenEmbedding_restrict).basis ⟨x, hc⟩).apply_symm_apply _).symm)
    simpa only [aqA.pullback_comp] using h
  have hj : A.aql z = lj • Qj.aql z := by
    have h := aqA.m82
      (P.pullback ij d.open_source.isOpenEmbedding_subtypeVal)
      (O.pullback cj d.isOpenEmbedding_restrict) lj wj hwj z
      (by
        rw [← aqA.basis_apply]
        exact (((O.pullback cj d.isOpenEmbedding_restrict).basis ⟨x, hd⟩).apply_symm_apply _).symm)
    simp only [aqA.pullback_comp] at h
    convert h using 1
    rfl
  let t := c.symm.trans d
  have hqmem (w : W) : c w.val ∈ t.source := by
    refine ⟨c.map_source w.property.1, ?_⟩
    change c.symm (c w.val) ∈ d.source
    rw [c.left_inv w.property.1]
    exact w.property.2
  let q : C(W, t.source) := ⟨fun w => ⟨c w.val, hqmem w⟩,
    (ci.continuous.comp wi.continuous).subtype_mk _⟩
  have hq : _root_.Topology.IsOpenEmbedding q := by
    apply t.open_source.isOpenEmbedding_subtypeVal.of_comp q
    exact c.isOpenEmbedding_restrict.comp hwi
  let s : ℤ := aIV t hcd (q z)
  have hsign : Qj.aql z = s • Qi.aql z := by
    apply abYz O t hcd
      (ci.comp wi) (cj.comp wj) (c.isOpenEmbedding_restrict.comp hwi)
      (d.isOpenEmbedding_restrict.comp hwj) q hq rfl
    ext w : 1
    change d (c.symm (c w.val)) = d w.val
    rw [c.left_inv w.property.1]
  have heq : li = lj * s := by
    apply (Qi.basis z).injective
    rw [aqA.basis_apply, aqA.basis_apply, mul_smul]
    exact hi.symm.trans (hj.trans (congrArg (lj • ·) hsign))
  have hn := iWe t hcd (q z)
  change lj = s * li
  cases hs : aIV t hcd (q z) <;> simp_all [s]
theorem iZZ
    {X : Type} {ι : Type*} [Qc X] [T2Space X] [Qf X]
    (P : aqA X) (O : aqA E3)
    (e : ι → Qb X E3)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz E3) :
    ∃ label : ∀ i, LocallyConstant (e i).source buv,
      ∀ i j (x : X) (hi : x ∈ (e i).source) (hj : x ∈ (e j).source),
        (label j ⟨x, hj⟩).val =
          a8o e he i j ⟨x, hi, hj⟩ * (label i ⟨x, hi⟩).val := by
  let f (i : ι) := gc0 P O (e i)
  have hn (i : ι) (x : (e i).source) : SignType.sign (f i x) ≠ 0 := by
    rcases abYA P O (e i) x with h | h <;>
      simp [f, h]
  let label (i : ι) : LocallyConstant (e i).source buv :=
    ⟨fun x => ⟨SignType.sign (f i x), hn i x⟩,
      (IsLocallyConstant.iff_continuous _).mpr
        (((f i).isLocallyConstant.comp SignType.sign).continuous.subtype_mk _)⟩
  refine ⟨label, ?_⟩
  intro i j x hi hj
  have h := congrArg SignType.sign
    (abYB P O (e i) (e j) (he i j) x hi hj)
  rw [sign_mul] at h
  have hs (s : SignType) : SignType.sign (s : ℤ) = s := by cases s <;> decide
  rw [hs] at h
  exact h
end Poincare.Topology.Orientation.ProjectivePlane
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem acA7
    {E Q₀ Q₁ W₀ W₁ : Set P2} {a₀ b₀ a₁ b₁ : P2}
    (hE : c8 P2 E (((E ∩ (Q₀ ∪ Q₁)) ∪ W₀) ∪ W₁))
    (hW₀ : c8 ℝ W₀ {a₀, b₀})
    (hW₁ : c8 ℝ W₁ {a₁, b₁})
    (geC : Disjoint W₀ W₁) (hQ₀ : IsClosed Q₀) (hQ₁ : IsClosed Q₁)
    (bYP : Disjoint Q₀ Q₁)
    (i2Y : W₀ ∩ Q₀ = {a₀}) (i2Z : W₀ ∩ Q₁ = {b₀})
    (i20 : W₁ ∩ Q₀ = {a₁}) (i21 : W₁ ∩ Q₁ = {b₁}) :
    c8 ℝ (E ∩ Q₀) {a₀, a₁} ∧
      c8 ℝ (E ∩ Q₁) {b₀, b₁} := by
  have ha₀ : a₀ ∈ Q₀ := (i2Y.symm.subset rfl).2
  have hb₀ : b₀ ∈ Q₁ := (i2Z.symm.subset rfl).2
  have ha₁ : a₁ ∈ Q₀ := (i20.symm.subset rfl).2
  have hb₁ : b₁ ∈ Q₁ := (i21.symm.subset rfl).2
  have hab₀ : a₀ ≠ b₀ := fun h ↦ disjoint_left.mp bYP ha₀ (h ▸ hb₀)
  have hab₁ : a₁ ≠ b₁ := fun h ↦ disjoint_left.mp bYP ha₁ (h ▸ hb₁)
  obtain ⟨V, hV, i22, hinter⟩ := hE.bG2 hW₀
    (fun _ h ↦ Or.inl (Or.inr h)) hab₀
  have hW₁V : W₁ ⊆ V := by
    intro x hx
    rcases i22.symm.subset (Or.inr hx) with hx₀ | hxV
    · exact (disjoint_left.mp geC hx₀ hx).elim
    · exact hxV
  have rP : Disjoint W₁ ({a₀, b₀} : Set P2) := geC.symm.mono_right hW₀.1
  obtain ⟨L, R, c, d, hpair, _, hL, hR, hLR, hcover, hLW₁, hW₁R⟩ :=
    q2g hV hW₁ hW₁V hab₀ hab₁ rP
  have hLV : L ⊆ V := (subset_union_left.trans subset_union_left).trans hcover.subset
  have hRV : R ⊆ V := subset_union_right.trans hcover.subset
  have hLq : L ⊆ ((E ∩ (Q₀ ∪ Q₁)) ∪ W₀) ∪ W₁ :=
    hLV.trans (subset_union_right.trans i22.subset)
  have hRq : R ⊆ ((E ∩ (Q₀ ∪ Q₁)) ∪ W₀) ∪ W₁ :=
    hRV.trans (subset_union_right.trans i22.subset)
  have ksX : a₀ ∈ L := hL.1 (Or.inl rfl)
  have ksY : b₀ ∈ R := hR.1 (Or.inr rfl)
  have hLW₀ : L ∩ W₀ = {a₀} := by
    apply Subset.antisymm
    · intro x hx
      rcases hinter.subset ⟨hx.2, hLV hx.1⟩ with he | he
      · exact he
      · exact (disjoint_left.mp hLR hx.1 (he ▸ ksY)).elim
    · rintro x rfl
      exact ⟨ksX, hW₀.1 (Or.inl rfl)⟩
  have hRW₀ : R ∩ W₀ = {b₀} := by
    apply Subset.antisymm
    · intro x hx
      rcases hinter.subset ⟨hx.2, hRV hx.1⟩ with he | he
      · exact (disjoint_left.mp hLR (he ▸ ksX) hx.1).elim
      · exact he
    · rintro x rfl
      exact ⟨ksY, hW₀.1 (Or.inr rfl)⟩
  have hcQ : c ∈ Q₀ ∪ Q₁ := by
    rcases hpair.subset (Or.inl rfl) with h | h
    · exact Or.inl (h ▸ ha₁)
    · exact Or.inr (h ▸ hb₁)
  have hdQ : d ∈ Q₀ ∪ Q₁ := by
    rcases hpair.subset (Or.inr rfl) with h | h
    · exact Or.inl (h ▸ ha₁)
    · exact Or.inr (h ▸ hb₁)
  have hLQ : L ⊆ Q₀ ∪ Q₁ := by
    intro x hx
    rcases hLq hx with (hxQ | hxW) | hxW
    · exact hxQ.2
    · exact Or.inl ((hLW₀.subset ⟨hx, hxW⟩) ▸ ha₀)
    · exact (hLW₁.subset ⟨hx, hxW⟩) ▸ hcQ
  have hRQ : R ⊆ Q₀ ∪ Q₁ := by
    intro x hx
    rcases hRq hx with (hxQ | hxW) | hxW
    · exact hxQ.2
    · exact Or.inr ((hRW₀.subset ⟨hx, hxW⟩) ▸ hb₀)
    · exact (hW₁R.subset ⟨hxW, hx⟩) ▸ hdQ
  have ngH : L ⊆ Q₀ := by
    rcases bUP hL.isConnected.isPreconnected hQ₀ hQ₁
      hLQ bYP.inter_eq (disjoint_empty _) with h | h
    · exact h
    · exact (disjoint_left.mp bYP ha₀ (h ksX)).elim
  have ngI : R ⊆ Q₁ := by
    rcases bUP hR.isConnected.isPreconnected hQ₀ hQ₁
      hRQ bYP.inter_eq (disjoint_empty _) with h | h
    · exact (disjoint_left.mp bYP (h ksY) hb₀).elim
    · exact h
  have hc : c = a₁ := by
    rcases hpair.subset (Or.inl rfl) with h | h
    · exact h
    · exact (disjoint_left.mp bYP (ngH (hL.1 (Or.inr rfl))) (h ▸ hb₁)).elim
  have hd : d = b₁ := by
    rcases hpair.subset (Or.inr rfl) with h | h
    · exact (disjoint_left.mp bYP (h ▸ ha₁) (ngI (hR.1 (Or.inl rfl)))).elim
    · exact h
  subst c d
  have hLE : L = E ∩ Q₀ := by
    apply Subset.antisymm (show L ⊆ E ∩ Q₀ from fun _ hx ↦ ⟨hE.1 (hLq hx), ngH hx⟩)
    intro x hx
    rcases i22.symm.subset (Or.inl (Or.inl ⟨hx.1, Or.inl hx.2⟩)) with hxW | hxV
    · have he := i2Y.subset ⟨hxW, hx.2⟩
      exact he ▸ ksX
    · rcases hcover.symm.subset hxV with (hxL | hxW) | hxR
      · exact hxL
      · exact (i20.subset ⟨hxW, hx.2⟩) ▸ hL.1 (Or.inr rfl)
      · exact (disjoint_left.mp bYP hx.2 (ngI hxR)).elim
  have hRE : R = E ∩ Q₁ := by
    apply Subset.antisymm (show R ⊆ E ∩ Q₁ from fun _ hx ↦ ⟨hE.1 (hRq hx), ngI hx⟩)
    intro x hx
    rcases i22.symm.subset (Or.inl (Or.inl ⟨hx.1, Or.inr hx.2⟩)) with hxW | hxV
    · exact (i2Z.subset ⟨hxW, hx.2⟩) ▸ ksY
    · rcases hcover.symm.subset hxV with (hxL | hxW) | hxR
      · exact (disjoint_left.mp bYP (ngH hxL) hx.2).elim
      · exact (i21.subset ⟨hxW, hx.2⟩) ▸ hR.1 (Or.inl rfl)
      · exact hxR
  exact ⟨hLE ▸ hL, hRE ▸ (by simpa only [pair_comm] using hR)⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry unitInterval
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qa U] [Qe ℝ U]
  [Qa E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qa V] [Qe ℝ V] [FiniteDimensional ℝ V]
  [Qc M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
structure bjO {s t : Stage e S f r C} (step : Step s t)
    (K K₀ K₁ : SimplicialComplex ℝ V) (j : V → t.Carrier)
    (Q : Qb t.Carrier E)
    (B : Qb s.Carrier E) (J : SimplicialComplex ℝ E)
    (U : K.faces → Set t.Carrier) (R wS : Set M) (boundary : Bool) where
  support : SimplicialComplex ℝ E
  source : SimplicialComplex ℝ E
  bQZ : SimplicialComplex ℝ E
  targets : K₀.faces → SimplicialComplex ℝ E
  plane : AffineSubspace ℝ E
  duA : support.faces.Finite
  fv0 : Convex ℝ support.space
  support_subset : support.space ⊆ J.space
  cVO : support.space ⊆ Q.target
  gac : support.space ⊆ B.target
  a9B : source.faces.Finite
  f9N : bQZ.faces.Finite
  ayU : source.space = Q '' (j '' K₁.space ∩ Q.source) ∩ support.space
  ci5 : bQZ.space = Q '' (j '' K₀.space ∩ Q.source) ∩ support.space
  rBw : bQZ.space ⊆ source.space
  ayI : source.space ⊆ support.space
  ehh : ∀ x ∈ K₁.space,
    x ∉ K₀.space → Q (j x) ∈ interior support.space
  rBx : source.space ∩ frontier support.space ⊆ bQZ.space
  cMA : ∀ a, (targets a).faces.Finite
  e3b : ∀ a : K₀.faces,
    (targets a).space = B '' (((step.projection ∘ step.inclusion) ∘ j) ''
      convexHull ℝ (a.val : Set V) ∩ B.source) ∩ support.space
  eDw : ∀ a b, b ∈ (targets a).faces → b.card ≤ a.val.card
  subdivision : SimplicialComplex ℝ E
  aJV : SimplicialComplex ℝ E
  aH3 : SimplicialComplex ℝ E
  duy : subdivision.faces.Finite
  fvV : subdivision.aqi support
  cw6 : aJV ≤ subdivision
  dux : aJV.space = source.space
  cw5 : aH3 ≤ aJV
  bU8 : aH3.space = bQZ.space
  eDy : ∀ a ∈ aJV.faces,
    (∀ v ∈ a, v ∈ aH3.vertices) → a ∈ aH3.faces
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  coordinates : aCl support.space bQZ.space epsilon
  bQ6 : subdivision.n9 (coordinates.map 1)
  fvW : SimplicialComplex ℝ E
  kj7 : fvW.faces.Finite
  kj8 : fvW.space = coordinates.map 1 '' source.space
  position : ∀ a b, b ∈ aJV.faces → b ∉ aH3.faces →
    ∀ c, c ∈ (targets a).faces →
      affineSpan ℝ (coordinates.map 1 '' (b : Set E) ∪ (c : Set E)) = plane ∨
        Disjoint (intrinsicInterior ℝ (convexHull ℝ (coordinates.map 1 '' (b : Set E))))
          (convexHull ℝ (c : Set E))
  rBy : boundary = true → support.space = J.space
  nfX : boundary = true →
    ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
      (plane : Set E) = {z | ell z = 0} ∧ plane.direction = ell.toAffineMap.linear.ker ∧
      source.space ⊆ plane ∧ (∀ a, (targets a).space ⊆ plane) ∧
      ∀ a z, ell (coordinates.map a z) = ell z
  gVV : boundary = false → plane = ⊤
  ambient : I → t.Carrier ≃ₜ t.Carrier
  kkm : Qo (fun z : I × t.Carrier => ambient z.1 z.2)
  bp3 : Qo (fun z : I × t.Carrier => (ambient z.1).symm z.2)
  zero : ∀ x, ambient 0 x = x
  dgU : ∀ a, EqOn (ambient a) (Q.symm ∘ coordinates.map a ∘ Q) Q.source
  exterior : ∀ a, EqOn (ambient a) id (Q.symm '' support.space)ᶜ
  gVa : ∀ a, EqOn (ambient a) id (j '' K₀.space)
  region : ∀ a, (ambient a) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R
  mark : ∀ a, (ambient a) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS
  eid : boundary = false →
    ∀ a, EqOn (ambient a) id (frontier (t.projection ⁻¹' R))
  bnz : ∀ a k l, (t.charts k).symm.trans
    ((ambient a).toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz E
  rBz : ∀ a k l, (t.charts k).symm.trans
    ((ambient a).symm.toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz E
  retained : ∀ a b, MapsTo (ambient a ∘ j) (convexHull ℝ (b.val : Set V)) (U b)
end Geometry.aaU
end
section
open Set Geometry Topology
namespace PoincareMT.aY.aIt
theorem acvN
    {E F X : Type*} [Qa E] [Qe ℝ E]
    [Qa F] [Qe ℝ F]
    {S : Set E} {T : Set F} {f : E → X} {g : F → X} {Q B : Set F}
    (D : aIt S T f g Q)
    (h : ¬ ∃ i, Disjoint (D.pieces i) B) :
    ∀ x : (T ∩ g ⁻¹' (f '' S) : Set F),
      ∃ y : (T ∩ g ⁻¹' (f '' S) : Set F),
        ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : F) ∈ B := by
  classical
  have hright : ∀ x : D.right.space, ∃ y : D.right.space,
      ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : F) ∈ B := by
    intro x
    let i := D.intrinsic (ConnectedComponents.mk x)
    obtain ⟨y, hy, hyB⟩ := not_disjoint_iff.mp (show ¬ Disjoint (D.pieces i) B from fun hi ↦ h ⟨i, hi⟩)
    have hyS := D.cover.symm.subset (mem_iUnion.mpr ⟨i, hy⟩)
    exact ⟨⟨y, hyS⟩, D.intrinsic.injective ((D.fyH ⟨y, hyS⟩ i).mpr hy).symm, hyB⟩
  have hs : D.right.space = T ∩ g ⁻¹' (f '' S) := D.bcY
  rw [hs] at hright
  exact hright
theorem acvX
    {E F X : Type*} [Qa E] [Qe ℝ E]
    [Qa F] [Qe ℝ F]
    {S : Set E} {T : Set F} {f : E → X} {g : F → X} {Q : Set F}
    (D : aIt S T f g Q)
    (fq : ∀ x : (T ∩ g ⁻¹' (f '' S) : Set F),
      ∃ y : (T ∩ g ⁻¹' (f '' S) : Set F),
        ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : F) ∈ Q) :
    ∀ i, c8 ℝ (D.pieces i) (D.pieces i ∩ Q) := by
  have hright : ∀ x : D.right.space, ∃ y : D.right.space,
      ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : F) ∈ Q := by
    have hs : D.right.space = T ∩ g ⁻¹' (f '' S) := D.bcY
    rw [hs]
    exact fq
  intro i
  rcases D.models i with hi | ⟨_, _, _, _, _, hd⟩
  · exact hi
  · obtain ⟨x, hx⟩ := (D.topology i).2.1.nonempty
    have hxS := D.cover.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)
    obtain ⟨y, hxy, hyQ⟩ := hright ⟨x, hxS⟩
    have hxi := (D.fyH ⟨x, hxS⟩ i).mpr hx
    have hyi : (y : F) ∈ D.pieces i := (D.fyH y i).mp
      ((congrArg D.intrinsic hxy).symm.trans hxi)
    exact (disjoint_left.mp hd hyi hyQ).elim
end PoincareMT.aY.aIt
end
section
open Set
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem acvR
    {κ : Type*} [Finite κ] [Nonempty κ]
    {S T : Set P2} (W : κ → Set P2) (a b : κ → P2)
    (hS : c8 P2 S (frontier S))
    (hT : c8 P2 T (frontier T)) (hST : S ⊆ interior T)
    (hW : ∀ i, c8 ℝ (W i) {a i, b i})
    (hab : ∀ i, a i ≠ b i)
    (ha : ∀ i, a i ∈ frontier T) (hb : ∀ i, b i ∈ frontier T)
    (kZ : ∀ i, W i \ {a i, b i} ⊆ interior T)
    (hWS : ∀ i, Disjoint (W i) S)
    (hdis : Pairwise (fun i j ↦ Disjoint (W i) (W j))) :
    ∃ (i : κ) (D B U V : Set P2),
      c8 ℝ U {a i, b i} ∧ c8 ℝ V {a i, b i} ∧
      U ∪ V = frontier T ∧ U ∩ V = {a i, b i} ∧
      c8 P2 D (U ∪ W i) ∧
      c8 P2 B (W i ∪ V) ∧
      D ∪ B = T ∧ D ∩ B = W i ∧
      D ∩ frontier T = U ∧ B ∩ frontier T = V ∧
      S ⊆ interior B ∧ Disjoint D S ∧ D ⊆ T \ S ∧
      (∀ j, j ≠ i → Disjoint D (W j)) ∧
      ∀ K : Set P2, IsPreconnected K → K ⊆ T → Disjoint K (W i) →
        (K ∩ S).Nonempty → Disjoint D K := by
  classical
  choose D B U V hU hV hUV cpE hD hB hcover hinter hDU hBV e5v hDS hDT aas
    using fun i ↦ rA6 hS hT hST (hW i) (hab i)
      (ha i) (hb i) (kZ i) (hWS i)
  obtain ⟨d, hd⟩ := (finite_range D).isPWO.exists_minimal (range_nonempty D)
  obtain ⟨i, rfl⟩ := hd.1
  have kO (j : κ) (hji : j ≠ i) : Disjoint (D i) (W j) := by
    have hWT : W j ⊆ T := by
      intro x hx
      by_cases rP : x ∈ ({a j, b j} : Set P2)
      · rcases rP with rfl | rfl
        · exact hT.1 (ha j)
        · exact hT.1 (hb j)
      · exact interior_subset (kZ j ⟨hx, rP⟩)
    rcases bUP (hW j).isConnected.isPreconnected
        (hD i).isCompact.isClosed (hB i).isCompact.isClosed
        (hWT.trans (hcover i).symm.subset) (hinter i) (hdis hji) with hjD | hjB
    · have acvT : Disjoint (B i) (W j) := by
        refine disjoint_left.mpr fun x hxB hxW ↦ ?_
        exact disjoint_left.mp (hdis hji) hxW ((hinter i).subset ⟨hjD hxW, hxB⟩)
      have rA7 : B i ⊆ B j := by
        have hBiT : B i ⊆ T := subset_union_right.trans (hcover i).subset
        rcases bUP (hB i).isConnected.isPreconnected
            (hD j).isCompact.isClosed (hB j).isCompact.isClosed
            (hBiT.trans (hcover j).symm.subset) (hinter j) acvT with hiD | hiB
        · obtain ⟨x, hxS⟩ := hS.isConnected.nonempty
          exact (disjoint_left.mp (hDS j)
            (hiD (interior_subset (e5v i hxS))) hxS).elim
        · exact hiB
      have rA8 : D j ⊆ D i := by
        intro x rA9
        by_contra rBa
        have f63 : x ∈ B i := ((hcover i).symm.subset (hDT j rA9).1).resolve_left rBa
        exact rBa (hjD ((hinter j).subset ⟨rA9, rA7 f63⟩))
      have heq : D i = D j := Subset.antisymm (hd.2 (mem_range_self j) rA8) rA8
      have nfN : a i ∈ W i := (hW i).1 (by simp)
      have haiD : a i ∈ D j := heq ▸ ((hinter i).symm.subset nfN).1
      have haiB : a i ∈ B j := rA7 ((hinter i).symm.subset nfN).2
      exact (disjoint_left.mp (hdis hji) ((hinter j).subset ⟨haiD, haiB⟩) nfN).elim
    · exact disjoint_left.mpr fun x hxD hxW ↦
        disjoint_left.mp (hdis hji) hxW ((hinter i).subset ⟨hxD, hjB hxW⟩)
  exact ⟨i, D i, B i, U i, V i, hU i, hV i, hUV i, cpE i, hD i, hB i,
    hcover i, hinter i, hDU i, hBV i, e5v i, hDS i, hDT i, kO, aas i⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry Topology
namespace PoincareMT.aY
theorem keY
    {E F X ι : Type*} [Qa E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qe ℝ F]
    [FiniteDimensional ℝ F] [Qc X] [T2Space X]
    {e : ι → Qb X (Fin 3 → ℝ)}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz (Fin 3 → ℝ))
    (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ F)
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    {f : E → X} {g : F → X}
    (hf : e5 e f K.space) (hg : e5 e g L.space)
    (hfi : InjOn f K.space) (hgi : InjOn g L.space) (Q : Set E) (T : Set F)
    (apy : ∀ x ∈ K.space, ∀ y ∈ L.space, f x = g y → (x ∈ Q ↔ y ∈ T))
    (fq : ∀ y ∈ L.space ∩ T, g y ∈ f '' K.space →
      Nonempty (aes e (f '' K.space) (g '' L.space) (g y) true))
    (hinterior : ∀ y ∈ L.space \ T, g y ∈ f '' K.space →
      Nonempty (aes e (f '' K.space) (g '' L.space) (g y) false)) :
    Nonempty (aIt K.space L.space f g T) ∧
      Nonempty (aIt L.space K.space g f Q) := by
  refine ⟨iOv he K L hK hL hf hg hfi hgi T
    fq hinterior,?_⟩
  apply iOv he L K hL hK hg hf hgi hfi Q
  · intro x hx hxy
    obtain ⟨y,hy,hyx⟩ := hxy
    obtain ⟨C⟩ := fq y ⟨hy,(apy x hx.1 y hy hyx.symm).mp hx.2⟩
      ⟨x,hx.1,hyx.symm⟩
    exact hyx ▸ ⟨C.swap⟩
  · intro x hx hxy
    obtain ⟨y,hy,hyx⟩ := hxy
    obtain ⟨C⟩ := hinterior y ⟨hy,fun h => hx.2
      ((apy x hx.1 y hy hyx.symm).mpr h)⟩ ⟨x,hx.1,hyx.symm⟩
    exact hyx ▸ ⟨C.swap⟩
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
open Classical in
theorem aIt.gSn
    {E F X : Type*} [Qa E] [Qe ℝ E]
    [Qa F] [Qe ℝ F]
    {S : Set E} {T : Set F} {f : E → X} {g : F → X} {rim : Set F}
    (D : aIt S T f g rim)
    (i : D.right.lJ.pZ.ConnectedComponent) :
    IsClosed ((T ∩ g ⁻¹' (f '' S)) \ D.pieces i) := by
  classical
  let := D.dtC
  have heq : (T ∩ g ⁻¹' (f '' S)) \ D.pieces i =
      ⋃ j : {j // j ≠ i}, D.pieces j := by
    ext x
    constructor
    · rintro ⟨hx,hxi⟩
      have hx' : x ∈ D.right.space := D.bcY.symm.subset hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp (D.cover.subset hx')
      exact mem_iUnion.mpr ⟨⟨j,fun h => hxi (h ▸ hj)⟩,hj⟩
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact ⟨D.bcY.subset (D.cover.symm.subset (mem_iUnion.mpr ⟨j,hj⟩)),
        fun hi => disjoint_left.mp (D.disjoint j.property) hj hi⟩
  rw [heq]
  exact isClosed_iUnion_of_finite fun j => (D.topology j).1.isClosed
open Classical in
theorem aIt.acqP
    {E F X : Type*} [Qa E] [Qe ℝ E]
    [Qa F] [Qe ℝ F]
    {S : Set E} {T : Set F} {f : E → X} {g : F → X} {rim : Set F}
    (D : aIt S T f g rim)
    (h : ¬ ∃ i, Disjoint (D.pieces i) rim) :
    ∀ x : (T ∩ g ⁻¹' (f '' S) : Set F),
      ∃ y : (T ∩ g ⁻¹' (f '' S) : Set F),
        ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : F) ∈ rim := by
  classical
  have hh : ∀ x : D.right.space, ∃ y : D.right.space,
      ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : F) ∈ rim := by
    intro x
    let i := D.intrinsic (ConnectedComponents.mk x)
    have hnot : ¬ Disjoint (D.pieces i) rim := fun hi => h ⟨i,hi⟩
    obtain ⟨y,hy,hyr⟩ := not_disjoint_iff.mp hnot
    have hyS := D.cover.symm.subset (mem_iUnion.mpr ⟨i,hy⟩)
    exact ⟨⟨y,hyS⟩,D.intrinsic.injective ((D.fyH ⟨y,hyS⟩ i).mpr hy).symm,hyr⟩
  have hs : D.right.space = T ∩ g ⁻¹' (f '' S) := D.bcY
  rw [hs] at hh
  exact hh
end PoincareMT.aY
end
section
open Set Geometry Filter
open scoped Topology
namespace Geometry.SimplicialComplex
theorem acrm
    {E V X : Type*} [Qa E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qa V] [Qe ℝ V]
    [Qc X] [T2Space X] [Qh E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hgc : Qs g K.space) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces)
    {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxK : x ∈ interior K.space)
    (B : Qb X V)
    (k9 : ∀ t ∈ K.faces, s ⊆ t →
      MapsTo g (convexHull ℝ (t : Set E)) B.source ∧
      ∃ A : E →ᴬ[ℝ] V, EqOn (B ∘ g) A (convexHull ℝ (t : Set E))) :
    (K.ags s).faces.Finite ∧
    (K.ags s).space ⊆ K.space ∧
    x ∈ interior (K.ags s).space ∧
    MapsTo g (K.ags s).space B.source ∧
    (K.ags s).n9 (B ∘ g) ∧
    InjOn (B ∘ g) (K.ags s).space ∧
    ∃ W : Set X, IsOpen W ∧ g x ∈ W ∧
      ∀ y ∈ W, y ∈ g '' K.space ↔ y ∈ g '' (K.ags s).space := by
  have hTK : (K.ags s).space ⊆ K.space :=
    zV (K.geg s)
  have hnhds := K.dto hK hs
    ⟨x, interior_subset hxK⟩ hx
  obtain ⟨V, hVT, hV, hxV⟩ := mem_nhds_iff.mp hnhds
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp hV
  have hxU : x ∈ U := hUV.symm.subset hxV
  have hUT : interior K.space ∩ U ⊆ (K.ags s).space := by
    intro z hz
    exact hVT (hUV.subset (show (⟨z, interior_subset hz.1⟩ : K.space) ∈
      (Subtype.val : K.space → E) ⁻¹' U from hz.2))
  have hxT : x ∈ interior (K.ags s).space :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((isOpen_interior.inter hU).mem_nhds ⟨hxK, hxU⟩) hUT)
  have hmap : MapsTo g (K.ags s).space B.source := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_space_iff.mp hz
    exact (k9 (s ∪ t) ht.2 Finset.subset_union_left).1
      (convexHull_mono Finset.subset_union_right hzt)
  have q7 : (K.ags s).n9 (B ∘ g) := by
    intro t ht
    obtain ⟨A, hA⟩ := (k9 (s ∪ t) ht.2 Finset.subset_union_left).2
    exact ⟨A, hA.mono (convexHull_mono Finset.subset_union_right)⟩
  have jU : InjOn (B ∘ g) (K.ags s).space := by
    intro a ha b hb heq
    exact hgi (hTK ha) (hTK hb) (B.injOn (hmap ha) (hmap hb) heq)
  have hcompact : Qm (g '' (K.space \ (interior K.space ∩ U))) :=
    ((K.adC hK).diff (isOpen_interior.inter hU)).image_of_continuousOn
      (hgc.mono sdiff_subset)
  refine ⟨gZf hK s, hTK, hxT, hmap, q7, jU,
    (g '' (K.space \ (interior K.space ∩ U)))ᶜ, hcompact.isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨z, hz, heq⟩
    exact hz.2 ((hgi hz.1 (interior_subset hxK) heq).symm ▸ ⟨hxK, hxU⟩)
  · intro y hy
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzU : z ∈ interior K.space ∩ U := by
        by_contra hn
        exact hy ⟨z, ⟨hz, hn⟩, rfl⟩
      exact ⟨z, hUT hzU, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact mem_image_of_mem g (hTK hz)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.cFi
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
theorem rzx
    {X : Type*} (f : Fin 8 → P2 → X)
    (hfi : ∀ i, InjOn (f i) Rect)
    (ajN : ∀ i j : Fin 8, i.val + 1 = j.val → ∀ t ∈ I, f i (1,t) = f j (0,t))
    (lZ : ∀ t ∈ I, f 7 (1,t) = f 0 (0,t))
    (kS : ∀ i j : Fin 8, i.val + 1 = j.val →
      (f i '' Rect) ∩ (f j '' Rect) = f i '' ({1} ×ˢ I))
    (j6 : (f 0 '' Rect) ∩ (f 7 '' Rect) = f 0 '' ({0} ×ˢ I))
    (acH : ∀ i j : Fin 8, i.val + 1 < j.val →
      ¬ (i = 0 ∧ j = 7) → Disjoint (f i '' Rect) (f j '' Rect))
    {i j : Fin 8} (hij : i < j) {x y : P2} (hx : x ∈ Rect) (hy : y ∈ Rect)
    (hxy : f i x = f j y) :
    (i.val + 1 = j.val ∧ x.1 = 1 ∧ y.1 = 0 ∧ x.2 = y.2) ∨
      (i = 0 ∧ j = 7 ∧ x.1 = 0 ∧ y.1 = 1 ∧ x.2 = y.2) := by
  have hboth : f i x ∈ (f i '' Rect) ∩ (f j '' Rect) :=
    ⟨⟨x,hx,rfl⟩,⟨y,hy,hxy.symm⟩⟩
  by_cases hn : i.val + 1 = j.val
  · obtain ⟨z,hz,hzx⟩ := (kS i j hn).subset hboth
    have neB : z ∈ Rect := ⟨by rw [hz.1]; norm_num,hz.2⟩
    have bcz : z = x := hfi i neB hx hzx
    have hx1 : x.1 = 1 := bcz ▸ hz.1
    have hy0 : (0,x.2) ∈ Rect := ⟨by norm_num,hx.2⟩
    have heq : (0,x.2) = y := hfi j hy0 hy
      ((ajN i j hn x.2 hx.2).symm.trans (by simpa only [← hx1,Prod.mk.eta] using hxy))
    have htime := congrArg (fun z : P2 => z.2) heq
    exact Or.inl ⟨hn,hx1,(congrArg Prod.fst heq).symm,htime⟩
  · have hlt : i.val + 1 < j.val := by have hi : i.val < j.val := hij; omega
    have rP : i = 0 ∧ j = 7 := by
      by_contra h
      exact (Set.disjoint_left.mp (acH i j hlt h)) hboth.1 hboth.2
    rcases rP with ⟨rfl,rfl⟩
    obtain ⟨z,hz,hzx⟩ := j6.subset hboth
    have neB : z ∈ Rect := ⟨by rw [hz.1]; norm_num,hz.2⟩
    have bcz : z = x := hfi 0 neB hx hzx
    have hx0 : x.1 = 0 := bcz ▸ hz.1
    have hy1 : (1,x.2) ∈ Rect := ⟨by norm_num,hx.2⟩
    have heq : (1,x.2) = y := hfi 7 hy1 hy
      ((lZ x.2 hx.2).trans (by simpa only [← hx0,Prod.mk.eta] using hxy))
    have htime := congrArg (fun z : P2 => z.2) heq
    exact Or.inr ⟨rfl,rfl,hx0,(congrArg Prod.fst heq).symm,htime⟩
theorem aco4
    {X : Type*} (f : Fin 8 → P2 → X) (g : P2 → X)
    (hfi : ∀ i, InjOn (f i) Rect)
    (ajN : ∀ i j : Fin 8, i.val + 1 = j.val → ∀ t ∈ I, f i (1,t) = f j (0,t))
    (lZ : ∀ t ∈ I, f 7 (1,t) = f 0 (0,t))
    (kS : ∀ i j : Fin 8, i.val + 1 = j.val →
      (f i '' Rect) ∩ (f j '' Rect) = f i '' ({1} ×ˢ I))
    (j6 : (f 0 '' Rect) ∩ (f 7 '' Rect) = f 0 '' ({0} ×ˢ I))
    (acH : ∀ i j : Fin 8, i.val + 1 < j.val →
      ¬ (i = 0 ∧ j = 7) → Disjoint (f i '' Rect) (f j '' Rect))
    (hvalue : ∀ i p, p ∈ block i → g p = f i (p.1 - i.val,p.2)) :
    ∀ p ∈ Icc (0 : ℝ) 8 ×ˢ I, ∀ q ∈ Icc (0 : ℝ) 8 ×ˢ I,
      g p = g q ↔ p = q ∨ (p.1 = 0 ∧ q.1 = 8 ∧ p.2 = q.2) ∨
        (q.1 = 0 ∧ p.1 = 8 ∧ q.2 = p.2) := by
  have hclosed (t : ℝ) (ht : t ∈ I) : g (0,t) = g (8,t) := by
    rw [hvalue 0 _ (by exact ⟨by norm_num,ht⟩),
      hvalue 7 _ (by exact ⟨by norm_num,ht⟩)]
    norm_num
    exact (lZ t ht).symm
  have yI (p q : P2) (hp : p ∈ Icc (0 : ℝ) 8 ×ˢ I)
      (hq : q ∈ Icc (0 : ℝ) 8 ×ˢ I) (heq : g p = g q) :
      p = q ∨ (p.1 = 0 ∧ q.1 = 8 ∧ p.2 = q.2) ∨
        (q.1 = 0 ∧ p.1 = 8 ∧ q.2 = p.2) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (gd3.symm ▸ hp)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (gd3.symm ▸ hq)
    have hpi : (p.1 - i.val,p.2) ∈ Rect := by
      simpa only [gd6] using krX i hi
    have hqj : (q.1 - j.val,q.2) ∈ Rect := by
      simpa only [gd6] using krX j hj
    rw [hvalue i p hi,hvalue j q hj] at heq
    have aj4 (i j : Fin 8) (hij : i < j)
        (hpi : (p.1 - i.val,p.2) ∈ Rect) (hqj : (q.1 - j.val,q.2) ∈ Rect)
        (heq : f i (p.1 - i.val,p.2) = f j (q.1 - j.val,q.2)) :
        p = q ∨ (p.1 = 0 ∧ q.1 = 8 ∧ p.2 = q.2) := by
      rcases rzx f hfi ajN lZ kS j6 acH hij hpi hqj heq with h | h
      · have hcast : (i.val : ℝ) + 1 = j.val := by exact_mod_cast h.1
        exact Or.inl (Prod.ext (by linarith [h.2.1,h.2.2.1]) h.2.2.2)
      · rcases h with ⟨rfl,rfl,hp0,hq8,hpq⟩
        norm_num at hp0 hq8
        exact Or.inr ⟨hp0,by linarith,hpq⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases aj4 i j hij hpi hqj heq with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have h := hfi i hpi hqj heq
      have htime := congrArg (fun z : P2 => z.2) h
      exact Or.inl (Prod.ext (by have hh := congrArg Prod.fst h; dsimp at hh; linarith)
        htime)
    · rcases rzx f hfi ajN lZ kS j6 acH hji hqj hpi heq.symm with h | h
      · have hcast : (j.val : ℝ) + 1 = i.val := by exact_mod_cast h.1
        exact Or.inl (Prod.ext (by linarith [h.2.1,h.2.2.1]) h.2.2.2.symm)
      · rcases h with ⟨rfl,rfl,hq0,hp8,hqp⟩
        norm_num at hq0 hp8
        exact Or.inr (Or.inr ⟨hq0,by linarith,hqp⟩)
  intro p hp q hq
  refine ⟨yI p q hp hq,?_⟩
  rintro (rfl | ⟨hp0,hq8,ht⟩ | ⟨hq0,hp8,ht⟩)
  · rfl
  · have hpv : p = (0,p.2) := Prod.ext hp0 rfl
    have hqv : q = (8,p.2) := Prod.ext hq8 ht.symm
    rw [hpv,hqv]
    exact hclosed _ hp.2
  · have hqv : q = (0,q.2) := Prod.ext hq0 rfl
    have hpv : p = (8,q.2) := Prod.ext hp8 ht.symm
    rw [hpv,hqv]
    exact (hclosed _ hq.2).symm
end PoincareMT.aY.dO.Annuli.cFi
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.e5p
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Cube" => closedBall (0 : V3) 1
local notation "Rim" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
theorem acmm
    {E₀ E₁ X ι : Type*}
    [Qa E₀] [Qe ℝ E₀] [FiniteDimensional ℝ E₀]
    [Qa E₁] [Qe ℝ E₁] [FiniteDimensional ℝ E₁]
    [Qc X] [T2Space X]
    {e : ι → Qb X V3}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {c₀ q₀ : Set E₀} {c₁ q₁ : Set E₁}
    (hc₀ : c8 P2 c₀ q₀) (hc₁ : c8 P2 c₁ q₁)
    (K : SimplicialComplex ℝ (E₀ × ℝ)) (hK : K.faces.Finite) (hKs : K.space = q₀ ×ˢ I)
    {a : E₀ × ℝ → X} (ha : e5 e a (q₀ ×ˢ I)) (hai : InjOn a (q₀ ×ˢ I))
    {g₀ : E₀ → X} {g₁ : E₁ → X}
    (hg₀ : e5 e g₀ c₀) (hg₁ : e5 e g₁ c₁)
    (hi₀ : InjOn g₀ c₀) (hi₁ : InjOn g₁ c₁)
    (acR : ∀ z ∈ q₀, a (z,0) = g₀ z)
    {B : Set X} (ball : adW e B
      ((a '' (q₀ ×ˢ I)) ∪ ((g₀ '' c₀) ∪ (g₁ '' c₁))))
    (nd2 : g₁ '' q₁ = a '' (q₀ ×ˢ {(1 : ℝ)}))
    (kS : (g₁ '' c₁) ∩ (a '' (q₀ ×ˢ I)) = g₁ '' q₁)
    (nd3 : (g₀ '' c₀) ∩ (a '' (q₀ ×ˢ I)) = a '' (q₀ ×ˢ {(0 : ℝ)}))
    (hdis : Disjoint (g₁ '' c₁) (g₀ '' c₀)) :
    ∃ (H : (c₀ ×ˢ I : Set (E₀ × ℝ)) ≃ₜ B) (k : E₀ × ℝ → X),
      e5 e k (c₀ ×ˢ I) ∧
      (∀ p : (c₀ ×ˢ I : Set (E₀ × ℝ)), k p = (H p : X)) ∧
      IsEmbedding (fun p : (c₀ ×ˢ I : Set (E₀ × ℝ)) ↦ k p) ∧ k '' (c₀ ×ˢ I) = B ∧
      (∀ z ∈ c₀, k (z,0) = g₀ z) ∧ EqOn k a (q₀ ×ˢ I) ∧
      (∀ p ∈ c₀ ×ˢ I, k p ∈ g₁ '' c₁ ↔ p.2 = 1) ∧
      (∀ p ∈ c₀ ×ˢ I, k p ∈ g₀ '' c₀ ↔ p.2 = 0) ∧
      ∀ p ∈ c₀ ×ˢ I, k p ∈ a '' (q₀ ×ˢ I) ↔ p.1 ∈ q₀ := by
  have hbi : InjOn ball.map Cube := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (ball.isEmbedding.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)
  have acmn := hc₀
  have acmo := hc₁
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K₀,hK₀,aw5,_⟩,_⟩,_⟩ := acmn
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K₁,hK₁,ehk,_⟩,_⟩,_⟩ := acmo
  have haB : MapsTo a K.space B := by
    intro p hp
    exact ball.aoY (Or.inl ⟨p,hKs.subset hp,rfl⟩)
  have hg₀B : MapsTo g₀ K₀.space B := by
    intro p hp
    exact ball.aoY (Or.inr (Or.inl ⟨p,aw5.subset hp,rfl⟩))
  have hg₁B : MapsTo g₁ K₁.space B := by
    intro p hp
    exact ball.aoY (Or.inr (Or.inr ⟨p,ehk.subset hp,rfl⟩))
  obtain ⟨v,hv,aBr,atL⟩ := ball.nd4 lV K hK (hKs.symm ▸ ha) haB
  obtain ⟨u₀,hu₀,gY5,dY0⟩ := ball.nd4 lV K₀ hK₀
    (aw5.symm ▸ hg₀) hg₀B
  obtain ⟨u₁,hu₁,gd2,ehL⟩ := ball.nd4 lV K₁ hK₁
    (ehk.symm ▸ hg₁) hg₁B
  rw [hKs] at hv aBr atL
  rw [aw5] at hu₀ gY5 dY0
  rw [ehk] at hu₁ gd2 ehL
  have hvi : InjOn v (q₀ ×ˢ I) := fun x hx y hy hxy ↦
    hai hx hy ((atL hx).symm.trans ((congrArg ball.map hxy).trans (atL hy)))
  have hu₀i : InjOn u₀ c₀ := fun x hx y hy hxy ↦
    hi₀ hx hy ((dY0 hx).symm.trans ((congrArg ball.map hxy).trans (dY0 hy)))
  have hu₁i : InjOn u₁ c₁ := fun x hx y hy hxy ↦
    hi₁ hx hy ((ehL hx).symm.trans ((congrArg ball.map hxy).trans (ehL hy)))
  have hav : ball.map '' (v '' (q₀ ×ˢ I)) = a '' (q₀ ×ˢ I) := by
    rw [← image_comp]; exact image_congr atL
  have dI5 : ball.map '' (u₀ '' c₀) = g₀ '' c₀ := by
    rw [← image_comp]; exact image_congr dY0
  have dI6 : ball.map '' (u₁ '' c₁) = g₁ '' c₁ := by
    rw [← image_comp]; exact image_congr ehL
  have ryo : ball.map '' (u₁ '' q₁) = g₁ '' q₁ := by
    rw [← image_comp]; exact image_congr (ehL.mono hc₁.1)
  have oW (t : ℝ) (ht : t ∈ I) :
      ball.map '' (v '' (q₀ ×ˢ {t})) = a '' (q₀ ×ˢ {t}) := by
    rw [← image_comp]
    apply image_congr (atL.mono _)
    exact prod_mono Subset.rfl (singleton_subset_iff.mpr ht)
  have hset {A C : Set V3} (hA : A ⊆ Cube) (hC : C ⊆ Cube)
      (heq : ball.map '' A = ball.map '' C) : A=C := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,hyx⟩ := heq.subset (mem_image_of_mem ball.map hx)
      exact (hbi (hC hy) (hA hx) hyx) ▸ hy
    · intro hx
      obtain ⟨y,hy,hyx⟩ := heq.symm.subset (mem_image_of_mem ball.map hx)
      exact (hbi (hA hy) (hC hx) hyx) ▸ hy
  have mLO (z : E₀) (hz : z ∈ q₀) : v (z,0) = u₀ z := by
    have hzI : (z,(0 : ℝ)) ∈ q₀ ×ˢ I := ⟨hz,by norm_num⟩
    exact hbi (aBr hzI) (gY5 (hc₀.1 hz))
      ((atL hzI).trans ((acR z hz).trans (dY0 (hc₀.1 hz)).symm))
  have fq : Rim = (v '' (q₀ ×ˢ I)) ∪ ((u₀ '' c₀) ∪ (u₁ '' c₁)) := by
    apply hset sphere_subset_closedBall
      (union_subset (image_subset_iff.mpr aBr)
        (union_subset (image_subset_iff.mpr gY5) (image_subset_iff.mpr gd2)))
    rw [ball.image_sphere,image_union,image_union,hav,dI5,dI6]
  have bav := arl (ι := Fin 3)
  rw [fq] at bav
  have htop := hc₁.image hu₁ hu₁i
  have acmt : u₁ '' q₁ = v '' (q₀ ×ˢ {(1 : ℝ)}) := by
    apply hset (image_subset_iff.mpr (gd2.mono_left hc₁.1))
      (image_subset_iff.mpr (aBr.mono_left (prod_mono Subset.rfl (by norm_num))))
    rw [ryo,oW 1 (by norm_num),nd2]
  have bcj : (u₁ '' c₁) ∩ (v '' (q₀ ×ˢ I)) = u₁ '' q₁ := by
    apply hset (inter_subset_left.trans (image_subset_iff.mpr gd2))
      (image_subset_iff.mpr (gd2.mono_left hc₁.1))
    rw [hbi.image_inter (image_subset_iff.mpr gd2) (image_subset_iff.mpr aBr),
      dI6,hav,ryo,kS]
  have acmu : (u₀ '' c₀) ∩ (v '' (q₀ ×ˢ I)) = v '' (q₀ ×ˢ {(0 : ℝ)}) := by
    apply hset (inter_subset_left.trans (image_subset_iff.mpr gY5))
      (image_subset_iff.mpr (aBr.mono_left (prod_mono Subset.rfl (by norm_num))))
    rw [hbi.image_inter (image_subset_iff.mpr gY5) (image_subset_iff.mpr aBr),
      dI5,hav,oW 0 (by norm_num),nd3]
  have aKY : Disjoint (u₁ '' c₁) (u₀ '' c₀) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp hdis (dI6.subset (mem_image_of_mem ball.map hx))
      (dI5.subset (mem_image_of_mem ball.map hy))
  obtain ⟨H,hH,hH₀,hHa,hHt,hHb,cQ2⟩ := acmh hc₀ hv hvi hu₀ hu₀i
    mLO bav htop acmt bcj acmu aKY
  obtain ⟨m,hm,dIB⟩ := hH
  have acmv : MapsTo m (c₀ ×ˢ I) Cube := by
    intro p hp
    rw [← dIB ⟨p,hp⟩]
    exact (H ⟨p,hp⟩).property
  let k : E₀ × ℝ → X := ball.map ∘ m
  let G := H.trans ball.parametrization
  have hk : e5 e k (c₀ ×ˢ I) := by
    obtain ⟨L,hL,hLs,q7⟩ := hm
    rw [← hLs]
    exact ball.afd.afH L hL ⟨L,hL,rfl,q7⟩
      (fun p hp ↦ acmv (hLs.subset hp))
  have aCY (p : (c₀ ×ˢ I : Set (E₀ × ℝ))) : k p = (G p : X) := by
    change ball.map (m p) = (ball.parametrization (H p) : X)
    rw [← dIB p,ball.map_eq]
  have ndA : IsEmbedding (fun p : (c₀ ×ˢ I : Set (E₀ × ℝ)) ↦ k p) := by
    have heq : (fun p : (c₀ ×ˢ I : Set (E₀ × ℝ)) ↦ k p) = Subtype.val ∘ G := funext aCY
    rw [heq]
    exact IsEmbedding.subtypeVal.comp G.isEmbedding
  have aMM : k '' (c₀ ×ˢ I) = B := by
    ext y
    constructor
    · rintro ⟨p,hp,rfl⟩; rw [aCY ⟨p,hp⟩]; exact (G ⟨p,hp⟩).property
    · intro hy
      exact ⟨G.symm ⟨y,hy⟩,(G.symm ⟨y,hy⟩).property,
        (aCY _).trans (congrArg Subtype.val (G.apply_symm_apply ⟨y,hy⟩))⟩
  have gY6 {A : Set V3} (hA : A ⊆ Cube) (p : (c₀ ×ˢ I : Set (E₀ × ℝ))) :
      k p ∈ ball.map '' A ↔ (H p : V3) ∈ A := by
    change ball.map (m p) ∈ ball.map '' A ↔ _
    rw [← dIB p]
    constructor
    · rintro ⟨x,hx,hxval⟩; exact (hbi (hA hx) (H p).property hxval) ▸ hx
    · exact fun hx ↦ ⟨H p,hx,rfl⟩
  refine ⟨G,k,hk,aCY,ndA,aMM,?_,?_,?_,?_,?_⟩
  · intro z hz
    change ball.map (m (z,0)) = g₀ z
    rw [← dIB ⟨(z,0),⟨hz,by norm_num⟩⟩,hH₀ z hz]
    exact dY0 hz
  · intro p hp
    change ball.map (m p) = a p
    rw [← dIB ⟨p,⟨hc₀.1 hp.1,hp.2⟩⟩,hHa p hp]
    exact atL hp
  · intro p hp
    rw [← dI6,gY6 (image_subset_iff.mpr gd2) ⟨p,hp⟩]
    exact hHt ⟨p,hp⟩
  · intro p hp
    rw [← dI5,gY6 (image_subset_iff.mpr gY5) ⟨p,hp⟩]
    exact hHb ⟨p,hp⟩
  · intro p hp
    rw [← hav,gY6 (image_subset_iff.mpr aBr) ⟨p,hp⟩]
    exact cQ2 ⟨p,hp⟩
end PoincareMT.aY.dO.Annuli.e5p
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem acl7
    {S T D U V : Set P2} {a b c d : P2}
    (hS : c8 P2 S (frontier S))
    (hT : c8 P2 T (frontier T))
    (hD : c8 P2 D (frontier D))
    (hST : S ⊆ interior T) (hDT : D ⊆ T)
    (hU : c8 ℝ U {a,b}) (hV : c8 ℝ V {c,d})
    (hab : a ≠ b) (hcd : c ≠ d)
    (hDS : S ∩ D = V) (hVQ : V ⊆ frontier S) (hVD : V ⊆ frontier D)
    (hDU : D ∩ frontier T = U) :
    ∃ E : Set P2, c8 P2 E (frontier E) ∧
      E ∪ D = T \ interior S ∧
      E ∩ D = frontier D \ ((V \ {c,d}) ∪ (U \ {a,b})) ∧
      E ⊆ T \ interior S ∧
      frontier E = (E ∩ (frontier T ∪ frontier S)) ∪ (E ∩ D) := by
  let K := S ∪ D
  let Q := (frontier S ∪ frontier D) \ (V \ {c,d})
  have hK : c8 P2 K Q :=
    hS.fum hD hV hVQ hVD hcd hDS
  have hKQ : frontier K = Q := hK.aGR rfl
  have hKT : K ⊆ T := union_subset (hST.trans interior_subset) hDT
  have b24 : Disjoint S (frontier T) :=
    disjoint_left.mpr (fun x hx hxt => hxt.2 (hST hx))
  have hKU : K ∩ frontier T = U := by
    change (S ∪ D) ∩ frontier T = U
    rw [union_inter_distrib_right,b24.inter_eq,empty_union,hDU]
  have hUQ : U ⊆ Q := by
    intro x hx
    obtain ⟨hxK,hxT⟩ := hKU.superset hx
    rw [←hKQ]
    exact ⟨subset_closure hxK,fun hi => hxT.2 (interior_mono hKT hi)⟩
  obtain ⟨W,hW,hUW,ryi⟩ := hK.bG2 hU hUQ hab
  have hK' : c8 P2 K (U ∪ W) := hUW.symm ▸ hK
  have kZ : W \ {a,b} ⊆ T \ frontier T := by
    intro x hx
    have hxQ := hUW.subset (Or.inr hx.1)
    refine ⟨hKT (hK.1 hxQ),?_⟩
    intro hxT
    exact hx.2 (ryi.subset ⟨hKU.subset ⟨hK.1 hxQ,hxT⟩,hx.1⟩)
  obtain ⟨Z,hZ,hUZ,hUiZ,hE,hcover,hinter,_,fdQ⟩ :=
    hT.dua hK' hKT hU
      (fun _ hx => (hDU.superset hx).2) hW hab kZ
  let E := T \ (K \ W)
  have hEq : frontier E = W ∪ Z := hE.aGR rfl
  have bai : E ⊆ T \ interior S := by
    intro x hx
    refine ⟨hx.1,?_⟩
    intro hxS
    have hxK : x ∈ K := Or.inl (interior_subset hxS)
    have hxW := hinter.subset ⟨hxK,hx⟩
    have hxQ := hUW.subset (Or.inr hxW)
    have cW := hKQ.superset hxQ
    exact cW.2 (interior_mono (subset_union_left : S ⊆ K) hxS)
  have aBz : D ⊆ T \ interior S := by
    intro x hx
    refine ⟨hDT hx,?_⟩
    intro hxS
    exact (hVQ (hDS.subset ⟨interior_subset hxS,hx⟩)).2 hxS
  have hED : E ∪ D = T \ interior S := by
    apply Subset.antisymm (union_subset bai aBz)
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inr hxD
    · apply Or.inl
      refine ⟨hx.1,?_⟩
      rintro ⟨hxK,hxW⟩
      have hxS : x ∈ S := hxK.resolve_right hxD
      have hxQ : x ∈ Q := by
        exact ⟨Or.inl ⟨subset_closure hxS,hx.2⟩,
          fun hv => hxD ((hDS.superset hv.1).2)⟩
      rcases hUW.superset hxQ with hxU | hxW'
      · exact hxD ((hDU.superset hxU).1)
      · exact hxW hxW'
  have hDW : D ∩ W = frontier D \ ((V \ {c,d}) ∪ (U \ {a,b})) := by
    ext x
    constructor
    · rintro ⟨hxD,hxW⟩
      have hxQ := hUW.subset (Or.inr hxW)
      have ag8 : x ∈ frontier D := by
        rcases hxQ.1 with hxS | hxDq
        · exact hVD (hDS.subset ⟨hS.1 hxS,hxD⟩)
        · exact hxDq
      refine ⟨ag8,?_⟩
      rintro (hxV | hxU)
      · exact hxQ.2 hxV
      · exact hxU.2 (ryi.subset ⟨hxU.1,hxW⟩)
    · rintro ⟨hxD,hx⟩
      have hxQ : x ∈ Q := ⟨Or.inr hxD,fun h => hx (Or.inl h)⟩
      refine ⟨hD.1 hxD,?_⟩
      rcases hUW.superset hxQ with hxU | hxW
      · by_cases j6 : x ∈ ({a,b} : Set P2)
        · exact hW.1 j6
        · exact (hx (Or.inr ⟨hxU,j6⟩)).elim
      · exact hxW
  refine ⟨E,hEq ▸ hE,hED,?_,bai,?_⟩
  · rw [←hDW]
    ext x
    constructor
    · exact fun h => ⟨h.2,hinter.subset ⟨Or.inr h.2,h.1⟩⟩
    · exact fun h => ⟨(hinter.superset h.2).2,h.1⟩
  · rw [hEq]
    ext x
    constructor
    · intro hx
      have hxE := hE.1 hx
      rcases hx with hxW | hxZ
      · rcases (hUW.subset (Or.inr hxW)).1 with hxS | hxD
        · exact Or.inl ⟨hxE,Or.inr hxS⟩
        · exact Or.inr ⟨hxE,hD.1 hxD⟩
      · exact Or.inl ⟨hxE,Or.inl ((fdQ.superset hxZ).2)⟩
    · rintro (⟨hxE,hxT|hxS⟩ | ⟨hxE,hxD⟩)
      · exact Or.inr (fdQ.subset ⟨hxE,hxT⟩)
      · by_cases hxD : x ∈ D
        · exact Or.inl (hinter.subset ⟨Or.inr hxD,hxE⟩)
        · have hxQ : x ∈ Q := ⟨Or.inl hxS,fun hv => hxD ((hDS.superset hv.1).2)⟩
          rcases hUW.superset hxQ with hxU | hxW
          · exact (hxD ((hDU.superset hxU).1)).elim
          · exact Or.inl hxW
      · exact Or.inl (hinter.subset ⟨Or.inr hxD,hxE⟩)
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem kmd {N : Set E} {a z q : E}
    (hN : c8 ℝ N {a, z}) (f : E → ℝ)
    (hf : Qs f N) (hzero : N ∩ {x | f x = 0} = {q})
    (hsign : (f a < 0 ∧ 0 < f z) ∨ (0 < f a ∧ f z < 0)) :
    ∃ F : ℝ → E, fF F I ∧ InjOn F I ∧ F '' I = N ∧
      F 0 = q ∧ (∀ t ∈ I, F t ∈ ({a, z} : Set E) ↔ t ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ t ∈ I, 0 ≤ f (F t) ↔ 0 ≤ t) ∧
      ∀ t ∈ I, f (F t) ≤ 0 ↔ t ≤ 0 := by
  have aj4 {an ap : E} (hpair : c8 ℝ N {an, ap})
      (hn : f an < 0) (hp : 0 < f ap) :
      ∃ F : ℝ → E, fF F I ∧ InjOn F I ∧ F '' I = N ∧
        F 0 = q ∧ (∀ t ∈ I, F t ∈ ({an, ap} : Set E) ↔
          t ∈ ({-1, 1} : Set ℝ)) ∧
        (∀ t ∈ I, 0 ≤ f (F t) ↔ 0 ≤ t) ∧
        ∀ t ∈ I, f (F t) ≤ 0 ↔ t ≤ 0 := by
    obtain ⟨F, hF, hi, him, h0, gcr, anH, hpos, hneg⟩ :=
      afP.riL hpair f hf hzero hn hp
    refine ⟨F, hF, hi, him, h0, ?_, hpos, hneg⟩
    intro t ht
    constructor
    · rintro (he | he)
      · exact Or.inl (hi ht (by norm_num) (he.trans gcr.symm))
      · exact Or.inr (hi ht (by norm_num) (he.trans anH.symm))
    · rintro (rfl | rfl)
      · exact Or.inl gcr
      · exact Or.inr anH
  rcases hsign with h | h
  · exact aj4 hN h.1 h.2
  · obtain ⟨F, hF, hi, him, h0, lW, hpos, hneg⟩ :=
      aj4 (by simpa only [pair_comm] using hN) h.2 h.1
    exact ⟨F, hF, hi, him, h0, by simpa only [pair_comm] using lW, hpos, hneg⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.ash
variable {E : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [Qh ι]
noncomputable def aWP : E →ᴬ[ℝ] E × (ι → ℝ) :=
  (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
noncomputable def a1b (h : ι → E → ℝ) (i : ι) (x : E) : E × (ι → ℝ) :=
  (x, h i x • Pi.single i 1)
@[simp] theorem afBz (x : E) : aWP (ι := ι) x = (x, 0) := rfl
theorem fyV : Function.Injective (aWP (E := E) (ι := ι)) :=
  fun _ _ h ↦ congrArg Prod.fst h
theorem nhO (h : ι → E → ℝ) (i : ι) :
    Function.Injective (a1b h i) := fun _ _ hxy ↦ congrArg Prod.fst hxy
theorem ktu (h : ι → E → ℝ) (i : ι) {u : Set E}
    (hh : fF (h i) u) :
    fF (a1b h i) u := by
  obtain ⟨K, hK, hKu, q7⟩ := hh
  have hid : fF (id : E → E) u :=
    ⟨K, hK, hKu, K.wY (ContinuousAffineMap.id ℝ E)⟩
  have hh' : fF (fun x ↦ h i x • Pi.single i (1 : ℝ)) u :=
    (show fF (h i) u from ⟨K, hK, hKu, q7⟩).postcomp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i 1 : ι → ℝ)).toContinuousAffineMap
  exact hid.prod_mk hh'
theorem dKw (h : ι → E → ℝ) (i : ι) (x y : E) :
    a1b h i x = aWP (ι := ι) y ↔ x = y ∧ h i x = 0 := by
  constructor
  · intro heq
    refine ⟨congrArg Prod.fst heq, ?_⟩
    have hh := congrArg (fun z : E × (ι → ℝ) ↦ z.2 i) heq
    simpa [a1b] using hh
  · rintro ⟨rfl, hh⟩
    simp [a1b, hh]
theorem nhK (h : ι → E → ℝ) {i j : ι} (hij : i ≠ j) (x y : E) :
    a1b h i x = a1b h j y ↔ x = y ∧ h i x = 0 ∧ h j y = 0 := by
  constructor
  · intro heq
    have hi := congrArg (fun z : E × (ι → ℝ) ↦ z.2 i) heq
    have hj := congrArg (fun z : E × (ι → ℝ) ↦ z.2 j) heq
    exact ⟨congrArg Prod.fst heq, by simpa [a1b, hij, hij.symm] using hi,
      by simpa [a1b, hij, hij.symm] using hj.symm⟩
  · rintro ⟨rfl, hi, hj⟩
    simp [a1b, hi, hj]
theorem acDQ {u r d : ι → Set E} {a b : ι → E}
    (hu : ∀ i, c8 (ℝ × ℝ) (u i) (r i))
    (hd : ∀ i, c8 ℝ (d i) {a i, b i})
    (hdu : ∀ i, d i ⊆ u i) :
    ∃ h : ι → E → ℝ, (∀ i, fF (h i) (u i)) ∧
      ∀ i x, x ∈ u i → h i x ∈ Icc 0 1 ∧ (h i x = 0 ↔ x ∈ d i) := by
  classical
  have hone (i : ι) : ∃ h : E → ℝ, fF h (u i) ∧
      ∀ x ∈ u i, h x ∈ Icc 0 1 ∧ (h x = 0 ↔ x ∈ d i) := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKu, _⟩, _⟩, _⟩ := hu i
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJd, _⟩, _⟩, _⟩ := hd i
    obtain ⟨f, hf, hzero⟩ := K.iPE J hK hJ
      (hJd.trans_subset ((hdu i).trans hKu.symm.subset)) (by norm_num : (0 : ℝ) < 1)
    exact ⟨f, hKu ▸ hf, by simpa only [hKu, hJd] using hzero⟩
  choose h hh hzero using hone
  exact ⟨h, hh, hzero⟩
theorem rDN (h : ι → E → ℝ) (i : ι) {s u d : Set E}
    (hdu : d ⊆ u) (hds : d ⊆ s) (hzero : ∀ x ∈ u, h i x = 0 ↔ x ∈ d) :
    (aWP (ι := ι) '' s) ∩ (a1b h i '' u) = aWP (ι := ι) '' d := by
  ext z
  constructor
  · rintro ⟨⟨y, hy, hyz⟩, ⟨x, hx, hxz⟩⟩
    have hh := (dKw h i x y).mp (hxz.trans hyz.symm)
    exact ⟨x, (hzero x hx).mp hh.2, hh.1 ▸ hyz⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hds hx, rfl⟩, ⟨x, hdu hx,
      (dKw h i x x).mpr ⟨rfl, (hzero x (hdu hx)).mpr hx⟩⟩⟩
theorem rDO (h : ι → E → ℝ) (i : ι) {u d : Set E}
    (hdu : d ⊆ u) (hzero : ∀ x ∈ u, h i x = 0 ↔ x ∈ d) :
    a1b h i '' d = aWP (ι := ι) '' d := by
  apply Set.image_congr
  intro x hx
  exact (dKw h i x x).mpr ⟨rfl, (hzero x (hdu hx)).mpr hx⟩
theorem rDP (h : ι → E → ℝ) {i j : ι} (hij : i ≠ j)
    {u v d e : Set E} (hde : Disjoint d e)
    (hi : ∀ x ∈ u, h i x = 0 ↔ x ∈ d) (hj : ∀ x ∈ v, h j x = 0 ↔ x ∈ e) :
    Disjoint (a1b h i '' u) (a1b h j '' v) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
  obtain ⟨rfl, hxi, hyj⟩ := (nhK h hij x y).mp (hxz.trans hyz.symm)
  exact Set.disjoint_left.mp hde ((hi _ hx).mp hxi) ((hj _ hy).mp hyj)
def cXf (h : ι → E → ℝ) (s : Set E) (u : ι → Set E) (T : Finset ι) :
    Set (E × (ι → ℝ)) := aWP '' s ∪ ⋃ i ∈ T, a1b h i '' u i
def d0Q (h : ι → E → ℝ) (b : Set E) (r d : ι → Set E)
    (a z : ι → E) (T : Finset ι) : Set (E × (ι → ℝ)) :=
  (aWP '' b ∪ ⋃ i ∈ T, a1b h i '' r i) \
    ⋃ i ∈ T, ((aWP '' d i) \ {aWP (ι := ι) (a i), aWP (ι := ι) (z i)})
theorem acDR (h : ι → E → ℝ) (s : Set E) (u : ι → Set E)
    (T : Finset ι) (i : ι) :
    cXf h s u (insert i T) = cXf h s u T ∪ a1b h i '' u i := by
  ext x
  simp only [cXf, mem_union, mem_iUnion, exists_prop, Finset.mem_insert]
  aesop
theorem acDS (h : ι → E → ℝ) {s : Set E} {u d : ι → Set E}
    (hdu : ∀ i, d i ⊆ u i) (hds : ∀ i, d i ⊆ s)
    (hzero : ∀ i x, x ∈ u i → (h i x = 0 ↔ x ∈ d i))
    (hdis : Pairwise (fun i j ↦ Disjoint (d i) (d j)))
    (T : Finset ι) {i : ι} (hi : i ∉ T) :
    cXf h s u T ∩ (a1b h i '' u i) = aWP '' d i := by
  ext x
  constructor
  · rintro ⟨hx | hx, hxi⟩
    · exact (rDN h i (hdu i) (hds i) (hzero i)).subset ⟨hx, hxi⟩
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      have hji : j ≠ i := by intro heq; exact hi (heq ▸ hj)
      exact (Set.disjoint_left.mp
        (rDP h hji (hdis hji) (hzero j) (hzero i)) hxj hxi).elim
  · intro hx
    have hh := (rDN h i (hdu i) (hds i) (hzero i)).symm.subset hx
    exact ⟨Or.inl hh.1, hh.2⟩
theorem acDT (h : ι → E → ℝ) {b : Set E}
    {r d : ι → Set E} {a z : ι → E}
    (hdb : ∀ i, d i ⊆ b) (hdis : Pairwise (fun i j ↦ Disjoint (d i) (d j)))
    (T : Finset ι) {i : ι} (hi : i ∉ T) :
    aWP (ι := ι) '' d i ⊆ d0Q h b r d a z T := by
  rintro x ⟨y, hy, rfl⟩
  refine ⟨Or.inl ⟨y, hdb i hy, rfl⟩, ?_⟩
  intro hx
  obtain ⟨j, hj, ⟨w, hw, hwy⟩, _⟩ := mem_iUnion₂.mp hx
  have hji : j ≠ i := by intro heq; exact hi (heq ▸ hj)
  have hwy' : w = y := congrArg Prod.fst hwy
  subst w
  exact Set.disjoint_left.mp (hdis hji) hw hy
theorem acDU (h : ι → E → ℝ) {b : Set E} {u r d : ι → Set E} {a z : ι → E}
    (hru : ∀ i, r i ⊆ u i) (hdu : ∀ i, d i ⊆ u i)
    (hzero : ∀ i x, x ∈ u i → (h i x = 0 ↔ x ∈ d i))
    (hdis : Pairwise (fun i j ↦ Disjoint (d i) (d j)))
    (T : Finset ι) {i : ι} (hi : i ∉ T) :
    d0Q h b r d a z (insert i T) =
      (d0Q h b r d a z T ∪ a1b h i '' r i) \
        ((aWP '' d i) \ {aWP (ι := ι) (a i), aWP (ι := ι) (z i)}) := by
  have kO {x : E × (ι → ℝ)} (hx : x ∈ a1b h i '' r i) :
      x ∉ ⋃ j ∈ T, ((aWP '' d j) \
        {aWP (ι := ι) (a j), aWP (ι := ι) (z j)}) := by
    intro hbad
    obtain ⟨j, hj, hxj, _⟩ := mem_iUnion₂.mp hbad
    have hij : i ≠ j := by intro heq; exact hi (heq.symm ▸ hj)
    have hxju : x ∈ a1b h j '' u j := by
      rw [← rDO h j (hdu j) (hzero j)] at hxj
      exact image_mono (hdu j) hxj
    exact Set.disjoint_left.mp
      (rDP h hij (hdis hij) (hzero i) (hzero j))
      (image_mono (hru i) hx) hxju
  ext x
  have hsplit (A : ι → Set (E × (ι → ℝ))) :
      x ∈ (⋃ j ∈ insert i T, A j) ↔ x ∈ A i ∨ x ∈ ⋃ j ∈ T, A j := by
    simp only [mem_iUnion, exists_prop, Finset.mem_insert]
    aesop
  simp only [d0Q, mem_sdiff, mem_union, hsplit]
  have ha := @kO x
  tauto
theorem acDW (h : ι → E → ℝ)
    {s b : Set E} {u r d : ι → Set E} {a z : ι → E}
    (hs : c8 (ℝ × ℝ) s b)
    (hu : ∀ i, c8 (ℝ × ℝ) (u i) (r i))
    (hd : ∀ i, c8 ℝ (d i) {a i, z i})
    (hdb : ∀ i, d i ⊆ b) (hdr : ∀ i, d i ⊆ r i) (haz : ∀ i, a i ≠ z i)
    (hdis : Pairwise (fun i j ↦ Disjoint (d i) (d j)))
    (hh : ∀ i, fF (h i) (u i))
    (hzero : ∀ i x, x ∈ u i → (h i x = 0 ↔ x ∈ d i)) (T : Finset ι) :
    c8 (ℝ × ℝ) (cXf h s u T) (d0Q h b r d a z T) := by
  have hdu : ∀ i, d i ⊆ u i := fun i ↦ (hdr i).trans (hu i).1
  have hds : ∀ i, d i ⊆ s := fun i ↦ (hdb i).trans hs.1
  induction T using Finset.induction_on with
  | empty =>
    simpa only [cXf, d0Q, Finset.notMem_empty,
      iUnion_of_empty, iUnion_empty, union_empty, sdiff_empty] using
      hs.affine_image (aWP (ι := ι)) fyV.injOn
  | @insert i T hi ih =>
    have hui := (hu i).image (ktu h i (hh i))
      (nhO h i).injOn
    have hdi : c8 ℝ (aWP (ι := ι) '' d i)
        {aWP (ι := ι) (a i), aWP (ι := ι) (z i)} := by
      simpa only [image_pair] using (hd i).affine_image
        (aWP (ι := ι)) fyV.injOn
    have hdc : aWP (ι := ι) '' d i ⊆ a1b h i '' r i := by
      rw [← rDO h i (hdu i) (hzero i)]
      exact image_mono (hdr i)
    have akj := ih.fum hui hdi
      (acDT h hdb hdis T hi) hdc
      (fun heq ↦ haz i (fyV heq))
      (acDS h hdu hds hzero hdis T hi)
    rw [acDR,
      acDU h (fun i ↦ (hu i).1) hdu hzero hdis T hi]
    exact akj
theorem nhu (h : ι → E → ℝ) (s : Set E)
    (u : ι → Set E) (T : Finset ι) :
    Prod.fst '' cXf h s u T = s ∪ ⋃ i ∈ T, u i := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with ⟨y, hy, rfl⟩ | hp
    · exact Or.inl hy
    · obtain ⟨i, hi, y, hy, rfl⟩ := mem_iUnion₂.mp hp
      exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, hy⟩)
  · rintro (hx | hx)
    · exact ⟨aWP (ι := ι) x, Or.inl ⟨x, hx, rfl⟩, rfl⟩
    · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
      exact ⟨a1b h i x, Or.inr (mem_iUnion₂.mpr ⟨i, hi, x, hx, rfl⟩), rfl⟩
theorem rDp
    {s b : Set E} {u r d : ι → Set E} {a z : ι → E}
    (hs : c8 (ℝ × ℝ) s b)
    (hu : ∀ i, c8 (ℝ × ℝ) (u i) (r i))
    (hd : ∀ i, c8 ℝ (d i) {a i, z i})
    (hdb : ∀ i, d i ⊆ b) (hdr : ∀ i, d i ⊆ r i) (haz : ∀ i, a i ≠ z i)
    (hdis : Pairwise (fun i j ↦ Disjoint (d i) (d j))) :
    ∃ h : ι → E → ℝ,
      (∀ i, fF (h i) (u i)) ∧
      (∀ i x, x ∈ u i → h i x ∈ Icc 0 1 ∧ (h i x = 0 ↔ x ∈ d i)) ∧
      c8 (ℝ × ℝ) (cXf h s u Finset.univ)
        (d0Q h b r d a z Finset.univ) ∧
      fF (Prod.fst : E × (ι → ℝ) → E)
        (cXf h s u Finset.univ) ∧
      Prod.fst '' cXf h s u Finset.univ = s ∪ ⋃ i, u i := by
  obtain ⟨h, hh, hz⟩ := acDQ hu hd (fun i ↦ (hdr i).trans (hu i).1)
  have aj9 := acDW h hs hu hd hdb hdr haz hdis hh
    (fun i x hx ↦ (hz i x hx).2) Finset.univ
  have htri := aj9
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨C, hC, hCs, _⟩, _⟩, _⟩ := htri
  refine ⟨h, hh, hz, aj9,
    ⟨C, hC, hCs, C.wY (ContinuousLinearMap.fst ℝ E (ι → ℝ)).toContinuousAffineMap⟩, ?_⟩
  simpa only [Finset.mem_univ, iUnion_true] using nhu h s u Finset.univ
end PoincareMT.aY.ash
end
section
open Set Geometry aDv
namespace PoincareMT.aY.ash
variable {E F : Type*} [Qa E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qe ℝ F]
theorem rEn (p : Fin 3 → E)
    (hp : AffineIndependent ℝ p) (q : Fin 3 → F) :
    ∃ A : E →ᴬ[ℝ] F,
      (∀ i, A (p i) = q i) ∧
      A '' convexHull ℝ (range p) = convexHull ℝ (range q) ∧
      ∀ i j, A '' segment ℝ (p i) (p j) = segment ℝ (q i) (q j) := by
  classical
  let f : E → F := Function.extend p q (fun _ => 0)
  obtain ⟨A, hA⟩ := hp.range.eBT f
  have aeu (i : Fin 3) : A (p i) = q i := by
    rw [hA (mem_range_self i)]
    exact hp.injective.extend_apply q (fun _ => 0) i
  refine ⟨A, aeu, ?_, ?_⟩
  · calc
      _ = convexHull ℝ (A '' range p) := A.toAffineMap.image_convexHull _
      _ = _ := by
        congr 1
        ext x
        simp only [mem_image, mem_range, exists_exists_eq_and]
        simp only [aeu]
  · intro i j
    calc
      _ = segment ℝ (A (p i)) (A (p j)) := image_segment ℝ A.toAffineMap _ _
      _ = _ := by rw [aeu, aeu]
variable [FiniteDimensional ℝ F]
theorem acFk (p : Fin 3 → E) (q : Fin 3 → F)
    (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q) :
    ∃ (A : E →ᴬ[ℝ] F) (B : F →ᴬ[ℝ] E),
      (∀ i, A (p i) = q i) ∧ (∀ i, B (q i) = p i) ∧
      LeftInvOn B A (convexHull ℝ (range p)) ∧
      LeftInvOn A B (convexHull ℝ (range q)) ∧
      A '' convexHull ℝ (range p) = convexHull ℝ (range q) ∧
      InjOn A (convexHull ℝ (range p)) ∧
      ∀ i j, A '' segment ℝ (p i) (p j) = segment ℝ (q i) (q j) := by
  obtain ⟨A, hA, himage, u6⟩ := rEn p hp q
  obtain ⟨B, hB, _, _⟩ := rEn q hq p
  have hleft : LeftInvOn B A (convexHull ℝ (range p)) := by
    have aeu : EqOn (B.toAffineMap.comp A.toAffineMap) (AffineMap.id ℝ E)
        (range p) := by
      rintro x ⟨i, rfl⟩
      change B (A (p i)) = p i
      rw [hA, hB]
    exact fun _ hx => AffineMap.eqOn_affineSpan aeu (convexHull_subset_affineSpan _ hx)
  have hright : LeftInvOn A B (convexHull ℝ (range q)) := by
    have aeu : EqOn (A.toAffineMap.comp B.toAffineMap) (AffineMap.id ℝ F)
        (range q) := by
      rintro x ⟨i, rfl⟩
      change A (B (q i)) = q i
      rw [hB, hA]
    exact fun _ hx => AffineMap.eqOn_affineSpan aeu (convexHull_subset_affineSpan _ hx)
  exact ⟨A, B, hA, hB, hleft, hright, himage, hleft.injOn, u6⟩
def nh6 (p : Fin 3 → E) : Set E :=
  segment ℝ (p 0) (p 1) ∪ segment ℝ (p 1) (p 2) ∪ segment ℝ (p 2) (p 0)
omit [FiniteDimensional ℝ E] in
theorem acFl (p : Fin 3 → E)
    (A : (ℝ × ℝ) →ᴬ[ℝ] E) (hA : ∀ i, A (atV i) = p i) :
    A '' frontier (convexHull ℝ (range atV)) = nh6 p := by
  have afW : frontier (convexHull ℝ (range atV)) =
      segment ℝ (atV 0) (atV 1) ∪
        segment ℝ (atV 1) (atV 2) ∪
        segment ℝ (atV 2) (atV 0) := by
    rw [atV.dgk ciL]
    ext x
    simp [Polygon.boundary, Polygon.edgeSet, atV, Fin.exists_fin_succ,
      affineSegment_eq_segment, or_assoc]
  rw [afW, image_union, image_union]
  have himage (i j : Fin 3) : A '' segment ℝ (atV i) (atV j) =
      segment ℝ (p i) (p j) := by
    calc
      _ = segment ℝ (A (atV i)) (A (atV j)) :=
        image_segment ℝ A.toAffineMap _ _
      _ = _ := by rw [hA, hA]
  simp only [himage, nh6]
theorem acDw (p : Fin 3 → E)
    (hp : AffineIndependent ℝ p) :
    c8 (ℝ × ℝ) (convexHull ℝ (range p)) (nh6 p) := by
  obtain ⟨A, B, hA, hB, hleft, hright, himage, hinj, u6⟩ :=
    acFk atV p ciL hp
  have h := (atV.dgr
    ciL).affine_image A hinj
  rwa [himage, acFl p A hA] at h
end PoincareMT.aY.ash
end
section
open Set Geometry
namespace Polygon
local notation "V" => (ℝ × ℝ)
local notation "Z" => ((Prod.snd : V → ℝ) ⁻¹' ({0} : Set ℝ))
theorem acdG
    {n : ℕ} (P : Polygon V (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    {A B D : Set V} {u v a b : V}
    (fq : P.boundary ℝ = A ∪ segment ℝ u v)
    (hB : c8 ℝ B {a, b})
    (aCk : B ∩ frontier D = {a, b})
    (hbase : segment ℝ u v ⊆ frontier D) (cEd : closure P.inside ⊆ D)
    (hAB : Disjoint A B) (hentry : (B ∩ P.inside).Nonempty) :
    B \ {a, b} ⊆ P.inside ∧ B ⊆ closure P.inside ∧
      a ∈ segment ℝ u v ∧ b ∈ segment ℝ u v := by
  have ru2 : P.inside ⊆ interior D :=
    interior_maximal (subset_closure.trans cEd) (P.aP6 hP hi)
  have kO : Disjoint (frontier P.inside) (B \ {a, b}) := by
    rw [P.aDc hP hi]
    apply disjoint_left.mpr
    intro x hxP hxB
    rcases fq ▸ hxP with hxA | aPP
    · exact disjoint_left.mp hAB hxA hxB.1
    · exact hxB.2 (aCk.subset ⟨hxB.1, hbase aPP⟩)
  obtain ⟨x, hxB, hxP⟩ := hentry
  have b29 : x ∉ ({a, b} : Set V) := fun he =>
    disjoint_left.mp disjoint_interior_frontier (ru2 hxP)
      (aCk.symm.subset he).2
  have lU : B \ {a, b} ⊆ P.inside :=
    hB.bnp.isPreconnected.aTT
      (P.aP6 hP hi) kO ⟨x, ⟨hxB, b29⟩, hxP⟩
  have bLN : B ⊆ closure P.inside := by
    rw [← hB.closure_sdiff]
    exact closure_mono lU
  have rP (y : V) (hy : y ∈ ({a, b} : Set V)) : y ∈ segment ℝ u v := by
    have hyB := hB.1 hy
    have hyF := (aCk.symm.subset hy).2
    have cl5 := bLN hyB
    have csQ : y ∉ P.inside := fun h =>
      disjoint_left.mp disjoint_interior_frontier (ru2 h) hyF
    rw [closure_eq_self_union_frontier, P.aDc hP hi] at cl5
    rcases fq ▸ cl5.resolve_left csQ with hyA | cUZ
    · exact (disjoint_left.mp hAB hyA hyB).elim
    · exact cUZ
  exact ⟨lU, bLN, rP a (by simp), rP b (by simp)⟩
theorem acdt
    {n : ℕ} (P : Polygon V (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    (hup : ∀ i, 0 ≤ (P i).2) {A B D : Set V} {u v a b : V}
    (fq : P.boundary ℝ = A ∪ segment ℝ u v)
    (hA : c8 ℝ A {u, v}) (hAz : A ∩ Z = {u, v})
    (huv : u.1 < v.1) (hB : c8 ℝ B {a, b})
    (aCk : B ∩ frontier D = {a, b}) (hBD : B ⊆ D)
    (dfm : ∀ z ∈ D, 0 ≤ z.2) (bJ2 : D ∩ Z ⊆ frontier D)
    (cEd : closure P.inside ⊆ D) (hAB : Disjoint A B)
    (gSW : ¬ (a ∈ Z ∧ b ∈ Z)) : Disjoint (closure P.inside) B := by
  have hu : u ∈ A ∩ Z := hAz.symm.subset (by simp)
  have hv : v ∈ A ∩ Z := hAz.symm.subset (by simp)
  have hbase : segment ℝ u v ⊆ frontier D := by
    intro x hx
    have hxP : x ∈ P.boundary ℝ := fq.symm.subset (Or.inr hx)
    have an3 : x ∈ closure P.inside :=
      frontier_subset_closure ((P.aDc hP hi).symm ▸ hxP)
    exact bJ2 ⟨cEd an3, coQ hu.2 hv.2 hx⟩
  apply disjoint_left.mpr
  intro q bH5 hqB
  rw [closure_eq_self_union_frontier, P.aDc hP hi] at bH5
  rcases bH5 with hqI | hqP
  · obtain ⟨_, _, ha, hb⟩ := P.acdG
      hP hi fq hB aCk hbase cEd hAB ⟨q, hqB, hqI⟩
    exact gSW ⟨coQ hu.2 hv.2 ha,
      coQ hu.2 hv.2 hb⟩
  · rcases fq ▸ hqP with hqA | ce7
    · exact disjoint_left.mp hAB hqA hqB
    · have hq0 : q.2 = 0 := coQ hu.2 hv.2 ce7
      have mHs : q ≠ u := fun h => disjoint_left.mp hAB (h.symm ▸ hu.1) hqB
      have mHt : q ≠ v := fun h => disjoint_left.mp hAB (h.symm ▸ hv.1) hqB
      have fti : q.1 ∈ Icc u.1 v.1 := by
        rw [ef3 hu.2 hv.2 huv.le] at ce7
        exact ce7.1
      have f6H : q.1 ∈ Ioo u.1 v.1 := by
        refine ⟨lt_of_le_of_ne fti.1 ?_, lt_of_le_of_ne fti.2 ?_⟩
        · exact fun h => mHs (Prod.ext h.symm (hq0.trans hu.2.symm))
        · exact fun h => mHt (Prod.ext h (hq0.trans hv.2.symm))
      obtain ⟨_, _, ha, hb⟩ := P.mHr
        hP hi hup fq hA hAz hB aCk hBD dfm bJ2 cEd
        hAB hqB hq0 f6H
      exact gSW ⟨coQ hu.2 hv.2 ha,
        coQ hu.2 hv.2 hb⟩
end Polygon
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "V" => (ℝ × ℝ)
local notation "Z" => ((Prod.snd : V → ℝ) ⁻¹' ({0} : Set ℝ))
theorem acds
    {ι : Type*} [Finite ι] (W : ι → Set V) (a b : ι → V)
    (hW : ∀ i, c8 ℝ (W i) {a i, b i})
    (hab : ∀ i, (a i).1 < (b i).1)
    (hup : ∀ i x, x ∈ W i → 0 ≤ x.2)
    (mJ : ∀ i, W i ∩ Z = {a i, b i})
    (hdis : Pairwise fun i j => Disjoint (W i) (W j))
    (seed : ι) {C : Set V} (hC : Convex ℝ C) (aqD : W seed ⊆ C) :
    ∃ (i : ι) (B : Set V), c8 V B (W i ∪ segment ℝ (a i) (b i)) ∧
      Qm B ∧ B ⊆ C ∧ B ∩ Z = segment ℝ (a i) (b i) ∧
      B ∩ (⋃ j, W j) = W i ∧
      (⋃ j, W j) ∩ segment ℝ (a i) (b i) = {a i, b i} ∧
      ∃ (n : ℕ) (P : Polygon V (n + 3)), P.vH ∧ Function.Injective P ∧
        (∀ j, 0 ≤ (P j).2) ∧ P.boundary ℝ = W i ∪ segment ℝ (a i) (b i) ∧
        B = closure P.inside := by
  classical
  have hne (i : ι) : a i ≠ b i := fun h => (hab i).ne (congrArg Prod.fst h)
  choose n P hP hi hPu fq hball hcompact hbase aor using
    fun i => mDT (hW i) (hne i) (hup i) (mJ i)
  let J := {i : ι // (P i).inside ⊆ (P seed).inside}
  have : Nonempty J := ⟨⟨seed, Subset.rfl⟩⟩
  obtain ⟨s, hs⟩ := (finite_range (fun i : J => (P i.val).inside)).isPWO.exists_minimal
    (range_nonempty (fun i : J => (P i.val).inside))
  obtain ⟨i, rfl⟩ := hs.1
  have kO (j : ι) : Disjoint (P i.val).inside ((P j).boundary ℝ) := by
    by_cases hij : i.val = j
    · subst j
      exact disjoint_left.mpr fun _ hx hb => hx.1 hb
    rcases (P i.val).qMQ (P j) (hP i.val) (hi i.val)
        (hP j) (hi j) (hPu i.val) (fq i.val) (fq j)
        (mJ i.val) (mJ j) (hW j) (hdis hij) with hsub | hd
    · let j' : J := ⟨j, hsub.trans i.property⟩
      have heq : (P i.val).inside = (P j).inside :=
        Subset.antisymm (hs.2 (mem_range_self j') hsub) hsub
      have hbound : (P i.val).boundary ℝ = (P j).boundary ℝ := by
        rw [← (P i.val).aDc (hP i.val) (hi i.val),
          ← (P j).aDc (hP j) (hi j), heq]
      obtain ⟨x, hxW, b29⟩ := (hW j).sdiff_nonempty
      have hxP : x ∈ (P i.val).boundary ℝ := by
        rw [hbound, fq j]
        exact Or.inl hxW
      rcases fq i.val ▸ hxP with eB9 | aPP
      · exact (disjoint_left.mp (hdis hij) eB9 hxW).elim
      · have haZ : a i.val ∈ Z := ((mJ i.val).symm.subset (by simp)).2
        have hbZ : b i.val ∈ Z := ((mJ i.val).symm.subset (by simp)).2
        exact (b29 ((mJ j).subset
          ⟨hxW, Polygon.coQ haZ hbZ aPP⟩)).elim
    · exact hd
  let D : Set V := univ ×ˢ Ici 0
  have bbm : frontier D = Z := by
    dsimp [D]
    rw [frontier_univ_prod_eq, frontier_Ici]
    ext x
    simp
  have hWD (j : ι) : W j ⊆ D := fun x hx => ⟨mem_univ _, hup j x hx⟩
  have hBD : closure (P i.val).inside ⊆ D :=
    aor i.val D (convex_univ.prod (convex_Ici _)) (hWD i.val)
  have haZ : a i.val ∈ Z := ((mJ i.val).symm.subset (by simp)).2
  have hbZ : b i.val ∈ Z := ((mJ i.val).symm.subset (by simp)).2
  have axW : (⋃ j, W j) ∩ segment ℝ (a i.val) (b i.val) = {a i.val, b i.val} := by
    apply Subset.antisymm
    · rintro q ⟨hqW, ce7⟩
      obtain ⟨j, hqj⟩ := mem_iUnion.mp hqW
      have hq0 : q.2 = 0 := Polygon.coQ haZ hbZ ce7
      by_cases hji : j = i.val
      · subst j
        exact (mJ i.val).subset ⟨hqj, hq0⟩
      have hd := hdis (Ne.symm hji)
      have hqa : q ≠ a i.val := fun h => disjoint_left.mp hd
        (h.symm ▸ (hW i.val).1 (by simp)) hqj
      have hqb : q ≠ b i.val := fun h => disjoint_left.mp hd
        (h.symm ▸ (hW i.val).1 (by simp)) hqj
      have fti : q.1 ∈ Icc (a i.val).1 (b i.val).1 := by
        rw [Polygon.ef3 haZ hbZ (hab i.val).le] at ce7
        exact ce7.1
      have f6H : q.1 ∈ Ioo (a i.val).1 (b i.val).1 := by
        refine ⟨lt_of_le_of_ne fti.1 ?_, lt_of_le_of_ne fti.2 ?_⟩
        · exact fun h => hqa (Prod.ext h.symm (hq0.trans haZ.symm))
        · exact fun h => hqb (Prod.ext h (hq0.trans hbZ.symm))
      obtain ⟨hin, _, _, _⟩ := (P i.val).mHr
        (hP i.val) (hi i.val) (hPu i.val) (fq i.val) (hW i.val) (mJ i.val)
        (hW j) (by rw [bbm]; exact mJ j) (hWD j)
        (fun _ hx => hx.2) (fun x hx => bbm.symm ▸ hx.2) hBD hd hqj hq0 f6H
      obtain ⟨x, hx⟩ := (hW j).sdiff_nonempty
      exact (disjoint_left.mp (kO j) (hin hx)
        ((fq j).symm.subset (Or.inl hx.1))).elim
    · intro x hx
      refine ⟨mem_iUnion.mpr ⟨i.val, (hW i.val).1 hx⟩, ?_⟩
      rcases hx with hxa | hxb
      · rw [hxa]
        exact left_mem_segment ℝ _ _
      · rw [hxb]
        exact right_mem_segment ℝ _ _
  refine ⟨i.val, closure (P i.val).inside, hball i.val, hcompact i.val,
    (closure_mono i.property).trans (aor seed C hC aqD), hbase i.val, ?_, axW,
    n i.val, P i.val, hP i.val, hi i.val, hPu i.val, fq i.val, rfl⟩
  apply Subset.antisymm
  · rintro x ⟨hxB, hxW⟩
    rw [closure_eq_self_union_frontier, (P i.val).aDc (hP i.val) (hi i.val)] at hxB
    rcases hxB with aJB | ag8
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp hxW
      exact (disjoint_left.mp (kO j) aJB
        ((fq j).symm.subset (Or.inl hxj))).elim
    · rcases fq i.val ▸ ag8 with eB9 | aPP
      · exact eB9
      · exact (hW i.val).1 (axW.subset ⟨hxW, aPP⟩)
  · intro x hx
    exact ⟨(hball i.val).1 (Or.inl hx), mem_iUnion.mpr ⟨i.val, hx⟩⟩
end PoincareMT.aY.dO
end
