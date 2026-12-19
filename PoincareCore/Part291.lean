/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PoincareCore.Part285
import PoincareCore.Part286
import PoincareCore.Part288
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => Diffeomorph
local notation:max "Qc" => ContDiff
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => TopologicalSpace
local notation:max "Qf" => EuclideanSpace
local notation:max "Qg" => ContinuousAt
local notation:max "Qh" => Continuous
local notation:max "Qi" => NormedAddCommGroup
local notation:max "Qj" => IsCompact
local notation:max "Qk" => TangentSpace
local notation:max "Ql" => ContMDiff
local notation:max "Qm" => ContinuousOn
local notation:max "Qn" => HasCompactSupport
local notation:max "Qo" => ChartedSpace
local notation:max "Qp" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped ContDiff
namespace PoincareMT.lN.ebR
theorem w4Q
    {α : Type*} {p : α → ℝ → ℝ}
    (hs : ∀ a, Qc ℝ ∞ (p a))
    (qO : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ a r, 0 ≤ r →
      |iteratedDeriv j (p a) r| ≤ M)
    (hvalue : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a r, 0 ≤ r →
      (1 + r ^ 2) ^ n * |p a r| ≤ C) :
    ∀ j n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a r, 0 ≤ r →
      (1 + r ^ 2) ^ n * |iteratedDeriv j (p a) r| ≤ C := by
  have hsj (j : ℕ) (a : α) : Qc ℝ ∞ (iteratedDeriv j (p a)) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hs a
    | succ j ih =>
        rw [iteratedDeriv_succ]
        exact (contDiff_infty_iff_deriv.mp ih).2
  intro j
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hvalue
  | succ j ih =>
      intro n
      obtain ⟨C, hC, w5m⟩ := ih (n + n)
      obtain ⟨M, hM, hMj⟩ := qO (j + 1 + 1)
      refine ⟨2 * C + M, by positivity, ?_⟩
      intro a r hr
      have kJ (z : ℝ) (hz : 0 ≤ z) :
          |deriv (deriv (iteratedDeriv j (p a))) z| ≤ M := by
        simpa only [iteratedDeriv_succ] using hMj a z hz
      have h := w49 (hsj j a) n hM (w5m a) kJ r hr
      simpa only [iteratedDeriv_succ] using h
end PoincareMT.lN.ebR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qe M]
  [Qo (Qf ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
theorem pyu
    (g h : RiemannianMetric n M) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x : M, ∀ v : Qk (𝓡 n) x,
      h.cV x v ≤ C * g.cV x v) (x y : M) :
    h.edist x y ≤ ENNReal.ofReal C * g.edist x y := by
  let : Bundle.RiemannianBundle (Qk (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdiv : h.edist x y / ENNReal.ofReal C ≤ g.edist x y := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    obtain ⟨γ, hγ0, hγ1, aFm, bxq⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt hb
    have uj := dxh g h γ 0 1 C hC.le
      (fun u _ => hbound (γ u))
    have hdist : h.edist x y ≤ h.pathELength γ 0 1 := by
      let : Bundle.RiemannianBundle (Qk (𝓡 n) : M → Type _) :=
        ⟨h.toRiemannianMetric⟩
      exact Manifold.riemannianEDist_le_pathELength aFm hγ0 hγ1 zero_le_one
    apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hC).ne'
      ENNReal.ofReal_ne_top).mpr
    exact (hdist.trans uj).trans
      ((mul_le_mul_right bxq.le _).trans_eq (mul_comm _ _))
  simpa only [mul_comm] using (ENNReal.div_le_iff
    (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top).mp hdiv
theorem lRE [T3Space M]
    (g h : RiemannianMetric n M) (hg : mC g)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x : M, ∀ v : Qk (𝓡 n) x,
      g.cV x v ≤ C * h.cV x v) : mC h := by
  have hdist := pyu h g hC hbound
  rw [lRv] at hg ⊢
  refine EMetricSpace.w2J (C := C)
    g.toEMetricSpace h.toEMetricSpace hg
    (g.toEMetricSpace_topology.trans h.toEMetricSpace_topology.symm) ?_
  intro x y
  simpa only [toEMetricSpace_edist] using hdist x y
end PoincareMT.RiemannianMetric
namespace PoincareMT.ao0
theorem complete (P : kD.{0}) {g₀ : k5}
    (G : ao0 g₀) {t : ℝ} (ht : t ∈ Set.Ico 0 G.lifetime) :
    mC (G.flow.metric t) := by
  obtain ⟨K, _, acM⟩ := G.w3U P ht.1 ht.2
  let A : ℝ := Real.exp (-6 * K * t)
  have hA : 0 < A := Real.exp_pos _
  apply RiemannianMetric.lRE
    g₀.metric (G.flow.metric t) g₀.complete (inv_pos.mpr (Real.sqrt_pos.mpr hA))
  intro x v
  have afR := (acM t ⟨ht.1, le_rfl⟩ x v).1
  have yT := Real.sqrt_le_sqrt afR
  rw [Real.sqrt_mul hA.le] at yT
  change Real.sqrt A * g₀.metric.cV x v ≤
    (G.flow.metric t).cV x v at yT
  exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hA)).2 yT
end PoincareMT.ao0
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold Bundle BigOperators
namespace PoincareMT.lN.Uniqueness
theorem w46
    {E : Type*} [Qi E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) {η : ℝ} (hη : 0 < η) :
    ∃ q : E → ℝ, Qc ℝ ∞ q ∧ q x = f x ∧
      (∀ᶠ y in 𝓝 x, f y ≤ q y) ∧ fderiv ℝ q x = fderiv ℝ f x ∧
      ∀ v w, fderiv ℝ (fderiv ℝ q) x v w =
        fderiv ℝ (fderiv ℝ f) x v w + 2 * η * inner ℝ v w := by
  let B := fderiv ℝ (fderiv ℝ f) x
  let I : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hI (v w : E) : I v w = inner ℝ v w := rfl
  let A := B + (2 * η) • I
  let q := dqh (f x) (fderiv ℝ f x) A x
  have hB : ∀ v w, B v w = B w v := hf.isSymmSndFDerivAt (by simp)
  have hA : ∀ v w, A v w = A w v := by
    intro v w
    simp only [A, add_apply, smul_apply, smul_eq_mul, hI]
    rw [hB, real_inner_comm v w]
  have hq : Qc ℝ ∞ q := w4Z _ _ _ _
  refine ⟨q, hq, pyC _ _ _ _, ?_, ?_, ?_⟩
  · have awd := (w41 hf).bound hη
    filter_upwards [awd] with y hy
    have he : q y = dqh (f x) (fderiv ℝ f x) B x y + η * ‖y - x‖ ^ 2 := by
      simp only [q, dqh, A, add_apply, smul_apply, smul_eq_mul,
        hI, real_inner_self_eq_norm_sq]
      ring
    rw [he]
    have hh := (le_abs_self _).trans hy
    simpa only [B, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y - x‖), add_comm] using
      (sub_le_iff_le_add.mp hh)
  · rw [show q = dqh (f x) (fderiv ℝ f x) A x from rfl,
      pyE _ _ _ hA]
    simp
  · intro v w
    rw [show q = dqh (f x) (fderiv ℝ f x) A x from rfl,
      w40 _ _ _ hA]
    rfl
theorem w3P {n : ℕ}
    {g : RiemannianMetric n (Qf ℝ (Fin n))} (D : aO g)
    {f : Qf ℝ (Fin n) → ℝ} {x : Qf ℝ (Fin n)}
    (hf : ContDiffAt ℝ ∞ f x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Qf ℝ (Fin n) → ℝ, Qc ℝ ∞ q ∧ q x = f x ∧
      (∀ᶠ y in 𝓝 x, f y ≤ q y) ∧ D.laplacian q x ≤ D.laplacian f x + δ := by
  let e : Fin (Module.finrank ℝ (Qk (𝓡 n) x)) → Qf ℝ (Fin n) :=
    g.orthonormalBasis x
  let H := ∑ i, ‖e i‖ ^ 2
  have hH : 0 ≤ H := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let η := δ / (2 * (H + 1))
  have hη : 0 < η := div_pos hδ (by positivity)
  obtain ⟨q, hq, ayF, j4, fO, kJ⟩ :=
    w46
      (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hη
  refine ⟨q, hq, ayF, j4, ?_⟩
  have hh (v w : Qf ℝ (Fin n)) :
      D.k8 q x v w = D.k8 f x v w + 2 * η * inner ℝ v w := by
    rw [D.cOA hq.contDiffAt,
      D.cOA hf, fO, kJ]
    ring
  have ab7 : D.laplacian q x = D.laplacian f x + 2 * η * H := by
    simp only [aO.laplacian, hh, real_inner_self_eq_norm_sq,
      Finset.sum_add_distrib, ← Finset.mul_sum, H]
    rfl
  have b8W : 2 * η * (H + 1) = δ := by
    dsimp only [η]
    field_simp
  rw [ab7]
  nlinarith
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.agj
theorem w3k
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ x : cZ,
      (E.flow.connection t).aah 2 x ≤ C := by
  classical
  have kF : (1 / 2 : ℝ) < E.flow.base.lifetime := by rw [E.aNY]; norm_num
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Ico 0 E.flow.base.lifetime :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt kF⟩
  let F := Poincare.Geometry.bY.ad8.asr E.flow.base.flow
    hsub (ordConnected_Icc) ⟨0, by norm_num, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨K₀, hK₀, kq⟩ := E.flow.base.bf1
    (1 / 2) (by norm_num) kF
  choose C hC hCb using E.bf0.fUt
  let K := max K₀ (∑ j ∈ Finset.range 3, C j) + 1
  have brl : K₀ ≤ K := by dsimp [K]; linarith [le_max_left K₀ (∑ j ∈ Finset.range 3, C j)]
  have hK : 0 < K := by
    dsimp [K]
    linarith [le_max_left K₀ (∑ j ∈ Finset.range 3, C j)]
  have hCK (j : ℕ) (hj : j ≤ 2) : C j ≤ K := by
    have b5h : j ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
    have hsum := Finset.single_le_sum (fun i (_ : i ∈ Finset.range 3) => hC i) b5h
    dsimp [K]
    linarith [le_max_right K₀ (∑ j ∈ Finset.range 3, C j)]
  have oC (j : ℕ) (hj : j ≤ 2) (x : cZ) :
      (F.connection 0).aah j x ≤ K := by
    have aeF (g h : RiemannianMetric 3 cZ)
        (D : aO g) (D' : aO h) (heq : g = h) (hD : HEq D D') :
        D.aah j x = D'.aah j x := by
      subst h
      cases eq_of_heq hD
      rfl
    change (E.flow.base.flow.connection 0).aah j x ≤ K
    rw [aeF _ _ _ _ E.flow.base.aPW E.flow.base.b6J]
    exact (hCb j x).trans (hCK j hj)
  obtain ⟨B, hB, axL⟩ := P.gwj 3 2 2 K (K / 2) 1
    hK (by positivity) (by norm_num)
  refine ⟨B, hB, ?_⟩
  intro t ht x
  have hcompact : Qj (closure ((F.metric 0).ball x 1)) :=
    Proofs.M09.bri (F.metric 0)
      (E.complete 0 ⟨le_rfl, E.flow.base.ayl⟩) x 1
  have hx : x ∈ (F.metric 0).ball x (1 / 2) := by
    change (F.metric 0).edist x x < ENNReal.ofReal (1 / 2)
    rw [← RiemannianMetric.toEMetricSpace_edist]
    have hz := @edist_self cZ
      (F.metric 0).toEMetricSpace.toPseudoEMetricSpace x
    rw [hz]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have htime : (1 / 2 : ℝ) ≤ (K / 2) / K := by
    rw [le_div_iff₀ hK]
    linarith
  have hbound := axL cZ (1 / 2) (by norm_num) htime F x hcompact
    (fun s hs y => ((le_abs_self _).trans (kq s hs y)).trans brl)
    oC t ht (Or.inr le_rfl) x hx
  change (F.connection t).aah 2 x ≤ B
  simpa only [Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero, div_one] using hbound
theorem w3l
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ x : cZ,
      -L ≤ (E.flow.connection t).laplacian (E.flow.connection t).aF x +
        2 * (E.flow.connection t).z6 x := by
  obtain ⟨C, hC, hbound⟩ := E.w3k P
  refine ⟨27 * C, by positivity, ?_⟩
  intro t ht x
  have ab7 := (E.flow.connection t).fS2
    (P.acO 3 cZ _ _) x
  have m5 : 0 ≤ (E.flow.connection t).z6 x :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  norm_num only [Nat.cast_ofNat, pow_succ, pow_zero] at ab7
  have h := hbound t ht x
  have hneg := (abs_le.mp ab7).1
  nlinarith
theorem w3j
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) :
    ∃ δ B : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < B ∧
      ∀ t ∈ Icc 0 δ, ∀ x : cZ, B ≤ (E.flow.connection t).aF x := by
  obtain ⟨L, hL, hbound⟩ := E.w3l P
  let a := E.bf0.bDf⁻¹
  have ha : 0 < a := inv_pos.mpr E.bf0.cJv
  let δ := min (1 / 2) (a / (2 * L))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have aqE : δ ≤ 1 / 2 := min_le_left _ _
  have hδL : L * δ ≤ a / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp (min_le_right (1 / 2) (a / (2 * L)))
    dsimp [δ]
    linarith
  refine ⟨δ, a / 2, hδ, aqE, by positivity, ?_⟩
  intro t ht x
  have hsub : Icc 0 δ ⊆ Ico 0 E.flow.base.lifetime := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    rw [E.aNY]
    linarith [hs.2]
  have hderiv (s : ℝ) (hs : s ∈ Icc 0 δ) :=
    (P.ay4 3 cZ _ E.flow.base.flow s (hsub hs) x).mono hsub
  have hmono : MonotoneOn
      (fun s => (E.flow.connection s).aF x + L * s) (Icc 0 δ) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 δ)
      (fun s hs => ((hderiv s hs).add ((hasDerivWithinAt_id s _).const_mul L)).continuousWithinAt)
      (fun s hs => ((hderiv s (interior_subset hs)).add
        ((hasDerivWithinAt_id s _).const_mul L)).mono interior_subset)
    intro s hs
    have hs' := interior_subset hs
    have h := hbound s ⟨hs'.1, hs'.2.trans aqE⟩ x
    change 0 ≤ (E.flow.connection s).laplacian (E.flow.connection s).aF x +
      2 * (E.flow.connection s).z6 x + L * 1
    linarith
  have oC : a ≤ (E.flow.connection 0).aF x := by
    have aeF (g h : RiemannianMetric 3 cZ)
        (D : aO g) (D' : aO h) (heq : g = h) (hD : HEq D D') :
        D.aF x = D'.aF x := by
      subst h
      cases eq_of_heq hD
      rfl
    change a ≤ (E.flow.base.flow.connection 0).aF x
    rw [aeF _ _ _ _ E.flow.base.aPW E.flow.base.b6J]
    exact (E.bf0.fUs x).1
  have h := hmono ⟨le_rfl, hδ.le⟩ ht ht.1
  have hLt := mul_le_mul_of_nonneg_left ht.2 hL.le
  simp only [mul_zero, add_zero] at h
  linarith
end PoincareMT.agj
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
namespace PoincareMT.lN
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem w2W
    {M : Type*} [Qe M]
    [Qo (Qf ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g)
    (hpos : ∀ x, 0 < D.aF x)
    (hreg : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ D.aF)
    {A H a b : ℝ} (hA : 0 ≤ A) (hab : a < b)
    (oR : ∀ x, H ≤ D.aF x →
      ∀ v : Qk (𝓡 3) x, g.inner x v v = 1 →
        |mvfderiv (𝓡 3) D.aF x v| ≤
          A * D.aF x ^ (3 / 2 : ℝ))
    (gamma : ℝ → M) (kN : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc a b))
    (tW : ∀ u ∈ Icc a b, H ≤ D.aF (gamma u)) :
    edist (D.aF (gamma a) ^ (-1 / 2 : ℝ))
      (D.aF (gamma b) ^ (-1 / 2 : ℝ)) ≤
        ENNReal.ofReal (A / 2) * g.pathELength gamma a b := by
  let : Bundle.RiemannianBundle (Qk (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let f (x : M) := D.aF x ^ (-1 / 2 : ℝ)
  have hf (x : M) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 f x :=
    (Real.contDiffAt_rpow_const_of_ne (hpos x).ne').contMDiffAt.comp x
      ((hreg x).of_le (by simp))
  have hnorm (x : M) (v : Qk (𝓡 3) x) : ‖v‖ = g.cV x v := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  let eta := f ∘ gamma
  have jh : ContDiffOn ℝ 1 eta (Icc a b) := by
    apply contMDiffOn_iff_contDiffOn.mp
    have hF7 : Qd (𝓡 3) 𝓘(ℝ, ℝ) 1 f univ :=
      fun x _ => (hf x).contMDiffWithinAt
    exact hF7.comp kN (mapsTo_univ _ _)
  calc
    _ = ‖eta b - eta a‖ₑ := by
      rw [edist_comm, edist_eq_enorm_sub]
      rfl
    _ ≤ ∫⁻ u in Icc a b, ‖derivWithin eta (Icc a b) u‖ₑ :=
      enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc jh hab.le
    _ = ∫⁻ u in Icc a b,
        ‖mvfderivWithin 𝓘(ℝ, ℝ) eta (Icc a b) u 1‖ₑ := by
      simp_rw [← fderivWithin_derivWithin, mvfderivWithin,
        mfderivWithin_eq_fderivWithin]
      rfl
    _ ≤ ∫⁻ u in Icc a b, ENNReal.ofReal (A / 2) *
        ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) gamma (Icc a b) u 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro u hu
      have hchain : mvfderivWithin 𝓘(ℝ, ℝ) eta (Icc a b) u =
          (mvfderiv (𝓡 3) f (gamma u)).comp
            (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) gamma (Icc a b) u) := by
        apply mvfderiv_comp_mfderivWithin
        · exact (hf _).mdifferentiableAt one_ne_zero
        · exact kN.mdifferentiableOn one_ne_zero u hu
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc hab u hu
      rw [hchain, ContinuousLinearMap.comp_apply]
      have h := ENNReal.ofReal_le_ofReal
        (D.w2X (gamma u) (hpos _)
          ((hreg _).mdifferentiableAt (by simp)) (oR _ (tW u hu))
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) gamma (Icc a b) u 1))
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A / 2)] at h
      simpa only [← ofReal_norm, hnorm, Real.norm_eq_abs, f] using h
    _ = _ := by
      rw [RiemannianMetric.pathELength, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        pathELength_eq_lintegral_mfderivWithin_Icc]
theorem pxL
    {M : Type*} [Qe M]
    [Qo (Qf ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g)
    (hpos : ∀ x, 0 < D.aF x)
    (hreg : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ D.aF)
    {A H K : ℝ} (hA : 0 < A) (hK : 0 < K) (hHK : H ≤ K)
    (oR : ∀ x, H ≤ D.aF x →
      ∀ v : Qk (𝓡 3) x, g.inner x v v = 1 →
        |mvfderiv (𝓡 3) D.aF x v| ≤
          A * D.aF x ^ (3 / 2 : ℝ))
    {x y : M} (hx : D.aF x ≤ K)
    (hy : y ∈ g.ball x (K ^ (-1 / 2 : ℝ) / A)) :
    K ^ (-1 / 2 : ℝ) / 2 ≤ D.aF y ^ (-1 / 2 : ℝ) := by
  let : Bundle.RiemannianBundle (Qk (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  by_contra hbad
  have ctZ : D.aF y ^ (-1 / 2 : ℝ) < K ^ (-1 / 2 : ℝ) / 2 :=
    lt_of_not_ge hbad
  have afcP : 0 < K ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hK _
  have hyK : K < D.aF y := by
    by_contra hyK
    have hpow := Real.rpow_le_rpow_of_nonpos (hpos y) (le_of_not_gt hyK)
      (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    linarith
  obtain ⟨gamma, h0, h1, kN, uj⟩ := Manifold.exists_lt_of_riemannianEDist_lt hy
  let f (u : ℝ) := D.aF (gamma u)
  have hcont : Qm f (Icc 0 1) := hreg.continuous.comp_continuousOn kN.continuousOn
  have hclosed : IsClosed (Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic K) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨c, hc, hlast⟩ :=
    (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isGreatest
      ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by simpa only [mem_preimage, mem_Iic, f, h0] using hx⟩⟩
  have hc1 : c < 1 := by
    apply lt_of_le_of_ne hc.1.2
    intro heq
    have h := hc.2
    rw [heq] at h
    exact not_le_of_gt hyK (by simpa only [mem_preimage, mem_Iic, f, h1] using h)
  have hcK : f c = K := by
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc hc1.le
      (hcont.mono (Icc_subset_Icc hc.1.1 le_rfl))
      ⟨hc.2, by simpa only [f, h1] using hyK.le⟩
    have huc : u ≤ c := hlast ⟨⟨hc.1.1.trans hu.1, hu.2⟩, hfu.le⟩
    simpa only [le_antisymm huc hu.1] using hfu
  have tW : ∀ u ∈ Icc c 1, H ≤ f u := by
    intro u hu
    by_cases huc : u = c
    · simpa only [huc, hcK] using hHK
    · have hcu : c < u := lt_of_le_of_ne hu.1 (Ne.symm huc)
      have hKu : K < f u := by
        by_contra h
        exact not_le_of_gt hcu
          (hlast ⟨⟨hc.1.1.trans hu.1, hu.2⟩, le_of_not_gt h⟩)
      exact hHK.trans hKu.le
  have hdist := w2W g D hpos hreg hA.le hc1 oR gamma
    (kN.mono (Icc_subset_Icc hc.1.1 le_rfl)) tW
  have hmono : g.pathELength gamma c 1 ≤ g.pathELength gamma 0 1 :=
    Manifold.pathELength_mono hc.1.1 le_rfl
  have j4 : edist (K ^ (-1 / 2 : ℝ))
      (D.aF y ^ (-1 / 2 : ℝ)) < ENNReal.ofReal (K ^ (-1 / 2 : ℝ) / 2) := by
    have h := hdist.trans (mul_le_mul_right hmono _)
    have w2Y : D.aF (gamma c) = K := hcK
    rw [w2Y, h1] at h
    have hstrict := ENNReal.mul_lt_mul_right
      (ne_of_gt (ENNReal.ofReal_pos.mpr (half_pos hA))) ENNReal.ofReal_ne_top uj
    have heq : ENNReal.ofReal (A / 2) * ENNReal.ofReal (K ^ (-1 / 2 : ℝ) / A) =
        ENNReal.ofReal (K ^ (-1 / 2 : ℝ) / 2) := by
      rw [← ENNReal.ofReal_mul (half_pos hA).le]
      congr 1
      field_simp
    exact (h.trans_lt hstrict).trans_eq heq
  have jG : ENNReal.ofReal (K ^ (-1 / 2 : ℝ) / 2) ≤
      edist (K ^ (-1 / 2 : ℝ)) (D.aF y ^ (-1 / 2 : ℝ)) := by
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    have habs : 0 ≤ K ^ (-1 / 2 : ℝ) - D.aF y ^ (-1 / 2 : ℝ) := by
      linarith
    rw [abs_of_nonneg habs]
    linarith
  exact not_lt_of_ge jG j4
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Matrix
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev jRS : cZ := EuclideanSpace.single 2 1
private theorem pBf (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (x : cZ) :
    Matrix.toEuclideanLin (A * B) x =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  change WithLp.toLp 2 ((A * B) *ᵥ x.ofLp) =
    WithLp.toLp 2 (A *ᵥ (B *ᵥ x.ofLp))
  rw [Matrix.mulVec_mulVec]
theorem fmm (x : cZ) :
    ∃ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      aav A (‖x‖ • jRS) = x := by
  let u := ‖x‖ • jRS
  have hu : ‖u‖ = ‖x‖ := by
    simp [u, jRS, norm_smul]
  let L := (ℝ ∙ (u - x))ᗮ.reflection
  have hL : L u = x := Submodule.reflection_sub hu
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let M := L.toMatrix b.toBasis b.toBasis
  have hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ := L.toMatrix_mem_unitaryGroup b b
  have afT : Matrix.toEuclideanLin M = L.toLinearEquiv.toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix _ _ _
  have hdet : M.det = 1 ∨ M.det = -1 := by
    rw [← sq_eq_one_iff]
    simpa [pow_two] using (Matrix.det_of_mem_unitary hM).2
  rcases hdet with hp | hn
  · refine ⟨⟨M, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hM, hp⟩⟩, ?_⟩
    change Matrix.toEuclideanLin M u = x
    rw [afT]
    exact hL
  · let J : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, 1, 0; 0, 0, 1]
    have hJ : J ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.mul_apply, Fin.sum_univ_succ]
    have xet : J.det = -1 := by simp [J, Matrix.det_fin_three]
    have hJu : Matrix.toEuclideanLin J u = u := by
      ext i
      fin_cases i <;>
        simp [J, u, jRS, EuclideanSpace.single]
    refine ⟨⟨M * J, Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.orthogonalGroup (Fin 3) ℝ).mul_mem hM hJ, ?_⟩⟩, ?_⟩
    · rw [Matrix.det_mul, hn, xet]
      norm_num
    · change Matrix.toEuclideanLin (M * J) u = x
      rw [pBf, hJu, afT]
      exact hL
theorem fl4
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x y : cZ) :
    inner ℝ (aav A x) (aav A y) = inner ℝ x y := by
  have hA := (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1
  have hAA := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA
  change (A.1 *ᵥ y.ofLp) ⬝ᵥ (A.1 *ᵥ x.ofLp) = y.ofLp ⬝ᵥ x.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hAA, Matrix.vecMul_one]
theorem xeu
    (A B : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : cZ) :
    aav (A * B) x = aav A (aav B x) :=
  pBf A.1 B.1 x
theorem xev (x : cZ) : aav 1 x = x := by
  change Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) x = x
  simp
theorem jRN
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : cZ) :
    aav A (aav A⁻¹ x) = x := by
  rw [← xeu, mul_inv_cancel, xev]
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem xeJ
    {g : RiemannianMetric 3 cZ} (D : aO g)
    {p : cZ} {φ : cZ → cZ}
    (hφ : ContDiffAt ℝ ∞ φ p) (hzero : φ p = 0)
    (hderiv : HasFDerivAt φ (ContinuousLinearMap.id ℝ cZ) p)
    (v w : cZ) :
    D.k8 (fun y => g.inner p (φ y) (φ y)) p v w = 2 * g.inner p v w := by
  let B := g.jd p
  let f : cZ → ℝ := fun y => B (φ y) (φ y)
  have hf : ContDiffAt ℝ ∞ f p :=
    (contDiffAt_const.clm_apply hφ).clm_apply hφ
  have hpoint (y : cZ) (hy : DifferentiableAt ℝ φ y)
      (a : cZ) :
      fderiv ℝ f y a = B (fderiv ℝ φ y a) (φ y) + B (φ y) (fderiv ℝ φ y a) := by
    have hh := ((hasFDerivAt_const B y).clm_apply hy.hasFDerivAt).clm_apply hy.hasFDerivAt
    have heq := congrArg (fun L => L a) hh.fderiv
    simpa only [f, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, zero_apply, zero_add, add_zero, add_comm] using heq
  have fO : fderiv ℝ f p = 0 := by
    ext a
    rw [hpoint p hderiv.differentiableAt, hzero]
    simp
  have hA := ((hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const w p)
  have hL := ((hasFDerivAt_const B p).clm_apply hA).clm_apply hderiv
  have hR := ((hasFDerivAt_const B p).clm_apply hderiv).clm_apply hA
  have hsum := hL.add hR
  change HasFDerivAt (fun y => B (fderiv ℝ φ y w) (φ y) +
    B (φ y) (fderiv ℝ φ y w)) _ p at hsum
  have heq : (fun y => fderiv ℝ f y w) =ᶠ[𝓝 p]
      (fun y => B (fderiv ℝ φ y w) (φ y) + B (φ y) (fderiv ℝ φ y w)) := by
    filter_upwards [(hφ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy
    exact hpoint y (hy.differentiableAt (by simp)) w
  have kJ : fderiv ℝ (fderiv ℝ f) p v w = 2 * B v w := by
    have heval :=
      ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const w p)
    have hval := congrArg (fun L => L v) heval.fderiv
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add] at hval
    rw [← hval, heq.fderiv_eq, hsum.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, hzero, hderiv.fderiv,
      ContinuousLinearMap.id_apply, zero_apply, map_zero, zero_add, add_zero]
    change B w v + B v w = 2 * B v w
    rw [show B w v = B v w from g.symm p w v]
    ring
  change D.k8 f p v w = _
  rw [D.cOA hf, fO, zero_apply, sub_zero, kJ]
  rfl
theorem xeF
    {g : RiemannianMetric 3 cZ} (D : aO g)
    {p : cZ} {φ : cZ → cZ}
    (hφ : ContDiffAt ℝ ∞ φ p) (hzero : φ p = 0)
    (hderiv : HasFDerivAt φ (ContinuousLinearMap.id ℝ cZ) p) :
    D.laplacian (fun y => g.inner p (φ y) (φ y)) p = 6 := by
  let : Bundle.RiemannianBundle (Qk (𝓡 3) : cZ → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hb (i : Fin (Module.finrank ℝ (Qk (𝓡 3) p))) :
      g.inner p (g.orthonormalBasis p i) (g.orthonormalBasis p i) = 1 := by
    change inner ℝ (g.orthonormalBasis p i) (g.orthonormalBasis p i) = 1
    rw [real_inner_self_eq_norm_sq, (g.orthonormalBasis p).norm_eq_one, one_pow]
  simp only [aO.laplacian, xeJ D hφ hzero hderiv, hb]
  have hdim : Module.finrank ℝ (Qk (𝓡 3) p) = 3 := finrank_euclideanSpace_fin
  norm_num [hdim]
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Matrix
namespace PoincareMT.lN.Uniqueness
noncomputable def bTZ (s : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨!![Real.cos s, -Real.sin s, 0;
      Real.sin s, Real.cos s, 0;
      0, 0, 1], by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ] <;>
        nlinarith [Real.sin_sq_add_cos_sq s]
    · simp [Matrix.det_fin_three]
      nlinarith [Real.sin_sq_add_cos_sq s]⟩
end PoincareMT.lN.Uniqueness
end
section
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
local macro "D.mvfderiv_inner" : term =>
  `(PoincareMT.aO.afdy $(Lean.mkIdent `D))
local notation "M04.hessianOnFields_eq_hessian_of_contMDiff" => PoincareMT.aaH.hessianOnFields_eq_hessian_of_contMDiff
set_option autoImplicit false
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
local notation:max "V" n:max => EuclideanSpace ℝ (Fin n)
theorem jRU {n : ℕ} {X : V n → V n}
    (hX : Qc ℝ ∞ X) :
    Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y => Bundle.TotalSpace.mk' (V n) y (E := Qk (𝓡 n)) (X y)) := by
  intro x
  rw [Bundle.contMDiffAt_totalSpace]
  exact ⟨contMDiffAt_id, by simpa using hX.contMDiff.contMDiffAt⟩
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open Poincare.Analysis.Sobolev.Weak
noncomputable section
universe u
namespace PoincareMT.q6
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
theorem nUr {m : ℕ} (u : aW → Qf ℝ (Fin m))
    (hu : Qc ℝ ∞ u) {O : Set aW} (hO : IsOpen O) (i : Fin 2) (a : Fin m) :
    aaK i (fun x => (fderiv ℝ u x (b i)) a) (fun x => u x a) O := by
  let L : Qf ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj a
  have hc : ContDiff ℝ 1 (fun x => u x a) := L.contDiff.comp (hu.of_le (by simp))
  have hd : (fun x => fderiv ℝ (fun y => u y a) x (EuclideanSpace.single i 1)) =
      fun x => (fderiv ℝ u x (b i)) a := by
    funext x
    change fderiv ℝ (L ∘ u) x (EuclideanSpace.single i 1) = L (fderiv ℝ u x (b i))
    rw [(L.hasFDerivAt.comp x ((hu.differentiable (by simp)) x).hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.basisFun_apply]
  have h := aaK.of_contDiff (i := i) (Ω := O) hO hc
  rwa [hd] at h
theorem sM7 :
    ∃ delta C : ℝ, 0 < delta ∧ 0 < C ∧ ∀ (m : ℕ) (D F : ℝ), 0 ≤ D → 0 ≤ F →
      ∀ (u f : aW → Qf ℝ (Fin m)),
      Qc ℝ ∞ u → Qm f (Metric.ball 0 2) →
      (∀ x ∈ Metric.ball (0 : aW) 2, ‖u x‖ ≤ D ∧
        ∀ i : Fin 2, ‖fderiv ℝ u x (b i)‖ ≤ D) →
      (∀ x ∈ Metric.ball (0 : aW) 2, ‖f x‖ ≤ F) →
      (∀ x ∈ Metric.ball (0 : aW) 2,
        ‖(∑ i : Fin 2, c7L u x i i) - f x‖ ≤
          delta * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖c7L u x i j‖ ^ 2)) →
      ∀ i, ∀ x ∈ Metric.closedBall (0 : aW) (1 / 4),
        ∀ y ∈ Metric.closedBall (0 : aW) (1 / 4),
        ‖fderiv ℝ u x (b i) - fderiv ℝ u y (b i)‖ ≤
          C * (D + F) * Real.sqrt (Real.sqrt (dist x y)) := by
  obtain ⟨delta, C, hdelta, hC, hmod⟩ := sJK
  refine ⟨delta, C, hdelta, hC, ?_⟩
  intro m D F hD hF u f hu hf nQ hsource hres
  let mu := volume.restrict (Metric.ball (0 : aW) 2)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  let p := fun i x => fderiv ℝ u x (b i)
  let H := fun i j x => c7L u x i j
  have hp (i : Fin 2) : Qc ℝ ∞ (p i) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hH (i j : Fin 2) : Qh (H i j) :=
    ((hp i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hm (v : aW → Qf ℝ (Fin m)) (hv : Qh v) :
      MemLp v 2 mu := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : aW) 2).exists_bound_of_continuousOn
      hv.continuousOn
    apply MemLp.of_bound hv.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hB x (Metric.ball_subset_closedBall hx)
  have hfm : MemLp f 4 mu := by
    apply MemLp.of_bound (hf.aestronglyMeasurable Metric.isOpen_ball.measurableSet) F
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hsource x hx
  intro i x hx y hy
  exact hmod m D F hD hF (hm u hu.continuous) (fun i => hm _ (hp i).continuous)
    (nUr u hu Metric.isOpen_ball) (fun i j => hm _ (hH i j))
    (fun i j a => nUr (p i) (hp i) Metric.isOpen_ball j a)
    hfm (fun i => (hp i).continuous.continuousOn) (fun x hx => (nQ x hx).1)
    (fun i x hx => (nQ x hx).2 i) hsource hres i x hx y hy
variable {n : ℕ} {M : Type u} [Qe M]
  [Qo (Qf ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local instance aeXJ : Qi (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeXK : Qp ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aeXL :
    Qi (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeXM :
    Qp ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aeXN : Qi (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeXO : Qp ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
theorem sM8
    (g : RiemannianMetric n M) (p : M) (u : aW → E) (lambda : aW → ℝ)
    {O : Set aW} (_hO : IsOpen O) {K : Set E} (hK : Qj K)
    (hKt : K ⊆ (extChartAt (𝓡 n) p).target)
    (hu : Qc ℝ ∞ u) (aaY : Qc ℝ ∞ lambda)
    (hrange : MapsTo u O K) (hpos : ∀ x ∈ O, 0 < lambda x)
    {rho : ℝ} (jD : 0 < rho) (c : ℝ) :
    Qm (faj g p u lambda rho c) O := by
  let G := g.c7 (extChartAt (𝓡 n) p).symm
  let Gamma := abq.aaZ G
  let V := fun i x => fderiv ℝ u x (b i)
  let Q := fun x => ∑ i : Fin 2, G (u x) (V i x) (V i x)
  let den := fun x => rho ^ 2 * lambda x + Q x
  obtain ⟨kappa, _, aaS, _, _, _, bVM⟩ := cOI g p hK hKt
  have hV (i : Fin 2) : Qh (V i) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdl (i : Fin 2) : Qh (fun x => fderiv ℝ lambda x (b i)) :=
    (aaY.continuous_fderiv (by simp)).clm_apply continuous_const
  intro x hx
  have hG : ContDiffAt ℝ ∞ G (u x) :=
    (g.apf p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (hKt (hrange hx)))
  have hGc : Qg (fun y => G (u y)) x := hG.continuousAt.comp (hu.continuous.continuousAt)
  have kK8 : Qg (fun y => fderiv ℝ G (u y)) x :=
    (hG.fderiv_right (m := ∞) (by simp)).continuousAt.comp (hu.continuous.continuousAt)
  have ahj : Qg (fun y => Gamma (u y)) x :=
    (abq.aOg hG
      (g.aDh p (hKt (hrange hx)))).continuousAt.comp
        (hu.continuous.continuousAt)
  have hQ : Qg Q x := by
    dsimp only [Q]
    exact tendsto_finsetSum _ (fun i _ => (hGc.clm_apply (hV i).continuousAt).clm_apply
      (hV i).continuousAt)
  have hQ0 : 0 ≤ Q x := Finset.sum_nonneg fun i _ =>
    (mul_nonneg aaS.le (sq_nonneg _)).trans (bVM _ (hrange hx) _)
  have hd : 0 < den x := by
    have hlx := hpos x hx
    dsimp only [den]
    positivity
  have hdc : Qg den x := ((continuousAt_const.mul aaY.continuous.continuousAt).add hQ)
  have hsum : Qg (fun y => ∑ i : Fin 2,
      ((∑ k : Fin 2, fderiv ℝ G (u y) (V i y) (V k y) (V k y)) -
        Q y * fderiv ℝ lambda y (b i) / lambda y) • V i y) x := by
    apply tendsto_finsetSum
    intro i _
    have htr : Qg (fun y => ∑ k : Fin 2,
        fderiv ℝ G (u y) (V i y) (V k y) (V k y)) x := by
      apply tendsto_finsetSum
      intro k _
      exact ((kK8.clm_apply (hV i).continuousAt).clm_apply (hV k).continuousAt).clm_apply
        (hV k).continuousAt
    exact (htr.sub ((hQ.mul (hdl i).continuousAt).div aaY.continuous.continuousAt
      (hpos x hx).ne')).smul (hV i).continuousAt
  have aeS : Qg (fun y => ∑ i : Fin 2, Gamma (u y) (V i y) (V i y)) x := by
    exact tendsto_finsetSum _ (fun i _ =>
      (ahj.clm_apply (hV i).continuousAt).clm_apply (hV i).continuousAt)
  exact (aeS.neg.sub ((continuousAt_const.div hdc hd.ne').smul hsum)).continuousWithinAt
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter ContinuousLinearMap
open scoped Topology ContDiff ENNReal
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem nUg {X E F : Type*} [MeasurableSpace X]
    [Qi E] [Qi F] {μ : Measure X} [IsFiniteMeasure μ]
    {v : ℕ → X → E} {v0 : X → E} {w : ℕ → X → F} {w0 : X → F}
    (hv : ∀ j, MemLp (v j) 4 μ) (hv0 : MemLp v0 4 μ)
    (hw : ∀ j, MemLp (w j) 2 μ) (hw0 : MemLp w0 2 μ)
    (bOj : Tendsto (fun j => eLpNorm (v j - v0) 4 μ) atTop (𝓝 0))
    (fae : Tendsto (fun j => eLpNorm (w j - w0) 2 μ) atTop (𝓝 0))
    (A : X → E × F → ℝ)
    (hAc : ∀ᵐ x ∂μ, Qg (A x) (v0 x, w0 x))
    (hA : ∀ j, AEStronglyMeasurable (fun x => A x (v j x, w j x)) μ)
    (hA0 : AEStronglyMeasurable (fun x => A x (v0 x, w0 x)) μ)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ j, ∀ᵐ x ∂μ,
      ‖A x (v j x, w j x)‖ ≤ C * (1 + ‖v j x‖ ^ 4 + ‖w j x‖ ^ 2))
    (aYE : ∀ᵐ x ∂μ,
      ‖A x (v0 x, w0 x)‖ ≤ C * (1 + ‖v0 x‖ ^ 4 + ‖w0 x‖ ^ 2)) :
    (∀ j, Integrable (fun x => A x (v j x, w j x)) μ) ∧
    Integrable (fun x => A x (v0 x, w0 x)) μ ∧
    Tendsto (fun j => eLpNorm
      (fun x => A x (v j x, w j x) - A x (v0 x, w0 x)) 1 μ) atTop (𝓝 0) := by
  have kLH (j) : MemLp (fun x => ‖v j x‖ ^ 4) 1 μ := by
    simpa using (hv j).norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)
  have nUh (j) : MemLp (fun x => ‖w j x‖ ^ 2) 1 μ := by
    simpa using (hw j).norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
  have sMC : MemLp (fun x => ‖v0 x‖ ^ 4) 1 μ := by
    simpa using hv0.norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)
  have sMD : MemLp (fun x => ‖w0 x‖ ^ 2) 1 μ := by
    simpa using hw0.norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
  have sME : UnifIntegrable (fun j x => ‖v j x‖ ^ 4) 1 μ := by
    have sMF : UnifIntegrable v 4 μ :=
      unifIntegrable_of_tendsto_Lp (by norm_num) (by norm_num) hv hv0 bOj
    simpa using kLI (by norm_num : (0 : ℝ) < 4)
      (by simpa using sMF)
  have sMG : UnifIntegrable (fun j x => ‖w j x‖ ^ 2) 1 μ := by
    have sMH : UnifIntegrable w 2 μ :=
      unifIntegrable_of_tendsto_Lp (by norm_num) (by norm_num) hw hw0 fae
    simpa using kLI (by norm_num : (0 : ℝ) < 2)
      (by simpa using sMH)
  have hbase : UnifIntegrable (fun j x => 1 + ‖v j x‖ ^ 4 + ‖w j x‖ ^ 2) 1 μ :=
    ((unifIntegrable_const (by rfl) ENNReal.one_ne_top (memLp_const (1 : ℝ))).add
      sME (by rfl) (fun _ => aestronglyMeasurable_const) (fun j => (kLH j).1)).add
      sMG (by rfl) (fun j => aestronglyMeasurable_const.add (kLH j).1)
        (fun j => (nUh j).1)
  have hUI : UnifIntegrable (fun j x => A x (v j x, w j x)) 1 μ :=
    nUi hC hbase (fun j => by
      filter_upwards [hbound j] with x hx
      simpa only [Real.norm_of_nonneg (by positivity :
        0 ≤ 1 + ‖v j x‖ ^ 4 + ‖w j x‖ ^ 2)] using hx)
  have g83 : MemLp (fun x => A x (v0 x, w0 x)) 1 μ :=
    (((memLp_const (1 : ℝ)).add sMC).add sMD).const_mul C |>.of_le hA0 (by
      filter_upwards [aYE] with x hx
      simpa only [Pi.add_apply, Real.norm_of_nonneg (by positivity :
        0 ≤ C * (1 + ‖v0 x‖ ^ 4 + ‖w0 x‖ ^ 2))] using hx)
  refine ⟨fun j => ?_, memLp_one_iff_integrable.mp g83, ?_⟩
  · exact memLp_one_iff_integrable.mp
      ((((memLp_const (1 : ℝ)).add (kLH j)).add (nUh j)).const_mul C |>.of_le (hA j) (by
        filter_upwards [hbound j] with x hx
        simpa only [Pi.add_apply, Real.norm_of_nonneg (by positivity :
          0 ≤ C * (1 + ‖v j x‖ ^ 4 + ‖w j x‖ ^ 2))] using hx))
  · apply tendsto_of_subseq_tendsto
    intro ns hns
    have hvm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (fun j => (hv (ns j)).1) hv0.1 (bOj.comp hns)
    obtain ⟨ms, hms, cGt⟩ := hvm.exists_seq_tendsto_ae
    have hwm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (fun j => (hw (ns (ms j))).1) hw0.1 (fae.comp (hns.comp hms.tendsto_atTop))
    obtain ⟨ks, hks, eIq⟩ := hwm.exists_seq_tendsto_ae
    have hpoint : ∀ᵐ x ∂μ, Tendsto
        (fun j => A x (v (ns (ms (ks j))) x, w (ns (ms (ks j))) x))
        atTop (𝓝 (A x (v0 x, w0 x))) := by
      filter_upwards [cGt, eIq, hAc] with x hvx hwx hcx
      exact hcx.tendsto.comp ((hvx.comp hks.tendsto_atTop).prodMk_nhds hwx)
    have kLJ : UnifIntegrable (fun j x => A x (v (ns (ms (ks j))) x,
        w (ns (ms (ks j))) x)) 1 μ := by
      intro eps oQ
      obtain ⟨d, hd, hh⟩ := hUI oQ
      exact ⟨d, hd, fun j => hh (ns (ms (ks j)))⟩
    exact ⟨ms ∘ ks, tendsto_Lp_finite_of_tendsto_ae (by rfl) ENNReal.one_ne_top
      (fun j => hA (ns (ms (ks j)))) g83 kLJ hpoint⟩
private theorem nUj {μ : Measure Plane} {φ u : Plane → ℝ}
    {v : ℕ → Plane → ℝ} (hφ : MemLp φ ⊤ μ)
    (hu : MemLp u 1 μ) (hv : ∀ j, MemLp (v j) 1 μ)
    (hlim : Tendsto (fun j => eLpNorm (v j - u) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, v j x * φ x ∂μ) atTop (𝓝 (∫ x, u x * φ x ∂μ)) := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  have heq (a : Plane → ℝ) (ha : MemLp a 1 μ) :
      B.lpPairing μ ⊤ 1 (hφ.toLp φ) (ha.toLp a) = ∫ x, a x * φ x ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hφ.coeFn_toLp, ha.coeFn_toLp] with x hx hy
    simp [B, hx, hy, mul_comm]
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv u hu).mpr hlim
  have h := (B.lpPairing μ ⊤ 1 (hφ.toLp φ)).continuous.tendsto (hu.toLp u)
  simpa only [Function.comp_def, heq] using h.comp ht
theorem sMB {O : Set Plane} {i : Fin 2}
    {u p : Plane → ℝ} {v q : ℕ → Plane → ℝ}
    (hu : IntegrableOn u O) (hp : IntegrableOn p O)
    (hv : ∀ j, IntegrableOn (v j) O) (hq : ∀ j, IntegrableOn (q j) O)
    (hw : ∀ j, aaK i (q j) (v j) O)
    (bOj : Tendsto (fun j => eLpNorm (v j - u) 1 (volume.restrict O)) atTop (𝓝 0))
    (kLK : Tendsto (fun j => eLpNorm (q j - p) 1 (volume.restrict O)) atTop (𝓝 0)) :
    aaK i p u O := by
  intro φ hφ hc hs
  have bgL : MemLp φ ⊤ (volume.restrict O) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict O
  have eIr : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) ⊤
      (volume.restrict O) :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) _)).restrict O
  have hl := nUj eIr (memLp_one_iff_integrable.mpr hu)
    (fun j => memLp_one_iff_integrable.mpr (hv j)) bOj
  have hr := (nUj bgL (memLp_one_iff_integrable.mpr hp)
    (fun j => memLp_one_iff_integrable.mpr (hq j)) kLK).neg
  exact tendsto_nhds_unique hl (hr.congr (fun j => (hw j φ hφ hc hs).symm))
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qe S] [T2Space S]
  [Qo Plane S] [IsManifold (𝓡 2) ∞ S]
  (T : awe (M := S))
theorem kQP
    (p : T.decomposition.aoB) (i j : Fin (T.graphs p).count)
    (hij : i.succ = j.castSucc) (A : Set Plane)
    (sW : (chartAt Plane (T.chart p.1.1 : S)) ''
      ((T.bands p i).faces.carrier ∪ (T.bands p j).faces.carrier)
      =ᶠ[𝓝 (T.cYW p i.succ)] A) :
    (T.refined.mesh p.1.1).tobzA.support =ᶠ[𝓝 (T.cYW p i.succ)]
      (interior A)ᶜ := by
  have hc := T.s9v p i j hij
  have hi := dNF sW
  filter_upwards [hc, hi] with z hcz hiz
  change (T.refined.mesh p.1.1).tobzA.support z = ¬interior A z
  change (T.refined.mesh p.1.1).tobzA.support z = ¬interior _ z at hcz
  rwa [hiz] at hcz
omit [T2Space S] in
theorem hoT
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (right : Bool) {r : ℝ} (hr : r ≠ 0) :
    ∃ l ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region p.1.1, ∃ a : ℝ, a ≠ 0 ∧
        r • (T.bands p i).aVv right = a • l := by
  obtain ⟨l, hl, a, ha, he⟩ := T.hoX p i
    (if right then (T.bands p i).faces.agp else (T.bands p i).faces.agr)
  exact ⟨l, hl, r * a, mul_ne_zero hr ha, by
    change r • (T.bands p i).aEr _ = _
    rw [he, smul_smul]⟩
set_option maxHeartbeats 2000000 in
theorem s8z
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i j : Fin (T.graphs p).count) (hij : i.succ = j.castSucc)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 = (T.chains p).b0e i.succ T.length) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  let C := (chartAt Plane (T.chart p.1.1 : S)).symm
  let B := T.bands p
  let z := T.cYW p i.succ
  let L : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) C z
  let v := (B i).ajX (B i).faces.agp.castSucc - z
  let w := (B j).ajX (B j).faces.agr.succ - z
  let u := (T.chains p).direction i.succ
  let outward := g.agT (C z) (L v) (L u) + g.agT (C z) (L w) (L u)
  let core := ∑ t : (T.refined.mesh p.1.1).Triangle,
    afF g C (T.refinement.mesh (.inr (.inr ⟨p.1.1, t⟩))) (C z)
  have hqz : q.1 = C z := hq
  obtain ⟨c, α, β, hβ, hc0, hc1, hc2, he⟩ :=
    (T.chains p).s9w B i j hij
  have d4q : c 0 = z := by simpa only [z, cYW, C,
    OpenPartialHomeomorph.symm_symm] using hc0
  have hi : (B i).ajX (B i).faces.agp.succ = z := by
    have hlast : (B i).faces.agp.succ = Fin.last (B i).faces.interface.count := by
      apply Fin.ext
      dsimp [ajc.agp]
      have hn := (B i).faces.interface.count_pos
      omega
    rw [hlast]
    exact (T.n3W p i).symm
  have hj : (B j).ajX 0 = z := by
    rw [← T.s9x p j, ← hij]
  have hsign := (T.chains p).s9y B i j hij c α β hβ hc1 hc2 he
  dsimp only at hsign
  rw [hi, hj] at hsign
  have hv1 : 0 < (c.coord 1).linear v := hsign.1.1
  have hv2 : (c.coord 2).linear v = 0 := hsign.1.2
  have hw1 : (c.coord 1).linear w < 0 := hsign.2.1.1
  have hw2 : (c.coord 2 + α • c.coord 1).linear w = 0 := hsign.2.1.2
  have hu1 : (c.coord 1).linear u = 0 := hsign.2.2.1
  have hu2 : 0 < (c.coord 2).linear u := hsign.2.2.2
  have hC := contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := (T.chart p.1.1 : S))
  have hCi := contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := (T.chart p.1.1 : S))
  have hu : L u ≠ 0 := by
    intro h
    have hD : C.MDifferentiable (𝓡 2) (𝓡 2) :=
      ⟨hC.mdifferentiableOn (by simp), hCi.mdifferentiableOn (by simp)⟩
    have hz : u = 0 := hD.mfderiv_injective (T.kQQ p i)
      (h.trans (map_zero _).symm)
    rw [hz, map_zero] at hu2
    exact lt_irrefl _ hu2
  have sW := (T.chains p).s9z B i j hij c α β hβ hc0 hc1 hc2 he
  rw [d4q] at sW
  have hnorm : c.coord 2 + α • c.coord 1 = β⁻¹ • (B j).aVv false := by
    rw [he, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
  have lP : core = outward := by
    rcases lt_trichotomy α 0 with hα | hα | hα
    · obtain ⟨d, hd0, hd1, hd2⟩ := n3X c hα.ne (σ := -1) (by norm_num)
      have hd1' : d.coord 1 = -c.coord 2 := by simpa only [neg_one_smul] using hd1
      have hd2' : d.coord 2 = -(c.coord 2 + α • c.coord 1) := by simpa only [neg_one_smul] using hd2
      have cGw : d 0 = z := hd0.trans d4q
      have dyr : C.symm '' ((B i).faces.carrier ∪ (B j).faces.carrier)
          =ᶠ[𝓝 z] {x | 0 ≤ d.coord 1 x ∧ 0 ≤ d.coord 2 x} := by
        filter_upwards [sW] with x hx
        apply propext
        have hh := propext_iff.mp hx
        change (_ ↔ if 0 ≤ α then _ else _) at hh
        rw [if_neg (not_le.mpr hα)] at hh
        rw [hd1', hd2']
        change (_ ↔ 0 ≤ -c.coord 2 x ∧ 0 ≤ -(c.coord 2 x + α * c.coord 1 x))
        simpa only [neg_nonneg] using hh
      have hlocal := T.kQP p i j hij _ dyr
      change _ =ᶠ[𝓝 z] _ at hlocal
      rw [← cGw, fF3] at hlocal
      have hm : d 0 ∈ (T.refined.mesh p.1.1).tobzA.support := by
        apply (propext_iff.mp hlocal.eq_of_nhds).mpr
        change d.coord 1 (d 0) ≤ 0 ∨ d.coord 2 (d 0) ≤ 0
        simp
      have fbx := T.hoT p i true (r := -1) (by norm_num)
      have gpj := T.hoT p j false
        (r := -β⁻¹) (neg_ne_zero.mpr (inv_ne_zero hβ.ne'))
      have he1 : d.coord 1 = (-1 : ℝ) • (B i).aVv true := by
        rw [hd1', hc2, neg_one_smul]
      have he2 : d.coord 2 = (-β⁻¹) • (B j).aVv false := by
        rw [hd2', hnorm, neg_smul]
      have hcon := T.jll g p.1.1 d
        (he1 ▸ fbx) (he2 ▸ gpj) hm (by rwa [fF3])
      have hangle := s9A g (C z) L c d hα hd1' hd2'
        v w u hv1 hv2 hw1 hw2 hu1 hu2 hu
      have ha := congrArg (fun z : Plane => g.agT (C z)
        ((mfderiv (𝓡 2) (𝓡 2) C z) (d 1 - d 0))
        ((mfderiv (𝓡 2) (𝓡 2) C z) (d 2 - d 0))) cGw
      rw [ha] at hcon
      have hpoint := congrArg (fun x : S => ∑ t : (T.refined.mesh p.1.1).Triangle,
        afF g C (T.refinement.mesh (.inr (.inr ⟨p.1.1, t⟩))) x)
        (congrArg C cGw)
      rw [hpoint] at hcon
      exact hcon.trans hangle.symm
    · subst α
      have hw2' : (c.coord 2).linear w = 0 := by simpa only [zero_smul, add_zero] using hw2
      have hangle := s9B g (C z) L c v w u hv1 hv2 hw1 hw2'
      have dyr : C.symm '' ((B i).faces.carrier ∪ (B j).faces.carrier)
          =ᶠ[𝓝 z] {x | c.coord 2 x ≤ 0} := by
        simpa only [le_refl, ite_true, zero_mul, add_zero, or_self] using sW
      have hlocal := T.kQP p i j hij _ dyr
      have hsurj : Function.Surjective (c.coord 2) := by
        rw [hc2]
        exact (B i).gpb (B i).faces.agp
      rw [jlh _ hsurj] at hlocal
      have bbJ : (T.refined.mesh p.1.1).tobzA.support =ᶠ[𝓝 z]
          {x | 0 ≤ c.coord 2 x} := by
        filter_upwards [hlocal] with x hx
        exact propext ((propext_iff.mp hx).trans not_lt)
      have hz : c.coord 2 z = 0 := by rw [← d4q]; simp
      have hm : z ∈ (T.refined.mesh p.1.1).tobzA.support :=
        (propext_iff.mp bbJ.eq_of_nhds).mpr (by change 0 ≤ c.coord 2 z; rw [hz])
      have hcont := T.hoT p i true (r := 1) one_ne_zero
      simp only [one_smul] at hcont
      have hcon := T.goW g p.1.1 q hqz.symm hm
        (c.coord 2) hsurj (by rw [hc2]; exact hcont) hz bbJ
      rw [hqz] at hcon
      exact hcon.trans hangle.symm
    · obtain ⟨d, hd0, hd1, hd2⟩ := n3X c hα.ne' (σ := 1) one_ne_zero
      simp only [one_smul] at hd1 hd2
      have cGw : d 0 = z := hd0.trans d4q
      have dyr : C.symm '' ((B i).faces.carrier ∪ (B j).faces.carrier)
          =ᶠ[𝓝 z] {x | d.coord 1 x ≤ 0 ∨ d.coord 2 x ≤ 0} := by
        filter_upwards [sW] with x hx
        apply propext
        have hh := propext_iff.mp hx
        change (_ ↔ if 0 ≤ α then _ else _) at hh
        rw [if_pos hα.le] at hh
        rw [hd1, hd2]
        change (_ ↔ c.coord 2 x ≤ 0 ∨ c.coord 2 x + α * c.coord 1 x ≤ 0)
        exact hh
      have hlocal := T.kQP p i j hij _ dyr
      change _ =ᶠ[𝓝 z] _ at hlocal
      rw [← cGw, hoN] at hlocal
      have hm : d 0 ∈ (T.refined.mesh p.1.1).tobzA.support := by
        apply (propext_iff.mp hlocal.eq_of_nhds).mpr
        change 0 ≤ d.coord 1 (d 0) ∧ 0 ≤ d.coord 2 (d 0)
        simp
      have fbx := T.hoT p i true (r := 1) one_ne_zero
      have gpj := T.hoT p j false
        (r := β⁻¹) (inv_ne_zero hβ.ne')
      simp only [one_smul] at fbx
      have he2 : d.coord 2 = β⁻¹ • (B j).aVv false := hd2.trans hnorm
      have hcon := T.go9 g p.1.1 d
        (by rw [hd1, hc2]; exact fbx) (he2 ▸ gpj) hm hlocal
      have hangle := s9C g (C z) L c d hα hd1 hd2
        v w u hv1 hv2 hw1 hw2 hu1 hu2 hu
      have ha := congrArg (fun z : Plane => g.agT (C z)
        ((mfderiv (𝓡 2) (𝓡 2) C z) (d 1 - d 0))
        ((mfderiv (𝓡 2) (𝓡 2) C z) (d 2 - d 0))) cGw
      rw [ha] at hcon
      have hpoint := congrArg (fun x : S => ∑ t : (T.refined.mesh p.1.1).Triangle,
        afF g C (T.refinement.mesh (.inr (.inr ⟨p.1.1, t⟩))) x)
        (congrArg C cGw)
      rw [hpoint] at hcon
      exact hcon.trans hangle.symm
  have hp := (T.chains p).s9D B g hC hCi i j hij
    (fun a => (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).a9W)
    (fun a => (T.refinement.subdivision (.inr (.inl ⟨⟨p, j⟩, a⟩))).a9W)
  have aIG (k : Fin (T.graphs p).count) (a : Fin (B k).faces.interface.count × Bool) :
      T.refinement.mesh (.inr (.inl ⟨⟨p, k⟩, a⟩)) =
        (vE.single ((B k).faces.aa5 a) ((B k).faces.aa5 a).ind).ac7
          (T.refinement.subdivision (.inr (.inl ⟨⟨p, k⟩, a⟩))).a9W :=
    (T.refinement.subdivision (.inr (.inl ⟨⟨p, k⟩, a⟩))).bxF
  have oL := T.s9E g p i j hij
  dsimp only at oL hp
  rw [hqz, oL]
  change _ + core = _
  rw [lP]
  simp_rw [aIG]
  exact hp
end PoincareMT.Topology.Surface.awe
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qe S] [T2Space S]
  [Qo Plane S] [IsManifold (𝓡 2) ∞ S]
  (T : awe (M := S))
theorem n47
    (p : T.decomposition.vertices) (R : T.decomposition.regions) {q : S}
    (hq : ∃ s, q ∈ ((T.caps p).face s).carrier)
    (wD : ∀ s, q ∈ ((T.caps p).face s).carrier → T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      q ∉ (T.bands a.1 a.2).faces.carrier) :
    T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
      T.caps T.region R =ᶠ[𝓝 q] ⋃ s, ((T.caps p).face s).carrier := by
  have hc : ∀ᶠ z in 𝓝 q, ∀ a : T.decomposition.vertices × (Bool × Bool),
      q ∉ ((T.caps a.1).face a.2).carrier → z ∉ ((T.caps a.1).face a.2).carrier := by
    apply Filter.eventually_all.mpr
    intro a
    by_cases ha : q ∈ ((T.caps a.1).face a.2).carrier
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (h ha))
    · filter_upwards [((T.caps a.1).face a.2).aoL.isOpen_compl.mem_nhds ha]
        with z hz
      exact fun _ => hz
  have hb : ∀ᶠ z in 𝓝 q,
      ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
        z ∉ (T.bands a.1 a.2).faces.carrier := by
    apply Filter.eventually_all.mpr
    intro a
    exact (T.bands a.1 a.2).faces.aoL.isOpen_compl.mem_nhds (sW a)
  have hp (v : T.decomposition.vertices) (s : Bool × Bool)
      (hv : q ∈ ((T.caps v).face s).carrier) : v = p := by
    by_contra hne
    obtain ⟨j, hj⟩ := hq
    exact disjoint_left.mp (T.jlE v p hne s j) hv hj
  filter_upwards [hc, hb] with z hzc hzb
  apply propext
  constructor
  · rintro (hc | hb)
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hc
      have hqa : q ∈ ((T.caps a.1.1).face a.1.2).carrier :=
        by_contra (fun hn => hzc a.1 hn ha)
      have he := congrArg (fun v : T.decomposition.vertices =>
        ((T.caps v).face a.1.2).carrier) (hp a.1.1 a.1.2 hqa)
      exact mem_iUnion.mpr ⟨a.1.2, he ▸ ha⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hb
      exact False.elim (hzb a.1 ha)
  · intro h
    obtain ⟨s, hs⟩ := mem_iUnion.mp h
    have hqs : q ∈ ((T.caps p).face s).carrier :=
      by_contra (fun hn => hzc (p, s) hn hs)
    exact Or.inl (mem_iUnion.mpr ⟨⟨(p, s), wD s hqs⟩, hs⟩)
theorem jln
    (p : T.decomposition.vertices) (R : T.decomposition.regions) {q : S}
    (hq : ∃ s, q ∈ ((T.caps p).face s).carrier)
    (wD : ∀ s, q ∈ ((T.caps p).face s).carrier → T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      q ∉ (T.bands a.1 a.2).faces.carrier)
    (hR : q ∈ connectedComponentIn
      (acU T.decomposition.centers T.decomposition.radius)ᶜ R) :
    (⋃ s, ((T.caps p).face s).carrier) ∪
      ((chartAt Plane (T.chart R : S)).symm '' (T.refined.mesh R).tobzA.support) ∈ 𝓝 q := by
  let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace Plane S
  have hopen : IsOpen (connectedComponentIn
      (acU T.decomposition.centers T.decomposition.radius)ᶜ R) :=
    (d4p T.decomposition.centers T.decomposition.radius).isOpen_compl.connectedComponentIn
  filter_upwards [hopen.mem_nhds hR,
    T.n47 p R hq wD sW] with z hz hzc
  have hcover := T.refined.cover R ▸ subset_closure hz
  rcases hcover with h | h
  · exact Or.inl ((propext_iff.mp hzc).mp h)
  · exact Or.inr h
theorem jlo
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices) (R : T.decomposition.regions)
    {q : S} (hq : q ∈ interior ((⋃ s, ((T.caps p).face s).carrier) ∪
      (chartAt Plane (T.chart R : S)).symm '' (T.refined.mesh R).tobzA.support)) :
    avo g T.refinement.coordinates T.refinement.basis q =
      (∑ s : Bool × Bool, afF g ((T.caps p).coordinates s)
        (T.refinement.mesh (.inl (p, s))) q) +
      ∑ u : (T.refined.mesh R).Triangle,
        afF g (chartAt Plane (T.chart R : S)).symm
          (T.refinement.mesh (.inr (.inr ⟨R, u⟩))) q := by
  rw [T.cYO]
  apply fFN g T.refinement.mesh T.a7z
    T.refinement.face (T.refinement.dyk T.dyl) T.refinement.aCZ
    T.refinement.bmb
    (fun s : Bool × Bool => (.inl (p, s) : T.Parent))
    (fun u : (T.refined.mesh R).Triangle => (.inr (.inr ⟨R, u⟩) : T.Parent))
  · intro a b h
    simpa using h
  · intro a b h
    simpa using h
  · intro a b h
    cases h
  · rwa [T.n4l p, T.go8 R]
theorem n38
    (p : T.decomposition.vertices) (R : T.decomposition.regions) {z : Plane}
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (hq : ∃ s, (chartAt Plane (T.chart R : S)).symm z ∈ ((T.caps p).face s).carrier)
    (wD : ∀ s, (chartAt Plane (T.chart R : S)).symm z ∈
      ((T.caps p).face s).carrier → T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (chartAt Plane (T.chart R : S)).symm z ∉ (T.bands a.1 a.2).faces.carrier) :
    (T.refined.mesh R).tobzA.support =ᶠ[𝓝 z]
      (interior ((chartAt Plane (T.chart R : S)).symm ⁻¹'
        (⋃ s, ((T.caps p).face s).carrier)))ᶜ := by
  have hc := (T.n47 p R hq wD sW).comp_tendsto
    ((chartAt Plane (T.chart R : S)).symm.continuousAt (T.refined.source R hz))
  change (chartAt Plane (T.chart R : S)).symm ⁻¹'
      T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands T.caps T.region R
    =ᶠ[𝓝 z] (chartAt Plane (T.chart R : S)).symm ⁻¹'
      (⋃ s, ((T.caps p).face s).carrier) at hc
  have hi := dNF hc
  have hk := T.s8U R z hz
  filter_upwards [hk, hi] with w hkw hiw
  apply propext
  have h := propext_iff.mp hkw
  change _ ↔ ¬ interior _ w at h ⊢
  rwa [hiw] at h
theorem n48
    (p : T.decomposition.vertices) (R : T.decomposition.regions) {z : Plane}
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (hq : ∃ s, (chartAt Plane (T.chart R : S)).symm z ∈ ((T.caps p).face s).carrier)
    (wD : ∀ s, (chartAt Plane (T.chart R : S)).symm z ∈
      ((T.caps p).face s).carrier → T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (chartAt Plane (T.chart R : S)).symm z ∉ (T.bands a.1 a.2).faces.carrier) :
    frontier (T.refined.mesh R).tobzA.support =ᶠ[𝓝 z]
      frontier ((chartAt Plane (T.chart R : S)).symm ⁻¹'
        (⋃ s, ((T.caps p).face s).carrier)) := by
  exact (n41
    (T.n38 p R hz hq wD sW)).trans
      (tbn
        (chartAt Plane (T.chart R : S)).symm _
        (isClosed_iUnion_of_finite (fun s => ((T.caps p).face s).aoL))
        ((T.caps p).n37) (T.refined.source R hz))
theorem n2D
    (p : T.decomposition.vertices) (R : T.decomposition.regions) (i : Bool) {z : Plane}
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (hq : (chartAt Plane (T.chart R : S)).symm z = (T.caps p).akN i)
    (wD : ∀ s, (T.caps p).akN i ∈ ((T.caps p).face s).carrier →
      T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (T.caps p).akN i ∉ (T.bands a.1 a.2).faces.carrier) :
    frontier (T.refined.mesh R).tobzA.support =ᶠ[𝓝 z]
      ⋃ j : Bool, (fun t : ℝ => z + t •
        (chartAt Plane (T.chart R : S) ((T.caps p).akO j) - z)) '' Ici (0 : ℝ) := by
  have hcap := ((T.caps p).cPc i (i, true)).mpr rfl
  have hc := T.n48 p R hz
    ⟨(i, true), hq.symm ▸ hcap⟩
    (fun s hs => wD s (hq ▸ hs)) (fun a => hq.symm ▸ sW a)
  have lC (j : Bool) :
      (T.chart (T.region p (i, j)) : S) = (T.chart R : S) := by
    rw [wD (i, j) (((T.caps p).cPc i (i, j)).mpr rfl)]
  have hr := (T.caps p).tbq i
    (T.chart R : S) lC
  have hp : chartAt Plane (T.chart R : S) ((T.caps p).akN i) = z := by
    rw [← hq, (chartAt Plane (T.chart R : S)).right_inv (T.refined.source R hz)]
  exact hc.trans (by simpa only [hp] using hr)
theorem n2E
    (p : T.decomposition.vertices) (R : T.decomposition.regions) (i : Bool) {z : Plane}
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (hq : (chartAt Plane (T.chart R : S)).symm z = (T.caps p).akO i)
    (wD : ∀ s, (T.caps p).akO i ∈ ((T.caps p).face s).carrier →
      T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (T.caps p).akO i ∉ (T.bands a.1 a.2).faces.carrier) :
    frontier (T.refined.mesh R).tobzA.support =ᶠ[𝓝 z]
      ⋃ j : Bool, (fun t : ℝ => z + t •
        (chartAt Plane (T.chart R : S) ((T.caps p).akN j) - z)) '' Ici (0 : ℝ) := by
  have hcap := ((T.caps p).cPd i (true, i)).mpr rfl
  have hc := T.n48 p R hz
    ⟨(true, i), hq.symm ▸ hcap⟩
    (fun s hs => wD s (hq ▸ hs)) (fun a => hq.symm ▸ sW a)
  have lC (j : Bool) :
      (T.chart (T.region p (j, i)) : S) = (T.chart R : S) := by
    rw [wD (j, i) (((T.caps p).cPd i (j, i)).mpr rfl)]
  have hr := (T.caps p).tbr i
    (T.chart R : S) lC
  have hp : chartAt Plane (T.chart R : S) ((T.caps p).akO i) = z := by
    rw [← hq, (chartAt Plane (T.chart R : S)).right_inv (T.refined.source R hz)]
  exact hc.trans (by simpa only [hp] using hr)
end PoincareMT.Topology.Surface.awe
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "IP" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private theorem qxL {ι : Type*} [Finite ι]
    (ε : ι → Real) (hε : ∀ i, 0 < ε i) : ∃ r : Real, 0 < r ∧ ∀ i, r < ε i := by
  have iJ : ∀ᶠ r in 𝓝 (0 : Real), ∀ i, r < ε i :=
    eventually_all.mpr (fun i => gt_mem_nhds (hε i))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp iJ
  refine ⟨r / 2, half_pos hr, hsub ?_⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
  linarith
theorem qxG
    {ι : Type*} [Finite ι] {v : E3} (hv : ‖v‖ = 1) {s t : S2 → E3}
    (hs : Topology.IsEmbedding s)
    (ht : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ t)
    (d : ι → Qa E2 S2)
    (A B : ι → Qa (S1 × Real) S2)
    (hB : ∀ i, Qd IP (𝓡 2) ∞ (B i) (B i).source)
    (hBi : ∀ i, Qd (𝓡 2) IP ∞ (B i).symm (B i).target)
    (b : Real) (ε : ι → Real) (hε : ∀ i, 0 < ε i) {R : Real} (hR : 0 < R)
    (hAs : ∀ i, univ ×ˢ Icc (b - ε i) (b + ε i) ⊆ (A i).source)
    (hBs : ∀ i, univ ×ˢ Icc (b - ε i) (b + ε i) ⊆ (B i).source)
    (hAh : ∀ i q z, z ∈ Icc (b - ε i) (b + ε i) → inner Real v (s (A i (q, z))) = z)
    (hBh : ∀ i q z, z ∈ Icc (b - ε i) (b + ε i) → inner Real v (t (B i (q, z))) = z)
    (fq : ∀ i, range (fun q : S1 => B i (q, b)) = d i '' sphere (0 : E2) 1)
    (lU : ∀ i q z, z ∈ Ioo (b - ε i) b → B i (q, z) ∈ d i '' ball (0 : E2) 1)
    (hinj : Injective (fun z : ι × S1 => B z.1 (z.2, b)))
    (lW : ∀ i, range (fun q : S1 => s (A i (q, b))) =
      range (fun q : S1 => t (B i (q, b))))
    (U : ι → Set E3) (hU : ∀ i, IsOpen (U i))
    (efb : ∀ i, range (fun q : S1 => s (A i (q, b))) ⊆ U i)
    (acP : ∀ i, range s ∩ U i = range t ∩ U i) :
    ∃ r δ : Real, 0 < r ∧ r < R ∧ 0 < δ ∧ δ < r ∧ (∀ i, r < ε i) ∧
      ∃ Q : Qb (𝓡 3) (𝓡 3) E3 E3 ∞,
      ∃ C : ι → Qa (S1 × Real) S2,
        (∀ x, inner Real v (Q x) = inner Real v x) ∧
        (∃ K : Set E3, Qj K ∧ K ⊆ {x | |inner Real v x - b| ≤ R} ∧
          ∀ x ∉ K, Q x = x) ∧
        EqOn Q id {x | inner Real v x = b} ∧
        (∀ i, (C i).source = univ ×ˢ Ioo (-r) r) ∧
        (∀ i q z, C i (q, z) = B i (q, b + z)) ∧
        (∀ i q z, z ∈ Ioo (-r) r →
          Q (t (C i (q, z))) = (b + z) • v +
            ((Hemisphere.Plane v).orthogonalProjectionOnto (t (B i (q, b))) : E3)) ∧
        (∀ i, range (fun q : S1 => C i (q, 0)) = d i '' sphere (0 : E2) 1) ∧
        (∀ i q z, z ∈ Ioo (-r) 0 → C i (q, z) ∈ d i '' ball (0 : E2) 1) ∧
        ∀ i z, z ∈ Icc (b - δ) (b + δ) →
          range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
            (Q (s (A i (q, z))))) =
          range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
            (s (A i (q, b)))) := by
  classical
  choose η hη hηε c9q using fun i => zO7
    hs ht.isEmbedding (A i) (B i) (inner Real v) (hε i) (hAs i) (hBs i)
      (hAh i) (hBh i) (lW i) (hU i) (efb i) (acP i)
  obtain ⟨r₀, hr₀, lIR, Q, a4m, hsupport, agO, aR1⟩ :=
    Saddle.af4.zNB hv ht B hB hBi b
      (fun i => ⟨ε i, hε i, hBs i, hBh i⟩) hinj hR
  obtain ⟨ε₀, hε₀, zO8⟩ := qxL ε hε
  obtain ⟨η₀, hη₀, zO9⟩ := qxL η hη
  let r := min r₀ ε₀
  let δ := min η₀ r / 2
  have hr : 0 < r := lt_min hr₀ hε₀
  have hrr : r ≤ r₀ := min_le_left _ _
  have hre (i : ι) : r < ε i := (min_le_right _ _).trans_lt (zO8 i)
  have hδ : 0 < δ := half_pos (lt_min hη₀ hr)
  have hδr : δ < r := by dsimp [δ]; linarith [min_le_right η₀ r]
  have hδη (i : ι) : δ < η i := by
    have hle := min_le_left η₀ r
    have hi := zO9 i
    dsimp [δ]
    linarith
  let J : (S1 × Real) ≃ₜ (S1 × Real) :=
    (Homeomorph.refl S1).prodCongr (Homeomorph.addRight b)
  let T (i : ι) := J.toOpenPartialHomeomorph.trans (B i)
  let C (i : ι) := (T i).restrOpen (univ ×ˢ Ioo (-r) r) (isOpen_univ.prod isOpen_Ioo)
  have hC (i : ι) (q : S1) (z : Real) : C i (q, z) = B i (q, b + z) := by
    change B i (q, z + b) = _
    rw [add_comm z b]
  have hCs (i : ι) : (C i).source = univ ×ˢ Ioo (-r) r := by
    apply inter_eq_right.mpr
    rintro ⟨q, z⟩ ⟨_, hz⟩
    refine ⟨mem_univ _, ?_⟩
    change (q, z + b) ∈ (B i).source
    exact hBs i ⟨mem_univ _, by linarith [hz.1, hre i], by linarith [hz.2, hre i]⟩
  have aAA (i : ι) (q : S1) (z : Real) (hz : z ∈ Ioo (-r) r) :
      Q (t (C i (q, z))) = (b + z) • v +
        ((Hemisphere.Plane v).orthogonalProjectionOnto (t (B i (q, b))) : E3) := by
    rw [hC, aR1 i z ⟨by linarith [hz.1], by linarith [hz.2]⟩ q]
    have hh := (aDg hv).apply_symm_apply (t (B i (q, b)))
    change inner Real v (t (B i (q, b))) • v +
      ((Hemisphere.Plane v).orthogonalProjectionOnto (t (B i (q, b))) : E3) = _ at hh
    rw [hBh i q b ⟨by linarith [hε i], by linarith [hε i]⟩] at hh
    nth_rw 1 [← hh]
    rw [add_smul]
    abel
  refine ⟨r, δ, hr, hrr.trans_lt lIR, hδ, hδr, hre, Q, C,
    a4m, hsupport, agO, hCs, hC, aAA, ?_, ?_, ?_⟩
  · intro i
    simpa only [hC, add_zero] using fq i
  · intro i q z hz
    rw [hC]
    exact lU i q (b + z) ⟨by linarith [hz.1, hre i], by linarith [hz.2]⟩
  · intro i z hz
    have hzη : z ∈ Icc (b - η i) (b + η i) :=
      ⟨by linarith [hz.1, hδη i], by linarith [hz.2, hδη i]⟩
    have hzr : z - b ∈ Ioo (-r) r := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hpoint (q : S1) : Q (t (B i (q, z))) = z • v +
        ((Hemisphere.Plane v).orthogonalProjectionOnto (t (B i (q, b))) : E3) := by
      have hh := aAA i q (z - b) hzr
      rw [hC] at hh
      simpa only [add_sub_cancel] using hh
    have aAx (q : S1) : (Hemisphere.Plane v).orthogonalProjectionOnto
        (Q (t (B i (q, z)))) =
        (Hemisphere.Plane v).orthogonalProjectionOnto (t (B i (q, b))) := by
      rw [hpoint]
      exact congrArg Prod.snd ((aDg hv).symm_apply_apply
        (z, (Hemisphere.Plane v).orthogonalProjectionOnto (t (B i (q, b)))))
    calc
      _ = (fun x => (Hemisphere.Plane v).orthogonalProjectionOnto (Q x)) ''
          range (fun q : S1 => s (A i (q, z))) := range_comp _ _
      _ = (fun x => (Hemisphere.Plane v).orthogonalProjectionOnto (Q x)) ''
          range (fun q : S1 => t (B i (q, z))) := by rw [c9q i z hzη]
      _ = range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
          (t (B i (q, b)))) := by
        rw [← range_comp]
        exact congrArg Set.range (funext aAx)
      _ = _ := by
        have hh := congrArg
          (fun S : Set E3 => (Hemisphere.Plane v).orthogonalProjectionOnto '' S) (lW i)
        rw [← range_comp, ← range_comp] at hh
        exact hh.symm
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Wall.Arc.Separation.Orientation
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "IA" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private def muO : Real ≃ₘ[Real] Real where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  contMDiff_toFun := contMDiff_id.neg
  contMDiff_invFun := contMDiff_id.neg
private def muP : Qb IA IA (S1 × Real) (S1 × Real) ∞ :=
  (Diffeomorph.refl (𝓡 1) S1 (n := ∞)).prodCongr muO
def fra (T : Qa (S1 × Real) S2) :
    Qa (S1 × Real) S2 :=
  muP.toHomeomorph.toOpenPartialHomeomorph.trans T
@[simp] theorem mrR (T : OpenPartialHomeomorph (S1 × Real) S2)
    (q : S1) (t : Real) : fra T (q,t) = T (q,-t) := rfl
@[simp] theorem afvv (T : OpenPartialHomeomorph (S1 × Real) S2) :
    (fra T).target = T.target := by
  change T.target ∩ T.symm ⁻¹' (univ : Set (S1 × Real)) = T.target
  simp
theorem zDV (T : Qa (S1 × Real) S2)
    {a b : Real} (hT : T.source = univ ×ˢ Ioo a b) :
    (fra T).source = univ ×ˢ Ioo (-b) (-a) := by
  ext z
  change (z ∈ univ ∧ (z.1,-z.2) ∈ T.source) ↔ _
  rw [hT]
  simp only [mem_univ, mem_prod, mem_Ioo, true_and]
  constructor <;> intro hz <;> constructor <;> linarith [hz.1,hz.2]
theorem zDW (T : Qa (S1 × Real) S2)
    (hT : Qd IA (𝓡 2) ∞ T T.source) :
    Qd IA (𝓡 2) ∞ (fra T) (fra T).source :=
  hT.comp muP.contMDiff.contMDiffOn inter_subset_right
theorem zDX (T : Qa (S1 × Real) S2)
    (hTi : Qd (𝓡 2) IA ∞ T.symm T.target) :
    Qd (𝓡 2) IA ∞ (fra T).symm (fra T).target :=
  muP.symm.contMDiff.comp_contMDiffOn (hTi.mono inter_subset_left)
end Poincare.Manifold.kG.Saddle.Wall.Arc.Separation.Orientation
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.Wall.Smoothing.Exterior.af4
open adw
open Poincare.Geometry.Euclidean
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "IP" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem zMD
    {v : E3} {g : S2 → E3} {P : Set Real}
    {D : adw v g P} {C : Set S2} {h : S2 → Real} {a b : Real}
    (A : aUX D C h a b)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (haD : a ≤ D.center) {c : Real} (hDc : D.center < c) (hcb : c < b)
    (acP : ∀ p ∈ D.chart '' sphere (0 : E2) 1,
      h =ᶠ[𝓝 p] (fun q => inner Real v (g q))) :
    ∃ δ η : Real, 0 < δ ∧ 0 < η ∧ η < 1 ∧
      ∃ T : Qa (S1 × Real) S2,
        T.source = univ ×ˢ Ioo (D.center - δ) (c + δ) ∧
        Qd IP (𝓡 2) ∞ T T.source ∧
        Qd (𝓡 2) IP ∞ T.symm T.target ∧
        (∀ z, T z = A.chart z) ∧
        (∀ q t, t ∈ Ioo (D.center - δ) (c + δ) →
          inner Real v (g (T (q, t))) = t) ∧
        D.center + D.scale * η ∈ Ioo (D.center - δ) (c + δ) ∧
        (∀ θ ∈ Icc (0 : Real) η,
          range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
            (g (T (q, D.center + D.scale * θ)))) =
              D.aBK '' sphere (0 : Hemisphere.Plane v) 1) ∧
        ∃ F : Qb (𝓡 3) (𝓡 3) E3 E3 ∞,
          (∀ y : E3, (inner Real v y - D.center) / D.scale ≤
              (1 + η) / 2 → F y = y) ∧
          (∀ y : E3, D.center + D.scale * η ≤ inner Real v y →
            (fun z => F z) =ᶠ[𝓝 y] id) ∧
          (∀ y : E3, (Hemisphere.Plane v).orthogonalProjectionOnto (F y) =
            (Hemisphere.Plane v).orthogonalProjectionOnto y) ∧
          F '' (g '' A.bGK c) =
            (agE D.avY
              (D.center + D.scale * η) D.scale D.aIq D.aBK ''
                ah3 v) ∪
              g '' (T '' (univ ×ˢ Icc (D.center + D.scale * η) c)) ∧
          (∀ y ∈ g '' (T '' (univ ×ˢ
              Icc (D.center + D.scale * η) c)), F y = y) := by
  obtain ⟨δ, η, hδ, hη, hη1, T, hTs, hT, hTi, hTA, ju,
      j8, hdecomp, a8Y⟩ :=
    zME A hg haD hDc hcb acP
  obtain ⟨φ, _, _, _, F, _, r8, hfix, _, himage⟩ :=
    j7H D.avY D.center D.scale
      D.aIq D.aBK hη hη1
  have j7F : ∀ y ∈ g '' (T '' (univ ×ˢ
      Icc (D.center + D.scale * η) c)), F y = y := by
    intro y hy
    rcases hy with ⟨z, ⟨⟨q, t⟩, ht, rfl⟩, rfl⟩
    apply hfix
    have jg : D.scale < 0 := A.b7p
    have zMF : t ∈ Ioo (D.center - δ) (c + δ) := by
      constructor
      · exact lt_of_lt_of_le j8.1 ht.2.1
      · linarith [ht.2.2, hδ]
    rw [ju q t zMF]
    exact (div_le_iff_of_neg jg).2 (by
      have jh : η ≤ (1 + η) / 2 := by linarith [hη1]
      nlinarith [ht.2.1, jh])
  refine ⟨δ, η, hδ, hη, hη1, T, hTs, hT, hTi, hTA, ju, j8,
    a8Y, F, hfix, ?_, r8, ?_, j7F⟩
  · intro y hy
    have hH : Qh (fun z : E3 =>
        (inner Real v z - D.center) / D.scale) :=
      ((innerSL Real v).continuous.sub continuous_const).div_const D.scale
    have hlt : (inner Real v y - D.center) / D.scale < (1 + η) / 2 := by
      have hle : (inner Real v y - D.center) / D.scale ≤ η :=
        (div_le_iff_of_neg A.b7p).2 (by linarith)
      linarith
    filter_upwards [hH.continuousAt.eventually (gt_mem_nhds hlt)] with z hz
    exact hfix z hz.le
  · have bTE : F '' D.dfk η =
        agE D.avY (D.center + D.scale * η) D.scale
          D.aIq D.aBK '' ah3 v := by
      simpa only [dfk, D.range_eq, ah3] using himage
    rw [hdecomp, image_union, bTE,
      image_congr j7F, image_id']
end Poincare.Manifold.kG.Saddle.Wall.Smoothing.Exterior.af4
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ama
open ahp
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
local notation "IR2" => 𝓘(Real, Real × Real)
theorem qpY
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    {ε : Real} (hε : 0 < ε) :
    let h := fun q => inner Real (M.v : E3) (g q)
    ∃ (r w η : Real) (a b : Fin 2 → Real)
        (F : Fin 2 → OpenPartialHomeomorph (Real × Real) S2),
      0 < r ∧ r < ε ∧ agC r ⊆ e.source ∧
      0 < w ∧ 0 < η ∧ η < w ∧ η < ε ∧ (∀ i, a i < b i) ∧
      (∀ i, (F i).source = Ioo (a i - w) (b i + w) ×ˢ Ioo (-w) w) ∧
      (∀ i, ContMDiffOn IR2 (𝓡 2) ∞ (F i) (F i).source) ∧
      (∀ i, ContMDiffOn (𝓡 2) IR2 ∞ (F i).symm (F i).target) ∧
      (∀ i z, z ∈ (F i).source → h (F i z) = h p + z.2) ∧
      Pairwise (fun i j => Disjoint (F i).target (F j).target) ∧
      h ⁻¹' Icc (h p - η) (h p + η) ⊆ interior P.core ∧
      h ⁻¹' Icc (h p - η) (h p + η) ⊆ e '' aiU r ∪
        ⋃ i, F i '' (Icc (a i) (b i) ×ˢ Icc (-η) η) ∧
      (∃ a₀ b₀ : Fin 2 → Real,
        (∀ i, a i < a₀ i ∧ a₀ i < b₀ i ∧ b₀ i < b i) ∧
        (⋃ i, F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
          (h ⁻¹' {h p}) \ e '' aiU r ∧
        ∀ i, range (fun j : Fin 2 × Fin 2 => e (contact r j)) ∩
            (F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
          {F i (a₀ i, 0), F i (b₀ i, 0)}) ∧
      ((∀ i j : Fin 2 × Fin 2,
        e (contact r i) ∈ connectedComponentIn ((h ⁻¹' {h p}) \ e '' aiU r)
          (e (contact r j)) ↔ i.1 = j.1) ∨
       (∀ i j : Fin 2 × Fin 2,
        e (contact r i) ∈ connectedComponentIn ((h ⁻¹' {h p}) \ e '' aiU r)
          (e (contact r j)) ↔ i.2 = j.2)) ∧
      ∃ (K V : Set E3) (D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞),
        IsCompact K ∧ K ⊆ {x | |inner Real (M.v : E3) x - h p| ≤ ε} ∧
        IsOpen V ∧ g p ∈ V ∧ EqOn D id V ∧
        (∀ x ∉ K, D x = x) ∧
        (∀ x, inner Real (M.v : E3) (D x) = inner Real (M.v : E3) x) ∧
        (∀ x, inner Real (M.v : E3) x = h p → D x = x) ∧
        ∀ i t, t ∈ Icc (-η) η → ∀ s ∈ Icc (a i) (b i),
          D (g (F i (s, t))) = g (F i (s, 0)) + t • (M.v : E3) := by
  dsimp only
  let h := fun q => inner Real (M.v : E3) (g q)
  have bDG := M.tree.bhS hg
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h :=
    (innerSL Real (M.v : E3)).contMDiff.comp bDG.contMDiff
  obtain ⟨r, w, η₀, a, b, F, U, hr, hrε, hrs, hw, _, _, _, hab,
      hFs, hF, hFi, ju, hcover, hdisjoint, hU, eAo, hFU, _, _, rP, hpair⟩ :=
    M.zXa hg P hP adJ hp hc e he0 hep he hei zF hε
  let d := w / 4
  have hd : 0 < d := by dsimp [d]; linarith
  let a' : Fin 2 → Real := fun i => a i - d
  let b' : Fin 2 → Real := fun i => b i + d
  let B : Fin 2 → Set (Real × Real) :=
    fun i => Ioo (a' i - d) (b' i + d) ×ˢ Ioo (-d) d
  have hBopen (i : Fin 2) : IsOpen (B i) := isOpen_Ioo.prod isOpen_Ioo
  have hBF (i : Fin 2) : B i ⊆ (F i).source := by
    intro z hz
    rw [hFs i]
    dsimp [B, a', b', d] at hz ⊢
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  let G (i : Fin 2) := (F i).restrOpen (B i) (hBopen i)
  have hGs (i : Fin 2) : (G i).source = B i := by
    rw [(F i).restrOpen_source]
    exact inter_eq_right.mpr (hBF i)
  have hG (i : Fin 2) : ContMDiffOn IR2 (𝓡 2) ∞ (G i) (G i).source :=
    (hF i).mono inter_subset_left
  have hGi (i : Fin 2) : ContMDiffOn (𝓡 2) IR2 ∞ (G i).symm (G i).target :=
    (hFi i).mono inter_subset_left
  have bgb (i : Fin 2) (z : Real × Real) (hz : z ∈ (G i).source) :
      h (G i z) = h p + z.2 := ju i z hz.1
  have hGU (i : Fin 2) (q : S2) (hq : q ∈ (G i).target) :
      (Real ∙ (M.v : E3))ᗮ.orthogonalProjectionOnto (g q) ∈ U i := hFU i q hq.1
  have mxj : Pairwise (fun i j => Disjoint (G i).target (G j).target) :=
    fun i j hij => (hdisjoint hij).mono inter_subset_left inter_subset_left
  have aQ4 : ∀ i, (G i : (Real × Real) → S2) = F i := fun _ => rfl
  have eAH : (⋃ i, G i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real))) =
      (h ⁻¹' {h p}) \ e '' aiU r := by
    simpa only [aQ4] using hcover
  have efn : ∀ i, range (fun j : Fin 2 × Fin 2 => e (contact r j)) ∩
      (G i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real))) =
      {G i (a i, 0), G i (b i, 0)} := by
    simpa only [aQ4] using rP
  let C (i : Fin 2) : Set (Real × Real) := Ioo (a' i) (b' i) ×ˢ Ioo (-d) d
  have hCG (i : Fin 2) : C i ⊆ (G i).source := by
    intro z hz
    rw [hGs i]
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  let O := (e '' aiU r ∪ ⋃ i, G i '' C i) ∩ interior P.core
  have hO : IsOpen O := ((e.isOpen_image_of_subset_source (drY r)
    ((bJP r).trans hrs)).union
      (isOpen_iUnion fun i => (G i).isOpen_image_of_subset_source
        (isOpen_Ioo.prod isOpen_Ioo) (hCG i))).inter isOpen_interior
  have eAI : h ⁻¹' {h p} ⊆ O := by
    intro q hq
    refine ⟨?_, M.j8M hg P hP adJ hp hc hq⟩
    by_cases dWj : q ∈ e '' aiU r
    · exact Or.inl dWj
    · right
      obtain ⟨i, ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩⟩ := mem_iUnion.mp
        (hcover.superset ⟨hq, dWj⟩)
      have ht0 : t = 0 := ht
      subst t
      apply mem_iUnion_of_mem i
      refine ⟨(s, 0), ?_, rfl⟩
      exact ⟨⟨by dsimp [a']; linarith [hs.1],
        by dsimp [b']; linarith [hs.2]⟩, ⟨by linarith, hd⟩⟩
  obtain ⟨δ, hδ, sW⟩ :=
    Poincare.Topology.f2Q hh.continuous hO eAI
  let η := min δ (min d ε) / 2
  have hη : 0 < η := half_pos (lt_min hδ (lt_min hd hε))
  have hηδ : η ≤ δ := (half_le_self (le_min hδ.le (le_min hd.le hε.le))).trans
    (min_le_left _ _)
  have hηd : η < d := (half_lt_self (lt_min hδ (lt_min hd hε))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hηε : η < ε := (half_lt_self (lt_min hδ (lt_min hd hε))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have cQ : h ⁻¹' Icc (h p - η) (h p + η) ⊆ O := by
    intro q hq
    apply sW
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  obtain ⟨K, hK, fPh, D, hDh, zXb, aUU, hflat, V, hV, hpV, hDV⟩ :=
    zMg bDG
      (mem_sphere_zero_iff_norm.mp M.v.property) p a' b' G hd hη hηd (lt_min hηd hηε)
      hGs hG hGi bgb U (fun i => (hU i).1) eAo
      (fun i => (hU i).2) hGU
  refine ⟨r, d, η, a', b', G, hr, hrε, hrs, hd, hη, hηd, hηε,
    (fun i => by dsimp [a', b']; linarith [hab i]), hGs, hG, hGi, bgb,
    mxj, (fun q hq => (cQ hq).2), ?_,
    ⟨a, b, (fun i => ⟨by dsimp [a']; linarith, hab i,
      by dsimp [b']; linarith⟩), eAH, efn⟩, hpair,
    K, V, D, hK, (fun x hx => (fPh hx).1.trans (min_le_right _ _)),
    hV, hpV, hDV, aUU, hDh, zXb, hflat⟩
  intro q hq
  rcases (cQ hq).1 with amm | bpj
  · exact Or.inl amm
  · right
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp bpj
    refine mem_iUnion_of_mem i ⟨z, ⟨Ioo_subset_Icc_self hz.1, ?_⟩, rfl⟩
    have f4d := bgb i z (hCG i hz)
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
end Poincare.Manifold.kG.ama
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem zwL
    {X Y : Type*} [Qe X] [CompactSpace X]
    [Qe Y] [T2Space Y]
    {f g : X → Y} (hf : Qh f) (hg : Qh g)
    (hfi : Injective f) (hgi : Injective g)
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hmatch : f '' A = g '' B) :
    ∃ U : Set Y, IsOpen U ∧ f '' A ⊆ U ∧ range f ∩ U = range g ∩ U := by
  let U := (f '' Aᶜ ∪ g '' Bᶜ)ᶜ
  have hU : IsOpen U :=
    ((hA.isClosed_compl.isCompact.image hf).isClosed.union
      (hB.isClosed_compl.isCompact.image hg).isClosed).isOpen_compl
  refine ⟨U, hU, ?_, ?_⟩
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨b, hb, hba⟩ := hmatch ▸ (show f a ∈ f '' A from ⟨a, ha, rfl⟩)
    rintro (⟨a', ha', haa⟩ | ⟨b', hb', hbb⟩)
    · exact ha' (hfi haa ▸ ha)
    · exact hb' (hgi (hbb.trans hba.symm) ▸ hb)
  · ext y
    constructor
    · rintro ⟨⟨a, rfl⟩, hy⟩
      have ha : a ∈ A := by
        by_contra ha
        exact hy (Or.inl ⟨a, ha, rfl⟩)
      have hm : f a ∈ g '' B := hmatch ▸ (show f a ∈ f '' A from ⟨a, ha, rfl⟩)
      exact ⟨image_subset_range _ _ hm, hy⟩
    · rintro ⟨⟨b, rfl⟩, hy⟩
      have hb : b ∈ B := by
        by_contra hb
        exact hy (Or.inr ⟨b, hb, rfl⟩)
      have hm : g b ∈ f '' A := hmatch.symm ▸ (show g b ∈ g '' B from ⟨b, hb, rfl⟩)
      exact ⟨image_subset_range _ _ hm, hy⟩
theorem mpC
    {f : S2 → E3} (hf : Qh f) (hfi : Injective f)
    {e d : Qa E2 S2}
    (F D : Qb (𝓡 3) (𝓡 3) E3 E3 ∞)
    {s ρ r : Real} (hs : 0 < s) (hr : 0 ≤ r)
    (hrρ : 2 * r < Real.sqrt s * ρ)
    (hd : closedBall (0 : E2) ρ ⊆ d.source)
    (he : ∀ x ∈ closedBall (0 : E2) ρ, Real.sqrt s • x ∈ e.source)
    (hmatch : ∀ x ∈ closedBall (0 : E2) ρ,
      F (d x) = f (e (Real.sqrt s • x))) :
    ∃ U : Set E3, IsOpen U ∧
      (fun x => D (f (e x))) '' ahp.agC r ⊆ U ∧
      (D '' range f) ∩ U = ((F.trans D) '' sphere (0 : E3) 1) ∩ U := by
  have yT : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  let L : E2 ≃L[Real] E2 :=
    (LinearEquiv.smulOfNeZero Real E2 (Real.sqrt s) yT.ne').toContinuousLinearEquiv
  let A : Set S2 := e '' (L '' ball (0 : E2) ρ)
  let B : Set S2 := d '' ball (0 : E2) ρ
  have hA : IsOpen A := e.isOpen_image_of_subset_source
    (L.toHomeomorph.isOpenMap _ isOpen_ball) (by
      rintro _ ⟨x, hx, rfl⟩
      exact he x (ball_subset_closedBall hx))
  have hB : IsOpen B := d.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans hd)
  let f' : S2 → E3 := fun q => D (f q)
  let g' : S2 → E3 := fun q => D (F q)
  have amm : f' '' A = g' '' B := by
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨d x, ⟨x, hx, rfl⟩,
        congrArg D (hmatch x (ball_subset_closedBall hx))⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e (L x), ⟨L x, ⟨x, hx, rfl⟩, rfl⟩,
        (congrArg D (hmatch x (ball_subset_closedBall hx))).symm⟩
  obtain ⟨U, hU, hAU, hlocal⟩ := zwL
    (D.continuous.comp hf) (D.continuous.comp (F.continuous.comp continuous_subtype_val))
    (D.injective.comp hfi) (D.injective.comp (F.injective.comp Subtype.val_injective))
    hA hB amm
  refine ⟨U, hU, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxnorm : ‖x‖ ≤ 2 * r := mem_closedBall_zero_iff.mp
      (ahp.eeB hr hx)
    have abK : (Real.sqrt s)⁻¹ • x ∈ ball (0 : E2) ρ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr yT), inv_mul_eq_div]
      exact (div_lt_iff₀ yT).mpr (by nlinarith)
    have hcancel : L ((Real.sqrt s)⁻¹ • x) = x := by
      change Real.sqrt s • ((Real.sqrt s)⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ yT.ne', one_smul]
    exact hAU ⟨e x, ⟨x, ⟨_, abK, hcancel⟩, rfl⟩, rfl⟩
  · have hfr : range f' = D '' range f := by
      simp only [f', ← Function.comp_def, range_comp]
    have hgr : range g' = (F.trans D) '' sphere (0 : E3) 1 := by
      ext y
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨q, q.property, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨q, hq⟩, rfl⟩
    change range f' ∩ U = range g' ∩ U at hlocal
    rwa [hfr, hgr] at hlocal
private theorem qoT
    {I X : Type*} [Finite I] [Qe X] [T2Space X]
    (mu : I → ℝ × ℝ → X) (a b : I → ℝ) (hab : ∀ i, a i ≤ b i)
    (W : I → Set (ℝ × ℝ)) (hW : ∀ i, IsOpen (W i))
    (hmu : ∀ i, Qm (mu i) (W i))
    (agO : ∀ i, ({0} : Set ℝ) ×ˢ Icc (a i) (b i) ⊆ W i)
    (hdisj : Pairwise (fun i j =>
      Disjoint (mu i '' (({0} : Set ℝ) ×ˢ Icc (a i) (b i)))
        (mu j '' (({0} : Set ℝ) ×ˢ Icc (a j) (b j)))))
    {K : Set X} (hK : IsClosed K)
    (kO : ∀ i s, s ∈ Icc (a i) (b i) → mu i (0, s) ∉ K) :
    ∃ d : ℝ, 0 < d ∧ ∃ U : I → Set X,
      (∀ i, IsOpen (U i) ∧ Disjoint (U i) K ∧
        mu i '' (({0} : Set ℝ) ×ˢ Icc (a i) (b i)) ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      ∀ i, Icc (-d) d ×ˢ Icc (a i - d) (b i + d) ⊆ W i ∧
        mu i '' (Icc (-d) d ×ˢ Icc (a i - d) (b i + d)) ⊆ U i := by
  let F : I → ℝ × ℝ → X := fun i z => mu i z.swap
  let V : I → Set (ℝ × ℝ) := fun i => Prod.swap ⁻¹' W i
  have hV (i : I) : IsOpen (V i) := (hW i).preimage continuous_swap
  have hF (i : I) : Qm (F i) (V i) :=
    (hmu i).comp continuous_swap.continuousOn (fun _ hx => hx)
  have hcenter (i : I) : Icc (a i) (b i) ×ˢ ({0} : Set ℝ) ⊆ V i := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    exact agO i ⟨ht, hs⟩
  have himage (i : I) (S T : Set ℝ) :
      F i '' (S ×ˢ T) = mu i '' (T ×ˢ S) := by
    ext x
    constructor
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, hx⟩
      exact ⟨(t, s), ⟨ht, hs⟩, hx⟩
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, hx⟩
      exact ⟨(s, t), ⟨hs, ht⟩, hx⟩
  have zwM : Pairwise (fun i j =>
      Disjoint (F i '' (Icc (a i) (b i) ×ˢ ({0} : Set ℝ)))
        (F j '' (Icc (a j) (b j) ×ˢ ({0} : Set ℝ)))) := by
    intro i j hij
    simpa only [himage] using hdisj hij
  have hFO (i : I) : F i '' (Icc (a i) (b i) ×ˢ ({0} : Set ℝ)) ⊆ Kᶜ := by
    rw [himage]
    rintro x ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    have ht0 : t = 0 := ht
    subst t
    exact kO i s hs
  obtain ⟨d, hd, U, hU, eeC, afm⟩ :=
    Poincare.Topology.mpD F a b hab V hV hF hcenter
      zwM (fun _ => Kᶜ) (fun _ => hK.isOpen_compl) hFO
  refine ⟨d, hd, U, ?_, eeC, ?_⟩
  · intro i
    refine ⟨(hU i).1, disjoint_left.mpr (fun x hx hxK => (hU i).2.1 hx hxK), ?_⟩
    simpa only [himage] using (hU i).2.2
  · intro i
    refine ⟨?_, ?_⟩
    · rintro ⟨t, s⟩ ⟨ht, hs⟩
      exact (afm i).1 (show (s, t) ∈
        Icc (a i - d) (b i + d) ×ˢ Icc (-d) d from ⟨hs, ht⟩)
    · simpa only [himage] using (afm i).2
theorem zwN
    {eta : Real} (jh : 0 < eta)
    (l l₀ l₁ u₁ u₀ u : Fin 2 → Real)
    (ezv : ∀ i, l i ≤ l₀ i) (drV : ∀ i, l₀ i < l₁ i)
    (ezw : ∀ i, l₁ i ≤ u₁ i) (drW : ∀ i, u₁ i < u₀ i)
    (ezx : ∀ i, u₀ i ≤ u i)
    (mu : Fin 2 → Real × Real → E2)
    (W : Fin 2 → Set (Real × Real)) (hW : ∀ i, IsOpen (W i))
    (afm : ∀ i, Icc (-eta) eta ×ˢ Icc (l i) (u i) ⊆ W i)
    (hmu : ∀ i, ContDiffOn Real ∞ (mu i) (W i))
    (hinj : ∀ i t, t ∈ Icc (-eta) eta →
      InjOn (fun s => mu i (t, s)) (Icc (l i) (u i)))
    (hder : ∀ i t, t ∈ Icc (-eta) eta → ∀ s ∈ Icc (l i) (u i),
      deriv (fun y => mu i (t, y)) s ≠ 0)
    (aX7 : ∀ i t, t ∈ Icc (-eta) eta →
      ∀ s ∈ Icc (l i) (l₁ i) ∪ Icc (u₁ i) (u i),
        mu i (t, s) = mu i (0, s))
    (hdisj : Pairwise (fun i j =>
      Disjoint (mu i '' (({0} : Set Real) ×ˢ Icc (l i) (u i)))
        (mu j '' (({0} : Set Real) ×ˢ Icc (l j) (u j)))))
    (C : Set E2) (hC : IsClosed C)
    (kO : ∀ i s, s ∈ Icc (l₁ i) (u₁ i) → mu i (0, s) ∉ C) :
    ∃ delta : Real, 0 < delta ∧ delta ≤ eta ∧
      ∃ K O : Set E2, Qj K ∧ IsOpen O ∧ C ⊆ O ∧ Disjoint K O ∧
        ∃ dQ : Real → Qb (𝓡 2) (𝓡 2) E2 E2 ∞,
          (∀ x, dQ 0 x = x) ∧
          Qc Real ∞ (fun z : Real × E2 => dQ z.1 z.2) ∧
          Qc Real ∞ (fun z : Real × E2 => (dQ z.1).symm z.2) ∧
          (∀ t x, x ∉ K → dQ t x = x) ∧
          (∀ t x, x ∈ O → dQ t x = x) ∧
          ∀ i t, t ∈ Icc (-delta) delta → ∀ s ∈ Icc (l i) (u i),
            dQ t (mu i (0, s)) = mu i (t, s) := by
  have hzero : (0 : Real) ∈ Icc (-eta) eta := ⟨by linarith, jh.le⟩
  have hmid (i : Fin 2) : Icc (l₁ i) (u₁ i) ⊆ Icc (l i) (u i) :=
    Icc_subset_Icc ((ezv i).trans (drV i).le) ((drW i).le.trans (ezx i))
  have hlu (i : Fin 2) : l i ≤ u i :=
    (ezv i).trans ((drV i).le.trans
      ((ezw i).trans ((drW i).le.trans (ezx i))))
  have agO (i : Fin 2) : ({0} : Set Real) ×ˢ Icc (l i) (u i) ⊆ W i := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have ht0 : t = 0 := ht
    subst t
    exact afm i ⟨hzero, hs⟩
  obtain ⟨d, hd, U, hU, eeC, kL⟩ :=
    qoT mu l u hlu W hW
      (fun i => (hmu i).continuousOn) agO hdisj isClosed_empty
      (fun _ _ _ => notMem_empty _)
  have zwO (i : Fin 2) : ({0} : Set Real) ×ˢ Icc (l₁ i) (u₁ i) ⊆ W i :=
    (prod_mono Subset.rfl (hmid i)).trans (agO i)
  have zwP : Pairwise (fun i j =>
      Disjoint (mu i '' (({0} : Set Real) ×ˢ Icc (l₁ i) (u₁ i)))
        (mu j '' (({0} : Set Real) ×ˢ Icc (l₁ j) (u₁ j)))) := by
    intro i j hij
    exact (hdisj hij).mono
      (image_mono (prod_mono Subset.rfl (hmid i)))
      (image_mono (prod_mono Subset.rfl (hmid j)))
  obtain ⟨d', hd', V, hV, _, agG⟩ :=
    qoT mu l₁ u₁ ezw W hW
      (fun i => (hmu i).continuousOn) zwO zwP hC kO
  let delta := min eta (min d d')
  have hdelta : 0 < delta := lt_min jh (lt_min hd hd')
  have j5B : delta ≤ eta := min_le_left _ _
  have zwQ : delta ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have zwR : delta ≤ d' := (min_le_right _ _).trans (min_le_right _ _)
  have htime {t : Real} (ht : t ∈ Icc (-delta) delta) : t ∈ Icc (-eta) eta :=
    ⟨by linarith [ht.1], ht.2.trans j5B⟩
  have hbase : -delta ∈ Icc (-delta) delta := ⟨le_rfl, by linarith⟩
  have hcenter : (0 : Real) ∈ Icc (-delta) delta := ⟨by linarith, hdelta.le⟩
  have oL (i : Fin 2) (t : Real) (ht : t ∈ Icc (-delta) delta)
      (s : Real) (hs : s ∈ Icc (l i) (u i)) : mu i (t, s) ∈ U i := by
    apply (kL i).2
    refine ⟨(t, s), ?_, rfl⟩
    exact ⟨⟨by linarith [ht.1], ht.2.trans zwQ⟩,
      ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have htrace (i : Fin 2) (t : Real) (ht : t ∈ Icc (-delta) delta)
      (s : Real) (hs : s ∈ Icc (l₁ i) (u₁ i)) : mu i (t, s) ∈ U i ∩ V i := by
    refine ⟨oL i t ht s (hmid i hs), ?_⟩
    apply (agG i).2
    refine ⟨(t, s), ?_, rfl⟩
    exact ⟨⟨by linarith [ht.1], ht.2.trans zwR⟩,
      ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  choose K O hK hKU hO afuq hKO Psi afur aMq qoU afus qoV using
    fun i : Fin 2 => zwS
      (a := -delta) (b := delta) (by linarith) (ezv i) (drV i) (ezw i)
      (drW i) (ezx i) ((hU i).1.inter (hV i).1) (mu i) (hW i)
      (fun z hz => afm i ⟨htime hz.1, hz.2⟩) (hmu i)
      (fun t ht => hinj i t (htime ht)) (fun t ht => hder i t (htime ht))
      (fun t ht s hs => (aX7 i t (htime ht) s hs).trans
        (aX7 i (-delta) (htime hbase) s hs).symm) (htrace i)
  let Omega : Fin 2 → Real → Qb (𝓡 2) (𝓡 2) E2 E2 ∞ :=
    fun i t => (Psi i 0).symm.trans (Psi i t)
  have aoV (i : Fin 2) : Qc Real ∞ (fun z : Real × E2 => Omega i z.1 z.2) :=
    (aMq i).comp (contDiff_fst.prodMk
      ((Psi i 0).symm.contMDiff.contDiff.comp contDiff_snd))
  have qoW (i : Fin 2) (x : E2) : Omega i 0 x = x :=
    (Psi i 0).apply_symm_apply x
  have j5C (i : Fin 2) (t : Real) (x : E2) (hx : x ∉ K i) : Omega i t x = x := by
    have cUl : (Psi i 0).symm x = x := by
      apply (Psi i 0).injective
      exact ((Psi i 0).apply_symm_apply x).trans (qoU i 0 x hx).symm
    change Psi i t ((Psi i 0).symm x) = x
    rw [cUl, qoU i t x hx]
  have qoX (i : Fin 2) (t : Real) (ht : t ∈ Icc (-delta) delta)
      (s : Real) (hs : s ∈ Icc (l i) (u i)) :
      Omega i t (mu i (0, s)) = mu i (t, s) := by
    change Psi i t ((Psi i 0).symm (mu i (0, s))) = mu i (t, s)
    rw [← qoV i 0 hcenter s hs, (Psi i 0).symm_apply_apply]
    exact qoV i t ht s hs
  let dQ : Real → Qb (𝓡 2) (𝓡 2) E2 E2 ∞ :=
    fun t => (Omega 1 t).trans (Omega 0 t)
  have aaV : Qc Real ∞ (fun z : Real × E2 => dQ z.1 z.2) :=
    (aoV 0).comp (contDiff_fst.prodMk (aoV 1))
  have j5D : Disjoint (U 0) (U 1) := eeC (by decide : (0 : Fin 2) ≠ 1)
  have qoY (t : Real) (x : E2) (hx : x ∉ K 0 ∪ K 1) : dQ t x = x := by
    change Omega 0 t (Omega 1 t x) = x
    rw [j5C 1 t x (fun h => hx (Or.inr h)),
      j5C 0 t x (fun h => hx (Or.inl h))]
  refine ⟨delta, hdelta, j5B, K 0 ∪ K 1, (K 0 ∪ K 1)ᶜ,
    (hK 0).union (hK 1), ((hK 0).union (hK 1)).isClosed.isOpen_compl,
    ?_, disjoint_compl_right, dQ, ?_, aaV,
    Plane.deX.deY.qoZ dQ aaV, qoY, qoY, ?_⟩
  · intro x hx
    rintro (hxK | hxK)
    · exact disjoint_left.mp (hV 0).2.1 (hKU 0 hxK).2 hx
    · exact disjoint_left.mp (hV 1).2.1 (hKU 1 hxK).2 hx
  · intro x
    change Omega 0 0 (Omega 1 0 x) = x
    rw [qoW, qoW]
  · intro i t ht s hs
    fin_cases i
    · change Omega 0 t (Omega 1 t (mu 0 (0, s))) = mu 0 (t, s)
      rw [j5C 1 t _ (fun hx => disjoint_left.mp j5D
        (oL 0 0 hcenter s hs) (hKU 1 hx).1)]
      exact qoX 0 t ht s hs
    · change Omega 0 t (Omega 1 t (mu 1 (0, s))) = mu 1 (t, s)
      rw [qoX 1 t ht s hs]
      exact j5C 0 t _ (fun hx => disjoint_left.mp j5D (hKU 0 hx).1
        (oL 1 t ht s hs))
section zwT
end zwT
section zwU
open Filter
open scoped _root_.Topology
set_option backward.isDefEq.respectTransparency false
private theorem zwV {ε : Real} (hε : 0 < ε) :
    ∃ r : Real, 0 < r ∧ r < ε ∧ ∃ θ : Real → Real,
      Qc Real ∞ θ ∧ (∀ t, θ t ∈ Ioo (-ε) ε) ∧
      ∀ t ∈ Icc (-r) r, θ t = t := by
  let χ : ContDiffBump (0 : Real) :=
    { rIn := ε / 4
      rOut := ε / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  refine ⟨ε / 4, by positivity, by linarith, fun t => χ t * t,
    χ.contDiff.mul contDiff_id, ?_, ?_⟩
  · intro t
    have hbound : |χ t * t| < ε := by
      by_cases ht : |t| < ε / 2
      · rw [abs_mul, abs_of_nonneg χ.nonneg]
        calc
          χ t * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right χ.le_one (abs_nonneg _)
          _ < ε := by simpa using ht.trans (by linarith : ε / 2 < ε)
      · have hz : χ t = 0 := χ.zero_of_le_dist (by
          simpa only [Real.dist_eq, sub_zero] using le_of_not_gt ht)
        simpa only [hz, zero_mul, abs_zero] using hε
    exact abs_lt.mp hbound
  · intro t ht
    change χ t * t = t
    rw [χ.one_of_mem_closedBall (by
      simpa only [mem_closedBall, Real.dist_eq, sub_zero] using abs_le.mpr ht), one_mul]
private theorem zwW
    (α : Real × Real → Real) (hα : Qc Real ∞ α)
    (χ : Real → Real) (hχ : Qc Real ∞ χ) (hχc : Qn χ)
    (hzero : ∀ s ∈ tsupport χ, α (0, s) = s) :
    ∃ r : Real, 0 < r ∧
      ∃ R : Real → Qb 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞,
        (∀ s, R 0 s = s) ∧
        Qc Real ∞ (fun z : Real × Real => R z.1 z.2) ∧
        Qc Real ∞ (fun z : Real × Real => (R z.1).symm z.2) ∧
        (∀ t s, s ∉ tsupport χ → R t s = s) ∧
        ∀ t ∈ Icc (-r) r, ∀ s, R t s = s + χ s * (α (t, s) - s) := by
  let F : Real × Real → Real := fun z => z.2 + χ z.2 * (α z - z.2)
  have hF : Qc Real ∞ F :=
    contDiff_snd.add ((hχ.comp contDiff_snd).mul (hα.sub contDiff_snd))
  have avB : (fun s => F (0, s)) = id := by
    funext s
    by_cases hs : s ∈ tsupport χ
    · simp [F, hzero s hs]
    · simp [F, image_eq_zero_of_notMem_tsupport hs]
  let dF : Real × Real → Real := fun z => deriv (fun s => F (z.1, s)) z.2
  have hdF : Qc Real ∞ dF := by
    have hA : Qc Real ∞ (fun z : Real × Real =>
        fderiv Real (fun s => F (z.1, s)) z.2) :=
      (hF.comp (contDiff_fst.fst.prodMk contDiff_snd)).fderiv contDiff_snd (by simp)
    exact hA.clm_apply contDiff_const
  have zwX (s : Real) : dF (0, s) = 1 := by
    change deriv (fun s => F (0, s)) s = 1
    rw [avB, deriv_id]
  have ae3 : ∀ᶠ t in 𝓝 (0 : Real), ∀ s ∈ tsupport χ, 0 < dF (t, s) := by
    apply hχc.isCompact.eventually_forall_of_forall_eventually
    intro s hs
    exact hdF.continuous.continuousAt.eventually
      (Ioi_mem_nhds (by rw [zwX]; norm_num))
  obtain ⟨ε, hε, hεd⟩ := Metric.mem_nhds_iff.mp ae3
  obtain ⟨r, hr, _, θ, hθ, b7l, cDc⟩ := zwV hε
  let G : Real × Real → Real := fun z => F (θ z.1, z.2)
  have hG : Qc Real ∞ G := hF.comp ((hθ.comp contDiff_fst).prodMk contDiff_snd)
  have atp (t s : Real) (hs : s ∉ tsupport χ) : G (t, s) = s := by
    simp [G, F, image_eq_zero_of_notMem_tsupport hs]
  have djs (t s : Real) : 0 < deriv (fun y => G (t, y)) s := by
    by_cases hs : s ∈ tsupport χ
    · apply hεd (show θ t ∈ ball (0 : Real) ε from ?_) s hs
      simpa only [mem_ball, Real.dist_eq, sub_zero] using abs_lt.mpr (b7l t)
    · have heq : (fun y => G (t, y)) =ᶠ[𝓝 s] id := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hs] with y hy
        exact atp t y hy
      rw [heq.deriv_eq, deriv_id]
      norm_num
  have a1t (t : Real) : ∃ C : Real, ∀ s, |G (t, s) - s| ≤ C := by
    obtain ⟨B, hB⟩ := hχc.isCompact.exists_bound_of_continuousOn
      ((hG.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_id).continuousOn
    refine ⟨max B 0, ?_⟩
    intro s
    by_cases hs : s ∈ tsupport χ
    · exact (hB s hs).trans (le_max_left _ _)
    · rw [atp t s hs, sub_self, abs_zero]
      exact le_max_right _ _
  have hbij (t : Real) : Bijective (fun s => G (t, s)) :=
    Poincare.Manifold.j5E
      (hG.continuous.comp (continuous_const.prodMk continuous_id)) (djs t) (a1t t)
  obtain ⟨g, hg, hright, hleft⟩ :=
    Poincare.Manifold.iGZ hG hbij (fun t s => (djs t s).ne')
  let R (t : Real) : Qb 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞ :=
    { toEquiv :=
        { toFun := fun s => G (t, s)
          invFun := fun s => g (t, s)
          left_inv := hleft t
          right_inv := hright t }
      contMDiff_toFun := (hG.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hg.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  refine ⟨r, hr, R, ?_, hG, hg, atp, ?_⟩
  · intro s
    change F (θ 0, s) = s
    rw [cDc 0 ⟨by linarith, hr.le⟩]
    exact congrFun avB s
  · intro t ht s
    change F (θ t, s) = _
    rw [cDc t ht]
private theorem zwY
    (α : Real × Real → Real) {W : Set (Real × Real)} (hW : IsOpen W)
    (χ : Real → Real) (hχ : Qc Real ∞ χ) (hχc : Qn χ)
    (aRb : ∀ s ∈ tsupport χ, (0, s) ∈ W)
    (hα : ContDiffOn Real ∞ α W)
    (hzero : ∀ s ∈ tsupport χ, α (0, s) = s) :
    ∃ r : Real, 0 < r ∧
      ∃ R : Real → Qb 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞,
        (∀ s, R 0 s = s) ∧
        Qc Real ∞ (fun z : Real × Real => R z.1 z.2) ∧
        Qc Real ∞ (fun z : Real × Real => (R z.1).symm z.2) ∧
        (∀ t s, s ∉ tsupport χ → R t s = s) ∧
        ∀ t ∈ Icc (-r) r, ∀ s, R t s = s + χ s * (α (t, s) - s) := by
  have hK : Qj (({0} : Set Real) ×ˢ tsupport χ) :=
    isCompact_singleton.prod hχc.isCompact
  have hKW : ({0} : Set Real) ×ˢ tsupport χ ⊆ W := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    simp only [mem_singleton_iff] at ht
    subst t
    exact aRb s hs
  obtain ⟨β, hβ, _, hβα⟩ :=
    Poincare.acI.Interior.cYK hK hW hKW hα
  have dos (s : Real) (hs : s ∈ tsupport χ) : β (0, s) = s :=
    ((hβα (0, s) ⟨rfl, hs⟩).self_of_nhds).trans (hzero s hs)
  have ae3 : ∀ᶠ t in 𝓝 (0 : Real), ∀ s ∈ tsupport χ, β (t, s) = α (t, s) := by
    apply hχc.isCompact.eventually_forall_of_forall_eventually
    intro s hs
    exact hβα (0, s) ⟨rfl, hs⟩
  obtain ⟨ε, hε, cyd⟩ := Metric.mem_nhds_iff.mp ae3
  obtain ⟨r, hr, R, aFu, hR, bOY, bfi, mpE⟩ :=
    zwW β hβ χ hχ hχc dos
  let δ := min r (ε / 2)
  have hδ : 0 < δ := lt_min hr (by positivity)
  refine ⟨δ, hδ, R, aFu, hR, bOY, bfi, ?_⟩
  intro t ht s
  have htr : t ∈ Icc (-r) r := by
    have hd := min_le_left r (ε / 2)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [mpE t htr s]
  by_cases hs : s ∈ tsupport χ
  · have htε : t ∈ ball (0 : Real) ε := by
      have hd := min_le_right r (ε / 2)
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [cyd htε s hs]
  · simp only [image_eq_zero_of_notMem_tsupport hs, zero_mul]
section Strip
variable {E H M : Type*} [Qi E] [Qp Real E]
  [Qe H] [Qe M] [Qo H M]
  {I : ModelWithCorners Real E H}
private theorem zwZ
    (F : Qa (Real × Real) M)
    (hFi : Qd I 𝓘(Real, Real × Real) ∞ F.symm F.target)
    (q : Real × Real → M) {W : Set (Real × Real)}
    (hq : Qd 𝓘(Real, Real × Real) I ∞ q W)
    (cfz : MapsTo q W F.target)
    (height : M → Real) (c : Real)
    (ju : ∀ z ∈ F.source, height (F z) = c + z.2)
    (a9a : ∀ z ∈ W, height (q z) = c + z.1) :
    ContDiffOn Real ∞ (fun z => (F.symm (q z)).1) W ∧
      ∀ z ∈ W, F ((F.symm (q z)).1, z.1) = q z := by
  have jU : ContDiffOn Real ∞ (fun z => F.symm (q z)) W :=
    (hFi.comp hq cfz).contDiffOn
  refine ⟨jU.fst, ?_⟩
  intro z hz
  have hqz := cfz hz
  have wL := F.right_inv hqz
  have ht := ju (F.symm (q z)) (F.map_target hqz)
  rw [wL, a9a z hz] at ht
  have hsnd : (F.symm (q z)).2 = z.1 := by linarith
  have heq : ((F.symm (q z)).1, z.1) = F.symm (q z) := Prod.ext rfl hsnd.symm
  rw [heq, wL]
private theorem zw0
    (F : Qa (Real × Real) M)
    (hFi : Qd I 𝓘(Real, Real × Real) ∞ F.symm F.target)
    (q : Real × Real → M) {W : Set (Real × Real)} (hW : IsOpen W)
    (hq : Qd 𝓘(Real, Real × Real) I ∞ q W)
    (cfz : MapsTo q W F.target)
    (height : M → Real) (c : Real)
    (ju : ∀ z ∈ F.source, height (F z) = c + z.2)
    (a9a : ∀ z ∈ W, height (q z) = c + z.1)
    (χ : Real → Real) (hχ : Qc Real ∞ χ) (hχc : Qn χ)
    (aRb : ∀ s ∈ tsupport χ, (0, s) ∈ W)
    (hsource : ∀ s ∈ tsupport χ, (s, 0) ∈ F.source)
    (agO : ∀ s ∈ tsupport χ, q (0, s) = F (s, 0)) :
    ∃ r : Real, 0 < r ∧
      ∃ R : Real → Qb 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞,
        (∀ s, R 0 s = s) ∧
        Qc Real ∞ (fun z : Real × Real => R z.1 z.2) ∧
        Qc Real ∞ (fun z : Real × Real => (R z.1).symm z.2) ∧
        (∀ t s, s ∉ tsupport χ → R t s = s) ∧
        ∀ t ∈ Icc (-r) r, ∀ s, χ s = 1 →
          (t, s) ∈ W ∧ F (R t s, t) = q (t, s) := by
  obtain ⟨hα, wL⟩ := zwZ F hFi q hq cfz height c ju a9a
  have zw1 (s : Real) (hs : s ∈ tsupport χ) : (F.symm (q (0, s))).1 = s := by
    rw [agO s hs, F.left_inv (hsource s hs)]
  obtain ⟨r, hr, R, aFu, hR, bOY, bfi, mpE⟩ :=
    zwY (fun z => (F.symm (q z)).1) hW
      χ hχ hχc aRb hα zw1
  have ae3 : ∀ᶠ t in 𝓝 (0 : Real), ∀ s ∈ tsupport χ, (t, s) ∈ W := by
    apply hχc.isCompact.eventually_forall_of_forall_eventually
    intro s hs
    exact hW.mem_nhds (aRb s hs)
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp ae3
  let δ := min r (ε / 2)
  have hδ : 0 < δ := lt_min hr (by positivity)
  refine ⟨δ, hδ, R, aFu, hR, bOY, bfi, ?_⟩
  intro t ht s hs
  have htr : t ∈ Icc (-r) r := by
    have hd := min_le_left r (ε / 2)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htε : t ∈ ball (0 : Real) ε := by
    have hd := min_le_right r (ε / 2)
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsK : s ∈ tsupport χ := subset_tsupport χ (by simp [Function.mem_support, hs])
  refine ⟨hεW htε s hsK, ?_⟩
  rw [mpE t htr s, hs, one_mul, add_sub_cancel]
  exact wL (t, s) (hεW htε s hsK)
end Strip
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
open Poincare.Manifold.kG.Plane
private theorem zw2
    (F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞) (q0 : S2)
    (y : Real × Real → E3) {W : Set (Real × Real)}
    (hy : ContDiffOn Real ∞ y W)
    (hmem : ∀ z ∈ W, y z ∈ F '' sphere (0 : E3) 1) :
    let q : Real × Real → S2 := fun z => aNj q0 (F.symm (y z))
    ContMDiffOn 𝓘(Real, Real × Real) (𝓡 2) ∞ q W ∧
      ∀ z ∈ W, (q z : E3) = F.symm (y z) ∧ F (q z) = y z := by
  dsimp only
  have hunit (z : Real × Real) (hz : z ∈ W) : F.symm (y z) ∈ sphere (0 : E3) 1 := by
    obtain ⟨p, hp, heq⟩ := hmem z hz
    rw [← heq, F.symm_apply_apply]
    exact hp
  have hnonzero (z : Real × Real) (hz : z ∈ W) : F.symm (y z) ≠ 0 :=
    ne_zero_of_mem_unit_sphere ⟨F.symm (y z), hunit z hz⟩
  have hcomp : ContMDiffOn 𝓘(Real, Real × Real) (𝓡 3) ∞
      (fun z => F.symm (y z)) W :=
    F.symm.contMDiff.comp_contMDiffOn hy.contMDiffOn
  refine ⟨(eeD (n := 2) (m := ∞) q0).comp hcomp
    (fun z hz => hnonzero z hz), ?_⟩
  intro z hz
  have hq : (aNj q0 (F.symm (y z)) : E3) = F.symm (y z) :=
    congrArg Subtype.val (cDd q0 ⟨F.symm (y z), hunit z hz⟩)
  exact ⟨hq, by rw [hq, F.apply_symm_apply]⟩
private theorem zw3
    (F : Qb (𝓡 3) (𝓡 3) E3 E3 ∞) (q0 p : S2)
    {y : E3} (hy : y = F p) :
    aNj q0 (F.symm y) = p := by
  rw [hy, F.symm_apply_apply, cDd]
private theorem zw4
    (F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞) (q0 : S2)
    (g : S2 → E3) (U : Set E3)
    (agh : (F '' sphere (0 : E3) 1) ∩ U = range g ∩ U)
    (y : Real × Real → E3) {W : Set (Real × Real)}
    (hy : ContDiffOn Real ∞ y W)
    (ezy : MapsTo y W (range g)) (hyU : MapsTo y W U) :
    let q : Real × Real → S2 := fun z => aNj q0 (F.symm (y z))
    ContMDiffOn 𝓘(Real, Real × Real) (𝓡 2) ∞ q W ∧
      ∀ z ∈ W, (q z : E3) = F.symm (y z) ∧ F (q z) = y z := by
  apply zw2 F q0 y hy
  intro z hz
  have adD : y z ∈ range g ∩ U := ⟨ezy hz, hyU hz⟩
  rw [← agh] at adD
  exact adD.1
theorem zw5
    (G : Qb (𝓡 3) (𝓡 3) E3 E3 ∞) (p₀ : S2)
    (F : Qa (Real × Real) S2)
    (hFi : Qd (𝓡 2) 𝓘(Real, Real × Real) ∞ F.symm F.target)
    (ju : ∀ z ∈ F.source, G (F z) 2 = z.2)
    (g : S2 → E3) (U : Set E3)
    (agh : (G '' sphere (0 : E3) 1) ∩ U = range g ∩ U)
    (y : Real × Real → E3) {W : Set (Real × Real)} (hW : IsOpen W)
    (hy : ContDiffOn Real ∞ y W)
    (ezy : MapsTo y W (range g)) (hyU : MapsTo y W U)
    (bL5 : ∀ z ∈ W, y z 2 = z.1)
    (f2P : ∀ z ∈ W, Saddle.toE2 (y z) = Saddle.toE2 (y (0, z.2)))
    (χ : Real → Real) (hχ : Qc Real ∞ χ) (hχc : Qn χ)
    (aRb : ∀ s ∈ tsupport χ, (0, s) ∈ W)
    (hsource : ∀ s ∈ tsupport χ, (s, 0) ∈ F.source)
    (agO : ∀ s ∈ tsupport χ, y (0, s) = G (F (s, 0))) :
    ∃ r : Real, 0 < r ∧
      ∃ R : Real → Qb 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞,
        (∀ s, R 0 s = s) ∧
        Qc Real ∞ (fun z : Real × Real => R z.1 z.2) ∧
        Qc Real ∞ (fun z : Real × Real => (R z.1).symm z.2) ∧
        (∀ t s, s ∉ tsupport χ → R t s = s) ∧
        ∀ t ∈ Icc (-r) r, ∀ s, χ s = 1 →
          G (F (R t s, t)) = y (t, s) ∧
          Saddle.toE2 (G (F (R t s, t))) = Saddle.toE2 (G (F (s, 0))) := by
  let q : Real × Real → S2 := fun z => aNj p₀ (G.symm (y z))
  obtain ⟨hq, hqG⟩ := zw4
    G p₀ g U agh y hy ezy hyU
  change ContMDiffOn 𝓘(Real, Real × Real) (𝓡 2) ∞ q W at hq
  let W' := W ∩ q ⁻¹' F.target
  have hW' : IsOpen W' :=
    hq.continuousOn.isOpen_inter_preimage hW F.open_target
  have jF4 (s : Real) (hs : s ∈ tsupport χ) : q (0, s) = F (s, 0) :=
    zw3 G p₀ _ (agO s hs)
  have zw6 (s : Real) (hs : s ∈ tsupport χ) : (0, s) ∈ W' := by
    refine ⟨aRb s hs, ?_⟩
    change q (0, s) ∈ F.target
    rw [jF4 s hs]
    exact F.map_source (hsource s hs)
  obtain ⟨r, hr, R, aFu, hR, bOY, bfi, j5F⟩ :=
    zw0 F hFi q hW'
      (hq.mono inter_subset_left) (fun _ hz => hz.2)
      (fun p : S2 => G p 2) 0
      (fun z hz => by simpa only [zero_add] using ju z hz)
      (fun z hz => by
        change G (q z) 2 = 0 + z.1
        rw [(hqG z hz.1).2, bL5 z hz.1, zero_add])
      χ hχ hχc zw6 hsource jF4
  refine ⟨r, hr, R, aFu, hR, bOY, bfi, ?_⟩
  intro t ht s hs
  obtain ⟨hz, hmatch⟩ := j5F t ht s hs
  have hsK : s ∈ tsupport χ := subset_tsupport χ (by simp [Function.mem_support, hs])
  have hGy : G (F (R t s, t)) = y (t, s) := by
    rw [hmatch]
    exact (hqG (t, s) hz.1).2
  exact ⟨hGy, by rw [hGy, f2P (t, s) hz.1, agO s hsK]⟩
end zwU
section zw7
open Filter
open scoped _root_.Topology
set_option backward.isDefEq.respectTransparency false
private theorem zw8
    {x₀ z₀ c : Real} (hnorm : x₀ ^ 2 + z₀ ^ 2 = 1)
    (aqb : x₀ * (2 * z₀ - 1) + (3 / 10) * z₀ = 0)
    (hc : c = 1 + z₀ - z₀ ^ 2 + (3 / 10) * x₀) (z : Real) :
    1 - z ^ 2 - ((10 / 3 : Real) * (c - 1 - z + z ^ 2)) ^ 2 =
      (z - z₀) ^ 2 * (-1 - (20 / 3 : Real) * x₀ -
        (100 / 9 : Real) * (z + z₀ - 1) ^ 2) := by
  have hn : 1 - x₀ ^ 2 - z₀ ^ 2 = 0 := by linarith
  calc
    _ = (z - z₀) ^ 2 * (-1 - (20 / 3 : Real) * x₀ -
          (100 / 9 : Real) * (z + z₀ - 1) ^ 2) +
        (1 - x₀ ^ 2 - z₀ ^ 2) -
        (20 / 3 : Real) * (z - z₀) * (x₀ * (2 * z₀ - 1) + (3 / 10) * z₀) := by
      rw [hc]
      ring
    _ = _ := by rw [hn, aqb]; ring
private theorem zw9
    {x₀ z₀ : Real} (hnorm : x₀ ^ 2 + z₀ ^ 2 = 1)
    (aqb : x₀ * (2 * z₀ - 1) + (3 / 10) * z₀ = 0)
    (hz : z₀ ∈ Ioo (3 / 5 : Real) (5 / 8)) :
    0 < -1 - (20 / 3 : Real) * x₀ - (100 / 9 : Real) * (2 * z₀ - 1) ^ 2 := by
  have hx : x₀ < 0 := by
    by_contra hh
    have hmul : 0 ≤ x₀ * (2 * z₀ - 1) :=
      mul_nonneg (le_of_not_gt hh) (by linarith [hz.1])
    nlinarith [hz.1]
  have hxb : x₀ < -(3 / 4 : Real) := by nlinarith [hz.1, hz.2]
  have hsq : (2 * z₀ - 1) ^ 2 < (1 / 16 : Real) := by
    nlinarith [hz.1, hz.2]
  nlinarith
theorem qo0
    {p : S2} (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0)
    (hpz : (p : E3) 2 ∈ Ioo (3 / 5 : Real) (5 / 8)) :
    IsConnected (height ⁻¹' {height p}) := by
  let x₀ : Real := (p : E3) 0
  let z₀ : Real := (p : E3) 2
  obtain ⟨hpy, aqb⟩ := c3K hp
  have hnorm : x₀ ^ 2 + z₀ ^ 2 = 1 := by
    have hn := EuclideanSpace.norm_sq_eq (p : E3)
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hpy] at hn
    exact hn.symm
  have hc : height p = 1 + z₀ - z₀ ^ 2 + (3 / 10) * x₀ := by
    rw [bga, hpy]
    change z₀ + x₀ ^ 2 + 0 ^ 2 + (3 / 10 : Real) * x₀ = _
    nlinarith
  let X : Real → Real := fun z => (10 / 3 : Real) * (height p - 1 - z + z ^ 2)
  let R : Real → Real := fun z => 1 - z ^ 2 - (X z) ^ 2
  let Q : Real → Real := fun z =>
    -1 - (20 / 3 : Real) * x₀ - (100 / 9 : Real) * (z + z₀ - 1) ^ 2
  have xg (z : Real) : R z = (z - z₀) ^ 2 * Q z :=
    zw8 hnorm aqb hc z
  have hQ₀ : 0 < Q z₀ := by
    change 0 < -1 - (20 / 3 : Real) * x₀ - (100 / 9 : Real) * (z₀ + z₀ - 1) ^ 2
    convert zw9 hnorm aqb hpz using 1
    ring
  let M : Real := -1 - (20 / 3 : Real) * x₀
  have hM : 0 < M := by
    have hsq : 0 ≤ (100 / 9 : Real) * (z₀ + z₀ - 1) ^ 2 := by positivity
    change 0 < M - _ at hQ₀
    linarith
  let r : Real := (3 / 10 : Real) * Real.sqrt M
  let center : Real := 1 - z₀
  have hr : 0 < r := mul_pos (by norm_num) (Real.sqrt_pos.mpr hM)
  have bOk : r ^ 2 = (9 / 100 : Real) * M := by
    dsimp [r]
    rw [mul_pow, Real.sq_sqrt hM.le]
    ring
  have esY (z : Real) : 0 ≤ Q z ↔ z ∈ Icc (center - r) (center + r) := by
    have aoW : Q z = M - (100 / 9 : Real) * (z - center) ^ 2 := by
      dsimp [Q, M, center]
      ring
    rw [aoW]
    constructor
    · intro h
      have hsq : (z - center) ^ 2 ≤ r ^ 2 := by nlinarith
      have habs : |z - center| ≤ r := (sq_le_sq₀ (abs_nonneg _) hr.le).mp (by
        simpa only [sq_abs] using hsq)
      obtain ⟨hl, hu⟩ := abs_le.mp habs
      exact ⟨by linarith, by linarith⟩
    · intro hz
      have hh := mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2)
      nlinarith
  have dGK (z : Real) : 0 ≤ R z ↔ z ∈ Icc (center - r) (center + r) := by
    rw [← esY]
    constructor
    · intro h
      by_cases hz : z = z₀
      · simpa only [hz] using hQ₀.le
      have hs : 0 < (z - z₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hz)
      rw [xg] at h
      exact nonneg_of_mul_nonneg_right h hs
    · intro h
      rw [xg]
      exact mul_nonneg (sq_nonneg _) h
  let arc : Real → Real → E3 := fun sign z => vector (X z) (sign * Real.sqrt (R z)) z
  have afn (sign : Real) : Qh (arc sign) := by
    dsimp [arc, X, R, vector]
    fun_prop
  have mpF {sign z : Real} (hsign : sign ^ 2 = 1)
      (hz : z ∈ Icc (center - r) (center + r)) : arc sign z ∈ sphere (0 : E3) 1 := by
    have hrad := (dGK z).mpr hz
    have hn := EuclideanSpace.norm_sq_eq (arc sign z)
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, arc,
      c3L, drX, cKR, mul_pow, hsign, one_mul,
      Real.sq_sqrt hrad] at hn
    rw [mem_sphere_zero_iff_norm]
    dsimp [R] at hn
    nlinarith [norm_nonneg (arc sign z)]
  have qo1 {sign z : Real} (hsign : sign ^ 2 = 1)
      (hz : z ∈ Icc (center - r) (center + r)) :
      height ⟨arc sign z, mpF hsign hz⟩ = height p := by
    rw [bga]
    simp only [arc, c3L, drX, cKR, mul_pow, hsign,
      one_mul, Real.sq_sqrt ((dGK z).mpr hz)]
    dsimp [R, X]
    ring
  have hpoint (q : S2) (hq : height q = height p) :
      (q : E3) 0 = X ((q : E3) 2) ∧ ((q : E3) 1) ^ 2 = R ((q : E3) 2) := by
    have hn := EuclideanSpace.norm_sq_eq (q : E3)
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hn
    have ju := bga q
    have hx : (q : E3) 0 = X ((q : E3) 2) := by dsimp [X]; nlinarith
    refine ⟨hx, ?_⟩
    dsimp [R]
    rw [← hx]
    nlinarith
  have himage : (Subtype.val : S2 → E3) '' (height ⁻¹' {height p}) =
      arc 1 '' Icc (center - r) (center + r) ∪
        arc (-1) '' Icc (center - r) (center + r) := by
    apply Subset.antisymm
    · rintro q ⟨q, hq, rfl⟩
      obtain ⟨hx, hy⟩ := hpoint q hq
      have hz : (q : E3) 2 ∈ Icc (center - r) (center + r) :=
        (dGK _).mp (hy ▸ sq_nonneg ((q : E3) 1))
      have yT : Real.sqrt (R ((q : E3) 2)) = |(q : E3) 1| := by
        rw [← hy, Real.sqrt_sq_eq_abs]
      by_cases hypos : 0 ≤ (q : E3) 1
      · left
        refine ⟨(q : E3) 2, hz, ?_⟩
        ext i
        fin_cases i <;> simp [arc, hx, yT, abs_of_nonneg hypos]
      · right
        refine ⟨(q : E3) 2, hz, ?_⟩
        ext i
        fin_cases i <;> simp [arc, hx, yT, abs_of_neg (lt_of_not_ge hypos)]
    · rintro q (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨⟨arc 1 z, mpF (by norm_num) hz⟩,
          qo1 (by norm_num) hz, rfl⟩
      · exact ⟨⟨arc (-1) z, mpF (by norm_num) hz⟩,
          qo1 (by norm_num) hz, rfl⟩
  have hconn : IsConnected (Icc (center - r) (center + r)) :=
    isConnected_Icc (by linarith)
  have hz₀ : z₀ ∈ Icc (center - r) (center + r) := (esY z₀).mp hQ₀.le
  have hR₀ : R z₀ = 0 := by rw [xg]; simp
  have hagree : arc (-1) z₀ = arc 1 z₀ := by simp [arc, hR₀]
  have qo2 : IsConnected ((Subtype.val : S2 → E3) '' (height ⁻¹' {height p})) := by
    rw [himage]
    exact (hconn.image _ (afn 1).continuousOn).union
      ⟨arc 1 z₀, ⟨z₀, hz₀, rfl⟩, ⟨z₀, hz₀, hagree⟩⟩
      (hconn.image _ (afn (-1)).continuousOn)
  exact ⟨qo2.nonempty.of_image,
    Topology.IsInducing.subtypeVal.isPreconnected_image.mp qo2.2⟩
end zw7
section zxa
open ahp
open Filter
open scoped _root_.Topology
local notation "IR" => 𝓘(Real, Real)
local notation "IR2" => 𝓘(Real, Real × Real)
set_option backward.isDefEq.respectTransparency false
private theorem zxb
    {h : S2 → Real} (hh : Ql (𝓡 2) 𝓘(Real, Real) ∞ h)
    {p : S2} (hunique : ∀ q, h q = h p →
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 → q = p)
    (hconnected : IsPreconnected (h ⁻¹' {h p}))
    (e : Qa E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : Qd (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qd (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, h (e x) = h p - x 0 ^ 2 + x 1 ^ 2)
    {r epsilon : Real} (hr : 0 < r) (hrs : agC r ⊆ e.source)
    (hepsilon : 0 < epsilon) :
    ∃ (a b a₀ b₀ : Fin 2 → Real) (eta : Real)
        (F : Fin 2 → Qa (Real × Real) S2),
      0 < eta ∧ eta < epsilon ∧
      (∀ i, a i < a₀ i ∧ a₀ i < b₀ i ∧ b₀ i < b i) ∧
      (∀ i, Icc (a i) (b i) ×ˢ Icc (-eta) eta ⊆ (F i).source) ∧
      (∀ i, Qd IR2 (𝓡 2) ∞ (F i) (F i).source) ∧
      (∀ i, Qd (𝓡 2) IR2 ∞ (F i).symm (F i).target) ∧
      (∀ i z, z ∈ (F i).source → h (F i z) = h p + z.2) ∧
      (⋃ i, F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
        (h ⁻¹' {h p}) \ e '' aiU r ∧
      Pairwise (fun i j => Disjoint (F i).target (F j).target) ∧
      (∀ i, range (fun j : Fin 2 × Fin 2 => e (contact r j)) ∩
          (F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
        {F i (a₀ i, 0), F i (b₀ i, 0)}) ∧
      h ⁻¹' Icc (h p - eta) (h p + eta) ⊆ e '' aiU r ∪
        ⋃ i, F i '' (Icc (a i) (b i) ×ˢ Icc (-eta) eta) := by
  have xO : connectedComponentIn (h ⁻¹' {h p}) p = h ⁻¹' {h p} :=
    hconnected.connectedComponentIn rfl
  obtain ⟨a₀, b₀, w, F, hw, hab, hFs, hF, hFi, ju, agO,
      hdisj, rP, _⟩ :=
    mpG hh hunique e he0 hep he hei zF hr hrs
  change _ = connectedComponentIn (h ⁻¹' {h p}) p \ _ at agO
  rw [xO] at agO
  let a : Fin 2 → Real := fun i => a₀ i - w / 2
  let b : Fin 2 → Real := fun i => b₀ i + w / 2
  let V : Fin 2 → Set (Real × Real) :=
    fun i => Ioo (a i) (b i) ×ˢ Ioo (-w / 2) (w / 2)
  have asj (i : Fin 2) : V i ⊆ (F i).source := by
    intro z hz
    rw [hFs i]
    dsimp [V, a, b] at hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hVopen (i : Fin 2) : IsOpen (F i '' V i) :=
    (F i).isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (asj i)
  let O : Set S2 := e '' aiU r ∪ ⋃ i, F i '' V i
  have hO : IsOpen O :=
    (e.isOpen_image_of_subset_source (drY r)
      ((bJP r).trans hrs)).union (isOpen_iUnion hVopen)
  have aiS : h ⁻¹' {h p} ⊆ O := by
    intro q hq
    by_cases hqp : q ∈ e '' aiU r
    · exact Or.inl hqp
    · right
      obtain ⟨i, z, hz, heq⟩ := mem_iUnion.mp (agO.superset ⟨hq, hqp⟩)
      have ht : z.2 = 0 := hz.2
      refine mem_iUnion_of_mem i ⟨z, ?_, heq⟩
      dsimp [V, a, b]
      exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
        ⟨by linarith, by linarith⟩⟩
  obtain ⟨delta, hdelta, hcover⟩ :=
    Poincare.Topology.f2Q hh.continuous hO aiS
  let eta : Real := min delta (min (w / 2) epsilon) / 2
  have jh : 0 < eta := half_pos (lt_min hdelta (lt_min (half_pos hw) hepsilon))
  have afut : eta ≤ delta :=
    (half_le_self (le_min hdelta.le (le_min (half_pos hw).le hepsilon.le))).trans
      (min_le_left _ _)
  have afuu : eta < w / 2 :=
    (half_lt_self (lt_min hdelta (lt_min (half_pos hw) hepsilon))).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have mpH : eta < epsilon :=
    (half_lt_self (lt_min hdelta (lt_min (half_pos hw) hepsilon))).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a, b, a₀, b₀, eta, F, jh, mpH, ?_, ?_, hF, hFi,
    ju, agO, hdisj, rP, ?_⟩
  · intro i
    exact ⟨by dsimp [a]; linarith, hab i, by dsimp [b]; linarith⟩
  · intro i z hz
    rw [hFs i]
    dsimp [a, b] at hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  · intro q hq
    have hqO : q ∈ O := hcover ⟨by linarith [hq.1], by linarith [hq.2]⟩
    rcases hqO with hqp | hqs
    · exact Or.inl hqp
    · right
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hqs
      have c3b := ju i z (asj i hz)
      refine mem_iUnion_of_mem i ⟨z, ?_, rfl⟩
      exact ⟨⟨hz.1.1.le, hz.1.2.le⟩,
        ⟨by linarith [hq.1], by linarith [hq.2]⟩⟩
private theorem eYg : Qc Real ∞ toE2 := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 3)).contDiff
private theorem j5G (c : Real) : Qc Real ∞ (fun x => toE3 x c) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
  · exact contDiff_const
private theorem zxc
    (Q : Set E3) (hQ : Qj Q) {U : Set E3} (hU : IsOpen U)
    (hQU : Q ⊆ U) (B : Set E2) (hB : Qj B)
    (kO : Disjoint (toE2 '' (Q ∩ {y : E3 | y 2 = 0})) B) :
    ∃ (δ : Real) (C O : Set E2) (V : Set E3),
      0 < δ ∧ Qj C ∧ IsOpen O ∧ O ⊆ C ∧
      toE2 '' (Q ∩ {y : E3 | y 2 = 0}) ⊆ O ∧ Disjoint C B ∧
      (∀ t ∈ Icc (-δ) δ, ∀ x ∈ C, toE3 x t ∈ U) ∧
      (∀ y ∈ Q, y 2 ∈ Icc (-δ) δ → toE2 y ∈ O) ∧
      IsOpen V ∧ Q ⊆ V ∧
      ∀ t ∈ Icc (-δ) δ, ∀ x, toE3 x t ∈ V → x ∈ O := by
  have hz : Qh (fun y : E3 => y 2) :=
    (EuclideanSpace.proj (𝕜 := Real) (2 : Fin 3)).continuous
  let P : Set E2 := toE2 '' (Q ∩ {y : E3 | y 2 = 0})
  have hP : Qj P :=
    (hQ.inter_right (isClosed_eq hz continuous_const)).image eYg.continuous
  let A : Set E2 := (fun x => toE3 x 0) ⁻¹' U \ B
  have hA : IsOpen A := (hU.preimage (j5G 0).continuous).sdiff hB.isClosed
  have hPA : P ⊆ A := by
    rintro x ⟨y, ⟨hyQ, hy0⟩, rfl⟩
    have heq : toE3 (toE2 y) 0 = y := by
      ext i
      fin_cases i <;> simp_all [toE2, toE3]
    refine ⟨?_, fun hxB => Set.disjoint_left.mp kO ⟨y, ⟨hyQ, hy0⟩, rfl⟩ hxB⟩
    change toE3 (toE2 y) 0 ∈ U
    rw [heq]
    exact hQU hyQ
  obtain ⟨O, hO, hPO, hOA, hC⟩ := exists_open_between_and_isCompact_closure hP hA hPA
  let C : Set E2 := closure O
  have hCB : Disjoint C B := Set.disjoint_left.mpr (fun _ hx hy => (hOA hx).2 hy)
  have hlift : Qh (fun z : Real × E2 => toE3 z.2 z.1) := by
    apply ContDiff.continuous (n := ∞) (𝕜 := Real)
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff.comp contDiff_snd
    · exact contDiff_fst
  have agO : ({0} : Set Real) ×ˢ C ⊆ (fun z : Real × E2 => toE3 z.2 z.1) ⁻¹' U := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have ht0 : t = 0 := ht
    subst t
    exact (hOA hx).1
  obtain ⟨T, Z, hT, _, h0T, hCZ, hTZ⟩ := generalized_tube_lemma
    isCompact_singleton hC (hU.preimage hlift) agO
  obtain ⟨ρ, hρ, hρT⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds (h0T rfl))
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  obtain ⟨d, hd, sW⟩ :=
    Poincare.Topology.f2Q
      (h := fun q : Q => (q : E3) 2)
      (hz.comp continuous_subtype_val) (hO.preimage (eYg.continuous.comp continuous_subtype_val))
      (c := 0) (by
        intro y hy
        exact hPO ⟨(y : E3), ⟨y.property, hy⟩, rfl⟩)
  let δ : Real := min d (ρ / 2)
  have hδ : 0 < δ := lt_min hd (half_pos hρ)
  have hδd : δ ≤ d := min_le_left _ _
  have hδρ : δ ≤ ρ / 2 := min_le_right _ _
  have iJ (y : E3) (hy : y ∈ Q) (ht : y 2 ∈ Icc (-δ) δ) : toE2 y ∈ O := by
    exact sW (a := ⟨y, hy⟩) ⟨by change 0 - d ≤ y 2; linarith [ht.1],
      by change y 2 ≤ 0 + d; linarith [ht.2]⟩
  let V : Set E3 := toE2 ⁻¹' O ∪ {y | δ < |y 2|}
  have hV : IsOpen V :=
    (hO.preimage eYg.continuous).union (isOpen_lt continuous_const hz.abs)
  refine ⟨δ, C, O, V, hδ, hC, hO, subset_closure, hPO, hCB, ?_, iJ, hV, ?_, ?_⟩
  · intro t ht x hx
    apply hTZ (a := (t, x)) ⟨hρT ?_, hCZ hx⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro y hy
    by_cases ht : y 2 ∈ Icc (-δ) δ
    · exact Or.inl (iJ y hy ht)
    · exact Or.inr (lt_of_not_ge (fun h => ht (abs_le.mp h)))
  · intro t ht x hx
    rcases hx with hx | hx
    · have heq : toE2 (toE3 x t) = x := by ext i; fin_cases i <;> rfl
      simpa only [mem_preimage, heq] using hx
    · exact False.elim ((not_lt_of_ge (abs_le.mpr ht)) hx)
private theorem zxd
    (G : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (F : OpenPartialHomeomorph (Real × Real) S2)
    (hF : ContMDiffOn IR2 (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) IR2 ∞ F.symm F.target)
    (H : Real → Real)
    (ju : ∀ z ∈ F.source, G (F z) 2 = H z.2) :
    let μ : Real × Real → E2 := fun z => toE2 (G (F (z.2, z.1)))
    ContDiffOn Real ∞ μ (Prod.swap ⁻¹' F.source) ∧
      (∀ t : Real, InjOn (fun s => μ (t, s)) {s | (s, t) ∈ F.source}) ∧
      ∀ t s : Real, (s, t) ∈ F.source → deriv (fun y => μ (t, y)) s ≠ 0 := by
  dsimp only
  let g : S2 → E3 := fun p => G p
  have hg : ContMDiff (𝓡 2) (𝓡 3) ∞ g :=
    G.contMDiff.comp (contMDiff_coe_sphere (n := 2) (m := ∞) (E := E3))
  have hgd (p : S2) : Injective (mfderiv (𝓡 2) (𝓡 3) g p) := by
    rw [show g = G ∘ (Subtype.val : S2 → E3) from rfl,
      mfderiv_comp p (G.contMDiff.mdifferentiable (by simp) (p : E3))
        ((contMDiff_coe_sphere (n := 2) (m := ∞) (E := E3) p).mdifferentiableAt (by simp))]
    apply (G.mfderivToContinuousLinearEquiv (by simp) (p : E3)).injective.comp
    convert! injective_mvfderiv_subtypeVal_sphere p
  have hμ : ContDiffOn Real ∞ (fun z : Real × Real => toE2 (G (F (z.2, z.1))))
      (Prod.swap ⁻¹' F.source) := by
    apply ((eYg.contMDiff.comp hg).comp_contMDiffOn hF).contDiffOn.comp
      (contDiff_snd.prodMk contDiff_fst).contDiffOn
    intro z hz
    exact hz
  refine ⟨hμ, ?_, ?_⟩
  · intro t s hs u hu heq
    have kL : G (F (s, t)) = G (F (u, t)) := by
      ext i
      fin_cases i
      · exact congrArg (fun x : E2 => x 0) heq
      · exact congrArg (fun x : E2 => x 1) heq
      · exact (ju (s, t) hs).trans (ju (u, t) hu).symm
    exact congrArg Prod.fst (F.injOn hs hu (Subtype.ext (G.injective kL)))
  · intro t s hs
    let k : Real → S2 := fun y => F (y, t)
    have hpair : ContMDiff IR IR2 ∞ (fun y : Real => (y, t)) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    have hpd : HasFDerivAt (fun y : Real => (y, t))
        (ContinuousLinearMap.inl Real Real Real) s :=
      (hasFDerivAt_id s).prodMk (hasFDerivAt_const t s)
    have mpI : Injective (mfderiv IR IR2 (fun y : Real => (y, t)) s) := by
      rw [mfderiv_eq_fderiv, hpd.fderiv]
      intro x y hxy
      exact congrArg Prod.fst hxy
    have hk : ContMDiffAt IR (𝓡 2) ∞ k s :=
      (hF.contMDiffAt (F.open_source.mem_nhds hs)).comp s (hpair s)
    have hFD : F.MDifferentiable IR2 (𝓡 2) :=
      ⟨hF.mdifferentiableOn (by simp), hFi.mdifferentiableOn (by simp)⟩
    have hkd : Injective (mfderiv IR (𝓡 2) k s) := by
      change Injective (mfderiv IR (𝓡 2) (F ∘ fun y : Real => (y, t)) s)
      rw [mfderiv_comp s (hFD.mdifferentiableAt hs) (hpair.mdifferentiable (by simp) s)]
      exact (hFD.mfderiv_bijective hs).1.comp mpI
    have kL : Injective (fderiv Real (g ∘ k) s) := by
      rw [← mfderiv_eq_fderiv,
        mfderiv_comp s (hg.mdifferentiable (by simp) (k s)) (hk.mdifferentiableAt (by simp))]
      exact (hgd (k s)).comp hkd
    let q : Real → E2 := fun y => toE2 (G (F (y, t)))
    have aVd : ContDiffAt Real ∞ q s :=
      (eYg.contMDiff.contMDiffAt.comp s (hg.contMDiffAt.comp s hk)).contDiffAt
    have hq : DifferentiableAt Real q s := aVd.differentiableAt (by simp)
    have iJ : ∀ᶠ y in 𝓝 s, (y, t) ∈ F.source :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (F.open_source.mem_nhds hs)
    have heq : g ∘ k =ᶠ[𝓝 s] (fun y => toE3 (q y) (H t)) := by
      filter_upwards [iJ] with y hy
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact ju (y, t) hy
    have hd : HasDerivAt (fun y => toE3 (q y) (H t))
        (fderiv Real (fun x => toE3 x (H t)) (q s) (deriv q s)) s :=
      (((j5G (H t)).differentiable (by simp) (q s)).hasFDerivAt).comp_hasDerivAt
        s hq.hasDerivAt
    intro hz
    have hzero : deriv (g ∘ k) s = 0 := by
      rw [heq.deriv_eq, hd.deriv]
      change (fderiv Real (fun x => toE3 x (H t)) (q s)) (deriv q s) = 0
      rw [show deriv q s = 0 from hz, map_zero]
    have h10 : (1 : Real) = 0 := kL (by
      simpa only [map_zero, fderiv_apply_one_eq_deriv] using hzero)
    exact one_ne_zero h10
private theorem zxe
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {l u η ε : Real} (hη : 0 < η) (hε : 0 < ε)
    (μ : Real × Real → E) {W : Set (Real × Real)} (hW : IsOpen W)
    (afm : Icc (-η) η ×ˢ Icc (l - ε) (u + ε) ⊆ W)
    (hμ : ContDiffOn Real ∞ μ W)
    (j5I : ∀ t ∈ Icc (-η) η,
      InjOn (fun s => μ (t, s)) (Icc (l - ε) (u + ε)))
    (j5J : ∀ t ∈ Icc (-η) η, ∀ s ∈ Icc (l - ε) (u + ε),
      deriv (fun y => μ (t, y)) s ≠ 0)
    (R : Real → Diffeomorph 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞)
    (hR : ContDiff Real ∞ (fun z : Real × Real => R z.1 z.2))
    (aFu : ∀ s, R 0 s = s) :
    let ν : Real × Real → E := fun z => μ (z.1, R z.1 z.2)
    ∃ δ : Real, 0 < δ ∧ δ < η ∧ ∃ W' : Set (Real × Real),
      IsOpen W' ∧ Icc (-δ) δ ×ˢ Icc l u ⊆ W' ∧
      ContDiffOn Real ∞ ν W' ∧
      (∀ t ∈ Icc (-δ) δ, InjOn (fun s => ν (t, s)) (Icc l u)) ∧
      (∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc l u,
        deriv (fun y => ν (t, y)) s ≠ 0) ∧
      (∀ s, ν (0, s) = μ (0, s)) ∧
      ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc l u, R t s ∈ Ioo (l - ε) (u + ε) := by
  dsimp only
  have ae3 : ∀ᶠ t in 𝓝 (0 : Real), ∀ s ∈ Icc l u,
      R t s ∈ Ioo (l - ε) (u + ε) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    apply hR.continuous.continuousAt.eventually
    apply isOpen_Ioo.mem_nhds
    change R 0 s ∈ Ioo (l - ε) (u + ε)
    rw [aFu s]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨ρ, hρ, cKt⟩ := Metric.mem_nhds_iff.mp ae3
  let δ := min (η / 2) (ρ / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδη : δ < η := (min_le_left _ _).trans_lt (by linarith)
  have htime (t : Real) (ht : t ∈ Icc (-δ) δ) : t ∈ Icc (-η) η :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hrange (t : Real) (ht : t ∈ Icc (-δ) δ) (s : Real) (hs : s ∈ Icc l u) :
      R t s ∈ Ioo (l - ε) (u + ε) := by
    apply cKt (show t ∈ ball (0 : Real) ρ from ?_) s hs
    have hdρ := min_le_right (η / 2) (ρ / 2)
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let T : Real × Real → Real × Real := fun z => (z.1, R z.1 z.2)
  have hT : ContDiff Real ∞ T := contDiff_fst.prodMk hR
  let W' : Set (Real × Real) := T ⁻¹' W
  have hW' : IsOpen W' := hW.preimage hT.continuous
  have hν : ContDiffOn Real ∞ (fun z => μ (z.1, R z.1 z.2)) W' :=
    hμ.comp hT.contDiffOn (fun _ hz => hz)
  refine ⟨δ, hδ, hδη, W', hW', ?_, hν, ?_, ?_, ?_, hrange⟩
  · intro z hz
    exact afm ⟨htime z.1 hz.1, Ioo_subset_Icc_self (hrange z.1 hz.1 z.2 hz.2)⟩
  · intro t ht s hs y hy heq
    apply (R t).injective
    exact j5I t (htime t ht)
      (Ioo_subset_Icc_self (hrange t ht s hs))
      (Ioo_subset_Icc_self (hrange t ht y hy)) heq
  · intro t ht s hs
    have b6h : DifferentiableAt Real (R t) s := (R t).contDiff.differentiable (by simp) s
    have zxf : DifferentiableAt Real (fun y => μ (t, y)) (R t s) :=
      ((hμ.contDiffAt (hW.mem_nhds
        (afm ⟨htime t ht, Ioo_subset_Icc_self (hrange t ht s hs)⟩))).comp (R t s)
        ((contDiff_const.prodMk contDiff_id).contDiffAt)).differentiableAt (by simp)
    have hd : HasDerivAt (fun y => μ (t, R t y))
        (deriv (R t) s • deriv (fun y => μ (t, y)) (R t s)) s :=
      zxf.hasDerivAt.scomp s b6h.hasDerivAt
    rw [hd.deriv]
    exact smul_ne_zero
      (Poincare.Manifold.kG.qo3 (R t) s)
      (j5J t (htime t ht) (R t s) (Ioo_subset_Icc_self (hrange t ht s hs)))
  · intro s
    rw [aFu s]
private theorem zxg
    (G : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞) (p₀ : S2)
    (F : OpenPartialHomeomorph (Real × Real) S2)
    (hF : ContMDiffOn 𝓘(Real, Real × Real) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) 𝓘(Real, Real × Real) ∞ F.symm F.target)
    (ju : ∀ z ∈ F.source, G (F z) 2 = z.2)
    (l l₁ u₁ u : Real) {ε : Real} (hε : 0 < ε)
    (gNK : ∀ s ∈ Icc (l - ε) (u + ε), (s, 0) ∈ F.source)
    (g : S2 → E3) (U : Set E3)
    (agh : (G '' sphere (0 : E3) 1) ∩ U = range g ∩ U)
    (y : Real × Real → E3) {W : Set (Real × Real)} (hW : IsOpen W)
    (hy : ContDiffOn Real ∞ y W)
    (ezy : MapsTo y W (range g)) (hyU : MapsTo y W U)
    (bL5 : ∀ z ∈ W, y z 2 = z.1)
    (f2P : ∀ z ∈ W, toE2 (y z) = toE2 (y (0, z.2)))
    (χ : Real → Real) (hχ : ContDiff Real ∞ χ) (hχc : HasCompactSupport χ)
    (qo4 : ∀ s ∈ Icc l l₁ ∪ Icc u₁ u, χ s = 1)
    (aRb : ∀ s ∈ tsupport χ, (0, s) ∈ W)
    (hsource : ∀ s ∈ tsupport χ, (s, 0) ∈ F.source)
    (agO : ∀ s ∈ tsupport χ, y (0, s) = G (F (s, 0))) :
    ∃ δ : Real, 0 < δ ∧
      ∃ R : Real → Diffeomorph 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞,
        (∀ s, R 0 s = s) ∧
        ContDiff Real ∞ (fun z : Real × Real => R z.1 z.2) ∧
        ContDiff Real ∞ (fun z : Real × Real => (R z.1).symm z.2) ∧
        (∀ t s, s ∉ tsupport χ → R t s = s) ∧
        let μ : Real × Real → E2 := fun z => toE2 (G (F (R z.1 z.2, z.1)))
        ∃ V : Set (Real × Real), IsOpen V ∧ Icc (-δ) δ ×ˢ Icc l u ⊆ V ∧
          ContDiffOn Real ∞ μ V ∧
          (∀ t ∈ Icc (-δ) δ, InjOn (fun s => μ (t, s)) (Icc l u)) ∧
          (∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc l u,
            deriv (fun a => μ (t, a)) s ≠ 0) ∧
          (∀ s, μ (0, s) = toE2 (G (F (s, 0)))) ∧
          (∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc l u, (R t s, t) ∈ F.source) ∧
          (∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc l l₁ ∪ Icc u₁ u,
            μ (t, s) = μ (0, s)) ∧
          ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc l l₁ ∪ Icc u₁ u,
            G (F (R t s, t)) = y (t, s) := by
  obtain ⟨r, hr, R, aFu, hR, bOY, bfi, j5F⟩ :=
    zw5
      G p₀ F hFi ju g U agh y hW hy ezy hyU bL5 f2P
      χ hχ hχc aRb hsource agO
  have ae3 : ∀ᶠ t in 𝓝 (0 : Real), ∀ s ∈ Icc (l - ε) (u + ε),
      (s, t) ∈ F.source := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    apply (continuous_snd.prodMk continuous_fst).continuousAt.eventually
    exact F.open_source.mem_nhds (gNK s hs)
  obtain ⟨ρ, hρ, cKt⟩ := Metric.mem_nhds_iff.mp ae3
  let η : Real := ρ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have afm : Icc (-η) η ×ˢ Icc (l - ε) (u + ε) ⊆ Prod.swap ⁻¹' F.source := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    apply cKt (show t ∈ ball (0 : Real) ρ from ?_) s hs
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    dsimp [η] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hμ, hinj, hder⟩ := zxd G F hF hFi id ju
  obtain ⟨d, hd, hdη, V, hV, mpJ, hν, zxh, zxi, jtS, hrange⟩ :=
    zxe hη hε
      (fun z : Real × Real => toE2 (G (F (z.2, z.1))))
      (F.open_source.preimage continuous_swap) afm hμ
      (fun t ht => (hinj t).mono (fun s hs => afm
        (show (t, s) ∈ Icc (-η) η ×ˢ Icc (l - ε) (u + ε) from ⟨ht, hs⟩)))
      (fun t ht s hs => hder t s (afm
        (show (t, s) ∈ Icc (-η) η ×ˢ Icc (l - ε) (u + ε) from ⟨ht, hs⟩))) R hR aFu
  let δ := min d r
  have hδ : 0 < δ := lt_min hd hr
  have hδd : δ ≤ d := min_le_left _ _
  have hδr : δ ≤ r := min_le_right _ _
  have htime {t : Real} (ht : t ∈ Icc (-δ) δ) : t ∈ Icc (-d) d :=
    ⟨by linarith [ht.1], ht.2.trans hδd⟩
  have qo5 {t : Real} (ht : t ∈ Icc (-δ) δ) : t ∈ Icc (-r) r :=
    ⟨by linarith [ht.1], ht.2.trans hδr⟩
  refine ⟨δ, hδ, R, aFu, hR, bOY, bfi, V, hV, ?_, hν,
    fun t ht => zxh t (htime ht), fun t ht => zxi t (htime ht), jtS, ?_, ?_, ?_⟩
  · intro z hz
    exact mpJ ⟨htime hz.1, hz.2⟩
  · intro t ht s hs
    change (t, R t s) ∈ Prod.swap ⁻¹' F.source
    apply afm
    refine ⟨?_, Ioo_subset_Icc_self (hrange t (htime ht) s hs)⟩
    exact ⟨by linarith [(htime ht).1], (htime ht).2.trans hdη.le⟩
  · intro t ht s hs
    simpa only [aFu] using (j5F t (qo5 ht) s (qo4 s hs)).2
  · intro t ht s hs
    exact (j5F t (qo5 ht) s (qo4 s hs)).1
end zxa
section zxj
open ahp Filter
open scoped _root_.Topology
set_option backward.isDefEq.respectTransparency false
private theorem qo6
    (g : S2 → E3) (hg : Qh g) (hginj : Function.Injective g)
    {Z U : Set E3} (hU : IsOpen U)
    (agh : range g ∩ U = Z ∩ U)
    (F : Qa (Real × Real) S2)
    {a b eta : Real} (jh : 0 < eta)
    (hsource : Ioo a b ×ˢ Ioo (-eta) eta ⊆ F.source)
    (ju : ∀ z ∈ Ioo a b ×ˢ Ioo (-eta) eta, g (F z) 2 = z.2)
    (gamma : Real → E3) {N₀ : Set Real} (hN₀ : IsOpen N₀)
    (kN : Qm gamma N₀)
    (fqP : MapsTo gamma N₀ Z)
    (ezz : ∀ s ∈ N₀, gamma s 2 = 0)
    {s₀ a₀ : Real} (hs₀ : s₀ ∈ N₀) (ha₀ : a₀ ∈ Ioo a b)
    (kS : gamma s₀ = g (F (a₀, 0))) (zxk : gamma s₀ ∈ U) :
    ∃ N : Set Real, IsOpen N ∧ s₀ ∈ N ∧ N ⊆ N₀ ∧
      gamma '' N ⊆ (fun s => g (F (s, 0))) '' Ioo a b ∧ gamma '' N ⊆ U := by
  let R : Set (Real × Real) := Ioo a b ×ˢ Ioo (-eta) eta
  let V : Set S2 := F '' R
  have hV : IsOpen V := F.isOpen_image_of_subset_source
    (isOpen_Ioo.prod isOpen_Ioo) hsource
  have hclosed : IsClosed (g '' Vᶜ) := (hV.isClosed_compl.isCompact.image hg).isClosed
  let O : Set E3 := U ∩ (g '' Vᶜ)ᶜ
  have hO : IsOpen O := hU.inter hclosed.isOpen_compl
  have iG0 : gamma s₀ ∈ O := by
    refine ⟨zxk, ?_⟩
    rintro ⟨q, hq, heq⟩
    rw [kS] at heq
    have hqeq : q = F (a₀, 0) := hginj heq
    apply hq
    rw [hqeq]
    exact ⟨(a₀, 0), ⟨ha₀, by constructor <;> linarith⟩, rfl⟩
  let N : Set Real := N₀ ∩ gamma ⁻¹' O
  refine ⟨N, kN.isOpen_inter_preimage hN₀ hO,
    ⟨hs₀, iG0⟩, inter_subset_left, ?_, ?_⟩
  · rintro y ⟨s, hs, rfl⟩
    have adD : gamma s ∈ range g ∩ U := by
      rw [agh]
      exact ⟨fqP hs.1, hs.2.1⟩
    obtain ⟨q, hq⟩ := adD.1
    have hqV : q ∈ V := by
      by_contra hn
      exact hs.2.2 ⟨q, hn, hq⟩
    obtain ⟨⟨u, t⟩, hut, rfl⟩ := hqV
    have ht : t = 0 := by
      calc
        t = g (F (u, t)) 2 := (ju (u, t) hut).symm
        _ = gamma s 2 := congrArg (fun y : E3 => y 2) hq
        _ = 0 := ezz s hs.1
    subst t
    exact ⟨u, hut.1, hq⟩
  · rintro y ⟨s, hs, rfl⟩
    exact hs.2.1
private theorem zxl
    (g : S2 → E3) (hg : Qh g) (hginj : Function.Injective g)
    {Z U : Set E3} (hU : IsOpen U) (agh : range g ∩ U = Z ∩ U)
    (F : Fin 2 → Qa (Real × Real) S2)
    (a b : Fin 2 → Real) {eta : Real} (jh : 0 < eta)
    (hsource : ∀ i, Ioo (a i) (b i) ×ˢ Ioo (-eta) eta ⊆ (F i).source)
    (ju : ∀ i z, z ∈ Ioo (a i) (b i) ×ˢ Ioo (-eta) eta →
      g (F i z) 2 = z.2)
    (gamma : Real → E3) {l a₀ b₀ u : Real}
    (qo7 : l < a₀) (fqQ : a₀ < b₀) (qo8 : b₀ < u)
    (kN : Qm gamma (Ioo l u))
    (fqP : MapsTo gamma (Ioo l u) Z)
    (ezz : ∀ s ∈ Ioo l u, gamma s 2 = 0)
    (j₀ j₁ : Fin 2) (q₀ q₁ : Real)
    (hq₀ : q₀ ∈ Ioo (a j₀) (b j₀)) (hq₁ : q₁ ∈ Ioo (a j₁) (b j₁))
    (aWG : gamma a₀ = g (F j₀ (q₀, 0)))
    (a4L : gamma b₀ = g (F j₁ (q₁, 0)))
    (f2R : gamma a₀ ∈ U) (f2S : gamma b₀ ∈ U) :
    ∃ N : Set Real, IsOpen N ∧ a₀ ∈ N ∧ b₀ ∈ N ∧ N ⊆ Ioo l u ∧
      gamma '' N ⊆ ⋃ i, (fun s => g (F i (s, 0))) '' Icc (a i) (b i) ∧
      gamma '' N ⊆ U := by
  obtain ⟨N₀, hN₀, zxm, zxn, zxo, zxp⟩ :=
    qo6 g hg hginj hU agh (F j₀)
      jh (hsource j₀) (ju j₀) gamma isOpen_Ioo kN fqP ezz
      ⟨qo7, fqQ.trans qo8⟩ hq₀ aWG f2R
  obtain ⟨N₁, hN₁, zxq, zxr, zxs, zxt⟩ :=
    qo6 g hg hginj hU agh (F j₁)
      jh (hsource j₁) (ju j₁) gamma isOpen_Ioo kN fqP ezz
      ⟨qo7.trans fqQ, qo8⟩ hq₁ a4L f2S
  refine ⟨N₀ ∪ N₁, hN₀.union hN₁, Or.inl zxm, Or.inr zxq,
    union_subset zxn zxr, ?_, ?_⟩
  · rintro y ⟨s, hs, rfl⟩
    rcases hs with hs | hs
    · obtain ⟨q, hq, heq⟩ := zxo (mem_image_of_mem gamma hs)
      exact mem_iUnion_of_mem j₀ ⟨q, Ioo_subset_Icc_self hq, heq⟩
    · obtain ⟨q, hq, heq⟩ := zxs (mem_image_of_mem gamma hs)
      exact mem_iUnion_of_mem j₁ ⟨q, Ioo_subset_Icc_self hq, heq⟩
  · rintro y ⟨s, hs, rfl⟩
    rcases hs with hs | hs
    · exact zxp (mem_image_of_mem gamma hs)
    · exact zxt (mem_image_of_mem gamma hs)
private theorem zxu
    {K N : Set Real} (hK : IsCompact K) (hN : IsOpen N) (hKN : K ⊆ N)
    (gamma : Real → E3) (kN : ContDiffOn Real ∞ gamma N)
    (ezz : ∀ s ∈ N, gamma s 2 = 0)
    (g : S2 → E3) (F : Fin 2 → Real × Real → S2)
    (a b : Fin 2 → Real) (D : E3 → E3)
    {eta : Real} (jh : 0 < eta)
    (hcover : gamma '' N ⊆
      ⋃ i, (fun s => g (F i (s, 0))) '' Icc (a i) (b i))
    (hflat : ∀ i s, s ∈ Icc (a i) (b i) → ∀ t ∈ Ioo (-eta) eta,
      D (g (F i (s, t))) =
        g (F i (s, 0)) + t • (EuclideanSpace.single 2 1 : E3))
    {U : Set E3} (hU : IsOpen U) (ckl : gamma '' K ⊆ U) :
    let y : Real × Real → E3 :=
      fun z => gamma z.2 + z.1 • (EuclideanSpace.single 2 1 : E3)
    ∃ (delta : Real) (W : Set (Real × Real)),
      0 < delta ∧ delta < eta ∧ IsOpen W ∧ Icc (-delta) delta ×ˢ K ⊆ W ∧
      W ⊆ Ioo (-eta) eta ×ˢ N ∧
      ContDiffOn Real ∞ y W ∧ MapsTo y W (range (D ∘ g) ∩ U) ∧
      (∀ z ∈ W, y z 2 = z.1) ∧
      (∀ z ∈ W, Saddle.toE2 (y z) = Saddle.toE2 (gamma z.2)) ∧
      (∀ z ∈ W, Saddle.toE2 (y z) = Saddle.toE2 (y (0, z.2))) := by
  let y : Real × Real → E3 :=
    fun z => gamma z.2 + z.1 • (EuclideanSpace.single 2 1 : E3)
  change ∃ (delta : Real) (W : Set (Real × Real)), _
  let B : Set (Real × Real) := Ioo (-eta) eta ×ˢ N
  have hB : IsOpen B := isOpen_Ioo.prod hN
  have hy : ContDiffOn Real ∞ y B :=
    (kN.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)).add
      (contDiff_fst.smul contDiff_const).contDiffOn
  let W : Set (Real × Real) := B ∩ y ⁻¹' U
  have hW : IsOpen W := hy.continuousOn.isOpen_inter_preimage hB hU
  have agO : ({0} : Set Real) ×ˢ K ⊆ W := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have ht0 : t = 0 := ht
    subst t
    exact ⟨⟨⟨by linarith, jh⟩, hKN hs⟩,
      by simpa [y] using ckl (mem_image_of_mem gamma hs)⟩
  obtain ⟨V, O, hV, _, h0V, hKO, hVO⟩ :=
    generalized_tube_lemma isCompact_singleton hK hW agO
  obtain ⟨l, u, hlu, ahM⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds (h0V rfl))
  let delta : Real := min eta (min (-l) u) / 2
  have hmin : 0 < min eta (min (-l) u) :=
    lt_min jh (lt_min (by linarith [hlu.1]) hlu.2)
  have hdelta : 0 < delta := half_pos hmin
  have bHO : delta < eta := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hdl : delta < -l := (half_lt_self hmin).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hdu : delta < u := (half_lt_self hmin).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have afm : Icc (-delta) delta ×ˢ K ⊆ W := by
    intro z hz
    exact hVO ⟨ahM ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hKO hz.2⟩
  have aJ1 (z : Real × Real) :
      Saddle.toE2 (y z) = Saddle.toE2 (gamma z.2) := by
    ext i
    fin_cases i <;> simp [Saddle.toE2, y]
  refine ⟨delta, W, hdelta, bHO, hW, afm, inter_subset_left,
    hy.mono inter_subset_left, ?_, ?_, fun z _ => aJ1 z, ?_⟩
  · intro z hz
    refine ⟨?_, hz.2⟩
    obtain ⟨i, s, hs, heq⟩ := mem_iUnion.mp
      (hcover (mem_image_of_mem gamma hz.1.2))
    change g (F i (s, 0)) = gamma z.2 at heq
    refine ⟨F i (s, z.1), ?_⟩
    change D (g (F i (s, z.1))) = gamma z.2 + z.1 • _
    rw [hflat i s hs z.1 hz.1.1, heq]
  · intro z hz
    simp [ezz z.2 hz.1.2]
  · intro z hz
    simpa [y] using aJ1 z
private theorem zxv
    {a a₀ b₀ b : Real} (gzq : a < a₀) (fqQ : a₀ < b₀) (qo9 : b₀ < b)
    {N : Set Real} (hN : IsOpen N) (j5K : a₀ ∈ N) (j5L : b₀ ∈ N) :
    ∃ (l l₀ l₁ u₁ u₀ u : Real) (χ : Real → Real),
      (a < l ∧ l < l₀ ∧ l₀ < a₀ ∧ a₀ < l₁ ∧ l₁ < u₁ ∧
        u₁ < b₀ ∧ b₀ < u₀ ∧ u₀ < u ∧ u < b) ∧
      Icc l l₁ ∪ Icc u₁ u ⊆ N ∧
      Qc Real ∞ χ ∧ Qn χ ∧
      tsupport χ ⊆ N ∩ Ioo a b ∧
      (∀ s, χ s ∈ Icc 0 1) ∧
      (∀ s ∈ Icc l l₁ ∪ Icc u₁ u, χ s = 1) := by
  let m : Real := (a₀ + b₀) / 2
  have qpa : a₀ < m := by dsimp [m]; linarith
  have qpb : m < b₀ := by dsimp [m]; linarith
  obtain ⟨r, hr, aQe⟩ := Metric.mem_nhds_iff.mp
    ((hN.inter isOpen_Ioo).mem_nhds
      (show a₀ ∈ N ∩ Ioo a m from ⟨j5K, gzq, qpa⟩))
  obtain ⟨q, hq, d9K⟩ := Metric.mem_nhds_iff.mp
    ((hN.inter isOpen_Ioo).mem_nhds
      (show b₀ ∈ N ∩ Ioo m b from ⟨j5L, qpb, qo9⟩))
  let l : Real := a₀ - r / 2
  let l₀ : Real := a₀ - r / 4
  let l₁ : Real := a₀ + r / 2
  let u₁ : Real := b₀ - q / 2
  let u₀ : Real := b₀ + q / 4
  let u : Real := b₀ + q / 2
  have hleft : Icc l l₁ ⊆ N ∩ Ioo a m := by
    intro s hs
    apply aQe
    rw [mem_ball, Real.dist_eq, abs_lt]
    dsimp [l, l₁] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hright : Icc u₁ u ⊆ N ∩ Ioo m b := by
    intro s hs
    apply d9K
    rw [mem_ball, Real.dist_eq, abs_lt]
    dsimp [u₁, u] at hs
    constructor <;> linarith [hs.1, hs.2]
  have qpc : l ≤ l₁ := by dsimp [l, l₁]; linarith
  have qpd : u₁ ≤ u := by dsimp [u₁, u]; linarith
  have hl : a < l := (hleft ⟨le_rfl, qpc⟩).2.1
  have hl₁ : l₁ < m := (hleft ⟨qpc, le_rfl⟩).2.2
  have hu₁ : m < u₁ := (hright ⟨le_rfl, qpd⟩).2.1
  have hu : u < b := (hright ⟨qpd, le_rfl⟩).2.2
  let K : Set Real := Icc l l₁ ∪ Icc u₁ u
  have hK : Qj K := isCompact_Icc.union isCompact_Icc
  have hKU : K ⊆ N ∩ Ioo a b := by
    intro s hs
    rcases hs with hs | hs
    · obtain ⟨hsN, hsa, hsm⟩ := hleft hs
      exact ⟨hsN, hsa, hsm.trans (qpb.trans qo9)⟩
    · obtain ⟨hsN, hms, hsb⟩ := hright hs
      exact ⟨hsN, (gzq.trans qpa).trans hms, hsb⟩
  obtain ⟨χ, hχ, b8R, bZE, bn7, awy, _⟩ :=
    Poincare.Manifold.fCm 𝓘(Real, Real)
      hK (hN.inter isOpen_Ioo) hKU
  refine ⟨l, l₀, l₁, u₁, u₀, u, χ, ?_,
    hKU.trans inter_subset_left, hχ.contDiff, b8R, bZE, bn7, ?_⟩
  · refine ⟨hl, ?_, ?_, ?_, hl₁.trans hu₁, ?_, ?_, ?_, hu⟩ <;>
      dsimp [l, l₀, l₁, u₁, u₀, u] <;> linarith
  · intro s hs
    exact awy.self_of_nhdsSet s hs
private theorem zxw
    (g : S2 → E3) (hg : Continuous g) (hginj : Function.Injective g)
    {Z U : Set E3} (hU : IsOpen U) (agh : range g ∩ U = Z ∩ U)
    (F : Fin 2 → OpenPartialHomeomorph (Real × Real) S2)
    (a b : Fin 2 → Real) {eta : Real} (jh : 0 < eta)
    (hsource : ∀ i, Ioo (a i) (b i) ×ˢ Ioo (-eta) eta ⊆ (F i).source)
    (ju : ∀ i z, z ∈ Ioo (a i) (b i) ×ˢ Ioo (-eta) eta →
      g (F i z) 2 = z.2)
    (gamma : Real → E3) {v a₀ b₀ w : Real}
    (j5M : v < a₀) (fqQ : a₀ < b₀) (j5N : b₀ < w)
    (kN : ContDiffOn Real ∞ gamma (Ioo v w))
    (fqP : MapsTo gamma (Ioo v w) Z)
    (ezz : ∀ s ∈ Ioo v w, gamma s 2 = 0)
    (j₀ j₁ : Fin 2) (q₀ q₁ : Real)
    (hq₀ : q₀ ∈ Ioo (a j₀) (b j₀)) (hq₁ : q₁ ∈ Ioo (a j₁) (b j₁))
    (aWG : gamma a₀ = g (F j₀ (q₀, 0)))
    (a4L : gamma b₀ = g (F j₁ (q₁, 0)))
    (f2R : gamma a₀ ∈ U) (f2S : gamma b₀ ∈ U)
    (D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (asP : ∀ x : E3, x 2 = 0 → D x = x)
    (hflat : ∀ i s, s ∈ Icc (a i) (b i) → ∀ t ∈ Ioo (-eta) eta,
      D (g (F i (s, t))) =
        g (F i (s, 0)) + t • (EuclideanSpace.single 2 1 : E3)) :
    let y : Real × Real → E3 :=
      fun z => gamma z.2 + z.1 • (EuclideanSpace.single 2 1 : E3)
    ∃ (N : Set Real) (l l₀ l₁ u₁ u₀ u : Real) (χ : Real → Real)
        (delta : Real) (W : Set (Real × Real)),
      IsOpen N ∧ a₀ ∈ N ∧ b₀ ∈ N ∧ N ⊆ Ioo v w ∧
      (gamma '' N ⊆ ⋃ i, (fun s => g (F i (s, 0))) '' Icc (a i) (b i)) ∧
      gamma '' N ⊆ U ∧
      (v < l ∧ l < l₀ ∧ l₀ < a₀ ∧ a₀ < l₁ ∧ l₁ < u₁ ∧
        u₁ < b₀ ∧ b₀ < u₀ ∧ u₀ < u ∧ u < w) ∧
      Icc l l₁ ∪ Icc u₁ u ⊆ N ∧
      ContDiff Real ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ N ∩ Ioo v w ∧
      (∀ s, χ s ∈ Icc 0 1) ∧
      (∀ s ∈ Icc l l₁ ∪ Icc u₁ u, χ s = 1) ∧
      0 < delta ∧ delta < eta ∧ IsOpen W ∧
      Icc (-delta) delta ×ˢ tsupport χ ⊆ W ∧ W ⊆ Ioo (-eta) eta ×ˢ N ∧
      ContDiffOn Real ∞ y W ∧ MapsTo y W (range (D ∘ g) ∩ (D '' U)) ∧
      (∀ z ∈ W, y z 2 = z.1) ∧
      (∀ z ∈ W, Saddle.toE2 (y z) = Saddle.toE2 (y (0, z.2))) := by
  obtain ⟨N, hN, j5K, j5L, bqs, dqw, hNU⟩ :=
    zxl g hg hginj hU agh F a b jh
      hsource ju gamma j5M fqQ j5N kN.continuousOn fqP
      ezz j₀ j₁ q₀ q₁ hq₀ hq₁ aWG a4L f2R f2S
  obtain ⟨l, l₀, l₁, u₁, u₀, u, χ, hchain, rP, hχ, b8R,
      bZE, bn7, awy⟩ :=
    zxv j5M fqQ j5N hN j5K j5L
  have hDU : IsOpen (D '' U) := D.toHomeomorph.isOpenMap U hU
  have zxx : gamma '' tsupport χ ⊆ D '' U := by
    rintro x ⟨s, hs, rfl⟩
    exact ⟨gamma s, hNU (mem_image_of_mem gamma (bZE hs).1),
      asP _ (ezz s (bZE hs).2)⟩
  obtain ⟨delta, W, hdelta, bHO, hW, afm, hWsub, hy, ezy,
      bL5, _, f2P⟩ :=
    zxu b8R.isCompact hN
      (fun s hs => (bZE hs).1) gamma (kN.mono bqs)
      (fun s hs => ezz s (bqs hs)) g (fun i z => F i z) a b D jh
      dqw hflat hDU zxx
  exact ⟨N, l, l₀, l₁, u₁, u₀, u, χ, delta, W, hN, j5K, j5L,
    bqs, dqw, hNU, hchain, rP, hχ, b8R, bZE, bn7,
    awy, hdelta, bHO, hW, afm, hWsub, hy, ezy, bL5, f2P⟩
private def gNL {s : Real} (hs : s ≠ 0) :
    (Real × Real) ≃L[Real] (Real × Real) :=
  (ContinuousLinearEquiv.refl Real Real).prodCongr
    (LinearEquiv.smulOfNeZero Real Real s⁻¹ (inv_ne_zero hs)).toContinuousLinearEquiv
private theorem qpe {s : Real} (hs : s ≠ 0) (z : Real × Real) :
    gNL hs z = (z.1, z.2 / s) := by
  change (z.1, s⁻¹ • z.2) = _
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]
private def c3M {s : Real} (hs : s ≠ 0)
    (F : Qa (Real × Real) S2) :
    Qa (Real × Real) S2 :=
  (gNL hs).toHomeomorph.toOpenPartialHomeomorph.trans F
private theorem j5O {s : Real} (hs : s ≠ 0)
    (F : Qa (Real × Real) S2) (z : Real × Real) :
    c3M hs F z = F (z.1, z.2 / s) := by
  change F (gNL hs z) = _
  rw [qpe]
private theorem j5P {s : Real} (hs : s ≠ 0)
    (F : Qa (Real × Real) S2) :
    (c3M hs F).source = {z | (z.1, z.2 / s) ∈ F.source} := by
  ext z
  simp only [c3M, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, mem_inter_iff, mem_univ, mem_preimage,
    true_and, mem_ofPred_eq]
  change gNL hs z ∈ F.source ↔ _
  rw [qpe]
private theorem zxy {s : Real} (hs : s ≠ 0)
    (F : Qa (Real × Real) S2) :
    (c3M hs F).target = F.target := by
  simp only [c3M, OpenPartialHomeomorph.trans_target,
    Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]
private theorem zxz {s : Real} (hs : s ≠ 0)
    (F : Qa (Real × Real) S2)
    (hF : Qd 𝓘(Real, Real × Real) (𝓡 2) ∞ F F.source) :
    Qd 𝓘(Real, Real × Real) (𝓡 2) ∞
      (c3M hs F) (c3M hs F).source := by
  exact hF.comp (gNL hs).contDiff.contMDiff.contMDiffOn
    (fun _ hz => hz.2)
private theorem zxA {s : Real} (hs : s ≠ 0)
    (F : Qa (Real × Real) S2)
    (hFi : Qd (𝓡 2) 𝓘(Real, Real × Real) ∞ F.symm F.target) :
    Qd (𝓡 2) 𝓘(Real, Real × Real) ∞
      (c3M hs F).symm (c3M hs F).target := by
  rw [zxy]
  exact (gNL hs).symm.contDiff.contMDiff.comp_contMDiffOn hFi
private theorem zxB {s : Real} (hs : s ≠ 0)
    (F : Qa (Real × Real) S2) (G : E3 → E3)
    (ju : ∀ z ∈ F.source, G (F z) 2 = s * z.2) :
    ∀ z ∈ (c3M hs F).source, G (c3M hs F z) 2 = z.2 := by
  intro z hz
  rw [j5P] at hz
  rw [j5O, ju _ hz]
  exact mul_div_cancel₀ z.2 hs
private theorem zxC {s : Real} (hs : s ≠ 0)
    (F : Qa (Real × Real) S2) (x : Real) :
    c3M hs F (x, 0) = F (x, 0) := by
  simp only [j5O, zero_div]
private theorem zxD
    {f : Real → Real} (hf : Qh f) (hfinj : Function.Injective f)
    {K : Set Real} (hK : Qj K) (hfix : ∀ x, x ∉ K → f x = x) :
    StrictMono f := by
  obtain ⟨b, hb⟩ := hK.bddAbove
  have h₁ : b + 1 ∉ K := by
    intro hx
    have := hb hx
    linarith
  have h₂ : b + 2 ∉ K := by
    intro hx
    have := hb hx
    linarith
  rcases hf.strictMono_of_inj hfinj with hmono | hanti
  · exact hmono
  · have hbad := hanti (show b + 1 < b + 2 by linarith)
    rw [hfix _ h₁, hfix _ h₂] at hbad
    linarith
private theorem zxE
    (R : Qb 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞)
    {K : Set Real} (hK : Qj K) (hfix : ∀ s, s ∉ K → R s = s)
    (A B : Real) :
    R '' Icc (R.symm A) (R.symm B) = Icc A B := by
  have hmono := zxD R.continuous R.injective hK hfix
  simpa using R.continuous.image_Icc_of_strictMono hmono
    (a := R.symm A) (b := R.symm B)
private theorem zxF
    {E : Type*} (f : Real → E)
    (R : Qb 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞)
    {K : Set Real} (hK : Qj K) (hfix : ∀ s, s ∉ K → R s = s)
    (A B : Real) :
    (fun s => f (R s)) '' Icc (R.symm A) (R.symm B) = f '' Icc A B := by
  rw [← image_image, zxE R hK hfix]
private theorem qpg
    (R : Real → Qb 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞)
    (bOY : Qc Real ∞ (fun z : Real × Real => (R z.1).symm z.2))
    {A : Real → Real} {t : Real} (hA : Qg A t) :
    Qg (fun u => (R u).symm (A u)) t :=
  bOY.continuous.continuousAt.comp (continuousAt_id.prodMk hA)
private theorem qph
    (R : Real → Qb 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞)
    (aFu : ∀ s, R 0 s = s) (A : Real → Real) :
    (R 0).symm (A 0) = A 0 := by
  exact (aFu _).symm.trans ((R 0).apply_symm_apply _)
private theorem zxG
    {ι : Type*} [Finite ι] {eta : Real} (jh : 0 < eta)
    (l u : ι → Real) (A B : ι → Real → Real)
    (hA : ∀ i, Qg (A i) 0) (hB : ∀ i, Qg (B i) 0)
    (hlA : ∀ i, l i < A i 0) (hAB : ∀ i, A i 0 < B i 0)
    (hBu : ∀ i, B i 0 < u i)
    (R : ι → Real → Qb 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞)
    (bOY : ∀ i, Qc Real ∞ (fun z : Real × Real => (R i z.1).symm z.2))
    (aFu : ∀ i s, R i 0 s = s) :
    ∃ δ : Real, 0 < δ ∧ δ ≤ eta ∧ ∀ t ∈ Icc (-δ) δ, ∀ i,
      l i < (R i t).symm (A i t) ∧
      (R i t).symm (A i t) < (R i t).symm (B i t) ∧
      (R i t).symm (B i t) < u i := by
  have ae3 : ∀ᶠ t in 𝓝 (0 : Real), ∀ i,
      l i < (R i t).symm (A i t) ∧
      (R i t).symm (A i t) < (R i t).symm (B i t) ∧
      (R i t).symm (B i t) < u i := by
    apply Filter.eventually_all.mpr
    intro i
    have ha := qpg (R i) (bOY i) (hA i)
    have hb := qpg (R i) (bOY i) (hB i)
    have ha0 := qph (R i) (aFu i) (A i)
    have hb0 := qph (R i) (aFu i) (B i)
    have hleft : ∀ᶠ t in 𝓝 (0 : Real), l i < (R i t).symm (A i t) :=
      continuousAt_const.eventually_lt ha (by simpa only [ha0] using hlA i)
    have agG : ∀ᶠ t in 𝓝 (0 : Real),
        (R i t).symm (A i t) < (R i t).symm (B i t) :=
      ha.eventually_lt hb (by simpa only [ha0, hb0] using hAB i)
    have hright : ∀ᶠ t in 𝓝 (0 : Real), (R i t).symm (B i t) < u i :=
      hb.eventually_lt continuousAt_const (by simpa only [hb0] using hBu i)
    exact hleft.and (agG.and hright)
  obtain ⟨r, hr, hrange⟩ := Metric.mem_nhds_iff.mp ae3
  let δ := min eta (r / 2)
  have hδ : 0 < δ := lt_min jh (by positivity)
  refine ⟨δ, hδ, min_le_left _ _, ?_⟩
  intro t ht
  apply hrange
  rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
  have hdr : δ ≤ r / 2 := min_le_right _ _
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
private theorem zxH
    {E : Type*} (L M P C : Set E) (hML : M ⊆ L)
    (hcover : L \ P ⊆ M) (hPC : P ⊆ C) : L \ C = M \ C := by
  apply Subset.antisymm
  · intro x hx
    exact ⟨hcover ⟨hx.1, fun hp => hx.2 (hPC hp)⟩, hx.2⟩
  · intro x hx
    exact ⟨hML hx.1, hx.2⟩
private theorem zxI
    {ι E : Type*} [Finite ι] {eta : Real} (jh : 0 < eta)
    (l u : ι → Real) (A B : ι → Real → Real)
    (hA : ∀ i, Qg (A i) 0) (hB : ∀ i, Qg (B i) 0)
    (hlA : ∀ i, l i < A i 0) (hAB : ∀ i, A i 0 < B i 0)
    (hBu : ∀ i, B i 0 < u i)
    (R : ι → Real → Qb 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞)
    (bOY : ∀ i, Qc Real ∞ (fun z : Real × Real => (R i z.1).symm z.2))
    (aFu : ∀ i s, R i 0 s = s)
    (K : ι → Set Real) (hK : ∀ i, Qj (K i))
    (bfi : ∀ i t s, s ∉ K i → R i t s = s)
    (raw : ι → Real × Real → E) (L P : Real → Set E) (C : Set E)
    (hPC : ∀ t ∈ Icc (-eta) eta, P t ⊆ C)
    (ahw : ∀ t ∈ Icc (-eta) eta,
      (⋃ i, (fun x => raw i (t, x)) '' Icc (A i t) (B i t)) = L t \ P t)
    (oW : ∀ i t, t ∈ Icc (-eta) eta → ∀ x ∈ Icc (l i) (u i),
      raw i (t, R i t x) ∈ L t) :
    ∃ δ : Real, 0 < δ ∧ δ ≤ eta ∧ ∀ t ∈ Icc (-δ) δ,
      (∀ i, l i < (R i t).symm (A i t) ∧
        (R i t).symm (A i t) < (R i t).symm (B i t) ∧
        (R i t).symm (B i t) < u i) ∧
      (∀ i, (fun x => raw i (t, R i t x)) ''
        Icc ((R i t).symm (A i t)) ((R i t).symm (B i t)) =
          (fun x => raw i (t, x)) '' Icc (A i t) (B i t)) ∧
      (L t \ P t ⊆ ⋃ i, (fun x => raw i (t, R i t x)) '' Icc (l i) (u i)) ∧
      L t \ C = (⋃ i, (fun x => raw i (t, R i t x)) '' Icc (l i) (u i)) \ C := by
  obtain ⟨δ, hδ, hδη, hbounds⟩ := zxG
    jh l u A B hA hB hlA hAB hBu R bOY aFu
  have htime {t : Real} (ht : t ∈ Icc (-δ) δ) : t ∈ Icc (-eta) eta :=
    ⟨by linarith [ht.1], ht.2.trans hδη⟩
  refine ⟨δ, hδ, hδη, ?_⟩
  intro t ht
  have himage (i : ι) : (fun x => raw i (t, R i t x)) ''
      Icc ((R i t).symm (A i t)) ((R i t).symm (B i t)) =
        (fun x => raw i (t, x)) '' Icc (A i t) (B i t) :=
    zxF (fun x => raw i (t, x))
      (R i t) (hK i) (bfi i t) (A i t) (B i t)
  have hcover : L t \ P t ⊆
      ⋃ i, (fun x => raw i (t, R i t x)) '' Icc (l i) (u i) := by
    rw [← ahw t (htime ht)]
    apply iUnion_mono
    intro i
    rw [← himage i]
    exact image_mono (Icc_subset_Icc (hbounds t ht i).1.le (hbounds t ht i).2.2.le)
  refine ⟨hbounds t ht, himage, hcover, ?_⟩
  apply zxH _ _ (P t) _ ?_ hcover (hPC t (htime ht))
  apply iUnion_subset
  intro i z hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact oW i t (htime ht) x hx
private theorem zxJ {M : Type*} [Qe M]
    {h : M → Real} {c r : Real}
    (e : Qa E2 M) (hr : 0 < r)
    (hrs : agC r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2)
    (F : Fin 2 → Qa (Real × Real) M)
    (a b a₀ b₀ : Fin 2 → Real)
    (hchain : ∀ i, a i < a₀ i ∧ a₀ i < b₀ i ∧ b₀ i < b i)
    (hsource : ∀ i, Icc (a i) (b i) ×ˢ ({0} : Set Real) ⊆ (F i).source)
    (ju : ∀ i z, z ∈ (F i).source → h (F i z) = c + z.2)
    (hdisjoint : Pairwise (fun i j => Disjoint (F i).target (F j).target))
    (hcover : (⋃ i, F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
      (h ⁻¹' {c}) \ e '' aiU r)
    (rP : ∀ i, range (fun j : Fin 2 × Fin 2 => e (contact r j)) ∩
      (F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
        {F i (a₀ i, 0), F i (b₀ i, 0)})
    (i : Fin 2) {s : Real} (hs : s ∈ Ioo (a₀ i) (b₀ i)) :
    F i (s, 0) ∉ e '' agC r := by
  have hc := hchain i
  have hsi : s ∈ Icc (a i) (b i) :=
    ⟨hc.1.le.trans hs.1.le, hs.2.le.trans hc.2.2.le⟩
  have hs0 : (s, 0) ∈ (F i).source := hsource i ⟨hsi, rfl⟩
  have eri := (qpi F a b a₀ b₀ hchain hsource ju
    hdisjoint hcover i hsi).mpr (Ioo_subset_Icc_self hs)
  rintro ⟨x, hx, he⟩
  have cyg : h (F i (s, 0)) = c := by simpa using ju i (s, 0) hs0
  have hzero : x 0 ^ 2 = x 1 ^ 2 := by
    rw [← he, zF x (hrs hx)] at cyg
    linarith
  have hxo : x ∉ aiU r := fun hxo => eri ⟨x, hxo, he⟩
  obtain ⟨j, rfl⟩ := (iG1 hr).subset ⟨⟨hx, hxo⟩, hzero⟩
  have j6 : F i (s, 0) ∈ ({F i (a₀ i, 0), F i (b₀ i, 0)} : Set M) :=
    (rP i).subset ⟨⟨j, he⟩, (s, 0), ⟨Ioo_subset_Icc_self hs, rfl⟩, rfl⟩
  have ha0 : (a₀ i, 0) ∈ (F i).source :=
    hsource i ⟨⟨hc.1.le, hc.2.1.le.trans hc.2.2.le⟩, rfl⟩
  have hb0 : (b₀ i, 0) ∈ (F i).source :=
    hsource i ⟨⟨hc.1.le.trans hc.2.1.le, hc.2.2.le⟩, rfl⟩
  rcases mem_insert_iff.mp j6 with heq | heq
  · have hh := congrArg Prod.fst ((F i).injOn hs0 ha0 heq)
    exact hs.1.ne' hh
  · have hh := congrArg Prod.fst ((F i).injOn hs0 hb0 (mem_singleton_iff.mp heq))
    exact hs.2.ne hh
private theorem zxK
    {M : Type*} [TopologicalSpace M] {h : M → Real} {c r : Real}
    (e : OpenPartialHomeomorph E2 M) (hr : 0 < r)
    (hrs : agC r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2)
    (F : Fin 2 → OpenPartialHomeomorph (Real × Real) M)
    (a b a₀ b₀ : Fin 2 → Real)
    (hchain : ∀ i, a i < a₀ i ∧ a₀ i < b₀ i ∧ b₀ i < b i)
    (hsource : ∀ i, Icc (a i) (b i) ×ˢ ({0} : Set Real) ⊆ (F i).source)
    (ju : ∀ i z, z ∈ (F i).source → h (F i z) = c + z.2)
    (hdisjoint : Pairwise (fun i j => Disjoint (F i).target (F j).target))
    (hcover : (⋃ i, F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
      (h ⁻¹' {c}) \ e '' aiU r)
    (rP : ∀ i, range (fun j : Fin 2 × Fin 2 => e (contact r j)) ∩
      (F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
        {F i (a₀ i, 0), F i (b₀ i, 0)})
    (G : M → E3) (hG : Continuous G) (bqU : Function.Injective G)
    (aoQ : ∀ i s, s ∈ Icc (a₀ i) (b₀ i) → G (F i (s, 0)) 2 = 0)
    (l₁ u₁ : Fin 2 → Real)
    (ahw : ∀ i, a₀ i < l₁ i ∧ l₁ i ≤ u₁ i ∧ u₁ i < b₀ i) :
    let Q : Set E3 := G '' (e '' agC r)
    let B : Set E2 :=
      ⋃ i, (fun s => Saddle.toE2 (G (F i (s, 0)))) '' Icc (l₁ i) (u₁ i)
    IsCompact Q ∧ IsCompact B ∧
      Disjoint (Saddle.toE2 '' (Q ∩ {y : E3 | y 2 = 0})) B := by
  have agO (i : Fin 2) {s : Real} (hs : s ∈ Icc (l₁ i) (u₁ i)) :
      s ∈ Ioo (a₀ i) (b₀ i) :=
    ⟨(ahw i).1.trans_le hs.1, hs.2.trans_lt (ahw i).2.2⟩
  have aUu (i : Fin 2) {s : Real} (hs : s ∈ Icc (l₁ i) (u₁ i)) :
      (s, 0) ∈ (F i).source :=
    hsource i ⟨⟨(hchain i).1.le.trans (agO i hs).1.le,
      (agO i hs).2.le.trans (hchain i).2.2.le⟩, rfl⟩
  have hcont (i : Fin 2) :
      ContinuousOn (fun s => Saddle.toE2 (G (F i (s, 0)))) (Icc (l₁ i) (u₁ i)) :=
    eYg.continuous.comp_continuousOn (hG.comp_continuousOn
      ((F i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => aUu i hs)))
  refine ⟨((gNM hr.le).image_of_continuousOn
    (e.continuousOn.mono hrs)).image hG,
    isCompact_iUnion (fun i => isCompact_Icc.image_of_continuousOn (hcont i)), ?_⟩
  apply disjoint_left.mpr
  intro v hvQ hvB
  obtain ⟨x, ⟨hxQ, amE⟩, hxv⟩ := hvQ
  obtain ⟨q, hq, hGq⟩ := hxQ
  obtain ⟨i, s, hs, hsv⟩ := mem_iUnion.mp hvB
  change Saddle.toE2 (G (F i (s, 0))) = v at hsv
  have r8 : Saddle.toE2 (G (F i (s, 0))) = Saddle.toE2 x := hsv.trans hxv.symm
  have zxL := aoQ i s (Ioo_subset_Icc_self (agO i hs))
  have hGx : G (F i (s, 0)) = x := by
    ext k
    fin_cases k
    · have hh := congrArg (fun y : E2 => y 0) r8
      simpa [Saddle.toE2] using hh
    · have hh := congrArg (fun y : E2 => y 1) r8
      simpa [Saddle.toE2] using hh
    · exact zxL.trans amE.symm
  have hFq : F i (s, 0) = q := bqU (hGx.trans hGq.symm)
  apply zxJ e hr hrs zF F a b a₀ b₀
    hchain hsource ju hdisjoint hcover rP i (agO i hs)
  exact hFq ▸ hq
private theorem qpj {x y : E3}
    (hxy : Saddle.toE2 x = Saddle.toE2 y) (ju : x 2 = y 2) : x = y := by
  ext k
  fin_cases k
  · have hh := congrArg (fun z : E2 => z 0) hxy
    simpa [Saddle.toE2] using hh
  · have hh := congrArg (fun z : E2 => z 1) hxy
    simpa [Saddle.toE2] using hh
  · exact ju
private theorem zxM
    {M : Type*} [TopologicalSpace M]
    (F : Fin 2 → OpenPartialHomeomorph (Real × Real) M)
    (l u : Fin 2 → Real)
    (hsource : ∀ i, Icc (l i) (u i) ×ˢ ({0} : Set Real) ⊆ (F i).source)
    (hdisjoint : Pairwise (fun i j => Disjoint (F i).target (F j).target))
    (G : M → E3) (bqU : Function.Injective G)
    (aoQ : ∀ i s, s ∈ Icc (l i) (u i) → G (F i (s, 0)) 2 = 0)
    (R : Fin 2 → Real → Real → Real) (aFu : ∀ i s, R i 0 s = s) :
    let mu : Fin 2 → Real × Real → E2 :=
      fun i z => Saddle.toE2 (G (F i (R i z.1 z.2, z.1)))
    Pairwise (fun i j =>
      Disjoint (mu i '' (({0} : Set Real) ×ˢ Icc (l i) (u i)))
        (mu j '' (({0} : Set Real) ×ˢ Icc (l j) (u j)))) := by
  dsimp only
  intro i j hij
  apply disjoint_left.mpr
  intro x hxi hxj
  obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, qpk⟩ := hxi
  obtain ⟨⟨v, q⟩, ⟨hv, hq⟩, g9K⟩ := hxj
  have ht0 : t = 0 := ht
  have hv0 : v = 0 := hv
  subst t
  subst v
  simp only [aFu] at qpk g9K
  have hG : G (F i (s, 0)) = G (F j (q, 0)) :=
    qpj (qpk.trans g9K.symm)
      ((aoQ i s hs).trans (aoQ j q hq).symm)
  have hF : F i (s, 0) = F j (q, 0) := bqU hG
  have hsi : (s, 0) ∈ (F i).source := hsource i ⟨hs, rfl⟩
  have hqj : (q, 0) ∈ (F j).source := hsource j ⟨hq, rfl⟩
  exact disjoint_left.mp (hdisjoint hij)
    ((F i).map_source hsi) (hF ▸ (F j).map_source hqj)
private theorem zxN
    {X Q fqR : Set E3} {S C : Set E2} {delta t : Real}
    (aiS : X = Q ∪ Saddle.slice S t) (hQ : Q ⊆ fqR)
    (a4m : ∀ y ∈ Q, y 2 = t)
    (hC : ∀ y ∈ fqR, y 2 ∈ Icc (-delta) delta → Saddle.toE2 y ∈ C)
    (ht : t ∈ Icc (-delta) delta) :
    (Saddle.toE2 '' X) \ C = S \ C := by
  have hQC : Saddle.toE2 '' Q ⊆ C := by
    rintro x ⟨y, hy, rfl⟩
    exact hC y (hQ hy) ((a4m y hy).symm ▸ ht)
  have sO : Saddle.toE2 '' Saddle.slice S t = S := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact hy.1
    · intro x hx
      have jU : Saddle.toE2 (Saddle.toE3 x t) = x := by
        ext i
        fin_cases i <;> rfl
      exact ⟨Saddle.toE3 x t, ⟨jU.symm ▸ hx, rfl⟩, jU⟩
  rw [aiS, image_union, sO, union_sdiff_distrib,
    sdiff_eq_empty.mpr hQC, empty_union]
private theorem qpl
    {A B U : Set E3} {C : Set E2} {t : Real}
    (agh : A ∩ U = B ∩ U)
    (hlift : ∀ x ∈ C, Saddle.toE3 x t ∈ U) :
    {x : E2 | Saddle.toE3 x t ∈ A} ∩ C =
      {x : E2 | Saddle.toE3 x t ∈ B} ∩ C := by
  ext x
  constructor
  · rintro ⟨hxA, hxC⟩
    have hx : Saddle.toE3 x t ∈ A ∩ U := ⟨hxA, hlift x hxC⟩
    rw [agh] at hx
    exact ⟨hx.1, hxC⟩
  · rintro ⟨hxB, hxC⟩
    have hx : Saddle.toE3 x t ∈ B ∩ U := ⟨hxB, hlift x hxC⟩
    rw [← agh] at hx
    exact ⟨hx.1, hxC⟩
private theorem zxO (A : Set E3) (t : Real) :
    {x : E2 | Saddle.toE3 x t ∈ A} =
      Saddle.toE2 '' (A ∩ {y : E3 | y 2 = t}) := by
  ext x
  constructor
  · intro hx
    refine ⟨Saddle.toE3 x t, ⟨hx, rfl⟩, ?_⟩
    ext i
    fin_cases i <;> rfl
  · rintro ⟨y, ⟨hyA, bL5⟩, hyx⟩
    have heq : Saddle.toE3 x t = y := by
      apply qpj
      · rw [← hyx]
        ext i
        fin_cases i <;> rfl
      · exact bL5.symm
    change Saddle.toE3 x t ∈ A
    rw [heq]
    exact hyA
private theorem zxP
    (G₀ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (axY : ∀ x : E3, D x 2 = x 2)
    (asP : ∀ x : E3, x 2 = 0 → D x = x)
    (F : OpenPartialHomeomorph (Real × Real) S2)
    (hF : ContMDiffOn 𝓘(Real, Real × Real) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) 𝓘(Real, Real × Real) ∞ F.symm F.target)
    {scale : Real} (jg : 0 < scale)
    (ju : ∀ z ∈ F.source, G₀ (F z) 2 = scale * z.2)
    {v a₀ b₀ w : Real} (j5M : v < a₀) (fqQ : a₀ < b₀) (j5N : b₀ < w)
    (gNK : ∀ x ∈ Ioo v w, (x, 0) ∈ F.source)
    (g : S2 → E3) (hg : Continuous g) (hginj : Injective g)
    {U : Set E3} (hU : IsOpen U)
    (agh : (G₀ '' sphere (0 : E3) 1) ∩ U = range g ∩ U)
    (Fa : Fin 2 → OpenPartialHomeomorph (Real × Real) S2)
    (a b : Fin 2 → Real) {eta : Real} (jh : 0 < eta)
    (hFa : ∀ i, Ioo (a i) (b i) ×ˢ Ioo (-eta) eta ⊆ (Fa i).source)
    (f2T : ∀ i z, z ∈ Ioo (a i) (b i) ×ˢ Ioo (-eta) eta →
      g (Fa i z) 2 = z.2)
    (hflat : ∀ i x, x ∈ Icc (a i) (b i) → ∀ t ∈ Ioo (-eta) eta,
      D (g (Fa i (x, t))) =
        g (Fa i (x, 0)) + t • (EuclideanSpace.single 2 1 : E3))
    (j₀ j₁ : Fin 2) (q₀ q₁ : Real)
    (hq₀ : q₀ ∈ Ioo (a j₀) (b j₀)) (hq₁ : q₁ ∈ Ioo (a j₁) (b j₁))
    (aWG : G₀ (F (a₀, 0)) = g (Fa j₀ (q₀, 0)))
    (a4L : G₀ (F (b₀, 0)) = g (Fa j₁ (q₁, 0)))
    (f2R : G₀ (F (a₀, 0)) ∈ U) (f2S : G₀ (F (b₀, 0)) ∈ U) :
    ∃ (l l₀ l₁ u₁ u₀ u δ : Real) (K : Set Real),
      (v < l ∧ l < l₀ ∧ l₀ < a₀ ∧ a₀ < l₁ ∧ l₁ < u₁ ∧
        u₁ < b₀ ∧ b₀ < u₀ ∧ u₀ < u ∧ u < w) ∧
      0 < δ ∧ δ ≤ eta ∧ IsCompact K ∧ K ⊆ Ioo v w ∧
      ∃ R : Real → Diffeomorph 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞,
        (∀ x, R 0 x = x) ∧
        ContDiff Real ∞ (fun z : Real × Real => R z.1 z.2) ∧
        ContDiff Real ∞ (fun z : Real × Real => (R z.1).symm z.2) ∧
        (∀ t x, x ∉ K → R t x = x) ∧
        let μ : Real × Real → E2 :=
          fun z => toE2 (D (G₀ (F (R z.1 z.2, z.1 / scale))))
        ∃ V : Set (Real × Real), IsOpen V ∧ Icc (-δ) δ ×ˢ Icc l u ⊆ V ∧
          ContDiffOn Real ∞ μ V ∧
          (∀ t ∈ Icc (-δ) δ, InjOn (fun x => μ (t, x)) (Icc l u)) ∧
          (∀ t ∈ Icc (-δ) δ, ∀ x ∈ Icc l u,
            deriv (fun z => μ (t, z)) x ≠ 0) ∧
          (∀ x ∈ Ioo v w, μ (0, x) = toE2 (G₀ (F (x, 0)))) ∧
          (∀ t ∈ Icc (-δ) δ, ∀ x ∈ Icc l u,
            (R t x, t / scale) ∈ F.source) ∧
          (∀ t ∈ Icc (-δ) δ, ∀ x ∈ Icc l l₁ ∪ Icc u₁ u,
            μ (t, x) = μ (0, x)) ∧
          ∀ t ∈ Icc (-δ) δ, ∀ x ∈ Icc l l₁ ∪ Icc u₁ u,
            D (G₀ (F (R t x, t / scale))) =
              G₀ (F (x, 0)) + t • (EuclideanSpace.single 2 1 : E3) := by
  let gamma : Real → E3 := fun x => G₀ (F (x, 0))
  have kN : ContDiffOn Real ∞ gamma (Ioo v w) := by
    have hG : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun p : S2 => G₀ p) :=
      G₀.contMDiff.comp (contMDiff_coe_sphere (n := 2) (m := ∞) (E := E3))
    exact (hG.comp_contMDiffOn
      (hF.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
        (fun x hx => gNK x hx))).contDiffOn
  have fqP : MapsTo gamma (Ioo v w) (G₀ '' sphere (0 : E3) 1) := by
    intro x _
    exact ⟨F (x, 0), (F (x, 0)).property, rfl⟩
  have mpK (x : Real) (hx : x ∈ Ioo v w) : gamma x 2 = 0 := by
    dsimp only [gamma]
    rw [ju _ (gNK x hx), mul_zero]
  obtain ⟨N, l, l₀, l₁, u₁, u₀, u, χ, d₀, W, _, _, _, _, _, _,
      hchain, _, hχ, b8R, bZE, _, awy, hd₀, _, hW, zxQ, _,
      hy, ezy, bL5, f2P⟩ :=
    zxw g hg hginj hU agh.symm Fa a b jh
      hFa f2T gamma j5M fqQ j5N kN fqP mpK
      j₀ j₁ q₀ q₁ hq₀ hq₁ aWG a4L f2R f2S D asP hflat
  let G := G₀.trans D
  let Fp := c3M jg.ne' F
  have f2U : ∀ z ∈ Fp.source, G (Fp z) 2 = z.2 := by
    apply zxB jg.ne' F G
    intro z hz
    change D (G₀ (F z)) 2 = scale * z.2
    rw [axY, ju z hz]
  have mpL : (G '' sphere (0 : E3) 1) ∩ (D '' U) =
      range (D ∘ g) ∩ (D '' U) := by
    have a15 : G '' sphere (0 : E3) 1 = D '' (G₀ '' sphere (0 : E3) 1) := by
      rw [image_image]
      rfl
    have hDi : Injective (fun x : E3 => D x) := D.injective
    rw [a15, ← image_inter hDi, agh, image_inter hDi, range_comp]
  have hvl : v < l := hchain.1
  have huw : u < w := hchain.2.2.2.2.2.2.2.2
  let ε : Real := min (l - v) (w - u) / 2
  have hmin : 0 < min (l - v) (w - u) := lt_min (by linarith) (by linarith)
  have hε : 0 < ε := half_pos hmin
  have hεl : ε < l - v := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hεu : ε < w - u := (half_lt_self hmin).trans_le (min_le_right _ _)
  have gNN : Icc (l - ε) (u + ε) ⊆ Ioo v w := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have zxR (x : Real) (hx : x ∈ Icc (l - ε) (u + ε)) : (x, 0) ∈ Fp.source := by
    rw [j5P]
    simpa only [mem_ofPred_eq, zero_div] using gNK x (gNN hx)
  let y : Real × Real → E3 :=
    fun z => gamma z.2 + z.1 • (EuclideanSpace.single 2 1 : E3)
  have aRb (x : Real) (hx : x ∈ tsupport χ) : (0, x) ∈ W :=
    zxQ ⟨⟨by linarith, hd₀.le⟩, hx⟩
  have zxS (x : Real) (hx : x ∈ tsupport χ) : (x, 0) ∈ Fp.source := by
    rw [j5P]
    simpa only [mem_ofPred_eq, zero_div] using gNK x (bZE hx).2
  have ifR (x : Real) (hx : x ∈ tsupport χ) : y (0, x) = G (Fp (x, 0)) := by
    change gamma x + (0 : Real) • _ = D (G₀ (c3M jg.ne' F (x, 0)))
    rw [zero_smul, add_zero, zxC]
    exact (asP _ (mpK x (bZE hx).2)).symm
  obtain ⟨d, hd, R, aFu, hR, bOY, bfi, V, hV, mpJ, hμ,
      j5I, j5J, hμzero, zxT, qpm, zxU⟩ :=
    zxg G (F (a₀, 0)) Fp
      (zxz jg.ne' F hF)
      (zxA jg.ne' F hFi) f2U
      l l₁ u₁ u hε zxR (D ∘ g) (D '' U) mpL y hW hy
      (fun z hz => (ezy hz).1) (fun z hz => (ezy hz).2) bL5 f2P
      χ hχ b8R awy aRb zxS ifR
  let δ := min d eta
  have hδ : 0 < δ := lt_min hd jh
  have htime {t : Real} (ht : t ∈ Icc (-δ) δ) : t ∈ Icc (-d) d :=
    ⟨by linarith [ht.1, min_le_left d eta], ht.2.trans (min_le_left _ _)⟩
  have liy : (fun z : Real × Real => toE2 (G (Fp (R z.1 z.2, z.1)))) =
      (fun z : Real × Real => toE2 (D (G₀ (F (R z.1 z.2, z.1 / scale))))) := by
    funext z
    change toE2 (D (G₀ (c3M jg.ne' F (R z.1 z.2, z.1)))) = _
    rw [j5O]
  rw [liy] at hμ j5I j5J qpm
  refine ⟨l, l₀, l₁, u₁, u₀, u, δ, tsupport χ, hchain, hδ, min_le_right _ _,
    b8R.isCompact, fun x hx => (bZE hx).2,
    R, aFu, hR, bOY, bfi, V, hV, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact mpJ ⟨htime hz.1, hz.2⟩
  · exact hμ
  · intro t ht
    exact j5I t (htime ht)
  · intro t ht x hx
    exact j5J t (htime ht) x hx
  · intro x hx
    simp only [aFu, zero_div]
    exact congrArg toE2 (asP _ (mpK x hx))
  · intro t ht x hx
    have hmem := zxT t (htime ht) x hx
    rw [j5P] at hmem
    exact hmem
  · intro t ht x hx
    exact qpm t (htime ht) x hx
  · intro t ht x hx
    have hmatch := zxU t (htime ht) x hx
    change D (G₀ (c3M jg.ne' F (R t x, t))) = _ at hmatch
    simpa only [j5O] using hmatch
local notation "IR2" => 𝓘(Real, Real × Real)
private theorem zxV (a r : Real) (j : Fin 2 × Fin 2) :
    a • contact r j = contact (a * r) j := by
  ext i
  fin_cases i <;> simp [contact, mul_ite]
private theorem zxW {a : Real} (ha : 0 < a) (r : Real) :
    (fun x : E2 => a • x) '' agC r = agC (a * r) := by
  have hmem (x : E2) : a • x ∈ agC (a * r) ↔ x ∈ agC r := by
    change (|a * x 0| ≤ a * r ∧ |a * x 1| ≤ a * r) ↔ _
    simp only [abs_mul, abs_of_pos ha, mul_le_mul_iff_of_pos_left ha]
    rfl
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mpr hx
  · intro hy
    have wL : a • (a⁻¹ • y) = y := by
      rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    refine ⟨a⁻¹ • y, (hmem _).mp ?_, wL⟩
    rwa [wL]
private theorem zxX {a : Real} (ha : 0 < a) (r : Real) :
    (fun x : E2 => a • x) '' aiU r = aiU (a * r) := by
  have hmem (x : E2) : a • x ∈ aiU (a * r) ↔ x ∈ aiU r := by
    change (|a * x 0| < a * r ∧ |a * x 1| < a * r) ↔ _
    simp only [abs_mul, abs_of_pos ha, mul_lt_mul_iff_of_pos_left ha]
    rfl
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mpr hx
  · intro hy
    have wL : a • (a⁻¹ • y) = y := by
      rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    refine ⟨a⁻¹ • y, (hmem _).mp ?_, wL⟩
    rwa [wL]
private theorem zxY
    (e d : E2 → S2) (G₀ : E3 → E3) (g : S2 → E3)
    {s r : Real} (hs : 0 < s)
    (hmatch : ∀ x ∈ agC r, G₀ (d x) = g (e (Real.sqrt s • x))) :
    G₀ '' ((fun x => (d x : E3)) '' agC r) =
        g '' (e '' agC (Real.sqrt s * r)) ∧
      G₀ '' ((fun x => (d x : E3)) '' aiU r) =
        g '' (e '' aiU (Real.sqrt s * r)) := by
  have hclosed : (fun x => G₀ (d x)) '' agC r =
      (fun x => g (e (Real.sqrt s • x))) '' agC r := by
    apply image_congr
    exact hmatch
  have hopen : (fun x => G₀ (d x)) '' aiU r =
      (fun x => g (e (Real.sqrt s • x))) '' aiU r := by
    apply image_congr
    exact fun x hx => hmatch x (bJP r hx)
  constructor
  · rw [image_image, hclosed, ← zxW (Real.sqrt_pos.mpr hs)]
    rw [image_image, image_image]
  · rw [image_image, hopen, ← zxX (Real.sqrt_pos.mpr hs)]
    rw [image_image, image_image]
private theorem qpn
    (e d : E2 → S2) (G₀ : E3 → E3) (g : S2 → E3)
    {scale r : Real} (hr : 0 < r)
    (hmatch : ∀ x ∈ agC r, G₀ (d x) = g (e (scale • x)))
    (Fa Fm : Fin 2 → Real × Real → S2)
    (a b aa₀ ab₀ ma₀ mb₀ : Fin 2 → Real)
    (hchain : ∀ i, a i < aa₀ i ∧ aa₀ i < ab₀ i ∧ ab₀ i < b i)
    (La Lm : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2))
    (hLa : ∀ k, Fa k.1 (bng aa₀ ab₀ k, 0) =
      e (contact (scale * r) (La k)))
    (hLm : ∀ k, Fm k.1 (bng ma₀ mb₀ k, 0) = d (contact r (Lm k)))
    {U : Set E3}
    (hQU : G₀ '' ((fun x => (d x : E3)) '' agC r) ⊆ U)
    (j : Fin 2 × Fin 2) :
    let k := La.symm (Lm j)
    let q := if k.2 = 0 then aa₀ k.1 else ab₀ k.1
    q ∈ Ioo (a k.1) (b k.1) ∧
      G₀ (Fm j.1 (bng ma₀ mb₀ j, 0)) = g (Fa k.1 (q, 0)) ∧
      G₀ (Fm j.1 (bng ma₀ mb₀ j, 0)) ∈ U := by
  let k := La.symm (Lm j)
  change bng aa₀ ab₀ k ∈ Ioo (a k.1) (b k.1) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [bng]
    split_ifs
    · exact ⟨(hchain k.1).1, (hchain k.1).2.1.trans (hchain k.1).2.2⟩
    · exact ⟨(hchain k.1).1.trans (hchain k.1).2.1, (hchain k.1).2.2⟩
  · change G₀ (Fm j.1 (bng ma₀ mb₀ j, 0)) =
      g (Fa k.1 (bng aa₀ ab₀ k, 0))
    rw [hLm j, hLa k, hmatch _ (c3N hr (Lm j)).1.1, zxV]
    simp [k]
  · rw [hLm j]
    exact hQU ⟨(d (contact r (Lm j)) : E3),
      ⟨contact r (Lm j), (c3N hr (Lm j)).1.1, rfl⟩, rfl⟩
theorem zxZ
    {h : S2 → Real} (hh : Ql (𝓡 2) 𝓘(Real, Real) ∞ h)
    {p : S2} (hunique : ∀ q, h q = h p →
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 → q = p)
    (hconnected : IsPreconnected (h ⁻¹' {h p}))
    (d : Qa E2 S2) (hd0 : 0 ∈ d.source) (hdp : d 0 = p)
    (hd : Qd (𝓡 2) (𝓡 2) ∞ d d.source)
    (hdi : Qd (𝓡 2) (𝓡 2) ∞ d.symm d.target)
    (zF : ∀ x ∈ d.source, h (d x) = h p - x 0 ^ 2 + x 1 ^ 2)
    {r epsilon : Real} (hr : 0 < r) (hrs : agC r ⊆ d.source)
    (hepsilon : 0 < epsilon) :
    ∃ (a b a₀ b₀ : Fin 2 → Real) (eta delta : Real)
        (F : Fin 2 → Qa (Real × Real) S2)
        (L : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2)) (A B : Fin 2 → Real → Real),
      0 < delta ∧ delta < eta ∧ eta < epsilon ∧ delta < r ^ 2 ∧
      (∀ i, a i < a₀ i ∧ a₀ i < b₀ i ∧ b₀ i < b i) ∧
      (∀ i, Icc (a i) (b i) ×ˢ Icc (-eta) eta ⊆ (F i).source) ∧
      (∀ i, Qd IR2 (𝓡 2) ∞ (F i) (F i).source) ∧
      (∀ i, Qd (𝓡 2) IR2 ∞ (F i).symm (F i).target) ∧
      (∀ i z, z ∈ (F i).source → h (F i z) = h p + z.2) ∧
      Pairwise (fun i j => Disjoint (F i).target (F j).target) ∧
      ((⋃ i, F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
        (h ⁻¹' {h p}) \ d '' aiU r) ∧
      (∀ i, range (fun j : Fin 2 × Fin 2 => d (contact r j)) ∩
          (F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
        {F i (a₀ i, 0), F i (b₀ i, 0)}) ∧
      (∀ k, F k.1 (bng a₀ b₀ k, 0) = d (contact r (L k))) ∧
      (∀ i, A i 0 = a₀ i ∧ B i 0 = b₀ i) ∧
      ∀ t ∈ Icc (-delta) delta,
        (∀ i, Qg (A i) t ∧ Qg (B i) t ∧
          a i < A i t ∧ A i t < B i t ∧ B i t < b i ∧
          (Icc (A i t) (B i t) ×ˢ ({t} : Set Real) ⊆ (F i).source) ∧
          F i (A i t, t) = d (bbf r t (L (i, 0))) ∧
          F i (B i t, t) = d (bbf r t (L (i, 1))) ∧
          (∀ s ∈ Icc (a i) (b i),
            F i (s, t) ∉ d '' aiU r ↔ s ∈ Icc (A i t) (B i t))) ∧
        ((h ⁻¹' {h p + t}) \ d '' aiU r) =
          ⋃ i, F i '' (Icc (A i t) (B i t) ×ˢ ({t} : Set Real)) := by
  obtain ⟨a, b, a₀, b₀, eta, F, jh, mpH, hchain, afm,
      hF, hFi, ju, agO, hdisjoint, rP, sW⟩ :=
    zxb hh hunique hconnected
      d hd0 hdp hd hdi zF hr hrs hepsilon
  obtain ⟨delta, L, A, B, hdelta, j5B, zx0, hL, hzero, ahw⟩ :=
    mpM d hr hrs zF F a b a₀ b₀ jh hchain afm
      ju hdisjoint agO rP sW
  exact ⟨a, b, a₀, b₀, eta, delta, F, L, A, B, hdelta, j5B, mpH,
    zx0, hchain, afm, hF, hFi, ju, hdisjoint, agO, rP, hL,
    hzero, ahw⟩
theorem zx1
    (G : Qb (𝓡 3) (𝓡 3) E3 E3 ∞)
    (h : S2 → Real) (p : S2) (d : Qa E2 S2)
    {scale u r : Real} (jg : 0 < scale)
    (ju : ∀ q : S2, G q 2 = scale * (h q - h p))
    (F : Fin 2 → Real × Real → S2) (A B : Fin 2 → Real)
    (b1e : (h ⁻¹' {h p + u}) \ d '' aiU r =
      ⋃ i, F i '' (Icc (A i) (B i) ×ˢ ({u} : Set Real))) :
    (⋃ i, (fun s => toE2 (G (F i (s, u)))) '' Icc (A i) (B i)) =
      {x : E2 | toE3 x (scale * u) ∈ G '' sphere (0 : E3) 1} \
        {x : E2 | toE3 x (scale * u) ∈
          (fun q : S2 => G q) '' (d '' aiU r)} := by
  have aae (y : E3) (t : Real) (hy : y 2 = t) :
      toE3 (toE2 y) t = y := by
    ext j
    fin_cases j <;> simp_all [toE2, toE3]
  have aAt (x : E2) (t : Real) : toE2 (toE3 x t) = x := by
    ext j
    fin_cases j <;> rfl
  ext x
  constructor
  · intro hx
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hx
    have hq : F i (s, u) ∈ (h ⁻¹' {h p + u}) \ d '' aiU r :=
      b1e.symm.subset (mem_iUnion_of_mem i ⟨(s, u), ⟨hs, rfl⟩, rfl⟩)
    have a9a : G (F i (s, u)) 2 = scale * u := by
      rw [ju, show h (F i (s, u)) = h p + u from hq.1]
      ring
    change toE3 (toE2 (G (F i (s, u)))) (scale * u) ∈ G '' sphere (0 : E3) 1 ∧
      toE3 (toE2 (G (F i (s, u)))) (scale * u) ∉
        (fun q : S2 => G q) '' (d '' aiU r)
    rw [aae _ _ a9a]
    refine ⟨⟨_, (F i (s, u)).property, rfl⟩, ?_⟩
    rintro ⟨q, hqd, hqeq⟩
    have heq : q = F i (s, u) := Subtype.ext (G.injective hqeq)
    exact hq.2 (heq ▸ hqd)
  · rintro ⟨⟨q, hqs, hqx⟩, hxnot⟩
    let q' : S2 := ⟨q, hqs⟩
    have a9a : h q' = h p + u := by
      have heq := congrArg (fun y : E3 => y 2) hqx
      change G q' 2 = scale * u at heq
      rw [ju] at heq
      nlinarith
    have bEZ : q' ∉ d '' aiU r := by
      intro hqd
      exact hxnot ⟨q', hqd, hqx⟩
    have hmem := b1e.subset ⟨a9a, bEZ⟩
    obtain ⟨i, z, hz, heq⟩ := mem_iUnion.mp hmem
    have hzu : z.2 = u := hz.2
    have heq' : F i (z.1, u) = q' := by simpa only [← hzu] using heq
    refine mem_iUnion_of_mem i ⟨z.1, hz.1, ?_⟩
    change toE2 (G (F i (z.1, u))) = x
    rw [heq']
    exact (congrArg toE2 hqx).trans (aAt x (scale * u))
theorem zx2
    (G₀ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (h : S2 → Real) (p : S2) (d : OpenPartialHomeomorph E2 S2)
    {scale delta r : Real} (jg : 0 < scale) (hdelta : 0 < delta)
    (bgb : ∀ q : S2, G₀ q 2 =
      scale * (h q - h p))
    (axY : ∀ y : E3, D y 2 = y 2)
    (F : Fin 2 → Real × Real → S2) (a₀ b₀ : Fin 2 → Real)
    (A B : Fin 2 → Real → Real)
    (hzero : ∀ i, A i 0 = a₀ i ∧ B i 0 = b₀ i)
    (afe : ∀ u ∈ Icc (-delta) delta, ∀ i,
      ContinuousAt (A i) u ∧ ContinuousAt (B i) u)
    (b1e : ∀ u ∈ Icc (-delta) delta,
      (h ⁻¹' {h p + u}) \ d '' aiU r =
        ⋃ i, F i '' (Icc (A i u) (B i u) ×ˢ ({u} : Set Real))) :
    let G := G₀.trans D
    let iBa : Fin 2 → Real → Real := fun i t => A i (t / scale)
    let mpN : Fin 2 → Real → Real := fun i t => B i (t / scale)
    0 < scale * delta ∧
      (∀ i, iBa i 0 = a₀ i ∧ mpN i 0 = b₀ i) ∧
      ∀ t ∈ Icc (-(scale * delta)) (scale * delta),
        (∀ i, ContinuousAt (iBa i) t ∧ ContinuousAt (mpN i) t) ∧
        (⋃ i, (fun z => toE2 (G (F i (z, t / scale)))) ''
          Icc (iBa i t) (mpN i t)) =
          {x : E2 | toE3 x t ∈ G '' sphere (0 : E3) 1} \
            {x : E2 | toE3 x t ∈ (fun q : S2 => G q) '' (d '' aiU r)} := by
  refine ⟨mul_pos jg hdelta, ?_, ?_⟩
  · intro i
    simpa using hzero i
  · intro t ht
    have hu : t / scale ∈ Icc (-delta) delta := by
      constructor
      · apply (le_div_iff₀ jg).mpr
        nlinarith [ht.1]
      · apply (div_le_iff₀ jg).mpr
        nlinarith [ht.2]
    refine ⟨?_, ?_⟩
    · intro i
      exact ⟨(afe _ hu i).1.comp (f := fun u : Real => u / scale)
          (continuous_id.div_const scale).continuousAt,
        (afe _ hu i).2.comp (f := fun u : Real => u / scale)
          (continuous_id.div_const scale).continuousAt⟩
    · have ju (q : S2) : (G₀.trans D) q 2 = scale * (h q - h p) := by
        change D (G₀ q) 2 = _
        rw [axY, bgb]
      have heq := zx1 (G₀.trans D) h p d jg ju
        F (fun i => A i (t / scale)) (fun i => B i (t / scale)) (b1e _ hu)
      have abK : scale * (t / scale) = t := by
        field_simp
      simpa only [abK] using heq
end zxj
section zx3
private theorem zx4
    {X : Type*} (Q : X ≃ X) (C S S' P : Set X)
    (hfix : EqOn Q id C) (hmatch : Q '' S = S') (hPC : P ⊆ C) :
    Q '' (S \ P) = S' \ P := by
  have hP : Q '' P = P := (hfix.mono hPC).image_eq.trans (image_id _)
  rw [image_sdiff Q.injective, hmatch, hP]
private def iG2 (l u : Fin 2 → Real) (mu : Fin 2 → Real × Real → E2)
    (t : Real) : Set E2 :=
  ⋃ i, (fun s => mu i (t, s)) '' Icc (l i) (u i)
end zx3
section zx5
open ahp Filter
open scoped _root_.Topology
set_option backward.isDefEq.respectTransparency false
private theorem zx6
    {T X Y : Type*} [Qe T] [Qe X] [Qe Y]
    {I : Set T} {C : Set X} (hI : Qj I) (hC : Qj C)
    {U : Set Y} (hU : IsOpen U) (lift : T × X → Y) (hlift : Qh lift)
    {bQv : Set X} (eeE : IsOpen bQv) (eeF : C ⊆ bQv)
    (lU : ∀ t ∈ I, ∀ x ∈ C, lift (t, x) ∈ U) :
    ∃ N : Set X, IsOpen N ∧ C ⊆ N ∧ N ⊆ bQv ∧
      ∀ t ∈ I, ∀ x ∈ N, lift (t, x) ∈ U := by
  have hprod : I ×ˢ C ⊆ lift ⁻¹' U := by
    intro z hz
    exact lU z.1 hz.1 z.2 hz.2
  obtain ⟨V, W, _, hW, hIV, hCW, hVW⟩ :=
    generalized_tube_lemma hI hC (hU.preimage hlift) hprod
  refine ⟨W ∩ bQv, hW.inter eeE, fun x hx => ⟨hCW hx, eeF hx⟩,
    inter_subset_right, ?_⟩
  intro t ht x hx
  exact hVW ⟨hIV ht, hx.1⟩
private def cio (Z : Set E3) (t : Real) : Set E2 := {x | toE3 x t ∈ Z}
private def dWc (G₀ D : Qb (𝓡 3) (𝓡 3) E3 E3 ∞)
    (p : S2) : E3 := D (G₀ p)
theorem zx7
    (G₀ D : Qb (𝓡 3) (𝓡 3) E3 E3 ∞)
    (axY : ∀ x : E3, D x 2 = x 2)
    (asP : ∀ x : E3, x 2 = 0 → D x = x)
    (h : S2 → Real) (c : Real) (d : Qa E2 S2)
    {r scale : Real} (hr : 0 < r) (jg : 0 < scale)
    (hrs : agC r ⊆ d.source)
    (zF : ∀ x ∈ d.source, h (d x) = c - x 0 ^ 2 + x 1 ^ 2)
    (Fm : Fin 2 → Qa (Real × Real) S2)
    (v a₀ b₀ w : Fin 2 → Real)
    (hchain : ∀ i, v i < a₀ i ∧ a₀ i < b₀ i ∧ b₀ i < w i)
    (bLS : ∀ i, Icc (v i) (w i) ×ˢ ({0} : Set Real) ⊆ (Fm i).source)
    (hF : ∀ i, Qd 𝓘(Real, Real × Real) (𝓡 2) ∞ (Fm i) (Fm i).source)
    (hFi : ∀ i, Qd (𝓡 2) 𝓘(Real, Real × Real) ∞ (Fm i).symm (Fm i).target)
    (ju : ∀ i z, z ∈ (Fm i).source → h (Fm i z) = c + z.2)
    (bgb : ∀ i z, z ∈ (Fm i).source → G₀ (Fm i z) 2 = scale * z.2)
    (hdisjoint : Pairwise (fun i j => Disjoint (Fm i).target (Fm j).target))
    (agO : (⋃ i, Fm i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
      (h ⁻¹' {c}) \ d '' aiU r)
    (rP : ∀ i, range (fun j : Fin 2 × Fin 2 => d (contact r j)) ∩
      (Fm i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
        {Fm i (a₀ i, 0), Fm i (b₀ i, 0)})
    (g : S2 → E3) (hg : Qh g) (hginj : Injective g)
    {U : Set E3} (hU : IsOpen U)
    (agh : (G₀ '' sphere (0 : E3) 1) ∩ U = range g ∩ U)
    (hQU : (fun p : S2 => G₀ p) '' (d '' agC r) ⊆ U)
    (Fa : Fin 2 → Qa (Real × Real) S2)
    (a b : Fin 2 → Real) {eta : Real} (jh : 0 < eta)
    (hFa : ∀ i, Ioo (a i) (b i) ×ˢ Ioo (-eta) eta ⊆ (Fa i).source)
    (f2T : ∀ i z, z ∈ Ioo (a i) (b i) ×ˢ Ioo (-eta) eta →
      g (Fa i z) 2 = z.2)
    (hflat : ∀ i x, x ∈ Icc (a i) (b i) → ∀ t ∈ Ioo (-eta) eta,
      D (g (Fa i (x, t))) =
        g (Fa i (x, 0)) + t • (EuclideanSpace.single 2 1 : E3))
    (j₀ j₁ : Fin 2 → Fin 2) (q₀ q₁ : Fin 2 → Real)
    (hq₀ : ∀ i, q₀ i ∈ Ioo (a (j₀ i)) (b (j₀ i)))
    (hq₁ : ∀ i, q₁ i ∈ Ioo (a (j₁ i)) (b (j₁ i)))
    (aWG : ∀ i, G₀ (Fm i (a₀ i, 0)) = g (Fa (j₀ i) (q₀ i, 0)))
    (a4L : ∀ i, G₀ (Fm i (b₀ i, 0)) = g (Fa (j₁ i) (q₁ i, 0)))
    (f2R : ∀ i, G₀ (Fm i (a₀ i, 0)) ∈ U)
    (f2S : ∀ i, G₀ (Fm i (b₀ i, 0)) ∈ U)
    (A B : Fin 2 → Real → Real)
    (hA : ∀ i, Qg (A i) 0) (hB : ∀ i, Qg (B i) 0)
    (a5e : ∀ i, A i 0 = a₀ i) (aQp : ∀ i, B i 0 = b₀ i)
    (zx8 : ∀ t ∈ Icc (-eta) eta,
      (⋃ i, (fun x => toE2 (D (G₀ (Fm i (x, t / scale))))) '' Icc (A i t) (B i t)) =
        cio ((G₀.trans D) '' sphere (0 : E3) 1) t \
          cio (dWc G₀ D '' (d '' aiU r)) t)
    (S : Set E2)
    (adD : ∀ t ∈ Icc (-eta) eta,
      range (D ∘ g) ∩ {y : E3 | y 2 = t} =
        ((dWc G₀ D '' (d '' aiU r)) ∩ {y : E3 | y 2 = t}) ∪ slice S t)
    (bQv : Set E2) (eeE : IsOpen bQv)
    (f2V : toE2 '' ((dWc G₀ D '' (d '' agC r)) ∩
      {y : E3 | y 2 = 0}) ⊆ bQv) :
    ∃ (δ : Real) (C K O N : Set E2) (V : Set E3),
      0 < δ ∧ δ ≤ eta ∧ Qj C ∧ C ⊆ bQv ∧ Qj K ∧ IsOpen O ∧
      C ⊆ O ∧ Disjoint K O ∧ IsOpen N ∧ C ⊆ N ∧ N ⊆ bQv ∧ IsOpen V ∧
      dWc G₀ D '' (d '' agC r) ⊆ V ∧
      (∀ t ∈ Icc (-δ) δ,
        cio (dWc G₀ D '' (d '' agC r)) t ⊆ C) ∧
      (∀ t ∈ Icc (-δ) δ, ∀ x, toE3 x t ∈ V → x ∈ C) ∧
      (∀ t ∈ Icc (-δ) δ,
        cio (range (D ∘ g)) t \ C = cio (range (D ∘ g)) 0 \ C) ∧
      (∀ t ∈ Icc (-δ) δ,
        cio (range (D ∘ g)) t ∩ N =
          cio ((G₀.trans D) '' sphere (0 : E3) 1) t ∩ N) ∧
      ∃ Psi : Real → Qb (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Psi 0 x = x) ∧
        Qc Real ∞ (fun z : Real × E2 => Psi z.1 z.2) ∧
        Qc Real ∞ (fun z : Real × E2 => (Psi z.1).symm z.2) ∧
        (∀ t x, x ∉ K → Psi t x = x) ∧
        (∀ t x, x ∈ O → Psi t x = x) ∧
        ∀ t ∈ Icc (-δ) δ,
          Psi t '' (cio ((G₀.trans D) '' sphere (0 : E3) 1) 0 \ C) =
            cio ((G₀.trans D) '' sphere (0 : E3) 1) t \ C := by
  classical
  have af9 (i : Fin 2) := zxP
    G₀ D axY asP (Fm i) (hF i) (hFi i) jg (bgb i)
    (hchain i).1 (hchain i).2.1 (hchain i).2.2
    (fun x hx => bLS i ⟨Ioo_subset_Icc_self hx, rfl⟩)
    g hg hginj hU agh Fa a b jh hFa f2T hflat
    (j₀ i) (j₁ i) (q₀ i) (q₁ i) (hq₀ i) (hq₁ i)
    (aWG i) (a4L i) (f2R i) (f2S i)
  choose l l₀ l₁ u₁ u₀ u d₁ J aMH hd₁ afuv hJ hJsub
    R aFu hR bOY bfi W hW afm hmu zx9 zya eQh zyb
    aX7 afuw using af9
  let mu : Fin 2 → Real × Real → E2 :=
    fun i z => toE2 (D (G₀ (Fm i (R i z.1 z.2, z.1 / scale))))
  let H : S2 → E3 := dWc G₀ D
  let fqR := H '' (d '' agC r)
  let qpo := H '' (d '' aiU r)
  let Za := range (D ∘ g)
  let Zm := (G₀.trans D) '' sphere (0 : E3) 1
  let La : Real → Set E2 := cio Za
  let Lm : Real → Set E2 := cio Zm
  let Pm : Real → Set E2 := cio qpo
  have biK : Qh H := D.continuous.comp (G₀.continuous.comp continuous_subtype_val)
  have c98 : Injective H := D.injective.comp (G₀.injective.comp Subtype.val_injective)
  have a92 (i : Fin 2) (x : Real) (hx : x ∈ Icc (v i) (w i)) : H (Fm i (x, 0)) 2 = 0 := by
    change D (G₀ (Fm i (x, 0))) 2 = 0
    rw [axY, bgb i _ (bLS i
      (show (x, 0) ∈ Icc (v i) (w i) ×ˢ ({0} : Set Real) from ⟨hx, rfl⟩)), mul_zero]
  have hlv (i : Fin 2) : v i < l i := (aMH i).1
  have huw (i : Fin 2) : u i < w i := (aMH i).2.2.2.2.2.2.2.2
  have hlu (i : Fin 2) : l i < u i := by
    rcases aMH i with ⟨_, h₁, h₂, h₃, h₄, h₅, h₆, h₇, _⟩
    linarith
  have hsource (i : Fin 2) : Icc (l i) (u i) ×ˢ ({0} : Set Real) ⊆ (Fm i).source :=
    (prod_mono (Icc_subset_Icc (hlv i).le (huw i).le) Subset.rfl).trans (bLS i)
  have zyc (i : Fin 2) (x : Real) : mu i (0, x) = toE2 (H (Fm i (x, 0))) := by
    simp only [mu, aFu, zero_div, H, dWc]
  have zyd : Pairwise (fun i j =>
      Disjoint (mu i '' (({0} : Set Real) ×ˢ Icc (l i) (u i)))
        (mu j '' (({0} : Set Real) ×ˢ Icc (l j) (u j)))) := by
    have hdisj := zxM Fm l u
      hsource hdisjoint H c98
      (fun i x hx => a92 i x (Icc_subset_Icc (hlv i).le (huw i).le hx))
      (fun i t x => R i t x) aFu
    have himage (i : Fin 2) :
        mu i '' (({0} : Set Real) ×ˢ Icc (l i) (u i)) =
          (fun z : Real × Real => toE2 (H (Fm i (R i z.1 z.2, z.1)))) ''
            (({0} : Set Real) ×ˢ Icc (l i) (u i)) := by
      apply image_congr
      rintro ⟨t, x⟩ ⟨ht, _⟩
      have ht0 : t = 0 := ht
      subst t
      simp only [mu, H, dWc, zero_div]
    intro i j hij
    rw [himage, himage]
    exact hdisj hij
  have zye (i : Fin 2) : a₀ i < l₁ i ∧ l₁ i ≤ u₁ i ∧ u₁ i < b₀ i :=
    ⟨(aMH i).2.2.2.1, (aMH i).2.2.2.2.1.le, (aMH i).2.2.2.2.2.1⟩
  obtain ⟨bGq, hBcompact, hQB⟩ := zxK
    d hr hrs zF Fm v w a₀ b₀ hchain bLS ju hdisjoint agO rP H biK c98
    (fun i x hx => a92 i x (Icc_subset_Icc (hchain i).1.le (hchain i).2.2.le hx))
    l₁ u₁ zye
  have zyf : fqR ⊆ D '' U := by
    rintro x ⟨p, hp, rfl⟩
    exact ⟨G₀ p, hQU ⟨p, hp, rfl⟩, rfl⟩
  let qpp : Set E3 := (D '' U) ∩ ({y : E3 | y 2 ≠ 0} ∪ toE2 ⁻¹' bQv)
  have r8 : Qh toE2 := by
    apply ContDiff.continuous (n := ∞) (𝕜 := Real)
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 3)).contDiff
  have eVS : IsOpen qpp :=
    (D.toHomeomorph.isOpenMap U hU).inter
      ((isClosed_eq (EuclideanSpace.proj (𝕜 := Real) (2 : Fin 3)).continuous
        continuous_const).isOpen_compl.union (eeE.preimage r8))
  have zyg : fqR ⊆ qpp := by
    intro y hy
    refine ⟨zyf hy, ?_⟩
    by_cases hy0 : y 2 = 0
    · exact Or.inr (f2V ⟨y, ⟨hy, hy0⟩, rfl⟩)
    · exact Or.inl hy0
  obtain ⟨ρ, C, O₀, V, hρ, hC, hO₀, mpO, _, hCB, hlift, iJ, hV, hQV, k39⟩ :=
    zxc fqR bGq
      eVS zyg
      (⋃ i, (fun x => toE2 (H (Fm i (x, 0)))) '' Icc (l₁ i) (u₁ i)) hBcompact hQB
  have eeF : C ⊆ bQv := by
    intro x hx
    have hh := (hlift 0 ⟨by linarith, hρ.le⟩ x hx).2
    rcases hh with hnonzero | hmem
    · exact False.elim (hnonzero rfl)
    · have heq : toE2 (toE3 x 0) = x := by ext i; fin_cases i <;> rfl
      exact heq ▸ hmem
  let η := min eta (min ρ (min (d₁ 0) (d₁ 1)))
  have hη : 0 < η := lt_min jh (lt_min hρ (lt_min (hd₁ 0) (hd₁ 1)))
  have qpq : η ≤ eta := min_le_left _ _
  have hηρ : η ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hηd (i : Fin 2) : η ≤ d₁ i := by
    have hh : η ≤ min (d₁ 0) (d₁ 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    fin_cases i
    · exact hh.trans (min_le_left _ _)
    · exact hh.trans (min_le_right _ _)
  have htime {t : Real} (ht : t ∈ Icc (-η) η) : t ∈ Icc (-eta) eta :=
    ⟨by linarith [ht.1], ht.2.trans qpq⟩
  have iG3 {t : Real} (ht : t ∈ Icc (-η) η) : t ∈ Icc (-ρ) ρ :=
    ⟨by linarith [ht.1], ht.2.trans hηρ⟩
  have fHZ (i : Fin 2) {t : Real} (ht : t ∈ Icc (-η) η) : t ∈ Icc (-(d₁ i)) (d₁ i) :=
    ⟨by linarith [ht.1, hηd i], ht.2.trans (hηd i)⟩
  have dWd : qpo ⊆ fqR := image_mono (image_mono (bJP r))
  have cip (t : Real) (ht : t ∈ Icc (-η) η) : cio fqR t ⊆ C := by
    intro x hx
    have hh := mpO (iJ (toE3 x t) hx (iG3 ht))
    have heq : toE2 (toE3 x t) = x := by ext i; fin_cases i <;> rfl
    exact heq ▸ hh
  have zyh (t : Real) (ht : t ∈ Icc (-η) η) : Pm t ⊆ C :=
    fun _ hx => cip t ht (dWd hx)
  have oW (i : Fin 2) (t : Real) (ht : t ∈ Icc (-η) η)
      (x : Real) (hx : x ∈ Icc (l i) (u i)) : mu i (t, x) ∈ Lm t := by
    let p : S2 := Fm i (R i t x, t / scale)
    have aVM : H p 2 = t := by
      change D (G₀ p) 2 = t
      rw [axY, bgb i _ (zyb i t (fHZ i ht) x hx)]
      exact mul_div_cancel₀ t jg.ne'
    have heq : toE3 (mu i (t, x)) t = H p := by
      ext k
      fin_cases k
      · rfl
      · rfl
      · exact aVM.symm
    change toE3 (mu i (t, x)) t ∈ Zm
    rw [heq]
    exact ⟨p, p.property, rfl⟩
  obtain ⟨ε, hε, hεη, ayC⟩ := zxI
    hη l u A B hA hB
    (fun i => by rw [a5e]; exact (aMH i).2.1.trans (aMH i).2.2.1)
    (fun i => by rw [a5e, aQp]; exact (hchain i).2.1)
    (fun i => by rw [aQp]; exact (aMH i).2.2.2.2.2.2.1.trans (aMH i).2.2.2.2.2.2.2.1)
    R bOY aFu J hJ bfi
    (fun i z => toE2 (D (G₀ (Fm i (z.2, z.1 / scale))))) Lm Pm C zyh
    (fun t ht => zx8 t (htime ht)) oW
  have dWe {t : Real} (ht : t ∈ Icc (-ε) ε) : t ∈ Icc (-η) η :=
    ⟨by linarith [ht.1], ht.2.trans hεη⟩
  have qpr : Zm ∩ (D '' U) = Za ∩ (D '' U) := by
    have a15 : Zm = D '' (G₀ '' sphere (0 : E3) 1) := by
      rw [image_image]
      rfl
    have hDi : Injective (fun x : E3 => D x) := D.injective
    change Zm ∩ (D '' U) = range (D ∘ g) ∩ (D '' U)
    rw [a15, ← image_inter hDi, agh, image_inter hDi, range_comp]
  have qps (t : Real) (ht : t ∈ Icc (-ε) ε) : La t ∩ C = Lm t ∩ C :=
    qpl qpr.symm
      (fun x hx => (hlift t (iG3 (dWe ht)) x hx).1)
  have zyi : Qh (fun z : Real × E2 => toE3 z.2 z.1) := by
    apply ContDiff.continuous (n := ∞) (𝕜 := Real)
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff.comp contDiff_snd
    · exact contDiff_fst
  obtain ⟨N, hN, hCN, f2W, zyj⟩ :=
    zx6
      (I := Icc (-ε) ε) isCompact_Icc hC (D.toHomeomorph.isOpenMap U hU)
      (fun z : Real × E2 => toE3 z.2 z.1) zyi eeE eeF
      (fun t ht x hx => (hlift t (iG3 (dWe ht)) x hx).1)
  have iG4 (t : Real) (ht : t ∈ Icc (-ε) ε) : La t ∩ N = Lm t ∩ N :=
    qpl qpr.symm (zyj t ht)
  have qpt (t : Real) (ht : t ∈ Icc (-ε) ε) : La t \ C = S \ C := by
    change cio Za t \ C = _
    rw [show cio Za t = toE2 '' (Za ∩ {y : E3 | y 2 = t}) from
      zxO Za t]
    exact zxN (adD t (htime (dWe ht)))
      (fun _ hx => dWd hx.1) (fun _ hx => hx.2)
      (fun y hy itC => mpO (iJ y hy itC)) (iG3 (dWe ht))
  have zyk (t : Real) (ht : t ∈ Icc (-ε) ε) : La t \ C = La 0 \ C :=
    (qpt t ht).trans (qpt 0 ⟨by linarith, hε.le⟩).symm
  have kO (i : Fin 2) (x : Real) (hx : x ∈ Icc (l₁ i) (u₁ i)) : mu i (0, x) ∉ C := by
    intro hxC
    exact disjoint_left.mp hCB hxC
      (mem_iUnion_of_mem i ⟨x, hx, (zyc i x).symm⟩)
  obtain ⟨δ, hδ, hδε, K, O, hK, hO, hCO, hKO, Psi, bWb, aMq, iG5,
      eYh, j5S, aJy⟩ := zwN
    hε l l₀ l₁ u₁ u₀ u
    (fun i => (aMH i).2.1.le)
    (fun i => (aMH i).2.2.1.trans (aMH i).2.2.2.1)
    (fun i => (aMH i).2.2.2.2.1.le)
    (fun i => (aMH i).2.2.2.2.2.1.trans (aMH i).2.2.2.2.2.2.1)
    (fun i => (aMH i).2.2.2.2.2.2.2.1.le)
    mu W hW (fun i z hz => afm i ⟨fHZ i (dWe hz.1), hz.2⟩) hmu
    (fun i t ht => zx9 i t (fHZ i (dWe ht)))
    (fun i t ht => zya i t (fHZ i (dWe ht)))
    (fun i t ht => aX7 i t (fHZ i (dWe ht))) zyd
    C hC.isClosed kO
  have iG6 {t : Real} (ht : t ∈ Icc (-δ) δ) : t ∈ Icc (-ε) ε :=
    ⟨by linarith [ht.1], ht.2.trans hδε⟩
  have htrace (t : Real) (ht : t ∈ Icc (-δ) δ) :
      Psi t '' iG2 l u mu 0 = iG2 l u mu t := by
    simp only [iG2, image_iUnion, image_image]
    apply iUnion_congr
    intro i
    exact image_congr (fun s hs => aJy i t ht s hs)
  refine ⟨δ, C, K, O, N, V, hδ, hδε.trans (hεη.trans qpq), hC, eeF, hK, hO,
    hCO, hKO, hN, hCN, f2W, hV, hQV, ?_, ?_, ?_, ?_,
    Psi, bWb, aMq, iG5, eYh, j5S, ?_⟩
  · intro t ht
    exact cip t (dWe (iG6 ht))
  · intro t ht x hx
    exact mpO (k39 t (iG3 (dWe (iG6 ht))) x hx)
  · intro t ht
    exact zyk t (iG6 ht)
  · intro t ht
    exact iG4 t (iG6 ht)
  · intro t ht
    change Psi t '' (Lm 0 \ C) = Lm t \ C
    rw [(ayC 0 ⟨by linarith, hε.le⟩).2.2.2,
      (ayC t (iG6 ht)).2.2.2]
    exact zx4 (Psi t).toEquiv C
      (iG2 l u mu 0) (iG2 l u mu t) C
      (fun x hx => j5S t x (hCO hx)) (htrace t ht) Subset.rfl
theorem zyl
    (G₀ D : Qb (𝓡 3) (𝓡 3) E3 E3 ∞)
    (axY : ∀ x : E3, D x 2 = x 2)
    (asP : ∀ x : E3, x 2 = 0 → D x = x)
    {h : S2 → Real} (hh : Ql (𝓡 2) 𝓘(Real, Real) ∞ h)
    {p : S2} (hunique : ∀ q, h q = h p →
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 → q = p)
    (hconnected : IsPreconnected (h ⁻¹' {h p}))
    (d : Qa E2 S2) (hd0 : 0 ∈ d.source) (hdp : d 0 = p)
    (hd : Qd (𝓡 2) (𝓡 2) ∞ d d.source)
    (hdi : Qd (𝓡 2) (𝓡 2) ∞ d.symm d.target)
    (zF : ∀ x ∈ d.source, h (d x) = h p - x 0 ^ 2 + x 1 ^ 2)
    {r scale : Real} (hr : 0 < r) (jg : 0 < scale)
    (hrs : agC r ⊆ d.source)
    (bgb : ∀ q : S2, G₀ q 2 = scale * (h q - h p))
    (g : S2 → E3) (hg : Qh g) (hginj : Injective g)
    (e : E2 → S2)
    (hmatch : ∀ x ∈ agC r,
      G₀ (d x) = g (e (Real.sqrt scale • x)))
    {U : Set E3} (hU : IsOpen U)
    (agh : (G₀ '' sphere (0 : E3) 1) ∩ U = range g ∩ U)
    (hQU : g '' (e '' agC (Real.sqrt scale * r)) ⊆ U)
    (Fa : Fin 2 → Qa (Real × Real) S2)
    (a aa₀ ab₀ b : Fin 2 → Real)
    (qpu : ∀ i, a i < aa₀ i ∧ aa₀ i < ab₀ i ∧ ab₀ i < b i)
    (La : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2))
    (hLa : ∀ k, Fa k.1 (bng aa₀ ab₀ k, 0) =
      e (contact (Real.sqrt scale * r) (La k)))
    {eta : Real} (jh : 0 < eta)
    (hFa : ∀ i, Ioo (a i) (b i) ×ˢ Ioo (-eta) eta ⊆ (Fa i).source)
    (f2T : ∀ i z, z ∈ Ioo (a i) (b i) ×ˢ Ioo (-eta) eta →
      g (Fa i z) 2 = z.2)
    (hflat : ∀ i x, x ∈ Icc (a i) (b i) → ∀ t ∈ Ioo (-eta) eta,
      D (g (Fa i (x, t))) =
        g (Fa i (x, 0)) + t • (EuclideanSpace.single 2 1 : E3))
    (S : Set E2)
    (adD : ∀ t ∈ Icc (-eta) eta,
      range (D ∘ g) ∩ {y : E3 | y 2 = t} =
        (((D ∘ g) '' (e '' aiU (Real.sqrt scale * r))) ∩
          {y : E3 | y 2 = t}) ∪ slice S t)
    (bQv : Set E2) (eeE : IsOpen bQv)
    (f2V : toE2 '' (((D ∘ g) '' (e '' agC (Real.sqrt scale * r))) ∩
      {y : E3 | y 2 = 0}) ⊆ bQv) :
    ∃ (δ : Real) (C K O N : Set E2) (V : Set E3),
      0 < δ ∧ δ ≤ eta ∧ Qj C ∧ C ⊆ bQv ∧ Qj K ∧ IsOpen O ∧
      C ⊆ O ∧ Disjoint K O ∧ IsOpen N ∧ C ⊆ N ∧ N ⊆ bQv ∧ IsOpen V ∧
      (D ∘ g) '' (e '' agC (Real.sqrt scale * r)) ⊆ V ∧
      (∀ t ∈ Icc (-δ) δ,
        cio ((D ∘ g) '' (e '' agC (Real.sqrt scale * r))) t ⊆ C) ∧
      (∀ t ∈ Icc (-δ) δ, ∀ x, toE3 x t ∈ V → x ∈ C) ∧
      (∀ t ∈ Icc (-δ) δ,
        cio (range (D ∘ g)) t \ C = cio (range (D ∘ g)) 0 \ C) ∧
      (∀ t ∈ Icc (-δ) δ,
        cio (range (D ∘ g)) t ∩ N =
          cio ((G₀.trans D) '' sphere (0 : E3) 1) t ∩ N) ∧
      ∃ Psi : Real → Qb (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Psi 0 x = x) ∧
        Qc Real ∞ (fun z : Real × E2 => Psi z.1 z.2) ∧
        Qc Real ∞ (fun z : Real × E2 => (Psi z.1).symm z.2) ∧
        (∀ t x, x ∉ K → Psi t x = x) ∧
        (∀ t x, x ∈ O → Psi t x = x) ∧
        ∀ t ∈ Icc (-δ) δ,
          Psi t '' (cio ((G₀.trans D) '' sphere (0 : E3) 1) 0 \ C) =
            cio ((G₀.trans D) '' sphere (0 : E3) 1) t \ C := by
  classical
  obtain ⟨v, w, a₀, b₀, mpQ, δM, Fm, Lm, qpv, qpw, hδM, qpx,
      zym, _, hchain, afm, hF, hFi, ju, hdisjoint, agO,
      rP, hLm, hzero, ahw⟩ :=
    zxZ hh hunique hconnected d hd0 hdp hd hdi zF hr hrs
      (div_pos jh jg)
  have zyn : 0 < mpQ := hδM.trans qpx
  obtain ⟨hε, qpy, aar⟩ := zx2
    G₀ D h p d jg hδM bgb axY (fun i z => Fm i z) a₀ b₀ qpv qpw
    hzero (fun t ht i => ⟨((ahw t ht).1 i).1, ((ahw t ht).1 i).2.1⟩)
    (fun t ht => (ahw t ht).2)
  let ε := scale * δM
  have mpR : ε ≤ eta := by
    have cO8 : δM < eta / scale := qpx.trans zym
    have hh := (lt_div_iff₀ jg).mp cO8
    dsimp [ε]
    linarith
  have htime {t : Real} (ht : t ∈ Icc (-ε) ε) : t ∈ Icc (-eta) eta :=
    ⟨by linarith [ht.1], ht.2.trans mpR⟩
  have mpS {t : Real} (ht : t ∈ Ioo (-ε) ε) : t ∈ Ioo (-eta) eta :=
    ⟨by linarith [ht.1], ht.2.trans_le mpR⟩
  obtain ⟨hclosed, hopen⟩ := zxY
    e d G₀ g jg hmatch
  have mpT : G₀ '' ((fun x => (d x : E3)) '' agC r) ⊆ U :=
    hclosed.subset.trans hQU
  have zyo : (fun q : S2 => G₀ q) '' (d '' agC r) ⊆ U := by
    simpa only [image_image] using mpT
  have mpU : dWc G₀ D '' (d '' agC r) =
      (D ∘ g) '' (e '' agC (Real.sqrt scale * r)) := by
    have heq := congrArg (fun Z : Set E3 => D '' Z) hclosed
    simpa only [image_image, dWc, Function.comp_apply] using heq
  have zyp : dWc G₀ D '' (d '' aiU r) =
      (D ∘ g) '' (e '' aiU (Real.sqrt scale * r)) := by
    have heq := congrArg (fun Z : Set E3 => D '' Z) hopen
    simpa only [image_image, dWc, Function.comp_apply] using heq
  let j₀ : Fin 2 → Fin 2 := fun i => (La.symm (Lm (i, 0))).1
  let j₁ : Fin 2 → Fin 2 := fun i => (La.symm (Lm (i, 1))).1
  let q₀ : Fin 2 → Real := fun i => bng aa₀ ab₀ (La.symm (Lm (i, 0)))
  let q₁ : Fin 2 → Real := fun i => bng aa₀ ab₀ (La.symm (Lm (i, 1)))
  have hleft (i : Fin 2) : q₀ i ∈ Ioo (a (j₀ i)) (b (j₀ i)) ∧
      G₀ (Fm i (a₀ i, 0)) = g (Fa (j₀ i) (q₀ i, 0)) ∧
      G₀ (Fm i (a₀ i, 0)) ∈ U := by
    have hh := qpn e d G₀ g hr hmatch
      (fun i z => Fa i z) (fun i z => Fm i z) a b aa₀ ab₀ a₀ b₀ qpu La Lm
      hLa hLm mpT (i, 0)
    simpa [j₀, q₀, bng] using hh
  have hright (i : Fin 2) : q₁ i ∈ Ioo (a (j₁ i)) (b (j₁ i)) ∧
      G₀ (Fm i (b₀ i, 0)) = g (Fa (j₁ i) (q₁ i, 0)) ∧
      G₀ (Fm i (b₀ i, 0)) ∈ U := by
    have hh := qpn e d G₀ g hr hmatch
      (fun i z => Fa i z) (fun i z => Fm i z) a b aa₀ ab₀ a₀ b₀ qpu La Lm
      hLa hLm mpT (i, 1)
    simpa [j₁, q₁, bng] using hh
  have zyq (i : Fin 2) (z : Real × Real) (hz : z ∈ (Fm i).source) :
      G₀ (Fm i z) 2 = scale * z.2 := by
    rw [bgb, ju i z hz]
    ring
  let A : Fin 2 → Real → Real := fun i t => qpv i (t / scale)
  let B : Fin 2 → Real → Real := fun i t => qpw i (t / scale)
  have h0 : (0 : Real) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  obtain ⟨δ, C, K, O, N, V, hδ, hδε, hC, eeF, hK, hO, hCO, hKO,
      hN, hCN, f2W, hV, hQV, cip, hVC, hsource, iG4,
      Psi, bWb, aMq, iG5, hfix, eYi, aJy⟩ :=
    zx7 G₀ D axY asP h (h p) d
      hr jg hrs zF Fm v a₀ b₀ w hchain
      (fun i z hz => afm i ⟨hz.1, by
        have hz0 : z.2 = 0 := hz.2
        rw [hz0]
        exact ⟨by linarith, zyn.le⟩⟩)
      hF hFi ju zyq hdisjoint agO rP g hg hginj hU agh zyo
      Fa a b hε (fun i z hz => hFa i ⟨hz.1, mpS hz.2⟩)
      (fun i z hz => f2T i z ⟨hz.1, mpS hz.2⟩)
      (fun i x hx t ht => hflat i x hx t (mpS ht)) j₀ j₁ q₀ q₁
      (fun i => (hleft i).1) (fun i => (hright i).1)
      (fun i => (hleft i).2.1) (fun i => (hright i).2.1)
      (fun i => (hleft i).2.2) (fun i => (hright i).2.2)
      A B (fun i => ((aar 0 h0).1 i).1) (fun i => ((aar 0 h0).1 i).2)
      (fun i => (qpy i).1) (fun i => (qpy i).2)
      (fun t ht => (aar t ht).2) S
      (fun t ht => by rw [zyp]; exact adD t (htime ht))
      bQv eeE (by rw [mpU]; exact f2V)
  refine ⟨δ, C, K, O, N, V, hδ, hδε.trans mpR, hC, eeF, hK, hO, hCO, hKO,
    hN, hCN, f2W, hV, ?_, ?_, hVC, hsource, iG4,
    Psi, bWb, aMq, iG5, hfix, eYi, aJy⟩
  · exact mpU ▸ hQV
  · exact mpU ▸ cip
end zx5
section zyr
set_option backward.isDefEq.respectTransparency false
open TopologicalSpace Poincare.Geometry.Manifold.ahV
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
private theorem toE3_toE2_of_height {y : E3} {t : Real} (hy : y 2 = t) :
    toE3 (toE2 y) t = y := by
  ext i
  fin_cases i <;> simp [toE3, toE2, hy]
private theorem toE2_toE3' (x : E2) (t : Real) : toE2 (toE3 x t) = x := by
  ext i
  fin_cases i <;> rfl
private theorem zys {f : S1 → E3}
    (hf : Ql (𝓡 1) (𝓡 3) ∞ f) (hinj : Injective f)
    (hder : ∀ q, Injective (mfderiv (𝓡 1) (𝓡 3) f q))
    {t : Real} (hh : ∀ q, f q 2 = t) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (toE2 ∘ f) := by
  have hp : Qc Real ∞ toE2 := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · change ContDiff Real ∞ (fun x : E3 => x 0)
      fun_prop
    · change ContDiff Real ∞ (fun x : E3 => x 1)
      fun_prop
  have hl : Qc Real ∞ (fun x : E2 => toE3 x t) := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · change ContDiff Real ∞ (fun x : E2 => x 0)
      fun_prop
    · change ContDiff Real ∞ (fun x : E2 => x 1)
      fun_prop
    · exact contDiff_const
  have hc := hp.contMDiff.comp hf
  have heq : (fun x : E2 => toE3 x t) ∘ (toE2 ∘ f) = f :=
    funext (fun q => toE3_toE2_of_height (hh q))
  apply Poincare.Geometry.Manifold.bj0 hc
  · intro p q hpq
    apply hinj
    calc
      f p = toE3 (toE2 (f p)) t := (toE3_toE2_of_height (hh p)).symm
      _ = toE3 (toE2 (f q)) t := congrArg (fun x => toE3 x t) hpq
      _ = f q := toE3_toE2_of_height (hh q)
  · intro p u v huv
    apply hder p
    have hd := mfderiv_comp p (hl.contMDiff.mdifferentiable (by simp) _)
      (hc.mdifferentiable (by simp) p)
    rw [heq] at hd
    rw [hd]
    change (mfderiv (𝓡 2) (𝓡 3) (fun x : E2 => toE3 x t) _)
      ((mfderiv (𝓡 1) (𝓡 2) (toE2 ∘ f) p) u) = _
    rw [huv]
    rfl
open adw
private theorem zyt {r δ : Real} (hr : 0 ≤ r) (hδ : 0 < δ) :
    ∃ θ : Real → Real, Qc Real ∞ θ ∧
      (∀ t, θ t ∈ Ioo (-δ) (r + δ)) ∧ ∀ t ∈ Icc (0 : Real) r, θ t = t := by
  obtain ⟨τ, hτ, j5w, fqM, eaJ⟩ :=
    Plane.fqN 0 r (half_pos hδ)
  refine ⟨fun t => τ t * t, hτ.mul contDiff_id, ?_, ?_⟩
  · intro t
    change τ t * t ∈ Ioo (-δ) (r + δ)
    by_cases ht : t ≤ -(δ / 2) ∨ r + δ / 2 ≤ t
    · rw [eaJ t (by simpa only [zero_sub] using ht), zero_mul]
      constructor <;> linarith
    · push Not at ht
      obtain ⟨hτ₀, hτ₁⟩ := j5w t
      by_cases ht₀ : 0 ≤ t
      · have hl : 0 ≤ τ t * t := mul_nonneg hτ₀ ht₀
        have hu : τ t * t ≤ t := by nlinarith
        constructor <;> linarith [ht.2]
      · have hl : t ≤ τ t * t := by nlinarith
        have hu : τ t * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ₀ (le_of_not_ge ht₀)
        constructor <;> linarith [ht.1]
  · intro t ht
    change τ t * t = t
    rw [fqM t ht, one_mul]
private theorem zyu
    {ι : Type*} {h : S2 → Real} (hh : Ql (𝓡 2) 𝓘(Real, Real) ∞ h)
    {a b : Real} (hab : a ≤ b)
    (l7 : ∀ q : S2, h q ∈ Icc a b → mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0)
    (γ : ι → S1 → S2) (hγ : ∀ i, Ql (𝓡 1) (𝓡 2) ∞ (γ i))
    (cQW : Injective (fun z : ι × S1 => γ z.1 z.2))
    (fqS : ∀ i q, Injective (mfderiv (𝓡 1) (𝓡 2) (γ i) q))
    (hcover : (⋃ i, range (γ i)) = h ⁻¹' {a}) :
    ∃ F : ι → Real × S1 → S2,
      (∀ i, Ql (𝓘(Real, Real).prod (𝓡 1)) (𝓡 2) ∞ (F i)) ∧
      (∀ i q, F i (0, q) = γ i q) ∧
      ∀ t ∈ Icc (0 : Real) (b - a),
        (∀ i q, h (F i (t, q)) = a + t) ∧
        Injective (fun z : ι × S1 => F z.1 (t, z.2)) ∧
        (∀ i q, Injective (mfderiv (𝓡 1) (𝓡 2) (fun z => F i (t, z)) q)) ∧
        (⋃ i, range (fun q => F i (t, q))) = h ⁻¹' {a + t} := by
  obtain ⟨U, _, _, _, kL, hreg, V, δ, Φ, hV, acR, _, hδ,
    hΦ, eYj, _, ao2⟩ :=
    f2X hh hab l7
  let := ahu hh U hreg 1 a
  let := alx hh U hreg 1 a
  have hγa (i : ι) (q : S1) : h (γ i q) = a := by
    change γ i q ∈ h ⁻¹' {a}
    exact hcover ▸ mem_iUnion_of_mem i (mem_range_self q)
  have hγU (i : ι) (q : S1) : γ i q ∈ U :=
    (inter_eq_right.mp (kL a ⟨le_rfl, hab⟩)) (hγa i q)
  let J : ι → S1 → akZ h U a := fun i q => ⟨⟨γ i q, hγU i q⟩, hγa i q⟩
  have hJ (i : ι) : Ql (𝓡 1) (𝓡 1) ∞ (J i) := by
    intro q
    exact (cxU hh 1 a U hreg (J i) q).mpr (hγ i q)
  have zyv (i : ι) (q : S1) : Injective (mfderiv (𝓡 1) (𝓡 1) (J i) q) := by
    have hcomp : aai h U a ∘ J i = γ i := rfl
    have hd := fqS i q
    rw [← hcomp, mfderiv_comp q
      ((aTb hh U hreg 1 a).mdifferentiable (by simp) _)
      ((hJ i).mdifferentiable (by simp) _)] at hd
    intro v w hvw
    apply hd
    exact congrArg (mfderiv (𝓡 1) (𝓡 2) (aai h U a) (J i q)) hvw
  obtain ⟨θ, hθ, b7l, cDc⟩ := zyt (sub_nonneg.mpr hab) hδ
  let F : ι → Real × S1 → S2 := fun i z => Φ (θ z.1, γ i z.2)
  have hF (i : ι) : Ql (𝓘(Real, Real).prod (𝓡 1)) (𝓡 2) ∞ (F i) := by
    apply contMDiffOn_univ.mp
    apply hΦ.comp ((hθ.contMDiff.comp contMDiff_fst).prodMk
      ((hγ i).comp contMDiff_snd)).contMDiffOn
    intro z _
    exact ⟨b7l z.1, acR ⟨hγU i z.2, hγa i z.2⟩⟩
  refine ⟨F, hF, ?_, ?_⟩
  · intro i q
    dsimp [F]
    rw [cDc 0 ⟨le_rfl, sub_nonneg.mpr hab⟩]
    exact eYj _ (acR ⟨hγU i q, hγa i q⟩)
  · intro t ht
    have hat : a + t ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let := ahu hh U hreg 1 (a + t)
    let := alx hh U hreg 1 (a + t)
    obtain ⟨et, het⟩ := ao2 (a + t) hat
    have heq (i : ι) : (fun q => F i (t, q)) = aai h U (a + t) ∘ et ∘ J i := by
      funext q
      dsimp [F]
      rw [cDc t ht]
      simpa only [add_sub_cancel_left, J, aai] using (het (J i q)).symm
    have emC (i : ι) (q : S1) :
        F i (t, q) = aai h U (a + t) (et (J i q)) := congrFun (heq i) q
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i q
      rw [emC i q]
      exact (et (J i q)).property
    · rintro ⟨i, q⟩ ⟨j, z⟩ he
      apply cQW
      have he' : aai h U (a + t) (et (J i q)) =
          aai h U (a + t) (et (J j z)) := by
        rw [← emC i q, ← emC j z]
        exact he
      have hj := et.injective ((bHy h U (a + t)).injective he')
      exact congrArg (aai h U a) hj
    · intro i q
      rw [heq i, mfderiv_comp q
        ((aTb hh U hreg 1 (a + t)).mdifferentiable (by simp) _)
        ((et.contMDiff.comp (hJ i)).mdifferentiable (by simp) _),
        mfderiv_comp q (et.contMDiff.mdifferentiable (by simp) _)
          ((hJ i).mdifferentiable (by simp) _)]
      exact (eGW hh U hreg 1 (a + t) _).comp
        ((et.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (zyv i q))
    · ext q
      constructor
      · intro hq
        obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hq
        change F i (t, z) ∈ h ⁻¹' {a + t}
        rw [emC i z]
        exact (et (J i z)).property
      · intro hq
        let qt : akZ h U (a + t) :=
          ⟨⟨q, (inter_eq_right.mp (kL (a + t) hat)) hq⟩, hq⟩
        have hqa : aai h U a (et.symm qt) ∈ h ⁻¹' {a} := (et.symm qt).property
        rw [← hcover] at hqa
        obtain ⟨i, z, hz⟩ := mem_iUnion.mp hqa
        refine mem_iUnion_of_mem i ⟨z, ?_⟩
        change F i (t, z) = q
        rw [emC i z]
        have hJz : J i z = et.symm qt :=
          (bHy h U a).injective hz
        change aai h U (a + t) (et (J i z)) = q
        rw [hJz, et.apply_symm_apply]
        rfl
private theorem zyw
    (G : Qb (𝓡 3) (𝓡 3) E3 E3 ∞) (p : S2) :
    Injective (mfderiv (𝓡 2) (𝓡 3) (fun q : S2 => G q) p) := by
  change Injective (mfderiv (𝓡 2) (𝓡 3) (G ∘ (Subtype.val : S2 → E3)) p)
  rw [mfderiv_comp p (G.contMDiff.mdifferentiable (by simp) (p : E3))
    ((contMDiff_coe_sphere (n := 2) (m := ∞) (E := E3) p).mdifferentiableAt (by simp))]
  apply (G.mfderivToContinuousLinearEquiv (by simp) (p : E3)).injective.comp
  convert! injective_mvfderiv_subtypeVal_sphere p
private theorem qpz {S : Set E2} (hS : S ⊆ deZ) :
    (fun p : S2 => toE2 (shear (3 / 10) p)) '' (dGL '' S) = S := by
  have hfix (x : E2) (hx : x ∈ S) : toE2 (shear (3 / 10) (dGL x)) = x := by
    ext i
    fin_cases i <;> simp [toE2, ezB (hS hx), dWf]
  rw [image_image]
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    simpa only [hfix x hx] using hx
  · intro x hx
    exact ⟨x, hx, hfix x hx⟩
private theorem zyx
    {p : S2} (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0)
    (hpz : (p : E3) 2 ∈ Ioo (3 / 5 : Real) (5 / 8))
    {a : Real} (ha : 1 ≤ a) (hap : a < height p) :
    ∃ β : Fin 2 → S1 → E2,
      (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (β i)) ∧
      Disjoint (range (β 0)) (range (β 1)) ∧
      (⋃ i, range (β i)) = {x : E2 | toE3 x a ∈ shear (3 / 10) '' sphere (0 : E3) 1} ∧
      ∃ A B : Qb (𝓡 2) (𝓡 2) E2 E2 ∞,
        A '' sphere (0 : E2) 1 = range (β 0) ∧
        B '' sphere (0 : E2) 1 = range (β 1) ∧
        B '' closedBall (0 : E2) 1 ⊆ A '' ball (0 : E2) 1 := by
  classical
  choose γ hγ hγi hγd hγr using fun i : Fin 2 => zyy i.castSucc
  have mpV : range (γ 0) = dr2 := hγr 0
  have mpW : range (γ 1) = dr3 := hγr 1
  have j5T : Disjoint (range (γ 0)) (range (γ 1)) := by
    rw [mpV, mpW]
    exact mpX
  have cQW : Injective (fun z : Fin 2 × S1 => γ z.1 z.2) := by
    rintro ⟨i, q⟩ ⟨j, z⟩ he
    have hij : i = j := by
      by_contra hn
      fin_cases i <;> fin_cases j
      · exact hn rfl
      · exact disjoint_left.mp j5T (mem_range_self q) ⟨z, he.symm⟩
      · exact disjoint_left.mp j5T (mem_range_self z) ⟨q, he⟩
      · exact hn rfl
    subst j
    exact Prod.ext rfl (hγi i he)
  have mpY : (⋃ i, range (γ i)) = height ⁻¹' {(1 : Real)} := by
    rw [ezD]
    ext q
    simp only [mem_iUnion, Fin.exists_fin_two, mpV, mpW, mem_union]
  have l7 (q : S2) (hq : height q ∈ Icc (1 : Real) a) :
      mfderiv (𝓡 2) 𝓘(Real, Real) height q ≠ 0 := by
    intro de0
    have hqp := (gNO hp hpz q
      ⟨hq.1, hq.2.trans (hap.le.trans
        (mpZ hp hpz).le) |>.trans (by norm_num)⟩).mp de0
    subst q
    exact hap.not_ge hq.2
  obtain ⟨F, hF, avB, iG7⟩ := zyu
    bYb ha l7 γ hγ cQW hγd mpY
  let G : S2 → E3 := fun q => shear (3 / 10) q
  have hG : Ql (𝓡 2) (𝓡 3) ∞ G :=
    (shear (3 / 10)).contMDiff.comp (contMDiff_coe_sphere (n := 2) (m := ∞) (E := E3))
  let c : Fin 2 → Real → S1 → E2 := fun i u q => toE2 (G (F i (u, q)))
  have hc (i : Fin 2) : Ql (𝓘(Real, Real).prod (𝓡 1)) (𝓡 2) ∞
      (fun z : Real × S1 => c i z.1 z.2) :=
    eYg.contMDiff.comp (hG.comp (hF i))
  have ju (u : Real) (hu : u ∈ Icc (0 : Real) (a - 1)) (i : Fin 2) (q : S1) :
      G (F i (u, q)) 2 = 1 + u := (iG7 u hu).1 i q
  have hci (u : Real) (hu : u ∈ Icc (0 : Real) (a - 1)) :
      Injective (fun z : Fin 2 × S1 => c z.1 u z.2) := by
    intro z w he
    apply (iG7 u hu).2.1
    apply Subtype.ext
    apply (shear (3 / 10)).injective
    calc
      G (F z.1 (u, z.2)) = toE3 (c z.1 u z.2) (1 + u) :=
        (toE3_toE2_of_height (ju u hu z.1 z.2)).symm
      _ = toE3 (c w.1 u w.2) (1 + u) := congrArg (fun x => toE3 x (1 + u)) he
      _ = G (F w.1 (u, w.2)) := toE3_toE2_of_height (ju u hu w.1 w.2)
  have j5U (i : Fin 2) (u : Real) (hu : u ∈ Icc (0 : Real) (a - 1)) :
      _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (c i u) := by
    have sO : Ql (𝓡 1) (𝓡 2) ∞ (fun q => F i (u, q)) :=
      (hF i).comp (contMDiff_const.prodMk contMDiff_id)
    apply zys (hG.comp sO)
      ((shear (3 / 10)).injective.comp (Subtype.val_injective.comp ?_)) ?_
      (ju u hu i)
    · intro q z he
      exact congrArg Prod.snd ((iG7 u hu).2.1 (a₁ := (i, q)) (a₂ := (i, z)) he)
    · intro q
      rw [mfderiv_comp q (hG.mdifferentiable (by simp) _) (sO.mdifferentiable (by simp) _)]
      exact (zyw (shear (3 / 10)) _).comp
        ((iG7 u hu).2.2.1 i q)
  have qpA (u : Real) (hu : u ∈ Icc (0 : Real) (a - 1)) :
      Disjoint (range (c 0 u)) (range (c 1 u)) := by
    apply disjoint_left.mpr
    rintro x ⟨q, hq⟩ ⟨z, hz⟩
    have := congrArg Prod.fst (hci u hu (a₁ := (0, q)) (a₂ := (1, z)) (hq.trans hz.symm))
    exact (by decide : (0 : Fin 2) ≠ 1) this
  obtain ⟨K, _, Ψ, _, _, _, _, hΨ⟩ :=
    Plane.deX.deY.zyz
      (sub_nonneg.mpr ha) c hc j5U qpA
  have hzero (i : Fin 2) : c i 0 = (fun q => toE2 (shear (3 / 10) (γ i q))) := by
    funext q
    dsimp [c, G]
    rw [avB]
  have hr₀ : range (c 0 0) = dr4 := by
    rw [hzero 0]
    change range ((fun p : S2 => toE2 (shear (3 / 10) p)) ∘ γ 0) = _
    rw [range_comp, mpV]
    apply qpz
    rw [fqT]
    exact subset_union_left
  have hr₁ : range (c 1 0) = ezE := by
    rw [hzero 1]
    change range ((fun p : S2 => toE2 (shear (3 / 10) p)) ∘ γ 1) = _
    rw [range_comp, mpW]
    apply qpz
    rw [fqT]
    exact subset_union_right
  have hu : a - 1 ∈ Icc (0 : Real) (a - 1) := ⟨sub_nonneg.mpr ha, le_rfl⟩
  have qpB (i : Fin 2) : Ψ (a - 1) '' range (c i 0) = range (c i (a - 1)) := by
    rw [← range_comp]
    exact congrArg range (funext (hΨ i (a - 1) hu))
  refine ⟨fun i => c i (a - 1), fun i => j5U i _ hu, qpA _ hu, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, q, rfl⟩ := mem_iUnion.mp hx
      refine ⟨F i (a - 1, q), (F i (a - 1, q)).property, ?_⟩
      exact (toE3_toE2_of_height (by simpa only [add_sub_cancel] using ju (a - 1) hu i q)).symm
    · rintro ⟨y, hy, he⟩
      have hya : height (⟨y, hy⟩ : S2) = 1 + (a - 1) := by
        change shear (3 / 10) y 2 = _
        rw [he]
        simp [toE3]
      have hcover := (iG7 (a - 1) hu).2.2.2
      have zyA : (⟨y, hy⟩ : S2) ∈ ⋃ i, range (fun q => F i (a - 1, q)) := by
        rw [hcover]
        exact hya
      obtain ⟨i, q, hq⟩ := mem_iUnion.mp zyA
      refine mem_iUnion_of_mem i ⟨q, ?_⟩
      change toE2 (shear (3 / 10) (F i (a - 1, q))) = x
      change F i (a - 1, q) = (⟨y, hy⟩ : S2) at hq
      rw [hq]
      exact (congrArg toE2 he).trans (toE2_toE3' x a)
  · obtain ⟨A, B, hA, hB, _, hBA⟩ := zyB
    refine ⟨A.trans (Ψ (a - 1)), B.trans (Ψ (a - 1)), ?_, ?_, ?_⟩
    · change (Ψ (a - 1) ∘ A) '' sphere (0 : E2) 1 = _
      rw [image_comp, hA, ← hr₀, qpB]
    · change (Ψ (a - 1) ∘ B) '' sphere (0 : E2) 1 = _
      rw [image_comp, hB, ← hr₁, qpB]
    · change (Ψ (a - 1) ∘ B) '' closedBall (0 : E2) 1 ⊆
        (Ψ (a - 1) ∘ A) '' ball (0 : E2) 1
      rw [image_comp, image_comp]
      exact image_mono hBA
private theorem zyC
    (G : Qb (𝓡 3) (𝓡 3) E3 E3 ∞)
    {scale c : Real} (jg : 0 < scale)
    (ju : ∀ y : E3, G y 2 = scale * (y 2 - c)) (a : Real) :
    ∃ F : Qb (𝓡 2) (𝓡 2) E2 E2 ∞,
      ∀ x, toE3 (F x) (scale * (a - c)) = G (toE3 x a) := by
  let t := scale * (a - c)
  let f : E2 → E2 := fun x => toE2 (G (toE3 x a))
  let g : E2 → E2 := fun x => toE2 (G.symm (toE3 x t))
  have bJQ (x : E2) : G (toE3 x a) 2 = t := ju _
  have b7m (x : E2) : G.symm (toE3 x t) 2 = a := by
    have he := ju (G.symm (toE3 x t))
    rw [G.apply_symm_apply] at he
    change scale * (a - c) = scale * ((G.symm (toE3 x t)) 2 - c) at he
    nlinarith
  have hleft : LeftInverse g f := by
    intro x
    dsimp [g, f]
    rw [toE3_toE2_of_height (bJQ x), G.symm_apply_apply, toE2_toE3']
  have hright : RightInverse g f := by
    intro x
    dsimp [g, f]
    rw [toE3_toE2_of_height (b7m x), G.apply_symm_apply, toE2_toE3']
  let F : Qb (𝓡 2) (𝓡 2) E2 E2 ∞ :=
    { toEquiv := ⟨f, g, hleft, hright⟩
      contMDiff_toFun :=
        (eYg.comp (G.contMDiff.contDiff.comp (j5G a))).contMDiff
      contMDiff_invFun :=
        (eYg.comp (G.symm.contMDiff.contDiff.comp (j5G t))).contMDiff }
  exact ⟨F, fun x => toE3_toE2_of_height (bJQ x)⟩
private theorem zyD
    (G : Qb (𝓡 3) (𝓡 3) E3 E3 ∞)
    (F : Qb (𝓡 2) (𝓡 2) E2 E2 ∞) {a t : Real}
    (hF : ∀ x, toE3 (F x) t = G (toE3 x a)) (S : Set E3) :
    F '' {x : E2 | toE3 x a ∈ S} = {x : E2 | toE3 x t ∈ G '' S} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨toE3 y a, hy, (hF y).symm⟩
  · rintro ⟨y, hy, he⟩
    refine ⟨F.symm x, ?_, F.apply_symm_apply x⟩
    have hxy : toE3 (F.symm x) a = y := by
      apply G.injective
      change G (toE3 (F.symm x) a) = G y
      rw [← hF, F.apply_symm_apply]
      exact he.symm
    change toE3 (F.symm x) a ∈ S
    exact hxy.symm ▸ hy
private theorem zyE
    (T D : Qb (𝓡 3) (𝓡 3) E3 E3 ∞)
    (axY : ∀ x : E3, D x 2 = x 2)
    {p : S2} (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0)
    (hpz : (p : E3) 2 ∈ Ioo (3 / 5 : Real) (5 / 8))
    {scale t : Real} (jg : 0 < scale) (ht : t < 0)
    (fdh : 1 ≤ height p + t / scale)
    (cvP : ∀ y : E3, T y 2 = scale * (y 2 - height p)) :
    ∃ β : Fin 2 → S1 → E2,
      (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (β i)) ∧
      (∀ i, Ql (𝓘(Real, Real).prod (𝓡 1)) (𝓡 2) ∞
        (fun z : Real × S1 => β i z.2)) ∧
      Disjoint (range (β 0)) (range (β 1)) ∧
      (⋃ i, range (β i)) = {x : E2 | toE3 x t ∈
        (((shear (3 / 10)).trans T).trans D) '' sphere (0 : E3) 1} ∧
      ∃ A B : Qb (𝓡 2) (𝓡 2) E2 E2 ∞,
        A '' sphere (0 : E2) 1 = range (β 0) ∧
        B '' sphere (0 : E2) 1 = range (β 1) ∧
        B '' closedBall (0 : E2) 1 ⊆ A '' ball (0 : E2) 1 := by
  let a := height p + t / scale
  have hap : a < height p := by
    have hneg := div_neg_of_neg_of_pos ht jg
    dsimp [a]
    linarith
  obtain ⟨γ, hγ, j5T, mpY, A, B, hA, hB, hBA⟩ :=
    zyx hp hpz fdh hap
  let G := T.trans D
  have bgb (y : E3) : G y 2 = scale * (y 2 - height p) := by
    change D (T y) 2 = _
    rw [axY, cvP]
  have aar : scale * (a - height p) = t := by dsimp [a]; field_simp; ring
  obtain ⟨F, hF⟩ := zyC G jg bgb a
  rw [aar] at hF
  have hβ (i : Fin 2) : _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (F ∘ γ i) := by
    apply Poincare.Geometry.Manifold.bj0
      (F.contMDiff.comp (hγ i).contMDiff) (F.injective.comp (hγ i).isEmbedding.injective)
    intro q
    rw [mfderiv_comp q (F.contMDiff.mdifferentiable (by simp) _)
      ((hγ i).contMDiff.mdifferentiable (by simp) _)]
    exact (F.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (((hγ i).isImmersion.isImmersionAt q).drR (by simp))
  refine ⟨fun i => F ∘ γ i, hβ, fun i => (hβ i).contMDiff.comp contMDiff_snd, ?_, ?_,
    A.trans F, B.trans F, ?_, ?_, ?_⟩
  · rw [range_comp, range_comp]
    apply disjoint_left.mpr
    rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
    have hyz : y = z := F.injective (hyx.trans hzx.symm)
    exact disjoint_left.mp j5T hy (hyz.symm ▸ hz)
  · simp only [range_comp]
    rw [← image_iUnion, mpY, zyD G F hF]
    rw [← image_comp]
    rfl
  · change (F ∘ A) '' sphere (0 : E2) 1 = range (F ∘ γ 0)
    rw [image_comp, hA, range_comp]
  · change (F ∘ B) '' sphere (0 : E2) 1 = range (F ∘ γ 1)
    rw [image_comp, hB, range_comp]
  · change (F ∘ B) '' closedBall (0 : E2) 1 ⊆ (F ∘ A) '' ball (0 : E2) 1
    rw [image_comp, image_comp]
    exact image_mono hBA
theorem qpC
    (T D : Qb (𝓡 3) (𝓡 3) E3 E3 ∞)
    (axY : ∀ x : E3, D x 2 = x 2)
    {p : S2} (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0)
    (hpz : (p : E3) 2 ∈ Ioo (3 / 5 : Real) (5 / 8))
    {scale : Real} (jg : 0 < scale)
    (cvP : ∀ y : E3, T y 2 = scale * (y 2 - height p)) :
    ∃ ε : Real, 0 < ε ∧ ∀ t ∈ Ico (-ε) (0 : Real),
      ∃ β : Fin 2 → S1 → E2,
        (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (β i)) ∧
        (∀ i, Ql (𝓘(Real, Real).prod (𝓡 1)) (𝓡 2) ∞
          (fun z : Real × S1 => β i z.2)) ∧
        Disjoint (range (β 0)) (range (β 1)) ∧
        (⋃ i, range (β i)) = {x : E2 | toE3 x t ∈
          (((shear (3 / 10)).trans T).trans D) '' sphere (0 : E3) 1} ∧
        ∃ A B : Qb (𝓡 2) (𝓡 2) E2 E2 ∞,
          A '' sphere (0 : E2) 1 = range (β 0) ∧
          B '' sphere (0 : E2) 1 = range (β 1) ∧
          B '' closedBall (0 : E2) 1 ⊆ A '' ball (0 : E2) 1 := by
  obtain ⟨p₀, mp0, mp1, hp₀, _⟩ := f2Y
  have mp2 : p₀ = p := gNP hp₀ hp
    (Ioo_subset_Icc_self mp0) (Ioo_subset_Icc_self hpz)
  have hph : (1 : Real) < height p := mp2 ▸ mp1.1
  refine ⟨scale * (height p - 1), mul_pos jg (sub_pos.mpr hph), ?_⟩
  intro t ht
  apply zyE T D axY hp hpz jg ht.2 _ cvP
  have hdiv : 1 - height p ≤ t / scale := (le_div_iff₀ jg).mpr (by nlinarith [ht.1])
  linarith
end zyr
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU.cjg
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "A" => (V1 × V2)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
variable {U M ι : Type*} [Qi U] [Qp ℝ U]
  [Qe M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
  {D : a9E step K j R Rim}
  {a b : K.space} {W : Set s.Carrier} {ε : ℝ}
  (N : cjg D a b W ε)
theorem mWk
    (hcard : ∀ q ∈ K.faces, q.card ≤ 3)
    (hW : W ∩ D.cMB ⊆ {D.projected a})
    {z : V3} (hz : z ∈ N.bnE.space)
    (hzJ : z ∈ interior N.support.space) (hz0 : (N.coordinates z).2 = 0)
    (O : Set V3) (hO : IsOpen O) (hzO : z ∈ O) :
    ∃ T : Qa V3 C3,
      z ∈ T.source ∧ T.source ⊆ O ∧ T z = 0 ∧
      k7 T T.source ∧
      (∀ x ∈ T.source, (N.coordinates x).2 = 0 ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, x ∈ N.bnE.space ↔ (T x).2 = 0 := by
  classical
  let ell : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp N.coordinates.toContinuousLinearMap
  have hK : N.arP.faces.Finite := N.ci7.subset N.bQ7
  have hH : N.arP.n9 (N.motion.map 1) :=
    fun face hf ↦ N.bQ6 face (N.bQ7 hf)
  have hi : InjOn N.parameter N.arP.space :=
    N.c49.mono N.bKl.subset
  have hint (x : V3) (hx : x ∈ N.arP.space)
      (hxJ : x ∈ interior N.support.space) :
      N.parameter x ∈ interior (N.parameter '' N.arP.space) := by
    rw [N.bKl]
    exact N.fv3 x (N.bKl.subset hx) hxJ
  obtain ⟨B, _hB, hBs, hcases⟩ := mOL
    N.support N.arP N.aH3 hK N.dJp
    N.parameter N.bYV hi hint ell N.motion hH
    (fun face hf hzero ↦ (N.ehi face hf).mp hzero)
    (fun p hp hpJ hp0 ↦ (N.iUh hcard hW hp hpJ hp0).1)
  have iUi : B.space = N.bnE.space := by
    rw [hBs, N.e3e, N.bKl]
  have ajv (v : V3) (hv : v ∈ N.arP.vertices)
      (hv0 : (N.coordinates v).2 ≠ 0) := N.signs v (N.bQ7 hv) hv0 (1 : I)
  rcases hcases z (iUi.symm.subset hz) hzJ hz0 with hv | he | hfree
  · have e3f : z ∈ N.fixed.space :=
      N.dJp.subset (N.aH3.vertices_subset_space hv)
    have hfix : N.motion.map 1 z = z := N.motion.a4Q 1 z e3f
    have hzK : z ∈ N.arP.vertices := N.cw5 hv
    obtain ⟨n, P, hPi, hP, hPs⟩ := N.iUa z hzK hzJ
    obtain ⟨hcount, hpos, hneg⟩ := N.mWA hcard hW hv hzJ hz0
    have mWB : N.motion.map 1 z ∈ N.bnE.vertices :=
      hfix.symm ▸ N.iUe hv
    have eip : N.motion.map 1 z ∈ interior N.dJq.space := by
      rw [N.iUc, hfix]
      exact hzJ
    have iRj : (N.coordinates (N.motion.map 1 z)).2 = 0 := hfix.symm ▸ hz0
    obtain ⟨T, hzT, hTs, hTz, aw1, hflat, ajQ⟩ :=
      khv N.arP N.bnE N.dJq
        hK N.iUb N.iUd (N.motion.map 1) hH (N.motion.map 1).injective
        z mWB eip (N.iUf z hzK).1 N.coordinates iRj
        P hP hPi hPs hcount hpos hneg ajv O hO (hfix.symm ▸ hzO)
    exact ⟨T, hfix ▸ hzT, hTs, hfix ▸ hTz, aw1, hflat, ajQ⟩
  · obtain ⟨edge, he, he2, as4, hze⟩ := he
    have heK : edge ∈ N.arP.faces := N.cw5 he
    have e3f : z ∈ N.fixed.space := N.dJp.subset
      (N.aH3.convexHull_subset_space he (intrinsicInterior_subset hze))
    obtain ⟨hpos, hneg⟩ := N.iUh hcard hW e3f hzJ hz0
    have a4o (x : V3) (hx : x ∈ edge) : N.motion.map 1 x = x :=
      N.motion.a4Q 1 x (N.dJp.subset
        (N.aH3.subset_space he hx))
    have himage : edge.image (N.motion.map 1) = edge := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        rw [a4o y hy]
        exact hy
      · intro hx
        exact Finset.mem_image.mpr ⟨x, hx, a4o x hx⟩
    let B' := hH.afc (N.motion.map 1).injective.injOn
    have eAZ : B'.space = N.bnE.space := by
      rw [hH.akX, N.e3e, N.bKl]
    obtain ⟨T, hzT, hTs, hTz, aw1, ajQ, ju⟩ :=
      khr N.arP B' hK
        (N.motion.map 1) hH (N.motion.map 1).injective rfl
        N.parameter N.bYV hi edge heK he2 ell as4
        (fun x hx ↦ by rw [a4o x hx]; exact as4 x hx) z hze
        (hint z (N.arP.convexHull_subset_space heK
          (intrinsicInterior_subset hze)) hzJ) hpos hneg ajv z
        (by rw [himage]; exact hze) O hO hzO
    obtain ⟨T', hsource, hcenter, hPL, hflat, o7⟩ := fuT
      B'.space ell T aw1 ajQ ju
    refine ⟨T', hsource.symm ▸ hzT, hsource.subset.trans hTs, hcenter z hTz,
      hPL, hflat, ?_⟩
    intro x hx
    rw [← eAZ]
    exact o7 x hx
  · obtain ⟨T, hzT, hTs, hTz, aw1, _, ajQ, ju⟩ := hfree O hO hzO
    obtain ⟨T', hsource, hcenter, hPL, hflat, o7⟩ := fuT
      B.space ell T aw1 ajQ (fun x hx ↦ (ju x hx).symm)
    refine ⟨T', hsource.symm ▸ hzT, hsource.subset.trans hTs, hcenter z hTz,
      hPL, hflat, ?_⟩
    intro x hx
    rw [← iUi]
    exact o7 x hx
end Geometry.aaU.cjg
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.Annuli
local notation "Q2" => sphere (0 : Fin 2 → ℝ) 1
theorem q49
    {E : Type*} [Qi E] [Qp ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (N : Bool → Set E) (C : Set E)
    (hdis : Disjoint (N false) (N true))
    (oD : K.space = (N false ∪ N true) ∩ C)
    (c : ∀ b, m9 1 (1 / 8) ≃ₜ N b) (hc : ∀ b, (c b).f8)
    (j8 : ∀ b x, (c b x : E) ∈ C ↔
      depth 1 x = -(1 / 8 : ℝ) ∨ depth 1 x = 1 / 8) :
    ∃ (B : Bool × Bool → SimplicialComplex ℝ E)
      (gamma : ∀ i, Q2 ≃ₜ (B i).space),
      (∀ i, B i ≤ K) ∧ (∀ i, (gamma i).f8) ∧
      Pairwise (fun i j ↦ Disjoint (B i).space (B j).space) ∧
      (∀ s, s ∈ K.faces ↔ ∃ i, s ∈ (B i).faces) ∧
      (∀ i, (B i).space ⊆ N i.1) ∧
      ∀ i x, (c i.1 x : E) ∈ (B i).space ↔
        depth 1 x = if i.2 then (1 / 8 : ℝ) else -(1 / 8 : ℝ) := by
  classical
  have hu (b : Bool) : (if b then (1 / 8 : ℝ) else -(1 / 8 : ℝ)) ∈
      Icc (-(1 / 8 : ℝ)) (1 / 8) := by cases b <;> norm_num
  have H := fun i : Bool × Bool ↦ abd7
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : 4 * (1 / 8 : ℝ) < 1)
    (hu i.2) (c i.1) (hc i.1)
  choose S g hg hcompact hSN oW using H
  have hpair : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    by_cases hb : i.1 = j.1
    · let p := (c i.1).symm ⟨x, hSN i hxi⟩
      have hp : (c i.1 p : E) = x := congrArg Subtype.val ((c i.1).apply_symm_apply _)
      have hi := (oW i p).mp (hp ▸ hxi)
      have hj : depth 1 p = if j.2 then (1 / 8 : ℝ) else -(1 / 8 : ℝ) := by
        apply (oW j p).mp
        have he := congrArg (fun b ↦ (c b p : E)) hb
        rw [← he, hp]
        exact hxj
      have hs : i.2 ≠ j.2 := fun hs ↦ hij (Prod.ext hb hs)
      rcases i with ⟨b, s⟩
      rcases j with ⟨b', t⟩
      cases s <;> cases t <;> norm_num at hi hj hs <;> linarith
    · have hx0 : x ∈ N i.1 := hSN i hxi
      have hx1 : x ∈ N j.1 := hSN j hxj
      cases hi : i.1 <;> cases hj : j.1
      · exact hb (hi.trans hj.symm)
      · exact disjoint_left.mp hdis (hi ▸ hx0) (hj ▸ hx1)
      · exact disjoint_left.mp hdis (hj ▸ hx1) (hi ▸ hx0)
      · exact hb (hi.trans hj.symm)
  have hcover : (⋃ i, S i) = K.space := by
    rw [oD]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hxN := hSN i hi
      let p := (c i.1).symm ⟨x, hxN⟩
      have hp : (c i.1 p : E) = x := congrArg Subtype.val ((c i.1).apply_symm_apply _)
      have hd := (oW i p).mp (hp ▸ hi)
      refine ⟨?_, ?_⟩
      · cases hi : i.1
        · exact Or.inl (hi ▸ hxN)
        · exact Or.inr (hi ▸ hxN)
      · rw [← hp, j8]
        cases hs : i.2
        · exact Or.inl (by simpa only [hs, Bool.false_eq_true, ite_false] using hd)
        · exact Or.inr (by simpa only [hs, ite_true] using hd)
    · rintro ⟨hxN, hxC⟩
      have H (b : Bool) (hb : x ∈ N b) : x ∈ ⋃ i, S i := by
        let p := (c b).symm ⟨x, hb⟩
        have hp : (c b p : E) = x := congrArg Subtype.val ((c b).apply_symm_apply _)
        rcases (j8 b p).mp (hp ▸ hxC) with hd | hd
        · exact mem_iUnion.mpr ⟨(b, false), hp ▸ (oW (b, false) p).mpr hd⟩
        · exact mem_iUnion.mpr ⟨(b, true), hp ▸ (oW (b, true) p).mpr hd⟩
      exact hxN.elim (H false) (H true)
  obtain ⟨B, hBK, hBS, q7⟩ := kfH K hK S
    (fun i ↦ (hcompact i).isClosed) hpair hcover
  let gamma := fun i ↦ (g i).trans (Homeomorph.setCongr (hBS i).symm)
  refine ⟨B, gamma, hBK, ?_, ?_, q7, ?_, ?_⟩
  · intro i
    obtain ⟨f, hf, hfv⟩ := hg i
    exact ⟨f, hf, hfv⟩
  · simpa only [hBS] using hpair
  · intro i
    simpa only [hBS] using hSN i
  · intro i x
    simpa only [hBS] using oW i x
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qi E] [Qp ℝ E]
  [FiniteDimensional ℝ E]
open Classical in
omit [FiniteDimensional ℝ E] in
theorem kjW
    {ι : Type*} (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (B : ι → SimplicialComplex ℝ E) (hBK : ∀ i, B i ≤ K)
    (hconn : ∀ i, IsConnected (B i).space) :
    ∃ r : ι → K.lJ.pZ.ConnectedComponent,
      (∀ i, B i ≤ K.abX (r i)) ∧
      ∀ C s, s ∈ (K.abX C).faces →
        ((∃ i, s ∈ (B i).faces) ↔ ∃ i : {i // r i = C}, s ∈ (B i.val).faces) := by
  classical
  have H := fun i ↦ K.fvN hK (hconn i)
    (SimplicialComplex.zV (hBK i))
  choose r hr using H
  have hBr (i : ι) : B i ≤ K.abX (r i) := by
    let : Fintype K.faces := hK.fintype
    let : Fintype (K.abX (r i)).faces :=
      (hK.subset (K.aqj (r i))).fintype
    intro s hs
    apply K.fvK _ (K.aqj _) (hBK i hs)
    exact hr i ((B i).convexHull_subset_space hs
      (Finset.centroid_mem_convexHull _ ((B i).nonempty_of_mem_faces hs)))
  refine ⟨r, hBr, ?_⟩
  intro C s hs
  constructor
  · rintro ⟨i, hi⟩
    have heq : r i = C := by
      by_contra hne
      obtain ⟨v, hv⟩ := (B i).nonempty_of_mem_faces hi
      exact disjoint_left.mp (K.c4W hne)
        ((K.abX (r i)).subset_space (hBr i hi) hv)
        ((K.abX C).subset_space hs hv)
    exact ⟨⟨i, heq⟩, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.val, hi⟩
open Classical in
omit [FiniteDimensional ℝ E] in
theorem f9I
    (K B : SimplicialComplex ℝ E)
    (C D : K.lJ.pZ.ConnectedComponent)
    (hBC : B ≤ K.abX C) {x : E} (hx : x ∈ B.space) :
    x ∈ (K.abX D).space ↔ C = D := by
  have hxC := SimplicialComplex.zV hBC hx
  constructor
  · intro hxD
    by_contra hne
    exact disjoint_left.mp (K.c4W hne) hxC hxD
  · rintro rfl
    exact hxC
open Classical in
theorem abdO
    {ι : Type*} [Finite ι] (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (B : ι → SimplicialComplex ℝ E) (hBK : ∀ i, B i ≤ K)
    (hdis : Pairwise (fun i j ↦ Disjoint (B i).space (B j).space))
    (gamma : ∀ i, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (B i).space)
    (kN : ∀ i, (gamma i).f8)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if ∃ i, s ∈ (B i).faces then 1 else 2) :
    ∃ r : ι → K.lJ.pZ.ConnectedComponent,
      (∀ i, B i ≤ K.abX (r i)) ∧
      ∀ C, (K.abX C).aiu ≤
        2 - (Nat.card {i // r i = C} : ℤ) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hconn (i : ι) : IsConnected (B i).space := (cVz (B i)
    (hK.subset (hBK i)) (gamma i) (kN i)).2.2.1
  obtain ⟨r, hr, hmem⟩ := kjW K hK B hBK hconn
  refine ⟨r, hr, ?_⟩
  intro C
  apply (K.abX C).f9H
    (hK.subset (K.aqj C)) ?_
    (K.bD4 C).isConnected ?_
    (fun i : {i // r i = C} ↦ B i.val) ?_ ?_
    (fun i ↦ gamma i.val) (fun i ↦ kN i.val) ?_
  · intro s hs
    obtain ⟨t, ht, htc, hst⟩ := hpure s hs.1
    exact ⟨t, K.cc8 C hs ht hst, htc, hst⟩
  · intro v hv
    rw [← SimplicialComplex.aYo,
      K.cVQ C hv,
      SimplicialComplex.aYo]
    exact abz v (K.aqj C hv)
  · intro i
    simpa only [i.property] using hr i.val
  · intro i j hij
    exact hdis (fun heq ↦ hij (Subtype.ext heq))
  · intro s hs hsc
    rw [K.cEA C hs 3, k9 s hs.1 hsc, hmem C s hs]
    split_ifs <;> rfl
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem gUI {A : Set P2} {l r L d : ℝ}
    (B : azb l r A)
    (hA : A ⊆ {p : P2 | -d < depth L p ∧ depth L p < d}) :
    A ∩ (aeD L (-d) \ B.outer.inside) = B.outer.boundary ℝ ∧
      A ∩ (closure B.inner.inside \ interior (aeD L d)) = B.inner.boundary ℝ := by
  have hPo : B.outer.boundary ℝ = closure B.outer.inside \ B.outer.inside := by
    rw [← B.outer.aDc B.aN9 B.aOa, frontier,
      (B.outer.aP6 B.aN9 B.aOa).interior_eq]
  have hPi : B.inner.boundary ℝ = closure B.inner.inside \ B.inner.inside := by
    rw [← B.inner.aDc B.aGu B.aGv, frontier,
      (B.inner.aP6 B.aGu B.aGv).interior_eq]
  have hb := b3v B
  constructor
  · ext x
    constructor
    · rintro ⟨hx, ho⟩
      exact hPo.symm.subset ⟨(B.carrier.subset hx).1, ho.2⟩
    · intro hx
      exact ⟨hb.1 hx, (a0d L (-d) x).mpr (hA (hb.1 hx)).1.le,
        (hPo.subset hx).2⟩
  · ext x
    constructor
    · rintro ⟨hx, hi⟩
      exact hPi.symm.subset ⟨hi.1, (B.carrier.subset hx).2⟩
    · intro hx
      refine ⟨hb.2 hx, (hPi.subset hx).1, ?_⟩
      intro hi
      have h := (bgn L d x).mp hi
      linarith [(hA (hb.2 hx)).2]
theorem ki9 {A : Set P2} {l r L d : ℝ}
    (B : azb l r A)
    (hA : A ⊆ {p : P2 | -d < depth L p ∧ depth L p < d})
    (aZe : aeD L d ⊆ B.outer.inside) :
    (∀ x ∈ aeD L (-d) \ B.outer.inside,
      x ∈ m9 L d ∧ depth L x < d) ∧
      ∀ x ∈ closure B.inner.inside \ interior (aeD L d),
        x ∈ m9 L d ∧ -d < depth L x := by
  have o9 := (ehW B hA).2.2.1
  constructor
  · intro x hx
    have hlo := (a0d L (-d) x).mp hx.1
    have hhi : depth L x < d := lt_of_not_ge fun h ↦
      hx.2 (aZe ((a0d L d x).mpr h))
    exact ⟨arO.mpr ⟨hlo, hhi.le⟩, hhi⟩
  · intro x hx
    have hlo := (bgn L (-d) x).mp
      (o9 (subset_closure (B.nested hx.1)))
    have hhi : depth L x ≤ d := le_of_not_gt fun h ↦
      hx.2 ((bgn L d x).mpr h)
    exact ⟨arO.mpr ⟨hlo.le, hhi⟩, hlo⟩
theorem aba9
    {A₀ A₁ : Set P2} {l₀ r₀ l₁ r₁ L d : ℝ}
    (B₀ : azb l₀ r₀ A₀) (B₁ : azb l₁ r₁ A₁)
    (hA₀ : A₀ ⊆ {p : P2 | -d < depth L p ∧ depth L p < d})
    (hA₁ : A₁ ⊆ {p : P2 | -d < depth L p ∧ depth L p < d})
    (aF5 : closure B₁.outer.inside ⊆ B₀.inner.inside) :
    (A₀ ∪ A₁) ∩ (aeD L (-d) \ B₀.outer.inside) = B₀.outer.boundary ℝ ∧
      (A₀ ∪ A₁) ∩ (closure B₁.inner.inside \ interior (aeD L d)) =
        B₁.inner.boundary ℝ := by
  have hO := (gUI B₀ hA₀).1
  have hI := (gUI B₁ hA₁).2
  constructor
  · ext x
    constructor
    · rintro ⟨(hx | hx), ho⟩
      · exact hO.subset ⟨hx, ho⟩
      · exact (ho.2 (B₀.nested (subset_closure (aF5 (B₁.carrier.subset hx).1)))).elim
    · intro hx
      exact ⟨Or.inl (hO.symm.subset hx).1, (hO.symm.subset hx).2⟩
  · ext x
    constructor
    · rintro ⟨(hx | hx), hi⟩
      · exact ((B₀.carrier.subset hx).2
          (aF5 (subset_closure (B₁.nested hi.1)))).elim
      · exact hI.subset ⟨hx, hi⟩
    · intro hx
      exact ⟨Or.inr (hI.symm.subset hx).1, (hI.symm.subset hx).2⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem q5w
    {X ι : Type*} [Qe X]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {A₀ A₁ : Set P2} {L d : ℝ}
    (B₀ : azb L d A₀) (B₁ : azb L d A₁)
    (H : closure B₁.inner.inside ≃ₜ closure B₀.inner.inside) (hH : H.f8)
    (p8 : ∀ (p : m9 L d) (hp : depth L p = d),
      (H ⟨B₁.chart p, (B₁.inner.aK1 B₁.aGu
        B₁.aGv).1 ((B₁.beE p).mpr hp)⟩ : P2) = B₀.chart p)
    (f a : P2 → X) (hf : e5 e f (closure B₁.inner.inside))
    (ha : e5 e a (m9 L d))
    (eDi : ∀ p : m9 L d, depth L p = -d → a p = f (B₀.chart p))
    (duk : ∀ p : m9 L d, depth L p = d → a p = f (B₁.chart p)) :
    ∃ v : P2 → X, e5 e v (closure B₀.outer.inside) ∧
      (∀ x : closure B₁.inner.inside, v (H x) = f x) ∧
      (∀ p : m9 L d, v (B₀.chart p) = a p) ∧
      EqOn v f (B₀.outer.boundary ℝ) ∧
      v '' closure B₀.outer.inside = f '' closure B₁.inner.inside ∪ a '' m9 L d := by
  classical
  obtain ⟨rI, hrI, cMv⟩ := hH.symm
  obtain ⟨rC, hrC, cEN⟩ := B₀.bwT.symm
  have hI := B₀.inner.aK1 B₀.aGu B₀.aGv
  have hQ := B₁.inner.aK1 B₁.aGu B₁.aGv
  have hi : closure B₀.inner.inside ⊆ closure B₀.outer.inside := B₀.nested.trans subset_closure
  have cw1 : MapsTo rI (closure B₀.inner.inside) (closure B₁.inner.inside) := by
    intro x hx
    rw [← cMv ⟨x, hx⟩]
    exact (H.symm ⟨x, hx⟩).property
  have bzk : MapsTo rC A₀ (m9 L d) := by
    intro x hx
    rw [← cEN ⟨x, hx⟩]
    exact (B₀.chart.symm ⟨x, hx⟩).property
  have mTY (p : m9 L d) : rC (B₀.chart p) = p := by
    rw [← cEN, B₀.chart.symm_apply_apply]
  have jU (x : A₀) : (B₀.chart ⟨rC x, bzk x.property⟩ : P2) = x := by
    have hp : (⟨rC x, bzk x.property⟩ : m9 L d) = B₀.chart.symm x :=
      Subtype.ext (cEN x).symm
    rw [hp, B₀.chart.apply_symm_apply]
  have hcover : closure B₀.inner.inside ∪ A₀ = closure B₀.outer.inside := by
    conv_lhs => rhs; rw [B₀.carrier]
    ext x
    constructor
    · rintro (hx | hx)
      exacts [hi hx, hx.1]
    · intro hx
      by_cases h : x ∈ B₀.inner.inside
      · exact Or.inl (subset_closure h)
      · exact Or.inr ⟨hx, h⟩
  obtain ⟨KI, hKI, aXA, gUQ⟩ := hrI
  obtain ⟨KC, hKC, bBv, gUR⟩ := hrC
  have hfi : e5 e (f ∘ rI) KI.space :=
    hf.afH KI hKI ⟨KI, hKI, rfl, gUQ⟩
      (fun _ hx ↦ cw1 (aXA.subset hx))
  have hfa : e5 e (a ∘ rC) KC.space :=
    ha.afH KC hKC ⟨KC, hKC, rfl, gUR⟩
      (fun _ hx ↦ bzk (bBv.subset hx))
  obtain ⟨v, hv, hvi, hvc⟩ := bJ8 lV KI KC hKI hKC hfi hfa (by
    intro x hxi hxc
    have hxI := aXA.subset hxi
    have hxC := bBv.subset hxc
    have hxb : x ∈ B₀.inner.boundary ℝ := by
      rw [← B₀.inner.aDc B₀.aGu B₀.aGv,
        frontier, (B₀.inner.aP6 B₀.aGu B₀.aGv).interior_eq]
      exact ⟨hxI, (B₀.carrier.subset hxC).2⟩
    let p : m9 L d := ⟨rC x, bzk hxC⟩
    have hcp : (B₀.chart p : P2) = x := jU ⟨x, hxC⟩
    have hp : depth L p = d := (B₀.beE p).mp (hcp.symm ▸ hxb)
    have hv : rI x = B₁.chart p := by
      rw [← hcp, ← p8 p hp, ← cMv, H.symm_apply_apply]
    exact (congrArg f hv).trans (duk p hp).symm)
  have hdom : KI.space ∪ KC.space = closure B₀.outer.inside := by
    rwa [aXA, bBv]
  have eXb (x : closure B₁.inner.inside) : v (H x) = f x := by
    rw [hvi (aXA.symm.subset (H x).property)]
    change f (rI (H x)) = f x
    rw [← cMv, H.symm_apply_apply]
  have bY2 (p : m9 L d) : v (B₀.chart p) = a p := by
    rw [hvc (bBv.symm.subset (B₀.chart p).property)]
    change a (rC (B₀.chart p)) = a p
    rw [mTY]
  refine ⟨v, hdom ▸ hv, eXb, bY2, ?_, ?_⟩
  · intro x hx
    have hxC := (b3v B₀).1 hx
    let p : m9 L d := ⟨rC x, bzk hxC⟩
    have hcp : (B₀.chart p : P2) = x := jU ⟨x, hxC⟩
    rw [← hcp, bY2]
    exact eDi p ((B₀.dug p).mp (hcp.symm ▸ hx))
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hcover.symm.subset hx with hi | hc
      · exact Or.inl ⟨rI x, cw1 hi, (hvi (aXA.symm.subset hi)).symm⟩
      · exact Or.inr ⟨rC x, bzk hc, (hvc (bBv.symm.subset hc)).symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨H ⟨x, hx⟩, hi (H ⟨x, hx⟩).property, eXb ⟨x, hx⟩⟩
      · exact ⟨B₀.chart ⟨p, hp⟩, hcover.subset (Or.inr (B₀.chart ⟨p, hp⟩).property),
          bY2 ⟨p, hp⟩⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem abb5
    {X : Type*} (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {A₀ A₁ : Set P2} {L d : ℝ}
    (B₀ : azb L d A₀) (B₁ : azb L d A₁)
    (h₀ : closure B₀.outer.inside ⊆ interior J.space)
    (h₁ : closure B₁.outer.inside ⊆ interior J.space)
    (hdis : Disjoint (closure B₀.outer.inside) (closure B₁.outer.inside))
    (H : closure B₀.inner.inside ≃ₜ closure B₁.inner.inside) (hH : H.f8)
    (f g : P2 → X)
    (aYq : ∀ x : closure B₀.inner.inside, g (H x) = f x)
    (aWN : ∀ x : closure B₁.inner.inside, g (H.symm x) = f x)
    (hout : EqOn g f (J.space \ (B₀.outer.inside ∪ B₁.outer.inside)))
    (af9 : ∀ z ∈ A₀ ∪ A₁, ∀ w ∈ J.space, g w = g z → w = z) :
    let K := (closure B₀.inner.inside ∪ closure B₁.inner.inside) ∪
      (J.space \ (B₀.outer.inside ∪ B₁.outer.inside))
    ∃ j : K → P2,
      K ⊆ J.space ∧ Function.Injective j ∧ Continuous j ∧ range j = K ∧
      (∀ x, g (j x) = f x) ∧
      (∀ x, j x ∈ frontier J.space ↔ (x : P2) ∈ frontier J.space) ∧
      (∀ x : closure B₀.inner.inside, j ⟨x, Or.inl (Or.inl x.property)⟩ = (H x : P2)) ∧
      (∀ x : closure B₁.inner.inside, j ⟨x, Or.inl (Or.inr x.property)⟩ = (H.symm x : P2)) ∧
      (∀ x : {x : P2 // x ∈ J.space \ (B₀.outer.inside ∪ B₁.outer.inside)},
        j ⟨x, Or.inr x.property⟩ = x) ∧
      range j ∪ (A₀ ∪ A₁) = J.space ∧
      {v : P2 × P2 | v.1 ∈ J.space ∧ v.2 ∈ J.space ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
        (fun v : K × K ↦ (j v.1, j v.2)) ''
          {v | f v.1 = f v.2 ∧ (v.1 : P2) ≠ v.2} ∧
      aac g J.space = j '' {x : K | ∃ y : K, f x = f y ∧ (x : P2) ≠ y} ∧
      ∃ F : P2 → P2, fF F K ∧ ∀ x : K, F x = j x := by
  classical
  dsimp only
  let I₀ := closure B₀.inner.inside
  let I₁ := closure B₁.inner.inside
  let O := J.space \ (B₀.outer.inside ∪ B₁.outer.inside)
  let K := (I₀ ∪ I₁) ∪ O
  have hi₀ : I₀ ⊆ interior J.space := B₀.nested.trans (subset_closure.trans h₀)
  have hi₁ : I₁ ⊆ interior J.space := B₁.nested.trans (subset_closure.trans h₁)
  have bY3 : Disjoint I₀ I₁ := hdis.mono
    (B₀.nested.trans subset_closure) (B₁.nested.trans subset_closure)
  obtain ⟨hcover, _, _, _, _, _, b3y, _, _, _⟩ :=
    q5z B₀ B₁ (h₀.trans interior_subset)
      (h₁.trans interior_subset) hdis
  obtain ⟨KO, hKO, c5t, _⟩ := q5y J hJ B₀ B₁ h₀ h₁ hdis
  have cMw : IsClosed O := by
    dsimp only [O]
    rw [← c5t]
    exact (KO.adC hKO).isClosed
  let j0 : I₀ → P2 := fun x ↦ H x
  let j1 : I₁ → P2 := fun x ↦ H.symm x
  let jA := bBt bY3 j0 j1
  let jB : O → P2 := Subtype.val
  let j := bBt b3y jA jB
  have hr0 : range j0 = I₁ := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (H y).property,
      fun hx ↦ ⟨H.symm ⟨x, hx⟩, congrArg Subtype.val (H.apply_symm_apply _)⟩⟩
  have hr1 : range j1 = I₀ := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (H.symm y).property,
      fun hx ↦ ⟨H ⟨x, hx⟩, congrArg Subtype.val (H.symm_apply_apply _)⟩⟩
  have hrA : range jA = I₀ ∪ I₁ := by
    rw [c5d, hr0, hr1, union_comm]
  have hrB : range jB = O := Subtype.range_val
  have hr : range j = K := by rw [c5d, hrA, hrB]
  have hAi : Function.Injective jA := dYP bY3
    (Subtype.val_injective.comp H.injective) (Subtype.val_injective.comp H.symm.injective)
    (by rw [hr0, hr1]; exact bY3.symm)
  have hji : Function.Injective j := dYP b3y hAi
    Subtype.val_injective (by rwa [hrA, hrB])
  have hAc : Continuous jA := eCZ bY3 isClosed_closure
    isClosed_closure (continuous_subtype_val.comp H.continuous)
    (continuous_subtype_val.comp H.symm.continuous)
  have hjc : Continuous j := eCZ b3y
    (isClosed_closure.union isClosed_closure) cMw hAc continuous_subtype_val
  have cVZ (x : (I₀ ∪ I₁ : Set P2)) : g (jA x) = f x :=
    dYQ bY3 aYq aWN x
  have aas (x : K) : g (j x) = f x :=
    dYQ b3y cVZ (fun y ↦ hout y.property) x
  have hcov : range j ∪ (A₀ ∪ A₁) = J.space := by
    rw [hr]
    apply (Set.ext fun x ↦ ?_).trans hcover
    simp only [K, I₀, I₁, O, mem_union]
    tauto
  have hKsub : K ⊆ J.space := union_subset
    (union_subset (hi₀.trans interior_subset) (hi₁.trans interior_subset)) sdiff_subset
  have mT0 (x : (I₀ ∪ I₁ : Set P2)) : jA x ∈ frontier J.space ↔ (x : P2) ∈ frontier J.space :=
    iff_of_false
      (fun h ↦ disjoint_left.mp disjoint_interior_frontier
        (union_subset hi₀ hi₁ (hrA.subset (mem_range_self x))) h)
      (fun h ↦ disjoint_left.mp disjoint_interior_frontier (union_subset hi₀ hi₁ x.property) h)
  have hbd (x : K) : j x ∈ frontier J.space ↔ (x : P2) ∈ frontier J.space := by
    rcases x.property with hx | hx
    · rw [show j x = jA ⟨x, hx⟩ from cja b3y jA jB x hx]
      exact mT0 ⟨x, hx⟩
    · rw [show j x = jB ⟨x, hx⟩ from cwS b3y jA jB x hx]
  refine ⟨j, hKsub, hji, hjc, hr, aas, hbd, ?_, ?_, ?_, hcov,
    eCR j hji hcov aas af9,
    e2r j hji hcov aas af9, ?_⟩
  · intro x
    exact (cja b3y jA jB _ (Or.inl x.property)).trans
      (cja bY3 j0 j1 _ x.property)
  · intro x
    exact (cja b3y jA jB _ (Or.inr x.property)).trans
      (cwS bY3 j0 j1 _ x.property)
  · intro x
    exact cwS b3y jA jB _ x.property
  · have hHs := hH.symm
    obtain ⟨F0, hF0, abb6⟩ := hH
    obtain ⟨F1, hF1, abb7⟩ := hHs
    have hid : fF (id : P2 → P2) O :=
      ⟨KO, hKO, c5t, KO.wY (ContinuousAffineMap.id ℝ P2)⟩
    exact dY5 b3y jA jB
      (dY5 bY3 j0 j1
        ⟨F0, hF0, fun x ↦ (abb6 x).symm⟩ ⟨F1, hF1, fun x ↦ (abb7 x).symm⟩)
      ⟨id, hid, fun _ ↦ rfl⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem abbE
    {X ι : Type*} [Qe X] [T2Space X]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {A : Fin 2 → Set P2} {L d b : ℝ}
    (B : ∀ k, azb L d (A k))
    (ate : closure (B 0).outer.inside ⊆ interior J.space)
    (ake : closure (B 1).outer.inside ⊆ (B 0).inner.inside)
    (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (f : P2 → X) (hf : e5 e f J.space)
    (τ : C3 → X) (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)))
    (hvalue : ∀ (k : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
      f ((B k).chart ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
        ax1 hd oT _ u⟩) = τ (a05 k u, s))
    (aHl : J.space ∩ f ⁻¹' (τ '' aeU L d) = A 0 ∪ A 1) :
    ∃ (H : closure (B 1).inner.inside ≃ₜ closure (B 0).inner.inside)
      (copy : P2 → P2) (a g : P2 → X),
      H.f8 ∧ fF copy (closure (B 1).inner.inside) ∧
      (∀ x : closure (B 1).inner.inside, copy x = (H x : P2)) ∧
      copy '' closure (B 1).inner.inside = closure (B 0).inner.inside ∧
      Topology.IsEmbedding (fun p : m9 L d ↦ a p) ∧
      e5 e a (m9 L d) ∧
      a '' m9 L d ⊆ τ '' aeU L d ∧
      e5 e g J.space ∧
      (∀ x : closure (B 1).inner.inside, g (copy x) = f x) ∧
      EqOn g f (J.space \ (B 0).outer.inside) ∧ EqOn g f (frontier J.space) ∧
      (∀ p : m9 L d, g ((B 0).chart p) = a p) ∧
      (∀ z ∈ A 0, ∀ w ∈ J.space, g w = g z → w = z) ∧
      g '' J.space = (f '' closure (B 1).inner.inside ∪
        f '' (J.space \ (B 0).outer.inside)) ∪ a '' m9 L d := by
  classical
  obtain ⟨eb, H, copy, O, _heb, hH, hcopy, fvF, mTV, fq, p8,
    iSN, hO, hOs, hcover, duj, dI3, hdis, hQS, lW⟩ :=
    q5t J hJ (B 0) (B 1) ate ake
  obtain ⟨iG0, kjf, _⟩ := abbF (B 0) (B 1)
    (ate.trans interior_subset) ake
  obtain ⟨a, b3x, a3w, cw0, _haperiod, eDi, duk⟩ :=
    iSO e lV hd oT hb hbd A
      (fun k ↦ (B k).chart) f τ hτ abD hvalue 0
  obtain ⟨rI, hrI, cMv⟩ := hH.symm
  obtain ⟨rC, hrC, cEN⟩ := (B 0).bwT.symm
  have cw1 : MapsTo rI (closure (B 0).inner.inside) (closure (B 1).inner.inside) := by
    intro x hx
    rw [← cMv ⟨x, hx⟩]
    exact (H.symm ⟨x, hx⟩).property
  have bzk : MapsTo rC (A 0) (m9 L d) := by
    intro x hx
    rw [← cEN ⟨x, hx⟩]
    exact ((B 0).chart.symm ⟨x, hx⟩).property
  have kjg (x : closure (B 1).inner.inside) : rI (copy x) = x := by
    rw [fvF, ← cMv, H.symm_apply_apply]
  have abbG (x : closure (B 0).inner.inside) : copy (rI x) = x := by
    rw [← cMv, fvF, H.apply_symm_apply]
  have mTW (p : m9 L d) : rC ((B 0).chart p) = p := by
    rw [← cEN, (B 0).chart.symm_apply_apply]
  have jU (x : A 0) : ((B 0).chart ⟨rC x, bzk x.property⟩ : P2) = x := by
    have hp : (⟨rC x, bzk x.property⟩ : m9 L d) = (B 0).chart.symm x :=
      Subtype.ext (cEN x).symm
    rw [hp, (B 0).chart.apply_symm_apply]
  have iSP (x : P2) (hx : x ∈ (B 0).outer.boundary ℝ) : a (rC x) = f x := by
    have hxA := (b3v (B 0)).1 hx
    let p : m9 L d := ⟨rC x, bzk hxA⟩
    have hcp : ((B 0).chart p : P2) = x := jU ⟨x, hxA⟩
    exact (eDi p (((B 0).dug p).mp (hcp.symm ▸ hx))).trans (congrArg f hcp)
  have gUP (x : P2) (hx : x ∈ (B 0).inner.boundary ℝ) :
      a (rC x) = f (rI x) := by
    have hxI := ((B 0).inner.aK1
      (B 0).aGu (B 0).aGv).1 hx
    have hxA := (b3v (B 0)).2 hx
    let p : m9 L d := ⟨rC x, bzk hxA⟩
    have hcp : ((B 0).chart p : P2) = x := jU ⟨x, hxA⟩
    have hp : depth L p = d := ((B 0).beE p).mp (hcp.symm ▸ hx)
    have hc1 : ((B 1).chart p : P2) ∈ closure (B 1).inner.inside :=
      ((B 1).inner.aK1 (B 1).aGu
        (B 1).aGv).1 (((B 1).beE p).mpr hp)
    have hval : rI x = (B 1).chart p := by
      rw [← hcp, ← p8 p hp]
      exact kjg ⟨(B 1).chart p, hc1⟩
    exact (duk p hp).trans (congrArg f hval.symm)
  obtain ⟨KI, hKI, aXA, gUQ⟩ := hrI
  obtain ⟨KC, hKC, bBv, gUR⟩ := hrC
  have hfi : e5 e (f ∘ rI) KI.space :=
    hf.afH KI hKI ⟨KI, hKI, rfl, gUQ⟩
      (fun _ hx ↦ hQS (cw1 (aXA.subset hx)))
  have hfo : e5 e f O.space :=
    hf.restrict_finite O hO (hOs.subset.trans sdiff_subset)
  have hfa : e5 e (a ∘ rC) KC.space :=
    a3w.afH KC hKC ⟨KC, hKC, rfl, gUR⟩
      (fun _ hx ↦ bzk (bBv.subset hx))
  obtain ⟨v, bY1, hvi, hvo⟩ := bJ8 lV KI O hKI hO hfi hfo
    (fun x hxi hxo ↦ (disjoint_left.mp hdis (aXA.subset hxi) hxo).elim)
  obtain ⟨KR, hKR, dul⟩ := KI.a8k O hKI hO
  have hvR : e5 e v KR.space := by simpa only [dul] using bY1
  obtain ⟨g, abw, hgr, hga⟩ := bJ8 lV KR KC hKR hKC hvR hfa (by
    intro x hxr hxc
    rcases dul.subset hxr with hxi | hxo
    · rw [hvi hxi]
      exact (gUP x (duj.subset ⟨aXA.subset hxi, bBv.subset hxc⟩)).symm
    · rw [hvo hxo]
      exact (iSP x (dI3.subset ⟨bBv.subset hxc, hxo⟩)).symm)
  have hdom : KR.space ∪ KC.space = J.space := by
    rw [dul, aXA, bBv, union_right_comm]
    exact hcover
  have hgi (x : P2) (hx : x ∈ closure (B 0).inner.inside) : g x = f (rI x) :=
    (hgr (dul.symm.subset (Or.inl (aXA.symm.subset hx)))).trans (hvi (aXA.symm.subset hx))
  have hgo : EqOn g f O.space := fun x hx ↦
    (hgr (dul.symm.subset (Or.inr hx))).trans (hvo hx)
  have hgc (x : P2) (hx : x ∈ A 0) : g x = a (rC x) := hga (bBv.symm.subset hx)
  have c4V (x : closure (B 1).inner.inside) : g (copy x) = f x := by
    rw [hgi (copy x) (iSN.subset (mem_image_of_mem copy x.property)), kjg x]
  have dY4 (p : m9 L d) : g ((B 0).chart p) = a p := by
    rw [hgc _ ((B 0).chart p).property, mTW p]
  have iSQ : InjOn g (A 0) := by
    intro x hx y hy heq
    rw [hgc x hx, hgc y hy] at heq
    have hp := b3x.injective (a₁ := ⟨rC x, bzk hx⟩) (a₂ := ⟨rC y, bzk hy⟩) heq
    exact (jU ⟨x, hx⟩).symm.trans
      ((congrArg (fun p ↦ ((B 0).chart p : P2)) hp).trans (jU ⟨y, hy⟩))
  have af9 : ∀ z ∈ A 0, ∀ w ∈ J.space, g w = g z → w = z := by
    intro z hz w hw hwz
    have abbH : g z ∈ τ '' aeU L d := by
      rw [hgc z hz]
      exact cw0 (mem_image_of_mem a (bzk hz))
    have kjh : g w ∈ τ '' aeU L d := hwz.symm ▸ abbH
    rcases hcover.symm.subset hw with (hwI | hwA) | hwO
    · rw [hgi w hwI] at kjh
      have mTX : rI w ∈ (B 1).inner.boundary ℝ := kjf.subset
        ⟨aHl.subset ⟨hQS (cw1 hwI), kjh⟩, cw1 hwI⟩
      have hwb0 : w ∈ (B 0).inner.boundary ℝ := by
        have h := (fq ⟨rI w, cw1 hwI⟩).mpr mTX
        rwa [abbG ⟨w, hwI⟩] at h
      exact iSQ ((b3v (B 0)).2 hwb0) hz hwz
    · exact iSQ hwA hz hwz
    · rw [hgo hwO] at kjh
      have mTX := iG0.subset ⟨aHl.subset ⟨(hOs.subset hwO).1, kjh⟩,
        hOs.subset hwO⟩
      exact iSQ ((b3v (B 0)).1 mTX) hz hwz
  refine ⟨H, copy, a, g, hH, hcopy, fvF, iSN, b3x, a3w, cw0,
    hdom ▸ abw, c4V, fun x hx ↦ hgo (hOs.symm.subset hx),
    fun x hx ↦ hgo (lW hx), dY4, af9, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hcover.symm.subset hx with (hxI | hxA) | xQ
    · exact Or.inl (Or.inl ⟨rI x, cw1 hxI, (hgi x hxI).symm⟩)
    · exact Or.inr ⟨rC x, bzk hxA, (hgc x hxA).symm⟩
    · exact Or.inl (Or.inr ⟨x, hOs.subset xQ, (hgo xQ).symm⟩)
  · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨p, hp, rfl⟩)
    · exact ⟨copy x, hcover.subset (Or.inl (Or.inl
        (iSN.subset (mem_image_of_mem copy hx)))), c4V ⟨x, hx⟩⟩
    · exact ⟨x, hx.1, hgo (hOs.symm.subset hx)⟩
    · exact ⟨(B 0).chart ⟨p, hp⟩,
        hcover.subset (Or.inl (Or.inr ((B 0).chart ⟨p, hp⟩).property)), dY4 ⟨p, hp⟩⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem gUJ
    {A : Set P2} {l r : ℝ} (B : azb l r A) (hr : 0 < r)
    (p : m9 l r) (hp : depth l p = 0) :
    (B.chart p : P2) ∈ B.outer.inside \ closure B.inner.inside := by
  have hx := B.carrier.subset (B.chart p).property
  have ho : B.outer.boundary ℝ = closure B.outer.inside \ B.outer.inside := by
    rw [← B.outer.aDc B.aN9 B.aOa, frontier,
      (B.outer.aP6 B.aN9 B.aOa).interior_eq]
  have hi : B.inner.boundary ℝ = closure B.inner.inside \ B.inner.inside := by
    rw [← B.inner.aDc B.aGu B.aGv, frontier,
      (B.inner.aP6 B.aGu B.aGv).interior_eq]
  constructor
  · by_contra hh
    have hz := (B.dug p).mp (ho.symm.subset ⟨hx.1, hh⟩)
    linarith
  · intro hh
    have hz := (B.beE p).mp (hi.symm.subset ⟨hh, hx.2⟩)
    linarith
theorem asJ.gUK
    {X : Type*} {f : P2 → X} {S A : Set P2} (M : asJ f S)
    (i k : M.Index) (hki : k ≠ i)
    (htrace : ∀ x ∈ A, x ∈ aac f S → x ∈ M.pieces i) :
    Disjoint (M.pieces k) A := by
  apply disjoint_left.mpr
  intro x hx hA
  exact disjoint_left.mp (M.disjoint hki) hx (htrace x hA (M.aDw k hx))
theorem asJ.abbj
    {X : Type*} {f : P2 → X} {A₀ A₁ : Set P2} {l₀ r₀ l₁ r₁ L d : ℝ}
    (M : asJ f (m9 L d)) (i k : M.Index)
    (B₀ : azb l₀ r₀ A₀) (B₁ : azb l₁ r₁ A₁)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (aF5 : closure B₁.outer.inside ⊆ B₀.inner.inside)
    (cEL : (fun p : m9 l₀ r₀ ↦ (B₀.chart p : P2)) ''
      {p | depth l₀ p = 0} = M.pieces i)
    (cEM : (fun p : m9 l₁ r₁ ↦ (B₁.chart p : P2)) ''
      {p | depth l₁ p = 0} = M.pieces k)
    (ba4 : ∀ x ∈ A₀, x ∈ aac f (m9 L d) → x ∈ M.pieces i)
    (a5v : ∀ x ∈ A₁, x ∈ aac f (m9 L d) → x ∈ M.pieces k) :
    let O := aeD L (-d) \ B₀.outer.inside
    let I := closure B₁.inner.inside \ interior (aeD L d)
    let K := O ∪ I
    (∀ a, M.pieces a ⊆ K ∨ Disjoint (M.pieces a) K) ∧
      Disjoint (M.pieces i ∪ M.pieces k) K ∧
      ¬ M.pieces i ⊆ K ∧ ¬ M.pieces k ⊆ K := by
  dsimp only
  let O := aeD L (-d) \ B₀.outer.inside
  let I := closure B₁.inner.inside \ interior (aeD L d)
  let K := O ∪ I
  have hs₀ : M.pieces i ⊆ B₀.outer.inside \ closure B₀.inner.inside := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := cEL.symm.subset hx
    exact gUJ B₀ hr₀ p hp
  have hs₁ : M.pieces k ⊆ B₁.outer.inside \ closure B₁.inner.inside := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := cEM.symm.subset hx
    exact gUJ B₁ hr₁ p hp
  have hi : Disjoint (M.pieces i) K := by
    apply disjoint_left.mpr
    rintro x hx (ho | hi)
    · exact ho.2 (hs₀ hx).1
    · exact (hs₀ hx).2 (subset_closure (aF5 (subset_closure (B₁.nested hi.1))))
  have hk : Disjoint (M.pieces k) K := by
    apply disjoint_left.mpr
    rintro x hx (ho | hi)
    · exact ho.2 (B₀.nested (subset_closure (aF5 (subset_closure (hs₁ hx).1))))
    · exact (hs₁ hx).2 hi.1
  have hmid : Disjoint (closure B₀.inner.inside \ B₁.outer.inside) K := by
    apply disjoint_left.mpr
    rintro x hx (ho | hi)
    · exact ho.2 (B₀.nested hx.1)
    · exact hx.2 (B₁.nested hi.1)
  refine ⟨?_, hi.union_left hk, ?_, ?_⟩
  · intro a
    by_cases hai : a = i
    · subst a
      exact Or.inr hi
    by_cases hak : a = k
    · subst a
      exact Or.inr hk
    have ha₀ := M.gUK i a hai ba4
    have ha₁ := M.gUK k a hak a5v
    rcases abbe B₀ B₁
      (M.cwY a).isPreconnected (M.e2O a) ha₀ ha₁ with
      ho | hm | hi'
    · exact Or.inl (ho.trans subset_union_left)
    · exact Or.inr (hmid.mono_left hm)
    · exact Or.inl (hi'.trans subset_union_right)
  · intro hh
    obtain ⟨x, hx⟩ := (M.cwY i).nonempty
    exact disjoint_left.mp hi hx (hh hx)
  · intro hh
    obtain ⟨x, hx⟩ := (M.cwY k).nonempty
    exact disjoint_left.mp hk hx (hh hx)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {L : Submodule ℤ V2} {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  {retained : aQR (Fin 1) (Fin 2) L e h}
  {d : cEK L retained}
theorem bnC.iSD (P : bnC L retained d) :
    letI : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
    (P.model.boundary.ai9 P.mark).faces =
      (P.model.boundary.ai9 (P.aia false)).faces ∪
      (P.model.boundary.ai9 (P.aia true)).faces := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  apply P.model.boundary.q42
    (P.aia false) (P.aia true) P.mark P.ki6 ?_ P.disjoint
  intro s hs hv
  exact P.cV3.subset (P.e2M s (P.model.boundary_le hs)
    (fun v hvs ↦ P.ki6.symm.subset (hv v hvs)))
set_option maxHeartbeats 800000 in
theorem bnC.abaW
    (P : bnC L retained d) :
    letI : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
    ∃ c : ∀ b : Bool, m9 1 (1 / 8) ≃ₜ
        (P.model.boundary.ai9 (P.aia b)).space,
      (∀ b, (c b).f8) ∧ (∀ b, (c b).symm.f8) ∧
      (∀ b x, (c b x : P.model.sample → ℝ × V3) ∈ (P.aia b).space ↔ depth 1 x = 0) ∧
      ∀ b x, (c b x : P.model.sample → ℝ × V3) ∈
          (P.model.boundary.aaB.auK
            (P.model.boundary.ai9 P.mark)).space ↔
        depth 1 x = -(1 / 8 : ℝ) ∨ depth 1 x = 1 / 8 := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  obtain ⟨n, p, hpi, hpv, hpf, hD⟩ := P.abaX
  let D := fun b ↦ Classical.choice (hD b)
  obtain ⟨hpure, k9, abz⟩ := P.iSC
  have cjc : ∀ s ∈ P.model.boundary.faces,
      ∃ t ∈ P.model.boundary.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, htc⟩ := hpure s hs
    exact ⟨t, ht, htc, hst⟩
  have bQO : ∀ s ∈ P.model.boundary.faces, s.card = 2 →
      {t | t ∈ P.model.boundary.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
    intro s hs hsc
    simpa only [SimplicialComplex.a7d, hsc] using k9 s hs hsc
  have hcard (b : Bool) : ∀ s ∈ (P.aia b).faces, s.card ≤ 2 := by
    intro s hs
    obtain ⟨_, j, hsj⟩ := (hpf b s).mp hs
    exact (Finset.card_le_card hsj).trans Finset.card_le_two
  have dIW (b : Bool) : ∀ v ∈ (P.aia b).vertices,
      IsConnected (P.model.boundary.link v).space := by
    intro v hv
    simpa only [SimplicialComplex.aYo] using abz v (P.bwS b hv)
  have H := fun b ↦ cEJ.q43
    (P.bwS b) cjc bQO (P.q44 b) (hcard b)
    (hpi b) (hpv b) (hpf b) (dIW b) (D b)
  choose c hc hci lP j8 using H
  refine ⟨c, hc, hci, lP, ?_⟩
  intro b x
  rw [← j8 b x]
  cases b
  · exact P.model.boundary.aaB.ki7
      _ _ _ P.iSD P.gUH (c false x).property
  · apply P.model.boundary.aaB.ki7
      _ _ _ ?_ P.gUH.symm (c true x).property
    rw [P.iSD, union_comm]
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Metric Geometry wZ
open PoincareMT.aY.dO.aef
namespace PoincareMT.aY.dO.bY4
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable {X ι : Type*} [Qe X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
  {D : aT0 old i} {L d : ℝ}
private theorem mX5 {A : Set V2}
    (B : _root_.dO.azb L d A) (p : m9 L d) :
    (B.fwm p : V2) = B.chart p := rfl
theorem abj8 (G : bY4 D L d)
    (hd : 0 < d) (oT : 4 * d < L) :
    let B := fun b : Bool => G.collar (if b then 1 else 0)
    let I := fun b => (B b).inner
    let c := fun b => (B b).fwm
    ∃ eb : (I false).boundary ℝ ≃ₜ (I true).boundary ℝ,
      eb.f8 ∧
      (∀ b s (_hs : s ∈ Icc 0 (4 * L)) (p : m9 L d),
        (p : P2) = aen L G.length_pos ((s : AddCircle (4 * L)), -d) →
          f (c b p) = G.iG ((-d, if b then d else -d), s)) ∧
      (∀ b s (_hs : s ∈ Icc 0 (4 * L)) (p : m9 L d)
        (x : (I (!b)).boundary ℝ),
        (p : P2) = aen L G.length_pos ((s : AddCircle (4 * L)), d) →
        (_root_.dO.eiu (A := fun k => ↥((I k).boundary ℝ))
          eb b x : V2) = c b p →
          f x = G.iG ((d, if b then d else -d), s)) := by
  classical
  dsimp only
  let B := fun b : Bool => G.collar (if b then 1 else 0)
  let I := fun b => (B b).inner
  let c := fun b => (B b).fwm
  obtain ⟨eb, heb, _, _, heval⟩ :=
    _root_.dO.kji
      (G.collar 0).inner (G.collar 1).inner
      (G.collar 0).aGu (G.collar 0).aGv
      (G.collar 0).gaA.2 (G.collar 1).gaA.2
      (G.collar 0).chart (G.collar 1).chart
      (G.collar 0).bwT (G.collar 1).bwT
      (G.collar 0).beE (G.collar 1).beE
  have hswap (b : Bool) (p : m9 L d) (hp : depth L p = d) :
      (_root_.dO.eiu (A := fun k => ↥((I k).boundary ℝ))
        eb b ⟨c (!b) p, ((B (!b)).beE p).mpr hp⟩ : V2) = c b p := by
    cases b
    · have he : eb ⟨(G.collar 0).chart p, ((G.collar 0).beE p).mpr hp⟩ =
          ⟨(G.collar 1).chart p, ((G.collar 1).beE p).mpr hp⟩ :=
        Subtype.ext (heval p hp)
      have hh := congrArg eb.symm he
      simpa [Homeomorph.symm_apply_apply, c, B, I, _root_.dO.eiu,
        mX5] using (congrArg Subtype.val hh).symm
    · exact heval p hp
  refine ⟨eb, heb, ?_, ?_⟩
  · intro b s hs p hp
    have h := G.cWb (if b then 1 else 0) s hs
      ⟨-d, ⟨le_rfl, by linarith⟩⟩ p hp
    cases b <;> simpa [a05, mX5] using h
  · intro b s hs p x hp hx
    have ahb : depth L p = d := by
      rw [hp]
      exact bpu G.length_pos (by simpa only [abs_of_pos hd] using oT) _
    let y : (I (!b)).boundary ℝ := ⟨c (!b) p, ((B (!b)).beE p).mpr ahb⟩
    have hxy : x = y :=
      (_root_.dO.eiu
        (A := fun k => ↥((I k).boundary ℝ)) eb b).injective
          (Subtype.ext (hx.trans (hswap b p ahb).symm))
    rw [hxy]
    have h := G.cWb (if !b then 1 else 0) s hs
      ⟨d, ⟨by linarith, le_rfl⟩⟩ p hp
    cases b <;> simpa [a05, y, c, B, I, mX5] using h
theorem abj9 [T2Space X] (G : bY4 D L d)
    (hd : 0 < d) (oT : 4 * d < L) {b : ℝ} (hb : 0 < b) (hbd : b < d)
    (hf : e5 e f D2)
    (lV : ∀ k l, (e k).symm.trans (e l) ∈ jz V3)
    (hfR : MapsTo f D2 R) (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (hdis : Disjoint (closure (G.collar 0).outer.inside)
      (closure (G.collar 1).outer.inside)) :
    ∃ g : V2 → X, e5 e g D2 ∧ EqOn g f Q2 ∧
      MapsTo g D2 R ∧ (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      Nonempty (anM e g R) ∧
      aQS g D2 Q2 ≤ aQS f D2 Q2 ∧
      aTY g D2 Q2 < aTY f D2 Q2 ∧
      ∀ Z : Set X, (∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2) →
        Disjoint (G.iG '' _root_.dO.aeU L d) Z →
        (∀ x ∈ D2, g x ∈ Z ↔ x ∈ Q2) ∧
          c8 V2 D2 (D2 ∩ g ⁻¹' Z) := by
  classical
  let B := fun b : Bool => G.collar (if b then 1 else 0)
  let P := fun b => (B b).outer
  let I := fun b => (B b).inner
  let c := fun b => (B b).fwm
  let S := fun b => closure (I b).inside
  let C := fun b => closure (P b).inside \ (I b).inside
  let O := D2 \ ((P false).inside ∪ (P true).inside)
  have hP b := (B b).aN9
  have hPi b := (B b).aOa
  have hI b := (B b).aGu
  have hIi b := (B b).aGv
  have bh7 b : (P b).boundary ℝ ⊆ ball 0 1 :=
    (G.eDI (if b then 1 else 0)).1
  have e3q b : (I b).boundary ℝ ⊆ ball 0 1 :=
    (G.eDI (if b then 1 else 0)).2
  have hn b := (B b).nested
  obtain ⟨hcover, duj, dI3, bY3, b3y, dG0, gae, cip,
      cMw, bER, bqH, lW⟩ :=
    _root_.dO.kkt P I hP hPi hI hIi bh7 hn hdis
  have hpre : D2 ∩ f ⁻¹' (G.iG '' _root_.dO.aeU L d) = C false ∪ C true := by
    rw [G.b3s, (G.collar 0).carrier, (G.collar 1).carrier]
    rfl
  have iUN : (C false ∪ C true) ∩ O =
      (P false).boundary ℝ ∪ (P true).boundary ℝ := by
    rw [union_inter_distrib_right, dI3 false, dI3 true]
  have iUO (b : Bool) : (C false ∪ C true) ∩ S b = (I b).boundary ℝ := by
    have abZ : C (!b) ∩ S b = ∅ :=
      (disjoint_left.mpr (fun x hx hy =>
        disjoint_left.mp (gae (!b)) (by cases b <;> exact hy) hx)).inter_eq
    cases b
    · change C true ∩ S false = ∅ at abZ
      rw [union_inter_distrib_right, abZ, union_empty, inter_comm, duj false]
    · change C false ∩ S true = ∅ at abZ
      rw [union_inter_distrib_right, abZ, empty_union, inter_comm, duj true]
  obtain ⟨eb, heb, o9, hinner⟩ := G.abj8 hd oT
  obtain ⟨H, js, a, g, hH, hjs, q9R, afzG, afzH, afzI,
      ha, cpw, hg, bMm, fpU, aas, hout, hgr, ad6,
      abka, himage, mD, aHl, kZ⟩ :=
    _root_.dO.abik e lV P I hP hPi hI hIi
      bh7 e3q hn hdis eb heb hd oT hb hbd c
      (fun b => (B b).q9S) (fun b => (B b).dug)
      (fun b => (B b).beE) f hf old.isLocallyInjective
      G.iG G.iG_PL G.iG_fibers o9 hinner (C false ∪ C true) hpre iUN iUO
  have aYq (x : S false) : g (H x) = f x := by
    rw [← show js true x = (H x : V2) from q9R true x]
    exact aas true x x.property
  have aWN (x : S true) : g (H.symm x) = f x := by
    rw [← show js false x = (H.symm x : V2) from q9R false x]
    exact aas false x x.property
  obtain ⟨j, facts, dui, hj0, hj1, hjO, bJ1⟩ :=
    _root_.dO.abh4 P I hP hPi hI hIi bh7 hn hdis H hH c
      f g a (fun b => (ha b).1.injective) cpw aYq aWN hout ad6 mD
  obtain ⟨oL, _, _, hiK, _, kO⟩ := G.abkb hd hdis
  obtain ⟨mX6⟩ := _root_.dO.abkc
    P I hP hPi hI hIi bh7 hn hdis H hH j facts dui hj0 hj1 hjO
      (fun x hx hd => disjoint_left.mp kO ⟨hx, hd⟩)
  obtain ⟨oq, fq, hinterior⟩ := facts.mX7 old
    hf.continuousOn hg.continuousOn bJ1 mX6 oL i (G.q9T 0) hiK
  have b1k (k : Bool) : a k '' m9 L d ⊆
      G.iG '' _root_.dO.aeU L d := by
    rintro z ⟨p, hp, rfl⟩
    let q : m9 L d := ⟨p, hp⟩
    obtain ⟨s, hs, hsp⟩ := a4R hd oT q
    let u : Icc (-d) d := ⟨depth L q, arO.mp hp⟩
    have hv := abka k s hs u
    rw [← hsp] at hv
    refine ⟨((u, bEe b k u), s), ?_, hv.symm⟩
    exact _root_.dO.iUP hbd.le k (x := (s, (u : ℝ))) ⟨hs, u.property⟩
  have htR : G.iG '' _root_.dO.aeU L d ⊆ R :=
    image_subset_iff.mpr (G.iG_interior.mono_right interior_subset)
  have hgR : MapsTo g D2 R := by
    intro x hx
    rcases himage.subset (mem_image_of_mem g hx) with ((hx0 | hx1) | hxo) | (ha0 | ha1)
    · obtain ⟨y, hy, heq⟩ := hx0
      exact heq ▸ hfR (ball_subset_closedBall (bER false hy))
    · obtain ⟨y, hy, heq⟩ := hx1
      exact heq ▸ hfR (ball_subset_closedBall (bER true hy))
    · obtain ⟨y, hy, heq⟩ := hxo
      exact heq ▸ hfR hy.1
    · exact htR (b1k false ha0)
    · exact htR (b1k true ha1)
  have dbF : Disjoint (G.iG '' _root_.dO.aeU L d) (frontier R) :=
    disjoint_left.mpr (fun z hz avH => by
      obtain ⟨w, hw, rfl⟩ := hz
      exact disjoint_left.mp disjoint_interior_frontier (G.iG_interior hw) avH)
  exact ⟨g, hg, hgr, hgR, (kZ (frontier R) cW dbF).1,
    oq, fq, hinterior, kZ⟩
theorem abkd [T2Space X] (G : bY4 D L d)
    (hd : 0 < d) (oT : 4 * d < L) {b : ℝ} (hb : 0 < b) (hbd : b < d)
    (hf : e5 e f D2)
    (lV : ∀ k l, (e k).symm.trans (e l) ∈ jz V3)
    (hfR : MapsTo f D2 R) (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (hdis : Disjoint (closure (G.collar 0).outer.inside)
      (closure (G.collar 1).outer.inside)) :
    ∃ g : V2 → X, e5 e g D2 ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      aQS g D2 Q2 ≤ aQS f D2 Q2 ∧
      aTY g D2 Q2 < aTY f D2 Q2 ∧
      Nonempty (anM e g R) := by
  obtain ⟨g, hg, lW, hin, cW, oq, fq, hinterior, _⟩ :=
    G.abj9 hd oT hb hbd hf lV hfR cW hdis
  exact ⟨g, hg, hin, lW, cW, fq, hinterior, oq⟩
end PoincareMT.aY.dO.bY4
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.bY4
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable {X ι : Type*} [Qe X] [T2Space X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
  {D : aT0 old i} {L d : ℝ}
theorem abkf (G : bY4 D L d)
    (hd : 0 < d) (oT : 4 * d < L) {b : ℝ} (hb : 0 < b) (hbd : b < d)
    (hf : e5 e f D2)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (j : Fin 2)
    (ake : closure (G.collar j.rev).outer.inside ⊆ (G.collar j).inner.inside) :
    let P := (G.collar j).outer
    let I := (G.collar j).inner
    let Q := (G.collar j.rev).inner
    let c := (G.collar j).fwm
    ∃ (H : closure Q.inside ≃ₜ closure I.inside) (J : V2 → V2)
      (a : P2 → X) (g : V2 → X),
      H.f8 ∧ fF J (closure Q.inside) ∧
      (∀ x : closure Q.inside, J x = (H x : V2)) ∧
      J '' closure Q.inside = closure I.inside ∧
      Topology.IsEmbedding (fun p : m9 L d ↦ a p) ∧
      e5 e a (m9 L d) ∧
      e5 e g D2 ∧ IsLocallyInjective (fun x : D2 ↦ g x) ∧
      (∀ x ∈ closure Q.inside, g (J x) = f x) ∧
      EqOn g f (D2 \ P.inside) ∧ EqOn g f Q2 ∧
      (∀ p : m9 L d, g (c p) = a p) ∧
      g '' D2 = (f '' closure Q.inside ∪ f '' (D2 \ P.inside)) ∪
        a '' m9 L d ∧
      (∀ x ∈ closure P.inside \ I.inside,
        ∀ y ∈ closure I.inside ∪ (D2 \ P.inside), g x = g y ↔ x = y) ∧
      (∀ W : Set X, D2 ∩ g ⁻¹' W =
        (J '' (closure Q.inside ∩ f ⁻¹' W) ∪ ((D2 \ P.inside) ∩ f ⁻¹' W)) ∪
          (fun p : m9 L d ↦ (c p : V2)) '' {p | a p ∈ W}) ∧
      (∀ Z : Set X, (∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2) →
        Disjoint (G.iG '' _root_.dO.aeU L d) Z →
        (∀ x ∈ D2, g x ∈ Z ↔ x ∈ Q2) ∧ c8 V2 D2 (D2 ∩ g ⁻¹' Z)) ∧
      c8 V2 D2 Q2 ∧
      a '' m9 L d ⊆ G.iG '' _root_.dO.aeU L d ∧
      ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        a (aen L (by linarith) ((s : AddCircle (4 * L)), u)) =
          G.iG (_root_.dO.cjd j ((u, max |(u : ℝ)| b), s)) := by
  let P := (G.collar j).outer
  let I := (G.collar j).inner
  let Q := (G.collar j.rev).inner
  let c := (G.collar j).fwm
  let tau := G.iG ∘ _root_.dO.cjd j
  have hQI : closure Q.inside ⊆ I.inside :=
    (G.collar j.rev).nested.trans (subset_closure.trans ake)
  obtain ⟨eb, heb, _, heval, _⟩ :=
    _root_.dO.kji Q I
      (G.collar j.rev).aGu (G.collar j.rev).aGv
      (G.collar j.rev).gaA.2 (G.collar j).gaA.2
      (G.collar j.rev).chart (G.collar j).chart
      (G.collar j.rev).bwT (G.collar j).bwT
      (G.collar j.rev).beE (G.collar j).beE
  obtain ⟨kB, himage, iVf⟩ := _root_.dO.q5K e G.length_pos hd
    j G.iG G.iG_PL G.iG_fibers
  have o9 (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (p : m9 L d)
      (hp : (p : P2) = aen L (by linarith) ((s : AddCircle (4 * L)), -d)) :
      f (c p) = tau ((-d, d), s) := by
    change f ((G.collar j).chart p) = _
    rw [G.cWb j s hs ⟨-d, by constructor <;> linarith⟩ p hp]
    exact congrArg G.iG (_root_.dO.kjt j d s).1.symm
  have hinner (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (p : m9 L d)
      (x : Q.boundary ℝ)
      (hp : (p : P2) = aen L (by linarith) ((s : AddCircle (4 * L)), d))
      (hx : (eb x : V2) = c p) : f x = tau ((d, d), s) := by
    have heq := (heval x).symm.trans hx
    have u7 : (G.collar j.rev).chart.symm
        ⟨x, (G.collar j.rev).gaA.2 x.property⟩ = p :=
      (G.collar j).chart.injective (Subtype.ext heq)
    have hxp : (x : V2) = (G.collar j.rev).chart p := by
      rw [← u7, (G.collar j.rev).chart.apply_symm_apply]
    rw [hxp, G.cWb j.rev s hs ⟨d, by constructor <;> linarith⟩ p hp]
    exact congrArg G.iG (_root_.dO.kjt j d s).2.symm
  have hpre : D2 ∩ f ⁻¹' (tau '' _root_.dO.aeU L d) =
      G.source 0 ∪ G.source 1 := by
    rw [himage]
    exact G.b3s
  obtain ⟨hout, hin⟩ := G.abkg j ake
  obtain ⟨H, J, a, g, hH, hJ, hJH, hJb, bQh, b3x, a3w, abw, bMm,
    afzJ, guY, abY, lW, ad6, p8, mX8, mD,
    aHl, kZ, hball⟩ :=
    _root_.dO.abi1 e lV P I Q
      (G.collar j).aN9 (G.collar j).aOa
      (G.collar j).aGu (G.collar j).aGv
      (G.collar j.rev).aGu (G.collar j.rev).aGv
      (G.eDI j).1 (G.eDI j).2
      (G.eDI j.rev).2 (G.collar j).nested hQI eb heb hd oT hb hbd
      c (G.collar j).q9S (G.collar j).dug (G.collar j).beE
      f hf old.isLocallyInjective tau kB iVf o9 hinner
      (G.source 0 ∪ G.source 1) hpre hout hin
  have b1k : a '' m9 L d ⊆ G.iG '' _root_.dO.aeU L d := by
    rintro y ⟨p, hp, rfl⟩
    obtain ⟨s, hs, hsp⟩ := a4R hd oT ⟨p, hp⟩
    let u : Icc (-d) d := ⟨depth L p, arO.mp hp⟩
    have hval : a p = tau (((u : ℝ), max |(u : ℝ)| b), s) :=
      (congrArg a hsp).trans (p8 s hs u)
    apply himage.subset
    refine ⟨(((u : ℝ), max |(u : ℝ)| b), s), ?_, hval.symm⟩
    exact ⟨⟨u.property, ⟨by linarith [le_max_left |(u : ℝ)| b, abs_nonneg (u : ℝ)],
      max_le (abs_le.mpr u.property) hbd.le⟩⟩, hs⟩
  exact ⟨H, J, a, g, hH, hJ, hJH, bQh, b3x, a3w, abw, bMm,
    guY, abY, lW, ad6, mX8, mD, aHl,
    fun Z hfZ hdis ↦ kZ Z hfZ (himage.symm ▸ hdis), hball, b1k, p8⟩
end PoincareMT.aY.dO.bY4
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem anD.iTl
    {X ι : Type*} [Qe X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (p v : D.sample → ℝ × V3) (hps : p ∈ s) (hvs : v ∈ s)
    {x y x' y' : V2} (C : aU6 e f R x y) (C' : aU6 e f R x' y')
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space C.chart.source)
    (hC' : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C'.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C'.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C'.chart (D.inverse z) 0 = 0 ∧ C'.chart (D.inverse z) 1 = 0)
    (aer : ∀ j : Fin 2,
      ((D.complex.jZ v).ayT
        {z | (D.inverse z : X) ∈ R ∧ C'.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C'.chart (D.inverse z) j.castSucc = 0})
    (J : ax3 (D.sample → ℝ × V3))
    (hJ : J.disk = (D.complex.m6 s).space)
    (jU : J.coordinate = fun j z => C.chart (D.inverse z) j.castSucc)
    (aEF : ∀ j b, ∃ t : Finset (D.sample → ℝ × V3),
      t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id) :
    ∃ (swap : Bool) (eta : Fin 2 → Bool),
      (∀ j z, z ∈ J.disk → (J.coordinate j z = 0 ↔
        C'.chart (D.inverse z) (aGw swap j).castSucc = 0)) ∧
      (∀ j : Fin 2, if eta j then
        C'.chart (D.inverse (J.endpoint j.rev false)) (aGw swap j).castSucc < 0 ∧
          0 < C'.chart (D.inverse (J.endpoint j.rev true)) (aGw swap j).castSucc
        else
          0 < C'.chart (D.inverse (J.endpoint j.rev false)) (aGw swap j).castSucc ∧
          C'.chart (D.inverse (J.endpoint j.rev true)) (aGw swap j).castSucc < 0) ∧
      ∀ j b z, z ∈ J.disk →
        (ax3.side b (J.coordinate j z) ↔
          ax3.side (if eta j then b else !b)
            (C'.chart (D.inverse z) (aGw swap j).castSucc)) := by
  classical
  let L := D.complex.m6 s
  have hLK : L.space ⊆ D.complex.space := (D.e26 hs hps).trans
    (SimplicialComplex.zV
      (show D.complex.jZ p ≤ D.complex from fun _ ht => ht.1))
  have hLC : MapsTo (fun z ↦ (D.inverse z : X)) L.space C.chart.source :=
    fun _ hz => hC (D.e26 hs hps hz)
  have dhf : MapsTo (fun z ↦ (D.inverse z : X)) L.space C'.chart.source :=
    fun _ hz => hC' (D.e26 hs hvs hz)
  obtain ⟨swap, hswap⟩ := D.mU7 lP L
    (D.complex.cwl s) hLK C C' hLC dhf J hJ jU
  have hzero (j : Fin 2) (z : D.sample → ℝ × V3) (hz : z ∈ J.disk) :
      J.coordinate j z = 0 ↔ C'.chart (D.inverse z) (aGw swap j).castSucc = 0 := by
    rw [jU]
    have hzL := hJ.subset hz
    fin_cases j
    · cases swap <;> simpa [aGw] using hswap false z hzL
    · cases swap <;> simpa [aGw] using hswap true z hzL
  obtain ⟨eta, jh⟩ := D.mU8 lP s hs hcard v hvs
    C' hC' n8 mJ aer J hJ aEF swap hzero
  have hcont (j : Fin 2) : Qm
      (fun z => C'.chart (D.inverse z) (aGw swap j).castSucc) J.disk :=
    (continuous_apply _).comp_continuousOn
      (C'.chart.continuousOn.comp (D.bbs.continuousOn.mono (hJ.subset.trans hLK))
        (fun _ hz => dhf (hJ.subset hz)))
  exact ⟨swap, eta, hzero, jh, J.q6k
    (fun j z => C'.chart (D.inverse z) (aGw swap j).castSucc)
    hcont hzero eta jh⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
namespace PoincareMT.aY.dO
def f9i (first last eix dZq : anl) :
    anl :=
  (eix.trans first).trans (dZq.trans last).symm
theorem abjN
    (first last eix dZq : anl) (x : oN) :
    last.diamond (dZq.diamond
      ((f9i first last eix dZq).diamond x)) =
        first.diamond (eix.diamond x) := by
  rw [f9i,
    anl.iU5 (eix.trans first) (dZq.trans last).symm,
    ← anl.iU5 dZq last,
    anl.q9x, anl.iU5]
theorem abjv (n : ℕ)
    (left right : Fin (n + 2) → anl)
    (first last initial : anl) :
    ∃ (frame : Fin (n + 3) → anl) (closing : anl),
      frame 0 = initial ∧
      (∀ (e : Fin (n + 2)) (x : oN),
        (left e).diamond ((frame e.castSucc).diamond x) =
          (right e).diamond ((frame e.succ).diamond x)) ∧
      closing = f9i first last (frame 0) (frame (Fin.last (n + 2))) ∧
      ∀ x : oN,
        last.diamond ((frame (Fin.last (n + 2))).diamond (closing.diamond x)) =
          first.diamond ((frame 0).diamond x) := by
  let f : ℕ → anl := Nat.rec initial (fun k prev ↦
    if hk : k < n + 2 then
      (prev.trans (left ⟨k, hk⟩)).trans (right ⟨k, hk⟩).symm
    else prev)
  let frame : Fin (n + 3) → anl := fun i ↦ f i.val
  have hframe (e : Fin (n + 2)) (x : oN) :
      (left e).diamond ((frame e.castSucc).diamond x) =
        (right e).diamond ((frame e.succ).diamond x) := by
    change (left e).diamond ((f e.val).diamond x) =
      (right e).diamond ((f (e.val + 1)).diamond x)
    rw [show f (e.val + 1) = ((f e.val).trans (left e)).trans (right e).symm by
      simp only [f, dif_pos e.isLt]]
    rw [anl.iU5,
      anl.q9x, anl.iU5]
  exact ⟨frame, f9i first last (frame 0) (frame (Fin.last (n + 2))),
    rfl, hframe, rfl, abjN _ _ _ _⟩
end PoincareMT.aY.dO
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
private theorem aaPU {b d : ℝ} (hbd : b < d) :
    c8 ℝ ({0} ×ˢ Icc b d : Set (ℝ × ℝ)) {(0, b), (0, d)} := by
  let f : ℝ →ᴬ[ℝ] ℝ × ℝ :=
    (ContinuousAffineMap.const ℝ ℝ 0).prod (ContinuousAffineMap.id ℝ ℝ)
  have h := (aa2 hbd).affine_image f (by
    intro x _ y _ he
    exact congrArg Prod.snd he)
  have hi : f '' Icc b d = ({0} ×ˢ Icc b d : Set (ℝ × ℝ)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨rfl, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨x.2, hy, Prod.ext hx.symm rfl⟩
  rw [hi, image_insert_eq, image_singleton] at h
  exact h
private theorem aaPV {a c : ℝ} (hac : a < c) :
    c8 ℝ (Icc a c ×ˢ {0} : Set (ℝ × ℝ)) {(a, 0), (c, 0)} := by
  let f : ℝ →ᴬ[ℝ] ℝ × ℝ :=
    (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ 0)
  have h := (aa2 hac).affine_image f (by
    intro x _ y _ he
    exact congrArg Prod.fst he)
  have hi : f '' Icc a c = (Icc a c ×ˢ {0} : Set (ℝ × ℝ)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, rfl⟩
    · rintro ⟨hx, hy⟩
      exact ⟨x.1, hx, Prod.ext rfl hy.symm⟩
  rw [hi, image_insert_eq, image_singleton] at h
  exact h
private theorem kfM
    {W L : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hW : c8 ℝ W {p, q})
    (kZ : W \ {p, q} ⊆ base \ frontier base)
    (hL : L ⊆ frontier base) : W ∩ L = {p, q} ∩ L := by
  apply Subset.antisymm
  · intro x hx
    refine ⟨?_, hx.2⟩
    by_contra hn
    exact (kZ ⟨hx.1, hn⟩).2 (hL hx.2)
  · exact inter_subset_inter_left _ hW.1
theorem aaPP
    {a b c d : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1)
    {W Z : Set (ℝ × ℝ)} (hW : c8 ℝ W {(0, b), (a, 0)})
    (hZ : c8 ℝ Z {(0, d), (c, 0)})
    (bNl : W \ {(0, b), (a, 0)} ⊆ base \ frontier base)
    (ci0 : Z \ {(0, d), (c, 0)} ⊆ base \ frontier base)
    (hdis : Disjoint W Z) (hac : a < c) :
    ∃ A M D V : Set (ℝ × ℝ),
      c8 (ℝ × ℝ) A (bKe a b ∪ W) ∧
      c8 (ℝ × ℝ) M (W ∪ (Z ∪ bKf a b c d)) ∧
      c8 (ℝ × ℝ) D (Z ∪ V) ∧
      (A ∪ M) ∪ D = base ∧ A ∩ M = W ∧ M ∩ D = Z ∧ Disjoint A D ∧
      A ∩ frontier base = bKe a b ∧
      M ∩ frontier base = bKf a b c d ∧ D ∩ frontier base = V ∧
      ∃ C : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ M,
        C.f8 ∧
        (∀ x, (C x : ℝ × ℝ) ∈ W ↔ (x : ℝ × ℝ).2 = 0) ∧
        (∀ x, (C x : ℝ × ℝ) ∈ Z ↔ (x : ℝ × ℝ).2 = 1) ∧
        (∀ x, (C x : ℝ × ℝ) ∈ ({0} ×ˢ Icc b d) ↔ (x : ℝ × ℝ).1 = 0) ∧
        (∀ x, (C x : ℝ × ℝ) ∈ (Icc a c ×ˢ {0}) ↔ (x : ℝ × ℝ).1 = 1) := by
  have hbd := (qWg ha hb hc hd hW hZ
    bNl ci0 hdis).2.2.mp hac
  obtain ⟨A, M, D, V, hA, hM, hD, hcover, hAM, hMD, hAD, hAB, hMB, hDB⟩ :=
    aaPS ha hb hc hd hW hZ bNl ci0 hdis hac
  refine ⟨A, M, D, V, hA, hM, hD, hcover, hAM, hMD, hAD, hAB, hMB, hDB, ?_⟩
  have hL : ({0} ×ˢ Icc b d : Set (ℝ × ℝ)) ⊆ frontier base := by
    rintro x ⟨hx, hy⟩
    apply eCp hc hd
    exact Or.inl ⟨hx, uIcc_of_le hd.1.le ▸ ⟨hb.1.le.trans hy.1, hy.2⟩⟩
  have hR : (Icc a c ×ˢ {0} : Set (ℝ × ℝ)) ⊆ frontier base := by
    rintro x ⟨hx, hy⟩
    apply eCp hc hd
    exact Or.inr ⟨uIcc_of_le hc.1.le ▸ ⟨ha.1.le.trans hx.1, hx.2⟩, hy⟩
  have hWL : W ∩ ({0} ×ˢ Icc b d) = {(0, b)} := by
    rw [kfM hW bNl hL]
    ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_prod, mem_Icc]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exact (ha.1.ne' h.1).elim
    · rintro rfl
      exact ⟨Or.inl rfl, rfl, le_rfl, hbd.le⟩
  have hWR : W ∩ (Icc a c ×ˢ {0}) = {(a, 0)} := by
    rw [kfM hW bNl hR]
    ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_prod, mem_Icc]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · exact (hb.1.ne' h.2).elim
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, ⟨le_rfl, hac.le⟩, rfl⟩
  have hZL : Z ∩ ({0} ×ˢ Icc b d) = {(0, d)} := by
    rw [kfM hZ ci0 hL]
    ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_prod, mem_Icc]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exact (hc.1.ne' h.1).elim
    · rintro rfl
      exact ⟨Or.inl rfl, rfl, hbd.le, le_rfl⟩
  have hZR : Z ∩ (Icc a c ×ˢ {0}) = {(c, 0)} := by
    rw [kfM hZ ci0 hR]
    ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_prod, mem_Icc]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · exact (hd.1.ne' h.2).elim
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, ⟨hac.le, le_rfl⟩, rfl⟩
  apply qWd (by simpa only [bKf, union_assoc] using hM)
    hW hZ (aaPU hbd) (aaPV hac)
    (fun he => ha.1.ne (congrArg Prod.fst he))
    (fun he => hc.1.ne (congrArg Prod.fst he))
    (fun he => hbd.ne (congrArg Prod.snd he))
    (fun he => hac.ne (congrArg Prod.fst he)) hdis _ hWL hWR hZL hZR
  apply disjoint_left.mpr
  intro x hxL hxR
  exact (not_le_of_gt ha.1) (hxL.1 ▸ hxR.1.1)
end PoincareMT.aY.bc0
end
