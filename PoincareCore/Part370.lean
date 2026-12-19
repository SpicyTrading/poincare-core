/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.Metrizable
import PoincareCore.Part363
import PoincareCore.Part362
import PoincareCore.Part365
import PoincareCore.Part364
import PoincareCore.Part367
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => IsCompact
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => ContMDiff
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => NormedSpace
local notation:max "Qg" => TopologicalSpace
local notation:max "Qh" => Diffeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.nJ
variable {M : Type} [Qg M]
  [ChartedSpace (Qc ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem w9Y (N : nJ g)
    (h : RiemannianMetric 3 cZ) (D : aO h)
    (phi : PartialDiffeomorph (𝓡 3) (𝓡 3) M cZ ∞)
    (fWv : closure N.carrier ⊆ phi.source)
    (kappa : ℝ) (aaS : 0 < kappa)
    (hscalar : ∀ p ∈ phi '' N.carrier, 0 < D.aF p)
    (j6 : acF N.epsilon 0 (fun z v w =>
      D.aF (phi N.j9.center) * oP h
        (phi ∘ N.j9.cO) z v w))
    (fq : acF N.epsilon 0 (fun z v w =>
      D.aF (phi N.tZ.center) * oP h
        (phi ∘ N.tZ.cO) z v w))
    (bs4 : aog h (phi '' N.carrier) <
      ENNReal.ofReal (2 * N.aan *
        aem h D (phi '' N.carrier) ^ (-1 / 2 : ℝ)))
    (hratio : ∃ B : ℝ, B < N.aan ∧
      ∀ p ∈ phi '' N.carrier, ∀ q ∈ phi '' N.carrier,
        D.aF q ≤ B * D.aF p)
    (z9 : m7 h (phi '' N.carrier) <
      ENNReal.ofReal (8 * N.aan *
        aem h D (phi '' N.carrier) ^ (-3 / 2 : ℝ)))
    (aao : ∀ p ∈ phi '' N.core, ∃ r : ℝ, 0 < r ∧
      aem h D (h.ball p r) = r⁻¹ ^ 2 ∧
      closure (h.ball p r) ⊆ phi '' N.carrier ∧ Qb (closure (h.ball p r)))
    (idr : ∀ p ∈ phi '' N.core, ∀ r : ℝ, 0 < r →
      aem h D (h.ball p r) = r⁻¹ ^ 2 →
      ENNReal.ofReal (kappa / 8 * r ^ 3) ≤ m7 h (h.ball p r))
    (awQ : ∀ p ∈ phi '' N.carrier,
      aje h D p ≤ 8 * N.aan * D.aF p ^ (3 / 2 : ℝ))
    (ay2 : ∀ p ∈ phi '' N.carrier,
      |D.laplacian D.aF p + 2 * D.z6 p| ≤
        8 * N.aan * D.aF p ^ 2) :
    ∃ C : nJ h,
      C.epsilon = N.epsilon ∧ C.aan = 8 * N.aan + 16 / kappa ∧
      C.connection = D ∧ C.carrier = phi '' N.carrier ∧ C.core = phi '' N.core ∧
      C.vQ = phi '' N.vQ ∧ C.aa4 = phi '' N.aa4 ∧
      C.aqJ = N.aqJ := by
  classical
  have hU : N.carrier ⊆ phi.source := subset_closure.trans fWv
  have heU : N.j9.carrier ⊆ phi.source := N.aoh.trans hU
  have hbU : N.tZ.carrier ⊆ phi.source := N.aEz.trans hU
  have aqp : 0 < D.aF (phi N.j9.center) := hscalar _
    ⟨_, N.aoh
      (N.j9.abQ N.j9.aay), rfl⟩
  have hbpos : 0 < D.aF (phi N.tZ.center) := hscalar _
    ⟨_, N.aEz
      (N.tZ.abQ N.tZ.aay), rfl⟩
  have lTo : acF N.j9.epsilon 0 (fun z v w =>
      D.aF (phi N.j9.center) * oP h
        (phi ∘ N.j9.cO) z v w) := by
    simpa only [N.afa] using j6
  have lTp : acF N.tZ.epsilon 0 (fun z v w =>
      D.aF (phi N.tZ.center) * oP h
        (phi ∘ N.tZ.cO) z v w) := by
    simpa only [N.aA0] using fq
  let ne := N.j9.fmy h D phi heU aqp lTo
  let nb := N.tZ.fmy h D phi hbU hbpos lTp
  have ewN : ne.carrier = phi '' N.j9.carrier :=
    N.j9.lS6 h D phi heU aqp lTo
  have xce : nb.carrier = phi '' N.tZ.carrier :=
    N.tZ.lS6 h D phi hbU hbpos lTp
  obtain ⟨hopen, hcompact, lP, afW, bMd⟩ := N.pzO phi hU
  obtain ⟨lTg, lTh⟩ := N.pz5 phi fWv
  let c := 8 * N.aan + 16 / kappa
  have aF8 := N.axN
  have cGV : 0 < 16 / kappa := div_pos (by norm_num) aaS
  have hc : 0 < c := by dsimp [c]; positivity
  have h8c : 8 * N.aan < c := by dsimp [c]; linarith
  have h2c : 2 * N.aan ≤ c := by
    dsimp [c]
    linarith [N.axN]
  have hNc : N.aan < c := by
    dsimp [c]
    linarith [N.axN]
  have yQ : c⁻¹ < kappa / 8 := by
    apply (inv_lt_iff_one_lt_mul₀ hc).mpr
    have hcancel : (kappa / 8) * (16 / kappa) = 2 := by
      field_simp
      ring
    have mo : 0 < (kappa / 8) * (8 * N.aan) := by
      positivity
    dsimp [c]
    rw [mul_add, hcancel]
    linarith
  let rho (p : cZ) : ℝ :=
    if hp : p ∈ phi '' N.core then Classical.choose (aao p hp) else 1
  have jD (p : cZ) (hp : p ∈ phi '' N.core) :
      0 < rho p ∧ aem h D (h.ball p (rho p)) = (rho p)⁻¹ ^ 2 ∧
        closure (h.ball p (rho p)) ⊆ phi '' N.carrier ∧
          Qb (closure (h.ball p (rho p))) := by
    simpa only [rho, dif_pos hp] using Classical.choose_spec (aao p hp)
  let C : nJ h := {
    epsilon := N.epsilon
    epsilon_pos := N.epsilon_pos
    aBZ := N.aBZ
    aan := c
    axN := hc
    carrier := phi '' N.carrier
    rO := hopen
    vQ := phi '' N.vQ
    aCB := hcompact
    core := phi '' N.core
    aA1 := N.aA1.image phi
    ar6 := lP
    puncture := N.puncture
    aqJ := N.aqJ
    aIN := N.aIN.transported phi hU
    connection := D
    j9 := ne
    afa := N.afa
    aoh := by rw [ewN]; exact image_mono N.aoh
    baK := rfl
    al8 := by rw [ewN]; exact bMd
    aa4 := phi '' N.aa4
    tZ := nb
    aA0 := N.aA0
    aEz := by rw [xce]; exact image_mono N.aEz
    bq1 := rfl
    ar5 := by
      change phi '' N.aa4 =
        (N.tZ.fmy h D phi hbU hbpos lTp).lK
      rw [N.tZ.xaY, N.ar5]
    a87 := by rw [ewN]; exact lTg
    aUy := by
      change phi '' N.aa4 ⊆ closure
        ((N.j9.fmy h D phi heU aqp lTo).region
          (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2))
      rw [N.j9.xaZ]
      exact lTh
    aoY := image_mono N.aoY
    aFw := afW.symm
    bdR := N.pAx phi hU
    ahx := hscalar
    aPT := by
      rw [ENNReal.ofReal_mul hc.le]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * N.aan)] at bs4
      apply bs4.trans_le
      gcongr
    aKj := by
      obtain ⟨B, hB, g65⟩ := hratio
      exact ⟨B, hB.trans hNc, g65⟩
    aUB := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * N.aan)] at z9
      apply z9.trans_le
      gcongr
    ajj := rho
    aOC := fun p hp => (jD p hp).1
    a28 := fun p hp => (jD p hp).2.1
    aZP := fun p hp => (jD p hp).2.2.1
    boL := fun p hp => (jD p hp).2.2.2
    bkV := ⟨kappa / 8, yQ,
      fun p hp => idr p hp (rho p) (jD p hp).1 (jD p hp).2.1⟩
    aND := ⟨8 * N.aan, h8c, awQ⟩
    aUC := ⟨8 * N.aan, h8c, ay2⟩
  }
  exact ⟨C, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qg M]
  [ChartedSpace (Qc ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
theorem sK5
    (g : RiemannianMetric n M) (f : aW → M)
    (hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f) (hh : enL g f)
    (hfinite : Integrable (agl g f)) :
    ∃ (p : M) (R : ℝ), 0 < R ∧ R < 1 ∧
      let psi := Function.update (f ∘ bj9) 0 p
      let u := extChartAt (𝓡 n) p ∘ psi
      ContinuousOn psi (Metric.ball (0 : aW) 1) ∧
      MapsTo psi (Metric.closedBall (0 : aW) R) (extChartAt (𝓡 n) p).source ∧
      aRJ g p 1 u (fun i z => fderiv ℝ u z (b i)) 0 R := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨D⟩ := enN g
  have hi : ContMDiffOn (𝓡 2) (𝓡 n) ∞ (f ∘ bj9)
      (Metric.ball (0 : aW) 1 \ {0}) := by
    intro z hz
    exact ((hf _).comp z
      (contMDiffAt_iff_contDiffAt.mpr (fD0 hz.2).1)).contMDiffWithinAt
  obtain ⟨p, R, q, hR, hR1, hq, hc, hm, huc, hum, hVm, aaj, aRK⟩ :=
    sK6 D hi
      (fun p z hz hp => sK3 g f hf hh p hz.2 hp)
      (sK7 g f (hf.of_le (by simp)) hfinite)
  let psi := Function.update (f ∘ bj9) 0 p
  let u := extChartAt (𝓡 n) p ∘ psi
  let mu := volume.restrict (Metric.ball (0 : aW) R)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hq2 : ENNReal.ofReal (2 * (1 : ℝ)) ≤ ENNReal.ofReal q :=
    ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨p, R, hR, hR1, hc, hm, ?_⟩
  exact ⟨hR, fun z hz => (extChartAt (𝓡 n) p).map_source (hm hz), huc,
    hum.mono_exponent hq2, fun i => (hVm i).mono_exponent hq2, aaj,
    fun eta he hc hs => (aRK eta he hc hs).1, fun eta he hc hs => (aRK eta he hc hs).2⟩
theorem sK8
    (g : RiemannianMetric n M)
    (regular : fDZ g)
    (f : aW → M) (hf : Qd (𝓡 2) (𝓡 n) ∞ f)
    (hh : enL g f) (hfinite : Integrable (agl g f)) :
    ∃ sphere : aZ → M,
      Qd (𝓡 2) (𝓡 n) ∞ sphere ∧ sphere ∘ aeJ = f ∧
      ceB g sphere ∧
      aOV g sphere = ∫ z, agl g f z := by
  obtain ⟨p, R, _, _, hc, hm, S⟩ := sK5 g f hf hh hfinite
  let psi := Function.update (f ∘ bj9) 0 p
  let u := extChartAt (𝓡 n) p ∘ psi
  have huc : ContDiffAt ℝ ∞ u 0 := regular p u _ 0 R S
  have hps : psi 0 ∈ (extChartAt (𝓡 n) p).source :=
    hm (Metric.mem_closedBall_self S.radius_pos.le)
  have hpc : ContinuousAt psi 0 := hc.continuousAt
    (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1))
  have hzero : ContMDiffAt (𝓡 2) (𝓡 n) ∞ psi 0 := by
    have hi := (contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds ((extChartAt (𝓡 n) p).map_source hps))
    apply (hi.comp 0 (contMDiffAt_iff_contDiffAt.mpr huc)).congr_of_eventuallyEq
    filter_upwards [hpc ((isOpen_extChartAt_source p).mem_nhds hps)] with z hz
    exact ((extChartAt (𝓡 n) p).left_inv hz).symm
  exact ⟨dxG f p, sKT f p hf hzero,
    g8U f p, sKV g f p hh,
    sKU g f p⟩
theorem sK9
    (g : RiemannianMetric n M)
    (f : aW → M) (hf : Qd (𝓡 2) (𝓡 n) ∞ f)
    (hh : enL g f) (hfinite : Integrable (agl g f)) :
    ∃ sphere : aZ → M,
      Qd (𝓡 2) (𝓡 n) ∞ sphere ∧ sphere ∘ aeJ = f ∧
      ceB g sphere ∧
      aOV g sphere = ∫ z, agl g f z :=
  sK8 g (g8R g)
    f hf hh hfinite
end PoincareMT.q6
end
end
section
open Set Filter
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [MetricSpace M]
  [ChartedSpace (Qc ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
theorem sMh
    (g : RiemannianMetric n M) (f₀ : C(aZ, M))
    (hf₀ : Qd (𝓡 2) (𝓡 n) 1 f₀) {eta : ℝ} (jh : 0 < eta) :
    ∃ h : C(aZ, M), Qd (𝓡 2) (𝓡 n) ∞ h ∧ h.Homotopic f₀ ∧
      ∀ x, |aPv g h x - aPv g f₀ x| < eta := by
  classical
  obtain ⟨N, c, rho, margin, aby, hsupp, jD, hcover, hvalid⟩ :=
    M40.g80 (E := aW)
      (F := Qc ℝ (Fin n)) f₀
  let W : Fin N → Set aZ := fun i => {x | (rho i : aZ → ℝ) =ᶠ[𝓝 x] 1}
  have hstep (i : Fin N) (f : C(aZ, M))
      (hf : Qd (𝓡 2) (𝓡 n) 1 f)
      (lZ : ∀ x, dist (f x) (f₀ x) < margin)
      (epsilon theta : ℝ) (hepsilon : 0 < epsilon) (lX : 0 < theta) :
      ∃ h : C(aZ, M), Qd (𝓡 2) (𝓡 n) 1 h ∧
        (∀ x ∈ W i, ContMDiffAt (𝓡 2) (𝓡 n) ∞ h x) ∧
        (∀ x, ContMDiffAt (𝓡 2) (𝓡 n) ∞ f x → ContMDiffAt (𝓡 2) (𝓡 n) ∞ h x) ∧
        h.Homotopic f ∧ (∀ x, dist (h x) (f x) < epsilon) ∧
        ∀ x, |aPv g h x - aPv g f x| < theta := by
    apply sMi g (c i) (f₀ (c i))
      (rho i) (jD i) (fun _ => (rho i).mem_Icc) (hsupp i) f hf ?_ hepsilon lX
    exact hvalid f (fun x => by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff aby).mpr (lZ x)) i
  have hfinite : ∀ A : Finset (Fin N), ∀ epsilon theta : ℝ,
      0 < epsilon → epsilon ≤ margin → 0 < theta →
      ∃ h : C(aZ, M), Qd (𝓡 2) (𝓡 n) 1 h ∧
        (∀ i ∈ A, ∀ x ∈ W i, ContMDiffAt (𝓡 2) (𝓡 n) ∞ h x) ∧
        h.Homotopic f₀ ∧ (∀ x, dist (h x) (f₀ x) < epsilon) ∧
        ∀ x, |aPv g h x - aPv g f₀ x| < theta := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro epsilon theta hepsilon _ lX
      exact ⟨f₀, hf₀, by simp, .refl f₀, fun _ => by simpa using hepsilon,
        fun _ => by simpa using lX⟩
    | @insert i A _ ih =>
      intro epsilon theta hepsilon kHL lX
      obtain ⟨f, hf, buX, g81, dxI, sMj⟩ :=
        ih (epsilon / 2) (theta / 2) (half_pos hepsilon) (by linarith) (half_pos lX)
      obtain ⟨h, hh, kLG, sMl, sMm, sMn, sMo⟩ := hstep i f hf
        (fun x => (dxI x).trans_le (by linarith))
        (epsilon / 2) (theta / 2) (half_pos hepsilon) (half_pos lX)
      refine ⟨h, hh, ?_, sMm.trans g81, ?_, ?_⟩
      · intro j hj x hx
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact kLG x hx
        · exact sMl x (buX j hj x hx)
      · intro x
        exact (dist_triangle (h x) (f x) (f₀ x)).trans_lt
          ((add_lt_add (sMn x) (dxI x)).trans_eq (add_halves epsilon))
      · intro x
        exact (abs_sub_le (aPv g h x)
          (aPv g f x) (aPv g f₀ x)).trans_lt
          ((add_lt_add (sMo x) (sMj x)).trans_eq (add_halves theta))
  obtain ⟨h, -, hh, hhom, -, zQ⟩ := hfinite Finset.univ margin eta aby le_rfl jh
  refine ⟨h, ?_, hhom, zQ⟩
  intro x
  obtain ⟨i, hi⟩ := hcover x
  exact hh i (Finset.mem_univ i) x hi
theorem sMp
    (g : RiemannianMetric n M) (f : C(aZ, M))
    (hf : Qd (𝓡 2) (𝓡 n) 1 f) {eta : ℝ} (jh : 0 < eta) :
    ∃ h : C(aZ, M), Qd (𝓡 2) (𝓡 n) ∞ h ∧ h.Homotopic f ∧
      aOV g h < aOV g f + eta := by
  obtain ⟨h, hh, hhom, he⟩ := sMh g f hf
    (div_pos jh (show 0 < 8 * Real.pi by positivity))
  refine ⟨h, hh, hhom, ?_⟩
  have hi := sJl g hf (hh.of_le (by simp))
    (eta / (8 * Real.pi)) (fun x => by have := (abs_lt.mp (he x)).2; linarith)
  have heq : eta / (8 * Real.pi) * (4 * Real.pi) = eta / 2 := by
    field_simp
    ring
  rw [heq] at hi
  linarith
end PoincareMT.q6
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qg M]
  [ChartedSpace (Qc ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SecondCountableTopology M]
theorem sMq (g : RiemannianMetric n M) :
    sInf (aOV g '' {f | Qd (𝓡 2) (𝓡 n) ∞ f ∧
      ¬ aFp f}) =
    sInf (aOV g '' {f | Qd (𝓡 2) (𝓡 n) 1 f ∧
      ¬ aFp f}) := by
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qc ℝ (Fin n)) M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let S : Set (aZ → M) :=
    {f | Qd (𝓡 2) (𝓡 n) ∞ f ∧ ¬ aFp f}
  let T : Set (aZ → M) :=
    {f | Qd (𝓡 2) (𝓡 n) 1 f ∧ ¬ aFp f}
  change sInf (aOV g '' S) = sInf (aOV g '' T)
  have hST : S ⊆ T := fun _ h => ⟨h.1.of_le (by simp), h.2⟩
  have hS : BddBelow (aOV g '' S) := ⟨0, by
    rintro _ ⟨f, -, rfl⟩; exact jhd g f⟩
  have hT : BddBelow (aOV g '' T) := ⟨0, by
    rintro _ ⟨f, -, rfl⟩; exact jhd g f⟩
  have hsmooth (f : aZ → M) (hf : f ∈ T) {eta : ℝ} (jh : 0 < eta) :
      ∃ h ∈ S, aOV g h < aOV g f + eta := by
    let f' : C(aZ, M) := ⟨f, hf.1.continuous⟩
    obtain ⟨h, hh, hhom, he⟩ := q6.sMp g f' hf.1 jh
    refine ⟨h, ⟨hh, ?_⟩, he⟩
    rintro ⟨_, y, aag⟩
    exact hf.2 ⟨hf.1.continuous, y, hhom.symm.trans aag⟩
  by_cases hne : T.Nonempty
  · obtain ⟨f, hf⟩ := hne
    obtain ⟨h, hh, -⟩ := hsmooth f hf (show (0 : ℝ) < 1 by norm_num)
    have hSne : S.Nonempty := ⟨h, hh⟩
    apply le_antisymm
    · refine le_csInf (show (aOV g '' T).Nonempty from
        ⟨aOV g f, f, hf, rfl⟩) ?_
      rintro _ ⟨f, hf, rfl⟩
      by_contra hn
      obtain ⟨h, hh, he⟩ := hsmooth f hf
        (sub_pos.mpr (lt_of_not_ge hn))
      have hi := csInf_le hS ⟨h, hh, rfl⟩
      linarith
    · refine le_csInf (hSne.image _) ?_
      rintro _ ⟨h, hh, rfl⟩
      exact csInf_le hT ⟨h, hST hh, rfl⟩
  · have jhG := Set.not_nonempty_iff_eq_empty.mp hne
    have g82 : S = ∅ := subset_eq_empty (jhG ▸ hST) rfl
    rw [g82, jhG]
theorem sKI (g : RiemannianMetric n M) :
    sInf (aGY g '' {f | Qd (𝓡 2) (𝓡 n) 1 f ∧
      ¬ aFp f}) =
    sInf (aOV g '' {f | Qd (𝓡 2) (𝓡 n) ∞ f ∧
      ¬ aFp f}) := by
  rw [sMq g]
  exact sMr g
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
open abq ah8
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
private theorem sL9 {n : ℕ}
    {u : Plane → Qc ℝ (Fin n)} {phi : Plane → Plane} {z : Plane}
    (Gamma : Qc ℝ (Fin n) → Qc ℝ (Fin n) →L[ℝ]
      Qc ℝ (Fin n) →L[ℝ] Qc ℝ (Fin n))
    (w : Plane → ℝ) (hu : ContDiffAt ℝ 2 u (phi z)) (hp : ContDiffAt ℝ 2 phi z)
    (hw : DifferentiableAt ℝ w (phi z)) {a : ℝ} (ha : 0 < a)
    (acN : ∀ i j : Fin 2, inner ℝ (fderiv ℝ phi z (e i)) (fderiv ℝ phi z (e j)) =
      a * (if i = j then 1 else 0))
    (ab7 : fderiv ℝ (fderiv ℝ phi) z (e 0) (e 0) +
      fderiv ℝ (fderiv ℝ phi) z (e 1) (e 1) = 0)
    (heq : ∑ i : Fin 2, aco Gamma u
      (fun y => w y • fderiv ℝ u y (e i)) (e i) (phi z) = 0) :
    ∑ i : Fin 2, aco Gamma (u ∘ phi)
      (fun y => w (phi y) • fderiv ℝ (u ∘ phi) y (e i)) (e i) z = 0 := by
  let E := Qc ℝ (Fin n)
  let L := fderiv ℝ u (phi z)
  let Q := fderiv ℝ phi z
  let B : Plane →L[ℝ] Plane →L[ℝ] E :=
    w (phi z) • (fderiv ℝ (fderiv ℝ u) (phi z) + (Gamma (u (phi z))).bilinearComp L L) +
      (fderiv ℝ w (phi z)).smulRight L
  have g8Z (v : Plane) : B v v = w (phi z) •
      (fderiv ℝ (fderiv ℝ u) (phi z) v v + Gamma (u (phi z)) (L v) (L v)) +
      fderiv ℝ w (phi z) v • L v := rfl
  have hcol (i : Fin 2) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := e i))).differentiableAt (by norm_num)
  have hprod (i : Fin 2) : fderiv ℝ (fun y => w y • fderiv ℝ u y (e i)) (phi z) =
      w (phi z) • fderiv ℝ (fun y => fderiv ℝ u y (e i)) (phi z) +
        (fderiv ℝ w (phi z)).smulRight (fderiv ℝ u (phi z) (e i)) :=
    (hw.hasFDerivAt.smul (hcol i).hasFDerivAt).fderiv
  have hB : B (e 0) (e 0) + B (e 1) (e 1) = 0 := by
    simp only [Fin.sum_univ_two, bp4, hprod, ckt hu,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_smul] at heq
    rw [g8Z, g8Z]
    dsimp only [L]
    convert heq using 1
    module
  have hBq : B (Q (e 0)) (Q (e 0)) + B (Q (e 1)) (Q (e 1)) = 0 := by
    ext k
    let C := EuclideanSpace.proj (𝕜 := ℝ) k
    let B' := ((ContinuousLinearMap.compL ℝ Plane E ℝ C).comp B).toBilinForm
    have ht := e9Y B' e (fun i => Q (e i)) (by simp) ha acN
    have hz := congrArg C hB
    simp only [map_add, map_zero] at hz
    change C (B (e 0) (e 0)) + C (B (e 1) (e 1)) = 0 at hz
    change C (B (Q (e 0)) (Q (e 0)) + B (Q (e 1)) (Q (e 1))) = 0
    rw [map_add]
    change (∑ i : Fin 2, C (B (Q (e i)) (Q (e i)))) =
      a * ∑ i : Fin 2, C (B (e i) (e i)) at ht
    simpa only [Fin.sum_univ_two, hz, mul_zero] using ht
  have huc := hu.comp z hp
  have hwc := hw.comp z (hp.differentiableAt (by norm_num))
  have cOF (i : Fin 2) :
      fderiv ℝ (fun y => w (phi y) • fderiv ℝ (u ∘ phi) y (e i)) z =
      w (phi z) • fderiv ℝ (fun y => fderiv ℝ (u ∘ phi) y (e i)) z +
        (fderiv ℝ (w ∘ phi) z).smulRight (fderiv ℝ (u ∘ phi) z (e i)) :=
    (hwc.hasFDerivAt.smul
      (((huc.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := e i))).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hterm (i : Fin 2) : aco Gamma (u ∘ phi)
      (fun y => w (phi y) • fderiv ℝ (u ∘ phi) y (e i)) (e i) z =
      B (Q (e i)) (Q (e i)) + w (phi z) • L (fderiv ℝ (fderiv ℝ phi) z (e i) (e i)) := by
    rw [bp4, cOF i]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [ckt huc, dj9 hu hp,
      fderiv_comp z (hu.differentiableAt (by norm_num)) (hp.differentiableAt (by norm_num)),
      fderiv_comp z hw (hp.differentiableAt (by norm_num))]
    rw [g8Z]
    simp only [Function.comp_apply, Q, L, ContinuousLinearMap.comp_apply, map_smul, smul_add]
    module
  simp_rw [hterm]
  rw [Fin.sum_univ_two]
  have hm : (B (Q (e 0)) (Q (e 0)) + w (phi z) • L
      (fderiv ℝ (fderiv ℝ phi) z (e 0) (e 0))) +
      (B (Q (e 1)) (Q (e 1)) + w (phi z) • L
      (fderiv ℝ (fderiv ℝ phi) z (e 1) (e 1))) =
      (B (Q (e 0)) (Q (e 0)) + B (Q (e 1)) (Q (e 1))) +
        w (phi z) • L (fderiv ℝ (fderiv ℝ phi) z (e 0) (e 0) +
          fderiv ℝ (fderiv ℝ phi) z (e 1) (e 1)) := by rw [map_add, smul_add]; abel
  rw [hm, hBq, ab7, map_zero, smul_zero, add_zero]
variable {n : ℕ} {M : Type u} [Qg M]
  [ChartedSpace (Qc ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
private theorem sMa (g : RiemannianMetric n M)
    (f : Plane → M) (hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f)
    (w : Plane → ℝ) (hw : ContDiff ℝ ∞ w) (p q : M) (z : Plane)
    (hp : f z ∈ (extChartAt (𝓡 n) p).source)
    (hq : f z ∈ (extChartAt (𝓡 n) q).source)
    (hzero : let u := extChartAt (𝓡 n) p ∘ f
      let Gamma := aaZ (g.c7 (extChartAt (𝓡 n) p).symm)
      ∑ i : Fin 2, aco Gamma u
        (fun y => w y • fderiv ℝ u y (e i)) (e i) z = 0) :
    let u := extChartAt (𝓡 n) q ∘ f
    let Gamma := aaZ (g.c7 (extChartAt (𝓡 n) q).symm)
    ∑ i : Fin 2, aco Gamma u
      (fun y => w y • fderiv ℝ u y (e i)) (e i) z = 0 := by
  let cp := extChartAt (𝓡 n) p
  let cq := extChartAt (𝓡 n) q
  let u := cp ∘ f
  let v := cq ∘ f
  let T := cq ∘ cp.symm
  let Gp := aaZ (g.c7 cp.symm)
  let Gq := aaZ (g.c7 cq.symm)
  have hu {y : Plane} (hy : f y ∈ cp.source) : ContDiffAt ℝ ∞ u y :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (x := p) (n := ∞)
        (by simpa only [cp, extChartAt_source] using hy)).comp y (hf y))
  have hsource : ∀ᶠ y in 𝓝 z, f y ∈ cp.source ∧ f y ∈ cq.source := by
    filter_upwards [hf.continuous.continuousAt ((isOpen_extChartAt_source p).mem_nhds hp),
      hf.continuous.continuousAt ((isOpen_extChartAt_source q).mem_nhds hq)] with y hyp hyq
    exact ⟨hyp, hyq⟩
  have acP {y : Plane} (hy : f y ∈ cp.source) : T ∘ u =ᶠ[𝓝 y] v := by
    filter_upwards [hf.continuous.continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hy)] with x hx
    exact congrArg cq (cp.left_inv hx)
  have aaL (i : Fin 2) :
      (fun y => fderiv ℝ T (u y) (w y • fderiv ℝ u y (e i))) =ᶠ[𝓝 z]
        (fun y => w y • fderiv ℝ v y (e i)) := by
    filter_upwards [hsource] with y hy
    have hqi : cp.symm (u y) ∈ cq.source := by
      change cp.symm (cp (f y)) ∈ cq.source
      rw [cp.left_inv hy.1]
      exact hy.2
    have hT : ContDiffAt ℝ ∞ T (u y) := contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (x := q) (n := ∞)
        (by simpa only [cq, extChartAt_source] using hqi)).comp _
          ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
            ((isOpen_extChartAt_target p).mem_nhds (cp.map_source hy.1))))
    have hd := (acP hy.1).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp y (hT.differentiableAt (by simp)) ((hu hy.1).differentiableAt (by simp))] at hd
    rw [map_smul]
    exact congrArg (fun A : Plane →L[ℝ] E => w y • A (e i)) hd
  have hterm (i : Fin 2) :
      aco Gq v (fun y => w y • fderiv ℝ v y (e i)) (e i) z =
        fderiv ℝ T (u z) (aco Gp u
          (fun y => w y • fderiv ℝ u y (e i)) (e i) z) := by
    have h := kLt (P := Plane) (u := u)
      (V := fun y => w y • fderiv ℝ u y (e i)) (p := z) g p q (cp.map_source hp)
      (by change cp.symm (cp (f z)) ∈ cq.source; rw [cp.left_inv hp]; exact hq)
      ((hu hp).differentiableAt (by simp))
      ((hw.contDiffAt.smul (((hu hp).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const)).differentiableAt (by simp)) (e i)
    change aco Gq (T ∘ u)
      (fun y => fderiv ℝ T (u y) (w y • fderiv ℝ u y (e i))) (e i) z = _ at h
    rw [e98 Gq _ (acP hp), b4D Gq v (aaL i)] at h
    exact h
  change (∑ i : Fin 2, aco Gq v
    (fun y => w y • fderiv ℝ v y (e i)) (e i) z) = 0
  simp_rw [hterm]
  rw [← map_sum, hzero, map_zero]
private theorem sMb (p q : aZ) (z : Plane)
    (hz : (chartAt Plane p).symm z ∈ (chartAt Plane q).source) :
    let t := (chartAt Plane q) ∘ (chartAt Plane p).symm
    ContDiffAt ℝ ∞ t z ∧ ∃ a : ℝ, 0 < a ∧
      (∀ i j : Fin 2, inner ℝ (fderiv ℝ t z (e i)) (fderiv ℝ t z (e j)) =
        a * (if i = j then 1 else 0)) ∧
      fderiv ℝ (fderiv ℝ t) z (e 0) (e 0) +
        fderiv ℝ (fderiv ℝ t) z (e 1) (e 1) = 0 := by
  let cp := chartAt Plane p
  let cq := chartAt Plane q
  let t := cq ∘ cp.symm
  have hcp := aTh p
  have hcq := aTh q
  have z4 (y : Plane) (hy : cp.symm y ∈ cq.source) :
      ContDiffAt ℝ ∞ t y ∧ (fderiv ℝ t y).IsInvertible ∧
        ∃ a : ℝ, 0 < a ∧ ∀ v w : Plane,
          inner ℝ (fderiv ℝ t y v) (fderiv ℝ t y w) = a * inner ℝ v w := by
    have hqs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ cq (cp.symm y) :=
      (contMDiffOn_chart (I := 𝓡 2) (n := ∞)).contMDiffAt (cq.open_source.mem_nhds hy)
    have hts : ContDiffAt ℝ ∞ t y := contMDiffAt_iff_contDiffAt.mp (hqs.comp y (hcp y))
    have hpt : y ∈ cp.target := by rw [d3D]; exact mem_univ y
    have hpd : cp.symm.MDifferentiable (𝓡 2) (𝓡 2) :=
      ⟨(contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp),
        (contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp)⟩
    have hqd : cq.MDifferentiable (𝓡 2) (𝓡 2) :=
      ⟨(contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp),
        (contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp)⟩
    refine ⟨hts, ?_, ?_⟩
    · change (fderiv ℝ (cq ∘ cp.symm) y).IsInvertible
      rw [← mfderiv_eq_fderiv, mfderiv_comp y (hqs.mdifferentiableAt (by simp))
        ((hcp y).mdifferentiableAt (by simp))]
      exact (show (mfderiv (𝓡 2) (𝓡 2) cq (cp.symm y)).IsInvertible from
        ⟨hqd.mfderiv hy, rfl⟩).comp ⟨hpd.mfderiv hpt, rfl⟩
    · let a := alG y / alG (t y)
      refine ⟨a, div_pos (buW.2 _) (buW.2 _), ?_⟩
      intro v w
      have he : cq.symm ∘ t =ᶠ[𝓝 y] cp.symm := by
        filter_upwards [hcp.continuous.continuousAt (cq.open_source.mem_nhds hy)] with x hx
        exact cq.left_inv hx
      have hval : (fun x => (cq.symm (t x)).1) =ᶠ[𝓝 y] (fun x => (cp.symm x).1) :=
        he.mono fun x hx => congrArg Subtype.val hx
      have hco : ContDiffAt ℝ ∞ (fun x => (cq.symm x).1) (t y) := by
        let : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
        exact contMDiffAt_iff_contDiffAt.mp
          ((contMDiff_coe_sphere (n := 2) (m := ∞) (cq.symm (t y))).comp _
            (hcq (t y)))
      have hder (v : Plane) :
          fderiv ℝ (fun x => (cq.symm x).1) (t y) (fderiv ℝ t y v) =
            fderiv ℝ (fun x => (cp.symm x).1) y v := by
        have h := hval.fderiv_eq (𝕜 := ℝ)
        change fderiv ℝ ((fun x => (cq.symm x).1) ∘ t) y = _ at h
        rw [fderiv_comp y (hco.differentiableAt (by simp)) (hts.differentiableAt (by simp))] at h
        exact congrArg (fun L => L v) h
      have hh := M36.gmv q (t y)
        (fderiv ℝ t y v) (fderiv ℝ t y w)
      rw [hder v, hder w, M36.gmv] at hh
      change alG y * inner ℝ v w =
        alG (t y) * inner ℝ (fderiv ℝ t y v) (fderiv ℝ t y w) at hh
      dsimp only [a]
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff (buW.2 _).ne').mpr
      exact (mul_comm _ _).trans hh.symm
  obtain ⟨ht, g8K, a, ha, acN⟩ := z4 z hz
  refine ⟨ht, a, ha, fun i j => ?_, ?_⟩
  · simpa only [(EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_ite] using acN (e i) (e j)
  · have hlocal : ∀ᶠ y in 𝓝 z, cp.symm y ∈ cq.source :=
      hcp.continuous.continuousAt (cq.open_source.mem_nhds hz)
    have hself : (fun y => inner ℝ (fderiv ℝ t y (e 0)) (fderiv ℝ t y (e 0))) =ᶠ[𝓝 z]
        (fun y => inner ℝ (fderiv ℝ t y (e 1)) (fderiv ℝ t y (e 1))) := by
      filter_upwards [hlocal] with y hy
      obtain ⟨_, _, a, _, hg⟩ := z4 y hy
      rw [hg, hg]
      simp
    have horth : (fun y => inner ℝ (fderiv ℝ t y (e 0)) (fderiv ℝ t y (e 1))) =ᶠ[𝓝 z]
        (fun _ => 0) := by
      filter_upwards [hlocal] with y hy
      obtain ⟨_, _, a, _, hg⟩ := z4 y hy
      rw [hg]
      simp [EuclideanSpace.basisFun, EuclideanSpace.inner_single_left]
    obtain ⟨L, hL⟩ := g8K
    exact jhf
      (ht.of_le (WithTop.coe_le_coe.mpr le_top))
      (by rw [← hL]; exact L.surjective) hself horth
private def jhD (g : RiemannianMetric n M) (alpha : ℝ)
    (f : aZ → M) (p : aZ) : ℝ :=
  (1 + 2 * aPv g f p) ^ (alpha - 1)
private theorem nUb (g : RiemannianMetric n M) (alpha : ℝ)
    (f : aZ → M) (hf : Qd (𝓡 2) (𝓡 n) ∞ f) (p : aZ) :
    ContDiff ℝ ∞ (jhD g alpha f ∘ (chartAt Plane p).symm) := by
  have he : ContDiff ℝ ∞ (aPv g f ∘ (chartAt Plane p).symm) :=
    contMDiff_iff_contDiff.mp ((e9X g f hf).comp
      (aTh p))
  apply ContDiff.rpow_const_of_ne (contDiff_const.add (contDiff_const.mul he))
  intro z
  have hn := e96 g f ((chartAt Plane p).symm z)
  positivity
private theorem nUc (g : RiemannianMetric n M) (alpha : ℝ)
    (f : aZ → M) (hf : Qd (𝓡 2) (𝓡 n) ∞ f) (p : aZ) :
    (fun z => (1 + 2 * agl g (f ∘ (chartAt Plane p).symm) z /
      alG z) ^ (alpha - 1)) =
      jhD g alpha f ∘ (chartAt Plane p).symm := by
  funext z
  rw [enC g f (hf.of_le (by simp))]
  change (1 + 2 * (aPv g f ((chartAt Plane p).symm z) *
      alG z) / alG z) ^ (alpha - 1) = _
  rw [← mul_assoc, mul_div_cancel_right₀ _ (buW.2 z).ne']
  rfl
theorem sMc
    {g : RiemannianMetric n M} {a6m alpha : ℝ} (S : gmQ g a6m alpha)
    (hf : Qd (𝓡 2) (𝓡 n) ∞ S.map) : dxD g alpha S.map := by
  intro p b z hb
  let cp := chartAt Plane p
  let q := cp.symm z
  let cq := chartAt Plane q
  let f := S.map
  let w := jhD g alpha f
  let v := f ∘ cp.symm
  let u := extChartAt (𝓡 n) b ∘ v
  let uq := extChartAt (𝓡 n) b ∘ f ∘ cq.symm
  let t := cq ∘ cp.symm
  let Gamma := aaZ (g.c7 (extChartAt (𝓡 n) b).symm)
  have hq : q ∈ cq.source := mem_chart_source Plane q
  have htq : t z = cq q := rfl
  have hqt : cq.symm (t z) = q := cq.left_inv hq
  have hsmooth : ContDiffAt ℝ ∞ (crd (n := n) f q) (cq q) := by
    apply contMDiffAt_iff_contDiffAt.mp
    have he : f (cq.symm (cq q)) = f q := congrArg f (cq.left_inv hq)
    exact (contMDiffAt_extChartAt' (x := f q) (n := ∞) (by
      change f (cq.symm (cq q)) ∈ (chartAt E (f q)).source
      rw [he]; exact mem_chart_source _ _)).comp _ ((hf.comp (aTh q)) (cq q))
  have hlocal := sL8 (S.chart q).nUd
    S.kLF.1.le hsmooth
  let u0 := extChartAt (𝓡 n) (f q) ∘ f ∘ cq.symm
  have aiL : (fun y => (1 + (∑ i : Fin 2,
      g.c7 (extChartAt (𝓡 n) (f q)).symm (u0 y)
        (fderiv ℝ u0 y (e i)) (fderiv ℝ u0 y (e i))) /
      alG y) ^ (alpha - 1)) =ᶠ[𝓝 (t z)] w ∘ cq.symm := by
    have hy0 : f (cq.symm (t z)) ∈ (extChartAt (𝓡 n) (f q)).source := by
      rw [hqt]; exact mem_extChartAt_source _
    filter_upwards [(hf.comp (aTh q)).continuous.continuousAt
      ((isOpen_extChartAt_source (f q)).mem_nhds hy0)] with y hy
    have he := enP g (f q)
      ((hf.comp (aTh q)).mdifferentiable (by simp) y) hy
    have fad := congrFun (nUc g alpha f hf q) y
    dsimp only [Function.comp_apply, w, jhD] at fad ⊢
    rw [he] at fad
    change (1 + 2 * ((1 / 2 : ℝ) * (∑ i : Fin 2,
      g.c7 (extChartAt (𝓡 n) (f q)).symm (u0 y)
        (fderiv ℝ u0 y (e i)) (fderiv ℝ u0 y (e i)))) / alG y) ^
      (alpha - 1) = _ at fad
    simpa only [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using fad
  have heq0 : (∑ i : Fin 2, aco
      (aaZ (g.c7 (extChartAt (𝓡 n) (f q)).symm)) u0
      (fun y => w (cq.symm y) • fderiv ℝ u0 y (e i)) (e i) (t z)) = 0 := by
    change (∑ i : Fin 2, aco
      (aaZ (g.c7 (extChartAt (𝓡 n) (f q)).symm)) u0
      (fun y => (1 + (∑ j : Fin 2,
        g.c7 (extChartAt (𝓡 n) (f q)).symm (u0 y)
          (fderiv ℝ u0 y (e j)) (fderiv ℝ u0 y (e j))) /
        alG y) ^ (alpha - 1) • fderiv ℝ u0 y (e i)) (e i) (t z)) = 0 at hlocal
    convert hlocal using 1
    apply Finset.sum_congr rfl
    intro i _
    exact b4D _ u0
      (aiL.symm.mono fun y hy => congrArg (fun a : ℝ => a • fderiv ℝ u0 y (e i)) hy) (e i)
  have heqb := sMa g (f ∘ cq.symm) (hf.comp (aTh q))
    (w ∘ cq.symm) (nUb g alpha f hf q) (f q) b (t z)
    (by rw [Function.comp_apply, hqt]; exact mem_extChartAt_source _)
    (by simpa only [Function.comp_apply, hqt, q, cp] using hb) heq0
  obtain ⟨ht, a, ha, acN, ab7⟩ := sMb p q z hq
  have huq : ContDiffAt ℝ ∞ uq (t z) := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (x := b) (n := ∞) (by
      simpa only [Function.comp_apply, hqt, q, cp, extChartAt_source] using hb)).comp _
        ((hf.comp (aTh q)) (t z)))
  have heqc := sL9 Gamma (w ∘ cq.symm)
    (huq.of_le (WithTop.coe_le_coe.mpr le_top))
    (ht.of_le (WithTop.coe_le_coe.mpr le_top))
    ((nUb g alpha f hf q).differentiable (by simp) _) ha acN ab7 heqb
  have hinv : cq.symm ∘ t =ᶠ[𝓝 z] cp.symm := by
    filter_upwards [(aTh p).continuous.continuousAt
      (cq.open_source.mem_nhds hq)] with y hy
    exact cq.left_inv hy
  have jhE : uq ∘ t =ᶠ[𝓝 z] u :=
    hinv.mono fun y hy => congrArg (fun p => extChartAt (𝓡 n) b (f p)) hy
  have sMd : (fun y => w (cq.symm (t y))) =ᶠ[𝓝 z] w ∘ cp.symm :=
    hinv.mono fun y hy => congrArg w hy
  change (∑ i : Fin 2, aco Gamma u
    (fun y => (1 + 2 * agl g v y / alG y) ^ (alpha - 1) •
      fderiv ℝ u y (e i)) (e i) z) = 0
  have hwe (y : Plane) :
      (1 + 2 * agl g v y / alG y) ^ (alpha - 1) =
        w (cp.symm y) := congrFun (nUc g alpha f hf p) y
  simp_rw [hwe]
  convert heqc using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [e98 Gamma _ jhE]
  apply b4D Gamma u _ (e i)
  filter_upwards [sMd, jhE.fderiv (𝕜 := ℝ)] with y hy hdy
  simp only [Function.comp_apply] at hy ⊢
  rw [hy, hdy]
theorem sMe [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) (x : M) (hpi : Nontrivial (HomotopyGroup.Pi 2 M x))
    (a6m : ℝ) (oQ : 0 < a6m)
    (regular : ∀ (alpha : ℝ) (S : gmQ g a6m alpha),
      Qd (𝓡 2) (𝓡 n) ∞ S.map) :
    ∃ (alpha : ℕ → ℝ) (f : ℕ → aZ → M),
      Tendsto alpha atTop (𝓝 1) ∧
      (∀ j, 1 ≤ alpha j ∧ alpha j ≤ 33 / 32) ∧
      (∀ j, Qd (𝓡 2) (𝓡 n) ∞ (f j)) ∧
      (∀ j, ¬ aFp (f j)) ∧
      (∀ j (h : aZ → M), Qd (𝓡 2) (𝓡 n) ∞ h →
        ¬ aFp h →
        aMi g (alpha j) (f j) ≤ aMi g (alpha j) h) ∧
      (∀ j, dxD g (alpha j) (f j)) ∧
      ∀ j, aMi g (alpha j) (f j) =
        sInf (bZV g (alpha j)) := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let d := min a6m (1 / 32 : ℝ) / 2
  have hd : 0 < d := div_pos (lt_min oQ (by norm_num)) (by norm_num)
  have hde : d < a6m := by
    have hm := min_le_left a6m (1 / 32 : ℝ)
    dsimp only [d]
    linarith
  have jhF : d ≤ 1 / 32 := by
    have hm := min_le_right a6m (1 / 32 : ℝ)
    dsimp only [d]
    linarith
  let alpha := fun j : ℕ => 1 + d / ((j : ℝ) + 1)
  have hdiv (j : ℕ) : 0 < d / ((j : ℝ) + 1) ∧ d / ((j : ℝ) + 1) ≤ d :=
    ⟨div_pos hd (by positivity), div_le_self hd.le (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩
  have hmem (j : ℕ) : alpha j ∈ Ioo 1 (1 + a6m) :=
    ⟨by dsimp [alpha]; linarith [(hdiv j).1],
      by dsimp [alpha]; linarith [(hdiv j).2]⟩
  have hrange (j : ℕ) : 1 ≤ alpha j ∧ alpha j ≤ 33 / 32 :=
    ⟨(hmem j).1.le, by dsimp [alpha]; linarith [(hdiv j).2]⟩
  choose S hSn hSE using fun j => sMf g x hpi (hmem j)
    (by linarith [(hrange j).2] : alpha j ≤ 2)
  have hs (j : ℕ) := regular (alpha j) (S j)
  refine ⟨alpha, fun j => (S j).map, ?_, hrange, hs, hSn, ?_, ?_, fun j => hSE j (hs j)⟩
  · have ht : Tendsto (fun j : ℕ => 1 + d * (1 / ((j : ℝ) + 1))) atTop
        (𝓝 (1 + d * 0)) := tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    convert ht using 1 <;> simp only [alpha, mul_zero, add_zero, mul_one_div]
  · intro j h hh hn
    rw [hSE j (hs j)]
    exact csInf_le (jhi g (alpha j)) ⟨h, hh, hn, rfl⟩
  · intro j
    exact sMc (S j) (hs j)
theorem sJ1 [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) (x : M) (hpi : Nontrivial (HomotopyGroup.Pi 2 M x)) :
    ∃ (alpha : ℕ → ℝ) (f : ℕ → aZ → M),
      Tendsto alpha atTop (𝓝 1) ∧
      (∀ j, 1 ≤ alpha j ∧ alpha j ≤ 33 / 32) ∧
      (∀ j, Qd (𝓡 2) (𝓡 n) ∞ (f j)) ∧
      (∀ j, ¬ aFp (f j)) ∧
      (∀ j (h : aZ → M), Qd (𝓡 2) (𝓡 n) ∞ h →
        ¬ aFp h →
        aMi g (alpha j) (f j) ≤ aMi g (alpha j) h) ∧
      (∀ j, dxD g (alpha j) (f j)) ∧
      ∀ j, aMi g (alpha j) (f j) =
        sInf (bZV g (alpha j)) := by
  obtain ⟨a6m, oQ, regular⟩ := sMg g
  exact sMe g x hpi a6m oQ regular
end PoincareMT.q6
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp Poincare.Geometry.Euclidean
private abbrev E2 := Qc Real (Fin 2)
private abbrev E3 := Qc Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
theorem zQB
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Qh (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qh (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (i : Fin 3) {N : Set E3} (hN : IsOpen N)
    (eY9 : (fun y => data.toalJ.aa7
      (data.am9 i y)) '' sphere (0 : E2) 1 ⊆ N) :
    ∃ Q : Set E3, IsOpen Q ∧ Q ⊆ N ∧
      (fun y => data.toalJ.aa7 (data.am9 i y)) ''
        sphere (0 : E2) 1 ⊆ Q ∧
      (∀ j, j ≠ i →
        Disjoint Q (data.toalJ.flatten.symm ''
          (H '' data.toalJ.C j)) ∧
        Disjoint Q (data.toalJ.flatten.symm ''
          data.toalJ.awq j)) ∧
      ∀ D ∈ data.ends.caps, Disjoint Q (g '' (D.chart '' closedBall (0 : E2) 1)) := by
  obtain ⟨V, hV, hcV, gOV⟩ := zQC
    data hg Φ χ H hH hχ apm ae0 i
  obtain ⟨a, b, ha, hb, bgX⟩ := qxy data hg
  let height := innerSL Real (M.v : E3)
  let Q := N ∩ (data.toalJ.flatten ⁻¹' V) ∩ height ⁻¹' Ioo a b
  have hQ : IsOpen Q :=
    (hN.inter (hV.preimage data.toalJ.flatten.continuous)).inter
      (isOpen_Ioo.preimage height.continuous)
  have hcQ : (fun y => data.toalJ.aa7
      (data.am9 i y)) '' sphere (0 : E2) 1 ⊆ Q := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨eY9 (mem_image_of_mem _ hy), ?_⟩, ?_⟩
    · apply hcV
      rw [data.cUq i]
      exact mem_image_of_mem _ hy
    · have ahw : data.ends.adT < data.ends.adM := by
        rw [data.bYi, data.bYj]
        linarith [data.aIP]
      rcases f3U data i with hl | hu
      · change inner Real (M.v : E3)
          (data.toalJ.aa7 (data.am9 i y)) ∈ Ioo a b
        have heq : inner Real (M.v : E3)
          (data.toalJ.aa7 (data.am9 i y)) =
            data.ends.adT := hl.2 y hy
        rw [heq]
        exact ⟨ha, ahw.trans hb⟩
      · change inner Real (M.v : E3)
          (data.toalJ.aa7 (data.am9 i y)) ∈ Ioo a b
        have heq : inner Real (M.v : E3)
          (data.toalJ.aa7 (data.am9 i y)) =
            data.ends.adM := hu.2 y hy
        rw [heq]
        exact ⟨ha.trans ahw, hb⟩
  refine ⟨Q, hQ, fun y hy => hy.1.1, hcQ, ?_, ?_⟩
  · intro j hji
    constructor
    · apply disjoint_left.mpr
      rintro z hz ⟨x, hx, rfl⟩
      have hzV := hz.1.2
      change data.toalJ.flatten
        (data.toalJ.flatten.symm x) ∈ V at hzV
      rw [Diffeomorph.apply_symm_apply] at hzV
      exact disjoint_left.mp (gOV j hji).1 hzV hx
    · apply disjoint_left.mpr
      rintro z hz ⟨x, hx, rfl⟩
      have hzV := hz.1.2
      change data.toalJ.flatten
        (data.toalJ.flatten.symm x) ∈ V at hzV
      rw [Diffeomorph.apply_symm_apply] at hzV
      exact disjoint_left.mp (gOV j hji).2 hzV hx
  · intro D hD
    apply disjoint_left.mpr
    rintro z hz ⟨q, hq, rfl⟩
    have hh : a < inner Real (M.v : E3) (g q) ∧ inner Real (M.v : E3) (g q) < b := hz.2
    rcases bgX D hD q hq with hl | hu <;> linarith
theorem zQD
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Qh (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qh (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (i : Fin 3) {N : Set E3} (hN : IsOpen N)
    (eY9 : (fun y => data.toalJ.aa7
      (data.am9 i y)) '' sphere (0 : E2) 1 ⊆ N) :
    ∃ (S U : Set E3), Qb S ∧ S ⊆ N ∧ IsOpen U ∧ U ⊆ N ∧
      (fun y => data.toalJ.aa7 (data.am9 i y)) ''
        sphere (0 : E2) 1 ⊆ U ∧
      (∀ j, j ≠ i →
        Disjoint U (data.toalJ.flatten.symm ''
          (H '' data.toalJ.C j)) ∧
        Disjoint U (data.toalJ.flatten.symm ''
          data.toalJ.awq j)) ∧
      (∀ D ∈ data.ends.caps, Disjoint S (g '' (D.chart '' closedBall (0 : E2) 1))) ∧
      ∃ G : Qh (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ z ∉ S, G z = z) ∧
        (∀ z, inner Real (M.v : E3) (G z) = inner Real (M.v : E3) z) ∧
        EqOn G id (data.toalJ.flatten ⁻¹'
          data.toalJ.aqh) ∧
        (∀ D ∈ data.ends.caps, EqOn (G ∘ g) g (D.chart '' closedBall (0 : E2) 1)) ∧
        (∀ j, j ≠ i →
          EqOn G id (data.toalJ.flatten.symm ''
            (H '' data.toalJ.C j)) ∧
          EqOn G id (data.toalJ.flatten.symm ''
            data.toalJ.awq j)) ∧
        (G '' (data.toalJ.flatten.symm ''
          (H '' (data.toalJ.flatten '' range g)))) ∩ U =
          (data.toalJ.aa7 '' sphere (0 : E3) 1) ∩ U := by
  obtain ⟨Q, hQ, hQN, hcQ, frA, qyh⟩ :=
    zQB data hg Φ χ H hH hχ apm ae0 i
      hN eY9
  obtain ⟨S, V, hS, hSQ, hV, hcV, G, hfix, ju, sW, heq⟩ :=
    zQk
      data hg Φ χ H hH hχ apm ae0 i hQ hcQ
  refine ⟨S, V ∩ Q, hS, hSQ.trans hQN, hV.inter hQ,
    inter_subset_right.trans hQN, fun z hz => ⟨hcV hz, hcQ hz⟩, ?_, ?_,
    G, hfix, ju, sW, ?_, ?_, ?_⟩
  · intro j hji
    exact ⟨(frA j hji).1.mono_left inter_subset_right,
      (frA j hji).2.mono_left inter_subset_right⟩
  · intro D hD
    exact (qyh D hD).mono_left hSQ
  · intro D hD q hq
    exact hfix (g q) (fun hs => disjoint_left.mp (qyh D hD)
      (hSQ hs) (mem_image_of_mem g hq))
  · intro j hji
    constructor
    · intro z hz
      exact hfix z (fun hs => disjoint_left.mp (frA j hji).1 (hSQ hs) hz)
    · intro z hz
      exact hfix z (fun hs => disjoint_left.mp (frA j hji).2 (hSQ hs) hz)
  · rw [← inter_assoc, heq, inter_assoc]
private theorem zQE
    {X ι : Type*} {S T B U : Set X} {A D : ι → Set X} (i : ι)
    (hS : S = B ∪ ⋃ j, A j) (hT : T = B ∪ ⋃ j, D j)
    (heq : S ∩ U = T ∩ U) (lW : A i ∩ B = D i ∩ B)
    (abZ : ∀ j, j ≠ i → Disjoint U (A j) ∧ Disjoint U (D j)) :
    A i ∩ U = D i ∩ U := by
  ext x
  constructor
  · rintro ⟨hx, hxU⟩
    have hxT : x ∈ T := (heq ▸
      (show x ∈ S ∩ U from ⟨hS ▸ Or.inr (mem_iUnion.mpr ⟨i, hx⟩), hxU⟩)).1
    rcases hT ▸ hxT with hxB | hxD
    · exact ⟨(lW ▸ (show x ∈ A i ∩ B from ⟨hx, hxB⟩)).1, hxU⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hxD
      by_cases hji : j = i
      · exact ⟨hji ▸ hj, hxU⟩
      · exact False.elim (disjoint_left.mp (abZ j hji).2 hxU hj)
  · rintro ⟨hx, hxU⟩
    have hxS : x ∈ S := (heq.symm ▸
      (show x ∈ T ∩ U from ⟨hT ▸ Or.inr (mem_iUnion.mpr ⟨i, hx⟩), hxU⟩)).1
    rcases hS ▸ hxS with hxB | hxA
    · exact ⟨(lW.symm ▸ (show x ∈ D i ∩ B from ⟨hx, hxB⟩)).1, hxU⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hxA
      by_cases hji : j = i
      · exact ⟨hji ▸ hj, hxU⟩
      · exact False.elim (disjoint_left.mp (abZ j hji).1 hxU hj)
theorem zQF
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Qh (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qh (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (i : Fin 3) {N : Set E3} (hN : IsOpen N)
    (eY9 : (fun y => data.toalJ.aa7
      (data.am9 i y)) '' sphere (0 : E2) 1 ⊆ N) :
    ∃ (S U : Set E3), Qb S ∧ S ⊆ N ∧ IsOpen U ∧ U ⊆ N ∧
      (fun y => data.toalJ.aa7 (data.am9 i y)) ''
        sphere (0 : E2) 1 ⊆ U ∧
      (∀ D ∈ data.ends.caps, Disjoint S (g '' (D.chart '' closedBall (0 : E2) 1))) ∧
      ∃ G : Qh (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ z ∉ S, G z = z) ∧
        (∀ z, inner Real (M.v : E3) (G z) = inner Real (M.v : E3) z) ∧
        EqOn G id (data.toalJ.flatten ⁻¹'
          data.toalJ.aqh) ∧
        (∀ D ∈ data.ends.caps, EqOn (G ∘ g) g (D.chart '' closedBall (0 : E2) 1)) ∧
        (∀ j, j ≠ i →
          EqOn G id (data.toalJ.flatten.symm ''
            (H '' data.toalJ.C j)) ∧
          EqOn G id (data.toalJ.flatten.symm ''
            data.toalJ.awq j)) ∧
        (G '' (data.toalJ.flatten.symm ''
          (H '' data.toalJ.C i))) ∩ U =
          (data.toalJ.flatten.symm ''
            data.toalJ.awq i) ∩ U ∧
        (G '' (data.toalJ.flatten.symm ''
          (H '' (data.toalJ.flatten '' range g)))) ∩ U =
          (data.toalJ.aa7 '' sphere (0 : E3) 1) ∩ U := by
  obtain ⟨S, U, hS, hSN, hU, hUN, hcU, dHc, frB, G,
      hfix, ju, sW, lP, abZ, awY⟩ :=
    zQD
      data hg Φ χ H hH hχ apm ae0 i hN eY9
  let J := data.toalJ.flatten.symm
  let W := J '' data.toalJ.aqh
  have eZa : W = data.toalJ.flatten ⁻¹'
      data.toalJ.aqh := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change data.toalJ.flatten
        (data.toalJ.flatten.symm y) ∈
          data.toalJ.aqh
      rwa [Diffeomorph.apply_symm_apply]
    · intro hx
      exact ⟨data.toalJ.flatten x, hx,
        data.toalJ.flatten.symm_apply_apply x⟩
  have hGW : EqOn G id W := eZa ▸ sW
  have dWG : G '' W = W := by rw [image_congr hGW, image_id]
  have eff (j : Fin 3) (hji : j ≠ i) :
      G '' (J '' (H '' data.toalJ.C j)) =
        J '' (H '' data.toalJ.C j) := by
    rw [image_congr (abZ j hji).1, image_id]
  have hcancel (X : Set E3) : J '' (data.toalJ.flatten '' X) = X := by
    rw [image_image]
    change (fun x => data.toalJ.flatten.symm
      (data.toalJ.flatten x)) '' X = X
    simp only [Diffeomorph.symm_apply_apply, image_id']
  refine ⟨S, U, hS, hSN, hU, hUN, hcU, frB,
    G, hfix, ju, sW, lP, abZ, ?_, awY⟩
  apply zQE i
    (A := fun j => G '' (J '' (H '' data.toalJ.C j)))
    (D := fun j => J '' data.toalJ.awq j) (B := W)
    (S := G '' (J '' (H '' (data.toalJ.flatten '' range g))))
    (T := data.toalJ.aa7 '' sphere (0 : E3) 1)
  · rw [data.dGT, image_union, image_iUnion,
      eY1 data Φ χ H hH hχ apm, image_union, image_iUnion,
      image_union, image_iUnion, dWG]
  · rw [← hcancel (data.toalJ.aa7 '' sphere (0 : E3) 1),
      data.dGU, image_union, image_iUnion]
  · exact awY
  · have lW : (J '' (H '' data.toalJ.C i)) ∩ W =
        (J '' data.toalJ.awq i) ∩ W := by
      change (J '' (H '' data.toalJ.C i)) ∩
        (J '' data.toalJ.aqh) =
          (J '' data.toalJ.awq i) ∩
            (J '' data.toalJ.aqh)
      rw [← image_inter (f := (J : E3 → E3)) J.injective,
        iI3 data Φ χ H hH hχ apm ae0 i,
        image_inter (f := (J : E3 → E3)) J.injective]
    calc
      (G '' (J '' (H '' data.toalJ.C i))) ∩ W =
          G '' ((J '' (H '' data.toalJ.C i)) ∩ W) := by
            rw [image_inter (f := (G : E3 → E3)) G.injective, dWG]
      _ = G '' ((J '' data.toalJ.awq i) ∩ W) := congrArg _ lW
      _ = (J '' data.toalJ.awq i) ∩ W := by
        rw [image_congr (hGW.mono inter_subset_right), image_id]
  · intro j hji
    rw [eff j hji]
    exact dHc j hji
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := Qc Real (Fin 2)
private abbrev E3 := Qc Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zzg
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun q => M.D (f q)) g)
    (hP : P.aIS ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
      {q | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ interior P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (hunique : ∀ q ∈ P.core, mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun y => inner Real (M.v : E3) (g y)) q = 0 → q = p)
    (e : Qa E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ d : alJ M P p e,
      Nat.card d.ends.aE1 = 1 ∨
      ∃ (Φ : Real → Real → Qh (𝓡 2) (𝓡 2) E2 E2 ∞)
        (K : Set E2) (χ : Real → Real),
        (∀ z x, Φ 0 z x = x) ∧
        ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2) ∧
        ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2) ∧
        Qb K ∧ (∀ u z x, x ∉ K → Φ u z x = x) ∧
        ContDiff Real ∞ χ ∧ (∀ z ∈ d.I, χ z = 1) ∧
        (∀ z ∈ d.I, Φ 1 z '' d.A z = d.B z) ∧
        ∃ ρ : Real, 0 < ρ ∧ ∃ U : Set E3, IsOpen U ∧
          agC ρ ⊆ e.source ∧
          (∀ x ∈ agC ρ,
            (Real.sqrt d.scale)⁻¹ • x ∈ closedBall (0 : E2) d.aPi) ∧
          (d.flatten ∘ g ∘ e) '' agC ρ ⊆ U ∧
          ∀ u, EqOn (ayP Φ u) id U := by
  obtain ⟨d, hd⟩ := zzh
    M hg P hP adJ hp hc hunique e he0 hep he hei zF
  rcases hd with hone | ⟨δ, hδ, _, _, K, Φ, hK, hzero, hΦ, hΦi, hfix, hmatch,
    ρ, hρ, U, hU, hsource, oq, amm, auI⟩
  · exact ⟨d, Or.inl hone⟩
  obtain ⟨d', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, jg, _, aao,
      _, iHv, _, hA, hB, hI, _⟩ :=
    qpW M hg P hP adJ
      (interior_subset hp) hc e he0 hep he hei zF d hδ
  refine ⟨d', Or.inr ⟨Φ, K, fun _ => 1, hzero, hΦ, hΦi, hK, hfix,
    contDiff_const, by simp, ?_, ρ, hρ, U, hU, hsource, ?_, ?_, auI⟩⟩
  · intro z hz
    rw [hA, hB]
    exact hmatch z (Ioo_subset_Icc_self (hI hz))
  · simpa only [jg, aao] using oq
  · simpa only [iHv] using amm
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem j3.abzr
    {X ι : Type*} [Qg X] [T2Space X]
    {e : ι → Qa X V3} {R K C F : Set X} {j : V2 → X}
    (he : j3 e K) (hK : Qb K) (hR : IsClosed R) (hKR : K ⊆ R)
    (beF : IsConnected R) (j6 : bKn R)
    (hC : IsClosed C) (bgj : IsConnected C) (hCR : C ⊆ R)
    (hBC : frontier R ⊆ C) (hF : Qb F) (hFR : F ⊆ R)
    (aHb : (Subtype.val : R → X) ⁻¹' C ⊆
      interior ((Subtype.val : R → X) ⁻¹' K))
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' K) = (Subtype.val : R → X) ⁻¹' F)
    (cW : frontier K = frontier R ∪ F)
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x), ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C)
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (e4a : MapsTo j D (interior K)ᶜ) (hjR : MapsTo j D R)
    (hjC : Disjoint (j '' D) C)
    (kZ : ∀ z : D, j z ∈ F ↔ (z : V2) ∈ Q) :
    ∃ H L : Set X,
      Qb H ∧ j3 e H ∧ K ∪ j '' D ⊆ interior H ∧
      L = H ∩ (interior K)ᶜ ∧ Qb L ∧ j3 e L ∧
      ∃ (P : uY e L j) (anW : Set X) (x : X) (M : Set X),
        MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) (interior H ∩ (R \ C)) ∧
        j3 e (K ∪ P.wR) ∧ Qb (K ∪ P.wR) ∧
        K ∪ P.wR ⊆ R ∧
        P.wR ∩ K = P.map '' (Q ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)) ∧
        anW = (F \ P.acw) ∪ P.agy ∧ Qb anW ∧
        frontier (K ∪ P.wR) = frontier R ∪ anW ∧
        x ∈ C ∧ M = _root_.connectedComponentIn (K ∪ P.wR) x ∧
        Qb M ∧ IsConnected M ∧ j3 e M ∧
        C ⊆ M ∧ M ⊆ K ∪ P.wR ∧ M ⊆ R ∧
        (anW ∩ M).Nonempty ∧ Qb (anW ∩ M) ∧ anW ∩ M ⊆ interior R ∧
        Disjoint (frontier R) (anW ∩ M) ∧
        frontier M = frontier R ∪ (anW ∩ M) ∧
        frontier ((Subtype.val : R → X) ⁻¹' M) =
          (Subtype.val : R → X) ⁻¹' (anW ∩ M) ∧
        ((Subtype.val : R → X) ⁻¹' C ⊆ interior ((Subtype.val : R → X) ⁻¹' M)) ∧
        ((Subtype.val : R → X) ⁻¹' frontier R ⊆
          interior ((Subtype.val : R → X) ⁻¹' M)) ∧
        (∀ (y : R) (p : Path y y),
          (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' (anW ∩ M)) →
          ∃ H : p.Homotopy (Path.refl y), ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          IsOpen ((Subtype.val : L → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-ε) ε))) ∧
          IsOpen ((Subtype.val : frontier L → X) ⁻¹'
            (P.map '' (Q ×ˢ Ioo (-ε) ε))) ∧
          IsOpen ((Subtype.val : frontier K → X) ⁻¹'
            (P.map '' (Q ×ˢ Ioo (-ε) ε))) := by
  obtain ⟨H, L, hH, hPH, lP, hLE, hL, hPL, P, anW, cQ,
    _, _, _, bwL, dZT, df0, bSu, heq, bRb, cWC,
    _, bjJ, e35, e36, _, _, _, aMH⟩ :=
    he.abzs
      hK hR hKR hC hBC hFR aHb hrel cW hj hemb e4a hjR hjC kZ
  obtain ⟨_, _, j8⟩ :=
    Set.eiM hC hBC hFR aHb hrel cW
  obtain ⟨hext, eiX⟩ := he.compl_interior
  have fq : frontier (interior K)ᶜ ⊆ interior H := by
    rw [eiX]
    exact he.closed.frontier_subset.trans (fun _ hx => lP (Or.inl hx))
  have brD : frontier L = frontier K ∪ (frontier H ∩ (interior K)ᶜ) := by
    rw [hLE, Set.f5F hPH.closed hext.closed
      fq, eiX]
  have hFH : F ⊆ interior H := by
    intro y hy
    exact lP (Or.inl (he.closed.frontier_subset (cW.symm.subset (Or.inr hy))))
  have hlocal := rfR j8 hFH brD
  have m2b := P.m2c hF hlocal
    inter_subset_right cQ
    (aMH (3 / 4) (by norm_num) (by norm_num)).2.1 hloops
  have eip : anW ⊆ interior R := by
    intro y hy
    exact (mem_interior_iff_notMem_frontier (cWC hy).1).mpr
      (fun h => (cWC hy).2 (hBC h))
  obtain ⟨x, M, hx, hM, hMc, bNd, cEZ, hCM, coV, hMR,
    hne, gbA, gbB, hdisj, a3u, e3P, dZN, iXA⟩ :=
    bwL.rfJ dZT df0
      beF j6 bgj hCR hBC bRb eip bjJ e35 e36
  refine ⟨H, L, hH, hPH, lP, hLE, hL, hPL, P, anW, x, M,
    cQ, bwL, dZT, df0, bSu, heq, bRb, bjJ,
    hx, hM, hMc, bNd, cEZ, hCM, coV, hMR, hne, gbA, gbB, hdisj,
    a3u, e3P, dZN, iXA, ?_, aMH⟩
  intro y p hp
  apply m2b y p
  intro t
  exact heq.subset (hp t).1
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.mUu
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {S : Set E}
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    {x y : E} (C : arZ e f S R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (aer : ∀ j : Fin 2,
      ((D.complex.jZ v).ayT
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.m6 (s false)).space
      (D.complex.m6 (s true)).space)
    (G : ∀ b, oN ≃ₜ (D.complex.m6 (s b)).space)
    (hG : ∀ b, (G b).f8)
    (hQ : ∀ b eps delta (z : oN),
      (z : P2) ∈ ahI eps delta ↔
        (G b z : D.sample → ℝ × V3) ∈ a8p
          (D.complex.m6 (s b)).space
          (fun j w => C.chart (D.inverse w) j.castSucc) (fun _ => true) eps delta)
    (hcenter : ∀ b, (G b ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3) =
        (s b).centroid ℝ id) :
    let V := D.complex.m6 {v}
    let Z := V.space ∩ D.axis.space
    ∃ (axis : Icc (0 : ℝ) 1 ≃ₜ Z)
      (map : ↥(oN ×ˢ Icc (0 : ℝ) 1) ≃ₜ V.space),
      axis.f8 ∧ map.f8 ∧
      (∀ b (z : oN),
        (map ⟨(z, if b then 1 else 0), z.property, by cases b <;> simp⟩ : D.sample → ℝ × V3) = G b z) ∧
      (∀ t : Icc (0 : ℝ) 1,
        (map ⟨((0, 0), t), axu 0 false
          (left_mem_segment ℝ _ _), t.property⟩ : D.sample → ℝ × V3) = axis t) ∧
      (∀ eps delta (z : ↥(oN ×ˢ Icc (0 : ℝ) 1)),
        (z : P2 × ℝ).1 ∈ ahI eps delta ↔
          (map z : D.sample → ℝ × V3) ∈ V.space ∩ {w | ∀ j : Fin 2,
            if (![eps, delta] j) then 0 ≤ C.chart (D.inverse w) j.castSucc
              else C.chart (D.inverse w) j.castSucc ≤ 0}) ∧
      (∀ j (z : ↥(oN ×ˢ Icc (0 : ℝ) 1)),
        (z : P2 × ℝ).1 ∈ alP j ↔ C.chart (D.inverse (map z)) j.castSucc = 0) ∧
      (∀ z : ↥(oN ×ˢ Icc (0 : ℝ) 1),
        (z : P2 × ℝ).1 = (0, 0) ↔ (map z : D.sample → ℝ × V3) ∈ D.axis.space) ∧
      ∀ b (z : ↥(oN ×ˢ Icc (0 : ℝ) 1)),
        (map z : D.sample → ℝ × V3) ∈ (D.complex.m6 (s b)).space ↔
          (z : P2 × ℝ).2 = if b then 1 else 0 := by
  classical
  let V := D.complex.m6 {v}
  let Z := V.space ∩ D.axis.space
  let coords := fun (j : Fin 2) z => C.chart (D.inverse z) j.castSucc
  let ab0 := fun eps delta : Bool => V.space ∩ {z | ∀ j : Fin 2,
    if (![eps, delta] j) then 0 ≤ coords j z else coords j z ≤ 0}
  let face := fun (j : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ coords j z = 0 ∧ ax3.side sign (coords j.rev z)}
  obtain ⟨axis, aQT, aIK, _, _, e23⟩ := D.mUI lP v hv C
    hC n8 mJ aer s hs hcard hvs hdisj G hG hQ hcenter
  have bKj (eps delta : Bool) : ab0 eps delta =
      a8p V.space coords (fun _ => true) eps delta := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, hz.2 0, hz.2 1⟩
    · rintro ⟨hd, h0, h1⟩
      refine ⟨hd, ?_⟩
      intro j
      fin_cases j
      · exact h0
      · exact h1
  have bzd (j : Fin 2) (sign : Bool) : face j sign =
      cw3 V.space coords (fun _ => true) j sign := rfl
  have cEP : {z | z ∈ V.space ∧ coords 0 z = 0 ∧ coords 1 z = 0} = Z := by
    ext z
    exact ⟨fun hz => ⟨hz.1, (mJ z (D.cV5 v hv hz.1)).mpr
      ⟨interior_subset (lP (D.inverse z).property), hz.2⟩⟩,
      fun hz => ⟨hz.1, ((mJ z (D.cV5 v hv hz.1)).mp hz.2).2⟩⟩
  have aDG (eps delta : Bool) :
      ab0 eps delta ∩ ab0 eps (!delta) = face 1 eps ∧
      ab0 eps delta ∩ ab0 (!eps) delta = face 0 delta ∧
      ab0 eps delta ∩ ab0 (!eps) (!delta) = Z := by
    have h := dJf V.space coords (fun _ => true) eps delta
    rw [bKj, bKj, bKj, bKj, bzd, bzd, ← cEP]
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have cpv (eps delta : Bool) : face 0 delta ∩ face 1 eps = Z := by
    rw [bzd, bzd, ← cEP]
    exact (dJf V.space coords (fun _ => true) eps delta).2.2.2
  have dqK : (⋃ eps, ⋃ delta, ab0 eps delta) = V.space := by
    simp only [bKj]
    exact kjz V.space coords (fun _ => true)
  choose maps eh1 eh2 f9t eh3 mUS using
    fun eps delta => e23 ![eps, delta]
  have h0 (eps delta : Bool) (z : ↥(afy 0 delta ×ˢ Icc (0 : ℝ) 1)) :
      (maps eps delta ⟨z, (bgr eps delta).1
        (Or.inr (Or.inl z.property.1)), z.property.2⟩ : D.sample → ℝ × V3) =
          aQT 0 delta z := eh2 eps delta 0 z
  have h1 (eps delta : Bool) (z : ↥(afy 1 eps ×ˢ Icc (0 : ℝ) 1)) :
      (maps eps delta ⟨z, (bgr eps delta).1
        (Or.inr (Or.inr z.property.1)), z.property.2⟩ : D.sample → ℝ × V3) =
          aQT 1 eps z := eh2 eps delta 1 z
  obtain ⟨map, hmap, aas, hmem⟩ := kjA 0 1 ab0 face Z V.space
    aQT maps eh1 aDG cpv dqK h0 h1
      (fun t => (axis t : D.sample → ℝ × V3)) eh3
  have aFL (b : Bool) (z : oN) :
      (map ⟨(z, if b then 1 else 0), z.property, by cases b <;> simp⟩ : D.sample → ℝ × V3) = G b z := by
    obtain ⟨eps, oQ⟩ := mem_iUnion.mp z.property
    obtain ⟨delta, hz⟩ := mem_iUnion.mp oQ
    exact (aas eps delta ⟨(z, if b then 1 else 0), hz, by cases b <;> simp⟩).trans
      (f9t eps delta b ⟨z, hz⟩)
  refine ⟨axis, map, aIK, hmap, aFL, ?_, hmem, ?_, ?_, ?_⟩
  · intro t
    exact (aas false false ⟨((0, 0), t), dJa, t.property⟩).trans
      (eh3 false false t)
  · exact kjB map coords hmem
  · intro z
    exact (iTj map coords hmem cEP z).trans
      (and_iff_right (map z).property)
  · intro b z
    exact f9u (by cases b <;> simp) map (G b) (aFL b) z
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
variable {X ι : Type*} [Qg X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
structure dI7 (D : anD old i)
    [Fintype D.complex.faces] {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3) where
  x : Fin (n + 3) → V2
  y : Fin (n + 3) → V2
  chart : ∀ j, aU6 e f R (x j) (y j)
  source : ∀ j, MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ (p j)).space
    (chart j).chart.source
  affine : ∀ j, (D.complex.jZ (p j)).n9
    (fun z ↦ (chart j).chart (D.inverse z))
  mUw : ∀ j z, z ∈ (D.complex.jZ (p j)).space →
    (z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
      (chart j).chart (D.inverse z) 0 = 0 ∧ (chart j).chart (D.inverse z) 1 = 0)
  mUx : ∀ j (k : Fin 2),
    ((D.complex.jZ (p j)).ayT
      {z | (D.inverse z : X) ∈ R ∧ (chart j).chart (D.inverse z) k.castSucc = 0}).space =
    (D.complex.jZ (p j)).space ∩
      {z | (D.inverse z : X) ∈ R ∧ (chart j).chart (D.inverse z) k.castSucc = 0}
  joint : ∀ j, oN ≃ₜ
    (D.complex.m6 {p j, p (finRotate (n + 3) j)}).space
  dIY : ∀ j, (joint j).f8
  left : Fin (n + 3) → anl
  right : Fin (n + 3) → anl
  map : ∀ j, ↥(oN ×ˢ Icc (0 : ℝ) 1) ≃ₜ
    (D.complex.m6 {p j}).space
  dIX : ∀ j, (map j).f8
  lower : ∀ j (z : oN),
    (map j ⟨(z, 0), z.property, le_rfl, zero_le_one⟩ : D.sample → ℝ × V3) =
      joint ((finRotate (n + 3)).symm j) ((left j).diamond z)
  upper : ∀ j (z : oN),
    (map j ⟨(z, 1), z.property, zero_le_one, le_rfl⟩ : D.sample → ℝ × V3) =
      joint j ((right j).diamond z)
  cwv : ∀ j k (z : ↥(oN ×ˢ Icc (0 : ℝ) 1)),
    (z : P2 × ℝ).1 ∈ alP k ↔ (chart j).chart (D.inverse (map j z)) k.castSucc = 0
  axis : ∀ j (z : ↥(oN ×ˢ Icc (0 : ℝ) 1)),
    (z : P2 × ℝ).1 = (0, 0) ↔ (map j z : D.sample → ℝ × V3) ∈ D.axis.space
open Classical in
theorem anD.mUq
    (D : anD old i) (lP : D.core ⊆ interior R)
    {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3)
    (hpi : Function.Injective p) (hpv : range p = D.axis.vertices)
    (hpf : ∀ s : Finset (D.sample → ℝ × V3), s ∈ D.axis.faces ↔
      s.Nonempty ∧ ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)}) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    Nonempty (dI7 D p) := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  obtain ⟨x, y, C, hC, n8, mJ, aer, caP⟩ := D.mUr lP
  let Edge := {s : Finset (D.sample → ℝ × V3) // s ∈ D.axis.faces ∧ s.card = 2}
  have mUs (s : Edge) := caP s s.property.1 s.property.2
  choose G hG hcenter aCa mUt using mUs
  have hnext (j : Fin (n + 3)) : j ≠ finRotate (n + 3) j := by
    intro h
    have h' : (1 : Fin (n + 3)) = 0 := add_left_cancel
      (show j + 1 = j + 0 by simpa only [finRotate_apply, add_zero] using h.symm)
    have := congrArg Fin.val h'
    norm_num at this
  let vertex (j : Fin (n + 3)) : D.axis.vertices := ⟨p j, hpv ▸ mem_range_self j⟩
  let edge (j : Fin (n + 3)) : Edge :=
    ⟨{p j, p (finRotate (n + 3) j)},
      (hpf _).mpr ⟨Finset.insert_nonempty _ _, j, subset_rfl⟩,
      Finset.card_pair (hpi.ne (hnext j))⟩
  let incident (j : Fin (n + 3)) (b : Bool) :=
    if b then j else (finRotate (n + 3)).symm j
  have a2U (j : Fin (n + 3)) (b : Bool) :
      (vertex j : D.sample → ℝ × V3) ∈ (edge (incident j b) : Finset _) := by
    cases b <;> simp [vertex, edge, incident]
  have hframe (j : Fin (n + 3)) (b : Bool) :=
    mUt (edge (incident j b)) (vertex j) (a2U j b)
  choose a ha kH using hframe
  have f5V := (D.complex.iMF D.axis D.aKw
    D.f9j p hpi hpv hpf).2.2.2.1
  have aPN (j : Fin (n + 3)) :
      ∃ map : ↥(oN ×ˢ Icc (0 : ℝ) 1) ≃ₜ
        (D.complex.m6 {p j}).space,
        map.f8 ∧
        (∀ b (z : oN),
          (map ⟨(z, if b then 1 else 0), z.property, by cases b <;> simp⟩ : D.sample → ℝ × V3) =
            G (edge (incident j b)) ((a j b).symm.diamond z)) ∧
        (∀ k (z : ↥(oN ×ˢ Icc (0 : ℝ) 1)),
          (z : P2 × ℝ).1 ∈ alP k ↔ (C (vertex j)).chart (D.inverse (map z)) k.castSucc = 0) ∧
        ∀ z : ↥(oN ×ˢ Icc (0 : ℝ) 1),
          (z : P2 × ℝ).1 = (0, 0) ↔ (map z : D.sample → ℝ × V3) ∈ D.axis.space := by
    have hne : (finRotate (n + 3)).symm j ≠ j := by
      intro h
      exact hnext j (by simpa only [Equiv.apply_symm_apply] using congrArg (finRotate (n + 3)) h)
    have hdisj := f5V ((finRotate (n + 3)).symm j) j hne
    let s : Bool → Finset (D.sample → ℝ × V3) := fun b => edge (incident j b)
    let Gj : ∀ b, oN ≃ₜ (D.complex.m6 (s b)).space :=
      fun b => (a j b).symm.diamond.trans (G (edge (incident j b)))
    have hGj (b : Bool) : (Gj b).f8 := ha j b
    have hGq (b : Bool) := q52 (Gj b)
      (fun k z => (C (vertex j)).chart (D.inverse z) k.castSucc) (kH j b)
    have hGc (b : Bool) : (Gj b ⟨(0, 0),
        axu 0 false (left_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3) =
          (s b).centroid ℝ id := by
      change (G (edge (incident j b)) ((a j b).symm.diamond _) : D.sample → ℝ × V3) = _
      have hz : (a j b).symm.diamond ⟨(0, 0),
          axu 0 false (left_mem_segment ℝ _ _)⟩ =
          ⟨(0, 0), mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false, dJa⟩⟩⟩ :=
        Subtype.ext (a j b).symm.q53
      rw [hz]
      exact hcenter (edge (incident j b))
    obtain ⟨_, map, _, hm, j6, _, _, hms, hma, _⟩ :=
      D.mUu lP (vertex j) (vertex j).property (C (vertex j))
        (hC (vertex j)) (n8 (vertex j)) (mJ (vertex j)) (aer (vertex j)) s
        (fun b => (edge (incident j b)).property.1)
        (fun b => (edge (incident j b)).property.2) (a2U j)
        (by simpa only [s, edge, incident, Bool.false_eq_true, ↓reduceIte] using hdisj)
        Gj hGj hGq hGc
    exact ⟨map, hm, j6, hms, hma⟩
  choose map hmap j6 hmaps mUv using aPN
  exact ⟨{
    x := fun j => x (vertex j)
    y := fun j => y (vertex j)
    chart := fun j => C (vertex j)
    source := fun j => hC (vertex j)
    affine := fun j => n8 (vertex j)
    mUw := fun j => mJ (vertex j)
    mUx := fun j => aer (vertex j)
    joint := fun j => G (edge j)
    dIY := fun j => hG (edge j)
    left := fun j => (a j false).symm
    right := fun j => (a j true).symm
    map := map
    dIX := hmap
    lower := fun j z => j6 j false z
    upper := fun j z => j6 j true z
    cwv := hmaps
    axis := mUv }⟩
theorem anD.abj1 [T2Space X]
    (D : anD old i) (lP : D.core ⊆ interior R)
    (hf : e5 e f (closedBall (0 : V2) 1))
    (hin : MapsTo f (closedBall (0 : V2) 1) R)
    (cW : ∀ z ∈ closedBall (0 : V2) 1, f z ∈ frontier R ↔ z ∈ sphere (0 : V2) 1)
    (hself : old.mate i = i) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    ∃ (n : ℕ) (p : Polygon (D.sample → ℝ × V3) (n + 3)),
      Function.Injective p ∧ p.vH ∧ range p = D.axis.vertices ∧
      p.boundary ℝ = D.axis.space ∧
      (∀ s : Finset (D.sample → ℝ × V3), s ∈ D.axis.faces ↔ s.Nonempty ∧
        ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)}) ∧
      Nonempty (dI7 D p) := by
  obtain ⟨n, p, hpi, hP, hpv, mUz, hpf, _⟩ := D.q9M hf hin cW hself
  exact ⟨n, p, hpi, hP, hpv, mUz, hpf,
    D.mUq lP p hpi hpv hpf⟩
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace Geometry.aSp
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
theorem aaXY
    {κ : Type*} [Finite κ] (A r : κ → Set V4)
    (hA : ∀ i, c8 V3 (A i) (r i))
    (hAS : ∀ i, A i ⊆ sphere)
    (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hopen : ∀ i, IsOpen ((Subtype.val : sphere → V4) ⁻¹' (A i \ r i)))
    {K : Set V4} (hK : Qb K) (hKsub : K ⊆ sphere \ ⋃ i, A i) :
    ∃ B t : κ → Set V4,
      (∀ i, c8 V3 (B i) (t i) ∧ B i ⊆ sphere ∧
        A i ⊆ B i \ t i ∧ Disjoint (B i) K ∧
        IsOpen ((Subtype.val : sphere → V4) ⁻¹' (B i \ t i))) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      IsConnected (sphere \ ⋃ i, B i \ t i) ∧
      K ⊆ sphere \ ⋃ i, B i \ t i ∧
      (sphere \ ⋃ i, B i \ t i) ⊆ sphere \ ⋃ i, A i := by
  classical
  have hAK (i : κ) : A i ⊆ Kᶜ := by
    intro x hx hKx
    exact (hKsub hKx).2 (mem_iUnion.mpr ⟨i, hx⟩)
  obtain ⟨U, hU, dIz⟩ :=
    Poincare.Topology.qZB
      A (fun _ => Kᶜ) (fun i => (hA i).isCompact) hdis
      (fun _ => hK.isClosed.isOpen_compl) hAK
  have hSc : Qb sphere := (isCompact_closedBall (0 : V4) 1).of_isClosed_subset
    isClosed_frontier isClosed_closedBall.frontier_subset
  have ddT (i : κ) : ∃ B t : Set V4,
      c8 V3 B t ∧ B ⊆ sphere ∧ A i ⊆ B \ t ∧ B ⊆ U i ∧
      IsOpen ((Subtype.val : sphere → V4) ⁻¹' (B \ t)) := by
    obtain ⟨B, t, hB, hBS, hAB, kO, hBo, _⟩ :=
      (hA i).aaXZ (hAS i) (hopen i)
        (hSc.diff (hU i).1) sdiff_subset
        (disjoint_left.mpr (fun _ hx hy => hy.2 ((hU i).2.1 hx)))
    have hBU : B ⊆ U i := by
      intro x hx
      by_contra hxu
      exact disjoint_left.mp kO hx ⟨hBS hx, hxu⟩
    exact ⟨B, t, hB, hBS, hAB, hBU, hBo⟩
  choose B t hB hBS hAB hBU hBo using ddT
  have avM : Pairwise (fun i j => Disjoint (B i) (B j)) :=
    fun i j hij => (dIz hij).mono (hBU i) (hBU j)
  have hBK (i : κ) : Disjoint (B i) K :=
    disjoint_left.mpr (fun _ hx hxK => (hU i).2.2 (hBU i hx) hxK)
  refine ⟨B, t, fun i => ⟨hB i, hBS i, hAB i, hBK i, hBo i⟩, avM,
    aaX0 B t hB hBS avM hBo, ?_, ?_⟩
  · intro x hx
    refine ⟨(hKsub hx).1, ?_⟩
    intro hxb
    obtain ⟨i, hxi, _⟩ := mem_iUnion.mp hxb
    exact disjoint_left.mp (hBK i) hxi hx
  · rintro x ⟨hxS, hxb⟩
    refine ⟨hxS, ?_⟩
    intro hxa
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxa
    exact hxb (mem_iUnion.mpr ⟨i, hAB i hxi⟩)
theorem aaX1
    {κ : Type*} [Finite κ] (A r : κ → Set V4)
    (hA : ∀ i, c8 V3 (A i) (r i))
    (hAS : ∀ i, A i ⊆ sphere)
    (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hopen : ∀ i, IsOpen ((Subtype.val : sphere → V4) ⁻¹' (A i \ r i))) :
    IsPreconnected (sphere \ ⋃ i, A i) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨B, t, _, _, hconn, aAW, hsub⟩ :=
    aaXY A r hA hAS hdis hopen
      (isCompact_singleton.insert x) (show ({x, y} : Set V4) ⊆ sphere \ ⋃ i, A i by
        intro z hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy)
  exact ⟨sphere \ ⋃ i, B i \ t i, hsub, aAW (by simp), aAW (by simp),
    hconn.isPreconnected⟩
theorem aaX2
    {κ : Type*} [Finite κ] (A r : κ → Set V4)
    (hA : ∀ i, c8 V3 (A i) (r i))
    (hAS : ∀ i, A i ⊆ sphere)
    (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hopen : ∀ i, IsOpen ((Subtype.val : sphere → V4) ⁻¹' (A i \ r i)))
    (hne : (sphere \ ⋃ i, A i).Nonempty) :
    IsConnected (sphere \ ⋃ i, A i) :=
  ⟨hne, aaX1 A r hA hAS hdis hopen⟩
end Geometry.aSp
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Cube" => closedBall (0 : V3) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Half" => Icc (-(1 / 2) : ℝ) (1 / 2)
local notation "atlas" => (fun _ : Unit => OpenPartialHomeomorph.refl V3)
theorem _root_.Set.c8.aaQs
    {E X : Type*} [Qe E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qe X] [Qf ℝ X] [FiniteDimensional ℝ X]
    {D B : Set X} (h : c8 E D B) (hdim : Module.finrank ℝ E = 3) :
    c8 V3 D B := by
  let coord : E ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨e, he, heb⟩ := h.aXz coord
  exact ⟨h.1, Cube, isCompact_closedBall _ _, convex_closedBall _ _,
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩, e, he, heb⟩
private theorem aaYU : c8 P2 Disk Rim := by
  have hS := _root_.dO.brN
    (L := 8) (u := 0) (by norm_num)
  obtain ⟨e, he, heb⟩ := hS.aXz (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  apply hS.bnm sphere_subset_closedBall e.symm he.symm
  intro x
  have h := heb (e.symm x)
  rw [e.apply_symm_apply, frontier_closedBall _ one_ne_zero] at h
  exact h.symm
theorem uY.aaQO
    {j : V2 → V3} (P : uY atlas Cube j)
    (hopen : IsOpen ((Subtype.val : Cube → V3) ⁻¹' P.acw))
    (hPL : j3 atlas P.vY) :
    ∃ (C k : Bool → Set V3) (a : Bool → V3),
      (∀ b, a b ∈ P.vY ∧ C b = connectedComponentIn P.vY (a b)) ∧
      (∀ b, c8 P3 (C b) (frontier (C b)) ∧
        Qb (C b) ∧ j3 atlas (C b) ∧ IsConnected (C b)) ∧
      P.vY = C false ∪ C true ∧ Disjoint (C false) (C true) ∧
      (∀ b, c8 P2 (k b) (P.aw0 b) ∧
        k b ⊆ Sphere ∧ k b ⊆ C b ∧
        frontier (C b) = k b ∪ P.adB b ∧ k b ∩ P.adB b = P.aw0 b ∧
        P.adB b ⊆ C b ∧ Disjoint (C b) (P.adB (!b)) ∧
        C b ∩ P.wR = P.adB b ∧ C b ⊆ Cube) ∧
      P.wR ∪ (C false ∪ C true) = Cube := by
  classical
  have kZ (z : V2 × ℝ) (hz : z ∈ Disk ×ˢ I) :
      P.map z ∈ Sphere ↔ z.1 ∈ Rim := by
    simpa only [frontier_closedBall _ one_ne_zero] using P.proper z hz
  obtain ⟨k, hk, _, fs3⟩ :=
    aaYV P.map P.kfV
      P.injective kZ
  let rE := P.map '' (Rim ×ˢ Half)
  have hkb (b : Bool) : c8 P2 (k b) (P.aw0 b) := (hk b).1
  have hks (b : Bool) : k b ⊆ Sphere := (hk b).2.1
  have iNj (b : Bool) : k b ∩ rE = P.aw0 b := (hk b).2.2
  have aaYW (b : Bool) :
      Rim ×ˢ {if b then (1 / 2 : ℝ) else -(1 / 2)} ⊆ Disk ×ˢ I :=
    (prod_mono sphere_subset_closedBall subset_rfl).trans (uY.b7z b)
  have qZV (z : V2 × ℝ) (hz : z ∈ Disk ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
      z ∈ Disk ×ˢ I :=
    ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have brK (b : Bool) : k b ∩ P.adB b = P.aw0 b := by
    apply Subset.antisymm
    · rintro x ⟨hxk, z, hz, rfl⟩
      have brL := (kZ z (uY.b7z b hz)).mp (hks b hxk)
      exact ⟨z, ⟨brL, hz.2⟩, rfl⟩
    · intro x hx
      exact ⟨(hkb b).1 hx, P.cwi b hx⟩
  have qZW (b : Bool) : Disjoint (k b) P.acw := by
    apply disjoint_left.mpr
    rintro x hxk ⟨z, hz, rfl⟩
    have brL := (kZ z (qZV z hz)).mp (hks b hxk)
    have aYU : P.map z ∈ rE :=
      ⟨z, ⟨brL, hz.2.1.le, hz.2.2.le⟩, rfl⟩
    obtain ⟨w, hw, heq⟩ := (iNj b).subset ⟨hxk, aYU⟩
    have hzw := P.injective (aaYW b hw) (qZV z hz) heq
    have ht : w.2 = if b then (1 / 2 : ℝ) else -(1 / 2) := hw.2
    have ht' := congrArg Prod.snd hzw
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht <;>
      linarith [hz.2.1, hz.2.2]
  have hold : Sphere \ P.acw = k false ∪ k true := by
    apply Subset.antisymm
    · intro x hx
      rcases fs3.symm.subset hx.1 with fOX | aYU
      · exact fOX.symm
      · obtain ⟨z, hz, rfl⟩ := aYU
        have ht : z.2 = -(1 / 2 : ℝ) ∨ z.2 = 1 / 2 := by
          by_contra hn
          push Not at hn
          exact hx.2 ⟨z, ⟨sphere_subset_closedBall hz.1,
            lt_of_le_of_ne hz.2.1 hn.1.symm, lt_of_le_of_ne hz.2.2 hn.2⟩, rfl⟩
        rcases ht with ht | ht
        · exact Or.inl ((hkb false).1 ⟨z, ⟨hz.1, ht⟩, rfl⟩)
        · exact Or.inr ((hkb true).1 ⟨z, ⟨hz.1, ht⟩, rfl⟩)
    · rintro x (hx | hx)
      · exact ⟨hks false hx, fun hu => disjoint_left.mp (qZW false) hx hu⟩
      · exact ⟨hks true hx, fun hu => disjoint_left.mp (qZW true) hx hu⟩
  have fYW (b : Bool) : c8 P2 (P.adB b) (P.aw0 b) :=
    (aaYU.prod_singleton
      (if b then (1 / 2 : ℝ) else -(1 / 2))).aqT
      P.kfV (uY.b7z b) P.injective
  obtain ⟨hc, _, hf, _, _, _⟩ := P.a9y (isCompact_closedBall _ _) hopen
  have cW : frontier P.vY =
      (k false ∪ P.adB false) ∪ (k true ∪ P.adB true) := by
    rw [hf, frontier_closedBall _ one_ne_zero, hold, P.aZb]
    ac_rfl
  obtain ⟨a, ha, _, _, _, _, hcover, hdis, hcap, aso, aa9, oL⟩ :=
    P.aaYX (isCompact_closedBall _ _)
      (isConnected_closedBall (x := (0 : V3)) zero_le_one) hopen hPL
      (P.aaYx hopen hPL)
  let C := fun b => connectedComponentIn P.vY (a b)
  have aiE := aaYv hc hPL a ha C k
    P.adB P.aw0 (fun _ => rfl) hdis
    (fun b => (hkb b).isConnected.isPreconnected) hcap brK
    (fun b => ⟨P.map (1, if b then (1 / 2 : ℝ) else -(1 / 2)),
      ⟨(1, if b then (1 / 2 : ℝ) else -(1 / 2)), ⟨by simp, rfl⟩, rfl⟩⟩) cW
  refine ⟨C, k, a, fun b => ⟨ha b, rfl⟩, ?_, hcover, hdis, ?_, ?_⟩
  · intro b
    obtain ⟨hCc, hCP, hCc', _, hCf⟩ := aiE b
    have hball := aaYZ
      (by simp : Module.finrank ℝ V3 = 3) hCc hCP (hkb b) (fYW b) (brK b) hCf
    exact ⟨hCf.symm ▸ hball, hCc, hCP, hCc'⟩
  · intro b
    exact ⟨hkb b, hks b, (aiE b).2.2.2.1, (aiE b).2.2.2.2,
      brK b, hcap b, aso b, aa9 b,
      (connectedComponentIn_subset _ _).trans sdiff_subset⟩
  · rw [← hcover]
    exact oL
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aanS
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (hR : IsCompact R) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    (hPL : j3 e P.vY)
    (a : Bool → X) (ha : ∀ b, a b ∈ P.adB b) :
    let C := connectedComponentIn R (a false)
    IsCompact (C ∩ P.vY) ∧ j3 e (C ∩ P.vY) ∧
      frontier (C ∩ P.vY) = (frontier C \ P.acw) ∪ P.agy ∧
      ∀ b, connectedComponentIn (C ∩ P.vY) (a b) =
        connectedComponentIn P.vY (a b) := by
  let C := connectedComponentIn R (a false)
  obtain ⟨hQ, _, cW, aph, _, _⟩ := P.a9y hR hopen
  have byT (b : Bool) : P.adB b ⊆ P.vY := by
    intro x hx
    apply (aph.symm.subset ?_).2
    rw [P.aZb]
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  have haR : a false ∈ R := sdiff_subset (byT false (ha false))
  have hC := bnk hR haR
  have hrec : C =
      (connectedComponentIn P.vY (a false) ∪
        connectedComponentIn P.vY (a true)) ∪ P.wR :=
    (P.fsF hR hopen hPL (ha false) (ha true)).1
  have eBx : P.wR ⊆ C := fun _ hx => hrec.symm.subset (Or.inr hx)
  have aanT : P.agy ⊆ C := P.b7y.trans eBx
  have mDF : P.agy ⊆ P.vY := fun x hx =>
    (aph.symm.subset hx).2
  let : LocallyPathConnectedSpace R := he.locallyPathConnectedSpace
  obtain ⟨U, hU, hCU⟩ := b2Z
    (connectedComponentIn_subset R (a false)) (bNc haR)
  have hCf : frontier C = C ∩ frontier R :=
    b20 hR.isClosed hC.isClosed hU hCU
  have hCQ : IsCompact (C ∩ P.vY) := hC.inter_right hQ.isClosed
  have qMm : C ∩ P.vY = P.vY ∩ U := by
    change connectedComponentIn R (a false) ∩ P.vY = _
    rw [hCU]
    ext x
    have hxR : x ∈ P.vY → x ∈ R := fun h => sdiff_subset h
    simp only [mem_inter_iff]
    tauto
  have aanU : IsOpen ((Subtype.val : P.vY → X) ⁻¹' (C ∩ P.vY)) := by
    rw [qMm]
    have heq : (Subtype.val : P.vY → X) ⁻¹' (P.vY ∩ U) =
        (Subtype.val : P.vY → X) ⁻¹' U := by
      ext x
      exact and_iff_right x.property
    rw [heq]
    exact hU.preimage continuous_subtype_val
  have aanV : j3 e (C ∩ P.vY) :=
    hPL.gQF inter_subset_right hCQ.isClosed aanU
  have hCQf : frontier (C ∩ P.vY) = (C ∩ P.vY) ∩ frontier P.vY :=
    b20 hQ.isClosed hCQ.isClosed hU qMm
  refine ⟨hCQ, aanV, ?_, ?_⟩
  · rw [hCQf, cW, hCf]
    ext x
    constructor
    · rintro ⟨⟨hxC, _⟩, hx | hx⟩
      · exact Or.inl ⟨⟨hxC, hx.1⟩, hx.2⟩
      · exact Or.inr hx
    · rintro (⟨⟨hxC, hxf⟩, hxo⟩ | hx)
      · exact ⟨⟨hxC, ⟨hR.isClosed.frontier_subset hxf, hxo⟩⟩, Or.inl ⟨hxf, hxo⟩⟩
      · exact ⟨⟨aanT hx, mDF hx⟩, Or.inr hx⟩
  · intro b
    apply Subset.antisymm
    · exact connectedComponentIn_mono _ inter_subset_right
    · have hDC : connectedComponentIn P.vY (a b) ⊆ C := by
        rw [hrec]
        cases b
        · exact subset_union_of_subset_left subset_union_left _
        · exact subset_union_of_subset_left subset_union_right _
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (byT b (ha b)))
        (subset_inter hDC (connectedComponentIn_subset _ _))
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem kbJ
    {X ι : Type*} [Qg X] [T2Space X]
    {e : ι → Qa X V3} {R K : Set X} {j : V2 → X}
    (P : uY e (R ∩ (interior K)ᶜ) j)
    (hR : Qb R) (he : j3 e R) (hK : j3 e K)
    (hKR : K ⊆ interior R) (B : Bool → Set X)
    (sB : ∀ b, oG e (B b))
    (avM : Disjoint (B false) (B true)) (cW : frontier K = B false ∪ B true)
    (cQ : MapsTo P.map (Disk ×ˢ Icc (-1 : ℝ) 1) (interior R))
    (a0V : P.wR ∩ K = P.map '' (Rim ×ˢ J))
    (owner : Bool) (k q : Bool → Set V3)
    (ayR : ∀ d, P.map '' (Rim ×ˢ J) ⊆ B d ↔ d = owner)
    (hk : ∀ b, c8 P2 (k b) (q b) ∧ k b ⊆ Sphere ∧
      (sB owner).map '' q b = P.aw0 b ∧
      ((sB owner).map '' k b) ∩ (P.map '' (Rim ×ˢ J)) = (sB owner).map '' q b)
    (hcomp : ∀ b, c8 P2 (Sphere \ (k b \ q b)) (q b))
    (hkdis : Disjoint ((sB owner).map '' k true) ((sB owner).map '' k false))
    (hcover : (((sB owner).map '' k true) ∪ ((sB owner).map '' k false)) ∪
      (P.map '' (Rim ×ˢ J)) = B owner) :
      (∀ b, c8 P2 (k b) (q b) ∧ k b ⊆ Sphere ∧
        c8 P2 (Sphere \ (k b \ q b)) (q b) ∧
        (sB owner).map '' q b = P.aw0 b ∧
        ((sB owner).map '' k b) ∩ P.wR = (sB owner).map '' q b ∧
        P.adB b ∩ K = (sB owner).map '' q b) ∧
      Disjoint ((sB owner).map '' k false) ((sB owner).map '' k true) ∧
      B owner \ P.acw = ((sB owner).map '' k false) ∪ ((sB owner).map '' k true) ∧
      Disjoint (B (!owner)) P.wR ∧
      (∀ b, IsConnected (((sB owner).map '' k b) ∪ P.adB b)) ∧
      Disjoint (((sB owner).map '' k false) ∪ P.adB false)
        (((sB owner).map '' k true) ∪ P.adB true) ∧
      (∀ b, Disjoint (B (!owner)) (((sB owner).map '' k b) ∪ P.adB b)) ∧
      (frontier K \ P.acw) ∪ P.agy =
        (B (!owner) ∪ (((sB owner).map '' k false) ∪ P.adB false)) ∪
          (((sB owner).map '' k true) ∪ P.adB true) := by
  let ret := fun b => (sB owner).map '' k b
  have kbK (b : Bool) : ret b ⊆ B owner := by
    rintro x ⟨z, hz, rfl⟩
    rw [(sB owner).map_eq ⟨z, (hk b).2.1 hz⟩]
    exact ((sB owner).parametrization ⟨z, (hk b).2.1 hz⟩).property
  have hBK (b : Bool) : B b ⊆ K := by
    apply subset_trans _ hK.closed.frontier_subset
    rw [cW]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have eBp (b : Bool) : ret b ⊆ K := (kbK b).trans (hBK owner)
  have gQB : P.map '' (Rim ×ˢ J) ⊆ B owner := (ayR owner).mpr rfl
  have lW (b : Bool) : (sB owner).map '' q b = P.aw0 b :=
    (hk b).2.2.1
  have qLk (b : Bool) : P.adB b ⊆ P.agy := by
    rw [P.aZb]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have coM (b : Bool) : P.adB b ⊆ P.wR :=
    (qLk b).trans P.b7y
  have coN (b : Bool) : ret b ∩ P.wR = (sB owner).map '' q b := by
    apply Subset.antisymm
    · rintro x ⟨cv3, biw⟩
      exact (hk b).2.2.2.subset ⟨cv3, a0V.subset ⟨biw, eBp b cv3⟩⟩
    · intro x hx
      have hr := (hk b).2.2.2.symm.subset hx
      exact ⟨hr.1, (a0V.symm.subset hr.2).1⟩
  have aalc := (he.ds0 hR hK hKR).2.2.2.2
  have iCU (b : Bool) : P.adB b ∩ K = (sB owner).map '' q b := by
    rw [lW]
    apply Subset.antisymm
    · rintro x ⟨⟨z, hz, rfl⟩, hxK⟩
      have aP5 := b7z b hz
      have aald : P.map z ∈ frontier K := by
        rw [hK.closed.frontier_eq]
        exact ⟨hxK, (P.inside aP5).2⟩
      have ag8 : P.map z ∈ frontier (R ∩ (interior K)ᶜ) :=
        aalc.symm.subset (Or.inl aald)
      exact ⟨z, ⟨(P.proper z aP5).mp ag8, hz.2⟩, rfl⟩
    · intro x hx
      refine ⟨P.cwi b hx, ?_⟩
      have hxr : x ∈ (sB owner).map '' q b := (lW b).symm.subset hx
      exact eBp b ((image_mono (hk b).1.1) hxr)
  have qLl (b : Bool) : Disjoint (ret b) P.acw := by
    apply disjoint_left.mpr
    intro x cv3 bcT
    have biw : x ∈ P.wR :=
      image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) bcT
    have hxr := (lW b).subset ((coN b).subset ⟨cv3, biw⟩)
    have arW := qLk b (P.cwi b hxr)
    exact (P.b7A.symm.subset arW).2 bcT
  have alI : B owner \ P.acw = ret false ∪ ret true := by
    apply Subset.antisymm
    · rintro x ⟨hxB, bcT⟩
      rcases hcover.symm.subset hxB with (hxt | hxf) | aYU
      · exact Or.inr hxt
      · exact Or.inl hxf
      · obtain ⟨z, hz, rfl⟩ := aYU
        have brH : z.2 = -(1 / 2 : ℝ) ∨ z.2 = 1 / 2 := by
          by_contra h
          push Not at h
          exact bcT ⟨z, ⟨sphere_subset_closedBall hz.1,
            lt_of_le_of_ne hz.2.1 h.1.symm, lt_of_le_of_ne hz.2.2 h.2⟩, rfl⟩
        rcases brH with heq | heq
        · apply Or.inl
          apply image_mono (hk false).1.1
          apply (lW false).symm.subset
          exact ⟨z, ⟨hz.1, heq⟩, rfl⟩
        · apply Or.inr
          apply image_mono (hk true).1.1
          apply (lW true).symm.subset
          exact ⟨z, ⟨hz.1, heq⟩, rfl⟩
    · rintro x (hx | hx)
      · exact ⟨kbK false hx, fun ho => disjoint_left.mp (qLl false) hx ho⟩
      · exact ⟨kbK true hx, fun ho => disjoint_left.mp (qLl true) hx ho⟩
  have qLm : Disjoint (B (!owner)) (B owner) := by
    cases owner
    · exact avM.symm
    · exact avM
  have mCS : Disjoint (B (!owner)) P.wR := by
    apply disjoint_left.mpr
    intro x hxB biw
    exact disjoint_left.mp qLm hxB (gQB (a0V.subset ⟨biw, hBK (!owner) hxB⟩))
  have aale (b : Bool) : IsConnected (ret b ∪ P.adB b) := by
    have fsD : IsConnected (ret b) :=
      (hk b).1.isConnected.image _ ((sB owner).afd.continuousOn.mono (hk b).2.1)
    apply fsD.union _ (P.bYy b)
    obtain ⟨z, hz⟩ := (isConnected_sphere (by simp) (0 : V2) zero_le_one).nonempty
    have hxr : P.map (z, if b then (1 / 2 : ℝ) else -(1 / 2)) ∈ P.aw0 b :=
      ⟨(z, if b then (1 / 2 : ℝ) else -(1 / 2)), ⟨hz, rfl⟩, rfl⟩
    exact ⟨_, (image_mono (hk b).1.1) ((lW b).symm.subset hxr),
      P.cwi b hxr⟩
  have cDl : Disjoint (ret false ∪ P.adB false) (ret true ∪ P.adB true) := by
    apply disjoint_left.mpr
    rintro x (hxf | hcf) (hxt | hct)
    · exact disjoint_left.mp hkdis hxt hxf
    · exact disjoint_left.mp hkdis
        ((image_mono (hk true).1.1) ((iCU true).subset ⟨hct, eBp false hxf⟩)) hxf
    · exact disjoint_left.mp hkdis hxt
        ((image_mono (hk false).1.1) ((iCU false).subset ⟨hcf, eBp true hxt⟩))
    · exact disjoint_left.mp (P.dXq false) hcf hct
  refine ⟨?_, hkdis.symm, alI, mCS, aale, cDl, ?_, ?_⟩
  · intro b
    exact ⟨(hk b).1, (hk b).2.1, hcomp b, lW b, coN b, iCU b⟩
  · intro b
    exact qLm.mono_right (kbK b) |>.union_right (mCS.mono_right (coM b))
  · have dfV : frontier K = B (!owner) ∪ B owner := by
      rw [cW]
      cases owner <;> simp [union_comm]
    have aalf : B (!owner) \ P.acw = B (!owner) := by
      apply sdiff_eq_left.mpr
      exact mCS.mono_right (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self))
    rw [dfV, union_sdiff_distrib, aalf, alI, P.aZb]
    ext x
    simp only [mem_union]
    tauto
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem oG.aamv
    {X ι E : Type*} [MetricSpace X]
    [Qe E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R S U V : Set X} {d q : Set E}
    (s : oG e S) (hR : Qb R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hU : IsOpen U) (hSU : S ⊆ U)
    (hd : c8 P2 d q) (j : E → X)
    (hj : e5 e j d) (hji : InjOn j d)
    (hjR : MapsTo j d (interior R))
    (kZ : ∀ z ∈ d, j z ∈ S ↔ z ∈ q)
    (hV : IsOpen V) (hjV : j '' d ⊆ V) :
    ∃ (K B : Set X) (H : Disk ≃ₜ d) (k : V2 → X),
      Qb K ∧ j3 e K ∧ K ⊆ U ∩ interior R ∧
      Nonempty (oG e B) ∧ Disjoint S B ∧ frontier K = S ∪ B ∧
      K ∩ (j '' d) = j '' q ∧ H.f8 ∧
      (∀ z : Disk, k z = j (H z)) ∧
      (∀ z : Disk, (z : V2) ∈ Rim ↔ (H z : E) ∈ q) ∧
      k '' Disk = j '' d ∧ k '' Rim = j '' q ∧
      Qb (R ∩ (interior K)ᶜ) ∧ j3 e (R ∩ (interior K)ᶜ) ∧
      ∃ P : uY e (R ∩ (interior K)ᶜ) k,
        MapsTo P.map (Disk ×ˢ I) (V ∩ interior R ∩ Bᶜ) ∧
        (∀ z ∈ Disk ×ˢ I, P.map z ∈ S ↔ z.1 ∈ Rim) ∧
        Qb P.vY ∧ j3 e P.vY ∧
        P.wR ∩ K = P.map '' (Rim ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)) ∧
        ∀ η : ℝ, 0 < η → η ≤ 1 →
          IsOpen ((Subtype.val : (R ∩ (interior K)ᶜ : Set X) → X) ⁻¹'
            (P.map '' (Disk ×ˢ Ioo (-η) η))) ∧
          IsOpen ((Subtype.val : S → X) ⁻¹'
            (P.map '' (Rim ×ˢ Ioo (-η) η))) := by
  classical
  obtain ⟨K,B,hK,aRw,hKU,⟨sB⟩,hSB,cW,kS⟩ :=
    s.aamw hR he hSR hU hSU hd j hj.continuousOn kZ
  have hKR : K ⊆ interior R := hKU.trans inter_subset_right
  obtain ⟨hL,ccQ,_,nZ,brD⟩ := he.ds0 hR aRw hKR
  have hjK (z : E) (hz : z ∈ d) : j z ∉ interior K := by
    intro hzK
    obtain ⟨w,hw,heq⟩ := kS.subset ⟨interior_subset hzK,⟨z,hz,rfl⟩⟩
    have hzS : j z ∈ S := heq ▸ (kZ w (hd.1 hw)).mpr hw
    exact (cW.symm.subset (Or.inl hzS)).2 hzK
  have hjB : Disjoint (j '' d) B := by
    apply disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ hxB
    have hxK := aRw.closed.frontier_subset (cW.symm.subset (Or.inr hxB))
    obtain ⟨w,hw,heq⟩ := kS.subset ⟨hxK,⟨z,hz,rfl⟩⟩
    exact disjoint_left.mp hSB (heq ▸ (kZ w (hd.1 hw)).mpr hw) hxB
  have brJ (z : E) (hz : z ∈ d) : j z ∈ frontier (R ∩ (interior K)ᶜ) ↔ z ∈ q := by
    rw [brD,cW]
    constructor
    · rintro ((hzS | hzB) | hzR)
      · exact (kZ z hz).mp hzS
      · exact False.elim (disjoint_left.mp hjB ⟨z,hz,rfl⟩ hzB)
      · exact False.elim (hzR.2 (hjR hz))
    · intro hzq
      exact Or.inl (Or.inl ((kZ z hz).mpr hzq))
  obtain ⟨H0,hH0,hHq⟩ := hd.aXz (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let H := H0.symm
  have hH : H.f8 := hH0.symm
  obtain ⟨u,hu,hHu⟩ := hH
  let k := j ∘ u
  have huD : MapsTo u Disk d := fun z hz => (hHu ⟨z,hz⟩) ▸ (H ⟨z,hz⟩).property
  have aCY (z : Disk) : k z = j (H z) := congrArg j (hHu z).symm
  have brK (z : Disk) : (z : V2) ∈ Rim ↔ (H z : E) ∈ q := by
    have hh := hHq (H z)
    rw [H0.apply_symm_apply,frontier_closedBall _ one_ne_zero] at hh
    exact hh.symm
  have bhZ : e5 e k Disk := by
    have mDp := hu
    obtain ⟨J,hJ,hJs,_⟩ := mDp
    exact hJs ▸ hj.afH J hJ (hJs.symm ▸ hu)
      (fun z hz => huD (hJs.subset hz))
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have cLy : Topology.IsEmbedding (fun z : Disk => k z) := by
    apply (bhZ.continuousOn.domRestrict.isClosedEmbedding ?_).isEmbedding
    intro z w hzw
    have hh := hji (H z).property (H w).property ((aCY z).symm.trans (hzw.trans (aCY w)))
    exact H.injective (Subtype.ext hh)
  have aMM : k '' Disk = j '' d := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨H ⟨z,hz⟩,(H ⟨z,hz⟩).property,(aCY ⟨z,hz⟩).symm⟩
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨H.symm ⟨z,hz⟩,(H.symm ⟨z,hz⟩).property,?_⟩
      rw [aCY,H.apply_symm_apply]
  have aamx : k '' Rim = j '' q := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨H ⟨z,sphere_subset_closedBall hz⟩,(brK _).mp hz,(aCY _).symm⟩
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨H.symm ⟨z,hd.1 hz⟩,(brK _).mpr ?_,?_⟩
      · simpa only [H.apply_symm_apply] using hz
      · rw [aCY,H.apply_symm_apply]
  have hkL : MapsTo k Disk (R ∩ (interior K)ᶜ) := fun z hz =>
    ⟨interior_subset (hjR (huD hz)),hjK _ (huD hz)⟩
  have aRx (z : Disk) : k z ∈ frontier (R ∩ (interior K)ᶜ) ↔ (z : V2) ∈ Rim := by
    rw [aCY,brJ _ (H z).property]
    exact (brK z).symm
  have iye : IsOpen (V ∩ interior R ∩ Bᶜ) :=
    (hV.inter isOpen_interior).inter sB.isCompact.isClosed.isOpen_compl
  have mDo : k '' Disk ⊆ V ∩ interior R ∩ Bᶜ := by
    rw [aMM]
    rintro x hx
    exact ⟨⟨hjV hx,by obtain ⟨z,hz,rfl⟩ := hx; exact hjR hz⟩,
      fun hxB => disjoint_left.mp hjB hx hxB⟩
  obtain ⟨P,ck9,_,b25,j8,_,_,_,_,_,aMH⟩ :=
    iL9 hL ccQ bhZ cLy hkL aRx iye mDo
  have hmark (z : V2 × ℝ) (hz : z ∈ Disk ×ˢ I) : P.map z ∈ S ↔ z.1 ∈ Rim := by
    rw [←P.proper z hz,brD,cW]
    exact ⟨fun h => Or.inl (Or.inl h),fun h => h.elim
      (fun h => h.elim id (fun hb => False.elim ((ck9 hz).2 hb)))
      (fun hr => False.elim (hr.2 (ck9 hz).1.2))⟩
  have aa9 : P.wR ∩ K = P.map '' (Rim ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    apply Subset.antisymm
    · rintro x ⟨⟨z,hz,rfl⟩,hzK⟩
      have aP5 : z ∈ Disk ×ˢ I := ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩
      have avH : P.map z ∈ frontier K := nZ.subset ⟨P.inside aP5,hzK⟩
      have hzr := (P.proper z aP5).mp (brD.symm.subset (Or.inl avH))
      exact ⟨z,⟨hzr,hz.2⟩,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      have aP5 : z ∈ Disk ×ˢ I := ⟨sphere_subset_closedBall hz.1,
        by constructor <;> linarith [hz.2.1,hz.2.2]⟩
      exact ⟨⟨z,⟨sphere_subset_closedBall hz.1,hz.2⟩,rfl⟩,
        aRw.closed.frontier_subset (cW.symm.subset (Or.inl ((hmark z aP5).mpr hz.1)))⟩
  refine ⟨K,B,H,k,hK,aRw,hKU,⟨sB⟩,hSB,cW,kS,⟨u,hu,hHu⟩,
    aCY,brK,aMM,aamx,hL,ccQ,P,ck9,hmark,j8,b25,aa9,?_⟩
  intro η hη hη1
  refine ⟨(aMH η hη hη1).1,?_⟩
  have b24 : S ⊆ frontier (R ∩ (interior K)ᶜ) := fun x hx =>
    brD.symm.subset (Or.inl (cW.symm.subset (Or.inl hx)))
  exact ((aMH η hη hη1).2).preimage (continuous_inclusion b24)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
local notation "J" => Icc (-1 : ℝ) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (J ×ˢ J : Set P2)
local notation "Cube" => (Square ×ˢ J : Set P3)
private def kfr : J ≃ₜ I where
  toFun t := ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
  invFun t := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.property.1, t.property.2]⟩
  left_inv t := by apply Subtype.ext; dsimp; ring
  right_inv t := by apply Subtype.ext; dsimp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
private theorem aaMJ : kfr.f8 := by
  obtain ⟨K, _, hK, hKs, _, _⟩ :=
    (aa2 (by norm_num : (-1 : ℝ) < 1)).aN8
  let a : ℝ →ᴬ[ℝ] ℝ := (1 / 2 : ℝ) •
    (ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ 1)
  refine ⟨a, ?_, ?_⟩
  · rw [← hKs]
    exact (K.wY a).afb hK
  · intro x
    change ((x : ℝ) + 1) / 2 = (1 / 2 : ℝ) * ((x : ℝ) + 1)
    ring
theorem qU5
    {E : Type*} [Qe E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {B S A : Set E} (d r : Bool → Set E)
    (P : B ≃ₜ (d false ×ˢ I : Set (E × ℝ))) (hP : P.f8)
    (hd : c8 P2 (d false) (r false))
    (hcover : (d true ∪ d false) ∪ A = S)
    (hPc : ∀ i (x : B), (x : E) ∈ d i ↔
      (P x : E × ℝ) ∈ d false ×ˢ {if i then (1 : ℝ) else 0})
    (hPa : ∀ x : B, (x : E) ∈ A ↔ (P x : E × ℝ) ∈ r false ×ˢ I) :
    ∃ Q : Cube ≃ₜ B, Q.f8 ∧
      (∀ z : Cube, (Q z : E) ∈ A ↔ |z.val.1.1| = 1 ∨ |z.val.1.2| = 1) ∧
      (∀ i (z : Cube), (Q z : E) ∈ d i ↔ z.val.2 = if i then 1 else -1) ∧
      (∀ z : Cube, (Q z : E) ∈ S ↔
        (|z.val.1.1| = 1 ∨ |z.val.1.2| = 1) ∨ |z.val.2| = 1) ∧
      ∀ z : Cube, (P (Q z) : E × ℝ).2 = (z.val.2 + 1) / 2 := by
  classical
  have hI := aa2 (by norm_num : (-1 : ℝ) < 1)
  obtain ⟨w, hw, aaMK⟩ := (hI.prod hI).buh hd
  let T : Cube ≃ₜ (d false ×ˢ I : Set (E × ℝ)) :=
    (Homeomorph.Set.prod Square J).trans
      ((w.prodCongr kfr).trans (Homeomorph.Set.prod (d false) I).symm)
  let Q := T.trans P.symm
  have hQ : Q.f8 := (hw.prod aaMJ).trans hP.symm
  have aek (z : Square) :
      (z : P2) ∈ (({(-1 : ℝ), 1} ×ˢ J) ∪ (J ×ˢ {(-1 : ℝ), 1})) ↔
        |z.val.1| = 1 ∨ |z.val.2| = 1 := by
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff,
      z.property.1, z.property.2, and_true, true_and]
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1), abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
    tauto
  have ayS (z : Cube) : (Q z : E) ∈ A ↔ |z.val.1.1| = 1 ∨ |z.val.1.2| = 1 := by
    rw [hPa]
    change (P (P.symm (T z)) : E × ℝ) ∈ r false ×ˢ I ↔ _
    rw [P.apply_symm_apply]
    change (w ⟨z.val.1, z.property.1⟩ : E) ∈ r false ∧
      (kfr ⟨z.val.2, z.property.2⟩ : ℝ) ∈ I ↔ _
    rw [and_iff_left (kfr ⟨z.val.2, z.property.2⟩).property,
      ← aaMK, aek]
  have rP (i : Bool) (z : Cube) : (Q z : E) ∈ d i ↔
      z.val.2 = if i then 1 else -1 := by
    rw [hPc]
    change (P (P.symm (T z)) : E × ℝ) ∈ d false ×ˢ {if i then (1 : ℝ) else 0} ↔ _
    rw [P.apply_symm_apply]
    change (w ⟨z.val.1, z.property.1⟩ : E) ∈ d false ∧
      ((z.val.2 + 1) / 2) = (if i then (1 : ℝ) else 0) ↔ _
    rw [and_iff_right (w ⟨z.val.1, z.property.1⟩).property]
    cases i <;> simp only [Bool.false_eq_true, if_false, if_true] <;> constructor <;> intro h <;> linarith
  refine ⟨Q, hQ, ayS, rP, ?_, ?_⟩
  · intro z
    rw [← hcover, mem_union, mem_union, rP, rP, ayS]
    simp only [Bool.false_eq_true, if_false, if_true, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
    tauto
  · intro z
    change (P (P.symm (T z)) : E × ℝ).2 = _
    rw [P.apply_symm_apply]
    rfl
theorem aaML
    {E : Type*} [Qe E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {B S A : Set E} (d r : Bool → Set E)
    (P : B ≃ₜ (d false ×ˢ I : Set (E × ℝ))) (hP : P.f8)
    (hd : c8 P2 (d false) (r false))
    (hcover : (d true ∪ d false) ∪ A = S)
    (hPc : ∀ i (x : B), (x : E) ∈ d i ↔
      (P x : E × ℝ) ∈ d false ×ˢ {if i then (1 : ℝ) else 0})
    (hPa : ∀ x : B, (x : E) ∈ A ↔ (P x : E × ℝ) ∈ r false ×ˢ I) :
    ∃ Q : Cube ≃ₜ B, Q.f8 ∧
      (∀ z : Cube, (Q z : E) ∈ A ↔ |z.val.1.1| = 1 ∨ |z.val.1.2| = 1) ∧
      (∀ i (z : Cube), (Q z : E) ∈ d i ↔ z.val.2 = if i then 1 else -1) ∧
      (∀ z : Cube, (Q z : E) ∈ S ↔
        (|z.val.1.1| = 1 ∨ |z.val.1.2| = 1) ∨ |z.val.2| = 1) := by
  obtain ⟨Q, hQ, ayS, rP, fq, _⟩ :=
    qU5 d r P hP hd hcover hPc hPa
  exact ⟨Q, hQ, ayS, rP, fq⟩
theorem aaMM
    {E : Type*} [Qe E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {B S A : Set E} (hB : c8 V3 B S)
    (H : m9 8 1 ≃ₜ A) (hH : H.f8) (hAS : A ⊆ S) :
    ∃ (d r : Bool → Set E) (Q : Cube ≃ₜ B), Q.f8 ∧
      (∀ i, c8 P2 (d i) (r i) ∧ d i ⊆ S ∧
        d i ∩ A = r i) ∧
      Disjoint (d true) (d false) ∧ (d true ∪ d false) ∪ A = S ∧
      (∀ z : Cube, (Q z : E) ∈ A ↔ |z.val.1.1| = 1 ∨ |z.val.1.2| = 1) ∧
      (∀ i (z : Cube), (Q z : E) ∈ d i ↔ z.val.2 = if i then 1 else -1) ∧
      (∀ z : Cube, (Q z : E) ∈ S ↔
        (|z.val.1.1| = 1 ∨ |z.val.1.2| = 1) ∨ |z.val.2| = 1) := by
  obtain ⟨d, r, P, hd, hdis, hcover, hP, hPc, hPa⟩ :=
    aaMN hB H hH hAS
  obtain ⟨Q, hQ, ayS, rP, fq⟩ := aaML
    d r P hP (hd false).1 hcover hPc hPa
  exact ⟨d, r, Q, hQ, fun i => ⟨(hd i).1, (hd i).2.1, (hd i).2.2.1⟩,
    hdis, hcover, ayS, rP, fq⟩
end PoincareMT.aY
end
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.qOQ
    {X E ι : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → OpenPartialHomeomorph X V3} {R S : Set X}
    (s : oG e S) (hR : IsCompact R) (he : j3 e R)
    (F : X → E) (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F S) {N : Set E} (hN : N = F '' S) (hNc : IsCompact N)
    (c : E × ℝ → X) (hc : e5 e c (N ×ˢ Icc (-1 : ℝ) 1))
    (hi : InjOn c (N ×ˢ Icc (-1 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) (au7 : ε < 1)
    (lU : MapsTo c (N ×ˢ Icc (-ε) ε) (interior R))
    (hopen : IsOpen (c '' (N ×ˢ Ioo (-ε) ε)))
    (hzero : S = c '' (N ×ˢ ({0} : Set ℝ))) :
    let O := c '' (N ×ˢ Ioo (-ε) ε)
    let Q := R \ O
    ∃ (B : Bool → Set X) (_sB : ∀ i, oG e (B i))
      (W : (N × unitInterval) ≃ₜ closure O),
      IsCompact Q ∧ j3 e Q ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, B i ⊆ closure O) ∧ frontier O = B false ∪ B true ∧
      frontier Q = frontier R ∪ ⋃ i, B i ∧
      closure O ⊆ interior R ∧
      (∀ z, (W z : X) ∈ O ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
      (∀ z, (W z : X) ∈ S ↔ (z.2 : ℝ) = 1/2) ∧ S ⊆ closure O := by
  classical
  let K := c '' (N ×ˢ Icc (-ε) ε)
  let O := c '' (N ×ˢ Ioo (-ε) ε)
  have hci : Topology.IsEmbedding (fun z : (N ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) => c z) := by
    let : CompactSpace (N ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) :=
      isCompact_iff_compactSpace.mp (hNc.prod isCompact_Icc)
    exact hc.continuousOn.domRestrict.isClosedEmbedding
      (fun z w h => Subtype.ext (hi z.property w.property h)) |>.isEmbedding
  obtain ⟨hK,aRw,hKi,j6,qO9,aUt⟩ :=
    s.mCZ he.compatible he.cover F hF hFi hN hNc c hc hci
      (by linarith : -1 < -ε) (by linarith : -ε < ε) au7 hopen
  have hKR : K ⊆ interior R := image_subset_iff.mpr lU
  obtain ⟨hQ,akn,_,_,bd0⟩ := he.ds0 hR aRw hKR
  have aoW : R ∩ (interior K)ᶜ = R \ O := by rw [hKi]; rfl
  rw [aoW] at hQ akn bd0
  let B : Bool → Set X := fun b => c '' (N ×ˢ {if b then ε else -ε})
  let sB (b : Bool) := Classical.choice (j6 b)
  have hclosure : closure O = K := hc.continuousOn.eBr hNc hε au7.le
  have hBsub (b) : B b ⊆ closure O := by
    rw [hclosure]
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨z,⟨hz.1,?_⟩,rfl⟩
    have ht : z.2 = if b then ε else -ε := hz.2
    rw [ht]
    cases b <;> simp only [Bool.false_eq_true,reduceIte] <;> constructor <;> linarith
  have avM : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j hij
    cases i <;> cases j <;> first | contradiction | exact qO9 | exact qO9.symm
  have hOf : frontier O = B false ∪ B true := by
    rw [frontier,hclosure,hopen.interior_eq,←hKi]
    simpa only [hK.isClosed.frontier_eq,B,K] using aUt
  have hQf : frontier (R \ O) = frontier R ∪ ⋃ i, B i := by
    rw [bd0,aUt]
    ext x
    simp only [B,mem_union,mem_iUnion,Bool.exists_bool,ite_true,ite_false,Bool.false_eq_true]
    tauto
  obtain ⟨W,_,hWO,hWS,hSC⟩ := qL3 hNc c hc.continuousOn hi
    hε au7.le hzero
  exact ⟨B,sB,W,hQ,akn,avM,hBsub,hOf,hQf,hclosure.subset.trans hKR,hWO,hWS,hSC⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
open bc0
theorem aaTw
    {E : Type*} (e : (ℝ × ℝ) → E) (he : Function.Injective e)
    {M Q T D Z : Set E} {a b u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hDZ : Disjoint D Z)
    (hMQ : M ∩ Q = e '' bKf a b u v)
    (hMT : M ∩ T = D ∪ Z)
    (hDQ : D ∩ Q = e '' ({(0,b),(a,0)} : Set (ℝ × ℝ)))
    (hZQ : Z ∩ Q = e '' ({(0,v),(u,0)} : Set (ℝ × ℝ))) :
    a < u ∧ b < v ∧
      Disjoint (e '' ({0} ×ˢ Ioo b v)) T ∧
      Disjoint (e '' (Ioo a u ×ˢ {0})) T ∧
      e (0,b) ∈ T ∧ e (a,0) ∈ T ∧ e (0,v) ∈ T ∧ e (u,0) ∈ T := by
  have hpD : e (0,b) ∈ D ∩ Q := hDQ.symm.subset (mem_image_of_mem e (by simp))
  have hqD : e (a,0) ∈ D ∩ Q := hDQ.symm.subset (mem_image_of_mem e (by simp))
  have hpZ : e (0,v) ∈ Z ∩ Q := hZQ.symm.subset (mem_image_of_mem e (by simp))
  have hqZ : e (u,0) ∈ Z ∩ Q := hZQ.symm.subset (mem_image_of_mem e (by simp))
  have hDM : D ⊆ M := fun x hx => (hMT.symm.subset (Or.inl hx)).1
  have hZM : Z ⊆ M := fun x hx => (hMT.symm.subset (Or.inr hx)).1
  have hDT : D ⊆ T := fun x hx => (hMT.symm.subset (Or.inl hx)).2
  have hZT : Z ⊆ T := fun x hx => (hMT.symm.subset (Or.inr hx)).2
  have hau : a < u := by
    have hm := he.mem_set_image.mp (hMQ.subset ⟨hDM hqD.1,hqD.2⟩)
    rcases hm with hm | hm
    · exact (ha.ne' hm.1).elim
    · apply lt_of_le_of_ne hm.1.2
      intro hau
      subst u
      exact disjoint_left.mp hDZ hqD.1 hqZ.1
  have hbv : b < v := by
    have hm := he.mem_set_image.mp (hMQ.subset ⟨hDM hpD.1,hpD.2⟩)
    rcases hm with hm | hm
    · apply lt_of_le_of_ne hm.2.2
      intro hbv
      subst v
      exact disjoint_left.mp hDZ hpD.1 hpZ.1
    · exact (hb.ne' hm.2).elim
  refine ⟨hau,hbv,?_,?_,hDT hpD.1,hDT hqD.1,hZT hpZ.1,hZT hqZ.1⟩
  · apply disjoint_left.mpr
    rintro x ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩ hxT
    have hs0 : s = 0 := hs
    subst s
    have f7N := hMQ.symm.subset (mem_image_of_mem e
      (show (0,t) ∈ bKf a b u v from Or.inl ⟨by simp,ht.1.le,ht.2.le⟩))
    rcases hMT.subset ⟨f7N.1,hxT⟩ with hxD | hxZ
    · have hm := he.mem_set_image.mp (hDQ.subset ⟨hxD,f7N.2⟩)
      rcases hm with hm | hm
      · exact ht.1.ne' (congrArg Prod.snd hm)
      · exact ha.ne' (congrArg Prod.fst (mem_singleton_iff.mp hm)).symm
    · have hm := he.mem_set_image.mp (hZQ.subset ⟨hxZ,f7N.2⟩)
      rcases hm with hm | hm
      · exact ht.2.ne (congrArg Prod.snd hm)
      · exact hu.ne' (congrArg Prod.fst (mem_singleton_iff.mp hm)).symm
  · apply disjoint_left.mpr
    rintro x ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩ hxT
    have ht0 : t = 0 := ht
    subst t
    have f7N := hMQ.symm.subset (mem_image_of_mem e (Or.inr ⟨⟨hs.1.le,hs.2.le⟩,rfl⟩))
    rcases hMT.subset ⟨f7N.1,hxT⟩ with hxD | hxZ
    · have hm := he.mem_set_image.mp (hDQ.subset ⟨hxD,f7N.2⟩)
      rcases hm with hm | hm
      · exact hb.ne' (congrArg Prod.snd hm).symm
      · exact hs.1.ne' (congrArg Prod.fst (mem_singleton_iff.mp hm))
    · have hm := he.mem_set_image.mp (hZQ.subset ⟨hxZ,f7N.2⟩)
      rcases hm with hm | hm
      · exact hv.ne' (congrArg Prod.snd hm).symm
      · exact hs.2.ne (congrArg Prod.fst (mem_singleton_iff.mp hm))
end PoincareMT.aY.aeQ
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem qXP
    {E : Type*} [Qe E] [Qf ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) {a b : Finset E}
    (ha : a ∈ K.faces) (hb : b ∈ K.faces) (ha2 : a.card = 2) (hb2 : b.card = 2)
    {x : E} (hxa : x ∈ convexHull ℝ (a : Set E)) (hxb : x ∈ convexHull ℝ (b : Set E))
    (hxv : x ∉ (a : Set E)) : a = b := by
  by_contra hne
  have kZ : a ∩ b ⊂ a := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,by
    intro he
    have hab : a ⊆ b := he ▸ Finset.inter_subset_right
    exact hne (Finset.eq_of_subset_of_card_le hab (by omega))⟩
  have hlt := Finset.card_lt_card kZ
  have hx : x ∈ convexHull ℝ ((a ∩ b : Finset E) : Set E) := by
    rw [Finset.coe_inter,←K.convexHull_inter_convexHull ha hb]
    exact ⟨hxa,hxb⟩
  have cGU : (a ∩ b).card ≠ 0 := by
    intro h0
    rw [Finset.card_eq_zero.mp h0,Finset.coe_empty,convexHull_empty] at hx
    exact hx
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (show (a ∩ b).card = 1 by omega)
  have hxv' : x = v := by
    simpa only [hv,Finset.coe_singleton,convexHull_singleton,mem_singleton_iff] using hx
  apply hxv
  rw [hxv']
  exact Finset.inter_subset_left (hv.symm ▸ Finset.mem_singleton_self v)
theorem iPX
    {E : Type*} [Qe E] [Qf ℝ E] (e : ℝ →ᴬ[ℝ] E) :
    e '' Icc (0 : ℝ) 1 = convexHull ℝ ({e 0,e 1} : Set E) := by
  rw [convexHull_pair,←segment_eq_Icc (show (0 : ℝ) ≤ 1 by norm_num)]
  have h := image_segment ℝ e.toAffineMap (0 : ℝ) (1 : ℝ)
  exact h
theorem aaTR
    {E : Type*} [Qe E] [Qf ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (e f : ℝ →ᴬ[ℝ] E)
    (he : Function.Injective e) (hf : Function.Injective f)
    (heK : ({e 0,e 1} : Finset E) ∈ K.faces)
    (hfK : ({f 0,f 1} : Finset E) ∈ K.faces)
    {T : Set E} {a b c d : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hd1 : d ≤ 1)
    (ha : e a ∈ T) (hb : e b ∈ T) (hc : f c ∈ T) (hd : f d ∈ T)
    (hab : Disjoint (e '' Ioo a b) T) (hcd : Disjoint (f '' Ioo c d) T)
    (nZ : ((e '' Ioo a b) ∩ (f '' Ioo c d)).Nonempty) :
    ({e 0,e 1} : Finset E) = {f 0,f 1} ∧ e '' Icc a b = f '' Icc c d := by
  obtain ⟨x,⟨t,ht,htx⟩,u,hu,hux⟩ := nZ
  have mMQ : e 0 ≠ e 1 := fun h => zero_ne_one (he h)
  have hf01 : f 0 ≠ f 1 := fun h => zero_ne_one (hf h)
  have biM : t ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt ht.1,ht.2.trans_le hb1⟩
  have gS6 : u ∈ Ioo (0 : ℝ) 1 := ⟨hc0.trans_lt hu.1,hu.2.trans_le hd1⟩
  have hxe : x ∈ convexHull ℝ ({e 0,e 1} : Set E) :=
    (iPX e).subset ⟨t,⟨biM.1.le,biM.2.le⟩,htx⟩
  have hxf : x ∈ convexHull ℝ ({f 0,f 1} : Set E) :=
    (iPX f).subset ⟨u,⟨gS6.1.le,gS6.2.le⟩,hux⟩
  have hxv : x ∉ ({e 0,e 1} : Set E) := by
    rintro (hx | hx)
    · exact biM.1.ne' (he (htx.trans hx))
    · exact biM.2.ne (he (htx.trans (mem_singleton_iff.mp hx)))
  have u6 := qXP K heK hfK
    (by simp [mMQ]) (by simp [hf01])
    (by simpa only [Finset.coe_insert,Finset.coe_singleton] using hxe)
    (by simpa only [Finset.coe_insert,Finset.coe_singleton] using hxf)
    (by simpa only [Finset.coe_insert,Finset.coe_singleton] using hxv)
  refine ⟨u6,aaTL e f he ?_ ha hb hc hd hab hcd ?_⟩
  · simpa only [Finset.coe_insert,Finset.coe_singleton] using congrArg (fun s : Finset E => (s : Set E)) u6
  · exact ⟨x,⟨t,ht,htx⟩,u,hu,hux⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem aaSi
    {X ι : Type*} [Qg X] [T2Space X]
    {e : ι → Qa X V3} {R S : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e S)
    (d : Fin 2 → Set V3) {r : Set V3}
    (hd : ∀ b, c8 P2 (d b) r)
    (oL : d 0 ∪ d 1 = Sphere) (hinter : d 0 ∩ d 1 = r)
    (sW : P.map '' (Rim ×ˢ J) ⊆ S)
    (hcenter : P.map '' (Rim ×ˢ {(0 : ℝ)}) = s.map '' r)
    (hopen : IsOpen ((Subtype.val : S → X) ⁻¹'
      (P.map '' (Rim ×ˢ Ioo (-(1/2 : ℝ)) (1/2)))))
    (k q : Bool → Set V3)
    (hk : ∀ b, c8 P2 (k b) (q b) ∧ k b ⊆ Sphere ∧
      s.map '' q b = P.aw0 b ∧ (s.map '' k b) ∩ P.wR = s.map '' q b)
    (hcover : ((s.map '' k true) ∪ (s.map '' k false)) ∪
      (P.map '' (Rim ×ˢ J)) = S) :
    ∃ side : Bool → Fin 2, side false ≠ side true ∧
      ∀ b, s.map '' k b ⊆ s.map '' d (side b) ∧
        s.map '' d (side b) = (s.map '' k b) ∪
          (P.map '' (Rim ×ˢ (if b then Icc (0 : ℝ) (1/2) else Icc (-(1/2 : ℝ)) 0))) := by
  classical
  obtain ⟨side,hneq,kF,hclosed⟩ := P.aaSj s d hd
    oL hinter sW hcenter hopen
  let D : Fin 2 → Set X := fun i => s.map '' d i
  let ret : Bool → Set X := fun b => s.map '' k b
  have hdS (i : Fin 2) : d i ⊆ Sphere := by
    fin_cases i
    · exact subset_union_left.trans oL.subset
    · exact subset_union_right.trans oL.subset
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have dWw (i : Fin 2) : IsClosed (D i) :=
    ((hd i).isCompact.image_of_continuousOn (s.afd.continuousOn.mono (hdS i))).isClosed
  have e1L : D 0 ∩ D 1 = s.map '' r := by
    rw [←image_inter_on (fun x hx y hy hxy => hsi (hdS 1 hx) (hdS 0 hy) hxy),hinter]
  have mD (a b : Fin 2) (hne : a ≠ b) : D a ∩ D b = s.map '' r := by
    fin_cases a <;> fin_cases b <;> simp_all [inter_comm]
  have bDT (b : Bool) : ret b ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    rw [s.map_eq ⟨x,(hk b).2.1 hx⟩]
    exact (s.parametrization ⟨x,(hk b).2.1 hx⟩).property
  have e1P (b : Bool) : ret b ⊆ D 0 ∪ D 1 := by
    intro x hx
    obtain ⟨z,hz,hzx⟩ := hx
    rcases oL.symm.subset ((hk b).2.1 hz) with h0 | h1
    · exact Or.inl ⟨z,h0,hzx⟩
    · exact Or.inr ⟨z,h1,hzx⟩
  have qXc (b : Bool) : Disjoint (ret b) (s.map '' r) := by
    apply disjoint_left.mpr
    intro x hx hr
    obtain ⟨⟨z,u⟩,⟨hz,hu⟩,hzu⟩ := hcenter.symm.subset hr
    have hu0 : u = 0 := hu
    have biw : x ∈ P.wR := by
      refine ⟨(z,u),⟨sphere_subset_closedBall hz,?_⟩,hzu⟩
      rw [hu0]
      norm_num
    have hcap := (hk b).2.2.1.subset ((hk b).2.2.2.subset ⟨hx,biw⟩)
    obtain ⟨w,hw,hwx⟩ := hcap
    have heq := P.injective (by exact ⟨sphere_subset_closedBall hz,by rw [hu0]; norm_num⟩)
      (by
        refine ⟨sphere_subset_closedBall hw.1,?_⟩
        rw [show w.2 = if b then (1/2 : ℝ) else -(1/2) from hw.2]
        cases b <;> norm_num) (hzu.trans hwx.symm)
    have hh := congrArg Prod.snd heq
    dsimp at hh
    rw [hu0,show w.2 = if b then (1/2 : ℝ) else -(1/2) from hw.2] at hh
    cases b <;> norm_num at hh
  have mMm (b : Bool) : ret b ⊆ D (side b) := by
    have hconn : IsPreconnected (ret b) :=
      (hk b).1.isConnected.isPreconnected.image s.map
        (s.afd.continuousOn.mono (hk b).2.1)
    have aso : ret b ∩ (D 0 ∩ D 1) = ∅ := by
      rw [e1L]
      exact disjoint_iff_inter_eq_empty.mp (qXc b)
    have hex : ∃ v : Fin 2, ret b ⊆ D v := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn (D 0) (D 1)
        (dWw 0) (dWw 1) (e1P b) aso with h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    obtain ⟨v,hv⟩ := hex
    by_cases heq : v = side b
    · exact heq ▸ hv
    have hone : (1 : V2) ∈ Rim := by simp
    let z : V2 × ℝ := (1,if b then 1/2 else -(1/2))
    have bCD : P.map z ∈ P.aw0 b := ⟨z,⟨hone,rfl⟩,rfl⟩
    have aaSk : P.map z ∈ ret b := image_mono (hk b).1.1
      ((hk b).2.2.1.symm.subset bCD)
    have c4X : P.map z ∈ D (side b) \ (s.map '' r) := by
      apply kF b
      refine ⟨z,⟨hone,?_⟩,rfl⟩
      cases b <;> norm_num [z]
    exact False.elim (c4X.2 ((mD v (side b) heq).subset ⟨hv aaSk,c4X.1⟩))
  refine ⟨side,hneq,fun b => ⟨mMm b,?_⟩⟩
  have aaSl : side b ≠ side (!b) := by
    cases b
    · exact hneq
    · exact hneq.symm
  have asK : (ret b ∪ ret (!b)) ∪ (P.map '' (Rim ×ˢ J)) = S := by
    cases b
    · simpa only [Bool.not_false,union_comm (ret false) (ret true)] using hcover
    · exact hcover
  apply Subset.antisymm
  · intro x hx
    have hxS : x ∈ S := by
      obtain ⟨z,hz,rfl⟩ := hx
      rw [s.map_eq ⟨z,hdS _ hz⟩]
      exact (s.parametrization ⟨z,hdS _ hz⟩).property
    rcases asK.symm.subset hxS with (hb | ho) | mMa
    · exact Or.inl hb
    · exact False.elim (disjoint_left.mp (qXc (!b)) ho
        ((mD (side b) (side (!b)) aaSl).subset ⟨hx,mMm (!b) ho⟩))
    · exact Or.inr ((hclosed b).subset ⟨mMa,hx⟩)
  · rintro x (hx | hx)
    · exact mMm b hx
    · exact ((hclosed b).symm.subset hx).2
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
theorem abY8
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    {phi : C(H, H)}
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hN : Qb (wQ phi a b)) (he : j3 e (wQ phi a b))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    (hAB : Disjoint (v7 phi (a : C)) (v7 phi (b : C)))
    (a8r : arQ e (wQ phi a b) (frontier (wQ phi a b)))
    {j : V2 → X} (hj : e5 e j D)
    (hi : Topology.IsEmbedding (fun z : D => j z)) (hjN : MapsTo j D (wQ phi a b))
    (kZ : ∀ z : D, j z ∈ frontier (wQ phi a b) ↔ (z : V2) ∈ Q)
    (kO : ∀ z : D, j z ∉ frontier R)
    (rim : C(Q, frontier (wQ phi a b)))
    (lW : ∀ z : Q, (rim z : X) = j z)
    (bNk : ∀ z : Q, j z ∈ v7 phi (a : C))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1) :
    ∃ (psi : C(H, H)) (A : Set X), Qb A ∧ A ⊆ interior R ∧
      (∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ interior A →
        psi x = phi x) ∧
      aa8 e d (acD (Fin 1) (Fin 2) L psi) ∧
      Nonempty (phi.HomotopyRel psi B) ∧ Nonempty ((ContinuousMap.id H).HomotopyRel psi B) ∧
      Qb (wQ psi a b) ∧ j3 e (wQ psi a b) ∧
      frontier (wQ psi a b) = (wQ psi a b ∩ frontier R) ∪
        (v7 psi (a : C) ∪ v7 psi (b : C)) ∧
      v7 psi (b : C) = v7 phi (b : C) ∧
      psi ⁻¹' B = phi ⁻¹' B ∧
      ∃ aLy : arQ e (wQ psi a b) (frontier (wQ psi a b)),
        aLy.complexity < a8r.complexity := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  obtain ⟨P, psi, A, hPB, j8, hcomp, hA, _, _, hAR, aad, hF, hF0, nT,
    hGa, hGb, abC, fq, hopen, kH⟩ :=
    abYT hd jw F0 ha hab hb hN he cW hj hi hjN
      kZ (fun z hz => bNk ⟨z, hz⟩) kO
  obtain ⟨aLy, aRe⟩ := rpl hN he P hopen rim lW anv a8r
  obtain ⟨_, _, bUH, _, _, _⟩ := P.a9y hN hopen
  have bjJ : frontier (wQ psi a b) = (wQ psi a b ∩ frontier R) ∪
      (v7 psi (a : C) ∪ v7 psi (b : C)) := by
    rw [abC, bUH, cW, hGa, hGb]
    ext x
    have hR : x ∈ frontier R → x ∉ P.acw := by
      intro hx
      rintro ⟨z, hz, rfl⟩
      exact hPB ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩ hx
    have hB : x ∈ v7 phi (b : C) → x ∉ P.acw := by
      intro hx
      rintro ⟨z, hz, rfl⟩
      have aP5 : z ∈ D ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      exact disjoint_left.mp hAB
        (kH z aP5 (cW.symm.subset (Or.inr (Or.inr hx)))) hx
    change (((x ∈ wQ phi a b ∧ x ∈ frontier R) ∨
        (x ∈ v7 phi (a : C) ∨ x ∈ v7 phi (b : C))) ∧ x ∉ P.acw) ∨
        x ∈ P.agy ↔
      ((x ∈ wQ phi a b ∧ x ∉ P.acw) ∧ x ∈ frontier R) ∨
        (((x ∈ v7 phi (a : C) ∧ x ∉ P.acw) ∨ x ∈ P.agy) ∨
          x ∈ v7 phi (b : C))
    tauto
  refine ⟨psi, A, hA, hAR, nT, aad, hF, hF0, abC.symm ▸ hcomp, abC.symm ▸ j8,
    bjJ, hGb, fq, ?_⟩
  rw [abC]
  exact ⟨aLy, aRe⟩
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
theorem abY7
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    {phi : C(H, H)}
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hN : Qb (wQ phi a b)) (he : j3 e (wQ phi a b))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (b : C) ∪ v7 phi (a : C)))
    (hAB : Disjoint (v7 phi (b : C)) (v7 phi (a : C)))
    (a8r : arQ e (wQ phi a b) (frontier (wQ phi a b)))
    {j : V2 → X} (hj : e5 e j D)
    (hi : Topology.IsEmbedding (fun z : D => j z)) (hjN : MapsTo j D (wQ phi a b))
    (kZ : ∀ z : D, j z ∈ frontier (wQ phi a b) ↔ (z : V2) ∈ Q)
    (kO : ∀ z : D, j z ∉ frontier R)
    (rim : C(Q, frontier (wQ phi a b)))
    (lW : ∀ z : Q, (rim z : X) = j z)
    (bNk : ∀ z : Q, j z ∈ v7 phi (b : C))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1) :
    ∃ (psi : C(H, H)) (A : Set X), Qb A ∧ A ⊆ interior R ∧
      (∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ interior A →
        psi x = phi x) ∧
      aa8 e d (acD (Fin 1) (Fin 2) L psi) ∧
      Nonempty (phi.HomotopyRel psi B) ∧ Nonempty ((ContinuousMap.id H).HomotopyRel psi B) ∧
      Qb (wQ psi a b) ∧ j3 e (wQ psi a b) ∧
      frontier (wQ psi a b) = (wQ psi a b ∩ frontier R) ∪
        (v7 psi (b : C) ∪ v7 psi (a : C)) ∧
      v7 psi (a : C) = v7 phi (a : C) ∧
      psi ⁻¹' B = phi ⁻¹' B ∧
      ∃ aLy : arQ e (wQ psi a b) (frontier (wQ psi a b)),
        aLy.complexity < a8r.complexity := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  obtain ⟨P, psi, A, hPB, j8, hcomp, hA, _, _, hAR, aad, hF, hF0, nT,
    hGa, hGb, abC, fq, hopen, kH⟩ :=
    abY1 hd jw F0 ha hab hb hN he (by simpa only [union_comm] using cW) hj hi hjN
      kZ (fun z hz => bNk ⟨z, hz⟩) kO
  obtain ⟨aLy, aRe⟩ := rpl hN he P hopen rim lW anv a8r
  obtain ⟨_, _, bUH, _, _, _⟩ := P.a9y hN hopen
  have bjJ : frontier (wQ psi a b) = (wQ psi a b ∩ frontier R) ∪
      (v7 psi (b : C) ∪ v7 psi (a : C)) := by
    rw [abC, bUH, cW, hGa, hGb]
    ext x
    have hR : x ∈ frontier R → x ∉ P.acw := by
      intro hx
      rintro ⟨z, hz, rfl⟩
      exact hPB ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩ hx
    have hB : x ∈ v7 phi (a : C) → x ∉ P.acw := by
      intro hx
      rintro ⟨z, hz, rfl⟩
      have aP5 : z ∈ D ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      exact disjoint_left.mp hAB
        (kH z aP5 (cW.symm.subset (Or.inr (Or.inr hx)))) hx
    change (((x ∈ wQ phi a b ∧ x ∈ frontier R) ∨
        (x ∈ v7 phi (b : C) ∨ x ∈ v7 phi (a : C))) ∧ x ∉ P.acw) ∨
        x ∈ P.agy ↔
      ((x ∈ wQ phi a b ∧ x ∉ P.acw) ∧ x ∈ frontier R) ∨
        (((x ∈ v7 phi (b : C) ∧ x ∉ P.acw) ∨ x ∈ P.agy) ∨
          x ∈ v7 phi (a : C))
    tauto
  refine ⟨psi, A, hA, hAR, nT, aad, hF, hF0, abC.symm ▸ hcomp, abC.symm ▸ j8,
    bjJ, hGb, fq, ?_⟩
  rw [abC]
  exact ⟨aLy, aRe⟩
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.cpf
open aef
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem rBf
    {E : Type*} [Qe E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {c : P2 → E} (hc : fF c source) (hci : InjOn c source)
    {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    ∃ p : I ≃ₜ (c '' arm u), p.f8 ∧ ∀ t : I, (p t : E) = c ((t : ℝ), u) := by
  obtain ⟨hArm, p, hp, anH⟩ := cVw u
  have rBg : arm u ⊆ source := fun x hx ↦ ⟨hx.1, (hx.2 : x.2 = u) ▸ hu⟩
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hArm
  have acv5 : fF c (arm u) := by
    rw [← hKs]
    exact hc.restrict K hK (hKs.subset.trans rBg)
  obtain ⟨H, hH, anh⟩ := acv5.akI (hci.mono rBg)
  refine ⟨p.trans H, hp.trans hH, ?_⟩
  intro t
  simp only [Homeomorph.trans_apply, anh, anH]
theorem acv0
    {E F : Type*} [Qe E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qe F] [Qf ℝ F] [FiniteDimensional ℝ F]
    {c₀ : P2 → E} {c₁ : P2 → F}
    (hc₀ : fF c₀ source) (hi₀ : InjOn c₀ source)
    (hc₁ : fF c₁ source) (hi₁ : InjOn c₁ source)
    {D U : Set E} {B V : Set F}
    (hD : c8 P2 D (U ∪ c₀ '' arm 0))
    (hB : c8 P2 B (V ∪ c₁ '' arm 1))
    (hU : c8 ℝ U {c₀ (0, 0), c₀ (1, 0)})
    (hV : c8 ℝ V {c₁ (0, 1), c₁ (1, 1)})
    (hUW : U ∩ (c₀ '' arm 0) = {c₀ (0, 0), c₀ (1, 0)})
    (hVZ : V ∩ (c₁ '' arm 1) = {c₁ (0, 1), c₁ (1, 1)}) :
    ∃ H : D ≃ₜ B, H.f8 ∧
      (∀ t : I, ∀ hx : c₀ ((t : ℝ), 0) ∈ D,
        (H ⟨c₀ ((t : ℝ), 0), hx⟩ : F) = c₁ ((t : ℝ), 1)) ∧
      (∀ x : D, (x : E) ∈ U ↔ (H x : F) ∈ V) ∧
      ∀ x : D, (x : E) ∈ c₀ '' arm 0 ↔ (H x : F) ∈ c₁ '' arm 1 := by
  obtain ⟨p₀, hp₀, acv6⟩ := rBf hc₀ hi₀ (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)
  obtain ⟨p₁, hp₁, acv7⟩ := rBf hc₁ hi₁ (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
  let r := p₀.symm.trans p₁
  have hr : r.f8 := hp₀.symm.trans hp₁
  have aDn (t : I) (ht : c₀ ((t : ℝ), 0) ∈ c₀ '' arm 0) :
      (r ⟨c₀ ((t : ℝ), 0), ht⟩ : F) = c₁ ((t : ℝ), 1) := by
    have hpoint : (⟨c₀ ((t : ℝ), 0), ht⟩ : c₀ '' arm 0) = p₀ t :=
      Subtype.ext (acv6 t).symm
    rw [hpoint]
    simpa only [r, Homeomorph.trans_apply, p₀.symm_apply_apply] using acv7 t
  have hcenter : c8 ℝ (c₀ '' arm 0) {c₀ (0, 0), c₀ (1, 0)} := by
    have h := (cVw 0).1.aqT hc₀
      (fun x hx ↦ bNo false (cVX false hx)) hi₀
    simpa only [image_pair] using h
  obtain ⟨H, hH, hHr, hHU, hHW⟩ := kfa
    hD hB hU hcenter hV hUW hVZ r hr (aDn 0 _) (aDn 1 _)
  refine ⟨H, hH, ?_, hHU, hHW⟩
  intro t ht
  have hx : c₀ ((t : ℝ), 0) ∈ c₀ '' arm 0 :=
    ⟨((t : ℝ), 0), ⟨t.property, rfl⟩, rfl⟩
  exact (hHr ⟨_, hx⟩).trans (aDn t hx)
end PoincareMT.aY.dO.Annuli.cpf
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
local notation "L0" => afI (Fin 1)
local notation "T" => (Fin 1 → ℝ) ⧸ Submodule.toAddSubgroup (afI (Fin 1))
local notation "X" => lY (Fin 2) (Fin 1) L0
local notation "R" => p7 (Fin 2) (Fin 1) L0
local notation "H" => abh (Fin 2) (Fin 1) L0
local notation "B" => agD (Fin 2) (Fin 1) L0
private instance : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
open Classical in
theorem achZ
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hI : alo e R) (hd : aex (Fin 2) (Fin 1) L0 d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 2) (Fin 1) L0 phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (j : V2 → X) (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z)) (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, j z = dKc L0 z)
    {U : Set X} (hU : IsOpen U) (hDU : j '' D ⊆ U) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ ∃ P : uY e R j,
      MapsTo P.map (D ×ˢ I) U ∧
      (∀ z ∈ Q, ∀ t ∈ I, P.map (z, t) = aFE (z, a * t)) ∧
      (∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-v) v))) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-v) v)))) ∧
      j3 e P.vY ∧ Qb P.vY ∧
      Nonempty (oG e (frontier P.vY)) ∧
      interior P.vY = interior R \ P.wR ∧
      frontier P.vY = (frontier R \ P.acw) ∪ P.agy ∧
      P.wR ∩ P.vY = P.agy ∧
      P.wR ∪ P.vY = R ∧
      (interior P.vY).Nonempty ∧
      ∃ (s : Finset P.vY) (L : SimplicialComplex ℝ (s → ℝ × V3))
        (HB : L.space ≃ₜ frontier P.vY) (c : (s → ℝ × V3) × ℝ → X),
        L.faces.Finite ∧ e5 e c (L.space ×ˢ J) ∧
        Topology.IsEmbedding (fun z : (L.space ×ˢ J : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
        MapsTo c (L.space ×ˢ J) P.vY ∧
        (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
        (∀ z : (L.space ×ˢ J : Set ((s → ℝ × V3) × ℝ)),
          c z ∈ frontier P.vY ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
          (∀ ε : ℝ, 0 < ε → ε ≤ δ →
            IsOpen ((Subtype.val : P.vY → X) ⁻¹' (c '' (L.space ×ˢ Ico 0 ε)))) ∧
          Nonempty (oG e (c '' (L.space ×ˢ {δ / 2}))) ∧
          c '' (L.space ×ˢ {δ / 2}) ⊆ interior P.vY ∧
          ∃ Db : Set X, Db ⊆ R ∧
            Nonempty (adW e Db (c '' (L.space ×ˢ {δ / 2}))) ∧
            Db = P.vY \ (c '' (L.space ×ˢ Ico 0 (δ / 2))) ∧
            Nonempty (adW e (P.vY \ (c '' (L.space ×ˢ Ico 0 (δ / 2))))
              (c '' (L.space ×ˢ {δ / 2}))) ∧
            Nonempty (adW e P.vY (frontier P.vY)) := by
  classical
  let : T2Space T := a4X.isEmbedding.t2Space
  obtain ⟨a, ha, a8q, P, hPU, hmark, hopen, heK, hK, iXC,
    hint, cW, adq, hcover, hne, s, L, HB, c, hL, hc, hi, lU,
    hbase, e1I, δ, hδ, aqC, erD, oW, cxk, Db, ejI,
    hDb, heq, ⟨b⟩⟩ :=
    acGs hI hd phi jw F j hj hemb hDR kZ lW hU hDU
  have j8 := b.rn6 heK L hL HB c hc hi lU hbase e1I
    (half_pos hδ) (by linarith : δ / 2 ≤ 1)
  exact ⟨a, ha, a8q, P, hPU, hmark, hopen, heK, hK, iXC,
    hint, cW, adq, hcover, hne, s, L, HB, c, hL, hc, hi, lU,
    hbase, e1I, δ, hδ, aqC, erD, oW, cxk, Db, ejI,
    hDb, heq, ⟨b⟩, j8⟩
end PoincareMT.aY
end
