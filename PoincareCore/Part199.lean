/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Homotopy.Contractible
import PoincareCore.Part188
import PoincareCore.Part189
import PoincareCore.Part191
import PoincareCore.Part195
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => ContMDiffOn
local notation:max "Qi" => IsManifold
local notation:max "Qj" => IsCompact
local notation:max "Qk" => NormedSpace
local notation:max "Ql" => Continuous
local notation:max "Qm" => ContDiffOn
local notation:max "Qn" => AffineBasis
local notation:max "Qo" => ContMDiff
local notation:max "Qp" => HasCompactSupport
local notation:max "Qq" => ConnectedSpace
local notation:max "Qr" => HasDerivAt
local notation:max "Qs" => ContDiff
local notation:max "Qt" => MeasurableSpace
local notation:max "Qu" => Diffeomorph
local notation:max "Qv" => HasDerivWithinAt
local notation:max "Qw" => ContDiffAt
local notation:max "Qx" => PartialDiffeomorph
local notation:max "Qy" => PreconnectedSpace
local notation:max "Qz" => TendstoUniformlyOn
local notation:max "Ja" => BorelSpace
local notation:max "Jb" => ContMDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped PoincareMT.dFs
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
open aaI
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {S : aew.{u}} {J : Set ℝ}
private noncomputable def eVF (G : ab9 S J)
    (t : ℝ) (k : ℕ) :=
  ac3 ((S.flow (G.subsequence k)).metric
    ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k)))
    (S.scale (G.subsequence k)) (S.aez (G.subsequence k))
private noncomputable def fnU (G : ab9 S J)
    (t : ℝ) (k : ℕ) : aO (eVF G t k) :=
  asA ((S.flow (G.subsequence k)).metric
    ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k)))
    ((S.flow (G.subsequence k)).connection
      ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k)))
    (S.scale (G.subsequence k)) (S.aez (G.subsequence k))
private noncomputable def chW (G : ab9 S J)
    (q : G.limit.carrier.carrier) (t : ℝ) (k : ℕ)
    (htk : t ∈ Icc (-G.exhaustion.time k) 0) :=
  (G.embedding k).forward t htk ∘ (extChartAt (𝓡 3) q).symm
private theorem pPR
    (G : ab9 S J) (q : G.limit.carrier.carrier)
    {t : ℝ} {K : Set (Qa ℝ (Fin 3))} (hK : Qj K)
    (hKc : K ⊆ (extChartAt (𝓡 3) q).target)
    (sigma : ℕ → ℕ) (oO : Tendsto sigma atTop atTop)
    (htime : ∀ i, t ∈ Icc (-G.exhaustion.time (sigma i)) 0) :
    ∀ᶠ i in atTop, ∃ V : Set (Qa ℝ (Fin 3)),
      IsOpen V ∧ K ⊆ V ∧
      Qh (𝓡 3) (𝓡 3) ∞ (chW G q t (sigma i) (htime i)) V ∧
      ∀ y ∈ V, (mfderiv (𝓡 3) (𝓡 3)
        (chW G q t (sigma i) (htime i)) y).IsInvertible := by
  obtain ⟨j, hj⟩ := dFt G
    (hK.image_of_continuousOn ((continuousOn_extChartAt_symm q).mono hKc))
  filter_upwards [oO.eventually (eventually_ge_atTop j)] with i hi
  let V := (extChartAt (𝓡 3) q).target ∩
    (extChartAt (𝓡 3) q).symm ⁻¹' G.exhaustion.space (sigma i)
  have hV : IsOpen V := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) (G.exhaustion.ak0 (sigma i))
  refine ⟨V, hV, fun y hy => ⟨hKc hy,
    G.exhaustion.avu hi (hj (mem_image_of_mem _ hy))⟩, ?_, ?_⟩
  · exact ((G.embedding (sigma i)).aa6 t (htime i)).comp
      ((contMDiffOn_extChartAt_symm (n := ∞) q).mono inter_subset_left)
      (fun _ hy => hy.2)
  · intro y hy
    have hf := ((G.embedding (sigma i)).aa6 t (htime i)).contMDiffAt
      ((G.exhaustion.ak0 (sigma i)).mem_nhds hy.2)
    have hc := (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hy.1)
    have hbij := pPJ (G.embedding (sigma i))
      (G.exhaustion.ak0 (sigma i)) t (htime i) hy.2
    have hfi : (mfderiv (𝓡 3) (𝓡 3) ((G.embedding (sigma i)).forward t (htime i))
        ((extChartAt (𝓡 3) q).symm y)).IsInvertible := by
      let : T2Space (Qd (𝓡 3) ((extChartAt (𝓡 3) q).symm y)) := by
        unfold TangentSpace
        infer_instance
      let : T2Space (Qd (𝓡 3)
          ((G.embedding (sigma i)).forward t (htime i) ((extChartAt (𝓡 3) q).symm y))) := by
        unfold TangentSpace
        infer_instance
      let : FiniteDimensional ℝ
          (Qd (𝓡 3) ((extChartAt (𝓡 3) q).symm y)) := by
        unfold TangentSpace
        infer_instance
      let A := mfderiv (𝓡 3) (𝓡 3) ((G.embedding (sigma i)).forward t (htime i))
        ((extChartAt (𝓡 3) q).symm y)
      let e := LinearEquiv.ofBijective A.toLinearMap hbij
      exact ⟨e.toContinuousLinearEquiv, rfl⟩
    rw [chW, mfderiv_comp y (hf.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))]
    exact hfi.comp (Poincare.Manifold.VectorField.b4g hy.1)
private noncomputable def jVQ
    {M : Type u} [Qb M]
    [Qf (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M] [T2Space M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (phi : Qa ℝ (Fin 3) → M) (y : Qa ℝ (Fin 3)) :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ := by
  let : Qe (Qd (𝓡 3) (phi y)) := by
    unfold TangentSpace
    infer_instance
  let : Qk ℝ (Qd (𝓡 3) (phi y)) := by
    unfold TangentSpace
    infer_instance
  let : T2Space (Qd (𝓡 3) (phi y)) := by
    unfold TangentSpace
    infer_instance
  let : FiniteDimensional ℝ (Qd (𝓡 3) (phi y)) := by
    unfold TangentSpace
    infer_instance
  exact ContinuousLinearMap.bilinearComp
    (E := Qd (𝓡 3) (phi y)) (F := Qd (𝓡 3) (phi y)) (G := ℝ)
    (E' := Qa ℝ (Fin 3)) (F' := Qa ℝ (Fin 3))
    (M13.a9V D (phi y)).toContinuousBilinearMap
    (mfderiv (𝓡 3) (𝓡 3) phi y) (mfderiv (𝓡 3) (𝓡 3) phi y)
private theorem pPS
    (G : ab9 S J) (q : G.limit.carrier.carrier) (t : ℝ)
    {y : Qa ℝ (Fin 3)} (hy : y ∈ (extChartAt (𝓡 3) q).target)
    (v : Qa ℝ (Fin 3)) (hv : v ≠ 0) :
    0 < (G.limit.flow.metric t).c7 (extChartAt (𝓡 3) q).symm y v v := by
  apply (G.limit.flow.metric t).pos
  intro hz
  apply hv
  apply (Poincare.Manifold.VectorField.b4g hy).injective
  rw [map_zero]
  convert! hz using 1
private theorem xTv
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J)
    (q : G.limit.carrier.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qj K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target)
    (sigma : ℕ → ℕ) (oO : Tendsto sigma atTop atTop)
    (htime : ∀ i, t ∈ Icc (-G.exhaustion.time (sigma i)) 0)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ i in atTop, ∀ y ∈ K, ∀ v : Qa ℝ (Fin 3),
      |jVQ (fnU G t (sigma i))
          (chW G q t (sigma i) (htime i)) y v v -
        jVQ (G.limit.flow.connection t) (extChartAt (𝓡 3) q).symm y v v| ≤
          epsilon * (G.limit.flow.metric t).c7
            (extChartAt (𝓡 3) q).symm y v v := by
  have hconv : Qz
      (fun i => jVQ (fnU G t (sigma i))
        (chW G q t (sigma i) (htime i)))
      (jVQ (G.limit.flow.connection t) (extChartAt (𝓡 3) q).symm) atTop K := by
    apply Poincare.Analysis.Calculus.jVM
    intro a b
    exact xSI
      (fun i => eVF G t (sigma i))
      (fun i => fnU G t (sigma i))
      (fun i => chW G q t (sigma i) (htime i))
      (G.limit.flow.metric t) (G.limit.flow.connection t) (extChartAt (𝓡 3) q).symm
      hK (isOpen_extChartAt_target q) hKc (contMDiffOn_extChartAt_symm q)
      (fun _ hy => Poincare.Manifold.VectorField.b4g hy)
      (pPR G q hK hKc sigma oO htime)
      (fun r _ a b => l3b
        G ht q hK hKc sigma oO htime r a b)
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)
  exact pPT hK
    (((G.limit.flow.metric t).apf q).continuousOn.mono hKc)
    (fun y hy v hv => pPS G q t (hKc hy) v hv) hconv hepsilon
private theorem xTw
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J)
    (q : G.limit.carrier.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qj K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target)
    (sigma : ℕ → ℕ) (oO : Tendsto sigma atTop atTop)
    (htime : ∀ i, t ∈ Icc (-G.exhaustion.time (sigma i)) 0) :
    Qz
      (fun i y => (fnU G t (sigma i)).aF
        (chW G q t (sigma i) (htime i) y))
      (fun y => (G.limit.flow.connection t).aF
        ((extChartAt (𝓡 3) q).symm y)) atTop K := by
  let B := fun i => (eVF G t (sigma i)).c7
    (chW G q t (sigma i) (htime i))
  let C := (G.limit.flow.metric t).c7 (extChartAt (𝓡 3) q).symm
  have hdom := pPR G q hK hKc sigma oO htime
  have hB : ∀ᶠ i in atTop, ∀ y ∈ K, Qw ℝ ∞ (B i) y := by
    filter_upwards [hdom] with i hi y hy
    obtain ⟨V, hV, hKV, hs, _⟩ := hi
    exact (eVF G t (sigma i)).aii
      (hs.contMDiffAt (hV.mem_nhds (hKV hy)))
  have hC (y : Qa ℝ (Fin 3)) (hy : y ∈ K) : Qw ℝ ∞ C y :=
    (G.limit.flow.metric t).aii
      ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds (hKc hy)))
  have htwo : Qz (fun i => aax (B i)) (aax C) atTop K :=
    pPw fun r _ =>
      pPv hB hC fun a b =>
        l3b G ht q hK hKc sigma oO htime r a b
  have hcont : Qg (aax C) K := by
    intro y hy
    have fO := (hC y hy).fderiv_right (m := ∞) (by simp)
    have kJ := fO.fderiv_right (m := ∞) (by simp)
    exact ((hC y hy).continuousAt.prodMk
      (fO.continuousAt.prodMk kJ.continuousAt)).continuousWithinAt
  have hscalar : Qz
      (fun i y => fnS (aax (B i) y))
      (fun y => fnS (aax C y)) atTop K := by
    apply pPx
      (g := fnS) (hK.image_of_continuousOn hcont) ?_ htwo
    rintro jet ⟨y, hy, rfl⟩
    exact (xTx
      ((G.limit.flow.metric t).aDh q (hKc hy))).continuousAt
  have hlim := hscalar.congr_right
    (g := fun y => (G.limit.flow.connection t).aF ((extChartAt (𝓡 3) q).symm y))
    (fun y hy => pPu (G.limit.flow.connection t)
      (isOpen_extChartAt_target q) (contMDiffOn_extChartAt_symm q)
      (fun _ hz => Poincare.Manifold.VectorField.b4g hz)
      (hKc hy))
  apply hlim.congr
  filter_upwards [hdom] with i hi y hy
  obtain ⟨V, hV, hKV, hs, hinv⟩ := hi
  exact pPu (fnU G t (sigma i))
    hV hs hinv (hKV hy)
private theorem xTz
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J)
    (q : G.limit.carrier.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qj K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target)
    (sigma : ℕ → ℕ) (oO : Tendsto sigma atTop atTop)
    (htime : ∀ i, t ∈ Icc (-G.exhaustion.time (sigma i)) 0)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ i in atTop, ∀ y ∈ K, ∀ v : Qa ℝ (Fin 3),
      |(eVF G t (sigma i)).c7
          (chW G q t (sigma i) (htime i)) y v v -
        (G.limit.flow.metric t).c7 (extChartAt (𝓡 3) q).symm y v v| ≤
          epsilon * (G.limit.flow.metric t).c7
            (extChartAt (𝓡 3) q).symm y v v := by
  have hconv : Qz
      (fun i => (eVF G t (sigma i)).c7
        (chW G q t (sigma i) (htime i)))
      ((G.limit.flow.metric t).c7 (extChartAt (𝓡 3) q).symm) atTop K := by
    apply Poincare.Analysis.Calculus.jVM
    intro a b
    have h := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (𝕜 := ℝ) (F := ℝ) (0 : Fin 0 → Qa ℝ (Fin 3))).comp_tendstoUniformlyOn
        (l3b G ht q hK hKc sigma oO htime 0 a b)
    simpa only [eVF, chW, Function.comp_def,
      iteratedFDeriv_zero_apply] using h
  exact pPT hK
    (((G.limit.flow.metric t).apf q).continuousOn.mono hKc)
    (fun y hy v hv => pPS G q t (hKc hy) v hv) hconv hepsilon
private theorem l3h
    (G : ab9 S J) (q : G.limit.carrier.carrier)
    {x : G.limit.carrier.carrier} (hx : x ∈ (extChartAt (𝓡 3) q).source)
    (v : Qd (𝓡 3) x) :
    mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm (extChartAt (𝓡 3) q x)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q) x v) = v := by
  have h := congrArg (fun B => B v)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
    ContinuousLinearMap.comp_apply] at h
  exact h
private theorem pPU
    (G : ab9 S J) (q : G.limit.carrier.carrier)
    {t : ℝ} (k : ℕ) (htk : t ∈ Icc (-G.exhaustion.time k) 0)
    {x : G.limit.carrier.carrier} (hx : x ∈ (extChartAt (𝓡 3) q).source)
    (hxk : x ∈ G.exhaustion.space k) (v : Qd (𝓡 3) x) :
    mfderiv (𝓡 3) (𝓡 3) (chW G q t k htk) (extChartAt (𝓡 3) q x)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q) x v) =
        mfderiv (𝓡 3) (𝓡 3) ((G.embedding k).forward t htk) x v := by
  let c := extChartAt (𝓡 3) q
  have hxk' : c.symm (c x) ∈ G.exhaustion.space k := (c.left_inv hx).symm ▸ hxk
  have hf := ((G.embedding k).aa6 t htk).contMDiffAt
    ((G.exhaustion.ak0 k).mem_nhds hxk')
  have hc := (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds (c.map_source hx))
  rw [chW, mfderiv_comp _ (hf.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))]
  change mfderiv (𝓡 3) (𝓡 3) ((G.embedding k).forward t htk) (c.symm (c x))
    (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) (mfderiv (𝓡 3) (𝓡 3) c x v)) = _
  erw [l3h G q hx v, c.left_inv hx]
private theorem pPV
    (G : ab9 S J) (q : G.limit.carrier.carrier) (t : ℝ)
    {x : G.limit.carrier.carrier} (hx : x ∈ (extChartAt (𝓡 3) q).source)
    (v : Qd (𝓡 3) x) :
    (G.limit.flow.metric t).c7 (extChartAt (𝓡 3) q).symm
      (extChartAt (𝓡 3) q x)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q) x v)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q) x v) =
        (G.limit.flow.metric t).inner x v v := by
  change (G.limit.flow.metric t).inner ((extChartAt (𝓡 3) q).symm
    (extChartAt (𝓡 3) q x)) _ _ = _
  erw [l3h G q hx v, (extChartAt (𝓡 3) q).left_inv hx]
private theorem l3i
    (G : ab9 S J) {K : Set G.limit.carrier.carrier}
    (hK : Qj K) {P : ℕ → G.limit.carrier.carrier → Prop}
    (lC : ∀ q : G.limit.carrier.carrier,
      ∀ D : Set (Qa ℝ (Fin 3)), Qj D →
        D ⊆ (extChartAt (𝓡 3) q).target →
        ∀ᶠ i in atTop, ∀ x, x ∈ (extChartAt (𝓡 3) q).source →
          extChartAt (𝓡 3) q x ∈ D → P i x) :
    ∀ᶠ i in atTop, ∀ x ∈ K, P i x := by
  apply hK.induction_on (p := fun A => ∀ᶠ i in atTop, ∀ x ∈ A, P i x)
  · exact Eventually.of_forall (by simp)
  · intro A B hAB hB
    exact hB.mono fun i hi x hx => hi x (hAB hx)
  · intro A B hA hB
    filter_upwards [hA, hB] with i hiA hiB x hx
    exact hx.elim (hiA x) (hiB x)
  · intro q _
    let c := extChartAt (𝓡 3) q
    obtain ⟨r, hr, hrc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds (mem_extChartAt_target q))
    let V := c.source ∩ c ⁻¹' Metric.ball (c q) r
    have hV : V ∈ 𝓝 q := inter_mem (extChartAt_source_mem_nhds q)
      ((continuousAt_extChartAt q).preimage_mem_nhds (Metric.ball_mem_nhds (c q) hr))
    refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, ?_⟩
    filter_upwards [lC q (Metric.closedBall (c q) r)
      (isCompact_closedBall (c q) r) hrc] with i hi x hx
    exact hi x hx.1 (Metric.ball_subset_closedBall hx.2)
private theorem iyC (k0 : ℕ) :
    Tendsto (fun i : ℕ => k0 + i) atTop atTop :=
  tendsto_atTop.mpr fun N => (eventually_ge_atTop N).mono fun _ hi => by omega
private theorem l3j
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J)
    {K : Set G.limit.carrier.carrier} (hK : Qj K)
    {P : ∀ k, t ∈ Icc (-G.exhaustion.time k) 0 → G.limit.carrier.carrier → Prop}
    (hshift : ∀ (k0 : ℕ) (htime : ∀ i, t ∈ Icc (-G.exhaustion.time (k0 + i)) 0),
      ∀ᶠ i in atTop, ∀ x ∈ K, P (k0 + i) (htime i) x) :
    ∀ᶠ k in atTop, ∃ htk : t ∈ Icc (-G.exhaustion.time k) 0,
      K ⊆ G.exhaustion.space k ∧ ∀ x ∈ K, P k htk x := by
  have aI4 : ∀ᶠ k in atTop, t ∈ Icc (-G.exhaustion.time k) 0 :=
    (G.exhaustion.bJr {t} isCompact_singleton (singleton_subset_iff.mpr ht)).mono
      fun _ hk => hk (mem_singleton t)
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp aI4
  let htime := fun i : ℕ => hk0 (k0 + i) (Nat.le_add_right k0 i)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hshift k0 htime)
  obtain ⟨j, hj⟩ := dFt G hK
  filter_upwards [eventually_ge_atTop (max j (k0 + N))] with k hk
  have l3k : k0 ≤ k := by omega
  refine ⟨hk0 k l3k, fun _ hx => G.exhaustion.avu (by omega) (hj hx), ?_⟩
  intro x hx
  have h := hN (k - k0) (by omega) x hx
  have heq : k0 + (k - k0) = k := by omega
  simpa only [heq] using h
theorem xTA
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J)
    {K : Set G.limit.carrier.carrier} (hK : Qj K)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ k in atTop, ∃ htk : t ∈ Icc (-G.exhaustion.time k) 0,
      K ⊆ G.exhaustion.space k ∧ ∀ x ∈ K, ∀ v : Qd (𝓡 3) x,
        |((S.flow (G.subsequence k)).connection
            ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))).e4
              ((G.embedding k).forward t htk x)
              (mfderiv (𝓡 3) (𝓡 3) ((G.embedding k).forward t htk) x v)
              (mfderiv (𝓡 3) (𝓡 3) ((G.embedding k).forward t htk) x v) -
          (G.limit.flow.connection t).e4 x v v| ≤
            epsilon * (G.limit.flow.metric t).inner x v v := by
  apply l3j G ht hK
  intro k0 htime
  apply l3i G hK
  intro q D hD hDc
  let c := extChartAt (𝓡 3) q
  obtain ⟨j, hj⟩ := dFt G
    (hD.image_of_continuousOn ((continuousOn_extChartAt_symm q).mono hDc))
  filter_upwards [xTv G ht q hD hDc (fun i => k0 + i)
    (iyC k0) htime hepsilon,
    (iyC k0).eventually (eventually_ge_atTop j)] with i hi hij x hx hxD v
  have hxk : x ∈ G.exhaustion.space (k0 + i) := by
    have h := G.exhaustion.avu hij (hj (mem_image_of_mem _ hxD))
    change c.symm (c x) ∈ G.exhaustion.space (k0 + i) at h
    rwa [c.left_inv hx] at h
  have h := hi (c x) hxD (mfderiv (𝓡 3) (𝓡 3) c x v)
  rw [pPV G q t hx v] at h
  change |(fnU G t (k0 + i)).e4
    (chW G q t (k0 + i) (htime i) (c x))
    (mfderiv (𝓡 3) (𝓡 3) (chW G q t (k0 + i) (htime i)) (c x)
      (mfderiv (𝓡 3) (𝓡 3) c x v))
    (mfderiv (𝓡 3) (𝓡 3) (chW G q t (k0 + i) (htime i)) (c x)
      (mfderiv (𝓡 3) (𝓡 3) c x v)) -
    (G.limit.flow.connection t).e4 (c.symm (c x))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) (mfderiv (𝓡 3) (𝓡 3) c x v))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) (mfderiv (𝓡 3) (𝓡 3) c x v))| ≤ _ at h
  erw [pPU G q (k0 + i) (htime i) hx hxk v,
    l3h G q hx v, c.left_inv hx] at h
  have hmap : chW G q t (k0 + i) (htime i) (c x) =
      (G.embedding (k0 + i)).forward t (htime i) x :=
    congrArg ((G.embedding (k0 + i)).forward t (htime i)) (c.left_inv hx)
  erw [hmap] at h
  simpa only [fnU, dj1] using h
theorem iyD
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J)
    {K : Set G.limit.carrier.carrier} (hK : Qj K)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ k in atTop, ∃ htk : t ∈ Icc (-G.exhaustion.time k) 0,
      K ⊆ G.exhaustion.space k ∧ ∀ x ∈ K,
        |(S.flow (G.subsequence k)).scalar ((G.embedding k).aaF t htk x) /
            S.scale (G.subsequence k) -
          (G.limit.flow.connection t).aF x| < epsilon := by
  apply l3j G ht hK
  intro k0 htime
  apply l3i G hK
  intro q D hD hDc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (xTw G ht q hD hDc (fun i => k0 + i)
      (iyC k0) htime) epsilon hepsilon] with i hi x hx hxD
  have h := hi (extChartAt (𝓡 3) q x) hxD
  rw [dist_comm, Real.dist_eq] at h
  simpa only [chW, fnU, Function.comp_apply,
    (extChartAt (𝓡 3) q).left_inv hx, bnW,
    uO.scalar, abI.aaF,
    div_eq_mul_inv, mul_comm] using h
theorem pPL
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J)
    {K : Set G.limit.carrier.carrier} (hK : Qj K)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ k in atTop, ∃ htk : t ∈ Icc (-G.exhaustion.time k) 0,
      K ⊆ G.exhaustion.space k ∧ ∀ x ∈ K, ∀ v : Qd (𝓡 3) x,
        |(G.embedding k).abL t htk x v v - (G.limit.flow.metric t).inner x v v| ≤
          epsilon * (G.limit.flow.metric t).inner x v v := by
  apply l3j G ht hK
  intro k0 htime
  apply l3i G hK
  intro q D hD hDc
  let c := extChartAt (𝓡 3) q
  obtain ⟨j, hj⟩ := dFt G
    (hD.image_of_continuousOn ((continuousOn_extChartAt_symm q).mono hDc))
  filter_upwards [xTz G ht q hD hDc (fun i => k0 + i)
    (iyC k0) htime hepsilon,
    (iyC k0).eventually (eventually_ge_atTop j)] with i hi hij x hx hxD v
  have hxk : x ∈ G.exhaustion.space (k0 + i) := by
    have h := G.exhaustion.avu hij (hj (mem_image_of_mem _ hxD))
    change c.symm (c x) ∈ G.exhaustion.space (k0 + i) at h
    rwa [c.left_inv hx] at h
  have h := hi (c x) hxD (mfderiv (𝓡 3) (𝓡 3) c x v)
  rw [pPV G q t hx v] at h
  change |(eVF G t (k0 + i)).inner
    (chW G q t (k0 + i) (htime i) (c x))
    (mfderiv (𝓡 3) (𝓡 3) (chW G q t (k0 + i) (htime i)) (c x)
      (mfderiv (𝓡 3) (𝓡 3) c x v))
    (mfderiv (𝓡 3) (𝓡 3) (chW G q t (k0 + i) (htime i)) (c x)
      (mfderiv (𝓡 3) (𝓡 3) c x v)) - (G.limit.flow.metric t).inner x v v| ≤ _ at h
  erw [pPU G q (k0 + i) (htime i) hx hxk v] at h
  have hmap : chW G q t (k0 + i) (htime i) (c x) =
      (G.embedding (k0 + i)).forward t (htime i) x :=
    congrArg ((G.embedding (k0 + i)).forward t (htime i)) (c.left_inv hx)
  erw [hmap] at h
  simpa only [eVF, a0l,
    abI.abL] using h
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem xR5
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J)
    (Sigma : ∀ n, Set ((S.flow n).slice (S.base n).1).carrier)
    {D R : ℝ} (hD : 0 < D)
    (aUT : ∀ᶠ n in atTop, Sigma n ⊆ S.aj2 n D)
    (hR : 2 * (2 * D + 1 + 1) < R)
    (aYz : ∀ᶠ n in atTop, ∃ b63 cb5,
      b63 ∈ S.aj2 n (2 * R) \ S.aj2 n R ∧
      cb5 ∈ S.aj2 n (2 * R) \ S.aj2 n R ∧
      ¬ JoinedIn (Sigma n)ᶜ b63 cb5) :
    ∀ᶠ k in atTop, ∃ a b : ℝ, ∃ arc : ℝ → G.limit.carrier.carrier,
      R / 2 - (2 * D + 1) ≤ a ∧ R / 2 - (2 * D + 1) ≤ b ∧
      Ql arc ∧
      (∀ t, arc t ∈ (aYe G k).source) ∧
      arc 0 ∈ (G.limit.flow.metric 0).ball G.limit.base (2 * D) ∧
      aYe G k (arc 0) ∈ Sigma (G.subsequence k) ∧
      (∀ s ∈ Icc (-a) b, ∀ t ∈ Icc (-a) b,
        (G.limit.flow.metric 0).edist (arc s) (arc t) = ENNReal.ofReal |s - t|) ∧
      aYe G k (arc (-a)) ∈
        S.aj2 (G.subsequence k) (2 * R) \ S.aj2 (G.subsequence k) R ∧
      aYe G k (arc b) ∈
        S.aj2 (G.subsequence k) (2 * R) \ S.aj2 (G.subsequence k) R ∧
      ¬ JoinedIn (Sigma (G.subsequence k))ᶜ
        (aYe G k (arc (-a)))
        (aYe G k (arc b)) ∧
      (∀ x ∈ (aYe G k).source,
        aYe G k x ∈ Sigma (G.subsequence k) →
        x ∈ (G.limit.flow.metric 0).ball G.limit.base (2 * D)) := by
  classical
  let g := G.limit.flow.metric 0
  let p := G.limit.base
  let : Qq G.limit.carrier.carrier := G.limit.connectedSpace
  let : MetricSpace G.limit.carrier.carrier := g.toMetricSpace
  let : ProperSpace G.limit.carrier.carrier :=
    g.a0j (G.limit.complete 0 G.limit.zero_mem)
  have aja : 0 < R := by linarith
  have hDR : D < R := by linarith
  let K := Metric.closedBall p (12 * R + 1)
  obtain ⟨j, hj⟩ := dFt G (isCompact_closedBall p (12 * R + 1))
  have xR6 := G.ahP.tendsto_atTop.eventually aUT
  have l21 := G.ahP.tendsto_atTop.eventually aYz
  filter_upwards [xR6, l21,
    l22 G (show 0 < 2 * R by positivity)
      (show (1 : ℝ) < 2 by norm_num),
    l22 G hD (show (1 : ℝ) < 2 by norm_num),
    jVH G (show 0 < R / 2 by positivity)
      (show (1 : ℝ) < 2 by norm_num), eventually_ge_atTop j]
    with k hSk hAk yQ cQ yI hjk
  let e : Qc G.limit.carrier.carrier
      ((S.flow (G.subsequence k)).slice (S.base (G.subsequence k)).1).carrier :=
    aYe G k
  have hsource : K ⊆ e.source := by
    intro x hx
    change x ∈ (aYe G k).source
    rw [eVB]
    exact G.exhaustion.avu hjk (hj hx)
  have aHl (x : G.limit.carrier.carrier) (hx : x ∈ e.source)
      (hxS : e x ∈ Sigma (G.subsequence k)) : x ∈ g.ball p (2 * D) := by
    have h := (cQ (e x) (hSk hxS)).2
    change e.symm (e x) ∈ g.ball p (2 * D) at h
    rwa [e.left_inv hx] at h
  obtain ⟨b63, cb5, iyy, l24, hnot⟩ := hAk
  let cCA := e.symm b63
  let c20 := e.symm cb5
  have hn := yQ b63 iyy.1
  have hp := yQ cb5 l24.1
  have fYR : e cCA = b63 := e.right_inv hn.1
  have jVJ : e c20 = cb5 := e.right_inv hp.1
  have afke : dist cCA p < 4 * R := by
    have h := hn.2
    change cCA ∈ g.ball p (2 * (2 * R)) at h
    rw [← g.toMetricSpace_ball] at h
    change dist cCA p < 2 * (2 * R) at h
    linarith
  have igk : dist c20 p < 4 * R := by
    have h := hp.2
    change c20 ∈ g.ball p (2 * (2 * R)) at h
    rw [← g.toMetricSpace_ball] at h
    change dist c20 p < 2 * (2 * R) at h
    linarith
  have jG (y : ((S.flow (G.subsequence k)).slice (S.base (G.subsequence k)).1).carrier)
      (hy : y ∉ S.aj2 (G.subsequence k) R) (hyt : y ∈ e.target) :
      R / 2 ≤ dist (e.symm y) p := by
    by_contra h
    have hball : e.symm y ∈ g.ball p (R / 2) := by
      rw [← g.toMetricSpace_ball]
      exact lt_of_not_ge h
    have him := yI.2 (mem_image_of_mem e hball)
    rw [e.right_inv hyt] at him
    have hrad : (2 : ℝ) * (R / 2) = R := by ring
    rw [hrad] at him
    exact hy him
  have afkf := jG b63 iyy.2 hn.1
  have afkg := jG cb5 l24.2 hp.1
  have xR7 : b63 ∉ Sigma (G.subsequence k) := by
    intro h
    apply iyy.2
    have hy := hSk h
    exact hy.trans_le (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hDR.le (Real.sqrt_nonneg _)))
  have hne : cCA ≠ c20 := by
    intro h
    have heq : b63 = cb5 := fYR.symm.trans ((congrArg e h).trans jVJ)
    apply hnot
    rw [← heq]
    exact JoinedIn.refl xR7
  let L := dist cCA c20
  have hL : 0 < L := dist_pos.mpr hne
  have osO : L < 8 * R := by
    have h := dist_triangle cCA p c20
    rw [dist_comm p c20] at h
    change dist cCA c20 < 8 * R
    linarith
  have hcompact : Qj (closure (g.ball cCA (L + 1))) := by
    rw [← g.toMetricSpace_ball]
    exact (isCompact_closedBall cCA (L + 1)).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have xR8 : c20 ∈ g.ball cCA (L + 1) := by
    rw [← g.toMetricSpace_ball]
    change dist c20 cCA < L + 1
    rw [dist_comm]
    dsimp [L]
    linarith
  obtain ⟨eta, aqQ, a0o, _, fLl⟩ :=
    g.hF3 cCA c20
      (show 0 < L + 1 by linarith) hcompact xR8
  have hdist (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (eta s) (eta t) = |s - t| * L := by
    have h := fLl s hs t ht
    change edist (eta s) (eta t) = ENNReal.ofReal |s - t| * edist cCA c20 at h
    have h' := congrArg ENNReal.toReal h
    simpa only [edist_dist, ENNReal.toReal_mul, ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_ofReal (abs_nonneg _)] using h'
  have eIB : Qg eta (Icc (0 : ℝ) 1) := by
    apply (show LipschitzOnWith (⟨L, hL.le⟩ : NNReal) eta (Icc (0 : ℝ) 1) from ?_).continuousOn
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [hdist s hs t ht, Real.dist_eq]
    exact (mul_comm _ _).le
  have jUu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (eta t) cCA = t * L := by
    simpa only [aqQ, sub_zero, abs_of_nonneg ht.1] using hdist t ht 0 (by norm_num)
  have fLt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : eta t ∈ e.source := by
    apply hsource
    change dist (eta t) p ≤ 12 * R + 1
    have htri := dist_triangle (eta t) cCA p
    rw [jUu t ht] at htri
    nlinarith [ht.2]
  obtain ⟨tau, kB, b18⟩ : ∃ tau ∈ Icc (0 : ℝ) 1,
      e (eta tau) ∈ Sigma (G.subsequence k) := by
    by_contra h
    push Not at h
    apply hnot
    apply JoinedIn.ofLine (e.continuousOn.comp eIB fLt)
      (by simpa only [Function.comp_apply, aqQ] using fYR)
      (by simpa only [Function.comp_apply, a0o] using jVJ)
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  have hcenter := aHl (eta tau) (fLt tau kB) b18
  have afkh : dist (eta tau) p < 2 * D := by
    rwa [← g.toMetricSpace_ball] at hcenter
  let a := tau * L
  let b := (1 - tau) * L
  have ha : R / 2 - (2 * D + 1) ≤ a := by
    have htri := dist_triangle cCA (eta tau) p
    rw [dist_comm cCA (eta tau), jUu tau kB] at htri
    dsimp [a]
    linarith
  have hb : R / 2 - (2 * D + 1) ≤ b := by
    have hd := hdist tau kB 1 (by norm_num)
    rw [a0o, abs_of_nonpos (sub_nonpos.mpr kB.2), neg_sub] at hd
    have htri := dist_triangle c20 (eta tau) p
    rw [dist_comm c20 (eta tau), hd] at htri
    dsimp [b]
    linarith
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := by linarith
  let parameter (t : ℝ) := projIcc (0 : ℝ) 1 zero_le_one (tau + t / L)
  let arc (t : ℝ) := eta (parameter t)
  have apA (t : ℝ) (ht : t ∈ Icc (-a) b) : tau + t / L ∈ Icc (0 : ℝ) 1 := by
    have hlo : -tau ≤ t / L := (le_div_iff₀ hL).mpr (by dsimp [a] at ht; linarith [ht.1])
    have hhi : t / L ≤ 1 - tau := (div_le_iff₀ hL).mpr (by dsimp [b] at ht; linarith [ht.2])
    constructor <;> linarith
  have afn (t : ℝ) (ht : t ∈ Icc (-a) b) : arc t = eta (tau + t / L) := by
    dsimp [arc, parameter]
    rw [projIcc_of_mem zero_le_one (apA t ht)]
  have eNY : arc 0 = eta tau := by
    dsimp [arc, parameter]
    simp only [zero_div, add_zero, projIcc_of_mem zero_le_one kB]
  have pPc : arc (-a) = cCA := by
    rw [afn (-a) ⟨le_rfl, by linarith⟩]
    have harg : tau + -a / L = 0 := by dsimp [a]; field_simp [hL.ne']; ring
    rw [harg, aqQ]
  have pPd : arc b = c20 := by
    rw [afn b ⟨by linarith, le_rfl⟩]
    have harg : tau + b / L = 1 := by dsimp [b]; field_simp [hL.ne']; ring
    rw [harg, a0o]
  refine ⟨a, b, arc, ha, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, aHl⟩
  · exact eIB.domRestrict.comp (continuous_projIcc.comp
      (continuous_const.add (continuous_id.div_const L)))
  · intro t
    exact fLt (parameter t) (parameter t).property
  · rw [eNY]
    exact hcenter
  · rw [eNY]
    exact b18
  · intro s hs t ht
    change edist (arc s) (arc t) = _
    rw [edist_dist, afn s hs, afn t ht, hdist _ (apA s hs) _ (apA t ht)]
    congr 1
    have harg : tau + s / L - (tau + t / L) = (s - t) / L := by ring
    rw [harg, abs_div, abs_of_pos hL, div_mul_cancel₀ _ hL.ne']
  · change e (arc (-a)) ∈ _
    rw [pPc, fYR]
    exact iyy
  · change e (arc b) ∈ _
    rw [pPd, jVJ]
    exact l24
  · change ¬ JoinedIn (Sigma (G.subsequence k))ᶜ (e (arc (-a))) (e (arc b))
    rw [pPc, pPd, fYR, jVJ]
    exact hnot
end PoincareMT.M32
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter Manifold
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qt M] [Ja M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem pSD
    (H : zX F T M) (g9 : kD.{u})
    (q : M) {K : Set (Qa ℝ (Fin 3))} (hK : Qj K)
    (htarget : K ⊆ (extChartAt (𝓡 3) q).target)
    (hreg : (extChartAt (𝓡 3) q).symm '' K ⊆ H.reference.anV) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico s T, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m ((H.reference.flow.metric t).c7
          (extChartAt (𝓡 3) q).symm) z‖ ≤ B := by
  let c := extChartAt (𝓡 3) q
  have himage : Qj (c.symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm q).mono htarget)
  obtain ⟨s, hs, hsT, hder⟩ :=
    H.pRN g9 himage hreg
  have hcont := ((H.reference.flow.metric s).apf q).continuousOn.mono
    htarget
  have hpos : ∀ z ∈ K, ∀ v : Qa ℝ (Fin 3), v ≠ 0 →
      0 < (H.reference.flow.metric s).c7 c.symm z v v := by
    intro z hz v hv
    apply (H.reference.flow.metric s).pos
    intro hzero
    obtain ⟨e, he⟩ :=
      Poincare.Manifold.VectorField.b4g (htarget hz)
    apply hv
    apply e.injective
    rw [map_zero]
    change e.toContinuousLinearMap v = 0
    rw [he]
    exact hzero
  obtain ⟨a, ha, nW⟩ := bVW hK hcont hpos
  obtain ⟨b, tW⟩ := hK.exists_bound_of_continuousOn hcont
  let b' := max b 0
  have hb' : 0 ≤ b' := le_max_right _ _
  have j4 : ∀ z ∈ K, ∀ v : Qa ℝ (Fin 3),
      (H.reference.flow.metric s).c7 c.symm z v v ≤ b' * ‖v‖ ^ 2 := by
    intro z hz v
    calc
      _ ≤ ‖(H.reference.flow.metric s).c7 c.symm z v v‖ := le_abs_self _
      _ ≤ ‖(H.reference.flow.metric s).c7 c.symm z‖ * ‖v‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm₂ _ v v
      _ ≤ b' * ‖v‖ ^ 2 := by
        rw [pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((tW z hz).trans (le_max_left _ _))
            (norm_nonneg v)) (norm_nonneg v)
  obtain ⟨R, hR, hRm⟩ := hder 0
  let L := Real.exp (-2 * (3 : ℝ) * R * (T - s))
  let U := Real.exp (2 * (3 : ℝ) * R * (T - s))
  have hL : 0 < L := Real.exp_pos _
  have hU : 0 < U := Real.exp_pos _
  have hell : ∀ t ∈ Ico s T, ∀ z ∈ K, ∀ v,
      (L * a) * ‖v‖ ^ 2 ≤ (H.reference.flow.metric t).c7 c.symm z v v ∧
      (H.reference.flow.metric t).c7 c.symm z v v ≤ (U * b') * ‖v‖ ^ 2 := by
    intro t ht z hz v
    let w := mfderiv (𝓡 3) (𝓡 3) c.symm z v
    have kq : ∀ τ ∈ Ico s T,
        (H.reference.flow.connection τ).iQ (c.symm z) ≤ R := by
      intro τ hτ
      rw [← g9.dA4 3 M (H.reference.flow.metric τ)
        (H.reference.flow.connection τ)]
      exact hRm τ hτ (c.symm z) (mem_image_of_mem c.symm hz)
    have htime := aaH.gI6
      H.reference.flow hs.le hsT hR.le (c.symm z) kq w ht
    constructor
    · calc
        _ = L * (a * ‖v‖ ^ 2) := by ring
        _ ≤ L * (H.reference.flow.metric s).inner (c.symm z) w w :=
          mul_le_mul_of_nonneg_left (nW z hz v) hL.le
        _ ≤ _ := htime.1
    · calc
        _ ≤ U * (H.reference.flow.metric s).inner (c.symm z) w w := htime.2
        _ ≤ U * (b' * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left (j4 z hz v) hU.le
        _ = _ := by ring
  have hdom : (fun z : ℝ => z + s) '' Ioo (H.reference.kQ - s) (T - s) ⊆
      Ico H.reference.kQ T := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hzero : (0 : ℝ) ∈ Ioo (H.reference.kQ - s) (T - s) :=
    ⟨by linarith, by linarith⟩
  have hmid : (T - s) / 2 ∈ Ioo (H.reference.kQ - s) (T - s) :=
    ⟨by linarith, by linarith⟩
  let G := H.reference.flow.translate s hdom ordConnected_Ioo
    ⟨0, hzero, (T - s) / 2, hmid, by linarith⟩
  have htime : Ico (0 : ℝ) (T - s) ⊆ Ioo (H.reference.kQ - s) (T - s) := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hshift {t : ℝ} (ht : t ∈ Ico 0 (T - s)) : t + s ∈ Ico s T :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbounds := aho.pSC G isOpen_Ioo
    (sub_pos.mpr hsT) htime (isOpen_extChartAt_target q)
    (contMDiffOn_extChartAt_symm q)
    (fun _ hz => Poincare.Manifold.VectorField.b4g hz)
    hK htarget (mul_pos hL ha) (mul_nonneg hU.le hb')
    (fun t ht z hz v => hell (t + s) (hshift ht) z hz v)
    (fun k => by
      obtain ⟨C, _, hC⟩ := hder k
      exact ⟨C, fun t ht z hz => hC (t + s) (hshift ht) (c.symm z)
        (mem_image_of_mem c.symm hz)⟩)
  refine ⟨s, hs, hsT, ?_⟩
  intro m
  obtain ⟨B, hB, hbound⟩ := hbounds m
  refine ⟨B, hB, ?_⟩
  intro t ht z hz
  have h := hbound (t - s) ⟨by linarith [ht.1], by linarith [ht.2]⟩ z hz
  change ‖iteratedFDeriv ℝ m
    ((H.reference.flow.metric (t - s + s)).c7 c.symm) z‖ ≤ B at h
  simpa only [sub_add_cancel] using h
end PoincareMT.zX
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter Manifold
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qt M] [Ja M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
noncomputable def exX
    (H : zX F T M) (g9 : kD.{u})
    (q : M) (z : Qa ℝ (Fin 3)) :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ := by
  classical
  let c := extChartAt (𝓡 3) q
  let : Qe (Qd (𝓡 3) (c.symm z)) :=
    inferInstanceAs (Qe (Qa ℝ (Fin 3)))
  let : Qk ℝ (Qd (𝓡 3) (c.symm z)) :=
    inferInstanceAs (Qk ℝ (Qa ℝ (Fin 3)))
  exact if hz : c.symm z ∈ H.reference.anV then
    ContinuousLinearMap.bilinearComp (H.cvf g9 hz)
      (mfderiv (𝓡 3) (𝓡 3) c.symm z) (mfderiv (𝓡 3) (𝓡 3) c.symm z)
    else 0
theorem pSu
    (H : zX F T M) (g9 : kD.{u})
    (q : M) {z : Qa ℝ (Fin 3)}
    (hz : (extChartAt (𝓡 3) q).symm z ∈ H.reference.anV)
    (v w : Qa ℝ (Fin 3)) :
    H.exX g9 q z v w =
      H.cvf g9 hz
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm z v)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm z w) := by
  simp only [exX, dif_pos hz,
    ContinuousLinearMap.bilinearComp_apply]
  rfl
theorem l42
    (H : zX F T M) (g9 : kD.{u})
    (q : M) {z : Qa ℝ (Fin 3)}
    (hz : (extChartAt (𝓡 3) q).symm z ∈ H.reference.anV) :
    Tendsto (fun t => (H.reference.flow.metric t).c7
      (extChartAt (𝓡 3) q).symm z) (𝓝[<] T)
        (𝓝 (H.exX g9 q z)) := by
  let x := (extChartAt (𝓡 3) q).symm z
  let : Qe (Qd (𝓡 3) x) :=
    inferInstanceAs (Qe (Qa ℝ (Fin 3)))
  let : Qk ℝ (Qd (𝓡 3) x) :=
    inferInstanceAs (Qk ℝ (Qa ℝ (Fin 3)))
  let D : Qa ℝ (Fin 3) →L[ℝ] Qd (𝓡 3) x :=
    mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm z
  have hc : Ql (fun B : Qd (𝓡 3) x →L[ℝ]
      Qd (𝓡 3) x →L[ℝ] ℝ => (ContinuousLinearMap.precomp ℝ D).comp (B.comp D)) := by
    fun_prop
  convert (hc.tendsto (H.cvf g9 hz)).comp
    (H.xZW g9 hz) using 1
  · rfl
  · congr 1
    ext v w
    exact H.pSu g9 q hz v w
theorem x1p
    (H : zX F T M) (g9 : kD.{u})
    {q : M} (hq : q ∈ H.reference.anV) :
    ∃ r : ℝ, 0 < r ∧
      let c := extChartAt (𝓡 3) q
      Metric.closedBall (c q) r ⊆ c.target ∧
      c.symm '' Metric.closedBall (c q) r ⊆ H.reference.anV ∧
      ContDiffOn ℝ ∞ (H.exX g9 q) (Metric.ball (c q) r) ∧
      ∀ (m : ℕ) (K : Set (EuclideanSpace ℝ (Fin 3))),
        IsCompact K → K ⊆ Metric.ball (c q) r →
        TendstoUniformlyOn
          (fun t => iteratedFDeriv ℝ m
            ((H.reference.flow.metric t).c7 c.symm))
          (iteratedFDeriv ℝ m (H.exX g9 q)) (𝓝[<] T) K := by
  obtain ⟨s, r, _, hsT, hr, htarget, hreg, hbound⟩ :=
    H.x1i g9 hq
  let c := extChartAt (𝓡 3) q
  refine ⟨r, hr, htarget, hreg, ?_⟩
  apply aho.pSE Metric.isOpen_ball
  · intro z hz
    exact H.l42 g9 q
      (hreg ⟨z, Metric.ball_subset_closedBall hz, rfl⟩)
  · exact Eventually.of_forall fun t =>
      ((H.reference.flow.metric t).apf q).mono
        (Metric.ball_subset_closedBall.trans htarget)
  · intro K _ hK m
    obtain ⟨B, _, hB⟩ := hbound m
    refine ⟨B, ?_⟩
    filter_upwards [Ico_mem_nhdsLT hsT] with t ht z hz
    exact hB t ht z (Metric.ball_subset_closedBall (hK hz))
theorem x0T
    (H : zX F T M) (g9 : kD.{u})
    {q : M} (hq : q ∈ H.reference.anV) :
    Qw ℝ ∞ (H.exX g9 q) ((extChartAt (𝓡 3) q) q) := by
  obtain ⟨r, hr, _, _, hsm, _⟩ := H.x1p g9 hq
  exact hsm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
end PoincareMT.zX
end
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.brk
open aaI aaI.Bootstrap
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qb (aCD k)] [∀ k, Qf cZ (aCD k)]
  [∀ k, Qi (𝓡 3) ∞ (aCD k)] (A : brk aEB aCD)
set_option synthInstance.maxHeartbeats 400000 in
theorem lQx (P : kD.{0})
    {K : Set cZ} (hK : Qj K) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop, ∀ t ∈ Ioo 0 A.time,
      ∀ x ∈ K, x ∈ A.source k →
        ‖iteratedFDeriv ℝ m
          (fun p : ℝ × cZ => A.coefficients k p.1 p.2) (t, x)‖ ≤ B := by
  let f := fun k (p : ℝ × cZ) => A.coefficients k p.1 p.2
  let S := fun k => Ioo 0 A.time ×ˢ (K ∩ A.source k)
  have ag1 (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
      ∀ z ∈ S k, ‖iteratedFDeriv ℝ j (fun x => f k (z.1, x)) z.2‖ ≤ B := by
    obtain ⟨B, hB, hbound⟩ := A.is8 P hK j
    exact ⟨B, zero_le_one.trans hB, Eventually.of_forall
      (fun k z hz => hbound j le_rfl k z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2.1 hz.2.2)⟩
  have hcompact (j : ℕ) :
      ∃ L : Set (Jet cZ (aaT 3) (2 + j)),
        Qj L ∧ L ⊆ (aR2 2 j) ⁻¹' boI 3 ∧
          ∀ᶠ k : ℕ in atTop, MapsTo (ah6 (2 + j) (f k)) (S k) L := by
    obtain ⟨L, hL, hLU, hrange⟩ := A.fVY P hK j
    exact ⟨L, hL, hLU, Eventually.of_forall
      (fun k z hz => hrange k z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2.1 hz.2.2)⟩
  obtain ⟨B, hB, hbound⟩ := eqP atTop
    (bAv 3) (bIO 3)
    f (fun _ => Ioo 0 A.time) (A.source) S
    (A.ebO) (fun _ => isOpen_Ioo)
    (A.dEA) (fun _ _ hz => ⟨hz.1, hz.2.2⟩)
    (fun k z hz => A.dp4 k z.1 hz.2)
    (fun k z hz => A.ebM k hz.1 hz.2) ag1 hcompact m
  refine ⟨B, hB, hbound.mono ?_⟩
  intro k hk t ht x hx hsource
  exact hk (t, x) ⟨ht, hx, hsource⟩
end PoincareMT.nD.brk
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
open aaI aaI.Bootstrap
set_option synthInstance.maxHeartbeats 400000 in
theorem w03
    (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) {S B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B)
    {K : Set cZ} (hK : Qj K) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {U : Set cZ}, IsOpen U →
      ∀ {e : cZ → cZ}, Qh (𝓡 3) (𝓡 3) ∞ e U →
      (∀ x ∈ U, (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible) →
      (∀ x ∈ U, ∀ u v : Qd (𝓡 3) x, g0.metric.inner x u v =
        g0.metric.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x u)
          (mfderiv (𝓡 3) (𝓡 3) e x v)) →
      ∀ t ∈ Ioo 0 S, ∀ x ∈ K, x ∈ U →
        ‖deriv (fun s => iteratedFDeriv ℝ m ((F.flow.metric s).c7 e) x) t‖ ≤
          D := by
  obtain ⟨a, _b, ha, _hb, hell⟩ :=
    fVW P F hSF hB.le kL hK
  obtain ⟨G, hG, qO⟩ := jQr P E0 F
    hS hSF hB kL hK (2 + m)
  obtain ⟨L, hL, hLU, agg⟩ := da7 3 m ha G
  let Q := operator 2 (a0J 3) m
  have hQ := eTB (bAv 3)
    (bIO 3) m
  obtain ⟨D, hD⟩ := hL.exists_bound_of_continuousOn (f := Q) (hQ.continuousOn.mono hLU)
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro U hU e he hinv d7 t ht x hx hxU
  let f := fun z : ℝ × cZ => (F.flow.metric z.1).c7 e z.2
  have hsub : Ioo 0 S ⊆ Ico 0 F.lifetime := fun _ hs => ⟨hs.1.le, hs.2.trans_le hSF⟩
  have hne : (Ioo 0 S).Nontrivial := by
    refine ⟨S / 3, ⟨?_, ?_⟩, 2 * S / 3, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  let H := Poincare.Geometry.bY.ad8.asr F.flow hsub ordConnected_Ioo hne
  have hf : Qm ℝ ∞ f (Ioo 0 S ×ˢ U) :=
    (F.flow.smooth.eTW hU he).mono
      (prod_mono hsub (Subset.refl U))
  have hdomain (z : ℝ × cZ) (hz : z ∈ Ioo 0 S ×ˢ U) :
      ah6 2 f z ∈ boI 3 := by
    change ((aEy 3 (ah6 2 f z)).1).IsInvertible
    rw [aRi]
    exact (F.flow.metric z.1).aVi (hinv z.2 hz.2).injective
  have aoC (z : ℝ × cZ) (hz : z ∈ Ioo 0 S ×ˢ U) :
      deriv (fun s => f (s, z.2)) z.1 = a0J 3 (ah6 2 f z) := by
    rw [a0J, Function.comp_apply, aRi]
    exact dRe H isOpen_Ioo hU he hinv hz.1 hz.2
  have heq := gFG (bAv 3)
    (bIO 3) hf isOpen_Ioo hU hdomain aoC m
    (z := (t, x)) ⟨ht, hxU⟩
  change ‖deriv (fun s => iteratedFDeriv ℝ m (fun y => f (s, y)) x) t‖ ≤ max D 0
  rw [heq]
  apply (hD _ ?_).trans (le_max_left _ _)
  apply agg
  · apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hG)).mpr
    intro j
    exact qO j (by omega) hU he hinv d7 t ⟨ht.1.le, ht.2⟩ x hx hxU
  · exact fun v => (hell t ⟨ht.1.le, ht.2⟩ x hx e (d7 x hxU) v).1
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem wZW (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hTF : T < F.lifetime) (cQ : (2 * a / 3) * T < 1)
    (oC : ∀ x : cZ, a ≤ g0.connection.aF x) :
    ∀ t ∈ Icc 0 T, ∀ x : cZ,
      a / (1 - (2 * a / 3) * t) ≤ (F.flow.connection t).aF x := by
  let q := fun t : ℝ => a / (1 - (2 * a / 3) * t)
  let R := fun t x => (F.flow.connection t).aF x
  have hden (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < 1 - (2 * a / 3) * s := by
    have h := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ 2 * a / 3 by positivity)
    linarith
  have hqpos (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < q s := div_pos ha (hden s hs)
  have hqle (s : ℝ) (hs : s ∈ Icc 0 T) : q s ≤ q T := by
    apply div_le_div_of_nonneg_left ha.le (hden T ⟨hT.le, le_rfl⟩)
    have h := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ 2 * a / 3 by positivity)
    linarith
  have cyx (s : ℝ) (hs : s ∈ Icc 0 T) :
      Qr q ((2 / 3 : ℝ) * q s ^ 2) s := by
    have hd := (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul (2 * a / 3))
    convert! (hasDerivAt_const s a).div hd (ne_of_gt (hden s hs)) using 1
    dsimp only [q]
    simp only [Pi.sub_apply, id_eq, mul_one, zero_sub]
    field_simp
    ring
  have hqc : Qg q (Icc 0 T) :=
    fun s hs => (cyx s hs).continuousAt.continuousWithinAt
  have hsub : Icc 0 T ⊆ Ico 0 F.lifetime := fun _ ht => ⟨ht.1, ht.2.trans_lt hTF⟩
  obtain ⟨K, hK, kL⟩ := F.bf1 T hT.le hTF
  let M := 9 * K
  have hM : 0 ≤ M := mul_nonneg (by norm_num) hK
  have b2d (s : ℝ) (hs : s ∈ Icc 0 T) (x : cZ) : |R s x| ≤ M := by
    have h := M10.cS3 (F.flow.metric s) (F.flow.connection s) x
    norm_num only [Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (kL s hs x)) (by norm_num))
  obtain ⟨C, hC, ab7⟩ := prG P E0 F hT.le hTF
  let f := fun s x => R s x - q s
  let v := fun s x => (F.flow.connection s).laplacian (R s) x +
    2 * (F.flow.connection s).z6 x - (2 / 3 : ℝ) * q s ^ 2
  let c := fun s x => (2 / 3 : ℝ) * (R s x + q s)
  have bFH := (P.azp 3 cZ _ F.flow).continuousOn.mono
    (prod_mono hsub (Subset.refl univ))
  have hf : Qg (Function.uncurry f) (Icc 0 T ×ˢ univ) :=
    bFH.sub (hqc.comp continuousOn_fst (fun _ hp => hp.1))
  have hsmooth (s : ℝ) (_hs : s ∈ Icc 0 T) :
      Qo (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f s) :=
    (atH (F.flow.connection s)).sub contMDiff_const
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) (x : cZ) :
      Qv (fun u => f u x) (v s x) (Icc 0 T) s :=
    ((P.ay4 3 cZ _ F.flow s (hsub hs) x).mono hsub).sub
      (cyx s hs).hasDerivWithinAt
  have hpair : (⟨F.flow.metric 0, F.flow.connection 0⟩ :
      Σ g : RiemannianMetric 3 cZ, aO g) =
        ⟨g0.metric, g0.connection⟩ :=
    Sigma.mk.inj_iff.mpr ⟨F.aPW, F.b6J⟩
  have hzero (x : cZ) : 0 ≤ f 0 x := by
    have heq := congrArg (fun p : Σ g : RiemannianMetric 3 cZ,
      aO g => p.2.aF x) hpair
    change 0 ≤ R 0 x - q 0
    have hq0 : q 0 = a := by simp [q]
    rw [hq0]
    exact sub_nonneg.mpr ((oC x).trans_eq heq.symm)
  have nW (s : ℝ) (hs : s ∈ Icc 0 T) (x : cZ) :
      -(M + q T) ≤ f s x := by
    have hR := (abs_le.mp (b2d s hs x)).1
    have hq := hqle s hs
    dsimp only [f]
    linarith
  have hc (s : ℝ) (hs : s ∈ Icc 0 T) (x : cZ) :
      c s x ≤ (2 / 3 : ℝ) * (M + q T) := by
    have hR := (abs_le.mp (b2d s hs x)).2
    have hq := hqle s hs
    dsimp only [c]
    linarith
  have aoC (s : ℝ) (_hs : s ∈ Ioc 0 T) (x : cZ) :
      (F.flow.connection s).laplacian (f s) x + c s x * f s x ≤ v s x := by
    have hsq := (F.flow.connection s).ibx x
    norm_num only [Nat.cast_ofNat] at hsq
    dsimp only [f, c, v]
    rw [(F.flow.connection s).laplacian_sub
      (atH (F.flow.connection s)) contMDiff_const,
      M10.flT, sub_zero]
    dsimp only [R] at *
    nlinarith
  have hA : 0 ≤ (2 / 3 : ℝ) * (M + q T) :=
    mul_nonneg (by norm_num) (add_nonneg hM (hqpos T ⟨hT.le, le_rfl⟩).le)
  have akj := wSa F.flow.metric F.flow.connection
    hT hA hC f v c (ax0 g0.s9) hf hsmooth hd hzero nW hc aoC
    (dpU _) (jO1 _) (dT2 _)
    (fun s hs x => ((le_abs_self _).trans (ab7 s hs x)).trans
      (le_mul_of_one_le_right hC (jO1 _ x)))
  exact fun s hs x => sub_nonneg.mp (akj s hs x)
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.brj
open aaI aaI.Bootstrap
variable {g0 : k5} (A : brj g0)
theorem ebO (k : ℕ) :
    Qm ℝ ∞ (fun p : ℝ × cZ => A.coefficients k p.1 p.2)
      (Ioo 0 A.time ×ˢ bGe g0 k) :=
  (A.is4 k).mono (prod_mono Ioo_subset_Icc_self (Subset.refl _))
theorem dp4 (k : ℕ) (t : ℝ) {x : cZ}
    (hx : x ∈ bGe g0 k) :
    ah6 2 (fun p : ℝ × cZ => A.coefficients k p.1 p.2) (t, x) ∈
      boI 3 := by
  change ((aEy 3 (ah6 2
    (fun p : ℝ × cZ => A.coefficients k p.1 p.2) (t, x))).1).IsInvertible
  rw [aRi]
  exact ((A.flow k).metric t).aVi
    (jQv g0 k hx).injective
theorem ebM (k : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 A.time)
    {x : cZ} (hx : x ∈ bGe g0 k) :
    deriv (fun s => A.coefficients k s x) t =
      a0J 3
        (ah6 2 (fun p : ℝ × cZ => A.coefficients k p.1 p.2) (t, x)) := by
  rw [a0J, Function.comp_apply, aRi]
  exact dRe (A.is5 k)
    isOpen_Ioo (dUg g0 k) (is6 g0 k)
    (fun _ hy => jQv g0 k hy) ht hx
set_option synthInstance.maxHeartbeats 400000 in
theorem fVY (P : kD.{0})
    {K : Set cZ} (hK : Qj K) (m : ℕ) :
    ∃ L : Set (Jet cZ (aaT 3) (2 + m)),
      Qj L ∧ L ⊆ (aR2 2 m) ⁻¹' boI 3 ∧
      ∀ k t, t ∈ Icc 0 A.time → ∀ x ∈ K, x ∈ bGe g0 k →
        ah6 (2 + m)
          (fun p : ℝ × cZ => A.coefficients k p.1 p.2) (t, x) ∈ L := by
  obtain ⟨a, _b, ha, _hb, hcoeff⟩ := A.is7 P hK
  obtain ⟨B, hB, hbound⟩ := A.is8 P hK (2 + m)
  obtain ⟨L, hL, hLU, agg⟩ := da7 3 m ha B
  refine ⟨L, hL, hLU, ?_⟩
  intro k t ht x hx hsource
  apply agg
  · apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hB)).mpr
    intro j
    exact hbound j (by omega) k t ht x hx hsource
  · exact fun v => (hcoeff k t ht x hx hsource v).1
set_option synthInstance.maxHeartbeats 400000 in
theorem lQg (P : kD.{0})
    {K : Set cZ} (hK : Qj K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k t, t ∈ Ioo 0 A.time →
      ∀ x ∈ K, x ∈ bGe g0 k →
        ‖deriv (fun s => iteratedFDeriv ℝ m (A.coefficients k s) x) t‖ ≤ C := by
  obtain ⟨L, hL, hLU, hrange⟩ := A.fVY P hK m
  let Q := operator 2 (a0J 3) m
  have hQ := eTB (bAv 3)
    (bIO 3) m
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn (f := Q)
    (hQ.continuousOn.mono hLU)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro k t ht x hx hsource
  have heq := gFG (bAv 3)
    (bIO 3) (A.ebO k)
    isOpen_Ioo (dUg g0 k)
    (fun z hz => A.dp4 k z.1 hz.2)
    (fun z hz => A.ebM k hz.1 hz.2) m (z := (t, x)) ⟨ht, hsource⟩
  rw [heq]
  exact (hC _ (hrange k t (Ioo_subset_Icc_self ht) x hx hsource)).trans (le_max_left _ _)
theorem lQh (P : kD.{0})
    {K : Set cZ} (hK : Qj K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k t, t ∈ Icc 0 A.time →
      ∀ x ∈ K, x ∈ bGe g0 k →
        ‖iteratedFDeriv ℝ m (A.coefficients k t) x -
          iteratedFDeriv ℝ m g0.metric.jd x‖ ≤ C * t := by
  obtain ⟨C, hC, hbound⟩ := A.lQg P hK m
  refine ⟨C, hC, ?_⟩
  intro k t ht x hx hsource
  rw [← A.fV1 k m hsource]
  have h : ‖iteratedFDeriv ℝ m (A.coefficients k t) x -
      iteratedFDeriv ℝ m (A.coefficients k 0) x‖ ≤ C * |t - 0| := by
    apply lPO
      (f := fun s => iteratedFDeriv ℝ m (A.coefficients k s) x) A.af7 hC
    · exact A.is9 k m hsource
    · intro s hs
      exact A.itd k m hsource hs
    · exact fun s hs => hbound k s hs x hx hsource
    · exact ⟨le_rfl, A.af7.le⟩
    · exact ht
  simpa only [sub_zero, abs_of_nonneg ht.1] using h
end PoincareMT.nD.brj
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem fU0 (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) :
    ∀ t ∈ Ico 0 F.lifetime, (F.flow.connection t).ahW := by
  have hpair : (⟨F.flow.metric 0, F.flow.connection 0⟩ :
      Σ g : RiemannianMetric 3 cZ, aO g) =
        ⟨g0.metric, g0.connection⟩ :=
    Sigma.mk.inj_iff.mpr ⟨F.aPW, F.b6J⟩
  have oC : (F.flow.connection 0).ahW := by
    have heq := congrArg (fun p : Σ g : RiemannianMetric 3 cZ,
      aO g => p.2.ahW) hpair
    exact heq.mpr g0.bk5
  intro t ht
  let T := (t + F.lifetime) / 2
  have hT : 0 < T := by dsimp [T]; linarith [F.ayl, ht.1]
  have htT : t ≤ T := by dsimp [T]; linarith [ht.2]
  have hTF : T < F.lifetime := by dsimp [T]; linarith [ht.2]
  have hsub : Icc 0 T ⊆ Ico 0 F.lifetime :=
    fun _ hs => ⟨hs.1, hs.2.trans_lt hTF⟩
  have hne : (Icc 0 T).Nontrivial :=
    ⟨0, ⟨le_rfl, hT.le⟩, T, ⟨hT.le, le_rfl⟩, ne_of_lt hT⟩
  let G := Poincare.Geometry.bY.ad8.asr F.flow hsub ordConnected_Icc hne
  obtain ⟨B, hB, kL⟩ := F.bf1 T hT.le hTF
  obtain ⟨C, hC, ab7⟩ := prG P E0 F hT.le hTF
  have akj := wNy hT hB hC G
    (fun s hs x => (le_abs_self _).trans (kL s hs x)) oC
    (ax0 g0.s9) (dpU _)
    (jO1 _) (dT2 _)
    (fun s hs x => ((le_abs_self _).trans (ab7 s hs x)).trans
      (le_mul_of_one_le_right hC (jO1 _ x)))
  exact akj t ⟨ht.1, htT⟩
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped BigOperators
namespace PoincareMT.nD.aDt
noncomputable def eTV {n dS : ℕ}
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
    (I0 I1 : Inverse n) (gamma : Gamma n) (R1 : Raw n) (kp vp : bdU n)
    (d : Fin dS × Fin n → ℝ) (H : FH n) (A : FA n) (S : FS n) : Fin dS → ℝ :=
  cbW qS
    (flQ gamma (irL I0 qS d +
      ewl I0 I1 gamma R1 kp H A S) + irM vp A)
theorem wQT
    {X : Type*} [Qb X] {K : Set X} (hK : Qj K)
    {n dH dA dS : ℕ}
    (qH : FH n ≃L[ℝ] Qa ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] Qa ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
    {I0 I1 : X → Inverse n} {gamma : X → Gamma n} {R1 : X → Raw n}
    {kp vp : X → bdU n}
    (hI0 : Qg I0 K) (hI1 : Qg I1 K)
    (kN : ∀ i j l, Qg (fun p => gamma p i j l) K)
    (hR1 : ∀ l j k m, Qg (fun p => R1 p l j k m) K)
    (hkp : ∀ d l j k m, Qg (fun p => kp p d l j k m) K)
    (hvp : ∀ i l j k m, Qg (fun p => vp p i l j k m) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ d : Fin dS × Fin n → ℝ,
      ∀ H : FH n, ∀ A : FA n, ∀ S : FS n, ∀ ε : ℝ, 0 < ε →
        (∑ alpha : Fin dS, 2 * qS S alpha *
          eTV qS (I0 p) (I1 p) (gamma p) (R1 p)
            (kp p) (vp p) d H A S alpha) ≤
          ε * (∑ beta, d beta ^ 2) + (C / ε + C) *
            ((∑ j, qH H j ^ 2) + (∑ j, qA A j ^ 2) + (∑ j, qS S j ^ 2)) := by
  classical
  let rd : X → bdU n →ₗ[ℝ] (Fin dS → ℝ) :=
    fun p => (cbW qS).comp (flQ (gamma p))
  let LD : X → (Fin dS × Fin n → ℝ) →ₗ[ℝ] (Fin dS → ℝ) :=
    fun p => (rd p).comp (irL (I0 p) qS)
  let LH : X → FH n →ₗ[ℝ] (Fin dS → ℝ) :=
    fun p => (rd p).comp (gFC (I0 p) (I1 p) (kp p))
  let LA : X → FA n →ₗ[ℝ] (Fin dS → ℝ) := fun p =>
    (rd p).comp (cO3 (I0 p) (R1 p)) +
      (cbW qS).comp (irM (vp p))
  let LS : X → FS n →ₗ[ℝ] (Fin dS → ℝ) :=
    fun p => (rd p).comp (gFD (I0 p) (gamma p))
  obtain ⟨CL, hCL, nW⟩ := lNM hK qH qA qS LH LA LS
    (fun H alpha => flR qS
      (fun l j k m => irP kN
        (fun i l j k m => ptc hI0 hI1 hkp H i l j k m) l j k m) alpha)
    (fun A alpha => (flR qS
      (fun l j k m => irP kN
        (fun i l j k m => ptd hI0 hR1 A i l j k m) l j k m)
          alpha).add (flR qS
            (fun l j k m => wQO hvp A l j k m) alpha))
    (fun S alpha => flR qS
      (fun l j k m => irP kN
        (fun i l j k m => pte hI0 kN S i l j k m) l j k m) alpha)
  obtain ⟨CD, hCD, hderiv⟩ := pt6 hK LD
    (fun d alpha => flR qS
      (fun l j k m => irP kN
        (fun i l j k m => wQN hI0 qS d i l j k m) l j k m) alpha)
  let C := CD + CL + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun p hp d H A S ε hε => ?_⟩
  let density := (∑ j, qH H j ^ 2) + (∑ j, qA A j ^ 2) + (∑ j, qS S j ^ 2)
  have hden : 0 ≤ density := by dsimp [density]; positivity
  have hS : (∑ j, qS S j ^ 2) ≤ density := by
    dsimp only [density]
    have hH : 0 ≤ ∑ j, qH H j ^ 2 := by positivity
    have hA : 0 ≤ ∑ j, qA A j ^ 2 := by positivity
    linarith
  have hd := (hderiv p hp d).2 ε hε (fun alpha => qS S alpha)
  have hl := (nW p hp H A S).2 1 (by norm_num) (fun alpha => qS S alpha)
  simp only [one_mul, div_one] at hl
  have wR7 : CD ≤ C := by dsimp [C]; linarith
  have wR8 : CL + 1 ≤ C := by dsimp [C]; linarith
  have hdb : CD / ε * (∑ j, qS S j ^ 2) ≤ C / ε * density :=
    mul_le_mul (div_le_div_of_nonneg_right wR7 hε.le) hS
      (by positivity) (div_nonneg hC hε.le)
  have hlb : density + CL * (∑ j, qS S j ^ 2) ≤ C * density := by
    have h₁ := mul_le_mul_of_nonneg_left hS hCL
    have h₂ := mul_le_mul_of_nonneg_right wR8 hden
    nlinarith only [h₁, h₂]
  have hvalue (alpha : Fin dS) :
      eTV qS (I0 p) (I1 p) (gamma p) (R1 p)
        (kp p) (vp p) d H A S alpha =
        LD p d alpha + (LH p H alpha + LA p A alpha + LS p S alpha) := by
    simp only [eTV, ptb, LD, LH, LA, LS,
      rd, LinearMap.comp_apply, LinearMap.add_apply, Pi.add_apply, map_add]
    ring
  have apU :
      (∑ alpha : Fin dS, 2 * qS S alpha *
        eTV qS (I0 p) (I1 p) (gamma p) (R1 p)
          (kp p) (vp p) d H A S alpha) =
        (∑ alpha, 2 * qS S alpha * LD p d alpha) +
          (∑ alpha, 2 * qS S alpha * (LH p H alpha + LA p A alpha + LS p S alpha)) := by
    simp only [hvalue, mul_add, Finset.sum_add_distrib]
  rw [apU]
  change _ ≤ ε * (∑ beta, d beta ^ 2) + (C / ε + C) * density
  nlinarith only [hd, hl, hdb, hlb]
end PoincareMT.nD.aDt
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nD
noncomputable def dpZ (C : ℝ) : ℝ :=
  ((100 * C)⁻¹) ^ 3 / (8 * C * (2 * C) ^ 3)
theorem lNk {C : ℝ} (hC : 0 < C) :
    0 < dpZ C := by
  unfold dpZ
  positivity
end PoincareMT.nD
namespace PoincareMT.nJ
variable {M X : Type*} [Qb M] [Qb X]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qf (Qa ℝ (Fin 3)) X]
  [Qi (𝓡 3) ∞ M] [Qi (𝓡 3) ∞ X]
  [Qt M] [Qt X] [Ja M] [Ja X]
  [T3Space M] [T3Space X] [SecondCountableTopology M] [SecondCountableTopology X]
  [Qq M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem wTz
    {C : ℝ} (hC1 : 1 ≤ C) (hC : N.aan ≤ C)
    (hcomplete : mC g)
    (m5 : ∀ x, ∀ v : Qd (𝓡 3) x, 0 ≤ N.connection.e4 x v v)
    {o : M} (ho : o ∈ N.carrier) (hnormal : N.connection.aF o = 1)
    (h : RiemannianMetric 3 X) (D : aO h)
    (e : Qc M X)
    (hf : Qh (𝓡 3) (𝓡 3) 1 e e.source)
    (hi : Qh (𝓡 3) (𝓡 3) 1 e.symm e.target)
    (hsource : N.carrier ⊆ e.source)
    (j4 : ∀ x ∈ e.source, ∀ v : Qd (𝓡 3) x,
      h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤ 2 * g.cV x v)
    (jG : ∀ x ∈ e.source, ∀ v : Qd (𝓡 3) x,
      g.cV x v ≤ 2 * h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v))
    {y : M} (hy : y ∈ N.core) {r : ℝ} (hr : 0 < r)
    (hnew : aem h D (h.ball (e y) r) = r⁻¹ ^ 2)
    (hscalar : ∀ x ∈ h.ball (e y) r, (2 * C)⁻¹ ≤ D.aF x ∧
      D.aF x ≤ 2 * C) :
    ENNReal.ofReal (nD.dpZ C * r ^ 3) ≤
      m7 h (h.ball (e y) r) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hhC : (100 * C)⁻¹ ≤ C⁻¹ :=
    (inv_le_inv₀ (by positivity) hCpos).mpr (by linarith)
  have hh0 := hhC.trans (N.pum ho hnormal hC hC1 hy).1
  have hball : g.ball y ((100 * C)⁻¹) ⊆ e.source := by
    intro x hx
    apply hsource
    apply N.aZP y hy
    exact subset_closure (hx.trans_le (ENNReal.ofReal_le_ofReal hh0))
  have aao := h.lOs (B := 2 * C) D (e y) hr
    (by linarith) hnew hscalar
  have cQ : 2 * (100 * C)⁻¹ ≤ (2 * C)⁻¹ := by
    simp only [mul_inv_rev]
    norm_num
    linarith [inv_pos.mpr hCpos]
  have hvol := nD.jPO g h e hf hi
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    j4 jG hball (cQ.trans aao.1)
  have aZq := N.wSK hcomplete m5 ho hnormal hC hC1 hy
  have h8 : ENNReal.ofReal (2 : ℝ) ^ 3 = 8 := by norm_num
  rw [h8] at hvol
  have hnum : 8 * (nD.dpZ C * r ^ 3) ≤
      C⁻¹ * ((100 * C)⁻¹) ^ 3 := by
    have aam : 0 ≤ nD.dpZ C :=
      (nD.lNk hCpos).le
    calc
      _ ≤ 8 * (nD.dpZ C * (2 * C) ^ 3) := by
        gcongr
        exact aao.2
      _ = _ := by
        unfold nD.dpZ
        field_simp [hCpos.ne']
  apply (ENNReal.mul_le_mul_iff_right (a := (8 : ℝ≥0∞))
    (by norm_num) (by norm_num)).mp
  have isg : ENNReal.ofReal (8 : ℝ) = 8 := by norm_num
  rw [← isg]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), isg]
  exact (ENNReal.ofReal_le_ofReal hnum).trans (aZq.trans hvol)
end PoincareMT.nJ
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aaI aaI.Bootstrap abq
set_option synthInstance.maxHeartbeats 400000 in
theorem fU3 {n : ℕ}
    (g : RiemannianMetric n (Qa ℝ (Fin n))) (m : ℕ)
    (x : Qa ℝ (Fin n)) :
    ah6 (2 + m) (fun p : ℝ × Qa ℝ (Fin n) =>
      g.jd p.2) (0, x) ∈ bTS n m := by
  change ((aEy n (aR2 2 m
    (ah6 (2 + m) (fun p : ℝ × Qa ℝ (Fin n) =>
      g.jd p.2) (0, x)))).1).IsInvertible
  rw [dAb, aRi]
  convert! g.akx x
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem wRn {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (m : ℕ) (x : Qa ℝ (Fin n)) (I : Fin (4 + m) → Fin n) :
    dUc n m
      (ah6 (2 + m) (fun p : ℝ × Qa ℝ (Fin n) =>
        g.jd p.2) (0, x)) I =
      bTU D m (fun j => EuclideanSpace.basisFun (Fin n) ℝ (I j)) x := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let f := fun p : ℝ × Qa ℝ (Fin n) => g.jd p.2
  induction m generalizing x with
  | zero =>
      simp only [dUc, Nat.add_zero, aRi]
      rw [dBT D]
      rfl
  | succ m ih =>
      have hmem := fU3 g m x
      have hR := (ptz n m).contDiffAt
        ((dEk n m).mem_nhds hmem)
      have hd := (hR.differentiableAt (by simp)).hasFDerivAt.comp x
        (lNY (2 + m) f 0 x (g.afL x))
      have hscalar := (ContinuousLinearMap.proj (Fin.tail I)).hasFDerivAt.comp x hd
      have heq : (fun y => dUc n m (ah6 (2 + m) f (0, y))
          (Fin.tail I)) = bTU D m (fun j => b (Fin.tail I j)) := by
        funext y
        exact ih y (Fin.tail I)
      have wRP : fderiv ℝ
          (bTU D m (fun j => b (Fin.tail I j))) x (b (I 0)) =
          (bdv (2 + m) (dUc n m)
            (ah6 (2 + (m + 1)) f (0, x)) (b (I 0))) (Fin.tail I) := by
        have h := congrArg (fun A => A (b (I 0))) hscalar.fderiv
        change fderiv ℝ (fun y => dUc n m (ah6 (2 + m) f (0, y))
          (Fin.tail I)) x (b (I 0)) = _ at h
        rw [heq] at h
        exact h
      have hrec := ptW D b m (Fin.tail I) x (b (I 0))
      simp only [OrthonormalBasis.repr_self, PiLp.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Fin.cons_self_tail] at hrec
      change dUc n (m + 1) (ah6 (2 + (m + 1)) f (0, x)) I = _
      simp only [dUc]
      rw [← wRP, dAb,
        aRi]
      have lOf : truncate (2 + m) (ah6 (2 + (m + 1)) f (0, x)) =
          ah6 (2 + m) f (0, x) := rfl
      rw [lOf]
      dsimp only [f, Prod.fst, Prod.snd]
      simp only [ih]
      have hΓ (u v : Qa ℝ (Fin n)) :
          aKk (aax g.jd x) u v =
            aaZ g.jd x u v := rfl
      simp only [hΓ]
      change fderiv ℝ (bTU D m (fun j => b (Fin.tail I j))) x
        (b (I 0)) -
        ∑ i : Fin (4 + m), ∑ a : Fin n,
          b.repr (aaZ g.jd x (b (I 0))
            (b (Fin.tail I i))) a *
          bTU D m (fun j => b (Function.update (Fin.tail I) i a j)) x = _
      linarith
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped BigOperators
namespace PoincareMT.nD.aDt
theorem wUe
    {X : Type*} [Qb X] {K : Set X} (hK : Qj K)
    {n dH dA dS : ℕ}
    (qH : FH n ≃L[ℝ] Qa ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] Qa ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
    {I0 : X → Inverse n} {gamma : X → Gamma n} {R1 : X → Raw n}
    {vp : X → Fin n → Fin n → V n}
    (hI : Qg I0 K) (hg : Qg gamma K)
    (hR : Qg R1 K) (hv : Qg vp K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ (d : Fin dS × Fin n → ℝ)
      (H : FH n) (A : FA n) (S : FS n) (ε : ℝ), 0 < ε →
        (∑ alpha : Fin dA, 2 * qA A alpha *
          qA (gFQ qS (I0 p) (gamma p) (R1 p) (vp p) d H A S) alpha) ≤
          ε * (∑ beta, d beta ^ 2) + (C / ε + C) *
            ((∑ j, qH H j ^ 2) + (∑ j, qA A j ^ 2) + (∑ j, qS S j ^ 2)) := by
  let LD := fun p => (isk qA).comp
    (jPU qS (I0 p))
  let LH := fun p => (isk qA).comp
    (isj (I0 p) (vp p))
  let LA := fun p => (isk qA).comp
    (jPV (I0 p) (R1 p))
  let LS := fun p => (isk qA).comp
    (jPW (I0 p) (gamma p))
  have jU {f : X → FA n} (hf : Qg f K) (alpha : Fin dA) :
      Qg (fun p => isk qA (f p) alpha) K :=
    (EuclideanSpace.proj alpha).continuous.comp_continuousOn
      (qA.continuous.comp_continuousOn hf)
  obtain ⟨CD, hCD, bfd⟩ := pt6 hK LD
    (fun d alpha => jU (wUa qS hI d) alpha)
  obtain ⟨CB, hCB, a34⟩ := lNM hK qH qA qS
    LH LA LS
    (fun H alpha => jU (wUb hI hv H) alpha)
    (fun A alpha => jU (wUc hI hR A) alpha)
    (fun S alpha => jU (wUd hI hg S) alpha)
  let C := max CD (1 + CB)
  have hC : 0 ≤ C := hCD.trans (le_max_left _ _)
  refine ⟨C, hC, fun p hp d H A S ε hε => ?_⟩
  let rho := (∑ j, qH H j ^ 2) + (∑ j, qA A j ^ 2) + (∑ j, qS S j ^ 2)
  have jD : 0 ≤ rho := by dsimp only [rho]; positivity
  have ha : (∑ j, qA A j ^ 2) ≤ rho := by
    dsimp only [rho]
    have hh : 0 ≤ ∑ j, qH H j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hs : 0 ≤ ∑ j, qS S j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  have hd := (bfd p hp d).2 ε hε (fun alpha => qA A alpha)
  have hb := (a34 p hp H A S).2 1 zero_lt_one (fun alpha => qA A alpha)
  simp only [one_mul, div_one] at hb
  have hdiv : CD / ε ≤ C / ε := div_le_div_of_nonneg_right (le_max_left _ _) hε.le
  have h0 : CD / ε * (∑ j, qA A j ^ 2) ≤ C / ε * rho :=
    mul_le_mul hdiv ha (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (div_nonneg hC hε.le)
  have h1 : CB * (∑ j, qA A j ^ 2) ≤ CB * rho :=
    mul_le_mul_of_nonneg_left ha hCB
  have h2 : (1 + CB) * rho ≤ C * rho :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) jD
  simp only [gFQ, map_add, PiLp.add_apply]
  change (∑ alpha : Fin dA, 2 * qA A alpha *
    (LD p d alpha + LH p H alpha + LA p A alpha + LS p S alpha)) ≤
      ε * (∑ beta, d beta ^ 2) + (C / ε + C) * rho
  calc
    _ = (∑ alpha : Fin dA, 2 * qA A alpha * LD p d alpha) +
        ∑ alpha : Fin dA, 2 * qA A alpha *
          (LH p H alpha + LA p A alpha + LS p S alpha) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro alpha _
      ring
    _ ≤ ε * (∑ beta, d beta ^ 2) + CD / ε * (∑ j, qA A j ^ 2) +
        (rho + CB * (∑ j, qA A j ^ 2)) := add_le_add hd hb
    _ ≤ _ := by nlinarith only [h0, h1, h2]
end PoincareMT.nD.aDt
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wWh (n : ℕ)
    (isv : ∀ (M : Type u) [Qb M]
      [Qf (Qa ℝ (Fin n)) M]
      [Qi (𝓡 n) ∞ M] [Qt M] [Ja M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Qq M]
      (K : oz n M) (_reference : M),
      lPl K)
    (acC : avd.{u} n) :
    lPm.{u} n := by
  refine ⟨?_⟩
  intro M _ _ _ _ _ _ _ _ _ K reference tau ai5 gFZ
  exact pvB n M K reference tau ai5 gFZ
    (isv M K reference) acC
end PoincareMT
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem jP5 (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) (e : ahQ g0.metric)
    {S B : ℝ} (hS : 0 < S) (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B)
    {K : Set cZ} (hK : IsCompact K) (m : ℕ) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∃ a M : ℝ, 0 < a ∧ 1 ≤ M ∧ ∀ (s : ℝ) (hs : -3 < s),
      ∀ t ∈ Ico 0 S, ∀ (p : aoG e) (x : cZ),
        x ∈ K → x ∈ aoG e →
        (∀ j ≤ m, ‖iteratedFDeriv ℝ j
          (((bhG e F.flow s hs).metric t).c7
            (extChartAt (𝓡 3) p).symm) x‖ ≤ M) ∧
        (∀ v : cZ, a * ‖v‖ ^ 2 ≤
          ((bhG e F.flow s hs).metric t).c7
            (extChartAt (𝓡 3) p).symm x v v) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  obtain ⟨a, b, ha, _hb, hell⟩ :=
    fVW P F hSF hB.le kL hK
  obtain ⟨M, hM, qO⟩ :=
    jQr P E0 F hS hSF hB kL hK m
  refine ⟨a, M, ha, hM, ?_⟩
  intro s hs t ht p x hx hxU
  constructor
  · intro j hj
    rw [pvk e F.flow s hs t p j x hxU]
    exact qO j hj (aj6 e)
      (dcW e hs)
      (fun _ hy => fU6 e hs hy)
      (fun _ hy u v => jP8 e hs hy u v) t ht x hx hxU
  · intro v
    rw [pwG e F.flow s hs t p x hxU]
    exact (hell t ht x hx (amH e s)
      (fun u v => jP8 e hs hxU u v) v).1
end PoincareMT.nD
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.RiemannianMetric
variable {X : Type u} {Y : Type v} [Qb X] [Qb Y]
  [Qf (Qa ℝ (Fin 3)) X]
  [Qf (Qa ℝ (Fin 3)) Y]
  [Qi (𝓡 3) ∞ X] [Qi (𝓡 3) ∞ Y]
theorem jOI
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    {f : X → Y} (hf : Qo (𝓡 3) (𝓡 3) ∞ f)
    (d7 : ∀ x (v : Qd (𝓡 3) x),
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ g.inner x v v) (x y : X) :
    h.edist (f x) (f y) ≤ g.edist x y := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  obtain ⟨γ, hγ0, hγ1, hγ, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hb
  have hd := M36.eTF g h
    (U := univ) (fun z _ => hf z) (fun z _ => d7 z) zero_le_one hγ
    (subset_univ _)
  rw [hγ0, hγ1] at hd
  exact hd.trans uj.le
theorem gE9 [RegularSpace X]
    (g : RiemannianMetric 3 X) {p x : X} {a r R : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hR : a + r < R) (hx : x ∈ g.ball p a) :
    closure (g.ball x r) ⊆ g.ball p R := by
  have hc : IsClosed {y : X | g.edist x y ≤ ENNReal.ofReal r} :=
    isClosed_Iic.preimage ((M36.cnk g).comp
      (continuous_const.prodMk continuous_id))
  have hcl : closure (g.ball x r) ⊆ {y : X | g.edist x y ≤ ENNReal.ofReal r} :=
    closure_minimal (fun y (hy : y ∈ g.ball x r) =>
      show g.edist x y ≤ ENNReal.ofReal r from hy.le) hc
  intro y hy
  calc
    g.edist p y ≤ g.edist p x + g.edist x y := M36.cuN g p x y
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal r := add_le_add hx.le (hcl hy)
    _ = ENNReal.ofReal (a + r) := (ENNReal.ofReal_add ha hr).symm
    _ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hR
end PoincareMT.RiemannianMetric
namespace PoincareMT.rH
variable {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
theorem wKs
    {J : Set ℝ} (F : bY 3 M J)
    (e : Qx (𝓡 3) (𝓡 3) (Qa ℝ (Fin 3)) M ∞)
    (t : ℝ) (p : (⟨e.target, e.open_target⟩ : Opens M)) (r : ℝ)
    (hcompact : Qj (closure ((F.metric t).ball p.1 r)))
    (lU : closure ((F.metric t).ball p.1 r) ⊆ e.target) :
    Qj (closure (((dTZ F e).metric t).ball p r)) := by
  let U : Opens M := ⟨e.target, e.open_target⟩
  have hc : Qj ((Subtype.val : U → M) ⁻¹' closure ((F.metric t).ball p.1 r)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hcompact (by
      rw [Subtype.range_coe]
      exact lU)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_closure.preimage continuous_subtype_val)
  intro x hx
  apply subset_closure
  exact (((dTZ F e).metric t).jOI
    (F.metric t) (f := Subtype.val) contMDiff_subtype_val
    (fun _ _ => le_rfl) p x).trans_lt hx
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.rH
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
theorem wKo (k d m : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : RiemannianMetric 3 E) (D : aO g)
      (T : r6 3 E k), vX T →
      ∀ x : E, ∀ rho : ℝ, 0 ≤ rho →
      (∀ l ≤ d, ∀ a b c : Fin 3,
        ‖iteratedFDeriv ℝ l (cBP g a b c) x‖ ≤ G) →
      (∀ l ≤ d, ∀ a : Fin k → Fin 3,
        ‖iteratedFDeriv ℝ l (aXp T a) x‖ ≤ rho) →
      ∀ j : ℕ, j + m ≤ d → ∀ a : Fin (k + m) → Fin 3,
        ‖iteratedFDeriv ℝ j
          (aXp (D.aaC T m) a) x‖ ≤
            C * rho := by
  classical
  induction m with
  | zero =>
      refine ⟨1, by norm_num, ?_⟩
      intro g D T hT x rho jD bTP hbase j hj a
      simpa only [aO.aaC, one_mul] using
        hbase j (by omega) a
  | succ m ih =>
      obtain ⟨C, hC, hbound⟩ := ih
      let A := C * (1 + (k + m : ℕ) * 3 * (2 : ℝ) ^ d * G)
      have hA : 0 < A := by dsimp [A]; positivity
      refine ⟨A, hA, ?_⟩
      intro g D T hT x rho jD bTP hbase j hj a
      let Tm := D.aaC T m
      have hTm : vX Tm :=
        D.bdw hT m
      have nW (l : ℕ) (hl : l + m ≤ d) (b : Fin (k + m) → Fin 3) :
          ‖iteratedFDeriv ℝ l (aXp Tm b) x‖ ≤ C * rho :=
        hbound g D T hT x rho jD bTP hbase l hl b
      have ad7 (b c f : Fin 3) (v : Fin (k + m) → Fin 3) :
          ‖iteratedFDeriv ℝ j (fun y => cBP g b c f y *
            aXp Tm v y) x‖ ≤ (2 : ℝ) ^ d * G * (C * rho) := by
        have h := lLF
          (ewa g b c f).contDiffAt
          (cSY hTm v).contDiffAt j hG
          (mul_nonneg hC.le jD)
          (fun l hl => bTP l (by omega) b c f)
          (fun l hl => nW l (by omega) v)
        simp only [smul_eq_mul] at h
        apply h.trans
        gcongr
        · norm_num
        · omega
      have hderiv : ‖iteratedFDeriv ℝ j (fun y =>
          fderiv ℝ (aXp Tm (fun i => a i.succ)) y (e (a 0))) x‖ ≤
            C * rho := by
        have h := norm_iteratedFDeriv_clm_apply_const (x := x)
          ((cSY hTm (fun i => a i.succ)).contDiffAt.fderiv_right
            (m := ∞) (by simp)) (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
          (c := e (a 0))
        simp only [(e).norm_eq_one, one_mul, norm_iteratedFDeriv_fderiv] at h
        exact h.trans (nW (j + 1) (by omega) _)
      let H (i : Fin (k + m)) (b : Fin 3) (y : E) :=
        cBP g b (a 0) (a i.succ) y *
          aXp Tm (Function.update (fun l => a l.succ) i b) y
      have hH (i : Fin (k + m)) (b : Fin 3) : Qw ℝ ∞ (H i b) x :=
        (ewa g b (a 0) (a i.succ)).contDiffAt.mul
          (cSY hTm _).contDiffAt
      have hsum : ‖iteratedFDeriv ℝ j (fun y => ∑ i, ∑ b, H i b y) x‖ ≤
          (k + m : ℕ) * 3 * ((2 : ℝ) ^ d * G * (C * rho)) := by
        calc
          _ ≤ ∑ i : Fin (k + m), ‖iteratedFDeriv ℝ j (fun y => ∑ b, H i b y) x‖ :=
            cJz _ (fun i => ContDiffAt.sum (fun b _ => hH i b)) j
          _ ≤ ∑ i : Fin (k + m), ∑ b : Fin 3, ‖iteratedFDeriv ℝ j (H i b) x‖ :=
            Finset.sum_le_sum (fun i _ => cJz _ (hH i) j)
          _ ≤ ∑ _i : Fin (k + m), ∑ _b : Fin 3, (2 : ℝ) ^ d * G * (C * rho) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun b _ =>
              ad7 b (a 0) (a i.succ) _))
          _ = _ := by simp; ring
      have heq : aXp (D.aaC T (m + 1)) a =
          fun y => fderiv ℝ (aXp Tm (fun i => a i.succ)) y (e (a 0)) -
            ∑ i, ∑ b, H i b y :=
        funext (iqJ D hTm a)
      have hds : Qw ℝ ∞ (fun y =>
          fderiv ℝ (aXp Tm (fun i => a i.succ)) y (e (a 0))) x :=
        ((cSY hTm _).contDiffAt.fderiv_right
          (m := ∞) (by simp)).clm_apply contDiffAt_const
      have hss : Qw ℝ ∞ (fun y => ∑ i, ∑ b, H i b y) x :=
        ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun b _ => hH i b))
      rw [heq, fun_iteratedFDeriv_sub_apply
        (hds.of_le (by exact_mod_cast le_top)) (hss.of_le (by exact_mod_cast le_top))]
      exact (norm_sub_le _ _).trans ((add_le_add hderiv hsum).trans_eq (by dsimp [A]; ring))
theorem wKp {k : ℕ}
    (g : RiemannianMetric 3 E) (T : r6 3 E k) (x : E)
    {a rho : ℝ} (ha : 0 < a) (jD : 0 ≤ rho)
    (hell : ∀ v : E, a * ‖v‖ ^ 2 ≤ g.inner x v v)
    (hT : ∃ A : MultilinearMap ℝ (fun _ : Fin k => E) ℝ, ∀ v, T x v = A v)
    (hcoeff : ∀ b : Fin k → Fin 3, |aXp T b x| ≤ rho) :
    g.acp T x ≤
      (Real.sqrt ((3 : ℝ) ^ k) * (3 : ℝ) ^ k * (1 + 1 / a) ^ k) * rho := by
  classical
  let L := 1 + 1 / a
  have hL : 0 < L := by dsimp [L]; positivity
  have wKq (v : E) (hv : g.inner x v v = 1) : ‖v‖ ≤ L := by
    have hsq : ‖v‖ ^ 2 ≤ 1 / a := by
      apply (le_div_iff₀ ha).mpr
      have h := hell v
      rw [hv] at h
      nlinarith only [h]
    dsimp [L]
    nlinarith only [hsq, sq_nonneg (‖v‖ - 1 / 2)]
  obtain ⟨A, hA⟩ := hT
  let b := g.orthonormalBasis x
  let A0 := (3 : ℝ) ^ k * L ^ k
  have hA0 : 0 ≤ A0 := by dsimp [A0]; positivity
  have hunit (i : Fin (Module.finrank ℝ (Qd (𝓡 3) x))) :
      g.inner x (b i) (b i) = 1 := by
    let : Bundle.RiemannianBundle (Qd (𝓡 3) : E → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
  have xO (c : Fin k → Fin (Module.finrank ℝ (Qd (𝓡 3) x))) :
      |T x (fun i => b (c i))| ≤ A0 * rho := by
    rw [hA]
    exact lLD A jD hL.le
      (fun c => by simpa only [aXp, hA] using hcoeff c)
      _ (fun i => wKq _ (hunit (c i)))
  have hdim : Module.finrank ℝ (Qd (𝓡 3) x) = 3 := by
    simp [TangentSpace]
  have hsq : (∑ c : Fin k → Fin (Module.finrank ℝ (Qd (𝓡 3) x)),
      (T x (fun i => b (c i))) ^ 2) ≤ (3 : ℝ) ^ k * (A0 * rho) ^ 2 := by
    calc
      _ ≤ ∑ _c : Fin k → Fin (Module.finrank ℝ (Qd (𝓡 3) x)),
          (A0 * rho) ^ 2 := by
        apply Finset.sum_le_sum
        intro c _
        simpa only [← pow_two, sq_abs] using
          mul_self_le_mul_self (abs_nonneg _) (xO c)
      _ = _ := by simp [hdim]
  change Real.sqrt _ ≤ _
  apply (Real.sqrt_le_sqrt hsq).trans_eq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg hA0 jD)]
  dsimp [A0, L]
  ring
theorem pql (k m : ℕ) {a G : ℝ}
    (ha : 0 < a) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : RiemannianMetric 3 E) (D : aO g)
      (T : r6 3 E k), vX T →
      ∀ x : E, ∀ rho : ℝ, 0 ≤ rho →
      (∀ v : E, a * ‖v‖ ^ 2 ≤ g.inner x v v) →
      (∀ l ≤ m, ∀ b c d : Fin 3,
        ‖iteratedFDeriv ℝ l (cBP g b c d) x‖ ≤ G) →
      (∀ l ≤ m, ∀ b : Fin k → Fin 3,
        ‖iteratedFDeriv ℝ l (aXp T b) x‖ ≤ rho) →
      g.acp (D.aaC T m) x ≤ C * rho := by
  obtain ⟨C, hC, hbound⟩ := wKo k m m hG
  let N := Real.sqrt ((3 : ℝ) ^ (k + m)) * (3 : ℝ) ^ (k + m) * (1 + 1 / a) ^ (k + m)
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨N * C, mul_pos hN hC, ?_⟩
  intro g D T hT x rho jD hell bTP hbase
  have hTm := D.bdw hT m
  have hc (b : Fin (k + m) → Fin 3) :
      |aXp (D.aaC T m) b x| ≤ C * rho := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      hbound g D T hT x rho jD bTP hbase 0 (by omega) b
  exact (wKp g _ x ha (mul_nonneg hC.le jD)
    hell (hTm.1 x) hc).trans_eq (by dsimp [N]; ring)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
variable {n : ℕ} {M N : Type*}
  [Qb M] [Qf (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M] [T2Space M]
  [Qb N] [Qf (Qa ℝ (Fin n)) N]
  [Qi (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem gFa
    (D : aO g) (D' : aO h) {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : Qh (𝓡 n) (𝓡 n) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    {Q : ℝ} (hQ : 0 < Q)
    (d7 : ∀ y ∈ U, ∀ v w : Qd (𝓡 n) y,
      h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w) =
        Q * g.inner y v w) {x : M} (hx : x ∈ U) :
    D'.iQ (f x) = D.iQ x / Q := by
  let DQ := byK g D Q hQ
  have hm (y : M) (hy : y ∈ U) (v w : Qd (𝓡 n) y) :
      (aEY g Q hQ).inner y v w =
        h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w) :=
    (dpM g Q hQ y v w).trans (d7 y hy v w).symm
  have hnorm := DQ.ckG D' hU hf hinv hm 0 hx
  simp only [aO.aXU] at hnorm
  rw [← hnorm]
  exact M13.b4W g (aEY g Q hQ)
    (Diffeomorph.refl (𝓡 n) M ∞) Q hQ (c2z hQ) D DQ x
theorem wKt
    (D : aO g) (D' : aO h) {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : Qh (𝓡 n) (𝓡 n) ∞ f U)
    {Q : ℝ} (hQ : 0 < Q)
    (d7 : ∀ y ∈ U, ∀ v w : Qd (𝓡 n) y,
      h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w) =
        Q * g.inner y v w) {x : M} (hx : x ∈ U)
    (u v : Qd (𝓡 n) x) :
    D'.oH (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
      (mfderiv (𝓡 n) (𝓡 n) f x v) = D.oH x u v / Q := by
  let DQ := byK g D Q hQ
  have hm (y : M) (hy : y ∈ U) (v w : Qd (𝓡 n) y) :
      (aEY g Q hQ).inner y v w =
        h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w) :=
    (dpM g Q hQ y v w).trans (d7 y hy v w).symm
  have adi : DQ.oH x u v =
      D'.oH (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
        (mfderiv (𝓡 n) (𝓡 n) f x v) := by
    simp only [aO.oH,
      DQ.bdj D' hU hf hm hx, hm x hx]
  rw [← adi]
  simpa only [Diffeomorph.coe_refl, id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using
    M13.dkO g (aEY g Q hQ)
      (Diffeomorph.refl (𝓡 n) M ∞) Q hQ (c2z hQ) D DQ x u v
section wKu
variable {X Y : Type*} [Qb X] [Qb Y]
  [Qf (Qa ℝ (Fin 3)) X]
  [Qf (Qa ℝ (Fin 3)) Y]
  [Qi (𝓡 3) ∞ X] [Qi (𝓡 3) ∞ Y] [T2Space X] [T2Space Y]
theorem wJ9
    {gX : RiemannianMetric 3 X} {gY : RiemannianMetric 3 Y}
    (D : aO gX) (D' : aO gY) {f : X → Y} {V : Set X}
    (hV : IsOpen V) (hf : Qh (𝓡 3) (𝓡 3) ∞ f V)
    (hinv : ∀ y ∈ V, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    {Q : ℝ} (hQ : 0 < Q)
    (d7 : ∀ y ∈ V, ∀ v w : Qd (𝓡 3) y,
      gY.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w) =
        Q * gX.inner y v w) {x : X} (hx : x ∈ V) (C : ℝ)
    (u v : Qd (𝓡 3) x) (horth : aO.afl gX x u v)
    (aby : D.oH x u v < C⁻¹ * D.aF x) :
    ∃ p q : Qd (𝓡 3) (f x), aO.afl gY (f x) p q ∧
      D'.oH (f x) p q < C⁻¹ * D'.aF (f x) := by
  apply wJS D' (f x) C
    (mfderiv (𝓡 3) (𝓡 3) f x u) (mfderiv (𝓡 3) (𝓡 3) f x v)
  · rw [d7 x hx, d7 x hx, d7 x hx, horth.1, horth.2.1, horth.2.2]
    simpa only [mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] using mul_pos hQ hQ
  · rw [wKt D D' hV hf hQ d7 hx,
      lLy D D' hV hf hinv hQ d7 hx, ← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right hQ).mpr aby
end wKu
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
noncomputable def wKr (theta : aZ) (s : ℝ) :
    Qx (𝓡 3) IC E e8 ∞ where
  toFun := aw9 theta s
  invFun z := aqK.symm ((chartAt E₂ theta) z.1, z.2 - s)
  source := univ
  target := (chartAt E₂ theta).source ×ˢ univ
  map_source' p _ := ⟨(chartAt E₂ theta).map_target (by
    rw [gEV]; exact mem_univ _), mem_univ _⟩
  map_target' _ _ := mem_univ _
  left_inv' p _ := by
    have hp : aDs p ∈ (chartAt E₂ theta).target := by
      rw [gEV]
      exact mem_univ _
    simp only [aw9, (chartAt E₂ theta).right_inv hp, add_sub_cancel_right]
    exact aqK.symm_apply_apply p
  right_inv' z hz := by
    change ((chartAt E₂ theta).symm
      (aqK (aqK.symm
        ((chartAt E₂ theta) z.1, z.2 - s))).1,
      (aqK (aqK.symm
        ((chartAt E₂ theta) z.1, z.2 - s))).2 + s) = z
    rw [aqK.apply_symm_apply]
    simp only [(chartAt E₂ theta).left_inv hz.1, sub_add_cancel]
  open_source := isOpen_univ
  open_target := (chartAt E₂ theta).open_source.prod isOpen_univ
  contMDiffOn_toFun := (dcx theta s).contMDiffOn
  contMDiffOn_invFun := by
    intro z hz
    have hc := contMDiffAt_of_mem_maximalAtlas (I := 𝓡 2) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas theta) hz.1
    have fO : Jb IC (𝓡 2) ∞
        (fun q : e8 => (chartAt E₂ theta) q.1) z :=
      hc.comp z contMDiffAt_fst
    have kJ : Jb IC 𝓘(ℝ, ℝ) ∞
        (fun q : e8 => q.2 - s) z :=
      contMDiffAt_snd.sub contMDiffAt_const
    exact (aqK.symm.contDiff.contMDiff.contMDiffAt.comp z
      ((contMDiffAt_prod_module_iff _).mpr ⟨fO, kJ⟩)).contMDiffWithinAt
noncomputable def jOi {length : ℝ} {center : cZ}
    (N : ah5 length center) :
    Qx IC (𝓡 3) amy cZ ∞ where
  toFun := N.coordinate
  invFun := N.inverse
  source := univ ×ˢ Ioo (-length) length
  target := N.carrier
  map_source' _ hz := N.baW ▸ mem_image_of_mem N.coordinate hz
  map_target' x hx := ⟨mem_univ _, N.inverse_domain x hx⟩
  left_inv' _ hz := N.aZ1 hz
  right_inv' _ hx := N.aZ2 hx
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := N.rO
  contMDiffOn_toFun := N.av5
  contMDiffOn_invFun := N.yF
noncomputable def dpP {length : ℝ} {center : cZ}
    (N : ah5 length center) (theta : aZ) (s : ℝ) :
    Qx (𝓡 3) (𝓡 3) E cZ ∞ :=
  (wKr theta s).trans (jOi N)
theorem lLO {length : ℝ} {center : cZ}
    (N : ah5 length center) (theta : aZ) (s : ℝ) (p : E) :
    p ∈ (dpP N theta s).source ↔
      ahr p + s ∈ Ioo (-length) length := by
  change (p ∈ univ ∧ aw9 theta s p ∈ univ ×ˢ Ioo (-length) length) ↔ _
  simp only [mem_univ, mem_prod, true_and, aw9]
theorem wIe {length : ℝ} {center : cZ}
    (N : ah5 length center) (theta : aZ) (s : ℝ) :
    dpP N theta s 0 = N.coordinate (theta, s) := by
  change N.coordinate (aw9 theta s 0) = _
  rw [dTs]
theorem ppN {length : ℝ} {center : cZ}
    (N : ah5 length center) (theta : aZ) (s : ℝ)
    (g : RiemannianMetric 3 cZ) {p : E}
    (hp : p ∈ (dpP N theta s).source) :
    g.c7 (dpP N theta s) p =
      amj (oP g N.coordinate) theta s p := by
  have hz : aw9 theta s p ∈ univ ×ˢ Ioo (-length) length := hp.2
  have hN := (N.av5.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)).mdifferentiableAt (by simp)
  have hL := (dcx theta s p).mdifferentiableAt (by simp)
  have hd (v : E) :
      mfderiv (𝓡 3) (𝓡 3) (dpP N theta s) p v =
        mfderiv IC (𝓡 3) N.coordinate (aw9 theta s p)
          (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm
            (aDs p) (aDs v),
            ahr v) := by
    change mfderiv (𝓡 3) (𝓡 3) (N.coordinate ∘ aw9 theta s) p v = _
    rw [mfderiv_comp p hN hL]
    change mfderiv IC (𝓡 3) N.coordinate (aw9 theta s p)
      (mfderiv (𝓡 3) IC (aw9 theta s) p v) = _
    rw [cJh]
  apply cg4
  intro i j
  rw [amj, bMn]
  have jU : aqK p + (0, s) =
      (aDs p, ahr p + s) := by
    exact Prod.ext (add_zero _) rfl
  rw [jU]
  change g.inner (dpP N theta s p)
      (mfderiv (𝓡 3) (𝓡 3) (dpP N theta s) p
        (EuclideanSpace.basisFun (Fin 3) ℝ i))
      (mfderiv (𝓡 3) (𝓡 3) (dpP N theta s) p
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) = _
  rw [hd, hd]
  have hP (k : Fin 3) : aDs (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      (oK k).1 := congrArg Prod.fst (b1T k)
  simp only [vh, oP,
    bXy, hP]
  rfl
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
theorem wKv (P : aqZ.{u})
    (n m : ℕ) {K H r a b Z : ℝ} (hK : 0 < K) (hH : 0 < H) (hr : 0 < r)
    (ha : 0 < a) (hb : 0 ≤ b) (hZ : 1 ≤ Z) :
    ∃ B L : ℝ, 1 ≤ B ∧ 0 ≤ L ∧
      ∀ (M : Type u) [Qb M]
        [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
        [T2Space M] [SecondCountableTopology M],
      ∀ {T : ℝ}, 0 < T → T ≤ H → ∀ (F : bY n M (Icc 0 T)),
      (∀ t ∈ Icc 0 T, ∀ x : M, (F.connection t).iQ x ≤ K) →
      (∀ j ≤ m, ∀ x : M, (F.connection 0).aah j x ≤ K) →
      ∀ {U : Set (Qa ℝ (Fin n))}, IsOpen U →
      ∀ {e : Qa ℝ (Fin n) → M}, Qh (𝓡 n) (𝓡 n) ∞ e U →
      (∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible) →
      (∀ x ∈ U, Qj (closure ((F.metric 0).ball (e x) r))) →
      (∀ x ∈ U, ∀ v, a * ‖v‖ ^ 2 ≤ (F.metric 0).c7 e x v v) →
      (∀ x ∈ U, ∀ v, (F.metric 0).c7 e x v v ≤ b * ‖v‖ ^ 2) →
      (∀ x ∈ U, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j ((F.metric 0).c7 e) x‖ ≤ Z) →
      ∀ j ≤ m, ∀ x ∈ U,
        (∀ t ∈ Icc 0 T,
          ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x‖ ≤ B) ∧
        (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
          ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x -
            iteratedFDeriv ℝ j ((F.metric s).c7 e) x‖ ≤ L * |t - s|) := by
  obtain ⟨D, hD, hderiv⟩ := wKm P n m hK hH hr
  have ha' : 0 < a * Real.exp (-2 * (n : ℝ) * K * H) := mul_pos ha (Real.exp_pos _)
  have hb' : 0 ≤ b * Real.exp (2 * (n : ℝ) * K * H) := mul_nonneg hb (Real.exp_pos _).le
  obtain ⟨B, L, hB, hL, hbound⟩ := wKy n m
    (fun _ => D) (fun _ => hD.le) ha' hb' hZ hH.le
  refine ⟨B, L, hB, hL, ?_⟩
  intro M _ _ _ _ _ T hT hTH F kq z5 U hU e he hi hcompact jG j4 qO
  apply hbound hT F (by simpa only [sub_zero] using hTH) hU he hi
  · intro t ht x hx v
    exact (pqH P hTH hK.le ha F kq e
      (jG x hx) (j4 x hx) ht v).1
  · intro t ht x hx v
    exact (pqH P hTH hK.le ha F kq e
      (jG x hx) (j4 x hx) ht v).2
  · intro t ht x hx j hj
    exact hderiv M hT hTH F kq z5 (e x) (hcompact x hx) j hj t ht
  · exact qO
end PoincareMT.rH
end
section
set_option maxSynthPendingDepth 16
open Set
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.rH
open M36 aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable local instance afbt :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afbu :
    Qk ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afbv :
    Qe (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afbw :
    Qk ℝ (afh 3) := Prod.normedSpace
theorem wKA (m : ℕ) {a : ℝ} (ha : 0 < a) (Z : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : RiemannianMetric 3 E) (D : aO g) (x : E),
      (∀ v : E, a * ‖v‖ ^ 2 ≤ g.inner x v v) →
      (∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j g.jd x‖ ≤ Z) →
      ∀ j ≤ m, ∀ b : Fin 4 → Fin 3,
        ‖iteratedFDeriv ℝ j (aXp D.wX b) x‖ ≤ C := by
  classical
  let : FiniteDimensional ℝ (aaT 3) := by infer_instance
  let : FiniteDimensional ℝ (E →L[ℝ] aaT 3) := by infer_instance
  let : FiniteDimensional ℝ (E →L[ℝ] E →L[ℝ] aaT 3) := by infer_instance
  let : FiniteDimensional ℝ (afh 3) := by infer_instance
  let : ProperSpace (afh 3) := FiniteDimensional.proper ℝ (afh 3)
  let K : Set (afh 3) := {J | ‖J‖ ≤ Z ∧ ∀ v : E, a * ‖v‖ ^ 2 ≤ J.1 v v}
  have hK : Qj K := by
    apply Metric.isCompact_iff_isClosed_bounded.mpr
    constructor
    · apply (isClosed_le continuous_norm continuous_const).inter
      change IsClosed {J : afh 3 | ∀ v : E, a * ‖v‖ ^ 2 ≤ J.1 v v}
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro v
      exact isClosed_le continuous_const
        ((continuous_fst.clm_apply continuous_const).clm_apply continuous_const)
    · exact isBounded_iff_forall_norm_le.mpr ⟨Z, fun _ hJ => hJ.1⟩
  let f (b : Fin 4 → Fin 3) (J : afh 3) : ℝ :=
    aY3 J (e (b 0)) (e (b 1)) (e (b 2)) (e (b 3))
  have hf (b : Fin 4 → Fin 3) (J : afh 3) (hJ : J ∈ K) :
      Qw ℝ ∞ (f b) J :=
    d8l (aF4.bu6 ha hJ.2)
      _ _ _ _
  choose A hA aUl using fun b : Fin 4 → Fin 3 =>
    eSA hK (hf b) m
  let A0 := 1 + ∑ b : Fin 4 → Fin 3, A b
  have hA0 : 0 ≤ A0 := by
    apply add_nonneg zero_le_one
    exact Finset.sum_nonneg (fun b _ => zero_le_one.trans (hA b))
  have hAA (b : Fin 4 → Fin 3) : A b ≤ A0 := by
    have h := Finset.single_le_sum (fun c _ => zero_le_one.trans (hA c))
      (Finset.mem_univ b)
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  let B := max Z 1
  have hB : 1 ≤ B := le_max_right _ _
  refine ⟨(m.factorial : ℝ) * A0 * B ^ m, by positivity, ?_⟩
  intro g D x hell qO j hj b
  have hg := g.afL x
  have nQ : Qw ℝ ∞ (aax g.jd) x :=
    c2A hg
  have hJ : aax g.jd x ∈ K := by
    refine ⟨?_, hell⟩
    simpa only [norm_iteratedFDeriv_zero] using
      jN6 (m := 0) hg (fun l hl => qO l (by omega))
  have wKB (l : ℕ) (hl : l ≤ m) :
      ‖iteratedFDeriv ℝ l (aax g.jd) x‖ ≤ B :=
    (jN6 hg (fun q hq => qO q (by omega))).trans
      (le_max_left _ _)
  have heq : aXp D.wX b =
      f b ∘ aax g.jd := by
    funext y
    exact (dBT D y (e (b 0)) (e (b 1)) (e (b 2)) (e (b 3))).symm
  rw [heq]
  apply (fTe nQ (hf b _ hJ) j hB
    (fun l hl => (aUl b l (hl.trans hj) _ hJ).trans (hAA b))
    (fun l _ hl => wKB l (hl.trans hj))).trans
  gcongr
end PoincareMT.rH
end
section
open scoped Manifold ContDiff BigOperators Topology
namespace PoincareMT.rH
open M36
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
theorem lMh (t : ℝ) (theta : aZ) (p : V) :
    ab6 t (chartAt E₂ theta) p =
      Matrix.diagonal ![(1 - t) * bv8 p,
        (1 - t) * bv8 p, 1] := by
  ext i j
  change 2 * (1 - t) * inner ℝ (E := E₃)
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
        ((chartAt E₂ theta).symm p.1)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm p.1
          (oK i).1))
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
        ((chartAt E₂ theta).symm p.1)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm p.1
          (oK j).1)) +
      (oK i).2 * (oK j).2 = _
  rw [gmu]
  fin_cases i <;> fin_cases j <;>
    simp [oK, Matrix.diagonal, bv8,
      EuclideanSpace.basisFun, EuclideanSpace.inner_single_left] <;> ring
theorem jOB (t : ℝ) (theta : aZ) (p : V)
    (i j : Fin 3) :
    ab6 t (chartAt E₂ theta) p i j =
      (1 - t) * bv8 p * byM i j +
        (oK i).2 * (oK j).2 := by
  rw [lMh]
  fin_cases i <;> fin_cases j <;>
    simp [byM, oK, Matrix.diagonal,
      EuclideanSpace.basisFun, EuclideanSpace.inner_single_left]
theorem fUV (t : ℝ) (theta : aZ)
    (i j : Fin 3) :
    Qs ℝ ∞ (fun p => ab6 t (chartAt E₂ theta) p i j) := by
  simp only [jOB]
  exact ((contDiff_const.mul iqK).mul contDiff_const).add
    contDiff_const
theorem lMi (t : ℝ) (theta : aZ) (p w : V)
    (i j : Fin 3) :
    fderiv ℝ (fun q => ab6 t (chartAt E₂ theta) q i j) p w =
      (1 - t) * ((-128 / (‖p.1‖ ^ 2 + 4) ^ 3) * inner ℝ p.1 w.1 *
        byM i j) := by
  have heq : (fun q => ab6 t (chartAt E₂ theta) q i j) =
      fun q => (1 - t) * (bv8 q * byM i j) +
        (oK i).2 * (oK j).2 := by
    funext q
    rw [jOB]
    ring
  have hd := (((jOa p).mul_const
    (byM i j)).const_mul (1 - t)).add_const
      ((oK i).2 * (oK j).2)
  rw [heq]
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    congrArg (fun L : V →L[ℝ] ℝ => L w) hd.fderiv
theorem gE5 {t : ℝ} (ht : t < 1)
    (theta : aZ) (p : V) :
    (ab6 t (chartAt E₂ theta) p)⁻¹ =
      Matrix.diagonal ![((1 - t) * bv8 p)⁻¹,
        ((1 - t) * bv8 p)⁻¹, 1] := by
  have htime : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
  have aaW : bv8 p ≠ 0 := by
    unfold bv8
    positivity
  apply Matrix.inv_eq_left_inv
  rw [lMh, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, htime, aaW, mul_assoc]
set_option maxHeartbeats 800000 in
theorem pqD {t : ℝ} (ht : t < 1)
    (theta : aZ) (p : V) (a b d : Fin 3) :
    akc t (chartAt E₂ theta) p a b d =
      akc 0 (chartAt E₂ theta) p a b d := by
  have hne : ‖p.1‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  have htime : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
  rw [fUM]
  unfold akc
  simp only [gE5 ht, lMi]
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp [Matrix.diagonal, bv8,
      c2B, ebi, byM,
      oK, EuclideanSpace.basisFun, real_inner_comm] <;>
    field_simp [hne, htime] <;> ring
theorem wJZ {t : ℝ} (ht : t < 1)
    (theta : aZ) {r : ℕ} (T : V → (Fin r → Fin 3) → ℝ) :
    awk t (chartAt E₂ theta) T =
      awk 0 (chartAt E₂ theta) T := by
  funext p a
  simp only [awk, pqD ht]
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
noncomputable local instance afaB : Qe Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afaC : Qk ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
theorem pqo
    {ι : Type*} {l : Filter ι} (g : RiemannianMetric 3 E) (D : aO g)
    {B : ι → E → Bilin} {U K : Set E}
    (h : aCh B g.jd l U)
    (hK : Qj K) (hKU : K ⊆ U) (m : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ bound : ℝ, bound < epsilon ∧ ∀ᶠ i in l, ∀ x ∈ K,
      aYV g D (fun y v => B i y (v 0) (v 1)) m x ≤ bound := by
  obtain ⟨C, hC, hbound⟩ := M36.jOd g D hK m
  let rho := Real.sqrt (epsilon / (2 * C))
  have jD : 0 < rho := Real.sqrt_pos.mpr (div_pos hepsilon (by positivity))
  have ePk : C * rho ^ 2 = epsilon / 2 := by
    rw [Real.sq_sqrt (le_of_lt (div_pos hepsilon (by positivity)))]
    field_simp
  obtain ⟨V, hV, hKV, hVU⟩ := exists_compact_between hK h.isOpen hKU
  have hs : ∀ᶠ i in l, Qm ℝ ∞ (B i) (interior V) := by
    filter_upwards [h.bMy V hV hVU] with i hi
    exact fun x hx => (hi x (interior_subset hx)).contDiffWithinAt
  have qO : ∀ᶠ i in l, ∀ j : Fin (m + 1), ∀ x ∈ K,
      dist (iteratedFDeriv ℝ (j : ℕ) g.jd x)
        (iteratedFDeriv ℝ (j : ℕ) (B i) x) < rho := by
    rw [eventually_all]
    intro j
    exact Metric.tendstoUniformlyOn_iff.mp (h.aX1 j K hK hKU) rho jD
  refine ⟨epsilon / 2, half_lt_self hepsilon, ?_⟩
  filter_upwards [hs, qO] with i his hij
  intro x hx
  rw [← ePk]
  apply hbound (interior V) isOpen_interior hKV (B i) his rho jD.le x hx
  intro j hj
  have hb := his.contDiffAt (isOpen_interior.mem_nhds (hKV hx))
  have hg := g.afL x
  rw [iteratedFDeriv_sub_apply
    (hb.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top))]
  simpa only [dist_eq_norm, norm_sub_rev] using
    (hij ⟨j, Nat.lt_succ_of_le hj⟩ x hx).le
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
theorem jAs (F : kW.{u}) {s t : ℝ}
    (hs : s ∈ F.vO) (ht : t ∈ F.vO) (hst : s ≤ t)
    [Nonempty (F.slice t).carrier] : Nonempty (F.slice s).carrier := by
  by_contra h
  let hempty : IsEmpty (F.slice s).carrier := ⟨fun x => h ⟨x⟩⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty (F.slice t).carrier)
  exact (F.bMs s t hs ht hst hempty).false x
theorem icX (F : kW.{u})
    {T : ℝ} (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (L s : ℝ) (hs : s < T) :
    ∃ t ∈ Ioo s T, ∃ x : (F.slice t).carrier, L < (F.connection t).iQ x := by
  classical
  have hdomain := F.aiI hT
  have hnonneg := F.ao7 hdomain
  have hpos : 0 < T := lt_of_le_of_ne hnonneg (by
    intro hzero
    exact F.cAv (hzero ▸ hT))
  have hprefix : Icc 0 T ⊆ F.vO := F.aJc.out F.zero_mem hdomain
  let times := insert 0 (F.lG ∩ Ioo 0 T)
  have hfinite : times.Finite :=
    ((F.chl isCompact_Icc hprefix).subset
      (inter_subset_inter_right _ Ioo_subset_Icc_self)).insert 0
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image times (fun x : ℝ => x) hfinite
    ⟨0, mem_insert _ _⟩
  have hab : 0 ≤ a ∧ a < T ∧ (a = 0 ∨ a ∈ F.lG) := by
    rcases ha with ha | ha
    · exact ⟨by simp [ha], by simpa [ha] using hpos, Or.inl ha⟩
    · exact ⟨ha.2.1.le, ha.2.2, Or.inr ha.1⟩
  have pok := hprefix ⟨hab.1, hab.2.1.le⟩
  have ahM : Ico a T ⊆ F.vO :=
    fun _ ht => hprefix ⟨hab.1.trans ht.1, ht.2.le⟩
  have hfree : Disjoint F.lG (Ioo a T) := by
    apply Set.disjoint_left.mpr
    intro t ht hta
    have hmem : t ∈ times := mem_insert_of_mem 0 ⟨ht, hab.1.trans_lt hta.1, hta.2⟩
    exact (not_lt_of_ge (hmax t hmem)) hta.1
  let := jAs F pok hdomain hab.2.1.le
  obtain ⟨t, ht, x, hx⟩ := F.cSO a T pok hab.2.2 hab.2.1
    ahM hfree (Or.inl hT) L s hs
  exact ⟨t, ⟨(le_max_right a s).trans_lt ht.1, ht.2⟩, x, hx⟩
theorem fk9 (P : aqZ.{u})
    (F : kW.{u}) (ab5 : ai7 F)
    {T : ℝ} (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier] :
    Disjoint F.lG (Ioo (F.event T hT).kQ T) := by
  let event := F.event T hT
  have hdomain := F.aiI hT
  have hprefix : Icc 0 T ⊆ F.vO := F.aJc.out F.zero_mem hdomain
  have aec : event.kQ ∈ F.vO :=
    hprefix ⟨event.ayz, event.ag9.le⟩
  apply Set.disjoint_left.mpr
  intro S hS hSI
  have fM8 := F.aiI hS
  let := jAs F fM8 hdomain hSI.2.le
  let c := (event.kQ + S) / 2
  have hc : event.kQ < c ∧ c < S := by dsimp [c]; constructor <;> linarith [hSI.1]
  have afm : Icc c S ×ˢ (univ : Set (F.slice event.kQ).carrier) ⊆
      Ico event.kQ T ×ˢ univ :=
    fun _ hp => ⟨⟨hc.1.le.trans hp.1.1, hp.1.2.trans_lt hSI.2⟩, hp.2⟩
  have hcompact : Qj (Icc c S ×ˢ (univ : Set (F.slice event.kQ).carrier)) :=
    isCompact_Icc.prod (F.aLV event.kQ aec)
  have hscalar : Qg
      (fun p : ℝ × (F.slice event.kQ).carrier =>
        (event.aiO.connection p.1).aF p.2) (Icc c S ×ˢ univ) :=
    (P.curvature.azp 3 (F.slice event.kQ).carrier
      (Ico event.kQ T) event.aiO).continuousOn.mono afm
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image hscalar
  have hbound (t : ℝ) (ht : t ∈ Icc c S) (x : (F.slice t).carrier) :
      (F.connection t).iQ x ≤ 13 * max B (Real.exp 4) := by
    have htime : t ∈ Ico event.kQ T :=
      ⟨hc.1.le.trans ht.1, ht.2.trans_lt hSI.2⟩
    let q := (event.abr ⟨t, htime⟩).symm x
    have hhom : ame (event.aiO.metric t) (F.metric t)
        (event.abr ⟨t, htime⟩) 1 := by
      intro y v w
      simpa only [one_mul] using event.bhk ⟨t, htime⟩ y v w
    have heq := M13.bgV _ _ _ 1 zero_lt_one hhom
      (event.aiO.connection t) (F.connection t) q
    have etI : (F.connection t).aF x ≤ B := by
      have h := hB (mem_image_of_mem _ (show (t, q) ∈
        Icc c S ×ˢ (univ : Set (F.slice event.kQ).carrier) from ⟨ht, mem_univ _⟩))
      have cye : (F.connection t).aF x =
          (event.aiO.connection t).aF q := by
        simpa only [q, Diffeomorph.apply_symm_apply, div_one] using heq
      exact cye.trans_le h
    have hnorm := (ab5 t
      (hprefix ⟨event.ayz.trans htime.1, htime.2.le⟩)).goM
        P (mem_univ x)
    exact hnorm.trans
        (mul_le_mul_of_nonneg_left (max_le_max_right _ etI) (by norm_num))
  obtain ⟨t, ht, x, hx⟩ := icX F hS
    (13 * max B (Real.exp 4)) c hc.2
  exact (not_lt_of_ge (hbound t ⟨ht.1.le, ht.2.le⟩ x)) hx
end PoincareMT.rH
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.rH
open aaI aaI.Bootstrap
theorem wNb
    {V : Type*} [Qe V] [Qk ℝ V]
    {f g : ℝ → V} {T : ℝ} (hT : 0 < T)
    (hf : Qg f (Ico 0 T)) (hg : Qg g (Ico 0 T))
    (ay2 : ∀ t ∈ Ioo 0 T, Qr f (g t) t) :
    Qv f (g 0) (Ico 0 T) 0 := by
  have hzero : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hderiv : ∀ᶠ t in 𝓝[>] (0 : ℝ), Qr f (g t) t := by
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    exact ay2 t ht
  have d6i : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
    ((hg 0 hzero).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hT)).mono Ioi_subset_Ici_self
  have hright : Qv f (g 0) (Ici 0) 0 :=
    hasDerivWithinAt_Ici_of_tendsto_deriv
      (s := Ioo 0 T)
      (fun t ht => (ay2 t ht).differentiableAt.differentiableWithinAt)
      ((hf 0 hzero).mono Ioo_subset_Ico_self) (Ioo_mem_nhdsGT hT)
      (d6i.congr' (hderiv.mono fun _ ht => ht.deriv.symm))
  exact hright.mono (fun _ ht => ht.1)
set_option maxHeartbeats 800000 in
theorem wM4
    {n : ℕ} {T : ℝ} {U : Set (Qa ℝ (Fin n))}
    (hT : 0 < T)
    {B : ℝ × Qa ℝ (Fin n) → aaT n}
    (hB : Qg B (Ico 0 T ×ˢ U))
    (qO : ∀ m : ℕ, Qg
      (fun p => iteratedFDeriv ℝ m (fun x => B (p.1, x)) p.2) (Ico 0 T ×ˢ U))
    (bEO : ∀ p ∈ Ico 0 T ×ˢ U, (B p).IsInvertible)
    (ay2 : ∀ t ∈ Ioo 0 T, ∀ x ∈ U,
      Qr (fun s => B (s, x))
        (a5C n (aax (fun y => B (t, y)) x)) t)
    {x : Qa ℝ (Fin n)} (hx : x ∈ U) :
    Qv (fun s => B (s, x))
      (a5C n (aax (fun y => B (0, y)) x)) (Ico 0 T) 0 := by
  have nQ : Qg (ah6 2 B) (Ico 0 T ×ˢ U) :=
    continuousOn_pi.mpr fun m => qO m.1
  have hrhs : Qg (fun p => a0J n (ah6 2 B p))
      (Ico 0 T ×ˢ U) := by
    apply (bIO n).continuousOn.comp nQ
    intro p hp
    change (aEy n (ah6 2 B p)).1.IsInvertible
    rw [aRi]
    exact bEO p hp
  have htime := hrhs.comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ ht => ⟨ht, hx⟩)
  simp only [a0J, Function.comp_apply, aRi] at htime
  exact wNb hT
    (hB.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht, hx⟩))
    htime (fun t ht => ay2 t ht x hx)
end PoincareMT.rH
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.rH
theorem wM9
    {E V : Type*} [Qe E] [Qk ℝ E]
    [Qe V] [Qk ℝ V]
    {T : ℝ} (hT : 0 < T) {f : ℝ × E → V}
    {D : ℝ × E → (ℝ × E) →L[ℝ] V}
    (hf : Qg f (Ico 0 T ×ˢ univ))
    (hD : Qg D (Ico 0 T ×ˢ univ))
    (aYO : ∀ p ∈ Ioo 0 T ×ˢ univ, HasFDerivAt f (D p) p)
    (x : E) :
    HasFDerivWithinAt f (D (0, x)) (Ico 0 T ×ˢ univ) (0, x) := by
  let S : Set (ℝ × E) := Ioo 0 (T / 2) ×ˢ univ
  have kF : 0 < T / 2 := half_pos hT
  have eTP : T / 2 < T := half_lt_self hT
  have hS : S ⊆ Ioo 0 T ×ˢ univ := by
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans eTP⟩, hp.2⟩
  have prD : S ⊆ Ico 0 T ×ˢ univ :=
    hS.trans (prod_mono Ioo_subset_Ico_self Subset.rfl)
  have hclosure : closure S = Icc 0 (T / 2) ×ˢ (univ : Set E) := by
    dsimp only [S]
    rw [closure_prod_eq, closure_Ioo kF.ne, closure_univ]
  have lML : closure S ⊆ Ico 0 T ×ˢ univ := by
    rw [hclosure]
    exact fun p hp => ⟨⟨hp.1.1, hp.1.2.trans_lt eTP⟩, hp.2⟩
  have hzero : (0, x) ∈ Ico 0 T ×ˢ (univ : Set E) :=
    ⟨⟨le_rfl, hT⟩, mem_univ _⟩
  have abE : Tendsto (fderiv ℝ f) (𝓝[S] (0, x)) (𝓝 (D (0, x))) := by
    apply ((hD (0, x) hzero).mono prD).congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (aYO p (hS hp)).fderiv.symm
  have hclosed : HasFDerivWithinAt f (D (0, x)) (closure S) (0, x) :=
    hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun p hp => (aYO p (hS hp)).differentiableAt.differentiableWithinAt)
      ((convex_Ioo (0 : ℝ) (T / 2)).prod convex_univ)
      (isOpen_Ioo.prod isOpen_univ)
      (fun p hp => (hf p (lML hp)).mono prD) abE
  apply hclosed.mono_of_mem_nhdsWithin
  have iJ : {p : ℝ × E | p.1 < T / 2} ∈ 𝓝 (0, x) :=
    continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds kF)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds iJ] with p hp hpt
  rw [hclosure]
  exact ⟨⟨hp.1.1, hpt.le⟩, hp.2⟩
set_option maxHeartbeats 800000 in
theorem wNa
    {E : Type*} [Qe E] [Qk ℝ E]
    {V : ℕ → Type*} [∀ i, Qe (V i)] [∀ i, Qk ℝ (V i)]
    {T : ℝ} (hT : 0 < T) (f : ∀ i, ℝ × E → V i)
    (wA : ∀ i, V (i + 1) →L[ℝ] E →L[ℝ] V i) (arity : ℕ → ℕ)
    (rhs : ∀ i, (∀ j : Fin (arity i), V j.1) → V i)
    (domain : ∀ i, Set (∀ j : Fin (arity i), V j.1))
    (hrhs : ∀ i, Qm ℝ ∞ (rhs i) (domain i))
    (hrange : ∀ i p, p ∈ Ico 0 T ×ˢ univ →
      (fun j : Fin (arity i) => f j.1 p) ∈ domain i)
    (hcont : ∀ i, Qg (f i) (Ico 0 T ×ˢ univ))
    (ag1 : ∀ i t, t ∈ Ico 0 T → ∀ x : E,
      HasFDerivAt (fun y => f i (t, y)) (wA i (f (i + 1) (t, x))) x)
    (htime : ∀ i t, t ∈ Ioo 0 T → ∀ x : E,
      Qr (fun s => f i (s, x))
        (rhs i (fun j : Fin (arity i) => f j.1 (t, x))) t) :
    ∀ i, Qm ℝ ∞ (f i) (Ico 0 T ×ˢ univ) := by
  let H (i : ℕ) (p : ℝ × E) := rhs i (fun j : Fin (arity i) => f j.1 p)
  have hH (i : ℕ) : Qg (H i) (Ico 0 T ×ˢ univ) :=
    (hrhs i).continuousOn.comp (continuousOn_pi.mpr fun j => hcont j.1) (hrange i)
  let D (i : ℕ) (p : ℝ × E) : ℝ × E →L[ℝ] V i :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (H i p)).coprod (wA i (f (i + 1) p))
  have hDt (i : ℕ) : Qg
      (fun p => (ContinuousLinearMap.id ℝ ℝ).smulRight (H i p)) (Ico 0 T ×ˢ univ) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ (V i)
      (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn (hH i)
  have hDx (i : ℕ) : Qg (fun p => wA i (f (i + 1) p)) (Ico 0 T ×ˢ univ) :=
    (wA i).continuous.comp_continuousOn (hcont (i + 1))
  have hD (i : ℕ) : Qg (D i) (Ico 0 T ×ˢ univ) :=
    (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := ℝ)
      (F := E) (G := V i) ℝ).continuous.comp_continuousOn ((hDt i).prodMk (hDx i))
  have hsub : Ioo (0 : ℝ) T ×ˢ (univ : Set E) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono Ioo_subset_Ico_self Subset.rfl
  have aYO (i : ℕ) (p : ℝ × E) (hp : p ∈ Ioo 0 T ×ˢ univ) :
      HasFDerivAt (f i) (D i p) p := by
    apply (hasStrictFDerivAt_uncurry_coprod
      (f := fun t x => f i (t, x))
      (f₁ := fun t x => (ContinuousLinearMap.id ℝ ℝ).smulRight (H i (t, x)))
      (f₂ := fun t x => wA i (f (i + 1) (t, x))) ?_ ?_
      (((hDt i).mono hsub).continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp))
      (((hDx i).mono hsub).continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp))).hasFDerivAt
    · filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp] with q hq
      exact (htime i q.1 hq.1 q.2).hasFDerivAt
    · filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp] with q hq
      exact ag1 i q.1 (Ioo_subset_Ico_self hq.1) q.2
  have ars (i : ℕ) (p : ℝ × E) (hp : p ∈ Ico 0 T ×ˢ univ) :
      HasFDerivWithinAt (f i) (D i p) (Ico 0 T ×ˢ univ) p := by
    rcases p with ⟨t, x⟩
    rcases eq_or_lt_of_le hp.1.1 with hzero | hpos
    · change 0 = t at hzero
      subst t
      exact wM9 hT
        (hcont i) (hD i) (aYO i) x
    · exact (aYO i (t, x) ⟨⟨hpos, hp.1.2⟩, hp.2⟩).hasFDerivWithinAt
  have hfinite : ∀ m : ℕ, ∀ i, Qm ℝ m (f i) (Ico 0 T ×ˢ univ) := by
    intro m
    induction m with
    | zero => exact fun i => contDiffOn_zero.mpr (hcont i)
    | succ m ih =>
        intro i
        have hHm : Qm ℝ m (H i) (Ico 0 T ×ˢ univ) :=
          ((hrhs i).of_le (by exact_mod_cast le_top)).comp
            (contDiffOn_pi.mpr fun j => ih j.1) (hrange i)
        have htm := (contDiffOn_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight hHm
        have hxm : Qm ℝ m (fun p => wA i (f (i + 1) p)) (Ico 0 T ×ˢ univ) :=
          (wA i).contDiff.comp_contDiffOn (ih (i + 1))
        have hDm : Qm ℝ m (D i) (Ico 0 T ×ˢ univ) :=
          (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := ℝ)
            (F := E) (G := V i) ℝ).contDiff.comp_contDiffOn (htm.prodMk hxm)
        rw [Nat.cast_add, Nat.cast_one]
        apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
          ((uniqueDiffOn_Ico (0 : ℝ) T).prod uniqueDiffOn_univ)).mpr
        exact ⟨by simp, D i, hDm, ars i⟩
  exact fun i => contDiffOn_infty.mpr (fun m => hfinite m i)
open aaI aaI.Bootstrap
set_option maxHeartbeats 800000 in
theorem wM2
    {n : ℕ} {T : ℝ} (hT : 0 < T)
    {B : ℝ × Qa ℝ (Fin n) → aaT n}
    (hsmooth : Qm ℝ ∞ B (Ioo 0 T ×ˢ univ))
    (oD : ∀ t ∈ Ico 0 T, Qm ℝ ∞ (fun x => B (t, x)) univ)
    (qO : ∀ m : ℕ, Qg
      (fun p => iteratedFDeriv ℝ m (fun x => B (p.1, x)) p.2) (Ico 0 T ×ˢ univ))
    (bEO : ∀ p ∈ Ico 0 T ×ˢ univ, (B p).IsInvertible)
    (ay2 : ∀ t ∈ Ioo 0 T, ∀ x : Qa ℝ (Fin n),
      Qr (fun s => B (s, x))
        (a5C n (aax (fun y => B (t, y)) x)) t) :
    Qm ℝ ∞ B (Ico 0 T ×ˢ univ) := by
  let E := Qa ℝ (Fin n)
  let V := aaT n
  let A (m : ℕ) (p : ℝ × E) := iteratedFDeriv ℝ m (fun x => B (p.1, x)) p.2
  let D (m : ℕ) : (E [×(m + 1)]→L[ℝ] V) →L[ℝ] E →L[ℝ] E [×m]→L[ℝ] V :=
    (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) => E) V).toContinuousLinearEquiv.toContinuousLinearMap
  have hrange (p : ℝ × E) (hp : p ∈ Ico 0 T ×ˢ univ) :
      ah6 2 B p ∈ boI n := by
    change (aEy n (ah6 2 B p)).1.IsInvertible
    rw [aRi]
    exact bEO p hp
  have aKL : ∀ m, Qm ℝ ∞ (A m) (Ico 0 T ×ˢ univ) := by
    apply wNa hT A D
      (fun m => 2 + m + 1) (operator 2 (a0J n))
      (fun m => (aR2 2 m) ⁻¹' boI n)
      (fun m => eTB (bAv n)
        (bIO n) m)
    · intro m p hp
      change aR2 2 m (ah6 (2 + m) B p) ∈ boI n
      simpa only [dAb] using hrange p hp
    · exact qO
    · intro m t ht x
      have hg := (oD t ht).contDiffAt (isOpen_univ.mem_nhds (mem_univ x))
      have hd := (hg.iteratedFDeriv_right (i := m) (m := 1)
        (by exact_mod_cast le_top)).differentiableAt (by simp) |>.hasFDerivAt
      change HasFDerivAt (iteratedFDeriv ℝ m (fun y => B (t, y)))
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) V)
          (iteratedFDeriv ℝ (m + 1) (fun y => B (t, y)) x)) x
      rw [iteratedFDeriv_succ_eq_comp_left]
      simpa only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] using hd
    · intro m t ht x
      change HasDerivAt (fun s => iteratedFDeriv ℝ m (fun y => B (s, y)) x)
        (operator 2 (a0J n) m (ah6 (2 + m) B (t, x))) t
      rw [jNX (bAv n)
        (bIO n) hsmooth isOpen_Ioo isOpen_univ
        (fun p hp => hrange p ⟨Ioo_subset_Ico_self hp.1, hp.2⟩) ht (mem_univ x) m]
      apply aaI.jNY hsmooth isOpen_Ioo isOpen_univ ht
      · intro y _hy
        simpa only [a0J, Function.comp_apply, aRi]
          using ay2 t ht y
      · exact mem_univ x
  exact (continuousMultilinearCurryFin0 ℝ E V).toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (aKL 0)
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.rH
local notation "E" => cZ
theorem prz (g0 : k5) (x : E) :
    ∃ R : ℝ, 0 < R ∧ x ∈ g0.metric.ball 0 R := by
  refine ⟨|M36.acJ g0 ‖x‖| + 1, by positivity, ?_⟩
  change g0.metric.edist 0 x < ENNReal.ofReal (|M36.acJ g0 ‖x‖| + 1)
  rw [M36.cht,
    ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < |M36.acJ g0 ‖x‖| + 1)]
  linarith only [le_abs_self (M36.acJ g0 ‖x‖)]
theorem wNc
    (g0 : k5) {g : RiemannianMetric 3 E}
    (D : aO g) {K : ℝ}
    (hbound : ∀ R : ℝ, 0 < R → ∀ x ∈ g0.metric.ball 0 R,
      D.iQ x ≤ K) (x : E) :
    |D.iQ x| ≤ K := by
  obtain ⟨R, hR, hx⟩ := prz g0 x
  have hnorm : 0 ≤ D.iQ x := Real.sqrt_nonneg _
  rw [abs_of_nonneg hnorm]
  exact hbound R hR x hx
theorem wMB
    (g0 : k5) {J : Set ℝ}
    {g : ℝ → RiemannianMetric 3 E} (D : ∀ t, aO (g t))
    (q : ℕ → ℝ → E → ℝ) {K : ℝ}
    (hconv : ∀ t ∈ J, ∀ x,
      Tendsto (fun k => q k t x) atTop (𝓝 ((D t).iQ x)))
    (hbound : ∀ R : ℝ, 0 < R → ∀ᶠ k in atTop,
      ∀ t ∈ J, ∀ x ∈ g0.metric.ball 0 R, q k t x ≤ K) :
    ∀ t ∈ J, ∀ x : E, |(D t).iQ x| ≤ K := by
  intro t ht x
  apply wNc g0 (D t) _ x
  intro R hR y hy
  exact le_of_tendsto (hconv t ht y)
    ((hbound R hR).mono fun k hk => hk t ht y hy)
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.azy
variable {g₀ : k5} {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta : ℝ}
noncomputable def toPartialDiffeomorph (Q : azy g₀ S g tip scale eta) :
    Qx (𝓡 3) (𝓡 3) cZ S.carrier ∞ where
  toFun := Q.map
  invFun := Q.inverse
  source := g₀.metric.ball 0 eta⁻¹
  target := Q.map '' g₀.metric.ball 0 eta⁻¹
  map_source' := fun x hx => mem_image_of_mem Q.map hx
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Q.tA hx]
    exact hx
  left_inv' := Q.tA
  right_inv' := Q.z7
  open_source := by
    rw [M36.bf2 g₀ (inv_pos.mpr Q.aIP)]
    exact Metric.isOpen_ball
  open_target := Poincare.ev4 (by
    rw [M36.bf2 g₀ (inv_pos.mpr Q.aIP)]
    exact Metric.isOpen_ball) Q.agA Q.yF Q.tA
  contMDiffOn_toFun := Q.agA
  contMDiffOn_invFun := Q.yF
theorem cnm
    (Q : azy g₀ S g tip scale eta)
    {r : ℝ} (hr : 0 < r) (boA : r < eta⁻¹) :
    closure (Q.map '' g₀.metric.ball 0 r) =
      Q.map '' {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal r} := by
  have hcompact : Qj (closure (g₀.metric.ball 0 r)) := by
    rw [M36.dcR g₀ hr]
    exact M36.byJ g₀ hr.le
  have hsub : closure (g₀.metric.ball 0 r) ⊆ Q.toPartialDiffeomorph.source := by
    rw [M36.dcR g₀ hr]
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr Q.aIP)).mpr boA)
  have h := (Q.toPartialDiffeomorph.toOpenPartialHomeomorph).eTH
    hcompact hsub
  rw [M36.dcR g₀ hr] at h
  exact h.symm
theorem dcV
    (Q : azy g₀ S g tip scale eta)
    {r : ℝ} (hr : 0 < r) (boA : r < eta⁻¹) :
    frontier (Q.map '' g₀.metric.ball 0 r) =
      Q.map '' {x | g₀.metric.edist 0 x = ENNReal.ofReal r} := by
  have hopen : IsOpen (g₀.metric.ball 0 r) := by
    rw [M36.bf2 g₀ hr]
    exact Metric.isOpen_ball
  have hcompact : Qj (closure (g₀.metric.ball 0 r)) := by
    rw [M36.dcR g₀ hr]
    exact M36.byJ g₀ hr.le
  have hsub : closure (g₀.metric.ball 0 r) ⊆ Q.toPartialDiffeomorph.source := by
    rw [M36.dcR g₀ hr]
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr Q.aIP)).mpr boA)
  have h := (Q.toPartialDiffeomorph.toOpenPartialHomeomorph).iqR
    hopen hcompact hsub
  rw [M36.lLJ g₀ hr] at h
  exact h.symm
end PoincareMT.azy
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.rH
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable local instance : Qe (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qk ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem wLn
    (G : ℕ → ℝ) (hG : ∀ l, 0 ≤ G l) (k j m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : RiemannianMetric 3 E} (D : aO g)
      (T : r6 3 E k),
      vX T → ∀ rho : ℝ, 0 ≤ rho → ∀ x : E,
      (∀ l ≤ j, ∀ a b c : Fin 3,
        ‖iteratedFDeriv ℝ l (cBP g a b c) x‖ ≤ G l) →
      (∀ l : ℕ, l ≤ j + m → ∀ a : Fin (k + l) → Fin 3,
        |aXp (D.aaC T l) a x| ≤ rho) →
      ∀ a : Fin (k + m) → Fin 3,
        ‖iteratedFDeriv ℝ j
          (aXp (D.aaC T m) a) x‖ ≤
            C * rho := by
  classical
  induction j using Nat.strong_induction_on generalizing m with
  | h j ih =>
      cases j with
      | zero =>
          refine ⟨1, by norm_num, ?_⟩
          intro g D T hT rho jD x bTP hbase a
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, one_mul] using
            hbase m (by omega) a
      | succ j =>
          obtain ⟨A, hA, aUl⟩ := ih j (by omega) (m + 1)
          choose C hC bpU using fun l : Fin (j + 1) => ih l (by omega) m
          let D0 := 1 + ∑ l : Fin (j + 1), C l
          have hD0 : 0 < D0 := by
            have hsum : 0 ≤ ∑ l : Fin (j + 1), C l :=
              Finset.sum_nonneg (fun l _ => (hC l).le)
            dsimp [D0]
            linarith only [hsum]
          have fUY (l : Fin (j + 1)) : C l ≤ D0 := by
            have h := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ l)
            dsimp [D0]
            linarith only [h]
          let S := ∑ l : Fin (j + 1), (j.choose l : ℝ) * G l * D0
          have hS : 0 ≤ S := by
            apply Finset.sum_nonneg
            intro l _
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hG l)) hD0.le
          refine ⟨3 * (A + (k + m : ℕ) * 3 * S), by positivity, ?_⟩
          intro g D T hT rho jD x bTP hbase a
          let Tm := D.aaC T m
          have hTm : vX Tm :=
            D.bdw hT m
          have nW (l : ℕ) (hl : l ≤ j) (b : Fin (k + m) → Fin 3) :
              ‖iteratedFDeriv ℝ l (aXp Tm b) x‖ ≤ D0 * rho := by
            let l' : Fin (j + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
            exact (bpU l' D T hT rho jD x
              (fun s hs => bTP s (by dsimp [l'] at hs; omega)) (fun s hs b =>
              hbase                   s (by dsimp [l'] at hs; omega) b) b).trans
                (mul_le_mul_of_nonneg_right (fUY l') jD)
          have ad7 (b c d : Fin 3) (t : Fin (k + m) → Fin 3) :
              ‖iteratedFDeriv ℝ j (fun y => cBP g b c d y *
                aXp Tm t y) x‖ ≤ S * rho := by
            have h := Poincare.Analysis.Calculus.dDl
              (x := x) (ewa g b c d).contDiffAt
              (cSY hTm t).contDiffAt j
            simp only [smul_eq_mul] at h
            apply h.trans
            rw [← Fin.sum_univ_eq_sum_range]
            calc
              _ ≤ ∑ l : Fin (j + 1), (j.choose l : ℝ) * G l * (D0 * rho) := by
                apply Finset.sum_le_sum
                intro l _
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left (bTP l (by omega) b c d)
                    (Nat.cast_nonneg _)
                · exact nW (j - l) (Nat.sub_le _ _) t
                · exact norm_nonneg _
                · exact mul_nonneg (Nat.cast_nonneg _) (hG l)
              _ = S * rho := by simp only [S, Finset.sum_mul, mul_assoc]
          have aPw (c : Fin 3) :
              ‖iteratedFDeriv ℝ j
                (fun y => fderiv ℝ (aXp Tm a) y (e c)) x‖ ≤
                  (A + (k + m : ℕ) * 3 * S) * rho := by
            let H (i : Fin (k + m)) (b : Fin 3) (y : E) :=
              cBP g b c (a i) y *
                aXp Tm (Function.update a i b) y
            have hH (i : Fin (k + m)) (b : Fin 3) : Qw ℝ ∞ (H i b) x :=
              (ewa g b c (a i)).contDiffAt.mul
                (cSY hTm _).contDiffAt
            have hsum : ‖iteratedFDeriv ℝ j (fun y => ∑ i, ∑ b, H i b y) x‖ ≤
                (k + m : ℕ) * 3 * S * rho := by
              calc
                _ ≤ ∑ i : Fin (k + m), ‖iteratedFDeriv ℝ j (fun y => ∑ b, H i b y) x‖ :=
                  cJz _
                    (fun i => ContDiffAt.sum (fun b _ => hH i b)) j
                _ ≤ ∑ i : Fin (k + m), ∑ b : Fin 3,
                    ‖iteratedFDeriv ℝ j (H i b) x‖ :=
                  Finset.sum_le_sum (fun i _ => cJz _ (hH i) j)
                _ ≤ ∑ _i : Fin (k + m), ∑ _b : Fin 3, S * rho :=
                  Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun b _ =>
                    ad7 b c (a i) _))
                _ = _ := by simp; ring
            have heq : (fun y => fderiv ℝ (aXp Tm a) y (e c)) =
                fun y => aXp
                    (D.aaC T (m + 1)) (Fin.cons c a) y +
                  ∑ i, ∑ b, H i b y := by
              funext y
              have h := iqJ D hTm (Fin.cons c a) y
              simpa only [Fin.cons_zero, Fin.cons_succ, H, Tm,
                aO.aaC] using
                (eq_sub_iff_add_eq.mp h).symm
            have hc : Qw ℝ ∞ (aXp
                (D.aaC T (m + 1)) (Fin.cons c a)) x :=
              (cSY
                (D.bdw hT (m + 1)) _).contDiffAt
            have hs : Qw ℝ ∞ (fun y => ∑ i, ∑ b, H i b y) x :=
              ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun b _ => hH i b))
            rw [heq, fun_iteratedFDeriv_add_apply
              (hc.of_le (by exact_mod_cast le_top)) (hs.of_le (by exact_mod_cast le_top))]
            exact (norm_add_le _ _).trans
              ((add_le_add (aUl D T hT rho jD x
                (fun l hl => bTP l (by omega))
                (fun l hl b => hbase l (by omega) b) _) hsum).trans_eq (by ring))
          exact (iqM
            (cSY hTm a).contDiffAt j).trans
              ((Finset.sum_le_sum (fun c _ => aPw c)).trans_eq (by simp; ring))
theorem wLo (g : RiemannianMetric 3 E)
    {K : Set E} (hK : Qj K) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ K, ∀ a : Fin 3, g.cV x (e a) ≤ L := by
  classical
  have hg : Ql g.jd :=
    (contDiff_iff_contDiffAt.mpr g.afL).continuous
  have hc (a : Fin 3) : Ql (fun x : E => g.cV x (e a)) :=
    ((hg.clm_apply continuous_const).clm_apply continuous_const).sqrt
  choose A hA using fun a : Fin 3 => hK.exists_bound_of_continuousOn (hc a).continuousOn
  let L := 1 + ∑ a : Fin 3, max (A a) 0
  have hsum : 0 ≤ ∑ a : Fin 3, max (A a) 0 := by positivity
  refine ⟨L, by dsimp [L]; linarith only [hsum], ?_⟩
  intro x hx a
  have h := (le_abs_self (g.cV x (e a))).trans (hA a x hx)
  have hs := Finset.single_le_sum (fun b _ => le_max_right (A b) 0) (Finset.mem_univ a)
  exact h.trans ((le_max_left (A a) 0).trans (hs.trans (by dsimp [L]; linarith)))
theorem wLp
    (g : RiemannianMetric 3 E) {k : ℕ} (T : r6 3 E k)
    (x : E) (hT : ∃ A : MultilinearMap ℝ (fun _ : Fin k => E) ℝ,
      ∀ v, T x v = A v) {L rho : ℝ} (_hL : 0 ≤ L) (jD : 0 ≤ rho)
    (hbound : ∀ a : Fin 3, g.cV x (e a) ≤ L)
    (hN : g.acp T x ≤ rho) (a : Fin k → Fin 3) :
    |aXp T a x| ≤ L ^ k * rho := by
  obtain ⟨A, hA⟩ := hT
  have h := bSa g T x A hA (fun i => e (a i))
  have hprod : (∏ i : Fin k, g.cV x (e (a i))) ≤ L ^ k := by
    calc
      _ ≤ ∏ _i : Fin k, L :=
        Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) (fun i _ => hbound (a i))
      _ = _ := by simp
  exact h.trans ((mul_le_mul hN hprod
    (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)) jD).trans_eq (mul_comm _ _))
theorem wLq
    (G : ℕ → ℝ) (hG : ∀ l, 0 ≤ G l) {L : ℝ} (hL : 0 < L) (k j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : RiemannianMetric 3 E} (D : aO g)
      (T : r6 3 E k),
      vX T → ∀ rho : ℝ, 0 ≤ rho → ∀ x : E,
      (∀ a : Fin 3, g.cV x (e a) ≤ L) →
      (∀ l ≤ j, ∀ a b c : Fin 3,
        ‖iteratedFDeriv ℝ l (cBP g a b c) x‖ ≤ G l) →
      (∀ l : ℕ, l ≤ j → g.acp (D.aaC T l) x ≤ rho) →
      ∀ a : Fin k → Fin 3,
        ‖iteratedFDeriv ℝ j (aXp T a) x‖ ≤ C * rho := by
  classical
  obtain ⟨A, hA, aUl⟩ :=
    wLn G hG k j 0
  let B := ∑ l : Fin (j + 1), L ^ (k + l.val)
  have hB : 0 < B := Finset.sum_pos (fun l _ => pow_pos hL _) Finset.univ_nonempty
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro g D T hT rho jD x biT bTP hnorm a
  have hbase (l : ℕ) (hl : l ≤ j + 0) (b : Fin (k + l) → Fin 3) :
      |aXp (D.aaC T l) b x| ≤ B * rho := by
    have hc := wLp g
      (D.aaC T l) x
      ((D.bdw hT l).1 x) hL.le jD
      biT (hnorm l (by omega)) b
    have hb : L ^ (k + l) ≤ B :=
      Finset.single_le_sum (f := fun i : Fin (j + 1) => L ^ (k + i.val))
        (fun i _ => (pow_pos hL _).le)
        (Finset.mem_univ (⟨l, by omega⟩ : Fin (j + 1)))
    exact hc.trans (mul_le_mul_of_nonneg_right hb jD)
  exact (aUl D T hT (B * rho) (mul_nonneg hB.le jD) x bTP hbase a).trans_eq
    (mul_assoc A B rho).symm
private theorem wLr
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} (hB : Qs ℝ ∞ B)
    (j : ℕ) (x : E) {rho : ℝ} (jD : 0 ≤ rho)
    (h : ∀ a b : Fin 3,
      ‖iteratedFDeriv ℝ j (fun y => B y (e a) (e b)) x‖ ≤ rho) :
    ‖iteratedFDeriv ℝ j B x‖ ≤ 9 * rho := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hp : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have he (a b : Fin 3) :
      iteratedFDeriv ℝ j (fun y => B y (e a) (e b)) x v =
        iteratedFDeriv ℝ j B x v (e a) (e b) := by
    have h1 := iteratedFDerivWithin_clm_apply_const_apply
      (𝕜 := ℝ) uniqueDiffOn_univ hB.contDiffOn
      (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top) (Set.mem_univ x) (u := e a) (m := v)
    have h2 := iteratedFDerivWithin_clm_apply_const_apply
      (𝕜 := ℝ) uniqueDiffOn_univ (hB.clm_apply (contDiff_const (c := e a))).contDiffOn
      (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top) (Set.mem_univ x) (u := e b) (m := v)
    simp only [iteratedFDerivWithin_of_isOpen j isOpen_univ (Set.mem_univ x)] at h1 h2
    rw [h2, h1]
  have hc (a b : Fin 3) :
      ‖iteratedFDeriv ℝ j B x v (e a) (e b)‖ ≤ rho * ∏ i, ‖v i‖ := by
    rw [← he]
    exact (ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (h a b) hp)
  exact (jOb _ (mul_nonneg jD hp) hc).trans_eq (by ring)
theorem ppE
    (G : ℕ → ℝ) (hG : ∀ l, 0 ≤ G l) {L : ℝ} (hL : 0 < L) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : RiemannianMetric 3 E} (D : aO g)
      (B : E → E →L[ℝ] E →L[ℝ] ℝ)
      (U : Set E), IsOpen U → Qm ℝ ∞ B U →
      ∀ rho : ℝ, 0 ≤ rho → ∀ x : E, x ∈ U →
      (∀ a : Fin 3, g.cV x (e a) ≤ L) →
      (∀ l ≤ j, ∀ a b c : Fin 3,
        ‖iteratedFDeriv ℝ l (cBP g a b c) x‖ ≤ G l) →
      (∀ l : ℕ, l ≤ j → g.acp (D.aaC (k := 2)
        (fun y v => B y (v 0) (v 1) - g.inner y (v 0) (v 1)) l) x ≤ rho) →
      ‖iteratedFDeriv ℝ j (B - g.jd) x‖ ≤ C * rho := by
  obtain ⟨C, hC, bpU⟩ :=
    wLq G hG hL 2 j
  refine ⟨9 * C, by positivity, ?_⟩
  intro g D B U hU hB rho jD x hxU biT bTP hnorm
  have hg : Qs ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr g.afL
  obtain ⟨A, hA, heq⟩ := flp hU (hB.sub hg.contDiffOn) hxU
  let T : r6 3 E 2 := fun y v => A y (v 0) (v 1)
  have hT : vX T := ebg hA
  have hTeq : ∀ᶠ y in nhds x, T y =
      (fun v => B y (v 0) (v 1) - g.inner y (v 0) (v 1)) := by
    filter_upwards [heq] with y hy
    funext v
    change A y (v 0) (v 1) = _
    rw [hy]
    rfl
  have cO6 (l : ℕ) (hl : l ≤ j) :
      g.acp (D.aaC T l) x ≤ rho := by
    have he := (eTz D hTeq l).self_of_nhds
    change Real.sqrt _ ≤ _
    simpa only [RiemannianMetric.acp, he] using hnorm l hl
  have hc (a b : Fin 3) : ‖iteratedFDeriv ℝ j (fun y => A y (e a) (e b)) x‖ ≤ C * rho := by
    exact bpU D T hT rho jD x biT bTP cO6 ![a, b]
  have nQ : iteratedFDeriv ℝ j A x =
      iteratedFDeriv ℝ j (B - g.jd) x :=
    (heq.iteratedFDeriv ℝ j).self_of_nhds
  rw [← nQ]
  exact (wLr hA j x (mul_nonneg hC.le jD) hc).trans_eq (by ring)
theorem wLj
    {g : RiemannianMetric 3 E} (D : aO g)
    {K : Set E} (hK : Qj K) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : E → E →L[ℝ] E →L[ℝ] ℝ)
      (U : Set E), IsOpen U → Qm ℝ ∞ B U →
      ∀ rho : ℝ, 0 ≤ rho → ∀ x ∈ K, x ∈ U →
      (∀ l : ℕ, l ≤ j → g.acp (D.aaC (k := 2)
        (fun y v => B y (v 0) (v 1) - g.inner y (v 0) (v 1)) l) x ≤ rho) →
      ‖iteratedFDeriv ℝ j (B - g.jd) x‖ ≤ C * rho := by
  choose G hG a1t using fun l => jOc g hK l
  obtain ⟨L, hL, biT⟩ := wLo g hK
  obtain ⟨C, hC, hbound⟩ :=
    ppE G (fun l => (hG l).le) hL j
  refine ⟨C, hC, ?_⟩
  intro B U hU hB rho jD x hx hxU hnorm
  exact hbound D B U hU hB rho jD x hxU (biT x hx)
    (fun l _ a b c => a1t l a b c x hx) hnorm
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.RiemannianMetric
variable {X : Type u} {Y : Type v} [Qb X] [Qb Y]
  [Qf (Qa ℝ (Fin 3)) X]
  [Qf (Qa ℝ (Fin 3)) Y]
  [Qi (𝓡 3) ∞ X] [Qi (𝓡 3) ∞ Y]
theorem fUQ
    (g : RiemannianMetric 3 X) (k : RiemannianMetric 3 Y)
    (f : X → Y) {U : Set X} (hU : IsOpen U) {p : X} (hp : p ∈ U)
    (hf : ∀ x ∈ closure U, Jb (𝓡 3) (𝓡 3) ∞ f x)
    (d7 : ∀ x ∈ closure U, ∀ v : Qd (𝓡 3) x,
      k.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ g.inner x v v)
    {r : ℝ} (fq : ∀ x ∈ frontier U,
      ENNReal.ofReal r ≤ k.edist (f p) (f x)) :
    g.ball p r ⊆ U := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro q hq
  by_contra hnot
  obtain ⟨γ, hγ0, hγ1, hγ, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hq
  obtain ⟨c, hc, cW, _, hmaps⟩ :=
    hγ.continuousOn.fll zero_le_one hU
      (hγ0 ▸ hp) (hγ1 ▸ hnot)
  have hbound := M36.eTF g k hf d7
    hc.1.le (hγ.mono (Icc_subset_Icc le_rfl hc.2)) hmaps.image_subset
  rw [hγ0] at hbound
  have ahG := M36.dpO g γ (a := 0) (b := 1) le_rfl hc.2
  exact (not_lt_of_ge ((fq _ cW).trans (hbound.trans ahG))) uj
theorem wLt [T2Space X]
    (g : RiemannianMetric 3 X) (k : RiemannianMetric 3 Y)
    (f : X → Y) {U : Set X} (hU : IsOpen U)
    (hcompact : Qj (closure U)) {p : X} (hp : p ∈ U)
    (hf : ∀ x ∈ closure U, Jb (𝓡 3) (𝓡 3) ∞ f x)
    (d7 : ∀ x ∈ closure U, ∀ v : Qd (𝓡 3) x,
      k.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ g.inner x v v)
    {r : ℝ} (fq : ∀ x ∈ frontier U,
      ENNReal.ofReal r ≤ k.edist (f p) (f x)) :
    Qj (closure (g.ball p r)) :=
  hcompact.of_isClosed_subset isClosed_closure
    (closure_mono (g.fUQ k f hU hp hf d7 fq))
end PoincareMT.RiemannianMetric
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
theorem wKR (F : kW.{u})
    {a b : ℝ} (S : az4 F.slice F.metric a b)
    (x : (F.slice a).carrier) (v w : Qd (𝓡 3) x) :
    (S.flow.metric a).inner x v w = (F.metric a).inner x v w := by
  have hid : (S.identify ⟨a, le_rfl, S.ordered.le⟩ :
      (F.slice a).carrier → (F.slice a).carrier) = id := funext S.bqI
  have h := S.amg ⟨a, le_rfl, S.ordered.le⟩ x v w
  rw [hid, mfderiv_id] at h
  exact h.symm
end PoincareMT.rH
end
section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.rH
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem iq5 {n : ℕ} (U : Opens (E n)) (x : U) :
    (extChartAt (𝓡 n) x : U → E n) = Subtype.val := by
  ext y
  simp [extChartAt, Opens.chartAt_eq]
theorem pq2 {n : ℕ} (U : Opens (E n)) (q x : U) :
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm (x : E n) =
      ContinuousLinearMap.id ℝ (E n) := by
  have abp : extChartAt (𝓡 n) q = extChartAt (𝓡 n) x := by
    unfold extChartAt
    rw [show chartAt (E n) q = chartAt (E n) x by simp [Opens.chartAt_eq]]
  rw [abp]
  have hcx := congrFun (iq5 U x) x
  have hd := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
  rw [hcx] at hd
  exact hd
theorem pqU {n : ℕ} (U : Opens (E n))
    (g : RiemannianMetric n U) {B : E n → aaI.aaT n}
    (hB : ∀ (x : U) (v w : Qd (𝓡 n) x), g.inner x v w = B x v w)
    (x : U) :
    g.c7 (extChartAt (𝓡 n) x).symm =ᶠ[𝓝 (x : E n)] B := by
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  let z : U := ⟨y, hy⟩
  have he : (extChartAt (𝓡 n) x).symm y = z := by
    have abp : extChartAt (𝓡 n) x = extChartAt (𝓡 n) z := by
      unfold extChartAt
      rw [show chartAt (E n) x = chartAt (E n) z by simp [Opens.chartAt_eq]]
    rw [abp]
    have hcz := congrFun (iq5 U z) z
    have hz := extChartAt_to_inv (I := 𝓡 n) z
    rw [hcz] at hz
    exact hz
  ext v w
  change g.inner ((extChartAt (𝓡 n) x).symm y)
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y v)
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y w) = B y v w
  rw [pq2 U x z]
  change g.inner ((extChartAt (𝓡 n) x).symm y) v w = B y v w
  rw [he]
  exact hB z v w
theorem wLu {n : ℕ} (U : Opens (E n))
    {g : RiemannianMetric n U} (D : aO g)
    {B : E n → aaI.aaT n}
    (hB : ∀ (x : U) (v w : Qd (𝓡 n) x), g.inner x v w = B x v w)
    (x : U) (v w : E n) :
    aaI.byo (aaI.aax B x) v w =
      D.e4 x v w := by
  have hcx := congrFun (iq5 U x) x
  have hx : (x : E n) ∈ (extChartAt (𝓡 n) x).target := by
    have h := mem_extChartAt_target (I := 𝓡 n) x
    rw [hcx] at h
    exact h
  have hi (y : E n) (hy : y ∈ (extChartAt (𝓡 n) x).target) :
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  rw [← aaI.dnM
    (pqU U g hB x)]
  rw [aaI.fhV D (isOpen_extChartAt_target x)
    (contMDiffOn_extChartAt_symm x) hi hx]
  rw [pq2 U x x]
  have he : (extChartAt (𝓡 n) x).symm (x : E n) = x := by
    have h := extChartAt_to_inv (I := 𝓡 n) x
    rw [hcx] at h
    exact h
  change D.e4 ((extChartAt (𝓡 n) x).symm (x : E n)) v w = D.e4 x v w
  rw [he]
theorem wLm {n : ℕ} (U : Opens (E n))
    {g : RiemannianMetric n U} (D : aO g)
    {B : E n → aaI.aaT n}
    (hB : ∀ (x : U) (v w : Qd (𝓡 n) x), g.inner x v w = B x v w)
    (x : U) (v w : E n) :
    aaI.a5C n (aaI.aax B x) v w =
      -2 * D.e4 x v w := by
  let R := (show E n →ₗ[ℝ] E n →ₗ[ℝ] ℝ from M13.a9V D x).toContinuousBilinearMap
  have hR := aaI.eTD (EuclideanSpace.basisFun (Fin n) ℝ)
    ((-2 : ℝ) • R)
  have hop : aaI.a5C n (aaI.aax B x) =
      (-2 : ℝ) • R := by
    rw [hR]
    unfold aaI.a5C
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [wLu U D hB]
    rfl
  rw [hop]
  rfl
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.rH
noncomputable local instance afbZ (n : ℕ) :
    Qe (aaI.aaT n) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afb0 (n : ℕ) :
    Qk ℝ (aaI.aaT n) :=
  ContinuousLinearMap.toNormedSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
set_option maxHeartbeats 800000 in
theorem wK1
    {n : ℕ} {M : Type*} [Qb M]
    [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} (he : Qh (𝓡 n) (𝓡 n) ∞ e U)
    (hi : ∀ x ∈ U, (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible)
    {t : ℝ} (ht : t ∈ J) {x : Qa ℝ (Fin n)} (hx : x ∈ U) :
    Qv (fun s => (F.metric s).c7 e x)
      (aaI.a5C n
        (aaI.aax ((F.metric t).c7 e) x)) J t := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hscalar (i j : Fin n) :
      Qv (fun s => (F.metric s).c7 e x (b i) (b j))
        (-2 * aaI.byo
          (aaI.aax ((F.metric t).c7 e) x) (b i) (b j))
        J t := by
    rw [aaI.fhV (F.connection t) hU he hi hx]
    exact F.equation t ht (e x) _ _
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) (fun i _ =>
    HasDerivWithinAt.sum (u := Finset.univ) (fun j _ =>
      (hscalar i j).smul_const ((innerSL ℝ (b i)).smulRight (innerSL ℝ (b j)))))
  have hfun : (∑ i, ∑ j, fun s =>
      ((F.metric s).c7 e x (b i) (b j)) •
        (innerSL ℝ (b i)).smulRight (innerSL ℝ (b j))) =
        (fun s => (F.metric s).c7 e x) := by
    funext s
    simp only [Finset.sum_apply]
    exact (aaI.eTD b
      ((F.metric s).c7 e x)).symm
  rw [hfun] at hsum
  exact hsum
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
namespace PoincareMT.rH
open M36 RiemannianMetric
theorem jON (g₀ : k5)
    (x : cZ) : 0 ≤ acJ g₀ ‖x‖ := by
  simpa only [aXq] using
    (aRr g₀).monotone (norm_nonneg x)
theorem jOO (g₀ : k5)
    {γ : ℝ → cZ} {x : cZ} (hγ0 : γ 0 = 0)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g₀.metric.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g₀.metric.edist 0 x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    acJ g₀ ‖γ t‖ = t * acJ g₀ ‖x‖ := by
  have h := hmin 0 (by simp) t ht
  rw [hγ0, cht, cht, zero_sub, abs_neg,
    abs_of_nonneg ht.1, ← ENNReal.ofReal_mul ht.1] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (jON g₀ (γ t))
    (mul_nonneg ht.1 (jON g₀ x))).mp h
theorem lMA (g₀ : k5)
    {γ : ℝ → cZ} {I : Set ℝ}
    (hγ : g₀.metric.og γ I) {t : ℝ} (ht : t ∈ I) :
    Qr γ (deriv γ t) t := by
  exact ((contMDiffAt_iff_contDiffAt.mp (hγ.contMDiffAt ht)).differentiableAt
    (by simp)).hasDerivAt
theorem wLK (g₀ : k5)
    {γ : ℝ → cZ} {x : cZ} {ε : ℝ}
    (hε : 0 < ε) (hγ : g₀.metric.og γ (Ioo (-ε) (1 + ε)))
    (hγ0 : γ 0 = 0)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g₀.metric.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g₀.metric.edist 0 x)
    {t : ℝ} (ht : t ∈ Ioo (-ε) (1 + ε)) :
    g₀.metric.inner (γ t) (deriv γ t) (deriv γ t) =
      (acJ g₀ ‖x‖) ^ 2 := by
  have hzero : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have hv : Qr (fun s => extChartAt (𝓡 3) (0 : cZ) (γ s))
      (deriv γ 0) 0 := by
    simpa only [cZ, extChartAt_self_eq, modelWithCornersSelf_coe,
      id_eq] using lMA g₀ hγ hzero
  have bHF := hγ.bxn hε hγ0 hv hmin
  rw [cht] at bHF
  have hs0 : g₀.metric.cV 0 (deriv γ 0) = acJ g₀ ‖x‖ :=
    (ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _)
      (jON g₀ x)).mp bHF
  obtain ⟨C, hC⟩ := hγ.bxo (by linarith)
  have hCt := hC t ht
  have hC0 := hC 0 hzero
  rw [mfderiv_eq_fderiv] at hCt hC0
  change g₀.metric.cV (γ t) (deriv γ t) = (C : ℝ) at hCt
  change g₀.metric.cV (γ 0) (deriv γ 0) = (C : ℝ) at hC0
  rw [hγ0, hs0] at hC0
  have hs := hCt.trans hC0.symm
  have hsq := congrArg (fun r : ℝ => r ^ 2) hs
  simpa only [cV, Real.sq_sqrt (dMy _ _ _)] using hsq
theorem wLL (g₀ : k5)
    {γ : ℝ → cZ} {x : cZ} {ε : ℝ}
    (hε : 0 < ε) (hγ : g₀.metric.og γ (Ioo (-ε) (1 + ε)))
    (hγ0 : γ 0 = 0) (hx : x ≠ 0)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g₀.metric.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g₀.metric.edist 0 x)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Qr γ
      ((acJ g₀ ‖x‖ / aEe g₀ ‖γ t‖ * ‖γ t‖⁻¹) • γ t) t := by
  let R := acJ g₀ ‖x‖
  have hR : 0 < R := eTG g₀ (norm_pos_iff.mpr hx)
  have htI : t ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith [ht.1, ht.2]
  have hrad := jOO g₀ hγ0 hmin ⟨ht.1.le, ht.2.le⟩
  have hne : γ t ≠ 0 := by
    intro hz
    rw [hz, norm_zero, aXq] at hrad
    exact (mul_pos ht.1 hR).ne' hrad.symm
  have hd := lMA g₀ hγ htI
  have afn : Qr (fun s => acJ g₀ ‖γ s‖) R t := by
    have hlin : Qr (fun s : ℝ => s * R) R t := by
      simpa only [one_mul, id_eq] using (hasDerivAt_id t).mul_const R
    apply hlin.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact jOO g₀ hγ0 hmin ⟨hs.1.le, hs.2.le⟩
  have ads := (fUL g₀ hd hne).unique afn
  have zQ := wLK g₀ hε hγ hγ0 hmin htI
  change g₀.metric.inner (γ t) (deriv γ t) (deriv γ t) = R ^ 2 at zQ
  have hunit : g₀.metric.inner (γ t) (R⁻¹ • deriv γ t) (R⁻¹ • deriv γ t) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul, zQ]
    field_simp
  have wLM : aEe g₀ ‖γ t‖ *
      inner ℝ (‖γ t‖⁻¹ • γ t) (R⁻¹ • deriv γ t) = 1 := by
    rw [real_inner_smul_right, ← mul_left_comm, ads, inv_mul_cancel₀ hR.ne']
  have hv := congrArg (fun w => R • w)
    (lLK g₀ hne hunit wLM)
  simp only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at hv
  convert hd using 1
  simpa only [R, div_eq_mul_inv, smul_smul, mul_assoc] using hv.symm
theorem wLN (g₀ : k5)
    {γ : ℝ → cZ} {x : cZ} {ε : ℝ}
    (hε : 0 < ε) (hγ : g₀.metric.og γ (Ioo (-ε) (1 + ε)))
    (hγ0 : γ 0 = 0) (hγ1 : γ 1 = x) (hx : x ≠ 0)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g₀.metric.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g₀.metric.edist 0 x) :
    EqOn γ (fun t => auy g₀ (t * acJ g₀ ‖x‖) •
      (‖x‖⁻¹ • x)) (Icc (0 : ℝ) 1) := by
  let R := acJ g₀ ‖x‖
  let d := ‖γ (1 / 2)‖⁻¹ • γ (1 / 2)
  have hR : 0 < R := eTG g₀ (norm_pos_iff.mpr hx)
  have hne (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : γ t ≠ 0 := by
    intro hz
    have h := jOO g₀ hγ0 hmin ⟨ht.1.le, ht.2.le⟩
    rw [hz, norm_zero, aXq] at h
    exact (mul_pos ht.1 hR).ne' h.symm
  have hdir (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ‖γ t‖⁻¹ • γ t = d :=
    wGi isOpen_Ioo (convex_Ioo (0 : ℝ) 1).isPreconnected
      (fun s hs => wLL g₀ hε hγ hγ0 hx hmin hs)
      hne ht (by constructor <;> norm_num)
  have oA : EqOn γ (fun t => auy g₀ (t * R) • d)
      (Ioo (0 : ℝ) 1) := by
    intro t ht
    have hnorm : ‖γ t‖ = auy g₀ (t * R) := by
      rw [← jOO g₀ hγ0 hmin ⟨ht.1.le, ht.2.le⟩,
        dTW]
    calc
      γ t = ‖γ t‖ • (‖γ t‖⁻¹ • γ t) := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hne t ht)), one_smul]
      _ = ‖γ t‖ • d := congrArg (fun v => ‖γ t‖ • v) (hdir t ht)
      _ = auy g₀ (t * R) • d := by rw [hnorm]
  have hclosed : EqOn γ (fun t => auy g₀ (t * R) • d)
      (Icc (0 : ℝ) 1) := by
    apply oA.of_subset_closure
    · exact hγ.contMDiffOn.continuousOn.mono
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · exact (((gES g₀).continuous.comp
        (continuous_id.mul continuous_const)).smul continuous_const).continuousOn
    · exact Ioo_subset_Icc_self
    · rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  have j6 : x = ‖x‖ • d := by
    simpa only [hγ1, one_mul, R, dTW] using
      hclosed (x := 1) (by simp)
  have hd : d = ‖x‖⁻¹ • x := by
    calc
      d = ‖x‖⁻¹ • (‖x‖ • d) := by
        rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
      _ = ‖x‖⁻¹ • x := congrArg (fun v => ‖x‖⁻¹ • v) j6.symm
  simpa only [hd, R] using hclosed
theorem wLI (g₀ : k5)
    {γ : ℝ → cZ} {x : cZ} {ε : ℝ}
    (hε : 0 < ε) (hγ : g₀.metric.og γ (Ioo (-ε) (1 + ε)))
    (hγ0 : γ 0 = 0) (hγ1 : γ 1 = x) (hx : x ≠ 0)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g₀.metric.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g₀.metric.edist 0 x) :
    Qr γ
      ((acJ g₀ ‖x‖ / aEe g₀ 0) • (‖x‖⁻¹ • x)) 0 := by
  let R := acJ g₀ ‖x‖
  have hf := wLN g₀ hε hγ hγ0 hγ1 hx hmin
  have hrad : Qr (fun t => auy g₀ (t * R))
      (R / aEe g₀ 0) 0 := by
    have h := (lLH g₀ (0 * R)).comp 0
      ((hasDerivAt_id (0 : ℝ)).mul_const R)
    simpa only [Function.comp_def, id_eq, zero_mul, one_mul,
      gET, div_eq_mul_inv, mul_comm] using h
  have hext := hrad.smul_const (‖x‖⁻¹ • x)
  have ars : Qv γ
      ((R / aEe g₀ 0) • (‖x‖⁻¹ • x)) (Icc (0 : ℝ) 1) 0 :=
    hext.hasDerivWithinAt.congr_of_mem hf (by simp)
  have hzero : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have hd := lMA g₀ hγ hzero
  exact hd.congr_deriv ((uniqueDiffOn_Icc_zero_one 0 (by simp)).eq_deriv
    (Icc (0 : ℝ) 1) hd.hasDerivWithinAt ars)
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
noncomputable local instance afb3 : Qe Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afb4 : Qk ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
variable {g0 : k5} {K : agd} {P : aEX}
  {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T b : ℝ}
noncomputable def bJo
    (event : amG g0 K P slice metric T)
    (G : bY 3 (slice T).carrier (Icc T b))
    (q : (slice event.kQ).carrier) (p : ℝ × E) : Bilin :=
  if p.1 < T then
    (event.aiO.metric p.1).c7 (extChartAt (𝓡 3) q).symm p.2
  else
    (G.metric p.1).c7
      (event.abT.map ∘ (extChartAt (𝓡 3) q).symm) p.2
theorem jOT
    (event : amG g0 K P slice metric T)
    (q : (slice event.kQ).carrier) {U : Set E}
    (lC : U ⊆ (extChartAt (𝓡 3) q).target)
    (hret : (extChartAt (𝓡 3) q).symm '' U ⊆ interior event.acu) :
    Qh (𝓡 3) (𝓡 3) ∞
      (event.abT.map ∘ (extChartAt (𝓡 3) q).symm) U :=
  (event.abT.agA.mono interior_subset).comp
    ((contMDiffOn_extChartAt_symm q).mono lC)
    (fun _x hx => hret (mem_image_of_mem _ hx))
theorem prk
    (event : amG g0 K P slice metric T)
    (G : bY 3 (slice T).carrier (Icc T b))
    (q : (slice event.kQ).carrier) {U : Set E} (hU : IsOpen U)
    (lC : U ⊆ (extChartAt (𝓡 3) q).target) :
    Qm ℝ ∞ (bJo event G q) (Ioo event.kQ T ×ˢ U) := by
  have hs := (bdY event.aiO hU
    ((contMDiffOn_extChartAt_symm q).mono lC)).mono
      (prod_mono Ioo_subset_Ico_self Subset.rfl)
  apply hs.congr
  intro p hp
  simp only [bJo, if_pos hp.1.2]
theorem prm
    (event : amG g0 K P slice metric T)
    (G : bY 3 (slice T).carrier (Icc T b))
    (q : (slice event.kQ).carrier) {U : Set E} (hU : IsOpen U)
    (lC : U ⊆ (extChartAt (𝓡 3) q).target)
    (hret : (extChartAt (𝓡 3) q).symm '' U ⊆ interior event.acu) :
    Qm ℝ ∞ (bJo event G q) (Ico T b ×ˢ U) := by
  have hs := (bdY G hU
    (jOT event q lC hret)).mono
      (prod_mono Ico_subset_Icc_self Subset.rfl)
  apply hs.congr
  intro p hp
  simp only [bJo, if_neg (not_lt_of_ge hp.1.1)]
theorem wMq
    (event : amG g0 K P slice metric T)
    (G : bY 3 (slice T).carrier (Icc T b)) (hTb : T < b)
    (ahL : G.metric T = metric T)
    (q : (slice event.kQ).carrier) (hq : q ∈ interior event.acu)
    {U : Set E} (hU : IsOpen U) (lC : U ⊆ (extChartAt (𝓡 3) q).target)
    (hret : (extChartAt (𝓡 3) q).symm '' U ⊆ interior event.acu) :
    ∀ m : ℕ, Qg (fun p : ℝ × E =>
      iteratedFDeriv ℝ m (fun x => bJo event G q (p.1, x)) p.2)
      (Ioo event.kQ b ×ˢ U) := by
  apply wGK hU hTb
    (prk event G q hU lC)
    (prm event G q hU lC hret)
  intro m L hL hLU eta jh
  obtain ⟨d, hd, hbound⟩ := wMr event q hq hU lC hret
    m hL hLU jh
  refine ⟨d, hd, ?_⟩
  intro t ht hT x hx
  simpa only [bJo, if_pos hT, lt_self_iff_false, if_false, ahL]
    using hbound t ht hT x hx
theorem wMs
    (event : amG g0 K P slice metric T)
    (G : bY 3 (slice T).carrier (Icc T b))
    (q : (slice event.kQ).carrier) {U : Set E} (hU : IsOpen U)
    (lC : U ⊆ (extChartAt (𝓡 3) q).target)
    (hret : (extChartAt (𝓡 3) q).symm '' U ⊆ interior event.acu) (t : ℝ) :
    Qm ℝ ∞ (fun x => bJo event G q (t, x)) U := by
  by_cases ht : t < T
  · simpa only [bJo, if_pos ht] using
      ((event.aiO.metric t).apf q).mono lC
  · simp only [bJo, if_neg ht]
    intro x hx
    exact ((G.metric t).aii
      ((jOT event q lC hret).contMDiffAt
        (hU.mem_nhds hx))).contDiffWithinAt
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem wI5 (x y : E) :
    (RiemannianMetric.aFI 3).pathELength
      (ContinuousAffineMap.lineMap (R := ℝ) x y) 0 1 = edist x y := by
  rw [M36.iqO _
    (contMDiff_iff_contDiff.mpr (ContinuousAffineMap.contDiff _)) zero_le_one]
  have oM (t : ℝ) : M36.dcQ (RiemannianMetric.aFI 3)
      (ContinuousAffineMap.lineMap (R := ℝ) x y) t = ‖y - x‖ := by
    have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (ContinuousAffineMap.lineMap (R := ℝ) x y) t =
        (ContinuousLinearMap.id ℝ ℝ).smulRight (y - x) := by
      rw [mfderiv_eq_fderiv, ContinuousAffineMap.fderiv]
      apply ContinuousLinearMap.ext
      intro a
      change (AffineMap.lineMap (k := ℝ) x y).linear a = a • (y - x)
      rw [AffineMap.lineMap_linear]
      rfl
    rw [M36.dcQ, RiemannianMetric.dMG]
    rw [hd]
    change ‖(1 : ℝ) • (y - x)‖ = ‖y - x‖
    rw [one_smul]
  simp only [oM, intervalIntegral.integral_const, sub_zero, one_smul,
    edist_dist, dist_eq_norm, norm_sub_rev]
variable {M : Type*} [Qb M] [Qf E M]
  [Qi (𝓡 3) ∞ M]
theorem wI6
    (g : RiemannianMetric 3 M) {f : E → M} {U : Set E}
    (hU : IsOpen U) (hconvex : Convex ℝ U)
    (hf : Qh (𝓡 3) (𝓡 3) ∞ f U) {L : ℝ} (hL : 0 < L)
    (d7 : ∀ x ∈ U, ∀ v : E, g.c7 f x v v ≤ L ^ 2 * ‖v‖ ^ 2)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    g.edist (f x) (f y) ≤ ENNReal.ofReal (L * ‖x - y‖) := by
  let gamma := ContinuousAffineMap.lineMap (R := ℝ) x y
  let gE := aEY (RiemannianMetric.aFI 3) (L ^ 2)
    (sq_pos_of_pos hL)
  have kN : Qh 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mpr gamma.contDiff.contDiffOn
  have hmaps : gamma '' Icc 0 1 ⊆ U := by
    simpa only [gamma, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap] using
      hconvex.segment_subset hx hy
  have hbound := M36.eTF gE g
    (fun z hz => hf.contMDiffAt (hU.mem_nhds hz))
    (fun z hz v => by
      change g.c7 f z v v ≤ L ^ 2 * @inner ℝ E _ v v
      simpa only [real_inner_self_eq_norm_sq] using d7 z hz v)
    zero_le_one kN hmaps
  rw [show gamma 0 = x by simp [gamma, ContinuousAffineMap.coe_lineMap_eq],
    show gamma 1 = y by simp [gamma, ContinuousAffineMap.coe_lineMap_eq],
    wHB, wI5,
    Real.sqrt_sq hL.le, edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul hL.le] at hbound
  exact hbound
theorem wIq
    (g0 : k5) (g : RiemannianMetric 3 M)
    {R h L : ℝ} (hR : 0 < R) (hh : 0 < h) (hL : 0 < L)
    {f : E → M} (hf : Qh (𝓡 3) (𝓡 3) ∞ f (g0.metric.ball 0 R))
    (d7 : ∀ x ∈ g0.metric.ball 0 R, ∀ v : E,
      g.c7 f x v v ≤ (h * L) ^ 2 * ‖v‖ ^ 2)
    {x y : E} (hx : x ∈ g0.metric.ball 0 R) (hy : y ∈ g0.metric.ball 0 R) :
    g.edist (f x) (f y) < ENNReal.ofReal
      (h * (2 * L * M36.auy g0 R)) := by
  have hball := M36.bf2 g0 hR
  have hdist : ‖x - y‖ < 2 * M36.auy g0 R := by
    rw [hball, Metric.mem_ball, dist_zero_right] at hx hy
    exact (norm_sub_le x y).trans_lt (by linarith)
  have hbound := wI6 g (hball ▸ Metric.isOpen_ball)
    (hball ▸ convex_ball (0 : E) (M36.auy g0 R))
    hf (mul_pos hh hL) d7 hx hy
  apply hbound.trans_lt
  apply ENNReal.ofReal_lt_ofReal_iff (by
    have jD := (M36.bPU g0 R).mpr hR
    positivity) |>.mpr
  nlinarith only [mul_lt_mul_of_pos_left hdist (mul_pos hh hL)]
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type*} [Qb M] [Qf E M]
  [Qi (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
noncomputable def lL4 (N : d9 g) :
    Qx IC (𝓡 3) e8 M ∞ where
  toFun := N.cO
  invFun := N.dD
  source := univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
  target := N.carrier
  map_source' := fun z hz => b6y N z hz
  map_target' := N.aa3
  left_inv' := fun z hz => bPV N z hz
  right_inv' := fun _ hx => bk7 N hx
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := N.rO
  contMDiffOn_toFun := N.acz
  contMDiffOn_invFun := N.afX
theorem wI4 (N : d9 g) {b : ℝ} (hb : b < N.epsilon⁻¹) :
    N.region (-b) b = N.cO '' (univ ×ˢ Ioo (-b) b) := by
  ext x
  constructor
  · intro hx
    exact ⟨N.dD x, ⟨mem_univ _, hx.2⟩, bk7 N hx.1⟩
  · rintro ⟨z, hz, rfl⟩
    have hsource : z ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨mem_univ _, by linarith [hz.2.1], hz.2.2.trans hb⟩
    refine ⟨b6y N z hsource, ?_⟩
    rw [bPV N z hsource]
    exact hz.2
theorem pqj [T2Space M] (N : d9 g)
    {b : ℝ} (hb0 : 0 < b) (hb : b < N.epsilon⁻¹) :
    closure (N.region (-b) b) = N.cO '' (univ ×ˢ Icc (-b) b) := by
  have hcl : closure (univ ×ˢ Ioo (-b) b : Set e8) =
      univ ×ˢ Icc (-b) b := by
    rw [closure_prod_eq, closure_univ, closure_Ioo (neg_lt_self hb0).ne]
  have hcompact : Qj (closure (univ ×ˢ Ioo (-b) b : Set e8)) := by
    rw [hcl]
    exact isCompact_univ.prod isCompact_Icc
  have hsource : closure (univ ×ˢ Ioo (-b) b : Set e8) ⊆
      (lL4 N).source := by
    rw [hcl]
    intro z hz
    exact ⟨mem_univ _, by linarith [hz.2.1], hz.2.2.trans_lt hb⟩
  have h := (lL4 N).toOpenPartialHomeomorph.eTH
    hcompact hsource
  rw [hcl] at h
  rw [wI4 N hb]
  exact h.symm
theorem pqh [T2Space M] (N : d9 g)
    {b : ℝ} (hb0 : 0 < b) (hb : b < N.epsilon⁻¹) :
    closure (N.region (-b) b) ⊆ N.carrier := by
  rw [pqj N hb0 hb]
  rintro _ ⟨z, hz, rfl⟩
  exact b6y N z ⟨mem_univ _, by linarith [hz.2.1], hz.2.2.trans_lt hb⟩
theorem wI1 [T2Space M] (N : d9 g)
    {b : ℝ} (hb0 : 0 < b) (hb : b < N.epsilon⁻¹)
    {x : M} (hx : x ∈ frontier (N.region (-b) b)) :
    x ∈ N.carrier ∧ |(N.dD x).2| = b := by
  have hcl := frontier_subset_closure hx
  have hxN := pqh N hb0 hb hcl
  have hnot : x ∉ N.region (-b) b := by
    simpa only [(bXK N (-b) b).interior_eq] using hx.2
  rw [pqj N hb0 hb] at hcl
  obtain ⟨z, hz, rfl⟩ := hcl
  have hs : z ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨mem_univ _, by linarith [hz.2.1], hz.2.2.trans_lt hb⟩
  have heq := bPV N z hs
  refine ⟨hxN, ?_⟩
  rw [heq]
  have hno : ¬ (-b < z.2 ∧ z.2 < b) := by
    intro hi
    apply hnot
    exact ⟨hxN, by rw [heq]; exact hi⟩
  rcases le_total z.2 0 with hneg | hpos
  · rw [abs_of_nonpos hneg]
    push Not at hno
    have hlo : z.2 = -b := by
      by_contra hn
      have hgt : -b < z.2 := lt_of_le_of_ne hz.2.1 (Ne.symm hn)
      linarith [hno hgt]
    linarith
  · rw [abs_of_nonneg hpos]
    push Not at hno
    exact le_antisymm hz.2.2 (hno (by linarith))
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance ae9P :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae9Q :
    Qk ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {g0 : k5} {K : agd} {P : aEX}
  {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem wIv
    (event : amG g0 K P slice metric T)
    {q : (slice event.kQ).carrier} (hq : q ∈ event.aBF) :
    Tendsto (fun t => aax
      ((event.aiO.metric t).c7 (extChartAt (𝓡 3) q).symm)
        (extChartAt (𝓡 3) q q)) (𝓝[<] T)
      (𝓝 (aax (event.ani.c7
        (event.aaA.map ∘ (extChartAt (𝓡 3) q).symm)) (extChartAt (𝓡 3) q q))) := by
  let c := extChartAt (𝓡 3) q
  let U := c.target ∩ c.symm ⁻¹' event.aBF
  have hU : IsOpen U :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) event.aBF_open
  have lC : U ⊆ c.target := inter_subset_left
  have l7 : c.symm '' U ⊆ event.aBF := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hc := (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).mono lC
  have hf := event.aaA.agA.comp hc (fun x hx => hx.2)
  have hx : c q ∈ U := ⟨c.map_source (mem_extChartAt_source q), by
    change c.symm (c q) ∈ event.aBF
    rwa [c.left_inv (mem_extChartAt_source q)]⟩
  exact lLS event.cm7 q hq
    hU lC l7 hf hx
theorem pp6
    (event : amG g0 K P slice metric T)
    {q : (slice event.kQ).carrier} (hq : q ∈ event.aBF)
    (v w : Qd (𝓡 3) q) :
    Tendsto (fun t => (event.aiO.metric t).inner q v w) (𝓝[<] T)
      (𝓝 (event.ani.inner (event.aaA.map q)
        (mfderiv (𝓡 3) (𝓡 3) event.aaA.map q v)
        (mfderiv (𝓡 3) (𝓡 3) event.aaA.map q w))) := by
  let c := extChartAt (𝓡 3) q
  let p := c q
  have hp : p ∈ c.target := c.map_source (mem_extChartAt_source q)
  have hcp : c.symm p = q := c.left_inv (mem_extChartAt_source q)
  have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm p).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hp
  obtain ⟨a, ha⟩ := hi.surjective v
  obtain ⟨b, hb⟩ := hi.surjective w
  have hc := (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hp)
  have hl := event.aaA.agA.contMDiffAt
    (event.aBF_open.mem_nhds (show c.symm p ∈ event.aBF by rwa [hcp]))
  have hderiv := mfderiv_comp p (hl.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))
  have yA (t : ℝ) : (event.aiO.metric t).c7 c.symm p a b =
      (event.aiO.metric t).inner q v w := by
    change (event.aiO.metric t).inner (c.symm p)
      (mfderiv (𝓡 3) (𝓡 3) c.symm p a) (mfderiv (𝓡 3) (𝓡 3) c.symm p b) = _
    rw [ha, hb, hcp]
  have lLT : event.ani.c7
      (event.aaA.map ∘ c.symm) p a b =
      event.ani.inner (event.aaA.map q)
        (mfderiv (𝓡 3) (𝓡 3) event.aaA.map q v)
        (mfderiv (𝓡 3) (𝓡 3) event.aaA.map q w) := by
    change event.ani.inner (event.aaA.map (c.symm p))
      (mfderiv (𝓡 3) (𝓡 3) (event.aaA.map ∘ c.symm) p a)
      (mfderiv (𝓡 3) (𝓡 3) (event.aaA.map ∘ c.symm) p b) = _
    rw [hderiv]
    change event.ani.inner (event.aaA.map (c.symm p))
      (mfderiv (𝓡 3) (𝓡 3) event.aaA.map (c.symm p)
        (mfderiv (𝓡 3) (𝓡 3) c.symm p a))
      (mfderiv (𝓡 3) (𝓡 3) event.aaA.map (c.symm p)
        (mfderiv (𝓡 3) (𝓡 3) c.symm p b)) = _
    rw [ha, hb, hcp]
  have hconv : Tendsto (fun t => (event.aiO.metric t).c7 c.symm p)
      (𝓝[<] T) (𝓝 (event.ani.c7
        (event.aaA.map ∘ c.symm) p)) :=
    continuous_fst.continuousAt.tendsto.comp (wIv event hq)
  have heval := (ContinuousLinearMap.apply ℝ ℝ b).continuous.continuousAt.tendsto.comp
    ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a).continuous.continuousAt.tendsto.comp hconv)
  change Tendsto (fun t => (event.aiO.metric t).c7 c.symm p a b)
    (𝓝[<] T) (𝓝 (event.ani.c7
      (event.aaA.map ∘ c.symm) p a b)) at heval
  simpa only [yA, lLT] using heval
theorem wIw
    (event : amG g0 K P slice metric T)
    {f : E → (slice event.kQ).carrier} {x : E}
    (hf : Jb (𝓡 3) (𝓡 3) ∞ f x) (hx : f x ∈ event.aBF)
    (v w : E) :
    Tendsto (fun t => (event.aiO.metric t).c7 f x v w) (𝓝[<] T)
      (𝓝 (event.ani.c7 (event.aaA.map ∘ f) x v w)) := by
  have hl := event.aaA.agA.contMDiffAt (event.aBF_open.mem_nhds hx)
  have hd := mfderiv_comp x (hl.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have h := pp6 event hx
    (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w)
  change Tendsto (fun t => (event.aiO.metric t).inner (f x)
    (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w)) (𝓝[<] T)
      (𝓝 (event.ani.inner (event.aaA.map (f x))
        (mfderiv (𝓡 3) (𝓡 3) (event.aaA.map ∘ f) x v)
        (mfderiv (𝓡 3) (𝓡 3) (event.aaA.map ∘ f) x w)))
  rw [hd]
  exact h
theorem wIt
    (event : amG g0 K P slice metric T)
    {f : E → (slice event.kQ).carrier} {x : E}
    (hf : Jb (𝓡 3) (𝓡 3) ∞ f x) (hx : f x ∈ event.aBF)
    (v : E) {L : ℝ} (hbound : ∀ᶠ t in 𝓝[<] T,
      (event.aiO.metric t).c7 f x v v ≤ L) :
    event.ani.c7 (event.aaA.map ∘ f) x v v ≤ L :=
  le_of_tendsto (wIw event hf hx v v) hbound
end PoincareMT.rH
end
section
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.rH
open M36 abq
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable def a5P (g h : RiemannianMetric 3 E) (x : E) :
    E →L[ℝ] E →L[ℝ] E :=
  aaZ h.jd x -
    aaZ g.jd x
noncomputable def aUL (g h : RiemannianMetric 3 E) :
    r6 3 E 2 :=
  fun x v => h.inner x (v 0) (v 1) - g.inner x (v 0) (v 1)
theorem gEP (g h : RiemannianMetric 3 E) :
    vX (aUL g h) :=
  (ev7 h).sub (ev7 g)
theorem jN7 {g : RiemannianMetric 3 E}
    (D : aO g) {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : Qs ℝ ∞ B) (x u v w : E) :
    fderiv ℝ (fun y => B y v w) x u =
      D.j7 (k := 2) (fun y a => B y (a 0) (a 1)) x ![u, v, w] +
        B x (aaZ g.jd x u v) w +
        B x v (aaZ g.jd x u w) := by
  have hh := D.dNo (ebg hB)
    (q := id) (V := fun i (_ : E) => (![v, w] : Fin 2 → E) i) (p := x)
    differentiableAt_id (fun i => differentiableAt_const ((![v, w] : Fin 2 → E) i)) u
  simpa [id_eq, aO.c76,
    ah8.bp4, Fin.sum_univ_two, Function.update,
    add_assoc] using hh
theorem ppF {g : RiemannianMetric 3 E}
    (D : aO g) (h : RiemannianMetric 3 E) :
    D.j7 (fun x v => h.inner x (v 0) (v 1)) =
      D.j7 (aUL g h) := by
  unfold aUL
  rw [D.cYN
    (ev7 h) (ev7 g)]
  funext x v
  have hz := D.hk9 x (v 0) (v 1) (v 2)
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv, hz, sub_zero]
theorem ppy {g h : RiemannianMetric 3 E}
    (D : aO g) (D' : aO h) (x u v w : E) :
    2 * h.inner x (a5P g h x u v) w =
      D.j7 (aUL g h) x ![u, v, w] +
      D.j7 (aUL g h) x ![v, w, u] -
      D.j7 (aUL g h) x ![w, u, v] := by
  have hB : Qs ℝ ∞ h.jd :=
    contDiff_iff_contDiffAt.mpr h.afL
  have h1 := jN7 D hB x u v w
  have h2 := jN7 D hB x v w u
  have h3 := jN7 D hB x w u v
  simp only [RiemannianMetric.jd] at h1 h2 h3
  erw [ppF D h] at h1 h2 h3
  have hk := D'.bZK x u v w
  rw [D'.bbL] at hk
  change 2 * h.inner x (aaZ h.jd x u v) w = _ at hk
  erw [h1, h2, h3] at hk
  have hs (a b : E) := cqW
    ((g.afL x).differentiableAt (by simp))
    (Filter.Eventually.of_forall fun y a b => g.symm y a b) a b
  erw [hs v w, hs w u, h.symm x v, h.symm x
    (aaZ g.jd x w v) u,
    h.symm x w (aaZ g.jd x v u), hs v u] at hk
  have hcancel : 2 * h.inner x (aaZ h.jd x u v) w =
      D.j7 (aUL g h) x ![u, v, w] +
      D.j7 (aUL g h) x ![v, w, u] -
      D.j7 (aUL g h) x ![w, u, v] +
      2 * h.inner x (aaZ g.jd x u v) w := by
    convert hk using 1
    ring!
  simp only [a5P, sub_apply, map_sub]
  linarith! only [hcancel]
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.rH
open PoincareMT.aaI PoincareMT.M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 800000 in
theorem lLz :
    ∃ C : ℝ, 0 < C ∧ ∀ {epsilon : ℝ}, 0 < epsilon → epsilon ≤ 1 →
      ∀ {B : abl}, acF epsilon 0 B →
      4 ≤ ⌊epsilon⁻¹⌋₊ → ∀ z : e8,
      z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ → ∀ j ≤ 4,
        ‖iteratedFDeriv ℝ j (amj B z.1 z.2) 0‖ ≤ C := by
  choose A hA aUl using fun j : Fin 5 => jLa j
  let C : ℝ := 1 + ∑ j : Fin 5, (A j + ‖iteratedFDeriv ℝ j asv 0‖)
  have hsum : 0 ≤ ∑ j : Fin 5, (A j + ‖iteratedFDeriv ℝ j asv 0‖) :=
    Finset.sum_nonneg fun j _ => add_nonneg (hA j).le (norm_nonneg _)
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro epsilon hepsilon cQ B hB horder z hz j hj
  let k : Fin 5 := ⟨j, by omega⟩
  have heq : amj B z.1 z.2 =
      fun p => aVP B z.1 z.2 p + asv p := by
    funext p
    ext u v
    have hh := congrArg (fun L : aaT 3 => L u v)
      (congrFun (dDw B z.1 z.2) p)
    change amj B z.1 z.2 p u v - asv p u v =
      aVP B z.1 z.2 p u v at hh
    change amj B z.1 z.2 p u v =
      aVP B z.1 z.2 p u v + asv p u v
    linarith only [hh]
  rw [heq, fun_iteratedFDeriv_add_apply
    ((gDm hB z hz).of_le (by exact_mod_cast le_top))
    (cmW.contDiffAt.of_le (by exact_mod_cast le_top))]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (aVP B z.1 z.2) 0‖ +
        ‖iteratedFDeriv ℝ j asv 0‖ := norm_add_le _ _
    _ ≤ A k * epsilon + ‖iteratedFDeriv ℝ j asv 0‖ :=
      add_le_add (aUl k hepsilon hB (hj.trans horder) z hz) le_rfl
    _ ≤ A k + ‖iteratedFDeriv ℝ j asv 0‖ := by
      nlinarith [hA k]
    _ ≤ ∑ l : Fin 5, (A l + ‖iteratedFDeriv ℝ l asv 0‖) :=
      Finset.single_le_sum
        (f := fun l : Fin 5 => A l + ‖iteratedFDeriv ℝ l asv 0‖)
        (fun l _ => add_nonneg (hA l).le (norm_nonneg _))
        (Finset.mem_univ k)
    _ ≤ C := by dsimp [C]; linarith
theorem ppr {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (cQ : epsilon ≤ 1 / 36) {B : abl}
    (hB : acF epsilon 0 B) (horder : 2 ≤ ⌊epsilon⁻¹⌋₊)
    (z : e8) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) (v : E) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ amj B z.1 z.2 0 v v := by
  have hnorm := (in8 hepsilon hB horder z hz).1
  have zL : |aVP B z.1 z.2 0 v v| ≤
      (18 * epsilon) * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖aVP B z.1 z.2 0‖ * ‖v‖ * ‖v‖ :=
        (aVP B z.1 z.2 0).le_opNorm₂ v v
      _ ≤ (18 * epsilon) * ‖v‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
          (norm_nonneg _)
      _ = _ := by ring
  have oq := fTf v
  have heq := congrArg (fun L : aaT 3 => L v v)
    (congrFun (dDw B z.1 z.2) 0)
  change amj B z.1 z.2 0 v v - asv 0 v v =
    aVP B z.1 z.2 0 v v at heq
  have hlo := (abs_le.mp zL).1
  nlinarith [mul_le_mul_of_nonneg_right cQ (sq_nonneg ‖v‖)]
theorem wHi :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type*} [Qb M] [Qf E M] [Qi (𝓡 3) ∞ M]
        {g : RiemannianMetric 3 M} (N : d9 g), N.epsilon ≤ 1 / 36 →
        4 ≤ ⌊N.epsilon⁻¹⌋₊ → ∀ z : e8,
        z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
        ∀ (gE : RiemannianMetric 3 E) (DE : aO gE),
          gE.jd =ᶠ[𝓝 0]
            amj (fun q v w => byE N q v w) z.1 z.2 →
          |DE.laplacian DE.aF 0 + 2 * DE.z6 0| ≤ C := by
  obtain ⟨B, _, hB⟩ := lLz
  obtain ⟨C, hC, hbound⟩ := jN3 3
    (show 0 < (1 / 2 : ℝ) by norm_num) B
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ g N cQ horder z hz gE DE heq
  have lZ : acF N.epsilon 0 (fun q v w => byE N q v w) :=
    N.aj0.close
  apply hbound gE DE 0
  · intro j hj
    rw [(heq.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
    exact hB N.epsilon_pos (by linarith) lZ horder z hz j hj
  · intro v
    change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ gE.jd 0 v v
    rw [heq.self_of_nhds]
    exact ppr N.epsilon_pos cQ lZ
      (by omega) z hz v
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem lpw {X : Type*} [Qb X]
    [Qf E X] [Qi (𝓡 3) ∞ X]
    {g : RiemannianMetric 3 X} {epsilon : ℝ} (R : amn g epsilon)
    (p : R.model.carrier) : (mfderiv (𝓡 3) (𝓡 3) R.forward p).IsInvertible := by
  have hopen : IsOpen R.carrier := R.bPm ▸ R.az5.isOpen_range
  have hp : R.forward p ∈ R.carrier := R.bPm ▸ mem_range_self p
  have yI := (R.aa6 p).mdifferentiableAt (by simp)
  have yQ := (R.yF.contMDiffAt (hopen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hinj := M36.fUF yI yQ
    (Filter.Eventually.of_forall R.tA)
  let L : E →L[ℝ] E := mfderiv (𝓡 3) (𝓡 3) R.forward p
  have hbij : Function.Bijective L := ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).mp hinj⟩
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2), rfl⟩
theorem wG9 {X : Type*} [Qb X]
    [Qf E X] [Qi (𝓡 3) ∞ X]
    {g : RiemannianMetric 3 X} {epsilon : ℝ} (R : amn g epsilon)
    {e : E → R.model.carrier} {x : E} (he : Jb (𝓡 3) (𝓡 3) ∞ e x)
    (hinv : (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible) :
    (mfderiv (𝓡 3) (𝓡 3) (R.forward ∘ e) x).IsInvertible := by
  rw [mfderiv_comp x ((R.aa6 (e x)).mdifferentiableAt (by simp))
    (he.mdifferentiableAt (by simp))]
  obtain ⟨L, hL⟩ := hinv
  obtain ⟨J, hJ⟩ := lpw R (e x)
  exact ⟨L.trans J, by rw [← hL, ← hJ]; rfl⟩
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : ℕ → Type}
  [∀ j, Qb (M j)] [∀ j, T3Space (M j)]
  [∀ j, Qf (Qa ℝ (Fin n)) (M j)]
  [∀ j, Qi (𝓡 n) ∞ (M j)] [∀ j, Qy (M j)]
theorem tzp
    (g : ∀ j, RiemannianMetric n (M j)) (p : ∀ j, M j)
    (hn : 1 ≤ n) (κ : ℝ) (hκ : 0 ≤ κ)
    (hcomplete : ∀ j, mC (g j))
    (D : ∀ j, aO (g j))
    (m5 : ∀ j x v,
      -(((n : ℝ) - 1) * κ) * (g j).inner x v v ≤ (D j).e4 x v v) :
    let X := fun k => (g k).toBasedMetricSpace (p k)
    letI (k : ℕ) : CompleteSpace (X k).carrier :=
      (g k).joq (hcomplete k)
    ∃ azd : ∀ δ R, 0 < δ → ∃ N : ℕ, ∀ k m,
      m ∈ b0p (X k).base δ R → m ≤ N,
    ∃ phi : ℕ → ℕ,
      ∃ S : aQW.{0},
        StrictMono phi ∧
          ProperSpace S.aoy.carrier ∧
          (∀ i, Metric.ball (S.stage (i + 1)).base (i : ℝ) ⊆
            Set.range (S.transition i)) ∧
          (∀ i, ∃ R : beS
              (fun j => ((bok X azd (phi j) i)
                |>.toaIy).toaxe)
              ((S.stage i).toaIy
                |>.toaxe),
            Tendsto
                (fun j => @Metric.hausdorffDist (R.ambient j).carrier
                  inferInstance (Set.range (R.left j)) (Set.range (R.right j)))
                atTop (𝓝 0) ∧
              cOf
                (fun j => (bok X azd (phi j) i)
                  |>.toaIy)
                (S.stage i).toaIy) := by
  dsimp
  letI (j : ℕ) : MetricSpace (M j) := (g j).toMetricSpace
  letI (j : ℕ) : CompleteSpace (M j) :=
    (g j).joq (hcomplete j)
  let X : ℕ → axe :=
    fun j => (g j).toBasedMetricSpace (p j)
  letI (j : ℕ) : CompleteSpace (X j).carrier :=
    (g j).joq (hcomplete j)
  have azd : ∀ δ R, 0 < δ → ∃ N : ℕ, ∀ k m,
      m ∈ b0p (X k).base δ R → m ≤ N := by
    intro δ R hδ
    let N : ℕ := ⌈akE n κ (3 * max R 1) /
      akE n κ (min (δ / 2) (max R 1) / 2)⌉₊
    refine ⟨N, ?_⟩
    intro k m hm
    exact tzn (g k) (p k) hn hδ hκ
      (hcomplete k) (D k) (fun x v => m5 k x v) hm
  obtain ⟨phi, S, jw, kZ, hinner, hreal⟩ :=
    tzq
      X azd
  refine ⟨azd, phi, S, jw, kZ, hinner, hreal⟩
theorem kGi
    (g : ∀ j, RiemannianMetric n (M j)) (p : ∀ j, M j)
    (hn : 1 ≤ n) (κ : ℝ) (hκ : 0 ≤ κ)
    (hcomplete : ∀ j, mC (g j))
    (D : ∀ j, aO (g j))
    (m5 : ∀ j x v,
      -(((n : ℝ) - 1) * κ) * (g j).inner x v v ≤ (D j).e4 x v v) :
    ∃ phi : ℕ → ℕ, ∃ S : aQW.{0},
      StrictMono phi ∧ ProperSpace S.aoy.carrier ∧
      (∀ x y : S.aoy.carrier, ∃ γ : ℝ → S.aoy.carrier,
        γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y) ∧
      aVe
        (fun j => (g (phi j)).toBasedMetricSpace (p (phi j))) S.aoy := by
  let X : ℕ → axe := fun j => (g j).toBasedMetricSpace (p j)
  letI (j : ℕ) : CompleteSpace (X j).carrier :=
    (g j).joq (hcomplete j)
  obtain ⟨azd, phi, S, jw, kZ, hinner, hreal⟩ :=
    tzp g p hn κ hκ hcomplete D m5
  have akM : ∀ j, ∀ x y : (X j).carrier, ∀ r ε : ℝ,
      0 < r → 0 < ε → r < dist x y →
        ∃ z, dist x z = r ∧ dist z y < dist x y - r + ε := by
    intro j x y r ε hr hε
    exact (g j).hN5 x y hr hε
  have ocQ : ∀ i, Nonempty (beS
      (fun j => ((bok X azd (phi j) i)
        |>.toaIy).toaxe)
      (S.stage i).toaIy.toaxe) := by
    intro i
    obtain ⟨R, _⟩ := hreal i
    exact ⟨R⟩
  have hcover := S.ocR hinner
  letI : ProperSpace S.aoy.carrier := kZ
  refine ⟨phi, S, jw, kZ, ?_, ?_⟩
  · exact S.tzr
      (aQW.ocS
        X azd akM phi S hcover ocQ)
  · exact aQW.tzs
      X azd akM phi S hcover ocQ
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.RiemannianMetric
theorem kGE
    {n : ℕ} {M : ℕ → Type u} [∀ j, Qb (M j)]
    [∀ j, T3Space (M j)] [∀ j, Qy (M j)]
    [∀ j, Qf (Qa ℝ (Fin n)) (M j)]
    [∀ j, Qi (𝓡 n) ∞ (M j)]
    (g : ∀ j, PoincareMT.RiemannianMetric n (M j))
    (D : ∀ j, PoincareMT.aO (g j))
    (hc : ∀ j, PoincareMT.mC (g j)) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ j (x : M j) (v w : Qd (𝓡 n) x),
      -K ≤ (D j).oH x v w)
    (p : ∀ j, M j) {Y : axe.{u}} [ProperSpace Y.carrier]
    (hconv : aVe
      (fun j => (g j).toBasedMetricSpace (p j)) Y)
    {r R c c' : ℝ} (hr : 0 < r) (hcc' : c < c')
    (aLC : ∀ y : Y.carrier, r ≤ dist Y.base y → dist Y.base y ≤ R →
      ∀ s : ℝ, 0 < s → ∃ q : Y.carrier, dist y q < s ∧
        c' * dist y q < dist Y.base q - dist Y.base y) :
    ∀ᶠ j in atTop, ∀ y : M j, r ≤ ((g j).edist (p j) y).toReal →
      ((g j).edist (p j) y).toReal ≤ R →
      ∀ s : ℝ, 0 < s → ∃ z : M j, ((g j).edist y z).toReal < s ∧
        c * ((g j).edist y z).toReal <
          ((g j).edist (p j) z).toReal - ((g j).edist (p j) y).toReal := by
  classical
  by_contra aKA
  have hbad := Filter.not_eventually.mp aKA
  let ρ : ℝ := max R 1
  have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRρ : R ≤ ρ := le_max_left _ _
  let L : ℝ := 3 * ρ
  have hL : 0 < L := by dsimp [L]; positivity
  have hRL : R < L := by dsimp [L]; linarith
  obtain ⟨δ, hδ, hpos, ahJ⟩ := hconv L hL
  have aMU : ∀ᶠ j in atTop, R < L + δ j := by
    have ht : Tendsto (fun j => L + δ j) atTop (𝓝 L) := by
      simpa using hδ.const_add L
    exact ht.eventually_const_lt hRL
  obtain ⟨φ, hφ, e8H⟩ := Filter.extraction_of_frequently_atTop (hbad.and_eventually aMU)
  have hH8 (j : ℕ) : ∃ y : M (φ j),
      r ≤ ((g (φ j)).edist (p (φ j)) y).toReal ∧
      ((g (φ j)).edist (p (φ j)) y).toReal ≤ R ∧
      ¬ (∀ s : ℝ, 0 < s → ∃ z : M (φ j), ((g (φ j)).edist y z).toReal < s ∧
        c * ((g (φ j)).edist y z).toReal <
          ((g (φ j)).edist (p (φ j)) z).toReal -
            ((g (φ j)).edist (p (φ j)) y).toReal) := by
    by_contra hnone
    apply (e8H j).1
    intro y hry hyR
    by_contra hno
    exact hnone ⟨y, hry, hyR, hno⟩
  choose y hyr hyR bZA using hH8
  let A : ℕ → aIy.{u} := fun j =>
    asB ((g j).toBasedMetricSpace (p j)) (L + δ j) (hpos j)
  let B : aIy.{u} := asB Y L hL
  let S := fCM A B ahJ
  let Sφ := S.comp φ hφ.tendsto_atTop
  let x : ∀ j, (A (φ j)).carrier := fun j =>
    ⟨y j, by
      let := (g (φ j)).toMetricSpace
      change dist (y j) (p (φ j)) < L + δ (φ j)
      rw [dist_comm]
      exact (hyR j).trans_lt (e8H j).2⟩
  have hx (j : ℕ) : dist (A (φ j)).base (x j) ≤ ρ := (hyR j).trans hRρ
  have hcompact : Qj (Metric.closedBall B.base (2 * ρ)) := by
    apply Subtype.isCompact_iff.mpr
    have heq : Subtype.val '' Metric.closedBall B.base (2 * ρ) =
        Metric.closedBall Y.base (2 * ρ) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hz
        have hzL : z ∈ Metric.ball Y.base L := by
          change dist z Y.base < L
          have hzd : dist z Y.base ≤ 2 * ρ := hz
          dsimp only [L]
          linarith
        exact ⟨⟨z, hzL⟩, hz, rfl⟩
    rw [heq]
    exact isCompact_closedBall Y.base (2 * ρ)
  obtain ⟨f, hf, y₀, _, ψ, hψ, hy₀⟩ :=
    e8I Sφ
      (show ρ < 2 * ρ by linarith) hcompact x hx
  let Sψ := Sφ.comp ψ hψ.tendsto_atTop
  have fCO : Sψ.bj2 (fun j => x (ψ j)) y₀ := hy₀
  have hrad := Sψ.e8G (fun j => x (ψ j)) y₀ fCO
  have fGV : r ≤ dist Y.base y₀.val :=
    ge_of_tendsto hrad (Eventually.of_forall (fun j => hyr (ψ j)))
  have eKw : dist Y.base y₀.val ≤ R :=
    le_of_tendsto hrad (Eventually.of_forall (fun j => hyR (ψ j)))
  have tqd : Y.base ≠ y₀.val := dist_pos.mp (hr.trans_le fGV)
  obtain ⟨q, hql, kT4, kT5⟩ :=
    Poincare.Alexandrov.nPt tqd K hcc'
      (aLC y₀.val fGV eKw)
  have hqL : q ∈ Metric.ball Y.base L := by
    rw [Metric.mem_ball, dist_comm]
    have htri := dist_triangle Y.base y₀.val q
    dsimp only [L]
    linarith
  let q₀ : B.carrier := ⟨q, hqL⟩
  have dxb : Sψ.bj2 (fun j => f (ψ j) q₀) q₀ :=
    (hf q₀).comp ψ hψ.tendsto_atTop
  have hpq := Sψ.e8G (fun j => f (ψ j) q₀) q₀ dxb
  have hyq := Sψ.dMl fCO dxb
  have ae3 := n94
    (fun j => g (φ (ψ j))) (fun j => D (φ (ψ j))) (fun j => hc (φ (ψ j)))
    hK (fun j => hsec (φ (ψ j))) (fun j => p (φ (ψ j)))
    (fun j => y (ψ j)) (fun j => (f (ψ j) q₀).val)
    hrad hyq hpq hql kT4 kT5
  obtain ⟨j, hj⟩ := ae3.exists
  exact bZA (ψ j) hj
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.RiemannianMetric
theorem ssY
    {n : ℕ} {M : ℕ → Type u} [∀ j, Qb (M j)]
    [∀ j, T3Space (M j)] [∀ j, Qy (M j)]
    [∀ j, Qf (Qa ℝ (Fin n)) (M j)]
    [∀ j, Qi (𝓡 n) ∞ (M j)]
    (g : ∀ j, PoincareMT.RiemannianMetric n (M j))
    (D : ∀ j, PoincareMT.aO (g j))
    (hc : ∀ j, PoincareMT.mC (g j)) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ j (x : M j) (v w : Qd (𝓡 n) x),
      -K ≤ (D j).oH x v w)
    (p : ∀ j, M j) {Y : axe.{u}} [ProperSpace Y.carrier]
    {L : ℝ} (hL : 0 < L) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hpos : ∀ j, 0 < L + δ j)
    (S : beS
      (fun j => (asB ((g j).toBasedMetricSpace (p j))
        (L + δ j) (hpos j)).toaxe)
      (asB Y L hL).toaxe)
    (u : ∀ j, (asB ((g j).toBasedMetricSpace (p j))
      (L + δ j) (hpos j)).carrier)
    (u₀ : (asB Y L hL).carrier) (hu : S.bj2 u u₀)
    {r R c c' : ℝ} (hr : 0 < r) (hR : 0 < R) (hcc' : c < c')
    (aMU : dist Y.base u₀.val + 2 * R < L)
    (aLC : ∀ y : Y.carrier, r ≤ dist u₀.val y → dist u₀.val y ≤ R →
      ∀ s : ℝ, 0 < s → ∃ q : Y.carrier, dist y q < s ∧
        c' * dist y q < dist u₀.val q - dist u₀.val y) :
    ∀ᶠ j in atTop, ∀ y : M j, r ≤ ((g j).edist (u j).val y).toReal →
      ((g j).edist (u j).val y).toReal ≤ R →
      ∀ s : ℝ, 0 < s → ∃ z : M j, ((g j).edist y z).toReal < s ∧
        c * ((g j).edist y z).toReal <
          ((g j).edist (u j).val z).toReal -
            ((g j).edist (u j).val y).toReal := by
  classical
  by_contra aKA
  let a := dist Y.base u₀.val
  let e := (L - a - 2 * R) / 4
  let ρ := a + e + R
  let σ := ρ + e
  have he : 0 < e := by dsimp [e, a]; linarith
  have hρσ : ρ < σ := by dsimp [σ]; linarith
  have hσL : σ < L := by dsimp [σ, ρ, e]; linarith
  let A : ℕ → aIy.{u} := fun j =>
    asB ((g j).toBasedMetricSpace (p j)) (L + δ j) (hpos j)
  let B : aIy.{u} := asB Y L hL
  have c8K : ∀ᶠ j in atTop, dist (A j).base (u j) < a + e :=
    (S.e8G u u₀ hu).eventually_lt_const (by change a < a + e; linarith)
  have hρL : ρ < L := hρσ.trans hσL
  have hrad : ∀ᶠ j in atTop, ρ < L + δ j := by
    have ht : Tendsto (fun j => L + δ j) atTop (𝓝 L) := by
      simpa using hδ.const_add L
    exact ht.eventually_const_lt hρL
  obtain ⟨φ, hφ, e8H⟩ := Filter.extraction_of_frequently_atTop
    ((Filter.not_eventually.mp aKA).and_eventually (c8K.and hrad))
  have hH8 (j : ℕ) : ∃ y : M (φ j),
      r ≤ ((g (φ j)).edist (u (φ j)).val y).toReal ∧
      ((g (φ j)).edist (u (φ j)).val y).toReal ≤ R ∧
      ¬ (∀ s : ℝ, 0 < s → ∃ z : M (φ j), ((g (φ j)).edist y z).toReal < s ∧
        c * ((g (φ j)).edist y z).toReal <
          ((g (φ j)).edist (u (φ j)).val z).toReal -
            ((g (φ j)).edist (u (φ j)).val y).toReal) := by
    by_contra hnone
    apply (e8H j).1
    intro y hry hyR
    by_contra hno
    exact hnone ⟨y, hry, hyR, hno⟩
  choose y hyr hyR bZA using hH8
  have bgC (j : ℕ) : ((g (φ j)).edist (p (φ j)) (y j)).toReal ≤ ρ := by
    let := (g (φ j)).toMetricSpace
    have htri := dist_triangle (p (φ j)) (u (φ j)).val (y j)
    have hcenter : dist (p (φ j)) (u (φ j)).val < a + e := (e8H j).2.1
    have o9 : dist (u (φ j)).val (y j) ≤ R := hyR j
    change dist (p (φ j)) (y j) ≤ ρ
    dsimp only [ρ]
    linarith
  let x : ∀ j, (A (φ j)).carrier := fun j => ⟨y j, by
    let := (g (φ j)).toMetricSpace
    change dist (y j) (p (φ j)) < L + δ (φ j)
    rw [dist_comm]
    exact (bgC j).trans_lt (e8H j).2.2⟩
  have hcompact : Qj (Metric.closedBall B.base σ) := by
    apply Subtype.isCompact_iff.mpr
    have heq : Subtype.val '' Metric.closedBall B.base σ =
        Metric.closedBall Y.base σ := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hz
        exact ⟨⟨z, (show dist z Y.base ≤ σ from hz).trans_lt hσL⟩, hz, rfl⟩
    rw [heq]
    exact isCompact_closedBall Y.base σ
  let Sφ := S.comp φ hφ.tendsto_atTop
  obtain ⟨f, hf, y₀, _, ψ, hψ, hy₀⟩ :=
    e8I Sφ hρσ hcompact x bgC
  let Sψ := Sφ.comp ψ hψ.tendsto_atTop
  have fCO : Sψ.bj2 (fun j => x (ψ j)) y₀ := hy₀
  have jnm : Sψ.bj2 (fun j => u (φ (ψ j))) u₀ :=
    (hu.comp φ hφ.tendsto_atTop).comp ψ hψ.tendsto_atTop
  have hdist := Sψ.dMl jnm fCO
  have fGV : r ≤ dist u₀.val y₀.val :=
    ge_of_tendsto hdist (Eventually.of_forall (fun j => hyr (ψ j)))
  have eKw : dist u₀.val y₀.val ≤ R :=
    le_of_tendsto hdist (Eventually.of_forall (fun j => hyR (ψ j)))
  obtain ⟨q, hql, kT4, kT5⟩ :=
    Poincare.Alexandrov.nPt
      (dist_pos.mp (hr.trans_le fGV)) K hcc' (aLC y₀.val fGV eKw)
  have hqL : q ∈ Metric.ball Y.base L := by
    rw [Metric.mem_ball, dist_comm]
    have htri := dist_triangle Y.base u₀.val q
    have jgj := dist_triangle u₀.val y₀.val q
    linarith
  let q₀ : B.carrier := ⟨q, hqL⟩
  have dxb : Sψ.bj2 (fun j => f (ψ j) q₀) q₀ :=
    (hf q₀).comp ψ hψ.tendsto_atTop
  have hpq := Sψ.dMl jnm dxb
  have hyq := Sψ.dMl fCO dxb
  have ae3 := n94
    (fun j => g (φ (ψ j))) (fun j => D (φ (ψ j))) (fun j => hc (φ (ψ j)))
    hK (fun j => hsec (φ (ψ j))) (fun j => (u (φ (ψ j))).val)
    (fun j => y (ψ j)) (fun j => (f (ψ j) q₀).val)
    hdist hyq hpq hql kT4 kT5
  obtain ⟨j, hj⟩ := ae3.exists
  exact bZA (ψ j) hj
end PoincareMT.RiemannianMetric
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
theorem PoincareMT.RiemannianMetric.tp0
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qq M]
    [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) (D : PoincareMT.aO g)
    (hc : PoincareMT.mC g) (p x : M) (hpx : p ≠ x)
    {U : Set M} (hU : IsOpen U) {ι : Type*} {f h : ι → M → ℝ}
    (hf : ∀ i, Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i) U)
    (hh : ∀ i, Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i) U)
    (hball : ∀ y, g.edist p y ≤ g.edist p x → y ∈ U)
    {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hpair : ∀ i y, y ∈ U →
      g.cV y (D.gradient (f i) y) ≤ 1 ∧
      g.cV y (D.gradient (h i) y) ≤ 1 ∧
      g.inner y (D.gradient (f i) y) (D.gradient (h i) y) ≤ -1 + 2 * δ)
    (agQ : ∀ i y, y ∈ U → ∀ v : Qd (𝓡 n) y,
      D.k8 (f i) y v v ≤ C * g.inner y v v ∧
      D.k8 (h i) y v v ≤ C * g.inner y v v) :
    ∃ (V : Set M) (rho : M → ℝ), IsOpen V ∧ x ∈ V ∧
      Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho V ∧
      rho x = (g.edist p x).toReal ∧
      (∀ y ∈ V, (g.edist p y).toReal ≤ rho y) ∧
      g.inner x (D.gradient rho x) (D.gradient rho x) = 1 ∧
      ∀ i, |g.inner x (D.gradient rho x) (D.gradient (f i) x)| ≤
        4 * Real.sqrt δ + |f i x - f i p| / (g.edist p x).toReal +
          C * (g.edist p x).toReal / 2 ∧
      |g.inner x (D.gradient rho x) (D.gradient (h i) x)| ≤
        4 * Real.sqrt δ + |f i x - f i p| / (g.edist p x).toReal +
          C * (g.edist p x).toReal / 2 := by
  have hsum (i : ι) (y : M) (hy : y ∈ U) :
      g.cV y (D.gradient (f i) y + D.gradient (h i) y) ≤ 2 * Real.sqrt δ := by
    let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    obtain ⟨hfn, hhn, hfh⟩ := hpair i y hy
    change ‖D.gradient (f i) y‖ ≤ 1 at hfn
    change ‖D.gradient (h i) y‖ ≤ 1 at hhn
    change ⟪D.gradient (f i) y, D.gradient (h i) y⟫_ℝ ≤ -1 + 2 * δ at hfh
    change ‖D.gradient (f i) y + D.gradient (h i) y‖ ≤ 2 * Real.sqrt δ
    have hf2 : ‖D.gradient (f i) y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (D.gradient (f i) y)]
    have hh2 : ‖D.gradient (h i) y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (D.gradient (h i) y)]
    have heq := norm_add_sq_real (D.gradient (f i) y) (D.gradient (h i) y)
    nlinarith [Real.sq_sqrt hδ, Real.sqrt_nonneg δ,
      norm_nonneg (D.gradient (f i) y + D.gradient (h i) y)]
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
    g.bzJ hc p x
  have n9Y : g.og γ (Icc 0 1) := by
    intro t ht
    apply hγ t
    constructor <;> linarith [ht.1, ht.2]
  have hmin' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1) := by
    simpa only [hγ0, hγ1] using hmin
  have hγU : MapsTo γ (Icc (0 : ℝ) 1) U := by
    intro t ht
    apply hball
    have hm := hmin 0 (by simp) t ht
    simp only [hγ0, zero_sub, abs_neg, abs_of_nonneg ht.1] at hm
    rw [hm]
    exact mul_le_of_le_one_left' (by exact_mod_cast ht.2)
  obtain ⟨V, rho, hV, hxV, jD, hvalue, j4, oR, hunit⟩ :=
    g.n9Z D hc n9Y
      (by simpa only [hγ0, hγ1] using hpx) hmin'
  have hbounds (i : ι) :
      |g.inner (γ 1) (D.gradient rho (γ 1)) (D.gradient (f i) (γ 1))| ≤
        4 * Real.sqrt δ + |f i (γ 1) - f i (γ 0)| /
          (g.edist (γ 0) (γ 1)).toReal +
          C * (g.edist (γ 0) (γ 1)).toReal / 2 ∧
      |g.inner (γ 1) (D.gradient rho (γ 1)) (D.gradient (h i) (γ 1))| ≤
        4 * Real.sqrt δ + |f i (γ 1) - f i (γ 0)| /
          (g.edist (γ 0) (γ 1)).toReal +
          C * (g.edist (γ 0) (γ 1)).toReal / 2 := by
    obtain ⟨_, other, _, _, _, _, _, abZ, _, aDS, c8J⟩ :=
      g.tp1 D hc n9Y
        (by simpa only [hγ0, hγ1] using hpx) hmin' hU (hf i) (hh i) hγU
        (by positivity : 0 ≤ 2 * Real.sqrt δ) hC
        (fun t ht => hsum i (γ t) (hγU ht))
        (fun t ht v => (agQ i (γ t) (hγU ht) v).1)
        (fun t ht v => (agQ i (γ t) (hγU ht) v).2)
    have heq : D.gradient rho (γ 1) = D.gradient other (γ 1) := oR.trans abZ.symm
    rw [heq]
    constructor
    · convert aDS using 1; ring
    · convert c8J using 1; ring
  simp only [hγ0, hγ1] at hxV hvalue j4
  refine ⟨V, rho, hV, hxV, jD, hvalue, j4, hγ1 ▸ hunit, ?_⟩
  intro i
  have hb := hbounds i
  simp only [hγ0] at hb
  exact hγ1 ▸ hb
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
theorem tqq
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) (D : PoincareMT.aO g)
    (hc : PoincareMT.mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ y : M, ∀ v w : TangentSpace (𝓡 n) y,
      -K ≤ D.oH y v w)
    (p : M) {r₀ r₁ R₀ R₁ T ε η δ a b : ℝ}
    (hT : 0 < T) (hTr : T < r₀) (hr : r₀ < r₁)
    (hrR : r₁ < R₀) (hR : R₀ < R₁)
    (hε : 0 < ε) (hη : 0 < η) (ha : 0 < a) (hab : a < b)
    (hinner : r₁ + ε < a) (o9 : b < R₀ - ε)
    (cQ : (δ + 2 * ε) / T +
      (4 / (3 * (r₀ - T)) + K * (R₁ + T) / 4 + η) * T / 2 < 1)
    (ow : ∀ x : M, r₁ < (g.edist p x).toReal → (g.edist p x).toReal < R₀ →
      ∃ q : M, T ≤ (g.edist x q).toReal ∧
        (g.edist p x).toReal + (g.edist x q).toReal - (g.edist p q).toReal ≤ δ) :
    let H := 4 / (3 * (r₀ - T)) + K * (R₁ + T) / 4 + η
    let L := 1 - (δ + 2 * ε) / T - H * T / 2
    ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      IsProperMap ((Set.Ioo a b).restrictPreimage f) ∧
      (∀ x : M, f x ∈ Set.Ioo a b → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0) ∧
      (∀ x : M, f x ∈ Set.Ioo a b →
        r₁ < (g.edist p x).toReal ∧ (g.edist p x).toReal < R₀) ∧
      ∀ x : M, r₁ < (g.edist p x).toReal → (g.edist p x).toReal < R₀ →
        |f x - (g.edist p x).toReal| ≤ ε ∧
        L ≤ g.cV x (D.gradient f x) ∧
        g.cV x (D.gradient f x) ≤ 1 + η ∧
        ∀ v : TangentSpace (𝓡 n) x, D.k8 f x v v ≤ H * g.inner x v v := by
  dsimp only
  let H := 4 / (3 * (r₀ - T)) + K * (R₁ + T) / 4 + η
  let L := 1 - (δ + 2 * ε) / T - H * T / 2
  have hL : 0 < L := by dsimp only [L, H]; linarith only [cQ]
  obtain ⟨u, hu, hub⟩ := g.tqh D hc hK hsec
    p (r := r₀) (R := R₁) hT hTr hε hη
  have hcompact (s : ℝ) : IsCompact {x : M | (g.edist p x).toReal ≤ s} := by
    apply (g.aEl hc p s).of_isClosed_subset
    · exact isClosed_le (g.aSv p) continuous_const
    · intro x hx
      exact (ENNReal.ofReal_toReal (g.edist_ne_top p x)).symm.le.trans
        (ENNReal.ofReal_le_ofReal hx)
  obtain ⟨f, S, hf, _, _, heq, sW, kZ⟩ :=
    PoincareMT.nL1
      (fun x => (g.edist p x).toReal) (g.aSv p) hu
      hr hrR hR ha hab hinner o9 (hcompact r₀) (hcompact R₀)
      (fun x hx hy => (hub x hx hy).1)
  have hbound (x : M) (hx : r₁ < (g.edist p x).toReal)
      (hy : (g.edist p x).toReal < R₀) :
      |f x - (g.edist p x).toReal| ≤ ε ∧
        L ≤ g.cV x (D.gradient f x) ∧
        g.cV x (D.gradient f x) ≤ 1 + η ∧
        ∀ v : TangentSpace (𝓡 n) x, D.k8 f x v v ≤ H * g.inner x v v := by
    have hux := hub x (hr.trans hx).le (hy.trans hR).le
    have hlocal := heq x hx hy
    have oR : D.gradient f x = D.gradient u x := by
      simp only [aO.gradient, Poincare.aMc hlocal]
    obtain ⟨q, hTq, hq⟩ := ow x hx hy
    obtain ⟨w, hw, hpair⟩ := hux.2.2.2 q hTq
    have hcs := D.b4x u x w
    rw [← D.aha, hw, mul_one] at hcs
    have tqr : ((g.edist p x).toReal + (g.edist x q).toReal -
        (g.edist p q).toReal + 2 * ε) / T ≤ (δ + 2 * ε) / T :=
      div_le_div_of_nonneg_right (by linarith) hT.le
    have jG : L ≤ g.cV x (D.gradient u x) := by
      have habs := neg_le_abs (g.inner x (D.gradient u x) w)
      dsimp only [L, H]
      linarith
    refine ⟨?_, oR ▸ jG, oR ▸ hux.2.1, ?_⟩
    · rw [hlocal.self_of_nhds]
      exact hux.1
    · intro v
      rw [D.dMH hlocal]
      exact hux.2.2.1 v
  refine ⟨f, hf, kZ, ?_, ?_, hbound⟩
  · intro x hx
    have hxb := sW x hx
    apply (g.b8S f x).mp
    exact hL.trans_le (hbound x hxb.1 hxb.2.1).2.1
  · intro x hx
    exact ⟨(sW x hx).1, (sW x hx).2.1⟩
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qt M] [Ja M] [T3Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
structure ckS (D : aO g) (Ω : Set M)
    (K : ℝ → M → M → ℝ) : Prop where
  continuous : Ql (fun p : (M × M) × Ioi (0 : ℝ) =>
    K p.2 p.1.1 p.1.2)
  smooth : Qh (((𝓡 n).prod (𝓡 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
    (fun p : (M × M) × ℝ => K p.2 p.1.1 p.1.2) ((Ω ×ˢ Ω) ×ˢ Ioi 0)
  nonneg : ∀ t, 0 < t → ∀ x y, 0 ≤ K t x y
  positive : ∀ t, 0 < t → ∀ x ∈ Ω, ∀ y ∈ Ω, 0 < K t x y
  d4F : ∀ t, 0 < t → ∀ x y, x ∉ Ω ∨ y ∉ Ω → K t x y = 0
  aKK_equation : ∀ t, 0 < t → ∀ x ∈ Ω, ∀ y,
    Qr (fun s => K s x y) (D.laplacian (fun z => K t z y) x) t
  symmetric : ∀ t, 0 < t → ∀ x y, K t x y = K t y x
  semigroup : ∀ s t, 0 < s → 0 < t → ∀ x y,
    Integrable (fun z => K s x z * K t z y) (g.e6.restrict Ω) ∧
    K (s + t) x y = ∫ z in Ω, K s x z * K t z y ∂g.e6
  mass : ∀ t, 0 < t → ∀ x,
    Integrable (K t x) (g.e6.restrict Ω) ∧
    (∫ y in Ω, K t x y ∂g.e6) ≤ 1
  initial : ∀ φ : M → ℝ, Qg φ (closure Ω) → ∀ x ∈ Ω,
    Tendsto (fun t => ∫ y in Ω, K t x y * φ y ∂g.e6)
      (𝓝[Ioi 0] (0 : ℝ)) (𝓝 (φ x))
theorem crM (D : aO g)
    {Ω : Set M} (S : Poincare.Manifold.auB n Ω) :
    ckS D Ω (aC1 D S) where
  continuous := by
    apply (tmg D S).congr
    intro p
    exact (cfb D S p.2.property p.1.1 p.1.2).symm
  smooth := n8c D S
  nonneg := by
    intro t ht x y
    rw [cfb D S ht]
    exact dN6 D S t ht x y
  positive := by
    intro t ht x hx y hy
    rw [cfb D S ht]
    exact tmh D S t ht x y hx hy
  d4F := by
    intro t ht x y h
    rw [cfb D S ht]
    exact jmS D S t ht x y h
  aKK_equation := fun t ht x hx y =>
    tmi D S t ht x y hx
  symmetric := by
    intro t ht x y
    simp only [cfb D S ht]
    exact jm0 D S t ht x y
  semigroup := by
    intro s t hs ht x y
    simp only [cfb D S hs,
      cfb D S ht,
      cfb D S (add_pos hs ht)]
    exact kTa D S s t hs ht x y
  mass := by
    intro t ht x
    change Integrable (fun y => aC1 D S t x y)
      (g.e6.restrict Ω) ∧ _
    simp only [cfb D S ht]
    exact ⟨jmY D S t ht x,
      n8H D S t ht x⟩
  initial := fun _ hφ x hx => n8I D S hφ x hx
end PoincareMT.aO.Dirichlet
end
end
section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
noncomputable section
namespace PoincareMT.q6
namespace bsC
variable {m : ℕ} {u : aW → Qa ℝ (Fin m)}
  {V : Fin 2 → aW → Qa ℝ (Fin m)} {center : aW} {R : ℝ}
set_option maxHeartbeats 800000 in
theorem sTm (S : bsC u V center R)
    {r delta : ℝ} (_hr : 0 < r) (hrR : r < R) (hdelta : 0 ≤ delta)
    (aE5 : ∀ x ∈ Metric.ball center r, ‖u x - u center‖ ≤ delta)
    (cQ : 2 * S.constant * delta ≤ S.nu / 8)
    {phi : aW → ℝ} (jw : Qs ℝ ∞ phi) (hc : Qp phi)
    (hs : tsupport phi ⊆ Metric.ball center r) :
    S.nu / 4 * (∫ x in Metric.ball center r, (1 + ‖(V 0 x, V 1 x)‖ ^ 2) * phi x ^ 2) ≤
      (S.nu / 2 + S.constant ^ 2 / S.nu) * (∫ x, phi x ^ 2) +
      (32 * S.constant ^ 2 * delta ^ 2 / S.nu) *
        ∫ x, ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
  classical
  let O := Metric.ball center r
  let mu := volume.restrict (Metric.ball center R)
  let : IsFiniteMeasure mu := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let q (x : aW) := (V 0 x, V 1 x)
  let H := O.indicator (fun x => 1 + ‖q x‖ ^ 2)
  let W := O.indicator (fun _ => (1 : ℝ))
  let F (a : Fin m) (i : Fin 2) := O.indicator (S.cOV a i)
  let b (a : Fin m) := O.indicator (S.cYu a)
  let C0 := S.nu / 2 + S.constant ^ 2 / S.nu
  obtain ⟨oF, _, _, _, kM8, j8⟩ := jiE
    (p := 2) (by norm_num) hrR S.a8N
    (by simpa only [ENNReal.ofReal_ofNat] using S.bHT)
    (fun i => by simpa only [ENNReal.ofReal_ofNat] using S.bgN i) S.aUg
  simp only [ENNReal.ofReal_ofNat] at j8
  let U (a : Fin m) (x : aW) := oF x * (u x a - u center a)
  let DU (a : Fin m) (i : Fin 2) (x : aW) := oF x * V i x a +
    fderiv ℝ oF x (EuclideanSpace.single i 1) * (u x a - u center a)
  have hU (a : Fin m) (x : aW) (hx : x ∈ O) : U a x = (u x - u center) a := by
    simp only [U, (kM8 x hx).1, one_mul, PiLp.sub_apply]
  have hDU (a : Fin m) (i : Fin 2) (x : aW) (hx : x ∈ O) : DU a i x = V i x a := by
    simp only [DU, (kM8 x hx).1, (kM8 x hx).2, zero_apply, one_mul, zero_mul, add_zero]
  have hF (a : Fin m) (i : Fin 2) : MemLp (F a i) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball).mpr
      ((S.gnr.1 a i).mono_measure
        (Measure.restrict_mono (Metric.ball_subset_ball hrR.le) le_rfl))
  have hb (a : Fin m) : Integrable (b a) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((S.gnr.2 a).mono_measure
        (Measure.restrict_mono (Metric.ball_subset_ball hrR.le) le_rfl))
  have hH : Integrable H := by
    have hq : MemLp q 2 mu := memLp_prod_iff.mpr ⟨S.bgN 0, S.bgN 1⟩
    have hsq : MemLp (fun x => ‖q x‖ ^ 2) 1 mu := by
      simpa only [pow_two] using hq.norm.mul' hq.norm
    exact (integrable_indicator_iff measurableSet_ball).mpr
      ((memLp_one_iff_integrable.mp ((memLp_const (1 : ℝ)).add hsq)).mono_measure
        (Measure.restrict_mono (Metric.ball_subset_ball hrR.le) le_rfl))
  have hWI : MemLp W ⊤ volume :=
    memLp_indicator_const ⊤ measurableSet_ball 1 (Or.inr measure_ball_lt_top.ne)
  have mD (x : aW) : (∑ a, ∑ i, F a i x * U a x *
      fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 ≤
      (2 * S.constant) ^ 2 * delta ^ 2 * H x * W x *
        ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
    by_cases hx : x ∈ O
    · let d (i : Fin 2) := fderiv ℝ phi x (EuclideanSpace.single i 1)
      let w := u x - u center
      let v := (d 0 • w, d 1 • w)
      let A := S.asX (x, u x) (q x)
      have hpair : (∑ a, ∑ i, F a i x * U a x * d i) = A v := by
        have hp := jiF A (fun i => d i • w)
        convert hp using 1
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro i _
        simp only [F, indicator_of_mem hx, hU a x hx, cOV, PiLp.smul_apply,
          smul_eq_mul, A, q, w]
        ring
      have hv : ‖v‖ ^ 2 ≤ delta ^ 2 * (d 0 ^ 2 + d 1 ^ 2) := by
        have he : ‖v‖ ^ 2 = max (‖d 0 • w‖ ^ 2) (‖d 1 • w‖ ^ 2) := by
          rw [Prod.norm_def]
          rcases le_total ‖d 0 • w‖ ‖d 1 • w‖ with hle | hle
          · rw [max_eq_right hle, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) hle 2)]
          · rw [max_eq_left hle, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) hle 2)]
        rw [he]
        apply max_le
        · have ho := pow_le_pow_left₀ (norm_nonneg w) (aE5 x hx) 2
          simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          nlinarith [mul_le_mul_of_nonneg_left ho (sq_nonneg (d 0)),
            mul_nonneg (sq_nonneg delta) (sq_nonneg (d 1))]
        · have ho := pow_le_pow_left₀ (norm_nonneg w) (aE5 x hx) 2
          simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          nlinarith [mul_le_mul_of_nonneg_left ho (sq_nonneg (d 1)),
            mul_nonneg (sq_nonneg delta) (sq_nonneg (d 0))]
      have hAn : ‖A‖ ≤ S.constant * (1 + ‖q x‖) :=
        S.asX_bound _ (S.aKG (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball hrR.le hx))) _
      have hAv := pow_le_pow_left₀ (norm_nonneg (A v)) (A.le_opNorm v) 2
      have hAn2 := pow_le_pow_left₀ (norm_nonneg A) hAn 2
      have hA2 : ‖A‖ ^ 2 ≤ 4 * S.constant ^ 2 * (1 + ‖q x‖ ^ 2) := by
        have ho : (1 + ‖q x‖) ^ 2 ≤ 4 * (1 + ‖q x‖ ^ 2) := by
          nlinarith [sq_nonneg (‖q x‖ - 1)]
        nlinarith [mul_le_mul_of_nonneg_left ho (sq_nonneg S.constant)]
      have hm := mul_le_mul hA2 hv (sq_nonneg _) (by positivity)
      change _ ≤ _
      rw [hpair]
      simp only [H, W, indicator_of_mem hx, mul_one, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, mul_pow] at hAv
      dsimp only [d] at hm
      nlinarith
    · simp only [F, H, W, indicator_of_notMem hx, zero_mul, mul_zero, Finset.sum_const_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, le_refl]
  have atg (x : aW) : S.nu / 2 * H x - C0 ≤ ∑ a, ∑ i, F a i x * DU a i x := by
    by_cases hx : x ∈ O
    · simp only [F, H, indicator_of_mem hx, hDU _ _ x hx, cOV]
      rw [jiF]
      exact S.sTn (S.aKG (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball hrR.le hx))) (q x)
    · simp only [F, H, indicator_of_notMem hx, zero_mul, mul_zero, Finset.sum_const_zero, zero_sub]
      exact neg_nonpos.mpr (by dsimp [C0]; positivity [S.dxT])
  have hsource (x : aW) : (∑ a, b a x * U a x) ≤ 2 * S.constant * delta * H x := by
    by_cases hx : x ∈ O
    · simp only [b, H, indicator_of_mem hx, hU _ x hx, cYu]
      rw [g9L]
      have ha := S.g9M _ (S.aKG (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball hrR.le hx))) (q x)
      have hn := (S.source (x, u x) (q x)).le_opNorm (u x - u center)
      simp only [Real.norm_eq_abs] at hn
      have hm := mul_le_mul ha (aE5 x hx) (norm_nonneg _) (by positivity [S.an2])
      have hp : 0 ≤ S.constant * delta * (1 + ‖q x‖ ^ 2) := by positivity [S.an2]
      change S.source (x, u x) (q x) (u x - u center) ≤ _
      nlinarith [le_abs_self (S.source (x, u x) (q x) (u x - u center))]
    · simp only [b, H, indicator_of_notMem hx, zero_mul, Finset.sum_const_zero, mul_zero, le_refl]
  have kM9 : Qp (fun x => phi x ^ 2) := hc.of_isClosed_subset
    (isClosed_tsupport _) (tsupport_comp_subset (g := fun t : ℝ => t ^ 2) (by simp) phi)
  have cYv : MemLp (fun x => phi x ^ 2) ⊤ volume :=
    (show Continuous (fun x => phi x ^ 2) from jw.continuous.pow 2
      ).memLp_of_hasCompactSupport kM9
  have hGI : Integrable (fun x => ∑ i : Fin 2,
      (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2) := by
    apply integrable_finsetSum
    intro i _
    have hd := (jw.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))
    exact (hd.pow 2).integrable_of_hasCompactSupport
      ((hc.fderiv_apply (𝕜 := ℝ) _).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_comp_subset (g := fun t : ℝ => t ^ 2) (by simp) _))
  have he := nWn (p := 2) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) isOpen_ball
    (show 0 < S.nu / 2 by positivity [S.dxT]) (by linarith)
    (fun x => indicator_nonneg (fun y _ => by positivity) x)
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    hF hb (fun a => (j8 a).1) (fun a i => ((j8 a).2.2.2 i).1)
    (fun a i => ((j8 a).2.2.2 i).2) jw hc hs
    (fun a phi hp hpc hps => S.gnq hrR.le a hp hpc hps)
    atg hsource mD
    (memLp_one_iff_integrable.mp (cYv.mul' (memLp_one_iff_integrable.mpr hH)))
    (memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hGI).mul' hWI))
  have hHI : (∫ x, H x * phi x ^ 2) =
      ∫ x in O, (1 + ‖q x‖ ^ 2) * phi x ^ 2 := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only [H, O]
      by_cases hx : x ∈ Metric.ball center r <;> simp [hx]
  have hWG : (∫ x, W x * ∑ i : Fin 2,
      (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2) =
      ∫ x, ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ O
    · simp only [W, indicator_of_mem hx, one_mul]
    · have hd (i : Fin 2) : fderiv ℝ phi x (EuclideanSpace.single i 1) = 0 :=
        image_eq_zero_of_notMem_tsupport
          (f := fun y => fderiv ℝ phi y (EuclideanSpace.single i 1))
          (fun h => hx (hs (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1) h)))
      simp only [hd, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero]
  rw [hHI, hWG] at he
  convert he using 1 <;> ring
theorem kNa (S : bsC u V center R)
    {kappa : ℝ} (aaS : 0 < kappa) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ phi : aW → ℝ,
      Qs ℝ ∞ phi → Qp phi → tsupport phi ⊆ Metric.ball center r →
      (∫ x in Metric.ball center r, (1 + ‖(V 0 x, V 1 x)‖ ^ 2) * phi x ^ 2) ≤
        kappa * ∫ x, ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
  let C0 := S.nu / 2 + S.constant ^ 2 / S.nu
  let A := 16 * C0 / S.nu
  let B := 128 * S.constant ^ 2 / S.nu ^ 2
  have hnu := S.dxT
  have hC := S.an2
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have ht : Tendsto (fun t : ℝ => (A + B) * t ^ 2) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using (show Continuous (fun t : ℝ => (A + B) * t ^ 2) by fun_prop
      ).continuousAt (x := 0)
  have ht' : Tendsto (fun t : ℝ => 2 * S.constant * t) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using (show Continuous (fun t : ℝ => 2 * S.constant * t) by fun_prop
      ).continuousAt (x := 0)
  obtain ⟨eps, oQ, he⟩ := Metric.eventually_nhds_iff.mp
    ((ht.eventually (eventually_lt_nhds aaS)).and
      (ht'.eventually (eventually_lt_nhds (show (0 : ℝ) < S.nu / 8 by positivity))))
  let delta := eps / 2
  have hdelta : 0 < delta := half_pos oQ
  have hd : dist delta 0 < eps := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hdelta]
    exact half_lt_self oQ
  have hds := he hd
  have hu' : ContinuousAt u center := S.a8N.continuousAt
    (Metric.closedBall_mem_nhds center S.radius_pos)
  obtain ⟨rho, jD, gnu⟩ := Metric.continuousAt_iff.mp hu' delta hdelta
  let r := min (R / 2) (min delta (rho / 2))
  have hr : 0 < r := lt_min (half_pos S.radius_pos) (lt_min hdelta (half_pos jD))
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self S.radius_pos)
  have hrd : r ≤ delta := (min_le_right _ _).trans (min_le_left _ _)
  have a2A : r < rho := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self jD)
  have aE5 : ∀ x ∈ Metric.ball center r, ‖u x - u center‖ ≤ delta := by
    intro x hx
    simpa only [dist_eq_norm] using (gnu (Metric.mem_ball.mp hx |>.trans a2A)).le
  have hcoef : A * r ^ 2 + B * delta ^ 2 < kappa := by
    have hr2 := pow_le_pow_left₀ hr.le hrd 2
    have hm := mul_le_mul_of_nonneg_left hr2 hA
    nlinarith [hds.1]
  refine ⟨r, hr, hrR, fun phi hp hpc hps => ?_⟩
  have aQh := S.sTm hr hrR hdelta.le aE5 hds.2.le hp hpc hps
  have hpi := mul_le_mul_of_nonneg_left (nWo hr hp hpc hps) hC0
  let G := ∫ x, ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2
  have hG : 0 ≤ G := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc : 16 * C0 * r ^ 2 + 128 * S.constant ^ 2 * delta ^ 2 / S.nu < kappa * S.nu := by
    have hm := mul_lt_mul_of_pos_right hcoef hnu
    have heq : (A * r ^ 2 + B * delta ^ 2) * S.nu =
        16 * C0 * r ^ 2 + 128 * S.constant ^ 2 * delta ^ 2 / S.nu := by
      dsimp only [A, B]
      field_simp [hnu.ne']
    rwa [heq] at hm
  have hm := mul_le_mul_of_nonneg_right hc.le hG
  change S.nu / 4 * _ ≤ C0 * _ + _ * G at aQh
  change C0 * _ ≤ C0 * (4 * r ^ 2 * G) at hpi
  change _ ≤ kappa * G
  have he : (128 * S.constant ^ 2 * delta ^ 2 / S.nu) * G =
      4 * ((32 * S.constant ^ 2 * delta ^ 2 / S.nu) * G) := by ring
  nlinarith
theorem kNb (S : bsC u V center R)
    (k : Fin 2) {h : ℝ} (hh : h ≠ 0) (x : aW)
    (hx : x ∈ Metric.closedBall center R)
    (hy : x + h • EuclideanSpace.single k 1 ∈ Metric.closedBall center R)
    (xi : ℝ) (dx : Fin 2 → ℝ) :
    let H := 2 + ‖(V 0 (x + h • EuclideanSpace.single k 1),
      V 1 (x + h • EuclideanSpace.single k 1))‖ ^ 2 + ‖(V 0 x, V 1 x)‖ ^ 2
    S.nu / 4 * (∑ a : Fin m, ∑ i : Fin 2,
      (xi * oI k h (fun z => V i z a) x) ^ 2) ≤
      (∑ a : Fin m, ∑ i : Fin 2, oI k h (S.cOV a i) x *
        (xi ^ 2 * oI k h (fun z => V i z a) x +
          2 * xi * dx i * oI k h (fun z => u z a) x)) -
      (∑ a : Fin m, oI k h (S.cYu a) x *
        (xi ^ 2 * oI k h (fun z => u z a) x)) +
      (32 * S.constant ^ 2 / S.nu + 6 * S.constant) *
        ((H * xi ^ 2 + ∑ a : Fin m, H * (xi * oI k h (fun z => u z a) x) ^ 2) +
          ∑ a : Fin m, ∑ i : Fin 2, (dx i * oI k h (fun z => u z a) x) ^ 2) := by
  let y := x + h • EuclideanSpace.single k (1 : ℝ)
  let d (i : Fin 2) := h⁻¹ • (V i y - V i x)
  let w := h⁻¹ • (u y - u x)
  let H := 2 + ‖(V 0 y, V 1 y)‖ ^ 2 + ‖(V 0 x, V 1 x)‖ ^ 2
  let C := 32 * S.constant ^ 2 / S.nu + 6 * S.constant
  let L := h⁻¹ • (S.asX (y, u y) (V 0 y, V 1 y) - S.asX (x, u x) (V 0 x, V 1 x))
  let B := h⁻¹ • (S.source (y, u y) (V 0 y, V 1 y) -
    S.source (x, u x) (V 0 x, V 1 x))
  have hxy : ‖y - x‖ = |h| := by simp [y, norm_smul]
  have huw : u y - u x = h • w := by simp [w, smul_smul, hh]
  have hbase : ‖(y, u y) - (x, u x)‖ ≤ |h| * (1 + ‖w‖) := by
    rw [Prod.norm_def]
    change max ‖y - x‖ ‖u y - u x‖ ≤ _
    rw [hxy, huw, norm_smul, Real.norm_eq_abs]
    exact max_le (by nlinarith [mul_nonneg (abs_nonneg h) (norm_nonneg w)])
      (by nlinarith [abs_nonneg h])
  have hp := S.sTo (S.aKG hx) (S.aKG hy)
    (V 0 y, V 1 y) (V 0 x, V 1 x) (dx 0 • w, dx 1 • w) w
    (xi := xi) hh hbase
  have hprod : h⁻¹ • ((V 0 y, V 1 y) - (V 0 x, V 1 x)) = (d 0, d 1) := rfl
  dsimp only at hp
  rw [hprod] at hp
  have hcol := nWp L B d w dx
    (nu := S.nu / 2) (H := H) (W := 1) (C := C) (xi := xi)
    (by positivity [S.dxT]) (by dsimp [C]; positivity [S.dxT, S.an2])
    zero_le_one (by simpa only [one_mul] using hp)
  have hd (i : Fin 2) (a : Fin m) : d i a = oI k h (fun z => V i z a) x := by
    simp only [d, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
      a3Y k hh, div_eq_mul_inv, y]
    ring
  have hw (a : Fin m) : w a = oI k h (fun z => u z a) x := by
    simp only [w, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
      a3Y k hh, div_eq_mul_inv, y]
    ring
  have hL (a : Fin m) (i : Fin 2) : L (aVq a i) =
      oI k h (S.cOV a i) x := by
    simp only [L, smul_apply, smul_eq_mul, sub_apply,
      a3Y k hh, cOV, div_eq_mul_inv, y]
    ring
  have hB (a : Fin m) : B (EuclideanSpace.single a 1) =
      oI k h (S.cYu a) x := by
    simp only [B, smul_apply, smul_eq_mul, sub_apply,
      a3Y k hh, cYu, div_eq_mul_inv, y]
    ring
  simp only [hd, hw, hL, hB, one_mul, H, C, y] at hcol
  convert hcol using 1
  ring
set_option maxHeartbeats 1000000 in
theorem kNc (S : bsC u V center R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      ∃ D : Fin 2 → aW → Qa ℝ (Fin m),
        (∀ i, MemLp (D i) 2 volume) ∧
        (∀ i, EqOn (D i) (V i) (Metric.ball center r)) ∧
        ∃ h0 : ℝ, 0 < h0 ∧ ∃ C : ℝ, ∀ (a : Fin m) (k : Fin 2) (h : ℝ),
          h ≠ 0 → |h| ≤ h0 →
          (∫ x in Metric.ball center r, ∑ i : Fin 2,
            (oI k h (fun y => D i y a) x) ^ 2) ≤ C := by
  classical
  let nu := S.nu / 4
  let B := 32 * S.constant ^ 2 / S.nu + 6 * S.constant
  have hnu : 0 < nu := by dsimp [nu]; positivity [S.dxT]
  have hB : 0 < B := by dsimp [B]; positivity [S.dxT, S.an2]
  let kappa := nu / (8 * B)
  have aaS : 0 < kappa := by dsimp [kappa]; positivity
  have cQ : 2 * B * (2 * kappa) ≤ nu / 2 := by
    dsimp only [kappa]
    field_simp
    ring_nf
    norm_num
  obtain ⟨rho, jD, atx, aQh⟩ := S.kNa aaS
  let O := Metric.ball center (rho / 2)
  let H := (Metric.ball center rho).indicator (fun x => 1 + ‖(V 0 x, V 1 x)‖ ^ 2)
  let W := (Metric.ball center rho).indicator (fun _ => (1 : ℝ))
  let F (a : Fin m) (i : Fin 2) := (Metric.ball center rho).indicator (S.cOV a i)
  let b (a : Fin m) := (Metric.ball center rho).indicator (S.cYu a)
  obtain ⟨oF, _, _, _, alb, j8⟩ := jiE
    (p := 2) (by norm_num) atx S.a8N
    (by simpa only [ENNReal.ofReal_ofNat] using S.bHT)
    (fun i => by simpa only [ENNReal.ofReal_ofNat] using S.bgN i) S.aUg
  simp only [ENNReal.ofReal_ofNat] at j8
  let U (a : Fin m) (x : aW) := oF x * (u x a - u center a)
  let DU (a : Fin m) (i : Fin 2) (x : aW) := oF x * V i x a +
    fderiv ℝ oF x (EuclideanSpace.single i 1) * (u x a - u center a)
  have hU (a : Fin m) (x : aW) (hx : x ∈ Metric.ball center rho) :
      U a x = u x a - u center a := by simp only [U, (alb x hx).1, one_mul]
  have hDU (a : Fin m) (i : Fin 2) (x : aW) (hx : x ∈ Metric.ball center rho) :
      DU a i x = V i x a := by
    simp only [DU, (alb x hx).1, (alb x hx).2, zero_apply, one_mul, zero_mul, add_zero]
  have hF (a : Fin m) (i : Fin 2) : MemLp (F a i) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball).mpr
      ((S.gnr.1 a i).mono_measure
        (Measure.restrict_mono (Metric.ball_subset_ball atx.le) le_rfl))
  have hb (a : Fin m) : Integrable (b a) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((S.gnr.2 a).mono_measure
        (Measure.restrict_mono (Metric.ball_subset_ball atx.le) le_rfl))
  have hH : Integrable H := by
    let mu := volume.restrict (Metric.ball center R)
    let : IsFiniteMeasure mu := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hq : MemLp (fun x => (V 0 x, V 1 x)) 2 mu :=
      memLp_prod_iff.mpr ⟨S.bgN 0, S.bgN 1⟩
    have hs : MemLp (fun x => ‖(V 0 x, V 1 x)‖ ^ 2) 1 mu := by
      simpa only [pow_two] using hq.norm.mul' hq.norm
    exact (integrable_indicator_iff measurableSet_ball).mpr
      ((memLp_one_iff_integrable.mp ((memLp_const (1 : ℝ)).add hs)).mono_measure
        (Measure.restrict_mono (Metric.ball_subset_ball atx.le) le_rfl))
  have hW : Integrable W := memLp_one_iff_integrable.mp
    (memLp_indicator_const 1 measurableSet_ball 1 (Or.inr measure_ball_lt_top.ne))
  have hH0 (x : aW) : 0 ≤ H x := indicator_nonneg (fun _ _ => by positivity) x
  have hp0 (phi : aW → ℝ) (hp : Qs ℝ ∞ phi) (hc : Qp phi)
      (hs : tsupport phi ⊆ Metric.ball center rho) :
      (∫ x, H x * phi x ^ 2) ≤ kappa *
        ∫ x, W x * ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
    have hleft : (∫ x, H x * phi x ^ 2) =
        ∫ x in Metric.ball center rho, (1 + ‖(V 0 x, V 1 x)‖ ^ 2) * phi x ^ 2 := by
      rw [← integral_indicator measurableSet_ball]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only [H]
        by_cases hx : x ∈ Metric.ball center rho <;> simp [hx]
    have hright : (∫ x, W x * ∑ i : Fin 2,
        (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2) =
        ∫ x, ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Metric.ball center rho
      · simp only [W, indicator_of_mem hx, one_mul]
      · have hd (i : Fin 2) : fderiv ℝ phi x (EuclideanSpace.single i 1) = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y => fderiv ℝ phi y (EuclideanSpace.single i 1))
            (fun ht => hx (hs (tsupport_fderiv_apply_subset ℝ _ ht)))
        simp only [hd, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero]
    rw [hleft, hright]
    exact aQh phi hp hc hs
  obtain ⟨xi, hxi, c7U, g9N, g9O, fEC⟩ :=
    aOi.apg.bzR
      (isCompact_closedBall center (rho / 8)) isOpen_ball
      (Metric.closedBall_subset_ball (by linarith : rho / 8 < rho / 4))
  obtain ⟨C, hC⟩ := nWq
    (p := 2) (r := ⊤) (t := 1) (u := U) (du := DU)
    (by norm_num) (by norm_num) (show 0 ≤ 2 * kappa by positivity)
    (fun a => (j8 a).1) (fun a => (j8 a).2.1)
    (fun a i => ((j8 a).2.2.2 i).1) (fun a i => ((j8 a).2.2.2 i).2)
    hxi c7U (fun x => (abs_le.mpr ⟨by linarith [(g9N ⟨x, rfl⟩).1],
      (g9N ⟨x, rfl⟩).2⟩)) hH hH0
    (memLp_top_const (1 / 2 : ℝ))
  let D (i : Fin 2) (x : aW) : Qa ℝ (Fin m) := WithLp.toLp 2 (fun a => DU a i x)
  have hDi (i : Fin 2) : MemLp (D i) 2 volume :=
    MemLp.of_eval_piLp (fun a => ((j8 a).2.2.2 i).1)
  refine ⟨rho / 8, by positivity, by linarith, D, hDi, ?_, rho / 8, by positivity,
    (2 * B / nu) * C, ?_⟩
  · intro i x hx
    ext a
    exact hDU a i x (Metric.ball_subset_ball (by linarith) hx)
  intro a k h hh hhh
  let v := h • EuclideanSpace.single k (1 : ℝ)
  have hv : ‖v‖ = |h| := by simp [v, norm_smul]
  have hxy (x : aW) (hx : x ∈ O) :
      x ∈ Metric.ball center rho ∧ x + v ∈ Metric.ball center rho := by
    have hd := dist_triangle (x + v) x center
    have he : dist (x + v) x = ‖v‖ := by simp [dist_eq_norm]
    rw [he, hv] at hd
    exact ⟨Metric.ball_subset_ball (by linarith) hx,
      show dist (x + v) center < rho by change dist x center < rho / 2 at hx; linarith⟩
  let Hh := fun x => H x + H (x + v)
  have hHh : Integrable Hh := hH.add
    ((measurePreserving_add_right volume v).integrable_comp_of_integrable hH)
  have aoS (phi : aW → ℝ) (hp : Qs ℝ ∞ phi)
      (hc : Qp phi) (hs : tsupport phi ⊆ O) :
      (∫ x, Hh x * phi x ^ 2) ≤ (2 * kappa) *
        ∫ x, (1 : ℝ) * ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
    have ht := nWr hH hW hp0
      (a := v) (by rw [hv]; linarith : rho / 2 + ‖v‖ ≤ rho) hp hc hs
    have sTp (x : aW) : (W x + W (x + v)) *
        (∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2) =
        2 * ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
      by_cases hx : x ∈ O
      · simp only [W, indicator_of_mem (hxy x hx).1, indicator_of_mem (hxy x hx).2]
        norm_num
      · have hd (i : Fin 2) : fderiv ℝ phi x (EuclideanSpace.single i 1) = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y => fderiv ℝ phi y (EuclideanSpace.single i 1))
            (fun hz => hx (hs (tsupport_fderiv_apply_subset ℝ _ hz)))
        simp only [hd, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero]
    simp_rw [sTp, one_mul] at ht ⊢
    rw [integral_const_mul] at ht
    exact ht.trans_eq (by ring)
  have hsupp : Metric.cthickening |h| (tsupport xi) ⊆ O := by
    apply (Metric.cthickening_subset_of_subset |h| fEC).trans
    rw [cthickening_ball (abs_nonneg h) (by positivity : 0 < rho / 4)]
    exact Metric.closedBall_subset_ball (by linarith)
  have hpoint (x : aW) := S.kNb k hh x
  have fED : tsupport xi ⊆ O := fEC.trans (Metric.ball_subset_ball (by linarith))
  have hbound := nWs (p := 2) (q := 2) (r := ⊤) (t := 1)
    (F := F) (b := b) (u := U) (du := DU) (ξ := xi) (H := Hh) (W := fun _ => 1)
    (by norm_num) (by norm_num) (by norm_num) (O := O) isOpen_ball hnu hB.le
    (show 0 ≤ 2 * kappa by positivity) cQ hHh (memLp_top_const (1 : ℝ)) (fun _ => zero_le_one)
    hF hb (fun a => (j8 a).1) (fun a i => ((j8 a).2.2.2 i).1)
    (fun a i => ((j8 a).2.2.2 i).2) hxi c7U fED
    (fun a phi hp hc hs => S.gnq atx.le a hp hc
      (hs.trans (Metric.ball_subset_ball (by linarith : rho / 2 ≤ rho))))
    aoS k hh hsupp (fun x => ?_)
  · have he := hC k h
    simp only [Poincare.Analysis.Sobolev.translate,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul] at he
    simp only [one_mul] at hbound
    have ajC := hbound.trans (mul_le_mul_of_nonneg_left he (by positivity))
    have hI : Integrable (fun x => ∑ a : Fin m, ∑ i : Fin 2,
        (xi x * oI k h (DU a i) x) ^ 2) := by
      apply integrable_finsetSum
      intro a _
      apply integrable_finsetSum
      intro i _
      have hp : MemLp (fun x => xi x * oI k h (DU a i) x) 2 volume :=
        (cYw (((j8 a).2.2.2 i).1) k h).mul'
          (hxi.continuous.memLp_of_hasCompactSupport c7U : MemLp xi ⊤ volume)
      simpa only [pow_two] using memLp_one_iff_integrable.mp (hp.mul' hp)
    have hIa : Integrable (fun x => ∑ i : Fin 2, (xi x * oI k h (DU a i) x) ^ 2) := by
      apply integrable_finsetSum
      intro i _
      have hp : MemLp (fun x => xi x * oI k h (DU a i) x) 2 volume :=
        (cYw (((j8 a).2.2.2 i).1) k h).mul'
          (hxi.continuous.memLp_of_hasCompactSupport c7U : MemLp xi ⊤ volume)
      simpa only [pow_two] using memLp_one_iff_integrable.mp (hp.mul' hp)
    calc
      _ = ∫ x in Metric.ball center (rho / 8),
          ∑ i : Fin 2, (xi x * oI k h (DU a i) x) ^ 2 := by
        apply setIntegral_congr_fun measurableSet_ball
        intro x hx
        simp only [g9O x (Metric.ball_subset_closedBall hx), one_mul]
        rfl
      _ ≤ ∫ x in Metric.ball center (rho / 8),
          ∑ a : Fin m, ∑ i : Fin 2, (xi x * oI k h (DU a i) x) ^ 2 := by
        exact setIntegral_mono_on hIa.integrableOn hI.integrableOn measurableSet_ball
          (fun x _ => Finset.single_le_sum
            (f := fun b : Fin m => ∑ i : Fin 2, (xi x * oI k h (DU b i) x) ^ 2)
            (fun b _ => Finset.sum_nonneg (fun i _ => sq_nonneg _)) (Finset.mem_univ a))
      _ ≤ ∫ x, ∑ a : Fin m, ∑ i : Fin 2, (xi x * oI k h (DU a i) x) ^ 2 :=
        setIntegral_le_integral hI (Eventually.of_forall fun x =>
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using ajC
  · by_cases hx : x ∈ tsupport xi
    · have hxy' := hxy x (fED hx)
      dsimp only [v] at hxy'
      have hdx (a : Fin m) (i : Fin 2) :
          oI k h (DU a i) x = oI k h (fun y => V i y a) x := by
        simp only [a3Y k hh, hDU a i x hxy'.1, hDU a i _ hxy'.2]
      have hux (a : Fin m) : oI k h (U a) x = oI k h (fun y => u y a) x := by
        simp only [a3Y k hh, hU a x hxy'.1, hU a _ hxy'.2]
        ring
      have hfx (a : Fin m) (i : Fin 2) : oI k h (F a i) x =
          oI k h (S.cOV a i) x := by
        simp only [a3Y k hh, F, indicator_of_mem hxy'.1, indicator_of_mem hxy'.2]
      have hbx (a : Fin m) : oI k h (b a) x = oI k h (S.cYu a) x := by
        simp only [a3Y k hh, b, indicator_of_mem hxy'.1, indicator_of_mem hxy'.2]
      have he := hpoint x
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball atx.le hxy'.1))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball atx.le hxy'.2))
        (xi x) (fun i => fderiv ℝ xi x (EuclideanSpace.single i 1))
      have sTq : Hh x = 2 + ‖(V 0 (x + h • EuclideanSpace.single k 1),
          V 1 (x + h • EuclideanSpace.single k 1))‖ ^ 2 + ‖(V 0 x, V 1 x)‖ ^ 2 := by
        simp only [Hh, v, H, indicator_of_mem hxy'.1, indicator_of_mem hxy'.2]
        ring
      simp only [hdx, hux, hfx, hbx, one_mul, sTq]
      exact he
    · have hz := image_eq_zero_of_notMem_tsupport hx
      have hd (i : Fin 2) : fderiv ℝ xi x (EuclideanSpace.single i 1) = 0 :=
        image_eq_zero_of_notMem_tsupport
          (f := fun y => fderiv ℝ xi y (EuclideanSpace.single i 1))
          (fun ht => hx (tsupport_fderiv_apply_subset ℝ _ ht))
      simp only [hz, hd, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero, add_zero, sub_zero, le_refl]
end bsC
theorem sTr
    {m : ℕ} {u : aW → Qa ℝ (Fin m)}
    {V : Fin 2 → aW → Qa ℝ (Fin m)} {center : aW} {R : ℝ}
    (S : bsC u V center R) : Nonempty (bB4 u V center R) := by
  obtain ⟨r, hr, hrR, D, hD, hDV, h0, hh0, C, hbound⟩ := S.kNc
  have hsub : Metric.ball center r ⊆ Metric.ball center R := Metric.ball_subset_ball hrR.le
  have hw (i : Fin 2) (a : Fin m) : aaK i (fun x => D i x a)
      (fun x => u x a) (Metric.ball center r) := by
    intro phi hp hc hs
    have he := (S.aUg i a).restrict isOpen_ball hsub phi hp hc hs
    rw [he]
    congr 1
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    dsimp only
    rw [hDV i hx]
  obtain ⟨G⟩ := nWt hr le_rfl hh0
    (S.a8N.mono (Metric.closedBall_subset_closedBall hrR.le))
    (S.bHT.mono_measure (Measure.restrict_mono hsub le_rfl)) hD hw
    (fun _ _ => C) hbound
  have hGr : Metric.ball center G.radius ⊆ Metric.ball center r :=
    Metric.ball_subset_ball G.bgR.le
  refine ⟨{
    radius := G.radius
    radius_pos := G.radius_pos
    bgR := G.bgR.trans hrR
    a8N := G.a8N
    bHT := G.bHT
    bgN := ?_
    aUg := fun i a => (S.aUg i a).restrict isOpen_ball (hGr.trans hsub)
    k8 := G.k8
    k8_memLp := G.k8_memLp
    dxU := ?_
  }⟩
  · intro q hq i
    apply (G.bgN q hq i).ae_eq
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hDV i (hGr hx)
  · intro i j a phi hp hc hs
    have he := G.dxU i j a phi hp hc hs
    rw [← he]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    dsimp only
    rw [hDV i (hGr hx)]
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory Uniformity
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
private theorem sSM
    {E : Type*} [Qe E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u V : aW → E} (hu : Qs ℝ ∞ u) (x : aW) (r : ℝ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hV : MemLp V q (volume.restrict (Metric.ball x r)))
    (v : aW)
    (aaj : ∀ phi : aW → ℝ, Qs ℝ ∞ phi → Qp phi →
      tsupport phi ⊆ Metric.ball x r →
      (∫ z in Metric.ball x r, phi z • V z) =
        -(∫ z in Metric.ball x r, fderiv ℝ phi z v • u z)) :
    V =ᵐ[volume.restrict (Metric.ball x r)] fun z => fderiv ℝ u z v := by
  let O := Metric.ball x r
  let mu := volume.restrict O
  let D := fun z => fderiv ℝ u z v
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hD : Continuous D := (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDi : Integrable D mu := MemLp.integrable le_rfl
    (jio hD x r 1)
  have hVi : Integrable V mu := MemLp.integrable hq hV
  have hi : IntegrableOn (fun z => V z - D z) O := hVi.sub hDi
  have hz := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hi.locallyIntegrableOn (fun phi jw hc hs => ?_)
  · filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem measurableSet_ball] with z hz hzO
    exact sub_eq_zero.mp (hz hzO)
  · have hvp := hVi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      jw.continuous hc
    have hdp := hDi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      jw.continuous hc
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := O) (fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun hh => hz (hs hh)), zero_smul])]
    simp_rw [smul_sub]
    have hh := Poincare.Analysis.Sobolev.bgM.enI
      (u := u) Metric.isOpen_ball (hu.contDiffOn.of_le (by simp)) jw hc hs v
    change (∫ z, phi z • D z ∂mu) = -(∫ z in Metric.ball x r,
      fderiv ℝ phi z v • u z) at hh
    rw [integral_sub hvp hdp, aaj phi jw hc hs, hh]
    exact sub_self _
private theorem nV4 (g : RiemannianMetric n M) (alpha : ℝ)
    (p : aZ) (b : M) (f : aZ → M)
    (hf : Qo (𝓡 2) (𝓡 n) ∞ f) (e : M → Qa ℝ (Fin n))
    (z : aW)
    (hz : f ((chartAt aW p).symm z) ∈ (chartAt (Qa ℝ (Fin n)) b).source)
    (he : e ∘ f ∘ (chartAt aW p).symm =ᶠ[𝓝 z]
      (chartAt (Qa ℝ (Fin n)) b) ∘ f ∘ (chartAt aW p).symm) :
    bu4 g alpha p f z =
      bOl g b alpha z
        (e (f ((chartAt aW p).symm z)),
          aWe (e ∘ f ∘ (chartAt aW p).symm) z) := by
  have hh := kMW g alpha p b f hf z (by simpa using hz)
  change _ = bOl g b alpha z
    ((chartAt (Qa ℝ (Fin n)) b) (f ((chartAt aW p).symm z)),
      aWe ((chartAt (Qa ℝ (Fin n)) b) ∘ f ∘
        (chartAt aW p).symm) z) at hh
  rw [hh]
  congr 2
  · exact he.self_of_nhds.symm
  · unfold aWe
    rw [he.fderiv_eq]
set_option maxHeartbeats 1600000 in
theorem sSN [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) {alpha C : ℝ} (ha : 1 ≤ alpha)
    (f : ℕ → aZ → M) (hf : ∀ j, Qo (𝓡 2) (𝓡 n) ∞ (f j))
    (hn : ∀ j, ¬ aFp (f j))
    (hbound : ∀ j, aMi g alpha (f j) ≤ C)
    (zQ : Tendsto (fun j => aMi g alpha (f j)) atTop
      (𝓝 (sInf (bZV g alpha))))
    (f0 : C(aZ, M)) (hf0 : Qo (𝓡 2) (𝓡 n) ∞ f0)
    (hlim : Tendsto (fun j => (⟨f j, (hf j).continuous⟩ : C(aZ, M)))
      atTop (𝓝 f0)) (p : aZ) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun j => eLpNorm (fun z =>
      bu4 g alpha p (f j) z - bu4 g alpha p f0 z)
      1 (volume.restrict (Metric.ball ((chartAt aW p) p) r))) atTop (𝓝 0) := by
  let : UniformSpace M := uniformSpaceOfCompactR1
  obtain ⟨e, r, r0, k, he, hr, _, _, hKt, hlocal, htail, V, hVp, af3, awx⟩ :=
    nVK g ha f hf hn hbound zQ f0 hlim p
  let cs := chartAt aW p
  let c := chartAt (Qa ℝ (Fin n)) (f0 p)
  let O := Metric.ball (cs p) r
  let mu := volume.restrict O
  let q := ENNReal.ofReal (2 * alpha)
  let u := fun j => e ∘ f j ∘ cs.symm
  let u0 := e ∘ f0 ∘ cs.symm
  let W := fun j z => (u j z, aWe (u j) z)
  let W0 := fun z => (u0 z, aWe u0 z)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hq : 1 ≤ q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hu (j) : Qs ℝ ∞ (u j) :=
    contMDiff_iff_contDiff.mp (he.comp ((hf j).comp (aTh p)))
  have hu0 : Qs ℝ ∞ u0 :=
    contMDiff_iff_contDiff.mp (he.comp (hf0.comp (aTh p)))
  have hD (j) : Ql (aWe (u j)) :=
    (((hu j).continuous_fderiv (by simp)).clm_apply continuous_const).prodMk
      (((hu j).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hD0 : Ql (aWe u0) :=
    ((hu0.continuous_fderiv (by simp)).clm_apply continuous_const).prodMk
      ((hu0.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hVeq (i : Fin 2) : (fun z => V i z) =ᵐ[mu]
      fun z => fderiv ℝ u0 z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    apply sSM hu0 (cs p) r hq (hVp i)
    intro phi jw hc hs
    rw [af3 i phi jw hc hs]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    change _ • c (f0 (cs.symm z)) = _ • e (f0 (cs.symm z))
    rw [(hlocal z (Metric.ball_subset_closedBall hz)).2.1]
  have hcol (i : Fin 2) : Tendsto (fun j => eLpNorm (fun z =>
      fderiv ℝ (u j) z (EuclideanSpace.basisFun (Fin 2) ℝ i) -
        fderiv ℝ u0 z (EuclideanSpace.basisFun (Fin 2) ℝ i)) q mu) atTop (𝓝 0) := by
    apply (awx i).congr'
    filter_upwards [] with j
    apply eLpNorm_congr_ae
    filter_upwards [hVeq i] with z hz
    rw [hz]
  have hder := nVJ hq
    (fun j => (hD j).fst.aestronglyMeasurable) (fun j => (hD j).snd.aestronglyMeasurable)
      hD0.fst.aestronglyMeasurable hD0.snd.aestronglyMeasurable (hcol 0) (hcol 1)
  have hfU : TendstoUniformly f f0 atTop := tendstoUniformlyOn_univ.mp
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim univ isCompact_univ)
  have huU : TendstoUniformly u u0 atTop :=
    ((CompactSpace.uniformContinuous_of_continuous he.continuous).comp_tendstoUniformly hfU).comp
      cs.symm
  have hfun := sRR (mu := mu) (q := q)
    (fun j => (hu j).continuous.aestronglyMeasurable) hu0.continuous.aestronglyMeasurable huU
  have sSO := nVJ hq
    (fun j => (hu j).continuous.aestronglyMeasurable) (fun j => (hD j).aestronglyMeasurable)
      hu0.continuous.aestronglyMeasurable hD0.aestronglyMeasurable hfun hder
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  have hK : Metric.closedBall (c (f0 p)) r0 ⊆ (extChartAt (𝓡 n) (f0 p)).target := by
    simpa using hKt
  have bB3 := nVM g ha p (f0 p) (isCompact_closedBall _ _) hK
    (fun j => W (j + N)) W0
    (fun j => jio ((hu (j + N)).continuous.prodMk (hD _)) _ _ q)
    (jio (hu0.continuous.prodMk hD0) _ _ q)
    (sSO.comp (tendsto_add_atTop_nat N))
    (fun j => ?_) ?_
  · refine ⟨r, hr, (tendsto_add_atTop_iff_nat N).mp ?_⟩
    apply bB3.2.2.2.congr'
    filter_upwards [] with j
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hj := hN (j + N) (Nat.le_add_left _ _) z (Metric.ball_subset_closedBall hz)
    have h0 := hlocal z (Metric.ball_subset_closedBall hz)
    have g9K : e ∘ f (j + N) ∘ cs.symm =ᶠ[𝓝 z] c ∘ f (j + N) ∘ cs.symm :=
      hj.2.1.comp_tendsto (((hf _).continuous.comp (aTh p).continuous).tendsto z)
    have heq0 : u0 =ᶠ[𝓝 z] c ∘ f0 ∘ cs.symm := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
      exact (hlocal y (Metric.ball_subset_closedBall hy)).2.1
    have hej := nV4 g alpha p (f0 p) (f (j + N)) (hf _) e z hj.1 g9K
    have he0 := nV4 g alpha p (f0 p) f0 hf0 e z h0.1 heq0
    change bOl g (f0 p) alpha z (W (j + N) z) -
      bOl g (f0 p) alpha z (W0 z) = _
    rw [hej, he0]
    rfl
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact Metric.ball_subset_closedBall
      (hN (j + N) (Nat.le_add_left _ _) z (Metric.ball_subset_closedBall hz)).2.2
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact Metric.ball_subset_closedBall (hlocal z (Metric.ball_subset_closedBall hz)).2.2
private theorem sSP (p : aZ) (r : ℝ)
    (H : aZ → ℝ) (hH : Continuous H) :
    let cs := chartAt aW p
    let O := Metric.ball (cs p) r
    let U := cs.source ∩ cs ⁻¹' O
    eLpNorm H 1 (auC.e6.restrict U) =
      eLpNorm (fun z => H (cs.symm z) * alG z) 1 (volume.restrict O) := by
  dsimp only
  let cs := chartAt aW p
  let O := Metric.ball (cs p) r
  let U := cs.source ∩ cs ⁻¹' O
  let : IsFiniteMeasure (volume.restrict O) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hU : IsOpen U := cs.isOpen_inter_preimage Metric.isOpen_ball
  have hUs : U ⊆ cs.source := inter_subset_left
  have hh := auC.kKU
    cs.symm contMDiffOn_chart_symm contMDiffOn_chart (hH.norm.measurable.indicator hU.measurableSet)
  change (∫ y in cs.source, U.indicator (fun y => ‖H y‖) y
      ∂auC.e6) =
    ∫ z in cs.target, U.indicator (fun y => ‖H y‖) (cs.symm z) *
      auC.zR cs.symm z at hh
  rw [setIntegral_indicator hU.measurableSet, inter_eq_right.mpr hUs,
    d3D, setIntegral_univ] at hh
  simp only [cs, nVV] at hh
  have heq : (fun z => U.indicator (fun y => ‖H y‖) (cs.symm z) * alG z) =
      O.indicator (fun z => ‖H (cs.symm z) * alG z‖) := by
    funext z
    have ht : z ∈ cs.target := by rw [d3D]; exact mem_univ z
    have hsrc := cs.map_target ht
    by_cases hz : z ∈ O
    · have hzU : cs.symm z ∈ U := ⟨hsrc, by simpa only [mem_preimage, cs.right_inv ht] using hz⟩
      rw [indicator_of_mem hzU, indicator_of_mem hz, norm_mul,
        Real.norm_of_nonneg (show 0 ≤ alG z by
          unfold alG; positivity)]
    · have hzU : cs.symm z ∉ U := fun hy => hz (by
        have hh := hy.2
        simpa only [mem_preimage, cs.right_inv ht] using hh)
      rw [indicator_of_notMem hzU, indicator_of_notMem hz, zero_mul]
  change (∫ y in U, ‖H y‖ ∂auC.e6) =
    ∫ z, U.indicator (fun y => ‖H y‖) (cs.symm z) * alG z at hh
  rw [heq, integral_indicator measurableSet_ball] at hh
  have hHi : Integrable H auC.e6 :=
    hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have aq3 : Continuous alG := continuous_const.div₀
    (((continuous_norm.pow 2).add continuous_const).pow 2) (fun _ => by positivity)
  have jix := ((hH.comp (aTh p).continuous).mul aq3)
  have hci : Integrable (fun z => H (cs.symm z) * alG z)
      (volume.restrict O) := MemLp.integrable le_rfl
        (jio jix (cs p) r 1)
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm hHi.integrableOn,
    ← ofReal_integral_norm_eq_lintegral_enorm hci, hh]
private theorem nV5 (g : RiemannianMetric n M)
    (alpha : ℝ) (p : aZ) (f : aZ → M)
    (hf : Qo (𝓡 2) (𝓡 n) ∞ f) (z : aW) :
    bu4 g alpha p f z =
      (1 + 2 * aPv g f ((chartAt aW p).symm z)) ^ alpha *
        alG z := by
  rw [bu4, enC g f (hf.of_le (by simp))]
  change (1 + 2 * (aPv g f ((chartAt aW p).symm z) *
    alG z) / alG z) ^ alpha * alG z = _
  rw [← mul_assoc, mul_div_cancel_right₀ _
    (show alG z ≠ 0 by unfold alG; positivity)]
set_option maxHeartbeats 1200000 in
theorem sSQ [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) {alpha C : ℝ} (ha : 1 ≤ alpha)
    (f : ℕ → aZ → M) (hf : ∀ j, Qo (𝓡 2) (𝓡 n) ∞ (f j))
    (hn : ∀ j, ¬ aFp (f j))
    (hbound : ∀ j, aMi g alpha (f j) ≤ C)
    (zQ : Tendsto (fun j => aMi g alpha (f j)) atTop
      (𝓝 (sInf (bZV g alpha))))
    (f0 : C(aZ, M)) (hf0 : Qo (𝓡 2) (𝓡 n) ∞ f0)
    (hlim : Tendsto (fun j => (⟨f j, (hf j).continuous⟩ : C(aZ, M)))
      atTop (𝓝 f0)) :
    aMi g alpha f0 = sInf (bZV g alpha) := by
  classical
  let mu := auC.e6
  let A := fun (f : aZ → M) (p : aZ) =>
    (1 + 2 * aPv g f p) ^ alpha
  have hA (f : aZ → M) (hf : Qo (𝓡 2) (𝓡 n) ∞ f) : Ql (A f) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ alpha)).comp
      (continuous_const.add
        (continuous_const.mul (e9X g f hf).continuous))
  choose r hr hlocal using fun p =>
    sSN g ha f hf hn hbound zQ f0 hf0 hlim p
  let U := fun p : aZ => (chartAt aW p).source ∩
    (chartAt aW p) ⁻¹' Metric.ball ((chartAt aW p) p) (r p)
  have hU (p) : IsOpen (U p) := (chartAt aW p).isOpen_inter_preimage Metric.isOpen_ball
  have hcover : (univ : Set aZ) ⊆ ⋃ p, U p := by
    intro p _
    apply mem_iUnion.mpr
    refine ⟨p, ?_⟩
    change p ∈ (chartAt aW p).source ∧
      (chartAt aW p) p ∈ Metric.ball ((chartAt aW p) p) (r p)
    exact ⟨mem_chart_source aW p, Metric.mem_ball_self (hr p)⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have bdn : (⋃ p : T, U p) = univ := by
    apply eq_univ_iff_forall.mpr
    intro p
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hT (mem_univ p))
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, hpq⟩
  have hloc (p : T) : Tendsto (fun j => eLpNorm (A (f j) - A f0) 1
      (mu.restrict (U p))) atTop (𝓝 0) := by
    apply (hlocal p).congr'
    filter_upwards [] with j
    rw [sSP p (r p) (A (f j) - A f0) ((hA _ (hf j)).sub (hA _ hf0))]
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    rw [nV5 g alpha p (f j) (hf j),
      nV5 g alpha p f0 hf0]
    simp only [A, Pi.sub_apply, sub_mul]
  have sSR (j) : eLpNorm (A (f j) - A f0) 1 mu ≤
      ∑ p : T, eLpNorm (A (f j) - A f0) 1 (mu.restrict (U p)) := by
    have hh := lintegral_iUnion_le (μ := mu) (fun p : T => U p)
      (fun x => ‖(A (f j) - A f0) x‖ₑ)
    simpa only [bdn, setLIntegral_univ, tsum_fintype,
      eLpNorm_one_eq_lintegral_enorm] using hh
  have hsum : Tendsto (fun j => ∑ p : T, eLpNorm (A (f j) - A f0) 1
      (mu.restrict (U p))) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun p _ => hloc p)
  have hL1 : Tendsto (fun j => eLpNorm (A (f j) - A f0) 1 mu) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) sSR
  have cOU := tendsto_integral_of_L1' (A f0)
    (hA _ hf0).aestronglyMeasurable
    (Eventually.of_forall fun j => gmX g alpha (f j) (hf j)) hL1
  exact tendsto_nhds_unique cOU zQ
end PoincareMT.q6
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem sMf
    [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    (g : RiemannianMetric n M) (x : M) (hpi : Nontrivial (HomotopyGroup.Pi 2 M x))
    {a6m alpha : ℝ} (ha : alpha ∈ Ioo 1 (1 + a6m)) (h2 : alpha ≤ 2) :
    ∃ u : q6.gmQ g a6m alpha, ¬ aFp u.map ∧
      ∀ _hs : Qo (𝓡 2) (𝓡 n) ∞ u.map,
        aMi g alpha u.map = sInf (bZV g alpha) := by
  obtain ⟨u, hn, C, f, hf, hfn, hb, hE, hlim⟩ :=
    sRZ g x hpi ha h2
  exact ⟨u, hn, fun hs => q6.sSQ g ha.1.le
    f hf hfn hb hE u.map hs hlim⟩
end PoincareMT
end
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem kK2 (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qo (𝓡 2) (𝓡 n) ∞ f)
    (ai3 : ceB g f) : bEF g f := by
  apply nUF g f hf aF6
  intro p hp
  have hps : p ∈ arU.source := by simpa [arU] using hp
  let z := arU p
  have hpz : aeJ z = p := arU.left_inv hps
  suffices ∃ s : ℝ, 0 ≤ s ∧ ∀ v w : Qd (𝓡 2) (aeJ z),
      g.inner (f (aeJ z)) (mfderiv (𝓡 2) (𝓡 n) f (aeJ z) v)
        (mfderiv (𝓡 2) (𝓡 n) f (aeJ z) w) =
          s * cys (aeJ z) v w by
    exact hpz ▸ this
  let φ := f ∘ aeJ
  let B := q6.aGB (n := 2) g φ z
  let a := xZ g φ z 0 0
  let σ : ℝ := 16 / (‖z‖ ^ 2 + 4) ^ 2
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have ha : 0 ≤ a := bZU g φ z 0
  refine ⟨a / σ, div_nonneg ha hσ.le, ?_⟩
  intro v w
  let d := mfderiv (𝓡 2) (𝓡 2) aeJ z
  have hd := fEg z
  have acN := sQw g f hf ai3 z
  have hpair := q6.sQb B
    (fun _ _ => g.symm _ _ _) acN.1 acN.2 (d.inverse v) (d.inverse w)
  dsimp only [B] at hpair
  erw [q6.bEG, mfderiv_comp z
    ((hf _).mdifferentiableAt (by simp))
    ((bds z).mdifferentiableAt (by simp))] at hpair
  change g.inner _ (mfderiv (𝓡 2) (𝓡 n) f _ (d (d.inverse v)))
    (mfderiv (𝓡 2) (𝓡 n) f _ (d (d.inverse w))) =
      a * @inner ℝ aW _ (d.inverse v) (d.inverse w) at hpair
  rw [hd.self_apply_inverse, hd.self_apply_inverse] at hpair
  have aeV := d3w z (d.inverse v) (d.inverse w)
  change cys _ (d (d.inverse v)) (d (d.inverse w)) =
    σ * @inner ℝ aW _ (d.inverse v) (d.inverse w) at aeV
  rw [hd.self_apply_inverse, hd.self_apply_inverse] at aeV
  rw [hpair, aeV]
  field_simp
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian
private theorem sC2
    {M : Type*} [MetricSpace M] {ray : ℝ → M} (acX : ayY.a3Q ray)
    {t : ℝ} (ht : 0 ≤ t) (x : M) :
    |ayY.aQY ray t x| ≤ dist (ray 0) x := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · simpa only [dist_comm] using ayY.kI7 acX x ht
  · simpa only [ayY.aQY, sub_zero] using
      ayY.nQp acX x self_mem_Ici ht ht
private theorem sC3
    {n : ℕ} {M : Type*} [MetricSpace M] [T3Space M]
    [Qt M] [Ja M]
    [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {ray : ℝ → M} (acX : ayY.a3Q ray)
    {ψ : M → ℝ} (hψ : Ql ψ) (hc : Qp ψ) :
    Tendsto (fun t : ℝ => ∫ x, ayY.aQY ray t x * ψ x ∂g.e6)
      atTop (𝓝 (∫ x, ayY.aiH ray x * ψ x ∂g.e6)) := by
  have hd : Ql (fun x : M => dist (ray 0) x) := continuous_const.dist continuous_id
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => dist (ray 0) x * ‖ψ x‖)
  · exact Eventually.of_forall fun t =>
      (((continuous_const.dist continuous_id).sub continuous_const).mul hψ).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (sC2 acX ht x)
        (norm_nonneg _)
  · exact (hd.mul hψ.norm).integrable_of_hasCompactSupport hc.norm.mul_left
  · exact Eventually.of_forall fun x => (ayY.ckk acX x).mul_const (ψ x)
theorem sC4
    {m : ℕ} {M : Type*} [MetricSpace M] [T3Space M] [Qy M]
    [Qt M] [Ja M]
    [Qf (Qa ℝ (Fin (m + 1))) M]
    [Qi (𝓡 (m + 1)) ∞ M]
    (g : RiemannianMetric (m + 1) M) (D : aO g)
    (hm : 0 < m) (hcomplete : mC g)
    (m5 : D.bKS)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray : ℝ → M} (acX : ayY.a3Q ray)
    (φ : M → ℝ) (hφ : Qo (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ φ)
    (hc : Qp φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    (∫ x, ayY.aiH ray x * D.laplacian φ x ∂g.e6) ≤ 0 := by
  have fDm := D.cGg hc
  have kI8 : Integrable (D.laplacian φ) g.e6 :=
    (D.bir hφ).integrable_of_hasCompactSupport fDm
  have kI9 : (∫ x, D.laplacian φ x ∂g.e6) = 0 := by
    have h := D.g7U
      hφ (contMDiff_const (c := (1 : ℝ))) hc
    simpa [aO.laplacian, aO.k8,
      aO.axg, mvfderiv_const] using h.symm
  have happ (t : ℝ) :
      (∫ x, ayY.aQY ray t x * D.laplacian φ x ∂g.e6) =
        ∫ x, (g.edist (ray t) x).toReal * D.laplacian φ x ∂g.e6 := by
    simp only [ayY.aQY, hdist, sub_mul]
    rw [integral_sub
      (D.glM
        (g.aSv (ray t)) hφ hc)
      (kI8.const_mul t), integral_const_mul, kI9, mul_zero, sub_zero]
  obtain ⟨R, hR⟩ := hc.bddAbove_image
    (show Continuous (fun x : M => dist (ray 0) x) from
      continuous_const.dist continuous_id).continuousOn
  have hbound (A : ℝ) (hA : 0 < A) :
      (∫ x, ayY.aiH ray x * D.laplacian φ x ∂g.e6) ≤
        (m : ℝ) / A * ∫ x, φ x ∂g.e6 := by
    apply le_of_tendsto
      (sC3 g acX
        (D.bir hφ) fDm)
    filter_upwards [eventually_ge_atTop (max 0 (A + R))] with t ht
    rw [happ]
    apply D.nQq hm hcomplete m5 (ray t) A hA φ hφ hc hφ0
    intro x hx
    rw [← hdist]
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have hd : dist (ray 0) (ray t) = t := by
      simpa only [zero_sub, abs_neg, abs_of_nonneg ht0] using acX le_rfl ht0
    have hxR := hR (mem_image_of_mem _ hx)
    have adp := dist_triangle (ray 0) x (ray t)
    rw [hd, dist_comm x (ray t)] at adp
    have hAR : A + R ≤ t := (le_max_right _ _).trans ht
    linarith
  have hI : 0 ≤ ∫ x, φ x ∂g.e6 := integral_nonneg hφ0
  apply le_of_forall_pos_le_add
  intro ε hε
  let A := (m : ℝ) * (∫ x, φ x ∂g.e6) / ε + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hquot : (m : ℝ) / A * (∫ x, φ x ∂g.e6) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]
    dsimp [A]
    have hcancel : ((m : ℝ) * (∫ x, φ x ∂g.e6) / ε) * ε =
        (m : ℝ) * (∫ x, φ x ∂g.e6) := div_mul_cancel₀ _ hε.ne'
    nlinarith
  simpa only [zero_add] using (hbound A hA).trans hquot
theorem nQr
    {m : ℕ} {M : Type*} [MetricSpace M] [T3Space M] [Qy M]
    [Qt M] [Ja M]
    [Qf (Qa ℝ (Fin (m + 1))) M]
    [Qi (𝓡 (m + 1)) ∞ M]
    (g : RiemannianMetric (m + 1) M) (D : aO g)
    (hm : 0 < m) (hcomplete : mC g)
    (m5 : D.bKS)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray : ℝ → M} (acX : ayY.a3Q ray)
    (φ : M → ℝ) (hφ : Qo (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ φ)
    (hc : Qp φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    Integrable (fun x => mvfderiv (𝓡 (m + 1))
      (ayY.aiH ray) x (D.gradient φ x)) g.e6 ∧
      0 ≤ ∫ x, mvfderiv (𝓡 (m + 1))
        (ayY.aiH ray) x (D.gradient φ x) ∂g.e6 := by
  have zO (x y : M) :
      |ayY.aiH ray x - ayY.aiH ray y| ≤ (g.edist x y).toReal := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, hdist] using
      (ayY.dxm acX).dist_le_mul x y
  obtain ⟨hi, alh⟩ := D.nQs zO hφ hc
  refine ⟨hi, ?_⟩
  have aaj := g.sC4 D hm hcomplete m5
    hdist acX φ hφ hc hφ0
  rw [alh] at aaj
  linarith
end PoincareMT.RiemannianMetric
end
end
section
open Set
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.RiemannianMetric
theorem sDb
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qq M] [Qf (Qa ℝ (Fin n)) M]
    [Qi (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (hcomplete : mC g)
    (f : M → ℝ)
    (hconvex : ∀ (curve : ℝ → M) (a b : ℝ), g.og curve (Icc a b) →
      ConvexOn ℝ (Icc a b) (f ∘ curve))
    {p x : M} (o8 : f p < f x) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧ ∃ curve : ℝ → M,
      g.og curve (Ioo (-ε) (1 + ε)) ∧ curve 0 = x ∧ curve 1 = p ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (curve s) (curve t) = ENNReal.ofReal |s - t| * g.edist x p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f (curve t) ≤ f x - c * t) ∧
      MapsTo curve (Icc (0 : ℝ) 1) {y | f y ≤ f x} := by
  obtain ⟨ε, hε, curve, aak, h0, h1, hmin⟩ :=
    g.bzJ hcomplete x p
  have hclosed : g.og curve (Icc (0 : ℝ) 1) := by
    intro t ht
    exact aak t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hconv := hconvex curve 0 1 hclosed
  have eHO : ∀ t ∈ Icc (0 : ℝ) 1, f (curve t) ≤ f x - (f x - f p) * t := by
    intro t ht
    have h := hconv.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
      (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = 1 by ring)
    simp only [Function.comp_apply, smul_eq_mul, mul_zero, mul_one, zero_add, h0, h1] at h
    nlinarith
  refine ⟨ε, hε, f x - f p, sub_pos.mpr o8, curve, aak, h0, h1, hmin, eHO, ?_⟩
  intro t ht
  exact (eHO t ht).trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr o8.le) ht.1))
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T3Space M]
  [Qq M] [Nonempty M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [NoncompactSpace M]
def jgf (g : RiemannianMetric 3 M) (S : Set M) : Prop :=
  ∀ (curve : ℝ → M) (a b : ℝ),
    g.og curve (Icc a b) →
    curve a ∈ S → curve b ∈ S → MapsTo curve (Icc a b) S
end PoincareMT.RiemannianMetric
namespace PoincareMT.aO
open PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T3Space M]
  [Qq M] [Nonempty M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [NoncompactSpace M]
  {g : RiemannianMetric 3 M}
def bR0 (D : aO g) : Prop :=
  ∀ (x : M) (u v : Qd (𝓡 3) x),
    g.inner x u u = 1 → g.inner x v v = 1 → g.inner x u v = 0 →
      0 < D.oH x u v
theorem bR0.nonnegative
    (D : aO g)
    (hpos : D.bR0) :
    D.ahW := by
  intro x u v
  exact D.jf6 x
    (fun u v hu hv huv => (hpos x u v hu hv huv).le) u v
end aO
end PoincareMT
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T3Space M]
  [Qq M] [Nonempty M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [NoncompactSpace M]
abbrev aZ := Poincare.Geometry.Riemannian.akh.ajl 2
def g7X (g : RiemannianMetric 3 M) (p : M) (r : ℝ) : Set M :=
  {x | (g.edist p x).toReal = r}
def jgb (g : RiemannianMetric 3 M) (p : M) (a b : ℝ) : Set M :=
  {x | a ≤ (g.edist p x).toReal ∧ (g.edist p x).toReal ≤ b}
structure bpZ (g : RiemannianMetric 3 M) (p : M) where
  toHomeomorph :
    (aZ × {r : ℝ // r ∈ Ioi (0 : ℝ)}) ≃ₜ {x : M // x ≠ p}
  djX : ∀ z,
    (g.edist p ((toHomeomorph z : {x : M // x ≠ p}) : M)).toReal = z.2
namespace bpZ
variable {g : RiemannianMetric 3 M} {p : M}
@[simp] theorem coe_toHomeomorph (H : bpZ g p) (z) :
    ((H.toHomeomorph z : {x : M // x ≠ p}) : M) = H.toHomeomorph z := rfl
end bpZ
structure aHG (g : RiemannianMetric 3 M) where
  center : M
  jgh : jgf g {center}
  euclidean : Qu (𝓡 3) (𝓡 3)
    (Qa ℝ (Fin 3)) M ∞
  jgi : euclidean 0 = center
  radial : bpZ g center
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qq M] [Qf (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
theorem sD7
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    {o p : M} {c : ℝ}
    (oW : letI := g.toMetricSpace;
      Poincare.Riemannian.ayY.aDP o c = {p})
    {r : ℝ} (hr : 0 < r) :
    ∃ X : (y : M) → TangentSpace (𝓡 n) y,
      ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% X) ∧
      ∀ y : M, r ≤ (g.edist y p).toReal → ∀ γ : ℝ → M,
        g.og γ (Icc 0 (g.edist y p).toReal) → γ 0 = y →
        γ (g.edist y p).toReal = p →
        (∀ t ∈ Icc 0 (g.edist y p).toReal,
          g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) →
        (∀ s ∈ Icc 0 (g.edist y p).toReal, ∀ t ∈ Icc 0 (g.edist y p).toReal,
          g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) →
        g.inner y (X y) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) ≤ -1 := by
  classical
  let := g.toMetricSpace
  let : SecondCountableTopology M := g.secondCountableTopology
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let cone (y : M) : Set (TangentSpace (𝓡 n) y) :=
    if dist y p < r then univ else
      {v | ∀ γ : ℝ → M,
        g.og γ (Icc 0 (g.edist y p).toReal) → γ 0 = y →
        γ (g.edist y p).toReal = p →
        (∀ t ∈ Icc 0 (g.edist y p).toReal,
          g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) →
        (∀ s ∈ Icc 0 (g.edist y p).toReal, ∀ t ∈ Icc 0 (g.edist y p).toReal,
          g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) →
        g.inner y v (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) ≤ -1}
  have hconv (y : M) : Convex ℝ (cone y) := by
    dsimp only [cone]
    split_ifs with hy
    · exact convex_univ
    · intro v hv w hw a b ha hb hab γ hγ hγ0 hγL oM hmin
      have hv' := hv γ hγ hγ0 hγL oM hmin
      have hw' := hw γ hγ hγ0 hγL oM hmin
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      calc
        _ ≤ a * (-1) + b * (-1) := add_le_add
          (mul_le_mul_of_nonneg_left hv' ha) (mul_le_mul_of_nonneg_left hw' hb)
        _ = -1 := by nlinarith only [hab]
  have hlocal (x : M) : ∃ U ∈ 𝓝 x, ∃ s : (y : M) → TangentSpace (𝓡 n) y,
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% s) U ∧
        ∀ y ∈ U, s y ∈ cone y := by
    by_cases hx : dist x p < r
    · let U : Set M := {y | dist y p < r}
      have hU : IsOpen U := isOpen_lt (continuous_id.dist continuous_const) continuous_const
      refine ⟨U, hU.mem_nhds hx, fun _ => 0, ?_, ?_⟩
      · exact (contMDiff_zeroSection ℝ (TangentSpace (𝓡 n) : M → Type _)).contMDiffOn
      · intro y hy
        change dist y p < r at hy
        simp only [cone, if_pos hy, mem_univ]
    · have hxp : x ≠ p := by
        intro heq
        exact hx (by simpa [heq] using hr)
      obtain ⟨U, rho, κ, hU, hxU, jD, hκ, _, hderiv⟩ :=
        g.sD6 D hc hsec oW hxp
      refine ⟨U, hU.mem_nhds hxU, fun y => (-κ⁻¹) • g.gradient rho y, ?_, ?_⟩
      · exact ((g.bp1 jD).const_smul_section (a := -κ⁻¹)).contMDiffOn
      · intro y hy
        dsimp only [cone]
        split_ifs with hyr
        · exact mem_univ _
        · intro γ hγ hγ0 hγL oM hmin
          have hd := hderiv y hy γ hγ hγ0 hγL oM hmin
          simp only [map_smul, smul_apply, smul_eq_mul, g.aha]
          calc
            _ ≤ (-κ⁻¹) * κ := mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr (inv_nonneg.mpr hκ.le))
            _ = -1 := by rw [neg_mul, inv_mul_cancel₀ hκ.ne']
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (𝓡 n) (TangentSpace (𝓡 n) : M → Type _) cone hconv hlocal
  refine ⟨X, X.contMDiff, ?_⟩
  intro y hy
  have hy' : ¬ dist y p < r := not_lt.mpr hy
  simpa only [cone, if_neg hy', mem_ofPred_eq] using hX y
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sVC (D : aO g)
    {u : M → ℝ}
    (af3 : ∀ φ : M → ℝ, Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ → ∀ x,
      IsLocalMax (fun y => u y - φ y) x → 0 ≤ D.laplacian φ x)
    {K U : Set M} (hK : Qj K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hu : Qg u K) {φ : M → ℝ}
    (hφ : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ U)
    (ab7 : ∀ x ∈ interior K, D.laplacian φ x < 0)
    (fq : ∀ x ∈ K, x ∉ interior K → u x ≤ φ x) :
    ∀ x ∈ K, u x ≤ φ x := by
  intro x hx
  by_contra aKA
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩
    (hu.sub (hφ.continuousOn.mono hKU))
  have hpos : 0 < u q - φ q :=
    (sub_pos.mpr (lt_of_not_ge aKA)).trans_le (hmax hx)
  have aEo : q ∈ interior K := by
    by_contra hnot
    exact (not_le_of_gt hpos) (sub_nonpos.mpr (fq q hq hnot))
  obtain ⟨Φ, hΦ, heq⟩ := Poincare.Manifold.cXY hU hφ (hKU hq)
  have hlocal : IsLocalMax (fun y => u y - Φ y) q := by
    filter_upwards [isOpen_interior.mem_nhds aEo, heq] with y hy hyΦ
    rw [hyΦ, heq.self_of_nhds]
    exact hmax (interior_subset hy)
  have h := af3 Φ hΦ q hlocal
  rw [D.aUf heq] at h
  exact (not_le_of_gt (ab7 q aEo)) h
private theorem sVD (D : aO g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U) :
    Qg (D.laplacian f) U := by
  intro x hx
  obtain ⟨F, hF, heq⟩ := Poincare.Manifold.cXY hU hf hx
  have heq' : D.laplacian F =ᶠ[𝓝 x] D.laplacian f := by
    filter_upwards [heq.eventually_nhds] with y hy
    exact D.aUf hy
  exact ((D.bir hF).continuousAt.congr_of_eventuallyEq heq'.symm).continuousWithinAt
private theorem sVE (D : aO g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U) :
    Qg (fun y => g.inner y (D.gradient f y) (D.gradient f y)) U := by
  intro x hx
  obtain ⟨F, hF, heq⟩ := Poincare.Manifold.cXY hU hf hx
  have heq' : (fun y => g.inner y (D.gradient F y) (D.gradient F y)) =ᶠ[𝓝 x]
      (fun y => g.inner y (D.gradient f y) (D.gradient f y)) := by
    filter_upwards [heq.eventually_nhds] with y hy
    have oR : D.gradient F y = D.gradient f y := by
      unfold gradient
      rw [Poincare.aMc hy]
    rw [oR]
  exact ((D.bsj hF hF).continuousAt.congr_of_eventuallyEq
    heq'.symm).continuousWithinAt
private theorem sVF (D : aO g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U) (α : ℝ) :
    D.laplacian (fun y => Real.exp (-α * f y)) x = Real.exp (-α * f x) *
      (α ^ 2 * g.inner x (D.gradient f x) (D.gradient f x) - α * D.laplacian f x) := by
  obtain ⟨F, hF, heq⟩ := Poincare.Manifold.cXY hU hf hx
  have oR : D.gradient F x = D.gradient f x := by
    unfold gradient
    rw [Poincare.aMc heq]
  let e := fun r : ℝ => Real.exp (-α * r)
  have hes : Qs ℝ ∞ e := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have cyD (r : ℝ) : deriv e r = -α * Real.exp (-α * r) := by
    have h := (Real.hasDerivAt_exp (-α * r)).comp r ((hasDerivAt_id r).const_mul (-α))
    simpa only [e, Function.comp_def, mul_one, mul_comm] using h.deriv
  have sVG (r : ℝ) : deriv (deriv e) r = α ^ 2 * Real.exp (-α * r) := by
    rw [show deriv e = fun s => -α * e s from funext cyD]
    rw [deriv_const_mul _ (hes.differentiable (by simp) r), cyD]
    ring
  have hl := D.c7B hF hes x
  have hexp : e ∘ F =ᶠ[𝓝 x] (fun y => Real.exp (-α * f y)) := by
    filter_upwards [heq] with y hy
    simp only [Function.comp_apply, e, hy]
  rw [D.aUf hexp, cyD, sVG,
    heq.self_of_nhds, oR, D.aUf heq] at hl
  rw [hl]
  ring
theorem sVH (D : aO g)
    {f : M → ℝ} {K U : Set M} (hK : Qj K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (oR : ∀ x ∈ K, 0 < g.inner x (D.gradient f x) (D.gradient f x)) :
    ∃ α : ℝ, 0 < α ∧ ∀ x ∈ K, 0 < D.laplacian (fun y => Real.exp (-α * f y)) x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne
    ((D.sVE hU hf).mono hKU)
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne
    ((D.sVD hU hf).mono hKU)
  let Q := g.inner q (D.gradient f q) (D.gradient f q)
  have hQ : 0 < Q := oR q hq
  let α := (|D.laplacian f p| + 1) / Q
  have hα : 0 < α := div_pos (by positivity) hQ
  have hαQ : α * Q = |D.laplacian f p| + 1 := div_mul_cancel₀ _ hQ.ne'
  refine ⟨α, hα, ?_⟩
  intro x hx
  have hmin' : Q ≤ g.inner x (D.gradient f x) (D.gradient f x) := hmin hx
  have cq8 : D.laplacian f x ≤ D.laplacian f p := hmax hx
  have hmul := mul_le_mul_of_nonneg_left hmin' hα.le
  have mo : 0 < α * g.inner x (D.gradient f x) (D.gradient f x) -
      D.laplacian f x := by linarith [le_abs_self (D.laplacian f p)]
  rw [D.sVF hU hf (hKU hx) α]
  apply mul_pos (Real.exp_pos _)
  have h := mul_pos hα mo
  nlinarith
omit [T3Space M] [Qi (𝓡 n) ∞ M] in
private theorem nXv
    (e : Qc (Qa ℝ (Fin n)) M)
    (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (z : Qa ℝ (Fin n)) :
    Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => ‖e.symm y - z‖ ^ 2) e.target := by
  have hnorm : Qs ℝ ∞ (fun v : Qa ℝ (Fin n) => ‖v - z‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  intro y hy
  exact (hnorm.contMDiff.contMDiffAt.comp y
    (hei.contMDiffAt (e.open_target.mem_nhds hy))).contMDiffWithinAt
omit [T3Space M] in
private theorem sVI (D : aO g)
    (e : Qc (Qa ℝ (Fin n)) M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (z : Qa ℝ (Fin n)) {x : M} (hx : x ∈ e.target)
    (hne : e.symm x ≠ z) :
    0 < g.inner x (D.gradient (fun y => ‖e.symm y - z‖ ^ 2) x)
      (D.gradient (fun y => ‖e.symm y - z‖ ^ 2) x) := by
  let f := fun y => ‖e.symm y - z‖ ^ 2
  have hf := (nXv e hei z).contMDiffAt
    (e.open_target.mem_nhds hx)
  apply g.pos x
  intro hzero
  have hdf : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x = 0 :=
    (g.dw2 f x).mp hzero
  let w := e.symm x
  have hw : w ∈ e.source := e.map_target hx
  have hcomp : (f ∘ e) =ᶠ[𝓝 w] (fun v => ‖v - z‖ ^ 2) := by
    filter_upwards [e.open_source.mem_nhds hw] with v hv
    simp only [Function.comp_apply, f, e.left_inv hv]
  have hew := (he.contMDiffAt (e.open_source.mem_nhds hw)).mdifferentiableAt (by simp)
  have hfx : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (e w) := by
    rw [show e w = x from e.right_inv hx]
    exact hf.mdifferentiableAt (by simp)
  have sVJ : fderiv ℝ (fun v : Qa ℝ (Fin n) => ‖v - z‖ ^ 2) w = 0 := by
    rw [← hcomp.fderiv_eq, ← mfderiv_eq_fderiv, mfderiv_comp w hfx hew,
      show e w = x from e.right_inv hx, hdf]
    simp
  have hder := ((hasFDerivAt_id w).sub_const z).norm_sq
  have hz := congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ => L (w - z))
    (hder.fderiv.symm.trans sVJ)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_apply, id_eq, zero_apply, innerSL_apply_apply] at hz
  simp only [two_smul, real_inner_self_eq_norm_sq] at hz
  have hnorm : ‖w - z‖ ^ 2 = 0 := by
    linarith
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)))
theorem sVK (D : aO g)
    {u : M → ℝ} (hu : Ql u) (hzero : ∀ x, u x ≤ 0)
    (af3 : ∀ φ : M → ℝ, Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ → ∀ x,
      IsLocalMax (fun y => u y - φ y) x → 0 ≤ D.laplacian φ x)
    (e : Qc (Qa ℝ (Fin n)) M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (z : Qa ℝ (Fin n)) {r R c : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : 0 < c) (hR : Metric.closedBall z R ⊆ e.source)
    (hinner : ∀ v ∈ Metric.closedBall z r, u (e v) ≤ -c) :
    ∀ v ∈ Metric.ball z R, u (e v) < 0 := by
  let C := Metric.closedBall z R \ Metric.ball z r
  let K := e '' C
  have hC : Qj C := (isCompact_closedBall z R).diff Metric.isOpen_ball
  have hCs : C ⊆ e.source := fun _ hv => hR hv.1
  have hK : Qj K := hC.image_of_continuousOn (e.continuousOn.mono hCs)
  have hKU : K ⊆ e.target := by
    rintro x ⟨v, hv, rfl⟩
    exact e.map_source (hCs hv)
  let f := fun y => ‖e.symm y - z‖ ^ 2
  have hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f e.target :=
    nXv e hei z
  have oR : ∀ x ∈ K, 0 < g.inner x (D.gradient f x) (D.gradient f x) := by
    rintro x ⟨v, hv, rfl⟩
    apply D.sVI e he hei z (e.map_source (hCs hv))
    rw [e.left_inv (hCs hv)]
    intro hvz
    exact hv.2 (by simpa [hvz] using hr)
  obtain ⟨α, hα, sVL⟩ := D.sVH hK e.open_target hKU hf oR
  let F := fun y => Real.exp (-α * f y)
  have hF : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ F e.target := by
    intro x hx
    exact Real.contDiff_exp.contMDiff.contMDiffAt.comp_contMDiffWithinAt x
      ((contMDiffWithinAt_const.mul (hf x hx)))
  let φ := fun y => c * Real.exp (-α * R ^ 2) + (-c) * F y
  have hφ : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ e.target :=
    contMDiffOn_const.add (contMDiffOn_const.mul hF)
  have g95 : ∀ x ∈ interior K, D.laplacian φ x < 0 := by
    intro x hx
    have hxK := interior_subset hx
    have hsmooth : Jb (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (-c) * F y) x :=
      (contMDiffOn_const.mul hF).contMDiffAt
      (e.open_target.mem_nhds (hKU hxK))
    change D.laplacian (fun y => c * Real.exp (-α * R ^ 2) + (-c) * F y) x < 0
    rw [D.eob hsmooth, D.beZ]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (sVL x hxK)
  have fq : ∀ x ∈ K, x ∉ interior K → u x ≤ φ x := by
    rintro x ⟨v, hv, rfl⟩ hnot
    have hvR : ‖v - z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv.1
    have hrv : r ≤ ‖v - z‖ := by
      simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hv.2
    have gnP := hCs hv
    have hrad : ‖v - z‖ = r ∨ ‖v - z‖ = R := by
      by_contra aKA
      have sVM : r < ‖v - z‖ := lt_of_le_of_ne hrv (Ne.symm (not_or.mp aKA).1)
      have sVN : ‖v - z‖ < R := lt_of_le_of_ne hvR (not_or.mp aKA).2
      let V := Metric.ball z R \ Metric.closedBall z r
      have hVopen : IsOpen V := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
      have hVC : V ⊆ C := by
        intro w hw
        exact ⟨Metric.ball_subset_closedBall hw.1, fun hw' => hw.2 (Metric.ball_subset_closedBall hw')⟩
      have hvV : v ∈ V := by simpa [V, Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm] using And.intro sVN sVM
      apply hnot
      exact (e.isOpen_image_of_subset_source hVopen (hVC.trans hCs)).subset_interior_iff.mpr
        (image_mono hVC) ⟨v, hvV, rfl⟩
    have aeh : f (e v) = ‖v - z‖ ^ 2 := by simp only [f, e.left_inv gnP]
    rcases hrad with hrad | hrad
    · have hi : u (e v) ≤ -c := hinner v (by simp [Metric.mem_closedBall, dist_eq_norm, hrad])
      have hFle : F (e v) ≤ 1 := by
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sq_nonneg _))
      have hCpos : 0 < c * Real.exp (-α * R ^ 2) := mul_pos hc (Real.exp_pos _)
      dsimp [φ]
      nlinarith
    · have crm : φ (e v) = 0 := by dsimp [φ, F]; rw [aeh, hrad]; ring
      rw [crm]
      exact hzero _
  have hcomp := D.sVC af3 hK e.open_target hKU
    hu.continuousOn hφ g95 fq
  intro v hv
  by_cases hvr : ‖v - z‖ ≤ r
  · exact (hinner v (by simpa [Metric.mem_closedBall, dist_eq_norm] using hvr)).trans_lt (neg_neg_of_pos hc)
  have hvC : v ∈ C := ⟨Metric.ball_subset_closedBall hv,
    fun hv' => hvr (by simpa [Metric.mem_ball, dist_eq_norm] using (Metric.ball_subset_closedBall hv' : v ∈ Metric.closedBall z r))⟩
  have hvR : ‖v - z‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  have aeh : f (e v) = ‖v - z‖ ^ 2 := by simp only [f, e.left_inv (hCs hvC)]
  have hexp : Real.exp (-α * R ^ 2) < F (e v) := by
    apply Real.exp_lt_exp.mpr
    rw [aeh]
    have hsq : ‖v - z‖ ^ 2 < R ^ 2 := sq_lt_sq₀ (norm_nonneg _) (hr.trans hrR).le |>.mpr hvR
    exact mul_lt_mul_of_neg_left hsq (neg_neg_of_pos hα)
  have sVO : φ (e v) < 0 := by dsimp [φ]; nlinarith
  exact (hcomp (e v) ⟨v, hvC, rfl⟩).trans_lt sVO
theorem sVP (D : aO g)
    {u : M → ℝ} (hu : Ql u) (hzero : ∀ x, u x ≤ 0)
    (af3 : ∀ φ : M → ℝ, Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ → ∀ x,
      IsLocalMax (fun y => u y - φ y) x → 0 ≤ D.laplacian φ x)
    (e : Qc (Qa ℝ (Fin n)) M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (z : Qa ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (hRU : Metric.closedBall z R ⊆ e.source) (hz : u (e z) < 0) :
    ∀ v ∈ Metric.ball z R, u (e v) < 0 := by
  have hzU : z ∈ e.source := hRU (Metric.mem_closedBall_self hR.le)
  have hc : ContinuousAt (fun v => u (e v)) z := hu.continuousAt.comp (e.continuousAt hzU)
  have hn : {v | u (e v) < u (e z) / 2} ∈ 𝓝 z :=
    hc.preimage_mem_nhds (Iio_mem_nhds (by linarith : u (e z) < u (e z) / 2))
  obtain ⟨s, hs, hsN⟩ := Metric.mem_nhds_iff.mp hn
  let r := min s R / 2
  have hr : 0 < r := half_pos (lt_min hs hR)
  have hrs : r < s := (half_lt_self (lt_min hs hR)).trans_le (min_le_left _ _)
  have hrR : r < R := (half_lt_self (lt_min hs hR)).trans_le (min_le_right _ _)
  apply D.sVK hu hzero af3 e he hei z hr hrR
    (show 0 < -(u (e z) / 2) by linarith) hRU
  intro v hv
  simpa only [neg_neg] using (hsN (Metric.closedBall_subset_ball hrs hv)).le
theorem sVQ (D : aO g)
    {u : M → ℝ} (hu : Ql u) (hzero : ∀ x, u x ≤ 0)
    (af3 : ∀ φ : M → ℝ, Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ → ∀ x,
      IsLocalMax (fun y => u y - φ y) x → 0 ≤ D.laplacian φ x)
    (e : Qc (Qa ℝ (Fin n)) M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (z : Qa ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (hRU : Metric.closedBall z R ⊆ e.source) (hz : u (e z) = 0) :
    ∀ v ∈ Metric.ball z (R / 4), u (e v) = 0 := by
  intro v hv
  apply le_antisymm (hzero _)
  by_contra aKA
  have ceM : u (e v) < 0 := lt_of_not_ge aKA
  have hsub : Metric.closedBall v (R / 2) ⊆ Metric.closedBall z R := by
    intro w hw
    have hw' : dist w v ≤ R / 2 := hw
    have hv' : dist v z < R / 4 := hv
    have ht := dist_triangle w v z
    change dist w z ≤ R
    linarith
  have hneg := D.sVP hu hzero af3 e he hei v (half_pos hR)
    (hsub.trans hRU) ceM
  have hzv : z ∈ Metric.ball v (R / 2) := by
    have hv' : dist v z < R / 4 := hv
    rw [Metric.mem_ball, dist_comm]
    linarith
  have h := hneg z hzv
  rw [hz] at h
  exact lt_irrefl _ h
theorem sVR [Qy M] (D : aO g)
    {u : M → ℝ} (hu : Ql u) (hzero : ∀ x, u x ≤ 0)
    (af3 : ∀ φ : M → ℝ, Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ → ∀ x,
      IsLocalMax (fun y => u y - φ y) x → 0 ≤ D.laplacian φ x)
    {x₀ : M} (hx₀ : u x₀ = 0) : ∀ x, u x = 0 := by
  let Z := {x | u x = 0}
  have b4N : IsClosed Z := isClosed_eq hu continuous_const
  have sVS : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    let e := (chartAt (Qa ℝ (Fin n)) x).symm
    let z := e.symm x
    have hxU : x ∈ e.target := mem_chart_source _ _
    have hzU : z ∈ e.source := e.map_target hxU
    obtain ⟨s, hs, hsU⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hzU)
    let R := s / 2
    have hR : 0 < R := half_pos hs
    have hRU : Metric.closedBall z R ⊆ e.source :=
      (Metric.closedBall_subset_ball (half_lt_self hs)).trans hsU
    have he : Qh (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart_symm
    have hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart
    have hz : u (e z) = 0 := by rw [e.right_inv hxU]; exact hx
    have heq := D.sVQ hu hzero af3 e he hei z hR hRU hz
    have hn : e '' Metric.ball z (R / 4) ∈ 𝓝 x := by
      rw [← e.right_inv hxU]
      exact e.image_mem_nhds hzU (Metric.ball_mem_nhds _ (by positivity))
    apply mem_of_superset hn
    rintro y ⟨v, hv, rfl⟩
    exact heq v hv
  have sVT : Z = univ := IsClopen.eq_univ ⟨b4N, sVS⟩ ⟨x₀, hx₀⟩
  intro x
  have hx : x ∈ Z := by rw [sVT]; trivial
  exact hx
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
variable {m : ℕ} {M : Type*} [Qb M] [T3Space M] [Qq M]
  [Qf (Qa ℝ (Fin (m + 1))) M]
  [Qi (𝓡 (m + 1)) ∞ M]
theorem sVU
    (g : RiemannianMetric (m + 1) M) (D : aO g)
    (hm : 0 < m) (hcomplete : mC g)
    (m5 : ∀ y : M, ∀ v : Qd (𝓡 (m + 1)) y, 0 ≤ D.e4 y v v)
    {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) (x : M) :
    g.aiH γ x + g.aiH (fun t => γ (-t)) x = 0 := by
  apply D.sVR
    ((g.gnL hγ).add (g.gnL (g.eoa hγ)))
    (g.sVc hγ)
    (fun φ hφ y hmax =>
      g.sVx D hm hcomplete m5 hγ hφ hmax)
    (g.sVd hγ 0)
theorem kNI
    (g : RiemannianMetric (m + 1) M) (D : aO g)
    (hm : 0 < m) (hcomplete : mC g)
    (m5 : ∀ y : M, ∀ v : Qd (𝓡 (m + 1)) y, 0 ≤ D.e4 y v v)
    {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) (x : M) :
    g.aiH (fun t => γ (-t)) x = -g.aiH γ x := by
  linarith [g.sVU D hm hcomplete m5 hγ x]
end PoincareMT.RiemannianMetric
end
end
section
open Set VectorField MeasureTheory
open scoped Manifold ContDiff Bundle Matrix Interval Topology
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qf (Qa ℝ (Fin 2)) S] [Qi (𝓡 2) ∞ S]
noncomputable def eJR
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : Qn (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (y : S) : Qd (𝓡 2) y :=
  mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (awf F b) (fun _ => (0, 1)) y
noncomputable def gpa (g : RiemannianMetric 2 S)
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : Qn (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (y : S) : Qd (𝓡 2) y :=
  (Real.sqrt (g.inner y (eJR F b y)
    (eJR F b y)))⁻¹ • eJR F b y
omit [Qf (Qa ℝ (Fin 2)) S] [Qi (𝓡 2) ∞ S] in
theorem kQq
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : Qn (Fin 3) ℝ (Qa ℝ (Fin 2))) (t : ℝ) :
    (awf F b).symm (0, t) = F (AffineMap.lineMap (b 0) (b 2) t) := by
  have h := fbq F b 0 2 t
  have he : AffineMap.lineMap (aAu 0) (aAu 2) t =
      (0, t) := by
    change AffineMap.lineMap ((0, 0) : ℝ × ℝ) (0, 1) t = (0, t)
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  rwa [he] at h
section Rectangle
end Rectangle
end PoincareMT.Topology.Surface
end
section
open Set VectorField
open scoped Manifold ContDiff Bundle Matrix
namespace PoincareMT.Topology.Surface
def c8j (r : Equiv.Perm (Fin 3)) : ℝ :=
  let v := aAu (r.symm 1) - aAu (r.symm 0)
  let w := aAu (r.symm 2) - aAu (r.symm 0)
  v.1 * w.2 - v.2 * w.1
theorem s9i (r : Equiv.Perm (Fin 3)) :
    c8j r ^ 2 = 1 := by
  have h01 : r.symm 0 ≠ r.symm 1 := r.symm.injective.ne (by decide)
  have h02 : r.symm 0 ≠ r.symm 2 := r.symm.injective.ne (by decide)
  have h12 : r.symm 1 ≠ r.symm 2 := r.symm.injective.ne (by decide)
  unfold c8j
  generalize h0 : r.symm 0 = i at *
  generalize h1 : r.symm 1 = j at *
  generalize h2 : r.symm 2 = k at *
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [aAu] at *
theorem s8Q (k : Fin 3) :
    c8j (Equiv.addRight k) = 1 := by
  fin_cases k <;> norm_num [c8j, aAu,
    Equiv.addRight, Fin.neg_def, Fin.add_def, Matrix.cons_val]
  rfl
variable {S : Type*} [Qb S]
  [Qf (Qa ℝ (Fin 2)) S] [Qi (𝓡 2) ∞ S]
theorem s9j
    (g : RiemannianMetric 2 S)
    (F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2))) (r : Equiv.Perm (Fin 3))
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (Q : RiemannianMetric.a5j g (awf F b))
    (R : RiemannianMetric.a5j g (awf F (b.reindex r))) :
    let x := F (b (r.symm 0))
    g.bV2 x (Q.first x) (Q.second x) (R.first x) (R.second x) =
      c8j r := by
  let x := F (b (r.symm 0))
  let e := awf F b
  let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0)) x
  let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1)) x
  let v := aAu (r.symm 1) - aAu (r.symm 0)
  let w := aAu (r.symm 2) - aAu (r.symm 0)
  let V := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => v) x
  let W := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => w) x
  have hx : x ∈ F.target := F.map_source (hb (subset_convexHull ℝ _ (mem_range_self _)))
  have hxQ : x ∈ e.source := by rwa [c8k]
  have hxR : x ∈ (awf F (b.reindex r)).source := by
    rwa [c8k]
  have hbr : convexHull ℝ (range (b.reindex r)) ⊆ F.source := by
    simpa only [AffineBasis.coe_reindex, EquivLike.range_comp] using hb
  have gph := s9k F (b.reindex r) hF hFi hbr g R
  rw [kQL, kQL,
    gpi F b hF hFi hb,
    gpi F b hF hFi hb] at gph
  change 0 < g.bV2 x (R.first x) (R.second x) V W at gph
  let P := g.bV2 x (Q.first x) (Q.second x) X Y
  let N := g.bV2 x (R.first x) (R.second x) V W
  let δ := g.bV2 x (Q.first x) (Q.second x) (R.first x) (R.second x)
  have hP : 0 < P := Q.positive x hxQ
  have hN : 0 < N := gph
  have hd : N * δ = P * c8j r := by
    rw [← g.n3H x (Q.first x) (Q.second x)
      (R.dNH x hxR) (R.dNI x hxR) (R.orthogonal x hxR) V W]
    rw [show V = v.1 • X + v.2 • Y from jly e x v,
      show W = w.1 • X + w.2 • Y from jly e x w]
    simp only [P, RiemannianMetric.bV2, map_add, map_smul,
      add_apply, smul_apply, smul_eq_mul, c8j, v, w]
    ring
  have hδ : δ ^ 2 = 1 := g.n3I x
    (Q.dNH x hxQ) (Q.dNI x hxQ) (Q.orthogonal x hxQ)
    (R.dNH x hxR) (R.dNI x hxR) (R.orthogonal x hxR)
  have hκ := s9i r
  change δ = c8j r
  rcases sq_eq_one_iff.mp hδ with hδ | hδ <;>
    rcases sq_eq_one_iff.mp hκ with hκ | hκ <;> nlinarith
theorem s9l
    (g : RiemannianMetric 2 S)
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : Qn (Fin 3) ℝ (Qa ℝ (Fin 2))) (r : Equiv.Perm (Fin 3))
    (hF : Qh (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qh (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (Q : RiemannianMetric.a5j g (awf F b))
    (R : RiemannianMetric.a5j g (awf F (b.reindex r))) :
    ∀ z ∈ convexHull ℝ (range b),
      g.bV2 (F z) (Q.first (F z)) (Q.second (F z))
        (R.first (F z)) (R.second (F z)) = c8j r := by
  have hsQ : (awf F b).source = F.target := c8k F b
  have hsR : (awf F (b.reindex r)).source = F.target :=
    c8k F (b.reindex r)
  obtain ⟨δ, _, hδ⟩ := g.n3J
    (hsQ ▸ Q.fbk) (hsQ ▸ Q.fF1)
    (hsR ▸ R.fbk) (hsR ▸ R.fF1)
    (hsQ ▸ Q.dNH) (hsQ ▸ Q.dNI) (hsQ ▸ Q.orthogonal)
    (hsR ▸ R.dNH) (hsR ▸ R.dNI) (hsR ▸ R.orthogonal)
    (convex_convexHull ℝ (range b)).isPreconnected (F.continuousOn.mono hb)
    (fun _ hz => F.map_source (hb hz))
  have hzero := s9j g F b r hF hFi hb Q R
  dsimp only at hzero
  rw [hδ _ (subset_convexHull ℝ _ (mem_range_self (r.symm 0)))] at hzero
  intro z hz
  exact (hδ z hz).trans hzero
theorem s9m
    {g : RiemannianMetric 2 S} (D : aO g)
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : Qn (Fin 3) ℝ (Qa ℝ (Fin 2))) (r : Equiv.Perm (Fin 3))
    (hF : Qh (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qh (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (Q : RiemannianMetric.a5j g (awf F b))
    (R : RiemannianMetric.a5j g (awf F (b.reindex r)))
    (T V : (x : S) → Qd (𝓡 2) x)
    {z : Qa ℝ (Fin 2)} (hz : z ∈ convexHull ℝ (range b)) :
    D.aLc R.first R.second T V (F z) =
      c8j r * D.aLc Q.first Q.second T V (F z) := by
  have hx : F z ∈ (awf F b).source := by
    rw [c8k]
    exact F.map_source (hb hz)
  rw [D.n3K Q.first Q.second R.first R.second T V (F z)
    (Q.dNH _ hx) (Q.dNI _ hx) (Q.orthogonal _ hx)]
  change g.bV2 (F z) (Q.first (F z)) (Q.second (F z))
    (R.first (F z)) (R.second (F z)) * _ = _
  rw [s9l g F b r hF hFi hb Q R z hz]
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Bundle Matrix
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
def eJ1
    (b : Qn (Fin 3) ℝ (Qa ℝ (Fin 2))) :
    Qn (Fin 3) ℝ (Qa ℝ (Fin 2)) :=
  (b.reindex (Equiv.swap 0 2)).reindex (Equiv.swap 1 2)
@[simp] theorem aeZs
    (b : Qn (Fin 3) ℝ (Qa ℝ (Fin 2))) (k : Fin 3) :
    eJ1 b k = ![b 2, b 0, b 1] k := by
  fin_cases k <;> simp [eJ1, Equiv.swap_apply_def]
theorem n57
    (b : Qn (Fin 3) ℝ (Qa ℝ (Fin 2))) :
    convexHull ℝ (range (eJ1 b)) =
      convexHull ℝ (range b) := by
  simp only [eJ1, AffineBasis.coe_reindex, EquivLike.range_comp]
theorem tdu
    (b : Qn (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (h0 : 0 < f (b 0)) (h1 : f (b 1) < 0) :
    bSh f (b 0) (b 1) ∈ Ioo (0 : ℝ) 1 :=
  ⟨auZ.cPn f _ _ h0 h1,
    auZ.cPo f _ _ h0 h1⟩
def ckP
    (b : Qn (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (h0 : 0 < f (b 0)) (h1 : f (b 1) < 0) (i : Bool) :
    Qn (Fin 3) ℝ (Qa ℝ (Fin 2)) :=
  (c8q (eJ1 b)
    (tdu b f h0 h1) i).reindex
      (if i then (Equiv.swap 1 2).trans (Equiv.swap 0 1) else Equiv.swap 0 1)
@[simp] theorem aeZt
    (b : Qn (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (h0 : 0 < f (b 0)) (h1 : f (b 1) < 0) (i : Bool) (k : Fin 3) :
    ckP b f h0 h1 i k =
      ![b (if i then 1 else 0), b 2, auZ f (b 0) (b 1)] k := by
  cases i <;> fin_cases k <;>
    simp [ckP, Equiv.swap_apply_def,
      auZ, bSh]
theorem tdv
    (b : Qn (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (h0 : 0 < f (b 0)) (h1 : f (b 1) < 0) (i : Bool) (k : Fin 3) :
    ckP b f h0 h1 i k =
      vE.eoU b f (![if i then 1 else 0, 2, 3] k) := by
  cases i <;> fin_cases k <;>
    simp [vE.eoU]
theorem tdj
    (b : Qn (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (h0 : 0 < f (b 0)) (h1 : f (b 1) < 0) (i : Bool) :
    convexHull ℝ (range (ckP b f h0 h1 i)) ⊆
      convexHull ℝ (range b) := by
  simp only [ckP, AffineBasis.coe_reindex, EquivLike.range_comp]
  rw [← n57 b]
  exact hq6 _ _ i
theorem tdw (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (i : Bool) (k : Fin 3) :
    ckP (a9Z (M.position ∘ v) hv) f h0 h1 i k =
      (M.aq4 f v h0 h1 (![if i then 1 else 0, 2, 3] k) :
        Qa ℝ (Fin 2)) := by
  rw [M.ht7]
  exact tdv _ f h0 h1 i k
theorem tdx (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (i : Bool) :
    {M.aq4 f v h0 h1 (if i then 1 else 0), M.aq4 f v h0 h1 2,
      M.aq4 f v h0 h1 3} ∈ (M.ce6 f v hv h0 h1).triangles := by
  classical
  rw [M.fGj]
  cases i <;> simp [vE.fbH]
variable {S : Type*} [Qb S]
  [Qf (Qa ℝ (Fin 2)) S] [Qi (𝓡 2) ∞ S]
theorem kRD (g : RiemannianMetric 2 S)
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : Qn (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (hF : Qh (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qh (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (h0 : 0 < f (b 0)) (h1 : f (b 1) < 0) (x : S) :
    (∑ i : Bool, ∑ k : Fin 3,
      if F (ckP b f h0 h1 i k) = x then
        au8 g F (ckP b f h0 h1 i) k else 0) =
      (∑ k : Fin 3, if F (b k) = x then au8 g F b k else 0) +
        if F (auZ f (b 0) (b 1)) = x then Real.pi else 0 := by
  classical
  have hb' : convexHull ℝ (range (eJ1 b)) ⊆ F.source := by
    rwa [n57]
  have hq : AffineMap.lineMap (eJ1 b 1)
      (eJ1 b 2) (bSh f (b 0) (b 1)) =
        auZ f (b 0) (b 1) := by
    simp [auZ, bSh]
  simp only [ckP, kRg]
  rw [tb3 g F _ hF hFi hb', hq]
  simp only [eJ1, kRg]
end PoincareMT.Topology.Surface
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.M36
export PoincareMT.adY
  (aL0 gGW iuy cyk fmL iuE jSk a4B ewT jSG chI cTk fWQ fmM)
end PoincareMT.M36
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Metric Function
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
theorem qyM {r : Real} (hr : 0 < r) :
    range (fun q : S1 => r • (q : E2)) = sphere (0 : E2) r := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    simp
  · intro hx
    have hxnorm := mem_sphere_zero_iff_norm.mp hx
    have hq : ‖r⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hxnorm,
        inv_mul_cancel₀ hr.ne']
    refine ⟨⟨r⁻¹ • x, mem_sphere_zero_iff_norm.mpr hq⟩, ?_⟩
    simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E3 := Qa Real (Fin 3)
theorem mv6
    {v : E3} (hv : ‖v‖ = 1) {b c s : Real} (hbc : b ≤ c) (hs : 0 < s)
    (A Q : Qu 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (D : Qu (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hD : ∀ (t : Real) (x : Hemisphere.Plane v), b ≤ t →
      D (t • v + (x : E3)) = t • v + (Q x : E3)) :
    D '' (agE hv c s hs.ne' A '' ah3 v) =
      agE hv c s hs.ne' (A.trans Q) '' ah3 v := by
  rw [← image_comp]
  apply image_congr
  intro y hy
  change D (agE hv c s hs.ne' A y) =
    agE hv c s hs.ne' (A.trans Q) y
  rw [bgG, bgG,
    hD _ _ (hbc.trans (le_add_of_nonneg_right
      (mul_nonneg hs.le (cUy hy))))]
  rfl
theorem qyz
    {v : E3} (hv : ‖v‖ = 1) {a c s : Real} (hca : c ≤ a) (hs : 0 < s)
    (A : Qu 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (D : Qu (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hD : ∀ x, inner Real v x ≤ a → D x = x) :
    D '' (agE hv c (-s) (neg_ne_zero.mpr hs.ne') A ''
      ah3 v) =
      agE hv c (-s) (neg_ne_zero.mpr hs.ne') A ''
        ah3 v := by
  calc
    _ = id '' (agE hv c (-s) (neg_ne_zero.mpr hs.ne') A ''
        ah3 v) := by
      apply image_congr
      intro y hy
      obtain ⟨z, hz, rfl⟩ := hy
      apply hD
      rw [bKP]
      have hnonneg := cUy hz
      nlinarith
    _ = _ := image_id _
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qa Real (Fin 2)
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
theorem qvH
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {p : S2} (hunique : ∀ q, h q = h p →
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 → q = p)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, h (e x) = h p - x 0 ^ 2 + x 1 ^ 2)
    {r : Real} (hr : 0 < r) (hrs : agC r ⊆ e.source) :
    let K := connectedComponentIn (h ⁻¹' {h p}) p \ e '' aiU r
    ∀ q ∈ K, ∃ (γ : Real → S2) (a b : Real),
      ContMDiff 𝓘(Real, Real) (𝓡 2) ∞ γ ∧ Topology.IsEmbedding γ ∧
      (∀ t, Function.Injective (mfderiv 𝓘(Real, Real) (𝓡 2) γ t)) ∧
      a < b ∧ γ '' Icc a b = connectedComponentIn K q ∧
      range (fun i : Fin 2 × Fin 2 => e (contact r i)) ∩ connectedComponentIn K q =
        {γ a, γ b} := by
  obtain ⟨H, _, _, acP, hKL, awT⟩ :=
    qvJ hh hunique e he0 hep he hei zF hr hrs
  obtain ⟨_, hlocal, axW⟩ :=
    qvK hh hunique e he0 hep he hei zF hr hrs H acP
  dsimp only
  intro q hq
  obtain ⟨γ, a, b, z, hγ, hγe, hγd, hab, hγJ, hz, hγr⟩ := awT q hq
  refine ⟨γ, a, b, hγ, hγe, hγd, hab, hγJ, ?_⟩
  apply Poincare.Topology.qvL
    hKL hz hγe hab hγJ hγr hlocal
  intro x hx
  obtain ⟨δ, α, hδ, hα, hα0, _, hαL, hαK⟩ := axW x hx
  exact ⟨δ, hδ, α, hα, hα0, hαL, hαK⟩
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp Plane.deX.deY
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private theorem qp6
    (Q : Qu (𝓡 2) (𝓡 2) E2 E2 ∞) {C : S1 → E2}
    (hC : _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ C) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (Q ∘ C) := by
  apply Poincare.Geometry.Manifold.bj0
    (Q.contMDiff.comp hC.contMDiff) (Q.injective.comp hC.isEmbedding.injective)
  intro q
  rw [mfderiv_comp q (Q.contMDiff.mdifferentiable (by simp) _)
    (hC.contMDiff.mdifferentiable (by simp) q)]
  exact (Q.mfderivToContinuousLinearEquiv (by simp) (C q)).injective.comp
    ((hC.isImmersion.isImmersionAt q).drR (by simp))
private theorem iHy
    (Q : Qu (𝓡 2) (𝓡 2) E2 E2 ∞) {C D : S1 → E2}
    (h : aOI C D) : aOI (Q ∘ C) (Q ∘ D) := by
  obtain ⟨F, hF, hin⟩ := h
  refine ⟨F.trans Q, ?_, ?_⟩
  · change (Q ∘ F) '' sphere (0 : E2) 1 = range (Q ∘ D)
    rw [image_comp, hF, range_comp]
  · rintro x ⟨q, rfl⟩
    obtain ⟨u, hu, he⟩ := hin (mem_range_self q)
    exact ⟨u, hu, congrArg Q he⟩
private theorem qp7
    (Q : Qu (𝓡 2) (𝓡 2) E2 E2 ∞) (C D : S1 → E2) :
    aOI (Q ∘ C) (Q ∘ D) ↔ aOI C D := by
  constructor
  · intro h
    simpa only [comp_def, Q.symm_apply_apply] using iHy Q.symm h
  · exact iHy Q
private theorem ezI
    (R : Qu (𝓡 2) (𝓡 2) E2 E2 ∞) (C : S1 → E2) (x : E2) :
    x ∈ range (R.symm ∘ C) ↔ R x ∈ range C := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q, (R.apply_symm_apply _).symm⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, by change R.symm (C q) = x; rw [hq, R.symm_apply_apply]⟩
theorem zzA
    (R : Qu (𝓡 2) (𝓡 2) E2 E2 ∞)
    (C D : Fin 2 → S1 → E2)
    (hC : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (C i))
    (hD : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (D i))
    (bgc : Disjoint (range (C 0)) (range (C 1)))
    (bbj : Disjoint (range (D 0)) (range (D 1)))
    (ake : ∀ i j, i ≠ j → (aOI (C i) (C j) ↔ aOI (D i) (D j)))
    {r t w a ρ : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2)
    (hρ : 0 < ρ) (hρa : ρ < a) (haw : a < w) (hwr : w ≤ aFW r t)
    (u6 : ∀ i : Fin 2, ∀ s ∈ Ioo (-w) w,
      R (bcQ t (WithLp.toLp 2 ![s, (i : Real)])) ∈
        range (C i) ∩ range (D i))
    (eeK : ∀ x ∈ aiU r, R x ∈ range (C 0) ∪ range (C 1) →
      -(x 0)^2 + (x 1)^2 = -t)
    (mqC : ∀ x ∈ aiU r, R x ∈ range (D 0) ∪ range (D 1) →
      -(x 0)^2 + (x 1)^2 = -t) :
    ρ < r ∧ ∃ K : Set E2, Qj K ∧ Disjoint K (R '' agC ρ) ∧
      ∃ Φ : Real → Qu (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Φ 0 x = x) ∧
        Qs Real ∞ (fun z : Real × E2 => Φ z.1 z.2) ∧
        Qs Real ∞ (fun z : Real × E2 => (Φ z.1).symm z.2) ∧
        (∀ u x, x ∉ K → Φ u x = x) ∧
        (∀ i, Φ 1 '' range (C i) = range (D i)) ∧
        ∃ U : Set E2, IsOpen U ∧ R '' agC ρ ⊆ U ∧
          ∀ u, EqOn (Φ u) id U := by
  let C' : Fin 2 → S1 → E2 := fun i => R.symm ∘ C i
  let D' : Fin 2 → S1 → E2 := fun i => R.symm ∘ D i
  have hC' (i : Fin 2) : _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (C' i) :=
    qp6 R.symm (hC i)
  have hD' (i : Fin 2) : _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (D' i) :=
    qp6 R.symm (hD i)
  have mqD : Disjoint (range (C' 0)) (range (C' 1)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp bgc ((ezI R (C 0) x).mp hx)
      ((ezI R (C 1) x).mp hy)
  have mqE : Disjoint (range (D' 0)) (range (D' 1)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp bbj ((ezI R (D 0) x).mp hx)
      ((ezI R (D 1) x).mp hy)
  have hn (i j : Fin 2) (hij : i ≠ j) :
      aOI (C' i) (C' j) ↔ aOI (D' i) (D' j) :=
    (qp7 R.symm (C i) (C j)).trans
      ((ake i j hij).trans (qp7 R.symm (D i) (D j)).symm)
  have he (i : Fin 2) (s : Real) (hs : s ∈ Ioo (-w) w) :
      bcQ t (WithLp.toLp 2 ![s, (i : Real)]) ∈
        range (C' i) ∩ range (D' i) :=
    ⟨(ezI R (C i) _).mpr (u6 i s hs).1,
      (ezI R (D i) _).mpr (u6 i s hs).2⟩
  have hCl (x : E2) (hx : x ∈ aiU r)
      (hm : x ∈ range (C' 0) ∪ range (C' 1)) : -(x 0)^2 + (x 1)^2 = -t := by
    apply eeK x hx
    exact hm.imp ((ezI R (C 0) x).mp)
      ((ezI R (C 1) x).mp)
  have hDl (x : E2) (hx : x ∈ aiU r)
      (hm : x ∈ range (D' 0) ∪ range (D' 1)) : -(x 0)^2 + (x 1)^2 = -t := by
    apply mqC x hx
    exact hm.imp ((ezI R (D 0) x).mp)
      ((ezI R (D 1) x).mp)
  obtain ⟨hρr, K, hK, cr4, Ψ, h0, hΨ, hΨi, hfix, hmatch, U, hU, mqF, iHz⟩ :=
    zzp C' D' hC' hD' mqD mqE
      hn hr ht htr hρ hρa haw hwr he hCl hDl
  let Φ (u : Real) := (R.symm.trans (Ψ u)).trans R
  refine ⟨hρr, R '' K, hK.image R.continuous, ?_, Φ, ?_, ?_, ?_, ?_, ?_,
    R '' U, R.toHomeomorph.isOpenMap _ hU, image_mono mqF, ?_⟩
  · apply disjoint_left.mpr
    rintro x ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
    exact disjoint_left.mp cr4 hy ((R.injective heq) ▸ hz)
  · intro x
    change R (Ψ 0 (R.symm x)) = x
    rw [h0, R.apply_symm_apply]
  · exact R.contDiff.comp
      (hΨ.comp (contDiff_fst.prodMk (R.symm.contDiff.comp contDiff_snd)))
  · exact R.contDiff.comp
      (hΨi.comp (contDiff_fst.prodMk (R.symm.contDiff.comp contDiff_snd)))
  · intro u x hx
    have hnK : R.symm x ∉ K := fun hh => hx ⟨R.symm x, hh, R.apply_symm_apply x⟩
    change R (Ψ u (R.symm x)) = x
    rw [hfix u _ hnK, R.apply_symm_apply]
  · intro i
    change (R ∘ Ψ 1 ∘ R.symm) '' range (C i) = range (D i)
    rw [image_comp, image_comp, ← range_comp, hmatch i]
    change R '' range (R.symm ∘ D i) = range (D i)
    rw [← range_comp]
    simp only [comp_def, R.apply_symm_apply]
  · intro u x hx
    obtain ⟨y, hy, rfl⟩ := hx
    change R (Ψ u (R.symm (R y))) = R y
    rw [R.symm_apply_apply, iHz u hy]
    rfl
end Poincare.Manifold.kG.akl.Terminal
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
open Classical in
theorem j3.abys
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qc X V3} {L : Set X}
    (he : j3 e L) (hL : Qj L)
    {q : ℝ → X} (hq : e5 e q I) (hqi : InjOn q I)
    (hzero : q 0 ∈ frontier L) (hone : q 1 ∈ frontier L)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, q t ∉ L)
    {W : Set X} (hW : IsOpen W) (hqW : MapsTo q I W)
    (U : Fin 2 → Set X) (hU : ∀ i, IsOpen (U i))
    (hU0 : q 0 ∈ U 0) (hU1 : q 1 ∈ U 1)
    (S : Fin 2 → Set X) (aaW : ∀ i, oG e (S i))
    (hSL : ∀ i, S i ⊆ frontier L) :
    ∃ (s : Finset (L ∪ q '' I : Set X)) (F : X → (s → ℝ × V3)) (C : Set X)
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 5 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : C ≃ₜ K.space) (g : (s → ℝ × V3) → C) (b : I ≃ₜ (A 2).space),
      Qj C ∧ L ∪ q '' I ⊆ interior C ∧ Ql F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ i, A i ≤ K ∧ (A i).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A i).vertices) → t ∈ (A i).faces) ∧
      K.space = F '' C ∧ (A 0).space = F '' L ∧
      (A 1).space = F '' frontier L ∧ (A 2).space = F '' (q '' I) ∧
      (A 3).space = F '' S 0 ∧ (A 4).space = F '' S 1 ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      Qg g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      b.f8 ∧ (∀ t : I, (b t : s → ℝ × V3) = F (q t)) ∧
      (∀ t ∈ (A 2).faces, t.card ≤ 2) ∧
      (∀ x ∈ C, ∃ (i : ι) (V : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V) ∧
      ∀ p ∈ (A 2).vertices, ∃ G : Qc X V3,
        MapsTo (fun z => (g z : X)) (K.jZ p).space G.source ∧
        (K.jZ p).n9 (fun z => G (g z)) ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        G.source ⊆ interior C ∩ W ∧
        ((G.source ⊆ Lᶜ ∧ ∃ v : V3, v ≠ 0 ∧
          ∀ y ∈ G.source, y ∈ q '' I ↔ ∃ r : ℝ, G y = r • v) ∨
        ∃ (i : Fin 2) (A : V3 →L[ℝ] ℝ) (v : V3),
          G.source ⊆ U i ∧ A v = 1 ∧
          (∀ y ∈ G.source, y ∈ L ↔ 0 ≤ A (G y)) ∧
          (∀ y ∈ G.source, y ∈ frontier L ↔ A (G y) = 0) ∧
          ∀ y ∈ G.source,
            y ∈ q '' I ↔ ∃ r : ℝ, r ≤ 0 ∧ G y = r • v) := by
  classical
  obtain ⟨s, F, C, K0, A0, H0, g, b0, hC, lP, hFc, akw, hK0, hA0,
    aGr, eI2, m1V, iXu, m1W, hA04, hH0, hgc, hg, abw, hb0, iXv, r8⟩ :=
    he.abyu hL hq hqi S aaW hSL
  have hqC (t : ℝ) (ht : t ∈ I) : q t ∈ C :=
    interior_subset (lP (Or.inr ⟨t, ht, rfl⟩))
  have hgF (x : X) (hx : x ∈ C) : (g (F x) : X) = x := by
    have h := hg (H0 ⟨x, hx⟩)
    rw [H0.symm_apply_apply] at h
    simpa only [hH0] using h
  have hginj : InjOn (fun z => (g z : X)) K0.space := by
    intro x hx y hy hxy
    have hi : H0.symm ⟨x, hx⟩ = H0.symm ⟨y, hy⟩ :=
      Subtype.ext ((hg ⟨x, hx⟩).symm.trans (hxy.trans (hg ⟨y, hy⟩)))
    exact congrArg Subtype.val (H0.symm.injective hi)
  have fw5 : MapsTo (fun z => (g z : X)) (A0 2).space (q '' I) := by
    intro z hz
    obtain ⟨x, ⟨t, ht, rfl⟩, rfl⟩ := iXu.subset hz
    exact ⟨t, ht, (hgF (q t) (hqC t ht)).symm⟩
  have hqWC : MapsTo q I (interior C ∩ W) :=
    fun t ht => ⟨lP (Or.inr ⟨t, ht, rfl⟩), hqW ht⟩
  obtain ⟨K, A, hK, asp, hA, hdim, ac6⟩ :=
    he.abyh hq hqi hzero hone kZ
      (isOpen_interior.inter hW) hqWC U hU hU0 hU1 K0 hK0 abw hginj
      A0 (fun i => (hA0 i).2.1) (fun i => zV (hA0 i).1) 2 fw5
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr asp.aaN.symm)
  let b : I ≃ₜ (A 2).space := b0.trans (Homeomorph.setCongr (hA 2).2.1.symm)
  have hb : b.f8 := hb0.trans
    (Homeomorph.cD4 (hA 2).2.1.symm (A 2)
      (hK.subset (hA 2).1) (hA 2).2.1)
  refine ⟨s, F, C, K, A, H, g, b, hC, lP, hFc, akw, hK,
    fun i => ⟨(hA i).1, hK.subset (hA i).1, (hA i).2.2⟩,
    asp.aaN.trans aGr, (hA 0).2.1.trans eI2, (hA 1).2.1.trans m1V,
    (hA 2).2.1.trans iXu, (hA 3).2.1.trans m1W, (hA 4).2.1.trans hA04,
    fun x => hH0 x, ?_, ?_, ?_, hb, fun t => iXv t, hdim, r8, ac6⟩
  · rwa [asp.aaN]
  · intro z
    exact hg ⟨z, asp.aaN.subset z.property⟩
  · rwa [asp.aaN]
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry amA
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abvH
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qc X V3} {P : Set X}
    (hP : j3 e P) (hF : Qj (frontier P))
    (hne : (frontier P).Nonempty) :
    ∃ C : cMM (frontier P),
      C.positive = P ∧ C.negative = (interior P)ᶜ := by
  classical
  let : CompactSpace (frontier P) := isCompact_iff_compactSpace.mp hF
  let : Nonempty (frontier P) := hne.to_subtype
  have hFP : frontier P ⊆ P := hP.closed.frontier_subset
  have hFQ : frontier P ⊆ (interior P)ᶜ := fun _ hx => hx.2
  have hlocal (x : frontier P) :
      ∃ B : Qc X (V2 × ℝ), (x : X) ∈ B.source ∧
        (∀ y ∈ B.source, y ∈ frontier P ↔ (B y).2 = 0) ∧
        (∀ y ∈ B.source, y ∈ P ↔ 0 ≤ (B y).2) ∧
        ∀ y ∈ B.source, y ∈ (interior P)ᶜ ↔ (B y).2 ≤ 0 := by
    obtain ⟨ell, v, B, hv, hxB, _, _, kF⟩ := hP.halfspace x x.property
    have hell : ell.toAffineMap.linear ≠ 0 := by
      intro h
      have hval : ell.toAffineMap.linear v = 1 := hv
      rw [h] at hval
      norm_num at hval
    obtain ⟨T, hT⟩ := ell.m03 (F := V2) v hv (by simp)
    let B' := B.transHomeomorph T
    refine ⟨B', hxB, ?_, ?_, ?_⟩
    · intro y hy
      change y ∈ frontier P ↔ (T (B y)).2 = 0
      rw [hT]
      exact ((B.aN7 ell hell kF).apply_mem_iff hy).symm
    · intro y hy
      change y ∈ P ↔ 0 ≤ (T (B y)).2
      rw [hT]
      exact kF y hy
    · intro y hy
      change y ∉ interior P ↔ (T (B y)).2 ≤ 0
      rw [hT, B.rdI ell hell kF hy]
      exact not_lt
  have hpos (x : frontier P) :
      ∃ c : Qc (frontier P × Ico (0 : ℝ) 1) P,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion hFP a := by
    obtain ⟨B, hxB, hpair, kH, _⟩ := hlocal x
    exact gWb B hFP hpair kH x hxB
  have hneg (x : frontier P) :
      ∃ c : Qc (frontier P × Ico (0 : ℝ) 1)
          ((interior P)ᶜ : Set X),
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion hFQ a := by
    obtain ⟨B, hxB, hpair, _, kH⟩ := hlocal x
    exact mZ4 B hFQ hpair kH x hxB
  obtain ⟨Up, hUp, _, cp, hcp⟩ := e3L
    (Set.inclusion hFP) (Set.inclusion_injective hFP) hpos
  obtain ⟨Um, hUm, _, cm, hcm⟩ := e3L
    (Set.inclusion hFQ) (Set.inclusion_injective hFQ) hneg
  have hunion : P ∪ (interior P)ᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ P
    · exact Or.inl hx
    · exact Or.inr (fun hi => hx (interior_subset hi))
  have hinter : P ∩ (interior P)ᶜ = frontier P := by
    simp only [frontier, hP.closed.closure_eq, sdiff_eq]
  let C : cMM (frontier P) :=
    { neighborhood := univ
      positive := P
      negative := (interior P)ᶜ
      iVV := isOpen_univ
      base_subset := subset_univ _
      union_eq := hunion
      inter_eq := hinter
      gWf := hP.closed.preimage continuous_subtype_val
      gWg := isOpen_interior.isClosed_compl.preimage continuous_subtype_val
      dhw := Up
      eiK := Um
      dZI := hUp
      eDS := hUm
      dZH := cp
      fwD := cm
      fwC := fun s => congrArg (Subtype.val : P → X) (hcp s)
      gWe := fun s =>
        congrArg (Subtype.val : ((interior P)ᶜ : Set X) → X) (hcm s) }
  exact ⟨C, rfl, rfl⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qe E] [Qk ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] {T : azB E}
local notation "I" => Icc (-1 : ℝ) 1
theorem dZQ.iWW
    (P : dZQ T)
    (F : ∀ p : (T.marked 2).vertices, kmn P p) :
    Nonempty (iWS T) := by
  classical
  choose H hH hcenter kH kZ mo abH using fun p => (F p).iW0
  choose f hf hvalue using hH
  have hinj (p : (T.marked 2).vertices) :
      InjOn (f p) (T.aCI {(p : E)} ×ˢ I) := by
    intro x hx y hy he
    have hxy : H p ⟨x, hx⟩ = H p ⟨y, hy⟩ :=
      Subtype.ext ((hvalue p ⟨x, hx⟩).trans (he.trans (hvalue p ⟨y, hy⟩).symm))
    exact congrArg Subtype.val ((H p).injective hxy)
  have himage (p : (T.marked 2).vertices) :
      f p '' (T.aCI {(p : E)} ×ˢ I) = T.ad3 {(p : E)} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hvalue p ⟨y, hy⟩]
      exact (H p ⟨y, hy⟩).property
    · intro hx
      let y := (H p).symm ⟨x, hx⟩
      refine ⟨y, y.property, ?_⟩
      rw [← hvalue p y]
      exact congrArg Subtype.val ((H p).apply_symm_apply ⟨x, hx⟩)
  have aas (p : (T.marked 2).vertices) {s : Finset E}
      (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 2) (hps : (p : E) ∈ s)
      (x : E × ℝ) (hx : x ∈ T.aCI s ×ˢ I) : f p x = P.map s x := by
    have af9 : {(p : E)} ∈ (T.marked 2).faces := p.property
    have hstrict : ({(p : E)} : Finset E) ⊂ s := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.singleton_subset_iff.mpr hps, ?_⟩
      intro he
      have hc : 1 = 2 := by
        simpa only [Finset.card_singleton, hcard] using congrArg Finset.card he
      omega
    have hxq : x ∈ (T.ak6 {(p : E)} ∩ (T.marked 2).space) ×ˢ I :=
      ⟨⟨T.eiS af9 hstrict hx.1.1, hx.1.2⟩, hx.2⟩
    have hxB : x ∈ T.aCI {(p : E)} ×ˢ I :=
      ⟨(T.duV p).1 hxq.1, hx.2⟩
    exact (hvalue p ⟨x, hxB⟩).symm.trans
      ((kH p x hxq).trans ((F p).fwX s hs hcard.ge hps x hx))
  have aqI (p q : (T.marked 2).vertices) :
      T.aCI {(p : E)} ∩ T.aCI {(q : E)} =
        T.aCI {(p : E), (q : E)} ∧
      T.ad3 {(p : E)} ∩ T.ad3 {(q : E)} =
        T.ad3 {(p : E), (q : E)} := by
    have he : T.ad3 {(p : E)} ∩ T.ad3 {(q : E)} =
        T.ad3 {(p : E), (q : E)} := by
      simpa only [Finset.singleton_union] using T.duU {(p : E)} {(q : E)}
    refine ⟨?_, he⟩
    change (T.ad3 {(p : E)} ∩ (T.marked 2).space) ∩
      (T.ad3 {(q : E)} ∩ (T.marked 2).space) =
        T.ad3 {(p : E), (q : E)} ∩ (T.marked 2).space
    rw [← he]
    ext x
    simp only [mem_inter_iff]
    tauto
  have hempty (p q : (T.marked 2).vertices)
      (hs : ({(p : E), (q : E)} : Finset E) ∉ (T.marked 2).faces) :
      T.ad3 {(p : E), (q : E)} = ∅ := by
    apply T.m1m
      ⟨p, Finset.mem_insert_self _ _⟩ ?_ hs
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact p.property
    · exact q.property
  refine ⟨{
    map := f
    afd := hf
    injective := hinj
    image_eq := himage
    central := ?_
    proper := ?_
    positive := ?_
    negative := ?_
    agrees := ?_
    cEu := ?_ }⟩
  · intro p x hx
    exact (hvalue p ⟨(x, 0), ⟨hx, by norm_num⟩⟩).symm.trans (hcenter p x hx)
  · intro p x hx
    rw [← hvalue p ⟨x, hx⟩]
    exact kZ p ⟨x, hx⟩
  · intro p x hx
    rw [← hvalue p ⟨x, hx⟩]
    exact mo p ⟨x, hx⟩
  · intro p x hx
    rw [← hvalue p ⟨x, hx⟩]
    exact abH p ⟨x, hx⟩
  · intro p q x hx
    by_cases hpq : p = q
    · subst q
      rfl
    have hpq' : (p : E) ≠ (q : E) := fun he => hpq (Subtype.ext he)
    have hcard : ({(p : E), (q : E)} : Finset E).card = 2 := Finset.card_pair hpq'
    by_cases hs : ({(p : E), (q : E)} : Finset E) ∈ (T.marked 2).faces
    · have hxs : x ∈ T.aCI {(p : E), (q : E)} ×ˢ I :=
        ⟨(aqI p q).1.subset hx.1, hx.2⟩
      exact (aas p hs hcard (Finset.mem_insert_self _ _) x hxs).trans
        (aas q hs hcard (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) x hxs).symm
    · have hxs := (aqI p q).1.subset hx.1
      have hxN : x.1 ∈ T.ad3 {(p : E), (q : E)} := hxs.1
      rw [hempty p q hs] at hxN
      exact False.elim hxN
  · intro p q
    by_cases hpq : p = q
    · subst q
      simpa only [inter_self] using himage p
    have hpq' : (p : E) ≠ (q : E) := fun he => hpq (Subtype.ext he)
    have hcard : ({(p : E), (q : E)} : Finset E).card = 2 := Finset.card_pair hpq'
    rw [(aqI p q).1, (aqI p q).2]
    by_cases hs : ({(p : E), (q : E)} : Finset E) ∈ (T.marked 2).faces
    · rw [← P.image_eq _ hs hcard.ge]
      exact image_congr (fun x hx => aas p hs hcard (Finset.mem_insert_self _ _) x hx)
    · have iW1 : T.aCI {(p : E), (q : E)} = ∅ := by
        change T.ad3 {(p : E), (q : E)} ∩ (T.marked 2).space = ∅
        rw [hempty p q hs, empty_inter]
      rw [iW1, empty_prod, image_empty, hempty p q hs]
theorem dZQ.e3Z (P : dZQ T) :
    Nonempty (iWS T) := by
  classical
  exact P.iWW
    (fun p => Classical.choice (P.f7X p))
theorem azB.e3Z
    (T : azB E) : Nonempty (iWS T) := by
  classical
  exact (Classical.choice T.iWM).e3Z
end Geometry.SimplicialComplex
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem oG.abvi
    {E X ι : Type*} [Qe E] [Qk ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    {e : ι → Qc X V3} {S d q : Set X}
    (s : oG e S) (F : X → E) (hFc : Ql F)
    (hFi : InjOn F S)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hqd : q ⊆ d) (hdS : d ⊆ S) (hout : (S \ d).Nonempty)
    (hd : c8 (ℝ × ℝ) (F '' d) (F '' q)) :
    ∃ a : D ≃ₜ (S \ (d \ q) : Set X),
      (∀ x : D, (a x : X) ∈ q ↔ (x : V2) ∈ Q) ∧
      ContractibleSpace (S \ (d \ q) : Set X) ∧
      c8 (ℝ × ℝ) (F '' (S \ (d \ q))) (F '' q) := by
  obtain ⟨b, hb, atC⟩ := s.rd1 F hFc hFi hF
  let abvj := b.symm.trans (Homeomorph.setCongr
    (frontier_closedBall (0 : V3) one_ne_zero).symm)
  have kge : abvj.f8 := by
    exact hb.symm.setCongr rfl (frontier_closedBall (0 : V3) one_ne_zero).symm
  have abvk : (F '' S \ F '' d).Nonempty := by
    obtain ⟨x, hxS, hxd⟩ := hout
    refine ⟨F x, mem_image_of_mem F hxS, ?_⟩
    rintro ⟨y, hyd, hyx⟩
    exact hxd (hFi (hdS hyd) hxS hyx ▸ hyd)
  have hcomp := kge.iTE
    (isCompact_closedBall (0 : V3) 1) (convex_closedBall (0 : V3) 1)
    (by rw [interior_closedBall (0 : V3) one_ne_zero]; exact ⟨0, by simp⟩)
    (by simp) hd (image_mono hdS) abvk
  let T : Set X := S \ (d \ q)
  have himage : F '' T = F '' S \ (F '' d \ F '' q) := by
    change F '' (S \ (d \ q)) = _
    rw [hFi.image_sdiff_subset (sdiff_subset.trans hdS),
      (hFi.mono hdS).image_sdiff_subset hqd]
  have rd2 : c8 (ℝ × ℝ) (F '' T) (F '' q) :=
    himage.symm ▸ hcomp
  let j : S ≃ₜ F '' S := s.parametrization.symm.trans b
  have hj (x : S) : (j x : E) = F x := by
    change (b (s.parametrization.symm x) : E) = F x
    rw [atC, s.map_eq, s.parametrization.apply_symm_apply]
  have hjT (x : S) : (x : X) ∈ T ↔ (j x : E) ∈ F '' T := by
    rw [hj]
    constructor
    · exact mem_image_of_mem F
    · rintro ⟨y, hy, hyx⟩
      exact hFi hy.1 x.property hyx ▸ hy
  let jT : T ≃ₜ F '' T :=
    j.aqz sdiff_subset (image_mono sdiff_subset) hjT
  have abvl (x : T) : (jT x : E) = F x := hj ⟨x, x.property.1⟩
  let coordinates : (ℝ × ℝ) ≃L[ℝ] V2 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨c, hc, hcb⟩ := rd2.aXz coordinates
  let a : D ≃ₜ T := c.symm.trans jT.symm
  have dhm (x : D) : (a x : X) ∈ q ↔ (x : V2) ∈ Q := by
    have hax : (jT (a x) : E) = (c.symm x : E) := by
      change (jT (jT.symm (c.symm x)) : E) = _
      rw [jT.apply_symm_apply]
    have hq : (a x : X) ∈ q ↔ (c.symm x : E) ∈ F '' q := by
      rw [← hax, abvl]
      constructor
      · exact mem_image_of_mem F
      · rintro ⟨y, hy, hyx⟩
        exact hFi (hdS (hqd hy)) (a x).property.1 hyx ▸ hy
    have ciq := hcb (c.symm x)
    rw [c.apply_symm_apply, frontier_closedBall (0 : V2) one_ne_zero] at ciq
    exact hq.trans ciq
  let : ContractibleSpace D :=
    (convex_closedBall (0 : V2) 1).contractibleSpace ⟨0, by simp⟩
  exact ⟨a, dhm, a.symm.contractibleSpace, rd2⟩
private theorem rd3 : c8 (ℝ × ℝ) D Q := by
  let coordinates : (ℝ × ℝ) ≃L[ℝ] V2 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨c, hc, hcb⟩ :=
    aoI.bNf.aXz coordinates
  apply aoI.bNf.bnm
    sphere_subset_closedBall c.symm hc.symm
  intro x
  have hb := hcb (c.symm x)
  rw [c.apply_symm_apply, frontier_closedBall (0 : V2) one_ne_zero] at hb
  exact hb.symm
theorem oG.abvm
    {E X ι : Type*} [Qe E] [Qk ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    {e : ι → Qc X V3} {S : Set X}
    (s : oG e S) (F : X → E) (hFc : Ql F)
    (hFi : InjOn F S)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (v : V2 → X) (hv : e5 e v D)
    (hvi : InjOn v D) (hvS : MapsTo v D S) (hout : (S \ v '' D).Nonempty) :
    ∃ a : D ≃ₜ (S \ (v '' D \ v '' Q) : Set X),
      (∀ x : D, (a x : X) ∈ v '' Q ↔ (x : V2) ∈ Q) ∧
      ContractibleSpace (S \ (v '' D \ v '' Q) : Set X) ∧
      c8 (ℝ × ℝ) (F '' (S \ (v '' D \ v '' Q))) (F '' (v '' Q)) := by
  have hpair := rd3
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKD, _⟩, _⟩, _⟩ := hpair
  have r7 : fF (F ∘ v) D := by
    have hvK : e5 e v K.space := hKD.symm ▸ hv
    exact hKD ▸ hvK.aQN K hK hF
  have abvn : InjOn (F ∘ v) D := by
    intro x hx y hy hxy
    exact hvi hx hy (hFi (hvS hx) (hvS hy) hxy)
  have hd : c8 (ℝ × ℝ) (F '' (v '' D)) (F '' (v '' Q)) := by
    simpa only [image_image, Function.comp_def] using
      rd3.image r7 abvn
  exact s.abvi F hFc hFi hF
    (image_mono sphere_subset_closedBall) (image_subset_iff.mpr hvS) hout hd
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry Geometry.SimplicialComplex unitInterval
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abBH
    {E X ι : Type*} [Qe E] [Qk ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [DecidableEq E]
    [Qb X] [Nonempty X]
    {e : ι → Qc X V3} {N Y F : Set X}
    (hN : j3 e N) (hY : IsOpen Y) (j8 : Y ∩ frontier N = F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hdim : Module.finrank ℝ E = 2)
    (hcv : Convex ℝ K.space) (hne : (interior K.space).Nonempty)
    (f : E → X) (hfY : MapsTo f K.space Y)
    (B : K.vertices → Qc X V3)
    (lV : ∀ v i, (e i).symm.trans (B v) ∈ jz V3)
    (hsource : ∀ v : K.vertices, MapsTo f (K.jZ v).space (B v).source)
    (jU : ∀ v : K.vertices, (K.jZ v).n9 (B v ∘ f))
    (ayi : ∀ v, Disjoint (B v).source F ∨ ∃ ell : V3 →ᴬ[ℝ] ℝ,
      (∀ y ∈ (B v).source, y ∈ N ↔ 0 ≤ ell (B v y)) ∧
      ∀ y ∈ (B v).source, y ∈ F ↔ ell (B v y) = 0)
    (fq : ∀ x ∈ frontier K.space, f x ∉ F) :
    ∃ (G : C(I × K.space, X)) (g : E → X) (S : Set (Set E)),
      (∀ z, G z ∈ Y) ∧ (∀ x : K.space, G (0, x) = f x) ∧
      (∀ x : K.space, G (1, x) = g x) ∧
      (∀ (t : I) (x : K.space), (x : E) ∈ frontier K.space → G (t, x) = f x) ∧
      e5 e g K.space ∧ S.Finite ∧
      (∀ s ∈ S, ∃ n : ℕ, ∃ p : Polygon E (n + 3),
        Function.Injective p ∧ p.vH ∧ p.boundary ℝ = s) ∧
      S.PairwiseDisjoint id ∧ K.space ∩ g ⁻¹' F = ⋃ s ∈ S, s ∧
      ∀ s ∈ S, s ⊆ interior K.space := by
  classical
  obtain ⟨a, b, v, T0, R, L, Q, C, T, G0, G, g0, g, p, hab, hpair, hv,
    hT0, rgI, eUg, hR, hRT, hL, hQ, hT, hTK, du1, hC,
    hp0, hpY, bM6, c5L, kmY, mD, dJJ, w8, j6,
    gtX, d6n, arT, nT, hGY, hG0, hG1, hg⟩ :=
    hN.abBv K hY j8 hK hdim hcv hne f hfY B
      lV hsource jU ayi
  obtain ⟨a7m, hgf, b3C⟩ := nT fq
  have hCS := fun s => (hC s).2.1
  have hLC := fun s => (hC s).2.2.1
  have hCT := fun s => (hC s).2.2.2.1
  have abBI := fun s => (hC s).2.2.2.2.1
  have abBJ := fun s => (hC s).2.2.2.2.2.2.1
  have abBK := fun s => (hC s).2.2.2.2.2.2.2.1
  have abBL := fun s => (hC s).2.2.2.2.2.2.2.2.1
  have e2N := fun s => (hC s).2.2.2.2.2.2.2.2.2.1
  have bth := fun s => (hC s).2.2.2.2.2.2.2.2.2.2
  obtain ⟨ell, owner, A, hell, kH, ayR, oA, hzero, abBM, rgK⟩ :=
    T.abBD hT hdim (hTK.symm ▸ hcv) (hTK.symm ▸ hne)
      C du1 g (fun s => B (v s)) N F bth abBK (fun s => by
        rcases ayi (v s) with hd | ⟨ell, hN, hF⟩
        · exact Or.inl hd
        · exact Or.inr ⟨ell.toAffineMap, hN, hF⟩)
  have abBN (s : {s : K.faces // s.val.card = 3}) (z : Finset E)
      (hz : z ∈ (C s).faces) (hc : z.card = 3) :=
    K.abBG T hdim C (fun s => (hCS s).subset) g
      (fun s => B (v s)) ell owner A ayR oA (hCT s hz) hz hc
  have m2Q (k : {s : K.faces // s.val.card = 2}) :
      (Q k).space = convexHull ℝ (k.val.val : Set E) := by
    rw [← hpair k, Finset.coe_pair, convexHull_pair]
    exact (hQ k).2.1
  have cLR (k : {s : K.faces // s.val.card = 2}) :
      segment ℝ (a k : E) (b k : E) ⊆ T0.space :=
    fun _ hx => eUg.symm.subset (mem_iUnion.mpr ⟨k, hx⟩)
  have c13 (k : {s : K.faces // s.val.card = 2}) :
      g0 (a k) = p (a k) 1 ∧ g0 (b k) = p (b k) 1 := by
    have hh := j6 k 1 (cLR k (left_mem_segment ℝ _ _)) (cLR k (right_mem_segment ℝ _ _))
    exact ⟨(d6n _).symm.trans hh.1, (d6n _).symm.trans hh.2⟩
  have bBJ (k : {s : K.faces // s.val.card = 2}) :
      MapsTo g0 (segment ℝ (a k : E) (b k : E)) (B (a k)).source := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := (segment_eq_image_lineMap ℝ (a k : E) (b k : E)).subset hx
    have hh := (w8 k 1 ⟨r, hr⟩ (cLR k (lineMap_mem_segment ℝ _ _ hr))).1
    rwa [d6n] at hh
  have mkt (k : {s : K.faces // s.val.card = 2}) (r : I) :
      B (a k) (g0 (AffineMap.lineMap (a k : E) (b k : E) (r : ℝ))) =
        AffineMap.lineMap (B (a k) (g0 (a k))) (B (a k) (g0 (b k))) (r : ℝ) := by
    have hh := (w8 k 1 r (cLR k (lineMap_mem_segment ℝ _ _ r.property))).2
    rw [d6n] at hh
    simpa only [← (c13 k).1, ← (c13 k).2] using hh
  have hmarked {q : E} (hq : q ∈ T.cpT A) : g q ∈ F := by
    obtain ⟨z, hz, _, hqz, hq0⟩ := hq.2
    exact (hzero z hz q (subset_convexHull ℝ _ hqz)).mp hq0
  have iXZ := fun q : T.cpT A =>
    K.abBm hK hdim R T L C Q (fun s => (hL s).1)
      (fun s => (hL s).2.1) (fun k => (hQ k).1) m2Q (fun s => (hC s).1)
      hCS hLC abBI abBJ hTK du1 g0 g N F e2N
      (fun x hx => kmY ⟨x, hx⟩) abBL b3C a b hab hpair (fun k => B (a k))
      bBJ mkt (fun k => ayi (a k)) (fun s => B (v s)) ell A
      bth hell kH abBN q.property.1 (hmarked q.property)
  have abBO : ∀ z ∈ T.faces, z.card = 2 → ∃ q ∈ z, q ∉ T.cpT A := by
    intro z hz hc
    obtain ⟨q, hq, hqF⟩ := dJJ z hz hc
    exact ⟨q, hq, fun hm => hqF (hmarked hm)⟩
  have k9 := T.abBP hT hdim A g F
    (fun z hz _ => hzero z hz) (hTK.symm ▸ b3C)
  obtain ⟨S, hS, bYG, hdisjoint, hcover, hsub, hinterior⟩ :=
    T.abBQ abBM hT abBO k9 iXZ
  have abBR : T.c5M A ⊆ interior T.space := by
    intro x hx
    obtain ⟨hxT, hxF⟩ := rgK.subset hx
    by_contra hn
    exact b3C x (hTK ▸ (show x ∈ frontier T.space from ⟨subset_closure hxT, hn⟩)) hxF
  refine ⟨G, g, S, hGY, hG0, hG1, a7m, hg, hS, bYG, hdisjoint, ?_, ?_⟩
  · exact (congrArg (fun s : Set E => s ∩ g ⁻¹' F) hTK).symm.trans (rgK.symm.trans hcover)
  · simpa only [hTK] using hinterior abBR
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem j3.rdP
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qc X V3} {N B F R C : Set X}
    (he : j3 e N) (hN : Qj N) (bg0 : N.Nonempty)
    (hB : IsClosed B) (hF : IsClosed F) (hBF : Disjoint B F)
    (cW : frontier N = B ∪ F) (hFne : F.Nonempty)
    (hFU : F ⊆ R \ C)
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x), ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) :
    ∃ (s : Finset N) (phi : X → (s → ℝ × V3))
      (K A : SimplicialComplex ℝ (s → ℝ × V3))
      (g : (s → ℝ × V3) → N)
      (n : ℕ) (pick : Fin n ↪ A.lJ.pZ.ConnectedComponent)
      (S : Fin n → Set X) (aAI : Fin n → ℕ),
      Ql phi ∧ InjOn phi N ∧
      (∀ i, k7 (phi ∘ (e i).symm) (e i).target) ∧
      (∀ z ∈ K.space, phi (g z) = z) ∧
      K.faces.Finite ∧ A ≤ K ∧ A.faces.Finite ∧
      e5 e (fun z => (g z : X)) K.space ∧
      InjOn (fun z => (g z : X)) K.space ∧
      (∀ t ∈ A.faces, ∃ u ∈ A.faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ A.faces, t.card = 2 →
        {u : Finset (s → ℝ × V3) | u ∈ A.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2) ∧
      (∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space) ∧
      0 < n ∧
      (∀ i, S i = (fun z => (g z : X)) '' (A.abX (pick i)).space) ∧
      (⋃ i, S i) = F ∧ (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, Qj (S i) ∧ IsConnected (S i) ∧ S i ⊆ F ∧
        (∀ x ∈ S i, _root_.connectedComponentIn F x = S i) ∧
        ∃ HC : (A.abX (pick i)).space ≃ₜ S i,
          ∀ z, (HC z : X) = (g z : X)) ∧
      (∀ i, Nat.card (A.abX (pick i)).vertices +
        Nat.card (Triangle
          (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) +
        2 * aAI i = Nat.card (Edge
          (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) + 2) ∧
      (∀ i, aAI i = 0 → Nonempty (oG e (S i))) ∧
      ∀ gamma : C(Metric.sphere (0 : Fin 2 → ℝ) 1, F),
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (dO.acZ.map gamma.continuous)) ≠ 1 →
        ∃ (i : Fin n) (cWA : C(Metric.sphere (0 : Fin 2 → ℝ) 1, S i)),
          (∀ u, (gamma u : X) ∈ S i) ∧
          (∀ u, (cWA u : X) = (gamma u : X)) ∧
          FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (dO.acZ.map cWA.continuous)) ≠ 1 ∧
          0 < aAI i := by
  classical
  obtain ⟨s, phi, K, A, H, g, HB, n, pick, S, jw, aDI, hK, hAK, hA, _, _, _, hH,
    _, hg, abw, _, _, fq, ac6, hpure, k9, abz, hn, hS,
    hunion, hdisjoint, aqt, aaW⟩ :=
    he.gbK hN bg0 hB hF hBF cW hFne
  have hgi : InjOn (fun z => (g z : X)) K.space := by
    intro x hx y hy hxy
    have hinv : H.symm ⟨x, hx⟩ = H.symm ⟨y, hy⟩ :=
      Subtype.ext ((hg ⟨x, hx⟩).symm.trans (hxy.trans (hg ⟨y, hy⟩)))
    exact congrArg Subtype.val (H.symm.injective hinv)
  have d7e : InjOn phi N := by
    intro x hx y hy hxy
    have hh : H ⟨x, hx⟩ = H ⟨y, hy⟩ :=
      Subtype.ext ((hH ⟨x, hx⟩).trans (hxy.trans (hH ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective hh)
  have abDo (z) (hz : z ∈ K.space) : phi (g z) = z := by
    rw [hg ⟨z, hz⟩, ← hH, H.apply_symm_apply]
  have abDp : MapsTo (fun z => (g z : X)) A.space (frontier N) := by
    intro z hz
    exact (fq z (SimplicialComplex.zV hAK hz)).mpr hz
  have fwK (i : Fin n) : ∃ aAI : ℕ,
      Nat.card (A.abX (pick i)).vertices +
        Nat.card (Triangle
          (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) +
        2 * aAI = Nat.card (Edge
          (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) + 2 := by
    obtain ⟨_, _, hSF, _, _, HC, hHC⟩ := aqt i
    obtain ⟨aAI, number, sigma, hcount, _⟩ :=
      abCy e he.cover he.compatible
        K A hAK hA hpure k9 abz (fun z => (g z : X)) N hgi
        abDp ac6 (pick i) HC hHC hSF hFU hloops
    exact ⟨aAI, hcount⟩
  choose aAI hcount using fwK
  refine ⟨s, phi, K, A, g, n, pick, S, aAI, jw, d7e, aDI, abDo,
    hK, hAK, hA, abw, hgi,
    hpure, k9, abz, hn, hS, hunion, hdisjoint, ?_, hcount, ?_, ?_⟩
  · intro i
    obtain ⟨hc, hconn, hSF, xO, _, HC, hHC⟩ := aqt i
    exact ⟨hc, hconn, hSF, xO, HC, hHC⟩
  · intro i hi
    apply aaW i
    simpa only [hi, Nat.mul_zero, Nat.add_zero] using hcount i
  · intro gamma anv
    obtain ⟨i, cWA, ae5, heq, iXt, _⟩ :=
      abxJ e S hunion
        (fun i => (aqt i).2.2.2.1) gamma anv
    exact ⟨i, cWA, ae5, heq, iXt,
      abxK K A hK hAK abw hgi
        hpure k9 abz (pick i) (hS i) cWA iXt (aAI i) (hcount i)⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
theorem abf5
    {E X ι : Type*} [Qe E] [Qk ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X]
    (e : ι → Qc X V3)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (P : X → V3) (hP : ∀ i, EqOn (e i) P (e i).source)
    (K A : SimplicialComplex ℝ E) (hAK : A ≤ K) (hA : A.faces.Finite)
    (g : E → X) (N : Set X) (hgi : InjOn g K.space)
    (hgc : Qg g A.space) (cW : MapsTo g A.space (frontier N))
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qc X V3,
      (∀ k, (e k).symm.trans B ∈ jz V3) ∧
      MapsTo g (K.jZ p).space B.source ∧
      (K.jZ p).n9 (B ∘ g) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y))) :
    ∃ (number : E → ℕ) (sign : Finset E → ZMod 2), InjOn number A.vertices ∧
      ∀ t ∈ A.faces, t.card = 3 → ∀ u ∈ A.faces, u.card = 3 → t ≠ u →
        ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
          (sign t + aqM number t s) +
            (sign u + aqM number u s) = 1 := by
  let charts := {H : Qc X V3 |
    ∀ k, (e k).symm.trans H ∈ jz V3}
  let q : charts → Qc X V3 := Subtype.val
  have hq : ∀ H J, (q H).symm.trans (q J) ∈ jz V3 :=
    fun H J ↦ e1u e hcover lV H J H.property J.property
  let base : ι → charts := fun i ↦ ⟨e i, fun j ↦ lV j i⟩
  obtain ⟨label, agN⟩ := abf6 q hq base hcover
    (fun i j x ↦ abf7
      q hq (base i) (base j) P (hP i) (hP j) x)
  let pull (H : charts) : {z : A.space | g z ∈ (q H).source} → (q H).source :=
    fun z ↦ ⟨g z.val, z.property⟩
  have hpull (H : charts) : Ql (pull H) :=
    (hgc.domRestrict.comp continuous_subtype_val).subtype_mk _
  let labels (H : charts) := (label H).comap ⟨pull H, hpull H⟩
  obtain ⟨number, sigma, hcancel⟩ :=
    fvq e K A hAK hA g N hgi cW ac6
      hq labels (fun H J z hH hJ ↦ agN H J (g z) hH hJ)
  exact gUq A number sigma hcancel
end PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
theorem Stage.abaR
    {U E M : Type*} [Qe U] [Qk ℝ U]
    [Qe E] [Qk ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] [Qb M]
    (chart : Qc M V3)
    {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
    (st : Stage (fun _ : Unit ↦ chart) S f r C)
    {N : Set st.Carrier} (hN : IsClosed N)
    (K A : SimplicialComplex ℝ E) (hAK : A ≤ K) (hA : A.faces.Finite)
    (J : N ≃ₜ K.space) (F : st.Carrier → E) (g : E → N)
    (hJF : ∀ x : N, (J x : E) = F x)
    (hg : ∀ z : K.space, (g z : st.Carrier) = (J.symm z : st.Carrier))
    (hAs : A.space = F '' frontier N)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qc st.Carrier V3,
      MapsTo (fun z ↦ (g z : st.Carrier)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z ↦ B (g z)) ∧
      (∀ k, (st.charts k).symm.trans B ∈ jz V3) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y))) :
    ∃ (number : E → ℕ) (sign : Finset E → ZMod 2), InjOn number A.vertices ∧
      ∀ t ∈ A.faces, t.card = 3 → ∀ u ∈ A.faces, u.card = 3 → t ≠ u →
        ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
          (sign t + aqM number t s) +
            (sign u + aqM number u s) = 1 := by
  have hgi : InjOn (fun z ↦ (g z : st.Carrier)) K.space := by
    intro x hx y hy hxy
    have h : J.symm ⟨x, hx⟩ = J.symm ⟨y, hy⟩ :=
      Subtype.ext ((hg ⟨x, hx⟩).symm.trans (hxy.trans (hg ⟨y, hy⟩)))
    exact congrArg Subtype.val (J.symm.injective h)
  have hgc : Qg (fun z ↦ (g z : st.Carrier)) K.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun z : K.space ↦ (g z : st.Carrier))
    have heq : (fun z : K.space ↦ (g z : st.Carrier)) =
        (fun z : K.space ↦ (J.symm z : st.Carrier)) := funext hg
    rw [heq]
    exact continuous_subtype_val.comp J.symm.continuous
  have cW : MapsTo (fun z ↦ (g z : st.Carrier)) A.space (frontier N) := by
    intro z hz
    apply (PoincareMT.aY.bUK J F g hJF hg
      hN.frontier_subset ⟨z, SimplicialComplex.zV hAK hz⟩).mpr
    exact hAs ▸ hz
  apply PoincareMT.aY.dO.abf5
    st.charts st.cover st.compatible (chart ∘ st.projection) ?_
    K A hAK hA (fun z ↦ (g z : st.Carrier)) N hgi
    (hgc.mono (SimplicialComplex.zV hAK)) cW ?_
  · intro i x _
    exact congrFun (st.ci8 i) x
  · intro p hp
    obtain ⟨B, hB, hPL, lV, wD⟩ := ac6 p hp
    exact ⟨B, lV, hB, hPL, wD⟩
end Geometry.aaU
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Cyl" => (Q ×ˢ I : Set (V2 × ℝ))
private theorem q7d (a b : ℝ) (hb : b = a + 1) :
    ∃ h : Icc a b ≃ₜ I, h.f8 ∧
      ∀ t, (h t : ℝ) = 2 * (t.val - a) - 1 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    aa2 (show a < b by linarith)
  let f : ℝ →ᴬ[ℝ] ℝ := (2 : ℝ) • ContinuousAffineMap.id ℝ ℝ +
    ContinuousAffineMap.const ℝ ℝ (-2 * a - 1)
  have aeh (t : ℝ) : f t = 2 * (t - a) - 1 := by
    change 2 * t + (-2 * a - 1) = _
    ring
  have hf : fF f (Icc a b) :=
    ⟨K, hK, hKs, K.wY f⟩
  have himage : f '' Icc a b = I := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [aeh]
      constructor <;> linarith [ht.1, ht.2]
    · intro hy
      refine ⟨a + (y + 1) / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
      rw [aeh]
      ring
  have hi : InjOn f (Icc a b) := by
    intro t _ u _ h
    rw [aeh, aeh] at h
    linarith
  obtain ⟨h, hh, hv⟩ := hf.akI hi
  refine ⟨h.trans (Homeomorph.setCongr himage), hh.setCongr rfl himage, ?_⟩
  intro t
  exact (hv t).trans (aeh t)
variable {E : Type*} [Qe E] [Qk ℝ E] [FiniteDimensional ℝ E]
theorem q7e {A B : Set E}
    (a : Cyl ≃ₜ A) (b : Cyl ≃ₜ B) (ha : a.f8) (hb : b.f8)
    (hab : ∀ x : Cyl, (a x : E) ∈ B ↔ x.val.2 = 1)
    (hba : ∀ x : Cyl, (b x : E) ∈ A ↔ x.val.2 = -1) :
    ∃ (H : Cyl ≃ₜ (A ∪ B : Set E)) (q : Q ≃ₜ Q), H.f8 ∧ q.f8 ∧
      (∀ u : Q, (H ⟨(u, -1), u.property, le_rfl, by norm_num⟩ : E) =
        a ⟨(u, -1), u.property, le_rfl, by norm_num⟩) ∧
      (∀ u : Q, (H ⟨(u, 1), u.property, by norm_num, le_rfl⟩ : E) =
        b ⟨(q u, 1), (q u).property, by norm_num, le_rfl⟩) := by
  obtain ⟨q, hq, hqv⟩ := iS0 a b ha hb hab hba
  obtain ⟨l, hl, hlv⟩ := q7d (-1) 0 (by norm_num)
  obtain ⟨r, hr, hrv⟩ := q7d 0 1 (by norm_num)
  obtain ⟨K, hK, hKs⟩ := a2d (ι := Fin 2)
  have hid : (Homeomorph.refl Q).f8 :=
    ⟨id, ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ V2)⟩,
      fun _ ↦ rfl⟩
  let L := (Homeomorph.Set.prod Q (Icc (-1 : ℝ) 0)).trans
    (((Homeomorph.refl Q).prodCongr l).trans (Homeomorph.Set.prod Q I).symm)
  let R := (Homeomorph.Set.prod Q (Icc (0 : ℝ) 1)).trans
    ((q.prodCongr r).trans (Homeomorph.Set.prod Q I).symm)
  have hL : L.f8 := hid.prod hl
  have hR : R.f8 := hq.prod hr
  have hLv (x : Q ×ˢ Icc (-1 : ℝ) 0) : (L x).val = (x.val.1, 2 * x.val.2 + 1) := by
    refine Prod.ext ?_ ?_
    · rfl
    change (l ⟨x.val.2, x.property.2⟩ : ℝ) = _
    rw [hlv]
    ring
  have hRv (x : Q ×ˢ Icc (0 : ℝ) 1) :
      (R x).val = ((q ⟨x.val.1, x.property.1⟩ : V2), 2 * x.val.2 - 1) := by
    refine Prod.ext ?_ ?_
    · rfl
    change (r ⟨x.val.2, x.property.2⟩ : ℝ) = _
    simpa only [sub_zero] using hrv ⟨x.val.2, x.property.2⟩
  have adq (x : Q ×ˢ Icc (-1 : ℝ) 0) :
      x.val ∈ Q ×ˢ Icc (0 : ℝ) 1 ↔ (a (L x) : E) ∈ B := by
    rw [hab, hLv]
    change (x.val.1 ∈ Q ∧ 0 ≤ x.val.2 ∧ x.val.2 ≤ 1) ↔ 2 * x.val.2 + 1 = 1
    constructor
    · intro h
      linarith [h.2.1, x.property.2.2]
    · intro h
      exact ⟨x.property.1, by linarith, by linarith⟩
  have hagree (x : V2 × ℝ) (hxl : x ∈ Q ×ˢ Icc (-1 : ℝ) 0)
      (hxr : x ∈ Q ×ˢ Icc (0 : ℝ) 1) :
      (a (L ⟨x, hxl⟩) : E) = b (R ⟨x, hxr⟩) := by
    have hx : x.2 = 0 := le_antisymm hxl.2.2 hxr.2.1
    have hle : L ⟨x, hxl⟩ = ⟨(x.1, 1), hxl.1, by norm_num, le_rfl⟩ := by
      apply Subtype.ext
      exact (hLv _).trans (Prod.ext rfl (by dsimp; linarith))
    have hre : R ⟨x, hxr⟩ =
        ⟨(q ⟨x.1, hxl.1⟩, -1), (q _).property, le_rfl, by norm_num⟩ := by
      apply Subtype.ext
      exact (hRv _).trans (Prod.ext rfl (by dsimp; linarith))
    rw [hle, hre]
    exact (hqv ⟨x.1, hxl.1⟩).symm
  obtain ⟨G, hG, hGl, hGr⟩ := Homeomorph.a8h (L.trans a) (R.trans b)
    (hL.trans ha) (hR.trans hb) adq hagree
  have hunion : (Q ×ˢ Icc (-1 : ℝ) 0) ∪ (Q ×ˢ Icc (0 : ℝ) 1) = Cyl := by
    ext x
    simp only [mem_union, mem_prod, mem_Icc]
    constructor
    · rintro (h | h) <;> exact ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
    · rintro ⟨hx, nW, apz⟩
      rcases le_total x.2 0 with h | h
      · exact Or.inl ⟨hx, nW, h⟩
      · exact Or.inr ⟨hx, h, apz⟩
  let H := (Homeomorph.setCongr hunion.symm).trans G
  refine ⟨H, q, hG.setCongr hunion rfl, hq, ?_, ?_⟩
  · intro u
    have h := hGl ⟨(u, -1), u.property, le_rfl, by norm_num⟩
    change (H ⟨(u, -1), u.property, le_rfl, by norm_num⟩ : E) =
      a (L ⟨(u, -1), u.property, le_rfl, by norm_num⟩) at h
    refine h.trans (congrArg (fun x : Cyl ↦ (a x : E)) (Subtype.ext ?_))
    rw [hLv]
    norm_num
  · intro u
    have h := hGr ⟨(u, 1), u.property, by norm_num, le_rfl⟩
    change (H ⟨(u, 1), u.property, by norm_num, le_rfl⟩ : E) =
      b (R ⟨(u, 1), u.property, by norm_num, le_rfl⟩) at h
    refine h.trans (congrArg (fun x : Cyl ↦ (b x : E)) (Subtype.ext ?_))
    rw [hRv]
    norm_num
end PoincareMT.aY.dO.Annuli
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "Cyl" => (Q ×ˢ J : Set (V2 × ℝ))
theorem kjn (q : Q ≃ₜ Q) (hq : q.f8)
    (a b : ℝ) (hab : a < b) :
    ∃ H : Cyl ≃ₜ (Q ×ˢ Icc a b : Set (V2 × ℝ)), H.f8 ∧
      ∀ x : Cyl, (H x).val =
        ((q ⟨x.val.1, x.property.1⟩ : V2), a + (b - a) * (x.val.2 + 1) / 2) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    aa2 (show (-1 : ℝ) < 1 by norm_num)
  let f : ℝ →ᴬ[ℝ] ℝ := ((b - a) / 2) • ContinuousAffineMap.id ℝ ℝ +
    ContinuousAffineMap.const ℝ ℝ (a + (b - a) / 2)
  have aeh (t : ℝ) : f t = a + (b - a) * (t + 1) / 2 := by
    change (b - a) / 2 * t + (a + (b - a) / 2) = _
    ring
  have hf : fF f J :=
    ⟨K, hK, hKs, K.wY f⟩
  have himage : f '' J = Icc a b := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [aeh]
      constructor <;> nlinarith [ht.1, ht.2]
    · intro hy
      refine ⟨2 * (y - a) / (b - a) - 1, ?_, ?_⟩
      · constructor
        · have := div_nonneg (by linarith [hy.1] : 0 ≤ 2 * (y - a))
            (sub_pos.mpr hab).le
          linarith
        · have := (div_le_iff₀ (sub_pos.mpr hab)).mpr
            (show 2 * (y - a) ≤ 2 * (b - a) by linarith [hy.2])
          linarith
      · rw [aeh]
        field_simp [ne_of_gt (sub_pos.mpr hab)]
        ring
  have hinj : InjOn f J := by
    intro t _ u _ heq
    rw [aeh, aeh] at heq
    nlinarith [sub_pos.mpr hab]
  obtain ⟨r, hr, hrv⟩ := hf.akI hinj
  let r' := r.trans (Homeomorph.setCongr himage)
  have hr' : r'.f8 := hr.setCongr rfl himage
  let H := (Homeomorph.Set.prod Q J).trans
    ((q.prodCongr r').trans (Homeomorph.Set.prod Q (Icc a b)).symm)
  refine ⟨H, hq.prod hr', ?_⟩
  intro x
  refine Prod.ext rfl ?_
  exact (hrv ⟨x.val.2, x.property.2⟩).trans (aeh x.val.2)
theorem q5B : (Homeomorph.refl Q).f8 := by
  obtain ⟨K, hK, hKs⟩ := a2d (ι := Fin 2)
  exact ⟨id, ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ V2)⟩,
    fun _ ↦ rfl⟩
end PoincareMT.aY.dO.Annuli
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
structure anD
    {E X ι : Type*} [Qe E] [Qk ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {S : Set E}
    {e : ι → Qc X V3} {f : E → X} {R : Set X}
    (old : asJ f S) (i : old.Index) where
  sample : Finset (f '' old.pieces i)
  graph : X → (sample → ℝ × V3)
  core : Set X
  complex : SimplicialComplex ℝ (sample → ℝ × V3)
  axis : SimplicialComplex ℝ (sample → ℝ × V3)
  dY7 : SimplicialComplex ℝ (sample → ℝ × V3)
  source : SimplicialComplex ℝ E
  homeomorph : core ≃ₜ complex.space
  inverse : (sample → ℝ × V3) → core
  charts : f '' old.pieces i → Qc X V3
  b6I : Qj core
  bEi : f '' old.pieces i ⊆ interior core
  b7Y : Ql graph
  bgq : ∀ x ∈ core, ∀ y : X, graph x = graph y → x = y
  aJU : complex.faces.Finite
  aKw : axis ≤ complex
  f9j : ∀ t ∈ complex.faces, (∀ v ∈ t, v ∈ axis.vertices) → t ∈ axis.faces
  mUA : complex.space = graph '' core
  cw2 : axis.space = (graph ∘ f) '' old.pieces i
  bnB : ∀ x : core, (homeomorph x : sample → ℝ × V3) = graph x
  aU4 : ∀ z : complex.space, (inverse z : X) = (homeomorph.symm z : X)
  bbs : e5 e (fun z ↦ (inverse z : X)) complex.space
  f9k : fF (graph ∘ f) (old.pieces i)
  eDm : ∀ y, (y : X) ∈ (charts y).source
  eDn : ∀ y k, (e k).symm.trans (charts y) ∈ jz V3
  dJb : ∀ y z, z ∈ (charts y).source →
    (z ∈ f '' old.pieces i ↔ z ∈ R ∧ charts y z 0 = 0 ∧ charts y z 1 = 0)
  iTe : ∀ z : f '' old.pieces i, ∃ (x y : E) (D : arZ e f S R x y),
    f x = z ∧ (charts z : X → V3) = D.chart ∧ (charts z).source ⊆ D.chart.source
  dJc : ∀ p ∈ axis.vertices, ∃ y : f '' old.pieces i,
    MapsTo (fun z ↦ (inverse z : X)) (complex.jZ p).space (charts y).source ∧
    (complex.jZ p).n9 (fun z ↦ charts y (inverse z))
  q54 : dY7 ≤ complex
  q55 : ∀ t ∈ complex.faces, (∀ v ∈ t, v ∈ dY7.vertices) →
    t ∈ dY7.faces
  a9B : source.faces.Finite
  ayU : source.space = S ∩ f ⁻¹' core
  dY8 : fF (graph ∘ f) source.space
  e2Z : dY7.space = (graph ∘ f) '' source.space
variable {E X ι : Type*} [Qe E] [Qk ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {S : Set E}
  {e : ι → Qc X V3} {f : E → X} {R : Set X}
  {old : asJ f S} {i : old.Index}
theorem asJ.kjx [T2Space X]
    (Q : SimplicialComplex ℝ E) (hQ : Q.faces.Finite) (hQS : Q.space = S)
    (old : asJ f S) (hf : e5 e f S)
    (he : j3 e R)
    (mD : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y →
      Nonempty (arZ e f S R x y))
    (i : old.Index) {W : Set X} (hW : IsOpen W) (hAW : f '' old.pieces i ⊆ W) :
    ∃ D : anD (e := e) (R := R) old i, D.core ⊆ W ∧
      ∀ y, (D.charts y).source ⊆ W := by
  subst S
  obtain ⟨s, F, C, K, A, H, g, B, hC, hAC, hCW, hFc, hsep, hK, hAK, kL,
    hKs, hAs, hH, hg, abw, hF, hB, ab8, z8, N, T, hNK, cLI,
    hT, hTs, aw1, hNs⟩ :=
    asJ.mUB
      Q hQ old hf he mD i hW hAW
  exact ⟨{
    sample := s, graph := F, core := C, complex := K, axis := A, dY7 := N,
    source := T, homeomorph := H, inverse := g, charts := B,
    b6I := hC, bEi := hAC, b7Y := hFc,
    bgq := hsep, aJU := hK, aKw := hAK, f9j := kL,
    mUA := hKs, cw2 := hAs, bnB := hH,
    aU4 := hg, bbs := abw, f9k := hF,
    eDm := fun y ↦ (hB y).1, eDn := fun y ↦ (hB y).2.2.1,
    dJb := fun y ↦ (hB y).2.2.2, iTe := z8, dJc := ab8,
    q54 := hNK, q55 := cLI, a9B := hT,
    ayU := hTs, dY8 := aw1, e2Z := hNs }, hCW,
    fun y ↦ (hB y).2.1⟩
theorem anD.aTX (D : anD (e := e) (R := R) old i)
    (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) : D.graph (D.inverse z) = z := by
  rw [← D.bnB]
  have heq : D.inverse z = D.homeomorph.symm ⟨z, hz⟩ := Subtype.ext (D.aU4 ⟨z, hz⟩)
  rw [heq, D.homeomorph.apply_symm_apply]
theorem anD.q5W (D : anD (e := e) (R := R) old i)
    (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) :
    z ∈ D.dY7.space ↔ (D.inverse z : X) ∈ f '' S := by
  rw [D.e2Z]
  constructor
  · rintro ⟨x, hx, hfx⟩
    have hx' := D.ayU.subset hx
    refine ⟨x, hx'.1, ?_⟩
    exact D.bgq (f x) hx'.2 (D.inverse z)
      (hfx.trans (D.aTX z hz).symm)
  · rintro ⟨x, hx, hfx⟩
    refine ⟨x, D.ayU.symm.subset ⟨hx, ?_⟩, ?_⟩
    · change f x ∈ D.core
      rw [hfx]
      exact (D.inverse z).property
    · change D.graph (f x) = z
      rw [hfx, D.aTX z hz]
omit [Qk ℝ E] [FiniteDimensional ℝ E] in
theorem arZ.q5X
    {x y : E} (C : arZ e f S R x y)
    (z : X) (hz : z ∈ C.chart.source) :
    z ∈ f '' S ↔ z ∈ R ∧ (C.chart z 0 = 0 ∨ C.chart z 1 = 0) := by
  have h : z ∈ f '' S ↔ z ∈ f '' C.left ∪ f '' C.right := by
    constructor
    · rintro ⟨a, ha, haz⟩
      have ha' := C.aS1.subset ⟨ha, by change f a ∈ C.chart.source; rwa [haz]⟩
      exact ha'.elim (fun hL => Or.inl ⟨a, hL, haz⟩) (fun hR => Or.inr ⟨a, hR, haz⟩)
    · rintro (⟨a, ha, haz⟩ | ⟨a, ha, haz⟩)
      · exact ⟨a, C.b7Z ha, haz⟩
      · exact ⟨a, C.b70 ha, haz⟩
  rw [h, mem_union, C.blR z hz, C.blS z hz]
  tauto
end PoincareMT.aY.dO.Annuli
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem abjp
    {E : Type*} [Qe E] [Qk ℝ E]
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (B : Fin (n + 2) → Set E) (J : Fin (n + 1) → Set E)
    (G : ∀ e, oN ≃ₜ J e)
    (map : ∀ i, ↥(oN ×ˢ Icc (t i.castSucc) (t i.succ)) ≃ₜ B i)
    (hmap : ∀ i, (map i).f8)
    (j4 : ∀ (e : Fin (n + 1)) (x : oN),
      (map e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = G e x)
    (jG : ∀ (e : Fin (n + 1)) (x : oN),
      (map e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) = G e x) :
    ∃ τ : P2 × ℝ → E,
      fF τ (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) ∧
      (∀ i (x : ↥(oN ×ˢ Icc (t i.castSucc) (t i.succ))), τ x = map i x) ∧
      τ '' (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) = ⋃ i, B i := by
  classical
  let S := fun i : Fin (n + 2) ↦ oN ×ˢ Icc (t i.castSucc) (t i.succ)
  have hagree (i j : Fin (n + 2)) (x : P2 × ℝ) (hi : x ∈ S i) (hj : x ∈ S j) :
      (map i ⟨x, hi⟩ : E) = map j ⟨x, hj⟩ := by
    suffices aj4 : ∀ i j : Fin (n + 2), i < j → ∀ x : P2 × ℝ,
        ∀ hi : x ∈ S i, ∀ hj : x ∈ S j, (map i ⟨x, hi⟩ : E) = map j ⟨x, hj⟩ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact aj4 i j hij x hi hj
      · rfl
      · exact (aj4 j i hji x hj hi).symm
    intro i j hij x hi hj
    have hnext : i.val + 1 = j.val := by
      by_contra hne
      have hlt : t i.succ < t j.castSucc := ht (by change i.val + 1 < j.val; omega)
      exact (not_lt_of_ge (hi.2.2.trans' hj.2.1)) hlt
    obtain ⟨e, hei, hej⟩ : ∃ e : Fin (n + 1), e.castSucc = i ∧ e.succ = j := by
      exact ⟨⟨i.val, by have hj := j.isLt; omega⟩, Fin.ext rfl, Fin.ext hnext⟩
    subst i
    subst j
    have htime : e.castSucc.succ = e.succ.castSucc := Fin.ext rfl
    have hx : x.2 = t e.castSucc.succ := le_antisymm hi.2.2 (htime ▸ hj.2.1)
    let y : oN := ⟨x.1, hi.1⟩
    have hleft : (⟨x, hi⟩ : S e.castSucc) =
        ⟨(y, t e.castSucc.succ), y.property, (ht Fin.castSucc_lt_succ).le, le_rfl⟩ :=
      Subtype.ext (Prod.ext rfl hx)
    have hright : (⟨x, hj⟩ : S e.succ) =
        ⟨(y, t e.succ.castSucc), y.property, le_rfl, (ht Fin.castSucc_lt_succ).le⟩ :=
      Subtype.ext (Prod.ext rfl (hx.trans (congrArg t htime)))
    rw [hleft, hright, j4, jG]
  let τ : P2 × ℝ → E := fun x ↦ if hx : x ∈ ⋃ i, S i then
    map (mem_iUnion.mp hx).choose ⟨x, (mem_iUnion.mp hx).choose_spec⟩ else 0
  have hval (i : Fin (n + 2)) (x : S i) : τ x = map i x := by
    have hx : (x : P2 × ℝ) ∈ ⋃ i, S i := mem_iUnion.mpr ⟨i, x.property⟩
    dsimp only [τ]
    rw [dif_pos hx]
    exact hagree _ i x _ x.property
  have hPL (i : Fin (n + 2)) : fF τ (S i) := by
    obtain ⟨g, hg, ag6⟩ := hmap i
    exact hg.congr (fun x hx ↦ (ag6 ⟨x, hx⟩).symm.trans (hval i ⟨x, hx⟩).symm)
  have hsource : (⋃ i, S i) = oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hi.1, (ht.monotone (Fin.zero_le _)).trans hi.2.1,
        hi.2.2.trans (ht.monotone (Fin.le_last _))⟩
    · intro hx
      obtain ⟨i, hi⟩ := ht.monotone.bpv hx.2
      exact mem_iUnion.mpr ⟨i, hx.1, hi⟩
  refine ⟨τ, hsource ▸ fF.iUnion hPL, hval, ?_⟩
  rw [← hsource]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [hval i ⟨x, hi⟩]
    exact mem_iUnion.mpr ⟨i, (map i ⟨x, hi⟩).property⟩
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    let x := (map i).symm ⟨y, hi⟩
    exact ⟨x, mem_iUnion.mpr ⟨i, x.property⟩,
      (hval i x).trans (congrArg Subtype.val ((map i).apply_symm_apply ⟨y, hi⟩))⟩
theorem q9r
    {E : Type*} [Qe E] [Qk ℝ E]
    {n : ℕ} (t : Fin (n + 4) → ℝ) (ht : StrictMono t)
    (B : Fin (n + 3) → Set E) (J : Fin (n + 2) → Set E)
    (G : ∀ e, oN ≃ₜ J e)
    (map : ∀ i, ↥(oN ×ˢ Icc (t i.castSucc) (t i.succ)) ≃ₜ B i)
    (hmap : ∀ i, (map i).f8)
    (kS : ∀ e : Fin (n + 2), B e.castSucc ∩ B e.succ = J e)
    (j4 : ∀ (e : Fin (n + 2)) (x : oN),
      (map e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = G e x)
    (jG : ∀ (e : Fin (n + 2)) (x : oN),
      (map e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) = G e x)
    (bJ5 : Set E) (cda : oN ≃ₜ bJ5)
    (closing : oN ≃ₜ oN)
    (lZ : B 0 ∩ B (Fin.last (n + 2)) = bJ5)
    (fO : ∀ x : oN,
      (map 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by change (0 : ℕ) < 1; omega)).le⟩ : E) =
          cda (closing x))
    (hlast : ∀ x : oN,
      (map (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = cda x)
    (acH : ∀ i j : Fin (n + 3), i.val + 1 < j.val →
      ¬ (i = 0 ∧ j = Fin.last (n + 2)) → Disjoint (B i) (B j)) :
    ∃ τ : P2 × ℝ → E,
      fF τ (oN ×ˢ Icc (t 0) (t (Fin.last (n + 3)))) ∧
      (∀ i (x : ↥(oN ×ˢ Icc (t i.castSucc) (t i.succ))), τ x = map i x) ∧
      τ '' (oN ×ˢ Icc (t 0) (t (Fin.last (n + 3)))) = ⋃ i, B i ∧
      ∀ x y : ↥(oN ×ˢ Icc (t 0) (t (Fin.last (n + 3)))),
        τ x = τ y ↔ x = y ∨
          ((x : P2 × ℝ).2 = t 0 ∧ (y : P2 × ℝ).2 = t (Fin.last (n + 3)) ∧
            (closing ⟨(x : P2 × ℝ).1, x.property.1⟩ : P2) = (y : P2 × ℝ).1) ∨
          ((y : P2 × ℝ).2 = t 0 ∧ (x : P2 × ℝ).2 = t (Fin.last (n + 3)) ∧
            (closing ⟨(y : P2 × ℝ).1, y.property.1⟩ : P2) = (x : P2 × ℝ).1) := by
  obtain ⟨τ, hτ, hval, himage⟩ := abjp t ht B J G map hmap j4 jG
  let S := fun i : Fin (n + 3) ↦ oN ×ˢ Icc (t i.castSucc) (t i.succ)
  have aj4 (i j : Fin (n + 3)) (hij : i < j) (x : S i) (y : S j)
      (hxy : (map i x : E) = map j y) :
      (x : P2 × ℝ) = y ∨
        ((x : P2 × ℝ).2 = t 0 ∧ (y : P2 × ℝ).2 = t (Fin.last (n + 3)) ∧
          (closing ⟨(x : P2 × ℝ).1, x.property.1⟩ : P2) = (y : P2 × ℝ).1) := by
    by_cases hnext : i.val + 1 = j.val
    · obtain ⟨e, hei, hej⟩ : ∃ e : Fin (n + 2), e.castSucc = i ∧ e.succ = j := by
        exact ⟨⟨i.val, by have hj := j.isLt; omega⟩, Fin.ext rfl, Fin.ext hnext⟩
      subst i
      subst j
      have htime : e.castSucc.succ = e.succ.castSucc := Fin.ext rfl
      have h := (q9s
        ⟨t e.castSucc.succ, (ht Fin.castSucc_lt_succ).le, le_rfl⟩
        ⟨t e.succ.castSucc, le_rfl, (ht Fin.castSucc_lt_succ).le⟩
        (map e.castSucc) (map e.succ) (G e) (Homeomorph.refl _)
        (kS e) (j4 e) (jG e) x y).mp hxy
      exact Or.inl (Prod.ext h.2.2 (h.1.trans ((congrArg t htime).trans h.2.1.symm)))
    · by_cases cfU : i = 0 ∧ j = Fin.last (n + 2)
      · obtain ⟨rfl, rfl⟩ := cfU
        exact Or.inr ((q9s
          ⟨t 0, le_rfl, (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by change (0 : ℕ) < 1; omega)).le⟩
          ⟨t (Fin.last (n + 3)), (ht Fin.castSucc_lt_succ).le, le_rfl⟩
          (map 0) (map (Fin.last (n + 2))) cda closing lZ fO hlast x y).mp hxy)
      · have o8 : i.val + 1 < j.val := by omega
        exact (disjoint_left.mp (acH i j o8 cfU) (map i x).property
          (hxy.symm ▸ (map j y).property)).elim
  have mSW (x : oN) : τ (x, t 0) = cda (closing x) :=
    (hval 0 ⟨(x, t 0), x.property, le_rfl,
      (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by change (0 : ℕ) < 1; omega)).le⟩).trans (fO x)
  have mSX (x : oN) : τ (x, t (Fin.last (n + 3))) = cda x :=
    (hval (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
      (ht Fin.castSucc_lt_succ).le, le_rfl⟩).trans (hlast x)
  have bzc (x y : ↥(oN ×ˢ Icc (t 0) (t (Fin.last (n + 3)))))
      (hx : (x : P2 × ℝ).2 = t 0) (hy : (y : P2 × ℝ).2 = t (Fin.last (n + 3)))
      (jU : (closing ⟨(x : P2 × ℝ).1, x.property.1⟩ : P2) = (y : P2 × ℝ).1) :
      τ x = τ y := by
    have hleft := mSW ⟨(x : P2 × ℝ).1, x.property.1⟩
    have hright := mSX ⟨(y : P2 × ℝ).1, y.property.1⟩
    have eDb : (x : P2 × ℝ) = ((x : P2 × ℝ).1, t 0) := Prod.ext rfl hx
    have eDc : (y : P2 × ℝ) = ((y : P2 × ℝ).1, t (Fin.last (n + 3))) := Prod.ext rfl hy
    rw [← eDb] at hleft
    rw [← eDc] at hright
    exact hleft.trans ((congrArg (fun z : oN ↦ (cda z : E))
      (Subtype.ext jU)).trans hright.symm)
  refine ⟨τ, hτ, hval, himage, ?_⟩
  intro x y
  constructor
  · intro hxy
    obtain ⟨i, hi⟩ := ht.monotone.bpv x.property.2
    obtain ⟨j, hj⟩ := ht.monotone.bpv y.property.2
    let xi : S i := ⟨x, x.property.1, hi⟩
    let yj : S j := ⟨y, y.property.1, hj⟩
    have heq : (map i xi : E) = map j yj :=
      (hval i xi).symm.trans (hxy.trans (hval j yj))
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases aj4 i j hij xi yj heq with aap | cfU
      · exact Or.inl (Subtype.ext aap)
      · exact Or.inr (Or.inl cfU)
    · have aap : xi = yj := (map i).injective (Subtype.ext heq)
      exact Or.inl (Subtype.ext (congrArg (fun z : S i ↦ (z : P2 × ℝ)) aap))
    · rcases aj4 j i hji yj xi heq.symm with aap | cfU
      · exact Or.inl (Subtype.ext aap.symm)
      · exact Or.inr (Or.inr cfU)
  · rintro (rfl | ⟨hx, hy, jU⟩ | ⟨hy, hx, jU⟩)
    · rfl
    · exact bzc x y hx hy jU
    · exact (bzc y x hy hx jU).symm
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
theorem aa8U
    {E X ι : Type*} [Qe E] [Qk ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    {e : ι → Qc X V3} {N : Set X} {j : V2 → X}
    (lV : ∀ i k, (e i).symm.trans (e k) ∈ jz V3)
    (hj : e5 e j D) (hjB : MapsTo j D (frontier N))
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (HB : L.space ≃ₜ frontier N) (c : E × ℝ → X)
    (hc : e5 e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    (hbase : ∀ x : L.space, c ((x : E), 0) = HB x) :
    ∃ q : V2 → E, fF q D ∧
      ∀ x : D, q x = (HB.symm ⟨j x, hjB x.property⟩ : E) := by
  classical
  let q : V2 → E := fun x =>
    if hx : x ∈ D then HB.symm ⟨j x, hjB hx⟩ else 0
  have abR (x : D) : q x = (HB.symm ⟨j x, hjB x.property⟩ : E) := by
    simp only [q, dif_pos x.property]
  have aVd : Qg q D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (HB.symm.continuous.comp
      (hj.continuousOn.domRestrict.subtype_mk (fun x => hjB x.property)))
    convert h using 1
    funext x
    exact abR x
  have aMB : MapsTo q D L.space := by
    intro x hx
    rw [abR ⟨x, hx⟩]
    exact (HB.symm ⟨j x, hjB hx⟩).property
  have e2E : e5 e (fun z => c (z, 0)) L.space :=
    e5.ehO L hL hc (by norm_num)
  have f9a : InjOn (fun z => c (z, 0)) L.space := by
    intro x hx y hy hxy
    have aqI := congrArg Subtype.val (hi.injective
      (a₁ := ⟨(x, 0), ⟨hx, by norm_num⟩⟩)
      (a₂ := ⟨(y, 0), ⟨hy, by norm_num⟩⟩) hxy)
    exact congrArg Prod.fst aqI
  have cpG : e5 e ((fun z => c (z, 0)) ∘ q) D :=
    hj.congr (by
      intro x hx
      change j x = c (q x, 0)
      rw [abR ⟨x, hx⟩, hbase, HB.apply_symm_apply])
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKD, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 2)
  have h := e2E.a4T lV f9a K hK
    (aVd.mono hKD.subset) (fun _ hx => aMB (hKD.subset hx))
    (hKD.symm ▸ cpG)
  exact ⟨q, hKD ▸ h, abR⟩
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
private theorem q3C (x : P2) :
    x ∈ alP 0 ↔ x.1 = 0 ∧ x.2 ∈ Icc (-1 : ℝ) 1 := by
  constructor
  · rintro (hx | hx)
    all_goals
      obtain ⟨a, b, ha, hb, hab, hval⟩ := hx
      have hfst := congrArg Prod.fst hval
      have hsnd := congrArg Prod.snd hval
      norm_num [aoj] at hfst hsnd
      exact ⟨hfst.symm, by constructor <;> linarith⟩
  · rintro ⟨hx, hy⟩
    have hd : x ∈ oN := by
      rw [bQK, hx]
      simpa using abs_le.mpr hy
    exact (bBn x hd 0).mpr hx
private noncomputable def fvp (n : ℕ) : P2 →L[ℝ] P2 × ℝ :=
  ((0 : P2 →L[ℝ] ℝ).prod ((8 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    ((((n : ℝ) + 3) / 4) • ContinuousLinearMap.fst ℝ ℝ ℝ)
private theorem kiL (n : ℕ) (x : P2) :
    fvp n x = ((0, 8 * x.2), ((n : ℝ) + 3) / 4 * x.1) := rfl
private theorem iSi (n : ℕ) {x : P2}
    (hx : x ∈ rectangle (4 : ℝ) (1 / 8)) :
    fvp n x ∈ alP 0 ×ˢ Icc (0 : ℝ) (n + 3) := by
  have hn : 0 < (n : ℝ) + 3 := by positivity
  rw [kiL]
  refine ⟨(q3C _).mpr ⟨rfl, ?_⟩, ?_⟩
  · constructor <;> linarith [hx.2.1, hx.2.2]
  · constructor <;> nlinarith [hx.1.1, hx.1.2]
private theorem aa8q (n : ℕ) :
    fvp n '' rectangle (4 : ℝ) (1 / 8) =
      alP 0 ×ˢ Icc (0 : ℝ) (n + 3) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact iSi n hx
  · rintro ⟨⟨x, y⟩, t⟩ ⟨hxy, ht⟩
    obtain ⟨rfl, hy⟩ := (q3C _).mp hxy
    have hn : 0 < (n : ℝ) + 3 := by positivity
    refine ⟨(4 * t / ((n : ℝ) + 3), y / 8), ⟨?_, ?_⟩, ?_⟩
    · constructor
      · exact div_nonneg (mul_nonneg (by norm_num) ht.1) hn.le
      · apply (div_le_iff₀ hn).mpr
        nlinarith [ht.2]
    · constructor <;> linarith [hy.1, hy.2]
    · rw [kiL]
      dsimp
      congr 1
      · congr 1
        ring
      · field_simp
private theorem aa8r (n : ℕ) :
    fF (fvp n) (rectangle (4 : ℝ) (1 / 8)) := by
  have afm := (aa2 (show (0 : ℝ) < 4 by norm_num)).prod
    (aa2 (show -(1 / 8 : ℝ) < 1 / 8 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := afm
  exact ⟨K, hK, hKs, K.wY
    (fvp n).toContinuousAffineMap⟩
theorem q3x
    {E : Type*} [Qe E] [Qk ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (sigma : P2 × ℝ → E)
    (hPL : fF sigma (alP 0 ×ˢ Icc (0 : ℝ) (n + 3)))
    (abD : ∀ x y : ↥(alP 0 ×ˢ Icc (0 : ℝ) (n + 3)),
      sigma x = sigma y ↔ x = y ∨
        ((x : P2 × ℝ).2 = 0 ∧ (y : P2 × ℝ).2 = n + 3 ∧
          (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
        ((y : P2 × ℝ).2 = 0 ∧ (x : P2 × ℝ).2 = n + 3 ∧
          (y : P2 × ℝ).1 = (x : P2 × ℝ).1))
    (Z : Set E)
    (mJ : ∀ x ∈ alP 0 ×ˢ Icc (0 : ℝ) (n + 3),
      sigma x ∈ Z ↔ x.1 = (0, 0)) :
    ∃ c : m9 1 (1 / 8) ≃ₜ
        (sigma '' (alP 0 ×ˢ Icc (0 : ℝ) (n + 3))),
      c.f8 ∧ c.symm.f8 ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 4) (u : Icc (-(1 / 8 : ℝ)) (1 / 8)),
        (c ⟨aen 1 (by norm_num) ((s : AddCircle (4 * (1 : ℝ))), u),
          _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ : E) =
          sigma ((0, 8 * (u : ℝ)), ((n : ℝ) + 3) / 4 * s)) ∧
      ∀ p : m9 1 (1 / 8), (c p : E) ∈ Z ↔ depth 1 p = 0 := by
  let φ : P2 → E := sigma ∘ fvp n
  have hφ : fF φ (rectangle (4 : ℝ) (1 / 8)) :=
    hPL.comp (aa8r n) (fun _ ↦ iSi n)
  let : Fact (0 < 4 * (1 : ℝ)) := ⟨by norm_num⟩
  have hn : 0 < (n : ℝ) + 3 := by positivity
  have iNh : ∀ x ∈ rectangle (4 : ℝ) (1 / 8),
      ∀ y ∈ rectangle (4 : ℝ) (1 / 8),
      φ x = φ y ↔ x.2 = y.2 ∧
        (x.1 : AddCircle (4 * (1 : ℝ))) = (y.1 : AddCircle (4 * (1 : ℝ))) := by
    intro x hx y hy
    rw [AddCircle.coR
      (show x.1 ∈ Icc 0 (4 * (1 : ℝ)) by simpa only [mul_one] using hx.1)
      (show y.1 ∈ Icc 0 (4 * (1 : ℝ)) by simpa only [mul_one] using hy.1)]
    have hh := abD ⟨_, iSi n hx⟩
      ⟨_, iSi n hy⟩
    change φ x = φ y ↔ _ at hh
    rw [hh]
    simp only [Subtype.ext_iff, kiL, Prod.mk.injEq] at *
    constructor
    · rintro (⟨⟨_, hu⟩, hs⟩ | ⟨hs, ht, _, hu⟩ | ⟨ht, hs, _, hu⟩)
      · exact ⟨by linarith, Or.inl (by nlinarith)⟩
      · exact ⟨by linarith, Or.inr (Or.inl ⟨by nlinarith, by nlinarith⟩)⟩
      · exact ⟨by linarith, Or.inr (Or.inr ⟨by nlinarith, by nlinarith⟩)⟩
    · rintro ⟨hu, hs | ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
      · exact Or.inl ⟨⟨trivial, congrArg (8 * ·) hu⟩,
          congrArg (((n : ℝ) + 3) / 4 * ·) hs⟩
      · right; left
        simp [hs, ht, hu]
      · right; right
        simp [hs, ht, hu]
  obtain ⟨c, hc, hci, p8, ahb⟩ :=
    _root_.dO.df9
      (L := 1) (d := 1 / 8) (by norm_num) (by norm_num) φ
      (by simpa only [mul_one] using hφ) (by simpa only [mul_one] using iNh)
  have himage : φ '' rectangle (4 : ℝ) (1 / 8) =
      sigma '' (alP 0 ×ˢ Icc (0 : ℝ) (n + 3)) := by
    rw [show φ = sigma ∘ fvp n from rfl, image_comp,
      aa8q]
  let c' := c.trans (Homeomorph.setCongr (by simpa only [mul_one] using himage))
  have hc' : c'.f8 := by
    obtain ⟨f, hf, hval⟩ := hc
    exact ⟨f, hf, hval⟩
  refine ⟨c', hc', hc'.symm, ?_, ?_⟩
  · intro s hs u
    exact p8 s (by simpa only [mul_one] using hs) u
  · intro p
    obtain ⟨s, hs, hp⟩ := a4R
      (show (0 : ℝ) < 1 / 8 by norm_num) (show 4 * (1 / 8 : ℝ) < 1 by norm_num) p
    have hu := arO.mp p.property
    change (c p : E) ∈ Z ↔ _
    rw [ahb p s hs hp]
    change sigma (fvp n (s, depth 1 p)) ∈ Z ↔ _
    rw [mJ _ (iSi n
      ⟨by simpa only [mul_one] using hs, hu⟩)]
    simp [kiL]
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry Geometry.SimplicialComplex AbstractSimplicialComplex
namespace PoincareMT.aY.dO
variable {E : Type*} [Qe E] [Qk ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
theorem aa8l
    (A : SimplicialComplex ℝ E) [Fintype A.faces]
    (number : E → ℕ) (sign : Finset E → ZMod 2) (aBt : InjOn number A.vertices)
    (hcancel : ∀ t ∈ A.faces, t.card = 3 → ∀ u ∈ A.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1)
    (v : E) (p : Bool → E) (hvp : ∀ j, v ≠ p j) (hpne : p false ≠ p true)
    (u6 : ∀ j, {v, p j} ∈ A.faces)
    (arc : Bool → Set E) (hclosed : ∀ b, IsClosed (arc b))
    (hconnected : ∀ b, IsPreconnected (arc b))
    (hcover : arc false ∪ arc true = (A.aaB.link v).space)
    (hinter : arc false ∩ arc true =
      {({v, p false} : Finset E).centroid ℝ id, ({v, p true} : Finset E).centroid ℝ id})
    (j6 : ∀ j b, ({v, p j} : Finset E).centroid ℝ id ∈ arc b)
    (t : Bool → Bool → Finset E)
    (aJ2 : ∀ j u, u ∈ A.faces → u.card = 3 → {v, p j} ⊆ u →
      u = t j false ∨ u = t j true)
    (q3J : ∀ j b, (t j b).centroid ℝ id ∈ arc b) :
    ∀ b, sign (t false b) + aSr number (t false b) (p false) v =
      sign (t true b) + aSr number (t true b) v (p true) := by
  classical
  have q3K (j : Bool) : ({v, p j} : Finset E).card = 2 := Finset.card_pair (hvp j)
  have hnot (u : Finset E) (hu : u ∈ A.faces) (huc : u.card = 3) :
      u.centroid ℝ id ∉
        ({({v, p false} : Finset E).centroid ℝ id,
          ({v, p true} : Finset E).centroid ℝ id} : Set E) := by
    rintro (h | h)
    · have he := congrArg Subtype.val (A.aGt
        (a₁ := ⟨u, hu⟩) (a₂ := ⟨{v, p false}, u6 false⟩) h)
      have hc := congrArg Finset.card he
      rw [huc, q3K] at hc
      omega
    · have he := congrArg Subtype.val (A.aGt
        (a₁ := ⟨u, hu⟩) (a₂ := ⟨{v, p true}, u6 true⟩) h)
      have hc := congrArg Finset.card he
      rw [huc, q3K] at hc
      omega
  have hunique (j b : Bool) (u : Finset E) (hu : u ∈ A.faces)
      (huc : u.card = 3) (hsu : {v, p j} ⊆ u) (hU : u.centroid ℝ id ∈ arc b) :
      u = t j b := by
    rcases aJ2 j u hu huc hsu with h | h
    · cases b
      · exact h
      · exfalso
        exact hnot u hu huc (hinter ▸ ⟨h.symm ▸ q3J j false, hU⟩)
    · cases b
      · exfalso
        exact hnot u hu huc (hinter ▸ ⟨hU, h.symm ▸ q3J j true⟩)
      · exact h
  intro b
  have asK : arc b ∪ arc (!b) = (A.aaB.link v).space := by
    cases b
    · exact hcover
    · simpa only [Bool.not_true, union_comm] using hcover
  have bSM : arc b ∩ arc (!b) ⊆
      {({v, p false} : Finset E).centroid ℝ id,
        ({v, p true} : Finset E).centroid ℝ id} := by
    cases b
    · exact hinter.subset
    · simpa only [Bool.not_true, inter_comm] using hinter.subset
  obtain ⟨n, q, hn, hq0, hqn, hqi, hvq, dY2⟩ :=
    aa8G A (hvp false) (hvp true) hpne
      (u6 false) (u6 true) (arc b) (arc (!b)) (hclosed b) (hclosed (!b))
      asK bSM (hconnected b) (j6 false b) (j6 true b)
  let m := n - 1
  have hm : m + 1 = n := by dsimp [m]; omega
  let tri : ℕ → Finset E := fun k ↦ {v, q k, q (k + 1)}
  have hvm : v ∈ A.vertices := A.down_closed (u6 false) (by simp) (by simp)
  have hqv (k : ℕ) (hk : k ≤ n) : q k ∈ A.vertices := by
    rcases hk.eq_or_lt with h | h
    · rw [h, hqn]
      exact A.down_closed (u6 true) (by simp) (by simp)
    · exact A.down_closed (dY2 k h).2.1 (by simp) (by simp)
  have ae0 (k : ℕ) (hk : k ≤ m) : number v ≠ number (q k) ∧
      number v ≠ number (q (k + 1)) ∧ number (q k) ≠ number (q (k + 1)) := by
    have hk' : k < n := by omega
    exact ⟨fun h ↦ hvq k hk'.le (aBt hvm (hqv k hk'.le) h),
      fun h ↦ hvq (k + 1) (by omega) (aBt hvm (hqv (k + 1) (by omega)) h),
      fun h ↦ (dY2 k hk').1 (aBt (hqv k hk'.le) (hqv (k + 1) (by omega)) h)⟩
  have hstep (k : ℕ) (hk : k < m) :
      (sign (tri k) + aqM number (tri k) {v, q (k + 1)}) +
        (sign (tri (k + 1)) + aqM number (tri (k + 1)) {v, q (k + 1)}) =
        1 := by
    have hne : tri k ≠ tri (k + 1) := by
      intro h
      have hq : q k ∈ tri (k + 1) := h ▸
        (show q k ∈ tri k by simp only [tri, Finset.mem_insert, Finset.mem_singleton]; tauto)
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with hq | hq | hq
      · exact hvq k (by omega) hq.symm
      · have he := hqi ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ hq
        omega
      · have he := hqi ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ hq
        omega
    exact hcancel (tri k) (dY2 k (by omega)).2.1 (dY2 k (by omega)).2.2.1
      (tri (k + 1)) (dY2 (k + 1) (by omega)).2.1 (dY2 (k + 1) (by omega)).2.2.1
      hne {v, q (k + 1)} (Finset.card_pair (hvq (k + 1) (by omega)))
      (by simp [tri]) (by simp [tri])
  have hsign := aa8H number v q tri
    (fun k ↦ sign (tri k)) m (fun _ _ ↦ rfl) ae0 hstep
  have fO : tri 0 = t false b := by
    apply hunique false b _ (dY2 0 hn).2.1 (dY2 0 hn).2.2.1
    · simp [hq0]
    · exact (dY2 0 hn).2.2.2
  have hlast : tri m = t true b := by
    have hmn : m < n := by omega
    apply hunique true b _ (dY2 m hmn).2.1 (dY2 m hmn).2.2.1
    · simp [hm, hqn]
    · exact (dY2 m hmn).2.2.2
  simpa only [fO, hlast, hq0, hm, hqn] using hsign
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "D2" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
structure bG8
    {F X ι : Type*} [Qe F] [Qk ℝ F] [Qb X]
    (e : ι → Qc X F)
    {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)}
    {c : Bool → P2 → V2} {τ : C3 → X}
    (D : cEH f Z base G c τ (1 / 4)) where
  gU : V2 → X
  gV : V2 → X
  dg5 : dgZ D.A D.C source
    (fun t ↦ c false ((t : ℝ), adl (!D.s0)))
    (fun t ↦ c true ((t : ℝ), adl (!D.s1)))
    (fun t ↦ ⟨((t : ℝ), -1), t.property, by norm_num⟩)
    (fun t ↦ ⟨((t : ℝ), 1), t.property, by norm_num⟩)
    f ((τ ∘ aBL D.s0 D.s1) ∘ strip (1 / 4) true) f gU
  cjb : c5c D.A D.M D.C source
    (fun t ↦ c false ((t : ℝ), adl (!D.s0)))
    (fun t ↦ c true ((t : ℝ), adl D.s1))
    (fun t ↦ c false ((t : ℝ), adl D.s0))
    (fun t ↦ c true ((t : ℝ), adl (!D.s1)))
    (fun t ↦ ⟨((t : ℝ), -1), t.property, by norm_num⟩)
    (fun t ↦ ⟨((t : ℝ), 1), t.property, by norm_num⟩)
    f ((τ ∘ aBL D.s0 D.s1) ∘ alternate (1 / 4) false)
    f ((τ ∘ aBL D.s0 D.s1) ∘ alternate (1 / 4) true) f gV
  plU : e5 e gU D2
  plV : e5 e gV D2
  q17 : gU '' D2 = (f '' D.A ∪ (τ ∘ aBL D.s0 D.s1) ''
    (strip (1 / 4) true '' source)) ∪ f '' D.C
  q18 : gV '' D2 = (((f '' D.A ∪ (τ ∘ aBL D.s0 D.s1) ''
    (alternate (1 / 4) false '' source)) ∪ f '' D.M) ∪
    (τ ∘ aBL D.s0 D.s1) '' (alternate (1 / 4) true '' source)) ∪ f '' D.C
  kh3 : ∀ x ∈ D2, gU x ∈ Z ↔ x ∈ Q2
  kh4 : ∀ x ∈ D2, gV x ∈ Z ↔ x ∈ Q2
  RU : Path D.E0.c D.E0.c
  RV : Path D.E0.c D.E0.c
  q2L : ∀ t : I01, (RU t : X) = gU (acZ t)
  q2M : ∀ t : I01, (RV t : X) = gV (acZ t)
  whisker : Path base D.E0.c
  outside : whisker.auX RU ∉ G ∨ whisker.auX RV ∉ G
theorem aa6G
    {F X ι : Type*} [Qe F] [Qk ℝ F] [FiniteDimensional ℝ F]
    [Qb X] (e : ι → Qc X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)} [G.Normal]
    {c : Bool → P2 → V2} {τ : C3 → X}
    (D : cEH f Z base G c τ (1 / 4))
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q2 ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hf : e5 e f D2) (hτ : e5 e τ iG)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (hτZ : ∀ z ∈ iG, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    (rim : C(Q2, Z)) (fq : ∀ x : Q2, f x = (rim x : X))
    (aFh : Path base (rim ajf)) :
    Nonempty (bG8 e D) := by
  have hAS : D.A ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inl (Or.inl hx)))
  have hMS : D.M ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inl (Or.inr hx)))
  have hCS : D.C ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inr hx))
  have hfA := mRp hf D.ehF hAS
  have hfM := mRp hf D.eC0 hMS
  have hfC := mRp hf D.ehG hCS
  have acH (s : Bool) : adl s ∈ Icc (-1 : ℝ) 1 := by
    cases s <;> norm_num [adl]
  obtain ⟨hWA, c5f, pA, hpA, fvi⟩ :=
    c5l (c false) (apZ false) (hci false)
      (adl (!D.s0)) (acH (!D.s0))
  obtain ⟨hLM, c2i, pL, hpL, c5m⟩ :=
    c5l (c true) (apZ true) (hci true)
      (adl D.s1) (acH D.s1)
  obtain ⟨hRM, _, pR, hpR, dYV⟩ :=
    c5l (c false) (apZ false) (hci false)
      (adl D.s0) (acH D.s0)
  obtain ⟨hWC, bnf, pC, hpC, fvj⟩ :=
    c5l (c true) (apZ true) (hci true)
      (adl (!D.s1)) (acH (!D.s1))
  have aa6H := hdisj.symm.mono (image_mono (b7L D.s1))
    (image_mono (b7L D.s0))
  let τ' := τ ∘ aBL D.s0 D.s1
  have hτ' : e5 e τ' iG := iOQ e hτ D.s0 D.s1
  have hτ'Z := q1L τ hτZ D.s0 D.s1
  have aCa := iRH f (c false) (c true) τ h0 h1 D.s0 D.s1
  have aH8 (t : I01) : f (pA t) = τ' ((-1, 1), t) := by
    rw [fvi]
    exact (aCa t).1
  have e8Y (t : I01) : f (pL t) = τ' ((-1, -1), t) := by
    rw [c5m]
    exact (aCa t).2.1
  have bSl (t : I01) : f (pR t) = τ' ((1, -1), t) := by
    rw [dYV]
    exact (aCa t).2.2.1
  have aLJ (t : I01) : f (pC t) = τ' ((1, 1), t) := by
    rw [fvj]
    exact (aCa t).2.2.2
  have hAQ := mQV f hfZ hAS
  have hMQ := mQV f hfZ hMS
  have hCQ := mQV f hfZ hCS
  have hmark (i s : Bool) := aa4o f (c i) hfZ
    (hcS i) (hcQ i) (adl s) (acH s)
  have hpair := aa36 e lV D.ehF D.eC0 D.ehG
    hWA hLM hRM hWC subset_union_right subset_union_right
    (subset_union_right.trans subset_union_left) subset_union_right aa6H c5f c2i bnf
    pA pL pR pC hpA hpL hpR hpC (fvi 0) (fvi 1) (c5m 0) (c5m 1)
    (dYV 0) (dYV 1) (fvj 0) (fvj 1) hfA hfM hfC hτ' aH8 e8Y bSl aLJ
    Z hτ'Z (by rw [hAQ]) (by rw [hMQ]) (by rw [hCQ])
    (hmark false (!D.s0)) (hmark true D.s1) (hmark false D.s0) (hmark true (!D.s1))
  simp only [hMQ] at hpair
  obtain ⟨d0, d1, J, K, qA, qC, qD, qB, a, γ, gU, gV, RU, RV, khT, khS,
    _, _, _, _, c5g, c5h, dg1, cQk, dg2, dg3, _, hJK,
    axv, azf, hgU, hgV, mQP, mQO, fCY, gTV, hRU, hRV, mQQ, hcases⟩ := hpair
  have hd0 : d0 = D.E0 := d0.eq D.E0
  have hd1 : d1 = D.E1 := d1.eq D.E1
  subst d0 d1
  obtain ⟨p, q⟩ := D.aa6J rim fq aFh
  let qA' := qA.trans (Homeomorph.setCongr hAQ)
  let qC' := qC.trans (Homeomorph.setCongr hCQ)
  have aa6M : MapsTo f Q2 Z := fun x hx ↦ (hfZ x (sphere_subset_closedBall hx)).mpr hx
  have hout := aa6N D hf.continuousOn aa6M
    qA' qC' qD qB c5g c5h dg1 cQk dg2 dg3 hJK a γ axv azf
    RU RV mQQ hcases p q
  have q2N : (fun t : I01 ↦ (pA t : V2)) =
      (fun t : I01 ↦ c false ((t : ℝ), adl (!D.s0))) := funext fvi
  have aa6O : (fun t : I01 ↦ (pL t : V2)) =
      (fun t : I01 ↦ c true ((t : ℝ), adl D.s1)) := funext c5m
  have aa6P : (fun t : I01 ↦ (pR t : V2)) =
      (fun t : I01 ↦ c false ((t : ℝ), adl D.s0)) := funext dYV
  have q2O : (fun t : I01 ↦ (pC t : V2)) =
      (fun t : I01 ↦ c true ((t : ℝ), adl (!D.s1))) := funext fvj
  rw [q2N, q2O] at khT
  rw [q2N, aa6O, aa6P, q2O] at khS
  exact ⟨{
    gU := gU, gV := gV, dg5 := khT.some, cjb := khS.some
    plU := hgU, plV := hgV, q17 := mQP, q18 := mQO
    kh3 := fCY, kh4 := gTV, RU := RU, RV := RV, q2L := hRU, q2M := hRV
    whisker := p.trans D.E0.rc, outside := hout }⟩
theorem bG8.aa6Q
    {F X ι : Type*} [Qe F] [Qk ℝ F] [Qb X]
    {e : ι → Qc X F}
    {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)}
    {c : Bool → P2 → V2} {τ : C3 → X}
    {D : cEH f Z base G c τ (1 / 4)}
    (P : bG8 e D) :
    ∃ (g : V2 → X) (rho : Path D.E0.c D.E0.c),
      e5 e g D2 ∧ (∀ x ∈ D2, g x ∈ Z ↔ x ∈ Q2) ∧
      (∀ t : I01, (rho t : X) = g (acZ t)) ∧
      P.whisker.auX rho ∉ G ∧
      ((g = P.gU ∧ rho = P.RU) ∨ (g = P.gV ∧ rho = P.RV)) := by
  rcases P.outside with hU | hV
  · exact ⟨P.gU, P.RU, P.plU, P.kh3, P.q2L, hU, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨P.gV, P.RV, P.plV, P.kh4, P.q2M, hV, Or.inr ⟨rfl, rfl⟩⟩
theorem aa5l
    {F X ι : Type*} [Qe F] [Qk ℝ F] [FiniteDimensional ℝ F]
    [Qb X] (e : ι → Qc X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)} [G.Normal]
    (hf : e5 e f D2)
    (rim : C(Q2, Z)) (fq : ∀ x : Q2, f x = (rim x : X))
    (aFh : Path base (rim ajf))
    (abY : aFh.auX (acZ.map rim.continuous) ∉ G)
    (c : Bool → P2 → V2)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q2 ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    {τ : C3 → X} (hτ : e5 e τ iG)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (hτZ : ∀ z ∈ iG, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1) :
    ∃ (D : cEH f Z base G c τ (1 / 4))
      (P : bG8 e D) (g : V2 → X)
      (rho : Path D.E0.c D.E0.c),
      e5 e g D2 ∧ (∀ x ∈ D2, g x ∈ Z ↔ x ∈ Q2) ∧
      (∀ t : I01, (rho t : X) = g (acZ t)) ∧
      P.whisker.auX rho ∉ G ∧
      ((g = P.gU ∧ rho = P.RU) ∨ (g = P.gV ∧ rho = P.RV)) := by
  obtain ⟨D⟩ := aa6R f hf.continuousOn
    rim fq aFh abY c apZ hci hcS hcQ hdisj τ hτ.continuousOn
    (fun z hz ht ↦ (hτZ z hz).mpr ht) h0 h1 (by norm_num : (1 / 4 : ℝ) < 1)
  obtain ⟨P⟩ := aa6G e lV D
    apZ hci hcS hcQ hdisj hf hτ h0 h1 hfZ hτZ rim fq aFh
  obtain ⟨g, rho, hg, kZ, lW, hout, atG⟩ := P.aa6Q
  exact ⟨D, P, g, rho, hg, kZ, lW, hout, atG⟩
end PoincareMT.aY.dO.aef
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem abl8
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (kL : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source →
        (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2)
    (v : (M arc).vertices) (hvs : (v : E) ∈ s)
    (wD : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (bc5 : (g v : X) ∈ frontier R)
    (aGs : Icc (0 : ℝ) 1 ≃ₜ (M arc).space) (bNg : aGs.f8) :
    let V := K.m6 {(v : E)}
    let D := (M reg).m6 {(v : E)}
    let J := K.m6 s
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    ∃ (p : (M arc).vertices) (c5H : oN ≃ₜ J.space)
      (eta : Fin 2 → Bool) (bND : oN ≃ₜ ↥(V.space ∩ (M fr).space))
      (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1) (a06 : Bool),
      let cWo := (azU eta).trans bND
      let index := fun j : Bool => if a06 then !j else j
      let bKm := fun i sign => aCH (eta i.rev) sign
      ∃ aQT : ∀ i sign,
          ↥(afy i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i (bKm i sign),
        c5H.f8 ∧ cWo.f8 ∧
        (∀ i sign, (aQT i sign).f8) ∧
        (∀ i sign (t : Icc (α : ℝ) (β : ℝ)),
          (aQT i sign ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) =
            aGs ⟨t, hsub t.property⟩) ∧
        ∀ signs : Fin 2 → Bool,
          let aWO := fun i => aCH (eta i) (signs i)
          let ab0 := D.space ∩ {z | ∀ i : Fin 2,
            if aWO i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
          let boundary := {z | z ∈ ab0 ∧
            (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
          ∃ map : ↥(ahI (signs 0) (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ ab0,
            map.f8 ∧
            (∀ i (x : ↥(afy i (signs i.rev) ×ˢ Icc (α : ℝ) (β : ℝ))),
              (map ⟨x, c5u signs i x.property.1, x.property.2⟩ : E) =
                aQT i (signs i.rev) x) ∧
            (∀ j (x : ahI (signs 0) (signs 1)),
              (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
                by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
                if index j then
                  (c5H ⟨x, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩ : E)
                else
                  (cWo ⟨x, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩ : E)) ∧
            (∀ t : Icc (α : ℝ) (β : ℝ),
              (map ⟨((0, 0), t), c5u signs 0
                (left_mem_segment ℝ _ _), t.property⟩ : E) = aGs ⟨t, hsub t.property⟩) ∧
            ∀ x : ↥(ahI (signs 0) (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ)),
              (x : P2 × ℝ) ∈
                (bU5 (signs 0) (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ)) ∪
                  cMx (signs 0) (signs 1) α β ↔ (map x : E) ∈ boundary := by
  classical
  dsimp only
  let V := K.m6 {(v : E)}
  let D := (M reg).m6 {(v : E)}
  let J := K.m6 s
  let Z := V.space ∩ (M arc).space
  let face := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
  obtain ⟨p, c5H, eta, bND, caP, eiI, abo2, iVo, fNr,
    α, β, hlt, hsub, axis, a06, _, _, _, dBV⟩ :=
    abmH hAC hAR hAF S K F hF H hH g hg abw M hMK
      kL reg fr arc sheet hreg hfr afn aer B hB s hs hcard v hvs wD bc5 aGs bNg
  let cWo := (azU eta).trans bND
  let index := fun j : Bool => if a06 then !j else j
  choose aQT dhc aIK aFL cV8 dJd using dBV
  refine ⟨p, c5H, eta, bND, α, β, hlt, hsub, a06,
    aQT, caP, eiI, dhc, aIK, ?_⟩
  intro signs
  let aWO := fun i => aCH (eta i) (signs i)
  let faces := fun i => face i (aWO i.rev)
  let quarters := fun j : Bool => if j then
    {z | z ∈ J.space ∧
      (if signs 0 then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
      if signs 1 then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
    else {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
      if aWO i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
  have bpD (j : Bool) :
      ∃ bU6 : ahI (signs 0) (signs 1) ≃ₜ quarters j,
        bU6.f8 ∧ ∀ x : ahI (signs 0) (signs 1),
          (bU6 x : E) = if j then
            (c5H ⟨x, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩ : E)
          else (cWo ⟨x, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩ : E) := by
    cases j
    · have hvec : ![aCH (eta 0) (signs 0),
          aCH (eta 1) (signs 1)] = aWO := by
        funext i
        fin_cases i <;> rfl
      have hm := iVo (signs 0) (signs 1)
      rw [hvec] at hm
      exact iTg cWo eiI (signs 0) (signs 1)
        (fun _ hx => ⟨hx.1, hx.2.1⟩) hm
    · exact iTg c5H caP (signs 0) (signs 1)
        (fun _ hx => hx.1) (abo2 (signs 0) (signs 1))
  choose bU6 aMB abR using bpD
  obtain ⟨aDG, eh0, cJ4, rim, aSZ, hSub, hOut, dqb⟩ := fNr signs
  have hUnion : quarters (index false) ∪ quarters (index true) = quarters false ∪ quarters true := by
    cases a06 <;> simp [index, union_comm]
  have hD : c8 P2 ((faces 0 ∪ faces 1) ∪
      (quarters (index false) ∪ quarters (index true))) rim := by
    rw [hUnion]
    exact aSZ
  have hS : (faces 0 ∪ faces 1) ∪ (quarters (index false) ∪ quarters (index true)) ⊆
      {z | z ∈ D.space ∧
        (∀ i : Fin 2, if aWO i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0) ∧
        (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)} := by
    rw [hUnion]
    exact hSub
  have hO : ({z | z ∈ D.space ∧
        (∀ i : Fin 2, if aWO i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0) ∧
        (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)} \
      ((faces 0 ∪ faces 1) ∪ (quarters (index false) ∪ quarters (index true)))).Nonempty := by
    rw [hUnion]
    exact hOut
  have hd : Disjoint (quarters (index false)) (quarters (index true)) := by
    cases a06
    · exact eh0
    · exact eh0.symm
  have hA (x : ↥(afy 0 (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ))) :
      (x : P2 × ℝ).1 = (0, 0) ↔ (aQT 0 (signs 1) x : E) ∈ Z := by
    simpa only [cpF, mem_prod, mem_singleton_iff, x.property.2, and_true]
      using cV8 0 (signs 1) x
  have hC (j : Bool) (i : Fin 2) (x : ahI (signs 0) (signs 1)) :
      (bU6 (index j) x : E) ∈ faces i ↔ (x : P2) ∈ afy i (signs i.rev) := by
    rw [abR]
    exact cJ4 (index j) i
      ⟨x, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩ x.property
  have hK (i : Fin 2) (j : Bool) (x : afy i (signs i.rev)) :
      (aQT i (signs i.rev) ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
        by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
      bU6 (index j) ⟨x, c5u signs i x.property⟩ := by
    rw [abR]
    exact aFL i (signs i.rev) j x
  obtain ⟨map, hmap, bzd, f9q, ecY⟩ := kjy
    signs α β hlt faces (fun j => quarters (index j)) Z _ _ rim dqb hD hS hO
      (fun i => aQT i (signs i.rev)) (fun j => bU6 (index j))
      (fun i => dhc i (signs i.rev)) (fun j => aMB (index j)) aDG hd
      (fun t => (aGs ⟨t, hsub t.property⟩ : E)) hA
      (fun i => aIK i (signs i.rev)) hC hK
  refine ⟨map, hmap, bzd, ?_, ?_, ?_⟩
  · intro j x
    exact (f9q j x).trans (abR (index j) x)
  · intro t
    exact (bzd 0 ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩).trans (aIK 0 (signs 1) t)
  · intro x
    simpa only [mem_setOf_eq, mem_inter_iff, and_assoc] using ecY x
end PoincareMT.aY.dO
end
