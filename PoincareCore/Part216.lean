/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part211
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => ContMDiffOn
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => ContinuousAt
local notation:max "Qg" => IsManifold
local notation:max "Qh" => ContDiffOn
local notation:max "Qi" => NormedAddCommGroup
local notation:max "Qj" => TangentSpace
local notation:max "Qk" => ContDiffAt
local notation:max "Ql" => ContDiff
local notation:max "Qm" => NormedSpace
local notation:max "Qn" => AffineBasis
local notation:max "Qo" => MeasurableSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
local notation "E" => cZ
variable {g₀ : k5} {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta : ℝ}
structure aZ3 (Q : azy g₀ S g tip scale eta) (R : ℝ) where
  radius_pos : 0 < R
  map : E → S.carrier
  frame : E ≃L[ℝ] E
  lMC : ∀ v w, Q.aOH.c7
    (extChartAt (𝓡 3) tip).symm (extChartAt (𝓡 3) tip tip) (frame v) (frame w) = inner ℝ v w
  smooth : Qb (𝓡 3) (𝓡 3) ∞ map (Metric.ball 0 R)
  map_zero : map 0 = tip
  doj : HasFDerivAt (fun v => extChartAt (𝓡 3) tip (map v))
    frame.toContinuousLinearMap 0
  geodesic : ∀ v ∈ Metric.ball 0 R,
    Q.aOH.og (fun t : ℝ => map (t • v))
      {t | t • v ∈ Metric.ball 0 R}
  jzW : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
    Q.aOH.edist tip (map (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t
  map_mem : ∀ v ∈ Metric.ball 0 R, map v ∈ Q.map '' g₀.metric.ball 0 eta⁻¹
theorem wL2
    (Q : azy g₀ S g tip scale eta) {R : ℝ} (hR : 0 < R)
    (b2b : R ≤ eta⁻¹) (hcompact : IsCompact (closure (Q.aOH.ball tip R))) :
    Nonempty (aZ3 Q R) := by
  obtain ⟨L, e, hL, he, he0, heD, ow⟩ :=
    Q.aOH.dMs tip hR hcompact
  refine ⟨{
    radius_pos := hR
    map := e
    frame := L
    lMC := hL
    smooth := he
    map_zero := he0
    doj := heD
    geodesic := fun v hv => (ow v hv).1
    jzW := fun v hv t ht => ((ow v hv).2 t ht).2
    map_mem := ?_ }⟩
  intro v hv
  apply Q.pqW.gE3
  have hd := ((ow v hv).2 1 (by simp)).2
  simp only [one_smul, ENNReal.ofReal_one, mul_one] at hd
  have hvR : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  change Q.aOH.edist tip (e v) < ENNReal.ofReal (1 * eta⁻¹)
  simpa only [one_mul] using hd.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr Q.aIP)).mpr (hvR.trans_le b2b))
theorem wL3
    (Q : azy g₀ S g tip scale eta) (jh : eta < 1)
    {r R : ℝ} (hr : 0 < r) (boA : r < eta⁻¹) (hR : 0 < R)
    (hRr : R ≤ Real.sqrt (1 - eta) * r) : Nonempty (aZ3 Q R) := by
  have hroot : Real.sqrt (1 - eta) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [Q.aIP])
  have b2b : R ≤ eta⁻¹ := hRr.trans
    ((mul_le_mul_of_nonneg_right hroot hr.le).trans (by simpa only [one_mul] using boA.le))
  have hcompact : IsCompact (closure (Q.aOH.ball tip R)) :=
    (Q.pqy jh hr boA).of_isClosed_subset isClosed_closure
      (closure_mono (fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal hRr)))
  exact wL2 Q hR b2b hcompact
theorem wJJ (R : ℝ) (hR : 0 < R) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ (g₀ : k5)
      (S : l5.{u}) (g : RiemannianMetric 3 S.carrier)
      (tip : S.carrier) (scale eta : ℝ) (Q : azy g₀ S g tip scale eta),
      eta ≤ delta → Nonempty (aZ3 Q R) := by
  have hden : 0 < 2 * R + 2 := by linarith
  refine ⟨min (1 / 2) (2 * R + 2)⁻¹, lt_min (by norm_num) (inv_pos.mpr hden), ?_⟩
  intro g₀ S g tip scale eta Q jh
  have kF : eta ≤ 1 / 2 := jh.trans (min_le_left _ _)
  have hinv := one_div_le_one_div_of_le Q.aIP (jh.trans (min_le_right _ _))
  simp only [one_div, inv_inv] at hinv
  have hroot : (1 / 2 : ℝ) ≤ Real.sqrt (1 - eta) := Real.le_sqrt_of_sq_le (by nlinarith)
  apply wL3 Q (by linarith) (r := 2 * R + 1)
    (by linarith) (by linarith) hR
  calc
    R ≤ (1 / 2) * (2 * R + 1) := by linarith
    _ ≤ Real.sqrt (1 - eta) * (2 * R + 1) :=
      mul_le_mul_of_nonneg_right hroot (by linarith)
namespace aZ3
variable {Q : azy g₀ S g tip scale eta} {R : ℝ}
noncomputable def aMl (D : aZ3 Q R) : E → E := Q.inverse ∘ D.map
theorem fUT (D : aZ3 Q R) :
    Qh ℝ ∞ D.aMl (Metric.ball 0 R) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact Q.yF.comp D.smooth D.map_mem
theorem wL4 (D : aZ3 Q R) : D.aMl 0 = 0 := by
  have h0 : (0 : E) ∈ g₀.metric.ball 0 eta⁻¹ := by
    rw [M36.bf2 g₀ (inv_pos.mpr Q.aIP)]
    exact Metric.mem_ball_self ((M36.bPU g₀ _).mpr
      (inv_pos.mpr Q.aIP))
  change Q.inverse (D.map 0) = 0
  exact (congrArg Q.inverse D.map_zero).trans
    ((congrArg Q.inverse Q.cuI.symm).trans (Q.tA h0))
noncomputable def phase (D : aZ3 Q R) (z : E × ℝ) : E × E :=
  (D.aMl (z.2 • z.1), fderiv ℝ D.aMl (z.2 • z.1) z.1)
theorem pq5 (D : aZ3 Q R)
    {v : E} {t : ℝ} (ht : t • v ∈ Metric.ball 0 R) :
    D.phase (v, t) =
      (D.aMl (t • v), deriv (fun s => D.aMl (s • v)) t) := by
  have hd := (D.fUT.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt
    (by simp)
  have aak := hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const v)
  refine Prod.ext rfl ?_
  simpa only [phase, Function.comp_def, id_eq, one_smul] using aak.deriv.symm
theorem lMD (D : aZ3 Q R) :
    Qh ℝ ∞ D.phase {z : E × ℝ | z.2 • z.1 ∈ Metric.ball 0 R} := by
  intro z hz
  have harg : ContDiffAt ℝ ∞ (fun p : E × ℝ => p.2 • p.1) z := by fun_prop
  have hmap := D.fUT.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  have zW : Qk ℝ ∞ D.phase z := (hmap.comp z harg).prodMk
    (((hmap.fderiv_right (m := ∞) (by simp)).comp z harg).clm_apply contDiffAt_fst)
  exact zW.contDiffWithinAt
theorem lME (D : aZ3 Q R) (v : E) :
    D.phase (v, 0) = (0, fderiv ℝ D.aMl 0 v) := by
  simp only [phase, zero_smul, D.wL4]
theorem wL5 (D : aZ3 Q R)
    {v : E} (hv : v ∈ Metric.ball 0 R) {t : ℝ} (ht : t • v ∈ Metric.ball 0 R) :
    HasDerivAt (fun s => (D.aMl (s • v), deriv (fun u => D.aMl (u • v)) s))
      (aMY Q.a0U
        (D.aMl (t • v), deriv (fun u => D.aMl (u • v)) t)) t :=
  Q.wLD (D.geodesic v hv) ht (D.map_mem _ ht)
theorem pq6 (D : aZ3 Q R)
    {v : E} (hv : v ∈ Metric.ball 0 R) {t : ℝ} (ht : t • v ∈ Metric.ball 0 R) :
    HasDerivAt (fun s => D.phase (v, s))
      (aMY Q.a0U (D.phase (v, t))) t := by
  have hcont : ContinuousAt (fun s : ℝ => s • v) t := by fun_prop
  have heq : (fun s => D.phase (v, s)) =ᶠ[𝓝 t]
      (fun s => (D.aMl (s • v), deriv (fun u => D.aMl (u • v)) s)) := by
    filter_upwards [hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ht)] with s hs
    exact D.pq5 hs
  rw [D.pq5 ht]
  exact (D.wL5 hv ht).congr_of_eventuallyEq heq
end aZ3
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
noncomputable local instance afb1 : Qi Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afb2 : Qm ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
variable {g0 : k5} {K : agd} {P : aEX}
  {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T b : ℝ}
noncomputable def cBS
    (event : amG g0 K P slice metric T)
    (G : bY 3 (slice T).carrier (Icc T b))
    (A : E → (slice event.kQ).carrier) (p : ℝ × E) : Bilin :=
  if p.1 < T then (event.aiO.metric p.1).c7 A p.2
  else (G.metric p.1).c7 (event.abT.map ∘ A) p.2
theorem wMo
    (event : amG g0 K P slice metric T)
    (G : bY 3 (slice T).carrier (Icc T b)) (hTb : T < b)
    (ahL : G.metric T = metric T)
    (q : (slice event.kQ).carrier) (hq : q ∈ interior event.acu)
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (lC : U ⊆ (extChartAt (𝓡 3) q).target)
    (hret : (extChartAt (𝓡 3) q).symm '' U ⊆ interior event.acu)
    {A : E → (slice event.kQ).carrier} {k : E → E}
    (hk : Qh ℝ ∞ k V) (hmap : MapsTo k V U)
    (xg : ∀ x ∈ V, A x = (extChartAt (𝓡 3) q).symm (k x)) :
    Qh ℝ ∞ (cBS event G A) (Ioo event.kQ b ×ˢ V) := by
  have hB := (wMp event G hTb ahL q hq hU lC hret).1
  have jOS : Qh ℝ ∞ (fun p : ℝ × E => (p.1, k p.2))
      (Ioo event.kQ b ×ˢ V) :=
    contDiffOn_fst.prodMk (hk.comp contDiffOn_snd (fun _ hp => hp.2))
  have hbase : Qh ℝ ∞
      (fun p : ℝ × E => bJo event G q (p.1, k p.2))
      (Ioo event.kQ b ×ˢ V) :=
    hB.comp jOS (fun _ hp => ⟨hp.1, hmap hp.2⟩)
  have hd : Qh ℝ ∞ (fun p : ℝ × E => fderiv ℝ k p.2)
      (Ioo event.kQ b ×ˢ V) :=
    (hk.fderiv_of_isOpen hV (by simp)).comp contDiffOn_snd (fun _ hp => hp.2)
  have aCw : Ql ℝ ∞ (fun L : Bilin => L.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).contDiff
  have hpull : Qh ℝ ∞ (fun p : ℝ × E =>
      (bJo event G q (p.1, k p.2)).bilinearComp
        (fderiv ℝ k p.2) (fderiv ℝ k p.2)) (Ioo event.kQ b ×ˢ V) := by
    simpa only [ContinuousLinearMap.bilinearComp, Function.comp_def] using
      aCw.comp_contDiffOn ((aCw.comp_contDiffOn (hbase.clm_comp hd)).clm_comp hd)
  apply hpull.congr
  intro p hp
  have hkx := (hk.contDiffAt (hV.mem_nhds hp.2)).differentiableAt (by simp)
  have heq : (extChartAt (𝓡 3) q).symm ∘ k =ᶠ[𝓝 p.2] A := by
    filter_upwards [hV.mem_nhds hp.2] with y hy
    exact (xg y hy).symm
  ext v w
  by_cases ht : p.1 < T
  · have he := (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds (lC (hmap hp.2)))
    simpa only [cBS, bJo, if_pos ht,
      ContinuousLinearMap.bilinearComp_apply] using
      (event.aiO.metric p.1).gE0
        (he.mdifferentiableAt (by simp)) hkx heq v w
  · have he := (jOT event q lC hret).contMDiffAt
      (hU.mem_nhds (hmap hp.2))
    have heq' : (event.abT.map ∘ (extChartAt (𝓡 3) q).symm) ∘ k =ᶠ[𝓝 p.2]
        event.abT.map ∘ A := by
      filter_upwards [heq] with y hy
      exact congrArg event.abT.map hy
    simpa only [cBS, bJo, if_neg ht,
      ContinuousLinearMap.bilinearComp_apply] using
      (G.metric p.1).gE0
        (he.mdifferentiableAt (by simp)) hkx heq' v w
theorem pqR
    (event : amG g0 K P slice metric T)
    (G : bY 3 (slice T).carrier (Icc T b)) (hTb : T < b)
    (ahL : G.metric T = metric T)
    {V : Set E} (hV : IsOpen V) {A : E → (slice event.kQ).carrier}
    (hA : Qb (𝓡 3) (𝓡 3) ∞ A V)
    (hret : MapsTo A V (interior event.acu)) :
    Qh ℝ ∞ (cBS event G A) (Ioo event.kQ b ×ˢ V) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  obtain ⟨U, W, hU, hW, hxW, _, lC, lU, k, hk, hmap, xg⟩ :=
    Poincare.ppJ hV isOpen_interior hA hret hx
  have hs := wMo event G hTb ahL
    (A x) (hret hx) hU hW lC lU hk hmap xg
  exact (hs.contDiffAt ((isOpen_Ioo.prod hW).mem_nhds ⟨ht, hxW⟩)).contDiffWithinAt
end PoincareMT.rH
end
section
set_option maxSynthPendingDepth 16
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open M36 aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable local instance ae9r :
    Qi (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae9s :
    Qm ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae9t :
    Qi (afh 3) := Prod.normedAddCommGroup
noncomputable local instance ae9u :
    Qm ℝ (afh 3) := Prod.normedSpace
theorem jOl {X : Type*} [Qd X]
    {J : X → afh 3} {u v : X → E} {p : X}
    (hJ : Qf J p) (hinv : (J p).1.IsInvertible)
    (hu : Qf u p) (hv : Qf v p) :
    Qf (fun z => aKk (J z) (u z) (v z)) p := by
  have hI0 : Qf (fun A : aaT 3 => A.inverse) (J p).1 :=
    (hinv.contDiffAt_map_inverse (n := ∞)).continuousAt
  have hI : Qf (fun z => (J z).1.inverse) p :=
    hI0.comp (f := fun z : X => (J z).1) hJ.fst
  have hf : Continuous (fun A : E →L[ℝ] E →L[ℝ] ℝ => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous
  have hf' : Continuous (fun A : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).continuous
  unfold aKk asL
  fun_prop
theorem lLP {X : Type*} [Qd X]
    {J : X → afh 3} {u w v z : X → E} {p : X}
    (hJ : Qf J p) (hinv : (J p).1.IsInvertible)
    (hu : Qf u p) (hw : Qf w p)
    (hv : Qf v p) (hz : Qf z p) :
    Qf (fun a => aY3 (J a) (u a) (w a) (v a) (z a)) p := by
  have hΓ1 := jOl hJ hinv hw hz
  have hΓ2 := jOl hJ hinv hu hz
  have hΓ3 := jOl hJ hinv hu hΓ1
  have hΓ4 := jOl hJ hinv hw hΓ2
  unfold aY3
  fun_prop
theorem wIh {u : E} (hu : ‖u‖ = 1)
    (hh : ahr u = 0) :
    bAU (e 2) u (bv9 0) = 2 := by
  have hP : aDs (e 2) = 0 := by
    change (aqK (e 2)).1 = 0
    rw [b1T]
    rfl
  have hH0 : aTI (e 2) (e 2) = 0 := by
    change inner ℝ (aDs (e 2))
      (aDs (e 2)) = 0
    rw [hP, inner_zero_left]
  have hH1 : aTI (e 2) u = 0 := by
    change inner ℝ (aDs (e 2)) (aDs u) = 0
    rw [hP, inner_zero_left]
  have hH2 : aTI u u = 1 := by
    have h := congrArg (fun B : aaT 3 => B u u)
      dcO
    change aTI u u + ahr u * ahr u =
      inner ℝ u u at h
    simpa only [hh, zero_mul, add_zero, real_inner_self_eq_norm_sq, hu, one_pow] using h
  have ju : ahr (e 2) = 1 := by
    rw [bXy]
    rfl
  unfold bAU
  change apG 0 0 (e 2) (e 2) *
      apG 0 0 u u -
        (apG 0 0 (e 2) u) ^ 2 = _
  rw [eTK]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    hH0, hH1, hH2, hh, ju]
  norm_num
theorem wIi (u : E) :
    aY3 (bv9 0) (e 2) u (e 2) u = 0 := by
  have hP : (aqK (e 2)).1 = 0 := by
    rw [b1T]
    rfl
  rw [jOg]
  simp only [cuM, hP, inner_zero_left, zero_mul, sub_self, mul_zero]
theorem wIj {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ J : afh 3,
      ‖J - bv9 0‖ ≤ delta → ∀ u : E,
      ‖u‖ = 1 → ahr u = 0 →
        0 < bAU (e 2) u J ∧
          |aY3 J (e 2) u (e 2) u| < epsilon * bAU (e 2) u J := by
  let K := Metric.sphere (0 : E) 1 ∩ {u | ahr u = 0}
  have hK : IsCompact K := (isCompact_sphere (0 : E) 1).inter_right
    (isClosed_eq ahr.continuous continuous_const)
  have iJ : ∀ᶠ J in 𝓝 (bv9 0), ∀ u ∈ K,
      0 < bAU (e 2) u J ∧
        |aY3 J (e 2) u (e 2) u| < epsilon * bAU (e 2) u J := by
    apply hK.eventually_forall_of_forall_eventually
    intro u hu
    have gEZ : ‖u‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hu.1
    have acN := wIh gEZ hu.2
    have hG : Qf (fun p : afh 3 × E => bAU (e 2) p.2 p.1)
        (bv9 0, u) := by
      unfold bAU
      fun_prop
    have hR : Qf (fun p : afh 3 × E =>
        aY3 p.1 (e 2) p.2 (e 2) p.2) (bv9 0, u) :=
      lLP continuousAt_fst
        (iqT (by norm_num))
        continuousAt_const continuousAt_snd continuousAt_const continuousAt_snd
    have cRw : 0 < bAU (e 2) u (bv9 0) := by
      rw [acN]; norm_num
    have a2D : 0 < epsilon * bAU (e 2) u (bv9 0) -
        |aY3 (bv9 0) (e 2) u (e 2) u| := by
      rw [acN, wIi, abs_zero, sub_zero]
      positivity
    filter_upwards [hG.eventually (lt_mem_nhds cRw),
      ((continuousAt_const.mul hG).sub hR.abs).eventually (lt_mem_nhds a2D)] with p hp hq
    exact ⟨hp, sub_pos.mp hq⟩
  obtain ⟨delta, hdelta, lU⟩ := Metric.mem_nhds_iff.mp iJ
  refine ⟨delta / 2, half_pos hdelta, ?_⟩
  intro J hJ u hu hh
  apply lU (show J ∈ Metric.ball (bv9 0) delta from ?_)
    u ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using hu, hh⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact hJ.trans_lt (half_lt_self hdelta)
theorem wHX {k : ℝ} (hk : 0 < k) :
    ∃ oB : ℝ, 0 < oB ∧ ∀ epsilon : ℝ,
      0 < epsilon → epsilon ≤ oB → ∀ B : abl,
      acF epsilon 0 B → ∀ z : e8,
      z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ → ∀ u : E,
      ‖u‖ = 1 → ahr u = 0 →
        let J := aax (amj B z.1 z.2) 0
        0 < bAU (e 2) u J ∧
          |aY3 J (e 2) u (e 2) u| < k * bAU (e 2) u J := by
  obtain ⟨delta, hdelta, aby⟩ := wIj hk
  refine ⟨min (1 / 2) (delta / 810), lt_min (by norm_num) (by positivity), ?_⟩
  intro epsilon hepsilon cQ B hB z hz u hu hh
  have kF := cQ.trans (min_le_left _ _)
  have dMR := cQ.trans (min_le_right _ _)
  have horder : 2 ≤ ⌊epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, inv_eq_one_div, le_div_iff₀ hepsilon]
    linarith only [kF]
  apply aby _ _ u hu hh
  exact (jOh hepsilon le_rfl zero_lt_one hB
    horder z hz).trans (by linarith only [dMR])
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale c : ℝ} {U : Set C.carrier}
theorem ppY
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin scale (Ico 0 c) U) (hU : IsOpen U)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (r : ℝ) (hr : r ∈ Ico 0 c)
    (hr' : origin + r / scale ∈ Ico (F.event (origin + c / scale) hT).kQ
      (origin + c / scale))
    (kO : ∀ i, Disjoint (b6L e hU hT r hr hr' '' U)
      ((F.event (origin + c / scale) hT).vP i).b9.lK)
    (s : ℝ) (hs : s ∈ Ico 0 c)
    (hs' : origin + s / scale ∈ Ico (F.event (origin + c / scale) hT).kQ
      (origin + c / scale)) (i : Fin (F.event (origin + c / scale) hT).w6) :
    Disjoint ((fun x => ((F.event (origin + c / scale) hT).abr
      ⟨origin + s / scale, hs'⟩).symm (e.forward s hs x)) '' U)
      ((F.event (origin + c / scale) hT).aaA.inverse ''
        ((F.event (origin + c / scale) hT).vP i).b9.lK) := by
  apply disjoint_left.mpr
  rintro q ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  change (F.event (origin + c / scale) hT).aaA.inverse y =
    ((F.event (origin + c / scale) hT).abr
      ⟨origin + s / scale, hs'⟩).symm (e.forward s hs x) at heq
  have nT := iqn P ab5 e hT
    s hs r hr hs' hr' x hx
  have yP : b6L e hU hT r hr hr' x = y := by
    change (F.event (origin + c / scale) hT).aaA.map
      (((F.event (origin + c / scale) hT).abr
        ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x)) = y
    rw [← nT, ← heq]
    exact (F.event (origin + c / scale) hT).aaA.z7 (mem_univ y)
  apply disjoint_left.mp (kO i) (mem_image_of_mem _ hx)
  rwa [yP]
theorem wIp
    (P : aqZ.{u}) (ab5 : ai7 F)
    {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin scale (Ico 0 c) U)
    (hU : IsOpen U) (hconnected : IsPreconnected U)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (r : ℝ) (hr : r ∈ Ico 0 c)
    (hr' : origin + r / scale ∈ Ico (F.event (origin + c / scale) hT).kQ
      (origin + c / scale))
    (z5 : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (b6K : ∃ x ∈ U, ∀ s (hs : s ∈ Ico 0 c),
      ∀ ht : origin + s / scale ∈
        Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale),
        ((F.event (origin + c / scale) hT).abr
          ⟨origin + s / scale, ht⟩).symm (e.forward s hs x) ∉
            interior (F.event (origin + c / scale) hT).acu)
    (kO : ∀ i, Disjoint (b6L e hU hT r hr hr' '' U)
      ((F.event (origin + c / scale) hT).vP i).b9.lK) :
    dcM F e (origin + c / scale) :=
  wE3 e (hr.1.trans_lt hr.2) hconnected hT z5 b6K
    (ppY P ab5 e hU hT r hr hr' kO)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale c : ℝ} {U : Set C.carrier}
theorem ppZ
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin scale (Ico 0 c) U) (hU : IsOpen U)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (r : ℝ) (hr : r ∈ Ico 0 c)
    (hr' : origin + r / scale ∈ Ico (F.event (origin + c / scale) hT).kQ
      (origin + c / scale)) {x : C.carrier} (hx : x ∈ U)
    {K : ℝ} (hbound : ∀ s (hs : s ∈ Ico (0 : ℝ) c),
      (F.connection (origin + s / scale)).aF (e.forward s hs x) ≤ K) :
    (F.event (origin + c / scale) hT).aZZ.aF
      (b6L e hU hT r hr hr' x) ≤ K := by
  let event := F.event (origin + c / scale) hT
  let q := (event.abr ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x)
  have hq : q ∈ event.aBF :=
    jOn P ab5 e hT r hr hr' hx ⟨K, hbound⟩
  change event.aZZ.aF (event.aaA.map q) ≤ K
  apply wIk event hq
  filter_upwards [Ioo_mem_nhdsLT hr'.2] with t ht
  let s := scale * (t - origin)
  have lB : origin + s / scale = t := by
    dsimp [s]
    field_simp [e.iO.ne']
    ring
  have hrs : r < s := by
    have hrt : r / scale < t - origin := by linarith only [ht.1]
    simpa only [s, mul_comm] using (div_lt_iff₀ e.iO).mp hrt
  have hsc : s < c := by
    have htc : t - origin < c / scale := by linarith only [ht.2]
    simpa only [s, mul_comm] using (lt_div_iff₀ e.iO).mp htc
  have hs : s ∈ Ico (0 : ℝ) c := ⟨hr.1.trans hrs.le, hsc⟩
  have hs' : origin + s / scale ∈ Ico event.kQ (origin + c / scale) := by
    rw [lB]
    exact ⟨hr'.1.trans ht.1.le, ht.2⟩
  have nT := iqn P ab5 e hT
    s hs r hr hs' hr' x hx
  let y := (event.abr ⟨origin + s / scale, hs'⟩).symm (e.forward s hs x)
  have hhom : ame (event.aiO.metric (origin + s / scale))
      (F.metric (origin + s / scale)) (event.abr ⟨origin + s / scale, hs'⟩) 1 := by
    intro z v w
    simpa only [one_mul] using event.bhk ⟨origin + s / scale, hs'⟩ z v w
  have heq := M13.bgV _ _ _ 1 zero_lt_one hhom
    (event.aiO.connection (origin + s / scale)) (F.connection (origin + s / scale)) y
  dsimp only [y] at heq
  rw [Diffeomorph.apply_symm_apply, div_one, nT] at heq
  have hle : (event.aiO.connection (origin + s / scale)).aF q ≤ K :=
    heq.symm.trans_le (hbound s hs)
  rwa [lB] at hle
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
noncomputable local instance ae9R : Qi Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae9S : Qm ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance ae9T : Qi (afh 3) :=
  Prod.normedAddCommGroup
noncomputable local instance ae9U : Qm ℝ (afh 3) :=
  Prod.normedSpace
variable {g0 : k5} {K : agd} {P : aEX}
  {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem wIx
    (event : amG g0 K P slice metric T)
    (q : (slice event.kQ).carrier) (hq : q ∈ event.aBF)
    {U : Set E} (hU : IsOpen U) (lC : U ⊆ (extChartAt (𝓡 3) q).target)
    (l7 : (extChartAt (𝓡 3) q).symm '' U ⊆ event.aBF)
    {tseq : ℕ → ℝ} (lLY : Tendsto tseq atTop (𝓝[<] T)) :
    aCh
      (fun n => (event.aiO.metric (tseq n)).c7
        (extChartAt (𝓡 3) q).symm)
      (event.ani.c7
        (event.aaA.map ∘ (extChartAt (𝓡 3) q).symm)) atTop U := by
  have hc := (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).mono lC
  have hf := event.aaA.agA.comp hc
    (fun x hx => l7 (mem_image_of_mem _ hx))
  refine ⟨hU, ?_, ?_, ?_⟩
  · intro x hx
    exact (event.ani.aii
      (hf.contMDiffAt (hU.mem_nhds hx))).contDiffWithinAt
  · intro L _ hLU
    exact Eventually.of_forall fun n x hx =>
      (event.aiO.metric (tseq n)).aii
        (hc.contMDiffAt (hU.mem_nhds (hLU hx)))
  · intro j L hL hLU
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro eta jh
    obtain ⟨d, hd, hbound⟩ := lLW event.cm7
      q hq hU lC l7 hf j hL hLU jh
    filter_upwards [lLY.eventually (Ioo_mem_nhdsLT (by linarith : T - d < T))]
      with n hn x hx
    simpa only [dist_eq_norm, norm_sub_rev] using hbound (tseq n) hn.1 hn.2 x hx
theorem wIy
    (event : amG g0 K P slice metric T)
    {A : E → (slice event.kQ).carrier} {V : Set E} (hV : IsOpen V)
    (hA : Qb (𝓡 3) (𝓡 3) ∞ A V)
    (l7 : MapsTo A V event.aBF) {x : E} (hx : x ∈ V) (j : ℕ) :
    Tendsto (fun t => iteratedFDeriv ℝ j ((event.aiO.metric t).c7 A) x)
      (𝓝[<] T) (𝓝 (iteratedFDeriv ℝ j (event.ani.c7
        (event.aaA.map ∘ A)) x)) := by
  obtain ⟨U, W, hU, hW, hxW, _, lC, lU, k, hk, hmap, xg⟩ :=
    Poincare.ppJ hV event.aBF_open hA l7 hx
  let q := A x
  let c := extChartAt (𝓡 3) q
  have hc : Qb (𝓡 3) (𝓡 3) ∞ c.symm U :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).mono lC
  have hf := event.aaA.agA.comp hc
    (fun y hy => lU (mem_image_of_mem _ hy))
  apply Filter.tendsto_of_seq_tendsto
  intro tseq lLY
  have hbase := wIx event q (l7 hx)
    hU lC lU lLY
  have hpull := hbase.lLo
    (aCh.constant (ι := ℕ) (l := atTop) hW hk) hmap
  have adD : aCh
      (fun n => (event.aiO.metric (tseq n)).c7 A)
      (event.ani.c7 (event.aaA.map ∘ A)) atTop W := by
    apply hpull.congr
    · intro n y hy
      have acP : c.symm ∘ k =ᶠ[𝓝 y] A :=
        eventually_of_mem (hW.mem_nhds hy) (fun z hz => (xg z hz).symm)
      ext v w
      exact (event.aiO.metric (tseq n)).gE0
        ((hc.contMDiffAt (hU.mem_nhds (hmap hy))).mdifferentiableAt (by simp))
        ((hk.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)) acP v w
    · intro y hy
      have acP : (event.aaA.map ∘ c.symm) ∘ k =ᶠ[𝓝 y]
          event.aaA.map ∘ A := by
        filter_upwards [hW.mem_nhds hy] with z hz
        exact congrArg event.aaA.map (xg z hz).symm
      ext v w
      exact event.ani.gE0
        ((hf.contMDiffAt (hU.mem_nhds (hmap hy))).mdifferentiableAt (by simp))
        ((hk.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)) acP v w
  exact (adD.aX1 j {x} isCompact_singleton (singleton_subset_iff.mpr hxW)).tendsto_at
    (mem_singleton x)
theorem wIn
    (event : amG g0 K P slice metric T)
    {A : E → (slice event.kQ).carrier} {V : Set E} (hV : IsOpen V)
    (hA : Qb (𝓡 3) (𝓡 3) ∞ A V)
    (l7 : MapsTo A V event.aBF) {x : E} (hx : x ∈ V) :
    Tendsto (fun t => aax ((event.aiO.metric t).c7 A) x)
      (𝓝[<] T) (𝓝 (aax (event.ani.c7
        (event.aaA.map ∘ A)) x)) := by
  apply Metric.tendsto_nhds.mpr
  intro eta jh
  have hj (j : ℕ) : ∀ᶠ t in 𝓝[<] T,
      ‖iteratedFDeriv ℝ j ((event.aiO.metric t).c7 A) x -
        iteratedFDeriv ℝ j (event.ani.c7
          (event.aaA.map ∘ A)) x‖ ≤ eta / 2 := by
    have h := Metric.tendsto_nhds.mp
      (wIy event hV hA l7 hx j) (eta / 2) (half_pos jh)
    filter_upwards [h] with t ht
    exact (by simpa only [dist_eq_norm] using ht :
      ‖iteratedFDeriv ℝ j ((event.aiO.metric t).c7 A) x -
        iteratedFDeriv ℝ j (event.ani.c7
          (event.aaA.map ∘ A)) x‖ < eta / 2).le
  filter_upwards [hj 0, hj 1, hj 2] with t h0 h1 h2
  rw [dist_eq_norm]
  apply (flf _ _ x ?_).trans_lt (half_lt_self jh)
  intro j hj
  interval_cases j <;> assumption
end PoincareMT.rH
end
section
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem ppb {g h : RiemannianMetric 3 E}
    (D : aO g) (D' : aO h) (x : E) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (cQ : epsilon ≤ 1 / 200)
    (kq : D.iQ x ≤ 9)
    (acN : ∀ u v : E, D.jW x u v u v =
      g.inner x u u * g.inner x v v - g.inner x u v ^ 2)
    (yJ : ∀ j ≤ 2,
      g.acp (D.aaC (aUL g h) j) x ≤ epsilon) :
    3 ≤ D'.aF x := by
  have d7 (u v : E) : |h.inner x u v - g.inner x u v| ≤
      epsilon * (g.cV x u * g.cV x v) := by
    simpa! only [Nat.add_zero, aO.aaC, aUL,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      ebf D 0 x (yJ 0 (by omega)) ![u, v]
  have afR (v : E) : g.cV x v ^ 2 = g.inner x v v := by
    apply Real.sq_sqrt
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have adH (u v : E) : |D'.jW x u v u v -
      (g.inner x u u * g.inner x v v - g.inner x u v ^ 2)| ≤
        13 * epsilon * (g.inner x u u * g.inner x v v) := by
    have hh := jN1 D D' x hepsilon
      (show epsilon ≤ 1 / 4 by linarith) kq yJ u v u v
    rw [acN] at hh
    have hp : g.cV x u * g.cV x v *
        g.cV x u * g.cV x v = g.inner x u u * g.inner x v v := by
      rw [← afR, ← afR]
      ring
    rw [hp] at hh
    have hcoeff : (9 + 3 : ℝ) * epsilon + 10 * epsilon ^ 2 ≤ 13 * epsilon := by
      nlinarith
    exact hh.trans (mul_le_mul_of_nonneg_right hcoeff (by
      rw [← afR, ← afR]
      positivity))
  apply wG2 D' x
  intro u v huv
  exact ppc D' x hepsilon cQ d7 adH u v huv
end PoincareMT.rH
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.RiemannianMetric
open aOe ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "OC" => Poincare.Topology.czc.TotalSpace
theorem tt1
    {M : Type u} [Qd M] [T3Space M]
    [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    (g : RiemannianMetric 3 M) (D : aO g)
    (hsec : D.bR0) :
    Nonempty (PoincareMT.eKF M) := by
  classical
  by_contra hno
  let := Poincare.Topology.czc.chartedSpace M
  let := Poincare.Topology.czc.isManifold M
  let := Poincare.Topology.czc.t3Space M
  let := Poincare.Topology.czc.compactSpace M
  let := Poincare.Topology.czc.tt2 M hno
  let G := Poincare.Topology.czc.aOU M g
  let DG := G.abj
  let F := Poincare.Topology.czc.tt3 M
  have tt4 : DG.bR0 :=
    Poincare.Topology.czc.tt5
      M g D hsec
  have hinner : ∀ (x : OC M) (v w : Qj (𝓡 3) x),
      G.inner x v w = G.inner (F x)
        (mfderiv (𝓡 3) (𝓡 3) F x v) (mfderiv (𝓡 3) (𝓡 3) F x w) := by
    intro x v w
    exact (Poincare.Topology.czc.tt6 M g x v w).symm
  obtain ⟨p, hpos, hmin, ε, hε, γ, ow, hγ0, hγ1, acW⟩ :=
    G.tt7 F.continuous
      (Poincare.Topology.czc.tt8 M)
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have aMf : Icc (-δ) (1 + δ) ⊆ Ioo (-ε) (1 + ε) := by
    intro t ht
    dsimp [δ] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hq : Qb 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ (Ioo (-ε) (1 + ε)) :=
    fun t ht => (Conjugate.Realization.aVh ow ht).contMDiffWithinAt
  obtain ⟨P, hi, hP, hp⟩ := cen.d2Y G
    (show -δ < 1 + δ by linarith) isOpen_Ioo hq aMf
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-δ) (1 + δ) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have cqJ : G.og γ (Ioo (-δ) (1 + δ)) :=
    fun t ht => ow t (aMf (Ioo_subset_Icc_self ht))
  have j6 : γ 1 = F (γ 0) := by simpa only [hγ0] using hγ1
  have hdet : LinearMap.det (((P 1).inverse.comp
      ((mfderiv (𝓡 3) (𝓡 3) F (γ 0)).comp (P 0))).toLinearMap) < 0 := by
    exact Poincare.Topology.czc.tt9
      (M := M) zero_le_one
      (fun t ht => Conjugate.Realization.aVh ow
        (aMf (hsub ht))) j6
      (fun t ht => hi t (hsub ht)) (fun t ht u => (hP t (hsub ht) u).1)
  apply dOi.ttV DG F hinner hδ cqJ j6
    (by simpa only [hγ0, hγ1] using hpos)
    (by simpa only [hγ0, hγ1] using acW)
    (fun t _ u v hu hv huv => tt4 (γ t) u v hu hv huv)
    P (fun t ht => hi t (hsub ht))
    (fun t ht => hP t (Ioo_subset_Icc_self ht))
    (fun t ht => hp t (hsub ht)) hdet
  simpa only [hγ0, hγ1] using hmin
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT.aO
private lemma tlr
    {n : ℕ} {M : Type u} [Qd M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (x : M) : g.edist x x = 0 := by
  let : Bundle.RiemannianBundle (Qj (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
theorem tls
    {m : ℕ} {M : Type u} [Qd M] [T3Space M]
    [Qo M] [BorelSpace M]
    [Qe (Qa ℝ (Fin (m + 1))) M]
    [Qg (𝓡 (m + 1)) ∞ M] [PreconnectedSpace M]
    {g : RiemannianMetric (m + 1) M} (D : aO g)
    (hm : 0 < m) (hc : mC g) {κ : ℝ} (hκ : 0 ≤ κ)
    (m5 : ∀ x (v : Qj (𝓡 (m + 1)) x),
      -(m : ℝ) * κ * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (hΩ : ∀ j, IsOpen (Ω j)) (amW : Monotone Ω)
    (hcover : (⋃ j, Ω j) = univ) {K : ℕ → ℝ → M → M → ℝ}
    (hK : ∀ j, Dirichlet.ckS D (Ω j) (K j))
    (hmono : ∀ t, 0 < t → ∀ x y, Monotone (fun j => K j t x y))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (x z y : M) :
    aDy K a x y ≤
      aDy K b z y * Real.exp
        (2 * ((m + 1 : ℕ) : ℝ) * Real.log (b / a) +
          2 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * κ) * (b - a) +
          (g.edist x z).toReal ^ 2 / (2 * (b - a))) := by
  obtain ⟨e, he, hlocal⟩ := D.tli hm hc hκ m5
  have hbdd : ∀ t, 0 < t → ∀ p q, BddAbove (range (fun j => K j t p q)) :=
    fun t ht p q => by
      apply D.hy9
        (by omega) hc (k := (m : ℝ) * κ) (by positivity)
        (fun q v => by simpa [mul_assoc] using m5 q v)
        hΩ amW hcover hK hmono ht p q
  let E₀ := Real.exp (2 * ((m + 1 : ℕ) : ℝ) * Real.log (b / a) +
    2 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * κ) * (b - a) +
    (g.edist x z).toReal ^ 2 / (2 * (b - a)))
  have hfinite : ∀ R : ℝ, 1 ≤ R → (g.edist x z).toReal ≤ R →
      aDy K a x y ≤
        aDy K b z y *
          Real.exp (2 * ((m + 1 : ℕ) : ℝ) * Real.log (b / a) +
            2 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * κ) * (b - a) +
            2 * ((m + 1 : ℕ) : ℝ) * e (3 * R) * (b - a) +
            (g.edist x z).toReal ^ 2 / (2 * (b - a))) := by
    intro R hR hdist
    have hxx0 : g.edist x x = 0 := tlr g x
    have hxx : (g.edist x x).toReal = 0 := by rw [hxx0, ENNReal.toReal_zero]
    have hball := g.aEl hc x (6 * R)
    obtain ⟨N, hN⟩ := hball.elim_directed_cover Ω hΩ (by rw [hcover]; exact subset_univ _)
      (fun i j => ⟨max i j, amW (le_max_left _ _), amW (le_max_right _ _)⟩)
    have an4 : {p | (g.edist x p).toReal ≤ 6 * R} ⊆ Ω N := by
      intro p hp
      apply hN
      change g.edist x p ≤ ENNReal.ofReal (6 * R)
      calc
        g.edist x p = ENNReal.ofReal (g.edist x p).toReal :=
          (ENNReal.ofReal_toReal (g.edist_ne_top x p)).symm
        _ ≤ ENNReal.ofReal (6 * R) := ENNReal.ofReal_le_ofReal hp
    obtain ⟨J, hJ⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ y)
    let E := Real.exp (2 * ((m + 1 : ℕ) : ℝ) * Real.log (b / a) +
      2 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * κ) * (b - a) +
      2 * ((m + 1 : ℕ) : ℝ) * e (3 * R) * (b - a) +
      (g.edist x z).toReal ^ 2 / (2 * (b - a)))
    have htail : ∀ᶠ j in atTop, K j a x y ≤ K j b z y * E := by
      refine eventually_atTop.2 ⟨max N J, ?_⟩
      intro j hj
      have hΩj : {p | (g.edist x p).toReal ≤ 6 * R} ⊆ Ω j :=
        an4.trans (amW ((le_max_left N J).trans hj))
      have tlt : {p | (g.edist x p).toReal ≤ 2 * (3 * R)} ⊆ Ω j := by
        intro p hp
        apply hΩj
        simpa only [show 2 * (3 * R) = 6 * R by ring] using hp
      have hyj : y ∈ Ω j := amW ((le_max_right N J).trans hj) hJ
      have tlu : (g.edist x x).toReal ≤ 6 * R := by rw [hxx]; positivity
      obtain ⟨γ, hγ, hγ0, hγ1, kS2, oM⟩ :=
        g.jmT hc x x z (by rw [hxx]; positivity) hdist
      have hγΩ : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Ω j := by
        intro s hs
        apply hΩj
        have h3 := kS2 s hs
        exact h3.trans (by nlinarith [hR])
      have hu : Qb (𝓘(ℝ, ℝ).prod (𝓡 (m + 1))) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => K j p.1 p.2 y) (Ioi 0 ×ˢ Ω j) := by
        intro p hp
        have hs := (hK j).smooth.contMDiffAt (x := ((p.2, y), p.1))
          ((((hΩ j).prod (hΩ j)).prod isOpen_Ioi).mem_nhds ⟨⟨hp.2, hyj⟩, hp.1⟩)
        have hc' := hs.comp p
          ((contMDiffAt_snd.prodMk contMDiffAt_const).prodMk contMDiffAt_fst)
        exact hc'.contMDiffWithinAt
      let f : ℝ × M → ℝ := fun p => Real.log (K j p.1 p.2 y)
      have hbound : ∀ t, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1,
          g.inner (γ s) (D.gradient (fun q => f (t, q)) (γ s))
              (D.gradient (fun q => f (t, q)) (γ s)) -
            2 * deriv (fun r => f (r, γ s)) t ≤
          4 * ((m + 1 : ℕ) : ℝ) / t +
            4 * ((m + 1 : ℕ) : ℝ) * (e (3 * R) + (m : ℝ) * κ) := by
        intro t ht s hs
        have hq := hlocal x (3 * R) (by positivity) (Ω j) (hΩ j) tlt
          (fun p => K j p.1 p.2 y) hu
          (fun r hr q hq => (hK j).positive r hr q hq y hyj)
          (fun r hr q hq => (hK j).aKK_equation r hr q hq y)
          t ht (γ s)
        have hq' := hq (kS2 s hs)
        simpa only [f] using hq'
      have hf : Qb (𝓘(ℝ, ℝ).prod (𝓡 (m + 1))) 𝓘(ℝ, ℝ) ∞ f
          (Ioi 0 ×ˢ Ω j) := by
        intro p hp
        exact (gpY
          (hu.contMDiffAt ((isOpen_Ioi.prod (hΩ j)).mem_nhds hp))
          ((hK j).positive p.1 hp.1 p.2 hp.2 y hyj)).contMDiffWithinAt
      have hlog := D.n8x (hΩ j)
        hf
        hγ hγΩ (c := 2 * ((m + 1 : ℕ) : ℝ))
        (B := 2 * ((m + 1 : ℕ) : ℝ) * (e (3 * R) + (m : ℝ) * κ))
        (L := (g.edist x z).toReal)
        (fun t ht s hs => by
          have hb := hbound t ht s hs
          convert hb using 1 <;> ring)
        (fun s hs => (oM s (Ioo_subset_Icc_self hs)).le) ha hab
      rw [hγ0, hγ1] at hlog
      have tlv : Real.log (K j a x y) ≤ Real.log (K j b z y) +
          (2 * ((m + 1 : ℕ) : ℝ) * Real.log (b / a) +
            2 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * κ) * (b - a) +
            2 * ((m + 1 : ℕ) : ℝ) * e (3 * R) * (b - a) +
            (g.edist x z).toReal ^ 2 / (2 * (b - a))) := by
        dsimp [f] at hlog
        convert hlog using 1 <;> ring
      have hh := Real.exp_le_exp.mpr tlv
      have kS3 : (g.edist x z).toReal ≤ 6 * R := by
        have hz := kS2 1 (by simp)
        rw [hγ1] at hz
        exact hz.trans (by nlinarith [hR])
      rw [Real.exp_add, Real.exp_log ((hK j).positive a ha x
        (hΩj tlu) y hyj), Real.exp_log ((hK j).positive b (ha.trans hab) z
        (hΩj kS3) y hyj)] at hh
      simpa only [E] using hh
    exact le_of_tendsto_of_tendsto (b40.eo0 hmono hbdd ha x y)
      ((b40.eo0 hmono hbdd (ha.trans hab) z y).mul_const E)
      htail
  have hR0 : 1 ≤ max 1 ((g.edist x z).toReal) := le_max_left _ _
  have hDe : (g.edist x z).toReal ≤ max 1 ((g.edist x z).toReal) := le_max_right _ _
  have h3 : Tendsto (fun R : ℝ => e (3 * R)) atTop (𝓝 0) := by
    apply he.comp
    refine tendsto_atTop.2 ?_
    intro C
    filter_upwards [eventually_ge_atTop (max 0 (C / 3))] with R hR
    have hR' : 0 ≤ R := (le_max_left 0 (C / 3)).trans hR
    by_cases hC : C ≤ 0
    · linarith
    · have hCpos : 0 < C := lt_of_not_ge hC
      have hCr : C / 3 ≤ R := (le_max_right 0 (C / 3)).trans hR
      nlinarith
  have hcoef : Tendsto (fun R : ℝ =>
      2 * ((m + 1 : ℕ) : ℝ) * e (3 * R) * (b - a)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul h3).mul tendsto_const_nhds)
  have harg : Tendsto (fun R : ℝ =>
      2 * ((m + 1 : ℕ) : ℝ) * Real.log (b / a) +
          2 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * κ) * (b - a) +
          2 * ((m + 1 : ℕ) : ℝ) * e (3 * R) * (b - a) +
          (g.edist x z).toReal ^ 2 / (2 * (b - a))) atTop
      (𝓝 (2 * ((m + 1 : ℕ) : ℝ) * Real.log (b / a) +
          2 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * κ) * (b - a) +
          (g.edist x z).toReal ^ 2 / (2 * (b - a)))) := by
    let c1 : ℝ := 2 * ((m + 1 : ℕ) : ℝ) * Real.log (b / a)
    let c2 : ℝ := 2 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * κ) * (b - a)
    let c3 : ℝ := (g.edist x z).toReal ^ 2 / (2 * (b - a))
    have kS4 :
        Tendsto (fun R : ℝ => c1 + (c2 + 2 * ((m + 1 : ℕ) : ℝ) * e (3 * R) * (b - a)) + c3)
          atTop (𝓝 (c1 + c2 + c3)) := by
      convert ((hcoef.const_add c2).const_add c1).add
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => c3) atTop (𝓝 c3)) using 1
      simp only [add_zero, add_assoc]
    simpa only [c1, c2, c3, add_assoc] using kS4
  have hE : Tendsto (fun R : ℝ =>
      aDy K b z y * Real.exp
        (2 * ((m + 1 : ℕ) : ℝ) * Real.log (b / a) +
          2 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * κ) * (b - a) +
          2 * ((m + 1 : ℕ) : ℝ) * e (3 * R) * (b - a) +
          (g.edist x z).toReal ^ 2 / (2 * (b - a)))) atTop
      (𝓝 (aDy K b z y * E₀)) := by
    apply tendsto_const_nhds.mul
    apply Real.continuous_exp.continuousAt.tendsto.comp harg
  exact ge_of_tendsto hE (eventually_atTop.2 ⟨max 1 ((g.edist x z).toReal),
    fun R hR => hfinite R (hR0.trans hR) (hDe.trans hR)⟩)
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.aO
theorem tiO
    {n : ℕ} {M : Type u} [Qd M] [T3Space M]
    [Qo M] [BorelSpace M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    [PreconnectedSpace M] {g : RiemannianMetric n M}
    (D : aO g) (hn : 0 < n) (hc : mC g)
    {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qj (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    (O : M) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ Ω : ℕ → Set M,
      (∀ j, IsOpen (Ω j)) → Monotone Ω → (⋃ j, Ω j) = univ →
      ∀ K : ℕ → ℝ → M → M → ℝ,
        (∀ j, Dirichlet.ckS D (Ω j) (K j)) →
        (∀ t, 0 < t → ∀ x y, Monotone (fun j => K j t x y)) →
        ∀ a b : ℝ, 0 < a → a < b → ∀ x z : M,
          (g.edist O x).toReal ≤ R → (g.edist O z).toReal ≤ R → ∀ y,
          aDy K a x y ≤ aDy K b z y *
            Real.exp (2 * (n : ℝ) * Real.log (b / a) + C * (b - a) +
              (g.edist x z).toReal ^ 2 / (2 * (b - a))) := by
  obtain ⟨C, hC, hH⟩ :=
    D.n8w hn hc hk m5 O hR
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ amW hcover K hK hmono a b ha hab x z hx hz y
  have hbdd : ∀ t, 0 < t → ∀ p q, BddAbove (range (fun j => K j t p q)) :=
    fun t ht p q => D.hy9
      hn hc hk m5 hΩ amW hcover hK hmono ht p q
  have hD3 := g.aEl hc O (15 * R)
  obtain ⟨N, hN⟩ := hD3.elim_directed_cover Ω hΩ (by rw [hcover]; exact subset_univ _)
    (fun i j => ⟨max i j, amW (le_max_left _ _), amW (le_max_right _ _)⟩)
  have an4 : {p | (g.edist O p).toReal ≤ 15 * R} ⊆ Ω N := by
    intro p hp
    apply hN
    change g.edist O p ≤ ENNReal.ofReal (15 * R)
    calc
      g.edist O p = ENNReal.ofReal (g.edist O p).toReal :=
        (ENNReal.ofReal_toReal (g.edist_ne_top O p)).symm
      _ ≤ ENNReal.ofReal (15 * R) := ENNReal.ofReal_le_ofReal hp
  obtain ⟨J, hJ⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ y)
  let E := Real.exp (2 * (n : ℝ) * Real.log (b / a) + C * (b - a) +
    (g.edist x z).toReal ^ 2 / (2 * (b - a)))
  have htail : ∀ᶠ j in atTop, K j a x y ≤ K j b z y * E := by
    refine eventually_atTop.2 ⟨max N J, ?_⟩
    intro j hj
    have hΩj : {p | (g.edist O p).toReal ≤ 15 * R} ⊆ Ω j :=
      an4.trans (amW ((le_max_left N J).trans hj))
    have hyj : y ∈ Ω j := amW ((le_max_right N J).trans hj) hJ
    have hu : Qb (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => K j p.1 p.2 y) (Ioi 0 ×ˢ Ω j) := by
      intro p hp
      have hs := (hK j).smooth.contMDiffAt (x := ((p.2, y), p.1))
        ((((hΩ j).prod (hΩ j)).prod isOpen_Ioi).mem_nhds ⟨⟨hp.2, hyj⟩, hp.1⟩)
      have hc := hs.comp p
        ((contMDiffAt_snd.prodMk contMDiffAt_const).prodMk contMDiffAt_fst)
      exact hc.contMDiffWithinAt
    exact hH (Ω j) (hΩ j) hΩj (fun p : ℝ × M => K j p.1 p.2 y) hu
      (fun s hs p hp => (hK j).positive s hs p hp y hyj)
      (fun s hs p hp => (hK j).aKK_equation s hs p hp y)
      a b ha hab x z hx hz
  exact le_of_tendsto_of_tendsto (b40.eo0 hmono hbdd ha x y)
    ((b40.eo0 hmono hbdd (ha.trans hab) z y).mul_const E)
    htail
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aO
theorem dlb
    {n : ℕ} [NeZero n] {M : Type u} [Qd M] [T3Space M]
    [Qo M] [BorelSpace M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB n (Ω j))
    (amW : Monotone Ω) {t : ℝ} (ht : 0 < t) (x y : M) :
    Monotone (fun j => Dirichlet.aC1 D (S j) t x y) := by
  intro i j hij
  change Dirichlet.aC1 D (S i) t x y ≤
    Dirichlet.aC1 D (S j) t x y
  have hKi := Dirichlet.crM D (S i)
  have hKj := Dirichlet.crM D (S j)
  by_cases hx : x ∈ Ω i
  · by_cases hy : y ∈ Ω i
    · simp only [Dirichlet.cfb D (S i) ht,
        Dirichlet.cfb D (S j) ht]
      exact Dirichlet.tlK D (S i) (S j)
        (amW hij) t ht x y hx hy
    · rw [hKi.d4F t ht x y (Or.inr hy)]
      exact hKj.nonneg t ht x y
  · rw [hKi.d4F t ht x y (Or.inl hx)]
    exact hKj.nonneg t ht x y
theorem tiw
    {n : ℕ} {M : Type u} [Qd M] [T3Space M]
    [Qo M] [BorelSpace M]
    [Qe (Qa ℝ (Fin (n + 1))) M]
    [Qg (𝓡 (n + 1)) ∞ M]
    [PreconnectedSpace M] [NoncompactSpace M]
    {g : RiemannianMetric (n + 1) M} (D : aO g) :
    ∃ (Ω : ℕ → Set M) (S : ∀ j, Poincare.Manifold.auB (n + 1) (Ω j)),
      (∀ j, closure (Ω j) ⊆ Ω (j + 1)) ∧ (⋃ j, Ω j) = univ ∧
      (∀ j, Dirichlet.ckS D (Ω j)
        (Dirichlet.aC1 D (S j))) ∧
      (∀ t, 0 < t → ∀ x y,
        Monotone (fun j => Dirichlet.aC1 D (S j) t x y)) := by
  classical
  let : SecondCountableTopology M := g.secondCountableTopology
  obtain ⟨Ω, hΩ, ake, hcover⟩ :=
    Poincare.Manifold.spm (n := n) (M := M)
  let S := fun j => (hΩ j).some
  refine ⟨Ω, S, ake, hcover,
    fun j => Dirichlet.crM D (S j), ?_⟩
  have amW : Monotone Ω := monotone_nat_of_le_succ fun j =>
    subset_closure.trans (ake j)
  exact fun _ ht x y => D.dlb S amW ht x y
section Bounds
variable {n : ℕ} [NeZero n] {M : Type u} [Qd M] [T3Space M]
  [Qo M] [BorelSpace M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [PreconnectedSpace M] {g : RiemannianMetric n M}
theorem eKa
    (D : aO g) (hn : 0 < n) (hc : mC g)
    {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qj (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB n (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    BddAbove (range (fun j => Dirichlet.aC1 D (S j) t x y)) :=
  D.hy9 hn hc hk m5
    (fun j => (S j).isOpen) amW hcover
    (fun j => Dirichlet.crM D (S j))
    (fun _ ht x y => D.dlb S amW ht x y)
    ht x y
open Poincare.Analysis.Dirichlet.Kernel
end Bounds
end PoincareMT.aO
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Manifold
namespace PoincareMT.q6
variable {E : Type*} [Qi E] [Qm ℝ E]
variable {P : Type*} [Qi P] [Qm ℝ P]
private def c7Q (G : P → E →L[ℝ] E →L[ℝ] ℝ) (u : P → E)
    (q lambda : P → ℝ) (rho c : ℝ) (d e v p : P) : ℝ :=
  fderiv ℝ q p v + 2 * c / (lambda p * (rho ^ 2 + q p)) *
    G p (fderiv ℝ q p d • fderiv ℝ u p d + fderiv ℝ q p e • fderiv ℝ u p e)
      (fderiv ℝ u p v)
private theorem sQQ
    {G : P → E →L[ℝ] E →L[ℝ] ℝ} {u : P → E} {q lambda : P → ℝ}
    {rho c : ℝ} {p : P} (d e v : P)
    (hG : Qk ℝ ∞ G p) (hu : Qk ℝ ∞ u p)
    (hq : Qk ℝ ∞ q p) (hl : Qk ℝ ∞ lambda p)
    (hden : lambda p * (rho ^ 2 + q p) ≠ 0) :
    Qk ℝ ∞ (c7Q G u q lambda rho c d e v) p := by
  have hdu (w : P) : Qk ℝ ∞ (fun r => fderiv ℝ u r w) p :=
    (hu.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hdq (w : P) : Qk ℝ ∞ (fun r => fderiv ℝ q r w) p :=
    (hq.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hW := ((hdq d).smul (hdu d)).add ((hdq e).smul (hdu e))
  exact (hdq v).add ((contDiffAt_const.div
    (hl.mul (contDiffAt_const.add hq)) hden).mul
      ((hG.clm_apply hW).clm_apply (hdu v)))
private theorem sQR
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : P → E}
    {G : P → E →L[ℝ] E →L[ℝ] ℝ} {q lambda : P → ℝ}
    {O : Set P} {p : P} (hO : IsOpen O) (hp : p ∈ O) (d e : P)
    (hu : Qh ℝ ∞ u O) (hG : Qh ℝ ∞ G O)
    (hq : Qh ℝ ∞ q O) (hl : Qh ℝ ∞ lambda O)
    (hΓ : ∀ r ∈ O, Qk ℝ ∞ Γ (u r))
    (lV : ∀ r ∈ O, ∀ v : P, ∀ b c : E,
      fderiv ℝ (fun s => G s b c) r v =
        G r (Γ (u r) (fderiv ℝ u r v) b) c +
          G r b (Γ (u r) (fderiv ℝ u r v) c))
    (hsym : ∀ b c : E, G p b c = G p c b) (hpos : ∀ b : E, 0 ≤ G p b b)
    (kMz : ∀ r ∈ O, ∀ b c, Γ (u r) b c = Γ (u r) c b)
    (zQ : ∀ r ∈ O, c7R G u d e r = lambda r * q r)
    (hql : ∀ r ∈ O, 0 ≤ q r ∧ 1 / 4 ≤ lambda r ∧ lambda r ≤ 4)
    (kMA : (fderiv ℝ lambda p d) ^ 2 + (fderiv ℝ lambda p e) ^ 2 ≤ 256)
    (kMB : fderiv ℝ (fun r => fderiv ℝ lambda r d) p d +
      fderiv ℝ (fun r => fderiv ℝ lambda r e) p e ≤ 64)
    {rho c K : ℝ} (jD : 0 < rho) (hc : 0 ≤ c) (hc' : c ≤ 1 / 32) (hK : 0 ≤ K)
    (heq : ∀ r ∈ O,
      ah8.aco Γ u
        (fun s => (rho ^ 2 + q s) ^ c • fderiv ℝ u s d) d r +
      ah8.aco Γ u
        (fun s => (rho ^ 2 + q s) ^ c • fderiv ℝ u s e) e r = 0)
    (kq : -K * (lambda p * q p) ^ 2 ≤
      2 * (G p (ah8.aWd Γ (u p)
          (fderiv ℝ u p e) (fderiv ℝ u p d) (fderiv ℝ u p e)) (fderiv ℝ u p d) +
        G p (ah8.aWd Γ (u p)
          (fderiv ℝ u p d) (fderiv ℝ u p e) (fderiv ℝ u p d)) (fderiv ℝ u p e))) :
    -(4 * K) * (q p) ^ 2 - 164256 * q p ≤
      fderiv ℝ (c7Q G u q lambda rho c d e d) p d +
        fderiv ℝ (c7Q G u q lambda rho c d e e) p e := by
  let a := fderiv ℝ u p d
  let b := fderiv ℝ u p e
  let H := fun v w => ah8.aco Γ u
    (fun r => fderiv ℝ u r v) w p
  let T := H d d + H e e
  let S := G p (H d d) (H d d) + G p (H d e) (H d e) +
    G p (H e d) (H e d) + G p (H e e) (H e e)
  let X := fderiv ℝ (c7R G u d e) p d
  let Y := fderiv ℝ (c7R G u d e) p e
  have hup := hu.contDiffAt (hO.mem_nhds hp)
  have hgp := hG.contDiffAt (hO.mem_nhds hp)
  have hqp := hq.contDiffAt (hO.mem_nhds hp)
  have hlp := hl.contDiffAt (hO.mem_nhds hp)
  have hden (r : P) (hr : r ∈ O) : 0 < rho ^ 2 + q r := by
    have hqr := (hql r hr).1
    positivity
  have bsA (r : P) (hr : r ∈ O) : 0 < lambda r := by linarith [(hql r hr).2.1]
  have hde (r : P) (hr : r ∈ O) (v : P) :
      fderiv ℝ (c7R G u d e) r v =
        lambda r * fderiv ℝ q r v + q r * fderiv ℝ lambda r v := by
    have hev : c7R G u d e =ᶠ[𝓝 r]
        (fun s => lambda s * q s) :=
      Filter.Eventually.mono (hO.mem_nhds hr) fun s hs => zQ s hs
    rw [hev.fderiv_eq, fderiv_fun_mul
      ((hl.contDiffAt (hO.mem_nhds hr)).differentiableAt (by simp))
      ((hq.contDiffAt (hO.mem_nhds hr)).differentiableAt (by simp))]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have ht (r : P) (hr : r ∈ O) := nUx Γ u d e
    ((hq.contDiffAt (hO.mem_nhds hr)).differentiableAt (by simp))
    ((hu.contDiffAt (hO.mem_nhds hr)).of_le (WithTop.coe_le_coe.mpr le_top))
    (hden r hr) (heq r hr)
  have hfeq (v : P) : gng Γ G u d e v =ᶠ[𝓝 p]
      (fun r => lambda r * c7Q G u q lambda rho c d e v r +
        q r * fderiv ℝ lambda r v) := by
    filter_upwards [hO.mem_nhds hp] with r hr
    change fderiv ℝ (c7R G u d e) r v -
      2 * G r (ah8.aco Γ u
        (fun s => fderiv ℝ u s d) d r + ah8.aco Γ u
        (fun s => fderiv ℝ u s e) e r) (fderiv ℝ u r v) = _
    rw [hde r hr v, ht r hr]
    simp only [c7Q, map_smul, smul_apply, smul_eq_mul]
    field_simp [(bsA r hr).ne', (hden r hr).ne']
    ring
  have hfd (v : P) : fderiv ℝ (gng Γ G u d e v) p v =
      lambda p * fderiv ℝ (c7Q G u q lambda rho c d e v) p v +
      fderiv ℝ lambda p v * c7Q G u q lambda rho c d e v p +
      q p * fderiv ℝ (fun r => fderiv ℝ lambda r v) p v +
      fderiv ℝ q p v * fderiv ℝ lambda p v := by
    have hld := hlp.differentiableAt (by simp)
    have hqd := hqp.differentiableAt (by simp)
    have hdd := ((hlp.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := v))).differentiableAt (by simp)
    have hF := (sQQ (c := c) d e v hgp hup hqp hlp
      (mul_ne_zero (bsA p hp).ne' (hden p hp).ne')).differentiableAt (by simp)
    rw [(hfeq v).fderiv_eq]
    change fderiv ℝ ((lambda * c7Q G u q lambda rho c d e v) +
      (q * fun r => fderiv ℝ lambda r v)) p v = _
    rw [fderiv_add (hld.mul hF) (hqd.mul hdd), fderiv_mul hld hF, fderiv_mul hqd hdd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hS : 0 ≤ S :=
    add_nonneg (add_nonneg (add_nonneg (hpos _) (hpos _)) (hpos _)) (hpos _)
  have hX := nVw d e d hup
    (hgp.differentiableAt (by simp)) (lV p hp) hsym
  have hY := nVw d e e hup
    (hgp.differentiableAt (by simp)) (lV p hp) hsym
  have htrace : G p a a + G p b b = lambda p * q p := zQ p hp
  have oR : X ^ 2 + Y ^ 2 ≤ 4 * lambda p * q p * S := by
    have h0 := kMC (G p) hpos hsym a b (H d d) (H e d)
    have h1 := kMC (G p) hpos hsym a b (H d e) (H e e)
    rw [show 4 * lambda p * q p * S = 4 * (lambda p * q p) * S by ring, ← htrace]
    dsimp only [X, Y, S, a, b, H] at h0 h1 ⊢
    rw [hX, hY]
    nlinarith only [h0, h1]
  have habs := sQS (G p) a b T hpos hsym
    (x := fderiv ℝ q p d) (y := fderiv ℝ q p e)
    (hql p hp).2.1 (hql p hp).2.2 (hql p hp).1 hS htrace oR
    (by dsimp only [X]; linarith only [hde p hp d])
    (by dsimp only [Y]; linarith only [hde p hp e]) kMA jD hc hc'
    (by exact ht p hp)
  have hb := sQT hO hp d e hu hG hΓ lV hsym kMz
  dsimp only at hb
  rw [hfd d, hfd e] at hb
  have mD :
      fderiv ℝ lambda p d * c7Q G u q lambda rho c d e d p +
      fderiv ℝ lambda p e * c7Q G u q lambda rho c d e e p +
      fderiv ℝ q p d * fderiv ℝ lambda p d +
      fderiv ℝ q p e * fderiv ℝ lambda p e =
      2 * (fderiv ℝ lambda p d * fderiv ℝ q p d +
        fderiv ℝ lambda p e * fderiv ℝ q p e) +
      2 * c / (lambda p * (rho ^ 2 + q p)) * G p
        (fderiv ℝ lambda p d • a + fderiv ℝ lambda p e • b)
        (fderiv ℝ q p d • a + fderiv ℝ q p e • b) := by
    simp only [c7Q, a, b, map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul]
    rw [hsym (fderiv ℝ u p e) (fderiv ℝ u p d)]
    ring
  have nW : -(K * lambda p ^ 2 * (q p) ^ 2) - 41064 * q p ≤
      lambda p * (fderiv ℝ (c7Q G u q lambda rho c d e d) p d +
        fderiv ℝ (c7Q G u q lambda rho c d e e) p e) := by
    have ab7 := mul_le_mul_of_nonneg_left kMB (hql p hp).1
    change _ = 2 * S + _ - 2 * G p T T at hb
    nlinarith only [hb, habs, mD, kq, ab7]
  apply (mul_le_mul_iff_right₀ (bsA p hp)).mp
  apply le_trans _ nW
  have h0 := mul_le_mul_of_nonneg_right (hql p hp).2.2
    (mul_nonneg (mul_nonneg hK (bsA p hp).le) (sq_nonneg (q p)))
  have h1 := mul_le_mul_of_nonneg_right (hql p hp).2.1 (hql p hp).1
  nlinarith only [h0, h1]
private theorem jik
    (D : _root_.PoincareMT.aO (RiemannianMetric.aFI 2)) (q : aW → ℝ)
    (p : aW) :
    D.gradient q p = ∑ i : Fin 2, fderiv ℝ q p (EuclideanSpace.basisFun (Fin 2) ℝ i) •
      EuclideanSpace.basisFun (Fin 2) ℝ i := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (D.gradient q p)
  have hc (i : Fin 2) : (EuclideanSpace.basisFun (Fin 2) ℝ).repr
      (D.gradient q p) i = fderiv ℝ q p (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    rw [OrthonormalBasis.repr_apply_apply, real_inner_comm]
    change (RiemannianMetric.aFI 2).inner p (D.gradient q p)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) = _
    rw [D.aha]
    simp +instances only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    rfl
  simpa only [hc] using h.symm
variable {n : ℕ} {M : Type*} [Qd M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
private theorem sQU (g : RiemannianMetric n M)
    {φ : aW → M} (hφ : ContMDiff (𝓡 2) (𝓡 n) ∞ φ) :
    ContDiff (F := aW →L[ℝ] aW →L[ℝ] ℝ) ℝ ∞
      (fun z : aW => aGB (n := 2) g φ z) := by
  refine (contDiff_clm_apply_iff (E := aW) (F := aW →L[ℝ] ℝ)
    (f := fun z : aW => aGB (n := 2) g φ z)).mpr ?_
  intro v
  refine (contDiff_clm_apply_iff (E := aW) (F := ℝ)
    (f := fun z : aW => aGB (n := 2) g φ z v)).mpr ?_
  intro w
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have heq : (fun z => aGB g φ z v w) =
      (fun z => ∑ i : Fin 2, ∑ j : Fin 2,
        (b.repr v i) * (b.repr w j) * xZ g φ z i j) := by
    funext z
    conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    simp only [bEG, xZ, b]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  erw [heq]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    contDiff_const.mul (cOQ g hφ i j)
private def fEr
    (T : aW → aW →L[ℝ] aW →L[ℝ] ℝ)
    (q lambda : aW → ℝ) (rho c : ℝ) (z : aW) :
    aW →L[ℝ] aW →L[ℝ] ℝ :=
  let I : aW →L[ℝ] aW →L[ℝ] ℝ := innerSL ℝ
  I + (2 * c / (lambda z * (rho ^ 2 + q z))) • T z
private theorem sQV
    (T : aW → aW →L[ℝ] aW →L[ℝ] ℝ)
    (q lambda : aW → ℝ) {rho c : ℝ} (z v : aW)
    (hT : ∀ w, 0 ≤ T z w w) (hsym : ∀ w y, T z w y = T z y w)
    (hl : 0 < lambda z) (jD : 0 < rho) (hc : 0 ≤ c) (hc' : c ≤ 1 / 2)
    (htrace : T z (EuclideanSpace.basisFun (Fin 2) ℝ 0)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      T z (EuclideanSpace.basisFun (Fin 2) ℝ 1) (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      lambda z * q z) :
    ‖v‖ ^ 2 ≤ fEr T q lambda rho c z v v ∧
      fEr T q lambda rho c z v v ≤ 2 * ‖v‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have jg : 0 < lambda z * rho ^ 2 := mul_pos hl (sq_pos_of_pos jD)
  obtain ⟨hlo, hhi⟩ := sQW (T z) (b 0) (b 1)
    hT hsym (Real.sqrt_pos.mpr jg) hc (b.repr v 0) (b.repr v 1)
  have hv : b.repr v 0 • b 0 + b.repr v 1 • b 1 = v := by
    simpa only [Fin.sum_univ_two] using b.sum_repr v
  have hn : (b.repr v 0) ^ 2 + (b.repr v 1) ^ 2 = ‖v‖ ^ 2 := by
    simpa only [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      using b.sum_sq_norm_inner_right v
  have heq : g9x (T z) (b 0) (b 1)
      (Real.sqrt (lambda z * rho ^ 2)) c (b.repr v 0) (b.repr v 1) =
      fEr T q lambda rho c z v v := by
    rw [g9x, Real.sq_sqrt jg.le, hv, hn]
    change ‖v‖ ^ 2 + 2 * c / (lambda z * rho ^ 2 + T z (b 0) (b 0) +
      T z (b 1) (b 1)) * T z v v = inner ℝ v v +
        2 * c / (lambda z * (rho ^ 2 + q z)) * T z v v
    rw [real_inner_self_eq_norm_sq, add_assoc, htrace]
    congr 3; ring
  rw [heq, hn] at hlo hhi
  refine ⟨hlo, hhi.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖v‖)
private theorem sQX
    {g : RiemannianMetric n M} (D : _root_.PoincareMT.aO g)
    {B : ℝ} (hB : 0 ≤ B)
    (kq : ∀ x (v w : TangentSpace (𝓡 n) x),
      -B * g.inner x v v * g.inner x w w ≤ D.jW x v w w v)
    {φ : aW → M} {q lambda : aW → ℝ} {O : Set aW}
    {p : aW} (hO : IsOpen O) (hp : p ∈ O)
    (hφ : ContMDiff (𝓡 2) (𝓡 n) ∞ φ) (hq : ContDiff ℝ ∞ q)
    (hl : ContDiff ℝ ∞ lambda)
    (zQ : ∀ r ∈ O, 2 * agl g φ r = lambda r * q r)
    (hql : ∀ r ∈ O, 0 ≤ q r ∧ 1 / 4 ≤ lambda r ∧ lambda r ≤ 4)
    (kMA : (fderiv ℝ lambda p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ^ 2 +
      (fderiv ℝ lambda p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ^ 2 ≤ 256)
    (kMB : ∑ i : Fin 2, fderiv ℝ (fun r =>
      fderiv ℝ lambda r (EuclideanSpace.basisFun (Fin 2) ℝ i)) p
        (EuclideanSpace.basisFun (Fin 2) ℝ i) ≤ 64)
    {rho c : ℝ} (jD : 0 < rho) (hc : 0 ≤ c) (hc' : c ≤ 1 / 32)
    (heq : ∀ b : M, ∀ r ∈ O, φ r ∈ (extChartAt (𝓡 n) b).source →
      let u := extChartAt (𝓡 n) b ∘ φ
      let Γ := abq.aaZ
        (g.c7 (extChartAt (𝓡 n) b).symm)
      ∑ i : Fin 2, ah8.aco Γ u
        (fun s => (rho ^ 2 + q s) ^ c •
          fderiv ℝ u s (EuclideanSpace.basisFun (Fin 2) ℝ i))
            (EuclideanSpace.basisFun (Fin 2) ℝ i) r = 0) :
    let T : aW → aW →L[ℝ] aW →L[ℝ] ℝ :=
      fun r => aGB (n := 2) g φ r
    let D₀ := (RiemannianMetric.aFI 2).a6k;
    -(4 * B) * (q p) ^ 2 - 164256 * q p ≤ ∑ i : Fin 2,
      fderiv ℝ (fun r => fEr T q lambda rho c r (D₀.gradient q r)
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) p
          (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  dsimp only
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let c₀ := extChartAt (𝓡 n) (φ p)
  let u := c₀ ∘ φ
  let G := g.c7 c₀.symm
  let Γ := abq.aaZ G
  let U := O ∩ φ ⁻¹' c₀.source
  let T : aW → aW →L[ℝ] aW →L[ℝ] ℝ :=
    fun r => aGB (n := 2) g φ r
  let D₀ := (RiemannianMetric.aFI 2).a6k
  have hU : IsOpen U := hO.inter
    (hφ.continuous.isOpen_preimage _ (isOpen_extChartAt_source _))
  have hpU : p ∈ U := ⟨hp, mem_extChartAt_source _⟩
  have lC (r : aW) (hr : r ∈ U) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ c₀ (φ r) :=
    contMDiffAt_extChartAt' (by simpa only [Set.mem_preimage, c₀, extChartAt_source] using hr.2)
  have hu : ContDiffOn ℝ ∞ u U := fun r hr =>
    (contMDiffAt_iff_contDiffAt.mp ((lC r hr).comp r (hφ r))).contDiffWithinAt
  have hdu (r : aW) (hr : r ∈ U) (v : aW) :
      fderiv ℝ u r v = mfderiv (𝓡 n) (𝓡 n) c₀ (φ r)
        (mfderiv (𝓡 2) (𝓡 n) φ r v) := by
    have h := mfderiv_comp r ((lC r hr).mdifferentiableAt (by simp))
      ((hφ r).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact congrArg (fun L => L v) h
  have hpair (r : aW) (hr : r ∈ U) (v w : aW) :
      G (u r) (fderiv ℝ u r v) (fderiv ℝ u r w) = T r v w := by
    rw [hdu r hr v, hdu r hr w]
    exact aRH.c7J g (φ p) hr.2 _ _
  have hG (r : aW) (hr : r ∈ U) : ContDiffAt ℝ ∞ G (u r) :=
    (g.apf (φ p)).contDiffAt
      ((isOpen_extChartAt_target (φ p)).mem_nhds (c₀.map_source hr.2))
  have hΓ (r : aW) (hr : r ∈ U) : ContDiffAt ℝ ∞ Γ (u r) :=
    abq.aOg (hG r hr)
      (g.aDh (φ p) (c₀.map_source hr.2))
  have hGu : ContDiffOn ℝ ∞ (fun r => G (u r)) U := fun r hr =>
    ((hG r hr).comp r (hu.contDiffAt (hU.mem_nhds hr))).contDiffWithinAt
  have lV (r : aW) (hr : r ∈ U) (v : aW)
      (y z : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fun s => G (u s) y z) r v =
        G (u r) (Γ (u r) (fderiv ℝ u r v) y) z +
          G (u r) y (Γ (u r) (fderiv ℝ u r v) z) := by
    have hd₀ := ((hG r hr).differentiableAt (by simp)).hasFDerivAt.comp r
      ((hu.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt
    have hd := (hd₀.clm_apply (hasFDerivAt_const y r)).clm_apply (hasFDerivAt_const z r)
    dsimp only [Function.comp_def] at hd
    rw [hd.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add]
    exact aRH.cYl g (φ p)
      (c₀.map_source hr.2) _ _ _
  have hnonneg (w : EuclideanSpace ℝ (Fin n)) : 0 ≤ G (u p) w w := by
    change 0 ≤ g.inner _ (mfderiv (𝓡 n) (𝓡 n) c₀.symm (u p) w)
      (mfderiv (𝓡 n) (𝓡 n) c₀.symm (u p) w)
    by_cases hw : mfderiv (𝓡 n) (𝓡 n) c₀.symm (u p) w = 0
    · simp [hw]
    · exact (g.pos _ _ hw).le
  have htrace (r : aW) (hr : r ∈ U) :
      c7R (fun s => G (u s)) u (b 0) (b 1) r = lambda r * q r := by
    rw [c7R, hpair r hr, hpair r hr, ← zQ r hr.1]
    simp only [agl, Matrix.trace_fin_two, xZ, T, b]
    change g.inner _ (mfderiv (𝓡 2) (𝓡 n) φ r (b 0))
      (mfderiv (𝓡 2) (𝓡 n) φ r (b 0)) +
      g.inner _ (mfderiv (𝓡 2) (𝓡 n) φ r (b 1))
        (mfderiv (𝓡 2) (𝓡 n) φ r (b 1)) = _
    ring
  have hR (v w : aW) : G (u p)
      (ah8.aWd Γ (u p) (fderiv ℝ u p v)
        (fderiv ℝ u p w) (fderiv ℝ u p v)) (fderiv ℝ u p w) =
      D.jW (φ p) (mfderiv (𝓡 2) (𝓡 n) φ p v)
        (mfderiv (𝓡 2) (𝓡 n) φ p w) (mfderiv (𝓡 2) (𝓡 n) φ p w)
        (mfderiv (𝓡 2) (𝓡 n) φ p v) := by
    rw [← abq.dxM
      ((hΓ p hpU).differentiableAt (by simp)), hdu p hpU v, hdu p hpU w]
    erw [ah8.dM0 g D (φ p) hpU.2]
    exact aRH.c7J g (φ p) hpU.2 _ _
  have hcb : -B * (lambda p * q p) ^ 2 ≤
      2 * (G (u p) (ah8.aWd Γ (u p)
          (fderiv ℝ u p (b 1)) (fderiv ℝ u p (b 0)) (fderiv ℝ u p (b 1)))
          (fderiv ℝ u p (b 0)) +
        G (u p) (ah8.aWd Γ (u p)
          (fderiv ℝ u p (b 0)) (fderiv ℝ u p (b 1)) (fderiv ℝ u p (b 0)))
          (fderiv ℝ u p (b 1))) := by
    rw [hR, hR, ← htrace p hpU, c7R, hpair p hpU, hpair p hpU]
    have h0 := kq (φ p) (mfderiv (𝓡 2) (𝓡 n) φ p (b 1))
      (mfderiv (𝓡 2) (𝓡 n) φ p (b 0))
    have h1 := kq (φ p) (mfderiv (𝓡 2) (𝓡 n) φ p (b 0))
      (mfderiv (𝓡 2) (𝓡 n) φ p (b 1))
    have hs := mul_nonneg hB (sq_nonneg (T p (b 0) (b 0) - T p (b 1) (b 1)))
    change -B * (T p (b 1) (b 1)) * (T p (b 0) (b 0)) ≤ _ at h0
    change -B * (T p (b 0) (b 0)) * (T p (b 1) (b 1)) ≤ _ at h1
    nlinarith only [h0, h1, hs]
  have nW := sQR hU hpU (b 0) (b 1) hu hGu
    hq.contDiffOn hl.contDiffOn hΓ lV (fun _ _ => g.symm _ _ _) hnonneg
    (fun r _ => aRH.c7E g (φ p) (u r))
    htrace (fun r hr => hql r hr.1) kMA
    (by simpa only [Fin.sum_univ_two] using kMB) jD hc hc' hB
    (fun r hr => by simpa only [Fin.sum_univ_two] using heq (φ p) r hr.1 hr.2) hcb
  have aqc (v : aW) :
      (fun r => fEr T q lambda rho c r (D₀.gradient q r) v) =ᶠ[𝓝 p]
      c7Q (fun r => G (u r)) u q lambda rho c (b 0) (b 1) v := by
    filter_upwards [hU.mem_nhds hpU] with r hr
    have hi : inner (E := aW) ℝ (D₀.gradient q r) v = fderiv ℝ q r v := by
      have h := D₀.aha q r v
      simp +instances only [RiemannianMetric.a8E,
        mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace] at h
      exact h
    change inner (E := aW) ℝ (D₀.gradient q r) v +
      (2 * c / (lambda r * (rho ^ 2 + q r))) * T r (D₀.gradient q r) v = _
    erw [hi, ← hpair r hr (D₀.gradient q r) v, jik]
    simp only [Fin.sum_univ_two, map_add, map_smul, c7Q, b]
  change _ ≤ ∑ i : Fin 2, fderiv ℝ
    (fun r => fEr T q lambda rho c r (D₀.gradient q r) (b i)) p (b i)
  rw [Fin.sum_univ_two, (aqc (b 0)).fderiv_eq, (aqc (b 1)).fderiv_eq]
  exact nW
theorem sQY :
    ∃ B : ℝ, 0 < B ∧ ∀ (K L R : ℝ), 0 ≤ K → 0 ≤ L → 0 < R → R ≤ 1 →
      ∀ D : _root_.PoincareMT.aO (RiemannianMetric.aFI 2),
      ∀ A : aW → aW →L[ℝ] aW →L[ℝ] ℝ,
      Continuous A → (∀ x v w, A x v w = A x w v) →
      (∀ x v, ‖v‖ ^ 2 ≤ A x v v ∧ A x v v ≤ 2 * ‖v‖ ^ 2) →
      ∀ u : aW → ℝ, Ql ℝ ∞ u → (∀ x, 0 ≤ u x) →
      (∀ φ : aW → ℝ, Ql ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball 0 R → (∀ x, 0 ≤ φ x) →
        (∫ x, A x (D.gradient u x) (D.gradient φ x)) ≤
          K * (∫ x, (u x) ^ 2 * φ x) + L * (∫ x, u x * φ x)) →
      B * K * (∫ x in Metric.closedBall 0 R, u x) ≤ 1 →
      R ^ 2 * u 0 ≤ B * (1 + L) * (∫ x in Metric.closedBall 0 R, u x) := by
  obtain ⟨B, hB, hest⟩ := sQH
  refine ⟨2 * B, by positivity, fun K L R hK hL hR hR1 D A hA hs hell u hu hp hw he => ?_⟩
  let S := Metric.closedBall (0 : aW) R
  let E : ℝ := ∫ x in S, u x
  let V : ℝ := volume.real S
  have hE : 0 ≤ E := integral_nonneg hp
  have hiu : IntegrableOn u S volume :=
    hu.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hint (d : ℝ) : (∫ x in S, u x + d) = E + V * d := by
    have hic : IntegrableOn (fun _ : aW => d) S volume :=
      continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
    rw [integral_add hiu hic, setIntegral_const, smul_eq_mul]
  have he0 : B * K * (E + V * 0) < 1 := by
    change 2 * B * K * E ≤ 1 at he
    simp only [mul_zero, add_zero]; nlinarith only [he]
  have hcont : Continuous (fun d : ℝ => B * K * (E + V * d)) := by fun_prop
  have hev : ∀ᶠ d : ℝ in 𝓝[>] 0, B * K * (E + V * d) < 1 :=
    (hcont.continuousAt.eventually (gt_mem_nhds he0)).filter_mono nhdsWithin_le_nhds
  have hb : ∀ᶠ d : ℝ in 𝓝[>] 0,
      R ^ 2 * (u 0 + d) ≤ B * (1 + L) * (E + V * d) := by
    filter_upwards [hev, self_mem_nhdsWithin] with d hed hdp
    have hd : 0 < d := hdp
    have hud : Ql ℝ ∞ (fun x => u x + d) := hu.add contDiff_const
    have oR (x : aW) : D.gradient (fun y => u y + d) x = D.gradient u x := by
      rw [jik, jik]
      simp only [fderiv_add_const]
    have hw' : ∀ φ : aW → ℝ, Ql ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball 0 R → (∀ x, 0 ≤ φ x) →
        (∫ x, A x (D.gradient (fun y => u y + d) x) (D.gradient φ x)) ≤
          K * (∫ x, (u x + d) ^ 2 * φ x) + L * (∫ x, (u x + d) * φ x) := by
      intro φ hφ hφc hφs hφp
      simp only [oR]
      apply (hw φ hφ hφc hφs hφp).trans (add_le_add
        (mul_le_mul_of_nonneg_left ?_ hK) (mul_le_mul_of_nonneg_left ?_ hL))
      · apply integral_mono
          (((hu.continuous.pow 2).mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
          (((hud.continuous.pow 2).mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
        intro x
        change (u x) ^ 2 * φ x ≤ (u x + d) ^ 2 * φ x
        exact mul_le_mul_of_nonneg_right (by nlinarith [hp x]) (hφp x)
      · apply integral_mono
          ((hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
          ((hud.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
        intro x
        change u x * φ x ≤ (u x + d) * φ x
        exact mul_le_mul_of_nonneg_right (by linarith) (hφp x)
    have hm := hest K L R hK hL hR hR1 D A hA hs hell (fun x => u x + d) hud
      (fun x => by linarith [hp x]) hw' (by
        rw [show Metric.closedBall (0 : aW) R = S from rfl, hint]; exact hed.le)
    rw [show Metric.closedBall (0 : aW) R = S from rfl, hint] at hm
    exact hm
  have hleft : Tendsto (fun d : ℝ => R ^ 2 * (u 0 + d)) (𝓝[>] 0)
      (𝓝 (R ^ 2 * u 0)) := by
    have ht : Continuous (fun d : ℝ => R ^ 2 * (u 0 + d)) := by fun_prop
    simpa only [add_zero] using ht.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0) (a := (0 : ℝ)))
  have hright : Tendsto (fun d : ℝ => B * (1 + L) * (E + V * d)) (𝓝[>] 0)
      (𝓝 (B * (1 + L) * E)) := by
    have ht : Continuous (fun d : ℝ => B * (1 + L) * (E + V * d)) := by fun_prop
    simpa only [mul_zero, add_zero] using ht.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0) (a := (0 : ℝ)))
  have hle := le_of_tendsto_of_tendsto hleft hright hb
  change R ^ 2 * u 0 ≤ 2 * B * (1 + L) * E
  nlinarith only [hle, mul_nonneg (mul_nonneg hB.le (by linarith : 0 ≤ 1 + L)) hE]
private theorem sQZ
    (D : _root_.PoincareMT.aO (RiemannianMetric.aFI 2))
    {A : aW → aW →L[ℝ] aW →L[ℝ] ℝ} {u : aW → ℝ}
    (hA : Ql ℝ ∞ A) (hu : Ql ℝ ∞ u) {K L R : ℝ}
    (nW : ∀ p ∈ Metric.ball 0 R, -K * (u p) ^ 2 - L * u p ≤ ∑ i : Fin 2,
      fderiv ℝ (fun x => A x (D.gradient u x) (EuclideanSpace.basisFun (Fin 2) ℝ i))
        p (EuclideanSpace.basisFun (Fin 2) ℝ i))
    {φ : aW → ℝ} (hφ : Ql ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Metric.ball 0 R) (hp : ∀ x, 0 ≤ φ x) :
    (∫ x, A x (D.gradient u x) (D.gradient φ x)) ≤
      K * (∫ x, (u x) ^ 2 * φ x) + L * (∫ x, u x * φ x) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let V : Fin 2 → aW → ℝ := fun i x => A x (D.gradient u x) (b i)
  have oR : Ql ℝ ∞ (D.gradient u) :=
    contMDiff_vectorSpace_iff_contDiff.mp (D.bp1 (contMDiff_iff_contDiff.mpr hu))
  have hV (i : Fin 2) : Ql ℝ ∞ (V i) :=
    (hA.clm_apply oR).clm_apply contDiff_const
  have hdiv : Continuous (fun x => ∑ i : Fin 2, fderiv ℝ (V i) x (b i)) :=
    continuous_finsetSum _ fun i _ =>
      ((hV i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hi := (hφ.continuous.mul hdiv).integrable_of_hasCompactSupport (μ := volume) hc.mul_right
  have hi1 := ((hu.continuous.pow 2).mul hφ.continuous).integrable_of_hasCompactSupport
    (μ := volume) hc.mul_left
  have hi2 := (hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport
    (μ := volume) hc.mul_left
  have aqU := Poincare.nVx (hφ.of_le (by simp)) hc
    (fun i x _ => (hV i).contDiffAt.of_le (by simp))
  have hsum : (fun x => ∑ i : Fin 2, fderiv ℝ φ x (b i) * V i x) =
      (fun x => A x (D.gradient u x) (D.gradient φ x)) := by
    funext x
    rw [jik D φ x]
    simp only [map_sum, map_smul, smul_eq_mul, V, b]
  change (∫ x, φ x * ∑ i : Fin 2, fderiv ℝ (V i) x (b i)) =
    -(∫ x, ∑ i : Fin 2, fderiv ℝ φ x (b i) * V i x) at aqU
  rw [hsum] at aqU
  have hm := integral_mono hi.neg ((hi1.const_mul K).add (hi2.const_mul L))
    (show ∀ x, -(φ x * ∑ i : Fin 2, fderiv ℝ (V i) x (b i)) ≤
      K * ((u x) ^ 2 * φ x) + L * (u x * φ x) from by
        intro x
        by_cases hx : x ∈ tsupport φ
        · have h := mul_le_mul_of_nonneg_left (nW x (hs hx)) (hp x)
          change φ x * (-K * (u x) ^ 2 - L * u x) ≤
            φ x * ∑ i : Fin 2, fderiv ℝ (V i) x (b i) at h
          nlinarith only [h]
        · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero,
            neg_zero, add_zero, le_refl])
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.add_apply] at hm
  rw [integral_neg, aqU] at hm
  erw [integral_add (hi1.const_mul K) (hi2.const_mul L)] at hm
  simp only [neg_neg, integral_const_mul] at hm
  exact hm
theorem sQ0 [CompactSpace M]
    {g : RiemannianMetric n M} (D : _root_.PoincareMT.aO g) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (rho alpha R : ℝ),
      0 < rho → 1 ≤ alpha → alpha ≤ 33 / 32 → 0 < R → R ≤ 1 →
      ∀ φ : aW → M, ContMDiff (𝓡 2) (𝓡 n) ∞ φ →
      ∀ lambda : aW → ℝ, ContDiff ℝ ∞ lambda → (∀ x, 0 < lambda x) →
      let q := fun x => 2 * agl g φ x / lambda x
      (∀ p ∈ Metric.ball 0 R, 1 / 4 ≤ lambda p ∧ lambda p ≤ 4 ∧
        (fderiv ℝ lambda p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ^ 2 +
          (fderiv ℝ lambda p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ^ 2 ≤ 256 ∧
        (∑ i : Fin 2, fderiv ℝ (fun x => fderiv ℝ lambda x
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) p
            (EuclideanSpace.basisFun (Fin 2) ℝ i)) ≤ 64) →
      (∀ b : M, ∀ x ∈ Metric.ball 0 R, φ x ∈ (extChartAt (𝓡 n) b).source →
        let u := extChartAt (𝓡 n) b ∘ φ
        let Γ := abq.aaZ
          (g.c7 (extChartAt (𝓡 n) b).symm)
        ∑ i : Fin 2, ah8.aco Γ u
          (fun y => (rho ^ 2 + q y) ^ (alpha - 1) •
            fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
              (EuclideanSpace.basisFun (Fin 2) ℝ i) x = 0) →
      (∫ x in Metric.closedBall 0 R, q x) ≤ ε →
      R ^ 2 * q 0 ≤ C * (∫ x in Metric.closedBall 0 R, q x) := by
  obtain ⟨B, hB, kq⟩ := sQi D
  obtain ⟨H, hH, hest⟩ := sQY
  refine ⟨1 / (H * (4 * B)), H * (1 + 164256), by positivity, by positivity,
    fun rho alpha R jD aal kMD hR hR1 φ hφ lambda hl bsA => ?_⟩
  let q := fun x => 2 * agl g φ x / lambda x
  change (∀ p ∈ Metric.ball 0 R, _) → _
  intro dko heq cQ
  let T : aW → aW →L[ℝ] aW →L[ℝ] ℝ :=
    fun x => aGB (n := 2) g φ x
  let A := fEr T q lambda rho (alpha - 1)
  let D₀ := (RiemannianMetric.aFI 2).a6k
  have hpos (x : M) (v : TangentSpace (𝓡 n) x) : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have hcb (x : M) (v w : TangentSpace (𝓡 n) x) :
      -B * g.inner x v v * g.inner x w w ≤ D.jW x v w w v := by
    have h := kq x ![v, w, w, v]
    simp only [aO.wX, Fin.prod_univ_succ, Fin.prod_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one, RiemannianMetric.cV] at h
    have ht : Real.sqrt (g.inner x v v) * (Real.sqrt (g.inner x w w) *
        (Real.sqrt (g.inner x w w) * Real.sqrt (g.inner x v v))) =
        g.inner x v v * g.inner x w w := by
      calc
        _ = (Real.sqrt (g.inner x v v)) ^ 2 * (Real.sqrt (g.inner x w w)) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hpos x v), Real.sq_sqrt (hpos x w)]
    rw [ht] at h
    change |D.jW x v w w v| ≤ B * (g.inner x v v * g.inner x w w) at h
    nlinarith only [(abs_le.mp h).1]
  have zQ (x : aW) : 2 * agl g φ x = lambda x * q x := by
    dsimp only [q]; field_simp [(bsA x).ne']
  have hqp (x : aW) : 0 ≤ q x :=
    div_nonneg (mul_nonneg (by norm_num) (ckr g φ x)) (bsA x).le
  have hq : ContDiff ℝ ∞ q := by
    dsimp only [q, agl]
    simp only [Matrix.trace_fin_two]
    exact (contDiff_const.mul (contDiff_const.mul
      ((cOQ g hφ 0 0).add
        (cOQ g hφ 1 1)))).div hl (fun x => (bsA x).ne')
  have hT : ContDiff ℝ ∞ T := sQU g hφ
  have hcoef : ContDiff ℝ ∞ (fun x => 2 * (alpha - 1) / (lambda x * (rho ^ 2 + q x))) :=
    contDiff_const.div (hl.mul (contDiff_const.add hq))
      (fun x => mul_ne_zero (bsA x).ne' (by have := hqp x; positivity))
  have hA : ContDiff ℝ ∞ A := by
    apply (contDiff_clm_apply_iff (E := aW) (F := aW →L[ℝ] ℝ)).mpr
    intro v
    apply (contDiff_clm_apply_iff (E := aW) (F := ℝ)).mpr
    intro w
    exact contDiff_const.add (hcoef.mul ((hT.clm_apply contDiff_const).clm_apply contDiff_const))
  have hsym (x v w : aW) : A x v w = A x w v := by
    change inner ℝ v w + _ * T x v w = inner ℝ w v + _ * T x w v
    rw [real_inner_comm]
    congr 1
    exact congrArg (fun z : ℝ => (2 * (alpha - 1) / (lambda x * (rho ^ 2 + q x))) * z)
      (g.symm _ _ _)
  have hell (x v : aW) : ‖v‖ ^ 2 ≤ A x v v ∧ A x v v ≤ 2 * ‖v‖ ^ 2 := by
    apply sQV T q lambda x v
      (fun w => hpos _ _) (fun w y => g.symm _ _ _) (bsA x) jD
      (by linarith) (by linarith)
    rw [← zQ]
    change xZ g φ x 0 0 + xZ g φ x 1 1 = 2 * agl g φ x
    simp only [agl, Matrix.trace_fin_two]
    ring
  apply hest (4 * B) 164256 R (by positivity) (by norm_num) hR hR1 D₀ A hA.continuous
    hsym hell q hq hqp ?_ ?_
  · intro ψ hψ hψc hψs hψp
    apply sQZ D₀ hA hq (fun p hp => ?_) hψ hψc hψs hψp
    exact sQX D hB.le hcb Metric.isOpen_ball hp hφ hq hl
      (fun x _ => zQ x) (fun x hx => ⟨hqp x, (dko x hx).1, (dko x hx).2.1⟩)
      (dko p hp).2.2.1 (dko p hp).2.2.2 jD (by linarith) (by linarith) heq
  · have ht := (le_div_iff₀ (show 0 < H * (4 * B) by positivity)).mp cQ
    nlinarith only [ht]
end PoincareMT.q6
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.RiemannianMetric.fDu
open ah8 aOe abq g7r
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qd M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
set_option maxHeartbeats 1200000 in
theorem sEz [T2Space M]
    (g : RiemannianMetric n M) (D : aO g)
    (hsec : D.ahW)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qb (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.c7 e 0 a b = inner ℝ a b)
    (ads : ∀ v ∈ Metric.ball 0 R,
      g.og (fun r : ℝ => e (r • v))
        {r : ℝ | r • v ∈ Metric.ball 0 R})
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hv0 : v ≠ 0)
    (hi : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e v))
    (hmin : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖)
    {κ ρ : ℝ} (hρ : 0 ≤ ρ) (hρv : ρ ≤ ‖v‖)
    (hball : ∀ y, (g.edist y (e v)).toReal ≤ ρ → ∀ u z,
      κ * (g.inner y u u * g.inner y z z - (g.inner y u z) ^ 2) ≤
        D.jW y u z u z)
    (w : Qa ℝ (Fin n)) :
    g.c7 e v
        (w + ajp (g.c7 e) v v w) w ≤
      g.c7 e v w w -
        κ * (‖v‖ ^ 2 * g.c7 e v w w - (inner ℝ v w) ^ 2) *
          ((1 - (1 - ρ / ‖v‖) ^ 3) / 3) := by
  obtain ⟨S, a, _, h0, ha, _, hdom⟩ := glr hv w
  let q : ℝ → M := fun r => e (r • v)
  let J : (r : ℝ) → Qj (𝓡 n) (q r) := fun r =>
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (r • (v + s • w))) 0 1
  have htime (r : ℝ) (hr : r ∈ Ioo (-a) a) : r • v ∈ Metric.ball 0 R := by
    simpa only [zero_smul, add_zero] using hdom 0 h0 r hr
  have bzO : g.og q (Ioo (-a) a) :=
    fun r hr => ads v hv r (htime r hr)
  have hJ : ∀ r ∈ Ioo (-a) a, Qk ℝ ∞ (af5 q (q r) J) r :=
    fun r hr => fC9 he v w (htime r hr)
  have hzero : (0 : ℝ) ∈ Ioo (-a) a := by constructor <;> linarith
  have bHF :
      g.cV (q 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = ‖v‖ := by
    have abx := eHD v
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds (htime 0 hzero))).mdifferentiableAt
        (by simp))
    change g.cV (e ((0 : ℝ) • v))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = ‖v‖
    rw [abx]
    change Real.sqrt (g.c7 e ((0 : ℝ) • v) v v) = ‖v‖
    rw [zero_smul, hnorm, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  have oM : ∀ r ∈ Icc (0 : ℝ) 1,
      g.cV (q r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1) = ‖v‖ := by
    intro r hr
    have ht : r ∈ Ioo (-a) a := by constructor <;> linarith [hr.1, hr.2]
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-a) a).isPreconnected
      (fun s hs => (bzO.b8X hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (bzO.b8X hs).deriv) ht hzero
    exact hconst.trans bHF
  have hjac : ∀ r ∈ Icc (0 : ℝ) 1,
      afs g q (afs g q J 1) 1 r =
        -D.curvature (q r) (J r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1) := by
    intro r hr
    exact eq_neg_of_add_eq_zero_left (g.g7q D he ads hv w hr)
  have hsub : Icc (-a / 2) ((a + 1) / 2) ⊆ Ioo (-a) a := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hbound := Conjugate.sEl D
    (by linarith : -a / 2 < 0) (by linarith : 1 < (a + 1) / 2) hρ hρv
    isOpen_Ioo bzO hsub hJ hjac
    (dMn e v w) (norm_pos_iff.mpr hv0) oM
    (by simpa only [q, zero_smul, one_smul] using hmin) hsec
    (by simpa only [q, one_smul] using hball)
  rw [jfA g he hv hi w] at hbound
  have hev := (he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp)
  have aaL : J 1 = mfderiv (𝓡 n) (𝓡 n) e v w :=
    d2X v w hev
  have aev : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 1 1 =
      mfderiv (𝓡 n) (𝓡 n) e v v := by
    have abx := eHD (e := e) v (t := 1)
      (by simpa only [one_smul] using hev)
    rw [show (1 : ℝ) • v = v from one_smul ℝ v] at abx
    exact abx
  have sEA : g.cV (q 1) (J 1) ^ 2 = g.inner (q 1) (J 1) (J 1) := by
    apply Real.sq_sqrt
    by_cases hz : J 1 = 0
    · simp [hz]
    · exact (g.pos _ _ hz).le
  have hpair : g.inner (q 1) (J 1) (J 1) = g.c7 e v w w := by
    rw [aaL]
    exact congrArg (fun z : Qa ℝ (Fin n) => g.inner (e z)
      (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w)
      (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w))
        (one_smul ℝ v)
  have sEB : g.inner (q 1) (J 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 1 1) =
      inner ℝ v w := by
    rw [aaL, aev]
    change g.inner (e ((1 : ℝ) • v)) (mfderiv (𝓡 n) (𝓡 n) e v w)
      (mfderiv (𝓡 n) (𝓡 n) e v v) = inner ℝ v w
    rw [one_smul, g.symm]
    exact g.djP D he hnorm ads v hv w
  rw [sEA, hpair, sEB] at hbound
  exact hbound
end PoincareMT.RiemannianMetric.fDu
end
end
section
open Set Classical
open scoped Manifold ContDiff Bundle Matrix
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.ajc
variable {S : Type*} [Qd S]
  [Qe (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
  {F : Qc (Qa ℝ (Fin 2)) S}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
private theorem n6l (i : Fin B.interface.count) (t : ℝ) :
    B.adI (i, false)
      (AffineMap.lineMap (B.aa5 (i, false) 1) (B.aa5 (i, false) 2) t) =
      B.coordinates (m8.symm
        (B.cut i.succ, t * B.interface.height i.succ)) := by
  have h := (B.pair i).kRe
    (B.interface.aKJ B.acq B.ajT i).parameter.open_target
    contDiffOn_const
    ((B.interface.aKJ B.acq B.ajT i).cPe
      B.ajT) t
  rw [hn9, (B.pair i).right_edge] at h
  change B.adI (i, false)
      (AffineMap.lineMap (B.aa5 (i, false) 1) (B.aa5 (i, false) 2) t) =
    B.coordinates (m8.symm
      (B.cut i.succ, 0 + t * (B.aur i (B.cut i.succ) - 0))) at h
  simpa only [sub_zero, zero_add, (B.a1s i).2] using h
private theorem tep (i : Fin B.interface.count) (t : ℝ) :
    B.adI (i, true)
      (AffineMap.lineMap (B.aa5 (i, true) 0) (B.aa5 (i, true) 1) t) =
      B.coordinates (m8.symm
        (B.cut i.castSucc, t * B.interface.height i.castSucc)) := by
  have h := (B.pair i).kRd
    (B.interface.aKJ B.acq B.ajT i).parameter.open_target
    contDiffOn_const
    ((B.interface.aKJ B.acq B.ajT i).cPe
      B.ajT) t
  rw [fbl, (B.pair i).left_edge] at h
  change B.adI (i, true)
      (AffineMap.lineMap (B.aa5 (i, true) 0) (B.aa5 (i, true) 1) t) =
    B.coordinates (m8.symm
      (B.cut i.castSucc, 0 + t * (B.aur i (B.cut i.castSucc) - 0))) at h
  simpa only [sub_zero, zero_add, (B.a1s i).1] using h
theorem n6m
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc) :
    B.adI (i, false) (B.aa5 (i, false) 2) = B.vertex (i.succ, true) ∧
      B.adI (i, true) (B.aa5 (i, true) 2) = B.vertex (i.succ, true) ∧
      B.adI (j, true) (B.aa5 (j, true) 1) = B.vertex (i.succ, true) := by
  simp [B.b9s, cyU, hij]
theorem teq
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc) :
    anp (B.adI (i, false)) (B.aa5 (i, false)) 2 1 =
      anp (B.adI (j, true)) (B.aa5 (j, true)) 1 0 := by
  have hmap (t : ℝ) :
      B.adI (i, false)
        (AffineMap.lineMap (B.aa5 (i, false) 2) (B.aa5 (i, false) 1) t) =
      B.adI (j, true)
        (AffineMap.lineMap (B.aa5 (j, true) 1) (B.aa5 (j, true) 0) t) := by
    rw [← AffineMap.lineMap_apply_one_sub, B.n6l,
      ← AffineMap.lineMap_apply_one_sub, B.tep, hij]
  unfold anp
  rw [funext hmap]
  rfl
noncomputable def b4Y (i : Fin B.interface.count) :
    Qj (𝓡 2) (B.vertex (i.succ, true)) :=
  -anp (B.adI (i, false)) (B.aa5 (i, false)) 2 1
noncomputable def dk3 (i : Fin B.interface.count) :
    Qj (𝓡 2) (B.vertex (i.succ, true)) :=
  anp (B.adI (i, true)) (B.aa5 (i, true)) 2 1
noncomputable def dyy (j : Fin B.interface.count) :
    Qj (𝓡 2) (B.vertex (j.castSucc, true)) :=
  anp (B.adI (j, true)) (B.aa5 (j, true)) 1 2
theorem n6n
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target) (i : Fin B.interface.count) :
    B.b4Y i ≠ 0 := by
  exact neg_ne_zero.mpr (cPg
    (B.adI (i, false)) (B.aa5 (i, false))
    (B.ce5 hF (i, false)) (B.ckO hFi (i, false))
    (B.bdy (i, false)) (i := 2) (j := 1) (by decide))
theorem ter
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source) (i : Fin B.interface.count) :
    B.b4Y i = mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
      (fun t : ℝ => B.coordinates (m8.symm
        (B.cut i.succ, t * B.interface.height i.succ))) 1 1 := by
  let γ := fun t : ℝ => B.adI (i, false)
    (AffineMap.lineMap (B.aa5 (i, false) 1) (B.aa5 (i, false) 2) t)
  have hsource : AffineMap.lineMap (B.aa5 (i, false) 1)
      (B.aa5 (i, false) 2) (1 : ℝ) ∈ (B.adI (i, false)).source := by
    simpa using B.bdy (i, false)
      (subset_convexHull ℝ _ (mem_range_self 2))
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ 1 :=
    (((B.ce5 hF (i, false)).contMDiffAt
      ((B.adI (i, false)).open_source.mem_nhds hsource)).comp 1
      (AffineMap.contDiff_lineMap _ _).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hφ : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have h := aO.dym (φ := fun t : ℝ => 1 - t)
    (by simpa using hγ) hφ
  have aak : γ ∘ (fun t : ℝ => 1 - t) = fun t : ℝ =>
      B.adI (i, false)
        (AffineMap.lineMap (B.aa5 (i, false) 2) (B.aa5 (i, false) 1) t) := by
    funext t
    exact congrArg (B.adI (i, false)) (AffineMap.lineMap_apply_one_sub _ _ t)
  dsimp only [TangentSpace] at h ⊢
  rw [aak] at h
  simp only [neg_smul, one_smul] at h
  have hpoint := congrArg (fun t : ℝ =>
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1 : Qa ℝ (Fin 2))) (sub_zero (1 : ℝ))
  have h' := h.trans (congrArg Neg.neg hpoint)
  change -anp (B.adI (i, false)) (B.aa5 (i, false)) 2 1 = _
  change anp (B.adI (i, false)) (B.aa5 (i, false)) 2 1 =
    -mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ 1 1 at h'
  rw [h', neg_neg]
  exact congrArg (fun f : ℝ → S =>
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f 1 1 : Qa ℝ (Fin 2))) (funext (B.n6l i))
theorem tes (g : RiemannianMetric 2 S)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc) :
    au8 g (B.adI (i, false)) (B.aa5 (i, false)) 2 +
      au8 g (B.adI (i, true)) (B.aa5 (i, true)) 2 +
      au8 g (B.adI (j, true)) (B.aa5 (j, true)) 1 +
      g.agT (B.vertex (i.succ, true)) (B.b4Y i) (B.dk3 i) +
      g.agT (B.vertex (i.succ, true)) (B.b4Y i) (B.dyy j) =
      2 * Real.pi := by
  have hsplit := (B.pair i).n6o
    (B.interface.aKJ B.acq B.ajT i).parameter.open_target
    contDiffOn_const
    ((B.interface.aKJ B.acq B.ajT i).cPe B.ajT)
    (fGl F hF B.cuts B.acq B.ajT)
    (gpM F hFi B.cuts B.acq B.ajT)
    (fun _ ht => (B.interface.aKJ B.acq B.ajT i).dk4 ht) g
  change au8 g (B.adI (i, false)) (B.aa5 (i, false)) 2 +
      au8 g (B.adI (i, true)) (B.aa5 (i, true)) 2 =
    g.agT (B.adI (i, false) (B.aa5 (i, false) 2))
      (anp (B.adI (i, false)) (B.aa5 (i, false)) 2 1)
      (anp (B.adI (i, true)) (B.aa5 (i, true)) 2 1) at hsplit
  rw [hsplit]
  change _ + g.agT (B.adI (j, true) (B.aa5 (j, true) 1))
      (anp (B.adI (j, true)) (B.aa5 (j, true)) 1 0)
      (anp (B.adI (j, true)) (B.aa5 (j, true)) 1 2) + _ + _ = _
  dsimp only [b4Y, dk3, dyy, TangentSpace]
  rw [(B.n6m i j hij).1, (B.n6m i j hij).2.2,
    ← B.teq i j hij, g.cPh, g.cPh]
  ring
theorem tet
    (w : (Fin B.interface.count × Bool) → Fin 3 → ℝ)
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc) :
    (∑ p : Fin B.interface.count × Bool, ∑ k : Fin 3,
      if B.adI p (B.aa5 p k) = B.vertex (i.succ, true)
      then w p k else 0) = w (i, false) 2 + w (i, true) 2 + w (j, true) 1 := by
  have hstart (m : Fin B.interface.count) : m.castSucc = i.succ ↔ m = j := by
    rw [hij]
    exact Fin.castSucc_inj
  simp_rw [B.jmh]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, cyU]
  simp only [Fin.reduceEq, if_true, if_false, Bool.false_eq_true, Prod.mk.injEq,
    and_true, and_false, hstart, Fin.succ_inj, add_zero, zero_add]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
theorem teu (g : RiemannianMetric 2 S)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc) :
    (∑ p : Fin B.interface.count × Bool, ∑ k : Fin 3,
      if B.adI p (B.aa5 p k) = B.vertex (i.succ, true)
      then au8 g (B.adI p) (B.aa5 p) k else 0) +
      g.agT (B.vertex (i.succ, true)) (B.b4Y i) (B.dk3 i) +
      g.agT (B.vertex (i.succ, true)) (B.b4Y i) (B.dyy j) =
      2 * Real.pi := by
  rw [B.tet
    (fun p k => au8 g (B.adI p) (B.aa5 p) k) i j hij]
  exact B.tes g hF hFi i j hij
end PoincareMT.Topology.Surface.ajc
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem n53
    (b : Qn (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (h0 : 0 < f (b 0)) (h1 : f (b 1) < 0) :
    auZ f (b 0) (b 1) ≠ auZ f (b 0) (b 2) := by
  intro h
  have hc := congrArg (b.coord 1) h
  norm_num [auZ, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
    b.coord_apply, Fin.ext_iff] at hc
  rcases hc with hc | hc <;> linarith
theorem n54
    (b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (h0 : 0 < f (b 0)) (h1 : f (b 1) < 0) :
    let q := auZ f (b 0) (b 1)
    q ∈ frontier (convexHull ℝ (range b)) ∧ q ∉ range b ∧ f q = 0 := by
  dsimp only
  refine ⟨?_, ?_, auZ.apply_eq_zero f _ _ h0 h1⟩
  · rw [dyu]
    refine mem_iUnion.mpr ⟨2, ?_⟩
    change auZ f (b 0) (b 1) ∈ affineSegment ℝ (b 0) (b 1)
    rw [affineSegment_eq_segment]
    exact auZ.mem_segment f _ _ h0 h1
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact auZ.ne_left f _ _ h0 h1 hk.symm
    · exact auZ.ne_right f _ _ h0 h1 hk.symm
    · have hc := congrArg (b.coord 2) hk
      norm_num [auZ, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
        b.coord_apply, Fin.ext_iff] at hc
def bmd (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (t : M.Triangle) :
    List (Qa ℝ (Fin 2)) :=
  if hp : Nonempty (M.gpB f t) then
    let o := Classical.choice hp
    [auZ f (M.position (M.akA t (o.perm 0)))
      (M.position (M.akA t (o.perm 1))),
     auZ f (M.position (M.akA t (o.perm 0)))
      (M.position (M.akA t (o.perm 2)))]
  else if hn : Nonempty (M.gpC f t) then
    let o := Classical.choice hn
    [auZ f (M.position (M.akA t (o.perm 0)))
      (M.position (M.akA t (o.perm 1))),
     auZ f (M.position (M.akA t (o.perm 0)))
      (M.position (M.akA t (o.perm 2)))]
  else if hep : Nonempty (M.gpD f t) then
    let o := Classical.choice hep
    [auZ f (M.position (M.akA t (o.perm 0)))
      (M.position (M.akA t (o.perm 1)))]
  else if hen : Nonempty (M.gpE f t) then
    let o := Classical.choice hen
    [auZ f (M.position (M.akA t (o.perm 0)))
      (M.position (M.akA t (o.perm 1)))]
  else []
theorem tdp (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (t : M.Triangle) :
    (bmd M f t).Nodup := by
  unfold bmd
  split_ifs with hp hn hep hen
  · let o := Classical.choice hp
    have h := n53
      (a9Z (M.position ∘ M.akA t ∘ o.perm)
        (M.crJ t o.perm)) f o.positive o.dNQ
    change auZ f (M.position (M.akA t (o.perm 0)))
      (M.position (M.akA t (o.perm 1))) ≠
      auZ f (M.position (M.akA t (o.perm 0)))
        (M.position (M.akA t (o.perm 2))) at h
    simpa [o] using h
  · let o := Classical.choice hn
    have h := n53
      (a9Z (M.position ∘ M.akA t ∘ o.perm)
        (M.crJ t o.perm)) (-f)
      (by
        change 0 < -(f (M.position (M.akA t (o.perm 0))))
        exact neg_pos.mpr o.negative)
      (by
        change -(f (M.position (M.akA t (o.perm 1)))) < 0
        exact neg_neg_of_pos o.cY0)
    change auZ (-f) (M.position (M.akA t (o.perm 0)))
      (M.position (M.akA t (o.perm 1))) ≠
      auZ (-f) (M.position (M.akA t (o.perm 0)))
        (M.position (M.akA t (o.perm 2))) at h
    simpa [o, auZ.neg] using h
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  · exact List.nodup_nil
private theorem hs9 (M : vE)
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (t : M.Triangle) (e : Equiv.Perm (Fin 3))
    (mD : f (M.position (M.akA t (e 0))) *
      f (M.position (M.akA t (e 1))) < 0) :
    let q := auZ f (M.position (M.akA t (e 0)))
      (M.position (M.akA t (e 1)))
    q ∈ frontier (convexHull ℝ (range (acE M t))) ∧
      q ∉ range (acE M t) ∧ f q = 0 := by
  let b := a9Z (M.position ∘ M.akA t ∘ e)
    (M.crJ t e)
  have hr : range b = range (acE M t) := by
    rw [aJD]
    exact M.d4z t e
  rcases mul_neg_iff.mp mD with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have h := n54 b f h0 h1
    dsimp only at h
    rw [hr] at h
    exact h
  · have hn0 : 0 < (-f) (b 0) := neg_pos.mpr h0
    have hn1 : (-f) (b 1) < 0 := neg_neg_of_pos h1
    have h := n54 b (-f) hn0 hn1
    dsimp only at h
    rw [hr] at h
    simp only [auZ.neg, AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] at h
    exact h
theorem eJX (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (t : M.Triangle)
    {q : Qa ℝ (Fin 2)} (hq : q ∈ bmd M f t) :
    q ∈ frontier (convexHull ℝ (range (acE M t))) ∧
      q ∉ range (acE M t) ∧ f q = 0 := by
  have kJ (e : Equiv.Perm (Fin 3))
      (mD : f (M.position (M.akA t (e 0))) *
        f (M.position (M.akA t (e 2))) < 0) :=
    hs9 M f t ((Equiv.swap 1 2).trans e)
      (by simpa [Equiv.trans_apply, Equiv.swap_apply_def] using mD)
  unfold bmd at hq
  split_ifs at hq with hp hn hep hen
  · let o := Classical.choice hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hs9 M f t o.perm
        (mul_neg_of_pos_of_neg o.positive o.dNQ)
    · simpa [Equiv.trans_apply, Equiv.swap_apply_def] using
        kJ o.perm (mul_neg_of_pos_of_neg o.positive o.eoS)
  · let o := Classical.choice hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hs9 M f t o.perm
        (mul_neg_of_neg_of_pos o.negative o.cY0)
    · simpa [Equiv.trans_apply, Equiv.swap_apply_def] using
        kJ o.perm (mul_neg_of_neg_of_pos o.negative o.dkZ)
  · let o := Classical.choice hep
    simp only [List.mem_singleton] at hq
    subst q
    exact hs9 M f t o.perm (mul_neg_of_pos_of_neg o.positive o.negative)
  · let o := Classical.choice hen
    simp only [List.mem_singleton] at hq
    subst q
    exact hs9 M f t o.perm (mul_neg_of_neg_of_pos o.negative o.positive)
  · exact False.elim (List.not_mem_nil hq)
variable {S : Type*} [Qd S]
  [Qe (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
theorem jmd (g : RiemannianMetric 2 S)
    (F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S)
    (M : vE) (t : M.Triangle) (e : Equiv.Perm (Fin 3)) (x : S) :
    let b := a9Z (M.position ∘ M.akA t ∘ e)
      (M.crJ t e)
    (∑ k : Fin 3, if F (b k) = x then au8 g F b k else 0) =
      ∑ k : Fin 3, if F (acE M t k) = x then
        au8 g F (acE M t) k else 0 := by
  apply d4v g F _ _ _ x
  rw [aJD]
  exact M.d4z t e
theorem tdq (g : RiemannianMetric 2 S)
    (F : Qc (Qa ℝ (Fin 2)) S)
    (M : vE) (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (t : M.Triangle)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (ht : convexHull ℝ (range (acE M t)) ⊆ F.source) (x : S) :
    afF g F (M.b9w f t) x =
      (∑ k : Fin 3, if F (acE M t k) = x then
        au8 g F (acE M t) k else 0) +
      ((bmd M f t).map
        (fun q => if F q = x then Real.pi else 0)).sum := by
  have hsource (e : Equiv.Perm (Fin 3)) :
      convexHull ℝ (range (M.position ∘ M.akA t ∘ e)) ⊆ F.source := by
    rw [M.d4z, ← aJD]
    exact ht
  unfold vE.b9w bmd
  split_ifs with hp hn hep hen
  · let o := Classical.choice hp
    have h := n55 g F M f (M.akA t ∘ o.perm)
      (M.crJ t o.perm) hF hFi (hsource o.perm)
      o.positive o.dNQ o.eoS x
    dsimp only at h ⊢
    change afF g F _ x = _ at h
    rw [h, jmd]
    simp only [o, Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, add_assoc]
  · let o := Classical.choice hn
    have h := tdr g F M f (M.akA t ∘ o.perm)
      (M.crJ t o.perm) hF hFi (hsource o.perm)
      o.negative o.cY0 o.dkZ x
    dsimp only at h ⊢
    rw [h, jmd]
    simp only [o, Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, add_assoc]
  · let o := Classical.choice hep
    have h := n56 g F M f (M.akA t ∘ o.perm)
      (M.crJ t o.perm) hF hFi (hsource o.perm)
      o.positive o.negative x
    dsimp only at h ⊢
    change afF g F _ x = _ at h
    rw [h, jmd]
    simp only [o, Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
  · let o := Classical.choice hen
    have h := tds g F M f (M.akA t ∘ o.perm)
      (M.crJ t o.perm) hF hFi (hsource o.perm)
      o.negative o.positive x
    dsimp only at h ⊢
    rw [h, jmd]
    simp only [o, Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
  · rw [tdt]
    simp only [List.map_nil, List.sum_nil, add_zero]
    rfl
theorem n5Y (g : RiemannianMetric 2 S)
    (F : Qc (Qa ℝ (Fin 2)) S)
    (M : vE) (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (t : M.Triangle)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (ht : convexHull ℝ (range (acE M t)) ⊆ F.source) (x : S) :
    afF g F (M.b9w f t) x =
      (∑ k : Fin 3, if F (acE M t k) = x then
        au8 g F (acE M t) k else 0) +
      ∑ q ∈ (bmd M f t).toFinset,
        if F q = x then Real.pi else 0 := by
  rw [List.sum_toFinset _ (tdp M f t)]
  exact tdq g F M f t hF hFi ht x
end PoincareMT.Topology.Surface
end
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qd S]
  [Qe (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
noncomputable def fbD
    (g : RiemannianMetric 2 S) (F : Qc Plane S)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (q : Plane) (hq : q ∈ F.source) : RiemannianMetric 2 Plane :=
  RiemannianMetric.cyF (fun _ => g.c7 F q)
    contDiff_const
    (fun _ v w => g.symm (F q) _ _)
    (by
      intro _ v hv
      apply g.pos (F q)
      have hD : F.MDifferentiable (𝓡 2) (𝓡 2) :=
        ⟨hF.mdifferentiableOn (by simp), hFi.mdifferentiableOn (by simp)⟩
      intro hzero
      apply hv
      apply hD.mfderiv_injective hq
      dsimp only [TangentSpace] at hzero ⊢
      exact hzero.trans (map_zero (mfderiv (𝓡 2) (𝓡 2) F q)).symm)
@[simp] theorem kRB
    (g : RiemannianMetric 2 S) (F : Qc Plane S)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (q : Plane) (hq : q ∈ F.source) (z : Plane) (v w : Qj (𝓡 2) z) :
    (fbD g F hF hFi q hq).inner z v w =
      g.inner (F q) (mfderiv (𝓡 2) (𝓡 2) F q v)
        (mfderiv (𝓡 2) (𝓡 2) F q w) := rfl
theorem tc3
    (b : Qn (Fin 3) ℝ Plane) (i j : Fin 3) :
    anp (OpenPartialHomeomorph.refl Plane) b i j = b j - b i := by
  rw [bzY _ b contMDiffOn_id (by simp)]
  dsimp only [TangentSpace]
  change (mfderiv (𝓡 2) (𝓡 2) id (b i)) (b j - b i) = _
  rw [mfderiv_id]
  rfl
theorem tc4
    (g : RiemannianMetric 2 S) (F : Qc Plane S)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (q : Plane) (hq : q ∈ F.source)
    (b : Qn (Fin 3) ℝ Plane)
    (hb : convexHull ℝ (range b) ⊆ F.source) (i : Fin 3) (hi : b i = q) :
    au8 g F b i =
      au8 (fbD g F hF hFi q hq)
        (OpenPartialHomeomorph.refl Plane) b i := by
  subst q
  simp only [au8,
    bzY F b hF hb,
    tc3, RiemannianMetric.agT,
    kRB, map_smul, smul_apply]
theorem gpI
    (g : RiemannianMetric 2 S) (F : Qc Plane S)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (q : Plane) (hq : q ∈ F.source) (M : vE)
    (hM : M.tobzA.support ⊆ F.source) :
    afF g F M (F q) =
      afF (fbD g F hF hFi q hq)
        (OpenPartialHomeomorph.refl Plane) M q := by
  classical
  unfold afF
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  have hb := (aMZ M t).trans hM
  have hi : acE M t i ∈ F.source :=
    hb (subset_convexHull ℝ _ (mem_range_self i))
  have heq : F (acE M t i) = F q ↔ acE M t i = q :=
    ⟨F.injOn hi hq, congrArg F⟩
  simp only [OpenPartialHomeomorph.refl_apply, id_eq, heq]
  split_ifs with h
  · exact tc4 g F hF hFi q hq _ hb i h
  · rfl
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Bundle Interval
namespace PoincareMT.Topology.Surface
def fFW (i : Fin 3) : Equiv.Perm (Fin 3) :=
  Equiv.addRight (-(i + 1))
@[simp] theorem n3t (i : Fin 3) :
    (fFW i).symm 0 = i + 1 := by
  simp [fFW, Equiv.addRight]
@[simp] theorem n3u (i : Fin 3) :
    (fFW i).symm 2 = i := by
  fin_cases i <;> norm_num [fFW, Equiv.addRight, Fin.add_def, Fin.neg_def]
  rfl
theorem s8P (i : Fin 3) :
    c8j (fFW i) = 1 :=
  s8Q _
private theorem n3v (i : Fin 3) : i ≠ i + 1 := by
  fin_cases i <;> decide
private theorem n3w {S : Type*} (F : Qa ℝ (Fin 2) → S)
    (p q : Qa ℝ (Fin 2)) :
    (fun t : ℝ => F (AffineMap.lineMap q p t)) '' Icc (0 : ℝ) 1 =
      (fun t : ℝ => F (AffineMap.lineMap p q t)) '' Icc (0 : ℝ) 1 := by
  apply subset_antisymm
  all_goals
    rintro x ⟨t, ht, rfl⟩
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    dsimp only
    rw [AffineMap.lineMap_apply_one_sub]
variable {S : Type*} [Qd S]
  [Qe (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
theorem n3x
    {g : RiemannianMetric 2 S} (D : aO g)
    (F G : Qc (Qa ℝ (Fin 2)) S)
    (b c : Qn (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hG : Qb (𝓡 2) (𝓡 2) ∞ G G.source)
    (hGi : Qb (𝓡 2) (𝓡 2) ∞ G.symm G.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (hc : convexHull ℝ (range c) ⊆ G.source)
    (Q : RiemannianMetric.a5j g (awf F b))
    (R : RiemannianMetric.a5j g (awf G c))
    (i j : Fin 3)
    (himage : (fun t : ℝ => F (AffineMap.lineMap (b i) (b (i + 1)) t)) '' Icc (0 : ℝ) 1 =
      (fun t : ℝ => G (AffineMap.lineMap (c j) (c (j + 1)) t)) '' Icc (0 : ℝ) 1)
    (hdisjoint : Disjoint (interior (F '' convexHull ℝ (range b)))
      (interior (G '' convexHull ℝ (range c)))) :
    a31 D F b Q i (i + 1) +
      a31 D G c R j (j + 1) = 0 := by
  let r := fFW i
  let s := fFW j
  let b' := b.reindex r
  let c' := c.reindex s
  have hbr : convexHull ℝ (range b') = convexHull ℝ (range b) := by
    simp only [b', AffineBasis.coe_reindex, EquivLike.range_comp]
  have hcr : convexHull ℝ (range c') = convexHull ℝ (range c) := by
    simp only [c', AffineBasis.coe_reindex, EquivLike.range_comp]
  let Q' := g.fbu (awf F b')
    (ce0 F b' hFi) (cyV F b' hF)
  let R' := g.fbu (awf G c')
    (ce0 G c' hGi) (cyV G c' hG)
  have bgY : (fun t : ℝ => G (AffineMap.lineMap (c' 0) (c' 2) t)) '' Icc (0 : ℝ) 1 =
      (fun t : ℝ => F (AffineMap.lineMap (b' 0) (b' 2) t)) '' Icc (0 : ℝ) 1 := by
    simp only [b', c', AffineBasis.reindex_apply, r, s,
      n3t, n3u]
    rw [n3w G (c j) (c (j + 1)), n3w F (b i) (b (i + 1))]
    exact himage.symm
  have hcancel := s8R D F G b' c'
    hF hFi hG hGi (hbr ▸ hb) (hcr ▸ hc) Q' R' bgY (by rwa [hbr, hcr])
  have aJ1 (H : Qc (Qa ℝ (Fin 2)) S)
      (d : Qn (Fin 3) ℝ (Qa ℝ (Fin 2))) :
      bsG H d 0 2 = eJR H d := by
    funext x
    simp [bsG, eJR, aAu]
  have hunit (H : Qc (Qa ℝ (Fin 2)) S)
      (d : Qn (Fin 3) ℝ (Qa ℝ (Fin 2))) :
      bCd g H d 0 2 = gpa g H d := by
    funext x
    simp only [bCd, aJ1, gpa]
  have heq : a31 D G c' R' 0 2 +
      a31 D F b' Q' 0 2 = 0 := by
    simpa only [a31, hunit, aJ1] using hcancel
  rw [n2F D G c s hG hGi hc R R' (by decide),
    n2F D F b r hF hFi hb Q Q' (by decide)] at heq
  simp only [r, s, s8P, n3t,
    n3u, one_mul] at heq
  rw [kQp D G c hG hGi hc R (n3v j),
    kQp D F b hF hFi hb Q (n3v i)] at heq
  linarith
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qd S]
  [Qe (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
def avo {I : Type*} [Fintype I]
    (g : RiemannianMetric 2 S) (F : I → Qc Plane S)
    (b : I → Qn (Fin 3) ℝ Plane) (x : S) : ℝ :=
  ∑ i, ∑ k : Fin 3, if F i (b i k) = x then au8 g (F i) (b i) k else 0
omit [Qe (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S] in
theorem s7M {I : Type*} [Fintype I]
    (F : I → OpenPartialHomeomorph Plane S) (b : I → AffineBasis (Fin 3) ℝ Plane)
    (w : I → Fin 3 → ℝ) :
    letI := Fintype.ofFinite (Euler.ali F b)
    (∑ v : Euler.ali F b, ∑ i, ∑ k : Fin 3,
      if F i (b i k) = v.1 then w i k else 0) = ∑ i, ∑ k : Fin 3, w i k := by
  let _ := Fintype.ofFinite (Euler.ali F b)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have heq (v : Euler.ali F b) :
      F i (b i k) = v.1 ↔ Euler.crz F b i k = v :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  simp only [heq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem n2R {I : Type*} [Fintype I]
    (g : RiemannianMetric 2 S) (F : I → OpenPartialHomeomorph Plane S)
    (b : I → AffineBasis (Fin 3) ℝ Plane) :
    letI := Fintype.ofFinite (Euler.ali F b)
    (∑ v : Euler.ali F b, avo g F b v.1) =
      ∑ i, ∑ k : Fin 3, au8 g (F i) (b i) k :=
  s7M F b (fun i k => au8 g (F i) (b i) k)
theorem s7N {I : Type*} [Fintype I]
    (g : RiemannianMetric 2 S) (F : I → Qc Plane S)
    (M : I → vE) (x : S) :
    avo g
      (fun t : (i : I) × (M i).Triangle => F t.1)
      (fun t : (i : I) × (M i).Triangle => acE (M t.1) t.2) x =
        ∑ i, afF g (F i) (M i) x := by
  unfold avo afF
  rw [Fintype.sum_sigma]
end PoincareMT.Topology.Surface
end
end
section
noncomputable section
set_option maxHeartbeats 1000000
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
theorem zSk
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1)
    (d : Qc E2 S2) (hds : closedBall 0 1 ⊆ d.source)
    {p : S2} (hp : p ∈ d '' closedBall 0 1) {b : Real}
    (hpb : inner Real v (f p) < b)
    (fq : ∀ x ∈ sphere (0 : E2) 1, inner Real v (f (d x)) = b)
    (hunique : ∀ x ∈ d '' closedBall 0 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) x = 0 → x = p)
    (e : Qc E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : Qb (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qb (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real v (f (e x)) = inner Real v (f p) + ‖x‖ ^ 2)
    {ε : Real} (hε : 0 < ε) (T : Qc (S1 × Real) S2)
    (hTs : T.source = univ ×ˢ Ioo (-ε) ε)
    (γ : S1 → Hemisphere.Plane v)
    (cUA : ∀ q t, t ∈ Ioo (-ε) ε →
      f (T (q, t)) = (b + t) • v + (γ q : E3))
    (hTc : range (fun q : S1 => T (q, 0)) = d '' sphere (0 : E2) 1)
    (bwA : ∀ q : S1, ∀ t ∈ Ioo (-ε) 0, T (q, t) ∈ d '' ball 0 1)
    {s : Real} (hs : 0 < s)
    (B : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (hB : B '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (hrange : range f = f '' (d '' closedBall (0 : E2) 1) ∪
      agE hv b s hs.ne' B '' ah3 v) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' sphere (0 : E3) 1 = range f := by
  let h : S2 → Real := fun q => inner Real v (f q)
  let c := h p
  let K := d '' closedBall (0 : E2) 1
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h :=
    (innerSL Real v).contMDiff.comp hf.contMDiff
  have hzero : (0 : Real) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have zSl (q : S1) : b • v + (γ q : E3) ∈ f '' K := by
    have hq : T (q, 0) ∈ d '' sphere (0 : E2) 1 := by
      rw [← hTc]
      exact mem_range_self q
    obtain ⟨x, hx, hxt⟩ := hq
    refine ⟨T (q, 0), ⟨x, sphere_subset_closedBall hx, hxt⟩, ?_⟩
    simpa only [add_zero] using cUA q 0 hzero
  have habove := zSh hv hf.isEmbedding.injective K b hs γ B hB
    zSl hrange
  have hbc : 0 < (b - c) / 4 := by dsimp [c, h]; linarith
  have hη : 0 < Real.sqrt ((b - c) / 4) := Real.sqrt_pos.mpr hbc
  obtain ⟨J, r, hr, hsource, A, D, axY, dfm, _, aDT, _, oL⟩ :=
    zSc hf hv d hds hp hpb fq hunique
      habove e he0 hep he hei zF hε T hTs γ cUA hTc bwA hη
  have hr2 : r ^ 2 < (b - c) / 4 := by
    have hm := mul_pos (sub_pos.mpr hr.2) (add_pos hη hr.1)
    nlinarith [Real.sq_sqrt hbc.le]
  have hsep : c + 2 * r ^ 2 < b := by nlinarith [sq_nonneg r]
  have hab : c + (7 * r / 8) ^ 2 < b := by nlinarith [sq_nonneg r]
  have cQ := qxw c r J f e D aDT
  rw [cQ] at oL
  have hstrict := (eAs hh d hds hp hpb fq hunique).2.2.2
  have htop := qxj d h b fq hstrict
  have mvk := qxk hv hr.1 hab f K
    (d '' sphere (0 : E2) 1) htop D axY oL
  let P := (Hemisphere.Plane v).orthogonalProjectionOnto
  have mvl : (fun q : S1 => P (D (f (T (q, 0))))) = fun q : S1 => A (γ q) := by
    funext q
    rw [cUA q 0 hzero, add_zero, dfm b (γ q) le_rfl]
    exact congrArg Prod.snd ((aDg hv).symm_apply_apply (b, A (γ q)))
  have mvm : P '' (D '' (f '' (d '' sphere (0 : E2) 1))) =
      range (fun q : S1 => A (γ q)) := by
    rw [← hTc]
    simp only [← range_comp, Function.comp_def]
    exact congrArg Set.range mvl
  have mvn : P '' ((fun q : Hemisphere.Plane v => b • v + (q : E3)) ''
      sphere (0 : Hemisphere.Plane v) r) = sphere (0 : Hemisphere.Plane v) r := by
    rw [image_image]
    have heq : (fun q : Hemisphere.Plane v => P (b • v + (q : E3))) = id := by
      funext q
      exact congrArg Prod.snd ((aDg hv).symm_apply_apply (b, q))
    rw [heq, image_id]
  have hAγ : range (fun q : S1 => A (γ q)) = sphere (0 : Hemisphere.Plane v) r :=
    mvm.symm.trans ((congrArg (fun W : Set E3 => P '' W) mvk).trans mvn)
  have hBA : (B.trans A) '' sphere (0 : Hemisphere.Plane v) 1 =
      sphere (0 : Hemisphere.Plane v) r := by
    change (A ∘ B) '' sphere (0 : Hemisphere.Plane v) 1 = _
    rw [image_comp, hB, ← range_comp]
    exact hAγ
  obtain ⟨G, hG⟩ := zSi hv c hr.1 hsep hs (B.trans A) hBA
  have fjV := mv6 hv (le_refl b) hs B A D dfm
  have mwq : D '' range f = bYn v c r ∪
      (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
        (Icc (c + (7 * r / 8) ^ 2) b ×ˢ sphere (0 : Hemisphere.Plane v) r) ∪
      agE hv b s hs.ne' (B.trans A) '' ah3 v := by
    rw [hrange, image_union, oL, fjV]
  refine ⟨G.trans D.symm, ?_⟩
  change (D.symm ∘ G) '' sphere (0 : E3) 1 = _
  rw [image_comp, hG, ← mwq, image_image]
  simp only [D.symm_apply_apply, image_id']
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E3 := Qa Real (Fin 3)
private theorem zNS {v : E3}
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v)) (a b : Real) :
    aYk (A '' sphere (0 : Hemisphere.Plane v) 1) a b =
      (fun z : Real × Hemisphere.Plane v => z.1 • v + (A z.2 : E3)) ''
        (Icc a b ×ˢ sphere (0 : Hemisphere.Plane v) 1) := by
  rw [eAr]
  ext y
  constructor
  · rintro ⟨⟨t, x⟩, ⟨ht, ⟨q, hq, rfl⟩⟩, rfl⟩
    exact ⟨(t, q), ⟨ht, hq⟩, rfl⟩
  · rintro ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩
    exact ⟨(t, A q), ⟨ht, mem_image_of_mem A hq⟩, rfl⟩
theorem mva
    {v : E3} (hv : ‖v‖ = 1)
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    {a b s w : Real} (hab : a ≤ b) (hs : s < 0) (hw : 0 < w)
    (N Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real v (Q y) = inner Real v y)
    (hN : EqOn N Q {y | b ≤ inner Real v y})
    {E : Set E3}
    (himage : N '' E =
      agE hv a s hs.ne A '' ah3 v ∪
        aYk (A '' sphere (0 : Hemisphere.Plane v) 1) a b) :
    ∃ B : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      B '' sphere (0 : E3) 1 = E ∪
        Q.symm '' (agE hv b w hw.ne' A '' ah3 v) := by
  let U := agE hv b w hw.ne' A '' ah3 v
  have mvb : U ⊆ {y | b ≤ inner Real v y} := by
    rintro y ⟨x, hx, rfl⟩
    change b ≤ inner Real v (agE hv b w hw.ne' A x)
    rw [bKP]
    exact le_add_of_nonneg_right
      (mul_nonneg hw.le (cUy hx))
  have bs3 (y : E3) : inner Real v (Q.symm y) = inner Real v y := by
    rw [← hQ (Q.symm y), Q.apply_symm_apply]
  have hinv : EqOn N.symm Q.symm U := by
    intro y hy
    apply N.injective
    change N (N.symm y) = N (Q.symm y)
    rw [N.apply_symm_apply, hN (by
      change b ≤ inner Real v (Q.symm y)
      rw [bs3]
      exact mvb hy), Q.apply_symm_apply]
  obtain ⟨F, hF⟩ := j7c hv a b hab
    (-s) w (neg_pos.mpr hs) hw A
  have fq : F '' sphere (0 : E3) 1 = N '' E ∪ U := by
    rw [himage, zNS]
    simpa only [neg_neg, ah3, U] using hF
  refine ⟨F.trans N.symm, ?_⟩
  change (N.symm ∘ F) '' sphere (0 : E3) 1 = _
  rw [image_comp, fq, image_union, image_image]
  simp only [N.symm_apply_apply, image_id']
  rw [image_congr hinv]
theorem zNT
    (F B L : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    {E M Δ : Set E3}
    (hB : B '' sphere (0 : E3) 1 = E ∪ Δ)
    (hL : L '' sphere (0 : E3) 1 = M ∪ Δ)
    (hcap : F '' E = M) (lZ : EqOn F id Δ) :
    F '' (B '' closedBall (0 : E3) 1) = L '' closedBall (0 : E3) 1 ∧
      F '' (B '' ball (0 : E3) 1) = L '' ball (0 : E3) 1 := by
  have fq : (B.trans F) '' sphere (0 : E3) 1 = L '' sphere (0 : E3) 1 := by
    change (F ∘ B) '' sphere (0 : E3) 1 = _
    rw [image_comp, hB, image_union, hcap, image_congr lZ, image_id, hL]
  have hdim : 1 < Module.rank Real E3 := by
    rw [← Module.finrank_eq_rank]
    norm_num
  have hclosed := (B.trans F).toHomeomorph.eX9
    L.toHomeomorph hdim fq
  have hopen := (B.trans F).toHomeomorph.f2G
    L.toHomeomorph hdim fq
  change (F ∘ B) '' closedBall (0 : E3) 1 = L '' closedBall (0 : E3) 1 at hclosed
  change (F ∘ B) '' ball (0 : E3) 1 = L '' ball (0 : E3) 1 at hopen
  rw [image_comp] at hclosed hopen
  exact ⟨hclosed, hopen⟩
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Metric Function
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
def fq2 (i : Fin 3) : Set S2 := ![eYT, eYU, bYk] i
theorem qvp : Pairwise (fun i j => Disjoint (fq2 i) (fq2 j)) := by
  have hSN : Disjoint eYT eYU := disjoint_left.mpr (fun p hp hq => by
    have := hp.2
    have := hq.2
    linarith)
  have hSU : Disjoint eYT bYk := disjoint_left.mpr (fun p hp hq => by
    have := hp.1
    change 13 / 10 < height p at hq
    linarith)
  have hNU : Disjoint eYU bYk := disjoint_left.mpr (fun p hp hq => by
    have := hp.1
    change 13 / 10 < height p at hq
    linarith)
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hSN
  · exact hSU
  · exact hSN.symm
  · exact (hij rfl).elim
  · exact hNU
  · exact hSU.symm
  · exact hNU.symm
  · exact (hij rfl).elim
theorem qqK : (⋃ i, fq2 i) = fq3ᶜ := by
  rw [zKG]
  ext p
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
end Poincare.Manifold.kG.Saddle.Nested
end
end
