/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Connected.Basic
import PoincareCore.Part392
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => Continuous
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContDiffOn
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => IsCompact
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => ConnectedSpace
local notation:max "Qk" => ContDiff
local notation:max "Ql" => TangentSpace
local notation:max "Qm" => MeasurableSpace
local notation:max "Qn" => NormedAddCommGroup
local notation:max "Qo" => ContMDiff
local notation:max "Qp" => ContDiffAt
local notation:max "Qq" => BorelSpace
local notation:max "Qr" => TangentBundle
local notation:max "Qs" => LinearIndependent
local notation:max "Qt" => DifferentiableAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff SchwartzMap
namespace PoincareMT
open Proofs.lT
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ
theorem ozd {r : ℝ} (hr : 0 < r)
    (u : aW → ℝ) (V : Fin 2 → aW → ℝ) (b v : ℝ → ℝ)
    (hu : IntegrableOn u (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}))
    (hV : ∀ i, IntegrableOn (V i) (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}))
    (hb : IntegrableOn b (Icc (-r) r)) (hv : IntegrableOn v (Icc (0 : ℝ) Real.pi))
    (alh : ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2),
      (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        V i z * test z + u z * fderiv ℝ test z (basis i)) =
        r * (∫ theta in (0 : ℝ)..Real.pi,
          v theta * test (r • lO theta) * lO theta i) -
        (basis 1) i * ∫ s in (-r)..r, b s * test (s • basis 0))
    (test : aW → ℝ) (af3 : Qk ℝ 1 test) (i : Fin 2) :
    (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
      V i z * test z + u z * fderiv ℝ test z (basis i)) =
      r * (∫ theta in (0 : ℝ)..Real.pi,
        v theta * test (r • lO theta) * lO theta i) -
      (basis 1) i * ∫ s in (-r)..r, b s * test (s • basis 0) := by
  let K := closedBall (0 : aW) r
  let L := K ∩ {z | 0 ≤ z 1}
  have hK : Qh K := isCompact_closedBall _ _
  have hL : Qh L := hK.inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have akM (j : ℕ) := uz5 hK af3
    (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j)
  choose g hg using akM
  have hmem : ∀ᵐ z ∂volume.restrict L, z ∈ K :=
    (ae_restrict_mem hL.measurableSet).mono fun _ h => h.1
  have dzR : Qc (fun z => fderiv ℝ test z (basis i)) :=
    (af3.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgD (j : ℕ) : Qc (fun z => fderiv ℝ (g j) z (basis i)) :=
    ((g j).smooth 1).continuous_fderiv one_ne_zero |>.clm_apply continuous_const
  have lbr (j : ℕ) (z : aW) (hz : z ∈ K) :
      dist (fderiv ℝ (g j) z (basis i)) (fderiv ℝ test z (basis i)) ≤ (1 / 2 : ℝ) ^ j := by
    rw [dist_eq_norm]
    calc
      _ = ‖(fderiv ℝ (g j) z - fderiv ℝ test z) (basis i)‖ := rfl
      _ ≤ ‖fderiv ℝ (g j) z - fderiv ℝ test z‖ * ‖basis i‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 / 2 : ℝ) ^ j := by
        simpa only [EuclideanSpace.basisFun_apply, PiLp.norm_single, norm_one, mul_one,
          ← dist_eq_norm] using (hg j z hz).2.le
  have hval := jwF hK measurable_id hmem
    (hV i) (fun j => (g j).continuous) af3.continuous (fun j z hz => (hg j z hz).1.le)
  have hder := jwF hK measurable_id hmem
    hu hgD dzR lbr
  have jtu (phi : aW → ℝ) (jw : Qk ℝ 1 phi) :
      (∫ z in L, phi z * V i z) + (∫ z in L, fderiv ℝ phi z (basis i) * u z) =
      ∫ z in L, V i z * phi z + u z * fderiv ℝ phi z (basis i) := by
    have hc := (jw.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const : Qc (fun _ : aW => basis i))
    rw [← integral_add ((hV i).continuousOn_mul jw.continuous.continuousOn hL)
      (hu.continuousOn_mul hc.continuousOn hL)]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by ring
  have hleft := hval.add hder
  change Tendsto (fun j => (∫ z in L, g j z * V i z) +
    ∫ z in L, fderiv ℝ (g j) z (basis i) * u z) atTop
      (𝓝 ((∫ z in L, test z * V i z) +
        ∫ z in L, fderiv ℝ test z (basis i) * u z)) at hleft
  simp only [jtu test af3, jtu _ ((g _).smooth 1)] at hleft
  let q := fun theta => r • lO theta
  have hqc : Qc q :=
    (continuous_const : Qc (fun _ : ℝ => r)).smul aDi.continuous
  have hqK : ∀ᵐ theta ∂volume.restrict (Icc (0 : ℝ) Real.pi), q theta ∈ K :=
    Eventually.of_forall fun theta => by
      simp [K, q, norm_smul, amC, abs_of_pos hr]
  have aiL : IntegrableOn (fun theta => v theta * lO theta i)
      (Icc (0 : ℝ) Real.pi) := hv.mul_continuousOn
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      aDi.continuous).continuousOn) isCompact_Icc
  have afn := jwF hK hqc.measurable hqK
    aiL (fun j => (g j).continuous) af3.continuous (fun j z hz => (hg j z hz).1.le)
  have uz6 (phi : aW → ℝ) :
      (∫ theta in Icc (0 : ℝ) Real.pi, phi (q theta) * (v theta * lO theta i)) =
      ∫ theta in (0 : ℝ)..Real.pi,
        v theta * phi (r • lO theta) * lO theta i := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    exact Eventually.of_forall fun theta => by dsimp only [q]; ring
  change Tendsto (fun j => ∫ theta in Icc (0 : ℝ) Real.pi,
    g j (q theta) * (v theta * lO theta i)) atTop
      (𝓝 (∫ theta in Icc (0 : ℝ) Real.pi,
        test (q theta) * (v theta * lO theta i))) at afn
  simp only [uz6] at afn
  let l := fun s : ℝ => s • basis 0
  have hlc : Qc l := continuous_id.smul continuous_const
  have hlK : ∀ᵐ s ∂volume.restrict (Icc (-r) r), l s ∈ K := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [K, l, mem_closedBall_zero_iff, norm_smul, EuclideanSpace.basisFun_apply,
      PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] using abs_le.mpr hs
  have hdiam := jwF hK hlc.measurable hlK
    hb (fun j => (g j).continuous) af3.continuous (fun j z hz => (hg j z hz).1.le)
  have k4Q (phi : aW → ℝ) :
      (∫ s in Icc (-r) r, phi (l s) * b s) =
      ∫ s in (-r)..r, b s * phi (s • basis 0) := by
    rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r), ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae (Eventually.of_forall fun s => mul_comm _ _)
  change Tendsto (fun j => ∫ s in Icc (-r) r, g j (l s) * b s) atTop
    (𝓝 (∫ s in Icc (-r) r, test (l s) * b s)) at hdiam
  simp only [k4Q] at hdiam
  have hright := (afn.const_mul r).sub (hdiam.const_mul ((basis 1) i))
  exact tendsto_nhds_unique hleft (hright.congr fun j => (alh (g j) i).symm)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
private theorem oBz
    (sigma : aZI) : Qc sigma.map := by
  have zO : LipschitzWith
      (NNReal.mk sigma.axD sigma.aLK) sigma.map := by
    intro x y
    have hE := ENNReal.ofReal_le_ofReal (sigma.dmq x y)
    rw [ENNReal.ofReal_mul sigma.aLK] at hE
    simpa only [edist_dist, Real.dist_eq, ENNReal.coe_nnreal_eq, NNReal.coe_mk] using hE
  exact zO.continuous
theorem k62
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
    (hc0 : Qc c0)
    (uwO : ∀ x : ℝ, c0 (x + c9) = c0 x)
    (uwP : ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ x y : ℝ,
      g.edist (c0 x) (c0 y) ≤ ENNReal.ofReal Lc * ENNReal.ofReal |x - y|)
    (hc1 : Qc c1)
    (uwQ : ∀ x : ℝ, c1 (x + c9) = c1 x)
    (uwR : ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ x y : ℝ,
      g.edist (c1 x) (c1 y) ≤ ENNReal.ofReal Lc * ENNReal.ofReal |x - y|) :
    oub g c0 c1 := by
  intro aie ajd A
  have bb1 : Qc aie.map := oBz aie
  have bCk : Qc ajd.map := oBz ajd
  have uwS : ∃ Ls : ℝ, 0 ≤ Ls ∧ ∀ x y : ℝ,
      |aie.map x - aie.map y| ≤ Ls * |x - y| := by
    exact ⟨aie.axD, aie.aLK,
      aie.dmq⟩
  have uwT : ∃ Ls : ℝ, 0 ≤ Ls ∧ ∀ x y : ℝ,
      |ajd.map x - ajd.map y| ≤ Ls * |x - y| := by
    exact ⟨ajd.axD, ajd.aLK,
      ajd.dmq⟩
  obtain ⟨C0, ae1d, uwU⟩ := h7g g c0 aie.map
    hc0 uwO uwP bb1 aie.bz4 uwS
  obtain ⟨C1, ae1e, uwV⟩ := h7g g c1 ajd.map
    hc1 uwQ uwR bCk ajd.bz4 uwT
  obtain ⟨D, jwa, gma⟩ := dPJ C0 A
  let oBA := fJ0 C1
  obtain ⟨E, feJ, uwW⟩ := dPJ D oBA
  refine ⟨E, ?_⟩
  calc
    E.area = D.area + oBA.area := uwW
    _ = (C0.area + A.area) + C1.area := by
      rw [gtW, gma]
    _ = A.area := by rw [uwU, uwV]; ring
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem uu3
    {g : RiemannianMetric n M} (c0 c1 : ℝ → ℝ → M)
    (aie ajd : aZI)
    (bb1 : Qk ℝ 1 aie.map) (bCk : Qk ℝ 1 ajd.map)
    (A : agw g (c0 0 ∘ aie.map) (c1 0 ∘ ajd.map))
    (hA : Qg (𝓡 2) (𝓡 n) 1 A.map pJ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hc0 : Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (Function.uncurry c0)
      (Ioo (-epsilon) epsilon ×ˢ univ))
    (hc1 : Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (Function.uncurry c1)
      (Ioo (-epsilon) epsilon ×ˢ univ))
    (hp0 : ∀ s, Function.Periodic (c0 s) c9)
    (hp1 : ∀ s, Function.Periodic (c1 s) c9) :
    ∃ d : ℕ, ∃ h : aW → Qa ℝ (Fin d),
      Qf ℝ 1 h pJ ∧
      ∃ delta : ℝ, 0 < delta ∧ ∃ O : Set (EuclideanSpace ℝ (Fin d)),
        IsOpen O ∧ MapsTo h pJ O ∧
        ∃ dQ : ℝ × Qa ℝ (Fin d) → M,
          Qg ((𝓘(ℝ, ℝ)).prod (𝓡 d)) (𝓡 n) ∞ dQ
            (Ioo (-delta) delta ×ˢ O) ∧
          (∀ p, dQ (0, h p) = A.map p) ∧
          (∀ s x y, dQ (s, h (g8 (x + c9) y)) =
            dQ (s, h (g8 x y))) ∧
          (∀ s x, dQ (s, h (g8 x 0)) = c0 s (aie.map x)) ∧
          (∀ s x, dQ (s, h (g8 x 1)) = c1 s (ajd.map x)) ∧
          ∀ s ∈ Ioo (-delta) delta, ∀ g' : RiemannianMetric n M,
            ∃ B : agw g' (c0 s ∘ aie.map) (c1 s ∘ ajd.map),
              EqOn B.map (fun p => dQ (s, h p)) pJ ∧
              B.area = cfH g' (fun p => dQ (s, h p)) := by
  let : Nonempty M := ⟨A.map 0⟩
  obtain ⟨d, e, he, hemb, hinj⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  obtain ⟨V, rho, hV, heV, jD, bEJ, -, -⟩ :=
    u9.czj e hemb he hinj
  let h := h8l e A.map aie.map ajd.map
  let W := h8m e c0 c1
  let dQ := rho ∘ W
  have hh : Qf ℝ 1 h pJ :=
    uu4 he hA bb1 bCk
  have hzero : (0 : ℝ) ∈ Ioo (-epsilon) epsilon := ⟨by linarith, hepsilon⟩
  have hW := uu5 he hzero c0 c1 hc0 hc1
  have aRb (p : aW) : W (0, h p) = e (A.map p) := by
    change h8m e c0 c1
      (0, h8l e A.map aie.map ajd.map p) = _
    rw [oAX]
    simp only [sub_self, smul_zero, add_zero]
  let K := h '' pJ
  have hK : Qh K := aR3.image_of_continuousOn hh.continuousOn
  have hopen : IsOpen ((Ioo (-epsilon) epsilon ×ˢ univ) ∩ W ⁻¹' V) :=
    hW.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) hV
  have ajU : ({0} : Set ℝ) ×ˢ K ⊆ (Ioo (-epsilon) epsilon ×ˢ univ) ∩ W ⁻¹' V := by
    rintro ⟨s, q⟩ ⟨hs, p, hp, rfl⟩
    rcases mem_singleton_iff.mp hs with rfl
    exact ⟨⟨hzero, mem_univ _⟩, by rw [mem_preimage, aRb]; exact heV (mem_range_self _)⟩
  obtain ⟨J, O, hJ, hO, h0J, hKO, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hK hopen ajU
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp
    (hJ.mem_nhds (h0J (mem_singleton 0)))
  have cQ : Ioo (-delta) delta ⊆ J := by
    intro s hs
    apply hball
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using hs
  have hsubset : Ioo (-delta) delta ×ˢ O ⊆
      (Ioo (-epsilon) epsilon ×ˢ univ) ∩ W ⁻¹' V :=
    (prod_mono_left cQ).trans hprod
  have aaV : Qg ((𝓘(ℝ, ℝ)).prod (𝓡 (d + 3))) (𝓡 n) ∞ dQ
      (Ioo (-delta) delta ×ˢ O) := by
    have l7 := jD.comp (hW.mono (hsubset.trans inter_subset_left)).contMDiffOn
      (fun _ hq => (hsubset hq).2)
    simpa +instances only [modelWithCornersSelf_prod, chartedSpaceSelf_prod] using! l7
  have hmap : MapsTo h pJ O := fun p hp => hKO (mem_image_of_mem h hp)
  have hbase (p : aW) : dQ (0, h p) = A.map p := by
    change rho (W (0, h p)) = A.map p
    rw [aRb, bEJ]
  have oA (s : ℝ) (p : aW) : dQ (s, h p) =
      rho (e (A.map p) + (1 - p 1) •
        (e (c0 s (aie.map (p 0))) - e (c0 0 (aie.map (p 0)))) +
        p 1 • (e (c1 s (ajd.map (p 0))) - e (c1 0 (ajd.map (p 0))))) :=
    congrArg rho (oAX e c0 c1 A.map aie.map ajd.map s p)
  have hper (s x y : ℝ) : dQ (s, h (g8 (x + c9) y)) =
      dQ (s, h (g8 x y)) := by
    rw [oA, oA, A.periodic]
    change rho (e (A.map (g8 x y)) + (1 - y) •
      (e (c0 s (aie.map (x + c9))) - e (c0 0 (aie.map (x + c9)))) +
      y • (e (c1 s (ajd.map (x + c9))) - e (c1 0 (ajd.map (x + c9))))) = _
    rw [aie.bz4, ajd.bz4, hp0 s (aie.map x),
      hp0 0 (aie.map x), hp1 s (ajd.map x), hp1 0 (ajd.map x)]
    rfl
  have hlo (s x : ℝ) : dQ (s, h (g8 x 0)) = c0 s (aie.map x) := by
    rw [oA, A.bFl]
    change rho (e (c0 0 (aie.map x)) + (1 - (0 : ℝ)) •
      (e (c0 s (aie.map x)) - e (c0 0 (aie.map x))) +
      (0 : ℝ) • (e (c1 s (ajd.map x)) - e (c1 0 (ajd.map x)))) = _
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    have heq : e (c0 0 (aie.map x)) +
        (e (c0 s (aie.map x)) - e (c0 0 (aie.map x))) = e (c0 s (aie.map x)) := by abel
    rw [heq, bEJ]
  have hhi (s x : ℝ) : dQ (s, h (g8 x 1)) = c1 s (ajd.map x) := by
    rw [oA, A.bLx]
    change rho (e (c1 0 (ajd.map x)) + (1 - (1 : ℝ)) •
      (e (c0 s (aie.map x)) - e (c0 0 (aie.map x))) +
      (1 : ℝ) • (e (c1 s (ajd.map x)) - e (c1 0 (ajd.map x)))) = _
    simp only [sub_self, zero_smul, add_zero, one_smul]
    have heq : e (c1 0 (ajd.map x)) +
        (e (c1 s (ajd.map x)) - e (c1 0 (ajd.map x))) = e (c1 s (ajd.map x)) := by abel
    rw [heq, bEJ]
  refine ⟨d + 3, h, hh, delta, hdelta, O, hO, hmap, dQ, aaV, hbase, hper, hlo, hhi, ?_⟩
  intro s hs g'
  have sO : Qg (𝓡 2) (𝓡 n) 1 (fun p => dQ (s, h p)) pJ :=
    (aaV.of_le (by simp)).comp (contMDiffOn_const.prodMk hh.contMDiffOn)
      (fun _ hp => ⟨hs, hmap hp⟩)
  have bO1 : Function.Periodic (c0 s ∘ aie.map) c9 := by
    intro x
    simp only [Function.comp_apply, aie.bz4]
    exact hp0 s (aie.map x)
  have bLF : Function.Periodic (c1 s ∘ ajd.map) c9 := by
    intro x
    simp only [Function.comp_apply, ajd.bz4]
    exact hp1 s (ajd.map x)
  obtain ⟨B, hB⟩ := ouB g' bO1 bLF
    (fun p => dQ (s, h p)) sO
    (fun y _ => by simpa only [zero_add] using hper s 0 y)
    (fun x _ => hlo s x) (fun x _ => hhi s x)
  exact ⟨B, hB, integral_congr_ae (uoN g' hB)⟩
end PoincareMT
end
end
section
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace PoincareMT.bs8
open aqW
variable {C : Type*} [Qn C] [NormedSpace ℝ C]
  [CompleteSpace C] [ProperSpace C]
theorem k3W {v d : ℝ → C}
    {v0 : C} {g : C → ℝ}
    {r ρ a b s : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hab : a < b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hg : ContDiffOn ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (hvb : MapsTo v (Icc a b) (closedBall 0 ρ))
    (hd : IntervalIntegrable d volume a b)
    (hinc : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, v u - v t = ∫ θ in t..u, d θ)
    (hs : s ∈ Icc 0 r) :
    let c := asZ r v0 v s
    AbsolutelyContinuousOnInterval (g ∘ c) a b ∧
      (∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (g ∘ c) (fderiv ℝ g (c t) ((s / r) • d t)) t) ∧
      IntervalIntegrable (fun t => fderiv ℝ g (c t) ((s / r) • d t)) volume a b ∧
      ∀ t ∈ Icc a b, ∀ u ∈ Icc a b,
        g (c u) - g (c t) = ∫ θ in t..u, fderiv ℝ g (c θ) ((s / r) • d θ) := by
  let c := asZ r v0 v s
  have hball : closedBall (0 : C) ρ ⊆ ball 0 (2 * ρ) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨K, hK⟩ := (hg.mono hball).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hc : MapsTo c (Icc a b) (closedBall 0 ρ) :=
    fun t ht => cfI hr h0 (hvb ht) hs
  have hgD (t : ℝ) (ht : t ∈ Icc a b) : DifferentiableAt ℝ g (c t) :=
    (hg.contDiffAt (isOpen_ball.mem_nhds (hball (hc ht)))).differentiableAt one_ne_zero
  exact jsM hab (oom hv r v0 s) hK
    (by simpa only [uIcc_of_le hab.le] using hc) hgD (hd.smul (s / r))
    (oon hinc r v0 s)
end PoincareMT.bs8
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric Topology
open scoped Topology Manifold
namespace PoincareMT
local notation "S" => interior pJ
theorem oAe {x r : ℝ}
    (hx : r < x) (hP : x + r < c9) (hr : r < 1) :
    M64.d6C x r = closedBall (g8 x 0) r ∩ S := by
  apply Subset.antisymm
  · intro p hp
    exact ⟨hp.1, M64.ozx hx hP hr hp⟩
  · intro p hp
    exact ⟨hp.1, ((aZJ p).mp hp.2).2.2.1⟩
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
namespace amP
def cHE (A : amP (n := n) e c0 c1)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (x r : ℝ) : ℝ :=
  ∫ p in closedBall (g8 x 0) r ∩ S,
    (B (A.map p) (A.column 0 p) (A.column 0 p) +
      B (A.map p) (A.column 1 p) (A.column 1 p)) / 2
def eMQ (A : amP (n := n) e c0 c1) (x r : ℝ) : ℝ :=
  ∫ theta in Icc (0 : ℝ) Real.pi,
    ‖M64.guN x r (fun i p => A.column i p) theta‖ ^ 2
theorem ozN (A : amP (n := n) e c0 c1)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B) (hei : IsEmbedding e)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound) (hpos : ∀ q v, 0 ≤ B q v v)
    (x : ℝ) : Monotone (A.cHE B x) := by
  intro r R hrR
  exact setIntegral_mono_set ((A.boa B hB hei hb).mono_set inter_subset_right)
    (ae_of_all _ (fun p => div_nonneg (add_nonneg (hpos _ _) (hpos _ _)) (by norm_num)))
    (ae_of_all _ (inter_subset_inter_left _ (closedBall_subset_closedBall hrR)))
theorem usa (A : amP (n := n) e c0 c1)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B) (hei : IsEmbedding e)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound) (hpos : ∀ q v, 0 ≤ B q v v) (x r : ℝ) :
    A.cHE B x r ≤ A.energy B :=
  setIntegral_mono_set (A.boa B hB hei hb)
    (ae_of_all _ (fun p => div_nonneg (add_nonneg (hpos _ _) (hpos _ _)) (by norm_num)))
    (ae_of_all _ inter_subset_right)
theorem ug5 (A : amP (n := n) e c0 c1)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B) (hei : IsEmbedding e)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound) (hpos : ∀ q v, 0 ≤ B q v v)
    {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * B q v v) (x r : ℝ) (i : Fin 2) :
    (∫ p in closedBall (g8 x 0) r ∩ S, ‖A.column i p‖ ^ 2) ≤
      2 * C * A.cHE B x r := by
  have hEi := (A.boa B hB hei hb).mono_set
    (show closedBall (g8 x 0) r ∩ S ⊆ S from inter_subset_right)
  have utE : IntegrableOn (fun p => ‖A.column i p‖ ^ 2) S :=
    (Lp.memLp (A.column i)).norm.integrable_sq
  unfold cHE
  rw [← integral_const_mul]
  apply integral_mono_ae (utE.mono_set inter_subset_right) (hEi.const_mul _)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (show closedBall (g8 x 0) r ∩ S ⊆ S from inter_subset_right) (A.tangent i)] with p hp
  have hc := atg (A.map p) (A.column i p) hp
  have h0 := mul_nonneg hC (hpos (A.map p) (A.column 0 p))
  have h1 := mul_nonneg hC (hpos (A.map p) (A.column 1 p))
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hc ⊢ <;> nlinarith
end amP
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem ouy
    {e : M → E} (he : Qo (𝓡 n) (𝓡 m) ∞ e)
    (yA : q6.aKE (n := n) e) {c : ℝ → M}
    (hc : Qo 𝓘(ℝ, ℝ) (𝓡 n) 1 c)
    (l7 : ∀ t, jV (n := n) c t ≠ 0) (t : ℝ) :
    deriv (e ∘ c) t ≠ 0 := by
  have hchain := mfderiv_comp_apply t ((he (c t)).mdifferentiableAt (by simp))
    ((hc t).mdifferentiableAt (by norm_num)) (1 : ℝ)
  rw [mfderiv_eq_fderiv] at hchain
  change fderiv ℝ (e ∘ c) t 1 =
    mfderiv (𝓡 n) (𝓡 m) e (c t) (jV c t) at hchain
  rw [fderiv_apply_one_eq_deriv] at hchain
  intro hz
  apply l7 t
  apply q6.nTL he yA (c t)
  rw [← hchain, hz, map_zero]
theorem ouz
    {e : M → E} (he : Qo (𝓡 n) (𝓡 m) ∞ e)
    (yA : q6.aKE (n := n) e) {c : ℝ → M}
    (hc : Qo 𝓘(ℝ, ℝ) (𝓡 n) 1 c)
    (l7 : ∀ t, jV (n := n) c t ≠ 0)
    {phi : ℝ → ℝ} (jw : Qc phi) (hm : Monotone phi)
    (p8 : ∀ x, phi (x + c9) = phi x + c9)
    {U : aW → M} (hU : Qg (𝓡 2) (𝓡 n) 1 U pJ)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (htrace : ∀ x ∈ Icc (0 : ℝ) c9, U (g8 x y) = c (phi x)) :
    ∃ sigma : aZI, sigma.map = phi := by
  have he1 : ContMDiff (𝓡 n) (𝓡 m) 1 e := he.of_le (by simp)
  have auN : Qk ℝ 1 (e ∘ c) := (he1.comp hc).contDiff
  have k7c : Qf ℝ 1 (e ∘ U) pJ :=
    (he1.comp_contMDiffOn hU).contDiffOn
  have mJ : Qk ℝ 1 (fun x : ℝ => g8 x y) := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · simpa [g8] using! (contDiff_id : ContDiff ℝ 1 (id : ℝ → ℝ))
    · simpa [g8] using (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => y))
  have hmaps : MapsTo (fun x : ℝ => g8 x y) (Icc (0 : ℝ) c9)
      pJ := fun _ hx => ⟨hx.1, hx.2, hy⟩
  have hcomp : Qf ℝ 1 ((e ∘ c) ∘ phi) (Icc (0 : ℝ) c9) :=
    (k7c.comp mJ.contDiffOn hmaps).congr
      (fun x hx => congrArg e (htrace x hx).symm)
  obtain ⟨K, hK⟩ := ueu jw.continuousOn auN
    (ouy he yA hc l7) hcomp
  have hP : 0 < c9 := by unfold c9; positivity
  have ahv := ouA hP hm p8 hK
  refine ⟨⟨phi, hm, p8, K, K.coe_nonneg, ?_⟩, rfl⟩
  intro x z
  simpa only [Real.dist_eq] using ahv.dist_le_mul x z
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT
noncomputable def aZI.comp
    (outer inner : aZI) : aZI where
  map := outer.map ∘ inner.map
  monotone := outer.monotone.comp inner.monotone
  bz4 := by
    intro x
    change outer.map (inner.map (x + c9)) =
      outer.map (inner.map x) + c9
    rw [inner.bz4, outer.bz4]
  axD := outer.axD * inner.axD
  aLK := mul_nonneg outer.aLK
    inner.aLK
  dmq := by
    intro x y
    calc
      |(outer.map ∘ inner.map) x - (outer.map ∘ inner.map) y| ≤
          outer.axD * |inner.map x - inner.map y| := by
        simpa only [Function.comp_apply] using outer.dmq (inner.map x) (inner.map y)
      _ ≤ outer.axD *
          (inner.axD * |x - y|) := by
        exact mul_le_mul_of_nonneg_left (inner.dmq x y)
          outer.aLK
      _ = (outer.axD * inner.axD) * |x - y| := by ring
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
theorem up6
    {X E : Type*} [Qb X] [Qn E]
    (e : X → E) (he : Qc e) (hinj : Function.Injective e)
    {c0 c1 : ℝ → X} (hc0 : Qc c0) (hc1 : Qc c1)
    (hp0 : Function.Periodic c0 c9) (hp1 : Function.Periodic c1 c9)
    (hdisjoint : Disjoint (range c0) (range c1)) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x y : ℝ, delta ≤ ‖e (c1 y) - e (c0 x)‖ ^ 2 := by
  let D := fun z : ℝ × ℝ => ‖e (c1 z.2) - e (c0 z.1)‖ ^ 2
  have hD1 : Qc (fun z : ℝ × ℝ => e (c1 z.2)) :=
    (he.comp hc1).comp continuous_snd
  have hD0 : Qc (fun z : ℝ × ℝ => e (c0 z.1)) :=
    (he.comp hc0).comp continuous_fst
  have hD : Qc D := (hD1.sub hD0).norm.pow 2
  have hP : 0 < c9 := by unfold c9; positivity
  have hne : (Icc (0 : ℝ) c9 ×ˢ Icc (0 : ℝ) c9).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hP.le⟩, ⟨le_rfl, hP.le⟩⟩
  have hK : Qh (Icc (0 : ℝ) c9 ×ˢ Icc (0 : ℝ) c9) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨z, -, hz⟩ := hK.exists_isMinOn hne hD.continuousOn
  have hneq : e (c1 z.2) - e (c0 z.1) ≠ 0 := by
    intro h
    have hh := hinj (sub_eq_zero.mp h)
    exact Set.disjoint_left.mp hdisjoint
      (show c0 z.1 ∈ range c0 from mem_range_self z.1)
      (show c0 z.1 ∈ range c1 from ⟨z.2, hh⟩)
  refine ⟨D z, sq_pos_of_pos (norm_pos_iff.mpr hneq), ?_⟩
  intro x y
  obtain ⟨x', hx', hxx⟩ := hp0.exists_mem_Ico₀ hP x
  obtain ⟨y', hy', hyy⟩ := hp1.exists_mem_Ico₀ hP y
  rw [hxx, hyy]
  exact hz (show (x', y') ∈ Icc (0 : ℝ) c9 ×ˢ Icc (0 : ℝ) c9 from
    ⟨Ico_subset_Icc_self hx', Ico_subset_Icc_self hy'⟩)
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M]
theorem ugr
    (g : RiemannianMetric n M) {c0 c1 : ℝ → M}
    (hc0 : Qo 𝓘(ℝ, ℝ) (𝓡 n) 1 c0)
    (hc1 : Qo 𝓘(ℝ, ℝ) (𝓡 n) 1 c1)
    (hp0 : Function.Periodic c0 c9) (hp1 : Function.Periodic c1 c9)
    (hdisjoint : Disjoint (range c0) (range c1)) :
    ∃ beta : ℝ, 0 < beta ∧
      ∀ aie ajd : aZI,
      Qk ℝ 1 aie.map → Qk ℝ 1 ajd.map →
      ∀ A : agw g (c0 ∘ aie.map) (c1 ∘ ajd.map),
      ∀ r : ℝ, 0 < r → beta * r⁻¹ ≤ cav g A r := by
  obtain ⟨m, e, he, hei, yA⟩ := q6.fEa (n := n) (M := M)
  have he1 : ContMDiff (𝓡 n) (𝓡 m) 1 e := he.of_le (by simp)
  obtain ⟨Q, K, hQ, -, hb, hpos, -, acN⟩ :=
    juM g e he1 yA
  obtain ⟨C, -, atg⟩ := ovJ g e he1 Q acN
  obtain ⟨delta, hdelta, hsep⟩ := up6 e he.continuous
    hei.injective hc0.continuous hc1.continuous hp0 hp1 hdisjoint
  have hC : 0 < max C 1 := lt_max_of_lt_right zero_lt_one
  have hP : 0 < c9 := by unfold c9; positivity
  let beta := c9 * delta / (2 * max C 1)
  refine ⟨beta, div_pos (mul_pos hP hdelta) (mul_pos (by norm_num) hC), ?_⟩
  intro aie ajd hs0 hs1 A r hr
  have up7 : Qk ℝ 1 (e ∘ c0) := contMDiff_iff_contDiff.mp (he1.comp hc0)
  have up8 : Qk ℝ 1 (e ∘ c1) := contMDiff_iff_contDiff.mp (he1.comp hc1)
  have hd : Qk ℝ 1 (fun x => e ((c1 ∘ ajd.map) x) -
      e ((c0 ∘ aie.map) x)) := (up8.comp hs1).sub (up7.comp hs0)
  obtain ⟨W, hmap, hcol⟩ := juK A e he1
  have hWE := oxS A e he1 Q
    (h6Z g e he1 Q acN) W hmap hcol r
  have aJ1 := W.unA Q hQ hei.isEmbedding hb
    hpos atg hd hr
  have hint : c9 * delta ≤ ∫ x in Icc (0 : ℝ) c9,
      ‖e ((c1 ∘ ajd.map) x) - e ((c0 ∘ aie.map) x)‖ ^ 2 := by
    calc
      _ = ∫ _x in Icc (0 : ℝ) c9, delta := by simp [hP.le]
      _ ≤ _ := by
        apply integral_mono
          (show IntegrableOn (fun _ : ℝ => delta) (Icc (0 : ℝ) c9) volume from
            integrableOn_const isCompact_Icc.measure_ne_top)
          ((hd.continuous.norm.pow 2).integrableOn_Icc)
        intro x
        exact hsep (aie.map x) (ajd.map x)
  calc
    beta * r⁻¹ = (r⁻¹ / (2 * max C 1)) * (c9 * delta) := by dsimp [beta]; ring
    _ ≤ (r⁻¹ / (2 * max C 1)) * ∫ x in Icc (0 : ℝ) c9,
        ‖e ((c1 ∘ ajd.map) x) - e ((c0 ∘ aie.map) x)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ ≤ W.anI Q r := aJ1
    _ = cav g A r := hWE
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
private theorem oy0
    (g : RiemannianMetric n M) (f : aW → M)
    {r : ℝ} (hr : 0 < r) (z : aW)
    (jg : r * xZ g f z 0 0 =
      r⁻¹ * xZ g f z 1 1)
    (horth : xZ g f z 0 1 = 0) :
    (r * xZ g f z 0 0 +
      r⁻¹ * xZ g f z 1 1) / 2 =
      abV g f z := by
  let a := xZ g f z 0 0
  let b := xZ g f z 1 1
  have ha : 0 ≤ a := bZU g f z 0
  have hb : 0 ≤ b := bZU g f z 1
  have hrne : r ≠ 0 := ne_of_gt hr
  have bvy : b = r ^ 2 * a := by
    calc
      b = (r * r⁻¹) * b := by rw [mul_inv_cancel₀ hrne, one_mul]
      _ = r * (r⁻¹ * b) := by ring
      _ = r * (r * a) := by rw [← jg]
      _ = r ^ 2 * a := by ring
  have hdet : Matrix.det (xZ g f z) = (r * a) ^ 2 := by
    rw [Matrix.det_fin_two, d3x g f z 1 0, horth]
    simp only [zero_mul, sub_zero]
    change a * b = (r * a) ^ 2
    rw [bvy]
    ring
  have hnonneg : 0 ≤ r * a := mul_nonneg hr.le ha
  have aeW : abV g f z = r * a := by
    unfold abV
    rw [hdet, max_eq_right (sq_nonneg _), Real.sqrt_sq_eq_abs,
      abs_of_nonneg hnonneg]
  rw [aeW]
  rw [← jg]
  ring
theorem h6K
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
    (A : agw g c0 c1) {r : ℝ} (hr : 0 < r)
    (abP : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0) :
    cav g A r = A.area := by
  unfold cav agw.area cfH
  apply integral_congr_ae
  filter_upwards [abP] with p hp
  exact oy0 g A.map hr p hp.1 hp.2
theorem oy1
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
    (A : agw g c0 c1) {r : ℝ} (hr : 0 < r)
    (abP : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0) :
    IntegrableOn (fun p => (r * xZ g A.map p 0 0 +
      r⁻¹ * xZ g A.map p 1 1) / 2) pJ volume := by
  apply A.a2y.congr
  filter_upwards [abP] with p hp
  exact (oy0 g A.map hr p hp.1 hp.2).symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
structure ah9 (e : M → E) (R : E →L[ℝ] aW)
    (c0 c1 : ℝ → M) (H0 H1 : ℝ ≃o ℝ) (k D : ℝ) where
  arz : ℝ → ℝ
  aBB : ℝ → ℝ
  c9X : Monotone arz
  c9Y : Monotone aBB
  cQr : ∀ x, arz (x + c9) = arz x + c9
  cQs : ∀ x, aBB (x + c9) = aBB x + c9
  d6p : arz 0 ∈ Icc (0 : ℝ) c9
  d6q : aBB 0 ∈ Icc (0 : ℝ) c9
  annulus : amP (n := n) e (c0 ∘ arz) (c1 ∘ aBB)
  phase : Lp ℝ 2 mu
  azH : Fin 2 → Lp ℝ 2 mu
  cZU : ∀ i, aaK i (azH i) phase S
  cay : (fun p => R (e (annulus.map p))) =ᵐ[mu]
    fun p => lO (k * phase p)
  offset : ℝ
  dPR : lO (k * offset) = lO 0
  csK : ∀ phi : aW → ℝ, Qk ℝ 1 phi →
    (∫ p in S, phi p * azH 1 p) + (∫ p in S, fderiv ℝ phi p e1 * phase p) =
      ∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 1) * (H1 (aBB x) + offset) -
          phi (g8 x 0) * H0 (arz x)
  czU : ∀ phi : aW → ℝ, Qk ℝ 1 phi →
    (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
    (∫ p in S, phi p * azH 0 p) + (∫ p in S, fderiv ℝ phi p e0 * phase p) =
      D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s)
namespace ah9
variable {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
theorem cQq
    (A : ah9 (n := n) (m := m) e R c0 c1 H0 H1 k D)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + D)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + D) :
    Qc A.arz ∧ Qc A.aBB := by
  let b0 := fun x => H0 (A.arz x)
  let b1 := fun x => H1 (A.aBB x) + A.offset
  have hb0 : Monotone b0 := H0.monotone.comp A.c9X
  have hb1 : Monotone b1 := (H1.monotone.comp A.c9Y).add_const _
  have hp0 (x : ℝ) : b0 (x + c9) = b0 x + D := by
    dsimp only [b0]
    rw [A.cQr, hH0]
  have hp1 (x : ℝ) : b1 (x + c9) = b1 x + D := by
    dsimp only [b1]
    rw [A.cQs, hH1]
    ring
  have hc0 : Qc b0 := by
    apply k9A A.phase
      (fun i => A.azH i) b0 D (fun i => Lp.memLp (A.azH i)) hb0 hp0 A.czU
    intro phi jw htop
    simpa only [htop, zero_mul, zero_sub, integral_neg, b0] using A.csK phi jw
  have hc1 : Qc b1 := by
    apply ozr A.phase
      (fun i => A.azH i) b1 D (fun i => Lp.memLp (A.azH i)) hb1 hp1 A.czU
    intro phi jw acR
    simpa only [acR, zero_mul, sub_zero, b1] using A.csK phi jw
  constructor
  · have h := H0.symm.continuous.comp hc0
    simpa only [Function.comp_def, b0, OrderIso.symm_apply_apply] using h
  · have h := H1.symm.continuous.comp
      (hc1.sub (continuous_const : Qc (fun _ : ℝ => A.offset)))
    simpa only [Function.comp_def, b1, Pi.sub_apply, add_sub_cancel_right,
      OrderIso.symm_apply_apply] using h
end ah9
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n m : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem ugw
    (P : oY.ac5 F circumference)
    (e : M → Qa ℝ (Fin m)) (he : Qo (𝓡 n) (𝓡 m) ∞ e) :
    ∃ (k : ℕ) (o : P.charts.Point → Qa ℝ (Fin k))
      (L : Qa ℝ (Fin k) →L[ℝ] Qa ℝ (Fin m)),
      Qo (𝓡 (n + 1)) (𝓡 k) ∞ o ∧ IsClosedEmbedding o ∧
        q6.aKE (n := n + 1) o ∧
        ∀ q : P.charts.Point, L (o q) = e q.1 := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let := P.charts.chartedSpace
  obtain ⟨d, w, hw, hwi, yA⟩ :=
    q6.fEa (n := n + 1) (M := P.charts.Point)
  let A : Qa ℝ (Fin (m + d)) ≃L[ℝ]
      Qa ℝ (Fin m) × Qa ℝ (Fin d) :=
    EuclideanSpace.finAddEquivProd
  let o : P.charts.Point → Qa ℝ (Fin (m + d)) :=
    fun q => A.symm (e q.1, w q)
  let L : Qa ℝ (Fin (m + d)) →L[ℝ] Qa ℝ (Fin m) :=
    (ContinuousLinearMap.fst ℝ _ _).comp A.toContinuousLinearMap
  let R : Qa ℝ (Fin (m + d)) →L[ℝ] Qa ℝ (Fin d) :=
    (ContinuousLinearMap.snd ℝ _ _).comp A.toContinuousLinearMap
  have hL (q : P.charts.Point) : L (o q) = e q.1 := by
    change (A (A.symm (e q.1, w q))).1 = e q.1
    rw [A.apply_symm_apply]
  have hR (q : P.charts.Point) : R (o q) = w q := by
    change (A (A.symm (e q.1, w q))).2 = w q
    rw [A.apply_symm_apply]
  have hfst : Qo (𝓡 (n + 1)) (𝓡 n) ∞
      (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have ho : Qo (𝓡 (n + 1)) (𝓡 (m + d)) ∞ o :=
    A.symm.toDiffeomorph.contMDiff.comp ((he.comp hfst).prodMk_space hw)
  have hoi : Function.Injective o := by
    intro q q' h
    apply hwi.injective
    simpa only [hR] using congrArg R h
  refine ⟨m + d, o, L, ho, ho.continuous.isClosedEmbedding hoi, ?_, hL⟩
  intro q
  obtain ⟨b, hb, S, hS⟩ := yA q
  refine ⟨b, hb, S.comp R, ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, hR] using hS
end PoincareMT.M64
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT.agK
local notation "Cover" => ℝ × ℝ
theorem uja {f : Cover → Cover} {U : Set Cover}
    (hU : IsOpen U) (hd : ∀ z ∈ U, Qt ℝ f z)
    (ho : ∀ z ∈ U, 𝓝 (f z) ≤ map f (𝓝 z))
    {x y : Cover} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) (hfxy : f x = f y) :
    ∃ W : Set Cover, IsOpen W ∧ W.Nonempty ∧
      volume (f '' U) + volume W ≤ ∫⁻ z in U, ENNReal.ofReal |(fderiv ℝ f z).det| := by
  have h7k {S : Set Cover} (hS : IsOpen S) (hsub : S ⊆ U) : IsOpen (f '' S) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact ho z (hsub hz) (Filter.image_mem_map (hS.mem_nhds hz))
  obtain ⟨r, hr, cHm⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hU.mem_nhds hx) (isOpen_compl_singleton.mem_nhds hxy))
  let K := Metric.closedBall x r
  let R := U \ K
  have hKsub : K ⊆ U := fun z hz => (cHm hz).1
  have hyK : y ∉ K := by
    intro hyK
    exact (cHm hyK).2 rfl
  have hR : IsOpen R := hU.sdiff Metric.isClosed_closedBall
  have aJ4 : R ⊆ U := sdiff_subset
  have hIR : IsOpen (f '' R) := h7k hR aJ4
  let W := (f '' Metric.ball x r) ∩ (f '' R)
  have hW : IsOpen W := (h7k Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hKsub)).inter hIR
  have bxy : W.Nonempty := ⟨f x, ⟨x, Metric.mem_ball_self hr, rfl⟩,
    ⟨y, ⟨hy, hyK⟩, hfxy.symm⟩⟩
  have hWsub : W ⊆ (f '' K) ∩ (f '' R) :=
    inter_subset_inter (image_mono Metric.ball_subset_closedBall) subset_rfl
  have asY : K ∪ R = U := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact hKsub hz
      · exact hz.1
    · intro hz
      by_cases hzK : z ∈ K
      · exact Or.inl hzK
      · exact Or.inr ⟨hz, hzK⟩
  have htarget : f '' U = (f '' K) ∪ (f '' R) := by rw [← image_union, asY]
  have ujb := addHaar_image_le_lintegral_abs_det_fderiv volume
    (show MeasurableSet K from Metric.isClosed_closedBall.measurableSet)
    (fun z hz => (hd z (hKsub hz)).hasFDerivAt.hasFDerivWithinAt)
  have ujc := addHaar_image_le_lintegral_abs_det_fderiv volume hR.measurableSet
    (fun z hz => (hd z (aJ4 hz)).hasFDerivAt.hasFDerivWithinAt)
  have hdisjoint : Disjoint K R := by
    apply disjoint_left.mpr
    intro z hzK hzR
    exact hzR.2 hzK
  refine ⟨W, hW, bxy, ?_⟩
  calc
    volume (f '' U) + volume W ≤
        volume ((f '' K) ∪ (f '' R)) + volume ((f '' K) ∩ (f '' R)) := by
      rw [← htarget]
      have hmu : volume W ≤ volume ((f '' K) ∩ (f '' R)) := measure_mono hWsub
      exact add_le_add le_rfl hmu
    _ = volume (f '' K) + volume (f '' R) := measure_union_add_inter _ hIR.measurableSet
    _ ≤ (∫⁻ z in K, ENNReal.ofReal |(fderiv ℝ f z).det|) +
        ∫⁻ z in R, ENNReal.ofReal |(fderiv ℝ f z).det| := add_le_add ujb ujc
    _ = ∫⁻ z in U, ENNReal.ofReal |(fderiv ℝ f z).det| := by
      rw [← lintegral_union hR.measurableSet hdisjoint, asY]
theorem ujd {f : Cover → Cover} {U : Set Cover}
    (hU : IsOpen U) (hd : ∀ z ∈ U, Qt ℝ f z)
    (ho : ∀ z ∈ U, 𝓝 (f z) ≤ map f (𝓝 z))
    (himage : 1 ≤ volume (f '' U))
    (al5 : (∫⁻ z in U, ENNReal.ofReal |(fderiv ℝ f z).det|) ≤ 1) : InjOn f U := by
  intro x hx y hy hfxy
  by_contra hxy
  obtain ⟨W, hW, bxy, adq⟩ := uja hU hd ho hx hy hxy hfxy
  have mo : 0 < volume W := hW.measure_pos volume bxy
  have hsum : (1 : ℝ≥0∞) + volume W ≤ 1 + 0 := by
    simpa only [add_zero] using
      (add_le_add himage (le_refl (volume W))).trans (adq.trans al5)
  have hzero : volume W ≤ 0 := (ENNReal.add_le_add_iff_left (by norm_num)).mp hsum
  exact mo.not_ge hzero
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal
namespace PoincareMT.agK
private theorem oxo {f : ℝ → ℝ} (hf : Qk ℝ 1 f)
    {p : ℝ} (hp : 0 < p) (hshift : ∀ x, f (x + p) = f x + p) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  have p8 : Function.Periodic (deriv f) p := by
    intro x
    have hfun : (fun y => f (y + p)) = fun y => f y + p := funext hshift
    have h := ((hf.differentiable (by norm_num) (x + p)).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const p))
    have h' := (hf.differentiable (by norm_num) x).hasDerivAt.add_const p
    change HasDerivAt (fun y => f (y + p)) _ x at h
    rw [hfun] at h
    simpa only [mul_one] using h.unique h'
  obtain ⟨C, hC⟩ := (p8.compact_of_continuous hp.ne'
    (hf.continuous_deriv (by norm_num))).exists_bound_of_continuousOn continuousOn_id
  let K : ℝ≥0 := ⟨max 0 C, le_max_left _ _⟩
  refine ⟨K, lipschitzWith_of_nnnorm_deriv_le (hf.differentiable (by norm_num)) ?_⟩
  intro x
  change ‖deriv f x‖ ≤ max 0 C
  exact (hC _ ⟨x, rfl⟩).trans (le_max_right _ _)
theorem ulV
    {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x) (hdc : Qc d)
    (akF : ∀ x, 0 < d x) {p : ℝ} (hp : 0 < p)
    (hshift : ∀ x, f (x + p) = f x + p) :
    ∃ phi : ℝ ≃ₜ ℝ,
      (phi : ℝ → ℝ) = f ∧ StrictMono phi ∧ StrictMono phi.symm ∧
      Qk ℝ 1 (phi : ℝ → ℝ) ∧ Qk ℝ 1 (phi.symm : ℝ → ℝ) ∧
      (∀ x, phi (x + p) = phi x + p) ∧
      (∀ y, phi.symm (y + p) = phi.symm y + p) ∧
      (∀ y, HasDerivAt phi.symm (d (phi.symm y))⁻¹ y) ∧
      ∃ K L : ℝ≥0, LipschitzWith K phi ∧ LipschitzWith L phi.symm := by
  have hderiv : deriv f = d := funext (fun x => (hd x).deriv)
  have hf : Qk ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hd x).differentiableAt, hderiv ▸ hdc⟩
  have hmono : StrictMono f := strictMono_of_hasDerivAt_pos hd akF
  have p8 : Function.Periodic (fun x => f x - x) p := by
    intro x
    change f (x + p) - (x + p) = f x - x
    rw [hshift]
    ring
  obtain ⟨C, hC⟩ := (p8.compact_of_continuous hp.ne'
    (hf.continuous.sub continuous_id)).exists_bound_of_continuousOn continuousOn_id
  have hbound (x : ℝ) : |f x - x| ≤ C := hC _ ⟨x, rfl⟩
  have htop : Tendsto f atTop atTop := by
    apply tendsto_atTop_mono (f := fun x : ℝ => x - C) (fun x => ?_)
      (by simpa only [sub_eq_add_neg, id_eq] using
        tendsto_atTop_add_const_right atTop (-C) tendsto_id)
    have h := (abs_le.mp (hbound x)).1
    linarith
  have hbot : Tendsto f atBot atBot := by
    apply tendsto_atBot_mono (f := fun x : ℝ => x + C) (fun x => ?_)
      (tendsto_atBot_add_const_right atBot C tendsto_id)
    have h := (abs_le.mp (hbound x)).2
    linarith
  have hsurj : Function.Surjective f := hf.continuous.surjective htop hbot
  let orderIso := StrictMono.orderIsoOfSurjective f hmono hsurj
  let phi : ℝ ≃ₜ ℝ := orderIso.toHomeomorph
  have jw (x : ℝ) : HasDerivAt phi (d x) x := hd x
  have bK0 : Qk ℝ 1 (phi : ℝ → ℝ) := hf
  have bfy : Qk ℝ 1 (phi.symm : ℝ → ℝ) :=
    phi.contDiff_symm_deriv (fun x => (akF x).ne') jw bK0
  have dy8 (y : ℝ) : phi.symm (y + p) = phi.symm y + p := by
    apply phi.injective
    rw [phi.apply_symm_apply]
    change y + p = f (phi.symm y + p)
    rw [hshift]
    exact congrArg (fun z : ℝ => z + p) (phi.apply_symm_apply y).symm
  obtain ⟨K, hK⟩ := oxo bK0 hp hshift
  obtain ⟨L, hL⟩ := oxo bfy hp dy8
  refine ⟨phi, rfl, orderIso.strictMono, orderIso.symm.strictMono, bK0, bfy,
    hshift, dy8, ?_, K, L, hK, hL⟩
  intro y
  exact (jw (phi.symm y)).of_local_left_inverse phi.symm.continuous.continuousAt
    (akF _).ne' (Eventually.of_forall phi.apply_symm_apply)
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT
theorem uFM
    {e : d6 → d6} {R a b radius : ℝ}
    (he : Qi e (closedBall 0 R))
    {B : Set d6} (hB : IsClosed B)
    (hunique : ∀ s ∈ Icc a b, ∃! v : d6,
      (‖v‖ ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ B) ∧
        e v = r9 radius s) :
    ∃ u : ℝ → d6, Qi u (Icc a b) ∧
      (∀ s ∈ Icc a b, ‖u s‖ ≤ R) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, e (t • u s) ∈ B) ∧
      ∀ s ∈ Icc a b, e (u s) = r9 radius s := by
  classical
  let C : Set d6 :=
    {v | ‖v‖ ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ B}
  have hC : Qh C := oCU he hB
  have heC : Qi e C := he.mono (by
    intro v hv
    simpa only [mem_closedBall, dist_zero_right] using hv.1)
  obtain ⟨v, hv, hvC⟩ := uAK
    hC heC isCompact_Icc (bqB radius).continuous.continuousOn
    hunique
  let u : ℝ → d6 := fun s => if hs : s ∈ Icc a b then v ⟨s, hs⟩ else 0
  have hu (s : ℝ) (hs : s ∈ Icc a b) : u s = v ⟨s, hs⟩ := dif_pos hs
  have huc : Qi u (Icc a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hv.congr (fun s => (hu s s.property).symm)
  refine ⟨u, huc, ?_, ?_, ?_⟩
  · intro s hs
    rw [hu s hs]
    exact (hvC ⟨s, hs⟩).1.1
  · intro s hs t ht
    rw [hu s hs]
    exact (hvC ⟨s, hs⟩).1.2 t ht
  · intro s hs
    rw [hu s hs]
    exact (hvC ⟨s, hs⟩).2
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uFH
    (N : ajz) (K : ℝ) (hK : N.aW9 K)
    {e : d6 → d6} {U : Set d6}
    (hU : IsOpen U) (hzero : (0 : d6) ∈ U)
    (he : Qg (𝓡 2) (𝓡 2) ∞ e U)
    (ow : ∀ v ∈ U, N.metric.og (fun s : ℝ => e (s • v))
      {s | s • v ∈ U})
    (d7 : ∀ v w : d6,
      N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 v)
        (mfderiv (𝓡 2) (𝓡 2) e 0 w) = inner ℝ v w)
    (afr : ∀ v ∈ U, ∀ w : d6,
      N.metric.c7 e v v w = inner ℝ v w)
    (ab8 : ∀ v ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ U)
    {R a b : ℝ}
    (hangle : Real.sqrt (max K 1) * R ≤ Real.pi / 4)
    {u : ℝ → d6} (hab : a ≤ b)
    (hu : Qi u (Icc a b)) (azI : MapsTo u (Icc a b) U)
    (fq : ∀ s ∈ Icc a b, e (u s) = r9 1 s)
    (hnonzero : ∀ s ∈ Icc a b, u s ≠ 0)
    (aao : ∀ s ∈ Icc a b, ‖u s‖ ≤ R)
    (hmap : ∀ s ∈ Icc a b, ∀ t ∈ Ioo (0 : ℝ) 1,
      e (t • u s) ∈ ap4)
    (lcZ : N.metric.inner (r9 1 a)
      (fderiv ℝ e (u a)
        ((Real.sin (Real.sqrt (max K 1) * ‖u a‖) /
          (Real.sqrt (max K 1) * ‖u a‖)) • u a))
      (bFq N.metric 1 a) = 0)
    (uLe : N.metric.inner (r9 1 b)
      (fderiv ℝ e (u b)
        ((Real.sin (Real.sqrt (max K 1) * ‖u b‖) /
          (Real.sqrt (max K 1) * ‖u b‖)) • u b))
      (bFq N.metric 1 b) = 0) :
    Real.cos (Real.sqrt (max K 1) * R) *
        aki N.metric 1 a b ≤
      (Real.sin (Real.sqrt (max K 1) * R) / Real.sqrt (max K 1)) *
        aMs N.metric N.connection 1 a b := by
  let kappa := Real.sqrt (max K 1)
  have aaS : 0 < kappa :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_right K 1))
  let Y : d6 → d6 := fun x =>
    (Real.sin (kappa * ‖x‖) / (kappa * ‖x‖)) • x
  let V : ℝ → d6 := Y ∘ u
  let W : ℝ → d6 := fun s => fderiv ℝ e (u s) (V s)
  have das : kappa * R < Real.pi := by
    dsimp only [kappa] at hangle ⊢
    nlinarith [Real.pi_pos]
  have crt : kappa * R ≤ Real.pi / 2 := by
    dsimp only [kappa] at hangle ⊢
    nlinarith [Real.pi_pos]
  have ads (s : ℝ) (hs : s ∈ Icc a b) :=
    uLf N K hK hU hzero he ow
      d7 afr (hnonzero s hs)
      ((mul_le_mul_of_nonneg_left (aao s hs) aaS.le).trans_lt das)
      (ab8 _ (azI hs)) (hmap s hs)
  have hus : Qf ℝ ∞ u (Icc a b) :=
    uLg hU he hu azI fq
      (fun s hs => (ads s hs).1)
  have hui : Qf ℝ ∞ u (Ioo a b) := hus.mono Ioo_subset_Icc_self
  have hVs : Qf ℝ ∞ V (Icc a b) := by
    intro s hs
    have hY := oGO aaS.ne' (hnonzero s hs)
    exact hY.comp_contDiffWithinAt s (hus s hs)
  have hVi : Qf ℝ ∞ V (Ioo a b) := hVs.mono Ioo_subset_Icc_self
  have he' : Qf ℝ ∞ e U := contMDiffOn_iff_contDiffOn.mp he
  have hde : Qf ℝ ∞ (fderiv ℝ e) U := by
    intro x hx
    exact ((he'.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ∞)
      (by simp)).contDiffWithinAt
  have hWs : Qf ℝ ∞ W (Icc a b) :=
    (hde.comp hus azI).clm_apply hVs
  have hWi : ∀ s ∈ Ioo a b, Qp ℝ ∞ W s := fun s hs =>
    (hWs.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hpoint (s : ℝ) (hs : s ∈ Ioo a b) :
      Real.cos (kappa * R) *
          N.metric.c7 e (u s) (deriv u s) (deriv u s) ≤
        N.metric.c7 e (u s)
          (deriv V s + ajp (N.metric.c7 e)
            (u s) (deriv u s) (V s)) (deriv u s) := by
    have cHQ := Ioo_subset_Icc_self hs
    have hnonneg : 0 ≤ N.metric.c7 e (u s) (deriv u s) (deriv u s) := by
      change 0 ≤ N.metric.inner (e (u s))
        (mfderiv (𝓡 2) (𝓡 2) e (u s) (deriv u s))
        (mfderiv (𝓡 2) (𝓡 2) e (u s) (deriv u s))
      by_cases hv : mfderiv (𝓡 2) (𝓡 2) e (u s) (deriv u s) = 0
      · simp only [hv, map_zero, le_refl]
      · exact (N.metric.pos _ _ hv).le
    have hcos : Real.cos (kappa * R) ≤ Real.cos (kappa * ‖u s‖) :=
      Real.cos_le_cos_of_nonneg_of_le_pi
        (mul_nonneg aaS.le (norm_nonneg _)) das.le
        (mul_le_mul_of_nonneg_left (aao s cHQ) aaS.le)
    have lfK : deriv V s = fderiv ℝ Y (u s) (deriv u s) := by
      have hY := oGO aaS.ne' (hnonzero s cHQ)
      exact ((hY.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hui.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
          (by simp)).hasDerivAt).deriv
    have h := (mul_le_mul_of_nonneg_right hcos hnonneg).trans
      ((ads s cHQ).2 (deriv u s))
    change Real.cos (kappa * R) * _ ≤ _ at h
    rw [lfK]
    exact h
  apply uLh N
    (by norm_num : (1 : ℝ) ≠ 0) hab hWs.continuousOn hWi
  · intro s hs
    exact uLi N hU he' isOpen_Ioo hui hVi
      (fun _ ht => azI (Ioo_subset_Icc_self ht)) (by norm_num : (1 : ℝ) ≠ 0)
      (fun t ht => fq t (Ioo_subset_Icc_self ht)) hs
      (ads s (Ioo_subset_Icc_self hs)).1 (hpoint s hs)
  · intro s hs
    have cHQ := Ioo_subset_Icc_self hs
    have hnorm := uLj N e
      (norm_pos_iff.mpr (hnonzero s cHQ)) aaS (aao s cHQ) crt
      (afr _ (azI cHQ))
    rw [fq s cHQ] at hnorm
    exact hnorm
  · exact lcZ
  · exact uLe
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uDM
    (N : ajz)
    {e : d6 → d6} {gamma : ℝ → d6}
    {s c : ℝ} (he : Qt ℝ e (gamma s)) (hg : Qt ℝ gamma s)
    (hlift : (e ∘ gamma) =ᶠ[𝓝 s] r9 2)
    (hbound : ∀ v : d6,
      c ^ 2 * ((aot N.metric 1 (gamma s 0)) ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
        N.metric.inner (e (gamma s)) (fderiv ℝ e (gamma s) v) (fderiv ℝ e (gamma s) v)) :
    c * aot N.metric 1 (gamma s 0) * |deriv gamma s 0| ≤
      aot N.metric 2 s := by
  have hchain : HasDerivAt (e ∘ gamma) (fderiv ℝ e (gamma s) (deriv gamma s)) s :=
    he.hasFDerivAt.comp_hasDerivAt s hg.hasDerivAt
  have hd : fderiv ℝ e (gamma s) (deriv gamma s) =
      jV (n := 2) (r9 2) s := by
    rw [a4e]
    exact (hchain.congr_of_eventuallyEq hlift.symm).deriv.symm
  have h := hbound (deriv gamma s)
  have hpoint : e (gamma s) = r9 2 s := hlift.self_of_nhds
  change c ^ 2 * ((aot N.metric 1 (gamma s 0)) ^ 2 *
      (deriv gamma s 0) ^ 2 + (deriv gamma s 1) ^ 2) ≤
    N.metric.jd (e (gamma s))
      (fderiv ℝ e (gamma s) (deriv gamma s))
      (fderiv ℝ e (gamma s) (deriv gamma s)) at h
  rw [hd, hpoint] at h
  unfold aot RiemannianMetric.cV
  apply Real.le_sqrt_of_sq_le
  have d6V : 0 ≤ c ^ 2 * (deriv gamma s 1) ^ 2 :=
    mul_nonneg (sq_nonneg c) (sq_nonneg _)
  change (c * aot N.metric 1 (gamma s 0) * |deriv gamma s 0|) ^ 2 ≤
    N.metric.jd (r9 2 s)
      (jV (n := 2) (r9 2) s)
      (jV (n := 2) (r9 2) s)
  rw [mul_pow, mul_pow, sq_abs]
  nlinarith only [h, d6V]
theorem uDP
    {u : ℝ × ℝ → d6} {a t : ℝ}
    (hu : Qt ℝ u (a, t)) (v : d6) :
    fderiv ℝ (fun z : d6 => u (z 0, z 1)) !₂[a, t] v =
      fderiv ℝ u (a, t) (v 0, v 1) := by
  let P : d6 → ℝ × ℝ := fun z => (z 0, z 1)
  have hP : HasFDerivAt P
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).prod
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)) !₂[a, t] :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 !₂[a, t] 0).prodMk
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 !₂[a, t] 1)
  have hchain := hu.hasFDerivAt.comp !₂[a, t] hP
  change fderiv ℝ (u ∘ P) !₂[a, t] v = fderiv ℝ u (a, t) (v 0, v 1)
  rw [hchain.fderiv]
  rfl
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
open Poincare.Topology.Plane.Triangles
namespace PoincareMT
theorem uOV
    {gamma : ℝ → d6} (hg : Qk ℝ ∞ gamma) {T : ℝ} (hT : 0 < T)
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hind : Qs ℝ
      (![deriv gamma 0, -deriv gamma T] : Fin 2 → d6)) :
    ∃ H : OpenPartialHomeomorph d6 d6,
      (0 : d6) ∈ H.source ∧ H 0 = gamma 0 ∧
      Qg (𝓡 2) (𝓡 2) ∞ H H.source ∧
      Qg (𝓡 2) (𝓡 2) ∞ H.symm H.target ∧
      (∀ s : ℝ, H !₂[s, 0] = gamma s) ∧
      (∀ s : ℝ, H !₂[0, s] = gamma (T - s)) ∧
      (∀ᶠ z in 𝓝 (0 : d6), H z ∈ gamma '' Icc 0 T ↔
        (z 0 = 0 ∧ 0 ≤ z 1) ∨ (0 ≤ z 0 ∧ z 1 = 0)) ∧
      mfderiv (𝓡 2) (𝓡 2) H 0 !₂[1, 0] = deriv gamma 0 ∧
      mfderiv (𝓡 2) (𝓡 2) H 0 !₂[0, 1] = -deriv gamma T := by
  let beta : ℝ → d6 := fun s => gamma (T - s)
  have aam : Qk ℝ ∞ beta := hg.comp (contDiff_const.sub contDiff_id)
  have oH8 : HasDerivAt beta (-deriv gamma T) 0 := by
    have hd : HasDerivAt gamma (deriv gamma T) (T - (0 : ℝ)) := by
      simpa using (hg.differentiable (by simp) T).hasDerivAt
    simpa [beta, Function.comp_def] using!
      (hd.scomp 0
        ((hasDerivAt_const (0 : ℝ) T).sub (hasDerivAt_id (0 : ℝ))))
  have iaf : Qs ℝ
      (![deriv gamma 0, deriv beta 0] : Fin 2 → d6) := by
    rw [oH8.deriv]
    exact hind
  obtain ⟨H, h0, hbase, hH, hHi, mJ, aEv, hD, hD'⟩ :=
    lcH isOpen_univ isOpen_univ
      (mem_univ 0) (mem_univ 0) hg.contDiffOn aam.contDiffOn
      (by simpa only [beta, sub_zero] using j6.symm) iaf
  obtain ⟨a, W, ha, hia, hib, hW, hpW, hcover⟩ :=
    uOW hg.continuous hT j6 hinj
  let c := afS (show (0 : ℝ) < 1 by norm_num)
  have hc0 : c 0 = (0 : d6) := by
    ext i
    fin_cases i <;> rfl
  have uOX (s : ℝ) : AffineMap.lineMap (c 0) (c 1) s = !₂[s, 0] := by
    ext i
    fin_cases i <;> simp [c, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  have uOY (s : ℝ) : AffineMap.lineMap (c 0) (c 2) s = !₂[0, s] := by
    ext i
    fin_cases i <;> simp [c, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  have bAh := leM H c (hc0 ▸ h0) ha ha
    hg.continuous.continuousOn aam.continuous.continuousOn hia hib
      (fun s => by rw [uOX]; exact mJ s)
      (fun s => by rw [uOY]; exact aEv s) hW
      (by rwa [hc0, hbase]) hcover
  refine ⟨H, h0, hbase, hH, hHi, mJ, aEv, ?_, hD, ?_⟩
  · simpa [hc0, c, erV] using bAh
  · simpa only [oH8.deriv] using hD'
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT
theorem oDm
    {gamma : ℝ → d6} (hg : Qk ℝ ∞ gamma) {a b : ℝ}
    (l7 : ∀ s ∈ Icc a b, deriv gamma s ≠ 0)
    (hnot : ¬ InjOn gamma (Icc a b)) :
    ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧ gamma s = gamma t ∧ InjOn gamma (Ico s t) ∧
      ∃ U V : Set d6,
        IsOpen U ∧ IsOpen V ∧ IsPathConnected U ∧ IsPathConnected V ∧
        Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧ Disjoint U V ∧
        U ∪ V = (gamma '' Icc s t)ᶜ ∧
        frontier U = gamma '' Icc s t ∧ frontier V = gamma '' Icc s t ∧
        Qh (closure U) := by
  obtain ⟨s, t, has, hst, htb, heq, hinj⟩ :=
    uEA hg l7 hnot
  let q : ℝ → d6 := fun x => gamma (s + x)
  have hqc : Qc q := hg.continuous.comp (continuous_const.add continuous_id)
  have hqe : q 0 = q (t - s) := by
    simpa only [q, add_zero, show s + (t - s) = t by ring] using heq
  have hqi : InjOn q (Ico 0 (t - s)) := by
    intro x hx y hy hxy
    have h := hinj (show s + x ∈ Ico s t from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (show s + y ∈ Ico s t from ⟨by linarith [hy.1], by linarith [hy.2]⟩) hxy
    linarith
  have himage : q '' Icc 0 (t - s) = gamma '' Icc s t := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨s + x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x - s, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      change gamma (s + (x - s)) = gamma x
      congr 1
      ring
  obtain ⟨U, V, hU, hV, hpU, hpV, hbU, hbV, hdisj, hunion, hfU, hfV, hcompact⟩ :=
    lbX (sub_pos.mpr hst) hqc.continuousOn hqe hqi
  rw [himage] at hunion hfU hfV
  exact ⟨s, t, has, hst, htb, heq, hinj, U, V, hU, hV, hpU, hpV,
    hbU, hbV, hdisj, hunion, hfU, hfV, hcompact⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Matrix
namespace PoincareMT
set_option maxHeartbeats 800000 in
theorem uOK
    {e : d6 → d6} (he : Qk ℝ ∞ e)
    (hbase : ∀ p, e !₂[p, 0] = r9 1 p)
    {a T : ℝ} (hT : 0 < T)
    (as2 : 0 < inner ℝ (r9 1 a)
      (deriv (fun t => e !₂[a, t]) 0))
    (lU : ∀ t ∈ Ioc 0 T, 1 < ‖e !₂[a, t]‖ ∧ ‖e !₂[a, t]‖ < 2) :
    ∃ W : Set ℝ, IsOpen W ∧ a ∈ W ∧
      ∀ p ∈ W, ∀ t ∈ Ioc 0 T, 1 < ‖e !₂[p, t]‖ ∧ ‖e !₂[p, t]‖ < 2 := by
  obtain ⟨epsilon, hepsilon, W0, hW0, fMi, ad6⟩ :=
    oHV he hbase as2 isOpen_univ (mem_univ _)
  let d := min epsilon T / 2
  have hd : 0 < d := by dsimp only [d]; positivity
  have hde : d ≤ epsilon := by
    have h := min_le_left epsilon T
    dsimp only [d]
    linarith only [h, hepsilon]
  have hpair : Continuous (fun p : ℝ × ℝ => (!₂[p.1, p.2] : d6)) := by fun_prop
  let V : Set (ℝ × ℝ) := {p | 1 < ‖e !₂[p.1, p.2]‖ ∧ ‖e !₂[p.1, p.2]‖ < 2}
  have hn : Qc (fun p : ℝ × ℝ => ‖e !₂[p.1, p.2]‖) :=
    (he.continuous.comp hpair).norm
  have hV : IsOpen V := (isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const)
  have hsub : ({a} : Set ℝ) ×ˢ Icc d T ⊆ V := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    have hpa : p = a := hp
    subst p
    exact lU t ⟨hd.trans_le ht.1, ht.2⟩
  obtain ⟨W1, J, hW1, _, lgQ, hTJ, hWJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hV hsub
  refine ⟨W0 ∩ W1, hW0.inter hW1, ⟨fMi, lgQ (mem_singleton a)⟩, ?_⟩
  intro p hp t ht
  by_cases hte : t ≤ epsilon
  · have hc := ad6 p hp.1 t ⟨by linarith only [hepsilon, ht.1], hte⟩
    exact ⟨hc.2.2.2 ht.1, hc.2.1⟩
  · have hpJ : (p, t) ∈ W1 ×ˢ J :=
      ⟨hp.2, hTJ ⟨hde.trans (le_of_not_ge hte), ht.2⟩⟩
    change (p, t) ∈ V
    exact hWJ hpJ
theorem uN5
    {e : d6 → d6} (he : Qk ℝ ∞ e)
    (hbase : ∀ p, e !₂[p, 0] = r9 1 p)
    {a T : ℝ} (hT : 0 < T)
    (as2 : 0 < inner ℝ (r9 1 a)
      (deriv (fun t => e !₂[a, t]) 0))
    (lU : ∀ t ∈ Ioc 0 T, 1 < ‖e !₂[a, t]‖ ∧ ‖e !₂[a, t]‖ < 2)
    (hinj : InjOn (fun t => e !₂[a, t]) (Icc 0 T))
    (hreg : ∀ t ∈ Icc 0 T, Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, t])) :
    ∃ W : Set ℝ, IsOpen W ∧ a ∈ W ∧ ∀ p ∈ W,
      InjOn (fun t => e !₂[p, t]) (Icc 0 T) ∧
      ∀ t ∈ Ioc 0 T, 1 < ‖e !₂[p, t]‖ ∧ ‖e !₂[p, t]‖ < 2 := by
  obtain ⟨W0, hW0, fMi, abP⟩ :=
    uOK he hbase hT as2 lU
  obtain ⟨W1, hW1, lgQ, hmap⟩ := uM2 he hinj hreg
  refine ⟨W0 ∩ W1, hW0.inter hW1, ⟨fMi, lgQ⟩, ?_⟩
  intro p hp
  refine ⟨?_, fun t ht => abP p hp.1 t ht⟩
  intro s hs t ht heq
  have jU := hmap (show (!₂[p, s] : d6) ∈ _ from ⟨hp.2, hs⟩)
    (show (!₂[p, t] : d6) ∈ _ from ⟨hp.2, ht⟩) heq
  exact congrArg (fun z : d6 => z 1) jU
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uCP
    (e : d6 → d6) (he : Qk ℝ ∞ e)
    {target : ℝ → d6} (htarget : Qk ℝ ∞ target) :
    volume {a : ℝ | ∃ t s : ℝ,
      e !₂[a, t] = target s ∧
      Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, t]) ∧
      ¬ Qs ℝ
        (![deriv target s, fderiv ℝ e !₂[a, t] !₂[0, 1]] :
          Fin 2 → d6)} = 0 := by
  classical
  let I := {x : d6 //
    Function.Injective (mfderiv (𝓡 2) (𝓡 2) e x)}
  have hInv (x : I) :
      ∃ F : OpenPartialHomeomorph d6 d6,
        x.1 ∈ F.source ∧ (F : d6 → d6) = e ∧
        Qf ℝ ∞ F.symm F.target := by
    obtain ⟨F, hx, _, hF, _, hFi⟩ :=
      d6W isOpen_univ
        (contMDiff_iff_contDiff.mpr he).contMDiffOn (mem_univ x.1) x.2
    exact ⟨F, hx, hF, hFi⟩
  choose F hpoint hF hFi using hInv
  obtain ⟨C, gvl, btb⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : I => (F x).source) (fun x => (F x).open_source)
  let bad (x : I) : Set ℝ := {a | ∃ t s : ℝ,
    !₂[a, t] ∈ (F x).source ∧ e !₂[a, t] = target s ∧
    Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, t]) ∧
    ¬ Qs ℝ
      (![deriv target s, fderiv ℝ e !₂[a, t] !₂[0, 1]] :
        Fin 2 → d6)}
  have hbad (x : I) : volume (bad x) = 0 :=
    uMi e he (F x) (hF x) (hFi x) htarget
  have aag : volume (⋃ x ∈ C, bad x) = 0 :=
    (measure_biUnion_null_iff gvl).2 (fun x _ => hbad x)
  apply measure_mono_null ?_ aag
  rintro a ⟨t, s, j6, l7, azZ⟩
  let x : I := ⟨!₂[a, t], l7⟩
  have hmem : !₂[a, t] ∈ ⋃ y : I, (F y).source :=
    mem_iUnion.mpr ⟨x, hpoint x⟩
  rw [← btb] at hmem
  obtain ⟨y, hy⟩ := mem_iUnion.mp hmem
  obtain ⟨hyC, hsource⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr
    ⟨hyC, t, s, hsource, j6, l7, azZ⟩⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle Matrix
open Poincare.Topology.Plane.Triangles PoincareMT.Topology.Surface
namespace PoincareMT
theorem oD6
    {alpha beta : ℝ → d6} (ha : Qk ℝ ∞ alpha)
    (hb : Qk ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0)
    (hind : Qs ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6))
    {W U V : Set d6} (hW : Qh W) (hpW : alpha 0 ∉ W)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B ∪ W)
    (hfV : frontier V = frontier U) :
    ∃ (phi : d6 → ℝ × ℝ)
      (L : d6 ≃L[ℝ] (ℝ × ℝ)) (positive : Bool),
      HasFDerivAt phi L.toContinuousLinearMap (alpha 0) ∧ phi (alpha 0) = 0 ∧
      L.symm (1, 0) = deriv alpha 0 ∧ L.symm (0, 1) = deriv beta 0 ∧
      (∀ᶠ z in 𝓝 (alpha 0), z ∈ closure U ↔
        if positive then 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2
        else (phi z).1 ≤ 0 ∨ (phi z).2 ≤ 0) := by
  obtain ⟨H, h0, bWF, hH, hHi, mJ, aEv, hu, hv⟩ :=
    lcH isOpen_univ isOpen_univ
      (mem_univ 0) (mem_univ 0) ha.contDiffOn hb.contDiffOn hbase hind
  let c := afS (show (0 : ℝ) < 1 by norm_num)
  have hc0 : c 0 = (0 : d6) := by ext i; fin_cases i <;> rfl
  have cZF (s : ℝ) : AffineMap.lineMap (c 0) (c 1) s = !₂[s, 0] := by
    ext i
    fin_cases i <;> simp [c, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  have feg (s : ℝ) : AffineMap.lineMap (c 0) (c 2) s = !₂[0, s] := by
    ext i
    fin_cases i <;> simp [c, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  have bAh := leM H c (hc0 ▸ h0) hA hB
    ha.continuous.continuousOn hb.continuous.continuousOn hai hbi
    (fun s => by rw [cZF]; exact mJ s)
    (fun s => by rw [feg]; exact aEv s) hW
    (by simpa only [hc0, bWF] using hpW) hfU
  have cW : H (c 0) ∈ frontier U := by
    rw [hc0, bWF, hfU]
    exact Or.inl (Or.inl ⟨0, ⟨le_rfl, hA.le⟩, rfl⟩)
  have kH := lbZ hU hV hdisj hfV.symm
    H c (hc0 ▸ h0) cW bAh
  have hD : H.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨hH.mdifferentiableOn (by simp), hHi.mdifferentiableOn (by simp)⟩
  let J : d6 ≃L[ℝ] d6 := hD.mfderiv h0
  let L := J.symm.trans m8
  let phi := m8 ∘ H.symm
  have hd : HasFDerivAt H J.toContinuousLinearMap 0 := by
    change HasFDerivAt H (mfderiv (𝓡 2) (𝓡 2) H 0) 0
    rw [mfderiv_eq_fderiv]
    exact ((contMDiffOn_iff_contDiffOn.mp hH 0 h0).contDiffAt
      (H.open_source.mem_nhds h0)).differentiableAt (by simp) |>.hasFDerivAt
  have htarget : alpha 0 ∈ H.target := bWF ▸ H.map_source h0
  have hzero : H.symm (alpha 0) = 0 := by rw [← bWF, H.left_inv h0]
  have hdi : HasFDerivAt H.symm J.symm.toContinuousLinearMap (alpha 0) := by
    apply H.hasFDerivAt_symm htarget
    simpa only [hzero] using hd
  have jw : HasFDerivAt phi L.toContinuousLinearMap (alpha 0) :=
    m8.hasFDerivAt.comp (alpha 0) hdi
  obtain ⟨positive, bCC⟩ : ∃ positive : Bool,
      ∀ᶠ z in 𝓝 (0 : d6), H z ∈ closure U ↔
        if positive then 0 ≤ z 0 ∧ 0 ≤ z 1 else z 0 ≤ 0 ∨ z 1 ≤ 0 := by
    rcases kH with hs | hs
    · exact ⟨true, by simpa [hc0, c, erV] using hs⟩
    · exact ⟨false, by simpa [hc0, c, erV] using hs⟩
  refine ⟨phi, L, positive, jw, ?_, ?_, ?_, ?_⟩
  · simp only [phi, Function.comp_apply, hzero, map_zero]
  · exact hu
  · exact hv
  · have ht : Tendsto H.symm (𝓝 (alpha 0)) (𝓝 (0 : d6)) := by
      simpa only [hzero] using (H.symm.continuousAt htarget).tendsto
    filter_upwards [ht.eventually bCC, H.open_target.mem_nhds htarget] with z hz hzt
    rw [H.right_inv hzt] at hz
    exact hz
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Metric Complex
open scoped ContDiff ENNReal Topology
namespace PoincareMT.M64.aES
open amO
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {n : ℕ}
local notation "Target" => EuclideanSpace ℝ (Fin (n + 1))
theorem uyV
    {g : RiemannianMetric (n + 1) Target} (D : aO g)
    {R : ℝ} (hR : 0 < R) {H : ℂ → Target}
    (hc : Qf ℝ 1 H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}))
    (hs : Qf ℝ ∞ H (ball (0 : ℂ) R ∩ {z | 0 < z.im}))
    (h1 : MemLp (fun z => fderiv ℝ (amD H) z 1) 2
      (volume.restrict (ball (0 : ℂ) R ∩ {z | 0 < z.im})))
    (hI : MemLp (fun z => fderiv ℝ (amD H) z I) 2
      (volume.restrict (ball (0 : ℂ) R ∩ {z | 0 < z.im})))
    (heq : ∀ z ∈ ball (0 : ℂ) R ∩ {z | 0 < z.im},
      ahO (amD H) z = bfp D H z (amD H z))
    (dQ : OpenPartialHomeomorph Target Target)
    (aaV : Qf ℝ ∞ dQ dQ.source) (aMq : Qf ℝ ∞ dQ.symm dQ.target)
    (hHT : MapsTo H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) dQ.target)
    (ht : ∀ s : ℝ, |s| ≤ R → ∀ j : Fin (n + 1), j ≠ 0 → (dQ.symm (H (s : ℂ))) j = 0)
    (hn : ∀ s : ℝ, |s| ≤ R →
      (fderivWithin ℝ (dQ.symm ∘ H) (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im})
        (s : ℂ) I) 0 = 0) :
    Qf ℝ 2 H (closedBall (0 : ℂ) (R / 16) ∩ {z | 0 ≤ z.im}) := by
  let K := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
  let W := ball (0 : ℂ) R ∩ {z | 0 < z.im}
  let U := dQ.symm ∘ H
  let Gamma := ak2.ajw D
  have hW : IsOpen W := (atB.bsY hR).1
  have hWK : W ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  have hUc : ContDiffOn ℝ 1 U K := (aMq.of_le (by simp)).comp hc hHT
  have hUs : Qf ℝ ∞ U W := aMq.comp hs (fun _ hz => hHT (hWK hz))
  obtain ⟨hpc, hps, hpt, hpn⟩ := uyW hR hUc hUs ht hn
  have hH2 := uyX hR dQ.open_target aMq hc hs hHT h1 hI
  have ahj : Qf ℝ ∞ Gamma dQ.target :=
    (ak2.bEz D).contDiffOn
  have hB (j : Fin (n + 1)) :
      Qf ℝ 2 (jwx dQ Gamma j) dQ.source :=
    (uyY dQ aaV aMq ahj j).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hPK (p : Plane) (hp : p ∈ cfR R) : aDC p ∈ K := by
    rw [← fKP] at hp
    exact hp
  have hPW (p : Plane) (hp : p ∈ cQG R) : aDC p ∈ W := by
    rw [← jwy] at hp
    exact hp
  have hup : Qf ℝ 2 (U ∘ aDC)
      (cfR (R / 16)) := by
    apply uyZ hR dQ.open_source hpc hps hH2 hB
      (fun p hp => dQ.map_target (hHT (hPK p hp))) hpn hpt
    intro j p hp
    have hHp := hs.contDiffAt (hW.mem_nhds (hPW p hp))
    exact uy0 dQ aaV aMq
      ((hHp.comp p aDC.toContinuousLinearEquiv.contDiff.contDiffAt).of_le
        (WithTop.coe_le_coe.mpr le_top)) (hHT (hWK (hPW p hp)))
      (uy1 D hHp (heq _ (hPW p hp))) j
  have hu2 := uy2 hup
  have hsub : closedBall (0 : ℂ) (R / 16) ∩ {z | 0 ≤ z.im} ⊆ K := by
    intro z hz
    exact ⟨closedBall_subset_closedBall (by linarith : R / 16 ≤ R) hz.1, hz.2⟩
  have hmap : MapsTo U (closedBall (0 : ℂ) (R / 16) ∩ {z | 0 ≤ z.im}) dQ.source :=
    fun _ hz => dQ.map_target (hHT (hsub hz))
  apply ((aaV.of_le (WithTop.coe_le_coe.mpr le_top)).comp hu2 hmap).congr
  intro z hz
  exact (dQ.right_inv (hHT (hsub hz))).symm
theorem uy3
    {g : RiemannianMetric (n + 1) Target} (D : aO g)
    {R : ℝ} (hR : 0 < R) {H : ℂ → Target}
    (hc : Qf ℝ 1 H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}))
    (hs : Qf ℝ ∞ H (ball (0 : ℂ) R ∩ {z | 0 < z.im}))
    (h1 : MemLp (fun z => fderiv ℝ (amD H) z 1) 2
      (volume.restrict (ball (0 : ℂ) R ∩ {z | 0 < z.im})))
    (hI : MemLp (fun z => fderiv ℝ (amD H) z I) 2
      (volume.restrict (ball (0 : ℂ) R ∩ {z | 0 < z.im})))
    (heq : ∀ z ∈ ball (0 : ℂ) R ∩ {z | 0 < z.im},
      ahO (amD H) z = bfp D H z (amD H z))
    {c : ℝ → Target} {J : Set ℝ} (hJ : IsOpen J) (hcs : Qf ℝ ∞ c J)
    (hcv : ∀ t ∈ J, deriv c t ≠ 0) {sigma : ℝ → ℝ}
    (oO : Qk ℝ 1 sigma) (bb1 : sigma 0 ∈ J)
    (htrace : ∀ s : ℝ, |s| ≤ R → H (s : ℂ) = c (sigma s))
    (ajq : ∀ s : ℝ, |s| ≤ R → Function.Injective
      (fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) (s : ℂ)))
    (abP : ∀ s : ℝ, |s| ≤ R →
      g.inner (H (s : ℂ))
        (fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) (s : ℂ) 1)
        (fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) (s : ℂ) I) = 0) :
    ∃ d : ℝ, 0 < d ∧ d < R ∧
      Qf ℝ 2 H (closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}) := by
  have hG : Qf ℝ ∞ g.jd univ :=
    (contDiff_iff_contDiffAt.mpr g.afL).contDiffOn
  obtain ⟨dQ, d, hd, hdR, _, aaV, aMq, hHT, _, _, fq⟩ :=
    uy4 hR hc hs hJ hcs oO bb1 isOpen_univ
      g.jd hG (mapsTo_univ _ _)
      (fun t ht => g.pos (c t) (deriv c t) (hcv t ht)) htrace ajq abP
  have hKsub : closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im} ⊆
      closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im} :=
    fun _ hz => ⟨closedBall_subset_closedBall hdR.le hz.1, hz.2⟩
  have hWsub : ball (0 : ℂ) d ∩ {z | 0 < z.im} ⊆
      ball (0 : ℂ) R ∩ {z | 0 < z.im} :=
    fun _ hz => ⟨ball_subset_ball hdR.le hz.1, hz.2⟩
  refine ⟨d / 16, by positivity, by linarith, ?_⟩
  exact uyV D hd (hc.mono hKsub) (hs.mono hWsub)
    (h1.mono_measure (Measure.restrict_mono_set volume hWsub))
    (hI.mono_measure (Measure.restrict_mono_set volume hWsub))
    (fun z hz => heq z (hWsub hz)) dQ aaV aMq hHT
    (fun s hs => (fq s hs).1) (fun s hs => (fq s hs).2)
end PoincareMT.M64.aES
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Topology ContDiff Manifold Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Icc a b)}
  {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
set_option maxHeartbeats 1200000 in
theorem t9H (aoN : aLi.{u})
    (compact : Qh (univ : Set M)) (V : cln F)
    (C : bmm V.flow.geometry Gamma zeta)
    (comparison : h6p F) (z : abk)
    {r s ell u v error : ℝ} (hrs : r ≤ s) (hsub : Icc r s ⊆ Ioo a b)
    (hell : 0 < ell) (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i)
    (huv : u ≤ v) (lU : Icc u v ⊆ Ioo r s) (yJ : 0 < error) :
    ∃ cutoff : ℝ, 0 < cutoff ∧ ∀ circumference (h : 0 < circumference),
      circumference < 1 → circumference < cutoff →
      ell ≤ aik (V.flow.geometry.product circumference h).flow
        ((C.solutions circumference h).curve z) r →
      (∀ t ∈ Icc r s, ∀ i x,
        aiN (V.flow.geometry.product circumference h).flow
          ((C.solutions circumference h).curve z) i t x ≤ B i) →
      als (F.metric v) ((C.solutions circumference h).projected
          ⟨v, Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self (lU ⟨huv, le_rfl⟩)))⟩ z) ≤
        cQh F u
          (als (F.metric u) ((C.solutions circumference h).projected
            ⟨u, Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self (lU ⟨le_rfl, huv⟩)))⟩ z))
          v + error := by
  classical
  by_contra! aKA
  have hseq (k : ℕ) := aKA (1 / ((k : ℝ) + 1)) (by positivity)
  choose circumference h hlt cQ uj qO hbad using hseq
  have hzero : Tendsto circumference atTop (𝓝 0) :=
    squeeze_zero (fun k => (h k).le) (fun k => (cQ k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨select, _hselect, L, bVO, aeW⟩ :=
    uaj aoN compact V C circumference h hlt hzero z
      hrs hsub hell uj B hB (fun k t x ht i => qO k t ht i x)
  have hu : u ∈ Ioo r s := lU ⟨le_rfl, huv⟩
  have hv : v ∈ Ioo r s := lU ⟨huv, le_rfl⟩
  have hcomp := comparison (Ioo r s) isOpen_Ioo
    (fun _ ht => hsub (Ioo_subset_Icc_self ht)) L bVO u v huv lU
  have aDT : Qc (fun A : ℝ => cQh F u A v) := by
    unfold cQh
    fun_prop
  have hleft := ((aDT.tendsto _).comp (aeW ⟨u, hu⟩)).add_const error
  have hright := aeW ⟨v, hv⟩
  have eMB := le_of_tendsto_of_tendsto hleft hright
    (Eventually.of_forall (fun k => (hbad (select k)).le))
  linarith
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT
universe u
theorem tQ7 {M : Type u} [Qb M] [T2Space M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g) :
    olS g D := by
  intro gamma S hsmooth l7 hinj W hW
  obtain ⟨hG, hB, hGB⟩ := S.tRF hinj hsmooth l7 W hW
  have hQ := S.tRC
  have aag : ∀ᵐ z : aW ∂volume, z ∉ sphere (0 : aW) 1 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      Measure.addHaar_sphere volume (0 : aW) 1
  have hpoint : ∀ᵐ z ∂volume.restrict n7,
      ak2.csu S.aAf z ≤
        c9x D S.disk.map z -
          D.aF (S.disk.map z) * abV g S.disk.map z / 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_closedBall : MeasurableSet n7),
      ae_restrict_of_ae aag,
      ae_restrict_of_ae (S.jr3.countable.ae_notMem volume)]
        with z hz fq ajQ
    have hzU : z ∈ ball (0 : aW) 1 :=
      mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz)
        (by simpa only [mem_sphere_zero_iff_norm] using fq))
    have hpos : 0 < S.aAf z :=
      lt_of_le_of_ne (S.fIZ z) (fun h => ajQ ⟨hz, h.symm⟩)
    exact S.tRG hzU hpos
  have hB6 := integral_mono_ae hG hQ hpoint
  refine ⟨hQ, hB, ?_⟩
  exact hGB.trans (sub_le_sub_right hB6 _)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology intervalIntegral
namespace PoincareMT.avb
open atB
private theorem t3e (t : ℝ) :
    orthonormalBasisOneI.repr.symm (al7 t : aW) =
      Complex.exp ((t : ℂ) * I) := by
  rw [Complex.exp_ofReal_mul_I]
  rfl
private theorem gsS : Function.Periodic al7 (2 * Real.pi) := by
  intro t
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [al7, Proofs.lT.lO,
    Real.cos_add_two_pi, Real.sin_add_two_pi]
private theorem t3f (p : q9) :
    ∃ a : ℝ, ∀ t : ℝ, aKb p t = al7 (t + a) := by
  let v := -orthonormalBasisOneI.repr.symm (p : aW)
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_neg, LinearIsometryEquiv.norm_map, p.property]
  have he : Complex.exp ((Complex.arg v : ℂ) * I) = v := by
    simpa only [hv, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I v
  refine ⟨Complex.arg v, fun t => ?_⟩
  apply Subtype.ext
  apply orthonormalBasisOneI.repr.symm.injective
  change orthonormalBasisOneI.repr.symm (orthonormalBasisOneI.repr
    (awh v t)) = _
  rw [LinearIsometryEquiv.symm_apply_apply, t3e,
    Complex.ofReal_add, add_mul, Complex.exp_add, he]
  simp only [awh, mul_comm I (t : ℂ), mul_comm v]
theorem t3g (p : q9) {r : ℝ}
    (hrπ : r < Real.pi) (f : q9 → ℝ)
    (hzero : ∀ z ∉ aKb p '' Icc (-r) r, f z = 0) :
    (∫ t in Icc (-Real.pi) Real.pi, f (al7 t)) =
      ∫ s in Icc (-r) r, f (aKb p s) := by
  obtain ⟨a, ha⟩ := t3f p
  have p8 : Function.Periodic (fun t => f (al7 t)) (2 * Real.pi) :=
    fun t => congrArg f (gsS t)
  have hshift : (∫ t in -Real.pi..Real.pi, f (al7 t)) =
      ∫ t in -Real.pi..Real.pi, f (aKb p t) := by
    simp_rw [ha]
    rw [intervalIntegral.integral_comp_add_right (fun t => f (al7 t)) a]
    convert! p8.intervalIntegral_add_eq (-Real.pi) (-Real.pi + a) using 1 <;>
      congr 1 <;> ring
  have hsub : Icc (-r) r ⊆ Ioo (-Real.pi) Real.pi :=
    fun _ ht => ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hrπ⟩
  have arT : (∫ t in Ioo (-Real.pi) Real.pi, f (aKb p t)) =
      ∫ t in Icc (-r) r, f (aKb p t) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub
    intro t ht
    apply hzero
    rintro ⟨s, hs, he⟩
    have h := congrArg (bOT p) he
    rw [ep4 p (hsub hs), ep4 p ht.1] at h
    exact ht.2 (h ▸ hs)
  calc
    _ = ∫ t in -Real.pi..Real.pi, f (al7 t) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Icc_eq_integral_Ioc]
    _ = ∫ t in -Real.pi..Real.pi, f (aKb p t) := hshift
    _ = ∫ t in Ioo (-Real.pi) Real.pi, f (aKb p t) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo]
    _ = _ := arT
theorem op0 {p : ℂ} (hp : ‖p‖ = 1) (s : ℝ) :
    aNK hp s =
      aKb ⟨-orthonormalBasisOneI.repr p, by
        rw [norm_neg, LinearIsometryEquiv.norm_map, hp]⟩ s := by
  apply Subtype.ext
  simp only [aNK, aoX, aKb, map_neg,
    LinearIsometryEquiv.symm_apply_apply, neg_neg]
  congr 2
  simp [EuclideanSpace.basisFun_apply]
theorem t3h {M : Type*} {N : ℕ}
    (e : M → Qa ℝ (Fin N)) (γ : q9 → M)
    (p : q9) {r : ℝ} (hrπ : r < Real.pi)
    (beta B : q9 → q9)
    (hmatch : ∀ z ∉ aKb p '' Icc (-r) r, B z = beta z)
    (test : aW → ℝ) (i : Fin 2) (j : Fin N) :
    (∫ t in Icc (-Real.pi) Real.pi,
      (e (γ (B (al7 t))) j - e (γ (beta (al7 t))) j) *
        test (al7 t) * (al7 t : aW) i) =
      ∫ s in Icc (-r) r,
        (e (γ (B (aKb p s))) j - e (γ (beta (aKb p s))) j) *
          test (aKb p s) * (aKb p s : aW) i := by
  apply t3g p hrπ
    (fun z => (e (γ (B z)) j - e (γ (beta z)) j) * test z * (z : aW) i)
  intro z hz
  rw [hmatch z hz, sub_self, zero_mul, zero_mul]
end PoincareMT.avb
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory Complex Bundle
open scoped Topology ContDiff Manifold
namespace PoincareMT.avb
private theorem t2F {p : ℂ} (hp : ‖p‖ = 1) :
    bfr p (orthonormalBasisOneI.repr p) = 0 ∧
      Qp ℝ 1 (bfr p) (orthonormalBasisOneI.repr p) ∧
      ∀ w : aW, w ≠ 0 →
        aoX p (bfr p w) = w := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp [bfr, atB.clk, hp0]
  · let E := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    have h : Qp ℝ 1 (atB.clk p) p :=
      ((atB.k2A hp0).restrict_scalars ℝ).of_le (by simp)
    have h' := E.contDiff.contDiffAt.comp p h
    have h'' : Qp ℝ 1 (E ∘ atB.clk p)
        (E.symm (E p)) := by simpa only [ContinuousLinearEquiv.symm_apply_apply] using h'
    exact h''.comp (E p) E.symm.contDiff.contDiffAt
  · intro w hw
    have hw' : orthonormalBasisOneI.repr.symm w ≠ 0 := by
      intro hh
      exact hw (orthonormalBasisOneI.repr.symm.injective (by simpa using hh))
    simp only [aoX, bfr,
      LinearIsometryEquiv.symm_apply_apply,
      atB.k2y hp0 hw',
      LinearIsometryEquiv.apply_symm_apply]
private def eqB {M : Type*} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (F : awE e γ) (f : aW → M) (z : aW) : M :=
  if hz : ‖z‖ = 1 then γ (F.parameter ⟨z, hz⟩) else f z
private theorem t2G {M : Type*} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (F : awE e γ) (f : aW → M) :
    EqOn (eqB F f) f (ball (0 : aW) 1) := by
  intro z hz
  exact dif_neg (ne_of_lt (mem_ball_zero_iff.mp hz))
private theorem t2H {M : Type*} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (F : awE e γ) (f : aW → M) (z : q9) :
    eqB F f z = γ (F.parameter z) := by
  simp only [eqB, dif_pos z.property]
variable {M : Type*} [Qb M] [Qd lQ M]
  [Qe (𝓡 3) ∞ M]
private theorem t2I {g : RiemannianMetric 3 M}
    (D : aO g) {f q : aW → M} {U : Set aW}
    (hU : IsOpen U) (heq : EqOn q f U) {z : aW} (hz : z ∈ U) :
    b91 D q z = b91 D f z := by
  have hd (w : aW) (hw : w ∈ U) :
      mfderiv (𝓡 2) (𝓡 3) q w = mfderiv (𝓡 2) (𝓡 3) f w :=
    (heq.eventuallyEq_of_mem (hU.mem_nhds hw)).mfderiv_eq
  unfold b91
  apply Finset.sum_congr rfl
  intro i _
  let v := EuclideanSpace.basisFun (Fin 2) ℝ i
  have w8 : Tendsto (fun r : ℝ => z + r • v) (𝓝 0) (𝓝 z) := by
    have hh : Qc (fun r : ℝ => z + r • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using
      hh.tendsto (0 : ℝ)
  have iJ := w8.eventually (hU.mem_nhds hz)
  have aak : (fun r : ℝ => q (z + r • v)) =ᶠ[𝓝 0]
      (fun r : ℝ => f (z + r • v)) := iJ.mono fun r hr => heq hr
  have aev : jV (n := 3) (fun r : ℝ => q (z + r • v)) 0 =
      jV (n := 3) (fun r : ℝ => f (z + r • v)) 0 := by
    unfold jV
    rw [aak.mfderiv_eq]
    rfl
  let E := trivializationAt lQ (Ql (𝓡 3) : M → Type _) (f z)
  have hcoeff :
      (fun r : ℝ => (E ⟨q (z + r • v), mfderiv (𝓡 2) (𝓡 3) q (z + r • v) v⟩).2)
        =ᶠ[𝓝 0]
      (fun r : ℝ => (E ⟨f (z + r • v), mfderiv (𝓡 2) (𝓡 3) f (z + r • v) v⟩).2) := by
    filter_upwards [iJ] with r hr
    rw [heq hr, hd _ hr]
  change adf D (fun r => q (z + r • v))
      (fun r => mfderiv (𝓡 2) (𝓡 3) q (z + r • v) v) 0 =
    adf D (fun r => f (z + r • v))
      (fun r => mfderiv (𝓡 2) (𝓡 3) f (z + r • v) v) 0
  have hpoint : q (z + (0 : ℝ) • v) = f (z + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using heq hz
  have aPw : mfderiv (𝓡 2) (𝓡 3) q (z + (0 : ℝ) • v) v =
      mfderiv (𝓡 2) (𝓡 3) f (z + (0 : ℝ) • v) v := by
    exact congrArg (fun A : aW →L[ℝ] lQ => A v)
      (hd _ (by simpa only [zero_smul, add_zero] using hz))
  simp only [adf, aev, zero_smul, add_zero, heq hz]
  apply congrArg₂ (fun a b : lQ => a + b)
  · exact congrArg₂ (fun (p : M) (a : lQ) =>
      (E.symmL ℝ p : lQ →L[ℝ] lQ) a) hpoint hcoeff.deriv_eq
  · exact congrArg₂ (fun (p : M) (a : lQ) =>
      (D.connection (FiberBundle.extend lQ (show TangentSpace (𝓡 3) p from a)) p
        (show TangentSpace (𝓡 3) p from
          jV (n := 3) (fun r : ℝ => f (z + r • v)) 0) : lQ)) hpoint aPw
private theorem t2J {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    {g : RiemannianMetric 3 M} {D : aO g}
    {F : awE e γ} {f q : aW → M}
    (hf : dzS D F f)
    (heq : EqOn q f (ball (0 : aW) 1)) :
    dzS D F q := by
  refine ⟨hf.smooth.congr heq, ?_, ?_, ?_⟩
  · have hh : q =ᵐ[volume.restrict (ball (0 : aW) 1)] f :=
      (ae_restrict_mem isOpen_ball.measurableSet).mono heq
    exact hh.trans hf.k3E
  · intro i
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hf.on3 i]
      with z hz hzi
    have hh : (e ∘ q) =ᶠ[𝓝 z] (e ∘ f) :=
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).fun_comp e
    rw [hh.fderiv_eq]
    exact hzi
  · intro z hz
    rw [t2I D isOpen_ball heq hz]
    exact hf.harmonic z hz
omit [Qe (𝓡 3) ∞ M] in
private theorem t2K {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (F : awE e γ) (f : aW → M)
    {p : ℂ} (hp : ‖p‖ = 1) {r : ℝ} (hr : 0 < r) (q : aW → M)
    (hq : Qg (𝓡 2) (𝓡 3) 1 q
      (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}))
    (heq : EqOn q (f ∘ aoX p)
      (ball (0 : aW) r ∩ {z | 0 < z 1}))
    (htrace : ∀ t ∈ Icc (-r) r, q (t • EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      γ (F.parameter (aNK hp t))) :
    ContMDiffWithinAt (𝓡 2) (𝓡 3) 1 (eqB F f)
      n7 (orthonormalBasisOneI.repr p) := by
  let z := orthonormalBasisOneI.repr p
  let Q := bfr p
  let K := closedBall (0 : aW) r ∩ {w | 0 ≤ w 1}
  obtain ⟨hQ0, hQ, hright⟩ := t2F hp
  change Q z = 0 at hQ0
  have hz : ‖z‖ = 1 := by simpa only [z, LinearIsometryEquiv.norm_map] using hp
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have cQ : ∀ᶠ w in 𝓝 z, Q w ∈ ball (0 : aW) r := by
    have hh : ball (0 : aW) r ∈ 𝓝 (Q z) := by
      rw [hQ0]
      exact ball_mem_nhds _ hr
    exact hQ.continuousAt.tendsto.eventually hh
  have hnonzero : ∀ᶠ w in 𝓝 z, w ≠ 0 := isOpen_ne.mem_nhds hz0
  have z4 : ∀ᶠ w in 𝓝[n7] z,
      aoX p (Q w) = w ∧ Q w ∈ ball (0 : aW) r ∧ 0 ≤ Q w 1 := by
    filter_upwards [self_mem_nhdsWithin, cQ.filter_mono nhdsWithin_le_nhds,
      hnonzero.filter_mono nhdsWithin_le_nhds] with w hw hwr hw0
    have opM := hright w hw0
    refine ⟨opM, hwr, ?_⟩
    have hn : Real.exp (-(Q w) 1) ≤ 1 := by
      rw [← d6d hp, opM]
      exact mem_closedBall_zero_iff.mp hw
    exact neg_nonpos.mp (Real.exp_le_one_iff.mp hn)
  have hlocal : (eqB F f) =ᶠ[𝓝[n7] z] (q ∘ Q) := by
    filter_upwards [z4, self_mem_nhdsWithin] with w hw hwD
    rcases hw with ⟨hP, hwr, hwy⟩
    by_cases hw1 : ‖w‖ = 1
    · have hy0 : Q w 1 = 0 := by
        have hh : Real.exp (-(Q w) 1) = 1 := by
          rw [← d6d hp, hP, hw1]
        have hh' : -(Q w) 1 = 0 := Real.exp_injective (by simpa using hh)
        exact neg_eq_zero.mp hh'
      have mJ : Q w = Q w 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
        ext i
        fin_cases i <;> simp [EuclideanSpace.basisFun_apply, hy0]
      have jU : |Q w 0| < r := by
        have hh := mem_ball_zero_iff.mp hwr
        rw [mJ, norm_smul, Real.norm_eq_abs,
          (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one] at hh
        exact hh
      have ht : Q w 0 ∈ Icc (-r) r := ⟨(abs_lt.mp jU).1.le, (abs_lt.mp jU).2.le⟩
      have agL : aNK hp (Q w 0) = (⟨w, hw1⟩ : q9) := by
        apply Subtype.ext
        change aoX p (Q w 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0) = w
        rw [← mJ, hP]
      change eqB F f w = q (Q w)
      rw [eqB, dif_pos hw1, mJ, htrace _ ht, agL]
    · have hn : ‖w‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hwD) hw1
      have hy : 0 < Q w 1 := by
        have hh : Real.exp (-(Q w) 1) < 1 := by
          rw [← d6d hp, hP]
          exact hn
        exact neg_neg_iff_pos.mp (Real.exp_lt_one_iff.mp hh)
      change eqB F f w = q (Q w)
      rw [eqB, dif_neg hw1]
      simpa only [Function.comp_apply, hP] using (heq ⟨hwr, hy⟩).symm
  have hK : Q ⁻¹' K ∈ 𝓝[n7] z := z4.mono fun w hw =>
    ⟨ball_subset_closedBall hw.2.1, hw.2.2⟩
  have hqQ : ContMDiffWithinAt (𝓡 2) (𝓡 3) 1 q K (Q z) := by
    rw [hQ0]
    exact hq 0 ⟨mem_closedBall_self hr.le, by simp⟩
  have hcomp := hqQ.comp' z
    (hQ.contMDiffAt.contMDiffWithinAt (s := n7))
  have hcomp' : ContMDiffWithinAt (𝓡 2) (𝓡 3) 1 (q ∘ Q) n7 z :=
    hcomp.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hK)
  exact hcomp'.congr_of_eventuallyEq_of_mem hlocal (by
    change ‖z - 0‖ ≤ 1
    simp only [sub_zero, hz, le_refl])
theorem t2L {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    {g : RiemannianMetric 3 M} (connection : aO g)
    (F : awE e γ) (f : aW → M)
    (hf : dzS connection F f)
    (hlocal : ∀ (p : ℂ) (hp : ‖p‖ = 1), ∃ (r : ℝ) (_hr : 0 < r) (q : aW → M),
      Qg (𝓡 2) (𝓡 3) 1 q (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}) ∧
      EqOn q (f ∘ aoX p) (ball (0 : aW) r ∩ {z | 0 < z 1}) ∧
      ∀ t ∈ Icc (-r) r, q (t • EuclideanSpace.basisFun (Fin 2) ℝ 0) =
        γ (F.parameter (aNK hp t))) :
    ∃ dzl : aW → M, EqOn dzl f (ball (0 : aW) 1) ∧
      dzS connection F dzl ∧
      Qg (𝓡 2) (𝓡 3) 1 dzl n7 ∧
      ∀ z : q9, dzl z = γ (F.parameter z) := by
  let dzl := eqB F f
  have heq := t2G F f
  refine ⟨dzl, heq, t2J hf heq, ?_, t2H F f⟩
  intro z hz
  by_cases hzi : ‖z‖ < 1
  · have hzB : z ∈ ball (0 : aW) 1 := mem_ball_zero_iff.mpr hzi
    have hs : ContMDiffAt (𝓡 2) (𝓡 3) 1 f z :=
      ((hf.smooth z hzB).contMDiffAt (isOpen_ball.mem_nhds hzB)).of_le (by simp)
    exact (hs.congr_of_eventuallyEq
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzB))).contMDiffWithinAt
  · have hzn : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hz) (le_of_not_gt hzi)
    let p := orthonormalBasisOneI.repr.symm z
    have hp : ‖p‖ = 1 := by simpa only [p, LinearIsometryEquiv.norm_map] using hzn
    obtain ⟨r, hr, q, hq, hqeq, htrace⟩ := hlocal p hp
    have hh := t2K F f hp hr q hq hqeq htrace
    simpa only [p, LinearIsometryEquiv.apply_symm_apply] using hh
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.atO
open aqW
theorem on2
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M] {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {U : Set aW}
    (F : atO e U) (g : RiemannianMetric 3 M)
    (he : Qo (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qh (univ : Set M))
    (hU : IsOpen U) (hmin : czI g F)
    (x0 : aW) {R : ℝ} (hR : 0 < R) (hRU : closedBall x0 R ⊆ U) :
    ∃ β Λ : ℝ, 0 < β ∧ β < 1 ∧ 0 < Λ ∧
      ∀ x ∈ closedBall x0 (R / 2), ∀ r : ℝ, 0 < r → r ≤ R / 2 →
        (∫ z in closedBall x r, ∑ i : Fin 2, ‖F.derivative i z‖ ^ 2) ≤ Λ * r ^ (2 * β) := by
  let en := axJ g e F.value F.derivative
  let E0 := ∫ z in closedBall x0 R, en z
  have hen (z : aW) : 0 ≤ en z := fdO g e F.value F.derivative z
  have hE0 : 0 ≤ E0 := integral_nonneg hen
  obtain ⟨a, ha, ha1, avF⟩ :=
    tYh g e he hinj hemb compact E0 hE0
  obtain ⟨c, C, hc, _, hb⟩ := eqk g e he hinj compact
  let Λ0 := (2 / c) * E0 * (R / 2) ^ (-a)
  have hΛ0 : 0 ≤ Λ0 := by dsimp only [Λ0]; positivity
  have kF : 0 < R / 2 := by positivity
  refine ⟨a / 2, 1 + Λ0, by positivity, by linarith, by positivity, ?_⟩
  intro x hx r hr a9N
  have o9 : closedBall x (R / 2) ⊆ closedBall x0 R :=
    closedBall_subset_closedBall' (by have h := mem_closedBall.mp hx; linarith)
  have hinner : closedBall x r ⊆ U :=
    ((closedBall_subset_closedBall a9N).trans o9).trans hRU
  have fdQ : (∫ z in closedBall x (R / 2), en z) ≤ E0 :=
    setIntegral_mono_set
      (F.boa g he hinj hemb compact (closedBall x0 R)
        (isCompact_closedBall x0 R) hRU)
      (ae_of_all _ hen) (ae_of_all _ (fun _ hz => o9 hz))
  have hEi := F.boa g he hinj hemb compact (closedBall x r)
    (isCompact_closedBall x r) hinner
  have hDi : IntegrableOn (fun z => ∑ i : Fin 2, ‖F.derivative i z‖ ^ 2) (closedBall x r) := by
    apply integrable_finsetSum
    intro i _
    exact (F.a0B i (closedBall x r)
      (isCompact_closedBall x r) hinner).norm.integrable_sq
  have jG : (c / 2) * (∫ z in closedBall x r, ∑ i : Fin 2, ‖F.derivative i z‖ ^ 2) ≤
      ∫ z in closedBall x r, en z := by
    simpa only [integral_const_mul] using integral_mono_ae (hDi.const_mul (c / 2)) hEi
      (ae_of_all _ (fun z => (fJl g e hb F.value F.derivative z).1))
  have z8 : (∫ z in closedBall x r, ∑ i : Fin 2, ‖F.derivative i z‖ ^ 2) ≤
      (2 / c) * ∫ z in closedBall x r, en z := by
    calc
      _ ≤ (∫ z in closedBall x r, en z) / (c / 2) := by
        apply (le_div_iff₀ (show 0 < c / 2 by positivity)).mpr
        simpa only [mul_comm] using jG
      _ = _ := by ring
  have hE := avF U F hU hmin x r (R / 2) hr a9N (o9.trans hRU) fdQ
  calc
    _ ≤ (2 / c) * ∫ z in closedBall x r, en z := z8
    _ ≤ (2 / c) * (E0 * (r / (R / 2)) ^ a) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = Λ0 * r ^ (2 * (a / 2)) := by
      dsimp only [Λ0]
      rw [show 2 * (a / 2) = a by ring]
      rw [Real.div_rpow hr.le kF.le, Real.rpow_neg kF.le]
      ring
    _ ≤ (1 + Λ0) * r ^ (2 * (a / 2)) := by
      apply mul_le_mul_of_nonneg_right (by linarith)
      exact Real.rpow_nonneg hr.le _
end PoincareMT.atO
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M] {N : ℕ}
private theorem opz
    (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (he : Qo (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (compact : Qh (univ : Set M)) {γ : yW (M := M)}
    (a b c : q9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (D : aok g γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : awE e γ, F.Normalized a b c ∧ F.energy g ≤ D.area + ε := by
  obtain ⟨D', _harea, _hi, zQ, ha, hb, hc⟩ :=
    t0K a b c hab hac hbc D ε hε
  obtain ⟨F, _hvalue, apA, hE⟩ := t1X g e he hinj compact D'
  refine ⟨F, ?_, hE.le.trans zQ⟩
  let p : q9 := ⟨orthonormalBasisOneI.repr 1, by simp⟩
  let n : q9 := ⟨orthonormalBasisOneI.repr (-1), by simp⟩
  let ip : q9 := ⟨orthonormalBasisOneI.repr I, by simp⟩
  let im : q9 := ⟨orthonormalBasisOneI.repr (-I), by simp⟩
  have hp : D'.reparameterization.inverse a = p := Subtype.ext ha
  have hn : D'.reparameterization.inverse b = n := Subtype.ext hb
  change F.parameter p = a ∧ F.parameter n = b ∧
    (F.parameter ip = c ∨ F.parameter im = c)
  rw [apA]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hp, ContinuousMap.coe_mk] using D'.reparameterization.z7 a
  · simpa only [hn, ContinuousMap.coe_mk] using D'.reparameterization.z7 b
  · rcases hc with hc | hc
    · have hi : D'.reparameterization.inverse c = ip := Subtype.ext hc
      exact Or.inl (by
        simpa only [hi, ContinuousMap.coe_mk] using D'.reparameterization.z7 c)
    · have hi : D'.reparameterization.inverse c = im := Subtype.ext hc
      exact Or.inr (by
        simpa only [hi, ContinuousMap.coe_mk] using D'.reparameterization.z7 c)
theorem tYs (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) (he : Qo (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qh (univ : Set M))
    (γ : yW (M := M)) (hγ : Function.Injective γ)
    (aAc : Nonempty (aok g γ))
    (a b c : q9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ F : awE e γ, F.eqo g a b c ∧
      F.energy g ≤ als g γ := by
  obtain ⟨D0⟩ := aAc
  obtain ⟨F0, hF0, _hE0⟩ := opz g e he hinj compact
    a b c hab hac hbc D0 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨F, hF⟩ := tZS g he hinj hemb compact
    γ.continuous (hemb.injective.comp hγ) hab hac hbc F0 hF0
  refine ⟨F, hF, ?_⟩
  have hbound (D : aok g γ) : F.energy g ≤ D.area := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨Q, hQ, hQE⟩ := opz g e he hinj compact
      a b c hab hac hbc D hε
    exact (hF.2 Q hQ).trans hQE
  apply le_csInf (show (range fun D : aok g γ => D.area).Nonempty from
    ⟨D0.area, D0, rfl⟩)
  rintro x ⟨D, rfl⟩
  exact hbound D
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Bundle Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aKP
variable {P : Type*} [Qn P] [NormedSpace ℝ P]
  {M : Type*} [Qb M] [Qd lQ M]
  [Qe (𝓡 3) ∞ M] {a b : ℝ}
theorem clf (F : bY 3 M (Icc a b))
    (c : P × (ℝ × ℝ) → M) (U : Set (P × (ℝ × ℝ)))
    (aLS : ∀ z ∈ U, z.2.2 ∈ Icc a b)
    (hc : Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞ c U)
    (Y Z : (z : P × (ℝ × ℝ)) → Ql (𝓡 3) (c z))
    (hY : Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3).tangent ∞
      (fun z => (⟨c z, Y z⟩ : Qr (𝓡 3) M)) U)
    (hZ : Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3).tangent ∞
      (fun z => (⟨c z, Z z⟩ : Qr (𝓡 3) M)) U) :
    Qf ℝ ∞ (fun z => (F.metric z.2.2).inner (c z) (Y z) (Z z)) U := by
  have ht : Qo 𝓘(ℝ, P × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : P × (ℝ × ℝ) => z.2.2) := contDiff_snd.snd.contMDiff
  have hg := F.smooth.comp (ht.contMDiffOn.prodMk hc)
    (fun z hz => ⟨aLS z hz, mem_univ _⟩)
  suffices Qg 𝓘(ℝ, P × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z => (F.metric z.2.2).inner (c z) (Y z) (Z z)) U from this.contDiffOn
  intro z hz
  have hp : ContMDiffWithinAt 𝓘(ℝ, P × (ℝ × ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
      (fun w => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (c w)
        ((F.metric w.2.2).inner (c w) (Y w) (Z w))) U z :=
    (hg z hz).clm_bundle_apply₂ (hY z hz) (hZ z hz)
  exact (Bundle.contMDiffWithinAt_totalSpace.mp hp).2
theorem orY
    (c : P × (ℝ × ℝ) → M) (U : Set (P × (ℝ × ℝ))) (hU : IsOpen U)
    (hc : Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞ c U)
    (v : P × (ℝ × ℝ) → ℝ) (hv : Qf ℝ ∞ v U)
    (Y : (z : P × (ℝ × ℝ)) → Ql (𝓡 3) (c z))
    (hY : Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3).tangent ∞
      (fun z => (⟨c z, Y z⟩ : Qr (𝓡 3) M)) U) :
    Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3).tangent ∞
      (fun z => (⟨c z, v z • Y z⟩ : Qr (𝓡 3) M)) U := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hc.contMDiffAt (hU.mem_nhds hz), ?_⟩
  have jU := (hv.contMDiffOn.contMDiffAt (hU.mem_nhds hz)).smul
    (Bundle.contMDiffAt_totalSpace.mp (hY.contMDiffAt (hU.mem_nhds hz))).2
  apply jU.congr_of_eventuallyEq
  let e := trivializationAt lQ (Ql (𝓡 3)) (c z)
  have iJ : ∀ᶠ w in 𝓝 z, c w ∈ e.baseSet :=
    (hc.contMDiffAt (hU.mem_nhds hz)).continuousAt
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (c z)))
  filter_upwards [iJ] with w hw
  change (e ⟨c w, v w • Y w⟩).2 = v w • (e ⟨c w, Y w⟩).2
  simpa only [e.continuousLinearMapAt_apply_of_mem ℝ hw] using
    (e.continuousLinearMapAt ℝ (c w)).map_smul (v w) (Y w)
theorem k5V (F : bY 3 M (Icc a b))
    (c : P × (ℝ × ℝ) → M) (U : Set (P × (ℝ × ℝ))) (hU : IsOpen U)
    (aLS : ∀ z ∈ U, z.2.2 ∈ Icc a b)
    (hc : Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞ c U)
    (ajq : ∀ z ∈ U,
      jV (n := 3) (fun x => c (z.1, (x, z.2.2))) z.2.1 ≠ 0) :
    Qf ℝ ∞
      (fun z => oc F (fun x t => c (z.1, (x, t))) z.2.2 z.2.1) U := by
  have hX := jt8 c U hU hc
  exact (clf F c U aLS hc _ _ hX hX).sqrt
    (fun z hz => ((F.metric z.2.2).pos _ _ (ajq z hz)).ne')
theorem t78 (F : bY 3 M (Icc a b))
    (c : P × (ℝ × ℝ) → M) (U : Set (P × (ℝ × ℝ))) (hU : IsOpen U)
    (aLS : ∀ z ∈ U, z.2.2 ∈ Icc a b)
    (hc : Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞ c U)
    (ajq : ∀ z ∈ U,
      jV (n := 3) (fun x => c (z.1, (x, z.2.2))) z.2.1 ≠ 0) :
    Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3).tangent ∞
      (fun z => (⟨c z,
        afv F (fun x t => c (z.1, (x, t))) z.2.2 z.2.1⟩ :
          Qr (𝓡 3) M)) U := by
  have hv := (k5V F c U hU aLS hc ajq).inv
    (fun z hz => (Real.sqrt_pos.mpr ((F.metric z.2.2).pos _ _ (ajq z hz))).ne')
  exact orY c U hU hc _ hv _
    (jt8 c U hU hc)
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.aKP
variable {P : Type*} [Qn P] [NormedSpace ℝ P]
  {M : Type*} [Qb M] [Qd lQ M]
  [Qe (𝓡 3) ∞ M] {V : Set P} {J : Set ℝ}
theorem t8O
    (Gamma : P → ℝ → yW (M := M)) (hV : IsOpen V) (hJ : IsOpen J)
    (ahj : Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞
      (fun z => qo (Gamma z.1 z.2.2) z.2.1) (V ×ˢ (univ ×ˢ J))) :
    Qi (fun z : P × ℝ => Gamma z.1 z.2) (V ×ˢ J) := by
  have hU : IsOpen (V ×ˢ (univ ×ˢ J) : Set (P × (ℝ × ℝ))) :=
    hV.prod (isOpen_univ.prod hJ)
  have zW := jt8 _ _ hU ahj
  have hmap : Qc (fun z : (P × ℝ) × ℝ => (z.1.1, (z.2, z.1.2))) :=
    continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd)
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply k50 _ (Gamma z.1 z.2)
  · intro x
    rw [← nhds_prod_eq]
    exact (ahj.continuousOn.continuousAt (hU.mem_nhds
      ⟨hz.1, mem_univ _, hz.2⟩)).comp hmap.continuousAt
  · intro x
    rw [← nhds_prod_eq]
    exact (zW.continuousOn.continuousAt (hU.mem_nhds
      ⟨hz.1, mem_univ _, hz.2⟩)).comp hmap.continuousAt
theorem t8P
    (Gamma : P → ℝ → yW (M := M)) (hV : IsOpen V) (hJ : IsOpen J)
    (ahj : Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞
      (fun z => qo (Gamma z.1 z.2.2) z.2.1) (V ×ˢ (univ ×ˢ J)))
    {ι : Type*} {l : Filter ι} (p : ι → P) (p0 : P) (hp0 : p0 ∈ V)
    (hp : Tendsto p l (𝓝 p0)) (q : ℝ) (hq : q ∈ J)
    (gamma : yW (M := M))
    (hbase : ∀ x, qo (Gamma p0 q) x = qo gamma x) :
    Tendsto (fun i => Gamma (p i) q) l (𝓝 gamma) := by
  have hU : IsOpen (V ×ˢ (univ ×ˢ J) : Set (P × (ℝ × ℝ))) :=
    hV.prod (isOpen_univ.prod hJ)
  have zW := jt8 _ _ hU ahj
  have hmap (x : ℝ) : Tendsto (fun z : ι × ℝ => (p z.1, (z.2, q)))
      (l ×ˢ 𝓝 x) (𝓝 (p0, (x, q))) :=
    (hp.comp tendsto_fst).prodMk_nhds (tendsto_snd.prodMk_nhds tendsto_const_nhds)
  apply k50 _ gamma
  · intro x
    have h := (ahj.continuousOn.continuousAt (hU.mem_nhds
      ⟨hp0, mem_univ _, hq⟩)).tendsto.comp (hmap x)
    simpa +instances only [Function.comp_def, hbase x] using! h
  · intro x
    have h := (zW.continuousOn.continuousAt (hU.mem_nhds
      ⟨hp0, mem_univ _, hq⟩)).tendsto.comp (hmap x)
    have he : (⟨qo (Gamma p0 q) x,
        jV (n := 3) (qo (Gamma p0 q)) x⟩ :
          Qr (𝓡 3) M) =
        (⟨qo gamma x, jV (n := 3) (qo gamma) x⟩ :
          Qr (𝓡 3) M) :=
      congrArg (fun f : ℝ → M => (⟨f x, jV (n := 3) f x⟩ :
        Qr (𝓡 3) M)) (funext hbase)
    simpa +instances only [Function.comp_def, he] using! h
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {Z : Type u} [Qb Z] [CompactSpace Z]
  {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tCo
    (F : bY n M (Icc a b)) (hcompact : Qh (univ : Set M))
    {e : M → W} (he : Qo (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → M}
    (jD : Qg 𝓘(ℝ, W) (𝓡 n) ∞ rho U)
    (bEJ : ∀ p, rho (e p) = p)
    (c : Z → ℝ → ℝ → M) (hc : ∀ z, aeE F (c z))
    (hzero : Qc (fun z : Z × ℝ => e (c z.1 z.2 a)))
    (fO : Qc (fun z : Z × ℝ =>
      deriv (fun y => e (c z.1 y a)) z.2))
    (kJ : Qc (fun z : Z × ℝ =>
      deriv (deriv (fun y => e (c z.1 y a))) z.2))
    {R nu0 V0 B0 : ℝ}
    (hR : 0 ≤ R) (cPO : 0 < nu0) (hV0 : 0 ≤ V0) (hB0 : 0 ≤ B0)
    (z5 : ∀ z x, nu0 ≤ oc F (c z) a x ∧
      oc F (c z) a x ≤ V0)
    (awQ : ∀ z x, |deriv (oc F (c z) a) x| ≤ B0)
    (acn : ∀ z t, t ∈ Ioo a b → ∀ x,
      abB F (c z) t x ≤ R) :
    Qc (fun z : (Z × ℝ) × Icc a b => e (c z.1.1 z.1.2 z.2)) ∧
    Qc (fun z : (Z × ℝ) × Icc a b =>
      deriv (fun y => e (c z.1.1 y z.2)) z.1.2) ∧
    Qc (fun z : (Z × ℝ) × Icc a b =>
      deriv (deriv (fun y => e (c z.1.1 y z.2))) z.1.2) := by
  classical
  have hab : a < b := by
    obtain ⟨s, hs, t, ht, hne⟩ := F.nontrivial
    by_contra! h
    apply hne
    linarith [hs.1, hs.2, ht.1, ht.2]
  let Y := (W × W) × W
  let J : (Z × ℝ) × ℝ → Y := fun w =>
    ((e (c w.1.1 w.1.2 w.2), deriv (fun y => e (c w.1.1 y w.2)) w.1.2),
      deriv (deriv (fun y => e (c w.1.1 y w.2))) w.1.2)
  have hstep (T : ℝ) (haT : a ≤ T) (hTb : T < b)
      (hJT : Qc (fun z : Z × ℝ => J (z, T))) :
      ∃ S : ℝ, T < S ∧ S ≤ b ∧ Qi J (univ ×ˢ Icc T S) := by
    let FT := bkh F T b (Icc_subset_Icc haT le_rfl) hTb
    have hct (z : Z) : aeE FT (c z) :=
      bLl (gqP.mpr (hc z)) T b
        (Icc_subset_Icc haT le_rfl) hTb
    let LT := fHn FT hcompact
    have hg0 : Qc (fun z : Z × ℝ => e (c z.1 z.2 T)) := hJT.fst.fst
    have hg1 : Qc (fun z : Z × ℝ =>
        deriv (fun y => e (c z.1 y T)) z.2) := hJT.fst.snd
    have hg2 : Qc (fun z : Z × ℝ =>
        deriv (deriv (fun y => e (c z.1 y T))) z.2) := hJT.snd
    obtain ⟨kN, tCp, tCq⟩ :=
      joZ FT (fun _ : Z => T) continuous_const
        (fun _ => ⟨le_rfl, hTb.le⟩) (fun z x => c z x T)
        (fun z => (hct z).wA_regular T ⟨le_rfl, hTb.le⟩)
        he hU heU jD bEJ hg0 hg1 hg2
    obtain ⟨S, hTS, hSb, d, hd, hd0, _hdi, a6j, hd1, hd2⟩ :=
      LT.odD Z (fun z x => c z x T) kN tCp tCq
        (fun z => (hct z).periodic T ⟨le_rfl, hTb.le⟩)
        (fun z => (hct z).wA_regular T ⟨le_rfl, hTb.le⟩)
        (fun z x => (hct z).immersed T ⟨le_rfl, hTb.le⟩ x)
    have hmatch (z : Z) : ∀ t ∈ Icc T S, ∀ x, c z x t = d z x t :=
      LT.kWe S hTS hSb (c z) (d z)
        (bsM (b0q (hct z)) (Icc_subset_Icc_right hSb))
        (hd z) (fun x => (hd0 z x).symm)
    let reorder : (Z × Icc T S) × ℝ → (Z × ℝ) × Icc T S :=
      fun w => ((w.1.1, w.2), w.1.2)
    have dy0 : Continuous reorder := by fun_prop
    obtain ⟨_hspace, hz, hp, hq⟩ :=
      tB1 FT
        (fun z : Z × Icc T S => (z.2 : ℝ))
        (continuous_subtype_val.comp continuous_snd)
        (fun z => ⟨z.2.2.1, z.2.2.2.trans hSb⟩)
        (fun z x => d z.1 x z.2) (a6j.comp dy0)
        (hd1.comp dy0) (hd2.comp dy0)
        (fun z => (hd z.1).wA_regular z.2 z.2.2) he hU heU jD bEJ
    let tCr : (Z × ℝ) × Icc T S → (Z × Icc T S) × ℝ :=
      fun w => ((w.1.1, w.2), w.1.2)
    have tCs : Continuous tCr := by fun_prop
    have tCt : Qc (fun w : (Z × ℝ) × Icc T S =>
        ((e (d w.1.1 w.1.2 w.2), deriv (fun y => e (d w.1.1 y w.2)) w.1.2),
          deriv (deriv (fun y => e (d w.1.1 y w.2))) w.1.2)) :=
      ((hz.prodMk hp).prodMk hq).comp tCs
    have ana : Qc (fun w : (Z × ℝ) × Icc T S => J (w.1, w.2)) := by
      apply tCt.congr
      intro w
      exact congrArg (fun f : ℝ → W => ((f w.1.2, deriv f w.1.2),
        deriv (deriv f) w.1.2))
        (funext (fun x => congrArg e (hmatch w.1.1 w.2 w.2.2 x).symm))
    refine ⟨S, hTS, hSb, ?_⟩
    rw [continuousOn_iff_continuous_domRestrict]
    let inclusion : (univ ×ˢ Icc T S : Set ((Z × ℝ) × ℝ)) →
        (Z × ℝ) × Icc T S := fun w => (w.1.1, ⟨w.1.2, w.2.2⟩)
    have cZi : Continuous inclusion := by fun_prop
    exact ana.comp cZi
  have hJ0 : Qc (fun z : Z × ℝ => J (z, a)) :=
    (hzero.prodMk fO).prodMk kJ
  obtain ⟨T0, fHw, dy1, hT0⟩ := hstep a le_rfl hab hJ0
  let E : Set ℝ := {T | a ≤ T ∧ T ≤ b ∧ Qi J (univ ×ˢ Icc a T)}
  have oeb : T0 ∈ E := ⟨fHw.le, dy1, hT0⟩
  have hE : E.Nonempty := ⟨T0, oeb⟩
  have oec : BddAbove E := ⟨b, fun T hT => hT.2.1⟩
  let aJH := sSup E
  have jo0 : a < aJH := fHw.trans_le (le_csSup oec oeb)
  have jo1 : aJH ≤ b := csSup_le hE (fun T hT => hT.2.1)
  have hbelow (k : ℝ) (hk : k < aJH) :
      Qi J (univ ×ˢ Icc a k) := by
    obtain ⟨T, hT, hkT⟩ := exists_lt_of_lt_csSup hE hk
    exact hT.2.2.mono (prod_mono Subset.rfl (Icc_subset_Icc_right hkT.le))
  obtain ⟨tau, hat, oed⟩ := exists_between jo0
  have cPP : tau < b := oed.trans_le jo1
  let X := (Z × ℝ) × Icc a aJH
  let clamp : ℝ → X → Y := fun k w => J (w.1, min (w.2 : ℝ) k)
  have iJ : ∀ᶠ k : ℝ in 𝓝[<] aJH, tau < k ∧ k < aJH := by
    have nW : ∀ᶠ k : ℝ in 𝓝[<] aJH, tau < k :=
      (eventually_gt_nhds oed).filter_mono nhdsWithin_le_nhds
    exact nW.and self_mem_nhdsWithin
  have bqd : ∀ᶠ k : ℝ in 𝓝[<] aJH, Qc (clamp k) := by
    filter_upwards [iJ] with k hk
    have hmap : Qc (fun w : X => (w.1, min (w.2 : ℝ) k)) := by
      change Continuous (fun w : (Z × ℝ) × Icc a aJH => (w.1, min (w.2 : ℝ) k))
      exact continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).min continuous_const)
    exact (hbelow k hk.2).comp_continuous hmap
      (fun w => ⟨mem_univ _, le_min w.2.2.1 (hat.trans hk.1).le, min_le_right _ _⟩)
  have abE : TendstoUniformly clamp (fun w : X => J (w.1, w.2))
      (𝓝[<] aJH) := by
    rw [Metric.tendstoUniformly_iff]
    intro epsilon hepsilon
    obtain ⟨eta, jh, hmod⟩ := tCu
      F hcompact he hU heU jD bEJ hat cPP hR cPO hV0 hB0 epsilon hepsilon
    have lZ : ∀ᶠ k : ℝ in 𝓝[<] aJH, aJH - eta < k :=
      (eventually_gt_nhds (sub_lt_self aJH jh)).filter_mono nhdsWithin_le_nhds
    filter_upwards [iJ, lZ] with k hk hP4 w
    by_cases htk : (w.2 : ℝ) ≤ k
    · simpa only [clamp, min_eq_left htk, dist_self] using hepsilon
    · have hkt : k < (w.2 : ℝ) := lt_of_not_ge htk
      have ht : (w.2 : ℝ) ∈ Icc tau b :=
        ⟨hk.1.le.trans hkt.le, w.2.2.2.trans jo1⟩
      have hkI : k ∈ Icc tau b := ⟨hk.1.le, hk.2.le.trans jo1⟩
      have hdist : |(w.2 : ℝ) - k| < eta := by
        rw [abs_of_nonneg (sub_nonneg.mpr hkt.le)]
        linarith only [w.2.2.2, hP4]
      have h := hmod (c w.1.1) (hc w.1.1) (z5 w.1.1) (awQ w.1.1)
        (acn w.1.1) w.2 ht k hkI hdist w.1.2
      change dist (J (w.1, (w.2 : ℝ))) (J (w.1, min (w.2 : ℝ) k)) < epsilon
      rw [min_eq_right hkt.le]
      change max (max ‖e (c w.1.1 w.1.2 w.2) - e (c w.1.1 w.1.2 k)‖
        ‖deriv (fun y => e (c w.1.1 y w.2)) w.1.2 -
          deriv (fun y => e (c w.1.1 y k)) w.1.2‖)
        ‖deriv (deriv (fun y => e (c w.1.1 y w.2))) w.1.2 -
          deriv (deriv (fun y => e (c w.1.1 y k))) w.1.2‖ < epsilon
      exact max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨h.1, h.2.1⟩, h.2.2⟩
  have hprefix : Qi J (univ ×ˢ Icc a aJH) := by
    have hclosed := abE.continuous bqd.frequently
    rw [continuousOn_iff_continuous_domRestrict]
    let inclusion : (univ ×ˢ Icc a aJH : Set ((Z × ℝ) × ℝ)) → X :=
      fun w => (w.1.1, ⟨w.1.2, w.2.2⟩)
    have cZi : Continuous inclusion := by fun_prop
    exact hclosed.comp cZi
  have hP5 : aJH = b := by
    apply le_antisymm jo1
    by_contra! hTb
    have hJT : Qc (fun z : Z × ℝ => J (z, aJH)) :=
      hprefix.comp_continuous (continuous_id.prodMk continuous_const)
        (fun _ => ⟨mem_univ _, jo0.le, le_rfl⟩)
    obtain ⟨S, oee, hSb, hright⟩ := hstep aJH jo0.le hTb hJT
    have oL : Qi J (univ ×ˢ Icc a S) := by
      apply (hprefix.union_of_isClosed hright
        (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)).mono
      intro w hw
      by_cases htime : w.2 ≤ aJH
      · exact Or.inl ⟨hw.1, hw.2.1, htime⟩
      · exact Or.inr ⟨hw.1, (lt_of_not_ge htime).le, hw.2.2⟩
    have bRJ : S ∈ E := ⟨jo0.le.trans oee.le, hSb, oL⟩
    exact (not_lt_of_ge (le_csSup oec bRJ)) oee
  rw [hP5] at hprefix
  have hfinal : Qc (fun w : (Z × ℝ) × Icc a b => J (w.1, w.2)) :=
    hprefix.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun w => ⟨mem_univ _, w.2.2⟩)
  exact ⟨hfinal.fst.fst, hfinal.fst.snd, hfinal.snd⟩
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tNL [T2Space M]
    (F : bY n M (Icc a b)) (hcompact : Qh (univ : Set M))
    (c : ℝ → ℝ → M) (hc : akG F c (Icc a b))
    {s r r' delta aNH : ℝ} (hs : s ∈ Icc a b)
    (czB : r' < r) (ojT : delta < aNH)
    (biS : d43 F c s r delta) :
    ∀ᶠ t in 𝓝[Icc a b] s, d43 F c t r' aNH := by
  have hab : a < b := by
    obtain ⟨u, hu, v, hv, hne⟩ := F.nontrivial
    by_contra! h
    apply hne
    linarith only [hu.1, hu.2, hv.1, hv.2, h]
  have hP : 0 < c9 := by unfold c9; positivity
  have hlocal := fHn F hcompact
  have hv := h2j F c hc hab
  have cPQ (t : ℝ) (ht : t ∈ Icc a b) := ojt F c hc ht
  let density : ℝ → ℝ → ℝ := fun t x => ah2 F c t x * oc F c t x
  have hdensity : Qi (fun z : ℝ × ℝ => density z.2 z.1)
      (univ ×ˢ Icc a b) := (ojU F c hc hab).mul hv
  have tNM (t : ℝ) (ht : t ∈ Icc a b) :
      Function.Periodic (density t) c9 := by
    intro x
    dsimp only [density, ah2]
    rw [k0C F c hc hlocal hab ht x, cPQ t ht x]
  have afn (f : ℝ → ℝ → ℝ)
      (hcont : Qi (fun z : ℝ × ℝ => f z.2 z.1) (univ ×ˢ Icc a b))
      (p8 : ∀ t ∈ Icc a b, Function.Periodic (f t) c9)
      {epsilon : ℝ} (hepsilon : 0 < epsilon) :
      ∀ᶠ t in 𝓝[Icc a b] s, ∀ alpha beta : ℝ,
        alpha ≤ beta → beta ≤ alpha + c9 →
        |(∫ x in alpha..beta, f t x) - (∫ x in alpha..beta, f s x)| ≤
          epsilon * c9 := by
    have tNN : Qh (Icc (0 : ℝ) (2 * c9)) := isCompact_Icc
    have hswap : Qi f.uncurry (Icc a b ×ˢ Icc 0 (2 * c9)) :=
      hcont.comp continuous_swap.continuousOn (fun _ hz => ⟨mem_univ _, hz.1⟩)
    obtain ⟨U, hU, huniform⟩ : ∃ U ∈ 𝓝[Icc a b] s,
        ∀ t ∈ U, ∀ x ∈ Icc 0 (2 * c9), dist (f t x) (f s x) < epsilon :=
      tNN.mem_uniformity_of_prod hswap hs (Metric.dist_mem_uniformity hepsilon)
    have sO (t : ℝ) (ht : t ∈ Icc a b) : Qc (f t) :=
      hcont.comp_continuous (continuous_id.prodMk continuous_const)
        (fun _ => ⟨mem_univ _, ht⟩)
    filter_upwards [hU, self_mem_nhdsWithin] with t htU ht
    intro alpha beta horder hone
    let k := toIcoDiv hP 0 alpha
    let d : ℝ := (k : ℝ) * c9
    have hnormal : alpha - d ∈ Ico 0 c9 := by
      dsimp only [d, k]
      simpa only [zero_add, zsmul_eq_mul] using sub_toIcoDiv_zsmul_mem_Ico hP 0 alpha
    have horder' : alpha - d ≤ beta - d := sub_le_sub_right horder d
    have aa9 (x : ℝ) (hx : x ∈ Icc (alpha - d) (beta - d)) :
        x ∈ Icc 0 (2 * c9) := by
      constructor <;> linarith only [hnormal.1, hnormal.2, hone, hx.1, hx.2]
    have hshift (u : ℝ) (hu : u ∈ Icc a b) :
        (∫ x in alpha..beta, f u x) = ∫ x in alpha - d..beta - d, f u x := by
      calc
        _ = ∫ x in alpha..beta, f u (x - d) := by
          apply intervalIntegral.integral_congr
          intro x _
          exact ((p8 u hu).sub_int_mul_eq k).symm
        _ = _ := intervalIntegral.integral_comp_sub_right (f := f u) d
    have hIt : IntervalIntegrable (f t) volume (alpha - d) (beta - d) :=
      (sO t ht).intervalIntegrable _ _
    have hIs : IntervalIntegrable (f s) volume (alpha - d) (beta - d) :=
      (sO s hs).intervalIntegrable _ _
    rw [hshift t ht, hshift s hs, ← intervalIntegral.integral_sub hIt hIs]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := alpha - d) (b := beta - d) (f := fun x => f t x - f s x)
      (C := epsilon) (by
        intro x hx
        have hx' : x ∈ Icc (alpha - d) (beta - d) :=
          Ioc_subset_Icc_self (by simpa only [uIoc_of_le horder'] using hx)
        simpa only [Real.norm_eq_abs, Real.dist_eq] using
          (huniform t htU x (aa9 x hx')).le)
    have uj : |(beta - d) - (alpha - d)| ≤ c9 := by
      rw [abs_of_nonneg (sub_nonneg.mpr horder')]
      linarith only [hone]
    exact (show |∫ x in alpha - d..beta - d, f t x - f s x| ≤
      epsilon * |(beta - d) - (alpha - d)| by
        simpa only [Real.norm_eq_abs] using hbound).trans
          (mul_le_mul_of_nonneg_left uj hepsilon.le)
  let cHi := (r - r') / (2 * c9)
  let c9i := (aNH - delta) / (2 * c9)
  have tNO : 0 < cHi :=
    div_pos (sub_pos.mpr czB) (mul_pos (by norm_num) hP)
  have tNP : 0 < c9i :=
    div_pos (sub_pos.mpr ojT) (mul_pos (by norm_num) hP)
  have tNQ : cHi * (2 * c9) = r - r' :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hP.ne')
  have tNR : c9i * (2 * c9) = aNH - delta :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hP.ne')
  filter_upwards [afn (oc F c) hv cPQ tNO,
    afn density hdensity tNM tNP] with t htL htD
  intro alpha beta horder hone uj
  have hL := (abs_le.mp (htL alpha beta horder hone)).1
  change -(cHi * c9) ≤
    akH F c t alpha beta - akH F c s alpha beta at hL
  have z5 : akH F c s alpha beta ≤ r := by
    nlinarith only [hL, uj, tNQ, czB]
  have aqn := biS alpha beta horder hone z5
  have hD := (abs_le.mp (htD alpha beta horder hone)).2
  change aNF F c t alpha beta - aNF F c s alpha beta ≤
    c9i * c9 at hD
  nlinarith only [hD, aqn, tNR, ojT]
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
set_option maxHeartbeats 400000 in
theorem tOG [T2Space M]
    (F : bY n M (Icc a b)) (hcompact : IsCompact (univ : Set M))
    (G : bbY F) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (circumference : ℝ) (h : 0 < circumference),
        let P := G.product circumference h
        ∀ c : ℝ → ℝ → P.charts.Point,
          akG P.flow c (Icc a b) →
          ∀ s T : ℝ, a ≤ s → s < T → T ≤ b → T - s ≤ 1 →
            (∀ t ∈ Ioo s T, ∀ x, aiN P.flow c 0 t x ≤ 2 / (t - s)) →
            ∀ t ∈ Ioo s T, ∀ i x,
              aiN P.flow c i t x ≤ C i / (t - s) ^ (i + 1) := by
  classical
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  obtain ⟨czD, cQb, bqm⟩ :=
    okt F hcompact
  let Bound : ℕ → ℝ → Prop := fun i C =>
    ∀ (circumference : ℝ) (h : 0 < circumference),
      let P := G.product circumference h
      ∀ c : ℝ → ℝ → P.charts.Point,
        akG P.flow c (Icc a b) →
        ∀ s T : ℝ, a ≤ s → s < T → T ≤ b → T - s ≤ 1 →
          (∀ t ∈ Ioo s T, ∀ x, aiN P.flow c 0 t x ≤ 2 / (t - s)) →
          ∀ t ∈ Ioo s T, ∀ x,
            aiN P.flow c i t x ≤ C / (t - s) ^ (i + 1)
  have hbound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ Bound m C := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm0 : m = 0
      · subst m
        refine ⟨2, by norm_num, ?_⟩
        intro circumference h
        dsimp only
        intro c _hc s T _has _hsT _hTb _hshort kq t ht x
        simpa only [Nat.zero_add, pow_one] using kq t ht x
      have a2D : 0 < m := Nat.pos_of_ne_zero hm0
      have hI (i : Fin m) := ih i i.isLt
      choose Ci hCi hYQ using hI
      let L := 1 + ∑ i : Fin m, (2 : ℝ) ^ (i.val + 1) * Real.sqrt (Ci i)
      have hL : 1 ≤ L := le_add_of_nonneg_right
        (Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
      have hL0 : 0 ≤ L := zero_le_one.trans hL
      let K := G.K0 + G.K1 + G.K2 + ∑ d ∈ Finset.range (m + 2), czD d
      have jrt : 0 ≤ ∑ d ∈ Finset.range (m + 2), czD d :=
        Finset.sum_nonneg (fun d _ => cQb d)
      have hK : 0 ≤ K := by
        dsimp only [K]
        linarith only [G.nonnegative.1, G.nonnegative.2.1, G.nonnegative.2.2, jrt]
      have b9V : G.K0 ≤ K := by
        dsimp only [K]
        linarith only [G.nonnegative.2.1, G.nonnegative.2.2, jrt]
      have h2E : G.K1 ≤ K := by
        dsimp only [K]
        linarith only [G.nonnegative.1, G.nonnegative.2.2, jrt]
      have h2G : G.K2 ≤ K := by
        dsimp only [K]
        linarith only [G.nonnegative.1, G.nonnegative.2.1, jrt]
      have fIN (d : ℕ) (hd : d ≤ m + 1) : czD d ≤ K := by
        have h := Finset.single_le_sum (fun j _ => cQb j)
          (Finset.mem_range.mpr (by omega : d < m + 2))
        dsimp only [K]
        linarith only [h, G.nonnegative.1, G.nonnegative.2.1, G.nonnegative.2.2]
      let c0 := 256 + 17 * aPK K K K
      let A1 := 113 + 10 * K
      let G1 := 2048 + 992 * K + 160000 * K ^ 2
      let c1 := A1 + G1
      let D0 : ℕ → ℝ := fun i => (Nat.factorial (i + 3) : ℝ) * K * L ^ (i + 3) +
        (2 : ℝ) ^ (i + 1) * L ^ 2
      let D1 : ℕ → ℝ := fun i => (2 : ℝ) ^ (i + 2) * D0 i * L +
        (cZA i : ℝ) * K * L ^ (i + 3)
      let T0 : ℕ → ℝ := fun i => (2 : ℝ) ^ (i + 1) * L ^ 3
      let coeff : ℕ → ℝ := fun i =>
        if i = 0 then c0 else if i = 1 then c1 else 2 * K + 4 * D1 i + T0 i ^ 2
      have hC0 : 0 ≤ aPK K K K := by unfold aPK; positivity
      have hc0 : 0 ≤ c0 := by dsimp only [c0]; positivity
      have hA1 : 0 ≤ A1 := by dsimp only [A1]; positivity
      have hG1 : 0 ≤ G1 := by dsimp only [G1]; positivity
      have hc1 : 0 ≤ c1 := add_nonneg hA1 hG1
      have hcoeff (i : ℕ) : 0 ≤ coeff i := by
        by_cases hi0 : i = 0
        · simpa only [coeff, if_pos hi0] using hc0
        by_cases hi1 : i = 1
        · simpa only [coeff, if_neg hi0, if_pos hi1] using hc1
        simp only [coeff, if_neg hi0, if_neg hi1]
        dsimp only [D0, D1, T0]
        positivity
      let Alpha : ℝ := ∑ i ∈ Finset.range (m + 1), coeff i
      let W : ℝ := (m : ℝ) + 1 + Alpha
      let Dc : ℝ := 8 * Alpha * W ^ m +
        Alpha * ∑ i ∈ Finset.range (m + 1), W ^ (m - i)
      have dO4 : 0 ≤ Alpha := Finset.sum_nonneg (fun i _ => hcoeff i)
      have hW : 0 ≤ W := by dsimp only [W]; positivity
      have hDc : 0 ≤ Dc := by
        dsimp only [Dc]
        exact add_nonneg (by positivity)
          (mul_nonneg dO4 (Finset.sum_nonneg (fun i _ => pow_nonneg hW _)))
      refine ⟨(2 : ℝ) ^ m * (8 * W ^ m + Dc), by positivity, ?_⟩
      intro circumference a0x
      dsimp only
      intro c hc s T has hsT hTb tO kq t ht x
      let P := G.product circumference a0x
      let : Fact (0 < circumference) := ⟨a0x⟩
      let := P.charts.chartedSpace
      let rho := Real.sqrt (t - s)
      have aoM : 0 < t - s := sub_pos.mpr ht.1
      have jD : 0 < rho := Real.sqrt_pos.mpr aoM
      have eHY : rho ^ 2 = t - s := Real.sq_sqrt aoM.le
      have bK3 : rho ≤ 1 := by
        have hu : t - s ≤ 1 := by linarith only [ht.2, tO]
        nlinarith only [eHY, hu, jD]
      have dPd : 0 < rho ^ 2 := pow_pos jD 2
      have h3W : rho ^ 2 ≤ 1 := pow_le_one₀ jD.le bK3
      have okA : rho ^ 4 ≤ 1 := pow_le_one₀ jD.le bK3
      let alpha := s + (t - s) / 4
      let beta := (t + T) / 2
      have hsa : s < alpha := by dsimp only [alpha]; linarith only [ht.1]
      have d5P : a < alpha := has.trans_lt hsa
      have hat : alpha < t := by dsimp only [alpha]; linarith only [ht.1]
      have k1G : t < beta := by dsimp only [beta]; linarith only [ht.2]
      have k1H : beta < T := by dsimp only [beta]; linarith only [ht.2]
      have csp : alpha < beta := hat.trans k1G
      have kL : Icc alpha beta ⊆ Icc a b := fun u hu =>
        ⟨d5P.le.trans hu.1, hu.2.trans (k1H.le.trans hTb)⟩
      have hinner (u : ℝ) (hu : u ∈ Ioo alpha beta) : u ∈ Ioo s T :=
        ⟨hsa.trans hu.1, hu.2.trans k1H⟩
      have cPS : IsCompact (univ : Set P.charts.Point) := isCompact_univ
      have hlocal := u9.fHn P.flow cPS
      obtain ⟨phi, d, jw, hbij, hpos, _hperiod, hd, _hspace, heq⟩ :=
        hlocal.eK2 b (has.trans_lt (hsT.trans_le hTb)) le_rfl
          (Icc a b) (Or.inl rfl) c hc alpha beta d5P csp
          (k1H.le.trans hTb) kL
      let F' := bkh P.flow alpha beta kL csp
      have hd' : aeE F' d := bLl hd alpha beta Subset.rfl csp
      have nQ (f : ℝ → ℝ → P.charts.Point) (i : ℕ) (u y : ℝ) :
          abb F' f i u y = abb P.flow f i u y := by
        induction i generalizing y with
        | zero => rfl
        | succ i ih =>
          change arh P.flow f u (fun z => abb F' f i u z) y =
            arh P.flow f u (fun z => abb P.flow f i u z) y
          rw [show (fun z => abb F' f i u z) =
            (fun z => abb P.flow f i u z) from funext ih]
      have hsq (f : ℝ → ℝ → P.charts.Point) (i : ℕ) :
          aiN F' f i = aiN P.flow f i := by
        funext u y
        simp only [aiN, nQ]
        rfl
      have k0T (f : ℝ → ℝ → P.charts.Point) (i : ℕ) (u : ℝ) :
          (fun y => abb P.flow f i u y) =
            (fun y => abb P.flow (fun z _ => f z u) i u y) := by
        induction i with
        | zero => rfl
        | succ i ih =>
          funext y
          change arh P.flow f u (fun z => abb P.flow f i u z) y =
            arh P.flow (fun z _ => f z u) u
              (fun z => abb P.flow (fun w _ => f w u) i u z) y
          rw [ih]
          rfl
      have okB (f : ℝ → ℝ → P.charts.Point) (i : ℕ) (u y : ℝ) :
          aiN P.flow f i u y =
            aiN P.flow (fun z _ => f z u) i u y := by
        dsimp only [aiN]
        rw [congrFun (k0T f i u) y]
      have aeF (i : ℕ) (u : ℝ) (hu : u ∈ Ioo alpha beta) (y : ℝ) :
          aiN P.flow c i u y = aiN F' d i u (phi y) := by
        have c9q : (fun z _ : ℝ => c z u) = (fun z _ : ℝ => d (phi z) u) := by
          funext z v
          exact heq u (Ioo_subset_Icc_self hu) z
        have hcomp := u9.ojJ F' d hd'
          (jw.differentiable (by norm_num)) hpos hu i y
        rw [hsq (fun z v => d (phi z) v) i] at hcomp
        calc
          _ = aiN P.flow (fun z _ => c z u) i u y := okB c i u y
          _ = aiN P.flow (fun z _ => d (phi z) u) i u y := by rw [c9q]
          _ = aiN P.flow (fun z v => d (phi z) v) i u y :=
            (okB (fun z v => d (phi z) v) i u y).symm
          _ = _ := hcomp
      let R := 8 / rho ^ 2
      have hR : 0 ≤ R := by dsimp only [R]; positivity
      have bl8 (u : ℝ) (hu : u ∈ Ioo alpha beta) (y : ℝ) :
          aiN F' d 0 u y ≤ R := by
        obtain ⟨z, rfl⟩ := hbij.2 y
        rw [← aeF 0 u hu z]
        apply (kq u (hinner u hu) z).trans
        apply (div_le_div_iff₀ (sub_pos.mpr (hinner u hu).1) dPd).mpr
        dsimp only [alpha] at hu
        nlinarith only [hu.1, eHY]
      have a6x (i : ℕ) (hi : i < m) (u : ℝ) (hu : u ∈ Ioo alpha beta) (y : ℝ) :
          rho ^ (i + 1) * (F'.metric u).cV (d y u) (abb F' d i u y) ≤ L := by
        let ii : Fin m := ⟨i, hi⟩
        obtain ⟨z, rfl⟩ := hbij.2 y
        have hb := hYQ ii circumference a0x c hc s T has hsT hTb tO kq
          u (hinner u hu) z
        change aiN P.flow c i u z ≤ Ci ii / (u - s) ^ (i + 1) at hb
        rw [aeF i u hu z] at hb
        have gsn : 0 < u - s := sub_pos.mpr (hinner u hu).1
        have hmul := (le_div_iff₀ (pow_pos gsn (i + 1))).mp hb
        have cQ : rho ^ 2 ≤ 4 * (u - s) := by
          dsimp only [alpha] at hu
          nlinarith only [hu.1, eHY]
        let q := aiN F' d i u (phi z)
        let v := (F'.metric u).cV (d (phi z) u) (abb F' d i u (phi z))
        have hq : 0 ≤ q := ((F'.metric u).toRiemannianMetric.toCore (d (phi z) u)).re_inner_nonneg _
        have hv : v ^ 2 = q := Real.sq_sqrt hq
        have htwo : ((2 : ℝ) ^ (i + 1)) ^ 2 = (4 : ℝ) ^ (i + 1) := by
          rw [← pow_mul, Nat.mul_comm (i + 1) 2, pow_mul]
          norm_num
        have aek : (rho ^ (i + 1) * v) ^ 2 ≤
            ((2 : ℝ) ^ (i + 1) * Real.sqrt (Ci ii)) ^ 2 := by
          calc
            _ = (rho ^ 2) ^ (i + 1) * q := by
              rw [mul_pow, hv, ← pow_mul, ← pow_mul]
              congr 2
              omega
            _ ≤ (4 * (u - s)) ^ (i + 1) * q :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dPd.le cQ _) hq
            _ = (4 : ℝ) ^ (i + 1) * (q * (u - s) ^ (i + 1)) := by rw [mul_pow]; ring
            _ ≤ (4 : ℝ) ^ (i + 1) * Ci ii := mul_le_mul_of_nonneg_left hmul (by positivity)
            _ = _ := by rw [mul_pow, htwo, Real.sq_sqrt (hCi ii)]
        have hnorm : rho ^ (i + 1) * v ≤ (2 : ℝ) ^ (i + 1) * Real.sqrt (Ci ii) := by
          nlinarith only [aek,
            mul_nonneg (show 0 ≤ (2 : ℝ) ^ (i + 1) by positivity) (Real.sqrt_nonneg (Ci ii))]
        exact hnorm.trans ((Finset.single_le_sum
          (fun j _ => mul_nonneg (show 0 ≤ (2 : ℝ) ^ (j.val + 1) by positivity)
            (Real.sqrt_nonneg (Ci j))) (Finset.mem_univ ii)).trans
              (le_add_of_nonneg_left zero_le_one))
      have af6 : awg P.flow K K K := by
        refine ⟨?_, ?_, ?_⟩
        · intro u hu p v hv
          exact ((G.cPJ circumference a0x).cPK u hu p v hv).trans b9V
        · intro u hu p v hv
          exact ((G.cPJ circumference a0x).e4_derivative u hu p v hv).trans h2E
        · intro u hu p v w hv hw
          exact ((G.cPJ circumference a0x).e4 u hu p v w hv hw).trans h2G
      have eLE : awg F' K K K :=
        dlF af6 alpha beta kL csp
      have dzw (i : ℕ) (u y : ℝ) : 0 ≤ aiN F' d i u y :=
        ((F'.metric u).toRiemannianMetric.toCore (d y u)).re_inner_nonneg _
      have hzero (u : ℝ) (hu : u ∈ Ioo alpha beta) (y : ℝ) :
          deriv (fun r => aiN F' d 0 r y) u -
              am2 F' d u (aiN F' d 0 u) y ≤
            -2 * aiN F' d 1 u y + c0 / rho ^ 4 := by
        have z8 := epX F' d hd' hK hK hK eLE hu y
        have hsplit := gsi F' d hd' hu y
        have hqR : abB F' d u y ≤ R := bl8 u hu y
        have hkR : ah2 F' d u y ≤ R + 1 := by
          nlinarith only [bLo F' d u y, hqR, sq_nonneg (ah2 F' d u y - 1)]
        have hsum : abB F' d u y + ah2 F' d u y ≤ 2 * R + 1 := by
          linarith only [hqR, hkR]
        have hq2 : abB F' d u y ^ 2 ≤ R ^ 2 :=
          pow_le_pow_left₀ (bOJ F' d u y) hqR 2
        have ayH : 4 * R ^ 2 + aPK K K K * (2 * R + 1) ≤ c0 / rho ^ 4 := by
          apply (le_div_iff₀ (pow_pos jD 4)).mpr
          have he : (4 * R ^ 2 + aPK K K K * (2 * R + 1)) * rho ^ 4 =
              256 + aPK K K K * (16 * rho ^ 2 + rho ^ 4) := by
            dsimp only [R]
            field_simp [jD.ne']
            ring
          rw [he]
          dsimp only [c0]
          nlinarith only [mul_le_mul_of_nonneg_left h3W hC0,
            mul_le_mul_of_nonneg_left okA hC0]
        change aiN F' d 1 u y =
          (F'.metric u).inner (d y u) (bxT F' d u y)
            (bxT F' d u y) + abB F' d u y ^ 2 at hsplit
        change deriv (fun r => abB F' d r y) u -
          am2 F' d u (abB F' d u) y ≤ _
        nlinarith only [z8, hsplit, hq2, ayH, mul_le_mul_of_nonneg_left hsum hC0]
      have fO (u : ℝ) (hu : u ∈ Ioo alpha beta) (y : ℝ) :
          deriv (fun r => aiN F' d 1 r y) u -
              am2 F' d u (aiN F' d 1 u) y ≤
            -aiN F' d 2 u y +
              (c1 / rho ^ 2) * aiN F' d 1 u y + c1 / rho ^ 6 := by
        have z8 := ojV F' d hd' hK hR eLE hu y
          (bl8 u hu y)
          (fun v hv => ((bqm circumference P 1 u (kL (Ioo_subset_Icc_self hu))
            (d y u)).1 v hv).trans (fIN 1 (by omega)))
          (fun v hv => ((bqm circumference P 2 u (kL (Ioo_subset_Icc_self hu))
            (d y u)).2 v hv).trans (fIN 2 (by omega)))
        have a2z : 14 * R + 10 * K + 1 ≤ A1 / rho ^ 2 := by
          apply (le_div_iff₀ dPd).mpr
          have he : (14 * R + 10 * K + 1) * rho ^ 2 = 112 + (10 * K + 1) * rho ^ 2 := by
            dsimp only [R]
            field_simp [jD.ne']
            ring
          rw [he]
          dsimp only [A1]
          nlinarith only [mul_le_mul_of_nonneg_left h3W (show 0 ≤ 10 * K + 1 by positivity)]
        have ayH : 4 * R ^ 3 + 2 * R * K * (7 * R + 6) + (K * (46 * R + 32)) ^ 2 ≤
            G1 / rho ^ 6 := by
          apply (le_div_iff₀ (pow_pos jD 6)).mpr
          have he : (4 * R ^ 3 + 2 * R * K * (7 * R + 6) + (K * (46 * R + 32)) ^ 2) * rho ^ 6 =
              2048 + 896 * K * rho ^ 2 + 96 * K * rho ^ 4 +
                K ^ 2 * rho ^ 2 * (368 + 32 * rho ^ 2) ^ 2 := by
            dsimp only [R]
            field_simp [jD.ne']
            ring
          have tO5 : 368 + 32 * rho ^ 2 ≤ 400 := by linarith only [h3W]
          have tO6 : (368 + 32 * rho ^ 2) ^ 2 ≤ 160000 := by
            have h := pow_le_pow_left₀ (show 0 ≤ 368 + 32 * rho ^ 2 by positivity) tO5 2
            norm_num at h
            exact h
          have hlast : K ^ 2 * rho ^ 2 * (368 + 32 * rho ^ 2) ^ 2 ≤ 160000 * K ^ 2 := by
            calc
              _ ≤ K ^ 2 * rho ^ 2 * 160000 :=
                mul_le_mul_of_nonneg_left tO6 (mul_nonneg (sq_nonneg K) dPd.le)
              _ ≤ K ^ 2 * 1 * 160000 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h3W (sq_nonneg K)) (by norm_num)
              _ = _ := by ring
          rw [he]
          dsimp only [G1]
          nlinarith only [hlast, mul_le_mul_of_nonneg_left h3W hK,
            mul_le_mul_of_nonneg_left okA hK]
        have hAc : A1 / rho ^ 2 ≤ c1 / rho ^ 2 :=
          div_le_div_of_nonneg_right (le_add_of_nonneg_right hG1) dPd.le
        have hGc : G1 / rho ^ 6 ≤ c1 / rho ^ 6 :=
          div_le_div_of_nonneg_right (le_add_of_nonneg_left hA1) (pow_nonneg jD.le _)
        exact z8.trans (add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right (a2z.trans hAc) (dzw 1 u y)))
          (ayH.trans hGc))
      have hpoint (i : ℕ) (hi : i ≤ m) (u : ℝ) (hu : u ∈ Ioo alpha beta) (y : ℝ) :
          deriv (fun r => aiN F' d i r y) u -
              am2 F' d u (aiN F' d i u) y ≤
            -aiN F' d (i + 1) u y +
              (coeff i / rho ^ 2) * aiN F' d i u y +
                coeff i / rho ^ (2 * i + 4) := by
        by_cases hi0 : i = 0
        · subst i
          simp only [coeff, if_pos rfl, Nat.zero_add, Nat.mul_zero]
          have hneg : -2 * aiN F' d 1 u y ≤
              -aiN F' d 1 u y := by
            simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right
              (by norm_num : (-2 : ℝ) ≤ -1) (dzw 1 u y)
          exact (hzero u hu y).trans (add_le_add
            (hneg.trans (le_add_of_nonneg_right
              (mul_nonneg (div_nonneg hc0 dPd.le) (dzw 0 u y)))) le_rfl)
        by_cases hi1 : i = 1
        · subst i
          simpa only [coeff, if_neg (by omega : (1 : ℕ) ≠ 0), if_pos rfl,
            if_true, Nat.reduceAdd, Nat.reduceMul] using fO u hu y
        have hi2 : 2 ≤ i := by omega
        have hh := (tOd F' d hd' i hi2
          jD bK3 hK hL hu y
          (fun j hj => a6x j (lt_of_lt_of_le hj hi) u hu y)
          (fun k hk v hv => ((bqm circumference P k u (kL (Ioo_subset_Icc_self hu))
            (d y u)).1 v hv).trans (fIN k (by omega)))
          (fun k hk v hv => ((bqm circumference P k u (kL (Ioo_subset_Icc_self hu))
            (d y u)).2 v hv).trans (fIN k (by omega)))).2
        have jg : rho ^ (2 * i + 4) *
            (-aiN F' d (i + 1) u y +
              (coeff i / rho ^ 2) * aiN F' d i u y +
                coeff i / rho ^ (2 * i + 4)) =
            -(rho ^ (2 * i + 4) * aiN F' d (i + 1) u y) +
              coeff i * (rho ^ (2 * i + 2) * aiN F' d i u y) + coeff i := by
          have he : rho ^ (2 * i + 4) = rho ^ (2 * i + 2) * rho ^ 2 := by
            rw [← pow_add]
          rw [he]
          field_simp [jD.ne']
        apply (mul_le_mul_iff_right₀ (pow_pos jD (2 * i + 4))).mp
        rw [jg]
        simpa only [coeff, if_neg hi0, if_neg hi1, D0, D1, T0] using hh
      have eLN : ∀ i ≤ m, ∀ u ∈ Ioo alpha beta, u - alpha ≤ rho ^ 2 → ∀ y,
          deriv (fun r => aiN F' d i r y) u -
              am2 F' d u (aiN F' d i u) y ≤
            -aiN F' d (i + 1) u y +
              (Alpha / rho ^ 2) * aiN F' d i u y +
                (Alpha / rho ^ 4) / (u - alpha) ^ i := by
        intro i hi u hu huH y
        have okC : coeff i ≤ Alpha := Finset.single_le_sum (fun j _ => hcoeff j)
          (Finset.mem_range.mpr (by omega))
        have gsn : 0 < u - alpha := sub_pos.mpr hu.1
        have ayH : coeff i / rho ^ (2 * i + 4) ≤ (Alpha / rho ^ 4) / (u - alpha) ^ i := by
          rw [div_div]
          apply (div_le_div_iff₀ (pow_pos jD _) (mul_pos (pow_pos jD _) (pow_pos gsn _))).mpr
          calc
            _ ≤ Alpha * (rho ^ 4 * (u - alpha) ^ i) :=
              mul_le_mul_of_nonneg_right okC (by positivity)
            _ ≤ Alpha * (rho ^ 4 * (rho ^ 2) ^ i) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ gsn.le huH i)
                (pow_nonneg jD.le _)) dO4
            _ = Alpha * rho ^ (2 * i + 4) := by
              rw [← pow_mul, ← pow_add]
              congr 2
              omega
        exact (hpoint i hi u hu y).trans (add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right okC dPd.le) (dzw i u y))) ayH)
      have htH : t - alpha ≤ rho ^ 2 := by
        dsimp only [alpha]
        linarith only [eHY, aoM]
      have fIO : rho ^ 2 / 2 ≤ t - alpha := by
        dsimp only [alpha]
        linarith only [eHY, aoM]
      have k1I : (m : ℝ) + 1 + (Alpha / rho ^ 2) * rho ^ 2 = W := by
        rw [div_mul_cancel₀ _ (pow_ne_zero _ jD.ne')]
      have tO7 : (Alpha / rho ^ 2) * W ^ m * R +
          (Alpha / rho ^ 4) * ∑ i ∈ Finset.range (m + 1), W ^ (m - i) = Dc / rho ^ 4 := by
        dsimp only [Dc, R]
        field_simp [jD.ne']
      have hfinite := k0I F' d hd' m
        (A := Alpha / rho ^ 2) (B := Alpha / rho ^ 4) (R := R) (H := rho ^ 2)
        (div_nonneg dO4 dPd.le) (div_nonneg dO4 (pow_nonneg jD.le _)) hR dPd.le
        (fun u hu _ y => bl8 u hu y) eLN (phi x) t ⟨hat, k1G⟩ htH
      rw [k1I, tO7] at hfinite
      rw [aeF m t ⟨hat, k1G⟩ x]
      have hnum : 0 ≤ W ^ m * R + (Dc / rho ^ 4) * rho ^ 2 :=
        add_nonneg (mul_nonneg (pow_nonneg hW m) hR)
          (mul_nonneg (div_nonneg hDc (pow_nonneg jD.le 4)) dPd.le)
      calc
        _ ≤ (W ^ m * R + (Dc / rho ^ 4) * (t - alpha)) / (t - alpha) ^ m := hfinite
        _ ≤ (W ^ m * R + (Dc / rho ^ 4) * rho ^ 2) / (t - alpha) ^ m :=
          div_le_div_of_nonneg_right
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left htH
              (div_nonneg hDc (pow_nonneg jD.le _))))
            (pow_nonneg (sub_nonneg.mpr hat.le) _)
        _ ≤ (W ^ m * R + (Dc / rho ^ 4) * rho ^ 2) / (rho ^ 2 / 2) ^ m :=
          div_le_div_of_nonneg_left hnum (pow_pos (half_pos dPd) _)
            (pow_le_pow_left₀ (half_pos dPd).le fIO _)
        _ = (2 : ℝ) ^ m * (8 * W ^ m + Dc) / (rho ^ 2) ^ (m + 1) := by
          dsimp only [R]
          rw [div_pow, pow_succ]
          field_simp [jD.ne']
          ring
        _ = (2 : ℝ) ^ m * (8 * W ^ m + Dc) / (t - s) ^ (m + 1) := by rw [eHY]
  choose C hC tO8 using hbound
  refine ⟨C, hC, ?_⟩
  intro circumference h
  dsimp only
  intro c hc s T has hsT hTb tO kq t ht i x
  exact tO8 i circumference h c hc s T has hsT hTb tO kq t ht x
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal
open Poincare.Analysis.acI.aq7
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qm M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  {K : oz n M} {S : afq K}
theorem yCa
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {a : EuclideanSpace ℝ (Fin n)} {r α β : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαβ : α ≤ β)
    (lC : Metric.closedBall a (2 * r) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) q).target)
    {φ : l9 n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ Metric.ball a (r / 2) ×ˢ Ioo α β)
    (hφ0 : ∀ z, 0 ≤ φ z) :
    let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
    let B := fun z : l9 n =>
      (G.limit.flow.metric (-z.2)).zR e z.1 *
        (z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l (e z.1, z.2))) *
          (-Canonical.ait φ z - (G.limit.flow.connection (-z.2)).laplacian
            (fun y => φ (e.symm y, z.2)) (e z.1))
    IntegrableOn B (Metric.ball a (r / 2) ×ˢ Ioo α β) ∧
      (∫ z in Metric.ball a (r / 2) ×ˢ Ioo α β, B z) ≤ 0 := by
  let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
  let O := Metric.ball a (r / 2)
  have hclosure : closure O = Metric.closedBall a (r / 2) :=
    closure_ball a (half_pos hr).ne'
  have lZ : closure O ⊆ Metric.closedBall a r := by
    rw [hclosure]
    exact Metric.closedBall_subset_closedBall (by linarith)
  have yCb : closure O ×ˢ Icc α β ⊆
      bY.aAD.domain (Iio (0 : ℝ)) e := by
    rw [bY.aAD.eSH]
    intro z hz
    exact ⟨lC ((Metric.closedBall_subset_closedBall (by linarith)) (lZ hz.1)),
      hα.trans_le hz.2.1⟩
  obtain ⟨L, hL⟩ := G.iCp
    P hσ l hlim q hr hα hαβ lC
  have hu : LipschitzOnWith L (fun z : l9 n => l (e z.1, z.2))
      (closure O ×ˢ Icc α β) := hL.mono (Set.prod_mono lZ Subset.rfl)
  apply bY.aAD.yCc
    G.limit.flow e contMDiffOn_chart_symm contMDiffOn_chart Metric.isOpen_ball
    (hclosure ▸ isCompact_closedBall _ _)
    (hclosure ▸ convex_closedBall _ _) hα yCb hu ?_ hφ hφc hφU hφ0
  filter_upwards [G.yCd
    P hσ l hlim q hr hα hαβ lC] with τ hτ
  intro ψ hψ hψc hψO hψ0
  exact (hτ ψ hψ hψc hψO hψ0).2
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
namespace bY
variable {M : Type} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qm M] [Qq M] [T3Space M]
theorem yHw
    {b Q : ℝ} {F : bY 3 M (Iic b)} {G : bY 3 M (Iic 0)}
    (hQ : 0 < Q)
    (atI : ∀ s : ℝ, aI5 (F.metric (b + s / Q))
      (G.metric s) (Diffeomorph.refl (𝓡 3) M ∞) Q)
    (hmono : ∀ s t : ℝ, s ≤ t → t ≤ b → ∀ x,
      (F.connection s).aF x ≤ (F.connection t).aF x) :
    ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ x,
      (G.connection s).aF x ≤ (G.connection t).aF x := by
  intro s t hst ht x
  have hs := (atI s).scalar_eq (F.connection (b + s / Q)) (G.connection s) x
  have ht' := (atI t).scalar_eq (F.connection (b + t / Q)) (G.connection t) x
  change (G.connection s).aF x =
    (F.connection (b + s / Q)).aF x / Q at hs
  change (G.connection t).aF x =
    (F.connection (b + t / Q)).aF x / Q at ht'
  rw [hs, ht']
  apply div_le_div_of_nonneg_right _ hQ.le
  apply hmono (b + s / Q) (b + t / Q) ?_ ?_ x
  · have hdiv := div_le_div_of_nonneg_right hst hQ.le
    linarith
  · have hdiv := div_nonpos_of_nonpos_of_nonneg ht hQ.le
    linarith
variable [T2Space M] [SecondCountableTopology M] [Qj M]
theorem yHK
    (P : auG)
    (F : bY 3 M (Iic 0)) {κ : ℝ} (hκ : 0 < κ)
    (hop : ∀ s ≤ 0, ∀ x, (F.connection s).aaO x)
    (hnc : aBl F κ)
    (hmono : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ x,
      (F.connection s).aF x ≤ (F.connection t).aF x)
    {t : ℝ} (ht : t ≤ 0) :
    a9p (F.metric t) (F.connection t) (κ / 27) := by
  refine ⟨div_pos hκ (by norm_num), ?_⟩
  intro p r hr hbound
  have hr3 : 0 < r / 3 := by positivity
  have hsub : (F.metric t).ball p (r / 3) ⊆ (F.metric t).ball p r := by
    intro q hq
    exact lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith))
  have hvol := hnc (r / 3) hr3 t ht p (r / 3) hr3 le_rfl (by
    intro s hs q hq
    have aya := ((F.connection s).cq0
      (P.acO 3 M (F.metric s) (F.connection s)) q
      (hop s (hs.2.trans ht) q)).trans (hmono s t hs.2 ht q)
    have htrace := (F.connection t).b82 q
    have yP := (le_abs_self _).trans (hbound q (hsub hq))
    rw [abs_of_nonneg (show 0 ≤ (F.connection s).iQ q from
      Real.sqrt_nonneg _)]
    have jg : (r / 3)⁻¹ ^ 2 = 9 * r⁻¹ ^ 2 := by
      rw [inv_div, div_pow]
      norm_num [div_eq_mul_inv]
    rw [jg]
    norm_num at htrace
    nlinarith [sq_nonneg r⁻¹])
  have hconstant : κ * (r / 3) ^ 3 = (κ / 27) * r ^ 3 := by ring
  rw [hconstant] at hvol
  exact hvol.trans (MeasureTheory.measure_mono hsub)
end bY
namespace bGs
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance yHL (D : d5 3) : Qj D.carrier :=
  connectedSpace_iff_univ.mpr D.connected
variable (C : ℕ → d5.{0} 3)
  (F : ∀ k, bY 3 (C k).carrier (Iic 0)) (p : ∀ k, (C k).carrier)
theorem mdC
    (P : auG)
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (hnc : ∀ k, aBl (F k) κ)
    (hmono : ∀ k s t, s ≤ t → t ≤ 0 → ∀ x,
      ((F k).connection s).aF x ≤ ((F k).connection t).aF x)
    (G : al3 C
      (fun k t => (F k).metric (t - δ)) p δ)
    (hcomplete : ∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t)) :
    ∀ t ∈ Iio δ, a9p
      (G.m4.metric t) (G.m4.connection t) (κ / 27) := by
  let aeN (k : ℕ) := (F k).bd3 δ
  have htime (a b : ℝ) (hb : b < δ) :
      ∀ᶠ k : ℕ in atTop, Icc a b ⊆ (fun t : ℝ => t - δ) ⁻¹' Iic 0 :=
    Eventually.of_forall fun k t ht => by
      change t - δ ≤ 0
      linarith [ht.2]
  have z9 := G.mdD aeN hδ htime hcomplete
    (κ / 27) (by
      intro t ht
      refine Eventually.of_forall fun k x r hr kq => ?_
      have b6x := (F k).yHK P hκ
        (hop k) (hnc k) (hmono k) (show t - δ ≤ 0 by change t < δ at ht; linarith)
      change ENNReal.ofReal ((κ / 27) * r ^ 3) ≤
        ((F k).metric (t - δ)).e6 (((F k).metric (t - δ)).ball x r)
      simpa only [auP] using b6x.2 x r hr kq)
  intro t ht
  refine ⟨div_pos hκ (by norm_num), ?_⟩
  intro x r hr kq
  rw [auP]
  exact z9 t ht x r hr kq
end bGs
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bGs
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable (C : ℕ → d5.{0} 3)
  (F : ∀ k, bY 3 (C k).carrier (Iic 0)) (p : ∀ k, (C k).carrier)
theorem p56
    (P : auG)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
      |((F k).connection t).iQ x| ≤ 4)
    (aiA : ∀ k, ((F k).connection 0).aF (p k) = 1)
    (hbase : ∀ k t, t ≤ 0 → ((F k).connection t).aF (p k) ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ G : al3 C (fun k t => (F k).metric (t - δ)) p δ,
        1 - (G.m4.connection 0).aF G.base ≤ B * δ ∧
        (G.m4.connection 0).aF G.base ≤ 1 := by
  obtain ⟨B, hB, yJ⟩ := yGR C F p
    P hc hop L hL hbound aiA hbase
  refine ⟨B, hB, ?_⟩
  intro δ hδ G
  let aeN (k : ℕ) := (F k).bd3 δ
  have htime : ∀ a b : ℝ, b < δ → ∀ᶠ k : ℕ in atTop,
      Icc a b ⊆ (fun t : ℝ => t - δ) ⁻¹' Iic 0 := by
    intro a b hb
    exact Eventually.of_forall fun k t ht => by
      change t - δ ≤ 0
      linarith [ht.2]
  have hconv := G.mdX aeN hδ htime 0 hδ G.base
  constructor
  · apply le_of_tendsto (tendsto_const_nhds.sub hconv)
    filter_upwards [G.ahP.tendsto_atTop.eventually yJ] with k hk
    change 1 - ((F (G.subsequence k)).connection (0 + -δ)).aF
      (G.embedding k G.base) ≤ B * δ
    rw [zero_add, G.ay7]
    simpa only [zero_sub, neg_neg] using hk (-δ) (by linarith)
  · apply le_of_tendsto hconv
    exact Eventually.of_forall fun k => by
      change ((F (G.subsequence k)).connection (0 + -δ)).aF
        (G.embedding k G.base) ≤ 1
      rw [zero_add, G.ay7]
      exact hbase (G.subsequence k) (-δ) (by linarith)
end PoincareMT.bGs
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afnX (C : d5.{0} 3) : Qj C.carrier :=
  connectedSpace_iff_univ.mpr C.connected
theorem p5J
    (P : auG)
    {κ ν : ℝ} (hκ : 0 < κ) (hν : 0 < ν) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (C : d5.{0} 3) (K : oz 3 C.carrier),
      K.kappa = κ → ∀ (p x : C.carrier) (r : ℝ), 0 < r →
      x ∈ (K.flow.metric 0).ball p r →
      ENNReal.ofReal (ν * r ^ 3) ≤ m7 (K.flow.metric 0)
        ((K.flow.metric 0).ball p r) →
      r ^ 2 * (K.flow.connection 0).aF x ≤ A := by
  classical
  by_contra hn
  have hbad (A : ℝ) (hA : 0 ≤ A) :
      ∃ (C : d5.{0} 3) (K : oz 3 C.carrier), K.kappa = κ ∧
        ∃ (p x : C.carrier) (r : ℝ), 0 < r ∧ x ∈ (K.flow.metric 0).ball p r ∧
          ENNReal.ofReal (ν * r ^ 3) ≤ m7 (K.flow.metric 0)
            ((K.flow.metric 0).ball p r) ∧
          A < r ^ 2 * (K.flow.connection 0).aF x := by
    by_contra hbad
    apply hn
    refine ⟨A, hA, ?_⟩
    intro C K aaS p x r hr hx z9
    by_contra hbound
    exact hbad ⟨C, K, aaS, p, x, r, hr, hx, z9, lt_of_not_ge hbound⟩
  choose C K aaS p x r hr hx z9 jg using
    fun k : ℕ ↦ hbad (k : ℝ) (Nat.cast_nonneg k)
  obtain ⟨S, _, _, hbound, z9⟩ :=
    yFc P C K hκ hν.le
      aaS p x r hr hx z9
      (tendsto_atTop_mono (fun k ↦ (jg k).le) tendsto_natCast_atTop_atTop)
  exact S.yFd
    P (by norm_num) (div_pos hν (by norm_num)) hbound z9
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
namespace cck
local instance afou (D : d5 3) : Qj D.carrier :=
  connectedSpace_iff_univ.mpr D.connected
theorem yGA
    (C : ℕ → d5.{0} 3)
    (K : ∀ k, oz 3 (C k).carrier)
    (p : ∀ k, (C k).carrier)
    (L : d5.{0} 3)
    (F : bY 3 L.carrier (Iic 0)) (q : L.carrier)
    {τ : ℝ} (hτ : τ ≤ 0)
    (aZq : L.aio (F.metric τ))
    (σ : ℕ → ℕ) (e : ∀ k, L.carrier → (C (σ k)).carrier)
    (hbase : ∀ᶠ k in atTop, e k q = p (σ k))
    (hsmooth : ∀ A : Set L.carrier, Qh A → ∀ᶠ k in atTop,
      ∀ x ∈ A, ContMDiffAt (𝓡 3) (𝓡 3) 1 (e k) x)
    (hbound : ∀ A : Set L.carrier, Qh A → ∀ᶠ k in atTop,
      ∀ x ∈ A, ∀ v : L.tangent x,
        ((K (σ k)).flow.metric 0).cV (e k x)
            (mfderiv (𝓡 3) (𝓡 3) (e k) x v) ≤
          2 * (F.metric 0).cV x v)
    (hsource : ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 ≤ B ∧
      ∀ k t, t ≤ 0 → ∀ x ∈ ((K k).flow.metric 0).ball (p k) A,
        |((K k).flow.connection t).iQ x| ≤ B)
    (djy : ∀ t : ℝ, t ≤ 0 → ∀ x : L.carrier,
      Tendsto (fun k => ((K (σ k)).flow.connection t).iQ (e k x))
        atTop (𝓝 ((F.connection t).iQ x))) :
    L.aio (F.metric 0) := by
  have hball : ∀ A : ℝ, 0 < A → ∀ x ∈ (F.metric 0).ball q A,
      ∀ᶠ k in atTop, e k x ∈ ((K (σ k)).flow.metric 0).ball (p (σ k)) (2 * A) := by
    intro A hA x hx
    exact bcx.yGB
      L (fun k => C (σ k)) (F.metric 0) (fun k => (K (σ k)).flow.metric 0) q
      (fun k => p (σ k)) e hbase hsmooth hbound hx
  have kq : ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Icc τ 0, ∀ x ∈ (F.metric 0).ball q A,
        (F.connection t).iQ x ≤ B := by
    intro A hA
    obtain ⟨B, hB, aWT⟩ := yGC
      C K p L F q σ e hsource hball djy A hA
    exact ⟨B, hB, fun t ht x hx => aWT t ht.2 x hx⟩
  exact bY.yGD L F q hτ aZq kq
end cck
namespace ami
local instance afov (C : d5.{0} 3) :
    Qj C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {κ : ℝ} (S : ami κ)
  (G : al3 (fun k => (S.term k).carrier)
    (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
theorem yGE
    (F : bY 3 G.f9.carrier (Iic 0))
    (hF : ∀ t : ℝ, t < 0 → F.metric t = G.m4.metric (t + 1))
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0)) :
    G.f9.aio (F.metric 0) := by
  have aZq : G.f9.aio (F.metric (-1)) := by
    rw [hF (-1) (by norm_num), show (-1 : ℝ) + 1 = 0 by ring]
    exact hcomplete
  apply cck.yGA
    (fun k => (S.term k).carrier) (fun k => (S.term k).flow) (fun k => (S.term k).base)
    G.f9 F G.base (by norm_num : (-1 : ℝ) ≤ 0) aZq
    G.subsequence G.embedding (Eventually.of_forall G.ay7)
  · intro A hA
    exact (S.p52 G hA).mono
      (fun k hk x hx => (hk x hx).of_le (by simp))
  · intro A hA
    exact S.yGr G F hF P adh
      hcomplete hA (show (0 : ℝ) ≤ 0 from le_refl 0)
  · exact adh
  · exact S.yGv G F hF P adh hcomplete
theorem yGF
    (F : bY 3 G.f9.carrier (Iic 0))
    (hF : ∀ t : ℝ, t < 0 → F.metric t = G.m4.metric (t + 1))
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0)) :
    ∀ t : ℝ, t ≤ 0 → G.f9.aio (F.metric t) := by
  intro t ht
  rcases lt_or_eq_of_le ht with ht | rfl
  · rw [hF t ht]
    exact S.iCG G P adh hcomplete (t + 1) (by linarith)
  · exact S.yGE G F hF P adh hcomplete
end ami
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afoz (C : d5.{0} 3) :
    Qj C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {κ : ℝ} (S : ami κ)
  (G : al3 (fun k => (S.term k).carrier)
    (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
private theorem yGL
    {g h : RiemannianMetric 3 G.f9.carrier}
    (D : aO g) (E : aO h)
    (heq : g = h) (x : G.f9.carrier) :
    D.iQ x = E.iQ x := by
  subst h
  exact D.dyg E x
theorem yGK
    (P : auG)
    (hcomplete : ∀ t : ℝ, t < 1 → G.f9.aio (G.m4.metric t))
    (F : bY 3 G.f9.carrier (Iic 0))
    (d7 : ∀ t : ℝ, t < 0 → F.metric t = G.m4.metric (t + 1)) :
    aBl F κ := by
  have hnorm (t : ℝ) (ht : t < 0) (x : G.f9.carrier) :
      (F.connection t).iQ x =
        (G.m4.connection (t + 1)).iQ x :=
    yGL S G (F.connection t) (G.m4.connection (t + 1))
      (d7 t ht) x
  have hinterior (t : ℝ) (ht : t < 0) (p : G.f9.carrier)
      (r : ℝ) (hr : 0 < r)
      (kq : ∀ s ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (F.metric t).ball p r,
        |(F.connection s).iQ x| ≤ r⁻¹ ^ 2) :
      ENNReal.ofReal (κ * r ^ 3) ≤
        (F.metric t).e6 ((F.metric t).ball p r) := by
    have h := S.j0h G hcomplete
      (t := t + 1) (by linarith) p hr (by
        intro s hs x hx
        have hs0 : s - 1 < 0 := by linarith [hs.2]
        have hsI : s - 1 ∈ Ioc (t - r ^ 2) t :=
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hb : x ∈ (F.metric t).ball p r := by rwa [d7 t ht]
        have hn := hnorm (s - 1) hs0 x
        rw [sub_add_cancel] at hn
        rw [← hn]
        exact kq (s - 1) hsI x hb)
    rw [← d7 t ht, auP] at h
    exact h
  have yZ := S.mdV G P F d7
  intro r₀ _ t ht p r hr _ kq
  rw [auP]
  rcases lt_or_eq_of_le ht with ht | rfl
  · exact hinterior t ht p r hr kq
  · exact F.yGM κ
      (fun s hs x v => ((F.connection s).aH9
        (P.acO 3 G.f9.carrier (F.metric s) (F.connection s))
        x (yZ s hs x) v).1) hinterior p hr
      (by simpa only [zero_sub] using kq)
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
namespace bY
theorem yGw
    (P : auG)
    {M : Type} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (F : bY 3 M (Iic 0))
    (hmono : ∀ s t : ℝ, s ≤ t → t < 0 → ∀ x : M,
      (F.connection s).aF x ≤ (F.connection t).aF x) :
    ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ x : M,
      (F.connection s).aF x ≤ (F.connection t).aF x := by
  intro s t hst ht x
  rcases lt_or_eq_of_le ht with ht | rfl
  · exact hmono s t hst ht x
  rcases lt_or_eq_of_le hst with hs | rfl
  · have hreg : Qi (fun u => (F.connection u).aF x) (Iic 0) :=
      (P.azp M (Iic 0) F).continuousOn.comp (f := fun u : ℝ => (u, x))
        (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu, mem_univ x⟩)
    have hlim : Tendsto (fun u => (F.connection u).aF x) (𝓝[<] 0)
        (𝓝 ((F.connection 0).aF x)) :=
      (hreg 0 (by change (0 : ℝ) ≤ 0; exact le_refl 0)).mono Iio_subset_Iic_self
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hs).filter_mono nhdsWithin_le_nhds] with u hu hsu
    exact hmono s u hsu.le hu x
  · exact le_rfl
theorem yGx
    (P : auG)
    {M : Type} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (F : bY 3 M (Iic 0))
    (yZ : ∀ t : ℝ, t ≤ 0 → ∀ x : M,
      (F.connection t).aaO x)
    (hmono : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ x : M,
      (F.connection s).aF x ≤ (F.connection t).aF x)
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) (x : M) :
    |(F.connection s).iQ x| ≤ (F.connection t).aF x := by
  rw [abs_of_nonneg (show 0 ≤ (F.connection s).iQ x from Real.sqrt_nonneg _)]
  exact ((F.connection s).cq0
    (P.acO 3 M (F.metric s) (F.connection s)) x
    (yZ s (hst.trans ht) x)).trans (hmono s t hst ht x)
end bY
namespace ami
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afot (C : d5.{0} 3) :
    Qj C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {kappa : ℝ} (S : ami kappa)
  (G : al3 (fun k => (S.term k).carrier)
    (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
private theorem p53
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g h : RiemannianMetric 3 M} (D : aO g) (E : aO h)
    (heq : g = h) (x : M) : D.aF x = E.aF x := by
  subst h
  exact D.aMm E x
theorem p54
    (P : auG)
    (F : bY 3 G.f9.carrier (Iic 0))
    (d7 : ∀ t : ℝ, t < 0 → F.metric t = G.m4.metric (t + 1)) :
    ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ x : G.f9.carrier,
      (F.connection s).aF x ≤ (F.connection t).aF x := by
  apply F.yGw P
  intro s t hst ht x
  rw [p53
    (F.connection s) (G.m4.connection (s + 1)) (d7 s (hst.trans_lt ht)) x,
    p53
      (F.connection t) (G.m4.connection (t + 1)) (d7 t ht) x]
  exact S.yGy G P (by linarith) (by linarith) x
theorem yGz
    (P : auG)
    (F : bY 3 G.f9.carrier (Iic 0))
    (d7 : ∀ t : ℝ, t < 0 → F.metric t = G.m4.metric (t + 1))
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) (x : G.f9.carrier) :
    |(F.connection s).iQ x| ≤ (F.connection t).aF x :=
  F.yGx P
    (S.mdV G P F d7)
    (S.p54 G P F d7) hst ht x
end ami
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.b2k
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
variable {d : ℕ} (H : b2k.{u} d)
  {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qm M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
theorem yye (K : oz 3 M)
    (aLq : ¬ aWx K) (p : M) (r : ℝ) (hr : 0 < r)
    (kq : ∀ s ∈ Icc (0 - r ^ 2) 0, ∀ x ∈ (K.flow.metric 0).ball p r,
      |(K.flow.connection s).iQ x| ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal ((iB2 H.cnb_generalized).ewx * r ^ 3) ≤
      m7 (K.flow.metric 0) ((K.flow.metric 0).ball p r) := by
  classical
  let τ : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hτ : ∀ k, 0 < τ k := fun k ↦ by dsimp [τ]; positivity
  have evM : Tendsto τ atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  obtain ⟨B⟩ := H.imr.setup M K p τ hτ evM
  let S := B.sequence
  have aZq : S.reference = p := B.gEk
  obtain ⟨L, yyf, iv6⟩ := H.yyg K aLq S
  let G := L.convergence
  have z9 := G.yyh
    (fun t _ ↦ H.acO 3 M _ _) yyf
  have hscalar := G.yyi (fun x ↦ by rw [iv6]; norm_num)
  have aao := S.yyj G.ahP r
  obtain ⟨k, fTB, b2h, yyk⟩ := (z9.and (hscalar.and aao)).exists
  let i := G.subsequence k
  let R := S.rescaling i
  obtain ⟨W⟩ := H.ev3 3 M bDx K.flow
    (S.scale i)⁻¹ (inv_pos.mpr R.ai5) 0
  let A := R.aY7 W
  let ρ := Real.sqrt (S.scale i)⁻¹ * r
  have hρ : 0 < ρ := mul_pos (Real.sqrt_pos.mpr (inv_pos.mpr (S.iO i))) hr
  have yyl : ρ ^ 2 ≤ 2 := yyk
  have mb1 : ∀ s ∈ Icc (0 - ρ ^ 2) 0, ∀ x ∈ (A.flow.metric 0).ball p ρ,
      (A.flow.connection s).iQ x ≤ ρ⁻¹ ^ 2 := by
    intro s hs x hx
    apply (le_abs_self _).trans
    exact R.yym W p r
      (by simpa only [zero_sub] using kq) s (by simpa only [zero_sub] using hs) x hx
  let U := (A.flow.metric (-1)).ball (S.base i) (1 / 2)
  have hU : IsOpen U := (jZB (A.flow.metric (-1)) (S.base i) (1 / 2)).isOpen
  have yyn : ENNReal.ofReal eyz ≤
      m7 (A.flow.metric (-2)) U := by
    change ENNReal.ofReal eyz ≤
      m7 ((R.aY7 W).flow.metric (-2))
        (((R.aY7 W).flow.metric (-1)).ball (S.base i) (1 / 2))
    rw [auP,
      R.mb2 W (-2) (by norm_num),
      R.mb2 W (-1) (by norm_num)]
    exact fTB (-2) (by norm_num)
  have aqD : aat A.flow 0 p (S.base i) 1 ≤ 3 := by
    have h := S.yyo i W
    rw [aZq] at h
    exact h.trans (by norm_num)
  have mb3 : ∀ x ∈ (A.flow.metric (-1)).ball (S.base i) 1,
      (A.flow.connection (-1)).aF x ≤ 2 := by
    intro x hx
    change x ∈ ((R.aY7 W).flow.metric (-1)).ball (S.base i) 1 at hx
    rw [R.mb2 W (-1) (by norm_num)] at hx
    change ((R.aY7 W).flow.connection (-1)).aF x ≤ 2
    rw [R.yyp W (-1) (by norm_num)]
    exact (b2h x hx).le
  have uj : ∀ q ∈ U, aat A.flow 0 p q 2 ≤ dFT :=
    H.yyq A p (S.base i) aqD mb3
  have hbound := H.yyr A p ρ hρ yyl mb1
    U hU yyn uj
  exact (R.yys W p r
    (iB2 H.cnb_generalized).ewx).mp hbound
theorem gF1 (K : oz 3 M)
    (aLq : ¬ aWx K) :
    aBl K.flow
      (iB2 H.cnb_generalized).ewx := by
  apply yyt
  intro t ht p r hr kq
  obtain ⟨W⟩ := H.ev3 3 M bDx K.flow 1 zero_lt_one t
  let A := K.c3s t ht W
  have yyu : ¬ aWx A := fun aeV ↦
    aLq (bfX.yyv
      H K t ht W aeV)
  have mb1 : ∀ s ∈ Icc (0 - r ^ 2) 0, ∀ x ∈ (A.flow.metric 0).ball p r,
      |(A.flow.connection s).iQ x| ≤ r⁻¹ ^ 2 := by
    intro s hs x hx
    change x ∈ ((K.c3s t ht W).flow.metric 0).ball p r at hx
    rw [K.mb4 t ht W, zero_add] at hx
    change |((K.c3s t ht W).flow.connection s).iQ x| ≤ _
    rw [K.yyw]
    exact kq (s + t) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx
  have hbound := H.yye A yyu p r hr mb1
  simpa only [A, K.mb4, zero_add] using hbound
end PoincareMT.b2k
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.M30
theorem p74
    (S : aew.{u})
    (ajQ : ∀ k, da2 (S.flow k))
    (phi : ℕ → ℕ) (jw : StrictMono phi) {W T B ecc : ℝ}
    (hT : 0 < T) (hB : 0 ≤ B)
    (E : ∀ k, aJN S (phi k) W T B ecc)
    {Y : Type v} [Qb Y]
    [Qd (Qa ℝ (Fin 3)) Y] [Qe (𝓡 3) ∞ Y]
    (f : ∀ k, Y → ((S.flow (phi k)).slice (S.base (phi k)).1).carrier)
    (hf : ∀ᶠ k in atTop, Qo (𝓡 3) (𝓡 3) ∞ (f k))
    (himage : ∀ k x, f k x ∈ S.aj2 (phi k) W)
    (G : ℕ → bY 3 Y (Icc (-T) 0))
    (hG : ∀ k s (hs : s ∈ Icc (-T) 0) (x : Y) (v w : Ql (𝓡 3) x),
      ((G k).metric s).inner x v w = (E k).embedding.abL s hs (f k x)
        (mfderiv (𝓡 3) (𝓡 3) (f k) x v) (mfderiv (𝓡 3) (𝓡 3) (f k) x w))
    (eta : ℝ) (jh : 0 < eta) :
    ∀ᶠ k in atTop, ∀ s ∈ Icc (-T) 0, ∀ x : Y,
      ((G k).connection s).agn x ≤ eta := by
  let J : mO := {
    domain := Icc (-T) 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨-T, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩,
      by linarith⟩ }
  filter_upwards [hf, jw.tendsto_atTop.eventually
    (p73 S ajQ (9 * B) (by positivity) eta jh)]
      with k hfk hk s hs x
  let U : TopologicalSpace.Opens ((S.flow (phi k)).slice (S.base (phi k)).1).carrier :=
    ⟨S.aj2 (phi k) W, dVH S (phi k) W⟩
  have yA := Cylinder.j0N (J := J) (U := U)
    (E k).embedding (f k) hfk (himage k) (G k) (hG k) s hs x
  rw [yA.2.2]
  apply (div_le_iff₀ (S.aez (phi k))).mpr
  let p := (E k).embedding.aaF s hs (f k x)
  apply hk p.1 (((S.flow (phi k)).aXf p.1).mp ⟨p.2⟩) p.2
  have hnorm : (S.flow (phi k)).aPX p ≤ B * S.scale (phi k) :=
    (le_abs_self _).trans ((E k).apC s hs (f k x) (himage k x))
  have hscalar := ((S.flow (phi k)).connection p.1).bkD
    p.2
  norm_num only [Nat.cast_ofNat, Nat.reducePow] at hscalar
  calc
    (S.flow (phi k)).scalar p ≤ 9 * (S.flow (phi k)).aPX p :=
      (le_abs_self _).trans hscalar
    _ ≤ 9 * (B * S.scale (phi k)) := mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = (9 * B) * S.scale (phi k) := by ring
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
noncomputable def cvB
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (k : ℕ)
    (q : G.limit.carrier.carrier) (p : ℝ × Qa ℝ (Fin 3)) :
    aaI.aaT 3 := by
  classical
  exact if ht : p.1 ∈ Icc (-G.exhaustion.time k) 0 then
    (b69 S (G.subsequence k) p.1).c7
      (bX8 G k p.1 ht ∘ (extChartAt (𝓡 3) q).symm) p.2
  else 0
theorem j03
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (q : G.limit.carrier.carrier)
    (r : ℕ) {K : Set (ℝ × Qa ℝ (Fin 3))}
    (hK : Qh K) (hKc : K ⊆ aXr G.limit q) :
    TendstoUniformlyOn
      (fun k p => iteratedFDeriv ℝ r
        (fun y => cvB G k q (p.1, y)) p.2)
      (fun p => iteratedFDeriv ℝ r
        ((G.limit.flow.metric p.1).c7
          (extChartAt (𝓡 3) q).symm) p.2) atTop K := by
  let E := Qa ℝ (Fin 3)
  let : Qn (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qn (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let c := extChartAt (𝓡 3) q
  let f := fun k t x => cvB G k q (t, x)
  let g := fun t => (G.limit.flow.metric t).c7 c.symm
  have hc : Qi c.symm c.target := (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn
  have hmap : Qi (fun p : ℝ × E => c.symm p.2) K :=
    hc.comp continuousOn_snd (fun p hp => (hKc hp).2)
  obtain ⟨j, hj⟩ := edY G (hK.image_of_continuousOn hmap)
  have hvalid : ∀ᶠ k in atTop, ∀ p ∈ K,
      p.1 ∈ Icc (-G.exhaustion.time k) 0 ∧ c.symm p.2 ∈ G.exhaustion.space k := by
    have htime := G.exhaustion.bJr (Prod.fst '' K)
      (hK.image continuous_fst) (by rintro _ ⟨p, hp, rfl⟩; exact (hKc hp).1)
    filter_upwards [htime, eventually_ge_atTop j] with k hk hjk p hp
    exact ⟨hk (mem_image_of_mem _ hp),
      G.exhaustion.avu hjk (hj (mem_image_of_mem _ hp))⟩
  have lC (x : E) (hx : x ∈ c.target) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm x :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hx)
  have hf : ∀ᶠ k in atTop, ∀ p ∈ K, Qp ℝ ∞ (f k p.1) p.2 := by
    filter_upwards [hvalid] with k hk p hp
    have ht := (hk p hp).1
    have he := (dGb G k p.1 ht
      (hk p hp).2).comp p.2 (lC p.2 (hKc hp).2)
    have H := RiemannianMetric.aii
      (b69 S (G.subsequence k) p.1) he
    simpa only [f, cvB, dif_pos ht] using H
  have hg : ∀ p ∈ K, Qp ℝ ∞ (g p.1) p.2 := fun p hp =>
    (G.limit.flow.metric p.1).aii (lC p.2 (hKc hp).2)
  apply yNr
    (EuclideanSpace.basisFun (Fin 3) ℝ) r hf hg
  intro a b
  apply (yRz G q r a b hK hKc).congr
  filter_upwards [hvalid] with k hk p hp
  let V := c.target ∩ c.symm ⁻¹' G.exhaustion.space k
  have hV : IsOpen V := hc.isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 3) q) (G.exhaustion.ak0 k)
  have hpV : p.2 ∈ V := ⟨(hKc hp).2, (hk p hp).2⟩
  have ht := (hk p hp).1
  have heq : (fun y => azQ (G.embedding k) q a b (p.1, y)) =ᶠ[𝓝 p.2]
      (fun y => f k p.1 y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) := by
    filter_upwards [hV.mem_nhds hpV] with y hy
    simpa only [f, cvB, dif_pos ht] using
      (p9S G k p.1 ht q hy.1 hy.2 a b).symm
  exact (heq.iteratedFDeriv ℝ r).self_of_nhds
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
  d5.abd
set_option synthInstance.maxHeartbeats 400000 in
theorem p7C
    (axL : bvE.{0})
    (bPi : deh.{0, 0})
    (bJI : cTX.{0})
    {T bcO tau B : ℝ} (kB : 0 < tau) (b5j : tau < T)
    (hT1 : T ≤ 1) (hTT : T < bcO)
    {S : auw 3 (-T / 2) (T / 2)}
    (G : adL S)
    (hcomplete : G.f9.aio (G.m4.w9 0))
    (a63 : ∀ k, bY 3 (S.carrier k).carrier (Icc (-bcO) 0))
    (d7 : ∀ k t, (a63 k).metric t =
      (S.flow k).flow.metric (t + T / 2))
    (kq : ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (-bcO) 0,
      ∀ x : (S.carrier k).carrier,
        ((a63 k).connection t).iQ x ≤ B)
    (hcompact : ∀ R : ℝ, 0 < R → ∀ᶠ k : ℕ in atTop,
      IsCompact (closure (((a63 k).metric 0).ball (S.flow k).base R))) :
    let f := fun (q : G.f9.carrier) (k : ℕ)
        (z : ℝ × EuclideanSpace ℝ (Fin 3)) =>
      ((a63 (G.subsequence k)).metric z.1).c7
        ((fun y => ((G.embedding k).toFun (0, y)).2) ∘
          (extChartAt (𝓡 3) q).symm) z.2
    ∃ F : bY 3 G.f9.carrier (Icc (-tau) 0),
      (∀ t ∈ Ico (-tau) 0,
        F.metric t = G.m4.flow.metric (t + T / 2)) ∧
      ∀ (q : G.f9.carrier) (m : ℕ)
        (K : Set (ℝ × EuclideanSpace ℝ (Fin 3))),
        IsCompact K → K ⊆ Icc (-tau) 0 ×ˢ (extChartAt (𝓡 3) q).target →
        TendstoUniformlyOn
          (fun k => iteratedFDerivWithin ℝ m (f q k)
            (Icc (-tau) 0 ×ˢ (extChartAt (𝓡 3) q).target))
          (iteratedFDerivWithin ℝ m
            (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
              (F.metric z.1).c7 (extChartAt (𝓡 3) q).symm z.2)
            (Icc (-tau) 0 ×ˢ (extChartAt (𝓡 3) q).target)) atTop K := by
  intro f
  have hT : 0 < T := kB.trans b5j
  have cQ : Icc (-T) (0 : ℝ) ⊆ Icc (-bcO) 0 := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hne : (Icc (-T) (0 : ℝ)).Nontrivial :=
    ⟨-T, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩, by linarith⟩
  let axR (k : ℕ) : bY 3 (S.carrier k).carrier (Icc (-T) 0) :=
    Poincare.Geometry.bY.ad8.asr (a63 k) cQ ordConnected_Icc hne
  have hm : ∀ k t, (axR k).metric t = (S.flow k).flow.metric (t + T / 2) := d7
  have href (k : ℕ) : (a63 k).metric (-T / 2) = (S.flow k).w9 0 := by
    change (a63 k).metric (-T / 2) = (S.flow k).flow.metric 0
    rw [d7]
    congr 1
    ring
  apply yLq bJI kB b5j G axR hm
  apply yLr bPi kB b5j hT1 G axR hm
  intro q K hK hKc j
  have himage := hK.image_of_continuousOn
    ((contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc)
  obtain ⟨D, hD, hbound⟩ := yLs
    axL hT hTT G hcomplete a63 href kq hcompact himage j
  refine ⟨D, hD.le, ?_⟩
  filter_upwards [hbound] with k hk t ht x hx
  exact hk t ht ((extChartAt (𝓡 3) q).symm x) (mem_image_of_mem _ hx)
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
noncomputable def deo (S : aew.{u}) (k : ℕ) :
    d5.{u} 3 :=
  dF6 ((S.flow k).slice (S.base k).1) (S.base k).2
def bDz (S : aew.{u}) (k : ℕ) :
    (deo S k).carrier :=
  ⟨(S.base k).2, mem_connectedComponent⟩
noncomputable def ba7 (S : aew.{u}) (k : ℕ) :
    (deo S k).metric :=
  dF7 ((S.flow k).slice (S.base k).1) (S.base k).2
    (M13.ado ((S.flow k).metric (S.base k).1)
      (S.scale k) (S.aez k))
theorem mg4 (S : aew.{u})
    (k : ℕ) (A : ℝ) :
    Subtype.val '' (ba7 S k).ball (bDz S k) A =
      S.aj2 k A := by
  exact (yMo ((S.flow k).slice (S.base k).1) (S.base k).2
    _ (bDz S k) A).trans (c3A S k A)
theorem ySJ
    {S : aew.{u}} {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (A : ℝ) (hA : 0 < A) :
    ∀ᶠ k in atTop,
      Qh (closure ((ba7 S k).ball (bDz S k) A)) := by
  filter_upwards [H.bXL A hA] with k hk
  apply yMq
  simpa only [bDz, c3A] using hk
theorem qaf
    (hC : kD.{u}) {S : aew.{u}}
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (hbound : bDu S) (A : ℝ) (hA : 0 < A) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop,
      ∀ x ∈ (ba7 S k).ball (bDz S k) A,
        (ba7 S k).abj.aah m x ≤ D := by
  obtain ⟨D, hD, htail⟩ := ySK hC H hbound A hA m
  refine ⟨D, hD, htail.mono fun k hk x hx => ?_⟩
  have hx' : x.val ∈ S.aj2 k A := by
    rw [← mg4 S k A]
    exact mem_image_of_mem Subtype.val hx
  let g : RiemannianMetric 3 ((S.flow k).slice (S.base k).1).carrier :=
    M13.ado ((S.flow k).metric (S.base k).1)
      (S.scale k) (S.aez k)
  exact (yMr ((S.flow k).slice (S.base k).1)
    (S.base k).2 g g.abj m x).trans_le (hk x.val hx')
theorem ySL
    (hC : kD.{u}) {S : aew.{u}}
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (hbound : bDu S) :
    ∃ rho v : ℝ, 0 < rho ∧ 0 < v ∧ ∀ᶠ k in atTop,
      ENNReal.ofReal v ≤ (ba7 S k).e6
        ((ba7 S k).ball (bDz S k) rho) := by
  obtain ⟨rho, v, jD, hv, htail⟩ :=
    ySM hC H hbound
  refine ⟨rho, v, jD, hv, htail.mono fun k hk => ?_⟩
  rw [auP] at hk
  exact hk.trans_eq (yMp ((S.flow k).slice (S.base k).1)
    (S.base k).2 (M13.ado ((S.flow k).metric (S.base k).1)
      (S.scale k) (S.aez k)) (bDz S k) rho).symm
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qm M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  {K : oz 3 M}
theorem aUH.wc7 {tau : ℝ}
    (R : aUH K tau) (hcompact : Qh (univ : Set M))
    {t : ℝ} (ht : t < 0) :
    au4 (R.flow.metric t) univ =
      Real.sqrt (1 / tau) * au4 (K.flow.metric (tau * t)) univ := by
  unfold au4
  simp_rw [R.lET t ht, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact ((OrderIso.mulLeft₀ (Real.sqrt (1 / tau))
    (Real.sqrt_pos.mpr (one_div_pos.mpr R.ai5))).map_ciSup
      (pdO (K.flow.metric (tau * t)) hcompact)).symm
theorem aUH.wc8 {tau : ℝ}
    (R : aUH K tau) (hcompact : Qh (univ : Set M))
    {t : ℝ} (ht : t < 0) (p : M) :
    au4 (R.flow.metric t) univ *
        Real.sqrt ((R.flow.connection t).aF p) =
      au4 (K.flow.metric (tau * t)) univ *
        Real.sqrt ((K.flow.connection (tau * t)).aF p) := by
  rw [R.wc7 hcompact ht, R.dDt t ht,
    Real.sqrt_mul R.ai5.le, one_div, Real.sqrt_inv]
  have hne : Real.sqrt tau ≠ 0 := (Real.sqrt_pos.mpr R.ai5).ne'
  field_simp
namespace ahf
variable {S : afq K} (G : ahf S)
theorem wc9
    (hcompact : Qh (univ : Set M))
    (amp : ¬ Qh (univ : Set G.limit.carrier.carrier))
    {t : ℝ} (ht : t < 0) (p : G.limit.carrier.carrier)
    (hp : 0 < (G.limit.flow.connection t).aF p) :
    Tendsto (fun k ↦
      au4 (K.flow.metric (S.scale (G.subsequence k) * t)) univ *
        Real.sqrt ((K.flow.connection (S.scale (G.subsequence k) * t)).aF
          ((G.embedding k).toFun (t, p)).2)) atTop atTop := by
  have h := Tendsto.atTop_mul_pos (Real.sqrt_pos.mpr hp)
    (G.wda hcompact amp ht)
    (G.cRr t ht p).sqrt
  simpa only [(S.rescaling _).wc8 hcompact ht] using h
end ahf
theorem wdb
    (P : aJL.{u})
    (hcompact : Qh (univ : Set M))
    (aLq : ¬ aWx K)
    (S : afq K) (L : awI S)
    (C : ℝ) :
    ∀ᶠ k in atTop, ∃ p : M,
      C < au4 (K.flow.metric (-S.scale (L.convergence.subsequence k))) univ *
        Real.sqrt ((K.flow.connection (-S.scale (L.convergence.subsequence k))).aF p) := by
  obtain ⟨p, hp⟩ := L.fS6 (-1) (by norm_num)
  have hR : 0 < (L.convergence.limit.flow.connection (-1)).aF p :=
    (lt_of_le_of_ne (Real.sqrt_nonneg _) hp.symm).trans_le
      ((L.convergence.limit.flow.connection (-1)).cq0
        (L.convergence.limit.flow.connection (-1)).bRZ p
        (L.convergence.limit.au2 (-1) (by norm_num) p))
  have hd := L.convergence.wc9 hcompact
    (wdc P K aLq S L)
    (by norm_num : (-1 : ℝ) < 0) p hR
  filter_upwards [hd.eventually (eventually_gt_atTop C)] with k hk
  refine ⟨((L.convergence.embedding k).toFun (-1, p)).2, ?_⟩
  exact lt_of_lt_of_eq hk (congrArg (fun t ↦
    au4 (K.flow.metric t) univ *
      Real.sqrt ((K.flow.connection t).aF
        ((L.convergence.embedding k).toFun (-1, p)).2)) (mul_neg_one _))
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.bmS
theorem wfB
    {ε : ℝ} (hε : 0 < ε) {B₀ : abl}
    (lZ : acF ε 0 B₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ B₁ : abl,
      akJ ε B₁ →
      (∀ z : e8, z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ →
        ∀ j, j ≤ ⌊ε⁻¹⌋₊ → ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh B₁
                (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
              vh B₀
                (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)‖ ≤ η) →
      acF ε 0 B₁ := by
  obtain ⟨hs₀, bound, hbound, abE⟩ := lZ
  let b := max bound 0
  have hb : 0 ≤ b := le_max_right _ _
  have hbε : b < ε ^ 2 := max_lt hbound (sq_pos_of_pos hε)
  obtain ⟨C, hC, hCb⟩ := gCU
    (J := Icc (-ε⁻¹) ε⁻¹) isCompact_Icc ⌊ε⁻¹⌋₊
  let θ := (ε ^ 2 - b) / (2 * (b + 1))
  have hθ : 0 < θ := div_pos (sub_pos.mpr hbε) (by positivity)
  have eqA : θ * (2 * (b + 1)) = ε ^ 2 - b :=
    div_mul_cancel₀ _ (by positivity)
  have hθb : θ * b ≤ (ε ^ 2 - b) / 2 := by nlinarith
  have wfr := mul_le_mul_of_nonneg_left hθb hθ.le
  let η := Real.sqrt (θ * (ε ^ 2 - b) / (4 * ((1 + θ) * C + 1)))
  have hη : 0 < η := Real.sqrt_pos.2 (div_pos (mul_pos hθ (sub_pos.mpr hbε)) (by positivity))
  have boi : η ^ 2 = θ * (ε ^ 2 - b) / (4 * ((1 + θ) * C + 1)) :=
    Real.sq_sqrt (by positivity)
  have b8W : (4 * ((1 + θ) * C + 1)) * η ^ 2 = θ * (ε ^ 2 - b) := by
    rw [boi, mul_div_cancel₀ _ (by positivity)]
  refine ⟨η, hη, ?_⟩
  intro B₁ hs₁ nQ
  refine ⟨hs₁, (3 * ε ^ 2 + b) / 4, by linarith, ?_⟩
  intro z hz
  have zL : ah1 0 (cJc 0 B₁ B₀)
      ⌊ε⁻¹⌋₊ z ≤ C * η ^ 2 := by
    apply hCb 0 (by constructor <;> norm_num) _ z ⟨hz.1.le, hz.2.le⟩ η hη.le
    · intro a c
      simp only [dDm]
      have hp : (0, z.2) ∈ (chartAt (Qa ℝ (Fin 2)) z.1).target ×ˢ
          Ioo (-ε⁻¹) ε⁻¹ := by
        rw [bfL]
        exact ⟨mem_univ _, hz⟩
      have hn := ((chartAt (Qa ℝ (Fin 2)) z.1).open_target.prod
        isOpen_Ioo).mem_nhds hp
      exact ((hs₁ z.1 a c).contDiffAt hn).sub ((hs₀ z.1 a c).contDiffAt hn)
    · simpa only [dDm] using nQ z hz
  have hlim : ah1 0 B₀ ⌊ε⁻¹⌋₊ z ≤ b :=
    (abE z hz).trans (le_max_left _ _)
  have aqO := fjZ (by norm_num : (0 : ℝ) < 1)
    B₁ B₀ hs₁ hs₀ ⌊ε⁻¹⌋₊ z hz hθ
  have hsum := aqO.trans (add_le_add
    (mul_le_mul_of_nonneg_left hlim (by positivity))
    (mul_le_mul_of_nonneg_left zL (by positivity)))
  apply (mul_le_mul_iff_right₀ hθ).mp
  have jKt : 0 ≤ η ^ 2 := sq_nonneg _
  nlinarith
open adY
private theorem peH
    {ε : ℝ} {B : abl} (hB : akJ ε B)
    (z : e8) (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹) :
    Qp ℝ ∞ (aVP B z.1 z.2) 0 := by
  apply fTd
  intro a b
  have hp : (0, z.2) ∈ (chartAt (Qa ℝ (Fin 2)) z.1).target ×ˢ
      Ioo (-ε⁻¹) ε⁻¹ := by
    rw [bfL]
    exact ⟨mem_univ _, hz⟩
  have hn := ((chartAt (Qa ℝ (Fin 2)) z.1).open_target.prod
    isOpen_Ioo).mem_nhds hp
  exact ((hB z.1 a b).contDiffAt hn).sub (a22 0 z.1 a b).contDiffAt
theorem peG
    {ε : ℝ} {B₀ B₁ : abl}
    (hB₀ : akJ ε B₀) (hB₁ : akJ ε B₁)
    (z : e8) (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹) (j : ℕ) (a b : Fin 3) :
    ‖iteratedFDeriv ℝ j (fun y =>
        vh B₁ (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
          vh B₀ (chartAt (Qa ℝ (Fin 2)) z.1) y a b)
      (0, z.2)‖ ≤
      ‖iteratedFDeriv ℝ j (fun p => aVP B₁ z.1 z.2 p -
        aVP B₀ z.1 z.2 p) 0‖ *
          ‖aqK.symm.toContinuousLinearMap‖ ^ j := by
  let F := fun p => aVP B₁ z.1 z.2 p - aVP B₀ z.1 z.2 p
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let f := fun y =>
    vh B₁ (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
      vh B₀ (chartAt (Qa ℝ (Fin 2)) z.1) y a b
  let coeff := fun p => F p (basis a) (basis b)
  have hF : Qp ℝ ∞ F 0 :=
    (peH hB₁ z hz).sub
      (peH hB₀ z hz)
  have hnorm : ‖iteratedFDeriv ℝ j coeff 0‖ ≤ ‖iteratedFDeriv ℝ j F 0‖ := by
    have h₁ := norm_iteratedFDeriv_clm_apply_const hF
      (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top) (c := basis a)
    have h₂ := norm_iteratedFDeriv_clm_apply_const
      (hF.clm_apply (contDiffAt_const (c := basis a)))
      (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top) (c := basis b)
    simp only [basis.norm_eq_one, one_mul] at h₁ h₂
    exact h₂.trans h₁
  have heq : (fun y => f (y + (0, z.2))) = coeff ∘ aqK.symm := by
    funext y
    simp only [coeff, F, basis, Function.comp_apply, sub_apply,
      aVP, bMn,
      ContinuousLinearEquiv.apply_symm_apply]
    dsimp only [f]
    ring
  have hj : iteratedFDeriv ℝ j f (0, z.2) =
      (iteratedFDeriv ℝ j coeff 0).compContinuousLinearMap
        (fun _ => aqK.symm.toContinuousLinearMap) := by
    calc
      _ = iteratedFDeriv ℝ j (fun y => f (y + (0, z.2))) 0 := by
        rw [iteratedFDeriv_comp_add_right, zero_add]
      _ = _ := by
        rw [heq]
        simpa only [preimage_univ, iteratedFDerivWithin_univ, map_zero] using
          aqK.symm.iteratedFDerivWithin_comp_right coeff
            uniqueDiffOn_univ (x := 0) (mem_univ _) j
  change ‖iteratedFDeriv ℝ j f (0, z.2)‖ ≤ _
  rw [hj]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    mul_le_mul_of_nonneg_right hnorm (pow_nonneg (norm_nonneg _) j)
theorem wfC
    {ε : ℝ} (hε : 0 < ε) {B₀ : abl}
    (lZ : acF ε 0 B₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ B₁ : abl,
      akJ ε B₁ →
      (∀ z : e8, z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ →
        ∀ j, j ≤ ⌊ε⁻¹⌋₊ →
          ‖iteratedFDeriv ℝ j (fun p => aVP B₁ z.1 z.2 p -
            aVP B₀ z.1 z.2 p) 0‖ ≤ η) →
      acF ε 0 B₁ := by
  obtain ⟨η₀, hη₀, a2B⟩ := wfB hε lZ
  let C := max ‖aqK.symm.toContinuousLinearMap‖ 1
  have hC : 1 ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let η := η₀ / C ^ ⌊ε⁻¹⌋₊
  have hη : 0 < η := div_pos hη₀ (pow_pos hCpos _)
  refine ⟨η, hη, ?_⟩
  intro B₁ hs₁ nQ
  apply a2B B₁ hs₁
  intro z hz j hj a b
  have aoK : ‖aqK.symm.toContinuousLinearMap‖ ^ j ≤
      C ^ ⌊ε⁻¹⌋₊ :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) j).trans
      (pow_le_pow_right₀ hC hj)
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (fun p => aVP B₁ z.1 z.2 p -
          aVP B₀ z.1 z.2 p) 0‖ *
            ‖aqK.symm.toContinuousLinearMap‖ ^ j :=
      peG lZ.1 hs₁ z hz j a b
    _ ≤ η * C ^ ⌊ε⁻¹⌋₊ := mul_le_mul (nQ z hz j hj) aoK
      (pow_nonneg (norm_nonneg _) _) hη.le
    _ = η₀ := div_mul_cancel₀ _ (ne_of_gt (pow_pos hCpos _))
theorem wfp
    {ι : Type*} {l : Filter ι} {ε : ℝ} (hε : 0 < ε)
    {B₀ : abl} {B : ι → abl}
    (lZ : acF ε 0 B₀)
    (hsmooth : ∀ᶠ k in l, akJ ε (B k))
    (nQ : ∀ η : ℝ, 0 < η → ∀ᶠ k in l,
      ∀ z : e8, z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ →
        ∀ j, j ≤ ⌊ε⁻¹⌋₊ →
          ‖iteratedFDeriv ℝ j (fun p => aVP (B k) z.1 z.2 p -
            aVP B₀ z.1 z.2 p) 0‖ ≤ η) :
    ∀ᶠ k in l, acF ε 0 (B k) := by
  obtain ⟨η, hη, a2B⟩ := wfC hε lZ
  filter_upwards [hsmooth, nQ η hη] with k hsk hjk
  exact a2B (B k) hsk hjk
end PoincareMT.bmS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem wfH
    (hconv : aqw G e)
    (nT : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2)
    (q : G.limit.carrier.carrier) {K : Set G.limit.carrier.carrier}
    (hK : Qh K) (aHh : K ⊆ (extChartAt (𝓡 3) q).source)
    {ι : Type*} (f : ι → E → G.limit.carrier.carrier)
    (hf : ∀ i, ∃ U, IsOpen U ∧ (0 : E) ∈ U ∧
      Qg (𝓡 3) (𝓡 3) ∞ (f i) U)
    (hmap : ∀ i, f i 0 ∈ K)
    (m : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hfj : ∀ i j, 1 ≤ j → j ≤ m + 1 →
      ‖iteratedFDeriv ℝ j ((extChartAt (𝓡 3) q) ∘ f i) 0‖ ≤ C)
    {s : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ (i : ι) (j : ℕ), j ≤ m →
      ‖iteratedFDeriv ℝ j (fun y => s k •
        ((S.term (G.subsequence k)).flow.flow.metric 0).aiY
          (fun x => ((e k).toFun (0, f i x)).2) y -
        s₀ • (G.limit.flow.flow.metric 0).aiY (f i) y) 0‖ ≤ η := by
  let c := extChartAt (𝓡 3) q
  let α := fun i => c ∘ f i
  let L := c '' K
  have hL : Qh L := hK.image_of_continuousOn
    ((continuousOn_extChartAt q).mono aHh)
  have hLc : L ⊆ c.target := image_subset_iff.mpr fun x hx => c.map_source (aHh hx)
  have hα (i : ι) : Qp ℝ ∞ (α i) 0 := by
    obtain ⟨U, hU, h0, hfi⟩ := hf i
    exact contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_extChartAt (n := ∞) (x := q)).contMDiffAt
        (by simpa only [extChartAt_source] using
          (isOpen_extChartAt_source (I := 𝓡 3) q).mem_nhds (aHh (hmap i)))).comp 0
          (hfi.contMDiffAt (hU.mem_nhds h0)))
  let B := fun k y => s k •
    ((S.term (G.subsequence k)).flow.flow.metric 0).aiY
      (fun x => ((e k).toFun (0, c.symm x)).2) y -
    s₀ • (G.limit.flow.flow.metric 0).aiY c.symm y
  obtain ⟨hlocal, nQ⟩ := hconv.wfk
    nT (ContinuousLinearEquiv.refl ℝ E) (isOpen_extChartAt_target q)
    (contMDiffOn_extChartAt_symm (n := ∞) q) hs
  have hb := bmS.peI
    (B := B) (f := α) (fun _ : ι => (0 : E)) hL hLc hα
    (fun i => mem_image_of_mem c (hmap i)) hlocal m hC hfj
    (fun j _ => nQ j L hL hLc) hη
  obtain ⟨k₀, hk₀⟩ := G.aoZ hK
  filter_upwards [hb, eventually_ge_atTop k₀] with k hkb hkk i j hj
  obtain ⟨U, hU, h0, hfi⟩ := hf i
  let V := U ∩ (f i) ⁻¹' (c.source ∩ G.exhaustion k)
  have hV : IsOpen V := hfi.continuousOn.isOpen_inter_preimage hU
    ((isOpen_extChartAt_source (I := 𝓡 3) q).inter (G.ae9 k))
  have h0V : (0 : E) ∈ V := ⟨h0, aHh (hmap i),
    G.auQ hkk (hk₀ (hmap i))⟩
  have hαV : Qf ℝ ∞ (α i) V := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_extChartAt (n := ∞) (x := q)).comp
      (hfi.mono inter_subset_left)
      (fun y hx => by
        change f i y ∈ (chartAt E q).source
        simpa only [c, extChartAt_source] using hx.2.1)
  have heq : (fun y => (B k (α i y)).bilinearComp
      (fderiv ℝ (α i) y) (fderiv ℝ (α i) y)) =ᶠ[𝓝 (0 : E)]
      (fun y => s k •
        ((S.term (G.subsequence k)).flow.flow.metric 0).aiY
          (fun x => ((e k).toFun (0, f i x)).2) y -
        s₀ • (G.limit.flow.flow.metric 0).aiY (f i) y) := by
    filter_upwards [hV.mem_nhds h0V] with y hy
    have hct : α i y ∈ c.target := c.map_source hy.2.1
    have hc : c.symm (α i y) = f i y := c.left_inv hy.2.1
    have hcs := (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hct)
    have hes := ((e k).fj0 (t := 0) le_rfl).contMDiffAt
      ((G.ae9 k).mem_nhds hy.2.2)
    let ψ := fun x => ((e k).toFun (0, c.symm x)).2
    have hψ : MDifferentiableAt (𝓡 3) (𝓡 3) ψ (α i y) := by
      rw [← hc] at hes
      exact (hes.comp _ hcs).mdifferentiableAt (by simp)
    have hcomp : ψ ∘ α i =ᶠ[𝓝 y] (fun x => ((e k).toFun (0, f i x)).2) := by
      filter_upwards [hV.mem_nhds hy] with z hz
      dsimp only [ψ, α, Function.comp_apply]
      rw [c.left_inv hz.2.1]
    have lFk : c.symm ∘ α i =ᶠ[𝓝 y] f i := by
      filter_upwards [hV.mem_nhds hy] with z hz
      exact c.left_inv hz.2.1
    have hdiff := (hαV.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
    have hsource := ((S.term (G.subsequence k)).flow.flow.metric 0).d37
      hψ hdiff hcomp
    have abE := (G.limit.flow.flow.metric 0).d37
      (hcs.mdifferentiableAt (by simp)) hdiff lFk
    ext v w
    exact congrArg₂ (fun a b : ℝ => s k * a - s₀ * b)
      (congrArg (fun T : E →L[ℝ] E →L[ℝ] ℝ => T v w) hsource)
      (congrArg (fun T : E →L[ℝ] E →L[ℝ] ℝ => T v w) abE)
  rw [← (heq.iteratedFDeriv ℝ j).self_of_nhds]
  exact hkb i j hj
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aFe
variable {kappa : ℝ} {S : ami kappa}
  (G : aFe S)
  (e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j))
theorem wfm
    (N : d9 (G.limit.flow.flow.metric 0)) :
    acF N.epsilon 0 (fun z v w =>
      (G.limit.flow.flow.connection 0).aF N.center *
        oP (G.limit.flow.flow.metric 0) N.cO z v w) := by
  have h := N.aj0.close
  have hpow : N.scale⁻¹ ^ 2 = (G.limit.flow.flow.connection 0).aF N.center := by
    rw [N.aye, ← N.connection.aMm (G.limit.flow.flow.connection 0),
      neg_div, Real.rpow_neg N.aiy.le, inv_inv, ← Real.rpow_natCast,
      ← Real.rpow_mul N.aiy.le]
    norm_num
  simpa only [hpow] using h
def dcs (N : d9 (G.limit.flow.flow.metric 0))
    {ε : ℝ} (hεpos : 0 < ε) (aHu : ε < 1 / 2) (k : ℕ)
    (hsource : (G.aWz e N ε k).source = univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)
    (hR : 0 < ((S.term (G.subsequence k)).flow.flow.connection 0).aF
      ((e k).toFun (0, N.center)).2)
    (lZ : acF ε 0 (fun z v w =>
      ((S.term (G.subsequence k)).flow.flow.connection 0).aF
        ((e k).toFun (0, N.center)).2 *
      oP ((S.term (G.subsequence k)).flow.flow.metric 0)
        (G.aWz e N ε k) z v w)) :
    d9 ((S.term (G.subsequence k)).flow.flow.metric 0) := by
  let f := G.aWz e N ε k
  have aae := G.peD e N hεpos k hsource
  exact {
    epsilon := ε
    epsilon_pos := hεpos
    aiJ := aHu
    scale := (((S.term (G.subsequence k)).flow.flow.connection 0).aF
      ((e k).toFun (0, N.center)).2) ^ (-1 / 2 : ℝ)
    iO := Real.rpow_pos_of_pos hR _
    center := ((e k).toFun (0, N.center)).2
    connection := (S.term (G.subsequence k)).flow.flow.connection 0
    aiy := hR
    aye := rfl
    carrier := f.target
    rO := f.open_target
    coordinate := dS6 f hsource
    cO := f
    cO_eq := fun z => rfl
    acz := aae.1
    dD := f.symm
    aa3 := fun x hx => eu3 f hsource hx
    dD_left := eR6 f hsource
    dD_right := fjQ f hsource
    afX := aae.2.1
    lK := f '' (univ ×ˢ ({0} : Set ℝ))
    amF := rfl
    aay := G.wfb e N ε k
    abQ := aae.2.2
    aj0 := ⟨by
      have hpow :
          ((((S.term (G.subsequence k)).flow.flow.connection 0).aF
            ((e k).toFun (0, N.center)).2) ^ (-1 / 2 : ℝ))⁻¹ ^ 2 =
          ((S.term (G.subsequence k)).flow.flow.connection 0).aF
            ((e k).toFun (0, N.center)).2 := by
        rw [neg_div, Real.rpow_neg hR.le, inv_inv, ← Real.rpow_natCast,
          ← Real.rpow_mul hR.le]
        norm_num
      simpa only [hpow] using lZ⟩ }
variable (N : d9 (G.limit.flow.flow.metric 0))
  {ε : ℝ} (hεpos : 0 < ε) (aHu : ε < 1 / 2) (k : ℕ)
  (hsource : (G.aWz e N ε k).source = univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)
  (hR : 0 < ((S.term (G.subsequence k)).flow.flow.connection 0).aF
    ((e k).toFun (0, N.center)).2)
  (lZ : acF ε 0 (fun z v w =>
    ((S.term (G.subsequence k)).flow.flow.connection 0).aF
      ((e k).toFun (0, N.center)).2 *
    oP ((S.term (G.subsequence k)).flow.flow.metric 0)
      (G.aWz e N ε k) z v w))
@[simp] theorem ae6n :
    (G.dcs e N hεpos aHu k hsource hR lZ).epsilon = ε := rfl
@[simp] theorem ae6o :
    (G.dcs e N hεpos aHu k hsource hR lZ).center =
      ((e k).toFun (0, N.center)).2 := rfl
@[simp] theorem ae6p :
    (G.dcs e N hεpos aHu k hsource hR lZ).scale =
      (((S.term (G.subsequence k)).flow.flow.connection 0).aF
        ((e k).toFun (0, N.center)).2) ^ (-1 / 2 : ℝ) := rfl
@[simp] theorem ae6q :
    (G.dcs e N hεpos aHu k hsource hR lZ).connection =
      (S.term (G.subsequence k)).flow.flow.connection 0 := rfl
@[simp] theorem ae6r :
    (G.dcs e N hεpos aHu k hsource hR lZ).cO =
      G.aWz e N ε k := rfl
@[simp] theorem ae6s :
    (G.dcs e N hεpos aHu k hsource hR lZ).dD =
      (G.aWz e N ε k).symm := rfl
theorem lEq :
    (G.dcs e N hεpos aHu k hsource hR lZ).lK =
      (fun x => ((e k).toFun (0, x)).2) '' N.lK :=
  G.peC e N ε k
theorem inL (hε : N.epsilon = ε)
    (hN : N.carrier ⊆ G.exhaustion k) :
    (G.dcs e N hεpos aHu k hsource hR lZ).carrier =
      (fun x => ((e k).toFun (0, x)).2) '' N.carrier := by
  subst ε
  exact G.jK8 e N k hN
theorem lEs (hε : N.epsilon = ε)
    (hN : N.carrier ⊆ G.exhaustion k) (a b : ℝ) :
    (G.dcs e N hεpos aHu k hsource hR lZ).region a b =
      (fun x => ((e k).toFun (0, x)).2) '' N.region a b := by
  subst ε
  exact G.wfd e N k hN a b
end aFe
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem jKX
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    (N : d9 (G.limit.flow.flow.metric 0)) :
    ∀ᶠ k in atTop,
      0 < ((S.term (G.subsequence k)).flow.flow.connection 0).aF
        ((e k).toFun (0, N.center)).2 := by
  have hR : 0 < (G.limit.flow.flow.connection 0).aF N.center := by
    rw [← N.connection.aMm (G.limit.flow.flow.connection 0)]
    exact N.aiy
  have hc := (hconv.gDj nT N.center).comp
    (tendsto_id.prodMk tendsto_const_nhds)
  exact hc.eventually (lt_mem_nhds hR)
end aqw
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance ae5h (C : d5.{0} 3) :
    Qj C.carrier := connectedSpace_iff_univ.mpr C.connected
theorem bdZ.v9e
    {kappa : ℝ} {S : ami kappa}
    {G : aFe S} (yP : bdZ G)
    (amp : ∀ k, NoncompactSpace (S.term k).carrier.carrier)
    (dTh : ∀ k, ∃ P : RiemannianMetric.aHG ((S.term k).flow.flow.metric 0),
      P.center = (S.term k).base)
    {δ : ℝ} (hδ : δ < min buV (1 / 4)) :
    ¬ ∃ N : amh G.limit.flow 0 δ, N.center = G.limit.base := by
  rintro ⟨N, hcenter⟩
  let ε := (δ + min buV (1 / 4)) / 2
  have hδε : δ < ε := by dsimp [ε]; linarith
  have pbU : ε < min buV (1 / 4) := by dsimp [ε]; linarith
  have au7 : ε ≤ buV :=
    (pbU.trans_le (min_le_left _ _)).le
  have hε : ε < 1 / 4 := pbU.trans_le (min_le_right _ _)
  obtain ⟨k, Nk, hbase, _, _⟩ :=
    (yP.pbR N hcenter hδε hε).exists
  letI := amp (G.subsequence k)
  obtain ⟨P, hP⟩ := dTh (G.subsequence k)
  exact P.v9f (S.term (G.subsequence k)).flow au7
    ⟨Nk, hbase.trans hP.symm⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
theorem bdZ.pbZ
    (P : a6Q.{u})
    {kappa : ℝ} {S : ami kappa}
    {G : aFe S} (T : bdZ G)
    (adH : ∀ k, aRm (S.term k).flow)
    (γ : ℝ → G.limit.carrier.carrier)
    (hγ : ∀ s t : ℝ, (G.limit.flow.flow.metric 0).edist (γ s) (γ t) =
      ENNReal.ofReal |s - t|)
    {epsilon : ℝ} (hε : 0 < epsilon) (au7 : epsilon < 1 / 4) :
    ∀ᶠ k in atTop,
      ∃ N : amh (S.term (G.subsequence k)).flow 0 epsilon,
        N.center = (S.term (G.subsequence k)).base := by
  obtain ⟨C, A, _, ⟨H⟩, e, d7⟩ := T.lDx P γ hγ
  let : Qj C.carrier := connectedSpace_iff_univ.mpr C.connected
  obtain ⟨N, hcenter⟩ := v9I G.limit.flow A H
    (T.eSk adH) e d7
    (show 0 < epsilon / 2 by linarith) (show epsilon / 2 < 1 / 2 by linarith)
    G.limit.base
  exact (T.pbR N hcenter (by linarith) au7).mono
    (fun _ ⟨Nk, hc, _, _⟩ => ⟨Nk, hc⟩)
theorem bdZ.v9E
    (P : a6Q.{u})
    {kappa : ℝ} {S : ami kappa}
    {G : aFe S} (T : bdZ G)
    (amp : ∀ k, NoncompactSpace (S.term k).carrier.carrier)
    (aWA : ∀ k, RiemannianMetric.aHG ((S.term k).flow.flow.metric 0))
    (b9 : ∀ k, d9 ((S.term (G.subsequence k)).flow.flow.metric 0))
    (cQ : ∀ k, (b9 k).epsilon ≤ buV)
    {eu8 : ℝ} (dbd : 0 ≤ eu8)
    (iJ : ∀ k, (((S.term (G.subsequence k)).flow.flow.metric 0).edist
      (b9 k).center (S.term (G.subsequence k)).base).toReal ≤ eu8)
    {B : ℝ} (hB : 0 ≤ B) (jg : ∀ k, (b9 k).scale ≤ B)
    (alQ : Tendsto (fun k =>
      (((S.term (G.subsequence k)).flow.flow.metric 0).edist
        (aWA (G.subsequence k)).center (S.term (G.subsequence k)).base).toReal)
      atTop atTop)
    {epsilon : ℝ} (hε : 0 < epsilon) (au7 : epsilon < 1 / 4) :
    ∀ᶠ k in atTop,
      ∃ N : amh (S.term (G.subsequence k)).flow 0 epsilon,
        N.center = (S.term (G.subsequence k)).base := by
  obtain ⟨γ, hγ⟩ := T.v9F
    (fun k => amp (G.subsequence k)) (fun k => aWA (G.subsequence k))
    b9 cQ dbd iJ hB jg alQ
  exact T.pbZ P
    (fun k => (aWA k).eSk (S.term k).flow)
    γ hγ hε au7
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.abd
  normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
theorem wjW
    (hC : kD.{u}) {ε : ℝ} (hε : 0 < ε)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {a b : ℝ} {S : auw 3 a b}
        (G : adL S), a < 0 ∧ 0 < b →
        G.f9.aio (G.m4.w9 0) →
      ∀ (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
        (C : ℕ → d5.{u} 3) (I : ℕ → Set ℝ)
        (F : ∀ k, bY 3 (C k).carrier (I k))
        (Ψ : ∀ k, (S.carrier k).carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (C k).carrier)
        (A radius : ℕ → ℝ),
        Tendsto A atTop atTop → Tendsto radius atTop atTop →
        (∀ k, IsOpen (I k)) →
        (∀ k, Icc (-A k) 0 ⊆ interior (I k)) →
        (∀ k, ∀ t ∈ Icc (-A k) 0, mC ((F k).metric t)) →
        (∀ k, ∀ t ∈ Icc (-A k) 0, ∀ x : (C k).carrier,
          ((F k).connection t).aaO x) →
        (∀ k, ∀ t ∈ Icc (-A k) 0,
          ∀ x ∈ ((F k).metric 0).ball (Ψ k (S.flow k).base) (radius k),
            ((F k).connection t).aF x ≤ 4) →
      ∀ {δ s : ℝ}, 0 < δ → δ ≤ 1 → δ ≤ η →
        (1 / 2 : ℝ) ≤ s → s ≤ 1 → 1 - s ≤ D * δ →
        (∀ k, ∀ (x : (S.carrier k).carrier) (v w : Ql (𝓡 3) x),
          ((S.flow k).w9 0).inner x v w =
            ((F k).metric (-δ)).inner (Ψ k x)
              (mfderiv (𝓡 3) (𝓡 3) (Ψ k) x v)
              (mfderiv (𝓡 3) (𝓡 3) (Ψ k) x w)) →
        (fun z v w => s * oP (G.m4.w9 0) Φ z v w) =
          ada 0 →
        ∀ᶠ i in atTop, acF ε 0
          (oP ((F (G.subsequence i)).metric 0)
            (fun z => Ψ (G.subsequence i) (((G.embedding i).toFun (0, Φ z)).2))) := by
  let J := Icc (-ε⁻¹) ε⁻¹
  let d : ℕ := ⌊ε⁻¹⌋₊
  have hJ : Qh J := isCompact_Icc
  obtain ⟨C₀, Z, hC₀, hZ, acM⟩ :=
    lF6 hJ d
  obtain ⟨B, hB, yP⟩ := wjX hC hJ d
  obtain ⟨η, hη, a2B⟩ := lF7
    hε hC₀ (show 0 ≤ B + 2 * D * Z by positivity)
  refine ⟨η, hη, ?_⟩
  intro a b S G hzero hcomplete Φ C I F Ψ A radius hA aao hopen hI
    fku yZ hscalar δ s hδ aBe hδη hs hsone o8 d7 aeV
  have htime := yP G hzero hcomplete Φ C I F Ψ A radius
    hA aao hopen hI fku yZ hscalar hδ aBe hs hsone d7 aeV
  let K : Set n6 := {0} ×ˢ J
  have hK : Qh K := isCompact_singleton.prod hJ
  have hKU : K ⊆ Metric.ball (0 : Qa ℝ (Fin 2)) (1 / 2) ×ˢ univ := by
    rintro x ⟨hx, _⟩
    exact ⟨by simpa only [mem_singleton_iff.mp hx] using
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)), mem_univ _⟩
  have z5 := G.lGb
    hzero Φ.contMDiff hzero (by linarith : 0 < s) aeV hK hKU d hη
  filter_upwards [htime, z5, G.jLz hzero Φ hε]
    with i ht hi he
  let e₀ := G.evn hzero Φ ε i
  let f : e8 → (C (G.subsequence i)).carrier :=
    fun z => Ψ (G.subsequence i) (((G.embedding i).toFun (0, Φ z)).2)
  let U : Set e8 := univ ×ˢ Ioo (-ε⁻¹) ε⁻¹
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hf : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f U := by
    intro z hz
    exact ((Ψ (G.subsequence i)).contMDiff.contMDiffAt.comp z
      (he.2.1.contMDiffAt (hU.mem_nhds hz))).contMDiffWithinAt
  have hsmooth : akJ ε
      (oP ((F (G.subsequence i)).metric 0) f) := by
    simpa only [one_mul] using eSg
      ((F (G.subsequence i)).metric 0) hf 1
  refine ⟨hsmooth, ε ^ 2 / 4, by nlinarith [sq_pos_of_pos hε], ?_⟩
  intro z hz
  have hzU : z ∈ U := ⟨mem_univ _, hz⟩
  have hzJ : z.2 ∈ J := ⟨hz.1.le, hz.2.le⟩
  apply (acM ((F (G.subsequence i)).metric (-δ))
    ((F (G.subsequence i)).metric 0) hU hf z hzU hzJ hs hsone hD hδ.le hB hη.le
      o8 ?_ ?_).trans (a2B hδ.le hδη)
  · intro j hj
    let e : n6 → (S.carrier (G.subsequence i)).carrier :=
      fun y => ((G.embedding i).toFun
        (0, Φ ((chartAt (Qa ℝ (Fin 2)) z.1).symm y.1, y.2))).2
    have hcoeff := RiemannianMetric.kOO
      ((S.flow (G.subsequence i)).w9 0) ((F (G.subsequence i)).metric (-δ))
      (Ψ (G.subsequence i)) (d7 (G.subsequence i)) e
    change ‖iteratedFDeriv ℝ j
      (((F (G.subsequence i)).metric (-δ)).aiY (Ψ (G.subsequence i) ∘ e))
      (0, z.2) - s⁻¹ • iteratedFDeriv ℝ j bFQ (0, z.2)‖ ≤ η
    rw [← hcoeff]
    exact hi j hj z.1 (0, z.2) ⟨rfl, hzJ⟩
  · intro j hj
    exact ht z.1 z.2 hzJ j hj
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.aaz
theorem vcp :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qm M] [Qq M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) {a b : ℤ},
      C.shape = ae6.finite a b →
      epsilon ≤ oB →
      (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
      ∀ (N' : d9 g),
      N'.epsilon = epsilon →
      N'.center ∈ closure ((C.b9 b).region 0 epsilon⁻¹) →
      N'.center ∉ (⋃ i ∈ C.shape.active, (C.b9 i).carrier) →
      ∀ i ∈ C.shape.active,
        Disjoint N'.carrier
          ((C.b9 i).region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) := by
  classical
  obtain ⟨avU, hS, cIk, jg⟩ :=
    d9.b1i.{u} (α := 1 / 100) (by norm_num)
  let B := Real.sqrt 2 * (Real.pi + 1)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hden : 0 < 1000 * (B + 1) := by positivity
  refine ⟨min avU (1 / (1000 * (B + 1))),
    lt_min hS (div_pos zero_lt_one hden), (min_le_left _ _).trans cIk, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a b hshape he hsep N' hepsilon hy aoF
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  have aaD (j : ℤ) : j ∈ C.shape.active ↔ j ∈ Icc a b := by
    rw [hshape]
    rfl
  obtain ⟨j0, hj0⟩ := C.aBj
  have hab : a ≤ b := ((aaD j0).mp hj0).1.trans ((aaD j0).mp hj0).2
  have aqp : 0 < epsilon := by
    rw [← C.aaX j0 hj0]
    exact (C.b9 j0).epsilon_pos
  let L := epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr aqp
  have heS : epsilon ≤ avU := he.trans (min_le_left _ _)
  have hcap : epsilon ≤ 1 / 200 := heS.trans cIk
  have cQ : epsilon ≤ 1 / (1000 * (B + 1)) := he.trans (min_le_right _ _)
  have hBL : B ≤ L / 1000 := by
    have h := (le_div_iff₀ hden).mp cQ
    have hBe : B * epsilon ≤ 1 / 1000 := by nlinarith
    calc
      B ≤ (1 / 1000) / epsilon := (le_div_iff₀ aqp).mpr hBe
      _ = L / 1000 := by dsimp only [L]; ring
  have aam : (99 : ℝ) / 100 ≤ Real.sqrt (1 - epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hp : Real.sqrt (1 + epsilon) ≤ (101 : ℝ) / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hc' := (N'.aDr N'.center).mp N'.aay
  intro i hi
  let N := C.b9 i
  have hiI := (aaD i).mp hi
  have hiLe : i ≤ b := hiI.2
  have hNe : N.epsilon = epsilon := C.aaX i hi
  have hr : 0 < N.scale := N.iO
  have fOk : N'.center ∉ N.carrier := by
    intro hx
    exact aoF (mem_iUnion₂.mpr ⟨i, hi, hx⟩)
  obtain ⟨a0, b0, ha0, hb0, _, _, _, _, _, hcover⟩ :=
    N.es2 (hsep i hi)
  obtain ⟨H, hH, lU, aec, aeB, _, hdist⟩ :=
    N.ePm (hsep i hi) a0 b0 ha0 hb0
  have hout {x : M} (hxK : x ∈ connectedComponent N.center) (hx : x ∉ N.carrier) :
      H x = -L ∨ H x = L := by
    rw [← hcover] at hxK
    rcases hxK with (hxA | hxS) | hxB
    · exact Or.inl (by simpa only [hNe] using aec x ⟨hxA, hx⟩)
    · exact False.elim (hx (N.abQ hxS))
    · exact Or.inr (by simpa only [hNe] using aeB x ⟨hxB, hx⟩)
  have hyH : H N'.center = L := by
    by_cases hib : i < b
    · have ePx {j : ℤ} (hj : j ∈ Ioc i b) : j ∈ C.shape.active :=
        (aaD j).mpr ⟨hiI.1.trans hj.1.le, hj.2⟩
      have ahw : ∀ j : ℤ, ∃ s : ℝ, j ∈ Ioc i b →
          s ∈ Ioo (-L) 0 ∧ Disjoint (C.b9 j).carrier (N.region (-L) s) := by
        intro j
        by_cases hj : j ∈ Ioc i b
        · obtain ⟨s, hs, hd⟩ := C.bcp i hi j (ePx hj) hj.1
          exact ⟨s, fun _ => ⟨hs, hd⟩⟩
        · exact ⟨0, fun hj' => False.elim (hj hj')⟩
      choose s hs using ahw
      let J := Finset.Ioc i b
      have hbJ : b ∈ J := Finset.mem_Ioc.mpr ⟨hib, le_rfl⟩
      let Q := J.image s
      have hQ : Q.Nonempty := ⟨s b, Finset.mem_image.mpr ⟨b, hbJ, rfl⟩⟩
      let m := Q.min' hQ
      have hm : m ∈ Ioo (-L) 0 := by
        obtain ⟨j, hj, hjm⟩ := Finset.mem_image.mp (Q.min'_mem hQ)
        dsimp only [m]
        rw [← hjm]
        exact (hs j (Finset.mem_Ioc.mp hj)).1
      have hmin {j : ℤ} (hj : j ∈ Ioc i b) : m ≤ s j :=
        Q.min'_le (s j) (Finset.mem_image.mpr ⟨j, Finset.mem_Ioc.mpr hj, rfl⟩)
      let t := (-L + m) / 2
      have bya : -L < t := by dsimp only [t]; linarith [hm.1]
      have htm : t < m := by dsimp only [t]; linarith [hm.1]
      have aOw : t < 0 := htm.trans hm.2
      have ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
        rw [hNe]
        exact ⟨bya, aOw.trans hL⟩
      let T := ⋃ j ∈ Ioc i b, (C.b9 j).carrier
      have hT : IsConnected T := by
        apply IsConnected.biUnion_of_chain (t := Ioc i b)
          ⟨b, hib, le_rfl⟩ ordConnected_Ioc
        · intro j _
          exact (C.b9 j).aNT
        · intro j hj b53
          have hj1 : j + 1 ∈ Ioc i b := by
            simpa only [Order.succ_eq_add_one] using b53
          simpa only [Order.succ_eq_add_one] using
            C.aX5 j (ePx hj) (ePx hj1)
      have kO {x : M} (hx : x ∈ T) :
          x ∉ range (fun q : aZ => N.cO (q, t)) := by
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
        rintro ⟨q, hq⟩
        have bpT : x ∈ N.region (-L) (s j) := by
          rw [← hq]
          refine ⟨N.acj ⟨mem_univ _, ht⟩, ?_⟩
          rw [N.aon (q, t) ht]
          exact ⟨bya, htm.trans_le (hmin hj)⟩
        exact Set.disjoint_left.mp (hs j hj).2 hxj bpT
      let q0 := (N.dD N.center).1
      let w := N.cO (q0, 3 * L / 4)
      have aGy : 3 * L / 4 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
        rw [hNe]
        change -L < 3 * L / 4 ∧ 3 * L / 4 < L
        constructor <;> linarith
      have hwN : w ∈ N.carrier := N.acj ⟨mem_univ _, aGy⟩
      have dRs : H w = 3 * L / 4 := by
        rw [lU w hwN, N.aon (q0, 3 * L / 4) aGy]
      have hi1 : i + 1 ∈ Ioc i b := ⟨by omega, by omega⟩
      have hwT : w ∈ T := by
        apply mem_iUnion₂.mpr
        refine ⟨i + 1, hi1, (C.aBY i hi (ePx hi1)).1 ?_⟩
        refine ⟨hwN, ?_⟩
        rw [N.aon (q0, 3 * L / 4) aGy]
        change L / 2 < 3 * L / 4 ∧ 3 * L / 4 < L
        constructor <;> linarith
      have hTK : T ⊆ connectedComponent N.center := by
        have hwK := N.a86 hwN
        have hsub := hT.subset_connectedComponent hwT
        rw [← connectedComponent_eq hwK] at hsub
        exact hsub
      have lns : ∀ x ∈ T, H x ≠ t := by
        intro x hx hxt
        by_cases hxN : x ∈ N.carrier
        · apply kO hx
          refine ⟨(N.dD x).1, ?_⟩
          rw [lU x hxN] at hxt
          rw [← hxt]
          exact N.an7 hxN
        · rcases hout (hTK hx) hxN with h | h <;> linarith
      have mo : ∀ x ∈ T, t < H x := fun x hx =>
        hT.isPreconnected.lt_of_ne hH.continuousOn lns
          ⟨w, hwT, by rw [dRs]; linarith⟩ hx
      have hlast : (C.b9 b).region 0 epsilon⁻¹ ⊆ T := by
        intro x hx
        exact mem_iUnion₂.mpr ⟨b, ⟨hib, le_rfl⟩, hx.1⟩
      have hyT : N'.center ∈ closure T := closure_mono hlast hy
      have hyK := closure_minimal hTK isClosed_connectedComponent hyT
      have vcq : t ≤ H N'.center := closure_minimal
        (fun x hx => (mo x hx).le) (isClosed_le continuous_const hH) hyT
      rcases hout hyK fOk with h | h
      · linarith
      · exact h
    · have vcr : i = b := by omega
      have hyN : N'.center ∈ closure (N.region 0 epsilon⁻¹) := by
        simpa only [N, vcr] using hy
      have hyK : N'.center ∈ connectedComponent N.center :=
        closure_minimal (fun _ hx => N.a86 hx.1)
          isClosed_connectedComponent hyN
      have vcq : 0 ≤ H N'.center := by
        apply closure_minimal (t := {x | 0 ≤ H x}) ?_
          (isClosed_le continuous_const hH) hyN
        intro x hx
        change 0 ≤ H x
        rw [lU x hx.1]
        exact hx.2.1.le
      rcases hout hyK fOk with h | h
      · linarith
      · exact h
  refine Set.disjoint_left.mpr ?_
  intro z hz' hzN
  have hratio := (jg N N' (by rw [hNe]; exact heS)
    (by rw [hepsilon]; exact heS) ⟨z, hzN.1, hz'⟩).2
  have d74 : N'.scale ≤ (101 : ℝ) / 100 * N.scale :=
    ((div_lt_iff₀ N.iO).mp
      (show N'.scale / N.scale < (101 : ℝ) / 100 by
        linarith [(abs_lt.mp hratio).2])).le
  have ePl : N'.scale * Real.sqrt (1 + epsilon) ≤
      (10201 : ℝ) / 10000 * N.scale := by
    calc
      _ ≤ ((101 / 100) * N.scale) * (101 / 100) :=
        mul_le_mul d74 hp (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hu : g.edist z N'.center ≤
      ENNReal.ofReal ((10211201 : ℝ) / 10000000 * N.scale * L) := by
    have h := N'.dnD hz' hc'.1
    rw [hc'.2, zero_sub, abs_neg, hepsilon] at h
    have ju : |(N'.dD z).2| ≤ L := by
      simpa only [hepsilon] using (abs_lt.mpr (N'.aa3 z hz').2).le
    apply h.trans (ENNReal.ofReal_le_ofReal ?_)
    change N'.scale * Real.sqrt (1 + epsilon) * (|(N'.dD z).2| + B) ≤ _
    calc
      _ ≤ ((10201 : ℝ) / 10000 * N.scale) * (|(N'.dD z).2| + B) :=
        mul_le_mul_of_nonneg_right ePl (add_nonneg (abs_nonneg _) hB.le)
      _ ≤ ((10201 : ℝ) / 10000 * N.scale) * (L + L / 1000) :=
        mul_le_mul_of_nonneg_left (add_le_add ju hBL) (by positivity)
      _ = _ := by ring
  have ju : H z < -L / 2 := by rw [lU z hzN.1]; exact hzN.2.2
  have o8 : 3 * L / 2 ≤ |H z - L| := by
    rw [abs_of_neg (by linarith : H z - L < 0)]
    linarith
  have hd : ENNReal.ofReal ((1485 : ℝ) / 1000 * N.scale * L) ≤
      g.edist z N'.center := by
    have h := hdist z N'.center
    rw [hyH, hNe] at h
    apply (ENNReal.ofReal_le_ofReal ?_).trans h
    calc
      _ = N.scale * (99 / 100) * (3 * L / 2) := by ring
      _ ≤ N.scale * Real.sqrt (1 - epsilon) * (3 * L / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aam hr.le) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left o8
        (mul_nonneg hr.le (Real.sqrt_nonneg _))
  have hstrict : ENNReal.ofReal ((10211201 : ℝ) / 10000000 * N.scale * L) <
      ENNReal.ofReal ((1485 : ℝ) / 1000 * N.scale * L) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    nlinarith [mul_pos hr hL]
  exact (not_le_of_gt hstrict) (hd.trans hu)
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 800000
open Set
open scoped Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qm M] [Qq M] [T3Space M]
  {g : RiemannianMetric 3 M}
noncomputable def aDE (N : d9 g) (x : M) : ℝ := by
  classical
  exact if x ∈ N.carrier then
    N.epsilon⁻¹ - |(N.dD x).2| else 0
theorem ctK (N : d9 g) (x y : M) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) *
      |N.aDE x - N.aDE y|) ≤ g.edist x y := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let c := N.scale * Real.sqrt (1 - N.epsilon)
  have hc : 0 < c :=
    mul_pos N.iO (Real.sqrt_pos.mpr (by linarith [N.aiJ]))
  have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  by_cases htop : g.edist x y = ⊤
  · rw [htop]
    exact le_top
  change ENNReal.ofReal (c * |N.aDE x - N.aDE y|) ≤ _
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  by_contra hnot
  have o8 : 0 < c * |N.aDE x - N.aDE y| - (g.edist x y).toReal :=
    sub_pos.mpr (lt_of_not_ge hnot)
  let δ := (c * |N.aDE x - N.aDE y| - (g.edist x y).toReal) / (4 * c)
  have hδ : 0 < δ := div_pos o8 (mul_pos (by norm_num) hc)
  obtain ⟨a, b, φ, ha, hb, hφ, hs, hderiv, lZ⟩ :=
    Real.vbA hL hδ
  let F := N.boK φ
  have akM (z : M) : |F z - N.aDE z| < δ := by
    by_cases hz : z ∈ N.carrier
    · have hh : 0 ≤ N.epsilon⁻¹ - |(N.dD z).2| :=
        sub_nonneg.mpr (abs_lt.mpr (N.aa3 z hz).2).le
      simpa only [F, N.es1 φ hz, aDE, if_pos hz,
        max_eq_right hh] using lZ (N.dD z).2
    · simpa only [F, N.jBS φ hz, aDE, if_neg hz,
        sub_self, abs_zero] using hδ
  let K : ℝ≥0 := ⟨1 / c, (div_pos zero_lt_one hc).le⟩
  have hdist := g.dxK
    ((N.jBQ ha hb hφ hs).of_le (by simp))
    (K := K) (div_pos zero_lt_one hc)
    (N.jBR ha hb hφ hs zero_le_one hderiv) x y
  have hK : ENNReal.ofReal (1 / c) = (K : ℝ≥0∞) := by
    change ENNReal.ofReal (K : ℝ) = (K : ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  have hbound : ENNReal.ofReal (c * |F x - F y|) ≤ g.edist x y := by
    calc
      _ = ENNReal.ofReal c * EDist.edist (F x) (F y) := by
        rw [ENNReal.ofReal_mul hc.le, edist_dist, Real.dist_eq]
      _ ≤ ENNReal.ofReal c * ((K : ℝ≥0∞) * g.edist x y) :=
        mul_le_mul' le_rfl hdist
      _ = g.edist x y := by
        rw [← hK, ← mul_assoc, ← ENNReal.ofReal_mul hc.le,
          mul_one_div_cancel hc.ne', ENNReal.ofReal_one, one_mul]
  have hreal := (ENNReal.ofReal_le_iff_le_toReal htop).mp hbound
  have iJ : |N.aDE x - N.aDE y| < |F x - F y| + 2 * δ := by
    have ht := (abs_sub_le (N.aDE x) (F x) (N.aDE y)).trans
      (add_le_add le_rfl (abs_sub_le (F x) (F y) (N.aDE y)))
    rw [abs_sub_comm (N.aDE x) (F x)] at ht
    linarith [akM x, akM y]
  have c0C : 4 * c * δ =
      c * |N.aDE x - N.aDE y| - (g.edist x y).toReal := by
    dsimp only [δ]
    field_simp
  have abK := mul_lt_mul_of_pos_left iJ hc
  nlinarith
theorem jBW (N : d9 g) {y : M}
    (hy : y ∈ closure N.carrier) (aoF : y ∉ N.carrier) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * N.epsilon⁻¹) ≤
        g.edist N.center y ∧
      g.edist N.center y ≤ ENNReal.ofReal
        (N.scale * Real.sqrt (1 + N.epsilon) *
          (N.epsilon⁻¹ + Real.sqrt 2 * (Real.pi + 1))) := by
  classical
  have hc := (N.aDr N.center).mp N.aay
  have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  refine ⟨?_, ?_⟩
  · simpa only [aDE, if_pos hc.1, if_neg aoF, hc.2, abs_zero,
      sub_zero, abs_of_pos hL] using N.ctK N.center y
  · let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
    let : Bundle.RiemannianBundle (Ql (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
        (Ql (𝓡 3) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
    let R := ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) *
      (N.epsilon⁻¹ + Real.sqrt 2 * (Real.pi + 1)))
    have hbound : N.carrier ⊆ {z | g.edist N.center z ≤ R} := by
      intro z hz
      have h := N.dnD hc.1 hz
      rw [hc.2, sub_zero] at h
      apply h.trans
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left
        (add_le_add (abs_lt.mpr (N.aa3 z hz).2).le le_rfl)
        (mul_nonneg N.iO.le (Real.sqrt_nonneg _))
    have hclosed : IsClosed {z | g.edist N.center z ≤ R} :=
      isClosed_le (continuous_const.edist continuous_id) continuous_const
    exact closure_minimal hbound hclosed hy
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option linter.style.haveILetI false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
def ak9 {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) :
    TopologicalSpace.Opens (F.slice t).carrier :=
  ⟨S.carrier, S.rO⟩
theorem zS.fOD
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon)
    (H : btv (C := F.slice t)
      (U := ak9 S) (J := bfO)
      (a7Y S) (bqX S))
    (x : ak9 S)
    (v w : Ql (𝓡 3) x) :
    (H.rescaling.flow.metric 0).inner x v w =
      S.scale⁻¹ ^ 2 * (F.metric t).inner x.1
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : ak9 S → (F.slice t).carrier)
          x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : ak9 S → (F.slice t).carrier)
          x w) := by
  have hq : 0 < S.scale⁻¹ ^ 2 :=
    sq_pos_of_pos (inv_pos.mpr S.iO)
  have hJ0 : (0 : ℝ) ∈ bfO.domain := by
    exact ⟨by norm_num, le_rfl⟩
  let K := Proofs.M12.ap5 t (S.scale⁻¹ ^ 2)
    S.alC.iO bfO
  have hKt : t ∈ K.domain := by
    change ∃ r, r ∈ bfO.domain ∧
      am6 (S.scale⁻¹ ^ 2) t r = t
    refine ⟨0, hJ0, ?_⟩
    simp [am6]
  have hP0 : (0 : ℝ) ∈
      (alD (S.scale⁻¹ ^ 2) hq t K).domain := by
    apply (a4i (S.scale⁻¹ ^ 2) hq t K 0).2
    simpa [am6] using hKt
  let z0 : (alD (S.scale⁻¹ ^ 2) hq t K).domain :=
    ⟨0, hP0⟩
  have d7 := oSA
    (e := a7Y S) (hI := bqX S) H z0 x v w
  have aB0 :
      (gyv (U := ak9 S) (a7Y S) z0).val = 0 := by
    simp [z0]
  have b88 :
      (H.rescaling.flow.metric 0).inner x v w =
        (a7Y S).abL 0 hJ0 x.1
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : ak9 S → (F.slice t).carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : ak9 S → (F.slice t).carrier) x w) := by
    simpa only [aB0] using d7
  have yI : ∀ y : (F.slice t).carrier,
      (a7Y S).forward 0 hJ0 y =
        S.alC.forward 0 hJ0 y := by
    intro y
    simp [a7Y]
  have aro : ∀ y ∈ S.carrier,
      (⟨t + 0 / S.scale⁻¹ ^ 2,
        (a7Y S).forward 0 hJ0 y⟩ : F.point) = ⟨t, y⟩ := by
    intro y hy
    rw [yI]
    simpa only [abI.aaF, a7Y] using
      S.bWY hJ0 y hy
  have sO := oS5 F (by simp) S.rO
    ((a7Y S).forward 0 hJ0) aro (x := x.1) x.2
    (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : ak9 S → (F.slice t).carrier) x v)
    (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : ak9 S → (F.slice t).carrier) x w)
  calc
    (H.rescaling.flow.metric 0).inner x v w =
        (a7Y S).abL 0 hJ0 x.1
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : ak9 S → (F.slice t).carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : ak9 S → (F.slice t).carrier) x w) := by
      exact b88
    _ = S.scale⁻¹ ^ 2 * (F.metric t).inner x.1
        (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : ak9 S → (F.slice t).carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : ak9 S → (F.slice t).carrier) x w) := by
      simp only [abI.abL]
      rw [sO]
theorem zS.oSR
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon)
    (H : btv (C := F.slice t)
      (U := ak9 S) (J := bfO)
      (a7Y S) (bqX S)) :
    (H.rescaling.flow.connection 0).aF
        ⟨S.center, S.abQ S.aay⟩ = 1 := by
  letI : Qd (Qa ℝ (Fin 3)) (ak9 S) :=
    @TopologicalSpace.Opens.instChartedSpace _ _ _ _
      (F.slice t).chartedSpace (ak9 S)
  let q : ℝ := S.scale⁻¹ ^ 2
  have hq : 0 < q := by
    dsimp [q]
    exact sq_pos_of_pos (inv_pos.mpr S.iO)
  let g₀ : RiemannianMetric 3 (ak9 S) :=
    H.rescaling.flow.metric 0
  let g₁ : RiemannianMetric 3 (F.slice t).carrier :=
    M13.ado (F.metric t) q hq
  let D₀ : aO g₀ := H.rescaling.flow.connection 0
  let D₁ : aO g₁ :=
    M13.aol (F.connection t) q hq
  have d7 : ∀ y : ak9 S, y ∈ (Set.univ : Set (ak9 S)) →
      ∀ a b : Ql (𝓡 3) y,
        g₀.inner y a b =
          g₁.inner y.1
            (mfderiv (𝓡 3) (𝓡 3)
              (Subtype.val : ak9 S → (F.slice t).carrier) y a)
            (mfderiv (𝓡 3) (𝓡 3)
              (Subtype.val : ak9 S → (F.slice t).carrier) y b) := by
    intro y hy a b
    have hm := zS.fOD S H y a b
    simpa [g₀, g₁, q, M13.bHZ] using hm
  let xc : ak9 S :=
    ⟨S.center, S.abQ S.aay⟩
  have hlocal : D₀.aF xc = D₁.aF xc.1 := by
    exact D₀.av9 D₁ isOpen_univ
      contMDiff_subtype_val.contMDiffOn d7 (mem_univ xc)
  have hhom := M13.bgV
    (F.metric t) g₁ (Diffeomorph.refl (𝓡 3) (F.slice t).carrier ∞)
    q hq (M13.aNS (F.metric t) q hq)
    (F.connection t) D₁ xc.1
  have jg : S.scale⁻¹ ^ 2 =
      (F.connection t).aF S.center := by
    rw [S.bII, inv_pow,
      ← Real.rpow_mul_natCast S.aiy.le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
  calc
    (H.rescaling.flow.connection 0).aF xc =
        D₀.aF xc := rfl
    _ = D₁.aF xc.1 := hlocal
    _ = (F.connection t).aF S.center / q := by
      simpa [D₁, g₁, xc] using hhom
    _ = 1 := by
      change (F.connection t).aF S.center /
        (S.scale⁻¹ ^ 2) = 1
      rw [jg]
      exact div_self (ne_of_gt S.aiy)
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
noncomputable def dCz (E : acB G T x)
    (τ : ℝ) (hτ : 0 ≤ τ) (q₀ : (G.slices (T - τ)).Point) (Z : G.Horizontal x) :
    (G.slices (T - τ)).Point := by
  classical
  exact if hZ : (Z, Real.sqrt τ) ∈ E.domain then
    ⟨E.gamma Z (Real.sqrt τ), by simpa only [Real.sq_sqrt hτ] using E.clock Z _ hZ⟩
  else q₀
theorem gAq (E : acB G T x)
    {τ : ℝ} (hτ : 0 ≤ τ) (q₀ : (G.slices (T - τ)).Point)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt τ) ∈ E.domain) :
    (dCz E τ hτ q₀ Z).val = E.gamma Z (Real.sqrt τ) := by
  simp only [dCz, dif_pos hZ]
theorem jF8 (E : acB G T x)
    {τ : ℝ} (hτ : 0 ≤ τ) (q₀ : (G.slices (T - τ)).Point)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt τ) ∈ E.domain) :
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨G.e9.q8.toRiemannianMetric⟩
    ContMDiffAt (𝓘(ℝ, G.Horizontal x)) (𝓡 n) ∞ (dCz E τ hτ q₀) Z := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  apply jGc
  apply (iil E hZ).congr_of_eventuallyEq
  filter_upwards [(fiC E (Real.sqrt τ)).mem_nhds hZ]
    with A hA
  exact gAq E hτ q₀ hA
theorem o0O (E : acB G T x)
    {τ : ℝ} (hτ : 0 ≤ τ) (q₀ : (G.slices (T - τ)).Point)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt τ) ∈ E.domain) (W : G.Horizontal x) :
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨G.e9.q8.toRiemannianMetric⟩
    ((G.slices (T - τ)).aoE (dCz E τ hτ q₀ Z)
      (mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓡 n) (dCz E τ hτ q₀) Z W)).val =
        (E.differential Z (Real.sqrt τ) hZ W).val := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  let f := dCz E τ hτ q₀
  have hf := (jF8 E hτ q₀ hZ).mdifferentiableAt (by simp)
  have hi := (G.slices (T - τ)).aBh.mdifferentiableAt
    (x := f Z) (by simp)
  have hchain := mfderiv_comp_apply Z hi hf W
  have heq : ((Subtype.val : (G.slices (T - τ)).Point → G.Point) ∘ f) =ᶠ[𝓝 Z]
      (fun A => E.gamma A (Real.sqrt τ)) := by
    filter_upwards [(fiC E (Real.sqrt τ)).mem_nhds hZ]
      with A hA
    exact gAq E hτ q₀ hA
  have hd := congrArg (fun L : G.Horizontal x →L[ℝ] ahC n => L W)
    (heq.mfderiv_eq (I := 𝓘(ℝ, G.Horizontal x)) (I' := gI n))
  rw [(G.slices (T - τ)).dQ2]
  exact hchain.symm.trans (hd.trans (E.d8Y Z (Real.sqrt τ) hZ W).symm)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (jo : kD.{0}) (j5 : aaM.{u} n)
  {T τ : ℝ} {x y : G.Point} {Z : G.Horizontal x}
  (P : aIj G T τ x y Z) (W : G.Horizontal x)
private theorem vGg {q r : G.Point} (h : q = r) :
    (h ▸ (0 : G.Horizontal q) : G.Horizontal r) = 0 := by
  cases h
  rfl
noncomputable def fiA (r : ℝ) :
    G.Horizontal (P.adZ.curve r) := by
  classical
  exact if hr : r ∈ nU 0 τ then
    (doD jo j5 P hr) ▸ eQY G T x Z r W
  else 0
theorem ijm {r : ℝ}
    (hr : r ∈ nU 0 τ) :
    HEq (fiA jo j5 P W r)
      (eQY G T x Z r W) := by
  unfold fiA
  rw [dif_pos hr]
  exact eqRec_heq _ _
theorem vGh :
    Qg (𝓘(ℝ, ℝ)) ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun r => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) (P.adZ.curve r)
          (fiA jo j5 P W r))
      (nU 0 τ) := by
  have hbase : G.e9.rW x = T := by
    simpa only [ald.rW, sub_zero] using P.path.a0H
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr P.path.ad4
  have akt : (Z, Real.sqrt τ) ∈ aXj G T x := by
    refine Or.inr ⟨hs, y, ?_⟩
    rw [Real.sq_sqrt P.path.ad4.le]
    exact ⟨P⟩
  have hsm := vF6 jo j5 hbase hs akt W
  have hC : nU 0 τ = Icc 0 (Real.sqrt τ) := by
    simp only [nU, Real.sqrt_zero]
  rw [← hC] at hsm
  apply hsm.congr
  intro r hr
  exact Bundle.TotalSpace.ext (doD jo j5 P hr).symm
    (ijm jo j5 P W hr)
theorem ijn :
    fiA jo j5 P W 0 = 0 := by
  have h0 : (0 : ℝ) ∈ nU 0 τ := by
    simp only [nU, Real.sqrt_zero, mem_Icc, le_refl, true_and]
    exact Real.sqrt_nonneg τ
  have hz : eQY G T x Z 0 W = 0 := by
    change G.e9.aou _
      (dof G (aNV G T x) 0 Z W) = 0
    rw [o0C]
    simp only [zero_apply, map_zero]
  unfold fiA
  rw [dif_pos h0, hz]
  exact vGg _
noncomputable def bTq :
    cbg G P.adZ.curve (nU 0 τ) := by
  have hC : nU 0 τ = Icc 0 (Real.sqrt τ) := by
    simp only [nU, Real.sqrt_zero]
  have hE : Nonempty (ahK G P.adZ.curve
      (nU 0 τ) (fiA jo j5 P W)) := by
    rw [hC]
    apply dok (Real.sqrt_pos.mpr P.path.ad4)
    rw [← hC]
    exact vGh jo j5 P W
  exact dbH
    (j5.bjb X time I G.e9 G.slices G.oZ G.jN G.wC)
    (Classical.choice hE)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem bys : T2Space (G.Horizontal x) :=
  FiberBundle.t2Space (Qa ℝ (Fin n)) G.Horizontal x
attribute [local instance] bys
private theorem cIK {q r : G.Point} (h : q = r)
    (v : G.Horizontal q) : (h.symm ▸ v : G.Horizontal r).val = v.val := by
  cases h
  rfl
private theorem dox {q r : G.Point} (h : q = r)
    {v : G.Horizontal q} {w : G.Horizontal r} (hv : v.val = w.val) : HEq v w := by
  cases h
  exact heq_of_eq (Subtype.ext hv)
theorem jF6 (E : acB G T x)
    (Z W : G.Horizontal x) {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s)
    (V : aoo G (E.path Z s hs hpos) (E.adZ Z s hs hpos))
    (hV : ∀ r ∈ nU 0 (s ^ 2), ∀ u,
      V.wJ r u = E.gamma (Z + u • W) r) :
    axO V 0 = 0 := by
  have hzero : (0 : ℝ) ∈ nU 0 (s ^ 2) :=
    ⟨by simp, Real.sqrt_nonneg _⟩
  apply fif V
  intro u _
  rw [hV 0 hzero u, hV 0 hzero 0, E.bfQ, E.bfQ]
theorem vGl (E : acB G T x)
    (Z W : G.Horizontal x) {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s)
    (V : aoo G (E.path Z s hs hpos) (E.adZ Z s hs hpos))
    (hV : ∀ r ∈ nU 0 (s ^ 2), ∀ u,
      V.wJ r u = E.gamma (Z + u • W) r) :
    HEq (axO V s) (E.differential Z s hs W) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qn (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  have hsC : s ∈ nU 0 (s ^ 2) := by
    simp only [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le, mem_Icc]
    exact ⟨hpos.le, le_rfl⟩
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hval : (axO V s).val =
      mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun u => V.wJ s u) 0 (1 : ℝ) := by
    exact (cIK (V.a0M s) (cmw V s 0)).trans
      (fh5 V hsC hzero)
  have w8 : HasDerivAt (fun u : ℝ => Z + u • W) W 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add Z
  have fJ3 : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, G.Horizontal x))
      (fun u : ℝ => Z + u • W) 0 (1 : ℝ) = W := by
    rw [mfderiv_eq_fderiv, w8.hasFDerivAt.fderiv]
    change (1 : ℝ) • W = W
    exact one_smul ℝ W
  have hchain := mfderiv_comp_apply_of_eq (x := (0 : ℝ))
    ((iil E hs).mdifferentiableAt (by simp))
    w8.differentiableAt.mdifferentiableAt (by simp only [zero_smul, add_zero]) (1 : ℝ)
  rw [fJ3] at hchain
  have heq : (fun u => V.wJ s u) = (fun u => E.gamma (Z + u • W) s) :=
    funext (hV s hsC)
  rw [heq] at hval
  apply dox (cmx E Z hs hpos hsC)
  exact hval.trans (hchain.trans (E.d8Y Z s hs W).symm)
end PoincareMT.k6
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter Poincare.air.alU
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace PoincareMT.RiemannianMetric
theorem wu4
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g₀ : RiemannianMetric n M) (D₀ : aO g₀)
    (hc : mC g₀) (hsec : D₀.ahW) (p : M)
    (Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k) (hQzero : Tendsto Q atTop (𝓝 0))
    (q : ℕ → M) (Φ : ℕ → EuclideanSpace ℝ (Fin n) → M)
    (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    {r : ℝ} (hr : 0 < r) (azm : r < 1 / 8)
    (hcenter : Tendsto
      (fun k => ((ac3 g₀ (Q k) (hQ k)).edist p (q k)).toReal)
      atTop (𝓝 1))
    (ads : ∀ k x, x ∈ Metric.closedBall 0 r →
      (ac3 g₀ (Q k) (hQ k)).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    (hdist : TendstoUniformlyOn
      (fun k (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
        ((ac3 g₀ (Q k) (hQ k)).edist (Φ k z.1) (Φ k z.2)).toReal)
      (fun z => (g.edist z.1 z.2).toReal) atTop
      (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r)) :
    let A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
    letI cSH : MetricSpace A :=
      MetricSpace.induced Subtype.val Subtype.val_injective g.toMetricSpace
    letI : PseudoEMetricSpace A :=
      @PseudoMetricSpace.toPseudoEMetricSpace A cSH.toPseudoMetricSpace
    letI := g₀.toMetricSpace
    let mK := g₀.a4u D₀ hc hsec p
    let L := fun k => 1 / Real.sqrt (Q k)
    ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧
      (∀ k, 0 < L (τ k)) ∧
      (∀ k (x : A), Φ (τ k) x ∈ bDd p (L (τ k)) (1 / 2) 2) ∧
      ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
        ∃ ψ : ℕ → A → a4v mK (1 / 2) 2,
          ∃ e : A → a4v mK (1 / 2) 2,
            (∀ k (x : A), a1S mK (L (τ k))
              ((1 / ((k : ℝ) + 1)) / 4) (Φ (τ k) x) (ψ k x)) ∧
            (∀ k (x y : bDd p (L (τ k)) (1 / 2) 2)
              (z w : a4v mK (1 / 2) 2),
              a1S mK (L (τ k)) ((1 / ((k : ℝ) + 1)) / 4) x z →
              a1S mK (L (τ k)) ((1 / ((k : ℝ) + 1)) / 4) y w →
              |(g₀.edist (x : M) (y : M)).toReal / L (τ k) - dist z w| <
                1 / ((k : ℝ) + 1)) ∧
            Isometry e ∧ TendstoUniformly ψ e (U : Filter ℕ) ∧
            ∀ z, (∀ ε > 0, ∀ᶠ k in atTop, ∃ x, dist (ψ k x) z < ε) → z ∈ range e := by
  classical
  let A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
  have hcompact : IsCompact A := isCompact_closedBall _ _
  have hxnorm (x : A) : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ r := by
    simpa only [A, Metric.mem_closedBall, dist_zero_right] using x.property
  let cSH : MetricSpace A := MetricSpace.induced Subtype.val Subtype.val_injective g.toMetricSpace
  let : PseudoEMetricSpace A :=
    @PseudoMetricSpace.toPseudoEMetricSpace A cSH.toPseudoMetricSpace
  let : CompactSpace A := isCompact_iff_compactSpace.mp hcompact
  let L := fun k => 1 / Real.sqrt (Q k)
  have jg : Tendsto (fun k => Real.sqrt (Q k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hQzero
  have hL : Tendsto L atTop atTop := by
    simpa only [L, one_div, Function.comp_def] using
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨jg, Eventually.of_forall (fun k => Real.sqrt_pos.2 (hQ k))⟩)
  have abK (k : ℕ) (x y : M) :
      (g₀.edist x y).toReal / L k =
        ((ac3 g₀ (Q k) (hQ k)).edist x y).toReal := by
    rw [beT, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    dsimp only [L]
    rw [div_div_eq_mul_div, div_one, mul_comm]
  have hrad : ∀ᶠ k in atTop, ∀ x : A,
      1 / 2 ≤ (g₀.edist p (Φ k x)).toReal / L k ∧
        (g₀.edist p (Φ k x)).toReal / L k ≤ 2 := by
    filter_upwards [hcenter.eventually (eventually_gt_nhds (by norm_num : (3 : ℝ) / 4 < 1)),
      hcenter.eventually_lt_const (by norm_num : (1 : ℝ) < 5 / 4)] with k gmz kK7 x
    rw [abK]
    have hxn := hxnorm x
    have cOc := congrArg ENNReal.toReal (ads k x x.property)
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at cOc
    let := (ac3 g₀ (Q k) (hQ k)).toMetricSpace
    have hl := dist_triangle p (Φ k x) (q k)
    have hu := dist_triangle p (q k) (Φ k x)
    rw [dist_comm (Φ k x) (q k)] at hl
    change ((ac3 g₀ (Q k) (hQ k)).edist p (q k)).toReal ≤
      ((ac3 g₀ (Q k) (hQ k)).edist p (Φ k x)).toReal +
      ((ac3 g₀ (Q k) (hQ k)).edist (q k) (Φ k x)).toReal at hl
    change ((ac3 g₀ (Q k) (hQ k)).edist p (Φ k x)).toReal ≤
      ((ac3 g₀ (Q k) (hQ k)).edist p (q k)).toReal +
      ((ac3 g₀ (Q k) (hQ k)).edist (q k) (Φ k x)).toReal at hu
    constructor <;> linarith
  have eMg : TendstoUniformly
      (fun k (z : A × A) => (g₀.edist (Φ k z.1) (Φ k z.2)).toReal / L k)
      (fun z => (g.edist z.1 z.2).toReal) atTop := by
    rw [Metric.tendstoUniformly_iff]
    rw [Metric.tendstoUniformlyOn_iff] at hdist
    intro ε hε
    filter_upwards [hdist ε hε] with k hk z
    simpa only [abK] using hk (z.1, z.2) ⟨z.1.property, z.2.property⟩
  exact g₀.wtM D₀ hc hsec p
    (by norm_num) (by norm_num) L hL (fun k (x : A) => Φ k x) hrad eMg
end PoincareMT.RiemannianMetric
universe u
namespace PoincareMT.bY
theorem wuu
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (hn : 1 ≤ n) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M)
    (hzero : ∀ C : ℝ, 0 < C → ∃ L : ℝ, ∀ x : M,
      L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C) :
    letI := (F.metric t₀).toMetricSpace
    ∀ η : awm p,
    let q := fun k : ℕ => ai6 η ((k : ℝ) + 1)
    let Q := fun k : ℕ => ((k : ℝ) + 1)⁻¹ ^ 2
    let hQ : ∀ k, 0 < Q k := fun k => by dsimp [Q]; positivity
    let hsec : (F.connection t₀).ahW := fun x v w =>
      (F.connection t₀).aLF
        x (yZ t₀ ht₀ x) v w
    let mK := (F.metric t₀).a4u
      (F.connection t₀) (hcomplete t₀ ht₀) hsec p
    ∃ S : ℝ, 0 < S ∧ S < 1 / 8 ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ L₀ : ℕ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
      let G := fun k => F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀
      (∀ k, (((G k).metric 0).edist p (q (σ k))).toReal = 1) ∧
      (∀ k s, s ≤ 0 → ∀ x ∈ ((G k).metric 0).ball (q (σ k)) (2 * S),
        ((G k).connection s).iQ x ≤ 5) ∧
      (∀ k, (Φ k).source = Metric.ball 0 S ∧
        (Φ k).target = ((G k).metric 0).ball (q (σ k)) S ∧ Φ k 0 = q (σ k) ∧
        (∀ v w, ((G k).metric 0).c7
          (extChartAt (𝓡 n) (q (σ k))).symm (extChartAt (𝓡 n) (q (σ k)) (q (σ k)))
            (L₀ k v) (L₀ k w) = inner ℝ v w) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) (q (σ k)) (Φ k w))
          (L₀ k).toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 S, ((G k).metric 0).og
          (fun t => Φ k (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 S}) ∧
        ∀ w ∈ Metric.ball 0 S,
          ((G k).metric 0).edist (q (σ k)) (Φ k w) = ENNReal.ofReal ‖w‖) ∧
      ∃ (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
        (D : aO g) (r : ℝ), 0 < r ∧ 2 * r < S ∧
        (∀ v w, g.inner 0 v w = inner ℝ v w) ∧
        (∀ m E, IsCompact E → E ⊆ Metric.closedBall 0 (2 * r) → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m (((G k).metric 0).c7 (Φ k)))
          (iteratedFDeriv ℝ m g.jd) atTop E) ∧
        TendstoUniformlyOn
          (fun k (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
            (((G k).metric 0).edist (Φ k z.1) (Φ k z.2)).toReal)
          (fun z => (g.edist z.1 z.2).toReal) atTop
          (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r) ∧
        ∃ C : ℝ≥0, ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
          LipschitzOnWith C f (Metric.closedBall 0 (2 * r)) ∧
          TendstoUniformlyOn
            (fun k x => (((G k).metric 0).edist p (Φ k x)).toReal ^ 2 / 2)
            f atTop (Metric.closedBall 0 (2 * r)) ∧ f 0 = 1 / 2 ∧
          (∀ x ∈ Metric.closedBall 0 (2 * r),
            0 < f x ∧ ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x ∧
              D.iQ x = 0 ∧
              (∀ v w : EuclideanSpace ℝ (Fin n), D.k8 f x v w = g.inner x v w) ∧
              g.inner x (D.gradient f x) (D.gradient f x) = 2 * f x) ∧
          let A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
          letI cSH : MetricSpace A :=
            MetricSpace.induced Subtype.val Subtype.val_injective g.toMetricSpace
          letI : PseudoEMetricSpace A :=
            @PseudoMetricSpace.toPseudoEMetricSpace A cSH.toPseudoMetricSpace
          let L := fun k => 1 / Real.sqrt (Q (σ k))
          ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧
            (∀ k, 0 < L (τ k)) ∧
            (∀ k (x : A), Φ (τ k) x ∈ bDd p (L (τ k)) (1 / 2) 2) ∧
            ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
              ∃ ψ : ℕ → A → a4v mK (1 / 2) 2,
                ∃ e : A → a4v mK (1 / 2) 2,
                  (∀ k (x : A), a1S mK (L (τ k))
                    ((1 / ((k : ℝ) + 1)) / 4) (Φ (τ k) x) (ψ k x)) ∧
                  (∀ k (x y : M),
                    x ∈ bDd p (L (τ k)) (1 / 2) 2 →
                    y ∈ bDd p (L (τ k)) (1 / 2) 2 →
                    ∀ z w : a4v mK (1 / 2) 2,
                    a1S mK (L (τ k)) ((1 / ((k : ℝ) + 1)) / 4) x z →
                    a1S mK (L (τ k)) ((1 / ((k : ℝ) + 1)) / 4) y w →
                    |((F.metric t₀).edist (x : M) (y : M)).toReal / L (τ k) - dist z w| <
                      1 / ((k : ℝ) + 1)) ∧
                  Isometry e ∧ TendstoUniformly ψ e (U : Filter ℕ) ∧
                  ∀ z, (∀ ε > 0, ∀ᶠ k in atTop, ∃ x, dist (ψ k x) z < ε) → z ∈ range e := by
  classical
  let := (F.metric t₀).toMetricSpace
  intro η
  let q := fun k : ℕ => ai6 η ((k : ℝ) + 1)
  let Q := fun k : ℕ => ((k : ℝ) + 1)⁻¹ ^ 2
  have hQ : ∀ k, 0 < Q k := fun k => by dsimp [Q]; positivity
  have hQzero : Tendsto Q atTop (𝓝 0) := by
    simpa only [Q, one_div, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0)).pow 2
  have yT (k : ℕ) : Real.sqrt (Q k) = ((k : ℝ) + 1)⁻¹ := by
    exact Real.sqrt_sq (by positivity)
  have hd (k : ℕ) : ((F.metric t₀).edist p (q k)).toReal = (k : ℝ) + 1 := by
    change dist p (ai6 η ((k : ℝ) + 1)) = (k : ℝ) + 1
    simpa only [b6D, zero_sub, abs_neg,
      abs_of_pos (by positivity : 0 < (k : ℝ) + 1)] using
        cm4           η (s := 0) (t := (k : ℝ) + 1) (by norm_num) (by positivity)
  have pkP (k : ℕ) :
      Real.sqrt (Q k) * ((F.metric t₀).edist p (q k)).toReal = 1 := by
    rw [yT, hd, inv_mul_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0)]
  have hcenter : Tendsto
      (fun k => Real.sqrt (Q k) * ((F.metric t₀).edist p (q k)).toReal)
      atTop (𝓝 1) := by
    simpa only [pkP] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  obtain ⟨S, hS, hSr, σ, hσ, L₀, Φ, _, jMw, kq, abp,
    g, D, r, hr, gDX, hnorm, qO, hdist, C, f, zO, aoS, hf0, oq⟩ :=
    F.wuI hC hcomplete yZ
      hK hbound hκ ark hn t₀ ht₀ p hzero Q hQ hQzero q hcenter
  have hsec : (F.connection t₀).ahW := by
    intro x v w
    exact (F.connection t₀).aLF
      x (yZ t₀ ht₀ x) v w
  refine ⟨S, hS, hSr, σ, hσ, L₀, Φ, ?_, kq, abp, g, D, r, hr, gDX,
    hnorm, qO, hdist, C, f, zO, aoS, hf0, oq, ?_⟩
  · intro k
    rw [evB]
    exact pkP (σ k)
  · have bdS : Tendsto
        (fun k => ((ac3 (F.metric t₀) (Q (σ k)) (hQ (σ k))).edist
          p (q (σ k))).toReal) atTop (𝓝 1) := by
      simpa only [cm0, zero_div, add_zero] using jMw
    have jMy : ∀ k x, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r →
        (ac3 (F.metric t₀) (Q (σ k)) (hQ (σ k))).edist
          (q (σ k)) (Φ k x) = ENNReal.ofReal ‖x‖ := by
      intro k x hx
      have hxS : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S :=
        Metric.closedBall_subset_ball (by linarith) hx
      simpa only [cm0, zero_div, add_zero] using
        (abp k).2.2.2.2.2.2 x hxS
    obtain ⟨τ, hτ, hL, hsource, U, hU, ψ, e, hrel, eSY, he, hlim, hcover⟩ :=
      (F.metric t₀).wu4
      (F.connection t₀) (hcomplete t₀ ht₀) hsec p
      (fun k => Q (σ k)) (fun k => hQ (σ k)) (hQzero.comp hσ.tendsto_atTop)
      (fun k => q (σ k)) (fun k => Φ k) g hr (by linarith)
      bdS jMy
      (by simpa only [cm0, zero_div, add_zero] using hdist)
    refine ⟨τ, hτ, hL, hsource, U, hU, ψ, e, hrel, ?_, he, hlim, hcover⟩
    intro k x y hx hy z w hxz hyw
    exact eSY k ⟨x, hx⟩ ⟨y, hy⟩ z w hxz hyw
end PoincareMT.bY
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
attribute [local instance] aK7 aK8 aK9
private theorem wxb
    {n : ℕ} {M : Type} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J : Set ℝ} (hC : ai0.{u}) (F : bY n M J)
    (t : ℝ) (p : M) (hop : (F.connection t).aaO p)
    (aBm : 0 < (F.connection t).iQ p) :
    0 < (F.connection t).aF p := by
  let : Qd (Qa ℝ (Fin n)) (ULift.{u} M) :=
    Poincare.Manifold.aMS _ M
  let : Qe (𝓡 n) ∞ (ULift.{u} M) :=
    Poincare.Manifold.aTa (𝓡 n) M
  let H : bY n (ULift.{u} M) J := F.ulift
  have hD := hC.acO n (ULift.{u} M) (H.metric t) (H.connection t)
  have hbound := (H.connection t).b1X hD
    (ULift.up.{u} p) ((F.cAl t (ULift.up.{u} p)).mpr hop)
  simp only [H, F.b0V, F.bWR] at hbound
  by_contra! h
  exact (not_lt_of_ge (hbound.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h))) aBm
set_option maxHeartbeats 800000 in
theorem plr
    {m : ℕ} (hm : 0 < m) {M : Type u}
    [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [NoncompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]
    (hC : ai0.{u}) (F : bY (m + 1) M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ (m + 1)) ≤
        (F.metric t).e6 ((F.metric t).ball x r))
    {t₀ t₁ : ℝ} (ht₀ : t₀ < 0) (ht₁ : t₁ ≤ 0) (fkN : t₀ ≤ t₁)
    (p : M) (z9 : 0 < (F.metric t₁).aEt p)
    (aFo : ¬ BddAbove (range (fun x =>
      ((F.metric t₀).edist p x).toReal ^ 2 * (F.connection t₀).aF x))) :
    ∃ C : d5.{0} (m + 1), ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ cBE : bY (m + 1) C.carrier (Iio δ), ∃ base : C.carrier,
        (∀ t ∈ Iio δ, C.aio (cBE.metric t)) ∧
        (∀ t ∈ Iio δ, ∀ x, (cBE.connection t).aaO x) ∧
        (∀ t ∈ Iio δ, ∀ x,
          (cBE.connection t).iQ x ≤ 4 * (((m + 1 : ℕ) : ℝ)) ^ 2) ∧
        0 < (cBE.connection 0).aF base ∧
        0 < (cBE.metric 0).aEt base ∧
        (letI := C.aTE (cBE.metric 0)
         ∃ γ : ℝ → C.carrier, Isometry γ ∧ γ 0 = base) := by
  obtain ⟨q, r, hQ, adh, hd, _, hL, hdQ, hratio, _, _, _, _, _, _, _,
      ν, _, _, δ, hδ, aBe, G, azO, aBm, buS, dTv⟩ :=
    wxc hm hC F
      hcomplete yZ hK hbound hκ ark t₀ ht₀ p aFo
  let Q := fun i => (F.connection t₀).aF (q i)
  have w8 := wxd hC hm F
    hcomplete yZ hK hbound t₀ ht₀ p q r Q
    (fun i => (adh i).1) hQ (fun i => (adh i).2.1)
    hd hdQ hL hratio hδ G (azO 0 hδ)
  have gDD := wxe hm hC F
    hcomplete yZ hK hbound ht₀ ht₁ fkN p z9 q Q hQ hδ G
    (azO 0 hδ)
  have hscalar := wxb hC G.m4 0 G.base
    (dTv 0 hδ G.base) aBm
  exact ⟨G.f9, δ, hδ, aBe, G.m4, G.base,
    azO, dTv, buS, hscalar, gDD, w8⟩
theorem wpF
    {M : Type u} [Qb M] [T3Space M] [SecondCountableTopology M]
    [Qj M] [NoncompactSpace M] [Qm M] [Qq M]
    [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
    (hC : ai0.{u}) (F : bY 2 M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ 2) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    {t₀ t₁ : ℝ} (ht₀ : t₀ < 0) (ht₁ : t₁ ≤ 0) (fkN : t₀ ≤ t₁)
    (p : M) (z9 : 0 < (F.metric t₁).aEt p)
    (aFo : ¬ BddAbove (range (fun x =>
      ((F.metric t₀).edist p x).toReal ^ 2 * (F.connection t₀).aF x))) :
    False := by
  obtain ⟨C, δ, hδ, _, cBE, base, hc, hop, _, hscalar, _, w8⟩ :=
    plr
      (m := 1) (by norm_num) hC F hcomplete yZ hK hbound hκ ark
      ht₀ ht₁ fkN p z9 aFo
  let : Qj C.carrier := connectedSpace_iff_univ.mpr C.connected
  let := C.aTE (cBE.metric 0)
  obtain ⟨γ, hγ, _⟩ := w8
  apply cBE.wxf hC 0 (hc 0 hδ)
    (hop 0 hδ) ⟨base, hscalar⟩ γ
  intro s t
  change edist (γ s) (γ t) = ENNReal.ofReal |s - t|
  rw [hγ.edist_eq, edist_dist, Real.dist_eq]
end PoincareMT.bY
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] aK7 aK8 aK9
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t3Space d5.abd
theorem wpe
    {m : ℕ} (hC : kD.{u}) (hm : 0 < m)
    (M : ℕ → Type u) [∀ k, Qb (M k)] [∀ k, Qm (M k)]
    [∀ k, Qq (M k)] [∀ k, T3Space (M k)] [∀ k, SecondCountableTopology (M k)]
    [∀ k, Qd (Qa ℝ (Fin (m + 1))) (M k)]
    [∀ k, Qe (𝓡 (m + 1)) ∞ (M k)]
    (J : ℕ → Set ℝ) (F : ∀ k, bY (m + 1) (M k) (J k))
    (p : ∀ k, M k) (Q τ A L : ℕ → ℝ)
    (hQ : ∀ k, 0 < Q k) (hA : Tendsto A atTop atTop) (hL : Tendsto L atTop atTop)
    (hJ : ∀ k, Icc (τ k + (-A k) / Q k) (τ k) ⊆ interior (J k))
    (hcomplete : ∀ k, ∀ t ∈ Icc (τ k + (-A k) / Q k) (τ k),
      mC ((F k).metric t))
    (yZ : ∀ k, ∀ t ∈ Icc (τ k + (-A k) / Q k) (τ k),
      ∀ x : M k, ((F k).connection t).aaO x)
    (hscalar : ∀ k, ∀ t ∈ Icc (τ k + (-A k) / Q k) (τ k),
      ∀ x ∈ ((F k).metric (τ k)).ball (p k) (L k / Real.sqrt (Q k)),
        ((F k).connection t).aF x ≤ 4 * Q k)
    (aC5 : ∀ k, ((F k).connection (τ k)).aF (p k) = Q k)
    {ν : ℝ} (hν : 0 < ν)
    (cs0 : ∀ r : ℝ, 0 < r → ∃ᶠ k in atTop,
      ENNReal.ofReal (ν * (r / Real.sqrt (Q k)) ^ (m + 1)) ≤
        ((F k).metric (τ k)).e6
          (((F k).metric (τ k)).ball (p k) (r / Real.sqrt (Q k)))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ G : al3
        (fun k => (gDF (n := m + 1) (p (σ k))).shrink)
        (fun k t => (((F (σ k)).fTz (Q (σ k)) (hQ (σ k)) (τ (σ k))).baq
          (p (σ k))).shrink.metric (t - δ))
        (fun k => equivShrink (gDF (n := m + 1) (p (σ k))).carrier
          (jLW (n := m + 1) (p (σ k)))) δ,
        (∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t)) ∧
        (0 < (G.m4.connection 0).iQ G.base ∧
         (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
           (G.m4.connection t).iQ x ≤
             ((m + 1 : ℕ) : ℝ) ^ 2 * 4) ∧
         (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
           (G.m4.connection t).aaO x)) ∧
        (∀ r : ℝ, 0 < r → ENNReal.ofReal ((ν / 2 ^ (m + 1)) * r ^ (m + 1)) ≤
          (G.m4.metric 0).e6 ((G.m4.metric 0).ball G.base r)) := by
  have htime (k : ℕ) (s : ℝ) (hs : s ∈ Icc (-A k) 0) :
      τ k + s / Q k ∈ Icc (τ k + (-A k) / Q k) (τ k) := by
    constructor
    · exact _root_.add_le_add le_rfl (div_le_div_of_nonneg_right hs.1 (hQ k).le)
    · simpa using _root_.add_le_add (le_refl (τ k))
        (div_le_div_of_nonneg_right hs.2 (hQ k).le)
  apply wpl (ν := ν)
    hC hm M (fun k => (fun s : ℝ => τ k + s / Q k) ⁻¹' J k)
    (fun k => (F k).fTz (Q k) (hQ k) (τ k)) p A L hA hL
    (fun k => (F k).woQ (hQ k) (hJ k))
    (fun k s hs => cj3 _ (Q k) (hQ k)
      (hcomplete k _ (htime k s hs)))
    (fun k s hs x => jL1 _ _ (Q k) (hQ k) x
      (yZ k _ (htime k s hs) x))
    (fun k => (F k).woS
      (Q k) (hQ k) (τ k) (-A k) (L k) (p k) (hscalar k))
    (fun k => (F k).woR
      (Q k) (hQ k) (τ k) (p k) (aC5 k)) hν
  intro r hr
  apply (cs0 r hr).mono
  intro k hk
  exact (F k).wpc
    (Q k) (hQ k) (τ k) (p k) r ν hk
end PoincareMT.bY
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] aK7 aK8 aK9
set_option maxHeartbeats 1000000 in
theorem zgQ
    {m : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]
    (hC : kD.{u}) (hm : 0 < m)
    (F : bY (m + 1) M (Iio 0))
    (hcomplete : ∀ t < 0, mC (F.metric t))
    (yZ : ∀ t < 0, ∀ x, (F.connection t).aaO x)
    (dpv : ∀ x, MonotoneOn (fun t => (F.connection t).aF x) (Iio 0))
    (t₀ : ℝ) (ht₀ : t₀ < 0) (p : M) (q : ℕ → M) (r Q : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hQ : ∀ i, 0 < Q i)
    (hscalar : ∀ i, ∀ x ∈ (F.metric t₀).ball (q i) (r i),
      (F.connection t₀).aF x ≤ 4 * Q i)
    (dTF : Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal) atTop atTop)
    (dDU : Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal * Real.sqrt (Q i))
      atTop atTop)
    (dpw : Tendsto (fun i => r i * Real.sqrt (Q i)) atTop atTop)
    (cQ : Tendsto (fun i => r i / ((F.metric t₀).edist p (q i)).toReal) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ)
    (G : al3
      (fun _ => (d5.btL (m + 1) M).shrink)
      (fun i t => (F.cCS (Q i) (hQ i) t₀).shrink.metric (t - δ))
      (fun i => equivShrink M (q i)) δ)
    (azO : G.f9.aio (G.m4.metric 0)) :
    letI := G.f9.aTE (G.m4.metric 0)
    ∃ gamma : ℝ → G.f9.carrier, Isometry gamma ∧ gamma 0 = G.base := by
  let H := fun i => F.cCS (Q i) (hQ i) t₀
  let L := fun i => r i * Real.sqrt (Q i)
  have htime (i : ℕ) (s : ℝ) (hs : s ≤ 0) : t₀ + s / Q i < 0 :=
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (hQ i).le)).trans_lt ht₀
  have ko (i : ℕ) (a : ℝ) : Icc a 0 ⊆ interior (Iio (-t₀ * Q i)) := by
    rw [isOpen_Iio.interior_eq]
    intro s hs
    exact hs.2.trans_lt (mul_pos (neg_pos.mpr ht₀) (hQ i))
  have hcH (i : ℕ) (s : ℝ) (hs : s ≤ 0) : mC ((H i).metric s) := by
    exact F.dDO _ _ _ _ _ _ _ (hcomplete _ (htime i s hs))
  have hoH (i : ℕ) (s : ℝ) (hs : s ≤ 0) (x : M) :
      ((H i).connection s).aaO x := by
    exact F.cJk _ _ _ _ _ _ _ _
      (yZ _ (htime i s hs) x)
  have b88 (i : ℕ) : (H i).metric 0 = ac3 (F.metric t₀) (Q i) (hQ i) := by
    change ac3 (F.metric (t₀ + 0 / Q i)) (Q i) (hQ i) = _
    rw [zero_div, add_zero]
  have hball (i : ℕ) : ((H i).metric 0).ball (q i) (L i) =
      (F.metric t₀).ball (q i) (r i) := by
    rw [b88, cJj]
    dsimp only [L]
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (hQ i)).ne']
  have dpr (i : ℕ) (s : ℝ) (hs : s ≤ 0) (x : M)
      (hx : x ∈ ((H i).metric 0).ball (q i) (L i)) :
      ((H i).connection s).aF x ≤ 4 := by
    have hst : t₀ + s / Q i ≤ t₀ :=
      add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (hQ i).le)
    have h := ((dpv x) (hst.trans_lt ht₀) ht₀ hst).trans
        (hscalar i x ((hball i) ▸ hx))
    dsimp only [H, cCS]
    rw [dDK]
    calc
      _ ≤ (Q i)⁻¹ * (4 * Q i) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hQ i).le)
      _ = 4 := by field_simp [(hQ i).ne']
  have m5 (i : ℕ) (s : ℝ) (hs : s ≤ 0) (x : M)
      (v : TangentSpace (𝓡 (m + 1)) x) : 0 ≤ ((H i).connection s).e4 x v v :=
    (((H i).connection s).aH9
      (hC.acO (m + 1) M ((H i).metric s) ((H i).connection s))
      x (hoH i s hs x) v).1
  have j4 (i : ℕ) (s : ℝ) (hs : s ∈ Icc (-δ) 0) (x : M)
      (hx : x ∈ ((H i).metric 0).ball (q i) (L i)) (v : TangentSpace (𝓡 (m + 1)) x) :
      ((H i).connection s).e4 x v v ≤ 4 * ((H i).metric s).inner x v v := by
    have hn : 0 ≤ ((H i).metric s).inner x v v := by
      let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + 1)) : M → Type _) :=
        ⟨((H i).metric s).toRiemannianMetric⟩
      exact @real_inner_self_nonneg (TangentSpace (𝓡 (m + 1)) x) _ _ v
    exact ((((H i).connection s).aH9
      (hC.acO (m + 1) M ((H i).metric s) ((H i).connection s))
      x (hoH i s hs.2 x) v).2).trans
        (mul_le_mul_of_nonneg_right (dpr i s hs.2 x hx) hn)
  have hsec : (F.connection t₀).ahW := by
    intro x v w
    exact (F.connection t₀).aLF
      x (yZ t₀ ht₀ x) v w
  obtain ⟨σ, hσ, s, minus, plus, hs, _, hstop, hbase, aec, aeB, hangle⟩ :=
    (F.metric t₀).jMN (F.connection t₀)
      (hcomplete t₀ ht₀) hsec p (fun i => q (G.subsequence i))
      (fun i => r (G.subsequence i)) (fun i => Q (G.subsequence i))
      (fun i => hr (G.subsequence i)) (fun i => hQ (G.subsequence i))
      (dTF.comp G.ahP.tendsto_atTop)
      (dDU.comp G.ahP.tendsto_atTop)
      (dpw.comp G.ahP.tendsto_atTop)
      (cQ.comp G.ahP.tendsto_atTop)
      (K := 4 * Real.exp (4 * δ)) (by positivity)
  apply plp hC hm
    (fun i => Iio (-t₀ * Q i)) H hδ (Λ := 4) (by norm_num) (scale := 1) (by norm_num)
    (fun i a => (ko i a).trans interior_subset) (fun i => ko i (-δ))
    (fun i t ht => hcH i t ht.2) (fun i t ht => m5 i t ht.2) q L j4 G azO
    σ hσ s (fun i => (hs i).1) (fun i => (hs i).2) minus plus
    (fun i => s i / 2) (fun i => s i / 2)
    (fun i => half_pos (hs i).1) (fun i => half_pos (hs i).1)
    (fun i => (hbase i).1) (fun i => (hbase i).2.1)
  · intro i a ha b hb
    rw [b88]
    exact aec i a ha b hb
  · intro i a ha b hb
    rw [b88]
    exact aeB i a ha b hb
  · intro i
    rw [b88]
    exact (hbase i).2.2.1
  · intro i
    rw [b88]
    exact (hbase i).2.2.2
  · exact hstop
  · exact hstop
  · simpa only [b88] using hangle
  · intro i α β A B hA hB hα0 hβ0 hα hβ
    let j := G.subsequence (σ i)
    have lJe : ((H j).connection (-δ)).ahW := by
      intro x v w
      exact ((H j).connection (-δ)).aLF
        x (hoH j (-δ) (by linarith) x) v w
    apply ((H j).metric (-δ)).evA
      ((H j).connection (-δ)) (hcH j (-δ) (by linarith)) lJe hA hB hα0 hβ0
    · intro a ha b hb
      rw [← ENNReal.ofReal_toReal (((H j).metric (-δ)).edist_ne_top _ _), hα a ha b hb]
    · intro a ha b hb
      rw [← ENNReal.ofReal_toReal (((H j).metric (-δ)).edist_ne_top _ _), hβ a ha b hb]
end PoincareMT.bY
end
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qm M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
namespace bY
attribute [local instance] aK7 aK8 aK9
  bZx bZy bsl
omit [T2Space M] [Qj M] in
theorem qic {J : Set ℝ} (F : bY n M J)
    (t : ℝ) {κ : ℝ} (hκ : a9p (F.metric t) (F.connection t) κ) :
    a9p (F.shrink.metric t) (F.shrink.connection t) κ := by
  refine ⟨hκ.1, fun p r hr hbound => ?_⟩
  rw [auP, F.eOf,
    ← auP]
  apply hκ.2 ((equivShrink M).symm p) r hr
  intro q hq
  have hmem : equivShrink M q ∈ (F.shrink.metric t).ball p r := by
    simpa only [RiemannianMetric.ball, mem_ofPred_eq, F.cj6,
      Equiv.symm_apply_apply] using hq
  simpa only [F.cQ5, Equiv.symm_apply_apply] using
    hbound (equivShrink M q) hmem
end bY
variable {N : Type u} [Qb N]
  [Qd (Qa ℝ (Fin 3)) N] [Qe (𝓡 3) ∞ N]
  [Qm N] [Qq N] [T2Space N] [T3Space N]
  [SecondCountableTopology N] [Qj N]
namespace apL
variable {S : akq 3 N} (G : apL S)
theorem zei (t : ℝ) (ht : t ≤ 0) :
    a9p (G.amX.metric t)
      (G.amX.connection t) S.kappa := by
  obtain ⟨E⟩ := G.ccu (t + -1) (by linarith)
  exact E.mmC (abs_pos.mpr (by linarith)) S.connection
    (G.flow.connection (t + -1)) S.dFW
end apL
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.je
open Proofs.je
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
theorem xBF
    {gamma beta lambda bound : ℝ} (kN : 0 ≤ gamma)
    (aam : 0 < beta) (j4 : beta ≤ 301 / 300)
    (jG : 1 - 4 * gamma ≤ beta) (aaY : 0 ≤ lambda)
    (jg : beta * lambda ^ 2 = 1)
    (hcenter : (beta - 1) ^ 2 ≤ (16 / 5 : ℝ) ^ 2 * bound)
    (c : ℝ) (B : e8 → V →L[ℝ] V →L[ℝ] ℝ)
    (hB : akJ gamma (fun z v w => B z v w))
    (m : ℕ) (horder : (m : ℝ) * gamma ≤ 1 / 6)
    (z : e8)
    (hz : (ayO lambda c z).2 ∈ Ioo (-gamma⁻¹) gamma⁻¹)
    (hpoint : ah1 0 (fun z v w => B z v w) m
      (ayO lambda c z) ≤ bound) :
    ah1 0
        (fun z v w => beta * awJ lambda c
          (fun z v w => B z v w) z v w) m z ≤ 36 * bound := by
  let p : V := (chartAt E2 z.1 z.1, z.2)
  let T (j : ℕ) := abt 0 (chartAt E2 z.1)
    (fun z v w => beta * awJ lambda c
      (fun z v w => B z v w) z v w) j p
  let D (j : ℕ) := abt 0 (chartAt E2 z.1)
    (fun z v w => B z v w) j (aCj lambda c p)
  let W (j : ℕ) (a : Fin (2 + j) → Fin 3) :=
    beta * (∏ i, aNf lambda (a i)) * D j a
  let f (j : ℕ) := akP 0 (chartAt E2 z.1)
    (aCj lambda c p) (D j)
  let E := ah1 0 (fun z v w => B z v w) m
    (ayO lambda c z)
  have hp : aCj lambda c p ∈
      (chartAt E2 z.1).target ×ˢ Ioo (-gamma⁻¹) gamma⁻¹ :=
    ⟨(chartAt E2 z.1).map_source (mem_chart_source E2 z.1), hz⟩
  have hf0 (j : ℕ) : 0 ≤ f j :=
    lN.cl6 zero_lt_one z.1
      (ayO lambda c z).2 _
  have aiL (j : ℕ) :
      akP 0 (chartAt E2 z.1) p (W j) ≤
        beta ^ 2 * (max 1 lambda) ^ (2 * (2 + j)) * f j :=
    xBG aaY zero_lt_one beta z.1 z.2 (D j)
  have hzero : akP 0 (chartAt E2 z.1) p (T 0) ≤
      5 * (301 / 300 : ℝ) ^ 2 * f 0 + (5 / 2 : ℝ) * (beta - 1) ^ 2 := by
    have htri := lXD zero_lt_one z.1 z.2 (T 0) (W 0)
      (by norm_num : (0 : ℝ) < 4)
    have hdiff : (fun a => T 0 a - W 0 a) = fun a : Fin 2 → Fin 3 =>
        (beta - 1) * (ab6 0 (chartAt E2 z.1) p (a 0) (a 1) -
          c2Q 1 a) := by
      funext a
      have h := xBH beta lambda c 0 jg B z.1 p a
      change T 0 a = beta * cCq lambda c
        (abt 0 (chartAt E2 z.1) (fun z v w => B z v w) 0) p a + _ at h
      rw [h]
      dsimp only [W, D, cCq]
      ring
    rw [hdiff, xBI] at htri
    have hn := (aiL 0).trans (mul_le_mul_of_nonneg_right
      (xBJ aam.le j4 jg) (hf0 0))
    norm_num only at htri
    linarith only [htri, hn]
  have mo (j : ℕ) (hj : j + 1 ≤ m) :
      akP 0 (chartAt E2 z.1) p (T (j + 1)) ≤
        3 * f (j + 1) := by
    have heq : T (j + 1) = W (j + 1) := by
      funext a
      have h := xBK beta lambda c zero_lt_one B z.1
        ((chartAt E2 z.1).open_target.prod isOpen_Ioo) (hB z.1) j p hp a
      exact h.trans (by dsimp only [W, D, cCq]; ring)
    rw [heq]
    have hcast : ((j + 1 : ℕ) : ℝ) * gamma ≤ 1 / 6 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) kN).trans horder
    have xg := xBL aam j4 jG aaY
      jg (j + 1) hcast
    have ikO : beta ^ 2 * (max 1 lambda) ^ (2 * (2 + (j + 1))) ≤ 3 := by
      simpa only [Nat.add_comm] using xg
    exact (aiL (j + 1)).trans
      (mul_le_mul_of_nonneg_right ikO (hf0 (j + 1)))
  have hbound (j : ℕ) (hj : j ≤ m) :
      akP 0 (chartAt E2 z.1) p (T j) ≤ 3 * f j +
        (if j = 0 then (5 * (301 / 300 : ℝ) ^ 2 - 3) * f 0 +
          (5 / 2 : ℝ) * (beta - 1) ^ 2 else 0) := by
    cases j with
    | zero => simp only [if_true]; linarith only [hzero]
    | succ j => simpa only [Nat.succ_ne_zero, if_false, add_zero] using mo j hj
  have hsum := Finset.sum_le_sum (s := Finset.range (m + 1))
    (fun j hj => hbound j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have kL : ah1 0
      (fun z v w => beta * awJ lambda c
        (fun z v w => B z v w) z v w) m z ≤
        5 * (301 / 300 : ℝ) ^ 2 * f 0 + (5 / 2 : ℝ) * (beta - 1) ^ 2 + 3 * (E - f 0) := by
    apply hsum.trans_eq
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.succ_pos, if_true]
    change 3 * E + ((5 * (301 / 300 : ℝ) ^ 2 - 3) * f 0 +
      (5 / 2 : ℝ) * (beta - 1) ^ 2) = _
    ring
  have hE0 : f 0 ≤ E :=
    lN.fWi zero_lt_one (fun z v w => B z v w)
      (ayO lambda c z) (Nat.zero_le m)
  exact kL.trans (xBM (hf0 0) hE0 hpoint hcenter)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
private theorem pJY {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (cQ : epsilon ≤ 1 / 2) : 2 ≤ ⌊epsilon⁻¹⌋₊ := by
  apply Nat.le_floor
  change (2 : ℝ) ≤ epsilon⁻¹
  rw [← one_div, le_div_iff₀ hepsilon]
  linarith only [cQ]
theorem xAU
    {epsilon u : ℝ} (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 1200)
    (hu : u ≤ 0) (B : abl)
    (lZ : acF epsilon u B)
    (g1 : RiemannianMetric 3 E) (D1 : aO g1)
    (D0 : aO (lN.ayN u (by linarith)))
    (q : aZ) {U : Set E} (hU : IsOpen U)
    (hcoeff : ∀ x ∈ U, ∀ i j : Fin 3,
      g1.inner x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh B (chartAt E2 q) (lN.wP x) i j)
    (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (hx : lN.wP.symm (0, s) ∈ U) :
    let g0 := lN.ayN u (by linarith)
    let H : r6 3 E 2 := fun y v =>
      g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)
    let x := lN.wP.symm (0, s)
    |D1.aF x - 1 / (1 - u)| ≤
      (3 / 4 : ℝ) * g0.acp H x +
        (1 / 50 : ℝ) * g0.acp (D0.j7 H) x +
        (31 / 10 : ℝ) * g0.acp
          (D0.j7 (D0.j7 H)) x := by
  have horder := pJY hepsilon (by linarith only [cQ])
  have hbound := jT4 hepsilon (by linarith : u < 1)
    B lZ g1 D0 q hU hcoeff s hs hx
  have h := xzq D0 D1 _
    (iu3 u (by linarith) D0 q s)
    (pJZ u hu D0 q s)
    ((hbound 0 (by omega)).trans cQ) ((hbound 1 (by omega)).trans cQ)
  simpa only [lN.jQ8 u (by linarith) D0 q s] using h
theorem lXC
    {epsilon u : ℝ} (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 200)
    (hu : u ≤ 0) (B : abl)
    (lZ : acF epsilon u B)
    (g1 : RiemannianMetric 3 E) (D1 : aO g1)
    (D0 : aO (lN.ayN u (by linarith)))
    (q : aZ) {U : Set E} (hU : IsOpen U)
    (hcoeff : ∀ x ∈ U, ∀ i j : Fin 3,
      g1.inner x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh B (chartAt E2 q) (lN.wP x) i j)
    (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (hx : lN.wP.symm (0, s) ∈ U) :
    |D1.aF (lN.wP.symm (0, s)) - 1 / (1 - u)| ≤
      (16 / 5 : ℝ) * epsilon := by
  have horder := pJY hepsilon (by linarith only [cQ])
  have hbound := jT4 hepsilon (by linarith : u < 1)
    B lZ g1 D0 q hU hcoeff s hs hx
  have h := xCt D0 D1 _
    (iu3 u (by linarith) D0 q s)
    (pJZ u hu D0 q s)
    ((hbound 0 (by omega)).trans cQ) ((hbound 1 (by omega)).trans cQ)
  have zQ := pJv u (by linarith) B g1 D0 q
    hU hcoeff s hx ⌊epsilon⁻¹⌋₊ horder
  obtain ⟨bound, hbound, nQ⟩ := lZ.2
  have ajC := zQ.trans ((nQ (q, s) hs).trans hbound.le)
  have hfinal := h.trans (pJw hepsilon.le ajC)
  simpa only [lN.jQ8 u (by linarith) D0 q s] using hfinal
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
open M36 rH M45
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem pIa {epsilon t : ℝ}
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 200)
    (ht : t ∈ Icc (-1 : ℝ) 0) {B : abl}
    (hB : acF epsilon t B) (z : e8)
    (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) (v : E) :
    (41 / 50 : ℝ) * ‖v‖ ^ 2 ≤ amj B z.1 z.2 0 v v ∧
      amj B z.1 z.2 0 v v ≤ (209 / 50 : ℝ) * ‖v‖ ^ 2 := by
  have hsplit := congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A v v)
    dcO
  change aTI v v + ahr v * ahr v =
    inner ℝ v v at hsplit
  rw [real_inner_self_eq_norm_sq] at hsplit
  have hH : 0 ≤ aTI v v := by
    rw [cuM]
    exact real_inner_self_nonneg
  have oq : ‖v‖ ^ 2 ≤ apG t 0 v v ∧
      apG t 0 v v ≤ 4 * ‖v‖ ^ 2 := by
    rw [eTK]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    have htime : 2 * (1 - t) ≤ 4 := by linarith [ht.1]
    constructor
    · nlinarith [ht.2]
    · nlinarith [mul_le_mul_of_nonneg_right htime hH,
        sq_nonneg (ahr v)]
  have zL : |amj B z.1 z.2 0 v v -
      apG t 0 v v| ≤ 36 * epsilon * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖amj B z.1 z.2 0 - apG t 0‖ *
          ‖v‖ * ‖v‖ :=
        (amj B z.1 z.2 0 - apG t 0).le_opNorm₂ v v
      _ ≤ (36 * epsilon) * ‖v‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (lXA hepsilon ht hB z hz) (norm_nonneg _))
          (norm_nonneg _)
      _ = _ := by ring
  have yJ : 36 * epsilon * ‖v‖ ^ 2 ≤ (9 / 50 : ℝ) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖v‖)
  constructor <;> linarith [(abs_le.mp zL).1, (abs_le.mp zL).2, oq.1, oq.2]
theorem xw8
    {M : Type u} [Qb M] [Qd E M] [Qe (𝓡 3) ∞ M]
    {g0 : RiemannianMetric 3 M} (N : d9 g0) (cQ : N.epsilon ≤ 1 / 200)
    (g : RiemannianMetric 3 M) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0)
    (lZ : acF N.epsilon t
      (fun z v w => (N.scale⁻¹ ^ 2) * oP g N.cO z v w))
    (x : M) (hx : x ∈ N.carrier) (v : Ql (𝓡 3) x) :
    g.inner x v v ≤ (23 / 10 : ℝ) ^ 2 * g0.inner x v v := by
  let Q := N.scale⁻¹ ^ 2
  have hQ : 0 < Q := pow_pos (inv_pos.mpr N.iO) 2
  let z := N.dD x
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 x hx).2
  let f := aku N z.1 z.2
  have hzero : (0 : E) ∈ aL0 N z.2 := bmU N hz
  have hcoeff := fXv N g hQ z.1 z.2 hzero
  have hcoeff0 := fXv N g0 hQ z.1 z.2 hzero
  have hold : acF N.epsilon 0
      (fun z v w => Q * oP g0 N.cO z v w) :=
    N.aj0.close
  have hlocal (w : E) :
      g.inner (f 0) (mfderiv (𝓡 3) (𝓡 3) f 0 w) (mfderiv (𝓡 3) (𝓡 3) f 0 w) ≤
        (23 / 10 : ℝ) ^ 2 * g0.inner (f 0) (mfderiv (𝓡 3) (𝓡 3) f 0 w)
          (mfderiv (𝓡 3) (𝓡 3) f 0 w) := by
    have hu := (pIa
      N.epsilon_pos cQ ht lZ z hz w).2
    have hl := (pIa N.epsilon_pos cQ
      (show (0 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num) hold z hz w).1
    rw [← hcoeff] at hu
    rw [← hcoeff0] at hl
    change Q * g.inner (f 0) (mfderiv (𝓡 3) (𝓡 3) f 0 w)
      (mfderiv (𝓡 3) (𝓡 3) f 0 w) ≤ (209 / 50 : ℝ) * ‖w‖ ^ 2 at hu
    change (41 / 50 : ℝ) * ‖w‖ ^ 2 ≤ Q * g0.inner (f 0)
      (mfderiv (𝓡 3) (𝓡 3) f 0 w) (mfderiv (𝓡 3) (𝓡 3) f 0 w) at hl
    apply (mul_le_mul_iff_right₀ hQ).mp
    nlinarith only [hu, hl, sq_nonneg ‖w‖]
  have hfzero : f 0 = x := by
    rw [show f 0 = N.cO (z.1, z.2) from cJg N z.1 z.2]
    exact bk7 N hx
  obtain ⟨e, he⟩ := chv N z.1 z.2 hzero
  have hsur : Function.Surjective (mfderiv (𝓡 3) (𝓡 3) f 0) := by
    rw [← he]
    exact e.surjective
  obtain ⟨w, hw⟩ := hsur v
  calc
    g.inner x v v = g.inner (f 0) v v :=
      (congrArg (fun y : M => g.inner y v v) hfzero).symm
    _ ≤ (23 / 10 : ℝ) ^ 2 * g0.inner (f 0) v v := by simpa only [hw] using hlocal w
    _ = (23 / 10 : ℝ) ^ 2 * g0.inner x v v :=
      congrArg (fun y : M => (23 / 10 : ℝ) ^ 2 * g0.inner y v v) hfzero
theorem xvL
    {M : Type u} [Qb M] [Qd E M] [Qe (𝓡 3) ∞ M]
    {J : Set ℝ} (G : bY 3 M J) (T : ℝ)
    (N : d9 (G.metric T)) (cQ : N.epsilon ≤ 1 / 200)
    (lB : ∀ s ∈ Icc (-1 : ℝ) 0, T + s / (N.scale⁻¹ ^ 2) ∈ J)
    (acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun s z v w => (N.scale⁻¹ ^ 2) * oP
        (G.metric (T + s / (N.scale⁻¹ ^ 2))) N.cO z v w))
    (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) (x : M) (hx : x ∈ N.carrier)
    (v : Ql (𝓡 3) x) :
    (G.metric (T + s / (N.scale⁻¹ ^ 2))).inner x v v ≤
      (23 / 10 : ℝ) ^ 2 * (G.metric T).inner x v v := by
  have hstrict (a : ℝ) (ha : a ∈ Ioc (-1 : ℝ) 0) :
      (G.metric (T + a / (N.scale⁻¹ ^ 2))).inner x v v ≤
        (23 / 10 : ℝ) ^ 2 * (G.metric T).inner x v v :=
    xw8 N cQ _ ⟨ha.1.le, ha.2⟩ (acg.fVC ha) x hx v
  have d7 : Qi (fun t : ℝ => (G.metric t).inner x v v) J :=
    fun t ht => (G.equation t ht x v v).continuousWithinAt
  have hcont : Qi
      (fun a : ℝ => (G.metric (T + a / (N.scale⁻¹ ^ 2))).inner x v v)
      (Icc (-1 : ℝ) 0) := d7.comp (by fun_prop) lB
  have hclosure : closure (Ioc (-1 : ℝ) 0) = Icc (-1 : ℝ) 0 :=
    closure_Ioc (by norm_num)
  exact le_on_closure hstrict (hclosure.symm ▸ hcont) continuousOn_const
    (hclosure.symm ▸ hs)
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xwI (P : alX.{u}) {c : ℝ}
    (hc : 0 < c) :
    ∃ azj aIQ : ℝ, 1 / 2 < azj ∧ azj < aIQ ∧ aIQ < 1 ∧
      ∀ {F : kW.{u}} (O : adG F) {epsilon : ℝ},
      ∀ (N : bfY F O.H epsilon), epsilon ≤ 1 / 200 →
      ∀ (U : TopologicalSpace.Opens (F.slice O.H).carrier),
        (U : Set (F.slice O.H).carrier) = N.b9.carrier →
      ∀ E : rJ F (F.slice O.H) O.H 1
          (Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) U,
        (∀ hs x, x ∈ U → HEq (E.forward 0 hs x) x) →
        (∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
          (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0),
          ∀ x ∈ U,
            HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x)) →
        let a := -(N.b9.scale⁻¹ ^ 2)⁻¹
        let ha : a ∈ Icc a 0 :=
          ⟨le_rfl, neg_nonpos.mpr (inv_pos.mpr N.cylinder.iO).le⟩
        let t := O.H + a / 1
        ∀ (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
        ∀ (i : Fin (F.event t hT).w6) (contact : U),
          E.forward a ha contact.val ∈ ((F.event t hT).caps i).carrier →
        ∀ A eta : ℝ, F.n5.s9.radius + 5 < A →
          (∀ (J : Set ℝ) (V : Set (F.slice t).carrier)
            (d : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J V)
            (initial : asT F t hT i A),
            atT F O.anT A eta d initial.chart →
            ∀ (s : ℝ) (hs : s ∈ J), s ≤ aIQ →
            ∀ z ∈ F.n5.metric.ball 0 A,
              c / (2 * (1 - s) * (F.parameters.h t) ^ 2) ≤
                (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
                  (d.forward s hs (initial.chart z))) →
          bJn F O t hT i A eta aIQ →
          (N.b9.scale⁻¹ ^ 2)⁻¹ < azj * (F.parameters.h t) ^ 2 ∧
            1 < azj * ((N.b9.scale⁻¹ ^ 2) * (F.parameters.h t) ^ 2) := by
  obtain ⟨D, hD, hscalar⟩ := pHA P
  obtain ⟨azj, aIQ, ht1, bA2, ht2, _hsigma, _hsigma1, apU⟩ :=
    PoincareMT.je.lX1 hc zero_le_one hD.le
  refine ⟨azj, aIQ, ht1, bA2, ht2, ?_⟩
  intro F O epsilon N cQ U hU E agZ hagree
  dsimp only
  intro hT hn i contact kS A eta hA hbound aSc
  let Q := N.b9.scale⁻¹ ^ 2
  have hQ : 0 < Q := N.cylinder.iO
  have ha : -Q⁻¹ < (0 : ℝ) := neg_neg_of_pos (inv_pos.mpr hQ)
  have ivr : 2 * Q⁻¹ * (D * Q) < c / (2 * (1 - (2 * azj - 1))) := by
    calc
      _ = 2 * 1 * D := by field_simp [hQ.ne']
      _ < _ := apU
  have bFM (s : ℝ) (hs : s ∈ Icc (-Q⁻¹) 0) :
      (F.connection (O.H + s / 1)).aF (E.forward s hs contact.val) ≤
        (D * Q) * 1 := by
    simpa only [mul_one] using (le_abs_self _).trans
      (hscalar N cQ U hU E agZ hagree s hs contact)
  have aby := PoincareMT.je.lX2
    (T := Q⁻¹) (D := D * Q) O E U.isOpen ha hT i hA (mul_nonneg hD.le hQ.le)
    ht1 bA2 ht2 ivr (by change -(-Q⁻¹) ≤ Q⁻¹; simpa only [neg_neg] using le_refl Q⁻¹)
    contact.val contact.property kS bFM
    hbound aSc
  have tO : Q⁻¹ < azj * (F.parameters.h (O.H + (-Q⁻¹) / 1)) ^ 2 := by
    simpa only [neg_neg, one_mul] using aby
  refine ⟨tO, ?_⟩
  have aiA := mul_lt_mul_of_pos_left tO hQ
  have hcancel : Q * Q⁻¹ = 1 := by field_simp
  rw [hcancel] at aiA
  nlinarith only [aiA]
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qd E₃ M]
  [Qe (𝓡 3) ∞ M] {J : Set ℝ}
theorem xw6 (G : bY 3 M J) (T : ℝ)
    (N : d9 (G.metric T)) (cQ : N.epsilon ≤ 1 / 200)
    (lB : ∀ s ∈ Icc (-1 : ℝ) 0, T + s / (N.scale⁻¹ ^ 2) ∈ J)
    (acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun s z v w => (N.scale⁻¹ ^ 2) * oP
        (G.metric (T + s / (N.scale⁻¹ ^ 2))) N.cO z v w))
    (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) (x : M) (hx : x ∈ N.carrier)
    (v : Ql (𝓡 3) x) :
    (G.metric (T + s / (N.scale⁻¹ ^ 2))).inner x v v ≤
      10 * (G.metric T).inner x v v := by
  have hstrict (a : ℝ) (ha : a ∈ Ioc (-1 : ℝ) 0) :
      (G.metric (T + a / (N.scale⁻¹ ^ 2))).inner x v v ≤
        10 * (G.metric T).inner x v v :=
    xwl N cQ _ ⟨ha.1.le, ha.2⟩ (acg.fVC ha) x hx v
  have d7 : Qi (fun t : ℝ => (G.metric t).inner x v v) J :=
    fun t ht => (G.equation t ht x v v).continuousWithinAt
  have hcont : Qi
      (fun a : ℝ => (G.metric (T + a / (N.scale⁻¹ ^ 2))).inner x v v)
      (Icc (-1 : ℝ) 0) :=
    d7.comp (by fun_prop) lB
  have hclosure : closure (Ioc (-1 : ℝ) 0) = Icc (-1 : ℝ) 0 :=
    closure_Ioc (by norm_num)
  exact le_on_closure hstrict (hclosure.symm ▸ hcont) continuousOn_const
    (hclosure.symm ▸ hs)
variable [Qm M] [Qq M] [T2Space M] [T3Space M]
theorem xw7 (G : bY 3 M J) (T : ℝ)
    (N : d9 (G.metric T)) (cQ : N.epsilon ≤ 1 / 200)
    (o7 : N.carrier = univ)
    (lB : ∀ s ∈ Icc (-1 : ℝ) 0, T + s / (N.scale⁻¹ ^ 2) ∈ J)
    (acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun s z v w => (N.scale⁻¹ ^ 2) * oP
        (G.metric (T + s / (N.scale⁻¹ ^ 2))) N.cO z v w))
    (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) (x : M) :
    (G.metric (T + s / (N.scale⁻¹ ^ 2))).edist N.center x ≤
      ENNReal.ofReal (4 * (2 * Real.pi + 2 * N.epsilon⁻¹) * N.scale) := by
  have hbound (y : M) (v : Ql (𝓡 3) y) :
      (G.metric (T + s / (N.scale⁻¹ ^ 2))).inner (id y)
        (mfderiv (𝓡 3) (𝓡 3) id y v) (mfderiv (𝓡 3) (𝓡 3) id y v) ≤
          (4 : ℝ) ^ 2 * (G.metric T).inner y v v := by
    simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply]
    have h := xw6 G T N cQ lB acg s hs y
      (o7.symm ▸ mem_univ y) v
    have hnonneg : 0 ≤ (G.metric T).inner y v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact ((G.metric T).pos y v hv).le
    nlinarith only [h, hnonneg]
  have hd := (G.metric T).bSm
    (G.metric (T + s / (N.scale⁻¹ ^ 2))) contMDiff_id (by norm_num : (0 : ℝ) < 4)
    hbound N.center x
  have hdiam := N.eSf (o7.symm ▸ mem_univ x)
  calc
    _ ≤ ENNReal.ofReal 4 * (G.metric T).edist N.center x := hd
    _ ≤ ENNReal.ofReal 4 *
        ENNReal.ofReal ((2 * Real.pi + 2 * N.epsilon⁻¹) * N.scale) :=
      mul_le_mul_right hdiam _
    _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
theorem pH2 (P : alX.{u})
    {F : kW.{u}} {T epsilon : ℝ}
    (N : bfY F T epsilon) (cQ : epsilon ≤ 1 / 200)
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hU : (U : Set (F.slice T).carrier) = N.b9.carrier)
    (E : rJ F (F.slice T) T 1
      (Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) U)
    (agZ : ∀ hs x, x ∈ U → HEq (E.forward 0 hs x) x)
    (hagree : ∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
      (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0),
      ∀ x ∈ U,
        HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x))
    (s : ℝ) (hs : s ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) (x : U) :
    (F.metric (T + s / 1)).edist (E.forward s hs N.b9.center) (E.forward s hs x.val) ≤
      ENNReal.ofReal (4 * (2 * Real.pi + 2 * epsilon⁻¹) * N.b9.scale) := by
  let Q := N.b9.scale⁻¹ ^ 2
  have hQ : 0 < Q := N.cylinder.iO
  have acR : -Q⁻¹ < (0 : ℝ) := neg_neg_of_pos (inv_pos.mpr hQ)
  have hzero : (0 : ℝ) ∈ Icc (-Q⁻¹) 0 := ⟨acR.le, le_rfl⟩
  have hcenter : N.b9.center ∈ (U : Set (F.slice T).carrier) := by
    rw [hU]
    exact N.b9.abQ N.b9.aay
  obtain ⟨G, yA⟩ := ivR P acR U
    ⟨N.b9.center, hcenter⟩ E
  have yP := gHF U E hzero agZ G
    (fun y v w => (yA 0 hzero y).1 v w)
  obtain ⟨N0, hepsilon, jg, _hconnection, c1c, o7, apV⟩ :=
    gHG N.b9 U hU (G.metric T) (G.connection T) yP
  have avE : ∀ v ∈ Ioc (-1 : ℝ) 0, v / Q ∈ Icc (-Q⁻¹) 0 := by
    intro v hv
    have hp := gHH N hv
    exact ⟨hp.1.le, hp.2⟩
  have acg := ivS N U hU E G
    (fun v hv y w w' => (yA v hv y).1 w w') avE hagree
    N0 hepsilon jg apV
  have lB (v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 0) :
      T + v / (N0.scale⁻¹ ^ 2) ∈ Icc (T + -Q⁻¹) (T + 0) := by
    rw [jg]
    have hlo := div_le_div_of_nonneg_right hv.1 hQ.le
    have hhi : v / Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hv.2 hQ.le
    simp only [neg_div, one_div] at hlo
    constructor <;> linarith only [hlo, hhi]
  have u7 : Q * s ∈ Icc (-1 : ℝ) 0 := by
    have hlo := mul_le_mul_of_nonneg_left hs.1 hQ.le
    have hcancel : Q * (-Q⁻¹) = -1 := by field_simp
    rw [hcancel] at hlo
    exact ⟨hlo, mul_nonpos_of_nonneg_of_nonpos hQ.le hs.2⟩
  have cui : T + Q * s / (N0.scale⁻¹ ^ 2) = T + s / 1 := by
    rw [jg, mul_div_cancel_left₀ _ hQ.ne', div_one]
  have aY0 : N0.epsilon ≤ 1 / 200 := by
    rw [hepsilon, N.aaX]
    exact cQ
  have hd := xw7 G T N0 aY0 o7
    lB acg (Q * s) u7 x
  rw [cui, hepsilon, N.aaX, jg] at hd
  have yI : Qo (𝓡 3) (𝓡 3) ∞
      (fun y : U => E.forward s hs y.val) := by
    intro y
    exact ((E.aa6 s hs y.val y.property).contMDiffAt
      (U.isOpen.mem_nhds y.property)).comp y (contMDiff_subtype_val y)
  have hpull := (G.metric (T + s / 1)).bSm
    (F.metric (T + s / 1)) (yI.of_le (by simp)) (by norm_num : (0 : ℝ) < 1)
    (fun y v => by simpa only [one_pow, one_mul] using ((yA s hs y).1 v v).le)
    N0.center x
  simp only [ENNReal.ofReal_one, one_mul] at hpull
  rw [c1c] at hpull
  exact hpull.trans hd
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
theorem xvq
    (P : alX.{u}) {F : kW.{u}} {T c d b : ℝ}
    (N : bfY F T F.parameters.epsilon)
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hU : (U : Set (F.slice T).carrier) = N.b9.carrier)
    (hd : d < -(N.b9.scale⁻¹ ^ 2)⁻¹) (hb : 0 < b)
    (E : rJ F (F.slice T) T 1 (Icc d b) U)
    (agZ : ∀ hs x, x ∈ U → HEq (E.forward 0 hs x) x)
    (hagree : ∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
      (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc d b), ∀ x ∈ U,
        HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x))
    (hTc : T < c) (hJ : Icc T c ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc T c))
    (times : ℕ → Icc T c) (points : ℕ → (F.slice T).carrier)
    (avE : Tendsto (fun n => (times n).val) atTop (𝓝 T))
    (aAW : Tendsto points atTop (𝓝 N.b9.center))
    (hbad : ∀ n, ¬ ajR F (times n).val
      ((F.am3 T c hTc hJ hfree).identify (times n) (points n))
      F.parameters.epsilon F.parameters.C) : False := by
  classical
  have hd0 : d < 0 := hd.trans (neg_neg_of_pos (inv_pos.mpr N.cylinder.iO))
  have hzero : (0 : ℝ) ∈ Icc d b := ⟨hd0.le, hb.le⟩
  have hcenter : N.b9.center ∈ (U : Set (F.slice T).carrier) := by
    rw [hU]
    exact N.b9.abQ N.b9.aay
  let q : U := ⟨N.b9.center, hcenter⟩
  let t0 : Icc (T + d) (T + b) := ⟨T, by constructor <;> linarith only [hd0, hb]⟩
  have pHy : ∀ᶠ n in atTop, (times n).val ∈ Icc (T + d) (T + b) := by
    apply (avE.eventually (Ioo_mem_nhds
      (show T + d < T by linarith only [hd0])
      (show T < T + b by linarith only [hb]))).mono
    exact fun _ hn => Ioo_subset_Icc_self hn
  have pHz : ∀ᶠ n in atTop, points n ∈ U :=
    aAW.eventually (U.isOpen.mem_nhds hcenter)
  let fXt : ℕ → Icc (T + d) (T + b) := fun n =>
    if h : (times n).val ∈ Icc (T + d) (T + b) then ⟨(times n).val, h⟩ else t0
  let xSeq : ℕ → U := fun n => if h : points n ∈ U then ⟨points n, h⟩ else q
  have cZp : (fun n => (fXt n).val) =ᶠ[atTop] fun n => (times n).val := by
    filter_upwards [pHy] with n hn
    simp only [fXt, dif_pos hn]
  have k8u : (fun n => (xSeq n).val) =ᶠ[atTop] points := by
    filter_upwards [pHz] with n hn
    simp only [xSeq, dif_pos hn]
  have xvr : Tendsto fXt atTop (𝓝 t0) :=
    tendsto_subtype_rng.mpr (Tendsto.congr' cZp.symm avE)
  have xvs : Tendsto xSeq atTop (𝓝 q) :=
    tendsto_subtype_rng.mpr (Tendsto.congr' k8u.symm aAW)
  have iJ := (xvr.prodMk_nhds xvs).eventually
    (xvt P N U hU hd hb E agZ hagree q rfl)
  have adX : ∀ᶠ n in atTop, ajR F (times n).val
      ((F.am3 T c hTc hJ hfree).identify (times n) (points n))
      F.parameters.epsilon F.parameters.C := by
    filter_upwards [iJ, pHy, pHz] with n hn htn hxn
    have xvu : fXt n = ⟨(times n).val, htn⟩ := dif_pos htn
    have xvw : xSeq n = ⟨points n, hxn⟩ := dif_pos hxn
    change ∃ S : bfY F (fXt n).val F.parameters.epsilon,
      ∃ ht : (fXt n).val - T ∈ Icc d b,
        HEq S.b9.center (E.forward ((fXt n).val - T) ht (xSeq n).val) at hn
    rw [xvu, xvw] at hn
    obtain ⟨S, ht, w8⟩ := hn
    have aar : T + ((times n).val - T) / 1 ∈ Icc T c := by
      simpa only [div_one, add_sub_cancel] using (times n).property
    have abC := xvx E hzero agZ hTc hJ hfree
      ((times n).val - T) ht aar (points n) hxn
    have dEZ :
        HEq ((F.am3 T c hTc hJ hfree).identify
          ⟨T + ((times n).val - T) / 1, aar⟩ (points n))
          ((F.am3 T c hTc hJ hfree).identify (times n) (points n)) := by
      have transfer (s : ℝ) (hs : s ∈ Icc T c) (heq : s = (times n).val) :
          HEq ((F.am3 T c hTc hJ hfree).identify ⟨s, hs⟩ (points n))
            ((F.am3 T c hTc hJ hfree).identify (times n) (points n)) := by
        subst s
        rfl
      exact transfer _ aar (by simp only [div_one, add_sub_cancel])
    exact ajR.b9 S
      (eq_of_heq (w8.trans ((heq_of_eq abC).trans dEZ)))
  obtain ⟨n, hn⟩ := adX.exists
  exact hbad n hn
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xuB (S : afB.{u})
    {theta s : ℝ} (lX : theta < 1) (hs : s ∈ Icc 0 theta)
    {x : cZ}
    (azo : ((S.apM.agW.flow.metric s).edist 0 x).toReal *
      Real.sqrt ((S.apM.agW.flow.connection s).aF x) ≤
        (57 / 10 : ℝ) * S.setup.epsilon⁻¹) :
    ∃ N : nJ (S.apM.agW.flow.metric s),
      N.epsilon = S.aiz.beta * S.setup.epsilon / 3 ∧
      N.aan ≤ S.aiz.ddy + 1 ∧
      N.connection = S.apM.agW.flow.connection s ∧ x ∈ N.core := by
  have he := S.setup.epsilon_pos
  have aam := S.aiz.beta_pos
  have fXo := S.aiz.c2q
  have cQ : S.setup.epsilon ≤ 1 / 200 :=
    S.setup.a3g.trans (min_le_left _ _)
  have kN : S.aiz.beta * S.setup.epsilon / 3 ≤ 1 / 1200 := by
    have h := mul_le_mul fXo.le cQ he.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith only [h]
  have lXe : 2 < S.aiz.beta⁻¹ := by
    have h := mul_lt_mul_of_pos_right
      (show 2 * S.aiz.beta < 1 by linarith only [fXo]) (inv_pos.mpr aam)
    simpa only [mul_assoc, mul_inv_cancel₀ aam.ne', mul_one, one_mul] using h
  have aby : (57 / 10 : ℝ) * S.setup.epsilon⁻¹ <
      (19 / 20 : ℝ) * (S.aiz.beta * S.setup.epsilon / 3)⁻¹ := by
    have h := mul_lt_mul_of_pos_right lXe (inv_pos.mpr he)
    have hid : (S.aiz.beta * S.setup.epsilon / 3)⁻¹ =
        3 * S.aiz.beta⁻¹ * S.setup.epsilon⁻¹ := by field_simp
    rw [hid]
    nlinarith only [h]
  have htime : s ∈ Ico 0 S.apM.agW.flow.base.lifetime := by
    rw [S.apM.agW.aNY]
    exact ⟨hs.1, hs.2.trans_lt lX⟩
  obtain ⟨N⟩ := pHd S.apM.agW
    kN (S.aiz.jTy s htime x) (azo.trans_lt aby)
  obtain ⟨refined⟩ := S.aiz.lXf s x N
  exact ⟨refined.cap, refined.aaX, refined.pHe.le,
    refined.a9U, refined.contains⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open nD
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E₃ →L[ℝ] E₃ →L[ℝ] ℝ
noncomputable local instance : Qn (E₃ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : NormedSpace ℝ (E₃ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance : Qn Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : NormedSpace ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qd E₃ G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : Qe (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xQs
    (P : alX.{u}) (q : G.limit.rS.carrier) (m : ℕ)
    {aYd : Set ℝ} (bMF : Qh aYd) (hKJ : aYd ⊆ J)
    {H : Set E₃} (hH : Qh H) (hHt : H ⊆ (extChartAt (𝓡 3) q).target)
    {rho : ℝ} (jD : 0 < rho) :
    ∀ᶠ k in atTop,
      aYd ⊆ Icc (-G.exhaustion.time k) 0 ∧
      (extChartAt (𝓡 3) q).symm '' H ⊆ G.exhaustion.space k ∧
      ∀ s ∈ aYd, ∀ x ∈ H,
        Qp ℝ ∞ (bJp (G.embedding k) q s) x ∧
        Qp ℝ ∞ (bJq G.limit q s) x ∧
        ‖iteratedFDeriv ℝ m (bJp (G.embedding k) q s) x -
          iteratedFDeriv ℝ m (bJq G.limit q s) x‖ < rho := by
  let c := extChartAt (𝓡 3) q
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Bilin :=
    ContinuousLinearMap.a77
  obtain ⟨C, hC, hbound⟩ := irb
    (p := 2) (q := 2) (𝕜 := ℝ) (I := Fin 3) (J := Fin 3) (F := ℝ) (E := E₃)
  let eta := rho / (C + 1)
  have jh : 0 < eta := div_pos jD (by positivity)
  have cQ : C * eta < rho := by
    have hh : (C + 1) * eta = rho := by dsimp only [eta]; field_simp
    nlinarith
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_convex G.limit.flow.interval.convex
    (G.limit.flow.interval.convex.nontrivial_iff_nonempty_interior.mp G.limit.flow.nontrivial)
  filter_upwards [jVa P G hJ q m
    bMF hKJ hH hHt jh] with k hk
  refine ⟨hk.1, hk.2.1, ?_⟩
  intro s hs x hx
  let U : TopologicalSpace.Opens G.limit.rS.carrier :=
    ⟨G.exhaustion.space k, G.exhaustion.ak0 k⟩
  let W := c.target ∩ c.symm ⁻¹' (U : Set G.limit.rS.carrier)
  have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) U.isOpen
  have hxW : x ∈ W := ⟨hHt hx, hk.2.1 (mem_image_of_mem c.symm hx)⟩
  let f : E₃ → Fin 3 → Fin 3 → ℝ := fun y a b =>
    azQ (G.embedding k) q a b (s, y)
  let g : E₃ → Fin 3 → Fin 3 → ℝ := fun y a b =>
    d5.ahT G.limit.carrier q
      (fun t z v w => (G.limit.flow.metric t).inner z v w) a b (s, y)
  have hf (a b : Fin 3) : Qp ℝ ∞ (fun y => f y a b) x := by
    have hreg := l1W P
      (G.exhaustion.af7 k) U ⟨G.limit.base, G.exhaustion.aKG k⟩
      (G.embedding k) q a b
    have sO : Qf ℝ ∞ (fun y => f y a b) W :=
      hreg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hk.1 hs, hy⟩)
    exact sO.contDiffAt (hW.mem_nhds hxW)
  have hg (a b : Fin 3) : Qp ℝ ∞ (fun y => g y a b) x := by
    have sO : Qf ℝ ∞ (fun y => g y a b) c.target :=
      (G.limit.flow.dSp q a b).comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hKJ hs, hy⟩)
    exact sO.contDiffAt ((isOpen_extChartAt_target q).mem_nhds (hHt hx))
  have hBf := ContDiffAt.a77 (p := 2) (q := 2) hf
  have hBg := ContDiffAt.a77 (p := 2) (q := 2) hg
  refine ⟨hBf, hBg, ?_⟩
  have hfm (a b : Fin 3) : Qp ℝ m (fun y => f y a b) x :=
    (hf a b).of_le (by exact_mod_cast le_top)
  have hgm (a b : Fin 3) : Qp ℝ m (fun y => g y a b) x :=
    (hg a b).of_le (by exact_mod_cast le_top)
  have hb := hbound m (fun y a b => f y a b - g y a b) x
    (fun a b => (hfm a b).sub (hgm a b)) eta (fun a b => by
      change ‖iteratedFDeriv ℝ m ((fun y => f y a b) - (fun y => g y a b)) x‖ ≤ eta
      rw [iteratedFDeriv_sub_apply (hfm a b) (hgm a b)]
      exact (hk.2.2 s hs x hx a b).le)
  have heq : (fun y => L (f y) - L (g y)) =
      (fun y => L (fun a b => f y a b - g y a b)) := by
    funext y
    exact (L.map_sub (f y) (g y)).symm
  change ‖iteratedFDeriv ℝ m (fun y => L (f y)) x -
    iteratedFDeriv ℝ m (fun y => L (g y)) x‖ < rho
  rw [← fun_iteratedFDeriv_sub_apply (hBf.of_le (by exact_mod_cast le_top))
    (hBg.of_le (by exact_mod_cast le_top)), heq]
  exact hb.trans_lt cQ
end PoincareMT.je
end
