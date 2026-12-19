/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Diffeomorph
import PoincareCore.Part418
import PoincareCore.Part419
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => MeasurableSpace
local notation:max "Qf" => OpenPartialHomeomorph
local notation:max "Qg" => BorelSpace
local notation:max "Qh" => TangentSpace
local notation:max "Qi" => IsCompact
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => NormedAddCommGroup
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => ConnectedSpace
local notation:max "Qn" => ContDiffAt
local notation:max "Qo" => ContDiff
local notation:max "Qp" => MetricSpace
local notation:max "Qq" => DifferentiableAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric MeasureTheory Complex
open scoped Manifold ContDiff Topology
namespace PoincareMT.M64
open amO atB
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
local notation "S" => Set.ofPred (fun p : aW => p 1 ∈ Icc (0 : ℝ) 1)
set_option maxHeartbeats 1200000 in
theorem oBq (A : agw g c0 c1)
    {r : ℝ} (hr : 0 < r) (x : ℝ) (upper : Bool)
    (ai4 : A.area = aMt g c0 c1)
    (hAc : ContMDiffOn (𝓡 2) (𝓡 n) 1 A.map S)
    (hAi : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.map aHP)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p)) :
    let a := g8 x (if upper then 1 else 0)
    let q := chartAt (EuclideanSpace ℝ (Fin n)) (A.map a)
    let P := bSH r hr.ne' upper x
    let H := q ∘ A.map ∘ P
    ∃ (gE : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (DE : aO gE)
      (R : ℝ), 0 < R ∧ R < 1 ∧
      let K := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
      let W := ball (0 : ℂ) R ∩ {z | 0 < z.im}
      MapsTo (A.map ∘ P) K q.source ∧ ContDiffOn ℝ 1 H K ∧ ContDiffOn ℝ ∞ H W ∧
      (∀ z ∈ K, gE.jd =ᶠ[𝓝 (H z)] g.c7 q.symm) ∧
      (∀ z ∈ K, let T := fderivWithin ℝ H K z
        gE.inner (H z) (T 1) (T 1) = gE.inner (H z) (T I) (T I) ∧
          gE.inner (H z) (T 1) (T I) = 0) ∧
      (∀ z ∈ W, ahO (amD H) z = bfp DE H z (amD H z)) ∧
      (∀ z ∈ K, Function.Injective (fderivWithin ℝ H K z)) := by
  let a := g8 x (if upper then 1 else 0)
  let q := chartAt (EuclideanSpace ℝ (Fin n)) (A.map a)
  let e := dP8 r hr.ne' upper
  let P := bSH r hr.ne' upper x
  let H := q ∘ A.map ∘ P
  have ha : a ∈ S := by cases upper <;> norm_num [a, g8, Set.mem_ofPred_eq]
  have hWS : aHP ⊆ S := fun _ hp => ⟨hp.1.le, hp.2.le⟩
  have hIW : ay3 ⊆ aHP :=
    fun p hp => ((juO p).mp hp).2.2
  obtain ⟨gE, DE, O, hO, haO, hAO, hHc, hHi, acP⟩ :=
    uww g hWS hAc hAi ha
  obtain ⟨R, hR, hR1, hPO⟩ := uwI r x hr.ne' upper hO haO
  let K := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
  let W := ball (0 : ℂ) R ∩ {z | 0 < z.im}
  have hKS := oBv r x hr.ne' hR1 upper
  have hWW := oBw r x hr.ne' hR1 upper
  have hWK : W ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  have laN : MapsTo P K (S ∩ O) := fun z hz => ⟨hKS hz, hPO hz⟩
  have oBx : MapsTo P W (aHP ∩ O) :=
    fun z hz => ⟨hWW hz, hPO (hWK hz)⟩
  have hP : ContDiff ℝ ∞ P := contDiff_const.add e.contDiff
  have hsource : MapsTo (A.map ∘ P) K q.source := fun z hz => hAO (laN hz)
  have d7 (z : ℂ) (hz : z ∈ K) :
      gE.jd =ᶠ[𝓝 (H z)] g.c7 q.symm := acP _ (laN hz)
  have hUD := (bsY hR).2.2.1
  have kL := laC A r hAc (hAi.mono hIW) aD2
  have uwJ := h8p A hAc hinj
  have hder (z : ℂ) (hz : z ∈ K) :
      fderivWithin ℝ H K z = (mfderiv (𝓡 n) (𝓡 n) q (A.map (P z))).comp
        ((mfderivWithin (𝓡 2) (𝓡 n) A.map S (P z)).comp e.toContinuousLinearMap) :=
    oBg (A.map a) e a
      ((hAc _ (hKS hz)).mdifferentiableWithinAt one_ne_zero) (hUD _ hz) hKS (hsource hz)
  have hpair (z : ℂ) (hz : z ∈ K) (v w : ℂ) :
      gE.inner (H z) (fderivWithin ℝ H K z v) (fderivWithin ℝ H K z w) =
        g.inner (A.map (P z))
          (mfderivWithin (𝓡 2) (𝓡 n) A.map S (P z) (e v))
          (mfderivWithin (𝓡 2) (𝓡 n) A.map S (P z) (e w)) :=
    oBl g (A.map a) e a
      ((hAc _ (hKS hz)).mdifferentiableWithinAt one_ne_zero) (hUD _ hz) hKS (hsource hz)
      (d7 z hz).self_of_nhds v w
  refine ⟨gE, DE, R, hR, hR1, hsource,
    hHc.comp (hP.of_le (by simp)).contDiffOn laN,
    hHi.comp hP.contDiffOn oBx, d7, ?_, ?_, ?_⟩
  · intro z hz
    dsimp only
    rw [hpair z hz, hpair z hz, hpair z hz]
    have hc := kL (P z) (hKS hz)
    dsimp only at hc
    have he1 : e 1 = r • EuclideanSpace.basisFun (Fin 2) ℝ 0 :=
      laO r hr.ne' upper
    have heI := h8s r hr.ne' upper
    change e I = _ at heI
    rw [he1, heI]
    have hdiag := congrArg (fun t : ℝ => r * t) hc.1
    simp only [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hdiag
    cases upper <;> simp only [Bool.false_eq_true, if_false, if_true, map_smul,
      map_neg, smul_apply, neg_apply, smul_eq_mul, neg_neg]
    · exact ⟨by nlinarith [hdiag], by rw [hc.2, mul_zero]⟩
    · exact ⟨by nlinarith [hdiag], by rw [hc.2, mul_zero, neg_zero]⟩
  · intro z hz
    have hU : IsOpen (aHP ∩ O) := bWt.inter hO
    have heq := oBy A hr ai4 aD2 hAi
      (A.map a) (P z) (hWW hz)
      (by simpa only [extChartAt_source, q, Function.comp_apply] using hsource (hWK hz))
    apply uvZ (u := q ∘ A.map)
      (B := g.c7 q.symm) DE hr e a z
      (laO r hr.ne' upper)
    · cases upper
      · exact Or.inl (h8s r hr.ne' false)
      · exact Or.inr (h8s r hr.ne' true)
    · exact hHi.contDiffAt (hU.mem_nhds (oBx hz))
    · exact d7 z (hWK hz)
    · simpa +instances only [eNg, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
        Function.comp_id, q, P, bSH, e, a] using! heq
  · intro z hz
    rw [hder z hz]
    exact ((mdifferentiable_chart (I := 𝓡 n) (A.map a)).mfderiv (hsource hz)).injective.comp
      ((uwJ (P z) (hKS hz)).comp e.injective)
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem uwE
    (D : aO g) (A : agw g c0 c1) {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt g c0 c1)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (hA : Qj (𝓡 2) (𝓡 n) ∞ A.map aHP)
    {lo hi K eps : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi < 1)
    (hK : 0 ≤ K) (oQ : 0 < eps)
    (hsec : ∀ p ∈ ay3, D.oH (A.map p)
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (0 : Fin 2) 1))
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (1 : Fin 2) 1)) ≤ K) :
    -2 * K * A.area ≤ r⁻¹ *
      ((∫ x in (0 : ℝ)..c9,
        fderiv ℝ (fun q => Real.log (aE9 g r A.map q + eps))
          (g8 x hi) (EuclideanSpace.single (1 : Fin 2) 1)) -
        ∫ x in (0 : ℝ)..c9,
          fderiv ℝ (fun q => Real.log (aE9 g r A.map q + eps))
            (g8 x lo) (EuclideanSpace.single (1 : Fin 2) 1)) := by
  let E := aE9 g r A.map
  let L := fun q => Real.log (E q + eps)
  let b0 : aW := EuclideanSpace.single (0 : Fin 2) 1
  let b1 : aW := EuclideanSpace.single (1 : Fin 2) 1
  let R := cZ3 lo hi
  have hO := bWt
  have hsub : R ⊆ pJ := uvX hlo.le hhi.le
  have aa9 : R ⊆ aHP := uvY hlo hhi
  have hE : ContDiffOn ℝ ∞ E aHP :=
    k64 r hO hA
  have hL : ContDiffOn ℝ ∞ L aHP := by
    intro p hp
    exact (((hE.contDiffAt (hO.mem_nhds hp)).add contDiffAt_const).log
      (add_pos_of_nonneg_of_pos
        (k65 r hr.le A.map p) oQ).ne').contDiffWithinAt
  have hD (b : aW) : ContDiffOn ℝ ∞ (fun q => fderiv ℝ L q b)
      aHP :=
    (hL.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hDD (b : aW) : IntegrableOn
      (fun p => fderiv ℝ (fun q => fderiv ℝ L q b) p b) R volume :=
    ((((hD b).fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply
      contDiffOn_const).continuousOn.mono aa9).integrableOn_compact
        (laJ lo hi)
  have hEI : IntegrableOn E pJ volume :=
    oy1 A hr aD2
  have hmem : ∀ᵐ p ∂volume.restrict R, p ∈ ay3 := by
    apply ae_restrict_of_ae_restrict_of_subset hsub
    rw [Measure.restrict_congr_set cfM]
    exact ae_restrict_mem a8W.measurableSet
  have hbound : (∫ p in R, -2 * K * E p) ≤ ∫ p in R,
      r * fderiv ℝ (fun q => fderiv ℝ L q b0) p b0 +
        r⁻¹ * fderiv ℝ (fun q => fderiv ℝ L q b1) p b1 := by
    apply integral_mono_ae ((hEI.mono_set hsub).const_mul (-2 * K))
      (((hDD b0).const_mul r).add ((hDD b1).const_mul r⁻¹))
    filter_upwards [hmem] with p hp
    exact udO D A hr ai4
      aD2 (hA.mono (fun _ h => h 1 (mem_univ _))) hp hK oQ (hsec p hp)
  have aeW : (∫ p in R, E p) ≤ A.area := by
    rw [← h6K A hr aD2]
    exact setIntegral_mono_set hEI
      (Eventually.of_forall (fun p => k65 r hr.le A.map p))
      (Eventually.of_forall hsub)
  have ajN (s : ℝ) (hs : s ∈ Icc lo hi) :
      r * fderiv ℝ L (g8 c9 s) b0 =
        r * fderiv ℝ L (g8 0 s) b0 := by
    have hshift : g8 c9 0 + g8 0 s =
        g8 c9 s := by
      ext i
      fin_cases i <;> simp [g8]
    have hp : g8 c9 s ∈ aHP :=
      ⟨hlo.trans_le hs.1, hs.2.trans_lt hhi⟩
    have hd := ueh A r
      (fun v => Real.log (v + eps)) (g8 0 s)
      (by rw [hshift]; exact hA.contMDiffAt (hO.mem_nhds hp))
    rw [hshift] at hd
    exact congrArg (fun T : aW →L[ℝ] ℝ => r * T b0) hd
  have hdiv := uvV hlh hO aa9
    (J1 := fun q => r⁻¹ * fderiv ℝ L q b1)
    ((contDiffOn_const.mul (hD b0)).of_le (by simp))
    ((contDiffOn_const.mul (hD b1)).of_le (by simp)) ajN
  have hder (c : ℝ) (b : aW) (p : aW) (hp : p ∈ R) :
      fderiv ℝ (fun q => c * fderiv ℝ L q b) p b =
        c * fderiv ℝ (fun q => fderiv ℝ L q b) p b := by
    have hd := ((hD b).contDiffAt (hO.mem_nhds (aa9 hp))).differentiableAt (by simp)
    rw [(hd.hasFDerivAt.const_mul c).fderiv]
    rfl
  have hleft : (∫ p in R,
      fderiv ℝ (fun q => r * fderiv ℝ L q b0) p b0 +
        fderiv ℝ (fun q => r⁻¹ * fderiv ℝ L q b1) p b1) =
      ∫ p in R, r * fderiv ℝ (fun q => fderiv ℝ L q b0) p b0 +
        r⁻¹ * fderiv ℝ (fun q => fderiv ℝ L q b1) p b1 := by
    apply setIntegral_congr_fun (laJ lo hi).measurableSet
    intro p hp
    dsimp only
    rw [hder r b0 p hp, hder r⁻¹ b1 p hp]
  rw [hleft, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← mul_sub] at hdiv
  rw [integral_const_mul, hdiv] at hbound
  exact (mul_le_mul_of_nonpos_left aeW (by nlinarith : -2 * K ≤ 0)).trans hbound
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {d : ℕ} {c0 c1 : ℝ → M}
theorem uvh
    (F : bY n M (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b)
    (A : agw (F.metric t) c0 c1) {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt (F.metric t) c0 c1)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ (F.metric t) A.map p 0 0 =
        r⁻¹ * xZ (F.metric t) A.map p 1 1 ∧
      xZ (F.metric t) A.map p 0 1 = 0)
    (hA : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.map ay3)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hTF : ∀ s ∈ Ioo (-epsilon) epsilon, t + s ∈ Ioo a b)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    {dQ : ℝ × EuclideanSpace ℝ (Fin d) → M}
    (aaV : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (𝓡 n) ∞ dQ
      (Ioo (-epsilon) epsilon ×ˢ O))
    {h : aW → EuclideanSpace ℝ (Fin d)}
    (hh : ContDiffOn ℝ 1 h pJ) (hmap : MapsTo h pJ O)
    (hbase : ∀ p, dQ (0, h p) = A.map p) :
    let v := fun s p => dQ (s, h p)
    let J0 := fun p => r * bCy (F.metric t) v 0 p
    let J1 := fun p => r⁻¹ * bCy (F.metric t) v 1 p
    let R := fun p =>
      r * (F.connection t).e4 (v 0 p)
        (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) +
      r⁻¹ * (F.connection t).e4 (v 0 p)
        (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
        (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
    HasDerivAt (fun s => ∫ p in pJ,
        aE9 (F.metric (t + s)) r (v s) p)
      (((∫ x in Icc (0 : ℝ) c9, J1 (g8 x 1)) -
          ∫ x in Icc (0 : ℝ) c9, J1 (g8 x 0)) +
        ((∫ y in Icc (0 : ℝ) 1, J0 (g8 c9 y)) -
          ∫ y in Icc (0 : ℝ) 1, J0 (g8 0 y)) -
        ∫ p in pJ, R p) 0 := by
  let v := fun s p => dQ (s, h p)
  let J := bCy (F.metric t) v
  let J0 := fun p => r * J 0 p
  let J1 := fun p => r⁻¹ * J 1 p
  let R := fun p =>
    r * (F.connection t).e4 (v 0 p)
      (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) +
    r⁻¹ * (F.connection t).e4 (v 0 p)
      (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
      (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  let E := fun s p => aE9 (F.metric (t + s)) r (v s) p
  let Q := fun p => fderiv ℝ J0 p (EuclideanSpace.single (0 : Fin 2) 1) +
    fderiv ℝ J1 p (EuclideanSpace.single (1 : Fin 2) 1)
  have hzero : (0 : ℝ) ∈ Ioo (-epsilon) epsilon := ⟨by linarith, hepsilon⟩
  have hopen : IsOpen (Ioo (-epsilon) epsilon ×ˢ O) := isOpen_Ioo.prod hO
  have hsub : ay3 ⊆ interior pJ :=
    interior_maximal h6N a8W
  have hv0 : ContMDiffOn (𝓡 2) (𝓡 n) 1 (v 0) pJ :=
    (aaV.of_le (by simp)).comp (contDiffOn_const.prodMk hh).contMDiffOn
      (fun p hp => ⟨hzero, hmap hp⟩)
  have hvint : ContMDiffOn (𝓡 2) (𝓡 n) ∞ (v 0) ay3 := by
    change ContMDiffOn (𝓡 2) (𝓡 n) ∞ (fun p => dQ (0, h p)) ay3
    rw [funext hbase]
    exact hA
  have hV := oA1 isOpen_Ioo hO aaV hh hmap hzero
  have hc (i : Fin 2) : ContinuousOn (J i) pJ :=
    oA2 (F.metric t) hv0 hV.continuousOn i
  have hdiff (i : Fin 2) (p : aW) (hp : p ∈ ay3) :
      DifferentiableAt ℝ (J i) p :=
    oAZ (F.metric t) (hsub hp)
      (hvint.contMDiffAt (a8W.mem_nhds hp))
      (hV.contMDiffAt (mem_interior_iff_mem_nhds.mp (hsub hp))) i
  have hR : IntegrableOn R pJ volume :=
    oAN (F.connection t) r hv0
  obtain ⟨hE, hd⟩ := oAU F t hepsilon hTF hO dQ
    (by simpa +instances only [modelWithCornersSelf_prod, chartedSpaceSelf_prod] using! aaV)
    r hh.contMDiffOn hmap
  have hpoint (p : aW) (hp : p ∈ ay3) :
      deriv (fun s => E s p) 0 + R p = Q p := by
    have aae : g8 (p 0) (p 1) = p := by
      ext i
      fin_cases i <;> simp [g8]
    have hdiv := uu9
      (F.connection t) A hr ai4 aD2 hA hopen aaV hh hbase
      (x := p 0) (s := p 1)
      (by rw [aae]; exact ⟨hzero, hmap (h6N hp)⟩)
      (by rw [aae]; exact hp)
    have htime := uvf F r ht hopen aaV
      ((hh.contDiffAt (mem_interior_iff_mem_nhds.mp (hsub hp))).differentiableAt one_ne_zero)
      (show (0, h p) ∈ Ioo (-epsilon) epsilon ×ˢ O from
        ⟨hzero, hmap (h6N hp)⟩)
    dsimp only at hdiv htime
    simp only [aae] at hdiv
    dsimp only [E, Q, J0, J1, R]
    rw [htime.deriv, fderiv_const_mul (hdiff 0 p hp), fderiv_const_mul (hdiff 1 p hp)]
    simp only [smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
    dsimp only [J, v] at *
    linarith only [hdiv]
  have hae : (fun p => deriv (fun s => E s p) 0 + R p) =ᵐ[volume.restrict pJ] Q := by
    rw [Measure.restrict_congr_set cfM]
    filter_upwards [ae_restrict_mem a8W.measurableSet] with p hp
    exact hpoint p hp
  have hQ : IntegrableOn Q pJ volume := (hE.add hR).congr hae
  have fq := uu8
    ((hc 0).const_mul r) ((hc 1).const_mul r⁻¹)
    (fun p hp => (hdiff 0 p hp).const_mul r)
    (fun p hp => (hdiff 1 p hp).const_mul r⁻¹) hQ
  apply hd.congr_deriv
  have heq := integral_congr_ae hae
  rw [integral_add hE hR] at heq
  change (∫ p in pJ, deriv (fun s => E s p) 0) = _
  rw [← fq]
  linarith only [heq]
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
variable {n : ℕ} {M : Type*} [Qb M] [CompactSpace M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem udF
    (P : oY.ac5 F circumference) (t : ℝ)
    {c0 c1 : ℝ → P.charts.Point} (A : agw (P.flow.metric t) c0 c1)
    {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt (P.flow.metric t) c0 c1)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ (P.flow.metric t) A.map p 0 0 =
        r⁻¹ * xZ (P.flow.metric t) A.map p 1 1 ∧
        xZ (P.flow.metric t) A.map p 0 1 = 0)
    (hA : Qj (𝓡 2) (𝓡 (n + 1)) ∞ A.map ay3)
    {L : aW → ℝ} (hL : ContDiffOn ℝ ∞ L ay3)
    (hquot : EqOn (P.circle.quotient ∘ L) (Prod.snd ∘ A.map) ay3)
    {p : aW} (hp : p ∈ ay3) :
    r * fderiv ℝ (fderiv ℝ L) p (EuclideanSpace.single (0 : Fin 2) 1)
        (EuclideanSpace.single (0 : Fin 2) 1) +
      r⁻¹ * fderiv ℝ (fderiv ℝ L) p (EuclideanSpace.single (1 : Fin 2) 1)
        (EuclideanSpace.single (1 : Fin 2) 1) = 0 := by
  have hreg := hL.contDiffAt (a8W.mem_nhds hp)
  have hdL : Qq ℝ (fderiv ℝ L) p :=
    (hreg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hcol (i : Fin 2) : (fun q => fderiv ℝ L q (EuclideanSpace.single i 1)) =ᶠ[𝓝 p]
      eML P t A.map i := by
    filter_upwards [a8W.mem_nhds hp] with q hq
    apply otT P t
      ((hA.contMDiffAt (a8W.mem_nhds hq)).mdifferentiableAt (by simp))
      ((hL.contDiffAt (a8W.mem_nhds hq)).differentiableAt (by simp))
    filter_upwards [a8W.mem_nhds hq] with z hz
    exact hquot hz
  have hder (i : Fin 2) :
      fderiv ℝ (fderiv ℝ L) p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        fderiv ℝ (eML P t A.map i) p (EuclideanSpace.single i 1) := by
    have h := congrArg (fun B : aW →L[ℝ] ℝ => B (EuclideanSpace.single i 1))
      (hcol i).fderiv_eq
    rw [fderiv_clm_apply hdL (differentiableAt_const _)] at h
    simpa using h
  rw [hder 0, hder 1]
  have hpoint : g8 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
  have hdiv :=
    udG P P.circle.positive t A hr
      ai4 aD2 hA (x := p 0) (s := p 1) (hpoint.symm ▸ hp)
  rw [hpoint] at hdiv
  exact hdiv
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set MeasureTheory Metric
open scoped Topology ContDiff
namespace PoincareMT.bs8
open Proofs.lT
variable {C : Type*} [Qk C] [NormedSpace ℝ C]
def guR (beta : C → ℝ) (v : ℝ → C) (L : ℝ → ℝ) : C → ℝ :=
  fun y => beta y + (L 0 - beta (v 0))
theorem utX {beta : C → ℝ} {v : ℝ → C} {L : ℝ → ℝ}
    {U : Set C} {k : ℝ} (hk : k ≠ 0) (aam : ContDiffOn ℝ 1 beta U)
    (hv : Ql v (Icc (0 : ℝ) Real.pi))
    (hvU : MapsTo v (Icc (0 : ℝ) Real.pi) U)
    (hL : Ql L (Icc (0 : ℝ) Real.pi))
    (auN : ∀ theta ∈ Icc (0 : ℝ) Real.pi,
      lO (k * L theta) = lO (k * beta (v theta))) :
    ContDiffOn ℝ 1 (guR beta v L) U ∧
      (∀ theta ∈ Icc (0 : ℝ) Real.pi, guR beta v L (v theta) = L theta) ∧
      ∀ y : C, lO (k * guR beta v L y) =
        lO (k * beta y) := by
  refine ⟨aam.add contDiffOn_const, ?_, ?_⟩
  · exact fun theta lX => (oAC isPreconnected_Icc hk hL
      (aam.continuousOn.comp hv hvU) auN
      (show (0 : ℝ) ∈ Icc (0 : ℝ) Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      theta lX).symm
  · exact fun y => uuH (auN 0 ⟨le_rfl, Real.pi_pos.le⟩) (beta y)
end PoincareMT.bs8
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PoincareMT.bs8
open aqW avb
variable {C : Type*} [Qk C] [NormedSpace ℝ C]
theorem jsz {E G : Type*}
    [Qk E] [NormedSpace ℝ E]
    [Qk G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) {g : C → E}
    (r : ℝ) (v0 : C)
    (v d : ℝ → C) (s θ : ℝ) (i : Fin 2)
    (hg : Qq ℝ g (asZ r v0 v s θ)) :
    aW4 (L ∘ g) r v0 v d s θ i =
      L (aW4 g r v0 v d s θ i) := by
  have h := L.hasFDerivAt.comp (asZ r v0 v s θ) hg.hasFDerivAt
  simp only [aW4, h.fderiv, ContinuousLinearMap.comp_apply, map_smul, map_add]
theorem k4V [CompleteSpace C] [ProperSpace C] {N : ℕ}
    {g : C → EuclideanSpace ℝ (Fin N)}
    {v d : ℝ → C} {r ρ K : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hC : 0 ≤ K)
    (hv : AbsolutelyContinuousOnInterval v 0 Real.pi)
    (hg : ContDiffOn ℝ 1 g (ball 0 (2 * ρ)))
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
      v t - v s = ∫ θ in s..t, d θ)
    (hD : ∀ y ∈ closedBall (0 : C) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (test : aW → ℝ) (ht : ContDiff ℝ 1 test) (i : Fin 2) (j : Fin N) :
    let m := (1 / 2 : ℝ) • (v 0 + v Real.pi)
    (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
      aTu g r m v d 0 i z j * test z + aYN g r m v 0 z j *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      r * (∫ θ in (0 : ℝ)..Real.pi,
        g (v θ) j * test (r • Proofs.lT.lO θ) * Proofs.lT.lO θ i) -
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) i *
        ∫ s in (-r)..r, g (bmy r (v 0) (v Real.pi) s) j *
          test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj j
  let m := (1 / 2 : ℝ) • (v 0 + v Real.pi)
  have h0 : m ∈ closedBall 0 ρ := fJB
    (hvb ⟨le_rfl, Real.pi_pos.le⟩) (hvb ⟨Real.pi_pos.le, le_rfl⟩)
  have hDL (y : C) (hy : y ∈ closedBall 0 ρ) :
      ‖fderiv ℝ (L ∘ g) y‖ ≤ ‖L‖ * K := by
    have hym : y ∈ ball (0 : C) (2 * ρ) :=
      (closedBall_subset_ball (by linarith)) hy
    have hgd := (hg.contDiffAt (isOpen_ball.mem_nhds hym)).differentiableAt one_ne_zero
    rw [(L.hasFDerivAt.comp y hgd.hasFDerivAt).fderiv]
    exact (L.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (hD y hy) (norm_nonneg L))
  have h := (jtk hr hρ (mul_nonneg (norm_nonneg L) hC) hv
    (L.contDiff.comp_contDiffOn hg) hvb hd hinc hDL test ht i).2
  calc
    _ = ∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        aTu (L ∘ g) r m v d 0 i z * test z +
          aYN (L ∘ g) r m v 0 z *
            fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      apply setIntegral_congr_fun (measurableSet_closedBall.inter
        (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet)
      intro z hz
      have hz' : z ∈ closedBall (0 : aW) r ∩ {z | (0 : aW) 1 ≤ z 1} := hz
      rw [← jto] at hz'
      have hm := cfI hr h0 (hvb hz'.2) hz'.1
      have hgd := (hg.contDiffAt (isOpen_ball.mem_nhds
        ((closedBall_subset_ball (by linarith : ρ < 2 * ρ)) hm))).differentiableAt one_ne_zero
      simp only [aTu, jsz L r m v d _ _ i hgd,
        aYN, Function.comp_apply]
      rfl
    _ = _ := h
end PoincareMT.bs8
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem dP1 (s : ℝ) :
    Qo ℝ ∞ (fun x : ℝ => g8 x s) := by
  have hfun : (fun x : ℝ => g8 x s) = fun x => x • e0 + s • e1 := by
    funext x
    ext i
    fin_cases i <;> simp [g8]
  rw [hfun]
  exact (contDiff_id.smul contDiff_const).add contDiff_const
theorem k9O
    {T : aW → aW} (kJ : ∀ p, T p 1 = p 1) (x s : ℝ) :
    T (g8 x s) = g8 (T (g8 x s) 0) s := by
  ext i
  fin_cases i
  · rfl
  · change T (g8 x s) 1 = s
    exact kJ _
def jvK
    (T : aW ≃ₜ aW) (kJ : ∀ p, T p 1 = p 1) (s : ℝ) : ℝ ≃ₜ ℝ where
  toFun x := T (g8 x s) 0
  invFun x := T.symm (g8 x s) 0
  left_inv x := by
    have h := congrArg (fun p : aW => p 0) (T.symm_apply_apply (g8 x s))
    rw [k9O kJ] at h
    exact h
  right_inv x := by
    have h := congrArg (fun p : aW => p 0) (T.apply_symm_apply (g8 x s))
    rw [k9O (guF T kJ)] at h
    exact h
  continuous_toFun :=
    (EuclideanSpace.proj (0 : Fin 2) : aW →L[ℝ] ℝ).continuous.comp
      (T.continuous.comp (dP1 s).continuous)
  continuous_invFun :=
    (EuclideanSpace.proj (0 : Fin 2) : aW →L[ℝ] ℝ).continuous.comp
      (T.symm.continuous.comp (dP1 s).continuous)
theorem ur5
    (T : aW ≃ₜ aW) (kJ : ∀ p, T p 1 = p 1)
    (hT : Differentiable ℝ T) (x s : ℝ) :
    deriv (jvK T kJ s) x = fderiv ℝ T (g8 x s) e0 0 :=
  (guE hT x s).deriv
theorem ozO
    {T : aW → aW} (hT : Differentiable ℝ T) (x s : ℝ) :
    HasDerivAt (fun y => T (g8 x y) 0)
      (fderiv ℝ T (g8 x s) e1 0) s := by
  have w8 : HasDerivAt (fun y : ℝ => g8 x y) e1 s := by
    convert! ((hasDerivAt_id s).smul_const e1).const_add (x • e0) using 1
    · funext y
      ext i
      fin_cases i <;> simp [g8]
    · simp
  have aak := (hT (g8 x s)).hasFDerivAt.comp_hasDerivAt s w8
  exact (EuclideanSpace.proj (0 : Fin 2) : aW →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    s aak
theorem ozI
    (T : aW ≃ₜ aW) (hi : Differentiable ℝ T.symm) {x : ℝ}
    (hfix : ∀ s, T (g8 x s) = g8 x s)
    (phi : aW → ℝ) (s : ℝ) :
    dP3 T phi (g8 x s) = 0 := by
  have usb (y : ℝ) : T.symm (g8 x y) = g8 x y := by
    exact (congrArg T.symm (hfix y)).symm.trans (T.symm_apply_apply _)
  have hconst : (fun y : ℝ => T.symm (g8 x y) 0) = fun _ => x := by
    funext y
    rw [usb]
    rfl
  have hd := (ozO hi x s).deriv
  rw [hconst, deriv_const] at hd
  rw [dP3, h7Y hi,
    ← hd, neg_zero, zero_mul]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem oAm
    (T : aW ≃ₜ aW) (hpre : T ⁻¹' S = S)
    {phi : aW → ℝ} (hs : tsupport phi ⊆ S) :
    tsupport (phi ∘ T.symm) ⊆ S := by
  rw [tsupport_comp_eq_preimage]
  intro p h
  have hh : T.symm p ∈ S := hs h
  have himg : T (T.symm p) ∈ T '' S := mem_image_of_mem T hh
  simpa only [k9V T hpre, Homeomorph.apply_symm_apply] using himg
theorem oza
    (T : aW ≃ₜ aW) (hT : Qo ℝ ∞ T) (hi : Qo ℝ ∞ T.symm)
    (kJ : ∀ p, T p 1 = p 1) (hpos : ∀ p, 0 < fderiv ℝ T p e0 0)
    (hpre : T ⁻¹' S = S) {u V0 V1 : aW → ℝ}
    (hu : MemLp u 2 mu) (hV0 : MemLp V0 2 mu) (hV1 : MemLp V1 2 mu)
    (hw0 : aaK 0 V0 u S) (hw1 : aaK 1 V1 u S) :
    aaK 0 (fun p => fderiv ℝ T p e0 0 * V0 (T p)) (u ∘ T) S ∧
      aaK 1 (fun p => fderiv ℝ T p e1 0 * V0 (T p) + V1 (T p))
        (u ∘ T) S := by
  have hz {v psi : aW → ℝ} {j : Fin 2}
      (h : aaK j v u S) (hr : Qo ℝ ∞ psi)
      (hc : HasCompactSupport psi) (hs : tsupport psi ⊆ S) :
      (∫ p in S, psi p • v p) +
        (∫ p in S, fderiv ℝ psi p (EuclideanSpace.single j 1) • u p) = 0 := by
    have hh := h psi hr hc hs
    simp only [smul_eq_mul, mul_comm] at hh ⊢
    linarith
  constructor
  · intro phi hp hc hs
    have h := ozH T hT hi kJ hpos hpre u V0
      (hp.of_le (by simp))
    have hzero := hz hw0 (hp.comp hi) (hc.comp_homeomorph T.symm)
      (oAm T hpre hs)
    rw [hzero] at h
    change (∫ p in S, u (T p) * fderiv ℝ phi p e0) =
      -(∫ p in S, (fderiv ℝ T p e0 0 * V0 (T p)) * phi p)
    simp only [smul_eq_mul, mul_comm] at h ⊢
    linarith
  · intro phi hp hc hs
    have hsmooth := k9P T hi hp le_rfl
    have hsupp := oAm T hpre hs
    have hc' := hc.comp_homeomorph T.symm
    have hc0 : HasCompactSupport (dP3 T phi) := hc'.mul_left
    have hc1 : HasCompactSupport (dP2 T phi) := hc'.mul_left
    have hs0 : tsupport (dP3 T phi) ⊆ S :=
      tsupport_mul_subset_right.trans hsupp
    have hs1 : tsupport (dP2 T phi) ⊆ S :=
      tsupport_mul_subset_right.trans hsupp
    have h := ozJ T hT hi kJ hpos hpre hu hV0 hV1
      (hp.of_le (by simp))
    rw [hz hw0 hsmooth.1 hc0 hs0, hz hw1 hsmooth.2 hc1 hs1, add_zero] at h
    change (∫ p in S, u (T p) * fderiv ℝ phi p e1) =
      -(∫ p in S, (fderiv ℝ T p e1 0 * V0 (T p) + V1 (T p)) * phi p)
    simp only [smul_eq_mul, mul_comm] at h ⊢
    linarith
theorem jvA
    {E : Type*} [Qk E] [NormedSpace ℝ E] {V : aW → E}
    (T : aW ≃ₜ aW) (hT : Qo ℝ 1 T) (hi : Qo ℝ 1 T.symm)
    (kJ : ∀ p, T p 1 = p 1) (hpos : ∀ p, 0 < fderiv ℝ T p e0 0)
    (hpre : T ⁻¹' S = S) (hV : MemLp V 2 mu) (i : Fin 2) :
    MemLp (fun p => (fderiv ℝ T p (EuclideanSpace.single i 1) 0) • V (T p)) 2 mu := by
  let a := fun p : aW => fderiv ℝ T p (EuclideanSpace.single i 1) 0
  have ha : Continuous a :=
    (EuclideanSpace.proj (0 : Fin 2) : aW →L[ℝ] ℝ).continuous.comp
      ((hT.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨C, hC⟩ := aR3.exists_bound_of_continuousOn ha.continuousOn
  have htop : MemLp a ∞ mu := memLp_top_of_bound ha.aestronglyMeasurable C (by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    exact hC p (interior_subset hp))
  exact (h7P T hT hi kJ hpos hpre hV).smul htop
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped Manifold ContDiff
namespace PoincareMT.M64
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M] [CompactSpace M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem ovB
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    {e : Q.charts.Point → E}
    (he : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e)
    (hei : IsClosedEmbedding e) (yA : q6.aKE (n := (n + 1) + 1) e)
    {R : E →L[ℝ] aW} (hR : ∀ q, R (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {D : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e R c0 c1 H0 H1 (c9 / circumference) D)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point)
    (B : Q.charts.Point → E →L[ℝ] E →L[ℝ] ℝ) (hB : Continuous B)
    (hpos : ∀ q v, 0 ≤ B q v v) {modulus : ℝ} (aYI : 0 < modulus)
    (ai4 : ∀ C : ah9 (n := (n + 1) + 1)
        e R c0 c1 H0 H1 (c9 / circumference) D,
      A.annulus.anI B modulus ≤ C.annulus.anI B modulus) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : aW) (rho : ℝ), 0 < rho →
      closedBall a rho ⊆ S → ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
        A.annulus.b5w B a (rho * Real.exp (-s)) ≤
          C * A.annulus.czT a rho s := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  let : TopologicalSpace.PseudoMetrizableSpace Q.charts.Point :=
    hei.isInducing.pseudoMetrizableSpace
  obtain ⟨epsilon, hepsilon, C0, hC0, aAc⟩ :=
    uib g e he hei.isEmbedding yA B hB
  have hbounded : Bornology.IsBounded (range B) := (isCompact_range hB).isBounded
  obtain ⟨K, hK⟩ := hbounded.exists_norm_le
  have hbound (q : Q.charts.Point) : ‖B q‖ ≤ K := hK _ (mem_range_self q)
  let T := (max modulus modulus⁻¹) ^ 2
  have hT : 0 ≤ T := sq_nonneg _
  have hE := A.annulus.energy_nonneg B hpos
  let C := T * C0 + A.annulus.energy B / epsilon + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCC : T * C0 ≤ C := by dsimp only [C]; linarith [div_nonneg hE hepsilon.le]
  have hEC : A.annulus.energy B / epsilon ≤ C := by
    dsimp only [C]
    linarith [mul_nonneg hT hC0]
  refine ⟨C, hC, ?_⟩
  intro a rho jD hKS
  have a8Y := A.annulus.unh hei a jD hKS
  have bxN := uqO P Q he.continuous hR
    A a jD hKS
  filter_upwards [a8Y, bxN, ae_restrict_mem measurableSet_Icc]
    with s agL k9t hs
  let r := rho * Real.exp (-s)
  let v := fun x => cfN a rho (fun i p => A.annulus.column i p)
    (g8 x s)
  have hr : 0 < r := mul_pos jD (Real.exp_pos _)
  have a2A : r ≤ rho := mul_le_of_le_one_right jD.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))
  have hball : ball a r ⊆ S :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall a2A).trans hKS)
  have hang : 0 ≤ A.annulus.czT a rho s := A.annulus.um9 a rho s
  by_cases cQ : A.annulus.czT a rho s < epsilon
  · obtain ⟨gamma, w, hgc, hgp, hga, hv, -, -, hw, hwp, huni, hder⟩ := agL
    have hvp : Function.Periodic v c9 :=
      ufP a rho (fun i p => A.annulus.column i p) s
    have hUp : Function.Periodic (e ∘ gamma) c9 := fun x => congrArg e (hgp x)
    obtain ⟨hva, jvj, jvk, uqP, ozk⟩ :=
      umW w hw hwp (e ∘ gamma) v hUp hvp hv huni hder Real.pi
    have hwa (j : ℕ) : Qo ℝ 1 (fun x => w j (x + Real.pi)) :=
      (hw j).comp (contDiff_id.add contDiff_const)
    have uqQ : (∫ x in Icc (0 : ℝ) c9, ‖v (x + Real.pi)‖ ^ 2) < epsilon := by
      rw [ozk]
      exact cQ
    obtain ⟨cone, uqR⟩ := aAc (fun x => gamma (x + Real.pi))
      (hgc.comp (continuous_id.add continuous_const)) (hgp.add_const Real.pi)
      (fun j x => w j (x + Real.pi)) hwa (fun j => (hwp j).add_const Real.pi)
      jvj (fun x => v (x + Real.pi)) hva
      (by simpa +instances only [Function.comp_def, zero_add] using! uqP) jvk uqQ
    obtain ⟨W, hW0, hW1, hWm, hWc⟩ := k9t gamma hgc hgp hga cone
    have hlocal := A.uqS W hW0 hW1
      B hB hei.isEmbedding hbound hpos aYI (ai4 W) measurableSet_ball hball
      (cone.affineMap a r) (hei.isEmbedding.aestronglyMeasurable_comp_iff.mp
        (cone.ovT a hr).aestronglyMeasurable)
      (cone.dmv a r) (cone.ovU a hr) hWm hWc
    rw [cone.uh7 a hr B] at hlocal
    have uqT : cone.energy B ≤ C0 * A.annulus.czT a rho s := by
      simpa +instances only [ozk, amP.czT, v] using! uqR
    calc
      _ ≤ T * cone.energy B := hlocal
      _ ≤ T * (C0 * A.annulus.czT a rho s) := mul_le_mul_of_nonneg_left uqT hT
      _ = (T * C0) * A.annulus.czT a rho s := by ring
      _ ≤ C * A.annulus.czT a rho s := mul_le_mul_of_nonneg_right hCC hang
  · have abo : epsilon ≤ A.annulus.czT a rho s := le_of_not_gt cQ
    calc
      _ ≤ A.annulus.energy B :=
        A.annulus.oxW B hB hei.isEmbedding hbound hpos a r hball
      _ = (A.annulus.energy B / epsilon) * epsilon := (div_mul_cancel₀ _ hepsilon.ne').symm
      _ ≤ (A.annulus.energy B / epsilon) * A.annulus.czT a rho s :=
        mul_le_mul_of_nonneg_left abo (div_nonneg hE hepsilon.le)
      _ ≤ C * A.annulus.czT a rho s := mul_le_mul_of_nonneg_right hEC hang
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped Manifold ContDiff
namespace PoincareMT.M64
open Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "S" => interior pJ
local notation "E" => EuclideanSpace ℝ (Fin ((n + 1) + 1))
theorem upP
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    (e : Q.charts.Point → EuclideanSpace ℝ (Fin m))
    (he : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e) (hei : IsEmbedding e)
    (axK : EuclideanSpace ℝ (Fin m) →L[ℝ] aW)
    (bb9 : ∀ q, axK (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {degree : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e axK c0 c1 H0 H1 (c9 / circumference) degree)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point)
    (B : Q.charts.Point → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (hB : Continuous B)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hdiag : ∀ (q : Q.charts.Point) (v : TangentSpace (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = g.inner q v v)
    (modulus : ℝ)
    (ai4 : ∀ C : ah9 (n := (n + 1) + 1)
        e axK c0 c1 H0 H1 (c9 / circumference) degree,
      A.annulus.anI B modulus ≤ C.annulus.anI B modulus)
    (q : Q.charts.Point) {u : aW → E} {W : Fin 2 → aW → E}
    {p0 : aW} {R : ℝ} (hR : 0 < R) (hRS : closedBall p0 R ⊆ S)
    (hu : Continuous u)
    (huT : MapsTo u (closedBall p0 R) (extChartAt (𝓡 ((n + 1) + 1)) q).target)
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict (ball p0 R)))
    (hw : ∀ i j, aaK i (fun p => W i p j) (fun p => u p j) (ball p0 R))
    (hmap : EqOn ((extChartAt (𝓡 ((n + 1) + 1)) q).symm ∘ u)
      A.annulus.map (closedBall p0 R)) :
    ∃ rho : ℝ, 0 < rho ∧ rho < R ∧
      ∀ phi : aW → E, ContDiff ℝ ∞ phi →
        tsupport phi ⊆ ball p0 ((rho / 4) * Real.exp (-1)) →
        let G := g.c7 (extChartAt (𝓡 ((n + 1) + 1)) q).symm
        let rate := fun p =>
          (modulus * (fderiv ℝ G (u p) (phi p) (W 0 p) (W 0 p) +
              2 * G (u p) (W 0 p) (fderiv ℝ phi p (EuclideanSpace.single 0 1))) +
            modulus⁻¹ * (fderiv ℝ G (u p) (phi p) (W 1 p) (W 1 p) +
              2 * G (u p) (W 1 p) (fderiv ℝ phi p (EuclideanSpace.single 1 1)))) / 2
        IntegrableOn rate (ball p0 (rho / 2)) ∧ (∫ p in ball p0 (rho / 2), rate p) = 0 := by
  obtain ⟨rho, jD, atx, upQ⟩ := upR P Q
    e he axK bb9 A q hR hRS hu.continuousOn huT hW hw hmap
  have cQ : closedBall p0 rho ⊆ closedBall p0 R := closedBall_subset_closedBall atx.le
  have jvz (i : Fin 2) : MemLp (W i) 2 (volume.restrict (ball p0 rho)) :=
    (hW i).mono_measure (Measure.restrict_mono (ball_subset_ball atx.le) le_rfl)
  have k9e (i : Fin 2) (j : Fin ((n + 1) + 1)) :
      aaK i (fun p => W i p j) (fun p => u p j) (ball p0 rho) :=
    (hw i j).restrict isOpen_ball (ball_subset_ball atx.le)
  refine ⟨rho, jD, atx, ?_⟩
  intro phi hp hs
  obtain ⟨epsilon, hepsilon, upS⟩ := upQ phi hp hs
  obtain ⟨eta, K, jh, hK, hKt, hrange⟩ := oyO
    (isCompact_closedBall p0 rho) hu.continuousOn hp.continuous.continuousOn
    (isOpen_extChartAt_target q) (huT.mono cQ Subset.rfl)
  have kF : closedBall p0 (rho / 2) ⊆ closedBall p0 rho :=
    closedBall_subset_closedBall (half_le_self jD.le)
  have hWH (i : Fin 2) : MemLp (W i) 2 (volume.restrict (ball p0 (rho / 2))) :=
    (jvz i).mono_measure
      (Measure.restrict_mono (ball_subset_ball (half_le_self jD.le)) le_rfl)
  have aRK := unH g q modulus u phi hu hp W
    p0 (rho / 2) hWH hK hKt jh (fun t ht p hp => hrange t ht (kF hp))
  refine ⟨aRK.1, ?_⟩
  apply IsLocalMin.hasDerivAt_eq_zero ?_ aRK.2
  filter_upwards [ball_mem_nhds (0 : ℝ) (lt_min hepsilon jh)] with t ht
  have ht' : |t| < min epsilon eta := by
    simpa only [mem_ball, Real.dist_eq, sub_zero] using ht
  obtain ⟨r, -, hrl, hrh, C, hC0, hC1, hCm, hCc⟩ :=
    upS t (ht'.trans_le (min_le_left _ _))
  exact A.upT C hC0 hC1 g he hei B hB hb hdiag
    modulus (ai4 C) q jD (cQ.trans hRS) hrl hrh hu.continuousOn hp hs
    jvz k9e (hmap.mono cQ) jh hK hKt hrange t
    (ht'.trans_le (min_le_right _ _)) hCm hCc
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set MeasureTheory
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "Strip" => preimage (fun p : aW => p 1) (Ioo (0 : ℝ) 1)
theorem ugC
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (gamma : ℝ → P.charts.Point)
    (kN : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 gamma)
    (p8 : Function.Periodic gamma c9) (a0y : aKM P gamma time)
    (q : Q.circle.Point) (sigma : aZI)
    {c1 : ℝ → Q.charts.Point}
    (A : agw (Q.flow.metric time)
      ((anB Q q ∘ gamma) ∘ sigma.map) c1)
    (hA : Qj (𝓡 2) (𝓡 ((n + 1) + 1)) 1 A.map Strip)
    {r : ℝ} (hr : 0 < r) :
    r * circumference ^ 2 / (2 * c9) ≤
      cav (Q.flow.metric time) A r := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let := Q.charts.chartedSpace
  obtain ⟨D, hmap, zQ⟩ := ugb Q time A hr
  have hfst : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 (n + 1)) 1
      (Prod.fst : Q.charts.Point → P.charts.Point) :=
    (contMDiff_fst.comp Q.charts.aI7).of_le (by simp)
  have hD : Qj (𝓡 2) (𝓡 (n + 1)) 1 D.map Strip := by
    rw [hmap]
    exact hfst.comp_contMDiffOn hA
  exact (ugD P time gamma kN p8
    a0y sigma D hD hr (D.fJ6 r)).trans zQ
theorem ugu
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (gamma : ℝ → P.charts.Point)
    (kN : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 gamma)
    (p8 : Function.Periodic gamma c9) (a0y : aKM P gamma time)
    (q : Q.circle.Point) (sigma : aZI)
    {c1 : ℝ → Q.charts.Point}
    (A : agw (Q.flow.metric time)
      ((anB Q q ∘ gamma) ∘ sigma.map) c1)
    (hA : Qj (𝓡 2) (𝓡 ((n + 1) + 1)) 1 A.map Strip)
    {r E : ℝ} (hr : 0 < r)
    (hbound : cav (Q.flow.metric time) A r ≤ E) :
    r ≤ (2 * c9 * E) / circumference ^ 2 := by
  have hh := (ugC P Q time
    gamma kN p8 a0y q sigma A hA hr).trans hbound
  have hP : 0 < 2 * c9 := by unfold c9; positivity
  have hi := (div_le_iff₀ hP).mp hh
  apply (le_div_iff₀ (sq_pos_of_pos P.circle.positive)).mpr
  nlinarith
end PoincareMT.M64
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ukX
    {H W : Plane → ℝ} (hHc : Continuous H)
    (hHs : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hWs : Qo ℝ ∞ W) {U : Set Plane} (hUo : IsOpen U)
    (h7r : U ⊆ aaP)
    (zF : ∀ x ∈ U, HasFDerivAt W (bqy D H x) x)
    (hinj : InjOn (bSB H W) U) {p : Plane} (hp : p ∈ U) :
    D.gradient H p ≠ 0 := by
  obtain ⟨e, a, lambda, ha, hap, he, -, -, aaY, d7⟩ :=
    k70 g p
  let C := Complex.orthonormalBasisOneI.repr
  let q : Qf ℂ Plane := C.toHomeomorph.toOpenPartialHomeomorph.trans e
  let z : ℂ := C.symm a
  let F : ℂ → ℂ := C.symm ∘ bSB H W ∘ q
  let S : Set ℂ := q.source ∩ q ⁻¹' U
  have hzq : z ∈ q.source := by
    refine ⟨mem_univ _, ?_⟩
    change C (C.symm a) ∈ e.source
    rwa [C.apply_symm_apply]
  have hqz : q z = p := by
    change e (C (C.symm a)) = p
    rw [C.apply_symm_apply, hap]
  have hzS : z ∈ S := ⟨hzq, by change q z ∈ U; rwa [hqz]⟩
  have hSo : IsOpen S := q.isOpen_inter_preimage hUo
  have hqt : Tendsto q (𝓝 z) (𝓝 p) := hqz ▸ (q.continuousAt hzq).tendsto
  have hqS (y : ℂ) (hy : y ∈ S) : Qn ℝ ∞ (q : ℂ → Plane) y :=
    ((contMDiffOn_iff_contDiffOn.mp he).contDiffAt
      (e.open_source.mem_nhds hy.1.2)).comp y C.contDiff.contDiffAt
  have eHg (x : Plane) (hx : x ∈ U) : Qn ℝ ∞ (bSB H W) x :=
    (((contMDiffOn_iff_contDiffOn.mp hHs).contDiffAt
      (a5t.mem_nhds (h7r hx))).smul contDiffAt_const).add
        (hWs.contDiffAt.smul contDiffAt_const)
  have hFS (y : ℂ) (hy : y ∈ S) : Qn ℝ ∞ F y :=
    C.symm.contDiff.contDiffAt.comp y ((eHg _ hy.2).comp y (hqS y hy))
  have hFi : InjOn F S := by
    intro x hx y hy hxy
    apply q.injOn hx.1 hy.1
    exact hinj hx.2 hy.2 (C.symm.injective hxy)
  have hFo (y : ℂ) (hy : y ∈ S) : 𝓝 (F y) ≤ map F (𝓝 y) := by
    have h := uiP D hHc hHs ab7 hinner o9 hWs (h7r hy.2)
      (eventually_of_mem (hUo.mem_nhds hy.2) fun x hx => zF x hx)
    have hm := Filter.map_mono (m := C.symm) h
    have hCn : map C.symm (𝓝 (bSB H W (q y))) =
        𝓝 (C.symm (bSB H W (q y))) :=
      C.symm.toHomeomorph.map_nhds_eq _
    rw [hCn, ← q.map_nhds_eq hy.1, map_map, map_map] at hm
    exact hm
  have hi := owb D hHc hHs ab7 hinner o9 (h7r hp)
  rw [eventually_nhdsWithin_iff] at hi
  have hFp : ∀ᶠ y in 𝓝[≠] z,
      Qn ℝ ∞ F y ∧ IsConformalMap (fderiv ℝ F y) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hSo.mem_nhds hzS, hqt.eventually hi] with y hy gug hyz
    have hneq : q y ≠ p := fun heq => hyz (q.injOn hy.1 hzq (heq.trans hqz.symm))
    have oR : D.gradient H (q y) ≠ 0 := by
      intro hzero
      apply gug hneq
      ext v
      have h := D.aha H (q y) v
      rw [hzero, map_zero, zero_apply] at h
      simpa only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace,
        ContinuousLinearMap.comp_apply, zero_apply] using! h.symm
    refine ⟨hFS y hy, ?_⟩
    have hHS := (contMDiffOn_iff_contDiffOn.mp hHs).contDiffAt
      (a5t.mem_nhds (h7r hy.2))
    have dmw : HasFDerivAt (bSB H W)
        (fet D H (q y)) (q y) :=
      ((hHS.differentiableAt (by simp)).hasFDerivAt.smul_const _).add
        ((zF _ hy.2).smul_const _)
    have heS := (contMDiffOn_iff_contDiffOn.mp he).contDiffAt
      (e.open_source.mem_nhds hy.1.2)
    have hqD := (heS.differentiableAt (by simp)).hasFDerivAt.comp y C.hasFDerivAt
    have hFD := C.symm.hasFDerivAt.comp y (dmw.comp y hqD)
    change HasFDerivAt F _ y at hFD
    apply (isConformalMap_iff _).mpr
    refine ⟨g.inner (q y) (D.gradient H (q y)) (D.gradient H (q y)) * lambda (C y),
      mul_pos (g.pos _ _ oR) (aaY _ hy.1.2), ?_⟩
    intro v w
    rw [hFD.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_coe, LinearIsometryEquiv.inner_map_map]
    rw [k71]
    have hm := d7 (C y) hy.1.2 (C v) (C w)
    simp only [RiemannianMetric.c7, mfderiv_eq_fderiv,
      ContinuousLinearMap.bilinearComp_apply] at hm
    erw [hm, C.inner_map_map]
    ring
  have ow9 := ukD hSo
    (fun y hy => (hFS y hy).continuousAt.continuousWithinAt) hFi hFo hzS (hFS z hzS) hFp
  intro hzero
  have hL : fet D H p = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change fet D H p v = 0
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [k71, hzero, map_zero, zero_mul]
  have hHS := (contMDiffOn_iff_contDiffOn.mp hHs).contDiffAt
    (a5t.mem_nhds (h7r hp))
  have dmw : HasFDerivAt (bSB H W) (fet D H p) p :=
    ((hHS.differentiableAt (by simp)).hasFDerivAt.smul_const _).add
      ((zF p hp).smul_const _)
  have hFD := C.symm.hasFDerivAt.comp z
    ((hqz.symm ▸ dmw).comp z ((hqS z hzS).differentiableAt (by simp)).hasFDerivAt)
  change HasFDerivAt F _ z at hFD
  have asP : fderiv ℝ F z = 0 := by
    rw [hFD.fderiv]
    simp only [hqz, hL, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  rw [asP] at ow9
  have h01 : (0 : ℂ) = 1 := ow9 rfl
  exact zero_ne_one h01
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
theorem uFk
    {gamma : ℝ → d6} {T r : ℝ} (hr : 0 < r) (hrT : r < T)
    (hinj : InjOn gamma (Ico 0 T))
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6) (hbase : H 0 = gamma 0)
    (mJ : ∀ s : ℝ, H (s, 0) = gamma s)
    (aEv : ∀ s : ℝ, H (0, s) = gamma (T - s))
    (F : Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (hsource : ∀ i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (F i).source)
    (hFi : ∀ i, ContDiffOn ℝ ∞ (F i).symm (F i).target)
    (fO : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (s, 0) = H (aey 0 i (s, 0)))
    (kJ : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (0, s) = H (aey 0 i (0, s)))
    (aus : ∀ i,
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
        H '' (H.source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2})) (positive terminal : Bool) :
    let selected := if terminal then (positive, true) else (true, positive)
    let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
    let caps (i : Bool × Bool) :=
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
    let C := ⋃ i, ⋃ (_ : occupied i), caps i
    ∃ N : Set d6,
      IsOpen N ∧ gamma (if terminal then T - r else r) ∈ N ∧
      N ∩ C ⊆ caps selected ∧
      N ∩ frontier (caps selected) ⊆ gamma '' Icc 0 T ∪
        (fun t : ℝ => F selected ((1 - t) * r, t * r)) '' Icc (0 : ℝ) 1 ∧
      F selected (if terminal then (r, 0) else (0, r)) ∉ N := by
  classical
  dsimp only
  let selected := if terminal then (positive, true) else (true, positive)
  let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
  let caps (i : Bool × Bool) :=
    F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
  obtain ⟨face, hc, hz, ho, ht, _⟩ :=
    d61 (F selected) hr
      (hsource selected) (hF selected) (hFi selected)
  let other : Fin 3 := if terminal then 2 else 1
  let foreign := ⋃ i : Bool × Bool, ⋃ (_ : occupied i ∧ i ≠ selected), caps i
  let K := foreign ∪ (face.boundary other).map '' Icc (0 : ℝ) 1
  have lf7 : IsCompact foreign := isCompact_iUnion (fun i =>
    isCompact_iUnion (fun _ => d6Y (F i) (hsource i)))
  have hK : IsCompact K := lf7.union
    (isCompact_Icc.image_of_continuousOn (face.boundary other).smooth.continuousOn)
  have htip : F selected (if terminal then (0, r) else (r, 0)) =
      gamma (if terminal then T - r else r) := by
    cases terminal
    · simpa [selected, awP, mJ] using
        fO (true, positive) r ⟨hr.le, le_rfl⟩
    · simpa [selected, awP, aEv] using
        kJ (positive, true) r ⟨hr.le, le_rfl⟩
  have hpK : gamma (if terminal then T - r else r) ∉ K := by
    rintro (lf8 | iaO)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp lf8
      obtain ⟨⟨hio, hineq⟩, hi⟩ := mem_iUnion.mp hi
      exact hineq (oIb hr hrT hinj H hbase mJ aEv
        F fO kJ aus positive terminal i hio hi)
    · obtain ⟨t, htr, htp⟩ := iaO
      have htr' : t * r ∈ Icc (0 : ℝ) r :=
        ⟨mul_nonneg htr.1 hr.le, by nlinarith [htr.2]⟩
      rw [← htip] at htp
      cases terminal
      · change (face.boundary 1).map t = F selected (r, 0) at htp
        rw [ho] at htp
        have hs0 : (0, t * r) ∈ (F selected).source :=
          hsource selected ⟨le_rfl, htr'.1, by simpa using htr'.2⟩
        have hs1 : (r, 0) ∈ (F selected).source :=
          hsource selected ⟨hr.le, le_rfl, by simp⟩
        have h := congrArg Prod.fst ((F selected).injOn hs0 hs1 htp)
        exact hr.ne h
      · change (face.boundary 2).map t = F selected (0, r) at htp
        rw [ht] at htp
        have hs0 : (t * r, 0) ∈ (F selected).source :=
          hsource selected ⟨htr'.1, le_rfl, by simpa using htr'.2⟩
        have hs1 : (0, r) ∈ (F selected).source :=
          hsource selected ⟨le_rfl, hr.le, by simp⟩
        have h := congrArg Prod.snd ((F selected).injOn hs0 hs1 htp)
        exact hr.ne h
  refine ⟨Kᶜ, hK.isClosed.isOpen_compl, hpK, ?_, ?_, ?_⟩
  · rintro z ⟨hzK, hzC⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzC
    obtain ⟨hio, hi⟩ := mem_iUnion.mp hi
    by_cases his : i = selected
    · subst i
      exact hi
    · exact False.elim (hzK (Or.inl (mem_iUnion.mpr
        ⟨i, mem_iUnion.mpr ⟨⟨hio, his⟩, hi⟩⟩)))
  · rintro z ⟨hzK, avH⟩
    rw [← hc, face.bLg] at avH
    obtain ⟨k, t, htr, rfl⟩ := mem_iUnion.mp avH
    by_cases hko : k = other
    · exact False.elim (hzK (Or.inr ⟨t, htr, by rw [hko]⟩))
    by_cases hk0 : k = 0
    · right
      exact ⟨t, htr, by rw [hk0, hz]⟩
    left
    have htr' : t * r ∈ Icc (0 : ℝ) r :=
      ⟨mul_nonneg htr.1 hr.le, by nlinarith [htr.2]⟩
    cases terminal
    · have hk : k = 2 := by fin_cases k <;> simp_all [other]
      rw [hk, ht, fO selected _ htr']
      have heq : H (aey 0 selected (t * r, 0)) = gamma (t * r) := by
        simp [selected, awP, mJ]
      rw [heq]
      exact ⟨t * r, ⟨htr'.1, htr'.2.trans hrT.le⟩, rfl⟩
    · have hk : k = 1 := by fin_cases k <;> simp_all [other]
      rw [hk, ho, kJ selected _ htr']
      have heq : H (aey 0 selected (0, t * r)) = gamma (T - t * r) := by
        simp [selected, awP, aEv]
      rw [heq]
      exact ⟨T - t * r, ⟨by linarith [htr'.2], by linarith [htr'.1]⟩, rfl⟩
  · intro hzK
    apply hzK
    right
    refine ⟨1, by norm_num, ?_⟩
    cases terminal
    · change (face.boundary 1).map 1 = F selected (0, r)
      simpa only [one_mul] using ho 1
    · change (face.boundary 2).map 1 = F selected (r, 0)
      simpa only [one_mul] using ht 1
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
open aeO
namespace PoincareMT
open Classical in
theorem lf5
    (H : Qf (ℝ × ℝ) d6) (r : ℝ)
    (face : Bool × Bool → auq d6) (positive : Bool)
    (C : Bool × Bool → Qf d6 d6)
    (b : Bool × Bool → AffineBasis (Fin 3) ℝ d6)
    (hC : ∀ i, Qj (𝓡 2) (𝓡 2) ∞ (C i) (C i).source)
    (hCi : ∀ i, Qj (𝓡 2) (𝓡 2) ∞ (C i).symm (C i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (C i).source)
    (o7 : ∀ i, (face i).carrier = C i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = C i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hsub : ∀ i, (face i).carrier ⊆ H '' (H.source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (kJ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((face i).boundary 1).map t =
      H (aey 0 i (0, t * r)))
    (fO : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((face i).boundary 2).map t =
      H (aey 0 i (t * r, 0)))
    (ahd : ∀ i t, ((face i).boundary 0).map t =
      (1 - t) • H (aey 0 i (r, 0)) +
        t • H (aey 0 i (0, r)))
    {U K R : Set d6}
    (aQm : (fun t : ℝ => H (0, t * r)) '' Icc 0 1 ∪
      (fun t : ℝ => H (t * r, 0)) '' Icc 0 1 ⊆ K)
    (hremove : (⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)),
      (face i).carrier) ⊆ R)
    (hcover : ∀ p ∈ closure U ∩ K, ∃ W : Set d6,
      IsOpen W ∧ p ∈ W ∧ W ∩ closure U ⊆ R)
    (T : vE) (hT : T.tobzA.support = closure (U \ R)) :
    ∃ lines : List (Plane →ᵃ[ℝ] ℝ),
      (∀ l ∈ lines, Function.Surjective l) ∧
      (T.ac7 lines).tobzA.support = T.tobzA.support ∧
      ∀ i, (if positive then i = (true, true) else i ≠ (true, true)) →
        ∀ t : (T.ac7 lines).Triangle,
          aqX (OpenPartialHomeomorph.refl d6)
            (C i) (acE (T.ac7 lines) t) (b i) := by
  let p (i : Bool × Bool) := H (aey 0 i (r, 0))
  let q (i : Bool × Bool) := H (aey 0 i (0, r))
  have lgV (i : Bool × Bool) :
      ((face i).boundary 0).map '' Icc (0 : ℝ) 1 = segment ℝ (p i) (q i) := by
    rw [segment_eq_image]
    exact image_congr (fun t _ => ahd i t)
  choose l hsurj w8 using fun i : Bool × Bool =>
    Poincare.Topology.Plane.dQE (p i) (q i)
  let lines := (Finset.univ : Finset (Bool × Bool)).toList.map l
  have hmem (i : Bool × Bool) : l i ∈ lines := List.mem_map.mpr ⟨i, by simp, rfl⟩
  have kS := uD1 H r face positive
    hsub kJ fO ahd
    (fun i => ⟨C i, b i, hC i, hCi i, hsource i, o7 i, fq i⟩)
    aQm hremove hcover
  refine ⟨lines, ?_, T.bxH lines, ?_⟩
  · intro k hk
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
    exact hsurj i
  intro i hi t
  let S := T.ac7 lines
  let A := convexHull ℝ (range (acE S t))
  let chord := segment ℝ (p i) (q i)
  have hAT : A ⊆ closure (U \ R) := by
    have h := aMZ S t
    rw [T.bxH, hT] at h
    exact h
  have hbound : A ∩ (face i).carrier ⊆ chord := by
    dsimp only [chord]
    rw [← lgV]
    exact (inter_subset_inter_left _ hAT).trans (kS i hi)
  have uPr : chord ⊆ (face i).carrier := by
    dsimp only [chord]
    rw [← lgV]
    exact ((face i).aPE 0).trans
      (face i).aoL.frontier_subset
  have heq : A ∩ (face i).carrier = A ∩ chord := by
    apply Subset.antisymm
    · exact fun z hz => ⟨hz.1, hbound hz⟩
    · exact fun z hz => ⟨hz.1, uPr hz.2⟩
  have hmono := T.dNG lines (hmem i)
  have kH : (∀ k, 0 ≤ l i (acE S t k)) ∨
      (∀ k, l i (acE S t k) ≤ 0) := by
    have aeu (k : Fin 3) : acE S t k ∈ S.azs t.1 := by
      change _ ∈ convexHull ℝ (S.position '' (t.1 : Set S.Vertex))
      rw [← aJD]
      exact subset_convexHull ℝ _ (mem_range_self _)
    rcases hmono.d4w S t with hpos | hneg
    · exact Or.inl (fun k => hpos _ (aeu k))
    · exact Or.inr (fun k => hneg _ (aeu k))
  apply aqX.jym
    (OpenPartialHomeomorph.refl d6) (C i) (acE S t) (b i)
    (subset_univ _) (hsource i) chord (convex_segment _ _) ?_ (l i) (hsurj i)
    kH (w8 i) 0 ?_
  · simpa only [OpenPartialHomeomorph.refl_apply, image_id, ← o7] using heq
  · simp only [OpenPartialHomeomorph.refl_apply, image_id, ← o7]
    apply hbound.trans
    dsimp only [chord]
    rw [← lgV, fq]
    rw [image_comp]
    apply image_mono
    unfold affineSegment
    apply subset_of_eq
    congr 1
    funext u
    simp [adz, AffineMap.lineMap_apply, add_comm]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Matrix ENNReal Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oEI
    (G : RiemannianMetric 2 d6)
    {base alpha beta : ℝ → d6}
    (hb : Qo ℝ ∞ base) (ha : Qo ℝ ∞ alpha) (hc : Qo ℝ ∞ beta)
    {D A B p : ℝ} (hD : 0 < D) (hA : 0 < A) (hB : 0 < B) (hp : p ∈ Ioo 0 D)
    (hbi : InjOn base (Icc 0 D)) (hai : InjOn alpha (Icc 0 A))
    (hci : InjOn beta (Icc 0 B))
    (bqE : base 0 = alpha 0) (bqF : base D = beta 0)
    (nZ : alpha A = beta B)
    (aM6 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 A, base s = alpha t → s = 0 ∧ t = 0)
    (aO8 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 B, base s = beta t → s = D ∧ t = 0)
    (ao6 : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B, alpha s = beta t → s = A ∧ t = B)
    (dAI : ∀ t ∈ Ioo 0 A, deriv alpha t ≠ 0)
    (bVF : ∀ t ∈ Ioo 0 B, deriv beta t ≠ 0)
    (aVI : G.og alpha (Ioo 0 A)) (aVJ : G.og beta (Ioo 0 B))
    (daq : LinearIndependent ℝ (![deriv base 0, deriv alpha 0] : Fin 2 → d6))
    (dar : LinearIndependent ℝ (![-deriv base D, deriv beta 0] : Fin 2 → d6))
    (ldm : ‖base 0‖ = 1) (ceo : ‖base D‖ = 1)
    (bvC : 0 < inner ℝ (base 0) (deriv alpha 0))
    (bAj : 0 < inner ℝ (base D) (deriv beta 0))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V)
    (hfU : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hfV : frontier V = frontier U) (hK : Qi (closure U))
    (hsub : closure U ⊆ ap4)
    {gamma : ℝ → d6} {L : ℝ}
    (kN : Ql gamma (Icc 0 L)) (hginj : InjOn gamma (Icc 0 L))
    (hg0 : gamma 0 = base p) (hgL : gamma L = alpha A)
    (abP : MapsTo gamma (Icc 0 L) (closure U))
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t →
      ∀ tau : ℝ → d6, Ql tau (Icc 0 1) →
        tau 0 = gamma s → tau 1 = gamma t → MapsTo tau (Icc 0 1) (closure U) →
        ENNReal.ofReal (t - s) ≤ a7Q G tau 0 1) :
    ∀ u ∈ Ioo 0 L, gamma u ∉ alpha '' Icc 0 A ∪ beta '' Icc 0 B := by
  have oEJ : Qi (base '' Icc 0 D) := isCompact_Icc.image hb.continuous
  have oEK : Qi (alpha '' Icc 0 A) := isCompact_Icc.image ha.continuous
  have oEL : Qi (beta '' Icc 0 B) := isCompact_Icc.image hc.continuous
  have bx7 : base 0 ∉ beta '' Icc 0 B := by
    rintro ⟨t, ht, heq⟩
    exact hD.ne (aO8 0 ⟨le_rfl, hD.le⟩ t ht heq.symm).1
  have uFw : base D ∉ alpha '' Icc 0 A := by
    rintro ⟨t, ht, heq⟩
    exact hD.ne' (aM6 D ⟨hD.le, le_rfl⟩ t ht heq.symm).1
  have uFx (u : ℝ) (hu : u ∈ Ioo 0 L) : gamma u ≠ alpha 0 := by
    rw [← bqE]
    apply oDO G hb ha hD hA
      hbi hai bqE.symm daq oEL bx7 hU hV hdisj
      (by simpa only [union_assoc] using hfU) hfV ldm bvC hsub
      kN abP hlip hmin hu
  let fLo := fun t : ℝ => base (D - t)
  have hr : Qo ℝ ∞ fLo := hb.comp (contDiff_const.sub contDiff_id)
  have hri : InjOn fLo (Icc 0 D) := by
    intro s hs t ht heq
    have hh := hbi (show D - s ∈ Icc 0 D from ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (show D - t ∈ Icc 0 D from ⟨by linarith [ht.2], by linarith [ht.1]⟩) heq
    linarith
  have aNN : fLo '' Icc 0 D = base '' Icc 0 D := by
    change (base ∘ fun t => D - t) '' Icc 0 D = _
    rw [image_comp, image_const_sub_Icc]
    simp only [sub_self, sub_zero]
  have bBO : fLo 0 = base D := by simp only [fLo, sub_zero]
  have epP : deriv fLo 0 = -deriv base D := by
    have hd : HasDerivAt base (deriv base D) (D - 0) := by
      simpa only [sub_zero] using (hb.differentiable (by simp) D).hasDerivAt
    have hh := hd.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_sub D)
    simpa only [fLo, Function.comp_def, id_eq, neg_one_smul] using hh.deriv
  have uFy (u : ℝ) (hu : u ∈ Ioo 0 L) : gamma u ≠ beta 0 := by
    rw [← bqF, ← bBO]
    apply oDO G hr hc hD hB
      hri hci (by rw [bBO]; exact bqF.symm)
      (by simpa only [epP] using dar) oEK
      (by simpa only [bBO] using uFw) hU hV hdisj
      (by simpa only [aNN, union_assoc, union_left_comm, union_comm] using hfU)
      hfV (by simpa only [bBO] using ceo)
      (by simpa only [bBO] using bAj) hsub kN abP hlip hmin hu
  have cHL : ∀ u ∈ Ioo 0 L, gamma u ∉ alpha '' Icc 0 A := by
    apply oEM G ha hai dAI aVI
      (oEJ.union oEL) _ hU hV hdisj
      (by simpa only [union_assoc, union_left_comm, union_comm] using hfU) hfV
      hK kN hginj abP hlip hmin _ hgL uFx
    · intro t ht hmem
      rcases hmem with ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩
      · exact ht.1.ne' (aM6 s hs t (Ioo_subset_Icc_self ht) heq).2
      · exact ht.2.ne (ao6 t (Ioo_subset_Icc_self ht) s hs heq.symm).1
    · rintro ⟨t, ht, heq⟩
      exact hp.1.ne' (aM6 p (Ioo_subset_Icc_self hp) t ht (hg0.symm.trans heq.symm)).1
  have cAb : ∀ u ∈ Ioo 0 L, gamma u ∉ beta '' Icc 0 B := by
    apply oEM G hc hci bVF aVJ
      (oEJ.union oEK) _ hU hV hdisj
      (by simpa only [union_assoc, union_left_comm, union_comm] using hfU) hfV
      hK kN hginj abP hlip hmin _ (hgL.trans nZ) uFy
    · intro t ht hmem
      rcases hmem with ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩
      · exact ht.1.ne' (aO8 s hs t (Ioo_subset_Icc_self ht) heq).2
      · exact ht.2.ne (ao6 s hs t (Ioo_subset_Icc_self ht) heq).2
    · rintro ⟨t, ht, heq⟩
      exact hp.2.ne (aO8 p (Ioo_subset_Icc_self hp) t ht (hg0.symm.trans heq.symm)).1
  intro u hu hmem
  exact hmem.elim (cHL u hu) (cAb u hu)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem uIE
    (N : ajz)
    (F : Qf d6 d6)
    {e : d6 → d6} (hFe : EqOn F e F.source)
    (hFi : Qj (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    {v : d6} (hv : v ∈ F.source) (he : Qq ℝ e v)
    {beta : ℝ → d6} {s : ℝ} (hb : Qn ℝ ∞ beta s)
    (j6 : beta s = e v)
    (afr : ∀ w : d6,
      N.metric.c7 e v v w = inner ℝ v w)
    (hangle : N.metric.agT (e v) (fderiv ℝ e v v) (deriv beta s) < Real.pi / 2) :
    ∀ᶠ b in 𝓝[<] s, ‖F.symm (beta b)‖ < ‖v‖ := by
  have ht : beta s ∈ F.target := by
    rw [j6, ← hFe hv]
    exact F.map_source hv
  let u : ℝ → d6 := F.symm ∘ beta
  have huv : u s = v := by
    change F.symm (beta s) = v
    rw [j6, ← hFe hv, F.left_inv hv]
  have hu : Qn ℝ ∞ u s :=
    ((contMDiffOn_iff_contDiffOn.mp hFi).contDiffAt (F.open_target.mem_nhds ht)).comp s hb
  have hlift : (fun b => e (u b)) =ᶠ[𝓝 s] beta := by
    filter_upwards [hb.continuousAt.preimage_mem_nhds (F.open_target.mem_nhds ht)] with b hbF
    change e (F.symm (beta b)) = beta b
    rw [← hFe (F.map_target hbF), F.right_inv hbF]
  have he' : Qq ℝ e (u s) := huv.symm ▸ he
  have kO3 : ∀ w : d6,
      N.metric.c7 e (u s) (u s) w = inner ℝ (u s) w := by
    simpa only [huv] using afr
  have kMI : N.metric.agT (e (u s))
      (fderiv ℝ e (u s) (u s)) (deriv beta s) < Real.pi / 2 := by
    have h := congrArg (fun x : d6 => N.metric.agT (e x)
      (fderiv ℝ e x x : d6) (deriv beta s : d6)) huv
    exact h.trans_lt hangle
  have tO := uFV N he'
    (hu.differentiableAt (by simp)).hasDerivAt
    (hb.differentiableAt (by simp)).hasDerivAt hlift kO3 kMI
  simpa only [huv, u, Function.comp_apply] using tO
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Matrix
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
theorem oGG
    {J : Type*} [Finite J] (alpha beta : J → ℝ → d6)
    (A B : J → ℝ) (K : J → Set d6)
    (ha : ∀ j, ContDiff ℝ ∞ (alpha j)) (hb : ∀ j, ContDiff ℝ ∞ (beta j))
    (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 < B j)
    (hai : ∀ j, InjOn (alpha j) (Icc 0 (A j)))
    (hbi : ∀ j, InjOn (beta j) (Icc 0 (B j)))
    (hbase : ∀ j, beta j 0 = alpha j 0)
    (hind : ∀ j, LinearIndependent ℝ
      (![deriv (alpha j) 0, deriv (beta j) 0] : Fin 2 → d6))
    (hK : ∀ j, IsCompact (K j)) (hpK : ∀ j, alpha j 0 ∉ K j)
    (aDj : Function.Injective (fun j => alpha j 0))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V)
    (hfU : ∀ j, frontier U = alpha j '' Icc 0 (A j) ∪ beta j '' Icc 0 (B j) ∪ K j)
    (hfV : frontier V = frontier U) :
    ∃ (H : J → OpenPartialHomeomorph (ℝ × ℝ) d6) (r : J → ℝ)
      (F : J → Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
      (W : J → Set d6) (positive : J → Bool),
      let C (j : J) (i : Bool × Bool) :=
        F j i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r j}
      let D (j : J) := ⋃ i,
        ⋃ (_ : if positive j then i = (true, true) else i ≠ (true, true)), C j i
      (∀ j,
        0 < r j ∧ r j ≤ min (A j) (B j) / 3 ∧ (0 : ℝ × ℝ) ∈ (H j).source ∧
        H j 0 = alpha j 0 ∧
        ContDiffOn ℝ ∞ (H j) (H j).source ∧ ContDiffOn ℝ ∞ (H j).symm (H j).target ∧
        (∀ s : ℝ, H j (s, 0) = alpha j s) ∧ (∀ s : ℝ, H j (0, s) = beta j s) ∧
        (∀ i : Bool × Bool, ∀ s ∈ Icc (0 : ℝ) (r j),
          aey 0 i (s, 0) ∈ (H j).source ∧
          aey 0 i (0, s) ∈ (H j).source) ∧
        (∀ q ∈ (H j).source, H j q ∈ frontier U ↔
          (q.1 = 0 ∧ 0 ≤ q.2) ∨ (0 ≤ q.1 ∧ q.2 = 0)) ∧
        (∀ q ∈ (H j).source, H j q ∈ closure U ↔
          if positive j then 0 ≤ q.1 ∧ 0 ≤ q.2 else q.1 ≤ 0 ∨ q.2 ≤ 0) ∧
        (∀ i,
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r j} ⊆ (F j i).source ∧
          (F j i).target ⊆ (H j).target ∧
          ContDiffOn ℝ ∞ (F j i) (F j i).source ∧
          ContDiffOn ℝ ∞ (F j i).symm (F j i).target ∧
          (∀ s ∈ Icc (0 : ℝ) (r j), F j i (s, 0) = H j (aey 0 i (s, 0))) ∧
          (∀ s ∈ Icc (0 : ℝ) (r j), F j i (0, s) = H j (aey 0 i (0, s))) ∧
          (∀ t : ℝ, F j i ((1 - t) * r j, t * r j) =
            (1 - t) • F j i (r j, 0) + t • F j i (0, r j)) ∧
          C j i ⊆ H j '' ((H j).source ∩ (aey 0 i) ''
            {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) ∧
          C j i ∩ H j '' ((H j).source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
            H j '' ((aey 0 i) ''
              ((Icc (0 : ℝ) (r j) ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) (r j))))) ∧
        IsOpen (W j) ∧ alpha j 0 ∈ W j ∧
        IsCompact (D j) ∧ D j ⊆ closure U ∧ W j ∩ closure U ⊆ D j ∧
        D j ∩ frontier U = alpha j '' Icc 0 (r j) ∪ beta j '' Icc 0 (r j)) ∧
      Pairwise (fun j k => Disjoint (D j) (D k)) := by
  classical
  obtain ⟨O, hO, hOO⟩ := (finite_range (fun j => alpha j 0)).t2_separation
  have aij (j : J) := oG3
    (ha j) (hb j) (hA j) (hB j) (hai j) (hbi j) (hbase j) (hind j)
    (hK j) (hpK j) hU hV hdisj (hfU j) hfV (hO (alpha j 0)).2 (hO (alpha j 0)).1
  choose H r F W positive z4 using aij
  let C (j : J) (i : Bool × Bool) :=
    F j i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r j}
  let D (j : J) := ⋃ i,
    ⋃ (_ : if positive j then i = (true, true) else i ≠ (true, true)), C j i
  have hDO (j : J) : D j ⊆ O (alpha j 0) :=
    (z4 j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨H, r, F, W, positive, ?_, ?_⟩
  · intro j
    obtain ⟨hr, aSD, hzero, bfD, _, hH, hHi, mJ, aEv, cQ,
      afW, kH, hF, hW, hpW, _, hsub, hcover, kS⟩ := z4 j
    have hcompact : IsCompact (D j) := by
      apply isCompact_iUnion
      intro i
      apply isCompact_iUnion
      intro _
      exact d6Y (F j i) (hF i).1
    exact ⟨hr, aSD, hzero, bfD, hH, hHi, mJ, aEv, cQ,
      afW, kH, hF, hW, hpW, hcompact, hsub, hcover, kS⟩
  · intro j k hjk
    exact (hOO (mem_range_self j) (mem_range_self k)
      (fun h => hjk (aDj h))).mono (hDO j) (hDO k)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem oDJ
    {gamma : ℝ → d6} {T r : ℝ} (hr : 0 < r) (hrT : r < T)
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    {C : Set d6}
    (kS : C ∩ gamma '' Icc 0 T ⊆ gamma '' Icc 0 r ∪ gamma '' Icc (T - r) T) :
    ∀ t ∈ Ioo r (T - r), gamma t ∉ C := by
  intro t ht hmem
  have htI : t ∈ Ico (0 : ℝ) T :=
    ⟨(hr.trans ht.1).le, ht.2.trans (sub_lt_self T hr)⟩
  have h := kS ⟨hmem, t, ⟨htI.1, htI.2.le⟩, rfl⟩
  rcases h with ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩
  · have hst := hinj ⟨hs.1, hs.2.trans_lt hrT⟩ htI heq
    linarith [hs.2, ht.1]
  · by_cases hsT : s = T
    · rw [hsT, ← j6] at heq
      have hst := hinj ⟨le_rfl, hr.trans hrT⟩ htI heq
      linarith [ht.1]
    · have hsI : s ∈ Ico (0 : ℝ) T :=
        ⟨(sub_pos.mpr hrT).le.trans hs.1, lt_of_le_of_ne hs.2 hsT⟩
      have hst := hinj hsI htI heq
      linarith [hs.1, ht.2]
private theorem uDm (u v : d6) :
    inner ℝ (-ajJ v) u = inner ℝ (ajJ u) v := by
  have h := cZ9 (u + v)
  simp only [map_add, inner_add_left, inner_add_right, cZ9] at h
  calc
    inner ℝ (-ajJ v) u = -inner ℝ u (ajJ v) := by
      rw [inner_neg_left, real_inner_comm]
    _ = inner ℝ v (ajJ u) := by linarith
    _ = inner ℝ (ajJ u) v := real_inner_comm _ _
theorem oDK
    {C : Set d6} (hC : IsClosed C)
    {p v d : d6} (hp : p ∉ C)
    (hd : 0 < inner ℝ (ajJ v) d) (terminal : Bool) :
    ∃ (ell : d6 →L[ℝ] ℝ) (W : Set d6),
      IsOpen W ∧ p ∈ W ∧ ell d = 0 ∧
      (if terminal then ell v < 0 else 0 < ell v) ∧
      ∀ z ∈ C ∩ W, ell (z - p) ≤ 0 := by
  let N := innerSL ℝ (-ajJ d)
  have hNd : N d = 0 := by
    change inner ℝ (-ajJ d) d = 0
    rw [inner_neg_left, real_inner_comm, cZ9, neg_zero]
  have hNv : 0 < N v := by
    change 0 < inner ℝ (-ajJ d) v
    rwa [uDm]
  refine ⟨if terminal then -N else N, Cᶜ, hC.isOpen_compl, hp, ?_, ?_, ?_⟩
  · cases terminal <;> simp [hNd]
  · cases terminal
    · exact hNv
    · exact neg_neg_of_pos hNv
  · intro z hz
    exact (hz.2 hz.1).elim
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
theorem oG5
    (H : Qf (ℝ × ℝ) d6)
    {r : ℝ} (hr : 0 < r) (positive vertical : Bool)
    (hsource : (if vertical then ((0 : ℝ), r) else (r, 0)) ∈ H.source)
    (F : Bool × Bool → Qf (ℝ × ℝ) d6)
    (aus : ∀ i,
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
        H '' (H.source ∩ (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (i : Bool × Bool) (hi : if positive then i = (true, true) else i ≠ (true, true))
    (hmem : H (if vertical then (0, r) else (r, 0)) ∈
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}) :
    i = if vertical then (positive, true) else (true, positive) := by
  obtain ⟨_, ⟨hq, p, hp, rfl⟩, heq⟩ := aus i hmem
  change 0 ≤ p.1 ∧ 0 ≤ p.2 at hp
  obtain ⟨hp1, hp2⟩ := hp
  have aae := H.injOn hq hsource heq
  rcases i with ⟨i, j⟩
  cases positive <;> cases vertical <;> cases i <;> cases j <;>
    simp_all [awP]
  all_goals linarith
theorem oGX
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma)
    {T r : ℝ} (hr : 0 < r)
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6)
    (F : Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (hsource : ∀ i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (F i).source)
    (hFi : ∀ i, ContDiffOn ℝ ∞ (F i).symm (F i).target)
    (fO : ∀ i, ∀ s ∈ Icc (0 : ℝ) r, F i (s, 0) = H (aey 0 i (s, 0)))
    (kJ : ∀ i, ∀ s ∈ Icc (0 : ℝ) r, F i (0, s) = H (aey 0 i (0, s)))
    (ahd : ∀ i, ∀ t : ℝ, F i ((1 - t) * r, t * r) =
      (1 - t) • F i (r, 0) + t • F i (0, r))
    (aus : ∀ i,
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
        H '' (H.source ∩ (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (positive terminal vertical : Bool)
    (mJ : ∀ s : ℝ, H (if vertical then (0, s) else (s, 0)) =
      gamma (if terminal then T - s else s))
    (htip : (if vertical then ((0 : ℝ), r) else (r, 0)) ∈ H.source) :
    let selected := if vertical then (positive, true) else (true, positive)
    let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
    let D := ⋃ i, ⋃ (_ : occupied i),
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
    ∃ (ell : d6 →L[ℝ] ℝ) (W : Set d6),
      IsOpen W ∧ gamma (if terminal then T - r else r) ∈ W ∧
      ell (deriv gamma (if terminal then T - r else r)) = (if terminal then -1 else 1) ∧
      ell (if vertical then F selected (r, 0) - F selected (0, r)
        else F selected (0, r) - F selected (r, 0)) = 0 ∧
      ∀ z ∈ W ∩ D, ell (z - gamma (if terminal then T - r else r)) ≤ 0 := by
  classical
  let selected := if vertical then (positive, true) else (true, positive)
  let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
  let C (i : Bool × Bool) :=
    F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
  have hclosed (i : Bool × Bool) : IsClosed (C i) :=
    (d6Y (F i) (hsource i)).isClosed
  have aeG : ∀ s ∈ Icc (0 : ℝ) r,
      F selected (if vertical then (0, s) else (s, 0)) =
        gamma (if terminal then T - s else s) := by
    intro s hs
    cases vertical
    · calc
        F selected (s, 0) = H (s, 0) := by
          simpa [selected, awP] using fO (true, positive) s hs
        _ = gamma (if terminal then T - s else s) := mJ s
    · calc
        F selected (0, s) = H (0, s) := by
          simpa [selected, awP] using kJ (positive, true) s hs
        _ = gamma (if terminal then T - s else s) := mJ s
  obtain ⟨ell, W0, hW0, ffa, hnorm, hker, hsep⟩ :=
    oG9 hg hr (F selected) (hsource selected)
      (hF selected) (hFi selected) (ahd selected) terminal vertical aeG
  let O : Set d6 := ⋂ i : Bool × Bool,
    if occupied i ∧ i ≠ selected then (C i)ᶜ else univ
  have hO : IsOpen O := by
    apply isOpen_iInter_of_finite
    intro i
    split_ifs
    · exact (hclosed i).isOpen_compl
    · exact isOpen_univ
  have hpO : gamma (if terminal then T - r else r) ∈ O := by
    apply mem_iInter.mpr
    intro i
    by_cases hi : occupied i ∧ i ≠ selected
    · rw [if_pos hi]
      intro hmem
      apply hi.2
      apply oG5 H hr positive vertical htip F aus i hi.1
      rwa [mJ]
    · rw [if_neg hi]
      exact mem_univ _
  refine ⟨ell, W0 ∩ O, hW0.inter hO, ⟨ffa, hpO⟩, hnorm, hker, ?_⟩
  rintro z ⟨⟨hzW, hzO⟩, hzD⟩
  obtain ⟨i, hzD⟩ := mem_iUnion.mp hzD
  obtain ⟨hi, hzC⟩ := mem_iUnion.mp hzD
  have heq : i = selected := by
    by_contra hne
    have hnot := mem_iInter.mp hzO i
    rw [if_pos ⟨hi, hne⟩] at hnot
    exact hnot hzC
  exact hsep z ⟨hzW, heq ▸ hzC⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT
open abq ah8
private theorem oCd
    {n : ℕ} {f : aW → Qa ℝ (Fin n)} {p : aW}
    (hf : Qn ℝ ∞ f p)
    (Gamma : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) (c : ℝ) (d : aW) :
    aco Gamma f (fun q => fderiv ℝ f q (c • d)) (c • d) p =
      c ^ 2 • aco Gamma f (fun q => fderiv ℝ f q d) d p := by
  have hV : Qq ℝ (fun q => fderiv ℝ f q d) p :=
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have heq : (fun q => fderiv ℝ f q (c • d)) = fun q => c • fderiv ℝ f q d :=
    funext fun q => map_smul _ _ _
  have hd : fderiv ℝ (fun q => c • fderiv ℝ f q d) p =
      c • fderiv ℝ (fun q => fderiv ℝ f q d) p :=
    (hV.hasFDerivAt.fun_const_smul c).fderiv
  rw [bp4, heq, hd, bp4]
  simp only [map_smul, smul_apply, smul_smul, pow_two, smul_add]
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
  {h : RiemannianMetric 2 aW}
theorem ux9
    (D : aO g) (Dh : aO h) (A : agw g c0 c1)
    {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt g c0 c1)
    (abP : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (hAc : Qj (𝓡 2) (𝓡 n) 1 A.map {p : aW | p 1 ∈ Icc (0 : ℝ) 1})
    (hAi : Qj (𝓡 2) (𝓡 n) ∞ A.map aHP)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p))
    {p : aW} (hp : p ∈ aHP)
    (d7 : ∀ᶠ q in 𝓝 p, ∀ u v, h.inner q u v =
      g.inner (A.map q) (mfderiv (𝓡 2) (𝓡 n) A.map q u)
        (mfderiv (𝓡 2) (𝓡 n) A.map q v))
    {K : ℝ} (hsec : ∀ u v, D.oH (A.map p) u v ≤ K) :
    Dh.aF p / 2 ≤ K := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let E := r * xZ g A.map p 0 0
  have hE : 0 < E := mul_pos hr (M64.laL A hAc hinj hp)
  have hsub : aHP ⊆ {q : aW | q 1 ∈ Icc (0 : ℝ) 1} :=
    fun _ hq => ⟨hq.1.le, hq.2.le⟩
  have hclosed := M64.laC A r hAc
    (hAi.mono (fun _ hq => hq 1 (mem_univ _))) abP p (hsub hp)
  dsimp only at hclosed
  rw [mfderivWithin_of_mem_nhds
    (mem_of_superset (bWt.mem_nhds hp) hsub)] at hclosed
  have hdiag : E = r⁻¹ * xZ g A.map p 1 1 := hclosed.1
  have mD : xZ g A.map p 0 1 = 0 := hclosed.2
  have hpair (i j : Fin 2) : h.inner p (e i) (e j) = xZ g A.map p i j :=
    d7.self_of_nhds (e i) (e j)
  let a0 := Real.sqrt (r / E)
  let a1 := Real.sqrt (r⁻¹ / E)
  have ha0 : a0 ^ 2 = r / E := Real.sq_sqrt (div_nonneg hr.le hE.le)
  have ha1 : a1 ^ 2 = r⁻¹ / E := Real.sq_sqrt (div_nonneg (inv_nonneg.mpr hr.le) hE.le)
  have a0A : h.inner p (a0 • e 0) (a0 • e 0) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul, hpair]
    calc
      _ = a0 ^ 2 * xZ g A.map p 0 0 := by ring
      _ = E / E := by rw [ha0]; dsimp only [E]; ring
      _ = 1 := div_self hE.ne'
  have la9 : h.inner p (a1 • e 1) (a1 • e 1) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul, hpair]
    calc
      _ = a1 ^ 2 * xZ g A.map p 1 1 := by ring
      _ = (r⁻¹ * xZ g A.map p 1 1) / E := by rw [ha1]; ring
      _ = 1 := by rw [← hdiag, div_self hE.ne']
  have horth : h.inner p (a0 • e 0) (a1 • e 1) = 0 := by
    simp only [map_smul, smul_apply, smul_eq_mul, hpair, mD, mul_zero]
  have iJ : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 2) (𝓡 n) ∞ A.map q := by
    filter_upwards [bWt.mem_nhds hp] with q hq
    exact hAi.contMDiffAt (bWt.mem_nhds hq)
  have ai3 := M64.oBy A hr ai4 abP hAi
    (A.map p) p hp (mem_extChartAt_source (A.map p))
  have abK :
      let c := extChartAt (𝓡 n) (A.map p)
      let f := c ∘ A.map
      let B := g.c7 c.symm
      aco (aaZ B) f (fun q => fderiv ℝ f q (a0 • e 0))
          (a0 • e 0) p +
        aco (aaZ B) f (fun q => fderiv ℝ f q (a1 • e 1))
          (a1 • e 1) p = 0 := by
    dsimp only
    have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) (A.map p)) (A.map p) :=
      contMDiffAt_extChartAt' (mem_chart_source _ _)
    have lC := contMDiffAt_iff_contDiffAt.mp (hc.comp p iJ.self_of_nhds)
    rw [oCd lC, oCd lC, ha0, ha1]
    have heq := congrArg (fun w : Qa ℝ (Fin n) => E⁻¹ • w) ai3
    simpa only [M64.eNg, smul_add, smul_smul, smul_zero,
      div_eq_mul_inv, mul_comm, e] using heq
  exact (uxK D Dh iJ d7
    (a0 • e 0) (a1 • e 1) a0A la9 horth abK).trans (hsec _ _)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap ENNReal LineDeriv
universe u
namespace PoincareMT.avb
private theorem t4Z {M : Type*} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (F : awE e γ) {p : ℂ} (hp : ‖p‖ = 1) (z : aW) (i : Fin 2) :
    cZL p z (fun k => aW7 F p k z) i =
      F.derivative i (aoX p z) := by
  have h (k : Fin 2) : aW7 F p k z =
      ∑ l : Fin 2, (fderiv ℝ (aoX p) z
        (EuclideanSpace.basisFun (Fin 2) ℝ k)) l •
          F.derivative l (aoX p z) := by
    ext j
    simp only [aW7, Fin.sum_univ_two,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp_rw [h]
  exact k5b hp z _ i
set_option maxHeartbeats 1800000 in
theorem t40
    {M : Type u} [TopologicalSpace M] [ChartedSpace lQ M]
    [IsManifold (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) {e : M → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e x))
    (hemb : Topology.IsEmbedding e) (compact : IsCompact (univ : Set M))
    {γ : q9 → M} (hγ : Continuous γ)
    (F : awE e γ) (hmin : F.cQj g) :
    ∃ R : ℝ, 0 < R ∧ ∀ {p : ℂ}, ‖p‖ = 1 → ∀ r : ℝ, 0 < r → r ≤ R →
      let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
      let P := aoX p
      ∀ (q : aW → M) (d : Fin 2 → aW → EuclideanSpace ℝ (Fin N)),
        MemLp (fun z => e (F.value (P z))) 2 (volume.restrict S) →
        (∀ i, MemLp (aW7 F p i) 2 (volume.restrict S)) →
        MemLp (fun z => e (q z)) 2 (volume.restrict S) →
        (∀ i, MemLp (d i) 2 (volume.restrict S)) →
        (∀ (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N),
          (∫ z in S, (d i z j - aW7 F p i z j) * test z +
            (e (q z) j - e (F.value (P z)) j) *
              fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0) →
        (∫ z in S, axJ g e (fun z => F.value (P z))
          (aW7 F p) z) ≤ ∫ z in S, axJ g e q d z := by
  classical
  obtain ⟨R, hR, hpush⟩ := k4U
  refine ⟨R, hR, ?_⟩
  intro p hp r hr hrR
  dsimp only
  intro q d dPA dPB k5i h6e alh
  let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
  let P := aoX p
  let Q := bfr p
  let Z := P '' S
  let basis := EuclideanSpace.basisFun (Fin 2) ℝ
  let u := fun z => e (q z) - e (F.value (P z))
  let df := fun i z => d i z - aW7 F p i z
  obtain ⟨hcap, hleft, h6a⟩ := hpush hp r hr hrR
  have hS : IsCompact S := (isCompact_closedBall (0 : aW) r).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have hZ : IsCompact Z := hS.image (bWn p).continuous
  have hright (w : aW) (hw : w ∈ Z) : P (Q w) = w := by
    obtain ⟨z, hz, rfl⟩ := hw
    dsimp only [P, Q]
    rw [hleft z hz]
  have hu : MemLp u 2 (volume.restrict S) := k5i.sub dPA
  have hdf (i : Fin 2) : MemLp (df i) 2 (volume.restrict S) :=
    (h6e i).sub (dPB i)
  have fdZ (j : Fin N) := h6a (fun z => u z j) (fun i z => df i z j)
    (fun _ => 0) (hu.eval_piLp j) (fun i => (hdf i).eval_piLp j)
      (fun test i => by
        simpa only [u, df, PiLp.sub_apply, zero_mul, intervalIntegral.integral_zero,
          mul_zero] using alh test i j)
  let delta := fun i w => WithLp.toLp 2 (fun j : Fin N =>
    ∑ k : Fin 2, ((fderiv ℝ P (Q w) (basis k)) i / Real.exp (-(Q w) 1) ^ 2) * df k (Q w) j)
  let D := fun i w => F.derivative i w + delta i w
  let q' := fun w => q (Q w)
  have t41 : MemLp (fun w => e (F.value w)) 2 (volume.restrict Z) :=
    ((Lp.memLp F.bAb).ae_eq F.czJ).mono_measure
      (Measure.restrict_mono_set volume hcap)
  have hUZ : MemLp (fun w => u (Q w)) 2 (volume.restrict Z) :=
    MemLp.of_eval_piLp (fun j => (fdZ j).1)
  have hq : MemLp (fun w => e (q' w)) 2 (volume.restrict Z) := by
    apply (t41.add hUZ).ae_eq
    filter_upwards [ae_restrict_mem hZ.measurableSet] with w hw
    dsimp only [Pi.add_apply, u, q']
    rw [hright w hw]
    abel
  have hdelta (i : Fin 2) : MemLp (delta i) 2 (volume.restrict Z) :=
    MemLp.of_eval_piLp (fun j => (fdZ j).2.1 i)
  have hD (i : Fin 2) : MemLp (D i) 2 (volume.restrict Z) :=
    ((Lp.memLp (F.derivative i)).mono_measure
      (Measure.restrict_mono_set volume hcap)).add (hdelta i)
  obtain ⟨G, _hparameter, ae5, hout, aKL⟩ :=
    F.k30 he.continuous hγ hZ hcap q' D hq hD
      F.parameter F.cZG (fun test i j => by
        simp only [sub_self, zero_mul, integral_zero]
        calc
          _ = ∫ w in Z, delta i w j * test w +
              u (Q w) j * fderiv ℝ test w (basis i) := by
            apply setIntegral_congr_fun hZ.measurableSet
            intro w hw
            simp only [D, q', u, PiLp.add_apply, PiLp.sub_apply, hright w hw]
            ring
          _ = 0 := by
            simpa only [zero_mul, intervalIntegral.integral_zero] using (fdZ j).2.2 test i)
  refine oqs g he hinj hemb compact F G hmin hp hS hleft hcap
    q d ae5 ?_ hout ?_
  · intro i
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hcap (aKL i),
      ae_restrict_mem hZ.measurableSet] with w hw hwZ
    rw [piecewise_eq_of_mem Z _ _ hwZ] at hw
    rw [hw]
    have hdiff : delta i w =
        cZL p (Q w) (fun k => d k (Q w)) i -
          cZL p (Q w) (fun k => aW7 F p k (Q w)) i := by
      ext j
      simp only [delta, df, cZL, Fin.sum_univ_two, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, P, basis]
      ring
    change F.derivative i w + delta i w = _
    rw [hdiff, t4Z F hp,
      show aoX p (Q w) = w from hright w hwZ]
    abel
  · intro i
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset (aKL i),
      ae_restrict_mem (measurableSet_closedBall.diff hZ.measurableSet)] with w hw hm
    exact hw.trans (piecewise_eq_of_notMem _ _ _ hm.2)
open Classical in
private theorem oqz {E : Type*} [Qk E]
    {Z S : Set aW} (hZ : MeasurableSet Z) {f g : aW → E}
    (hf : MemLp f 2 (volume.restrict Z)) (hg : MemLp g 2 (volume.restrict S)) :
    MemLp (Z.piecewise f g) 2 (volume.restrict S) := by
  classical
  apply MemLp.piecewise hZ _ (hg.restrict Zᶜ)
  apply hf.mono_measure
  rw [Measure.restrict_restrict hZ]
  exact Measure.restrict_mono_set volume inter_subset_left
set_option maxHeartbeats 1800000 in
theorem t42
    {M : Type u} [TopologicalSpace M] [ChartedSpace lQ M]
    [IsManifold (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) {e : M → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e x))
    (hemb : Topology.IsEmbedding e) (compact : IsCompact (univ : Set M))
    {γ : q9 → M} (hγ : Continuous γ)
    (F : awE e γ) (hmin : F.cQj g) :
    ∃ R : ℝ, 0 < R ∧ ∀ {p : ℂ}, ‖p‖ = 1 → ∀ r : ℝ, 0 < r → r ≤ R →
      let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
      let U := ball (0 : aW) r ∩ {z | 0 < z 1}
      ∀ X : atO e U,
        X.value = (fun z => F.value (aoX p z)) →
        X.derivative = aW7 F p →
        MemLp (fun z => e (X.value z)) 2 (volume.restrict S) →
        (∀ i, MemLp (X.derivative i) 2 (volume.restrict S)) →
        czI g X := by
  classical
  obtain ⟨R, hR, acM⟩ :=
    t40 g he hinj hemb compact hγ F hmin
  refine ⟨R, hR, ?_⟩
  intro p hp r hr hrR
  dsimp only
  intro X k5j k5k dPA dPB x s hs hsU G hmatch
  let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
  let U := ball (0 : aW) r ∩ {z | 0 < z 1}
  let Z := closedBall x s
  let q := Z.piecewise G.value X.value
  let d := fun i => Z.piecewise (G.derivative i) (X.derivative i)
  have hU : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  have hS : IsCompact S := (isCompact_closedBall (0 : aW) r).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have hZ : IsCompact Z := isCompact_closedBall x s
  have hZS : Z ⊆ S := fun z hz =>
    ⟨ball_subset_closedBall (hsU hz).1, (show 0 < z 1 from (hsU hz).2).le⟩
  have k5i : MemLp (fun z => e (q z)) 2 (volume.restrict S) := by
    have aqP := oqz hZ.measurableSet (G.bmw Z hZ hsU) dPA
    apply aqP.ae_eq
    filter_upwards with z
    by_cases hz : z ∈ Z
    · simp only [q, piecewise_eq_of_mem Z _ _ hz]
    · simp only [q, piecewise_eq_of_notMem Z _ _ hz]
  have h6e (i : Fin 2) : MemLp (d i) 2 (volume.restrict S) :=
    oqz hZ.measurableSet (G.a0B i Z hZ hsU) (dPB i)
  have alh (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N) :
      (∫ z in S, (d i z j - X.derivative i z j) * test z +
        (e (q z) j - e (X.value z) j) *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0 := by
    let diff := fun z => (d i z j - X.derivative i z j) * test z +
      (e (q z) j - e (X.value z) j) *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)
    have heq : (∫ z in S, diff z) = ∫ z in Z, diff z :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hS.measurableSet.nullMeasurableSet hZS
        (Filter.Eventually.of_forall fun z hz => by
          simp only [diff, d, q, piecewise_eq_of_notMem Z _ _ hz.2,
            sub_self, zero_mul, add_zero])
    change (∫ z in S, diff z) = 0
    rw [heq]
    calc
      _ = ∫ z in Z, (G.derivative i z j - X.derivative i z j) * test z +
          (e (G.value z) j - e (X.value z) j) *
            fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
        apply setIntegral_congr_fun hZ.measurableSet
        intro z hz
        simp only [diff, d, q, piecewise_eq_of_mem Z _ _ hz]
      _ = 0 := aLT.oou hU X G x hs.le hsU hmatch test i j
  have mK := acM hp r hr hrR q d
    (by simpa only [k5j] using dPA)
    (by simpa only [k5k] using dPB) k5i h6e
    (by simpa only [k5j, k5k] using alh)
  let original := axJ g e X.value X.derivative
  let replacement := axJ g e G.value G.derivative
  let changed := axJ g e q d
  have bzV : IntegrableOn original S :=
    gs1 g e he hinj hemb compact dPA.1 dPB
  have bOM : IntegrableOn replacement Z := G.boa g he hinj hemb compact Z hZ hsU
  have aqP : changed = Z.piecewise replacement original := by
    funext z
    by_cases hz : z ∈ Z <;>
      simp [changed, replacement, original, q, d, axJ, hz]
  have hsplit : (∫ z in S, changed z) =
      (∫ z in Z, replacement z) + (∫ z in S, original z) - ∫ z in Z, original z := by
    rw [aqP]
    have hh := integral_piecewise (μ := volume.restrict S) hZ.measurableSet
      (bOM.restrict (t := S)) (bzV.integrableOn (s := Zᶜ))
    rw [Measure.restrict_restrict_of_subset hZS, Measure.restrict_restrict hZ.measurableSet.compl,
      inter_comm Zᶜ S, ← Set.sdiff_eq S Z,
      setIntegral_sdiff hZ.measurableSet bzV hZS] at hh
    rw [hh]
    ring
  change (∫ z in Z, original z) ≤ ∫ z in Z, replacement z
  have hcomp : (∫ z in S, original z) ≤ ∫ z in S, changed z := by
    simpa only [original, changed, k5j, k5k] using mK
  rw [hsplit] at hcomp
  linarith only [hcomp]
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {M : Type*} [Qb M] [Qc lQ M]
  [Qd (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {a b circumference : ℝ} {J : Set ℝ} {s t : ℝ}
theorem t7V (F : bY 3 M (Icc a b))
    (P : oY.ac5 F circumference)
    (hJ : IsOpen J) (hJF : J ⊆ Ioo a b)
    (disks : ∀ q ∈ J, d51 P q) (C : bFj F J)
    (eMz : ∀ q ∈ J, ∀ x,
      jV (n := 3) (fun u => qo (C.loops u) x) q =
        adK F (fun y u => qo (C.loops u) y) q x)
    (hst : s ≤ t) (hI : Icc s t ⊆ J) :
    ∃ (ell r : ℝ) (Cn : ℕ → bFj F (Ioo ell r))
        (exceptions : ℕ → Finset ℝ) (L : ℝ),
      ell < s ∧ t < r ∧ Icc ell r ⊆ J ∧ 0 ≤ L ∧
      (∀ n q, q ∈ Icc s t → q ∉ exceptions n →
        Function.Injective ((Cn n).loops q : q9 → M)) ∧
      (∀ n q, q ∈ Icc s t → ∀ x,
        (F.metric q).cV (qo ((Cn n).loops q) x)
          (jV (n := 3) (fun u => qo ((Cn n).loops u) x) q -
            adK F (fun y u => qo ((Cn n).loops u) y) q x) ≤
              1 / ((n : ℝ) + 1)) ∧
      (∀ n q, q ∈ Icc s t → ayZ (F.metric q) ((Cn n).loops q) ≤ L) ∧
      (∀ q, q ∈ Ioo ell r →
        Tendsto (fun n => (Cn n).loops q) atTop (𝓝 (C.loops q))) ∧
      (∀ n, Ql (Cn n).loops (Ioo ell r)) ∧
      (∀ n, Ql
        (fun q => als (F.metric q) ((Cn n).loops q)) (Ioo ell r)) ∧
      ∀ q, q ∈ Ioo ell r → Tendsto
        (fun n => als (F.metric q) ((Cn n).loops q)) atTop
        (𝓝 (als (F.metric q) (C.loops q))) := by
  classical
  obtain ⟨ell, r, N, delta, Gamma, Bad, hell, htr, hKJ, hdelta,
    ahj, hbase, ajq, cQm, hfinite⟩ :=
      t88 F hJ hJF C hst hI
  have hOJ : Ioo ell r ⊆ J := Ioo_subset_Icc_self.trans hKJ
  have hIO : Icc s t ⊆ Ioo ell r := fun q hq =>
    ⟨hell.trans_le hq.1, hq.2.trans_lt htr⟩
  let D : bFj F (Ioo ell r) := {
    loops := C.loops
    aoa := C.aoa.mono (prod_mono Subset.rfl hOJ)
    immersed := fun q hq => C.immersed q (hOJ hq)
    filled := fun q hq => C.filled q (hOJ hq) }
  obtain ⟨p, L, hp, hL, dOr⟩ := aKP.t89
    F isOpen_Ioo (hOJ.trans hJF) D Gamma delta hdelta Bad cQm ahj ajq hbase
      (fun q hq => eMz q (hOJ hq)) (Icc s t) isCompact_Icc hIO
  let Cn : ℕ → bFj F (Ioo ell r) := fun n => {
    loops := Gamma (p n)
    aoa := ahj.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (fun z hz => ⟨(dOr n).1, hz⟩)
    immersed := fun q hq => ajq (p n) (dOr n).1 q hq
    filled := by
      intro q hq
      obtain ⟨D0⟩ := C.filled q (hOJ hq)
      obtain ⟨Dp, _⟩ := aKP.t9a P q (disks q (hOJ hq))
        Gamma ahj (dOr n).1 hq (C.loops q) (hbase q hq) D0 1 zero_lt_one
      exact ⟨Dp⟩ }
  have hfin (n : ℕ) :
      {q | q ∈ Icc s t ∧ ¬Function.Injective ((Cn n).loops q : q9 → M)}.Finite :=
    hfinite (p n) (dOr n).1 (dOr n).2.1
  let exceptions := fun n => (hfin n).toFinset
  have hconv (q : ℝ) (hq : q ∈ Ioo ell r) :
      Tendsto (fun n => (Cn n).loops q) atTop (𝓝 (C.loops q)) :=
    aKP.t8P Gamma isOpen_ball isOpen_Ioo ahj
      p 0 (mem_ball_self hdelta) hp q hq (C.loops q) (hbase q hq)
  have afe (n : ℕ) : Ql (Cn n).loops (Ioo ell r) :=
    (aKP.t8O Gamma isOpen_ball isOpen_Ioo ahj).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun q hq => ⟨(dOr n).1, hq⟩)
  refine ⟨ell, r, Cn, exceptions, L, hell, htr, hKJ, hL, ?_, ?_, ?_, hconv,
    afe, ?_, ?_⟩
  · intro n q hq hnot
    by_contra hnon
    exact hnot ((hfin n).mem_toFinset.mpr ⟨hq, hnon⟩)
  · intro n q hq
    exact (dOr n).2.2.1 q hq
  · intro n q hq
    exact (dOr n).2.2.2 q hq
  · intro n
    exact aKP.t81 P
      (hOJ.trans (hJF.trans Ioo_subset_Icc_self)) (fun q hq => disks q (hOJ hq))
      (Cn n).loops (afe n) (Cn n).filled
  · intro q hq
    exact (k3d P q (disks q (hOJ hq)) isCompact_univ
      (fun n => (Cn n).loops q) (C.loops q) (hconv q hq)
      (fun n => (Cn n).filled q hq)).2
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qe M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
  {K : oz n M} {S : afq K}
theorem yz1
    (G : ahf S) (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hl : Ql l (univ ×ˢ Ioi (0 : ℝ)))
    (hl0 : ∀ z ∈ univ ×ˢ Ioi (0 : ℝ), 0 ≤ l z)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 k z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ))) :
    ∀ t < 0, ∀ x : G.limit.carrier.carrier, ∀ v w : Qh (𝓡 n) x,
      (G.limit.flow.connection t).e4 x v w +
        (G.limit.flow.connection t).k8 (fun y => l (y, -t)) x v w +
        (1 / (2 * t)) * (G.limit.flow.metric t).inner x v w = 0 := by
  have hs := G.jZQ P hl hl0 hlim
  apply G.limit.flow.yB9 hs
  · intro τ hτ x
    exact G.p4L P hl hl0 hlim x hτ
  · intro τ hτ x
    exact G.p4M P strictMono_id l hlim hs x hτ
theorem yz2
    (G : ahf S) (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hl : Ql l (univ ×ˢ Ioi (0 : ℝ)))
    (hl0 : ∀ z ∈ univ ×ˢ Ioi (0 : ℝ), 0 ≤ l z)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 k z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ))) :
    ∀ t < 0, ∀ x : G.limit.carrier.carrier,
      G.limit.flow.dVE (fun z => l (z.1, -z.2)) t x = 0 := by
  intro t ht x
  have hh := G.p4L P hl hl0 hlim x (neg_pos.mpr ht)
  have hj := G.p4M P strictMono_id l hlim
    (G.jZQ P hl hl0 hlim) x (neg_pos.mpr ht)
  generalize hs : - -t = s at hh hj
  have hst : s = t := hs.symm.trans (neg_neg t)
  clear hs
  subst s
  change -t * (2 * (G.limit.flow.connection t).laplacian (fun y => l (y, -t)) x -
    (G.limit.flow.metric t).inner x
      ((G.limit.flow.connection t).gradient (fun y => l (y, -t)) x)
      ((G.limit.flow.connection t).gradient (fun y => l (y, -t)) x) +
    (G.limit.flow.connection t).aF x) + l (x, -t) - n = 0
  field_simp [ne_of_lt ht] at hh hj
  nlinarith
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afoI {n : ℕ} (C : d5 n) :
    Qm C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {M : Type} [Qb M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M] [Qe M] [Qg M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
namespace cn4
variable {b κ : ℝ} {F : bY 3 M (Iic b)} {p : M}
  (S : cn4 F κ p)
theorem yHE
    (P : auG) (hκ : 0 < κ)
    (hc : mC (F.metric b))
    (hop : ∀ x, (F.connection b).aaO x)
    (hmono : ∀ s t, s ≤ t → t ≤ b → ∀ x,
      (F.connection s).aF x ≤ (F.connection t).aF x)
    {ε : ℝ} (hε : 0 < ε) (aHu : ε < 1 / 2) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ B : j0o S δ,
      ((∃ (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯
          B.convergence.f9.carrier) (x : aZ),
        Φ (x, 0) = B.convergence.base ∧
        ∀ᶠ i in atTop, ∃ N : d9 (F.metric b),
          N.epsilon = ε ∧
          N.scale = 1 / Real.sqrt ((F.connection b).aF
            (S.center (B.convergence.subsequence i))) ∧
          N.center = S.center (B.convergence.subsequence i) ∧
          N.cO = (fun z => B.convergence.embedding i (Φ z))) ∨
        ∃ (Φ : e8 → B.convergence.f9.carrier)
          (x : aZ),
          IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ ∧
          Function.Surjective Φ ∧ Φ (x, 0) = B.convergence.base ∧
          (∀ z w, Φ z = Φ w ↔ w = z ∨ w = (-z.1, z.2)) ∧
          ∀ᶠ i in atTop,
            IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
              (B.convergence.embedding i ∘ Φ) (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) ∧
            (∀ z ∈ univ ×ˢ Icc (-ε⁻¹) ε⁻¹, ∀ w ∈ univ ×ˢ Icc (-ε⁻¹) ε⁻¹,
              B.convergence.embedding i (Φ z) = B.convergence.embedding i (Φ w) ↔
                w = z ∨ w = (-z.1, z.2)) ∧
            B.convergence.embedding i (Φ (x, 0)) = S.center (B.convergence.subsequence i) ∧
            acF ε 0 (fun z v w =>
              (F.connection b).aF (S.center (B.convergence.subsequence i)) *
                oP (F.metric b) (B.convergence.embedding i ∘ Φ) z v w) ∧
            (∃ e : aSh ≃ₜ Set.range (fun q : aZ =>
                B.convergence.embedding i (Φ (q, 0))),
              ∀ q : aZ, (e (Quotient.mk cSk q)).val =
                B.convergence.embedding i (Φ (q, 0))) ∧
            ∀ q r : aZ,
              (F.metric b).edist (B.convergence.embedding i (Φ (q, 0)))
                (B.convergence.embedding i (Φ (r, 0))) ≤
                ENNReal.ofReal (Real.sqrt ((1 + ε) * 2 /
                  (F.connection b).aF (S.center (B.convergence.subsequence i))) *
                    Real.pi)) := by
  obtain ⟨ηs, hηs, aaW⟩ := S.md1 P hε aHu
  obtain ⟨ηp, hηp, bLX⟩ := S.mei P hε
  obtain ⟨δ, hδ, aBe, hδη, ⟨B⟩⟩ :=
    S.p6j P hκ hc hop hmono (min ηs ηp) (lt_min hηs hηp)
  refine ⟨δ, hδ, aBe, B, ?_⟩
  obtain ⟨_, oq⟩ := B.round.yIC
    (B.convergence.m4.metric 0) (B.convergence.m4.connection 0)
    B.product (B.bMR 0 le_rfl) B.convergence.base
  rcases oq with ⟨Φ, x, hx, aeV⟩ | ⟨Φ, x, hΦ, hsurj, hx, aiS, aeV⟩
  · left
    refine ⟨Φ, x, hx, ?_⟩
    filter_upwards [aaW hδ aBe.le (hδη.trans (min_le_left _ _))
      B.convergence (B.complete 0 hδ) B.md7 Φ x hx aeV] with i hi
    obtain ⟨N, hNε, hNs, baI, _, eU2⟩ := hi
    obtain ⟨A, hAε, hAs, yID, _, bcg, _, _⟩ :=
      S.yHn (B.convergence.subsequence i) N hNs
    exact ⟨A, hAε.trans hNε, hAs, yID.trans baI, bcg.trans eU2⟩
  · right
    refine ⟨Φ, x, hΦ, hsurj, hx, aiS, ?_⟩
    filter_upwards [bLX hδ aBe.le (hδη.trans (min_le_right _ _))
      B Φ x hΦ hx aiS aeV] with i hi
    refine ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2, ?_⟩
    intro q r
    apply yIE (F.metric b) (B.convergence.embedding i ∘ Φ)
      hε (S.ahx _) hi.1.contMDiffOn hi.2.2.2.1 q r
    exact ⟨neg_neg_of_pos (inv_pos.mpr hε), inv_pos.mpr hε⟩
end cn4
end PoincareMT.bY
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open Poincare.Riemannian.ayY
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY.cn4
variable {M : Type} [Qb M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M] [NoncompactSpace M]
  [Qe M] [Qg M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {b κ : ℝ} {F : bY 3 M (Iic b)} {p : M}
  (S : cn4 F κ p)
theorem yHB
    (hc : mC (F.metric b))
    (hsec : (F.connection b).ahW) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ (Φ : ℕ → e8 → M) (q : aZ),
        ¬ (∀ᶠ i in atTop,
          IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (Φ i)
            (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) ∧
          (∀ z ∈ univ ×ˢ Icc (-ε⁻¹) ε⁻¹, ∀ w ∈ univ ×ˢ Icc (-ε⁻¹) ε⁻¹,
            Φ i z = Φ i w ↔ w = z ∨ w = (-z.1, z.2)) ∧
          acF ε 0 (fun z v w =>
            (F.connection b).aF (S.center (σ i)) *
              oP (F.metric b) (Φ i) z v w) ∧
          Φ i (q, 0) = S.center (σ i)) := by
  let := (F.metric b).toMetricSpace
  obtain ⟨ε₀, hε₀, s₀, hs₀, hbound⟩ :=
    (F.metric b).yIH (F.connection b) hc hsec p
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε au7 σ hσ Φ q aHH
  have akf := (S.p58 hc hsec).comp hσ.tendsto_atTop
  have aSb := S.j0m.comp hσ.tendsto_atTop
  have abY := S.yHd hσ hε Φ q
    (aHH.mono fun _ hi => ⟨hi.1.contMDiffOn, hi.2.2⟩)
  have mdY : ∀ᶠ i : ℕ in atTop, False := by
    filter_upwards [aHH, akf.eventually_ge_atTop 2,
      aSb.eventually_lt_const hs₀, abY] with i hi hcᵢ hsᵢ hpᵢ
    have hr : 0 < 1 / Real.sqrt ((F.connection b).aF (S.center (σ i))) :=
      one_div_pos.mpr (Real.sqrt_pos.mpr (S.ahx (σ i)))
    have aC5 :
        (1 / Real.sqrt ((F.connection b).aF (S.center (σ i))))⁻¹ ^ 2 =
          (F.connection b).aF (S.center (σ i)) := by
      simp only [one_div, inv_inv]
      exact Real.sq_sqrt (S.ahx (σ i)).le
    have fC7 : 2 ≤ a7u p (Φ i (q, 0)) := by
      rw [hi.2.2.2]
      exact hcᵢ
    have hb := hbound ε _ hε hr au7 (Φ i) hi.1 hi.2.1
      (by simpa only [aC5] using hi.2.2.1) q fC7 hpᵢ
    exact (not_lt_of_ge hb) hsᵢ
  exact (Filter.Eventually.exists mdY).choose_spec
end PoincareMT.bY.cn4
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open Poincare.Riemannian.ayY
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY.cn4
variable {M : Type} [Qb M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M] [NoncompactSpace M]
  [Qe M] [Qg M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {b κ : ℝ} {F : bY 3 M (Iic b)} {p : M}
  (S : cn4 F κ p)
theorem yGU
    (hc : mC (F.metric b))
    (hsec : (F.connection b).ahW) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ σ : ℕ → ℕ, StrictMono σ →
        ¬ (∀ᶠ i in atTop, ∃ N : d9 (F.metric b),
          N.epsilon = ε ∧
          N.scale = 1 / Real.sqrt ((F.connection b).aF (S.center (σ i))) ∧
          N.center = S.center (σ i)) := by
  let := (F.metric b).toMetricSpace
  obtain ⟨ε₀, hε₀, s₀, hs₀, hbound⟩ :=
    (F.metric b).yGV (F.connection b) hc hsec p
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε au7 σ hσ aHH
  have akf := (S.p58 hc hsec).comp hσ.tendsto_atTop
  have aSb := S.j0m.comp hσ.tendsto_atTop
  have abY := S.yGW hσ hε
  have mdY : ∀ᶠ i : ℕ in atTop, False := by
    filter_upwards [aHH, akf.eventually_ge_atTop 2,
      aSb.eventually_lt_const hs₀, abY] with i hi hcᵢ hsᵢ hpᵢ
    obtain ⟨N, hNe, hNs, hNc⟩ := hi
    have yGX : 2 ≤ a7u p N.center := by
      rw [hNc]
      exact hcᵢ
    have yGY : p ∉ N.cO ''
        (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2)) := by
      rw [hNe]
      exact hpᵢ N hNe hNs hNc
    have hb := hbound N (hNe ▸ au7) yGX yGY
    rw [hNs] at hb
    exact (not_lt_of_ge hb) hsᵢ
  exact (Filter.Eventually.exists mdY).choose_spec
end PoincareMT.bY.cn4
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped ENNReal
universe u
namespace PoincareMT.M30
theorem yQF
    (S : aew.{u}) {T0 : ℝ≥0∞} {kappa r0 : ℝ}
    (hr0 : 0 < r0) (H : ed0 S kappa r0 T0) :
    (∀ G : ab9 S (acV T0),
      gLq G.limit kappa r0) ∧
    (∀ (G : ab9 S (acV T0))
      (h : T0 = ⊤), cCy (h ▸ G.limit) kappa) := by
  constructor
  · intro G t ht p r hr _hcutoff htime kq
    exact p9z G H hr0 t ht p r hr htime kq
  · intro G h
    subst h
    exact p9z G H hr0
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem yPe
    (P : b6R.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 400 ∧
      ∀ (S : aew.{u}) (epsilon C kappa r0 mu : ℝ),
        epsilon ≤ oB → ∀ T0 : ℝ≥0∞,
      ∀ _H : cS5 S epsilon C kappa r0 mu T0,
      ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T0 →
      ∀ G : ab9 S (Ioc (-T) 0),
        ∃ aTM : bY 3 G.limit.carrier.carrier (Icc (-T) 0),
          (∀ t ∈ Ioc (-T) 0, aTM.metric t = G.limit.flow.metric t) ∧
          (∀ t ∈ Icc (-T) 0, G.limit.carrier.aio (aTM.metric t)) ∧
          (∀ t ∈ Icc (-T) 0, ∀ x : G.limit.carrier.carrier,
            (aTM.connection t).aaO x) ∧
          ∀ A : ℝ, 0 < A →
          ∀ U : TopologicalSpace.Opens G.limit.carrier.carrier,
            (U : Set G.limit.carrier.carrier) =
              (G.limit.flow.metric 0).ball G.limit.base A →
            ∃ delta : ℝ, 0 < delta ∧
              ∃ F : bY 3 U (Icc (-(T + delta)) 0),
                (∀ t ∈ Icc (-T) 0, ∀ (x : U) (v w : Qh (𝓡 3) x),
                  (F.metric t).inner x v w = (aTM.metric t).inner x.val
                    (mfderiv (𝓡 3) (𝓡 3)
                      (Subtype.val : U → G.limit.carrier.carrier) x v)
                    (mfderiv (𝓡 3) (𝓡 3)
                      (Subtype.val : U → G.limit.carrier.carrier) x w)) ∧
                ∀ t ∈ Icc (-(T + delta)) 0, ∀ x : U,
                  (F.connection t).aaO x := by
  obtain ⟨oB, aQs, eW4, hleft⟩ :=
    yNV P
  refine ⟨oB, aQs, eW4, ?_⟩
  intro S epsilon C kappa r0 mu hepsilon T0 H T hT b9P G
  obtain ⟨aHx, _, bQj, eW1⟩ := ENNReal.lt_iff_exists_real_btwn.mp b9P
  have cvz : 0 < aHx := ENNReal.ofReal_pos.mp (lt_of_le_of_lt
    (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal T) bQj)
  have eW2 : T < aHx := (ENNReal.ofReal_lt_ofReal_iff cvz).mp bQj
  have aAA (A : ℝ) (hA : 0 < A) :
      ∃ delta : ℝ, 0 < delta ∧ ∃ B : ℝ, 0 ≤ B ∧
        ∀ᶠ k : ℕ in atTop,
          Nonempty (aJN S (G.subsequence k) A (T + delta) B 1) := by
    obtain ⟨delta, hdelta, _, B, hB, acg⟩ := hleft S epsilon C kappa r0 mu
      hepsilon H.tobf6 T aHx hT eW2 G
        (H.aHW aHx cvz eW1) A hA
    refine ⟨delta, hdelta, B, hB, (acg 1 (by norm_num)).mono ?_⟩
    intro k hk
    exact hk.map iDg.toaJN
  obtain ⟨aTM, d7, hcomplete, hsign, _, hlocal⟩ :=
    yPF
      P.m04.bfE hT G H.branch
      (fun A hA => G.ahP.tendsto_atTop.eventually (H.bXL A hA))
      aAA
  exact ⟨aTM, d7, hcomplete, hsign, hlocal⟩
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem d9.weA
    (N : d9 g) (hepsilon : N.epsilon ≤ 1 / 200)
    {x : M} (hx : x ∈ N.lK) :
    closure (g.ball x (4 * N.scale)) ⊆ N.carrier := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qh (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  have jg := N.iO
  have hinv : (200 : ℝ) ≤ N.epsilon⁻¹ := by
    simpa only [one_div, inv_inv] using
      one_div_le_one_div_of_le N.epsilon_pos hepsilon
  have h32 : (32 : ℝ) < N.epsilon⁻¹ := by linarith
  have yT : (1 / 2 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon)]
  have uj : (2 * Real.pi + 4) * N.scale <
      N.scale * Real.sqrt (1 - N.epsilon) * 32 := by
    have hh := mul_le_mul_of_nonneg_left yT N.iO.le
    have hpi := mul_lt_mul_of_pos_right Real.pi_lt_four N.iO
    nlinarith [N.iO]
  have hball : g.ball x (4 * N.scale) ⊆ N.bTF 32 := by
    intro y hy
    by_contra hout
    have jG := N.lFa (by norm_num) h32 hout
    have aaW := N.bR1 N.aay hx
    have j4 : g.edist N.center y ≤ ENNReal.ofReal ((2 * Real.pi + 4) * N.scale) := by
      apply (edist_triangle N.center x y).trans
      calc
        g.edist N.center x + g.edist x y ≤
            ENNReal.ofReal ((2 * Real.pi) * N.scale) + ENNReal.ofReal (4 * N.scale) :=
          add_le_add aaW hy.le
        _ = ENNReal.ofReal ((2 * Real.pi + 4) * N.scale) := by
          rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (2 * Real.pi) * N.scale)
            (by linarith [N.iO] : 0 ≤ 4 * N.scale)]
          congr 1
          ring
    exact (not_lt_of_ge (jG.trans j4))
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (by positivity : 0 ≤ (2 * Real.pi + 4) * N.scale)).mpr uj)
  exact (closure_minimal hball (N.dDv h32).isClosed).trans
    (N.bAR h32)
theorem d9.paX :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
        ∀ (N : d9 g) (D : aO g), N.epsilon ≤ l8 →
          ∀ x ∈ N.lK, ∀ r : ℝ, 0 < r →
            D.aF x ≤ r⁻¹ ^ 2 →
            r < 2 * N.scale ∧ closure (g.ball x (2 * r)) ⊆ N.carrier := by
  obtain ⟨l8, aIk, cQ, kq⟩ :=
    d9.eac.{u} (α := 1 / 2) (by norm_num)
  refine ⟨l8, aIk, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N D hepsilon x hx r hr hR
  have hxN := N.abQ hx
  have lZ : |N.scale ^ 2 * D.aF x - 1| < 1 / 2 := by
    simpa only [Prod.eta, N.aif hxN] using
      (kq N D hepsilon (N.dD x).1 (N.aa3 x hxN).2).1
  have ifa : 1 / 2 < N.scale ^ 2 * D.aF x := by
    have h := (abs_lt.mp lZ).1
    linarith
  have j4 : r ^ 2 * D.aF x ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hR (sq_nonneg r)
    have hcancel : r ^ 2 * r⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
    simpa only [hcancel] using h
  have ad7 := mul_lt_mul_of_pos_left ifa (sq_pos_of_pos hr)
  have hbound := mul_le_mul_of_nonneg_left j4 (sq_nonneg N.scale)
  have hlt : r < 2 * N.scale := by nlinarith [N.iO]
  refine ⟨hlt, ?_⟩
  apply (closure_mono ?_).trans
    (N.weA (hepsilon.trans cQ) hx)
  intro y hy
  exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith : 2 * r ≤ 4 * N.scale))
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aFB.Positive
theorem v7O {epsilon : ℝ}
    (he : 0 < epsilon) (aZV : epsilon ≤ 1 / 200) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon / 4 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g), N.epsilon ≤ delta →
        ∀ (q : aZ) (s a : ℝ), |s| ≤ (3 / 2) * epsilon⁻¹ →
          0 < a → (N.scale ^ 2 * N.connection.aF
            (N.cO (q, s))) * a ^ 2 = 1 →
          ∃ Q : d9 g,
            Q.epsilon = epsilon ∧ Q.connection = N.connection ∧
            Q.center = N.cO (q, s) ∧
            Q.carrier = N.region (s - a * epsilon⁻¹) (s + a * epsilon⁻¹) ∧
            Q.lK = range (fun p : aZ => N.cO (p, s)) ∧
            Q.cO = N.cO ∘ bF2.space a s ∧
            Q.dD = bF2.dDk a s ∘ N.dD := by
  obtain ⟨a2X, hd₀, _, kq⟩ :=
    d9.eac.{u} (show 0 < epsilon / 8 by positivity)
  refine ⟨min a2X (epsilon / 4), lt_min hd₀ (by positivity), min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ _ _ g N hN q s a hs ha atI
  have hNe : N.epsilon ≤ epsilon / 4 := hN.trans (min_le_right _ _)
  have emR : 4 * epsilon⁻¹ ≤ N.epsilon⁻¹ := by
    have h := (inv_le_inv₀ (show 0 < epsilon / 4 by positivity) N.epsilon_pos).mpr hNe
    have hi : (epsilon / 4)⁻¹ = 4 * epsilon⁻¹ := by field_simp
    rwa [hi] at h
  have hL : 0 < epsilon⁻¹ := inv_pos.mpr he
  have hsN : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    obtain ⟨hl, hu⟩ := abs_le.mp hs
    constructor <;> linarith
  let c := N.scale ^ 2 * N.connection.aF (N.cO (q, s))
  have bAO : |c - 1| < epsilon / 8 :=
    (kq N N.connection (hN.trans (min_le_left _ _)) q hsN).1
  have hc : 0 < c := by
    have h := (abs_lt.mp bAO).1
    linarith
  have hR : 0 < N.connection.aF (N.cO (q, s)) :=
    (mul_pos_iff_of_pos_left (sq_pos_of_pos N.iO)).mp hc
  have lCU : c * a ^ 2 = 1 := atI
  have dTb : a < 6 / 5 := by
    have faE : 4 / 5 < c := by linarith [(abs_lt.mp bAO).1]
    nlinarith [sq_nonneg (a - 6 / 5)]
  have paR : MapsTo (fun z : ℝ => a * z + s)
      (Ioo (-(2 * (epsilon / 4))⁻¹) (2 * (epsilon / 4))⁻¹)
      (Ioo (-(epsilon / 4)⁻¹) (epsilon / 4)⁻¹) := by
    have hi : (2 * (epsilon / 4))⁻¹ = 2 * epsilon⁻¹ := by field_simp; ring
    have hj : (epsilon / 4)⁻¹ = 4 * epsilon⁻¹ := by field_simp
    intro z hz
    rw [hi] at hz
    rw [hj]
    obtain ⟨hl, hu⟩ := abs_le.mp hs
    have hza := mul_lt_mul_of_pos_left hz.1 ha
    have haz := mul_lt_mul_of_pos_left hz.2 ha
    have haL := mul_lt_mul_of_pos_right dTb hL
    constructor <;> nlinarith
  have hsub : MapsTo (fun z : ℝ => a * z + s)
      (Ioo (-epsilon⁻¹) epsilon⁻¹) (Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :=
    fun z hz => aEd.bC8 N.epsilon_pos hNe
      (paR (aEd.bC8 (by positivity) (by linarith) hz))
  let B : abl := fun z v w =>
    N.scale⁻¹ ^ 2 * oP g N.cO z v w
  have hB : acF (epsilon / 4) 0 B :=
    jKb N.epsilon_pos hNe (by norm_num) N.aj0.close
  have bJa : ∀ (z : e8) (d e : ℝ) (v w : aiK z),
      B z (d • v) (e • w) = d * e * B z v w := by
    intro z d e v w
    simp only [B, oP, map_smul, smul_apply, smul_eq_mul]
    ring
  have lZ := bF2.v7R
    (show 0 < epsilon / 4 by positivity) (by linarith) hc
    (show |c - 1| ≤ (epsilon / 4) / 2 by linarith) ha lCU s B hB bJa paR
  have cmT := jKb (show 0 < 2 * (epsilon / 4) by positivity)
    (show 2 * (epsilon / 4) ≤ epsilon by linarith) (by norm_num : (0 : ℝ) < 1) lZ
  have jg : c * N.scale⁻¹ ^ 2 =
      N.connection.aF (N.cO (q, s)) := by
    dsimp only [c]
    field_simp [N.iO.ne']
  have adD : acF epsilon 0 (fun z v w =>
      N.connection.aF (N.cO (q, s)) *
        bF2.pullback a s (oP g N.cO) z v w) := by
    convert cmT using 1
    funext z v w
    dsimp only [bF2.pullback, B]
    rw [← mul_assoc, jg]
  have lC := N.paS s hsub g
    (N.connection.aF (N.cO (q, s))) adD
  let Q := N.fSB ha s hsub g N.connection he (by linarith) q hR lC
  refine ⟨Q, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · rw [N.paT]
    congr 1 <;> ring
  · exact N.paU ha s hsub g N.connection he
      (by linarith) q hR lC
end PoincareMT.aFB.Positive
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology InnerProductSpace BigOperators
universe u
namespace PoincareMT
open bY.Splitting Poincare.Geometry.Riemannian.akh
theorem pe1
    {E : Type*} [Qk E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin 3) ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    {α : ℝ} (hB : ∀ i j, |B (b i) (b j)| ≤ α) (v : E) :
    |B v v| ≤ 9 * α * ‖v‖ ^ 2 := by
  have hc (i : Fin 3) : |b.repr v i| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs, b.repr.norm_map] using PiLp.norm_apply_le (b.repr v) i
  have he : B v v = ∑ i : Fin 3, ∑ j : Fin 3,
      b.repr v i * b.repr v j * B (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  calc
    |∑ i : Fin 3, ∑ j : Fin 3, b.repr v i * b.repr v j * B (b i) (b j)| ≤
        ∑ i : Fin 3, ∑ j : Fin 3, |b.repr v i * b.repr v j * B (b i) (b j)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖v‖ * ‖v‖ * α := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hc i) (hc j) (abs_nonneg _) (norm_nonneg _))
        (hB i j) (abs_nonneg _) (mul_self_nonneg _)
    _ = 9 * α * ‖v‖ ^ 2 := by simp; ring
theorem gDo (v : Qa ℝ (Fin 3)) :
    ‖v‖ ^ 2 ≤ aPd.inner 0 v v := by
  change ‖v‖ ^ 2 ≤ bFQ
    ((RiemannianMetric.alu 2).symm 0)
    ((RiemannianMetric.alu 2).symm v)
    ((RiemannianMetric.alu 2).symm v)
  simp only [map_zero, ctI, Prod.fst_zero, norm_zero,
    zero_pow (by norm_num : 2 ≠ 0), zero_add, real_inner_self_eq_norm_sq]
  change ‖v‖ ^ 2 ≤ 2 * (16 / (4 : ℝ) ^ 2) *
    ‖Poincare.EuclideanSpace.aYw v‖ ^ 2 + v 0 * v 0
  norm_num
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ]
  simp only [Poincare.EuclideanSpace.ieD]
  nlinarith [Finset.sum_nonneg (fun (i : Fin 2) (_ : i ∈ Finset.univ) =>
    sq_nonneg (v i.succ))]
namespace d9
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem wgJ (N : d9 g) (D : aO g)
    (q : aZ) (s : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hcoeff : ∀ i j : Fin 3,
      |D.e4 (N.bmV q s 0)
        (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0
          (afE i))
        (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0
          (afE j)) -
        (if i = j ∧ i ≠ 2 then 1 else 0)| ≤ α)
    (v : Qa ℝ (Fin 3)) :
    |D.e4 (N.bmV q s 0)
        (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0 v)
        (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0 v) -
      ⟪((RiemannianMetric.alu 2).symm v).1,
        ((RiemannianMetric.alu 2).symm v).1⟫_ℝ| ≤
      9 * α * aPd.inner 0 v v := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).reindex ((finRotate 3).symm)
  let L := (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0).toLinearMap
  let D₀ := aPd.a6k
  let B := (cgk D (N.bmV q s 0)).compl₁₂ L L -
    cgk D₀ 0
  have hb (i : Fin 3) : b i = afE i := by
    rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_toBasis]
    rfl
  have hB (i j : Fin 3) : |B (b i) (b j)| ≤ α := by
    simpa only [B, hb, LinearMap.sub_apply, LinearMap.compl₁₂_apply,
      bS8, lFu, L,
      ContinuousLinearMap.coe_coe] using hcoeff i j
  have h := pe1 b B hB v
  change |cgk D (N.bmV q s 0) (L v) (L v) -
    cgk D₀ 0 v v| ≤ 9 * α * ‖v‖ ^ 2 at h
  rw [bS8, bS8, lFv] at h
  exact h.trans (mul_le_mul_of_nonneg_left (gDo v)
    (by positivity))
theorem pe2 (N : d9 g)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : Qa ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0 v =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, s)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0
          ((RiemannianMetric.alu 2).symm v).1,
          ((RiemannianMetric.alu 2).symm v).2) := by
  rw [N.lFw q s
    (by simpa only [map_zero, add_zero] using hs), map_zero, add_zero]
  let c := chartAt (Qa ℝ (Fin 2)) q
  have hc : MDifferentiableAt (𝓡 2) (𝓡 2) c.symm 0 := by
    apply ((contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := q)).contMDiffAt
      ?_).mdifferentiableAt (by simp)
    exact c.open_target.mem_nhds (by rw [bfL]; trivial)
  let L₁ := ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ
  let L₂ := ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ
  have h₁ := hc.comp (0, s) L₁.mdifferentiableAt
  have h₂ := L₂.mdifferentiableAt (x := (0, s))
  have hf := (N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (c.symm 0, s) ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from
        ⟨mem_univ _, hs⟩))).mdifferentiableAt (by simp)
  have hh := mfderiv_comp (0, s) hf (h₁.prodMk h₂)
  have hL₁ : mfderiv 𝓘(ℝ, n6) (𝓡 2) L₁ (0, s) = L₁ :=
    L₁.mfderiv_eq
  have hL₂ : mfderiv 𝓘(ℝ, n6) 𝓘(ℝ, ℝ) L₂ (0, s) = L₂ :=
    L₂.mfderiv_eq
  rw [mfderiv_prodMk h₁ h₂, mfderiv_comp (0, s) hc L₁.mdifferentiableAt, hL₁, hL₂] at hh
  have hh' := congrArg (fun A => A ((RiemannianMetric.alu 2).symm v)) hh
  change mfderiv 𝓘(ℝ, n6) (𝓡 3)
      (N.bym q) (0, s) ((RiemannianMetric.alu 2).symm v) =
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO
      ((chartAt (Qa ℝ (Fin 2)) q).symm 0, s)
      (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0
        ((RiemannianMetric.alu 2).symm v).1,
        ((RiemannianMetric.alu 2).symm v).2) at hh'
  erw [a9O] at hh'
  exact hh'
theorem wgK (N : d9 g) (D : aO g)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {α : ℝ} (hα : 0 ≤ α)
    (hcoeff : ∀ i j : Fin 3,
      |D.e4 (N.bmV q s 0)
        (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0
          (afE i))
        (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0
          (afE j)) -
        (if i = j ∧ i ≠ 2 then 1 else 0)| ≤ α)
    (v : aiK (q, s)) :
    |D.e4 (N.cO (q, s))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, s) v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, s) v) -
      (1 / 2 : ℝ) * (ada 0 (q, s) v v - v.2 ^ 2)| ≤
      9 * α * ada 0 (q, s) v v := by
  let L := mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0
  have hL : Function.Surjective L := by
    apply LinearMap.surjective_of_injective (f := L.toLinearMap)
    apply (injective_iff_map_eq_zero L).mpr
    intro a ha
    have h := cOo q 0 a a
    rw [a9O] at h
    change (ady 2).inner q (L a) (L a) = _ at h
    rw [ha] at h
    norm_num [real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
  obtain ⟨a, ha⟩ := hL v.1
  let V := RiemannianMetric.alu 2 (a, v.2)
  have hV : (RiemannianMetric.alu 2).symm V = (a, v.2) :=
    (RiemannianMetric.alu 2).symm_apply_apply _
  have aaW : (ady 2).inner q v.1 v.1 = ⟪a, a⟫_ℝ := by
    have h := cOo q 0 a a
    rw [a9O] at h
    change (ady 2).inner q (L a) (L a) = _ at h
    rw [ha] at h
    norm_num only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, one_mul] at h
    exact h
  have d7 : aPd.inner 0 V V =
      ada 0 (q, s) v v := by
    change bFQ ((RiemannianMetric.alu 2).symm 0)
      ((RiemannianMetric.alu 2).symm V)
      ((RiemannianMetric.alu 2).symm V) = _
    rw [map_zero, hV, ctI]
    change _ = 2 * (1 - 0) * (ady 2).inner q v.1 v.1 + v.2 * v.2
    rw [aaW]
    norm_num only [Prod.fst_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
      sub_zero, mul_one]
  have a95 : ⟪a, a⟫_ℝ =
      (1 / 2 : ℝ) * (ada 0 (q, s) v v - v.2 ^ 2) := by
    change _ = (1 / 2 : ℝ) *
      (2 * (1 - 0) * (ady 2).inner q v.1 v.1 + v.2 * v.2 - v.2 ^ 2)
    rw [aaW]
    ring
  have hderiv : mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0 V =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, s) v := by
    rw [N.pe2 q hs, hV]
    change (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, s))
      (L a, v.2) = _
    rw [ha, Prod.mk.eta]
  have h := N.wgJ D q s hα hcoeff V
  erw [hderiv, hV, d7] at h
  rw [jLe] at h
  simpa only [a95] using h
theorem eQi :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g) (D : aO g), N.epsilon ≤ ε₀ →
      ∀ z ∈ N.acG, ∀ v : aiK z,
        |D.e4 (N.cO z)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v) -
          (1 / 2 : ℝ) * (ada 0 z v v - v.2 ^ 2)| ≤
          (1 / 100 : ℝ) * ada 0 z v v := by
  obtain ⟨ε₀, hε₀, cQ, adh⟩ := eac.{u}
    (show (0 : ℝ) < 1 / 900 by norm_num)
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N D hε z hz v
  have hc := (adh N D hε z.1 hz.2).2
  have h := N.wgK D z.1 hz.2
    (show (0 : ℝ) ≤ 1 / 900 by norm_num) (fun i j => (hc i j).le) v
  norm_num at h ⊢
  exact h
end d9
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
noncomputable def aMA (N : d9 g) (x : M) : Qh (𝓡 3) x :=
  N.scale⁻¹ • mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
    N.cO (N.dD x) (0, 1)
theorem oQy (N : d9 g)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    N.dnC q s (baC 2) =
      N.aMA (N.cO (q, s)) := by
  let d : e8 → Qa ℝ (Fin 3) :=
    fun z => mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z (0, 1)
  change N.scale⁻¹ • (mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) 0
    (baC 2) : Qa ℝ (Fin 3)) =
      N.scale⁻¹ • d (N.dD (N.cO (q, s)))
  rw [N.aib ⟨mem_univ _, hs⟩]
  exact congrArg (fun v : Qa ℝ (Fin 3) => N.scale⁻¹ • v)
    (N.vbk q hs)
theorem lmB {α : ℝ} (hα : 0 < α) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [Qe M] [Qg M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon ≤ oB →
      ∀ x : M, x ∈ N.carrier → x ∈ N'.carrier →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        g.cV x (N'.aMA x - σ • N.aMA x) < α := by
  obtain ⟨oB, hpos, hcap, adh⟩ := vbl.{u} hα
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hN' x hx hx'
  have hz := N.aa3 x hx
  have hz' := N'.aa3 x hx'
  have hp := N.aif hx
  have hp' := N'.aif hx'
  obtain ⟨σ, hσ, h⟩ := adh N N' hN hN'
    (N.dD x).1 (N'.dD x).1 hz.2 hz'.2 (hp.trans hp'.symm)
  refine ⟨σ, hσ, ?_⟩
  let a : Qa ℝ (Fin 3) := N.dnC
    (N.dD x).1 (N.dD x).2 (baC 2)
  let a' : Qa ℝ (Fin 3) := N'.dnC
    (N'.dD x).1 (N'.dD x).2 (baC 2)
  have ha : a = (N.aMA x : Qa ℝ (Fin 3)) :=
    (N.oQy (N.dD x).1 hz.2).trans
      (congrArg (fun y => (N.aMA y : Qa ℝ (Fin 3))) hp)
  have ha' : a' = (N'.aMA x : Qa ℝ (Fin 3)) :=
    (N'.oQy (N'.dD x).1 hz'.2).trans
      (congrArg (fun y => (N'.aMA y : Qa ℝ (Fin 3))) hp')
  let Q : M → Qa ℝ (Fin 3) → ℝ := fun y v => g.cV y v
  change Q (N.cO (N.dD x)) (a' - σ • a) < α at h
  rw [hp, ha, ha'] at h
  exact h
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
variable {F : uO.{u}} {t epsilon : ℝ}
  (S : zS F t epsilon)
  (H : btv (C := F.slice t)
    (U := ak9 S) (J := bfO)
    (a7Y S) (zS.bqX S))
  (Q : ℝ) (hQ : 0 < Q) (tau : ℝ) (kB : 0 < tau)
  (ko : tau ≤ Q * S.scale ^ 2 / 4)
  (U : Set (Qa ℝ (Fin 3))) (hU : IsOpen U) [Nonempty U]
  (e : U → (F.slice t).carrier)
  (he : letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
  (w7 : ∀ x, e x ∈ S.carrier)
def zS.fOH : U → ak9 S :=
  fun x => ⟨e x, w7 x⟩
include he
theorem zS.ifz :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (zS.fOH S U e w7) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  intro x
  let f := zS.fOH S U e w7
  have hi := c0U (ak9 S) (f x)
  have yQ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hi.localInverse (e x) :=
    hi.localInverse_isLocalDiffeomorphAt
  apply ((he x).comp (𝓡 3) (ak9 S) yQ).congr_of_eventuallyEq
  filter_upwards [hi.localInverse_eventuallyEq_right.comp_tendsto
    (he x).contMDiffAt.continuousAt] with y hy
  apply Subtype.ext
  exact hy.symm
def zS.loM :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    bY 3 U (Icc (-tau) 0) :=
  (zS.bye S H Q hQ tau kB ko).cQ6
    U hU (zS.fOH S U e w7)
    (zS.ifz S U hU e he w7)
theorem zS.vg5 :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∀ (x : U) (v w : TangentSpace (𝓡 3) x),
      ((zS.loM S H Q hQ tau kB ko
        U hU e he w7).metric 0).inner x v w =
        Q * (F.metric t).inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
          (mfderiv (𝓡 3) (𝓡 3) e x w) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  intro x v w
  let f := zS.fOH S U e w7
  have hf := zS.ifz S U hU e he w7
  have hderiv (z : TangentSpace (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : ak9 S → (F.slice t).carrier)
          (f x) (mfderiv (𝓡 3) (𝓡 3) f x z) =
        mfderiv (𝓡 3) (𝓡 3) e x z := by
    exact (mfderiv_comp_apply x
      ((contMDiff_subtype_val (n := ∞) (f x)).mdifferentiableAt (by simp))
      ((hf x).mdifferentiableAt (by simp)) z).symm
  change ((zS.bye S H Q hQ tau kB ko).metric 0).inner
    (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) = _
  rw [zS.vg6, hderiv, hderiv]
  rfl
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
local notation "E" => EuclideanSpace ℝ (Fin 3)
def zS.cgt
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon)
    (H : btv (C := F.slice t)
      (U := ak9 S) (J := bfO)
      (a7Y S) (zS.bqX S)) :
    bY 3 (ak9 S) (Icc (-(1 / 8 : ℝ)) 0) :=
  Poincare.Geometry.bY.ad8.asr
    (zS.aRk S H)
    (fun _ hs => ⟨by linarith [hs.1], hs.2⟩) ordConnected_Icc
    ⟨-(1 / 8 : ℝ), by norm_num, 0, by norm_num, by norm_num⟩
theorem vgP
    (axL : bvE.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∃ K R rho : ℝ, ∃ jD : 0 < rho,
        0 < K ∧ 0 < R ∧ R < 1 / 8 ∧ 2 * rho < R ∧
        ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
          ∀ (F : ℕ → uO.{u}) (t : ℕ → ℝ)
            (S : ∀ i, zS (F i) (t i) epsilon)
            (H : ∀ i, btv (C := (F i).slice (t i))
              (U := ak9 (S i)) (J := bfO)
              (a7Y (S i)) (zS.bqX (S i))),
            ∃ dQ : ∀ i, PartialDiffeomorph (𝓡 3) (𝓡 3) E (ak9 (S i)) ∞,
              (∀ i, (dQ i).source = Metric.ball 0 R ∧
                (dQ i).target =
                  ((zS.aRk (S i) (H i)).metric 0).ball
                  (baF (S i)) R ∧
                dQ i 0 = baF (S i) ∧
                (∀ x ∈ Metric.ball 0 R,
                  ((zS.aRk (S i) (H i)).metric 0).edist
                    (baF (S i)) (dQ i x) = ENNReal.ofReal ‖x‖) ∧
                (∀ v w, ((zS.aRk
                  (S i) (H i)).metric 0).c7
                  (dQ i) 0 v w = inner ℝ v w) ∧
                (∀ x ∈ Metric.closedBall (0 : E) (2 * rho), ∀ v,
                  (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤
                    ((zS.aRk
                      (S i) (H i)).metric 0).c7
                      (dQ i) x v v ∧
                  ((zS.aRk
                    (S i) (H i)).metric 0).c7
                    (dQ i) x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) ∧
                ((zS.aRk
                  (S i) (H i)).connection 0).aF
                  (dQ i 0) = 1) ∧
              (∀ i s, s ∈ Icc (-(1 / 8 : ℝ)) 0 → ∀ x : ak9 (S i),
                ((zS.cgt
                  (S i) (H i)).connection s).iQ
                  x ≤ K) ∧
              (letI : Nonempty (Metric.ball (0 : E) rho) := ⟨⟨0, Metric.mem_ball_self jD⟩⟩;
                Nonempty (cge
                  (fun i => zS.cgt (S i) (H i))
                  (Metric.ball 0 rho) Metric.isOpen_ball (fun i x => dQ i x))) := by
  classical
  obtain ⟨l8, aIk, ap3, K, R, rho, hK, _hRdef,
      hR, a2H, jD, atx, acg⟩ :=
    vgF axL
  refine ⟨l8, aIk, ap3, K, R, rho, jD, hK, hR, a2H, atx, ?_⟩
  intro epsilon hepsilon cQ F t S H
  obtain ⟨B, hB, hsource⟩ := acg epsilon hepsilon cQ
  have hex (i : ℕ) := hsource (F i) (t i) (S i) (H i)
  choose kq L dQ hdomain htarget hzero hL aYO hnormal ow oM
    hdist hell qO hscalar using hex
  refine ⟨dQ, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hdomain i, htarget i, hzero i, hdist i, hnormal i, hell i, hscalar i⟩
  · intro i s hs x
    exact kq i s ⟨by linarith [hs.1], hs.2⟩ x
  · exact u8o
      (by norm_num : (0 : ℝ) < 1 / 8) jD atx hK.le
      (fun i => zS.cgt (S i) (H i))
      (fun i => baF (S i)) L dQ hdomain hzero hL aYO ow oM
      hell (fun i s hs x => kq i s ⟨by linarith [hs.1], hs.2⟩ x)
      B (fun m => (hB m).le)
      (fun m i s hs x hx => qO i m s ⟨by linarith [hs.1], hs.2⟩ x hx)
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vGy
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (Z W : G.Horizontal x)
    {b c : ℝ} (hb : (Z, b) ∈ E.domain) (hc : c ∈ Ioo 0 b)
    (hmin : ajV (E.path Z b hb (hc.1.trans hc.2)))
    (hZ : (Z, c) ∈ E.domain) (hker : E.differential Z c hZ W = 0) : W = 0 := by
  obtain ⟨j, V, lift, hV, hcenter, hlift, hright, _⟩ :=
    cbj G (E.gamma Z c)
  obtain ⟨U, hU, hzero, akt, _⟩ :=
    o0o jo j5 E Z W hb hc j lift hV hlift hright hcenter
  have apV := o0q E Z W hU hzero akt hc hZ hker
    j lift ((hlift _ hcenter).contMDiffAt (hV.mem_nhds hcenter))
  have aev := vFk v8 jo j5 E Z W hb hc
    hmin hZ hker j lift hV hlift hright hcenter
  obtain ⟨aaL, hderiv⟩ := vGz jo j5 E Z W hb hc
    hU hzero akt j lift hV hlift hright hcenter apV aev
  have hcC : c ∈ nU 0 (b ^ 2) := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq (hc.1.trans hc.2).le]
    exact ⟨hc.1.le, hc.2.le⟩
  exact vGk jo j5
    (cIP E Z b hb (hc.1.trans hc.2)) W hcC aaL hderiv
theorem vGx
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (Z : G.Horizontal x)
    {b c : ℝ} (hb : (Z, b) ∈ E.domain) (hc : c ∈ Ioo 0 b)
    (hmin : ajV (E.path Z b hb (hc.1.trans hc.2)))
    (hZ : (Z, c) ∈ E.domain) : Function.Bijective (E.differential Z c hZ) := by
  let L := (E.differential Z c hZ).toLinearMap
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).mpr
    (fun W hW => vGy v8 jo j5 E Z W hb hc hmin hZ hW)
  let : FiniteDimensional ℝ (G.Horizontal (E.gamma Z c)) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n)) G.Horizontal (E.gamma Z c)
  have hdim : Module.finrank ℝ (G.Horizontal x) = Module.finrank ℝ (G.Horizontal (E.gamma Z c)) :=
    (VectorBundle.finrank_eq ℝ (Qa ℝ (Fin n)) G.Horizontal x).trans
      (VectorBundle.finrank_eq ℝ (Qa ℝ (Fin n)) G.Horizontal (E.gamma Z c)).symm
  exact (LinearEquiv.ofInjectiveOfFinrankEq L hinj hdim).bijective
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
section Capture
variable {C : Type u} [Qb C]
  [Qc (Qa ℝ (Fin n)) C] [Qd (𝓡 n) ∞ C]
  [T3Space C] [Qm C] [SecondCountableTopology C]
  [Qe C] [Qg C] {K : mO}
  {e : auf G.e9 (G.oZ.interval K) C}
  {g : aPa e} {F : bY n C K.domain} {T iE : ℝ}
  (D : ctB G C K e g F T iE)
  (v8 : aR5.{u, u} G.wC G.oZ)
  (bPC : d8V G)
omit [T3Space C] [Qm C] [SecondCountableTopology C]
  [Qe C] [Qg C] in
private theorem vKe {a b q : C} {τ : ℝ} (h : a = b)
    (r : aZQ F T iE a q τ) :
    (h ▸ r : aZQ F T iE b q τ).path.curve = r.path.curve := by
  cases h
  rfl
include D v8 bPC
theorem vKf
    (akk : aKl F T iE)
    {τ : ℝ} {x : G.Point} (E : acB G T x)
    (H : alT G T τ x E) (hmax : τ < iE) (hx : x ∈ range e.tol9)
    (Z : G.Horizontal x) (hZ : Z ∈ H.carrier)
    (p : zH G T 0 τ x (H.av4 Z)) (hp : ajV p)
    (hc : ∀ s ∈ Icc 0 τ, p.curve s ∈ range e.tol9) :
    ∃ r : aZQ F T iE
        (D.point_map x) (D.point_map (H.av4 Z)) τ,
      r.path.curve = (D.bqN 0 τ x (H.av4 Z) p hc).curve := by
  rcases hx with ⟨⟨t₀, c₀⟩, rfl⟩
  have hT : T = t₀.val := E.a0H.symm.trans (e.asE (t₀, c₀))
  subst T
  obtain ⟨r, hr⟩ :=
    vJ7 t₀ c₀ D v8 bPC akk E H
      hmax Z hZ p hp hc
  let hbase := (D.cIc t₀ c₀).symm
  exact ⟨hbase ▸ r, (vKe hbase r).trans hr⟩
theorem vKg
    (hL : an6 F T iE)
    (akk : aKl F T iE)
    (ko : Icc (T - iE) T ⊆ K.domain)
    {τ : ℝ} {x : G.Point} (E : acB G T x)
    (H : alT G T τ x E) (hmax : τ < iE) (hx : x ∈ range e.tol9) :
    m7 (G.slices (T - τ)).abN
      ({q | q.val ∈ range e.tol9} \ (H.ahe '' H.carrier)) = 0 := by
  rcases hx with ⟨⟨t₀, c₀⟩, rfl⟩
  have hT : T = t₀.val := E.a0H.symm.trans (e.asE (t₀, c₀))
  subst T
  exact vKh t₀ c₀ D v8 bPC
    hL akk ko E H hmax
end Capture
theorem vwE
    (v8 : aR5.{u, u} G.wC G.oZ)
    (bPC : d8V G) (O : b1b.{u} n) :
    fh0 G O := by
  intro C _ _ _ _ _ _ _ _ K e g F T iE hT aaJ ko acn D
  let L := Classical.choice (O.m08 C K.domain F T iE hT aaJ ko acn)
  let eQv := Classical.choice (O.m09 C K.domain F T iE hT aaJ ko acn L)
  let V := Classical.choice (O.m10 C K.domain F T iE hT aaJ ko acn L eQv)
  refine ⟨{
    L := L
    eQv := eQv
    V := V
    ltJ := fun _ _ _ _ p hc => gAG D v8 p hc
    vwY := fun _ _ _ _ _ _ hmax hx _ =>
      vKi D hmax hx
    gxn := fun _ _ _ hτ hmax htx hty hx hy =>
      o18 D v8 hτ hmax htx hty hx hy
    gxm := fun _ _ _ _ hmax hx p hc =>
      gAH D v8 hmax hx p hc
    vwZ := fun _ _ _ hmax hx E H Z hZ _ p hp _ hc =>
      vKf D v8 bPC eQv E H hmax hx Z hZ p hp hc
    vw0 := fun _ _ _ H hmax hx =>
      vKj D v8 ko H hmax hx
    vw1 := fun _ _ _ H hmax hx => lxQ D H hmax hx
    vw2 := fun _ _ _ H hmax hx =>
      vKk D v8 ko H hmax hx
    idc := fun _ _ E H hmax hx =>
      vKg D v8 bPC L eQv ko E H hmax hx
    lk1 := ?_ }, rfl, rfl, rfl⟩
  intro τ hτ hmax A hA hc
  have ht : T - τ ∈ K.domain :=
    ko ⟨sub_le_sub_left hmax.le T, sub_le_self T hτ.le⟩
  exact lxR D v8 ⟨T - τ, ht⟩ hA hc
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vxm
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {τ : ℝ} (q : (G.slices (T - τ)).Point)
    (hq : q.val ∈ range (fun z : aFx G E => E.gamma z.1.1 z.1.2)) :
    ∃ B : LinearMap.BilinForm ℝ (G.Horizontal q.val),
      (∀ v w, baM G q (azw G T 0 x) v w =
        B v w) ∧ ∀ v w, B v w = B w v := by
  let S := G.slices (T - τ)
  let : Qc (Qa ℝ (Fin n)) S.Point := S.chartedSpace
  let D := G.wC.at1 (T - τ)
  let f : S.Point → ℝ := fun r => azw G T 0 x r.val
  let j := S.aoE q
  obtain ⟨H, hH⟩ := lt1 D f q
    (ih0 jo j5 E q hq)
  let A : LinearMap.BilinForm ℝ (Qh (𝓡 n) q) := {
    toFun := fun v => (H v).toLinearMap
    map_add' := by
      intro v w
      ext z
      exact congrArg (fun C : Qa ℝ (Fin n) →L[ℝ] ℝ => C z) (H.map_add v w)
    map_smul' := by
      intro c v
      ext z
      exact congrArg (fun C : Qa ℝ (Fin n) →L[ℝ] ℝ => C z) (H.map_smul c v) }
  let B := A.comp j.symm.toLinearMap j.symm.toLinearMap
  have hpair (v w : G.Horizontal q.val) :
      baM G q (azw G T 0 x) v w = B v w :=
    hH (j.symm v) (j.symm w)
  refine ⟨B, hpair, ?_⟩
  let O := range (fun z : aFx G E => E.gamma z.1.1 z.1.2)
  let U := (fun r : S.Point => r.val) ⁻¹' O
  have hU : IsOpen U := (eQw E).preimage S.aBh.continuous
  have hf : Qj (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f U :=
    (fPO jo j5 E).comp
      S.aBh.contMDiffOn (fun _ hr => hr)
  intro v w
  rw [← hpair, ← hpair]
  exact M04.hY7 D hU hf hq (j.symm v) (j.symm w)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
  (v8 : ao8.{0} n)
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
private theorem o1l {S : wN n X time I}
    {T b τ : ℝ} {x y : S.Point} (hb : b = 0) (f : ℝ → S.Point) :
    (∃ p : zH S T b τ x y,
      EqOn p.curve f (Icc b τ) ∧ ajV p ∧
        ∀ q : zH S T b τ x y,
          ajV q → EqOn q.curve p.curve (Icc b τ)) ↔
    (∃ p : zH S T 0 τ x y,
      EqOn p.curve f (Icc 0 τ) ∧ ajV p ∧
        ∀ q : zH S T 0 τ x y,
          ajV q → EqOn q.curve p.curve (Icc 0 τ)) := by
  subst b
  rfl
include v8 in
theorem o1m {T τ : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (Z : G.Horizontal x) :
    caV G T τ x E Z ↔
      caV (atR j5 acC G Q hQ a)
        (afw Q a T) (Q * τ) x E'
          (aX8 G.e9 Q hQ a x Z) := by
  let A := aX8 G.e9 Q hQ a x
  have hdom : (Z, Real.sqrt τ) ∈ E.domain ↔ (A Z, Real.sqrt (Q * τ)) ∈ E'.domain := by
    simpa only [Real.sqrt_mul hQ.le] using
      lxb v8 j5 acC G Q hQ a E E' Z (Real.sqrt τ)
  constructor
  · rintro ⟨hs, p, hc, hm, hu⟩
    refine ⟨hdom.mp hs, ?_⟩
    have he : E'.gamma (A Z) (Real.sqrt (Q * τ)) = E.gamma Z (Real.sqrt τ) := by
      simpa only [Real.sqrt_mul hQ.le] using
        eQ1 v8 j5 acC G Q hQ a E E' Z (Real.sqrt τ) hs
    rw [he]
    have z4 : ∃ p' : zH (atR j5 acC G Q hQ a)
        (afw Q a T) (Q * 0) (Q * τ) x (E.gamma Z (Real.sqrt τ)),
        EqOn p'.curve (fun r => E'.gamma (A Z) (Real.sqrt r)) (Icc (Q * 0) (Q * τ)) ∧
        ajV p' ∧
        ∀ q : zH (atR j5 acC G Q hQ a)
            (afw Q a T) (Q * 0) (Q * τ) x (E.gamma Z (Real.sqrt τ)),
          ajV q → EqOn q.curve p'.curve (Icc (Q * 0) (Q * τ)) := by
      refine ⟨bTs j5 acC G Q hQ a p, ?_,
        (ijF j5 acC G Q hQ a p).mpr hm,
        (o1n j5 acC G Q hQ a p).mpr hu⟩
      intro r hr
      have ht : r / Q ∈ Icc 0 τ := by
        exact ⟨div_nonneg (by simpa only [mul_zero] using hr.1) hQ.le,
          (div_le_iff₀ hQ).mpr (by simpa only [mul_comm] using hr.2)⟩
      change p.curve (r / Q) = E'.gamma (A Z) (Real.sqrt r)
      rw [hc ht]
      have heq := o07 v8 j5 acC G Q hQ a
        E E' Z hs ht
      simpa only [mul_div_cancel₀ _ hQ.ne'] using heq.symm
    exact (o1l (mul_zero Q) _).mp z4
  · rintro ⟨hs', hp⟩
    have hs := hdom.mpr hs'
    refine ⟨hs, ?_⟩
    have he : E'.gamma (A Z) (Real.sqrt (Q * τ)) = E.gamma Z (Real.sqrt τ) := by
      simpa only [Real.sqrt_mul hQ.le] using
        eQ1 v8 j5 acC G Q hQ a E E' Z (Real.sqrt τ) hs
    rw [he] at hp
    have z4 : ∃ p' : zH (atR j5 acC G Q hQ a)
        (afw Q a T) (Q * 0) (Q * τ) x (E.gamma Z (Real.sqrt τ)),
        EqOn p'.curve (fun r => E'.gamma (A Z) (Real.sqrt r)) (Icc (Q * 0) (Q * τ)) ∧
        ajV p' ∧
        ∀ q : zH (atR j5 acC G Q hQ a)
            (afw Q a T) (Q * 0) (Q * τ) x (E.gamma Z (Real.sqrt τ)),
          ajV q → EqOn q.curve p'.curve (Icc (Q * 0) (Q * τ)) := by
      exact (o1l (mul_zero Q) _).mpr hp
    obtain ⟨p', hc, hm, hu⟩ := z4
    let p := doG j5 acC G Q hQ a p'
    have hright : bTs j5 acC G Q hQ a p = p' :=
      fQE j5 acC G Q hQ a p'
    refine ⟨p, ?_, ?_, ?_⟩
    · intro r hr
      change p'.curve (Q * r) = E.gamma Z (Real.sqrt r)
      rw [hc ⟨mul_le_mul_of_nonneg_left hr.1 hQ.le,
        mul_le_mul_of_nonneg_left hr.2 hQ.le⟩]
      exact o07 v8 j5 acC G Q hQ a E E' Z hs hr
    · apply (ijF j5 acC G Q hQ a p).mp
      simpa only [hright] using hm
    · apply (o1n j5 acC G Q hQ a p).mp
      simpa only [hright] using hu
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
  (v8 : ao8.{0} n)
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
noncomputable def lxk
    (S : ald n X time I) (p q : S.Point) (h : q = p) :
    S.Horizontal p ≃L[ℝ] (M13.aLp S Q hQ a).Horizontal q := by
  subst q
  exact M13.aB1 S Q hQ a p
theorem vH9
    (S : ald n X time I) (p q : S.Point) (h : q = p) (v : S.Horizontal p) :
    (show ahC n from (lxk Q hQ a S p q h v).val) = v.val := by
  subst q
  rfl
include v8 in
theorem lxl {T : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (Z W : G.Horizontal x) (s : ℝ)
    (hs : (Z, s) ∈ E.domain)
    (hs' : (aX8 G.e9 Q hQ a x Z, Real.sqrt Q * s) ∈ E'.domain) :
    (show ahC n from
      (E'.differential (aX8 G.e9 Q hQ a x Z)
        (Real.sqrt Q * s) hs' (aX8 G.e9 Q hQ a x W)).val) =
      (E.differential Z s hs W).val := by
  let A := aX8 G.e9 Q hQ a x
  have w8 : Continuous (fun r : ℝ => Z + r • W) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hU := (fiC E s).preimage w8
  have hzero : (0 : ℝ) ∈ (fun r : ℝ => Z + r • W) ⁻¹' {V | (V, s) ∈ E.domain} := by
    simpa only [mem_preimage, mem_ofPred_eq, zero_smul, add_zero] using hs
  have hlocal : (fun r : ℝ => E'.gamma (A Z + r • A W) (Real.sqrt Q * s)) =ᶠ[𝓝 0]
      (fun r : ℝ => E.gamma (Z + r • W) s) := by
    filter_upwards [hU.mem_nhds hzero] with r hr
    rw [← map_smul, ← map_add]
    exact eQ1 v8 j5 acC G Q hQ a E E' (Z + r • W) s hr
  have hderiv := congrArg (fun L => L (1 : ℝ))
    (hlocal.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := gI n))
  erw [jGe E' (A Z) (A W) hs', jGe E Z W hs] at hderiv
  exact hderiv
theorem vIa {T : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (Z : G.Horizontal x) (s : ℝ)
    (hs : (Z, s) ∈ E.domain)
    (hs' : (aX8 G.e9 Q hQ a x Z, Real.sqrt Q * s) ∈ E'.domain) :
    (E'.differential (aX8 G.e9 Q hQ a x Z) (Real.sqrt Q * s) hs').comp
        (aX8 G.e9 Q hQ a x).toContinuousLinearMap =
      (lxk Q hQ a G.e9 (E.gamma Z s)
        (E'.gamma (aX8 G.e9 Q hQ a x Z) (Real.sqrt Q * s))
        (eQ1 v8 j5 acC G Q hQ a
          E E' Z s hs)).toContinuousLinearMap.comp
          (E.differential Z s hs) := by
  apply ContinuousLinearMap.ext
  intro W
  apply Subtype.ext
  exact (lxl v8 j5 acC G Q hQ a E E' Z W s hs hs').trans
    (vH9 Q hQ a G.e9 _ _ _ (E.differential Z s hs W)).symm
include v8 in
theorem vIb {T : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (Z : G.Horizontal x) (s : ℝ)
    (hs : (Z, s) ∈ E.domain)
    (hs' : (aX8 G.e9 Q hQ a x Z, Real.sqrt Q * s) ∈ E'.domain) :
    Function.Bijective (E'.differential (aX8 G.e9 Q hQ a x Z)
      (Real.sqrt Q * s) hs') ↔ Function.Bijective (E.differential Z s hs) := by
  let A := aX8 G.e9 Q hQ a x
  let B := lxk Q hQ a G.e9 (E.gamma Z s)
    (E'.gamma (A Z) (Real.sqrt Q * s))
    (eQ1 v8 j5 acC G Q hQ a E E' Z s hs)
  have hcomp := vIa v8 j5 acC G Q hQ a E E' Z s hs hs'
  calc
    _ ↔ Function.Bijective ((E'.differential (A Z) (Real.sqrt Q * s) hs').comp
        A.toContinuousLinearMap) :=
      (Function.Bijective.of_comp_iff _ A.bijective).symm
    _ ↔ Function.Bijective (B.toContinuousLinearMap.comp (E.differential Z s hs)) := by
      rw [hcomp]
      rfl
    _ ↔ _ := Function.Bijective.of_comp_iff' B.bijective _
end PoincareMT.k6
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter TopologicalSpace PoincareMT
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace Poincare.air.alU.ar7
variable {X : Type*} [Qp X] {p : X} {mK : ap7 p} {n : ℕ}
theorem wsn (d : ar7 mK n)
    {x : avh n} (hx : x ∈ d.ajB.source) :
    ∃ (ε : ℝ) (U : Set (avh n)), 0 < ε ∧ ε ≤ 1 / 2 ∧
      IsOpen U ∧ x ∈ U ∧ U ⊆ d.ajB.source ∧
      ∀ y ∈ U, d.metric.og (d.bAS y) (Ioo (-ε) ε) := by
  have hcont : ContinuousAt (fun z : ℝ × avh n =>
      aGL mK (Real.toNNReal (1 + z.1)) (d.ajB z.2)) (0, x) :=
    (gDQ mK).continuousAt.comp
      ((continuous_real_toNNReal.continuousAt.comp (continuousAt_const.add continuousAt_fst)).prodMk
        ((d.ajB.continuousOn.continuousAt (d.ajB.open_source.mem_nhds hx)).comp
          continuousAt_snd))
  have iJ : {z : ℝ × avh n | z.2 ∈ d.ajB.source ∧
      aGL mK (Real.toNNReal (1 + z.1)) (d.ajB z.2) ∈
        d.ajB.target} ∈ 𝓝 (0, x) := by
    have htarget := hcont.preimage_mem_nhds (d.ajB.open_target.mem_nhds
      (show aGL mK (Real.toNNReal (1 + (0 : ℝ))) (d.ajB x) ∈
          d.ajB.target by
        simpa only [add_zero, Real.toNNReal_one, c2g] using d.ajB.map_source hx))
    exact inter_mem (continuous_snd.continuousAt.preimage_mem_nhds
      (d.ajB.open_source.mem_nhds hx)) htarget
  obtain ⟨T, U, hT, h0T, hU, hxU, hsub⟩ := mem_nhds_prod_iff'.mp iJ
  obtain ⟨δ, hδ, bxD⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds h0T)
  let ε := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have aHu : ε ≤ 1 / 2 := min_le_right _ _
  have htime (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : t ∈ T := by
    apply bxD
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hεδ : ε ≤ δ := min_le_left _ _
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨ε, U, hε, aHu, hU, hxU, (fun y hy => (hsub (show (0, y) ∈ T ×ˢ U from ⟨h0T, hy⟩)).1), ?_⟩
  intro y hy
  have htarget (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      aGL mK (Real.toNNReal (1 + t)) (d.ajB y) ∈
        d.ajB.target := (hsub (show (t, y) ∈ T ×ˢ U from ⟨htime t ht, hy⟩)).2
  have hpos (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : 0 ≤ 1 + t := by linarith [ht.1]
  apply (d.metric.erI
    (alk mK (d.ajB y)).coe_nonneg ?_).1
  intro s hs t ht
  simp only [bAS]
  rw [← ENNReal.ofReal_toReal (d.metric.edist_ne_top _ _),
    ← d.distance _ (d.ajB.map_target (htarget s hs))
      _ (d.ajB.map_target (htarget t ht))]
  rw [d.ajB.right_inv (htarget s hs), d.ajB.right_inv (htarget t ht),
    lIb, Real.coe_toNNReal _ (hpos s hs),
    Real.coe_toNNReal _ (hpos t ht), add_sub_add_left_eq_sub, mul_comm]
theorem lId (d : ar7 mK n)
    {x : avh n} (hx : x ∈ d.ajB.source) :
    Qn ℝ ∞ (fun z : ℝ × avh n => d.bAS z.2 z.1) (0, x) := by
  obtain ⟨ε, U, hε, _, hU, hxU, hUsub, ow⟩ := d.wsn hx
  let Γ : (ℝ × avh n) → ℝ → avh n :=
    fun z s => d.bAS z.2 (z.1 * s)
  have iJ : ∀ᶠ z : ℝ × avh n in 𝓝 (0, x),
      |z.1| < ε / 3 ∧ z.2 ∈ U := by
    apply inter_mem
    · have hh : {t : ℝ | |t| < ε / 3} ∈ 𝓝 (0 : ℝ) := by
        simpa only [Metric.ball, Real.dist_eq, sub_zero] using
          Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < ε / 3)
      exact (continuous_fst.continuousAt : ContinuousAt (Prod.fst : ℝ × avh n → ℝ)
        (0, x)).preimage_mem_nhds hh
    · exact continuous_snd.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)
  have hΓ : ∀ᶠ z in 𝓝 (0, x), d.metric.og (Γ z) (Ioo (-1 : ℝ) 2) := by
    filter_upwards [iJ] with z hz
    intro s hs
    apply (ow z.2 hz.2).comp_mul z.1 s
    have habs : |s| < 2 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
    have hprod : |z.1 * s| < ε := by
      rw [abs_mul]
      rcases eq_or_lt_of_le (abs_nonneg z.1) with hz0 | hzpos
      · rw [← hz0, zero_mul]
        exact hε
      · nlinarith [mul_lt_mul_of_pos_left habs hzpos, hz.1]
    exact abs_lt.mp hprod
  have hzero : (fun z => Γ z 0) =ᶠ[𝓝 (0, x)] fun z => z.2 := by
    filter_upwards [iJ] with z hz
    dsimp only [Γ]
    rw [mul_zero, d.io9 (hUsub hz.2)]
  have abx : (fun z => deriv (Γ z) 0) =ᶠ[𝓝 (0, x)]
      fun z => z.1 • d.connection.gradient d.potential z.2 := by
    filter_upwards [iJ] with z hz
    have hd : HasDerivAt (d.bAS z.2) (d.connection.gradient d.potential z.2)
        (z.1 * 0) := by
      simpa only [mul_zero] using d.pjt (hUsub hz.2)
    have hh := hd.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul z.1)
    simpa +instances only [Γ, Function.comp_def, mul_one] using hh.deriv
  have oR : Qn ℝ ∞ (fun y : avh n => d.connection.gradient d.potential y) x :=
    d.connection.fDI (contMDiffAt_iff_contDiffAt.mp (d.smooth x))
  have hpnt : ContMDiffAt 𝓘(ℝ, ℝ × avh n) (𝓡 (n + 1)) ∞ (fun z => Γ z 0) (0, x) :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_snd.congr_of_eventuallyEq hzero)
  have hv : Qn ℝ ∞ (fun z => deriv (fun s =>
      extChartAt (𝓡 (n + 1)) (Γ (0, x) 0) (Γ z s)) 0) (0, x) := by
    have hs : Qn ℝ ∞ (fun z : ℝ × avh n =>
        z.1 • d.connection.gradient d.potential z.2) (0, x) :=
      contDiffAt_fst.smul (oR.comp (0, x) contDiffAt_snd)
    simpa using hs.congr_of_eventuallyEq abx
  have j6 := d.metric.gnS hΓ (convex_Ioo _ _)
    (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2)
    (by norm_num : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2) hpnt hv
  simpa only [Γ, mul_one] using contMDiffAt_iff_contDiffAt.mp j6
theorem wr7 (d : ar7 mK n)
    {x : avh n} (hx : x ∈ d.ajB.source)
    (a : ℝ) (v : avh n) :
    let V : avh n := d.connection.gradient d.potential x
    fderiv ℝ (fun z : ℝ × avh n => d.bAS z.2 z.1) (0, x) (a, v) =
      a • V + v := by
  dsimp only
  let O := fun z : ℝ × avh n => d.bAS z.2 z.1
  let L := fderiv ℝ O (0, x)
  have hO : HasFDerivAt O L (0, x) :=
    ((d.lId hx).differentiableAt (by simp)).hasFDerivAt
  have fO : L (1, 0) = d.connection.gradient d.potential x := by
    have aak : HasDerivAt (fun t : ℝ => (t, x)) (1, 0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 x)
    have hh : HasDerivAt (d.bAS x) (L (1, 0)) 0 := by
      convert! hO.comp_hasDerivAt 0 aak using 1
    exact hh.unique (d.pjt hx)
  have kJ : L (0, v) = v := by
    let J : avh n →L[ℝ] ℝ × avh n :=
      (0 : avh n →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
    have hJ : HasFDerivAt (fun y : avh n => ((0 : ℝ), y)) J x :=
      (hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)
    have hid : HasFDerivAt (fun y : avh n => d.bAS y 0)
        (ContinuousLinearMap.id ℝ _) x := by
      apply (hasFDerivAt_id x).congr_of_eventuallyEq
      filter_upwards [d.ajB.open_source.mem_nhds hx] with y hy
      exact d.io9 hy
    have hh := (hO.comp x hJ).unique hid
    exact congrArg (fun A : avh n →L[ℝ] avh n => A v) hh
  have hsplit : (a, v) = a • ((1 : ℝ), (0 : avh n)) + (0, v) := by
    ext <;> simp
  change L (a, v) = _
  rw [hsplit, map_add, map_smul, fO, kJ]
end Poincare.air.alU.ar7
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter PoincareMT Manifold IsManifold
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace Poincare.air.alU
variable {X : Type*} [Qp X] {p : X} {hc : ap7 p} {n : ℕ}
def ar7.c0Z (d : ar7 hc n) :
    RiemannianMetric (n + 1) d.source :=
  d.metric.atF Subtype.val
    (Poincare.auM (𝓡 (n + 1)) d.source)
@[simp] theorem ar7.fTO
    (d : ar7 hc n) (x : d.source)
    (v w : Qh (𝓡 (n + 1)) x) :
    d.c0Z.inner x v w = d.metric.inner x v w := by
  simp only [c0Z, RiemannianMetric.eod,
    bVA]
variable (hne : Nonempty (aLt p hc))
  (hcover : ∀ z : at4 p hc,
    ∃ (d : ar7 hc n) (x : d.Level), (d.aRo x).1 = z)
theorem pjX :
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    ∃! gP : RiemannianMetric (n + 1) (aLt p hc),
      ∀ (d : ar7 hc n) (x : d.source)
        (v w : TangentSpace (𝓡 (n + 1)) x),
        d.metric.inner x v w = gP.inner (d.bmY x)
          (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.bmY x v)
          (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.bmY x w) := by
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  have hq (d : ar7 hc n) :
      IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ d.bmY :=
    d.lIs hne hcover
  have hcov (a : aLt p hc) :
      ∃ (d : ar7 hc n) (x : d.source), d.bmY x = a := by
    obtain ⟨d, x, hx, hvalue, _⟩ := lIi hc hcover a
    exact ⟨d.dilate (alk hc a.1) a.property, ⟨x, hx⟩, Subtype.ext hvalue⟩
  have eHO := Poincare.Gluing.eoe
    (fun d : ar7 hc n => d.c0Z)
    (fun d => d.bmY) hq hcov
  simp only [ar7.fTO] at eHO
  apply eHO
  intro d e x y hxy a b a' b' ha hb
  let T := d.ajB.trans e.ajB.symm
  have erd : e.ajB.symm (d.ajB x) = y := by
    have h := congrArg Subtype.val hxy
    change d.ajB x = e.ajB y at h
    rw [h, e.ajB.left_inv y.property]
  have hxT : (x : avh n) ∈ T.source := by
    refine ⟨x.property, ?_⟩
    change d.ajB x ∈ e.ajB.target
    have h := congrArg Subtype.val hxy
    change d.ajB x = e.ajB y at h
    rw [h]
    exact e.ajB.map_source y.property
  have hT := d.metric.ipd e.metric T
    (d.metric.gDS e.metric
      d.ajB e.ajB d.distance e.distance)
  let C := e.a74 hne
  have hmax : C ∈ maximalAtlas (𝓡 (n + 1)) ∞ (aLt p hc) :=
    subset_maximalAtlas ⟨e, rfl⟩
  have hxC : d.bmY x ∈ C.source := by
    rw [hxy]
    change e.bmY y ∈ (e.a74 hne).source
    rw [e.pjY]
    exact e.ajB.map_source y.property
  have hCd : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) C (d.bmY x) :=
    ((contMDiffOn_of_mem_maximalAtlas hmax).contMDiffAt (C.open_source.mem_nhds hxC)).mdifferentiableAt
      (by simp)
  have hCe : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) C (e.bmY y) := by
    rwa [hxy] at hCd
  have hDT (v : TangentSpace (𝓡 (n + 1)) x) :
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) C (d.bmY x)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.bmY x v) =
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) T x v := by
    have hh := mfderiv_comp x hCd ((hq d).mdifferentiable (by simp) x)
    have arT := djr d.source T
      ((hT.1.contMDiffAt (T.open_source.mem_nhds hxT)).mdifferentiableAt (by simp))
    exact (congrArg (fun L => L v) hh).symm.trans (congrArg (fun L => L v) arT)
  have hDI (v : TangentSpace (𝓡 (n + 1)) y) :
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) C (e.bmY y)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e.bmY y v) = v := by
    have hh := mfderiv_comp y hCe ((hq e).mdifferentiable (by simp) y)
    have hfun : C ∘ e.bmY = (Subtype.val : e.source → avh n) := by
      funext z
      exact e.ajB.left_inv z.property
    rw [hfun] at hh
    have hv := congrArg (fun L => L v) hh.symm
    simp only [bVA] at hv
    convert! hv using 1
  have hda : mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) T x a = a' := by
    rw [← hDT, ha, hxy]
    exact hDI a'
  have hdb : mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) T x b = b' := by
    rw [← hDT, hb, hxy]
    exact hDI b'
  have hm := hT.2.2 x hxT a b
  change e.metric.inner (e.ajB.symm (d.ajB x)) _ _ = _ at hm
  rw [erd, hda, hdb] at hm
  exact hm.symm
def bXD :
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    RiemannianMetric (n + 1) (aLt p hc) :=
  (pjX hne hcover).exists.choose
theorem jMg :
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    ∀ (d : ar7 hc n) (x : d.source)
      (v w : TangentSpace (𝓡 (n + 1)) x),
      d.metric.inner x v w = (bXD hne hcover).inner (d.bmY x)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.bmY x v)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.bmY x w) :=
  (pjX hne hcover).exists.choose_spec
end Poincare.air.alU
universe u
namespace PoincareMT.bY
open Poincare.air.alU
end PoincareMT.bY
end
end
section
noncomputable section
open Set Filter PoincareMT
open scoped Topology Manifold ContDiff
namespace Poincare.air.alU
private theorem ws0
    {n : ℕ} (hn : 1 ≤ n) {S : Type*} [Qp S]
    [Qc (Qa ℝ (Fin n)) S] (x : S) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : S, y ≠ x ∧ dist x y < ε := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let : PerfectSpace (Qa ℝ (Fin n)) := perfectSpace_of_module ℝ _
  let e := chartAt (Qa ℝ (Fin n)) x
  have hx : x ∈ e.source := mem_chart_source _ x
  have hxe : e x ∈ e.target := e.map_source hx
  have he : ContinuousAt e.symm (e x) := e.continuousAt_symm hxe
  have hball : e.symm ⁻¹' Metric.ball x ε ∈ 𝓝 (e x) := by
    apply he.preimage_mem_nhds
    simpa only [e.left_inv hx] using Metric.ball_mem_nhds x hε
  obtain ⟨u, hu, c0i⟩ := nhdsWithin_neBot.mp
    (inferInstance : NeBot (𝓝[≠] (e x)))
    (inter_mem (e.open_target.mem_nhds hxe) hball)
  have hneq : u ≠ e x := by simpa using c0i
  refine ⟨e.symm u, ?_, ?_⟩
  · intro h
    exact hneq ((e.right_inv hu.1).symm.trans (congrArg e h))
  · simpa only [mem_preimage, Metric.mem_ball, dist_comm] using hu.2
theorem pjF
    {X : Type*} [Qp X] {p : X} (hc : ap7 p)
    (x y : at4 p hc) : dist x y ≤ 2 := by
  let u := (lIr hc).symm x
  let o := b6C hc (0, u)
  have ho (z : at4 p hc) : dist z.1 o = 1 := by
    obtain ⟨v, rfl⟩ := ipe hc z
    exact pjR hc 1 v u
  calc
    dist x y = dist x.1 y.1 := rfl
    _ ≤ dist x.1 o + dist o y.1 := dist_triangle _ _ _
    _ = 2 := by rw [ho x, dist_comm o, ho y]; norm_num
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
open Poincare.air.alU
theorem pjS
    {n k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW) (p : M)
    (hk : 1 ≤ k) :
    letI := g.toMetricSpace
    let hc := g.a4u D hcomplete hsec p
    ∀ (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) (at4 p hc)),
      PathConnectedSpace (at4 p hc) := by
  let := g.toMetricSpace
  let hc := g.a4u D hcomplete hsec p
  dsimp only
  intro charts
  let := charts
  refine ⟨pjT hc (g.fTN hcomplete p), ?_⟩
  have hjoin (x y : at4 p hc) (hxy : dist x y < 2) : Joined x y := by
    obtain ⟨γ, hγ0, hγ1, hγ, _, _, P, _⟩ :=
      g.ws1 D hcomplete hsec p x y hxy
    exact ⟨P⟩
  intro x y
  by_cases hxy : dist x y < 2
  · exact hjoin x y hxy
  have heq : dist x y = 2 := le_antisymm
    (pjF hc x y) (le_of_not_gt hxy)
  obtain ⟨z, hzx, hxz⟩ := ws0 hk x (by norm_num : (0 : ℝ) < 2)
  have hbound := g.pjJ
    D hcomplete hsec p x y z heq
  have hpos : 0 < dist x z := dist_pos.mpr hzx.symm
  have hyz : dist y z < 2 := by nlinarith [dist_nonneg (x := y) (y := z)]
  exact (hjoin x z hxz).trans (hjoin y z hyz).symm
end PoincareMT.RiemannianMetric
universe u
namespace PoincareMT.bY
open Poincare.air.alU
theorem ws2
    {n : ℕ} (hn : 1 ≤ n) {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (hC : ai0.{u}) (F : bY (n + 1) M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ (n + 1)) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M)
    (hzero : ∀ C : ℝ, 0 < C → ∃ L : ℝ, ∀ x : M,
      L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C) :
    letI := (F.metric t₀).toMetricSpace
    let hsec : (F.connection t₀).ahW := fun x v w =>
      (F.connection t₀).aLF
        x (yZ t₀ ht₀ x) v w
    let hc := (F.metric t₀).a4u
      (F.connection t₀) (hcomplete t₀ ht₀) hsec p
    PathConnectedSpace (at4 p hc) := by
  let := (F.metric t₀).toMetricSpace
  let hsec : (F.connection t₀).ahW := fun x v w =>
    (F.connection t₀).aLF
      x (yZ t₀ ht₀ x) v w
  let hc := (F.metric t₀).a4u
    (F.connection t₀) (hcomplete t₀ ht₀) hsec p
  let hcover := F.jMj hC hcomplete yZ
    hK hbound hκ ark t₀ ht₀ p hzero
  exact (F.metric t₀).pjS
    (F.connection t₀) (hcomplete t₀ ht₀) hsec p hn (aZX hc n hcover)
end PoincareMT.bY
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory TopologicalSpace PoincareMT
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace Poincare.air.alU
variable {X : Type*} [Qp X] {p : X} {hc : ap7 p} {n : ℕ}
theorem wsF
    (hcover : ∀ x : at4 p hc,
      ∃ (d : ar7 hc n) (z : d.Level),
        (d.aRo z).1 = x) :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    ∀ x : at4 p hc,
      ∃ (U : Set (at4 p hc)), IsOpen U ∧ x ∈ U ∧
        ∃ (h : RiemannianMetric (n + 1) (avh n))
          (F : at4 p hc → avh n),
          ContMDiffOn (𝓡 n) (𝓡 (n + 1)) ∞ F U ∧
          (∀ y ∈ U, ∀ v w,
            (btO hcover).inner y v w = h.inner (F y)
              (mfderiv (𝓡 n) (𝓡 (n + 1)) F y v)
              (mfderiv (𝓡 n) (𝓡 (n + 1)) F y w)) ∧
          ∀ y ∈ U, ∀ z ∈ U, edist y z = h.edist (F y) (F z) := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  intro x
  obtain ⟨d, z₀, rfl⟩ := hcover x
  let q : d.Level → at4 p hc := fun z => (d.aRo z).1
  have hq := d.gDR hc n hcover
  let e := (hq z₀).localInverse
  let incl := aai d.potential d.source (1 / 2)
  have hi : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ incl :=
    aTb d.smooth d.source d.regular n (1 / 2)
  have he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source := e.contMDiffOn
  have hright (y : at4 p hc) (hy : y ∈ e.source) : q (e y) = y :=
    (hq z₀).localInverse_right_inv hy
  refine ⟨e.source, e.open_source, (hq z₀).localInverse_mem_source,
    d.metric, incl ∘ e, hi.comp_contMDiffOn he, ?_, ?_⟩
  · intro y hy v w
    have cy6 := e.mdifferentiableAt (by simp) hy
    have hcomp : (mfderiv (𝓡 n) (𝓡 n) q (e y)).comp
        (mfderiv (𝓡 n) (𝓡 n) e y) = ContinuousLinearMap.id ℝ _ := by
      rw [← mfderiv_comp y (hq.mdifferentiable (by simp) (e y)) cy6]
      have acP : q ∘ e =ᶠ[𝓝 y] id :=
        Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hy) hright
      rw [acP.mfderiv_eq, mfderiv_id]
    have hm := lIh hcover d (e y)
      (mfderiv (𝓡 n) (𝓡 n) e y v) (mfderiv (𝓡 n) (𝓡 n) e y w)
    have hv : mfderiv (𝓡 n) (𝓡 n) q (e y) (mfderiv (𝓡 n) (𝓡 n) e y v) = v :=
      congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => A v) hcomp
    have hw : mfderiv (𝓡 n) (𝓡 n) q (e y) (mfderiv (𝓡 n) (𝓡 n) e y w) = w :=
      congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => A w) hcomp
    change d.eSQ.inner (e y) _ _ = (btO hcover).inner (q (e y))
      (mfderiv (𝓡 n) (𝓡 n) q (e y) (mfderiv (𝓡 n) (𝓡 n) e y v))
      (mfderiv (𝓡 n) (𝓡 n) q (e y) (mfderiv (𝓡 n) (𝓡 n) e y w)) at hm
    rw [hv, hw, hright y hy] at hm
    rw [← hm, mfderiv_comp y (hi.mdifferentiable (by simp) (e y)) cy6]
    rfl
  · intro y hy z hz
    have heq : dist y z = (d.metric.edist (incl (e y)) (incl (e z))).toReal := by
      calc
        dist y z = dist (q (e y)) (q (e z)) := by rw [hright y hy, hright z hz]
        _ = _ := by
          change dist (q (e y)).1 (q (e z)).1 = _
          rw [d.lIl, d.lIl]
          exact d.distance _ (e y).1.property _ (e z).1.property
    rw [edist_dist, heq, ENNReal.ofReal_toReal (d.metric.edist_ne_top _ _)]
    rfl
private theorem wsG
    {A B : Type*} [Qb A] [Qb B] {a b : ℕ}
    [Qc (Qa ℝ (Fin a)) A] [Qc (Qa ℝ (Fin b)) B]
    [Qd (𝓡 a) ∞ A] [Qd (𝓡 b) ∞ B]
    (g : RiemannianMetric a A) (h : RiemannianMetric b B)
    {U : Set A} (hU : IsOpen U) {F : A → B}
    (hF : Qj (𝓡 a) (𝓡 b) ∞ F U)
    (hm : ∀ x ∈ U, ∀ v w, g.inner x v w = h.inner (F x)
      (mfderiv (𝓡 a) (𝓡 b) F x v) (mfderiv (𝓡 a) (𝓡 b) F x w))
    {γ : ℝ → A} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 a) 1 γ)
    {s t : ℝ} (hγU : MapsTo γ (Icc s t) U) :
    h.pathELength (F ∘ γ) s t = g.pathELength γ s t := by
  rw [h.aUb, g.aUb]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro u hu
  dsimp only
  have hFx := (hF.contMDiffAt (hU.mem_nhds (hγU hu))).mdifferentiableAt (by simp)
  rw [mfderiv_comp u hFx (hγ.mdifferentiable one_ne_zero u)]
  change ENNReal.ofReal (Real.sqrt (h.inner (F (γ u)) _ _)) =
    ENNReal.ofReal (Real.sqrt (g.inner (γ u) _ _))
  rw [hm _ (hγU hu)]
  rfl
theorem wsH
    (hcover : ∀ x : at4 p hc,
      ∃ (d : ar7 hc n) (z : d.Level),
        (d.aRo z).1 = x) :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    ∀ γ : ℝ → at4 p hc,
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ →
      edist (γ 0) (γ 1) ≤ (btO hcover).pathELength γ 0 1 := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  intro γ hγ
  let g := btO hcover
  choose U hU hx h F hF hm hd using wsF hcover
  let c := fun x => (fun t : unitInterval => γ t) ⁻¹' U x
  have bHx : ∀ x, IsOpen (c x) := fun x =>
    (hU x).preimage (hγ.continuous.comp continuous_subtype_val)
  have dDR : univ ⊆ ⋃ x, c x := by
    intro t _
    exact mem_iUnion.mpr ⟨γ t, hx (γ t)⟩
  obtain ⟨t, ht0, dMq, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval bHx dDR
  have hstep (k : ℕ) : edist (γ (t k)) (γ (t (k + 1))) ≤
      g.pathELength γ (t k) (t (k + 1)) := by
    obtain ⟨x, htx⟩ := hsub k
    have htime : (t k : ℝ) ≤ t (k + 1) := dMq (Nat.le_succ k)
    have hγU : MapsTo γ (Icc (t k : ℝ) (t (k + 1))) (U x) := by
      intro s hs
      have cry : s ∈ unitInterval :=
        ⟨(t k).property.1.trans hs.1, hs.2.trans (t (k + 1)).property.2⟩
      exact htx (show (⟨s, cry⟩ : unitInterval) ∈ Icc (t k) (t (k + 1)) from hs)
    rw [hd x _ (hγU ⟨le_rfl, htime⟩) _ (hγU ⟨htime, le_rfl⟩)]
    have hmap : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 1
        (F x ∘ γ) (Icc (t k : ℝ) (t (k + 1))) :=
      ((hF x).of_le (by simp)).comp hγ.contMDiffOn hγU
    let : Bundle.RiemannianBundle
        (TangentSpace (𝓡 (n + 1)) : avh n → Type _) :=
      ⟨(h x).toRiemannianMetric⟩
    exact (Manifold.riemannianEDist_le_pathELength (I := 𝓡 (n + 1))
      (γ := F x ∘ γ) hmap rfl rfl htime).trans_eq
      (wsG g (h x) (hU x) (hF x) (hm x) hγ hγU)
  have hind (k : ℕ) : edist (γ 0) (γ (t k)) ≤ g.pathELength γ 0 (t k) := by
    induction k with
    | zero =>
        rw [ht0]
        change edist (γ 0) (γ 0) ≤ _
        rw [edist_self]
        exact bot_le
    | succ k ih =>
        calc
          edist (γ 0) (γ (t (k + 1))) ≤
              edist (γ 0) (γ (t k)) + edist (γ (t k)) (γ (t (k + 1))) :=
            edist_triangle _ _ _
          _ ≤ g.pathELength γ 0 (t k) + g.pathELength γ (t k) (t (k + 1)) :=
            add_le_add ih (hstep k)
          _ = g.pathELength γ 0 (t (k + 1)) := by
            let : Bundle.RiemannianBundle
                (TangentSpace (𝓡 n) : at4 p hc → Type _) :=
              ⟨g.toRiemannianMetric⟩
            exact Manifold.pathELength_add (I := 𝓡 n) (γ := γ)
              (t k).property.1 (dMq (Nat.le_succ k))
  have hfinal := hind N
  rw [hN N le_rfl] at hfinal
  exact hfinal
theorem wsz
    (hcover : ∀ x : at4 p hc,
      ∃ (d : ar7 hc n) (z : d.Level),
        (d.aRo z).1 = x) :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    ∀ x y : at4 p hc,
      edist x y ≤ (btO hcover).edist x y := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  intro x y
  let : Bundle.RiemannianBundle
      (TangentSpace (𝓡 n) : at4 p hc → Type _) :=
    ⟨(btO hcover).toRiemannianMetric⟩
  apply le_of_forall_gt
  intro r hr
  obtain ⟨γ, h0, h1, hγ, hlen, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt (I := 𝓡 n) hr zero_lt_one
  have hle := wsH hcover γ hγ
  rw [h0, h1] at hle
  exact hle.trans_lt hlen
end Poincare.air.alU
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter Poincare.Gluing Poincare.air.alU Manifold IsManifold
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {ι : Type*}
  (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
  [∀ i, Nonempty (Piece U i)] (O : avO (fun i => Piece U i))
  (g : ι → RiemannianMetric n (Qa ℝ (Fin n)))
  {B : Type*} [Qp B] (f : Quotient O.setoid → B)
  (hdist : ∀ i (x y : Piece U i), dist (f (O.include i x)) (f (O.include i y)) =
    ((g i).edist x y).toReal)
include hdist
private theorem lIT (i : ι)
    {x y : Qa ℝ (Fin n)}
    (hx : x ∈ (a9K U hU O i).target)
    (hy : y ∈ (a9K U hU O i).target) :
    dist (f ((a9K U hU O i).symm x)) (f ((a9K U hU O i).symm y)) =
      ((g i).edist x y).toReal := by
  have hxU : x ∈ U i := dju U hU O i ▸ hx
  have hyU : y ∈ U i := dju U hU O i ▸ hy
  rw [d2p U hU O i hxU, d2p U hU O i hyU]
  exact hdist i ⟨x, hxU⟩ ⟨y, hyU⟩
theorem eaG :
    letI := atE U hU O
    IsManifold (𝓡 n) ∞ (Quotient O.setoid) := by
  let := atE U hU O
  apply isManifold_of_contDiffOn (𝓡 n) ∞ (Quotient O.setoid)
  intro C C' hC hC'
  obtain ⟨i, rfl⟩ := hC
  obtain ⟨j, rfl⟩ := hC'
  let ci := a9K U hU O i
  let cj := a9K U hU O j
  have a49 : ∀ x ∈ (ci.symm.trans cj).source, ∀ y ∈ (ci.symm.trans cj).source,
      (g j).edist ((ci.symm.trans cj) x) ((ci.symm.trans cj) y) = (g i).edist x y := by
    intro x hx y hy
    change x ∈ ci.target ∧ ci.symm x ∈ cj.source at hx
    change y ∈ ci.target ∧ ci.symm y ∈ cj.source at hy
    apply (ENNReal.toReal_eq_toReal_iff' ((g j).edist_ne_top _ _) ((g i).edist_ne_top _ _)).mp
    change ((g j).edist (cj (ci.symm x)) (cj (ci.symm y))).toReal = _
    rw [← lIT U hU O g f hdist j
      (cj.map_source hx.2) (cj.map_source hy.2)]
    rw [cj.left_inv hx.2, cj.left_inv hy.2]
    exact lIT U hU O g f hdist i hx.1 hy.1
  simpa only [mfld_simps] using
    (g i).ipg (g j) (ci.symm.trans cj).open_source a49
end PoincareMT.RiemannianMetric
namespace Poincare.air.alU
open PoincareMT
variable {X : Type*} [Qp X] {p : X} (hc : ap7 p) {n : ℕ}
  (hne : Nonempty (aLt p hc))
  (hcover : ∀ z : at4 p hc,
    ∃ (d : ar7 hc n) (x : d.Level), (d.aRo x).1 = z)
theorem jMB
    {ι : Type*} (U : ι → Set (EuclideanSpace ℝ (Fin (n + 1))))
    (hU : ∀ i, IsOpen (U i)) [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i))
    (g : ι → RiemannianMetric (n + 1) (EuclideanSpace ℝ (Fin (n + 1))))
    (f : Quotient O.setoid → aLt p hc)
    (hf : Topology.IsOpenEmbedding f)
    (hdist : ∀ i (x y : Piece U i), dist (f (O.include i x)) (f (O.include i y)) =
      ((g i).edist x y).toReal) :
    letI := atE U hU O
    letI := a6R hc n hne hcover
    IsManifold (𝓡 (n + 1)) ∞ (Quotient O.setoid) ∧
      IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ f := by
  let := atE U hU O
  let := a6R hc n hne hcover
  let hQ := RiemannianMetric.eaG U hU O g f hdist
  let := hQ
  let := baU hc n hne hcover
  refine ⟨hQ, ?_⟩
  intro q
  let : Nonempty (Quotient O.setoid) := ⟨q⟩
  let F := hf.toOpenPartialHomeomorph
  obtain ⟨i, x, rfl⟩ : ∃ (i : ι) (x : Piece U i), O.include i x = q := by
    induction q using Quotient.inductionOn with
    | h a => exact ⟨a.1, a.2, rfl⟩
  let ci := a9K U hU O i
  have gD1 : O.include i x ∈ ci.source := by
    rw [g56]
    exact ⟨x, mem_univ _, rfl⟩
  obtain ⟨d, hxd⟩ := iph hc n hne hcover (f (O.include i x))
  let cd := d.a74 hne
  let A := ci.symm.trans F
  let T := A.trans cd
  have hA : ∀ a ∈ A.source, ∀ b ∈ A.source,
      dist (A a) (A b) = ((g i).edist a b).toReal := by
    intro a ha b hb
    exact RiemannianMetric.lIT U hU O g f hdist i ha.1 hb.1
  have hT := (g i).ipd d.metric T
    ((g i).gDS d.metric A cd.symm hA
      (fun a ha b hb => d.jMo hne ha hb))
  have jMC : ci ∈ maximalAtlas (𝓡 (n + 1)) ∞ (Quotient O.setoid) :=
    subset_maximalAtlas ⟨i, rfl⟩
  have jMD : cd ∈ maximalAtlas (𝓡 (n + 1)) ∞ (aLt p hc) :=
    subset_maximalAtlas ⟨d, rfl⟩
  let Ci : PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1))
      (Quotient O.setoid) (EuclideanSpace ℝ (Fin (n + 1))) ∞ := {
    toPartialEquiv := ci.toPartialEquiv
    open_source := ci.open_source
    open_target := ci.open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas jMC
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas jMC }
  let Ct : PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1))
      (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))) ∞ := {
    toPartialEquiv := T.toPartialEquiv
    open_source := T.open_source
    open_target := T.open_target
    contMDiffOn_toFun := hT.1
    contMDiffOn_invFun := hT.2.1 }
  let Cd : PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1))
      (aLt p hc) (EuclideanSpace ℝ (Fin (n + 1))) ∞ := {
    toPartialEquiv := cd.toPartialEquiv
    open_source := cd.open_source
    open_target := cd.open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas jMD
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas jMD }
  have hxT : ci (O.include i x) ∈ T.source := by
    refine ⟨⟨ci.map_source gD1, ?_⟩, ?_⟩
    · exact mem_univ _
    · change f (ci.symm (ci (O.include i x))) ∈ cd.source
      rw [ci.left_inv gD1]
      exact hxd
  refine ⟨(Ci.trans Ct).trans Cd.symm, ⟨⟨gD1, hxT⟩, ?_⟩, ?_⟩
  · exact cd.map_source hxT.2
  intro y hy
  have wwn : y ∈ ci.source := hy.1.1
  have hyd : f (ci.symm (ci y)) ∈ cd.source := hy.1.2.2
  change f y = cd.symm (cd (f (ci.symm (ci y))))
  rw [cd.left_inv hyd, ci.left_inv wwn]
end Poincare.air.alU
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.apL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
  {S : akq 3 M} (G : apL S) {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
open Poincare.Analysis.Calculus
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem j3Q
    (z : L.f9.carrier) (K : Set E) (hK : Qi K)
    (hKt : K ⊆ (extChartAt (𝓡 3) z).target) :
    ∀ᶠ k in atTop, ∀ x ∈ K, (extChartAt (𝓡 3) z).symm x ∈ L.exhaustion k := by
  let W := al3.window
    (C := fun _ => afq.a4G (M := M))
    (J := fun _ => Iio (1 : ℝ)) (T := 1)
    (fun _ => G.aED.shrink) L
    (a := -1) (b := 1 / 2) (by norm_num) (by norm_num) 0
    (by intro k t ht; exact ht.2.trans (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨j, hj⟩ := W.aoZ
    (hK.image_of_continuousOn ((contMDiffOn_extChartAt_symm (n := ∞) z).continuousOn.mono hKt))
  have hmono := monotone_nat_of_le_succ L.aM9
  filter_upwards [eventually_ge_atTop j] with k hk x hx
  exact hmono hk (hj (mem_image_of_mem _ hx))
theorem qix
    (z : L.f9.carrier) :
    a2s (extChartAt (𝓡 3) z).target
      (fun k => G.bDD L k ∘ (extChartAt (𝓡 3) z).symm) := by
  intro K hK hKt
  filter_upwards [G.j3Q L z K hK hKt] with k hk
  let U := (extChartAt (𝓡 3) z).target ∩ (extChartAt (𝓡 3) z).symm ⁻¹' L.exhaustion k
  have hU : IsOpen U := (contMDiffOn_extChartAt_symm (n := ∞) z).continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target z) (L.ae9 k)
  refine ⟨U, hU, fun x hx => ⟨hKt hx, hk x hx⟩, fun x hx => ?_⟩
  exact (contMDiffAt_iff_contDiffAt.mp
    (((G.iF0 L k).contMDiffAt
      ((L.ae9 k).mem_nhds hx.2)).comp x
        ((contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
          ((isOpen_extChartAt_target z).mem_nhds hx.1)))).contDiffWithinAt
theorem qiu
    (z : L.f9.carrier) (k : ℕ) (x : E)
    (hx : x ∈ (extChartAt (𝓡 3) z).target)
    (hxk : (extChartAt (𝓡 3) z).symm x ∈ L.exhaustion k) :
    deriv (fun t => G.ccv L z k (t, x)) 0 =
      fderiv ℝ (G.ccv L z k) (0, x) (1, 0) := by
  have he := ((L.aRj k).contMDiffOn.contMDiffAt
    ((L.ae9 k).mem_nhds hxk)).comp x
      ((contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
        ((isOpen_extChartAt_target z).mem_nhds hx))
  have hh := G.aED.shrink.smooth.cbK
    isOpen_Iio he (by norm_num : (0 : ℝ) ∈ Iio 1)
  exact ((hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))).deriv
theorem zfD
    (hD : S.connection.adt) (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (hcomplete : mC (L.m4.metric 0)) (z : L.f9.carrier) :
    ax4 (extChartAt (𝓡 3) z).target
      (fun k => G.bDD L k ∘ (extChartAt (𝓡 3) z).symm) := by
  let f := fun k => G.bDD L k ∘ (extChartAt (𝓡 3) z).symm
  let P := fun k x => G.ccv L z k (0, x)
  obtain ⟨hPs, b0y⟩ := G.j3P L z
  obtain ⟨hAs, hAb⟩ := zfQ
    (isOpen_extChartAt_target z) hPs ((L.m4.metric 0).apf z)
    (fun x hx => (L.m4.metric 0).aDh z hx) b0y
  obtain ⟨hBs, hBb⟩ := G.zfI L hD p alQ z
  apply zfy
    (A := fun k x => f2i (P k x, fderiv ℝ (P k) x))
    (B := G.j3V L z)
    (G.qix L z) hAs hBs hAb hBb
  · intro K hK hKt
    obtain ⟨B, _, hB⟩ := G.qiG
      L hD p alQ hcomplete z K hK hKt
    exact ⟨B, hB.mono fun k hk x hx => (hk x hx).1⟩
  · intro K hK hKt
    obtain ⟨B, _, hB⟩ := G.qiG
      L hD p alQ hcomplete z K hK hKt
    exact ⟨B, hB.mono fun k hk x hx => (hk x hx).2⟩
  · intro K hK hKt
    filter_upwards [G.j3Q L z K hK hKt] with k hk x hx
    have cGG : IsOpen ((extChartAt (𝓡 3) z).target ∩
        (extChartAt (𝓡 3) z).symm ⁻¹' L.exhaustion k) :=
      (contMDiffOn_extChartAt_symm (n := ∞) z).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target z) (L.ae9 k)
    filter_upwards [cGG.mem_nhds ⟨hKt hx, hk x hx⟩] with y hy
    ext v w
    simp only [add_apply]
    rw [zfP]
    have heq := G.qit L z k y hy.1 hy.2 v w
    dsimp only at heq
    rw [G.qiu L z k y hy.1 hy.2] at heq
    simpa only [j3V, add_apply,
      smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using heq
end PoincareMT.apL
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
namespace PoincareMT.je
def xzp
    {g0 : k5} {G : anL g0}
    {atlas : a4w} {v gamma : ℝ} {z : cZ}
    (N : a6W atlas G v gamma z
      (Icc (-v * (G.connection v).aF z) 0))
    (atN : 1 + gamma ≤ v * (G.connection v).aF z) :
    a6W atlas G v gamma z (Ioc (-(1 + gamma)) 0) := by
  have hsub : Ioc (-(1 + gamma)) 0 ⊆
      Icc (-v * (G.connection v).aF z) 0 := by
    intro u hu
    exact ⟨by linarith only [atN, hu.1], hu.2⟩
  exact {
    agF := N.agF
    epsilon_pos := N.epsilon_pos
    aiJ := N.aiJ
    ahx := N.ahx
    patch := N.patch
    eTu := fun u hu => N.eTu u (hsub hu)
    close := by
      obtain ⟨hsmooth, B, hB, qO⟩ := N.close
      exact ⟨fun u hu => hsmooth u (hsub hu), B, hB,
        fun u hu => qO u (hsub hu)⟩ }
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
universe u
namespace PoincareMT.je
open rH M45
variable {F : kW.{u}} {C : l5.{u}}
  {g : RiemannianMetric 3 C.carrier} (N : d9 g)
  {origin scale : ℝ} {I : Set ℝ}
  (e : rJ F C origin scale I N.carrier)
theorem xAD
    (cQ : N.epsilon ≤ 1 / 2) (s : ℝ) (hs : s ∈ I) (hs0 : s ≤ 0)
    (lZ : acF N.epsilon s (azP e N.cO s))
    (gamma : ℝ → (F.slice (origin + s / scale)).carrier)
    (kN : Qj 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc 0 1))
    (himage : MapsTo gamma (Icc (0 : ℝ) 1) (e.forward s hs '' N.carrier)) :
    edist (N.dD (e.inverse s hs (gamma 0))).2
        (N.dD (e.inverse s hs (gamma 1))).2 ≤
      ENNReal.ofReal (2 * Real.sqrt scale) *
        (F.metric (origin + s / scale)).pathELength gamma 0 1 := by
  let physical := F.metric (origin + s / scale)
  let : Bundle.RiemannianBundle
      (Qh (𝓡 3) : (F.slice (origin + s / scale)).carrier → Type _) :=
    ⟨physical.toRiemannianMetric⟩
  have hnorm (x : (F.slice (origin + s / scale)).carrier)
      (v : Qh (𝓡 3) x) : ‖v‖ = physical.cV x v := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  have hbound (x : (F.slice (origin + s / scale)).carrier)
      (hx : x ∈ e.forward s hs '' N.carrier) :
      ‖mvfderiv (𝓡 3) (fun y => (N.dD (e.inverse s hs y)).2) x‖ₑ ≤
        ENNReal.ofReal (2 * Real.sqrt scale) := by
    apply ContinuousLinearMap.opENorm_le_bound
    intro v
    have h := ENNReal.ofReal_le_ofReal
      (xAh N e cQ s hs hs0 lZ hx v)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.sqrt scale)] at h
    simpa only [← ofReal_norm, hnorm, Real.norm_eq_abs] using h
  exact Poincare.eKT
    (M := (F.slice (origin + s / scale)).carrier) (E := Qa ℝ (Fin 3)) (F := ℝ)
    (I := 𝓡 3) (f := fun y => (N.dD (e.inverse s hs y)).2)
    (s := e.forward s hs '' N.carrier) (K := Real.toNNReal (2 * Real.sqrt scale))
    (fun x hx => (pJn N e s hs hx).of_le (by simp))
    (fun x hx => by exact hbound x hx) kN himage
theorem xAE
    (cQ : N.epsilon ≤ 1 / 2) (s : ℝ) (hs : s ∈ I) (hs0 : s ≤ 0)
    (lZ : acF N.epsilon s (azP e N.cO s))
    {a R ell : ℝ} (ha : a < N.epsilon⁻¹) (hRa : R < a)
    (aed : (2 * Real.sqrt scale) * ell ≤ a - R)
    (gamma : ℝ → (F.slice (origin + s / scale)).carrier)
    (kN : Qj 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc 0 1))
    {x : C.carrier} (hx : x ∈ N.region (-R) R)
    (hstart : gamma 0 = e.forward s hs x)
    (uj : (F.metric (origin + s / scale)).pathELength gamma 0 1 < ENNReal.ofReal ell) :
    MapsTo gamma (Icc (0 : ℝ) 1) (e.forward s hs '' N.region (-a) a) := by
  let chart := aWD e N.rO s hs
  let U := e.forward s hs '' N.region (-a) a
  let K0 := N.cO '' (univ ×ˢ Icc (-a) a)
  let K := e.forward s hs '' K0
  let height := fun y => (N.dD (e.inverse s hs y)).2
  let physical := F.metric (origin + s / scale)
  have lYI : -N.epsilon⁻¹ < -a := neg_lt_neg ha
  have pJo : K0 ⊆ N.carrier := N.jO9 lYI ha
  have hKN : K ⊆ e.forward s hs '' N.carrier := image_mono pJo
  have hU : IsOpen U := chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (N.cuS (-a) a)
    (fun _ hy => hy.1)
  have hK : IsClosed K := ((N.gFn lYI ha).image_of_continuousOn
    ((e.aa6 s hs).continuousOn.mono pJo)).isClosed
  have hUK : U ⊆ K := by
    apply image_mono
    intro y hy
    exact ⟨N.dD y, ⟨mem_univ _, hy.2.1.le, hy.2.2.le⟩,
      (PoincareMT.d9.brh.aif N) hy.1⟩
  have hclosure : closure U ⊆ K := closure_minimal hUK hK
  have fhH (y : (F.slice (origin + s / scale)).carrier) (hy : y ∈ K) :
      |height y| ≤ a := by
    obtain ⟨z, ⟨w, hw, rfl⟩, rfl⟩ := hy
    have hwN : w.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨lYI.trans_le hw.2.1, hw.2.2.trans_lt ha⟩
    change |(N.dD (e.inverse s hs (e.forward s hs (N.cO w)))).2| ≤ a
    rw [e.tA s hs (N.a4z hwN),
      N.cnq hwN]
    exact abs_le.mpr hw.2
  have bqV (y : (F.slice (origin + s / scale)).carrier) (hy : y ∈ K) (hout : y ∉ U) :
      |height y| = a := by
    apply le_antisymm (fhH y hy)
    by_contra h
    have hlt : |height y| < a := lt_of_not_ge h
    have hyN := chart.map_target (hKN hy)
    exact hout ⟨e.inverse s hs y, ⟨hyN, abs_lt.mp hlt⟩,
      e.z7 s hs (hKN hy)⟩
  have xAF : gamma 0 ∈ U := by
    rw [hstart]
    exact mem_image_of_mem _ ⟨hx.1, by linarith only [hx.2.1, hRa], hx.2.2.trans hRa⟩
  have fW4 : |height (gamma 0)| < R := by
    rw [hstart]
    change |(N.dD (e.inverse s hs (e.forward s hs x))).2| < R
    rw [e.tA s hs hx.1]
    exact abs_lt.mpr hx.2
  intro t ht
  by_contra hout
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.2
  obtain ⟨r, hr, afW, _, aeP⟩ :=
    (kN.mono hsub).continuousOn.fll ht.1 hU xAF hout
  have ecs : r ≤ 1 := hr.2.trans ht.2
  have ebX : gamma r ∈ K := hclosure (frontier_subset_closure afW)
  have lYJ : gamma r ∉ U := by simpa only [hU.interior_eq] using afW.2
  have xAG := bqV (gamma r) ebX lYJ
  have hprefix : MapsTo gamma (Icc (0 : ℝ) r) (e.forward s hs '' N.carrier) :=
    fun z hz => hKN (hclosure (aeP hz))
  let clock : ℝ → ℝ := fun z => r * z
  let path := gamma ∘ clock
  have lB : Qo ℝ 1 clock := contDiff_const.mul contDiff_id
  have cuX : MapsTo clock (Icc (0 : ℝ) 1) (Icc 0 r) := by
    intro z hz
    exact ⟨mul_nonneg hr.1.le hz.1,
      (mul_le_mul_of_nonneg_left hz.2 hr.1.le).trans_eq (mul_one r)⟩
  have pJp : Icc (0 : ℝ) r ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ecs
  have abf : Qj 𝓘(ℝ, ℝ) (𝓡 3) 1 path (Icc 0 1) :=
    (kN.mono pJp).comp lB.contMDiff.contMDiffOn cuX
  have himage : MapsTo path (Icc (0 : ℝ) 1) (e.forward s hs '' N.carrier) :=
    fun z hz => hprefix (cuX hz)
  have u7 : physical.pathELength path 0 1 = physical.pathELength gamma 0 r := by
    let : Bundle.RiemannianBundle
        (Qh (𝓡 3) : (F.slice (origin + s / scale)).carrier → Type _) :=
      ⟨physical.toRiemannianMetric⟩
    have hd : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡 3) gamma (Icc (clock 0) (clock 1)) := by
      simpa only [clock, mul_zero, mul_one] using
        (kN.mono pJp).mdifferentiableOn one_ne_zero
    have heq := Manifold.pathELength_comp_of_monotoneOn (I := 𝓡 3) (M := (F.slice (origin + s / scale)).carrier) zero_le_one
      (show MonotoneOn clock (Icc (0 : ℝ) 1) from
        fun _ _ _ _ hab => mul_le_mul_of_nonneg_left hab hr.1.le)
      (lB.differentiable one_ne_zero).differentiableOn hd
    convert! heq using 1
    simp only [clock, mul_zero, mul_one]
    rfl
  have ebY : physical.pathELength path 0 1 ≤ physical.pathELength gamma 0 1 :=
    u7.le.trans (M36.dpO _ _ le_rfl ecs)
  have mJ := xAD N e cQ s hs hs0 lZ path abf himage
  change edist (height (path 0)) (height (path 1)) ≤ _ at mJ
  simp only [path, Function.comp_apply, clock, mul_zero, mul_one, edist_dist, Real.dist_eq] at mJ
  have adp : |height (gamma r)| ≤
      |height (gamma 0) - height (gamma r)| + |height (gamma 0)| := by
    calc
      _ = |(height (gamma r) - height (gamma 0)) + height (gamma 0)| := by congr 1; ring
      _ ≤ |height (gamma r) - height (gamma 0)| + |height (gamma 0)| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm (height (gamma r)) (height (gamma 0))]
  have bWB : a - R < |height (gamma 0) - height (gamma r)| := by
    rw [xAG] at adp
    linarith only [adp, fW4]
  have xg : 0 < 2 * Real.sqrt scale := mul_pos (by norm_num) (Real.sqrt_pos.mpr e.iO)
  have hstrict : ENNReal.ofReal (2 * Real.sqrt scale) * physical.pathELength path 0 1 <
      ENNReal.ofReal |height (gamma 0) - height (gamma r)| := by
    calc
      _ ≤ ENNReal.ofReal (2 * Real.sqrt scale) * physical.pathELength gamma 0 1 :=
        mul_le_mul_right ebY _
      _ < ENNReal.ofReal (2 * Real.sqrt scale) * ENNReal.ofReal ell :=
        ENNReal.mul_lt_mul_right (ne_of_gt (ENNReal.ofReal_pos.mpr xg))
          ENNReal.ofReal_ne_top uj
      _ = ENNReal.ofReal ((2 * Real.sqrt scale) * ell) := (ENNReal.ofReal_mul xg.le).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by linarith only [bWB, hRa])).mpr
        (aed.trans_lt bWB)
  exact not_lt_of_ge mJ hstrict
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je
theorem xlV
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {jTL C : ℝ} (hC : 0 < C)
    (cover : ∀ s ∈ Ico 0 S.apM.agW.flow.base.lifetime,
      ∀ x : cZ,
        ((S.apM.agW.flow.metric s).edist 0 x).toReal *
          Real.sqrt ((S.apM.agW.flow.connection s).aF x) ≤
            (57 / 10 : ℝ) * S.setup.epsilon⁻¹ →
        ∃ N : nJ (S.apM.agW.flow.metric s),
          N.epsilon = jTL ∧ N.aan ≤ C ∧
          N.connection = S.apM.agW.flow.connection s ∧ x ∈ N.core) :
    ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
        ∀ _old : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          (∀ t ∈ abg O ∩ aOG p,
            F.parameters.delta t ≤ cutoff) →
        ∀ T : ℝ, T ∈ Ico (wO p.i) O.H →
          apl F (Ico 0 T) nO →
        ∀ (N : bfY F T F.parameters.epsilon),
          nO⁻¹ ^ 2 ≤ (F.connection T).aF N.b9.center →
        ∀ (U : TopologicalSpace.Opens (F.slice T).carrier),
          (U : Set (F.slice T).carrier) = N.b9.carrier →
        ∀ E : rJ F (F.slice T) T 1
            (Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) U,
          (∀ hs x, x ∈ U → HEq (E.forward 0 hs x) x) →
          (∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
            (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0),
            ∀ x ∈ U,
              HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x)
                (N.cylinder.forward s hs x)) →
          let a := -(N.b9.scale⁻¹ ^ 2)⁻¹
          let ha : a ∈ Icc a 0 :=
            ⟨le_rfl, neg_nonpos.mpr (inv_pos.mpr N.cylinder.iO).le⟩
          let t := T + a / 1
          ∀ (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
          ∀ (i : Fin (F.event t hT).w6) (contact : U),
            E.forward a ha contact.val ∈ ((F.event t hT).caps i).carrier →
            ∃ H : nJ (F.metric T),
              H.epsilon = jTL ∧ H.aan ≤ C ∧
              H.connection = F.connection T ∧ N.b9.center ∈ H.core := by
  obtain ⟨azj, aIQ, ht1, bA2, ht2, radii⟩ :=
    xwb P S p hp
  have lX : azj < 1 := bA2.trans ht2
  have aWv : 0 < azj := by linarith only [ht1]
  let K : Set (ℝ × cZ) := {z | z.1 ∈ Icc 0 azj ∧
    ((S.apM.agW.flow.metric z.1).edist 0 z.2).toReal *
      Real.sqrt ((S.apM.agW.flow.connection z.1).aF z.2) ≤
        (57 / 10 : ℝ) * S.setup.epsilon⁻¹}
  obtain ⟨R, hR, hcompact, hsub⟩ := xuH S.apM
    aWv lX (mul_nonneg (show (0 : ℝ) ≤ 57 / 10 by norm_num)
      (inv_pos.mpr S.setup.epsilon_pos).le)
  have hcover : ∀ z ∈ K,
      ∃ H : nJ (S.apM.agW.flow.metric z.1),
        H.epsilon = jTL ∧ H.aan ≤ C ∧
        H.connection = S.apM.agW.flow.connection z.1 ∧ z.2 ∈ H.core := by
    intro z hz
    apply cover z.1 _ z.2 hz.2
    rw [S.apM.agW.aNY]
    exact ⟨hz.1.1, hz.1.2.trans_lt lX⟩
  obtain ⟨A0, _hA0, _hRA0, tolerances⟩ :=
    xvh S.apM aWv.le
      lX hC hR hcompact hsub hcover
  obtain ⟨A, cTo, xwE, hA, cSW, _hetaHalf, included⟩ := radii A0
  obtain ⟨gHK, ivZ, transfer⟩ := tolerances A xwE.le
  have agt : 0 < A := by linarith [S.n5.s9.radius_pos]
  let D := S.apM.agW.bf0.bDf
  let aNg := S.n5.s9.radius + 5
  have hD : 0 < D := S.apM.agW.bf0.cJv
  have aZD : 0 < aNg := by
    dsimp only [aNg]
    linarith [S.n5.s9.radius_pos]
  have xg : 0 < Real.sqrt D * aNg := mul_pos (Real.sqrt_pos.mpr hD) aZD
  have oQ : S.setup.epsilon ≤ (Real.sqrt D * aNg)⁻¹ :=
    S.aiz.fXb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have dTL : S.setup.epsilon * Real.sqrt D * aNg ≤ 1 := by
    have h := (le_div_iff₀ xg).mp
      (show S.setup.epsilon ≤ 1 / (Real.sqrt D * aNg) by simpa only [one_div] using oQ)
    simpa only [mul_assoc] using h
  have cQ : S.setup.epsilon ≤ 1 / 200 :=
    S.setup.a3g.trans (min_le_left _ _)
  obtain ⟨fm4, fKd, _hetaNear, locus⟩ :=
    xwF P S.apM
      S.setup.epsilon_pos cQ S.aiz.beta_pos S.aiz.c2q
      lX agt dTL S.aiz.jTy
  let eta := min cTo (min gHK fm4)
  have jh : 0 < eta := lt_min cSW (lt_min ivZ fKd)
  have lXH : eta ≤ cTo := min_le_left _ _
  have xwG : eta ≤ gHK := (min_le_right _ _).trans (min_le_left _ _)
  have iv0 : eta ≤ fm4 := (min_le_right _ _).trans (min_le_right _ _)
  intro nO aqL akr
  obtain ⟨cutoff, aix, hlast, produce⟩ := included eta jh lXH nO aqL akr
  refine ⟨cutoff, aix, hlast, ?_⟩
  intro F O hH old admissible amQ scales overlap T hT past N tW U hU E agZ hagree
  dsimp only
  intro cnz hn i contact kS
  obtain ⟨hd, hdt, closed, initial, comparison, based, capture, terminal⟩ :=
    produce F O hH old admissible amQ scales overlap T hT past N tW U hU E
      agZ hagree cnz i contact kS
  have z5 : F.n5 = S.n5 := by
    rw [old.alW, hp.ayk, S.brb]
  have oq : HEq (O.aUS old.alW).anT
      S.apM.agW.flow := by
    apply (wI.b2q O old.alW).trans
    rw [hp.ayk]
    exact S.b6Y
  have hepsilon : F.parameters.epsilon = S.setup.epsilon := by
    rw [old.aaX, hp.ayk]
  let N0 : bfY F T S.setup.epsilon := {
    b9 := N.b9
    aaX := N.aaX.trans hepsilon
    a9U := N.a9U
    cylinder := N.cylinder
    dpx := N.dpx
    aj0 := by simpa only [hepsilon] using N.aj0 }
  obtain ⟨z, hz, hzy, eU1, _hcap⟩ := locus F z5
    (O.aUS old.alW).anT oq T N0 U hU E
      agZ hagree cnz i contact kS hd hdt.le closed initial eta jh iv0
        comparison based capture terminal
  let a := -(N.b9.scale⁻¹ ^ 2)⁻¹
  let t := T + a / 1
  let h := F.parameters.h t
  let d := (T - t) / h ^ 2
  have hh : 0 < h := F.parameters.h_pos t
    (F.ao7 (F.aiI cnz))
  have htop : d ∈ Icc 0 d := ⟨hd.le, le_rfl⟩
  obtain ⟨H, hHe, hHC, hHD, bk8⟩ := transfer F z5
    (O.aUS old.alW).anT oq t cnz hn i
      (Icc 0 d) _ closed initial eta jh xwG comparison hh d htop z
        ⟨⟨hd.le, hdt.le⟩, eU1.le⟩
  have lB : t + d / (h⁻¹ ^ 2) = T := by
    rw [dTP]
    dsimp only [d]
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hh).ne']
    ring
  have hcenter : N.b9.center ∈ (U : Set (F.slice T).carrier) := by
    rw [hU]
    exact N.b9.abQ N.b9.aay
  have hpoint : (⟨t + d / (h⁻¹ ^ 2), aXu closed initial comparison d htop z⟩ :
      Σ s, (F.slice s).carrier) = ⟨T, N.b9.center⟩ := by
    apply Sigma.ext lB
    change HEq (closed.forward d htop (initial.chart z)) N.b9.center
    rw [hzy]
    exact terminal htop N.b9.center hcenter
  exact (congrArg (fun w : Σ s, (F.slice s).carrier =>
    ∃ H : nJ (F.metric w.1), H.epsilon = jTL ∧ H.aan ≤ C ∧
      H.connection = F.connection w.1 ∧ w.2 ∈ H.core) hpoint).mp
        ⟨H, hHe, hHC, hHD, bk8⟩
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
theorem pHa {g0 : k5}
    (standard : agj g0) {s : ℝ}
    (hs : s ∈ Ico 0 standard.flow.base.lifetime) :
    mC (standard.flow.metric s) := by
  have fUD : s < 1 := by simpa only [standard.aNY] using hs.2
  obtain ⟨K, _hK, acM⟩ := lXc standard hs.1 fUD
  apply RiemannianMetric.lRE
    g0.metric (standard.flow.metric s) g0.complete
    (Real.exp_pos (K * |(0 : ℝ) - s|))
  intro x w
  have h := acM s ⟨hs.1, le_rfl⟩ 0 ⟨le_rfl, hs.1⟩ x w
  have z5 : standard.flow.metric 0 = g0.metric := standard.flow.base.aPW
  rwa [z5] at h
theorem xlU (S : afB.{u})
    {s : ℝ} (hs : s ∈ Ico 0 S.apM.agW.flow.base.lifetime)
    {x : cZ}
    (azo : ((S.apM.agW.flow.metric s).edist 0 x).toReal *
      Real.sqrt ((S.apM.agW.flow.connection s).aF x) ≤
        (57 / 10 : ℝ) * S.setup.epsilon⁻¹) :
    ∃ H : nJ (S.apM.agW.flow.metric s),
      H.epsilon = S.setup.epsilon ∧ H.aan ≤ S.setup.C ∧
      H.connection = S.apM.agW.flow.connection s ∧ x ∈ H.core := by
  have fUD : s < 1 := by
    simpa only [S.apM.agW.aNY] using hs.2
  obtain ⟨N, hNe, hNC, hND, hx⟩ :=
    xuB S fUD ⟨hs.1, le_rfl⟩ azo
  have he := S.setup.epsilon_pos
  have cQ : S.setup.epsilon ≤ 1 / 200 :=
    S.setup.a3g.trans (min_le_left _ _)
  have aam := S.aiz.c2q
  have kN : N.epsilon ≤ 1 / 1200 := by
    rw [hNe]
    have h := mul_le_mul aam.le cQ he.le
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith only [h]
  have aHs : 6 * N.epsilon ≤ S.setup.epsilon := by
    rw [hNe]
    have h := mul_le_mul_of_nonneg_right aam.le he.le
    nlinarith only [h]
  obtain ⟨H, hHe, hHC, _hcarrier, hHD, lP⟩ :=
    pG7 N
      (pHa S.apM.agW hs)
      kN he cQ aHs
  refine ⟨H, hHe, ?_, hHD.trans hND, lP hx⟩
  rw [hHC, S.aiz.ivI]
  exact hNC.trans (le_max_right _ _)
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}}
private local instance (G : ab9 V (acV ⊤)) :
    Qb G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance (G : ab9 V (acV ⊤)) :
    Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance (G : ab9 V (acV ⊤)) :
    Qd (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
private local instance (G : ab9 V (acV ⊤)) :
    Qe G.limit.carrier.carrier := G.limit.carrier.measurableSpace
private local instance (G : ab9 V (acV ⊤)) :
    Qg G.limit.carrier.carrier := G.limit.carrier.borelSpace
private local instance (G : ab9 V (acV ⊤)) :
    T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
theorem xQT
    (P : alX.{u}) (S : afB.{u})
    (G : ab9 V (acV ⊤))
    (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    {kappa C : ℝ} (aaS : 0 < kappa)
    (hnc : cCy G.limit kappa) (hC : C ≤ S.setup.C) :
    letI : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
    let K : oz 3 G.limit.rS.carrier :=
      (exB P.m04 G.limit kappa aaS hnc).certificate.solution
    ∀ _N : d93 K 0 G.limit.base S.setup.epsilon C,
      ∀ᶠ k in atTop,
        ∃ ht : (V.base (G.subsequence k)).1 ∈ (V.flow (G.subsequence k)).interval,
          ajR (F (G.subsequence k))
            (V.base (G.subsequence k)).1
            ((R (G.subsequence k)).forward _ ht (V.base (G.subsequence k)).2)
            S.setup.epsilon S.setup.C := by
  let : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
  dsimp only
  intro N
  obtain ⟨H, hHe, hHC, hHD, hbase⟩ := nD.psk
    G.limit (exB P.m04 G.limit kappa aaS hnc) N
  filter_upwards [xQQ G P F R H hHD hbase] with k hk
  obtain ⟨xRa, hNe, hNC, _hND, _hNcore, _hNclosed, _hNcarrier, _hNboundary,
    _hNmodel, hcenter⟩ := hk
  let f := bll G F R k
  obtain ⟨l2r, hRe, hRC, hRD, chT, _hRcarrier⟩ := pHs
    ((F (G.subsequence k)).metric
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
    ((F (G.subsequence k)).connection
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
    (V.aez (G.subsequence k)) xRa
  have c2S : ajR (F (G.subsequence k))
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k))
      (f G.limit.base) S.setup.epsilon S.setup.C :=
    ajR.cap l2r (hRe.trans (hNe.trans hHe))
      ((hRC.trans hNC).trans_le (hHC.trans hC)) hRD (chT.symm ▸ hcenter)
  have hzero : 0 ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  have ht : (V.base (G.subsequence k)).1 ∈ (V.flow (G.subsequence k)).interval := by
    simpa only [zero_div, add_zero] using dU0 G k
  have l2w : (G.embedding k).aaF 0 hzero G.limit.base =
      V.base (G.subsequence k) := by
    simpa only [abI.aaF, zero_div, add_zero] using
      G.ay7 k hzero
  have hpoint := gIG (G.embedding k)
    (G.exhaustion.ak0 k) (R (G.subsequence k)) 0 hzero
    (dU0 G k) G.limit.base
    (V.base (G.subsequence k)) ht l2w
  have a85 := congrArg
    (fun p : (t : ℝ) × ((F (G.subsequence k)).slice t).carrier =>
      ajR (F (G.subsequence k)) p.1 p.2 S.setup.epsilon S.setup.C) hpoint
  exact ⟨ht, a85.mp c2S⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem pN8
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    {T d K : ℝ} (hd : 0 < d) (hc : -T + d / 4 ≤ 0)
    (F : bY 3 M (Icc (-(T + d / 2)) 0))
    (kq : ∀ s ∈ Icc (-(T + d / 2)) 0, ∀ x : M,
      |(F.connection s).iQ x| ≤ K) :
    ∃ A : bY 3 M (Icc (-(3 * d / 4)) 0),
      (∀ s, A.metric s = F.metric (s + (-T + d / 4))) ∧
      (∀ s (x : M), (A.connection s).iQ x =
        (F.connection (s + (-T + d / 4))).iQ x) ∧
      (∀ s ∈ Icc (-(3 * d / 4)) 0, ∀ x : M,
        |(A.connection s).iQ x| ≤ K) ∧
      A.metric 0 = F.metric (-T + d / 4) ∧
      -d / 4 ∈ Ioo (-((3 * d / 4) / 2)) 0 ∧
      -d / 4 + (-T + d / 4) = -T := by
  have hmap : (fun s : ℝ => s + (-T + d / 4)) '' Icc (-(3 * d / 4)) 0 ⊆
      Icc (-(T + d / 2)) 0 := by
    rintro _ ⟨s, hs, rfl⟩
    constructor <;> linarith [hs.1, hs.2]
  have hne : (Icc (-(3 * d / 4)) (0 : ℝ)).Nontrivial := by
    refine ⟨-(3 * d / 4), ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩, ?_⟩
    linarith
  let A := F.translate (-T + d / 4) hmap ordConnected_Icc hne
  refine ⟨A, fun _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro s hs x
    exact kq _ (hmap ⟨s, hs, rfl⟩) x
  · change F.metric (0 + (-T + d / 4)) = F.metric (-T + d / 4)
    rw [zero_add]
  · constructor <;> linarith
  · ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
  (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
  (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k)))
  (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
local notation "V" => aDa F W history zG ajo
  ajD al4 alf
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history zG ajo ajD al4 alf)
  (acV H))
private local instance afg1 : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afg2 : Qc
    (Qa ℝ (Fin 3)) G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afg3 : Qd (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
theorem xNU
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : ℕ → afC S.constants) (O : ∀ k, adG (F k))
    (hH : 0 < H) (hfinite : H ≠ ⊤)
    (awR : ∀ k, (F k).n5 = S.setup.n5)
    (aPY : ∀ k, (F k).aj5 = S.constants)
    (bli : ∀ k, (F k).parameters.epsilon = S.setup.epsilon ∧
      (F k).parameters.C = S.setup.C)
    (hBase : ∀ k, zG k ∈ Ico (wO (p k).i) (O k).H)
    (awX : ∀ k, ai7 (F k))
    (nO : ℕ → ℝ) (aCi : ∀ k, (nO k)⁻¹ ^ 2 ≤ (V).scale k)
    (auz : ∀ k, apl (F k) (Ico 0 (zG k)) (nO k))
    (aGp : ∀ k, ∀ t ∈ abg (O k) ∩
        Ico (wO ((p k).i - 1)) (O k).H,
      (F k).parameters.delta t ≤ B.delta S.setup.n5 S.constants)
    {B0 : ℝ} (yP : ∀ x : G.limit.carrier.carrier,
      (G.limit.flow.connection 0).iQ x ≤ B0)
    (U : Set G.limit.carrier.carrier) (hU : IsOpen U)
    (eVt : IsCompact (closure U)) (hUne : U.Nonempty) :
    ∃ d L : ℝ, 0 < d ∧ d ≤ 1 / 4 ∧ 1 ≤ L ∧
      let c := -H.toReal + d / 4
      ∃ hc : c ∈ acV H, c < 0 ∧
      ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
        ∃ hI : Icc c 0 ⊆ Icc (-G.exhaustion.time k) 0,
          U ⊆ G.exhaustion.space k ∧
          ∃ (b : ℝ) (hb : b ∈ Icc (c - 2 * d) c),
            ∃ E : rJ (F (G.subsequence k)) G.limit.rS
                (zG (G.subsequence k)) ((V).scale (G.subsequence k))
                (Icc b 0) (U),
              (∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0),
                ∀ x ∈ U,
                  E.forward s hs' x = (history (G.subsequence k)).history.forward
                    (zG (G.subsequence k) + s / (V).scale (G.subsequence k))
                    (bei G k s (hI hs))
                    ((G.embedding k).forward s (hI hs) x)) ∧
              (∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0),
                ∀ x ∈ U, ∀ v w : TangentSpace (𝓡 3) x,
                  E.abL s hs' x v w =
                    (G.embedding k).abL s (hI hs) x v w) ∧
              (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U,
                ((F (G.subsequence k)).connection
                  (zG (G.subsequence k) + s / (V).scale (G.subsequence k))).aF
                    (E.forward s hs x) ≤ 4 * L * (V).scale (G.subsequence k) ∧
                |((F (G.subsequence k)).connection
                  (zG (G.subsequence k) +
                    s / (V).scale (G.subsequence k))).iQ
                    (E.forward s hs x)| ≤ (13 * max (4 * L) 1) * (V).scale (G.subsequence k) ∧
                ((F (G.subsequence k)).connection
                  (zG (G.subsequence k) +
                    s / (V).scale (G.subsequence k))).agn
                    (E.forward s hs x) ≤ eta * (V).scale (G.subsequence k)) ∧
              (b < -H.toReal - d / 2 ∨ b ∈ Icc (c - d) c ∧
                ∃ aAm : zG (G.subsequence k) + b / (V).scale (G.subsequence k) ∈
                    (F (G.subsequence k)).lG,
                  ∀ [Nonempty ((F (G.subsequence k)).slice
                      (zG (G.subsequence k) + b / (V).scale (G.subsequence k))).carrier],
                    ∃ i : Fin ((F (G.subsequence k)).event
                      (zG (G.subsequence k) +
                        b / (V).scale (G.subsequence k)) aAm).w6,
                      Set.Nonempty (E.forward b ⟨le_rfl, hb.2.trans (by
                        exact hc.1)⟩ ''
                          U ∩
                        (((F (G.subsequence k)).event
                          (zG (G.subsequence k) + b / (V).scale (G.subsequence k))
                            aAm).caps i).carrier)) := by
  have hT : 0 < H.toReal := ENNReal.toReal_pos hH.ne' hfinite
  have oQ := S.setup.epsilon_pos
  have jVl : S.setup.epsilon ≤ S.aiz.bwf := by
    linarith [S.aiz.fmR]
  have cQ : 2 * S.setup.epsilon < 1 / 2 :=
    lt_of_le_of_lt
      (S.aiz.fmR.trans S.aiz.fXa)
      (by norm_num)
  obtain ⟨K, hK, hbound⟩ := xOz F W history zG
    ajo ajD al4 alf G P S hH hfinite oQ cQ
    (jVl.trans S.aiz.fXa) jVl S.setup.C_pos bli
    (fun k t ht => awX k t ((W k).afN ht)) nO aCi auz
    yP eVt
  let L : ℝ := 3 * (9 * K + 1)
  have hL : 1 ≤ L := by dsimp only [L]; linarith
  have alq : 0 < L := zero_lt_one.trans_le hL
  let A := aTJ S B
  have hA : 0 < A := dqy S B
  let d := min (H.toReal / 2) (min (1 / 4) (1 / (128 * A * L)))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdT : d ≤ H.toReal / 2 := min_le_left _ _
  have aZL : d ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have b5b : d ≤ 1 / (128 * A * L) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tO : 64 * aTJ S B * L * (2 * d) ≤ 1 := by
    have hprod : 0 < 128 * A * L := by positivity
    have h := (le_div_iff₀ hprod).mp b5b
    change 64 * A * L * (2 * d) ≤ 1
    nlinarith only [h]
  let c := -H.toReal + d / 4
  have hc : c ∈ acV H := by
    rw [chS hfinite]
    dsimp only [c]
    constructor <;> linarith
  have hc0 : c ≤ 0 := hc.1
  have hCJ : Icc c 0 ⊆ acV H := by
    intro s hs
    rw [chS hfinite] at hc ⊢
    exact ⟨hc.1.trans_le hs.1, hs.2⟩
  have adr : -(H.toReal + 1) ≤ c - 2 * d := by
    dsimp only [c]
    linarith
  have a9Y : c < 0 := by dsimp only [c]; linarith only [hT, hdT]
  refine ⟨d, L, hd, aZL, hL, hc, a9Y, ?_⟩
  intro eta jh
  have hsource := pNt G P
    isCompact_Icc hCJ eVt
    (fun s hs x hx => lt_of_le_of_lt (hbound s (hCJ hs) x hx).2
      (by linarith : 9 * K < 9 * K + 1))
  have ecO := (V).bts.comp G.ahP.tendsto_atTop
  filter_upwards [hsource,
    ecO.eventually (eventually_ge_atTop (64 * ((H.toReal + 1) + 1))),
    ecO.eventually (eventually_ge_atTop B.bo6),
    ecO.eventually (eventually_ge_atTop (bP8 (4 * L) eta))]
    with k hk jg abo gIE
  have oD : U ⊆ G.exhaustion.space k := subset_closure.trans hk.2.1
  let original := (G.embedding k).restrict hk.1 oD
  obtain ⟨e0, hmap, d7⟩ :=
    (history (G.subsequence k)).ecm G.limit.rS
      (zG (G.subsequence k)) ((V).scale (G.subsequence k)) (Icc c 0)
      U ordConnected_Icc hU
      (fun s hs => bei G k s (hk.1 hs)) original
  have hQ := e0.iO
  have hscalar (s : ℝ) (hs : s ∈ Icc c 0) (x : G.limit.carrier.carrier)
      (hx : x ∈ U) :
      ((F (G.subsequence k)).connection
        (zG (G.subsequence k) + s / (V).scale (G.subsequence k))).aF
          (e0.forward s hs x) ≤ L * (V).scale (G.subsequence k) := by
    have hnorm : ((F (G.subsequence k)).connection
        (zG (G.subsequence k) + s / (V).scale (G.subsequence k))).iQ
          (e0.forward s hs x) < (9 * K + 1) * (V).scale (G.subsequence k) := by
      rw [hmap s hs x hx, (history (G.subsequence k)).dqx]
      exact (div_lt_iff₀ hQ).mp (hk.2.2 s hs (hk.1 hs) x (subset_closure hx))
    have hR := ((F (G.subsequence k)).connection
      (zG (G.subsequence k) +
        s / (V).scale (G.subsequence k))).b82
        (e0.forward s hs x)
    norm_num only [Nat.cast_ofNat] at hR
    dsimp only [L]
    nlinarith only [hR, hnorm]
  have aya : apl (F (G.subsequence k))
      (abg (O (G.subsequence k)) ∩ Iio (zG (G.subsequence k)))
      (nO (G.subsequence k)) := by
    intro t ht
    exact auz (G.subsequence k) t ⟨ht.1.1, ht.2⟩
  have pOb := lY9 S B (p (G.subsequence k))
    (O (G.subsequence k)) (awR (G.subsequence k)) (aPY (G.subsequence k))
    (bli (G.subsequence k)).2 (hBase (G.subsequence k))
    (by linarith : 0 ≤ H.toReal + 1) jg abo (aCi (G.subsequence k))
    (awX (G.subsequence k)) aya (aGp (G.subsequence k)) P.towI
    (Q := (V).scale (G.subsequence k)) (shift := 0) (c := c) (d := d) (L := L) (eta := eta)
    (C := G.limit.rS) (U := U)
  rw [zero_div, add_zero, zero_add] at pOb
  obtain ⟨b, hb, E, aMu, hnew, hstop⟩ := pOb e0 le_rfl hc0 hd adr hL tO
    hU hUne
    (hscalar c ⟨le_rfl, hc0⟩) jh gIE
  refine ⟨hk.1, oD, b, hb, E, ?_, ?_, ?_, ?_⟩
  · intro s hs hs' x hx
    exact (aMu s hs hs' x).trans (hmap s hs x hx)
  · intro s hs hs' x hx v w
    have heq : E.forward s hs' =ᶠ[𝓝 x] e0.forward s hs := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact aMu s hs hs' y
    unfold rJ.abL
    rw [heq.self_of_nhds, heq.mfderiv_eq]
    exact d7 s hs x hx v w
  · intro s hs x hx
    have hR : ((F (G.subsequence k)).connection
        (zG (G.subsequence k) + s / (V).scale (G.subsequence k))).aF
          (E.forward s hs x) ≤ 4 * L * (V).scale (G.subsequence k) := by
      by_cases hsc : s ≤ c
      · exact (hnew s ⟨hs.1, hsc⟩ x hx).1
      · have hcs : c ≤ s := (lt_of_not_ge hsc).le
        rw [aMu s ⟨hcs, hs.2⟩ hs x]
        apply (hscalar s _ x hx).trans
        nlinarith only [hQ, hL]
    exact ⟨hR, gHW P.towI
      (awX (G.subsequence k) _ (E.afN (mem_image_of_mem _ hs)))
      (by linarith : 0 ≤ 4 * L) jh gIE (mem_univ _) hR⟩
  · rcases hstop with atN | hcap
    · exact Or.inl (by dsimp only [c] at atN; linarith)
    · exact Or.inr hcap
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xKR
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {A alpha B : ℝ} (hA : 1 ≤ A) (aal : 0 < alpha) (hB : 1 ≤ B) :
    ∃ V : ℝ, 0 < V ∧ ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          wO p.i < O.H → O.H ≤ wO (p.i + 1) →
          apF p F O → ayj F → ai7 F →
          aIo F (abg O) →
          aJk p F O nO cutoff →
          (∀ t ∈ abg O ∩ aOG p,
            F.parameters.delta t ≤ cutoff) →
        ∀ (C : l5.{u}) (origin scale : ℝ) (I : Set ℝ)
          (U : TopologicalSpace.Opens C.carrier), Qi (U : Set C.carrier) →
        ∀ (e : rJ F C origin scale I U) (s : ℝ) (hs : s ∈ I),
        ∀ d : ℝ, 0 < d → d ≤ (p.r (Fin.last p.i)) ^ 2 / (32 * A) →
          origin + s / scale + d ∈
            Icc (wO p.i - 1 / 128) (wO p.i) →
        ∀ (g : RiemannianMetric 3 U) (D : aO g),
          (∀ y : U, ∀ v w : Qh (𝓡 3) y,
            g.inner y v w = (F.metric (origin + s / scale)).inner (e.forward s hs y.val)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w)) →
          (∀ y : U, D.aF y =
            (F.connection (origin + s / scale)).aF (e.forward s hs y.val)) →
        ∀ q : U,
          (∀ y ∈ g.ball q (Real.sqrt (alpha * d) / (4 * A)),
            D.aF y ≤ 4 * B / d) →
          (¬ auT F (origin + s / scale) (e.forward s hs q.val) ∨
            ∃ hT : origin + s / scale ∈ F.lG,
              ∀ [Nonempty (F.slice (origin + s / scale)).carrier],
                ∃ i : Fin (F.event (origin + s / scale) hT).w6,
                  (connectedComponent (e.forward s hs q.val) ∩
                    ((F.event (origin + s / scale) hT).caps i).carrier).Nonempty) →
          ENNReal.ofReal (V * Real.sqrt d ^ 3) ≤
            m7 g (g.ball q ((Real.sqrt (alpha * d) / (4 * A)) / 2)) := by
  obtain ⟨k, hk, volume⟩ := pMB P S p hp
  obtain ⟨l1z, sigma, lambda, l1A, _hBsearchOne, oO, aaY,
      _hlambdaSmall, l1B⟩ := l02 S p
  obtain ⟨M, hM, _hMone, _hMB, l1C⟩ :=
    l1D hA aal hB aaY
  let V := k * lambda ^ 3 / (64 * Real.sqrt M ^ 3)
  have hV : 0 < V := by dsimp only [V]; positivity
  let rho := p.r (Fin.last p.i)
  have jD : 0 < rho := p.r_pos _
  have agt : 0 < A := zero_lt_one.trans_le hA
  refine ⟨V, hV, ?_⟩
  intro nO aqL akr
  obtain ⟨cutoff, aix, bT6, search⟩ := volume nO aqL akr
  refine ⟨cutoff, aix, bT6, ?_⟩
  intro F O aFL dFh old admissible amQ policy scales overlap
    C origin scale I U hcompact e s hs d hd aRM aMu g D d7 yA q hscalar ahL
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  let H := M / d
  let r := lambda / Real.sqrt H
  let R := Real.sqrt (alpha * d) / (4 * A)
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨hH, oW, hr, hrR, dBE, ixU⟩ :=
    l1C d rho hd jD aRM
  obtain ⟨a1V, _hr, hroot, ecG, dEY, byH,
      aed, hrd, af3, _hrho, fX8⟩ := l1B rho jD le_rfl H hH oW
  have ixV : d ≤ rho ^ 2 / 32 := by
    have h := (le_div_iff₀ (by positivity : 0 < 32 * A)).mp aRM
    nlinarith only [h, hA, hd]
  have ko : Icc (origin + s / scale - sigma / H) (origin + s / scale) ⊆
      abg O ∩ Ici (wO (p.i - 1)) := by
    simpa only [add_sub_cancel_right] using
      xKT p aFL aMu hd.le ixV fX8
  have l1E : 0 < wO p.i := by unfold wO; positivity
  let short := O.ecp (wO p.i) l1E aFL.le
  have tO : short.H ≤ O.H := aFL.le
  have l1F : Icc (origin + s / scale - sigma / H) (origin + s / scale) ⊆
      abg short ∩ Ici (wO (p.i - 1)) := by
    intro t ht
    exact ⟨⟨(ko ht).1.1, by
      change t < wO p.i
      linarith only [ht.2, aMu.2, hd]⟩, (ko ht).2⟩
  have ae8 : apl F (abg short) nO :=
    (old.jSP aqL akr).restrict (fun t ht =>
      ⟨adG.fXE tO ht, ht⟩)
  have aar := jU1 U e s hs g D d7 yA q hR hscalar
  have ixW : ∀ y ∈ (F.metric (origin + s / scale)).ball (e.forward s hs q.val) r,
      (F.connection (origin + s / scale)).aF y ≤ 2 * H := by
    intro y hy
    exact (aar y (hy.trans_le (ENNReal.ofReal_le_ofReal hrR))).trans dBE
  have hv := search H l1z (sigma / H) r hH l1A a1V hr oW
    hroot ecG dEY byH aed hrd af3 F short
    (tO.trans dFh) (old.cnD tO) admissible amQ
    (policy.cnD tO) (scales.cnD tO) ae8
    (fun t ht => overlap t ⟨adG.fXE tO ht.1, ht.2⟩)
    (origin + s / scale) (by linarith only [aMu.2, hd]) l1F
    (e.forward s hs q.val) ixW ahL
  have fnG := jU2 U e s hs g d7 q hr hv
  have dTz : k * (r / 2) ^ 3 / 8 = V * Real.sqrt d ^ 3 := by
    dsimp only [r, H]
    rw [ixU]
    dsimp only [V]
    ring
  rw [dTz] at fnG
  exact fnG.trans (measure_mono (fun y hy =>
    hy.trans_le (ENNReal.ofReal_le_ofReal hrR)))
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xKW
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p) :
    ∃ A V : ℝ, 1 ≤ A ∧ 0 < V ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          wO p.i < O.H → O.H ≤ wO (p.i + 1) →
          apF p F O → ayj F → ai7 F →
          aIo F (abg O) →
          aJk p F O nO cutoff →
          (∀ t ∈ abg O ∩ aOG p,
            F.parameters.delta t ≤ cutoff) →
        ∀ b T : ℝ, b < T → T - b ≤ (p.r (Fin.last p.i)) ^ 2 / (32 * A) →
          T = wO p.i → Icc b T ⊆ abg O →
        ∀ U : TopologicalSpace.Opens (F.slice T).carrier,
          Qi (U : Set (F.slice T).carrier) →
          IsConnected (U : Set (F.slice T).carrier) →
        ∀ (e : rJ F (F.slice T) T 1 (Icc (b - T) 0) U)
          (G : bY 3 U (Icc b T)),
          (∀ s (hs : s ∈ Icc (b - T) 0) (y : U) (v w : Qh (𝓡 3) y),
            (F.metric (T + s / 1)).inner (e.forward s hs y.val)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w) =
                (G.metric (T + s / 1)).inner y v w) →
          (∀ s (hs : s ∈ Icc (b - T) 0) (y : U),
            (G.connection (T + s / 1)).aF y =
              (F.connection (T + s / 1)).aF (e.forward s hs y.val)) →
          (∀ t ∈ Icc b T, ∀ y : U, ∀ v w : Qh (𝓡 3) y,
            0 ≤ (G.connection t).jW y v w v w) →
          ∀ hs : b - T ∈ Icc (b - T) 0,
            (∀ q : U,
              ¬ auT F (T + (b - T) / 1) (e.forward (b - T) hs q.val) ∨
                ∃ hT : T + (b - T) / 1 ∈ F.lG,
                  ∀ [Nonempty (F.slice (T + (b - T) / 1)).carrier],
                    ∃ i : Fin (F.event (T + (b - T) / 1) hT).w6,
                      (connectedComponent (e.forward (b - T) hs q.val) ∩
                        ((F.event (T + (b - T) / 1) hT).caps i).carrier).Nonempty) →
          ∀ x : U, ∃ tau : ℝ, 3 * (T - b) / 4 ≤ tau ∧ tau < T - b ∧
            ∃ E : Set U, IsOpen E ∧
              (∀ y ∈ E, aat G T x y tau ≤ 2) ∧
              ENNReal.ofReal (V * Real.sqrt (T - b) ^ 3) ≤
                m7 (G.metric (T - tau)) E := by
  obtain ⟨A, alpha, B, hA, aal, _halphaHalf, hB, joint⟩ :=
    pM6 P S p hp
  obtain ⟨ixN, ixO, birth⟩ :=
    xKV P S p hp hA aal hB
  let V := Real.exp (-6 * B) * ixN
  refine ⟨A, V, hA, mul_pos (Real.exp_pos _) ixO, ?_⟩
  intro nO aqL akr
  obtain ⟨cutoff, aix, bT6, ixP⟩ := birth nO aqL akr
  refine ⟨cutoff, aix, bT6, ?_⟩
  intro F O aFL dFh old admissible amQ policy scales overlap
    b T hbT aRM hT auN U hcompact hconnected e G metric scalar hsec bME ahL x
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  obtain ⟨v, q, hv, dqO, dqP, access, aoM, ixQ⟩ :=
    joint F O old b T hbT aRM hT.le auN U hcompact hconnected e G metric scalar hsec x
  have hd : 0 < T - b := sub_pos.mpr hbT
  have alA : 0 < v := (mul_pos aal hd).trans_le hv.1
  have agt : 0 < A := zero_lt_one.trans_le hA
  let R := Real.sqrt (alpha * (T - b)) / (4 * A)
  have hR : 0 < R := by dsimp only [R]; positivity
  have lB : T + (b - T) / 1 = b := by simp
  have d7 (y : U) (v w : Qh (𝓡 3) y) :
      (G.metric b).inner y v w =
        (F.metric (T + (b - T) / 1)).inner (e.forward (b - T) bME y.val)
          (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward (b - T) bME z.val) y v)
          (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward (b - T) bME z.val) y w) :=
    ((metric (b - T) bME y v w).trans
      (congrArg (fun t => (G.metric t).inner y v w) lB)).symm
  have hscalar (y : U) : (G.connection b).aF y =
      (F.connection (T + (b - T) / 1)).aF
        (e.forward (b - T) bME y.val) :=
    (congrArg (fun t => (G.connection t).aF y) lB).symm.trans
      (scalar (b - T) bME y)
  have aMu : T + (b - T) / 1 + (T - b) = wO p.i := by
    simpa only [lB, add_sub_cancel] using hT
  have ixR := ixP F O aFL dFh old admissible amQ policy scales overlap
    (F.slice T) T 1 (Icc (b - T) 0) U hcompact e (b - T) bME
    (T - b) hd aRM aMu (G.metric b) (G.connection b) d7 hscalar q
    (fun y hy => dqO y (subset_closure hy)) (ahL q)
  have hJ : Icc b (b + v) ⊆ Icc b T := by
    apply Icc_subset_Icc le_rfl
    linarith only [hv.2, hbT]
  have hmid := l1y G q hd (zero_le_one.trans hB) hR
    alA.le hv.2 hJ (fun t ht => hsec t (hJ ht)) dqP ixR
  let E := (G.metric (b + v / 2)).ball q (R / 2)
  have hE : IsOpen E := isOpen_Iio.preimage
    ((M36.cnk (G.metric (b + v / 2))).comp
      (continuous_const.prodMk continuous_id))
  refine ⟨T - b - v / 2, aoM, ixQ, E, hE, access, ?_⟩
  have ixS : T - (T - b - v / 2) = b + v / 2 := by ring
  simpa only [ixS, V, mul_assoc] using hmid
theorem xKP
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p) :
    ∃ A kappa : ℝ, 1 ≤ A ∧ 0 < kappa ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          wO p.i < O.H → O.H ≤ wO (p.i + 1) →
          apF p F O → ayj F → ai7 F →
          aIo F (abg O) →
          aJk p F O nO cutoff →
          (∀ t ∈ abg O ∩ aOG p,
            F.parameters.delta t ≤ cutoff) →
        ∀ T a : ℝ, a < 0 → -a ≤ (p.r (Fin.last p.i)) ^ 2 / (32 * A) →
          T = wO p.i → Icc (T + a) T ⊆ abg O →
        ∀ U : TopologicalSpace.Opens (F.slice T).carrier,
          Qi (U : Set (F.slice T).carrier) →
          IsConnected (U : Set (F.slice T).carrier) →
        ∀ (e : rJ F (F.slice T) T 1 (Icc a 0) U),
          (∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y) →
        ∀ G : bY 3 U (Icc (T + a) T),
          (∀ s (hs : s ∈ Icc a 0) (y : U) (v w : Qh (𝓡 3) y),
            (F.metric (T + s / 1)).inner (e.forward s hs y.val)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w) =
                (G.metric (T + s / 1)).inner y v w) →
          (∀ s (hs : s ∈ Icc a 0) (y : U),
            (G.connection (T + s / 1)).aF y =
              (F.connection (T + s / 1)).aF (e.forward s hs y.val)) →
          (∀ s (hs : s ∈ Icc a 0) (y : U),
            (G.connection (T + s / 1)).iQ y =
              (F.connection (T + s / 1)).iQ (e.forward s hs y.val)) →
          (∀ t ∈ Icc (T + a) T, ∀ y : U, ∀ v w : Qh (𝓡 3) y,
            0 ≤ (G.connection t).jW y v w v w) →
          ∀ hs : a ∈ Icc a 0,
            (∀ q : U,
              ¬ auT F (T + a / 1) (e.forward a hs q.val) ∨
                ∃ hT : T + a / 1 ∈ F.lG,
                  ∀ [Nonempty (F.slice (T + a / 1)).carrier],
                    ∃ i : Fin (F.event (T + a / 1) hT).w6,
                      (connectedComponent (e.forward a hs q.val) ∩
                        ((F.event (T + a / 1) hT).caps i).carrier).Nonempty) →
          ∀ (x : U) (r : ℝ), 0 < r → r ^ 2 ≤ 8 * (-a) →
          ∀ test : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
            ((F.metric T).ball x.val r),
            (∀ hs y, y ∈ (F.metric T).ball x.val r → HEq (test.forward 0 hs y) y) →
            (∀ s (hs : s ∈ Icc (-r ^ 2) 0), ∀ y ∈ (F.metric T).ball x.val r,
              (F.connection (T + s / 1)).iQ (test.forward s hs y) ≤ r⁻¹ ^ 2) →
            ENNReal.ofReal (kappa * r ^ 3) ≤
              m7 (F.metric T) ((F.metric T).ball x.val r) := by
  obtain ⟨A, V, hA, hV, accessible⟩ := xKW P S p hp
  obtain ⟨Q⟩ := P.m15.uniform 1 2 V (by norm_num) (by norm_num) hV
  refine ⟨A, Q.kappa / 64, hA, div_pos Q.aqS (by norm_num), ?_⟩
  intro nO aqL akr
  obtain ⟨cutoff, aix, bT6, seeds⟩ := accessible nO aqL akr
  refine ⟨cutoff, aix, bT6, ?_⟩
  intro F O aFL dFh old admissible amQ policy scales overlap
    T a ha aRM hT auN U hcompact hconnected e he G
    d7 hscalar hnorm hsec bME ahL x r hr hsize test agZ kq
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  let : Qm U := isConnected_iff_connectedSpace.mp hconnected
  have lB : T + a - T = a := by ring
  have aoM : T - (T + a) = -a := by ring
  have hsub : Icc (T + a - T) 0 ⊆ Icc a 0 := by rw [lB]
  let e' := e.restrict hsub ordConnected_Icc (Subset.refl (U : Set (F.slice T).carrier))
  have ixT (s : ℝ) (hs : s ∈ Icc a 0) (hsa : s = a) : ∀ q : U,
      ¬ auT F (T + s / 1) (e.forward s hs q.val) ∨
      ∃ hT : T + s / 1 ∈ F.lG,
        ∀ [Nonempty (F.slice (T + s / 1)).carrier],
          ∃ i : Fin (F.event (T + s / 1) hT).w6,
            (connectedComponent (e.forward s hs q.val) ∩
                ((F.event (T + s / 1) hT).caps i).carrier).Nonempty := by
    subst s
    exact ahL
  obtain ⟨tau, hlo, kB, E, hE, cb4, z9⟩ :=
    seeds F O aFL dFh old admissible amQ policy scales overlap
      (T + a) T (by linarith) (by rwa [aoM]) hT auN U hcompact hconnected
      e' G (fun s hs => d7 s (hsub hs)) (fun s hs => hscalar s (hsub hs)) hsec
      (by rw [lB]; exact bME)
      (ixT (T + a - T) (by rwa [lB]) lB) x
  exact l0O P.m12 P.m13 P.m14 P.ordinary Q
    ha U e he G d7 hnorm x (by rwa [aoM] at kB) (by rwa [aoM] at hlo)
    E hE cb4 (by rwa [aoM] at z9) hr hsize test agZ kq
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xLq
    (P : alX.{u}) (S : afB.{u})
    (N : aKm S)
    (p : afC S.constants) (hp : S.avL p) :
    ∃ A V : ℝ, 1 ≤ A ∧ 0 < V ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          wI.a4C p nO cutoff F O →
        ∀ b T : ℝ, b < T → T - b ≤ nO ^ 2 / (32 * A) →
          T ∈ Ico (wO p.i) O.H →
          Icc b T ⊆ abg O →
        ∀ U : TopologicalSpace.Opens (F.slice T).carrier,
          Qi (U : Set (F.slice T).carrier) →
          IsConnected (U : Set (F.slice T).carrier) →
        ∀ (e : rJ F (F.slice T) T 1 (Icc (b - T) 0) U)
          (G : bY 3 U (Icc b T)),
          (∀ s (hs : s ∈ Icc (b - T) 0) (y : U) (v w : Qh (𝓡 3) y),
            (F.metric (T + s / 1)).inner (e.forward s hs y.val)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w) =
                (G.metric (T + s / 1)).inner y v w) →
          (∀ s (hs : s ∈ Icc (b - T) 0) (y : U),
            (G.connection (T + s / 1)).aF y =
              (F.connection (T + s / 1)).aF (e.forward s hs y.val)) →
          (∀ t ∈ Icc b T, ∀ y : U, ∀ v w : Qh (𝓡 3) y,
            0 ≤ (G.connection t).jW y v w v w) →
          ∀ hs : b - T ∈ Icc (b - T) 0,
            (∀ q : U,
              ¬ auT F (T + (b - T) / 1) (e.forward (b - T) hs q.val) ∨
                ∃ hT : T + (b - T) / 1 ∈ F.lG,
                  ∀ [Nonempty (F.slice (T + (b - T) / 1)).carrier],
                    ∃ i : Fin (F.event (T + (b - T) / 1) hT).w6,
                      (connectedComponent (e.forward (b - T) hs q.val) ∩
                        ((F.event (T + (b - T) / 1) hT).caps i).carrier).Nonempty) →
          ∀ x : U, ∃ tau : ℝ, 3 * (T - b) / 4 ≤ tau ∧ tau < T - b ∧
            ∃ E : Set U, IsOpen E ∧
              (∀ y ∈ E, aat G T x y tau ≤ 2) ∧
              ENNReal.ofReal (V * Real.sqrt (T - b) ^ 3) ≤
                m7 (G.metric (T - tau)) E := by
  obtain ⟨A, alpha, B, hA, aal, _halphaHalf, hB, joint⟩ :=
    xLp P S p hp
  obtain ⟨ixN, ixO, birth⟩ :=
    xLw P S N p hp hA aal hB
  let V := Real.exp (-6 * B) * ixN
  refine ⟨A, V, hA, mul_pos (Real.exp_pos _) ixO, ?_⟩
  intro nO aqL akr
  obtain ⟨cutoff, aix, bT6, ixP⟩ := birth nO aqL akr
  refine ⟨cutoff, aix, bT6, ?_⟩
  intro F O inputs b T hbT aRM hT auN U hcompact hconnected e G metric scalar hsec
    bME ahL x
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  obtain ⟨v, q, hv, dqO, dqP, access, aoM, ixQ⟩ :=
    joint nO cutoff aqL F O inputs b T hbT aRM auN U hcompact hconnected
      e G metric scalar hsec x
  have hd : 0 < T - b := sub_pos.mpr hbT
  have alA : 0 < v := (mul_pos aal hd).trans_le hv.1
  have agt : 0 < A := zero_lt_one.trans_le hA
  let R := Real.sqrt (alpha * (T - b)) / (4 * A)
  have hR : 0 < R := by dsimp only [R]; positivity
  have lB : T + (b - T) / 1 = b := by simp
  have d7 (y : U) (v w : Qh (𝓡 3) y) :
      (G.metric b).inner y v w =
        (F.metric (T + (b - T) / 1)).inner (e.forward (b - T) bME y.val)
          (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward (b - T) bME z.val) y v)
          (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward (b - T) bME z.val) y w) :=
    ((metric (b - T) bME y v w).trans
      (congrArg (fun t => (G.metric t).inner y v w) lB)).symm
  have hscalar (y : U) : (G.connection b).aF y =
      (F.connection (T + (b - T) / 1)).aF
        (e.forward (b - T) bME y.val) :=
    (congrArg (fun t => (G.connection t).aF y) lB).symm.trans
      (scalar (b - T) bME y)
  have aMu : T + (b - T) / 1 + (T - b) ∈ Ico (wO p.i) O.H := by
    simpa only [lB, add_sub_cancel] using hT
  have ixR := ixP F O inputs (F.slice T) T 1 (Icc (b - T) 0)
    U hcompact e (b - T) bME (T - b) hd aRM aMu
    (G.metric b) (G.connection b) d7 hscalar q
    (fun y hy => dqO y (subset_closure hy)) (ahL q)
  have hJ : Icc b (b + v) ⊆ Icc b T := by
    apply Icc_subset_Icc le_rfl
    linarith only [hv.2, hbT]
  have hmid := l1y G q hd (zero_le_one.trans hB) hR
    alA.le hv.2 hJ (fun t ht => hsec t (hJ ht)) dqP ixR
  let E := (G.metric (b + v / 2)).ball q (R / 2)
  have hE : IsOpen E := isOpen_Iio.preimage
    ((M36.cnk (G.metric (b + v / 2))).comp
      (continuous_const.prodMk continuous_id))
  refine ⟨T - b - v / 2, aoM, ixQ, E, hE, access, ?_⟩
  have ixS : T - (T - b - v / 2) = b + v / 2 := by ring
  simpa only [ixS, V, mul_assoc] using hmid
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set Filter Metric TopologicalSpace Poincare.Gluing Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.je
open adN
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
private theorem xsw (X : Type*) [Qb X]
    [T2Space X] [LocallyCompactSpace X] : T3Space X := inferInstance
def pFT
    (U : ℕ → Set E) (hU : ∀ n, IsOpen (U n)) [∀ n, Nonempty (Piece U n)]
    {M : ℕ → Type u} [∀ k, Qp (M k)] [∀ k, Qc E (M k)]
    [∀ k, Qd (𝓡 3) ∞ (M k)]
    (g : ∀ k, RiemannianMetric 3 (M k)) (e : ∀ k n, Piece U n → M k)
    (D : ∀ n n', C(Piece U n × Piece U n', ℝ))
    (hD : ∀ n n', TendstoLocallyUniformly
      (fun k (z : Piece U n × Piece U n') => dist (e k n z.1) (e k n' z.2)) (D n n') atTop)
    (L : ℕ → ℝ≥0) (he : ∀ k n, LipschitzWith (L n) (e k n))
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (jG : ∀ k n x y, c n * dist x y ≤ dist (e k n x) (e k n y))
    (ho : ∀ k n, Topology.IsOpenEmbedding (e k n))
    (hconn : ∀ k (x : M k) r, IsPreconnected (ball x r))
    (B0 : ℕ → E → V) (p0 : Piece U 0) : Prop :=
  letI : ∀ n, Qc E (Piece U n) :=
    fun n => (hU n).isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI : ∀ n, Qd (𝓡 3) ∞ (Piece U n) :=
    fun n => (hU n).isOpenEmbedding_subtypeVal.isManifold_singleton
  letI : ∀ n, LocallyCompactSpace (Piece U n) := fun n => (hU n).locallyCompactSpace
  let hpoint := fun n n' x y =>
    (hD n n').tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let O := a7W hpoint L he c hc jG ho hconn
  T2Space (Quotient O.setoid) ∧ SecondCountableTopology (Quotient O.setoid) ∧
    ∃ hO : buN U hU O,
    ∃ g0 : ∀ n, a7w U hU n,
    ∃ _hcompat : bK7 U hU O g0,
      (∀ n (x : Piece U n) v w, (g0 n).inner x v w = B0 n x v w) ∧
      Qm (Quotient O.setoid) ∧
      letI : T2Space (Quotient O.setoid) := O.ePa
        (eO9 hpoint L he c hc jG ho hconn)
      letI := atE U hU O
      letI := aQU U hU O hO
      letI : LocallyCompactSpace (Quotient O.setoid) := ChartedSpace.locallyCompactSpace E _
      letI : T3Space (Quotient O.setoid) := xsw _
      ∃ gQ : RiemannianMetric 3 (Quotient O.setoid), mC gQ ∧
        (∀ n (x : Piece U n) (v w : Qh (𝓡 3) x),
          (g0 n).inner x v w = gQ.inner (O.include n x)
            (mfderiv (𝓡 3) (𝓡 3) (O.include n) x v)
            (mfderiv (𝓡 3) (𝓡 3) (O.include n) x w)) ∧
        ∃ X : ℕ → Set (Quotient O.setoid),
          (∀ m, IsOpen (X m)) ∧ (∀ m, IsConnected (X m)) ∧
          (∀ m, O.include 0 p0 ∈ X m) ∧ (∀ m, Qi (closure (X m))) ∧
          (∀ m, closure (X m) ⊆ X (m + 1)) ∧ (⋃ m, X m) = univ ∧
        ∃ kappa : ℕ → ℕ, StrictMono kappa ∧
        ∃ f : ∀ k, Quotient O.setoid → M (kappa k),
          (∀ k, Topology.IsOpenEmbedding (fun x : X k => f k x) ∧
            IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (f k) (X k) ∧
            f k (O.include 0 p0) = e (kappa k) 0 p0) ∧
          (∀ n K, Qi K → TendstoUniformlyOn
            (fun k (x : Piece U n) => dist (f k (O.include n x)) (e (kappa k) n x))
            (fun _ => 0) atTop K) ∧
          (∀ n m K, Qi K → K ⊆ U n → TendstoUniformlyOn
            (fun k => iteratedFDeriv ℝ m ((g (kappa k)).c7
              (aeT U hU (f k ∘ O.include n))))
            (iteratedFDeriv ℝ m (B0 n)) atTop K) ∧
          ∀ r : ℝ, 0 < r → ∃ m, ∀ᶠ k in atTop, ∀ x ∈ frontier (X m),
            ENNReal.ofReal r ≤ (g (kappa k)).edist (f k (O.include 0 p0)) (f k x)
theorem xqD
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (P : aBn.{u})
    {M : ℕ → Type u} [∀ k, MetricSpace (M k)] [∀ k, ChartedSpace E (M k)]
    [∀ k, IsManifold (𝓡 3) ∞ (M k)]
    (g : ∀ k, RiemannianMetric 3 (M k))
    (adD : ∀ k (x y : M k), edist x y = (g k).edist x y)
    (hconn : ∀ k (x : M k) r, IsPreconnected (ball x r))
    (rho tau R L eta : ℕ → ℝ) (N : ℕ → ℕ)
    (jD : ∀ j, 0 < rho j) (kB : ∀ j, 0 < tau j)
    (atx : ∀ j, 2 * rho j < R j)
    (cQ : ∀ j, ∀ s : ℝ, |s| ≤ 2 * rho j →
      ((13 * max (4 * L j / 3) 1) * s ^ 2) *
        Real.exp (max 1 ((13 * max (4 * L j / 3) 1) * s ^ 2)) ≤ 3)
    (F0 : ∀ j, {k : ℕ // j ≤ k} → kW.{u})
    (obs : ∀ j a, adG (F0 j a))
    (W : ∀ j a, al9 (F0 j a))
    (H : ∀ j a, apc (W j a))
    (C0 : ∀ j, {k : ℕ // j ≤ k} → l5.{u})
    (base Q nO : ∀ j, {k : ℕ // j ≤ k} → ℝ)
    (source : ∀ j a, Opens (C0 j a).carrier)
    (cyl : ∀ j a, abI (H j a).generalized (C0 j a)
      (base j a) (Q j a) (Icc (-tau j) 0) (source j a : Set (C0 j a).carrier))
    (F : ∀ j a, bY 3 (source j a) (Icc (-tau j) 0))
    (C : ∀ j a, Fin (N j + 1) → bm7 ((F j a).metric 0) (R j))
    (aMv : ∀ j i, ∀ᶠ a in Filter.comap
        (Subtype.val : {k : ℕ // j ≤ k} → ℕ) atTop,
      cCj S B p (obs j a) (H j a) (source j a) (cyl j a) (F j a)
        (τ := tau j) (base := base j a) (Q := Q j a) (nO := nO j a)
        (R := R j) (L := L j) (eta := eta j) (C j a i))
    (e : ∀ k j, j ≤ k → Fin (N j + 1) → aYc (rho j) → M k)
    (hopen : ∀ k j hjk i, Topology.IsOpenEmbedding (e k j hjk i))
    (hsmooth : ∀ k j hjk i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e k j hjk i))
    (hdist : ∀ k j hjk i x y,
      (1 / 2 : ℝ) * dist x y ≤ dist (e k j hjk i x) (e k j hjk i y) ∧
        dist (e k j hjk i x) (e k j hjk i y) ≤ (3 / 2 : ℝ) * dist x y)
    (point : ∀ k, M k)
    (hzero : ∀ k, e k 0 (Nat.zero_le k) 0 (bDq (jD 0)) = point k)
    (A : ℕ → ℝ) (hA : ∀ r : ℝ, 0 < r → ∃ j, r ≤ A j)
    (hcover : ∀ k j hjk,
      ball (point k) (A j) ⊆ ⋃ i, e k j hjk i '' ew0 (rho j))
    (d7 : ∀ k j hjk i (x : aYc (rho j))
      (v w : TangentSpace (𝓡 3) x),
      (g k).inner (e k j hjk i x)
        (mfderiv (𝓡 3) (𝓡 3) (e k j hjk i) x v)
        (mfderiv (𝓡 3) (𝓡 3) (e k j hjk i) x w) =
      ((F j ⟨k, hjk⟩).metric 0).inner ((C j ⟨k, hjk⟩ i).chart x.val)
        (mfderiv (𝓡 3) (𝓡 3)
          (fun y : aYc (rho j) =>
            (C j ⟨k, hjk⟩ i).chart y.val) x v)
        (mfderiv (𝓡 3) (𝓡 3)
          (fun y : aYc (rho j) =>
            (C j ⟨k, hjk⟩ i).chart y.val) x w))
    {sigma : ℕ → ℕ} (oO : StrictMono sigma)
    (B0 : ℕ → E → V)
    (aHj : ∀ n, ContDiffOn ℝ ∞ (B0 n)
      (aYc (rho (b2o N n).1)))
    (bfJ :
      let label := b2o N
      let U := fun n => aYc (rho (label n).1)
      letI : ∀ n, Nonempty (U n) := fun n => ⟨bDq (jD (label n).1)⟩
      ∀ n m K, IsCompact K → K ⊆ U n → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m ((g (sigma k)).c7
          (aeT (fun n => (U n : Set E)) (fun n => (U n).isOpen)
            (btV jD e (sigma k) (label n).1 (label n).2))))
        (iteratedFDeriv ℝ m (B0 n)) atTop K)
    (D : ∀ n n', C(aYc (rho (b2o N n).1) ×
      aYc (rho (b2o N n').1), ℝ))
    (hD : ∀ n n', TendstoLocallyUniformly
      (fun k z => dist
        (btV jD e (sigma k) (b2o N n).1
          (b2o N n).2 z.1)
        (btV jD e (sigma k) (b2o N n').1
          (b2o N n').2 z.2)) (D n n') atTop) :
    let label := b2o N
    let U := fun n => aYc (rho (label n).1)
    letI : ∀ n, Nonempty (U n) := fun n => ⟨bDq (jD (label n).1)⟩
    let Uset := fun n => (U n : Set E)
    let hU := fun n => (U n).isOpen
    let total := fun k n => btV jD e (sigma k) (label n).1 (label n).2
    let c := fun n => cCl (rho 0) (rho (label n).1) / 2
    ∃ he : ∀ k n, LipschitzWith (3 / 2 : ℝ≥0) (total k n),
      ∃ hc : ∀ n, 0 < c n,
      ∃ jG : ∀ k n x y, c n * dist x y ≤ dist (total k n x) (total k n y),
      ∃ ho : ∀ k n, Topology.IsOpenEmbedding (total k n),
        (∀ k, total k 0 (bDq (jD (label 0).1)) = point (sigma k)) ∧
        pFT Uset hU (fun k => g (sigma k)) total D hD
          (fun _ => (3 / 2 : ℝ≥0)) he c hc jG ho (fun k => hconn (sigma k)) B0
          (bDq (jD (label 0).1)) := by
  classical
  let label := b2o N
  let U := fun n => aYc (rho (label n).1)
  let : ∀ n, Nonempty (U n) := fun n => ⟨bDq (jD (label n).1)⟩
  let Uset := fun n => (U n : Set E)
  let hU := fun n => (U n).isOpen
  let original := fun k n => btV jD e k (label n).1 (label n).2
  let total := fun k n => original (sigma k) n
  let f0 := fun n k => (g k).c7
    (aeT Uset hU (original k n))
  have apj := jTh jD e hopen hsmooth
  have c0R := lWz jD e hdist
  have hUR (n : ℕ) : (U n : Set E) ⊆ ball 0 (R (label n).1) :=
    ball_subset_ball (by linarith [jD (label n).1, atx (label n).1])
  have yA (n : ℕ) (a : {k : ℕ // (label n).1 ≤ k}) :
      EqOn (f0 n a.val) (((F (label n).1 a).metric 0).c7
        (C (label n).1 a (label n).2).chart) (U n) := by
    dsimp only [f0, original]
    rw [ech jD e a.property]
    exact gHu U (g a.val)
      ((F (label n).1 a).metric 0)
      (hsmooth a.val (label n).1 a.property (label n).2).contMDiff
      (C (label n).1 a (label n).2).chart
      ((C (label n).1 a (label n).2).smooth.mono (hUR n))
      (d7 a.val (label n).1 a.property (label n).2)
  have qO (n : ℕ) : ax4 (U n)
      (fun k => f0 n (sigma k)) := by
    intro K _hK hKU m
    obtain ⟨d, _hd, hbound⟩ := (ivp (label n).1 S B p P
      (kB (label n).1) (jD (label n).1) (atx (label n).1) (cQ (label n).1)
      (F0 (label n).1) (obs (label n).1) (W (label n).1) (H (label n).1)
      (C0 (label n).1) (base (label n).1) (Q (label n).1) (nO (label n).1)
      (source (label n).1) (cyl (label n).1) (F (label n).1)
      (fun a => C (label n).1 a (label n).2) (aMv (label n).1 (label n).2)
      (f0 n) (yA n)).1 m
    exact ⟨d, oO.tendsto_atTop.eventually
      (hbound.mono fun k hk x hx => hk x (hKU hx))⟩
  have aBS : ∀ n K, IsCompact K → K ⊆ U n →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤ f0 n (sigma k) x v v := by
    intro n K _hK hKU
    have hbound := (jTi (label n).1 S B p P
      (kB (label n).1) (jD (label n).1) (atx (label n).1) (cQ (label n).1)
      (F0 (label n).1) (obs (label n).1) (W (label n).1) (H (label n).1)
      (C0 (label n).1) (base (label n).1) (Q (label n).1) (nO (label n).1)
      (source (label n).1) (cyl (label n).1) (F (label n).1)
      (fun a => C (label n).1 a (label n).2) (aMv (label n).1 (label n).2)
      (f0 n) (yA n)).1
    refine ⟨eci (13 * max (4 * L (label n).1 / 3) 1) (tau (label n).1),
      gHv _ _, ?_⟩
    filter_upwards [oO.tendsto_atTop.eventually hbound] with k hk x hx v
    have hb := hk 0 ⟨by linarith [kB (label n).1], le_rfl⟩ x (hKU hx) v
    have hz := jTn (label n).1
      (fun a => (source (label n).1 a : Type u)) (F (label n).1)
      (fun a => C (label n).1 a (label n).2) (U n) (f0 n) (yA n)
      (sigma k) (hKU hx)
    dsimp only at hz
    rw [hz] at hb
    exact hb
  have zO (k n : ℕ) : LipschitzWith (3 / 2 : ℝ≥0) (total k n) := by
    apply LipschitzWith.of_dist_le_mul
    exact fun x y => (c0R.2 (sigma k) (label n).1 (label n).2 x y).2
  let c := fun n => cCl (rho 0) (rho (label n).1) / 2
  have hc : ∀ n, 0 < c n := fun n => c0R.1 (label n).1
  have jG : ∀ k n x y, c n * dist x y ≤ dist (total k n x) (total k n y) :=
    fun k n x y => (c0R.2 (sigma k) (label n).1 (label n).2 x y).1
  have ho : ∀ k n, Topology.IsOpenEmbedding (total k n) :=
    fun k n => (apj (sigma k) (label n).1 (label n).2).1
  have pGs :
      letI : ∀ n, ChartedSpace E (U n) :=
        fun n => (hU n).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k n, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (total k n) := by
    intro k n
    change letI := (U n).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : U n => total k n x)
    rw [fbg]
    exact (apj (sigma k) (label n).1 (label n).2).2
  have bgX := pF4 jD e point hzero A hA hcover
  let p0 : U 0 := bDq (jD (label 0).1)
  have asK : ∀ r : ℝ, 0 < r → ∃ s : Finset ℕ, ∃ K : ∀ n, Set (U n),
      (∀ n ∈ s, IsCompact (K n)) ∧
        ∀ᶠ k in atTop, ball (total k 0 p0) r ⊆ ⋃ n ∈ s, total k n '' K n := by
    intro r hr
    obtain ⟨s, K, _hKeq, hK, hball⟩ := bgX.2 r hr
    refine ⟨s, K, hK, ?_⟩
    filter_upwards [oO.tendsto_atTop.eventually hball] with k hk
    have hz : total k 0 p0 = point (sigma k) := bgX.1 (sigma k)
    rw [hz]
    exact hk
  let : ∀ n, ChartedSpace E (U n) :=
    fun n => (hU n).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ n, IsManifold (𝓡 3) ∞ (U n) :=
    fun n => (hU n).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ n, LocallyCompactSpace (U n) := fun n => (hU n).locallyCompactSpace
  let hpoint := fun n n' x y =>
    (hD n n').tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let O := a7W hpoint (fun _ => (3 / 2 : ℝ≥0)) zO c hc jG ho
    (fun k => hconn (sigma k))
  have bfK := fun n =>
    aF4.ckD (hU n) (bfJ n 0)
  obtain ⟨hT2, aZC, hO, g0, lV, hcoeff, _hreadout⟩ :=
    pGd Uset hU hpoint (fun _ => (3 / 2 : ℝ≥0)) zO c hc
      jG ho (fun k => hconn (sigma k)) pGs (fun k => g (sigma k))
      qO aBS B0 bfK aHj
  obtain ⟨hO', hconnected, gQ, hcomplete, fmV, X, hX, hXc, hXp, hXK,
      xsx, xsz, kappa, aaS, f, hf, akM, lWw, alQ⟩ :=
    xrS Uset hU (fun k => g (sigma k))
      (fun k => adD (sigma k)) hD (fun _ => (3 / 2 : ℝ≥0)) zO c hc jG ho
      (fun k => hconn (sigma k)) pGs qO aBS p0 asK
      B0 aHj bfJ
  refine ⟨zO, hc, jG, ho, fun k => bgX.1 (sigma k), hT2, aZC, hO, g0, lV, hcoeff,
    hconnected, gQ, hcomplete, ?_, X, hX, hXc, hXp, hXK, xsx, xsz,
    kappa, aaS, f, hf, akM, lWw, alQ⟩
  intro n x v w
  exact (hcoeff n x v w).trans (fmV n x v w)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set Filter Metric TopologicalSpace
open scoped Manifold ContDiff Topology NNReal
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
theorem xsC {tau : ℝ} (kB : 0 < tau)
    {U : Set E} (hU : IsOpen U) (f : ℕ → ℝ × E → V)
    (B0 : E → V) (aG6 : ℝ × E → V)
    (hB0 : ContDiffOn ℝ ∞ B0 U)
    (aec : ContDiffOn ℝ ∞ aG6 (Ioo (-(tau / 2)) 0 ×ˢ U))
    (hzero : ∀ x ∈ U, Tendsto (fun k => f k (0, x)) atTop (𝓝 (B0 x)))
    (qO : ∀ m K, IsCompact K → K ⊆ Ioo (-(tau / 2)) 0 ×ˢ U →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (f k))
        (iteratedFDeriv ℝ m aG6) atTop K)
    (hbound : ∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ k in atTop,
      ∀ z ∈ Ioo (-(tau / 2)) 0 ×ˢ U, ‖iteratedFDeriv ℝ m (f k) z‖ ≤ D)
    (htime : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ k in atTop,
      ∀ t ∈ Ioo (-(tau / 2)) 0, ∀ x ∈ U,
        ‖f k (t, x) - f k (0, x)‖ ≤ D * |t|) :
    let G := fun z : ℝ × E => if z.1 < 0 then aG6 z else B0 z.2
    ContDiffOn ℝ ∞ G (Icc (-(tau / 4)) 0 ×ˢ U) ∧
      (∀ t ∈ Icc (-(tau / 4)) 0, ∀ x ∈ U,
        Tendsto (fun k => f k (t, x)) atTop (𝓝 (G (t, x)))) ∧
      ∀ m K, IsCompact K → K ⊆ Ioo (-(tau / 4)) 0 ×ˢ U →
        TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (f k))
          (iteratedFDeriv ℝ m G) atTop K := by
  let G := fun z : ℝ × E => if z.1 < 0 then aG6 z else B0 z.2
  have hpoint (m : ℕ) (z : ℝ × E) (hz : z ∈ Ioo (-(tau / 2)) 0 ×ˢ U) :=
    (qO m {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at
      (mem_singleton z)
  have hvalue (t : ℝ) (ht : t ∈ Ioo (-(tau / 2)) 0) (x : E) (hx : x ∈ U) :
      Tendsto (fun k => f k (t, x)) atTop (𝓝 (aG6 (t, x))) := by
    have h := ((ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → ℝ × E)).continuous.tendsto _).comp (hpoint 0 (t, x) ⟨ht, hx⟩)
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using h
  obtain ⟨D, _hD, htime⟩ := htime
  have ao4 := xrX f B0 aG6 hzero hvalue
    (fun t ht x hx => htime.mono fun k hk => hk t ht x hx)
  have acP {z : ℝ × E} (hz : z.1 < 0) : G =ᶠ[𝓝 z] aG6 := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with y hy
    exact if_pos hy
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz.2)
    have adr : closedBall z.2 (r / 2) ⊆ U :=
      (closedBall_subset_ball (by linarith : r / 2 < r)).trans hball
    have hlocal := xr4 hU
      (by linarith : -(tau / 2) < -(tau / 4)) (by linarith : -(tau / 4) < 0)
      z.2 (half_pos hr) adr B0 aG6 hB0.continuousOn aec ao4 f
      (fun m q hq => hpoint (m + 1) q
        ⟨⟨by linarith [hq.1.1], hq.1.2⟩, adr (ball_subset_closedBall hq.2)⟩) ?_
    · apply (hlocal z ⟨hz.1, mem_closedBall_self (half_pos hr).le⟩).mono_of_mem_nhdsWithin
      rw [nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z.2 (half_pos hr)))
    · intro m
      obtain ⟨K, hK, hbound⟩ := hbound (m + 1)
      refine ⟨⟨K, hK⟩, hbound.mono ?_⟩
      intro k hk q hq
      exact hk q ⟨⟨by linarith [hq.1.1], hq.1.2⟩,
        adr (ball_subset_closedBall hq.2)⟩
  · intro t ht x hx
    by_cases ht0 : t < 0
    · simpa only [G, if_pos ht0] using hvalue t ⟨by linarith [ht.1], ht0⟩ x hx
    · have aBR : t = 0 := le_antisymm ht.2 (le_of_not_gt ht0)
      subst t
      simpa only [G, lt_self_iff_false, if_false] using hzero x hx
  · intro m K hK hKU
    apply (qO m K hK (fun z hz =>
      ⟨⟨by linarith [(hKU hz).1.1], (hKU hz).1.2⟩, (hKU hz).2⟩)).congr_right
    intro z hz
    exact ((acP (hKU hz).1.2).iteratedFDeriv ℝ m).eq_of_nhds.symm
theorem pF7 (j : ℕ)
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (P : aBn.{u})
    {tau R L eta rho : ℝ} (kB : 0 < tau) (jD : 0 < rho)
    (atx : 2 * rho < R)
    (cQ : ∀ s : ℝ, |s| ≤ 2 * rho →
      ((13 * max (4 * L / 3) 1) * s ^ 2) *
        Real.exp (max 1 ((13 * max (4 * L / 3) 1) * s ^ 2)) ≤ 3)
    (F0 : {k : ℕ // j ≤ k} → kW.{u})
    (O : ∀ a, adG (F0 a))
    (W : ∀ a, al9 (F0 a))
    (H : ∀ a, apc (W a))
    (C0 : {k : ℕ // j ≤ k} → l5.{u})
    (base Q nO : {k : ℕ // j ≤ k} → ℝ)
    (U : ∀ a, Opens (C0 a).carrier)
    (e : ∀ a, abI (H a).generalized (C0 a)
      (base a) (Q a) (Icc (-tau) 0) (U a : Set (C0 a).carrier))
    (F : ∀ a, bY 3 (U a) (Icc (-tau) 0))
    (C : ∀ a, bm7 ((F a).metric 0) R)
    (aMv : ∀ᶠ a in Filter.comap
        (Subtype.val : {k : ℕ // j ≤ k} → ℕ) atTop,
      cCj S B p (O a) (H a) (U a) (e a) (F a)
        (τ := tau) (base := base a) (Q := Q a) (nO := nO a)
        (R := R) (L := L) (eta := eta) (C a))
    (f0 : ℕ → E → V)
    (yA : ∀ a, EqOn (f0 a.val)
      (((F a).metric 0).c7 (C a).chart) (ball 0 (rho / 2)))
    {sigma : ℕ → ℕ} (oO : StrictMono sigma)
    (B0 : E → V) (aG6 : ℝ × E → V)
    (hB0 : ContDiffOn ℝ ∞ B0 (ball 0 (rho / 2)))
    (aec : ContDiffOn ℝ ∞ aG6 (Ioo (-(tau / 2)) 0 ×ˢ ball 0 (rho / 2)))
    (hzero : ∀ x ∈ ball 0 (rho / 2),
      Tendsto (fun k => f0 (sigma k) x) atTop (𝓝 (B0 x)))
    (qO : ∀ m K, IsCompact K → K ⊆ Ioo (-(tau / 2)) 0 ×ˢ ball 0 (rho / 2) →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m
        (brn j (fun a => (U a : Type u)) F C f0 (sigma k)))
        (iteratedFDeriv ℝ m aG6) atTop K) :
    let f := brn j (fun a => (U a : Type u)) F C f0
    let G := fun z : ℝ × E => if z.1 < 0 then aG6 z else B0 z.2
    ContDiffOn ℝ ∞ G (Icc (-(tau / 4)) 0 ×ˢ ball 0 (rho / 2)) ∧
      (∀ t ∈ Icc (-(tau / 4)) 0, ∀ x ∈ ball 0 (rho / 2),
        Tendsto (fun k => f (sigma k) (t, x)) atTop (𝓝 (G (t, x)))) ∧
      ∀ m K, IsCompact K → K ⊆ Ioo (-(tau / 4)) 0 ×ˢ ball 0 (rho / 2) →
        TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (f (sigma k)))
          (iteratedFDeriv ℝ m G) atTop K := by
  let f := brn j (fun a => (U a : Type u)) F C f0
  have hz := jTn j (fun a => (U a : Type u))
    F C (aYc rho) f0 yA
  have hbound := (ivp j S B p P kB jD atx
    cQ F0 O W H C0 base Q nO U e F C aMv f0 yA).2
  obtain ⟨D, hD, htime⟩ := (jTi j S B p P
    kB jD atx cQ F0 O W H C0 base Q nO U e F C aMv f0 yA).2
  apply xsC kB isOpen_ball
    (fun k => f (sigma k)) B0 aG6 hB0 aec ?_ qO ?_ ?_
  · intro x hx
    have heq : (fun k => f (sigma k) (0, x)) = (fun k => f0 (sigma k) x) :=
      funext fun k => hz (sigma k) hx
    rw [heq]
    exact hzero x hx
  · intro m
    obtain ⟨K, hK, hbound⟩ := hbound m
    refine ⟨K, hK, (oO.tendsto_atTop.eventually hbound).mono ?_⟩
    intro k hk z hz
    exact hk z.1 hz.1 z.2 (ball_subset_closedBall (ball_subset_ball (by linarith) hz.2))
  · refine ⟨D, hD, (oO.tendsto_atTop.eventually htime).mono ?_⟩
    intro k hk t ht x hx
    have heq : f (sigma k) (0, x) = f0 (sigma k) x := hz (sigma k) hx
    rw [heq]
    exact hk t ht x hx
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.RiemannianMetric
theorem ydy {n : ℕ}
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n)) :
    Matrix.of (g.aJA x) =
      (Matrix.of (fun i j => g.inner x (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)))⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  ext i j
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Qa ℝ (Fin n) := (g.inner x).inverse (EuclideanSpace.proj j)
  have hsum := congrArg (g.inner x (e i)) (e.toBasis.sum_repr v)
  simp only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply] at hsum
  simp only [e, EuclideanSpace.basisFun_repr] at hsum
  have hv : g.inner x (e i) v = EuclideanSpace.proj j (e i) := by
    rw [g.symm]
    exact congrArg (fun L => L (e i))
      ((g.akx x).self_apply_inverse (EuclideanSpace.proj j))
  rw [hv] at hsum
  change (∑ k, g.inner x (e i) (e k) * g.aJA x k j) = _
  simp_rw [g.hhW x _ j]
  change (∑ k, g.inner x (e i) (e k) * v k) = _
  rw [show (∑ k, g.inner x (e i) (e k) * v k) =
    ∑ k, v k * g.inner x (e i) (e k) by simp only [mul_comm], hsum]
  simp [e, EuclideanSpace.basisFun_apply, PiLp.single_apply, Matrix.one_apply, eq_comm]
theorem ydz
    (g : RiemannianMetric 3 (Qa ℝ (Fin 3)))
    (x : Qa ℝ (Fin 3)) (i j : Fin 3) :
    g.aJA x ((finRotate 3) i) ((finRotate 3) j) =
      (Matrix.of (fun i j => g.inner x (afE i)
        (afE j)))⁻¹ i j := by
  have hG : Matrix.of (fun i j => g.inner x (afE i)
        (afE j)) =
      (Matrix.of (fun i j => g.inner x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j))).submatrix (finRotate 3) (finRotate 3) := by
    ext a b
    simp only [afE, Module.Basis.reindex_apply,
      Equiv.symm_symm, OrthonormalBasis.coe_toBasis, Matrix.of_apply, Matrix.submatrix_apply]
  rw [hG, Matrix.inv_submatrix_equiv, ← g.ydy x]
  rfl
theorem pWQ
    (g : RiemannianMetric 3 (Qa ℝ (Fin 3)))
    (x : Qa ℝ (Fin 3)) :
    (∑ i, ∑ j, |g.aJA x i j|) =
      ∑ i, ∑ j, |(Matrix.of (fun i j => g.inner x (afE i)
        (afE j)))⁻¹ i j| := by
  simp_rw [← g.ydz x]
  calc
    _ = ∑ i, ∑ j, |g.aJA x i ((finRotate 3) j)| := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Equiv.sum_comp (finRotate 3) (fun j => |g.aJA x i j|)).symm
    _ = _ := (Equiv.sum_comp (finRotate 3)
      (fun i => ∑ j, |g.aJA x i ((finRotate 3) j)|)).symm
end PoincareMT.RiemannianMetric
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxRecDepth 3000
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT
theorem iAI :
    fderiv ℝ aPd.jd 0 = 0 := by
  apply ContinuousLinearMap.coe_injective
  apply afE.ext
  intro i
  change fderiv ℝ aPd.jd 0
    (afE i) = 0
  apply ContinuousLinearMap.coe_injective
  apply afE.ext
  intro j
  change fderiv ℝ aPd.jd 0
    (afE i) (afE j) = 0
  apply ContinuousLinearMap.coe_injective
  apply afE.ext
  intro k
  change fderiv ℝ aPd.jd 0
    (afE i) (afE j)
      (afE k) = 0
  rw [← aO.pW0, iteratedFDeriv_one_apply]
  exact ydA j k i
theorem ydN (i j k l : Fin 3) :
    fderiv ℝ (fderiv ℝ aPd.jd) 0
      (afE i) (afE j)
      (afE k) (afE l) =
      -2 * inner ℝ (oK i).1 (oK j).1 *
        inner ℝ (oK k).1 (oK l).1 := by
  rw [← aO.l75, iteratedFDeriv_two_apply]
  exact ydB k l i j
theorem pWT
    (D : aO aPd) (i j k l : Fin 3) :
    D.jW 0 (afE i) (afE j)
      (afE k) (afE l) =
        bJD.cca i j k l := by
  rw [D.l76,
    iAI]
  simp only [ydN, asL,
    zero_apply, ContinuousLinearMap.flip_zero,
    zero_add, sub_zero, smul_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [bJD.cca, oK,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, PiLp.single_apply,
      Fin.ext_iff]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qg M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  (Q : arM H) (rho : ℝ)
theorem pW6
    {V : Set (Q.extension.extended.slice T).carrier} (hV : IsOpen V)
    (hcover : ∀ K : aRs Q.extension,
      (K.component ∩ {x | Q.arD x ≤ rho⁻¹ ^ 2}).Nonempty →
      ∀ e : av6 K, ∃ n, Subtype.val '' e.tail n ⊆ V) :
    Qi (boZ (Q.extension.extended.connection T) rho \ V) := by
  obtain ⟨points, aAW, lP⟩ := Q.ybQ rho
  have aiE : ∀ p ∈ points, Qi (connectedComponent p \ V) := by
    intro p hp
    obtain ⟨K, hK⟩ := Q.l2G p
    have hcomp : K.component = connectedComponent p := by rw [K.arX, hK]
    have nW : (K.component ∩ {x | Q.arD x ≤ rho⁻¹ ^ 2}).Nonempty :=
      ⟨p, hcomp.symm ▸ mem_connectedComponent, aAW p hp⟩
    simpa only [hcomp] using K.yd8 hV (hcover K nW)
  have heq : boZ (Q.extension.extended.connection T) rho \ V =
      ⋃ p ∈ points, connectedComponent p \ V := by
    rw [lP]
    ext x
    simp only [mem_sdiff, mem_iUnion]
    aesop
  rw [heq]
  exact points.isCompact_biUnion aiE
theorem yeb {ι : Type*}
    (N : ι → d9 (Q.extension.extended.metric T))
    (cuts : ∀ i, bk1 (N i))
    (hcover : ∀ K : aRs Q.extension,
      (K.component ∩ {x | Q.arD x ≤ rho⁻¹ ^ 2}).Nonempty →
      ∀ e : av6 K, ∃ i n, Subtype.val '' e.tail n ⊆ (cuts i).tail) :
    Qi (boZ (Q.extension.extended.connection T) rho \
      ⋃ i, (cuts i).tail) := by
  apply Q.pW6 rho
    (isOpen_iUnion fun i => (cuts i).foA)
  intro K hK e
  obtain ⟨i, n, hn⟩ := hcover K hK e
  exact ⟨n, fun x hx => mem_iUnion.mpr ⟨i, hn hx⟩⟩
end PoincareMT.arM
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aGO
open alE.Terminal.Gluing a11
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qg M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
def iAW
    (σ : Ico H.reference.kQ T) (lZ : T - (F.parameters.h T) ^ 2 < σ.1)
    {ι : Type u} [Fintype ι]
    (J : ι → aPV F.aj5 (N.limit.extension.extended.metric T))
    (R : ∀ i, aCQ F.n5 (J i))
    (U : Opens (N.limit.extension.extended.slice T).carrier) (hU : Nonempty U)
    (hd : Pairwise (fun i j => Disjoint
      ((J i).aAn : Set (N.limit.extension.extended.slice T).carrier) (J j).aAn))
    (hc : ∀ i, Disjoint (U : Set (N.limit.extension.extended.slice T).carrier)
      (J i).b9.lK)
    (ach : Pairwise (fun i j => Disjoint (J i).b9.carrier (J j).b9.carrier))
    (hUn : ∀ i, (U : Set (N.limit.extension.extended.slice T).carrier) ∩
      (J i).b9.carrier = (J i).aAn)
    (cW : frontier (U : Set (N.limit.extension.extended.slice T).carrier) ⊆
      ⋃ i, (J i).b9.lK)
    (hcompact : Qi (closure (U : Set (N.limit.extension.extended.slice T).carrier)))
    (lP : {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2} ⊆ U)
    (htime : ∀ i, (J i).time = T)
    (hdelta : ∀ i, (J i).b9.epsilon = F.parameters.delta T)
    (jg : ∀ i, (J i).b9.scale = F.parameters.h T)
    (future : ℝ → bln.{u})
    (axr : ∀ t, t < T → (⟨F.slice t, F.metric t⟩ : bln.{u}) = future t)
    (bX0 : (⟨vY J R U hU hd hc, bUi J R U hU hd hc⟩ : bln.{u}) =
      future T) :
    amG F.n5 F.aj5 F.parameters
      (fun t => (future t).1) (fun t => (future t).2) T := by
  letI : Nonempty (N.limit.extension.extended.slice T).carrier := hU.map Subtype.val
  let r := B.brs σ
  let L₀ := B.edo N.limit σ
  let A := dVm U L₀
  let P := aRt J R U hU hd hc '' closure (U : Set _)
  let ret := foK J R U hU hd hc ach hUn cW L₀
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let C : Fin (Fintype.card ι) → cm6 F.n5
      (vY J R U hU hd hc) (bUi J R U hU hd hc) (F.parameters.h T) :=
    fun i => (bQi J R U hU hd hc (e i)).ygr (jg (e i))
  let d := Classical.choose (B.pYa U lP σ)
  have ch3 := Classical.choose_spec (B.pYa U lP σ)
  have hm := axr σ.1 σ.2.2
  have hT := bX0
  refine {
    kQ := σ.1
    ayz := F.ao7 (I.akS.afN r.2)
    ag9 := σ.2.2
    pnk_close := lZ
    aiO := flow hm (I.akS.brr r)
    abr := fun t => diffeomorph hm (axr t.1 t.2.2) (I.akS.bX2 r t)
    clU := by
      intro x
      obtain ⟨y, rfl⟩ := (identify _ _ hm).surjective x
      exact (cJw hm hm
        (I.akS.bX2 r ⟨σ.1, le_rfl, σ.2.2⟩) y).trans
          (congrArg (identify _ _ hm) (I.akS.pXz r y))
    bhk := fun t => eTl hm (axr t.1 t.2.2)
      (I.akS.brr r) t.1 (I.akS.bX2 r t)
      (I.akS.iAL r t)
    aBF := relabel (C := fun p => Set p.1.carrier) hm
      (B.aL3 σ ⁻¹' H.reference.anV)
    aBF_eq := ?_
    aBF_open := ?_
    terminal := N.limit.extension.extended.slice T
    aaA := dD3 hm (N.limit.extension.extended.slice T)
      (B.aL3 σ ⁻¹' H.reference.anV) univ L₀
    ani := N.limit.extension.extended.metric T
    aZZ := N.limit.extension.extended.connection T
    cm7 := ?_
    acu := relabel (C := fun p => Set p.1.carrier) hm A
    bq8 := ?_
    bjp := ?_
    eTa := ?_
    at5 := relabel (C := fun p => Set p.1.carrier) hT P
    eaR := ?_
    abT := region hm hT A P ret
    bTJ := ?_
    w6 := Fintype.card ι
    caps := relabel (C := fun p => Fin (Fintype.card ι) →
      cm6 F.n5 p.1 p.2 (F.parameters.h T)) hT C
    dTJ := ?_
    b13 := ?_
    bTK := ?_
    vP := fun i => J (e i)
    dD0 := fun i j hij => ach (e.injective.ne hij)
    eTb := fun i => htime (e i)
    bTL := fun i => hdelta (e i)
    chg := fun i => jg (e i)
    bm0 := ?_
    cJp := ?_
    cSM := ?_
    dD1 := ?_
    ah7 := fun i => R (e i)
    atJ := relabel
      (C := fun p => ∀ i : Fin (Fintype.card ι), (R (e i)).output.carrier → p.1.carrier)
      hT (fun i => blo J R U hU hd hc (e i))
    bJh := ?_
    cJq := ?_
    chj := ?_
    cSN := ?_
    b6F := ?_
    cJr := ?_
    aRp := d
    bF7 := ⟨ch3.1, ch3.2.1⟩
    cm8 := ?_
    b14 := ?_ }
  all_goals
    try dsimp only [flow, diffeomorph, relabel, dD3, region] at *
    generalize hval : future σ.1 = m at *
    clear hval
    subst m
    generalize hval : future T = b at *
    clear hval
    subst b
  · exact B.ygS σ
  · exact B.pYb N.limit σ
  · have h := B.ygT N.limit σ
    rw [N.limit.l2D] at h
    exact h
  · exact pX6 U L₀ hcompact
  · exact pX5 U L₀
  · rw [iAV]
    intro x hx
    apply subset_closure
    apply lP
    rw [N.limit.bcI]
    simpa only [I.fou] using hx
  · exact yf5 J R U hU hd hc ach hUn cW hcompact
  · exact ygE J R U hU hd hc ach hUn cW L₀
      (B.pYb N.limit σ)
  · intro i j hij
    exact pX0 J R U hU hd hc (e.injective.ne hij)
  · change P ∪ (⋃ i, (bQi J R U hU hd hc (e i)).carrier) = univ
    rw [e.surjective.iUnion_comp (fun i => (bQi J R U hU hd hc i).carrier)]
    dsimp only [P]
    rw [l8M J R U hU hd hc ach hUn cW]
    exact ygg J R U hU hd hc
  · intro i
    change P ∩ (bQi J R U hU hd hc (e i)).carrier =
      frontier (bQi J R U hU hd hc (e i)).carrier
    dsimp only [P]
    rw [l8M J R U hU hd hc ach hUn cW]
    exact pXZ J R U hU hd hc (e i)
  · change frontier A = ⋃ i, L₀.inverse '' (J (e i)).b9.lK
    rw [e.surjective.iUnion_comp (fun i => L₀.inverse '' (J i).b9.lK)]
    exact ygz J R U hU hd hc ach hUn cW L₀ hcompact
  · intro i
    exact ygA J R U hU hd hc ach hUn cW L₀ (e i)
  · intro i
    exact ygB J U hUn L₀ (e i)
  · intro i
    exact ygC J U hUn L₀ (e i)
  · intro i
    exact (eWd J R U hU hd hc (e i)).contMDiff
  · intro i
    exact (dra J R U hU hd hc (e i)).injective
  · intro i
    exact gJX J R U hU hd hc (e i)
  · intro i
    rfl
  · intro i
    rfl
  · intro i x hx
    exact ygD J R U hU hd hc ach hUn cW L₀ (e i) x hx
  · intro a ha
    obtain ⟨s, hs, hsT, htail⟩ := B.ygU U lP σ a
      (I.fou ▸ ha)
    refine ⟨s, hs.le, hsT, fun t ht x hx => htail t ht x ?_⟩
    rwa [← pX7 J R U hU hd hc ach hUn cW L₀]
  · intro t ht x hx
    apply ch3.2.2 t ht x
    rwa [← pX7 J R U hU hd hc ach hUn cW L₀]
end PoincareMT.aGO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.aGO
open alE.cKj
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qg M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
  (hempty : I.bjz = ∅)
def pXj : fk1 I := by
  let V := B.bTM hempty
  let V' := fZZ I V
  let hV := B.iAJ hempty
  let E := B.jXO hempty
  let he := B.pXe hempty
  refine {
    extension := E
    jXf := l8j I V' hV
    b6G := ⊤
    jNo := ENNReal.ofReal_lt_top
    azJ := rfl
    eV4 := B.pXd hempty
    gJE := .vanishing he
      (B.yeo hempty)
    pVc := ?_
    pVd := ⟨fun _ => he, fun _ => hempty⟩
    pVe := fun _ => rfl
    fot := fot I V' hV
    admissible := admissible I V hV
    amQ := amQ I V' hV
    bMs := E.extended.bMs
    dVf := fun t _ht ht => dVf I V' hV t ht
    fUi := fun h => (h rfl).elim }
  constructor
  · intro lP
    rw [hempty] at lP
    exact (lP.ne_empty rfl).elim
  · rintro ⟨x⟩
    exact isEmptyElim x
@[simp] theorem aflt :
    (B.pXj hempty).b6G = ⊤ := rfl
include B hempty in
theorem x9C : Nonempty (cKg I) :=
  ⟨⟨B.pXj hempty⟩⟩
end PoincareMT.aGO
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.M51.a0S
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F₀ : kW.{u}} {k : ℕ}
  (Q : a0S S N C F₀ k)
  (m13 : avd.{u} 3)
  (F50 : d7H.{u})
  (d : ℝ) (hd : (auj.schedule S N C).Delta 0 ≤ d)
  (chk : ∀ (F : kW.{u}) (V : cBK F),
    F.n5 = S.n5 → F.aj5 = S.constants →
    (∀ t ∈ F.lG, F.parameters.delta t ≤ d) →
    Nonempty (cbQ F V))
  (delta : ℝ → ℝ)
  (hdelta : ∀ t, 0 ≤ t → F₀.parameters.delta t = delta t)
  (bk3 : ∀ j t, t ∈ auk j → 0 ≤ t →
    F₀.parameters.r t = (auj.schedule S N C).r j ∧
    F₀.parameters.kappa t = (auj.schedule S N C).kappa j ∧
    F₀.parameters.h t = S.setup.selector.h
      (delta t * F₀.parameters.r t) (delta t))
  (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
    delta t ≤ (auj.schedule S N C).Delta j)
noncomputable def jM8 :
    fT8 (auj.schedule S N C) F₀ := by
  let E := Q.pnC m13
  have htarget : E.extended = Q.c2s m13 := Q.wDA m13
  have aGd : ayj E.extended := by
    rw [htarget]
    exact Q.wDF m13
  have aLl : ai7 E.extended := by
    rw [htarget]
    exact Q.wDf m13
  have a5O : aIo E.extended E.extended.vO := by
    rw [htarget]
    exact Q.wDh m13
  have apj := Q.wDq m13 (Q.c2s m13)
    (Q.fUk m13) (Q.wDz m13)
  have ae8 : evO E.extended := by
    rw [htarget]
    exact apj.1
  have aUG : evP E.extended := by
    rw [htarget]
    exact apj.2
  have bId : ∀ j t, t ∈ auk j → t ∈ E.extended.vO →
      E.extended.parameters.r t = (auj.schedule S N C).r j ∧
      E.extended.parameters.kappa t = (auj.schedule S N C).kappa j ∧
      E.extended.parameters.delta t ≤ (auj.schedule S N C).Delta j ∧
      E.extended.parameters.h t = (auj.schedule S N C).setup.selector.h
        (E.extended.parameters.delta t * E.extended.parameters.r t)
        (E.extended.parameters.delta t) := by
    intro j t ht htF
    have ht0 := E.extended.ao7 htF
    have aDT := bk3 j t ht ht0
    rw [E.a1T, hdelta t ht0]
    exact ⟨aDT.1, aDT.2.1, j8 j t ht ht0, aDT.2.2⟩
  have aPF : E.extended.n5 = S.n5 :=
    E.alW.trans
      (((Q.alW 0).symm.trans (Q.wCq 0)).trans
        S.brb)
  have bsQ : E.extended.aj5 = S.constants :=
    E.aZ0.trans
      ((Q.aZ0 0).symm.trans (Q.wCr 0))
  have volume := pnl S N C m13 F50 d hd chk E.extended
    aPF bsQ aGd aLl
    (fun j t hj ht => (bId j t hj ht).2.2.1)
  let V := Classical.choose volume
  let finite : jNr E.extended
      (ipR E.extended m13 aGd aLl) V :=
    Classical.choice (Classical.choose_spec volume)
  exact {
    extension := E
    azJ := by rw [htarget]; exact Q.wDe m13
    admissible := aGd
    a6U := a5O
    amQ := aLl
    canonical := ae8
    asd := aUG
    cBH := bId
    cRf := finite.cRf
    gEh := fun T _ => finite.gEh T }
end PoincareMT.M51.a0S
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T start : ℝ} {x : G.Point}
theorem yoz
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G)
    (E : acB G T x) (C : blj G T start x)
    (aa9 : Icc start T ⊆ I.domain)
    {a c : ℝ} (ha : 0 < a) (hc : c ^ 2 ≤ T - start) :
    UpperSemicontinuousOn (ba6 G T x C.barrier) (Icc a c) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qk (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  have hbound (b : ℝ) (hb : b ∈ Icc a c) : b ^ 2 ≤ T - start :=
    ((sq_le_sq₀ (ha.trans_le hb.1).le ((ha.trans_le hb.1).le.trans hb.2)).mpr hb.2).trans hc
  intro b hb d hd
  have hbpos := ha.trans_le hb.1
  by_cases aaD : ba6 G T x C.barrier b < C.barrier
  · obtain ⟨Z, hZ, _, hact⟩ := mad jo j5 LG E C
      hbpos (hbound b hb) aaD
    obtain ⟨U, hU, hZU, hsub⟩ := E.d8W (Z, b) hZ
    have ipl : ∀ᶠ s in 𝓝[Icc a c] b, (Z, s) ∈ U :=
      mem_nhdsWithin_of_mem_nhds
        ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (hU.mem_nhds hZU))
    have akt : ∀ᶠ s in 𝓝[Icc a c] b, (Z, s) ∈ E.domain := by
      filter_upwards [ipl, self_mem_nhdsWithin] with s hsU hs
      exact hsub ⟨hsU, (ha.trans_le hs.1).le,
        aa9 ⟨by linarith [hbound s hs], sub_le_self _ (sq_nonneg s)⟩⟩
    have hpair : Tendsto (fun s : ℝ => (Z, s)) (𝓝[Icc a c] b)
        (𝓝[E.domain ∩ {z | 0 < z.2}] (Z, b)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [akt, self_mem_nhdsWithin] with s hs hsI
      exact ⟨hs, ha.trans_le hsI.1⟩
    have hcont := (LG.exponential.dRW T x E).1.continuousOn
      (Z, b) ⟨hZ, hbpos⟩
    have aUe : ∀ᶠ s in 𝓝[Icc a c] b, E.action Z s < d :=
      (Filter.Tendsto.comp hcont hpair).eventually (Iio_mem_nhds (hact.le.trans_lt hd))
    filter_upwards [aUe, akt, self_mem_nhdsWithin] with s yoA p0f hs
    have hm := (drf jo j5 LG E C
      (ha.trans_le hs.1) (hbound s hs)).2.1
      (E.gamma Z s) (E.path Z s p0f (ha.trans_le hs.1))
    rw [← E.bPp Z s p0f (ha.trans_le hs.1)] at hm
    exact hm.trans_lt yoA
  · have heq : ba6 G T x C.barrier b = C.barrier :=
      le_antisymm (drf jo j5 LG E C hbpos (hbound b hb)).1
        (le_of_not_gt aaD)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (drf jo j5 LG E C
      (ha.trans_le hs.1) (hbound s hs)).1.trans_lt (heq ▸ hd)
theorem l0E
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G)
    (E : acB G T x) (C : blj G T start x)
    (aa9 : Icc start T ⊆ I.domain)
    {a c : ℝ} (ha : 0 < a) (hc : c ^ 2 ≤ T - start) :
    Ql (ba6 G T x C.barrier) (Icc a c) :=
  continuousOn_iff_lower_upperSemicontinuousOn.mpr
    ⟨yoB jo j5 LG E C aa9 ha hc,
      yoz jo j5 LG E C aa9 ha hc⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T start : ℝ} {x : G.Point}
theorem ykc
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G) (E : acB G T x)
    (C : blj G T start x) (aa9 : Icc start T ⊆ I.domain)
    (afe : ∀ a c : ℝ, 0 < a → c ^ 2 ≤ T - start →
      Ql (ba6 G T x C.barrier) (Icc a c))
    (hbound : ∀ b : ℝ, 0 < b → b ^ 2 ≤ T - start →
      ba6 G T x C.barrier b ≤ 3 * b)
    (a b : ℝ) (iA7 : Icc a b ⊆ Ico start T) :
    Qi {y : G.Point | y ∈ dd6 C ∧
      G.e9.rW y ∈ Icc a b ∧
      ∀ z ∈ dd6 C, G.e9.rW z = G.e9.rW y →
        aMx G T 0 (T - G.e9.rW y) x y ≤
          aMx G T 0 (T - G.e9.rW y) x z} := by
  by_cases hab : a ≤ b
  swap
  · have he : Icc a b = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hab)
    simp only [he, mem_empty_iff_false, false_and, and_false, ofPred_false, isCompact_empty]
  have l9q := iA7 ⟨le_rfl, hab⟩
  have pY5 := iA7 ⟨hab, le_rfl⟩
  let aS := Real.sqrt (T - b)
  let cS := Real.sqrt (T - a)
  have haS : 0 < aS := Real.sqrt_pos.mpr (sub_pos.mpr pY5.2)
  have yki : aS ^ 2 = T - b := Real.sq_sqrt (sub_nonneg.mpr pY5.2.le)
  have pY6 : cS ^ 2 = T - a := Real.sq_sqrt (sub_nonneg.mpr l9q.2.le)
  have ykj : cS ^ 2 ≤ T - start := by rw [pY6]; exact sub_le_sub_left l9q.1 T
  have gKf (s : ℝ) (hs : s ∈ Icc aS cS) :
      0 < s ∧ s ^ 2 ≤ T - start ∧ T - s ^ 2 ∈ Icc a b := by
    have agR := haS.trans_le hs.1
    have nW := (sq_le_sq₀ haS.le agR.le).mpr hs.1
    have tW := (sq_le_sq₀ agR.le (Real.sqrt_nonneg (T - a))).mpr hs.2
    rw [yki] at nW
    rw [pY6] at tW
    exact ⟨agR, tW.trans (sub_le_sub_left l9q.1 T), by constructor <;> linarith⟩
  let D := 3 * Real.sqrt (T - start)
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hDB : D < C.barrier := C.gKc
  have hvalue (s : ℝ) (hs : s ∈ Icc aS cS) :
      ba6 G T x C.barrier s ≤ D := by
    have bMN := gKf s hs
    apply (hbound s bMN.1 bMN.2.1).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
    exact (Real.le_sqrt bMN.1.le ((sq_nonneg s).trans bMN.2.1)).mpr bMN.2.1
  let metric := G.e9.q8.toRiemannianMetric
  let : Qk (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let J : Set (G.Horizontal x × ℝ) :=
    {z | z.2 ∈ Icc aS cS ∧ z ∈ E.domain ∧ E.action z.1 z.2 ≤ D}
  have hJ : Qi J := pY7 jo j5 LG E haS hD
    (fun s hs => aa9 (Ico_subset_Icc_self (iA7 (gKf s hs).2.2)))
    C.fny (fun Z s hs hZ afT =>
      l9r C E (gKf s hs).1 (gKf s hs).2.1 hZ
        (afT.trans_lt hDB))
  have hE : Ql (fun z : G.Horizontal x × ℝ => E.action z.1 z.2) J :=
    (LG.exponential.dRW T x E).1.continuousOn.mono
      (fun z hz => ⟨hz.2.1, haS.trans_le hz.1.1⟩)
  have hm : Ql (fun z : G.Horizontal x × ℝ => ba6 G T x C.barrier z.2) J :=
    (afe aS cS haS ykj).comp continuousOn_snd (fun _ hz => hz.1)
  let K : Set (G.Horizontal x × ℝ) :=
    {z ∈ J | E.action z.1 z.2 = ba6 G T x C.barrier z.2}
  have hK : Qi K := hJ.of_isClosed_subset (hJ.isClosed.isClosed_eq hE hm) (fun _ hz => hz.1)
  have himage : Qi ((fun z : G.Horizontal x × ℝ => E.gamma z.1 z.2) '' K) :=
    hK.image_of_continuousOn (E.fPN.mono (fun _ hz => hz.1.2.1))
  convert himage using 1
  ext y
  constructor
  · rintro ⟨hy, hyt, ai4⟩
    let s := Real.sqrt (T - G.e9.rW y)
    have hs : s ∈ Icc aS cS :=
      ⟨Real.sqrt_le_sqrt (sub_le_sub_left hyt.2 T), Real.sqrt_le_sqrt (sub_le_sub_left hyt.1 T)⟩
    have bMN := gKf s hs
    have htime : T - G.e9.rW y = s ^ 2 :=
      (Real.sq_sqrt (sub_nonneg.mpr (iA7 hyt).2.le)).symm
    have hyt' : G.e9.rW y = T - s ^ 2 := by rw [← htime]; ring
    have heq := (pY8 jo j5 LG E C bMN.1 bMN.2.1
      ((hvalue s hs).trans_lt hDB) hy hyt').mp ai4
    obtain ⟨p0, hp0⟩ : ∃ p0 : zH G T 0 (s ^ 2) x y,
        ag5 G p0 < C.barrier := by
      have hr := hy.2
      rw [htime] at hr
      exact hr
    obtain ⟨p, hp⟩ := iA6 j5 C (sq_pos_of_pos bMN.1) bMN.2.1 p0 hp0
    obtain ⟨Z, dVo, htrace, j6⟩ := gKe LG E p hp
    have hZ : (Z, s) ∈ E.domain := by simpa only [Real.sqrt_sq bMN.1.le] using dVo
    have afT : E.action Z s = ba6 G T x C.barrier s :=
      (jYA E bMN.1 p hZ htrace).1.trans
        ((k6.dol p hp).trans heq)
    refine ⟨(Z, s), ⟨⟨hs, hZ, afT.le.trans (hvalue s hs)⟩, afT⟩, ?_⟩
    simpa only [Real.sqrt_sq bMN.1.le] using j6
  · rintro ⟨z, hz, rfl⟩
    have bMN := gKf z.2 hz.1.1
    have lB := E.clock z.1 z.2 hz.1.2.1
    have htime : T - G.e9.rW (E.gamma z.1 z.2) = z.2 ^ 2 := by rw [lB]; ring
    let p := E.path z.1 z.2 hz.1.2.1 bMN.1
    have afT : ag5 G p = ba6 G T x C.barrier z.2 :=
      (E.bPp z.1 z.2 hz.1.2.1 bMN.1).symm.trans hz.2
    have hp : ajV p := fun q => afT.le.trans
      ((drf jo j5 LG E C bMN.1 bMN.2.1).2.1 _ q)
    have hy : E.gamma z.1 z.2 ∈ dd6 C := by
      refine ⟨by rw [lB]; exact iA7 bMN.2.2, ?_⟩
      rw [htime]
      exact ⟨p, afT.le.trans_lt ((hvalue z.2 hz.1.1).trans_lt hDB)⟩
    refine ⟨hy, by rw [lB]; exact bMN.2.2, ?_⟩
    apply (pY8 jo j5 LG E C bMN.1 bMN.2.1
      ((hvalue z.2 hz.1.1).trans_lt hDB) hy lB).mpr
    exact (k6.dol p hp).symm.trans afT
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
theorem jVT
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g) :
    N.scale ^ 2 * N.connection.aF N.center = 1 := by
  rw [N.aye, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg N.aiy.le, ← Real.sqrt_eq_rpow, inv_pow,
    Real.sq_sqrt N.aiy.le, inv_mul_cancel₀ N.aiy.ne']
theorem l4k {alpha : ℝ} (aal : 0 < alpha) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
        ∀ N : d9 g, N.epsilon ≤ l8 → ∀ x ∈ N.carrier,
          |N.scale ^ 2 * N.connection.aF x - 1| < alpha := by
  obtain ⟨l8, hpos, cQ, adh⟩ :=
    d9.eac.{u} aal
  refine ⟨l8, hpos, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N he x hx
  have hmap : N.cO (N.dD x) = x := by
    rw [← N.cO_eq
      ((N.dD x).1, ⟨(N.dD x).2,
        (N.aa3 x hx).2⟩)]
    exact congrArg Subtype.val (N.dD_right x hx)
  have h := (adh N N.connection he (N.dD x).1
    (N.aa3 x hx).2).1
  simpa only [hmap] using h
theorem pQ1 :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {F : uO.{u}} {t epsilon : ℝ},
        ∀ N : zS F t epsilon, epsilon ≤ l8 →
          ∀ x ∈ N.carrier,
            (F.connection t).aF N.center / 2 <
                (F.connection t).aF x ∧
              (F.connection t).aF x <
                2 * (F.connection t).aF N.center := by
  obtain ⟨l8, hpos, cQ, adh⟩ :=
    l4k.{u} (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨l8, hpos, cQ, ?_⟩
  intro F t epsilon N he x hx
  have kF : epsilon < 1 / 2 := he.trans_lt (cQ.trans_lt (by norm_num))
  have hbound := adh (atU N kF) he x hx
  have hnorm := jVT (atU N kF)
  change |N.scale ^ 2 * (F.connection t).aF x - 1| < 1 / 2 at hbound
  change N.scale ^ 2 * (F.connection t).aF N.center = 1 at hnorm
  have jg : 0 < N.scale ^ 2 := sq_pos_of_pos N.iO
  constructor
  · apply (mul_lt_mul_iff_right₀ jg).mp
    nlinarith [(abs_lt.mp hbound).1]
  · apply (mul_lt_mul_iff_right₀ jg).mp
    nlinarith [(abs_lt.mp hbound).2]
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.zS
theorem c06 {F : uO.{u}} {t epsilon : ℝ}
    (N : zS F t epsilon) : IsPreconnected N.carrier := by
  let : PreconnectedSpace (Set.Ioo (-epsilon⁻¹) epsilon⁻¹) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  let : Qm aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num))
  have heq : Set.range (fun z : axX epsilon => (N.coordinate z).val) = N.carrier := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (N.coordinate z).property
    · intro hx
      obtain ⟨z, hz⟩ := N.coordinate.surjective ⟨x, hx⟩
      exact ⟨z, congrArg Subtype.val hz⟩
  rw [← heq]
  exact isPreconnected_range (continuous_subtype_val.comp N.coordinate.continuous)
theorem pRw :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {F : uO.{u}} {t epsilon : ℝ}
        (N : zS F t epsilon), epsilon ≤ l8 →
        ∀ x ∈ N.carrier,
          (F.connection t).aF N.center / 2 <
            (F.connection t).aF x ∧
          (F.connection t).aF x <
            2 * (F.connection t).aF N.center := by
  obtain ⟨l8, hpos, cQ, adh⟩ :=
    d9.eac.{u} (α := 1 / 2) (by norm_num)
  refine ⟨l8, hpos, cQ, ?_⟩
  intro F t epsilon N he x hx
  have aSk : epsilon < 1 / 2 := lt_of_le_of_lt (he.trans cQ) (by norm_num)
  let S := N.atU aSk
  obtain ⟨z, hz⟩ := N.coordinate.surjective ⟨x, hx⟩
  have cIF : N.cO (z.1, (z.2 : ℝ)) = x :=
    (N.cO_eq z).symm.trans (congrArg Subtype.val hz)
  have hbound := (adh S (F.connection t) he z.1 z.2.property).1
  change |N.scale ^ 2 * (F.connection t).aF
    (N.cO (z.1, (z.2 : ℝ))) - 1| < 1 / 2 at hbound
  rw [cIF] at hbound
  have hnormal : N.scale ^ 2 * (F.connection t).aF N.center = 1 :=
    S.fkm
  have hs : 0 < N.scale ^ 2 := sq_pos_of_pos N.iO
  constructor
  · apply (mul_lt_mul_iff_right₀ hs).mp
    nlinarith only [hnormal, (abs_lt.mp hbound).1]
  · apply (mul_lt_mul_iff_right₀ hs).mp
    nlinarith only [hnormal, (abs_lt.mp hbound).2]
end PoincareMT.zS
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
theorem xZk :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g) (D : aO g), N.epsilon ≤ ε₀ →
        (1 / 2 : ℝ) * D.aF N.center ^ 2 ≤
          D.laplacian D.aF N.center + 2 * D.z6 N.center := by
  obtain ⟨ε₀, hε₀, cQ, adh⟩ :=
    xZl.{u} (α := 1 / 6) (by norm_num)
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N D hε
  have hcenter := N.aay
  rw [N.amF] at hcenter
  obtain ⟨⟨q, s⟩, ⟨_, hs⟩, hcenter⟩ := hcenter
  have hs0 : s = 0 := Set.mem_singleton_iff.mp hs
  subst s
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  obtain ⟨h, Dh, heq⟩ := N.gDp q hzero
  exact N.xZm D q hcenter Dh heq
    (abs_lt.mp (adh N hε q hzero Dh heq)).1.le
end PoincareMT.d9
namespace PoincareMT.bY
end PoincareMT.bY
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qg M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
omit [T2Space M] in
theorem x3D (N : nJ g)
    {p z : M} (hp : p ∈ N.core) {s : ℝ} (hs : 0 < s)
    (hz : z ∈ g.ball p (N.ajj p))
    (hscalar : (1 / 2 : ℝ) < s ^ 2 * N.connection.aF z) :
    N.ajj p < 2 * s := by
  have hr := N.aOC p hp
  have hball : g.ball p (N.ajj p) ⊆ N.carrier :=
    fun _ hx => N.aZP p hp (subset_closure hx)
  have hbdd : BddAbove (range (fun x : g.ball p (N.ajj p) =>
      N.connection.aF x)) := by
    apply N.jWE.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, hball x.property⟩, rfl⟩
  have hle : N.connection.aF z ≤ (N.ajj p)⁻¹ ^ 2 := by
    rw [← N.a28 p hp]
    exact le_csSup hbdd ⟨⟨z, hz⟩, rfl⟩
  have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg s)
  have hmul' := mul_lt_mul_of_pos_right (hscalar.trans_le hmul) (sq_pos_of_pos hr)
  have hcancel : s ^ 2 * (N.ajj p)⁻¹ ^ 2 * N.ajj p ^ 2 = s ^ 2 := by
    field_simp
  rw [hcancel] at hmul'
  nlinarith
theorem x3E (N : nJ g)
    (hscalar : ∀ z ∈ N.aa4,
      (1 / 2 : ℝ) < N.tZ.scale ^ 2 * N.connection.aF z)
    {p y : M} (hp : p ∈ N.core) (hy : y ∉ N.carrier) :
    ENNReal.ofReal (N.ajj p +
      (0.8 : ℝ) * N.tZ.scale * N.epsilon⁻¹) ≤ g.edist p y := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hs := N.tZ.iO
  have he := N.epsilon_pos
  have hr := N.aOC p hp
  have hinv : 200 ≤ N.epsilon⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ he).mpr
    linarith [N.aBZ]
  by_contra h
  have tO : Manifold.riemannianEDist (𝓡 3) p y <
      ENNReal.ofReal (N.ajj p +
        (0.8 : ℝ) * N.tZ.scale * N.epsilon⁻¹) := lt_of_not_ge h
  obtain ⟨γ, h0, h1, hγ, uj⟩ := Manifold.exists_lt_of_riemannianEDist_lt tO
  have hconn : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hγ.continuousOn
  obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := N.izB hconn
    ⟨p, ⟨0, by simp, h0⟩, hp⟩
    ⟨y, ⟨1, by simp, h1⟩, fun hc => hy (N.a3e hc)⟩
  have hright : ENNReal.ofReal ((0.9 : ℝ) * N.tZ.scale * N.epsilon⁻¹) ≤
      Manifold.pathELength (𝓡 3) γ t 1 :=
    (N.l5q hz hy).trans
      (Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc_left ht.1)) rfl h1 ht.2)
  by_cases aYy : γ t ∈ g.ball p (N.ajj p)
  · have cQ := N.x3D hp hs aYy (hscalar _ hz)
    have hnum : N.ajj p + (0.8 : ℝ) * N.tZ.scale * N.epsilon⁻¹ ≤
        (0.9 : ℝ) * N.tZ.scale * N.epsilon⁻¹ := by
      have hm := mul_le_mul_of_nonneg_left hinv hs.le
      nlinarith
    exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal hnum).trans
      (hright.trans (Manifold.pathELength_mono ht.1 le_rfl)))) uj
  · have hleft : ENNReal.ofReal (N.ajj p) ≤
        Manifold.pathELength (𝓡 3) γ 0 t :=
      (le_of_not_gt aYy).trans
        (Manifold.riemannianEDist_le_pathELength
          (hγ.mono (Icc_subset_Icc_right ht.2)) h0 rfl ht.1)
    have adr : ENNReal.ofReal ((0.8 : ℝ) * N.tZ.scale * N.epsilon⁻¹) ≤
        Manifold.pathELength (𝓡 3) γ t 1 := by
      apply (ENNReal.ofReal_le_ofReal ?_).trans hright
      have hnonneg : 0 ≤ N.tZ.scale * N.epsilon⁻¹ := by positivity
      nlinarith
    have ajC := (add_le_add hleft adr).trans_eq (Manifold.pathELength_add ht.1 ht.2)
    rw [← ENNReal.ofReal_add hr.le (by positivity)] at ajC
    exact (not_lt_of_ge ajC) uj
theorem l5r :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qg M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
      ∀ N : nJ g, N.epsilon ≤ ε₀ →
      ∀ p ∈ N.core, ∀ y ∉ N.carrier,
        ENNReal.ofReal (N.ajj p +
          (0.8 : ℝ) * N.tZ.scale * N.epsilon⁻¹) ≤ g.edist p y := by
  obtain ⟨ε₀, hε₀, cQ, adh⟩ :=
    d9.eac.{u} (α := 1 / 2) (by norm_num)
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N hε p hp y hy
  apply N.x3E ?_ hp hy
  intro z hz
  obtain ⟨w, hw, rfl⟩ := N.tZ.amF ▸ (N.ar5 ▸ hz)
  have ara : w.2 = 0 := hw.2
  have x3F : w.2 ∈ Ioo (-N.tZ.epsilon⁻¹) N.tZ.epsilon⁻¹ := by
    rw [ara]
    exact ⟨neg_neg_of_pos (inv_pos.mpr N.tZ.epsilon_pos),
      inv_pos.mpr N.tZ.epsilon_pos⟩
  have hb := (adh N.tZ N.connection
    (N.aA0.trans_le hε) w.1 x3F).1
  linarith [(abs_lt.mp hb).1]
noncomputable def fZk : ℝ :=
  Classical.choose l5r.{u}
theorem x3G : 0 < fZk.{u} :=
  (Classical.choose_spec l5r.{u}).1
theorem x3H (N : nJ g)
    (hε : N.epsilon ≤ fZk.{u})
    {p y : M} (hp : p ∈ N.core) (hy : y ∉ N.carrier) :
    ENNReal.ofReal (N.ajj p +
      (0.8 : ℝ) * N.tZ.scale * N.epsilon⁻¹) ≤ g.edist p y :=
  (Classical.choose_spec l5r.{u}).2.2 N hε p hp y hy
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bmS
private theorem x6I
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (m : ℕ) (hm : m ≤ ⌊δ⁻¹⌋₊) :
    ∃ η : ℝ, 0 < η ∧ ∀ (B₀ B₁ : abl),
      acF δ 0 B₀ → akJ δ B₁ →
      (∀ z : e8, z.2 ∈ Ioo (-δ⁻¹) δ⁻¹ →
        ∀ j, j ≤ m → ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh B₁
                (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
              vh B₀
                (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)‖ ≤ η) →
      ∀ z : e8, z.2 ∈ Ioo (-δ⁻¹) δ⁻¹ →
        ah1 0 B₁ m z ≤ (3 * ε ^ 2 + δ ^ 2) / 4 := by
  obtain ⟨C, hC, hCb⟩ := gCU
    (J := Icc (-δ⁻¹) δ⁻¹) isCompact_Icc m
  have o8 : 0 < ε ^ 2 - δ ^ 2 := by nlinarith
  let θ := (ε ^ 2 - δ ^ 2) / (2 * δ ^ 2)
  have hθ : 0 < θ := div_pos o8 (by positivity)
  have eqA : θ * (2 * δ ^ 2) = ε ^ 2 - δ ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  let η := Real.sqrt (θ * (ε ^ 2 - δ ^ 2) / (4 * ((1 + θ) * C + 1)))
  have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
  have boi : η ^ 2 = θ * (ε ^ 2 - δ ^ 2) / (4 * ((1 + θ) * C + 1)) :=
    Real.sq_sqrt (by positivity)
  have b8W : (4 * ((1 + θ) * C + 1)) * η ^ 2 = θ * (ε ^ 2 - δ ^ 2) := by
    rw [boi, mul_div_cancel₀ _ (by positivity)]
  refine ⟨η, hη, ?_⟩
  intro B₀ B₁ lZ hsmooth nQ z hz
  have zL : ah1 0 (cJc 0 B₁ B₀) m z ≤
      C * η ^ 2 := by
    apply hCb 0 (by constructor <;> norm_num) _ z ⟨hz.1.le, hz.2.le⟩ η hη.le
    · intro a b
      simp only [dDm]
      have hp : (0, z.2) ∈ (chartAt (Qa ℝ (Fin 2)) z.1).target ×ˢ
          Ioo (-δ⁻¹) δ⁻¹ := by
        rw [bfL]
        exact ⟨mem_univ _, hz⟩
      have hn := ((chartAt (Qa ℝ (Fin 2)) z.1).open_target.prod
        isOpen_Ioo).mem_nhds hp
      exact ((hsmooth z.1 a b).contDiffAt hn).sub ((lZ.1 z.1 a b).contDiffAt hn)
    · simpa only [dDm] using nQ z hz
  have abE : ah1 0 B₀ m z ≤ δ ^ 2 := by
    obtain ⟨_, bound, hb, hbound⟩ := lZ
    exact (aEd.dDj (by norm_num) B₀ z hm).trans
      ((hbound z hz).trans hb.le)
  have aqO := fjZ (by norm_num : (0 : ℝ) < 1)
    B₁ B₀ hsmooth lZ.1 m z hz hθ
  have hbound := aqO.trans (add_le_add
    (mul_le_mul_of_nonneg_left abE (by positivity))
    (mul_le_mul_of_nonneg_left zL (by positivity)))
  apply (mul_le_mul_iff_right₀ hθ).mp
  have jKt : 0 ≤ η ^ 2 := sq_nonneg _
  nlinarith
end PoincareMT.bmS
namespace PoincareMT.zX
open adY
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qc E M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x6J
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : IsCompact A)
    {ε l u : ℝ} (hεpos : 0 < ε) (hε : ε ≤ 1 / 200) (hl : 0 < l) (hu : 0 < u) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t ∈ Ico s T, ∀ N : d9 ((H.am8 g9).metric t),
        N.epsilon = ε → N.carrier ⊆ A →
        l ≤ N.connection.aF N.center →
        N.connection.aF N.center ≤ u →
        0 < ((H.am8 g9).connection T).aF N.center ∧
        let B : abl := fun z v w =>
          ((H.am8 g9).connection T).aF N.center *
            oP ((H.am8 g9).metric T) N.cO z v w
        akJ ε B ∧
          ∃ bound : ℝ, bound < (2 * ε) ^ 2 ∧
            ∀ z : e8, z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ →
              ah1 0 B ⌊(2 * ε)⁻¹⌋₊ z ≤ bound := by
  have aaj : ε ≤ 2 * ε := by linarith
  let m := ⌊(2 * ε)⁻¹⌋₊
  have hm : m ≤ ⌊ε⁻¹⌋₊ := Nat.floor_mono
    ((inv_le_inv₀ (mul_pos (by norm_num) hεpos) hεpos).2 aaj)
  obtain ⟨η, hη, a2B⟩ := bmS.x6I
    hεpos (show ε < 2 * ε by linarith) m hm
  obtain ⟨C, hC, hcoeff⟩ := l5M m
  obtain ⟨s, hs, hsT, cQ⟩ := H.pTX
    g9 hA hε hl hu m hm (div_pos hη hC)
  refine ⟨s, hs, hsT, ?_⟩
  intro t ht N hNε hNA hql hqu
  obtain ⟨hQ, nQ⟩ := cQ t ht N hNε hNA hql hqu
  let Q := ((H.am8 g9).connection T).aF N.center
  let q := N.connection.aF N.center
  let B₁ : abl := fun z v w => Q *
    oP ((H.am8 g9).metric T) N.cO z v w
  let B₀ : abl := fun z v w => q *
    oP ((H.am8 g9).metric t) N.cO z v w
  have hpow : N.scale⁻¹ ^ 2 = q := by
    rw [N.aye, neg_div, Real.rpow_neg N.aiy.le, inv_inv,
      ← Real.rpow_natCast, ← Real.rpow_mul N.aiy.le]
    norm_num [q]
  have lZ : acF ε 0 B₀ := by
    simpa only [B₀, q, hpow, hNε] using N.aj0.close
  have hsmooth : akJ ε B₁ := by
    apply eSg
    simpa only [hNε] using N.acz
  refine ⟨hQ, hsmooth, 13 * ε ^ 2 / 4, ?_, ?_⟩
  · nlinarith [sq_pos_of_pos hεpos]
  · have kL := a2B B₀ B₁ lZ hsmooth ?_
    · intro z hz
      convert kL z hz using 1
      ring
    intro z hz j hj a b
    have a9M : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      simpa only [hNε] using hz
    let f := aku N z.1 z.2
    let gT := ((H.am8 g9).metric T).c7 f
    let gt := ((H.am8 g9).metric t).c7 f
    have hf := a9g N z.1 z.2 (bmU N a9M)
    have hgT := ((H.am8 g9).metric T).aii hf
    have hgt := ((H.am8 g9).metric t).aii hf
    have hlocal : (fun p : E => amj B₁ z.1 z.2 p -
        amj B₀ z.1 z.2 p) =ᶠ[𝓝 0] fun p => Q • gT p - q • gt p := by
      filter_upwards [(bjo N z.2).mem_nhds
        (bmU N a9M)] with p hp
      rw [fof, fof,
        gJk _ N.acz _ _ hp,
        gJk _ N.acz _ _ hp]
      rfl
    have hdiff : ContDiffAt ℝ ∞ (fun p : E => amj B₁ z.1 z.2 p -
        amj B₀ z.1 z.2 p) 0 :=
      ((hgT.const_smul Q).sub (hgt.const_smul q)).congr_of_eventuallyEq hlocal
    have hjs : ∀ k ≤ m, ‖iteratedFDeriv ℝ k (fun p : E =>
        amj B₁ z.1 z.2 p - amj B₀ z.1 z.2 p) 0‖ ≤ η / C := by
      intro k hk
      rw [(hlocal.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
      exact nQ z a9M k hk
    have hh := hcoeff B₁ B₀ z.1 z.2 hdiff (η / C) (div_pos hη hC).le hjs j hj a b
    simpa only [mul_div_cancel₀ _ hC.ne'] using hh
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x5a
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qi A)
    {ε δ l u : ℝ} (hεpos : 0 < ε) (hε : ε ≤ 1 / 200)
    (hεδ : 2 * ε ≤ δ) (aqE : δ < 1 / 2) (hl : 0 < l) (hu : 0 < u)
    (x₀ : H.aej g9) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t (ht : t ∈ Ico H.reference.kQ T), s ≤ t →
        ∀ N : d9 (F.metric t), N.epsilon = ε →
          H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
          l ≤ N.connection.aF N.center →
          N.connection.aF N.center ≤ u →
          ∃ N' : d9 (H.awp g9),
            N'.epsilon = δ ∧ N'.connection = H.agV g9 ∧
            (N'.center : M) = H.reference.inverse t ht N.center ∧
            N'.scale = ((H.agV g9).aF N'.center) ^ (-1 / 2 : ℝ) ∧
            N'.cO = aho.chX (H.aej g9) x₀ ∘
              H.reference.inverse t ht ∘ N.cO ∧
            N'.dD = N.dD ∘ H.cnV g9 ht ∧
            N'.lK = H.aWF g9 t ht N.lK ∧
            N'.carrier = H.aWF g9 t ht (N.region (-δ⁻¹) δ⁻¹) ∧
            ∀ a b : ℝ, N'.region a b = H.aWF g9 t ht
              (N.region (-δ⁻¹) δ⁻¹ ∩ N.region a b) := by
  obtain ⟨s, hs, hsT, mK⟩ :=
    H.x6E g9 hA hεpos hε hl hu
  refine ⟨s, hs, hsT, ?_⟩
  intro t ht hst N hNε hNA hql hqu
  have w7 : MapsTo (H.reference.inverse t ht) N.carrier H.reference.anV := by
    intro y hy
    obtain ⟨x, _, hx⟩ := hNA (mem_image_of_mem _ hy)
    exact hx ▸ x.property
  let K := H.fod g9 ht N x₀ w7
  have hKA : K.carrier ⊆ A := H.dq0 g9 t ht N.carrier hNA
  have hKe : K.epsilon = ε := (H.x6B g9 ht N x₀ w7).trans hNε
  have hKq := H.pTv g9 ht N x₀ w7
  have hKl : l ≤ K.connection.aF K.center := by simpa only [K, hKq] using hql
  have hKu : K.connection.aF K.center ≤ u := by simpa only [K, hKq] using hqu
  obtain ⟨hQ, lZ⟩ := mK t ⟨hst, ht.2⟩ K hKe hKA hKl hKu
  have hQT : 0 < (H.agV g9).aF K.center := by
    simpa only [H.ec6] using hQ
  have eQs : acF δ 0 (fun z v w =>
      (H.agV g9).aF K.center *
        oP (H.awp g9) K.cO z v w) := by
    apply aFB.Positive.jKb
      (by positivity : 0 < 2 * ε) hεδ (by norm_num : (0 : ℝ) < 1)
    simpa only [H.ec6, H.jWv] using lZ
  have aaj : K.epsilon ≤ δ := by rw [hKe]; linarith
  let L := K.dkL (H.awp g9) (H.agV g9)
    aaj aqE hQT eQs
  refine ⟨L, rfl, rfl, H.pTY g9 ht N x₀ w7,
    rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact (K.pTZ (H.awp g9) (H.agV g9)
      aaj aqE hQT eQs).trans (H.x6D g9 ht N x₀ w7 _ _)
  · intro a b
    rw [K.x6F (H.awp g9) (H.agV g9)
      aaj aqE hQT eQs]
    rfl
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.d9
theorem pSd :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qg M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ N P : d9 g, N.epsilon ≤ ε₀ → P.epsilon ≤ 1 / 200 →
          P.center ∈ N.carrier →
          ∀ q : aZ,
            N.cO (q, (N.dD P.center).2) ∈ P.carrier := by
  obtain ⟨ε₀, hε₀, cQ, kq⟩ :=
    eac.{u} (α := 1 / 2) (by norm_num)
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hN hP hcenter q
  let z := N.dD P.center
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 P.center hcenter).2
  have jU : N.cO (z.1, z.2) = P.center := by
    rw [Prod.eta, N.aif hcenter]
  have hscalar : |N.scale ^ 2 * N.connection.aF P.center - 1| < 1 / 2 := by
    simpa only [jU] using (kq N N.connection hN z.1 hz).1
  have hnormal := P.fkn N.connection
  have jg : N.scale ≤ 2 * P.scale := by
    have hu := mul_le_mul_of_nonneg_left (abs_lt.mp hscalar).2.le (sq_nonneg P.scale)
    have hid : P.scale ^ 2 * (N.scale ^ 2 * N.connection.aF P.center - 1) =
        N.scale ^ 2 - P.scale ^ 2 := by
      calc
        _ = N.scale ^ 2 * (P.scale ^ 2 * N.connection.aF P.center) -
            P.scale ^ 2 := by ring
        _ = _ := by rw [hnormal, mul_one]
    rw [hid] at hu
    nlinarith [N.iO, P.iO]
  have yT : Real.sqrt (1 + N.epsilon) * Real.sqrt 2 ≤ 2 := by
    have hsq : (Real.sqrt (1 + N.epsilon) * Real.sqrt 2) ^ 2 =
        (1 + N.epsilon) * 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [N.epsilon_pos]),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [N.aiJ]
  have hdiam : g.edist P.center (N.cO (q, z.2)) ≤
      ENNReal.ofReal ((4 * Real.pi) * P.scale) := by
    have hh := N.eQk z.1 q hz
    rw [jU] at hh
    apply hh.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      N.scale * Real.sqrt (1 + N.epsilon) * Real.sqrt 2 * Real.pi ≤
          (2 * Real.pi) * N.scale := by
        nlinarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left yT N.iO.le) Real.pi_pos.le]
      _ ≤ (4 * Real.pi) * P.scale := by
        nlinarith [mul_le_mul_of_nonneg_left jg (by positivity : 0 ≤ 2 * Real.pi)]
  by_contra hout
  have clJ := (P.aDr P.center).mp P.aay
  have izo : P.center ∈ P.region (-P.epsilon⁻¹ / 2) (P.epsilon⁻¹ / 2) := by
    refine ⟨clJ.1, ?_, ?_⟩ <;> rw [clJ.2]
    · simpa only [neg_div] using neg_neg_of_pos (half_pos (inv_pos.mpr P.epsilon_pos))
    · exact half_pos (inv_pos.mpr P.epsilon_pos)
  have jG := P.l4V izo hout
  have fTi := P.iO
  have hreal : P.scale * P.epsilon⁻¹ / 4 ≤ (4 * Real.pi) * P.scale :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (jG.trans hdiam)
  have hinv : (200 : ℝ) ≤ P.epsilon⁻¹ := by
    have hi := one_div_le_one_div_of_le P.epsilon_pos hP
    norm_num at hi
    simpa only [one_div] using hi
  have abo := mul_le_mul_of_nonneg_left hinv P.iO.le
  have hpi := mul_lt_mul_of_pos_right Real.pi_lt_four P.iO
  nlinarith [P.iO]
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.av6
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T} {K : aRs E}
theorem x0j (e : av6 K) (n : ℕ)
    (kZ : ∀ D : Set ℝ, Qi D →
      Qi ((E.extended.connection T).aF ⁻¹' D))
    (H : avV (E.extended.metric T))
    (hX : H.X = Subtype.val '' e.tail n)
    (R : fhY (E.extended.metric T) H.X)
    (hR : l4F (E.extended.metric T) H R) :
    ∃ m : ℕ, n ≤ m ∧
      ∃ iG : auu (E.extended.metric T) (Subtype.val '' e.tail m),
        iG.epsilon = H.epsilon := by
  cases R with
  | cRN kind as9 azi component union_eq aCA =>
      exact (e.ec3 n component.compact
        (hX ▸ aCA)).elim
  | cRO certificate kind component aCA =>
      exact (e.ec3 n certificate.compact
        (hX ▸ aCA)).elim
  | dCc cap aCA =>
      exact (e.ec3 n
        (cap.fZb (E.extended.connection T) kZ)
        ((hX ▸ aCA).trans subset_closure)).elim
  | fibration fibration =>
      exact (e.ec3 n fibration.compact
        (hX ▸ fibration.aCA)).elim
  | iG iG =>
      exact ⟨n, le_rfl, { iG with aCA := hX ▸ iG.aCA }, hR⟩
  | dRQ certificate aCA =>
      obtain ⟨k, hk⟩ := e.jWp kZ certificate.cap
      let m := max n k
      have hsub : Subtype.val '' e.tail m ⊆ certificate.iG.carrier := by
        rintro x ⟨y, hy, rfl⟩
        have hyn : y ∈ e.tail n := e.nested (le_max_left n k) hy
        have hmem : (y : (E.extended.slice T).carrier) ∈ certificate.carrier :=
          aCA (hX ▸ ⟨y, hyn, rfl⟩)
        rw [certificate.aCZ_union] at hmem
        rcases hmem with hcap | ajU
        · exact (Set.disjoint_left.mp (hk m (le_max_right n k)) ⟨y, hy, rfl⟩ hcap).elim
        · exact ajU
      exact ⟨m, le_max_left n k, { certificate.iG with aCA := hsub }, hR.2.1⟩
theorem x0h (e : av6 K)
    (A : aKf.{u})
    {epsilon C B : ℝ} (hepsilon : 0 < epsilon) (hC : 0 < C)
    (hle : epsilon ≤ A.l8)
    (jG : ∃ L : ℝ, ∀ x, L ≤ (E.extended.connection T).aF x)
    (kZ : ∀ D : Set ℝ, Qi D →
      Qi ((E.extended.connection T).aF ⁻¹' D))
    (ae8 : ∀ x : (E.extended.slice T).carrier,
      B < (E.extended.connection T).aF x →
        aRg (F := E.extended) T x epsilon C) :
    ∃ n : ℕ,
      ∃ iG : auu (E.extended.metric T) (Subtype.val '' e.tail n),
        iG.epsilon = epsilon := by
  obtain ⟨n, H, hX, he, _⟩ := e.xZ1 hepsilon hC A.dn2
    A.b2j hle jG kZ ae8
  obtain ⟨D⟩ := A.a21 (E.extended.metric T) H (he ▸ hle)
  obtain ⟨m, _, iG, ajU⟩ :=
    e.x0j n kZ H hX D.region D.compatible
  exact ⟨m, iG, ajU.trans he⟩
end PoincareMT.av6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem jLo {α : ℝ} (hα : 0 < α) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g) (D : aO g), N.epsilon ≤ ε₀ →
      ∀ x ∈ closure N.carrier, |N.scale ^ 2 * D.aF x - 1| ≤ α := by
  obtain ⟨ε₀, hε₀, cQ, adh⟩ := eac.{u} hα
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N D hε x hx
  have hinterior (y : M) (hy : y ∈ N.carrier) :
      |N.scale ^ 2 * D.aF y - 1| ≤ α := by
    have hs := (N.aa3 y hy).2
    have h := (adh N D hε (N.dD y).1 hs).1.le
    simpa only [Prod.eta, N.aif hy] using h
  exact le_on_closure hinterior
    (((continuous_const.mul D.ayr).sub continuous_const).abs.continuousOn)
    continuous_const.continuousOn hx
theorem rWM :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N N' : d9 g), N.epsilon ≤ ε₀ →
      N'.center ∈ closure N.carrier →
      (0.99 : ℝ) * N.scale ≤ N'.scale ∧ N'.scale ≤ (1.01 : ℝ) * N.scale := by
  obtain ⟨ε₀, hε₀, cQ, adh⟩ :=
    jLo.{u} (α := 1 / 100) (by norm_num)
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hε hcenter
  have hscalar := abs_le.mp (adh N N.connection hε N'.center hcenter)
  have hnormal := N'.fkn N.connection
  have hprod : N'.scale ^ 2 *
      (N.scale ^ 2 * N.connection.aF N'.center) = N.scale ^ 2 := by
    calc
      _ = N.scale ^ 2 * (N'.scale ^ 2 * N.connection.aF N'.center) := by ring
      _ = N.scale ^ 2 := by rw [hnormal, mul_one]
  have jG : (99 / 100 : ℝ) * N'.scale ^ 2 ≤ N.scale ^ 2 := by
    have h := mul_le_mul_of_nonneg_left
      (show (99 / 100 : ℝ) ≤ N.scale ^ 2 * N.connection.aF N'.center by
        linarith [hscalar.1]) (sq_nonneg N'.scale)
    rw [hprod] at h
    nlinarith
  have j4 : N.scale ^ 2 ≤ (101 / 100 : ℝ) * N'.scale ^ 2 := by
    have h := mul_le_mul_of_nonneg_left
      (show N.scale ^ 2 * N.connection.aF N'.center ≤ (101 / 100 : ℝ) by
        linarith [hscalar.2]) (sq_nonneg N'.scale)
    rw [hprod] at h
    nlinarith
  constructor
  · apply (sq_le_sq₀ (mul_nonneg (by norm_num) N.iO.le) N'.iO.le).mp
    nlinarith [sq_nonneg N'.scale]
  · apply (sq_le_sq₀ N'.iO.le (mul_nonneg (by norm_num) N.iO.le)).mp
    nlinarith [sq_nonneg N'.scale]
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem adeA
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C : bnP g) {r t : ℝ}
    (hr : -C.epsilon⁻¹ < r) (hrt : r < t)
    (ht : t < C.epsilon⁻¹) :
    let U : TopologicalSpace.Opens M :=
      ⟨C.carrier, C.rO⟩
    let V : TopologicalSpace.Opens M :=
      ⟨interior (C.carrier \ C.region t C.epsilon⁻¹),
        isOpen_interior⟩
    ∃ (tau : OpenPartialHomeomorph ℝ ℝ)
      (F : Diffeomorph (𝓡 3) (𝓡 3) U V ∞),
      tau.source = Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ ∧
      tau.target = Ioo (-C.epsilon⁻¹) t ∧
      ContDiffOn ℝ ∞ (tau : ℝ → ℝ) tau.source ∧
      ContDiffOn ℝ ∞ tau.symm tau.target ∧
      StrictMonoOn (tau : ℝ → ℝ) tau.source ∧
      EqOn (tau : ℝ → ℝ) id (Ioc (-C.epsilon⁻¹) r) ∧
      EqOn (tau.symm : ℝ → ℝ) id (Ioc (-C.epsilon⁻¹) r) ∧
      (∀ x : U, x.val ∈ C.vQ ∪
          C.region (-C.epsilon⁻¹) r → (F x).val = x.val) ∧
      (∀ y : V, y.val ∈ C.vQ ∪
          C.region (-C.epsilon⁻¹) r → (F.symm y).val = y.val) ∧
      (∀ (q : aZ) (s : ℝ) (x : U),
        s ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ →
        x.val = C.cO (q, s) →
        (F x).val = C.cO (q, tau s)) ∧
      (∀ (q : aZ) (s : ℝ) (y : V),
        s ∈ Ioo (-C.epsilon⁻¹) t →
        y.val = C.cO (q, s) →
        (F.symm y).val = C.cO (q, tau.symm s)) := by
  classical
  let U : TopologicalSpace.Opens M := ⟨C.carrier, C.rO⟩
  let N := C
  let L := C.epsilon⁻¹
  let V : TopologicalSpace.Opens M :=
    ⟨interior (C.carrier \ N.region t L), isOpen_interior⟩
  let W (s : ℝ) := C.vQ ∪ N.region (-L) s
  change -L < r at hr
  change t < L at ht
  obtain ⟨tau, hts, htt, htf, hti, htm, g1a, rSr⟩ :=
    Real.rQI hr (hrt.trans ht) hrt
  have hWr : IsOpen (W r) :=
    (C.bNQ ⟨hr, hrt.trans ht⟩).2.1
  have hV : (V : Set M) = W t :=
    (C.bNQ ⟨hr.trans hrt, ht⟩).2.2.2.1
  have lP : C.vQ = C.carrier \ N.aB4.target := C.al8
  have hWsub (s : ℝ) : W s ⊆ C.carrier := by
    rintro x (hx | hx)
    · exact (lP ▸ hx).1
    · exact C.b8n hx.1
  have asj : (V : Set M) ⊆ C.carrier := hV ▸ hWsub t
  have ju {x : M} (hx : x ∈ N.aB4.target) :
      (N.dD x).2 ∈ Ioo (-L) L := by
    exact (N.aa3 x hx).2
  have g1i {s : ℝ} {x : M} (hx : x ∈ W s) (hxN : x ∈ N.aB4.target) :
      (N.dD x).2 ∈ Ioo (-L) s := by
    rcases hx with hx | hx
    · exact False.elim ((lP ▸ hx).2 hxN)
    · exact hx.2
  have hmap {z : aZ × ℝ} (hz : z.2 ∈ Ioo (-L) L) :
      N.cO z ∈ N.aB4.target := by
    apply N.acj
    exact ⟨mem_univ _, hz⟩
  have hinv {z : aZ × ℝ} (hz : z.2 ∈ Ioo (-L) L) :
      N.dD (N.cO z) = z :=
    N.aon z hz
  have yI {s : ℝ} (hs : s ∈ Ioo (-L) L) : tau s ∈ Ioo (-L) t :=
    htt ▸ tau.map_source (hts.symm ▸ hs)
  have aEm {s : ℝ} (hs : s ∈ Ioo (-L) t) : tau.symm s ∈ Ioo (-L) L :=
    hts ▸ tau.map_target (htt.symm ▸ hs)
  let f : M → M := fun x => if x ∈ N.aB4.target then
    N.cO ((N.dD x).1, tau (N.dD x).2) else x
  let k : M → M := fun x => if x ∈ N.aB4.target then
    N.cO ((N.dD x).1, tau.symm (N.dD x).2) else x
  have hfN {x : M} (hx : x ∈ N.aB4.target) :
      f x = N.cO ((N.dD x).1,
        tau (N.dD x).2) := if_pos hx
  have hkN {x : M} (hx : x ∈ N.aB4.target) :
      k x = N.cO ((N.dD x).1,
        tau.symm (N.dD x).2) := if_pos hx
  have bpa {x : M} (hx : x ∉ N.aB4.target) : f x = x := if_neg hx
  have fub {x : M} (hx : x ∉ N.aB4.target) : k x = x := if_neg hx
  have hfmem {x : M} (hx : x ∈ C.carrier) : f x ∈ (V : Set M) := by
    rw [hV]
    by_cases hxN : x ∈ N.aB4.target
    · rw [hfN hxN]
      have hs := yI (ju hxN)
      have hsL : tau (N.dD x).2 ∈ Ioo (-L) L :=
        ⟨hs.1, hs.2.trans ht⟩
      refine Or.inr ⟨hmap hsL, ?_⟩
      rw [hinv hsL]
      exact hs
    · rw [bpa hxN]
      exact Or.inl (lP.symm ▸ ⟨hx, hxN⟩)
  have hkmem {x : M} (hx : x ∈ (V : Set M)) : k x ∈ C.carrier := by
    by_cases hxN : x ∈ N.aB4.target
    · rw [hkN hxN]
      exact C.b8n (hmap (aEm (g1i (hV ▸ hx) hxN)))
    · rw [fub hxN]
      exact asj hx
  have hleft (x : M) : k (f x) = x := by
    by_cases hxN : x ∈ N.aB4.target
    · have hs := yI (ju hxN)
      have hsL : tau (N.dD x).2 ∈ Ioo (-L) L :=
        ⟨hs.1, hs.2.trans ht⟩
      rw [hfN hxN, hkN (hmap hsL), hinv hsL]
      dsimp only
      rw [tau.left_inv (hts.symm ▸ ju hxN)]
      exact N.an7 hxN
    · rw [bpa hxN, fub hxN]
  have hright {x : M} (hx : x ∈ (V : Set M)) : f (k x) = x := by
    by_cases hxN : x ∈ N.aB4.target
    · have hs := g1i (hV ▸ hx) hxN
      have hsL := aEm hs
      rw [hkN hxN, hfN (hmap hsL), hinv hsL]
      dsimp only
      rw [tau.right_inv (htt.symm ▸ hs)]
      exact N.an7 hxN
    · rw [fub hxN, bpa hxN]
  have byU {x : M} (hx : x ∈ W r) : f x = x := by
    by_cases hxN : x ∈ N.aB4.target
    · have hs := g1i hx hxN
      rw [hfN hxN, g1a ⟨hs.1, hs.2.le⟩]
      exact N.an7 hxN
    · exact bpa hxN
  have bML {x : M} (hx : x ∈ W r) : k x = x := by
    by_cases hxN : x ∈ N.aB4.target
    · have hs := g1i hx hxN
      rw [hkN hxN, rSr ⟨hs.1, hs.2.le⟩]
      exact N.an7 hxN
    · exact fub hxN
  let F0 : U → V := fun x => ⟨f x.val, hfmem x.property⟩
  let G0 : V → U := fun x => ⟨k x.val, hkmem x.property⟩
  have hcover (D : TopologicalSpace.Opens M) (hD : (D : Set M) ⊆ C.carrier) :
      (Subtype.val : D → M) ⁻¹' W r ∪
        (Subtype.val : D → M) ⁻¹' N.aB4.target = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hxN : x.val ∈ N.aB4.target
    · exact Or.inr hxN
    · exact Or.inl (Or.inl (lP.symm ▸ ⟨hD x.property, hxN⟩))
  have ihR : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : U => f x.val) := by
    have hi : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : U => N.dD x.val)
        ((Subtype.val : U → M) ⁻¹' N.aB4.target) :=
      N.afX.comp contMDiff_subtype_val.contMDiffOn (fun _ hx => hx)
    have kB : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞
        (fun x : U => tau (N.dD x.val).2)
        ((Subtype.val : U → M) ⁻¹' N.aB4.target) :=
      htf.contMDiffOn.comp (contMDiff_snd.comp_contMDiffOn hi)
        (fun _ hx => hts.symm ▸ ju hx)
    have hpair := (contMDiff_fst.comp_contMDiffOn hi).prodMk kB
    have ach : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x : U => f x.val)
        ((Subtype.val : U → M) ⁻¹' N.aB4.target) := by
      apply (N.acz.comp hpair ?_).congr (fun _ hx => hfN hx)
      intro x hx
      have hs := yI (ju hx)
      change ((N.dD x.val).1, tau (N.dD x.val).2) ∈
        univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
      exact ⟨mem_univ _, hs.1, hs.2.trans ht⟩
    exact contMDiff_of_contMDiffOn_union_of_isOpen
      (contMDiff_subtype_val.contMDiffOn.congr (fun _ hx => byU hx)) ach
      (hcover U Subset.rfl) (hWr.preimage continuous_subtype_val)
      (N.aB4.open_target.preimage continuous_subtype_val)
  have adgA : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : V => k x.val) := by
    have hi : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : V => N.dD x.val)
        ((Subtype.val : V → M) ⁻¹' N.aB4.target) :=
      N.afX.comp contMDiff_subtype_val.contMDiffOn (fun _ hx => hx)
    have kB : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞
        (fun x : V => tau.symm (N.dD x.val).2)
        ((Subtype.val : V → M) ⁻¹' N.aB4.target) :=
      hti.contMDiffOn.comp (contMDiff_snd.comp_contMDiffOn hi)
        (fun x hx => htt.symm ▸ g1i (hV ▸ x.property) hx)
    have hpair := (contMDiff_fst.comp_contMDiffOn hi).prodMk kB
    have ach : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x : V => k x.val)
        ((Subtype.val : V → M) ⁻¹' N.aB4.target) := by
      apply (N.acz.comp hpair ?_).congr (fun _ hx => hkN hx)
      intro x hx
      change ((N.dD x.val).1, tau.symm (N.dD x.val).2) ∈
        univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
      exact ⟨mem_univ _, aEm (g1i (hV ▸ x.property) hx)⟩
    exact contMDiff_of_contMDiffOn_union_of_isOpen
      (contMDiff_subtype_val.contMDiffOn.congr (fun _ hx => bML hx)) ach
      (hcover V asj) (hWr.preimage continuous_subtype_val)
      (N.aB4.open_target.preimage continuous_subtype_val)
  let F : Diffeomorph (𝓡 3) (𝓡 3) U V ∞ :=
    { toFun := F0
      invFun := G0
      left_inv := fun x => Subtype.ext (hleft x.val)
      right_inv := fun x => Subtype.ext (hright x.property)
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff V F0).mp ihR
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U G0).mp adgA }
  refine ⟨tau, F, hts, htt, htf, hti, htm, g1a, rSr,
    fun _ hx => byU hx, fun _ hx => bML hx, ?_, ?_⟩
  · intro q s x hs hx
    change f x.val = _
    rw [hx, hfN (hmap hs), hinv hs]
  · intro q s y hs hy
    change k y.val = _
    have hsL : s ∈ Ioo (-L) L := ⟨hs.1, hs.2.trans ht⟩
    rw [hy, hkN (hmap hsL), hinv hsL]
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem addf
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C : bnP g) :
    let U : TopologicalSpace.Opens M :=
      { carrier := C.carrier, is_open' := C.rO }
    ∃ e : OpenPartialHomeomorph e8 U,
      e.source = univ ×ˢ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ ∧
      e.target = (Subtype.val : U → M) ⁻¹' C.aB4.target ∧
      (∀ z ∈ e.source, (e z).val = C.cO z) ∧
      (∀ x : U, e.symm x = C.dD x.val) ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target ∧
      (∀ d ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹,
        e.aJZ C.epsilon⁻¹ d =
          (Subtype.val : U → M) ⁻¹' (C.region d C.epsilon⁻¹)) ∧
      (∀ d ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹,
        IsCompact (e.aJZ C.epsilon⁻¹ d)ᶜ) := by
  classical
  let U : TopologicalSpace.Opens M :=
    { carrier := C.carrier, is_open' := C.rO }
  change ∃ e : OpenPartialHomeomorph e8 U, _
  have hU : Nonempty U := ⟨⟨C.fzJ.nonempty.choose,
    C.fzJ.nonempty.choose_spec⟩⟩
  let f := C.aMz.symm
  let r : OpenPartialHomeomorph U e8 := f.subtypeRestr hU
  let e : OpenPartialHomeomorph e8 U := r.symm
  have hsource : e.source = univ ×ˢ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ := by
    change (f.subtypeRestr hU).target = _
    rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target]
    rw [U.openPartialHomeomorphSubtypeCoe_target]
    ext z
    change (z ∈ C.aB4.source ∧ C.cO z ∈ C.carrier) ↔ _
    rw [C.c6o]
    exact ⟨fun hz => hz.1,
      fun hz => ⟨hz, C.b8n (C.acj hz)⟩⟩
  have htarget : e.target = (Subtype.val : U → M) ⁻¹' C.aB4.target := by
    change (f.subtypeRestr hU).source = _
    exact f.subtypeRestr_source hU
  have yI : ∀ z ∈ e.source, (e z).val = C.cO z := by
    intro z hz
    exact f.subtypeRestr_symm_apply hU hz
  have yQ : ∀ x : U, e.symm x = C.dD x.val :=
    fun _ => rfl
  have he : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e e.source := by
    have hmap : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        C.cO e.source := by
      rw [hsource]
      exact C.acz
    have hcomp : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (Subtype.val ∘ e) e.source := hmap.congr yI
    intro z hz
    exact (ContMDiffWithinAt.subtypeVal_comp_iff U e e.source z).mp (hcomp z hz)
  have hei : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target := by
    have hinc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → M) e.target :=
      contMDiff_subtype_val.contMDiffOn
    have hmaps : MapsTo (Subtype.val : U → M) e.target C.aB4.target := by
      intro x hx
      simpa only [htarget, mem_preimage] using hx
    exact C.afX.comp hinc hmaps
  have htail : ∀ d ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹,
      e.aJZ C.epsilon⁻¹ d =
        (Subtype.val : U → M) ⁻¹' (C.region d C.epsilon⁻¹) := by
    intro d hd
    ext x
    rw [e.ggm hsource hd.1 x, htarget, yQ]
    rfl
  refine ⟨e, hsource, htarget, yI, yQ, he, hei, htail, ?_⟩
  intro d hd
  have himage : (Subtype.val : U → M) '' (e.aJZ C.epsilon⁻¹ d)ᶜ =
      C.carrier \ C.region d C.epsilon⁻¹ := by
    rw [htail d hd]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  apply Subtype.isCompact_iff.mpr
  rw [himage]
  exact C.cFu hd
theorem addg
    (hS : ca5) (hD : cgn)
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C : bnP g) (ayi : C.aqJ = bkU.euclidean)
    {v : ℝ} (hv : v ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹) :
    let U : TopologicalSpace.Opens M :=
      { carrier := C.carrier, is_open' := C.rO }
    ∃ (dQ : Diffeomorph (𝓡 3) (𝓡 3) U E3 ∞)
      (A : E3 ≃ₗᵢ[ℝ] E3) (r0 : ℝ) (sigma : OpenPartialHomeomorph ℝ ℝ),
      0 < r0 ∧ sigma.source = Ioo v C.epsilon⁻¹ ∧ sigma.target = Ioi r0 ∧
      ContDiffOn ℝ ∞ (sigma : ℝ → ℝ) sigma.source ∧
      ContDiffOn ℝ ∞ sigma.symm sigma.target ∧
      StrictMonoOn (sigma : ℝ → ℝ) sigma.source ∧
      (∀ s ∈ sigma.source, 0 < deriv (sigma : ℝ → ℝ) s) ∧
      (∀ (q : aZ) (s : ℝ) (x : U),
        s ∈ Ioo v C.epsilon⁻¹ →
        x.val = C.cO (q, s) →
        dQ x = sigma s • (azv A q).val) := by
  classical
  let U : TopologicalSpace.Opens M :=
    { carrier := C.carrier, is_open' := C.rO }
  change ∃ (dQ : Diffeomorph (𝓡 3) (𝓡 3) U E3 ∞), _
  let R := C.aIN
  let : TopologicalSpace R.model := R.az6
  let : ChartedSpace E3 R.model := R.aEV
  let : IsManifold (𝓡 3) ∞ R.model := R.aKT
  obtain ⟨F, _, _⟩ := rQ7 U R
  have hstd : Nonempty (Diffeomorph (𝓡 3) (𝓡 3) R.model E3 ∞) := by
    have h := R.aZO
    split at h
    · exact h
    · simp_all only [reduceCtorEq]
  obtain ⟨D0⟩ := hstd
  let a3D := F.trans D0
  obtain ⟨e, hsource, _, yI, _, he, hei, _, j6⟩ :=
    addf C
  let c := (-C.epsilon⁻¹ + v) / 2
  let η := (v + C.epsilon⁻¹) / 2
  have hc : c ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ := by
    dsimp only [c]
    constructor <;> linarith [hv.1, hv.2]
  have hη : 0 < η := by
    dsimp only [η]
    linarith [hv.1]
  have hcv : c + η = v := by dsimp only [c, η]; ring
  have hcb : c + η < C.epsilon⁻¹ := by rw [hcv]; exact hv.2
  obtain ⟨dQ, A, r0, sigma, hr0, hsrc, aKg, hs, hsi, hmono, hderiv, oA⟩ :=
    addh hS hD a3D e hsource he hei j6 hc hη hcb
  rw [hcv] at hsrc oA
  refine ⟨dQ, A, r0, sigma, hr0, hsrc, aKg, hs, hsi, hmono, hderiv, ?_⟩
  intro q s x hs hx
  have hzs : (q, s) ∈ e.source := by
    rw [hsource]
    exact ⟨mem_univ _, hv.1.trans hs.1, hs.2⟩
  have hex : e (q, s) = x := Subtype.ext ((yI (q, s) hzs).trans hx.symm)
  simpa only [hex] using oA q s hs
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem ade7
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C : bnP g)
    (P : PoincareMT.ata
      M C.puncture C.carrier) :
    let H := C.epsilon⁻¹
    let Omega : Set e8 := univ ×ˢ Ioo (-H) H
    ∃ (p0 : vG) (F : e8 → vG),
      (Quotient.mk' p0 : akp) = C.puncture ∧
      MapsTo F Omega (aAL C.puncture) ∧
      EqOn (P.cover ∘ F) C.cO Omega ∧
      IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F Omega ∧
      InjOn F Omega ∧
      Disjoint (F '' Omega) ((fun z => -F z) '' Omega) ∧
      ∀ s ∈ Ioo (-H) H,
        let T : Set vG := F '' (univ ×ˢ Ioo s H)
        let Sigma : Set vG := F '' (univ ×ˢ ({s} : Set ℝ))
        let B : Set vG := T ∪ {p0}
        IsOpen B ∧ IsConnected B ∧ IsCompact (closure B) ∧
        closure B = B ∪ Sigma ∧ interior (closure B) = B ∧
        frontier (closure B) = Sigma ∧
        Disjoint (closure B)
          ((fun x : vG => -x) '' closure B) ∧
        aAL C.puncture ∩
            P.cover ⁻¹' (C.carrier \ C.region s H) =
          (B ∪ (fun x : vG => -x) '' B)ᶜ := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let N := C
  let H := C.epsilon⁻¹
  let Omega : Set e8 := univ ×ˢ Ioo (-H) H
  let D := aAL C.puncture
  have hH : 0 < H := inv_pos.mpr C.epsilon_pos
  have hzero : (0 : ℝ) ∈ Ioo (-H) H := ⟨neg_lt_zero.mpr hH, hH⟩
  have aoV : Omega = N.acG := rfl
  have blh : N.aB4.source = N.acG := N.c6o
  have rRV : IsOpen Omega := isOpen_univ.prod isOpen_Ioo
  let n : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 M ∞ :=
    { toPartialEquiv := N.aB4.toPartialEquiv
      open_source := N.aB4.open_source
      open_target := N.aB4.open_target
      contMDiffOn_toFun := N.ggn
      contMDiffOn_invFun := N.ggo }
  have i6p : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      N.cO Omega := by
    intro z
    refine ⟨n, ?_, fun _ _ => rfl⟩
    change z.val ∈ N.aB4.source
    rw [blh, ← aoV]
    exact z.property
  have kF5 : InjOn N.cO Omega := by
    rw [aoV, ← blh]
    exact N.aB4.injOn
  have rRW : MapsTo N.cO Omega C.carrier :=
    fun _ hz => C.b8n (N.acj (aoV ▸ hz))
  let q0 := (N.dD N.bYY).1
  have ade8 : N.cO (q0, 0) ∈ C.carrier :=
    rRW (show (q0, 0) ∈ Omega from ⟨mem_univ _, hzero⟩)
  obtain ⟨x0, hx0, np7⟩ := P.image_eq.symm.subset ade8
  obtain ⟨F, _, hFD, hFc, cDt, awv, _, _, _, _, bt9, _⟩ :=
    ata.rRU P
      N.cO hzero i6p kF5 rRW q0 x0 hx0 np7
  have hcover {z : e8} (hz : z ∈ Omega) :
      P.cover (F z) = N.cO z := hFc hz
  let bpJ : vG ≃ₜ vG :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := neg_neg
      right_inv := neg_neg
      continuous_toFun := continuous_neg
      continuous_invFun := continuous_neg }
  have bS9 (A : Set vG) (x : vG) :
      x ∈ bpJ '' A ↔ -x ∈ A := by
    constructor
    · rintro ⟨y, hy, hxy⟩
      change -y = x at hxy
      simpa only [← hxy, neg_neg] using hy
    · intro hx
      exact ⟨-x, hx, neg_neg x⟩
  have np8 : Disjoint (F '' Omega) (bpJ '' (F '' Omega)) := by
    rw [disjoint_left] at bt9 ⊢
    rintro x hx ⟨y, ⟨z, hz, rfl⟩, heq⟩
    exact bt9 hx ⟨z, hz, heq⟩
  have rRX : F '' Omega ⊆ D := image_subset_iff.mpr hFD
  have eUL (A : Set e8) (hA : IsOpen A) (hAO : A ⊆ Omega) :
      IsOpen (F '' A) := by
    have hlocal : IsLocalHomeomorph (fun z : Omega => F z.val) := by
      apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      exact cDt.isLocalHomeomorphOn.comp
        rRV.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        (fun z _ => z.property)
    have heq : (fun z : Omega => F z.val) '' (Subtype.val ⁻¹' A) = F '' A := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.val, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hAO hz⟩, hz, rfl⟩
    rw [← heq]
    exact hlocal.isOpenMap _ (hA.preimage continuous_subtype_val)
  have aRc := eUL Omega rRV Subset.rfl
  have nom := bpJ.isOpenMap _ aRc
  have rRY {x : vG} (hx : x ∈ bpJ '' (F '' Omega)) :
      x ∉ closure (F '' Omega) := by
    intro hc
    obtain ⟨y, bTc, hyF⟩ := mem_closure_iff.mp hc _ nom hx
    exact disjoint_left.mp np8 hyF bTc
  let T (s : ℝ) := F '' (univ ×ˢ Ioo s H)
  let Sigma (s : ℝ) := F '' (univ ×ˢ ({s} : Set ℝ))
  let K (s : ℝ) := C.carrier \ N.region s H
  let g1f (s : ℝ) := D ∩ P.cover ⁻¹' K s
  have ekP {s : ℝ} (hs : -H < s) : univ ×ˢ Ioo s H ⊆ Omega :=
    fun _ hz => ⟨mem_univ _, hs.trans hz.2.1, hz.2.2⟩
  have bfc {s : ℝ} (hs : -H < s) : T s ⊆ F '' Omega := image_mono (ekP hs)
  have ade9 {s : ℝ} (hs : s ∈ Ioo (-H) H) : Sigma s ⊆ F '' Omega := by
    apply image_mono
    rintro ⟨q, r⟩ ⟨_, hr⟩
    have hr' : r = s := hr
    subst r
    exact ⟨mem_univ _, hs⟩
  have b9L {s : ℝ} (hs : -H < s) : IsOpen (T s) :=
    eUL _ (isOpen_univ.prod isOpen_Ioo) (ekP hs)
  have gfM {s : ℝ} (hs : s ∈ Ioo (-H) H) : IsConnected (T s) :=
    (isConnected_univ.prod (isConnected_Ioo hs.2)).image F
      (cDt.contMDiffOn.continuousOn.mono (ekP hs.1))
  have rRZ {s t : ℝ} (hst : s ≤ t) : T t ⊆ T s := by
    apply image_mono
    exact fun _ hz => ⟨mem_univ _, hst.trans_lt hz.2.1, hz.2.2⟩
  have e0e {s : ℝ} (hs : -H < s) : Disjoint (T s) (bpJ '' T s) :=
    np8.mono (bfc hs) (image_mono (bfc hs))
  have np9 {s : ℝ} (hs : s ∈ Ioo (-H) H) :
      N.cO '' (univ ×ˢ Ioo s H) = N.region s H := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have hzo := aoV ▸ ekP hs.1 hz
      exact ⟨N.acj hzo, by
        simpa only [N.aib hzo, mem_Ioo] using hz.2⟩
    · intro x hx
      exact ⟨N.dD x, ⟨mem_univ _, hx.2⟩,
        N.aif hx.1⟩
  have i6E {s : ℝ} (hs : s ∈ Ioo (-H) H) :
      D ∩ P.cover ⁻¹' N.region s H = T s ∪ bpJ '' T s := by
    ext x
    constructor
    · rintro ⟨hxD, hx⟩
      obtain ⟨z, hz, hzx⟩ := (np9 hs).symm ▸ hx
      have hzo := ekP hs.1 hz
      have hc : P.cover x = P.cover (F z) := hzx.symm.trans (hFc hzo).symm
      rcases (P.fibers x (F z) hxD (hFD hzo)).mp hc with h | h
      · exact Or.inl ⟨z, hz, h.symm⟩
      · exact Or.inr ⟨F z, ⟨z, hz, rfl⟩, h.symm⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨y, ⟨z, hz, rfl⟩, rfl⟩)
      · refine ⟨hFD (ekP hs.1 hz), ?_⟩
        change P.cover (F z) ∈ N.region s H
        rw [hcover (ekP hs.1 hz)]
        exact (np9 hs).subset ⟨z, hz, rfl⟩
      · refine ⟨(dKR _ _).mpr (hFD (ekP hs.1 hz)), ?_⟩
        change P.cover (-F z) ∈ N.region s H
        rw [ata.d07 P (hFD (ekP hs.1 hz)),
          hcover (ekP hs.1 hz)]
        exact (np9 hs).subset ⟨z, hz, rfl⟩
  have hKcompact {s : ℝ} (hs : s ∈ Ioo (-H) H) : IsCompact (g1f s) := by
    have hK := C.cFu hs
    have hsub : K s ⊆ range (Subtype.val : C.carrier → M) := by
      rw [Subtype.range_coe]
      exact sdiff_subset
    have hKs : IsCompact ((Subtype.val : C.carrier → M) ⁻¹' K s) :=
      IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK hsub
    have hc :=
      (ata.kxc P).isCompact_preimage hKs
    have heq : Subtype.val '' (ata.a0h P ⁻¹'
        ((Subtype.val : C.carrier → M) ⁻¹' K s)) = g1f s := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.property, hz⟩
      · rintro ⟨hxD, hxK⟩
        exact ⟨⟨x, hxD⟩, hxK, rfl⟩
    rw [← heq]
    exact hc.image continuous_subtype_val
  have asY {s : ℝ} (hs : s ∈ Ioo (-H) H) {x : vG}
      (hxD : x ∈ D) (hxK : x ∉ g1f s) : x ∈ T s ∪ bpJ '' T s := by
    apply (i6E hs).subset
    refine ⟨hxD, ?_⟩
    by_contra hx
    exact hxK ⟨hxD, ata.g1c P hxD, hx⟩
  have bQN (p : vG) (W : Set vG)
      (hW : IsOpen W) (hpW : p ∈ W) :
      ∃ A : Set vG, IsOpen A ∧ p ∈ A ∧ A ⊆ W ∧ -p ∉ A ∧
        IsConnected (A \ {p}) ∧ p ∈ closure (A \ {p}) := by
    let e := aK0 (-p)
    have htarget : e.target = univ := c36 (-p)
    have bZ3 : Continuous e.symm := by
      apply continuousOn_univ.mp
      simpa only [htarget] using e.continuousOn_symm
    have as4 : e.symm 0 = p := by
      simpa only [neg_neg] using iJT (-p)
    have hinj : Function.Injective e.symm := by
      intro x y hxy
      exact e.symm.injOn
        (by change x ∈ e.target; rw [htarget]; trivial)
        (by change y ∈ e.target; rw [htarget]; trivial) hxy
    have h0W : (0 : E3) ∈ e.symm ⁻¹' W := by
      change e.symm 0 ∈ W
      rw [as4]
      exact hpW
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp (hW.preimage bZ3) 0 h0W
    let A := e.symm '' Metric.ball (0 : E3) r
    let Q : Set E3 := {x | 0 < ‖x‖ ∧ ‖x‖ < r}
    have hQ : IsConnected Q :=
      (rQ2 (by rw [← Module.finrank_eq_rank]; norm_num)
        (show (0 : ℝ) ≤ 0 from le_rfl) hr).isConnected
    have hAopen : IsOpen A := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (by rw [e.symm_source, htarget]; exact subset_univ _)
    have hpA : p ∈ A := ⟨0, Metric.mem_ball_self hr, as4⟩
    have hAW : A ⊆ W := by
      rintro _ ⟨x, hx, rfl⟩
      exact hrW hx
    have bW3 : -p ∉ A := by
      rintro ⟨x, hx, heq⟩
      have hm := e.map_target (htarget.symm ▸ mem_univ x)
      rw [show e.source = {-p}ᶜ from cUG (-p), heq] at hm
      exact hm (mem_singleton _)
    have bHC : A \ {p} = e.symm '' Q := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hyp⟩
        refine ⟨y, ⟨?_, by simpa only [Metric.mem_ball, dist_zero_right] using hy⟩, rfl⟩
        apply norm_pos_iff.mpr
        intro hy0
        exact hyp (by simp only [hy0, as4, mem_singleton_iff])
      · rintro ⟨y, hy, rfl⟩
        refine ⟨⟨y, by simpa only [Metric.mem_ball, dist_zero_right] using hy.2, rfl⟩, ?_⟩
        intro hep
        have hy0 := hinj ((mem_singleton_iff.mp hep).trans as4.symm)
        exact hy.1.ne' (by rw [hy0, norm_zero])
    have h0Q : (0 : E3) ∈ closure Q := by
      have hc : Continuous (fun t : ℝ => t • (q0 : E3)) := continuous_id.smul continuous_const
      have ht : (0 : ℝ) ∈ closure (Ioo 0 r) := by
        rw [closure_Ioo hr.ne]
        exact ⟨le_rfl, hr.le⟩
      have him : (fun t : ℝ => t • (q0 : E3)) '' Ioo 0 r ⊆ Q := by
        rintro _ ⟨t, ht, rfl⟩
        change 0 < ‖t • (q0 : E3)‖ ∧ ‖t • (q0 : E3)‖ < r
        rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp q0.property,
          mul_one, abs_of_pos ht.1]
        exact ht
      simpa only [zero_smul] using
        closure_mono him (hc.continuousAt.continuousWithinAt.mem_closure_image ht)
    refine ⟨A, hAopen, hpA, hAW, bW3, ?_, ?_⟩
    · rw [bHC]
      exact hQ.image e.symm bZ3.continuousOn
    · rw [bHC, ← as4]
      exact bZ3.continuousAt.continuousWithinAt.mem_closure_image h0Q
  obtain ⟨r0, hr0⟩ := Quotient.mk'_surjective C.puncture
  have hr0D : r0 ∉ D := fun h => h hr0
  obtain ⟨A0, hA0, gv2, f8y, adfb, gmZ, _⟩ :=
    bQN r0 (g1f 0)ᶜ (hKcompact hzero).isClosed.isOpen_compl
      (fun h => hr0D h.1)
  have adfc : A0 \ {r0} ⊆ T 0 ∪ bpJ '' T 0 := by
    intro x hx
    apply asY hzero _ (f8y hx.1)
    rw [show D = ({r0, -r0} : Set vG)ᶜ from
      i6q r0 hr0]
    intro hp
    rcases hp with hp | hp
    · exact hx.2 hp
    · exact adfb (mem_singleton_iff.mp hp ▸ hx.1)
  have hbase : ∃ p0 : vG, Quotient.mk' p0 = C.puncture ∧
      ∃ A : Set vG, IsOpen A ∧ p0 ∈ A ∧ A \ {p0} ⊆ T 0 := by
    rcases gmZ.isPreconnected.subset_or_subset (b9L hzero.1)
      (bpJ.isOpenMap _ (b9L hzero.1)) (e0e hzero.1) adfc with h | h
    · exact ⟨r0, hr0, A0, hA0, gv2, h⟩
    · refine ⟨-r0, (nqa r0).trans hr0,
        bpJ '' A0, bpJ.isOpenMap _ hA0, ⟨r0, gv2, rfl⟩, ?_⟩
      rintro x ⟨⟨y, hy, rfl⟩, hne⟩
      have hyr : y ≠ r0 := by
        intro heq
        exact hne (by simp only [heq, mem_singleton_iff]; rfl)
      exact (bS9 (T 0) y).mp (h ⟨hy, hyr⟩)
  obtain ⟨p0, hp0, A0, nok, adfd, rR0⟩ := hbase
  have kxd : p0 ∉ D := fun h => h hp0
  have nqb : -p0 ∉ D :=
    fun h => kxd ((dKR _ _).mp h)
  have dmw : D = ({p0, -p0} : Set vG)ᶜ :=
    i6q p0 hp0
  have rR1 : Disjoint (F '' Omega ∪ {p0}) (bpJ '' (F '' Omega ∪ {p0})) := by
    rw [disjoint_left]
    rintro x (hx | hx) ⟨y, hy | hy, heq⟩
    · exact disjoint_left.mp np8 hx ⟨y, hy, heq⟩
    · subst y
      change -p0 = x at heq
      exact nqb (heq.symm ▸ rRX hx)
    · subst x
      change -y = p0 at heq
      have hy' : y = -p0 := by simpa only [neg_neg] using congrArg Neg.neg heq
      exact nqb (hy' ▸ rRX hy)
    · subst x
      subst y
      exact ne_neg_of_mem_unit_sphere ℝ p0 heq.symm
  have czN {s : ℝ} (hs : s ∈ Ioo (-H) H) :
      IsOpen (T s ∪ {p0}) ∧ p0 ∈ closure (T s) := by
    obtain ⟨A, hA, hpA, hAW, bW3, hAc, a4g⟩ :=
      bQN p0 (A0 ∩ (g1f s)ᶜ)
        (nok.inter (hKcompact hs).isClosed.isOpen_compl)
        ⟨adfd, fun h => kxd h.1⟩
    have hAT : A \ {p0} ⊆ T s := by
      by_cases hs0 : s ≤ 0
      · exact fun x hx => rRZ hs0 (rR0 ⟨(hAW hx.1).1, hx.2⟩)
      · have hpart : A \ {p0} ⊆ T s ∪ bpJ '' T s := by
          intro x hx
          apply asY hs _ (hAW hx.1).2
          rw [dmw]
          intro hp
          rcases hp with hp | hp
          · exact hx.2 hp
          · exact bW3 (mem_singleton_iff.mp hp ▸ hx.1)
        rcases hAc.isPreconnected.subset_or_subset (b9L hs.1)
          (bpJ.isOpenMap _ (b9L hs.1)) (e0e hs.1) hpart with h | h
        · exact h
        · obtain ⟨x, hx⟩ := hAc.nonempty
          have hxT := rR0 ⟨(hAW hx.1).1, hx.2⟩
          have hxN := image_mono (rRZ (le_of_not_ge hs0)) (h hx)
          exact False.elim (disjoint_left.mp (e0e hzero.1) hxT hxN)
    have heq : T s ∪ {p0} = T s ∪ A := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact Or.inl hx
        · exact Or.inr ((mem_singleton_iff.mp hx).symm ▸ hpA)
      · rintro (hx | hx)
        · exact Or.inl hx
        · by_cases hxp : x = p0
          · exact Or.inr hxp
          · exact Or.inl (hAT ⟨hx, hxp⟩)
    exact ⟨heq.symm ▸ (b9L hs.1).union hA, closure_mono hAT a4g⟩
  have adfe {s : ℝ} (hs : s ∈ Ioo (-H) H) : Sigma s ⊆ closure (T s) := by
    rintro _ ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
    have ht' : t = s := ht
    subst t
    have hcl : (q, s) ∈ closure (univ ×ˢ Ioo s H) := by
      rw [closure_prod_eq, closure_univ, closure_Ioo hs.2.ne]
      exact ⟨mem_univ _, le_rfl, hs.2.le⟩
    have hcont := (cDt ⟨(q, s), mem_univ _, hs⟩).contMDiffAt.continuousAt
    exact hcont.continuousWithinAt.mem_closure_image hcl
  have adff {s : ℝ} (hs : s ∈ Ioo (-H) H) {x : vG}
      (hxD : x ∈ D) (an3 : x ∈ closure (T s)) : x ∈ T s ∪ Sigma s := by
    have hcont := (P.aHq ⟨x, hxD⟩).contMDiffAt.continuousAt
    have bci : P.cover x ∈ closure (P.cover '' T s) :=
      hcont.continuousWithinAt.mem_closure_image an3
    have adfg : P.cover x ∉ interior (K s) := by
      apply closure_minimal (t := (interior (K s))ᶜ) _ isOpen_interior.isClosed_compl bci
      rintro _ ⟨y, hy, rfl⟩ hi
      have hreg := ((i6E hs).symm.subset (Or.inl hy)).2
      exact (interior_subset hi).2 hreg
    by_cases htail : P.cover x ∈ N.region s H
    · rcases (i6E hs).subset ⟨hxD, htail⟩ with h | h
      · exact Or.inl h
      · exact False.elim (rRY (image_mono (bfc hs.1) h)
          (closure_mono (bfc hs.1) an3))
    · have j8 : P.cover x ∈ K s :=
        ⟨ata.g1c P hxD, htail⟩
      obtain ⟨_, _, _, _, _, cW, _⟩ := C.bNQ hs
      have sO : P.cover x ∈ N.cO '' (univ ×ˢ ({s} : Set ℝ)) := by
        rw [← cW, frontier, (C.cFu hs).isClosed.closure_eq]
        exact ⟨j8, adfg⟩
      obtain ⟨z, hz, hzx⟩ := sO
      have hzo : z ∈ Omega := by
        exact ⟨mem_univ _, (mem_singleton_iff.mp hz.2).symm ▸ hs⟩
      have hc : P.cover x = P.cover (F z) := hzx.symm.trans (hFc hzo).symm
      rcases (P.fibers x (F z) hxD (hFD hzo)).mp hc with h | h
      · exact Or.inr ⟨z, hz, h.symm⟩
      · exact False.elim (rRY ⟨F z, ⟨z, hzo, rfl⟩, h.symm⟩
          (closure_mono (bfc hs.1) an3))
  refine ⟨p0, F, hp0, hFD, hFc, cDt, awv, bt9, ?_⟩
  intro s hs
  change IsOpen (T s ∪ {p0}) ∧ IsConnected (T s ∪ {p0}) ∧
    IsCompact (closure (T s ∪ {p0})) ∧
    closure (T s ∪ {p0}) = (T s ∪ {p0}) ∪ Sigma s ∧
    interior (closure (T s ∪ {p0})) = T s ∪ {p0} ∧
    frontier (closure (T s ∪ {p0})) = Sigma s ∧
    Disjoint (closure (T s ∪ {p0})) (bpJ '' closure (T s ∪ {p0})) ∧
    g1f s = ((T s ∪ {p0}) ∪ bpJ '' (T s ∪ {p0}))ᶜ
  let B := T s ∪ {p0}
  obtain ⟨hBopen, a4g⟩ := czN hs
  have hBsub : B ⊆ F '' Omega ∪ {p0} := union_subset_union (bfc hs.1) Subset.rfl
  have avM : Disjoint B (bpJ '' B) := rR1.mono hBsub (image_mono hBsub)
  have adfh {x : vG} (hx : x ∈ bpJ '' B) : x ∉ closure B := by
    intro hcl
    obtain ⟨y, bTc, hyB⟩ := mem_closure_iff.mp hcl _ (bpJ.isOpenMap _ hBopen) hx
    exact disjoint_left.mp avM hyB bTc
  have hclosure : closure B = B ∪ Sigma s := by
    apply Subset.antisymm
    · intro x hx
      rw [show closure B = closure (T s) ∪ {p0} by
        simp only [B, closure_union, isClosed_singleton.closure_eq]] at hx
      rcases hx with hx | hx
      · by_cases hxD : x ∈ D
        · exact (adff hs hxD hx).elim (fun h => Or.inl (Or.inl h)) Or.inr
        · have hp : x ∈ ({p0, -p0} : Set vG) := by
            simpa only [dmw, mem_compl_iff, not_not] using hxD
          rcases hp with hp | hp
          · exact Or.inl (Or.inr hp)
          · have hxneg : x ∈ bpJ '' B :=
              ⟨p0, Or.inr rfl, (mem_singleton_iff.mp hp).symm⟩
            exact False.elim (adfh hxneg (closure_mono subset_union_left hx))
      · exact Or.inl (Or.inr hx)
    · rintro _ (hx | hx)
      · exact subset_closure hx
      · exact closure_mono subset_union_left (adfe hs hx)
  have rR2 : Sigma s ⊆ (interior (closure B))ᶜ := by
    intro x hx
    change x ∈ F '' (univ ×ˢ ({s} : Set ℝ)) at hx
    obtain ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩ := hx
    have ht' : t = s := ht
    subst t
    have hbelow : F '' (univ ×ˢ Ioo (-H) s) ⊆ (closure B)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ hcl
      have hzo : z ∈ Omega := ⟨mem_univ _, hz.2.1, hz.2.2.trans hs.2⟩
      rw [hclosure] at hcl
      rcases hcl with (⟨w, hw, heq⟩ | hp) | ⟨w, hw, heq⟩
      · have hzw := awv (ekP hs.1 hw) hzo heq
        have hh := congrArg Prod.snd hzw
        exact (not_lt_of_gt hz.2.2) (hh ▸ hw.2.1)
      · exact kxd (mem_singleton_iff.mp hp ▸ hFD hzo)
      · have hwo : w ∈ Omega := ⟨mem_univ _, (mem_singleton_iff.mp hw.2).symm ▸ hs⟩
        have hzw := awv hwo hzo heq
        have hh := congrArg Prod.snd hzw
        exact hz.2.2.ne (hh.symm.trans (mem_singleton_iff.mp hw.2))
    have hcl : (q, s) ∈ closure (univ ×ˢ Ioo (-H) s) := by
      rw [closure_prod_eq, closure_univ, closure_Ioo hs.1.ne]
      exact ⟨mem_univ _, hs.1.le, le_rfl⟩
    have hcont := (cDt ⟨(q, s), mem_univ _, hs⟩).contMDiffAt.continuousAt
    have hout := closure_mono hbelow (hcont.continuousWithinAt.mem_closure_image hcl)
    simpa only [closure_compl] using hout
  have hinterior : interior (closure B) = B := by
    apply Subset.antisymm
    · intro x hx
      rcases hclosure ▸ interior_subset hx with hxB | hxS
      · exact hxB
      · exact False.elim (rR2 hxS hx)
    · exact hBopen.subset_interior_iff.mpr subset_closure
  have afW : frontier (closure B) = Sigma s := by
    rw [frontier, closure_closure, hinterior, hclosure]
    ext x
    constructor
    · rintro ⟨hx | hx, hnot⟩
      · exact False.elim (hnot hx)
      · exact hx
    · intro hx
      refine ⟨Or.inr hx, ?_⟩
      intro hxB
      exact rR2 hx (hinterior.symm ▸ hxB)
  have rR3 : closure B ⊆ F '' Omega ∪ {p0} := by
    rw [hclosure]
    exact union_subset hBsub ((ade9 hs).trans subset_union_left)
  refine ⟨hBopen, (gfM hs).subset_closure subset_union_left ?_,
    isClosed_closure.isCompact, hclosure, hinterior, afW,
    rR1.mono rR3 (image_mono rR3), ?_⟩
  · rintro x (hx | hx)
    · exact subset_closure hx
    · exact (mem_singleton_iff.mp hx).symm ▸ a4g
  · ext x
    constructor
    · intro hx hB
      have bL9 : x ∈ T s ∪ bpJ '' T s := by
        rcases hB with (hxT | hxp) | ⟨y, hyT | hyp, heq⟩
        · exact Or.inl hxT
        · exact False.elim (kxd (mem_singleton_iff.mp hxp ▸ hx.1))
        · exact Or.inr ⟨y, hyT, heq⟩
        · subst y
          change -p0 = x at heq
          exact False.elim (nqb (heq.symm ▸ hx.1))
      exact hx.2.2 ((i6E hs).symm.subset bL9).2
    · intro hx
      have hxD : x ∈ D := by
        rw [dmw]
        intro hp
        rcases hp with hp | hp
        · exact hx (Or.inl (Or.inr hp))
        · exact hx (Or.inr ⟨p0, Or.inr rfl, (mem_singleton_iff.mp hp).symm⟩)
      refine ⟨hxD, ata.g1c P hxD, ?_⟩
      intro hreg
      rcases (i6E hs).subset ⟨hxD, hreg⟩ with ht | ht
      · exact hx (Or.inl (Or.inl ht))
      · exact hx (Or.inr (image_mono subset_union_left ht))
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
structure e6v
    {M : Type u} [Qb M] [Qc E3 M]
    [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C1 C2 : bnP g)
    (P2 : PoincareMT.ata
      M C2.puncture C2.carrier) where
  v : ℝ
  v_mem : v ∈ Ioo (-C1.epsilon⁻¹) C1.epsilon⁻¹
  cuts :
    let L := C1.epsilon⁻¹
    let N := C1
    let Y := C1.carrier ∪ C2.carrier
    let K := fun s => C1.carrier \ N.region s L
    let V := fun s => interior (K s)
    let W := fun s => Y \ K s
    let Q := fun s => Y \ V s
    ∀ a b : ℝ, v < a → a < b → b < L →
      IsOpen (W a) ∧ Q a ⊆ C2.carrier ∧
      V b ∪ W a = Y ∧ V b ∩ W a = N.region a b ∧
      N.region a b = N.cO '' (univ ×ˢ Ioo a b)
  F : e8 → vG
  lift_eq :
    let c := (v + C1.epsilon⁻¹) / 2
    let h := (C1.epsilon⁻¹ - v) / 4
    EqOn (P2.cover ∘ F)
      (fun z => C1.cO (z.1, c + h * z.2))
      (univ ×ˢ Ioo (-1 : ℝ) 1)
  psi : e8 → E3
  collar : bIR psi
  S : aY1 psi (1 / 4)
  npV : S.side = -1
  e : Qf E3 vG
  source_eq : e.source = ball 0 (S.radial (7 / 8))
  smooth : Qj (𝓡 3) (𝓡 3) ∞ e e.source
  yF : Qj (𝓡 3) (𝓡 3) ∞ e.symm e.target
  disjoint : Disjoint e.target ((fun x : vG => -x) '' e.target)
  ray : ∀ (q : aZ) (t : ℝ), t ∈ Icc (1 / 4) (7 / 8) →
    e (S.radial t • (S.amf q).val) = F (q, S.side * t)
  rRO : ∀ t ∈ Icc (1 / 4 : ℝ) (7 / 8),
    interior (e '' closedBall 0 (S.radial t)) = e '' ball 0 (S.radial t)
  negative :
    let L := C1.epsilon⁻¹
    let N := C1
    let Y := C1.carrier ∪ C2.carrier
    let K := fun s => C1.carrier \ N.region s L
    let V := fun s => interior (K s)
    let W := fun s => Y \ K s
    let Q := fun s => Y \ V s
    let c := (v + L) / 2
    let h := (L - v) / 4
    let s := fun t => c + h * (S.side * t)
    let D := fun t => e '' closedBall 0 (S.radial t)
    ∀ t ∈ Icc (1 / 2 : ℝ) (13 / 16),
      aAL C2.puncture ∩ P2.cover ⁻¹' Q (s t) =
        D t ∪ (fun x : vG => -x) '' D t ∧
      aAL C2.puncture ∩ P2.cover ⁻¹' W (s t) =
        interior (D t) ∪ (fun x : vG => -x) '' interior (D t)
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem rR7
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C1 C2 : bnP g)
    (hcompact : IsCompact (C1.carrier ∪ C2.carrier)) :
    let L := C1.epsilon⁻¹
    let Y := C1.carrier ∪ C2.carrier
    let N := C1
    let K : ℝ → Set M := fun t => C1.carrier \ N.region t L
    let V : ℝ → Set M := fun t => interior (K t)
    let W : ℝ → Set M := fun t => Y \ K t
    let Sigma : ℝ → Set M := fun t => N.cO '' (univ ×ˢ ({t} : Set ℝ))
    ∃ v ∈ Ioo (-L) L, (Y \ C2.carrier) ⊆ V v ∧
      ∀ a b : ℝ, v < a → a < b → b < L →
        IsOpen (V b) ∧ IsOpen (W a) ∧
        closure (W a) = Y \ V a ∧ interior (Y \ V a) = W a ∧
        IsCompact (Y \ V a) ∧ (Y \ V a) ⊆ C2.carrier ∧
        frontier (W a) = Sigma a ∧ frontier (V b) = Sigma b ∧
        V b ∪ W a = Y ∧ V b ∩ W a = N.region a b ∧
        N.region a b = N.cO '' (univ ×ˢ Ioo a b) ∧
        N.cO '' (univ ×ˢ Icc a b) ⊆ C2.carrier := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := C1.epsilon⁻¹
  let Y := C1.carrier ∪ C2.carrier
  let N := C1
  let K : ℝ → Set M := fun t => C1.carrier \ N.region t L
  let V : ℝ → Set M := fun t => interior (K t)
  let W : ℝ → Set M := fun t => Y \ K t
  let Sigma : ℝ → Set M := fun t => N.cO '' (univ ×ˢ ({t} : Set ℝ))
  change ∃ v ∈ Ioo (-L) L, (Y \ C2.carrier) ⊆ V v ∧
    ∀ a b : ℝ, v < a → a < b → b < L →
      IsOpen (V b) ∧ IsOpen (W a) ∧
      closure (W a) = Y \ V a ∧ interior (Y \ V a) = W a ∧
      IsCompact (Y \ V a) ∧ (Y \ V a) ⊆ C2.carrier ∧
      frontier (W a) = Sigma a ∧ frontier (V b) = Sigma b ∧
      V b ∪ W a = Y ∧ V b ∩ W a = N.region a b ∧
      N.region a b = N.cO '' (univ ×ˢ Ioo a b) ∧
      N.cO '' (univ ×ˢ Icc a b) ⊆ C2.carrier
  have hL : 0 < L := inv_pos.mpr C1.epsilon_pos
  have gJU : IsOpen Y := C1.rO.union C2.rO
  have izh : IsClosed Y := hcompact.isClosed
  have ju (x : M) (hx : x ∈ N.aB4.target) :
      (N.dD x).2 ∈ Ioo (-L) L := by
    exact (N.aa3 x hx).2
  have z4 {t : ℝ} (ht : t ∈ Ioo (-L) L) :
      closure (V t) = K t ∧ V t = C1.vQ ∪ N.region (-L) t ∧
      frontier (V t) = Sigma t ∧ frontier (K t) = Sigma t := by
    obtain ⟨_, _, hcl, hi, hf, hfk, _⟩ := C1.bNQ ht
    refine ⟨?_, hi, ?_, hfk⟩
    · change closure (interior (K t)) = K t
      rw [hi]
      exact hcl
    · change frontier (interior (K t)) = Sigma t
      rw [hi]
      exact hf
  have hmono {s t : ℝ} (hs : s ∈ Ioo (-L) L) (ht : t ∈ Ioo (-L) L)
      (hst : s ≤ t) : V s ⊆ V t := by
    rw [(z4 hs).2.1, (z4 ht).2.1]
    apply union_subset_union_right
    intro x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.trans_le hst⟩
  let : Nonempty (Ioo (-L) L) := ⟨⟨0, neg_lt_zero.mpr hL, hL⟩⟩
  have hcover : Y \ C2.carrier ⊆ ⋃ t : Ioo (-L) L, V (t : ℝ) := by
    intro x hx
    have hxC : x ∈ C1.carrier := hx.1.resolve_right hx.2
    by_cases hxN : x ∈ N.aB4.target
    · let s := (N.dD x).2
      have hs : s ∈ Ioo (-L) L := ju x hxN
      let t : Ioo (-L) L := ⟨(s + L) / 2, by constructor <;> linarith [hs.1, hs.2]⟩
      apply mem_iUnion.mpr
      refine ⟨t, ?_⟩
      rw [(z4 t.property).2.1]
      refine Or.inr ⟨hxN, hs.1, ?_⟩
      change s < (s + L) / 2
      linarith [hs.2]
    · let t : Ioo (-L) L := ⟨0, neg_lt_zero.mpr hL, hL⟩
      apply mem_iUnion.mpr
      refine ⟨t, ?_⟩
      rw [(z4 t.property).2.1]
      apply Or.inl
      rw [C1.al8]
      exact ⟨hxC, hxN⟩
  have adgc : Directed (· ⊆ ·) (fun t : Ioo (-L) L => V (t : ℝ)) := by
    intro s t
    let w : Ioo (-L) L :=
      ⟨max (s : ℝ) (t : ℝ), s.property.1.trans_le (le_max_left _ _),
        max_lt s.property.2 t.property.2⟩
    exact ⟨w, hmono s.property w.property (le_max_left _ _),
      hmono t.property w.property (le_max_right _ _)⟩
  obtain ⟨v, hv⟩ := (hcompact.diff C2.rO).elim_directed_cover
    (fun t : Ioo (-L) L => V (t : ℝ)) (fun _ => isOpen_interior) hcover adgc
  refine ⟨v, v.property, hv, ?_⟩
  intro a b hva hab hb
  have ha : a ∈ Ioo (-L) L := ⟨v.property.1.trans hva, hab.trans hb⟩
  have hb' : b ∈ Ioo (-L) L := ⟨ha.1.trans hab, hb⟩
  obtain ⟨adgd, hVa, _, adge⟩ := z4 ha
  obtain ⟨_, hVb, adgf, _⟩ := z4 hb'
  have hKa : IsCompact (K a) := C1.cFu ha
  have amu : IsOpen (W a) := gJU.sdiff hKa.isClosed
  have rSo : closure (W a) = Y \ V a := by
    apply Subset.antisymm
    · change closure (Y ∩ (K a)ᶜ) ⊆ Y ∩ (interior (K a))ᶜ
      simpa only [izh.closure_eq, closure_compl] using
        (closure_inter_subset : closure (Y ∩ (K a)ᶜ) ⊆ closure Y ∩ closure (K a)ᶜ)
    · change Y ∩ (interior (K a))ᶜ ⊆ closure (Y ∩ (K a)ᶜ)
      simpa only [closure_compl] using (gJU.inter_closure (t := (K a)ᶜ))
  have adgg : interior (Y \ V a) = W a := by
    change interior (Y ∩ (V a)ᶜ) = Y ∩ (K a)ᶜ
    rw [interior_inter, gJU.interior_eq, interior_compl, adgd]
  have kH : Y \ V a ⊆ C2.carrier := by
    intro x hx
    by_contra hxC
    exact hx.2 (hmono v.property ha hva.le (hv ⟨hx.1, hxC⟩))
  have adgh : frontier (W a) = Sigma a := by
    calc
      frontier (W a) = (Y \ V a) \ (Y \ K a) := by
        rw [amu.frontier_eq, rSo]
      _ = K a \ V a := by
        ext x
        constructor
        · rintro ⟨⟨hxY, hxV⟩, hxW⟩
          refine ⟨?_, hxV⟩
          by_contra hxK
          exact hxW ⟨hxY, hxK⟩
        · rintro ⟨hxK, hxV⟩
          exact ⟨⟨Or.inl hxK.1, hxV⟩, fun hxW => hxW.2 hxK⟩
      _ = frontier (K a) := by rw [frontier, hKa.isClosed.closure_eq]
      _ = Sigma a := adge
  have hKV : K a ⊆ V b := by
    intro x hx
    rw [hVb]
    by_cases hxN : x ∈ N.aB4.target
    · have hle : (N.dD x).2 ≤ a := by
        by_contra hnot
        exact hx.2 ⟨hxN, lt_of_not_ge hnot, (ju x hxN).2⟩
      exact Or.inr ⟨hxN, (ju x hxN).1, hle.trans_lt hab⟩
    · apply Or.inl
      rw [C1.al8]
      exact ⟨hx.1, hxN⟩
  have adgi : V b ∪ W a = Y := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact Or.inl (interior_subset hx).1
      · exact hx.1
    · intro hx
      by_cases hxK : x ∈ K a
      · exact Or.inl (hKV hxK)
      · exact Or.inr ⟨hx, hxK⟩
  have adgj : V b ∩ W a = N.region a b := by
    ext x
    constructor
    · rintro ⟨hxV, hxW⟩
      rw [hVb] at hxV
      rcases hxV with hxC | hxN
      · rw [C1.al8] at hxC
        exact False.elim (hxW.2 ⟨hxC.1, fun hxT => hxC.2 hxT.1⟩)
      · have hxT : x ∈ N.region a L := by
          by_contra hnot
          exact hxW.2 ⟨C1.b8n hxN.1, hnot⟩
        exact ⟨hxN.1, hxT.2.1, hxN.2.2⟩
    · intro hx
      refine ⟨?_, Or.inl (C1.b8n hx.1), ?_⟩
      · rw [hVb]
        exact Or.inr ⟨hx.1, (ju x hx.1).1, hx.2.2⟩
      · intro hxK
        exact hxK.2 ⟨hx.1, hx.2.1, (ju x hx.1).2⟩
  have himage : N.region a b = N.cO '' (univ ×ˢ Ioo a b) := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨N.dD x, ⟨mem_univ _, hx.2⟩, N.an7 hx.1⟩
    · rintro x ⟨z, hz, rfl⟩
      have hzs : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
        exact ⟨ha.1.trans hz.2.1, hz.2.2.trans hb⟩
      refine ⟨N.acj ⟨mem_univ _, hzs⟩, ?_⟩
      rw [N.aon z hzs]
      exact hz.2
  refine ⟨isOpen_interior, amu, rSo, adgg,
    hcompact.diff isOpen_interior, kH, adgh, adgf,
    adgi, adgj, himage, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  have hzs : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    exact ⟨ha.1.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
  have hxN := N.acj ⟨mem_univ _, hzs⟩
  apply kH
  refine ⟨Or.inl (C1.b8n hxN), ?_⟩
  intro hxV
  rw [hVa] at hxV
  rcases hxV with hxC | hxT
  · rw [C1.al8] at hxC
    exact hxC.2 hxN
  · have hlt := hxT.2.2
    rw [N.aon z hzs] at hlt
    exact (not_lt_of_ge hz.2.1) hlt
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp.a8d
theorem jKr
    {Omega : Set (Qa Real (Fin 3))}
    (D : Poincare.Manifold.auB 3 Omega)
    (f : Metric.sphere (0 : Qa Real (Fin 3)) 1 →
      Qa Real (Fin 3))
    (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (cW : Set.range f = frontier Omega) :
    ∃ e : Qf (Qa Real (Fin 3))
        (Qa Real (Fin 3)),
      Metric.closedBall 0 1 ⊆ e.source ∧
      closure Omega ⊆ e.target ∧
      Qj (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qj (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      e '' Metric.closedBall 0 1 = closure Omega := by
  obtain ⟨F, awv, b0K, bhU⟩ :
      ∃ F : Qa Real (Fin 3) → Qa Real (Fin 3),
        InjOn F (Metric.closedBall 0 1) ∧
        (∀ x ∈ Metric.closedBall 0 1, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x) ∧
        F '' Metric.sphere 0 1 = Set.range f := by
    obtain ⟨M⟩ := zNb f hf
    obtain ⟨B, hB⟩ := M.muY (by
      intro g hg
      rcases M.zNc hg with aAc | lP
      · exact aAc
      obtain ⟨P, hP, adJ, p, hp, hc, hu, e, he0, hep, he, hei, het, zF⟩ := lP
      obtain ⟨data, Φ, K, χ, hzero, hΦ, hΦinv, hK, hfix, hχ, awy, apm,
          ae0, _⟩ := zMS
        M hg P hP adJ hp hc hu e he0 hep he hei het zF
      let d := data.toalJ
      obtain ⟨_, _, B, hB⟩ :=
        ahp.zMv
          (g := d.flatten ∘ g) (d.aa7.trans d.flatten) Φ hzero hΦ hΦinv
          hfix χ hχ d.I d.A d.B d.C d.awq awy apm
          (by simpa only [d, range_comp, alJ.aKX]
                using data.dGT)
          (by simpa only [d, Diffeomorph.coe_trans, image_comp,
              alJ.aqh] using data.dGU)
          (j7G M hg data Φ K χ
            hzero hΦ hΦinv hK hfix hχ awy apm ae0)
      refine ⟨B.trans d.flatten.symm, ?_⟩
      change (d.flatten.symm ∘ B) '' Metric.sphere 0 1 = _
      rw [image_comp, hB, ← range_comp]
      congr 1
      funext q
      exact d.flatten.symm_apply_apply (g q))
    exact ⟨B, B.injective.injOn, fun x _ => B.isLocalDiffeomorph x, hB⟩
  obtain ⟨e, hs, ht, heq, he, hei⟩ :=
    Poincare.c0q
      (isCompact_closedBall 0 1) awv b0K
  have fq : e '' Metric.sphere 0 1 = frontier Omega :=
    (Set.image_congr (fun x hx => heq (hs (Metric.sphere_subset_closedBall hx)))).trans
      (bhU.trans cW)
  have himage : e '' Metric.closedBall 0 1 = closure Omega :=
    e.qnw
      (by rw [← Module.finrank_eq_rank]; norm_num) hs D.isOpen D.isConnected
      (D.isCompact_closure.isBounded.subset subset_closure) fq
  refine ⟨e, hs, ?_, he, hei, himage⟩
  rw [← himage]
  rintro y ⟨x, hx, rfl⟩
  exact e.map_source (hs hx)
end Poincare.Manifold.kG.ahp.a8d
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem aiV.aaED
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (s : oG e S)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite)
    (p : P2 → lY ι κ L)
    (hp : e5 e p K.space) (hpi : InjOn p K.space)
    (hps : p '' K.space = S ∩ closure (p7 ι κ L \ D))
    (mD : ∀ x ∈ S ∩ frontier (closure (p7 ι κ L \ D)),
      ∃ Q : OpenPartialHomeomorph (lY ι κ L) V3,
        x ∈ Q.source ∧ Q x = 0 ∧
        (∀ i, (e i).symm.trans Q ∈ jz V3) ∧
        (∀ y ∈ Q.source, y ∈ S ↔ Q y 1 = 0) ∧
        ∀ y ∈ Q.source, y ∈ frontier (closure (p7 ι κ L \ D)) ↔ Q y 0 = 0) :
    let X := lY ι κ L
    let E := closure (p7 ι κ L \ D)
    let disks : Set (V2 → X) := {j |
      e5 e j D2 ∧ Topology.IsEmbedding (fun x : D2 => j x) ∧
      MapsTo j D2 E ∧ (∀ x : D2, j x ∈ frontier E ↔ (x : V2) ∈ Q2) ∧
      (¬ ∃ F : C(D2,frontier E), ∀ x : Q2,
        (F ⟨x,sphere_subset_closedBall x.property⟩ : X) = j x) ∧
      (∀ y ∈ S ∩ frontier E, y ∈ j '' D2 →
        ∃ C : aes e (S ∩ E) (j '' D2) y true,
          (∀ v ∈ C.coordinates.source, C.chart.symm v ∈ E ↔ 0 ≤ (C.coordinates v).1.2) ∧
          ∀ v ∈ C.coordinates.source, C.chart.symm v ∈ frontier E ↔ (C.coordinates v).1.2 = 0) ∧
      ∀ y ∈ S ∩ interior E, y ∈ j '' D2 →
        Nonempty (aes e (S ∩ E) (j '' D2) y false)}
    ∃ j ∈ disks,
      (∀ k ∈ disks, Nat.card (ConnectedComponents ↥(D2 ∩ j ⁻¹' S)) ≤
        Nat.card (ConnectedComponents ↥(D2 ∩ k ⁻¹' S))) ∧
      Nonempty (aIt K.space D2 p j Q2) := by
  classical
  intro X E disks
  have heE := b.dX2 he hdim hi
  have hex : ∃ n : ℕ, ∃ j ∈ disks,
      Nat.card (ConnectedComponents ↥(D2 ∩ j ⁻¹' S)) = n := by
    obtain ⟨j,P,hopen,hall⟩ := b.aaEE
      he hdim hi e heE
    obtain ⟨t,_,fq,hinterior,_⟩ := P.aaEF
      s heE (fun x _ => heE.cover x) (hopen 1 (by norm_num) le_rfl).1
      K hK hp hpi hps mD
    obtain ⟨hPL,hemb,az2,kZ,_,hno⟩ := hall t
    refine ⟨_,P.slice t,⟨hPL,hemb,az2,kZ,?_,fq,hinterior⟩,rfl⟩
    rintro ⟨F,hF⟩
    exact hno ⟨F,fun x => Subtype.ext (hF x)⟩
  obtain ⟨j,hj,hcount⟩ := Nat.find_spec hex
  refine ⟨j,hj,?_,?_⟩
  · intro k hk
    rw [hcount]
    exact Nat.find_min' hex ⟨k,hk,rfl⟩
  · obtain ⟨hPL,hemb,az2,kZ,hno,fq,hinterior⟩ := hj
    obtain ⟨_,_,_,_,_,_,⟨_,⟨J,hJ,hJs,_⟩,_⟩,_⟩ := arl (ι := Fin 2)
    have hjJ : e5 e j J.space := hJs.symm ▸ hPL
    have hji : InjOn j J.space := by
      intro x hx y hy hxy
      exact congrArg Subtype.val (hemb.injective (a₁ := ⟨x,hJs.subset hx⟩)
        (a₂ := ⟨y,hJs.subset hy⟩) hxy)
    have hbc : ∀ y ∈ J.space ∩ Q2, j y ∈ p '' K.space →
        Nonempty (aes e (p '' K.space) (j '' J.space) (j y) true) := by
      intro y hy hyP
      obtain ⟨C,_,_⟩ := fq (j y)
        ⟨(hps.subset hyP).1,(kZ ⟨y,hJs.subset hy.1⟩).mpr hy.2⟩
        (mem_image_of_mem j (hJs.subset hy.1))
      simpa only [hps,hJs] using (show Nonempty
        (aes e (S ∩ E) (j '' D2) (j y) true) from ⟨C⟩)
    have hic : ∀ y ∈ J.space \ Q2, j y ∈ p '' K.space →
        Nonempty (aes e (p '' K.space) (j '' J.space) (j y) false) := by
      intro y hy hyP
      have hyD := hJs.subset hy.1
      have aB5 : j y ∈ interior E :=
        (mem_interior_iff_notMem_frontier (az2 hyD)).mpr
          (fun h => hy.2 ((kZ ⟨y,hyD⟩).mp h))
      have hh := hinterior (j y) ⟨(hps.subset hyP).1,aB5⟩ (mem_image_of_mem j hyD)
      simpa only [hps,hJs] using hh
    have hh := iOv heE.compatible K J hK hJ
      hp hjJ hpi hji Q2 hbc hic
    simpa only [hJs] using hh
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option quotPrecheck false
set_option maxHeartbeats 1200000
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
local notation "Rect" => (J ×ˢ I)
local notation "Ends" => (({0,1} : Set ℝ) ×ˢ I)
local notation "Sides" => (J ×ˢ ({-1,1} : Set ℝ))
local notation "Corners" => (({0,1} : Set ℝ) ×ˢ ({-1,1} : Set ℝ))
local notation "RectRim" => Ends ∪ Sides
local notation "Wide" => (Icc (-1 : ℝ) 2 ×ˢ I)
local notation "WideRim" => ((({-1,2} : Set ℝ) ×ˢ I) ∪ (Icc (-1 : ℝ) 2 ×ˢ ({-1,1} : Set ℝ)))
theorem aiV.aaHl
    {ι κ α V : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S W : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (s : oG e S) (hSR : S ⊆ interior (p7 ι κ L))
    (hn : ¬∃ B,B ⊆ p7 ι κ L ∧ Nonempty (adW e B S))
    (hW : j3 e W) (hWS : frontier W = S) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀ (_hcross : ∀ x ∈ S ∩ frontier E,∃ H : OpenPartialHomeomorph X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i,(e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source,y ∈ frontier E ↔ H y 0 = 0)
      {j : V2 → X} (P : uY e (E ∩ W) j)
      (_hNfront : frontier (E ∩ W) = (E ∩ W) ∩ (frontier E ∪ S))
      (_hPO : MapsTo P.map (Disk ×ˢ I) (interior R))
      {d U C : Set V} {a₀ a₁ : V}
      (_hd : c8 P2 d (U ∪ C))
      (_hU : c8 ℝ U {a₀,a₁}) (_hC : c8 ℝ C {a₀,a₁})
      (_hab : a₀ ≠ a₁) (_hUC : U ∩ C = {a₀,a₁})
      (H : Disk ≃ₜ d) (_hH : H.f8)
      (_hHrim : ∀ z : Disk,(z : V2) ∈ Rim ↔ (H z : V) ∈ U ∪ C)
      {f : V → X} (_hj : ∀ z : Disk,j z = f (H z))
      (_hjU : ∀ z : Disk,j z ∈ frontier E ↔ (H z : V) ∈ U)
      (_hjC : ∀ z : Disk,j z ∈ S ↔ (H z : V) ∈ C)
      (_hmark : ∀ z ∈ Rim,∀ t ∈ I,
        (P.map (z,t) ∈ frontier E ↔ j z ∈ frontier E) ∧
        (P.map (z,t) ∈ S ↔ j z ∈ S)),
    ∃ (k : V × ℝ → X) (B T : Set X) (r a : P2 → X) (cap : P2 × ℝ → X),
      e5 e k (d ×ˢ I) ∧ InjOn k (d ×ˢ I) ∧
      (∀ x ∈ d,k (x,0) = f x) ∧
      (∀ z (hz : z ∈ d ×ˢ I),k z = P.map (H.symm ⟨z.1,hz.1⟩,z.2 / 2)) ∧
      B = k '' (d ×ˢ I) ∧ T = k '' (((U ∪ C) ×ˢ I) ∪ (d ×ˢ ({-1,1} : Set ℝ))) ∧
      Nonempty (adW e B T) ∧ B ⊆ E ∩ W ∧ B ⊆ interior R ∧
      (∀ z ∈ d ×ˢ I,k z ∈ frontier E ↔ z.1 ∈ U) ∧
      (∀ z ∈ d ×ˢ I,k z ∈ S ↔ z.1 ∈ C) ∧
      e5 e r Rect ∧ InjOn r Rect ∧ r '' Rect = k '' (U ×ˢ I) ∧
      r '' (Icc (0 : ℝ) 1 ×ˢ ({-1,1} : Set ℝ)) = k '' (U ×ˢ ({-1,1} : Set ℝ)) ∧
      B ∩ frontier E = r '' Rect ∧ T ∩ frontier E = r '' Rect ∧
      (T \ r '' Rect).Nonempty ∧ MapsTo r Rect ((frontier E ∩ W) ∩ interior R) ∧
      (∀ t ∈ I,r (0,t) = k (a₀,t)) ∧ (∀ t ∈ I,r (1,t) = k (a₁,t)) ∧
      (∀ z ∈ Rect,r z ∈ S ↔ z.1 = 0 ∨ z.1 = 1) ∧
      e5 e a Rect ∧ InjOn a Rect ∧ a '' Rect = k '' (C ×ˢ I) ∧
      B ∩ S = a '' Rect ∧ a '' Rect ⊆ T ∧ EqOn a r Ends ∧
      (∀ z ∈ Rect,a z ∈ frontier E ↔ z.1 = 0 ∨ z.1 = 1) ∧
      e5 e cap (Rect ×ˢ J) ∧ InjOn cap (Rect ×ˢ J) ∧
      MapsTo cap (Rect ×ˢ J) (D ∩ W) ∧ MapsTo cap (Rect ×ˢ J) (interior R) ∧
      (∀ z ∈ Rect,cap (z,0) = r z) ∧
      (∀ z ∈ Rect ×ˢ J,cap z ∈ E ↔ z.2 = 0) ∧
      (∀ z ∈ Rect ×ˢ J,cap z ∈ S ↔ z.1.1 = 0 ∨ z.1.1 = 1) ∧
      cap '' (Rect ×ˢ J) ∩ E = r '' Rect ∧
      Nonempty (adW e (cap '' (Rect ×ˢ J))
        (cap '' ((RectRim ×ˢ J) ∪ (Rect ×ˢ ({0,1} : Set ℝ))))) ∧
      (∃ (Hc : Disk ≃ₜ Rect) (v : V2 → P2) (c : V2 × ℝ → X) (u : P2 → V2),
        Hc.f8 ∧ fF v Disk ∧ (∀ z : Disk,(Hc z : P2) = v z) ∧
        e5 e c (Disk ×ˢ J) ∧ InjOn c (Disk ×ˢ J) ∧
        fF u Rect ∧ (∀ z : Rect,(Hc.symm z : V2) = u z) ∧
        (∀ z,cap z = c (u z.1,z.2)) ∧ cap '' (Rect ×ˢ J) = c '' (Disk ×ˢ J) ∧
        ∃ (K : Set X) (q : Finset (D ∪ K : Set X))
          (Pc : c4N e D W (interior R ∩ interior R) (r ∘ v) K q),
          Pc.map = c ∧ ∀ z ∈ Rect ×ˢ J,
            Pc.dtF (Pc.graph (cap z)) = (Pc.graph (r z.1),Pc.delta * z.2)) ∧
      ∃ (Q T' S' : Set X) (f' : P2 → X) (g : V3 → X) (d' q' : Set V3),
        Nonempty (adW e Q T') ∧ Q = B ∪ cap '' (Rect ×ˢ J) ∧ Q ⊆ interior R ∧
        c8 P2 Wide WideRim ∧ e5 e f' Wide ∧ InjOn f' Wide ∧
        Q ∩ S = f' '' Wide ∧ f' '' Wide ⊆ T' ∧
        c8 P2 d' q' ∧ e5 e g d' ∧ InjOn g d' ∧
        g '' d' = T' \ (f' '' Wide \ f' '' WideRim) ∧ g '' q' = f' '' WideRim ∧
        S' = (S \ (f' '' Wide \ f' '' WideRim)) ∪ g '' d' ∧
        Nonempty (oG e S') ∧ S' ⊆ interior R ∧
        (¬∃ A,A ⊆ R ∧ Nonempty (adW e A S')) ∧
        Q ∩ S' = g '' d' ∧ g '' d' ∩ frontier E = r '' Sides ∧
        S' ∩ frontier E = ((S ∩ frontier E) \ (r '' Ends \ r '' Corners)) ∪ r '' Sides := by
  intro X R E mD j P bDX hPO d U C a₀ a₁ hd hU hC hab hUC H hH aRy f hj hjU hjC hmark
  obtain ⟨k,B,T,r,hk,hki,hk0,hB,hT,⟨uB⟩,hBE,hBR,hkE,hkS,hBS,
    hr,hri,aNN,dIa,hBF,hTF,bpp,dX9,hr0,hr1,hrS,hkP⟩ :=
    P.aaJD bDX hPO hd hU hab hUC H hH aRy hj hjU hjC hmark
  have hCd : C ⊆ d := subset_union_right.trans hd.1
  obtain ⟨a,ha,hai,aM5,_haSides,ha0,ha1,haF,_⟩ :=
    qT0 hC hab hCd
      (show C ∩ U = {a₀,a₁} by rw [inter_comm,hUC]) hk hki hkE
  have har : EqOn a r Ends := by
    intro z hz
    rcases hz.1 with h | h
    · rw [show z = (0,z.2) from Prod.ext h rfl,ha0 z.2 hz.2,hr0 z.2 hz.2]
    · have h' : z.1 = 1 := h
      rw [show z = (1,z.2) from Prod.ext h' rfl,ha1 z.2 hz.2,hr1 z.2 hz.2]
  have haT : a '' Rect ⊆ T := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := aM5.subset hx
    rw [hT]
    exact ⟨z,Or.inl ⟨Or.inr hz.1,hz.2⟩,rfl⟩
  have mJN : B ∩ S = a '' Rect := hBS.trans aM5.symm
  have hrT : r '' Rect ⊆ T := fun x hx => (hTF.symm.subset hx).1
  obtain ⟨cap,hcap,mJO,qTf,ebt,csc,e1t,bqY,mJQ,⟨qUl⟩,hret⟩ :=
    b.aaJE he hdim hi hW hWS hSR mD hr hri
      (fun z hz => (dX9 hz).1.1) (fun z hz => (dX9 hz).1.2) (fun z hz => (dX9 hz).2)
      isOpen_interior (image_subset_iff.mpr (fun z hz => (dX9 hz).2))
  have eMm : MapsTo cap (Rect ×ˢ J) (interior R) := fun z hz => (ebt hz).2
  have mJP (z) (hz : z ∈ Rect ×ˢ J) : cap z ∈ S ↔ z.1.1 = 0 ∨ z.1.1 = 1 :=
    (bqY z hz).trans (hrS z.1 hz.1)
  have k9t := s.aaEJ he
    (bDR ι κ L) uB (hBE.trans inter_subset_left) hBR
    isClosed_closure.frontier_subset hSR ha hai hr hri hcap mJO csc har e1t mJP
    (image_subset_iff.mpr eMm) mJN haT haF hrT hTF bpp qUl hn
  refine ⟨k,B,T,r,a,cap,hk,hki,hk0,hkP,hB,hT,⟨uB⟩,hBE,hBR,hkE,hkS,
    hr,hri,aNN,dIa,hBF,hTF,bpp,dX9,hr0,hr1,hrS,ha,hai,aM5,mJN,haT,har,haF,
    hcap,mJO,qTf,eMm,csc,e1t,mJP,mJQ,⟨qUl⟩,?_,k9t⟩
  exact hret
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aaEh
    {f : C3 → C3} {A : Set P2} {r : ℝ}
    (hfzero : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r,(f z).2 = 0 ↔ z.2 = 0)
    {z : C3} (hz : z ∈ A ×ˢ Icc (-r) r) :
    (dIc f z).2 = 0 ↔ z.2 = 0 := by
  by_cases hn : 0 ≤ z.2
  · rw [e1h f hn]
    exact hfzero z ⟨hz.1,hn,hz.2.2⟩
  · have hneg : z ∈ A ×ˢ Icc (-r) 0 := ⟨hz.1,hz.2.1,(lt_of_not_ge hn).le⟩
    have href : cLU z ∈ A ×ˢ Icc (0 : ℝ) r :=
      ⟨hz.1,by change 0 ≤ -z.2; linarith,by change -z.2 ≤ r; linarith [hz.2.1]⟩
    rw [mIZ hfzero hneg]
    change -(f (cLU z)).2 = 0 ↔ z.2 = 0
    rw [neg_eq_zero,hfzero _ href]
    change -z.2 = 0 ↔ z.2 = 0
    exact neg_eq_zero
theorem aaEi
    {f : C3 → C3} {A : Set P2} {r : ℝ}
    (hfzero : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r,(f z).2 = 0 ↔ z.2 = 0)
    (ftH : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r,(f z).1.1 = 0 ↔ z.1.1 = 0)
    {z : C3} (hz : z ∈ A ×ˢ Icc (-r) r) :
    (dIc f z).1.1 = 0 ↔ z.1.1 = 0 := by
  by_cases hn : 0 ≤ z.2
  · rw [e1h f hn]
    exact ftH z ⟨hz.1,hn,hz.2.2⟩
  · have hneg : z ∈ A ×ˢ Icc (-r) 0 := ⟨hz.1,hz.2.1,(lt_of_not_ge hn).le⟩
    have href : cLU z ∈ A ×ˢ Icc (0 : ℝ) r :=
      ⟨hz.1,by change 0 ≤ -z.2; linarith,by change -z.2 ≤ r; linarith [hz.2.1]⟩
    rw [mIZ hfzero hneg]
    exact ftH _ href
private def ken : C3 ≃L[ℝ] C3 where
  toFun z := ((-z.2,z.1.2),z.1.1)
  invFun z := ((z.2,z.1.2),-z.1.1)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_add' z w := by ext <;> simp [add_comm]
  map_smul' c z := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem aaEj
    {X ι : Type*} [Qb X]
    {e : ι → Qf X V3} {S W Q F : Set X} {x : X}
    (B : Qf X V3)
    (hB : ∀ i,(e i).symm.trans B ∈ jz V3)
    (L : V3 ≃L[ℝ] C3) (hxB : x ∈ B.source) (hBx : B x = 0)
    (hQW : Q ⊆ W)
    (hW : ∀ z ∈ B.target,B.symm z ∈ W ↔ 0 ≤ (L z).2)
    (hS : ∀ z ∈ B.target,B.symm z ∈ S ↔ (L z).2 = 0)
    (hF : ∀ z ∈ B.target,B.symm z ∈ F ↔ (L z).1.1 = 0)
    {A : Set P2} {r : ℝ} (hr : 0 < r) (hA : (0 : P2) ∈ interior A)
    (f : C3 → C3) (hf : fF f (A ×ˢ Icc (0 : ℝ) r))
    (hfi : InjOn f (A ×ˢ Icc (0 : ℝ) r)) (hf0 : f 0 = 0)
    (hfpos : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r,0 ≤ (f z).2)
    (hfzero : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r,(f z).2 = 0 ↔ z.2 = 0)
    (ftH : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r,(f z).1.1 = 0 ↔ z.1.1 = 0)
    (hfQ : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r,B.symm (L.symm (f z)) ∈ Q ↔ z.1.2 ≤ 0) :
    ∃ H : Qf X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i,(e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S ↔ (L (H y)).1.1 = 0) ∧
      (∀ y ∈ H.source,y ∈ Q ↔ (L (H y)).1.1 ≤ 0 ∧ (L (H y)).1.2 ≤ 0) ∧
      ∀ y ∈ H.source,y ∈ F ↔ (L (H y)).2 = 0 := by
  obtain ⟨D,hDs,hD0,hDz,hD,hDi,hDf,mI0,aNG⟩ :=
    qSh hr hA hf hfi hf0 hfpos hfzero
  let N := (L.toHomeomorph.toOpenPartialHomeomorph.trans D.symm).trans
    (ken.toHomeomorph.trans L.symm.toHomeomorph).toOpenPartialHomeomorph
  let H := B.trans N
  have hL (y : X) : L (H y) = ken (D.symm (L (B y))) :=
    L.apply_symm_apply _
  have htarget {y : X} (hy : y ∈ H.source) : L (B y) ∈ D.target := hy.2.1.2
  have hsource {y : X} (hy : y ∈ H.source) : D.symm (L (B y)) ∈ D.source :=
    D.map_target (htarget hy)
  have c9z : D.symm 0 = 0 :=
    (congrArg D.symm hDz.symm).trans (D.left_inv hD0)
  have hNPL : N ∈ jz V3 := by
    have hLP := adV L.toContinuousLinearMap.toContinuousAffineMap isOpen_univ
    have hTP := adV
      (L.symm.toContinuousLinearMap.comp ken.toContinuousLinearMap).toContinuousAffineMap
      isOpen_univ
    have hNP : k7 N N.source := by
      change k7 (fun z => L.symm (ken (D.symm (L z))))
        ((univ ∩ L ⁻¹' D.target) ∩ (fun z => D.symm (L z)) ⁻¹' univ)
      simpa [Function.comp_def] using hTP.comp (hDi.comp hLP)
    exact ⟨hNP,N.ftI hNP⟩
  refine ⟨H,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨hxB,⟨mem_univ _,?_⟩,mem_univ _⟩
    change L (B x) ∈ D.target
    rw [hBx,map_zero,←hDz]
    exact D.map_source hD0
  · apply L.injective
    rw [hL,hBx,map_zero,c9z,map_zero]
  · intro i
    simpa only [H,←OpenPartialHomeomorph.trans_assoc] using
      (jz V3).trans (hB i) hNPL
  · intro y hy
    have hz := aaEh hfzero (interior_subset (hDs.subset (hsource hy)))
    rw [←hDf,D.right_inv (htarget hy)] at hz
    have hSy : y ∈ S ↔ (L (B y)).2 = 0 := by
      simpa only [B.left_inv hy.1] using hS (B y) (B.map_source hy.1)
    rw [hSy]
    rw [hL]
    change (L (B y)).2 = 0 ↔ -(D.symm (L (B y))).2 = 0
    exact hz.trans neg_eq_zero.symm
  · intro y hy
    have kF := mI0 _ (hsource hy)
    rw [D.right_inv (htarget hy)] at kF
    have hwy : y ∈ W ↔ 0 ≤ (D.symm (L (B y))).2 := by
      rw [←B.left_inv hy.1,hW _ (B.map_source hy.1),B.right_inv (B.map_source hy.1)]
      exact kF
    have u7 (hn : 0 ≤ (D.symm (L (B y))).2) :
        D.symm (L (B y)) ∈ A ×ˢ Icc (0 : ℝ) r ∧
        f (D.symm (L (B y))) = L (B y) := by
      have hm := interior_subset (hDs.subset (hsource hy))
      exact ⟨⟨hm.1,hn,hm.2.2⟩,(aNG _ (hsource hy) hn).symm.trans (D.right_inv (htarget hy))⟩
    rw [hL]
    change y ∈ Q ↔ -(D.symm (L (B y))).2 ≤ 0 ∧ (D.symm (L (B y))).1.2 ≤ 0
    constructor
    · intro hyQ
      have hn := hwy.mp (hQW hyQ)
      obtain ⟨hm,hfv⟩ := u7 hn
      have hq := hfQ _ hm
      rw [hfv,L.symm_apply_apply,B.left_inv hy.1] at hq
      exact ⟨by linarith,hq.mp hyQ⟩
    · rintro ⟨hn,hq⟩
      obtain ⟨hm,hfv⟩ := u7 (by linarith)
      have hq' := (hfQ _ hm).mpr hq
      simpa only [hfv,L.symm_apply_apply,B.left_inv hy.1] using hq'
  · intro y hy
    have hz := aaEi hfzero ftH
      (interior_subset (hDs.subset (hsource hy)))
    rw [←hDf,D.right_inv (htarget hy)] at hz
    have hFy : y ∈ F ↔ (L (B y)).1.1 = 0 := by
      simpa only [B.left_inv hy.1] using hF (B y) (B.map_source hy.1)
    rw [hFy]
    rw [hL]
    exact hz
theorem aaEl
    {X ι : Type*} [Qb X]
    {e : ι → Qf X V3} {S W Q F : Set X} {x : X}
    (B : Qf X V3)
    (hB : ∀ i,(e i).symm.trans B ∈ jz V3)
    (L : V3 ≃L[ℝ] C3) (hxB : x ∈ B.source) (hBx : B x = 0)
    (hQW : Q ⊆ W)
    (hW : ∀ z ∈ B.target,B.symm z ∈ W ↔ 0 ≤ (L z).2)
    (hS : ∀ z ∈ B.target,B.symm z ∈ S ↔ (L z).2 = 0)
    (hF : ∀ z ∈ B.target,B.symm z ∈ F ↔ (L z).1.1 = 0)
    (g : C3 → X)
    (hg : e5 e g ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1))
    (hgi : InjOn g ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1))
    (hg0 : g 0 = x)
    (hgB : MapsTo g ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) B.source)
    (hgW : MapsTo g ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) W)
    (f61 : ∀ z ∈ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1,
      (g z ∈ S ↔ z.2 = 0) ∧ (g z ∈ F ↔ z.1.1 = 0) ∧ (g z ∈ Q ↔ z.1.2 ≤ 0)) :
    ∃ H : Qf X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i,(e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S ↔ (L (H y)).1.1 = 0) ∧
      (∀ y ∈ H.source,y ∈ Q ↔ (L (H y)).1.1 ≤ 0 ∧ (L (H y)).1.2 ≤ 0) ∧
      ∀ y ∈ H.source,y ∈ F ↔ (L (H y)).2 = 0 := by
  let A := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let T := A ×ˢ Icc (0 : ℝ) 1
  have hi := aa2 (by norm_num : (-1 : ℝ) < 1)
  have ht := (hi.prod hi).prod (aa2 (by norm_num : (0 : ℝ) < 1))
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKT,_⟩,_⟩,_⟩ := ht
  change K.space = T at hKT
  change e5 e g T at hg
  have aae := (hKT.symm ▸ hg).c4F
    K hK B hB (fun z hz => hgB (hKT.subset hz))
  let f : C3 → C3 := L ∘ B ∘ g
  have hf : fF f T :=
    hKT ▸ aae.postcomp L.toContinuousLinearMap.toContinuousAffineMap
  have hfi : InjOn f T := by
    intro z hz w hw hzw
    exact hgi hz hw (B.injOn (hgB hz) (hgB hw) (L.injective hzw))
  have hf0 : f 0 = 0 := by change L (B (g 0)) = 0; rw [hg0,hBx,map_zero]
  have hfpos : ∀ z ∈ T,0 ≤ (f z).2 := by
    intro z hz
    apply (hW _ (B.map_source (hgB hz))).mp
    rw [B.left_inv (hgB hz)]
    exact hgW hz
  have hfzero : ∀ z ∈ T,(f z).2 = 0 ↔ z.2 = 0 := by
    intro z hz
    change (L (B (g z))).2 = 0 ↔ z.2 = 0
    rw [←hS _ (B.map_source (hgB hz)),B.left_inv (hgB hz)]
    exact (f61 z hz).1
  have ftH : ∀ z ∈ T,(f z).1.1 = 0 ↔ z.1.1 = 0 := by
    intro z hz
    change (L (B (g z))).1.1 = 0 ↔ z.1.1 = 0
    rw [←hF _ (B.map_source (hgB hz)),B.left_inv (hgB hz)]
    exact (f61 z hz).2.1
  have hfQ : ∀ z ∈ T,B.symm (L.symm (f z)) ∈ Q ↔ z.1.2 ≤ 0 := by
    intro z hz
    change B.symm (L.symm (L (B (g z)))) ∈ Q ↔ z.1.2 ≤ 0
    rw [L.symm_apply_apply,B.left_inv (hgB hz)]
    exact (f61 z hz).2.2
  exact aaEj B hB L hxB hBx hQW hW hS hF
    (by norm_num : (0 : ℝ) < 1) (by
      change (0 : P2) ∈ interior (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
      rw [interior_prod_eq,interior_Icc]
      norm_num)
    f hf hfi hf0 hfpos hfzero ftH hfQ
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaUw
    {E X : Type*} [Qk E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X}
    (D : ∀ s : K.acf 3, axw K g S s.1) :
    ∃ G : ∀ s k, Square ≃ₜ (D s).carrier k,
      (∀ s k, (G s k).f8) ∧
      (∀ s k x, (G s k x : E) ∈ (D s).arc ((D s).cap k false) ↔
        (x : ℝ × ℝ).2 = 0) ∧
      (∀ s k x, (G s k x : E) ∈ (D s).arc ((D s).cap k true) ↔
        (x : ℝ × ℝ).2 = 1) ∧
      (∀ s k b x, (G s k x : E) ∈ (D s).side k b ↔
        (x : ℝ × ℝ).1 = if b then 1 else 0) ∧
      ∀ s k b t, (G s k (ag3 b t) : E) =
        AffineMap.lineMap (G s k (ag3 b 0) : E)
          (G s k (ag3 b 1) : E) (t : ℝ) := by
  classical
  have hlocal (s : K.acf 3) (k : (D s).aP7) :
      ∃ G : Square ≃ₜ (D s).carrier k, G.f8 ∧
        (∀ x, (G x : E) ∈ (D s).arc ((D s).cap k false) ↔ (x : ℝ × ℝ).2 = 0) ∧
        (∀ x, (G x : E) ∈ (D s).arc ((D s).cap k true) ↔ (x : ℝ × ℝ).2 = 1) ∧
        (∀ b x, (G x : E) ∈ (D s).side k b ↔ (x : ℝ × ℝ).1 = if b then 1 else 0) ∧
        ∀ b t, (G (ag3 b t) : E) =
          AffineMap.lineMap (G (ag3 b 0) : E) (G (ag3 b 1) : E) (t : ℝ) := by
    obtain ⟨p,_,_,_,_,G,hG,hW,hZ,hL,kH⟩ :=
      (D s).aaUD k
    refine ⟨G,hG,hW,hZ,hL,?_⟩
    intro b t
    have h0 : (G (ag3 b 0) : E) = p b false := by simpa using kH b 0
    have h1 : (G (ag3 b 1) : E) = p b true := by simpa using kH b 1
    rw [h0,h1]
    exact kH b t
  choose G hG hW hZ hL kH using hlocal
  exact ⟨G,hG,hW,hZ,hL,kH⟩
end PoincareMT.aY.aeQ
end
