/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import PoincareCore.Part398
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => ContinuousOn
local notation:max "Qe" => Continuous
local notation:max "Qf" => IsCompact
local notation:max "Qg" => IsManifold
local notation:max "Qh" => TangentSpace
local notation:max "Qi" => ContDiff
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => NormedAddCommGroup
local notation:max "Ql" => IsLocalDiffeomorph
local notation:max "Qm" => DifferentiableAt
local notation:max "Qn" => ConnectedSpace
local notation:max "Qo" => MeasurableSpace
local notation:max "Qp" => HasDerivAt
local notation:max "Qq" => ContDiffOn
local notation:max "Qr" => MeasurableSet
local notation:max "Qs" => OpenPartialHomeomorph
local notation:max "Qt" => IsPathConnected
local notation:max "Qu" => TendstoUniformlyOn
local notation:max "Qv" => BorelSpace
local notation:max "Qw" => TendstoLocallyUniformlyOn
local notation:max "Qx" => ContMDiffOn
local notation:max "Qy" => HasCompactSupport
local notation:max "Qz" => StrictMono
local notation:max "Ja" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M64
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
section Lipschitz
variable (hc0 : Qe c0) (hp0 : Function.Periodic c0 c9)
  (hL0 : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ,
    g.edist (c0 x) (c0 y) ≤ ENNReal.ofReal L * ENNReal.ofReal |x - y|)
  (hc1 : Qe c1) (hp1 : Function.Periodic c1 c9)
  (hL1 : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ,
    g.edist (c1 x) (c1 y) ≤ ENNReal.ofReal L * ENNReal.ofReal |x - y|)
  (aie ajd : aZI)
include hc0 hp0 hL0 hc1 hp1 hL1
theorem uvJ (A : agw g c0 c1) :
    ∃ B : agw g (c0 ∘ aie.map) (c1 ∘ ajd.map), B.area = A.area := by
  obtain ⟨C0, _hmap0, oBc⟩ := h7g g c0 aie.map
    hc0 hp0 hL0 (ot9 aie) aie.bz4
    ⟨aie.axD, aie.aLK, aie.dmq⟩
  obtain ⟨C1, _hmap1, oBd⟩ := h7g g c1 ajd.map
    hc1 hp1 hL1 (ot9 ajd) ajd.bz4
    ⟨ajd.axD, ajd.aLK, ajd.dmq⟩
  obtain ⟨D, _hmapD, jhA⟩ := dPJ (fJ0 C0) A
  obtain ⟨B, _hmapB, uvK⟩ := dPJ D C1
  refine ⟨B, ?_⟩
  rw [uvK, jhA, gtW, oBc, oBd, zero_add, add_zero]
theorem uvL :
    eqN g (c0 ∘ aie.map) (c1 ∘ ajd.map) =
      eqN g c0 c1 := by
  ext x
  constructor
  · rintro ⟨A, rfl⟩
    obtain ⟨B, hB⟩ := k62
      hc0 hp0 hL0 hc1 hp1 hL1 aie ajd A
    exact ⟨B, hB⟩
  · rintro ⟨A, rfl⟩
    obtain ⟨B, hB⟩ := uvJ
      hc0 hp0 hL0 hc1 hp1 hL1 aie ajd A
    exact ⟨B, hB⟩
end Lipschitz
theorem uvM
    (hc0 : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 c0)
    (hp0 : Function.Periodic c0 c9)
    (hc1 : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 c1)
    (hp1 : Function.Periodic c1 c9)
    (aie ajd : aZI) :
    eqN g (c0 ∘ aie.map) (c1 ∘ ajd.map) =
      eqN g c0 c1 :=
  uvL hc0.continuous hp0
    (fJ5 g hc0 hp0) hc1.continuous hp1
    (fJ5 g hc1 hp1) aie ajd
theorem juN
    (hc0 : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 c0)
    (hp0 : Function.Periodic c0 c9)
    (hc1 : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 c1)
    (hp1 : Function.Periodic c1 c9)
    (aie ajd : aZI) :
    aMt g (c0 ∘ aie.map) (c1 ∘ ajd.map) =
      aMt g c0 c1 := by
  unfold aMt
  rw [uvM hc0 hp0 hc1 hp1 aie ajd]
end PoincareMT.M64
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.M64
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
  {t : ℝ} {sigma : ℝ → ℝ}
theorem laH
    (hc : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun y => c y t))
    (oO : Qi ℝ 1 sigma) (hmono : Monotone sigma)
    (A : ℝ → ℝ) (hA : Qe (fun y => A y * oc F c t y))
    (alpha beta : ℝ) :
    (∫ x in alpha..beta,
      A (sigma x) * oc F (fun y s => c (sigma y) s) t x) =
      ∫ y in sigma alpha..sigma beta, A y * oc F c t y := by
  calc
    _ = ∫ x in alpha..beta,
        (A (sigma x) * oc F c t (sigma x)) * deriv sigma x := by
      apply intervalIntegral.integral_congr
      intro x _hx
      dsimp only
      rw [u9.cr5 F c (hc (sigma x))
        (oO.differentiable (by norm_num) x).hasDerivAt hmono.deriv_nonneg]
      ring
    _ = _ := intervalIntegral.integral_comp_mul_deriv
      (fun x _hx => (oO.differentiable (by norm_num) x).hasDerivAt)
      oO.continuous_deriv_one.continuousOn hA
theorem uvN
    (hc : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun y => c y t))
    (hv : Qe (oc F c t))
    (oO : Qi ℝ 1 sigma) (hmono : Monotone sigma)
    (alpha beta : ℝ) :
    akH F (fun y s => c (sigma y) s) t alpha beta =
      akH F c t (sigma alpha) (sigma beta) := by
  simpa only [akH, one_mul] using
    laH F c hc oO hmono
      (fun _ => 1) (by simpa only [one_mul] using hv) alpha beta
theorem uvO
    (hc : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun y => c y t))
    (sigma : aZI) (oO : Qi ℝ 1 sigma.map)
    (A : ℝ → ℝ) (hA : Qe (fun y => A y * oc F c t y))
    (hper : Function.Periodic (fun y => A y * oc F c t y) c9)
    (q : ℝ) :
    (∫ x in q..q + c9,
      A (sigma.map x) * oc F (fun y s => c (sigma.map y) s) t x) =
      ∫ y in (0 : ℝ)..c9, A y * oc F c t y := by
  rw [laH F c hc oO sigma.monotone A hA,
    sigma.bz4]
  simpa only [zero_add] using hper.intervalIntegral_add_eq (sigma.map q) 0
theorem uvP
    (hc : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun y => c y t))
    (hp : Function.Periodic (fun y => c y t) c9)
    (sigma : aZI) (oO : Qi ℝ 1 sigma.map) :
    aik F (fun y s => c (sigma.map y) s) t = aik F c t := by
  have hv : Qe (oc F c t) :=
    M04.bR2 (F.metric t) hc
  have aev := grO (hc.mdifferentiable one_ne_zero) hp
  have oM : Function.Periodic (oc F c t) c9 := by
    intro x
    unfold oc
    have hvx : jV (fun y => c y t) (x + c9) =
        jV (fun y => c y t) x := aev x
    have hpx : c (x + c9) t = c x t := hp x
    erw [hvx, hpx]
  simpa only [aik, zero_add, one_mul] using
    uvO F c (hc.mdifferentiable one_ne_zero) sigma oO
      (fun _ => 1) (by simpa only [one_mul] using hv)
      (by simpa only [one_mul] using oM) 0
end PoincareMT.M64
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem uu2
    (F : bY n M (Icc a b)) {c0 c1 : ℝ → ℝ → M}
    (hc0 : akG F c0 (Icc a b))
    (hc1 : akG F c1 (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b)
    (aie ajd : aZI)
    (bb1 : ContDiff ℝ 1 aie.map) (bCk : ContDiff ℝ 1 ajd.map)
    (A : agw (F.metric t)
      ((fun x => c0 x t) ∘ aie.map) ((fun x => c1 x t) ∘ ajd.map))
    (hA : ContMDiffOn (𝓡 2) (𝓡 n) 1 A.map pJ) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      (∀ s ∈ Ioo (-epsilon) epsilon, t + s ∈ Ioo a b) ∧
      ∃ v : ℝ → aW → M,
        (∀ p, v 0 p = A.map p) ∧
        (∀ s x y, v s (g8 (x + c9) y) = v s (g8 x y)) ∧
        (∀ s ∈ Ioo (-epsilon) epsilon, ∀ x,
          v s (g8 x 0) = c0 (aie.map x) (t + s)) ∧
        (∀ s ∈ Ioo (-epsilon) epsilon, ∀ x,
          v s (g8 x 1) = c1 (ajd.map x) (t + s)) ∧
        (∀ x, jV (n := n) (fun s => v s (g8 x 0)) 0 =
          adK F c0 t (aie.map x)) ∧
        (∀ x, jV (n := n) (fun s => v s (g8 x 1)) 0 =
          adK F c1 t (ajd.map x)) ∧
        (∀ s ∈ Ioo (-epsilon) epsilon, ∀ g' : RiemannianMetric n M,
          ∃ B : agw g' ((fun x => c0 x (t + s)) ∘ aie.map)
              ((fun x => c1 x (t + s)) ∘ ajd.map),
            EqOn B.map (v s) pJ ∧ B.area = cfH g' (v s)) ∧
        (∀ r : ℝ,
          let E := fun s p => aE9 (F.metric (t + s)) r (v s) p
          IntegrableOn (fun p => deriv (fun s => E s p) 0) pJ volume ∧
            HasDerivAt (fun s => ∫ p in pJ, E s p)
              (∫ p in pJ, deriv (fun s => E s p) 0) 0) ∧
        ∃ d : ℕ, ∃ h : aW → EuclideanSpace ℝ (Fin d),
          ContDiffOn ℝ 1 h pJ ∧
          ∃ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O ∧ MapsTo h pJ O ∧
            ∃ dQ : ℝ × EuclideanSpace ℝ (Fin d) → M,
              ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 d)) (𝓡 n) ∞ dQ
                (Ioo (-epsilon) epsilon ×ˢ O) ∧ v = fun s p => dQ (s, h p) := by
  obtain ⟨oB, aQs, bvo, L0, hL0, f0, hf0, hp0, fKv, lay⟩ :=
    oAT F hc0 ht aie bb1
  obtain ⟨cQE, dmH, -, L1, hL1, f1, hf1, hp1, fKw, laz⟩ :=
    oAT F hc1 ht ajd bCk
  let epsilon := min oB cQE
  have hepsilon : 0 < epsilon := lt_min aQs dmH
  have ceI : Ioo (-epsilon) epsilon ⊆ Ioo (-oB) oB := by
    intro s hs
    exact ⟨(neg_le_neg (min_le_left _ _)).trans_lt hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have dOX : Ioo (-epsilon) epsilon ⊆ Ioo (-cQE) cQE := by
    intro s hs
    exact ⟨(neg_le_neg (min_le_right _ _)).trans_lt hs.1, hs.2.trans_le (min_le_right _ _)⟩
  have hzero : (0 : ℝ) ∈ Ioo (-epsilon) epsilon := ⟨by linarith, hepsilon⟩
  have fcG : f0 0 ∘ L0.map = (fun x => c0 x t) ∘ aie.map := by
    funext x
    simpa only [Function.comp_apply, add_zero] using fKv 0 (ceI hzero) x
  have jm5 : f1 0 ∘ L1.map = (fun x => c1 x t) ∘ ajd.map := by
    funext x
    simpa only [Function.comp_apply, add_zero] using fKw 0 (dOX hzero) x
  have hstart : ∃ B : agw (F.metric t) (f0 0 ∘ L0.map) (f1 0 ∘ L1.map),
      B.map = A.map := by
    rw [fcG, jm5]
    exact ⟨A, rfl⟩
  obtain ⟨A', hA'⟩ := hstart
  have b0A : ContMDiffOn (𝓡 2) (𝓡 n) 1 A'.map pJ := by
    rw [hA']
    exact hA
  obtain ⟨d, h, hh, delta, hdelta, O, hO, hmap, dQ, aaV, hbase, p8,
      jG, j4, acg⟩ := uu3 f0 f1 L0 L1
    hL0 hL1 A' b0A hepsilon (hf0.mono (prod_mono_left ceI))
      (hf1.mono (prod_mono_left dOX)) hp0 hp1
  let eta := min delta epsilon
  have jh : 0 < eta := lt_min hdelta hepsilon
  have dMR : Ioo (-eta) eta ⊆ Ioo (-delta) delta := by
    intro s hs
    exact ⟨(neg_le_neg (min_le_left _ _)).trans_lt hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have bSG : Ioo (-eta) eta ⊆ Ioo (-epsilon) epsilon := by
    intro s hs
    exact ⟨(neg_le_neg (min_le_right _ _)).trans_lt hs.1, hs.2.trans_le (min_le_right _ _)⟩
  have htime (s : ℝ) (hs : s ∈ Ioo (-eta) eta) : t + s ∈ Ioo a b :=
    bvo s (ceI (bSG hs))
  let v := fun s p => dQ (s, h p)
  refine ⟨eta, jh, htime, v, ?_, p8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact (hbase p).trans (congrFun hA' p)
  · intro s hs x
    exact (jG s x).trans (fKv s (ceI (bSG hs)) x)
  · intro s hs x
    exact (j4 s x).trans (fKw s (dOX (bSG hs)) x)
  · intro x
    have heq : (fun s => v s (g8 x 0)) = fun s => f0 s (L0.map x) :=
      funext fun s => jG s x
    exact (congrArg (fun f : ℝ → M =>
      (jV (n := n) f 0 : EuclideanSpace ℝ (Fin n))) heq).trans (lay x)
  · intro x
    have heq : (fun s => v s (g8 x 1)) = fun s => f1 s (L1.map x) :=
      funext fun s => j4 s x
    exact (congrArg (fun f : ℝ → M =>
      (jV (n := n) f 0 : EuclideanSpace ℝ (Fin n))) heq).trans (laz x)
  · intro s hs g'
    have hlo : f0 s ∘ L0.map = (fun x => c0 x (t + s)) ∘ aie.map :=
      funext fun x => fKv s (ceI (bSG hs)) x
    have hhi : f1 s ∘ L1.map = (fun x => c1 x (t + s)) ∘ ajd.map :=
      funext fun x => fKw s (dOX (bSG hs)) x
    have hB := acg s (dMR hs) g'
    rw [hlo, hhi] at hB
    exact hB
  · intro r
    exact oAU F t jh htime hO dQ
      (aaV.mono (prod_mono_left dMR)) r hh.contMDiffOn hmap
  · exact ⟨d, h, hh, O, hO, hmap, dQ, aaV.mono (prod_mono_left dMR), rfl⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem uuO
    (F : bY n M (Icc a b)) {c : ℝ → ℝ → M}
    (hc : akG F c (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b)
    (sigma : aZI) (oO : Qi ℝ 1 sigma.map) :
    ∃ (d : ℝ → M) (L : aZI),
      Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ d ∧ Function.Periodic d c9 ∧
      (∀ x, jV (n := n) d x ≠ 0) ∧ Qi ℝ 1 L.map ∧
      (∀ x, d (L.map x) = c (sigma.map x) t) ∧
      ∀ x, ((F.metric t).cV (d (L.map x))
          (jV (n := n) d (L.map x)))⁻¹ •
        adf (F.connection t) d
          (fun y => ((F.metric t).cV (d y) (jV (n := n) d y))⁻¹ •
            jV (n := n) d y) (L.map x) =
          adK F c t (sigma.map x) := by
  classical
  let : Nonempty M := ⟨c 0 t⟩
  have hi := u9.fHY F isCompact_univ
    (ht.1.trans ht.2) le_rfl (Or.inl rfl) hc
  let tau := (a + t) / 2
  let s := (t + b) / 2
  have hat : a < tau := by dsimp only [tau]; linarith [ht.1]
  have htt : tau < t := by dsimp only [tau]; linarith [ht.1]
  have hts : t < s := by dsimp only [s]; linarith [ht.2]
  have hsb : s < b := by dsimp only [s]; linarith [ht.2]
  have abC : Icc tau s ⊆ Icc a b := Icc_subset_Icc hat.le hsb.le
  have ht' : t ∈ Icc tau s := ⟨htt.le, hts.le⟩
  obtain ⟨phi, d, jw, -, hpos, hshift, hd, hds, hrel⟩ :=
    u9.jpR F isCompact_univ hc hi hat (htt.trans hts) abC
  have b9Y : ContDiff ℝ 1 phi := jw.of_le (by norm_num)
  obtain ⟨H, hH⟩ := oAY b9Y
    (strictMono_of_deriv_pos hpos).monotone hshift
  let L := H.comp sigma
  have laA : Qi ℝ 1 L.map := by
    change ContDiff ℝ 1 (H.map ∘ sigma.map)
    rw [hH]
    exact b9Y.comp oO
  have kq (x : ℝ) : adK F d t (phi x) =
      adK F c t x := by
    have hdt : t ∈ interior (Icc tau s) := by
      simpa only [interior_Icc] using (show t ∈ Ioo tau s from ⟨htt, hts⟩)
    have hct : t ∈ interior (Icc a b) := by simpa only [interior_Icc] using ht
    rw [← hd.1.equation t hdt (phi x), ← hc.equation t hct x]
    have heq : (fun z => d (phi x) z) =ᶠ[𝓝 t] fun z => c x z := by
      filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo tau s from ⟨htt, hts⟩)] with z hz
      exact (hrel z (Ioo_subset_Icc_self hz) x).symm
    exact congrArg (fun T : ℝ →L[ℝ] Qa ℝ (Fin n) => T 1)
      (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n))
  refine ⟨fun x => d x t, L, hds t ht', hd.1.periodic t ht',
    hd.1.immersed t ht', laA, ?_, ?_⟩
  · intro x
    change d (H.map (sigma.map x)) t = _
    rw [hH]
    exact (hrel t ht' (sigma.map x)).symm
  · intro x
    change adK F d t (H.map (sigma.map x)) = _
    rw [hH]
    exact kq (sigma.map x)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open abq ah8
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem ud8
    (A : agw g c0 c1) {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt g c0 c1)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (b : M) {U : Set aW} (hU : IsOpen U)
    (dPL : U ⊆ ay3)
    (hf : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.map U)
    (hfU : MapsTo A.map U (extChartAt (𝓡 n) b).source)
    (V : aW → EuclideanSpace ℝ (Fin n)) (hV : ContDiff ℝ ∞ V)
    (hcompact : HasCompactSupport V) (hsupport : tsupport V ⊆ U) :
    let u := (extChartAt (𝓡 n) b) ∘ A.map
    let B := g.c7 (extChartAt (𝓡 n) b).symm
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    (∫ z : aW,
      r * B (u z) (aco (aaZ B) u V (e 0) z)
        (fderiv ℝ u z (e 0)) +
      r⁻¹ * B (u z) (aco (aaZ B) u V (e 1) z)
        (fderiv ℝ u z (e 1))) = 0 := by
  let u := (extChartAt (𝓡 n) b) ∘ A.map
  let B := g.c7 (extChartAt (𝓡 n) b).symm
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let J := fun z =>
    r * B (u z) (aco (aaZ B) u V (e 0) z)
      (fderiv ℝ u z (e 0)) +
    r⁻¹ * B (u z) (aco (aaZ B) u V (e 1) z)
      (fderiv ℝ u z (e 1))
  let c := chartAt (EuclideanSpace ℝ (Fin n)) b
  let v := q6.fay c U A.map V
  have bLD : MapsTo A.map U c.source := by
    simpa only [c, extChartAt_source] using hfU
  obtain ⟨epsilon, hepsilon, hv, lC, aGd⟩ :=
    ueo A b hU dPL hf bLD
      V hV hcompact hsupport
  have hcenter : ∀ p, v (0, p) = A.map p :=
    q6.nVa c U A.map V bLD
  have ous (s : ℝ) (z : aW) (hz : z ∉ tsupport V) :
      v (s, z) = A.map z :=
    ouu A b bLD V s hz
  have hfix (s : ℝ) (_hs : s ∈ Ioo (-epsilon) epsilon)
      (z : aW) (hz : z ∉ tsupport V) : v (s, z) = v (0, z) := by
    rw [hcenter]
    exact ous s z hz
  have cZN : tsupport V ⊆ pJ :=
    (hsupport.trans dPL).trans h6N
  have a8G := udM
    A hr ai4 aD2 hepsilon hU hcompact hsupport cZN hv
      aGd hcenter hfix
  have hint (s : ℝ) (hs : s ∈ Ioo (-epsilon) epsilon) :
      IntegrableOn (aE9 g r (fun z => v (s, z)))
        pJ volume := by
    obtain ⟨C, hC⟩ := aGd s hs
    exact (C.fJ6 r).congr
      (h6L g r hC)
  have ajC := ot8 g r
    hepsilon hU hcompact hsupport cZN hv hfix hint
  let E := fun q : ℝ × aW => aE9 g r (fun z => v (q.1, z)) q.2
  let D := fun q : ℝ × aW => E q - E (0, q.2)
  have hzero : (0 : ℝ) ∈ Ioo (-epsilon) epsilon := ⟨by linarith, hepsilon⟩
  have jU : ∀ s ∈ Ioo (-epsilon) epsilon, ∀ z ∈ U,
      v (s, z) ∈ (extChartAt (𝓡 n) b).source ∧
        extChartAt (𝓡 n) b (v (s, z)) =
          extChartAt (𝓡 n) b (A.map z) + s • V z := by
    simpa only [extChartAt_source, extChartAt_coe, modelWithCornersSelf_coe,
      Function.id_comp] using lC
  have asP (s : ℝ) (z : aW) (hz : z ∉ tsupport V) : D (s, z) = 0 := by
    apply sub_eq_zero.mpr
    apply k6Z g r
    filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds hz] with y hy
    exact (ous s y hy).trans (hcenter y).symm
  have hderiv (z : aW) : fderiv ℝ D (0, z) (1, 0) = J z := by
    by_cases hz : z ∈ U
    · have hEp : ContDiffAt ℝ ∞ E (0, z) :=
        k60 g r
          (hv.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨hzero, hz⟩))
      have r8 : ContDiffAt ℝ ∞ (fun q : ℝ × aW => ((0 : ℝ), q.2))
          (0, z) := contDiffAt_const.prodMk contDiffAt_snd
      have dPM : ContDiffAt ℝ ∞ (fun q : ℝ × aW => E (0, q.2))
          (0, z) := ContDiffAt.comp (f := fun q : ℝ × aW => (0, q.2))
            (g := E) (0, z) hEp r8
      have hDp : ContDiffAt ℝ ∞ D (0, z) := hEp.sub dPM
      have hpoint := udE g r b A.map hU
        hf hfU V hV hepsilon hv jU z hz
      exact ((hDp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (l := D) (f := fun s : ℝ => (s, z)) 0
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z))).unique
            (hpoint.sub_const (E (0, z)))
    · have hout : z ∉ tsupport V := fun h => hz (hsupport h)
      have hJ : J z = 0 := by
        simp only [J, aco, image_eq_zero_of_notMem_tsupport hout,
          fderiv_of_notMem_tsupport (𝕜 := ℝ) hout, zero_apply,
          map_zero, add_zero, mul_zero]
      have b90 : D =ᶠ[𝓝 (0, z)] (fun _ => (0 : ℝ)) := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport V).isOpen_compl.mem_nhds hout)] with q hq
        exact asP q.1 q.2 hq
      simp only [b90.fderiv_eq, fderiv_const_apply, zero_apply, hJ]
  change (∫ z : aW, J z) = 0
  calc
    _ = ∫ z : aW, fderiv ℝ D (0, z) (1, 0) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => (hderiv z).symm
    _ = 0 := ajC.2.unique a8G
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
local notation "P" => c9
local notation "a" => c9 / 2
def eM8 (f : ℝ → ℝ) : ℤ :=
  ⌊f a / P⌋
def cQB (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x + a) - (eM8 f : ℝ) * P
theorem oyH
    {f : ℝ → ℝ} (hf : Monotone f) :
    Monotone (cQB f) := by
  intro x y hxy
  simpa only [cQB, add_comm x a, add_comm y a] using
    sub_le_sub_right (hf (add_le_add_right hxy a)) _
theorem oyI
    {f : ℝ → ℝ} (hf : ∀ x, f (x + P) = f x + P) (x : ℝ) :
    cQB f (x + P) =
      cQB f x + P := by
  dsimp [cQB]
  rw [show x + P + a = (x + a) + P by ring, hf]
  ring
theorem oyJ
    {f : ℝ → ℝ} :
    cQB f 0 ∈ Ico (0 : ℝ) P := by
  have hP : 0 < P := by unfold c9; positivity
  have hlo : (eM8 f : ℝ) ≤ f a / P :=
    Int.floor_le _
  have hhi : f a / P < (eM8 f : ℝ) + 1 := by
    exact_mod_cast Int.lt_floor_add_one (f a / P)
  simp only [cQB, zero_add]
  change f a - (eM8 f : ℝ) * P ∈ Ico (0 : ℝ) P
  constructor
  · have h := (le_div_iff₀ hP).mp hlo
    change (eM8 f : ℝ) * P ≤ f a at h
    exact sub_nonneg.mpr h
  · have h := (div_lt_iff₀ hP).mp hhi
    apply sub_lt_iff_lt_add.mpr
    convert h using 1
    ring
theorem k82
    {X : Type*} {c : ℝ → X} (hc : Function.Periodic c P)
    {f : ℝ → ℝ} (x : ℝ) :
    c (cQB f x) = c (f (x + a)) := by
  dsimp [cQB]
  exact hc.sub_int_mul_eq (eM8 f)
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
variable {C : Type*} [Qk C] [Ja ℝ C]
def aYN {M : Type*} (P : C → M)
    (r : ℝ) (v0 : C)
    (v : ℝ → C) (x z : aW) : M :=
  P (asZ r v0 v (bLy x z).1 (bLy x z).2)
def aTu {E : Type*} [Qk E] [Ja ℝ E]
    (g : C → E) (r : ℝ)
    (v0 : C) (v d : ℝ → C)
    (x : aW) (i : Fin 2) (z : aW) : E :=
  aW4 g r v0 v d (bLy x z).1 (bLy x z).2 i
theorem jsC {M : Type*} (P : C → M)
    (r : ℝ) (v0 : C)
    (v : ℝ → C) (x : aW) {p : ℝ × ℝ}
    (hp : p ∈ polarCoord.target) :
    aYN P r v0 v x (ad2 x p) = P (asZ r v0 v p.1 p.2) := by
  simp only [aYN, h5j x hp]
theorem fJe {E : Type*} [Qk E] [Ja ℝ E]
    (g : C → E) (r : ℝ)
    (v0 : C) (v d : ℝ → C)
    (x : aW) (i : Fin 2) {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    aTu g r v0 v d x i (ad2 x p) =
      aW4 g r v0 v d p.1 p.2 i := by
  simp only [aTu, h5j x hp]
end PoincareMT.bs8
end
end
section
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace PoincareMT.bs8
open aqW
variable {C : Type*} [Qk C] [Ja ℝ C]
noncomputable def cad (g : C → ℝ)
    (r : ℝ) (v0 : C) (v : ℝ → C)
    (x : aW) (test : aW → ℝ) (i : Fin 2) (s θ : ℝ) : ℝ :=
  s * Proofs.lT.lO θ i * g (asZ r v0 v s θ) *
    test (ad2 x (s, θ))
noncomputable def bg3 (g : C → ℝ)
    (r : ℝ) (v0 : C) (v : ℝ → C)
    (x : aW) (test : aW → ℝ) (i : Fin 2) (s θ : ℝ) : ℝ :=
  Proofs.lT.aoc θ i * g (asZ r v0 v s θ) *
    test (ad2 x (s, θ))
private theorem k3R (A : aW →L[ℝ] ℝ) (θ : ℝ) (i : Fin 2) :
    Proofs.lT.lO θ i * A (Proofs.lT.lO θ) +
      Proofs.lT.aoc θ i * A (Proofs.lT.aoc θ) =
        A (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  have hframe : Proofs.lT.lO θ i • Proofs.lT.lO θ +
      Proofs.lT.aoc θ i • Proofs.lT.aoc θ =
        EuclideanSpace.basisFun (Fin 2) ℝ i := by
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [Proofs.lT.lO, Proofs.lT.aoc, EuclideanSpace.single] <;>
      nlinarith [Real.cos_sq_add_sin_sq θ]
  calc
    _ = A (Proofs.lT.lO θ i • Proofs.lT.lO θ +
        Proofs.lT.aoc θ i • Proofs.lT.aoc θ) := by
      simp only [map_add, map_smul, smul_eq_mul]
    _ = _ := congrArg A hframe
theorem h5z {g : C → ℝ}
    (r : ℝ) (v0 : C) (v : ℝ → C)
    (x : aW) (test : aW → ℝ) (i : Fin 2) (s θ : ℝ)
    (hg : Qm ℝ g (asZ r v0 v s θ))
    (ht : Qm ℝ test (ad2 x (s, θ))) :
    Qp (fun q => cad g r v0 v x test i q θ)
      (Proofs.lT.lO θ i * g (asZ r v0 v s θ) *
          test (ad2 x (s, θ)) +
        s * Proofs.lT.lO θ i *
          (r⁻¹ * fderiv ℝ g (asZ r v0 v s θ) (v θ - v0) *
              test (ad2 x (s, θ)) +
            g (asZ r v0 v s θ) *
              fderiv ℝ test (ad2 x (s, θ)) (Proofs.lT.lO θ))) s := by
  have hp : Qp (fun q => ad2 x (q, θ)) (Proofs.lT.lO θ) s := by
    simpa only [ad2, one_smul, id_eq] using
      ((hasDerivAt_id s).smul_const (Proofs.lT.lO θ)).const_add x
  have af3 := ht.hasFDerivAt.comp_hasDerivAt s hp
  have hcone := k3q r v0 v s θ hg
  have hprod := (((hasDerivAt_id s).mul_const (Proofs.lT.lO θ i)).mul
    hcone).mul af3
  change HasDerivAt (fun q => cad g r v0 v x test i q θ) _ s at hprod
  convert! hprod using 1
  simp only [Function.comp_def, Pi.mul_apply, smul_eq_mul, one_mul, id_eq]
  ring
theorem k3S {g : C → ℝ}
    (r : ℝ) (v0 : C)
    (v d : ℝ → C) (x : aW)
    (test : aW → ℝ) (i : Fin 2) (s θ : ℝ)
    (hv : Qp v (d θ) θ)
    (hg : Qm ℝ g (asZ r v0 v s θ))
    (ht : Qm ℝ test (ad2 x (s, θ))) :
    Qp (fun q => bg3 g r v0 v x test i s q)
      (-Proofs.lT.lO θ i * g (asZ r v0 v s θ) *
          test (ad2 x (s, θ)) +
        Proofs.lT.aoc θ i *
          ((s / r) * fderiv ℝ g (asZ r v0 v s θ) (d θ) *
              test (ad2 x (s, θ)) +
            g (asZ r v0 v s θ) * s *
              fderiv ℝ test (ad2 x (s, θ)) (Proofs.lT.aoc θ))) θ := by
  have hc : Qp (fun q => asZ r v0 v s q) ((s / r) • d θ) θ := by
    simpa +instances only [asZ, Pi.smul_apply] using!
      ((hv.sub_const v0).const_smul (s / r)).const_add v0
  have hcone := hg.hasFDerivAt.comp_hasDerivAt θ hc
  have hp : Qp (fun q => ad2 x (s, q)) (s • Proofs.lT.aoc θ) θ :=
    ((Proofs.lT.b4w θ).const_smul s).const_add x
  have af3 := ht.hasFDerivAt.comp_hasDerivAt θ hp
  have hτ := (EuclideanSpace.proj i : aW →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt θ
    (k2j θ)
  change HasDerivAt (fun q => Proofs.lT.aoc q i) (-Proofs.lT.lO θ i) θ at hτ
  have hprod := (hτ.mul hcone).mul af3
  change HasDerivAt (fun q => bg3 g r v0 v x test i s q) _ θ at hprod
  convert! hprod using 1
  simp only [Function.comp_def, Pi.mul_apply, map_smul, smul_eq_mul]
  ring
theorem gs9 {g : C → ℝ}
    (r : ℝ) (v0 : C)
    (v d : ℝ → C) (x : aW)
    (test : aW → ℝ) (i : Fin 2) (s θ : ℝ)
    (hv : Qp v (d θ) θ)
    (hg : Qm ℝ g (asZ r v0 v s θ))
    (ht : Qm ℝ test (ad2 x (s, θ))) :
    deriv (fun q => cad g r v0 v x test i q θ) s +
        deriv (fun q => bg3 g r v0 v x test i s q) θ =
      s * (aW4 g r v0 v d s θ i * test (ad2 x (s, θ)) +
        g (asZ r v0 v s θ) *
          fderiv ℝ test (ad2 x (s, θ)) (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  rw [(h5z r v0 v x test i s θ hg ht).deriv,
    (k3S r v0 v d x test i s θ hv hg ht).deriv]
  simp only [aW4, smul_eq_mul, div_eq_mul_inv]
  have hframe := k3R (fderiv ℝ test (ad2 x (s, θ))) θ i
  linear_combination s * g (asZ r v0 v s θ) * hframe
end PoincareMT.bs8
end
end
section
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace PoincareMT.bs8
open aqW
variable {C : Type*} [Qk C] [Ja ℝ C]
variable {E : Type*} [Qk E] [Ja ℝ E]
private theorem k3O
    (g : C → E)
    (r : ℝ) (v0 : C)
    (v d : ℝ → C) (s θ : ℝ) (i : Fin 2) {K ρ : ℝ}
    (hK : 0 ≤ K) (hg : ‖fderiv ℝ g (asZ r v0 v s θ)‖ ≤ K)
    (h0 : ‖v0‖ ≤ ρ) (hv : ‖v θ‖ ≤ ρ) :
    ‖aW4 g r v0 v d s θ i‖ ≤ |r⁻¹| * K * (2 * ρ + ‖d θ‖) := by
  let A := fderiv ℝ g (asZ r v0 v s θ)
  have he : |Proofs.lT.lO θ i| ≤ 1 := by
    fin_cases i
    · exact Real.abs_cos_le_one θ
    · exact Real.abs_sin_le_one θ
  have hτ : |Proofs.lT.aoc θ i| ≤ 1 := by
    fin_cases i
    · change |-Real.sin θ| ≤ 1
      simpa only [abs_neg] using Real.abs_sin_le_one θ
    · exact Real.abs_cos_le_one θ
  have hA (z : C) : ‖A z‖ ≤ K * ‖z‖ :=
    (A.le_opNorm z).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg z))
  have hsub : ‖v θ - v0‖ ≤ 2 * ρ := by
    exact (norm_sub_le _ _).trans (by linarith)
  change ‖r⁻¹ • (Proofs.lT.lO θ i • A (v θ - v0) +
    Proofs.lT.aoc θ i • A (d θ))‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |r⁻¹| * (‖Proofs.lT.lO θ i • A (v θ - v0)‖ +
        ‖Proofs.lT.aoc θ i • A (d θ)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
    _ ≤ |r⁻¹| * (‖A (v θ - v0)‖ + ‖A (d θ)‖) := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_of_le_one_left (norm_nonneg _) he)
          (mul_le_of_le_one_left (norm_nonneg _) hτ)) (abs_nonneg _)
    _ ≤ |r⁻¹| * (K * (2 * ρ) + K * ‖d θ‖) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact add_le_add ((hA _).trans (mul_le_mul_of_nonneg_left hsub hK)) (hA _)
    _ = _ := by ring
theorem dPr
    {g : C → E}
    {v : ℝ → C} {v0 : C}
    {r ρ a b : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hv : Qd v (Icc a b))
    (hg : Qq ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (hvb : MapsTo v (Icc a b) (closedBall 0 ρ)) :
    Qd (fun p : ℝ × ℝ => g (asZ r v0 v p.1 p.2))
        (Icc 0 r ×ˢ Icc a b) ∧
      Qd (fun p : ℝ × ℝ => fderiv ℝ g (asZ r v0 v p.1 p.2))
        (Icc 0 r ×ˢ Icc a b) := by
  have hvp : Qd (fun p : ℝ × ℝ => v p.2) (Icc 0 r ×ˢ Icc a b) :=
    hv.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hc : Qd (fun p : ℝ × ℝ => asZ r v0 v p.1 p.2)
      (Icc 0 r ×ˢ Icc a b) :=
    continuousOn_const.add ((continuous_fst.continuousOn.div_const r).smul
      (hvp.sub continuousOn_const))
  have hmaps : MapsTo (fun p : ℝ × ℝ => asZ r v0 v p.1 p.2)
      (Icc 0 r ×ˢ Icc a b) (ball 0 (2 * ρ)) := by
    intro p hp
    exact (closedBall_subset_ball (by linarith))
      (cfI hr h0 (hvb hp.2) hp.1)
  exact ⟨hg.continuousOn.comp hc hmaps,
    (hg.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp hc hmaps⟩
theorem eL7
    {g : C → E}
    {v d : ℝ → C} {v0 : C}
    {r ρ a b K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Qd v (Icc a b))
    (hg : Qq ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (hvb : MapsTo v (Icc a b) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc a b)))
    (hD : ∀ y ∈ closedBall (0 : C) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (i : Fin 2) :
    MemLp (fun p : ℝ × ℝ => aW4 g r v0 v d p.1 p.2 i) 2
      (volume.restrict (Icc 0 r ×ˢ Icc a b)) := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc a b
  have hS : Qr S := measurableSet_Icc.prod measurableSet_Icc
  let : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hvp : Qd (fun p : ℝ × ℝ => v p.2 - v0) S :=
    (hv.comp continuous_snd.continuousOn (fun _ hp => hp.2)).sub continuousOn_const
  have hA : AEStronglyMeasurable
      (fun p : ℝ × ℝ => fderiv ℝ g (asZ r v0 v p.1 p.2))
      (volume.restrict S) :=
    (dPr hr hρ hv hg h0 hvb).2.aestronglyMeasurable hS
  have hdp : MemLp (fun p : ℝ × ℝ => d p.2) 2 (volume.restrict S) := by
    have h := hd.comp_snd (volume.restrict (Icc (0 : ℝ) r))
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  have bdo : Qe (fun q :
      (C →L[ℝ] E) ×
        C => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hrad := bdo.comp_aestronglyMeasurable (hA.prodMk (hvp.aestronglyMeasurable hS))
  have hang := bdo.comp_aestronglyMeasurable (hA.prodMk hdp.1)
  have he : Qe (fun p : ℝ × ℝ => Proofs.lT.lO p.2 i) := by
    fin_cases i
    · exact Real.continuous_cos.comp continuous_snd
    · exact Real.continuous_sin.comp continuous_snd
  have hτ : Qe (fun p : ℝ × ℝ => Proofs.lT.aoc p.2 i) := by
    fin_cases i
    · exact (Real.continuous_sin.comp continuous_snd).neg
    · exact Real.continuous_cos.comp continuous_snd
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ => aW4 g r v0 v d p.1 p.2 i) (volume.restrict S) :=
    ((he.aestronglyMeasurable.smul hrad).add
      (hτ.aestronglyMeasurable.smul hang)).const_smul r⁻¹
  have arJ : MemLp (fun p : ℝ × ℝ => |r⁻¹| * K * (2 * ρ + ‖d p.2‖)) 2
      (volume.restrict S) :=
    ((memLp_const (2 * ρ)).add hdp.norm).const_mul (|r⁻¹| * K)
  apply arJ.mono' hm
  filter_upwards [ae_restrict_mem hS] with p hp
  exact k3O g r v0 v d p.1 p.2 i hK
    (hD _ (cfI hr h0 (hvb hp.2) hp.1))
    (mem_closedBall_zero_iff.mp h0) (mem_closedBall_zero_iff.mp (hvb hp.2))
end PoincareMT.bs8
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric Topology
open scoped Topology Manifold
namespace PoincareMT.amP
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem ug4
    (A : amP (n := n) e c0 c1)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qe B) (hei : IsEmbedding e)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound) (hpos : ∀ q v, 0 ≤ B q v v)
    {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * B q v v)
    {I : Set ℝ} {width C0 : ℝ} (hw : 0 < width) (hC0 : 0 < C0)
    (ko : ∀ x ∈ I, width < x ∧ x + width < c9) (hw1 : width < 1)
    (hcomp : ∀ x ∈ I, ∀ epsilon R : ℝ, 0 < epsilon → R ≤ width →
      ∀ᵐ r ∂volume.restrict (Icc epsilon R),
        A.cHE B x r ≤ C0 * A.eMQ x r) :
    ∃ beta : ℝ, 0 < beta ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ x ∈ I, ∀ r ∈ Ioc (0 : ℝ) width,
        A.cHE B x r ≤ K * r ^ beta := by
  let L := C0 * (4 * C)
  have hL : 0 ≤ L := mul_nonneg hC0.le (mul_nonneg (by norm_num) hC)
  have hL2 : 0 < L + 2 := by linarith
  let q := (L + 1) / (L + 2)
  have hq : 0 < q := div_pos (by linarith) hL2
  have hq1 : q < 1 := (div_lt_one hL2).mpr (by linarith)
  have hstep (x : ℝ) (hx : x ∈ I) (rho : ℝ) (jD : rho ∈ Ioc (0 : ℝ) width) :
      A.cHE B x (rho * Real.exp (-1)) ≤ q * A.cHE B x rho := by
    let Y := A.cHE B x (rho * Real.exp (-1))
    let X := A.cHE B x rho
    have hmono := A.ozN B hB hei hb hpos x
    have hYX : Y ≤ X := hmono (mul_le_of_le_one_right jD.1.le
      (Real.exp_le_one_iff.mpr (by norm_num)))
    have adX := ur8 jD.1
      (hcomp x hx (rho * Real.exp (-1)) rho (mul_pos jD.1 (Real.exp_pos _)) jD.2)
    have hpoint : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
        Y ≤ C0 * A.eMQ x (rho * Real.exp (-s)) := by
      filter_upwards [adX, ae_restrict_mem measurableSet_Icc] with s hs hsI
      have cQ : rho * Real.exp (-1) ≤ rho * Real.exp (-s) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hsI.2])) jD.1.le
      exact (hmono cQ).trans hs
    obtain ⟨hi, cax⟩ := A.ur9 B hB hei hb hpos hC
      atg jD.1 (jD.2.trans_lt (ko x hx).1)
      (by linarith [(ko x hx).2, jD.2]) (jD.2.trans_lt hw1)
    have fem : Y ≤ C0 * ∫ s in Icc (0 : ℝ) 1,
        A.eMQ x (rho * Real.exp (-s)) := by
      have hh := integral_mono_ae (integrable_const Y) (hi.const_mul C0) hpoint
      rw [integral_const_mul] at hh
      simpa using hh
    have hY : Y ≤ L * (X - Y) := fem.trans
      ((mul_le_mul_of_nonneg_left cax hC0.le).trans_eq (by dsimp only [L, X, Y]; ring))
    change Y ≤ (L + 1) / (L + 2) * X
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hL2).mpr
    nlinarith
  obtain ⟨beta, aam, K, hK, aoK⟩ := oyl
    hw hq hq1 (A.energy_nonneg B hpos)
  refine ⟨beta, aam, K, hK, ?_⟩
  intro x hx r hr
  exact aoK (A.cHE B x)
    ((A.ozN B hB hei hb hpos x).monotoneOn _)
    (A.usa B hB hei hb hpos x width) (hstep x hx) r hr
end PoincareMT.amP
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Metric
open scoped Topology
namespace PoincareMT
theorem uhn {E : Type*} [PseudoMetricSpace E]
    {sigma : ℝ → ℝ} {c : ℝ → E} (oO : Qe sigma) (hc : Qe c)
    (x : ℝ) {eta delta : ℝ} (jh : 0 < eta) (hdelta : 0 < delta) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ y : ℝ, |y - x| < epsilon →
      sigma y - sigma x ∈ Ioo (-eta) eta ∧
        dist (c (sigma y)) (c (sigma x)) < delta / 2 := by
  obtain ⟨e1, he1, h1⟩ := Metric.continuousAt_iff.mp (oO.continuousAt (x := x)) eta jh
  obtain ⟨e2, he2, h2⟩ := Metric.continuousAt_iff.mp
    ((hc.comp oO).continuousAt (x := x)) (delta / 2) (by positivity)
  refine ⟨min e1 e2, lt_min he1 he2, ?_⟩
  intro y hy
  have hy1 : dist y x < e1 := by
    simpa only [Real.dist_eq] using hy.trans_le (min_le_left e1 e2)
  have hy2 : dist y x < e2 := by
    simpa only [Real.dist_eq] using hy.trans_le (min_le_right e1 e2)
  have u7 : |sigma y - sigma x| < eta := by
    simpa only [Real.dist_eq] using h1 hy1
  exact ⟨abs_lt.mp u7, h2 hy2⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "S" => interior pJ
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem guE
    {T : aW → aW} (hT : Differentiable ℝ T) (x s : ℝ) :
    Qp (fun y => T (g8 y s) 0)
      (fderiv ℝ T (g8 x s) e0 0) x := by
  have w8 : Qp (fun y : ℝ => g8 y s) e0 x := by
    convert! ((hasDerivAt_id x).smul_const e0).add_const (s • e1) using 1
    · funext y
      ext i
      fin_cases i <;> simp [g8]
    · simp
  have aak := (hT (g8 x s)).hasFDerivAt.comp_hasDerivAt x w8
  exact (EuclideanSpace.proj (0 : Fin 2) : aW →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    x aak
theorem ozj
    {T : aW → aW}
    (lZ : ∀ p, ‖fderiv ℝ T p - ContinuousLinearMap.id ℝ aW‖ ≤ 1 / 2)
    (p : aW) : 0 < fderiv ℝ T p e0 0 := by
  have hop := (fderiv ℝ T p - ContinuousLinearMap.id ℝ aW).le_opNorm e0
  have hnorm : ‖e0‖ = 1 := by simp
  rw [hnorm, mul_one] at hop
  have hc := (PiLp.norm_apply_le
    ((fderiv ℝ T p - ContinuousLinearMap.id ℝ aW) e0) (0 : Fin 2)).trans
      (hop.trans (lZ p))
  have fO : |fderiv ℝ T p e0 0 - 1| ≤ 1 / 2 := by
    simpa only [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
      PiLp.single_apply, ite_true, Real.norm_eq_abs] using hc
  have hh := (abs_le.mp fO).1
  linarith
theorem oAk
    {T : aW → aW} (hT : Differentiable ℝ T)
    (lZ : ∀ p, ‖fderiv ℝ T p - ContinuousLinearMap.id ℝ aW‖ ≤ 1 / 2)
    (s : ℝ) : Qz (fun x => T (g8 x s) 0) :=
  strictMono_of_hasDerivAt_pos (fun x => guE hT x s)
    (fun x => ozj lZ (g8 x s))
theorem utb
    {T : aW → aW} (hT : Differentiable ℝ T)
    (lZ : ∀ p, ‖fderiv ℝ T p - ContinuousLinearMap.id ℝ aW‖ ≤ 1 / 2)
    (kJ : ∀ p, T p 1 = p 1)
    (hzero : ∀ s, T (g8 0 s) = g8 0 s)
    (p8 : ∀ s, T (g8 c9 s) = g8 c9 s) :
    T ⁻¹' S = S := by
  ext p
  have hpoint : g8 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
  have hm := oAk hT lZ (p 1)
  have h0 : T (g8 0 (p 1)) 0 = 0 := by rw [hzero]; rfl
  have hP : T (g8 c9 (p 1)) 0 = c9 := by rw [p8]; rfl
  have hlo : 0 < T p 0 ↔ 0 < p 0 := by
    simpa only [h0, hpoint] using hm.lt_iff_lt (a := 0) (b := p 0)
  have hhi : T p 0 < c9 ↔ p 0 < c9 := by
    simpa only [hP, hpoint] using hm.lt_iff_lt (a := p 0) (b := c9)
  simp only [mem_preimage, aZJ, kJ, hlo, hhi]
theorem uqJ
    {eta rho : ℝ → ℝ} (jh : Qi ℝ ∞ eta)
    (p8 : Function.Periodic eta c9) (hzero : eta 0 = 0)
    (jD : Qi ℝ ∞ rho) (hcompact : Qy rho) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ t : ℝ, |t| < delta →
      ∃ T : aW ≃ₜ aW,
        (∀ x s, T (g8 x s) = g8 (x + t * eta x * rho s) s) ∧
        Qi ℝ ∞ T ∧ Qi ℝ ∞ T.symm ∧
        (∀ p, ‖fderiv ℝ T p - ContinuousLinearMap.id ℝ aW‖ ≤ 1 / 2) ∧
        T ⁻¹' S = S ∧
        (∀ s, Qz (fun x => T (g8 x s) 0)) ∧
        (∀ s, T (g8 0 s) = g8 0 s) ∧
        (∀ s, T (g8 c9 s) = g8 c9 s) ∧
        ∀ x s, T (g8 (x + c9) s) =
          T (g8 x s) + g8 c9 0 := by
  obtain ⟨delta, hd, aRK⟩ := usw
    jh p8 jD hcompact
  refine ⟨delta, hd, ?_⟩
  intro t ht
  obtain ⟨T, hT, hs, hi, lZ⟩ := aRK t ht
  have hpoint (x s : ℝ) : T (g8 x s) =
      g8 (x + t * eta x * rho s) s := by
    rw [hT]
    ext i
    fin_cases i <;> simp [g8, mul_assoc]
  have dP4 (s : ℝ) : T (g8 0 s) = g8 0 s := by
    rw [hpoint, hzero]
    simp
  have dAm : eta c9 = 0 := by simpa only [zero_add, hzero] using p8 0
  have oAl (s : ℝ) : T (g8 c9 s) = g8 c9 s := by
    rw [hpoint, dAm]
    simp
  have kJ (p : aW) : T p 1 = p 1 := by
    rw [hT]
    simp
  refine ⟨T, hpoint, hs, hi, lZ,
    utb (hs.differentiable (by simp)) lZ
      kJ dP4 oAl,
    fun s => oAk (hs.differentiable (by simp)) lZ s,
    dP4, oAl, ?_⟩
  intro x s
  rw [hpoint, hpoint, p8]
  ext i
  fin_cases i <;> simp [g8]
  ring
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
open Poincare.Analysis.Sobolev.bgM
theorem k7K (sigma : aZI) :
    Qe sigma.map := by
  have zO : LipschitzWith
      (NNReal.mk sigma.axD sigma.aLK) sigma.map := by
    intro x y
    have hE := ENNReal.ofReal_le_ofReal (sigma.dmq x y)
    rw [ENNReal.ofReal_mul sigma.aLK] at hE
    simpa only [edist_dist, Real.dist_eq, ENNReal.coe_nnreal_eq, NNReal.coe_mk] using hE
  exact zO.continuous
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "mu" => volume.restrict (interior pJ)
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Manifold
namespace PoincareMT.ah9
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem oyY
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (he : ContMDiff (𝓡 n) (𝓡 m) 1 e)
    (hA : ContMDiffOn (𝓡 2) (𝓡 n) 1 A.annulus.map S)
    (hc0 : Continuous (e ∘ c0)) (hc1 : Continuous (e ∘ c1))
    (hH0 : ∀ y, H0 (y + c9) = H0 y + D)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + D)
    {x H : ℝ} (a8C : 0 < H) (hx : H < x)
    (hP : x + H < c9) (hH : H < 1) :
    let K := closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}
    let u := fun z => e (A.annulus.map (z + g8 x 0))
    let V := fun i z => A.annulus.column i (z + g8 x 0)
    let b := fun s => e (c0 (A.arz (s + x)))
    MemLp u 2 (volume.restrict K) ∧
      (∀ i, MemLp (V i) 2 (volume.restrict K)) ∧
      MemLp b 2 (volume.restrict (Icc (-H) H)) ∧
      ∃ f : ℕ → aW → E, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => eLpNorm (f j - u) 2 (volume.restrict K)) atTop (𝓝 0) ∧
        (∀ i : Fin 2, Tendsto (fun j => eLpNorm (fun z =>
          fderiv ℝ (f j) z (EuclideanSpace.single i 1) - V i z)
            2 (volume.restrict K)) atTop (𝓝 0)) ∧
        Tendsto (fun j => eLpNorm (fun s => f j (g8 s 0) - b s)
          2 (volume.restrict (Icc (-H) H))) atTop (𝓝 0) := by
  let K := closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}
  let T := fun z : aW => z + g8 x 0
  have hT : MeasurePreserving T volume volume := measurePreserving_add_right volume _
  have hbase : ∀ᵐ z ∂volume.restrict K, T z ∈ S := guy hx hP hH
  have hval := (h7L hT isOpen_interior.measurableSet
    hbase A.annulus.a5r).1
  have hcols (i : Fin 2) :=
    (h7L hT isOpen_interior.measurableSet
      hbase (Lp.memLp (A.annulus.column i))).1
  have hbc : Continuous (fun s => e (c0 (A.arz (s + x)))) :=
    (hc0.comp (A.cQq hH0 hH1).1).comp (continuous_id.add continuous_const)
  have hbl : MemLp (fun s => e (c0 (A.arz (s + x)))) 2
      (volume.restrict (Icc (-H) H)) := by
    apply (memLp_two_iff_integrable_sq_norm hbc.aestronglyMeasurable).mpr
    exact (hbc.norm.pow 2).integrableOn_Icc
  have alR := A.annulus.h6R he hA
  have hs : ContDiffOn ℝ 1 (e ∘ A.annulus.map) S := by
    intro p hp
    exact (contMDiffAt_iff_contDiffAt.mp ((he _).comp p
      (hA.contMDiffAt (isOpen_interior.mem_nhds hp)))).contDiffWithinAt
  have hD (i : Fin 2) : MemLp (fun p =>
      fderiv ℝ (e ∘ A.annulus.map) p (EuclideanSpace.single i 1))
        2 (volume.restrict S) := (Lp.memLp (A.annulus.column i)).ae_eq (alR i)
  obtain ⟨f, hf, hfv, hfD, hfb⟩ := uo3
    hs A.annulus.a5r hD
    (fun t ht => (A.ufn he hA hc0 hc1 t ht).1.1)
    (A.ufo he hA hc0 hc1).1 a8C hx hP hH
  refine ⟨hval, hcols, hbl, f, hf, hfv, ?_, hfb⟩
  intro i
  have hcol := h7O hT isOpen_interior.measurableSet
    hbase (alR i)
  apply (hfD i).congr
  intro j
  apply eLpNorm_congr_ae
  filter_upwards [hcol] with z hz
  rw [hz]
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.ah9
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "I" => Icc (0 : ℝ) c9
theorem upB
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    {aie ajd : ℝ → ℝ} (hm0 : Monotone aie) (hm1 : Monotone ajd)
    (hp0 : ∀ x, aie (x + c9) = aie x + c9)
    (hp1 : ∀ x, ajd (x + c9) = ajd x + c9)
    (hn0 : aie 0 ∈ I) (hn1 : ajd 0 ∈ I)
    (B : amP (n := n) e (c0 ∘ aie) (c1 ∘ ajd))
    {K : Set aW} [DecidablePred (· ∈ K)] (hK : Qr K) (hKS : K ⊆ S)
    {u : aW → ℝ} {V : Fin 2 → aW → ℝ}
    (hu : MemLp u 2 (volume.restrict K))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict K))
    (alh : ∀ (phi : aW → ℝ), Qi ℝ 1 phi → ∀ i : Fin 2,
      (∫ p in K, phi p * V i p) +
        (∫ p in K, fderiv ℝ phi p (EuclideanSpace.single i 1) * u p) =
      (∫ p in K, phi p * A.azH i p) +
        (∫ p in K, fderiv ℝ phi p (EuclideanSpace.single i 1) * A.phase p) +
      if i = 1 then
        (∫ x in I, phi (g8 x 1) * (H1 (ajd x) + A.offset) -
          phi (g8 x 0) * H0 (aie x)) -
        (∫ x in I, phi (g8 x 1) * (H1 (A.aBB x) + A.offset) -
          phi (g8 x 0) * H0 (A.arz x)) else 0)
    (auN : (fun p => R (e (B.map p))) =ᵐ[mu]
      fun p => lO (k * K.piecewise u A.phase p)) :
    ∃ C : ah9 (n := n) e R c0 c1 H0 H1 k D,
      C.arz = aie ∧ C.aBB = ajd ∧ C.annulus.map = B.map ∧
      (∀ i, C.annulus.column i = B.column i) ∧
      (C.phase : aW → ℝ) =ᵐ[mu] K.piecewise u A.phase ∧
      (∀ i, (C.azH i : aW → ℝ) =ᵐ[mu]
        K.piecewise (V i) (A.azH i)) ∧ C.offset = A.offset := by
  let U := K.piecewise u A.phase
  let W := fun i => K.piecewise (V i) (A.azH i)
  have hU : MemLp U 2 mu := eM4 hK hKS hu (Lp.memLp A.phase)
  have hW (i : Fin 2) : MemLp (W i) 2 mu :=
    eM4 hK hKS (hV i) (Lp.memLp (A.azH i))
  let phase := hU.toLp U
  let column := fun i => (hW i).toLp (W i)
  have zW : (phase : aW → ℝ) =ᵐ[mu] U := hU.coeFn_toLp
  have aPw (i : Fin 2) : (column i : aW → ℝ) =ᵐ[mu] W i :=
    (hW i).coeFn_toLp
  have aqc (phi : aW → ℝ) (jw : Qi ℝ 1 phi) (i : Fin 2) :
      (∫ p in S, phi p * column i p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * phase p) =
      (∫ p in S, phi p * A.azH i p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * A.phase p) +
      if i = 1 then
        (∫ x in I, phi (g8 x 1) * (H1 (ajd x) + A.offset) -
          phi (g8 x 0) * H0 (aie x)) -
        (∫ x in I, phi (g8 x 1) * (H1 (A.aBB x) + A.offset) -
          phi (g8 x 0) * H0 (A.arz x)) else 0 := by
    have hd := (jw.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := EuclideanSpace.single i 1))
    have hh := oxY hK hKS A.phase u (A.azH i) (V i)
      phi (fun p => fderiv ℝ phi p (EuclideanSpace.single i 1)) _
      (Lp.memLp A.phase) hu (Lp.memLp (A.azH i)) (hV i)
      (biZ jw.continuous)
      (biZ hd) (by simpa only [smul_eq_mul] using alh phi jw i)
    have h0 : (∫ p in S, phi p * column i p) = ∫ p in S, phi p * W i p :=
      integral_congr_ae ((aPw i).mono fun p hp => congrArg (phi p * ·) hp)
    have h1 : (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * phase p) =
        ∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * U p :=
      integral_congr_ae (zW.mono fun p hp =>
        congrArg (fderiv ℝ phi p (EuclideanSpace.single i 1) * ·) hp)
    rw [h0, h1]
    exact hh
  have fq (phi : aW → ℝ) (hp : Qi ℝ 1 phi) :
      (∫ p in S, phi p * column 1 p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single 1 1) * phase p) =
      ∫ x in I, phi (g8 x 1) * (H1 (ajd x) + A.offset) -
        phi (g8 x 0) * H0 (aie x) := by
    have hh := aqc phi hp 1
    simp only [ite_true] at hh
    rw [A.csK phi hp] at hh
    linarith
  have ajN (phi : aW → ℝ) (hp : Qi ℝ 1 phi)
      (hs : ∀ s ∈ Icc (0 : ℝ) 1,
        phi (g8 c9 s) = phi (g8 0 s)) :
      (∫ p in S, phi p * column 0 p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single 0 1) * phase p) =
      D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s) := by
    have hh := aqc phi hp 0
    simpa using hh.trans (by simpa using A.czU phi hp hs)
  let C : ah9 (n := n) e R c0 c1 H0 H1 k D := {
    arz := aie
    aBB := ajd
    c9X := hm0
    c9Y := hm1
    cQr := hp0
    cQs := hp1
    d6p := hn0
    d6q := hn1
    annulus := B
    phase := phase
    azH := column
    cZU := k8P fq ajN
    cay := by
      filter_upwards [zW, auN] with p hp ho
      rw [hp]
      exact ho
    offset := A.offset
    dPR := A.dPR
    csK := fq
    czU := ajN }
  exact ⟨C, rfl, rfl, rfl, fun _ => rfl, zW, aPw, rfl⟩
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.ah9
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "S" => interior pJ
local notation "O" => bWu
local notation "I" => Icc (0 : ℝ) c9
local notation "ei" i => EuclideanSpace.single (i : Fin 2) (1 : ℝ)
theorem uqI
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (hH0 : ∀ y, H0 (y + c9) = H0 y + D)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + D)
    (oF : aW → ℝ) (alb : ContDiff ℝ ∞ oF)
    (hc : HasCompactSupport oF) (hs : tsupport oF ⊆ O) :
    let F := fun p => oF p * A.c95 p
    let W := fun i => (O).indicator (fun p => oF p * A.d6z i p +
      fderiv ℝ oF p (ei i) * A.c95 p)
    let b := fun x => oF (g8 x 0) * H0 (A.arz x)
    MemLp F 2 volume ∧ (∀ i, MemLp (W i) 2 volume) ∧
      ∃ f : ℕ → aW → ℝ, (∀ j, ContDiff ℝ ∞ (f j)) ∧
        Tendsto (fun j => eLpNorm (f j - F) 2 volume) atTop (𝓝 0) ∧
        (∀ i, Tendsto (fun j => eLpNorm (fun p => fderiv ℝ (f j) p (ei i) - W i p)
          2 volume) atTop (𝓝 0)) ∧
        Tendsto (fun j => eLpNorm (fun x => f j (g8 x 0) - b x)
          2 (volume.restrict I)) atTop (𝓝 0) := by
  classical
  dsimp only
  let F := fun p => oF p * A.c95 p
  let W := fun i => (O).indicator (fun p => oF p * A.d6z i p +
    fderiv ℝ oF p (ei i) * A.c95 p)
  let b := fun x => oF (g8 x 0) * H0 (A.arz x)
  obtain ⟨hF, hW, _, f, hf, hval, hcol⟩ := una
    k8X A.c95 A.d6z
    A.ozp.1 A.ozp.2
    A.ura oF alb hc hs
  refine ⟨hF, hW, f, hf, hval, hcol, ?_⟩
  have bkx (p : aW) (hp : p ∈ S) : F p = oF p * A.phase p := by
    simp only [F, c95, guv _ _ hp]
  have urb (p : aW) (hp : p ∈ S) : W 1 p =
      oF p * A.azH 1 p + fderiv ℝ oF p (ei 1) * A.phase p := by
    simp only [W, indicator_of_mem (jvt hp),
      d6z, c95, guv _ _ hp]
  have hbc : Continuous b := by
    have w8 : Continuous (fun x : ℝ => g8 x 0) := by
      have hd : ContDiff ℝ 1 (fun x : ℝ => g8 x 0) := by
        apply contDiff_euclidean.mpr
        intro i
        fin_cases i
        · exact contDiff_id
        · exact contDiff_const
      exact hd.continuous
    exact (alb.continuous.comp w8).mul
      (H0.continuous.comp (A.cQq hH0 hH1).1)
  have hb : MemLp b 2 (volume.restrict I) :=
    (memLp_two_iff_integrable_sq hbc.aestronglyMeasurable).mpr
      ((hbc.pow 2).integrableOn_Icc)
  have hvs : Tendsto (fun j => eLpNorm (f j - F) 2 (volume.restrict S))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hval
      (fun _ => bot_le) (fun j => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hds : Tendsto (fun j => eLpNorm
      (fun p => fderiv ℝ (f j) p (ei 1) - W 1 p) 2 (volume.restrict S))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcol 1)
      (fun _ => bot_le) (fun j => eLpNorm_mono_measure _ Measure.restrict_le_self)
  apply umF f (fun j => (hf j).of_le (by simp))
    (hF.mono_measure Measure.restrict_le_self) ((hW 1).mono_measure Measure.restrict_le_self)
    hvs hds b hb
  intro phi jw htop
  have hg := um8 (Lp.memLp A.phase) (Lp.memLp (A.azH 1))
    (fun x => H0 (A.arz x)) (fun psi aad jvF => by
      simpa [jvF, integral_neg] using A.csK psi aad)
    (alb.of_le (by simp)) jw htop
  have k8I : (∫ p in S, fderiv ℝ phi p (ei 1) * F p) =
      ∫ p in S, fderiv ℝ phi p (ei 1) * (oF p * A.phase p) := by
    apply setIntegral_congr_fun isOpen_interior.measurableSet
    intro p hp
    dsimp only
    rw [bkx p hp]
  have k8J : (∫ p in S, phi p * W 1 p) =
      ∫ p in S, phi p * (oF p * A.azH 1 p +
        fderiv ℝ oF p (ei 1) * A.phase p) := by
    apply setIntegral_congr_fun isOpen_interior.measurableSet
    intro p hp
    dsimp only
    rw [urb p hp]
  rw [k8I, k8J]
  exact hg
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem ozg
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (q : Q.charts.Point) :
    ∃ (U : Set Q.charts.Point) (beta : Q.charts.Point → ℝ),
      IsOpen U ∧ q ∈ U ∧ Qx (𝓡 ((n + 1) + 1)) 𝓘(ℝ, ℝ) ∞ beta U ∧
      ∀ y ∈ U, P.circle.quotient (beta y) = y.1.2 := by
  let := Q.charts.chartedSpace
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  let pi : Q.charts.Point → P.circle.Point := fun y => y.1.2
  have hpi : Qj (𝓡 ((n + 1) + 1)) (𝓡 1) ∞ pi :=
    (contMDiff_snd.comp P.charts.aI7).comp
      (contMDiff_fst.comp Q.charts.aI7)
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (pi q)
  let hlocal := P.circle.eLM s
  let sigma := hlocal.localInverse
  let U := pi ⁻¹' sigma.source
  let beta := sigma ∘ pi
  have hq : pi q ∈ sigma.source := by
    rw [← hs]
    exact hlocal.localInverse_mem_source
  refine ⟨U, beta, sigma.open_source.preimage hpi.continuous, hq, ?_, ?_⟩
  · intro y hy
    exact (((hlocal.contmdiffOn_localInverse (pi y) hy).contMDiffAt
      (sigma.open_source.mem_nhds hy)).comp y (hpi y)).contMDiffWithinAt
  · intro y hy
    exact hlocal.localInverse_right_inv hy
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped Manifold ContDiff
namespace PoincareMT.ah9
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "S" => interior pJ
local notation "circleMu" => volume.restrict (Icc (0 : ℝ) c9)
theorem urn
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D) (he : Qe e)
    (a : aW) {rho : ℝ} (jD : 0 < rho) (hKS : closedBall a rho ⊆ S) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      ∃ L : ℝ → ℝ, Qe L ∧ Function.Periodic L c9 ∧
        (L =ᵐ[circleMu] fun x => A.phase (aWn a rho (g8 x s))) ∧
        (∀ (phi : aW → ℝ), Qi ℝ 1 phi → ∀ i : Fin 2,
          (∫ p in closedBall a (rho * Real.exp (-s)), phi p * A.azH i p) +
            (∫ p in closedBall a (rho * Real.exp (-s)),
              fderiv ℝ phi p (EuclideanSpace.single i 1) * A.phase p) =
            rho * Real.exp (-s) * ∫ x in Icc (0 : ℝ) c9,
              lO (x - Real.pi) i *
                (phi (a + (rho * Real.exp (-s)) • lO (x - Real.pi)) * L x)) ∧
        ∀ gamma : ℝ → M, Qe gamma → Function.Periodic gamma c9 →
          gamma =ᵐ[circleMu]
            (fun x => A.annulus.map (aWn a rho (g8 x s))) →
          ∀ x, R (e (gamma x)) = lO (k * L x) := by
  have htrace := urf isOpen_interior a jD hKS A.phase
    (fun i => A.azH i) (Lp.memLp A.phase)
    (fun i => Lp.memLp (A.azH i)) A.cZU
  have hpull := k7z a jD
    (ae_restrict_of_ae_restrict_of_subset hKS A.cay)
  have hprod := bO0.quasiMeasurePreserving.ae hpull
  have c9q : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), ∀ᵐ x ∂circleMu,
      R (e (A.annulus.map (aWn a rho (g8 x s)))) =
        lO (k * A.phase (aWn a rho (g8 x s))) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)
  filter_upwards [htrace, c9q] with s hs auN
  obtain ⟨L, hL, hLP, hLA, alh⟩ := hs
  refine ⟨L, hL, hLP, hLA, alh, ?_⟩
  intro gamma kN cQu dmE
  have hAE : (fun x => R (e (gamma x))) =ᵐ[circleMu] fun x => lO (k * L x) := by
    filter_upwards [dmE, hLA, auN] with x hg hl ho
    rw [hg, hl]
    exact ho
  have hP : 0 < c9 := by unfold c9; positivity
  have hc : Qe (fun x => lO (k * L x)) :=
    aDi.continuous.comp (continuous_const.mul hL)
  have heq := Measure.eqOn_Icc_of_ae_eq volume hP.ne hAE
    (R.continuous.comp (he.comp kN)).continuousOn hc.continuousOn
  intro x
  let y := toIcoMod hP 0 x
  have hy : y ∈ Icc (0 : ℝ) c9 := Ico_subset_Icc_self (toIcoMod_mem_Ico' hP x)
  have hgy : gamma y = gamma x := by
    simpa only [y, toIcoMod, neg_smul, sub_eq_add_neg] using
      (cQu.zsmul (-toIcoDiv hP 0 x)) x
  have hLy : L y = L x := by
    simpa only [y, toIcoMod, neg_smul, sub_eq_add_neg] using
      (hLP.zsmul (-toIcoDiv hP 0 x)) x
  simpa only [hgy, hLy] using heq hy
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT.ah9
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k degree : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "T" => a4b
local notation "I" => Icc (0 : ℝ) c9
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem jvp
    (A : ah9 (n := n) e R c0 c1 H0 H1 k degree)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + degree)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + degree) :
    ∃ B : ah9 (n := n) e R c1 c0 H1 H0 k degree,
      B.annulus.map = A.annulus.map ∘ T ∧
      B.arz = A.aBB ∧ B.aBB = A.arz ∧ B.offset = -A.offset ∧
      (∀ i, (B.annulus.column i : aW → E) =ᵐ[mu]
        fun p => (if i = 0 then (1 : ℝ) else -1) • A.annulus.column i (T p)) ∧
      ∀ (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (r : ℝ),
        B.annulus.anI Q r = A.annulus.anI Q r := by
  obtain ⟨O, hO, hcol, zQ⟩ := A.annulus.jvp
  have hl := A.cQq hH0 hH1
  have hmp := dPZ
  let u := fun p => A.phase (T p)
  let V := fun (i : Fin 2) p => (if i = 0 then (1 : ℝ) else -1) * A.azH i (T p)
  have hu : MemLp u 2 mu := (Lp.memLp A.phase).comp_measurePreserving hmp
  have huC : MemLp (fun p => u p - A.offset) 2 mu :=
    hu.sub (biZ continuous_const)
  have hV (i : Fin 2) : MemLp (V i) 2 mu :=
    ((Lp.memLp (A.azH i)).comp_measurePreserving hmp).const_mul _
  let phase := huC.toLp (fun p => u p - A.offset)
  let column := fun i => (hV i).toLp (V i)
  have zW : (phase : aW → ℝ) =ᵐ[mu] fun p => u p - A.offset := huC.coeFn_toLp
  have aPw (i : Fin 2) : (column i : aW → ℝ) =ᵐ[mu] V i :=
    (hV i).coeFn_toLp
  have fq : ∀ phi : aW → ℝ, Qi ℝ 1 phi →
      (∫ p in S, phi p * V 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        ∫ x in I, phi (g8 x 1) * H0 (A.arz x) -
          phi (g8 x 0) * (H1 (A.aBB x) + A.offset) := by
    intro phi hp
    have hpc := hp.comp (eM1.of_le (by simp))
    have ht := fey (fun p => A.phase p)
      (fun p => A.azH 1 p) hp 1
    simp only [smul_eq_mul] at ht
    rw [A.csK (phi ∘ T) hpc] at ht
    calc
      _ = -(∫ x in I, (phi ∘ T) (g8 x 1) *
          (H1 (A.aBB x) + A.offset) -
          (phi ∘ T) (g8 x 0) * H0 (A.arz x)) := by
        simpa only [V, u, show (1 : Fin 2) ≠ 0 from by decide, ite_false,
          neg_one_mul] using ht
      _ = _ := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [Function.comp_apply, cZX, sub_self, sub_zero,
          neg_sub]
  have ajN : ∀ phi : aW → ℝ, Qi ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1,
        phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u p) =
        degree * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s) := by
    simpa only [V, u, ite_true, one_mul] using
      oy2 A.phase (fun i => A.azH i) degree A.czU
  have bFu : ∀ phi : aW → ℝ, Qi ℝ 1 phi →
      (∫ p in S, phi p * column 1 p) + (∫ p in S, fderiv ℝ phi p e1 * phase p) =
        ∫ x in I, phi (g8 x 1) * (H0 (A.arz x) + -A.offset) -
          phi (g8 x 0) * H1 (A.aBB x) := by
    intro phi hp
    have hc : (∫ p in S, phi p * column 1 p) = ∫ p in S, phi p * V 1 p :=
      integral_congr_ae ((aPw 1).mono fun p h => congrArg (phi p * ·) h)
    have hv : (∫ p in S, fderiv ℝ phi p e1 * phase p) =
        ∫ p in S, fderiv ℝ phi p e1 * (u p - A.offset) :=
      integral_congr_ae (zW.mono fun p h => congrArg (fderiv ℝ phi p e1 * ·) h)
    rw [hc, hv]
    simpa only [Function.comp_apply, add_sub_cancel_right, sub_eq_add_neg,
      add_neg_cancel_right] using
      ox5 hu ((H1.continuous.comp hl.2).add_const _)
        (H0.continuous.comp hl.1) fq A.offset hp
  have fKu : ∀ phi : aW → ℝ, Qi ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1,
        phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * column 0 p) + (∫ p in S, fderiv ℝ phi p e0 * phase p) =
        degree * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s) := by
    intro phi hp hs
    have hc : (∫ p in S, phi p * column 0 p) = ∫ p in S, phi p * V 0 p :=
      integral_congr_ae ((aPw 0).mono fun p h => congrArg (phi p * ·) h)
    have hv : (∫ p in S, fderiv ℝ phi p e0 * phase p) =
        ∫ p in S, fderiv ℝ phi p e0 * (u p - A.offset) :=
      integral_congr_ae (zW.mono fun p h => congrArg (fderiv ℝ phi p e0 * ·) h)
    rw [hc, hv]
    exact ox7 hu ajN A.offset hp hs
  let B : ah9 (n := n) e R c1 c0 H1 H0 k degree := {
    arz := A.aBB
    aBB := A.arz
    c9X := A.c9Y
    c9Y := A.c9X
    cQr := A.cQs
    cQs := A.cQr
    d6p := A.d6q
    d6q := A.d6p
    annulus := O
    phase := phase
    azH := column
    cZU := k8P bFu fKu
    cay := by
      filter_upwards [zW, hmp.quasiMeasurePreserving.ae A.cay] with p hp ho
      rw [hO, hp, h7K A.dPR]
      exact ho
    offset := -A.offset
    dPR := by
      simpa only [zero_sub, mul_zero] using
        h7K A.dPR 0
    csK := bFu
    czU := fKu }
  exact ⟨B, hO, rfl, rfl, rfl, hcol, zQ⟩
theorem ug1
    (A : ah9 (n := n) e R c0 c1 H0 H1 k degree)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + degree)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + degree)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (modulus : ℝ)
    (hmin : ∀ s : ℝ, 0 < s →
      ∀ W : ah9 (n := n) e R c0 c1 H0 H1 k degree,
        A.annulus.anI Q modulus ≤ W.annulus.anI Q s) :
    ∃ B : ah9 (n := n) e R c1 c0 H1 H0 k degree,
      B.annulus.map = A.annulus.map ∘ T ∧ B.arz = A.aBB ∧ B.aBB = A.arz ∧
      (∀ r : ℝ, B.annulus.anI Q r = A.annulus.anI Q r) ∧
      ∀ s : ℝ, 0 < s →
        ∀ W : ah9 (n := n) e R c1 c0 H1 H0 k degree,
          B.annulus.anI Q modulus ≤ W.annulus.anI Q s := by
  obtain ⟨B, hmap, h0, h1, -, -, heq⟩ := A.jvp hH0 hH1
  refine ⟨B, hmap, h0, h1, heq Q, ?_⟩
  intro s hs W
  obtain ⟨Z, -, -, -, -, -, hZ⟩ := W.jvp hH1 hH0
  rw [heq Q modulus, ← hZ Q s]
  exact hmin s hs Z
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
local notation "S" => interior pJ
local notation "nu" => volume.restrict (Icc (0 : ℝ) c9)
theorem uhx {m : ℕ}
    {f d U : aW → Qa ℝ (Fin m)}
    {b : ℝ → Qa ℝ (Fin m)} {O : Set aW}
    (hO : IsOpen O) (hsub : O ⊆ bWu)
    (hU : Qd U O) (hf : Qd f S) (hb : Qe b)
    (hae : U =ᵐ[volume.restrict (O ∩ S)] f) (hd : IntegrableOn d S)
    (hpoint : ∀ᵐ x ∂nu, ∀ s ∈ Ioo (0 : ℝ) 1,
      f (g8 x s) - b x = ∫ t in (0 : ℝ)..s, d (g8 x t)) :
    ∀ x, g8 x 0 ∈ O → U (g8 x 0) = b x := by
  have w8 : Qe (fun x : ℝ => g8 x 0) := by
    have h : Qi ℝ 1 (fun x : ℝ => g8 x 0) := by
      apply contDiff_euclidean.mpr
      intro i
      fin_cases i
      · exact contDiff_id
      · exact contDiff_const
    exact h.continuous
  have aJ1 (x : ℝ) : Qe (fun s : ℝ => g8 x s) := by
    have h : Qi ℝ 1 (fun s : ℝ => g8 x s) := by
      apply contDiff_euclidean.mpr
      intro i
      fin_cases i
      · exact contDiff_const
      · exact contDiff_id
    exact h.continuous
  let J := (fun x : ℝ => g8 x 0) ⁻¹' O
  have hJ : IsOpen J := hO.preimage w8
  have hJsub : J ⊆ Icc (0 : ℝ) c9 := by
    intro x hx
    have hp := hsub hx
    exact ⟨hp.1.le, hp.2.1.le⟩
  have heq : EqOn U f (O ∩ S) := Measure.eqOn_open_of_ae_eq hae
    (hO.inter isOpen_interior) (hU.mono inter_subset_left) (hf.mono inter_subset_right)
  have hprod := bO0.integrable_comp_of_integrable hd
  have hdx : ∀ᵐ x ∂nu, IntegrableOn (fun t => d (g8 x t))
      (Icc (0 : ℝ) 1) volume := by
    simpa only [Function.comp_apply, IntegrableOn] using hprod.prod_right_ae
  have fq : (fun x => U (g8 x 0)) =ᵐ[volume.restrict J] b := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJsub hpoint,
      ae_restrict_of_ae_restrict_of_subset hJsub hdx,
      ae_restrict_mem hJ.measurableSet] with x hx hxi hxJ
    have xQ : g8 x 0 ∈ O := hxJ
    have ovP := hsub xQ
    have fDT : Tendsto (fun s : ℝ => U (g8 x s) - b x)
        (𝓝[>] (0 : ℝ)) (𝓝 (U (g8 x 0) - b x)) :=
      (((hU.continuousAt (hO.mem_nhds xQ)).comp (aJ1 x).continuousAt).sub
        continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    have hprim : Qd (fun s => ∫ t in (0 : ℝ)..s, d (g8 x t))
        (Icc (0 : ℝ) 1) := by
      simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval
        (show IntegrableOn (fun t => d (g8 x t)) (uIcc (0 : ℝ) 1) from by
          simpa only [uIcc_of_le zero_le_one] using hxi)
    have hright : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝[Icc (0 : ℝ) 1] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds,
        Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ hs => ⟨hs.1.le, hs.2.le⟩⟩
    have hzero : Tendsto (fun s => ∫ t in (0 : ℝ)..s, d (g8 x t))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [intervalIntegral.integral_same, Function.comp_def] using
        (hprim 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hright
    have b8U : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), g8 x s ∈ O :=
      ((aJ1 x).tendsto 0).eventually (hO.mem_nhds xQ) |>.filter_mono
        nhdsWithin_le_nhds
    have aap : (fun s => U (g8 x s) - b x) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun s => ∫ t in (0 : ℝ)..s, d (g8 x t)) := by
      filter_upwards [b8U, Ioo_mem_nhdsGT zero_lt_one] with s hsO hs
      have hpS : g8 x s ∈ S := (aZJ _).mpr
        ⟨ovP.1, ovP.2.1, hs.1, hs.2⟩
      rw [heq ⟨hsO, hpS⟩]
      exact hx s hs
    exact sub_eq_zero.mp (tendsto_nhds_unique fDT (hzero.congr' aap.symm))
  exact Measure.eqOn_open_of_ae_eq fq hJ
    (hU.comp w8.continuousOn (fun _ hx => hx)) hb.continuousOn
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace PoincareMT.M64
open Poincare.Analysis.Sobolev.Weak Proofs.lT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
variable {n m : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem ugg
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (e : Q.charts.Point → Qa ℝ (Fin m))
    (he : Qj (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e)
    (R : Qa ℝ (Fin m) →L[ℝ] aW)
    (hR : ∀ q, R (e q) = aSK q.1.2)
    (c0 c1 : ℝ → Q.charts.Point) (H0 H1 : ℝ ≃o ℝ)
    (hzero : ∀ x, P.circle.quotient (H0 x) = (c0 x).1.2)
    (hone : ∀ x, P.circle.quotient (H1 x) = (c1 x).1.2)
    {D : ℝ} (hdegree : ∀ x, H0 (x + c9) = H0 x + D)
    (aie ajd : aZI)
    (bz3 : aie.map 0 ∈ Icc (0 : ℝ) c9)
    (eMP : ajd.map 0 ∈ Icc (0 : ℝ) c9)
    (A : agw (Q.flow.metric time) (c0 ∘ aie.map) (c1 ∘ ajd.map))
    (hA : Qx (𝓡 2) (𝓡 ((n + 1) + 1)) 1 A.map S) :
    ∃ W : ah9 (n := (n + 1) + 1)
        e R c0 c1 H0 H1 (c9 / circumference) D,
      W.arz = aie.map ∧ W.aBB = ajd.map ∧ W.annulus.map = A.map ∧
      (∀ i, ∀ᵐ p ∂mu, W.annulus.column i p =
        fderiv ℝ (e ∘ A.map) p (EuclideanSpace.single i 1)) ∧
      ∃ k : ℤ, W.offset = k * circumference := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  let := Q.charts.chartedSpace
  obtain ⟨-, B, cGs, -, -, -⟩ := gtV Q time
    (c0 ∘ aie.map) (c1 ∘ ajd.map) A
  have hfst : Qj (𝓡 ((n + 1) + 1)) (𝓡 (n + 1)) 1
      (Prod.fst : Q.charts.Point → P.charts.Point) :=
    (contMDiff_fst.comp Q.charts.aI7).of_le (by simp)
  have hB : Qx (𝓡 2) (𝓡 (n + 1)) 1 B.map S := by
    rw [cGs]
    exact hfst.comp_contMDiffOn hA
  have hcont (sigma : aZI) : Qe sigma.map := by
    have zO : LipschitzWith ⟨sigma.axD, sigma.aLK⟩
        sigma.map := LipschitzWith.of_dist_le_mul (fun x y => by
      change |sigma.map x - sigma.map y| ≤ sigma.axD * |x - y|
      exact sigma.dmq x y)
    exact zO.continuous
  obtain ⟨L, k, -, -, hL2, hcol, hquot, -, -, -, aJ1, aPC⟩ :=
    ovD P time B hB (H0 ∘ aie.map) (H1 ∘ ajd.map)
      (H0.continuous.comp (hcont aie)) (H1.continuous.comp (hcont ajd))
      (fun x _ => hzero (aie.map x)) (fun x _ => hone (ajd.map x)) (by
        change H0 (aie.map c9) = H0 (aie.map 0) + D
        have hp := aie.bz4 0
        rw [zero_add] at hp
        rw [hp, hdegree])
  obtain ⟨V, eq6, ug2⟩ := juK A e he
  let u : Lp ℝ 2 mu := hL2.toLp L
  let v : Fin 2 → Lp ℝ 2 mu := fun i =>
    (hcol i).1.toLp (fun p => fderiv ℝ L p (EuclideanSpace.single i 1))
  have hu : u =ᵐ[mu] L := hL2.coeFn_toLp
  have hv (i : Fin 2) : v i =ᵐ[mu]
      (fun p => fderiv ℝ L p (EuclideanSpace.single i 1)) := (hcol i).1.coeFn_toLp
  have auN (p : aW) (hp : p ∈ pJ) :
      R (e (A.map p)) = lO (c9 / circumference * L p) := by
    have hq : P.circle.quotient (L p) = (A.map p).1.2 := by
      simpa only [cGs] using hquot p hp
    rw [hR, ← hq, dmt]
  have af3 (i : Fin 2) (phi : aW → ℝ) :
      (∫ p in S, phi p * v i p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * u p) =
      (∫ p in S, phi p * fderiv ℝ L p (EuclideanSpace.single i 1)) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * L p) := by
    congr 1
    · exact integral_congr_ae ((hv i).mono fun p hp => congrArg (phi p * ·) hp)
    · exact integral_congr_ae (hu.mono fun p hp =>
        congrArg (fderiv ℝ phi p (EuclideanSpace.single i 1) * ·) hp)
  let W : ah9 (n := (n + 1) + 1)
      e R c0 c1 H0 H1 (c9 / circumference) D := {
    arz := aie.map
    aBB := ajd.map
    c9X := aie.monotone
    c9Y := ajd.monotone
    cQr := aie.bz4
    cQs := ajd.bz4
    d6p := bz3
    d6q := eMP
    annulus := V
    phase := u
    azH := v
    cZU := fun i => bWv hu.symm (hv i).symm (hcol i).2
    cay := by
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet, hu] with p hp hup
      rw [eq6, auN p (interior_subset hp), hup]
    offset := k * circumference
    dPR := by
      have hz : P.circle.quotient ((k : ℝ) * circumference) = P.circle.quotient 0 := by
        apply (AddCircle.coe_eq_zero_iff circumference).mpr
        exact ⟨k, by simp only [zsmul_eq_mul]⟩
      rw [← dmt P.circle, hz, dmt]
      simp only [mul_zero]
    csK := fun phi jw => (af3 1 phi).trans (aJ1 phi jw)
    czU := by
      intro phi jw p8
      rw [af3, aPC phi jw p8]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (p8 s hs).symm }
  exact ⟨W, rfl, rfl, eq6, ug2, k, rfl⟩
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff Manifold ENNReal
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
namespace amP
theorem uhp
    (A : amP (n := n) e c0 c1)
    (hc0 : Qe (e ∘ c0)) (hc1 : Qe (e ∘ c1))
    (T : E →L[ℝ] ℝ) {v0 v1 : ℝ}
    (h0 : ∀ x, T (e (c0 x)) = v0) (h1 : ∀ x, T (e (c1 x)) = v1) :
    (∫ p in S, T (A.column 1 p)) = c9 * (v1 - v0) := by
  let : IsFiniteMeasure mu := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono interior_subset).trans_lt aR3.measure_lt_top⟩
  have hi : Integrable (A.column 1) mu := (Lp.memLp (A.column 1)).integrable (by norm_num)
  have hb : IntegrableOn (fun x => e (c1 x) - e (c0 x))
      (Icc (0 : ℝ) c9) volume := (hc1.sub hc0).integrableOn_Icc
  have hg := A.boundary (fun _ => 1) contDiff_const
  simp only [fderiv_const_apply, zero_apply, zero_smul, integral_zero, add_zero,
    one_smul] at hg
  have hh := congrArg T hg
  rw [← T.integral_comp_comm hi, ← T.integral_comp_comm hb] at hh
  have hP : 0 ≤ c9 := by unfold c9; positivity
  simpa [Function.comp_def, h0, h1, hP] using hh
theorem uhq
    (A : amP (n := n) e c0 c1)
    (hc0 : Qe (e ∘ c0)) (hc1 : Qe (e ∘ c1))
    (T : E →L[ℝ] ℝ) {v0 v1 : ℝ}
    (h0 : ∀ x, T (e (c0 x)) = v0) (h1 : ∀ x, T (e (c1 x)) = v1)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qe B)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖B q‖ ≤ K)
    (hpos : ∀ q v, 0 ≤ B q v v) {C : ℝ}
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * B q v v)
    {r : ℝ} (hr : 0 < r) :
    r⁻¹ * c9 * (v1 - v0) ^ 2 / (2 * max (‖T‖ ^ 2 * C) 1) ≤
      A.anI B r := by
  let C' := max (‖T‖ ^ 2 * C) 1
  have hC' : 0 < C' := lt_max_of_lt_right zero_lt_one
  have hP : 0 < c9 := by unfold c9; positivity
  have ovN : MemLp (fun p => T (A.column 1 p)) 2 mu :=
    T.comp_memLp' (Lp.memLp (A.column 1))
  have hp := ovK ovN
  rw [A.uhp hc0 hc1 T h0 h1] at hp
  have fq : c9 * (v1 - v0) ^ 2 ≤
      ∫ p in S, T (A.column 1 p) ^ 2 := by
    by_contra h
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge h) hP
    nlinarith [hp]
  have hi : Integrable (fun p => ‖A.column 1 p‖ ^ 2) mu :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (A.column 1))).mp
      (Lp.memLp (A.column 1))
  have gud : (∫ p in S, T (A.column 1 p) ^ 2) ≤ ‖T‖ ^ 2 * ‖A.column 1‖ ^ 2 := by
    rw [caw.eqZ, ← integral_const_mul]
    apply integral_mono_ae ovN.integrable_sq (hi.const_mul _)
    filter_upwards with p
    have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T)
      (norm_nonneg (A.column 1 p)))).mpr (T.le_opNorm (A.column 1 p))
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hh
  have hI1 : 0 ≤ ∫ p in S, B (A.map p) (A.column 1 p) (A.column 1 p) :=
    integral_nonneg fun p => hpos _ _
  have zQ : c9 * (v1 - v0) ^ 2 ≤ C' *
      ∫ p in S, B (A.map p) (A.column 1 p) (A.column 1 p) := by
    calc
      _ ≤ ‖T‖ ^ 2 * ‖A.column 1‖ ^ 2 := fq.trans gud
      _ ≤ ‖T‖ ^ 2 * (C * ∫ p in S, B (A.map p) (A.column 1 p) (A.column 1 p)) :=
        mul_le_mul_of_nonneg_left
          (A.ovL B hB hei hb atg 1) (sq_nonneg _)
      _ = (‖T‖ ^ 2 * C) * ∫ p in S, B (A.map p) (A.column 1 p) (A.column 1 p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hI1
  have hmain : r⁻¹ * c9 * (v1 - v0) ^ 2 / (2 * C') ≤ (r⁻¹ / 2) *
      ∫ p in S, B (A.map p) (A.column 1 p) (A.column 1 p) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hC')).mpr
    calc
      _ = r⁻¹ * (c9 * (v1 - v0) ^ 2) := by ring
      _ ≤ r⁻¹ * (C' * ∫ p in S, B (A.map p) (A.column 1 p) (A.column 1 p)) :=
        mul_le_mul_of_nonneg_left zQ (inv_nonneg.mpr hr.le)
      _ = _ := by ring
  rw [A.gt5 B hB hei hb r]
  exact hmain.trans (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (integral_nonneg fun p => hpos _ _)))
end amP
theorem ah9.ug8
    {R : Qa ℝ (Fin m) →L[ℝ] aW} {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + D)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + D)
    (hc0 : Qe (e ∘ c0)) (hc1 : Qe (e ∘ c1))
    (T : E →L[ℝ] ℝ) {v0 v1 : ℝ}
    (h0 : ∀ x, T (e (c0 x)) = v0) (h1 : ∀ x, T (e (c1 x)) = v1)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qe B)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖B q‖ ≤ K)
    (hpos : ∀ q v, 0 ≤ B q v v) {C : ℝ}
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * B q v v)
    {r : ℝ} (hr : 0 < r) :
    r⁻¹ * c9 * (v1 - v0) ^ 2 / (2 * max (‖T‖ ^ 2 * C) 1) ≤
      A.annulus.anI B r := by
  obtain ⟨clw, cP1⟩ := A.cQq hH0 hH1
  exact A.annulus.uhq (hc0.comp clw) (hc1.comp cP1)
    T (fun x => h0 (A.arz x)) (fun x => h1 (A.aBB x)) B hB hei hb hpos atg hr
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
theorem k7L {circumference : ℝ}
    (C : oY.a37 circumference) :
    Function.Injective (@aSK circumference) := by
  intro q q' h
  apply AddCircle.injective_toCircle C.positive.ne'
  apply Subtype.ext
  apply Complex.ext
  · simpa only [aSK, Matrix.cons_val_zero] using
      congrArg (fun p : aW => p 0) h
  · simpa only [aSK, Matrix.cons_val_one, Matrix.cons_val_zero] using
      congrArg (fun p : aW => p 1) h
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem ugx
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) :
    ∃ (m : ℕ) (e : Q.charts.Point → Qa ℝ (Fin m))
      (R T : Qa ℝ (Fin m) →L[ℝ] aW),
      Qj (𝓡 ((n + 1) + 1)) (𝓡 m) ∞ e ∧ IsClosedEmbedding e ∧
      q6.aKE (n := (n + 1) + 1) e ∧
      (∀ q, R (e q) = aSK q.1.2) ∧
      ∀ q, T (e q) = aSK q.2 := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  obtain ⟨m0, e0, R0, he0, dAo, feo, hR0, -⟩ :=
    ugv P Q
  obtain ⟨m1, e1, R1, he1, -, -, hR1, -⟩ := ovp Q
  let A : Qa ℝ (Fin (m0 + m1)) ≃L[ℝ]
      Qa ℝ (Fin m0) × Qa ℝ (Fin m1) :=
    EuclideanSpace.finAddEquivProd
  let e : Q.charts.Point → Qa ℝ (Fin (m0 + m1)) :=
    fun q => A.symm (e0 q, e1 q)
  let L0 : Qa ℝ (Fin (m0 + m1)) →L[ℝ] Qa ℝ (Fin m0) :=
    (ContinuousLinearMap.fst ℝ _ _).comp A.toContinuousLinearMap
  let L1 : Qa ℝ (Fin (m0 + m1)) →L[ℝ] Qa ℝ (Fin m1) :=
    (ContinuousLinearMap.snd ℝ _ _).comp A.toContinuousLinearMap
  have hL0 (q : Q.charts.Point) : L0 (e q) = e0 q := by
    change (A (A.symm (e0 q, e1 q))).1 = e0 q
    rw [A.apply_symm_apply]
  have hL1 (q : Q.charts.Point) : L1 (e q) = e1 q := by
    change (A (A.symm (e0 q, e1 q))).2 = e1 q
    rw [A.apply_symm_apply]
  have he : Qj (𝓡 ((n + 1) + 1)) (𝓡 (m0 + m1)) ∞ e :=
    A.symm.toDiffeomorph.contMDiff.comp (he0.prodMk_space he1)
  have hei : Function.Injective e := by
    intro q q' h
    apply dAo.injective
    simpa only [hL0] using congrArg L0 h
  refine ⟨m0 + m1, e, R0.comp L0, R1.comp L1, he,
    he.continuous.isClosedEmbedding hei, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨b, hb, R, hR⟩ := feo q
    refine ⟨b, hb, R.comp L0, ?_⟩
    simpa only [ContinuousLinearMap.comp_apply, hL0] using hR
  · intro q
    simp only [ContinuousLinearMap.comp_apply, hL0, hR0]
  · intro q
    simp only [ContinuousLinearMap.comp_apply, hL1, hR1]
omit [T2Space M] [CompactSpace M] in
theorem ugy {m : ℕ}
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    (e : Q.charts.Point → Qa ℝ (Fin m))
    (T : Qa ℝ (Fin m) →L[ℝ] aW)
    (hT : ∀ q, T (e q) = aSK q.2)
    {q0 q1 : Q.circle.Point} (hne : q0 ≠ q1) :
    ∃ (L : Qa ℝ (Fin m) →L[ℝ] ℝ) (v0 v1 : ℝ),
      v0 ≠ v1 ∧ (∀ p : P.charts.Point, L (e (p, q0)) = v0) ∧
      ∀ p : P.charts.Point, L (e (p, q1)) = v1 := by
  have hdiff : aSK q0 ≠ aSK q1 :=
    fun h => hne (k7L Q.circle h)
  obtain ⟨i, hi⟩ : ∃ i : Fin 2,
      aSK q0 i ≠ aSK q1 i := by
    by_contra h
    push Not at h
    exact hdiff (PiLp.ext h)
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).comp T,
    aSK q0 i, aSK q1 i, hi, ?_, ?_⟩
  · intro p
    simp only [ContinuousLinearMap.comp_apply, hT, EuclideanSpace.coe_proj]
  · intro p
    simp only [ContinuousLinearMap.comp_apply, hT, EuclideanSpace.coe_proj]
end PoincareMT.M64
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
def c91 : Set Cover := ⋃ n : ℤ, Ioo (1 : ℝ) 2 ×ˢ {(n : ℝ)}
theorem ujF : Qr c91 :=
  MeasurableSet.iUnion fun n => measurableSet_Ioo.prod (measurableSet_singleton (n : ℝ))
theorem ujG : c91 ⊆ ajY := by
  rintro z ⟨_, ⟨n, rfl⟩, hz⟩
  exact hz.1
theorem ujH : volume c91 = 0 := by
  apply measure_iUnion_null
  intro n
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp
theorem owB {f : Cover → Cover}
    (hd : ∀ z ∈ ajY, Qm ℝ f z) :
    volume (f '' c91) = 0 := by
  have h := addHaar_image_le_lintegral_abs_det_fderiv volume ujF
    (fun z hz => (hd z (ujG hz)).hasFDerivAt.hasFDerivWithinAt)
  have hzero : volume.restrict c91 = 0 :=
    Measure.restrict_eq_zero.mpr ujH
  rw [hzero, lintegral_zero_measure] at h
  exact le_antisymm h zero_le
theorem owC {H : Plane → ℝ} {V : Cover → ℝ}
    {P : ℝ} (hP : P ≠ 0)
    (av3 : ∀ z ∈ ajY, V (z + (0, 1)) = V z + P)
    {z : Cover} (hz : z ∈ ajY) (n : ℤ) :
    a1C H V P (z - (0, (n : ℝ))) =
      a1C H V P z - (0, (n : ℝ)) := by
  let F := a1C H V P
  have hper : Function.Periodic (fun t : ℝ => F (z.1, t) - (0, t)) 1 := by
    intro t
    have h := owv (H := H) hP av3
      (show (z.1, t) ∈ ajY from hz)
    simp only [Prod.mk_add_mk, add_zero] at h
    change F (z.1, t + 1) = F (z.1, t) + (0, 1) at h
    dsimp only
    rw [h]
    ext <;> simp
  have h : F (z.1, z.2 - (n : ℝ) * 1) - (0, z.2 - (n : ℝ) * 1) =
      F (z.1, z.2) - (0, z.2) := hper.sub_int_mul_eq n
  simp only [mul_one] at h
  change F (z - (0, (n : ℝ))) = F z - (0, (n : ℝ))
  rw [show z - (0, (n : ℝ)) = (z.1, z.2 - (n : ℝ)) by ext <;> simp]
  apply Prod.ext
  · have h0 := congrArg Prod.fst h
    simpa only [Prod.fst_sub, sub_zero, Prod.mk.eta] using h0
  · have h1 := congrArg Prod.snd h
    simp only [Prod.snd_sub] at h1
    change (F (z.1, z.2 - (n : ℝ))).2 = (F z).2 - (n : ℝ)
    linarith
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.agK
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem uis
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1)
    (hc0 : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 c0)
    (hc1 : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 c1) :
    ∃ B : agw g c0 c1, B.area = A.area ∧
      (∀ p : aW, p 1 ≤ (1 / 4 : ℝ) → B.map p = c0 (p 0)) ∧
      (∀ p : aW, (1 / 2 : ℝ) < p 1 → B.map p = c1 (p 0)) ∧
      ∀ p : aW, p 1 < (1 / 4 : ℝ) ∨ (1 / 2 : ℝ) < p 1 →
        ContMDiffAt (𝓡 2) (𝓡 n) 1 B.map p := by
  have bO1 : Function.Periodic c0 c9 := by
    intro x
    rw [← A.bFl, A.periodic, A.bFl]
  have bLF : Function.Periodic c1 c9 := by
    intro x
    rw [← A.bLx, A.periodic, A.bLx]
  have hconstant (c : ℝ → M) (hc : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 c)
      (p8 : Function.Periodic c c9) :
      ∃ C : agw g c c, C.map = (fun p : aW => c (p 0)) ∧ C.area = 0 := by
    obtain ⟨C, hmap, aeW⟩ := h7g g c id hc.continuous p8
      (fJ5 g hc p8) continuous_id
      (fun _ => rfl) ⟨1, by norm_num, fun _ _ => by simp⟩
    refine ⟨C, ?_, aeW⟩
    rw [hmap]
    funext p
    congr 1
    dsimp only [id]
    ring
  obtain ⟨L, hL, hLA⟩ := hconstant c0 hc0 bO1
  obtain ⟨R, hR, hRA⟩ := hconstant c1 hc1 bLF
  obtain ⟨D, hD, hDA⟩ := dPJ L A
  obtain ⟨B, hB, hBA⟩ := dPJ D R
  have jG (p : aW) (hp : p 1 ≤ (1 / 4 : ℝ)) : B.map p = c0 (p 0) := by
    rw [hB, c9U, if_pos (by linarith), hD, c9U]
    have hp' : (czR 0 p) 1 ≤ (1 / 2 : ℝ) := by
      change 2 * p 1 - 0 ≤ 1 / 2
      linarith
    rw [if_pos hp', hL]
    rfl
  have j4 (p : aW) (hp : (1 / 2 : ℝ) < p 1) : B.map p = c1 (p 0) := by
    rw [hB, c9U, if_neg (not_le_of_gt hp), hR]
    rfl
  refine ⟨B, by rw [hBA, hDA, hLA, hRA]; simp, jG, j4, ?_⟩
  intro p hp
  have r8 : Qj (𝓡 2) 𝓘(ℝ, ℝ) 1 (fun q : aW => q 0) :=
    contMDiff_iff_contDiff.mpr (show aW →L[ℝ] ℝ from EuclideanSpace.proj 0).contDiff
  rcases hp with hp | hp
  · apply (hc0.comp r8).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (EuclideanSpace.proj 1).continuous
      continuous_const).mem_nhds hp] with q hq
    exact jG q hq.le
  · apply (hc1.comp r8).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const
      (EuclideanSpace.proj 1).continuous).mem_nhds hp] with q hq
    exact j4 q hq
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT.agK
local notation "Cover" => ℝ × ℝ
theorem uiY {E : Set Cover} (hE : IsOpen E)
    (hcover : ∀ᵐ z : Cover ∂volume,
      z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 → ∃ n : ℤ, z + (0, (n : ℝ)) ∈ E)
    (al5 : volume E ≤ 1) {x : Cover} (hx : x ∈ E) {k : ℤ} (hk : k ≠ 0) :
    x + (0, (k : ℝ)) ∉ E := by
  intro guh
  let v : Cover := (0, (k : ℝ))
  have hv : v ≠ 0 := by
    intro h
    have hcast : (k : ℝ) = 0 := congrArg Prod.snd h
    exact hk (by exact_mod_cast hcast)
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hS : IsOpen (E ∩ (fun y : Cover => y + v) ⁻¹' E) :=
    hE.inter (hE.preimage (continuous_id.add continuous_const))
  obtain ⟨s, hs, cQ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hS.mem_nhds (show x ∈ E ∩ (fun y : Cover => y + v) ⁻¹' E from ⟨hx, guh⟩))
  let r := min s (‖v‖ / 3)
  let K := Metric.closedBall x r
  have hr : 0 < r := lt_min hs (div_pos hnorm (by norm_num))
  have bxh : r ≤ ‖v‖ / 3 := min_le_right _ _
  have hKS : K ⊆ E ∩ (fun y : Cover => y + v) ⁻¹' E :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans cQ
  have hKE : K ⊆ E := fun y hy => (hKS hy).1
  have hKm : Qr K := Metric.isClosed_closedBall.measurableSet
  have uiZ (a : Cover) (ha : a ∈ K) : a + v ∉ K := by
    intro has
    have adp := dist_triangle (a + v) x a
    have heq : dist (a + v) a = ‖v‖ := by
      rw [dist_eq_norm]
      congr 1
      abel
    rw [heq, dist_comm x a] at adp
    have ae0W : dist a x ≤ r := Metric.mem_closedBall.mp ha
    have ui0 : dist (a + v) x ≤ r := Metric.mem_closedBall.mp has
    linarith
  have ui1 : ∀ᵐ z : Cover ∂volume,
      z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 →
        ∃ n : ℤ, z + (0, (n : ℝ)) ∈ E \ K := by
    filter_upwards [hcover] with z hz hzQ
    obtain ⟨n, hn⟩ := hz hzQ
    by_cases hnK : z + (0, (n : ℝ)) ∈ K
    · refine ⟨n + k, ?_⟩
      have heq : z + (0, ((n + k : ℤ) : ℝ)) = (z + (0, (n : ℝ))) + v := by
        ext <;> simp [v, add_assoc]
      rw [heq]
      exact ⟨(hKS hnK).2, uiZ _ hnK⟩
    · exact ⟨n, hn, hnK⟩
  have jG := owe (hE.measurableSet.diff hKm) ui1
  have mo : 0 < volume K :=
    (Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hr⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have asY : volume K + volume (E \ K) = volume E := by
    simpa only [inter_eq_right.mpr hKE] using measure_inter_add_sdiff E hKm
  have hsum : (1 : ℝ≥0∞) + volume K ≤ 1 + 0 := by
    simpa only [add_zero] using calc
      (1 : ℝ≥0∞) + volume K ≤ volume (E \ K) + volume K := add_le_add jG le_rfl
      _ = volume E := by rw [add_comm, asY]
      _ ≤ 1 := al5
  have hzero : volume K ≤ 0 := (ENNReal.add_le_add_iff_left (by norm_num)).mp hsum
  exact mo.not_ge hzero
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
private theorem oIv (b : AffineBasis (Fin 3) ℝ d6)
    (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    adz (b (i.succAbove 0)) (b (i.succAbove 1)) t ∈
      convexHull ℝ (range b) := by
  apply segment_subset_convexHull (mem_range_self (i.succAbove 0))
    (mem_range_self (i.succAbove 1))
  rw [← affineSegment_eq_segment]
  refine ⟨t, ht, ?_⟩
  simp [adz, AffineMap.lineMap_apply, add_comm]
theorem gvN
    (face : auq d6)
    (C : Qs d6 d6)
    (b : AffineBasis (Fin 3) ℝ d6)
    (hsource : convexHull ℝ (range b) ⊆ C.source)
    (fq : ∀ k : Fin 3, (face.boundary k).map = C ∘
      adz (b (k.succAbove 0)) (b (k.succAbove 1))) (k : Fin 3) :
    InjOn (face.boundary k).map (Icc (0 : ℝ) 1) := by
  have hne : b (k.succAbove 1) - b (k.succAbove 0) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have h := Fin.succAbove_right_injective (p := k) (b.ind.injective heq)
    norm_num at h
  intro t ht s hs heq
  rw [fq] at heq
  have h := C.injOn (hsource (oIv b k ht))
    (hsource (oIv b k hs)) heq
  exact smul_left_injective ℝ hne (add_left_cancel h)
theorem uO5
    (face : auq d6)
    (C : Qs d6 d6)
    (basis : AffineBasis (Fin 3) ℝ d6)
    (hsource : convexHull ℝ (range basis) ⊆ C.source)
    (o7 : face.carrier = C '' convexHull ℝ (range basis))
    (fq : ∀ k : Fin 3, (face.boundary k).map = C ∘
      adz (basis (k.succAbove 0)) (basis (k.succAbove 1)))
    {F : Qs d6 d6}
    {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc F lo a b ua wa ub wb ra rb)
    (k : Fin 3) (right : Bool) {t u : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hpoint : (face.boundary k).map t = (B.ajE right).map u)
    (aLO : (B.ajE right).map '' Icc (0 : ℝ) 1 ⊆
      (face.boundary k).map '' Icc (0 : ℝ) 1)
    (hinter : face.carrier ∩ B.carrier ⊆ frontier face.carrier) :
    (face.boundary k).map t ∈ interior (face.carrier ∪ B.carrier) := by
  let other := ⋃ j : {j : Fin 3 // j ≠ k}, (face.boundary j).map '' Icc (0 : ℝ) 1
  have abZ : Qf other := isCompact_iUnion (fun j =>
    isCompact_Icc.image_of_continuousOn (face.boundary j).smooth.continuousOn)
  have hnot : (face.boundary k).map t ∉ other := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact ffl face C basis hsource fq
      (Ne.symm j.property) ht hj
  obtain ⟨N, hN, huN, aXc⟩ := B.jyn right hu
  have l7 : closure (interior face.carrier) = face.carrier := by
    rw [o7]
    exact ckN C basis hsource
  have hdisjoint : Disjoint (interior face.carrier) (interior B.carrier) := by
    apply disjoint_left.mpr
    intro z hz hzB
    exact disjoint_left.mp disjoint_interior_frontier hz
      (hinter ⟨interior_subset hz, interior_subset hzB⟩)
  apply (face.boundary k).gvM (0 : d6)
    (gvN face C basis hsource fq k)
    (by intro z _; simp) (face.jxE k)
    face.aoL B.aoL l7 B.cPj hdisjoint ht
    (face.aoL.frontier_subset
      (face.aPE k ⟨t, Ioo_subset_Icc_self ht, rfl⟩))
    (hpoint ▸ B.aoL.frontier_subset
      (B.cPt right ⟨u, Ioo_subset_Icc_self hu, rfl⟩))
    ((abZ.isClosed.isOpen_compl.inter hN).mem_nhds ⟨hnot, hpoint ▸ huN⟩)
  · rintro q ⟨hqN, aCe⟩
    rw [face.bLg] at aCe
    obtain ⟨j, hj⟩ := mem_iUnion.mp aCe
    by_cases hjk : j = k
    · simpa only [hjk] using hj
    · exact False.elim (hqN.1 (mem_iUnion.mpr ⟨⟨j, hjk⟩, hj⟩))
  · exact fun q hq => aLO (aXc ⟨hq.1.2, hq.2⟩)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle Matrix ENNReal
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uDz
    (N : ajz)
    {e : d6 → d6}
    {gamma target : ℝ → d6} {s c : ℝ}
    (he : Qm ℝ e (gamma s)) (hg : Qm ℝ gamma s)
    (hlift : (e ∘ gamma) =ᶠ[𝓝 s] target)
    (hbound : ∀ v : d6,
      c ^ 2 * (aot N.metric 1 (gamma s 0) ^ 2 * (v 0) ^ 2 +
        (v 1) ^ 2) ≤ N.metric.inner (e (gamma s))
          (fderiv ℝ e (gamma s) v) (fderiv ℝ e (gamma s) v)) :
    c * aot N.metric 1 (gamma s 0) * |deriv gamma s 0| ≤
      Real.sqrt (N.metric.inner (target s) (deriv target s) (deriv target s)) := by
  have hchain : Qp (e ∘ gamma) (fderiv ℝ e (gamma s) (deriv gamma s)) s :=
    he.hasFDerivAt.comp_hasDerivAt s hg.hasDerivAt
  have hd : fderiv ℝ e (gamma s) (deriv gamma s) = deriv target s :=
    (hchain.congr_of_eventuallyEq hlift.symm).deriv.symm
  have hpoint : e (gamma s) = target s := hlift.self_of_nhds
  have h := hbound (deriv gamma s)
  rw [hd, hpoint] at h
  apply Real.le_sqrt_of_sq_le
  have d6V : 0 ≤ c ^ 2 * (deriv gamma s 1) ^ 2 :=
    mul_nonneg (sq_nonneg c) (sq_nonneg _)
  rw [mul_pow, mul_pow, sq_abs]
  nlinarith only [h, d6V]
theorem uDA
    (N : ajz)
    {e : d6 → d6}
    {gamma target : ℝ → d6}
    {J B : Set ℝ} (hJ : IsOpen J) (hg : Qq ℝ ∞ gamma J)
    (he : ∀ s ∈ J, Qm ℝ e (gamma s))
    (hlift : ∀ s ∈ J, e (gamma s) = target s)
    (hB : Qr B) (hBJ : B ⊆ J)
    (hinj : InjOn (fun s => gamma s 0) B) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ s ∈ B, ∀ v : d6,
      c ^ 2 * (aot N.metric 1 (gamma s 0) ^ 2 * (v 0) ^ 2 +
        (v 1) ^ 2) ≤ N.metric.inner (e (gamma s))
          (fderiv ℝ e (gamma s) v) (fderiv ℝ e (gamma s) v)) :
    ENNReal.ofReal c *
        (∫⁻ a in (fun s => gamma s 0) '' B,
          ENNReal.ofReal (aot N.metric 1 a)) ≤
      ∫⁻ s in B, ENNReal.ofReal
        (Real.sqrt (N.metric.inner (target s) (deriv target s) (deriv target s))) := by
  let f : ℝ → ℝ := fun s => gamma s 0
  let f' : ℝ → ℝ := fun s => deriv gamma s 0
  have hga (s : ℝ) (hs : s ∈ B) : ContDiffAt ℝ ∞ gamma s :=
    hg.contDiffAt (hJ.mem_nhds (hBJ hs))
  have hdf (s : ℝ) (hs : s ∈ B) : Qp f (f' s) s :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (gamma s) 0).comp_hasDerivAt s
      ((hga s hs).differentiableAt (by simp)).hasDerivAt
  have apo := lintegral_image_eq_lintegral_abs_deriv_mul hB
    (fun s hs => (hdf s hs).hasDerivWithinAt) hinj
    (fun a => ENNReal.ofReal (aot N.metric 1 a))
  rw [apo, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hB
  intro s hs
  have oM := uDz N (he s (hBJ hs))
    ((hga s hs).differentiableAt (by simp)) (target := target)
    (c := c) (hbound := hbound s hs) (by
      filter_upwards [hJ.mem_nhds (hBJ hs)] with x hx
      exact hlift x hx)
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  convert oM using 1
  dsimp only [f, f']
  ring
theorem uDy
    (N : ajz)
    {e : d6 → d6}
    {gamma target : ℝ → d6}
    {J B T : Set ℝ} (hJ : IsOpen J) (hg : Qq ℝ ∞ gamma J)
    (he : ∀ s ∈ J, Qm ℝ e (gamma s))
    (hlift : ∀ s ∈ J, e (gamma s) = target s)
    (hB : Qr B) (hBJ : B ⊆ J) (hBT : B ⊆ T)
    (eNy : InjOn target T)
    {height : ℝ → ℝ} (r7 : ∀ s ∈ B, gamma s 1 = height (gamma s 0))
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ s ∈ B, ∀ v : d6,
      c ^ 2 * (aot N.metric 1 (gamma s 0) ^ 2 * (v 0) ^ 2 +
        (v 1) ^ 2) ≤ N.metric.inner (e (gamma s))
          (fderiv ℝ e (gamma s) v) (fderiv ℝ e (gamma s) v)) :
    ENNReal.ofReal c *
        (∫⁻ a in (fun s => gamma s 0) '' B,
          ENNReal.ofReal (aot N.metric 1 a)) ≤
      ∫⁻ s in B, ENNReal.ofReal
        (Real.sqrt (N.metric.inner (target s) (deriv target s) (deriv target s))) := by
  apply uDA N hJ hg he hlift hB hBJ ?_ hc hbound
  intro x hx y hy hxy
  change gamma x 0 = gamma y 0 at hxy
  have kN : gamma x = gamma y := by
    ext i
    fin_cases i
    · exact hxy
    · change gamma x 1 = gamma y 1
      rw [r7 x hx, r7 y hy, hxy]
  apply eNy (hBT hx) (hBT hy)
  rw [← hlift x (hBJ hx), ← hlift y (hBJ hy), kN]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle Matrix ENNReal
namespace PoincareMT
def jwY
    (e : d6 → d6) (height : ℝ → ℝ) (S : Set ℝ) : Set ℝ :=
  {b | b ∈ Ico (0 : ℝ) acA ∧
    ∃ a ∈ S, e !₂[a, height a] = r9 2 b}
theorem uDO
    (N : ajz) (e : d6 → d6)
    (he : Differentiable ℝ e)
    (F : Qs d6 d6)
    (hF : (F : d6 → d6) = e)
    (hFi : Qq ℝ ∞ F.symm F.target)
    {S : Set ℝ} (hS : Qr S) {height : ℝ → ℝ} (hh : Measurable height)
    (hsource : ∀ a ∈ S, !₂[a, height a] ∈ F.source)
    (j6 : ∀ a ∈ S, ‖e !₂[a, height a]‖ = 2)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ a ∈ S, ∀ v : d6,
      c ^ 2 * (aot N.metric 1 a ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
        N.metric.inner (e !₂[a, height a])
          (fderiv ℝ e !₂[a, height a] v) (fderiv ℝ e !₂[a, height a] v)) :
    Qr (jwY e height S) ∧
      ENNReal.ofReal c * (∫⁻ a in S, ENNReal.ofReal (aot N.metric 1 a)) ≤
        ∫⁻ b in jwY e height S,
          ENNReal.ofReal (aot N.metric 2 b) := by
  classical
  let J := r9 2 ⁻¹' F.target
  let raw : ℝ → d6 := F.symm ∘ r9 2
  have hbc := bqB (2 : ℝ)
  have hJ : IsOpen J := F.open_target.preimage hbc.continuous
  have z8 : Qq ℝ ∞ raw J :=
    hFi.comp hbc.contDiffOn (fun _ hs => hs)
  let gamma : ℝ → d6 := J.piecewise raw 0
  have heq (b : ℝ) (hb : b ∈ J) : gamma b = raw b := by
    simp only [gamma, piecewise_eq_of_mem J raw 0 hb]
  have hgm : Measurable gamma := z8.continuousOn.measurable_piecewise
    continuous_zero.continuousOn hJ.measurableSet
  have hg : Qq ℝ ∞ gamma J := z8.congr (fun b hb => heq b hb)
  have hg0 : Measurable (fun b => gamma b 0) := by fun_prop
  have hg1 : Measurable (fun b => gamma b 1) := by fun_prop
  have hlift (b : ℝ) (hb : b ∈ J) : e (gamma b) = r9 2 b := by
    rw [heq b hb, ← hF]
    exact F.right_inv hb
  have hbase (a : ℝ) (ha : a ∈ S) (b : ℝ)
      (hab : e !₂[a, height a] = r9 2 b) :
      b ∈ J ∧ gamma b = !₂[a, height a] := by
    have hb : b ∈ J := by
      change r9 2 b ∈ F.target
      rw [← hab, ← hF]
      exact F.map_source (hsource a ha)
    refine ⟨hb, ?_⟩
    rw [heq b hb]
    change F.symm (r9 2 b) = !₂[a, height a]
    rw [← hab, ← hF]
    exact F.left_inv (hsource a ha)
  let B := (Ico (0 : ℝ) acA ∩ J) ∩
    {b | gamma b 0 ∈ S} ∩ {b | gamma b 1 = height (gamma b 0)}
  have hB : Qr B :=
    ((measurableSet_Ico.inter hJ.measurableSet).inter (hS.preimage hg0)).inter
      (measurableSet_eq_fun hg1 (hh.comp hg0))
  have hBJ : B ⊆ J := fun _ hb => hb.1.1.2
  have hBP : B ⊆ Ico (0 : ℝ) acA := fun _ hb => hb.1.1.1
  have r7 (b : ℝ) (hb : b ∈ B) : gamma b 1 = height (gamma b 0) := hb.2
  have azW (b : ℝ) (hb : b ∈ B) : !₂[gamma b 0, height (gamma b 0)] = gamma b := by
    rw [← r7 b hb]
    ext i
    fin_cases i <;> rfl
  have fK9 : B = jwY e height S := by
    ext b
    constructor
    · intro hb
      refine ⟨hBP hb, gamma b 0, hb.1.2, ?_⟩
      rw [azW b hb]
      exact hlift b (hBJ hb)
    · rintro ⟨hb, a, ha, hab⟩
      obtain ⟨hbJ, cHc⟩ := hbase a ha b hab
      exact ⟨⟨⟨hb, hbJ⟩, by simpa only [mem_ofPred_eq, cHc, Matrix.cons_val_zero] using ha⟩,
        by simp only [mem_ofPred_eq, cHc, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]⟩
  have himage : (fun b => gamma b 0) '' B = S := by
    apply Subset.antisymm
    · rintro _ ⟨b, hb, rfl⟩
      exact hb.1.2
    · intro a ha
      obtain ⟨b, hb, hab⟩ := oDQ (j6 a ha)
      obtain ⟨_, cHc⟩ := hbase a ha b hab
      refine ⟨b, ?_, ?_⟩
      · rw [fK9]
        exact ⟨hb, a, ha, hab⟩
      · simp only [cHc, Matrix.cons_val_zero]
  have uj := uDN N hJ hg
    (fun b _ => he (gamma b)) hlift hB hBJ hBP r7 hc (by
      intro b hb v
      have h := hbound (gamma b 0) hb.1.2 v
      rw [azW b hb] at h
      exact h)
  rw [himage, fK9] at uj
  exact ⟨fK9 ▸ hB, uj⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function
open scoped Topology ContDiff
namespace PoincareMT
theorem jwR
    {gamma : ℝ → d6} {a b T : ℝ}
    (hab : a < b) (p8 : b - a < acA) (hT : 0 < T)
    (hg : Qe gamma) (hi : InjOn gamma (Icc 0 T))
    (h0 : gamma 0 = r9 1 a)
    (h1 : gamma T = r9 1 b)
    (lU : ∀ t ∈ Ioo 0 T, 1 < ‖gamma t‖) :
    ∃ U V : Set d6,
      IsOpen U ∧ IsOpen V ∧ Qt U ∧ Qt V ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧ Disjoint U V ∧
      U ∪ V = (r9 1 '' Icc a b ∪ gamma '' Icc 0 T)ᶜ ∧
      frontier U = r9 1 '' Icc a b ∪ gamma '' Icc 0 T ∧
      frontier V = r9 1 '' Icc a b ∪ gamma '' Icc 0 T ∧
      Qf (closure U) := by
  let c : ℝ → d6 :=
    fun x => r9 1 ((b - a) * x + a)
  let q : ℝ → d6 := fun x => gamma (T * x)
  have u7 (x : ℝ) (hx : x ∈ Icc 0 1) : (b - a) * x + a ∈ Icc a b :=
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have b0g (x : ℝ) (hx : x ∈ Icc 0 1) : T * x ∈ Icc 0 T :=
    ⟨mul_nonneg hT.le hx.1, by nlinarith [hx.2]⟩
  have hc : Qd c (Icc 0 1) :=
    ((bqB 1).continuous.comp
      ((continuous_const.mul continuous_id).add continuous_const)).continuousOn
  have hci : InjOn c (Icc 0 1) := by
    intro x hx y hy hxy
    have h := cHI p8
      (u7 x hx) (u7 y hy) hxy
    nlinarith
  have hq : Qd q (Icc 0 1) :=
    (hg.comp (continuous_const.mul continuous_id)).continuousOn
  have hqi : InjOn q (Icc 0 1) := by
    intro x hx y hy hxy
    exact mul_left_cancel₀ hT.ne' (hi (b0g x hx) (b0g y hy) hxy)
  have hc0 : c 0 = q 0 := by simpa only [c, q, mul_zero, zero_add] using h0.symm
  have hc1 : c 1 = q 1 := by
    simpa only [c, q, mul_one, sub_add_cancel] using h1.symm
  have nZ : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
      c x = q y → (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := by
    intro x hx y hy heq
    by_cases hy0 : y = 0
    · subst y
      exact Or.inl ⟨hci hx (by norm_num) (heq.trans hc0.symm), rfl⟩
    by_cases hy1 : y = 1
    · subst y
      exact Or.inr ⟨hci hx (by norm_num) (heq.trans hc1.symm), rfl⟩
    have hnorm := lU (T * y)
      ⟨mul_pos hT (lt_of_le_of_ne hy.1 (Ne.symm hy0)),
        mul_lt_of_lt_one_right hT (lt_of_le_of_ne hy.2 hy1)⟩
    change 1 < ‖q y‖ at hnorm
    rw [← heq] at hnorm
    exact False.elim ((lt_irrefl (1 : ℝ))
      (by simpa only [c, bg7] using hnorm))
  have cHM : c '' Icc 0 1 = r9 1 '' Icc a b := by
    change (r9 1 ∘ fun x => (b - a) * x + a) '' Icc 0 1 = _
    rw [image_comp, image_affine_Icc' (sub_pos.mpr hab)]
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel]
  have bg8 : q '' Icc 0 1 = gamma '' Icc 0 T := by
    change (gamma ∘ fun x => T * x) '' Icc 0 1 = _
    rw [image_comp, image_mul_left_Icc' hT]
    simp only [mul_zero, mul_one]
  obtain ⟨U, V, hU, hV, hpU, hpV, hbU, hbV, hd, hcover, hfU, hfV, hcompact⟩ :=
    jxa hc hq hci hqi hc0 hc1 nZ
  rw [cHM, bg8] at hcover hfU hfV
  exact ⟨U, V, hU, hV, hpU, hpV, hbU, hbV, hd, hcover, hfU, hfV, hcompact⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
theorem uGe
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V)
    (hUV : Disjoint U V) (hcover : U ∪ V = (frontier U)ᶜ)
    (cW : frontier U = frontier V) (hsub : closure U ⊆ ap4)
    {alpha beta : ℝ → d6} {a b A B : ℝ}
    (hab : a < b) (p8 : b - a < acA) (hA : 0 < A) (hB : 0 < B)
    (ha : Qe alpha) (hb : Qe beta)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (ha0 : alpha 0 = r9 1 a)
    (hb0 : beta 0 = r9 1 b)
    (a5w : ∀ s ∈ Ioc 0 A, 1 < ‖alpha s‖)
    (a6C : ∀ t ∈ Ioc 0 B, 1 < ‖beta t‖)
    (agL : r9 1 '' Icc a b ⊆ frontier U)
    (cZ6 : MapsTo alpha (Icc 0 A) (closure U))
    (cZ7 : MapsTo beta (Icc 0 B) (closure U)) (nZ : alpha A = beta B) :
    ∃ s t : ℝ, 0 < s ∧ s ≤ A ∧ 0 < t ∧ t ≤ B ∧ alpha s = beta t ∧
      (∀ x ∈ Icc 0 s, ∀ y ∈ Icc 0 t, alpha x = beta y → x = s ∧ y = t) ∧
      ∃ W Y : Set d6,
        IsOpen W ∧ IsOpen Y ∧ Qt W ∧ Qt Y ∧
        Bornology.IsBounded W ∧ ¬ Bornology.IsBounded Y ∧ Disjoint W Y ∧
        W ∪ Y = (frontier W)ᶜ ∧ frontier Y = frontier W ∧
        frontier W = r9 1 '' Icc a b ∪
          (alpha '' Icc 0 s ∪ beta '' Icc 0 t) ∧
        Qf (closure W) ∧ W ⊆ U ∧ closure W ⊆ closure U ∧
        closure W ⊆ ap4 := by
  have hstart : alpha 0 ≠ beta 0 := by
    intro heq
    rw [ha0, hb0] at heq
    exact hab.ne (cHI p8
      ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ heq)
  have lcR : alpha 0 ∉ beta '' Icc 0 B := by
    rintro ⟨t, ht, heq⟩
    by_cases ht0 : t = 0
    · exact hstart (ht0 ▸ heq.symm)
    have hnorm := a6C t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
    rw [heq, ha0, bg7] at hnorm
    exact (lt_irrefl (1 : ℝ)) hnorm
  have lcS : beta 0 ∉ alpha '' Icc 0 A := by
    rintro ⟨s, hs, heq⟩
    by_cases hs0 : s = 0
    · exact hstart (hs0 ▸ heq)
    have hnorm := a5w s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
    rw [heq, hb0, bg7] at hnorm
    exact (lt_irrefl (1 : ℝ)) hnorm
  obtain ⟨s, t, hs, hsA, ht, htB, hst, fO⟩ :=
    lcT ha hb lcR lcS
      ⟨A, ⟨hA.le, le_rfl⟩, B, ⟨hB.le, le_rfl⟩, nZ⟩
  obtain ⟨s', t', hs', hs's, ht', ht't, hst', W, Y, hW, hY, hpW, hpY,
      hbW, hbY, hWY, hcW, hfW, hfY, hkW⟩ :=
    uGf hab p8 ha hb
      (hai.mono (Icc_subset_Icc_right hsA)) (hbi.mono (Icc_subset_Icc_right htB))
      ha0 hb0 (fun x hx => a5w x ⟨hx.1, hx.2.trans hsA⟩)
      (fun y hy => a6C y ⟨hy.1, hy.2.trans htB⟩)
      ⟨s, ⟨hs.le, le_rfl⟩, t, ⟨ht.le, le_rfl⟩, hst⟩
  obtain ⟨rfl, rfl⟩ := fO s' ⟨hs'.le, hs's⟩ t' ⟨ht'.le, ht't⟩ hst'
  have eNs : frontier W ⊆ closure U := by
    rw [hfW]
    refine union_subset (agL.trans frontier_subset_closure) (union_subset ?_ ?_)
    · rintro z ⟨x, hx, rfl⟩
      exact cZ6 ⟨hx.1, hx.2.trans hsA⟩
    · rintro z ⟨y, hy, rfl⟩
      exact cZ7 ⟨hy.1, hy.2.trans htB⟩
  have aGe : W ⊆ U := fKX
    hU hV hW hY hpV hbW hbV hUV hWY hcover (by simpa only [hfW] using hcW)
      cW eNs
  exact ⟨s', t', hs', hsA, ht', htB, hst', fO, W, Y, hW, hY, hpW, hpY, hbW, hbY,
    hWY, by simpa only [hfW] using hcW, hfY.trans hfW.symm, hfW, hkW, aGe,
    closure_mono aGe, (closure_mono aGe).trans hsub⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
namespace PoincareMT
theorem uLo
    {e : d6 → d6} (he : Qi ℝ ∞ e)
    (hbase : ∀ p, e !₂[p, 0] = r9 1 p)
    {a T h : ℝ} (hT : 0 < T) (hTh : T ≤ h)
    (as2 : 0 < inner ℝ (r9 1 a)
      (deriv (fun t => e !₂[a, t]) 0))
    (lU : ∀ t ∈ Ioo 0 T, 1 < ‖e !₂[a, t]‖ ∧ ‖e !₂[a, t]‖ < 2)
    (hreg : ∀ t ∈ Icc 0 T, Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, t]))
    {I : Set ℝ} (hI : IsOpen I) (haI : a ∈ I)
    (aDB : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → ∀ A ∈ Ioo 0 h, ∀ B ∈ Ioo 0 h,
      InjOn (fun t => e !₂[p, t]) (Icc 0 A) →
      InjOn (fun t => e !₂[q, t]) (Icc 0 B) →
      (∀ t ∈ Ioc 0 A, 1 < ‖e !₂[p, t]‖ ∧ ‖e !₂[p, t]‖ < 2) →
      (∀ t ∈ Ioc 0 B, 1 < ‖e !₂[q, t]‖ ∧ ‖e !₂[q, t]‖ < 2) →
      e !₂[p, A] ≠ e !₂[q, B]) : InjOn (fun t => e !₂[a, t]) (Icc 0 T) := by
  classical
  have hh : 0 < h := hT.trans_le hTh
  have jh (z : d6) : !₂[z 0, z 1] = z := by ext i; fin_cases i <;> rfl
  have ckM : Continuous (fun z : d6 => z 0) := by fun_prop
  have eMI : Continuous (fun z : d6 => z 1) := by fun_prop
  have w8 : Continuous (fun t : ℝ => (!₂[a, t] : d6)) := by fun_prop
  obtain ⟨F0, uN2, _, hF0, _, _⟩ := d6W
    isOpen_univ (contMDiff_iff_contDiff.mpr he).contMDiffOn (mem_univ _)
    (hreg 0 ⟨le_rfl, hT.le⟩)
  obtain ⟨epsilon, hepsilon, W, hW, haW, ad6⟩ :=
    oHV he hbase as2 F0.open_source uN2
  let d := min epsilon (h / 2)
  have hd : 0 < d := lt_min hepsilon (by positivity)
  have hde : d ≤ epsilon := min_le_left _ _
  have hdh : d < h := (min_le_right _ _).trans_lt (by linarith only [hh])
  let C : Set d6 := {z | z 0 ∈ W ∩ I ∧ |z 1| < d}
  have hC : IsOpen C := ((hW.inter hI).preimage ckM).inter
    (isOpen_lt eMI.abs continuous_const)
  have haC : !₂[a, 0] ∈ C := ⟨⟨haW, haI⟩, by
    change |(0 : ℝ)| < d
    simpa only [abs_zero] using hd⟩
  have bth : C ⊆ F0.source := by
    intro z hz
    have ht : z 1 ∈ Icc (-epsilon) epsilon := abs_le.mp (hz.2.le.trans hde)
    simpa only [jh] using (ad6 (z 0) hz.1.1 (z 1) ht).1
  let Q : Set d6 := {z | z 0 ∈ I ∧ 0 < z 1 ∧ z 1 < h ∧
    InjOn (fun t => e !₂[z 0, t]) (Icc 0 (z 1)) ∧
    ∀ t ∈ Ioc 0 (z 1), 1 < ‖e !₂[z 0, t]‖ ∧ ‖e !₂[z 0, t]‖ < 2}
  have oHW : ∀ z ∈ C, 0 < z 1 → z ∈ Q := by
    intro z hz hzpos
    have hzd : z 1 < d := by simpa only [abs_of_pos hzpos] using hz.2
    have ahG (t : ℝ) (ht : t ∈ Icc 0 (z 1)) : !₂[z 0, t] ∈ C :=
      ⟨hz.1, by
        change |t| < d
        simpa only [abs_of_nonneg ht.1] using ht.2.trans_lt hzd⟩
    refine ⟨hz.1.2, hzpos, hzd.trans hdh, ?_, ?_⟩
    · intro s hs t ht heq
      have hst := F0.injOn (bth (ahG s hs)) (bth (ahG t ht))
        (by simpa only [hF0] using heq)
      exact congrArg (fun x : d6 => x 1) hst
    · intro t ht
      have htc : t ∈ Icc (-epsilon) epsilon :=
        ⟨by linarith only [hepsilon, ht.1], ht.2.trans (hzd.le.trans hde)⟩
      have hc := ad6 (z 0) hz.1.1 t htc
      exact ⟨hc.2.2.2 ht.1, hc.2.1⟩
  have oHX : ∀ z ∈ C, z 1 ≤ 0 → ‖e z‖ ≤ 1 := by
    intro z hz bLR
    rcases bLR.eq_or_lt with hz0 | b93
    · rw [← jh z, hz0, hbase, bg7]
    · have ht : z 1 ∈ Icc (-epsilon) epsilon := abs_le.mp (hz.2.le.trans hde)
      have hc := (ad6 (z 0) hz.1.1 (z 1) ht).2.2.1 b93
      simpa only [jh] using hc.le
  have clL (z : d6) (hz : z ∈ Q) : 1 < ‖e z‖ := by
    simpa only [jh] using (hz.2.2.2.2 (z 1) ⟨hz.2.1, le_rfl⟩).1
  have fMe : InjOn e Q := by
    intro x hx y hy heq
    have heq' : e !₂[x 0, x 1] = e !₂[y 0, y 1] := by simpa only [jh] using heq
    by_cases hxy : x 0 = y 0
    · have ht : x 1 = y 1 := by
        rcases le_total (x 1) (y 1) with hle | hle
        · rw [hxy] at heq'
          exact hy.2.2.2.1 ⟨hx.2.1.le, hle⟩ ⟨hy.2.1.le, le_rfl⟩ heq'
        · rw [← hxy] at heq'
          exact hx.2.2.2.1 ⟨hx.2.1.le, le_rfl⟩ ⟨hy.2.1.le, hle⟩ heq'
      ext i
      fin_cases i
      · exact hxy
      · exact ht
    · exact (aDB (x 0) hx.1 (y 0) hy.1 hxy (x 1) ⟨hx.2.1, hx.2.2.1⟩
        (y 1) ⟨hy.2.1, hy.2.2.1⟩ hx.2.2.2.1 hy.2.2.2.1 hx.2.2.2.2 hy.2.2.2.2 heq').elim
  let P := Q ∪ C
  have bOZ : InjOn e P := by
    intro x hx y hy heq
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact fMe hx hy heq
    · by_cases hypos : 0 < y 1
      · exact fMe hx (oHW y hy hypos) heq
      · have hn := clL x hx
        rw [heq] at hn
        exact (not_lt_of_ge (oHX y hy (le_of_not_gt hypos)) hn).elim
    · by_cases hxpos : 0 < x 1
      · exact fMe (oHW x hx hxpos) hy heq
      · have hn := clL y hy
        rw [← heq] at hn
        exact (not_lt_of_ge (oHX x hx (le_of_not_gt hxpos)) hn).elim
    · exact F0.injOn (bth hx) (bth hy) (by simpa only [hF0] using heq)
  by_contra hnot
  have hlocal (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∃ J : Set ℝ, IsOpen J ∧ t ∈ J ∧ InjOn (fun s => e !₂[a, s]) J := by
    obtain ⟨F, htF, _, hF, _, _⟩ := d6W
      isOpen_univ (contMDiff_iff_contDiff.mpr he).contMDiffOn (mem_univ _) (hreg t ht)
    refine ⟨(fun s => !₂[a, s]) ⁻¹' F.source, F.open_source.preimage w8, htF, ?_⟩
    intro s hs v hv heq
    exact congrArg (fun z : d6 => z 1)
      (F.injOn hs hv (by simpa only [hF] using heq))
  obtain ⟨s, t, hs, hst, htT, aqe, hprefix⟩ :=
    oEj (he.continuous.comp w8) hlocal hnot
  change e !₂[a, s] = e !₂[a, t] at aqe
  change InjOn (fun v => e !₂[a, v]) (Ico 0 t) at hprefix
  have htpos : 0 < t := hs.trans_lt hst
  have uN3 : (fun v => !₂[a, v]) '' Ioo 0 t ⊆ P := by
    rintro _ ⟨v, hv, rfl⟩
    refine Or.inl ⟨haI, hv.1, hv.2.trans_le (htT.trans hTh), ?_, ?_⟩
    · exact hprefix.mono (show Icc 0 v ⊆ Ico 0 t from
        fun u hu => ⟨hu.1, hu.2.trans_lt hv.2⟩)
    · intro u hu
      exact lU u ⟨hu.1, (hu.2.trans_lt hv.2).trans_le htT⟩
  have fMf : !₂[a, t] ∈ closure P := by
    apply (closure_mono uN3)
    apply image_closure_subset_closure_image w8
    refine ⟨t, ?_, rfl⟩
    rw [closure_Ioo htpos.ne]
    exact ⟨htpos.le, le_rfl⟩
  have hsource : ∃ O : Set d6, IsOpen O ∧ !₂[a, s] ∈ O ∧ O ⊆ P := by
    rcases hs.eq_or_lt with hs0 | agR
    · have hs' : s = 0 := hs0.symm
      exact ⟨C, hC, hs' ▸ haC, subset_union_right⟩
    · obtain ⟨v, hsv, hvt⟩ := exists_between hst
      have alA : 0 < v := agR.trans hsv
      obtain ⟨W', hW', uN4, aBd⟩ := uN5
        he hbase alA as2
        (fun u hu => lU u ⟨hu.1, (hu.2.trans_lt hvt).trans_le htT⟩)
        (hprefix.mono (show Icc 0 v ⊆ Ico 0 t from
          fun u hu => ⟨hu.1, hu.2.trans_lt hvt⟩))
        (fun u hu => hreg u ⟨hu.1, (hu.2.trans hvt.le).trans htT⟩)
      let O : Set d6 := {z | z 0 ∈ W' ∩ I ∧ z 1 ∈ Ioo 0 v}
      have hO : IsOpen O := ((hW'.inter hI).preimage ckM).inter
        (isOpen_Ioo.preimage eMI)
      refine ⟨O, hO, ⟨⟨uN4, haI⟩, agR, hsv⟩, ?_⟩
      intro z hz
      refine Or.inl ⟨hz.1.2, hz.2.1, (hz.2.2.trans hvt).trans_le (htT.trans hTh), ?_, ?_⟩
      · exact (aBd (z 0) hz.1.1).1.mono (Icc_subset_Icc_right hz.2.2.le)
      · intro u hu
        exact (aBd (z 0) hz.1.1).2 u ⟨hu.1, hu.2.trans hz.2.2.le⟩
  obtain ⟨O, hO, hsO, hOP⟩ := hsource
  obtain ⟨F, hsF, hFO, hF, _, _⟩ := d6W hO
    (contMDiff_iff_contDiff.mpr he).contMDiffOn hsO (hreg s ⟨hs, hst.le.trans htT⟩)
  have htarget : e !₂[a, t] ∈ F.target := by
    rw [← aqe]
    simpa only [hF] using F.map_source hsF
  have heq := uAL he.continuous.continuousAt bOZ
    fMf F (fun z _ => congrFun hF z) (hFO.trans hOP) htarget
  have wL : F.symm (e !₂[a, t]) = !₂[a, s] := by
    rw [← aqe, ← hF]
    exact F.left_inv hsF
  rw [wL] at heq
  have htime := congrArg (fun z : d6 => z 1) heq
  exact hst.ne htime.symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function Metric
open scoped Topology ContDiff
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem oEa
    {alpha beta base : ℝ → d6} {A B s t : ℝ}
    (ha : Qe alpha) (hb : Qe beta)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hc : Qd base (Icc 0 1)) (hci : InjOn base (Icc 0 1))
    (hstart : base 0 = alpha 0) (j6 : base 1 = beta 0)
    (hca : ∀ x ∈ Icc 0 1, ∀ q ∈ Icc 0 A,
      base x = alpha q → x = 0 ∧ q = 0)
    (hcb : ∀ x ∈ Icc 0 1, ∀ q ∈ Icc 0 B,
      base x = beta q → x = 1 ∧ q = 0)
    (hs : 0 < s) (hsA : s ≤ A) (ht : 0 < t) (htB : t ≤ B)
    (hst : alpha s = beta t)
    (fO : ∀ x ∈ Icc 0 s, ∀ y ∈ Icc 0 t,
      alpha x = beta y → x = s ∧ y = t) :
    ∃ U V : Set d6,
      IsOpen U ∧ IsOpen V ∧ Qt U ∧ Qt V ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧ Disjoint U V ∧
      U ∪ V = (base '' Icc 0 1 ∪ (alpha '' Icc 0 s ∪ beta '' Icc 0 t))ᶜ ∧
      frontier U = base '' Icc 0 1 ∪ (alpha '' Icc 0 s ∪ beta '' Icc 0 t) ∧
      frontier V = base '' Icc 0 1 ∪ (alpha '' Icc 0 s ∪ beta '' Icc 0 t) ∧
      Qf (closure U) := by
  let f : ℝ → d6 := fun x => alpha (s * x)
  let g : ℝ → d6 := fun x => beta (t * (1 - x))
  have dan (x : ℝ) (hx : x ∈ Icc 0 1) : s * x ∈ Icc 0 s :=
    ⟨mul_nonneg hs.le hx.1, by nlinarith [hx.2]⟩
  have b0g (x : ℝ) (hx : x ∈ Icc 0 1) : t * (1 - x) ∈ Icc 0 t :=
    ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩
  have hf : Qd f (Icc 0 1) :=
    (ha.comp (continuous_const.mul continuous_id)).continuousOn
  have hg : Qd g (Icc 0 1) :=
    (hb.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hfi : InjOn f (Icc 0 1) := by
    intro x hx y hy hxy
    have h := hai ⟨(dan x hx).1, (dan x hx).2.trans hsA⟩
      ⟨(dan y hy).1, (dan y hy).2.trans hsA⟩ hxy
    exact mul_left_cancel₀ hs.ne' h
  have hgi : InjOn g (Icc 0 1) := by
    intro x hx y hy hxy
    have h := hbi ⟨(b0g x hx).1, (b0g x hx).2.trans htB⟩
      ⟨(b0g y hy).1, (b0g y hy).2.trans htB⟩ hxy
    nlinarith
  have hfg : f 1 = g 0 := by simpa only [f, g, mul_one, sub_zero] using hst
  have lcO : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
      f x = g y → x = 1 ∧ y = 0 := by
    intro x hx y hy hxy
    have h := fO (s * x) (dan x hx) (t * (1 - y)) (b0g y hy) hxy
    constructor <;> nlinarith [h.1, h.2]
  obtain ⟨q, hq, hqi, hq0, hq1, bg8⟩ :=
    jw9 hf hg hfi hgi hfg lcO
  have aNM : f '' Icc 0 1 = alpha '' Icc 0 s := by
    change (alpha ∘ fun x => s * x) '' Icc 0 1 = _
    rw [image_comp, image_mul_left_Icc' hs]
    simp only [mul_zero, mul_one]
  have ax9 : g '' Icc 0 1 = beta '' Icc 0 t := by
    change (beta ∘ (fun x => t * x) ∘ (fun x => 1 - x)) '' Icc 0 1 = _
    rw [image_comp, image_comp, image_const_sub_Icc]
    norm_num only [sub_self, sub_zero]
    rw [image_mul_left_Icc' ht]
    simp only [mul_zero, mul_one]
  have dmQ : q 0 = alpha 0 := by simpa only [f, mul_zero] using hq0
  have dQi : q 1 = beta 0 := by simpa only [g, sub_self, mul_zero] using hq1
  have fLg : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
      base x = q y → (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := by
    intro x hx y hy hxy
    have caD : q y ∈ f '' Icc 0 1 ∪ g '' Icc 0 1 :=
      bg8 ▸ mem_image_of_mem q hy
    rcases caD with ⟨z, hz, hzq⟩ | ⟨z, hz, hzq⟩
    · have h := hca x hx (s * z)
        ⟨(dan z hz).1, (dan z hz).2.trans hsA⟩ (hxy.trans hzq.symm)
      refine Or.inl ⟨h.1, hqi hy (by norm_num) ?_⟩
      rw [← hxy, h.1, dmQ, hstart]
    · have h := hcb x hx (t * (1 - z))
        ⟨(b0g z hz).1, (b0g z hz).2.trans htB⟩ (hxy.trans hzq.symm)
      refine Or.inr ⟨h.1, hqi hy (by norm_num) ?_⟩
      rw [← hxy, h.1, dQi, j6]
  obtain ⟨U, V, hU, hV, hpU, hpV, hbU, hbV, hdisj, hcover, hfU, hfV, hcompact⟩ :=
    jxa hc hq hci hqi
      (hstart.trans dmQ.symm) (j6.trans dQi.symm) fLg
  rw [bg8, aNM, ax9] at hcover hfU hfV
  exact ⟨U, V, hU, hV, hpU, hpV, hbU, hbV, hdisj, hcover, hfU, hfV, hcompact⟩
theorem uEi
    {u : ℝ × ℝ → d6} (hu : Qi ℝ ∞ u)
    (fq : ∀ x : ℝ, u (x, 0) = r9 1 x)
    {a b A B : ℝ} (hab : a < b) (p8 : b - a < acA)
    (hai : InjOn (fun s : ℝ => u (a, s)) (Icc (0 : ℝ) A))
    (hbi : InjOn (fun t : ℝ => u (b, t)) (Icc (0 : ℝ) B))
    (a5w : ∀ s ∈ Ioc (0 : ℝ) A,
      1 < ‖u (a, s)‖ ∧ ‖u (a, s)‖ ≤ 2)
    (a6C : ∀ t ∈ Ioc (0 : ℝ) B,
      1 < ‖u (b, t)‖ ∧ ‖u (b, t)‖ ≤ 2)
    (nZ : ∃ s ∈ Icc (0 : ℝ) A, ∃ t ∈ Icc (0 : ℝ) B,
      u (a, s) = u (b, t)) :
    ∃ s t, ∃ U V : Set d6,
      0 < s ∧ s ≤ A ∧ 0 < t ∧ t ≤ B ∧ u (a, s) = u (b, t) ∧
      (∀ x ∈ Icc (0 : ℝ) s, ∀ y ∈ Icc (0 : ℝ) t,
        u (a, x) = u (b, y) → x = s ∧ y = t) ∧
      IsOpen U ∧ IsOpen V ∧ Qt U ∧ Qt V ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧
      Disjoint U V ∧ U ∪ V = (frontier U)ᶜ ∧
      frontier V = frontier U ∧ Qf (closure U) ∧
      closure U ⊆ ap4 ∧
      (frontier U = r9 1 '' Icc a b ∪
          ((fun s => u (a, s)) '' Icc 0 s ∪
            (fun t => u (b, t)) '' Icc 0 t) ∨
        frontier U = r9 1 '' Icc b (a + acA) ∪
          ((fun t => u (b, t)) '' Icc 0 t ∪
            (fun s => u (a, s)) '' Icc 0 s)) := by
  let alpha : ℝ → d6 := fun s => u (a, s)
  let beta : ℝ → d6 := fun t => u (b, t)
  have uEj : ContDiff ℝ ∞ (fun s : ℝ => (a, s)) := by fun_prop
  have uEk : ContDiff ℝ ∞ (fun t : ℝ => (b, t)) := by fun_prop
  have aal : Qe alpha := (hu.comp uEj).continuous
  have aam : Qe beta := (hu.comp uEk).continuous
  have ha0 : alpha 0 = r9 1 a := fq a
  have hb0 : beta 0 = r9 1 b := fq b
  have tO : ∃ s ∈ Icc (0 : ℝ) A, ∃ t ∈ Icc (0 : ℝ) B,
      alpha s = beta t := by simpa only [alpha, beta] using nZ
  let base₁ : ℝ → d6 :=
    fun x => r9 1 ((b - a) * x + a)
  have oEb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      (b - a) * x + a ∈ Icc a b :=
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have uEl : Qd base₁ (Icc (0 : ℝ) 1) :=
    ((bqB 1).continuous.comp
      ((continuous_const.mul continuous_id).add continuous_const)).continuousOn
  have lcP : InjOn base₁ (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have h := cHI p8
      (oEb x hx) (oEb y hy) hxy
    nlinarith
  have d6R : base₁ 0 = alpha 0 := by
    simpa only [base₁, mul_zero, zero_add] using ha0.symm
  have lcQ : base₁ 1 = beta 0 := by
    simpa only [base₁, mul_one, sub_add_cancel] using hb0.symm
  have oEc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) A,
      base₁ x = alpha q → x = 0 ∧ q = 0 := by
    intro x hx q hq heq
    have hq0 : q = 0 := by
      by_contra hne
      have hnorm := a5w q
        ⟨lt_of_le_of_ne hq.1 (Ne.symm hne), hq.2⟩
      have a3U : 1 < ‖alpha q‖ ∧ ‖alpha q‖ ≤ 2 := by
        simpa only [alpha] using hnorm
      rw [← heq] at a3U
      exact (lt_irrefl (1 : ℝ))
        (by simpa only [base₁, bg7] using a3U.1)
    refine ⟨lcP hx (by norm_num) ?_, hq0⟩
    rw [heq, hq0, d6R]
  have oEd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) B,
      base₁ x = beta q → x = 1 ∧ q = 0 := by
    intro x hx q hq heq
    have hq0 : q = 0 := by
      by_contra hne
      have hnorm := a6C q
        ⟨lt_of_le_of_ne hq.1 (Ne.symm hne), hq.2⟩
      have a3U : 1 < ‖beta q‖ ∧ ‖beta q‖ ≤ 2 := by
        simpa only [beta] using hnorm
      rw [← heq] at a3U
      exact (lt_irrefl (1 : ℝ))
        (by simpa only [base₁, bg7] using a3U.1)
    refine ⟨lcP hx (by norm_num) ?_, hq0⟩
    rw [heq, hq0, lcQ]
  have lcR : alpha 0 ∉ beta '' Icc (0 : ℝ) B := by
    rintro ⟨q, hq, heq⟩
    have h := (oEd 0 (by norm_num) q hq (d6R.trans heq.symm)).1
    norm_num at h
  have lcS : beta 0 ∉ alpha '' Icc (0 : ℝ) A := by
    rintro ⟨q, hq, heq⟩
    have h := (oEc 1 (by norm_num) q hq (lcQ.trans heq.symm)).1
    norm_num at h
  obtain ⟨s, t, hs, hsA, ht, htB, hst, fO⟩ :=
    lcT aal aam lcR lcS tO
  obtain ⟨U₁, V₁, hU₁, hV₁, h8X, eNu, lb7, d6P, hd₁, hc₁,
      dad, h8Y, c7t⟩ :=
    oEa aal aam hai hbi
      uEl lcP d6R lcQ oEc oEd hs hsA ht htB hst fO
  let fLh : ℝ → d6 := beta
  let gvs : ℝ → d6 := alpha
  let base₂ : ℝ → d6 :=
    fun x => r9 1 ((a + acA - b) * x + b)
  have hab₂ : b < a + acA := by linarith
  have uEm : a + acA - b < acA := by linarith
  have oEe (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      (a + acA - b) * x + b ∈ Icc b (a + acA) :=
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have uEn : Qd base₂ (Icc (0 : ℝ) 1) :=
    ((bqB 1).continuous.comp
      ((continuous_const.mul continuous_id).add continuous_const)).continuousOn
  have lcU : InjOn base₂ (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have h := cHI uEm
      (oEe x hx) (oEe y hy) hxy
    nlinarith
  have fK5 : base₂ 0 = fLh 0 := by
    simpa only [base₂, fLh, mul_zero, zero_add] using hb0.symm
  have oEf : base₂ 1 = gvs 0 := by
    rw [show base₂ 1 = r9 1 (a + acA) by
      simp [base₂], cs4]
    exact ha0.symm
  have uEo : ∀ x ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) B,
      base₂ x = fLh q → x = 0 ∧ q = 0 := by
    intro x hx q hq heq
    have hq0 : q = 0 := by
      by_contra hne
      have hnorm := a6C q
        ⟨lt_of_le_of_ne hq.1 (Ne.symm hne), hq.2⟩
      have a3U : 1 < ‖fLh q‖ ∧ ‖fLh q‖ ≤ 2 := by
        simpa only [fLh] using hnorm
      rw [← heq] at a3U
      exact (lt_irrefl (1 : ℝ))
        (by simpa only [base₂, bg7] using a3U.1)
    refine ⟨lcU hx (by norm_num) ?_, hq0⟩
    rw [heq, hq0, fK5]
  have uEp : ∀ x ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) A,
      base₂ x = gvs q → x = 1 ∧ q = 0 := by
    intro x hx q hq heq
    have hq0 : q = 0 := by
      by_contra hne
      have hnorm := a5w q
        ⟨lt_of_le_of_ne hq.1 (Ne.symm hne), hq.2⟩
      have a3U : 1 < ‖gvs q‖ ∧ ‖gvs q‖ ≤ 2 := by
        simpa only [gvs] using hnorm
      rw [← heq] at a3U
      exact (lt_irrefl (1 : ℝ))
        (by simpa only [base₂, bg7] using a3U.1)
    refine ⟨lcU hx (by norm_num) ?_, hq0⟩
    rw [heq, hq0, oEf]
  have uEq : ∀ x ∈ Icc (0 : ℝ) t, ∀ y ∈ Icc (0 : ℝ) s,
      fLh x = gvs y → x = t ∧ y = s := by
    intro x hx y hy hxy
    have h := fO y hy x hx hxy.symm
    exact ⟨h.2, h.1⟩
  obtain ⟨U₂, V₂, hU₂, hV₂, lce, h89, eNv, lcf, hd₂, hc₂,
      dae, h9a, d3e⟩ :=
    oEa aam aal hbi hai
      uEn lcU fK5 oEf uEo uEp ht htB hs hsA hst.symm uEq
  have uEr : base₁ '' Icc (0 : ℝ) 1 =
      r9 1 '' Icc a b := by
    change (r9 1 ∘ fun x => (b - a) * x + a) '' Icc 0 1 = _
    rw [image_comp, image_affine_Icc' (sub_pos.mpr hab)]
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel]
  have uEs : base₂ '' Icc (0 : ℝ) 1 =
      r9 1 '' Icc b (a + acA) := by
    change (r9 1 ∘
      fun x => (a + acA - b) * x + b) '' Icc 0 1 = _
    rw [image_comp, image_affine_Icc' (sub_pos.mpr hab₂)]
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel]
  rw [uEr] at hc₁ dad h8Y
  rw [uEs] at hc₂ dae h9a
  have agL (J : Set ℝ) :
      r9 1 '' J ⊆ ap4 := by
    rintro p ⟨x, _, rfl⟩
    change 1 ≤ ‖r9 1 x‖ ∧
      ‖r9 1 x‖ ≤ 2
    rw [bg7]
    norm_num
  have uEt (q : ℝ) (hq : q ∈ Icc (0 : ℝ) A) :
      alpha q ∈ ap4 := by
    by_cases hq0 : q = 0
    · subst q
      change 1 ≤ ‖alpha 0‖ ∧ ‖alpha 0‖ ≤ 2
      rw [ha0, bg7]
      norm_num
    · have h := a5w q ⟨lt_of_le_of_ne hq.1 (Ne.symm hq0), hq.2⟩
      exact ⟨h.1.le, h.2⟩
  have uEu (q : ℝ) (hq : q ∈ Icc (0 : ℝ) B) :
      beta q ∈ ap4 := by
    by_cases hq0 : q = 0
    · subst q
      change 1 ≤ ‖beta 0‖ ∧ ‖beta 0‖ ≤ 2
      rw [hb0, bg7]
      norm_num
    · have h := a6C q ⟨lt_of_le_of_ne hq.1 (Ne.symm hq0), hq.2⟩
      exact ⟨h.1.le, h.2⟩
  have oEg : alpha '' Icc (0 : ℝ) s ⊆ ap4 := by
    rintro p ⟨q, hq, rfl⟩
    exact uEt q ⟨hq.1, hq.2.trans hsA⟩
  have oEh : beta '' Icc (0 : ℝ) t ⊆ ap4 := by
    rintro p ⟨q, hq, rfl⟩
    exact uEu q ⟨hq.1, hq.2.trans htB⟩
  have a5v : frontier U₁ ⊆ ap4 := by
    rw [dad]
    exact union_subset (agL _) (union_subset oEg oEh)
  have gvk : frontier U₂ ⊆ ap4 := by
    rw [dae]
    exact union_subset (agL _) (union_subset oEh oEg)
  have hc₁' : U₁ ∪ V₁ = (frontier U₁)ᶜ := by rwa [dad]
  have hc₂' : U₂ ∪ V₂ = (frontier U₂)ᶜ := by rwa [dae]
  have hf₁ : frontier U₁ = frontier V₁ := dad.trans h8Y.symm
  have aLO : frontier U₂ ⊆ frontier U₁ ∪ closedBall (0 : d6) 1 := by
    rw [dae, dad]
    rintro p (⟨x, hx, rfl⟩ | (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩))
    · exact Or.inr (by simp [mem_closedBall, dist_zero_right,
        bg7])
    · exact Or.inl (Or.inr (Or.inr ⟨q, hq, rfl⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨q, hq, rfl⟩))
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  let p : d6 := r9 1 m
  have hp : ‖p‖ = 1 := by
    dsimp [p]
    exact bg7 m
  have hp₁ : p ∈ frontier U₁ := by
    rw [dad]
    exact Or.inl ⟨m, ⟨ham.le, hmb.le⟩, rfl⟩
  have hp₂ : p ∉ frontier U₂ := by
    rw [dae]
    rintro (⟨x, hx, hxp⟩ | (⟨q, hq, hqp⟩ | ⟨q, hq, hqp⟩))
    · have uEv : a + acA - m < acA := by linarith
      have heq := cHI uEv
        (show x ∈ Icc m (a + acA) from ⟨by linarith [hx.1, hmb], hx.2⟩)
        (show m ∈ Icc m (a + acA) from ⟨le_rfl, by linarith⟩)
        (by simpa only [p] using hxp)
      linarith [hx.1, hmb, heq]
    · by_cases hq0 : q = 0
      · subst q
        rw [hb0] at hqp
        have heq := cHI p8
          (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
          (show m ∈ Icc a b from ⟨ham.le, hmb.le⟩) (by simpa only [p] using hqp)
        linarith [heq]
      · have h := a6C q ⟨lt_of_le_of_ne hq.1 (Ne.symm hq0), hq.2.trans htB⟩
        have h' : 1 < ‖beta q‖ ∧ ‖beta q‖ ≤ 2 := by simpa only [beta] using h
        rw [hqp] at h'
        exact (lt_irrefl (1 : ℝ))
          (by simpa only [p, bg7] using h'.1)
    · by_cases hq0 : q = 0
      · subst q
        rw [ha0] at hqp
        have heq := cHI p8
          (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
          (show m ∈ Icc a b from ⟨ham.le, hmb.le⟩) (by simpa only [p] using hqp)
        linarith [heq]
      · have h := a5w q ⟨lt_of_le_of_ne hq.1 (Ne.symm hq0), hq.2.trans hsA⟩
        have h' : 1 < ‖alpha q‖ ∧ ‖alpha q‖ ≤ 2 := by simpa only [alpha] using h
        rw [hqp] at h'
        exact (lt_irrefl (1 : ℝ))
          (by simpa only [p, bg7] using h'.1)
  have oEi : ∀ x ∈ Icc (0 : ℝ) s, ∀ y ∈ Icc (0 : ℝ) t,
      u (a, x) = u (b, y) → x = s ∧ y = t := by
    intro x hx y hy hxy
    exact fO x hx y hy (by simpa only [alpha, beta] using hxy)
  obtain aT9 | uEw := oDz
    hU₁ hV₁ hU₂ hV₂ eNu.isConnected.isPreconnected eNv d6P hd₁ hd₂ hc₁' hc₂'
      hf₁ c7t d3e a5v gvk aLO hp hp₁ hp₂
  · exact ⟨s, t, U₁, V₁, hs, hsA, ht, htB, by simpa only [alpha, beta] using hst,
      oEi,
      hU₁, hV₁, h8X, eNu, lb7, d6P, hd₁, hc₁',
      hf₁.symm, c7t, aT9, Or.inl dad⟩
  · exact ⟨s, t, U₂, V₂, hs, hsA, ht, htB, by simpa only [alpha, beta] using hst,
      oEi,
      hU₂, hV₂, lce, h89, eNv, lcf, hd₂, hc₂',
      h9a.trans dae.symm, d3e, uEw, Or.inr dae⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
theorem uDI
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6) (r : ℝ)
    (F : Bool × Bool → auq d6)
    (hsub : ∀ i, (F i).carrier ⊆ H '' (H.source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (kJ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((F i).boundary 1).map t =
      H (aey 0 i (0, t * r)))
    (fO : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((F i).boundary 2).map t =
      H (aey 0 i (t * r, 0)))
    (ahd : ∀ i t, ((F i).boundary 0).map t =
      (1 - t) • H (aey 0 i (r, 0)) +
        t • H (aey 0 i (0, r)))
    (aM4 : ∀ i, ∃ (C : OpenPartialHomeomorph d6 d6)
      (b : AffineBasis (Fin 3) ℝ d6),
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
      convexHull ℝ (range b) ⊆ C.source ∧
      (F i).carrier = C '' convexHull ℝ (range b) ∧
      ∀ k, ((F i).boundary k).map = C ∘
        adz (b (k.succAbove 0)) (b (k.succAbove 1))) :
    let idx : Fin 3 → Bool × Bool := ![(false, false), (false, true), (true, false)]
    frontier (⋃ i, (F (idx i)).carrier) ⊆
      (fun t : ℝ => H (0, t * r)) '' Icc 0 1 ∪
        (fun t : ℝ => H (t * r, 0)) '' Icc 0 1 ∪
        ⋃ i, ((F (idx i)).boundary 0).map '' Icc (0 : ℝ) 1 := by
  classical
  dsimp only
  let idx : Fin 3 → Bool × Bool := ![(false, false), (false, true), (true, false)]
  let f (i : Fin 3) := F (idx i)
  let S := ⋃ i, (f i).carrier
  let E := (fun t : ℝ => H (0, t * r)) '' Icc 0 1 ∪
    (fun t : ℝ => H (t * r, 0)) '' Icc 0 1 ∪
      ⋃ i, ((f i).boundary 0).map '' Icc (0 : ℝ) 1
  have hclosed : IsClosed S := isClosed_iUnion_of_finite (fun i => (f i).aoL)
  have az2 (i : Fin 3) : (f i).carrier ⊆ S := by
    intro z hz
    exact mem_iUnion.mpr ⟨i, hz⟩
  have uDJ (i j : Fin 3) : (f i).carrier ∪ (f j).carrier ⊆ S :=
    union_subset (az2 i) (az2 j)
  have daj (i j : Bool × Bool) (hij : i.1 = j.1) :
      EqOn ((F i).boundary 2).map ((F j).boundary 2).map (Icc (0 : ℝ) 1) := by
    intro t ht
    rw [fO i t ht, fO j t ht]
    simp only [awP, hij, neg_zero, ite_self]
  have d6X (i j : Bool × Bool) (hij : i.2 = j.2) :
      EqOn ((F i).boundary 1).map ((F j).boundary 1).map (Icc (0 : ℝ) 1) := by
    intro t ht
    rw [kJ i t ht, kJ j t ht]
    simp only [awP, hij, neg_zero, ite_self]
  have aLO (i j : Fin 3) (hij : idx i ≠ idx j) (k : Fin 3)
      (heq : EqOn ((f i).boundary k).map ((f j).boundary k).map (Icc (0 : ℝ) 1))
      {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
      ((f i).boundary k).map t ∈ interior S := by
    obtain ⟨C, b, _, _, hb, hfc, hfb⟩ := aM4 (idx i)
    obtain ⟨D, c, _, _, hc, hgc, hgb⟩ := aM4 (idx j)
    apply interior_mono (uDJ i j)
    exact oDP H (f i) (f j) C D b c
      hb hc hfc hgc hfb hgb hij (hsub (idx i)) (hsub (idx j)) k k heq ht
  have fLa : H 0 ∈ E := by
    apply Or.inl
    refine Or.inl ⟨0, by simp, ?_⟩
    change H (0, 0 * r) = H 0
    rw [zero_mul]
    rfl
  have h9f (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ((f i).boundary 0).map t ∈ E :=
    Or.inr (mem_iUnion.mpr ⟨i, t, ht, rfl⟩)
  have dAF (i : Fin 3) (k : Fin 3) (hk : k = 1 ∨ k = 2)
      (hi : ∀ t ∈ Ioo (0 : ℝ) 1, ((f i).boundary k).map t ∈ interior S)
      {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
      (hf : ((f i).boundary k).map t ∈ frontier S) :
      ((f i).boundary k).map t ∈ E := by
    by_cases hzero : t = 0
    · subst t
      rcases hk with rfl | rfl
      · change ((F (idx i)).boundary 1).map 0 ∈ E
        rw [kJ (idx i) 0 (by simp), zero_mul]
        change H (aey 0 (idx i) 0) ∈ E
        rwa [feY]
      · change ((F (idx i)).boundary 2).map 0 ∈ E
        rw [fO (idx i) 0 (by simp), zero_mul]
        change H (aey 0 (idx i) 0) ∈ E
        rwa [feY]
    by_cases hone : t = 1
    · subst t
      rcases hk with rfl | rfl
      · have heq : ((f i).boundary 1).map 1 = ((f i).boundary 0).map 1 := by
          simp [f, kJ (idx i) 1 (by simp), ahd]
        exact heq ▸ h9f i (by simp)
      · have heq : ((f i).boundary 2).map 1 = ((f i).boundary 0).map 0 := by
          simp [f, fO (idx i) 1 (by simp), ahd]
        exact heq ▸ h9f i (by simp)
    exact False.elim (hf.2 (hi t
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hzero), lt_of_le_of_ne ht.2 hone⟩))
  change frontier S ⊆ E
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hclosed.frontier_subset hz)
  have hfi : z ∈ frontier (f i).carrier :=
    ⟨subset_closure hi, fun h => hz.2 (interior_mono (az2 i) h)⟩
  rw [(f i).bLg] at hfi
  obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.mp hfi
  fin_cases i <;> fin_cases k
  · exact h9f 0 ht
  · exact dAF 0 1 (Or.inl rfl)
      (fun _ ht' => aLO 0 2 (by decide) 1
        (d6X (false, false) (true, false) rfl) ht') ht hz
  · exact dAF 0 2 (Or.inr rfl)
      (fun _ ht' => aLO 0 1 (by decide) 2
        (daj (false, false) (false, true) rfl) ht') ht hz
  · exact h9f 1 ht
  · apply Or.inl
    apply Or.inl
    refine ⟨t, ht, ?_⟩
    simpa [f, idx, awP] using (kJ (false, true) t ht).symm
  · exact dAF 1 2 (Or.inr rfl)
      (fun _ ht' => aLO 1 0 (by decide) 2
        (daj (false, true) (false, false) rfl) ht') ht hz
  · exact h9f 2 ht
  · exact dAF 2 1 (Or.inl rfl)
      (fun _ ht' => aLO 2 0 (by decide) 1
        (d6X (true, false) (false, false) rfl) ht') ht hz
  · apply Or.inl
    apply Or.inr
    refine ⟨t, ht, ?_⟩
    simpa [f, idx, awP] using (fO (true, false) t ht).symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uQB
    (G : RiemannianMetric 2 d6)
    {gamma : ℝ → d6} {s t T : ℝ}
    (hg : Qi ℝ ∞ gamma) (ow : G.og gamma (Icc 0 T))
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (h0 : ‖gamma 0‖ = 1) (lU : ∀ x ∈ Ioc 0 T, 1 < ‖gamma x‖)
    (aqe : gamma s = gamma t) : deriv gamma s ≠ deriv gamma t := by
  have agR : 0 < s := by
    by_contra hn
    have hs0 : s = 0 := le_antisymm (le_of_not_gt hn) hs
    have hnorm := lU t ⟨by linarith, ht⟩
    rw [← aqe, hs0, h0] at hnorm
    exact (lt_irrefl (1 : ℝ)) hnorm
  intro abx
  let eta : ℝ → d6 := fun x => gamma (x + (t - s))
  have he : G.og eta (Icc 0 s) := by
    intro x hx
    apply ow.comp_add (t - s)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hg' : G.og gamma (Icc 0 s) :=
    fun x hx => ow x ⟨hx.1, hx.2.trans (hst.le.trans ht)⟩
  have erJ : eta s = gamma t := by
    dsimp only [eta]
    congr 1
    ring
  have hd : Qp eta (deriv gamma t) s := by
    have h := ((hg.differentiable (by simp) (s + (t - s))).hasDerivAt).scomp s
      ((hasDerivAt_id s).add_const (t - s))
    simpa only [eta, Function.comp_def, id_eq, one_smul,
      show s + (t - s) = t by ring] using! h
  have jU : deriv (fun x => extChartAt (𝓡 2) (gamma s) (gamma x)) s =
      deriv (fun x => extChartAt (𝓡 2) (gamma s) (eta x)) s := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      using abx.trans hd.deriv.symm
  have heq := hg'.b4f he (convex_Icc _ _).isPreconnected
    (t₀ := s) ⟨hs, le_rfl⟩ (gamma s) (by simp)
    (aqe.trans erJ.symm) jU
  have wL : gamma 0 = gamma (t - s) := by
    simpa only [eta, zero_add] using
      (heq 0 (show (0 : ℝ) ∈ Icc 0 s from ⟨le_rfl, hs⟩)).self_of_nhds
  have hnorm := lU (t - s) ⟨sub_pos.mpr hst, by linarith⟩
  rw [← wL, h0] at hnorm
  exact (lt_irrefl (1 : ℝ)) hnorm
theorem ldG
    (G : RiemannianMetric 2 d6)
    {gamma : ℝ → d6} {s t : ℝ}
    (hg : Qi ℝ ∞ gamma) (ow : G.og gamma (Icc s t))
    (hst : s < t) (l7 : ∀ x ∈ Icc s t, deriv gamma x ≠ 0)
    (aqe : gamma s = gamma t) : deriv gamma s ≠ -deriv gamma t := by
  intro abx
  let eta : ℝ → d6 := fun x => gamma (-1 * x + (s + t))
  have he : G.og eta (Icc s t) := by
    intro x hx
    apply ow.bip (-1) (s + t)
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hd (x : ℝ) : Qp eta (-deriv gamma (-1 * x + (s + t))) x := by
    have h := ((hg.differentiable (by simp) (-1 * x + (s + t))).hasDerivAt).scomp x
      (((hasDerivAt_id x).const_mul (-1)).add_const (s + t))
    simpa only [eta, Function.comp_def, id_eq, mul_one, neg_one_smul] using! h
  have erJ : eta s = gamma t := by
    dsimp only [eta]
    congr 1
    ring
  have hds : deriv eta s = -deriv gamma t := by
    simpa only [show -1 * s + (s + t) = t by ring] using (hd s).deriv
  have jU : deriv (fun x => extChartAt (𝓡 2) (gamma s) (gamma x)) s =
      deriv (fun x => extChartAt (𝓡 2) (gamma s) (eta x)) s := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      using abx.trans hds.symm
  have heq := ow.b4f he (convex_Icc _ _).isPreconnected
    (t₀ := s) ⟨le_rfl, hst.le⟩ (gamma s) (by simp)
    (aqe.trans erJ.symm) jU
  let m : ℝ := (s + t) / 2
  have hm : m ∈ Icc s t := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have uQC : -1 * m + (s + t) = m := by dsimp [m]; ring
  have hder : deriv gamma m = -deriv gamma m := by
    have h := (heq m hm).deriv_eq.trans (hd m).deriv
    simpa only [uQC] using h
  apply l7 m hm
  have ckE : (2 : ℝ) • deriv gamma m = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hder
  exact (smul_eq_zero.mp ckE).resolve_left (by norm_num)
theorem uP1
    (G : RiemannianMetric 2 d6)
    {gamma : ℝ → d6} {s t T : ℝ}
    (hg : Qi ℝ ∞ gamma) (ow : G.og gamma (Icc 0 T))
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (h0 : ‖gamma 0‖ = 1) (lU : ∀ x ∈ Ioc 0 T, 1 < ‖gamma x‖)
    (hunit : ∀ x ∈ Icc 0 T, G.inner (gamma x) (deriv gamma x) (deriv gamma x) = 1)
    (aqe : gamma s = gamma t) :
    LinearIndependent ℝ (![deriv gamma s, -deriv gamma t] : Fin 2 → d6) := by
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
  have htI : t ∈ Icc 0 T := ⟨hs.trans hst.le, ht⟩
  have hreg (x : ℝ) (hx : x ∈ Icc 0 T) : deriv gamma x ≠ 0 := by
    intro hz
    have h := hunit x hx
    simp only [hz, map_zero] at h
    norm_num at h
  have aap := uQB G hg ow hs hst ht h0 lU aqe
  have a7r := ldG G hg
    (fun x hx => ow x ⟨hs.trans hx.1, hx.2.trans ht⟩) hst
    (fun x hx => hreg x ⟨hs.trans hx.1, hx.2.trans ht⟩) aqe
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨neg_ne_zero.mpr (hreg t htI), ?_⟩
  intro c hc
  have hw : G.inner (gamma s) (deriv gamma t) (deriv gamma t) = 1 := by
    rw [aqe]
    exact hunit t htI
  have hsq : c ^ 2 = 1 := by
    have h := hunit s hsI
    rw [← hc] at h
    simp only [map_smul, smul_apply, smul_eq_mul, map_neg, neg_apply, hw] at h
    nlinarith only [h]
  have iad : c = 1 ∨ c = -1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [one_pow] using hsq)
  rcases iad with rfl | rfl
  · apply a7r
    simpa only [one_smul] using hc.symm
  · apply aap
    simpa only [neg_one_smul, neg_neg] using hc.symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
theorem oFZ
    (H : Qs (ℝ × ℝ) d6)
    (h0 : (0 : ℝ × ℝ) ∈ H.source)
    (hH : Qq ℝ ∞ H H.source) (hHi : Qq ℝ ∞ H.symm H.target)
    {T : ℝ} (hT : 0 < T) :
    ∃ (r : ℝ) (F : Bool × Bool → Qs (ℝ × ℝ) d6)
      (W : Set d6),
      0 < r ∧ r ≤ T ∧ IsOpen W ∧ H 0 ∈ W ∧ W ⊆ H.target ∧
      ∀ i,
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source ∧
        (F i).target ⊆ H.target ∧
        Qq ℝ ∞ (F i) (F i).source ∧
        Qq ℝ ∞ (F i).symm (F i).target ∧
        (∀ s ∈ Icc (0 : ℝ) r, F i (s, 0) = H (aey 0 i (s, 0))) ∧
        (∀ s ∈ Icc (0 : ℝ) r, F i (0, s) = H (aey 0 i (0, s))) ∧
        (∀ t : ℝ, F i ((1 - t) * r, t * r) =
          (1 - t) • F i (r, 0) + t • F i (0, r)) ∧
        F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
          H '' (H.source ∩ (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) ∧
        (F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}) ∩
          H '' (H.source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
            H '' ((aey 0 i) ''
              ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r))) ∧
        W ∩ H '' (H.source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) ⊆
            F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} := by
  classical
  let J (i : Bool × Bool) := (aey 0 i).toOpenPartialHomeomorph.trans H
  have hJ0 (i : Bool × Bool) : (0 : ℝ × ℝ) ∈ (J i).source := by
    refine ⟨mem_univ _, ?_⟩
    change aey 0 i 0 ∈ H.source
    simpa only [feY] using h0
  have hJ (i : Bool × Bool) : Qq ℝ ∞ (J i) (J i).source :=
    hH.comp (oF0 0 i).contDiffOn (fun _ hz => hz.2)
  have hJi (i : Bool × Bool) : Qq ℝ ∞ (J i).symm (J i).target :=
    (oF1 0 i).comp_contDiffOn
      (hHi.mono (fun _ hz => hz.1))
  choose rho jD adJ using fun i => uGA
    (J i) (hJ0 i) (hJ i) (hJi i)
  let mu := Finset.univ.inf' Finset.univ_nonempty rho
  have hmu : 0 < mu := by simpa [mu] using jD
  have uJg (i : Bool × Bool) : mu ≤ rho i := Finset.inf'_le rho (Finset.mem_univ i)
  let r := min (mu / 2) (T / 2)
  have hr : 0 < r := lt_min (half_pos hmu) (half_pos hT)
  have hrT : r ≤ T := (min_le_right _ _).trans (half_le_self hT.le)
  have a2A (i : Bool × Bool) : r < rho i :=
    ((min_le_left _ _).trans_lt (half_lt_self hmu)).trans_le (uJg i)
  choose F V hsource htarget hF hFi fO kJ ahd hsub mJ hV hpV hVt hcover using
    fun i => adJ i r hr (a2A i)
  let W := ⋂ i, V i
  have hW : IsOpen W := isOpen_iInter_of_finite hV
  have hWV (i : Bool × Bool) : W ⊆ V i := iInter_subset _ i
  have hpW : H 0 ∈ W := by
    apply mem_iInter.mpr
    intro i
    simpa only [J, OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply,
      feY] using hpV i
  have hWt : W ⊆ H.target := fun _ hz => (hVt (false, false) (hWV _ hz)).1
  have aus (i : Bool × Bool) :
      J i '' ((J i).source ∩ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) =
        H '' (H.source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) := by
    ext z
    constructor
    · rintro ⟨q, ⟨hq, hqpos⟩, rfl⟩
      exact ⟨aey 0 i q, ⟨hq.2, q, hqpos, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨hq, p, hp, rfl⟩, rfl⟩
      exact ⟨p, ⟨⟨mem_univ _, hq⟩, hp⟩, rfl⟩
  have aQm (i : Bool × Bool) :
      J i '' ((J i).source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
        H '' (H.source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) := by
    have hzero (q : ℝ × ℝ) :
        (aey 0 i q).1 = 0 ∨ (aey 0 i q).2 = 0 ↔
          q.1 = 0 ∨ q.2 = 0 := by
      rcases i with ⟨i, j⟩
      cases i <;> cases j <;> simp [awP]
    ext z
    constructor
    · rintro ⟨q, ⟨hq, ajO⟩, rfl⟩
      exact ⟨aey 0 i q, ⟨hq.2, (hzero q).mpr ajO⟩, rfl⟩
    · rintro ⟨q, ⟨hq, ajO⟩, rfl⟩
      refine ⟨(aey 0 i).symm q, ⟨⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
      · change aey 0 i ((aey 0 i).symm q) ∈ H.source
        simpa only [Homeomorph.apply_symm_apply] using hq
      · apply (hzero _).mp
        simpa only [Homeomorph.apply_symm_apply, mem_ofPred_eq] using ajO
      · exact congrArg H ((aey 0 i).apply_symm_apply q)
  refine ⟨r, F, W, hr, hrT, hW, hpW, hWt, ?_⟩
  intro i
  refine ⟨hsource i, fun _ hz => (htarget i hz).1, hF i, hFi i,
    fO i, kJ i, ahd i, ?_, ?_, ?_⟩
  · simpa only [aus] using hsub i
  · rw [← aQm i, mJ i, image_image]
    rfl
  · intro z hz
    exact hcover i ⟨hWV i hz.1, (aus i).symm ▸ hz.2⟩
end PoincareMT
end
end
section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap
universe u
namespace PoincareMT.avb
open aqW
def cZL {N : ℕ} (p : ℂ) (z : aW)
    (d : Fin 2 → Qa ℝ (Fin N)) (i : Fin 2) : Qa ℝ (Fin N) :=
  ∑ k : Fin 2, ((fderiv ℝ (aoX p) z
    (EuclideanSpace.basisFun (Fin 2) ℝ k)) i / Real.exp (-z 1) ^ 2) • d k
private theorem oqp {p : ℂ} (hp : ‖p‖ = 1) (z : aW) :
    (aoX p z 0) ^ 2 + (aoX p z 1) ^ 2 =
      Real.exp (-z 1) ^ 2 := by
  have hh : ‖aoX p z‖ ^ 2 =
      (aoX p z 0) ^ 2 + (aoX p z 1) ^ 2 := by
    simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
      EuclideanSpace.norm_sq_eq (aoX p z)
  rw [d6d hp] at hh
  exact hh.symm
theorem k5b {N : ℕ} {p : ℂ} (hp : ‖p‖ = 1)
    (z : aW) (d : Fin 2 → Qa ℝ (Fin N)) (i : Fin 2) :
    cZL p z (fun k => ∑ l : Fin 2,
      (fderiv ℝ (aoX p) z
        (EuclideanSpace.basisFun (Fin 2) ℝ k)) l • d l) i = d i := by
  have hJ : Real.exp (-z 1) ^ 2 ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero _)
  obtain ⟨h0, h1⟩ := dz2 p z
  have hn := oqp hp z
  ext j
  fin_cases i <;>
    simp only [cZL, Fin.sum_univ_two, h0, h1, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
    norm_num [EuclideanSpace.basisFun_apply] <;>
    field_simp <;> rw [← hn] <;> ring
theorem oqq {N : ℕ} {p : ℂ} (hp : ‖p‖ = 1)
    (z : aW)
    (H : Qa ℝ (Fin N) →L[ℝ] Qa ℝ (Fin N) →L[ℝ] ℝ)
    (d : Fin 2 → Qa ℝ (Fin N)) :
    Real.exp (-z 1) ^ 2 * ((1 / 2 : ℝ) * ∑ i : Fin 2,
      H (cZL p z d i) (cZL p z d i)) =
        (1 / 2 : ℝ) * ∑ i : Fin 2, H (d i) (d i) := by
  have hJ : Real.exp (-z 1) ^ 2 ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero _)
  obtain ⟨h0, h1⟩ := dz2 p z
  have hn := oqp hp z
  simp only [cZL, Fin.sum_univ_two, h0, h1, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  norm_num [EuclideanSpace.basisFun_apply]
  field_simp
  rw [← hn]
  ring
theorem oqr {M : Type u} [Qb M]
    [Qc lQ M] [Qg (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) {e : M → Qa ℝ (Fin N)}
    {γ : q9 → M} (F : awE e γ) {p : ℂ} (hp : ‖p‖ = 1)
    (z : aW) :
    axJ g e (fun z => F.value (aoX p z))
      (aW7 F p) z =
        Real.exp (-z 1) ^ 2 * axJ g e F.value
          (fun i w => F.derivative i w) (aoX p z) := by
  let d (i : Fin 2) := F.derivative i (aoX p z)
  let D (k : Fin 2) := ∑ l : Fin 2,
    (fderiv ℝ (aoX p) z
      (EuclideanSpace.basisFun (Fin 2) ℝ k)) l • d l
  have hD (k : Fin 2) : aW7 F p k z = D k := by
    ext j
    simp only [aW7, D, d, Fin.sum_univ_two,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h := oqq hp z
    (aTv g e (F.value (aoX p z))) D
  simp only [D, k5b hp] at h
  simpa only [axJ, hD, d] using h.symm
open Classical in
theorem t4y {M : Type u} [Qb M]
    [Qc lQ M] [Qg (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) {e : M → Qa ℝ (Fin N)}
    (he : Qj (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e x))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    {γ : q9 → M} (F G : awE e γ) (hmin : F.cQj g)
    {Z : Set aW} (hZ : Qr Z) (hZD : Z ⊆ n7)
    (hout : ∀ z ∉ Z, G.value z = F.value z)
    (aKL : ∀ i, ∀ᵐ z ∂volume.restrict (n7 \ Z),
      G.derivative i z = F.derivative i z) :
    (∫ z in Z, axJ g e F.value (fun i w => F.derivative i w) z) ≤
      ∫ z in Z, axJ g e G.value (fun i w => G.derivative i w) z := by
  classical
  let EF := axJ g e F.value (fun i w => F.derivative i w)
  let EG := axJ g e G.value (fun i w => G.derivative i w)
  have hF : IntegrableOn EF n7 := F.boa g he hinj hemb compact
  have hG : IntegrableOn EG n7 := G.boa g he hinj hemb compact
  have abY : (∫ z in n7 \ Z, EG z) = ∫ z in n7 \ Z, EF z := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr aKL,
      ae_restrict_mem (measurableSet_closedBall.diff hZ)] with z hz hm
    simp only [EG, EF, axJ, hout z hm.2, hz]
  have mK := hmin G
  change (∫ z in n7, EF z) ≤ ∫ z in n7, EG z at mK
  have hFs := setIntegral_sdiff hZ hF hZD
  have hGs := setIntegral_sdiff hZ hG hZD
  change (∫ z in Z, EF z) ≤ ∫ z in Z, EG z
  linarith only [mK, abY, hFs, hGs]
theorem oqs {M : Type u} [Qb M]
    [Qc lQ M] [Qg (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) {e : M → Qa ℝ (Fin N)}
    (he : Qj (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e x))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    {γ : q9 → M} (F G : awE e γ) (hmin : F.cQj g)
    {p : ℂ} (hp : ‖p‖ = 1) {S : Set aW} (hS : Qf S)
    (hleft : ∀ z ∈ S, bfr p (aoX p z) = z)
    (hcap : aoX p '' S ⊆ n7)
    (q : aW → M) (d : Fin 2 → aW → Qa ℝ (Fin N))
    (ae5 : ∀ z ∈ aoX p '' S,
      G.value z = q (bfr p z))
    (lU : ∀ i, ∀ᵐ w ∂volume.restrict (aoX p '' S),
      G.derivative i w = cZL p (bfr p w)
        (fun k => d k (bfr p w)) i)
    (hout : ∀ z ∉ aoX p '' S, G.value z = F.value z)
    (aKL : ∀ i, ∀ᵐ z ∂volume.restrict (n7 \ (aoX p '' S)),
      G.derivative i z = F.derivative i z) :
    (∫ z in S, axJ g e (fun z => F.value (aoX p z))
      (aW7 F p) z) ≤ ∫ z in S, axJ g e q d z := by
  let P := aoX p
  let Q := bfr p
  let Z := P '' S
  let EF := axJ g e F.value (fun i w => F.derivative i w)
  let EG := axJ g e G.value (fun i w => G.derivative i w)
  let EQ := fun w => axJ g e (fun w => q (Q w))
    (fun i w => cZL p (Q w) (fun k => d k (Q w)) i) w
  have hP := bWn p
  have hZ : Qf Z := hS.image hP.continuous
  have eMr : InjOn P S := fun x hx y hy hxy => by
    have hh := congrArg Q hxy
    dsimp only [Q, P] at hh
    rwa [hleft x hx, hleft y hy] at hh
  have apo (f : aW → ℝ) :
      (∫ z in S, Real.exp (-z 1) ^ 2 * f (P z)) = ∫ w in Z, f w := by
    have h := integral_image_eq_integral_abs_det_fderiv_smul volume hS.measurableSet
      (fun z _ => (hP.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt) eMr f
    simpa only [h5V hp, abs_sq, smul_eq_mul, P, Z]
      using h.symm
  have hGQ : (∫ w in Z, EG w) = ∫ w in Z, EQ w := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr lU, ae_restrict_mem hZ.measurableSet] with w hw hm
    simp only [EG, EQ, axJ, ae5 w hm, hw, Q]
  have hGE : (∫ w in Z, EG w) = ∫ z in S, axJ g e q d z := by
    rw [hGQ, ← apo EQ]
    apply setIntegral_congr_fun hS.measurableSet
    intro z hz
    dsimp only [EQ, P, Q, axJ]
    rw [hleft z hz]
    exact oqq hp z (aTv g e (q z)) (fun i => d i z)
  have hFE : (∫ w in Z, EF w) =
      ∫ z in S, axJ g e (fun z => F.value (P z))
        (aW7 F p) z := by
    rw [← apo EF]
    apply setIntegral_congr_fun hS.measurableSet
    intro z _
    exact (oqr g F hp z).symm
  have h := t4y g he hinj hemb compact F G hmin
    hZ.measurableSet hcap hout aKL
  rwa [hGE, hFE] at h
private theorem t4z {M : Type*} {N : ℕ}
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
set_option maxHeartbeats 1200000 in
theorem t3y
    {M : Type u} [TopologicalSpace M] [ChartedSpace lQ M]
    [IsManifold (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) {e : M → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e x))
    (hemb : Topology.IsEmbedding e) (compact : IsCompact (univ : Set M))
    {γ : q9 → M} (hγ : Continuous γ)
    (F : awE e γ) (hmin : F.cQj g) :
    ∃ R : ℝ, 0 < R ∧ R < Real.pi ∧ ∀ {p : ℂ} (hp : ‖p‖ = 1),
      ∀ r : ℝ, 0 < r → r ≤ R →
      let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
      let P := aoX p
      ∀ (A : lQ → M) (v d : ℝ → lQ) (ρ C : ℝ),
        0 < ρ → 0 ≤ C →
        AbsolutelyContinuousOnInterval v 0 Real.pi →
        ContDiffOn ℝ 1 (e ∘ A) (ball 0 (2 * ρ)) →
        MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 ρ) →
        MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)) →
        (∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
          v t - v s = ∫ θ in s..t, d θ) →
        (∀ y ∈ closedBall (0 : lQ) ρ, ‖fderiv ℝ (e ∘ A) y‖ ≤ C) →
        MemLp (fun z => e (F.value (P z))) 2 (volume.restrict S) →
        (∀ i, MemLp (aW7 F p i) 2 (volume.restrict S)) →
        ∀ B : C(q9, q9), czF B →
        (∀ z ∉ aNK hp '' Icc (-r) r, B z = F.parameter z) →
        (∀ s ∈ Icc (-r) r,
          A (bmy r (v 0) (v Real.pi) s) = γ (B (aNK hp s))) →
        (∀ (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N),
          (∫ z in S, aW7 F p i z j * test z +
            e (F.value (P z)) j * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
            r * (∫ θ in (0 : ℝ)..Real.pi,
              e (A (v θ)) j * test (r • Proofs.lT.lO θ) * Proofs.lT.lO θ i) -
            (EuclideanSpace.basisFun (Fin 2) ℝ 1) i *
              ∫ s in (-r)..r, e (γ (F.parameter (aNK hp s))) j *
                test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0)) →
        let m := (1 / 2 : ℝ) • (v 0 + v Real.pi)
        (∫ z in S, axJ g e (fun z => F.value (P z))
          (aW7 F p) z) ≤
            ∫ z in S, axJ g e (aYN A r m v 0)
              (aTu (e ∘ A) r m v d 0) z := by
  classical
  obtain ⟨R0, hR0, hRπ, hcone⟩ := t4r he.continuous hγ
  obtain ⟨R1, hR1, hpush⟩ := k4U
  refine ⟨min R0 R1, lt_min hR0 hR1, (min_le_left _ _).trans_lt hRπ, ?_⟩
  intro p hp r hr hrR
  dsimp only
  intro A v d ρ C hρ hC hv hg hvb hd hinc hD dPA dPB B hB hmatch hdiam h5Q
  obtain ⟨hcap, hleft, _⟩ := hpush hp r hr (hrR.trans (min_le_right _ _))
  obtain ⟨G, _, ae5, hout, aKL⟩ :=
    hcone F hp r hr (hrR.trans (min_le_left _ _)) A v d ρ C hρ hC hv hg hvb hd hinc hD
      dPA dPB B hB hmatch hdiam h5Q
  let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
  let P := aoX p
  let Q := bfr p
  let Z := P '' S
  let m := (1 / 2 : ℝ) • (v 0 + v Real.pi)
  let q := aYN A r m v 0
  let field := aTu (e ∘ A) r m v d 0
  have hS : IsCompact S := (isCompact_closedBall (0 : aW) r).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have hZ : IsCompact Z := hS.image (bWn p).continuous
  have hright (w : aW) (hw : w ∈ Z) : P (Q w) = w := by
    obtain ⟨z, hz, rfl⟩ := hw
    dsimp only [P, Q]
    rw [hleft z hz]
  refine oqs g he hinj hemb compact F G hmin hp hS hleft hcap
    q field ae5 ?_ hout ?_
  · intro i
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hcap (aKL i),
      ae_restrict_mem hZ.measurableSet] with w hw hwZ
    rw [piecewise_eq_of_mem Z _ _ hwZ] at hw
    rw [hw]
    have hdiff : WithLp.toLp 2 (fun j : Fin N => ∑ k : Fin 2,
        ((fderiv ℝ P (Q w) (EuclideanSpace.basisFun (Fin 2) ℝ k)) i /
          Real.exp (-(Q w) 1) ^ 2) *
            (field k (Q w) j - aW7 F p k (Q w) j)) =
      cZL p (Q w) (fun k => field k (Q w)) i -
        cZL p (Q w) (fun k => aW7 F p k (Q w)) i := by
      ext j
      simp only [cZL, Fin.sum_univ_two, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, P]
      ring
    change F.derivative i w + _ = cZL p (Q w) (fun k => field k (Q w)) i
    rw [hdiff, t4z F hp, show aoX p (Q w) = w from
      hright w hwZ]
    abel
  · intro i
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset (aKL i),
      ae_restrict_mem (measurableSet_closedBall.diff hZ.measurableSet)] with w hw hm
    exact hw.trans (piecewise_eq_of_notMem _ _ _ hm.2)
end PoincareMT.avb
end
end
section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap LineDeriv InnerProductSpace
namespace PoincareMT.aLT
set_option maxHeartbeats 3000000 in
theorem tW0 {N : ℕ}
    {g : RiemannianMetric N (Qa ℝ (Fin N))} (D : aO g)
    (x : aW) {R : ℝ} (hR : 0 < R)
    (X : atO (fun y : Qa ℝ (Fin N) => y) (ball x (8 * R)))
    (hXc : Qd X.value (ball x (8 * R)))
    (a : Qa ℝ (Fin N)) {ε : ℝ} (hε : 0 < ε)
    (csw : MapsTo X.value (ball x (8 * R)) (ball a (ε / 2)))
    (hEq : ∀ (k : Fin N) (φ : 𝓢(aW, ℝ)), Qy φ →
      tsupport φ ⊆ ball x R →
      (∫ z in closedBall x (2 * R), ∑ i : Fin 2,
        fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * (X.derivative i z) k) =
        ∫ z in closedBall x (2 * R), φ z * ∑ i : Fin 2,
          (ak2.ajw D (X.value z)
            (X.derivative i z) (X.derivative i z)) k)
    {s β Λ : ℝ} (hs : 0 < s) (hsR : s ≤ R) (hβ : 0 < β) (hΛ : 0 ≤ Λ)
    (avF : ∀ y ∈ closedBall x (s / 2), ∀ r : ℝ, 0 < r → r ≤ s / 2 →
      (∫ z in closedBall y r, ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) ≤
        Λ * r ^ (2 * β)) : ContDiffAt ℝ 1 X.value x := by
  classical
  let K := closedBall x (2 * R)
  let U := ball x (s / 16)
  have hK : Qf K := isCompact_closedBall _ _
  have hKsub : K ⊆ ball x (8 * R) := closedBall_subset_ball (by linarith)
  have hUsub : U ⊆ K := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith)))
  have tW1 : closedBall x s ⊆ ball x (8 * R) := closedBall_subset_ball (by linarith)
  obtain ⟨v, H, hH, hvc, eMa, aru⟩ :=
    X.k3x isOpen_ball x hs tW1 hβ hΛ avF
  have hb8 : ball x (s / 8) ⊆ ball x (8 * R) := ball_subset_ball (by linarith)
  have heqv : EqOn X.value v (ball x (s / 8)) :=
    Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall eMa.symm)
      isOpen_ball (hXc.mono hb8) (hvc.mono ball_subset_closedBall)
  have hU8 : U ⊆ ball x (s / 8) := ball_subset_ball (by linarith)
  have d3z (y : aW) (hy : y ∈ U) (z : aW) (hz : z ∈ U) (j : Fin N) :
      |X.value z j - X.value y j| ≤ H * ‖z - y‖ ^ β := by
    have jU : |X.value z j - X.value y j| ≤ ‖X.value z - X.value y‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (X.value z - X.value y) j
    apply jU.trans
    rw [heqv (hU8 hz), heqv (hU8 hy)]
    simpa only [dist_eq_norm] using
      aru y (ball_subset_closedBall (hU8 hy)) z (ball_subset_closedBall (hU8 hz))
  obtain ⟨θ, hθc, hθs, hθ⟩ := aqW.eqh isOpen_ball x
    (show 0 ≤ 2 * R by positivity) hKsub
  choose u d hu hd hw using fun j : Fin N => X.fJi j θ hθc hθs
  have huK (j : Fin N) : (u j : aW → ℝ) =ᵐ[volume.restrict K]
      fun z => X.value z j := by
    filter_upwards [ae_restrict_of_ae (hu j), ae_restrict_mem hK.measurableSet] with z hz hzK
    rw [hz, (hθ z hzK).2.1, one_mul]
  have hdK (j : Fin N) (i : Fin 2) : (d j i : aW → ℝ) =ᵐ[volume.restrict K]
      fun z => X.derivative i z j := by
    filter_upwards [ae_restrict_of_ae (hd j i), ae_restrict_mem hK.measurableSet] with z hz hzK
    rw [hz, (hθ z hzK).2.1, (hθ z hzK).2.2]
    simp only [one_mul, zero_apply, zero_mul, add_zero]
  have h5m : (fun z => ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2)
      =ᵐ[volume.restrict K] fun z => ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2 := by
    filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (hdK j))] with z hz
    simp only [hz]
    rw [Finset.sum_comm]
    simp only [EuclideanSpace.real_norm_sq_eq]
  obtain ⟨Bθ, hBθ⟩ := hθc.exists_bound_of_continuous θ.continuous
  let B := max Bθ 0 * (‖a‖ + ε)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hub (j : Fin N) : ∀ᵐ z ∂volume, ‖u j z‖ ≤ B := by
    filter_upwards [hu j] with z hz
    rw [hz]
    by_cases hzt : z ∈ tsupport θ
    · have hn : ‖X.value z‖ ≤ ‖a‖ + ε :=
        (norm_le_of_mem_closedBall (ball_subset_closedBall (csw (hθs hzt)))).trans
          (by linarith)
      rw [norm_mul]
      exact mul_le_mul ((hBθ z).trans (le_max_left _ _))
        ((PiLp.norm_apply_le (X.value z) j).trans hn) (norm_nonneg _) (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hzt, zero_mul, norm_zero]
      exact hB
  let Q := fun (j : Fin N) z => ∑ i : Fin 2,
    (ak2.ajw D (X.value z) (X.derivative i z) (X.derivative i z)) j
  let f := fun j => K.indicator (fun z => -Q j z)
  have hXm := X.bmw K hK hKsub
  have hAm (i : Fin 2) := X.a0B i K hK hKsub
  have hcap : ∀ᵐ z ∂volume.restrict K, X.value z ∈ closedBall a (ε / 2) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact ball_subset_closedBall (csw (hKsub hz))
  have hQI (j : Fin N) : IntegrableOn (Q j) K := by
    apply integrable_finsetSum
    intro i _
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp
      (onS D X.value (X.derivative i) hXm.1 (hAm i)
        (isCompact_closedBall _ _) hcap)
  have hfI (j : Fin N) : Integrable (f j) :=
    (integrable_indicator_iff hK.measurableSet).mpr (hQI j).neg
  have hfs (j : Fin N) : Function.support (f j) ⊆ closedBall (0 : aW) (‖x‖ + 2 * R) := by
    apply Set.support_indicator_subset.trans
    exact closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have aaj : ∀ j i (φ : 𝓢(aW, ℝ)),
      ⟪d j i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u j z * fderiv ℝ φ z (EuclideanSpace.single i 1)) := by
    simpa only [EuclideanSpace.basisFun_apply] using hw
  have h5n (j : Fin N) (φ : 𝓢(aW, ℝ)) (hc : Qy φ)
      (hφ : tsupport φ ⊆ U) :
      (∑ i : Fin 2, ⟪d j i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f j z * φ z) := by
    have hφK := hφ.trans hUsub
    have hterm (i : Fin 2) :
        ⟪d j i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ =
          ∫ z in K, fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * X.derivative i z j := by
      rw [bFo.bLz]
      simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun z hz => by
        rw [fderiv_of_notMem_tsupport ℝ (fun ht => hz (hφK ht)), zero_apply, mul_zero])]
      apply integral_congr_ae
      filter_upwards [hdK j i] with z hz
      rw [hz, EuclideanSpace.basisFun_apply, mul_comm]
    have bFe (i : Fin 2) : IntegrableOn
        (fun z => fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * X.derivative i z j) K :=
      (((∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} φ).memLp 2 volume).restrict K).integrable_mul
        ((hAm i).eval_piLp j)
    have c9G : (fun z => f j z * φ z) = K.indicator (fun z => -(φ z * Q j z)) := by
      funext z
      by_cases hz : z ∈ K
      · simp only [f, indicator_of_mem hz]
        ring
      · simp only [f, indicator_of_notMem hz, zero_mul]
    simp_rw [hterm]
    rw [← integral_finsetSum _ (fun i _ => bFe i), c9G,
      integral_indicator hK.measurableSet, integral_neg, neg_neg]
    exact hEq j φ hc (hφ.trans (ball_subset_ball (by linarith)))
  obtain ⟨C, hC, hcoef⟩ := k3A D (isCompact_closedBall a (ε / 2))
  have hgrowth (j : Fin N) : ∀ᵐ z ∂volume, z ∈ U →
      |f j z| ≤ C * (∑ k : Fin N, ∑ i : Fin 2, (d k i z) ^ 2) := by
    filter_upwards [(ae_restrict_iff' hK.measurableSet).mp h5m] with z hz hzU
    have hzK := hUsub hzU
    rw [hz hzK, show f j z = -Q j z from indicator_of_mem hzK _, abs_neg]
    change |∑ i : Fin 2,
      (ak2.ajw D (X.value z) (X.derivative i z) (X.derivative i z)) j| ≤ _
    calc
      _ ≤ ∑ i : Fin 2,
          |(ak2.ajw D (X.value z)
            (X.derivative i z) (X.derivative i z)) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 2, C * ‖X.derivative i z‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hn : |(ak2.ajw D (X.value z)
            (X.derivative i z) (X.derivative i z)) j| ≤
              ‖ak2.ajw D (X.value z)
                (X.derivative i z) (X.derivative i z)‖ := by
          simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le
            (ak2.ajw D (X.value z)
              (X.derivative i z) (X.derivative i z)) j)
        exact hn.trans (hcoef _ (ball_subset_closedBall (csw (hKsub hzK))) _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hv (j : Fin N) : Qd (fun z => X.value z j) U :=
    (by fun_prop : Continuous (fun y : EuclideanSpace ℝ (Fin N) => y j)).comp_continuousOn
      (hXc.mono (hUsub.trans hKsub))
  have huv (j : Fin N) : (u j : aW → ℝ) =ᵐ[volume.restrict U]
      fun z => X.value z j := ae_restrict_of_ae_restrict_of_subset hUsub (huK j)
  have k3B (y : aW) (hy : y ∈ ball x (s / 16)) (r : ℝ)
      (hr : 0 < r) (azm : r ≤ s / 16) :
      (∫ z in closedBall y r, ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) ≤
        Λ * r ^ (2 * β) := by
    have hsub : closedBall y r ⊆ K := closedBall_subset_closedBall' (by
      have hy' : dist y x < s / 16 := hy
      linarith)
    rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub h5m)]
    exact avF y (ball_subset_closedBall
      (ball_subset_ball (by linarith : s / 16 ≤ s / 2) hy)) r hr (by linarith)
  have hC1 := avb.onT u d f
    (fun j z => X.value z j) hfI isOpen_ball hfs aaj h5n hC hH.le hβ hΛ
    (show 0 < s / 16 by positivity) hgrowth hub hv huv d3z
    (mem_ball_self (show 0 < s / 16 by positivity)) k3B
  exact contDiffAt_euclidean.mpr hC1
end PoincareMT.aLT
end
section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold
universe u
namespace PoincareMT.aLT
set_option maxHeartbeats 1800000 in
theorem tXh {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    {N : ℕ} (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (he : Qj (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    {U V : Set aW} (hU : IsOpen U) (hV : IsOpen V)
    (F : atO e U) (hmin : czI g F)
    (X : atO (fun y : Qa ℝ (Fin 3) => y) V)
    (q : aW → M) (aVd : Qd q U)
    (hq : q =ᵐ[volume.restrict U] F.value) {x : aW} (hxU : x ∈ U) (hxV : x ∈ V)
    (hX : ∀ z ∈ V, X.value z = extChartAt (𝓡 3) (q x) (q z)) :
    ∃ r β Λ : ℝ, 0 < r ∧ 0 < β ∧ β < 1 ∧ 0 < Λ ∧ closedBall x r ⊆ V ∧
      ∀ y ∈ closedBall x (r / 2), ∀ s : ℝ, 0 < s → s ≤ r / 2 →
        (∫ z in closedBall y s, ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) ≤
          Λ * s ^ (2 * β) := by
  obtain ⟨r, hr, h4, H, C, _hH, hC, _hLip, _hvalue, aaL⟩ :=
    tXi e he hinj hU hV F X q aVd hq hxU hxV hX
  have h1U : closedBall x r ⊆ U :=
    ((closedBall_subset_closedBall (by linarith)).trans h4).trans inter_subset_left
  have h1V : closedBall x r ⊆ V :=
    ((closedBall_subset_closedBall (by linarith)).trans h4).trans inter_subset_right
  obtain ⟨β, Λ, hβ, hβ1, hΛ, avF⟩ :=
    F.on2 g he hinj hemb compact hU hmin x hr h1U
  refine ⟨r, β, 1 + (C : ℝ) ^ 2 * Λ, hr, hβ, hβ1, by positivity, h1V, ?_⟩
  intro y hy s hs hsr
  have hsub : closedBall y s ⊆ closedBall x r := closedBall_subset_closedBall' (by
    have hy' : dist y x ≤ r / 2 := hy
    linarith)
  have gs6 : closedBall y s ⊆ ball x (2 * r) :=
    hsub.trans (closedBall_subset_ball (by linarith))
  have hXi : IntegrableOn (fun z => ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2)
      (closedBall y s) := by
    apply integrable_finsetSum
    intro i _
    exact (X.a0B i (closedBall y s) (isCompact_closedBall _ _)
      (hsub.trans h1V)).norm.integrable_sq
  have hFi : IntegrableOn (fun z => ∑ i : Fin 2, ‖F.derivative i z‖ ^ 2)
      (closedBall y s) := by
    apply integrable_finsetSum
    intro i _
    exact (F.a0B i (closedBall y s) (isCompact_closedBall _ _)
      (hsub.trans h1U)).norm.integrable_sq
  have hpoint : ∀ᵐ z ∂volume.restrict (closedBall y s),
      (∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) ≤
        (C : ℝ) ^ 2 * ∑ i : Fin 2, ‖F.derivative i z‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset gs6 (ae_all_iff.mpr aaL)]
      with z hz
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hz i]
    have hn : ‖fderiv ℝ H (e (q z)) (F.derivative i z)‖ ≤ (C : ℝ) * ‖F.derivative i z‖ :=
      ((fderiv ℝ H (e (q z))).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
  have hbound := integral_mono_ae hXi (hFi.const_mul ((C : ℝ) ^ 2)) hpoint
  rw [integral_const_mul] at hbound
  calc
    _ ≤ (C : ℝ) ^ 2 * ∫ z in closedBall y s, ∑ i : Fin 2, ‖F.derivative i z‖ ^ 2 := hbound
    _ ≤ (C : ℝ) ^ 2 * (Λ * s ^ (2 * β)) :=
      mul_le_mul_of_nonneg_left (avF y hy s hs hsr) (sq_nonneg _)
    _ ≤ (1 + (C : ℝ) ^ 2 * Λ) * s ^ (2 * β) := by
      nlinarith [Real.rpow_nonneg hs.le (2 * β)]
end PoincareMT.aLT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory TopologicalSpace
open scoped Topology ContDiff Manifold
namespace PoincareMT.atO
theorem tXt
    {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M] {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {U : Set aW}
    (F : atO e U) (g : RiemannianMetric 3 M)
    (he : Qj (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    (hU : IsOpen U) (hmin : czI g F) :
    ∃ v : aW → Qa ℝ (Fin N), Qd v U ∧
      (v =ᵐ[volume.restrict U] fun z => e (F.value z)) ∧
      ∀ p ∈ U, ∃ r β H : ℝ, 0 < r ∧ 0 < β ∧ β < 1 ∧ 0 < H ∧
        ball p r ⊆ U ∧ ∀ x ∈ ball p r, ∀ y ∈ ball p r,
          ‖v y - v x‖ ≤ H * dist y x ^ β := by
  classical
  have hlocal (p : U) : ∃ (r β H : ℝ) (v : aW → Qa ℝ (Fin N)),
      0 < r ∧ 0 < β ∧ β < 1 ∧ 0 < H ∧ ball p.1 r ⊆ U ∧
      Qd v (ball p.1 r) ∧
      (v =ᵐ[volume.restrict (ball p.1 r)] fun z => e (F.value z)) ∧
      ∀ x ∈ ball p.1 r, ∀ y ∈ ball p.1 r,
        ‖v y - v x‖ ≤ H * dist y x ^ β := by
    obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds p.2)
    obtain ⟨v, β, H, hβ, hβ1, hH, hv, hAE, aru⟩ :=
      F.tXu g he hinj hemb compact hU hmin p.1 hR hRU
    refine ⟨R / 8, β, H, v, by positivity, hβ, hβ1, hH, ?_,
      hv.mono ball_subset_closedBall,
      ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hAE, ?_⟩
    · exact ball_subset_closedBall.trans
        ((closedBall_subset_closedBall (by linarith)).trans hRU)
    · intro x hx y hy
      exact aru x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
  choose r β H v hr hβ hβ1 hH hsub hv hAE aru using hlocal
  have adq (p q : U) : EqOn (v p) (v q) (ball p.1 (r p) ∩ ball q.1 (r q)) := by
    have hp : v p =ᵐ[volume.restrict (ball p.1 (r p) ∩ ball q.1 (r q))]
        fun z => e (F.value z) :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hAE p)
    have hq : v q =ᵐ[volume.restrict (ball p.1 (r p) ∩ ball q.1 (r q))]
        fun z => e (F.value z) :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hAE q)
    exact Measure.eqOn_open_of_ae_eq (hp.trans hq.symm)
      (isOpen_ball.inter isOpen_ball) ((hv p).mono inter_subset_left)
      ((hv q).mono inter_subset_right)
  let V : aW → Qa ℝ (Fin N) :=
    fun z => if hz : z ∈ U then v ⟨z, hz⟩ z else e (F.value z)
  have heq (p : U) : EqOn V (v p) (ball p.1 (r p)) := by
    intro z hz
    have hzU := hsub p hz
    change (if hz : z ∈ U then v ⟨z, hz⟩ z else e (F.value z)) = v p z
    rw [dif_pos hzU]
    exact adq ⟨z, hzU⟩ p ⟨mem_ball_self (hr ⟨z, hzU⟩), hz⟩
  have hVc : Qd V U := by
    intro z hz
    let p : U := ⟨z, hz⟩
    have hp : z ∈ ball p.1 (r p) := mem_ball_self (hr p)
    have hc := (hv p z hp).continuousAt (isOpen_ball.mem_nhds hp)
    apply ContinuousAt.continuousWithinAt
    exact hc.congr_of_eventuallyEq ((heq p).eventuallyEq_of_mem (isOpen_ball.mem_nhds hp))
  have hcover : (⋃ p : U, ball p.1 (r p)) = U := by
    apply Subset.antisymm
    · exact iUnion_subset hsub
    · intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr ⟨z, hz⟩)⟩
  obtain ⟨T, hT, hTU⟩ := isOpen_iUnion_countable
    (fun p : U => ball p.1 (r p)) (fun _ => isOpen_ball)
  have k3G : V =ᵐ[volume.restrict U] fun z => e (F.value z) := by
    have tXv : V =ᵐ[volume.restrict (⋃ p ∈ T, ball p.1 (r p))]
        fun z => e (F.value z) := by
      apply (ae_eq_restrict_biUnion_iff _ hT _ _).mpr
      intro p _
      filter_upwards [hAE p, ae_restrict_mem isOpen_ball.measurableSet] with z hz hzp
      exact (heq p hzp).trans hz
    have hmu : volume.restrict (⋃ p ∈ T, ball p.1 (r p)) = volume.restrict U :=
      congrArg (fun s : Set aW => volume.restrict s) (hTU.trans hcover)
    rwa [hmu] at tXv
  refine ⟨V, hVc, k3G, ?_⟩
  intro p hp
  let q : U := ⟨p, hp⟩
  refine ⟨r q, β q, H q, hr q, hβ q, hβ1 q, hH q, hsub q, ?_⟩
  intro x hx y hy
  rw [heq q hx, heq q hy]
  exact aru q x hx y hy
theorem tXw
    {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M] {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {U : Set aW}
    (F : atO e U) (g : RiemannianMetric 3 M)
    (he : Qj (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    (hU : IsOpen U) (hmin : czI g F) :
    ∃ q : aW → M, Qd q U ∧
      (q =ᵐ[volume.restrict U] F.value) ∧
      ∀ p ∈ U, ∃ r β H : ℝ, 0 < r ∧ 0 < β ∧ β < 1 ∧ 0 < H ∧
        ball p r ⊆ U ∧ ∀ x ∈ ball p r, ∀ y ∈ ball p r,
          ‖e (q y) - e (q x)‖ ≤ H * dist y x ^ β := by
  classical
  obtain ⟨V, hVc, hAE, aru⟩ :=
    F.tXt g he hinj hemb compact hU hmin
  have hclosed : IsClosed (range e) := by
    simpa only [image_univ] using (compact.image hemb.continuous).isClosed
  have hnonempty : (range e).Nonempty := ⟨e (F.value 0), mem_range_self _⟩
  have k3H : (fun z => infDist (V z) (range e)) =ᵐ[volume.restrict U] fun _ => 0 := by
    filter_upwards [hAE] with z hz
    rw [hz]
    exact infDist_zero_of_mem (mem_range_self _)
  have hdist := Measure.eqOn_open_of_ae_eq k3H hU
    ((continuous_infDist_pt (range e)).comp_continuousOn hVc) continuousOn_const
  have hmem (z : aW) (hz : z ∈ U) : V z ∈ range e :=
    (hclosed.mem_iff_infDist_zero hnonempty).mpr (hdist hz)
  let : Nonempty M := ⟨F.value 0⟩
  let q : aW → M := fun z => Function.invFun e (V z)
  have heq : EqOn (e ∘ q) V U := by
    intro z hz
    obtain ⟨p, hp⟩ := hmem z hz
    change e (Function.invFun e (V z)) = V z
    rw [← hp]
    exact Function.apply_invFun_apply
  refine ⟨q, hemb.isInducing.continuousOn_iff.mpr (hVc.congr heq), ?_, ?_⟩
  · filter_upwards [hAE, ae_restrict_mem hU.measurableSet] with z hz hzU
    exact hemb.injective ((heq hzU).trans hz)
  · intro p hp
    obtain ⟨r, β, H, hr, hβ, hβ1, hH, hsub, hh⟩ := aru p hp
    refine ⟨r, β, H, hr, hβ, hβ1, hH, hsub, ?_⟩
    intro x hx y hy
    change ‖(e ∘ q) y - (e ∘ q) x‖ ≤ _
    rw [heq (hsub hx), heq (hsub hy)]
    exact hh x hx y hy
end PoincareMT.atO
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Bundle
open scoped Manifold ContDiff
namespace PoincareMT.aKP
variable {P : Type*} [Qk P] [Ja ℝ P]
  {M : Type*} [Qb M] [Qc lQ M]
  [Qg (𝓡 3) ∞ M] [T2Space M] {a b : ℝ}
theorem t77 (F : bY 3 M (Icc a b))
    (c : P × (ℝ × ℝ) → M) (U : Set (P × (ℝ × ℝ))) (hU : IsOpen U)
    (aLS : ∀ z ∈ U, z.2.2 ∈ Icc a b)
    (hc : Qx 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞ c U)
    (ajq : ∀ z ∈ U,
      jV (n := 3) (fun x => c (z.1, (x, z.2.2))) z.2.1 ≠ 0) :
    Qx 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3).tangent ∞
      (fun z => (⟨c z,
        adK F (fun x t => c (z.1, (x, t))) z.2.2 z.2.1⟩ :
          TangentBundle (𝓡 3) M)) U := by
  have hY := t78 F c U hU aLS hc ajq
  have hD := t79 F c U hU aLS hc _ hY
  have hv := (k5V F c U hU aLS hc ajq).inv
    (fun z hz => (Real.sqrt_pos.mpr ((F.metric z.2.2).pos _ _ (ajq z hz))).ne')
  exact orY c U hU hc _ hv _ hD
theorem t8a (F : bY 3 M (Icc a b))
    (c : P × (ℝ × ℝ) → M) (U : Set (P × (ℝ × ℝ))) (hU : IsOpen U)
    (aLS : ∀ z ∈ U, z.2.2 ∈ Icc a b)
    (hc : Qx 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞ c U)
    (ajq : ∀ z ∈ U,
      jV (n := 3) (fun x => c (z.1, (x, z.2.2))) z.2.1 ≠ 0) :
    Qd (fun z => (F.metric z.2.2).cV (c z)
      (jV (n := 3) (fun t => c (z.1, (z.2.1, t))) z.2.2 -
        adK F (fun x t => c (z.1, (x, t))) z.2.2 z.2.1)) U := by
  let V := fun z : P × (ℝ × ℝ) =>
    jV (n := 3) (fun t => c (z.1, (z.2.1, t))) z.2.2
  let H := fun z : P × (ℝ × ℝ) =>
    adK F (fun x t => c (z.1, (x, t))) z.2.2 z.2.1
  have hV := t8b c U hU hc
  have hH := t77 F c U hU aLS hc ajq
  have hVV := (clf F c U aLS hc V V hV hV).continuousOn
  have hVH := (clf F c U aLS hc V H hV hH).continuousOn
  have hHV := (clf F c U aLS hc H V hH hV).continuousOn
  have hHH := (clf F c U aLS hc H H hH hH).continuousOn
  apply (((hVV.sub hVH).sub hHV).add hHH).sqrt.congr
  intro z _
  change Real.sqrt ((F.metric z.2.2).inner (c z) (V z - H z) (V z - H z)) = _
  congr 1
  change (F.metric z.2.2).inner (c z) (V z - H z) (V z - H z) =
    (F.metric z.2.2).inner (c z) (V z) (V z) -
      (F.metric z.2.2).inner (c z) (V z) (H z) -
      (F.metric z.2.2).inner (c z) (H z) (V z) +
      (F.metric z.2.2).inner (c z) (H z) (H z)
  simp only [map_sub, sub_apply]
  ring
end PoincareMT.aKP
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : Nat} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa Real (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : Real}
theorem tBR
    (F : bY n M (Icc a b)) (hcompact : Qf (univ : Set M))
    (cZh : dOo.{u}) (G : bbY F)
    (L0 czf : Real) (hL0 : 0 ≤ L0) (gst : 0 ≤ czf) :
    Nonempty (joM G L0 czf) := by
  obtain ⟨delta, hdelta, bov, acn⟩ :=
    tOF F hcompact cZh G L0 czf hL0 gst
  obtain ⟨C, hC, nQ⟩ :=
    tOG F hcompact G
  refine ⟨{
    aeY := delta
    kWk := hdelta
    tBa := bov
    b9H := 1
    odJ := by norm_num
    tBb := le_rfl
    constant := C
    joN := hC
    tBc := acn
    odK := ?_ }⟩
  simp only [one_pow, mul_one]
  intro circumference a0x tOH c hc hL c9k s r hs hr hr1 aFL fdu biS t ht i x
  have hsT : s < s + delta * r ^ 2 :=
    lt_add_of_pos_right s (mul_pos hdelta (pow_pos hr 2))
  have tO : s + delta * r ^ 2 - s ≤ 1 := by
    have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1.le
    have hm := mul_le_mul_of_nonneg_left hr2 hdelta.le
    linarith only [hm, bov]
  have hzero := acn circumference a0x tOH c hc hL c9k s r hs hr hr1.le
    aFL.le fdu biS
  exact nQ circumference a0x c hc s (s + delta * r ^ 2) hs hsT aFL.le tO
    (fun u hu y => hzero u (Ioo_subset_Ioc_self hu) y) t ht i x
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 600000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
open bY.cbL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qo M] [Qv M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qn M]
  {K : oz n M} {S : afq K}
theorem yB5
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : Qz σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : Qw
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ))) :
    Qd l (univ ×ˢ Ioi (0 : ℝ)) := by
  intro z hz
  let e := chartAt (Qa ℝ (Fin n)) z.1
  have hsource : z.1 ∈ e.source := mem_chart_source _ _
  have jU := (G.p4J
    P hσ l hlim z.1).continuousOn
  have bwr : (e z.1, z.2) ∈ e.target ×ˢ Ioi (0 : ℝ) :=
    ⟨e.map_source hsource, hz.2⟩
  have hmap : ContinuousAt
      (fun y : G.limit.carrier.carrier × ℝ => (e y.1, y.2)) z :=
    ((e.continuousOn.continuousAt (e.open_source.mem_nhds hsource)).comp
      continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
  have hc : ContinuousAt
      (fun y : G.limit.carrier.carrier × ℝ => l (e.symm (e y.1), y.2)) z :=
    ((jU _ bwr).continuousAt
      ((e.open_target.prod isOpen_Ioi).mem_nhds bwr)).comp'
        (f := fun y : G.limit.carrier.carrier × ℝ => (e y.1, y.2)) hmap
  apply ContinuousAt.continuousWithinAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto z) (e.open_source.mem_nhds hsource)] with y hy
  exact (congrArg (fun x => l (x, y.2)) (e.left_inv hy)).symm
theorem mc2
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : Qz σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : Qw
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ))) :
    Qd (fun z : G.limit.carrier.carrier × ℝ =>
      z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l z)) (univ ×ˢ Ioi (0 : ℝ)) := by
  have hl := G.yB5 P hσ l hlim
  exact (continuousOn_snd.rpow_const (fun z hz => Or.inl (ne_of_gt hz.2))).mul hl.neg.rexp
theorem yB6
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : Qz σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : Qw
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {φ : G.limit.carrier.carrier × ℝ → ℝ}
    (hφ : Qj ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : Qy φ)
    (hφs : tsupport φ ⊆ (chartAt (Qa ℝ (Fin n)) q).source ×ˢ Ioi (0 : ℝ))
    (hφ0 : ∀ z, 0 ≤ φ z) :
    0 ≤ cSB G.limit.flow
      (fun z : G.limit.carrier.carrier × ℝ =>
        z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l z)) φ := by
  let e := (chartAt (Qa ℝ (Fin n)) q).symm
  have hs : tsupport φ ⊆ e.target ×ˢ univ :=
    hφs.trans (Set.prod_mono Subset.rfl (subset_univ _))
  obtain ⟨hi, hw⟩ := G.yB7
    P hσ l hlim q (pg4 e contMDiffOn_chart_symm hφ hφc hs)
      (wlO e hφc hs)
      (pg3 e hφc hφs)
      (wlN e hφ0)
  rw [pg5 G.limit.flow e
    contMDiffOn_chart_symm contMDiffOn_chart
    (G.mc2 P hσ l hlim) hφ hφc hφs hi]
  exact neg_nonneg.mpr hw
theorem yB8
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : Qz σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : Qw
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    {α β : ℝ} (hα : 0 < α) {φ : G.limit.carrier.carrier × ℝ → ℝ}
    (hφ : Qj ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : Qy φ) (hφs : tsupport φ ⊆ univ ×ˢ Ioo α β)
    (hφ0 : ∀ z, 0 ≤ φ z) :
    0 ≤ cSB G.limit.flow
      (fun z : G.limit.carrier.carrier × ℝ =>
        z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l z)) φ := by
  let : LocallyCompactSpace G.limit.carrier.carrier :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) G.limit.carrier.carrier
  let : SigmaCompactSpace G.limit.carrier.carrier := by infer_instance
  let u := fun z : G.limit.carrier.carrier × ℝ =>
    z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l z)
  have hu := G.mc2 P hσ l hlim
  have huI : Qd u (univ ×ˢ Icc α β) :=
    hu.mono (fun z hz => ⟨mem_univ _, hα.trans_le hz.2.1⟩)
  have ht : ∀ τ ∈ Icc α β, -τ ∈ interior (Iio (0 : ℝ)) := by
    intro τ hτ
    rw [interior_Iio]
    exact neg_neg_of_pos (hα.trans_le hτ.1)
  let T := pgW G.limit.flow ht huI
  let Φ : bSk (n := n)
      ((univ : Set G.limit.carrier.carrier) ×ˢ Ioo α β) := ⟨φ, hφ, hφc, hφs⟩
  obtain ⟨s, f, hfs, hfc, hfsub, mc3, hf0, hsum⟩ :=
    spz hφ hφc
  let ψ := fun i : G.limit.carrier.carrier =>
    (⟨f i, hfs i, hfc i, (hfsub i).trans hφs⟩ : bSk (n := n)
      ((univ : Set G.limit.carrier.carrier) ×ˢ Ioo α β))
  have heq : ∑ i ∈ s, ψ i = Φ := by
    apply Subtype.ext
    funext z
    simpa only [Submodule.coe_sum, Finset.sum_apply] using hsum z
  have hpos (i : G.limit.carrier.carrier) : 0 ≤ T (ψ i) := by
    change 0 ≤ cSB G.limit.flow u (f i)
    apply G.yB6
      P hσ l hlim i (hfs i) (hfc i) ?_ (fun z => hf0 i z (hφ0 z))
    intro z hz
    exact ⟨(mc3 i hz).1, hα.trans (hφs (hfsub i hz)).2.1⟩
  change 0 ≤ T Φ
  rw [← heq, map_sum]
  exact Finset.sum_nonneg (fun i _ => hpos i)
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 1000000
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.oz
open RiemannianMetric
variable {M : Type} [Qb M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qn M] [Qo M] [Qv M]
  [Qc (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
theorem iyQ
    (P : auG) (K : oz 3 M)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ t ≤ 0, ∀ x, (K.flow.connection t).iQ x ≤ B)
    (p : M) (γ : ℝ → M)
    (hγ : ∀ s t : ℝ, (K.flow.metric 0).edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∃ C : d5.{0} 2,
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : MeasurableSpace C.carrier := C.measurableSpace
      letI : BorelSpace C.carrier := C.borelSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 2) ∞ C.carrier := C.isManifold
      letI : T2Space C.carrier := C.t2Space
      letI : T3Space C.carrier := C.t3Space
      letI : SecondCountableTopology C.carrier := C.abd
      letI : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
      ∃ A : oz 2 C.carrier,
        A.kappa = K.kappa / 2 ∧ Nonempty (bC7 A) ∧
        ∃ e : (C.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M,
          (∀ t ≤ 0, ∀ (z : C.carrier × ℝ)
            (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
            (K.flow.metric t).inner (e z)
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
                (A.flow.metric t).inner z.1 v.1 w.1 + v.2 * w.2) ∧
          (∀ t ≤ 0, ∀ x,
            (A.flow.connection t).iQ (e.symm x).1 =
              (K.flow.connection t).iQ x) := by
  let : SecondCountableTopology M := (K.flow.metric 0).secondCountableTopology
  let f := (K.flow.metric 0).aiH γ
  obtain ⟨hf, hu, hz, hconn, A, an1, hconstant, e, _, d7, hnorm⟩ :=
    K.flow.jGM
      aXQ K.complete K.au2 hB hbound
      K.aqS K.asd ⟨p, P.ahx M K 0 le_rfl p⟩ γ hγ
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf (⊤ : Opens M)
    (fun x _ => awM hu x) 2 0
  let := alx hf (⊤ : Opens M)
    (fun x _ => awM hu x) 2 0
  let : ConnectedSpace (aty f) := hconn
  let C := d5.btL 2 (aty f)
  exact ⟨C, A, hconstant, P.cSm (aty f) A,
    e, d7, hnorm⟩
end PoincareMT.oz
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
variable {M : Type} [Qb M] [T3Space M] [SecondCountableTopology M]
  [Qn M] [Qo M] [Qv M]
  [Qc (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
theorem yG7
    (P : auG)
    (F : ℕ → bY 3 M (Iic 0)) {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ i t, t ≤ 0 → mC ((F i).metric t))
    (hop : ∀ i t, t ≤ 0 → ∀ x, ((F i).connection t).aaO x)
    (q : ℕ → M) (L : ℕ → ℝ)
    (hbound : ∀ i t, t ≤ 0 → ∀ x ∈ ((F i).metric 0).ball (q i) (L i),
      |((F i).connection t).iQ x| ≤ 4)
    (G : al3
      (fun _ => d5.btL 3 M)
      (fun i t => (F i).metric (t - δ)) q δ)
    (azO : G.f9.aio (G.m4.metric 0))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (aby : ∀ i, 4 * Real.exp (12 * δ) * r i ≤ L (G.subsequence (σ i)))
    (minus plus : ℕ → ℝ → M) (a b : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hm0 : ∀ i, minus i 0 = q (G.subsequence (σ i)))
    (hp0 : ∀ i, plus i 0 = q (G.subsequence (σ i)))
    (hm : ∀ i, ∀ s ∈ Icc (0 : ℝ) (a i), ∀ t ∈ Icc (0 : ℝ) (a i),
      (((F (G.subsequence (σ i))).metric 0).edist (minus i s) (minus i t)).toReal = |s - t|)
    (hp : ∀ i, ∀ s ∈ Icc (0 : ℝ) (b i), ∀ t ∈ Icc (0 : ℝ) (b i),
      (((F (G.subsequence (σ i))).metric 0).edist (plus i s) (plus i t)).toReal = |s - t|)
    (hx : ∀ i, minus i (a i) ∈
      ((F (G.subsequence (σ i))).metric 0).ball (q (G.subsequence (σ i))) (r i))
    (hy : ∀ i, plus i (b i) ∈
      ((F (G.subsequence (σ i))).metric 0).ball (q (G.subsequence (σ i))) (r i))
    (dps : Tendsto a atTop atTop) (dpt : Tendsto b atTop atTop)
    (hcos : Tendsto (fun i =>
      (a i ^ 2 + b i ^ 2 - (((F (G.subsequence (σ i))).metric 0).edist
        (minus i (a i)) (plus i (b i))).toReal ^ 2) / (2 * a i * b i)) atTop (𝓝 (-1))) :
    letI := G.f9.aTE (G.m4.metric 0)
    ∃ gamma : ℝ → G.f9.carrier, Isometry gamma ∧ gamma 0 = G.base := by
  have m5 (i : ℕ) (t : ℝ) (ht : t ≤ 0) (x : M) (v : TangentSpace (𝓡 3) x) :
      0 ≤ ((F i).connection t).e4 x v v :=
    (((F i).connection t).aH9
      (P.acO 3 M ((F i).metric t) ((F i).connection t)) x (hop i t ht x) v).1
  have j4 (i : ℕ) (t : ℝ) (ht : t ∈ Icc (-δ) 0) (x : M)
      (hx : x ∈ ((F i).metric 0).ball (q i) (L i)) (v : TangentSpace (𝓡 3) x) :
      ((F i).connection t).e4 x v v ≤ 12 * ((F i).metric t).inner x v v := by
    have hscalar := ((F i).connection t).b82 x
    have hnorm := (le_abs_self _).trans (hbound i t ht.2 x hx)
    have bFM : ((F i).connection t).aF x ≤ 12 := by
      norm_num at hscalar
      linarith
    have hn : 0 ≤ ((F i).metric t).inner x v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact (((F i).metric t).pos x v hv).le
    exact ((((F i).connection t).aH9
      (P.acO 3 M ((F i).metric t) ((F i).connection t))
      x (hop i t ht.2 x) v).2).trans (mul_le_mul_of_nonneg_right bFM hn)
  obtain ⟨hAB, lI5, lI6, hangle, u, v, j6, hu, hv⟩ :=
    yGS (by norm_num : 0 < 2)
      (fun i => F (G.subsequence (σ i))) hδ (by norm_num : (0 : ℝ) ≤ 12)
      (by norm_num : (0 : ℝ) < 1)
      (fun i => hc (G.subsequence (σ i))) (fun i => m5 (G.subsequence (σ i)))
      (fun i => q (G.subsequence (σ i))) r (fun i => L (G.subsequence (σ i))) hr aby
      (fun i => j4 (G.subsequence (σ i))) minus plus a b ha hb hm0 hp0 hm hp
      hx hy dps dpt hcos
  let A := fun i => (((F (G.subsequence (σ i))).metric (-δ)).edist
    (q (G.subsequence (σ i))) (minus i (a i))).toReal
  let B := fun i => (((F (G.subsequence (σ i))).metric (-δ)).edist
    (q (G.subsequence (σ i))) (plus i (b i))).toReal
  have htime : ∀ c d : ℝ, d < δ → ∀ᶠ i : ℕ in atTop,
      Icc c d ⊆ (fun t : ℝ => t - δ) ⁻¹' Iic 0 := by
    intro c d hd
    exact Eventually.of_forall fun i t ht => by
      change t - δ ≤ 0
      linarith [ht.2]
  apply al3.lI7
    (C := fun _ => d5.btL 3 M)
    (fun i => (F i).bd3 δ) G hδ htime azO σ hσ u v
    (fun i => (j6 i).1) (fun i => (j6 i).2.2.1) lI5 lI6
  · simpa only [gDG, zero_sub] using hu
  · simpa only [gDG, zero_sub] using hv
  · simp only [gDG, zero_sub]
    change Tendsto (fun i =>
      (A i ^ 2 + B i ^ 2 - (((F (G.subsequence (σ i))).metric (-δ)).edist
        (u i (A i)) (v i (B i))).toReal ^ 2) / (2 * A i * B i)) atTop (𝓝 (-1))
    simpa only [A, B, (j6 _).2.1, (j6 _).2.2.2] using hangle
  · intro i s hs t ht
    simp only [gDG, zero_sub]
    let j := G.subsequence (σ i)
    have hsec : ((F j).connection (-δ)).ahW := by
      intro x v w
      exact ((F j).connection (-δ)).aLF
        x (hop j (-δ) (by linarith) x) v w
    apply ((F j).metric (-δ)).evA
      ((F j).connection (-δ)) (hc j (-δ) (by linarith)) hsec (hAB i).1 (hAB i).2
      (j6 i).1 (j6 i).2.2.1 ?_ ?_ s hs t ht
    · intro s hs t ht
      rw [← ENNReal.ofReal_toReal (((F j).metric (-δ)).edist_ne_top _ _), hu i s hs t ht]
    · intro s hs t ht
      rw [← ENNReal.ofReal_toReal (((F j).metric (-δ)).edist_ne_top _ _), hv i s hs t ht]
theorem yG8
    (P : auG)
    {b : ℝ} (F : bY 3 M (Iic b))
    (hc : mC (F.metric b))
    (hop : ∀ x, (F.connection b).aaO x)
    (p : M) (q : ℕ → M) (r Q : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hQ : ∀ i, 0 < Q i)
    (H : ℕ → bY 3 M (Iic 0))
    (atI : ∀ i s, aI5 (F.metric (b + s / Q i))
      ((H i).metric s) (Diffeomorph.refl (𝓡 3) M ∞) (Q i))
    (hcH : ∀ i t, t ≤ 0 → mC ((H i).metric t))
    (md2 : ∀ i t, t ≤ 0 → ∀ x, ((H i).connection t).aaO x)
    (hbound : ∀ i t, t ≤ 0 → ∀ x ∈ ((H i).metric 0).ball (q i) (r i * Real.sqrt (Q i)),
      |((H i).connection t).iQ x| ≤ 4)
    (dTF : Tendsto (fun i => ((F.metric b).edist p (q i)).toReal) atTop atTop)
    (dDU : Tendsto (fun i => ((F.metric b).edist p (q i)).toReal * Real.sqrt (Q i))
      atTop atTop)
    (dpw : Tendsto (fun i => r i * Real.sqrt (Q i)) atTop atTop)
    (cQ : Tendsto (fun i => r i / ((F.metric b).edist p (q i)).toReal) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ)
    (G : al3
      (fun _ => d5.btL 3 M)
      (fun i t => (H i).metric (t - δ)) q δ)
    (azO : G.f9.aio (G.m4.metric 0)) :
    letI := G.f9.aTE (G.m4.metric 0)
    ∃ gamma : ℝ → G.f9.carrier, Isometry gamma ∧ gamma 0 = G.base := by
  have hed (i : ℕ) (x y : M) : ((H i).metric 0).edist x y =
      (ac3 (F.metric b) (Q i) (hQ i)).edist x y := by
    rw [beT]
    have h := (atI i 0).edist_eq x y
    change ((H i).metric 0).edist x y =
      ENNReal.ofReal (Real.sqrt (Q i)) * (F.metric (b + 0 / Q i)).edist x y at h
    rwa [zero_div, add_zero] at h
  have hsec : (F.connection b).ahW := by
    intro x v w
    exact (F.connection b).aLF
      x (hop x) v w
  obtain ⟨σ, hσ, s, minus, plus, hs, _, hstop, hbase, aec, aeB, hangle⟩ :=
    (F.metric b).jMN (F.connection b) hc hsec p
      (fun i => q (G.subsequence i)) (fun i => r (G.subsequence i))
      (fun i => Q (G.subsequence i)) (fun i => hr (G.subsequence i))
      (fun i => hQ (G.subsequence i))
      (dTF.comp G.ahP.tendsto_atTop)
      (dDU.comp G.ahP.tendsto_atTop)
      (dpw.comp G.ahP.tendsto_atTop)
      (cQ.comp G.ahP.tendsto_atTop)
      (K := 4 * Real.exp (12 * δ)) (by positivity)
  apply yG7 P H hδ hcH md2 q
    (fun i => r i * Real.sqrt (Q i)) hbound G azO σ hσ s
    (fun i => (hs i).1) (fun i => (hs i).2) minus plus
    (fun i => s i / 2) (fun i => s i / 2)
    (fun i => half_pos (hs i).1) (fun i => half_pos (hs i).1)
    (fun i => (hbase i).1) (fun i => (hbase i).2.1)
  · intro i a ha b hb
    rw [hed]
    exact aec i a ha b hb
  · intro i a ha b hb
    rw [hed]
    exact aeB i a ha b hb
  · intro i
    change ((H (G.subsequence (σ i))).metric 0).edist
      (q (G.subsequence (σ i))) (minus i (s i / 2)) < ENNReal.ofReal (s i)
    rw [hed]
    exact (hbase i).2.2.1
  · intro i
    change ((H (G.subsequence (σ i))).metric 0).edist
      (q (G.subsequence (σ i))) (plus i (s i / 2)) < ENNReal.ofReal (s i)
    rw [hed]
    exact (hbase i).2.2.2
  · exact hstop
  · exact hstop
  · simpa only [hed] using hangle
end PoincareMT.bY
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bGs
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable (C : ℕ → d5.{0} 3)
  (F : ∀ k, bY 3 (C k).carrier (Iic 0)) (p : ∀ k, (C k).carrier)
theorem yIK
    (P : auG)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (radius : ℕ → ℝ) (aao : Tendsto radius atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (radius k),
      |((F k).connection t).iQ x| ≤ 4)
    {J : Set ℝ} (hJ : IsCompact J) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {δ s : ℝ}, 0 < δ → δ ≤ 1 →
      (1 / 2 : ℝ) ≤ s → s ≤ 1 →
      ∀ G : al3 C (fun k t => (F k).metric (t - δ)) p δ,
        G.f9.aio (G.m4.metric 0) →
      ∀ Φ : e8 → G.f9.carrier,
        IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ →
        (fun z v w => s * oP (G.m4.metric 0) Φ z v w) =
          ada 0 →
        ∀ᶠ i in atTop, ∀ q : aZ, ∀ r ∈ J, ∀ j ≤ d,
          let e : n6 → (C (G.subsequence i)).carrier :=
            fun y => G.embedding i (Φ ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm y.1, y.2))
          ‖iteratedFDeriv ℝ j (((F (G.subsequence i)).metric 0).aiY e)
              (0, r) -
            iteratedFDeriv ℝ j (((F (G.subsequence i)).metric (-δ)).aiY e)
              (0, r)‖ ≤ B * δ := by
  let K : Set n6 := {0} ×ˢ J
  have hK : IsCompact K := isCompact_singleton.prod hJ
  have hKU : K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ×ˢ univ := by
    rintro x ⟨hx, _⟩
    exact ⟨by simpa only [mem_singleton_iff.mp hx] using
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)), mem_univ _⟩
  obtain ⟨Z, hZ, oC⟩ :=
    adL.lF9
      hK hKU (by norm_num : (0 : ℝ) < 1 / 2)
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] n6 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨B, hB, htime⟩ := p59 C F p
    P hc hop radius aao hbound A d Z (a := 1 / 2) (b := 7) (by norm_num) (by norm_num)
  refine ⟨B, hB, ?_⟩
  intro δ s hδ aBe hs hsone G hcomplete Φ hΦ aeV
  let aeN (k : ℕ) := (F k).bd3 δ
  have hab : (-1 : ℝ) < δ / 2 := by linarith
  have hbδ : δ / 2 ≤ δ := by linarith
  have hsub : ∀ k : ℕ, Ioo (-1) (δ / 2) ⊆ (fun t : ℝ => t - δ) ⁻¹' Iic 0 := by
    intro k t ht
    change t - δ ≤ 0
    linarith [ht.2]
  let W := G.window aeN hab hbδ 0 hsub
  have hzero : (-1 : ℝ) < 0 ∧ 0 < δ / 2 := ⟨by norm_num, by linarith⟩
  have hcompact : IsCompact (Φ '' (univ ×ˢ J)) :=
    (isCompact_univ.prod hJ).image hΦ.contMDiff.continuous
  obtain ⟨R, hR, hdist⟩ := W.iCJ
    hzero hzero hcomplete hcompact
  have md3 : ∀ᶠ i in atTop, ∀ x ∈ Φ '' (univ ×ˢ J),
      ((F (G.subsequence i)).metric 0).edist (p (G.subsequence i))
        (G.embedding i x) ≤ ENNReal.ofReal R := by
    filter_upwards [hdist] with i hi x hx
    have h := hi (mem_image_of_mem (fun y => ((W.embedding i).toFun (0, y)).2) hx)
    change G.embedding i x ∈ ((F (G.subsequence i)).metric (0 + -δ)).ball
      (p (G.subsequence i)) R at h
    rw [zero_add] at h
    exact (fpy C F P hop (G.subsequence i) (-δ) (by linarith)
      (p (G.subsequence i)) R h).le
  have z5 := oC W hzero hΦ.contMDiff hzero hs aeV d
  have aBS := W.lGa
    hzero hΦ.contMDiff hzero (aSa := 1 / 2) (eax := 1)
    (by norm_num) hs hsone aeV hJ
  filter_upwards [G.ahP.tendsto_atTop.eventually (htime R hR.le),
    z5, aBS, W.yII hzero Φ hΦ hK,
    md3] with i ht hi hell hreg hd q r hr j hj
  obtain ⟨U, hU, b1U, hmap, dDx⟩ := hreg q
  let e : n6 → (C (G.subsequence i)).carrier :=
    fun y => G.embedding i (Φ ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm y.1, y.2))
  have hx : (0, r) ∈ U := b1U ⟨rfl, hr⟩
  have hd' : ((F (G.subsequence i)).metric 0).edist (p (G.subsequence i)) (e (0, r)) ≤
      ENNReal.ofReal R := by
    simpa only [e, Poincare.Geometry.Riemannian.akh.a9O] using
      hd (Φ (q, r)) (mem_image_of_mem Φ ⟨mem_univ _, hr⟩)
  apply ht hU hmap dDx hδ aBe hx hd' ?_ ?_ j hj
  · intro v
    have h := hell q r hr v
    change (1 : ℝ)⁻¹ / 2 * ‖v‖ ^ 2 ≤
        ((F (G.subsequence i)).metric (0 + -δ)).aiY e (0, r) v v ∧
      ((F (G.subsequence i)).metric (0 + -δ)).aiY e (0, r) v v ≤
        (3 * (1 / 2 : ℝ)⁻¹ + 1) * ‖v‖ ^ 2 at h
    norm_num at h
    exact h
  · intro l hl
    have h := hi l hl q (0, r) ⟨rfl, hr⟩
    change ‖iteratedFDeriv ℝ l
      (((F (G.subsequence i)).metric (0 + -δ)).aiY e) (0, r)‖ ≤ Z l at h
    rwa [zero_add] at h
end PoincareMT.bGs
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bGs
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable (C : ℕ → d5.{0} 3)
  (F : ∀ k, bY 3 (C k).carrier (Iic 0)) (p : ∀ k, (C k).carrier)
theorem yG6
    (P : auG)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (radius : ℕ → ℝ) (aao : Tendsto radius atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (radius k),
      |((F k).connection t).iQ x| ≤ 4)
    (aiA : ∀ k, ((F k).connection 0).aF (p k) = 1)
    (hbase : ∀ k t, t ≤ 0 → ((F k).connection t).aF (p k) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → δ ≤ η →
      ∀ G : al3 C (fun k t => (F k).metric (t - δ)) p δ,
        G.f9.aio (G.m4.metric 0) →
        (1 / 2 : ℝ) ≤ (G.m4.connection 0).aF G.base →
      ∀ Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier,
        (fun z v w => (G.m4.connection 0).aF G.base *
          oP (G.m4.metric 0) Φ z v w) = ada 0 →
        ∀ᶠ i in atTop, acF ε 0
          (oP ((F (G.subsequence i)).metric 0)
            (fun z => G.embedding i (Φ z))) := by
  let J := Icc (-ε⁻¹) ε⁻¹
  let d : ℕ := ⌊ε⁻¹⌋₊
  have hJ : Qf J := isCompact_Icc
  obtain ⟨C₀, Z, hC₀, hZ, acM⟩ :=
    lF6 hJ d
  obtain ⟨B, hB, yP⟩ := yHb C F p P
    hc hop radius aao hbound hJ d
  obtain ⟨D, hD, hscalar⟩ := p56 C F p P
    hc hop radius aao hbound aiA hbase
  obtain ⟨η, hη, a2B⟩ := lF7
    hε hC₀ (show 0 ≤ B + 2 * D * Z by positivity)
  refine ⟨η, hη, ?_⟩
  intro δ hδ aBe hδη G hcomplete hs Φ aeV
  let s := (G.m4.connection 0).aF G.base
  obtain ⟨o8, hsone⟩ := hscalar hδ G
  have htime := yP hδ aBe hs hsone G hcomplete Φ aeV
  let aeN (k : ℕ) := (F k).bd3 δ
  have hab : (-1 : ℝ) < δ / 2 := by linarith
  have hbδ : δ / 2 ≤ δ := by linarith
  have hsub : ∀ k : ℕ, Ioo (-1) (δ / 2) ⊆ (fun t : ℝ => t - δ) ⁻¹' Iic 0 := by
    intro k t ht
    change t - δ ≤ 0
    linarith [ht.2]
  let W := G.window aeN hab hbδ 0 hsub
  have hzero : (-1 : ℝ) < 0 ∧ 0 < δ / 2 := ⟨by norm_num, by linarith⟩
  let K : Set n6 := {0} ×ˢ J
  have hK : Qf K := isCompact_singleton.prod hJ
  have hKU : K ⊆ Metric.ball (0 : Qa ℝ (Fin 2)) (1 / 2) ×ˢ univ := by
    rintro x ⟨hx, _⟩
    exact ⟨by simpa only [mem_singleton_iff.mp hx] using
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)), mem_univ _⟩
  have z5 := W.lGb
    hzero Φ.contMDiff hzero (by linarith : 0 < s) aeV hK hKU d hη
  filter_upwards [htime, z5, W.jLz hzero Φ hε]
    with i ht hi he
  let f : e8 → (C (G.subsequence i)).carrier :=
    fun z => G.embedding i (Φ z)
  let U : Set e8 := univ ×ˢ Ioo (-ε⁻¹) ε⁻¹
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hf : Qx ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f U := he.2.1
  have hsmooth : akJ ε
      (oP ((F (G.subsequence i)).metric 0) f) := by
    simpa only [one_mul] using eSg
      ((F (G.subsequence i)).metric 0) hf 1
  refine ⟨hsmooth, ε ^ 2 / 4, by nlinarith [sq_pos_of_pos hε], ?_⟩
  intro z hz
  have hzU : z ∈ U := ⟨mem_univ _, hz⟩
  have hzJ : z.2 ∈ J := ⟨hz.1.le, hz.2.le⟩
  apply (acM ((F (G.subsequence i)).metric (-δ))
    ((F (G.subsequence i)).metric 0) hU hf z hzU hzJ hs hsone hD.le hδ.le hB hη.le
      o8 ?_ ?_).trans (a2B hδ.le hδη)
  · intro j hj
    have h := hi j hj z.1 (0, z.2) ⟨rfl, hzJ⟩
    change ‖iteratedFDeriv ℝ j
      (((F (G.subsequence i)).metric (0 + -δ)).aiY
        (fun y => G.embedding i (Φ ((chartAt (Qa ℝ (Fin 2)) z.1).symm y.1, y.2))))
        (0, z.2) - s⁻¹ • iteratedFDeriv ℝ j bFQ (0, z.2)‖ ≤ η at h
    rwa [zero_add] at h
  · intro j hj
    exact ht z.1 z.2 hzJ j hj
end PoincareMT.bGs
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afoe (C : d5.{0} 3) : Qn C.carrier :=
  connectedSpace_iff_univ.mpr C.connected
variable {κ : ℝ} (S : ami κ)
theorem yFE
    (P : auG) {ν : ℝ} (hν : 0 < ν)
    (ρ : ℕ → ℝ) (hρ : ∀ k, 0 < ρ k) (fpm : Tendsto ρ atTop (𝓝 0))
    (z9 : ∀ k, m7 ((S.term k).flow.flow.metric 0)
      (((S.term k).flow.flow.metric 0).ball (S.term k).base (ρ k)) =
        ENNReal.ofReal (ν * ρ k ^ 3)) :
    ∃ K : ∀ k, oz 3 (S.term k).carrier.carrier,
      (∀ k, (K k).kappa = κ) ∧
      (∀ k t, aI5
        ((S.term k).flow.flow.metric (ρ k ^ 2 * t)) ((K k).flow.metric t)
          (Diffeomorph.refl (𝓡 3) (S.term k).carrier.carrier ∞) ((ρ k)⁻¹ ^ 2)) ∧
      (∀ k, m7 ((K k).flow.metric 0)
        (((K k).flow.metric 0).ball (S.term k).base 1) = ENNReal.ofReal ν) ∧
      (∀ k, ((K k).flow.connection 0).aF (S.term k).base = ρ k ^ 2) ∧
      Tendsto (fun k ↦ ((K k).flow.connection 0).aF (S.term k).base)
        atTop (𝓝 0) ∧
      ∀ r : ℝ, 0 < r → ∃ B : ℝ, 0 ≤ B ∧
        ∀ k t, t ≤ 0 → ∀ x ∈ ((K k).flow.metric 0).ball (S.term k).base r,
          |((K k).flow.connection t).iQ x| ≤ B := by
  classical
  let Q (k : ℕ) : ℝ := (ρ k)⁻¹ ^ 2
  have hQ (k : ℕ) : 0 < Q k := sq_pos_of_pos (inv_pos.mpr (hρ k))
  let R (k : ℕ) : bIN (I := bDx)
      (S.term k).flow.flow (Q k) (hQ k) 0 :=
    Classical.choice (P.ev3 (S.term k).carrier.carrier
      bDx (S.term k).flow.flow (Q k) (hQ k) 0)
  let K (k : ℕ) : oz 3 (S.term k).carrier.carrier :=
    (S.term k).flow.ch9 (hQ k) (le_refl 0) (R k)
  have aaS (k : ℕ) : (K k).kappa = κ := (S.term k).dct
  have atI (k : ℕ) (t : ℝ) : aI5
      ((S.term k).flow.flow.metric (ρ k ^ 2 * t)) ((K k).flow.metric t)
        (Diffeomorph.refl (𝓡 3) (S.term k).carrier.carrier ∞) ((ρ k)⁻¹ ^ 2) := by
    have h := (S.term k).flow.mcu (hQ k) (le_refl 0) (R k) t
    have lB : (0 : ℝ) + t / Q k = ρ k ^ 2 * t := by
      simp only [Q, div_eq_mul_inv, inv_pow, inv_inv, zero_add, mul_comm]
    rw [lB] at h
    exact h
  have hunit (k : ℕ) : m7 ((K k).flow.metric 0)
      (((K k).flow.metric 0).ball (S.term k).base 1) = ENNReal.ofReal ν := by
    have H := atI k 0
    rw [mul_zero] at H
    change aI5 ((S.term k).flow.flow.metric 0) ((K k).flow.metric 0)
      (Diffeomorph.refl (𝓡 3) (S.term k).carrier.carrier ∞) (Q k) at H
    have yT : Real.sqrt (Q k) = (ρ k)⁻¹ := Real.sqrt_sq (inv_nonneg.mpr (hρ k).le)
    have hrad : Real.sqrt (Q k) * ρ k = 1 := by
      rw [yT, inv_mul_cancel₀ (hρ k).ne']
    have hball : ((S.term k).flow.flow.metric 0).ball (S.term k).base (ρ k) =
        ((K k).flow.metric 0).ball (S.term k).base 1 := by
      simpa only [Diffeomorph.coe_refl, id_eq, image_id', hrad] using
        H.ceW (S.term k).base (ρ k)
    have hv := H.b4V (((S.term k).flow.flow.metric 0).ball (S.term k).base (ρ k))
    change m7 ((K k).flow.metric 0)
      (id '' ((S.term k).flow.flow.metric 0).ball (S.term k).base (ρ k)) =
        ENNReal.ofReal (Real.rpow (Q k) ((3 : ℝ) / 2)) *
          m7 ((S.term k).flow.flow.metric 0)
            (((S.term k).flow.flow.metric 0).ball (S.term k).base (ρ k)) at hv
    rw [image_id, z9 k, hball] at hv
    have jg : Real.rpow (Q k) ((3 : ℝ) / 2) = (ρ k)⁻¹ ^ 3 := by
      rw [Real.rpow_eq_pow, Real.rpow_div_two_eq_sqrt _ (hQ k).le,
        yT, Real.rpow_ofNat]
    change _ = ENNReal.ofReal (Real.rpow (Q k) ((3 : ℝ) / 2)) *
      ENNReal.ofReal (ν * ρ k ^ 3) at hv
    rw [jg, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (hρ k).le) 3)] at hv
    have hcancel : (ρ k)⁻¹ ^ 3 * (ν * ρ k ^ 3) = ν := by
      calc
        (ρ k)⁻¹ ^ 3 * (ν * ρ k ^ 3) = ν * ((ρ k)⁻¹ * ρ k) ^ 3 := by ring
        _ = ν := by rw [inv_mul_cancel₀ (hρ k).ne', one_pow, mul_one]
    rwa [hcancel] at hv
  have hscalar (k : ℕ) :
      ((K k).flow.connection 0).aF (S.term k).base = ρ k ^ 2 := by
    rw [(S.term k).flow.jZO]
    rw [show (0 : ℝ) + 0 / Q k = 0 by simp, (S.term k).bC9]
    simp only [Q, one_div, inv_pow, inv_inv]
  refine ⟨K, aaS, atI, hunit, hscalar, ?_, ?_⟩
  · have heq : (fun k ↦ ((K k).flow.connection 0).aF (S.term k).base) =
        (fun k ↦ ρ k ^ 2) := funext hscalar
    rw [heq]
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using fpm.pow 2
  · intro r hr
    obtain ⟨B, hB, hbound⟩ :=
      yFl P S.aqS hν hr
    exact ⟨B, hB, fun k ↦ hbound (S.term k).carrier (K k) (aaS k)
      (S.term k).base (hunit k).ge⟩
theorem yFF
    (P : auG) (hn : ¬ eyL S) :
    ∃ (j : ℕ → ℕ) (ρ : ℕ → ℝ)
      (K : ∀ k, oz 3 (S.term (j k)).carrier.carrier),
      (∀ k, 0 < ρ k) ∧ Tendsto ρ atTop (𝓝 0) ∧ (∀ k, (K k).kappa = κ) ∧
      (∀ k t, aI5
        ((S.term (j k)).flow.flow.metric (ρ k ^ 2 * t)) ((K k).flow.metric t)
          (Diffeomorph.refl (𝓡 3) (S.term (j k)).carrier.carrier ∞) ((ρ k)⁻¹ ^ 2)) ∧
      (∀ k, m7 ((K k).flow.metric 0)
        (((K k).flow.metric 0).ball (S.term (j k)).base 1) =
          ENNReal.ofReal (RiemannianMetric.axf 3 / 2)) ∧
      (∀ k, ((K k).flow.connection 0).aF (S.term (j k)).base = ρ k ^ 2) ∧
      Tendsto (fun k ↦ ((K k).flow.connection 0).aF (S.term (j k)).base)
        atTop (𝓝 0) ∧
      ∀ r : ℝ, 0 < r → ∃ B : ℝ, 0 ≤ B ∧
        ∀ k t, t ≤ 0 → ∀ x ∈ ((K k).flow.metric 0).ball (S.term (j k)).base r,
          |((K k).flow.connection t).iQ x| ≤ B := by
  obtain ⟨j, ρ, hρ, fpm⟩ := S.yFq P hn
  let T : ami κ := ⟨S.aqS, fun k ↦ S.term (j k)⟩
  obtain ⟨K, aaS, atI, hunit, hscalar, yFG, adh⟩ :=
    T.yFE P
      (half_pos (RiemannianMetric.bzK 3))
      ρ (fun k ↦ (hρ k).1) fpm (fun k ↦ (hρ k).2)
  exact ⟨j, ρ, K, fun k ↦ (hρ k).1, fpm, aaS, atI, hunit, hscalar, yFG, adh⟩
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2400000 in
theorem iDf
    (axL : bvE.{0})
    (bPi : deh.{0, 0})
    (bJI : cTX.{0})
    (bFE : c3z.{0, 0, 0, 0, 0})
    (S : aew.{u})
    {T0 : ℝ≥0∞} {rho v : ℝ}
    (hT0 : 0 < T0) (jD : 0 < rho) (hv : 0 < v)
    (hcompact : bT0 S)
    (aAA : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T0 →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ A : ℝ, 0 < A →
        ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
          Nonempty (aJN S k A T B eta))
    (z9 : ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal (v / (Real.sqrt (S.scale k)) ^ 3) ≤
        m7 ((S.flow k).metric (S.base k).1)
          (S.aj2 k rho)) :
    Nonempty (ab9 S (acV T0)) := by
  classical
  obtain ⟨a9s, ccm, hT, aV7, mgX⟩ :=
    mgn hT0
  have hB : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
        Nonempty (aJN S k A (a9s j) B eta) := by
    intro j
    exact aAA (a9s j) (hT j).1 (hT j).2
  choose B cF7 yRb using hB
  have mgC := z9.mono fun _ hk => mgD hk
  obtain ⟨sigma, oO, E, O, hO, eyU, iDp, afo9, mgE,
      mgF, iDq⟩ :=
    yOf S rho v a9s B jD
      (fun j => (hT j).1) ccm.monotone hcompact
      (fun j A hA eta jh => yRb j A hA eta jh) mgC
  let W (k : ℕ) : ℝ := (k : ℝ) + rho + 2
  have hW (k : ℕ) : 0 < W k := by
    dsimp [W]
    positivity
  let C (n : ℕ) := (S.flow n).slice (S.base n).1
  let gbar (n : ℕ) : RiemannianMetric 3 (C n).carrier :=
    M13.ado ((S.flow n).metric (S.base n).1)
      (S.scale n) (S.aez n)
  let U (k : ℕ) : TopologicalSpace.Opens (C (sigma k)).carrier :=
    ⟨S.aj2 (sigma k) (W k), dVH S (sigma k) (W k)⟩
  let p (k : ℕ) : U k :=
    ⟨(S.base (sigma k)).2, (eyP S (sigma k) (hW k)).1⟩
  let : ∀ k, Qn (U k) := fun k =>
    (eyP S (sigma k) (hW k)).2
  have aIi (j : ℕ) : 0 < a9s j := (hT j).1
  have yRc : ∀ j k, j ≤ k → ∀ s ∈ Icc (-(a9s j)) 0,
      ∀ x : U k, ((O k).connection s).iQ x ≤ B j :=
    fun j k hjk s hs x => iDp j k hjk s hs x
  have yRd : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal v ≤
      ((O k).metric 0).e6 (((O k).metric 0).ball (p k) rho) := by
    simpa only [p] using (Eventually.of_forall mgF)
  have mfi : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      Qf (closure (((O k).metric 0).ball (p k) A)) := by
    simpa only [p] using iDq
  obtain ⟨⟨lX, a4a, ct4⟩, amu, cKv, ko,
      aEf, e, eWY, yRf, p9G⟩ :=
    yLP a9s B hT ccm.monotone aV7 jD hv
      (fun k => U k) O p yRc yRd mfi
  let theta : ℝ := min 1 (a9s 0 / 2)
  let r : ℝ := theta / 2
  let p9H (k : ℕ) : Set ℝ := Icc (r - a9s k) r
  let p9I : Set ℝ := {t : ℝ | t < r ∧ ENNReal.ofReal (r - t) < T0}
  let aeN (k : ℕ) : bY 3 (aEf.sequence.carrier k).carrier (p9H k) :=
    ((O k).a5z (e k)).translate (-r)
      (by
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      ordConnected_Icc
      (by
        refine ⟨r - a9s k, ⟨le_rfl, ?_⟩, r, ⟨?_, le_rfl⟩, ?_⟩
        all_goals linarith [aIi k])
  have mgY : ∀ k, (aeN k).metric = (aEf.sequence.flow k).flow.metric := by
    simpa only [aeN] using yRf
  have htime : ∀ a b : ℝ, Icc a b ⊆ p9I →
      ∀ᶠ k : ℕ in atTop, Icc a b ⊆ p9H k := by
    intro a b hab
    obtain ⟨j, _hj, htail⟩ := p9G a b hab
    filter_upwards [eventually_ge_atTop j] with k hk
    exact (htail k hk).1
  have kq : ∀ a b : ℝ, Icc a b ⊆ p9I →
      ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ᶠ k : ℕ in atTop,
        ∀ t ∈ Icc a b, ∀ x : (aEf.sequence.carrier k).carrier,
          ((aeN k).connection t).iQ x ≤ Cb := by
    intro a b hab
    obtain ⟨j, hj, htail⟩ := p9G a b hab
    refine ⟨B j, hj, ?_⟩
    filter_upwards [eventually_ge_atTop j] with k hk t ht x
    exact (htail k hk).2 t ht x
  obtain ⟨G, dEV, p9J, p9K, yRg⟩ :=
    yMu (n := 3) (by norm_num)
      aEf axL aeN mgY amu cKv ko htime kq
  let axR (k : ℕ) : bY 3 (aEf.sequence.carrier k).carrier
      (Icc (-(a9s k)) 0) := (O k).a5z (e k)
  have p9L : ∀ k t, (axR k).metric t =
      (aEf.sequence.flow k).flow.metric (t + r) := by
    intro k t
    have hm := congrFun (mgY k) (t + r)
    change ((O k).a5z (e k)).metric t = _
    change ((O k).a5z (e k)).metric (t + r + -r) = _ at hm
    convert hm using 1; ring
  have cQ (k : ℕ) : Icc (-(a9s 0)) 0 ⊆ Icc (-(a9s k)) 0 := by
    intro t ht
    exact ⟨(neg_le_neg (ccm.monotone (Nat.zero_le k))).trans ht.1, ht.2⟩
  have f02 : 0 < a9s 0 := aIi 0
  have hne (d : ℝ) (hd : 0 < d) : (Icc (-d) (0 : ℝ)).Nontrivial :=
    ⟨-d, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩, by linarith⟩
  let a63 (k : ℕ) : bY 3 (aEf.sequence.carrier k).carrier
      (Icc (-(a9s 0)) 0) :=
    Poincare.Geometry.bY.ad8.asr (axR k)
      (cQ k) ordConnected_Icc (hne (a9s 0) f02)
  have yRh : ∀ k t, (a63 k).metric t =
      (aEf.sequence.flow k).flow.metric (t + r) := by
    intro k t
    exact p9L k t
  have iDw (j k : ℕ) (hjk : j ≤ k) (t : ℝ)
      (ht : t ∈ Icc (-(a9s j)) 0) (x : (aEf.sequence.carrier k).carrier) :
      ((axR k).connection t).iQ x ≤ B j := by
    rw [bY.ibj]
    exact iDp j k hjk t ht (e k x)
  have yRi : ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (-(a9s 0)) 0,
      ∀ x : (aEf.sequence.carrier k).carrier,
        ((a63 k).connection t).iQ x ≤ B 0 := by
    filter_upwards [eventually_ge_atTop 0] with k _ t ht x
    exact iDw 0 k (Nat.zero_le k) t ht x
  have aiA (k : ℕ) :
      ((axR k).connection 0).aF (aEf.sequence.flow k).base = 1 := by
    rw [bY.fMk, eWY]
    exact mgE k
  have hball (k : ℕ) (A : ℝ) :
      ((axR k).metric 0).ball (aEf.sequence.flow k).base A =
        (e k) ⁻¹' (((O k).metric 0).ball (p k) A) := by
    ext x
    change ((axR k).metric 0).edist (aEf.sequence.flow k).base x < ENNReal.ofReal A ↔ _
    rw [bY.jyB, eWY]
    rfl
  have yRj (A : ℝ) (hA : 0 < A) : ∀ᶠ k : ℕ in atTop,
      Qf (closure (((a63 k).metric 0).ball (aEf.sequence.flow k).base A)) := by
    filter_upwards [iDq A hA] with k hk
    change IsCompact (closure (((axR k).metric 0).ball (aEf.sequence.flow k).base A))
    rw [hball]
    change IsCompact (closure ((e k).toHomeomorph ⁻¹' (((O k).metric 0).ball (p k) A)))
    rw [← (e k).toHomeomorph.preimage_closure]
    exact (e k).toHomeomorph.isCompact_preimage.mpr hk
  have hzero : (0 : ℝ) ∈ Ioo (-theta / 2) (theta / 2) := by
    constructor <;> dsimp [theta, r] <;> linarith [lX]
  have hcomplete : G.f9.aio (G.m4.w9 0) := by
    change G.f9.aio (G.m4.flow.metric 0)
    rw [← p9J]
    exact p9K
  have yRk : ENNReal.ofReal r < T0 := by
    exact (ENNReal.ofReal_le_ofReal (by dsimp [r]; linarith [ct4])).trans_lt (hT 0).2
  have yRl : ∀ (q : G.f9.carrier) (m : ℕ)
      (K : Set (ℝ × Qa ℝ (Fin 3))), Qf K →
      K ⊆ {s : ℝ | s < theta / 2 ∧ ENNReal.ofReal (theta / 2 - s) < T0} ×ˢ
        (extChartAt (𝓡 3) q).target →
      Qu
        (fun k => iteratedFDeriv ℝ m
          (fun z : ℝ × Qa ℝ (Fin 3) =>
            ((aEf.sequence.flow (G.subsequence k)).flow.metric z.1).c7
              ((fun y => ((G.embedding k).toFun (0, y)).2) ∘
                (extChartAt (𝓡 3) q).symm) z.2))
        (iteratedFDeriv ℝ m
          (fun z : ℝ × Qa ℝ (Fin 3) =>
            (dEV.metric z.1).c7
              (extChartAt (𝓡 3) q).symm z.2)) atTop K := by
    intro q m K hK hKJ
    have h := yRg q m K hK hKJ
    simpa only [mgY] using h
  obtain ⟨F, edU, j0S⟩ := yQO
    axL bPi bJI (T := theta) (bcO := a9s 0) (tau := r) (B := B 0)
    (T0 := T0) (by dsimp [r]; linarith [lX])
    (by dsimp [r]; linarith [lX]) a4a ct4 yRk
    G hcomplete dEV p9J yRl a63 yRh yRi yRj
  have jGU : ∀ A : ℝ, 0 < A → ENNReal.ofReal A < T0 →
      ∀ᶠ k : ℕ in atTop, Icc (-A) 0 ⊆ Icc (-(a9s k)) 0 := by
    intro A hA hAT
    exact aV7 (-(-A)) (by simpa only [neg_neg] using hAT) |>.mono
      (fun k hk t ht => ⟨by linarith [hk, ht.1], ht.2⟩)
  have abH (k : ℕ) (t : ℝ) (ht : t ∈ Icc (-(a9s k)) 0)
      (x : (aEf.sequence.carrier k).carrier) :
      ((axR k).connection t).agn x ≤
        1 / ((k : ℝ) + 1) := by
    let Jk : mO := {
      domain := Icc (-(a9s k)) 0
      ordConnected := ordConnected_Icc
      nontrivial := hne (a9s k) (aIi k) }
    have hid := adY.ddj
      ((axR k).connection t) ((O k).connection t) isOpen_univ
      (e k).contMDiff.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ x)
    rw [hid, Cylinder.mfZ
      (J := Jk) (E k).embedding (O k) (hO k) t ht (e k x)]
    apply (div_le_iff₀ (S.aez (sigma k))).mpr
    exact (E k).bA1 t ht (e k x).val (e k x).property
  let psi (k : ℕ) (x : G.f9.carrier) :=
    ((G.embedding k).toFun (0, x)).2
  have aDz (t : ℝ) (ht : t ∈ acV T0)
      (x : G.f9.carrier) :
      Tendsto (fun k => ((axR (G.subsequence k)).connection t).agn
        (psi k x)) atTop (𝓝 0) := by
    have hmem : ∀ᶠ k : ℕ in atTop,
        t ∈ Icc (-(a9s (G.subsequence k))) 0 := by
      have hc := mgX ({t} : Set ℝ) isCompact_singleton
        (singleton_subset_iff.mpr ht)
      filter_upwards [G.ahP.tendsto_atTop.eventually hc] with k hk
      exact hk (mem_singleton t)
    apply squeeze_zero' (Eventually.of_forall (fun k => le_max_right _ _))
      (hmem.mono fun k hk => abH (G.subsequence k) t hk (psi k x))
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp
      G.ahP.tendsto_atTop
  have a0E := yQ8 bFE
    ⟨by linarith [lX], by linarith [lX]⟩
    G axR jGU F j0S aDz
  have yRm : ∀ A : ℝ, 0 < A → ENNReal.ofReal A < T0 →
      ∃ K : ℝ, ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (-A) 0,
        ∀ x : (aEf.sequence.carrier k).carrier,
          ((axR k).connection t).iQ x ≤ K := by
    intro A hA hAT
    obtain ⟨j, hj⟩ := (aV7 A hAT).exists
    refine ⟨B j, ?_⟩
    filter_upwards [eventually_ge_atTop j] with k hk t ht x
    have hAj : A ≤ a9s j := hj.le
    exact iDw j k hk t (⟨(neg_le_neg hAj).trans ht.1, ht.2⟩) x
  have hrpos : 0 < r := by dsimp [r]; linarith [lX]
  have yRn : (-r : ℝ) ∈ acV T0 := by
    refine ⟨neg_nonpos.mpr hrpos.le, ?_⟩
    have bxh : r ≤ a9s 0 := by dsimp [r]; linarith [ct4]
    simpa only [neg_neg] using (ENNReal.ofReal_le_ofReal bxh).trans_lt (hT 0).2
  let L0 : akC.{0} (acV T0) :=
    yQZ G axR F (by linarith [hrpos]) yRn
      (by
        have heq := edU (show (-r : ℝ) ∈ {t : ℝ | t < 0 ∧
          ENNReal.ofReal (-t) < T0} by
          refine ⟨by linarith [hrpos], ?_⟩
          have bxh : r ≤ a9s 0 := by dsimp [r]; linarith [ct4]
          simpa only [neg_neg] using (ENNReal.ofReal_le_ofReal bxh).trans_lt (hT 0).2)
        rw [heq]
        convert p9K using 1; dsimp [r]; ring)
      yRm (Eventually.of_forall aiA) a0E
  let L := ber.{u} L0
  let a (k : ℕ) : G.f9.carrier → U (G.subsequence k) :=
    e (G.subsequence k) ∘ psi k
  have aad (k : ℕ) : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (psi k) (G.exhaustion k) :=
    Poincare.emz (G.ae9 k)
      (fun x hx => ((G.embedding k).aVQ
        (G.ae9 k) hzero hx).contMDiffWithinAt)
      (fun x hx => (G.embedding k).dcy
        (G.ae9 k) hzero hx)
  have ha (k : ℕ) : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (a k) (G.exhaustion k) := by
    intro x
    exact (aad k x).comp (𝓡 3) (U (G.subsequence k))
      ((e (G.subsequence k)).isLocalDiffeomorph (psi k x.val))
  have hemb (k : ℕ) : Topology.IsOpenEmbedding
      (fun x : G.exhaustion k => a k x.val) :=
    (e (G.subsequence k)).toHomeomorph.isOpenEmbedding.comp
      ((G.embedding k).baT (G.ae9 k) hzero).isOpenEmbedding_restrict
  let out (k : ℕ) := p9h L0 (U (G.subsequence k))
    (E (G.subsequence k)).embedding (G.exhaustion k) (G.ae9 k)
    (a k) (hemb k) (ha k)
  let home : L.carrier.carrier ≃ₜ G.f9.carrier := Homeomorph.ulift
  let X : ix4 L := {
    space := fun k => home ⁻¹' G.exhaustion k
    ak0 := fun k => (G.ae9 k).preimage home.continuous
    l2f := fun k => home.isConnected_preimage.mpr (G.bhm k)
    fYF := by
      intro k
      rw [← home.preimage_closure]
      exact home.isCompact_preimage.mpr (G.aWt k)
    avu := fun _ _ hij _ hx => G.auQ hij hx
    bDj := by
      apply subset_antisymm (subset_univ _)
      intro x _
      have hx : home x ∈ ⋃ k, G.exhaustion k := by rw [G.aR6]; trivial
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨k, hk⟩
    aKG := G.a1H
    time := fun k => a9s (G.subsequence k)
    af7 := fun k => aIi _
    p7y := fun i j hij => ccm.monotone
      (G.ahP.monotone hij)
    afN := fun k t ht =>
      ⟨ht.2, by
        have hT' : ENNReal.ofReal (- -a9s (G.subsequence k)) < T0 := by
          simpa only [neg_neg] using (hT (G.subsequence k)).2
        exact (ENNReal.ofReal_le_ofReal (neg_le_neg ht.1)).trans_lt hT'⟩
    bJr := fun I hI hIJ =>
      (G.ahP.tendsto_atTop.eventually (mgX I hI hIJ)).mono
        (fun k hk => hk) }
  have hbase (k : ℕ) : a k G.m4.base = p (G.subsequence k) := by
    have hb := congrArg Prod.snd (G.ay7 k)
    change psi k G.m4.base = (aEf.sequence.flow (G.subsequence k)).base at hb
    dsimp only [a, Function.comp_apply]
    rw [hb, eWY]
  refine ⟨{
    limit := L
    subsequence := sigma ∘ G.subsequence
    ahP := oO.comp G.ahP
    exhaustion := X
    embedding := out
    ay7 := ?_
    ebA := ?_
    aWC := ?_ }⟩
  · intro k h0
    change (E (G.subsequence k)).embedding.aaF 0 _ (a k G.m4.base).val = _
    rw [hbase]
    exact (E (G.subsequence k)).aL2 _ (p (G.subsequence k)).val
      (p (G.subsequence k)).property
  · intro A hA
    let Cb : ℝ := (3 : ℝ) ^ 3 * max (B 0) 1
    let R : ℝ := Real.exp (Cb * a9s 0) * A
    have hCb : 0 ≤ Cb := mul_nonneg (by positivity)
      (zero_le_one.trans (le_max_right (B 0) 1))
    have hR : 0 < R := mul_pos (Real.exp_pos _) hA
    have m5 (i : ℕ) (t : ℝ) (ht : t ∈ Icc (-(a9s 0)) 0)
        (x : (aEf.sequence.carrier i).carrier) (w : Qh (𝓡 3) x) :
        |((axR i).connection t).e4 x w w| ≤
          Cb * ((axR i).metric t).inner x w w := by
      have hQ : 0 ≤ ((axR i).metric t).inner x w w := by
        by_cases hw : w = 0
        · subst w; simp
        · exact (((axR i).metric t).pos x w hw).le
      have hnorm := ((axR i).connection t).bxt x w
      have hdim : Module.finrank ℝ (Qh (𝓡 3) x) = 3 := finrank_euclideanSpace_fin
      simp only [Fintype.card_fin, hdim] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((iDw 0 i (Nat.zero_le i) t ht x).trans
          (le_max_left (B 0) 1)) (by positivity)) hQ)
    have hgrowth : ∀ᶠ k : ℕ in atTop, A < W (G.subsequence k) := by
      obtain ⟨N, hN⟩ := exists_nat_ge A
      filter_upwards [G.ahP.tendsto_atTop.eventually
        (eventually_ge_atTop N)] with k hk
      have hNk : (N : ℝ) ≤ (G.subsequence k : ℝ) := by exact_mod_cast hk
      dsimp [W]
      linarith
    have hcover := G.evg hzero hzero hcomplete
      hR (show (1 : ℝ) < 2 by norm_num)
    have hclosed : Qf (closure ((G.m4.w9 0).ball
        G.m4.base (2 * R))) :=
      (G.m4.w9 0).aLd hcomplete
        G.m4.base (2 * R)
    obtain ⟨N, hN⟩ := G.aoZ hclosed
    filter_upwards [hgrowth, hcover, eventually_ge_atTop N] with k hk hcover hkN x hx
    have aRG : (gbar (sigma (G.subsequence k))).ball
        (S.base (sigma (G.subsequence k))).2 A ⊆ U (G.subsequence k) := by
      intro y hy
      change y ∈ S.aj2 (sigma (G.subsequence k)) (W (G.subsequence k))
      rw [← c3A]
      exact hy.trans_le (ENNReal.ofReal_le_ofReal hk.le)
    have iDr : x ∈ (gbar (sigma (G.subsequence k))).ball
        (S.base (sigma (G.subsequence k))).2 A := by
      rwa [c3A]
    let xu : U (G.subsequence k) := ⟨x, aRG iDr⟩
    have hxu : xu ∈
        ((O (G.subsequence k)).metric 0).ball (p (G.subsequence k)) A := by
      rw [j0I (gbar (sigma (G.subsequence k)))
        (U (G.subsequence k)) ((O (G.subsequence k)).metric 0)
        (eyU (G.subsequence k)) (p (G.subsequence k)) aRG]
      exact iDr
    let z := (e (G.subsequence k)).symm xu
    have hz : z ∈ ((axR (G.subsequence k)).metric 0).ball
        (aEf.sequence.flow (G.subsequence k)).base A := by
      rw [hball]
      change e (G.subsequence k) ((e (G.subsequence k)).symm xu) ∈
        ((O (G.subsequence k)).metric 0).ball (p (G.subsequence k)) A
      rw [Diffeomorph.apply_symm_apply]
      exact hxu
    have mgG : (0 : ℝ) ∈ Icc (-(a9s 0)) 0 :=
      ⟨by linarith [aIi 0], le_rfl⟩
    have mgZ : r ≤ a9s 0 := by dsimp [r]; linarith [ct4]
    have afpa : r ≤ a9s (G.subsequence k) :=
      mgZ.trans (ccm.monotone (Nat.zero_le (G.subsequence k)))
    have mgH : -r ∈ Icc (-(a9s 0)) 0 := by
      exact ⟨neg_le_neg mgZ, by linarith [hrpos]⟩
    have hcmp := (axR (G.subsequence k)).d7o
      (convex_Icc (-(a9s 0)) 0) (cQ (G.subsequence k))
      (aEf.sequence.flow (G.subsequence k)).base A Cb mgG mgH
      (fun t ht y _ w => m5 (G.subsequence k) t ht y w)
    have bWB : |(-r) - (0 : ℝ)| ≤ a9s 0 := by
      rw [sub_zero, abs_of_neg (by linarith [hrpos])]
      simpa only [neg_neg] using mgZ
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left bWB hCb)
    have iDs : z ∈ ((axR (G.subsequence k)).metric (-r)).ball
        (aEf.sequence.flow (G.subsequence k)).base R :=
      by
        change ((axR (G.subsequence k)).metric (-r)).edist
          (aEf.sequence.flow (G.subsequence k)).base z < ENNReal.ofReal R
        simpa only [R, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
          using (hcmp hz).trans_le (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hexp hA.le))
    have href : (axR (G.subsequence k)).metric (-r) =
        (aEf.sequence.flow (G.subsequence k)).flow.metric 0 := by
      rw [p9L]
      congr 1
      ring
    rw [href] at iDs
    obtain ⟨y, hy, hpy⟩ := hcover iDs
    have hay : a k y = xu := by
      change e (G.subsequence k) (psi k y) = xu
      change psi k y = z at hpy
      rw [hpy]
      exact (e (G.subsequence k)).apply_symm_apply xu
    refine ⟨ULift.up y, G.auQ hkN (hN (subset_closure hy)),
      ⟨by linarith [aIi (G.subsequence k)], le_rfl⟩, ?_⟩
    change (E (G.subsequence k)).embedding.aaF 0 _ (a k y).val = _
    rw [hay]
    exact (E (G.subsequence k)).aL2 _ xu.val xu.property
  · dsimp only
    intro q j r K hK dnV eps oQ
    rcases q with ⟨q⟩
    let V := Qa ℝ (Fin 3)
    let : Qk (V →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let : Qk (V →L[ℝ] V →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let Z := ℝ × V
    let Bilin := V →L[ℝ] V →L[ℝ] ℝ
    let c := extChartAt (𝓡 3) q
    let Q := acV T0 ×ˢ c.target
    let f : ℕ → Z → Bilin := fun k z =>
      ((axR (G.subsequence k)).metric z.1).c7
        (psi k ∘ c.symm) z.2
    let g : Z → Bilin := fun z =>
      (F.metric z.1).c7 c.symm z.2
    have hKQ : K ⊆ Q := by
      intro z hz
      have ht := (dnV hz).1
      change z ∈ aXr (ber.{u} L0) (ULift.up q) at ht
      rw [iDt] at ht
      exact ht
    have agz (z : Z) (hz : z ∈ K) : c.symm z.2 ∈ G.exhaustion j :=
      (dnV hz).2
    let I : Set ℝ := {t : ℝ | ENNReal.ofReal (-t) < T0}
    have hI : IsOpen I :=
      isOpen_Iio.preimage (ENNReal.continuous_ofReal.comp continuous_neg)
    have hJ : acV T0 = I ∩ Iic 0 := by
      ext t
      exact and_comm
    have yRo : UniqueDiffOn ℝ (acV T0) := by
      rw [hJ]
      simpa only [inter_comm] using (uniqueDiffOn_Iic (0 : ℝ)).inter hI
    have hQ : UniqueDiffOn ℝ Q :=
      yRo.prod (isOpen_extChartAt_target (I := 𝓡 3) q).uniqueDiffOn
    have lC (y : V) (hy : y ∈ c.target) :
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm y :=
      (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hy).contMDiffAt
        (extChartAt_target_mem_nhds' hy)
    have bMF : Prod.fst '' K ⊆ acV T0 := by
      rintro t ⟨z, hz, rfl⟩
      exact (hKQ hz).1
    have p9M : Qf (Prod.fst '' K) :=
      hK.image continuous_fst
    have yRp : ∀ᶠ k : ℕ in atTop, ∀ z ∈ K,
        z.1 ∈ Icc (-(a9s (G.subsequence k))) 0 := by
      have htail := mgX (Prod.fst '' K) p9M bMF
      filter_upwards [G.ahP.tendsto_atTop.eventually htail] with k hk z hz
      exact hk (mem_image_of_mem Prod.fst hz)
    have p9N : ∀ᶠ k : ℕ in atTop, ∀ z ∈ K,
        z.1 ∈ Ioi (-(a9s (G.subsequence k))) := by
      by_cases hKne : K.Nonempty
      · have yRq : (Prod.fst '' K).Nonempty := hKne.image Prod.fst
        obtain ⟨a₀, ha₀, ha⟩ := p9M.exists_isLeast yRq
        have haT : ENNReal.ofReal (-a₀) < T0 := (bMF ha₀).2
        filter_upwards [G.ahP.tendsto_atTop.eventually
          (aV7 (-a₀) haT)] with k hk z hz
        have hza : a₀ ≤ z.1 := ha (mem_image_of_mem Prod.fst hz)
        have hneg : -a9s (G.subsequence k) < a₀ := by linarith
        exact hneg.trans_le hza
      · exact Eventually.of_forall (fun _ z hz => False.elim (hKne ⟨z, hz⟩))
    have hsource : ∀ᶠ k : ℕ in atTop, ∀ z ∈ K,
        ContDiffWithinAt ℝ ∞ (f k) Q z := by
      filter_upwards [p9N, eventually_ge_atTop j] with k htk hj z hz
      have hzt : z.1 ∈ Icc (-(a9s (G.subsequence k))) 0 :=
        ⟨(htk z hz).le, (hKQ hz).1.1⟩
      have hmap := (G.embedding k).aVQ
        (G.ae9 k) hzero
        (G.auQ hj (agz z hz))
      have hlocal :=
        ((axR (G.subsequence k)).smooth.gDJ
          (hmap.comp z.2 (lC z.2 (hKQ hz).2)) hzt)
      have hstrict :
          Ioo (-(a9s (G.subsequence k))) 1 ×ˢ (Set.univ : Set V) ∈ 𝓝 z := by
        apply IsOpen.mem_nhds
        · exact isOpen_Ioo.prod isOpen_univ
        · exact ⟨⟨htk z hz, by linarith [(hKQ hz).1.1]⟩, mem_univ _⟩
      have yRr :
          Icc (-(a9s (G.subsequence k))) 0 ×ˢ (Set.univ : Set V) ∈ 𝓝[Q] z := by
        apply Filter.mem_of_superset
          (inter_mem (mem_nhdsWithin_of_mem_nhds hstrict) self_mem_nhdsWithin)
        intro y hy
        exact ⟨⟨le_of_lt hy.1.1.1, hy.2.1.1⟩, mem_univ _⟩
      exact hlocal.mono_of_mem_nhdsWithin yRr
    have abE (z : Z) (hz : z ∈ K) :
        ContDiffWithinAt ℝ ∞ g Q z :=
      (F.smooth.gDJ
        (lC z.2 (hKQ hz).2) (hKQ hz).1).mono
          (prod_mono subset_rfl (subset_univ _))
    have hscalar (aa bb : Fin 3) : Qu
        (fun k => iteratedFDerivWithin ℝ r
          (fun z => f k z (EuclideanSpace.basisFun (Fin 3) ℝ aa)
            (EuclideanSpace.basisFun (Fin 3) ℝ bb)) Q)
        (iteratedFDerivWithin ℝ r
          (L0.carrier.ahT q
            (fun t x v w => (L0.flow.metric t).inner x v w) aa bb) Q) atTop K := by
      let Eval : Bilin →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ bb)).comp
          (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ)
            (EuclideanSpace.basisFun (Fin 3) ℝ aa))
      let mgI := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin r => Z) Bilin ℝ Eval
      have bJa : Qu
          (fun k => iteratedFDerivWithin ℝ r (f k) Q)
          (iteratedFDerivWithin ℝ r g Q) atTop K := by
        simpa [f, psi, a63, c, Q, g,
          Poincare.Geometry.bY.ad8.asr] using j0S q r K hK hKQ
      have heval := mgI.uniformContinuous.comp_tendstoUniformlyOn bJa
      change TendstoUniformlyOn
        (fun k => iteratedFDerivWithin ℝ r (Eval ∘ f k) Q)
        (iteratedFDerivWithin ℝ r (Eval ∘ g) Q) atTop K
      have hr : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω) :=
        WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤)
      refine (heval.congr ?_).congr_right ?_
      · filter_upwards [hsource] with k hk z hz
        exact (Eval.iteratedFDerivWithin_comp_left (hk z hz) hQ (hKQ hz) hr).symm
      · intro z hz
        exact (Eval.iteratedFDerivWithin_comp_left (abE z hz) hQ (hKQ hz) hr).symm
    have htail : ∀ᶠ k : ℕ in atTop, ∀ aa bb : Fin 3, ∀ z ∈ K,
        ‖iteratedFDerivWithin ℝ r
            (fun z => f k z (EuclideanSpace.basisFun (Fin 3) ℝ aa)
              (EuclideanSpace.basisFun (Fin 3) ℝ bb)) Q z -
          iteratedFDerivWithin ℝ r
            (L0.carrier.ahT q
              (fun t x v w => (L0.flow.metric t).inner x v w) aa bb) Q z‖ < eps := by
      apply eventually_all.mpr
      intro aa
      apply eventually_all.mpr
      intro bb
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hscalar aa bb)) eps oQ] with k hk z hz
      have hdist := hk z hz
      rw [dist_comm, dist_eq_norm] at hdist
      exact hdist
    obtain ⟨N, hN⟩ := eventually_atTop.mp htail
    obtain ⟨Nt, hNt⟩ := eventually_atTop.mp yRp
    obtain ⟨Ns, hNs⟩ := eventually_atTop.mp p9N
    refine ⟨max (max (max j N) Nt) Ns,
      (le_max_left j N).trans
        ((le_max_left (max j N) Nt).trans (le_max_left (max (max j N) Nt) Ns)), ?_⟩
    intro k hk
    have o9 : max (max j N) Nt ≤ k := (le_max_left _ _).trans hk
    have p9O : max j N ≤ k := (le_max_left _ _).trans o9
    have hjk : j ≤ k := (le_max_left _ _).trans p9O
    have hNk : N ≤ k := (le_max_right _ _).trans p9O
    have p9P : Nt ≤ k := (le_max_right _ _).trans o9
    have yRs : Ns ≤ k := (le_max_right _ _).trans hk
    refine ⟨?_, ?_⟩
    · intro z hz
      have hdom : z ∈ aXr (ber.{u} L0) (ULift.up q) := by
        rw [iDt]
        exact hKQ hz
      exact ⟨hNt k p9P z hz, hdom.2⟩
    · intro aa bb z hz
      have hxs : c.symm z.2 ∈ G.exhaustion k :=
        G.auQ hjk (agz z hz)
      have jMO : z.1 ∈ Icc (-(a9s (G.subsequence k))) 0 :=
        hNt k p9P z hz
      have iDu := p9k
        L0 (U (G.subsequence k)) (E (G.subsequence k)).embedding
        (O (G.subsequence k))
        (fun t ht x v w => hO (G.subsequence k) t ht x v w)
        (G.ae9 k) (a k) (ha k).contMDiffOn (out k)
        (fun _ _ _ => rfl) q aa bb r z
        ⟨jMO, (hKQ hz).2⟩ hxs
      have fUj := p9l.{u}
        L0 q aa bb r z (hKQ hz)
      have hcoeff :
          (fun y : Z => f k y (EuclideanSpace.basisFun (Fin 3) ℝ aa)
            (EuclideanSpace.basisFun (Fin 3) ℝ bb)) =
          (fun y : Z => ((O (G.subsequence k)).metric y.1).c7
            (a k ∘ c.symm) y.2 (EuclideanSpace.basisFun (Fin 3) ℝ aa)
              (EuclideanSpace.basisFun (Fin 3) ℝ bb)) := by
        funext y
        have hc := ((O (G.subsequence k)).metric y.1).nZz
          (e (G.subsequence k)) (psi k ∘ c.symm)
        rw [RiemannianMetric.gn3,
          RiemannianMetric.gn3] at hc
        exact congrArg (fun b => b y.2 (EuclideanSpace.basisFun (Fin 3) ℝ aa)
          (EuclideanSpace.basisFun (Fin 3) ℝ bb)) hc
      have hset :
          Icc (-(a9s (G.subsequence k))) 0 ×ˢ c.target =ᶠ[𝓝 z] Q := by
        have hopen : IsOpen
            (Ioo (-(a9s (G.subsequence k))) 1 ×ˢ (Set.univ : Set V)) :=
          isOpen_Ioo.prod isOpen_univ
        have fLZ : z ∈ Ioo (-(a9s (G.subsequence k))) 1 ×ˢ
            (Set.univ : Set V) := by
          exact ⟨⟨hNs k yRs z hz, by linarith [(hKQ hz).1.1]⟩, mem_univ _⟩
        filter_upwards [hopen.mem_nhds fLZ] with y hy
        apply propext
        constructor
        · intro hyC
          have bTc : -y.1 ≤ a9s (G.subsequence k) := by
            linarith [hyC.1.1]
          have hyT : ENNReal.ofReal (-y.1) < T0 :=
            (ENNReal.ofReal_le_ofReal bTc).trans_lt (hT (G.subsequence k)).2
          exact ⟨⟨hyC.1.2, hyT⟩, hyC.2⟩
        · intro hyQ
          exact ⟨⟨le_of_lt hy.1.1, hyQ.1.1⟩, hyQ.2⟩
      rw [iDu, fUj, ← hcoeff]
      rw [iteratedFDerivWithin_congr_set hset r]
      exact hN k hNk aa bb z hz
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter Metric PoincareMT.adN
open scoped Manifold ContDiff Bundle Topology
universe u v w
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space d5.abd
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
structure yPO
    {S : aew.{u}} {T tau : ℝ}
    (G : ab9 S (Ioc (-T) 0))
    (a3m : TopologicalSpace.Opens G.limit.carrier.carrier)
    (P : ℕ → bY 3 a3m (Icc (-tau) 0))
    (K : Set G.limit.carrier.carrier) where
  domain : TopologicalSpace.Opens G.limit.carrier.carrier
  contains : K ⊆ domain
  subset : (domain : Set G.limit.carrier.carrier) ⊆ a3m
  flow : bY 3 domain (Icc (-tau) 0)
  p9m : ∀ t ∈ Ioc (-T) 0, ∀ (x : domain)
    (v w : Qh (𝓡 3) x),
    (flow.metric t).inner x v w = (G.limit.flow.metric t).inner x.val
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : domain → G.limit.carrier.carrier) x v)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : domain → G.limit.carrier.carrier) x w)
  nonnegative : ∀ t ∈ Icc (-tau) 0, ∀ x : domain,
    (flow.connection t).aaO x
  subsequence : ℕ → ℕ
  ahP : Qz subsequence
  aNW : ℕ → Set (Qa ℝ (Fin 3))
  aNW_open : ∀ i, IsOpen (aNW i)
  aNW_nonempty : ∀ i, Nonempty (aNW i)
  j05 : ∀ i, aNW i → a3m
  yPP : ∀ i,
    letI := (aNW_open i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    Ql (𝓡 3) (𝓡 3) ∞ (j05 i)
  mgJ : ∀ i, letI := aNW_nonempty i
    nF.cge P (aNW i) (aNW_open i)
      (fun _ => j05 i)
  yPQ : ∀ i, (mgJ i).subsequence = subsequence
  f1b : ∀ i, aNW i → domain
  yPR : ∀ i,
    letI := (aNW_open i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    Ql (𝓡 3) (𝓡 3) ∞ (f1b i)
  yPS : ∀ x : domain, ∃ i y, f1b i y = x
  bxG : ∀ i x, (j05 i x).val = (f1b i x).val
  yPT : ∀ i,
    letI := (aNW_open i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aNW_open i).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ t ∈ Icc (-tau) 0, ∀ (x : aNW i) (v w : Qh (𝓡 3) x),
      ((mgJ i).flow.metric t).inner x v w =
        (flow.metric t).inner (f1b i x)
          (mfderiv (𝓡 3) (𝓡 3) (f1b i) x v)
          (mfderiv (𝓡 3) (𝓡 3) (f1b i) x w)
private theorem j06
    {X : Type v} {Z : Type w} [Qb X] [Qb Z]
    [Qc (Qa ℝ (Fin 3)) X]
    [Qc (Qa ℝ (Fin 3)) Z]
    (U : TopologicalSpace.Opens Z) (e : X → U)
    (he : Ql (𝓡 3) (𝓡 3) ∞ ((Subtype.val : U → Z) ∘ e)) :
    Ql (𝓡 3) (𝓡 3) ∞ e := by
  have hU := Poincare.auM (𝓡 3) U
  intro x
  have hix := hU (e x)
  apply ((he x).comp (𝓡 3) U hix.localInverse_isLocalDiffeomorphAt).congr_of_eventuallyEq
  filter_upwards [(he x).contMDiffAt.continuousAt.preimage_mem_nhds
    (hix.localInverse.open_source.mem_nhds hix.localInverse_mem_source)] with y hy
  exact Subtype.ext (hix.localInverse_right_inv hy).symm
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3600000 in
theorem yPU
    {S : aew.{u}} {T tau : ℝ} (hT : 0 < T)
    (b2c : T < tau)
    (G : ab9 S (Ioc (-T) 0))
    (a3m : TopologicalSpace.Opens G.limit.carrier.carrier) (N : ℕ)
    (P : ℕ → bY 3 a3m (Icc (-tau) 0))
    (agz : ∀ k, (a3m : Set G.limit.carrier.carrier) ⊆
      G.exhaustion.space (k + N))
    (d7 : ∀ k s (_hs : s ∈ Icc (-tau) 0)
        (hsG : s ∈ Icc (-G.exhaustion.time (k + N)) 0)
        (x : a3m) (v w : Qh (𝓡 3) x),
      ((P k).metric s).inner x v w =
        (G.embedding (k + N)).abL s hsG x.val
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : a3m → G.limit.carrier.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : a3m → G.limit.carrier.carrier) x w))
    (kq : ∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ k t,
      t ∈ Icc (-tau) 0 → ∀ x : a3m,
        ((P k).connection t).aah m x ≤ D)
    (aDz : ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
      ∀ t ∈ Icc (-tau) 0, ∀ x : a3m,
        ((P k).connection t).agn x ≤ eta)
    (K : Set G.limit.carrier.carrier) (hK : Qf K) (hKne : K.Nonempty)
    (gLL : K ⊆ a3m) :
    Nonempty (yPO G a3m P K) := by
  classical
  let Euc := Qa ℝ (Fin 3)
  let : Qk (Euc →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qk (Euc →L[ℝ] Euc →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  have kB : 0 < tau := hT.trans b2c
  let J := Icc (-tau) 0
  have hzero : (0 : ℝ) ∈ J := ⟨by linarith, le_rfl⟩
  have hIoc : Ioc (-T) 0 ⊆ J := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨q, radius, _, lC, hcover⟩ :=
    hK.oRM hKne (𝓡 3) a3m.isOpen gLL
  let c (i : ℕ) := extChartAt (𝓡 3) (q i)
  let U (i : ℕ) := ball (c i (q i)) (2 * radius i)
  let C (i : ℕ) := closedBall (c i (q i)) (radius i)
  let V (i : ℕ) := ball (c i (q i)) (radius i)
  have hr (i : ℕ) : 0 < radius i := (lC i).2.1
  have hU (i : ℕ) : IsOpen (U i) := isOpen_ball
  have hV (i : ℕ) : IsOpen (V i) := isOpen_ball
  have a1D (i : ℕ) : Qf (C i) := isCompact_closedBall _ _
  have hVC (i : ℕ) : V i ⊆ C i := ball_subset_closedBall
  have hCU (i : ℕ) : C i ⊆ U i := by
    intro x hx
    change dist x (c i (q i)) ≤ radius i at hx
    change dist x (c i (q i)) < 2 * radius i
    linarith [hr i]
  have hVU (i : ℕ) : V i ⊆ U i := (hVC i).trans (hCU i)
  have cvC (i : ℕ) : U i ⊆ (c i).target :=
    fun _ hx => ((lC i).2.2 (ball_subset_closedBall hx)).1
  have b7a (i : ℕ) : ∀ x ∈ U i, (c i).symm x ∈ a3m :=
    fun _ hx => ((lC i).2.2 (ball_subset_closedBall hx)).2
  have bP9 (i : ℕ) : V i ⊆ (c i).target := (hVU i).trans (cvC i)
  let : ∀ i, Nonempty (U i) := fun i =>
    ⟨⟨c i (q i), mem_ball_self (mul_pos (by norm_num) (hr i))⟩⟩
  let : ∀ i, Nonempty (V i) := fun i => ⟨⟨c i (q i), mem_ball_self (hr i)⟩⟩
  let : ∀ i, Qc (Qa ℝ (Fin 3)) (U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qg (𝓡 3) ∞ (U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, Qc (Qa ℝ (Fin 3)) (V i) :=
    fun i => (hV i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qg (𝓡 3) ∞ (V i) :=
    fun i => (hV i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let d (i : ℕ) : PartialDiffeomorph (𝓡 3) (𝓡 3) G.limit.carrier.carrier
      (Qa ℝ (Fin 3)) ∞ := {
    toPartialEquiv := (chartAt (Qa ℝ (Fin 3)) (q i)).toPartialEquiv
    open_source := (chartAt (EuclideanSpace ℝ (Fin 3)) (q i)).open_source
    open_target := (chartAt (EuclideanSpace ℝ (Fin 3)) (q i)).open_target
    contMDiffOn_toFun := contMDiffOn_chart
    contMDiffOn_invFun := contMDiffOn_chart_symm }
  have cFU (i : ℕ) :
      ((d i).symm : Qa ℝ (Fin 3) → G.limit.carrier.carrier) = (c i).symm := by
    dsimp only [c]
    rw [extChartAt_coe_symm]
    rfl
  have bQl (i : ℕ) : (d i).target = (c i).target := by
    simp only [c, extChartAt_target, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, preimage_id, range_id, inter_univ]
    rfl
  have a6y (i : ℕ) {x : Qa ℝ (Fin 3)} (hx : x ∈ (c i).target) :
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (c i).symm x := by
    refine ⟨(d i).symm, ?_, ?_⟩
    · change x ∈ (d i).target
      rwa [bQl]
    · intro y _
      exact congrFun (cFU i).symm y
  let dGc (i : ℕ) : U i → a3m := fun x => ⟨(c i).symm x, b7a i x x.property⟩
  let e (i : ℕ) : V i → a3m :=
    fun x => ⟨(c i).symm x, b7a i x (hVU i x.property)⟩
  have f1c (i : ℕ) : Ql (𝓡 3) (𝓡 3) ∞ (dGc i) := by
    apply j06 a3m (dGc i)
    intro x
    exact (Poincare.bHw (𝓡 3) (U i) (hU i) ∞ x).comp
      (𝓡 3) G.limit.carrier.carrier (a6y i (cvC i x.property))
  have iDv (i : ℕ) : Ql (𝓡 3) (𝓡 3) ∞
      (fun x : V i => (c i).symm x.val) := by
    intro x
    exact (Poincare.bHw (𝓡 3) (V i) (hV i) ∞ x).comp
      (𝓡 3) G.limit.carrier.carrier (a6y i (bP9 i x.property))
  have he (i : ℕ) : Ql (𝓡 3) (𝓡 3) ∞ (e i) :=
    j06 a3m (e i) (iDv i)
  let psi (i : ℕ) := aeT (fun _ : Unit => U i) (fun _ => hU i)
    (i := ()) (dGc i)
  let param (i : ℕ) := aeT (fun _ : Unit => V i) (fun _ => hV i)
    (i := ()) (e i)
  have aad (i : ℕ) : Qx (𝓡 3) (𝓡 3) ∞ (psi i) (U i) :=
    caY (fun _ : Unit => U i) (fun _ => hU i)
      (i := ()) (f1c i).contMDiff
  have dek (i : ℕ) : ∀ x ∈ U i, (psi i x).val = (c i).symm x := by
    intro x hx
    change (psi i (⟨x, hx⟩ : U i)).val = _
    rw [show psi i (⟨x, hx⟩ : U i) = dGc i ⟨x, hx⟩ from
      a6H _ _ (i := ()) _ _]
  have mgK (i : ℕ) : ∀ x ∈ U i, (mfderiv (𝓡 3) (𝓡 3) (psi i) x).IsInvertible := by
    intro x hx
    have hd := cRn (fun _ : Unit => U i) (fun _ => hU i)
      (i := ()) (⟨x, hx⟩ : U i) ((f1c i).contMDiff ⟨x, hx⟩)
    rw [hd]
    exact ⟨(f1c i ⟨x, hx⟩).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have hmaps (i : ℕ) : EqOn (param i) (psi i) (V i) := by
    intro x hx
    calc
      param i x = e i ⟨x, hx⟩ := a6H
        (fun _ : Unit => V i) (fun _ => hV i) (i := ()) (e i) (⟨x, hx⟩ : V i)
      _ = dGc i ⟨x, hVU i hx⟩ := rfl
      _ = psi i x := (a6H
        (fun _ : Unit => U i) (fun _ => hU i) (i := ()) (dGc i)
          (⟨x, hVU i hx⟩ : U i)).symm
  have hcoeff (k : ℕ) (t : ℝ) (i : ℕ) :
      EqOn (((P k).metric t).c7 (param i))
        (((P k).metric t).c7 (psi i)) (V i) := by
    intro x hx
    have iJ : param i =ᶠ[𝓝 x] psi i := by
      filter_upwards [(hV i).mem_nhds hx] with y hy
      exact hmaps i hy
    ext v w
    change ((P k).metric t).inner (param i x)
        (mfderiv (𝓡 3) (𝓡 3) (param i) x v) (mfderiv (𝓡 3) (𝓡 3) (param i) x w) = _
    rw [iJ.self_of_nhds, iJ.mfderiv_eq]
    rfl
  have z4 (i : ℕ) := yO5 hT b2c G
    a3m N P agz d7 kq (q i) (U i) (hU i) (cvC i) (psi i)
      (aad i) (dek i) (mgK i)
  have hbounds (i : ℕ) := (z4 i).2.2 (C i) (a1D i) (hCU i)
  have hell (i : ℕ) : ∃ alpha : ℝ, 0 < alpha ∧ ∀ᶠ k : ℕ in atTop,
      ∀ t ∈ J, ∀ x ∈ V i, ∀ v,
        alpha * ‖v‖ ^ 2 ≤ ((P k).metric t).c7 (param i) x v v := by
    obtain ⟨alpha, beta, ha, _, hell, _⟩ := hbounds i
    refine ⟨alpha, ha, hell.mono ?_⟩
    intro k hk t ht x hx v
    rw [hcoeff k t i hx]
    exact (hk t ht x (hVC i hx) v).1
  have qO (i : ℕ) (K' : Set (ℝ × Qa ℝ (Fin 3)))
      (_hK' : Qf K') (cuz : K' ⊆ J ×ˢ V i) (m : ℕ) :
      ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, ∀ z ∈ K',
        ‖iteratedFDerivWithin ℝ m
          (fun z => ((P k).metric z.1).c7 (param i) z.2) (J ×ˢ V i) z‖ ≤ B := by
    obtain ⟨_, _, _, _, _, nQ⟩ := hbounds i
    obtain ⟨B, _, hB⟩ := nQ m
    refine ⟨B, hB.mono ?_⟩
    intro k hk z hz
    have heq : EqOn
        (fun z => ((P k).metric z.1).c7 (param i) z.2)
        (fun z => ((P k).metric z.1).c7 (psi i) z.2) (J ×ˢ V i) :=
      fun z hz => hcoeff k z.1 i hz.2
    rw [heq.iteratedFDerivWithin m (cuz hz),
      ← gxH
        (fun z => ((P k).metric z.1).c7 (psi i) z.2) m
        (hU i) (hV i) (hVU i (cuz hz).2) (cuz hz).2]
    exact hk z ⟨(cuz hz).1, hVC i (cuz hz).2⟩
  obtain ⟨sigma, oO, L, hL, hsign⟩ :=
    p7S kB P V hV
      (fun i => convex_ball _ _) (fun i _ => e i) (fun i _ => he i) hell qO aDz
  let eW6 := ⋃ i, (c i).symm '' V i
  have bvf : IsOpen eW6 := by
    apply isOpen_iUnion
    intro i
    rw [← cFU i]
    apply (d i).toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target (hV i)
    change V i ⊆ (d i).target
    rw [bQl]
    exact bP9 i
  let O : TopologicalSpace.Opens G.limit.carrier.carrier := ⟨eW6, bvf⟩
  have hKO : K ⊆ eW6 := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨i, c i x, hi.2, (c i).left_inv hi.1⟩
  have j07 : eW6 ⊆ a3m := by
    intro x hx
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx
    exact b7a i z (hVU i hz)
  let inc : O → a3m := fun x => ⟨x.val, j07 x.property⟩
  have hinc : Ql (𝓡 3) (𝓡 3) ∞ inc :=
    j06 a3m inc (Poincare.auM (𝓡 3) O)
  have gLM := Poincare.auM (𝓡 3) O
  let az9 (i : ℕ) : V i → O :=
    fun x => ⟨(c i).symm x, mem_iUnion.mpr ⟨i, x.val, x.property, rfl⟩⟩
  have edX (i : ℕ) : Ql (𝓡 3) (𝓡 3) ∞ (az9 i) :=
    j06 O (az9 i) (iDv i)
  have f1d (x : O) : ∃ i y, az9 i y = x := by
    obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.mp x.property
    exact ⟨i, ⟨z, hz⟩, Subtype.ext hzx⟩
  let gO (t : ℝ) := (G.limit.flow.metric t).atF
    (Subtype.val : O → G.limit.carrier.carrier) gLM
  let h (k : ℕ) (t : ℝ) := ((P (sigma k)).metric t).atF inc hinc
  have ifx (k : ℕ) (t : ℝ) (i : ℕ) (x : V i) (v w : Qh (𝓡 3) x) :
      (h k t).inner (az9 i x) (mfderiv (𝓡 3) (𝓡 3) (az9 i) x v)
        (mfderiv (𝓡 3) (𝓡 3) (az9 i) x w) =
      ((P (sigma k)).metric t).c7 (param i) x v w := by
    have hd := mfderiv_comp x ((hinc (az9 i x)).mdifferentiableAt (by simp))
      ((edX i x).mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) (e i) x =
      (mfderiv (𝓡 3) (𝓡 3) inc (az9 i x)).comp
        (mfderiv (𝓡 3) (𝓡 3) (az9 i) x) at hd
    have hp := cRn (fun _ : Unit => V i) (fun _ => hV i)
      (i := ()) x ((he i).contMDiff x)
    change ((P (sigma k)).metric t).inner (inc (az9 i x))
        (mfderiv (𝓡 3) (𝓡 3) inc (az9 i x)
          (mfderiv (𝓡 3) (𝓡 3) (az9 i) x v))
        (mfderiv (𝓡 3) (𝓡 3) inc (az9 i x)
          (mfderiv (𝓡 3) (𝓡 3) (az9 i) x w)) =
      ((P (sigma k)).metric t).inner (param i x)
        (mfderiv (𝓡 3) (𝓡 3) (param i) x v) (mfderiv (𝓡 3) (𝓡 3) (param i) x w)
    rw [show param i x = e i x from a6H _ _ (i := ()) _ _, hp]
    exact congrArg₂ (fun a b => ((P (sigma k)).metric t).inner (e i x) a b)
      (congrArg (fun A => A v) hd).symm (congrArg (fun A => A w) hd).symm
  have abE : ∀ t ∈ J, ∀ i (x : V i) (v w : Qh (𝓡 3) x),
      Tendsto (fun k => (h k t).inner (az9 i x)
        (mfderiv (𝓡 3) (𝓡 3) (az9 i) x v)
        (mfderiv (𝓡 3) (𝓡 3) (az9 i) x w)) atTop
          (𝓝 (((L i).flow.metric t).inner x v w)) := by
    intro t ht i x v w
    have hl := (L i).fgz kB (fun _ => he i) t ht x v w
    rw [hL i] at hl
    exact hl.congr' (Eventually.of_forall fun k => (ifx k t i x v w).symm)
  have p9o : ∀ t ∈ Ioc (-T) 0, ∀ i (x : V i) (v w : Qh (𝓡 3) x),
      ((L i).flow.metric t).inner x v w = (gO t).inner (az9 i x)
        (mfderiv (𝓡 3) (𝓡 3) (az9 i) x v)
        (mfderiv (𝓡 3) (𝓡 3) (az9 i) x w) := by
    intro t ht i x v w
    change Euc at v w
    have hpoint := ((z4 i).2.1 0 {(t, x.val)} isCompact_singleton
      (singleton_subset_iff.mpr ⟨ht, hVU i x.property⟩)).tendsto_at (mem_singleton _)
    have yPV := ((ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → Qa ℝ (Fin 3))).continuous.tendsto _).comp hpoint
    have href : Tendsto (fun k => ((P k).metric t).c7 (psi i) x.val)
        atTop (𝓝 ((G.limit.flow.metric t).c7 (c i).symm x.val)) := by
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using! yPV
    have mgL := ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (_ →L[ℝ] ℝ) v).continuous.tendsto _).comp
        (href.comp oO.tendsto_atTop))
    have hl := (L i).fgz kB (fun _ => he i) t (hIoc ht) x v w
    rw [hL i] at hl
    have mgM : Tendsto (fun k => ((P (sigma k)).metric t).c7
        (psi i) x v w) atTop (𝓝 (((L i).flow.metric t).inner x v w)) :=
      hl.congr' (Eventually.of_forall fun k => congrArg (fun Q => Q v w)
        (hcoeff (sigma k) t i x.property))
    apply (tendsto_nhds_unique mgM mgL).trans
    let pO := aeT (fun _ : Unit => V i) (fun _ => hV i)
      (i := ()) (az9 i)
    have hpO : Qx (𝓡 3) (𝓡 3) ∞ pO (V i) :=
      caY (fun _ : Unit => V i) (fun _ => hV i)
        (i := ()) (edX i).contMDiff
    have iJ : (Subtype.val : O → G.limit.carrier.carrier) ∘ pO =ᶠ[𝓝 x.val] (c i).symm := by
      filter_upwards [(hV i).mem_nhds x.property] with y hy
      change (pO (⟨y, hy⟩ : V i)).val = _
      rw [show pO (⟨y, hy⟩ : V i) = az9 i ⟨y, hy⟩ from
        a6H _ _ (i := ()) _ _]
    have hd := mfderiv_comp x.val ((gLM (pO x.val)).mdifferentiableAt (by simp))
      (((hpO x.val x.property).contMDiffAt ((hV i).mem_nhds x.property)).mdifferentiableAt
        (by simp))
    have hp := cRn (fun _ : Unit => V i) (fun _ => hV i)
      (i := ()) x ((edX i).contMDiff x)
    rw [iJ.mfderiv_eq, show pO x.val = az9 i x from
      a6H _ _ (i := ()) _ _, hp] at hd
    change (G.limit.flow.metric t).inner ((c i).symm x.val)
        (mfderiv (𝓡 3) (𝓡 3) (c i).symm x.val v)
        (mfderiv (𝓡 3) (𝓡 3) (c i).symm x.val w) =
      (G.limit.flow.metric t).inner (az9 i x).val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : O → G.limit.carrier.carrier) (az9 i x)
          (mfderiv (𝓡 3) (𝓡 3) (az9 i) x v))
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : O → G.limit.carrier.carrier) (az9 i x)
          (mfderiv (𝓡 3) (𝓡 3) (az9 i) x w))
    exact congrArg₂ (fun a b => (G.limit.flow.metric t).inner ((c i).symm x.val) a b)
      (congrArg (fun A => A v) hd) (congrArg (fun A => A w) hd)
  obtain ⟨FO, _, p9p, mgN⟩ := p7M
    0 hzero (gO 0) h (fun i => (L i).flow) az9 edX f1d abE
      (p9o 0 ⟨by linarith, le_rfl⟩) hsign
  have yPW : ∀ t ∈ Ioc (-T) 0, ∀ (x : O) (v w : Qh (𝓡 3) x),
      (FO.metric t).inner x v w = (gO t).inner x v w := by
    intro t ht x v w
    obtain ⟨i, y, rfl⟩ := f1d x
    let A := (edX i y).mfderivToContinuousLinearEquiv (by simp)
    obtain ⟨v', hv⟩ := A.surjective v
    obtain ⟨w', hw⟩ := A.surjective w
    change mfderiv (𝓡 3) (𝓡 3) (az9 i) y v' = v at hv
    change mfderiv (𝓡 3) (𝓡 3) (az9 i) y w' = w at hw
    rw [← hv, ← hw, ← p9p t (hIoc ht) i y v' w']
    exact p9o t ht i y v' w'
  exact ⟨{
    domain := O
    contains := hKO
    subset := j07
    flow := FO
    p9m := yPW
    nonnegative := mgN
    subsequence := sigma
    ahP := oO
    aNW := V
    aNW_open := hV
    aNW_nonempty := fun i => inferInstance
    j05 := e
    yPP := he
    mgJ := L
    yPQ := hL
    f1b := az9
    yPR := edX
    yPS := f1d
    bxG := fun _ _ => rfl
    yPT := fun i t ht x v w => p9p t ht i x v w }⟩
end PoincareMT.M30
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem yP5
    (hC : kD.{u})
    {S : aew.{u}} {J : Set ℝ}
    {epsilon aQJ kappa r0 mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r0 mu)
    (G : ab9 S J)
    {a b D : ℝ} (hab : a ≤ b) (hb : b ≤ 0)
    (hIJ : Icc a b ⊆ J) (hD : 4 ≤ D)
    (htime : 8 * H.awW * D * (b - a) ≤ 1)
    (x : G.limit.carrier.carrier)
    (z5 : (G.limit.flow.connection a).aF x < D) :
    (G.limit.flow.connection b).aF x ≤ 2 * D := by
  classical
  by_contra hbound
  have abo : 2 * D < (G.limit.flow.connection b).aF x :=
    lt_of_not_ge hbound
  let eta := min ((D - (G.limit.flow.connection a).aF x) / 2)
    (((G.limit.flow.connection b).aF x - 2 * D) / 2)
  have jh : 0 < eta := lt_min (half_pos (sub_pos.mpr z5))
    (half_pos (sub_pos.mpr abo))
  obtain ⟨k, hk⟩ := (iDo G isCompact_Icc hIJ
    (isCompact_singleton (x := x)) jh).exists
  let e := Cylinder.restrict (G.embedding k) hk.1 Subset.rfl
  let Q := S.scale (G.subsequence k)
  have hQ : 0 < Q := S.aez (G.subsequence k)
  let f : ℝ → ℝ := Cylinder.dF8 e x
  have hx : x ∈ G.exhaustion.space k := hk.2.1 (mem_singleton x)
  have atG (s : ℝ) : ∃ d : ℝ, s ∈ Icc a b →
      HasDerivWithinAt f d (Icc a b) s ∧
        (4 * Q ≤ f s → |d| ≤ H.awW / Q * f s ^ 2) := by
    by_cases hs : s ∈ Icc a b
    · obtain ⟨d, hd, apU⟩ := Cylinder.mfV hC H e
        hs (hs.2.trans hb) x hx
      exact ⟨d, fun _ => ⟨hd, apU⟩⟩
    · exact ⟨0, fun hs' => (hs hs').elim⟩
  choose d hd using atG
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hfa : f a ≤ D * Q := by
    have zL := (abs_lt.mp (hk.2.2 a haI (hk.1 haI) x (mem_singleton x))).2
    have fXY := min_le_left
      ((D - (G.limit.flow.connection a).aF x) / 2)
      (((G.limit.flow.connection b).aF x - 2 * D) / 2)
    apply (div_le_iff₀ hQ).mp
    dsimp only [f]
    rw [Cylinder.f04 e x haI]
    change (S.flow (G.subsequence k)).scalar
      ((G.embedding k).aaF a (hk.1 haI) x) / Q ≤ D
    dsimp only [eta] at zL
    dsimp only [Q]
    linarith
  have aI4 : 8 * (H.awW / Q) * (D * Q) * (b - a) ≤ 1 := by
    convert htime using 1
    field_simp [hQ.ne']
  have aNG : 0 < D := by linarith
  have hfb := iqD
    (div_pos H.bGd hQ) (mul_pos aNG hQ)
    (mul_le_mul_of_nonneg_right hD hQ.le)
    (fun s hs => (hd s hs).1.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).1.mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) hfa
    (fun s hs anG => (le_abs_self _).trans
      ((hd s (Ico_subset_Icc_self hs)).2 anG)) aI4 b hbI
  have j08 : f b / Q ≤ 2 * D := by
    apply (div_le_iff₀ hQ).mpr
    simpa only [mul_assoc] using hfb
  have zL := (abs_lt.mp (hk.2.2 b hbI (hk.1 hbI) x (mem_singleton x))).1
  have fXY := min_le_right
    ((D - (G.limit.flow.connection a).aF x) / 2)
    (((G.limit.flow.connection b).aF x - 2 * D) / 2)
  dsimp only [f] at j08
  rw [Cylinder.f04 e x hbI] at j08
  change (S.flow (G.subsequence k)).scalar
    ((G.embedding k).aaF b (hk.1 hbI) x) / Q ≤ 2 * D at j08
  dsimp only [eta] at zL
  dsimp only [Q] at j08
  linarith
theorem yPk
    (hC : kD.{u})
    {S : aew.{u}} {T : ℝ} (hT : 0 < T)
    {epsilon aQJ kappa r0 mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r0 mu)
    (G : ab9 S (Ioc (-T) 0))
    (f : ℝ → G.limit.carrier.carrier → ℝ)
    (hcont : ∀ x, Qd (fun t => f t x) (Icc (-T) 0))
    (heq : ∀ t ∈ Ioc (-T) 0, ∀ x,
      f t x = (G.limit.flow.connection t).aF x)
    {B : ℝ} (hleft : ∀ x, f (-T) x ≤ B) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ t ∈ Ioc (-T) 0, ∀ x,
      (G.limit.flow.connection t).aF x ≤ B' := by
  let D := max 4 (B + 1)
  have hD : 4 ≤ D := le_max_left _ _
  have aNG : 0 < D := by linarith
  have hBD : B < D := lt_of_lt_of_le (lt_add_one B) (le_max_right _ _)
  let delta := min (T / 2) (1 / (8 * H.awW * D))
  have hden : 0 < 8 * H.awW * D := by
    positivity [H.bGd]
  have hdelta : 0 < delta := lt_min (half_pos hT) (one_div_pos.mpr hden)
  have csb : delta ≤ T / 2 := min_le_left _ _
  have htime : 8 * H.awW * D * delta ≤ 1 := by
    have h := (le_div_iff₀ hden).mp
      (min_le_right (T / 2) (1 / (8 * H.awW * D)))
    simpa only [delta, mul_comm] using h
  have htail : Icc (-T + delta) 0 ⊆ Ioc (-T) 0 := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨K, hK, acn⟩ :=
    G.limit.c2X (Icc (-T + delta) 0)
      isCompact_Icc htail
  refine ⟨max (2 * D) (9 * K), (by positivity), ?_⟩
  intro t ht x
  by_cases iJ : t ≤ -T + delta
  · obtain ⟨r, hr, lZ⟩ := Metric.continuousWithinAt_iff.mp
      (hcont x (-T) ⟨le_rfl, by linarith⟩) (D - B) (sub_pos.mpr hBD)
    let step := min ((t + T) / 2) (r / 2)
    have hstep : 0 < step := lt_min (half_pos (by linarith [ht.1])) (half_pos hr)
    have afo5 : step ≤ (t + T) / 2 := min_le_left _ _
    have afo6 : step ≤ r / 2 := min_le_right _ _
    let a := -T + step
    have ha : -T < a := by dsimp only [a]; linarith
    have hat : a < t := by dsimp only [a]; linarith [ht.1]
    have haI : a ∈ Ioc (-T) 0 := ⟨ha, hat.le.trans ht.2⟩
    have hdist : dist a (-T) < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ha)]
      dsimp only [a]
      linarith
    have hfa : (G.limit.flow.connection a).aF x < D := by
      have hc := lZ ⟨ha.le, haI.2⟩ hdist
      rw [Real.dist_eq] at hc
      have j4 := (abs_lt.mp hc).2
      rw [← heq a haI x]
      linarith [hleft x]
    have hIJ : Icc a t ⊆ Ioc (-T) 0 := by
      intro s hs
      exact ⟨ha.trans_le hs.1, hs.2.trans ht.2⟩
    have uj : t - a ≤ delta := by linarith
    have aI4 : 8 * H.awW * D * (t - a) ≤ 1 :=
      (mul_le_mul_of_nonneg_left uj hden.le).trans htime
    exact (yP5 hC H G hat.le ht.2 hIJ hD aI4
      x hfa).trans (le_max_left _ _)
  · have yP6 : t ∈ Icc (-T + delta) 0 := ⟨le_of_lt (lt_of_not_ge iJ), ht.2⟩
    have hscalar := (le_abs_self _).trans
      (((G.limit.flow.connection t).bkD x).trans
        (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (acn t yP6 x)) (sq_nonneg (3 : ℝ))))
    norm_num only [Nat.cast_ofNat, sq] at hscalar
    exact hscalar.trans (le_max_right _ _)
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
theorem p8Y
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J)
    {A aHx kappa r0 B : ℝ} (hA : 0 < A)
    (aJO : ∀ᶠ n in atTop,
      Nonempty (bAW S n A aHx kappa r0))
    (t : ℝ) (ht : 0 < t) (j01 : t < aHx) (hI : Icc (-t) 0 ⊆ J)
    (hscalar : ∀ s ∈ Icc (-t) 0,
      ∀ x ∈ closure ((G.limit.flow.metric 0).ball G.limit.base (2 * A)),
        (G.limit.flow.connection s).aF x ≤ B) :
    ∀ᶠ k in atTop,
        ∃ e : bAW S (G.subsequence k) A aHx kappa r0,
          ∀ s (hs : s ∈ Icc (-t) 0)
            (x : ((S.flow (G.subsequence k)).slice
              (S.base (G.subsequence k)).1).carrier),
            x ∈ S.aj2 (G.subsequence k) A →
              (S.flow (G.subsequence k)).scalar
                ((bDy.bMU e
                  j01).aaF s hs x) ≤
                max 4 (B + 1) * S.scale (G.subsequence k) := by
  let g := G.limit.flow.metric 0
  let : MetricSpace G.limit.carrier.carrier := G.limit.carrier.aTE g
  let K := closure (g.ball G.limit.base (2 * A))
  have hK : Qf K := by
    apply IsCompact.of_isClosed_subset
      (g.aEl
        (G.limit.complete 0 G.limit.zero_mem) G.limit.base (2 * A)) isClosed_closure
    apply closure_minimal
      (fun x (hx : g.edist G.limit.base x < ENNReal.ofReal (2 * A)) => hx.le)
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  have iDi := G.ahP.tendsto_atTop.eventually aJO
  filter_upwards [yO1 G hA,
    iDo G isCompact_Icc hI hK zero_lt_one,
    iDi] with k w7 zL he
  obtain ⟨e⟩ := he
  refine ⟨e, ?_⟩
  intro s hs x hx
  obtain ⟨y, hy, hzero⟩ := w7.2 x hx
  have hyK : y ∈ K := subset_closure hy
  have h0 : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  have h0t : (0 : ℝ) ∈ Icc (-t) 0 := ⟨neg_nonpos.mpr ht.le, le_rfl⟩
  have nZ : (G.embedding k).aaF 0 h0 y =
      (bDy.bMU e j01).aaF 0 h0t x :=
    (hzero h0).trans
      (bDy.mfU e j01 h0t x hx).symm
  have hpoint := Cylinder.j0P (G.embedding k)
    (bDy.bMU e j01)
    ordConnected_Icc ordConnected_Icc (zL.2.1 hyK) hx h0 h0t nZ s (zL.1 hs) hs
  have yJ := (abs_lt.mp (zL.2.2 s hs (zL.1 hs) y hyK)).2
  have hbound := hscalar s hs y hyK
  have hQ := S.aez (G.subsequence k)
  rw [← hpoint]
  apply (div_le_iff₀ hQ).mp
  exact (show (S.flow (G.subsequence k)).scalar
      ((G.embedding k).aaF s (zL.1 hs) y) / S.scale (G.subsequence k) ≤
        B + 1 by linarith).trans (le_max_right _ _)
theorem p8W
    {S : aew.{u}} {T : ℝ}
    (G : ab9 S (Ioc (-T) 0))
    {A aHx kappa r0 B : ℝ} (hA : 0 < A) (bQj : T < aHx)
    (aJO : ∀ᶠ n in atTop,
      Nonempty (bAW S n A aHx kappa r0))
    (t : ℝ) (ht : 0 < t) (htT : t < T)
    (hscalar : ∀ s ∈ Icc (-t) 0,
      ∀ x ∈ closure ((G.limit.flow.metric 0).ball G.limit.base (2 * A)),
        (G.limit.flow.connection s).aF x ≤ B) :
    ∀ᶠ k in atTop,
        ∃ e : bAW S (G.subsequence k) A aHx kappa r0,
          ∀ s (hs : s ∈ Icc (-t) 0)
            (x : ((S.flow (G.subsequence k)).slice
              (S.base (G.subsequence k)).1).carrier),
            x ∈ S.aj2 (G.subsequence k) A →
              (S.flow (G.subsequence k)).scalar
                ((bDy.bMU e
                  (htT.trans bQj)).aaF s hs x) ≤
                max 4 (B + 1) * S.scale (G.subsequence k) := by
  exact p8Y G hA aJO
    t ht (htT.trans bQj) (p78 htT) hscalar
theorem p8u
    {S : aew.{u}} {T : ℝ}
    (G : ab9 S (Ioc (-T) 0))
    {A aHx kappa r0 B : ℝ} (hA : 0 < A) (bQj : T < aHx)
    (aJO : ∀ᶠ n in atTop,
      Nonempty (bAW S n A aHx kappa r0))
    (hscalar : ∀ s ∈ Ioc (-T) 0,
      ∀ x ∈ closure ((G.limit.flow.metric 0).ball G.limit.base (2 * A)),
        (G.limit.flow.connection s).aF x ≤ B) :
    ∀ t : ℝ, 0 < t → ∀ htT : t < T,
      ∀ᶠ k in atTop,
        ∃ e : bAW S (G.subsequence k) A aHx kappa r0,
          ∀ s (hs : s ∈ Icc (-t) 0)
            (x : ((S.flow (G.subsequence k)).slice
              (S.base (G.subsequence k)).1).carrier),
            x ∈ S.aj2 (G.subsequence k) A →
              (S.flow (G.subsequence k)).scalar
                ((bDy.bMU e
                  (htT.trans bQj)).aaF s hs x) ≤
                max 4 (B + 1) * S.scale (G.subsequence k) := by
  intro t ht htT
  apply p8W G hA bQj aJO t ht htT
  intro s hs x hx
  exact hscalar s ⟨by linarith [hs.1], hs.2⟩ x hx
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
  d5.measurableSpace d5.borelSpace d5.abd
private theorem p9T
    {Y : Type v} [Qb Y] {Z : Type w} [UniformSpace Z]
    {I : Set ℝ} {K : Set Y} (hK : Qf K)
    {A : ℕ → ℝ × Y → Z} {B : ℝ × Y → Z}
    (hA : Qu A B atTop (I ×ˢ K))
    (hB : Qd B (I ×ˢ K)) {t : ℝ} (ht : t ∈ I)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[I] t)) :
    Qu (fun k y => A k (s k, y)) (fun y => B (t, y)) atTop K := by
  intro U hU
  obtain ⟨V, hV, hsymm, hcomp⟩ := comp_symm_of_uniformity hU
  obtain ⟨O, hO, lZ⟩ := hK.mem_uniformity_of_prod
    (f := fun a y => B (a, y)) hB ht hV
  filter_upwards [hA V hV, hs.eventually hO,
    hs.eventually self_mem_nhdsWithin] with k hk hks hki
  intro y hy
  exact hcomp (SetRel.prodMk_mem_comp (hsymm (lZ (s k) hks y hy))
    (hk (s k, y) ⟨hki, hy⟩))
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem p9r :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 400 ∧
      ∀ {S : aew.{u}} {J : Set ℝ}
        (G : ab9 S J)
        (epsilon C : ℝ), 0 < epsilon → epsilon ≤ oB →
        (∀ k, c0I
          (S.flow (G.subsequence k)) epsilon C
          (S.base (G.subsequence k)).1 (S.base (G.subsequence k)).2) →
      ∀ (t : ℝ), t ∈ J →
        (∃ delta : ℝ, 0 < delta ∧ Icc (t - delta) t ⊆ J) →
      ∀ x : G.limit.carrier.carrier,
        let g := G.limit.flow.metric t
        let D := G.limit.flow.connection t
        4 < D.aF x →
        (∃ N : d9 g,
          N.epsilon = 2 * epsilon ∧ N.connection = D ∧ N.center = x) ∨
        (∃ N : d9 g, ∃ W : Set G.limit.carrier.carrier,
          N.epsilon = 2 * epsilon ∧ N.connection = D ∧
          IsOpen W ∧ IsCompact (closure W) ∧ x ∈ W ∧ x ∉ N.carrier ∧
          frontier W = N.lK ∧
          W ∩ N.carrier = N.region (-N.epsilon⁻¹) 0 ∧
          closure W ⊆ g.ball x
            (8 * max 1 C * D.aF x ^ (-1 / 2 : ℝ)) ∧
          (4 * max 1 C * D.aF x)⁻¹ ≤ N.scale ^ 2 ∧
          N.scale ^ 2 ≤ 4 * max 1 C / D.aF x) ∨
        IsCompact (univ : Set G.limit.carrier.carrier) := by
  classical
  obtain ⟨oB, mo, cQ, hshape⟩ :=
    yOA.{u, u, u}
  refine ⟨oB, mo, cQ, ?_⟩
  intro S J G epsilon C hepsilon aQs hdense t ht hleft x
  dsimp only
  intro hx
  let g := G.limit.flow.metric t
  let D := G.limit.flow.connection t
  let : ConnectedSpace G.limit.carrier.carrier := G.limit.connectedSpace
  let : MetricSpace G.limit.carrier.carrier := G.limit.carrier.aTE g
  let rho := max (max ((2 * Real.pi + 2 * epsilon⁻¹) / 2) (C / 2)) 8 + 1
  have jD : 0 < rho := by
    dsimp only [rho]
    linarith [le_max_right (max ((2 * Real.pi + 2 * epsilon⁻¹) / 2) (C / 2)) 8]
  let R := 2 * rho + 1
  have hR : 0 < R := by dsimp only [R]; linarith
  have adr : 2 * rho < R := by dsimp only [R]; linarith
  let K := closure (g.ball x R)
  have hK : IsCompact K := by
    apply IsCompact.of_isClosed_subset
      (g.aEl (G.limit.complete t ht) x R) isClosed_closure
    apply closure_minimal
      (fun y (hy : g.edist x y < ENNReal.ofReal R) => hy.le)
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  have hxK : x ∈ K := by
    apply subset_closure
    change EDist.edist x x < ENNReal.ofReal R
    simpa only [edist_self] using ENNReal.ofReal_pos.mpr hR
  obtain ⟨j, hj⟩ := edY G hK
  let Y : TopologicalSpace.Opens G.limit.rS.carrier :=
    ⟨G.exhaustion.space j, G.exhaustion.ak0 j⟩
  obtain ⟨centers, radius, akf, hcover⟩ :=
    hK.jCp (𝓡 3) (G.exhaustion.ak0 j) hj
  let ι := {q : G.limit.carrier.carrier // q ∈ centers}
  let q : ι → G.limit.carrier.carrier := Subtype.val
  let c (i : ι) := extChartAt (𝓡 3) (q i)
  let V (i : ι) := ball (c i (q i)) (2 * radius (q i))
  let L (i : ι) := closedBall (c i (q i)) (radius (q i))
  have hr (i : ι) : 0 < radius (q i) := (akf i.val i.property).2.1
  have hV (i : ι) : IsOpen (V i) := isOpen_ball
  have hL (i : ι) : IsCompact (L i) := isCompact_closedBall _ _
  have hLV (i : ι) : L i ⊆ V i := closedBall_subset_ball (by linarith [hr i])
  have bP9 (i : ι) : V i ⊆ (c i).target :=
    fun _ hz => ((akf i.val i.property).2.2 (ball_subset_closedBall hz)).1
  have esZ (i : ι) : ∀ z ∈ V i, (c i).symm z ∈ G.exhaustion.space j :=
    fun _ hz => ((akf i.val i.property).2.2 (ball_subset_closedBall hz)).2
  have dVI (i : ι) : L i ⊆ (c i).target := (hLV i).trans (bP9 i)
  have ed1 (i : ι) : (c i).symm '' L i ⊆ G.exhaustion.space j := by
    rintro _ ⟨z, hz, rfl⟩
    exact esZ i z (hLV i hz)
  have asK : K ⊆ ⋃ i : ι, (c i).symm '' L i := by
    intro y hy
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hcover hy)
    obtain ⟨hzmem, hzy⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨⟨z, hzmem⟩, extChartAt (𝓡 3) z y,
      ball_subset_closedBall hzy.2, (extChartAt (𝓡 3) z).left_inv hzy.1⟩
  obtain ⟨delta, hdelta, hIJ⟩ := hleft
  let I : Set ℝ := Icc (t - delta) t
  have htI : t ∈ I := ⟨by linarith, le_rfl⟩
  have yRC : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  let W : mO := {
    domain := I
    ordConnected := ordConnected_Icc
    nontrivial := ⟨t - delta, ⟨le_rfl, by linarith⟩,
      t, htI, (show t - delta < t by linarith).ne⟩ }
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((G.exhaustion.bJr I isCompact_Icc hIJ).and (eventually_ge_atTop j))
  have htime (k : ℕ) : I ⊆ Icc (-G.exhaustion.time (k + N)) 0 :=
    (hN (k + N) (Nat.le_add_left N k)).1
  have agz (k : ℕ) : j ≤ k + N := (hN (k + N) (Nat.le_add_left N k)).2
  let nu (k : ℕ) := G.subsequence (k + N)
  let Q (k : ℕ) := S.scale (nu k)
  have hQ (k : ℕ) : 0 < Q k := S.aez (nu k)
  let a (k : ℕ) := (S.base (nu k)).1
  let E (k : ℕ) : abI (S.flow (nu k)) G.limit.rS
      (a k) (Q k) W.domain Y :=
    Cylinder.restrict (G.embedding (k + N)) (htime k)
      (G.exhaustion.avu (agz k))
  have yRD (k : ℕ) : a k + t / Q k ∈ (S.flow (nu k)).interval := by
    apply ((S.flow (nu k)).aXf _).mp
    exact ⟨(E k).forward t htI G.limit.base⟩
  have aBR : t ≤ 0 := (htime 0 htI).2
  have atG (k : ℕ) : ∃ s : ℝ, s ∈ I ∧
      t - 1 / ((k : ℝ) + 1) < s ∧ s ≤ t ∧
      cIf (S.flow (nu k)) epsilon C
        (4 * Q k) (a k + s / Q k) := by
    let b := min delta (1 / ((k : ℝ) + 1))
    have hb : 0 < b := by dsimp only [b]; positivity
    have yRE : b ≤ delta := min_le_left _ _
    have cY6 : b ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
    obtain ⟨u, _hu, jG, j4, adX⟩ :=
      hdense (k + N) (a k + t / Q k) (yRD k)
        (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg aBR (hQ k).le))
        (a k + (t - b) / Q k)
        (by linarith only [div_lt_div_of_pos_right (sub_lt_self t hb) (hQ k)])
    let s := Q k * (u - a k)
    have j1d : t - b < s := by
      have hh := (div_lt_iff₀ (hQ k)).mp (show (t - b) / Q k < u - a k by linarith)
      dsimp only [s]
      nlinarith
    have c11 : s ≤ t := by
      have hh := (le_div_iff₀ (hQ k)).mp (show u - a k ≤ t / Q k by linarith)
      dsimp only [s]
      nlinarith
    have lB : a k + s / Q k = u := by
      dsimp only [s]
      field_simp [(hQ k).ne']
      ring
    refine ⟨s, ⟨by linarith, c11⟩, by linarith, c11, ?_⟩
    rw [lB]
    exact adX
  choose s hs j1d c11 adX using atG
  have p9U : Tendsto s atTop (𝓝[I] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Metric.tendsto_nhds.mpr ?_, Eventually.of_forall hs⟩
    intro eta jh
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds jh)]
      with k hk
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (c11 k))]
    linarith [j1d k]
  let time (k : ℕ) := a k + s k / Q k
  let h (k : ℕ) : RiemannianMetric 3 ((S.flow (nu k)).slice (time k)).carrier :=
    M13.ado ((S.flow (nu k)).metric (time k)) (Q k) (hQ k)
  let e (k : ℕ) : PartialDiffeomorph (𝓡 3) (𝓡 3) G.limit.carrier.carrier
      ((S.flow (nu k)).slice (time k)).carrier ∞ := {
    toPartialEquiv := (Cylinder.baT (E k) ⟨s k, hs k⟩).toPartialEquiv
    open_source := Y.isOpen
    open_target := Cylinder.p77 (E k) ⟨s k, hs k⟩
    contMDiffOn_toFun := (E k).aa6 (s k) (hs k)
    contMDiffOn_invFun := (E k).yF (s k) (hs k) }
  let f (k : ℕ) : G.limit.carrier.carrier → ((S.flow (nu k)).slice (time k)).carrier := e k
  have hsource (k : ℕ) : (e k).source = G.exhaustion.space j := rfl
  have qO (i : ι) (m : ℕ) : TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m ((h k).c7 (f k ∘ (c i).symm)))
      (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop (L i) := by
    have kL := (j03 G (q i) m
      (isCompact_Icc.prod (hL i)) (Set.prod_mono hIJ (dVI i))).seq_tendstoUniformlyOn
        (fun k => k + N) (tendsto_add_atTop_nat N)
    have hcoeff := G.limit.flow.smooth.c0S
      (hV i) ((contMDiffOn_extChartAt_symm (q i)).mono (bP9 i))
    have afe := nF.gxG yRC (hV i)
      (hcoeff.mono (Set.prod_mono hIJ (Subset.rfl))) m
    have hh := p9T (hL i) kL
      (afe.mono (Set.prod_mono_right (hLV i))) htI p9U
    convert hh using 1
    funext k z
    have heq : (fun y => cvB G (k + N) (q i) (s k, y)) =
        (h k).c7 (f k ∘ (c i).symm) := by
      funext y
      simp only [cvB, dif_pos (htime k (hs k))]
      rfl
    rw [heq]
  have hscalar : TendstoUniformlyOn
      (fun k y => (S.flow (nu k)).scalar ⟨time k, f k y⟩ / Q k)
      D.aF atTop K := by
    let A (k : ℕ) (p : ℝ × G.limit.carrier.carrier) : ℝ :=
      if hp : p.1 ∈ Icc (-G.exhaustion.time (k + N)) 0 then
        (S.flow (nu k)).scalar ((G.embedding (k + N)).aaF p.1 hp p.2) / Q k
      else 0
    let B (p : ℝ × G.limit.carrier.carrier) :=
      (G.limit.flow.connection p.1).aF p.2
    have kL : TendstoUniformlyOn A B atTop (I ×ˢ K) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro eta jh
      filter_upwards [(tendsto_add_atTop_nat N).eventually
        (iDo G isCompact_Icc hIJ hK jh)] with k hk
      intro p hp
      have hh := hk.2.2 p.1 hp.1 (htime k hp.1) p.2 hp.2
      simpa only [A, B, dif_pos (htime k hp.1), Real.dist_eq, abs_sub_comm] using hh
    have hcont : ContinuousOn B (I ×ˢ K) :=
      G.limit.flow.bAa.continuousOn.mono
        (Set.prod_mono hIJ (subset_univ K))
    have hh := p9T hK kL hcont htI p9U
    convert hh using 1
    funext k y
    simp only [A, dif_pos (htime k (hs k))]
    rfl
  have tW : ∀ᶠ k in atTop, 4 < (S.flow (nu k)).scalar ⟨time k, f k x⟩ / Q k :=
    (hscalar.tendsto_at hxK).eventually (Ioi_mem_nhds hx)
  have ae8 : ∀ᶠ k in atTop, Nonempty
      (aRg (F := S.flow (nu k)) (time k) (f k x) epsilon C) := by
    filter_upwards [tW] with k hk
    exact adX k (f k x) ((lt_div_iff₀ (hQ k)).mp hk).le
  have yQ := mf9 g h e K
    (fun k => (hsource k).symm ▸ hj) q L hL dVI asK (fun i => qO i 0)
  have hmaps : ∀ᶠ k in atTop, ∃ e' : PartialDiffeomorph (𝓡 3) (𝓡 3)
      G.limit.carrier.carrier ((S.flow (nu k)).slice (time k)).carrier ∞,
      e'.source = G.exhaustion.space j ∧
      (e' : G.limit.carrier.carrier → ((S.flow (nu k)).slice (time k)).carrier) = f k ∧
      (h k).ball (f k x) rho ⊆ f k '' K := by
    filter_upwards [yQ] with k hk
    refine ⟨e k, hsource k, rfl, ?_⟩
    have hh := g.dcr (h k)
      (e k).toOpenPartialHomeomorph x hR (by norm_num : (0 : ℝ) < 2) adr hK
      ((hsource k).symm ▸ hj)
      (fun z hz => ((e k).contMDiffOn_invFun.contMDiffAt
        ((e k).open_target.mem_nhds hz)).of_le (by simp)) hk
    apply hh.trans
    apply image_mono
    intro z hz
    exact subset_closure (hz.trans_le (ENNReal.ofReal_le_ofReal adr.le))
  exact hshape (ι := ι) g D x hx epsilon C hepsilon aQs
    (fun k => S.flow (nu k)) time Q hQ f (G.exhaustion.space j) K
    (G.exhaustion.ak0 j) hK hj hxK q L hL dVI ed1 asK
    hscalar ae8 hmaps (fun i m _ => qO i m)
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
local notation "GeneralizedBoundedDistanceHypotheses" =>
  PoincareMT.fYP
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
set_option maxHeartbeats 800000 in
theorem yQw
    (P : b6R.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ (S : aew.{u}) (epsilon C : ℝ),
        0 < epsilon → epsilon ≤ oB → 0 < C →
        GeneralizedBoundedDistanceHypotheses S epsilon C →
      ∀ (T : ℝ), 0 < T →
      ∀ (G : ab9 S (Ioc (-T) 0))
        (X : Set G.limit.carrier.carrier),
        Qf X → IsConnected X →
      ∀ L f1e : ℝ,
        (∀ t ∈ Ioc (-T) 0, ∀ x ∈ X, ∀ y ∈ X,
          ((G.limit.flow.metric t).edist x y).toReal ≤ L) →
        (∀ t ∈ Ioc (-T) 0, ∃ y ∈ X,
          (G.limit.flow.connection t).aF y ≤ f1e) →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc (-T) 0, ∀ x ∈ X,
          (G.limit.flow.connection t).aF x ≤ B := by
  classical
  obtain ⟨oB, aQs, eW4, hbounded⟩ := P.m29.constants
  refine ⟨oB, aQs, eW4, ?_⟩
  intro S epsilon C hepsilon cn2 hC H T hT G X hX dbt L f1e hdiam hmin
  let : Qn G.limit.carrier.carrier := G.limit.connectedSpace
  have hzero : (0 : ℝ) ∈ Ioc (-T) 0 := ⟨by linarith, le_rfl⟩
  obtain ⟨a0, ha0, _ha0scalar⟩ := hmin 0 hzero
  have hL : 0 ≤ L := ENNReal.toReal_nonneg.trans (hdiam 0 hzero a0 ha0 a0 ha0)
  let c := max 2 f1e
  have hc : 2 ≤ c := le_max_left _ _
  have hcpos : 0 < c := by linarith
  by_contra p9v
  push Not at p9v
  have aFo (m : ℕ) : ∃ t ∈ Ioc (-T) 0,
      ∃ z ∈ X, (c + 1) * ((m : ℝ) + 2) <
        (G.limit.flow.connection t).aF z := by
    exact p9v ((c + 1) * ((m : ℝ) + 2)) (by positivity)
  choose t ht z hz tW using aFo
  have oW (m : ℕ) : ∃ y ∈ X, (G.limit.flow.connection (t m)).aF y = c := by
    obtain ⟨a, ha, hRa⟩ := hmin (t m) (ht m)
    have l7 := (P.m04.azp 3 G.limit.carrier.carrier
      (Ioc (-T) 0) G.limit.flow).continuousOn
    have hcont : Qd (G.limit.flow.connection (t m)).aF X := by
      have hmap : Qe (fun x : G.limit.carrier.carrier => (t m, x)) :=
        continuous_const.prodMk continuous_id
      exact ContinuousOn.comp
        (f := fun x : G.limit.carrier.carrier => (t m, x))
        (g := fun p : ℝ × G.limit.carrier.carrier =>
          (G.limit.flow.connection p.1).aF p.2)
        l7 hmap.continuousOn (fun x _ => ⟨ht m, mem_univ x⟩)
    apply dbt.2.intermediate_value ha (hz m) hcont
    refine ⟨hRa.trans (le_max_right _ _), ?_⟩
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [tW m]
  choose y hy hyR using oW
  let g := fun m => G.limit.flow.metric (t m)
  let K := fun m => {x | (g m).edist (y m) x ≤ ENNReal.ofReal (L + 1)}
  have hK (m : ℕ) : Qf (K m) :=
    (g m).aEl (G.limit.complete (t m) (ht m))
      (y m) (L + 1)
  have hball (m : ℕ) : (g m).ball (y m) (L + 1) ⊆ K m := by
    intro x hx
    change (g m).edist (y m) x < ENNReal.ofReal (L + 1) at hx
    exact hx.le
  have aYy (m : ℕ) : z m ∈ (g m).ball (y m) (L + 1) := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt ((g m).edist_ne_top (y m) (z m))).mpr
    have h := hdiam (t m) (ht m) (y m) (hy m) (z m) (hz m)
    change ((g m).edist (y m) (z m)).toReal ≤ L at h
    linarith
  let Q : ℕ → ℕ → Prop := fun m k =>
    ∃ htime : t m ∈ Icc (-G.exhaustion.time k) 0,
      K m ⊆ G.exhaustion.space k ∧
      (∀ x ∈ K m, ∀ v : Qh (𝓡 3) x,
        let e := bX8 G k (t m) htime
        (b69 S (G.subsequence k) (t m)).cV
          (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤ 2 * (g m).cV x v) ∧
      (∀ x ∈ X,
        |(S.flow (G.subsequence k)).scalar ((G.embedding k).aaF (t m) htime x) /
            S.scale (G.subsequence k) -
          (G.limit.flow.connection (t m)).aF x| < 1 / 2)
  have yQx (m : ℕ) : ∀ᶠ k in atTop, Q m k := by
    obtain ⟨N, hN⟩ := p9w G (ht m)
    have d7 := iDz G (ht m) N hN
      (hK m) (show (1 : ℝ) < 2 by norm_num)
    obtain ⟨j, hj⟩ := eventually_atTop.mp d7
    have hscalar := iDo G isCompact_singleton
      (singleton_subset_iff.mpr (ht m)) hX (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [hscalar, eventually_ge_atTop (j + N)] with k hk abo
    have hNk : N ≤ k := by omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hNk
    have hcomp := hj i (by omega)
    let htime := hk.1 (mem_singleton (t m))
    exact ⟨htime, hcomp.1, fun x hx v => (hcomp.2 x hx v).1,
      fun x hx => hk.2.2 (t m) (mem_singleton (t m)) htime x hx⟩
  obtain ⟨sigma, oO, aeG⟩ :=
    Poincare.dBC yQx
  have hself (m : ℕ) := aeG m m le_rfl
  choose htime aor aks yJ using hself
  let n := fun m => G.subsequence (sigma m)
  let p := fun m => (G.embedding (sigma m)).aaF (t m) (htime m) (y m)
  let q := fun m => (G.embedding (sigma m)).aaF (t m) (htime m) (z m)
  let bGl := fun m => (S.flow (n m)).scalar (p m)
  have jg (m : ℕ) : (c - 1 / 2) * S.scale (n m) < bGl m ∧
      bGl m < (c + 1 / 2) * S.scale (n m) := by
    have h := yJ m (y m) (hy m)
    rw [hyR m] at h
    change |bGl m / S.scale (n m) - c| < 1 / 2 at h
    obtain ⟨hlo, hhi⟩ := abs_lt.mp h
    have a3W : 0 < S.scale (n m) := S.aez (n m)
    have hlo' : c - 1 / 2 < bGl m / S.scale (n m) := by linarith only [hlo]
    have bZX : bGl m / S.scale (n m) < c + 1 / 2 := by linarith only [hhi]
    exact ⟨(lt_div_iff₀ a3W).mp hlo', (div_lt_iff₀ a3W).mp bZX⟩
  have jG (m : ℕ) : S.scale (n m) ≤ bGl m := by
    calc
      S.scale (n m) = 1 * S.scale (n m) := (one_mul _).symm
      _ ≤ (c - 1 / 2) * S.scale (n m) :=
        mul_le_mul_of_nonneg_right (by linarith) (S.aez (n m)).le
      _ ≤ bGl m := (jg m).1.le
  have aja (m : ℕ) : 0 < bGl m := (S.aez (n m)).trans_le (jG m)
  have j4 (m : ℕ) : bGl m ≤ (c + 1) * S.scale (n m) :=
    (jg m).2.le.trans
      (mul_le_mul_of_nonneg_right (by linarith) (S.aez (n m)).le)
  have aG4 : Tendsto (fun m => S.scale (n m)) atTop atTop :=
    S.bts.comp (G.ahP.comp oO).tendsto_atTop
  let S' : aew.{u} := {
    flow := fun m => S.flow (n m)
    base := p
    aez := aja
    bts := tendsto_atTop_mono jG aG4 }
  have H' : GeneralizedBoundedDistanceHypotheses S' epsilon C := {
    branch := fun m => H.branch (n m)
    canonical := by
      intro m
      have aar : (p m).1 ≤ (S.base (n m)).1 :=
        add_le_of_nonpos_right
          (div_nonpos_of_nonpos_of_nonneg (ht m).2 (S.aez (n m)).le)
      exact (H.canonical (n m)).bsk aar (jG m) }
  let c0 := 2 * Real.sqrt (c + 1)
  have hc0 : 0 < c0 := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  let f1f := c0 * (L + 1) + 1
  have yQy : 0 < f1f := by dsimp [f1f]; positivity
  have w7 (m : ℕ) : (q m).2 ∈ S'.aj2 m f1f := by
    let e := bX8 G (sigma m) (t m) (htime m)
    let hnew : RiemannianMetric 3 ((S'.flow m).slice (S'.base m).1).carrier :=
      M13.ado ((S'.flow m).metric (S'.base m).1)
      (S'.scale m) (S'.aez m)
    let mgT := (S.flow (n m)).metric ((S.base (n m)).1 + t m / S.scale (n m))
    have hsource : (g m).ball (y m) (L + 1) ⊆ e.source :=
      fun x hx => aor m (hball m hx)
    have he : ∀ x ∈ e.source, ContMDiffAt (𝓡 3) (𝓡 3) 1 e x :=
      fun x hx => (dGb G (sigma m) (t m)
        (htime m) hx).of_le (by norm_num)
    have hnorm : ∀ x ∈ (g m).ball (y m) (L + 1), ∀ v : Qh (𝓡 3) x,
        hnew.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤
          c0 * (g m).cV x v := by
      intro x hx v
      have hroot : Real.sqrt (bGl m) ≤ Real.sqrt (c + 1) * Real.sqrt (S.scale (n m)) :=
        (Real.sqrt_le_sqrt (j4 m)).trans_eq (Real.sqrt_mul (by linarith) _)
      have z8 : 0 ≤ mgT.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) :=
        Real.sqrt_nonneg _
      calc
        hnew.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) =
            Real.sqrt (bGl m) * mgT.cV (e x)
              (mfderiv (𝓡 3) (𝓡 3) e x v) :=
          M13.dkM _ _ _ _ _
        _ ≤ (Real.sqrt (c + 1) * Real.sqrt (S.scale (n m))) *
            mgT.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) :=
          mul_le_mul_of_nonneg_right hroot z8
        _ = Real.sqrt (c + 1) *
            (b69 S (n m) (t m)).cV
              (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) := by
          rw [b69, M13.dkM]
          ring
        _ ≤ Real.sqrt (c + 1) * (2 * (g m).cV x v) :=
          mul_le_mul_of_nonneg_left (aks m x (hball m hx) v) (Real.sqrt_nonneg _)
        _ = c0 * (g m).cV x v := by dsimp [c0]; ring
    have himage := (g m).evj hnew e (y m)
      hc0 hsource he hnorm
    have hq := himage (mem_image_of_mem e (aYy m))
    rw [← c3A S' m f1f]
    change hnew.edist (e (y m)) (e (z m)) < ENNReal.ofReal f1f
    exact hq.trans_le (ENNReal.ofReal_le_ofReal (by dsimp [f1f]; linarith))
  obtain ⟨D, _hD, bMb⟩ := hbounded epsilon hepsilon cn2 C hC S' H' f1f yQy
  have yQz (m : ℕ) : ((m : ℝ) + 1) * bGl m <
      (S.flow (n m)).scalar (q m) := by
    have h := (abs_lt.mp (yJ m (z m) (hz m))).1
    have hratio : (c + 1) * ((m : ℝ) + 1) <
        (S.flow (n m)).scalar (q m) / S.scale (n m) := by
      change -(1 / 2 : ℝ) < (S.flow (n m)).scalar (q m) / S.scale (n m) -
        (G.limit.flow.connection (t m)).aF (z m) at h
      nlinarith [tW m]
    have hmul := (lt_div_iff₀ (S.aez (n m))).mp hratio
    calc
      ((m : ℝ) + 1) * bGl m ≤
          ((m : ℝ) + 1) * ((c + 1) * S.scale (n m)) :=
        mul_le_mul_of_nonneg_left (j4 m) (by positivity)
      _ = ((c + 1) * ((m : ℝ) + 1)) * S.scale (n m) := by ring
      _ < (S.flow (n m)).scalar (q m) := hmul
  obtain ⟨N, hN⟩ := exists_nat_gt D
  obtain ⟨m, hm, hmN⟩ := (bMb.and (eventually_ge_atTop N)).exists
  have hbound := hm (q m).2 (w7 m)
  change (S.flow (n m)).scalar (q m) ≤ D * bGl m at hbound
  have hDm : D < (m : ℝ) + 1 := by
    have hNm : (N : ℝ) ≤ m := Nat.cast_le.mpr hmN
    linarith
  have ad7 := mul_lt_mul_of_pos_right hDm (aja m)
  linarith [yQz m]
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space d5.abd
theorem yRu
    {S : aew.{u}} {J : Set ℝ} {B : ℝ}
    (G : ab9 S J)
    (hbound : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      ∀ x ∈ S.aj2 k A, (S.flow k).scalar ⟨(S.base k).1, x⟩ ≤ B * S.scale k) :
    ∀ x, (G.limit.flow.connection 0).aF x ≤ B := by
  intro x
  by_contra h
  have o8 : 0 < ((G.limit.flow.connection 0).aF x - B) / 2 :=
    half_pos (sub_pos.mpr (lt_of_not_ge h))
  obtain ⟨A, hA, w7⟩ :=
    mgO G
      (isCompact_singleton (x := x))
  have zL := iDo G isCompact_singleton
    (singleton_subset_iff.mpr G.limit.zero_mem) (isCompact_singleton (x := x)) o8
  obtain ⟨k, b5e, p9R, bV5⟩ :=
    (w7.and (zL.and
      (G.ahP.tendsto_atTop.eventually (hbound A hA)))).exists
  have hzero := p9R.1 (mem_singleton (0 : ℝ))
  obtain ⟨y, hy, hpoint⟩ := b5e x (mem_singleton x)
  have yJ := p9R.2.2 0 (mem_singleton 0) hzero x (mem_singleton x)
  rw [hpoint hzero] at yJ
  have hscalar := (div_le_iff₀ (S.aez (G.subsequence k))).mpr (bV5 y hy)
  change (S.flow (G.subsequence k)).scalar ⟨(S.base (G.subsequence k)).1, y⟩ /
    S.scale (G.subsequence k) ≤ B at hscalar
  have nW := (abs_lt.mp yJ).1
  linarith
theorem yOm
    {S : aew.{u}} {J : Set ℝ} {kappa r0 : ℝ}
    (H : eWV S kappa r0)
    (G : ab9 S J) :
    ∀ x, (G.limit.flow.connection 0).aF x ≤ 9 * H.apC := by
  apply yRu G
  intro A hA
  filter_upwards [H.cylinders A hA 1 zero_lt_one] with k hk
  obtain ⟨E⟩ := hk
  intro x hx
  have hzero : (0 : ℝ) ∈ Icc (-H.ccl) 0 :=
    ⟨neg_nonpos.mpr H.ccl_pos.le, le_rfl⟩
  have kq := E.apC 0 hzero x hx
  rw [E.aL2 hzero x hx] at kq
  have hscalar := (le_abs_self _).trans
    (((S.flow k).connection (S.base k).1).bkD x)
  have hnorm : ((S.flow k).connection (S.base k).1).iQ x ≤
      H.apC * S.scale k := (le_abs_self _).trans kq
  norm_num only [Nat.cast_ofNat, sq] at hscalar
  exact hscalar.trans (by nlinarith [S.aez k])
theorem yOn
    (hC : kD.{u}) (hH : b6A.{u})
    {T B : ℝ} (L : akC.{u} (Ioc (-T) 0))
    (yP : ∀ x, (L.flow.connection 0).aF x ≤ B) :
    ∀ t ∈ Ioc (-T) 0, ∀ x,
      (L.flow.connection t).aF x ≤ B * T / (t + T) := by
  have hT : 0 < T := by linarith [L.zero_mem.1]
  have hbounded (t : ℝ) (ht : t ∈ Ioc (-T) 0) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ x, (L.flow.connection t).iQ x ≤ K := by
    obtain ⟨K, hK, hnorm⟩ := L.c2X {t}
      isCompact_singleton (singleton_subset_iff.mpr ht)
    exact ⟨K, hK, fun x => (le_abs_self _).trans (hnorm t (mem_singleton t) x)⟩
  intro t ht x
  have hmono := p89 hC hH
    (show -T < 0 by linarith) L.flow L.complete
    L.au2 hbounded x ht L.zero_mem ht.2
  have aiL := mul_le_mul_of_nonneg_left (yP x) hT.le
  apply (le_div_iff₀ (show 0 < t + T by linarith [ht.1])).mpr
  simp only [sub_neg_eq_add, zero_add] at hmono
  nlinarith
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
local macro "P.m04.local_derivative_estimates_small" : term =>
  `(PoincareMT.kD.local_derivative_estimates_small
    (PoincareMT.kD.toCalculus $(Lean.mkIdent `P.m04)))
set_option autoImplicit false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem ySf
    (P : b6R.{u})
    (bPi : deh.{0, 0})
    (bJI : cTX.{0})
    (bFE : c3z.{0, 0, 0, 0, 0})
    (S : aew.{u})
    {epsilon aQJ kappa r₀ mu : ℝ}
    (ySg : bf6 S epsilon aQJ kappa r₀ mu)
    (hbound : bDu S)
    (bww : eWV S kappa r₀) :
    Nonempty (iyZ S) := by
  let T : ℝ := min 1 (bww.ccl / 2)
  let tau : ℝ := T / 2
  have hT : 0 < T := by
    dsimp only [T]
    exact lt_min zero_lt_one (half_pos bww.ccl_pos)
  have hT1 : T ≤ 1 := min_le_left _ _
  have ySh : T < bww.ccl := by
    dsimp only [T]
    exact (min_le_right _ _).trans_lt (by linarith [bww.ccl_pos])
  have kB : 0 < tau := by
    dsimp only [tau]
    exact half_pos hT
  have b5j : tau < T := by
    dsimp only [tau]
    linarith
  obtain ⟨rho, v, jD, hv, z9⟩ :=
    gLB P.m04 ySg hbound
  have aAA : ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
      ∀ᶠ k : ℕ in atTop,
        Nonempty (aJN S k A bww.ccl
          bww.apC eta) := by
    intro A hA eta jh
    exact bww.cylinders A hA eta jh
  obtain ⟨dqV⟩ := yPJ
    P.m04.local_derivative_estimates_small bPi bJI bFE P.m07 S
    kB b5j hT1 ySh jD hv bww.bXL aAA z9
  exact ⟨{
    ccl := tau
    ccl_pos := kB
    convergence := ⟨dqV⟩ }⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter Metric PoincareMT.adN
open scoped Manifold ContDiff Bundle Topology
universe u v w
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space d5.abd
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem iDJ
    {X : Type v} {Z : Type w} [Qb X] [Qb Z]
    [Qc (Qa ℝ (Fin 3)) X]
    [Qc (Qa ℝ (Fin 3)) Z]
    (U : TopologicalSpace.Opens Z) (e : X → U)
    (he : Ql (𝓡 3) (𝓡 3) ∞ ((Subtype.val : U → Z) ∘ e)) :
    Ql (𝓡 3) (𝓡 3) ∞ e := by
  have hU := Poincare.auM (𝓡 3) U
  intro x
  have hix := hU (e x)
  apply ((he x).comp (𝓡 3) U hix.localInverse_isLocalDiffeomorphAt).congr_of_eventuallyEq
  filter_upwards [(he x).contMDiffAt.continuousAt.preimage_mem_nhds
    (hix.localInverse.open_source.mem_nhds hix.localInverse_mem_source)] with y hy
  exact Subtype.ext (hix.localInverse_right_inv hy).symm
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2400000 in
theorem ySs
    (hC : kD.{u}) {S : aew.{u}}
    {epsilon aQJ kappa r0 mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r0 mu)
    (hbound : bDu S)
    (G : bep
      (ba7 S) (bDz S) 1)
    (hcomplete : G.f9.aio G.adP) (j : ℕ) :
    let Y : TopologicalSpace.Opens G.f9.carrier :=
      ⟨G.exhaustion j, G.ae9 j⟩
    let g0 : RiemannianMetric 3 Y :=
      G.adP.atF
        (Subtype.val : Y → G.f9.carrier)
        (Poincare.auM (𝓡 3) Y)
    ∃ tau : ℝ, 0 < tau ∧ ∃ F : bY 3 Y (Icc (-tau) 0),
      F.metric 0 = g0 ∧ ∀ t ∈ Icc (-tau) 0, ∀ x : Y,
        (F.connection t).aaO x := by
  classical
  intro Y g0
  let Euc := EuclideanSpace ℝ (Fin 3)
  let : NormedAddCommGroup (Euc →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (Euc →L[ℝ] Euc →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let a3m : TopologicalSpace.Opens G.f9.carrier :=
    ⟨G.exhaustion (j + 1), G.ae9 (j + 1)⟩
  obtain ⟨W, T, B, _hW, hT, hB, N, E, P, himage, hP, yP, kq⟩ :=
    qac hC H hbound G hcomplete (j + 1)
  let tau := T / 2
  have kB : 0 < tau := half_pos hT
  let J := Icc (-tau) 0
  have hzero : (0 : ℝ) ∈ J := ⟨by linarith, le_rfl⟩
  have hJsub : J ⊆ Icc (-T) 0 := by
    intro t ht
    have hleft : -(T / 2) ≤ t := ht.1
    exact ⟨by linarith, ht.2⟩
  have bWx : J.Nontrivial :=
    ⟨-tau, ⟨le_rfl, by linarith⟩, 0, hzero, by linarith⟩
  let P0 (k : ℕ) : bY 3 a3m J :=
    Poincare.Geometry.bY.ad8.asr (P k) hJsub ordConnected_Icc bWx
  have ySv (m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ k t, t ∈ J → ∀ x : a3m,
      ((P0 k).connection t).aah m x ≤ D := by
    obtain ⟨D, hD, fL0⟩ := kq m
    exact ⟨D, hD.le, fL0⟩
  let phi (k : ℕ) := G.subsequence (k + N)
  have jw : StrictMono phi :=
    G.ahP.comp (fun _ _ h => Nat.add_lt_add_right h N)
  let f (k : ℕ) : a3m → ((S.flow (phi k)).slice (S.base (phi k)).1).carrier :=
    fun x => (G.embedding (k + N) x.val).val
  have hf : ∀ᶠ k : ℕ in atTop, ContMDiff (𝓡 3) (𝓡 3) ∞ (f k) := by
    filter_upwards [eventually_ge_atTop (j + 1)] with k hk
    let fc : a3m → (deo S (phi k)).carrier :=
      fun x => G.embedding (k + N) x.val
    have hfc : ContMDiff (𝓡 3) (𝓡 3) ∞ fc := by
      intro x
      exact ((Poincare.auM (𝓡 3) a3m x).comp (𝓡 3)
        (deo S (phi k)).carrier
        (G.aRj (k + N)
          ⟨x.val, G.auQ (by omega) x.property⟩)).contMDiffAt
    exact (Poincare.auM (𝓡 3)
      (Poincare.atD (EuclideanSpace ℝ (Fin 3))
        (S.base (phi k)).2)).contMDiff.comp hfc
  have aDz (eta : ℝ) (jh : 0 < eta) : ∀ᶠ k : ℕ in atTop,
      ∀ t ∈ J, ∀ x : a3m, ((P0 k).connection t).agn x ≤ eta := by
    have h := p74 S H.branch phi jw hT hB
      E f hf himage P hP eta jh
    exact h.mono fun k hk t ht x => hk t (hJsub ht) x
  let K := closure (G.exhaustion j)
  obtain ⟨q, radius, _, lC, hcover⟩ :=
    (G.aWt j).oRM
      ⟨G.base, subset_closure (G.a1H j)⟩ (𝓡 3)
      (G.ae9 (j + 1)) (G.bkG j)
  let c (i : ℕ) := extChartAt (𝓡 3) (q i)
  let U (i : ℕ) := ball (c i (q i)) (2 * radius i)
  let C (i : ℕ) := closedBall (c i (q i)) (radius i)
  let V (i : ℕ) := ball (c i (q i)) (radius i)
  have hr (i : ℕ) : 0 < radius i := (lC i).2.1
  have hU (i : ℕ) : IsOpen (U i) := isOpen_ball
  have hV (i : ℕ) : IsOpen (V i) := isOpen_ball
  have a1D (i : ℕ) : IsCompact (C i) := isCompact_closedBall _ _
  have hVC (i : ℕ) : V i ⊆ C i := ball_subset_closedBall
  have hCU (i : ℕ) : C i ⊆ U i := by
    intro x hx
    change dist x (c i (q i)) ≤ radius i at hx
    change dist x (c i (q i)) < 2 * radius i
    linarith [hr i]
  have hVU (i : ℕ) : V i ⊆ U i := (hVC i).trans (hCU i)
  have cvC (i : ℕ) : U i ⊆ (c i).target :=
    fun _ hx => ((lC i).2.2 (ball_subset_closedBall hx)).1
  have b7a (i : ℕ) : ∀ x ∈ U i, (c i).symm x ∈ a3m :=
    fun _ hx => ((lC i).2.2 (ball_subset_closedBall hx)).2
  have bP9 (i : ℕ) : V i ⊆ (c i).target := (hVU i).trans (cvC i)
  let : ∀ i, Nonempty (U i) := fun i =>
    ⟨⟨c i (q i), mem_ball_self (mul_pos (by norm_num) (hr i))⟩⟩
  let : ∀ i, Nonempty (V i) := fun i => ⟨⟨c i (q i), mem_ball_self (hr i)⟩⟩
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 3) ∞ (U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i) :=
    fun i => (hV i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 3) ∞ (V i) :=
    fun i => (hV i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let d (i : ℕ) : PartialDiffeomorph (𝓡 3) (𝓡 3) G.f9.carrier
      (EuclideanSpace ℝ (Fin 3)) ∞ := {
    toPartialEquiv := (chartAt (EuclideanSpace ℝ (Fin 3)) (q i)).toPartialEquiv
    open_source := (chartAt (EuclideanSpace ℝ (Fin 3)) (q i)).open_source
    open_target := (chartAt (EuclideanSpace ℝ (Fin 3)) (q i)).open_target
    contMDiffOn_toFun := contMDiffOn_chart
    contMDiffOn_invFun := contMDiffOn_chart_symm }
  have cFU (i : ℕ) :
      ((d i).symm : EuclideanSpace ℝ (Fin 3) → G.f9.carrier) = (c i).symm := by
    dsimp only [c]
    rw [extChartAt_coe_symm]
    rfl
  have bQl (i : ℕ) : (d i).target = (c i).target := by
    simp only [c, extChartAt_target, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, preimage_id, range_id, inter_univ]
    rfl
  have a6y (i : ℕ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (c i).target) :
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (c i).symm x := by
    refine ⟨(d i).symm, ?_, ?_⟩
    · change x ∈ (d i).target
      rwa [bQl]
    · intro y _
      exact congrFun (cFU i).symm y
  let dGc (i : ℕ) : U i → a3m := fun x => ⟨(c i).symm x, b7a i x x.property⟩
  let e (i : ℕ) : V i → a3m :=
    fun x => ⟨(c i).symm x, b7a i x (hVU i x.property)⟩
  have f1c (i : ℕ) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (dGc i) := by
    apply iDJ a3m (dGc i)
    intro x
    exact (Poincare.bHw (𝓡 3) (U i) (hU i) ∞ x).comp
      (𝓡 3) G.f9.carrier (a6y i (cvC i x.property))
  have iDv (i : ℕ) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (fun x : V i => (c i).symm x.val) := by
    intro x
    exact (Poincare.bHw (𝓡 3) (V i) (hV i) ∞ x).comp
      (𝓡 3) G.f9.carrier (a6y i (bP9 i x.property))
  have he (i : ℕ) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e i) :=
    iDJ a3m (e i) (iDv i)
  let psi (i : ℕ) := aeT (fun _ : Unit => U i) (fun _ => hU i)
    (i := ()) (dGc i)
  let param (i : ℕ) := aeT (fun _ : Unit => V i) (fun _ => hV i)
    (i := ()) (e i)
  have aad (i : ℕ) : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (psi i) (U i) :=
    caY (fun _ : Unit => U i) (fun _ => hU i)
      (i := ()) (f1c i).contMDiff
  have dek (i : ℕ) : ∀ x ∈ U i, (psi i x).val = (c i).symm x := by
    intro x hx
    change (psi i (⟨x, hx⟩ : U i)).val = _
    rw [show psi i (⟨x, hx⟩ : U i) = dGc i ⟨x, hx⟩ from
      a6H _ _ (i := ()) _ _]
  have mgK (i : ℕ) : ∀ x ∈ U i, (mfderiv (𝓡 3) (𝓡 3) (psi i) x).IsInvertible := by
    intro x hx
    have hd := cRn (fun _ : Unit => U i) (fun _ => hU i)
      (i := ()) (⟨x, hx⟩ : U i) ((f1c i).contMDiff ⟨x, hx⟩)
    rw [hd]
    exact ⟨(f1c i ⟨x, hx⟩).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have hmaps (i : ℕ) : EqOn (param i) (psi i) (V i) := by
    intro x hx
    calc
      param i x = e i ⟨x, hx⟩ := a6H
        (fun _ : Unit => V i) (fun _ => hV i) (i := ()) (e i) (⟨x, hx⟩ : V i)
      _ = dGc i ⟨x, hVU i hx⟩ := rfl
      _ = psi i x := (a6H
        (fun _ : Unit => U i) (fun _ => hU i) (i := ()) (dGc i)
          (⟨x, hVU i hx⟩ : U i)).symm
  have hcoeff (k : ℕ) (t : ℝ) (i : ℕ) :
      EqOn (((P0 k).metric t).c7 (param i))
        (((P0 k).metric t).c7 (psi i)) (V i) := by
    intro x hx
    have iJ : param i =ᶠ[𝓝 x] psi i := by
      filter_upwards [(hV i).mem_nhds hx] with y hy
      exact hmaps i hy
    ext v w
    change ((P0 k).metric t).inner (param i x)
        (mfderiv (𝓡 3) (𝓡 3) (param i) x v) (mfderiv (𝓡 3) (𝓡 3) (param i) x w) = _
    rw [iJ.self_of_nhds, iJ.mfderiv_eq]
    rfl
  have hbounds (i : ℕ) := G.yMf (j + 1) N kB
    P0 yP ySv (q i) (U i) (hU i) (cvC i) (psi i)
      (aad i) (dek i) (mgK i) (C i) (a1D i) (hCU i)
  have hell (i : ℕ) : ∃ alpha : ℝ, 0 < alpha ∧ ∀ᶠ k : ℕ in atTop,
      ∀ t ∈ J, ∀ x ∈ V i, ∀ v,
        alpha * ‖v‖ ^ 2 ≤ ((P0 k).metric t).c7 (param i) x v v := by
    obtain ⟨alpha, beta, ha, _, hell, _⟩ := hbounds i
    refine ⟨alpha, ha, hell.mono ?_⟩
    intro k hk t ht x hx v
    rw [hcoeff k t i hx]
    exact (hk t ht x (hVC i hx) v).1
  have qO (i : ℕ) (K' : Set (ℝ × EuclideanSpace ℝ (Fin 3)))
      (_hK' : IsCompact K') (cuz : K' ⊆ J ×ˢ V i) (m : ℕ) :
      ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, ∀ z ∈ K',
        ‖iteratedFDerivWithin ℝ m
          (fun z => ((P0 k).metric z.1).c7 (param i) z.2) (J ×ˢ V i) z‖ ≤ B := by
    obtain ⟨_, _, _, _, _, nQ⟩ := hbounds i
    obtain ⟨B, _, hB⟩ := nQ m
    refine ⟨B, hB.mono ?_⟩
    intro k hk z hz
    have heq : EqOn
        (fun z => ((P0 k).metric z.1).c7 (param i) z.2)
        (fun z => ((P0 k).metric z.1).c7 (psi i) z.2) (J ×ˢ V i) :=
      fun z hz => hcoeff k z.1 i hz.2
    rw [heq.iteratedFDerivWithin m (cuz hz),
      ← gxH
        (fun z => ((P0 k).metric z.1).c7 (psi i) z.2) m
        (hU i) (hV i) (hVU i (cuz hz).2) (cuz hz).2]
    exact hk z ⟨(cuz hz).1, hVC i (cuz hz).2⟩
  obtain ⟨sigma, oO, L, hL, hsign⟩ :=
    p7S kB P0 V hV
      (fun i => convex_ball _ _) (fun i _ => e i) (fun i _ => he i) hell qO aDz
  let eW6 := ⋃ i, (c i).symm '' V i
  have bvf : IsOpen eW6 := by
    apply isOpen_iUnion
    intro i
    rw [← cFU i]
    apply (d i).toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target (hV i)
    change V i ⊆ (d i).target
    rw [bQl]
    exact bP9 i
  let O : TopologicalSpace.Opens G.f9.carrier := ⟨eW6, bvf⟩
  have hKO : K ⊆ eW6 := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨i, c i x, hi.2, (c i).left_inv hi.1⟩
  have j07 : eW6 ⊆ a3m := by
    intro x hx
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx
    exact b7a i z (hVU i hz)
  let inc : O → a3m := fun x => ⟨x.val, j07 x.property⟩
  have hinc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ inc :=
    iDJ a3m inc (Poincare.auM (𝓡 3) O)
  have gLM := Poincare.auM (𝓡 3) O
  let az9 (i : ℕ) : V i → O :=
    fun x => ⟨(c i).symm x, mem_iUnion.mpr ⟨i, x.val, x.property, rfl⟩⟩
  have edX (i : ℕ) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (az9 i) :=
    iDJ O (az9 i) (iDv i)
  have f1d (x : O) : ∃ i y, az9 i y = x := by
    obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.mp x.property
    exact ⟨i, ⟨z, hz⟩, Subtype.ext hzx⟩
  let gO := G.adP.atF
    (Subtype.val : O → G.f9.carrier) gLM
  let h (k : ℕ) (t : ℝ) := ((P0 (sigma k)).metric t).atF inc hinc
  have ifx (k : ℕ) (t : ℝ) (i : ℕ) (x : V i) (v w : TangentSpace (𝓡 3) x) :
      (h k t).inner (az9 i x) (mfderiv (𝓡 3) (𝓡 3) (az9 i) x v)
        (mfderiv (𝓡 3) (𝓡 3) (az9 i) x w) =
      ((P0 (sigma k)).metric t).c7 (param i) x v w := by
    have hd := mfderiv_comp x ((hinc (az9 i x)).mdifferentiableAt (by simp))
      ((edX i x).mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) (e i) x =
      (mfderiv (𝓡 3) (𝓡 3) inc (az9 i x)).comp
        (mfderiv (𝓡 3) (𝓡 3) (az9 i) x) at hd
    have hp := cRn (fun _ : Unit => V i) (fun _ => hV i)
      (i := ()) x ((he i).contMDiff x)
    change ((P0 (sigma k)).metric t).inner (inc (az9 i x))
        (mfderiv (𝓡 3) (𝓡 3) inc (az9 i x)
          (mfderiv (𝓡 3) (𝓡 3) (az9 i) x v))
        (mfderiv (𝓡 3) (𝓡 3) inc (az9 i x)
          (mfderiv (𝓡 3) (𝓡 3) (az9 i) x w)) =
      ((P0 (sigma k)).metric t).inner (param i x)
        (mfderiv (𝓡 3) (𝓡 3) (param i) x v) (mfderiv (𝓡 3) (𝓡 3) (param i) x w)
    rw [show param i x = e i x from a6H _ _ (i := ()) _ _, hp]
    exact congrArg₂ (fun a b => ((P0 (sigma k)).metric t).inner (e i x) a b)
      (congrArg (fun A => A v) hd).symm (congrArg (fun A => A w) hd).symm
  have abE : ∀ t ∈ J, ∀ i (x : V i) (v w : TangentSpace (𝓡 3) x),
      Tendsto (fun k => (h k t).inner (az9 i x)
        (mfderiv (𝓡 3) (𝓡 3) (az9 i) x v)
        (mfderiv (𝓡 3) (𝓡 3) (az9 i) x w)) atTop
          (𝓝 (((L i).flow.metric t).inner x v w)) := by
    intro t ht i x v w
    have hl := (L i).fgz kB (fun _ => he i) t ht x v w
    rw [hL i] at hl
    exact hl.congr' (Eventually.of_forall fun k => (ifx k t i x v w).symm)
  have b6x (i : ℕ) : TendstoUniformlyOn
      (fun k => ((P0 k).metric 0).c7 (psi i))
      (G.adP.c7 (c i).symm) atTop (C i) := by
    have nQ := G.mfj (j + 1) N
      (fun k => (P0 k).metric 0) yP (q i) (U i) (hU i) (cvC i)
      (psi i) (aad i) (dek i) 0 (C i) (a1D i) (hCU i)
    have hcoeff := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → EuclideanSpace ℝ (Fin 3))).comp_tendstoUniformlyOn nQ
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using! hcoeff
  have ySw : ∀ i (x : V i) (v w : TangentSpace (𝓡 3) x),
      ((L i).flow.metric 0).inner x v w = gO.inner (az9 i x)
        (mfderiv (𝓡 3) (𝓡 3) (az9 i) x v)
        (mfderiv (𝓡 3) (𝓡 3) (az9 i) x w) := by
    intro i x v w
    change Euc at v w
    have href := ((b6x i).tendsto_at (hVC i x.property)).comp oO.tendsto_atTop
    have mgL := ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (_ →L[ℝ] ℝ) v).continuous.tendsto _).comp href)
    have hl := (L i).fgz kB (fun _ => he i) 0 hzero x v w
    rw [hL i] at hl
    have mgM : Tendsto (fun k => ((P0 (sigma k)).metric 0).c7
        (psi i) x v w) atTop (𝓝 (((L i).flow.metric 0).inner x v w)) :=
      hl.congr' (Eventually.of_forall fun k => congrArg (fun Q => Q v w)
        (hcoeff (sigma k) 0 i x.property))
    have hid := tendsto_nhds_unique mgM mgL
    apply hid.trans
    let pO := aeT (fun _ : Unit => V i) (fun _ => hV i)
      (i := ()) (az9 i)
    have hpO : ContMDiffOn (𝓡 3) (𝓡 3) ∞ pO (V i) :=
      caY (fun _ : Unit => V i) (fun _ => hV i)
        (i := ()) (edX i).contMDiff
    have iJ : (Subtype.val : O → G.f9.carrier) ∘ pO =ᶠ[𝓝 x.val] (c i).symm := by
      filter_upwards [(hV i).mem_nhds x.property] with y hy
      change (pO (⟨y, hy⟩ : V i)).val = _
      rw [show pO (⟨y, hy⟩ : V i) = az9 i ⟨y, hy⟩ from
        a6H _ _ (i := ()) _ _]
    have hd := mfderiv_comp x.val ((gLM (pO x.val)).mdifferentiableAt (by simp))
      (((hpO x.val x.property).contMDiffAt ((hV i).mem_nhds x.property)).mdifferentiableAt
        (by simp))
    have hp := cRn (fun _ : Unit => V i) (fun _ => hV i)
      (i := ()) x ((edX i).contMDiff x)
    rw [iJ.mfderiv_eq, show pO x.val = az9 i x from
      a6H _ _ (i := ()) _ _, hp] at hd
    change G.adP.inner ((c i).symm x.val)
        (mfderiv (𝓡 3) (𝓡 3) (c i).symm x.val v)
        (mfderiv (𝓡 3) (𝓡 3) (c i).symm x.val w) =
      G.adP.inner (az9 i x).val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : O → G.f9.carrier) (az9 i x)
          (mfderiv (𝓡 3) (𝓡 3) (az9 i) x v))
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : O → G.f9.carrier) (az9 i x)
          (mfderiv (𝓡 3) (𝓡 3) (az9 i) x w))
    exact congrArg₂ (fun a b => G.adP.inner ((c i).symm x.val) a b)
      (congrArg (fun A => A v) hd) (congrArg (fun A => A w) hd)
  obtain ⟨FO, ySx, _, mgN⟩ := p7M
    0 hzero gO h (fun i => (L i).flow) az9 edX f1d abE ySw hsign
  let ed2 : Y → O := fun x => ⟨x.val, hKO (subset_closure x.property)⟩
  have j1g : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ed2 :=
    iDJ O ed2 (Poincare.auM (𝓡 3) Y)
  let F : bY 3 Y J := FO.caM ed2 j1g
    (fun t => ((FO.metric t).atF ed2 j1g).abj)
  have ySy : (F.metric 0).inner = g0.inner := by
    funext x
    ext v w
    change (FO.metric 0).inner (ed2 x)
        (mfderiv (𝓡 3) (𝓡 3) ed2 x v) (mfderiv (𝓡 3) (𝓡 3) ed2 x w) = _
    rw [ySx]
    have hd := mfderiv_comp x ((gLM (ed2 x)).mdifferentiableAt (by simp))
      ((j1g x).mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Y → G.f9.carrier) x =
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : O → G.f9.carrier) (ed2 x)).comp
        (mfderiv (𝓡 3) (𝓡 3) ed2 x) at hd
    exact congrArg₂ (fun a b => G.adP.inner x.val a b)
      (congrArg (fun A => A v) hd).symm (congrArg (fun A => A w) hd).symm
  have iDc (g1 g2 : RiemannianMetric 3 Y) (hi : g1.inner = g2.inner) : g1 = g2 := by
    cases g1
    cases g2
    cases hi
    rfl
  refine ⟨tau, kB, F, iDc _ _ ySy, ?_⟩
  intro t ht x
  exact ((F.connection t).bOd
    (FO.connection t) isOpen_univ j1g.contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)).mpr (mgN t ht (ed2 x))
end PoincareMT.M30
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
theorem yRP
    (S : aew.{u})
    (G : bep (ba7 S)
      (bDz S) 1)
    (j N k : ℕ) (hjk : j ≤ k + N) {W T B : ℝ} (hT : 0 < T)
    (E : aJN S (G.subsequence (k + N)) W T B 1) :
    let Y : TopologicalSpace.Opens G.f9.carrier :=
      ⟨G.exhaustion j, G.ae9 j⟩
    let b := fun x : G.f9.carrier => (G.embedding (k + N) x).val
    ∀ (P : bY 3 Y (Icc (-T) 0)),
      (∀ x : Y, b x.val ∈ S.aj2 (G.subsequence (k + N)) W) →
      (∀ s (hs : s ∈ Icc (-T) 0) (x : Y) (v w : TangentSpace (𝓡 3) x),
        (P.metric s).inner x v w = E.embedding.abL s hs (b x.val)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => b y.val) x v)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => b y.val) x w)) →
      ∀ s (hs : s ∈ Icc (-T) 0),
        let q := S.scale (G.subsequence (k + N))
        let t := (S.base (G.subsequence (k + N))).1 + s / q
        let X := ((S.flow (G.subsequence (k + N))).slice t).carrier
        let h := M13.ado
          ((S.flow (G.subsequence (k + N))).metric t) q
          (S.aez (G.subsequence (k + N)))
        let f := fun x : G.f9.carrier => E.embedding.forward s hs (b x)
        ∃ e : PartialDiffeomorph (𝓡 3) (𝓡 3) G.f9.carrier X ∞,
          e.source = G.exhaustion j ∧
          (e : G.f9.carrier → X) = f ∧
          e.target = f '' G.exhaustion j ∧
          (∀ (x : Y) (v w : TangentSpace (𝓡 3) x),
            (P.metric s).inner x v w = h.inner (e x.val)
              (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => e y.val) x v)
              (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => e y.val) x w)) ∧
          ∀ x : Y, (P.connection s).aF x =
            (S.flow (G.subsequence (k + N))).scalar
              (E.embedding.aaF s hs (b x.val)) / q := by
  classical
  intro Y b P himage hP s hs q t X h f
  let C := (S.flow (G.subsequence (k + N))).slice (S.base (G.subsequence (k + N))).1
  let J : mO := {
    domain := Icc (-T) 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨-T, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩,
      by linarith⟩ }
  let U : TopologicalSpace.Opens C.carrier :=
    ⟨S.aj2 (G.subsequence (k + N)) W,
      dVH S (G.subsequence (k + N)) W⟩
  have hb : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ b (G.exhaustion j) := by
    intro x
    exact (G.aRj (k + N)
      ⟨x.val, G.auQ hjk x.property⟩).comp (𝓡 3) C.carrier
        (Poincare.auM (𝓡 3)
          (Poincare.atD (EuclideanSpace ℝ (Fin 3))
            (S.base (G.subsequence (k + N))).2) (G.embedding (k + N) x.val))
  have hbY : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : Y => b y.val) := by
    intro x
    exact ((Poincare.auM (𝓡 3) Y x).comp
      (𝓡 3) C.carrier (hb ⟨x.val, x.property⟩)).contMDiffAt
  let c := Cylinder.baT (J := J) (U := U) E.embedding ⟨s, hs⟩
  let cD : PartialDiffeomorph (𝓡 3) (𝓡 3) C.carrier X ∞ := {
    toPartialEquiv := c.toPartialEquiv
    open_source := c.open_source
    open_target := c.open_target
    contMDiffOn_toFun := E.embedding.aa6 s hs
    contMDiffOn_invFun := E.embedding.yF s hs }
  have hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (G.exhaustion j) := by
    intro x
    exact (hb x).comp (𝓡 3) X
      (cD.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (himage ⟨x.val, x.property⟩))
  have hinj : InjOn f (G.exhaustion j) := by
    intro x hx y hy hxy
    have eW9 : b x = b y := by
      calc
        b x = E.embedding.inverse s hs (f x) :=
          (E.embedding.tA s hs (himage ⟨x, hx⟩)).symm
        _ = E.embedding.inverse s hs (f y) := congrArg (E.embedding.inverse s hs) hxy
        _ = b y := E.embedding.tA s hs (himage ⟨y, hy⟩)
    have hemb : G.embedding (k + N) x = G.embedding (k + N) y := Subtype.ext eW9
    have hsub : (⟨x, G.auQ hjk hx⟩ : G.exhaustion (k + N)) =
        ⟨y, G.auQ hjk hy⟩ := (G.bCJ (k + N)).injective hemb
    exact congrArg Subtype.val hsub
  let : Nonempty G.f9.carrier := ⟨G.base⟩
  let e := bcx.eTJ (G.ae9 j) f hinj hf
  refine ⟨e, rfl, rfl, rfl, ?_, ?_⟩
  · intro x v w
    have yI := (E.embedding.aa6 s hs (b x.val) (himage x)).contMDiffAt
      (U.isOpen.mem_nhds (himage x))
    have hd := mfderiv_comp x (yI.mdifferentiableAt (by simp))
      ((hbY x).mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) (fun y : Y => e y.val) x = _ at hd
    rw [hP s hs x v w]
    change _ = q * ((S.flow (G.subsequence (k + N))).metric t).inner (f x.val)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => e y.val) x v)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => e y.val) x w)
    rw [hd]
    rfl
  · intro x
    exact (Cylinder.j0N (J := J) (U := U) E.embedding
      (fun y : Y => b y.val) hbY himage P hP s hs x).1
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
theorem ySO
    (mg6 : p7B.{u})
    (hC : kD.{u}) {S : aew.{u}}
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (hbound : bDu S) :
    ∃ sigma : ℕ → ℕ, Qz sigma ∧
      ∃ R rho : ℕ → ℝ, ∃ N : ℕ → ℕ,
        (∀ j, 0 < rho j ∧ 2 * rho j < R j ∧ R j < 1) ∧
        (∀ k j, j ≤ k → Nonempty
          (axo (fun _ => ba7 S (sigma k))
            (bDz S (sigma k)) (-1) 1
            ((j : ℝ) + 1) (R j) (rho j) (1 / 4) (9 / 4) (N j))) ∧
        ∀ j m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ k in atTop,
          ∀ x ∈ (ba7 S (sigma k)).ball
              (bDz S (sigma k)) ((j : ℝ) + 1 + R j),
            (ba7 S (sigma k)).abj.aah
              m x ≤ D := by
  obtain ⟨K, gLS, gLT, hK, hv, hV, apj⟩ :=
    ySN hC H hbound
  choose R rho N jD atx hR llU using fun j =>
    mg6 3 (K := K j) (δ := 1) (v := gLS j) (V := gLT j)
      (by norm_num) (hK j) zero_lt_one (hv j) (hV j)
  have hcovers (j : ℕ) : ∀ᶠ k in atTop, Nonempty
      (axo (fun _ => ba7 S k)
        (bDz S k) (-1) 1 ((j : ℝ) + 1)
        (R j) (rho j) (1 / 4) (9 / 4) (N j)) := by
    filter_upwards [apj j] with k hk
    let : PreconnectedSpace (deo S k).carrier :=
      ⟨(deo S k).connected.isPreconnected⟩
    exact llU j (deo S k).carrier
      (ba7 S k) (ba7 S k).abj
      (bDz S k) ((j : ℝ) + 1) ((j : ℝ) + 3)
      (by positivity) (by linarith) hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
  obtain ⟨sigma, oO, hcover⟩ := Poincare.dBC hcovers
  refine ⟨sigma, oO, R, rho, N, fun j => ⟨jD j, atx j, hR j⟩, hcover, ?_⟩
  intro j m
  have aja : 0 < R j := (mul_pos zero_lt_two (jD j)).trans (atx j)
  obtain ⟨D, hD, htail⟩ := qaf
    hC H hbound ((j : ℝ) + 1 + R j) (by positivity) m
  exact ⟨D, hD.le, oO.tendsto_atTop.eventually htail⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem p9Z
    (S : aew.{u})
    (G : bep (ba7 S)
      (bDz S) 1)
    (D : aO G.adP) (K : Set G.f9.carrier)
    (hK : Qf K) :
    Qu
      (fun k x => (S.flow (G.subsequence k)).scalar
        ⟨(S.base (G.subsequence k)).1, (G.embedding k x).val⟩ / S.scale (G.subsequence k))
      D.aF atTop K := by
  simpa only [mg0] using
    G.fNX
      (fun k => (ba7 S k).abj) D K hK
theorem qab
    (S : aew.{u})
    (G : bep (ba7 S)
      (bDz S) 1)
    (D : aO G.adP) : D.aF G.base = 1 := by
  have h := (G.fNX
    (fun k => (ba7 S k).abj) D
    {G.base} isCompact_singleton).tendsto_at (mem_singleton G.base)
  have hsource (k : ℕ) :
      (ba7 S (G.subsequence k)).abj.aF
        (G.embedding k G.base) = 1 := by
    rw [G.ay7]
    exact ySz S (G.subsequence k) _
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (D.aF G.base)) := by
    simpa only [hsource] using h
  exact tendsto_nhds_unique hconst tendsto_const_nhds
theorem yRZ
    (hC : kD.{u}) {S : aew.{u}}
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (G : bep (ba7 S)
      (bDz S) 1)
    (D : aO G.adP)
    (aR7 : ∀ A : ℝ, 0 < A → ∃ l : ℕ, ∀ᶠ k in atTop,
      (ba7 S (G.subsequence k)).ball
        (bDz S (G.subsequence k)) A ⊆
          G.embedding k '' G.exhaustion l)
    {B : ℝ} (hbound : ∀ x : G.f9.carrier, D.aF x ≤ B) :
    Nonempty (eWV
      (bGt S G.subsequence G.ahP) kappa r₀) :=
  ySP hC H G.subsequence G.ahP
    G.f9 G.adP D (fun k x => (G.embedding k x).val)
    (ySA S G aR7)
    (p9Z S G D) hbound
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace nJ
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qo M] [Qv M]
  [T3Space M] [Qn M] {g : RiemannianMetric 3 M}
theorem wdm
    (A B : nJ g) (D : aO g) {C : ℝ} (hC : 0 < C)
    (hA : A.aan ≤ C) (hB : B.aan ≤ C)
    (hcover : A.carrier ∪ B.carrier = univ) (x : M) :
    au4 g univ * Real.sqrt (D.aF x) < c16 C := by
  have hx : x ∈ A.carrier ∪ B.carrier := by rw [hcover]; exact mem_univ x
  have hscalar : 0 < D.aF x := by
    rcases hx with hx | hx
    · rw [← A.connection.aMm D x]
      exact A.ahx x hx
    · rw [← B.connection.aMm D x]
      exact B.ahx x hx
  have yT := Real.sqrt_pos.mpr hscalar
  have hcancel : D.aF x ^ (-1 / 2 : ℝ) *
      Real.sqrt (D.aF x) = 1 := by
    rw [neg_div, Real.rpow_neg hscalar.le, ← Real.sqrt_eq_rpow,
      inv_mul_cancel₀ yT.ne']
  have hbound := mul_lt_mul_of_pos_right
    (A.lEC B D hC hA hB hcover x) yT
  simpa only [mul_assoc, hcancel, mul_one] using hbound
end nJ
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
namespace cuD
theorem lFj {δ ε : ℝ} {I : Set ℝ}
    (s : ℝ) {B : ℝ → abl}
    (hδ : 0 < δ) (hδε : δ ≤ ε) (hI : ∀ u ∈ I, u < 1)
    (hB : aiP δ I B)
    (hsub : MapsTo (fun t : ℝ => t + s) (Ioo (-ε⁻¹) ε⁻¹) (Ioo (-δ⁻¹) δ⁻¹)) :
    aiP ε I (fun u => pullback s (B u)) := by
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := hB
  refine ⟨fun u hu => fTb s (hsmooth u hu) hsub, bound,
    hbound.trans_le (pow_le_pow_left₀ hδ.le hδε 2), ?_⟩
  intro u hu z hz
  rw [in7]
  have horder : ⌊ε⁻¹⌋₊ ≤ ⌊δ⁻¹⌋₊ :=
    Nat.floor_mono ((inv_le_inv₀ (hδ.trans_le hδε) hδ).2 hδε)
  exact (aEd.dDj (hI u hu)
    (B u) (space s z) horder).trans (nQ u hu (space s z) (hsub hz))
end cuD
namespace a0P
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qo M] [Qv M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qn M]
theorem wfu
    (K : oz 3 M) (N : d9 (K.flow.metric 0))
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) (aHu : ε < 1 / 2)
    (hNδ : N.epsilon ≤ δ) (q : aZ) (s : ℝ)
    (hsub : MapsTo (fun t : ℝ => t + s) (Ioo (-ε⁻¹) ε⁻¹) (Ioo (-δ⁻¹) δ⁻¹))
    (hR : 0 < (K.flow.connection 0).aF (N.cO (q, s)))
    (lZ :
      let R := (K.flow.connection 0).aF (N.cO (q, s))
      aiP δ (Ioc (-1 : ℝ) 0) (fun u z v w =>
        R * oP (K.flow.metric (u / R)) N.cO z v w)) :
    ∃ Q : amh K 0 ε,
      Q.center = N.cO (q, s) ∧
      Q.duration = ((K.flow.connection 0).aF (N.cO (q, s)))⁻¹ ∧
      Q.adU.cO = N.cO ∘ bF2.space 1 s ∧
      Q.adU.connection = K.flow.connection 0 := by
  let R := (K.flow.connection 0).aF (N.cO (q, s))
  have hε : 0 < ε := hδ.trans_le hδε
  have cZx : MapsTo (fun t : ℝ => 1 * t + s)
      (Ioo (-ε⁻¹) ε⁻¹) (Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) := by
    intro t ht
    simpa only [one_mul] using aEd.bC8 N.epsilon_pos hNδ (hsub ht)
  have oD : bF2.space 1 s = cuD.space s := by
    funext z
    simp only [bF2.space, cuD.space, one_mul]
  have b5g := cuD.lFj s hδ hδε
    (fun u hu => by linarith [hu.2]) lZ hsub
  have adD : aiP ε (Ioc (-1 : ℝ) 0) (fun u z v w =>
      R * oP (K.flow.metric (u / R))
        (N.cO ∘ bF2.space 1 s) z v w) := by
    apply aiP.congr (B' := fun u => cuD.pullback s
      (fun z v w => R * oP (K.flow.metric (u / R))
        N.cO z v w)) ?_ b5g
    intro u _ z hz v w
    have hdom : cuD.space s z ∈ N.acG := by
      refine ⟨mem_univ _, ?_⟩
      simpa only [cuD.space, one_mul] using cZx hz
    have hf := (N.acz.contMDiffAt
      (N.aJf.mem_nhds hdom)).mdifferentiableAt (by simp)
    rw [oD, cuD.wfw
      (K.flow.metric (u / R)) N.cO s z hf]
    rfl
  have b6x : acF ε 0 (fun z v w =>
      R * oP (K.flow.metric 0)
        (N.cO ∘ bF2.space 1 s) z v w) := by
    obtain ⟨hsmooth, B, hB, hbound⟩ := adD
    have hz : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
    exact ⟨by simpa only [zero_div] using hsmooth 0 hz,
      B, hB, by simpa only [zero_div] using hbound 0 hz⟩
  let b9 := N.fSB (show (0 : ℝ) < 1 by norm_num) s cZx
    (K.flow.metric 0) (K.flow.connection 0) hε aHu q hR b6x
  have hmap : b9.cO = N.cO ∘ bF2.space 1 s := rfl
  let Q : amh K 0 ε := {
    agF := le_rfl
    center := N.cO (q, s)
    duration := R⁻¹
    cRJ := inv_pos.mpr hR
    d92 := inv_mul_cancel₀ hR.ne'
    adU := b9
    bhz := rfl
    aZU := rfl
    bPO := rfl
    aj0 := by simpa only [zero_add, hmap, R] using adD }
  exact ⟨Q, rfl, rfl, rfl, rfl⟩
end a0P
end PoincareMT
end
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
namespace aqw
open adY
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem we3
    (hconv : aqw G e)
    (nT : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2)
    (N : d9 (G.limit.flow.flow.metric 0))
    (hcompact : Qf (closure N.carrier)) (cQ : N.epsilon < 1 / 200)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ u ∈ Ioc (-1 : ℝ) 0, ∀ z : e8,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j : ℕ, j ≤ ⌊N.epsilon⁻¹⌋₊ →
        ‖iteratedFDeriv ℝ j (fun p =>
          aVP
            (oP ((S.term (G.subsequence k)).flow.flow.metric u)
              (G.aWz e N N.epsilon k)) z.1 z.2 p -
          aVP
            (oP (G.limit.flow.flow.metric u)
              N.cO) z.1 z.2 p) 0‖ ≤ η := by
  filter_upwards [hconv.we4
      nT N hcompact cQ hη,
    G.gDk e N hcompact] with k nQ aae u hu z hz j hj
  have heq := lFg
    ((S.term (G.subsequence k)).flow.flow.metric u) (G.limit.flow.flow.metric u)
    (G.aWz e N N.epsilon k) N.cO
    1 1 z.1 z.2 (isOpen_univ.prod isOpen_Ioo) ⟨mem_univ _, hz⟩
    aae.2.2.1 N.acz j
  simp only [one_mul, one_smul] at heq
  rw [heq]
  exact nQ u hu z hz j hj
theorem we5
    (hconv : aqw G e)
    (nT : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2)
    (N : d9 (G.limit.flow.flow.metric 0))
    (hcompact : Qf (closure N.carrier)) (cQ : N.epsilon < 1 / 200)
    (lZ : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun u => oP (G.limit.flow.flow.metric u) N.cO)) :
    ∀ᶠ k in atTop, aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun u => oP ((S.term (G.subsequence k)).flow.flow.metric u)
        (G.aWz e N N.epsilon k)) := by
  apply bmS.peB
    N.epsilon_pos lZ
  · filter_upwards [G.lFh e N hcompact] with k hk u hu
    simpa only [one_mul] using hk u 1
  · exact fun _ hη => hconv.we3
      nT N hcompact cQ hη
end aqw
end PoincareMT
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
namespace aqw
open adY
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem wfn
    (hconv : aqw G e)
    (nT : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2)
    (N : d9 (G.limit.flow.flow.metric 0))
    (hcompact : Qf (closure N.carrier)) (cQ : N.epsilon < 1 / 200)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ z : e8,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j : ℕ, j ≤ ⌊N.epsilon⁻¹⌋₊ →
        ‖iteratedFDeriv ℝ j (fun p =>
          aVP (fun z v w =>
            ((S.term (G.subsequence k)).flow.flow.connection 0).aF
                ((e k).toFun (0, N.center)).2 *
              oP ((S.term (G.subsequence k)).flow.flow.metric 0)
                (G.aWz e N N.epsilon k) z v w) z.1 z.2 p -
          aVP (fun z v w =>
            (G.limit.flow.flow.connection 0).aF N.center *
              oP (G.limit.flow.flow.metric 0)
                N.cO z v w) z.1 z.2 p) 0‖ ≤ η := by
  have hprod := hconv.gDj
    (fun k t ht x hx => nT k t 0 x ht le_rfl hx) N.center
  have hp : Tendsto (fun k : ℕ => (k, N.center)) atTop (atTop ×ˢ 𝓝 N.center) :=
    tendsto_id.prodMk tendsto_const_nhds
  have hscalar := hprod.comp hp
  filter_upwards [hconv.wfo
      nT N hcompact cQ hscalar hη,
    G.gDk e N hcompact] with k nQ aae z hz j hj
  rw [lFg
    ((S.term (G.subsequence k)).flow.flow.metric 0) (G.limit.flow.flow.metric 0)
    (G.aWz e N N.epsilon k) N.cO
    _ _ z.1 z.2 (isOpen_univ.prod isOpen_Ioo) ⟨mem_univ _, hz⟩
    aae.2.2.1 N.acz j]
  exact nQ z hz j hj
theorem inP
    (hconv : aqw G e)
    (nT : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2)
    (N : d9 (G.limit.flow.flow.metric 0))
    (hcompact : Qf (closure N.carrier)) (cQ : N.epsilon < 1 / 200) :
    ∀ᶠ k in atTop, acF N.epsilon 0 (fun z v w =>
      ((S.term (G.subsequence k)).flow.flow.connection 0).aF
          ((e k).toFun (0, N.center)).2 *
        oP ((S.term (G.subsequence k)).flow.flow.metric 0)
          (G.aWz e N N.epsilon k) z v w) := by
  exact bmS.wfp N.epsilon_pos
    (G.wfm N)
    (G.we9 e N hcompact)
    (fun _ hη => hconv.wfn nT N hcompact cQ hη)
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aqw
open adY
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem wfx
    (hconv : aqw G e)
    (nT : ∀ k (a b : ℝ) (x : G.limit.carrier.carrier),
      a ≤ 0 → b ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (a, x)).2 = ((e k).toFun (b, x)).2)
    (N : d9 (G.limit.flow.flow.metric 0))
    (hcompact : Qf (closure N.carrier)) (cQ : N.epsilon < 1 / 200)
    {r : ℝ} (hr : 0 < r) {ι : Type*} {l : Filter ι}
    (index : ι → ℕ) (hindex : Tendsto index l atTop)
    {s : ι → ℝ} (hs : Tendsto s l (𝓝 r)) {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ i in l, ∀ u ∈ Ioc (-1 : ℝ) 0, ∀ z : e8,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j : ℕ, j ≤ ⌊N.epsilon⁻¹⌋₊ →
        ‖iteratedFDeriv ℝ j (fun p =>
          aVP (fun z v w => s i *
            oP ((S.term (G.subsequence (index i))).flow.flow.metric (u / s i))
              (G.aWz e N N.epsilon (index i)) z v w) z.1 z.2 p -
          aVP (fun z v w => r *
            oP (G.limit.flow.flow.metric (u / r))
              N.cO z v w) z.1 z.2 p) 0‖ ≤ eta := by
  have hdelta : 0 < eta / (4 * r) := div_pos jh (mul_pos (by norm_num) hr)
  have sW : ∀ᶠ i in l, s i ∈ Icc (r / 2) (2 * r) :=
    hs.eventually (Icc_mem_nhds (by linarith) (by linarith))
  filter_upwards [sW,
    hindex.eventually (hconv.wfy
      nT N hcompact cQ (J := Icc (-2 / r) 0) isCompact_Icc
      (fun _ ht => ht.2) hdelta),
    G.limit.flow.flow.wfz
      N hcompact cQ hr hs (half_pos jh),
    hindex.eventually (G.gDk e N hcompact)]
    with i hsi z8 abE aae u hu z hz j hj
  have hpos : 0 < s i := (half_pos hr).trans_le hsi.1
  have htime : u / s i ∈ Icc (-2 / r) 0 := by
    refine ⟨(le_div_iff₀ hpos).mpr ?_, div_nonpos_of_nonpos_of_nonneg hu.2 hpos.le⟩
    have hneg : -2 / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hr.le
    have hbound := mul_le_mul_of_nonpos_left hsi.1 hneg
    have heq : (-2 / r) * (r / 2) = (-1 : ℝ) := by field_simp
    rw [heq] at hbound
    exact hbound.trans hu.1.le
  rw [lFg
    ((S.term (G.subsequence (index i))).flow.flow.metric (u / s i))
    (G.limit.flow.flow.metric (u / r))
    (G.aWz e N N.epsilon (index i)) N.cO
    (s i) r z.1 z.2 (isOpen_univ.prod isOpen_Ioo) ⟨mem_univ _, hz⟩
    aae.2.2.1 N.acz j]
  let f := aku N z.1 z.2
  let gDl := (G.aWz e N N.epsilon (index i)) ∘
    aw9 z.1 z.2
  let A := ((S.term (G.subsequence (index i))).flow.flow.metric (u / s i)).aiY
    gDl
  let B := (G.limit.flow.flow.metric (u / s i)).aiY f
  let C := (G.limit.flow.flow.metric (u / r)).aiY f
  have hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (0 : E) :=
    a9g N z.1 z.2 (bmU N hz)
  have hzero : aw9 z.1 z.2 (0 : E) ∈ N.acG := by
    simpa only [dTs] using (show z ∈ N.acG from ⟨mem_univ _, hz⟩)
  have bq6 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ gDl (0 : E) :=
    (aae.2.2.1.contMDiffAt (N.aJf.mem_nhds hzero)).comp 0
      (dcx z.1 z.2 0)
  have hA : ContDiffAt ℝ ∞ A (0 : E) :=
    ((S.term (G.subsequence (index i))).flow.flow.metric (u / s i)).b4O
      bq6
  have hB : ContDiffAt ℝ ∞ B (0 : E) :=
    (G.limit.flow.flow.metric (u / s i)).b4O hf
  have hC : ContDiffAt ℝ ∞ C (0 : E) :=
    (G.limit.flow.flow.metric (u / r)).b4O hf
  have dbQ : ‖iteratedFDeriv ℝ j (fun y => A y - B y) 0‖ ≤ eta / (4 * r) :=
    z8 (u / s i) htime z hz j hj
  have fTc : ‖iteratedFDeriv ℝ j (fun y => s i • B y - r • C y) 0‖ ≤ eta / 2 :=
    abE u ⟨hu.1.le, hu.2⟩ z hz j hj
  change ‖iteratedFDeriv ℝ j (fun y => s i • A y - r • C y) 0‖ ≤ eta
  have hsplit : (fun y => s i • A y - r • C y) =
      (fun y => s i • (A y - B y) + (s i • B y - r • C y)) := by
    funext y
    rw [smul_sub]
    abel
  rw [hsplit, fun_iteratedFDeriv_add_apply
    (((hA.sub hB).const_smul (s i)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤)))
    (((hB.const_smul (s i)).sub (hC.const_smul r)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤))),
    iteratedFDeriv_const_smul_apply'
      ((hA.sub hB).of_le (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤)))]
  calc
    _ ≤ ‖s i • iteratedFDeriv ℝ j (fun y => A y - B y) 0‖ +
        ‖iteratedFDeriv ℝ j (fun y => s i • B y - r • C y) 0‖ := norm_add_le _ _
    _ = s i * ‖iteratedFDeriv ℝ j (fun y => A y - B y) 0‖ +
        ‖iteratedFDeriv ℝ j (fun y => s i • B y - r • C y) 0‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    _ ≤ (2 * r) * (eta / (4 * r)) + eta / 2 :=
      add_le_add (mul_le_mul hsi.2 dbQ (norm_nonneg _) (by positivity)) fTc
    _ = eta := by field_simp; ring
theorem wfA
    (hconv : aqw G e)
    (nT : ∀ k (a b : ℝ) (x : G.limit.carrier.carrier),
      a ≤ 0 → b ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (a, x)).2 = ((e k).toFun (b, x)).2)
    (N : d9 (G.limit.flow.flow.metric 0))
    (hcompact : Qf (closure N.carrier)) (cQ : N.epsilon < 1 / 200)
    {r : ℝ} (hr : 0 < r)
    (lZ : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun u z v w => r * oP (G.limit.flow.flow.metric (u / r))
        N.cO z v w))
    {ι : Type*} {l : Filter ι} (index : ι → ℕ) (hindex : Tendsto index l atTop)
    {s : ι → ℝ} (hs : Tendsto s l (𝓝 r)) :
    ∀ᶠ i in l, aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun u z v w => s i *
        oP ((S.term (G.subsequence (index i))).flow.flow.metric (u / s i))
          (G.aWz e N N.epsilon (index i)) z v w) := by
  apply bmS.peB
    N.epsilon_pos lZ
  · filter_upwards [hindex.eventually
      (G.lFh e N hcompact)] with i hi u _
    exact hi (u / s i) (s i)
  · exact fun _ jh => hconv.wfx
      nT N hcompact cQ hr index hindex hs jh
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
attribute [local instance] bY.aMS bY.aTa
  oz.cbE oz.dDq
section Lift
variable {M : Type v} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qo M] [Qv M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qn M]
  {K : oz 3 M}
private theorem lDD (K : oz 3 M)
    (f : aZ × ℝ → ULift.{u} M)
    (hf : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f)
    (t : ℝ) (p : aZ × ℝ)
    (a b : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) p) :
    (K.flow.metric t).inner ((f p).down)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (ULift.down ∘ f) p a)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (ULift.down ∘ f) p b) =
      (K.ulift.flow.metric t).inner (f p)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f p a)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f p b) := by
  let d : ULift.{u} M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := Poincare.Manifold.bdh (𝓡 3) M
  change (K.flow.metric t).inner (d (f p))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (d ∘ f) p a)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (d ∘ f) p b) = _
  rw [mfderiv_comp p (d.mdifferentiable (by simp) (f p)) (hf.mdifferentiable (by simp) p)]
  rfl
def bfV.inq
    (C : bfV (K.ulift : oz 3 (ULift.{u} M))) :
    bfV K where
  sphere := C.sphere
  identification := C.identification.trans (Poincare.Manifold.bdh (𝓡 3) M)
  bTz := by
    intro t ht p a b
    change (K.flow.metric t).inner ((C.identification p).down)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (ULift.down ∘ C.identification) p a)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (ULift.down ∘ C.identification) p b) = _
    rw [lDD K C.identification C.identification.contMDiff]
    exact C.bTz t ht p a b
def bvY.inq
    (C : bvY
      (K.ulift : oz 3 (ULift.{u} M))) :
    bvY K := by
  let d : ULift.{u} M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := Poincare.Manifold.bdh (𝓡 3) M
  refine {
    sphere := C.sphere
    cover := d ∘ C.cover
    a5J := d.surjective.comp C.a5J
    aY4 := fun x =>
      (C.aY4 x).comp (𝓡 3) M (d.isLocalDiffeomorph _)
    bTA := fun p q => d.injective.eq_iff.trans (C.bTA p q)
    do8 := d.symm.toHomeomorph.trans C.do8
    jJN := ?_
    bTz := ?_ }
  · intro p
    change C.do8 (d.symm (d (C.cover p))) = _
    rw [d.symm_apply_apply]
    exact C.jJN p
  · intro t ht p a b
    change (K.flow.metric t).inner ((C.cover p).down)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (ULift.down ∘ C.cover) p a)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (ULift.down ∘ C.cover) p b) = _
    rw [lDD K C.cover C.aY4.contMDiff]
    exact C.bTz t ht p a b
def ais.inq
    (C : ais
      (K.ulift : oz 3 (ULift.{u} M))) :
    ais K := by
  let d : ULift.{u} M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := Poincare.Manifold.bdh (𝓡 3) M
  refine {
    sphere := C.sphere
    cmR := C.cmR
    fSp := C.fSp
    fSq := C.fSq
    cover := d ∘ C.cover
    a5J := d.surjective.comp C.a5J
    aY4 := fun x =>
      (C.aY4 x).comp (𝓡 3) M (d.isLocalDiffeomorph _)
    bTA := fun p q => d.injective.eq_iff.trans (C.bTA p q)
    bTz := ?_
    puncture := C.puncture
    jJO := d.symm.toHomeomorph.trans C.jJO
    eR4 := {
      cover := d ∘ C.eR4.cover
      image_eq := ?_
      fibers := fun x y hx hy =>
        d.injective.eq_iff.trans (C.eR4.fibers x y hx hy)
      aHq := fun x =>
        (C.eR4.aHq x).comp (𝓡 3) M
          (d.isLocalDiffeomorph _) } }
  · intro t ht p a b
    change (K.flow.metric t).inner ((C.cover p).down)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (ULift.down ∘ C.cover) p a)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (ULift.down ∘ C.cover) p b) = _
    rw [lDD K C.cover C.aY4.contMDiff]
    exact C.bTz t ht p a b
  · rw [image_comp, C.eR4.image_eq]
    exact image_univ_of_surjective d.surjective
theorem pca
    {t : ℝ} (hpos : bTx
      (K.ulift : oz 3 (ULift.{u} M)) t) :
    (K.flow.connection t).bR0 := by
  let d : ULift.{u} M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := Poincare.Manifold.bdh (𝓡 3) M
  have hi : ame (K.flow.metric t) (K.ulift.flow.metric t) d.symm 1 :=
    K.flow.lDE t
  intro x a b ha hb hab
  have d7 (v w : Qh (𝓡 3) x) :
      (K.ulift.flow.metric t).inner (d.symm x)
        (mfderiv (𝓡 3) (𝓡 3) d.symm x v) (mfderiv (𝓡 3) (𝓡 3) d.symm x w) =
        (K.flow.metric t).inner x v w := by simpa only [one_mul] using hi x v w
  have hp := hpos (d.symm x) _ _
    ((d7 a a).trans ha) ((d7 b b).trans hb) ((d7 a b).trans hab)
  have hsec := Homothety.dkO
    (K.flow.metric t) (K.ulift.flow.metric t) d.symm 1 zero_lt_one hi
    (K.flow.connection t) (K.ulift.flow.connection t) x a b
  rw [hsec, div_one] at hp
  exact hp
end Lift
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
theorem v9p
    (fSM : ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
      [Qo M] [Qv M] [T2Space M] [T3Space M]
      [SecondCountableTopology M] [Qn M] (K : oz 3 M),
      (∀ t : ℝ, t ≤ 0 → bTx K t) ∨
        Nonempty (bfV K) ∨
        Nonempty (bvY K) ∨
        Nonempty (ais K)) :
    fSL := by
  intro kappa K
  rcases fSM (K.flow.ulift : oz 3 (ULift.{u} K.carrier.carrier)) with
    hpos | aaW | bLX | d97
  · exact Or.inl (fun t ht => pca (hpos t ht))
  · obtain ⟨C⟩ := aaW
    exact Or.inr (Or.inl ⟨C.inq⟩)
  · obtain ⟨C⟩ := bLX
    exact Or.inr (Or.inr (Or.inl ⟨C.inq⟩))
  · obtain ⟨C⟩ := d97
    exact Or.inr (Or.inr (Or.inr ⟨C.inq⟩))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
theorem v93
    (P : a6Q.{u})
    (eaf : fSL)
    {kappa D : ℝ} (aaS : 0 < kappa) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : awl kappa,
      NoncompactSpace K.carrier.carrier →
      (∃ aWA : RiemannianMetric.aHG (K.flow.flow.metric 0),
        aWA.center = K.base) →
      ∀ x ∈ (K.flow.flow.metric 0).ball K.base D,
      ∀ v w : Qh (𝓡 3) x, LinearIndependent ℝ ![v, w] →
        c < (K.flow.flow.connection 0).oH x v w := by
  classical
  by_contra h
  push Not at h
  have hbad (k : ℕ) := h (1 / ((k : ℝ) + 1)) (by positivity)
  choose K amp dTh x hx v w hind aKA using hbad
  let S : ami kappa := ⟨aaS, K⟩
  obtain ⟨L⟩ := P.cSn ⟨kappa, aaS, S⟩
  have mo := L.cmU.v94
    eaf amp dTh
  obtain ⟨c, hc, cQc⟩ :=
    L.cmU.pb6 mo hD
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  obtain ⟨k, hk, bV5⟩ := (cQc.and
    (L.convergence.ahP.tendsto_atTop.eventually
      (eventually_ge_atTop n))).exists
  have hnk : (n : ℝ) ≤ L.convergence.subsequence k := by exact_mod_cast bV5
  have cQ : 1 / ((L.convergence.subsequence k : ℝ) + 1) < c :=
    (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn
  have abo := hk (x (L.convergence.subsequence k)) (hx (L.convergence.subsequence k))
    (v (L.convergence.subsequence k)) (w (L.convergence.subsequence k))
    (hind (L.convergence.subsequence k))
  exact (not_lt_of_ge (aKA (L.convergence.subsequence k))) (cQ.trans abo)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl bY.bZx
  bY.bZy
theorem wal
    (P : a6Q.{u})
    {epsilon : ℝ} (hε : 0 < epsilon) (au7 : epsilon < 1 / 4) :
    ∃ L : ℝ, 0 < L ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qo M] [Qv M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qn M]
        (K : oz 3 M)
        (_hnoncompact : ¬ Qf (univ : Set M))
        (aWA : RiemannianMetric.aHG (K.flow.metric 0))
        (b9 : d9 (K.flow.metric 0)) (q : M),
        b9.epsilon ≤ buV →
        Real.sqrt ((K.flow.connection 0).aF q) *
          ((K.flow.metric 0).edist b9.center q).toReal ≤ 1 →
        Real.sqrt ((K.flow.connection 0).aF q) * b9.scale ≤ 2 →
        L < Real.sqrt ((K.flow.connection 0).aF q) *
          ((K.flow.metric 0).edist aWA.center q).toReal →
        ∃ N : amh K 0 epsilon, N.center = q := by
  obtain ⟨kappa, aaS, aUG⟩ := P.boU
  obtain ⟨L, hL, wam⟩ := v9D P
    (kappa := kappa) (B := 2) (eu8 := 1) aaS hε au7
    (by norm_num) (by norm_num)
  refine ⟨L, hL, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K amp aWA b9 q cQ iJ jg acH
  let : NoncompactSpace M := not_compactSpace_iff.mp fun hcompact =>
    amp (isCompact_univ_iff.mpr hcompact)
  let K' : oz 3 M := {
    K with
    kappa := kappa
    aqS := aaS
    asd := aUG K (K.dDh amp) }
  obtain ⟨A⟩ := P.normalization M K' q 0 le_rfl
  have htarget : aBl A.target.flow kappa := by
    have hk : A.target.kappa = kappa := A.dTi
    rw [← hk]
    exact A.target.asd
  let B := A.target.toSmallBased q aaS htarget A.bk0
  let eag := A.target.lDv q aaS htarget A.bk0
    (A.lDw aWA)
  obtain ⟨jKC, oQ, gCS, hcenter⟩ := A.v9w b9
  let jKD := A.target.jKv q aaS htarget A.bk0 jKC
  have wan : NoncompactSpace B.carrier.carrier :=
    (Poincare.Topology.SecondCountable.bBI M).isClosedEmbedding.noncompactSpace
  have aEn : jKD.epsilon ≤ buV := by
    change jKC.epsilon ≤ buV
    rw [oQ]
    exact cQ
  have bpW : ((B.flow.flow.metric 0).edist jKD.center B.base).toReal ≤ 1 := by
    change ((A.target.flow.shrink.metric 0).edist
      (equivShrink M jKC.center) (equivShrink M q)).toReal ≤ 1
    rw [bY.cj6, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      A.toReal_edist_zero, hcenter, A.baS]
    exact iJ
  have bvy : jKD.scale ≤ 2 := by
    change jKC.scale ≤ 2
    rw [gCS, A.baS]
    exact jg
  have dL3 : L < ((B.flow.flow.metric 0).edist eag.center B.base).toReal := by
    change L < ((A.target.flow.shrink.metric 0).edist
      (equivShrink M aWA.center) (equivShrink M q)).toReal
    rw [bY.cj6, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      A.toReal_edist_zero, A.baS]
    exact acH
  obtain ⟨N, hN⟩ := A.target.inw q aaS htarget
    A.bk0 (wam B wan eag jKD aEn bpW bvy dL3)
  let N' := A.gCB le_rfl N hN
  exact ⟨{ N' with }, rfl⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.al3
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.abd
  bY.aK7 bY.aK8 bY.aK9
theorem wjY
    (hC : kD.{u}) {ε : ℝ} (hε : 0 < ε) (aHu : ε < 1 / 2) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (C : ℕ → d5.{u} 3) (I : ℕ → Set ℝ)
        (F : ∀ k, bY 3 (C k).carrier (I k))
        (p : ∀ k, (C k).carrier) (A radius : ℕ → ℝ),
        Tendsto A atTop atTop → Tendsto radius atTop atTop →
        (∀ k, IsOpen (I k)) →
        (∀ k, Icc (-A k) 0 ⊆ interior (I k)) →
        (∀ k, ∀ t ∈ Icc (-A k) 0, mC ((F k).metric t)) →
        (∀ k, ∀ t ∈ Icc (-A k) 0, ∀ x : (C k).carrier,
          ((F k).connection t).aaO x) →
        (∀ k, ∀ t ∈ Icc (-A k) 0,
          ∀ x ∈ ((F k).metric 0).ball (p k) (radius k),
            ((F k).connection t).aF x ≤ 4) →
        (∀ k, ((F k).connection 0).aF (p k) = 1) →
        (∀ k, ∀ t ∈ Icc (-A k) 0, ((F k).connection t).aF (p k) ≤ 1) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ η →
      ∀ G : al3 (fun k => (C k).shrink)
        (fun k t => (F k).shrink.metric (t - δ))
        (fun k => equivShrink (C k).carrier (p k)) δ,
        G.f9.aio (G.m4.metric 0) →
      ∀ (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
        (q : aZ), Φ (q, 0) = G.base →
        (fun z v w => (G.m4.connection 0).aF G.base *
          oP (G.m4.metric 0) Φ z v w) = ada 0 →
        ∀ᶠ i in atTop, ∃ N : d9 ((F (G.subsequence i)).metric 0),
          N.epsilon = ε ∧ N.scale = 1 ∧ N.center = p (G.subsequence i) ∧
          N.connection = (F (G.subsequence i)).connection 0 ∧
          N.cO = (fun z => (equivShrink (C (G.subsequence i)).carrier).symm
            (G.embedding i (Φ z))) := by
  obtain ⟨D, hD, wjZ⟩ :=
    bY.pgr hC
      (m := 2) (by norm_num)
  obtain ⟨θ, hθ, ach⟩ :=
    adL.wj0
      hC hε aHu hD.le
  let η := min θ (min 1 (1 / (2 * D)))
  have hη : 0 < η := lt_min hθ (lt_min (by norm_num) (by positivity))
  refine ⟨η, hη, ?_⟩
  intro C I F p A radius hA aao hopen hI hcomplete yZ hscalar aC5
    hbase δ hδ hδη G cmX Φ q hq aeV
  have hδθ : δ ≤ θ := hδη.trans (min_le_left _ _)
  have aBe : δ ≤ 1 := hδη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδD : δ ≤ 1 / (2 * D) :=
    hδη.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hDδ : D * δ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * D)).mp hδD
    nlinarith
  obtain ⟨hlo, hhi⟩ := wjZ C I F p A radius hA aao hI hcomplete yZ
    hscalar aC5 hbase hδ aBe G
  have kF : (1 / 2 : ℝ) ≤ (G.m4.connection 0).aF G.base := by
    linarith
  have o8 : 1 - (G.m4.connection 0).aF G.base ≤ D * δ := by
    linarith
  let d6b := fun k => (F k).shrink.bd3 δ
  obtain ⟨a, b, ha, hb, hbδ, _⟩ := cmY hδ
    isCompact_singleton (singleton_subset_iff.mpr hδ)
  obtain ⟨N, hN⟩ := dpi
    (G.ahP.tendsto_atTop.eventually
      (bY.fTp I A hA hI δ a b hbδ))
  let W := window (C := fun k => (C k).shrink) d6b G (ha.trans hb) hbδ.le N hN
  let σ : ℕ → ℕ := fun k => G.subsequence (k + N)
  have hσ : Tendsto σ atTop atTop :=
    G.ahP.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  let Ψ := fun k => (Poincare.Manifold.buK (𝓡 3) (C (σ k)).carrier).symm
  have akj := ach W ⟨ha, hb⟩ cmX Φ q hq (fun k => C (σ k))
    (fun k => I (σ k)) (fun k => F (σ k)) Ψ
    (A ∘ σ) (radius ∘ σ) (hA.comp hσ) (aao.comp hσ)
    (fun k => hopen (σ k)) (fun k => hI (σ k))
    (fun k => hcomplete (σ k)) (fun k => yZ (σ k))
    (fun k t ht x hx => hscalar (σ k) t ht x (by
      change x ∈ ((F (σ k)).metric 0).ball
        ((equivShrink (C (σ k)).carrier).symm
          (equivShrink (C (σ k)).carrier (p (σ k)))) (radius (σ k)) at hx
      simpa only [Equiv.symm_apply_apply] using hx))
    (fun k => by
      change ((F (σ k)).connection 0).aF
        ((equivShrink (C (σ k)).carrier).symm
          (equivShrink (C (σ k)).carrier (p (σ k)))) = 1
      simpa only [Equiv.symm_apply_apply] using aC5 (σ k))
    hδ aBe hδθ kF hhi o8
    (fun k x v w => by
      change ((F (σ k)).shrink.metric (0 - δ)).inner x v w = _
      rw [zero_sub]
      rfl) aeV
  have htail : ∀ᶠ i in atTop,
      ∃ N' : d9 ((F (G.subsequence (i + N))).metric 0),
        N'.epsilon = ε ∧ N'.scale = 1 ∧ N'.center = p (G.subsequence (i + N)) ∧
        N'.connection = (F (G.subsequence (i + N))).connection 0 ∧
        N'.cO =
          (fun z => (equivShrink (C (G.subsequence (i + N))).carrier).symm
            (G.embedding (i + N) (Φ z))) := by
    filter_upwards [akj] with i hi
    obtain ⟨N', hε', jg, hcenter, aeS, hmap, _, _⟩ := hi
    refine ⟨N', hε', jg, ?_, aeS, hmap⟩
    change N'.center = (equivShrink (C (G.subsequence (i + N))).carrier).symm
      (equivShrink (C (G.subsequence (i + N))).carrier (p (G.subsequence (i + N))))
      at hcenter
    simpa only [Equiv.symm_apply_apply] using hcenter
  rw [← map_add_atTop_eq_nat N]
  exact htail
end PoincareMT.al3
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.d9
theorem lnl :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qo M] [Qv M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon = N.epsilon →
      N'.center ∈ closure (N.region 0 N.epsilon⁻¹) →
      N'.center ∉ N.carrier →
      closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) ⊆ N'.carrier := by
  obtain ⟨avU, hS, cIk, jg⟩ :=
    b1i.{u} (α := 1 / 100) (by norm_num)
  let B := Real.sqrt 2 * (Real.pi + 1)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hden : 0 < 1000 * (B + 1) := by positivity
  refine ⟨min avU (1 / (1000 * (B + 1))),
    lt_min hS (div_pos zero_lt_one hden), (min_le_left _ _).trans cIk, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hepsilon hy aoF
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qh (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let L := N.epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr N.epsilon_pos
  have hr : 0 < N.scale := N.iO
  have hNs : N.epsilon ≤ avU := hN.trans (min_le_left _ _)
  have hcap : N.epsilon ≤ 1 / 200 := hNs.trans cIk
  have cQ : N.epsilon ≤ 1 / (1000 * (B + 1)) := hN.trans (min_le_right _ _)
  have hBL : B ≤ L / 1000 := by
    have h := (le_div_iff₀ hden).mp cQ
    have hBe : B * N.epsilon ≤ 1 / 1000 := by nlinarith [N.epsilon_pos]
    calc
      B ≤ (1 / 1000) / N.epsilon := (le_div_iff₀ N.epsilon_pos).mpr hBe
      _ = L / 1000 := by dsimp only [L]; ring
  have hb : (99 : ℝ) / 100 ≤ Real.sqrt (1 - N.epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hp : Real.sqrt (1 + N.epsilon) ≤ (101 : ℝ) / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hc := (N'.aDr N'.center).mp N'.aay
  have hinter : (N.carrier ∩ N'.carrier).Nonempty := by
    obtain ⟨z, hz', hz⟩ := mem_closure_iff.mp hy N'.carrier N'.rO hc.1
    exact ⟨z, hz.1, hz'⟩
  have hratio := (jg N N' hNs (by rw [hepsilon]; exact hNs) hinter).2
  have b5Z : (99 : ℝ) / 100 * N.scale ≤ N'.scale :=
    ((lt_div_iff₀ N.iO).mp
      (show (99 : ℝ) / 100 < N'.scale / N.scale by
        linarith [(abs_lt.mp hratio).1])).le
  have hbound : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆
      {z | g.edist z N'.center ≤
        ENNReal.ofReal ((50601 : ℝ) / 100000 * N.scale * L)} := by
    intro z hz
    have hu := N.dRq hz.1 hy aoF
    apply hu.trans (ENNReal.ofReal_le_ofReal ?_)
    change N.scale * Real.sqrt (1 + N.epsilon) *
      (L - (N.dD z).2 + B) ≤ _
    calc
      _ ≤ N.scale * Real.sqrt (1 + N.epsilon) * (L / 2 + B) :=
        mul_le_mul_of_nonneg_left (by linarith [hz.2.1])
          (mul_nonneg N.iO.le (Real.sqrt_nonneg _))
      _ ≤ N.scale * (101 / 100) * (L / 2 + B) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp N.iO.le) (by positivity)
      _ ≤ N.scale * (101 / 100) * (L / 2 + L / 1000) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hBL) (by positivity)
      _ = _ := by ring
  have hclosed : IsClosed {z | g.edist z N'.center ≤
      ENNReal.ofReal ((50601 : ℝ) / 100000 * N.scale * L)} :=
    isClosed_le (continuous_id.edist continuous_const) continuous_const
  intro x hx
  have hu := closure_minimal hbound hclosed hx
  by_contra atQ
  have hd : ENNReal.ofReal (N'.scale * Real.sqrt (1 - N.epsilon) * L) ≤
      g.edist x N'.center := by
    simpa only [aDE, if_neg atQ, if_pos hc.1, hc.2, abs_zero,
      sub_zero, zero_sub, abs_neg, hepsilon,
      abs_of_pos (inv_pos.mpr N.epsilon_pos)] using
      N'.ctK x N'.center
  have jG : (9801 : ℝ) / 10000 * N.scale * L ≤
      N'.scale * Real.sqrt (1 - N.epsilon) * L := by
    calc
      _ = ((99 / 100) * N.scale) * (99 / 100) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul b5Z hb (by norm_num) N'.iO.le) hL.le
  have hstrict : ENNReal.ofReal ((50601 : ℝ) / 100000 * N.scale * L) <
      ENNReal.ofReal ((9801 : ℝ) / 10000 * N.scale * L) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    nlinarith [mul_pos N.iO hL]
  exact (not_le_of_gt hstrict) (((ENNReal.ofReal_le_ofReal jG).trans hd).trans hu)
theorem oQ4 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qo M] [Qv M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N R : d9 g),
      N.epsilon ≤ oB → R.epsilon = N.epsilon →
      N.IsSeparating →
      R.center ∈ closure (N.region 0 N.epsilon⁻¹) →
      R.center ∉ N.carrier →
      R.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆ N.carrier →
      closure (R.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2)) ⊆ N.carrier := by
  obtain ⟨avU, hS, cIk, jg⟩ :=
    b1i.{u} (α := 1 / 100) (by norm_num)
  let B := Real.sqrt 2 * (Real.pi + 1)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hden : 0 < 1000 * (B + 1) := by positivity
  refine ⟨min avU (1 / (1000 * (B + 1))),
    lt_min hS (div_pos zero_lt_one hden), (min_le_left _ _).trans cIk, ?_⟩
  intro M _ _ _ _ _ _ g N R hN hepsilon hsep hy aoF aiw
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qh (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let L := N.epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr N.epsilon_pos
  have hr : 0 < N.scale := N.iO
  have hNs : N.epsilon ≤ avU := hN.trans (min_le_left _ _)
  have hcap : N.epsilon ≤ 1 / 200 := hNs.trans cIk
  have cQ : N.epsilon ≤ 1 / (1000 * (B + 1)) := hN.trans (min_le_right _ _)
  have hBL : B ≤ L / 1000 := by
    have h := (le_div_iff₀ hden).mp cQ
    have hBe : B * N.epsilon ≤ 1 / 1000 := by nlinarith [N.epsilon_pos]
    calc
      B ≤ (1 / 1000) / N.epsilon := (le_div_iff₀ N.epsilon_pos).mpr hBe
      _ = L / 1000 := by dsimp only [L]; ring
  have hb : (99 : ℝ) / 100 ≤ Real.sqrt (1 - N.epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hp : Real.sqrt (1 + N.epsilon) ≤ (101 : ℝ) / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hc := (R.aDr R.center).mp R.aay
  have hinter : (N.carrier ∩ R.carrier).Nonempty := by
    obtain ⟨z, hzR, hz⟩ := mem_closure_iff.mp hy R.carrier R.rO hc.1
    exact ⟨z, hz.1, hzR⟩
  have hratio := (jg N R hNs (by rw [hepsilon]; exact hNs) hinter).2
  have b5Z : (99 : ℝ) / 100 * N.scale ≤ R.scale :=
    ((lt_div_iff₀ N.iO).mp
      (show (99 : ℝ) / 100 < R.scale / N.scale by
        linarith [(abs_lt.mp hratio).1])).le
  have d74 : R.scale ≤ (101 : ℝ) / 100 * N.scale :=
    ((div_lt_iff₀ N.iO).mp
      (show R.scale / N.scale < (101 : ℝ) / 100 by
        linarith [(abs_lt.mp hratio).2])).le
  have c9h : (9801 : ℝ) / 10000 * N.scale ≤
      R.scale * Real.sqrt (1 - N.epsilon) := by
    calc
      _ = ((99 / 100) * N.scale) * (99 / 100) := by ring
      _ ≤ _ := mul_le_mul b5Z hb (by norm_num) R.iO.le
  have ePl : R.scale * Real.sqrt (1 + N.epsilon) ≤
      (10201 : ℝ) / 10000 * N.scale := by
    calc
      _ ≤ ((101 / 100) * N.scale) * (101 / 100) :=
        mul_le_mul d74 hp (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨a, b, ha, lmY, _, _, _, _, _, hcover⟩ :=
    N.es2 hsep
  obtain ⟨H, hH, lU, aec, aeB, _, hdist⟩ :=
    N.ePm hsep a b ha lmY
  have hout {x : M} (hxK : x ∈ connectedComponent N.center) (hx : x ∉ N.carrier) :
      H x = -L ∨ H x = L := by
    rw [← hcover] at hxK
    rcases hxK with (hxA | hxS) | hxB
    · exact Or.inl (aec x ⟨hxA, hx⟩)
    · exact False.elim (hx (N.abQ hxS))
    · exact Or.inr (aeB x ⟨hxB, hx⟩)
  have hyK : R.center ∈ connectedComponent N.center :=
    closure_minimal (fun _ hx => N.a86 hx.1)
      isClosed_connectedComponent hy
  have hyH : H R.center = L := by
    have hypos : 0 ≤ H R.center := by
      apply closure_minimal (t := {x | 0 ≤ H x}) ?_
        (isClosed_le continuous_const hH) hy
      intro z hz
      change 0 ≤ H z
      rw [lU z hz.1]
      exact hz.2.1.le
    rcases hout hyK aoF with h | h
    · linarith
    · exact h
  have hRK : R.carrier ⊆ connectedComponent N.center := by
    intro z hz
    have hm := R.a86 hz
    rw [← connectedComponent_eq hyK] at hm
    exact hm
  have j4 {z : M} (hz : z ∈ R.carrier) :
      g.edist z R.center ≤
        ENNReal.ofReal ((10211201 : ℝ) / 10000000 * N.scale * L) := by
    have hu := R.dnD hz hc.1
    rw [hc.2, zero_sub, abs_neg, hepsilon] at hu
    have ju : |(R.dD z).2| ≤ L := by
      simpa only [hepsilon] using (abs_lt.mpr (R.aa3 z hz).2).le
    apply hu.trans (ENNReal.ofReal_le_ofReal ?_)
    change R.scale * Real.sqrt (1 + N.epsilon) *
      (|(R.dD z).2| + B) ≤ _
    calc
      _ ≤ ((10201 : ℝ) / 10000 * N.scale) * (|(R.dD z).2| + B) :=
        mul_le_mul_of_nonneg_right ePl (add_nonneg (abs_nonneg _) hB.le)
      _ ≤ ((10201 : ℝ) / 10000 * N.scale) * (L + L / 1000) :=
        mul_le_mul_of_nonneg_left (add_le_add ju hBL) (by positivity)
      _ = _ := by ring
  have dRp {z : M} (hz : z ∈ R.carrier) :
      ENNReal.ofReal ((9801 : ℝ) / 10000 * N.scale * |(R.dD z).2|) ≤
        g.edist z R.center := by
    have hdiff : R.aDE z - R.aDE R.center =
        -|(R.dD z).2| := by
      simp only [aDE, if_pos hz, if_pos hc.1, hc.2, abs_zero, sub_zero]
      ring
    have hd := R.ctK z R.center
    rw [hdiff, abs_neg, abs_abs, hepsilon] at hd
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right c9h (abs_nonneg _))).trans hd
  have ju : ∀ z ∈ R.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2), H z < 3 * L / 4 := by
    intro z hz
    have hzN := aiw hz
    rw [lU z hzN]
    by_contra hn
    have tW : 3 * L / 4 ≤ (N.dD z).2 := le_of_not_gt hn
    have hu : g.edist z R.center ≤
        ENNReal.ofReal ((25351 : ℝ) / 100000 * N.scale * L) := by
      have hu := N.dRq hzN hy aoF
      apply hu.trans (ENNReal.ofReal_le_ofReal ?_)
      change N.scale * Real.sqrt (1 + N.epsilon) *
        (L - (N.dD z).2 + B) ≤ _
      calc
        _ ≤ N.scale * Real.sqrt (1 + N.epsilon) * (L / 4 + B) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg N.iO.le (Real.sqrt_nonneg _))
        _ ≤ N.scale * (101 / 100) * (L / 4 + B) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp N.iO.le)
            (by positivity)
        _ ≤ N.scale * (101 / 100) * (L / 4 + L / 1000) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hBL) (by positivity)
        _ = _ := by ring
    have o8 : L / 2 ≤ |(R.dD z).2| := by
      have bLR : (R.dD z).2 < -L / 2 := hz.2.2
      rw [abs_of_neg (by linarith : (R.dD z).2 < 0)]
      linarith
    have hd : ENNReal.ofReal ((49005 : ℝ) / 100000 * N.scale * L) ≤
        g.edist z R.center := by
      apply (ENNReal.ofReal_le_ofReal ?_).trans (dRp hz.1)
      calc
        _ = ((9801 : ℝ) / 10000 * N.scale) * (L / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left o8 (by positivity)
    have hstrict : ENNReal.ofReal ((25351 : ℝ) / 100000 * N.scale * L) <
        ENNReal.ofReal ((49005 : ℝ) / 100000 * N.scale * L) := by
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      nlinarith [mul_pos N.iO hL]
    exact (not_le_of_gt hstrict) (hd.trans hu)
  have vce : closure (R.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2)) ⊆
      {x | H x ≤ 3 * L / 4} :=
    closure_minimal (fun z hz => (ju z hz).le) (isClosed_le hH continuous_const)
  have vcf : closure (R.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2)) ⊆
      {x | g.edist x R.center ≤
        ENNReal.ofReal ((10211201 : ℝ) / 10000000 * N.scale * L)} :=
    closure_minimal (fun _ hx => j4 hx.1)
      (isClosed_le (continuous_id.edist continuous_const) continuous_const)
  intro x hx
  by_contra atQ
  have hxK : x ∈ connectedComponent N.center :=
    closure_minimal (fun _ hz => hRK hz.1) isClosed_connectedComponent hx
  have hxH : H x = -L := by
    rcases hout hxK atQ with h | h
    · exact h
    · have aq1 := vce hx
      change H x ≤ 3 * L / 4 at aq1
      linarith
  have hd : ENNReal.ofReal ((198 : ℝ) / 100 * N.scale * L) ≤
      g.edist x R.center := by
    have hd := hdist x R.center
    rw [hxH, hyH, show -L - L = -(2 * L) by ring, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * L)] at hd
    apply (ENNReal.ofReal_le_ofReal ?_).trans hd
    calc
      _ = N.scale * (99 / 100) * (2 * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb N.iO.le) (by positivity)
  have hstrict : ENNReal.ofReal ((10211201 : ℝ) / 10000000 * N.scale * L) <
      ENNReal.ofReal ((198 : ℝ) / 100 * N.scale * L) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    nlinarith [mul_pos N.iO hL]
  exact (not_le_of_gt hstrict) (hd.trans (vcf hx))
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.nF
open PoincareMT.aaI iG
private abbrev CE := Qa ℝ (Fin 3)
private abbrev bvN := (𝓡 2).prod 𝓘(ℝ, ℝ)
variable {F : uO.{u}} {t epsilon : ℝ}
  (S : zS F t epsilon)
  (H : btv (C := F.slice t)
    (U := ak9 S) (J := bfO)
    (a7Y S) (zS.bqX S))
theorem zS.oSz
    (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) (x : ak9 S)
    (v w : Qh (𝓡 3) x) :
    (H.rescaling.flow.metric s).inner x v w =
      S.alC.abL s hs x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : ak9 S → (F.slice t).carrier)
          x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : ak9 S → (F.slice t).carrier)
          x w) := by
  let K := Proofs.M12.ap5 t (S.scale⁻¹ ^ 2)
    S.alC.iO bfO
  have hP : s ∈
      (alD (S.scale⁻¹ ^ 2) S.alC.iO t K).domain := by
    apply (a4i (S.scale⁻¹ ^ 2) S.alC.iO t K s).2
    exact ⟨s, hs, rfl⟩
  have hm := oSA
    (e := a7Y S) (hI := zS.bqX S)
    H ⟨s, hP⟩ x v w
  have hm' : (H.rescaling.flow.metric s).inner x v w =
      (a7Y S).abL s hs x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : ak9 S → (F.slice t).carrier)
          x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : ak9 S → (F.slice t).carrier)
          x w) := by
    simpa only [oSB] using hm
  have yI : (a7Y S).forward s hs = S.alC.forward s hs := by
    funext y
    simp [a7Y]
  exact hm'.trans (congrArg
    (fun f : (F.slice t).carrier → (F.slice (t + s / S.scale⁻¹ ^ 2)).carrier =>
      S.scale⁻¹ ^ 2 * (F.metric (t + s / S.scale⁻¹ ^ 2)).inner (f x.val)
        (mfderiv (𝓡 3) (𝓡 3) f x.val
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : ak9 S → (F.slice t).carrier) x v))
        (mfderiv (𝓡 3) (𝓡 3) f x.val
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : ak9 S → (F.slice t).carrier) x w))) yI)
theorem vf1
    (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0)
    (z : e8) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (v w : aiK z) :
    oP (H.rescaling.flow.metric s) (aPR S) z v w =
      avJ S.alC S.cO s z v w := by
  let : Qc CE (ak9 S).carrier :=
    TopologicalSpace.Opens.instChartedSpace (ak9 S)
  have hz' : z ∈ univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ := ⟨mem_univ _, hz⟩
  have aa9 : univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ ∈ 𝓝 z :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds hz'
  have heq : (Subtype.val ∘ aPR S) =ᶠ[𝓝 z] S.cO := by
    filter_upwards [aa9] with y hy
    exact ePG S y hy.2
  have fOz :
      mfderiv bvN (𝓡 3) (Subtype.val ∘ aPR S) z v =
        mfderiv bvN (𝓡 3) S.cO z v := by
    exact congrArg
      (fun L : aiK z →L[ℝ]
        Qh (𝓡 3) ((Subtype.val ∘ aPR S) z) => L v)
      (heq.mfderiv_eq (I := bvN) (I' := 𝓡 3))
  have ifn :
      mfderiv bvN (𝓡 3) (Subtype.val ∘ aPR S) z w =
        mfderiv bvN (𝓡 3) S.cO z w := by
    exact congrArg
      (fun L : aiK z →L[ℝ]
        Qh (𝓡 3) ((Subtype.val ∘ aPR S) z) => L w)
      (heq.mfderiv_eq (I := bvN) (I' := 𝓡 3))
  have hf : ContMDiffAt bvN (𝓡 3) ∞ (aPR S) z :=
    (lon S z hz').contMDiffAt aa9
  have ifo := mfderiv_comp_apply z
    ((contMDiff_subtype_val (U := ak9 S)
      (aPR S z)).mdifferentiableAt (n := ∞) (by simp))
    (hf.mdifferentiableAt (n := ∞) (by simp)) v
  have ifq := mfderiv_comp_apply z
    ((contMDiff_subtype_val (U := ak9 S)
      (aPR S z)).mdifferentiableAt (n := ∞) (by simp))
    (hf.mdifferentiableAt (n := ∞) (by simp)) w
  have hm := zS.oSz S H s hs
    (aPR S z)
    (mfderiv bvN (𝓡 3) (aPR S) z v)
    (mfderiv bvN (𝓡 3) (aPR S) z w)
  change (H.rescaling.flow.metric s).inner (aPR S z)
      (mfderiv bvN (𝓡 3) (aPR S) z v)
      (mfderiv bvN (𝓡 3) (aPR S) z w) = _
  calc
    _ = S.alC.abL s hs (aPR S z).val
        (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : ak9 S → (F.slice t).carrier)
          (aPR S z)
          (mfderiv bvN (𝓡 3) (aPR S) z v))
        (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : ak9 S → (F.slice t).carrier)
          (aPR S z)
          (mfderiv bvN (𝓡 3) (aPR S) z w)) := hm
    _ = S.alC.abL s hs (aPR S z).val
        (mfderiv bvN (𝓡 3) (Subtype.val ∘ aPR S) z v)
        (mfderiv bvN (𝓡 3) (Subtype.val ∘ aPR S) z w) := by
      rw [← ifo, ← ifq]
      rfl
    _ = S.alC.abL s hs (S.cO z)
        (mfderiv bvN (𝓡 3) S.cO z v)
        (mfderiv bvN (𝓡 3) S.cO z w) := by
      rw [fOz, ifn, ePG S z hz]
    _ = avJ S.alC S.cO s z v w := by
      simp only [avJ, dif_pos hs]
theorem zS.vf2
    (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) :
    acF epsilon s
      (oP (H.rescaling.flow.metric s) (aPR S)) := by
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := S.aj0
  apply jCL ⟨hsmooth s hs, bound, hbound, nQ s hs⟩
  intro z hz v w
  exact (vf1 S H s hs z hz v w).symm
def jCM (hepsilon : epsilon < 1 / 2)
    (s : ℝ) (q : aZ) (a : ℝ) : CE → aaT 3 :=
  (H.rescaling.flow.metric s).c7
    (aqY (zS.gyo S hepsilon H) q a)
theorem vf3 (hepsilon : epsilon < 1 / 2)
    (s : ℝ) (q : aZ) {a : ℝ} (ha : a ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ContDiffAt ℝ ∞ (jCM S H hepsilon s q a) 0 := by
  let N := zS.gyo S hepsilon H
  exact (H.rescaling.flow.metric s).aii
    ((dBS N q a).contMDiffAt
      ((bTf N q a).mem_nhds
        (cgq N q ha)))
theorem vf4 (hepsilon : epsilon < 1 / 2)
    (s : ℝ) (q : aZ) {a : ℝ} (ha : a ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (i j : Fin 3) :
    (fun x => jCM S H hepsilon s q a x
        (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j))
      =ᶠ[𝓝 (0 : CE)]
      (fun x => vh
        (oP (H.rescaling.flow.metric s) (aPR S))
        (chartAt (Qa ℝ (Fin 2)) q) (awU a x) i j) := by
  let N := zS.gyo S hepsilon H
  filter_upwards [(bTf N q a).mem_nhds
    (cgq N q ha)] with x hx
  change (H.rescaling.flow.metric s).inner (aqY N q a x)
      (mfderiv (𝓡 3) (𝓡 3) (aqY N q a) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i))
      (mfderiv (𝓡 3) (𝓡 3) (aqY N q a) x
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) = _
  rw [d8k N q a hx,
    d8k N q a hx,
    c03, c03]
  rfl
theorem vf5 (hepsilon : epsilon < 1 / 2)
    (s : ℝ) (q : aZ) {a : ℝ} (ha : a ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ca7 (aax (jCM S H hepsilon s q a) 0) =
      (H.rescaling.flow.connection s).iQ (aPR S (q, a)) := by
  let N := zS.gyo S hepsilon H
  change ca7 (aax
    ((H.rescaling.flow.metric s).c7 (aqY N q a)) 0) = _
  rw [loo (H.rescaling.flow.connection s)
    (bTf N q a) (dBS N q a)
    (fun _ hx => fhc N q a hx)
    (cgq N q ha), dRy]
  rfl
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {F : uO.{u}} {t epsilon : ℝ}
  (S : zS F t epsilon)
  (H : btv (C := F.slice t)
    (U := ak9 S) (J := bfO)
    (a7Y S) (zS.bqX S))
noncomputable def zS.aRk :
    bY 3 (ak9 S) (Icc (-(1 / 2 : ℝ)) 0) := by
  let q : ℝ := S.scale⁻¹ ^ 2
  let K := Proofs.M12.ap5 t q
    S.alC.iO bfO
  have hsub : Icc (-(1 / 2 : ℝ)) 0 ⊆
      (alD q S.alC.iO t K).domain := by
    intro s hs
    apply (a4i q S.alC.iO t K s).2
    refine ⟨s, ?_, rfl⟩
    exact ⟨by linarith [hs.1], hs.2⟩
  exact Poincare.Geometry.bY.ad8.asr H.rescaling.flow
    hsub ordConnected_Icc
    ⟨-(1 / 2 : ℝ), by norm_num, 0, by norm_num, by norm_num⟩
@[simp] theorem zS.oSW (s : ℝ) :
    (zS.aRk S H).metric s =
      H.rescaling.flow.metric s := rfl
@[simp] theorem zS.oSX (s : ℝ) :
    (zS.aRk S H).connection s =
      H.rescaling.flow.connection s := rfl
noncomputable def zS.dRz
    (hepsilon : epsilon < 1 / 2) :
    d9 ((zS.aRk S H).metric 0) :=
  zS.gyo S hepsilon H
@[simp] theorem zS.ae2J
    (hepsilon : epsilon < 1 / 2) :
    (zS.dRz S H hepsilon).epsilon =
      epsilon := rfl
@[simp] theorem zS.ae2K
    (hepsilon : epsilon < 1 / 2) :
    (zS.dRz S H hepsilon).scale = 1 := rfl
@[simp] theorem zS.ae2L
    (hepsilon : epsilon < 1 / 2) :
    (zS.dRz S H hepsilon).center =
      baF S := rfl
@[simp] theorem zS.ae2M
    (hepsilon : epsilon < 1 / 2) :
    ((zS.dRz S H hepsilon).center :
      (F.slice t).carrier) = S.center := rfl
@[simp] theorem zS.ae2N
    (hepsilon : epsilon < 1 / 2) :
    (zS.dRz S H hepsilon).connection =
      (zS.aRk S H).connection 0 := rfl
@[simp] theorem zS.ae2O
    (hepsilon : epsilon < 1 / 2) :
    (zS.dRz S H hepsilon).carrier =
      univ := rfl
theorem zS.oSY :
    ((zS.aRk S H).connection 0).aF
      (baF S) = 1 := by
  simpa only [zS.oSX,
    baF] using
    zS.oSR S H
theorem zS.vgt
    (hepsilon : epsilon < 1 / 2) :
    let N := zS.dRz S H hepsilon
    let K := N.cO ''
      (univ ×ˢ Icc (-(N.epsilon⁻¹ / 2)) (N.epsilon⁻¹ / 2))
    IsCompact K ∧
      IsCompact (closure (((zS.aRk S H).metric 0).ball
        N.center (epsilon⁻¹ / 8))) ∧
      closure (((zS.aRk S H).metric 0).ball
        N.center (epsilon⁻¹ / 8)) ⊆ K := by
  let N := zS.dRz S H hepsilon
  let K : Set (ak9 S) := N.cO ''
    (univ ×ˢ Icc (-(N.epsilon⁻¹ / 2)) (N.epsilon⁻¹ / 2))
  have byk : N.epsilon = epsilon := rfl
  have bSY : N.scale = 1 := rfl
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hlo : -N.epsilon⁻¹ < -(N.epsilon⁻¹ / 2) := by linarith
  have hhi : N.epsilon⁻¹ / 2 < N.epsilon⁻¹ := by linarith
  have hK : IsCompact K := N.cIn hlo hhi
  have bSx : ((zS.aRk S H).metric 0).ball
      N.center (epsilon⁻¹ / 8) ⊆ K := by
    intro x hx
    have agG := N.fOC N.aay
      (by simpa only [bSY, byk, one_mul] using hx)
    exact ⟨N.dD x,
      ⟨mem_univ _, agG.2.1.le, agG.2.2.le⟩,
      N.aif agG.1⟩
  refine ⟨hK, ?_, closure_minimal bSx hK.isClosed⟩
  simpa only [bSY, byk, one_mul] using
    (N.gyr N.aay).1
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
def fOF : ℝ := dnP / 16 ^ 3
theorem vgG : 0 < fOF :=
  div_pos loE (by norm_num)
theorem zS.vgH
    {F : uO.{u}} {t epsilon : ℝ}
    (J : zS F t epsilon) (Q : ℝ) (hQ : 0 < Q)
    (cQ : epsilon ≤ (1 / 200 : ℝ)) {r : ℝ} (hr : 0 < r)
    (bn5 : r ≤ 2 * (Real.sqrt Q * J.scale)) :
    let G : RiemannianMetric 3 (F.slice t).carrier :=
      M13.ado (F.metric t) Q hQ
    ENNReal.ofReal (fOF * r ^ 3) ≤
      G.e6 (G.ball J.center r) := by
  obtain ⟨H⟩ := zS.gys J
  let W := ak9 J
  let G : RiemannianMetric 3 (F.slice t).carrier :=
    M13.ado (F.metric t) Q hQ
  let gN : RiemannianMetric 3 W := H.rescaling.flow.metric 0
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : W → Type _) :=
    ⟨gN.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : W → Type _) :=
    ⟨⟨gN.inner, gN.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace W := EMetricSpace.ofRiemannianMetric (𝓡 3) W
  let gW := ag0 G W
  let p := baF J
  let s := Real.sqrt Q * J.scale
  have hs : 0 < s := mul_pos (Real.sqrt_pos.mpr hQ) J.iO
  let δ := (r / 16) / s
  have hδ : 0 < δ := div_pos (div_pos hr (by norm_num)) hs
  have aqC : δ ≤ 1 / 8 := by
    apply (div_le_iff₀ hs).mpr
    linarith only [bn5]
  have hsδ : s * δ = r / 16 := by
    dsimp only [δ]
    rw [mul_comm, div_mul_cancel₀ _ hs.ne']
  have kF : epsilon < 1 / 2 := cQ.trans_lt (by norm_num)
  let N := zS.gyo J kF H
  have hA : (200 : ℝ) ≤ epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right cQ (inv_pos.mpr J.epsilon_pos).le
    rw [mul_inv_cancel₀ J.epsilon_pos.ne'] at h
    linarith only [h]
  have adr : (1 : ℝ) ≤ N.epsilon⁻¹ / 16 := by
    change (1 : ℝ) ≤ epsilon⁻¹ / 16
    linarith only [hA]
  have hp : p ∈ gN.ball N.center 1 := by
    change gN.edist p p < ENNReal.ofReal 1
    have hself : gN.edist p p = 0 := by
      exact @edist_self W (inferInstance : PseudoEMetricSpace W) p
    rw [hself]
    exact ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1)
  have z9 := oS1 N rfl rfl cQ
    (by norm_num : (0 : ℝ) < 1) adr hp hδ aqC
  have d7 : ame gN gW (Diffeomorph.refl (𝓡 3) W ∞) (s ^ 2) := by
    intro x v w
    rw [Diffeomorph.coe_refl]
    change gW.inner x (mfderiv (𝓡 3) (𝓡 3) (id : W → W) x v)
      (mfderiv (𝓡 3) (𝓡 3) (id : W → W) x w) = s ^ 2 * gN.inner x v w
    rw [mfderiv_id]
    change gW.inner x v w = s ^ 2 * gN.inner x v w
    rw [gxB, M13.bHZ,
      zS.fOD J H x v w]
    dsimp only [s]
    rw [mul_pow, Real.sq_sqrt hQ.le]
    have hcancel : J.scale ^ 2 * J.scale⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ J.iO.ne', one_pow]
    calc
      _ = Q * (J.scale ^ 2 * J.scale⁻¹ ^ 2) *
          (F.metric t).inner (x : (F.slice t).carrier)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : W → (F.slice t).carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : W → (F.slice t).carrier) x w) := by
        rw [hcancel, mul_one]
      _ = _ := by ring
  have aao : Real.sqrt (s ^ 2) * δ = r / 16 := by
    rw [Real.sqrt_sq hs.le, hsδ]
  have hball : gW.ball p (r / 16) = gN.ball p δ := by
    have h := M13.homothety_ball_image gN gW (Diffeomorph.refl (𝓡 3) W ∞)
      (s ^ 2) (sq_pos_of_pos hs) d7 p δ
    rw [aao] at h
    rw [Diffeomorph.coe_refl, Set.image_id] at h
    exact h.symm
  have xg : Real.rpow (s ^ 2) ((3 : ℝ) / 2) = s ^ (3 : ℕ) := by
    change (s ^ 2) ^ ((3 : ℝ) / 2) = _
    rw [Real.rpow_div_two_eq_sqrt _ (sq_nonneg s), Real.rpow_ofNat]
    rw [Real.sqrt_sq hs.le]
  have vgI : gW.e6 (gN.ball p δ) =
      ENNReal.ofReal (s ^ (3 : ℕ)) * gN.e6 (gN.ball p δ) := by
    have h := oS3 gN gW (Diffeomorph.refl (𝓡 3) W ∞)
      (s ^ 2) (sq_pos_of_pos hs) d7 (gN.ball p δ)
    norm_num only [Nat.cast_ofNat] at h
    simpa only [Diffeomorph.coe_refl, Set.image_id, xg] using h
  have abK : ENNReal.ofReal (fOF * r ^ 3) ≤
      gW.e6 (gW.ball p (r / 16)) := by
    rw [hball, vgI]
    calc
      _ = ENNReal.ofReal (s ^ (3 : ℕ)) *
          ENNReal.ofReal (dnP * δ ^ 3) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hs.le 3)]
        congr 1
        calc
          _ = dnP * (r / 16) ^ 3 := by
            dsimp only [fOF]
            ring
          _ = dnP * (s * δ) ^ 3 := by rw [hsδ]
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_right z9 _
  have hmeas : MeasurableSet (gW.ball p (r / 16)) := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : W → Type _) :=
      ⟨gW.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
        (TangentSpace (𝓡 3) : W → Type _) :=
      ⟨⟨gW.inner, gW.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace W := EMetricSpace.ofRiemannianMetric (𝓡 3) W
    change MeasurableSet {x : W | edist p x < ENNReal.ofReal (r / 16)}
    exact (isOpen_lt (continuous_const.edist continuous_id) continuous_const).measurableSet
  have himage : (Subtype.val : W → (F.slice t).carrier) '' gW.ball p (r / 16) ⊆
      G.ball J.center r := by
    rintro _ ⟨x, hx, rfl⟩
    have hdist := RiemannianMetric.bqQ G W (p : _) (x : _)
    rw [← a2Z] at hdist
    exact (hdist.trans_lt hx).trans_le (ENNReal.ofReal_le_ofReal (by linarith : r / 16 ≤ r))
  change ENNReal.ofReal (fOF * r ^ 3) ≤
    G.e6 (G.ball J.center r)
  rw [llL G W hmeas] at abK
  exact abK.trans (measure_mono himage)
end PoincareMT.nF
end
end
