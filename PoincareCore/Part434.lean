/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Connected.Clopen
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import PoincareCore.Part432
import PoincareCore.Part433
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => MeasurableSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => BorelSpace
local notation:max "Qg" => OpenPartialHomeomorph
local notation:max "Qh" => ContMDiffOn
local notation:max "Qi" => TangentSpace
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => Diffeomorph
local notation:max "Ql" => IsCompact
local notation:max "Qm" => ConnectedSpace
local notation:max "Qn" => ContinuousOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
local notation "S" => Set.ofPred (fun p : aW => p 1 ∈ Icc (0 : ℝ) 1)
theorem uu1 (F : bY n M (Icc a b))
    (c : Bool → ℝ → ℝ → M) (hc : ∀ u, akG F (c u) (Icc a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (sigma : Bool → aZI)
    (oO : ∀ u, ContDiff ℝ 1 (sigma u).map)
    (A : agw (F.metric t)
      ((fun x => c false x t) ∘ (sigma false).map)
      ((fun x => c true x t) ∘ (sigma true).map))
    {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt (F.metric t)
      (fun x => c false x t) (fun x => c true x t))
    (hAc : Qh (𝓡 2) (𝓡 n) 1 A.map S)
    (hAi : Qh (𝓡 2) (𝓡 n) ∞ A.map aHP)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ (F.metric t) A.map p 0 0 =
        r⁻¹ * xZ (F.metric t) A.map p 1 1 ∧
      xZ (F.metric t) A.map p 0 1 = 0)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p))
    {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ p ∈ ay3, (F.connection t).oH (A.map p)
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (0 : Fin 2) 1))
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (1 : Fin 2) 1)) ≤ K)
    (v : ℝ → aW → M) (hbase : ∀ p, v 0 p = A.map p)
    (aev : ∀ (u : Bool) x,
      jV (n := n) (fun s => v s (g8 x (if u then 1 else 0))) 0 =
        adK F (c u) t ((sigma u).map x)) :
    (∀ u : Bool, IntegrableOn
      (fun x => bCy (F.metric t) v 1 (g8 x (if u then 1 else 0)))
      (Icc (0 : ℝ) c9) volume) ∧
    r⁻¹ * (∫ x in Icc (0 : ℝ) c9,
      bCy (F.metric t) v 1 (g8 x 1) -
        bCy (F.metric t) v 1 (g8 x 0)) ≤ K * A.area := by
  have hbound := uuN F c hc ht sigma oO A hr ai4
    hAc hAi aD2 hinj hK hsec
  have heq (u : Bool) (x : ℝ) :
      bCy (F.metric t) v 1 (g8 x (if u then 1 else 0)) =
      (F.metric t).inner (A.map (g8 x (if u then 1 else 0)))
        (adK F (c u) t ((sigma u).map x))
        (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ
          (g8 x (if u then 1 else 0)) (EuclideanSpace.basisFun (Fin 2) ℝ 1)) := by
    rw [bCy, aev u x, funext hbase]
  constructor
  · intro u
    simpa only [heq u] using hbound.1 u
  · have j4 := heq true
    have jG := heq false
    simp only [Bool.false_eq_true, if_false, if_true] at j4 jG hbound
    simpa only [j4, jG] using hbound.2
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem usQ
    {A B : ℝ → aW → ℝ} {A0 B0 f g h : aW → ℝ} {C : ℝ}
    (hA : ∀ t p, |A t p| ≤ C) (hB : ∀ t p, |B t p| ≤ C)
    (hAm : ∀ t, AEStronglyMeasurable (A t) mu)
    (hBm : ∀ t, AEStronglyMeasurable (B t) mu)
    (ep3 : AEStronglyMeasurable A0 mu) (k9Y : AEStronglyMeasurable B0 mu)
    (hAl : ∀ p, Tendsto (fun t => A t p) (𝓝 0) (𝓝 (A0 p)))
    (hBl : ∀ p, Tendsto (fun t => B t p) (𝓝 0) (𝓝 (B0 p)))
    (hf : Integrable f mu) (hg : Integrable g mu) (hh : Integrable h mu) (r : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ p in S,
      (r * (1 + t * A t p) * f p + r⁻¹ * (1 + t * A t p)⁻¹ *
        ((t * B t p) ^ 2 * f p + (t * B t p) * g p + h p)) / 2)
      (∫ p in S, (r * (A0 p * f p) + r⁻¹ * (B0 p * g p - A0 p * h p)) / 2) 0 := by
  let q := fun (t : ℝ) (p : aW) => 1 + t * A t p
  let bb := fun (t : ℝ) (p : aW) => (q t p)⁻¹ * (B t p) ^ 2
  let b := fun (t : ℝ) (p : aW) => (q t p)⁻¹ * B t p
  let a := fun (t : ℝ) (p : aW) => (q t p)⁻¹ * A t p
  have hqm (t : ℝ) : AEStronglyMeasurable (q t) mu :=
    aestronglyMeasurable_const.add ((hAm t).const_mul t)
  have oz5 (t : ℝ) : AEStronglyMeasurable (bb t) mu :=
    (hqm t).inv₀.mul ((hBm t).pow 2)
  have hbm (t : ℝ) : AEStronglyMeasurable (b t) mu := (hqm t).inv₀.mul (hBm t)
  have ham (t : ℝ) : AEStronglyMeasurable (a t) mu := (hqm t).inv₀.mul (hAm t)
  have cQ : ∀ᶠ t : ℝ in 𝓝 0, |t| * C < 1 / 2 := by
    have hc : ContinuousAt (fun t : ℝ => |t| * C) 0 := continuous_abs.continuousAt.mul_const C
    exact hc.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| * C < 1 / 2))
  have hqpos {t : ℝ} (ht : |t| * C < 1 / 2) (p : aW) : 1 / 2 < q t p := by
    have hprod := mul_le_mul_of_nonneg_left (hA t p) (abs_nonneg t)
    rw [← abs_mul] at hprod
    have hlo := (abs_le.mp hprod).1
    dsimp only [q]
    linarith
  have hqi {t : ℝ} (ht : |t| * C < 1 / 2) (p : aW) : |(q t p)⁻¹| ≤ 2 := by
    have hp : 0 < q t p := lt_trans (by norm_num) (hqpos ht p)
    rw [abs_of_pos (inv_pos.mpr hp), inv_le_iff_one_le_mul₀ hp]
    linarith [hqpos ht p]
  have hbb {t : ℝ} (ht : |t| * C < 1 / 2) (p : aW) : |bb t p| ≤ 2 * C ^ 2 := by
    have hs : |B t p| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hB t p) 2
    dsimp only [bb]
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hqi ht p) hs (sq_nonneg _) (by norm_num)
  have hb {t : ℝ} (ht : |t| * C < 1 / 2) (p : aW) : |b t p| ≤ 2 * C := by
    dsimp only [b]
    rw [abs_mul]
    exact mul_le_mul (hqi ht p) (hB t p) (abs_nonneg _) (by norm_num)
  have ha {t : ℝ} (ht : |t| * C < 1 / 2) (p : aW) : |a t p| ≤ 2 * C := by
    dsimp only [a]
    rw [abs_mul]
    exact mul_le_mul (hqi ht p) (hA t p) (abs_nonneg _) (by norm_num)
  have hA0 (p : aW) : |A0 p| ≤ C :=
    le_of_tendsto (hAl p).abs (Eventually.of_forall fun t => hA t p)
  have hB0 (p : aW) : |B0 p| ≤ C :=
    le_of_tendsto (hBl p).abs (Eventually.of_forall fun t => hB t p)
  have k9Z (p : aW) : Tendsto (fun t => (q t p)⁻¹) (𝓝 0) (𝓝 1) := by
    have hqt : Tendsto (fun t => q t p) (𝓝 0) (𝓝 1) := by
      simpa only [zero_mul, add_zero, id_eq, q] using
        tendsto_const_nhds.add (tendsto_id.mul (hAl p))
    simpa only [inv_one] using hqt.inv₀ one_ne_zero
  have usR (p : aW) : Tendsto (fun t => bb t p) (𝓝 0) (𝓝 ((B0 p) ^ 2)) := by
    simpa only [one_mul] using (k9Z p).mul ((hBl p).pow 2)
  have usS (p : aW) : Tendsto (fun t => b t p) (𝓝 0) (𝓝 (B0 p)) := by
    simpa only [one_mul] using (k9Z p).mul (hBl p)
  have usT (p : aW) : Tendsto (fun t => a t p) (𝓝 0) (𝓝 (A0 p)) := by
    simpa only [one_mul] using (k9Z p).mul (hAl p)
  have hIA := jvP hAm hf
    (Eventually.of_forall hA) hAl
  have usU := jvP oz5 hf
    (cQ.mono fun t ht => hbb ht) usR
  have hIb := jvP hbm hg
    (cQ.mono fun t ht => hb ht) usS
  have hIa := jvP ham hh
    (cQ.mono fun t ht => ha ht) usT
  have iA (t : ℝ) := fKC (hAm t) hf (hA t)
  have ibb {t : ℝ} (ht : |t| * C < 1 / 2) :=
    fKC (oz5 t) hf (hbb ht)
  have ib {t : ℝ} (ht : |t| * C < 1 / 2) :=
    fKC (hbm t) hg (hb ht)
  have ia {t : ℝ} (ht : |t| * C < 1 / 2) :=
    fKC (ham t) hh (ha ht)
  have iA0 := fKC ep3 hf hA0
  have iB0 := fKC k9Y hg hB0
  have iH0 := fKC ep3 hh hA0
  let J := fun (t : ℝ) (p : aW) =>
    (r * q t p * f p + r⁻¹ * (q t p)⁻¹ *
      ((t * B t p) ^ 2 * f p + (t * B t p) * g p + h p)) / 2
  let V := fun (t : ℝ) (p : aW) =>
    (r * (A t p * f p) + r⁻¹ * (t * (bb t p * f p) + b t p * g p - a t p * h p)) / 2
  let v := fun p : aW =>
    (r * (A0 p * f p) + r⁻¹ * (B0 p * g p - A0 p * h p)) / 2
  have oz9 {t : ℝ} (ht : |t| * C < 1 / 2) :
      Integrable (fun p => t * (bb t p * f p) + b t p * g p) mu := by
    convert! ((ibb ht).const_mul t).add (ib ht) using 1
  have oAa {t : ℝ} (ht : |t| * C < 1 / 2) :
      Integrable (fun p => t * (bb t p * f p) + b t p * g p - a t p * h p) mu := by
    convert! (oz9 ht).sub (ia ht) using 1
  have iV {t : ℝ} (ht : |t| * C < 1 / 2) : Integrable (V t) mu := by
    simpa only [Pi.add_apply] using
      (((iA t).const_mul r).add ((oAa ht).const_mul r⁻¹)).div_const 2
  have hIV {t : ℝ} (ht : |t| * C < 1 / 2) :
      (∫ p in S, V t p) =
        (r * (∫ p in S, A t p * f p) + r⁻¹ *
          (t * (∫ p in S, bb t p * f p) + (∫ p in S, b t p * g p) -
            (∫ p in S, a t p * h p))) / 2 := by
    dsimp only [V]
    have hs := integral_add ((iA t).const_mul r) ((oAa ht).const_mul r⁻¹)
    have hsub := integral_sub (oz9 ht) (ia ht)
    have hsum := integral_add ((ibb ht).const_mul t) (ib ht)
    rw [integral_div, hs,
      integral_const_mul, integral_const_mul,
      hsub, hsum, integral_const_mul]
  have hIv : (∫ p in S, v p) =
      (r * (∫ p in S, A0 p * f p) + r⁻¹ *
        ((∫ p in S, B0 p * g p) - (∫ p in S, A0 p * h p))) / 2 := by
    dsimp only [v]
    have hs := integral_add (iA0.const_mul r) ((iB0.sub iH0).const_mul r⁻¹)
    have hsub := integral_sub iB0 iH0
    simp only [Pi.sub_apply] at hs hsub
    rw [integral_div, hs, integral_const_mul, integral_const_mul, hsub]
  have bE9 : Tendsto (fun t => ∫ p in S, V t p) (𝓝 0) (𝓝 (∫ p in S, v p)) := by
    rw [hIv]
    have hl := ((hIA.const_mul r).add
      ((((tendsto_id.mul usU).add hIb).sub hIa).const_mul r⁻¹)).div_const (2 : ℝ)
    simp only [zero_mul, zero_add] at hl
    exact hl.congr' (cQ.mono fun t ht => (hIV ht).symm)
  have iJ0 : Integrable (J 0) mu := by
    simpa only [J, q, zero_mul, add_zero, inv_one, mul_one, zero_pow (by norm_num : 2 ≠ 0),
      zero_add, Pi.add_apply] using ((hf.const_mul r).add (hh.const_mul r⁻¹)).div_const 2
  have hpoint {t : ℝ} (ht : |t| * C < 1 / 2) (p : aW) :
      J t p = J 0 p + t * V t p := by
    have hne : q t p ≠ 0 := (lt_trans (by norm_num) (hqpos ht p)).ne'
    dsimp only [J, V, a, b, bb, q] at hne ⊢
    simp only [zero_mul, add_zero, inv_one, mul_one, zero_pow (by norm_num : 2 ≠ 0),
      zero_add]
    field_simp [hne]
    ring
  change HasDerivAt (fun t => ∫ p in S, J t p) (∫ p in S, v p) 0
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (bE9.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [cQ.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
  have hne : t ≠ 0 := ht0
  have hsplit : (∫ p in S, J t p) = (∫ p in S, J 0 p) + t * ∫ p in S, V t p := by
    simp_rw [hpoint ht]
    rw [integral_add iJ0 ((iV ht).const_mul t), integral_const_mul]
  simp only [slope, sub_zero, vsub_eq_sub, smul_eq_mul, hsplit, add_sub_cancel_left]
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M] [CompactSpace M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "T" => a6B
theorem uqr
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    {e : Q.charts.Point → E}
    (he : Qj (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e) (hei : IsClosedEmbedding e)
    (yA : q6.aKE (n := (n + 1) + 1) e)
    {R : E →L[ℝ] aW} (hR : ∀ q, R (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {degree : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e R c0 c1 H0 H1 (c9 / circumference) degree)
    (hc0 : Continuous (e ∘ c0)) (hc1 : Continuous (e ∘ c1))
    (hp0 : Function.Periodic c0 c9) (hp1 : Function.Periodic c1 c9)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + degree)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + degree)
    (hdegree : lO ((c9 / circumference) * degree) = lO 0)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point)
    (B : Q.charts.Point → E →L[ℝ] E →L[ℝ] ℝ) (hB : Continuous B)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound) (hpos : ∀ q v, 0 ≤ B q v v)
    (hdiag : ∀ (q : Q.charts.Point) (v : Qi (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = g.inner q v v)
    {modulus : ℝ} (hmod : 0 < modulus)
    (ai4 : ∀ s : ℝ, 0 < s →
      ∀ Z : ah9 (n := (n + 1) + 1)
          e R c0 c1 H0 H1 (c9 / circumference) degree,
        A.annulus.anI B modulus ≤ Z.annulus.anI B s) :
    ∃ W : ah9 (n := (n + 1) + 1)
        e R c0 c1 H0 H1 (c9 / circumference) degree,
      Qn W.annulus.map S ∧
      W.annulus.map =ᵐ[mu] A.annulus.map ∘ T ∧
      W.arz = cQB A.arz ∧
      W.aBB = cQB A.aBB ∧
      (∀ i, ∀ᵐ p ∂mu, W.annulus.column i p = A.annulus.column i (T p)) ∧
      (∀ s : ℝ, W.annulus.anI B s = A.annulus.anI B s) ∧
      ∀ s : ℝ, 0 < s →
        ∀ Z : ah9 (n := (n + 1) + 1)
            e R c0 c1 H0 H1 (c9 / circumference) degree,
          W.annulus.anI B modulus ≤ Z.annulus.anI B s := by
  obtain ⟨C, hmap, hcol, clw, cP1⟩ :=
    A.jvy hc0 hc1 hp0 hp1 hH0 hH1 hdegree
  have zQ := A.oy3 C hmap hcol B hB hei.isEmbedding hb
  have uru : ∀ s : ℝ, 0 < s →
      ∀ Z : ah9 (n := (n + 1) + 1)
          e R c0 c1 H0 H1 (c9 / circumference) degree,
        C.annulus.anI B modulus ≤ Z.annulus.anI B s :=
    fun s hs Z => (zQ modulus).trans_le (ai4 s hs Z)
  obtain ⟨W, h0, h1, hW, dxv, urv, -, -, urw, dPQ⟩ :=
    k7P P Q he hei yA hR C g B hB hpos
      hdiag hmod uru
  refine ⟨W, hW, ?_, h0.trans clw, h1.trans cP1, ?_, ?_, dPQ⟩
  · simpa only [hmap] using dxv
  · intro i
    rw [urv]
    exact hcol i
  · intro s
    exact (urw B s).trans (zQ s)
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M] [CompactSpace M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "half" => c9 / 2
local notation "T" => a6B
theorem uqj
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    (e : Q.charts.Point → EuclideanSpace ℝ (Fin m))
    (he : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e) (hei : IsClosedEmbedding e)
    (yA : q6.aKE (n := (n + 1) + 1) e)
    (R : EuclideanSpace ℝ (Fin m) →L[ℝ] aW)
    (hR : ∀ q, R (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {degree : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e R c0 c1 H0 H1 (c9 / circumference) degree)
    (hc0 : Continuous (e ∘ c0)) (hc1 : Continuous (e ∘ c1))
    (bO1 : Function.Periodic c0 c9)
    (bLF : Function.Periodic c1 c9)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + degree)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + degree)
    (hdegree : lO ((c9 / circumference) * degree) = lO 0)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point)
    (B : Q.charts.Point → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (hB : Continuous B)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound) (hpos : ∀ q v, 0 ≤ B q v v)
    (hdiag : ∀ (q : Q.charts.Point) (v : TangentSpace (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = g.inner q v v)
    {r : ℝ} (hr : 0 < r)
    (ai4 : ∀ s : ℝ, 0 < s →
      ∀ C : ah9 (n := (n + 1) + 1)
          e R c0 c1 H0 H1 (c9 / circumference) degree,
        A.annulus.anI B r ≤ C.annulus.anI B s)
    {eta rho : ℝ → ℝ} (jh : ContDiff ℝ ∞ eta)
    (p8 : Function.Periodic eta c9) (jD : ContDiff ℝ ∞ rho)
    (fKe : tsupport rho ⊆ Ioo (0 : ℝ) 1) :
    let U := fun p =>
      r * B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) -
        r⁻¹ * B (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)
    let V := fun p => r⁻¹ *
      (B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 1 p) +
        B (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 0 p))
    (∫ p in S, deriv eta (p 0) * rho (p 1) * (-(r ^ 2) * V p) +
      eta (p 0) * deriv rho (p 1) * U p) = 0 := by
  let U := fun (C : ah9 (n := (n + 1) + 1)
      e R c0 c1 H0 H1 (c9 / circumference) degree) (p : aW) =>
    r * B (C.annulus.map p) (C.annulus.column 0 p) (C.annulus.column 0 p) -
      r⁻¹ * B (C.annulus.map p) (C.annulus.column 1 p) (C.annulus.column 1 p)
  let V := fun (C : ah9 (n := (n + 1) + 1)
      e R c0 c1 H0 H1 (c9 / circumference) degree) (p : aW) => r⁻¹ *
    (B (C.annulus.map p) (C.annulus.column 0 p) (C.annulus.column 1 p) +
      B (C.annulus.map p) (C.annulus.column 1 p) (C.annulus.column 0 p))
  have hi (i j : Fin 2) : Integrable (fun p =>
      B (A.annulus.map p) (A.annulus.column i p) (A.annulus.column j p)) mu :=
    A.annulus.fKq B hB hei.isEmbedding hb i j
  have hUi : Integrable (U A) mu := ((hi 0 0).const_mul r).sub ((hi 1 1).const_mul r⁻¹)
  have hVi : Integrable (fun p => -(r ^ 2) * V A p) mu :=
    (((hi 0 1).add (hi 1 0)).const_mul r⁻¹).const_mul (-(r ^ 2))
  have hbase (C : ah9 (n := (n + 1) + 1)
      e R c0 c1 H0 H1 (c9 / circumference) degree)
      (hC : ∀ s : ℝ, 0 < s →
        ∀ Z : ah9 (n := (n + 1) + 1)
            e R c0 c1 H0 H1 (c9 / circumference) degree,
          C.annulus.anI B r ≤ Z.annulus.anI B s)
      (xi : ℝ → ℝ) (hxi : ContDiff ℝ ∞ xi)
      (hxp : Function.Periodic xi c9) (hx0 : xi 0 = 0) :
      (∫ p in S, deriv xi (p 0) * rho (p 1) * (-(r ^ 2) * V C p) +
        xi (p 0) * deriv rho (p 1) * U C p) = 0 := by
    obtain ⟨W, -, -, hW, hmap, hcol, -, -, -, uqk⟩ :=
      k7P P Q he hei yA hR C g B hB hpos
        hdiag hr hC
    have hxP : xi c9 = 0 := by simpa only [zero_add, hx0] using hxp 0
    have h := uql P Q e he hei.isEmbedding
      yA R hR W g B hB hb hdiag hr (uqk r hr) hW hxi jD hx0 hxP fKe
    change (∫ p in S, deriv xi (p 0) * rho (p 1) * (-(r ^ 2) * V W p) +
      xi (p 0) * deriv rho (p 1) * U W p) = 0 at h
    calc
      _ = ∫ p in S, deriv xi (p 0) * rho (p 1) * (-(r ^ 2) * V W p) +
          xi (p 0) * deriv rho (p 1) * U W p := by
        apply integral_congr_ae
        filter_upwards [hmap] with p hp
        dsimp only [U, V]
        rw [hp, hcol]
      _ = 0 := h
  apply oy5 hVi hUi jD (hbase A ai4) ?_ jh p8
  intro xi hxi hxp clC
  obtain ⟨C, hmap, hcol, zQ, -⟩ := A.oy4
    hc0 hc1 bO1 bLF hH0 hH1 hdegree B hB hei.isEmbedding hb r (ai4 r hr)
  have hC : ∀ s : ℝ, 0 < s →
      ∀ Z : ah9 (n := (n + 1) + 1)
          e R c0 c1 H0 H1 (c9 / circumference) degree,
        C.annulus.anI B r ≤ Z.annulus.anI B s :=
    fun s hs Z => (zQ r).trans_le (ai4 s hs Z)
  let theta : ℝ → ℝ := fun x => xi (x + half)
  have ht : ContDiff ℝ ∞ theta := hxi.comp (contDiff_id.add contDiff_const)
  have htp : Function.Periodic theta c9 := by
    intro x
    dsimp only [theta]
    rw [show x + c9 + half = (x + half) + c9 by ring, hxp]
  have ht0 : theta 0 = 0 := by simpa only [theta, zero_add] using clC
  have h := hbase C hC theta ht htp ht0
  have heq : (∫ p in S, deriv theta (p 0) * rho (p 1) * (-(r ^ 2) * V C p) +
      theta (p 0) * deriv rho (p 1) * U C p) =
      ∫ p in S, deriv theta (p 0) * rho (p 1) * (-(r ^ 2) * V A (T p)) +
        theta (p 0) * deriv rho (p 1) * U A (T p) := by
    apply integral_congr_ae
    filter_upwards [hcol 0, hcol 1] with p h0 h1
    dsimp only [U, V]
    rw [hmap, h0, h1]
    rfl
  rw [heq, oy6 hVi hUi hxi hxp jD] at h
  exact h
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "S" => interior pJ
theorem ug3
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (ad9 : ℝ → P.charts.Point)
    (axj : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (a5p : aKM P ad9 time) (q0 : Q.circle.Point)
    {e : Q.charts.Point → EuclideanSpace ℝ (Fin m)}
    (he : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) ∞ e) (hei : IsClosedEmbedding e)
    (yA : q6.aKE (n := (n + 1) + 1) e)
    {axK : EuclideanSpace ℝ (Fin m) →L[ℝ] aW}
    (bb9 : ∀ q, axK (e q) = aSK q.1.2)
    {c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {D : ℝ}
    (A : ah9 (n := (n + 1) + 1) e axK
      (anB Q q0 ∘ ad9) c1 H0 H1 (c9 / circumference) D)
    (hA : ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) 1 A.annulus.map S)
    (hc1 : Continuous (e ∘ c1))
    (hH0 : ∀ y, H0 (y + c9) = H0 y + D)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + D)
    (hquot : ∀ y, P.circle.quotient (H0 y) = (ad9 y).2)
    (B : Q.charts.Point → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (hB : Continuous B) {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hpos : ∀ q v, 0 ≤ B q v v) {modulus : ℝ} (hmod : 0 < modulus)
    (ai4 : ∀ C : ah9 (n := (n + 1) + 1) e axK
        (anB Q q0 ∘ ad9) c1 H0 H1 (c9 / circumference) D,
      A.annulus.anI B modulus ≤ C.annulus.anI B modulus)
    {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) c9) :
    ∃ width C : ℝ, 0 < width ∧ 0 < C ∧
      (∀ x ∈ Icc (x0 - width) (x0 + width), width < x ∧ x + width < c9) ∧
      width < 1 ∧ ∀ x ∈ Icc (x0 - width) (x0 + width),
        ∀ epsilon R : ℝ, 0 < epsilon → R ≤ width →
        ∀ᵐ r ∂volume.restrict (Icc epsilon R),
          let angular := fun theta =>
            (-r * Real.sin theta) • A.annulus.column 0
              (r • lO theta + g8 x 0) +
            (r * Real.cos theta) • A.annulus.column 1
              (r • lO theta + g8 x 0)
          (∫ z in closedBall (g8 x 0) r ∩ S,
            (B (A.annulus.map z) (A.annulus.column 0 z) (A.annulus.column 0 z) +
              B (A.annulus.map z) (A.annulus.column 1 z) (A.annulus.column 1 z)) / 2) ≤
            C * ∫ theta in Icc (0 : ℝ) Real.pi, ‖angular theta‖ ^ 2 := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let c0 := anB Q q0 ∘ ad9
  let p := A.arz x0
  have hc0 : Continuous (e ∘ c0) := he.continuous.comp
    ((csI Q q0).continuous.comp axj.continuous)
  have hreg := juJ P Q time ad9 axj a5p q0 p
  obtain ⟨H, Reconstruct, beta, Lip, rho, delta, eta, K, jD, hdelta, jh, _, hK,
      _, _, hH, zO, hHD, hP, aam, d6r, hPD, hcap, mJ⟩ :=
    uhm P Q e he hei.isEmbedding yA axK bb9
      (fun t => c0 (t + p)) (hreg.1.of_le (by norm_num)) (hreg.2 0)
  obtain ⟨oB, aQs, ko⟩ := uhn
    (A.cQq hH0 hH1).1 hc0 x0 jh hdelta
  let width := min (oB / 4) (min (x0 / 4) (min ((c9 - x0) / 4) (1 / 4)))
  have hw : 0 < width := by
    dsimp only [width]
    exact lt_min (by positivity) (lt_min (by linarith [hx0.1])
      (lt_min (by linarith [hx0.2]) (by norm_num)))
  have hwe : width ≤ oB / 4 := min_le_left _ _
  have hwx : width ≤ x0 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hwP : width ≤ (c9 - x0) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw1 : width ≤ 1 / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbounds (x : ℝ) (hx : x ∈ Icc (x0 - width) (x0 + width)) :
      width < x ∧ x + width < c9 := by
    constructor <;> linarith [hx.1, hx.2, hx0.1, hx0.2]
  have fKg (t : ℝ) : axK (e (c0 t)) =
      lO ((c9 / circumference) * H0 t) := by
    rw [bb9]
    change aSK (ad9 t).2 = _
    rw [← hquot t, dmt]
  have hk : c9 / circumference ≠ 0 :=
    div_ne_zero (by unfold c9; positivity) P.circle.positive.ne'
  let C := (max modulus modulus⁻¹) ^ 2 * bound * K ^ 4 / 4 * (1 + 4 * Real.pi ^ 2) +
    1 + Real.pi * A.annulus.energy B / (delta / 2) ^ 2
  have hC : 0 < C := by
    have hb0 := (norm_nonneg (B (A.annulus.map 0))).trans (hb _)
    have hE := A.annulus.energy_nonneg B hpos
    dsimp only [C]
    positivity
  refine ⟨width, C, hw, hC, hbounds, by linarith, ?_⟩
  intro x hx epsilon R hepsilon hR
  exact (A.uho (he.of_le (by simp)) hei hA B hB hb
    hpos hmod ai4 hc0 hc1 hH0 hH1 H Reconstruct beta jD hdelta hK.le hk
    hH zO hHD hP aam
    (fun y hy => d6r y ((closedBall_subset_ball (by linarith : rho < 2 * rho)) hy)) hPD
    (by simpa only [zero_add] using hcap) mJ fKg
    (fun y hy => ko y (abs_lt.mpr ⟨by linarith [hy.1, hx.1],
      by linarith [hy.2, hx.2]⟩)) hw (hbounds x hx).1 (hbounds x hx).2
    (by linarith) hepsilon hR).2
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff ENNReal NNReal Bundle
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
def d6v {M : Type*} (f : aW → M) (z : Cover) : M :=
  f (dmz (z.2, z.1 - 1))
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ulx
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1) :
    ∃ F : Plane → M, Qn F {p | p ≠ 0} ∧
      (∀ z : Cover, 0 < z.1 → F (afM z) = d6v A.map z) ∧
      ∀ p : Plane, p ≠ 0 → ∃ L : ℝ≥0, ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V,
        g.edist (F x) (F y) ≤ (L : ℝ≥0∞) * edist x y := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : R1Space M := T2Space.r1Space
  let : RegularSpace M := RegularSpace.of_hasBasis
    isCompact_isClosed_basis_nhds (fun _ _ ⟨_, _, h⟩ => h)
  let : T3Space M := ⟨⟩
  let : Bundle.RiemannianBundle (Qi (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qi (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have bqd : LocallyLipschitz (A.map ∘ dmz) :=
    (owF A).2
  let T : Cover → Cover := fun z => (z.2, z.1 - 1)
  have hT : LipschitzWith 1 T :=
    LipschitzWith.of_dist_le_mul (fun _ _ => by simp [T, Prod.dist_eq, max_comm])
  have hlocal : LocallyLipschitz (d6v A.map) :=
    bqd.comp hT.locallyLipschitz
  obtain ⟨F, hdesc⟩ := ow8 (d6v A.map) (by
    intro r t
    change A.map (g8 (c9 * (t + 1)) _) =
      A.map (g8 (c9 * t) _)
    rw [mul_add, mul_one, A.periodic])
  exact ⟨F, uk0 hlocal.continuous hdesc, hdesc,
    uk1 hlocal hdesc⟩
omit [T2Space M] [Qe (𝓡 n) ∞ M] in
theorem uly
    {f : aW → M} {c0 c1 : ℝ → M}
    (hc0 : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 c0)
    (hc1 : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 c1)
    (jG : ∀ p : aW, p 1 ≤ (1 / 4 : ℝ) → f p = c0 (p 0))
    (j4 : ∀ p : aW, (1 / 2 : ℝ) < p 1 → f p = c1 (p 0))
    {z : Cover} (hz : z.1 < (5 / 4 : ℝ) ∨ (3 / 2 : ℝ) < z.1) :
    ContMDiffAt 𝓘(ℝ, Cover) (𝓡 n) 1 (d6v f) z := by
  have hangle : Qj 𝓘(ℝ, Cover) 𝓘(ℝ, ℝ) 1
      (fun w : Cover => c9 * w.2) :=
    contMDiff_iff_contDiff.mpr (contDiff_const.mul contDiff_snd)
  rcases hz with hz | hz
  · apply (hc0.comp hangle).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with w hw
    apply jG
    change (projIcc 0 1 (by norm_num) (w.1 - 1) : ℝ) ≤ 1 / 4
    rw [coe_projIcc]
    exact max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
  · apply (hc1.comp hangle).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with w hw
    apply j4
    change (1 / 2 : ℝ) < (projIcc 0 1 (by norm_num) (w.1 - 1) : ℝ)
    rw [coe_projIcc]
    exact (lt_min (by norm_num) (by linarith)).trans_le (le_max_right _ _)
omit [T2Space M] [Qe (𝓡 n) ∞ M] in
theorem ulz
    {f : aW → M} {F : Plane → M} {c0 c1 : ℝ → M}
    (hc0 : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 c0)
    (hc1 : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 c1)
    (jG : ∀ p : aW, p 1 ≤ (1 / 4 : ℝ) → f p = c0 (p 0))
    (j4 : ∀ p : aW, (1 / 2 : ℝ) < p 1 → f p = c1 (p 0))
    (hdesc : ∀ z : Cover, 0 < z.1 → F (afM z) = d6v f z)
    {p : Plane} (hp : p ≠ 0) (hr : ‖p‖ < (5 / 4 : ℝ) ∨ (3 / 2 : ℝ) < ‖p‖) :
    ContMDiffAt (𝓡 2) (𝓡 n) 1 F p := by
  obtain ⟨z, hz, rfl⟩ := gur hp
  have hr' : z.1 < (5 / 4 : ℝ) ∨ (3 / 2 : ℝ) < z.1 := by
    simpa only [afM, csN, abs_of_pos hz] using hr
  exact uk2 hdesc hz
    (uly hc0 hc1 jG j4 hr')
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
local notation "Strip" => Set.preimage (fun p : Plane => p 1) (Ioo (0 : ℝ) 1)
private theorem period_pos : 0 < c9 := by
  unfold c9
  positivity
theorem uj0
    {g : RiemannianMetric 2 Plane} (D : aO g)
    {H : Plane → ℝ} {V : Cover → ℝ}
    (hHs : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    {P : ℝ} (hP : 0 < P) (e : Qg Cover Cover)
    (hsource : e.source = ajY)
    (htarget : e.target = bSA)
    (he : (e : Cover → Cover) = a1C H V P)
    (hes : ContDiffOn ℝ ∞ e e.source)
    (hei : ContDiffOn ℝ ∞ e.symm e.target) {p : Plane} (hp : p ∈ Strip) :
    (c9 / P) * xZ g (czW e) p 0 0 =
      (c9 / P)⁻¹ * xZ g (czW e) p 1 1 ∧
      xZ g (czW e) p 0 1 = 0 := by
  let L := bAf
  let F := czW e
  have hLt : L p ∈ e.target := htarget ▸ hp
  have hFd : fderiv ℝ F p = (fderiv ℝ (a2S e) (L p)).comp L := by
    simpa only [F, czW, L, ContinuousLinearMap.fderiv] using fderiv_comp p
      (((k8g e hei).contDiffAt
        (e.open_target.mem_nhds hLt)).differentiableAt (by simp)) L.differentiableAt
  let E := g.inner (F p) (D.gradient H (F p)) (D.gradient H (F p))
  have d7 (v w : Plane) :
      E * g.inner (F p) (fderiv ℝ F p v) (fderiv ℝ F p w) =
        (L v).1 * (L w).1 + P ^ 2 * (L v).2 * (L w).2 := by
    rw [hFd]
    exact owM D hHs hdV hP.ne' e hsource he hes hei
      hLt (L v) (L w)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have acN (i j : Fin 2) : xZ g F p i j =
      g.inner (F p) (fderiv ℝ F p (b i)) (fderiv ℝ F p (b j)) := by
    unfold xZ
    rw [mfderiv_eq_fderiv]
    rfl
  have h00 : E * xZ g F p 0 0 = P ^ 2 * c9⁻¹ * c9⁻¹ := by
    rw [acN]
    simpa [L, feu, b, EuclideanSpace.basisFun_apply]
      using d7 (b 0) (b 0)
  have h11 : E * xZ g F p 1 1 = 1 := by
    rw [acN]
    simpa [L, feu, b, EuclideanSpace.basisFun_apply]
      using d7 (b 1) (b 1)
  have h01 : E * xZ g F p 0 1 = 0 := by
    rw [acN]
    simpa [L, feu, b, EuclideanSpace.basisFun_apply]
      using d7 (b 0) (b 1)
  have hE : E ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at h11
    exact zero_ne_one h11
  constructor
  · apply mul_left_cancel₀ hE
    have bqz : (c9 / P) * (P ^ 2 * c9⁻¹ * c9⁻¹) =
        (c9 / P)⁻¹ := by
      field_simp [hP.ne', period_pos.ne']
    calc
      E * ((c9 / P) * xZ g F p 0 0) =
          (c9 / P) * (E * xZ g F p 0 0) := by ring
      _ = (c9 / P) * (P ^ 2 * c9⁻¹ * c9⁻¹) := by rw [h00]
      _ = (c9 / P)⁻¹ := bqz
      _ = E * ((c9 / P)⁻¹ * xZ g F p 1 1) := by
        rw [mul_left_comm E, h11, mul_one]
  · exact (mul_eq_zero.mp h01).resolve_left hE
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem uix
    {H : Plane → ℝ} {V : Cover → ℝ} (hHc : Continuous H)
    (hHs : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    {P : ℝ} (hP : P ≠ 0) (e : Qg Cover Cover)
    (hsource : e.source = ajY) (htarget : e.target = bSA)
    (he : (e : Cover → Cover) = a1C H V P)
    (hes : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target) :
    ∃ K : ℝ≥0, LipschitzOnWith K (a2S e) e.target := by
  obtain ⟨c, C, hc, -, hbound⟩ := ulw
    D hHc hHs ab7 hinner o9 hdV P e hsource he hes hei
  have hnon (x : Plane) (hx : x ∈ aaP) : fderiv ℝ H x ≠ 0 := by
    intro hzero
    have hb := (hbound x hx).1
    rw [hzero, norm_zero] at hb
    exact hc.not_ge hb
  obtain ⟨b, hb, zQ⟩ :=
    uiM D hHc hHs ab7 hinner o9 hnon
  have hBc : Continuous g.jd := continuous_iff_continuousAt.mpr
    (fun x => (g.afL x).continuousAt)
  obtain ⟨a, ha, d7⟩ := q6.sP8 dAq
    g.jd hBc.continuousOn (fun x _ v hv => g.pos x v hv)
  let K : ℝ≥0 := ⟨Real.sqrt ((1 + P ^ 2) / (b * a)), Real.sqrt_nonneg _⟩
  have cr4 : (K : ℝ) ^ 2 = (1 + P ^ 2) / (b * a) :=
    Real.sq_sqrt (div_nonneg (by positivity) (mul_pos hb ha).le)
  have hcoeff : (b * a) * (K : ℝ) ^ 2 = 1 + P ^ 2 := by
    rw [cr4]
    field_simp
  have hFd (y : Cover) (hy : y ∈ e.target) :
      DifferentiableAt ℝ (a2S e) y :=
    ((k8g e hei).contDiffAt
      (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  refine ⟨K, ?_⟩
  apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le hFd
  · intro y hy
    change ‖fderiv ℝ (a2S e) y‖ ≤ (K : ℝ)
    apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
    intro v
    have hxA : a2S e y ∈ aaP :=
      bWw (hsource ▸ e.map_target hy)
    have fKn := d7 (a2S e y)
      (((csL _).mpr hxA).le) (fderiv ℝ (a2S e) y v)
    have hE := zQ _ hxA
    have hnonneg : 0 ≤ g.inner (a2S e y)
        (fderiv ℝ (a2S e) y v)
        (fderiv ℝ (a2S e) y v) := by
      by_cases hz : fderiv ℝ (a2S e) y v = 0
      · simp [hz]
      · exact (g.pos _ _ hz).le
    have aro := owM D hHs hdV hP
      e hsource he hes hei hy v v
    have hleft : (b * a) * ‖fderiv ℝ (a2S e) y v‖ ^ 2 ≤
        v.1 ^ 2 + P ^ 2 * v.2 ^ 2 := by
      calc
        _ = b * (a * ‖fderiv ℝ (a2S e) y v‖ ^ 2) := by ring
        _ ≤ b * g.inner (a2S e y)
            (fderiv ℝ (a2S e) y v)
            (fderiv ℝ (a2S e) y v) :=
          mul_le_mul_of_nonneg_left fKn hb.le
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_right hE hnonneg
          rw [aro] at h
          nlinarith
    have hv0 : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg v.1) (norm_nonneg v)).mpr (norm_fst_le v)
    have hv1 : v.2 ^ 2 ≤ ‖v‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg v.2) (norm_nonneg v)).mpr (norm_snd_le v)
    have hright : v.1 ^ 2 + P ^ 2 * v.2 ^ 2 ≤ (1 + P ^ 2) * ‖v‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hv1 (sq_nonneg P)
      nlinarith
    have aek : ‖fderiv ℝ (a2S e) y v‖ ^ 2 ≤
        ((K : ℝ) * ‖v‖) ^ 2 := by
      apply (mul_le_mul_iff_right₀ (mul_pos hb ha)).mp
      calc
        _ ≤ (1 + P ^ 2) * ‖v‖ ^ 2 := hleft.trans hright
        _ = _ := by rw [mul_pow, ← mul_assoc, hcoeff]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg v))).mp aek
  · rw [htarget]
    exact (convex_Ioo (0 : ℝ) 1).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
end PoincareMT.agK
end
end
section
noncomputable section
open Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem jvb
    (g : RiemannianMetric n M) (f : Plane → M) {k : Plane → Plane} {p : Plane}
    (hk : ContDiffAt ℝ 1 k p) (gs5 : (fderiv ℝ k p).IsInvertible) :
    abV g (f ∘ k) p =
      |(fderiv ℝ k p).det| * abV g f (k p) := by
  by_cases hf : MDifferentiableAt (𝓡 2) (𝓡 n) f (k p)
  · exact q6.gmN g hf (hk.differentiableAt one_ne_zero)
  · obtain ⟨A, hA⟩ := gs5
    have hstrict : HasStrictFDerivAt k (A : Plane →L[ℝ] Plane) p := by
      rw [hA]
      exact hk.hasStrictFDerivAt one_ne_zero
    let q := hstrict.localInverse k A p
    have hcomp : ¬MDifferentiableAt (𝓡 2) (𝓡 n) (f ∘ k) p := by
      intro h
      have wL := h.comp_of_eq (k p)
        hstrict.to_localInverse.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
        hstrict.localInverse_apply_image
      have heq : (f ∘ k) ∘ q =ᶠ[𝓝 (k p)] f :=
        hstrict.eventually_right_inverse.mono (fun x hx => congrArg f hx)
      exact hf (heq.mdifferentiableAt_iff.mp wL)
    have hzero {h : Plane → M} {z : Plane}
        (hh : ¬MDifferentiableAt (𝓡 2) (𝓡 n) h z) : abV g h z = 0 := by
      have acN : xZ g h z = 0 := by
        ext i j
        simp only [xZ, mfderiv_zero_of_not_mdifferentiableAt hh]
        change g.inner (h z) 0 0 = 0
        simp
      simp [abV, acN]
    rw [hzero hf, hzero hcomp, mul_zero]
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
def caz (p : Plane) : Plane :=
  afM (bAf p + (1, 0))
theorem ju8 : ContDiff ℝ ∞ caz :=
  bfx.comp (bAf.contDiff.add contDiff_const)
theorem ulm {p : Plane} (hp : p 1 ∈ Ioo (0 : ℝ) 1) :
    caz p ∈ aaP := by
  apply bWw
  change 1 < p 1 + 1 ∧ p 1 + 1 < 2
  constructor <;> linarith [hp.1, hp.2]
theorem oxg {p : Plane} (hp : p 1 ∈ Ioo (0 : ℝ) 1) :
    (fderiv ℝ caz p).IsInvertible := by
  have hz : (bAf p + (1, 0)).1 ≠ 0 := by
    change p 1 + 1 ≠ 0
    linarith [hp.1]
  obtain ⟨A, hA⟩ := h7p hz
  have hsurj : Function.Surjective bAf :=
    fun y => ⟨g8 (c9 * y.2) y.1, owV y⟩
  let B : Plane ≃L[ℝ] Cover :=
    (LinearEquiv.ofBijective bAf.toLinearMap
      ⟨k8m, hsurj⟩).toContinuousLinearEquiv
  have hD := (bfx.differentiable (by simp)
    (bAf p + (1, 0))).hasFDerivAt.comp p
      (bAf.hasFDerivAt.add_const (1, 0))
  refine ⟨B.trans A, ?_⟩
  change A.toContinuousLinearMap.comp B.toContinuousLinearMap = _
  rw [show fderiv ℝ caz p =
    (fderiv ℝ afM (bAf p + (1, 0))).comp
      bAf from hD.fderiv, ← hA]
  rfl
theorem ju9 :
    InjOn caz bqA := by
  intro p hp q hq hpq
  have c93 := h7s hp
  have biv := h7s hq
  obtain ⟨k, hk⟩ := ow7
    (z := bAf p + (1, 0)) (w := bAf q + (1, 0))
    (by change 0 < p 1 + 1; linarith [hp.1.1])
    (by change 0 < q 1 + 1; linarith [hq.1.1]) hpq
  have hk2 : (bAf p).2 = (bAf q).2 + (k : ℝ) := by
    simpa only [Prod.snd_add, add_zero] using congrArg Prod.snd hk
  have hlo : (-1 : ℝ) < (k : ℝ) := by linarith [c93.2.1, biv.2.2]
  have hhi : (k : ℝ) < 1 := by linarith [c93.2.2, biv.2.1]
  have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
  have bZX : k < 1 := by exact_mod_cast hhi
  have hk0 : k = 0 := by omega
  have jU : bAf p + (1, 0) =
      bAf q + (1, 0) := by
    simpa only [hk0, Int.cast_zero, Prod.mk_zero_zero, add_zero] using hk
  exact k8m (add_right_cancel jU)
theorem jva :
    caz '' bqA = aaP := by
  have hP : 0 < c9 := by unfold c9; positivity
  apply Subset.antisymm
  · rintro p ⟨q, hq, rfl⟩
    exact ulm hq.1
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := juV hp
    let k : ℤ := ⌊z.2⌋
    let q : Plane := g8 (c9 * (z.2 - (k : ℝ))) (z.1 - 1)
    have hfrac : z.2 - (k : ℝ) ∈ Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hq : q ∈ bqA := by
      change (0 < z.1 - 1 ∧ z.1 - 1 < 1) ∧
        0 ≤ c9 * (z.2 - (k : ℝ)) ∧ c9 * (z.2 - (k : ℝ)) < c9
      exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩,
        mul_nonneg hP.le hfrac.1, by nlinarith [hfrac.2]⟩
    refine ⟨q, hq, ?_⟩
    have jU : bAf q + (1, 0) = (z.1, z.2 - (k : ℝ)) := by
      simp only [q, feu, g8, Matrix.cons_val_zero,
        Matrix.cons_val_one, Prod.mk_add_mk, sub_add_cancel, add_zero,
        ← mul_assoc, inv_mul_cancel₀ hP.ne', one_mul]
    have p8 : Function.Periodic (fun t : ℝ => afM (z.1, t)) 1 := by
      intro t
      simpa only [Prod.mk_add_mk, add_zero] using d6s (z.1, t)
    rw [caz, jU]
    simpa only [mul_one, Prod.eta] using p8.sub_int_mul_eq (x := z.2) k
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
theorem uD0
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < T) (hinj : InjOn gamma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {K U V C O : Set d6} (hK : Ql K)
    (cQK : ∀ t ∈ Ioo (0 : ℝ) T, gamma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma '' Icc 0 T ∪ K) (hfV : frontier V = frontier U)
    (acX : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      gamma t + r • ajJ (deriv gamma t) ∈ U)
    (d : ℝ → d6)
    (hd : ∀ t ∈ Icc a b, 0 < inner ℝ (ajJ (deriv gamma t)) (d t))
    (hC : IsClosed C) (kO : ∀ t ∈ Ioo a b, gamma t ∉ C)
    (arf : ∀ z ∈ Icc (0 : ℝ) 1,
      gamma a + z • d a ∈ C ∧ gamma b + z • d b ∈ C)
    (cs5 cs6 : d6 →L[ℝ] ℝ)
    (dAD : cs5 (d a) = 0) (bkA : cs6 (d b) = 0)
    (d6T : 0 < cs5 (deriv gamma a)) (d6U : cs6 (deriv gamma b) < 0)
    {WA WB : Set d6} (hWA : IsOpen WA) (hWB : IsOpen WB)
    (haW : gamma a ∈ WA) (hbW : gamma b ∈ WB)
    (eNx : ∀ z ∈ C ∩ WA, cs5 (z - gamma a) ≤ 0)
    (cQJ : ∀ z ∈ C ∩ WB, cs6 (z - gamma b) ≤ 0)
    (hO : IsOpen O) (d6Z : gamma '' Icc a b ⊆ O) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℝ)
      (L : Fin n → d6 ≃L[ℝ] (ℝ × ℝ))
      (G : Fin n → Qg ℝ ℝ) (f : Fin n → ℝ → ℝ),
      0 < n ∧ StrictMono c ∧ c 0 = a ∧ c (Fin.last n) = b ∧
      ∃ epsilon > 0, epsilon ≤ 1 ∧
        ∀ lengths : Fin (n + 1) → ℝ, (∀ k, lengths k ∈ Ioo (0 : ℝ) epsilon) →
          ∃ B : ∀ i : Fin n,
            ajc
              (m8.trans (L i).symm).toHomeomorph.toOpenPartialHomeomorph
              (f i) (G i (c i.castSucc)) (G i (c i.succ))
              (L i (d (c i.castSucc))).1 (L i (d (c i.castSucc))).2
              (L i (d (c i.succ))).1 (L i (d (c i.succ))).2
              (lengths i.castSucc) (lengths i.succ),
            (∀ i, (B i).carrier ⊆ O) ∧
            (∀ i, (B i).akz = gamma '' Icc (c i.castSucc) (c i.succ) ∧
              (B i).akV = segment ℝ (gamma (c i.castSucc))
                (gamma (c i.castSucc) + lengths i.castSucc • d (c i.castSucc)) ∧
              (B i).ajW = segment ℝ (gamma (c i.succ))
                (gamma (c i.succ) + lengths i.succ • d (c i.succ)) ∧
              (B i).carrier ⊆ closure U ∧ (B i).carrier \ (B i).akz ⊆ U) ∧
            (∀ i j : Fin n, i.succ < j.castSucc → Disjoint (B i).carrier (B j).carrier) ∧
            (∀ i j : Fin n, i.succ = j.castSucc →
              (B i).carrier ∩ (B j).carrier = segment ℝ (gamma (c i.succ))
                (gamma (c i.succ) + lengths i.succ • d (c i.succ))) ∧
            ∀ i, C ∩ (B i).carrier =
              (if c i.castSucc = a then (B i).akV else ∅) ∪
                (if c i.succ = b then (B i).ajW else ∅) := by
  obtain ⟨n, c, L, G, f, hf, P, rho, jD, hn, hc, fO, hlast,
      r7, aa9, hsep, hadj, eNw⟩ :=
    lcq hg hab
      (hinj.mono (Icc_subset_Icc ha.le hb.le))
      (fun t ht => l7 t ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩) d hd
      hC kO cs5 cs6 dAD bkA d6T d6U hWA hWB haW hbW eNx cQJ
  let S (i : Fin n) := (P i).aIh (L i).symm (G i).open_target (hf i)
  have j8 (k : Fin (n + 1)) : c k ∈ Icc a b := by
    constructor
    · simpa only [fO] using hc.monotone (Fin.zero_le k)
    · simpa only [hlast] using hc.monotone (Fin.le_last k)
  have hSO (i : Fin n) : ∀ t ∈ Icc (0 : ℝ) 1, S i (t, 0) ∈ O := by
    intro t ht
    apply d6Z
    apply image_mono (Icc_subset_Icc (j8 i.castSucc).1 (j8 i.succ).2)
    rw [← (aa9 i).2.2]
    exact ⟨t, ht, rfl⟩
  have oT (i : Fin n) := jw0 (S i)
    (fun t ht => (aa9 i).2.1 ⟨ht, neg_lt_zero.mpr jD, jD⟩) hO (hSO i)
  choose width oT bV1 using oT
  obtain ⟨eta, jh, fK7⟩ := d6M width oT
  let delta := min rho eta
  have hdelta : 0 < delta := lt_min jD jh
  have hdr : delta ≤ rho := min_le_left _ _
  have hdw (i : Fin n) : delta ≤ width i := (min_le_right _ _).trans (fK7 i)
  have aG1 (i : Fin n) :
      S i '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta) ⊆
        S i '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-rho) rho) :=
    image_mono (prod_subset_prod_right (Ioo_subset_Ioo (neg_le_neg hdr) hdr))
  have lcz (i : Fin n) : S i '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta) ⊆ O :=
    (image_mono (prod_subset_prod_right
      (Ioo_subset_Ioo (neg_le_neg (hdw i)) (hdw i)))).trans (bV1 i).2
  obtain ⟨epsilon, hepsilon, dmH, aQl⟩ :=
    oDY hg hinj ha hb l7
      hK cQK hU hV hUV cW hfV acX d hd arf c L G f hf P
      hc fO hlast r7 hdelta (fun i => (aa9 i).2.2)
      (fun i j hij => (hsep i j hij).mono (aG1 i) (aG1 j))
      (fun i j hij t ht s hs z w hz hw =>
        hadj i j hij t ht s hs z w (hz.trans_le hdr) (hw.trans_le hdr))
      (fun i t ht z hz => eNw i t ht z (hz.trans_le hdr))
  refine ⟨n, c, L, G, f, hn, hc, fO, hlast, epsilon, hepsilon, dmH, ?_⟩
  intro lengths dOv
  obtain ⟨B, hBO, hB, cQJ, lcA, hCB⟩ := aQl lengths dOv
  exact ⟨B, fun i => (hBO i).trans (lcz i), hB, cQJ, lcA, hCB⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
theorem oFy
    {gamma d : ℝ → d6} {a b : ℝ} {n : ℕ}
    (c : Fin (n + 1) → ℝ) (hc : StrictMono c)
    (fO : c 0 = a) (hlast : c (Fin.last n) = b)
    (L : Fin n → d6 ≃L[ℝ] (ℝ × ℝ))
    (G : Fin n → Qg ℝ ℝ) (f : Fin n → ℝ → ℝ)
    (lengths : Fin (n + 1) → ℝ)
    (B : ∀ i : Fin n,
      ajc
        (m8.trans (L i).symm).toHomeomorph.toOpenPartialHomeomorph
        (f i) (G i (c i.castSucc)) (G i (c i.succ))
        (L i (d (c i.castSucc))).1 (L i (d (c i.castSucc))).2
        (L i (d (c i.succ))).1 (L i (d (c i.succ))).2
        (lengths i.castSucc) (lengths i.succ))
    (fq : ∀ i, (B i).akz = gamma '' Icc (c i.castSucc) (c i.succ) ∧
      (B i).akV = segment ℝ (gamma (c i.castSucc))
        (gamma (c i.castSucc) + lengths i.castSucc • d (c i.castSucc)) ∧
      (B i).ajW = segment ℝ (gamma (c i.succ))
        (gamma (c i.succ) + lengths i.succ • d (c i.succ)))
    (hadj : ∀ i j : Fin n, i.succ = j.castSucc →
      (B i).carrier ∩ (B j).carrier = segment ℝ (gamma (c i.succ))
        (gamma (c i.succ) + lengths i.succ • d (c i.succ))) :
    (∀ i j : Fin n, i.succ = j.castSucc →
      (fun u : ℝ => gamma (c i.succ) + u • d (c i.succ)) '' Ioo 0 (lengths i.succ) ⊆
        interior ((B i).carrier ∪ (B j).carrier)) ∧
    frontier (⋃ i, (B i).carrier) ⊆
      gamma '' Icc a b ∪ (⋃ i, (B i).bqG) ∪
        (⋃ i, ⋃ (_ : c i.castSucc = a), (B i).akV) ∪
          (⋃ i, ⋃ (_ : c i.succ = b), (B i).ajW) := by
  classical
  have jwV (i : Fin n) :
      (L i).symm (G i (c i.castSucc), f i (G i (c i.castSucc))) = gamma (c i.castSucc) := by
    have h := dmT (L i).symm (B i)
    simp only [Prod.eta, (L i).symm_apply_apply] at h
    exact dQl (h.symm.trans (fq i).2.1)
  have jwW (i : Fin n) :
      (L i).symm (G i (c i.succ), f i (G i (c i.succ))) = gamma (c i.succ) := by
    have h := dau (L i).symm (B i)
    simp only [Prod.eta, (L i).symm_apply_apply] at h
    exact dQl (h.symm.trans (fq i).2.2)
  have hcancel (i j : Fin n) (hij : i.succ = j.castSucc) :
      (fun u : ℝ => gamma (c i.succ) + u • d (c i.succ)) '' Ioo 0 (lengths i.succ) ⊆
        interior ((B i).carrier ∪ (B j).carrier) := by
    have hi : (fun u : ℝ => gamma (c i.succ) + u • d (c i.succ)) ''
        Ioo 0 (lengths i.succ) ⊆ ((B i).ajE true).map '' Ioo (0 : ℝ) 1 := by
      simpa only [Prod.eta, (L i).symm_apply_apply, jwW] using
        oIy (L i).symm (B i)
    have hj : (fun u : ℝ => gamma (c i.succ) + u • d (c i.succ)) ''
        Ioo 0 (lengths i.succ) ⊆ ((B j).ajE false).map '' Ioo (0 : ℝ) 1 := by
      simpa only [Prod.eta, (L j).symm_apply_apply, jwV, hij] using
        oIz (L j).symm (B j)
    apply (subset_inter hi hj).trans
    apply (B i).jyq (B j) true false
    · rw [(B i).aVu, (B j).aVu]
      simp only [Bool.false_eq_true, ↓reduceIte, (fq i).2.2, (fq j).2.1, hij]
    · rw [hadj i j hij, ← (fq i).2.2]
      exact fun _ hz => (B i).b9t (Or.inr hz)
  have htop (i : Fin n) :
      gamma (c i.castSucc) + lengths i.castSucc • d (c i.castSucc) ∈ (B i).bqG ∧
      gamma (c i.succ) + lengths i.succ • d (c i.succ) ∈ (B i).bqG := by
    constructor
    · simpa only [Prod.eta, (L i).symm_apply_apply, jwV] using
        uPA (L i).symm (B i)
    · simpa only [Prod.eta, (L i).symm_apply_apply, jwW] using
        oHp (L i).symm (B i)
  have j8 (k : Fin (n + 1)) : c k ∈ Icc a b := by
    constructor
    · simpa only [fO] using hc.monotone (Fin.zero_le k)
    · simpa only [hlast] using hc.monotone (Fin.le_last k)
  refine ⟨hcancel, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp
    (Poincare.Topology.jyr
      (fun i => (B i).carrier) (fun i => (B i).aoL) hp)
  have hnot (j k : Fin n) : p ∉ interior ((B j).carrier ∪ (B k).carrier) := by
    intro hint
    exact hp.2 (interior_mono
      (union_subset (subset_iUnion _ j) (subset_iUnion _ k)) hint)
  rw [(B i).fF2] at hi
  rcases hi with ((jG | j4) | hleft) | hright
  · apply Or.inl (Or.inl (Or.inl ?_))
    rw [(fq i).1] at jG
    obtain ⟨s, hs, rfl⟩ := jG
    exact ⟨s, ⟨(j8 i.castSucc).1.trans hs.1, hs.2.trans (j8 i.succ).2⟩, rfl⟩
  · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, j4⟩)))
  · by_cases hia : c i.castSucc = a
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hia, hleft⟩⟩))
    rw [(fq i).2.1, ← d66 _ _
      (B i).dNY.le] at hleft
    obtain ⟨u, hu, hup⟩ := hleft
    by_cases hu0 : u = 0
    · apply Or.inl (Or.inl (Or.inl ?_))
      exact ⟨c i.castSucc, j8 _, by simpa only [hu0, zero_smul, add_zero] using hup⟩
    by_cases ia9 : u = lengths i.castSucc
    · apply Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)))
      exact hup ▸ (ia9.symm ▸ (htop i).1)
    have hi0 : 0 < i.val := by
      by_contra hn
      have hzero : i.castSucc = 0 := Fin.ext (by dsimp; omega)
      exact hia (hzero ▸ fO)
    let j : Fin n := ⟨i.val - 1, by omega⟩
    have hji : j.succ = i.castSucc := Fin.ext (by dsimp [j]; omega)
    apply False.elim (hnot j i (hcancel j i hji ?_))
    rw [hji]
    exact ⟨u, ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 ia9⟩, hup⟩
  · by_cases hib : c i.succ = b
    · exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hib, hright⟩⟩)
    rw [(fq i).2.2, ← d66 _ _
      (B i).erL.le] at hright
    obtain ⟨u, hu, hup⟩ := hright
    by_cases hu0 : u = 0
    · apply Or.inl (Or.inl (Or.inl ?_))
      exact ⟨c i.succ, j8 _, by simpa only [hu0, zero_smul, add_zero] using hup⟩
    by_cases ia9 : u = lengths i.succ
    · apply Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)))
      exact hup ▸ (ia9.symm ▸ (htop i).2)
    have c0s : i.val + 1 < n := by
      by_contra hn
      have hlast' : i.succ = Fin.last n := Fin.ext (by dsimp; omega)
      exact hib (hlast' ▸ hlast)
    let j : Fin n := ⟨i.val + 1, c0s⟩
    have hij : i.succ = j.castSucc := Fin.ext rfl
    apply False.elim (hnot i j (hcancel i j hij ?_))
    exact ⟨u, ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 ia9⟩, hup⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
section Band
variable {F : Qg d6 d6}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
theorem eNB (right : Bool)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (B.ajE right).map t ∈ B.akz ↔ t = 0 := by
  let e : ℝ := if right then 1 else 0
  have he : e ∈ Icc (0 : ℝ) 1 := by cases right <;> simp [e]
  have ju := B.height_pos he
  have hmap : (B.ajE right).map t =
      B.coordinates (m8.symm (e, t * B.height e)) :=
    B.bSf right t
  rw [hmap, ← ldR B]
  constructor
  · rintro ⟨x, hx, hxp⟩
    have hsrc := eNH B he
      ⟨mul_nonneg ht.1 ju.le, by nlinarith [ht.2]⟩
    have eMk := eNH B hx
      ⟨le_rfl, (B.height_pos hx).le⟩
    have aae := B.coordinates.injOn eMk hsrc hxp
    have h := congrArg (fun q => (m8 q).2) aae
    simp only [m8.apply_symm_apply] at h
    exact (mul_eq_zero.mp h.symm).resolve_right ju.ne'
  · rintro rfl
    exact ⟨e, he, by simp only [zero_mul]⟩
theorem oIc (right : Bool)
    {U : Set d6} (wD : B.carrier \ B.akz ⊆ U) :
    (B.ajE right).map '' Ioc (0 : ℝ) 1 ⊆ U := by
  rintro z ⟨t, ht, rfl⟩
  apply wD
  refine ⟨B.aoL.frontier_subset
    (B.cPt right ⟨t, Ioc_subset_Icc_self ht, rfl⟩), ?_⟩
  intro h
  exact ht.1.ne' ((eNB B right
    (Ioc_subset_Icc_self ht)).mp h)
theorem jxs (right : Bool)
    {U K : Set d6} (wD : B.carrier \ B.akz ⊆ U)
    (hdisj : Disjoint U K) :
    (if right then B.ajW else B.akV) ∩ K ⊆ {(B.ajE right).map 0} := by
  rw [← B.aVu]
  rintro z ⟨⟨t, ht, rfl⟩, hzK⟩
  by_cases ht0 : t = 0
  · simp only [ht0, mem_singleton_iff]
  · exact False.elim (disjoint_left.mp hdisj
      (oIc B right wD
        ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩, rfl⟩) hzK)
end Band
section ia8
variable (L : (ℝ × ℝ) ≃L[ℝ] d6)
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc
    (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
    lo a b ua wa ub wb ra rb)
theorem erC :
    (B.ajE false).map 0 = L (a, lo a) := by
  rw [B.bSf]
  change B.coordinates (m8.symm (0, 0 * B.height 0)) = _
  rw [zero_mul]
  have h := jyo L B B.cuts.left.dNV
  simpa only [B.cuts.left.dQF, zero_smul, add_zero] using h
theorem d65 :
    (B.ajE true).map 0 = L (b, lo b) := by
  rw [B.bSf]
  change B.coordinates (m8.symm (1, 0 * B.height 1)) = _
  rw [zero_mul]
  have h := jyp L B B.cuts.right.dNV
  simpa only [B.cuts.right.dQF, zero_smul, add_zero] using h
end ia8
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
private theorem oFh
    {F : Qg d6 d6}
    {f : ℝ → ℝ} {a b ua wa ub wb ra rb delta : ℝ}
    (B : ajc F f a b ua wa ub wb ra rb)
    (S : Qg (ℝ × ℝ) d6)
    {U : Set d6} (hd : 0 < delta)
    (jU : ∀ q, B.coordinates q = S (m8 q))
    (ju : ∀ t ∈ Icc (0 : ℝ) 1, B.height t < delta)
    (o7 : B.carrier = S ''
      {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ B.height q.1})
    (lU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) delta,
      (t, z) ∈ S.source ∧ S (t, z) ∈ closure U ∧ (0 < z → S (t, z) ∈ U)) :
    B.akz = (fun t => S (t, 0)) '' Icc (0 : ℝ) 1 ∧
      B.carrier ⊆ S '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta) ∧
      B.carrier ⊆ closure U ∧ B.carrier \ B.akz ⊆ U := by
  have acR : B.akz = (fun t => S (t, 0)) '' Icc (0 : ℝ) 1 := by
    rw [← ldR B]
    exact image_congr (fun t _ => by rw [jU, m8.apply_symm_apply])
  refine ⟨acR, ?_, ?_, ?_⟩
  · rw [o7]
    apply image_mono
    intro q hq
    exact ⟨hq.1, ⟨by linarith [hq.2.1], hq.2.2.trans_lt (ju q.1 hq.1)⟩⟩
  · rw [o7]
    rintro _ ⟨q, hq, rfl⟩
    exact (lU q.1 hq.1 q.2
      ⟨hq.2.1, (hq.2.2.trans_lt (ju q.1 hq.1)).le⟩).2.1
  · rintro p ⟨hp, hnot⟩
    rw [o7] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hpos : 0 < q.2 := by
      by_contra hn
      have hz : q.2 = 0 := le_antisymm (le_of_not_gt hn) hq.2.1
      apply hnot
      rw [acR]
      exact ⟨q.1, hq.1, by rw [← hz]⟩
    exact (lU q.1 hq.1 q.2
      ⟨hq.2.1, (hq.2.2.trans_lt (ju q.1 hq.1)).le⟩).2.2 hpos
theorem uG2
    (L R : (ℝ × ℝ) ≃L[ℝ] d6)
    {X Y : Set ℝ} (hX : IsOpen X) (hY : IsOpen Y)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f X) (hg : ContDiffOn ℝ ∞ g Y)
    {a b c d ua wa ub wb uc wc ud wd delta : ℝ}
    (hab : a < b) (hcd : c < d) (hI : Icc a b ⊆ X) (hJ : Icc c d ⊆ Y)
    (P : aF9 f a b ua wa ub wb)
    (Q : aF9 g c d uc wc ud wd)
    {p w : d6}
    (ldS : L (b, f b) = p) (ldT : R (c, g c) = p)
    (ldU : L (ub, wb) = w) (ldV : R (uc, wc) = w)
    {U : Set d6} (hd : 0 < delta) :
    let S := P.aIh L hX hf
    let T := Q.aIh R hY hg
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) delta,
      (t, z) ∈ S.source ∧ S (t, z) ∈ closure U ∧ (0 < z → S (t, z) ∈ U)) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) delta,
      (t, z) ∈ T.source ∧ T (t, z) ∈ closure U ∧ (0 < z → T (t, z) ∈ U)) →
    (∀ h k : ℝ → ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t < delta) →
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ k t ∧ k t < delta) →
      ∀ r : ℝ, 0 ≤ r → r ∈ P.right.parameter.source → r ∈ Q.left.parameter.source →
        h 1 = P.right.parameter r → k 0 = Q.left.parameter r →
        S '' {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ h q.1} ∩
          T '' {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ k q.1} =
            segment ℝ p (p + r • w)) →
    ∃ epsilon > 0, ∀ ra ∈ Ioo (0 : ℝ) epsilon, ∀ r ∈ Ioo (0 : ℝ) epsilon,
      ∀ rb ∈ Ioo (0 : ℝ) epsilon,
        ∃ (B : ajc
          (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
          f a b ua wa ub wb ra r)
          (C : ajc
          (m8.trans R).toHomeomorph.toOpenPartialHomeomorph
          g c d uc wc ud wd r rb),
          B.akz = (fun t => S (t, 0)) '' Icc (0 : ℝ) 1 ∧
          C.akz = (fun t => T (t, 0)) '' Icc (0 : ℝ) 1 ∧
          B.carrier ⊆ S '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta) ∧
          C.carrier ⊆ T '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta) ∧
          B.carrier ⊆ closure U ∧ C.carrier ⊆ closure U ∧
          B.carrier \ B.akz ⊆ U ∧ C.carrier \ C.akz ⊆ U ∧
          B.akV = segment ℝ (L (a, f a)) (L (a, f a) + ra • L (ua, wa)) ∧
          B.ajW = segment ℝ p (p + r • w) ∧
          C.akV = segment ℝ p (p + r • w) ∧
          C.ajW = segment ℝ (R (d, g d)) (R (d, g d) + rb • R (ud, wd)) ∧
          B.carrier ∩ C.carrier = segment ℝ p (p + r • w) := by
  intro S T gvH uG3 hinter
  obtain ⟨bSK, heP, uG4⟩ := h9c L hX hf hab hI P hd
  obtain ⟨fLu, heQ, ldW⟩ := h9c R hY hg hcd hJ Q hd
  refine ⟨min bSK fLu, lt_min heP heQ, ?_⟩
  intro ra hra r hr rb hrb
  obtain ⟨B, hBl, hBr, jxn, eNQ, dmW, ldX, h9E⟩ :=
    uG4 ra ⟨hra.1, hra.2.trans_le (min_le_left _ _)⟩
      r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  obtain ⟨C, hCl, hCr, uG5, b0Q, oFi, c0k, gvI⟩ :=
    ldW r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
      rb ⟨hrb.1, hrb.2.trans_le (min_le_right _ _)⟩
  obtain ⟨daA, uG6, hBsub, hBopen⟩ :=
    oFh B S hd jxn eNQ dmW gvH
  obtain ⟨d5H, h9O, aBf, hCopen⟩ :=
    oFh C T hd uG5 b0Q oFi uG3
  refine ⟨B, C, daA, d5H, uG6, h9O, hBsub, aBf, hBopen, hCopen,
    ldX, ?_, ?_, gvI, ?_⟩
  · simpa only [ldS, ldU] using h9E
  · simpa only [ldT, ldV] using c0k
  · rw [dmW, oFi]
    apply hinter B.height C.height
      (fun t ht => ⟨(B.height_pos ht).le, eNQ t ht⟩)
      (fun t ht => ⟨(C.height_pos ht).le, b0Q t ht⟩) r hr.1.le
    · rw [← hBr]
      exact B.interface.ce2
    · rw [← hCl]
      exact C.interface.ce3
    · rw [B.crF, hBr]
    · rw [C.c8p, hCl]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uKu
    {R V : Set d6} (hR : IsClosed R)
    (hreg : closure (interior R) = R) (hV : V.Finite) :
    frontier R ⊆ closure (frontier R \ V) := by
  have hdense : Dense Vᶜ := by
    simpa only [compl_eq_univ_sdiff] using (dense_univ.sdiff_finite hV)
  intro p hp
  apply _root_.mem_closure_iff.mpr
  intro N hN hpN
  by_contra hnone
  have aXc : N ∩ frontier R ⊆ V := by
    intro x hx
    by_contra hxV
    exact hnone ⟨x, hx.1, hx.2, hxV⟩
  let c := chartAt d6 p
  have hpc : p ∈ c.source := mem_chart_source _ p
  have biR : c.target ∩ c.symm ⁻¹' N ∈ 𝓝 (c p) := by
    refine inter_mem (c.open_target.mem_nhds (c.map_source hpc)) ?_
    apply (c.continuousAt_symm (c.map_source hpc)).preimage_mem_nhds
    simpa only [c.left_inv hpc] using hN.mem_nhds hpN
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp biR
  let D := c.symm '' ball (c p) r
  have htarget : ball (c p) r ⊆ c.target := fun _ hz => (hball hz).1
  have bLP : IsOpen D := c.isOpen_image_symm_of_subset_target isOpen_ball htarget
  have hpD : p ∈ D := ⟨c p, mem_ball_self hr, c.left_inv hpc⟩
  have hDN : D ⊆ N := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hball hz).2
  have cfZ : IsPreconnected (D \ V) :=
    lfk p hr htarget hV
  have hdisjoint : Disjoint (D \ V) (frontier R) := by
    apply disjoint_left.mpr
    intro z hz avH
    exact hz.2 (aXc ⟨hDN hz.1, avH⟩)
  have a4g : p ∈ closure (interior R) := hreg.symm ▸ hR.frontier_subset hp
  obtain ⟨z, hzD, hzR⟩ := _root_.mem_closure_iff.mp a4g D bLP hpD
  obtain ⟨w, hwV, hwD, hwR⟩ := hdense.exists_mem_open
    (bLP.inter isOpen_interior) ⟨z, hzD, hzR⟩
  have lU : D \ V ⊆ interior R :=
    Poincare.Topology.beV cfZ hdisjoint
      ⟨w, ⟨hwD, hwV⟩, hwR⟩
  have aKQ : p ∈ closure Rᶜ := by
    rw [frontier_eq_closure_inter_closure] at hp
    exact hp.2
  obtain ⟨z, hzD, hzR⟩ := _root_.mem_closure_iff.mp aKQ D bLP hpD
  obtain ⟨w, hwV, hwD, hwR⟩ := hdense.exists_mem_open
    (bLP.inter hR.isOpen_compl) ⟨z, hzD, hzR⟩
  exact hwR (interior_subset (lU ⟨hwD, hwV⟩))
theorem uD3
    {I : Type*} [Finite I] (face : I → auq d6)
    (F : I → Qg d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ v : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i v)})
    (cW : ∀ i j, i ≠ j → (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier) :
    frontier (⋃ i, (face i).carrier) =
      ⋃ p : {p : I × Fin 3 // ∀ q : I × Fin 3,
          au9 face q.1 q.2 = au9 face p.1 p.2 → q = p},
        ((face p.1.1).boundary p.1.2).map '' Icc (0 : ℝ) 1 := by
  classical
  let R := ⋃ i, (face i).carrier
  let V := range (fun p : I × Fin 3 => F p.1 (b p.1 p.2))
  let A := {p : I × Fin 3 // ∀ q : I × Fin 3,
    au9 face q.1 q.2 = au9 face p.1 p.2 → q = p}
  let B := ⋃ p : A, ((face p.1.1).boundary p.1.2).map '' Icc (0 : ℝ) 1
  have hR : IsClosed R := isClosed_iUnion_of_finite (fun i => (face i).aoL)
  have hreg : closure (interior R) = R := by
    apply Poincare.Topology.fF7 _
      (fun i => (face i).aoL)
    intro i
    rw [o7]
    exact ckN (F i) (b i) (hsource i)
  have hB : IsClosed B := isClosed_iUnion_of_finite (fun p =>
    (isCompact_Icc.image_of_continuousOn
      ((face p.1.1).boundary p.1.2).smooth.continuousOn).isClosed)
  have hsub : frontier R \ V ⊆ B := by
    rintro x ⟨hx, hxV⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hR.frontier_subset hx)
    have ag8 : x ∈ frontier (face i).carrier := by
      refine ⟨subset_closure hxi, ?_⟩
      intro hint
      exact hx.2 (interior_mono (subset_iUnion (fun j => (face j).carrier) i) hint)
    rw [(face i).bLg] at ag8
    obtain ⟨k, t, ht, htx⟩ := mem_iUnion.mp ag8
    have ht0 : t ≠ 0 := by
      intro heq
      apply hxV
      refine ⟨(i, k.succAbove 0), ?_⟩
      simpa only [heq, fq, Function.comp_apply, adz,
        zero_smul, sub_zero, one_smul, add_zero] using htx
    have ht1 : t ≠ 1 := by
      intro heq
      apply hxV
      refine ⟨(i, k.succAbove 1), ?_⟩
      simpa only [heq, fq, Function.comp_apply, adz,
        one_smul, sub_self, zero_smul, zero_add, ← add_sub_assoc, add_sub_cancel_left] using htx
    have htopen : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    have dak : ∀ q : I × Fin 3,
        au9 face q.1 q.2 = au9 face i k → q = (i, k) := by
      intro q hq
      by_contra hne
      have aga := uJL face F b hsource
        o7 fq cW (i, k) q (Ne.symm hne) hq.symm ⟨t, htopen, htx⟩
      exact hx.2 aga
    exact mem_iUnion.mpr ⟨⟨(i, k), dak⟩, t, ht, htx⟩
  change frontier R = B
  apply Subset.antisymm
  · exact (uKu hR hreg
      (finite_range _)).trans (closure_minimal hsub hB)
  · rintro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp hx
    exact gvt face F b hsource fq
      hinter p.1 p.2 hp
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane
namespace PoincareMT
section b5I
variable (L : (ℝ × ℝ) ≃L[ℝ] d6)
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc
    (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
    lo a b ua wa ub wb ra rb)
theorem uQM :
    ∃ lines : List (d6 →ᵃ[ℝ] ℝ),
      (∀ l ∈ lines, Function.Surjective l) ∧
      B.bqG ⊆ ⋃ l ∈ lines, {z | l z = 0} := by
  let v (k : Fin (B.interface.count + 1)) :=
    L (B.interface.cut k, lo (B.interface.cut k) + B.interface.height k)
  apply jw8
    (fun i : Fin B.interface.count => v i.castSucc) (fun i => v i.succ)
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  refine mem_iUnion.mpr ⟨i, ?_⟩
  change z ∈ (fun q : ℝ × ℝ => L (m8
    (m8.symm q))) '' _ at hi
  simp only [m8.apply_symm_apply] at hi
  change z ∈ L.toLinearMap.toAffineMap '' _ at hi
  rw [image_segment] at hi
  exact hi
theorem iaw :
    ∃ lines : List (d6 →ᵃ[ℝ] ℝ),
      (∀ l ∈ lines, Function.Surjective l) ∧
      frontier B.carrier ⊆ B.akz ∪ ⋃ l ∈ lines, {z | l z = 0} := by
  obtain ⟨top, htop, ibg⟩ := uQM L B
  obtain ⟨left, hleft, lhc⟩ := dQE
    (L (a, lo a)) (L (a, lo a) + ra • L (ua, wa))
  obtain ⟨right, hright, lhd⟩ := dQE
    (L (b, lo b)) (L (b, lo b) + rb • L (ub, wb))
  refine ⟨left :: right :: top, ?_, ?_⟩
  · intro l hl
    simp only [List.mem_cons] at hl
    rcases hl with rfl | rfl | hl
    · exact hleft
    · exact hright
    · exact htop l hl
  · intro z hz
    rw [B.fF2] at hz
    rcases hz with ((jG | j4) | hl) | hr
    · exact Or.inl jG
    · right
      obtain ⟨l, hl⟩ := mem_iUnion.mp (ibg j4)
      obtain ⟨hl, hz⟩ := mem_iUnion.mp hl
      exact mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨by simp [hl], hz⟩⟩
    · right
      rw [dmT L B] at hl
      exact mem_iUnion.mpr ⟨left, mem_iUnion.mpr ⟨by simp, lhc hl⟩⟩
    · right
      rw [dau L B] at hr
      exact mem_iUnion.mpr ⟨right, mem_iUnion.mpr ⟨by simp, lhd hr⟩⟩
end b5I
open aeO in
theorem uQK
    {gamma : ℝ → d6} {T r : ℝ} (hr : 0 < r) (hrT : r ≤ T)
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6)
    (F : Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (positive : Bool)
    (mJ : ∀ s : ℝ, H (s, 0) = gamma s)
    (aEv : ∀ s : ℝ, H (0, s) = gamma (T - s))
    (hsource : ∀ i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (F i).source)
    (hFi : ∀ i, ContDiffOn ℝ ∞ (F i).symm (F i).target)
    (fO : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (s, 0) = H (aey 0 i (s, 0)))
    (kJ : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (0, s) = H (aey 0 i (0, s)))
    (ahd : ∀ i t, F i ((1 - t) * r, t * r) =
      (1 - t) • F i (r, 0) + t • F i (0, r))
    (aus : ∀ i,
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
        H '' (H.source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2})) :
    let C := ⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)),
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
    IsCompact C ∧ closure (interior C) = C ∧
      ∃ lines : List (d6 →ᵃ[ℝ] ℝ),
        (∀ l ∈ lines, Function.Surjective l) ∧
        frontier C ⊆ gamma '' Icc 0 T ∪ ⋃ l ∈ lines, {z | l z = 0} := by
  classical
  obtain ⟨hcompact, l7, cW⟩ := oD9
    H F hr positive hsource hF hFi fO kJ ahd aus
  refine ⟨hcompact, l7, ?_⟩
  let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
  let chord (i : {i : Bool × Bool // occupied i}) :=
    (fun t : ℝ => F i ((1 - t) * r, t * r)) '' Icc (0 : ℝ) 1
  obtain ⟨lines, aRR, hcover⟩ := jw8
    (fun i : {i : Bool × Bool // occupied i} => F i (r, 0))
    (fun i => F i (0, r)) (s := ⋃ i, chord i) (by
      intro z hz
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hz
      refine mem_iUnion.mpr ⟨i, ?_⟩
      dsimp only
      rw [ahd, segment_eq_image]
      exact ⟨t, ht, rfl⟩)
  refine ⟨lines, aRR, ?_⟩
  intro z hz
  rcases cW hz with (aJ1 | aPC) | htop
  · obtain ⟨t, ht, rfl⟩ := aJ1
    left
    dsimp only
    rw [aEv]
    refine ⟨T - t * r, ?_, rfl⟩
    constructor <;> nlinarith [ht.1, ht.2]
  · obtain ⟨t, ht, rfl⟩ := aPC
    left
    dsimp only
    rw [mJ]
    refine ⟨t * r, ?_, rfl⟩
    constructor <;> nlinarith [ht.1, ht.2]
  · right
    obtain ⟨i, hi⟩ := mem_iUnion.mp htop
    obtain ⟨hi, hz⟩ := mem_iUnion.mp hi
    exact hcover (mem_iUnion.mpr ⟨⟨i, hi⟩, hz⟩)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open aeO
namespace PoincareMT
theorem uLS
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T : ℝ}
    (hinj : InjOn gamma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {K U V : Set d6} (hK : IsCompact K)
    (kO : ∀ t ∈ Ioo (0 : ℝ) T, gamma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc 0 T ∪ K) (hfV : frontier V = frontier U)
    (acX : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma t + z • ajJ (deriv gamma t) ∈ U)
    (r : Bool → ℝ) (hr : ∀ e, 0 < r e) (aSD : ∀ e, r e ≤ T / 3)
    (H : Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (F : Bool → Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (positive vertical : Bool → Bool)
    (hsource : ∀ e i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆ (F e i).source)
    (hF : ∀ e i, ContDiffOn ℝ ∞ (F e i) (F e i).source)
    (hFi : ∀ e i, ContDiffOn ℝ ∞ (F e i).symm (F e i).target)
    (fO : ∀ e i, ∀ s ∈ Icc (0 : ℝ) (r e),
      F e i (s, 0) = H e (aey 0 i (s, 0)))
    (kJ : ∀ e i, ∀ s ∈ Icc (0 : ℝ) (r e),
      F e i (0, s) = H e (aey 0 i (0, s)))
    (ahd : ∀ e i, ∀ t : ℝ, F e i ((1 - t) * r e, t * r e) =
      (1 - t) • F e i (r e, 0) + t • F e i (0, r e))
    (aus : ∀ e i,
      F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆
        H e '' ((H e).source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (mJ : ∀ e : Bool, ∀ s : ℝ,
      H e (if vertical e then (0, s) else (s, 0)) = gamma (if e then T - s else s))
    (htip : ∀ e : Bool,
      (if vertical e then ((0 : ℝ), r e) else (r e, 0)) ∈ (H e).source)
    {O : Set d6} (hO : IsOpen O)
    (erM : gamma '' Icc 0 T ⊆ O) :
    let C (e : Bool) := ⋃ i,
      ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)),
        F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e}
    (∀ e, C e ⊆ closure U) → Disjoint (C false) (C true) →
    (∀ e : Bool, C e ∩ frontier U ⊆
      (fun s => gamma (if e then T - s else s)) '' Icc 0 (r e) ∪ K) →
    ∃ d : ℝ → d6,
      (∀ e : Bool, ∀ z ∈ Icc (0 : ℝ) 1,
        gamma (if e then T - r e else r e) +
          z • d (if e then T - r e else r e) ∈ C e) ∧
      ∃ (n : ℕ) (c : Fin (n + 1) → ℝ)
        (L : Fin n → d6 ≃L[ℝ] (ℝ × ℝ))
        (G : Fin n → OpenPartialHomeomorph ℝ ℝ) (f : Fin n → ℝ → ℝ),
        0 < n ∧ StrictMono c ∧ c 0 = r false ∧ c (Fin.last n) = T - r true ∧
        ∃ epsilon > 0, epsilon ≤ 1 ∧
          ∀ lengths : Fin (n + 1) → ℝ,
            (∀ k, lengths k ∈ Ioo (0 : ℝ) epsilon) →
            ∃ B : ∀ i : Fin n,
              ajc
                (m8.trans (L i).symm).toHomeomorph.toOpenPartialHomeomorph
                (f i) (G i (c i.castSucc)) (G i (c i.succ))
                (L i (d (c i.castSucc))).1 (L i (d (c i.castSucc))).2
                (L i (d (c i.succ))).1 (L i (d (c i.succ))).2
                (lengths i.castSucc) (lengths i.succ),
              (∀ i, (B i).carrier ⊆ O) ∧
              (∀ i, (B i).akz = gamma '' Icc (c i.castSucc) (c i.succ) ∧
                (B i).akV = segment ℝ (gamma (c i.castSucc))
                  (gamma (c i.castSucc) + lengths i.castSucc • d (c i.castSucc)) ∧
                (B i).ajW = segment ℝ (gamma (c i.succ))
                  (gamma (c i.succ) + lengths i.succ • d (c i.succ)) ∧
                (B i).carrier ⊆ closure U ∧ (B i).carrier \ (B i).akz ⊆ U) ∧
              (∀ i j : Fin n, i.succ < j.castSucc →
                Disjoint (B i).carrier (B j).carrier) ∧
              (∀ i j : Fin n, i.succ = j.castSucc →
                (B i).carrier ∩ (B j).carrier = segment ℝ (gamma (c i.succ))
                  (gamma (c i.succ) + lengths i.succ • d (c i.succ))) ∧
              ∀ i, (C false ∪ C true) ∩ (B i).carrier =
                (if c i.castSucc = r false then (B i).akV else ∅) ∪
                  (if c i.succ = T - r true then (B i).ajW else ∅) := by
  classical
  intro C hsub hCC kS
  obtain ⟨d, hd, arf, n, c, L, G, f, hf, P, rho, jD, hn, hc, dAV, cyj,
    r7, aa9, hsep, hadj, eNw⟩ :=
    uLQ hg hinj l7 hK kO hU hV hdisj
      hfU hfV acX r hr aSD H F positive vertical hsource hF hFi fO kJ
      ahd aus mJ htip hsub hCC kS
  let S (i : Fin n) := (P i).aIh (L i).symm (G i).open_target (hf i)
  have j8 (k : Fin (n + 1)) : c k ∈ Icc (r false) (T - r true) := by
    constructor
    · simpa only [dAV] using hc.monotone (Fin.zero_le k)
    · simpa only [cyj] using hc.monotone (Fin.le_last k)
  have d6Z (i : Fin n) : ∀ t ∈ Icc (0 : ℝ) 1, S i (t, 0) ∈ O := by
    intro t ht
    apply erM
    apply image_mono (Icc_subset_Icc ((hr false).le.trans (j8 i.castSucc).1)
      ((j8 i.succ).2.trans (sub_le_self T (hr true).le)))
    rw [← (aa9 i).2.2]
    exact ⟨t, ht, rfl⟩
  have oT (i : Fin n) := jw0 (S i)
    (fun t ht => (aa9 i).2.1 ⟨ht, neg_lt_zero.mpr jD, jD⟩) hO (d6Z i)
  choose width oT bV1 using oT
  obtain ⟨eta, jh, fK7⟩ := d6M width oT
  let delta := min rho eta
  have hdelta : 0 < delta := lt_min jD jh
  have hdr : delta ≤ rho := min_le_left _ _
  have hdw (i : Fin n) : delta ≤ width i := (min_le_right _ _).trans (fK7 i)
  have aG1 (i : Fin n) :
      S i '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta) ⊆
        S i '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-rho) rho) :=
    image_mono (prod_subset_prod_right (Ioo_subset_Ioo (neg_le_neg hdr) hdr))
  have lcz (i : Fin n) :
      S i '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta) ⊆ O :=
    (image_mono (prod_subset_prod_right
      (Ioo_subset_Ioo (neg_le_neg (hdw i)) (hdw i)))).trans (bV1 i).2
  have erW (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      gamma (r false) + z • d (r false) ∈ C false ∪ C true ∧
        gamma (T - r true) + z • d (T - r true) ∈ C false ∪ C true :=
    ⟨Or.inl (arf false z hz), Or.inr (arf true z hz)⟩
  obtain ⟨epsilon, hepsilon, dmH, aQl⟩ :=
    oDY hg hinj (hr false)
      (sub_lt_self T (hr true)) l7 hK kO hU hV hdisj hfU hfV acX d hd
      erW c L G f hf P hc dAV cyj r7 hdelta
      (fun i => (aa9 i).2.2)
      (fun i j hij => (hsep i j hij).mono (aG1 i) (aG1 j))
      (fun i j hij t ht s hs z w hz hw heq =>
        hadj i j hij t ht s hs z w (hz.trans_le hdr) (hw.trans_le hdr) heq)
      (fun i t ht z hz hp => eNw i t ht z (hz.trans_le hdr) hp)
  refine ⟨d, arf, n, c, L, G, f, hn, hc, dAV, cyj,
    epsilon, hepsilon, dmH, ?_⟩
  intro lengths dOv
  obtain ⟨B, hBO, hB, cQJ, lcA, b5G⟩ := aQl lengths dOv
  exact ⟨B, fun i => (hBO i).trans (lcz i), hB, cQJ, lcA, b5G⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric Complex
open scoped Topology ContDiff Manifold
namespace PoincareMT.avb
open atB
variable {M : Type*} [Qb M] [Qc lQ M]
  [Qe (𝓡 3) ∞ M]
private theorem t5z (g : RiemannianMetric 3 M)
    (f : aW → M) {x : aW} {a : ℝ}
    (acN : xZ g f x = a • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (v : aW) :
    g.inner (f x) (mfderiv (𝓡 2) (𝓡 3) f x v)
      (mfderiv (𝓡 2) (𝓡 3) f x v) = a * ‖v‖ ^ 2 := by
  have hcol (i j : Fin 2) :
      g.inner (f x) (mfderiv (𝓡 2) (𝓡 3) f x (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (mfderiv (𝓡 2) (𝓡 3) f x (EuclideanSpace.basisFun (Fin 2) ℝ j)) =
          if i = j then a else 0 := by
    simpa only [xZ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i j) acN
  have hv : v = v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hcol,
    Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false, mul_zero,
    add_zero, zero_add, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ring
theorem t5A
    (g : RiemannianMetric 3 M) (gE : RiemannianMetric 3 lQ) (p : M)
    {f : aW → M} {psi : ℂ → ℂ} {z d : ℂ} {a : ℝ}
    (hf : MDifferentiableAt (𝓡 2) (𝓡 3) f (orthonormalBasisOneI.repr (psi z)))
    (aad : HasDerivAt psi d z)
    (hsource : f (orthonormalBasisOneI.repr (psi z)) ∈ (chartAt lQ p).source)
    (acN : xZ g f (orthonormalBasisOneI.repr (psi z)) =
      a • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (d7 :
      let c := chartAt lQ p
      let x := orthonormalBasisOneI.repr (psi z)
      ∀ u v : lQ, gE.inner (c (f x)) u v = g.inner (c.symm (c (f x)))
        (mfderiv (𝓡 3) (𝓡 3) c.symm (c (f x)) u)
        (mfderiv (𝓡 3) (𝓡 3) c.symm (c (f x)) v)) (v : ℂ) :
    let H := (chartAt lQ p) ∘ f ∘ orthonormalBasisOneI.repr ∘ psi
    gE.inner (H z) (fderiv ℝ H z v) (fderiv ℝ H z v) = a * ‖d‖ ^ 2 * ‖v‖ ^ 2 := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let P := e ∘ psi
  let c := chartAt lQ p
  let x := e (psi z)
  let H := c ∘ f ∘ P
  have hP := e.hasFDerivAt.comp z (aad.hasFDerivAt.restrictScalars ℝ)
  have h4i : MDifferentiableAt (𝓘(ℝ, ℂ)) (𝓡 2) P z :=
    hP.differentiableAt.mdifferentiableAt
  have hcd : MDifferentiableAt (𝓡 3) (𝓡 3) c (f x) :=
    (mdifferentiable_chart (I := 𝓡 3) p).mdifferentiableAt hsource
  have k2d := mfderiv_comp z hf h4i
  have fIR := mfderiv_comp z hcd (hf.comp z h4i)
  rw [k2d] at fIR
  simp only [mfderiv_eq_fderiv] at fIR
  have hPv : fderiv ℝ P z v = e (v * d) := by
    rw [hP.fderiv]
    rfl
  have hchain : fderiv ℝ H z v =
      mfderiv (𝓡 3) (𝓡 3) c (f x) (mfderiv (𝓡 2) (𝓡 3) f x (e (v * d))) := by
    have hh := congrArg (fun T : ℂ →L[ℝ] lQ => T v) fIR
    change fderiv ℝ H z v =
      mfderiv (𝓡 3) (𝓡 3) c (f x) (mfderiv (𝓡 2) (𝓡 3) f x (fderiv ℝ P z v)) at hh
    rwa [hPv] at hh
  have yQ (w : TangentSpace (𝓡 3) (f x)) :
      mfderiv (𝓡 3) (𝓡 3) c.symm (c (f x))
        (mfderiv (𝓡 3) (𝓡 3) c (f x) w) = w :=
    congrArg (fun A : TangentSpace (𝓡 3) (f x) →L[ℝ] TangentSpace (𝓡 3) (f x) => A w)
      ((mdifferentiable_chart (I := 𝓡 3) p).symm_comp_deriv hsource)
  have hm := d7 (fderiv ℝ H z v) (fderiv ℝ H z v)
  change gE.inner (H z) (fderiv ℝ H z v) (fderiv ℝ H z v) =
    g.inner (c.symm (c (f x)))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c (f x)) (fderiv ℝ H z v))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c (f x)) (fderiv ℝ H z v)) at hm
  have hleft : c.symm (c (f x)) = f x := c.left_inv (show f x ∈ c.source from hsource)
  rw [hchain, yQ, hleft] at hm
  change gE.inner (H z) (fderiv ℝ H z v) (fderiv ℝ H z v) = _
  calc
    _ = g.inner (f x) (mfderiv (𝓡 2) (𝓡 3) f x (e (v * d)))
        (mfderiv (𝓡 2) (𝓡 3) f x (e (v * d))) := by rw [hchain]; exact hm
    _ = a * ‖e (v * d)‖ ^ 2 := t5z g f acN _
    _ = _ := by
      rw [show ‖e (v * d)‖ = ‖v * d‖ from orthonormalBasisOneI.repr.norm_map _, norm_mul, mul_pow]
      ring
theorem t2B
    (g : RiemannianMetric 3 M) (gE : RiemannianMetric 3 lQ)
    {f q : aW → M} {R : ℝ} {p : ℂ} (hp : ‖p‖ = 1)
    (hf : ContMDiffOn (𝓡 2) (𝓡 3) ∞ f (ball (0 : aW) 1))
    (abP : ∀ w ∈ ball (0 : aW) 1,
      ∃ a : ℝ, xZ g f w = a • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (heq : EqOn q (f ∘ aoX p)
      (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (hsource : MapsTo q (closedBall (0 : aW) R) (chartAt lQ (q 0)).source)
    (d7 :
      let c := chartAt lQ (q 0)
      ∀ w ∈ closedBall (0 : aW) R, ∀ u v : lQ,
        gE.inner (c (q w)) u v = g.inner (c.symm (c (q w)))
          (mfderiv (𝓡 3) (𝓡 3) c.symm (c (q w)) u)
          (mfderiv (𝓡 3) (𝓡 3) c.symm (c (q w)) v)) :
    let K := (chartAt lQ (q 0)) ∘ q ∘ orthonormalBasisOneI.repr
    ∀ z ∈ ball (0 : ℂ) R ∩ {z | 0 < z.im}, ∃ a : ℝ,
      ∀ v : ℂ, gE.inner (K z) (fderiv ℝ K z v) (fderiv ℝ K z v) = a * ‖v‖ ^ 2 := by
  dsimp only
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let c := chartAt lQ (q 0)
  let K := c ∘ q ∘ e
  let J := c ∘ f ∘ e ∘ awh p
  let U := ball (0 : ℂ) R ∩ {z | 0 < z.im}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have heU (z : ℂ) (hz : z ∈ U) :
      e z ∈ ball (0 : aW) R ∩ {w | 0 < w 1} := by
    constructor
    · simpa only [mem_ball_zero_iff, e, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        orthonormalBasisOneI.repr.norm_map] using hz.1
    · change 0 < (orthonormalBasisOneI.repr z) 1
      simpa only [orthonormalBasisOneI_repr_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, mem_ofPred_eq] using hz.2
  have hpoint (z : ℂ) (hz : z ∈ U) : q (e z) = f (e (awh p z)) := by
    simpa only [Function.comp_apply, aoX, e,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply]
      using heq (heU z hz)
  intro z hz
  let x := e (awh p z)
  have hx : x ∈ ball (0 : aW) 1 := by
    rw [mem_ball_zero_iff]
    change ‖orthonormalBasisOneI.repr (awh p z)‖ < 1
    rw [orthonormalBasisOneI.repr.norm_map]
    exact (h4x hp z).mpr hz.2
  obtain ⟨a, ha⟩ := abP x hx
  have iJ : K =ᶠ[𝓝 z] J := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact congrArg c (hpoint w hw)
  have hs : f x ∈ c.source := by
    rw [← hpoint z hz]
    exact hsource (ball_subset_closedBall (heU z hz).1)
  have hm (v w : lQ) :
      gE.inner (c (f x)) v w = g.inner (c.symm (c (f x)))
        (mfderiv (𝓡 3) (𝓡 3) c.symm (c (f x)) v)
        (mfderiv (𝓡 3) (𝓡 3) c.symm (c (f x)) w) := by
    rw [← hpoint z hz]
    exact d7 (e z) (ball_subset_closedBall (heU z hz).1) v w
  refine ⟨a * ‖I * awh p z‖ ^ 2, ?_⟩
  intro v
  change gE.inner (K z) (fderiv ℝ K z v) (fderiv ℝ K z v) = _
  rw [iJ.self_of_nhds, iJ.fderiv_eq]
  exact t5A g gE (q 0)
    ((hf.contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp))
    (d5X p z) hs ha hm v
end PoincareMT.avb
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology SchwartzMap LineDeriv
namespace PoincareMT.avb
private theorem k4J (R : ℝ) :
    akb ⁻¹' (ball (0 : aW) R ∩ {z | 0 < z 1}) =
      ball (0 : aW) R ∩ {z | z 1 < 0} := by
  ext z
  simp only [mem_preimage, mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq,
    LinearIsometryEquiv.norm_map, (b5t _).2, neg_pos]
private theorem jtm (R : ℝ) :
    let U := ball (0 : aW) R ∩ {z | 0 < z 1}
    Disjoint U (akb ⁻¹' U) ∧
      (U ∪ akb ⁻¹' U : Set aW) =ᵐ[volume] ball (0 : aW) R := by
  dsimp only []
  rw [k4J]
  refine ⟨Set.disjoint_left.mpr (fun z hu hl =>
    (not_lt_of_ge (show 0 < z 1 from hu.2).le) (show z 1 < 0 from hl.2)), ?_⟩
  have aag : volume {z : aW | z 1 = 0} = 0 := by
    let L : aW →L[ℝ] ℝ := EuclideanSpace.proj 1
    change volume (LinearMap.ker L.toLinearMap : Set aW) = 0
    apply Measure.addHaar_submodule
    intro htop
    have hm : EuclideanSpace.basisFun (Fin 2) ℝ 1 ∈ LinearMap.ker L.toLinearMap := by
      rw [htop]; trivial
    norm_num [L, LinearMap.mem_ker, EuclideanSpace.basisFun_apply] at hm
  have hne : ∀ᵐ z : aW ∂volume, z 1 ≠ 0 := by
    simpa only [ae_iff, not_not] using aag
  filter_upwards [hne] with z hz
  apply propext
  change ((z ∈ ball (0 : aW) R ∧ 0 < z 1) ∨
    (z ∈ ball (0 : aW) R ∧ z 1 < 0)) ↔ z ∈ ball (0 : aW) R
  constructor
  · exact fun h => h.elim And.left And.left
  · intro h
    rcases lt_or_gt_of_ne hz with hz | hz
    · exact Or.inr ⟨h, hz⟩
    · exact Or.inl ⟨h, hz⟩
private theorem opQ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ} (f : aW → E) (c : ℝ)
    (hf : IntegrableOn f (ball (0 : aW) R ∩ {z | 0 < z 1})) :
    IntegrableOn (fun z => if 0 ≤ z 1 then f z else c • f (akb z))
      (ball (0 : aW) R) := by
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  let T := akb ⁻¹' U
  have hU : MeasurableSet U := measurableSet_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have hT : MeasurableSet T := hU.preimage akb.continuous.measurable
  have j4 : IntegrableOn
      (fun z => if 0 ≤ z 1 then f z else c • f (akb z)) U := by
    apply hf.congr_fun _ hU
    exact fun z hz => (if_pos (show 0 < z 1 from hz.2).le).symm
  have jG : IntegrableOn
      (fun z => if 0 ≤ z 1 then f z else c • f (akb z)) T := by
    have hc := (akb.measurePreserving.restrict_preimage_emb
      akb.toHomeomorph.measurableEmbedding U).integrable_comp_of_integrable hf
    have hcs : IntegrableOn (fun z => c • f (akb z)) T := hc.smul c
    apply hcs.congr_fun _ hT
    intro z hz
    have ht : z ∈ ball (0 : aW) R ∩ {z | z 1 < 0} := by
      simpa only [T, U, k4J] using hz
    exact (if_neg (not_le.mpr ht.2)).symm
  exact (j4.union jG).congr_set_ae (jtm R).2.symm
private theorem opR {R : ℝ} {f : aW → ℝ}
    (hf : IntegrableOn f (ball (0 : aW) R)) :
    (∫ z in ball (0 : aW) R, f z) =
      ∫ z in ball (0 : aW) R ∩ {z | 0 < z 1}, f z + f (akb z) := by
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  let T := akb ⁻¹' U
  have hU : MeasurableSet U := measurableSet_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have hT : MeasurableSet T := hU.preimage akb.continuous.measurable
  have hsub : T ⊆ ball (0 : aW) R := by
    rw [show T = ball (0 : aW) R ∩ {z | z 1 < 0} from k4J R]
    exact inter_subset_left
  have fO := hf.mono_set (show U ⊆ ball (0 : aW) R from inter_subset_left)
  have kJ : IntegrableOn (fun z => f (akb z)) U := by
    have hc := (akb.measurePreserving.restrict_preimage_emb
      akb.toHomeomorph.measurableEmbedding T).integrable_comp_of_integrable
        (hf.mono_set hsub)
    have he : akb ⁻¹' T = U := by
      ext z
      simp only [T, mem_preimage, d6e]
    change Integrable (fun z => f (akb z)) (volume.restrict U)
    simpa only [he, Function.comp_def] using hc
  rw [← setIntegral_congr_set (jtm R).2,
    setIntegral_union (jtm R).1 hT fO (hf.mono_set hsub),
    integral_add fO kJ]
  congr 1
  have hc := akb.measurePreserving.setIntegral_preimage_emb
    akb.toHomeomorph.measurableEmbedding
    (fun z => f (akb z)) U
  simpa only [Function.comp_def, d6e] using hc
set_option maxHeartbeats 1200000 in
theorem opS {N : ℕ} {R : ℝ}
    (D : Fin 2 → aW → EuclideanSpace ℝ (Fin N))
    (Y : atO (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (ball (0 : aW) R))
    (hY : ∀ i z, Y.derivative i z = if 0 ≤ z 1 then D i z else
      (if i = 0 then (-1 : ℝ) else 1) • D i (akb z))
    (hD : ∀ i, IntegrableOn (D i) (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (f : Fin N → aW → ℝ)
    (hf : ∀ j, IntegrableOn (f j) (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (heq : ∀ j (test : 𝓢(aW, ℝ)), HasCompactSupport test →
      tsupport test ⊆ ball (0 : aW) R ∩ {z | 0 < z 1} →
      (∫ z in ball (0 : aW) R ∩ {z | 0 < z 1},
        ∑ i : Fin 2, D i z j * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
          -(∫ z in ball (0 : aW) R ∩ {z | 0 < z 1}, f j z * test z)) :
    let g := fun j z => if 0 ≤ z 1 then f j z else -f j (akb z)
    (∀ j, IntegrableOn (g j) (ball (0 : aW) R)) ∧
      ∀ j (test : 𝓢(aW, ℝ)), HasCompactSupport test →
        tsupport test ⊆ ball (0 : aW) R →
        (∫ z in ball (0 : aW) R,
          ∑ i : Fin 2, Y.derivative i z j *
            fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
          -(∫ z in ball (0 : aW) R, g j z * test z) := by
  classical
  dsimp only []
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  let B := ball (0 : aW) R
  let g := fun j z => if 0 ≤ z 1 then f j z else -f j (akb z)
  let basis := EuclideanSpace.basisFun (Fin 2) ℝ
  have hU : MeasurableSet U := measurableSet_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have hg (j : Fin N) : IntegrableOn (g j) B := by
    simpa only [smul_eq_mul, neg_one_mul] using opQ (f j) (-1) (hf j)
  have hDY (i : Fin 2) : IntegrableOn (Y.derivative i) B := by
    exact (opQ (D i) (if i = 0 then (-1 : ℝ) else 1)
      (hD i)).congr (ae_of_all _ fun z => (hY i z).symm)
  refine ⟨hg, ?_⟩
  intro j test hc hs
  let tr : 𝓢(aW, ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    akb.toContinuousLinearEquiv test
  let psi := test - tr
  have htr (z : aW) : tr z = test (akb z) := rfl
  have t26 : HasCompactSupport tr := hc.comp_homeomorph akb.toHomeomorph
  have t27 : tsupport tr ⊆ B := by
    change tsupport ((test : aW → ℝ) ∘ akb.toHomeomorph) ⊆ B
    rw [tsupport_comp_eq_preimage]
    intro z hz
    have hm : akb z ∈ B := hs hz
    simpa only [B, mem_ball_zero_iff, LinearIsometryEquiv.norm_map] using hm
  have cOZ : HasCompactSupport psi := hc.sub t26
  have fEK : tsupport psi ⊆ B := (tsupport_sub _ _).trans (union_subset hs t27)
  have hzero (z : aW) (hz : z 1 = 0) : psi z = 0 := by
    have he : akb z = z := by
      ext i
      fin_cases i
      · exact (b5t z).1
      · change (akb z) 1 = z 1
        rw [(b5t z).2, hz, neg_zero]
    change test z - test (akb z) = 0
    rw [he, sub_self]
  have t28 (z : aW) (i : Fin 2) :
      fderiv ℝ tr z (basis i) =
        (if i = 0 then (1 : ℝ) else -1) *
          fderiv ℝ test (akb z) (basis i) := by
    have he := congrArg (fun L : aW →L[ℝ] ℝ => L (basis i))
      ((test.differentiableAt.hasFDerivAt.comp z
        akb.toContinuousLinearEquiv.hasFDerivAt).fderiv)
    change fderiv ℝ tr z (basis i) =
      fderiv ℝ test (akb z) (akb (basis i)) at he
    rw [show akb (basis i) =
        (if i = 0 then (1 : ℝ) else -1) • basis i by
      ext k; fin_cases i <;> fin_cases k <;>
        simp [basis, akb, Complex.orthonormalBasisOneI_repr_apply,
          EuclideanSpace.basisFun_apply], map_smul, smul_eq_mul] at he
    exact he
  have t29 (z : aW) (i : Fin 2) : fderiv ℝ psi z (basis i) =
      fderiv ℝ test z (basis i) - (if i = 0 then (1 : ℝ) else -1) *
        fderiv ℝ test (akb z) (basis i) := by
    rw [show fderiv ℝ psi z = fderiv ℝ test z - fderiv ℝ tr z from
      (test.differentiableAt.hasFDerivAt.sub tr.differentiableAt.hasFDerivAt).fderiv,
      sub_apply, t28]
  have hw := t2x (fun i z => D i z j) (f j)
    (fun i => (hD i).eval_piLp j) (hf j) (heq j) psi cOZ fEK hzero
  have hL : IntegrableOn (fun z => ∑ i : Fin 2,
      Y.derivative i z j * fderiv ℝ test z (basis i)) B := by
    apply integrable_finsetSum
    intro i _
    exact ((hDY i).eval_piLp j).mul_bdd (∂_{basis i} test).continuous.aestronglyMeasurable
      (ae_of_all _ fun z => (∂_{basis i} test).norm_le_seminorm ℝ z)
  have hF : IntegrableOn (fun z => g j z * test z) B :=
    (hg j).mul_bdd test.continuous.aestronglyMeasurable
      (ae_of_all _ fun z => test.norm_le_seminorm ℝ z)
  rw [opR hL, opR hF]
  have hleft : (∫ z in U,
      (∑ i : Fin 2, Y.derivative i z j * fderiv ℝ test z (basis i)) +
        ∑ i : Fin 2, Y.derivative i (akb z) j *
          fderiv ℝ test (akb z) (basis i)) =
      ∫ z in U, ∑ i : Fin 2, D i z j * fderiv ℝ psi z (basis i) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU] with z hz
    have hp : 0 ≤ z 1 := (show 0 < z 1 from hz.2).le
    have hn : ¬0 ≤ (akb z) 1 := by
      rw [(b5t _).2]; linarith [show 0 < z 1 from hz.2]
    simp only [hY, if_pos hp, if_neg hn, d6e,
      PiLp.smul_apply, smul_eq_mul, t29, Fin.sum_univ_two]
    norm_num
    ring
  have hright : (∫ z in U, g j z * test z +
      g j (akb z) * test (akb z)) =
        ∫ z in U, f j z * psi z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU] with z hz
    have hp : 0 ≤ z 1 := (show 0 < z 1 from hz.2).le
    have hn : ¬0 ≤ (akb z) 1 := by
      rw [(b5t _).2]; linarith [show 0 < z 1 from hz.2]
    simp only [g, if_pos hp, if_neg hn, d6e, psi, sub_apply, htr]
    ring
  rw [hleft, hright]
  exact hw
theorem opT {N : ℕ} {R C : ℝ}
    (D : Fin 2 → aW → Qa ℝ (Fin N))
    (Y : atO (id : Qa ℝ (Fin N) → Qa ℝ (Fin N))
      (ball (0 : aW) R))
    (hY : ∀ i z, Y.derivative i z = if 0 ≤ z 1 then D i z else
      (if i = 0 then (-1 : ℝ) else 1) • D i (akb z))
    (f : Fin N → aW → ℝ)
    (hgrowth : ∀ j, ∀ᵐ z ∂volume.restrict (ball (0 : aW) R ∩ {z | 0 < z 1}),
      |f j z| ≤ C * ∑ k : Fin N, ∑ i : Fin 2, (D i z k) ^ 2) :
    ∀ j, ∀ᵐ z ∂volume.restrict (ball (0 : aW) R),
      |if 0 ≤ z 1 then f j z else -f j (akb z)| ≤
        C * ∑ k : Fin N, ∑ i : Fin 2, (Y.derivative i z k) ^ 2 := by
  intro j
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  have hU : MeasurableSet U := measurableSet_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have hG := (ae_restrict_iff' hU).mp (hgrowth j)
  have hR := akb.measurePreserving.quasiMeasurePreserving.ae hG
  filter_upwards [ae_restrict_of_ae hG, ae_restrict_of_ae hR,
    ae_restrict_of_ae (jtm R).2, ae_restrict_mem measurableSet_ball]
      with z hz hr he hb
  have hmem : z ∈ U ∪ akb ⁻¹' U := by
    change (z ∈ U ∪ akb ⁻¹' U) = (z ∈ ball (0 : aW) R) at he
    rw [he]; exact hb
  rcases hmem with hp | hn
  · have hpos : 0 ≤ z 1 := (show 0 < z 1 from hp.2).le
    simpa only [hY, if_pos hpos] using hz hp
  · have hneg : ¬0 ≤ z 1 := by
      have hh : 0 < (akb z) 1 := hn.2
      rw [(b5t _).2] at hh
      linarith
    have hs : (∑ k : Fin N, ∑ i : Fin 2, (Y.derivative i z k) ^ 2) =
        ∑ k : Fin N, ∑ i : Fin 2, (D i (akb z) k) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      rw [hY, if_neg hneg]
      by_cases hi : i = 0 <;> simp [hi]
    rw [if_neg hneg, abs_neg, hs]
    exact hr hn
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
  d5.measurableSpace d5.borelSpace d5.abd
theorem yPb
    (P : b6R.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 400 ∧
      ∀ (S : aew.{u}) (epsilon C kappa r0 mu : ℝ),
        epsilon ≤ oB → ∀ T0 : ℝ≥0∞,
      ∀ _H : cS5 S epsilon C kappa r0 mu T0,
      ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T0 →
      ∀ G : ab9 S (Ioc (-T) 0),
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc (-T) 0, ∀ x,
          (G.limit.flow.connection t).aF x ≤ B := by
  obtain ⟨p87, yPc, yPd, hleft⟩ :=
    yPe P
  obtain ⟨p88, yPf, _hneckSmall, ach⟩ :=
    yPg.{u}
  obtain ⟨adu, aqQ, _hetaSmall, hbound⟩ :=
    yO2 P.m04
  let oB := min p87 (min p88 (adu / 4))
  refine ⟨oB, lt_min yPc (lt_min yPf (by positivity)),
    (min_le_left _ _).trans yPd, ?_⟩
  intro S epsilon C kappa r0 mu hepsilon T0 H T hT b9P G
  have yPh : epsilon ≤ p87 :=
    hepsilon.trans (min_le_left _ _)
  have yPi : epsilon ≤ p88 :=
    hepsilon.trans ((min_le_right _ _).trans (min_le_left _ _))
  have yPj : 4 * epsilon ≤ adu := by
    have h := hepsilon.trans ((min_le_right _ _).trans (min_le_right _ _))
    change epsilon ≤ adu / 4 at h
    linarith
  obtain ⟨aTM, d7, hcomplete, hsign, hlocal⟩ :=
    hleft S epsilon C kappa r0 mu yPh T0 H T hT b9P G
  have ao4 : -T ∈ Icc (-T) 0 := ⟨le_rfl, by linarith⟩
  have b1Y := ach hT G epsilon C H.epsilon_pos yPi
    (fun k => H.canonical (G.subsequence k)) aTM d7 (hcomplete (-T) ao4)
  obtain ⟨B, _hB, hscalar⟩ := hbound hT G aTM
    (hcomplete (-T) ao4) (hsign (-T) ao4)
    (by
      intro A hA U hU
      obtain ⟨delta, hdelta, F, hF, j04⟩ := hlocal A hA U hU
      exact ⟨delta, hdelta, F, hF (-T) ao4, j04⟩)
    (4 * epsilon) (16 * max 1 C) (mul_pos (by norm_num) H.epsilon_pos)
    yPj (by
      intro x hx
      rcases b1Y x hx with ⟨N, hN, _hD, hratio⟩ | hcompact
      · refine Or.inl ⟨N, hN, ?_⟩
        have abo : (1 : ℝ) ≤ 16 * max 1 C := by
          nlinarith only [le_max_left (1 : ℝ) C]
        simpa only [max_eq_right abo] using hratio
      · exact Or.inr hcompact)
  apply yPk P.m04 hT
    H.tobf6 G (fun t x => (aTM.connection t).aF x)
    (fun x => Poincare.Geometry.bY.ad8.evs
      P.m04 (Icc (-T) 0) aTM x) ?_ hscalar
  intro t ht x
  have a0E (g g' : RiemannianMetric 3 G.limit.carrier.carrier)
      (heq : g = g') (D : aO g) (D' : aO g') :
      D.aF x = D'.aF x := by
    subst g'
    exact D.aMm D' x
  exact a0E _ _ (d7 t ht) (aTM.connection t) (G.limit.flow.connection t)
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
theorem p7A (hC : kD.{u}) :
    mff.{u} := by
  classical
  obtain ⟨oB, mo, _hsmall, gHa⟩ :=
    yRX.{u}
  refine ⟨oB, mo, ?_⟩
  intro S epsilon C kappa r0 mu hepsilon H hbound
  obtain ⟨G, hcomplete, aR7⟩ :=
    yRY hC H hbound
  let D : aO G.adP := G.adP.abj
  obtain ⟨B, _hB, hscalar, _hcurvature⟩ :=
    gHa hC H hepsilon hbound G hcomplete D
  exact ⟨G.subsequence, G.ahP,
    yRZ hC H G D aR7 (B := B) hscalar⟩
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aqw
theorem wbM
    (P : aXn.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ kappa : ℝ, 0 < kappa → ∀ C₀ : ℝ, 0 < C₀ →
        ∃ C : ℝ, 0 < C ∧
          ∀ {S : ami kappa}
            {G : aFe S}
            {e : ∀ j, aGJ
              (source := S.term (G.subsequence j)) (target := G.limit)
              (Iic 0 ×ˢ G.exhaustion j)},
            aqw G e →
            (∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
              ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2) →
            ∀ A : nJ (G.limit.flow.flow.metric 0),
              A.epsilon ≤ l8 → A.aan ≤ C₀ →
              ∀ delta : ℝ, delta < A.epsilon →
                (∀ x ∈ closure A.carrier \ A.core,
                  ∃ N : amh G.limit.flow 0 delta, N.center = x) →
                ∀ᶠ k in atTop,
                  ∃ B : nJ ((S.term (G.subsequence k)).flow.flow.metric 0),
                    B.epsilon = A.epsilon ∧ B.aan = C ∧
                    B.carrier = (fun x => ((e k).toFun (0, x)).2) '' A.carrier ∧
                    B.core = (fun x => ((e k).toFun (0, x)).2) '' A.core ∧
                    B.vQ = (fun x => ((e k).toFun (0, x)).2) '' A.vQ ∧
                    B.aa4 = (fun x => ((e k).toFun (0, x)).2) '' A.aa4 ∧
                    B.aqJ = A.aqJ ∧
                    B.connection = (S.term (G.subsequence k)).flow.flow.connection 0 ∧
                    ∀ x ∈ B.carrier \ B.core,
                      ∃ N : amh (S.term (G.subsequence k)).flow 0 A.epsilon,
                        N.center = x := by
  obtain ⟨l8, aIk, cQ, aeF⟩ := wbY P
  refine ⟨l8, aIk, cQ, ?_⟩
  intro kappa aaS C₀ hC₀
  obtain ⟨C, hC, hcap⟩ := aeF kappa aaS C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro S G e hconv nT A hepsilon cSv delta hdelta ach
  have kL : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2 := by
    intro k s t x hs ht hx
    exact (nT k s hs x hx).trans (nT k t ht x hx).symm
  have hcompact : Ql (closure A.carrier \ A.core) :=
    (A.djY (G.limit.flow.complete 0 le_rfl)).diff A.d9s
  have oQ : A.epsilon < 1 / 200 :=
    (hepsilon.trans cQ).trans_lt (by norm_num)
  filter_upwards [hcap hconv nT A hepsilon cSv,
    hconv.pdm kL hcompact hdelta oQ ach]
    with k hk aR7
  obtain ⟨B, hBε, hBC, o7, lP, hclosed, fq, oq, aeS⟩ := hk
  refine ⟨B, hBε, hBC, o7, lP, hclosed, fq, oq, aeS, ?_⟩
  intro y hy
  obtain ⟨x, hxA, hxy⟩ := o7.subset hy.1
  have aj8 : x ∉ A.core := by
    intro hx
    exact hy.2 (lP.symm ▸ ⟨x, hx, hxy⟩)
  obtain ⟨N, hN⟩ := aR7 x ⟨subset_closure hxA, aj8⟩
  exact ⟨N, hN.trans hxy⟩
end aqw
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
theorem wf9
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ kappa : ℝ, 0 < kappa → ∀ C₀ : ℝ, 0 < C₀ →
        ∃ C : ℝ, 0 < C ∧
          ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
            ∀ S : ami kappa,
              (∀ k, aRm (S.term k).flow) →
              Tendsto (fun k => au4 ((S.term k).flow.flow.metric 0) univ)
                atTop atTop →
              (∀ k, ¬ ∃ N : amh (S.term k).flow 0 epsilon,
                N.center = (S.term k).base) →
              (∀ k, ¬ ∃ A : nJ ((S.term k).flow.flow.metric 0),
                A.epsilon = epsilon ∧ A.aan ≤ C ∧ (S.term k).base ∈ A.core) →
              ∃ G : aFe S,
                bdZ G ∧
                ¬ Ql (univ : Set G.limit.carrier.carrier) ∧
                aRm G.limit.flow ∧
                (¬ ∃ N : amh G.limit.flow 0 epsilon,
                  N.center = G.limit.base) ∧
                (¬ ∃ A : nJ (G.limit.flow.flow.metric 0),
                  A.epsilon = epsilon ∧ A.aan ≤ C₀ ∧ G.limit.base ∈ A.core) := by
  obtain ⟨l8, aIk, cQ, aeF⟩ :=
    aqw.peA P
  refine ⟨l8, aIk, cQ, ?_⟩
  intro kappa aaS C₀ hC₀
  obtain ⟨C, hC, inC⟩ := aeF kappa aaS C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro epsilon _ hepsilon S hsource hdiam dDs cSu
  obtain ⟨L⟩ := P.cSn ⟨kappa, aaS, S⟩
  refine ⟨L.convergence, L.cmU,
    L.inD hdiam,
    L.cmU.eSk hsource, ?_, ?_⟩
  · rintro ⟨N, hcenter⟩
    have bSG : epsilon < 1 / 200 :=
      (hepsilon.trans cQ).trans_lt (by norm_num)
    obtain ⟨k, Nk, hbase, _, _⟩ :=
      (L.cmU.lEb
        N hcenter bSG).exists
    exact dDs (L.convergence.subsequence k) ⟨Nk, hbase⟩
  · rintro ⟨A, clY, cSv, hbase⟩
    obtain ⟨e, he, nT, hconv⟩ := L.cmU.dTg
    have inE : A.epsilon ≤ l8 := clY ▸ hepsilon
    obtain ⟨k, B, inF, hBC, _, lP, _, _, _, _⟩ :=
      (inC hconv (fun k t ht x hx => nT k t 0 x ht le_rfl hx)
        A inE cSv).exists
    apply cSu (L.convergence.subsequence k)
    refine ⟨B, inF.trans clY, hBC.le, ?_⟩
    rw [lP]
    exact ⟨L.convergence.limit.base, hbase, congrArg Prod.snd (he k).2⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aqw
theorem we2
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ kappa : ℝ, 0 < kappa → ∀ C₀ : ℝ, 0 < C₀ →
        ∃ C : ℝ, 0 < C ∧
          ∀ {S : ami kappa}
            {G : aFe S}
            {e : ∀ j, aGJ
              (source := S.term (G.subsequence j)) (target := G.limit)
              (Iic 0 ×ˢ G.exhaustion j)},
            aqw G e →
            (∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
              ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2) →
            ∀ A : nJ (G.limit.flow.flow.metric 0),
              A.epsilon ≤ l8 → A.aan ≤ C₀ →
              ∀ delta : ℝ, delta < A.epsilon →
                (∀ x ∈ closure A.carrier \ A.core,
                  ∃ N : amh G.limit.flow 0 delta, N.center = x) →
                ∀ᶠ k in atTop,
                  ∃ B : nJ ((S.term (G.subsequence k)).flow.flow.metric 0),
                    B.epsilon = A.epsilon ∧ B.aan = C ∧
                    B.carrier = (fun x => ((e k).toFun (0, x)).2) '' A.carrier ∧
                    B.core = (fun x => ((e k).toFun (0, x)).2) '' A.core ∧
                    B.vQ = (fun x => ((e k).toFun (0, x)).2) '' A.vQ ∧
                    B.aa4 = (fun x => ((e k).toFun (0, x)).2) '' A.aa4 ∧
                    B.aqJ = A.aqJ ∧
                    B.connection = (S.term (G.subsequence k)).flow.flow.connection 0 ∧
                    ∀ x ∈ B.carrier \ B.core,
                      ∃ N : amh (S.term (G.subsequence k)).flow 0 A.epsilon,
                        N.center = x := by
  obtain ⟨l8, aIk, cQ, aeF⟩ := peA P
  refine ⟨l8, aIk, cQ, ?_⟩
  intro kappa aaS C₀ hC₀
  obtain ⟨C, hC, hcap⟩ := aeF kappa aaS C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro S G e hconv nT A hepsilon cSv delta hdelta ach
  have kL : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2 := by
    intro k s t x hs ht hx
    exact (nT k s hs x hx).trans (nT k t ht x hx).symm
  have hcompact : Ql (closure A.carrier \ A.core) :=
    (A.djY (G.limit.flow.complete 0 le_rfl)).diff A.d9s
  have oQ : A.epsilon < 1 / 200 :=
    (hepsilon.trans cQ).trans_lt (by norm_num)
  filter_upwards [hcap hconv nT A hepsilon cSv,
    hconv.pdm kL hcompact hdelta oQ ach]
    with k hk aR7
  obtain ⟨B, hBε, hBC, o7, lP, hclosed, fq, oq, aeS⟩ := hk
  refine ⟨B, hBε, hBC, o7, lP, hclosed, fq, oq, aeS, ?_⟩
  intro y hy
  obtain ⟨x, hxA, hxy⟩ := o7.subset hy.1
  have aj8 : x ∉ A.core := by
    intro hx
    exact hy.2 (lP.symm ▸ ⟨x, hx, hxy⟩)
  obtain ⟨N, hN⟩ := aR7 x ⟨subset_closure hxA, aj8⟩
  exact ⟨N, hN.trans hxy⟩
end aqw
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.a0P
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  [Qm M] {g : RiemannianMetric 3 M}
omit [T2Space M] [Qm M] in
private theorem pd6 (C : nJ g) {a b : ℝ}
    (hab : a < b) {x : M} (hx : x ∈ C.j9.carrier) :
    x ∈ closure (C.j9.region a b) ↔
      a ≤ (C.j9.dD x).2 ∧
        (C.j9.dD x).2 ≤ b := by
  have himage : C.j9.aMz.symm.IsImage
      (C.j9.region a b) ((univ : Set aZ) ×ˢ Ioo a b) := by
    intro y hy
    change (C.j9.dD y).1 ∈ univ ∧
      (C.j9.dD y).2 ∈ Ioo a b ↔
        y ∈ C.j9.carrier ∧ a < (C.j9.dD y).2 ∧
          (C.j9.dD y).2 < b
    simp only [mem_univ, true_and, mem_Ioo, show y ∈ C.j9.carrier from hy]
  have h := himage.closure.apply_mem_iff hx
  change C.j9.dD x ∈ closure ((univ : Set aZ) ×ˢ Ioo a b) ↔
    x ∈ closure (C.j9.region a b) at h
  simpa only [closure_prod_eq, closure_univ, closure_Ioo hab.ne,
    mem_prod, mem_univ, true_and, mem_Icc] using h.symm
private theorem wdI (C : nJ g)
    {a : ℝ} (ha : a ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹)
    (hK : Ql (C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) a)))
    (cW : frontier (C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) a)) =
      range (fun q : aZ => C.j9.cO (q, a))) :
    IsConnected (C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) a))ᶜ := by
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) M
  let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) a)
  have heq : Kᶜ ∩ C.j9.carrier = C.j9.region a C.epsilon⁻¹ := by
    ext x
    constructor
    · rintro ⟨hxK, hxN⟩
      have hdom := (C.j9.aa3 x hxN).2
      rw [C.afa] at hdom
      refine ⟨hxN, ?_, hdom.2⟩
      by_contra h
      exact hxK (Or.inr ((pd6 C ha.1 hxN).mpr
        ⟨hdom.1.le, le_of_not_gt h⟩))
    · intro hx
      refine ⟨?_, hx.1⟩
      rintro (lP | hclosure)
      · exact disjoint_left.mp C.byD lP hx.1
      · exact (not_lt_of_ge ((pd6 C ha.1 hx.1).mp
          hclosure).2) hx.2.1
  have hinter : IsConnected (Kᶜ ∩ C.j9.carrier) := by
    rw [heq]
    apply C.j9.aXh
    · simpa only [C.afa] using ha.1.le
    · rw [C.afa]
    · exact ha.2
  have aXc : frontier Kᶜ ⊆ C.j9.carrier := by
    rw [frontier_compl, cW]
    rintro _ ⟨q, rfl⟩
    exact C.j9.acj
      ⟨mem_univ _, by simpa only [C.afa] using ha⟩
  have hne : Kᶜ ≠ univ := by
    intro h
    obtain ⟨x, hx⟩ := C.aA1
    have hxK : x ∈ Kᶜ := h ▸ mem_univ x
    exact hxK (Or.inl (C.aUF hx))
  exact Poincare.Topology.eSw
    hK.isClosed.isOpen_compl C.j9.rO hinter aXc hne
theorem wdJ :
    ∃ atS : ℝ, 0 < atS ∧ atS ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        [Qm M] {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ atS →
        ∀ U : Set M, IsOpen U → Ql (frontier U) →
          frontier U ⊆ C.carrier → (U \ C.carrier).Nonempty →
          U ∪ C.carrier = univ := by
  obtain ⟨atS, hpos, cQ, hdomain⟩ :=
    nJ.dTm.{u}
  refine ⟨atS, hpos, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ g C he U hU hcompact cW nZ
  let I := Ioo (-C.epsilon⁻¹) C.epsilon⁻¹
  have hr : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  have hzero : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hr, hr⟩
  let : Nonempty I := ⟨⟨0, hzero⟩⟩
  let K (a : I) := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) a.1)
  have hmono (a b : I) (hab : a.1 ≤ b.1) : K a ⊆ K b := by
    apply union_subset_union_right
    apply closure_mono
    intro x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.trans_le hab⟩
  have hcover : frontier U ⊆ ⋃ a : I, interior (K a) := by
    intro x hx
    rcases C.b1R ▸ cW hx with lP | j6
    · apply mem_iUnion.mpr
      exact ⟨⟨0, hzero⟩, (hdomain C he 0 hzero).2.2.2.2.2 lP⟩
    · have hdom := (C.j9.aa3 x j6).2
      rw [C.afa] at hdom
      let a := ((C.j9.dD x).2 + C.epsilon⁻¹) / 2
      have ha : a ∈ I := by
        change -C.epsilon⁻¹ < a ∧ a < C.epsilon⁻¹
        dsimp [a]
        constructor <;> linarith [hdom.1, hdom.2]
      refine mem_iUnion.mpr ⟨⟨a, ha⟩, ?_⟩
      rw [(hdomain C he a ha).2.2.1]
      exact Or.inr ⟨j6, hdom.1, by dsimp [a]; linarith [hdom.2]⟩
  have hdir : Directed (· ⊆ ·) (fun a : I => interior (K a)) := by
    intro a b
    rcases le_total a.1 b.1 with hab | hba
    · exact ⟨b, interior_mono (hmono a b hab), Subset.rfl⟩
    · exact ⟨a, Subset.rfl, interior_mono (hmono b a hba)⟩
  obtain ⟨a, ha⟩ := hcompact.elim_directed_cover (fun a : I => interior (K a))
    (fun _ => isOpen_interior) hcover hdir
  obtain ⟨hK, hKC, -, aHS, -, -⟩ := hdomain C he a.1 a.2
  have hconn := wdI C a.2 hK aHS
  have hdis : Disjoint (K a)ᶜ (frontier U) :=
    disjoint_left.mpr fun x hx hy => hx (interior_subset (ha hy))
  obtain ⟨x, hxU, hxC⟩ := nZ
  have hsub : (K a)ᶜ ⊆ U := by
    have h := Poincare.Topology.beV
      hconn.isPreconnected hdis
      ⟨x, fun hxK => hxC (hKC hxK), hU.interior_eq.symm ▸ hxU⟩
    rwa [hU.interior_eq] at h
  apply eq_univ_of_forall
  intro y
  by_cases hy : y ∈ C.carrier
  · exact Or.inr hy
  · exact Or.inl (hsub (fun hyK => hy (hKC hyK)))
end PoincareMT.a0P
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem wht :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 10000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon = N.epsilon →
        ∀ x : M, x ∈ frontier N.carrier →
        x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) →
        x ∈ P.lK →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          (∀ (q : aZ) (t : ℝ),
            t ∈ Ioo (-(0.08 : ℝ) * N.epsilon⁻¹) (-(0.02 : ℝ) * N.epsilon⁻¹) →
            P.cO (q, σ * t) ∈
              N.region ((0.9 : ℝ) * N.epsilon⁻¹) ((0.99 : ℝ) * N.epsilon⁻¹)) ∧
          ∀ q : aZ,
            (N.dD (P.cO (q, σ * (-(0.07 : ℝ) * N.epsilon⁻¹)))).2 <
              (N.dD (P.cO (q, σ * (-(0.03 : ℝ) * N.epsilon⁻¹)))).2 := by
  obtain ⟨ε₁, hε₁, _, ju⟩ := lFC.{u}
  obtain ⟨ε₂, hε₂, _, aor⟩ :=
    gDq.{u}
  refine ⟨min ε₁ (min ε₂ (1 / 10000)), lt_min hε₁ (lt_min hε₂ (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro M _ _ _ _ _ _ _ g N P hε heq x ag8 hx hxP
  have cQ := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨σ, hσ, hh⟩ := ju N P (hε.trans (min_le_left _ _)) heq x ag8 hx hxP
  have aiw := aor N P
    (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) heq ⟨x, hx, hxP⟩
  have aa9 := N.pfo P heq cQ aiw hσ hh
  let R := N.epsilon⁻¹
  have hR : 0 < R := inv_pos.mpr N.epsilon_pos
  have abo : (10000 : ℝ) ≤ R := by
    change 10000 ≤ N.epsilon⁻¹
    rw [inv_eq_one_div]
    apply (le_div_iff₀ N.epsilon_pos).mpr
    linarith
  have hdom {t : ℝ} (ht : t ∈ Ioo (-(0.08 : ℝ) * R) (-(0.02 : ℝ) * R))
      (q : aZ) : (q, σ * t) ∈ P.acG := by
    refine ⟨mem_univ _, ?_⟩
    rw [heq]
    rcases hσ with rfl | rfl <;> constructor <;> nlinarith [ht.1, ht.2]
  have hsq (t : ℝ) : σ * (σ * t) = t := by
    rcases hσ with rfl | rfl <;> ring
  have lU (q : aZ) (t : ℝ)
      (ht : t ∈ Ioo (-(0.08 : ℝ) * R) (-(0.02 : ℝ) * R)) :
      P.cO (q, σ * t) ∈ N.region ((0.9 : ℝ) * R) ((0.99 : ℝ) * R) := by
    apply aa9
    refine ⟨P.acj (hdom ht q), ?_⟩
    rw [P.aib (hdom ht q), hsq]
    exact ht
  refine ⟨σ, hσ, lU, ?_⟩
  intro q
  have hbounds (t : ℝ) (ht : t ∈ Ioo (-(0.08 : ℝ) * R) (-(0.02 : ℝ) * R)) :
      -(1.1 : ℝ) * (R - (N.dD (P.cO (q, σ * t))).2) - 5 * Real.pi ≤ t ∧
        t ≤ -(0.9 : ℝ) * (R - (N.dD (P.cO (q, σ * t))).2) + 5 * Real.pi := by
    let y := P.cO (q, σ * t)
    have hy := lU q t ht
    have ha : (N.dD y).2 ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
      constructor <;> linarith [hy.2.1, hy.2.2]
    have h := hh (N.dD y).1 (N.dD y).2 ha
    rw [N.aif hy.1] at h
    dsimp [y] at h
    rw [P.aib (hdom ht q), hsq] at h
    exact h
  have h₁ := (hbounds (-(0.07 : ℝ) * R) (by constructor <;> linarith)).1
  have h₂ := (hbounds (-(0.03 : ℝ) * R) (by constructor <;> linarith)).2
  change (N.dD (P.cO (q, σ * (-(0.07 : ℝ) * R)))).2 <
    (N.dD (P.cO (q, σ * (-(0.03 : ℝ) * R)))).2
  nlinarith [Real.pi_le_four]
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.aaz
theorem oQB :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) {a b : ℤ},
      C.shape = ae6.finite a b →
      epsilon ≤ oB →
      (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
      (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
        closure ((C.b9 i).region (epsilon⁻¹ / 2) epsilon⁻¹) ⊆
            (C.b9 (i + 1)).carrier ∧
          closure ((C.b9 (i + 1)).region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) ⊆
            (C.b9 i).carrier) →
      ∀ (N' : d9 g),
      N' ∈ C.axq →
      N'.epsilon = epsilon →
      N'.center ∈ closure ((C.b9 b).region 0 epsilon⁻¹) →
      N'.center ∉ (⋃ i ∈ C.shape.active, (C.b9 i).carrier) →
      ∃ (R : d9 g) (D : aaz g epsilon),
        (R = N' ∨ R = N'.reverse) ∧
        R.btt N' ∧
        D.shape = ae6.finite a (b + 1) ∧
        D.axq = C.axq ∧
        D.b9 = Function.update C.b9 (b + 1) R ∧
        (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
          closure ((D.b9 i).region (epsilon⁻¹ / 2) epsilon⁻¹) ⊆
              (D.b9 (i + 1)).carrier ∧
            closure ((D.b9 (i + 1)).region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) ⊆
              (D.b9 i).carrier) := by
  classical
  obtain ⟨bFO, hF, bxR, yI⟩ := vcu.{u}
  obtain ⟨bSK, hP, _, mo⟩ :=
    d9.lnl.{u}
  obtain ⟨b1j, hN, _, abH⟩ :=
    d9.oQ4.{u}
  refine ⟨min bFO (min bSK b1j), lt_min hF (lt_min hP hN),
    (min_le_left _ _).trans bxR, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a b hshape he hsep aG2
    N' hsource hepsilon hy aoF
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by
    rw [hshape]
    rfl
  obtain ⟨i0, hi0⟩ := C.aBj
  have hab : a ≤ b := ((aaD i0).mp hi0).1.trans ((aaD i0).mp hi0).2
  have hb : b ∈ C.shape.active := (aaD b).mpr ⟨hab, le_rfl⟩
  have hlast : (C.b9 b).epsilon = epsilon := C.aaX b hb
  have heP : epsilon ≤ bSK :=
    he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heN : epsilon ≤ b1j :=
    he.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨R, D, atG, aeG, cRy, bkJ, bS5⟩ :=
    yI C hshape (he.trans (min_le_left _ _)) hsep N' hsource hepsilon hy aoF
  have hRc : R.center = N'.center := aeG.2.2.1
  have hRe : R.epsilon = (C.b9 b).epsilon :=
    (aeG.1.trans hepsilon).trans hlast.symm
  have cAD : D.b9 (b + 1) = R := by rw [bS5, Function.update_self]
  have bIP {i : ℤ} (hi : i ∈ C.shape.active) : D.b9 i = C.b9 i := by
    have gx6 : i ≤ b := ((aaD i).mp hi).2
    have hine : i ≠ b + 1 := by omega
    rw [bS5, Function.update_of_ne hine]
  have hDb : b ∈ D.shape.active := by
    rw [cRy]
    change a ≤ b ∧ b ≤ b + 1
    exact ⟨hab, by omega⟩
  have vcw : b + 1 ∈ D.shape.active := by
    rw [cRy]
    change a ≤ b + 1 ∧ b + 1 ≤ b + 1
    exact ⟨by omega, le_rfl⟩
  have hyR : R.center ∈ closure ((C.b9 b).region 0 (C.b9 b).epsilon⁻¹) := by
    simpa only [hRc, hlast] using hy
  have oRd : R.center ∉ (C.b9 b).carrier := by
    rw [hRc]
    intro hx
    exact aoF (mem_iUnion₂.mpr ⟨b, hb, hx⟩)
  have oRe := (D.aBY b hDb vcw).2
  rw [cAD, bIP hb] at oRe
  have lnm := mo (C.b9 b) R (by rw [hlast]; exact heP)
    hRe hyR oRd
  have lnn := abH (C.b9 b) R (by rw [hlast]; exact heN)
    hRe (hsep b hb) hyR oRd (by simpa only [hlast] using oRe)
  refine ⟨R, D, atG, aeG, cRy, bkJ, bS5, ?_⟩
  intro i hi hi1
  rw [cRy] at hi hi1
  change i ∈ Icc a (b + 1) at hi
  change i + 1 ∈ Icc a (b + 1) at hi1
  by_cases hib : i = b
  · subst i
    rw [bIP hb, cAD]
    simpa only [hlast] using And.intro lnm lnn
  · rcases hi with ⟨hia, hibound⟩
    rcases hi1 with ⟨gx7, jCc⟩
    have hio : i ∈ C.shape.active := (aaD i).mpr ⟨hia, by omega⟩
    have aOy : i + 1 ∈ C.shape.active := (aaD _).mpr ⟨gx7, by omega⟩
    rw [bIP hio, bIP aOy]
    exact aG2 i hio aOy
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
open Classical in
theorem oQD :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon), epsilon ≤ oB →
      (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
      ∀ k ∈ C.shape.active,
      let L := epsilon⁻¹
      let a := 23 * L / 32
      let b := 25 * L / 32
      let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
      let q0 : ℤ → aZ := fun i =>
        ((C.b9 i).dD (C.b9 i).center).1
      let S : ℤ → ℝ → Set M := fun i t =>
        range (fun q : aZ => (C.b9 i).cO (q, t))
      let bkH : ℤ → ℝ → Set M := fun i t =>
        connectedComponentIn (S i t)ᶜ
          ((C.b9 i).cO (q0 i, (t - L) / 2))
      let bmJ : ℤ → ℝ → Set M := fun i t =>
        connectedComponentIn (S i t)ᶜ
          ((C.b9 i).cO (q0 i, (t + L) / 2))
      let W : ℤ → Set M := fun i => if i ∈ C.shape.active then
        ((C.b9 i).carrier ∩
          (if i - 1 ∈ C.shape.active then bmJ (i - 1) a else univ)) ∩
          (if i + 1 ∈ C.shape.active then bkH i b else univ) else ∅
      ∃ (e : ℤ → OpenPartialHomeomorph e8 M)
        (F : ℤ → Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ))
          ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞)
        (B : ℤ → Diffeomorph (𝓡 2) (𝓡 2)
          aZ aZ ∞)
        (P : OpenPartialHomeomorph M e8),
      let ell : aZ → ℝ := fun r => match C.shape with
        | .finite first _ => (F first ((B first).symm r, -L)).2
        | .forward first => (F first ((B first).symm r, -L)).2
        | .backward _ => -L
        | .aD7 => -L
      let upper : aZ → ℝ := fun r => match C.shape with
        | .finite _ last => (F last ((B last).symm r, L)).2
        | .forward _ => L
        | .backward last => (F last ((B last).symm r, L)).2
        | .aD7 => L
      let V : Set e8 := match C.shape with
        | .finite _ _ => {z | ell z.1 < z.2 ∧ z.2 < upper z.1}
        | .forward _ => {z | ell z.1 < z.2}
        | .backward _ => {z | z.2 < upper z.1}
        | .aD7 => univ
      let aHT : ℤ → Set e8 := fun i => F i '' ((e i).symm '' W i)
      F k = Diffeomorph.refl ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 ∞ ∧
      B k = Diffeomorph.refl (𝓡 2) aZ ∞ ∧
      (∀ i ∈ C.shape.active,
        (e i).source = univ ×ˢ Ioo (-L) L ∧ (e i).target = (C.b9 i).carrier ∧
        ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (e i) (e i).source ∧
        ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (e i).symm (e i).target ∧
        (∀ z ∈ (e i).source,
          ((C.b9 i).dD (e i z)).2 = z.2) ∧
        (∀ q : aZ, e i (q, 0) = (C.b9 i).cO (q, 0)) ∧
        (∀ q : aZ, e i (q, 3 * L / 4) ∈ W i)) ∧
      (∀ i : ℤ, ∀ z : e8,
        (F i z).1 = B i z.1 ∧ ((F i).symm z).1 = (B i).symm z.1) ∧
      (∀ i : ℤ, ∀ q : aZ, StrictMono (fun s : ℝ => (F i (q, s)).2)) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ell ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ upper ∧
      (∀ r : aZ, ell r ≤ -L ∧ L ≤ upper r) ∧
      P.source = U ∧ P.target = V ∧
      ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ P P.source ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ P.symm P.target ∧
      (∀ i : ℤ,
        EqOn P (fun x => F i ((e i).symm x)) (W i) ∧
        EqOn P.symm (fun z => e i ((F i).symm z)) (aHT i) ∧
        P '' W i = aHT i ∧
        P.source ∩ P ⁻¹' aHT i = W i) := by
  classical
  obtain ⟨oB, aqp, cgi, bIQ⟩ := va3.{u}
  refine ⟨oB, aqp, cgi, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C hepsilon hsep k hk
  let L : ℝ := epsilon⁻¹
  let a : ℝ := 23 * L / 32
  let b : ℝ := 25 * L / 32
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let q0 : ℤ → aZ := fun i =>
    ((C.b9 i).dD (C.b9 i).center).1
  let S : ℤ → ℝ → Set M := fun i t =>
    range (fun q : aZ => (C.b9 i).cO (q, t))
  let bkH : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (S i t)ᶜ
      ((C.b9 i).cO (q0 i, (t - L) / 2))
  let bmJ : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (S i t)ᶜ
      ((C.b9 i).cO (q0 i, (t + L) / 2))
  let W : ℤ → Set M := fun i => if i ∈ C.shape.active then
    ((C.b9 i).carrier ∩
      (if i - 1 ∈ C.shape.active then bmJ (i - 1) a else univ)) ∩
      (if i + 1 ∈ C.shape.active then bkH i b else univ) else ∅
  obtain ⟨e, F, B, lmH⟩ := bIQ C hepsilon hsep k hk
  obtain ⟨hFk, hBk, he, fO, hmono, hell, j4, hbounds, _,
    bKJ, ePi, lmI, _, _, _, _, _, _, ien⟩ := lmH
  change (⋃ i : ℤ, W i) = U at ePi
  let ell : aZ → ℝ := fun r => match C.shape with
    | .finite first _ => (F first ((B first).symm r, -L)).2
    | .forward first => (F first ((B first).symm r, -L)).2
    | .backward _ => -L
    | .aD7 => -L
  let upper : aZ → ℝ := fun r => match C.shape with
    | .finite _ last => (F last ((B last).symm r, L)).2
    | .forward _ => L
    | .backward last => (F last ((B last).symm r, L)).2
    | .aD7 => L
  let V : Set e8 := match C.shape with
    | .finite _ _ => {z | ell z.1 < z.2 ∧ z.2 < upper z.1}
    | .forward _ => {z | ell z.1 < z.2}
    | .backward _ => {z | z.2 < upper z.1}
    | .aD7 => univ
  let Pi : ℤ → OpenPartialHomeomorph M e8 := fun i =>
    ((e i).symm.restr (W i)).trans (F i).toHomeomorph.toOpenPartialHomeomorph
  let T : ℤ → Set e8 := fun i => (Pi i).target
  let aHT : ℤ → Set e8 := fun i => F i '' ((e i).symm '' W i)
  have hsource (i : ℤ) : (Pi i).source = W i := (bKJ i).1
  have lmJ (i : ℤ) (x : M) : Pi i x = F i ((e i).symm x) := rfl
  have lmK (i : ℤ) (z : e8) :
      (Pi i).symm z = e i ((F i).symm z) := rfl
  have fN8 : (⋃ i : ℤ, T i) = V := by
    calc
      (⋃ i : ℤ, T i) = _ := iUnion_congr (fun i => (bKJ i).2.1)
      _ = V := lmI
  have bL2 (i : ℤ) : T i = aHT i := by
    calc
      T i = Pi i '' (Pi i).source := (Pi i).image_source_eq_target.symm
      _ = Pi i '' W i := by rw [hsource i]
      _ = aHT i := by
        change (fun x => F i ((e i).symm x)) '' W i = F i '' ((e i).symm '' W i)
        rw [image_image]
  have lmL (i j : ℤ) : EqOn (Pi i) (Pi j) (W i ∩ W j) :=
    (ien i j).1
  have lmM (i j : ℤ) : EqOn (Pi i).symm (Pi j).symm (T i ∩ T j) := by
    intro z hz
    exact (ien i j).2 ⟨(bKJ i).2.1 ▸ hz.1, (bKJ j).2.1 ▸ hz.2⟩
  have hWsub (i : ℤ) : W i ⊆ U := by
    intro x hx
    exact ePi ▸ mem_iUnion.mpr ⟨i, hx⟩
  have bfc (i : ℤ) : T i ⊆ V := by
    intro z hz
    exact fN8 ▸ mem_iUnion.mpr ⟨i, hz⟩
  have dBH (x : M) (hx : x ∈ U) : ∃ i : ℤ, x ∈ W i := by
    rw [← ePi] at hx
    exact mem_iUnion.mp hx
  have dBI (z : e8) (hz : z ∈ V) : ∃ i : ℤ, z ∈ T i := by
    rw [← fN8] at hz
    exact mem_iUnion.mp hz
  let forward : M → e8 := fun x =>
    if hx : x ∈ U then Pi (Classical.choose (dBH x hx)) x else (q0 k, 0)
  let backward : e8 → M := fun z =>
    if hz : z ∈ V then (Pi (Classical.choose (dBI z hz))).symm z
    else (C.b9 k).center
  have yI (i : ℤ) (x : M) (hx : x ∈ W i) : forward x = Pi i x := by
    have hxU := hWsub i hx
    dsimp only [forward]
    rw [dif_pos hxU]
    exact lmL (Classical.choose (dBH x hxU)) i
      ⟨Classical.choose_spec (dBH x hxU), hx⟩
  have aEm (i : ℤ) (z : e8) (hz : z ∈ T i) :
      backward z = (Pi i).symm z := by
    have hzV := bfc i hz
    dsimp only [backward]
    rw [dif_pos hzV]
    exact lmM (Classical.choose (dBI z hzV)) i
      ⟨Classical.choose_spec (dBI z hzV), hz⟩
  have lmN : MapsTo forward U V := by
    intro x hx
    obtain ⟨i, hxi⟩ := dBH x hx
    rw [yI i x hxi]
    exact bfc i ((Pi i).map_source ((hsource i).symm ▸ hxi))
  have lmO : MapsTo backward V U := by
    intro z hz
    obtain ⟨i, hzi⟩ := dBI z hz
    rw [aEm i z hzi]
    exact hWsub i (hsource i ▸ (Pi i).map_target hzi)
  have hleft (x : M) (hx : x ∈ U) : backward (forward x) = x := by
    obtain ⟨i, hxi⟩ := dBH x hx
    have hs : x ∈ (Pi i).source := (hsource i).symm ▸ hxi
    have ht : Pi i x ∈ T i := (Pi i).map_source hs
    rw [yI i x hxi, aEm i (Pi i x) ht]
    exact (Pi i).left_inv hs
  have hright (z : e8) (hz : z ∈ V) : forward (backward z) = z := by
    obtain ⟨i, hzi⟩ := dBI z hz
    have hs : (Pi i).symm z ∈ W i := hsource i ▸ (Pi i).map_target hzi
    rw [aEm i z hzi, yI i ((Pi i).symm z) hs]
    exact (Pi i).right_inv hzi
  have amu (i : ℤ) : IsOpen (W i) := hsource i ▸ (Pi i).open_source
  have b9L (i : ℤ) : IsOpen (T i) := (Pi i).open_target
  have hUopen : IsOpen U := by
    rw [← ePi]
    exact isOpen_iUnion amu
  have hVopen : IsOpen V := by
    rw [← fN8]
    exact isOpen_iUnion b9L
  have ieo : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ forward U := by
    apply contMDiffOn_of_locally_contMDiffOn
    intro x hx
    obtain ⟨i, hxi⟩ := dBH x hx
    refine ⟨W i, amu i, hxi, ?_⟩
    have hs : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (Pi i) (W i) :=
      hsource i ▸ (bKJ i).2.2.1
    exact hs.congr_mono (fun y hy => yI i y hy.2) inter_subset_right
  have iep : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ backward V := by
    apply contMDiffOn_of_locally_contMDiffOn
    intro z hz
    obtain ⟨i, hzi⟩ := dBI z hz
    refine ⟨T i, b9L i, hzi, ?_⟩
    have hs : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (Pi i).symm (T i) :=
      (bKJ i).2.2.2
    exact hs.congr_mono (fun y hy => aEm i y hy.2) inter_subset_right
  let P : OpenPartialHomeomorph M e8 :=
    { toPartialEquiv :=
        { toFun := forward
          invFun := backward
          source := U
          target := V
          map_source' := fun _ hx => lmN hx
          map_target' := fun _ hz => lmO hz
          left_inv' := fun x hx => hleft x hx
          right_inv' := fun z hz => hright z hz }
      continuousOn_toFun := ieo.continuousOn
      continuousOn_invFun := iep.continuousOn
      open_source := hUopen
      open_target := hVopen }
  refine ⟨e, F, B, P, hFk, hBk, he, fO, hmono, hell, j4, hbounds,
    rfl, rfl, ieo, iep, ?_⟩
  intro i
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (yI i x hx).trans (lmJ i x)
  · intro z hz
    have ht : z ∈ T i := (bL2 i).symm ▸ hz
    exact (aEm i z ht).trans (lmK i z)
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change forward x ∈ aHT i
      rw [yI i x hx]
      exact bL2 i ▸ (Pi i).map_source ((hsource i).symm ▸ hx)
    · intro hz
      have ht : z ∈ T i := (bL2 i).symm ▸ hz
      have hx : (Pi i).symm z ∈ W i := hsource i ▸ (Pi i).map_target ht
      refine ⟨(Pi i).symm z, hx, ?_⟩
      change forward ((Pi i).symm z) = z
      rw [yI i ((Pi i).symm z) hx]
      exact (Pi i).right_inv ht
  · ext x
    constructor
    · rintro ⟨hx, himage⟩
      change x ∈ U at hx
      change forward x ∈ aHT i at himage
      have ht : forward x ∈ T i := (bL2 i).symm ▸ himage
      have wL : backward (forward x) ∈ W i := by
        rw [aEm i (forward x) ht]
        exact hsource i ▸ (Pi i).map_target ht
      simpa only [hleft x hx] using wL
    · intro hx
      refine ⟨hWsub i hx, ?_⟩
      change forward x ∈ aHT i
      rw [yI i x hx]
      exact bL2 i ▸ (Pi i).map_source ((hsource i).symm ▸ hx)
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem vse :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        ∀ s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹,
        (∀ q : aZ, B.cO (q, s) ∈ A.carrier) →
        ∀ f : aZ → ℝ,
        Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
        (∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹) →
        range (fun q => A.cO (q, f q)) =
          range (fun q => B.cO (q, s)) →
        (∀ x ∈ A.carrier ∩ B.carrier,
          s < (B.dD x).2 ↔
            f (A.dD x).1 < (A.dD x).2) →
        ∀ (U : Opens M)
          (F : Qk CylModel (𝓡 3) e8 U ∞)
          (T₀ : Qk CylModel (𝓡 3) e8 A.aeb ∞)
          (b : ℝ),
        (∀ q, b < f q) →
        (∀ p : e8, 0 < p.2 → (F p : M) = T₀ p) →
        (∀ p : e8, b < (A.dD (T₀ p)).2 ↔ 0 < p.2) →
        (U : Set M) ∪ B.carrier =
          ((U : Set M) \ A.aOA f) ∪ B.region s B.epsilon⁻¹ →
        Disjoint ((U : Set M) \ A.aOA f) (B.region s B.epsilon⁻¹) →
        ∃ (D : Qk CylModel (𝓡 3) e8 ↥(U ⊔ B.aeb) ∞)
          (T : Qk CylModel (𝓡 3) e8 B.aeb ∞)
          (E : Qk CylModel CylModel e8 e8 ∞),
          (∀ p : e8, 0 < p.2 → (D p : M) = T p) ∧
          (∀ p : e8, s < (B.dD (T p)).2 ↔ 0 < p.2) ∧
          (∀ p : e8, p.2 ≤ 0 → (D (E.symm p) : M) = F p) ∧
          (∀ p : e8, (F p : M) ∉ A.aOA f →
            (D (E.symm p) : M) = F p) ∧
          (∀ p : e8, p.2 ≤ 0 → (E.symm p).2 < 0) ∧
          range (fun q : aZ => (D (q, 0) : M)) =
            range (fun q : aZ => B.cO (q, s)) := by
  obtain ⟨ε₀, hε₀, bvP, abp⟩ := oWd.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc f hf hfd hrange kH
    U F T₀ b hbf cgF cml j8 aDB
  obtain ⟨r, DA, T, hr, ct2, dRU, bXc, aX6, hagree⟩ :=
    abp A B hA hB s hs hc f hf hfd hrange kH
  let E₀ := DA.trans T₀.symm
  let D₀ := E₀.trans F
  have dn4 (p : e8) : T₀ (E₀ p) = DA p := T₀.apply_symm_apply _
  have hEpos (p : e8) (hp : 0 < p.2) : 0 < (E₀ p).2 := by
    apply (cml (E₀ p)).mp
    rw [dn4]
    have hgt : f p.1 < (A.dD (DA p)).2 :=
      lt_of_not_ge (fun h => (not_le_of_gt hp) ((bXc p).mp h))
    exact (hbf _).trans hgt
  have bqq (q : aZ) : 0 < (E₀ (q, 0)).2 := by
    apply (cml (E₀ (q, 0))).mp
    rw [dn4, dRU]
    exact hbf q
  let V : Opens e8 := ⟨{p | 0 < (E₀ p).2},
    isOpen_lt continuous_const (continuous_snd.comp E₀.continuous)⟩
  obtain ⟨δ, hδ, hδV⟩ := aOB.dn3 V bqq
  have dn5 (p : e8) (hp : 0 < (E₀ p).2) :
      (D₀ p : M) = DA p := by
    change (F (E₀ p) : M) = DA p
    exact (cgF (E₀ p) hp).trans (congrArg Subtype.val (dn4 p))
  have agh (p : e8) (hp : |p.2| < min r δ) :
      (D₀ p : M) = T p :=
    (dn5 p (hδV p (hp.trans_le (min_le_right _ _)))).trans
      (hagree p (hp.trans_le (min_le_left _ _)))
  have mo : (fun p : e8 => (D₀ p : M)) '' {p | 0 < p.2} =
      A.aOA f := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      change (D₀ p : M) ∈ A.aOA f
      rw [dn5 p (hEpos p hp)]
      refine ⟨(DA p).property, ?_⟩
      rw [ct2]
      exact lt_of_not_ge (fun h => (not_le_of_gt hp) ((bXc p).mp h))
    · intro hx
      obtain ⟨p, hp⟩ := DA.surjective ⟨x, hx.1⟩
      have hpx : (DA p : M) = x := congrArg Subtype.val hp
      have hlt := hx.2
      rw [← hpx, ct2] at hlt
      have hpos : 0 < p.2 := lt_of_not_ge fun hn => hlt.not_ge ((bXc p).mpr hn)
      exact ⟨p, hpos, (dn5 p (hEpos p hpos)).trans hpx⟩
  have hleft : (fun p : e8 => (D₀ p : M)) '' {p | p.2 ≤ 0} =
      (U : Set M) \ A.aOA f := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(D₀ p).property, ?_⟩
      rw [← mo]
      rintro ⟨q, hq, heq⟩
      have hqp : q = p := D₀.injective (Subtype.ext heq)
      change p.2 ≤ 0 at hp
      change 0 < q.2 at hq
      exact (not_lt.mpr hp) (hqp ▸ hq)
    · rintro ⟨hxU, igS⟩
      obtain ⟨p, hp⟩ := D₀.surjective ⟨x, hxU⟩
      refine ⟨p, ?_, congrArg Subtype.val hp⟩
      change p.2 ≤ 0
      apply le_of_not_gt
      intro hgt
      apply igS
      rw [← mo]
      exact ⟨p, hgt, congrArg Subtype.val hp⟩
  have hright : (fun p : e8 => (T p : M)) '' {p | 0 < p.2} =
      B.region s B.epsilon⁻¹ := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(T p).property, (aX6 p).mpr hp,
        (B.aa3 (T p) (T p).property).2.2⟩
    · intro hx
      obtain ⟨p, hp⟩ := T.surjective ⟨x, hx.1⟩
      have hpx : (T p : M) = x := congrArg Subtype.val hp
      exact ⟨p, (aX6 p).mp (hpx.symm ▸ hx.2.1), hpx⟩
  have hsep (p q : e8) (hp : p.2 ≤ 0) (hq : 0 < q.2) :
      (D₀ p : M) ≠ T q := by
    intro heq
    apply Set.disjoint_left.mp aDB
    · rw [← hleft]
      exact ⟨p, hp, rfl⟩
    · rw [← hright]
      exact ⟨q, hq, heq.symm⟩
  obtain ⟨W, D, hD, hW⟩ := Poincare.fPu U B.aeb D₀ T
    (min r δ) (lt_min hr hδ) agh hsep
  rw [hleft, hright, ← j8] at hW
  have hW' : W = U ⊔ B.aeb := SetLike.coe_injective hW
  subst W
  have alI (p : e8) (hp : (E₀.symm p).2 ≤ 0) :
      (D (E₀.symm p) : M) = F p := by
    calc
      (D (E₀.symm p) : M) = D₀ (E₀.symm p) := (hD _).trans (if_pos hp)
      _ = F p := by
        change (F (E₀ (E₀.symm p)) : M) = F p
        rw [E₀.apply_symm_apply]
  have dn6 (p : e8) (hp : p.2 ≤ 0) : (E₀.symm p).2 < 0 := by
    have nW : (A.dD (T₀ p)).2 ≤ b := by
      apply le_of_not_gt
      intro hgt
      exact (not_lt.mpr hp) ((cml p).mp hgt)
    have hle : (E₀.symm p).2 ≤ 0 := by
      apply (bXc (E₀.symm p)).mp
      rw [← dn4, E₀.apply_symm_apply]
      exact nW.trans (hbf _).le
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hpair : E₀.symm p = ((E₀.symm p).1, 0) := Prod.ext rfl heq
    have hpos := bqq (E₀.symm p).1
    rw [← hpair, E₀.apply_symm_apply] at hpos
    exact (not_lt.mpr hp) hpos
  refine ⟨D, T, E₀, fun p hp => (hD p).trans (if_neg (not_le_of_gt hp)), aX6,
    fun p hp => alI p (dn6 p hp).le, ?_, dn6, ?_⟩
  · intro p hp
    apply alI
    apply le_of_not_gt
    intro hgt
    apply hp
    rw [← mo]
    refine ⟨E₀.symm p, hgt, ?_⟩
    change (F (E₀ (E₀.symm p)) : M) = F p
    rw [E₀.apply_symm_apply]
  · have hzero (q : aZ) : (D (q, 0) : M) = A.cO (q, f q) := by
      calc
        (D (q, 0) : M) = D₀ (q, 0) := (hD _).trans (if_pos (le_refl 0))
        _ = DA (q, 0) := dn5 _ (bqq q)
        _ = A.cO (q, f q) := by
          have jU := A.aif (DA (q, 0)).property
          rw [dRU] at jU
          exact jU.symm
    rw [show (fun q : aZ => (D (q, 0) : M)) =
      (fun q => A.cO (q, f q)) from funext hzero]
    exact hrange
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem vot :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 10000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon = N.epsilon →
        ∀ x : M, x ∈ frontier N.carrier →
        x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) →
        x ∈ P.lK →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          (∀ (q : aZ) (t : ℝ),
            t ∈ Ioo (-(0.08 : ℝ) * N.epsilon⁻¹) (-(0.02 : ℝ) * N.epsilon⁻¹) →
            P.cO (q, σ * t) ∈
              N.region ((0.9 : ℝ) * N.epsilon⁻¹) ((0.99 : ℝ) * N.epsilon⁻¹)) ∧
          ∀ q : aZ,
            (N.dD (P.cO (q, σ * (-(0.07 : ℝ) * N.epsilon⁻¹)))).2 <
              (N.dD (P.cO (q, σ * (-(0.03 : ℝ) * N.epsilon⁻¹)))).2 := by
  obtain ⟨ε₁, hε₁, _, ju⟩ := oU8.{u}
  obtain ⟨ε₂, hε₂, _, aor⟩ :=
    lqH.{u}
  refine ⟨min ε₁ (min ε₂ (1 / 10000)), lt_min hε₁ (lt_min hε₂ (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro M _ _ _ _ _ _ _ g N P hε heq x ag8 hx hxP
  have cQ := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨σ, hσ, hh⟩ := ju N P (hε.trans (min_le_left _ _)) heq x ag8 hx hxP
  have aiw := aor N P
    (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) heq ⟨x, hx, hxP⟩
  have aa9 := N.vrI P heq cQ aiw hσ hh
  let R := N.epsilon⁻¹
  have hR : 0 < R := inv_pos.mpr N.epsilon_pos
  have abo : (10000 : ℝ) ≤ R := by
    change 10000 ≤ N.epsilon⁻¹
    rw [inv_eq_one_div]
    apply (le_div_iff₀ N.epsilon_pos).mpr
    linarith
  have hdom {t : ℝ} (ht : t ∈ Ioo (-(0.08 : ℝ) * R) (-(0.02 : ℝ) * R))
      (q : aZ) : (q, σ * t) ∈ P.acG := by
    refine ⟨mem_univ _, ?_⟩
    rw [heq]
    rcases hσ with rfl | rfl <;> constructor <;> nlinarith [ht.1, ht.2]
  have hsq (t : ℝ) : σ * (σ * t) = t := by
    rcases hσ with rfl | rfl <;> ring
  have lU (q : aZ) (t : ℝ)
      (ht : t ∈ Ioo (-(0.08 : ℝ) * R) (-(0.02 : ℝ) * R)) :
      P.cO (q, σ * t) ∈ N.region ((0.9 : ℝ) * R) ((0.99 : ℝ) * R) := by
    apply aa9
    refine ⟨P.acj (hdom ht q), ?_⟩
    rw [P.aib (hdom ht q), hsq]
    exact ht
  refine ⟨σ, hσ, lU, ?_⟩
  intro q
  have hbounds (t : ℝ) (ht : t ∈ Ioo (-(0.08 : ℝ) * R) (-(0.02 : ℝ) * R)) :
      -(1.1 : ℝ) * (R - (N.dD (P.cO (q, σ * t))).2) - 5 * Real.pi ≤ t ∧
        t ≤ -(0.9 : ℝ) *
          (R - (N.dD (P.cO (q, σ * t))).2) +
          5 * Real.pi := by
    let y := P.cO (q, σ * t)
    have hy := lU q t ht
    have ha : (N.dD y).2 ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
      constructor <;> linarith [hy.2.1, hy.2.2]
    have h := hh (N.dD y).1 (N.dD y).2 ha
    rw [N.aif hy.1] at h
    dsimp [y] at h
    rw [P.aib (hdom ht q), hsq] at h
    exact h
  have h₁ := (hbounds (-(0.07 : ℝ) * R) (by constructor <;> linarith)).1
  have h₂ := (hbounds (-(0.03 : ℝ) * R) (by constructor <;> linarith)).2
  change (N.dD (P.cO (q, σ * (-(0.07 : ℝ) * R)))).2 <
    (N.dD (P.cO (q, σ * (-(0.03 : ℝ) * R)))).2
  nlinarith [Real.pi_le_four]
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem vr2 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier →
        A.carrier ∩ B.carrier ⊆
          A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
            B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2) →
        ∃ (U : Opens M)
          (D : Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8 U ∞),
          (U : Set M) = A.carrier ∪ B.carrier ∧
          range (fun q : aZ => (D (q, 0) : M)) =
            range (fun q : aZ => B.cO (q, -3 * B.epsilon⁻¹ / 4)) := by
  obtain ⟨ε₁, hε₁, bXb, fPt⟩ := lr2.{u}
  obtain ⟨ε₂, hε₂, _, lse⟩ := oWd.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans bXb, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB hneg ars
  let s := -3 * B.epsilon⁻¹ / 4
  have am1 : 0 < B.epsilon⁻¹ := inv_pos.mpr B.epsilon_pos
  have hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
    dsimp [s]
    constructor <;> linarith
  have hsq : s < -B.epsilon⁻¹ / 2 := by dsimp [s]; linarith
  have aRG (q : aZ) : B.cO (q, s) ∈ A.carrier := by
    apply hneg
    refine ⟨B.acj ⟨mem_univ _, hs⟩, ?_⟩
    rw [B.aib ⟨mem_univ _, hs⟩]
    exact ⟨hs.1, hsq⟩
  obtain ⟨f, hf, hdom, r7, -⟩ := fPt A B
    (hA.trans (min_le_left _ _)) (hB.trans (min_le_left _ _)) hs aRG
  obtain ⟨kH, asY, hdisjoint⟩ :=
    A.lsf B f hf.continuous hdom hs hsq r7 hneg ars
  obtain ⟨r, DA, T, hr, ct2, dRU, bXc, aX6, hagree⟩ := lse A B
    (hA.trans (min_le_right _ _)) (hB.trans (min_le_right _ _))
    s hs aRG f hf hdom r7.symm kH
  have igR : (fun p : e8 => (DA p : M)) '' {p | p.2 ≤ 0} =
      A.carrier \ A.aOA f := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(DA p).property, ?_⟩
      intro hx
      have hle := (bXc p).mpr hp
      have hlt := hx.2
      rw [ct2 p] at hlt
      exact hlt.not_ge hle
    · intro hx
      obtain ⟨p, hp⟩ := DA.surjective ⟨x, hx.1⟩
      have hpx : (DA p : M) = x := congrArg Subtype.val hp
      refine ⟨p, (bXc p).mp ?_, hpx⟩
      apply le_of_not_gt
      intro hlt
      apply hx.2
      refine ⟨hx.1, ?_⟩
      rw [← hpx, ct2 p]
      exact hlt
  have d8M : (fun p : e8 => (T p : M)) '' {p | 0 < p.2} =
      B.region s B.epsilon⁻¹ := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(T p).property, (aX6 p).mpr hp,
        (B.aa3 (T p) (T p).property).2.2⟩
    · intro hx
      obtain ⟨p, hp⟩ := T.surjective ⟨x, hx.1⟩
      have hpx : (T p : M) = x := congrArg Subtype.val hp
      exact ⟨p, (aX6 p).mp (hpx.symm ▸ hx.2.1), hpx⟩
  have hsep (p q : e8) (hp : p.2 ≤ 0) (hq : 0 < q.2) :
      (DA p : M) ≠ T q := by
    intro heq
    have hleft : (DA p : M) ∈ A.carrier \ A.aOA f := by
      rw [← igR]
      exact ⟨p, hp, rfl⟩
    have hright : (T q : M) ∈ B.region s B.epsilon⁻¹ := by
      rw [← d8M]
      exact ⟨q, hq, rfl⟩
    exact disjoint_left.mp hdisjoint hleft (heq.symm ▸ hright)
  obtain ⟨U, D, hD, hU⟩ :=
    Poincare.fPu A.aeb B.aeb DA T r hr hagree hsep
  refine ⟨U, D, ?_, ?_⟩
  · rw [igR, d8M] at hU
    exact hU.trans asY.symm
  · have hzero (q : aZ) : (D (q, 0) : M) = A.cO (q, f q) := by
      calc
        _ = (DA (q, 0) : M) := by simpa using hD (q, 0)
        _ = A.cO (A.dD (DA (q, 0))) :=
          (A.aif (DA (q, 0)).property).symm
        _ = _ := by rw [dRU q]
    have hrange : range (fun q : aZ => (D (q, 0) : M)) =
        range (fun q : aZ => A.cO (q, f q)) := by
      congr 1
      funext q
      exact hzero q
    exact hrange.trans r7.symm
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
noncomputable def dCH (E : acB G T x)
    (v : Fin n → G.Horizontal x) (Z : G.Horizontal x) (s : ℝ) : ℝ :=
  Real.rpow s (-(n : ℝ)) * Real.exp (-E.bmG Z s) * dbV E v Z s
theorem vKy (E : acB G T x)
    (v : Fin n → G.Horizontal x) (Z : G.Horizontal x) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ dCH E v Z s :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg hs _) (Real.exp_pos _).le)
    (o2n E v Z s)
theorem vKz
    (j5 : aaM.{u} n) (E : acB G T x)
    {Z : G.Horizontal x} {b : ℝ} (hb : (Z, b) ∈ E.domain) :
    Qn (E.bmG Z) (Ioc 0 b) := by
  have hsub : Ioc 0 b ⊆ {r | (Z, r) ∈ E.domain} := fun r hr =>
    (E.bIZ Z).out (E.bkW Z) hb ⟨hr.1.le, hr.2⟩
  intro s hs
  exact (o2o j5 E (hsub hs) hs.1).continuousWithinAt.mono
    hsub
theorem vKA
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (v : Fin n → G.Horizontal x)
    {Z : G.Horizontal x} {b : ℝ} (hb : (Z, b) ∈ E.domain) (hpos : 0 < b) :
    Qn (dCH E v Z) (Ioc 0 b) := by
  have hp : Qn (fun s : ℝ => Real.rpow s (-(n : ℝ))) (Ioc 0 b) :=
    fun s hs => (Real.hasDerivAt_rpow_const (p := -(n : ℝ))
      (Or.inl hs.1.ne')).continuousAt.continuousWithinAt
  exact (hp.mul (Real.continuous_exp.comp_continuousOn
    (vKz j5 E hb).neg)).mul
      ((vKB jo j5 E v hb hpos).mono Ioc_subset_Icc_self)
theorem ijY {τ : ℝ}
    (E : acB G T x) (H : alT G T τ x E)
    (D : cmE G T τ x E H) {Z : G.Horizontal x} (hZ : Z ∈ H.carrier) :
    bXh H (H.ahe Z) * D.jacobian Z =
      dCH E D.bcm Z (Real.sqrt τ) := by
  have hl : aQx G T 0 τ x (H.ahe Z).val =
      E.bmG Z (Real.sqrt τ) :=
    (o0J H hZ).trans
      (E.c0M Z (Real.sqrt τ) (H.awG Z hZ)
        (Real.sqrt_pos.mpr H.ai5)).symm
  have aoK : Real.rpow (Real.sqrt τ) (-(n : ℝ)) = Real.rpow τ (-(n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    change (τ ^ (1 / 2 : ℝ)) ^ (-(n : ℝ)) = τ ^ (-(n : ℝ) / 2)
    rw [← Real.rpow_mul H.ai5.le]
    congr 1
    ring
  rw [ijZ H ⟨Z, hZ, rfl⟩, hl,
    vKC E H D hZ]
  simp only [dCH, aoK]
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators Matrix.Norms.Elementwise
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem lx0
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (b₀ : Module.Basis (Fin n) ℝ (G.Horizontal x))
    {Z : G.Horizontal x} {s b : ℝ} (hb : (Z, b) ∈ E.domain)
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) (hlt : s < b)
    (hz : (Z, s) ∈ aFx G E) :
    HasDerivAt (dbV E b₀ Z)
      (2 * s * dbV E b₀ Z s *
        (afA G.wC (E.gamma Z s) +
          ct6 (τ₁ := 0) G x ⟨E.gamma Z s, E.clock Z s hs⟩)) s := by
  obtain ⟨C, e, he, hC⟩ := vKR E b₀ hs hpos hz
  let v : Fin n → G.Horizontal x := fun i => C (b₀ i)
  let A := dSk E v Z
  let J := dbV E b₀ Z
  obtain ⟨B, hA, hdiag⟩ := vK2 v8 jo j5 E v hb hs hpos hlt hz
  have hAt : A s = 1 := by
    ext i j
    change G.e9.q8.inner (E.gamma Z s)
      (fQR E Z s (C (b₀ i)))
      (fQR E Z s (C (b₀ j))) = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [lxZ E hs, hC, hC, he, Matrix.one_apply]
  have jg : (fun r => |LinearMap.det C.toLinearMap| * J r) =ᶠ[𝓝 s]
      (fun r => Real.sqrt (A r).det) := by
    apply Eventually.of_forall
    intro r
    exact (vKO E b₀ C Z r).symm.trans
      (o2y E v Z r)
  let q : (G.slices (T - s ^ 2)).Point := ⟨E.gamma Z s, E.clock Z s hs⟩
  have bg8 : q.val ∈ range (fun z : aFx G E => E.gamma z.1.1 z.1.2) :=
    ⟨⟨(Z, s), hz⟩, rfl⟩
  have m5 := vKU aXQ (E.gamma Z s) e he
  have cqT := jEK x q
    (ih0 jo j5 E q bg8) e he
  have fQS (i : Fin n) : B i i =
      4 * s * (arB G.wC (E.gamma Z s) (e i) (e i) +
        baM G q (azw G T 0 x) (e i) (e i)) := by
    simpa only [v, hC] using hdiag i
  have htrace : B.trace / 2 = 2 * s *
      (afA G.wC (E.gamma Z s) +
        ct6 (τ₁ := 0) G x q) := by
    change (∑ i, B i i) / 2 = _
    simp_rw [fQS]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, m5, ← cqT]
    ring
  have hd := M10.gAt
    (vKQ C) jg hA hAt
  rw [htrace] at hd
  convert hd using 1
  ring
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
  {T : ℝ} {x : G.Point} (E : acB G T x)
  {Z : G.Horizontal x} {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s)
  (H : alT G T (s ^ 2) x E) (hZ : Z ∈ H.carrier)
include hpos hZ in
theorem eQD : H.av4 Z = E.gamma Z s := by
  rw [H.cgc Z hZ, Real.sqrt_sq hpos.le]
noncomputable def doo : zH G T 0 (s ^ 2) x (H.av4 Z) :=
  { E.path Z s hs hpos with
    bhl := by
      rw [eQD E hpos H hZ]
      exact (E.path Z s hs hpos).bhl
    aQy := (E.path Z s hs hpos).aQy.trans
      (eQD E hpos H hZ).symm }
theorem oX6 : ajV (doo E hs hpos H hZ) := by
  have hmin := fh2 E hpos hs
    (eQy E ((H.bAB Z).mp hZ))
  intro p
  let q : zH G T 0 (s ^ 2) x (E.gamma Z s) :=
    { p with
      bhl := (E.path Z s hs hpos).bhl
      aQy := p.aQy.trans (eQD E hpos H hZ) }
  exact hmin q
theorem luk :
    bIY G (doo E hs hpos H hZ)
      (fun t => aQB G (afA G.wC)
        ((doo E hs hpos H hZ).curve t)) =
      bIY G (E.path Z s hs hpos)
        (fun t => aQB G (afA G.wC)
          ((E.path Z s hs hpos).curve t)) := rfl
theorem gzJ : (E.adZ Z s hs hpos).curve s = E.gamma Z s := by
  apply cmx E Z hs hpos
  simpa only [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le] using
    (show s ∈ Icc 0 s from ⟨hpos.le, le_rfl⟩)
include hZ in
theorem oX7
    (hq : G.e9.rW ((E.adZ Z s hs hpos).curve s) = T - s ^ 2) :
    H.ahe Z = ⟨(E.adZ Z s hs hpos).curve s, hq⟩ := by
  apply Subtype.ext
  exact (H.bPn Z hZ).trans
    ((eQD E hpos H hZ).trans
      (gzJ E hs hpos).symm)
theorem vyA
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hz : (Z, s) ∈ aFx G E) :
    aQB G (azw G T 0 x) (H.av4 Z) =
      afA G.wC (H.av4 Z) -
        aQx G T 0 (s ^ 2) x (H.av4 Z) / s ^ 2 +
        bIY G (doo E hs hpos H hZ)
          (fun t => aQB G (afA G.wC)
            ((doo E hs hpos H hZ).curve t)) /
          (2 * s ^ 2 * Real.sqrt (s ^ 2)) := by
  rw [luk]
  have h := vyB v8 jo j5 E hs hpos hz
    (gzJ E hs hpos)
  simpa only [← eQD E hpos H hZ] using h
theorem vyC
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hz : (Z, s) ∈ aFx G E)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal (H.av4 Z)))
    (hb : ∀ i j, G.e9.q8.inner (H.av4 Z) (b i) (b j) =
      if i = j then 1 else 0) :
    dCk (T := T) (τ₁ := 0) G x (H.av4 Z) b =
      aQx G T 0 (s ^ 2) x (H.av4 Z) / s ^ 2 -
        bIY G (doo E hs hpos H hZ)
          (fun t => aQB G (afA G.wC)
            ((doo E hs hpos H hZ).curve t)) /
          (s ^ 2 * Real.sqrt (s ^ 2)) -
        afA G.wC (H.av4 Z) := by
  have h (q : G.Point) (hq : q = E.gamma Z s)
      (b : Module.Basis (Fin n) ℝ (G.Horizontal q))
      (hb : ∀ i j, G.e9.q8.inner q (b i) (b j) =
        if i = j then 1 else 0) :
      dCk (T := T) (τ₁ := 0) G x q b =
        aQx G T 0 (s ^ 2) x q / s ^ 2 -
          bIY G (E.path Z s hs hpos)
            (fun t => aQB G (afA G.wC)
              ((E.path Z s hs hpos).curve t)) / (s ^ 2 * Real.sqrt (s ^ 2)) -
          afA G.wC q := by
    subst q
    exact vyD v8 jo j5 E hs hpos hz
      (gzJ E hs hpos) b hb
  exact h (H.av4 Z) (eQD E hpos H hZ) b hb
theorem vyE
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hz : (Z, s) ∈ aFx G E) :
    ct6 (τ₁ := 0) G x (H.ahe Z) ≤
      (n : ℝ) / (2 * s ^ 2) - afA G.wC (H.av4 Z) -
        bIY G (doo E hs hpos H hZ)
          (fun t => aQB G (afA G.wC)
            ((doo E hs hpos H hZ).curve t)) /
          (2 * s ^ 2 * Real.sqrt (s ^ 2)) := by
  rw [luk]
  have hp := gzJ E hs hpos
  have hq : G.e9.rW ((E.adZ Z s hs hpos).curve s) = T - s ^ 2 := by
    rw [hp]
    exact E.clock Z s hs
  have h := oX5 v8 jo j5 E hs hpos hz hp hq
  rw [← oX7 E hs hpos H hZ hq] at h
  simpa only [hp, ← eQD E hpos H hZ] using h
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem vxk {γ : ℝ → G.Point}
    (Y : ∀ r, G.Horizontal (γ r)) {r s : ℝ} (h : r = s) (hY : Y r = 0) : Y s = 0 := by
  subst s
  exact hY
private theorem gzC (γ : ℝ → G.Point)
    (Y : ∀ r, G.Horizontal (γ r)) (f : G.Point → ℝ) {r s T τ : ℝ} (h : r = s)
    (hr : G.e9.rW (γ r) = T - τ)
    (hs : G.e9.rW (γ s) = T - τ) :
    baM G ⟨γ r, hr⟩ f (Y r) (Y r) =
      baM G ⟨γ s, hs⟩ f (Y s) (Y s) := by
  subst s
  rfl
theorem vxl
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) (hz : (Z, s) ∈ aFx G E)
    (hpoint : (E.adZ Z s hs hpos).curve s = E.gamma Z s)
    (hq : G.e9.rW ((E.adZ Z s hs hpos).curve s) = T - s ^ 2)
    (fPP : ct6 (τ₁ := 0) G x
        ⟨(E.adZ Z s hs hpos).curve s, hq⟩ =
      (n : ℝ) / (2 * s ^ 2) -
        afA G.wC ((E.adZ Z s hs hpos).curve s) -
        bIY G (E.path Z s hs hpos)
          (fun t => aQB G (afA G.wC)
            ((E.path Z s hs hpos).curve t)) / (2 * s ^ 2 * Real.sqrt (s ^ 2)))
    (v w : G.Horizontal ((E.adZ Z s hs hpos).curve s)) :
    arB G.wC ((E.adZ Z s hs hpos).curve s) v w +
      baM G ⟨(E.adZ Z s hs hpos).curve s, hq⟩
        (azw G T 0 x) v w =
      G.e9.q8.inner ((E.adZ Z s hs hpos).curve s) v w /
        (2 * s ^ 2) := by
  classical
  let R := E.adZ Z s hs hpos
  have yT : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hpos.le
  have ltT : G.e9.rW (R.curve (Real.sqrt (s ^ 2))) = T - s ^ 2 := by
    simpa only [yT] using hq
  let q : (G.slices (T - s ^ 2)).Point := ⟨R.curve (Real.sqrt (s ^ 2)), ltT⟩
  have bg8 : q.val ∈ range (fun z : aFx G E => E.gamma z.1.1 z.1.2) := by
    change R.curve (Real.sqrt (s ^ 2)) ∈ _
    rw [yT, show R.curve s = E.gamma Z s from hpoint]
    exact ⟨⟨(Z, s), hz⟩, rfl⟩
  obtain ⟨B, hB, ibP⟩ := vxm jo j5 E q
    bg8
  have hbound (W : ∀ r, G.Horizontal (R.curve r))
      (EW : ahK G R.curve (nU 0 (s ^ 2)) W)
      (hW : W (Real.sqrt 0) = 0) :
      (2 * Real.sqrt (s ^ 2)) * B (W (Real.sqrt (s ^ 2))) (W (Real.sqrt (s ^ 2))) ≤
        ∫ r in Real.sqrt 0..Real.sqrt (s ^ 2), aIn R EW EW r := by
    rw [← hB]
    have h := ltQ v8 jo j5 E hs hpos hz
      hpoint hq EW (vxk W Real.sqrt_zero hW)
    have h' : (2 * s) * baM G ⟨R.curve s, hq⟩
        (azw G T 0 x) (W s) (W s) ≤
        ∫ r in 0..s, aIn R EW EW r := by
      have hm := (le_div_iff₀ (mul_pos zero_lt_two hpos)).mp h
      nlinarith only [hm]
    rw [gzC R.curve W (azw G T 0 x)
      yT ltT hq]
    simpa only [Real.sqrt_zero, yT] using h'
  obtain ⟨P, hP, horth, hbasis⟩ := jEJ R jo j5
  let EP := fun i => Classical.choose (hP i).equation
  let J := fun i => aIn R (bmN (EP i))
    (bmN (EP i))
  have hdiag (i : Fin n) : (∫ r in Real.sqrt 0..Real.sqrt (s ^ 2), J i r) =
      (2 * Real.sqrt (s ^ 2)) * B (P i (Real.sqrt (s ^ 2))) (P i (Real.sqrt (s ^ 2))) := by
    rw [← hB]
    have h : (∫ r in 0..s, J i r) =
        (2 * s) * baM G ⟨R.curve s, hq⟩
          (azw G T 0 x) (P i s) (P i s) :=
      vxn v8 jo j5 E hs hpos hz
        hpoint hq fPP P hP EP horth i
    rw [gzC R.curve (P i) (azw G T 0 x)
      yT ltT hq]
    simpa only [Real.sqrt_zero, yT] using h
  obtain ⟨b, hb⟩ := hbasis (Real.sqrt (s ^ 2))
    (right_mem_Icc.mpr (Real.sqrt_le_sqrt (E.path Z s hs hpos).ad4.le))
  have hpair (i j : Fin n) : arB G.wC q.val (b i) (b j) + B (b i) (b j) =
      G.e9.q8.inner q.val (b i) (b j) / (2 * s ^ 2) := by
    rw [hb i, hb j]
    exact vxo R jo j5 B ibP hbound
      (hP i) (EP i) (EP j) (hdiag i)
  have hall (u z : G.Horizontal q.val) : arB G.wC q.val u z +
      baM G q (azw G T 0 x) u z =
        G.e9.q8.inner q.val u z / (2 * s ^ 2) := by
    rw [hB]
    exact vxg j5 q.val B (2 * s ^ 2) b hpair u z
  have hqs : q = ⟨R.curve s, hq⟩ := Subtype.ext (congrArg R.curve yT)
  rw [hqs] at hall
  exact hall v w
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO}
theorem vwy
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (G : wN n X time I) :
    oXs G := by
  intro T a b x y p ha hp U hU hy _ hf hstart hderiv
  obtain ⟨E, aCz⟩ := iia v8 j5 T a b x y p hp
  let R := d81 p v8 j5 E aCz
  let dR := fun t => aQB G (afA G.wC)
    (p.curve t)
  let K := bIY G p dR
  let C := Real.rpow (a / b) (3 / 2 : ℝ) *
    (afA G.wC (p.curve a) +
      G.e9.q8.inner (p.curve a)
        (p.zP a) (p.zP a))
  let aDF := ∫ t in a..b, Real.sqrt t * (Real.sqrt t - Real.sqrt a) ^ 2 *
    ct5 G p dR t
  obtain ⟨B, hB⟩ := fh7 G y
  have zF := vyw v8 j5 ha hp R
    U hU hy hf hstart hderiv B hB
  refine ⟨C, K, aDF, rfl, rfl, rfl, E, aCz, B, hB, zF.1, zF.2, ?_⟩
  have hs : Real.sqrt b ∈ nU a b :=
    ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩
  have hpoint : R.curve (Real.sqrt b) = y := by
    rw [R.agrees _ hs, Real.sq_sqrt (ha.trans p.ad4).le, p.aQy]
  have hq : G.e9.rW (R.curve (Real.sqrt b)) = T - b := by
    rw [R.ay6 _ hs, Real.sq_sqrt (ha.trans p.ad4).le]
  refine ⟨⟨R.curve (Real.sqrt b), hq⟩, hpoint, ?_⟩
  have h := vyj v8 jo j5 hp R U hU hy hf hq
  rwa [congrArg (afA G.wC) hpoint] at h
end PoincareMT.k6
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1500000
open Set PoincareMT Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.air.alU
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem wve
    {n : ℕ} (hn : 1 ≤ n) {S : Type*} [Qb S]
    [Qc (Qa ℝ (Fin n)) S] [Qe (𝓡 n) ∞ S]
    [CompactSpace S] [Qm S]
    (g : RiemannianMetric n S)
    (f N : S → Qa ℝ (Fin (n + 1)))
    (hf : Qj (𝓡 n) (𝓡 (n + 1)) ∞ f)
    (hN : Qj (𝓡 n) (𝓡 (n + 1)) ∞ N)
    (ajq : ∀ z, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) f z))
    (hunit : ∀ z, ‖N z‖ = 1)
    (hderiv : ∀ z, mfderiv (𝓡 n) (𝓡 (n + 1)) N z =
      mfderiv (𝓡 n) (𝓡 (n + 1)) f z)
    (hinj : Function.Injective f)
    (d7 : ∀ z (v w : Qi (𝓡 n) z),
      g.inner z v w = inner ℝ (mfderiv (𝓡 n) (𝓡 (n + 1)) f z v)
        (mfderiv (𝓡 n) (𝓡 (n + 1)) f z w)) :
    ∃ e : Qk (𝓡 n) (𝓡 n) S (ajl n) ∞,
      (∀ z, (e z : Qa ℝ (Fin (n + 1))) = N z) ∧
      ∀ z (v w : Qi (𝓡 n) z),
        g.inner z v w = (ady n).inner (e z)
          (mfderiv (𝓡 n) (𝓡 n) e z v) (mfderiv (𝓡 n) (𝓡 n) e z w) := by
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨c, hc, _⟩ :=
    Poincare.Geometry.Riemannian.aIX.tn8
      hn f N hf hN ajq hunit hderiv
  have hmem : ∀ z, N z ∈ Metric.sphere (0 : Qa ℝ (Fin (n + 1))) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hunit
  let F : S → ajl n := Set.codRestrict N _ hmem
  have hF : Qj (𝓡 n) (𝓡 n) ∞ F := hN.codRestrict_sphere hmem
  have hFi : Function.Injective F := by
    intro x y hxy
    apply hinj
    have wvf : N x = N y := congrArg Subtype.val hxy
    have hx : f x = c + N x := sub_eq_iff_eq_add.mp (hc x)
    have hy : f y = c + N y := sub_eq_iff_eq_add.mp (hc y)
    exact hx.trans ((congrArg (fun v => c + v) wvf).trans hy.symm)
  have hFs : Function.Surjective F :=
    Poincare.Geometry.Riemannian.aIX.n9e
      hn N hN hunit (fun z => by rw [hderiv z]; exact ajq z)
  have bxg : ∀ z, Function.Injective
      (mfderiv (𝓡 n) (𝓡 (n + 1)) (fun y => (F y : Qa ℝ (Fin (n + 1)))) z) := by
    intro z
    change Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) N z)
    rw [hderiv z]
    exact ajq z
  let e := (Poincare.Geometry.Riemannian.Convexity.n9f
    hF bxg).diffeomorphOfBijective ⟨hFi, hFs⟩
  refine ⟨e, fun _ => rfl, ?_⟩
  intro z v w
  have hd := mfderiv_comp z
    ((contMDiff_coe_sphere (n := n) (m := ∞) (e z)).mdifferentiableAt (by simp))
    (e.contMDiff.mdifferentiable (by simp) z)
  have hdf : (mfderiv (𝓡 n) (𝓡 (n + 1))
      ((↑) : ajl n → Qa ℝ (Fin (n + 1))) (e z)).comp
      (mfderiv (𝓡 n) (𝓡 n) e z) = mfderiv (𝓡 n) (𝓡 (n + 1)) f z := by
    rw [← hd]
    change mfderiv (𝓡 n) (𝓡 (n + 1)) N z = _
    exact hderiv z
  rw [buU, RiemannianMetric.a8E]
  change g.inner z v w = inner ℝ
    (((mfderiv (𝓡 n) (𝓡 (n + 1))
      ((↑) : ajl n → Qa ℝ (Fin (n + 1))) (e z)).comp
      (mfderiv (𝓡 n) (𝓡 n) e z)) v)
    (((mfderiv (𝓡 n) (𝓡 (n + 1))
      ((↑) : ajl n → Qa ℝ (Fin (n + 1))) (e z)).comp
      (mfderiv (𝓡 n) (𝓡 n) e z)) w)
  rw [hdf]
  exact d7 z v w
theorem wvg
    {n : ℕ} (hn : 1 ≤ n) {S : Type*} [MetricSpace S]
    [Qc (Qa ℝ (Fin n)) S] [Qe (𝓡 n) ∞ S]
    [CompactSpace S] [Qm S]
    (g : RiemannianMetric n S)
    (hdiam : ∀ x y : S, dist x y ≤ 2)
    (hangle : ∀ x y : S,
      g.edist x y = ENNReal.ofReal (Real.arccos (1 - dist x y ^ 2 / 2)))
    (f N : S → Qa ℝ (Fin (n + 1)))
    (hf : Qj (𝓡 n) (𝓡 (n + 1)) ∞ f)
    (hN : Qj (𝓡 n) (𝓡 (n + 1)) ∞ N)
    (ajq : ∀ z, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) f z))
    (hunit : ∀ z, ‖N z‖ = 1)
    (hderiv : ∀ z, mfderiv (𝓡 n) (𝓡 (n + 1)) N z =
      mfderiv (𝓡 n) (𝓡 (n + 1)) f z)
    (hinj : Function.Injective f)
    (d7 : ∀ z (v w : Qi (𝓡 n) z),
      g.inner z v w = inner ℝ (mfderiv (𝓡 n) (𝓡 (n + 1)) f z v)
        (mfderiv (𝓡 n) (𝓡 (n + 1)) f z w)) :
    Nonempty (S ≃ᵢ ajl n) := by
  obtain ⟨e, _, hinner⟩ := wve
    hn g f N hf hN ajq hunit hderiv hinj d7
  have he : Isometry e := by
    apply Isometry.of_dist_eq
    intro x y
    have h := g.cN0 (ady n) e hinner x y
    rw [hangle, cGd hn] at h
    have ha := congrArg ENNReal.toReal h
    simp only [ENNReal.toReal_ofReal (Real.arccos_nonneg _)] at ha
    have htwo : dist (e x) (e y) ≤ 2 := by
      have hx : ‖(e x : Qa ℝ (Fin (n + 1)))‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using (e x).property
      have hy : ‖(e y : Qa ℝ (Fin (n + 1)))‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using (e y).property
      simpa only [Subtype.dist_eq, hx, hy, show (1 : ℝ) + 1 = 2 by norm_num] using
        dist_le_norm_add_norm                                       (e x : Qa ℝ (Fin (n + 1)))
          (e y : Qa ℝ (Fin (n + 1)))
    have hcos := congrArg Real.cos ha
    rw [Real.cos_arccos (by nlinarith [hdiam x y, dist_nonneg (x := x) (y := y)])
      (by nlinarith [sq_nonneg (dist x y)]),
      Real.cos_arccos (by nlinarith [dist_nonneg (x := e x) (y := e y)])
        (by nlinarith [sq_nonneg (dist (e x) (e y))])] at hcos
    nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := e x) (y := e y)]
  exact ⟨{ toEquiv := e.toEquiv, isometry_toFun := he }⟩
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
open Poincare.air.alU
theorem wu2
    {m n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    (g : RiemannianMetric m M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    (p : M) (hn : 1 ≤ n) :
    letI := g.toMetricSpace
    let hc := g.a4u D hcomplete hsec p
    ∀ (hcover : ∀ x : at4 p hc,
      ∃ (d : ar7 hc n) (z : d.Level), (d.aRo z).1 = x),
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    ∀ (f N : at4 p hc → EuclideanSpace ℝ (Fin (n + 1))),
      ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ f → ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ N →
      (∀ z, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) f z)) →
      (∀ z, ‖N z‖ = 1) →
      (∀ z, mfderiv (𝓡 n) (𝓡 (n + 1)) N z = mfderiv (𝓡 n) (𝓡 (n + 1)) f z) →
      (∀ x y, dist x y ≤ dist (f x) (f y)) →
      (∀ z (v w : TangentSpace (𝓡 n) z), (btO hcover).inner z v w =
        inner ℝ (mfderiv (𝓡 n) (𝓡 (n + 1)) f z v)
          (mfderiv (𝓡 n) (𝓡 (n + 1)) f z w)) →
      Nonempty (a3f p hc ≃ᵢ ajl n) := by
  let := g.toMetricSpace
  let := g.a0j hcomplete
  let hc := g.a4u D hcomplete hsec p
  dsimp only
  intro hcover
  let := aZX hc n hcover
  let := a4t hc n hcover
  intro f N hf hN ajq hunit hderiv hsep d7
  letI : PathConnectedSpace (at4 p hc) :=
    g.pjS D hcomplete hsec p hn
      (aZX hc n hcover)
  have hinj : Function.Injective f := by
    intro x y hxy
    apply dist_eq_zero.mp
    exact le_antisymm (by simpa only [hxy, dist_self] using hsep x y) dist_nonneg
  obtain ⟨e⟩ := wvg hn
    (btO hcover) (fun x y => jMh x y)
    (g.wsC D hcomplete hsec p hn hcover)
    f N hf hN ajq hunit hderiv hinj d7
  exact ⟨(lIr hc).trans e⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter PoincareMT Manifold
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
theorem pkW
    {n : ℕ} {Q : Type*} [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q] [IsManifold (𝓡 n) ∞ Q]
    (g : RiemannianMetric n Q) (u : Q → ℝ)
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hH : ∀ x v w, g.abj.k8 u x v w = g.inner x v w)
    (hQ : ∀ x, g.abj.aiZ u x = 2 * u x)
    (V : TopologicalSpace.Opens Q) :
    let gV := g.atF Subtype.val
      (Poincare.auM (𝓡 n) V)
    let uV := fun x : V => u x
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ uV ∧
      (∀ x v w, gV.abj.k8 uV x v w = gV.inner x v w) ∧
      ∀ x, gV.abj.aiZ uV x = 2 * uV x := by
  let e : V → Q := Subtype.val
  let he := Poincare.auM (𝓡 n) V
  let gV := g.atF e he
  have hinv (x : V) : (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible :=
    ⟨(he x).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have d7 (x : V) (v w : TangentSpace (𝓡 n) x) :
      gV.inner x v w = g.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) := rfl
  refine ⟨hu.comp he.contMDiff, ?_, ?_⟩
  · intro x v w
    have hh := gV.abj.cx3 g.abj
      (he.contMDiff x) (.of_forall hinv) (.of_forall d7) (hu (e x)) v w
    rw [hH] at hh
    exact hh.trans (d7 x v w).symm
  · intro x
    exact (gV.abj.wwg g.abj
      (he.mdifferentiable (by simp) x) (hinv x) (d7 x)
      (hu.mdifferentiable (by simp) (e x))).trans (hQ (e x))
end PoincareMT.RiemannianMetric
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] [ProperSpace X] {p : X}
    (hc : ap7 p) {n : ℕ}
    (hne : Nonempty (aLt p hc))
    (hcover : ∀ z : at4 p hc,
      ∃ (d : ar7 hc n) (x : d.Level), (d.aRo x).1 = z)
    {Q : Type*} [Qb Q]
    [Qc (Qa ℝ (Fin (n + 1))) Q] [Qe (𝓡 (n + 1)) ∞ Q]
    (f : Q → aLt p hc) (hf : Topology.IsOpenEmbedding f)
    (hunit : {a : aLt p hc | alk hc a.val = 1} ⊆ range f)
    (V : TopologicalSpace.Opens Q)
    (hKV : f ⁻¹' {a : aLt p hc | alk hc a.val = 1} ⊆ V)
def eaF (z : at4 p hc) : V :=
  ⟨c2j hc f hunit z, hKV (by
    change alk hc (f (c2j hc f hunit z)).val = 1
    rw [fTR hc f hunit]
    exact z.property)⟩
omit [ProperSpace X] in
@[simp] theorem ae7g (z : at4 p hc) :
    (eaF hc f hunit V hKV z).val = c2j hc f hunit z := rfl
include hf in
theorem pkV :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ f →
      ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (eaF hc f hunit V hKV) ∧
      (∀ z, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1))
        (eaF hc f hunit V hKV) z)) ∧
      IsCompact (range (eaF hc f hunit V hKV)) ∧
      ∀ z, c2h hc
        (f (eaF hc f hunit V hKV z)) = 1 / 2 := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  intro hlocal
  obtain ⟨hb, hdb⟩ := wwh
    (hne := hne) (hcover := hcover) hc f hunit hf hlocal
  let b := eaF hc f hunit V hKV
  have hs : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ b := by
    intro z
    exact (ContMDiffAt.subtypeVal_comp_iff V b z).mp (hb z)
  refine ⟨hs, ?_, isCompact_range hs.continuous, ?_⟩
  · intro z v w hvw
    apply hdb z
    have hd := mfderiv_comp z
      ((Poincare.auM (𝓡 (n + 1)) V).mdifferentiable
        (by simp) (b z))
      (hs.mdifferentiable (by simp) z)
    have h := congrArg (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1))
      (Subtype.val : V → Q) (b z)) hvw
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hd] at h
    exact h
  · intro z
    change c2h hc (f (c2j hc f hunit z)) = 1 / 2
    rw [fTR hc f hunit]
    dsimp [c2h, b1Z]
    rw [z.property]
    norm_num
end Poincare.air.alU
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxHeartbeats 800000
open Set Filter TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.apL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
  {S : akq 3 M} (G : apL S) {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
  (B : G.dGs L)
theorem zeu
    (hP : byO.{u})
    (hD : S.connection.adt) (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (hcomplete : mC (L.m4.metric 0)) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu B.a65 (⊤ : Opens L.f9.carrier)
      (fun x _ => RiemannianMetric.awM B.f2g x) 2 0
    letI := alx B.a65 (⊤ : Opens L.f9.carrier)
      (fun x _ => RiemannianMetric.awM B.f2g x) 2 0
    let h := RiemannianMetric.arI B.a65
      (⊤ : Opens L.f9.carrier)
      (fun x _ => RiemannianMetric.awM B.f2g x) 0
      (L.m4.metric 0)
    let base : RiemannianMetric.aty B.potential :=
      ⟨⟨L.base, mem_univ _⟩, B.qio⟩
    ConnectedSpace (RiemannianMetric.aty B.potential) ∧
      CompactSpace (RiemannianMetric.aty B.potential) ∧ mC h ∧
      (∀ y, h.abj.aF y = 1) ∧
      ∃ e : (RiemannianMetric.aty B.potential × ℝ)
          ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ L.f9.carrier,
        (∀ z, B.potential (e z) = z.2) ∧
        (∀ (z : RiemannianMetric.aty B.potential × ℝ)
          (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
          (L.m4.metric 0).inner (e z)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
            h.inner z.1 v.1 w.1 + v.2 * w.2) ∧
        e (base, 0) = L.base ∧ Nonempty (G.fqi L B h e base) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens L.f9.carrier)) =>
    RiemannianMetric.awM B.f2g x
  let := ahu B.a65
    (⊤ : Opens L.f9.carrier) hreg 2 0
  let := alx B.a65
    (⊤ : Opens L.f9.carrier) hreg 2 0
  let : ConnectedSpace L.f9.carrier :=
    connectedSpace_iff_univ.mpr L.f9.connected
  let h := RiemannianMetric.arI B.a65
    (⊤ : Opens L.f9.carrier) hreg 0 (L.m4.metric 0)
  let base : RiemannianMetric.aty B.potential :=
    ⟨⟨L.base, mem_univ _⟩, B.qio⟩
  have hR (x : L.f9.carrier) : (L.m4.connection 0).aF x = 1 := by
    simpa only [sub_zero, div_one] using
      G.qim L hP p alQ hcomplete
        0 (by norm_num) x
  obtain ⟨_, hconn, hcompact, hc, hscalar⟩ :=
    RiemannianMetric.zfq hcomplete
      B.a65 B.f2g B.qip hR
  let : CompactSpace (RiemannianMetric.aty B.potential) := hcompact
  obtain ⟨_, _, _, Φ, e, hzero, _, _, he, aoS, ad7, _, _⟩ :=
    RiemannianMetric.g97 hcomplete
      B.a65 B.f2g B.qip
  have c3E : e (base, 0) = L.base := by
    rw [he, hzero]
    rfl
  exact ⟨hconn, hcompact, hc, hscalar, e, aoS, ad7, c3E,
    G.zfr L B hD p alQ h e aoS ad7 base c3E⟩
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
private theorem xHs
    {F : kW.{u}} {base Q : ℝ} {U : Set (F.slice base).carrier}
    (e : rJ F (F.slice base) base Q (Icc 0 0) U)
    (agZ : ∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y)
    (kS : ∃ hT : base + 0 / Q ∈ F.lG,
      ∀ [Nonempty (F.slice (base + 0 / Q)).carrier],
        ∃ i : Fin (F.event (base + 0 / Q) hT).w6,
          (e.forward 0 ⟨le_rfl, le_rfl⟩ '' U ∩
            ((F.event (base + 0 / Q) hT).caps i).carrier).Nonempty) :
    ∃ hT : base ∈ F.lG, ∀ [Nonempty (F.slice base).carrier],
      ∃ i : Fin (F.event base hT).w6,
        ∃ y ∈ U, y ∈ ((F.event base hT).caps i).carrier := by
  let cnC (p : (t : ℝ) × (U → (F.slice t).carrier)) : Prop :=
    ∃ hT : p.1 ∈ F.lG, ∀ [Nonempty (F.slice p.1).carrier],
      ∃ i : Fin (F.event p.1 hT).w6,
        (range p.2 ∩ ((F.event p.1 hT).caps i).carrier).Nonempty
  have hsource : cnC ⟨base + 0 / Q,
      fun z : U => e.forward 0 ⟨le_rfl, le_rfl⟩ z.1⟩ := by
    obtain ⟨hT, kS⟩ := kS
    refine ⟨hT, ?_⟩
    intro hn
    obtain ⟨i, z, ⟨y, hy, rfl⟩, hz⟩ := kS
    exact ⟨i, _, ⟨⟨y, hy⟩, rfl⟩, hz⟩
  have hmap : (⟨base + 0 / Q, fun z : U => e.forward 0 ⟨le_rfl, le_rfl⟩ z.1⟩ :
      (t : ℝ) × (U → (F.slice t).carrier)) = ⟨base, fun z : U => z.1⟩ := by
    apply Sigma.ext (by simp)
    apply Function.hfunext rfl
    intro z w hzw
    cases hzw
    exact agZ _ z.1 z.2
  have htarget : cnC ⟨base, fun z : U => z.1⟩ :=
    (congrArg cnC hmap).mp hsource
  obtain ⟨hT, htarget⟩ := htarget
  refine ⟨hT, ?_⟩
  intro hn
  obtain ⟨i, z, ⟨y, rfl⟩, hz⟩ := htarget
  exact ⟨i, y.1, y.2, hz⟩
theorem pF2
    (P : aBn.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (hp : S.avL p)
    {aXv : ℝ} (cnI : 0 < aXv)
    (pointwise : ∀ theta : ℝ, theta < 1 → ∀ v ∈ Icc 0 theta,
      ∀ z : cZ,
      ∃ A0 adu aUR Q0 : ℝ, ∃ V : Set cZ,
        0 < A0 ∧ 0 < adu ∧ 0 < aUR ∧ 0 < Q0 ∧ IsOpen V ∧ z ∈ V ∧
        ∀ A : ℝ, A0 ≤ A → ∀ eta : ℝ, 0 < eta → eta ≤ adu →
        ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
          ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
          ∀ (F : kW.{u}) (O : adG F),
            O.H ≤ wO (p.i + 1) →
          ∀ prior : apF p F O,
            ayj F → ai7 F →
            aJk p F O nO cutoff →
            (∀ b ∈ abg O ∩ aOG p,
              F.parameters.delta b ≤ cutoff) →
          ∀ (t : ℝ) (hT : t ∈ F.lG),
          ∀ [Nonempty (F.slice t).carrier], ∀ (i : Fin (F.event t hT).w6)
            (J : Set ℝ)
            (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
              ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
            (initial : asT F t hT i A),
            atT F
              (O.aUS prior.alW).anT A eta e initial.chart →
          ∀ hzero : (0 : ℝ) ∈ J,
            (∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
              HEq (e.forward 0 hzero y) y) →
            0 < F.parameters.h t →
          ∀ (s : ℝ) (hs : s ∈ J), s ∈ Icc 0 theta → Icc 0 s ⊆ J →
            |s - v| < aUR → ∀ z' ∈ V,
            let base := t + s / ((F.parameters.h t)⁻¹ ^ 2)
            let x := e.forward s hs (initial.chart z')
            let Q := (F.connection base).aF x
            base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
            apl F (abg O ∩ Iio base) nO →
            Q * (base - t) ∈ Icc 0 1 →
            ajR F base x S.setup.epsilon S.setup.C) :
    ∃ Q0 tau K : ℝ, 0 < Q0 ∧ 0 < tau ∧ tau ≤ 1 ∧ 0 < K ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
        ∀ _prior : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          (∀ b ∈ abg O ∩ aOG p,
            F.parameters.delta b ≤ cutoff) →
        ∀ (W : al9 F) (H : apc W)
          {base Q : ℝ} (ht : base ∈ H.generalized.interval),
          base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
          apl F (abg O ∩ Iio base) nO →
        ∀ x : (H.generalized.slice base).carrier,
          H.generalized.scalar ⟨base, x⟩ = Q →
          ¬ ajR F base (H.history.forward base ht x)
            F.parameters.epsilon F.parameters.C →
          ∃ e : rJ F (F.slice base) base Q (Icc (-tau) 0)
              ((F.metric base).ball (H.history.forward base ht x) (aXv / Real.sqrt Q)),
            (∀ hs y,
              y ∈ (F.metric base).ball (H.history.forward base ht x) (aXv / Real.sqrt Q) →
                HEq (e.forward 0 hs y) y) ∧
            ∀ s hs y,
              y ∈ (F.metric base).ball (H.history.forward base ht x) (aXv / Real.sqrt Q) →
                (F.connection (base + s / Q)).iQ
                  (e.forward s hs y) ≤ K * Q := by
  obtain ⟨iwY, fnu, K, lZH, fX4, jUo, hK, search⟩ :=
    xFK P S B cnI
  obtain ⟨ivx, xHt, fXh, xHu, _htauPositiveOne, positive⟩ :=
    xCN P S B p hp cnI pointwise
  obtain ⟨ivy, _hQzero, zero⟩ :=
    pGK S p hp cnI pointwise
  let tau := min fnu xHt
  have kB : 0 < tau := lt_min fX4 xHu
  refine ⟨max iwY (max ivx ivy), tau, K,
    lZH.trans_le (le_max_left _ _), kB,
    (min_le_left _ _).trans jUo, hK, ?_⟩
  intro nO aqL akr
  obtain ⟨ivz, lWV, cCo, lWW⟩ :=
    positive nO aqL akr
  obtain ⟨ivA, lWX, _hdeltaZeroLast, lW0⟩ := zero nO aqL akr
  let cutoff := min ivz (min ivA (B.delta S.setup.n5 S.constants))
  have fXi : cutoff ≤ ivz := min_le_left _ _
  have ivB : cutoff ≤ ivA := (min_le_right _ _).trans (min_le_left _ _)
  have lW1 : cutoff ≤ B.delta S.setup.n5 S.constants :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cutoff, lt_min lWV (lt_min lWX (B.avI _ _)),
    fXi.trans cCo, ?_⟩
  intro F O hH prior aGd ab5 next overlap W H base Q ht hBase aAE
    aN1 auz x jg aKA
  have xHv : iwY ≤ Q := (le_max_left _ _).trans aAE
  have jTt : ivx ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans aAE)
  have lW2 : ivy ≤ Q :=
    (le_max_right _ _).trans ((le_max_right _ _).trans aAE)
  have awR : F.n5 = S.setup.n5 := by
    rw [prior.alW, hp.ayk]
  have hepsilon : F.parameters.epsilon = S.setup.epsilon := by
    rw [prior.aaX, hp.ayk]
  have hC : F.parameters.C = S.setup.C := by rw [prior.C_eq, hp.ayk]
  have analytic : ∀ b ∈ abg O ∩
      Ico (wO (p.i - 1)) O.H,
      F.parameters.delta b ≤ B.delta S.setup.n5 S.constants := by
    intro b hb
    exact (overlap b ⟨hb.1, hb.2.1, hb.2.2.trans_le hH⟩).trans lW1
  have alternatives := search tau kB (min_le_left _ _) p F O awR
    prior.aZ0 hepsilon hC W H ht hBase xHv aN1 ab5
    auz analytic x jg
  rcases alternatives with atN | ⟨a, ha, e, agZ, hT, hcap⟩
  · exact atN
  · exfalso
    apply aKA
    by_cases abH : a < 0
    · let : Nonempty (F.slice (base + a / Q)).carrier :=
        ⟨e.forward a ⟨le_rfl, ha.2⟩ (H.history.forward base ht x)⟩
      obtain ⟨i, y, ⟨contact, kS, rfl⟩, bqO⟩ := hcap
      exact lWW F O hH prior aGd ab5 (next.bwg fXi)
        (fun b hb => (overlap b hb).trans fXi) W H ht hBase jTt
        aN1 auz ⟨(neg_le_neg (min_le_right _ _)).trans ha.1, abH⟩
        x jg e agZ hT i contact kS bqO
    · have jUw : a = 0 := le_antisymm ha.2 (le_of_not_gt abH)
      subst a
      obtain ⟨xHw, contact⟩ :=
        xHs e agZ ⟨hT, hcap⟩
      let : Nonempty (F.slice base).carrier := ⟨H.history.forward base ht x⟩
      obtain ⟨i, y, hy, bqO⟩ := contact
      exact lW0 F O hH prior aGd ab5 (next.bwg ivB)
        (fun b hb => (overlap b hb).trans ivB) W H ht hBase lW2
        aN1 auz x jg xHw i y hy bqO
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {g0 : k5}
  {K : agd} {I : aPV K g}
theorem xEs
    (R : aCQ g0 I) {y : M}
    (hy : y ∈ I.b9.region (-I.b9.epsilon⁻¹) 0) :
    ENNReal.ofReal (I.b9.scale / 2 * |(I.b9.dD y).2|) ≤
      R.metric.edist R.tip (R.collapse y) := by
  by_contra hnot
  have hd := lt_of_not_ge hnot
  have hball : R.tip ∈ R.metric.ball (R.collapse y)
      (I.b9.scale / 2 * |(I.b9.dD y).2|) := by
    let : Bundle.RiemannianBundle (Qi (𝓡 3) : R.output.carrier → Type _) :=
      ⟨R.metric.toRiemannianMetric⟩
    change R.metric.edist (R.collapse y) R.tip < _
    change Manifold.riemannianEDist (𝓡 3) (R.collapse y) R.tip < _
    rw [Manifold.riemannianEDist_comm]
    exact hd
  obtain ⟨p, hp0, hp1, hp, uj, _⟩ :=
    R.metric.cY5 (R.collapse y) R.tip hball
  exact not_lt_of_ge (xDL R hy p hp hp0 hp1) uj
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xFj
    {F : kW.{u}} {T left : ℝ} (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6)
    (old : bPS F T hT i)
    {U V : Set (F.event T hT).terminal.carrier}
    (D : rJ F (F.event T hT).terminal T
      (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) (Icc left (-1 / 2)) U)
    (hleft : left ≤ -1 / 2) (hV : IsOpen V) (hne : V.Nonempty) (hVU : V ⊆ U)
    (abH : V ⊆ ((F.event T hT).vP i).b9.region
      (-((F.event T hT).vP i).b9.epsilon⁻¹) 0)
    (hagree : ∀ s (hs : s ∈ Icc left (-1 / 2)) (hs' : s ∈ Ioo (-1 : ℝ) 0),
      ∀ x ∈ U, D.forward s hs x = old.cylinder.forward s hs' x) :
    ∃ E : rJ F (F.event T hT).terminal T
        (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) (Icc left 0) V,
      (∀ s (hs : s ∈ Icc left (-1 / 2)) (hs' : s ∈ Icc left 0),
        ∀ x ∈ V, E.forward s hs' x = D.forward s hs x) ∧
      (∀ s (hs : s ∈ Ioo (-1 : ℝ) 0) (hs' : s ∈ Icc left 0),
        ∀ x ∈ V, E.forward s hs' x = old.cylinder.forward s hs x) ∧
      ∀ hs x, HEq (E.forward 0 hs x)
        ((F.event T hT).abT.map ((F.event T hT).aaA.inverse x)) := by
  obtain ⟨top, pLw, xHl⟩ :=
    xy0 hT i old V hV abH
  have xHm : Icc (-1 / 2 : ℝ) 0 ⊆ Ioc (-1 : ℝ) 0 := by
    intro s hs
    exact ⟨lt_of_lt_of_le (by norm_num) hs.1, hs.2⟩
  let past := D.restrict Subset.rfl ordConnected_Icc hVU
  let future := top.restrict xHm ordConnected_Icc (Subset.refl V)
  have hjoin : ∀ x ∈ V, past.forward (-1 / 2) ⟨hleft, le_rfl⟩ x =
      future.forward (-1 / 2) (by norm_num) x := by
    intro x hx
    change D.forward (-1 / 2) _ x = top.forward (-1 / 2) _ x
    rw [hagree (-1 / 2) _ (by norm_num) x (hVU hx)]
    exact (pLw (-1 / 2) (by norm_num) _ x).symm
  obtain ⟨E, aMu, aya⟩ := pII
    past future hleft (by norm_num) hV hne hjoin
  refine ⟨E, ?_, ?_, ?_⟩
  · intro s hs hs' x hx
    exact aya s hs hs' x hx
  · intro s hs hs' x hx
    by_cases kF : s ≤ -1 / 2
    · exact (aya s ⟨hs'.1, kF⟩ hs' x hx).trans
        (hagree s ⟨hs'.1, kF⟩ hs x (hVU hx))
    · have ht : s ∈ Icc (-1 / 2 : ℝ) 0 := ⟨(lt_of_not_ge kF).le, hs.2.le⟩
      exact (aMu s ht hs' x).trans (pLw s hs _ x)
  · intro hs x
    exact (heq_of_eq (aMu 0 (by norm_num) hs x)).trans (xHl _ x)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
open Proofs.wI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xym
    {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6}
    {S : anL F.n5} {A eta Lambda : ℝ}
    {J : Set ℝ} {V : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J V)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (hzero : (0 : ℝ) ∈ J) (hbase : ∀ y ∈ V, HEq (e.forward 0 hzero y) y)
    (jh : 0 < eta) (auU : eta ≤ 1 / 1000) (aA9 : 0 < Lambda)
    (aed : 1 ≤ (1 - ((F.event t hT).vP i).b9.epsilon) * Lambda ^ 2)
    {U : Set cZ} (hU : IsOpen U)
    (hsource : U ⊆ F.n5.metric.ball 0 A)
    (kO : ∀ x ∈ U, initial.chart x ∉ ((F.event t hT).caps i).carrier)
    {x : cZ} (hx : x ∈ U) (w : Qi (𝓡 3) x) :
    |mvfderiv (𝓡 3) (fun z => (((F.event t hT).vP i).b9.dD
      (a0Y initial z)).2) x w| ≤
        ((101 / 100 : ℝ) * Lambda) * F.n5.metric.cV x w := by
  let old := ((F.event t hT).vP i).b9
  let f := a0Y initial
  let height : (F.event t hT).terminal.carrier → ℝ := fun y => (old.dD y).2
  have hh : 0 < F.parameters.h t := (F.event t hT).chg i ▸ old.iO
  let gQ : RiemannianMetric 3 (F.slice t).carrier :=
    M13.ado (F.metric t) ((F.parameters.h t)⁻¹ ^ 2)
    (sq_pos_of_pos (inv_pos.mpr hh))
  have himage : initial.chart '' F.n5.metric.ball 0 A = V :=
    comparison.choose_spec.2.2.2.1
  have hV : IsOpen V := himage ▸ (aVT initial).open_target
  have hxV : initial.chart x ∈ V := himage ▸ mem_image_of_mem initial.chart (hsource hx)
  have hcoeff : a6Z e initial.chart 0 hzero x w w =
      gQ.inner (initial.chart x) (mfderiv (𝓡 3) (𝓡 3) initial.chart x w)
        (mfderiv (𝓡 3) (𝓡 3) initial.chart x w) := by
    rw [ect,
      fXA hV e hzero hbase hxV]
    rfl
  have j4 := (fXB e initial.chart comparison jh
    0 hzero (hsource hx) w).2
  have oq : S.metric 0 = F.n5.metric := S.base.aPW
  rw [oq, hcoeff] at j4
  have hnonneg : 0 ≤ F.n5.metric.inner x w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (F.n5.metric.pos x w hw).le
  have hnorm : gQ.cV (initial.chart x)
      (mfderiv (𝓡 3) (𝓡 3) initial.chart x w) ≤
        (101 / 100 : ℝ) * F.n5.metric.cV x w := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
    rw [RiemannianMetric.cV, mul_pow, Real.sq_sqrt hnonneg]
    exact j4.trans (mul_le_mul_of_nonneg_right
      (by norm_num; linarith only [auU]) hnonneg)
  change RiemannianMetric.cV
    (M13.ado (F.metric t) ((F.parameters.h t)⁻¹ ^ 2)
      (sq_pos_of_pos (inv_pos.mpr hh))) _ _ ≤ _ at hnorm
  rw [M13.dkM, Real.sqrt_sq (inv_pos.mpr hh).le] at hnorm
  have aar : (F.metric t).cV (initial.chart x)
      (mfderiv (𝓡 3) (𝓡 3) initial.chart x w) ≤
        F.parameters.h t * ((101 / 100 : ℝ) * F.n5.metric.cV x w) := by
    calc
      _ = F.parameters.h t * ((F.parameters.h t)⁻¹ *
          (F.metric t).cV (initial.chart x)
            (mfderiv (𝓡 3) (𝓡 3) initial.chart x w)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm hh.le
  obtain ⟨hf, _, abH⟩ := lYa initial hsource kO
  have hy := abH hx
  have cmI := (hf x hx).contMDiffAt (hU.mem_nhds hx)
  have ju : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ height (f x) :=
    ((old.afX (f x) hy.1).contMDiffAt
      (old.rO.mem_nhds hy.1)).snd
  have hchain : mvfderiv (𝓡 3) (fun z => height (f z)) x w =
      mvfderiv (𝓡 3) height (f x) (mfderiv (𝓡 3) (𝓡 3) f x w) := by
    change mvfderiv (𝓡 3) (height ∘ f) x w = _
    rw [mvfderiv_comp x (ju.mdifferentiableAt (by simp))
      (cmI.mdifferentiableAt (by simp))]
    rfl
  have aIm := old.es4 hy.1 (mfderiv (𝓡 3) (𝓡 3) f x w)
  have d7 := congrArg Real.sqrt (xyn
    initial hU hsource kO hx w w)
  change (F.event t hT).ani.cV (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x w) =
    (F.metric t).cV (initial.chart x)
      (mfderiv (𝓡 3) (𝓡 3) initial.chart x w) at d7
  rw [d7, (F.event t hT).chg i] at aIm
  have abK : Real.sqrt (1 - old.epsilon) *
      |mvfderiv (𝓡 3) height (f x) (mfderiv (𝓡 3) (𝓡 3) f x w)| ≤
        (101 / 100 : ℝ) * F.n5.metric.cV x w := by
    apply (mul_le_mul_iff_right₀ hh).mp
    simpa only [mul_assoc] using aIm.trans aar
  have xg : 1 ≤ Lambda * Real.sqrt (1 - old.epsilon) := by
    have aek : 1 ≤ (Lambda * Real.sqrt (1 - old.epsilon)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith only [old.aiJ])]
      nlinarith only [aed]
    nlinarith only [aek, mul_nonneg aA9.le (Real.sqrt_nonneg (1 - old.epsilon))]
  change |mvfderiv (𝓡 3) (fun z => height (f z)) x w| ≤ _
  rw [hchain]
  calc
    _ ≤ (Lambda * Real.sqrt (1 - old.epsilon)) *
        |mvfderiv (𝓡 3) height (f x) (mfderiv (𝓡 3) (𝓡 3) f x w)| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right xg (abs_nonneg _)
    _ = Lambda * (Real.sqrt (1 - old.epsilon) *
        |mvfderiv (𝓡 3) height (f x) (mfderiv (𝓡 3) (𝓡 3) f x w)|) := by ring
    _ ≤ Lambda * ((101 / 100 : ℝ) * F.n5.metric.cV x w) :=
      mul_le_mul_of_nonneg_left abK aA9.le
    _ = _ := by ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.je
open Poincare.Geometry.Riemannian.akh
variable {g0 : k5} {G : anL g0}
  {atlas : a4w} {v gamma : ℝ} {z : cZ}
  (N : a6W atlas G v gamma z
    (Icc (-v * (G.connection v).aF z) 0))
  (cQ : gamma ≤ 1 / 1200)
  (hdisjoint : Disjoint N.patch.carrier
    {y | g0.metric.edist 0 y ≤ ENNReal.ofReal (g0.s9.radius + 4)})
  (tO : v * (G.connection v).aF z < 1 + gamma)
include cQ hdisjoint tO
theorem xFA
    (q r : aZ) {a : ℝ} (ha : a ∈ Ioo (-gamma⁻¹) gamma⁻¹) :
    ∃ p : ℝ → cZ,
      p 0 = N.patch.coordinate (q, a) ∧ p 1 = N.patch.coordinate (r, a) ∧
      Qh 𝓘(ℝ, ℝ) (𝓡 3) 1 p (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ s : aZ, p t = N.patch.coordinate (s, a)) ∧
      g0.metric.pathELength p 0 1 < ENNReal.ofReal ((51 / 50 : ℝ) * 6) := by
  let f : aZ → cZ := fun s => N.patch.coordinate (s, a)
  have dw4 (s : aZ) :
      ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ N.patch.coordinate (s, a) :=
    N.patch.av5.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, ha⟩)
  have hf : Qj (𝓡 2) (𝓡 3) 1 f := by
    intro s
    exact ((dw4 s).comp s
      (contMDiffAt_id.prodMk contMDiffAt_const)).of_le (by simp)
  have hd (s : aZ) (w : Qi (𝓡 2) s) :
      mfderiv (𝓡 2) (𝓡 3) f s w =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.patch.coordinate (s, a) (w, 0) := by
    dsimp only [TangentSpace] at w ⊢
    change mfderiv (𝓡 2) (𝓡 3)
      (N.patch.coordinate ∘ fun s : aZ => (s, a)) s w = _
    have h := mfderiv_comp_apply s ((dw4 s).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const) w
    simp only [id_eq, mfderiv_prod_left] at h
    exact h
  let C : ℝ := (51 / 50 : ℝ) * Real.sqrt 2
  have hC : 0 < C := by dsimp only [C]; positivity
  have oM (s : aZ) (w : Qi (𝓡 2) s) :
      g0.metric.cV (f s) (mfderiv (𝓡 2) (𝓡 3) f s w) ≤
        C * (ady 2).cV s w := by
    have hb := pIP N cQ hdisjoint tO
      (s, a) ha (w, 0)
    have hi : g0.metric.inner (f s) (mfderiv (𝓡 2) (𝓡 3) f s w)
        (mfderiv (𝓡 2) (𝓡 3) f s w) ≤
        C ^ 2 * (ady 2).inner s w w := by
      rw [hd]
      dsimp only [C]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simpa only [oP, ada,
        buU, RiemannianMetric.a8E,
        sub_zero, mul_one, zero_mul, add_zero, mul_assoc, f] using hb
    change Real.sqrt _ ≤ C * Real.sqrt _
    exact (Real.sqrt_le_sqrt hi).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le])
  have hdist : (ady 2).edist q r < ENNReal.ofReal (4 : ℝ) := by
    rw [cGd (by norm_num)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    exact (Real.arccos_le_pi _).trans_lt Real.pi_lt_four
  obtain ⟨p, hp0, hp1, hp, uj⟩ := M13.eJL _ hdist
  refine ⟨f ∘ p, ?_, ?_, hf.comp_contMDiffOn hp, ?_, ?_⟩
  · simp only [Function.comp_apply, hp0, f]
  · simp only [Function.comp_apply, hp1, f]
  · intro t _
    exact ⟨p t, rfl⟩
  have hlen := (ady 2).ir8
    g0.metric f (U := univ) (fun s _ => hf s) hC.le
    (fun s _ w => oM s w) p 0 1 hp (fun _ _ => mem_univ _)
  apply hlen.trans_lt
  calc
    _ < ENNReal.ofReal C * ENNReal.ofReal (4 : ℝ) :=
      ENNReal.mul_lt_mul_right (ne_of_gt (ENNReal.ofReal_pos.mpr hC))
        ENNReal.ofReal_ne_top uj
    _ ≤ ENNReal.ofReal ((51 / 50 : ℝ) * 6) := by
      rw [← ENNReal.ofReal_mul hC.le]
      apply ENNReal.ofReal_le_ofReal
      have hs : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      dsimp only [C]
      linarith
theorem xFB
    (q : aZ) {a b R : ℝ} (hR : R ≤ gamma⁻¹)
    (ha : a ∈ Ioo (-R) R) (hb : b ∈ Ioo (-R) R) :
    let p := fun t : ℝ => N.patch.coordinate (q, a + t * (b - a))
    p 0 = N.patch.coordinate (q, a) ∧ p 1 = N.patch.coordinate (q, b) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 p (Icc 0 1) ∧
      MapsTo p (Icc (0 : ℝ) 1) (N.patch.coordinate '' (univ ×ˢ Ioo (-R) R)) ∧
      g0.metric.pathELength p 0 1 ≤ ENNReal.ofReal ((51 / 50 : ℝ) * |b - a|) := by
  let c := fun t : ℝ => a + t * (b - a)
  let f := fun t : ℝ => (q, c t)
  have hc : ContDiff ℝ ∞ c := contDiff_const.add (contDiff_id.mul contDiff_const)
  have hf : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f :=
    contMDiff_const.prodMk hc.contMDiff
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c t ∈ Ioo (-R) R := by
    have h := convex_Ioo (-R) R ha hb (sub_nonneg.mpr ht.2) ht.1
      (by ring : 1 - t + t = 1)
    convert! h using 1
    dsimp only [c, smul_eq_mul]
    ring
  have kL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      c t ∈ Ioo (-gamma⁻¹) gamma⁻¹ :=
    ⟨(neg_le_neg hR).trans_lt (hmem t ht).1, (hmem t ht).2.trans_le hR⟩
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1
      (N.patch.coordinate ∘ f) (Icc (0 : ℝ) 1) :=
    (N.patch.av5.comp hf.contMDiffOn
      (fun t ht => ⟨mem_univ _, kL t ht⟩)).of_le (by simp)
  refine ⟨by simp, by simp, hp, ?_, ?_⟩
  · intro t ht
    exact ⟨f t, ⟨mem_univ _, hmem t ht⟩, rfl⟩
  have oM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g0.metric.cV (N.patch.coordinate (f t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (N.patch.coordinate ∘ f) t 1) ≤
        (51 / 50 : ℝ) * |b - a| := by
    have jU : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        N.patch.coordinate (q, c t) := (N.patch.av5.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ q, kL t ht⟩)).mdifferentiableAt
        (by simp)
    have hdt : mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f t 1 = (0, b - a) := by
      have hd : HasDerivAt c (b - a) t := by
        convert! ((hasDerivAt_id t).mul_const (b - a)).const_add a using 1
        simp
      change mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fun t : ℝ => (q, c t)) t 1 = _
      rw [mfderiv_prodMk mdifferentiableAt_const hd.differentiableAt.mdifferentiableAt,
        mfderiv_const, mfderiv_eq_fderiv]
      change (0, fderiv ℝ c t 1) = (0, b - a)
      rw [hd.hasFDerivAt.fderiv]
      simp
    rw [mfderiv_comp_apply t jU (hf.mdifferentiableAt (by simp)), hdt]
    have hi := pIP N cQ hdisjoint tO
      (f t) (kL t ht) (0, b - a)
    have oq : ada 0 (f t) (0, b - a) (0, b - a) =
        (b - a) ^ 2 := by
      simp [ada, pow_two]
    rw [oq] at hi
    have hi' : g0.metric.inner (N.patch.coordinate (f t))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.patch.coordinate (f t) (0, b - a))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.patch.coordinate (f t) (0, b - a)) ≤
        ((51 / 50 : ℝ) * |b - a|) ^ 2 := by
      simpa only [oP, mul_pow, sq_abs] using hi
    exact (Real.sqrt_le_sqrt hi').trans_eq (Real.sqrt_sq (by positivity))
  rw [g0.metric.aUb]
  calc
    _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((51 / 50 : ℝ) * |b - a|) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      exact ENNReal.ofReal_le_ofReal (oM t ht)
    _ = _ := by simp
theorem xz9
    {R : ℝ} (hR : R ≤ gamma⁻¹) (q r : aZ) {a b : ℝ}
    (ha : a ∈ Ioo (-R) R) (hb : b ∈ Ioo (-R) R) :
    ∃ p₁ p₂ : ℝ → cZ,
      p₁ 0 = N.patch.coordinate (q, a) ∧
      p₁ 1 = N.patch.coordinate (r, a) ∧
      p₂ 0 = N.patch.coordinate (r, a) ∧
      p₂ 1 = N.patch.coordinate (r, b) ∧
      Qh 𝓘(ℝ, ℝ) (𝓡 3) 1 p₁ (Icc 0 1) ∧
      Qh 𝓘(ℝ, ℝ) (𝓡 3) 1 p₂ (Icc 0 1) ∧
      MapsTo p₁ (Icc (0 : ℝ) 1) (N.patch.coordinate '' (univ ×ˢ Ioo (-R) R)) ∧
      MapsTo p₂ (Icc (0 : ℝ) 1) (N.patch.coordinate '' (univ ×ˢ Ioo (-R) R)) ∧
      g0.metric.pathELength p₁ 0 1 + g0.metric.pathELength p₂ 0 1 <
        ENNReal.ofReal ((51 / 50 : ℝ) * (6 + |b - a|)) := by
  have jUm : a ∈ Ioo (-gamma⁻¹) gamma⁻¹ :=
    ⟨(neg_le_neg hR).trans_lt ha.1, ha.2.trans_le hR⟩
  obtain ⟨p₁, bwh, bGo, hp₁, dx5, hlen₁⟩ :=
    xFA N cQ hdisjoint tO q r jUm
  let p₂ := fun t : ℝ => N.patch.coordinate (r, a + t * (b - a))
  obtain ⟨iwq, eU6, hp₂, eJi, hlen₂⟩ :=
    xFB N cQ hdisjoint tO r hR ha hb
  refine ⟨p₁, p₂, bwh, bGo, iwq, eU6, hp₁, hp₂, ?_, eJi, ?_⟩
  · intro t ht
    obtain ⟨s, hs⟩ := dx5 t ht
    exact ⟨(s, a), ⟨mem_univ _, ha⟩, hs.symm⟩
  calc
    _ < ENNReal.ofReal ((51 / 50 : ℝ) * 6) +
        ENNReal.ofReal ((51 / 50 : ℝ) * |b - a|) :=
      ENNReal.add_lt_add_of_lt_of_le
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen₂) hlen₁ hlen₂
    _ = _ := by
      rw [← ENNReal.ofReal_add (by norm_num) (by positivity), ← mul_add]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
theorem xyO
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qd M] [Qf M] [T2Space M] [T3Space M]
    [SecondCountableTopology M]
    {g0 : k5} {K : agd}
    {g : RiemannianMetric 3 M} {I : aPV K g}
    (R : aCQ g0 I) (q : aZ)
    {a : ℝ} (ha : a ∈ Ioo (-I.b9.epsilon⁻¹) 0) :
    R.metric.edist (R.collapse (I.b9.cO (q, a)))
        (R.collapse (I.b9.cO (q, 0))) ≤
      ENNReal.ofReal (I.b9.scale * Real.sqrt (1 + I.b9.epsilon) * |a|) := by
  let N := I.b9
  let J := Ioo (-N.epsilon⁻¹) (min 1 N.epsilon⁻¹)
  let ecv : ℝ → M := fun s => N.cO (q, s)
  let curve := R.collapse ∘ ecv
  have hJ : IsOpen J := isOpen_Ioo
  have hdomain (s : ℝ) (hs : s ∈ J) : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
  have wD (s : ℝ) (hs : s ∈ J) : ecv s ∈ N.region (-N.epsilon⁻¹) 1 := by
    refine ⟨M36.b6y N (q, s) ⟨mem_univ _, hdomain s hs⟩, ?_⟩
    change (N.dD (N.cO (q, s))).2 ∈ Ioo (-N.epsilon⁻¹) 1
    rw [M36.bPV N (q, s) ⟨mem_univ _, hdomain s hs⟩]
    exact ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hold : Qh 𝓘(ℝ, ℝ) (𝓡 3) ∞ ecv J :=
    N.acz.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun s hs => ⟨mem_univ _, hdomain s hs⟩)
  have aak : Qh 𝓘(ℝ, ℝ) (𝓡 3) ∞ curve J :=
    R.cCe.comp hold wD
  have hsub : Icc a 0 ⊆ J := by
    intro s hs
    refine ⟨ha.1.trans_le hs.1, hs.2.trans_lt ?_⟩
    exact lt_min (by norm_num) (inv_pos.mpr N.epsilon_pos)
  have oM (s : ℝ) (hs : s ∈ Icc a 0) :
      R.metric.cV (curve s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) curve s 1) ≤
        N.scale * Real.sqrt (1 + N.epsilon) := by
    have hsJ := hsub hs
    have jU := M36.cSZ N
      (z := (q, s)) ⟨mem_univ _, hdomain s hsJ⟩
    have xyP := (hold s hsJ).contMDiffAt (hJ.mem_nhds hsJ)
    have bJg := (R.cCe (ecv s) (wD s hsJ)).contMDiffAt
      ((M36.bXK N _ _).mem_nhds (wD s hsJ))
    have ana : ecv s ∈ N.region (-N.epsilon⁻¹) 0 ∪ N.lK := by
      apply (M36.gGW N).mpr
      refine ⟨(wD s hsJ).1, ?_⟩
      change (N.dD (N.cO (q, s))).2 ≤ 0
      rw [M36.bPV N (q, s) ⟨mem_univ _, hdomain s hsJ⟩]
      exact hs.2
    have aYO : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ecv s 1 =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, s) (0, 1) := by
      change mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (N.cO ∘ fun t : ℝ => (q, t)) s 1 = _
      rw [mfderiv_comp_apply s (jU.mdifferentiableAt (by simp))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)]
      simp only [mfderiv_prod_right]
      rfl
    have hinner : R.metric.inner (curve s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) curve s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) curve s 1) ≤
          (N.scale * Real.sqrt (1 + N.epsilon)) ^ 2 := by
      have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) curve s 1 =
          mfderiv (𝓡 3) (𝓡 3) R.collapse (ecv s)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ecv s 1) :=
        mfderiv_comp_apply s (bJg.mdifferentiableAt (by simp))
          (xyP.mdifferentiableAt (by simp)) (1 : ℝ)
      rw [hcomp]
      dsimp only [curve, Function.comp_apply]
      rw [R.bTJ (ecv s) ana,
        aYO, mul_pow, Real.sq_sqrt (by linarith [N.epsilon_pos])]
      simpa only [ecv, oP, ada,
        Poincare.Geometry.Riemannian.akh.buU,
        RiemannianMetric.a8E,
        map_zero, inner_zero_left, mul_zero, zero_mul, zero_add, one_mul, mul_one,
        sub_zero, mul_comm] using (N.bAA (hdomain s hsJ) (0, 1)).2
    exact (Real.sqrt_le_sqrt hinner).trans_eq
      (Real.sqrt_sq (mul_nonneg N.iO.le (Real.sqrt_nonneg _)))
  have hdist := R.metric.eo7 ha.2.le hJ hsub aak
    (mul_nonneg N.iO.le (Real.sqrt_nonneg _)) oM
  simpa only [curve, Function.comp_apply, ecv, zero_sub, abs_of_neg ha.2] using hdist
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afhB :
    NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afhC :
    NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance finiteStageAgreementBilinAdd :
    NormedAddCommGroup Bilin := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afhD :
    NormedSpace ℝ Bilin := ContinuousLinearMap.toNormedSpace
theorem xNS
    {n : ℕ} {ι κ : Type*} {P : ι → Type*} {Q : κ → Type*} {M : Type*}
    [∀ i, Qb (P i)] [∀ j, Qb (Q j)] [Qb M]
    [∀ i, Qc (Qa ℝ (Fin n)) (P i)]
    [∀ j, Qc (Qa ℝ (Fin n)) (Q j)]
    [Qc (Qa ℝ (Fin n)) M]
    [∀ i, Qe (𝓡 n) ∞ (P i)] [∀ j, Qe (𝓡 n) ∞ (Q j)]
    [Qe (𝓡 n) ∞ M]
    (V W : TopologicalSpace.Opens M) (q : ∀ i, P i → M) (r : ∀ j, Q j → M)
    (hq : ∀ i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (q i))
    (hr : ∀ j, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (r j))
    (dUY : ∀ y ∈ V, ∃ i x, q i x = y)
    (xO0 : ∀ y ∈ W, ∃ j x, r j x = y)
    (g : ∀ i, RiemannianMetric n (P i)) (h : ∀ j, RiemannianMetric n (Q j))
    (gV : RiemannianMetric n V) (gW : RiemannianMetric n W)
    (hV : ∀ i (x : P i) (hx : q i x ∈ V) (a b : Qi (𝓡 n) x),
      (g i).inner x a b = gV.inner ⟨q i x, hx⟩
        (mfderiv (𝓡 n) (𝓡 n) (q i) x a) (mfderiv (𝓡 n) (𝓡 n) (q i) x b))
    (hW : ∀ j (x : Q j) (hx : r j x ∈ W) (a b : Qi (𝓡 n) x),
      (h j).inner x a b = gW.inner ⟨r j x, hx⟩
        (mfderiv (𝓡 n) (𝓡 n) (r j) x a) (mfderiv (𝓡 n) (𝓡 n) (r j) x b))
    (hpair : ∀ i j (x : P i) (y : Q j), q i x = r j y →
      ∀ (a b : Qi (𝓡 n) x) (c d : Qi (𝓡 n) y),
        mfderiv (𝓡 n) (𝓡 n) (q i) x a = mfderiv (𝓡 n) (𝓡 n) (r j) y c →
        mfderiv (𝓡 n) (𝓡 n) (q i) x b = mfderiv (𝓡 n) (𝓡 n) (r j) y d →
        (g i).inner x a b = (h j).inner y c d)
    (y : M) (hyV : y ∈ V) (hyW : y ∈ W) (v w : Qa ℝ (Fin n)) :
    gV.inner ⟨y, hyV⟩ v w = gW.inner ⟨y, hyW⟩ v w := by
  obtain ⟨i, x, hx⟩ := dUY y hyV
  obtain ⟨j, z, hz⟩ := xO0 y hyW
  have hxV : q i x ∈ V := (congrArg (fun p => p ∈ V) hx).mpr hyV
  have hzW : r j z ∈ W := (congrArg (fun p => p ∈ W) hz).mpr hyW
  let L := (hq i).mfderivToContinuousLinearEquiv (by simp) x
  let K := (hr j).mfderivToContinuousLinearEquiv (by simp) z
  have hLv : mfderiv (𝓡 n) (𝓡 n) (q i) x (L.symm v) = v := L.apply_symm_apply _
  have hLw : mfderiv (𝓡 n) (𝓡 n) (q i) x (L.symm w) = w := L.apply_symm_apply _
  have hKv : mfderiv (𝓡 n) (𝓡 n) (r j) z (K.symm v) = v := K.apply_symm_apply _
  have hKw : mfderiv (𝓡 n) (𝓡 n) (r j) z (K.symm w) = w := K.apply_symm_apply _
  have hleft := hV i x hxV (L.symm v) (L.symm w)
  have hright := hW j z hzW (K.symm v) (K.symm w)
  rw [hLv, hLw] at hleft
  rw [hKv, hKw] at hright
  have hxy := hpair i j x z (hx.trans hz.symm) (L.symm v) (L.symm w)
    (K.symm v) (K.symm w) (hLv.trans hKv.symm) (hLw.trans hKw.symm)
  have heq := hleft.symm.trans (hxy.trans hright)
  have cGt : (⟨q i x, hxV⟩ : V) = ⟨y, hyV⟩ := Subtype.ext hx
  have eIq : (⟨r j z, hzW⟩ : W) = ⟨y, hyW⟩ := Subtype.ext hz
  exact (congrArg (fun p : V => gV.inner p v w) cGt).symm.trans
    (heq.trans (congrArg (fun p : W => gW.inner p v w) eIq))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Poincare.Gluing
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
variable {S : aew.{u}} {H : ℝ≥0∞}
  (G : ab9 S (acV H))
private local instance afgD :
    Qb G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance afgE :
    Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afgF :
    Qe (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
variable (m j N : ℕ) (d : ℝ)
local notation "U" => TopologicalSpace.Opens.mk
  (G.exhaustion.space j) (G.exhaustion.ak0 j)
local notation "V" => TopologicalSpace.Opens.mk
  (G.exhaustion.space m) (G.exhaustion.ak0 m)
local notation "J" => Ioo (-H.toReal - d / 8) (-H.toReal + d / 4)
theorem xNQ (hd : 0 < d)
    (R ρ : Fin (N + 1) → ℝ) (hρ : ∀ i, 0 < ρ i) (hρR : ∀ i, ρ i < R i)
    (Φ : Fin (N + 1) → PartialDiffeomorph (𝓡 3) (𝓡 3) E U ∞)
    (hsource : ∀ i, (Φ i).source = Metric.ball 0 (R i))
    (hcover : closure (G.exhaustion.space m) ⊆
      ⋃ i, (fun z : E => (Φ i z).val) '' Metric.ball 0 (ρ i))
    (B : Fin (N + 1) → ℝ × E → Bilin) :
    let W := fun i => Metric.ball (0 : E) (ρ i)
    let hW : ∀ i, IsOpen (W i) := fun _ => Metric.isOpen_ball
    letI : ∀ i, Nonempty (Piece W i) := fun i => ⟨⟨0, Metric.mem_ball_self (hρ i)⟩⟩
    letI : ∀ i, ChartedSpace E (Piece W i) :=
      fun i => (hW i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ i, IsManifold (𝓡 3) ∞ (Piece W i) :=
      fun i => (hW i).isOpenEmbedding_subtypeVal.isManifold_singleton
    let q : ∀ i, Piece W i → G.limit.rS.carrier := fun i x => (Φ i x).val
    ∀ F : ∀ i, bY 3 (Piece W i) J,
      (∀ t ∈ J, ∀ i (x : Piece W i) (v w : E),
        ((F i).metric t).inner x v w = B i (t - (-H.toReal + d / 4), x) v w) →
      (∀ t ∈ J, ∀ i l (x : Piece W i) (y : Piece W l),
        (Φ i x).val = (Φ l y).val → ∀ a b c e : E,
          mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) (Φ i x)
              (mfderiv (𝓡 3) (𝓡 3) (Φ i) (x : E) a) =
            mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) (Φ l y)
              (mfderiv (𝓡 3) (𝓡 3) (Φ l) (y : E) c) →
          mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) (Φ i x)
              (mfderiv (𝓡 3) (𝓡 3) (Φ i) (x : E) b) =
            mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) (Φ l y)
              (mfderiv (𝓡 3) (𝓡 3) (Φ l) (y : E) e) →
          B i (t - (-H.toReal + d / 4), x) a b =
            B l (t - (-H.toReal + d / 4), y) c e) →
      (∀ t ∈ J, t ∈ acV H → ∀ i (x : Piece W i),
        B i (t - (-H.toReal + d / 4), x) =
          ((G.limit.flow.metric t).atF
            (Subtype.val : U → G.limit.rS.carrier)
            (Poincare.auM (𝓡 3) U)).c7
              (Φ i) x) →
      ∃ A : bY 3 V J, -H.toReal ∈ J ∧
        (∀ t ∈ J, ∀ i (x : Piece W i) (hx : q i x ∈ V) (v w : E),
          ((F i).metric t).inner x v w = (A.metric t).inner ⟨q i x, hx⟩
            (mfderiv (𝓡 3) (𝓡 3) (q i) x v)
            (mfderiv (𝓡 3) (𝓡 3) (q i) x w)) ∧
        ∀ t ∈ J, t ∈ acV H → ∀ (x : V) (v w : E),
          (A.metric t).inner x v w = (G.limit.flow.metric t).inner x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → G.limit.rS.carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → G.limit.rS.carrier) x w) := by
  classical
  let W := fun i => Metric.ball (0 : E) (ρ i)
  let hW : ∀ i, IsOpen (W i) := fun _ => Metric.isOpen_ball
  let : ∀ i, Nonempty (Piece W i) := fun i => ⟨⟨0, Metric.mem_ball_self (hρ i)⟩⟩
  let : ∀ i, ChartedSpace E (Piece W i) :=
    fun i => (hW i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 3) ∞ (Piece W i) :=
    fun i => (hW i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let q : ∀ i, Piece W i → G.limit.rS.carrier := fun i x => (Φ i x).val
  change ∀ F, _
  intro F hcoeff hpair aFd
  have hsub (i : Fin (N + 1)) : W i ⊆ (Φ i).source := by
    rw [hsource i]
    exact Metric.ball_subset_ball (hρR i).le
  obtain ⟨hq, _hderiv, _himage⟩ :=
    gIA (fun _ => U) W hW Φ hsub
  have d7 : ∀ t ∈ J, ∀ i l (x : Piece W i) (y : Piece W l), q i x = q l y →
      ∀ a b c e : E,
        mfderiv (𝓡 3) (𝓡 3) (q i) x a = mfderiv (𝓡 3) (𝓡 3) (q l) y c →
        mfderiv (𝓡 3) (𝓡 3) (q i) x b = mfderiv (𝓡 3) (𝓡 3) (q l) y e →
        ((F i).metric t).inner x a b = ((F l).metric t).inner y c e := by
    intro t ht
    exact xOi (fun _ => U) W hW Φ hsub
      (fun i z => B i (t - (-H.toReal + d / 4), z)) (hpair t ht)
      (fun i => (F i).metric t) (hcoeff t ht)
  let jTj : ∀ i, bY 3 (bT3 (q i) (hq i) V) J :=
    fun i => (F i).cAk (bT3 (q i) (hq i) V)
  have ivk : ∀ y : V, ∃ i,
      ∃ x : bT3 (q i) (hq i) V,
        bm8 (q i) (hq i) V x = y := by
    intro y
    obtain ⟨i, z, hz, heq⟩ := mem_iUnion.mp (hcover (subset_closure y.property))
    have hx : q i ⟨z, hz⟩ ∈ V :=
      (congrArg (fun x => x ∈ V) heq).mpr y.property
    exact ⟨i, ⟨⟨z, hz⟩, hx⟩, Subtype.ext heq⟩
  have ht0 : -H.toReal ∈ J := ⟨by linarith, by linarith⟩
  obtain ⟨A, hA⟩ := xOj jTj ht0
    (fun i => bm8 (q i) (hq i) V)
    (fun i => fXf (q i) (hq i) V)
    ivk (by
      intro t ht i l x y hxy a b c e ha hb
      exact lWC (q i) (q l) (hq i) (hq l)
        ((F i).metric t) ((F l).metric t) (d7 t ht i l) V x y hxy a b c e ha hb)
  refine ⟨A, ht0, ?_, ?_⟩
  · intro t ht i x hx v w
    exact pGf (q i) (hq i) V ((F i).metric t)
      (A.metric t) (hA t ht i) x hx v w
  · intro t ht cTs y v w
    have hold : ∀ i (x : Piece W i) (a b : E), ((F i).metric t).inner x a b =
        (G.limit.flow.metric t).inner (q i x)
          (mfderiv (𝓡 3) (𝓡 3) (q i) x a) (mfderiv (𝓡 3) (𝓡 3) (q i) x b) :=
      xOk (fun _ => U) W hW Φ hsub
        (G.limit.flow.metric t) (fun i z => B i (t - (-H.toReal + d / 4), z))
        (aFd t ht cTs) (fun i => (F i).metric t) (hcoeff t ht)
    obtain ⟨i, x, rfl⟩ := ivk y
    have hlocal := fXf (q i) (hq i) V
    let L := hlocal.mfderivToContinuousLinearEquiv (by simp) x
    let a := L.symm v
    let b := L.symm w
    have ha : mfderiv (𝓡 3) (𝓡 3) (bm8 (q i) (hq i) V) x a = v :=
      L.apply_symm_apply v
    have hb : mfderiv (𝓡 3) (𝓡 3) (bm8 (q i) (hq i) V) x b = w :=
      L.apply_symm_apply w
    have heq := (hA t ht i x a b).symm.trans
      (pGe (q i) (hq i) ((F i).metric t)
        (G.limit.flow.metric t) (hold i) V x a b)
    rw [ha, hb] at heq
    exact heq
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je wI
theorem xKw
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p) :
    ∃ k : ℝ, 0 < k ∧ ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          a4C p nO cutoff F O →
          ∀ T : ℝ, T ∈ abg O → wO p.i ≤ T →
            ∀ x : (F.slice T).carrier, auT F T x →
              ∀ r : ℝ, 0 < r → r ≤ p.setup.epsilon →
                ∀ test : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
                  ((F.metric T).ball x r),
                  (∀ hs y, y ∈ (F.metric T).ball x r → HEq (test.forward 0 hs y) y) →
                  (∀ s hs y, y ∈ (F.metric T).ball x r →
                    (F.connection (T + s / 1)).iQ
                      (test.forward s hs y) ≤ r⁻¹ ^ 2) →
                  ENNReal.ofReal (k * r ^ 3) ≤
                    m7 (F.metric T) ((F.metric T).ball x r) ∨
                  (r < nO ∧ nO⁻¹ ^ 2 < (F.connection T).aF x ∧
                    ((∃ N : aBD (F.metric T) (F.connection T) F.parameters.C,
                      x ∈ N.carrier) ∨
                    ∃ N : amn (F.metric T) F.parameters.epsilon,
                      x ∈ N.carrier)) := by
  obtain ⟨pM2, xKL, low⟩ := xKM P S p hp
  obtain ⟨eVr, ixK, large⟩ := pMv P S p hp
  let k := min pM2 (min eVr (gHP p.setup.C))
  have hk : 0 < k := lt_min xKL (lt_min ixK (pIv _))
  refine ⟨k, hk, ?_⟩
  intro nO aqL akr
  obtain ⟨ixL, l1k, l1l, xKN⟩ := low nO aqL akr
  obtain ⟨fm8, l1m, _hlargeLast, xKO⟩ :=
    large nO nO aqL akr aqL
  let cutoff := min ixL fm8
  have nW : cutoff ≤ ixL := min_le_left _ _
  have abo : cutoff ≤ fm8 := min_le_right _ _
  refine ⟨cutoff, lt_min l1k l1m, nW.trans l1l, ?_⟩
  intro F O inputs T hTO hTi x mo r hr b61 test agZ kq
  have hT : 0 < T := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 32)
    (bro p.i)).trans_le hTi
  have hTF := O.adn hTO
  have hmono (k' : ℝ) (hle : k ≤ k')
      (hv : ENNReal.ofReal (k' * r ^ 3) ≤
        m7 (F.metric T) ((F.metric T).ball x r)) :
      ENNReal.ofReal (k * r ^ 3) ≤
        m7 (F.metric T) ((F.metric T).ball x r) :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle (pow_nonneg hr.le 3))).trans hv
  by_cases cQ : nO ≤ r
  · left
    exact hmono eVr ((min_le_right _ _).trans (min_le_left _ _))
      (xKO F O (inputs.cb3 abo) T hT hTF hTO hTi x mo
        r hr b61 cQ test agZ kq)
  · by_cases hcenter : (F.connection T).aF x ≤ nO⁻¹ ^ 2
    · left
      exact hmono pM2 (min_le_left _ _)
        (xKN F O (inputs.cb3 nW) T hTO hTi x mo hcenter
          r hr b61 test agZ kq)
    · have tW := (lt_of_not_ge hcenter).le
      have ae8 := inputs.canonical T hTO hTF x tW
      have azm : nO ≤ 1 / 200 := akr.trans
        ((p.bd5 _).trans (p.setup.a3g.trans (min_le_left _ _)))
      rcases xKK P ae8 aqL azm tW
          (inputs.amQ T hTF) hr test agZ kq with z9 | xO
      · left
        rw [inputs.old.C_eq] at z9
        exact hmono _ ((min_le_right _ _).trans (min_le_right _ _)) z9
      · exact Or.inr ⟨lt_of_not_ge cQ, lt_of_not_ge hcenter, xO⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xrx
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (hp : S.avL p)
    (F : ℕ → kW.{u}) (O : ∀ n, adG (F n))
    (W : ∀ n, al9 (F n)) (H : ∀ n, apc (W n))
    (base r delta : ℕ → ℝ) (ht : ∀ n, base n ∈ (H n).generalized.interval)
    (x : ∀ n, ((H n).generalized.slice (base n)).carrier)
    (old : ∀ n, apF p (F n) (O n))
    (hBase : ∀ n, base n ∈ Ico (wO p.i) (O n).H)
    (awX : ∀ n, ai7 (F n))
    (auz : ∀ n, apl (F n) (Ico 0 (base n)) (r n))
    (ecj : ∀ n, (r n)⁻¹ ^ 2 ≤ ((F n).connection (base n)).aF
      ((H n).history.forward (base n) (ht n) (x n)))
    (aGp : ∀ n t, t ∈ abg (O n) ∩
      Ico (wO (p.i - 1)) (O n).H → (F n).parameters.delta t ≤ delta n)
    (hdelta : Tendsto delta atTop (𝓝 0))
    (alf : Tendsto (fun n => ((F n).connection (base n)).aF
      ((H n).history.forward (base n) (ht n) (x n))) atTop atTop)
    (A aGF K : ℕ → ℝ) (hA : ∀ j, 0 < A j) (bSO : ∀ j, 0 < aGF j)
    (hK : ∀ j, 0 ≤ K j) (aV7 : ∀ a : ℝ, 0 < a → ∃ j, a ≤ A j)
    {eck ecl : ℝ} (gHw : 0 < eck) (gHx : 0 < ecl) :
    let Q : ℕ → ℝ := fun n => (H n).generalized.scalar ⟨base n, x n⟩
    let center := fun n => (H n).history.forward (base n) (ht n) (x n)
    (∀ᶠ n in atTop, ENNReal.ofReal (ecl / Real.sqrt (Q n) ^ 3) ≤
      m7 ((H n).generalized.metric (base n))
        (((H n).generalized.metric (base n)).ball (x n) (eck / Real.sqrt (Q n)))) →
    ∀ alpha : ℕ → ℕ, StrictMono alpha →
    (∀ k j, j ≤ k →
      ∃ e : rJ (F (alpha k)) ((F (alpha k)).slice (base (alpha k)))
        (base (alpha k)) (Q (alpha k)) (Icc (-(aGF j)) 0)
        (bJz (F (alpha k)) (base (alpha k)) (Q (alpha k)) (A j)
          (center (alpha k))),
        (∀ hs z, z ∈ bJz (F (alpha k)) (base (alpha k))
          (Q (alpha k)) (A j) (center (alpha k)) → HEq (e.forward 0 hs z) z) ∧
        ∀ s hs z, z ∈ bJz (F (alpha k)) (base (alpha k))
          (Q (alpha k)) (A j) (center (alpha k)) →
          ((F (alpha k)).connection (base (alpha k) + s / Q (alpha k))).iQ
            (e.forward s hs z) ≤ K j * Q (alpha k)) →
    ∃ xi : ℕ → ℕ, StrictMono xi ∧ ∃ K0 : ℝ, 1 ≤ K0 ∧
      (∀ a : ℝ, 0 < a → ∀ᶠ k in atTop,
        ∀ z ∈ ((F (alpha (xi k))).metric (base (alpha (xi k)))).ball (center (alpha (xi k)))
            (a / Real.sqrt (Q (alpha (xi k)))),
          ((F (alpha (xi k))).connection (base (alpha (xi k)))).aF z ≤
            (2 * K0) * Q (alpha (xi k))) ∧
      ∀ a : ℝ, 0 < a → ∀ᶠ k in atTop,
        IsCompact (closure (((H (alpha (xi k))).generalized.metric (base (alpha (xi k)))).ball
          (x (alpha (xi k))) (a / Real.sqrt (Q (alpha (xi k)))))) := by
  classical
  let Q : ℕ → ℝ := fun n => (H n).generalized.scalar ⟨base n, x n⟩
  let center := fun n => (H n).history.forward (base n) (ht n) (x n)
  dsimp only
  intro z9 alpha aal hsource
  choose e agZ hbound using fun j (k : {n : ℕ // j ≤ n}) => hsource k.val j k.property
  have jg (n : ℕ) : ((F n).connection (base n)).aF (center n) = Q n :=
    (H n).aBH (base n) (ht n) (x n)
  have hQ : Tendsto Q atTop atTop := by
    rw [← show (fun n => ((F n).connection (base n)).aF (center n)) = Q from
      funext jg]
    exact alf
  have al4 (k : ℕ) : 0 < ((F (alpha k)).connection (base (alpha k))).aF
      (center (alpha k)) := by
    rw [jg]
    exact (e 0 ⟨k, Nat.zero_le k⟩).iO
  have xry (a : ℝ) (ha : 0 < a) : ∃ j, a < A j := by
    obtain ⟨j, hj⟩ := aV7 (a + 1) (by linarith)
    exact ⟨j, by linarith⟩
  have hcompact := xrz
    (fun k => F (alpha k)) (fun k => W (alpha k)) (fun k => H (alpha k))
    (base ∘ alpha) (fun k => ht (alpha k)) (fun k => x (alpha k))
    al4 (alf.comp aal.tendsto_atTop) A aGF bSO xry
    (fun j => by
      filter_upwards [eventually_ge_atTop j] with k hjk
      exact ⟨e j ⟨k, hjk⟩, agZ j ⟨k, hjk⟩⟩)
  obtain ⟨m, hm, rho, azl, cQ, lambda, aaY, _available, data, _hsame⟩ :=
    xru P S B p hp
      (fun k => F (alpha k)) (fun k => O (alpha k))
      (fun k => W (alpha k)) (fun k => H (alpha k))
      (base ∘ alpha) (r ∘ alpha) (delta ∘ alpha) (fun k => ht (alpha k))
      (fun k => x (alpha k)) (fun k => old (alpha k)) (fun k => hBase (alpha k))
      (fun k => awX (alpha k)) (fun k => auz (alpha k))
      (fun k => ecj (alpha k)) (fun k => aGp (alpha k))
      (hdelta.comp aal.tendsto_atTop) (alf.comp aal.tendsto_atTop)
      A aGF K hA bSO hK aV7 gHw gHx
      (aal.tendsto_atTop.eventually z9) e agZ hbound
  let a := fun j : ℕ => (j : ℝ) + 1
  let byS := fun j => a j + eck + 1
  let L := fun j => max 1 (9 * K (m j))
  let tau := fun j => min (aGF (m j) / 2) (1 / (4 * aTJ S B * L j))
  let aZz := fun j => 13 * max (4 * L j / 3) 1
  let R := fun j => RiemannianMetric.bz2 3 (aZz j) (byS j) ecl
  let N := fun j => ⌈RiemannianMetric.akE 3 (aZz j) (3 * a j) /
    RiemannianMetric.akE 3 (aZz j) (min (a j / 2) (rho j / 4) / 2)⌉₊ + 1
  let raw := alpha ∘ lambda
  have z8 : StrictMono raw := aal.comp aaY
  have xrA (s : ℝ) (_hs : 0 < s) : ∃ j, s ≤ A (m j) := by
    obtain ⟨j, hj⟩ := exists_nat_ge s
    refine ⟨j, ?_⟩
    have hb := hm j
    dsimp only at hb
    nlinarith [show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j]
  have hfloor (k : ℕ) : (r (raw k))⁻¹ ^ 2 ≤ Q (raw k) := by
    rw [← jg]
    exact ecj (raw k)
  have hepsilon (k : ℕ) : (F (raw k)).parameters.epsilon = S.setup.epsilon := by
    rw [(old (raw k)).aaX, hp.ayk]
  have hC (k : ℕ) : (F (raw k)).parameters.C = S.setup.C := by
    rw [(old (raw k)).C_eq, hp.ayk]
  obtain ⟨beta, aam, K0, hK0, aR9⟩ := xqY
    S B p (fun k => F (raw k)) (fun k => O (raw k))
    (fun k => W (raw k)) (fun k => H (raw k))
    (base ∘ raw) (Q ∘ raw) (r ∘ raw) (A ∘ m) (aGF ∘ m)
    tau (K ∘ m) L R rho N (fun k => center (raw k)) data
    (fun j => (azl j).2.2.1) P.towI
    (fun j => (azl j).1) (fun j => (azl j).2.2.2.1) cQ
    (hQ.comp z8.tendsto_atTop) xrA hfloor hepsilon hC (fun k => auz (raw k))
  refine ⟨lambda ∘ beta, aaY.comp aam, K0, hK0, aR9, ?_⟩
  intro a ha
  exact (aaY.comp aam).tendsto_atTop.eventually (hcompact a ha)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
private theorem xtr
    {F : kW.{u}} {base Q : ℝ} {U : Set (F.slice base).carrier}
    (e : rJ F (F.slice base) base Q (Icc 0 0) U)
    (agZ : ∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y)
    (kS : ∃ hT : base + 0 / Q ∈ F.lG,
      ∀ [Nonempty (F.slice (base + 0 / Q)).carrier],
        ∃ i : Fin (F.event (base + 0 / Q) hT).w6,
          (e.forward 0 ⟨le_rfl, le_rfl⟩ '' U ∩
            ((F.event (base + 0 / Q) hT).caps i).carrier).Nonempty) :
    ∃ hT : base ∈ F.lG, ∀ [Nonempty (F.slice base).carrier],
      ∃ i : Fin (F.event base hT).w6,
        ∃ y ∈ U, y ∈ ((F.event base hT).caps i).carrier := by
  let cnC (p : (t : ℝ) × (U → (F.slice t).carrier)) : Prop :=
    ∃ hT : p.1 ∈ F.lG, ∀ [Nonempty (F.slice p.1).carrier],
      ∃ i : Fin (F.event p.1 hT).w6,
        (range p.2 ∩ ((F.event p.1 hT).caps i).carrier).Nonempty
  have hsource : cnC ⟨base + 0 / Q,
      fun z : U => e.forward 0 ⟨le_rfl, le_rfl⟩ z.1⟩ := by
    obtain ⟨hT, kS⟩ := kS
    refine ⟨hT, ?_⟩
    intro hn
    obtain ⟨i, z, ⟨y, hy, rfl⟩, hz⟩ := kS
    exact ⟨i, _, ⟨⟨y, hy⟩, rfl⟩, hz⟩
  have hmap : (⟨base + 0 / Q, fun z : U => e.forward 0 ⟨le_rfl, le_rfl⟩ z.1⟩ :
      (t : ℝ) × (U → (F.slice t).carrier)) = ⟨base, fun z : U => z.1⟩ := by
    apply Sigma.ext (by simp)
    apply Function.hfunext rfl
    intro z w hzw
    cases hzw
    exact agZ _ z.1 z.2
  have htarget : cnC ⟨base, fun z : U => z.1⟩ :=
    (congrArg cnC hmap).mp hsource
  obtain ⟨hT, htarget⟩ := htarget
  refine ⟨hT, ?_⟩
  intro hn
  obtain ⟨i, z, ⟨y, rfl⟩, hz⟩ := htarget
  exact ⟨i, y.1, y.2, hz⟩
theorem xqL
    (P : aBn.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (hp : S.avL p)
    (pointwise : ∀ theta : ℝ, theta < 1 → ∀ v ∈ Icc 0 theta,
      ∀ z : cZ,
      ∃ A0 adu aUR Q0 : ℝ, ∃ V : Set cZ,
        0 < A0 ∧ 0 < adu ∧ 0 < aUR ∧ 0 < Q0 ∧ IsOpen V ∧ z ∈ V ∧
        ∀ A : ℝ, A0 ≤ A → ∀ eta : ℝ, 0 < eta → eta ≤ adu →
        ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
          ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
          ∀ (F : kW.{u}) (O : adG F),
            O.H ≤ wO (p.i + 1) →
          ∀ prior : apF p F O,
            ayj F → ai7 F →
            aJk p F O nO cutoff →
            (∀ b ∈ abg O ∩ aOG p,
              F.parameters.delta b ≤ cutoff) →
          ∀ (t : ℝ) (hT : t ∈ F.lG),
          ∀ [Nonempty (F.slice t).carrier], ∀ (i : Fin (F.event t hT).w6)
            (J : Set ℝ)
            (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
              ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
            (initial : asT F t hT i A),
            atT F
              (O.aUS prior.alW).anT A eta e initial.chart →
          ∀ hzero : (0 : ℝ) ∈ J,
            (∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
              HEq (e.forward 0 hzero y) y) →
            0 < F.parameters.h t →
          ∀ (s : ℝ) (hs : s ∈ J), s ∈ Icc 0 theta → Icc 0 s ⊆ J →
            |s - v| < aUR → ∀ z' ∈ V,
            let base := t + s / ((F.parameters.h t)⁻¹ ^ 2)
            let x := e.forward s hs (initial.chart z')
            let Q := (F.connection base).aF x
            base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
            apl F (abg O ∩ Iio base) nO →
            Q * (base - t) ∈ Icc 0 1 →
            ajR F base x S.setup.epsilon S.setup.C)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      ∀ A : ℝ, 0 < A → ∃ Q0 : ℝ, 0 < Q0 ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
        ∀ _prior : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          (∀ b ∈ abg O ∩ aOG p,
            F.parameters.delta b ≤ cutoff) →
        ∀ (W : al9 F) (H : apc W)
          {base Q : ℝ} (ht : base ∈ H.generalized.interval),
          base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
          apl F (abg O ∩ Iio base) nO →
        ∀ x : (H.generalized.slice base).carrier,
          H.generalized.scalar ⟨base, x⟩ = Q →
          ¬ ajR F base (H.history.forward base ht x)
            F.parameters.epsilon F.parameters.C →
        ∀ eta : ℝ, 0 < eta → bP8 (8 * K) eta ≤ Q →
          (∀ y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q),
            (F.connection base).aF y ≤ (2 * K) * Q) →
          ∃ e : rJ F (F.slice base) base Q (Icc (-tau) 0)
              ((F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q)),
            (∀ hs y,
              y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) →
                HEq (e.forward 0 hs y) y) ∧
            ∀ s hs y,
              y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) →
                |(F.connection (base + s / Q)).iQ (e.forward s hs y)| ≤
                    (13 * max (8 * K) 1) * Q ∧
                  (F.connection (base + s / Q)).agn (e.forward s hs y) ≤
                    eta * Q := by
  let D := cCn S B K
  let B0 : ℝ := 13 * max (8 * K) 1
  have hD : 0 < D := (jTs S B hK).1
  have xts : D ≤ 1 := (jTs S B hK).2.1
  have hB0 : 0 < B0 := by dsimp only [B0]; positivity
  let tau := min D (12 * B0)⁻¹
  have kB : 0 < tau := lt_min hD (inv_pos.mpr (by positivity))
  have pGJ : tau ≤ D := min_le_left _ _
  have cnl : tau ≤ 1 := pGJ.trans xts
  have tO : 6 * B0 * tau ≤ 1 / 2 := by
    have hmul : tau * (12 * B0) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 12 * B0)).mp
      (by simpa only [one_div] using (min_le_right D (12 * B0)⁻¹))
    nlinarith only [hmul]
  refine ⟨tau, kB, cnl, fun A hA => ?_⟩
  obtain ⟨ivx, fXh, _h128, positive⟩ :=
    xtt P S p hp
      (by linarith only [hK] : 0 < 8 * K) hA pointwise
  obtain ⟨ivy, _hQzero, zero⟩ :=
    pGK S p hp hA pointwise
  let Q0 := max ivx (max ivy (max B.bo6 (64 * (2 * D + 1))))
  refine ⟨Q0, fXh.trans_le (le_max_left _ _), fun nO aqL akr => ?_⟩
  obtain ⟨ivz, lWV, cCo, lWW⟩ :=
    positive nO aqL akr
  obtain ⟨ivA, lWX, _hdeltaZeroLast, lW0⟩ := zero nO aqL akr
  let cutoff := min ivz (min ivA (B.delta S.setup.n5 S.constants))
  have fXi : cutoff ≤ ivz := min_le_left _ _
  have ivB : cutoff ≤ ivA := (min_le_right _ _).trans (min_le_left _ _)
  have lW1 : cutoff ≤ B.delta S.setup.n5 S.constants :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cutoff, lt_min lWV (lt_min lWX (B.avI _ _)),
    fXi.trans cCo, ?_⟩
  intro F O hH prior aGd ab5 next overlap W H base Q ht hBase aAE
    aCi auz x jg aKA eta jh bT5 bGm
  have jTt : ivx ≤ Q := (le_max_left _ _).trans aAE
  have lW2 : ivy ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans aAE)
  have xtu : B.bo6 ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans aAE))
  have cPx : 64 * (2 * D + 1) ≤ Q :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans aAE))
  have hQ : 0 < Q := fXh.trans_le jTt
  have awR : F.n5 = S.setup.n5 := by
    rw [prior.alW, hp.ayk]
  have hC : F.parameters.C = S.setup.C := by rw [prior.C_eq, hp.ayk]
  have aGp : ∀ s ∈ abg O ∩
      Ico (wO (p.i - 1)) O.H,
      F.parameters.delta s ≤ B.delta S.setup.n5 S.constants := by
    intro s hs
    exact (overlap s ⟨hs.1, ⟨hs.2.1, hs.2.2.trans_le hH⟩⟩).trans lW1
  let U := (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q)
  have hcenter : H.history.forward base ht x ∈ U := by
    change (F.metric base).edist _ _ < ENNReal.ofReal (A / Real.sqrt Q)
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr (div_pos hA (Real.sqrt_pos.mpr hQ))
  obtain ⟨b, hb, e, agZ, hbounds, hstop⟩ :=
    xtv S B hK p O awR prior.aZ0
      hC hBase cPx xtu aCi ab5 auz aGp P U
      (M04.bcl _ _ _) ⟨_, hcenter⟩ bGm jh bT5
  by_cases atN : b < -tau
  · have htime : Icc (-tau) 0 ⊆ Icc b 0 := Icc_subset_Icc atN.le le_rfl
    refine ⟨e.restrict htime ordConnected_Icc (Subset.refl _),
      fun hs y hy => agZ (htime hs) y hy, ?_⟩
    intro s hs y hy
    exact (hbounds s (htime hs) y hy).2
  · have iJ : -tau ≤ b := le_of_not_gt atN
    have hcap := hstop.resolve_left (by
      intro hbD
      exact atN (hbD.trans_le (neg_le_neg pGJ)))
    by_cases fXj : b < 0
    · have ha : b ∈ Ico (-1 : ℝ) 0 := ⟨by linarith only [iJ, cnl], fXj⟩
      have d7 := pGL ⟨P.m04, P.m13.a4h⟩
        ab5 e (M04.bcl _ _ _) hb.2 hB0.le agZ
        (fun s hs y hy => (le_abs_self _).trans (hbounds s hs y hy).2.1)
        ((mul_le_mul_of_nonneg_left (by linarith only [iJ] : -b ≤ tau)
          (by positivity : 0 ≤ 6 * B0)).trans tO)
      obtain ⟨hT, hcap⟩ := hcap.2
      let _inst : Nonempty (F.slice (base + b / Q)).carrier :=
        ⟨e.forward b ⟨le_rfl, hb.2⟩ (H.history.forward base ht x)⟩
      obtain ⟨i, z, ⟨contact, kS, rfl⟩, hc⟩ := hcap
      exact (aKA (lWW F O hH prior aGd ab5
        (next.bwg fXi) (fun s hs => (overlap s hs).trans fXi)
        hBase jTt aCi auz ha (H.history.forward base ht x)
        ((H.aBH base ht x).trans jg) e agZ
        (fun s hs y hy => (hbounds s hs y hy).1)
        (fun y hy v => (d7 b ⟨le_rfl, hb.2⟩ y hy v).2)
        hT i contact kS hc)).elim
    · have pGM : b = 0 := le_antisymm hb.2 (le_of_not_gt fXj)
      subst b
      obtain ⟨hT, contact⟩ := xtr e agZ hcap.2
      let _inst : Nonempty (F.slice base).carrier := ⟨H.history.forward base ht x⟩
      obtain ⟨i, y, hy, fXk⟩ := contact
      exact (aKA (lW0 F O hH prior aGd ab5
        (next.bwg ivB) (fun s hs => (overlap s hs).trans ivB)
        W H ht hBase lW2 aCi auz x jg hT i y hy fXk)).elim
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem pWJ
    (N P : d9 g) (hN : N.epsilon ≤ 1 / 200) (hP : P.epsilon ≤ 1 / 200)
    {p : M} (hpN : p ∈ N.carrier) {a b : ℝ}
    (ha : -P.epsilon⁻¹ < a) (hb : b < P.epsilon⁻¹)
    (hp : p ∈ P.region a b)
    (hda : P.epsilon⁻¹ / 4 ≤ (P.dD p).2 - a)
    (hdb : P.epsilon⁻¹ / 4 ≤ b - (P.dD p).2) :
    ∀ q : aZ,
      N.cO (q, (N.dD p).2) ∈
        P.cO '' (univ ×ˢ Icc a b) := by
  have hNs := abs_lt.mp (N.iAr N.connection hN hpN)
  have hPs := abs_lt.mp (P.iAr N.connection hP hp.1)
  have jg : N.scale ≤ 2 * P.scale := by
    have h₁ := mul_lt_mul_of_pos_left hNs.2 (sq_pos_of_pos P.iO)
    have h₂ := mul_lt_mul_of_pos_left hPs.1 (sq_pos_of_pos N.iO)
    nlinarith only [h₁, h₂, N.iO, P.iO]
  have yT : Real.sqrt (1 + N.epsilon) * Real.sqrt 2 ≤ 2 := by
    have hsq : (Real.sqrt (1 + N.epsilon) * Real.sqrt 2) ^ 2 =
        (1 + N.epsilon) * 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [N.epsilon_pos]),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [N.aiJ]
  have hz := (N.aa3 p hpN).2
  intro q
  have hdiam : g.edist p (N.cO (q, (N.dD p).2)) ≤
      ENNReal.ofReal ((4 * Real.pi) * P.scale) := by
    have h := N.eQk (N.dD p).1 q hz
    rw [Prod.eta, N.aif hpN] at h
    apply h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left yT N.iO.le) Real.pi_pos.le
    have hmul' := mul_le_mul_of_nonneg_left jg (by positivity : 0 ≤ 2 * Real.pi)
    nlinarith only [hmul, hmul']
  by_contra hout
  have hdist := P.yc6 ha hb hp hda hdb hout
  have hreal : P.scale * Real.sqrt (1 - P.epsilon) * (P.epsilon⁻¹ / 4) ≤
      (4 * Real.pi) * P.scale :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity [P.iO, Real.pi_pos])).mp (hdist.trans hdiam)
  have hroot : (1 / 2 : ℝ) ≤ Real.sqrt (1 - P.epsilon) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - P.epsilon by linarith [P.aiJ])
    nlinarith [Real.sqrt_nonneg (1 - P.epsilon), P.aiJ]
  have hinv : (200 : ℝ) ≤ P.epsilon⁻¹ := by
    have hi := one_div_le_one_div_of_le P.epsilon_pos hP
    norm_num at hi
    simpa only [one_div] using hi
  have hI8 := mul_le_mul_of_nonneg_left hroot
    (mul_nonneg P.iO.le (inv_nonneg.mpr P.epsilon_pos.le))
  have abo := mul_le_mul_of_nonneg_left hinv P.iO.le
  have hpi := mul_lt_mul_of_pos_right Real.pi_lt_four P.iO
  nlinarith only [hreal, hI8, abo, hpi, P.iO]
end PoincareMT.d9
namespace PoincareMT.nJ
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem ycI (C : nJ g) :
    ∃ p ∈ C.core, ∀ N : d9 g, N.epsilon ≤ 1 / 200 → p ∈ N.carrier →
      ∀ q : aZ,
        N.cO (q, (N.dD p).2) ∈ C.core ∧
        N.cO (q, (N.dD p).2) ∈ C.tZ.carrier := by
  let B := C.tZ
  have hR : 0 < B.epsilon⁻¹ := inv_pos.mpr B.epsilon_pos
  let q₀ := (B.dD B.center).1
  have hpoint (t : ℝ) (ht : t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹) :
      B.cO (q₀, t) ∈ B.carrier ∧
      (B.dD (B.cO (q₀, t))).2 = t :=
    ⟨B.acj ⟨mem_univ _, ht⟩,
      congrArg Prod.snd (B.aib ⟨mem_univ _, ht⟩)⟩
  have hB : B.epsilon ≤ 1 / 200 := C.aA0.trans_le C.aBZ
  rcases C.fZX with ⟨abH, _⟩ | ⟨mo, _⟩
  · let p := B.cO (q₀, -B.epsilon⁻¹ / 2)
    obtain ⟨hpB, clJ⟩ := hpoint (-B.epsilon⁻¹ / 2) (by constructor <;> linarith)
    have ecU : p ∈ B.region (-B.epsilon⁻¹) 0 :=
      ⟨hpB, by rw [clJ]; linarith, by rw [clJ]; linarith⟩
    refine ⟨p, abH ecU, fun N hN hpN q => ?_⟩
    have hs := N.pWJ B hN hB hpN
      (a := -3 * B.epsilon⁻¹ / 4) (b := -B.epsilon⁻¹ / 4)
      (by linarith) (by linarith)
      ⟨hpB, by rw [clJ]; linarith, by rw [clJ]; linarith⟩
      (by rw [clJ]; linarith) (by rw [clJ]; linarith) q
    obtain ⟨z, hz, heq⟩ := hs
    have aVF : z ∈ B.acG :=
      ⟨mem_univ _, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have eWb : B.cO z ∈ B.region (-B.epsilon⁻¹) 0 := by
      refine ⟨B.acj aVF, ?_⟩
      rw [B.aib aVF]
      exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    exact heq ▸ ⟨abH eWb, eWb.1⟩
  · let p := B.cO (q₀, B.epsilon⁻¹ / 2)
    obtain ⟨hpB, clJ⟩ := hpoint (B.epsilon⁻¹ / 2) (by constructor <;> linarith)
    have ecU : p ∈ B.region 0 B.epsilon⁻¹ :=
      ⟨hpB, by rw [clJ]; linarith, by rw [clJ]; linarith⟩
    refine ⟨p, mo ecU, fun N hN hpN q => ?_⟩
    have hs := N.pWJ B hN hB hpN
      (a := B.epsilon⁻¹ / 4) (b := 3 * B.epsilon⁻¹ / 4)
      (by linarith) (by linarith)
      ⟨hpB, by rw [clJ]; linarith, by rw [clJ]; linarith⟩
      (by rw [clJ]; linarith) (by rw [clJ]; linarith) q
    obtain ⟨z, hz, heq⟩ := hs
    have aVF : z ∈ B.acG :=
      ⟨mem_univ _, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have eWb : B.cO z ∈ B.region 0 B.epsilon⁻¹ := by
      refine ⟨B.acj aVF, ?_⟩
      rw [B.aib aVF]
      exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    exact heq ▸ ⟨mo eWb, eWb.1⟩
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem pWK
    (N P : d9 g) (hN : N.epsilon ≤ 1 / 200) (hP : P.epsilon ≤ 1 / 200)
    (q : aZ) (S : Set ℝ) (hS : IsPreconnected S)
    (hdom : S ⊆ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹)
    (o7 : ∀ s ∈ S, P.cO (q, s) ∈ N.carrier) :
    let f := fun t : ℝ => (N.dD (P.cO (q, t))).2
    (StrictMonoOn f S ∨ StrictAntiOn f S) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≤ b →
        (1 / 4 : ℝ) * (b - a) ≤ |f b - f a| ∧
          |f b - f a| ≤ (3 / 2 : ℝ) * (b - a) := by
  let f := fun t : ℝ => (N.dD (P.cO (q, t))).2
  have hsmooth (s : ℝ) (hs : s ∈ S) : ContDiffAt ℝ ∞ f s :=
    N.iof P q (hdom hs) (o7 s hs)
  have hcont : ContinuousOn f S :=
    fun s hs => (hsmooth s hs).continuousAt.continuousWithinAt
  have hcont' : ContinuousOn (deriv f) S := by
    intro s hs
    exact ((hsmooth s hs).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hderiv (s : ℝ) (hs : s ∈ S) :
      (1 / 4 : ℝ) ≤ |deriv f s| ∧ |deriv f s| ≤ (3 / 2 : ℝ) :=
    N.yc8 P hN hP q (hdom hs) (o7 s hs)
  have hne (s : ℝ) (hs : s ∈ S) : deriv f s ≠ 0 := by
    intro heq
    have h := (hderiv s hs).1
    rw [heq, abs_zero] at h
    norm_num at h
  refine ⟨?_, ?_⟩
  · rcases hS.mapsTo_Ioi_or_Iio hcont' hne with hpos | hneg
    · exact Or.inl (strictMonoOn_of_deriv_pos hS.ordConnected.convex hcont
        (fun s hs => hpos (interior_subset hs)))
    · exact Or.inr (strictAntiOn_of_deriv_neg hS.ordConnected.convex hcont
        (fun s hs => hneg (interior_subset hs)))
  · intro a ha b hb hab
    rcases hab.eq_or_lt with rfl | hab
    · simp
    have hI : Icc a b ⊆ S := hS.ordConnected.out ha hb
    obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope f hab (hcont.mono hI)
      (fun s hs => ((hsmooth s (hI (Ioo_subset_Icc_self hs))).differentiableAt
        (by simp)).differentiableWithinAt)
    have hd := hderiv c (hI (Ioo_subset_Icc_self hc))
    have hdiff : 0 < b - a := sub_pos.mpr hab
    have hmul : |f b - f a| = |deriv f c| * (b - a) := by
      rw [heq, abs_div, abs_of_pos hdiff]
      exact (div_mul_cancel₀ _ hdiff.ne').symm
    rw [hmul]
    exact ⟨mul_le_mul_of_nonneg_right hd.1 hdiff.le,
      mul_le_mul_of_nonneg_right hd.2 hdiff.le⟩
theorem yc9
    (N P : d9 g) (hN : N.epsilon ≤ 1 / 200) (hP : P.epsilon ≤ 1 / 200)
    (S : Set ℝ) (hS : IsPreconnected S)
    (hdom : S ⊆ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹)
    (o7 : ∀ (q : aZ) (s : ℝ), s ∈ S → P.cO (q, s) ∈ N.carrier)
    (hnontrivial : ∃ a ∈ S, ∃ b ∈ S, a < b) :
    let f := fun (q : aZ) (t : ℝ) =>
      (N.dD (P.cO (q, t))).2
    (∀ q, StrictMonoOn (f q) S) ∨ (∀ q, StrictAntiOn (f q) S) := by
  obtain ⟨a, ha, b, hb, hab⟩ := hnontrivial
  let f := fun (q : aZ) (t : ℝ) =>
    (N.dD (P.cO (q, t))).2
  have w8 (q : aZ) : StrictMonoOn (f q) S ∨ StrictAntiOn (f q) S :=
    (N.pWK P hN hP q S hS hdom (o7 q)).1
  have hcont (s : ℝ) (hs : s ∈ S) : Continuous (fun q : aZ => f q s) := by
    have hmap : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : aZ => N.dD (P.cO (q, s))) := by
      intro q
      exact (N.afX.contMDiffAt
        (N.rO.mem_nhds (o7 q s hs))).comp q
          (P.jLm (hdom hs) q)
    exact hmap.continuous.snd
  have hne (q : aZ) (_ : q ∈ (univ : Set aZ)) :
      f q b - f q a ≠ 0 := by
    rcases w8 q with h | h
    · exact (sub_pos.mpr (h ha hb hab)).ne'
    · exact (sub_neg.mpr (h ha hb hab)).ne
  rcases isPreconnected_univ.mapsTo_Ioi_or_Iio
      ((hcont b hb).sub (hcont a ha)).continuousOn hne with hpos | hneg
  · left
    intro q
    rcases w8 q with h | h
    · exact h
    · have hp : 0 < f q b - f q a := hpos (mem_univ q)
      have hn := h ha hb hab
      linarith
  · right
    intro q
    rcases w8 q with h | h
    · have hn : f q b - f q a < 0 := hneg (mem_univ q)
      have hp := h ha hb hab
      linarith
    · exact h
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem yct (C D : nJ g)
    (hC : C.epsilon ≤ 1 / 200) (hD : D.epsilon ≤ 1 / 200)
    {a : ℝ} (ha : a ∈ Ioo (-D.tZ.epsilon⁻¹) D.tZ.epsilon⁻¹)
    (sO : ∀ q : aZ,
      D.tZ.cO (q, a) ∈ C.j9.carrier) :
    ∃ e f : M ≃ₜ M, e '' C.carrier = C.carrier ∧ f '' D.carrier = D.carrier ∧
      e '' C.aa4 =
        range (fun q : aZ => D.tZ.cO (q, a)) ∧
      f '' D.aa4 =
        range (fun q : aZ => D.tZ.cO (q, a)) ∧
      C.vQ ⊆ e '' C.vQ := by
  obtain ⟨t, ht, eyh⟩ := C.l7R
  obtain ⟨h, li2, hdom, heq, _⟩ :=
    C.j9.gJT C.tZ
      (C.afa.trans_le hC) (C.aA0.trans_le hC) ht eyh
  obtain ⟨j, l7S, l7T, jeq, _⟩ :=
    C.j9.gJT D.tZ
      (C.afa.trans_le hC) (D.aA0.trans_le hD) ha sO
  have hh := li2.continuous
  have hj := l7S.continuous
  obtain ⟨r, hr, hrN, hbound⟩ := C.j9.bPw h hh hdom
  obtain ⟨s, hs, hsN, fZV⟩ := C.j9.bPw j hj l7T
  obtain ⟨b, hb, hbB, a0p⟩ :=
    C.tZ.bPw (fun _ => t) continuous_const (fun _ => ht)
  obtain ⟨d, hd, hdB, aHQ⟩ :=
    D.tZ.bPw (fun _ => a) continuous_const (fun _ => ha)
  let B := C.tZ.bv1 hb hbB (fun _ => t) continuous_const a0p
  let H := C.j9.bv1 hr hrN h hh hbound
  let J := C.j9.bv1 hs hsN j hj fZV
  let e := (B.trans H.symm).trans J
  let f := D.tZ.bv1 hd hdB (fun _ => a) continuous_const aHQ
  have auH {x : M} (hx : x ∉ C.j9.carrier) : H x = x :=
    C.j9.bXx hr hrN h hh hbound
      (fun hxK => hx (C.j9.bAR hrN hxK))
  have iAA {x : M} (hx : x ∉ C.j9.carrier) : H.symm x = x := by
    apply H.injective
    rw [H.apply_symm_apply, auH hx]
  have bXY {x : M} (hx : x ∉ C.j9.carrier) : J x = x :=
    C.j9.bXx hs hsN j hj fZV
      (fun hxK => hx (C.j9.bAR hsN hxK))
  have a4o : EqOn e id C.carrierᶜ := by
    intro x hx
    have fZW : B x = x := C.tZ.bXx hb hbB _ continuous_const
      a0p (fun hxK => hx (C.aEz
        (C.tZ.bAR hbB hxK)))
    have arW : x ∉ C.j9.carrier := fun arW => hx (C.aoh arW)
    change J (H.symm (B x)) = x
    rw [fZW, iAA arW, bXY arW]
  have byU : EqOn f id D.carrierᶜ := by
    intro x hx
    exact D.tZ.bXx hd hdB _ continuous_const aHQ
      (fun hxK => hx (D.aEz
        (D.tZ.bAR hdB hxK)))
  have ewN : e '' C.carrier = C.carrier := by
    have hi := a4o.image_eq_self
    rw [e.image_compl] at hi
    exact compl_injective hi
  have dal : f '' D.carrier = D.carrier := by
    have hi := byU.image_eq_self
    rw [f.image_compl] at hi
    exact compl_injective hi
  have a8c : B '' C.aa4 =
      range (fun q : aZ => C.tZ.cO (q, t)) := by
    rw [C.ar5]
    exact C.tZ.b1S hb hbB _ continuous_const a0p
  have bUh : H '' C.j9.lK =
      range (fun q => C.j9.cO (q, h q)) :=
    C.j9.b1S hr hrN h hh hbound
  have bQh : J '' C.j9.lK =
      range (fun q => C.j9.cO (q, j q)) :=
    C.j9.b1S hs hsN j hj fZV
  have l7U : H.symm '' (B '' C.aa4) = C.j9.lK := by
    rw [a8c, heq, ← bUh]
    exact H.toEquiv.symm_image_image C.j9.lK
  refine ⟨e, f, ewN, dal, ?_, ?_, ?_⟩
  · change (J ∘ (H.symm ∘ B)) '' C.aa4 = _
    rw [image_comp, image_comp, l7U, bQh, ← jeq]
  · rw [D.ar5]
    exact D.tZ.b1S hd hdB _ continuous_const aHQ
  · intro x hx
    obtain ⟨y, hy, hBy⟩ := C.l7V
      hb hbB (fun _ => t) continuous_const a0p eyh hx
    have arW : x ∉ C.j9.carrier := disjoint_left.mp C.byD hx
    refine ⟨y, hy, ?_⟩
    change J (H.symm (B y)) = x
    rw [hBy, iAA arW, bXY arW]
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem pWc
    (X : Set M) (hX : IsPreconnected X)
    (hcover : ∀ x ∈ X, ∃ N : d9 g, N.epsilon ≤ 1 / 200 ∧ N.center = x)
    (N₀ N₁ : d9 g) (hN₀ : N₀.epsilon ≤ 1 / 200) (hN₁ : N₁.epsilon ≤ 1 / 200)
    (hx₀ : N₀.center ∈ X) (hx₁ : N₁.center ∈ X) :
    ∃ (D : Qk (𝓡 3) (𝓡 3) M M ∞) (K : Set M), Ql K ∧
      (∀ x, x ∉ K → D x = x) ∧ D '' N₀.lK = N₁.lK := by
  let R (N P : d9 g) : Prop :=
    ∃ (D : Qk (𝓡 3) (𝓡 3) M M ∞) (K : Set M), Ql K ∧
      (∀ x, x ∉ K → D x = x) ∧ D '' N.lK = P.lK
  have hrefl (N : d9 g) : R N N :=
    ⟨Diffeomorph.refl (𝓡 3) M ∞, ∅, isCompact_empty, fun _ _ => rfl, by simp⟩
  have hsymm {N P : d9 g} (h : R N P) : R P N := by
    obtain ⟨D, K, hK, hfix, hs⟩ := h
    refine ⟨D.symm, K, hK, ?_, ?_⟩
    · intro x hx
      exact (congrArg D.symm (hfix x hx)).symm.trans (D.symm_apply_apply x)
    · rw [← hs]
      exact D.toEquiv.symm_image_image _
  have adx {N P Q : d9 g} (hNP : R N P) (hPQ : R P Q) : R N Q := by
    obtain ⟨D, K, hK, aUU, hD⟩ := hNP
    obtain ⟨E, L, hL, ec5, hE⟩ := hPQ
    refine ⟨D.trans E, K ∪ L, hK.union hL, ?_, ?_⟩
    · intro x hx
      change E (D x) = x
      rw [aUU x (fun h => hx (Or.inl h)), ec5 x (fun h => hx (Or.inr h))]
    · change (E ∘ D) '' N.lK = Q.lK
      rw [image_comp, hD, hE]
  have hlocal (N P : d9 g) (hN : N.epsilon ≤ 1 / 200)
      (hP : P.epsilon ≤ 1 / 200) (hcenter : P.center ∈ N.carrier) : R N P := by
    obtain ⟨D, K, hK, _, hfix, hs⟩ :=
      P.pV9 N hP hN hcenter
    exact ⟨D, K, hK, hfix, hs⟩
  have agG (N : d9 g) : N.center ∈ N.carrier :=
    N.abQ N.aay
  let good : Set X := {x | ∃ N : d9 g,
    N.epsilon ≤ 1 / 200 ∧ N.center = x ∧ R N₀ N}
  have adX : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨N, hN, hNx, hRN⟩
    have hxV : (x : M) ∈ N.carrier := hNx ▸ agG N
    apply mem_of_superset ((N.rO.preimage continuous_subtype_val).mem_nhds hxV)
    intro y hy
    obtain ⟨P, hP, hPy⟩ := hcover y y.property
    exact ⟨P, hP, hPy, adx hRN (hlocal N P hN hP (hPy.symm ▸ hy))⟩
  have hbad : IsOpen goodᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨N, hN, hNx⟩ := hcover x x.property
    have hnot : ¬ R N₀ N := fun h => hx ⟨N, hN, hNx, h⟩
    have hxV : (x : M) ∈ N.carrier := hNx ▸ agG N
    apply mem_of_superset ((N.rO.preimage continuous_subtype_val).mem_nhds hxV)
    intro y hy hgy
    obtain ⟨P, hP, hPy, hRP⟩ := hgy
    exact hnot (adx hRP (hsymm (hlocal N P hN hP (hPy.symm ▸ hy))))
  let : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hX
  have hall : good = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hbad, adX⟩
    ⟨⟨N₀.center, hx₀⟩, N₀, hN₀, rfl, hrefl N₀⟩
  have exP : (⟨N₁.center, hx₁⟩ : X) ∈ good := hall ▸ mem_univ _
  obtain ⟨N, hN, hNx, hRN⟩ := exP
  have l4i : N.center = N₁.center := hNx
  exact adx hRN (hlocal N N₁ hN hN₁ (l4i ▸ agG N))
end PoincareMT.d9
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
namespace aaz
theorem ycr :
    ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε)
        (P : d9 g), ε ≤ (1 / 200) → P.epsilon = ε →
        ∀ a ∈ C.shape.active, (C.b9 a).IsSeparating →
        (C.b9 a).region (-ε⁻¹) (-ε⁻¹ / 2) ⊆ P.carrier →
        P.carrier ∩ (C.b9 a).carrier ⊆
          P.region (-ε⁻¹ / 2) ε⁻¹ ∩ (C.b9 a).region (-ε⁻¹) (ε⁻¹ / 2) →
        ∀ j ∈ C.shape.active, a ≤ j →
          Disjoint (C.b9 j).carrier (P.region (-ε⁻¹) (-ε⁻¹ / 2)) := by
  intro M _ _ _ _ _ _ _ g ε C P hε heP a ha hsep hneg ars j hj haj
  have heA := C.aaX a ha
  have aqp : 0 < ε := heA ▸ (C.b9 a).epsilon_pos
  have hi := inv_pos.mpr aqp
  rcases eq_or_lt_of_le haj with rfl | haj
  · apply disjoint_left.mpr
    intro x hxA hxP
    exact (not_lt_of_ge (ars ⟨hxP.1, hxA⟩).1.2.1.le) hxP.2.2
  have aaD : Ioc a j ⊆ C.shape.active :=
    fun i hi => C.shape.cIw.out ha hj ⟨hi.1.le, hi.2⟩
  let T : Set M := ⋃ i ∈ Ioc a j, (C.b9 i).carrier
  have hT : IsPreconnected T := (C.jXE
    (show (Ioc a j).Nonempty from ⟨j, haj, le_rfl⟩) inferInstance aaD).2
  obtain ⟨c, hc, kO⟩ := C.fhQ ha (Finset.Ioc a j)
    (fun i hi => ⟨aaD (Finset.mem_Ioc.mp hi), (Finset.mem_Ioc.mp hi).1⟩)
    (b := -ε⁻¹ / 2) (by linarith)
  obtain ⟨s, bkN, hsc⟩ := exists_between hc.1
  have hs : s ∈ Ioo (-(C.b9 a).epsilon⁻¹) (C.b9 a).epsilon⁻¹ := by
    rw [heA]
    exact ⟨bkN, by linarith [hc.2]⟩
  have hsq : s < -(C.b9 a).epsilon⁻¹ / 2 := by rw [heA]; exact hsc.trans hc.2
  have aRG (q : aZ) : (C.b9 a).cO (q, s) ∈ P.carrier := by
    apply hneg
    refine ⟨(C.b9 a).acj ⟨mem_univ _, hs⟩, ?_⟩
    rw [(C.b9 a).aib ⟨mem_univ _, hs⟩]
    exact ⟨bkN, hsc.trans hc.2⟩
  obtain ⟨f, hf, hdom, hrange, _⟩ := d9.gJT P (C.b9 a)
    (heP.symm ▸ hε) (heA.symm ▸ hε) hs aRG
  have l7M : P.carrier ∩ (C.b9 a).carrier ⊆
      P.region (-P.epsilon⁻¹ / 2) P.epsilon⁻¹ ∩
        (C.b9 a).region (-(C.b9 a).epsilon⁻¹) ((C.b9 a).epsilon⁻¹ / 2) := by
    simpa only [heP, heA] using ars
  have hdisj := P.l7N (C.b9 a) f hf.continuous hdom
    hs hrange l7M
  have jG := P.l7O (C.b9 a) f hf.continuous hdom
    s hs hsq hrange.symm (by simpa only [heA] using hneg) hdisj
  have foB : Disjoint T
      (range (fun q : aZ => (C.b9 a).cO (q, s))) := by
    apply disjoint_left.mpr
    rintro x hx ⟨q, rfl⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    apply disjoint_left.mp (kO i (Finset.mem_Ioc.mpr hi)) hxi
    refine ⟨(C.b9 a).acj ⟨mem_univ _, hs⟩, ?_⟩
    rw [(C.b9 a).aib ⟨mem_univ _, hs⟩]
    exact ⟨bkN, hsc⟩
  have fZU : Disjoint (P.bUg f)
      (range (fun q : aZ => (C.b9 a).cO (q, s))) := by
    rw [hrange]
    apply disjoint_left.mpr
    intro x hx bTk
    exact (ne_of_lt hx.2) ((P.dcq f hdom).mp bTk).2
  have hpos : (C.b9 a).region ((C.b9 a).epsilon⁻¹ / 2) (C.b9 a).epsilon⁻¹ ⊆ T := by
    rw [heA]
    have hnext : a + 1 ∈ Ioc a j := ⟨by omega, by omega⟩
    intro x hx
    exact mem_iUnion₂.mpr ⟨a + 1, hnext,
      (C.aBY a ha (aaD hnext)).1 hx⟩
  have hTV := (C.b9 a).pWC hsep hT
    (P.l7P f hf.continuous hdom).2
    (show s ∈ Ioo (-(C.b9 a).epsilon⁻¹) 0 from ⟨hs.1, by rw [heA] at hsq; linarith⟩)
    foB fZU jG hpos
  have aiw : P.region (-ε⁻¹) (-ε⁻¹ / 2) ⊆ P.bUg f := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have l7Q : P.cO ((P.dD x).1, f (P.dD x).1) ∈
        (C.b9 a).carrier := by
      have hm : P.cO ((P.dD x).1, f (P.dD x).1) ∈
          range (fun q : aZ => (C.b9 a).cO (q, s)) :=
        hrange.symm ▸ mem_range_self (P.dD x).1
      obtain ⟨q, hq⟩ := hm
      rw [← hq]
      exact (C.b9 a).acj ⟨mem_univ _, hs⟩
    have hz : ((P.dD x).1, f (P.dD x).1) ∈ P.acG :=
      ⟨mem_univ _, hdom _⟩
    have nW := (ars ⟨P.acj hz, l7Q⟩).1.2.1
    rw [P.aib hz] at nW
    exact hx.2.2.trans nW
  exact hTV.mono (fun x hx => mem_iUnion₂.mpr ⟨j, ⟨haj, le_rfl⟩, hx⟩) aiw
theorem ycp :
    ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ (1 / 200) → (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
        ∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active, i < j →
          Disjoint (C.b9 j).carrier ((C.b9 i).region (-ε⁻¹) (-ε⁻¹ / 2)) := by
  intro M _ _ _ _ _ _ _ g ε C hε hsep i hi j hj hij
  have hnext : i + 1 ∈ C.shape.active :=
    C.shape.cIw.out hi hj ⟨by omega, by omega⟩
  exact ycr C (C.b9 i) hε (C.aaX i hi) (i + 1) hnext (hsep _ hnext)
    (C.aBY i hi hnext).2
    (C.aGi i hi hnext) j hj (by omega)
end aaz
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem fObₚ
    {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    {z : e8} (hz : z ∈ N.acG) :
    Function.Injective (mfderiv CylModel (𝓡 3) N.cO z) := by
  have hh := mfderiv_comp z
    ((N.afX.contMDiffAt
      (N.rO.mem_nhds (N.acj hz))).mdifferentiableAt (by simp))
    ((N.acz.contMDiffAt
      (N.aJf.mem_nhds hz)).mdifferentiableAt (by simp))
  have heq : N.dD ∘ N.cO =ᶠ[𝓝 z] id := by
    filter_upwards [N.aJf.mem_nhds hz] with w hw
    exact N.aib hw
  rw [heq.mfderiv_eq, mfderiv_id] at hh
  have hleft (v : Qi CylModel z) :
      mfderiv (𝓡 3) CylModel N.dD (N.cO z)
        (mfderiv CylModel (𝓡 3) N.cO z v) = v :=
    (congrArg (fun L => L v) hh).symm
  intro v w hvw
  rw [← hleft v, ← hleft w, hvw]
theorem yci :
    ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ 1 / 200 → B.epsilon ≤ 1 / 200 →
        ∀ s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹,
        (∀ q : aZ, B.cO (q, s) ∈ A.carrier) →
        ∃ (r : ℝ) (D : Qk CylModel CylModel
            e8 e8 ∞)
          (F : e8 → e8),
          0 < r ∧ Qj CylModel CylModel ∞ F ∧
          (∀ p : e8, (D p).2 = p.2) ∧
          (∀ p : e8, (F p).1 = p.1) ∧
          (∀ p : e8, F p ∈ A.acG) ∧
          (∀ q : aZ, deriv (fun t : ℝ => (F (q, t)).2) 0 ≠ 0) ∧
          ∀ t : ℝ, |t| < r →
            s + t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ ∧
            (∀ q : aZ, B.cO (q, s + t) ∈ A.carrier) ∧
            ∀ q : aZ, F (q, t) =
              A.dD (B.cO ((D.symm (q, t)).1, s + t)) := by
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc
  obtain ⟨R, D, hR, axY, bIX⟩ := yce A B hA hB s hs hc
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : 2 * r < R := by dsimp [r]; linarith
  let b : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  let σ : ℝ → ℝ := fun t => t * b t
  have hσ : ContDiff ℝ ∞ σ := contDiff_id.mul b.contDiff
  have bCU (t : ℝ) (ht : |t| < r) : σ t = t := by
    have hb : b t = 1 := b.one_of_mem_closedBall
      (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht.le)
    simp only [σ, hb, mul_one]
  have b1y (t : ℝ) : |σ t| < R := by
    by_cases ht : |t| < 2 * r
    · have hle : |σ t| ≤ |t| := by
        dsimp [σ]
        rw [abs_mul, abs_of_nonneg b.nonneg]
        nlinarith [b.le_one (x := t), abs_nonneg t]
      exact hle.trans_lt (ht.trans hrR)
    · have hb : b t = 0 := b.zero_of_le_dist
        (by simpa [Real.dist_eq] using le_of_not_gt ht)
      simpa [σ, hb] using hR
  have d8P (p : e8) : (D.symm p).2 = p.2 := by
    simpa only [D.apply_symm_apply] using (axY (D.symm p)).symm
  have hbound (t : ℝ) := (bIX (σ t) (b1y t)).1
  have hcont (t : ℝ) := (bIX (σ t) (b1y t)).2.1
  have hagree (t : ℝ) := (bIX (σ t) (b1y t)).2.2
  let S : e8 → e8 := fun p => (p.1, σ p.2)
  have hS : Qj CylModel CylModel ∞ S :=
    contMDiff_fst.prodMk (hσ.contMDiff.comp contMDiff_snd)
  let bp : e8 → e8 :=
    fun p => ((D.symm (S p)).1, s + σ p.2)
  have hbp : Qj CylModel CylModel ∞ bp :=
    (contMDiff_fst.comp (D.symm.contMDiff.comp hS)).prodMk
      (contMDiff_const.add (hσ.contMDiff.comp contMDiff_snd))
  have d8Q (p : e8) : bp p ∈ B.acG :=
    ⟨mem_univ _, hbound p.2⟩
  have a5y (p : e8) : B.cO (bp p) ∈ A.carrier :=
    hcont p.2 (D.symm (S p)).1
  have hB : Qj CylModel (𝓡 3) ∞ (fun p => B.cO (bp p)) := by
    intro p
    exact (B.acz.contMDiffAt
      (B.aJf.mem_nhds (d8Q p))).comp p hbp.contMDiffAt
  let F : e8 → e8 :=
    fun p => A.dD (B.cO (bp p))
  have hF : Qj CylModel CylModel ∞ F := by
    intro p
    exact (A.afX.contMDiffAt
      (A.rO.mem_nhds (a5y p))).comp p hB.contMDiffAt
  have ct1 (p : e8) : (F p).1 = p.1 := by
    have hh := hagree p.2 (D.symm (S p)).1
    have hpair : ((D.symm (S p)).1, σ p.2) = D.symm (S p) :=
      Prod.ext rfl (d8P (S p)).symm
    rw [hpair, D.apply_symm_apply] at hh
    exact hh.symm
  refine ⟨r, D, F, hr, hF, axY, ct1,
    (fun p => A.aa3 _ (a5y p)), ?_, ?_⟩
  · intro q
    apply aOB.jEc F hF ct1 (q, 0)
    let T : Qk CylModel CylModel e8 e8 ∞ :=
      { toEquiv := (Equiv.refl aZ).prodCongr (Equiv.addLeft s)
        contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_const.add contMDiff_snd)
        contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_const.add contMDiff_snd) }
    have igT : bp = fun p => T (D.symm (S p)) := by
      funext p
      exact Prod.ext rfl (congrArg (s + ·) (d8P (S p))).symm
    have hSe : S =ᶠ[𝓝 (q, (0 : ℝ))] id := by
      have hn : {p : e8 | |p.2| < r} ∈ 𝓝 (q, (0 : ℝ)) :=
        (isOpen_lt continuous_snd.abs continuous_const).mem_nhds (by simpa using hr)
      filter_upwards [hn] with p hp
      exact Prod.ext rfl (bCU p.2 hp)
    have igV : Function.Injective (mfderiv CylModel CylModel bp (q, 0)) := by
      rw [igT]
      have heq : (fun p => T (D.symm (S p))) =ᶠ[𝓝 (q, (0 : ℝ))]
          fun p => T (D.symm p) := hSe.fun_comp (fun p => T (D.symm p))
      rw [heq.mfderiv_eq]
      exact ((D.symm.trans T).mfderivToContinuousLinearEquiv (by simp) (q, 0)).injective
    have igW : Function.Injective
        (mfderiv CylModel (𝓡 3) (fun p => B.cO (bp p)) (q, 0)) := by
      change Function.Injective (mfderiv CylModel (𝓡 3) (B.cO ∘ bp) (q, 0))
      rw [mfderiv_comp (q, (0 : ℝ))
        ((B.acz.contMDiffAt
          (B.aJf.mem_nhds (d8Q (q, 0)))).mdifferentiableAt (by simp))
        (hbp.mdifferentiableAt (by simp))]
      exact (fObₚ B (d8Q (q, 0))).comp igV
    have dmc : Function.Injective (mfderiv (𝓡 3) CylModel A.dD
        (B.cO (bp (q, 0)))) := by
      intro v w hvw
      have hv := A.c1h (a5y (q, 0)) v
      have hw := A.c1h (a5y (q, 0)) w
      rw [← hv, ← hw, hvw]
    change Function.Injective (mfderiv CylModel CylModel
      (A.dD ∘ (fun p => B.cO (bp p))) (q, 0))
    rw [mfderiv_comp (q, (0 : ℝ))
      ((A.afX.contMDiffAt
        (A.rO.mem_nhds (a5y (q, 0)))).mdifferentiableAt (by simp))
      (hB.mdifferentiableAt (by simp))]
    exact dmc.comp igW
  · intro t ht
    refine ⟨?_, ?_, ?_⟩
    · simpa only [bCU t ht] using hbound t
    · intro q
      simpa only [bCU t ht] using hcont t q
    · intro q
      simp only [F, bp, S, bCU t ht]
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.aaz
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M} {ε : ℝ}
theorem iAt
    (C : aaz g ε) (hε : ε ≤ 1 / 200)
    (i : ℤ) (hi : i ∈ C.shape.active) (j : ℤ) (hj : j ∈ C.shape.active) :
    ∃ (D : Qk (𝓡 3) (𝓡 3) M M ∞) (K : Set M),
      Ql K ∧ K ⊆ C.aeA ∧ (∀ x, x ∉ K → D x = x) ∧
      D '' (C.aeA : Set M) = C.aeA ∧
      D '' (C.b9 i).lK = (C.b9 j).lK := by
  let R (i j : ℤ) : Prop :=
    ∃ (D : Qk (𝓡 3) (𝓡 3) M M ∞) (K : Set M),
      Ql K ∧ K ⊆ C.aeA ∧ (∀ x, x ∉ K → D x = x) ∧
      D '' (C.b9 i).lK = (C.b9 j).lK
  have hrefl (i : ℤ) : R i i :=
    ⟨Diffeomorph.refl (𝓡 3) M ∞, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl, by simp⟩
  have hsymm {i j : ℤ} (h : R i j) : R j i := by
    obtain ⟨D, K, hK, hKU, hfix, hs⟩ := h
    refine ⟨D.symm, K, hK, hKU, ?_, ?_⟩
    · intro x hx
      exact (congrArg D.symm (hfix x hx)).symm.trans (D.symm_apply_apply x)
    · rw [← hs]
      exact D.toEquiv.symm_image_image _
  have adx {i j k : ℤ} (hij : R i j) (hjk : R j k) : R i k := by
    obtain ⟨D, K, hK, hKU, aUU, hD⟩ := hij
    obtain ⟨F, L, hL, hLU, arE, hF⟩ := hjk
    refine ⟨D.trans F, K ∪ L, hK.union hL, union_subset hKU hLU, ?_, ?_⟩
    · intro x hx
      change F (D x) = x
      rw [aUU x (fun h => hx (Or.inl h)), arE x (fun h => hx (Or.inr h))]
    · change (F ∘ D) '' (C.b9 i).lK = (C.b9 k).lK
      rw [image_comp, hD, hF]
  have hsub (i : ℤ) (hi : i ∈ C.shape.active) :
      (C.b9 i).carrier ⊆ (C.aeA : Set M) :=
    fun _ hx => mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
  have hadj (i : ℤ) (hi : i ∈ C.shape.active) (hi' : i + 1 ∈ C.shape.active) :
      R i (i + 1) := by
    have he := C.aaX i hi
    have he' := C.aaX (i + 1) hi'
    have iy8 : 0 < ε⁻¹ := inv_pos.mpr (he ▸ (C.b9 i).epsilon_pos)
    let a : ℝ := (3 / 4 : ℝ) * ε⁻¹
    have ha : a ∈ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹ := by
      rw [he]
      dsimp [a]
      constructor <;> linarith
    have hmem (q : aZ) : (C.b9 i).cO (q, a) ∈
        (C.b9 (i + 1)).carrier := by
      apply (C.aBY i hi hi').1
      refine ⟨(C.b9 i).acj ⟨mem_univ _, ha⟩, ?_⟩
      rw [(C.b9 i).aib ⟨mem_univ _, ha⟩]
      change a ∈ Ioo (ε⁻¹ / 2) ε⁻¹
      dsimp [a]
      constructor <;> linarith
    obtain ⟨D, K, hK, hKU, hfix, hs⟩ :=
      (C.b9 (i + 1)).jXy
        (C.b9 i) (he'.symm ▸ hε) (he.symm ▸ hε) ha hmem
    exact ⟨D, K, hK, hKU.trans (union_subset (hsub _ hi') (hsub _ hi)), hfix, hs⟩
  have hle (i j : ℤ) (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active)
      (hij : i ≤ j) : R i j := by
    have hn : ∀ n : ℕ, i + (n : ℤ) ∈ C.shape.active → R i (i + (n : ℤ)) := by
      intro n
      induction n with
      | zero => simpa using fun _ => hrefl i
      | succ n ih =>
        intro hn
        have hmid : i + (n : ℤ) ∈ C.shape.active :=
          C.shape.cIw.out hi hn ⟨by omega, by omega⟩
        have hnext : i + (n : ℤ) + 1 ∈ C.shape.active := by simpa [add_assoc] using hn
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
          adx (ih hmid) (hadj (i + (n : ℤ)) hmid hnext)
    have heq : i + ((j - i).toNat : ℤ) = j := by omega
    simpa only [heq] using hn (j - i).toNat (heq.symm ▸ hj)
  have hR : R i j := by
    obtain hij | hji := le_total i j
    · exact hle i j hi hj hij
    · exact hsymm (hle j i hj hi hji)
  obtain ⟨D, K, hK, hKU, hfix, hs⟩ := hR
  exact ⟨D, K, hK, hKU, hfix,
    aEd.fn5 D.toHomeomorph
      (fun x hx => hfix x (fun h => hx (hKU h))), hs⟩
end PoincareMT.aaz
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
private theorem xUP
    {q R M c T a s : ℝ} (hq : 0 < q) (hR : 0 < R) (hM : 0 < M)
    (hc : 0 < c) (hcM : c ≤ 1 / (4 * M)) (b2d : R ≤ M * q)
    (hac : a ≤ -T + c) (hs : s ∈ Icc (-(T + c)) a) :
    (s - a) * R / q ∈ Icc (-(1 / 2 : ℝ)) 0 := by
  have jVW : c * (4 * M) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4 * M)).mp hcM
  have hslope : (a - s) * R ≤ 2 * c * (M * q) := by
    calc
      (a - s) * R ≤ (2 * c) * R :=
        mul_le_mul_of_nonneg_right (by linarith [hs.1]) hR.le
      _ ≤ 2 * c * (M * q) := mul_le_mul_of_nonneg_left b2d (by positivity)
  have kF : 2 * c * (M * q) ≤ q / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right jVW hq.le]
  refine ⟨(le_div_iff₀ hq).mpr ?_,
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) hR.le) hq.le⟩
  nlinarith [hslope.trans kF]
theorem xUQ
    (jo : kD.{u}) :
    ∃ atS K : ℝ, 0 < atS ∧ atS ≤ 1 / 200 ∧ 0 < K ∧
      ∀ {M B c : ℝ}, 0 < M → 0 ≤ B → K * M ≤ B →
        0 < c → c ≤ 1 / (4 * M) →
      ∀ {F : uO.{u}} {C : l5.{u}}
        {origin q T a : ℝ} {U W : Set C.carrier},
      ∀ (e : abI F C origin q (Icc (-T) 0) W),
        IsOpen U → IsOpen W → U.Nonempty → Ql (closure U) → closure U ⊆ W →
      ∀ (hTc : c ≤ T) (ha : -T < a) (hac : a ≤ -T + c),
        (∀ s hs x, x ∈ W → F.scalar (e.aaF s hs x) ≤ M * q) →
        (∀ s hs x, x ∈ W → |F.aPX (e.aaF s hs x)| ≤ B * q) →
        (∀ s hs x, x ∈ W → chx F
          (e.aaF s hs x) bMH 1) →
        (∀ x ∈ closure U, ∃ epsilon, epsilon ≤ atS ∧
          ∃ N : zS F (origin + a / q) epsilon,
            N.center = e.forward a ⟨ha.le, by linarith⟩ x) →
        ∃ g : abI F C origin q (Icc (-(T + c)) 0) U,
          (∀ s (hs : s ∈ Icc (-T) 0) x, x ∈ U →
            g.aaF s ⟨by linarith [hs.1], hs.2⟩ x = e.aaF s hs x) ∧
          (∀ s hs x, x ∈ U → F.scalar (g.aaF s hs x) ≤ M * q) ∧
          (∀ s hs x, x ∈ U → |F.aPX (g.aaF s hs x)| ≤ B * q) ∧
          (∀ s hs x, x ∈ U → chx F
            (g.aaF s hs x) bMH 1) := by
  obtain ⟨baE, K, bbN, c9O, hK, a7D⟩ :=
    xUR jo
  obtain ⟨exK, l3A, _hNCsmall, hNC⟩ :=
    pQn.{u}
  refine ⟨min baE exK, K, lt_min bbN l3A,
    (min_le_left _ _).trans c9O, hK, ?_⟩
  intro M B c hM hB hKM hc hcM F C origin q T a U W e hU hW hne hcompact hKW
    hTc ha hac hscalar kq ark ach
  obtain ⟨g, bMI, jVX, xUS⟩ := a7D hM hB hKM hc hcM e hU hW hne
    hcompact hKW hTc ha hac hscalar kq (fun x hx => by
      obtain ⟨epsilon, hepsilon, N, hcenter⟩ := ach x hx
      exact ⟨epsilon, hepsilon.trans (min_le_left _ _), N, hcenter⟩)
  refine ⟨g, bMI, jVX, xUS, ?_⟩
  intro s hs x hx
  have hxW : x ∈ W := hKW (subset_closure hx)
  by_cases cva : -T ≤ s
  · have hso : s ∈ Icc (-T) 0 := ⟨cva, hs.2⟩
    rw [bMI s hso x hx]
    exact ark s hso x hxW
  · have hsa : s ≤ a := by linarith
    have ha0 : a ≤ 0 := by linarith
    have bjy : a ∈ Icc (-T) 0 := ⟨ha.le, ha0⟩
    obtain ⟨epsilon, hepsilon, N, hcenter⟩ := ach x (subset_closure hx)
    have b2d : N.scale⁻¹ ^ 2 ≤ M * q := by
      have jg : N.scale =
          (Real.sqrt ((F.connection (origin + a / q)).aF N.center))⁻¹ := by
        rw [N.bII, neg_div, Real.rpow_neg N.aiy.le,
          Real.sqrt_eq_rpow]
      rw [jg, inv_inv, Real.sq_sqrt N.aiy.le, hcenter]
      exact hscalar a bjy x hxW
    have l3B : ∀ r ∈ Icc (-(T + c)) a,
        (r - a) * (N.scale⁻¹ ^ 2) / q ∈ Icc (-(1 / 2 : ℝ)) 0 :=
      fun r hr => xUP e.iO
        (sq_pos_of_pos (inv_pos.mpr N.iO)) hM hc hcM b2d hac hr
    have baO : ∀ r ∈ Icc (-(T + c)) a,
        (r - a) * (N.scale⁻¹ ^ 2) / q ∈ Ioc (-1) 0 := by
      intro r hr
      exact ⟨lt_of_lt_of_le (by norm_num) (l3B r hr).1, (l3B r hr).2⟩
    let V := W ∩ (e.forward a bjy) ⁻¹' N.carrier
    let d : abI F C origin q (Icc (-(T + c)) a) V :=
      jVY e hW bjy N baO
    have hxV : x ∈ V := by
      refine ⟨hxW, ?_⟩
      change e.forward a bjy x ∈ N.carrier
      rw [← hcenter]
      exact N.abQ N.aay
    have l3C : a ∈ Icc (-(T + c)) a := ⟨by linarith, le_rfl⟩
    have iyK : a ∈ Icc (-(T + c)) 0 := ⟨by linarith, ha0⟩
    have xUT : d.aaF a l3C x = e.aaF a bjy x := by
      rw [eVH]
      have hid (r : ℝ) (hr : r ∈ Ioc (-1) 0) (hr0 : r = 0) :
          N.alC.aaF r hr (e.forward a bjy x) = e.aaF a bjy x := by
        subst r
        change N.alC.aaF 0 hr (e.forward a bjy x) =
          (⟨origin + a / q, e.forward a bjy x⟩ : F.point)
        exact N.bWY hr (e.forward a bjy x) hxV.2
      exact hid _ _ (by ring)
    have axB : g.aaF a iyK x = d.aaF a l3C x :=
      (bMI a bjy x hx).trans xUT.symm
    have aap := jVZ g d ordConnected_Icc ordConnected_Icc
      hx hxV iyK l3C axB s hs ⟨hs.1, hsa⟩
    rw [aap, eVH, ← hcenter]
    exact hNC N (hepsilon.trans (min_le_right _ _))
      (baO s ⟨hs.1, hsa⟩) (l3B s ⟨hs.1, hsa⟩).1
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
theorem xVF
    (jo : kD.{u}) :
    ∃ dqU ddQ : ℝ, 0 < dqU ∧ dqU ≤ 1 / 200 ∧ 0 < ddQ ∧
      ∀ {S : aew.{u}} {M B c : ℝ},
        0 < M → 0 ≤ B → ddQ * M ≤ B → 0 < c → c ≤ 1 / (4 * M) →
        (∀ k, da2 (S.flow k)) →
        bT0 S →
        (∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop, ∀ x ∈ S.aj2 k A,
          (S.flow k).scalar ⟨(S.base k).1, x⟩ ≤ M * S.scale k) →
        (∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop, ∀ x ∈ closure (S.aj2 k A),
          ∃ epsilon, epsilon ≤ dqU ∧
            ∃ N : zS (S.flow k) (S.base k).1 epsilon,
              N.center = x) →
        ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
          (∃ e : aJN S k A c B eta,
            (∀ s hs x, x ∈ S.aj2 k A →
              (S.flow k).scalar (e.embedding.aaF s hs x) ≤ M * S.scale k) ∧
            (∀ s hs x, x ∈ S.aj2 k A → chx
              (S.flow k) (e.embedding.aaF s hs x) bMH 1)) ∧
          Nonempty (bAW S k A c bMH 1) := by
  obtain ⟨dqU, ddQ, oQ, dnS, hK, aqD⟩ :=
    xV7 jo
  refine ⟨dqU, ddQ, oQ, dnS, hK, ?_⟩
  intro S M B c hM hB hKM hc hcM ajQ hcompact hscalar aHH A hA eta jh
  filter_upwards [hcompact A hA, hscalar (A + 1) (by linarith), aHH A hA,
    S.bts.eventually (eventually_ge_atTop
      (Real.exp (4 + M / (2 * eta)) / eta))] with k xV9 xWa xWb xWc
  let g := (S.flow k).metric (S.base k).1
  let : Bundle.RiemannianBundle
      (Qi (𝓡 3) : ((S.flow k).slice (S.base k).1).carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qi (𝓡 3) : ((S.flow k).slice (S.base k).1).carrier → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace ((S.flow k).slice (S.base k).1).carrier :=
    EMetricSpace.ofRiemannianMetric (𝓡 3) _
  have hq : 0 < S.scale k := S.aez k
  have yT : 0 < Real.sqrt (S.scale k) := Real.sqrt_pos.mpr hq
  have hr : 0 < A / Real.sqrt (S.scale k) := div_pos hA yT
  have hr' : 0 < (A + 1) / Real.sqrt (S.scale k) := div_pos (by linarith) yT
  have hU : IsOpen (S.aj2 k A) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hW : IsOpen (S.aj2 k (A + 1)) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hne : (S.aj2 k A).Nonempty := by
    refine ⟨(S.base k).2, ?_⟩
    change edist (S.base k).2 (S.base k).2 < ENNReal.ofReal (A / Real.sqrt (S.scale k))
    simpa only [edist_self] using ENNReal.ofReal_pos.mpr hr
  have hKW : closure (S.aj2 k A) ⊆ S.aj2 k (A + 1) := by
    have hclosure : closure (S.aj2 k A) ⊆
        {x | g.edist (S.base k).2 x ≤ ENNReal.ofReal (A / Real.sqrt (S.scale k))} := by
      apply closure_minimal
      · intro x hx
        exact (show g.edist (S.base k).2 x < ENNReal.ofReal (A / Real.sqrt (S.scale k))
          from hx).le
      · exact isClosed_le (continuous_const.edist continuous_id) continuous_const
    intro x hx
    exact (hclosure hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr').mpr
      ((div_lt_div_iff_of_pos_right yT).mpr (by linarith)))
  obtain ⟨d, hzero, pQE, lK0, pQF⟩ := aqD hM hB hKM hc hcM hq
    hU hW hne xV9 hKW xWa xWb
  let e : aJN S k A c B eta := {
    embedding := d
    aL2 := hzero
    apC := lK0
    bA1 := fun s hs x hx =>
      pQr (ajQ k) hM hq jh xWc
        (d.aaF s hs x) (pQE s hs x hx) }
  let slab : bAW S k A c bMH 1 := {
    embedding := iyH d Ioc_subset_Icc_self
    aL2 := fun hz x hx => hzero (Ioc_subset_Icc_self hz) x hx
    asd := fun s hs x hx => pQF s (Ioc_subset_Icc_self hs) x hx }
  exact ⟨⟨e, pQE, pQF⟩, ⟨slab⟩⟩
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
theorem xYh :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 / 200 ∧
      ∀ {F : uO.{u}} {T : ℝ}
        {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        (A : aKf.{u})
        (H : zX F T M) (Q : arM H)
        {epsilon : ℝ},
        0 < epsilon → epsilon ≤ tau → epsilon ≤ A.l8 →
        ∀ (horn : apt Q.extension epsilon) {C rho delta h : ℝ},
          0 < C → 0 < rho → 0 < delta → delta ≤ tau → 0 < h →
          h ≤ min (rho * delta) (min (rho / 2) ((rho / (2 * C)) / 2)) →
          cJ9 horn (rho / (2 * C)) →
          (∀ x ∈ horn.carrier, h⁻¹ ^ 2 ≤
            (Q.extension.extended.connection T).aF x →
            ∃ N : aIR Q.extension delta,
              N.center = x ∧ N.carrier ⊆ horn.carrier) →
          Nonempty (fnN Q.extension epsilon C rho delta horn h) := by
  obtain ⟨dqU, xYi, lAo, _hSeedCollar, aqD⟩ :=
    xYj.{u}
  obtain ⟨pRo, xYk, _hPropSmall, a85⟩ := pQZ.{u}
  refine ⟨min dqU pRo, lt_min xYi xYk,
    (min_le_left _ _).trans lAo, ?_⟩
  intro F T M _ _ _ _ _ _ _ _ A H Q epsilon hepsilon cQ hA
    horn C rho delta h hC jD hdelta aZL hh j4 fq aHH
  let b := rho / (2 * C)
  let q := 2 * max (rho⁻¹ ^ 2) (b⁻¹ ^ 2)
  have hb : 0 < b := div_pos jD (mul_pos (by norm_num) hC)
  have kF (r : ℝ) (hr : 0 < r) (hhr : h ≤ r / 2) :
      2 * r⁻¹ ^ 2 < h⁻¹ ^ 2 := by
    have hinv : (r / 2)⁻¹ ≤ h⁻¹ := (inv_le_inv₀ (half_pos hr) hh).2 hhr
    have heq : (r / 2)⁻¹ = 2 * r⁻¹ := by rw [inv_div]; ring
    rw [heq] at hinv
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * r⁻¹) hinv 2
    nlinarith [sq_pos_of_pos (inv_pos.mpr hr)]
  have xYl : h ≤ rho / 2 := j4.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhB : h ≤ b / 2 := j4.trans ((min_le_right _ _).trans (min_le_right _ _))
  have oW : q < h⁻¹ ^ 2 := by
    dsimp only [q]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact max_lt (kF rho jD xYl) (kF b hb hhB)
  have nW : rho⁻¹ ^ 2 ≤ q / 2 := by
    dsimp only [q]
    nlinarith [le_max_left (rho⁻¹ ^ 2) (b⁻¹ ^ 2)]
  have jWd : ∀ y ∈ horn.aa4,
      (Q.extension.extended.connection T).aF y ≤ q / 2 := by
    intro y hy
    have hby : (Q.extension.extended.connection T).aF y ≤ b⁻¹ ^ 2 :=
      fq y hy
    dsimp only [q]
    nlinarith [le_max_right (rho⁻¹ ^ 2) (b⁻¹ ^ 2)]
  obtain ⟨N0, hN0, xYm, _hN0carrier, ⟨bLQ⟩⟩ :=
    aqD A H Q hepsilon (cQ.trans (min_le_left _ _)) hA horn rho (h⁻¹ ^ 2)
  let z0 := horn.coordinate.symm ⟨N0.center, hN0⟩
  let gamma : ℝ → (Q.extension.extended.slice T).carrier :=
    fun t => horn.parameterization (z0.1, t)
  let R := (Q.extension.extended.connection T).aF
  have ao4 : gamma z0.2 = N0.center := by
    change horn.parameterization (z0.1, (z0.2 : ℝ)) = N0.center
    rw [← horn.aLn]
    exact congrArg Subtype.val (horn.coordinate.apply_symm_apply ⟨N0.center, hN0⟩)
  have kN : Qn gamma (Icc 0 (z0.2 : ℝ)) := by
    apply horn.chV.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
    intro t ht
    exact ⟨mem_univ _, (neg_lt_zero.mpr horn.bm3).trans_le ht.1,
      ht.2.trans_lt z0.2.property.2⟩
  have xYn (t : ℝ) (ht : t ∈ Icc 0 (z0.2 : ℝ)) : gamma t ∈ horn.carrier := by
    have hmem := (horn.coordinate (z0.1, ⟨t, ht.1, ht.2.trans_lt z0.2.property.2⟩)).property
    simpa only [horn.aLn] using hmem
  have hf : Qn (R ∘ gamma) (Icc 0 (z0.2 : ℝ)) :=
    (Q.extension.extended.connection T).ayr.comp_continuousOn kN
  have xYo : gamma 0 ∈ horn.aa4 := by
    rw [horn.cKb]
    exact ⟨(z0.1, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have xYp : (R ∘ gamma) 0 ≤ h⁻¹ ^ 2 := by
    have ckg : 0 ≤ q := by dsimp [q]; positivity
    exact (jWd _ xYo).trans (by linarith)
  have xYq : h⁻¹ ^ 2 ≤ (R ∘ gamma) z0.2 := by
    simpa only [Function.comp_apply, ao4, R] using xYm.le
  obtain ⟨a, ha, hRa, htail⟩ :=
    xYr z0.2.property.1 hf xYp xYq
  let s : Set (Q.extension.extended.slice T).carrier := gamma '' Icc a (z0.2 : ℝ)
  have ahM : Icc a (z0.2 : ℝ) ⊆ Icc 0 (z0.2 : ℝ) :=
    Icc_subset_Icc ha.1 le_rfl
  have hs : IsPreconnected s := isPreconnected_Icc.image gamma (kN.mono ahM)
  have hsH : s ⊆ horn.carrier := by
    rintro _ ⟨t, ht, rfl⟩
    exact xYn t (ahM ht)
  have hsR : ∀ y ∈ s, q < R y := by
    rintro _ ⟨t, ht, rfl⟩
    exact oW.trans_le (htail t ht)
  have iy0 : N0.center ∈ s :=
    ⟨z0.2, ⟨ha.2, le_rfl⟩, ao4⟩
  have hxs : gamma a ∈ s := mem_image_of_mem gamma ⟨le_rfl, ha.2⟩
  obtain ⟨N, hN, fhF⟩ := aHH (gamma a) (hsH hxs) hRa.ge
  let alpha := max epsilon delta
  have iyX : epsilon ≤ alpha := le_max_left _ _
  have eNK : delta ≤ alpha := le_max_right _ _
  have aal : alpha ≤ pRo := max_le
    (cQ.trans (min_le_right _ _)) (aZL.trans (min_le_right _ _))
  obtain ⟨l3U⟩ := a85 horn iyX aal nW jWd hs hsH hsR
    (cTC N0 iyX) iy0 ⟨jV4 bLQ iyX⟩
    (cTC N eNK) (by change N.center ∈ s; rw [hN]; exact hxs)
  let cut := pQX horn
    (cTC N eNK) N rfl l3U
  refine ⟨{
    h_pos := hh
    ecS := le_min (j4.trans (min_le_left _ _)) (hhB.trans (by linarith))
    gIQ := aHH
    gIR := ⟨N, ?_, fhF, ?_, ⟨cut⟩⟩ }⟩
  · rw [hN]
    exact hsH hxs
  · rw [hN]
    exact hRa
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x3y
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Ql A)
    (x₀ : H.aej g9)
    (hx₀ : 0 < (H.agV g9).aF x₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
        ∀ N : nJ (F.metric t),
          N.epsilon ≤ nJ.fZk.{u} →
          N.aan ≤ H.constant → N.connection = F.connection t →
          H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
          H.reference.forward t ht x₀ ∈ N.core →
          ∀ p ∈ N.core,
            closure ((F.metric t).ball p (N.ajj p + δ)) ⊆ N.carrier ∧
            Ql (closure ((F.metric t).ball p (N.ajj p + δ))) := by
  obtain ⟨δ, hδ, l5p⟩ := H.x3z g9 x₀ hx₀
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [l5p] with t l5p
  intro ht N hε hconstant aeS w7 cb8 p hp
  have hr := N.aOC p hp
  have lU : closure ((F.metric t).ball p (N.ajj p + δ / 2)) ⊆ N.carrier := by
    intro y hy
    rw [RiemannianMetric.gJd _ p (by positivity)] at hy
    by_contra hout
    have nW := l5p ht N hε hconstant aeS cb8 p hp y hout
    have hstrict : ENNReal.ofReal (N.ajj p + δ / 2) <
        ENNReal.ofReal (N.ajj p + δ) :=
      ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
    exact (not_lt_of_ge (nW.trans hy)) hstrict
  refine ⟨lU, ?_⟩
  let f : H.aej g9 → (F.slice t).carrier :=
    fun x => H.reference.forward t ht x
  have hf : Continuous f :=
    (H.reference.aa6 t ht).continuous.comp continuous_subtype_val
  have a1K : N.carrier ⊆ f '' A := by
    intro y hy
    obtain ⟨x, hx, heq⟩ := w7 ⟨y, hy, rfl⟩
    refine ⟨x, hx, ?_⟩
    change H.reference.forward t ht x = y
    rw [heq, H.reference.z7]
  exact (hA.image hf).of_isClosed_subset isClosed_closure (lU.trans a1K)
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nJ
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
omit [T2Space M] in
theorem x4g (C : nJ g) {a : ℝ}
    (ha : -C.epsilon⁻¹ < a) {x : M} (hx : x ∈ C.j9.carrier) :
    x ∈ C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) a) ↔
      (C.j9.dD x).2 ≤ a := by
  have himage : C.j9.aMz.symm.IsImage
      (C.j9.region (-C.epsilon⁻¹) a)
      ((univ : Set aZ) ×ˢ Ioo (-C.epsilon⁻¹) a) := by
    intro y hy
    change (C.j9.dD y).1 ∈ univ ∧
      (C.j9.dD y).2 ∈ Ioo (-C.epsilon⁻¹) a ↔
        y ∈ C.j9.carrier ∧ -C.epsilon⁻¹ < (C.j9.dD y).2 ∧
          (C.j9.dD y).2 < a
    simp only [mem_univ, true_and, mem_Ioo, show y ∈ C.j9.carrier from hy]
  have hh := himage.closure.apply_mem_iff hx
  change C.j9.dD x ∈ closure
    ((univ : Set aZ) ×ˢ Ioo (-C.epsilon⁻¹) a) ↔
      x ∈ closure (C.j9.region (-C.epsilon⁻¹) a) at hh
  have hlo : -C.epsilon⁻¹ ≤ (C.j9.dD x).2 := by
    simpa only [C.afa] using (C.j9.aa3 x hx).2.1.le
  have lP : x ∉ C.vQ := fun hc =>
    disjoint_left.mp C.byD hc hx
  simpa only [mem_union, lP, false_or, closure_prod_eq, closure_univ,
    closure_Ioo ha.ne, mem_prod, mem_univ, true_and, mem_Icc, hlo] using hh.symm
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nJ
theorem pTg :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
      ∀ C : nJ g, C.epsilon ≤ ε₀ →
      ∀ b ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹,
        ∃ E : Qg M M,
          E.source = C.carrier ∧
          E.target = C.vQ ∪ C.j9.region (-C.epsilon⁻¹) b ∧
          Qh (𝓡 3) (𝓡 3) ∞ E E.source ∧
          Qh (𝓡 3) (𝓡 3) ∞ E.symm E.target ∧
          (∀ x ∈ C.vQ, E x = x) ∧
          ∀ x ∈ E.source, ∀ v : Qi (𝓡 3) x,
            g.cV (E x) (mfderiv (𝓡 3) (𝓡 3) E x v) ≤
              (11 / 10 : ℝ) * g.cV x v := by
  classical
  obtain ⟨ε₁, hε₁, cQ, hdisjoint⟩ :=
    l5C.{u}
  obtain ⟨ε₂, hε₂, _, bTE⟩ := dTm.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε b hb
  let N := C.j9
  let L := C.epsilon⁻¹
  let l := (-L + b) / 2
  let δ := (b - l) / 2
  let U := C.vQ ∪ N.region (-L) b
  have hL := inv_pos.mpr C.epsilon_pos
  have hl : -L < l := by dsimp [l, L]; linarith [hb.1]
  have hlb : l < b := by dsimp [l, L]; linarith [hb.1]
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlδ : l + δ < b := by dsimp [δ]; linarith
  have hNl : N.epsilon = C.epsilon := C.afa
  have hUopen : IsOpen U := by
    obtain ⟨_, _, hI, _, _, _⟩ := bTE C (hε.trans (min_le_right _ _)) b hb
    change IsOpen (C.vQ ∪ C.j9.region (-C.epsilon⁻¹) b)
    rw [← hI]
    exact isOpen_interior
  have hUsub : U ⊆ C.carrier :=
    union_subset C.a3e (fun _ hx => C.aoh hx.1)
  have l5D {x : M} (hx : x ∈ C.vQ) : x ∉ N.carrier := by
    rw [C.al8] at hx
    exact hx.2
  have pTh {x : M} (hx : x ∈ U) (hxN : x ∈ N.carrier) :
      x ∈ N.region (-L) b := hx.resolve_left (fun h => l5D h hxN)
  obtain ⟨J, hJ, hJmono⟩ := aOB.l5E l hδ
    (show 0 ≤ L - b by dsimp [L]; linarith [hb.2])
  have bXY (z : e8) (hz : z.2 ≤ l) : J z = z := by
    rw [hJ, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hδ.le)]
    simp only [mul_zero, add_zero, Prod.eta]
  have hJb (q : aZ) : J (q, b) = (q, L) := by
    rw [hJ, Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hδ).mpr (by linarith))]
    simp only [mul_one, add_sub_cancel]
  have x4z (z : e8) : (J.symm z).1 = z.1 := by
    have hh := congrArg Prod.fst (J.apply_symm_apply z)
    simpa only [hJ] using hh
  have x4A (z : e8) (hz : z.2 ≤ l) : J.symm z = z := by
    apply J.injective
    change J (J.symm z) = J z
    rw [J.apply_symm_apply, bXY z hz]
  have l5F (z : e8) (hz : z.2 ∈ Ioo (-L) b) :
      J z ∈ N.acG := by
    have hlo := hJmono z.1 hz.1
    have hhi := hJmono z.1 hz.2
    dsimp only at hlo hhi
    rw [bXY (z.1, -L) hl.le] at hlo
    rw [hJb] at hhi
    change _ ∧ -N.epsilon⁻¹ < (J z).2 ∧ (J z).2 < N.epsilon⁻¹
    rw [hNl]
    exact ⟨mem_univ _, hlo, hhi⟩
  have l5G (z : e8) (hz : z ∈ N.acG) :
      (J.symm z).2 ∈ Ioo (-L) b := by
    have hpair : (z.1, (J.symm z).2) = J.symm z := Prod.ext (x4z z).symm rfl
    have hdom : z.2 ∈ Ioo (-L) L := by simpa only [hNl, L] using hz.2
    constructor
    · apply (hJmono z.1).lt_iff_lt.mp
      rw [bXY (z.1, -L) hl.le, hpair, J.apply_symm_apply]
      exact hdom.1
    · apply (hJmono z.1).lt_iff_lt.mp
      rw [hpair, J.apply_symm_apply, hJb]
      exact hdom.2
  have izF (z : e8) (hz : z ∈ N.acG) :
      J.symm z ∈ N.acG := by
    refine ⟨mem_univ _, ?_⟩
    rw [hNl]
    exact ⟨(l5G z hz).1, (l5G z hz).2.trans hb.2⟩
  let f : M → M := fun x => if x ∈ N.carrier then
    N.cO (J.symm (N.dD x)) else x
  let k : M → M := fun x => if x ∈ N.carrier then
    N.cO (J (N.dD x)) else x
  have ec8 {x : M} (hx : x ∈ N.carrier) :
      f x = N.cO (J.symm (N.dD x)) := by
    simp only [f, if_pos hx]
  have jWN {x : M} (hx : x ∈ N.carrier) :
      k x = N.cO (J (N.dD x)) := by
    simp only [k, if_pos hx]
  have pTi {x : M} (hx : x ∈ C.vQ) : f x = x := by
    simp only [f, if_neg (l5D hx)]
  have x4B {x : M} (hx : x ∈ C.vQ) : k x = x := by
    simp only [k, if_neg (l5D hx)]
  have hfN {x : M} (hx : x ∈ N.carrier) :
      f x ∈ N.region (-L) b := by
    have hz := N.aa3 x hx
    rw [ec8 hx]
    refine ⟨N.acj (izF _ hz), ?_⟩
    rw [N.aib (izF _ hz)]
    exact l5G _ hz
  have hkN {x : M} (hx : x ∈ N.region (-L) b) : k x ∈ N.carrier := by
    rw [jWN hx.1]
    exact N.acj (l5F _ hx.2)
  have aEP : MapsTo f C.carrier U := by
    intro x hx
    rcases C.b1R ▸ hx with hx | hx
    · rw [pTi hx]
      exact Or.inl hx
    · exact Or.inr (hfN hx)
  have a29 : MapsTo k U C.carrier := by
    rintro x (hx | hx)
    · rw [x4B hx]
      exact C.a3e hx
    · exact C.aoh (hkN hx)
  have hkf : LeftInvOn k f C.carrier := by
    intro x hx
    by_cases hxN : x ∈ N.carrier
    · have hz := N.aa3 x hxN
      rw [jWN (hfN hxN).1, ec8 hxN,
        N.aib (izF _ hz), J.apply_symm_apply,
        N.aif hxN]
    · simp only [f, k, if_neg hxN]
  have hfk : LeftInvOn f k U := by
    intro x hx
    by_cases hxN : x ∈ N.carrier
    · have hxR := pTh hx hxN
      rw [ec8 (hkN hxR), jWN hxN,
        N.aib (l5F _ hxR.2), J.symm_apply_apply,
        N.aif hxN]
    · simp only [f, k, if_neg hxN]
  let K := closure (N.region l L)
  have cg1 : Disjoint C.vQ K :=
    hdisjoint C (hε.trans (min_le_left _ _)) l ⟨hl, hlb.trans hb.2⟩
  have nW {x : M} (hxN : x ∈ N.carrier) (hxK : x ∉ K) :
      (N.dD x).2 ≤ l := by
    apply le_of_not_gt
    intro hh
    apply hxK
    exact subset_closure ⟨hxN, hh,
      by simpa only [hNl, L] using (N.aa3 x hxN).2.2⟩
  have byU {x : M} (hx : x ∉ K) : f x = x := by
    by_cases hxN : x ∈ N.carrier
    · rw [ec8 hxN, x4A _ (nW hxN hx), N.aif hxN]
    · simp only [f, if_neg hxN]
  have bML {x : M} (hx : x ∉ K) : k x = x := by
    by_cases hxN : x ∈ N.carrier
    · rw [jWN hxN, bXY _ (nW hxN hx), N.aif hxN]
    · simp only [k, if_neg hxN]
  have buX : Qh (𝓡 3) (𝓡 3) ∞ f C.carrier := by
    intro x hx
    by_cases hxN : x ∈ N.carrier
    · have hi := N.afX.contMDiffAt (N.rO.mem_nhds hxN)
      have hm := N.acz.contMDiffAt
        (N.aJf.mem_nhds (izF _ (N.aa3 x hxN)))
      have heq : f =ᶠ[𝓝 x] N.cO ∘ J.symm ∘ N.dD := by
        filter_upwards [N.rO.mem_nhds hxN] with y hy
        simp only [f, if_pos hy, Function.comp_apply]
      exact ((hm.comp x (J.symm.contMDiff.contMDiffAt.comp x hi)).congr_of_eventuallyEq
        heq).contMDiffWithinAt
    · have aj8 : x ∈ C.vQ :=
        (C.b1R ▸ hx).resolve_right hxN
      have hxK : x ∉ K := fun h => disjoint_left.mp cg1 aj8 h
      have heq : f =ᶠ[𝓝 x] id := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxK] with y hy
        exact byU hy
      exact (contMDiffAt_id.congr_of_eventuallyEq heq).contMDiffWithinAt
  have fdM : Qh (𝓡 3) (𝓡 3) ∞ k U := by
    intro x hx
    by_cases hxN : x ∈ N.carrier
    · have hxR := pTh hx hxN
      have hi := N.afX.contMDiffAt (N.rO.mem_nhds hxN)
      have hm := N.acz.contMDiffAt
        (N.aJf.mem_nhds (l5F _ hxR.2))
      have heq : k =ᶠ[𝓝 x] N.cO ∘ J ∘ N.dD := by
        filter_upwards [N.rO.mem_nhds hxN] with y hy
        simp only [k, if_pos hy, Function.comp_apply]
      exact ((hm.comp x (J.contMDiff.contMDiffAt.comp x hi)).congr_of_eventuallyEq
        heq).contMDiffWithinAt
    · have aj8 : x ∈ C.vQ := hx.resolve_right (fun h => hxN h.1)
      have hxK : x ∉ K := fun h => disjoint_left.mp cg1 aj8 h
      have heq : k =ᶠ[𝓝 x] id := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxK] with y hy
        exact bML hy
      exact (contMDiffAt_id.congr_of_eventuallyEq heq).contMDiffWithinAt
  have hbound : ∀ x ∈ C.carrier, ∀ v : Qi (𝓡 3) x,
      g.cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
        (11 / 10 : ℝ) * g.cV x v := by
    intro x hx v
    by_cases hxN : x ∈ N.carrier
    · have heq : f =ᶠ[𝓝 x] N.cO ∘ J.symm ∘ N.dD := by
        filter_upwards [N.rO.mem_nhds hxN] with y hy
        simp only [f, if_pos hy, Function.comp_apply]
      have d6D : N.epsilon ≤ 1 / 200 := by
        rw [hNl]
        exact (hε.trans (min_le_left _ _)).trans (cQ.trans (by norm_num))
      have hh := N.x4C d6D J l hδ
        (show 0 ≤ L - b by dsimp [L]; linarith [hb.2]) hJ hxN
        (izF _ (N.aa3 x hxN)) v
      dsimp only [TangentSpace] at hh ⊢
      rw [heq.eq_of_nhds, heq.mfderiv_eq]
      exact hh
    · have aj8 : x ∈ C.vQ :=
        (C.b1R ▸ hx).resolve_right hxN
      have hxK : x ∉ K := fun h => disjoint_left.mp cg1 aj8 h
      have heq : f =ᶠ[𝓝 x] id := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxK] with y hy
        exact byU hy
      dsimp only [TangentSpace]
      rw [heq.eq_of_nhds, heq.mfderiv_eq, mfderiv_id]
      change g.cV x v ≤ (11 / 10 : ℝ) * g.cV x v
      have hn : 0 ≤ g.cV x v := Real.sqrt_nonneg _
      linarith
  let E : Qg M M := {
    toFun := f
    invFun := k
    source := C.carrier
    target := U
    map_source' := aEP
    map_target' := a29
    left_inv' := hkf
    right_inv' := hfk
    open_source := C.rO
    open_target := hUopen
    continuousOn_toFun := buX.continuousOn
    continuousOn_invFun := fdM.continuousOn }
  exact ⟨E, rfl, rfl, buX, fdM, fun _ hx => pTi hx, hbound⟩
theorem x4r :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
      ∀ C : nJ g, C.epsilon ≤ ε₀ →
      ∀ b ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹,
        ∃ E : Qg M M,
          E.source = C.carrier ∧
          E.target = C.vQ ∪ C.j9.region (-C.epsilon⁻¹) b ∧
          Qh (𝓡 3) (𝓡 3) ∞ E E.source ∧
          Qh (𝓡 3) (𝓡 3) ∞ E.symm E.target ∧
          ∀ x ∈ C.vQ, E x = x := by
  obtain ⟨ε₀, hε₀, cQ, aeF⟩ := pTg.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε b hb
  obtain ⟨E, hsource, htarget, hE, hEi, hfix, _⟩ := aeF C hε b hb
  exact ⟨E, hsource, htarget, hE, hEi, hfix⟩
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x2J
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : IsCompact A)
    (L : ℝ) {cnU : ℝ} (aNQ : 1 < cnU) :
    ∃ c : ℝ, 1 < c ∧ c < cnU ∧
      ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
        ∀ N : nJ (F.metric t),
        H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
        ∀ x : H.aej g9, H.reference.forward t ht x ∈ N.core →
        N.ajj (H.reference.forward t ht x) ≤ L →
        let r := N.ajj (H.reference.forward t ht x)
        let S := H.aWF g9 t ht
          ((F.metric t).ball (H.reference.forward t ht x) r)
        (H.awp g9).ball x (r / c) ⊆ S ∧
        S ⊆ (H.awp g9).ball x (c * r) ∧
        ∃ R : ℝ, c * r < R ∧ IsCompact (closure ((H.awp g9).ball x R)) := by
  obtain ⟨δ, hδ, ddT⟩ :=
    (H.awp g9).x2T hA
  have hcont : ContinuousAt (fun c : ℝ => (c - c⁻¹) * L) 1 :=
    (continuousAt_id.sub (continuousAt_id.inv₀ one_ne_zero)).mul_const L
  have cQ : ∀ᶠ c : ℝ in 𝓝 1, (c - c⁻¹) * L < δ := by
    have hh := hcont.eventually (Iio_mem_nhds (show (1 - (1 : ℝ)⁻¹) * L < δ by simpa))
    exact hh
  have hchoose : ∀ᶠ c : ℝ in 𝓝[>] 1, 1 < c ∧ c < cnU ∧ (c - c⁻¹) * L < δ := by
    have hmax : ∀ᶠ c : ℝ in 𝓝[>] 1, c < cnU :=
      nhdsWithin_le_nhds (Iio_mem_nhds aNQ)
    filter_upwards [self_mem_nhdsWithin, cQ.filter_mono nhdsWithin_le_nhds,
      hmax] with c hc hs cq8
    exact ⟨hc, cq8, hs⟩
  obtain ⟨c, hc, fZj, aby⟩ := hchoose.exists
  have hcpos : 0 < c := zero_lt_one.trans hc
  have a6y : c⁻¹ < 1 := (inv_lt_one₀ hcpos).mpr hc
  have xg : 0 ≤ c - c⁻¹ := by linarith
  refine ⟨c, hc, fZj, ?_⟩
  filter_upwards [H.x2H g9 hA hc] with t acM
  intro ht N w7 x hx hrL
  dsimp only
  let r := N.ajj (H.reference.forward t ht x)
  obtain ⟨gk9, x2U, _⟩ := acM ht N w7 x hx
  have hBN : (F.metric t).ball (H.reference.forward t ht x) r ⊆ N.carrier :=
    fun z hz => N.aZP _ hx (subset_closure hz)
  have hSA := H.dq0 g9 t ht
    ((F.metric t).ball (H.reference.forward t ht x) r)
    ((image_mono hBN).trans w7)
  refine ⟨gk9, x2U, r / c + δ, ?_,
    ddT x (r / c) (div_pos (N.aOC _ hx) hcpos) (gk9.trans hSA)⟩
  have hh := (mul_le_mul_of_nonneg_left hrL xg).trans_lt aby
  change (c - c⁻¹) * r < δ at hh
  rw [div_eq_mul_inv]
  nlinarith
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem pSZ
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9)
    (hfreq : ∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : aBD (F.metric t) (F.connection t) H.constant,
        H.reference.forward t ht x ∈ N.carrier) :
    ∃ᶠ t in 𝓝[<] T,
      ENNReal.ofReal (H.constant⁻¹ * sSup (range
        (fun z : connectedComponent x => H.reference.scalar t z ^ (-1 / 2 : ℝ)))) <
          aog ((H.am8 g9).metric t) (connectedComponent x) ∧
      aog ((H.am8 g9).metric t) (connectedComponent x) <
        ENNReal.ofReal (H.constant * sInf (range
          (fun z : connectedComponent x => H.reference.scalar t z ^ (-1 / 2 : ℝ)))) := by
  obtain ⟨s, _, hsT, hcap⟩ := H.pSJ g9 x
  have izv : ∀ᶠ t in 𝓝[<] T, s ≤ t :=
    (eventually_ge_nhds hsT).filter_mono nhdsWithin_le_nhds
  apply (hfreq.and_eventually izv).mono
  rintro t ⟨⟨ht, N, hxN⟩, hst⟩
  obtain ⟨_, hreg, yP, _⟩ := hcap t ht hst N hxN
  let N' := H.reference.jWC t ht N
  have o7 : N'.carrier = connectedComponent (x : M) :=
    H.reference.l5b t ht N hxN
  have hNU : N'.carrier ⊆ H.aej g9 := by
    rw [o7]
    exact hreg
  have hpre : (Subtype.val : H.aej g9 → M) ⁻¹' N'.carrier =
      connectedComponent x := by
    rw [o7]
    exact yP.symm
  have hdiam := aho.pS0
    (H.aej g9) (H.reference.flow.metric t) ((H.am8 g9).metric t)
    (fun y v w => by
      rw [Poincare.Geometry.Manifold.ahV.a6g]
      exact (H.dqZ g9 ht.2.ne y v w).symm)
    N'.carrier hNU
  rw [hpre] at hdiam
  have hrange : range
      (fun z : connectedComponent x => H.reference.scalar t z ^ (-1 / 2 : ℝ)) =
      range (fun z : N'.carrier =>
        (H.reference.flow.connection t).aF z ^ (-1 / 2 : ℝ)) := by
    ext a
    constructor
    · rintro ⟨z, rfl⟩
      have hz : (z.val : M) ∈ N'.carrier := by
        change z.val ∈ (Subtype.val : H.aej g9 → M) ⁻¹' N'.carrier
        rw [hpre]
        exact z.property
      exact ⟨⟨z.val.val, hz⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      have hz : (⟨z.val, hNU z.property⟩ : H.aej g9) ∈ connectedComponent x := by
        rw [← hpre]
        exact z.property
      exact ⟨⟨⟨z.val, hNU z.property⟩, hz⟩, rfl⟩
  rw [hdiam, hrange]
  exact ⟨N'.bIJ, N'.bvH⟩
private theorem x2m
    {C a b : ℝ} (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) {d : ℝ≥0∞}
    (jG : ENNReal.ofReal (C⁻¹ * a) ≤ ENNReal.ofReal (4 / 3 : ℝ) * d)
    (j4 : d ≤ ENNReal.ofReal ((4 / 3 : ℝ) * C * b)) :
    ENNReal.ofReal ((2 * C)⁻¹ * a) < d ∧ d < ENNReal.ofReal ((2 * C) * b) := by
  constructor
  · apply (ENNReal.mul_lt_mul_iff_right
      (by norm_num : ENNReal.ofReal (4 / 3 : ℝ) ≠ 0) ENNReal.ofReal_ne_top).mp
    apply lt_of_lt_of_le _ jG
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos (inv_pos.mpr hC) ha)).mpr
    have hi : (2 * C)⁻¹ = C⁻¹ / 2 := by field_simp
    rw [hi]
    nlinarith [mul_pos (inv_pos.mpr hC) ha]
  · apply j4.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos (mul_pos (by norm_num) hC) hb)).mpr
    nlinarith [mul_pos hC hb]
theorem pSY
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9)
    (hfreq : ∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : aBD (F.metric t) (F.connection t) H.constant,
        H.reference.forward t ht x ∈ N.carrier)
    (hpos : 0 < (H.agV g9).aF x) :
    ENNReal.ofReal ((2 * H.constant)⁻¹ * sSup (range
      (fun z : connectedComponent x =>
        (H.agV g9).aF z ^ (-1 / 2 : ℝ)))) <
      aog (H.awp g9) (connectedComponent x) ∧
    aog (H.awp g9) (connectedComponent x) <
      ENNReal.ofReal ((2 * H.constant) * sInf (range
        (fun z : connectedComponent x =>
          (H.agV g9).aF z ^ (-1 / 2 : ℝ)))) := by
  have hA := (H.l5a g9 x hfreq).1
  have hne : (connectedComponent x).Nonempty := ⟨x, mem_connectedComponent⟩
  have fZi : ∀ y ∈ connectedComponent x,
      0 < (H.agV g9).aF y := by
    intro y hy
    exact (mul_pos (by norm_num : (0 : ℝ) < 6)
      (mul_pos (inv_pos.mpr H.an2) hpos)).trans_le
      (H.x2j g9 x hfreq hy)
  obtain ⟨lSm, x2n⟩ := H.x2f g9 hA hne fZi
  apply x2m H.an2 lSm x2n
  · apply le_of_tendsto_of_frequently (ENNReal.tendsto_ofReal
      ((H.x2d g9 hA hne fZi).const_mul H.constant⁻¹))
    apply ((H.pSZ g9 x hfreq).and_eventually
      (H.l5c g9 hA
        (by norm_num : (1 : ℝ) < 4 / 3))).mono
    rintro t ⟨hold, hcomp⟩
    exact hold.1.le.trans (hcomp (connectedComponent x) subset_rfl).2
  · apply ge_of_tendsto_of_frequently (ENNReal.tendsto_ofReal
      ((H.x2e g9 hA hne fZi).const_mul
        ((4 / 3 : ℝ) * H.constant)))
    apply ((H.pSZ g9 x hfreq).and_eventually
      (H.l5c g9 hA
        (by norm_num : (1 : ℝ) < 4 / 3))).mono
    rintro t ⟨hold, hcomp⟩
    calc
      aog (H.awp g9) (connectedComponent x) ≤
          ENNReal.ofReal (4 / 3 : ℝ) *
            aog ((H.am8 g9).metric t) (connectedComponent x) :=
        (hcomp (connectedComponent x) subset_rfl).1
      _ ≤ ENNReal.ofReal (4 / 3 : ℝ) * ENNReal.ofReal (H.constant * sInf (range
          (fun z : connectedComponent x => H.reference.scalar t z ^ (-1 / 2 : ℝ)))) :=
        mul_le_mul_right hold.2.le _
      _ = ENNReal.ofReal (((4 / 3 : ℝ) * H.constant) * sInf (range
          (fun z : connectedComponent x => H.reference.scalar t z ^ (-1 / 2 : ℝ)))) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4 / 3), mul_assoc]
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  (H : zX F T M) (g9 : kD.{u})
theorem pTS {t ε : ℝ}
    (ht : t ∈ Ico H.reference.kQ T) (N : zS F t ε)
    (x₀ : H.aej g9)
    (w7 : MapsTo (H.reference.inverse t ht) N.carrier H.reference.anV)
    (z : e8) (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹) :
    H.dq3 g9 ht (H.ddX g9 ht N x₀ z) =
      N.cO z := by
  apply H.izS g9 ht x₀
  apply w7
  exact N.cO_eq (z.1, ⟨z.2, hz⟩) ▸ (N.coordinate (z.1, ⟨z.2, hz⟩)).property
variable (hΩ : H.reference.anV.Nonempty)
  {t : ℝ} (ht : t ∈ Ioo H.reference.kQ T)
  (N : zS F t H.epsilon) (x₀ : H.aej g9)
  (hR : (F.connection t).aF N.center <
    (H.agV g9).aF x₀)
  {δ : ℝ} (hεδ : H.epsilon ≤ δ)
def fZn :
    abI (H.bA6 g9 hΩ).extended
      ((H.bA6 g9 hΩ).extended.slice T)
      T ((H.agV g9).aF x₀) (Ioc (-1) 0)
      (H.ec9 g9 ⟨ht.1.le, ht.2⟩ (N.ba1 hεδ)) :=
  (H.foh g9 hΩ ht N x₀ hR).pRy
    (fun _ hx => N.iy4 hεδ hx)
theorem x6s
    (h : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0)
    (x : ((H.bA6 g9 hΩ).extended.slice T).carrier) :
    (H.fZn g9 hΩ ht N x₀ hR hεδ).aaF 0 h x =
      (⟨T, x⟩ : (H.bA6 g9 hΩ).extended.point) :=
  H.x5Y g9 hΩ ht N x₀ hR h x
end PoincareMT.zX
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
open aho.byV
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x1H
    (H : zX F T M) (g9 : kD.{u})
    (hepsilon : H.epsilon ≤ c28) (x : H.aej g9) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t (ht : t ∈ Ico H.reference.kQ T), s ≤ t →
        ∀ N : amn (F.metric t) H.epsilon,
          H.reference.forward t ht x ∈ N.carrier →
          H.reference.inverse t ht '' N.carrier = connectedComponent (x : M) ∧
          connectedComponent (x : M) ⊆ H.reference.anV ∧
          connectedComponent x = Subtype.val ⁻¹' connectedComponent (x : M) ∧
          Ql (connectedComponent x) := by
  obtain ⟨A, hA, b0A, s, bcL, hsT, w7⟩ :=
    H.x1I g9 hepsilon x.property
  refine ⟨s, bcL, hsT, ?_⟩
  intro t ht hst N hxN
  have o7 : H.reference.inverse t ht '' N.carrier = connectedComponent (x : M) := by
    have xO := connectedComponent_eq (N.arX ▸ hxN)
    rw [N.arX, xO]
    exact H.reference.pSI t ht x
  have hreg : connectedComponent (x : M) ⊆ H.reference.anV := by
    rw [← o7]
    exact subset_closure.trans ((w7 t ht hst N hxN).trans b0A)
  have yP := aho.izu x hreg
  refine ⟨o7, hreg, yP, ?_⟩
  rw [yP]
  apply Topology.IsInducing.subtypeVal.isCompact_preimage'
  · rw [← o7]
    exact N.compact.image (H.reference.yF t ht).continuous
  · rw [Subtype.range_coe]
    exact hreg
theorem pSL
    (H : zX F T M) (g9 : kD.{u})
    (hepsilon : H.epsilon ≤ c28) (x : H.aej g9)
    (hfreq : ∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : amn (F.metric t) H.epsilon,
        H.reference.forward t ht x ∈ N.carrier) :
    ∃ᶠ t in 𝓝[<] T, ∃ N : amn ((H.am8 g9).metric t) H.epsilon,
      N.carrier = connectedComponent x ∧ x ∈ N.carrier := by
  obtain ⟨s, _, hsT, hcap⟩ := H.x1H g9 hepsilon x
  have izv : ∀ᶠ t in 𝓝[<] T, s ≤ t :=
    (eventually_ge_nhds hsT).filter_mono nhdsWithin_le_nhds
  apply (hfreq.and_eventually izv).mono
  rintro t ⟨⟨ht, N, hxN⟩, hst⟩
  obtain ⟨_, hreg, yP, _⟩ := hcap t ht hst N hxN
  let N' := H.reference.pSN t ht N
  have o7 : N'.carrier = connectedComponent (x : M) :=
    H.reference.x1G t ht N hxN
  have hNU : N'.carrier ⊆ H.aej g9 := by
    rw [o7]
    exact hreg
  let NR := N'.cAk (H.aej g9) hNU ((H.am8 g9).metric t)
    (fun y v w => by
      rw [Poincare.Geometry.Manifold.ahV.a6g]
      exact (H.dqZ g9 ht.2.ne y v w).symm)
  have hNR : NR.carrier = connectedComponent x := by
    change (Subtype.val : H.aej g9 → M) ⁻¹' N'.carrier = connectedComponent x
    rw [o7]
    exact yP.symm
  exact ⟨NR, hNR, hNR ▸ mem_connectedComponent⟩
theorem x1z
    (H : zX F T M) (g9 : kD.{u})
    (hepsilon : H.epsilon ≤ c28) (x : H.aej g9)
    (hfreq : ∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : amn (F.metric t) H.epsilon,
        H.reference.forward t ht x ∈ N.carrier) : Ql (connectedComponent x) := by
  obtain ⟨t, N, hN, _⟩ := (H.pSL g9 hepsilon x hfreq).exists
  exact hN ▸ N.compact
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace Poincare
open PoincareMT
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
theorem z2i
    (c : Qg e8 E3)
    (hc : Qh CylModel (𝓡 3) ∞ c c.source)
    (hci : Qh (𝓡 3) CylModel ∞ c.symm c.target)
    (hs : univ ×ˢ ({0} : Set ℝ) ⊆ c.source)
    (hzero : c '' (univ ×ˢ ({0} : Set ℝ)) = Metric.sphere 0 1) :
    ∃ d : Qk (𝓡 2) (𝓡 2) aZ aZ ∞,
      ∀ q : aZ, (d q : E3) = c (q, 0) := by
  have hz (q : aZ) : (q, (0 : ℝ)) ∈ c.source := hs ⟨mem_univ _, rfl⟩
  have hcs (q : aZ) : c (q, 0) ∈ Metric.sphere (0 : E3) 1 :=
    by have h0 := Set.mem_image_of_mem c (show (q, (0 : ℝ)) ∈ univ ×ˢ ({0} : Set ℝ) from ⟨mem_univ q, rfl⟩); rw [hzero] at h0; exact h0
  have hct (q : aZ) : (q : E3) ∈ c.target := by
    obtain ⟨p, hp, heq⟩ := hzero.symm.subset q.property
    exact heq ▸ c.map_source (hs hp)
  have hcz (q : aZ) : (c.symm q).2 = 0 := by
    obtain ⟨p, hp, heq⟩ := hzero.symm.subset q.property
    rw [← heq, c.left_inv (hs hp)]
    exact hp.2
  let f : aZ → aZ := fun q => ⟨c (q, 0), hcs q⟩
  let k : aZ → aZ := fun q => (c.symm q).1
  have hfk (q : aZ) : f (k q) = q := by
    apply Subtype.ext
    change c ((c.symm q).1, 0) = q.val
    rw [← hcz q, Prod.eta, c.right_inv (hct q)]
  have hkf (q : aZ) : k (f q) = q := by
    change (c.symm (c (q, 0))).1 = q
    rw [c.left_inv (hz q)]
  have hf : Qj (𝓡 2) (𝓡 2) ∞ f := by
    apply ContMDiff.codRestrict_sphere (f := fun q : aZ => c (q, 0))
    intro q
    exact (hc.contMDiffAt (c.open_source.mem_nhds (hz q))).comp q
      (contMDiff_id.prodMk contMDiff_const q)
  have hk : Qj (𝓡 2) (𝓡 2) ∞ k := by
    intro q
    exact contMDiffAt_fst.comp q
      ((hci.contMDiffAt (c.open_target.mem_nhds (hct q))).comp q
        (contMDiff_coe_sphere q))
  exact ⟨{
    toFun := f
    invFun := k
    left_inv := hkf
    right_inv := hfk
    contMDiff_toFun := hf
    contMDiff_invFun := hk }, fun _ => rfl⟩
theorem z2j
    (c : Qg e8 E3)
    (hc : Qh CylModel (𝓡 3) ∞ c c.source)
    (hci : Qh (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ)
    (hsource : univ ×ˢ Ioo (-δ) δ ⊆ c.source)
    (hzero : c '' (univ ×ˢ ({0} : Set ℝ)) = Metric.sphere 0 1)
    (mo : ∀ (q : aZ) (t : ℝ), 0 < t → t < δ → 1 < ‖c (q, t)‖) :
    ∃ (η : ℝ) (F : Qk (𝓡 3) (𝓡 3) E3 E3 ∞),
      0 < η ∧ η < δ ∧ F '' Metric.closedBall 0 1 = Metric.closedBall 0 1 ∧
      ∀ p : e8, |p.2| < η → F (Real.exp p.2 • (p.1 : E3)) = c p := by
  have hz : univ ×ˢ ({0} : Set ℝ) ⊆ c.source := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact hsource ⟨mem_univ _, by constructor <;> linarith⟩
  obtain ⟨d, hd⟩ := z2i c hc hci hz hzero
  obtain ⟨A, dFm, r, hr, _, hA⟩ := Manifold.z2f d
  have hAq (q : aZ) : A q = c (q, 0) := by
    have h : A q = (d q : E3) := by
      simpa using hA q 1 (by constructor <;> linarith)
    exact h.trans (hd q)
  let e := c.trans A.symm.toHomeomorph.toOpenPartialHomeomorph
  have hes : e.source = c.source := by simp [e]
  have heq (p : e8) : e p = A.symm (c p) := rfl
  have as4 (q : aZ) : e (q, 0) = (q : E3) := by
    rw [heq, ← hAq, A.symm_apply_apply]
  have aqp (q : aZ) (t : ℝ) (ht : 0 < t) (htδ : t < δ) :
      1 < ‖e (q, t)‖ := by
    by_contra hn
    have hmem : A.symm (c (q, t)) ∈ Metric.closedBall (0 : E3) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right, ← heq] using le_of_not_gt hn
    have himage := dFm ▸ mem_image_of_mem A hmem
    rw [A.apply_symm_apply] at himage
    have hle : ‖c (q, t)‖ ≤ 1 := by simpa using himage
    exact (not_le_of_gt (mo q t ht htδ)) hle
  have he : Qh CylModel (𝓡 3) ∞ e e.source := by
    rw [hes]
    exact A.symm.contMDiff.comp_contMDiffOn hc
  have hei : Qh (𝓡 3) CylModel ∞ e.symm e.target :=
    hci.comp A.contMDiff.contMDiffOn inter_subset_right
  obtain ⟨η, B, hη, hηδ, _, dWT, hB, _⟩ :=
    z1f e he hei hδ (hes ▸ hsource)
      as4 aqp δ hδ
  refine ⟨η, B.trans A, hη, hηδ, ?_, ?_⟩
  · change (A ∘ B) '' Metric.closedBall 0 1 = Metric.closedBall 0 1
    calc
      (A ∘ B) '' Metric.closedBall 0 1 = A '' (B '' Metric.closedBall 0 1) :=
        (image_image (⇑A) (⇑B) (Metric.closedBall 0 1)).symm
      _ = Metric.closedBall 0 1 := by rw [dWT, dFm]
  · intro p hp
    change A (B (Real.exp p.2 • (p.1 : E3))) = c p
    rw [hB p hp, heq, A.apply_symm_apply]
theorem qnt
    {M : Type*} [Qb M] [Qc E3 M]
    (b : Qg E3 M)
    (hbs : Metric.closedBall 0 1 ⊆ b.source)
    (hb : Qh (𝓡 3) (𝓡 3) ∞ b b.source)
    (hbi : Qh (𝓡 3) (𝓡 3) ∞ b.symm b.target)
    (c : Qg e8 M)
    (hc : Qh CylModel (𝓡 3) ∞ c c.source)
    (hci : Qh (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ)
    (hsource : univ ×ˢ Ioo (-δ) δ ⊆ c.source)
    (htarget : c '' (univ ×ˢ Ioo (-δ) δ) ⊆ b.target)
    (hzero : c '' (univ ×ˢ ({0} : Set ℝ)) = b '' Metric.sphere 0 1)
    (mo : ∀ (q : aZ) (t : ℝ), 0 < t → t < δ →
      c (q, t) ∉ b '' Metric.closedBall 0 1) :
    ∃ (η : ℝ) (a : Qg E3 M),
      0 < η ∧ η < δ ∧ Metric.closedBall 0 1 ⊆ a.source ∧
      a.target = b.target ∧
      Qh (𝓡 3) (𝓡 3) ∞ a a.source ∧
      Qh (𝓡 3) (𝓡 3) ∞ a.symm a.target ∧
      a '' Metric.closedBall 0 1 = b '' Metric.closedBall 0 1 ∧
      ∀ p : e8, |p.2| < η →
        Real.exp p.2 • (p.1 : E3) ∈ a.source ∧
        a (Real.exp p.2 • (p.1 : E3)) = c p := by
  let e := c.trans b.symm
  have hes : univ ×ˢ Ioo (-δ) δ ⊆ e.source := by
    intro p hp
    exact ⟨hsource hp, htarget (mem_image_of_mem c hp)⟩
  have he : Qh CylModel (𝓡 3) ∞ e e.source :=
    hbi.comp (hc.mono inter_subset_left) inter_subset_right
  have hei : Qh (𝓡 3) CylModel ∞ e.symm e.target :=
    hci.comp (hb.mono inter_subset_left) inter_subset_right
  have as4 : e '' (univ ×ˢ ({0} : Set ℝ)) = Metric.sphere 0 1 := by
    change (b.symm ∘ c) '' (univ ×ˢ ({0} : Set ℝ)) = Metric.sphere 0 1
    calc
      (b.symm ∘ c) '' (univ ×ˢ ({0} : Set ℝ)) =
          b.symm '' (c '' (univ ×ˢ ({0} : Set ℝ))) :=
        (image_image (⇑b.symm) (⇑c) _).symm
      _ = b.symm '' (b '' Metric.sphere 0 1) := by rw [hzero]
      _ = Metric.sphere 0 1 := b.toPartialEquiv.symm_image_image_of_subset_source
        (Metric.sphere_subset_closedBall.trans hbs)
  have z2k (q : aZ) (t : ℝ) (ht : 0 < t) (htδ : t < δ) :
      1 < ‖e (q, t)‖ := by
    have hp : (q, t) ∈ univ ×ˢ Ioo (-δ) δ :=
      ⟨mem_univ _, by constructor <;> linarith⟩
    by_contra hn
    have hmem : e (q, t) ∈ Metric.closedBall (0 : E3) 1 := by
      simpa using le_of_not_gt hn
    apply mo q t ht htδ
    refine ⟨e (q, t), hmem, ?_⟩
    exact b.right_inv (htarget (mem_image_of_mem c hp))
  obtain ⟨η, F, hη, hηδ, bpQ, hF⟩ :=
    z2j e he hei hδ hes as4 z2k
  let a := F.toHomeomorph.toOpenPartialHomeomorph.trans b
  have has : Metric.closedBall (0 : E3) 1 ⊆ a.source := by
    intro x hx
    exact ⟨mem_univ _, hbs (bpQ ▸ mem_image_of_mem F hx)⟩
  refine ⟨η, a, hη, hηδ, has, ?_, ?_, ?_, ?_, ?_⟩
  · simp [a]
  · exact hb.comp F.contMDiff.contMDiffOn inter_subset_right
  · exact F.symm.contMDiff.comp_contMDiffOn (hbi.mono inter_subset_left)
  · change (b ∘ F) '' Metric.closedBall 0 1 = b '' Metric.closedBall 0 1
    calc
      (b ∘ F) '' Metric.closedBall 0 1 = b '' (F '' Metric.closedBall 0 1) :=
        (image_image (⇑b) (⇑F) _).symm
      _ = b '' Metric.closedBall 0 1 := by rw [bpQ]
  · intro p hp
    have hpδ : p ∈ univ ×ˢ Ioo (-δ) δ := ⟨mem_univ _, abs_lt.mp (hp.trans hηδ)⟩
    have bxj := htarget (mem_image_of_mem c hpδ)
    have hFp : F (Real.exp p.2 • (p.1 : E3)) = b.symm (c p) := hF p hp
    constructor
    · refine ⟨mem_univ _, ?_⟩
      change F (Real.exp p.2 • (p.1 : E3)) ∈ b.source
      rw [hFp]
      exact b.map_target bxj
    · change b (F (Real.exp p.2 • (p.1 : E3))) = c p
      rw [hFp, b.right_inv bxj]
end Poincare
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set PoincareMT IsManifold
open scoped Manifold ContDiff Topology
namespace Poincare.Projective
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem z2B
    (e : OpenPartialHomeomorph e8 vG)
    {δ : ℝ} (hδ : 0 < δ) (hes : e.source = univ ×ˢ Ioo (-δ) δ) :
    let S := range (fun q : aZ => e (q, 0))
    ∃ A B : Set vG,
      IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = Sᶜ ∧ frontier A = S ∧ frontier B = S ∧
      e '' (univ ×ˢ Ioo (-δ) 0) ⊆ A ∧
      e '' (univ ×ˢ Ioo 0 δ) ⊆ B := by
  let : SimplyConnectedSpace vG := Poincare.Topology.dbA 1
  let : LocallyPathConnectedSpace vG :=
    ChartedSpace.locallyPathConnectedSpace E3 vG
  let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := E3) (by rw [← Module.finrank_eq_rank]; norm_num)
      0 zero_le_one)
  let j : (aZ × Ioo (-δ) δ) ≃ₜ e.target :=
    ((Homeomorph.Set.prod (univ : Set aZ) (Ioo (-δ) δ)).trans
      ((Homeomorph.Set.univ aZ).prodCongr (Homeomorph.refl _))).symm.trans
        ((Homeomorph.setCongr hes.symm).trans e.toHomeomorphSourceTarget)
  obtain ⟨A, B, hA, hB, hcA, hcB, hdis, hcover, hfA, hfB, hn, hp⟩ :=
    Poincare.Topology.fkq hδ e.open_target j
  refine ⟨A, B, hA, hB, hcA, hcB, hdis, hcover, hfA, hfB, ?_, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    exact hn ⟨(z.1, ⟨z.2, hz.2.1, hz.2.2.trans hδ⟩), hz.2.2, rfl⟩
  · rintro y ⟨z, hz, rfl⟩
    exact hp ⟨(z.1, ⟨z.2, (neg_lt_zero.mpr hδ).trans hz.2.1, hz.2.2⟩), hz.2.1, rfl⟩
private theorem qCi
    (a : vG) {A B : Set vG}
    (hA : IsOpen A) (hB : IsOpen B) (hdis : Disjoint A B) (haB : a ∈ B)
    (hanti : Disjoint (closure A) (Neg.neg '' closure A))
    (e : Qg e8 vG)
    {δ : ℝ} (hδ : 0 < δ) (hes : e.source = univ ×ˢ Ioo (-δ) δ)
    (het : e.target ⊆ {a}ᶜ)
    (he : Qh CylModel (𝓡 3) ∞ e e.source)
    (hei : Qh (𝓡 3) CylModel ∞ e.symm e.target)
    (hfA : frontier A = range (fun q : aZ => e (q, 0)))
    (hn : e '' (univ ×ˢ Ioo (-δ) 0) ⊆ B)
    (hp : e '' (univ ×ˢ Ioo 0 δ) ⊆ A) :
    ∃ b : Qg E3 vG,
      Metric.closedBall 0 1 ⊆ b.source ∧
      Qh (𝓡 3) (𝓡 3) ∞ b b.source ∧
      Qh (𝓡 3) (𝓡 3) ∞ b.symm b.target ∧
      b '' Metric.sphere 0 1 = range (fun q : aZ => e (q, 0)) ∧
      Disjoint (b '' Metric.closedBall 0 1) (Neg.neg '' (b '' Metric.closedBall 0 1)) := by
  have cAJ : closure A ⊆ Bᶜ :=
    closure_minimal (disjoint_left.mp hdis) hB.isClosed_compl
  have hzero (q : aZ) : (q, (0 : ℝ)) ∈ e.source :=
    hes.symm ▸ ⟨mem_univ _, neg_lt_zero.mpr hδ, hδ⟩
  have kH (y : vG) (hy : y ∈ e.target) :
      y ∈ closure A ↔ 0 ≤ (e.symm y).2 := by
    have hz := hes ▸ e.map_target hy
    constructor
    · intro hcl
      by_contra ht
      exact cAJ hcl (hn ⟨e.symm y,
        ⟨mem_univ _, hz.2.1, lt_of_not_ge ht⟩, e.right_inv hy⟩)
    · intro ht
      rcases lt_or_eq_of_le ht with ht | ht
      · exact subset_closure (hp ⟨e.symm y,
          ⟨mem_univ _, ht, hz.2.2⟩, e.right_inv hy⟩)
      · have hz0 : e.symm y = ((e.symm y).1, 0) := Prod.ext rfl ht.symm
        have hf : e ((e.symm y).1, 0) ∈ frontier A :=
          hfA.symm ▸ mem_range_self _
        rw [← hz0, e.right_inv hy] at hf
        exact frontier_subset_closure hf
  have hiA : interior (closure A) = A := by
    apply Subset.antisymm _ hA.subset_interior_closure
    intro y hy
    by_contra hyA
    have hyf : y ∈ frontier A := hA.frontier_eq.symm ▸ ⟨interior_subset hy, hyA⟩
    obtain ⟨q, rfl⟩ := hfA.subset hyf
    have himage : e.symm.IsImage (closure A) (univ ×ˢ Ici (0 : ℝ)) := by
      intro z hz
      simpa only [mem_prod, mem_univ, true_and, mem_Ici] using (kH z hz).symm
    have hpos := (himage.interior (e.map_source (hzero q))).mpr hy
    rw [e.left_inv (hzero q)] at hpos
    simp only [interior_prod_eq, interior_univ, interior_Ici, mem_prod,
      mem_univ, true_and, mem_Ioi, lt_self_iff_false] at hpos
  have cW : frontier (closure A) = range (fun q : aZ => e (q, 0)) := by
    rw [isClosed_closure.frontier_eq, hiA, ← hA.frontier_eq, hfA]
  let p := bUE.aK0 a
  have hps : p.source = {a}ᶜ := bUE.cUG a
  have hKs : closure A ⊆ p.source := by
    intro y hy
    rw [hps]
    intro heq
    exact cAJ hy (mem_singleton_iff.mp heq ▸ haB)
  obtain ⟨b, hbs, _, hb, hbi, hbK⟩ :=
    Poincare.Manifold.kG.qns p
      (bUE.c36 a)
      (contMDiffOn_of_mem_maximalAtlas (bUE.c37 a))
      (contMDiffOn_symm_of_mem_maximalAtlas (bUE.c37 a))
      isClosed_closure.isCompact hKs (by rw [hiA]) e he hei hδ hes.superset
      (het.trans hps.symm.subset) cW kH
  refine ⟨b, hbs, hb, hbi, (b.bF5 hbs hbK).trans cW, ?_⟩
  simpa only [hbK] using hanti
theorem z2C
    (F : aZ → vG)
    (hF : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ F)
    (hdis : Disjoint (range F) (Neg.neg '' range F)) :
    ∃ b : Qg E3 vG,
      Metric.closedBall 0 1 ⊆ b.source ∧
      Qh (𝓡 3) (𝓡 3) ∞ b b.source ∧
      Qh (𝓡 3) (𝓡 3) ∞ b.symm b.target ∧
      b '' Metric.sphere 0 1 = range F ∧
      Disjoint (b '' Metric.closedBall 0 1) (Neg.neg '' (b '' Metric.closedBall 0 1)) := by
  let : Qm aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := E3) (by rw [← Module.finrank_eq_rank]; norm_num)
      0 zero_le_one)
  let q₀ : aZ := Classical.choice inferInstance
  let a : vG := -F q₀
  have ha : a ∈ Neg.neg '' range F := ⟨F q₀, mem_range_self q₀, rfl⟩
  have haF : a ∉ range F := fun h => disjoint_left.mp hdis h ha
  obtain ⟨δ, hδ, e, hes, het, he, hei, heF⟩ :=
    bUE.qCj F hF a haF
  obtain ⟨A, B, hA, hB, hcA, hcB, hAB, hcover, hfA, hfB, hn, hp⟩ :=
    z2B e hδ hes
  have heS : range (fun q : aZ => e (q, 0)) = range F := by
    simp only [heF]
  rw [heS] at hcover hfA hfB
  rcases Poincare.Topology.zux
      (Homeomorph.neg vG) neg_neg hA hB hcA hcB
      (isConnected_range hF.contMDiff.continuous) hAB hcover hfA hfB hdis with
    ⟨hanti, eQM⟩ | ⟨hanti, eQM⟩
  · let J : Qk CylModel CylModel e8 e8 ∞ := {
      toEquiv := (Equiv.refl aZ).prodCongr (Equiv.neg ℝ)
      contMDiff_toFun := contMDiff_fst.prodMk contMDiff_snd.neg
      contMDiff_invFun := contMDiff_fst.prodMk contMDiff_snd.neg }
    let d := J.toHomeomorph.toOpenPartialHomeomorph.trans e
    have hds : d.source = univ ×ˢ Ioo (-δ) δ := by
      ext z
      change (z ∈ univ ∧ (z.1, -z.2) ∈ e.source) ↔ _
      rw [hes]
      change (True ∧ (True ∧ (-δ < -z.2 ∧ -z.2 < δ))) ↔
        (True ∧ (-δ < z.2 ∧ z.2 < δ))
      simp only [true_and]
      constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith
    have hdt : d.target = e.target := by simp [d]
    have hdF (q : aZ) : d (q, 0) = F q := by
      change e (q, -(0 : ℝ)) = F q
      rw [neg_zero, heF]
    have hdS : range (fun q : aZ => d (q, 0)) = range F := by
      simp only [hdF]
    obtain ⟨b, hbs, hb, hbi, hbS, c3Z⟩ := qCi
      a hA hB hAB (eQM ha) hanti d hδ hds (hdt ▸ het)
      (he.comp J.contMDiff.contMDiffOn inter_subset_right)
      (J.symm.contMDiff.comp_contMDiffOn (hei.mono inter_subset_left))
      (hfA.trans hdS.symm) (by
        rintro y ⟨z, hz, rfl⟩
        exact hp ⟨(z.1, -z.2), ⟨mem_univ _, by linarith [hz.2.2], by linarith [hz.2.1]⟩, rfl⟩)
      (by
        rintro y ⟨z, hz, rfl⟩
        exact hn ⟨(z.1, -z.2), ⟨mem_univ _, by linarith [hz.2.2], by linarith [hz.2.1]⟩, rfl⟩)
    exact ⟨b, hbs, hb, hbi, hbS.trans hdS, c3Z⟩
  · obtain ⟨b, hbs, hb, hbi, hbS, c3Z⟩ := qCi
      a hB hA hAB.symm (eQM ha) hanti e hδ hes het he hei
      (hfB.trans heS.symm) hn hp
    exact ⟨b, hbs, hb, hbi, hbS.trans heS, c3Z⟩
end Poincare.Projective
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem rWD :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
          ∀ {K : Set M}, Ql K → K ⊆ C.carrier →
            ∃ s ∈ Ioo 0 C.epsilon⁻¹, Disjoint K (C.j9.region s C.epsilon⁻¹) := by
  obtain ⟨ε₀, hε₀, cQ, bTE⟩ := dTm.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε K hK hKC
  have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  let U (s : Ioo 0 C.epsilon⁻¹) :=
    C.vQ ∪ C.j9.region (-C.epsilon⁻¹) s
  have hopen (s : Ioo 0 C.epsilon⁻¹) : IsOpen (U s) := by
    obtain ⟨-, -, heq, -⟩ := bTE C hε s
      ⟨(neg_lt_zero.mpr hR).trans s.property.1, s.property.2⟩
    rw [show U s = interior
      (C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) s)) from heq.symm]
    exact isOpen_interior
  have hcover : C.carrier ⊆ ⋃ s, U s := by
    intro x hx
    rcases C.b1R ▸ hx with hc | he
    · refine mem_iUnion.mpr ⟨⟨C.epsilon⁻¹ / 2, by constructor <;> linarith⟩, Or.inl hc⟩
    · have hh := (C.j9.aa3 x he).2
      rw [C.afa] at hh
      obtain ⟨s, hs, hsR⟩ := exists_between (max_lt hR hh.2)
      exact mem_iUnion.mpr ⟨⟨s, (le_max_left _ _).trans_lt hs, hsR⟩,
        Or.inr ⟨he, hh.1, (le_max_right _ _).trans_lt hs⟩⟩
  have hmono {s t : Ioo 0 C.epsilon⁻¹} (hst : s.val ≤ t.val) : U s ⊆ U t := by
    rintro x (hc | he)
    · exact Or.inl hc
    · exact Or.inr ⟨he.1, he.2.1, he.2.2.trans_le hst⟩
  have hdir : Directed (· ⊆ ·) U := by
    intro s t
    exact ⟨⟨max s.val t.val, s.property.1.trans_le (le_max_left _ _),
      max_lt s.property.2 t.property.2⟩,
      hmono (le_max_left _ _), hmono (le_max_right _ _)⟩
  let : Nonempty (Ioo 0 C.epsilon⁻¹) :=
    ⟨⟨C.epsilon⁻¹ / 2, by constructor <;> linarith⟩⟩
  obtain ⟨s, hKs⟩ := hK.elim_directed_cover U hopen (hKC.trans hcover) hdir
  refine ⟨s, s.property, disjoint_left.mpr ?_⟩
  intro x hxK hxpos
  rcases hKs hxK with hc | hneg
  · exact disjoint_left.mp C.byD hc hxpos.1
  · exact (not_lt_of_ge hneg.2.2.le) hxpos.2.1
theorem pd4 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (C D : nJ g), D.epsilon ≤ ε₀ →
          ∀ {U : Set M}, IsOpen U → C.j9.carrier ⊆ U →
            Disjoint C.vQ D.carrier → Ql (C.carrier ∪ U ∪ D.carrier) →
            ∃ s ∈ Ioo 0 D.epsilon⁻¹, D.j9.region s D.epsilon⁻¹ ⊆ U := by
  obtain ⟨ε₀, hε₀, cQ, htail⟩ := rWD.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C D hε U hU j6 hdis hcompact
  let K := (C.carrier ∪ U ∪ D.carrier) \ (C.carrier ∪ U)
  have hK : Ql K := hcompact.diff (C.rO.union hU)
  have hKD : K ⊆ D.carrier := fun x hx => hx.1.resolve_left hx.2
  obtain ⟨s, hs, kO⟩ := htail D hε hK hKD
  refine ⟨s, hs, ?_⟩
  intro x hx
  have hxD := D.aoh hx.1
  have hxA : x ∈ C.carrier ∪ U := by
    by_contra hnot
    exact disjoint_left.mp kO ⟨Or.inr hxD, hnot⟩ hx
  rcases hxA with hxC | hxU
  · rcases C.b1R ▸ hxC with hc | he
    · exact (disjoint_left.mp hdis hc hxD).elim
    · exact j6 he
  · exact hxU
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
private theorem adtb
    (N : d9 g) (hε : N.epsilon ≤ 1 / 1000) {γ : ℝ → M}
    (hγ : Qh 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc 0 1))
    (hstart : γ 0 ∉ N.carrier) (j6 : γ 1 ∉ N.carrier)
    {t : ℝ} (ht : t ∈ Icc 0 1) (mD : γ t ∈ N.lK) :
    ENNReal.ofReal ((1.9 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      g.pathELength γ 0 1 := by
  let : Bundle.RiemannianBundle (Qi (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hs := N.iO
  have hi := inv_pos.mpr N.epsilon_pos
  have hinv : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hε hi.le
    rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at h
    linarith
  have hdiam := N.bR1
    N.aay mD
  have hleft : ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      ENNReal.ofReal ((2 * Real.pi) * N.scale) + g.pathELength γ 0 t := by
    apply (N.dbv hε hstart).trans
    calc
      _ ≤ g.edist N.center (γ t) + g.edist (γ t) (γ 0) :=
        Manifold.riemannianEDist_triangle
      _ = g.edist N.center (γ t) + g.edist (γ 0) (γ t) := by
        rw [show g.edist (γ t) (γ 0) = g.edist (γ 0) (γ t) from
          Manifold.riemannianEDist_comm]
      _ ≤ _ := add_le_add hdiam (Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc_right ht.2)) rfl rfl ht.1)
  have hright : ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      ENNReal.ofReal ((2 * Real.pi) * N.scale) + g.pathELength γ t 1 :=
    (N.dbv hε j6).trans
      (Manifold.riemannianEDist_triangle.trans (add_le_add hdiam
        (Manifold.riemannianEDist_le_pathELength
          (hγ.mono (Icc_subset_Icc_left ht.1)) rfl rfl ht.2)))
  have hsum := add_le_add hleft hright
  have hadd : g.pathELength γ 0 t + g.pathELength γ t 1 = g.pathELength γ 0 1 :=
    Manifold.pathELength_add ht.1 ht.2
  rw [add_add_add_comm, hadd] at hsum
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
  by_contra hnot
  have hlt := ENNReal.add_lt_add_left
    (ENNReal.ofReal_ne_top (r := (2 * Real.pi) * N.scale + (2 * Real.pi) * N.scale))
    (lt_of_not_ge hnot)
  have hstrict := hsum.trans_lt hlt
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hstrict
  have hnum := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hstrict
  have hpi := mul_le_mul_of_nonneg_right Real.pi_le_four hs.le
  have hlen := mul_le_mul_of_nonneg_left hinv hs.le
  nlinarith
theorem adtc :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ x ∈ C.vQ, ∀ y ∉ C.carrier,
          ENNReal.ofReal ((1.9 : ℝ) * C.j9.scale * C.epsilon⁻¹) ≤
            g.edist x y := by
  obtain ⟨ε₀, hε₀, cQ, bTE⟩ := dTm.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε x hx y hy
  let : Bundle.RiemannianBundle (Qi (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hi := inv_pos.mpr C.epsilon_pos
  obtain ⟨hK, hKsub, -, cW, -, lP⟩ :=
    bTE C hε 0 ⟨neg_neg_of_pos hi, hi⟩
  let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) 0)
  have aB9 : IsClosed K := hK.isClosed
  have arA : frontier K = C.j9.lK := by
    exact cW.trans C.j9.bkT
  by_contra hnot
  obtain ⟨γ, h0, h1, hγ, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt (lt_of_not_ge hnot)
  have hconn : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hγ.continuousOn
  have mD : (γ '' Icc (0 : ℝ) 1 ∩ frontier K).Nonempty := by
    by_contra hn
    have hdisj : Disjoint (γ '' Icc (0 : ℝ) 1) (frontier K) :=
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn)
    have hcover : γ '' Icc (0 : ℝ) 1 ⊆ interior K ∪ Kᶜ := by
      intro z hz
      by_cases hzK : z ∈ K
      · left
        by_contra hzint
        exact disjoint_left.mp hdisj hz
          (show z ∈ frontier K from ⟨subset_closure hzK, hzint⟩)
      · exact Or.inr hzK
    rcases hconn.subset_or_subset isOpen_interior aB9.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hcover with hin | hout
    · exact hy (hKsub (interior_subset (hin ⟨1, by simp, h1⟩)))
    · exact hout ⟨0, by simp, h0⟩ (interior_subset (lP hx))
  obtain ⟨z, ⟨t, ht, rfl⟩, dbF⟩ := mD
  have jG := adtb C.j9
    (C.afa.trans_le (hε.trans cQ)) hγ
    (h0 ▸ (fun h => disjoint_left.mp C.byD hx h))
    (h1 ▸ (fun h => hy (C.aoh h))) ht (arA ▸ dbF)
  rw [C.afa] at jG
  exact not_lt_of_ge jG uj
theorem wd1 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (C : nJ g) (P : d9 g), C.epsilon ≤ ε₀ →
          P.epsilon = C.epsilon → P.center ∉ C.carrier →
          Disjoint C.vQ P.carrier := by
  obtain ⟨ε₁, hε₁, cQ, hthick⟩ := adtc.{u}
  obtain ⟨ε₂, hε₂, -, jg⟩ := d9.fS9.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C P hε heq hcenter
  let : Bundle.RiemannianBundle (Qi (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [disjoint_left]
  intro x aj8 hxP
  obtain ⟨q, hqP, hqC⟩ := mem_closure_iff.mp
    (C.dKV.symm ▸ aj8) P.carrier P.rO hxP
  obtain ⟨p, hpP, hpC⟩ := C.izB
    P.aNT.isPreconnected ⟨q, hqP, hqC⟩
    ⟨P.center, P.abQ P.aay,
      fun h => hcenter (C.a3e h)⟩
  have ixu : p ∈ closure C.j9.carrier :=
    closure_mono (C.j9.bW9 _ _)
      (C.aUy hpC)
  have adtd := (jg C.j9 P
    (C.afa.trans_le (hε.trans (min_le_right _ _)))
    (heq.trans_le (hε.trans (min_le_right _ _)))
    ⟨p, ixu, subset_closure hpP⟩).2
  have jG := hthick C (hε.trans (min_le_left _ _)) x aj8 P.center
    hcenter
  have j4 := P.kys
    (heq.trans_le (hε.trans ((min_le_left _ _).trans cQ))) (subset_closure hxP)
  rw [heq] at j4
  have hcomm : g.edist x P.center = g.edist P.center x := Manifold.riemannianEDist_comm
  rw [hcomm] at jG
  have hstrict : ENNReal.ofReal ((1.01 : ℝ) * P.scale * C.epsilon⁻¹) <
      ENNReal.ofReal ((1.9 : ℝ) * C.j9.scale * C.epsilon⁻¹) := by
    have hi := inv_pos.mpr C.epsilon_pos
    have hs := C.j9.iO
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right adtd hi.le, mul_pos hs hi]
  exact not_lt_of_ge jG (j4.trans_lt hstrict)
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem adtk :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ U : Set M, IsPreconnected U → (U \ C.carrier).Nonempty →
          (∃ s ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹,
            Disjoint U (C.j9.region (-C.epsilon⁻¹) s)) →
          Disjoint U C.vQ := by
  obtain ⟨ε₀, hε₀, cQ, bTE⟩ := dTm.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε U hU hout abH
  obtain ⟨s, hs, hdisj⟩ := abH
  obtain ⟨a, hleft, has⟩ := exists_between hs.1
  have ha : a ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ := ⟨hleft, has.trans hs.2⟩
  obtain ⟨hK, hKsub, -, cW, -, -⟩ := bTE C hε a ha
  let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) a)
  have cQO : frontier K ⊆ C.j9.region (-C.epsilon⁻¹) s := by
    rw [cW]
    rintro _ ⟨q, rfl⟩
    have hqa : (q, a) ∈ C.j9.acG :=
      ⟨mem_univ _, by simpa only [C.afa] using ha⟩
    refine ⟨C.j9.acj hqa, ?_⟩
    rw [C.j9.aib hqa]
    exact ⟨hleft, has⟩
  have kO : Disjoint U (frontier Kᶜ) := by
    rw [frontier_compl]
    exact hdisj.mono_right cQO
  obtain ⟨x, hxU, atQ⟩ := hout
  have hx : x ∈ interior Kᶜ := by
    rw [hK.isClosed.isOpen_compl.interior_eq]
    exact fun hxK => atQ (hKsub hxK)
  have hsub := Poincare.Topology.beV
    hU kO ⟨x, hxU, hx⟩
  exact disjoint_left.mpr fun y hyU aMC => interior_subset (hsub hyU) (Or.inl aMC)
theorem rWB :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ T : aaz g C.epsilon,
        ∀ i ∈ T.shape.active, ∀ j ∈ T.shape.active,
          T.b9 i = C.j9 → i < j → (T.b9 j).center ∉ C.carrier →
          Disjoint (T.b9 j).carrier C.vQ := by
  obtain ⟨ε₀, hε₀, cQ, kO⟩ :=
    adtk.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε T i hi j hj fO hij hcenter
  apply kO C hε (T.b9 j).carrier (T.b9 j).aNT.isPreconnected
    ⟨(T.b9 j).center,
      (T.b9 j).abQ (T.b9 j).aay, hcenter⟩
  obtain ⟨s, hs, hdisj⟩ := T.bcp i hi j hj hij
  refine ⟨s, ⟨hs.1, hs.2.trans (inv_pos.mpr C.epsilon_pos)⟩, ?_⟩
  simpa only [fO] using hdisj
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem adtS (C : nJ g)
    (T : aaz g C.epsilon)
    (j6 : C.j9.carrier ⊆ (T.aeA : Set M)) :
    frontier (C.carrier ∪ (T.aeA : Set M)) ⊆ frontier (T.aeA : Set M) := by
  intro x hx
  have hout := ((C.rO.union T.aeA.isOpen).frontier_eq ▸ hx).2
  rw [T.aeA.isOpen.frontier_eq]
  refine ⟨?_, fun h => hout (Or.inr h)⟩
  rcases frontier_union_subset C.carrier (T.aeA : Set M) hx with hC | hT
  · exact closure_mono j6 (frontier_subset_closure
      (C.gJN hC.1))
  · exact frontier_subset_closure hT.2
omit [Qd M] [Qf M] [T2Space M] [T3Space M] in
private theorem adtT {ε : ℝ} (T : aaz g ε)
    (hzero : 0 ∈ T.shape.active) (aKe : ∀ i ∈ T.shape.active, 0 ≤ i)
    {i : ℤ} (hi : i ∈ T.shape.active) (aeH : i - 1 ∉ T.shape.active) : i = 0 := by
  have hnonneg := aKe i hi
  cases hshape : T.shape with
  | finite a b =>
    simp only [hshape, ae6.active, mem_Icc] at hzero hi aeH
    omega
  | forward a =>
    simp only [hshape, ae6.active, mem_Ici] at hzero hi aeH
    omega
  | backward b =>
    simp only [hshape, ae6.active, mem_Iic] at hi aeH
    omega
  | aD7 =>
    simp only [hshape, ae6.active, mem_univ, not_true_eq_false] at aeH
theorem gC9 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ T : aaz g C.epsilon,
          0 ∈ T.shape.active → (∀ i ∈ T.shape.active, 0 ≤ i) →
          T.b9 0 = C.j9 →
          T.fS8 →
          ∀ x ∈ frontier (C.carrier ∪ (T.aeA : Set M)),
            ∃ b ∈ T.shape.active, b + 1 ∉ T.shape.active ∧
              x ∈ closure ((T.b9 b).region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) := by
  obtain ⟨ε₀, hε₀, cQ, bTE⟩ := ntd.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε T hzero aKe fO w7 x hx
  have j6 : C.j9.carrier ⊆ (T.aeA : Set M) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨0, hzero⟩, fO.symm ▸ hy⟩
  have cW := C.adtS T j6 hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp
    (T.adtU w7 cW)
  rcases T.adtV i.property cW hxi with
    ⟨aeH, abH⟩ | ⟨hnext, mo⟩
  · have hi : i.val = 0 := adtT T hzero aKe
      i.property aeH
    rw [hi, fO] at abH
    have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
    have w7 := (bTE C hε (-C.epsilon⁻¹ / 2) (by linarith)).2
    have hout := ((C.rO.union T.aeA.isOpen).frontier_eq ▸ hx).2
    exact (hout (Or.inl (w7 (Or.inr abH)))).elim
  · exact ⟨i.val, i.property, hnext, mo⟩
theorem adsI :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ (H : avV g) (T : aaz g C.epsilon),
          C.boW H T →
          ∀ x ∈ frontier (C.carrier ∪ (T.aeA : Set M)),
            ∃ b ∈ T.shape.active, b + 1 ∉ T.shape.active ∧
              x ∈ closure ((T.b9 b).region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) := by
  obtain ⟨ε₀, hε₀, cQ, cW⟩ := gC9.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε H T hT
  exact cW C hε T hT.bJc hT.nonnegative hT.bPP hT.dpc
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nJ.boW
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T3Space M]
  {g : RiemannianMetric 3 M} {C : nJ g} {H : avV g}
  {T : aaz g C.epsilon}
theorem rWC (hT : C.boW H T) :
    (∃ b, T.shape = .finite 0 b) ∨ T.shape = .forward 0 := by
  have hz := hT.bJc
  cases hs : T.shape with
  | finite a b =>
    have hab : a ≤ 0 ∧ 0 ≤ b := by simpa only [hs, ae6.active, mem_Icc] using hz
    have ha := hT.nonnegative a (by simp only [hs, ae6.active, mem_Icc]; omega)
    have ha0 : a = 0 := by omega
    exact Or.inl ⟨b, by rw [ha0]⟩
  | forward a =>
    have ha0 : a ≤ 0 := by simpa only [hs, ae6.active, mem_Ici] using hz
    have ha := hT.nonnegative a (by simp [hs, ae6.active])
    have heq : a = 0 := by omega
    exact Or.inr (by rw [heq])
  | backward b =>
    have hb : 0 ≤ b := by simpa only [hs, ae6.active, mem_Iic] using hz
    have hn := hT.nonnegative (-1) (by simp only [hs, ae6.active, mem_Iic]; omega)
    omega
  | aD7 =>
    have hn := hT.nonnegative (-1) (by simp [hs, ae6.active])
    omega
theorem lEG (hT : C.boW H T)
    {b : ℤ} (hb : b ∈ T.shape.active) (hnext : b + 1 ∉ T.shape.active) :
    T.shape = .finite 0 b := by
  rcases hT.rWC with ⟨c, hs⟩ | hs
  · have hb' : 0 ≤ b ∧ b ≤ c := by simpa only [hs, ae6.active, mem_Icc] using hb
    have feP : ¬ (0 ≤ b + 1 ∧ b + 1 ≤ c) := by
      simpa only [hs, ae6.active, mem_Icc] using hnext
    have hcb : c = b := by omega
    exact hcb ▸ hs
  · have hb' : 0 ≤ b := by simpa only [hs, ae6.active, mem_Ici] using hb
    have feP : ¬ 0 ≤ b + 1 := by
      simpa only [hs, ae6.active, mem_Ici] using hnext
    omega
end PoincareMT.nJ.boW
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem adsA :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 10000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (C D : nJ g), C.epsilon ≤ ε₀ → D.epsilon = C.epsilon →
          (D.aa4 ∩ C.carrier).Nonempty →
          (¬ D.aa4 ⊆ C.carrier) →
          ∃ a : ℝ, |a| = (0.05 : ℝ) * C.epsilon⁻¹ ∧
            a ∈ Ioo (-D.tZ.epsilon⁻¹) D.tZ.epsilon⁻¹ ∧
            range (fun q : aZ => D.tZ.cO (q, a)) ⊆
              C.j9.region ((0.9 : ℝ) * C.epsilon⁻¹) C.epsilon⁻¹ := by
  obtain ⟨ε₁, hε₁, _, kS⟩ := rWs.{u}
  obtain ⟨ε₂, hε₂, cQ, sO⟩ :=
    d9.pfp.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_right _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C D hC hDC nZ aso
  obtain ⟨x, _, ag8, cRz, hxD⟩ :=
    kS C D (hC.trans (min_le_left _ _)) nZ aso
  obtain ⟨σ, hσ, hsub⟩ := sO C.j9 D.tZ
    (C.afa.trans_le (hC.trans (min_le_right _ _)))
    (D.aA0.trans (hDC.trans C.afa.symm)) x ag8
    (by simpa only [C.afa] using cRz) hxD
  have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  have hshift : 0 < (0.05 : ℝ) * C.epsilon⁻¹ := mul_pos (by norm_num) hR
  refine ⟨σ * (0.05 : ℝ) * C.epsilon⁻¹, ?_, ?_, ?_⟩
  · rcases hσ with rfl | rfl
    · simp only [one_mul, abs_of_pos hshift]
    · rw [neg_one_mul, neg_mul, abs_neg, abs_of_pos hshift]
  · rw [D.aA0, hDC]
    rcases hσ with rfl | rfl <;> constructor <;> nlinarith
  · simpa only [C.afa] using hsub
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.nJ
theorem adtC :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ},
        0 < ε → ε ≤ ε₀ → ∀ (C D : nJ g),
        C.epsilon = ε → D.epsilon = ε → C.carrier ⊆ D.carrier →
        (frontier C.carrier ∩ D.vQ).Nonempty →
        ∀ {p : M}, p ∈ C.carrier →
          (⨅ z ∈ C.carrierᶜ, g.edist p z) +
            ENNReal.ofReal ((0.38 : ℝ) * D.tZ.scale * ε⁻¹) ≤
              ⨅ y ∈ D.carrierᶜ, g.edist p y := by
  obtain ⟨ε₁, hε₁, cQ, hdisjoint⟩ :=
    adtH.{u}
  obtain ⟨ε₂, hε₂, _, aIE⟩ := adtI.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε hεpos hε C D hC hD hCD kS p hp
  by_cases hdis : Disjoint C.carrier D.aa4
  · have lP := hdisjoint hεpos (hε.trans (min_le_left _ _)) C D hC hD hCD hdis
    apply (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)).trans
      (D.adtD C lP hp)
    rw [hD]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (0.38 : ℝ) ≤ 0.9) D.tZ.iO.le)
      (inv_pos.mpr hεpos).le
  · have nZ : (D.aa4 ∩ C.carrier).Nonempty := by
      rw [inter_comm]
      exact not_disjoint_iff_nonempty_inter.mp hdis
    have aso := C.ads5 D hCD kS
    apply C.adtF D hCD ?_ hp
    intro z hz y hy
    simpa only [hD] using aIE C D (hC ▸ hε.trans (min_le_right _ _))
      (hD.trans hC.symm) nZ aso hz hy
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
theorem pec :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ},
      ∀ (C : aaz g ε) (N S : d9 g), ε ≤ ε₀ →
        N.epsilon = ε → N.btt S →
        (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
        ∀ b ∈ C.shape.active, b + 1 ∉ C.shape.active →
          N.center ∈ closure ((C.b9 b).region (ε⁻¹ / 2) ε⁻¹) →
          N.center ∉ C.aeA →
          (C.b9 b).region (ε⁻¹ / 2) ε⁻¹ ⊆ N.carrier →
          N.region (-ε⁻¹) (-ε⁻¹ / 2) ⊆ (C.b9 b).carrier →
          (C.b9 b).carrier ∩ N.carrier ⊆
            (C.b9 b).region (-ε⁻¹ / 2) ε⁻¹ ∩ N.region (-ε⁻¹) (ε⁻¹ / 2) →
          ∃ D : aaz g ε,
            D.shape = C.shape.extendRight ∧ C.IsExtension D ∧
            D.axq = insert S C.axq ∧ D.b9 (b + 1) = N ∧
            (D.aeA : Set M) = (C.aeA : Set M) ∪ N.carrier := by
  obtain ⟨ε₀, hε₀, cQ, adt5⟩ := adt6.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C N S hε heq aap hsep b hb hnext
    cW hout hpos hneg ars
  classical
  let shape := C.shape.extendRight
  have hshape : shape.active = insert (b + 1) C.shape.active :=
    ae6.jK4 hb hnext
  have hmax (i : ℤ) (hi : i ∈ C.shape.active) : i ≤ b :=
    ae6.rWN hb hnext hi
  let F : ℤ → d9 g := fun i => if i = b + 1 then N else C.b9 i
  have bRb : F (b + 1) = N := by simp [F]
  have bNT (i : ℤ) (hi : i ∈ C.shape.active) : F i = C.b9 i := by
    have hne : i ≠ b + 1 := by have := hmax i hi; omega
    simp [F, hne]
  have hmem (i : ℤ) : i ∈ shape.active ↔ i = b + 1 ∨ i ∈ C.shape.active := by
    rw [hshape, mem_insert_iff]
  have rWO (i : ℤ) (hi : i ∈ shape.active) : i ≤ b + 1 := by
    rcases (hmem i).mp hi with rfl | hi
    · exact le_rfl
    · have := hmax i hi; omega
  have hadj (i : ℤ) (hi : i ∈ shape.active) (hj : i + 1 ∈ shape.active) :
      i ∈ C.shape.active ∧ (i = b ∨ i + 1 ∈ C.shape.active) := by
    have bZg : i ∈ C.shape.active := by
      rcases (hmem i).mp hi with h | h
      · have := rWO (i + 1) hj; omega
      · exact h
    refine ⟨bZg, ?_⟩
    rcases (hmem (i + 1)).mp hj with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h
  have hεpos : 0 < ε := heq ▸ N.epsilon_pos
  have hεb := C.aaX b hb
  have adt7 : N.center ∈ frontier (C.b9 b).carrier := by
    rw [(C.b9 b).rO.frontier_eq]
    refine ⟨closure_mono ((C.b9 b).bW9 _ _) cW, ?_⟩
    intro hx
    exact hout (mem_iUnion.mpr ⟨⟨b, hb⟩, hx⟩)
  have adt8 := (C.b9 b).adt9
    (by simpa only [hεb] using hε.trans cQ) adt7
  have dRI (i : ℤ) (hi : i ∈ C.shape.active) : N.center ≠ (C.b9 i).center := by
    intro he
    apply hout
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, he ▸
      (C.b9 i).abQ (C.b9 i).aay⟩
  have i7z (i : ℤ) (hi : i ∈ C.shape.active) :
      Disjoint N.carrier ((C.b9 i).region (-ε⁻¹) (-ε⁻¹ / 2)) :=
    adt5 C N hε heq hsep b hb cW hout i hi (hmax i hi)
  have adq : ((C.b9 b).carrier ∩ N.carrier).Nonempty := by
    obtain ⟨x, hx⟩ := ((C.b9 b).aXh
      (a := ε⁻¹ / 2) (b := ε⁻¹) (by rw [hεb]; have := inv_pos.mpr hεpos; linarith)
      (by rw [hεb]) (by have := inv_pos.mpr hεpos; linarith)).nonempty
    exact ⟨x, hx.1, hpos hx⟩
  let D : aaz g ε := {
    shape := shape
    b9 := F
    axq := insert S C.axq
    selected := by
      intro i hi
      rcases (hmem i).mp hi with rfl | hi
      · exact ⟨S, Or.inl rfl, bRb ▸ aap⟩
      · obtain ⟨T, hT, hs⟩ := C.selected i hi
        exact ⟨T, mem_insert_of_mem _ hT, bNT i hi ▸ hs⟩
    aBj := ⟨b + 1, (hmem _).mpr (Or.inl rfl)⟩
    aaX := by
      intro i hi
      rcases (hmem i).mp hi with rfl | hi
      · rw [bRb]; exact heq
      · rw [bNT i hi]; exact C.aaX i hi
    boJ := by
      intro i hi j hj hij
      rcases (hmem i).mp hi with rfl | hi
      · rcases (hmem j).mp hj with rfl | hj
        · exact (hij rfl).elim
        · rw [bRb, bNT j hj]; exact dRI j hj
      · rcases (hmem j).mp hj with rfl | hj
        · rw [bNT i hi, bRb]; exact (dRI i hi).symm
        · rw [bNT i hi, bNT j hj]; exact C.boJ hi hj hij
    aX5 := by
      intro i hi hj
      obtain ⟨hi, rfl | hj⟩ := hadj i hi hj
      · rw [bNT i hi, bRb]; exact adq
      · rw [bNT i hi, bNT (i + 1) hj]; exact C.aX5 i hi hj
    aBY := by
      intro i hi hj
      obtain ⟨hi, rfl | hj⟩ := hadj i hi hj
      · rw [bNT i hi, bRb]; exact ⟨hpos, hneg⟩
      · rw [bNT i hi, bNT (i + 1) hj]; exact C.aBY i hi hj
    aGi := by
      intro i hi hj
      obtain ⟨hi, rfl | hj⟩ := hadj i hi hj
      · rw [bNT i hi, bRb]; exact ars
      · rw [bNT i hi, bNT (i + 1) hj]; exact C.aGi i hi hj
    bcp := by
      intro i hi j hj hij
      have bZg : i ∈ C.shape.active := by
        rcases (hmem i).mp hi with h | h
        · have := rWO j hj; omega
        · exact h
      rw [bNT i bZg]
      rcases (hmem j).mp hj with rfl | hj
      · rw [bRb]
        exact ⟨-ε⁻¹ / 2, ⟨by have := inv_pos.mpr hεpos; linarith,
          by have := inv_pos.mpr hεpos; linarith⟩, i7z i bZg⟩
      · rw [bNT j hj]
        exact C.bcp i bZg j hj hij
    bkI := by
      intro i hi hj
      obtain ⟨hi, rfl | hj⟩ := hadj i hi hj
      · rw [bNT i hi, bRb]; simpa only [hεb] using adt8
      · rw [bNT i hi, bNT (i + 1) hj]; exact C.bkI i hi hj }
  refine ⟨D, rfl, ⟨?_, subset_insert _ _, ?_⟩, rfl, bRb, ?_⟩
  · intro i hi
    exact (hmem i).mpr (Or.inr hi)
  · intro i hi
    exact (bNT i hi).symm
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rcases (hmem i.1).mp i.2 with h | h
      · exact Or.inr (by simpa only [D, h, bRb] using hi)
      · exact Or.inl (mem_iUnion.mpr ⟨⟨i.1, h⟩,
          by simpa only [D, bNT i.1 h] using hi⟩)
    · rintro (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨⟨i.1, (hmem i.1).mpr (Or.inr i.2)⟩,
          by simpa only [D, bNT i.1 i.2] using hi⟩
      · exact mem_iUnion.mpr ⟨⟨b + 1, (hmem _).mpr (Or.inl rfl)⟩,
          by simpa only [D, bRb] using hx⟩
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
theorem aaz.ac76 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) {a b : ℤ},
      C.shape = ae6.finite a b → epsilon ≤ oB →
      (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
        ((C.b9 (i + 1)).center ∈
              closure ((C.b9 i).region 0 epsilon⁻¹) ∧
            (C.b9 (i + 1)).center ∉ (C.b9 i).carrier) ∨
          ((C.b9 i).center ∈
              closure ((C.b9 (i + 1)).region (-epsilon⁻¹) 0) ∧
            (C.b9 i).center ∉ (C.b9 (i + 1)).carrier)) →
      ∃ D : aaz g epsilon,
        D.shape = ae6.finite a b ∧
        D.axq = C.axq ∧
        D.b9 = (fun i => (C.b9 (a + b - i)).reverse) ∧
        (⋃ i ∈ D.shape.active, (D.b9 i).carrier) =
          (⋃ i ∈ C.shape.active, (C.b9 i).carrier) := by
  classical
  obtain ⟨ei, hip, adir, heights⟩ :=
    aaz.kxv.{u}
  obtain ⟨es, hsp, _, scales⟩ :=
    d9.b1i.{u} (α := (1 / 1000 : ℝ))
      (by norm_num)
  let B0 : ℝ := Real.sqrt 2 * (Real.pi + 1)
  have hB0 : 0 < B0 := by dsimp only [B0]; positivity
  have hden : 0 < 1000 * (B0 + 1) := by positivity
  refine ⟨min ei (min es (min (1 / 10000) (1 / (1000 * (B0 + 1))))),
    lt_min hip (lt_min hsp (lt_min (by norm_num) (div_pos zero_lt_one hden))),
    (min_le_left _ _).trans adir, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a b hshape he hinc
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Bundle.RiemannianBundle (Qi (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hcomm (x y : M) : g.edist x y = g.edist y x := Manifold.riemannianEDist_comm
  rcases le_min_iff.mp he with ⟨hei, hrest⟩
  rcases le_min_iff.mp hrest with ⟨hes, hrest⟩
  rcases le_min_iff.mp hrest with ⟨eET, i6Y⟩
  let L : ℝ := epsilon⁻¹
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by
    rw [hshape]
    rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha : a ∈ C.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have aqp : 0 < epsilon := C.aaX a ha ▸ (C.b9 a).epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have hNU (i : ℤ) (hi : i ∈ C.shape.active) : (C.b9 i).carrier ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨i, hi, hx⟩
  have hdom (i : ℤ) (hi : i ∈ C.shape.active) {t : ℝ}
      (ht : t ∈ Ioo (-L) L) : t ∈ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹ := by
    rw [C.aaX i hi]
    exact ht
  obtain ⟨F, hF⟩ := heights C hshape hei
  obtain ⟨_, _, _, ahw, horder⟩ :=
    C.i6M hshape F hF
  let q : ℤ → aZ := fun i =>
    ((C.b9 i).dD (C.b9 i).center).1
  let S : ℤ → ℝ → Set M := fun i t =>
    range (fun v : aZ => (C.b9 i).cO (v, t))
  let A : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (U \ S i t)
      ((C.b9 i).cO (q i, (t - L) / 2))
  have fSI (i : ℤ) (hi : i ∈ C.shape.active) (t : ℝ) (ht : t ∈ Ioo (-L) L) :
      A i t = U ∩ (F i) ⁻¹' Iio t := (ahw i hi t ht).2.1
  have hT : 3 * L / 4 ∈ Ioo (-L) L := by
    constructor <;> linarith only [hL]
  have aIi : 3 * L / 4 ∈ Ioo (L / 2) L := by
    constructor <;> linarith only [hL]
  have adis (i : ℤ) (hi : i ∈ C.shape.active) (hn : i + 1 ∈ C.shape.active)
      (x : M) (hx : x ∈ (C.b9 i).carrier) : F (i + 1) x < L / 2 := by
    have hav (y : M) (hy : y ∈ (C.b9 i).carrier) : F (i + 1) y ≠ L / 2 := by
      by_cases hyn : y ∈ (C.b9 (i + 1)).carrier
      · rw [(hF (i + 1) hn).2.1 y hyn]
        exact ne_of_lt (C.aGi i hi hn ⟨hy, hyn⟩).2.2.2
      · rcases (hF (i + 1) hn).2.2 y (hNU i hi hy) hyn with hm | hp
        · rw [hm]
          linarith only [hL]
        · rw [hp]
          linarith only [hL]
    apply (C.b9 i).aNT.isPreconnected.gt_of_ne
      ((hF (i + 1) hn).1.mono (hNU i hi)) hav ?_ hx
    have ht : -(3 * L / 4) ∈ Ioo (-L) L := by
      constructor <;> linarith only [hL]
    let z : e8 := (q (i + 1), -(3 * L / 4))
    have hz : z.2 ∈ Ioo (-(C.b9 (i + 1)).epsilon⁻¹) (C.b9 (i + 1)).epsilon⁻¹ :=
      hdom (i + 1) hn ht
    have hyn : (C.b9 (i + 1)).cO z ∈ (C.b9 (i + 1)).carrier :=
      (C.b9 (i + 1)).acj ⟨mem_univ _, hz⟩
    have adit : (C.b9 (i + 1)).cO z ∈
        (C.b9 (i + 1)).region (-L) (-L / 2) := by
      refine ⟨hyn, ?_⟩
      rw [(C.b9 (i + 1)).aon z hz]
      change -L < -(3 * L / 4) ∧ -(3 * L / 4) < -L / 2
      constructor <;> linarith only [hL]
    refine ⟨(C.b9 (i + 1)).cO z,
      (C.aBY i hi hn).2 adit, ?_⟩
    rw [(hF (i + 1) hn).2.1 _ hyn, (C.b9 (i + 1)).aon z hz]
    change -(3 * L / 4) < L / 2
    linarith only [hL]
  have mo (i : ℤ) (hi : i ∈ C.shape.active) (j : ℤ)
      (hj : j ∈ C.shape.active) (hij : i < j) :
      Disjoint (C.b9 i).carrier ((C.b9 j).region (3 * L / 4) L) := by
    have hn : i + 1 ∈ C.shape.active := by
      apply (aaD (i + 1)).mpr
      obtain ⟨hai, hib⟩ := (aaD i).mp hi
      obtain ⟨haj, hjb⟩ := (aaD j).mp hj
      constructor <;> omega
    have hstart : (C.b9 i).carrier ⊆ A (i + 1) (3 * L / 4) := by
      intro x hx
      rw [fSI (i + 1) hn _ hT]
      refine ⟨hNU i hi hx, ?_⟩
      have hh := adis i hi hn x hx
      change F (i + 1) x < 3 * L / 4
      linarith only [hh, hL]
    have lU : (C.b9 i).carrier ⊆ A j (3 * L / 4) := by
      by_cases heq : i + 1 = j
      · exact heq ▸ hstart
      · have hlt : i + 1 < j := by omega
        have aj4 : U ∩ closure (A (i + 1) (3 * L / 4)) ⊆ A j (3 * L / 4) :=
          (horder (i + 1) hn j hj hlt _ aIi _ aIi).1
        exact fun x hx => aj4 ⟨hNU i hi hx, subset_closure (hstart hx)⟩
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have cQ := lU hxi
    rw [fSI j hj _ hT] at cQ
    have ju := (hF j hj).2.1 x hxj.1
    have aEn : F j x < 3 * L / 4 := cQ.2
    rw [ju] at aEn
    exact (not_lt_of_ge aEn.le) hxj.2.1
  have fg0 : (999 : ℝ) / 1000 ≤ Real.sqrt (1 - epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [eET])
  have gx4 : Real.sqrt (1 + epsilon) ≤ (1001 : ℝ) / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [eET]⟩
  have dvP : B0 ≤ L / 1000 := by
    have aed := (le_div_iff₀ hden).mp i6Y
    have hBe : B0 * epsilon ≤ 1 / 1000 := by nlinarith only [aed, aqp]
    calc
      B0 ≤ (1 / 1000) / epsilon := (le_div_iff₀ aqp).mpr hBe
      _ = L / 1000 := by dsimp only [L]; ring
  have d7 (N : d9 g) (heN : N.epsilon = epsilon) (y : M)
      (hy : y ∈ closure N.carrier) (hout : y ∉ N.carrier) (s : ℝ) (hs : 0 < s)
      (hlo : (999 : ℝ) / 1000 * s ≤ N.scale)
      (hhi : N.scale ≤ (1001 : ℝ) / 1000 * s) :
      ENNReal.ofReal ((0.99 : ℝ) * s * L) ≤ g.edist N.center y ∧
        g.edist N.center y ≤ ENNReal.ofReal ((1.01 : ℝ) * s * L) := by
    have hd := N.jBW hy hout
    rw [heN] at hd
    constructor
    · apply (ENNReal.ofReal_le_ofReal ?_).trans hd.1
      change (0.99 : ℝ) * s * L ≤ N.scale * Real.sqrt (1 - epsilon) * L
      calc
        _ ≤ ((999 / 1000) * s) * (999 / 1000) * L := by
          nlinarith only [mul_pos hs hL]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul hlo fg0 (by norm_num) N.iO.le) hL.le
    · apply hd.2.trans (ENNReal.ofReal_le_ofReal ?_)
      change N.scale * Real.sqrt (1 + epsilon) * (L + B0) ≤ (1.01 : ℝ) * s * L
      calc
        _ ≤ ((1001 / 1000) * s) * (1001 / 1000) * (L + B0) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hhi gx4 (Real.sqrt_nonneg _) (by positivity))
            (by positivity)
        _ ≤ ((1001 / 1000) * s) * (1001 / 1000) * (L + L / 1000) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl dvP) (by positivity)
        _ ≤ _ := by nlinarith only [mul_pos hs hL]
  have bqz (i : ℤ) (hi : i ∈ C.shape.active) (hn : i + 1 ∈ C.shape.active) :
      ENNReal.ofReal ((0.99 : ℝ) * (C.b9 (i + 1)).scale * L) ≤
          g.edist (C.b9 (i + 1)).center (C.b9 i).center ∧
        g.edist (C.b9 (i + 1)).center (C.b9 i).center ≤
          ENNReal.ofReal ((1.01 : ℝ) * (C.b9 (i + 1)).scale * L) := by
    rcases hinc i hi hn with ⟨hy, hout⟩ | ⟨hy, hout⟩
    · have hinter : ((C.b9 (i + 1)).carrier ∩ (C.b9 i).carrier).Nonempty := by
        obtain ⟨x, hxi, hxn⟩ := C.aX5 i hi hn
        exact ⟨x, hxn, hxi⟩
      have hratio := (scales (C.b9 (i + 1)) (C.b9 i)
        (by rw [C.aaX (i + 1) hn]; exact hes)
        (by rw [C.aaX i hi]; exact hes) hinter).2
      have hlo : (999 : ℝ) / 1000 * (C.b9 (i + 1)).scale ≤ (C.b9 i).scale :=
        ((lt_div_iff₀ (C.b9 (i + 1)).iO).mp
          (show (999 : ℝ) / 1000 < (C.b9 i).scale / (C.b9 (i + 1)).scale by
            linarith only [(abs_lt.mp hratio).1])).le
      have hhi : (C.b9 i).scale ≤ (1001 : ℝ) / 1000 * (C.b9 (i + 1)).scale :=
        ((div_lt_iff₀ (C.b9 (i + 1)).iO).mp
          (show (C.b9 i).scale / (C.b9 (i + 1)).scale < (1001 : ℝ) / 1000 by
            linarith only [(abs_lt.mp hratio).2])).le
      rw [hcomm (C.b9 (i + 1)).center (C.b9 i).center]
      exact d7 (C.b9 i) (C.aaX i hi) (C.b9 (i + 1)).center
        (closure_mono (fun _ hx => hx.1) hy) hout (C.b9 (i + 1)).scale
        (C.b9 (i + 1)).iO hlo hhi
    · apply d7 (C.b9 (i + 1)) (C.aaX (i + 1) hn) (C.b9 i).center
        (closure_mono (fun _ hx => hx.1) hy) hout (C.b9 (i + 1)).scale
        (C.b9 (i + 1)).iO
      · nlinarith only [(C.b9 (i + 1)).iO]
      · nlinarith only [(C.b9 (i + 1)).iO]
  let r : ℤ → ℤ := fun i => a + b - i
  have hrmem (i : ℤ) (hi : i ∈ Icc a b) : r i ∈ Icc a b := by
    obtain ⟨hai, hib⟩ := hi
    dsimp only [r]
    constructor <;> omega
  have diM (i : ℤ) (hi : i ∈ Icc a b) : r i ∈ C.shape.active :=
    (aaD (r i)).mpr (hrmem i hi)
  have rTv (i : ℤ) : r (r i) = i := by dsimp only [r]; omega
  have euF (i : ℤ) : r i = r (i + 1) + 1 := by dsimp only [r]; omega
  let D : aaz g epsilon := {
    shape := ae6.finite a b
    b9 := fun i => (C.b9 (r i)).reverse
    axq := C.axq
    selected := by
      intro i hi
      obtain ⟨P, hP, heq, jg, hcenter, o7, aaW, σ, hσ, hmap⟩ :=
        C.selected (r i) (diM i hi)
      refine ⟨P, hP, heq, jg, hcenter, o7, aaW, -σ, ?_, ?_⟩
      · rcases hσ with hσ | hσ
        · exact Or.inr (by rw [hσ])
        · exact Or.inl (by rw [hσ]; norm_num)
      · intro z hz
        change z.2 ∈ Ioo (-(C.b9 (r i)).epsilon⁻¹)
          (C.b9 (r i)).epsilon⁻¹ at hz
        change (C.b9 (r i)).cO (z.1, -z.2) =
          P.cO (z.1, -σ * z.2)
        have hz' : (-z.2) ∈ Ioo (-(C.b9 (r i)).epsilon⁻¹)
            (C.b9 (r i)).epsilon⁻¹ := by
          change -(C.b9 (r i)).epsilon⁻¹ < -z.2 ∧
            -z.2 < (C.b9 (r i)).epsilon⁻¹
          constructor <;> linarith only [hz.1, hz.2]
        rw [hmap (z.1, -z.2) hz']
        congr 1
        exact Prod.ext rfl (by ring)
    aBj := ⟨a, le_rfl, hab⟩
    aaX := fun i hi => C.aaX (r i) (diM i hi)
    boJ := by
      intro i hi j hj hij
      change (C.b9 (r i)).center ≠ (C.b9 (r j)).center
      apply C.boJ (diM i hi) (diM j hj)
      intro heq
      have hh := congrArg r heq
      have heq' : i = j := by simpa only [rTv] using hh
      exact hij heq'
    aX5 := by
      intro i hi hn
      have hlo := diM (i + 1) hn
      have hhi := diM i hi
      have hnext : r (i + 1) + 1 ∈ C.shape.active := euF i ▸ hhi
      obtain ⟨x, a1i, bn4⟩ := C.aX5 (r (i + 1)) hlo hnext
      rw [← euF i] at bn4
      exact ⟨x, bn4, a1i⟩
    aBY := by
      intro i hi hn
      have hlo := diM (i + 1) hn
      have hhi := diM i hi
      have hnext : r (i + 1) + 1 ∈ C.shape.active := euF i ▸ hhi
      have hq := C.aBY (r (i + 1)) hlo hnext
      rw [← euF i] at hq
      constructor
      · change (C.b9 (r i)).reverse.region (epsilon⁻¹ / 2) epsilon⁻¹ ⊆
          (C.b9 (r (i + 1))).carrier
        simpa only [d9.bFP, neg_div] using hq.2
      · change (C.b9 (r (i + 1))).reverse.region (-epsilon⁻¹) (-epsilon⁻¹ / 2) ⊆
          (C.b9 (r i)).carrier
        simpa only [d9.bFP, neg_div, neg_neg] using hq.1
    aGi := by
      intro i hi hn x hx
      have hlo := diM (i + 1) hn
      have hhi := diM i hi
      have hnext : r (i + 1) + 1 ∈ C.shape.active := euF i ▸ hhi
      have ho := C.aGi (r (i + 1)) hlo hnext
      rw [← euF i] at ho
      have hh := ho ⟨hx.2, hx.1⟩
      constructor
      · change x ∈ (C.b9 (r i)).carrier ∧
          -L / 2 < -((C.b9 (r i)).dD x).2 ∧
          -((C.b9 (r i)).dD x).2 < L
        exact ⟨hx.1, by linarith only [hh.2.2.2], by linarith only [hh.2.2.1]⟩
      · change x ∈ (C.b9 (r (i + 1))).carrier ∧
          -L < -((C.b9 (r (i + 1))).dD x).2 ∧
          -((C.b9 (r (i + 1))).dD x).2 < L / 2
        exact ⟨hx.2, by linarith only [hh.1.2.2], by linarith only [hh.1.2.1]⟩
    bcp := by
      intro i hi j hj hij
      have hji : r j < r i := by dsimp only [r]; omega
      refine ⟨-(3 * L / 4), ⟨by linarith only [hL], by linarith only [hL]⟩, ?_⟩
      change Disjoint (C.b9 (r j)).carrier
        ((C.b9 (r i)).reverse.region (-L) (-(3 * L / 4)))
      simpa only [d9.bFP, neg_neg] using
        mo (r j) (diM j hj) (r i) (diM i hi) hji
    bkI := by
      intro i hi hn
      have hlo := diM (i + 1) hn
      have hhi := diM i hi
      have hnext : r (i + 1) + 1 ∈ C.shape.active := euF i ▸ hhi
      have hd := bqz (r (i + 1)) hlo hnext
      rw [← euF i] at hd
      exact hd }
  refine ⟨D, rfl, rfl, rfl, ?_⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨r i, diM i hi, hxi⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨r i, hrmem i ((aaD i).mp hi), ?_⟩
    change x ∈ (C.b9 (r (r i))).carrier
    rw [rTv]
    exact hxi
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ}
open Classical in
theorem adhn
    (C : aaz g epsilon)
    {a0 b0 : ℤ} (hshape : C.shape = ae6.finite a0 b0)
    (H : ℤ → M → ℝ)
    (hH : ∀ i ∈ C.shape.active,
      ContinuousOn (H i) (⋃ j ∈ C.shape.active, (C.b9 j).carrier) ∧
      (∀ x ∈ (C.b9 i).carrier,
        H i x = ((C.b9 i).dD x).2) ∧
      (∀ x ∈ (⋃ j ∈ C.shape.active, (C.b9 j).carrier),
        x ∉ (C.b9 i).carrier →
          H i x = -epsilon⁻¹ ∨ H i x = epsilon⁻¹))
    (e : ℤ → OpenPartialHomeomorph e8 M)
    (A : ℤ → Diffeomorph (𝓡 2) (𝓡 2)
      aZ aZ ∞)
    (D : ℤ → Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞)
    (he : ∀ i ∈ C.shape.active,
      (e i).source = univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ ∧
      (e i).target = (C.b9 i).carrier ∧
      (∀ z ∈ univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹,
        ((C.b9 i).dD (e i z)).2 = z.2))
    (fO : ∀ i : ℤ, ∀ z : e8, (D i z).1 = A i z.1)
    (j8 : ∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
      ∀ q : aZ,
        D i (q, 23 * epsilon⁻¹ / 32) ∈
          univ ×ˢ Ioo (-epsilon⁻¹) (epsilon⁻¹ / 2) ∧
        D i (q, 23 * epsilon⁻¹ / 32) =
          (e (i + 1)).symm (e i (q, 23 * epsilon⁻¹ / 32)) ∧
        e (i + 1) (D i (q, 23 * epsilon⁻¹ / 32)) =
          e i (q, 23 * epsilon⁻¹ / 32)) :
    let L := epsilon⁻¹
    let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
    let a := 23 * L / 32
    let b := 25 * L / 32
    let q0 : ℤ → aZ := fun i =>
      ((C.b9 i).dD (C.b9 i).center).1
    let S : ℤ → ℝ → Set M := fun i t =>
      range (fun q : aZ => (C.b9 i).cO (q, t))
    let bkH : ℤ → ℝ → Set M := fun i t =>
      connectedComponentIn (U \ S i t)
        ((C.b9 i).cO (q0 i, (t - L) / 2))
    let bmJ : ℤ → ℝ → Set M := fun i t =>
      connectedComponentIn (U \ S i t)
        ((C.b9 i).cO (q0 i, (t + L) / 2))
    let W : ℤ → Set M := fun i => if i ∈ C.shape.active then
      ((C.b9 i).carrier ∩
        (if i - 1 ∈ C.shape.active then bmJ (i - 1) a else univ)) ∩
        (if i + 1 ∈ C.shape.active then bkH i b else univ) else ∅
    let f : ℤ → aZ → ℝ := fun i q =>
      (D (i - 1) ((A (i - 1)).symm q, a)).2
    let lo : ℤ → aZ → ℝ := fun i q =>
      if i - 1 ∈ C.shape.active then f i q else -L
    let hi : ℤ → ℝ := fun i => if i + 1 ∈ C.shape.active then b else L
    let Q : ℤ → Set e8 := fun i =>
      {z | lo i z.1 < z.2 ∧ z.2 < hi i}
    (∀ i : ℤ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f i)) ∧
    (∀ i ∈ C.shape.active, i - 1 ∈ C.shape.active →
      (∀ q : aZ, f i q ∈ Ioo (-L) (L / 2)) ∧
      S (i - 1) a = range (fun q : aZ => e i (q, f i q))) ∧
    (∀ i ∈ C.shape.active,
      (e i).symm '' W i = Q i ∧
      (e i).source ∩ (e i) ⁻¹' W i = Q i ∧
      Q i ⊆ (e i).source ∧
      (∀ q : aZ, lo i q < 3 * L / 4 ∧ 3 * L / 4 < hi i) ∧
      (∀ q : aZ, e i (q, 3 * L / 4) ∈ W i)) := by
  classical
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let L : ℝ := epsilon⁻¹
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let a : ℝ := 23 * L / 32
  let b : ℝ := 25 * L / 32
  let q0 : ℤ → aZ := fun i =>
    ((C.b9 i).dD (C.b9 i).center).1
  let S : ℤ → ℝ → Set M := fun i t =>
    range (fun q : aZ => (C.b9 i).cO (q, t))
  let bkH : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (U \ S i t)
      ((C.b9 i).cO (q0 i, (t - L) / 2))
  let bmJ : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (U \ S i t)
      ((C.b9 i).cO (q0 i, (t + L) / 2))
  let W : ℤ → Set M := fun i => if i ∈ C.shape.active then
    ((C.b9 i).carrier ∩
      (if i - 1 ∈ C.shape.active then bmJ (i - 1) a else univ)) ∩
      (if i + 1 ∈ C.shape.active then bkH i b else univ) else ∅
  let f : ℤ → aZ → ℝ := fun i q =>
    (D (i - 1) ((A (i - 1)).symm q, a)).2
  let lo : ℤ → aZ → ℝ := fun i q =>
    if i - 1 ∈ C.shape.active then f i q else -L
  let hi : ℤ → ℝ := fun i => if i + 1 ∈ C.shape.active then b else L
  let Q : ℤ → Set e8 := fun i =>
    {z | lo i z.1 < z.2 ∧ z.2 < hi i}
  change (∀ i : ℤ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f i)) ∧
    (∀ i ∈ C.shape.active, i - 1 ∈ C.shape.active →
      (∀ q : aZ, f i q ∈ Ioo (-L) (L / 2)) ∧
      S (i - 1) a = range (fun q : aZ => e i (q, f i q))) ∧
    (∀ i ∈ C.shape.active,
      (e i).symm '' W i = Q i ∧
      (e i).source ∩ (e i) ⁻¹' W i = Q i ∧
      Q i ⊆ (e i).source ∧
      (∀ q : aZ, lo i q < 3 * L / 4 ∧ 3 * L / 4 < hi i) ∧
      (∀ q : aZ, e i (q, 3 * L / 4) ∈ W i))
  obtain ⟨i0, hi0⟩ := C.aBj
  have aqp : 0 < epsilon := C.aaX i0 hi0 ▸ (C.b9 i0).epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have ha : a ∈ Ioo (-L) L := by
    dsimp only [a]
    constructor <;> linarith only [hL]
  have iem : a ∈ Ioo (L / 2) L := by
    dsimp only [a]
    constructor <;> linarith only [hL]
  have hb : b ∈ Ioo (-L) L := by
    dsimp only [b]
    constructor <;> linarith only [hL]
  have hNU (i : ℤ) (hci : i ∈ C.shape.active) : (C.b9 i).carrier ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨i, hci, hx⟩
  obtain ⟨_, _, hnext, ahw, _⟩ :=
    C.i6M hshape H hH
  have oW (i : ℤ) (hci : i ∈ C.shape.active) (t : ℝ)
      (ht : t ∈ Ioo (-L) L) : U ∩ (H i) ⁻¹' {t} = S i t :=
    (ahw i hci t ht).1
  have kxw (i : ℤ) (hci : i ∈ C.shape.active) (t : ℝ)
      (ht : t ∈ Ioo (-L) L) : bkH i t = U ∩ (H i) ⁻¹' Iio t :=
    (ahw i hci t ht).2.1
  have g1j (i : ℤ) (hci : i ∈ C.shape.active) (t : ℝ)
      (ht : t ∈ Ioo (-L) L) : bmJ i t = U ∩ (H i) ⁻¹' Ioi t :=
    (ahw i hci t ht).2.2.1
  have a5D (i : ℤ) (hci : i ∈ C.shape.active) (z : e8)
      (hz : z ∈ (e i).source) :
      ((C.b9 i).dD (e i z)).2 = z.2 :=
    (he i hci).2.2 z ((he i hci).1 ▸ hz)
  have b52 (i : ℤ) (hci : i ∈ C.shape.active) (z : e8)
      (hz : z ∈ (e i).source) : e i z ∈ (C.b9 i).carrier :=
    (he i hci).2.1 ▸ (e i).map_source hz
  have hf (i : ℤ) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f i) :=
    contMDiff_snd.comp ((D (i - 1)).contMDiff.comp
      ((A (i - 1)).symm.contMDiff.prodMk contMDiff_const))
  have fN6 (i : ℤ) (hci : i ∈ C.shape.active)
      (aeH : i - 1 ∈ C.shape.active) (q : aZ) :
      D (i - 1) (q, a) ∈ univ ×ˢ Ioo (-L) (L / 2) ∧
      D (i - 1) (q, a) = (e i).symm (e (i - 1) (q, a)) ∧
      e i (D (i - 1) (q, a)) = e (i - 1) (q, a) := by
    simpa only [sub_add_cancel] using
      j8 (i - 1) aeH (by simpa only [sub_add_cancel] using hci) q
  have sO (i : ℤ) (hci : i ∈ C.shape.active) :
      S i a = range (fun q : aZ => e i (q, a)) := by
    have han : a ∈ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹ := by
      simpa only [C.aaX i hci] using ha
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      let x := (C.b9 i).cO (q, a)
      have hx : x ∈ (C.b9 i).carrier :=
        (C.b9 i).acj ⟨mem_univ _, han⟩
      have hxt : x ∈ (e i).target := (he i hci).2.1.symm ▸ hx
      have hinv : (e i).symm x ∈ (e i).source := (e i).map_target hxt
      have hh := a5D i hci ((e i).symm x) hinv
      rw [(e i).right_inv hxt] at hh
      have hh0 : ((C.b9 i).dD x).2 = a :=
        congrArg Prod.snd ((C.b9 i).aon (q, a) han)
      have hv : ((e i).symm x).2 = a := hh.symm.trans hh0
      refine ⟨((e i).symm x).1, ?_⟩
      change e i (((e i).symm x).1, a) = x
      rw [show (((e i).symm x).1, a) = (e i).symm x from Prod.ext rfl hv.symm]
      exact (e i).right_inv hxt
    · rintro ⟨q, rfl⟩
      have hz : (q, a) ∈ (e i).source :=
        (he i hci).1.symm ▸ ⟨mem_univ _, ha⟩
      have hx := b52 i hci (q, a) hz
      have hh := a5D i hci (q, a) hz
      refine ⟨((C.b9 i).dD (e i (q, a))).1, ?_⟩
      change (C.b9 i).cO
        (((C.b9 i).dD (e i (q, a))).1, a) = e i (q, a)
      rw [show (((C.b9 i).dD (e i (q, a))).1, a) =
        (C.b9 i).dD (e i (q, a)) from Prod.ext rfl hh.symm]
      exact (C.b9 i).an7 hx
  have r7 (i : ℤ) (hci : i ∈ C.shape.active)
      (aeH : i - 1 ∈ C.shape.active) :
      (∀ q : aZ, f i q ∈ Ioo (-L) (L / 2)) ∧
      S (i - 1) a = range (fun q : aZ => e i (q, f i q)) := by
    refine ⟨fun q => (fN6 i hci aeH ((A (i - 1)).symm q)).1.2, ?_⟩
    rw [sO (i - 1) aeH]
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨A (i - 1) q, ?_⟩
      have hp : D (i - 1) (q, a) =
          (A (i - 1) q, f i (A (i - 1) q)) := by
        apply Prod.ext
        · exact fO (i - 1) (q, a)
        · simp only [f, Diffeomorph.symm_apply_apply]
      change e i (A (i - 1) q, f i (A (i - 1) q)) = e (i - 1) (q, a)
      rw [← hp]
      exact (fN6 i hci aeH q).2.2
    · rintro ⟨q, rfl⟩
      refine ⟨(A (i - 1)).symm q, ?_⟩
      have hp : D (i - 1) ((A (i - 1)).symm q, a) = (q, f i q) := by
        apply Prod.ext
        · rw [fO, Diffeomorph.apply_symm_apply]
        · rfl
      have hv := (fN6 i hci aeH ((A (i - 1)).symm q)).2.2
      rw [hp] at hv
      exact hv.symm
  have mo (i : ℤ) (hci : i ∈ C.shape.active)
      (aeH : i - 1 ∈ C.shape.active) (x : M) (hx : x ∈ (C.b9 i).carrier) :
      x ∈ bmJ (i - 1) a ↔ f i ((e i).symm x).1 < ((e i).symm x).2 := by
    have hn : i - 1 + 1 ∈ C.shape.active := by
      simpa only [sub_add_cancel] using hci
    have bu5 (y : M) (hy : y ∈ (C.b9 i).carrier)
        (aZ5 : y ∉ (C.b9 (i - 1)).carrier) : H (i - 1) y = L := by
      exact (hnext (i - 1) aeH hn).2 y
        ⟨by simpa only [sub_add_cancel] using hy, aZ5⟩
    have adq (y : M) (aZ5 : y ∈ (C.b9 (i - 1)).carrier)
        (hy : y ∈ (C.b9 i).carrier) : ((C.b9 i).dD y).2 < L / 2 := by
      have h := (C.aGi (i - 1) aeH hn
        ⟨aZ5, by simpa only [sub_add_cancel] using hy⟩).2.2.2
      simpa only [sub_add_cancel] using h
    have hinv {y : M} (hy : y ∈ (C.b9 i).carrier) : (e i).symm y ∈ (e i).source :=
      (e i).map_target ((he i hci).2.1.symm ▸ hy)
    have rSR {y : M} (hy : y ∈ (C.b9 i).carrier) :
        ((e i).symm y).2 ∈ Ioo (-L) L := ((he i hci).1 ▸ hinv hy).2
    have avs (q : aZ) : f i q ∈ Ioo (-L) L :=
      ⟨((r7 i hci aeH).1 q).1,
        (((r7 i hci aeH).1 q).2).trans (by linarith only [hL])⟩
    have adho (q : aZ) : (q, f i q) ∈ (e i).source :=
      (he i hci).1.symm ▸ ⟨mem_univ _, avs q⟩
    let ctL : Set e8 := {z | -L < z.2 ∧ z.2 < f i z.1}
    let ca1 : Set e8 := {z | f i z.1 < z.2 ∧ z.2 < L}
    let a23 := (e i) '' ctL
    let a5E := (e i) '' ca1
    have nqY : ctL ⊆ (e i).source := by
      intro z hz
      exact (he i hci).1.symm ▸ ⟨mem_univ _, hz.1, hz.2.trans (avs z.1).2⟩
    have nqZ : ca1 ⊆ (e i).source := by
      intro z hz
      exact (he i hci).1.symm ▸ ⟨mem_univ _, (avs z.1).1.trans hz.1, hz.2⟩
    have aec : IsConnected a23 :=
      (bW2 continuous_const (hf i).continuous
        (fun q => (avs q).1)).image (e i) ((e i).continuousOn.mono nqY)
    have aeB : IsConnected a5E :=
      (bW2 (hf i).continuous continuous_const
        (fun q => (avs q).2)).image (e i) ((e i).continuousOn.mono nqZ)
    have nq0 : a23 ⊆ (C.b9 i).carrier := by
      rintro y ⟨z, hz, rfl⟩
      exact b52 i hci z (nqY hz)
    have nq1 : a5E ⊆ (C.b9 i).carrier := by
      rintro y ⟨z, hz, rfl⟩
      exact b52 i hci z (nqZ hz)
    have ePn : a23 ⊆ U := nq0.trans (hNU i hci)
    have d75 : a5E ⊆ U := nq1.trans (hNU i hci)
    have bL3 {y : M} (hy : y ∈ (C.b9 i).carrier) :
        y ∈ a23 ↔ ((e i).symm y).2 < f i ((e i).symm y).1 := by
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa only [(e i).left_inv (nqY hz)] using hz.2
      · intro hs
        exact ⟨(e i).symm y, ⟨(rSR hy).1, hs⟩,
          (e i).right_inv ((he i hci).2.1.symm ▸ hy)⟩
    have bL4 {y : M} (hy : y ∈ (C.b9 i).carrier) :
        y ∈ a5E ↔ f i ((e i).symm y).1 < ((e i).symm y).2 := by
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa only [(e i).left_inv (nqZ hz)] using hz.1
      · intro hs
        exact ⟨(e i).symm y, ⟨hs, (rSR hy).2⟩,
          (e i).right_inv ((he i hci).2.1.symm ▸ hy)⟩
    have cyg {y : M} (hy : y ∈ (C.b9 i).carrier) :
        H (i - 1) y = a ↔ y ∈ S (i - 1) a := by
      constructor
      · intro hs
        exact oW (i - 1) aeH a ha ▸ ⟨hNU i hci hy, hs⟩
      · intro hs
        have geD : y ∈ U ∩ (H (i - 1)) ⁻¹' {a} :=
          (oW (i - 1) aeH a ha).symm ▸ hs
        exact geD.2
    have ayt {y : M} (hy : y ∈ (C.b9 i).carrier) :
        H (i - 1) y = a ↔ ((e i).symm y).2 = f i ((e i).symm y).1 := by
      rw [cyg hy, (r7 i hci aeH).2]
      constructor
      · rintro ⟨q, rfl⟩
        rw [(e i).left_inv (adho q)]
      · intro hs
        refine ⟨((e i).symm y).1, ?_⟩
        change e i (((e i).symm y).1, f i ((e i).symm y).1) = y
        rw [← hs]
        exact (e i).right_inv ((he i hci).2.1.symm ▸ hy)
    have iex : ∀ y ∈ a23, H (i - 1) y ≠ a := by
      intro y hy heq
      exact (ne_of_lt ((bL3 (nq0 hy)).mp hy))
        ((ayt (nq0 hy)).mp heq)
    have iey : ∀ y ∈ a5E, H (i - 1) y ≠ a := by
      intro y hy heq
      exact (ne_of_gt ((bL4 (nq1 hy)).mp hy))
        ((ayt (nq1 hy)).mp heq)
    let dRr := e i (q0 i, 3 * L / 4)
    have rSS : (q0 i, 3 * L / 4) ∈ (e i).source := by
      exact (he i hci).1.symm ▸ ⟨mem_univ _,
        (show -L < 3 * L / 4 by linarith only [hL]),
        (show 3 * L / 4 < L by linarith only [hL])⟩
    have rST : dRr ∈ (C.b9 i).carrier := b52 i hci _ rSS
    have adhp : dRr ∉ (C.b9 (i - 1)).carrier := by
      intro hy
      have h := adq dRr hy rST
      rw [a5D i hci _ rSS] at h
      change 3 * L / 4 < L / 2 at h
      linarith only [hL, h]
    have adhq : dRr ∈ a5E := by
      refine ⟨(q0 i, 3 * L / 4), ?_, rfl⟩
      change f i (q0 i) < 3 * L / 4 ∧ 3 * L / 4 < L
      have hq := ((r7 i hci aeH).1 (q0 i)).2
      constructor <;> linarith only [hL, hq]
    have fgN : ∀ y ∈ a5E, a < H (i - 1) y := by
      intro y hy
      apply aeB.isPreconnected.lt_of_ne ((hH (i - 1) aeH).1.mono d75)
        iey ?_ hy
      refine ⟨dRr, adhq, ?_⟩
      rw [bu5 dRr rST adhp]
      exact ha.2
    let r := (L / 2 + a) / 2
    have hr : r ∈ Ioo (L / 2) a := by
      dsimp only [r]
      constructor <;> linarith only [iem.1]
    have ck8 : r ∈ Ioo (-L) L :=
      ⟨by linarith only [hL, hr.1], hr.2.trans ha.2⟩
    have nq2 : r ∈ Ioo (-(C.b9 (i - 1)).epsilon⁻¹)
        (C.b9 (i - 1)).epsilon⁻¹ := by
      simpa only [C.aaX (i - 1) aeH] using ck8
    let fzN := (C.b9 (i - 1)).cO (q0 (i - 1), r)
    have rSU : fzN ∈ (C.b9 (i - 1)).carrier :=
      (C.b9 (i - 1)).acj ⟨mem_univ _, nq2⟩
    have adhr : fzN ∈ (C.b9 (i - 1)).region (L / 2) L := by
      refine ⟨rSU, ?_⟩
      rw [(C.b9 (i - 1)).aon _ nq2]
      exact ⟨hr.1, hr.2.trans ha.2⟩
    have nq3 : fzN ∈ (C.b9 i).carrier := by
      simpa only [sub_add_cancel] using
        (C.aBY (i - 1) aeH hn).1 adhr
    have nq4 : H (i - 1) fzN < a := by
      rw [(hH (i - 1) aeH).2.1 _ rSU,
        (C.b9 (i - 1)).aon _ nq2]
      exact hr.2
    have adht : fzN ∈ a23 := by
      apply (bL3 nq3).mpr
      rcases lt_trichotomy ((e i).symm fzN).2
          (f i ((e i).symm fzN).1) with hlo | heq | hhi
      · exact hlo
      · exact False.elim (nq4.ne ((ayt nq3).mpr heq))
      · exact False.elim (lt_asymm nq4 (fgN _ ((bL4 nq3).mpr hhi)))
    have iez : ∀ y ∈ a23, H (i - 1) y < a := by
      intro y hy
      exact aec.isPreconnected.gt_of_ne ((hH (i - 1) aeH).1.mono ePn)
        iex ⟨fzN, adht, nq4⟩ hy
    rw [g1j (i - 1) aeH a ha]
    change (x ∈ U ∧ a < H (i - 1) x) ↔ _
    rw [and_iff_right (hNU i hci hx)]
    constructor
    · intro hs
      rcases lt_trichotomy ((e i).symm x).2 (f i ((e i).symm x).1) with hlo | heq | hhi
      · exact False.elim (lt_asymm hs (iez x ((bL3 hx).mpr hlo)))
      · exact False.elim (hs.ne ((ayt hx).mpr heq).symm)
      · exact hhi
    · intro hs
      exact fgN x ((bL4 hx).mpr hs)
  have abH (i : ℤ) (hci : i ∈ C.shape.active)
      (x : M) (hx : x ∈ (C.b9 i).carrier) :
      x ∈ bkH i b ↔ ((C.b9 i).dD x).2 < b := by
    rw [kxw i hci b hb]
    change (x ∈ U ∧ H i x < b) ↔ ((C.b9 i).dD x).2 < b
    rw [(hH i hci).2.1 x hx]
    exact and_iff_right (hNU i hci hx)
  have b1h (i : ℤ) (hci : i ∈ C.shape.active) : Q i ⊆ (e i).source := by
    intro z hz
    change lo i z.1 < z.2 ∧ z.2 < hi i at hz
    have nW : -L < z.2 := by
      by_cases aeH : i - 1 ∈ C.shape.active
      · have hfz := (r7 i hci aeH).1 z.1
        have hlt : f i z.1 < z.2 := by simpa only [lo, if_pos aeH] using hz.1
        exact hfz.1.trans hlt
      · simpa only [lo, if_neg aeH] using hz.1
    have apz : z.2 < L := by
      by_cases hnext : i + 1 ∈ C.shape.active
      · have hlt : z.2 < b := by simpa only [hi, if_pos hnext] using hz.2
        exact hlt.trans hb.2
      · simpa only [hi, if_neg hnext] using hz.2
    exact (he i hci).1.symm ▸ ⟨mem_univ _, nW, apz⟩
  have hmem (i : ℤ) (hci : i ∈ C.shape.active)
      (z : e8) (hz : z ∈ (e i).source) :
      e i z ∈ W i ↔ z ∈ Q i := by
    have hx := b52 i hci z hz
    have aa9 : z.2 ∈ Ioo (-L) L := ((he i hci).1 ▸ hz).2
    have fgJ :
        e i z ∈ (if i - 1 ∈ C.shape.active then bmJ (i - 1) a else univ) ↔
          lo i z.1 < z.2 := by
      by_cases aeH : i - 1 ∈ C.shape.active
      · have hs := mo i hci aeH (e i z) hx
        simpa only [if_pos aeH, lo, (e i).left_inv hz] using hs
      · simpa only [if_neg aeH, lo, mem_univ, true_iff] using aa9.1
    have dRl :
        e i z ∈ (if i + 1 ∈ C.shape.active then bkH i b else univ) ↔
          z.2 < hi i := by
      by_cases hnext : i + 1 ∈ C.shape.active
      · have hs := abH i hci (e i z) hx
        simpa only [if_pos hnext, hi, a5D i hci z hz] using hs
      · simpa only [if_neg hnext, hi, mem_univ, true_iff] using aa9.2
    simpa only [W, if_pos hci, mem_inter_iff, hx, true_and, Q, mem_ofPred_eq] using
      and_congr fgJ dRl
  have fgK (i : ℤ) (hci : i ∈ C.shape.active) : W i ⊆ (C.b9 i).carrier := by
    intro x hx
    have hx' :
        (x ∈ (C.b9 i).carrier ∧
          x ∈ (if i - 1 ∈ C.shape.active then bmJ (i - 1) a else univ)) ∧
          x ∈ (if i + 1 ∈ C.shape.active then bkH i b else univ) := by
      simpa only [W, if_pos hci, mem_inter_iff] using hx
    exact hx'.1.1
  have hmid (i : ℤ) (hci : i ∈ C.shape.active) (q : aZ) :
      lo i q < 3 * L / 4 ∧ 3 * L / 4 < hi i := by
    constructor
    · by_cases aeH : i - 1 ∈ C.shape.active
      · have hq := ((r7 i hci aeH).1 q).2
        simp only [lo, if_pos aeH]
        linarith only [hL, hq]
      · simp only [lo, if_neg aeH]
        linarith only [hL]
    · by_cases hnext : i + 1 ∈ C.shape.active
      · simp only [hi, if_pos hnext, b]
        linarith only [hL]
      · simp only [hi, if_neg hnext]
        linarith only [hL]
  refine ⟨hf, r7, ?_⟩
  intro i hci
  refine ⟨?_, ?_, b1h i hci, hmid i hci, ?_⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxt : x ∈ (e i).target := (he i hci).2.1.symm ▸ fgK i hci hx
      have hz := (e i).map_target hxt
      apply (hmem i hci ((e i).symm x) hz).mp
      simpa only [(e i).right_inv hxt] using hx
    · intro hz
      have hs := b1h i hci hz
      exact ⟨e i z, (hmem i hci z hs).mpr hz, (e i).left_inv hs⟩
  · ext z
    constructor
    · rintro ⟨hz, hw⟩
      exact (hmem i hci z hz).mp hw
    · intro hz
      have hs := b1h i hci hz
      exact ⟨hs, (hmem i hci z hs).mpr hz⟩
  · intro q
    have hq : (q, 3 * L / 4) ∈ Q i := hmid i hci q
    exact (hmem i hci (q, 3 * L / 4) (b1h i hci hq)).mpr hq
end PoincareMT.aaz
end
