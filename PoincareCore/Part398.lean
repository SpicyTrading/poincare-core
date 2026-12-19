/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Max
import PoincareCore.Part394
import PoincareCore.Part395
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => Continuous
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => ContDiff
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => NormedAddCommGroup
local notation:max "Qi" => IsManifold
local notation:max "Qj" => ContDiffOn
local notation:max "Qk" => TangentSpace
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => TendstoUniformlyOn
local notation:max "Qn" => ContMDiff
local notation:max "Qo" => MeasurableSet
local notation:max "Qp" => OpenPartialHomeomorph
local notation:max "Qq" => ConnectedSpace
local notation:max "Qr" => MeasurableSpace
local notation:max "Qs" => ContMDiffAt
local notation:max "Qt" => IsLocalDiffeomorph
local notation:max "Qu" => HasDerivAt
local notation:max "Qv" => DifferentiableAt
local notation:max "Qw" => BorelSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
theorem oAY {phi : ℝ → ℝ} (jw : Qf ℝ 1 phi)
    (hm : Monotone phi)
    (hshift : ∀ x, phi (x + c9) = phi x + c9) :
    ∃ L : aZI, L.map = phi := by
  obtain ⟨K, hK⟩ := jw.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (0 : ℝ) c9) isCompact_Icc
  have hP : 0 < c9 := by unfold c9; positivity
  have ahv := ouA hP hm hshift hK
  refine ⟨⟨phi, hm, hshift, K, K.coe_nonneg, ?_⟩, rfl⟩
  intro x y
  simpa only [Real.dist_eq] using ahv.dist_le_mul x y
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ}
theorem oAT
    (F : bY n M (Icc a b)) {c : ℝ → ℝ → M}
    (hc : akG F c (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b)
    (sigma : aZI) (oO : Qf ℝ 1 sigma.map) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      (∀ z ∈ Ioo (-epsilon) epsilon, t + z ∈ Ioo a b) ∧
      ∃ L : aZI, Qf ℝ 1 L.map ∧
        ∃ f : ℝ → ℝ → M,
          Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (Function.uncurry f)
            (Ioo (-epsilon) epsilon ×ˢ univ) ∧
          (∀ z, Function.Periodic (f z) c9) ∧
          (∀ z ∈ Ioo (-epsilon) epsilon, ∀ x, f z (L.map x) = c (sigma.map x) (t + z)) ∧
          ∀ x, jV (n := n) (fun z => f z (L.map x)) 0 =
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
  obtain ⟨phi, d, jw, -, hpos, hshift, hd, -, hrel⟩ :=
    u9.jpR F isCompact_univ hc hi hat (htt.trans hts) abC
  have b9Y : ContDiff ℝ 1 phi := jw.of_le (by norm_num)
  obtain ⟨H, hH⟩ := oAY b9Y
    (strictMono_of_deriv_pos hpos).monotone hshift
  let L := H.comp sigma
  have hL (x : ℝ) : L.map x = phi (sigma.map x) := by
    change H.map (sigma.map x) = _
    rw [hH]
  have laA : Qf ℝ 1 L.map := by
    change ContDiff ℝ 1 (H.map ∘ sigma.map)
    rw [hH]
    exact b9Y.comp oO
  let epsilon := min (t - tau) (s - t) / 2
  have hepsilon : 0 < epsilon := half_pos (lt_min (sub_pos.mpr htt) (sub_pos.mpr hts))
  have htime (z : ℝ) (hz : z ∈ Ioo (-epsilon) epsilon) : t + z ∈ Ioo tau s := by
    dsimp only [epsilon] at hz
    constructor <;> linarith [min_le_left (t - tau) (s - t),
      min_le_right (t - tau) (s - t), hz.1, hz.2]
  have kL (z : ℝ) (hz : z ∈ Ioo (-epsilon) epsilon) : t + z ∈ Ioo a b :=
    ⟨hat.trans (htime z hz).1, (htime z hz).2.trans hsb⟩
  let f : ℝ → ℝ → M := fun z x => d x (if t + z ∈ Icc tau s then t + z else t)
  have enh (z : ℝ) (hz : z ∈ Ioo (-epsilon) epsilon) (x : ℝ) : f z x = d x (t + z) := by
    simp only [f, if_pos (Ioo_subset_Icc_self (htime z hz))]
  have czL : Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun q : ℝ × ℝ => d q.1 q.2) (univ ×ˢ Ioo tau s) := by
    simpa only [interior_Icc] using hd.2
  have hf : Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (Function.uncurry f)
      (Ioo (-epsilon) epsilon ×ˢ univ) :=
    (czL.comp (contDiff_snd.prodMk (contDiff_const.add contDiff_fst)).contMDiff.contMDiffOn
      (fun q hq => ⟨mem_univ _, htime q.1 hq.1⟩)).congr
        (fun q hq => enh q.1 hq.1 q.2)
  have p8 (z : ℝ) : Function.Periodic (f z) c9 := by
    intro x
    unfold f
    split_ifs with hz
    · exact hd.1.periodic _ hz x
    · exact hd.1.periodic t ⟨htt.le, hts.le⟩ x
  have hagree (z : ℝ) (hz : z ∈ Ioo (-epsilon) epsilon) (x : ℝ) :
      f z (L.map x) = c (sigma.map x) (t + z) := by
    rw [enh z hz, hL]
    exact (hrel (t + z) (Ioo_subset_Icc_self (htime z hz)) (sigma.map x)).symm
  refine ⟨epsilon, hepsilon, kL, L, laA, f, hf, p8, hagree, ?_⟩
  intro x
  have hzero : (0 : ℝ) ∈ Ioo (-epsilon) epsilon := ⟨by linarith, hepsilon⟩
  have heq : (fun z => f z (L.map x)) =ᶠ[𝓝 (0 : ℝ)]
      fun z => c (sigma.map x) (t + z) := by
    filter_upwards [isOpen_Ioo.mem_nhds hzero] with z hz
    exact hagree z hz x
  have aev : jV (n := n) (fun z => f z (L.map x)) 0 =
      jV (n := n) (fun z => c (sigma.map x) (t + z)) 0 :=
    congrArg (fun D : ℝ →L[ℝ] Qa ℝ (Fin n) => D 1)
      (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n))
  have cPV : Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 n) 1
      (fun q : ℝ × ℝ => c q.1 q.2) (univ ×ˢ Ioo a b) := by
    simpa only [interior_Icc] using hc.bE3
  have hct : Qs 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun z => c (sigma.map x) z) t :=
    (cPV.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, ht⟩)).comp t
        ((contDiffAt_const (c := sigma.map x)).prodMk contDiffAt_id).contMDiffAt
  have hchain := u9.b47 (gamma := fun z => c (sigma.map x) z)
    (phi := fun z => t + z)
    (by simpa only [add_zero] using hct.mdifferentiableAt one_ne_zero)
    ((hasDerivAt_id (0 : ℝ)).const_add t)
  have dw3 : jV (n := n) (fun z => c (sigma.map x) (t + z)) 0 =
      jV (n := n) (fun z => c (sigma.map x) z) (t + 0) := by
    simpa only [one_smul] using hchain
  have ht0 := congrArg (fun z : ℝ =>
    (jV (n := n) (fun z => c (sigma.map x) z) z : Qa ℝ (Fin n)))
      (add_zero t)
  exact aev.trans (dw3.trans
    (ht0.trans (hc.equation t (by simpa only [interior_Icc] using ht) (sigma.map x))))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem uuQ
    (D : aO g) (A : agw g c0 c1) {r : ℝ} (hr : 0 < r)
    (hA : Qg (𝓡 2) (𝓡 n) 1 A.map pJ)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    {R : ℝ} (m5 : ∀ (q : M) (v : Qk (𝓡 n) q),
      -D.e4 q v v ≤ R * g.inner q v v) :
    -(∫ p in pJ,
      r * D.e4 (A.map p)
        (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) +
      r⁻¹ * D.e4 (A.map p)
        (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
        (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ 1))) ≤
      2 * R * A.area := by
  let E := aE9 g r A.map
  let T := fun p =>
    r * D.e4 (A.map p)
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) +
    r⁻¹ * D.e4 (A.map p)
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  have hEI : IntegrableOn E pJ volume :=
    oy1 A hr aD2
  have hTI : IntegrableOn T pJ volume :=
    oAN D r hA
  have hpoint (p : aW) : -T p ≤ 2 * R * E p := by
    have h0 := mul_le_mul_of_nonneg_left
      (m5 (A.map p) (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ 0)))
      hr.le
    have h1 := mul_le_mul_of_nonneg_left
      (m5 (A.map p) (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ 1)))
      (inv_nonneg.mpr hr.le)
    dsimp only [T, E, aE9, xZ]
    nlinarith only [h0, h1]
  have hbound := integral_mono hTI.neg (hEI.const_mul (2 * R)) hpoint
  change (∫ p in pJ, -T p) ≤
    ∫ p in pJ, 2 * R * E p at hbound
  have aeW : (∫ p in pJ, E p) = A.area :=
    h6K A hr aD2
  rw [integral_neg, integral_const_mul, aeW] at hbound
  exact hbound
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem ot9
    (sigma : aZI) : Qc sigma.map := by
  have zO : LipschitzWith
      (NNReal.mk sigma.axD sigma.aLK) sigma.map := by
    intro x y
    have hE := ENNReal.ofReal_le_ofReal (sigma.dmq x y)
    rw [ENNReal.ofReal_mul sigma.aLK] at hE
    simpa only [edist_dist, Real.dist_eq, ENNReal.coe_nnreal_eq, NNReal.coe_mk] using hE
  exact zO.continuous
omit [T2Space M] in
theorem fJ5 (g : RiemannianMetric n M)
    {c : ℝ → M} (hc : Qn 𝓘(ℝ, ℝ) (𝓡 n) 1 c)
    (p8 : Function.Periodic c c9) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ,
      g.edist (c x) (c y) ≤ ENNReal.ofReal L * ENNReal.ofReal |x - y| := by
  have abx := grO (hc.mdifferentiable one_ne_zero) p8
  have oM : Function.Periodic
      (fun x => g.cV (c x) (jV c x)) c9 := by
    intro x
    change g.cV (c (x + c9)) (jV c (x + c9)) =
      g.cV (c x) (jV c x)
    have hv : jV c (x + c9) = jV c x := abx x
    erw [hv, p8 x]
  have hcont : Qc (fun x => g.cV (c x) (jV c x)) :=
    M04.bR2 g hc
  have hP : c9 ≠ 0 := by unfold c9; positivity
  obtain ⟨B, hB⟩ := (oM.compact_of_continuous hP hcont).bddAbove
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  apply kKh g hc (le_max_right _ _)
  intro x
  exact (hB (mem_range_self x)).trans (le_max_left _ _)
theorem oua
    {a b : ℝ} (F : bY n M (Icc a b)) {c0 c1 : ℝ → ℝ → M}
    (hc0 : akG F c0 (Icc a b))
    (hc1 : akG F c1 (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    oub (F.metric t) (fun x => c0 x t) (fun x => c1 x t) := by
  have h0 : Qn 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun x => c0 x t) :=
    (hc0.wA_regular t ht).of_le (by norm_num)
  have h1 : Qn 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun x => c1 x t) :=
    (hc1.wA_regular t ht).of_le (by norm_num)
  exact k62 h0.continuous (hc0.periodic t ht)
    (fJ5 (F.metric t) h0 (hc0.periodic t ht))
    h1.continuous (hc1.periodic t ht)
    (fJ5 (F.metric t) h1 (hc1.periodic t ht))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M] [CompactSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem udM
    (A : agw g c0 c1) {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt g c0 c1)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    {v : ℝ × aW → M} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {O K : Set aW} (hO : IsOpen O) (hK : Qe K)
    (hKO : K ⊆ O) (cZN : K ⊆ pJ)
    (hv : Qg 𝓘(ℝ, ℝ × aW) (𝓡 n) ∞ v
      (Ioo (-epsilon) epsilon ×ˢ O))
    (aGd : ∀ s ∈ Ioo (-epsilon) epsilon,
      ∃ B : agw g c0 c1, EqOn B.map (fun p => v (s, p)) pJ)
    (hcenter : ∀ p, v (0, p) = A.map p)
    (hfix : ∀ s ∈ Ioo (-epsilon) epsilon, ∀ z ∉ K,
      v (s, z) = v (0, z)) :
    Qu
      (fun s => ∫ p in pJ,
        aE9 g r (fun z => v (s, z)) p) 0 0 := by
  let E := fun s => ∫ p in pJ,
    aE9 g r (fun z => v (s, z)) p
  have hzero : (0 : ℝ) ∈ Ioo (-epsilon) epsilon := ⟨by linarith, hepsilon⟩
  have hmapzero : (fun z => v (0, z)) = A.map := funext hcenter
  have cOU : E 0 = A.area := by
    simp only [E, hmapzero]
    exact h6K A hr aD2
  have hint (s : ℝ) (hs : s ∈ Ioo (-epsilon) epsilon) :
      IntegrableOn (aE9 g r (fun z => v (s, z)))
        pJ volume := by
    obtain ⟨B, hB⟩ := aGd s hs
    exact (B.fJ6 r).congr
      (h6L g r hB)
  have mK (s : ℝ) (hs : s ∈ Ioo (-epsilon) epsilon) : A.area ≤ E s := by
    obtain ⟨B, hB⟩ := aGd s hs
    have zQ : cav g B r = E s :=
      integral_congr_ae (h6L g r hB)
    calc
      A.area = aMt g c0 c1 := ai4
      _ ≤ B.area := fJ2 B
      _ ≤ cav g B r :=
        B.oug hr (B.fJ6 r)
      _ = E s := zQ
  have hlocal : IsLocalMin E 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hzero] with s hs
    rw [cOU]
    exact mK s hs
  have hd := (ot8 g r hepsilon
    hO hK hKO cZN hv hfix hint).2
  have hdE : Qv ℝ E 0 := hd.differentiableAt
  simpa only [hlocal.deriv_eq_zero] using hdE.hasDerivAt
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT
open Proofs.lT
theorem h7K {k D : ℝ}
    (p8 : lO (k * D) = lO 0) (u : ℝ) :
    lO (k * (u - D)) = lO (k * u) := by
  have hc : Real.cos (k * D) = 1 := by
    simpa only [lO, Matrix.cons_val_zero, Real.cos_zero] using
      congrArg (fun p : aW => p 0) p8
  have hs : Real.sin (k * D) = 0 := by
    simpa only [lO, Matrix.cons_val_one, Matrix.cons_val_zero, Real.sin_zero] using
      congrArg (fun p : aW => p 1) p8
  ext i
  fin_cases i <;> simp [lO, mul_sub, Real.cos_sub, Real.sin_sub, hc, hs]
namespace M64
theorem k7M {circumference : ℝ}
    (C : oY.a37 circumference) (gamma : ℝ → C.Point)
    (kN : Function.Periodic gamma c9) (H : ℝ → ℝ) {D : ℝ}
    (hH : ∀ x, H (x + c9) = H x + D)
    (hquot : ∀ x, C.quotient (H x) = gamma x) :
    lO ((c9 / circumference) * D) = lO 0 := by
  have hq : C.quotient (H 0 + D) = C.quotient (H 0) := by
    rw [← hH 0, hquot, kN 0, hquot]
  have hD : C.quotient D = C.quotient 0 := by
    change ((H 0 + D : ℝ) : AddCircle circumference) = (H 0 : AddCircle circumference) at hq
    rw [AddCircle.coe_add] at hq
    have hz : (D : AddCircle circumference) = 0 := add_left_cancel
      (hq.trans (add_zero (H 0 : AddCircle circumference)).symm)
    exact hz
  rw [← dmt C D, hD, dmt C 0,
    mul_zero]
end M64
namespace ah9
end ah9
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric Topology
open scoped Topology Manifold
namespace PoincareMT.amP
open M64
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem ur9
    (A : amP (n := n) e c0 c1)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B) (hei : IsEmbedding e)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound) (hpos : ∀ q v, 0 ≤ B q v v)
    {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * B q v v)
    {x rho : ℝ} (jD : 0 < rho) (hx : rho < x)
    (hP : x + rho < c9) (hr : rho < 1) :
    IntegrableOn (fun s => A.eMQ x (rho * Real.exp (-s))) (Icc (0 : ℝ) 1) ∧
      (∫ s in Icc (0 : ℝ) 1, A.eMQ x (rho * Real.exp (-s))) ≤
        4 * C * (A.cHE B x rho -
          A.cHE B x (rho * Real.exp (-1))) := by
  let F := fun p => (B (A.map p) (A.column 0 p) (A.column 0 p) +
    B (A.map p) (A.column 1 p) (A.column 1 p)) / 2
  let P := bLK x rho
  let J := fun p : aW => (rho * Real.exp (-p 1)) ^ 2 / 2
  let Z := fKB x rho (fun i p => A.column i p)
  have hsub := urS hx hP hr
  have hF := (A.boa B hB hei hb).mono_set hsub
  have bxp (p : aW) : 0 ≤ F p :=
    div_nonneg (add_nonneg (hpos _ _) (hpos _ _)) (by norm_num)
  obtain ⟨aqO, cax⟩ := ozB x jD hF bxp
  have hZ := usK x jD (fun i p => A.column i p)
    (fun i => (Lp.memLp (A.column i)).mono_measure (Measure.restrict_mono hsub le_rfl))
  have hZi : IntegrableOn (fun p => ‖Z p‖ ^ 2) S := hZ.norm.integrable_sq
  have aks (i : Fin 2) := usX x jD
    (ae_restrict_of_ae_restrict_of_subset hsub (A.tangent i))
  have hpoint : ∀ᵐ p ∂volume.restrict S, ‖Z p‖ ^ 2 ≤ 8 * C * (J p * F (P p)) := by
    filter_upwards [aks 0, aks 1] with p h0 h1
    have hsum := add_le_add
      (atg (A.map (P p)) (A.column 0 (P p)) h0)
      (atg (A.map (P p)) (A.column 1 (P p)) h1)
    calc
      _ ≤ 2 * (rho * Real.exp (-p 1)) ^ 2 *
          (‖A.column 0 (P p)‖ ^ 2 + ‖A.column 1 (P p)‖ ^ 2) :=
        usL x rho (fun i p => A.column i p) p
      _ ≤ 2 * (rho * Real.exp (-p 1)) ^ 2 *
          (C * B (A.map (P p)) (A.column 0 (P p)) (A.column 0 (P p)) +
            C * B (A.map (P p)) (A.column 1 (P p)) (A.column 1 (P p))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by dsimp only [F, J]; ring
  have zQ : (∫ p in S, ‖Z p‖ ^ 2) ≤
      8 * C * ∫ p in cQC x rho, F p := by
    calc
      _ ≤ ∫ p in S, 8 * C * (J p * F (P p)) :=
        integral_mono_ae hZi (aqO.const_mul _) hpoint
      _ = 8 * C * ∫ p in S, J p * F (P p) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left cax (by positivity)
  have hprod := bO0.integrable_comp_of_integrable hZi
  have aTm (s : ℝ) : (∫ t in Icc (0 : ℝ) c9, ‖Z (g8 t s)‖ ^ 2) =
      2 * A.eMQ x (rho * Real.exp (-s)) :=
    usM x rho s (fun i p => A.column i p)
  have hi : IntegrableOn (fun s => A.eMQ x (rho * Real.exp (-s)))
      (Icc (0 : ℝ) 1) := by
    apply (hprod.integral_prod_right.const_mul (1 / 2 : ℝ)).congr
    filter_upwards with s
    change (1 / 2 : ℝ) * (∫ t in Icc (0 : ℝ) c9, ‖Z (g8 t s)‖ ^ 2) = _
    rw [aTm]
    ring
  have hid : (∫ p in S, ‖Z p‖ ^ 2) =
      2 * ∫ s in Icc (0 : ℝ) 1, A.eMQ x (rho * Real.exp (-s)) := by
    rw [fKa _ hZi]
    simp_rw [aTm]
    exact integral_const_mul _ _
  have hinner : rho * Real.exp (-1) ≤ rho :=
    mul_le_of_le_one_right jD.le (Real.exp_le_one_iff.mpr (by norm_num))
  have k93 := urW x jD.le
    ((A.boa B hB hei hb).mono_set (ozx hx hP hr))
  rw [oAe hx hP hr,
    oAe (hinner.trans_lt hx) (by linarith) (hinner.trans_lt hr)]
    at k93
  change (∫ p in cQC x rho, F p) = A.cHE B x rho -
    A.cHE B x (rho * Real.exp (-1)) at k93
  rw [hid, k93] at zQ
  exact ⟨hi, by linarith⟩
end PoincareMT.amP
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
set_option warningAsError true
open Set MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.bs8
open aqW
theorem utZ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (H : E → EuclideanSpace ℝ (Fin N))
    {L : NNReal} {K : ℝ} (hH : ContDiff ℝ 1 H) (zO : LipschitzWith L H)
    (hHD : ∀ y, ‖fderiv ℝ H y‖ ≤ K) {V W : ℝ → E}
    (hV : AbsolutelyContinuousOnInterval V 0 Real.pi)
    (hW : MemLp W 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
      V t - V s = ∫ theta in s..t, W theta) :
    let v := H ∘ V
    let d := fun theta => fderiv ℝ H (V theta) (W theta)
    AbsolutelyContinuousOnInterval v 0 Real.pi ∧
      MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)) ∧
      (∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
        v t - v s = ∫ theta in s..t, d theta) ∧
      (∫ theta in Icc (0 : ℝ) Real.pi, ‖d theta‖ ^ 2) ≤
        K ^ 2 * ∫ theta in Icc (0 : ℝ) Real.pi, ‖W theta‖ ^ 2 := by
  let d := fun theta => fderiv ℝ H (V theta) (W theta)
  have hVC : ContinuousOn V (Icc (0 : ℝ) Real.pi) := by
    simpa only [uIcc_of_le Real.pi_pos.le] using hV.continuousOn
  have hDb (theta : ℝ) : ‖d theta‖ ≤ K * ‖W theta‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hHD _) (norm_nonneg _))
  have hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)) := by
    apply hW.of_le_mul _ (ae_of_all _ hDb)
    have hcoeff : AEStronglyMeasurable (fun theta => fderiv ℝ H (V theta))
        (volume.restrict (Icc (0 : ℝ) Real.pi)) :=
      ((hH.continuous_fderiv one_ne_zero).comp_continuousOn hVC).aestronglyMeasurable
        measurableSet_Icc
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hcoeff.prodMk hW.1)
  have hWI : IntervalIntegrable W volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mpr
      (hW.integrable (by norm_num : (1 : ENNReal) ≤ 2))
  refine ⟨jsL hV zO.lipschitzOnWith (mapsTo_univ _ _), hd, ?_, ?_⟩
  · intro s hs t ht
    have k4N : IntegrableOn d (Icc (0 : ℝ) Real.pi) :=
      hd.integrable (by norm_num : (1 : ENNReal) ≤ 2)
    have hdi : IntervalIntegrable d volume s t :=
      (k4N.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable
    ext j
    let pr : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hj (theta : ℝ) : fderiv ℝ (pr ∘ H) (V theta) (W theta) = pr (d theta) := by
      rw [(pr.hasFDerivAt.comp (V theta)
        ((hH.differentiable one_ne_zero _).hasFDerivAt)).fderiv]
      rfl
    have hi := (jsM Real.pi_pos hV
      (pr.lipschitz.comp zO).lipschitzOnWith (mapsTo_univ _ _)
      (fun theta _ => pr.differentiableAt.comp _ (hH.differentiable one_ne_zero _))
      hWI hinc).2.2.2 s hs t ht
    change pr (H (V t)) - pr (H (V s)) = pr (∫ theta in s..t, d theta)
    rw [← pr.intervalIntegral_comp_comm hdi]
    simpa only [Function.comp_apply, hj] using hi
  · rw [← integral_const_mul]
    apply integral_mono_ae hd.norm.integrable_sq (hW.norm.integrable_sq.const_mul _)
    exact ae_of_all _ fun theta => by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hDb theta) 2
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
variable {C : Type*} [Qh C] [NormedSpace ℝ C]
section Normed
variable {E : Type*} [Qh E] [NormedSpace ℝ E]
noncomputable def aW4 (g : C → E)
    (r : ℝ) (v0 : C)
    (v d : ℝ → C) (s θ : ℝ) (i : Fin 2) : E :=
  r⁻¹ • (Proofs.lT.lO θ i •
      fderiv ℝ g (asZ r v0 v s θ) (v θ - v0) +
    Proofs.lT.aoc θ i •
      fderiv ℝ g (asZ r v0 v s θ) (d θ))
theorem k3q {g : C → E}
    (r : ℝ) (v0 : C) (v : ℝ → C)
    (s θ : ℝ) (hg : Qv ℝ g (asZ r v0 v s θ)) :
    Qu (fun q => g (asZ r v0 v q θ))
      (r⁻¹ • fderiv ℝ g (asZ r v0 v s θ) (v θ - v0)) s := by
  simpa only [Function.comp_def, map_smul] using
    hg.hasFDerivAt.comp_hasDerivAt s (onL r v0 v s θ)
end Normed
variable {E : Type*} [Qh E] [InnerProductSpace ℝ E]
theorem k3r (g : C → E)
    (r : ℝ) (v0 : C)
    (v d : ℝ → C) (s θ : ℝ) :
    (∑ i : Fin 2, ‖aW4 g r v0 v d s θ i‖ ^ 2) =
      (r⁻¹) ^ 2 *
        (‖fderiv ℝ g (asZ r v0 v s θ) (v θ - v0)‖ ^ 2 +
          ‖fderiv ℝ g (asZ r v0 v s θ) (d θ)‖ ^ 2) := by
  simp only [Fin.sum_univ_two, aW4, Proofs.lT.lO,
    Proofs.lT.aoc, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real,
    real_inner_smul_left, real_inner_smul_right]
  calc
    _ = (r⁻¹) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
        (‖fderiv ℝ g (asZ r v0 v s θ) (v θ - v0)‖ ^ 2 +
          ‖fderiv ℝ g (asZ r v0 v s θ) (d θ)‖ ^ 2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]
theorem jsB (g : C → E)
    (r : ℝ) (v0 : C)
    (v d : ℝ → C) (s θ : ℝ) {K : ℝ}
    (hg : ‖fderiv ℝ g (asZ r v0 v s θ)‖ ≤ K) :
    (∑ i : Fin 2, ‖aW4 g r v0 v d s θ i‖ ^ 2) ≤
      (r⁻¹) ^ 2 * K ^ 2 * (‖v θ - v0‖ ^ 2 + ‖d θ‖ ^ 2) := by
  let A := fderiv ℝ g (asZ r v0 v s θ)
  have hbound (z : C) : ‖A z‖ ^ 2 ≤ K ^ 2 * ‖z‖ ^ 2 := by
    have h := A.le_opNorm z |>.trans (mul_le_mul_of_nonneg_right hg (norm_nonneg z))
    simpa only [← sq, mul_pow] using mul_self_le_mul_self (norm_nonneg (A z)) h
  rw [k3r]
  calc
    _ ≤ (r⁻¹) ^ 2 * (K ^ 2 * ‖v θ - v0‖ ^ 2 + K ^ 2 * ‖d θ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (hbound _) (hbound _)) (sq_nonneg _)
    _ = _ := by ring
end PoincareMT.bs8
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
namespace PoincareMT
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private theorem ozT {f : ℝ → ℝ} (hf : Qc f)
    (hp : Function.Periodic f c9) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  have hP : 0 < c9 := by unfold c9; positivity
  obtain ⟨C, hC⟩ := (hp.compact_of_continuous hP.ne' hf).exists_bound_of_continuousOn
    continuousOn_id
  exact ⟨max C 0, le_max_right _ _, fun x => (hC _ (mem_range_self x)).trans (le_max_left _ _)⟩
private theorem ozU {f : ℝ → ℝ} (hf : Qc f)
    (hc : HasCompactSupport f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hc
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩
theorem usv
    {eta rho : ℝ → ℝ} (jh : Qf ℝ ∞ eta)
    (p8 : Function.Periodic eta c9)
    (jD : Qf ℝ ∞ rho) (hcompact : HasCompactSupport rho) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : aW,
      ‖fderiv ℝ (fun q : aW => (eta (q 0) * rho (q 1)) • e0) p‖ ≤ C := by
  have eK8 : Function.Periodic (deriv eta) c9 := by
    intro x
    have hfun : (fun y => eta (y + c9)) = eta := funext p8
    simpa only [deriv_comp_add_const] using congrArg (fun f : ℝ → ℝ => deriv f x) hfun
  obtain ⟨B0, hB0, hb0⟩ := ozT jh.continuous p8
  obtain ⟨B1, hB1, hb1⟩ := ozT (jh.continuous_deriv (by simp)) eK8
  obtain ⟨C0, hC0, hc0⟩ := ozU jD.continuous hcompact
  obtain ⟨C1, hC1, hc1⟩ := ozU (jD.continuous_deriv (by simp)) hcompact.deriv
  have r8 (i : Fin 2) : ‖(EuclideanSpace.proj i : aW →L[ℝ] ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [one_mul, EuclideanSpace.coe_proj] using PiLp.norm_apply_le v i
  refine ⟨B0 * C1 + C0 * B1, by positivity, ?_⟩
  intro p
  have he := (jh.differentiable (by simp) (p 0)).hasDerivAt.comp_hasFDerivAt p
    (EuclideanSpace.proj (0 : Fin 2) : aW →L[ℝ] ℝ).hasFDerivAt
  have hr := (jD.differentiable (by simp) (p 1)).hasDerivAt.comp_hasFDerivAt p
    (EuclideanSpace.proj (1 : Fin 2) : aW →L[ℝ] ℝ).hasFDerivAt
  have hd := (he.mul hr).smul_const e0
  simp only [Pi.mul_apply, Function.comp_def, EuclideanSpace.coe_proj] at hd
  rw [hd.fderiv, ContinuousLinearMap.norm_smulRight_apply]
  have he0 : ‖e0‖ = 1 := by simp
  rw [he0, mul_one]
  calc
    _ ≤ ‖eta (p 0) • (deriv rho (p 1) • (EuclideanSpace.proj (1 : Fin 2)))‖ +
        ‖rho (p 1) • (deriv eta (p 0) • (EuclideanSpace.proj (0 : Fin 2)))‖ := norm_add_le _ _
    _ ≤ B0 * (C1 * 1) + C0 * (B1 * 1) := by
      simp only [norm_smul, Real.norm_eq_abs]
      gcongr
      · exact hb0 _
      · exact hc1 _
      · exact r8 1
      · exact hc0 _
      · exact hb1 _
      · exact r8 0
    _ = _ := by ring
theorem usw
    {eta rho : ℝ → ℝ} (jh : Qf ℝ ∞ eta)
    (p8 : Function.Periodic eta c9)
    (jD : Qf ℝ ∞ rho) (hcompact : HasCompactSupport rho) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ t : ℝ, |t| < delta →
      ∃ T : aW ≃ₜ aW,
        (∀ p, T p = p + t • ((eta (p 0) * rho (p 1)) • e0)) ∧
        Qf ℝ ∞ T ∧ Qf ℝ ∞ T.symm ∧
        ∀ p, ‖fderiv ℝ T p - ContinuousLinearMap.id ℝ aW‖ ≤ 1 / 2 := by
  let X := fun p : aW => (eta (p 0) * rho (p 1)) • e0
  have hX : Qf ℝ ∞ X :=
    ((jh.comp (EuclideanSpace.proj (0 : Fin 2) : aW →L[ℝ] ℝ).contDiff).mul
      (jD.comp (EuclideanSpace.proj (1 : Fin 2) : aW →L[ℝ] ℝ).contDiff)).smul
        contDiff_const
  obtain ⟨C, hC, hc⟩ := usv
    jh p8 jD hcompact
  refine ⟨1 / (2 * (C + 1)), by positivity, ?_⟩
  intro t ht
  have htC : |t| * C < 1 / 2 := by
    have hh := (lt_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp ht
    nlinarith [abs_nonneg t]
  let f := fun p : aW => p + t • X p
  have hf : Qf ℝ ∞ f := contDiff_id.add (hX.const_smul t)
  have lZ (p : aW) :
      ‖fderiv ℝ f p - ContinuousLinearMap.id ℝ aW‖ ≤ (1 / 2 : ℝ≥0) := by
    have hd := (hasFDerivAt_id p).add ((hX.differentiable (by simp) p).hasFDerivAt.const_smul t)
    change HasFDerivAt f (ContinuousLinearMap.id ℝ aW + t • fderiv ℝ X p) p at hd
    rw [hd.fderiv, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hc p) (abs_nonneg t)).trans htC.le
  obtain ⟨T, hT, hs, hi⟩ :=
    Poincare.Analysis.Calculus.guL hf
      (by norm_num : (1 / 2 : ℝ≥0) < 1) lZ
  exact ⟨T, fun p => congrFun hT p, hs, hi, fun p => by rw [hT]; exact lZ p⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
theorem us5
    (tau : ℝ → ℝ ≃ₜ ℝ) (theta : ℝ → ℝ) {C : ℝ}
    (hC : ∀ x, |theta x| ≤ C)
    (aRK : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, tau t x = x + t * theta x) (x : ℝ) :
    Tendsto (fun t => (tau t).symm x) (𝓝 0) (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using (continuous_abs.tendsto (0 : ℝ)).mul_const C)
  filter_upwards [aRK] with t ht
  have hid := ht ((tau t).symm x)
  rw [Homeomorph.apply_symm_apply] at hid
  have heq : (tau t).symm x - x = -(t * theta ((tau t).symm x)) := by linarith
  rw [Real.norm_eq_abs, heq, abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg t)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem um0 (g : RiemannianMetric n M)
    {f h : aW → M} {p : aW} (hf : f =ᶠ[𝓝 p] h) :
    xZ g f p = xZ g h p := by
  have hi (u v : Qa ℝ (Fin n)) : g.inner (f p) u v = g.inner (h p) u v :=
    congrArg (fun q : M => g.inner q u v) hf.eq_of_nhds
  simp only [xZ, hf.mfderiv_eq, hi]
  rfl
theorem ovA
    (g : RiemannianMetric n M) {f h : aW → M} {r : ℝ}
    (heq : EqOn f h S)
    (hc : ∀ p ∈ S, r * xZ g h p 0 0 = r⁻¹ * xZ g h p 1 1 ∧
      xZ g h p 0 1 = 0) :
    ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g f p 0 0 = r⁻¹ * xZ g f p 1 1 ∧
        xZ g f p 0 1 = 0 := by
  rw [dAh]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
  have acP : f =ᶠ[𝓝 p] h := by
    filter_upwards [isOpen_interior.mem_nhds hp] with q hq
    exact heq hq
  rw [um0 g acP]
  exact hc p hp
theorem amP.ugW
    {e : M → E} {c0 c1 : ℝ → M}
    (W : amP (n := n) e c0 c1)
    {g : RiemannianMetric n M} (A : agw g c0 c1)
    (he : Qn (𝓡 n) (𝓡 m) 1 e) (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hdiag : ∀ (q : M) (v : Qk (𝓡 n) q),
      B q (mfderiv (𝓡 n) (𝓡 m) e q v) (mfderiv (𝓡 n) (𝓡 m) e q v) = g.inner q v v)
    (hmap : EqOn A.map W.map S) (hA : Qg (𝓡 2) (𝓡 n) 1 A.map S)
    {r : ℝ} (hr : 0 < r)
    (hc : ∀ p ∈ S,
      r * xZ g W.map p 0 0 = r⁻¹ * xZ g W.map p 1 1 ∧
        xZ g W.map p 0 1 = 0) : A.area = W.anI B r := by
  have hae : A.map =ᵐ[volume.restrict S] W.map :=
    (ae_restrict_mem isOpen_interior.measurableSet).mono fun _ hp => hmap hp
  exact (h6K A hr
    (ovA g hmap hc)).symm.trans
      (W.umY A he B hdiag hae hA r).symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem oux
    {e : M → Qa ℝ (Fin m)} (he : Qn (𝓡 n) (𝓡 m) ∞ e)
    (yA : q6.aKE (n := n) e) {c : ℝ → M}
    (hc : Qn 𝓘(ℝ, ℝ) (𝓡 n) 1 c)
    (l7 : ∀ t, jV (n := n) c t ≠ 0)
    {phi : ℝ → ℝ} (jw : Qc phi) {U : aW → M}
    (hU : Qg (𝓡 2) (𝓡 n) 1 U {p : aW | p 1 ∈ Icc (0 : ℝ) 1})
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (htrace : ∀ x, U (g8 x y) = c (phi x)) : Qf ℝ 1 phi := by
  have he1 : ContMDiff (𝓡 n) (𝓡 m) 1 e := he.of_le (by simp)
  have auN : Qf ℝ 1 (e ∘ c) := (he1.comp hc).contDiff
  have k7c : Qj ℝ 1 (e ∘ U) {p : aW | p 1 ∈ Icc (0 : ℝ) 1} :=
    (he1.comp_contMDiffOn hU).contDiffOn
  have mJ : Qf ℝ 1 (fun x : ℝ => g8 x y) := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · simpa [g8] using! (contDiff_id : ContDiff ℝ 1 (id : ℝ → ℝ))
    · simpa [g8] using (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => y))
  have hmaps : MapsTo (fun x : ℝ => g8 x y) univ
      {p : aW | p 1 ∈ Icc (0 : ℝ) 1} := fun _ _ => hy
  have hcomp : Qj ℝ 1 ((e ∘ c) ∘ phi) univ :=
    (k7c.comp mJ.contDiffOn hmaps).congr (fun x _ => congrArg e (htrace x).symm)
  have ahv : Qf ℝ 1 ((e ∘ c) ∘ phi) := contDiffOn_univ.mp hcomp
  exact contDiff_iff_contDiffAt.mpr fun x =>
    u9.ogm one_ne_zero jw.continuousAt auN.contDiffAt
      (ouy he yA hc l7 (phi x)) ahv.contDiffAt
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
namespace PoincareMT.M64
def guc (sigma : aZI) :
    aZI where
  map := fun x => sigma.map x - (⌊sigma.map 0 / c9⌋ : ℤ) * c9
  monotone := fun x y hxy => sub_le_sub_right (sigma.monotone hxy) _
  bz4 := by intro x; rw [sigma.bz4]; ring
  axD := sigma.axD
  aLK := sigma.aLK
  dmq := by
    intro x y
    convert sigma.dmq x y using 1
    congr 1
    ring
theorem ovn (sigma : aZI) :
    (guc sigma).map 0 ∈ Ico (0 : ℝ) c9 := by
  have hP : 0 < c9 := by unfold c9; positivity
  have hlo := (le_div_iff₀ hP).mp (Int.floor_le (sigma.map 0 / c9))
  have hhi := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (sigma.map 0 / c9))
  change 0 ≤ sigma.map 0 - _ ∧ sigma.map 0 - _ < c9
  constructor <;> linarith
theorem ovm {X : Type*} {c : ℝ → X}
    (hc : Function.Periodic c c9) (sigma : aZI) :
    c ∘ (guc sigma).map = c ∘ sigma.map := by
  funext x
  exact hc.sub_int_mul_eq ⌊sigma.map 0 / c9⌋
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set
namespace PoincareMT.ah9
theorem uqh {n m : ℕ} {M : Type*}
    [Qb M] [Qd (Qa ℝ (Fin n)) M]
    {e : M → Qa ℝ (Fin m)}
    {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
    {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + D)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + D)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < c9) :
    ∃ sigma : ℝ → ℝ, Qc sigma ∧ Monotone sigma ∧
      (∀ x, sigma (x + c9) = sigma x + c9) ∧
      sigma 0 ∈ Icc (0 : ℝ) c9 ∧
      (∀ x ∈ Icc a b, sigma x =
        AffineMap.lineMap (A.arz a) (A.arz b) ((x - a) / (b - a))) ∧
      EqOn sigma A.arz (Icc 0 c9 \ Icc a b) := by
  obtain ⟨sigma, hc, hm, hp, hzero, ahd, abY⟩ :=
    uqi (by unfold c9; positivity)
      ha hab hb (OrderIso.refl ℝ) (fun _ => rfl) A.arz
      (A.cQq hH0 hH1).1 A.c9X A.cQr
  exact ⟨sigma, hc, hm, hp, hzero.symm ▸ A.d6p, ahd, abY⟩
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 d0 d1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem uqe
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Qc Q) (hei : IsEmbedding e)
    {C : ℝ} (hb : ∀ q, ‖Q q‖ ≤ C) (r : ℝ)
    (A : amP (n := n) e c0 c1)
    (W : amP (n := n) e d0 d1)
    {K : Set aW} [DecidablePred (· ∈ K)] (hK : Qo K) (hKS : K ⊆ S)
    (f : aW → M) (hf : AEStronglyMeasurable f (volume.restrict K))
    (V : Fin 2 → aW → E) (hV : ∀ i, MemLp (V i) 2 (volume.restrict K))
    (hmap : W.map = K.piecewise f A.map)
    (hcol : ∀ i, (W.column i : aW → E) =ᵐ[mu] K.piecewise (V i) (A.column i)) :
    W.anI Q r = A.anI Q r +
      (∫ p in K, (r * Q (f p) (V 0 p) (V 0 p) + r⁻¹ * Q (f p) (V 1 p) (V 1 p)) / 2) -
      ∫ p in K, (r * Q (A.map p) (A.column 0 p) (A.column 0 p) +
        r⁻¹ * Q (A.map p) (A.column 1 p) (A.column 1 p)) / 2 := by
  classical
  let old := fun p => (r * Q (A.map p) (A.column 0 p) (A.column 0 p) +
    r⁻¹ * Q (A.map p) (A.column 1 p) (A.column 1 p)) / 2
  let new := fun p => (r * Q (f p) (V 0 p) (V 0 p) + r⁻¹ * Q (f p) (V 1 p) (V 1 p)) / 2
  have heq : (fun p => (r * Q (W.map p) (W.column 0 p) (W.column 0 p) +
      r⁻¹ * Q (W.map p) (W.column 1 p) (W.column 1 p)) / 2) =ᵐ[mu] K.piecewise new old := by
    filter_upwards [hcol 0, hcol 1] with p h0 h1
    rw [h0, h1, hmap]
    by_cases hp : p ∈ K <;> simp only [piecewise, hp, if_true, if_false, new, old]
  have hi (i : Fin 2) := feh Q hQ hb f hf (V i) (hV i)
  unfold amP.anI
  rw [integral_congr_ae heq]
  exact gt4 hK hKS
    (((hi 0).const_mul r).add ((hi 1).const_mul r⁻¹) |>.div_const 2)
    (A.h6O Q hQ hei hb r)
namespace ah9
variable {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
theorem uqf
    (R : E →L[ℝ] aW)
    (A C : ah9 (n := n) (m := m) e R c0 c1 H0 H1 k D)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B) (hei : IsEmbedding e)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound) (r : ℝ)
    (ai4 : A.annulus.anI B r ≤ C.annulus.anI B r)
    {K : Set aW} [DecidablePred (· ∈ K)] (hK : Qo K) (hKS : K ⊆ S)
    (f : aW → M) (hf : AEStronglyMeasurable f (volume.restrict K))
    (V : Fin 2 → aW → E) (hV : ∀ i, MemLp (V i) 2 (volume.restrict K))
    (hmap : C.annulus.map = K.piecewise f A.annulus.map)
    (hcol : ∀ i, (C.annulus.column i : aW → E) =ᵐ[mu]
      K.piecewise (V i) (A.annulus.column i)) :
    (∫ p in K, (r * B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) +
      r⁻¹ * B (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)) / 2) ≤
      ∫ p in K, (r * B (f p) (V 0 p) (V 0 p) + r⁻¹ * B (f p) (V 1 p) (V 1 p)) / 2 := by
  have hE := uqe B hB hei hb r
    A.annulus C.annulus hK hKS f hf V hV hmap hcol
  rw [hE] at ai4
  exact (add_le_add_iff_left _).mp (le_sub_iff_add_le.mp ai4)
theorem upO
    (R : E →L[ℝ] aW)
    (A C : ah9 (n := n) (m := m) e R c0 c1 H0 H1 k D)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B) (hei : IsEmbedding e)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound) (hpos : ∀ q v, 0 ≤ B q v v)
    {r : ℝ} (hr : 0 < r)
    (ai4 : A.annulus.anI B r ≤ C.annulus.anI B r)
    {K : Set aW} [DecidablePred (· ∈ K)] (hK : Qo K) (hKS : K ⊆ S)
    (f : aW → M) (hf : AEStronglyMeasurable f (volume.restrict K))
    (V : Fin 2 → aW → E) (hV : ∀ i, MemLp (V i) 2 (volume.restrict K))
    (hmap : C.annulus.map = K.piecewise f A.annulus.map)
    (hcol : ∀ i, (C.annulus.column i : aW → E) =ᵐ[mu]
      K.piecewise (V i) (A.annulus.column i)) :
    (∫ p in K, (B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) +
      B (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)) / 2) ≤
      (max r r⁻¹) ^ 2 *
        ∫ p in K, (B (f p) (V 0 p) (V 0 p) + B (f p) (V 1 p) (V 1 p)) / 2 := by
  have hlocal := uqf R A C B hB hei hb r ai4
    hK hKS f hf V hV hmap hcol
  have hD : 0 ≤ max r r⁻¹ := hr.le.trans (le_max_left _ _)
  have hold := (jux
    ((A.annulus.czS B hB hei hb 0).mono_set hKS)
    ((A.annulus.czS B hB hei hb 1).mono_set hKS)
    (Eventually.of_forall fun p => hpos (A.annulus.map p) (A.annulus.column 0 p))
    (Eventually.of_forall fun p => hpos (A.annulus.map p) (A.annulus.column 1 p)) hr).1
  have hnew := (jux
    (feh B hB hb f hf (V 0) (hV 0))
    (feh B hB hb f hf (V 1) (hV 1))
    (Eventually.of_forall fun p => hpos (f p) (V 0 p))
    (Eventually.of_forall fun p => hpos (f p) (V 1 p)) hr).2
  exact (hold.trans (mul_le_mul_of_nonneg_left hlocal hD)).trans
    ((mul_le_mul_of_nonneg_left hnew hD).trans_eq (by ring))
end ah9
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT.ah9
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k degree : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem h7D
    (A : ah9 (n := n) e R c0 c1 H0 H1 k degree)
    (f : aW → M) (dAp : f =ᵐ[mu] A.annulus.map) :
    ∃ W : ah9 (n := n) e R c0 c1 H0 H1 k degree,
      W.annulus.map = f ∧ W.arz = A.arz ∧ W.aBB = A.aBB ∧
      W.annulus.column = A.annulus.column ∧ W.phase = A.phase ∧
      W.azH = A.azH ∧ W.offset = A.offset ∧
      ∀ (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (s : ℝ),
        W.annulus.anI Q s = A.annulus.anI Q s := by
  obtain ⟨O, hmap, aPw, -⟩ := A.annulus.h7D f dAp
  have fdE : O.map =ᵐ[mu] A.annulus.map := hmap ▸ dAp
  let W : ah9 (n := n) e R c0 c1 H0 H1 k degree := {
    A with
    annulus := O
    cay := by
      filter_upwards [fdE, A.cay] with p hp ho
      simpa only [hp] using ho }
  exact ⟨W, hmap, rfl, rfl, aPw, rfl, rfl, rfl,
    A.annulus.k7h O fdE aPw⟩
variable [T2Space M] [Qi (𝓡 n) ∞ M]
theorem ugU
    (A : ah9 (n := n) e R c0 c1 H0 H1 k degree)
    (g : RiemannianMetric n M)
    (hc0 : Function.Periodic c0 c9) (hc1 : Function.Periodic c1 c9)
    (f : aW → M) (hf : Qg (𝓡 2) (𝓡 n) 1 f pJ)
    (heq : EqOn f A.annulus.map S)
    (ajN : ∀ y ∈ Icc (0 : ℝ) 1,
      f (g8 c9 y) = f (g8 0 y))
    (h0 : ∀ x ∈ Icc (0 : ℝ) c9, f (g8 x 0) = c0 (A.arz x))
    (h1 : ∀ x ∈ Icc (0 : ℝ) c9, f (g8 x 1) = c1 (A.aBB x)) :
    ∃ B : agw g (c0 ∘ A.arz) (c1 ∘ A.aBB),
      Qg (𝓡 2) (𝓡 n) 1 B.map pJ ∧
      EqOn B.map A.annulus.map S ∧
      ∃ W : ah9 (n := n) e R c0 c1 H0 H1 k degree,
        W.annulus.map = B.map ∧ W.arz = A.arz ∧ W.aBB = A.aBB ∧
        W.annulus.column = A.annulus.column ∧ W.phase = A.phase ∧
        W.azH = A.azH ∧ W.offset = A.offset ∧
        ∀ (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (s : ℝ),
          W.annulus.anI Q s = A.annulus.anI Q s := by
  have hp0 : Function.Periodic (c0 ∘ A.arz) c9 := by
    intro x
    simp only [Function.comp_apply, A.cQr]
    exact hc0 _
  have hp1 : Function.Periodic (c1 ∘ A.aBB) c9 := by
    intro x
    simp only [Function.comp_apply, A.cQs]
    exact hc1 _
  obtain ⟨B, hB⟩ := ouB g hp0 hp1 f hf
    ajN h0 h1
  have hBA : EqOn B.map A.annulus.map S := (hB.mono interior_subset).trans heq
  have gnz : B.map =ᵐ[mu] A.annulus.map :=
    (ae_restrict_mem isOpen_interior.measurableSet).mono fun _ hp => hBA hp
  exact ⟨B, hf.congr hB, hBA, A.h7D B.map gnz⟩
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped Manifold ContDiff
namespace PoincareMT
open Proofs.lT Poincare.Analysis.Sobolev.Weak
local notation "S" => interior pJ
local notation "circleMu" => volume.restrict (Icc (0 : ℝ) c9)
theorem urf
    {O : Set aW} (hO : IsOpen O) (a : aW) {rho : ℝ} (jD : 0 < rho)
    (hKO : closedBall a rho ⊆ O) (u : aW → ℝ) (V : Fin 2 → aW → ℝ)
    (hu : MemLp u 2 (volume.restrict O))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict O))
    (hw : ∀ i, aaK i (V i) u O) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      ∃ L : ℝ → ℝ, Qc L ∧ Function.Periodic L c9 ∧
        (L =ᵐ[circleMu] fun x => u (aWn a rho (g8 x s))) ∧
        ∀ (phi : aW → ℝ), Qf ℝ 1 phi → ∀ i : Fin 2,
          (∫ p in closedBall a (rho * Real.exp (-s)), phi p * V i p) +
            (∫ p in closedBall a (rho * Real.exp (-s)),
              fderiv ℝ phi p (EuclideanSpace.single i 1) * u p) =
            rho * Real.exp (-s) * ∫ x in Icc (0 : ℝ) c9,
              lO (x - Real.pi) i *
                (phi (a + (rho * Real.exp (-s)) • lO (x - Real.pi)) * L x) := by
  let U : aW → Qa ℝ (Fin 1) :=
    fun p => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => u p)
  let W : Fin 2 → aW → Qa ℝ (Fin 1) :=
    fun i p => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => V i p)
  have hU : MemLp U 2 (volume.restrict O) := MemLp.of_eval_piLp (fun _ => hu)
  have hW (i : Fin 2) : MemLp (W i) 2 (volume.restrict O) :=
    MemLp.of_eval_piLp (fun _ => hV i)
  have aaj (i : Fin 2) (j : Fin 1) :
      aaK i (fun p => W i p j) (fun p => U p j) O := hw i
  obtain ⟨hUp, hWp, f, hf, p8, hval, hder⟩ :=
    k7B hO a jD hKO U W hU hW aaj
  have c9q := k8L f
    (fun j => (hf j).of_le (by simp)) p8
    (U ∘ aWn a rho) (cfN a rho W)
    hUp hWp hval hder
  have k9B := h7E hO a jD hKO U W hU hW aaj
  filter_upwards [c9q, k9B, ae_restrict_mem measurableSet_Icc] with s hs alh hsI
  obtain ⟨-, -, Z, -, hZ, rP, hZU, -, -, -⟩ := hs
  have hP : 0 < c9 := by unfold c9; positivity
  have hZ0 : Ql (fun x => Z x 0) (Icc (0 : ℝ) c9) :=
    (EuclideanSpace.proj 0).continuous.comp_continuousOn hZ
  obtain ⟨L, hL, hLP, hLZ⟩ := ox0
    (fun x => Z x 0) hP hZ0 (congrArg (fun z => z 0) rP)
  have hLA : L =ᵐ[circleMu] fun x => u (aWn a rho (g8 x s)) := by
    filter_upwards [hZU, ae_restrict_mem measurableSet_Icc] with x hx hxI
    exact (hLZ hxI).trans (congrArg (fun z => z 0) hx)
  refine ⟨L, hL, hLP, hLA, ?_⟩
  intro phi jw i
  let r := rho * Real.exp (-s)
  let T : Qa ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hK : closedBall a r ⊆ O := by
    exact (closedBall_subset_closedBall (show r ≤ rho from by
      dsimp only [r]
      apply mul_le_of_le_one_right jD.le
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr hsI.1)).trans hKO
  have af3 {f : aW → ℝ} (hf : Qc f) :
      MemLp f 2 (volume.restrict (closedBall a r)) := by
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    exact (hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall a r)
  have hp := af3 jw.continuous
  have hd := af3 ((jw.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := EuclideanSpace.single i 1)))
  have hIV := bLJ
    ((hW i).mono_measure (Measure.restrict_mono hK le_rfl)) hp
  have hIU := bLJ
    (hU.mono_measure (Measure.restrict_mono hK le_rfl)) hd
  let lift : ℝ → Qa ℝ (Fin 1) :=
    fun x => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => L x)
  have hlift : Qc lift :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ => hL)
  have aTm : Qc (fun x : ℝ => lO (x - Real.pi)) := by
    unfold lO
    fun_prop
  have agL : Qc (fun x : ℝ => a + r • lO (x - Real.pi)) :=
    continuous_const.add (aTm.const_smul r)
  have hIR : IntegrableOn (fun x : ℝ => lO (x - Real.pi) i •
      (phi (a + r • lO (x - Real.pi)) • lift x))
      (Icc (0 : ℝ) c9) :=
    (((EuclideanSpace.proj i).continuous.comp aTm).smul
      ((jw.continuous.comp agL).smul hlift)).continuousOn.integrableOn_compact
        isCompact_Icc
  have hrhs : (∫ x in Icc (0 : ℝ) c9,
      lO (x - Real.pi) i •
        (phi (a + r • lO (x - Real.pi)) •
          U (a + r • lO (x - Real.pi)))) =
      ∫ x in Icc (0 : ℝ) c9,
        lO (x - Real.pi) i •
          (phi (a + r • lO (x - Real.pi)) • lift x) := by
    apply integral_congr_ae
    filter_upwards [hLA] with x hx
    have heq : U (a + r • lO (x - Real.pi)) = lift x := by
      ext j
      exact hx.symm
    rw [heq]
  have azW := alh phi jw i
  change (∫ p in closedBall a r, phi p • W i p) +
    (∫ p in closedBall a r, fderiv ℝ phi p (EuclideanSpace.single i 1) • U p) =
      r • ∫ x in Icc (0 : ℝ) c9, lO (x - Real.pi) i •
        (phi (a + r • lO (x - Real.pi)) •
          U (a + r • lO (x - Real.pi))) at azW
  rw [hrhs] at azW
  have r8 := congrArg T azW
  simp only [map_add, map_smul] at r8
  rw [← T.integral_comp_comm hIV, ← T.integral_comp_comm hIU,
    ← T.integral_comp_comm hIR] at r8
  simpa +instances only [T, Function.comp_apply, map_smul, EuclideanSpace.coe_proj,
    U, W, lift, smul_eq_mul] using! r8
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace PoincareMT.ah9
open Poincare.Analysis.Sobolev.Weak Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem uqd
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (B : amP (n := n) e (c0 ∘ A.arz) (c1 ∘ A.aBB))
    {K : Set aW} (hK : Qe K) (hKS : K ⊆ S)
    {delta : aW → ℝ} {W : Fin 2 → aW → ℝ}
    (hdelta : MemLp delta 2 volume) (hW : ∀ i, MemLp (W i) 2 volume)
    (aaj : ∀ i, aaK i (W i) delta univ)
    (hsupport : ∀ p, p ∉ K → delta p = 0)
    (auN : (fun p => R (e (B.map p))) =ᵐ[mu]
      fun p => lO (k * (A.phase p + delta p))) :
    ∃ C : ah9 (n := n) e R c0 c1 H0 H1 k D,
      C.arz = A.arz ∧ C.aBB = A.aBB ∧ C.annulus.map = B.map ∧
      ∀ i, C.annulus.column i = B.column i := by
  let u : Lp ℝ 2 mu := (hdelta.restrict S).toLp delta
  let v : Fin 2 → Lp ℝ 2 mu := fun i => (hW i |>.restrict S).toLp (W i)
  let f : Lp ℝ 2 mu := A.phase + u
  let g : Fin 2 → Lp ℝ 2 mu := fun i => A.azH i + v i
  have hu : u =ᵐ[mu] delta := (hdelta.restrict S).coeFn_toLp
  have hv (i : Fin 2) : v i =ᵐ[mu] W i := (hW i |>.restrict S).coeFn_toLp
  have hf : f =ᵐ[mu] fun p => A.phase p + delta p := by
    filter_upwards [Lp.coeFn_add A.phase u, hu] with p hp hup
    change (A.phase + u) p = _
    rw [hp, Pi.add_apply, hup]
  have hg (i : Fin 2) : g i =ᵐ[mu] fun p => A.azH i p + W i p := by
    filter_upwards [Lp.coeFn_add (A.azH i) (v i), hv i] with p hp hvp
    change (A.azH i + v i) p = _
    rw [hp, Pi.add_apply, hvp]
  have hw (i : Fin 2) : aaK i (g i) f S :=
    bWv hf.symm (hg i).symm
      (oyP (Lp.memLp A.phase) (hdelta.restrict S)
        (Lp.memLp (A.azH i)) (hW i |>.restrict S)
        (A.cZU i) ((aaj i).restrict isOpen_interior (subset_univ _)))
  have aqc (phi : aW → ℝ) (jw : Qf ℝ 1 phi) (i : Fin 2) :
      (∫ p in S, phi p * g i p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * f p) =
      (∫ p in S, phi p * A.azH i p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * A.phase p) := by
    have hp := biZ jw.continuous
    have hd := biZ
      ((jw.continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := EuclideanSpace.single i 1)))
    have hcols : (∫ p in S, phi p * g i p) =
        ∫ p in S, phi p * (A.azH i p + W i p) :=
      integral_congr_ae ((hg i).mono fun p hp => congrArg (phi p * ·) hp)
    have ae5 : (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * f p) =
        ∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * (A.phase p + delta p) :=
      integral_congr_ae (hf.mono fun p hp =>
        congrArg (fderiv ℝ phi p (EuclideanSpace.single i 1) * ·) hp)
    rw [hcols, ae5]
    simp_rw [mul_add]
    have ji8 := integral_add (hp.integrable_mul (Lp.memLp (A.azH i)))
      (hp.integrable_mul (hW i |>.restrict S))
    have oze := integral_add (hd.integrable_mul (Lp.memLp A.phase))
      (hd.integrable_mul (hdelta.restrict S))
    simp only [Pi.mul_apply] at ji8 oze
    rw [ji8, oze]
    have hz := up4 hK hKS hdelta (hW i) (aaj i)
      hsupport phi jw
    linarith
  let C : ah9 (n := n) e R c0 c1 H0 H1 k D := {
    A with
    annulus := B
    phase := f
    azH := g
    cZU := hw
    cay := by
      filter_upwards [auN, hf] with p hp hfp
      rw [hfp]
      exact hp
    csK := fun phi hp => (aqc phi hp 1).trans (A.csK phi hp)
    czU := fun phi hp hs => (aqc phi hp 0).trans (A.czU phi hp hs) }
  exact ⟨C, rfl, rfl, rfl, fun _ => rfl⟩
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter MeasureTheory Metric Topology
open scoped Manifold ContDiff
namespace PoincareMT.ah9
open Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {e : M → Qa ℝ (Fin m)}
  {axK : Qa ℝ (Fin m) →L[ℝ] aW}
  {c0 c1 : ℝ → M} {H0 H1 : ℝ ≃o ℝ} {frequency degree : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S" => interior pJ
set_option maxHeartbeats 1600000 in
theorem upT
    (A C : ah9 (n := n) e axK c0 c1 H0 H1 frequency degree)
    (hC0 : C.arz = A.arz) (hC1 : C.aBB = A.aBB)
    (g : RiemannianMetric n M) (he : ContMDiff (𝓡 n) (𝓡 m) 1 e)
    (hei : IsEmbedding e) (B : M → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (hB : Continuous B)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hdiag : ∀ (q : M) (v : TangentSpace (𝓡 n) q),
      B q (mfderiv (𝓡 n) (𝓡 m) e q v) (mfderiv (𝓡 n) (𝓡 m) e q v) = g.inner q v v)
    (modulus : ℝ)
    (ai4 : A.annulus.anI B modulus ≤ C.annulus.anI B modulus)
    (q : M) {u phi : aW → E} {W : Fin 2 → aW → E}
    {p0 : aW} {R r : ℝ} (hR : 0 < R) (hRS : closedBall p0 R ⊆ S)
    (hrl : (R / 4) * Real.exp (-1) ≤ r) (hrh : r ≤ R / 4)
    (hu : ContinuousOn u (closedBall p0 R)) (hp : ContDiff ℝ ∞ phi)
    (hs : tsupport phi ⊆ ball p0 ((R / 4) * Real.exp (-1)))
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict (ball p0 R)))
    (hw : ∀ i j, aaK i (fun p => W i p j) (fun p => u p j) (ball p0 R))
    (hmap : EqOn ((extChartAt (𝓡 n) q).symm ∘ u) A.annulus.map (closedBall p0 R))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 n) q).target)
    (hrange : ∀ s : ℝ, |s| < epsilon →
      MapsTo (fun p => u p + s • phi p) (closedBall p0 R) K)
    (t : ℝ) (ht : |t| < epsilon)
    (hCm : C.annulus.map = (closedBall p0 r).piecewise
      (fun p => (extChartAt (𝓡 n) q).symm (u p + t • phi p)) A.annulus.map)
    (hCc : ∀ i, (C.annulus.column i : aW → EuclideanSpace ℝ (Fin m)) =ᵐ[volume.restrict S]
      (closedBall p0 r).piecewise
        (fun p => fderiv ℝ (e ∘ (extChartAt (𝓡 n) q).symm) (u p + t • phi p)
          (W i p + t • fderiv ℝ phi p (EuclideanSpace.single i 1))) (A.annulus.column i)) :
    let G := g.c7 (extChartAt (𝓡 n) q).symm
    let J := fun s p =>
      (modulus * G (u p + s • phi p)
          (W 0 p + s • fderiv ℝ phi p (EuclideanSpace.single 0 1))
          (W 0 p + s • fderiv ℝ phi p (EuclideanSpace.single 0 1)) +
        modulus⁻¹ * G (u p + s • phi p)
          (W 1 p + s • fderiv ℝ phi p (EuclideanSpace.single 1 1))
          (W 1 p + s • fderiv ℝ phi p (EuclideanSpace.single 1 1))) / 2
    (∫ p in ball p0 (R / 2), J 0 p) ≤ ∫ p in ball p0 (R / 2), J t p := by
  classical
  let : TopologicalSpace.PseudoMetrizableSpace M := hei.isInducing.pseudoMetrizableSpace
  let c := extChartAt (𝓡 n) q
  let G := g.c7 c.symm
  let U := fun (s : ℝ) p => u p + s • phi p
  let Z := fun (s : ℝ) i p => W i p + s • fderiv ℝ phi p (EuclideanSpace.single i 1)
  let f := fun s => c.symm ∘ U s
  let V := fun s i p => fderiv ℝ (e ∘ c.symm) (U s p) (Z s i p)
  let J := fun s p => (modulus * G (U s p) (Z s 0 p) (Z s 0 p) +
    modulus⁻¹ * G (U s p) (Z s 1 p) (Z s 1 p)) / 2
  let H := fun s p => (modulus * B (f s p) (V s 0 p) (V s 0 p) +
    modulus⁻¹ * B (f s p) (V s 1 p) (V s 1 p)) / 2
  let old := fun p => (modulus * B (A.annulus.map p)
      (A.annulus.column 0 p) (A.annulus.column 0 p) +
    modulus⁻¹ * B (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)) / 2
  let D := ball p0 (R / 2)
  have hDR : D ⊆ closedBall p0 R :=
    (ball_subset_ball (half_le_self hR.le)).trans ball_subset_closedBall
  have hDS : D ⊆ S := hDR.trans hRS
  have hzero : |(0 : ℝ)| < epsilon := by simpa using hepsilon
  have aaj (s : ℝ) (hh : |s| < epsilon) :
      MemLp (e ∘ f s) 2 (volume.restrict D) ∧
        (∀ i, MemLp (V s i) 2 (volume.restrict D)) ∧
        (∀ i j, aaK i (fun p => V s i p j) (fun p => e (f s p) j) D) ∧
        ∀ i, ∀ᵐ p ∂volume.restrict D,
          V s i p ∈ range (mfderiv (𝓡 n) (𝓡 m) e (f s p)) := by
    obtain ⟨hU, hZ, hwZ⟩ := k88 hu hp hW hw s
    exact oyN e he q (half_pos hR) (half_lt_self hR)
      hU hZ hwZ hK hKt (hrange s hh)
  have hJ (s : ℝ) (hh : |s| < epsilon) : EqOn (H s) (J s) D := by
    intro p hpD
    have hy := hKt (hrange s hh (hDR hpD))
    dsimp only [H, J, f, Function.comp_apply, V]
    rw [oyD g e he B hdiag q hy,
      oyD g e he B hdiag q hy]
  have hfm (s : ℝ) (hh : |s| < epsilon) : AEStronglyMeasurable (f s) (volume.restrict D) :=
    hei.aestronglyMeasurable_comp_iff.mp (aaj s hh).1.aestronglyMeasurable
  have k9u (s : ℝ) (hh : |s| < epsilon) : H s =ᵐ[volume.restrict D] J s := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with p hpD
    exact hJ s hh hpD
  have hJI (s : ℝ) (hh : |s| < epsilon) : IntegrableOn (J s) D := by
    have hHI : IntegrableOn (H s) D :=
      (((feh B hB hb (f s) (hfm s hh)
        (V s 0) ((aaj s hh).2.1 0)).const_mul modulus).add
          ((feh B hB hb (f s) (hfm s hh)
            (V s 1) ((aaj s hh).2.1 1)).const_mul modulus⁻¹)).div_const 2
    exact hHI.congr (k9u s hh)
  have hf0 (p : aW) (hpR : p ∈ closedBall p0 R) : f 0 p = A.annulus.map p := by
    simpa only [f, U, zero_smul, add_zero] using hmap hpR
  have hV0 : ∀ i, V 0 i =ᵐ[volume.restrict D] (A.annulus.column i : aW → _) := by
    apply uo0 isOpen_ball (aaj 0 hzero).2.1
      (fun i => (Lp.memLp (A.annulus.column i)).mono_measure (Measure.restrict_mono hDS le_rfl))
      (aaj 0 hzero).2.2.1
      (fun i j => (A.annulus.bIp i j).restrict isOpen_ball hDS)
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with p hpD
    exact congrArg e (hf0 p (hDR hpD))
  have hbase : J 0 =ᵐ[volume.restrict D] old := by
    filter_upwards [k9u 0 hzero, hV0 0, hV0 1,
      ae_restrict_mem isOpen_ball.measurableSet] with p hJp h0 h1 hpD
    rw [← hJp]
    dsimp only [H, old]
    rw [hf0 p (hDR hpD), h0, h1]
  let uqZ : amP (n := n) e (c0 ∘ A.arz) (c1 ∘ A.aBB) := {
    C.annulus with
    boundary := fun phi hp => by
      simpa only [hC0, hC1] using C.annulus.boundary phi hp }
  have hrD : closedBall p0 r ⊆ D := closedBall_subset_ball (by linarith)
  have hBD := ouI B hB hei hb modulus A.annulus uqZ
    isClosed_closedBall.measurableSet (hrD.trans hDS) (f t)
    ((hfm t ht).mono_measure (Measure.restrict_mono hrD le_rfl)) (V t)
    (fun i => ((aaj t ht).2.1 i).mono_measure (Measure.restrict_mono hrD le_rfl)) hCm hCc
  have hloc : (∫ p in closedBall p0 r, J 0 p) ≤ ∫ p in closedBall p0 r, J t p := by
    have hb0 : (∫ p in closedBall p0 r, J 0 p) = ∫ p in closedBall p0 r, old p :=
      integral_congr_ae (hbase.filter_mono (ae_mono (Measure.restrict_mono hrD le_rfl)))
    have hbt : (∫ p in closedBall p0 r, H t p) = ∫ p in closedBall p0 r, J t p :=
      integral_congr_ae ((k9u t ht).filter_mono (ae_mono (Measure.restrict_mono hrD le_rfl)))
    change C.annulus.anI B modulus = A.annulus.anI B modulus +
      (∫ p in closedBall p0 r, H t p) - ∫ p in closedBall p0 r, old p at hBD
    rw [← hb0, hbt] at hBD
    linarith
  have hdiff : (∫ p in D, J t p - J 0 p) = ∫ p in closedBall p0 r, J t p - J 0 p := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet hrD
    intro p hpD
    have hnot : p ∉ tsupport phi := fun h =>
      (not_lt_of_ge hrl) ((lt_of_not_ge hpD.2).trans (hs h))
    simp only [J, U, Z, image_eq_zero_of_notMem_tsupport hnot,
      fderiv_of_notMem_tsupport ℝ hnot, zero_apply, smul_zero, add_zero, sub_self]
  rw [integral_sub (hJI t ht) (hJI 0 hzero),
    integral_sub ((hJI t ht).mono_set hrD) ((hJI 0 hzero).mono_set hrD)] at hdiff
  change (∫ p in D, J 0 p) ≤ ∫ p in D, J t p
  linarith
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.ah9
open Proofs.lT Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem uq0
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (B : amP (n := n) e (c0 ∘ A.arz) (c1 ∘ A.aBB))
    {K : Set aW} [DecidablePred (· ∈ K)] (hK : Qo K) (hKS : K ⊆ S)
    {u : aW → ℝ} {V : Fin 2 → aW → ℝ}
    (hu : MemLp u 2 (volume.restrict K))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict K))
    (alh : ∀ (phi : aW → ℝ), Qf ℝ 1 phi → ∀ i : Fin 2,
      (∫ p in K, phi p * V i p) +
        (∫ p in K, fderiv ℝ phi p (EuclideanSpace.single i 1) * u p) =
      (∫ p in K, phi p * A.azH i p) +
        (∫ p in K, fderiv ℝ phi p (EuclideanSpace.single i 1) * A.phase p))
    (auN : (fun p => R (e (B.map p))) =ᵐ[mu]
      fun p => lO (k * K.piecewise u A.phase p)) :
    ∃ C : ah9 (n := n) e R c0 c1 H0 H1 k D,
      C.arz = A.arz ∧ C.aBB = A.aBB ∧ C.annulus.map = B.map ∧
      ∀ i, C.annulus.column i = B.column i := by
  let U := K.piecewise u A.phase
  let W := fun i => K.piecewise (V i) (A.azH i)
  have hU : MemLp U 2 mu := eM4 hK hKS hu (Lp.memLp A.phase)
  have hW (i : Fin 2) : MemLp (W i) 2 mu :=
    eM4 hK hKS (hV i) (Lp.memLp (A.azH i))
  let phase := hU.toLp U
  let column := fun i => (hW i).toLp (W i)
  have zW : phase =ᵐ[mu] U := hU.coeFn_toLp
  have aPw (i : Fin 2) : column i =ᵐ[mu] W i := (hW i).coeFn_toLp
  have aqc (phi : aW → ℝ) (jw : Qf ℝ 1 phi) (i : Fin 2) :
      (∫ p in S, phi p * column i p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * phase p) =
      (∫ p in S, phi p * A.azH i p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * A.phase p) := by
    have hd := (jw.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := EuclideanSpace.single i 1))
    have h := oxV hK hKS A.phase u (A.azH i) (V i)
      phi (fun p => fderiv ℝ phi p (EuclideanSpace.single i 1))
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
    exact h
  let C : ah9 (n := n) e R c0 c1 H0 H1 k D := {
    A with
    annulus := B
    phase := phase
    azH := column
    cZU := fun i phi jw hc hs => by
      have h := aqc phi (jw.of_le (by simp)) i
      have hold := A.cZU i phi jw hc hs
      simp only [mul_comm] at h hold ⊢
      linarith
    cay := by
      filter_upwards [zW, auN] with p hp ho
      rw [hp]
      exact ho
    csK := fun phi hp => (aqc phi hp 1).trans (A.csK phi hp)
    czU := fun phi hp hs => (aqc phi hp 0).trans (A.czU phi hp hs) }
  exact ⟨C, rfl, rfl, rfl, fun _ => rfl⟩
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
open Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "S" => interior pJ
local notation "O" => bWu
local notation "T" => a4b
local notation "v" => eMS
local notation "ei" i => EuclideanSpace.single (i : Fin 2) (1 : ℝ)
def c95 (A : ah9 (n := n) e R c0 c1 H0 H1 k D) :
    aW → ℝ := cQt (A.phase ∘ T) A.phase
def d6z
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D) (i : Fin 2) :
    aW → ℝ := cQt
      (fun p => (if i = 0 then (1 : ℝ) else -1) * A.azH i (T p)) (A.azH i)
theorem ozp
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D) :
    MemLp A.c95 2 (volume.restrict O) ∧
      ∀ i, MemLp (A.d6z i) 2 (volume.restrict O) := by
  refine ⟨h7C
    ((Lp.memLp A.phase).comp_measurePreserving dPZ)
    (Lp.memLp A.phase), ?_⟩
  intro i
  exact h7C
    (((Lp.memLp (A.azH i)).comp_measurePreserving
      dPZ).const_mul _) (Lp.memLp (A.azH i))
private theorem ozq
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    {phi : aW → ℝ} (hp : Qf ℝ 1 phi)
    (ht : ∀ x, phi (g8 x 1) = 0)
    (hl : ∀ s, phi (g8 0 s) = 0)
    (hr : ∀ s, phi (g8 c9 s) = 0) (i : Fin 2) :
    (∫ p in S, phi p * A.azH i p) +
      (∫ p in S, fderiv ℝ phi p (ei i) * A.phase p) =
      if i = 1 then -(∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 0) * H0 (A.arz x)) else 0 := by
  fin_cases i
  · simpa [hr] using
      A.czU phi hp (fun s _ => by rw [hl, hr])
  · simpa [ht, integral_neg] using A.csK phi hp
theorem ura
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D) (i : Fin 2) :
    aaK i (A.d6z i) A.c95 O := by
  intro phi hps hc hs
  have hp : ContDiff ℝ 1 phi := hps.of_le (by simp)
  let azE := fun p => fderiv ℝ phi p (ei i)
  let psi := fun p => phi (p - v)
  have aad : Qf ℝ 1 psi := hp.comp (contDiff_id.sub contDiff_const)
  have hder (p : aW) : fderiv ℝ psi p (ei i) = azE (p - v) :=
    oxK hp v p (ei i)
  obtain ⟨htop, acR, hleft, hright⟩ := oxL hs
  have hpM : MemLp phi 2 (volume.restrict O) :=
    (hp.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  have hdM : MemLp azE 2 (volume.restrict O) :=
    (((hp.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)).mono_measure Measure.restrict_le_self
  have hF := (Lp.memLp A.phase).comp_measurePreserving
    dPZ
  have hW := ((Lp.memLp (A.azH i)).comp_measurePreserving
    dPZ).const_mul
      (if i = 0 then (1 : ℝ) else -1)
  have hbelow : (∫ p in S, psi p * ((if i = 0 then (1 : ℝ) else -1) * A.azH i (T p))) +
      (∫ p in S, azE (p - v) * A.phase (T p)) =
      if i = 1 then ∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 0) * H0 (A.arz x) else 0 := by
    have aCw := fey A.phase (A.azH i) aad i
    have jh : Qf ℝ 1 (psi ∘ T) :=
      aad.comp (eM1.of_le (by simp))
    have he := A.ozq jh
      (fun x => by simp only [Function.comp_apply, psi, cZX,
        feA, sub_self, zero_sub, acR])
      (fun s => by simp only [Function.comp_apply, psi, cZX,
        feA, hleft])
      (fun s => by simp only [Function.comp_apply, psi, cZX,
        feA, hright]) i
    simp only [smul_eq_mul, hder] at aCw
    rw [he] at aCw
    fin_cases i <;> simpa [Function.comp_apply, psi, cZX,
      feA] using aCw
  have hsum : (∫ p in O, phi p * A.d6z i p) +
      (∫ p in O, azE p * A.c95 p) = 0 := by
    have hcol := jvh hW (Lp.memLp (A.azH i)) hpM
    have hval := jvh hF (Lp.memLp A.phase) hdM
    simp only [smul_eq_mul, Function.comp_apply] at hcol hval
    rw [d6z, c95, hcol, hval]
    have habove := A.ozq hp htop hleft hright i
    dsimp only [Function.comp_apply] at *
    change (∫ p in S, phi p * A.azH i p) +
      (∫ p in S, psi p * ((if i = 0 then (1 : ℝ) else -1) * A.azH i (T p))) +
      ((∫ p in S, azE p * A.phase p) + ∫ p in S, azE (p - v) * A.phase (T p)) = 0
    dsimp only [azE] at hbelow ⊢
    by_cases hi : i = 1
    · rw [if_pos hi] at habove hbelow
      linarith
    · rw [if_neg hi] at habove hbelow
      linarith
  change (∫ p in O, A.c95 p * azE p) =
    -(∫ p in O, A.d6z i p * phi p)
  simp only [mul_comm] at hsum ⊢
  linarith
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff
namespace PoincareMT.ah9
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem uqS
    (A C : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (hC0 : C.arz = A.arz) (hC1 : C.aBB = A.aBB)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B) (hei : IsEmbedding e)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound) (hpos : ∀ q v, 0 ≤ B q v v)
    {r : ℝ} (hr : 0 < r)
    (ai4 : A.annulus.anI B r ≤ C.annulus.anI B r)
    {K : Set aW} (hK : Qo K) (hKS : K ⊆ S)
    (f : aW → M) (hf : AEStronglyMeasurable f (volume.restrict K))
    (V : Fin 2 → aW → E) (hV : ∀ i, MemLp (V i) 2 (volume.restrict K))
    (hmap : C.annulus.map = K.piecewise f A.annulus.map)
    (hcol : ∀ i, (C.annulus.column i : aW → E) =ᵐ[mu]
      K.piecewise (V i) (A.annulus.column i)) :
    (∫ p in K, (B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) +
      B (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)) / 2) ≤
      (max r r⁻¹) ^ 2 *
        ∫ p in K, (B (f p) (V 0 p) (V 0 p) + B (f p) (V 1 p) (V 1 p)) / 2 := by
  let W : amP (n := n) e (c0 ∘ A.arz) (c1 ∘ A.aBB) := {
    C.annulus with
    boundary := fun phi hp => by simpa only [hC0, hC1] using C.annulus.boundary phi hp }
  have hE := ouI B hB hei hb r A.annulus W hK hKS
    f hf V hV hmap hcol
  have hlocal : (∫ p in K, (r * B (A.annulus.map p)
        (A.annulus.column 0 p) (A.annulus.column 0 p) +
        r⁻¹ * B (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)) / 2) ≤
      ∫ p in K, (r * B (f p) (V 0 p) (V 0 p) + r⁻¹ * B (f p) (V 1 p) (V 1 p)) / 2 := by
    change C.annulus.anI B r = _ at hE
    linarith
  have hD : 0 ≤ max r r⁻¹ := hr.le.trans (le_max_left _ _)
  have hold := (jux
    ((A.annulus.czS B hB hei hb 0).mono_set hKS)
    ((A.annulus.czS B hB hei hb 1).mono_set hKS)
    (Eventually.of_forall fun p => hpos (A.annulus.map p) (A.annulus.column 0 p))
    (Eventually.of_forall fun p => hpos (A.annulus.map p) (A.annulus.column 1 p)) hr).1
  have hnew := (jux
    (feh B hB hb f hf (V 0) (hV 0))
    (feh B hB hb f hf (V 1) (hV 1))
    (Eventually.of_forall fun p => hpos (f p) (V 0 p))
    (Eventually.of_forall fun p => hpos (f p) (V 1 p)) hr).2
  exact (hold.trans (mul_le_mul_of_nonneg_left hlocal hD)).trans
    ((mul_le_mul_of_nonneg_left hnew hD).trans_eq (by ring))
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology ContDiff ENNReal Manifold
namespace PoincareMT.ah9
open Poincare.Analysis.Sobolev.bgM Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem uqV
    (e : M → E) (he : Qn (𝓡 n) (𝓡 m) 1 e) (hei : IsClosedEmbedding e)
    (yA : q6.aKE (n := n) e)
    (R : E →L[ℝ] aW) (c0 c1 : ℝ → M) (hc0 : Qc c0) (hc1 : Qc c1)
    (H0 H1 : ℝ ≃o ℝ) {frequency D : ℝ} (hf : frequency ≠ 0)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + D)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + D)
    (A : ℕ → ah9 (n := n) e R c0 c1 H0 H1 frequency D)
    {C : ℝ} (hC : ∀ j i, ‖(A j).annulus.column i‖ ^ 2 ≤ C) :
    ∃ (s : ℕ → ℕ) (L : ah9 (n := n) e R c0 c1 H0 H1 frequency D),
      StrictMono s ∧
      Tendsto (fun j => (A (s j)).annulus.value) atTop (𝓝 L.annulus.value) ∧
      (∀ i, aLL (fun j => (A (s j)).annulus.column i) (L.annulus.column i)) ∧
      (∀ᵐ p ∂mu, Tendsto (fun j => (A (s j)).annulus.map p) atTop (𝓝 (L.annulus.map p))) ∧
      aLL (fun j => (A (s j)).phase) L.phase ∧
      (∀ i, aLL (fun j => (A (s j)).azH i) (L.azH i)) ∧
      (∀ᵐ p ∂mu, Tendsto (fun j => (A (s j)).phase p) atTop (𝓝 (L.phase p))) ∧
      (∀ x, Tendsto (fun j => (A (s j)).arz x) atTop (𝓝 (L.arz x))) ∧
      (∀ x, Tendsto (fun j => (A (s j)).aBB x) atTop (𝓝 (L.aBB x))) ∧
      Tendsto (fun j => (A (s j)).offset) atTop (𝓝 L.offset) := by
  classical
  let b0 := fun j x => H0 ((A j).arz x)
  let b1 := fun j x => H1 ((A j).aBB x) + (A j).offset
  let B0 := max |H0 0| |H0 c9|
  let B1 := max |H1 0| |H1 c9|
  let ozl := (‖R‖ ^ 2 / frequency ^ 2) * C
  have aC5 (H : ℝ ≃o ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) c9) :
      |H x| ≤ max |H 0| |H c9| := by
    have hlo := H.monotone hx.1
    have hhi := H.monotone hx.2
    have ha := abs_le.mp (le_max_left |H 0| |H c9|)
    have hb := abs_le.mp (le_max_right |H 0| |H c9|)
    rw [abs_le]
    constructor <;> linarith
  have hb0 (j : ℕ) : |b0 j 0| ≤ B0 := aC5 H0 (A j).d6p
  have hp0 (j : ℕ) (x : ℝ) : b0 j (x + c9) = b0 j x + D := by
    dsimp only [b0]
    rw [(A j).cQr, hH0]
  have hp1 (j : ℕ) (x : ℝ) : b1 j (x + c9) = b1 j x + D := by
    dsimp only [b1]
    rw [(A j).cQs, hH1]
    ring
  have hm0 (j : ℕ) : Monotone (b0 j) := H0.monotone.comp (A j).c9X
  have hm1 (j : ℕ) : Monotone (b1 j) :=
    (H1.monotone.comp (A j).c9Y).add_const _
  have ozm (j : ℕ) (i : Fin 2) : (∫ p in S, ((A j).azH i p) ^ 2) ≤ ozl :=
    ((A j).annulus.ovM R hf (Lp.memLp (A j).phase)
      (fun i => Lp.memLp ((A j).azH i)) (A j).cZU (A j).cay i).trans
      (mul_le_mul_of_nonneg_left (hC j i) (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  obtain ⟨s0, U, W, l0, l1, hs0, hU, hW, ha, hw, hl0, eNa, hl1, eNb,
      k9x, uq3, -, ht0, ht1, ajN, alh⟩ :=
    uq4
      (fun j => (A j).phase) (fun j i => (A j).azH i) b0 b1
      (fun j => Lp.memLp (A j).phase) (fun j i => Lp.memLp ((A j).azH i))
      (fun j => (A j).cZU) hm0 hm1 hp0 hp1 hb0 ozm
      (fun j => (A j).czU) (fun j => (A j).csK)
  simp only [Lp.toLp_coeFn] at hU hW
  let k9y := B0 + |D| + (volume.real S + ozl) / (2 * c9) + B1
  have k9z (j : ℕ) : (A j).offset ∈ Icc (-k9y) k9y := by
    have j4 := ozn (A j).phase ((A j).azH 1)
      (b0 j) (b1 j) (Lp.memLp ((A j).azH 1)) (hm0 j) (hm1 j)
      (hp0 j) (hp1 j) (hb0 j) (ozm j 1) (A j).csK
    apply abs_le.mp
    calc
      |(A j).offset| = |b1 j 0 - H1 ((A j).aBB 0)| := by simp only [b1, add_sub_cancel_left]
      _ ≤ |b1 j 0| + |H1 ((A j).aBB 0)| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (b1 j 0) 0 (H1 ((A j).aBB 0))
      _ ≤ k9y := add_le_add j4 (aC5 H1 (A j).d6q)
  obtain ⟨delta, -, s1, hs1, hdelta⟩ := isCompact_Icc.tendsto_subseq (fun j => k9z (s0 j))
  let t := s0 ∘ s1
  let aie := fun x => H0.symm (l0 x)
  let ajd := fun x => H1.symm (l1 x - delta)
  have fKv (x : ℝ) : H0 (aie x) = l0 x := H0.apply_symm_apply _
  have fKw (x : ℝ) : H1 (ajd x) + delta = l1 x := by
    rw [H1.apply_symm_apply]
    exact sub_add_cancel _ _
  have clw (x : ℝ) : Tendsto (fun j => (A (t j)).arz x) atTop (𝓝 (aie x)) := by
    have hh := (H0.symm.continuous.tendsto (l0 x)).comp ((ht0 x).comp hs1.tendsto_atTop)
    simpa only [Function.comp_def, b0, OrderIso.symm_apply_apply, t, aie] using hh
  have cP1 (x : ℝ) : Tendsto (fun j => (A (t j)).aBB x) atTop (𝓝 (ajd x)) := by
    have hh := (H1.symm.continuous.tendsto (l1 x - delta)).comp
      (((ht1 x).comp hs1.tendsto_atTop).sub hdelta)
    simpa only [Function.comp_def, b1, add_sub_cancel_right, OrderIso.symm_apply_apply,
      t, ajd] using hh
  have uq5 : Monotone aie := H0.symm.monotone.comp hl0
  have uq6 : Monotone ajd := H1.symm.monotone.comp
    (fun _ _ h => sub_le_sub_right (hl1 h) delta)
  have bO1 (x : ℝ) : aie (x + c9) = aie x + c9 := by
    apply H0.injective
    rw [fKv, hH0, fKv, k9x]
  have bLF (x : ℝ) : ajd (x + c9) = ajd x + c9 := by
    apply H1.injective
    have h0 := fKw x
    have h1 := fKw (x + c9)
    rw [hH1, uq3] at *
    linarith
  have bz3 : aie 0 ∈ Icc (0 : ℝ) c9 :=
    isClosed_Icc.mem_of_tendsto (clw 0)
      (Eventually.of_forall fun j => (A (t j)).d6p)
  have eMP : ajd 0 ∈ Icc (0 : ℝ) c9 :=
    isClosed_Icc.mem_of_tendsto (cP1 0)
      (Eventually.of_forall fun j => (A (t j)).d6q)
  have agL : lO (frequency * delta) = lO 0 := by
    have hh := (aDi.continuous.tendsto (frequency * delta)).comp
      (tendsto_const_nhds.mul hdelta)
    have hh' : Tendsto (fun _ : ℕ => lO 0) atTop
        (𝓝 (lO (frequency * delta))) := by
      simpa only [Function.comp_def, (A _).dPR] using hh
    exact tendsto_nhds_unique hh' tendsto_const_nhds
  obtain ⟨s2, Q, hs2, dOR, k9j, b5A⟩ :=
    M64.uq7 e he hei yA
      (fun j => hc0.comp ((A (t j)).cQq hH0 hH1).1)
      (fun j => hc1.comp ((A (t j)).cQq hH0 hH1).2)
      (Eventually.of_forall fun x => (hc0.tendsto (aie x)).comp (clw x))
      (Eventually.of_forall fun x => (hc1.tendsto (ajd x)).comp (cP1 x))
      (fun j => (A (t j)).annulus) (fun j i => hC (t j) i)
  let s := t ∘ s2
  have uq8 : aLL (fun j => (A (s j)).phase) U :=
    fun L => ((hU L).comp hs1.tendsto_atTop).comp hs2.tendsto_atTop
  have uq9 (i : Fin 2) : aLL (fun j => (A (s j)).azH i) (W i) :=
    fun L => ((hW i L).comp hs1.tendsto_atTop).comp hs2.tendsto_atTop
  have ozo : ∀ᵐ p ∂mu, Tendsto (fun j => (A (s j)).phase p) atTop (𝓝 (U p)) := by
    filter_upwards [ha] with p hp
    exact (hp.comp hs1.tendsto_atTop).comp hs2.tendsto_atTop
  have auN : (fun p => R (e (Q.map p))) =ᵐ[mu] fun p => lO (frequency * U p) := by
    have hall : ∀ᵐ p ∂mu, ∀ j, R (e ((A (s j)).annulus.map p)) =
        lO (frequency * (A (s j)).phase p) :=
      ae_all_iff.mpr fun j => (A (s j)).cay
    filter_upwards [b5A, ozo, hall] with p hpQ hpU gkC
    have hleft := ((R.continuous.comp he.continuous).tendsto (Q.map p)).comp hpQ
    have hright := (aDi.continuous.tendsto (frequency * U p)).comp
      (tendsto_const_nhds.mul hpU)
    have bN6 : Tendsto (fun j => R (e ((A (s j)).annulus.map p))) atTop
        (𝓝 (lO (frequency * U p))) := by
      simpa only [Function.comp_def, gkC] using hright
    exact tendsto_nhds_unique hleft bN6
  let L : ah9 (n := n) e R c0 c1 H0 H1 frequency D := {
    arz := aie
    aBB := ajd
    c9X := uq5
    c9Y := uq6
    cQr := bO1
    cQs := bLF
    d6p := bz3
    d6q := eMP
    annulus := Q
    phase := U
    azH := W
    cZU := hw
    cay := auN
    offset := delta
    dPR := agL
    csK := fun phi jw => by
      simpa only [fKv, fKw] using alh phi jw
    czU := ajN }
  exact ⟨s, L, (hs0.comp hs1).comp hs2, dOR, k9j, b5A, uq8, uq9, ozo,
    (fun x => (clw x).comp hs2.tendsto_atTop),
    (fun x => (cP1 x).comp hs2.tendsto_atTop), hdelta.comp hs2.tendsto_atTop⟩
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff Manifold
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "nu" => volume.restrict (Icc (0 : ℝ) c9)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
local instance : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
  ((measure_mono interior_subset).trans_lt aR3.measure_lt_top).ne
variable {m : ℕ}
theorem ue6
    {f d : aW → Qa ℝ (Fin m)}
    {b0 b1 : ℝ → Qa ℝ (Fin m)}
    (hf : Integrable f mu) (hd2 : MemLp d 2 mu)
    (hfs : Qj ℝ 1 f S)
    (b4M : d =ᵐ[mu] (fun p => fderiv ℝ f p e1))
    (k7n : ∀ᵐ x ∂nu, (∫ s in Icc (0 : ℝ) 1,
      f (g8 x s) + (s - 1) • d (g8 x s)) = b0 x)
    (k7o : ∀ᵐ x ∂nu, (∫ s in Icc (0 : ℝ) 1,
      f (g8 x s) + s • d (g8 x s)) = b1 x) :
    ∀ᵐ x ∂nu, ∀ s ∈ Ioo (0 : ℝ) 1,
      f (g8 x s) - b0 x = ∫ t in (0 : ℝ)..s, d (g8 x t) ∧
      b1 x - f (g8 x s) = ∫ t in s..(1 : ℝ), d (g8 x t) := by
  have hu : Integrable f mu := hf
  have hd : Integrable d mu := hd2.integrable (by norm_num)
  have h6Q := bO0.integrable_comp_of_integrable hd
  have juy := bO0.integrable_comp_of_integrable
    (hu.add (gt8 hd (by fun_prop :
      Qc (fun p : aW => (p 1 - 1 : ℝ)))))
  have gt9 := bO0.integrable_comp_of_integrable
    (hu.add (gt8 hd (by fun_prop :
      Qc (fun p : aW => (p 1 : ℝ)))))
  have jU (j : Fin m) : ∀ᵐ x ∂nu, ∀ s ∈ Ioo (0 : ℝ) 1,
      (EuclideanSpace.proj (𝕜 := ℝ) j) (f (g8 x s)) -
          (EuclideanSpace.proj (𝕜 := ℝ) j) (b0 x) =
            ∫ t in (0 : ℝ)..s,
              (EuclideanSpace.proj (𝕜 := ℝ) j) (d (g8 x t)) ∧
      (EuclideanSpace.proj (𝕜 := ℝ) j) (b1 x) -
          (EuclideanSpace.proj (𝕜 := ℝ) j) (f (g8 x s)) =
            ∫ t in s..(1 : ℝ),
              (EuclideanSpace.proj (𝕜 := ℝ) j) (d (g8 x t)) := by
    let P := EuclideanSpace.proj (𝕜 := ℝ) j
    have hf' : Integrable (fun p => P (f p)) mu := P.integrable_comp hf
    have hd2' : MemLp (fun p => P (d p)) 2 mu := P.comp_memLp' hd2
    have hfs' : Qj ℝ 1 (fun p => P (f p)) S :=
      P.contDiff.comp_contDiffOn hfs
    have ue7 : (fun p => P (d p)) =ᵐ[mu]
        (fun p => fderiv ℝ (fun q => P (f q)) p e1) := by
      filter_upwards [b4M, ae_restrict_mem isOpen_interior.measurableSet] with p hp hpS
      have hfd := fderiv_comp p P.differentiableAt
        ((hfs.contDiffAt (isOpen_interior.mem_nhds hpS)).differentiableAt (by simp))
      rw [P.fderiv] at hfd
      exact (congrArg P hp).trans (congrArg (fun L => L e1) hfd).symm
    have k7p : ∀ᵐ x ∂nu, (∫ s in Icc (0 : ℝ) 1,
        P (f (g8 x s)) + (s - 1) * P (d (g8 x s))) = P (b0 x) := by
      filter_upwards [k7n, juy.prod_right_ae] with x hx hxi
      change IntegrableOn (fun s => f (g8 x s) +
        (s - 1) • d (g8 x s)) (Icc (0 : ℝ) 1) volume at hxi
      have hxj := congrArg P hx
      calc
        _ = ∫ s in Icc (0 : ℝ) 1,
            P (f (g8 x s) + (s - 1) • d (g8 x s)) := by
          apply integral_congr_ae
          exact Eventually.of_forall fun s => by simp [smul_eq_mul]
        _ = P (∫ s in Icc (0 : ℝ) 1,
            f (g8 x s) + (s - 1) • d (g8 x s)) :=
          P.integral_comp_comm hxi
        _ = P (b0 x) := hxj
    have k7q : ∀ᵐ x ∂nu, (∫ s in Icc (0 : ℝ) 1,
        P (f (g8 x s)) + s * P (d (g8 x s))) = P (b1 x) := by
      filter_upwards [k7o, gt9.prod_right_ae] with x hx hxi
      change IntegrableOn (fun s => f (g8 x s) +
        s • d (g8 x s)) (Icc (0 : ℝ) 1) volume at hxi
      have hxj := congrArg P hx
      calc
        _ = ∫ s in Icc (0 : ℝ) 1,
            P (f (g8 x s) + s • d (g8 x s)) := by
          apply integral_congr_ae
          exact Eventually.of_forall fun s => by simp [smul_eq_mul]
        _ = P (∫ s in Icc (0 : ℝ) 1,
            f (g8 x s) + s • d (g8 x s)) :=
          P.integral_comp_comm hxi
        _ = P (b1 x) := hxj
    exact ue8 hf' hd2' hfs' ue7
      k7p k7q
  filter_upwards [ae_all_iff.mpr jU, h6Q.prod_right_ae] with x hx hdx
  change IntegrableOn (fun t => d (g8 x t)) (Icc (0 : ℝ) 1) volume at hdx
  have hdxI : IntervalIntegrable (fun t => d (g8 x t)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hdx
  intro s hs
  constructor
  · apply PiLp.ext
    intro j
    let P := EuclideanSpace.proj (𝕜 := ℝ) j
    have ue9 : IntervalIntegrable (fun t => d (g8 x t)) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1.le).mpr
        (hdx.mono_set (Icc_subset_Icc le_rfl hs.2.le))
    change P (f (g8 x s)) - P (b0 x) =
      P (∫ t in (0 : ℝ)..s, d (g8 x t))
    rw [← P.intervalIntegral_comp_comm ue9]
    exact (hx j s hs).1
  · apply PiLp.ext
    intro j
    let P := EuclideanSpace.proj (𝕜 := ℝ) j
    have ufa : IntervalIntegrable (fun t => d (g8 x t)) volume s 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2.le).mpr
        (hdx.mono_set (Icc_subset_Icc hs.1.le le_rfl))
    change P (b1 x) - P (f (g8 x s)) =
      P (∫ t in s..(1 : ℝ), d (g8 x t))
    rw [← P.intervalIntegral_comp_comm ufa]
    exact (hx j s hs).2
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW}
  {c0 c1 : ℝ → M} {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
open Poincare.Analysis.Sobolev.Weak
theorem ah9.k7r
    (L : ah9 (n := n) e R
      c0 c1 H0 H1 k D)
    (he : Qn (𝓡 n) (𝓡 m) 1 e)
    (hA : Qg (𝓡 2) (𝓡 n) 1 L.annulus.map S)
    (h0 : Integrable (e ∘ (c0 ∘ L.arz)) nu)
    (h1 : Integrable (e ∘ (c1 ∘ L.aBB)) nu) :
    ∀ᵐ x ∂nu, ∀ s ∈ Ioo (0 : ℝ) 1,
      e (L.annulus.map (g8 x s)) - e (c0 (L.arz x)) =
        ∫ t in (0 : ℝ)..s, (L.annulus.column 1) (g8 x t) ∧
      e (c1 (L.aBB x)) - e (L.annulus.map (g8 x s)) =
        ∫ t in s..(1 : ℝ), (L.annulus.column 1) (g8 x t) := by
  have hf : Integrable (fun p => e (L.annulus.map p)) mu :=
    L.annulus.a5r.integrable (by norm_num)
  have hd2 : MemLp (L.annulus.column 1) 2 mu := Lp.memLp _
  have hfs : Qj ℝ 1 (fun p => e (L.annulus.map p)) S := by
    intro p hp
    exact (contMDiffAt_iff_contDiffAt.mp ((he _).comp p
      (hA.contMDiffAt (isOpen_interior.mem_nhds hp)))).contDiffWithinAt
  have b4M : (L.annulus.column 1 : aW → Qa ℝ (Fin m)) =ᵐ[mu]
      (fun p => fderiv ℝ (fun q => e (L.annulus.map q)) p e1) := by
    simpa only [Function.comp_def] using
      (L.annulus.h6R he hA 1)
  have havg := L.annulus.ue5 h0 h1
  exact ue6 hf hd2 hfs b4M
    (havg.mono fun x hx => by simpa only [Function.comp_def] using hx.1)
    (havg.mono fun x hx => by simpa only [Function.comp_def] using hx.2)
theorem k7s
    {f d : aW → Qa ℝ (Fin m)}
    {b0 b1 : ℝ → Qa ℝ (Fin m)}
    (hd2 : MemLp d 2 mu)
    (hpoint : ∀ᵐ x ∂nu, ∀ s ∈ Ioo (0 : ℝ) 1,
      f (g8 x s) - b0 x = ∫ t in (0 : ℝ)..s, d (g8 x t) ∧
      b1 x - f (g8 x s) = ∫ t in s..(1 : ℝ), d (g8 x t)) :
    ∀ s ∈ Ioo (0 : ℝ) 1,
      (MemLp (fun x => f (g8 x s) - b0 x) 2 nu ∧
      (∫ x in Icc (0 : ℝ) c9,
          ‖f (g8 x s) - b0 x‖ ^ 2) ≤
        s * ∫ p in S, ‖d p‖ ^ 2) ∧
      (MemLp (fun x => f (g8 x s) - b1 x) 2 nu ∧
      (∫ x in Icc (0 : ℝ) c9,
          ‖f (g8 x s) - b1 x‖ ^ 2) ≤
        (1 - s) * ∫ p in S, ‖d p‖ ^ 2) := by
  have k7t : Integrable (fun p => ‖d p‖ ^ 2) mu :=
    hd2.norm.integrable_sq
  have h6Q := bO0.integrable_comp_of_integrable
    (hd2.integrable (by norm_num))
  have ouO := bO0.integrable_comp_of_integrable k7t
  have kL : Integrable (fun x => ∫ t in Icc (0 : ℝ) 1,
      ‖d (g8 x t)‖ ^ 2) nu := by
    have h := ouO.integral_prod_left
    change Integrable (fun x => ∫ t in Icc (0 : ℝ) 1,
      ‖d (g8 x t)‖ ^ 2) nu at h
    exact h
  have ufb (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (x : ℝ)
      (hxd : IntegrableOn (fun t => d (g8 x t))
        (Icc (0 : ℝ) 1) volume)
      (eMM : IntegrableOn (fun t => ‖d (g8 x t)‖ ^ 2)
        (Icc (0 : ℝ) 1) volume) :
      ‖∫ t in (0 : ℝ)..s, d (g8 x t)‖ ^ 2 ≤
        s * ∫ t in Icc (0 : ℝ) 1, ‖d (g8 x t)‖ ^ 2 := by
    have k7u : MemLp (fun t => d (g8 x t)) 2
        (volume.restrict (Icc (0 : ℝ) 1)) :=
      (memLp_two_iff_integrable_sq_norm hxd.aestronglyMeasurable).mpr eMM
    have hmem : MemLp (fun t => d (g8 x t)) 2
        (volume.restrict (Ioc (0 : ℝ) s)) :=
      k7u.mono_measure (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2.le)) le_rfl)
    have hcs := agK.dPO
      (f := fun _ : ℝ => (1 : ℝ))
      (g := fun t => ‖d (g8 x t)‖)
      (memLp_const 1) hmem.norm
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hs.1.le
      (f := fun t => d (g8 x t))
    have k7v : ‖∫ t in Ioc (0 : ℝ) s, d (g8 x t)‖ ≤
        ∫ t in Ioc (0 : ℝ) s, ‖d (g8 x t)‖ := by
      simpa only [intervalIntegral.integral_of_le hs.1.le] using hnorm
    have a3U : ‖∫ t in (0 : ℝ)..s, d (g8 x t)‖ ≤
        ∫ t in Ioc (0 : ℝ) s, ‖d (g8 x t)‖ := by
      calc
        _ = ‖∫ t in Ioc (0 : ℝ) s, d (g8 x t)‖ := by
          rw [intervalIntegral.integral_of_le hs.1.le]
        _ ≤ _ := k7v
    have hmono : (∫ t in Ioc (0 : ℝ) s,
        ‖d (g8 x t)‖ ^ 2) ≤
        ∫ t in Icc (0 : ℝ) 1, ‖d (g8 x t)‖ ^ 2 := by
      exact setIntegral_mono_set eMM (Eventually.of_forall (fun _ => sq_nonneg _))
        (ae_of_all volume (fun t ht => (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc le_rfl hs.2.le)) ht))
    have hcs' : (∫ t in Ioc (0 : ℝ) s,
        ‖d (g8 x t)‖) ^ 2 ≤
        s * ∫ t in Ioc (0 : ℝ) s, ‖d (g8 x t)‖ ^ 2 := by
      simpa [MeasureTheory.integral_const, hs.1.le] using hcs
    have a3U : ‖∫ t in (0 : ℝ)..s, d (g8 x t)‖ ^ 2 ≤
        (∫ t in Ioc (0 : ℝ) s, ‖d (g8 x t)‖) ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg _) (integral_nonneg (fun _ => norm_nonneg _))).mpr a3U
    exact a3U.trans (hcs'.trans (mul_le_mul_of_nonneg_left hmono hs.1.le))
  have ufc (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (x : ℝ)
      (hxd : IntegrableOn (fun t => d (g8 x t))
        (Icc (0 : ℝ) 1) volume)
      (eMM : IntegrableOn (fun t => ‖d (g8 x t)‖ ^ 2)
        (Icc (0 : ℝ) 1) volume) :
      ‖∫ t in s..(1 : ℝ), d (g8 x t)‖ ^ 2 ≤
        (1 - s) * ∫ t in Icc (0 : ℝ) 1, ‖d (g8 x t)‖ ^ 2 := by
    have k7u : MemLp (fun t => d (g8 x t)) 2
        (volume.restrict (Icc (0 : ℝ) 1)) :=
      (memLp_two_iff_integrable_sq_norm hxd.aestronglyMeasurable).mpr eMM
    have hmem : MemLp (fun t => d (g8 x t)) 2
        (volume.restrict (Ioc s (1 : ℝ))) :=
      k7u.mono_measure (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1.le le_rfl)) le_rfl)
    have hcs := agK.dPO
      (f := fun _ : ℝ => (1 : ℝ))
      (g := fun t => ‖d (g8 x t)‖)
      (memLp_const 1) hmem.norm
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hs.2.le
      (f := fun t => d (g8 x t))
    have k7v : ‖∫ t in Ioc s (1 : ℝ), d (g8 x t)‖ ≤
        ∫ t in Ioc s (1 : ℝ), ‖d (g8 x t)‖ := by
      simpa only [intervalIntegral.integral_of_le hs.2.le] using hnorm
    have a3U : ‖∫ t in s..(1 : ℝ), d (g8 x t)‖ ≤
        ∫ t in Ioc s (1 : ℝ), ‖d (g8 x t)‖ := by
      calc
        _ = ‖∫ t in Ioc s (1 : ℝ), d (g8 x t)‖ := by
          rw [intervalIntegral.integral_of_le hs.2.le]
        _ ≤ _ := k7v
    have hmono : (∫ t in Ioc s (1 : ℝ),
        ‖d (g8 x t)‖ ^ 2) ≤
        ∫ t in Icc (0 : ℝ) 1, ‖d (g8 x t)‖ ^ 2 := by
      exact setIntegral_mono_set eMM (Eventually.of_forall (fun _ => sq_nonneg _))
        (ae_of_all volume (fun t ht => (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc hs.1.le le_rfl)) ht))
    have hcs' : (∫ t in Ioc s (1 : ℝ),
        ‖d (g8 x t)‖) ^ 2 ≤
        (1 - s) * ∫ t in Ioc s (1 : ℝ), ‖d (g8 x t)‖ ^ 2 := by
      simpa [MeasureTheory.integral_const, hs.2.le] using hcs
    have a3U : ‖∫ t in s..(1 : ℝ), d (g8 x t)‖ ^ 2 ≤
        (∫ t in Ioc s (1 : ℝ), ‖d (g8 x t)‖) ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg _) (integral_nonneg (fun _ => norm_nonneg _))).mpr a3U
    exact a3U.trans (hcs'.trans (mul_le_mul_of_nonneg_left hmono
      (sub_nonneg.mpr hs.2.le)))
  intro s hs
  have hleft : (∫ x in Icc (0 : ℝ) c9,
      ‖f (g8 x s) - b0 x‖ ^ 2) =
      ∫ x in Icc (0 : ℝ) c9,
        ‖∫ t in (0 : ℝ)..s, d (g8 x t)‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hpoint] with x hx
    rw [(hx s hs).1]
  have hright : (∫ x in Icc (0 : ℝ) c9,
      ‖f (g8 x s) - b1 x‖ ^ 2) =
      ∫ x in Icc (0 : ℝ) c9,
        ‖∫ t in s..(1 : ℝ), d (g8 x t)‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hpoint] with x hx
    have heq := (hx s hs).2
    have heq' : f (g8 x s) - b1 x =
        -∫ t in s..(1 : ℝ), d (g8 x t) := by
      calc
        _ = -(b1 x - f (g8 x s)) := by abel
        _ = -∫ t in s..(1 : ℝ), d (g8 x t) := by rw [heq]
    rw [heq', norm_neg]
  have hxi : ∀ᵐ x ∂nu, IntegrableOn (fun t => d (g8 x t))
      (Icc (0 : ℝ) 1) volume := by
    simpa only [Function.comp_apply, IntegrableOn] using h6Q.prod_right_ae
  have ouP : ∀ᵐ x ∂nu, IntegrableOn (fun t => ‖d (g8 x t)‖ ^ 2)
      (Icc (0 : ℝ) 1) volume := by
    simpa only [Function.comp_apply, IntegrableOn] using ouO.prod_right_ae
  constructor
  · have ufe : Integrable (d ∘ fun q => g8 q.1 q.2)
        ((volume.restrict (Icc (0 : ℝ) c9)).prod
          (volume.restrict (Ioc (0 : ℝ) s))) :=
      h6Q.mono_measure (Measure.prod_mono le_rfl
        (Measure.restrict_mono (μ := volume) (s := Ioc (0 : ℝ) s)
          (s' := Icc (0 : ℝ) 1)
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2.le)) le_rfl))
    have ouQ : Integrable (fun x => ∫ t in Ioc (0 : ℝ) s,
        d (g8 x t)) nu := by
      have h := ufe.integral_prod_left
      change Integrable (fun x => ∫ t in Ioc (0 : ℝ) s,
        d (g8 x t)) nu at h
      exact h
    have aYE : ∀ᵐ x ∂nu,
        ‖∫ t in Ioc (0 : ℝ) s, d (g8 x t)‖ ^ 2 ≤
          s * ∫ t in Icc (0 : ℝ) 1, ‖d (g8 x t)‖ ^ 2 := by
      filter_upwards [hxi, ouP] with x hxd eMM
      rw [← intervalIntegral.integral_of_le hs.1.le]
      exact ufb s hs x hxd eMM
    have ouR : Integrable (fun x =>
        ‖∫ t in Ioc (0 : ℝ) s, d (g8 x t)‖ ^ 2) nu := by
      have hG := kL.const_mul s
      apply hG.mono'
      · have hm := ouQ.aestronglyMeasurable.norm.pow 2
        convert hm using 1
        ext x
        simp
      · filter_upwards [aYE] with x hx
        simpa only [Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg (‖∫ t in Ioc (0 : ℝ) s,
            d (g8 x t)‖))] using hx
    have hmono := integral_mono_ae ouR (kL.const_mul s) aYE
    have uff := (memLp_two_iff_integrable_sq_norm
      ouQ.aestronglyMeasurable).mpr ouR
    have htrace : (fun x => ∫ t in Ioc (0 : ℝ) s, d (g8 x t)) =ᵐ[nu]
        (fun x => f (g8 x s) - b0 x) := by
      filter_upwards [hpoint] with x hx
      simpa only [intervalIntegral.integral_of_le hs.1.le] using (hx s hs).1.symm
    refine ⟨MemLp.ae_eq htrace uff, ?_⟩
    rw [hleft]
    simp only [intervalIntegral.integral_of_le hs.1.le]
    calc
      _ ≤ ∫ x in Icc (0 : ℝ) c9,
          s * ∫ t in Icc (0 : ℝ) 1, ‖d (g8 x t)‖ ^ 2 := hmono
      _ = s * ∫ x in Icc (0 : ℝ) c9,
          ∫ t in Icc (0 : ℝ) 1, ‖d (g8 x t)‖ ^ 2 :=
        integral_const_mul _ _
      _ = s * ∫ p in S, ‖d p‖ ^ 2 := by
        rw [fej _ k7t]
  · have ufg : Integrable (d ∘ fun q => g8 q.1 q.2)
        ((volume.restrict (Icc (0 : ℝ) c9)).prod
          (volume.restrict (Ioc s (1 : ℝ)))) :=
      h6Q.mono_measure (Measure.prod_mono le_rfl
        (Measure.restrict_mono (μ := volume) (s := Ioc s (1 : ℝ))
          (s' := Icc (0 : ℝ) 1)
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1.le le_rfl)) le_rfl))
    have ouS : Integrable (fun x => ∫ t in Ioc s (1 : ℝ),
        d (g8 x t)) nu := by
      have h := ufg.integral_prod_left
      change Integrable (fun x => ∫ t in Ioc s (1 : ℝ),
        d (g8 x t)) nu at h
      exact h
    have bIo : ∀ᵐ x ∂nu,
        ‖∫ t in Ioc s (1 : ℝ), d (g8 x t)‖ ^ 2 ≤
          (1 - s) * ∫ t in Icc (0 : ℝ) 1, ‖d (g8 x t)‖ ^ 2 := by
      filter_upwards [hxi, ouP] with x hxd eMM
      rw [← intervalIntegral.integral_of_le hs.2.le]
      exact ufc s hs x hxd eMM
    have ouT : Integrable (fun x =>
        ‖∫ t in Ioc s (1 : ℝ), d (g8 x t)‖ ^ 2) nu := by
      have hG := kL.const_mul (1 - s)
      apply hG.mono'
      · have hm := ouS.aestronglyMeasurable.norm.pow 2
        convert hm using 1
        ext x
        simp
      · filter_upwards [bIo] with x hx
        simpa only [Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg (‖∫ t in Ioc s (1 : ℝ),
            d (g8 x t)‖))] using hx
    have hmono := integral_mono_ae ouT (kL.const_mul (1 - s)) bIo
    have ufh := (memLp_two_iff_integrable_sq_norm
      ouS.aestronglyMeasurable).mpr ouT
    have htrace : (fun x => -(∫ t in Ioc s (1 : ℝ), d (g8 x t))) =ᵐ[nu]
        (fun x => f (g8 x s) - b1 x) := by
      filter_upwards [hpoint] with x hx
      rw [← intervalIntegral.integral_of_le hs.2.le, ← (hx s hs).2]
      abel
    refine ⟨MemLp.ae_eq htrace ufh.neg, ?_⟩
    rw [hright]
    simp only [intervalIntegral.integral_of_le hs.2.le]
    calc
      _ ≤ ∫ x in Icc (0 : ℝ) c9,
          (1 - s) * ∫ t in Icc (0 : ℝ) 1, ‖d (g8 x t)‖ ^ 2 := hmono
      _ = (1 - s) * ∫ x in Icc (0 : ℝ) c9,
          ∫ t in Icc (0 : ℝ) 1, ‖d (g8 x t)‖ ^ 2 :=
        integral_const_mul _ _
      _ = (1 - s) * ∫ p in S, ‖d p‖ ^ 2 := by
        rw [fej _ k7t]
theorem ufi
    {f d : aW → Qa ℝ (Fin m)}
    {b0 b1 : ℝ → Qa ℝ (Fin m)}
    (hd2 : MemLp d 2 mu)
    (hpoint : ∀ᵐ x ∂nu, ∀ s ∈ Ioo (0 : ℝ) 1,
      f (g8 x s) - b0 x = ∫ t in (0 : ℝ)..s, d (g8 x t) ∧
      b1 x - f (g8 x s) = ∫ t in s..(1 : ℝ), d (g8 x t)) :
    ∀ s ∈ Ioo (0 : ℝ) 1,
      (∫ x in Icc (0 : ℝ) c9, ‖f (g8 x s) - b0 x‖ ^ 2) ≤
        s * ∫ p in S, ‖d p‖ ^ 2 ∧
      (∫ x in Icc (0 : ℝ) c9, ‖f (g8 x s) - b1 x‖ ^ 2) ≤
        (1 - s) * ∫ p in S, ‖d p‖ ^ 2 := by
  intro s hs
  have h := k7s hd2 hpoint s hs
  exact ⟨h.1.2, h.2.2⟩
theorem ufj
    {f d : aW → Qa ℝ (Fin m)}
    {b0 b1 : ℝ → Qa ℝ (Fin m)}
    (hd2 : MemLp d 2 mu)
    (hpoint : ∀ᵐ x ∂nu, ∀ s ∈ Ioo (0 : ℝ) 1,
      f (g8 x s) - b0 x = ∫ t in (0 : ℝ)..s, d (g8 x t) ∧
      b1 x - f (g8 x s) = ∫ t in s..(1 : ℝ), d (g8 x t)) :
    ∀ s ∈ Ioo (0 : ℝ) 1,
      MemLp (fun x => f (g8 x s) - b0 x) 2 nu ∧
      MemLp (fun x => f (g8 x s) - b1 x) 2 nu := by
  intro s hs
  have h := k7s hd2 hpoint s hs
  exact ⟨h.1.1, h.2.1⟩
private theorem ouU {v : ℝ → Qa ℝ (Fin m)}
    (hv : MemLp v 2 nu) :
    eLpNorm v 2 nu = ENNReal.ofReal (Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂nu)) := by
  have hsq : (eLpNorm v 2 nu).toReal ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂nu := by
    rw [← Lp.norm_toLp v hv, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    simp only [hx, real_inner_self_eq_norm_sq]
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hv.eLpNorm_lt_top.ne]
theorem ufk
    {f d : aW → Qa ℝ (Fin m)}
    {b0 b1 : ℝ → Qa ℝ (Fin m)}
    (hd2 : MemLp d 2 mu)
    (hpoint : ∀ᵐ x ∂nu, ∀ s ∈ Ioo (0 : ℝ) 1,
      f (g8 x s) - b0 x = ∫ t in (0 : ℝ)..s, d (g8 x t) ∧
      b1 x - f (g8 x s) = ∫ t in s..(1 : ℝ), d (g8 x t)) :
    Tendsto (fun s => ∫ x, ‖f (g8 x s) - b0 x‖ ^ 2 ∂nu)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun s => ∫ x, ‖f (g8 x s) - b1 x‖ ^ 2 ∂nu)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hbound := ufi hd2 hpoint
  constructor
  · have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun s : ℝ => s * ∫ p in S, ‖d p‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_mul] using hid.mul_const (∫ p in S, ‖d p‖ ^ 2)
    apply squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg
      (fun _ => sq_nonneg _))) ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with s hs
    exact (hbound s hs).1
  · have hid : Tendsto (fun s : ℝ => s) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun s : ℝ => (1 - s) * ∫ p in S, ‖d p‖ ^ 2)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa only [sub_self, zero_mul] using
        (hid.const_sub 1).mul_const (∫ p in S, ‖d p‖ ^ 2)
    apply squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg
      (fun _ => sq_nonneg _))) ?_ hlim
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with s hs
    exact (hbound s hs).2
theorem ufl
    {f d : aW → Qa ℝ (Fin m)}
    {b0 b1 : ℝ → Qa ℝ (Fin m)}
    (hd2 : MemLp d 2 mu)
    (hpoint : ∀ᵐ x ∂nu, ∀ s ∈ Ioo (0 : ℝ) 1,
      f (g8 x s) - b0 x = ∫ t in (0 : ℝ)..s, d (g8 x t) ∧
      b1 x - f (g8 x s) = ∫ t in s..(1 : ℝ), d (g8 x t)) :
    Tendsto (fun s => eLpNorm (fun x => f (g8 x s) - b0 x) 2 nu)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun s => eLpNorm (fun x => f (g8 x s) - b1 x) 2 nu)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hmem := ufj hd2 hpoint
  have hlim := ufk hd2 hpoint
  constructor
  · have h := ENNReal.tendsto_ofReal hlim.1.sqrt
    simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at h
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with s hs
    exact (ouU (hmem s hs).1).symm
  · have h := ENNReal.tendsto_ofReal hlim.2.sqrt
    simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at h
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with s hs
    exact (ouU (hmem s hs).2).symm
private theorem juz
    {b : ℝ → Qa ℝ (Fin m)} {sigma : ℝ → ℝ}
    (hb : Qc b) (oO : Monotone sigma) :
    MemLp (b ∘ sigma) 2 nu := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hb
    (s := Icc (sigma 0) (sigma c9))).isBounded.exists_norm_le
  apply MemLp.of_bound (hb.comp_aestronglyMeasurable
    oO.measurable.aestronglyMeasurable) C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC _ (mem_image_of_mem b ⟨oO hx.1, oO hx.2⟩)
theorem ah9.ufn
    (L : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (he : Qn (𝓡 n) (𝓡 m) 1 e)
    (hA : Qg (𝓡 2) (𝓡 n) 1 L.annulus.map S)
    (hc0 : Qc (e ∘ c0)) (hc1 : Qc (e ∘ c1)) :
    ∀ s ∈ Ioo (0 : ℝ) 1,
      (MemLp (fun x => e (L.annulus.map (g8 x s)) -
          e (c0 (L.arz x))) 2 nu ∧
        (∫ x, ‖e (L.annulus.map (g8 x s)) - e (c0 (L.arz x))‖ ^ 2 ∂nu) ≤
          s * ∫ p in S, ‖L.annulus.column 1 p‖ ^ 2) ∧
      (MemLp (fun x => e (L.annulus.map (g8 x s)) -
          e (c1 (L.aBB x))) 2 nu ∧
        (∫ x, ‖e (L.annulus.map (g8 x s)) - e (c1 (L.aBB x))‖ ^ 2 ∂nu) ≤
          (1 - s) * ∫ p in S, ‖L.annulus.column 1 p‖ ^ 2) := by
  have h0 := (juz hc0 L.c9X).integrable
    (by norm_num : (1 : ENNReal) ≤ 2)
  have h1 := (juz hc1 L.c9Y).integrable
    (by norm_num : (1 : ENNReal) ≤ 2)
  exact k7s
    (f := fun p => e (L.annulus.map p))
    (b0 := fun x => e (c0 (L.arz x))) (b1 := fun x => e (c1 (L.aBB x)))
    (Lp.memLp (L.annulus.column 1))
    (L.k7r he hA h0 h1)
theorem ah9.ufo
    (L : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (he : Qn (𝓡 n) (𝓡 m) 1 e)
    (hA : Qg (𝓡 2) (𝓡 n) 1 L.annulus.map S)
    (hc0 : Qc (e ∘ c0)) (hc1 : Qc (e ∘ c1)) :
    Tendsto (fun s => eLpNorm (fun x => e (L.annulus.map (g8 x s)) -
      e (c0 (L.arz x))) 2 nu) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun s => eLpNorm (fun x => e (L.annulus.map (g8 x s)) -
      e (c1 (L.aBB x))) 2 nu) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have h0 := (juz hc0 L.c9X).integrable
    (by norm_num : (1 : ENNReal) ≤ 2)
  have h1 := (juz hc1 L.c9Y).integrable
    (by norm_num : (1 : ENNReal) ≤ 2)
  exact ufl
    (f := fun p => e (L.annulus.map p))
    (b0 := fun x => e (c0 (L.arz x))) (b1 := fun x => e (c1 (L.aBB x)))
    (Lp.memLp (L.annulus.column 1))
    (L.k7r he hA h0 h1)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Poincare.Analysis.Sobolev.Weak
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "I" => Icc (0 : ℝ) c9
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem k8P
    {u : aW → ℝ} {V : Fin 2 → aW → ℝ} {b0 b1 : ℝ → ℝ} {D : ℝ}
    (fq : ∀ phi : aW → ℝ, Qf ℝ 1 phi →
      (∫ p in S, phi p * V 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        ∫ x in I, phi (g8 x 1) * b1 x - phi (g8 x 0) * b0 x)
    (ajN : ∀ phi : aW → ℝ, Qf ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1,
        phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u p) =
        D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s)) :
    ∀ i, aaK i (V i) u S := by
  intro i phi hp _hsupport lU
  have hz {p : aW} (h : p ∉ S) : phi p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht => h (lU ht))
  have h0 (s : ℝ) : phi (g8 0 s) = 0 := hz (by
    intro h
    exact lt_irrefl (0 : ℝ) ((aZJ _).mp h).1)
  have hP (s : ℝ) : phi (g8 c9 s) = 0 := hz (by
    intro h
    exact lt_irrefl c9 ((aZJ _).mp h).2.1)
  have hlo (x : ℝ) : phi (g8 x 0) = 0 := hz (by
    intro h
    exact lt_irrefl (0 : ℝ) ((aZJ _).mp h).2.2.1)
  have hhi (x : ℝ) : phi (g8 x 1) = 0 := hz (by
    intro h
    exact lt_irrefl (1 : ℝ) ((aZJ _).mp h).2.2.2)
  have heq : (∫ p in S, phi p * V i p) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * u p) = 0 := by
    fin_cases i
    · have h := ajN phi (hp.of_le (by simp)) (fun s _ => by rw [hP, h0])
      simp only [hP, integral_zero, mul_zero] at h
      convert! h using 1
    · have h := fq phi (hp.of_le (by simp))
      simp only [hlo, hhi, zero_mul, sub_zero, integral_zero] at h
      convert! h using 1
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [mul_comm, add_comm] using heq
theorem ox5
    {u V : aW → ℝ} {b0 b1 : ℝ → ℝ}
    (hu : MemLp u 2 mu) (hb0 : Qc b0) (hb1 : Qc b1)
    (alh : ∀ phi : aW → ℝ, Qf ℝ 1 phi →
      (∫ p in S, phi p * V p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        ∫ x in I, phi (g8 x 1) * b1 x - phi (g8 x 0) * b0 x)
    (C : ℝ) {phi : aW → ℝ} (hp : Qf ℝ 1 phi) :
    (∫ p in S, phi p * V p) + (∫ p in S, fderiv ℝ phi p e1 * (u p - C)) =
      ∫ x in I, phi (g8 x 1) * (b1 x - C) -
        phi (g8 x 0) * (b0 x - C) := by
  have hd : MemLp (fun p : aW => fderiv ℝ phi p e1) 2 mu :=
    biZ
      ((hp.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hC : MemLp (fun _ : aW => C) 2 mu :=
    biZ continuous_const
  have sO (s : ℝ) : Qc (fun x => phi (g8 x s)) := by
    apply hp.continuous.comp
    unfold g8
    fun_prop
  have hi : IntegrableOn (fun x => phi (g8 x 1) * b1 x -
      phi (g8 x 0) * b0 x) I :=
    (((sO 1).mul hb1).sub ((sO 0).mul hb0)).integrableOn_Icc
  have hci : IntegrableOn (fun x => phi (g8 x 1) * C -
      phi (g8 x 0) * C) I :=
    (((sO 1).mul_const C).sub ((sO 0).mul_const C)).integrableOn_Icc
  have hdu : Integrable (fun p => fderiv ℝ phi p e1 * u p) mu := hd.integrable_mul hu
  have hdc : Integrable (fun p => fderiv ℝ phi p e1 * C) mu := hd.integrable_mul hC
  simp_rw [mul_sub]
  rw [integral_sub hdu hdc, ← add_sub_assoc,
    alh phi hp, ox6 (memLp_const C) hp,
    ← integral_sub hi hci]
  apply integral_congr_ae
  filter_upwards [] with x
  ring
theorem ox7
    {u V : aW → ℝ} {D : ℝ} (hu : MemLp u 2 mu)
    (alh : ∀ phi : aW → ℝ, Qf ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1,
        phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V p) + (∫ p in S, fderiv ℝ phi p e0 * u p) =
        D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s))
    (C : ℝ) {phi : aW → ℝ} (hp : Qf ℝ 1 phi)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1,
      phi (g8 c9 s) = phi (g8 0 s)) :
    (∫ p in S, phi p * V p) + (∫ p in S, fderiv ℝ phi p e0 * (u p - C)) =
      D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s) := by
  have hd : MemLp (fun p : aW => fderiv ℝ phi p e0) 2 mu :=
    biZ
      ((hp.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hC : MemLp (fun _ : aW => C) 2 mu :=
    biZ continuous_const
  have hz : (∫ p in S, fderiv ℝ phi p e0 * C) = 0 := by
    rw [integral_mul_const, ox8 hp]
    have hzero : (∫ s in Icc (0 : ℝ) 1,
        phi (g8 c9 s) - phi (g8 0 s)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hsmem
      rw [hs s hsmem, sub_self]
      rfl
    rw [hzero, zero_mul]
  have hdu : Integrable (fun p => fderiv ℝ phi p e0 * u p) mu := hd.integrable_mul hu
  have hdc : Integrable (fun p => fderiv ℝ phi p e0 * C) mu := hd.integrable_mul hC
  simp_rw [mul_sub]
  rw [integral_sub hdu hdc, hz, sub_zero]
  exact alh phi hp hs
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff Manifold ENNReal
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem ovK {f : aW → ℝ} (hf : MemLp f 2 mu) :
    (∫ p in S, f p) ^ 2 ≤ c9 * ∫ p in S, f p ^ 2 := by
  have hc : MemLp (fun _ : aW => (1 : ℝ)) 2 mu :=
    biZ continuous_const
  have hvol : (∫ p in S, (1 : ℝ) ^ 2) = c9 := by
    rw [fej _ hc.integrable_sq]
    have hP : 0 ≤ c9 := by unfold c9; positivity
    simp [hP]
  simpa only [one_mul, hvol] using agK.dPO hc hf
theorem amP.ovL
    (A : amP (n := n) e c0 c1)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖B q‖ ≤ K) {C : ℝ}
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * B q v v) (i : Fin 2) :
    ‖A.column i‖ ^ 2 ≤ C * ∫ p in S, B (A.map p) (A.column i p) (A.column i p) := by
  rw [caw.eqZ]
  have hi : Integrable (fun p => ‖A.column i p‖ ^ 2) mu :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (A.column i))).mp
      (Lp.memLp (A.column i))
  rw [← integral_const_mul]
  apply integral_mono_ae hi ((A.czS B hB hei hb i).const_mul C)
  filter_upwards [A.tangent i] with p hp
  exact atg (A.map p) (A.column i p) hp
namespace ah9
variable {R : Qa ℝ (Fin m) →L[ℝ] aW}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
theorem uhk
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D) :
    (∫ p in S, A.azH 0 p) = D := by
  have hh := A.czU (fun _ => 1) contDiff_const (fun _ _ => rfl)
  simpa using hh
theorem uhl
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D) :
    D ^ 2 ≤ c9 * ∫ p in S, (A.azH 0 p) ^ 2 := by
  simpa only [A.uhk] using
    ovK (Lp.memLp (A.azH 0))
theorem ug7
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (hk : k ≠ 0)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖B q‖ ≤ K)
    (hpos : ∀ q v, 0 ≤ B q v v) {C : ℝ}
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * B q v v)
    {r : ℝ} (hr : 0 < r) :
    r * D ^ 2 / (2 * c9 * max ((‖R‖ ^ 2 / k ^ 2) * C) 1) ≤
      A.annulus.anI B r := by
  let C' := max ((‖R‖ ^ 2 / k ^ 2) * C) 1
  have hC' : 0 < C' := lt_max_of_lt_right zero_lt_one
  have hP : 0 < c9 := by unfold c9; positivity
  have hf : 0 ≤ ‖R‖ ^ 2 / k ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hI0 : 0 ≤ ∫ p in S,
      B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) :=
    integral_nonneg fun p => hpos _ _
  have hp : (∫ p in S, (A.azH 0 p) ^ 2) ≤ C' *
      ∫ p in S, B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) := by
    calc
      _ ≤ (‖R‖ ^ 2 / k ^ 2) * ‖A.annulus.column 0‖ ^ 2 :=
        A.annulus.ovM R hk (Lp.memLp A.phase)
          (fun i => Lp.memLp (A.azH i)) A.cZU A.cay 0
      _ ≤ (‖R‖ ^ 2 / k ^ 2) * (C * ∫ p in S,
          B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p)) :=
        mul_le_mul_of_nonneg_left
          (A.annulus.ovL B hB hei hb atg 0) hf
      _ = ((‖R‖ ^ 2 / k ^ 2) * C) * ∫ p in S,
          B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hI0
  have hd := A.uhl.trans (mul_le_mul_of_nonneg_left hp hP.le)
  have hmain : r * D ^ 2 / (2 * c9 * C') ≤ (r / 2) *
      ∫ p in S, B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) := by
    apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) hP) hC')).mpr
    calc
      _ ≤ r * (c9 * (C' * ∫ p in S,
          B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p))) :=
        mul_le_mul_of_nonneg_left hd hr.le
      _ = _ := by ring
  rw [A.annulus.gt5 B hB hei hb r]
  exact hmain.trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (integral_nonneg fun p => hpos _ _)))
end ah9
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem ugv
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) :
    ∃ (d : ℕ) (e : Q.charts.Point → Qa ℝ (Fin d))
      (R : Qa ℝ (Fin d) →L[ℝ] aW),
      Qn (𝓡 ((n + 1) + 1)) (𝓡 d) ∞ e ∧ IsClosedEmbedding e ∧
      q6.aKE (n := (n + 1) + 1) e ∧
      (∀ q, R (e q) = aSK q.1.2) ∧ ∀ q, ‖R (e q)‖ = 1 := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  obtain ⟨m, o, S, ho, -, -, hS, hnorm⟩ := ovp P
  obtain ⟨d, e, L, he, hei, yA, hL⟩ := ugw Q o ho
  refine ⟨d, e, S.comp L, he, hei, yA, ?_, ?_⟩
  · intro q
    simp only [ContinuousLinearMap.comp_apply, hL, hS]
  · intro q
    simpa only [ContinuousLinearMap.comp_apply, hL] using hnorm q.1
end PoincareMT.M64
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT.agK
local notation "Cover" => ℝ × ℝ
theorem owe {E : Set Cover} (hE : Qo E)
    (hcover : ∀ᵐ z : Cover ∂volume,
      z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 → ∃ n : ℤ, z + (0, (n : ℝ)) ∈ E) :
    1 ≤ volume E := by
  let Q : Set Cover := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let B : ℤ → Set Cover := fun n => Q ∩ (fun z : Cover => z + (0, (n : ℝ))) ⁻¹' E
  let C : ℤ → Set Cover := fun n => E ∩ (Ioo (0 : ℝ) 1 ×ˢ Ioo (n : ℝ) ((n : ℝ) + 1))
  have hQ : volume Q = 1 := by
    simp [Q, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  have umb : volume Q ≤ volume (⋃ n : ℤ, B n) := by
    apply measure_mono_ae
    filter_upwards [hcover] with z hz hzQ
    obtain ⟨n, hn⟩ := hz hzQ
    exact mem_iUnion.mpr ⟨n, hzQ, hn⟩
  have hBC (n : ℤ) : volume (B n) = volume (C n) := by
    have heq : (fun z : Cover => z + (0, (n : ℝ))) ⁻¹' C n = B n := by
      ext z
      constructor
      · rintro ⟨hzE, hz1, hz2⟩
        refine ⟨⟨?_, ?_⟩, hzE⟩
        · simpa only [Prod.fst_add, add_zero] using hz1
        · change (n : ℝ) < z.2 + n ∧ z.2 + n < (n : ℝ) + 1 at hz2
          constructor <;> linarith
      · rintro ⟨⟨hz1, hz2⟩, hzE⟩
        refine ⟨hzE, ?_, ?_⟩
        · simpa only [Prod.fst_add, add_zero] using hz1
        · change (n : ℝ) < z.2 + n ∧ z.2 + n < (n : ℝ) + 1
          constructor <;> linarith [hz2.1, hz2.2]
    rw [← heq]
    exact measure_preimage_add_right volume (0, (n : ℝ)) (C n)
  have hCm (n : ℤ) : Qo (C n) :=
    hE.inter (measurableSet_Ioo.prod measurableSet_Ioo)
  have hdisjoint : Pairwise (fun m n : ℤ => Disjoint (C m) (C n)) := by
    intro m n hmn
    apply disjoint_left.mpr
    intro z hzm hzn
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · have hstep : (m : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hzm.2.2.2, hzn.2.2.1]
    · have hstep : (n : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hzn.2.2.2, hzm.2.2.1]
  calc
    1 = volume Q := hQ.symm
    _ ≤ volume (⋃ n : ℤ, B n) := umb
    _ ≤ ∑' n : ℤ, volume (B n) := measure_iUnion_le _
    _ = ∑' n : ℤ, volume (C n) := tsum_congr hBC
    _ = volume (⋃ n : ℤ, C n) := (measure_iUnion hdisjoint hCm).symm
    _ ≤ volume E := measure_mono (iUnion_subset fun _ => inter_subset_left)
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Triangles
namespace PoincareMT
theorem uGA
    (H : Qp (ℝ × ℝ) d6)
    (h0 : (0 : ℝ × ℝ) ∈ H.source)
    (hH : Qj ℝ ∞ H H.source) (hHi : Qj ℝ ∞ H.symm H.target) :
    ∃ delta > 0, ∀ r : ℝ, 0 < r → r < delta →
      ∃ (F : Qp (ℝ × ℝ) d6)
        (W : Set d6),
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ F.source ∧
        F.target ⊆ H.target ∧
        Qj ℝ ∞ F F.source ∧ Qj ℝ ∞ F.symm F.target ∧
        (∀ s ∈ Icc (0 : ℝ) r, F (s, 0) = H (s, 0)) ∧
        (∀ s ∈ Icc (0 : ℝ) r, F (0, s) = H (0, s)) ∧
        (∀ t : ℝ, F ((1 - t) * r, t * r) =
          (1 - t) • F (r, 0) + t • F (0, r)) ∧
        F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
          H '' (H.source ∩ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) ∧
        (F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}) ∩
          H '' (H.source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
            H '' ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r)) ∧
        IsOpen W ∧ H 0 ∈ W ∧ W ⊆ H.target ∧
        W ∩ H '' (H.source ∩ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) ⊆
          F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} := by
  obtain ⟨rho, jD, adJ⟩ := oE9 H h0 hH hHi
  obtain ⟨eta, jh, hball⟩ := Metric.mem_nhds_iff.mp (H.open_source.mem_nhds h0)
  let delta := min rho eta
  refine ⟨delta, lt_min jD jh, ?_⟩
  intro r hr hrd
  have a2A : r < rho := hrd.trans_le (min_le_left _ _)
  have fd1 : r < eta := hrd.trans_le (min_le_right _ _)
  have cQ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) r) : |s| < rho := by
    rw [abs_of_nonneg hs.1]
    exact hs.2.trans_lt a2A
  have uGB {s : ℝ} (hs : s ∈ Icc (0 : ℝ) r) : (s, (0 : ℝ)) ∈ H.source := by
    apply hball
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_nonneg hs.1] using
      And.intro (hs.2.trans_lt fd1) jh
  have uGC {s : ℝ} (hs : s ∈ Icc (0 : ℝ) r) : ((0 : ℝ), s) ∈ H.source := by
    apply hball
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_nonneg hs.1] using
      And.intro jh (hs.2.trans_lt fd1)
  obtain ⟨F, hsource, htarget, hF, hFi, fO, kJ, ahd, hsign, aus,
    W, hW, hpW, hWt, hcover⟩ := adJ r hr a2A
  refine ⟨F, W, hsource, htarget, hF, hFi, fun s hs => fO s (cQ hs),
    fun s hs => kJ s (cQ hs), ?_, aus, ?_, hW, hpW, hWt, hcover⟩
  · intro t
    rw [fO r (cQ ⟨hr.le, le_rfl⟩), kJ r (cQ ⟨hr.le, le_rfl⟩)]
    have h := ahd (1 - t)
    rw [show 1 - (1 - t) = t by ring, add_comm] at h
    exact h
  · ext z
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, p, ⟨hp, clJ⟩, hpq⟩
      have hq1 : q.1 ∈ Icc (0 : ℝ) r := ⟨hq.1, by linarith [hq.2.1, hq.2.2]⟩
      have hq2 : q.2 ∈ Icc (0 : ℝ) r := ⟨hq.2.1, by linarith [hq.1, hq.2.2]⟩
      have yQ : H.symm (F q) = p := by rw [← hpq, H.left_inv hp]
      have hs := hsign q.1 q.2 (cQ hq1) (cQ hq2)
      rw [yQ] at hs
      rcases clJ with hp1 | hp2
      · have hzero := hs.1.2.1.mp hp1
        have hqeq : q = (0, q.2) := Prod.ext hzero rfl
        refine ⟨(0, q.2), Or.inr ⟨rfl, hq2⟩, ?_⟩
        rw [hqeq, kJ _ (cQ hq2)]
      · have hzero := hs.2.2.1.mp hp2
        have hqeq : q = (q.1, 0) := Prod.ext rfl hzero
        refine ⟨(q.1, 0), Or.inl ⟨hq1, rfl⟩, ?_⟩
        rw [hqeq, fO _ (cQ hq1)]
    · rintro ⟨q, hq, rfl⟩
      rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
      · have hqeq : q = (q.1, 0) := Prod.ext rfl hq2
        rw [hqeq]
        refine ⟨⟨(q.1, 0), ⟨hq1.1, le_rfl, by simpa using hq1.2⟩,
          fO _ (cQ hq1)⟩, ?_⟩
        exact ⟨(q.1, 0), ⟨uGB hq1, Or.inr rfl⟩, rfl⟩
      · have hqeq : q = (0, q.2) := Prod.ext hq1 rfl
        rw [hqeq]
        refine ⟨⟨(0, q.2), ⟨le_rfl, hq2.1, by simpa using hq2.2⟩,
          kJ _ (cQ hq2)⟩, ?_⟩
        exact ⟨(0, q.2), ⟨uGC hq2, Or.inl rfl⟩, rfl⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.Triangles
namespace PoincareMT
theorem uFO
    (F : Qp (ℝ × ℝ) d6) {r : ℝ} (hr : 0 < r)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ F.source)
    (hF : Qj ℝ ∞ F F.source) (hFi : Qj ℝ ∞ F.symm F.target) :
    ∃ face : auq d6,
      face.map = F ∘ m8 ∧
      face.source = convexHull ℝ (range (afS hr)) ∧
      face.carrier = F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ∧
      InjOn face.map face.source ∧
      (∀ t : ℝ, (face.boundary 0).map t = F ((1 - t) * r, t * r)) ∧
      (∀ t : ℝ, (face.boundary 1).map t = F (0, t * r)) ∧
      (∀ t : ℝ, (face.boundary 2).map t = F (t * r, 0)) := by
  let C := m8.toHomeomorph.toOpenPartialHomeomorph.trans F
  have hC : Qg (𝓡 2) (𝓡 2) ∞ C C.source :=
    contMDiffOn_iff_contDiffOn.mpr
      (hF.comp m8.contDiff.contDiffOn (fun _ hz => hz.2))
  have hCi : Qg (𝓡 2) (𝓡 2) ∞ C.symm C.target :=
    contMDiffOn_iff_contDiffOn.mpr
      (m8.symm.contDiff.comp_contDiffOn (hFi.mono (fun _ hz => hz.1)))
  have adp : convexHull ℝ (range (afS hr)) ⊆ C.source := by
    intro z hz
    exact ⟨mem_univ _, hsource ((erB hr z).mp hz)⟩
  obtain ⟨face, hmap, h9B, o7, hinj, fq⟩ :=
    h9C C hC hCi (afS hr) adp
      (0 : d6) (by intro z _; simp)
  refine ⟨face, hmap, h9B, ?_, hinj, ?_, ?_, ?_⟩
  · rw [o7]
    ext z
    constructor
    · rintro ⟨q, hq, heq⟩
      exact ⟨m8 q, (erB hr q).mp hq, heq⟩
    · rintro ⟨q, hq, heq⟩
      refine ⟨m8.symm q,
        (erB hr _).mpr hq, ?_⟩
      change F (m8 (m8.symm q)) = z
      rwa [m8.apply_symm_apply]
  · intro t
    rw [fq]
    simp only [C, Function.comp_apply, OpenPartialHomeomorph.trans_apply,
      Homeomorph.toOpenPartialHomeomorph_apply]
    simp [adz, gvz, m8, mul_comm]
    congr 1
    ring
  · intro t
    rw [fq]
    simp [C, Function.comp_apply, adz, gvz,
      m8, mul_comm]
  · intro t
    rw [fq]
    rw [show Fin.succAbove (2 : Fin 3) 1 = 1 by decide]
    simp [C, Function.comp_apply, adz, gvz,
      m8, mul_comm]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
theorem oDy
    {q : d6} (hq : ‖q‖ = 1)
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : HasFDerivAt phi L.toContinuousLinearMap q) (hzero : phi q = 0)
    (as2 : 0 < inner ℝ q (L.symm (0, 1)))
    {S : Set d6} (hS : S ⊆ ap4)
    (positive : Bool)
    (wD : ∀ᶠ z in 𝓝 q, z ∈ S ↔
      if positive then 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2
      else (phi z).1 ≤ 0 ∨ (phi z).2 ≤ 0) : positive = true := by
  cases positive
  swap
  · rfl
  exfalso
  let v := L.symm (0, 1)
  have acX : Qu (fun r : ℝ => q - r • v) (-v) 0 := by
    convert! (hasDerivAt_const (0 : ℝ) q).sub
      ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1
    simp
  have hpd : Qu (fun r : ℝ => (phi (q - r • v)).2) (-1) 0 := by
    have hf : HasFDerivAt (fun z => (phi z).2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp L.toContinuousLinearMap)
        (q - (0 : ℝ) • v) := by simpa only [zero_smul, sub_zero] using jw.snd
    have hh := hf.comp_hasDerivAt (f := fun r : ℝ => q - r • v) 0 acX
    simpa [v, Function.comp_def] using! hh
  have abf : Tendsto (fun r : ℝ => q - r • v) (𝓝[>] 0) (𝓝 q) := by
    simpa only [zero_smul, sub_zero] using acX.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have cQ : ∀ᶠ r : ℝ in 𝓝[>] 0, r * ‖v‖ ^ 2 < inner ℝ q v := by
    have hc : ContinuousAt (fun r : ℝ => r * ‖v‖ ^ 2) 0 := by fun_prop
    have ht : Tendsto (fun r : ℝ => r * ‖v‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ht.eventually_lt_const as2
  obtain ⟨r, ⟨⟨hslope, hreg⟩, azm⟩, hrpos⟩ :=
    (hpd.tendsto_slope_zero_right.eventually_lt_const (by norm_num : (-1 : ℝ) < 0) |>.and
      (abf.eventually wD) |>.and cQ |>.and self_mem_nhdsWithin).exists
  have hr : 0 < r := hrpos
  have abH : (phi (q - r • v)).2 < 0 := by
    have h0 : (phi q).2 = 0 := congrArg Prod.snd hzero
    simp only [zero_add, zero_smul, sub_zero, h0, smul_eq_mul] at hslope
    have hi := inv_pos.mpr hr
    nlinarith
  have hmem : q - r • v ∈ S := hreg.mpr (Or.inr abH.le)
  have ae1q : 1 ≤ ‖q - r • v‖ := (hS hmem).1
  have hnorm : ‖q - r • v‖ ^ 2 =
      1 - 2 * r * inner ℝ q v + r ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, hq,
      mul_pow, sq_abs]
    ring
  have hprod := mul_lt_mul_of_pos_left azm hr
  nlinarith
theorem uEg
    {alpha beta : ℝ → d6} (ha : Qf ℝ ∞ alpha)
    (hb : Qf ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0)
    (hind : LinearIndependent ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6))
    {W U V : Set d6} (hW : Qe W) (hpW : alpha 0 ∉ W)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B ∪ W)
    (hfV : frontier V = frontier U)
    (hnorm : ‖alpha 0‖ = 1) (as2 : 0 < inner ℝ (alpha 0) (deriv beta 0))
    (hsub : closure U ⊆ ap4) :
    ∃ (phi : d6 → ℝ × ℝ)
      (L : d6 ≃L[ℝ] (ℝ × ℝ)),
      HasFDerivAt phi L.toContinuousLinearMap (alpha 0) ∧ phi (alpha 0) = 0 ∧
      L.symm (1, 0) = deriv alpha 0 ∧ L.symm (0, 1) = deriv beta 0 ∧
      (∀ᶠ z in 𝓝 (alpha 0), z ∈ closure U ↔ 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) := by
  obtain ⟨phi, L, positive, hd, hzero, hu, hv, wD⟩ :=
    oD6 ha hb hA hB hai hbi hbase hind
      hW hpW hU hV hdisj hfU hfV
  have hpos := oDy hnorm L hd hzero
    (by simpa only [hv] using as2) hsub positive wD
  refine ⟨phi, L, hd, hzero, hu, hv, ?_⟩
  simpa only [hpos, if_true] using wD
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
private theorem uD4 {i j : Bool × Bool} (hij : i ≠ j) :
    Disjoint (interior ((aey 0 i) ''
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
      ((aey 0 j) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) := by
  rw [← (aey 0 i).image_interior]
  have afR : interior {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} =
      Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    change interior (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) = _
    rw [interior_prod_eq, interior_Ici]
  rw [afR]
  apply disjoint_left.mpr
  rintro z ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
  change 0 < p.1 ∧ 0 < p.2 at hp
  change 0 ≤ q.1 ∧ 0 ≤ q.2 at hq
  have heq1 := congrArg Prod.fst heq
  have heq2 := congrArg Prod.snd heq
  rcases i with ⟨i, i'⟩
  rcases j with ⟨j, j'⟩
  cases i <;> cases i' <;> cases j <;> cases j' <;>
    simp [awP] at hij heq1 heq2 <;>
    linarith [hp.1, hp.2, hq.1, hq.2]
theorem uD5
    (H : Qp (ℝ × ℝ) d6)
    {A B : Set d6} (hA : IsClosed A) {i j : Bool × Bool} (hij : i ≠ j)
    (fe2 : A ⊆ H '' (H.source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (gvn : B ⊆ H '' (H.source ∩
      (aey 0 j) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2})) :
    A ∩ B ⊆ frontier A := by
  intro z hz
  refine ⟨by simpa only [hA.closure_eq] using hz.1, ?_⟩
  intro hzint
  obtain ⟨q, ⟨hq, hqj⟩, rfl⟩ := gvn hz.2
  have hpre : H.source ∩ H ⁻¹' A ⊆
      (aey 0 i) '' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
    intro p hp
    obtain ⟨w, ⟨hw, hwi⟩, heq⟩ := fe2 hp.2
    exact (H.injOn hw hp.1 heq) ▸ hwi
  have aEo : q ∈ interior (H.source ∩ H ⁻¹' A) := by
    rw [interior_inter, H.open_source.interior_eq]
    have hmem : q ∈ H.source ∩ H ⁻¹' interior A := ⟨hq, hzint⟩
    rw [H.preimage_interior] at hmem
    exact hmem
  exact disjoint_left.mp (uD4 hij)
    (interior_mono hpre aEo) hqj
theorem oDP
    (H : Qp (ℝ × ℝ) d6)
    (f g : auq d6)
    (C D : Qp d6 d6)
    (b c : AffineBasis (Fin 3) ℝ d6)
    (hb : convexHull ℝ (range b) ⊆ C.source)
    (hc : convexHull ℝ (range c) ⊆ D.source)
    (dal : f.carrier = C '' convexHull ℝ (range b))
    (gvo : g.carrier = D '' convexHull ℝ (range c))
    (gvp : ∀ k, (f.boundary k).map = C ∘
      adz (b (k.succAbove 0)) (b (k.succAbove 1)))
    (fLc : ∀ k, (g.boundary k).map = D ∘
      adz (c (k.succAbove 0)) (c (k.succAbove 1)))
    {i j : Bool × Bool} (hij : i ≠ j)
    (kPo : f.carrier ⊆ H '' (H.source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (gvq : g.carrier ⊆ H '' (H.source ∩
      (aey 0 j) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (k l : Fin 3)
    (bId : EqOn (f.boundary k).map (g.boundary l).map (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (f.boundary k).map t ∈ interior (f.carrier ∪ g.carrier) := by
  have hinter := uD5 H
    f.aoL hij kPo gvq
  apply lcD f g C D b c
    hb hc dal gvo gvp fLc hinter k l ?_ bId ht
  rw [gvp]
  have hsrc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      adz (b (k.succAbove 0)) (b (k.succAbove 1)) s ∈ C.source := by
    apply hb
    apply segment_subset_convexHull (mem_range_self (k.succAbove 0))
      (mem_range_self (k.succAbove 1))
    rw [segment_eq_image_lineMap]
    refine ⟨s, hs, ?_⟩
    simp [adz, AffineMap.lineMap_apply, add_comm]
  intro s hs v hv heq
  have he := C.injOn (hsrc s hs) (hsrc v hv) heq
  have hne : b (k.succAbove 0) ≠ b (k.succAbove 1) := by
    intro h
    have h01 : (0 : Fin 2) = 1 := Fin.succAbove_right_injective (b.ind.injective h)
    norm_num at h01
  apply AffineMap.lineMap_injective ℝ hne
  simpa [adz, AffineMap.lineMap_apply, add_comm] using he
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
theorem uDK {radius : ℝ} (aao : radius ≠ 0) :
    InjOn (r9 radius) (Ico (0 : ℝ) acA) := by
  intro x hx y hy hxy
  apply Circle.exp_injOn_Ico (by simp only [sub_zero]; exact le_rfl) hx hy
  apply Subtype.ext
  apply Complex.ext
  · have h := congrArg (fun z : d6 => z 0) hxy
    change radius * Real.cos x = radius * Real.cos y at h
    have hc := mul_left_cancel₀ aao h
    simpa only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using hc
  · have h := congrArg (fun z : d6 => z 1) hxy
    change radius * Real.sin x = radius * Real.sin y at h
    have hs := mul_left_cancel₀ aao h
    simpa only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using hs
theorem uDL
    (N : ajz)
    {e : d6 → d6} {gamma : ℝ → d6}
    {J B : Set ℝ} (hJ : IsOpen J) (hg : Qj ℝ ∞ gamma J)
    (he : ∀ s ∈ J, Qv ℝ e (gamma s))
    (hlift : ∀ s ∈ J, e (gamma s) = r9 2 s)
    (hB : Qo B) (hBJ : B ⊆ J)
    (hinj : InjOn (fun s => gamma s 0) B) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ s ∈ B, ∀ v : d6,
      c ^ 2 * ((aot N.metric 1 (gamma s 0)) ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
        N.metric.inner (e (gamma s)) (fderiv ℝ e (gamma s) v) (fderiv ℝ e (gamma s) v)) :
    ENNReal.ofReal c *
        (∫⁻ a in (fun s => gamma s 0) '' B, ENNReal.ofReal (aot N.metric 1 a)) ≤
      ∫⁻ s in B, ENNReal.ofReal (aot N.metric 2 s) := by
  let f : ℝ → ℝ := fun s => gamma s 0
  let f' : ℝ → ℝ := fun s => deriv gamma s 0
  have hga (s : ℝ) (hs : s ∈ B) : ContDiffAt ℝ ∞ gamma s :=
    hg.contDiffAt (hJ.mem_nhds (hBJ hs))
  have hdf (s : ℝ) (hs : s ∈ B) : Qu f (f' s) s :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (gamma s) 0).comp_hasDerivAt s
      ((hga s hs).differentiableAt (by simp)).hasDerivAt
  have apo := lintegral_image_eq_lintegral_abs_deriv_mul hB
    (fun s hs => (hdf s hs).hasDerivWithinAt) hinj
    (fun a => ENNReal.ofReal (aot N.metric 1 a))
  rw [apo, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hB
  intro s hs
  have oM := uDM N (he s (hBJ hs))
    ((hga s hs).differentiableAt (by simp)) (c := c) (hbound := hbound s hs) ?_
  · rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hc]
    apply ENNReal.ofReal_le_ofReal
    convert oM using 1
    dsimp only [f, f']
    ring
  · filter_upwards [hJ.mem_nhds (hBJ hs)] with x hx
    exact hlift x hx
theorem uDN
    (N : ajz)
    {e : d6 → d6} {gamma : ℝ → d6}
    {J B : Set ℝ} (hJ : IsOpen J) (hg : Qj ℝ ∞ gamma J)
    (he : ∀ s ∈ J, Qv ℝ e (gamma s))
    (hlift : ∀ s ∈ J, e (gamma s) = r9 2 s)
    (hB : Qo B) (hBJ : B ⊆ J) (hBP : B ⊆ Ico (0 : ℝ) acA)
    {height : ℝ → ℝ} (r7 : ∀ s ∈ B, gamma s 1 = height (gamma s 0))
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ s ∈ B, ∀ v : d6,
      c ^ 2 * ((aot N.metric 1 (gamma s 0)) ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
        N.metric.inner (e (gamma s)) (fderiv ℝ e (gamma s) v) (fderiv ℝ e (gamma s) v)) :
    ENNReal.ofReal c *
        (∫⁻ a in (fun s => gamma s 0) '' B, ENNReal.ofReal (aot N.metric 1 a)) ≤
      ∫⁻ s in B, ENNReal.ofReal (aot N.metric 2 s) := by
  apply uDL N hJ hg he hlift hB hBJ ?_ hc hbound
  intro x hx y hy hxy
  change gamma x 0 = gamma y 0 at hxy
  have kN : gamma x = gamma y := by
    ext i
    fin_cases i
    · exact hxy
    · change gamma x 1 = gamma y 1
      rw [r7 x hx, r7 y hy, hxy]
  apply uDK (by norm_num : (2 : ℝ) ≠ 0) (hBP hx) (hBP hy)
  rw [← hlift x (hBJ hx), ← hlift y (hBJ hy), kN]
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
theorem bg7 (x : ℝ) :
    ‖r9 1 x‖ = 1 := by
  have h := feK 1 x
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (r9 1 x)]
theorem uGf
    {alpha beta : ℝ → d6} {a b A B : ℝ}
    (hab : a < b) (p8 : b - a < acA)
    (ha : Qc alpha) (hb : Qc beta)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (ha0 : alpha 0 = r9 1 a)
    (hb0 : beta 0 = r9 1 b)
    (a5w : ∀ s ∈ Ioc 0 A, 1 < ‖alpha s‖)
    (a6C : ∀ t ∈ Ioc 0 B, 1 < ‖beta t‖)
    (nZ : ∃ s ∈ Icc 0 A, ∃ t ∈ Icc 0 B, alpha s = beta t) :
    ∃ s t : ℝ, 0 < s ∧ s ≤ A ∧ 0 < t ∧ t ≤ B ∧ alpha s = beta t ∧
      ∃ U V : Set d6,
        IsOpen U ∧ IsOpen V ∧ IsPathConnected U ∧ IsPathConnected V ∧
        Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧ Disjoint U V ∧
        U ∪ V = (r9 1 '' Icc a b ∪
          (alpha '' Icc 0 s ∪ beta '' Icc 0 t))ᶜ ∧
        frontier U = r9 1 '' Icc a b ∪
          (alpha '' Icc 0 s ∪ beta '' Icc 0 t) ∧
        frontier V = r9 1 '' Icc a b ∪
          (alpha '' Icc 0 s ∪ beta '' Icc 0 t) ∧ Qe (closure U) := by
  let c : ℝ → d6 :=
    fun x => r9 1 ((b - a) * x + a)
  have u7 (x : ℝ) (hx : x ∈ Icc 0 1) : (b - a) * x + a ∈ Icc a b :=
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hc : Ql c (Icc 0 1) :=
    ((bqB 1).continuous.comp
      ((continuous_const.mul continuous_id).add continuous_const)).continuousOn
  have hci : InjOn c (Icc 0 1) := by
    intro x hx y hy hxy
    have h := cHI p8
      (u7 x hx) (u7 y hy) hxy
    nlinarith
  have hc0 : c 0 = alpha 0 := by simpa only [c, mul_zero, zero_add] using ha0.symm
  have hc1 : c 1 = beta 0 := by simpa only [c, mul_one, sub_add_cancel] using hb0.symm
  have hca : ∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 A,
      c x = alpha t → x = 0 ∧ t = 0 := by
    intro x hx t ht heq
    have ht0 : t = 0 := by
      by_contra hne
      have hnorm := a5w t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne), ht.2⟩
      rw [← heq] at hnorm
      exact (lt_irrefl (1 : ℝ))
        (by simpa only [c, bg7] using hnorm)
    refine ⟨hci hx (by norm_num) ?_, ht0⟩
    rw [heq, ht0, hc0]
  have hcb : ∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 B,
      c x = beta t → x = 1 ∧ t = 0 := by
    intro x hx t ht heq
    have ht0 : t = 0 := by
      by_contra hne
      have hnorm := a6C t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne), ht.2⟩
      rw [← heq] at hnorm
      exact (lt_irrefl (1 : ℝ))
        (by simpa only [c, bg7] using hnorm)
    refine ⟨hci hx (by norm_num) ?_, ht0⟩
    rw [heq, ht0, hc1]
  have cHM : c '' Icc 0 1 = r9 1 '' Icc a b := by
    change (r9 1 ∘ fun x => (b - a) * x + a) '' Icc 0 1 = _
    rw [image_comp, image_affine_Icc' (sub_pos.mpr hab)]
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel]
  obtain ⟨s, t, hs, hsA, ht, htB, hst, U, V, hU, hV, hpU, hpV, hbU, hbV,
      hdisj, hcover, hfU, hfV, hcompact⟩ :=
    oFW ha hb hai hbi hc hci hc0 hc1 hca hcb nZ
  rw [cHM] at hcover hfU hfV
  exact ⟨s, t, hs, hsA, ht, htB, hst, U, V, hU, hV, hpU, hpV, hbU, hbV,
    hdisj, hcover, hfU, hfV, hcompact⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff Manifold Matrix ENNReal
namespace PoincareMT
theorem lb4
    (e : d6 → d6) (he : Qf ℝ ∞ e)
    {target : ℝ → d6} (htarget : Qf ℝ ∞ target)
    {S : Set ℝ} (hS : Qo S) :
    ∃ Z : Set ℝ, Qo Z ∧ Z ⊆ S ∧ Z =ᵐ[volume] S ∧
      (∀ w : ℝ → ℝ≥0∞, (∫⁻ a in Z, w a) = ∫⁻ a in S, w a) ∧
      (∀ w : ℝ → ℝ, (∫ a in Z, w a) = ∫ a in S, w a) ∧
      ∀ a ∈ Z, ∀ t s : ℝ, e !₂[a, t] = target s →
        Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, t]) →
        LinearIndependent ℝ
          (![deriv target s, fderiv ℝ e !₂[a, t] !₂[0, 1]] :
            Fin 2 → d6) := by
  let Bad : Set ℝ := {a : ℝ | ∃ t s : ℝ,
    e !₂[a, t] = target s ∧
    Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, t]) ∧
    ¬ LinearIndependent ℝ
      (![deriv target s, fderiv ℝ e !₂[a, t] !₂[0, 1]] :
        Fin 2 → d6)}
  have cQm : volume Bad = 0 :=
    uCP e he htarget
  obtain ⟨E, uCQ, hE, hE0⟩ := exists_measurable_superset_of_null cQm
  let Z := S \ E
  have hZS : Z =ᵐ[volume] S := sdiff_null_ae_eq_self hE0
  have arT : volume.restrict Z = volume.restrict S :=
    Measure.restrict_congr_set hZS
  refine ⟨Z, hS.diff hE, sdiff_subset, hZS, ?_, ?_, ?_⟩
  · intro w
    rw [arT]
  · intro w
    rw [arT]
  · intro a ha t s kS hinj
    change a ∈ S \ E at ha
    by_contra hind
    have uCR : a ∈ Bad := ⟨t, s, kS, hinj, hind⟩
    exact ha.2 (uCQ uCR)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uCr
    (K : ℝ) {delta alpha : ℝ} (hdelta : 0 < delta) (bov : delta < 1)
    (aal : 0 ≤ alpha) :
    ∃ R0 : ℝ, 0 < R0 ∧ R0 < 1 / 10 ∧
      ∀ R : ℝ, 0 < R → R ≤ R0 →
        ∀ N : ajz, N.aW9 K →
          ∃ (normal : ℝ → d6)
            (e : d6 → d6) (height : ℝ → ℝ),
            Qf ℝ ∞ normal ∧ Qf ℝ ∞ e ∧ Measurable height ∧
            Function.Periodic normal acA ∧
            (∀ t : ℝ, Function.Periodic (fun a => e !₂[a, t]) acA) ∧
            Function.Periodic height acA ∧
            (∀ a, N.metric.inner (r9 1 a) (normal a) (normal a) = 1 ∧
              N.metric.inner (r9 1 a) (normal a)
                (jV (n := 2) (r9 1) a) = 0 ∧
              0 < inner ℝ (r9 1 a) (normal a)) ∧
            (∀ a, e !₂[a, 0] = r9 1 a) ∧
            (∀ a, Qu (fun t => e !₂[a, t]) (normal a) 0) ∧
            (∀ a, 0 < height a ∧ height a ≤ R ∧
              (∀ t ∈ Ioo (0 : ℝ) (height a), 1 < ‖e !₂[a, t]‖ ∧ ‖e !₂[a, t]‖ < 2) ∧
              e !₂[a, height a] ∈ ap4 ∧
              (height a = R ∨ ‖e !₂[a, height a]‖ = 1 ∨ ‖e !₂[a, height a]‖ = 2)) ∧
            (∀ a, ∃ S I : Set ℝ, IsOpen S ∧ IsOpen I ∧ a ∈ S ∧
              Icc (0 : ℝ) (height a) ⊆ I ∧
              ∀ s ∈ S, N.metric.og (fun t => e !₂[s, t]) I) ∧
            ∀ a, aD1 N.metric N.connection 1 a ≤ alpha →
              ∀ t ∈ Icc (0 : ℝ) (height a),
                (∀ v : d6,
                  (1 - delta) ^ 2 *
                    (aot N.metric 1 a ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
                    N.metric.inner (e !₂[a, t])
                      (fderiv ℝ e !₂[a, t] v) (fderiv ℝ e !₂[a, t] v)) ∧
                Function.Injective (fderiv ℝ e !₂[a, t]) ∧
                (1 - delta) ^ 2 * aot N.metric 1 a ≤
                  N.metric.zR e !₂[a, t] := by
  obtain ⟨R0, hR0, oH6, d7⟩ :=
    uOL K hdelta bov aal
  refine ⟨R0, hR0, oH6, ?_⟩
  intro R hR cHt N hK
  obtain ⟨G, normal, u, hG, hnormal, hu, hn, j6⟩ :=
    uFb N
  have z4 := uOx G j6
  have oH7 := uOw N hn
  have jv9 := uDU G oH7 j6
  obtain ⟨height, ju, kS⟩ := uJe
    hu.continuous hR (fun a => oDE
      (z4 a).1 (z4 a).2 (hn a).2.2)
  have uOM : Function.Periodic height acA :=
    uDW jv9 (fun a =>
      ⟨(kS a).1, (kS a).2.1, (kS a).2.2.1, (kS a).2.2.2.2⟩)
  let e : d6 → d6 := fun z => u (z 0, z 1)
  have he : ContDiff ℝ ∞ e := hu.comp (by fun_prop)
  have himage (a : ℝ) :
      ∀ t ∈ Icc (0 : ℝ) (height a), u (a, t) ∈ ap4 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with hzero | hpos
    · rw [← hzero, (z4 a).1]
      have hnorm : ‖r9 1 a‖ = 1 := by
        have hsq := feK 1 a
        rw [real_inner_self_eq_norm_sq] at hsq
        nlinarith [norm_nonneg (r9 1 a)]
      exact ⟨by rw [hnorm], by simpa only [hnorm] using (by norm_num : (1 : ℝ) ≤ 2)⟩
    · rcases eq_or_lt_of_le ht.2 with hlast | hlt
      · simpa only [hlast] using (kS a).2.2.2.1
      · exact ⟨((kS a).2.2.1 t ⟨hpos, hlt⟩).1.le,
          ((kS a).2.2.1 t ⟨hpos, hlt⟩).2.le⟩
  have ajU (a : ℝ) : ∃ S I : Set ℝ, IsOpen S ∧ IsOpen I ∧ a ∈ S ∧
      Icc (0 : ℝ) (height a) ⊆ I ∧
      ∀ s ∈ S, N.metric.og (fun t => u (s, t)) I := by
    have cQ : height a < 1 := ((kS a).2.1.trans cHt).trans_lt
      (oH6.trans (by norm_num))
    obtain ⟨S, I, hS, hI, ha, hsub, _, ow⟩ :=
      uOt N G hG hnormal hu j6
        cQ (himage a)
    exact ⟨S, I, hS, hI, ha, hsub, ow⟩
  refine ⟨normal, e, height, hnormal, he, ju, oH7, jv9, uOM,
    hn, fun a => (z4 a).1, fun a => (z4 a).2, kS, ajU, ?_⟩
  intro a ha
  obtain ⟨S, I, hS, hI, haS, hsub, ow⟩ := ajU a
  have hbound := d7 (height a) (kS a).1 ((kS a).2.1.trans cHt)
    N 1 (by norm_num) hK u S I hS hI hsub
    (contMDiff_iff_contDiff.mpr hu).contMDiffOn ow (fun s _ => (z4 s).1)
    normal hnormal (fun s => (hn s).1) (fun s => (hn s).2.1)
    (fun s _ => (a4e _ _).trans (z4 s).2.deriv)
    a haS ha (fun t ht =>
      ⟨((kS a).2.2.1 t ht).1.le, ((kS a).2.2.1 t ht).2.le⟩)
  intro t ht
  have hd (v : d6) :
      fderiv ℝ e !₂[a, t] v = fderiv ℝ u (a, t) (v 0, v 1) :=
    uDP (hu.differentiable (by simp) (a, t)) v
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [hd]
    exact (hbound t ht).1 (v 0, v 1)
  · intro v w hvw
    rw [hd, hd] at hvw
    have heq := (hbound t ht).2 hvw
    ext i
    fin_cases i
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  · exact uOu N.metric
      (hu.differentiable (by simp) (a, t)) (hbound t ht).1
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Topology ContDiff Manifold Bundle BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
  [Qd lQ M] [Qi (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Icc a b)}
  {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
set_option maxHeartbeats 1600000 in
theorem t9B
    (ag7 : aVC.{u}) (aoN : aLi.{u})
    (compact : Qe (univ : Set M)) (V : cln F)
    (C : bmm V.flow.geometry Gamma zeta)
    (E : dPD V.flow.geometry C)
    (comparison : h6p F) (hab : a < b)
    {eta : ℝ} (jh : 0 < eta) :
    ∃ T : ℝ, a ≤ T ∧ T < b ∧
      Real.exp (V.flow.geometry.K2 * (b - T)) < 4 / 3 ∧
      ∀ z : abk, ∃ cutoff : ℝ, 0 < cutoff ∧
        ∀ circumference (h : 0 < circumference), circumference < 1 → circumference < cutoff →
          als (F.metric b)
              ((C.solutions circumference h).projected ⟨b, hab.le, le_rfl⟩ z) ≤
            aVD F (als (F.metric a) (C.approximation.family z)) b +
              eta / 2 ∨
            ∀ t ∈ Icc T b, aik (V.flow.geometry.product circumference h).flow
              ((C.solutions circumference h).curve z) t < eta / 2 := by
  classical
  obtain ⟨delta, hdelta, aDT⟩ :=
    t9C ag7 aoN compact V C hab (half_pos jh)
  obtain ⟨B, _hB1, T, hT, hgrowth, r, _hr, _hr1, _hrfloor, _hscale,
    ko, n, step, hstep, j6, oT, fJW⟩ :=
    t9D C E hab hdelta (half_pos jh)
  obtain ⟨error, yJ, acM⟩ := aDT (n + 3)
  let floor := (eta / 2) * Real.exp (-V.flow.geometry.K2 * (b - a))
  have t9E : 0 < floor := mul_pos (half_pos jh) (Real.exp_pos _)
  let aX1 (i : ℕ) := C.a93.constant i / (step / 2) ^ (i + 1)
  have t9F (i : ℕ) : 0 ≤ aX1 i :=
    div_nonneg (C.a93.joN i) (by positivity)
  have hcell (j : Fin n) :
      Icc (a + (j : ℝ) * step + 3 * step / 2)
        (a + (j : ℝ) * step + 7 * step / 2) ⊆ Ioo a b := by
    have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have t9G := mul_le_mul_of_nonneg_right hj hstep.le
    have hj0 : 0 ≤ (j : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hstep.le
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hstart (j : Fin n) : a + (j : ℝ) * step + 3 * step / 2 ∈ Icc a T := by
    have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have t9G := mul_le_mul_of_nonneg_right hj hstep.le
    have hj0 : 0 ≤ (j : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hstep.le
    constructor <;> linarith
  let time (i : ℕ) : Icc a b := ⟨M65.cfL a b step n i,
    M65.t7F hstep.le (j6 ▸ hT.2.le) i⟩
  refine ⟨T, hT.1.le, hT.2, hgrowth, ?_⟩
  intro z
  have j8 (j : Fin n) := t9H aoN compact V C comparison z
    (r := a + (j : ℝ) * step + 3 * step / 2)
    (s := a + (j : ℝ) * step + 7 * step / 2)
    (by linarith) (hcell j) t9E aX1 t9F
    (u := a + ((j : ℝ) + 2) * step) (v := a + ((j : ℝ) + 3) * step)
    (by linarith) (by intro t ht; constructor <;> linarith [ht.1, ht.2]) yJ
  choose cutoff mo cak using j8
  let bounds : Finset ℝ := insert 1 (Finset.univ.image cutoff)
  have hne : bounds.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hpos : ∀ x ∈ bounds, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact zero_lt_one
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact mo j
  refine ⟨bounds.min' hne, hpos _ (Finset.min'_mem _ _), ?_⟩
  intro circumference h hlt cQ
  have fJX (j : Fin n) : circumference < cutoff j :=
    cQ.trans_le (Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
  rcases fJW circumference h hlt z with tO | ⟨jG, good, adX, href, o8⟩
  · exact Or.inr tO
  apply Or.inl
  have t9I (i : ℕ) (_hi : i < n + 3) (hi : i ∈ good.image (fun j => j + 2)) :
      als (F.metric (time (i + 1)))
          ((C.solutions circumference h).projected (time (i + 1)) z) ≤
        cQh F (time i)
          (als (F.metric (time i))
            ((C.solutions circumference h).projected (time i) z)) (time (i + 1)) + error := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hjn : j < n := Finset.mem_range.mp (adX hj)
    let jn : Fin n := ⟨j, hjn⟩
    obtain ⟨_sref, _href, _hsT, _hlen, _henergy, _hjordinary, _hcell, hj⟩ := href j hj
    have hbound := cak jn circumference h hlt (fJX jn)
      (jG _ (hstart jn)) hj
    have hj0 : j + 2 ≤ n + 2 := by omega
    have hj1 : j + 2 + 1 ≤ n + 2 := by omega
    have hc0 : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by norm_num
    have hc1 : ((j + 2 + 1 : ℕ) : ℝ) = (j : ℝ) + 3 := by push_cast; ring
    simpa only [time, M65.cfL, if_pos hj0, if_pos hj1, hc0, hc1] using hbound
  have hfinal := acM circumference h hlt z time (good.image (fun j => j + 2))
    (M65.orU a b step n).1
    (M65.orU a b step n).2
    (fun i hi => M65.t7G hstep.le (j6 ▸ hT.2.le) hi)
    t9I o8.le
  have z5 := (C.solutions circumference h).fHm ⟨le_rfl, hab.le⟩
  rw [z5] at hfinal
  exact hfinal.le
end PoincareMT
end
section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff SchwartzMap ENNReal LineDeriv
namespace PoincareMT.avb
open aqW atB
private theorem oql {E : Type*} {p : ℂ} {K : Set aW}
    (hK : Qe K)
    (hleft : ∀ z ∈ K, bfr p (aoX p z) = z)
    {f g : aW → E} (hfg : f =ᵐ[volume.restrict K] g) :
    (fun w => f (bfr p w)) =ᵐ[
      volume.restrict (aoX p '' K)]
        fun w => g (bfr p w) := by
  let P := aoX p
  let Q := bfr p
  have hP := bWn p
  have hZ : Qe (P '' K) := hK.image hP.continuous
  have aag : volume ({z | f z ≠ g z} ∩ K) = 0 := by
    rw [← Measure.restrict_apply' hK.measurableSet]
    exact hfg
  have himage : volume (P '' ({z | f z ≠ g z} ∩ K)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hP.differentiable (by simp)).differentiableOn aag
  change (volume.restrict (P '' K)) {w | f (Q w) ≠ g (Q w)} = 0
  rw [Measure.restrict_apply' hZ.measurableSet]
  apply measure_mono_null _ himage
  rintro w ⟨hw, z, hz, rfl⟩
  exact ⟨z, ⟨by simpa only [mem_ofPred_eq, Q, P, hleft z hz] using hw, hz⟩, rfl⟩
private theorem t4p {p : ℂ} (hp : ‖p‖ = 1)
    {K : Set aW} (hK : Qe K)
    (hleft : ∀ z ∈ K, bfr p (aoX p z) = z)
    {u : aW → ℝ} (hu : MemLp u 2 (volume.restrict K)) :
    MemLp (fun w => u (bfr p w)) 2
      (volume.restrict (aoX p '' K)) := by
  let P := aoX p
  let Q := bfr p
  have hP := bWn p
  have hinj : InjOn P K := fun x hx y hy hxy => by
    have h := congrArg Q hxy
    dsimp only [Q, P] at h
    rwa [hleft x hx, hleft y hy] at h
  have hJ : ContinuousOn (fun z : aW => Real.exp (-z 1) ^ 2) K := by fun_prop
  let : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have transfer (v : aW → ℝ) (hv : IntegrableOn v K) :
      IntegrableOn (fun w => v (Q w)) (P '' K) := by
    apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hK.measurableSet
      (fun z _ => (hP.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt) hinj _).mpr
    apply (IntegrableOn.continuousOn_mul hJ hv hK).congr
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    dsimp only [Q]
    rw [h5V hp, abs_of_nonneg (sq_nonneg _), hleft z hz]
    rfl
  exact (memLp_two_iff_integrable_sq
    (transfer u (hu.integrable (by norm_num : (1 : ENNReal) ≤ 2))).1).mpr
      (transfer (fun z => u z ^ 2) hu.integrable_sq)
theorem k4U :
    ∃ R : ℝ, 0 < R ∧ ∀ {p : ℂ}, ‖p‖ = 1 → ∀ r : ℝ, 0 < r → r ≤ R →
      let K := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
      let P := aoX p
      let Q := bfr p
      P '' K ⊆ n7 ∧
      (∀ z ∈ K, Q (P z) = z) ∧
      ∀ (u : aW → ℝ) (d : Fin 2 → aW → ℝ) (b : ℝ → ℝ),
        MemLp u 2 (volume.restrict K) →
        (∀ i, MemLp (d i) 2 (volume.restrict K)) →
        (∀ (test : 𝓢(aW, ℝ)) (k : Fin 2),
          (∫ z in K, d k z * test z +
            u z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ k)) =
            -(EuclideanSpace.basisFun (Fin 2) ℝ 1) k *
              ∫ s in (-r)..r, b s * test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0)) →
        let D := fun i w => ∑ k : Fin 2,
          ((fderiv ℝ P (Q w) (EuclideanSpace.basisFun (Fin 2) ℝ k)) i /
            Real.exp (-(Q w) 1) ^ 2) * d k (Q w)
        MemLp (fun w => u (Q w)) 2 (volume.restrict (P '' K)) ∧
        (∀ i, MemLp (D i) 2 (volume.restrict (P '' K))) ∧
        ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2),
          (∫ w in P '' K, D i w * test w +
            u (Q w) * fderiv ℝ test w (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
            ∫ s in (-r)..r, b s *
              test (P (s • EuclideanSpace.basisFun (Fin 2) ℝ 0)) *
                P (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) i := by
  obtain ⟨R, hR, hpush⟩ := t4h
  refine ⟨R, hR, ?_⟩
  intro p hp r hr hrR
  obtain ⟨hcap, hleft, h6a⟩ := hpush hp r hr hrR
  refine ⟨hcap, hleft, ?_⟩
  intro u d b hu hd alh
  let K := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
  let P := aoX p
  let Q := bfr p
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hK : IsCompact K := (isCompact_closedBall (0 : aW) r).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  let U := hu.toLp u
  let V (i : Fin 2) := (hd i).toLp (d i)
  have hU : U =ᵐ[volume.restrict K] u := hu.coeFn_toLp
  have hV (i : Fin 2) : V i =ᵐ[volume.restrict K] d i := (hd i).coeFn_toLp
  have alR (test : 𝓢(aW, ℝ)) (i : Fin 2) :
      (∫ z in K, V i z * test z + U z * fderiv ℝ test z (e i)) =
        -(e 1) i * ∫ s in (-r)..r, b s * test (s • e 0) := by
    rw [← alh test i]
    apply integral_congr_ae
    filter_upwards [hU, hV i] with z hz hd'
    rw [hz, hd']
  obtain ⟨huZ, hdZ, t4q⟩ := h6a U V b alR
  have hUQ := oql hK hleft hU
  have hVQ (i : Fin 2) := oql hK hleft (hV i)
  let D := fun i w => ∑ k : Fin 2,
    ((fderiv ℝ P (Q w) (e k)) i / Real.exp (-(Q w) 1) ^ 2) * d k (Q w)
  have hD (i : Fin 2) : (fun w => ∑ k : Fin 2,
      ((fderiv ℝ P (Q w) (e k)) i / Real.exp (-(Q w) 1) ^ 2) * V k (Q w))
        =ᵐ[volume.restrict (P '' K)] D i := by
    filter_upwards [ae_all_iff.mpr hVQ] with w hw
    simp only [D, Q, hw]
  refine ⟨huZ.ae_eq hUQ, fun i => (hdZ i).ae_eq (hD i), ?_⟩
  intro test i
  rw [← t4q test i]
  apply integral_congr_ae
  filter_upwards [hUQ, hD i] with w hu' hd'
  rw [hu', hd']
private theorem midpoint_mem {ρ : ℝ} {a b : lQ}
    (ha : a ∈ closedBall 0 ρ) (hb : b ∈ closedBall 0 ρ) :
    (1 / 2 : ℝ) • (a + b) ∈ closedBall 0 ρ := by
  simpa only [smul_add] using (convex_closedBall (0 : lQ) ρ) ha hb
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
private theorem k4V {N : ℕ}
    {g : lQ → EuclideanSpace ℝ (Fin N)}
    {v d : ℝ → lQ} {r ρ C : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hv : AbsolutelyContinuousOnInterval v 0 Real.pi)
    (hg : ContDiffOn ℝ 1 g (ball 0 (2 * ρ)))
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
      v t - v s = ∫ θ in s..t, d θ)
    (hD : ∀ y ∈ closedBall (0 : lQ) ρ, ‖fderiv ℝ g y‖ ≤ C)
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
  have h0 : m ∈ closedBall 0 ρ := midpoint_mem
    (hvb ⟨le_rfl, Real.pi_pos.le⟩) (hvb ⟨Real.pi_pos.le, le_rfl⟩)
  have hDL (y : lQ) (hy : y ∈ closedBall 0 ρ) :
      ‖fderiv ℝ (L ∘ g) y‖ ≤ ‖L‖ * C := by
    have hym : y ∈ ball (0 : lQ) (2 * ρ) :=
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
private theorem oqm {N : ℕ} {K : Set aW}
    {u d : aW → Qa ℝ (Fin N)}
    (hu : MemLp u 2 (volume.restrict K)) (hd : MemLp d 2 (volume.restrict K))
    (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N) :
    IntegrableOn (fun z => d z j * test z +
      u z j * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) K := by
  have h1 := (hd.eval_piLp j).integrable_mul ((test.memLp 2 volume).restrict K)
  have h2 := (hu.eval_piLp j).integrable_mul
    (((∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} test).memLp 2 volume).restrict K)
  simpa +instances only [Pi.add_apply, Pi.mul_apply, IntegrableOn,
    SchwartzMap.lineDerivOp_apply_eq_fderiv] using! h1.add h2
open Classical in
theorem t4r
    {M : Type*} [TopologicalSpace M] {N : ℕ}
    {e : M → EuclideanSpace ℝ (Fin N)} {γ : q9 → M}
    (he : Continuous e) (hγ : Continuous γ) :
    ∃ R : ℝ, 0 < R ∧ R < Real.pi ∧
      ∀ (F : awE e γ) {p : ℂ} (hp : ‖p‖ = 1), ∀ r : ℝ, 0 < r → r ≤ R →
      let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
      let P := aoX p
      let Q := bfr p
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
        let q := fun w => aYN A r m v 0 (Q w)
        let D := fun i w => F.derivative i w + WithLp.toLp 2 (fun j =>
          ∑ k : Fin 2, ((fderiv ℝ P (Q w) (EuclideanSpace.basisFun (Fin 2) ℝ k)) i /
            Real.exp (-(Q w) 1) ^ 2) *
              (aTu (e ∘ A) r m v d 0 k (Q w) j -
                aW7 F p k (Q w) j))
        ∃ G : awE e γ, G.parameter = B ∧
          (∀ z ∈ P '' S, G.value z = q z) ∧
          (∀ z ∉ P '' S, G.value z = F.value z) ∧
          ∀ i, G.derivative i =ᵐ[volume.restrict n7]
            (P '' S).piecewise (D i) (fun z => F.derivative i z) := by
  classical
  obtain ⟨R0, hR0, hpush⟩ := k4U
  let R := min R0 (Real.pi / 2)
  have hR : 0 < R := lt_min hR0 (half_pos Real.pi_pos)
  have hRπ : R < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  refine ⟨R, hR, hRπ, ?_⟩
  intro F p hp r hr hrR
  dsimp only
  intro A v d ρ C hρ hC hv hg hvb hd hinc hD dPA dPB B hB hmatch hdiam t4s
  let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
  let P := aoX p
  let Q := bfr p
  let m := (1 / 2 : ℝ) • (v 0 + v Real.pi)
  let newValue := aYN A r m v 0
  let newField := aTu (e ∘ A) r m v d 0
  let u := fun z => e (newValue z) - e (F.value (P z))
  let df := fun i z => newField i z - aW7 F p i z
  let b := fun s => e (A (bmy r (v 0) (v Real.pi) s)) -
    e (γ (F.parameter (aNK hp s)))
  let Z := P '' S
  let basis := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨hcap, hleft, h6a⟩ := hpush hp r hr (hrR.trans (min_le_left _ _))
  have hS : IsCompact S := (isCompact_closedBall (0 : aW) r).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have hZ : IsCompact Z := hS.image (bWn p).continuous
  have hright (w : aW) (hw : w ∈ Z) : P (Q w) = w := by
    obtain ⟨z, hz, rfl⟩ := hw
    dsimp only [P, Q]
    rw [hleft z hz]
  have h0 : m ∈ closedBall 0 ρ := midpoint_mem
    (hvb ⟨le_rfl, Real.pi_pos.le⟩) (hvb ⟨Real.pi_pos.le, le_rfl⟩)
  have hvc : ContinuousOn v (Icc (0 : ℝ) Real.pi) := by
    simpa only [uIcc_of_le Real.pi_pos.le] using hv.continuousOn
  have eHE := eMj hr hρ hC hvc hg h0 hvb hd hD (0 : aW)
  have k4W : MemLp (fun z => e (newValue z)) 2 (volume.restrict S) := eHE.1
  have oqn (i : Fin 2) : MemLp (newField i) 2 (volume.restrict S) := eHE.2 i
  have hu : MemLp u 2 (volume.restrict S) := k4W.sub dPA
  have hdf (i : Fin 2) : MemLp (df i) 2 (volume.restrict S) := (oqn i).sub (dPB i)
  have csB : ContinuousOn b (Icc (-r) r) := by
    have hn : EqOn (fun s => e (A (bmy r (v 0) (v Real.pi) s)))
        (fun s => e (γ (B (aNK hp s)))) (Icc (-r) r) :=
      fun s hs => congrArg e (hdiam s hs)
    have hc : Continuous (aNK hp) :=
      (((bWn p).continuous.comp
        (continuous_id.smul continuous_const)).subtype_mk _)
    exact (((he.comp (hγ.comp B.continuous)).comp hc).continuousOn.congr hn).sub
      (((he.comp (hγ.comp F.parameter.continuous)).comp hc).continuousOn)
  have alh (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N) :
      (∫ z in S, df i z j * test z + u z j * fderiv ℝ test z (basis i)) =
        -(basis 1) i * ∫ s in (-r)..r, b s j * test (s • basis 0) := by
    have hnew := k4V hr hρ hC hv hg hvb hd hinc hD
      test (test.smooth 1) i j
    change (∫ z in S, newField i z j * test z +
      e (newValue z) j * fderiv ℝ test z (basis i)) =
        r * (∫ θ in (0 : ℝ)..Real.pi,
          e (A (v θ)) j * test (r • Proofs.lT.lO θ) * Proofs.lT.lO θ i) -
        (basis 1) i * ∫ s in (-r)..r,
          e (A (bmy r (v 0) (v Real.pi) s)) j * test (s • basis 0) at hnew
    have t4t := oqm k4W (oqn i) test i j
    have t4u := oqm dPA (dPB i) test i j
    have heq : (fun z => df i z j * test z + u z j * fderiv ℝ test z (basis i)) =
        fun z => (newField i z j * test z + e (newValue z) j * fderiv ℝ test z (basis i)) -
          (aW7 F p i z j * test z +
            e (F.value (P z)) j * fderiv ℝ test z (basis i)) := by
      funext z
      simp only [df, u, PiLp.sub_apply]
      ring
    rw [heq, integral_sub t4t t4u, hnew, t4s test i j]
    have hc : Continuous (aNK hp) :=
      (((bWn p).continuous.comp
        (continuous_id.smul continuous_const)).subtype_mk _)
    have t4v : Continuous (fun s => e (γ (F.parameter (aNK hp s))) j *
        test (s • basis 0)) :=
      ((EuclideanSpace.proj j).continuous.comp (he.comp (hγ.comp
        (F.parameter.continuous.comp hc)))).mul
          (test.continuous.comp (continuous_id.smul continuous_const))
    have hbI : IntervalIntegrable (fun s => b s j * test (s • basis 0)) volume (-r) r :=
      (ContinuousOn.mul
        ((EuclideanSpace.proj j).continuous.comp_continuousOn csB)
        (test.continuous.comp (continuous_id.smul continuous_const)).continuousOn
        ).intervalIntegrable_of_Icc (by linarith)
    have hsplit : (∫ s in (-r)..r,
        e (A (bmy r (v 0) (v Real.pi) s)) j * test (s • basis 0)) =
          (∫ s in (-r)..r, b s j * test (s • basis 0)) +
            ∫ s in (-r)..r, e (γ (F.parameter (aNK hp s))) j *
              test (s • basis 0) := by
      rw [← intervalIntegral.integral_add hbI (t4v.intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro s _
      simp only [b, PiLp.sub_apply]
      ring
    rw [hsplit]
    ring
  have fdZ (j : Fin N) := h6a (fun z => u z j) (fun i z => df i z j)
    (fun s => b s j) (hu.eval_piLp j) (fun i => (hdf i).eval_piLp j)
      (fun test i => alh test i j)
  let delta := fun i w => WithLp.toLp 2 (fun j : Fin N =>
    ∑ k : Fin 2, ((fderiv ℝ P (Q w) (basis k)) i / Real.exp (-(Q w) 1) ^ 2) * df k (Q w) j)
  let D := fun i w => F.derivative i w + delta i w
  let q := fun w => newValue (Q w)
  have hq : MemLp (fun w => e (q w)) 2 (volume.restrict Z) :=
    MemLp.of_eval_piLp (fun j => t4p hp hS hleft (k4W.eval_piLp j))
  have hdelta (i : Fin 2) : MemLp (delta i) 2 (volume.restrict Z) :=
    MemLp.of_eval_piLp (fun j => (fdZ j).2.1 i)
  have hDL (i : Fin 2) : MemLp (D i) 2 (volume.restrict Z) :=
    ((Lp.memLp (F.derivative i)).mono_measure
      (Measure.restrict_mono_set volume hcap)).add (hdelta i)
  apply F.k30 he hγ hZ hcap q D hq hDL B hB
  intro test i j
  have aPM := op0 hp
  let puncture : q9 := ⟨-Complex.orthonormalBasisOneI.repr p, by
    rw [norm_neg, LinearIsometryEquiv.norm_map, hp]⟩
  have k4X (s : ℝ) : aNK hp s = aKb puncture s := aPM s
  have hmatch' (z : q9) (hz : z ∉ aKb puncture '' Icc (-r) r) :
      B z = F.parameter z := by
    apply hmatch z
    simpa only [show aNK hp = aKb puncture from funext aPM] using hz
  have agL := t3h e γ puncture (hrR.trans_lt hRπ)
    F.parameter B hmatch' test i j
  have heq : (∫ t in Icc (-Real.pi) Real.pi,
      (e (γ (B (al7 t))) j - e (γ (F.parameter (al7 t))) j) *
        b5r test i t) =
      ∫ s in (-r)..r, b s j * test (P (s • basis 0)) * P (s • basis 0) i := by
    rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      ← integral_Icc_eq_integral_Ioc]
    calc
      _ = ∫ s in Icc (-r) r,
          (e (γ (B (aKb puncture s))) j -
            e (γ (F.parameter (aKb puncture s))) j) *
              test (aKb puncture s) * (aKb puncture s : aW) i := by
        simpa only [b5r, al7, mul_assoc] using agL
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro s hs
        dsimp only
        rw [← k4X s, ← hdiam s hs]
        rfl
  calc
    _ = ∫ w in Z, delta i w j * test w +
        u (Q w) j * fderiv ℝ test w (basis i) := by
      apply setIntegral_congr_fun hZ.measurableSet
      intro w hw
      simp only [D, q, u, PiLp.add_apply, PiLp.sub_apply, hright w hw]
      ring
    _ = ∫ s in (-r)..r, b s j * test (P (s • basis 0)) * P (s • basis 0) i :=
      (fdZ j).2.2 test i
    _ = _ := heq.symm
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap InnerProductSpace
namespace PoincareMT.atO
open aqW
theorem k3x {M : Type*} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {U : Set aW}
    (F : atO e U) (hU : IsOpen U) (x0 : aW)
    {R β Λ : ℝ} (hR : 0 < R) (hRU : closedBall x0 R ⊆ U)
    (hβ : 0 < β) (hΛ : 0 ≤ Λ)
    (hE : ∀ x ∈ closedBall x0 (R / 2), ∀ r : ℝ, 0 < r → r ≤ R / 2 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖F.derivative i z‖ ^ 2) ≤ Λ * r ^ (2 * β)) :
    ∃ (v : aW → Qa ℝ (Fin N)) (H : ℝ), 0 < H ∧
      Ql v (closedBall x0 (R / 8)) ∧
      (v =ᵐ[volume.restrict (closedBall x0 (R / 8))] fun z => e (F.value z)) ∧
      ∀ x ∈ closedBall x0 (R / 8), ∀ y ∈ closedBall x0 (R / 8),
        ‖v y - v x‖ ≤ H * dist y x ^ β := by
  classical
  obtain ⟨θ, hθc, hθU, hθ⟩ := eqh hU x0 hR.le hRU
  choose u d hu hd hw using fun j : Fin N => F.fJi j θ hθc hθU
  have jU (j : Fin N) (x : aW) (hx : x ∈ closedBall x0 (R / 4))
      (r : ℝ) (hr : r ∈ Ioc 0 (R / 4)) :
      (∫ z in closedBall x r, ∑ i : Fin 2, (d j i z) ^ 2) ≤ Λ * r ^ (2 * β) := by
    have hsub : closedBall x r ⊆ closedBall x0 R :=
      closedBall_subset_closedBall' (by
        have hx' : dist x x0 ≤ R / 4 := hx
        linarith [hr.2])
    have adD (i : Fin 2) : d j i =ᵐ[volume.restrict (closedBall x r)]
        fun z => F.derivative i z j := by
      filter_upwards [ae_restrict_of_ae (hd j i),
        ae_restrict_mem isClosed_closedBall.measurableSet] with z hz hzr
      rw [hz, (hθ z (hsub hzr)).2.1, (hθ z (hsub hzr)).2.2]
      simp only [one_mul, zero_apply, zero_mul, add_zero]
    have hEq : (∫ z in closedBall x r, ∑ i : Fin 2, (d j i z) ^ 2) =
        ∫ z in closedBall x r, ∑ i : Fin 2, (F.derivative i z j) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr adD] with z hz
      simp only [hz]
    have hdi (i : Fin 2) :=
      F.a0B i (closedBall x r) (isCompact_closedBall x r) (hsub.trans hRU)
    have hvec : IntegrableOn (fun z => ∑ i : Fin 2, ‖F.derivative i z‖ ^ 2)
        (closedBall x r) := by
      apply integrable_finsetSum
      intro i _
      exact (hdi i).norm.integrable_sq
    have hscalar : IntegrableOn (fun z => ∑ i : Fin 2, (F.derivative i z j) ^ 2)
        (closedBall x r) := by
      apply integrable_finsetSum
      intro i _
      exact ((hdi i).eval_piLp j).integrable_sq
    rw [hEq]
    refine (integral_mono_ae hscalar hvec ?_).trans
      (hE x (closedBall_subset_closedBall (by linarith) hx) r hr.1 (by linarith [hr.2]))
    filter_upwards with z
    apply Finset.sum_le_sum
    intro i _
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (PiLp.norm_apply_le (F.derivative i z) j)
  have hscalar (j : Fin N) :
      ∃ (v : aW → ℝ) (H : ℝ), 0 < H ∧ Ql v (closedBall x0 (R / 8)) ∧
        (v =ᵐ[volume.restrict (closedBall x0 (R / 8))] u j) ∧
        ∀ x ∈ closedBall x0 (R / 8), ∀ y ∈ closedBall x0 (R / 8),
          |v y - v x| ≤ H * dist y x ^ β := by
    simpa only [show R / 4 / 2 = R / 8 by ring] using
      tXX                                  (u j) (d j) (hw j) x0 hΛ hβ
        (show 0 < R / 4 by positivity) (jU j)
  choose v H hH hv eMa aru using hscalar
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let V : aW → Qa ℝ (Fin N) := fun z => ∑ j, v j z • b j
  have hsum : 0 ≤ ∑ j, H j := Finset.sum_nonneg (fun j _ => (hH j).le)
  refine ⟨V, 1 + ∑ j, H j, by positivity, ?_, ?_, ?_⟩
  · exact continuousOn_finsetSum _ (fun j _ => (hv j).smul continuousOn_const)
  · have tYc (j : Fin N) : v j =ᵐ[volume.restrict (closedBall x0 (R / 8))]
        fun z => e (F.value z) j := by
      filter_upwards [eMa j, ae_restrict_of_ae (hu j),
        ae_restrict_mem isClosed_closedBall.measurableSet] with z hz hzu hzr
      rw [hz, hzu, (hθ z (closedBall_subset_closedBall (by linarith) hzr)).2.1, one_mul]
    filter_upwards [ae_all_iff.mpr tYc] with z hz
    change (∑ j, v j z • b j) = e (F.value z)
    simp only [hz]
    exact b.sum_repr (e (F.value z))
  · intro x hx y hy
    have heq : V y - V x = ∑ j, (v j y - v j x) • b j := by
      simp only [V, sub_smul, Finset.sum_sub_distrib]
    rw [heq]
    calc
      ‖∑ j, (v j y - v j x) • b j‖ ≤ ∑ j, ‖(v j y - v j x) • b j‖ := norm_sum_le _ _
      _ = ∑ j, |v j y - v j x| := by
        simp only [norm_smul, Real.norm_eq_abs, b.norm_eq_one, mul_one]
      _ ≤ ∑ j, H j * dist y x ^ β :=
        Finset.sum_le_sum (fun j _ => aru j x hx y hy)
      _ = (∑ j, H j) * dist y x ^ β := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + ∑ j, H j) * dist y x ^ β :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
theorem tXu
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M] {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {U : Set aW}
    (F : atO e U) (g : RiemannianMetric 3 M)
    (he : Qn (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qe (univ : Set M))
    (hU : IsOpen U) (hmin : czI g F)
    (x0 : aW) {R : ℝ} (hR : 0 < R) (hRU : closedBall x0 R ⊆ U) :
    ∃ (v : aW → Qa ℝ (Fin N)) (β H : ℝ),
      0 < β ∧ β < 1 ∧ 0 < H ∧ Ql v (closedBall x0 (R / 8)) ∧
      (v =ᵐ[volume.restrict (closedBall x0 (R / 8))] fun z => e (F.value z)) ∧
      ∀ x ∈ closedBall x0 (R / 8), ∀ y ∈ closedBall x0 (R / 8),
        ‖v y - v x‖ ≤ H * dist y x ^ β := by
  obtain ⟨β, Λ, hβ, hβ1, hΛ, avF⟩ :=
    F.on2 g he hinj hemb compact hU hmin x0 hR hRU
  obtain ⟨v, H, hH, hv, hAE, aru⟩ :=
    F.k3x hU x0 hR hRU hβ hΛ.le avF
  exact ⟨v, β, H, hβ, hβ1, hH, hv, hAE, aru⟩
end PoincareMT.atO
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Bundle Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aKP
variable {P E : Type*} [Qh P] [NormedSpace ℝ P]
  [Qh E] [NormedSpace ℝ E]
theorem osq (f : P × (ℝ × ℝ) → E) (z : P × (ℝ × ℝ))
    (hf : Qv ℝ f z) :
    Qu (fun x => f (z.1, (x, z.2.2)))
      (fderiv ℝ f z (0, (1, 0))) z.2.1 := by
  have w8 : Qu (fun x : ℝ => (z.1, (x, z.2.2))) (0, (1, 0)) z.2.1 :=
    (hasDerivAt_const z.2.1 z.1).prodMk
      ((hasDerivAt_id z.2.1).prodMk (hasDerivAt_const z.2.1 z.2.2))
  simpa only [Function.comp_def, Prod.eta] using
    hf.hasFDerivAt.comp_hasDerivAt z.2.1 w8
theorem osr (f : P × (ℝ × ℝ) → E)
    (U : Set (P × (ℝ × ℝ))) (hU : IsOpen U) (hf : Qj ℝ ∞ f U) :
    Qj ℝ ∞ (fun z => fderiv ℝ f z (0, (1, 0))) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
variable {M : Type*} [Qb M] [Qd lQ M]
  [Qi (𝓡 3) ∞ M] [T2Space M] {a b : ℝ}
theorem t79 (F : bY 3 M (Icc a b))
    (c : P × (ℝ × ℝ) → M) (U : Set (P × (ℝ × ℝ))) (hU : IsOpen U)
    (aLS : ∀ z ∈ U, z.2.2 ∈ Icc a b)
    (hc : Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞ c U)
    (Y : (z : P × (ℝ × ℝ)) → Qk (𝓡 3) (c z))
    (hY : Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3).tangent ∞
      (fun z => (⟨c z, Y z⟩ : TangentBundle (𝓡 3) M)) U) :
    Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3).tangent ∞
      (fun z => (⟨c z,
        adf (F.connection z.2.2)
          (fun x => c (z.1, (x, z.2.2))) (fun x => Y (z.1, (x, z.2.2))) z.2.1⟩ :
            TangentBundle (𝓡 3) M)) U := by
  intro z0 hz0
  let : Qh (lQ →L[ℝ] lQ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (lQ →L[ℝ] lQ) := ContinuousLinearMap.toNormedSpace
  let : Qh (lQ →L[ℝ] lQ →L[ℝ] lQ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (lQ →L[ℝ] lQ →L[ℝ] lQ) :=
    ContinuousLinearMap.toNormedSpace
  let p := c z0
  let e := chartAt lQ p
  let V := U ∩ c ⁻¹' e.source
  have hV : IsOpen V := hc.continuousOn.isOpen_inter_preimage hU e.open_source
  have hzV : z0 ∈ V := ⟨hz0, mem_chart_source lQ p⟩
  have he : Qg (𝓡 3) (𝓡 3) ∞ e e.source := contMDiffOn_chart
  have hi : Qg (𝓡 3) (𝓡 3) ∞ e.symm e.target := contMDiffOn_chart_symm
  let q : P × (ℝ × ℝ) → lQ := fun z => e (c z)
  let W : P × (ℝ × ℝ) → lQ :=
    fun z => mfderiv (𝓡 3) (𝓡 3) e (c z) (Y z)
  let G : ℝ × lQ → lQ →L[ℝ] lQ →L[ℝ] lQ :=
    fun z => M04.axl (F.connection z.1) e z.2
  let B : P × (ℝ × ℝ) → lQ := fun z =>
    fderiv ℝ W z (0, (1, 0)) +
      G (z.2.2, q z) (fderiv ℝ q z (0, (1, 0))) (W z)
  let A := fun z : P × (ℝ × ℝ) => adf
    (F.connection z.2.2) (fun x => c (z.1, (x, z.2.2)))
      (fun x => Y (z.1, (x, z.2.2))) z.2.1
  have hq : Qj ℝ ∞ q V :=
    (he.comp (hc.mono inter_subset_left) (fun z hz => hz.2)).contDiffOn
  have hW : Qj ℝ ∞ W V := by
    have h := (Proofs.M09.cP9 p).comp
      (hY.mono inter_subset_left) (fun z hz => hz.2)
    exact h.contDiffOn.snd
  have hG : Qj ℝ ∞ G (Icc a b ×ˢ e.target) :=
    oY.h6v F p
  have hcoeff : Qj ℝ ∞ (fun z : P × (ℝ × ℝ) => G (z.2.2, q z)) V :=
    hG.comp (contDiffOn_snd.snd.prodMk hq)
      (fun z hz => ⟨aLS z hz.1, e.map_source hz.2⟩)
  have hB : Qj ℝ ∞ B V :=
    (osr W V hV hW).add
      ((hcoeff.clm_apply (osr q V hV hq)).clm_apply hW)
  have aae (z : P × (ℝ × ℝ)) (hz : z ∈ V) :
      mfderiv (𝓡 3) (𝓡 3) e (c z) (A z) = B z := by
    have sO : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, P × (ℝ × ℝ))
        (fun x : ℝ => (z.1, (x, z.2.2))) z.2.1 :=
      ((differentiableAt_const z.1).prodMk
        (differentiableAt_id.prodMk (differentiableAt_const z.2.2))).mdifferentiableAt
    have aak : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3)
        (fun x => c (z.1, (x, z.2.2))) z.2.1 := by
      simpa only [Function.comp_def, Prod.eta] using
        ((hc.contMDiffAt (hU.mem_nhds hz.1)).mdifferentiableAt (by simp)).comp z.2.1 sO
    let S := (fun x : ℝ => (z.1, (x, z.2.2))) ⁻¹' V
    have hS : IsOpen S := hV.preimage
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have hcongr := oY.bsN (F.connection z.2.2)
      (γ := fun x => c (z.1, (x, z.2.2))) (Y := fun x => Y (z.1, (x, z.2.2)))
      (Z := fun x => Proofs.M09.aaf p (W (z.1, (x, z.2.2)))
        (c (z.1, (x, z.2.2)))) (x := z.2.1) (by
        filter_upwards [hS.mem_nhds hz] with x hx
        exact (Proofs.M09.bms p _ _ hx.2).symm)
    change mfderiv (𝓡 3) (𝓡 3) e (c z)
      (adf (F.connection z.2.2)
        (fun x => c (z.1, (x, z.2.2))) (fun x => Y (z.1, (x, z.2.2))) z.2.1) = _
    rw [hcongr, oY.fIH (F.connection z.2.2) p
      (gamma := fun x => c (z.1, (x, z.2.2))) (x := z.2.1) aak hz.2 hS hz
      (fun x => W (z.1, (x, z.2.2)))
      (hW.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
        (fun x hx => hx))]
    rw [(osq W z
      ((hW.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp))).deriv]
    have aev := Proofs.M09.bOK p
      (fun x => c (z.1, (x, z.2.2))) z.2.1 (fderiv ℝ q z (0, (1, 0))) hz.2 aak
      (osq q z
        ((hq.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)))
    rw [← aev]
    erw [M04.cZC he hi hz.2]
  have zW := (Proofs.M09.gsq p).comp
    (hq.prodMk hB).contMDiffOn (fun z hz => ⟨e.map_source hz.2, mem_univ _⟩)
  have adD : Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3).tangent ∞
      (fun z => (⟨c z, A z⟩ : TangentBundle (𝓡 3) M)) V := by
    apply zW.congr
    intro z hz
    change (⟨c z, A z⟩ : TangentBundle (𝓡 3) M) =
      Proofs.M09.dO8 p (q z, B z)
    rw [← aae z hz]
    exact (Proofs.M09.eLQ p
      (⟨c z, A z⟩ : TangentBundle (𝓡 3) M) hz.2).symm
  exact (adD.contMDiffAt (hV.mem_nhds hzV)).contMDiffWithinAt
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Bundle
open scoped Manifold ContDiff Topology unitInterval
universe u
namespace PoincareMT
open u9 Proofs.lT
theorem odU
    {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
    [Qd lQ M] [Qi (𝓡 3) ∞ M]
    {a b : ℝ} (F : bY 3 M (Icc a b))
    (hcompact : Qe (univ : Set M)) (cZh : dOo.{u})
    (G : bbY F)
    {Gamma : C(abk, yW (M := M))} {zeta : ℝ}
    (A : cGY F Gamma zeta)
    (circumference : ℝ) (a0x : 0 < circumference) :
    Nonempty (ept (G.product circumference a0x) A) := by
  classical
  let P := G.product circumference a0x
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : Fact (0 < circumference) := ⟨a0x⟩
  let z0 : abk := ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩
  let : Nonempty M := ⟨qo (A.family z0) 0⟩
  let kWX : Metric.sphere (0 : lQ) 1 ≃ₜ abk :=
    Homeomorph.setCongr (by ext z; exact mem_sphere_zero_iff_norm)
  let : CompactSpace abk := kWX.compactSpace
  have cPS : Qe (univ : Set P.charts.Point) := isCompact_univ
  have hab : a < b := by
    obtain ⟨s, hs, t, ht, hne⟩ := F.nontrivial
    by_contra! h
    apply hne
    linarith [hs.1, hs.2, ht.1, ht.2]
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  let L := fHn P.flow cPS
  have af6 : awg P.flow G.K0 G.K1 G.K2 :=
    G.cPJ circumference a0x
  have hest (T : ℝ) (hT : a < T) (_hTb : T ≤ b)
      (c : ℝ → ℝ → P.charts.Point) (hc : akG P.flow c (Icc a T)) :
      dlE P.flow c T G.K0 G.K1 G.K2 :=
    jph cZh P.flow cPS L G.nonnegative.1
      G.nonnegative.2.1 G.nonnegative.2.2 af6 c hc hT
  have ahv := oeD P L G.nonnegative.1
    G.nonnegative.2.1 G.nonnegative.2.2 af6 hest
  let gamma : abk → ℝ → P.charts.Point :=
    fun z => aOo P (qo (A.family z))
  have p8 (z : abk) : Function.Periodic (gamma z) c9 := by
    apply jo9 P
    exact bEE (A.family z)
  have oD (z : abk) : Qn 𝓘(ℝ, ℝ) (𝓡 (3 + 1)) ∞ (gamma z) :=
    jo7 P le_rfl (A.dOn z)
  have kXm (z : abk) : aKM P (gamma z) a :=
    kWW P ((A.dOn z).mdifferentiable (by simp)) a
  choose c hc oC hi a0y using fun z => ahv (gamma z) (p8 z) (oD z) (kXm z)
  let c0 : abk → ℝ → ℝ → P.charts.Point := fun z x _ => gamma z x
  obtain ⟨nu0, V0, B0, m, R0, cPO, hV0, hB0, hm, hR0, z5⟩ :=
    tCM F hcompact A P
  have oM (z : abk) :
      oc P.flow (c z) a = oc P.flow (c0 z) a :=
    funext fun x => d5e P.flow (oC z) (x := x)
  have tDa (z : abk) (x : ℝ) :
      nu0 ≤ oc P.flow (c z) a x ∧ oc P.flow (c z) a x ≤ V0 := by
    rw [oM z]
    exact ⟨(z5 z x).1, (z5 z x).2.1⟩
  have tDb (z : abk) (x : ℝ) :
      |deriv (oc P.flow (c z) a) x| ≤ B0 := by
    rw [oM z]
    exact (z5 z x).2.2.1
  let C := aAS G.K0 G.K1 G.K2
  have hC : 0 ≤ C := by
    have h0 := G.nonnegative.1
    have h1 := G.nonnegative.2.1
    have h2 := G.nonnegative.2.2
    dsimp only [C, aAS, aPK]
    positivity
  let coeff := C * Real.exp (G.K2 * (b - a)) / m
  have hcoeff : 0 ≤ coeff := by dsimp only [coeff]; positivity
  let K := (R0 + coeff * (b - a)) * Real.exp ((C + G.K2) * (b - a))
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (add_nonneg hR0 (mul_nonneg hcoeff (sub_nonneg.mpr hab.le)))
      (Real.exp_pos _).le
  have acn (z : abk) (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      ah2 P.flow (c z) t x ≤ K := by
    have hmin (y : ℝ) : m ≤ aoD P (c z) a y := by
      rw [kXn P (c := c z) (d := c0 z) (oC z)]
      exact (z5 z y).2.2.2.1
    have hmax (y : ℝ) : bml P (c z) 1 a y ≤ R0 := by
      rw [oeE P (c := c z) (d := c0 z) (oC z)]
      exact (z5 z y).2.2.2.2
    have hbound := kXo P L (c z) (b0q (hc z)) hab
      G.nonnegative.1 G.nonnegative.2.1 G.nonnegative.2.2 af6
      (hest b hab le_rfl (c z) (b0q (hc z))) hm hmin hmax t ht x
    apply hbound.trans
    have htime : t - a ≤ b - a := sub_le_sub_right ht.2 a
    have hsum : R0 + coeff * (t - a) ≤ R0 + coeff * (b - a) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left htime hcoeff)
    have hexp : Real.exp ((C + G.K2) * (t - a)) ≤
        Real.exp ((C + G.K2) * (b - a)) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left htime (add_nonneg hC G.nonnegative.2.2))
    exact mul_le_mul hsum hexp (Real.exp_pos _).le
      (add_nonneg hR0 (mul_nonneg hcoeff (sub_nonneg.mpr hab.le)))
  have tDc (z : abk) (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      abB P.flow (c z) t x ≤ K ^ 2 := by
    rw [← oY.bLo]
    have hbound := acn z t ⟨ht.1.le, ht.2.le⟩ x
    simpa only [pow_two] using
      mul_le_mul hbound hbound (oY.bIe P.flow (c z) t x) hK
  obtain ⟨N, e, he, kWY, kWZ⟩ :=
    exists_embedding_euclidean_of_compact («I» := 𝓡 (3 + 1)) (M := P.charts.Point)
  obtain ⟨U, rho, hU, heU, jD, bEJ, _hmin, _hunique⟩ :=
    czj e kWY he kWZ
  let W := Qa ℝ (Fin N)
  obtain ⟨hj0, hj1, hj2⟩ := oem F hcompact A P he
  let Z := ULift.{u} abk
  let kXp : Z ≃ₜ abk := Homeomorph.ulift
  let : CompactSpace Z := kXp.symm.compactSpace
  have hdown : Qc (fun z : Z => z.down) := kXp.continuous
  have hup : Qc (fun z : abk => (ULift.up z : Z)) :=
    kXp.symm.continuous
  have oeF (z : abk) :
      (fun x => e (c z x a)) = fun x => e (gamma z x) :=
    funext fun x => congrArg e (oC z x)
  have hz0 : Qc (fun z : Z × ℝ => e (c z.1.down z.2 a)) := by
    apply (hj0.comp ((hdown.comp continuous_fst).prodMk continuous_snd)).congr
    intro z
    exact congrArg e (oC z.1.down z.2).symm
  have hz1 : Qc (fun z : Z × ℝ =>
      deriv (fun y => e (c z.1.down y a)) z.2) := by
    apply (hj1.comp ((hdown.comp continuous_fst).prodMk continuous_snd)).congr
    intro z
    exact congrArg (fun f : ℝ → W => deriv f z.2) (oeF z.1.down).symm
  have hz2 : Qc (fun z : Z × ℝ =>
      deriv (deriv (fun y => e (c z.1.down y a))) z.2) := by
    apply (hj2.comp ((hdown.comp continuous_fst).prodMk continuous_snd)).congr
    intro z
    exact congrArg (fun f : ℝ → W => deriv (deriv f) z.2) (oeF z.1.down).symm
  obtain ⟨kXq, tDd, tDe⟩ :=
    tCo P.flow cPS
      he hU heU jD bEJ (fun z : Z => c z.down) (fun z => hc z.down)
      hz0 hz1 hz2 (sq_nonneg K) cPO hV0 hB0
      (fun z => tDa z.down) (fun z => tDb z.down)
      (fun z => tDc z.down)
  let T := Icc a b × abk
  let reorder : T × ℝ → (Z × ℝ) × Icc a b :=
    fun w => ((ULift.up w.1.2, w.2), w.1.1)
  have dy0 : Qc reorder :=
    ((hup.comp continuous_fst.snd).prodMk continuous_snd).prodMk continuous_fst.fst
  have sO (w : T) :
      Qn 𝓘(ℝ, ℝ) (𝓡 (3 + 1)) 2 (fun x => c w.2 x w.1) :=
    (hc w.2).wA_regular w.1 w.1.2
  obtain ⟨hvalue, eLb, _hangularSecond⟩ :=
    joZ P.flow (fun w : T => (w.1 : ℝ))
      (continuous_subtype_val.comp continuous_fst) (fun w => w.1.2)
      (fun w x => c w.2 x w.1) sO he hU heU jD bEJ
      (kXq.comp dy0) (tDd.comp dy0) (tDe.comp dy0)
  have hdegree (z : abk) (t : ℝ) (ht : t ∈ Icc a b) :
      ∃ lift : cPI P (fun x => c z x t), lift.degree = 1 := by
    have tDf : ∃ lift : cPI P (fun x => c z x a),
        lift.degree = 1 := by
      rw [show (fun x => c z x a) = gamma z from funext (oC z)]
      exact oen P (qo (A.family z))
    obtain ⟨lift, hlift⟩ := tDf
    obtain ⟨other, abZ⟩ := oeG P (c z) (hc z).continuous
      (hc z).periodic (hc z).wA_regular (a0y z) lift ht
    exact ⟨other, abZ.trans hlift⟩
  let beta : T → ℝ → M := fun w x => (c w.2 x w.1).1
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  have r8 : Qn (𝓡 (3 + 1)) (𝓡 3) ∞ (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have tDg (w : T) : Qn 𝓘(ℝ, ℝ) (𝓡 3) 1 (beta w) :=
    (r8.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)).comp
      ((sO w).of_le (by norm_num))
  have tDh (w : T) : Function.Periodic (beta w) c9 :=
    fun x => congrArg Prod.fst ((hc w.2).periodic w.1 w.1.2 x)
  have tDi : Qc (fun w : T × ℝ => beta w.1 w.2) := hvalue.fst
  have tDj : Qc (fun w : T × ℝ =>
      bsK (n := 3) (beta w.1) w.2) := by
    apply ((r8.continuous_tangentMap
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)).comp eLb).congr
    intro w
    have hchain := mfderiv_comp_apply (f := fun x => c w.1.2 x w.1.1)
      (g := (Prod.fst : P.charts.Point → M)) w.2
      (r8.mdifferentiableAt (by simp))
      ((sO w.1 w.2).mdifferentiableAt (by norm_num)) (1 : ℝ)
    apply TotalSpace.ext
    · rfl
    · exact heq_of_eq hchain.symm
  obtain ⟨can, hcan⟩ := joU
    beta tDh tDg tDi tDj
  let bIf : T → yW (M := M) := fun w =>
    if (w.1 : ℝ) = a then A.family w.2 else can w
  have tDk (z : abk) :
      bIf (⟨a, ha⟩, z) = A.family z := by
    simp only [bIf, if_true]
  have oeH (w : T) (x : ℝ) :
      qo (bIf w) x = beta w x := by
    dsimp only [bIf]
    split_ifs with ht
    · change qo (A.family w.2) x = (c w.2 x w.1).1
      rw [ht, oC w.2 x]
      rfl
    · exact hcan w x
  have aap (w : T) (q : q9) :
      bIf w q = can w q ∧
        aSw (bIf w) q = aSw (can w) q := by
    obtain ⟨x, _hx, hxq⟩ := cOw q
    have hq : (⟨lO x, amC x⟩ : q9) = q :=
      Subtype.ext hxq
    have heq : qo (bIf w) = qo (can w) :=
      funext fun y => (oeH w y).trans (hcan w y).symm
    have fq (loop : yW (M := M)) :
        qo loop x = loop q := by
      change loop.extension (lO x) = loop q
      rw [← hq]
      exact loop.boundary ⟨lO x, amC x⟩
    constructor
    · exact (fq (bIf w)).symm.trans
        ((congrFun heq x).trans (fq (can w)))
    · have hj (loop : yW (M := M)) :
          bsK (qo loop) x = aSw loop q := by
        simpa only [hq] using joV loop x
      rw [← hj (bIf w), ← hj (can w), heq]
  have epB : Qc bIf := by
    have afe := (c7O _).mp can.continuous
    apply (c7O bIf).mpr
    constructor
    · exact afe.1.congr (fun w => ContinuousMap.ext (fun q => (aap w q).1.symm))
    · exact afe.2.congr (fun w => ContinuousMap.ext (fun q => (aap w q).2.symm))
  let projected : Icc a b → C(abk, yW (M := M)) :=
    fun t => ⟨fun z => bIf (t, z),
      epB.comp (continuous_const.prodMk continuous_id)⟩
  have tDl (ha' : a ∈ Icc a b) : projected ⟨a, ha'⟩ = A.family := by
    apply ContinuousMap.ext
    intro z
    change bIf (⟨a, ha'⟩, z) = A.family z
    simp only [bIf, if_true]
  have aag (t : Icc a b) (z : abk) :
      a9Q (projected t z) := by
    have htime (s : I) : (t : ℝ) + (s : ℝ) * (a - t) ∈ Icc a b := by
      have hleft := mul_nonneg s.2.1 (sub_nonneg.mpr t.2.1)
      have hright := mul_nonneg (sub_nonneg.mpr s.2.2) (sub_nonneg.mpr t.2.1)
      constructor <;> nlinarith only [hleft, hright, t.2.2]
    let epC : I → Icc a b := fun s => ⟨t + (s : ℝ) * (a - t), htime s⟩
    have kXr : Qc epC :=
      (continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _
    have hstart : epC 0 = t := Subtype.ext (by simp [epC])
    have ax8 : epC 1 = ⟨a, ha⟩ := Subtype.ext (by simp [epC])
    let path : Path (projected t z) (A.family z) :=
      ⟨⟨fun s => bIf (epC s, z),
        epB.comp (kXr.prodMk continuous_const)⟩,
        congrArg (fun r => bIf (r, z)) hstart,
        (congrArg (fun r => bIf (r, z)) ax8).trans (tDk z)⟩
    exact joW path (A.eK3 z)
  let tDm : abk × ℝ × Icc a b → T × ℝ :=
    fun w => ((w.2.2, w.1), w.2.1)
  have oeI : Qc tDm :=
    (continuous_snd.snd.prodMk continuous_fst).prodMk continuous_snd.fst
  exact ⟨{
    curve := c
    shrinking := hc
    odF := hi
    cGZ := oC
    ckY := a0y
    degree_one := hdegree
    tA3 := hvalue.comp oeI
    bbX := eLb.comp oeI
    projected := projected
    joG := epB
    fHl := fun t z x => oeH (t, z) x
    fHm := tDl
    hOl := aag }⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT
open oY
variable {n : Nat} {M : Type u} [Qb M]
  [Qd (Qa Real (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : Real}
theorem tOF [T2Space M]
    (F : bY n M (Icc a b)) (hcompact : Qe (univ : Set M))
    (cZh : dOo.{u}) (G : bbY F)
    (L0 czf : Real) (hL0 : 0 ≤ L0) (gst : 0 ≤ czf) :
    ∃ aeY : Real, 0 < aeY ∧ aeY < 1 ∧
      ∀ circumference (a0x : 0 < circumference), circumference < 1 →
      ∀ c : Real → Real → (G.product circumference a0x).charts.Point,
        akG (G.product circumference a0x).flow c (Icc a b) →
        aik (G.product circumference a0x).flow c a ≤ L0 →
        aDk (G.product circumference a0x).flow c a ≤ czf →
        ∀ s r : Real, a ≤ s → 0 < r → r ≤ 1 → s + aeY * r ^ 2 ≤ b →
          r ≤ aik (G.product circumference a0x).flow c s →
          d43 (G.product circumference a0x).flow c s r aeY →
          ∀ t ∈ Ioc s (s + aeY * r ^ 2), ∀ x,
            aiN (G.product circumference a0x).flow c 0 t x ≤
              2 / (t - s) := by
  classical
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  have hab : a < b := by
    obtain ⟨u, hu, v, hv, hne⟩ := F.nontrivial
    by_contra! h
    apply hne
    linarith only [hu.1, hu.2, hv.1, hv.2, h]
  obtain ⟨czD, cQb, bqm⟩ :=
    okt F hcompact
  obtain ⟨hK0, hK1, hK2⟩ := G.nonnegative
  let K := G.K0 + G.K1 + G.K2 + czD 1 + czD 2
  have hK : 0 ≤ K := by
    dsimp only [K]
    linarith only [hK0, hK1, hK2, cQb 1, cQb 2]
  have b9V : G.K0 ≤ K := by
    dsimp only [K]
    linarith only [hK1, hK2, cQb 1, cQb 2]
  have h2E : G.K1 ≤ K := by
    dsimp only [K]
    linarith only [hK0, hK2, cQb 1, cQb 2]
  have h2G : G.K2 ≤ K := by
    dsimp only [K]
    linarith only [hK0, hK1, cQb 1, cQb 2]
  have tOK : czD 1 ≤ K := by
    dsimp only [K]
    linarith only [hK0, hK1, hK2, cQb 2]
  have tOL : czD 2 ≤ K := by
    dsimp only [K]
    linarith only [hK0, hK1, hK2, cQb 1]
  let gsz := aAS G.K0 G.K1 G.K2 + G.K2
  have d5R : 0 ≤ gsz := by dsimp only [gsz, aAS, aPK]; positivity
  let E := (L0 + czf) * Real.exp (gsz * max (b - a) 0)
  have hE : 0 ≤ E := mul_nonneg (add_nonneg hL0 gst) (Real.exp_pos _).le
  obtain ⟨psi, P1, P2, hP1, hP2, aad, dl6, h3S, b9W, cZj, k1E⟩ :=
    tOg
  let C1 := aAS K K K
  let D := (P2 + P1 * K * E + (C1 + K)) * E + C1 * E +
    2 * P1 * Real.sqrt 2 * E ^ 2
  let B := (272 + 17 * aPK K K K) * (114 + 10 * K) +
    2048 + 992 * K + 160000 * K ^ 2
  let h := min (1 / 4 : Real) (1 / (8 * Real.sqrt B + 1))
  have hh : 0 < h := lt_min (by norm_num) (by positivity)
  have tOM : Qc (fun d : Real =>
      K * Real.exp K * d + 2 * Real.sqrt 2 * E * Real.sqrt d) := by fun_prop
  have tON : Continuous (fun d : Real => Real.exp (K * d)) := by fun_prop
  have tOO : Continuous (fun d : Real => 2 * (d + D * Real.sqrt d)) := by fun_prop
  have tOP : ∀ᶠ d in 𝓝 (0 : Real),
      K * Real.exp K * d + 2 * Real.sqrt 2 * E * Real.sqrt d < 1 / 20 :=
    tOM.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have tOQ : ∀ᶠ d in 𝓝 (0 : Real), Real.exp (K * d) < 3 / 2 :=
    tON.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have tOR : ∀ᶠ d in 𝓝 (0 : Real), 2 * (d + D * Real.sqrt d) < h :=
    tOO.continuousAt.eventually_lt continuousAt_const (by simpa only [Real.sqrt_zero,
      mul_zero, add_zero] using hh)
  have iJ : ∀ᶠ d in 𝓝[>] (0 : Real),
      0 < d ∧ d < 1 ∧
      K * Real.exp K * d + 2 * Real.sqrt 2 * E * Real.sqrt d < 1 / 20 ∧
      Real.exp (K * d) < 3 / 2 ∧ 2 * (d + D * Real.sqrt d) < h := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0 : Real) < 1)).filter_mono nhdsWithin_le_nhds,
      tOP.filter_mono nhdsWithin_le_nhds, tOQ.filter_mono nhdsWithin_le_nhds,
      tOR.filter_mono nhdsWithin_le_nhds] with d hd hd1 hl he ht
    exact ⟨hd, hd1, hl, he, ht⟩
  obtain ⟨delta, hd, hd1, gsA, dOH, tOS⟩ := iJ.exists
  let aeY := delta / 8
  have hd0 : 0 < aeY := div_pos hd (by norm_num)
  have okv : aeY < delta := by dsimp only [aeY]; linarith only [hd]
  refine ⟨aeY, hd0, okv.trans hd1, ?_⟩
  intro circumference a0x _hcirc1 c hc tOT jrr s r hs hr hr1 aFL fdu biS
    t ht x
  let P := G.product circumference a0x
  let : Fact (0 < circumference) := ⟨a0x⟩
  let := P.charts.chartedSpace
  let : SecondCountableTopology P.charts.Point :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (Qa Real (Fin (n + 1))) P.charts.Point
  have cPS : Qe (univ : Set P.charts.Point) := isCompact_univ
  have hlocal := u9.fHn P.flow cPS
  have hest := u9.jph cZh P.flow cPS hlocal
    hK0 hK1 hK2 (G.cPJ circumference a0x) c hc hab
  have af6 : awg P.flow K K K := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu p v hv
      exact ((G.cPJ circumference a0x).cPK u hu p v hv).trans b9V
    · intro u hu p v hv
      exact ((G.cPJ circumference a0x).e4_derivative u hu p v hv).trans h2E
    · intro u hu p v w hv hw
      exact ((G.cPJ circumference a0x).e4 u hu p v w hv hw).trans h2G
  have ahv (u : Real) (hu : u ∈ Icc a b) :
      aik P.flow c u ≤ E ∧ aDk P.flow c u ≤ E := by
    have hsum := hest.kWi a u ⟨le_rfl, hab.le⟩ hu hu.1
    have lX : 0 ≤ aDk P.flow c u :=
      intervalIntegral.integral_nonneg_of_forall Real.two_pi_pos.le
        (fun y => mul_nonneg (Real.sqrt_nonneg _) (aPJ P.flow c u y))
    have uj := length_nonneg P.flow c u
    have hcap : aDk P.flow c u + aik P.flow c u ≤ E := by
      calc
        _ ≤ (aDk P.flow c a + aik P.flow c a) *
            Real.exp (gsz * (u - a)) := hsum
        _ ≤ (czf + L0) * Real.exp (gsz * (u - a)) :=
          mul_le_mul_of_nonneg_right (add_le_add jrr tOT) (Real.exp_pos _).le
        _ ≤ (czf + L0) * Real.exp (gsz * max (b - a) 0) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left
              ((sub_le_sub_right hu.2 a).trans (le_max_left _ _)) d5R))
            (add_nonneg gst hL0)
        _ = E := by dsimp only [E]; rw [add_comm czf L0]
    constructor <;> linarith only [hcap, lX, uj]
  have htb : t ≤ b := ht.2.trans aFL
  have hsclosed : s ∈ Icc a b := ⟨hs, ht.1.le.trans htb⟩
  have aBd := u9.tNL P.flow cPS c hc hsclosed
    (show r / 2 < r by linarith only [hr]) okv biS
  have tOU : ∀ᶠ sigma in 𝓝[Icc a b] s, r / 2 < aik P.flow c sigma :=
    tendsto_const_nhds.eventually_lt (hest.gqO s hsclosed)
      (by linarith only [fdu, hr])
  have okw : ∀ᶠ sigma in 𝓝[>] s, sigma < t :=
    (eventually_lt_nhds ht.1).filter_mono nhdsWithin_le_nhds
  have tOV : ∀ᶠ sigma in 𝓝[>] s, sigma ∈ Icc a b := by
    filter_upwards [self_mem_nhdsWithin, okw] with sigma jrs ep2
    exact ⟨hs.trans jrs.le, ep2.le.trans htb⟩
  have hto : Tendsto (fun sigma : Real => sigma) (𝓝[>] s) (𝓝[Icc a b] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, tOV⟩
  have cQc : ∀ᶠ sigma in 𝓝[>] s,
      abB P.flow c t x ≤ 2 / (t - sigma) := by
    filter_upwards [self_mem_nhdsWithin, okw,
      aBd.filter_mono hto, tOU.filter_mono hto] with sigma jrs ep2 hsm hlen
    have okx : a < sigma := hs.trans_lt jrs
    have kL : Icc sigma t ⊆ Icc a b := Icc_subset_Icc okx.le htb
    obtain ⟨phi, d, jw, hbij, hpos, hshift, dOS, _hspace, heq⟩ :=
      hlocal.eK2 b hab le_rfl (Icc a b) (Or.inl rfl) c hc sigma t
        okx ep2 htb kL
    let F' := bkh P.flow sigma t kL ep2
    have hd' : aeE F' d :=
      bLl dOS sigma t Subset.rfl ep2
    have b9Y : ContDiff Real 1 phi := jw.of_le (by norm_num)
    have hmono : StrictMono phi := strictMono_of_deriv_pos hpos
    have gqU (u : Real) (hu : u ∈ Icc sigma t) :
        aik P.flow c u = aik F' d u :=
      u9.h3V F' hd' b9Y hpos hshift hu (heq u hu)
    have tOW (u : Real) (hu : u ∈ Icc sigma t) :
        aDk P.flow c u = aDk F' d u :=
      u9.oky F' hd' b9Y hpos hshift hu (heq u hu)
    have tOX (u : Real) (hu : u ∈ Icc sigma t) (alpha beta : Real) :
        akH P.flow c u alpha beta =
          akH F' d u (phi alpha) (phi beta) := by
      have ayt := congrArg (fun gamma : Real → P.charts.Point =>
        akH F' (fun y _ => gamma y) u alpha beta) (funext (heq u hu))
      have hv : Qc (oc F' d u) :=
        (bdE F' d hd').comp_continuous
          (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, hu⟩)
      exact ayt.trans (u9.tOY F' d
        ((hd'.wA_regular u hu).mdifferentiable (by norm_num)) hv b9Y hpos alpha beta)
    have tOZ (u : Real) (hu : u ∈ Icc sigma t) (alpha beta : Real) :
        aNF P.flow c u alpha beta =
          aNF F' d u (phi alpha) (phi beta) := by
      have ayt := congrArg (fun gamma : Real → P.charts.Point =>
        aNF F' (fun y _ => gamma y) u alpha beta) (funext (heq u hu))
      exact ayt.trans (u9.okz F' d hd' b9Y hpos hu alpha beta)
    have oO : sigma ∈ Icc sigma t := ⟨le_rfl, ep2.le⟩
    have tO0 : d43 F' d sigma (r / 2) delta := by
      intro alpha beta horder p8 uj
      obtain ⟨p, rfl⟩ := hbij.2 alpha
      obtain ⟨q, rfl⟩ := hbij.2 beta
      have hpq : p ≤ q := hmono.le_iff_le.mp horder
      have hper : q ≤ p + c9 := hmono.le_iff_le.mp (by rwa [hshift])
      rw [← tOZ sigma oO p q]
      apply hsm p q hpq hper
      rwa [tOX sigma oO p q]
    have tO1 : r / 2 ≤ aik F' d sigma := by
      rw [← gqU sigma oO]
      exact hlen.le
    have tO2 (u : Real) (hu : u ∈ Icc sigma t) :
        aik F' d u ≤ E ∧ aDk F' d u ≤ E := by
      rw [← gqU u hu, ← tOW u hu]
      exact ahv u (kL hu)
    have eLE : awg F' K K K :=
      ⟨fun u hu => af6.cPK u (kL hu),
        fun u hu => af6.e4_derivative u (kL hu),
        fun u hu => af6.e4 u (kL hu)⟩
    have bFf : ∀ u ∈ Icc sigma t, ∀ p : P.charts.Point,
        ∀ v : Fin 5 → Qk (𝓡 (n + 1)) p,
        (∀ i, (F'.metric u).cV p (v i) ≤ 1) →
          |(F'.connection u).j7
            (F'.connection u).wX p v| ≤ K := by
      intro u hu p v hv
      exact ((bqm circumference P 1 u (kL hu) p).1 v hv).trans tOK
    have aZC : ∀ u ∈ Icc sigma t, ∀ p : P.charts.Point,
        ∀ v : Fin 4 → Qk (𝓡 (n + 1)) p,
        (∀ i, (F'.metric u).cV p (v i) ≤ 1) →
          |(F'.connection u).j7
            ((F'.connection u).j7
              (F'.connection u).v9) p v| ≤ K := by
      intro u hu p v hv
      exact ((bqm circumference P 2 u (kL hu) p).2 v hv).trans tOL
    have htime : t - sigma ≤ delta * (r / 2) ^ 2 := by
      calc
        _ ≤ t - s := sub_le_sub_left jrs.le t
        _ ≤ aeY * r ^ 2 := by linarith only [ht.2]
        _ ≤ 2 * (aeY * r ^ 2) := le_mul_of_one_le_left
          (mul_nonneg hd0.le (sq_nonneg r)) (by norm_num)
        _ = delta * (r / 2) ^ 2 := by dsimp only [aeY]; ring
    have hbound := tO3 F' d hd' hK hE eLE
      bFf aZC hP1 hP2 psi (aad.of_le (by decide)) dl6 h3S b9W
      cZj k1E le_rfl ep2 le_rfl (half_pos hr)
      (by linarith only [hr1, hr]) hd hd1.le htime tO1 tO2 tO0
      gsA.le dOH.le tOS t ⟨ep2, le_rfl⟩ (phi x)
    have tO4 : abB P.flow c t x =
        abB F' d t (phi x) :=
      u9.k1F F' hd'
        (jw.differentiable (by norm_num)) hpos ⟨ep2.le, le_rfl⟩
        (heq t ⟨ep2.le, le_rfl⟩)
    exact tO4.le.trans hbound
  have abE : Tendsto (fun sigma : Real => 2 / (t - sigma)) (𝓝[>] s)
      (𝓝 (2 / (t - s))) :=
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (sub_pos.mpr ht.1).ne').tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto abE cQc
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 600000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal
open Poincare.Analysis.acI.aq7
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  [Qr M] [Qw M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qq M]
  {K : oz n M} {S : afq K}
theorem yB7
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier)
    {φ : l9 n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) q).target ×ˢ Ioi (0 : ℝ))
    (hφ0 : ∀ z, 0 ≤ φ z) :
    let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
    let B := fun z : l9 n =>
      (G.limit.flow.metric (-z.2)).zR e z.1 *
        (z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l (e z.1, z.2))) *
          (-Canonical.ait φ z - (G.limit.flow.connection (-z.2)).laplacian
            (fun y => φ (e.symm y, z.2)) (e z.1))
    IntegrableOn B (e.source ×ˢ Ioi (0 : ℝ)) ∧
      (∫ z in e.source ×ˢ Ioi (0 : ℝ), B z) ≤ 0 := by
  let F := G.limit.flow
  let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
  let D := e.source ×ˢ Ioi (0 : ℝ)
  let w := fun z : l9 n => (F.metric (-z.2)).zR e z.1 *
    (z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l (e z.1, z.2)))
  let a := bY.aAD.principal F e
  let b := bY.aAD.drift F e
  let A := fun ψ z => w z * Canonical.dDC a b ψ z
  have hD : IsOpen D := e.open_source.prod isOpen_Ioi
  have hop (ψ : l9 n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : l9 n)
      (hz : z ∈ D) : Canonical.dDC a b ψ z =
      -Canonical.ait ψ z - (F.connection (-z.2)).laplacian
        (fun y => ψ (e.symm y, z.2)) (e z.1) := by
    have hz' : z ∈ bY.aAD.domain (Iio (0 : ℝ)) e := by
      simpa only [bY.aAD.eSH] using hz
    exact (Canonical.lGI
      (bY.aAD.cyL e)
      (bY.aAD.fkz F e
        contMDiffOn_chart_symm contMDiffOn_chart)
      (bY.aAD.fTs F e
        contMDiffOn_chart_symm contMDiffOn_chart) hψ.contDiffOn hz').symm.trans
        (bY.aAD.pg9
          F e contMDiffOn_chart_symm contMDiffOn_chart hψ hz')
  have hadd : ∀ f g : l9 n → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      A (fun z => f z + g z) = fun z => A f z + A g z := by
    intro f g hf hg
    funext z
    change w z * Canonical.dDC a b (fun y => f y + g y) z = _
    rw [Canonical.yCe a b hf hg]
    exact mul_add _ _ _
  have hzero : ∀ f : l9 n → ℝ, ContDiff ℝ ∞ f →
      ∀ z ∉ tsupport f, A f z = 0 := by
    intro f _ z hz
    change w z * Canonical.dDC a b f z = 0
    rw [Canonical.phe a b f hz, mul_zero]
  have hlocal : ∀ z ∈ D, ∃ U : Set (l9 n), IsOpen U ∧ z ∈ U ∧ U ⊆ D ∧
      ∀ ψ : l9 n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ U → (∀ y, 0 ≤ ψ y) →
        IntegrableOn (A ψ) U ∧ (∫ y in U, A ψ y) ≤ 0 := by
    intro z hz
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp e.open_source z.1 hz.1
    let r := R / 4
    have hr : 0 < r := by dsimp only [r]; positivity
    have lC : Metric.closedBall z.1 (2 * r) ⊆ e.source := by
      intro x hx
      apply hball
      have hd : dist x z.1 ≤ 2 * r := hx
      change dist x z.1 < R
      dsimp only [r] at hd
      linarith
    let U := Metric.ball z.1 (r / 2) ×ˢ Ioo (z.2 / 2) (z.2 + 1)
    have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioo
    have hUD : U ⊆ D := by
      intro y hy
      exact ⟨lC ((Metric.closedBall_subset_closedBall (by linarith))
        (Metric.ball_subset_closedBall hy.1)), by
          have hzt : 0 < z.2 := hz.2
          have hyt : z.2 / 2 < y.2 := hy.2.1
          exact (half_pos hzt).trans hyt⟩
    refine ⟨U, hU, ⟨Metric.mem_ball_self (half_pos hr), ?_, ?_⟩, hUD, ?_⟩
    · exact half_lt_self hz.2
    · linarith
    · intro ψ hψ hψc hψU hψ0
      obtain ⟨hi, hw⟩ := G.yCa
        P hσ l hlim q hr (half_pos hz.2)
          (by have hzt : 0 < z.2 := hz.2; linarith) lC hψ hψc hψU hψ0
      have heq : ∀ y ∈ U, A ψ y = w y *
          (-Canonical.ait ψ y - (F.connection (-y.2)).laplacian
            (fun x => ψ (e.symm x, y.2)) (e y.1)) := by
        intro y hy
        exact congrArg (w y * ·) (hop ψ hψ y (hUD hy))
      refine ⟨hi.congr_fun (fun y hy => (heq y hy).symm) hU.measurableSet, ?_⟩
      rw [setIntegral_congr_fun hU.measurableSet heq]
      exact hw
  obtain ⟨hi, hw⟩ := Poincare.Analysis.yCf
    volume A hadd hzero hlocal hφ hφc hφD hφ0
  have heq : ∀ z ∈ D, A φ z = w z *
      (-Canonical.ait φ z - (F.connection (-z.2)).laplacian
        (fun y => φ (e.symm y, z.2)) (e z.1)) :=
    fun z hz => congrArg (w z * ·) (hop φ hφ z hz)
  exact ⟨hi.congr_fun heq hD.measurableSet,
    (setIntegral_congr_fun hD.measurableSet heq) ▸ hw⟩
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bGs
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afoB (D : d5 3) : Qq D.carrier :=
  connectedSpace_iff_univ.mpr D.connected
variable (C : ℕ → d5.{0} 3)
  (F : ∀ k, bY 3 (C k).carrier (Iic 0)) (p : ∀ k, (C k).carrier)
theorem yHg
    (P : auG)
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (hnc : ∀ k, aBl (F k) κ)
    (hmono : ∀ k s t, s ≤ t → t ≤ 0 → ∀ x,
      ((F k).connection s).aF x ≤ ((F k).connection t).aF x)
    (G : al3 C
      (fun k t => (F k).metric (t - δ)) p δ)
    (hcomplete : ∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t))
    (hbound : ∀ t ∈ Iio δ, ∀ x, (G.m4.connection t).iQ x ≤ 4)
    (yZ : ∀ t ∈ Iio δ, ∀ x,
      (G.m4.connection t).aaO x)
    (mo : 0 < (G.m4.connection 0).aF G.base) :
    ∃ K : oz 3 G.f9.carrier,
      K.kappa = κ / 27 ∧ K.flow.metric = G.m4.metric := by
  have b6x := mdC C F p P hκ hδ
    hop hnc hmono G hcomplete
  let f0P : bY 3 G.f9.carrier (Iic 0) :=
    Poincare.Geometry.bY.ad8.asr G.m4
      (fun t ht => (show t ≤ 0 from ht).trans_lt hδ) ordConnected_Iic
      bDx.nontrivial
  have p6c : ∀ t ≤ 0, mC (f0P.metric t) :=
    fun t ht => hcomplete t (ht.trans_lt hδ)
  have p6d : ∀ t ≤ 0, ∀ x,
      (f0P.connection t).aaO x :=
    fun t ht x => yZ t (ht.trans_lt hδ) x
  have p6e : ∀ t ≤ 0, ∀ x, (f0P.connection t).iQ x ≤ 4 :=
    fun t ht x => hbound t (ht.trans_lt hδ) x
  have aBm :=
    f0P.mdE P
      p6c p6d (by norm_num) p6e ⟨G.base, mo⟩
  let K : oz 3 G.f9.carrier := {
    flow := f0P
    kappa := κ / 27
    aqS := div_pos hκ (by norm_num)
    complete := p6c
    au2 := p6d
    a72 := fun t ht => ⟨4, by norm_num, fun x => by
      rw [abs_of_nonneg (show 0 ≤ (f0P.connection t).iQ x from
        Real.sqrt_nonneg _)]
      exact p6e t ht x⟩
    a6N := fun t ht => by
      obtain ⟨x, hx⟩ := aBm t ht
      refine ⟨x, ?_⟩
      have h := (f0P.connection t).b82 x
      norm_num at h
      intro hz
      rw [hz, mul_zero] at h
      exact hx.not_ge h
    asd := by
      intro r₀ hr₀ t ht x r hr cru kq
      apply (b6x t (ht.trans_lt hδ)).2 x r hr
      intro y hy
      exact kq t ⟨by nlinarith [sq_pos_of_pos hr], le_rfl⟩ y hy
  }
  exact ⟨K, rfl, rfl⟩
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
theorem yHb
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
      ∀ Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier,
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
  intro δ s hδ aBe hs hsone G hcomplete Φ aeV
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
    (isCompact_univ.prod hJ).image Φ.continuous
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
  have z5 := oC W hzero Φ.contMDiff hzero hs aeV d
  have aBS := W.lGa
    hzero Φ.contMDiff hzero (aSa := 1 / 2) (eax := 1)
    (by norm_num) hs hsone aeV hJ
  filter_upwards [G.ahP.tendsto_atTop.eventually (htime R hR.le),
    z5, aBS, W.pge hzero Φ hK,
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
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
namespace RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qr M] [Qw M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem yFm
    (g : RiemannianMetric n M) (hc : mC g) (p : M)
    {r c : ℝ} (hr : 0 < r) (_hcpos : 0 < c)
    (hcω : c < axf n)
    (z9 : m7 g (g.ball p r) < ENNReal.ofReal (c * r ^ n)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧
      m7 g (g.ball p ρ) = ENNReal.ofReal (c * ρ ^ n) := by
  let f : ℝ → ℝ := fun s => (g.e6 (g.ball p s)).toReal / s ^ n
  have iJ : ∀ᶠ s in 𝓝[>] (0 : ℝ), c < f s :=
    (g.oci p).eventually (eventually_gt_nhds hcω)
  have ae3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < r ∧ c < f s := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds, iJ] with s hs hsr hfs
    exact ⟨hs, hsr, hfs⟩
  obtain ⟨s, hs0, hsr, hfs⟩ := ae3.exists
  have hfr : f r < c := by
    rw [auP] at z9
    have hv := (ENNReal.lt_ofReal_iff_toReal_lt
      (g.b44 hc p r)).mp z9
    exact (div_lt_iff₀ (pow_pos hr n)).mpr hv
  have hcont : Ql f (Icc s r) := by
    intro a ha
    have ha0 : 0 < a := hs0.trans_le ha.1
    exact ((g.yFn hc p ha0).div
      (continuousAt_id.pow n) (pow_ne_zero n ha0.ne')).continuousWithinAt
  obtain ⟨ρ, hρ, heq⟩ := intermediate_value_Icc' hsr.le hcont ⟨hfr.le, hfs.le⟩
  have hρ0 : 0 < ρ := hs0.trans_le hρ.1
  have hρr : ρ < r := lt_of_le_of_ne hρ.2 (by
    intro h
    exact hfr.ne (h ▸ heq))
  refine ⟨ρ, hρ0, hρr, ?_⟩
  rw [auP,
    ← ENNReal.ofReal_toReal (g.b44 hc p ρ)]
  exact congrArg ENNReal.ofReal ((div_eq_iff (pow_ne_zero n hρ0.ne')).mp heq)
end RiemannianMetric
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afn0 (C : d5.{0} 3) :
    Qq C.carrier := connectedSpace_iff_univ.mpr C.connected
theorem yFo
    (P : auG)
    (C : ℕ → d5.{0} 3) (K : ∀ k, oz 3 (C k).carrier)
    {κ : ℝ} (hκ : 0 < κ) (aaS : ∀ k, (K k).kappa = κ)
    (p x : ∀ k, (C k).carrier) {r : ℝ} (hr : 0 < r)
    (hx : ∀ k, x k ∈ ((K k).flow.metric 0).ball (p k) r)
    (jg : Tendsto (fun k => r ^ 2 * ((K k).flow.connection 0).aF (x k))
      atTop atTop) :
    Tendsto (fun k => m7 ((K k).flow.metric 0)
      (((K k).flow.metric 0).ball (p k) r)) atTop (𝓝 0) := by
  have hfinite (k : ℕ) : m7 ((K k).flow.metric 0)
      (((K k).flow.metric 0).ball (p k) r) ≠ ⊤ := by
    rw [auP]
    exact ((K k).flow.metric 0).b44
      ((K k).complete 0 le_rfl) (p k) r
  apply (ENNReal.tendsto_toReal_zero_iff hfinite).mp
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun _ => ha.trans_le ENNReal.toReal_nonneg)
  · intro ε hε
    obtain ⟨A, hA, hbound⟩ := p5J
      P hκ (div_pos hε (pow_pos hr 3))
    filter_upwards [jg.eventually_gt_atTop A] with k hk
    by_contra hn
    have hvol : ENNReal.ofReal ((ε / r ^ 3) * r ^ 3) ≤
        m7 ((K k).flow.metric 0)
          (((K k).flow.metric 0).ball (p k) r) := by
      rw [div_mul_cancel₀ ε (pow_ne_zero 3 hr.ne')]
      exact (ENNReal.ofReal_le_ofReal (le_of_not_gt hn)).trans_eq
        (ENNReal.ofReal_toReal (hfinite k))
    exact hk.not_ge (hbound (C k) (K k) (aaS k) (p k) (x k) r hr (hx k) hvol)
theorem yFp
    (C : ℕ → d5.{0} 3) (K : ∀ k, oz 3 (C k).carrier)
    (p : ∀ k, (C k).carrier) {r : ℝ} (hr : 0 < r)
    (z9 : Tendsto (fun k => m7 ((K k).flow.metric 0)
      (((K k).flow.metric 0).ball (p k) r)) atTop (𝓝 0)) :
    ∃ N : ℕ, ∃ ρ : ℕ → ℝ,
      (∀ k, 0 < ρ k ∧ ρ k < r ∧
        m7 ((K (k + N)).flow.metric 0)
          (((K (k + N)).flow.metric 0).ball (p (k + N)) (ρ k)) =
            ENNReal.ofReal ((RiemannianMetric.axf 3 / 2) * ρ k ^ 3)) ∧
      Tendsto ρ atTop (𝓝 0) := by
  let c : ℝ := RiemannianMetric.axf 3 / 2
  have hc : 0 < c := half_pos (RiemannianMetric.bzK 3)
  have hcω : c < RiemannianMetric.axf 3 :=
    half_lt_self (RiemannianMetric.bzK 3)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (z9.eventually (eventually_lt_nhds
      (ENNReal.ofReal_pos.mpr (mul_pos hc (pow_pos hr 3)))))
  have hexists (k : ℕ) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧
      m7 ((K (k + N)).flow.metric 0)
        (((K (k + N)).flow.metric 0).ball (p (k + N)) ρ) =
          ENNReal.ofReal (c * ρ ^ 3) :=
    ((K (k + N)).flow.metric 0).yFm
      ((K (k + N)).complete 0 le_rfl) (p (k + N)) hr hc hcω
      (hN (k + N) (Nat.le_add_left N k))
  choose ρ hρ0 hρr p5M using hexists
  refine ⟨N, ρ, fun k => ⟨hρ0 k, hρr k, p5M k⟩, ?_⟩
  have htail := z9.comp (tendsto_add_atTop_nat N)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun k => ha.trans (hρ0 k))
  · intro ε hε
    filter_upwards [htail.eventually (eventually_lt_nhds
      (ENNReal.ofReal_pos.mpr (mul_pos hc (pow_pos hε 3))))] with k hk
    by_contra hn
    have hle : ENNReal.ofReal (c * ε ^ 3) ≤ ENNReal.ofReal (c * ρ k ^ 3) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hε.le (le_of_not_gt hn) 3) hc.le)
    rw [← p5M k] at hle
    have hsub : ((K (k + N)).flow.metric 0).ball (p (k + N)) (ρ k) ⊆
        ((K (k + N)).flow.metric 0).ball (p (k + N)) r := by
      intro x hx
      exact lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal (hρr k).le)
    exact hk.not_ge (hle.trans (MeasureTheory.measure_mono hsub))
namespace ami
theorem yFq
    {κ : ℝ} (S : ami κ)
    (P : auG)
    (hn : ¬ eyL S) :
    ∃ (j : ℕ → ℕ) (ρ : ℕ → ℝ),
      (∀ k, 0 < ρ k ∧
        m7 ((S.term (j k)).flow.flow.metric 0)
          (((S.term (j k)).flow.flow.metric 0).ball (S.term (j k)).base (ρ k)) =
            ENNReal.ofReal ((RiemannianMetric.axf 3 / 2) * ρ k ^ 3)) ∧
      Tendsto ρ atTop (𝓝 0) := by
  classical
  have hbad : ∃ r : ℝ, 0 < r ∧ ∀ A : ℝ, 0 ≤ A →
      ∃ k : ℕ, ∃ x : (S.term k).carrier.carrier,
        x ∈ ((S.term k).flow.flow.metric 0).ball (S.term k).base r ∧
          A < ((S.term k).flow.flow.connection 0).aF x := by
    simpa only [eyL, d5.bXB, not_forall, not_exists, not_and,
      not_le, exists_prop] using hn
  obtain ⟨r, hr, hbad⟩ := hbad
  choose j x hx hscalar using fun k : ℕ => hbad ((k : ℝ) / r ^ 2) (by positivity)
  have jg : Tendsto
      (fun k => r ^ 2 * ((S.term (j k)).flow.flow.connection 0).aF (x k))
      atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro k
    have h := (div_lt_iff₀ (pow_pos hr 2)).mp (hscalar k)
    nlinarith
  have z9 := yFo P
    (fun k => (S.term (j k)).carrier) (fun k => (S.term (j k)).flow)
    S.aqS (fun k => (S.term (j k)).dct)
    (fun k => (S.term (j k)).base) x hr hx jg
  obtain ⟨N, ρ, hρ, fpm⟩ := yFp
    (fun k => (S.term (j k)).carrier) (fun k => (S.term (j k)).flow)
    (fun k => (S.term (j k)).base) hr z9
  exact ⟨fun k => j (k + N), ρ, fun k => ⟨(hρ k).1, (hρ k).2.2⟩, fpm⟩
end ami
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afnZ (C : d5.{0} 3) : Qq C.carrier :=
  connectedSpace_iff_univ.mpr C.connected
theorem yFl
    (P : auG)
    {κ ν R : ℝ} (hκ : 0 < κ) (hν : 0 < ν) (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (C : d5.{0} 3) (K : oz 3 C.carrier),
      K.kappa = κ → ∀ p : C.carrier,
      ENNReal.ofReal ν ≤ m7 (K.flow.metric 0)
        ((K.flow.metric 0).ball p 1) →
      ∀ t : ℝ, t ≤ 0 → ∀ x ∈ (K.flow.metric 0).ball p R,
        |(K.flow.connection t).iQ x| ≤ B := by
  have hRp : 0 < R + 1 := by linarith
  obtain ⟨A, hA, kq⟩ := p5J
    P hκ (div_pos hν (pow_pos hRp 3))
  refine ⟨A / (R + 1) ^ 2, div_nonneg hA (sq_nonneg _), ?_⟩
  intro C K aaS p z9 t ht x hx
  have hunit : (K.flow.metric 0).ball p 1 ⊆ (K.flow.metric 0).ball p (R + 1) := by
    intro q hq
    exact lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith))
  have eS6 : ENNReal.ofReal ((ν / (R + 1) ^ 3) * (R + 1) ^ 3) ≤
      m7 (K.flow.metric 0) ((K.flow.metric 0).ball p (R + 1)) := by
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hRp.ne')]
    exact z9.trans (MeasureTheory.measure_mono hunit)
  have hx' : x ∈ (K.flow.metric 0).ball p (R + 1) :=
    lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal (by linarith))
  have hscalar : (K.flow.connection 0).aF x ≤ A / (R + 1) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hRp)).mpr
    simpa only [mul_comm] using kq C K aaS p x (R + 1) hRp hx' eS6
  rw [abs_of_nonneg (show 0 ≤ (K.flow.connection t).iQ x from
    Real.sqrt_nonneg _)]
  exact (P.bmQ C.carrier K t 0 ht le_rfl x).trans hscalar
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afox (C : d5.{0} 3) : Qq C.carrier :=
  connectedSpace_iff_univ.mpr C.connected
theorem yEO
    {κ : ℝ} (S : ami κ)
    (P : auG)
    (hlocal : eyL S) :
    ∃ G : al3 (fun k => (S.term k).carrier)
        (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1,
      ∃ F : bY 3 G.f9.carrier (Iic 0),
        (∀ t : ℝ, t < 0 → F.metric t = G.m4.metric (t + 1)) ∧
        (∀ t : ℝ, t ≤ 0 → G.f9.aio (F.metric t)) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ x : G.f9.carrier,
          (F.connection t).aaO x) ∧
        aBl F κ ∧
        (F.connection 0).aF G.base = 1 ∧
        (∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ x : G.f9.carrier,
          (F.connection s).aF x ≤ (F.connection t).aF x) ∧
        (∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ x : G.f9.carrier,
          |(F.connection s).iQ x| ≤ (F.connection t).aF x) := by
  have adh := mdw S P hlocal
  obtain ⟨G, hcomplete, _, _, _⟩ :=
    S.yED P hlocal
  have aZq := hcomplete 0 (by norm_num)
  obtain ⟨F, hF⟩ := S.yGn G P adh aZq
  exact ⟨G, F, hF, S.yGF G F hF P adh aZq,
    S.mdV G P F hF,
    S.yGK G P hcomplete F hF,
    S.yGJ G P adh F hF,
    S.p54 G P F hF,
    fun s t hst ht x => S.yGz G P F hF hst ht x⟩
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
  d5.abd
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem yQO
    (axL : bvE.{0})
    (bPi : deh.{0, 0})
    (bJI : cTX.{0})
    {T bcO tau B : ℝ} {T0 : ℝ≥0∞}
    (kB : 0 < tau) (b5j : tau < T)
    (hT1 : T ≤ 1) (hTT : T < bcO)
    (iDE : ENNReal.ofReal tau < T0)
    {S : auw 3 (-T / 2) (T / 2)}
    (G : adL S)
    (hcomplete : G.f9.aio (G.m4.w9 0))
    (dEV : bY 3 G.f9.carrier
      {s : ℝ | s < T / 2 ∧ ENNReal.ofReal (T / 2 - s) < T0})
    (yQP : dEV.metric = G.m4.flow.metric)
    (yQQ : ∀ (q : G.f9.carrier) (m : ℕ)
      (K : Set (ℝ × EuclideanSpace ℝ (Fin 3))),
      IsCompact K →
      K ⊆ {s : ℝ | s < T / 2 ∧ ENNReal.ofReal (T / 2 - s) < T0} ×ˢ
        (extChartAt (𝓡 3) q).target →
      TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m
          (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
            ((S.flow (G.subsequence k)).flow.metric z.1).c7
              ((fun y => ((G.embedding k).toFun (0, y)).2) ∘
                (extChartAt (𝓡 3) q).symm) z.2))
        (iteratedFDeriv ℝ m
          (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
            (dEV.metric z.1).c7
              (extChartAt (𝓡 3) q).symm z.2)) atTop K)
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
    ∃ F : bY 3 G.f9.carrier (acV T0),
      EqOn F.metric (fun t => dEV.metric (t + T / 2))
        {t : ℝ | t < 0 ∧ ENNReal.ofReal (-t) < T0} ∧
      ∀ (q : G.f9.carrier) (m : ℕ)
        (K : Set (ℝ × EuclideanSpace ℝ (Fin 3))),
        IsCompact K →
        K ⊆ acV T0 ×ˢ (extChartAt (𝓡 3) q).target →
        TendstoUniformlyOn
          (fun k => iteratedFDerivWithin ℝ m (f q k)
            (acV T0 ×ˢ (extChartAt (𝓡 3) q).target))
          (iteratedFDerivWithin ℝ m
            (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
              (F.metric z.1).c7
                (extChartAt (𝓡 3) q).symm z.2)
            (acV T0 ×ˢ (extChartAt (𝓡 3) q).target)) atTop K := by
  intro f
  let W := {s : ℝ | s < T / 2 ∧ ENNReal.ofReal (T / 2 - s) < T0}
  let V := {t : ℝ | t < 0 ∧ ENNReal.ofReal (-t) < T0}
  let I := {t : ℝ | ENNReal.ofReal (-t) < T0}
  have yQR : V.OrdConnected := by
    refine ⟨?_⟩
    intro x hx y hy z hz
    exact ⟨hz.2.trans_lt hy.1,
      (ENNReal.ofReal_le_ofReal (neg_le_neg hz.1)).trans_lt hx.2⟩
  have yQS : -tau ∈ V :=
    ⟨neg_lt_zero.mpr kB, by simpa only [neg_neg] using iDE⟩
  have yQT : -tau / 2 ∈ V := by
    refine ⟨by linarith, ?_⟩
    exact (ENNReal.ofReal_le_ofReal (show -(-tau / 2) ≤ tau by linarith)).trans_lt
      iDE
  have hVne : V.Nontrivial := ⟨-tau, yQS, -tau / 2, yQT, by linarith⟩
  have p9D : (fun t : ℝ => t + T / 2) '' V ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨by linarith [ht.1], ?_⟩
    have heq : T / 2 - (t + T / 2) = -t := by ring
    rw [heq]
    exact ht.2
  let dem : bY 3 G.f9.carrier V :=
    dEV.translate (T / 2) p9D yQR hVne
  obtain ⟨Fclosed, yQU, yQV⟩ :=
    p7C axL bPi bJI
      kB b5j hT1 hTT G hcomplete a63 d7 kq hcompact
  have lV : ∀ t ∈ Ico (-tau) 0, dem.metric t = Fclosed.metric t := by
    intro t ht
    change dEV.metric (t + T / 2) = Fclosed.metric t
    rw [yQP]
    exact (yQU t ht).symm
  obtain ⟨F, d5s, csS⟩ :=
    yQW kB iDE dem Fclosed lV
  refine ⟨F, d5s, ?_⟩
  intro q m K hK hKJ
  let c := extChartAt (𝓡 3) q
  let a := fun k (z : ℝ × EuclideanSpace ℝ (Fin 3)) =>
    ((S.flow (G.subsequence k)).flow.metric z.1).c7
      ((fun y => ((G.embedding k).toFun (0, y)).2) ∘ c.symm) z.2
  let b := fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
    (dEV.metric z.1).c7 c.symm z.2
  let gi := fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
    (dem.metric z.1).c7 c.symm z.2
  let gc := fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
    (Fclosed.metric z.1).c7 c.symm z.2
  let g := fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
    (F.metric z.1).c7 c.symm z.2
  let d : ℝ × EuclideanSpace ℝ (Fin 3) := (T / 2, 0)
  let shift := fun z : ℝ × EuclideanSpace ℝ (Fin 3) => z + d
  have hshift : Continuous shift := continuous_id.add continuous_const
  have hsource (k : ℕ) : (fun z => a k (z + d)) = f q k := by
    funext z
    change ((S.flow (G.subsequence k)).flow.metric (z.1 + T / 2)).c7
        ((fun y => ((G.embedding k).toFun (0, y)).2) ∘ c.symm) (z.2 + 0) =
      ((a63 (G.subsequence k)).metric z.1).c7
        ((fun y => ((G.embedding k).toFun (0, y)).2) ∘ c.symm) z.2
    rw [d7, add_zero]
  have htarget : (fun z => b (z + d)) = gi := by
    funext z
    change (dEV.metric (z.1 + T / 2)).c7 c.symm (z.2 + 0) =
      (dEV.metric (z.1 + T / 2)).c7 c.symm z.2
    rw [add_zero]
  have iDu (k : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin 3)) :
      iteratedFDeriv ℝ m (f q k) z = iteratedFDeriv ℝ m (a k) (shift z) := by
    rw [← hsource k]
    exact iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := a k) m d z
  have fUj (z : ℝ × EuclideanSpace ℝ (Fin 3)) :
      iteratedFDeriv ℝ m gi z = iteratedFDeriv ℝ m b (shift z) := by
    rw [← htarget]
    exact iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := b) m d z
  have hinterior : ∀ L : Set (ℝ × EuclideanSpace ℝ (Fin 3)),
      IsCompact L → L ⊆ (I ∩ Iio 0) ×ˢ c.target → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m (f q k)) (iteratedFDeriv ℝ m gi) atTop L := by
    intro L hL hLV
    have himage : shift '' L ⊆ W ×ˢ c.target := by
      rintro _ ⟨z, hz, rfl⟩
      have ht : z.1 ∈ V := ⟨(hLV hz).1.2, (hLV hz).1.1⟩
      have htime := p9D (mem_image_of_mem (fun t : ℝ => t + T / 2) ht)
      change z.1 + T / 2 ∈ W ∧ z.2 + 0 ∈ c.target
      exact ⟨htime, by simpa only [add_zero] using (hLV hz).2⟩
    have H := yQQ q m (shift '' L) (hL.image hshift) himage
    change TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (a k))
      (iteratedFDeriv ℝ m b) atTop (shift '' L) at H
    have Hcomp := (H.comp shift).mono (show L ⊆ shift ⁻¹' (shift '' L) from
      fun z hz => mem_image_of_mem shift hz)
    apply (Hcomp.congr ?_).congr_right ?_
    · exact Eventually.of_forall fun k z _ => (iDu k z).symm
    · exact fun z _ => (fUj z).symm
  have hI : IsOpen I :=
    isOpen_Iio.preimage (ENNReal.continuous_ofReal.comp continuous_neg)
  have hJ : acV T0 = I ∩ Iic 0 := by
    ext t
    exact and_comm
  have dVK : EqOn g gi ((I ∩ Iio 0) ×ˢ c.target) := by
    intro z hz
    change (F.metric z.1).c7 c.symm z.2 =
      (dem.metric z.1).c7 c.symm z.2
    rw [d5s ⟨hz.1.2, hz.1.1⟩]
  have cZv : EqOn g gc (Icc (-tau) 0 ×ˢ c.target) := by
    intro z hz
    change (F.metric z.1).c7 c.symm z.2 =
      (Fclosed.metric z.1).c7 c.symm z.2
    rw [csS hz.1]
  change TendstoUniformlyOn
    (fun k => iteratedFDerivWithin ℝ m (f q k) (acV T0 ×ˢ c.target))
    (iteratedFDerivWithin ℝ m g (acV T0 ×ˢ c.target)) atTop K
  rw [hJ] at hKJ ⊢
  exact yNu hI
    (isOpen_extChartAt_target (I := 𝓡 3) q) kB dVK cZv m hinterior
    (fun L hL hLC => yQV q m L hL hLC) hK hKJ
end PoincareMT.M30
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
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2400000 in
theorem yPJ
    (axL : bvE.{0})
    (bPi : deh.{0, 0})
    (bJI : cTX.{0})
    (bFE : c3z.{0, 0, 0, 0, 0})
    (yPK : ∀ {a b : ℝ} (H : axa 3 a b),
      Nonempty (b17 H))
    (S : aew.{u})
    {tau T bcO B rho v : ℝ}
    (kB : 0 < tau) (b5j : tau < T) (hT1 : T ≤ 1)
    (hTT : T < bcO) (jD : 0 < rho) (hv : 0 < v)
    (hcompact : bT0 S)
    (aAA : ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
      Nonempty (aJN S k A bcO B eta))
    (z9 : ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal (v / (Real.sqrt (S.scale k)) ^ 3) ≤
        m7 ((S.flow k).metric (S.base k).1)
          (S.aj2 k rho)) :
    Nonempty (ab9 S (Icc (-tau) 0)) := by
  classical
  have hT : 0 < T := kB.trans b5j
  have f02 : 0 < bcO := hT.trans hTT
  have cQ : Icc (-T) (0 : ℝ) ⊆ Icc (-bcO) 0 := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have fpJ : Icc (-tau) (0 : ℝ) ⊆ Icc (-bcO) 0 := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hne (d : ℝ) (hd : 0 < d) : (Icc (-d) (0 : ℝ)).Nontrivial :=
    ⟨-d, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩, by linarith⟩
  have mgC := z9.mono fun _ hk => mgD hk
  obtain ⟨sigma, oO, E, O, hO, eyU, iDp, mgE, mgF, iDq⟩ :=
    yN9 S rho v bcO B jD f02 hcompact aAA mgC
  let W (k : ℕ) : ℝ := (k : ℝ) + rho + 2
  let D (k : ℕ) := (S.flow (sigma k)).slice (S.base (sigma k)).1
  let U (k : ℕ) : TopologicalSpace.Opens (D k).carrier :=
    ⟨S.aj2 (sigma k) (W k), dVH S (sigma k) (W k)⟩
  have hW (k : ℕ) : 0 < W k := by dsimp [W]; positivity
  let p (k : ℕ) : U k :=
    ⟨(S.base (sigma k)).2, (eyP S (sigma k) (hW k)).1⟩
  let gbar (k : ℕ) : RiemannianMetric 3 (D k).carrier :=
    M13.ado ((S.flow (sigma k)).metric (S.base (sigma k)).1)
      (S.scale (sigma k)) (S.aez (sigma k))
  let : ∀ k, Qq (U k) := fun k =>
    (eyP S (sigma k) (hW k)).2
  let cJX (k : ℕ) : bY 3 (U k) (Icc (-T) 0) :=
    Poincare.Geometry.bY.ad8.asr (O k) cQ ordConnected_Icc (hne T hT)
  obtain ⟨H, hH⟩ := p7E
    hT jD hv (fun k => U k) cJX p
    (fun k t ht x => iDp k t (cQ ht) x)
    (Eventually.of_forall mgF) iDq
  choose e eWY mfr using hH
  let a63 (k : ℕ) : bY 3 (H.sequence.carrier k).carrier (Icc (-bcO) 0) :=
    (O k).a5z (e k)
  have d7 : ∀ k t, (a63 k).metric t =
      (H.sequence.flow k).flow.metric (t + T / 2) :=
    p7K H.sequence cJX e mfr
  have kq (k : ℕ) (t : ℝ) (ht : t ∈ Icc (-bcO) 0)
      (x : (H.sequence.carrier k).carrier) :
      ((a63 k).connection t).iQ x ≤ B := by
    rw [bY.ibj]
    exact iDp k t ht (e k x)
  have aiA (k : ℕ) :
      ((a63 k).connection 0).aF (H.sequence.flow k).base = 1 := by
    rw [bY.fMk, eWY]
    exact mgE k
  have hball (k : ℕ) (A : ℝ) :
      ((a63 k).metric 0).ball (H.sequence.flow k).base A =
        (e k) ⁻¹' (((O k).metric 0).ball (p k) A) := by
    ext x
    change ((a63 k).metric 0).edist (H.sequence.flow k).base x < ENNReal.ofReal A ↔ _
    rw [bY.jyB, eWY]
    rfl
  have yPL (A : ℝ) (hA : 0 < A) : ∀ᶠ k : ℕ in atTop,
      Qe (closure (((a63 k).metric 0).ball (H.sequence.flow k).base A)) := by
    filter_upwards [iDq A hA] with k hk
    rw [hball]
    change IsCompact (closure ((e k).toHomeomorph ⁻¹' (((O k).metric 0).ball (p k) A)))
    rw [← (e k).toHomeomorph.preimage_closure]
    exact (e k).toHomeomorph.isCompact_preimage.mpr hk
  obtain ⟨HC⟩ := yPK H
  let G := HC.apv
  have hzero : (0 : ℝ) ∈ Ioo (-T / 2) (T / 2) := ⟨by linarith, by linarith⟩
  have hcomplete : G.f9.aio (G.m4.w9 0) :=
    HC.drp 0 hzero
  obtain ⟨F, aya, qO⟩ := p7C
    axL bPi bJI kB b5j hT1 hTT G hcomplete a63 d7
    (Eventually.of_forall kq) yPL
  let psi (k : ℕ) (x : G.f9.carrier) := ((G.embedding k).toFun (0, x)).2
  let yPM : mO := {
    domain := Icc (-bcO) 0
    ordConnected := ordConnected_Icc
    nontrivial := hne bcO f02 }
  have abH (k : ℕ) (t : ℝ) (ht : t ∈ Icc (-bcO) 0)
      (x : (H.sequence.carrier k).carrier) :
      ((a63 k).connection t).agn x ≤ 1 / ((k : ℝ) + 1) := by
    have hid := adY.ddj
      ((a63 k).connection t) ((O k).connection t) isOpen_univ
      (e k).contMDiff.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ x)
    rw [hid, Cylinder.mfZ
      (J := yPM) (E k).embedding (O k) (hO k) t ht (e k x)]
    apply (div_le_iff₀ (S.aez (sigma k))).mpr
    exact (E k).bA1 t ht (e k x).val (e k x).property
  let axR (k : ℕ) : bY 3 (H.sequence.carrier k).carrier (Icc (-T) 0) :=
    Poincare.Geometry.bY.ad8.asr (a63 k)
      cQ ordConnected_Icc (hne T hT)
  have aDz (t : ℝ) (ht : t ∈ Icc (-tau) 0) (x : G.f9.carrier) :
      Tendsto (fun k => ((axR (G.subsequence k)).connection t).agn
        (psi k x)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => le_max_right _ _)
      (fun k => abH (G.subsequence k) t (fpJ ht) (psi k x))
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp G.ahP.tendsto_atTop
  have a0E := yLN bFE kB b5j G axR F qO aDz
  let L0 : akC.{0} (Icc (-tau) 0) :=
    yO0 kB b5j G axR F aya HC.drp
      (Eventually.of_forall fun k t ht x => kq k t (fpJ ht) x)
      (Eventually.of_forall aiA) a0E
  let L := ber.{u} L0
  let a (k : ℕ) : G.f9.carrier → U (G.subsequence k) :=
    e (G.subsequence k) ∘ psi k
  have aad (k : ℕ) : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (psi k) (G.exhaustion k) :=
    Poincare.emz (G.ae9 k)
      (fun x hx =>
        ((G.embedding k).aVQ (G.ae9 k) hzero hx).contMDiffWithinAt)
      (fun x hx => (G.embedding k).dcy (G.ae9 k) hzero hx)
  have ha (k : ℕ) : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (a k) (G.exhaustion k) := by
    intro x
    exact (aad k x).comp (𝓡 3) (U (G.subsequence k))
      ((e (G.subsequence k)).isLocalDiffeomorph (psi k x.val))
  have hemb (k : ℕ) : Topology.IsOpenEmbedding (fun x : G.exhaustion k => a k x.val) :=
    (e (G.subsequence k)).toHomeomorph.isOpenEmbedding.comp
      ((G.embedding k).baT (G.ae9 k) hzero).isOpenEmbedding_restrict
  let p9g (k : ℕ) := Cylinder.restrict
    (V := (U (G.subsequence k) : Set (D (G.subsequence k)).carrier))
    (E (G.subsequence k)).embedding fpJ (Subset.refl _)
  let out (k : ℕ) := p9h L0 (U (G.subsequence k))
    (p9g k) (G.exhaustion k) (G.ae9 k) (a k) (hemb k) (ha k)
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
    time := fun _ => tau
    af7 := fun _ => kB
    p7y := monotone_const
    afN := fun _ => Subset.refl _
    bJr := fun _ _ hI => Eventually.of_forall fun _ => hI }
  have p9i : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨by linarith, le_rfl⟩
  have hbase (k : ℕ) : a k G.m4.base = p (G.subsequence k) := by
    have hb := congrArg Prod.snd (G.ay7 k)
    change psi k G.m4.base = (H.sequence.flow (G.subsequence k)).base at hb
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
    change (E (G.subsequence k)).embedding.aaF 0 (fpJ h0)
      (a k G.m4.base).val = S.base (sigma (G.subsequence k))
    rw [hbase]
    exact (E (G.subsequence k)).aL2 _ (p (G.subsequence k)).val
      (p (G.subsequence k)).property
  · intro A hA
    let C : ℝ := (3 : ℝ) ^ 3 * max B 1
    let R : ℝ := Real.exp (C * bcO) * A
    have hC : 0 ≤ C := mul_nonneg (by positivity) (zero_le_one.trans (le_max_right B 1))
    have hR : 0 < R := mul_pos (Real.exp_pos _) hA
    have m5 (i : ℕ) (t : ℝ) (ht : t ∈ Icc (-bcO) 0)
        (x : (H.sequence.carrier i).carrier) (w : Qk (𝓡 3) x) :
        |((a63 i).connection t).e4 x w w| ≤ C * ((a63 i).metric t).inner x w w := by
      have hQ : 0 ≤ ((a63 i).metric t).inner x w w := by
        by_cases hw : w = 0
        · subst w; simp
        · exact (((a63 i).metric t).pos x w hw).le
      have hnorm := ((a63 i).connection t).bxt x w
      have hdim : Module.finrank ℝ (Qk (𝓡 3) x) = 3 := finrank_euclideanSpace_fin
      simp only [Fintype.card_fin, hdim] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((kq i t ht x).trans (le_max_left B 1))
          (by positivity)) hQ)
    have hgrowth : ∀ᶠ k : ℕ in atTop, A < W (G.subsequence k) := by
      obtain ⟨N, hN⟩ := exists_nat_ge A
      filter_upwards [G.ahP.tendsto_atTop.eventually
        (eventually_ge_atTop N)] with k hk
      have hNk : (N : ℝ) ≤ (G.subsequence k : ℝ) := by exact_mod_cast hk
      dsimp [W]
      linarith
    have hcover := G.evg hzero hzero hcomplete
      hR (show (1 : ℝ) < 2 by norm_num)
    have hclosed : Qe (closure ((G.m4.w9 0).ball G.m4.base (2 * R))) :=
      (G.m4.w9 0).aLd hcomplete
        G.m4.base (2 * R)
    obtain ⟨N, hN⟩ := G.aoZ hclosed
    filter_upwards [hgrowth, hcover, eventually_ge_atTop N] with k hk hcover hkN x hx
    have aRG : (gbar (G.subsequence k)).ball (S.base (sigma (G.subsequence k))).2 A ⊆
        U (G.subsequence k) := by
      intro y hy
      change y ∈ S.aj2 (sigma (G.subsequence k)) (W (G.subsequence k))
      rw [← c3A]
      exact hy.trans_le (ENNReal.ofReal_le_ofReal hk.le)
    have iDr : x ∈ (gbar (G.subsequence k)).ball (S.base (sigma (G.subsequence k))).2 A := by
      rwa [c3A]
    let xu : U (G.subsequence k) := ⟨x, aRG iDr⟩
    have hxu : xu ∈ ((O (G.subsequence k)).metric 0).ball (p (G.subsequence k)) A := by
      rw [j0I (gbar (G.subsequence k)) (U (G.subsequence k))
        ((O (G.subsequence k)).metric 0) (eyU (G.subsequence k))
        (p (G.subsequence k)) aRG]
      exact iDr
    let z := (e (G.subsequence k)).symm xu
    have hz : z ∈ ((a63 (G.subsequence k)).metric 0).ball
        (H.sequence.flow (G.subsequence k)).base A := by
      rw [hball]
      change e (G.subsequence k) ((e (G.subsequence k)).symm xu) ∈
        ((O (G.subsequence k)).metric 0).ball (p (G.subsequence k)) A
      rw [Diffeomorph.apply_symm_apply]
      exact hxu
    have mgG : (0 : ℝ) ∈ Icc (-bcO) 0 := ⟨by linarith, le_rfl⟩
    have mgH : -T / 2 ∈ Icc (-bcO) (0 : ℝ) := ⟨by linarith, by linarith⟩
    have hcmp := (a63 (G.subsequence k)).d7o
      (convex_Icc (-bcO) 0) (Subset.refl _) (H.sequence.flow (G.subsequence k)).base
      A C mgG mgH (fun t ht y _ w => m5 (G.subsequence k) t ht y w)
    have bWB : |(-T / 2) - (0 : ℝ)| ≤ bcO := by
      rw [sub_zero, abs_of_neg (by linarith : -T / 2 < 0)]
      linarith
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left bWB hC)
    have iDs : z ∈ ((a63 (G.subsequence k)).metric (-T / 2)).ball
        (H.sequence.flow (G.subsequence k)).base R :=
      (hcmp hz).trans_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hexp hA.le))
    have href : (a63 (G.subsequence k)).metric (-T / 2) =
        (H.sequence.flow (G.subsequence k)).w9 0 := by
      rw [d7]
      congr 1
      ring
    rw [href] at iDs
    obtain ⟨y, hy, hpy⟩ := hcover iDs
    have hay : a k y = xu := by
      change e (G.subsequence k) (psi k y) = xu
      change psi k y = z at hpy
      rw [hpy]
      exact (e (G.subsequence k)).apply_symm_apply xu
    refine ⟨ULift.up y, G.auQ hkN (hN (subset_closure hy)), p9i, ?_⟩
    change (E (G.subsequence k)).embedding.aaF 0 (fpJ p9i) (a k y).val = _
    rw [hay]
    exact (E (G.subsequence k)).aL2 _ xu.val xu.property
  · dsimp only
    intro q j r K hK dnV eps oQ
    rcases q with ⟨q⟩
    let V := Qa ℝ (Fin 3)
    let : Qh (V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    let : Qh (V →L[ℝ] V →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let Z := ℝ × V
    let Bilin := V →L[ℝ] V →L[ℝ] ℝ
    let c := extChartAt (𝓡 3) q
    let Q := Icc (-tau) (0 : ℝ) ×ˢ c.target
    let f : ℕ → Z → Bilin := fun k z =>
      ((a63 (G.subsequence k)).metric z.1).c7 (psi k ∘ c.symm) z.2
    let g : Z → Bilin := fun z => (F.metric z.1).c7 c.symm z.2
    have hKQ : K ⊆ Q := by
      intro z hz
      have ht := (dnV hz).1
      change z ∈ aXr (ber.{u} L0) (ULift.up q) at ht
      rw [iDt] at ht
      exact ht
    have agz (z : Z) (hz : z ∈ K) : c.symm z.2 ∈ G.exhaustion j := (dnV hz).2
    have hQ : UniqueDiffOn ℝ Q :=
      (uniqueDiffOn_Icc (show -tau < (0 : ℝ) by linarith)).prod
        (isOpen_extChartAt_target (I := 𝓡 3) q).uniqueDiffOn
    have lC (y : V) (hy : y ∈ c.target) : Qs (𝓡 3) (𝓡 3) ∞ c.symm y :=
      (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hy).contMDiffAt
        (extChartAt_target_mem_nhds' hy)
    let yPN (i : ℕ) : bY 3 (H.sequence.carrier i).carrier (Icc (-tau) 0) :=
      Poincare.Geometry.bY.ad8.asr (a63 i)
        fpJ ordConnected_Icc (hne tau kB)
    have hsource : ∀ᶠ k : ℕ in atTop, ∀ z ∈ K, ContDiffWithinAt ℝ ∞ (f k) Q z := by
      filter_upwards [eventually_ge_atTop j] with k hk z hz
      have hmap := (G.embedding k).aVQ (G.ae9 k) hzero
        (G.auQ hk (agz z hz))
      exact ((yPN (G.subsequence k)).smooth.gDJ
        (hmap.comp z.2 (lC z.2 (hKQ hz).2)) (hKQ hz).1).mono
          (prod_mono subset_rfl (subset_univ _))
    have abE (z : Z) (hz : z ∈ K) : ContDiffWithinAt ℝ ∞ g Q z :=
      (F.smooth.gDJ
        (lC z.2 (hKQ hz).2) (hKQ hz).1).mono
          (prod_mono subset_rfl (subset_univ _))
    have hscalar (aa bb : Fin 3) : Qm
        (fun k => iteratedFDerivWithin ℝ r
          (fun z => f k z (EuclideanSpace.basisFun (Fin 3) ℝ aa)
            (EuclideanSpace.basisFun (Fin 3) ℝ bb)) Q)
        (iteratedFDerivWithin ℝ r
          (L0.carrier.ahT q
            (fun t x v w => (L0.flow.metric t).inner x v w) aa bb) Q) atTop K := by
      let Eval : Bilin →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ bb)).comp
          (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ aa))
      let mgI := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin r => Z) Bilin ℝ Eval
      have bJa : Qm
          (fun k => iteratedFDerivWithin ℝ r (f k) Q)
          (iteratedFDerivWithin ℝ r g Q) atTop K := qO q r K hK hKQ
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
    refine ⟨max j N, le_max_left _ _, ?_⟩
    intro k hk
    have hjk : j ≤ k := (le_max_left _ _).trans hk
    have hNk : N ≤ k := (le_max_right _ _).trans hk
    refine ⟨?_, ?_⟩
    · intro z hz
      have ht := (dnV hz).1
      exact ht
    · intro aa bb z hz
      have hxs : c.symm z.2 ∈ G.exhaustion k := G.auQ hjk (agz z hz)
      let p9j (i : ℕ) : bY 3 (U i) (Icc (-tau) 0) :=
        Poincare.Geometry.bY.ad8.asr (O i)
          fpJ ordConnected_Icc (hne tau kB)
      have iDu := p9k
        L0 (U (G.subsequence k)) (p9g k) (p9j (G.subsequence k))
        (fun t ht x v w => hO (G.subsequence k) t (fpJ ht) x v w)
        (G.ae9 k) (a k) (ha k).contMDiffOn (out k)
        (fun _ _ _ => rfl) q aa bb r z (hKQ hz) hxs
      have fUj := p9l.{u}
        L0 q aa bb r z (hKQ hz)
      have hcoeff : (fun y : Z => f k y (EuclideanSpace.basisFun (Fin 3) ℝ aa)
            (EuclideanSpace.basisFun (Fin 3) ℝ bb)) =
          (fun y : Z => ((p9j (G.subsequence k)).metric y.1).c7
            (a k ∘ c.symm) y.2 (EuclideanSpace.basisFun (Fin 3) ℝ aa)
              (EuclideanSpace.basisFun (Fin 3) ℝ bb)) := by
        funext y
        have hc := ((O (G.subsequence k)).metric y.1).nZz
          (e (G.subsequence k)) (psi k ∘ c.symm)
        rw [RiemannianMetric.gn3,
          RiemannianMetric.gn3] at hc
        exact congrArg (fun b => b y.2 (EuclideanSpace.basisFun (Fin 3) ℝ aa)
          (EuclideanSpace.basisFun (Fin 3) ℝ bb)) hc
      rw [iDu, fUj, ← hcoeff]
      exact hN k hNk aa bb z hz
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1800000 in
theorem yO5
    {S : aew.{u}} {T tau : ℝ} (hT : 0 < T)
    (b2c : T < tau)
    (G : ab9 S (Ioc (-T) 0))
    (Y : TopologicalSpace.Opens G.limit.carrier.carrier) (N : ℕ)
    (P : ℕ → bY 3 Y (Icc (-tau) 0))
    (agz : ∀ k, (Y : Set G.limit.carrier.carrier) ⊆
      G.exhaustion.space (k + N))
    (d7 : ∀ k s (_hs : s ∈ Icc (-tau) 0)
        (hsG : s ∈ Icc (-G.exhaustion.time (k + N)) 0)
        (x : Y) (v w : Qk (𝓡 3) x),
      ((P k).metric s).inner x v w =
        (G.embedding (k + N)).abL s hsG x.val
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : Y → G.limit.carrier.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : Y → G.limit.carrier.carrier) x w))
    (kq : ∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ k t,
      t ∈ Icc (-tau) 0 → ∀ x : Y,
        ((P k).connection t).aah m x ≤ D)
    (q : G.limit.carrier.carrier) (U : Set (Qa ℝ (Fin 3)))
    (hU : IsOpen U) (hUc : U ⊆ (extChartAt (𝓡 3) q).target)
    (psi : Qa ℝ (Fin 3) → Y)
    (aad : Qg (𝓡 3) (𝓡 3) ∞ psi U)
    (dek : ∀ x ∈ U, (psi x).val = (extChartAt (𝓡 3) q).symm x)
    (hi : ∀ x ∈ U, (mfderiv (𝓡 3) (𝓡 3) psi x).IsInvertible) :
    (∀ k s (_hs : s ∈ Icc (-tau) 0)
        (_hsG : s ∈ Icc (-G.exhaustion.time (k + N)) 0),
      EqOn (((P k).metric s).c7 psi)
        (fun x => cvB G (k + N) q (s, x)) U) ∧
    (∀ r : ℕ, ∀ K : Set (ℝ × Qa ℝ (Fin 3)),
      Qe K → K ⊆ Ioc (-T) 0 ×ˢ U →
        Qm
          (fun k z => iteratedFDeriv ℝ r
            (((P k).metric z.1).c7 psi) z.2)
          (fun z => iteratedFDeriv ℝ r
            ((G.limit.flow.metric z.1).c7
              (extChartAt (𝓡 3) q).symm) z.2) atTop K) ∧
    ∀ K : Set (Qa ℝ (Fin 3)), Qe K → K ⊆ U →
      ∃ alpha beta : ℝ, 0 < alpha ∧ 0 ≤ beta ∧
        (∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (-tau) 0, ∀ x ∈ K, ∀ v,
          alpha * ‖v‖ ^ 2 ≤ ((P k).metric t).c7 psi x v v ∧
            ((P k).metric t).c7 psi x v v ≤ beta * ‖v‖ ^ 2) ∧
        ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
          ∀ z ∈ Icc (-tau) 0 ×ˢ K,
            ‖iteratedFDerivWithin ℝ m
              (fun z => ((P k).metric z.1).c7 psi z.2)
              (Icc (-tau) 0 ×ˢ U) z‖ ≤ B := by
  classical
  let E := Qa ℝ (Fin 3)
  let : Qh (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qh (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let c := extChartAt (𝓡 3) q
  have kB : 0 < tau := hT.trans b2c
  have p80 {x : E} (hx : x ∈ U) :
      Qs (𝓡 3) (𝓡 3) ∞ psi x :=
    (aad x hx).contMDiffAt (hU.mem_nhds hx)
  have p81 : ∀ k s (hs : s ∈ Icc (-tau) 0)
      (hsG : s ∈ Icc (-G.exhaustion.time (k + N)) 0),
      EqOn (((P k).metric s).c7 psi)
        (fun x => cvB G (k + N) q (s, x)) U := by
    intro k s hs hsG x hx
    have p82 : c.symm x ∈ G.exhaustion.space (k + N) := by
      have hy : (psi x).val ∈ (Y : Set G.limit.carrier.carrier) := (psi x).property
      rw [dek x hx] at hy
      exact agz k hy
    let X : l5 :=
      (S.flow (G.subsequence (k + N))).slice
        ((S.base (G.subsequence (k + N))).1 + s /
          S.scale (G.subsequence (k + N)))
    let : Qb X.carrier := X.topologicalSpace
    let : Qd (Qa ℝ (Fin 3)) X.carrier := X.chartedSpace
    let : Qi (𝓡 3) ∞ X.carrier := X.isManifold
    let ef : G.limit.carrier.carrier → X.carrier :=
      (G.embedding (k + N)).forward s hsG
    have hlocal : (fun y : E => ef (c.symm y)) =ᶠ[𝓝 x]
        (fun y : E => ef ((psi y).val)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [dek y hy]
    have hsub : Qs (𝓡 3) (𝓡 3) ∞
        (Subtype.val : Y → G.limit.carrier.carrier) (psi x) :=
      contMDiff_subtype_val.contMDiffAt
    have hpoint : ef (c.symm x) = ef ((psi x).val) := by
      rw [dek x hx]
    have hderiv (v : E) :
        mfderiv (𝓡 3) (𝓡 3)
            (ef ∘ c.symm) x v =
          mfderiv (𝓡 3) (𝓡 3)
            (ef ∘
              (Subtype.val : Y → G.limit.carrier.carrier) ∘ psi) x v := by
      have hd := hlocal.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
      convert congrArg (fun f => f v) hd using 1 <;> rfl
    have yO6 : Qs (𝓡 3) (𝓡 3) ∞ ef (c.symm x) := by
      simpa only [ef] using
        ((G.embedding (k + N)).aa6 s hsG (c.symm x) p82).contMDiffAt
          ((G.exhaustion.ak0 (k + N)).mem_nhds p82)
    have yO7 : Qs (𝓡 3) (𝓡 3) ∞ ef ((psi x).val) := by
      have p83 : (psi x).val ∈ G.exhaustion.space (k + N) :=
        agz k (psi x).property
      simpa only [ef] using
        ((G.embedding (k + N)).aa6 s hsG (psi x).val
          p83).contMDiffAt
          ((G.exhaustion.ak0 (k + N)).mem_nhds
            p83)
    have yO8 : Qs (𝓡 3) (𝓡 3) ∞
        ((Subtype.val : Y → G.limit.carrier.carrier) ∘ psi) x :=
      hsub.comp x (p80 hx)
    have hc : Qs (𝓡 3) (𝓡 3) ∞ c.symm x := by
      dsimp [c]
      exact contMDiffOn_extChartAt_symm (n := ∞) q |>.contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds (hUc hx))
    have j02 (v : E) := mfderiv_comp_apply x
      (yO6.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)) v
    have yO9 (v : E) := mfderiv_comp_apply x
      (yO7.mdifferentiableAt (by simp))
      (yO8.mdifferentiableAt (by simp)) v
    have p84 (v : E) :
        mfderiv (𝓡 3) (𝓡 3)
            (ef ∘ (Subtype.val : Y → G.limit.carrier.carrier) ∘ psi) x v =
          mfderiv (𝓡 3) (𝓡 3) ef ((psi x).val)
            (mfderiv (𝓡 3) (𝓡 3)
              ((Subtype.val : Y → G.limit.carrier.carrier) ∘ psi) x v) := by
      simpa only [Function.comp_apply] using yO9 v
    ext v w
    simp only [cvB, dif_pos hsG]
    unfold RiemannianMetric.c7
    change ((P k).metric s).inner (psi x)
      (mfderiv (𝓡 3) (𝓡 3) psi x v)
      (mfderiv (𝓡 3) (𝓡 3) psi x w) = _
    rw [d7 k s hs hsG (psi x)
      (mfderiv (𝓡 3) (𝓡 3) psi x v)
      (mfderiv (𝓡 3) (𝓡 3) psi x w)]
    dsimp only [abI.abL]
    have p85 := mfderiv_comp_apply x
      (hsub.mdifferentiableAt (by simp))
      ((p80 hx).mdifferentiableAt (by simp))
    rw [← p85 v, ← p85 w, ← p84 v, ← p84 w,
      ← hderiv v, ← hderiv w, j02 v, j02 w, hpoint]
    change _ = (b69 S (G.subsequence (k + N)) s).inner
      (ef (c.symm x))
      (mfderiv (𝓡 3) (𝓡 3) (ef ∘ c.symm) x v)
      (mfderiv (𝓡 3) (𝓡 3) (ef ∘ c.symm) x w)
    rw [j02 v, j02 w]
    simp only [b69, M13.bHZ]
    rw [hpoint]
  have fO :
      (∀ k s (hs : s ∈ Icc (-tau) 0)
        (hsG : s ∈ Icc (-G.exhaustion.time (k + N)) 0),
      EqOn (((P k).metric s).c7 psi)
        (fun x => cvB G (k + N) q (s, x)) U) := p81
  have djy : ∀ r : ℕ, ∀ K : Set (ℝ × E),
      Qe K → K ⊆ Ioc (-T) 0 ×ˢ U →
      Qm
        (fun k z => iteratedFDeriv ℝ r
          (((P k).metric z.1).c7 psi) z.2)
        (fun z => iteratedFDeriv ℝ r
          (fun y => (G.limit.flow.metric z.1).c7 c.symm y) z.2) atTop K := by
    intro r K hK hKU
    have hvalid : ∀ᶠ k : ℕ in atTop, K ⊆
        Icc (-G.exhaustion.time (k + N)) 0 ×ˢ c.target := by
      obtain ⟨L, hL⟩ := eventually_atTop.mp
        (G.exhaustion.bJr (Prod.fst '' K) (hK.image continuous_fst)
          (by rintro _ ⟨z, hz, rfl⟩; exact (hKU hz).1))
      filter_upwards [eventually_ge_atTop L] with k hk
      intro z hz
      exact ⟨hL (k + N) (by omega) (mem_image_of_mem _ hz), hUc (hKU hz).2⟩
    have hKc : K ⊆ aXr G.limit q := by
      intro z hz
      exact ⟨(hKU hz).1, hUc (hKU hz).2⟩
    have nQ := j03
      G q r hK hKc
    have hshift : Qm
        (fun k z => iteratedFDeriv ℝ r
          (fun y : E => cvB G (k + N) q (z.1, y)) z.2)
        (fun z : ℝ × E => iteratedFDeriv ℝ r
          (fun y : E => (G.limit.flow.metric z.1).c7 c.symm y) z.2)
        atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact (tendsto_add_atTop_nat N).eventually
        ((Metric.tendstoUniformlyOn_iff.mp nQ) ε hε)
    apply hshift.congr
    filter_upwards [hvalid] with k hk
    intro z hz
    have hs : z.1 ∈ Icc (-tau) 0 :=
      ⟨by linarith [(hKU hz).1.1], (hKU hz).1.2⟩
    have heq :
        (fun y : E => ((P k).metric z.1).c7 psi y) =ᶠ[𝓝 z.2]
          (fun y : E => cvB G (k + N) q (z.1, y)) := by
      filter_upwards [hU.mem_nhds (hKU hz).2] with y hy
      exact p81 k z.1 hs (hk hz).1 hy
    exact ((heq.iteratedFDeriv ℝ r).self_of_nhds).symm
  have hbounds : ∀ K : Set E, Qe K → K ⊆ U →
      ∃ alpha beta : ℝ, 0 < alpha ∧ 0 ≤ beta ∧
        (∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (-tau) 0, ∀ x ∈ K, ∀ v,
          alpha * ‖v‖ ^ 2 ≤ ((P k).metric t).c7 psi x v v ∧
            ((P k).metric t).c7 psi x v v ≤ beta * ‖v‖ ^ 2) ∧
        ∀ m : ℕ, ∃ Bm : ℝ, 0 ≤ Bm ∧ ∀ᶠ k : ℕ in atTop,
          ∀ z ∈ Icc (-tau) 0 ×ˢ K,
            ‖iteratedFDerivWithin ℝ m
              (fun z => ((P k).metric z.1).c7 psi z.2)
              (Icc (-tau) 0 ×ˢ U) z‖ ≤ Bm := by
    intro K hK hKU
    let B0 := (G.limit.flow.metric 0).c7 c.symm
    have bka : Ql B0 K := by
      intro x hx
      exact ((G.limit.flow.metric 0).aii
        ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
          ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds
            (hUc (hKU hx))))).continuousAt.continuousWithinAt
    have eIS {x : E} (hx : x ∈ K) : ContDiffAt ℝ ∞ B0 x :=
      (G.limit.flow.metric 0).aii
        ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
          ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds (hUc (hKU hx))))
    have am1 : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B0 x v v := by
      intro x hx v hv
      apply (G.limit.flow.metric 0).pos
      have hi0 : (mfderiv (𝓡 3) (𝓡 3) c.symm x).IsInvertible := by
        simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
          isInvertible_mfderivWithin_extChartAt_symm (hUc (hKU hx))
      intro hz
      apply hv
      apply hi0.injective
      rw [map_zero]
      exact hz
    obtain ⟨a, ha, fFw⟩ := b4G hK bka am1
    have p86 : ∀ m : ℕ, Qm
        (fun k x => iteratedFDeriv ℝ m
          (((P k).metric 0).c7 psi) x)
        (iteratedFDeriv ℝ m B0) atTop K := by
      intro m
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain hε' := Metric.tendstoUniformlyOn_iff.mp
        (djy m ({0} ×ˢ K) (isCompact_singleton.prod hK) (by
          rintro ⟨t, x⟩ ⟨ht, hx⟩
          have ht0 : t = 0 := mem_singleton_iff.mp ht
          subst t
          exact ⟨⟨neg_lt_zero.mpr hT, le_rfl⟩, hKU hx⟩)) ε hε
      filter_upwards [hε'] with k hk
      intro x hx
      simpa only [B0] using hk (0, x) ⟨mem_singleton _, hx⟩
    have yPa := p86 0
    have hcoeff : Qm
        (fun k => ((P k).metric 0).c7 psi) B0 atTop K := by
      have h := (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → E)).comp_tendstoUniformlyOn yPa
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using! h
    obtain ⟨b, hb, a34⟩ := hcoeff.fNW hK bka
    have hterm : ∀ᶠ k : ℕ in atTop, ∀ x ∈ K, ∀ v,
        (a / 2) * ‖v‖ ^ 2 ≤ ((P k).metric 0).c7 psi x v v ∧
          ((P k).metric 0).c7 psi x v v ≤ b * ‖v‖ ^ 2 := by
      filter_upwards [a34,
        Metric.tendstoUniformlyOn_iff.mp hcoeff (a / 2) (by positivity)] with k hk hc0
      intro x hx v
      have hdist := hc0 x hx
      have hnorm : ‖((P k).metric 0).c7 psi x - B0 x‖ ≤ a / 2 := by
        simpa only [dist_eq_norm, norm_sub_rev] using hdist.le
      have zL : |((P k).metric 0).c7 psi x v v - B0 x v v| ≤
          (a / 2) * ‖v‖ ^ 2 := by
        calc
          |((P k).metric 0).c7 psi x v v - B0 x v v| ≤
              ‖((P k).metric 0).c7 psi x - B0 x‖ *
                (‖v‖ * ‖v‖) := by
            simpa only [sub_apply, Real.norm_eq_abs, mul_assoc] using
              (((P k).metric 0).c7 psi x - B0 x).le_opNorm₂ v v
          _ ≤ (a / 2) * (‖v‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_right hnorm
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = (a / 2) * ‖v‖ ^ 2 := by rw [pow_two]
      constructor
      · nlinarith [fFw x hx v, (abs_le.mp zL).1]
      · have a3U := ContinuousLinearMap.le_opNorm₂
          (((P k).metric 0).c7 psi x) v v
        calc
          ((P k).metric 0).c7 psi x v v ≤
              |((P k).metric 0).c7 psi x v v| := le_abs_self _
          _ ≤ ‖((P k).metric 0).c7 psi x‖ * (‖v‖ * ‖v‖) := by
            simpa only [Real.norm_eq_abs, mul_assoc] using a3U
          _ ≤ b * ‖v‖ ^ 2 := by
            simpa only [pow_two] using mul_le_mul_of_nonneg_right (hk x hx)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    obtain ⟨D, hD, mfI⟩ := kq 0
    let alpha := Real.exp (-2 * (3 : ℝ) * D * tau) * (a / 2)
    let beta := Real.exp (2 * (3 : ℝ) * D * tau) * b
    have aal : 0 < alpha := by dsimp [alpha]; positivity
    have aam : 0 ≤ beta := mul_nonneg (Real.exp_pos _).le (by linarith)
    have hell : ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (-tau) 0, ∀ x ∈ K, ∀ v,
        alpha * ‖v‖ ^ 2 ≤ ((P k).metric t).c7 psi x v v ∧
          ((P k).metric t).c7 psi x v v ≤ beta * ‖v‖ ^ 2 := by
      filter_upwards [hterm] with k hk t ht x hx v
      exact nF.jBd (P k) kB hD psi x
        (fun s hs => by
          simpa only [aO.aXU] using
            mfI k s hs (psi x)) (hk x hx) ht v
    refine ⟨alpha, beta, aal, aam, hell, ?_⟩
    apply nF.jBe atTop kB P
      (fun _ => U) (fun _ => K) (fun _ => psi)
      (fun _ => hU) (fun _ => hKU) (fun _ => aad) (fun _ => hi)
      aal aam hell
    · intro s
      obtain ⟨D, hD, hbound⟩ := kq s
      exact ⟨D, hD, Eventually.of_forall (fun k t ht x hx =>
        hbound k t (Ioo_subset_Icc_self ht) (psi x))⟩
    · intro j
      have hcont : Ql (iteratedFDeriv ℝ j B0) K := fun x hx =>
        ((eIS hx).continuousAt_iteratedFDeriv
          (by exact_mod_cast le_top : (j : ℕ∞ω) ≤ ∞)).continuousWithinAt
      obtain ⟨Z, hZ, hbound⟩ := (p86 j).fNW hK hcont
      exact ⟨Z, by linarith, hbound⟩
  exact ⟨fO, djy, hbounds⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space d5.abd
private theorem yP7
    {X : Type*} {Z : Type*} [Qb X] [Qb Z]
    [Qd (Qa ℝ (Fin 3)) X]
    [Qd (Qa ℝ (Fin 3)) Z]
    (U : TopologicalSpace.Opens Z) (e : X → U)
    (he : Qt (𝓡 3) (𝓡 3) ∞ ((Subtype.val : U → Z) ∘ e)) :
    Qt (𝓡 3) (𝓡 3) ∞ e := by
  have hU := Poincare.auM (𝓡 3) U
  intro x
  have hix := hU (e x)
  apply ((he x).comp (𝓡 3) U hix.localInverse_isLocalDiffeomorphAt).congr_of_eventuallyEq
  filter_upwards [(he x).contMDiffAt.continuousAt.preimage_mem_nhds
    (hix.localInverse.open_source.mem_nhds hix.localInverse_mem_source)] with y hy
  exact Subtype.ext (hix.localInverse_right_inv hy).symm
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1800000 in
theorem yP0
    (axL : bvE.{u})
    {S : aew.{u}} {T : ℝ} (hT : 0 < T)
    (G : ab9 S (Ioc (-T) 0))
    (ajQ : ∀ k, da2 (S.flow k))
    (hcompact : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      Qe (closure (S.aj2 (G.subsequence k) A)))
    (aAA : ∀ A : ℝ, 0 < A →
      ∃ delta : ℝ, 0 < delta ∧ ∃ B : ℝ, 0 ≤ B ∧
        ∀ᶠ k : ℕ in atTop,
          Nonempty (aJN S (G.subsequence k)
            A (T + delta) B 1))
    (Y : TopologicalSpace.Opens G.limit.carrier.carrier)
    (hY : Qe (closure (Y : Set G.limit.carrier.carrier))) :
    ∃ W delta B : ℝ, 0 < W ∧ 0 < delta ∧ 0 ≤ B ∧ ∃ N : ℕ,
      ∃ E : ∀ k : ℕ, aJN S
          (G.subsequence (k + N)) W (T + delta) B 1,
      ∃ f : ∀ k : ℕ, Y →
          ((S.flow (G.subsequence (k + N))).slice
            (S.base (G.subsequence (k + N))).1).carrier,
      ∃ P : ℕ → bY 3 Y (Icc (-(T + delta)) 0),
        (∀ k, Qt (𝓡 3) (𝓡 3) ∞ (f k)) ∧
        (∀ k, closure (Y : Set G.limit.carrier.carrier) ⊆
          G.exhaustion.space (k + N)) ∧
        (∀ k (h0 : (0 : ℝ) ∈ Icc (-G.exhaustion.time (k + N)) 0) (x : Y),
          (G.embedding (k + N)).aaF 0 h0 x.val =
            Sigma.mk (S.base (G.subsequence (k + N))).1 (f k x)) ∧
        (∀ k (x : Y), f k x ∈ S.aj2 (G.subsequence (k + N)) W) ∧
        (∀ k s (hs : s ∈ Icc (-(T + delta)) 0) (x : Y)
            (v w : Qk (𝓡 3) x),
          ((P k).metric s).inner x v w =
            (E k).embedding.abL s hs (f k x)
              (mfderiv (𝓡 3) (𝓡 3) (f k) x v)
              (mfderiv (𝓡 3) (𝓡 3) (f k) x w)) ∧
        (∀ k s (hs : s ∈ Icc (-(T + delta)) 0) (x : Y),
          ((P k).connection s).aF x =
              (S.flow (G.subsequence (k + N))).scalar
                ((E k).embedding.aaF s hs (f k x)) /
                  S.scale (G.subsequence (k + N)) ∧
          ((P k).connection s).iQ x =
              (S.flow (G.subsequence (k + N))).aPX
                ((E k).embedding.aaF s hs (f k x)) /
                  S.scale (G.subsequence (k + N)) ∧
          ((P k).connection s).agn x =
              ((S.flow (G.subsequence (k + N))).connection
                ((E k).embedding.aaF s hs (f k x)).1).agn
                  ((E k).embedding.aaF s hs (f k x)).2 /
                    S.scale (G.subsequence (k + N))) ∧
        (∀ k s (_hs : s ∈ Icc (-(T + delta)) 0)
            (hsG : s ∈ Icc (-G.exhaustion.time (k + N)) 0)
            (x : Y) (v w : Qk (𝓡 3) x),
          ((P k).metric s).inner x v w =
            (G.embedding (k + N)).abL s hsG x.val
              (mfderiv (𝓡 3) (𝓡 3)
                (Subtype.val : Y → G.limit.carrier.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3)
                (Subtype.val : Y → G.limit.carrier.carrier) x w)) ∧
        (∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ k s,
          s ∈ Icc (-(T + delta / 2)) 0 → ∀ x : Y,
            ((P k).connection s).aah m x ≤ D) ∧
        ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
          ∀ s ∈ Icc (-(T + delta)) 0, ∀ x : Y,
            ((P k).connection s).agn x ≤ eta := by
  classical
  obtain ⟨R, hR, himage⟩ :=
    mgO G hY
  let W : ℝ := R + 1
  have hW : 0 < W := by dsimp [W]; linarith
  have hRW : R < W := by dsimp [W]; linarith
  obtain ⟨delta, hdelta, B, hB, yP8⟩ := aAA W hW
  have fIn : 0 < T + delta := add_pos hT hdelta
  let Gamma : ℝ := (R + W) / 2
  have ahj : 0 < Gamma := by dsimp [Gamma]; linarith
  obtain ⟨j, hj⟩ := edY G hY
  have htail := yP8.and ((hcompact Gamma ahj).and
    (himage.and (eventually_ge_atTop j)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  have hNk (k : ℕ) := hN (k + N) (by omega)
  let C (k : ℕ) :=
    (S.flow (G.subsequence (k + N))).slice
      (S.base (G.subsequence (k + N))).1
  let gbar (k : ℕ) : RiemannianMetric 3 (C k).carrier :=
    M13.ado
      ((S.flow (G.subsequence (k + N))).metric
        (S.base (G.subsequence (k + N))).1)
      (S.scale (G.subsequence (k + N)))
      (S.aez (G.subsequence (k + N)))
  have ahJ (k : ℕ) (r : ℝ) :
      (gbar k).ball (S.base (G.subsequence (k + N))).2 r =
        S.aj2 (G.subsequence (k + N)) r := by
    exact c3A S (G.subsequence (k + N)) r
  let U (k : ℕ) : TopologicalSpace.Opens (C k).carrier :=
    ⟨S.aj2 (G.subsequence (k + N)) W,
      dVH S (G.subsequence (k + N)) W⟩
  let E (k : ℕ) : aJN S
      (G.subsequence (k + N)) W (T + delta) B 1 :=
    Classical.choice (hNk k).1
  have hsource (k : ℕ) := j0J (E k) hW fIn
  let axR (k : ℕ) : bY 3 (U k) (Icc (-(T + delta)) 0) :=
    Classical.choose (hsource k)
  have hsrc (k : ℕ) := (Classical.choose_spec (hsource k)).1
  have yP (k : ℕ) := (Classical.choose_spec (hsource k)).2.1
  have agz (k : ℕ) : closure (Y : Set G.limit.carrier.carrier) ⊆
      G.exhaustion.space (k + N) := by
    intro x hx
    exact G.exhaustion.avu (hNk k).2.2.2 (hj hx)
  have hzero (k : ℕ) : (0 : ℝ) ∈ Icc (-G.exhaustion.time (k + N)) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 _).le, le_rfl⟩
  choose mgP a8z yP9 using fun k : ℕ =>
    yOZ G (k + N)
  let f (k : ℕ) : Y → (C k).carrier := fun x => mgP k x.val
  have hpoint (k : ℕ) (h0 : (0 : ℝ) ∈ Icc (-G.exhaustion.time (k + N)) 0)
      (x : Y) : (G.embedding (k + N)).aaF 0 h0 x.val =
        (⟨(S.base (G.subsequence (k + N))).1, f k x⟩ :
          (S.flow (G.subsequence (k + N))).point) := yP9 k h0 x.val
  have eWX (k : ℕ) : Qt (𝓡 3) (𝓡 3) ∞ (f k) := by
    intro x
    have ax7 : x.val ∈ (mgP k).source := by
      rw [a8z k]
      exact agz k (subset_closure x.property)
    have hloc := (mgP k).isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      ax7
    exact (Poincare.auM (𝓡 3) Y x).comp
      (𝓡 3) (C k).carrier hloc
  have p9q (k : ℕ) (x : Y) : f k x ∈ S.aj2
      (G.subsequence (k + N)) R := by
    obtain ⟨y, hy, heq⟩ := (hNk k).2.2.1 x (subset_closure x.property)
    have hxy : f k x = y := by
      exact eq_of_heq (Sigma.mk.inj_iff.mp
        ((hpoint k (hzero k) x).symm.trans (heq (hzero k)))).2
    simpa only [hxy] using hy
  have hfx (k : ℕ) (x : Y) : f k x ∈ S.aj2
      (G.subsequence (k + N)) W := by
    have hy := p9q k x
    rw [← ahJ k W]
    rw [← ahJ k R] at hy
    change (gbar k).edist (S.base (G.subsequence (k + N))).2 (f k x) < ENNReal.ofReal W
    change (gbar k).edist (S.base (G.subsequence (k + N))).2 (f k x) < ENNReal.ofReal R at hy
    exact hy.trans_le (ENNReal.ofReal_mono hRW.le)
  have edZ (k : ℕ) (x : Y) : f k x ∈ (U k : Set (C k).carrier) := hfx k x
  let eU (k : ℕ) : Y → U k := fun x => ⟨f k x, edZ k x⟩
  have hfU (k : ℕ) : Qt (𝓡 3) (𝓡 3) ∞ (eU k) := by
    apply yP7 (U k) (eU k)
    change IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f k)
    exact eWX k
  let P (k : ℕ) : bY 3 Y (Icc (-(T + delta)) 0) :=
    (axR k).caM (eU k) (hfU k)
      (fun s => (((axR k).metric s).atF
        (eU k) (hfU k)).abj)
  have eW0 (k : ℕ) (s : ℝ) (hs : s ∈ Icc (-(T + delta)) 0)
      (x : Y) (v w : Qk (𝓡 3) x) :
      ((P k).metric s).inner x v w =
        (E k).embedding.abL s hs (f k x)
          (mfderiv (𝓡 3) (𝓡 3) (f k) x v)
          (mfderiv (𝓡 3) (𝓡 3) (f k) x w) := by
    have he : Qn (𝓡 3) (𝓡 3) ∞ (eU k) := (hfU k).contMDiff
    have hd := mfderiv_comp x
      (contMDiff_subtype_val (n := ∞) (eU k x) |>.mdifferentiableAt (by simp))
      ((he x).mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) (f k) x =
      (mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : U k → (C k).carrier) (eU k x)).comp
        (mfderiv (𝓡 3) (𝓡 3) (eU k) x) at hd
    change (((axR k).metric s).atF
        (eU k) (hfU k)).inner x v w = _
    rw [RiemannianMetric.eod,
      hsrc k s hs (eU k x)]
    rw [hd]
    rfl
  have nZ (k : ℕ) (x : Y) :
      (E k).embedding.aaF 0 (by constructor <;> linarith [fIn]) (f k x) =
        (G.embedding (k + N)).aaF 0 (hzero k) x.val := by
    rw [(E k).aL2 _ (f k x) (hfx k x)]
    exact (hpoint k (hzero k) x).symm
  have eW7 (k : ℕ) (s : ℝ)
      (hs : s ∈ Icc (-(T + delta)) 0)
      (hsG : s ∈ Icc (-G.exhaustion.time (k + N)) 0) (x : Y) :
      (E k).embedding.aaF s hs (f k x) =
        (G.embedding (k + N)).aaF s hsG x.val := by
    have hall := Cylinder.j0P (E k).embedding
      (G.embedding (k + N)) ordConnected_Icc ordConnected_Icc
      (hfx k x) (agz k (subset_closure x.property))
      (s := 0) (by constructor <;> linarith) (hzero k) (nZ k x)
    exact hall s hs hsG
  have faf (k : ℕ) (s : ℝ)
      (hs : s ∈ Icc (-(T + delta)) 0)
      (hsG : s ∈ Icc (-G.exhaustion.time (k + N)) 0)
      (x : Y) (v w : Qk (𝓡 3) x) :
      ((P k).metric s).inner x v w =
        (G.embedding (k + N)).abL s hsG x.val
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : Y → G.limit.carrier.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : Y → G.limit.carrier.carrier) x w) := by
    have hfun : (fun y : Y => (E k).embedding.forward s hs (f k y)) =
        (fun y : Y => (G.embedding (k + N)).forward s hsG y.val) := by
      funext y
      exact eq_of_heq (Sigma.mk.inj_iff.mp (eW7 k s hs hsG y)).2
    have yQa := (E k).embedding.aa6 s hs
    have gLO := (G.embedding (k + N)).aa6 s hsG
    have k5f :=
      (yQa.contMDiffAt ((U k).isOpen.mem_nhds (hfx k x))).mdifferentiableAt
        (show (∞ : ℕ∞ω) ≠ 0 by simp)
    have cmI :=
      (eWX k x).contMDiffAt.mdifferentiableAt
        (show (∞ : ℕ∞ω) ≠ 0 by simp)
    have dPM := mfderiv_comp_apply x
      k5f cmI
    have yQb :=
      (gLO.contMDiffAt
        ((G.exhaustion.ak0 (k + N)).mem_nhds
          (agz k (subset_closure x.property)))).mdifferentiableAt
        (show (∞ : ℕ∞ω) ≠ 0 by simp)
    have yQc :=
      (Poincare.auM (𝓡 3) Y x).mdifferentiableAt
        (show (∞ : ℕ∞ω) ≠ 0 by simp)
    have hME := mfderiv_comp_apply x yQb yQc
    have yA := congrArg (fun z : Y →
        ((S.flow (G.subsequence (k + N))).slice
          ((S.base (G.subsequence (k + N))).1 +
            s / S.scale (G.subsequence (k + N)))).carrier =>
      S.scale (G.subsequence (k + N)) *
        ((S.flow (G.subsequence (k + N))).metric
          ((S.base (G.subsequence (k + N))).1 +
            s / S.scale (G.subsequence (k + N)))).inner (z x)
          (mfderiv (𝓡 3) (𝓡 3) z x v) (mfderiv (𝓡 3) (𝓡 3) z x w)) hfun
    simp only [Function.comp_def] at dPM hME
    rw [dPM v, dPM w, hME v, hME w] at yA
    rw [eW0 k s hs x v w]
    exact yA
  let J : mO := {
    domain := Icc (-(T + delta)) 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨-(T + delta), ⟨le_rfl, by linarith⟩, 0,
      ⟨by linarith, le_rfl⟩, by linarith⟩ }
  have hscalar (k : ℕ) (s : ℝ) (hs : s ∈ Icc (-(T + delta)) 0)
      (x : Y) :
      ((P k).connection s).aF x =
        (S.flow (G.subsequence (k + N))).scalar
          ((E k).embedding.aaF s hs (f k x)) /
          S.scale (G.subsequence (k + N)) := by
    exact (Cylinder.j0N (C := C k) (U := U k) (J := J)
      (E k).embedding (f k)
      (eWX k).contMDiff (edZ k) (P k) (eW0 k) s hs x).1
  have yQd (k : ℕ) (s : ℝ) (hs : s ∈ Icc (-(T + delta)) 0)
      (x : Y) :
      ((P k).connection s).iQ x =
        (S.flow (G.subsequence (k + N))).aPX
          ((E k).embedding.aaF s hs (f k x)) /
          S.scale (G.subsequence (k + N)) ∧
      ((P k).connection s).agn x =
        ((S.flow (G.subsequence (k + N))).connection
          ((E k).embedding.aaF s hs (f k x)).1).agn
            ((E k).embedding.aaF s hs (f k x)).2 /
              S.scale (G.subsequence (k + N)) := by
    have h := Cylinder.j0N (C := C k) (U := U k) (J := J)
      (E k).embedding (f k)
      (eWX k).contMDiff (edZ k) (P k) (eW0 k) s hs x
    exact ⟨h.2.1, h.2.2⟩
  have jw : StrictMono (fun k : ℕ => G.subsequence (k + N)) :=
    G.ahP.comp (fun _ _ h => Nat.add_lt_add_right h N)
  have aDz (eta : ℝ) (jh : 0 < eta) : ∀ᶠ k : ℕ in atTop,
      ∀ s ∈ Icc (-(T + delta)) 0, ∀ x : Y,
        ((P k).connection s).agn x ≤ eta := by
    exact p74 S ajQ
      (fun k => G.subsequence (k + N)) jw fIn hB E f
      (Eventually.of_forall fun k => (eWX k).contMDiff) hfx P eW0 eta jh
  have iDw (k : ℕ) (s : ℝ) (hs : s ∈ Icc (-(T + delta)) 0)
      (x : U k) : ((axR k).connection s).iQ x ≤ B := by
    rw [(Cylinder.f03 (C := C k) (U := U k) (J := J)
      (E k).embedding (axR k)
      (hsrc k) s hs x).2]
    apply (div_le_iff₀ (S.aez (G.subsequence (k + N)))).mpr
    exact (le_abs_self _).trans ((E k).apC s hs x.val x.property)
  refine ⟨W, delta, B, hW, hdelta, hB, N, E, f, P, eWX, agz, hpoint,
    hfx, eW0, ?_, faf, ?_, aDz⟩
  · intro k s hs x
    exact ⟨hscalar k s hs x, yQd k s hs x⟩
  · intro m
    obtain ⟨D, hD, hbound⟩ :=
      yNm
        axL 3 m B (T + delta) (T + delta / 2) R W
          (by linarith) (by linarith) hR hRW
    refine ⟨D, hD.le, ?_⟩
    intro k s hs x
    have yQe : Qe (closure ((gbar k).ball
        (S.base (G.subsequence (k + N))).2 Gamma)) := by
      rw [ahJ k Gamma]
      exact (hNk k).2.1
    have fEJ := hbound (C k).carrier (gbar k)
      (S.base (G.subsequence (k + N))).2 (U k)
      (by exact (ahJ k W).symm) (axR k) (yP k) (iDw k)
      yQe s hs (eU k x) (by
        rw [ahJ k R]
        exact p9q k x)
    have hnorm := ((P k).connection s).ckG
      ((axR k).connection s) isOpen_univ (hfU k).contMDiff.contMDiffOn
      (fun y _ => ⟨(hfU k y).mfderivToContinuousLinearEquiv (by simp), rfl⟩)
      (fun _ _ _ _ => rfl) m (mem_univ x)
    rw [hnorm]
    exact fEJ
end PoincareMT.M30
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
open aaI
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem yRx
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (q : G.limit.carrier.carrier)
    {K : Set (ℝ × Qa ℝ (Fin 3))}
    (hK : Qe K) (hKc : K ⊆ aXr G.limit q)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∀ᶠ k in atTop,
      K ⊆ Icc (-G.exhaustion.time k) 0 ×ˢ (extChartAt (𝓡 3) q).target ∧
      ∀ p ∈ K, (extChartAt (𝓡 3) q).symm p.2 ∈ G.exhaustion.space k ∧
        ∀ ht : p.1 ∈ Icc (-G.exhaustion.time k) 0,
          |(S.flow (G.subsequence k)).aPX
              ((G.embedding k).aaF p.1 ht ((extChartAt (𝓡 3) q).symm p.2)) /
                S.scale (G.subsequence k) -
            (G.limit.flow.connection p.1).iQ
              ((extChartAt (𝓡 3) q).symm p.2)| < delta := by
  let E := Qa ℝ (Fin 3)
  let : Qh (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qh (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let c := extChartAt (𝓡 3) q
  let g := fun t => (G.limit.flow.metric t).c7 c.symm
  let A := fun k (p : ℝ × E) => aax
    (fun x => cvB G k q (p.1, x)) p.2
  let A0 := fun p : ℝ × E => aax (g p.1) p.2
  have qO : Qm A A0 atTop K :=
    p9Q
      (f := fun k t x => cvB G k q (t, x))
      (g := g) (K := K) (l := atTop) (n := 3)
      (fun m _ => j03 G q m hK hKc)
  let fYS : mO := ⟨J, G.limit.flow.interval, G.limit.flow.nontrivial⟩
  have hcoeff := G.limit.flow.smooth.c0S
    (isOpen_extChartAt_target (I := 𝓡 3) q) (contMDiffOn_extChartAt_symm q)
  have hfinite : Ql (Bootstrap.ah6 2 (fun p : ℝ × E => g p.1 p.2))
      (J ×ˢ c.target) := by
    apply continuousOn_pi.mpr
    intro m
    exact nF.gxG
      (Proofs.M11.exE fYS)
      (isOpen_extChartAt_target (I := 𝓡 3) q) hcoeff m
  have hA0 : Ql A0 K := by
    have H := ((aEy 3).continuous.comp_continuousOn hfinite).mono hKc
    apply H.congr
    intro p _hp
    exact (aRi (fun z : ℝ × E => g z.1 z.2) p).symm
  have bEO : ∀ p ∈ K, (A0 p).1.IsInvertible := fun p hp =>
    (G.limit.flow.metric p.1).aDh q (hKc hp).2
  have acn := yRt
    hK hA0 bEO qO
  have hc : Ql c.symm c.target := (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn
  have hmap : Ql (fun p : ℝ × E => c.symm p.2) K :=
    hc.comp continuousOn_snd (fun p hp => (hKc hp).2)
  obtain ⟨j, hj⟩ := edY G (hK.image_of_continuousOn hmap)
  have htime := G.exhaustion.bJr (Prod.fst '' K)
    (hK.image continuous_fst) (by rintro _ ⟨p, hp, rfl⟩; exact (hKc hp).1)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp acn delta hdelta,
    htime, eventually_ge_atTop j] with k hk htk hjk
  refine ⟨fun p hp => ⟨htk (mem_image_of_mem _ hp), (hKc hp).2⟩, ?_⟩
  intro p hp
  have agz : c.symm p.2 ∈ G.exhaustion.space k :=
    G.exhaustion.avu hjk (hj (mem_image_of_mem _ hp))
  refine ⟨agz, ?_⟩
  intro ht
  let e := bX8 G k p.1 ht
  let h := b69 S (G.subsequence k) p.1
  let D := M13.aol
    ((S.flow (G.subsequence k)).connection
      ((S.base (G.subsequence k)).1 + p.1 / S.scale (G.subsequence k)))
    (S.scale (G.subsequence k)) (S.aez (G.subsequence k))
  let V := c.target ∩ c.symm ⁻¹' G.exhaustion.space k
  have hV : IsOpen V := hc.isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 3) q) (G.exhaustion.ak0 k)
  have lC (y : E) (hy : y ∈ c.target) : Qs (𝓡 3) (𝓡 3) ∞ c.symm y :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hy)
  have hdiff : e.MDifferentiable (𝓡 3) (𝓡 3) := by
    constructor
    · intro x hx
      exact ((dGb G k p.1 ht hx).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
    · intro y hy
      exact ((fpI G k p.1 ht hy).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
  have he : Qg (𝓡 3) (𝓡 3) ∞ (e ∘ c.symm) V := by
    intro y hy
    exact ((dGb G k p.1 ht hy.2).comp y
      (lC y hy.1)).contMDiffWithinAt
  have hi : ∀ y ∈ V, (mfderiv (𝓡 3) (𝓡 3) (e ∘ c.symm) y).IsInvertible := by
    intro y hy
    rw [mfderiv_comp y (hdiff.mdifferentiableAt hy.2)
      ((lC y hy.1).mdifferentiableAt (by simp))]
    exact (show (mfderiv (𝓡 3) (𝓡 3) e (c.symm y)).IsInvertible from
      ⟨hdiff.mfderiv hy.2, rfl⟩).comp
        (Poincare.Manifold.VectorField.b4g hy.1)
  have hpull := nF.loo D hV he hi
    (show p.2 ∈ V from ⟨(hKc hp).2, agz⟩)
  have hhom := M13.aNS
    ((S.flow (G.subsequence k)).metric
      ((S.base (G.subsequence k)).1 + p.1 / S.scale (G.subsequence k)))
    (S.scale (G.subsequence k)) (S.aez (G.subsequence k))
  have jg := M13.b4W _ h
    (Diffeomorph.refl (𝓡 3) _ ∞) (S.scale (G.subsequence k))
    (S.aez (G.subsequence k)) hhom
    ((S.flow (G.subsequence k)).connection
      ((S.base (G.subsequence k)).1 + p.1 / S.scale (G.subsequence k))) D (e (c.symm p.2))
  have hsource : nF.ca7 (A k p) =
      (S.flow (G.subsequence k)).aPX
        ((G.embedding k).aaF p.1 ht (c.symm p.2)) / S.scale (G.subsequence k) := by
    have adD : (fun y => cvB G k q (p.1, y)) =
        h.c7 (e ∘ c.symm) := by
      funext y
      simp only [cvB, dif_pos ht]
      rfl
    dsimp only [A]
    rw [adD]
    exact hpull.trans jg
  have htarget : nF.ca7 (A0 p) =
      (G.limit.flow.connection p.1).iQ (c.symm p.2) :=
    nF.loo (G.limit.flow.connection p.1)
      (isOpen_extChartAt_target (I := 𝓡 3) q) (contMDiffOn_extChartAt_symm q)
      (fun y hy => Poincare.Manifold.VectorField.b4g hy)
      (hKc hp).2
  have H := hk p hp
  rw [hsource, htarget] at H
  simpa only [Real.dist_eq, abs_sub_comm] using H
theorem yRy
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J)
    {I : Set ℝ} (hI : Qe I) (hIJ : I ⊆ J)
    {K : Set G.limit.carrier.carrier} (hK : Qe K)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∀ᶠ k in atTop,
      I ⊆ Icc (-G.exhaustion.time k) 0 ∧ K ⊆ G.exhaustion.space k ∧
      ∀ t ∈ I, ∀ ht : t ∈ Icc (-G.exhaustion.time k) 0, ∀ x ∈ K,
        |(S.flow (G.subsequence k)).aPX
            ((G.embedding k).aaF t ht x) / S.scale (G.subsequence k) -
          (G.limit.flow.connection t).iQ x| < delta := by
  classical
  let : LocallyCompactSpace G.limit.carrier.carrier :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin 3)) G.limit.carrier.carrier
  obtain ⟨s, C, hC, hcover⟩ :=
    hK.fNT (𝓡 3) isOpen_univ (subset_univ _)
  have hall := (Filter.eventually_all_finite s.finite_toSet).mpr fun q hq =>
    yRx G q (hI.prod (hC q hq).2.2.2.2.1)
      (Set.prod_mono hIJ (hC q hq).2.2.2.2.2) hdelta
  obtain ⟨j, hj⟩ := edY G hK
  filter_upwards [hall, G.exhaustion.bJr I hI hIJ, eventually_ge_atTop j]
    with k hk htime hjk
  refine ⟨htime, fun x hx => G.exhaustion.avu hjk (hj hx), ?_⟩
  intro t htI ht x hx
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (hcover hx)
  have hxC : x ∈ C q := interior_subset hxq
  have ax7 := ((hC q hq).2.2.2.1 hxC).1
  have H := ((hk q hq).2 (t, (extChartAt (𝓡 3) q) x)
    ⟨htI, mem_image_of_mem _ hxC⟩).2 ht
  simpa only [(extChartAt (𝓡 3) q).left_inv ax7] using H
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
open aaI
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
private theorem yRI
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (q : G.limit.carrier.carrier)
    {K : Set (ℝ × Qa ℝ (Fin 3))}
    (hK : Qe K) (hKc : K ⊆ aXr G.limit q)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∀ᶠ k in atTop,
      K ⊆ Icc (-G.exhaustion.time k) 0 ×ˢ (extChartAt (𝓡 3) q).target ∧
      ∀ p ∈ K, (extChartAt (𝓡 3) q).symm p.2 ∈ G.exhaustion.space k ∧
        ∀ ht : p.1 ∈ Icc (-G.exhaustion.time k) 0,
          |(S.flow (G.subsequence k)).scalar
              ((G.embedding k).aaF p.1 ht ((extChartAt (𝓡 3) q).symm p.2)) /
                S.scale (G.subsequence k) -
            (G.limit.flow.connection p.1).aF
              ((extChartAt (𝓡 3) q).symm p.2)| < delta := by
  let E := Qa ℝ (Fin 3)
  let : Qh (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qh (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let c := extChartAt (𝓡 3) q
  let g := fun t => (G.limit.flow.metric t).c7 c.symm
  let A := fun k (p : ℝ × E) => aax
    (fun x => cvB G k q (p.1, x)) p.2
  let A0 := fun p : ℝ × E => aax (g p.1) p.2
  have qO : Qm A A0 atTop K :=
    p9Q
      (f := fun k t x => cvB G k q (t, x))
      (g := g) (K := K) (l := atTop) (n := 3)
      (fun m _ => j03 G q m hK hKc)
  let fYS : mO := ⟨J, G.limit.flow.interval, G.limit.flow.nontrivial⟩
  have hcoeff := G.limit.flow.smooth.c0S
    (isOpen_extChartAt_target (I := 𝓡 3) q) (contMDiffOn_extChartAt_symm q)
  have hfinite : Ql (Bootstrap.ah6 2 (fun p : ℝ × E => g p.1 p.2))
      (J ×ˢ c.target) := by
    apply continuousOn_pi.mpr
    intro m
    exact nF.gxG
      (Proofs.M11.exE fYS)
      (isOpen_extChartAt_target (I := 𝓡 3) q) hcoeff m
  have hA0 : Ql A0 K := by
    have h := ((aEy 3).continuous.comp_continuousOn hfinite).mono hKc
    apply h.congr
    intro p _hp
    exact (aRi (fun z : ℝ × E => g z.1 z.2) p).symm
  have bEO : ∀ p ∈ K, (A0 p).1.IsInvertible := fun p hp =>
    (G.limit.flow.metric p.1).aDh q (hKc hp).2
  obtain ⟨eta, jh, aYI⟩ := nF.iG.llF
    (hK.image_of_continuousOn hA0)
    (by rintro _ ⟨p, hp, rfl⟩; exact bEO p hp) hdelta
  have hc : Ql c.symm c.target :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn
  have hmap : Ql (fun p : ℝ × E => c.symm p.2) K :=
    hc.comp continuousOn_snd (fun p hp => (hKc hp).2)
  obtain ⟨j, hj⟩ := edY G (hK.image_of_continuousOn hmap)
  have htime := G.exhaustion.bJr (Prod.fst '' K)
    (hK.image continuous_fst) (by rintro _ ⟨p, hp, rfl⟩; exact (hKc hp).1)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp qO eta jh,
    htime, eventually_ge_atTop j] with k hk htk hjk
  refine ⟨fun p hp => ⟨htk (mem_image_of_mem _ hp), (hKc hp).2⟩, ?_⟩
  intro p hp
  have agz : c.symm p.2 ∈ G.exhaustion.space k :=
    G.exhaustion.avu hjk (hj (mem_image_of_mem _ hp))
  refine ⟨agz, ?_⟩
  intro ht
  let e := bX8 G k p.1 ht
  let h := b69 S (G.subsequence k) p.1
  let D := M13.aol
    ((S.flow (G.subsequence k)).connection
      ((S.base (G.subsequence k)).1 + p.1 / S.scale (G.subsequence k)))
    (S.scale (G.subsequence k)) (S.aez (G.subsequence k))
  let V := c.target ∩ c.symm ⁻¹' G.exhaustion.space k
  have hV : IsOpen V := hc.isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 3) q) (G.exhaustion.ak0 k)
  have lC (y : E) (hy : y ∈ c.target) : Qs (𝓡 3) (𝓡 3) ∞ c.symm y :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hy)
  have hdiff : e.MDifferentiable (𝓡 3) (𝓡 3) := by
    constructor
    · intro x hx
      exact ((dGb G k p.1 ht hx).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
    · intro y hy
      exact ((fpI G k p.1 ht hy).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
  have he : Qg (𝓡 3) (𝓡 3) ∞ (e ∘ c.symm) V := by
    intro y hy
    exact ((dGb G k p.1 ht hy.2).comp y
      (lC y hy.1)).contMDiffWithinAt
  have hi : ∀ y ∈ V, (mfderiv (𝓡 3) (𝓡 3) (e ∘ c.symm) y).IsInvertible := by
    intro y hy
    rw [mfderiv_comp y (hdiff.mdifferentiableAt hy.2)
      ((lC y hy.1).mdifferentiableAt (by simp))]
    exact (show (mfderiv (𝓡 3) (𝓡 3) e (c.symm y)).IsInvertible from
      ⟨hdiff.mfderiv hy.2, rfl⟩).comp
        (Poincare.Manifold.VectorField.b4g hy.1)
  have hpull := nF.iG.dBB D hV he hi
    (show p.2 ∈ V from ⟨(hKc hp).2, agz⟩)
  have hhom := M13.aNS
    ((S.flow (G.subsequence k)).metric
      ((S.base (G.subsequence k)).1 + p.1 / S.scale (G.subsequence k)))
    (S.scale (G.subsequence k)) (S.aez (G.subsequence k))
  have jg := M13.bgV _ h
    (Diffeomorph.refl (𝓡 3) _ ∞) (S.scale (G.subsequence k))
    (S.aez (G.subsequence k)) hhom
    ((S.flow (G.subsequence k)).connection
      ((S.base (G.subsequence k)).1 + p.1 / S.scale (G.subsequence k))) D (e (c.symm p.2))
  have hsource : nF.iG.aFc (A k p) =
      (S.flow (G.subsequence k)).scalar
        ((G.embedding k).aaF p.1 ht (c.symm p.2)) / S.scale (G.subsequence k) := by
    have adD : (fun y => cvB G k q (p.1, y)) =
        h.c7 (e ∘ c.symm) := by
      funext y
      simp only [cvB, dif_pos ht]
      rfl
    dsimp only [A]
    rw [adD]
    exact hpull.trans jg
  have htarget : nF.iG.aFc (A0 p) =
      (G.limit.flow.connection p.1).aF (c.symm p.2) :=
    nF.iG.dBB (G.limit.flow.connection p.1)
      (isOpen_extChartAt_target (I := 𝓡 3) q) (contMDiffOn_extChartAt_symm q)
      (fun y hy => Poincare.Manifold.VectorField.b4g hy)
      (hKc hp).2
  have yJ := aYI (A0 p) (mem_image_of_mem _ hp) (A k p)
    (by simpa only [dist_comm] using hk p hp)
  rwa [hsource, htarget] at yJ
theorem iDo
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J)
    {I : Set ℝ} (hI : Qe I) (hIJ : I ⊆ J)
    {K : Set G.limit.carrier.carrier} (hK : Qe K)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∀ᶠ k in atTop,
      I ⊆ Icc (-G.exhaustion.time k) 0 ∧ K ⊆ G.exhaustion.space k ∧
      ∀ t ∈ I, ∀ ht : t ∈ Icc (-G.exhaustion.time k) 0, ∀ x ∈ K,
        |(S.flow (G.subsequence k)).scalar
            ((G.embedding k).aaF t ht x) / S.scale (G.subsequence k) -
          (G.limit.flow.connection t).aF x| < delta := by
  classical
  let : LocallyCompactSpace G.limit.carrier.carrier :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin 3)) G.limit.carrier.carrier
  obtain ⟨s, C, hC, hcover⟩ :=
    hK.fNT (𝓡 3) isOpen_univ (subset_univ _)
  have hall := (Filter.eventually_all_finite s.finite_toSet).mpr fun q hq =>
    yRI G q (hI.prod (hC q hq).2.2.2.2.1)
      (Set.prod_mono hIJ (hC q hq).2.2.2.2.2) hdelta
  obtain ⟨j, hj⟩ := edY G hK
  filter_upwards [hall, G.exhaustion.bJr I hI hIJ, eventually_ge_atTop j]
    with k hk htime hjk
  refine ⟨htime, fun x hx => G.exhaustion.avu hjk (hj hx), ?_⟩
  intro t htI ht x hx
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (hcover hx)
  have hxC : x ∈ C q := interior_subset hxq
  have ax7 := ((hC q hq).2.2.2.1 hxC).1
  have yJ := ((hk q hq).2 (t, (extChartAt (𝓡 3) q) x)
    ⟨htI, mem_image_of_mem _ hxC⟩).2 ht
  simpa only [(extChartAt (𝓡 3) q).left_inv ax7] using yJ
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space d5.abd
theorem qac
    (hC : kD.{u}) {S : aew.{u}}
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (hbound : bDu S)
    (G : bep
      (ba7 S) (bDz S) 1)
    (hcomplete : G.f9.aio G.adP) (j : ℕ) :
    let Y : TopologicalSpace.Opens G.f9.carrier :=
      ⟨G.exhaustion j, G.ae9 j⟩
    ∃ W T B : ℝ, 0 < W ∧ 0 < T ∧ 0 ≤ B ∧ ∃ N : ℕ,
      ∃ E : ∀ k : ℕ, aJN S (G.subsequence (k + N)) W T B 1,
      ∃ F : ℕ → bY 3 Y (Icc (-T) 0),
        (∀ (k : ℕ) (x : Y), (G.embedding (k + N) x.val).val ∈
          S.aj2 (G.subsequence (k + N)) W) ∧
        (∀ (k : ℕ) (s : ℝ) (hs : s ∈ Icc (-T) 0) (x : Y)
            (v w : TangentSpace (𝓡 3) x),
          ((F k).metric s).inner x v w = (E k).embedding.abL s hs
            (G.embedding (k + N) x.val).val
            (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => (G.embedding (k + N) y.val).val) x v)
            (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => (G.embedding (k + N) y.val).val) x w)) ∧
        (∀ (k : ℕ) (x : Y) (v w : TangentSpace (𝓡 3) x),
          ((F k).metric 0).inner x v w =
            (ba7 S (G.subsequence (k + N))).inner
              (G.embedding (k + N) x.val)
              (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => G.embedding (k + N) y.val) x v)
              (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => G.embedding (k + N) y.val) x w)) ∧
        ∀ m : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ k s, s ∈ Icc (-(T / 2)) 0 → ∀ x : Y,
          ((F k).connection s).aah m x ≤ D := by
  classical
  intro Y
  obtain ⟨R, hR, himage⟩ := G.yMt hcomplete
    (G.aWt j)
  let W := R + 1
  have hW : 0 < W := by dsimp [W]; linarith
  have hRW : R < W := by dsimp [W]; linarith
  obtain ⟨T, hT, B, hB, aAA⟩ :=
    mg1 hC H hbound W hW
  have ahj : 0 < (R + W) / 2 := by positivity
  have htail :=
    (G.ahP.tendsto_atTop.eventually (aAA 1 zero_lt_one)).and
      ((G.ahP.tendsto_atTop.eventually
        (H.bXL ((R + W) / 2) ahj)).and
        (himage.and (eventually_ge_atTop j)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  have hNk (k : ℕ) := hN (k + N) (by omega)
  let C (k : ℕ) := (S.flow (G.subsequence (k + N))).slice
    (S.base (G.subsequence (k + N))).1
  let g (k : ℕ) : RiemannianMetric 3 (C k).carrier :=
    M13.ado ((S.flow (G.subsequence (k + N))).metric
      (S.base (G.subsequence (k + N))).1)
      (S.scale (G.subsequence (k + N))) (S.aez (G.subsequence (k + N)))
  have ahJ (k : ℕ) (r : ℝ) :
      (g k).ball (S.base (G.subsequence (k + N))).2 r =
        S.aj2 (G.subsequence (k + N)) r :=
    c3A S (G.subsequence (k + N)) r
  let U (k : ℕ) : TopologicalSpace.Opens (C k).carrier :=
    ⟨S.aj2 (G.subsequence (k + N)) W,
      dVH S (G.subsequence (k + N)) W⟩
  let E (k : ℕ) : aJN S (G.subsequence (k + N)) W T B 1 :=
    Classical.choice (hNk k).1
  have hsource (k : ℕ) := j0J (E k) hW hT
  let axR (k : ℕ) : bY 3 (U k) (Icc (-T) 0) :=
    Classical.choose (hsource k)
  have hsrc (k : ℕ) := (Classical.choose_spec (hsource k)).1
  have yP (k : ℕ) := (Classical.choose_spec (hsource k)).2.1
  let f (k : ℕ) : Y → (deo S (G.subsequence (k + N))).carrier :=
    fun x => G.embedding (k + N) x.val
  have hf (k : ℕ) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f k) := by
    intro x
    exact (Poincare.auM (𝓡 3) Y x).comp (𝓡 3)
      (deo S (G.subsequence (k + N))).carrier
      (G.aRj (k + N)
        ⟨x.val, G.auQ (hNk k).2.2.2 x.property⟩)
  have hpoint (k : ℕ) (x : Y) :
      (f k x).val ∈ (g k).ball (S.base (G.subsequence (k + N))).2 R := by
    have xO := mem_image_of_mem Subtype.val
      ((hNk k).2.2.1 (mem_image_of_mem _ (subset_closure x.property)))
    rw [mg4] at xO
    exact (ahJ k R).symm ▸ xO
  have hU (k : ℕ) : (U k : Set (C k).carrier) =
      (g k).ball (S.base (G.subsequence (k + N))).2 W :=
    (ahJ k W).symm
  have edZ (k : ℕ) (x : Y) : (f k x).val ∈ U k := by
    change (f k x).val ∈ (U k : Set (C k).carrier)
    rw [hU k]
    exact (hpoint k x).trans_le (ENNReal.ofReal_le_ofReal hRW.le)
  let e (k : ℕ) : Y → U k := fun x => ⟨(f k x).val, edZ k x⟩
  have hpull (k : ℕ) := yLB (C k)
    (S.base (G.subsequence (k + N))).2 (g k) (U k) (axR k)
      (yP k) (f k) (hf k) (edZ k)
  let F (k : ℕ) : bY 3 Y (Icc (-T) 0) := Classical.choose (hpull k)
  have hF (k : ℕ) := Classical.choose_spec (hpull k)
  let J : mO := {
    domain := Icc (-T) 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨-T, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩,
      by linarith⟩ }
  have kq (k : ℕ) (s : ℝ) (hs : s ∈ Icc (-T) 0) (x : U k) :
      ((axR k).connection s).iQ x ≤ B := by
    rw [(Cylinder.f03 (J := J) (E k).embedding
      (axR k) (hsrc k) s hs x).2]
    apply (div_le_iff₀ (S.aez (G.subsequence (k + N)))).mpr
    exact (le_abs_self _).trans ((E k).apC s hs x.val x.property)
  refine ⟨W, T, B, hW, hT, hB, N, E, F, edZ, ?_, ?_, ?_⟩
  · intro k s hs x v w
    rw [(hF k).1 s x v w, hsrc k s hs]
    have he : ContMDiff (𝓡 3) (𝓡 3) ∞ (e k) := by
      apply (ContMDiff.subtypeVal_comp_iff (U k) (e k)).mp
      change ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val ∘ f k)
      exact (Poincare.auM (𝓡 3)
        (Poincare.atD (EuclideanSpace ℝ (Fin 3))
          (S.base (G.subsequence (k + N))).2)).contMDiff.comp (hf k).contMDiff
    have hderiv := mfderiv_comp x
      (contMDiff_subtype_val (n := ∞) (e k x) |>.mdifferentiableAt (by simp))
      ((he x).mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) (fun y : Y => (G.embedding (k + N) y.val).val) x =
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U k → (C k).carrier) (e k x)).comp
        (mfderiv (𝓡 3) (𝓡 3) (e k) x) at hderiv
    rw [hderiv]
    rfl
  · exact fun k x v w => (hF k).2.1 x v w
  · intro m
    obtain ⟨D, hD, axL⟩ := yNl
      hC.bfE 3 m B T R W hT hR hRW
    refine ⟨D, hD, ?_⟩
    intro k s hs x
    rw [(hF k).2.2 m s x]
    apply axL (C k).carrier (g k) (S.base (G.subsequence (k + N))).2 (U k)
      (hU k) (axR k) (yP k) (kq k) ?_ s hs (e k x) (hpoint k x)
    rw [ahJ]
    exact (hNk k).2.1
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem mg0
    (S : aew.{u}) (k : ℕ)
    (D : aO (ba7 S k))
    (x : (deo S k).carrier) :
    D.aF x =
      (S.flow k).scalar ⟨(S.base k).1, x.val⟩ / S.scale k := by
  let C := (S.flow k).slice (S.base k).1
  let g := (S.flow k).metric (S.base k).1
  let qad := M13.ado g (S.scale k) (S.aez k)
  let mg3 := M13.aol ((S.flow k).connection (S.base k).1)
    (S.scale k) (S.aez k)
  let i : (deo S k).carrier → C.carrier := Subtype.val
  have hi : Qt (𝓡 3) (𝓡 3) ∞ i :=
    Poincare.auM (𝓡 3) _
  have hscalar : D.aF x = mg3.aF x.val :=
    D.av9 mg3 isOpen_univ hi.contMDiff.contMDiffOn
      (fun y _ v w => gLt C (S.base k).2 qad y v w)
      (mem_univ x)
  have jg := M13.bgV g qad
    (Diffeomorph.refl (𝓡 3) C.carrier ∞) (S.scale k) (S.aez k)
    (M13.aNS g (S.scale k) (S.aez k))
    ((S.flow k).connection (S.base k).1) mg3 x.val
  exact hscalar.trans jg
theorem ySz
    (S : aew.{u}) (k : ℕ)
    (D : aO (ba7 S k)) :
    D.aF (bDz S k) = 1 := by
  rw [mg0]
  change S.scale k / S.scale k = 1
  exact div_self (ne_of_gt (S.aez k))
theorem ySA
    (S : aew.{u})
    (G : bep
      (ba7 S) (bDz S) 1)
    (hcover : ∀ R : ℝ, 0 < R → ∃ l : ℕ, ∀ᶠ k in atTop,
      (ba7 S (G.subsequence k)).ball
        (bDz S (G.subsequence k)) R ⊆
          G.embedding k '' G.exhaustion l) :
    ∀ R : ℝ, 0 < R → ∃ K : Set G.f9.carrier, Qe K ∧
      ∀ᶠ k in atTop, S.aj2 (G.subsequence k) R ⊆
        (fun x => (G.embedding k x).val) '' K := by
  intro R hR
  obtain ⟨l, hl⟩ := hcover R hR
  refine ⟨closure (G.exhaustion l), G.aWt l, ?_⟩
  filter_upwards [hl] with k hk x hx
  rw [← mg4 S (G.subsequence k) R] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨z, hz, rfl⟩ := hk hy
  exact ⟨z, subset_closure hz, rfl⟩
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.M30
open RiemannianMetric
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem ySN
    (hC : kD.{u}) {S : aew.{u}}
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (hbound : bDu S) :
    ∃ K gLS gLT : ℕ → ℝ,
      (∀ j, 0 ≤ K j) ∧ (∀ j, 0 < gLS j) ∧ (∀ j, 0 ≤ gLT j) ∧
      ∀ j : ℕ, ∀ᶠ k in atTop,
        Qe (closure ((ba7 S k).ball
          (bDz S k) ((j : ℝ) + 3))) ∧
        (∀ x ∈ (ba7 S k).ball
            (bDz S k) ((j : ℝ) + 3),
          (ba7 S k).abj.iQ x ≤ K j) ∧
        (∀ q ∈ (ba7 S k).ball
            (bDz S k) ((j : ℝ) + 1),
          ENNReal.ofReal (gLS j) ≤ (ba7 S k).e6
            ((ba7 S k).ball q 1)) ∧
        (ba7 S k).e6
            ((ba7 S k).ball (bDz S k) ((j : ℝ) + 3)) ≤
          ENNReal.ofReal (gLT j) := by
  obtain ⟨rho, v, jD, hv, z9⟩ :=
    ySL hC H hbound
  let a (j : ℕ) : ℝ := (j : ℝ) + 3
  have ha (j : ℕ) : 0 < a j := by dsimp [a]; positivity
  have aPA (j : ℕ) : a j < 3 * a j + 2 * rho := by linarith [ha j]
  choose K hK hderiv using fun j =>
    qaf hC H hbound
      (3 * a j + 2 * rho) ((ha j).trans (aPA j)) 0
  let gLS (j : ℕ) := cza 3 (K j) (a j + rho) v 1
  let gLT (j : ℕ) := akE 3 (K j) (a j)
  refine ⟨K, gLS, gLT, fun j => (hK j).le, ?_, ?_, ?_⟩
  · intro j
    exact jnC (by norm_num) (hK j).le
      (add_pos (ha j) jD) hv zero_lt_one
  · intro j
    exact (bl1 (by norm_num) (hK j).le (ha j)).le
  · intro j
    filter_upwards [z9, hderiv j,
      ySJ H
        (3 * a j + 2 * rho) ((ha j).trans (aPA j))] with k mg5 czG edP
    let g := ba7 S k
    let D := g.abj
    let p := bDz S k
    have chw : ∀ x ∈ g.ball p (3 * a j + 2 * rho), D.iQ x ≤ K j := by
      intro x hx
      simpa only [aO.aXU] using czG x hx
    have hsub : g.ball p (a j) ⊆ g.ball p (3 * a j + 2 * rho) :=
      fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal (aPA j).le)
    refine ⟨edP.of_isClosed_subset isClosed_closure (closure_mono hsub),
      fun x hx => chw x (hsub hx), ?_, ?_⟩
    · intro q hq
      have hqa : q ∈ g.ball p (a j) := hq.trans_le
        (ENNReal.ofReal_le_ofReal (by dsimp [a]; linarith))
      exact ((yNy g D p (by norm_num) (ha j) jD hv
        (hK j).le edP chw mg5 zero_lt_one
        (by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j])).2 q hqa).1
    · exact p8m g p (by norm_num)
        ((ha j).trans (aPA j)) (hK j).le edP D
        (fun x hx w => D.hJ5
          x (chw x hx) w) (ha j) (aPA j)
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qr M] [Qw M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qq M]
theorem wdd
    (P : aJL.{u})
    (K : oz 3 M) (hcompact : Qe (univ : Set M))
    (aLq : ¬ aWx K) (C b : ℝ) :
    ∃ t : ℝ, t < min b 0 ∧ ∃ p : M,
      C < au4 (K.flow.metric t) univ *
        Real.sqrt ((K.flow.connection t).aF p) := by
  obtain ⟨reference, _⟩ := K.a6N 0 le_rfl
  let tau : ℕ → ℝ := fun k => (k : ℝ) + 1
  have kB : ∀ k, 0 < tau k := fun k => by dsimp [tau]; positivity
  have wde : Tendsto tau atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  obtain ⟨B⟩ := P.imr K reference tau kB wde
  obtain ⟨L, _⟩ := P.ims K B.sequence
  have hdiam := wdb
    P hcompact aLq B.sequence L C
  have jg := B.sequence.fkc.comp
    L.convergence.ahP.tendsto_atTop
  obtain ⟨k, ⟨p, hp⟩, hk⟩ :=
    (hdiam.and (jg.eventually (eventually_gt_atTop (-min b 0)))).exists
  refine ⟨-B.sequence.scale (L.convergence.subsequence k), ?_, p, hp⟩
  simpa only [Function.comp_apply, neg_neg] using neg_lt_neg hk
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.bmS
theorem wfq
    {ε : ℝ} (hε : 0 < ε) {B₀ : ℝ → abl}
    (lZ : aiP ε (Ioc (-1 : ℝ) 0) B₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ B₁ : ℝ → abl,
      (∀ u ∈ Ioc (-1 : ℝ) 0, akJ ε (B₁ u)) →
      (∀ u ∈ Ioc (-1 : ℝ) 0, ∀ z : e8,
        z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ → ∀ j, j ≤ ⌊ε⁻¹⌋₊ → ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh (B₁ u)
                (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
              vh (B₀ u)
                (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)‖ ≤ η) →
      aiP ε (Ioc (-1 : ℝ) 0) B₁ := by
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
  have hη : 0 < η :=
    Real.sqrt_pos.2 (div_pos (mul_pos hθ (sub_pos.mpr hbε)) (by positivity))
  have boi : η ^ 2 = θ * (ε ^ 2 - b) / (4 * ((1 + θ) * C + 1)) :=
    Real.sq_sqrt (by positivity)
  have b8W : (4 * ((1 + θ) * C + 1)) * η ^ 2 = θ * (ε ^ 2 - b) := by
    rw [boi, mul_div_cancel₀ _ (by positivity)]
  refine ⟨η, hη, ?_⟩
  intro B₁ hs₁ nQ
  refine ⟨hs₁, (3 * ε ^ 2 + b) / 4, by linarith, ?_⟩
  intro u hu z hz
  have hu' : u < 1 := by linarith [hu.2]
  have zL : ah1 u (cJc u (B₁ u) (B₀ u))
      ⌊ε⁻¹⌋₊ z ≤ C * η ^ 2 := by
    apply hCb u ⟨hu.1.le, hu.2⟩ _ z ⟨hz.1.le, hz.2.le⟩ η hη.le
    · intro a c
      simp only [dDm]
      have hp : (0, z.2) ∈ (chartAt (Qa ℝ (Fin 2)) z.1).target ×ˢ
          Ioo (-ε⁻¹) ε⁻¹ := by
        rw [bfL]
        exact ⟨mem_univ _, hz⟩
      have hn := ((chartAt (Qa ℝ (Fin 2)) z.1).open_target.prod
        isOpen_Ioo).mem_nhds hp
      exact ((hs₁ u hu z.1 a c).contDiffAt hn).sub
        ((hs₀ u hu z.1 a c).contDiffAt hn)
    · simpa only [dDm] using nQ u hu z hz
  have hlim : ah1 u (B₀ u) ⌊ε⁻¹⌋₊ z ≤ b :=
    (abE u hu z hz).trans (le_max_left _ _)
  have aqO := fjZ hu' (B₁ u) (B₀ u)
    (hs₁ u hu) (hs₀ u hu) ⌊ε⁻¹⌋₊ z hz hθ
  have hsum := aqO.trans (add_le_add
    (mul_le_mul_of_nonneg_left hlim (by positivity))
    (mul_le_mul_of_nonneg_left zL (by positivity)))
  apply (mul_le_mul_iff_right₀ hθ).mp
  have jKt : 0 ≤ η ^ 2 := sq_nonneg _
  nlinarith
open adY
theorem wfs
    {ε : ℝ} (hε : 0 < ε) {B₀ : ℝ → abl}
    (lZ : aiP ε (Ioc (-1 : ℝ) 0) B₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ B₁ : ℝ → abl,
      (∀ u ∈ Ioc (-1 : ℝ) 0, akJ ε (B₁ u)) →
      (∀ u ∈ Ioc (-1 : ℝ) 0, ∀ z : e8,
        z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ → ∀ j, j ≤ ⌊ε⁻¹⌋₊ →
          ‖iteratedFDeriv ℝ j (fun p => aVP (B₁ u) z.1 z.2 p -
            aVP (B₀ u) z.1 z.2 p) 0‖ ≤ η) →
      aiP ε (Ioc (-1 : ℝ) 0) B₁ := by
  obtain ⟨η₀, hη₀, a2B⟩ :=
    wfq hε lZ
  let C := max ‖aqK.symm.toContinuousLinearMap‖ 1
  have hC : 1 ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let η := η₀ / C ^ ⌊ε⁻¹⌋₊
  have hη : 0 < η := div_pos hη₀ (pow_pos hCpos _)
  refine ⟨η, hη, ?_⟩
  intro B₁ hs₁ nQ
  apply a2B B₁ hs₁
  intro u hu z hz j hj a b
  have aoK : ‖aqK.symm.toContinuousLinearMap‖ ^ j ≤
      C ^ ⌊ε⁻¹⌋₊ :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) j).trans
      (pow_le_pow_right₀ hC hj)
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (fun p => aVP (B₁ u) z.1 z.2 p -
          aVP (B₀ u) z.1 z.2 p) 0‖ *
            ‖aqK.symm.toContinuousLinearMap‖ ^ j :=
      peG (lZ.1 u hu) (hs₁ u hu) z hz j a b
    _ ≤ η * C ^ ⌊ε⁻¹⌋₊ := mul_le_mul (nQ u hu z hz j hj) aoK
      (pow_nonneg (norm_nonneg _) _) hη.le
    _ = η₀ := div_mul_cancel₀ _ (ne_of_gt (pow_pos hCpos _))
theorem peB
    {ι : Type*} {l : Filter ι} {ε : ℝ} (hε : 0 < ε)
    {B₀ : ℝ → abl} {B : ι → ℝ → abl}
    (lZ : aiP ε (Ioc (-1 : ℝ) 0) B₀)
    (hsmooth : ∀ᶠ k in l, ∀ u ∈ Ioc (-1 : ℝ) 0,
      akJ ε (B k u))
    (nQ : ∀ η : ℝ, 0 < η → ∀ᶠ k in l,
      ∀ u ∈ Ioc (-1 : ℝ) 0, ∀ z : e8,
        z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ → ∀ j, j ≤ ⌊ε⁻¹⌋₊ →
          ‖iteratedFDeriv ℝ j (fun p => aVP (B k u) z.1 z.2 p -
            aVP (B₀ u) z.1 z.2 p) 0‖ ≤ η) :
    ∀ᶠ k in l, aiP ε (Ioc (-1 : ℝ) 0) (B k) := by
  obtain ⟨η, hη, a2B⟩ := wfs hε lZ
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
open adY
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem wfo
    (hconv : aqw G e)
    (nT : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2)
    (N : d9 (G.limit.flow.flow.metric 0))
    (hcompact : Qe (closure N.carrier)) (cQ : N.epsilon < 1 / 200)
    {s : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ z : e8,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j : ℕ, j ≤ ⌊N.epsilon⁻¹⌋₊ →
        ‖iteratedFDeriv ℝ j (fun y => s k •
          ((S.term (G.subsequence k)).flow.flow.metric 0).aiY
            (fun x => ((e k).toFun (0, aku N z.1 z.2 x)).2) y -
          s₀ • (G.limit.flow.flow.metric 0).aiY
            (aku N z.1 z.2) y) 0‖ ≤ η := by
  classical
  let : LocallyCompactSpace G.limit.carrier.carrier :=
    ChartedSpace.locallyCompactSpace E _
  let m := ⌊N.epsilon⁻¹⌋₊
  have hm : 1 ≤ m := by
    have htwo := N.fkh
    omega
  have hlocal (q : G.limit.carrier.carrier) :
      ∃ U ∈ 𝓝 q, ∀ᶠ k in atTop, ∀ z : e8,
        z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → N.cO z ∈ U →
        ∀ j : ℕ, j ≤ m →
          ‖iteratedFDeriv ℝ j (fun y => s k •
            ((S.term (G.subsequence k)).flow.flow.metric 0).aiY
              (fun x => ((e k).toFun (0, aku N z.1 z.2 x)).2) y -
            s₀ • (G.limit.flow.flow.metric 0).aiY
              (aku N z.1 z.2) y) 0‖ ≤ η := by
    obtain ⟨K, c79, aHh, hK⟩ := local_compact_nhds
      ((isOpen_extChartAt_source (I := 𝓡 3) q).mem_nhds (mem_extChartAt_source q))
    obtain ⟨C, hC, hCj⟩ := lFl
      N cQ q hK aHh m hm le_rfl
    let Z := {z : e8 //
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧ N.cO z ∈ K}
    let f := fun z : Z => aku N z.1.1 z.1.2
    have hf (z : Z) : ∃ U, IsOpen U ∧ (0 : E) ∈ U ∧
        Qg (𝓡 3) (𝓡 3) ∞ (f z) U := by
      refine ⟨aL0 N z.1.2, bjo N z.1.2,
        bmU N z.2.1, ?_⟩
      intro y hy
      exact (a9g N z.1.1 z.1.2 hy).contMDiffWithinAt
    have hmap (z : Z) : f z 0 ∈ K := by
      simpa only [f, cJg] using z.2.2
    have hj (z : Z) (j : ℕ) (_hj₀ : 1 ≤ j) (hj : j ≤ m + 1) :
        ‖iteratedFDeriv ℝ j ((extChartAt (𝓡 3) q) ∘ f z) 0‖ ≤ C :=
      hCj z z.2.1 z.2.2 j hj
    refine ⟨K, c79, ?_⟩
    filter_upwards [hconv.wfH
      nT q hK aHh f hf hmap m hC hj hs hη] with k hk z hz hKz j hj
    exact hk ⟨z, hz, hKz⟩ j hj
  choose U hU hbound using hlocal
  obtain ⟨t, _, ht⟩ := hcompact.elim_nhds_subcover U (fun q _ => hU q)
  filter_upwards [t.eventually_all.mpr (fun q _ => hbound q)] with k hk z hz j hj
  have ca6 : N.cO z ∈ closure N.carrier :=
    subset_closure (b6y N z ⟨mem_univ _, hz⟩)
  obtain ⟨q, hqt, hzq⟩ := mem_iUnion₂.mp (ht ca6)
  exact hk q hqt z hz hzq j hj
end aqw
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
def fSL : Prop :=
  ∀ (kappa : ℝ) (K : awl kappa),
    (∀ t, t ≤ 0 → (K.flow.flow.connection t).bR0) ∨
      Nonempty (bfV K.flow) ∨
      Nonempty (bvY K.flow) ∨
      Nonempty (ais K.flow)
theorem bdZ.v94
    (eaf : fSL)
    {kappa : ℝ} {S : ami kappa}
    {G : aFe S} (T : bdZ G)
    (amp : ∀ k, NoncompactSpace (S.term k).carrier.carrier)
    (dTh : ∀ k, ∃ aWA : RiemannianMetric.aHG
      ((S.term k).flow.flow.metric 0), aWA.center = (S.term k).base) :
    (G.limit.flow.flow.connection 0).bR0 := by
  have pb9 (k : ℕ) : Nonempty
      (RiemannianMetric.aHG ((S.term k).flow.flow.metric 0)) := by
    obtain ⟨aWA, _⟩ := dTh k
    exact ⟨aWA⟩
  rcases eaf kappa G.limit with mo | oq | bLX | d97
  · exact mo 0 le_rfl
  · obtain ⟨C⟩ := oq
    let delta := min buV (1 / 4) / 2
    have hmin : 0 < min buV (1 / 4) :=
      lt_min jJ8 (by norm_num)
    have hdelta : 0 < delta := by dsimp [delta]; positivity
    have cQ : delta < min buV (1 / 4) := by
      dsimp [delta]
      linarith
    have kF : delta < 1 / 2 := by
      have := min_le_right buV (1 / 4)
      linarith
    exact (T.v9e amp dTh cQ
      (C.gCD le_rfl hdelta kF G.limit.base)).elim
  · exact (T.v95 pb9 bLX).elim
  · exact (T.v96 pb9 d97).elim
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
theorem v9D
    (P : a6Q.{u})
    {kappa epsilon B eu8 : ℝ} (aaS : 0 < kappa) (hε : 0 < epsilon)
    (au7 : epsilon < 1 / 4) (hB : 0 ≤ B) (dbd : 0 ≤ eu8) :
    ∃ L : ℝ, 0 < L ∧ ∀ K : awl kappa,
      NoncompactSpace K.carrier.carrier →
      ∀ aWA : RiemannianMetric.aHG (K.flow.flow.metric 0),
      ∀ b9 : d9 (K.flow.flow.metric 0),
        b9.epsilon ≤ buV →
        ((K.flow.flow.metric 0).edist b9.center K.base).toReal ≤ eu8 →
        b9.scale ≤ B →
        L < ((K.flow.flow.metric 0).edist aWA.center K.base).toReal →
        ∃ N : amh K.flow 0 epsilon, N.center = K.base := by
  classical
  by_contra h
  push_neg at h
  have hbad (k : ℕ) := h ((k : ℝ) + 1) (by positivity)
  choose K amp aWA b9 cQ iJ jg hd aKA using hbad
  let S : ami kappa := ⟨aaS, K⟩
  obtain ⟨L⟩ := P.cSn ⟨kappa, aaS, S⟩
  have alQ : Tendsto (fun k =>
      (((S.term k).flow.flow.metric 0).edist (aWA k).center (S.term k).base).toReal)
      atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    obtain ⟨n, hn⟩ := exists_nat_gt a
    filter_upwards [eventually_ge_atTop n] with k hk
    have hnk : (n : ℝ) ≤ k := by exact_mod_cast hk
    exact le_of_lt (lt_trans hn (lt_trans (by linarith) (hd k)))
  have ach := L.cmU.v9E P
    amp aWA (fun k => b9 (L.convergence.subsequence k))
    (fun k => cQ (L.convergence.subsequence k)) dbd
    (fun k => iJ (L.convergence.subsequence k)) hB
    (fun k => jg (L.convergence.subsequence k))
    (alQ.comp L.convergence.ahP.tendsto_atTop) hε au7
  obtain ⟨k, N, hN⟩ := ach.exists
  exact aKA (L.convergence.subsequence k) N hN
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl
theorem oz.wah
    (P : a6Q.{u})
    {M : Type u} [MetricSpace M]
    [Qd (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
    [Qr M] [Qw M] [T3Space M]
    [SecondCountableTopology M] [Qq M] [NoncompactSpace M]
    (K : oz 3 M) (p : M)
    (hno : aRm K)
    (hdist : ∀ x y : M, dist x y = ((K.flow.metric 0).edist x y).toReal)
    (ray : ℝ → M) (acX : Poincare.Riemannian.ayY.a3Q ray) (hzero : ray 0 = p)
    {epsilon : ℝ} (hε : 0 < epsilon) (au7 : epsilon < 1 / 4) (L : ℝ) :
    ∃ q : M, L < ((K.flow.metric 0).edist p q).toReal ∧
      ∃ N : amh K 0 epsilon, N.center = q := by
  let A (k : ℕ) := Classical.choice (P.normalization M K (ray k) 0 le_rfl)
  let scale (k : ℕ) := Real.sqrt ((K.flow.connection 0).aF (ray k))
  have jg (k : ℕ) : 0 < scale k := by
    have h := (A k).iO
    rw [(A k).baS] at h
    exact Real.sqrt_pos.mpr h
  have azo (k : ℕ) : ((K.flow.metric 0).edist (ray k) p).toReal = k := by
    rw [← hdist, ← hzero, acX (Nat.cast_nonneg k) le_rfl]
    simp only [sub_zero, abs_of_nonneg (show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
  have alQ := K.wai P p ray azo
  have htarget (k : ℕ) : aBl (A k).target.flow K.kappa := by
    rw [← (A k).dTi]
    exact (A k).target.asd
  let B (k : ℕ) := (A k).target.toSmallBased (ray k) K.aqS
    (htarget k) (A k).bk0
  let S : ami K.kappa := ⟨K.aqS, B⟩
  have waj (k : ℕ) (x y : M) :
      (((B k).flow.flow.metric 0).edist (equivShrink M x) (equivShrink M y)).toReal =
        scale k * dist x y := by
    change (((A k).target.flow.shrink.metric 0).edist
      (equivShrink M x) (equivShrink M y)).toReal = _
    rw [bY.cj6, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      (A k).toReal_edist_zero, (A k).baS, hdist]
  let arc (k : ℕ) (t : ℝ) : (B k).carrier.carrier :=
    equivShrink M (ray ((k : ℝ) + t / scale k))
  have ko (s t : ℝ) : ∀ᶠ k in atTop,
      (((B k).flow.flow.metric 0).edist (arc k s) (arc k t)).toReal = |s - t| := by
    simpa only [arc, waj] using acX.wag jg alQ s t
  have hbase (k : ℕ) : arc k 0 = (B k).base := by
    change equivShrink M (ray ((k : ℝ) + 0 / scale k)) = equivShrink M (ray k)
    rw [zero_div, add_zero]
  have hbound (t : ℝ) : ∀ᶠ k in atTop,
      arc k t ∈ ((B k).flow.flow.metric 0).ball (B k).base (|t| + 1) := by
    filter_upwards [ko 0 t] with k hk
    rw [hbase] at hk
    apply (ENNReal.lt_ofReal_iff_toReal_lt
      (((B k).flow.flow.metric 0).edist_ne_top _ _)).mpr
    rw [hk, zero_sub, abs_neg]
    linarith
  obtain ⟨C⟩ := P.cSn ⟨K.kappa, K.aqS, S⟩
  let G := C.convergence
  obtain ⟨line, w8⟩ := C.cmU.pbY
    (fun k => arc (G.subsequence k))
    (fun t => ⟨|t| + 1, by positivity,
      G.ahP.tendsto_atTop.eventually (hbound t)⟩)
    (fun s t => tendsto_const_nhds.congr'
      ((G.ahP.tendsto_atTop.eventually (ko s t)).mono
        fun _ hk => hk.symm))
  have c15 (k : ℕ) : aRm (S.term k).flow :=
    (A k).target.toSmallBased_noEmbeddedTrivialNormalProjectivePlane
      (ray k) K.aqS (htarget k) (A k).bk0 hno
  have aHH := C.cmU.pbZ
    P c15 line w8 hε au7
  have acH : ∀ᶠ k in atTop, L < (G.subsequence k : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp G.ahP.tendsto_atTop).eventually
      (eventually_gt_atTop L)
  obtain ⟨k, acH, Nk, hNk⟩ := (acH.and aHH).exists
  refine ⟨ray (G.subsequence k), ?_, ?_⟩
  · rw [← hdist, dist_comm, hdist, azo]
    exact acH
  · obtain ⟨N, hN⟩ := (A (G.subsequence k)).target.inw
      (ray (G.subsequence k)) K.aqS (htarget (G.subsequence k))
      (A (G.subsequence k)).bk0 ⟨Nk, hNk⟩
    exact ⟨(A (G.subsequence k)).gCB le_rfl N hN, rfl⟩
theorem oz.wak
    (P : a6Q.{u})
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
    [Qr M] [Qw M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qq M] [NoncompactSpace M]
    (K : oz 3 M) (p : M)
    (hno : aRm K)
    {epsilon : ℝ} (hε : 0 < epsilon) (au7 : epsilon < 1 / 4) (L : ℝ) :
    ∃ q : M, L < ((K.flow.metric 0).edist p q).toReal ∧
      ∃ N : amh K 0 epsilon, N.center = q := by
  let g := K.flow.metric 0
  let : Bundle.RiemannianBundle (Qk (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qk (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let : MetricSpace M := EMetricSpace.toMetricSpace g.edist_ne_top
  let : ProperSpace M := g.e9s (K.complete 0 le_rfl) (fun _ _ => rfl)
  obtain ⟨ray, acX, hzero, _⟩ := Poincare.Riemannian.ayY.jf8
    (p := p) isClosed_univ (noncompact_univ M) (fun q _ => by
      obtain ⟨curve, h0, h1, hmin⟩ := g.g7V
        (K.complete 0 le_rfl) (fun _ _ => rfl) p q
      exact ⟨curve, h0, h1, hmin, fun _ _ => mem_univ _⟩)
  exact K.wah P p hno (fun _ _ => rfl) ray acX hzero hε au7 L
end PoincareMT
end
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
theorem wj0
    (hC : kD.{u}) {ε : ℝ} (hε : 0 < ε) (aHu : ε < 1 / 2)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {a b : ℝ} {S : auw 3 a b}
        (G : adL S) (hzero : a < 0 ∧ 0 < b),
        G.f9.aio (G.m4.w9 0) →
      ∀ (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
        (q : aZ) (_hq : Φ (q, 0) = G.m4.base)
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
        (∀ k, ((F k).connection 0).aF (Ψ k (S.flow k).base) = 1) →
      ∀ {δ s : ℝ}, 0 < δ → δ ≤ 1 → δ ≤ η →
        (1 / 2 : ℝ) ≤ s → s ≤ 1 → 1 - s ≤ D * δ →
        (∀ k, ∀ (x : (S.carrier k).carrier) (v w : TangentSpace (𝓡 3) x),
          ((S.flow k).w9 0).inner x v w =
            ((F k).metric (-δ)).inner (Ψ k x)
              (mfderiv (𝓡 3) (𝓡 3) (Ψ k) x v)
              (mfderiv (𝓡 3) (𝓡 3) (Ψ k) x w)) →
        (fun z v w => s * oP (G.m4.w9 0) Φ z v w) =
          ada 0 →
        ∀ᶠ i in atTop,
          let e := (G.evn hzero Φ ε i).trans
            (Ψ (G.subsequence i)).toHomeomorph.toOpenPartialHomeomorph
          ∃ N : d9 ((F (G.subsequence i)).metric 0),
            N.epsilon = ε ∧ N.scale = 1 ∧
            N.center = Ψ (G.subsequence i) (S.flow (G.subsequence i)).base ∧
            N.connection = (F (G.subsequence i)).connection 0 ∧
            N.cO =
              (fun z => Ψ (G.subsequence i) (((G.embedding i).toFun (0, Φ z)).2)) ∧
            N.carrier = e.target ∧ N.dD = e.symm := by
  obtain ⟨η, hη, lZ⟩ :=
    wjW hC hε hD
  refine ⟨η, hη, ?_⟩
  intro a b S G hzero hcomplete Φ q hq C I F Ψ A radius
    hA aao hopen hI fku yZ hscalar aC5
    δ s hδ aBe hδη hs hsone o8 d7 aeV
  have hc := lZ G hzero hcomplete Φ C I F Ψ A radius hA aao hopen hI
    fku yZ hscalar hδ aBe hδη hs hsone o8 d7 aeV
  filter_upwards [hc, G.jLz hzero Φ hε] with i hc he
  let e₀ := G.evn hzero Φ ε i
  let e := e₀.trans (Ψ (G.subsequence i)).toHomeomorph.toOpenPartialHomeomorph
  have b52 : (e : e8 → (C (G.subsequence i)).carrier) =
      (fun z => Ψ (G.subsequence i) (((G.embedding i).toFun (0, Φ z)).2)) := rfl
  obtain ⟨dpj, wj1, wj2, _⟩ := he
  have hsource : e.source = univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ := by
    change e₀.source ∩ e₀ ⁻¹' univ = _
    rw [preimage_univ, inter_univ]
    exact dpj
  have hsmooth : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) := by
    intro z hz
    exact ((Ψ (G.subsequence i)).contMDiff.contMDiffAt.comp_contMDiffWithinAt
      z (wj1 z hz))
  have yQ : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target := by
    intro x hx
    have hx₀ : (Ψ (G.subsequence i)).symm x ∈ e₀.target := by
      change x ∈ univ ∩ (Ψ (G.subsequence i)).symm ⁻¹' e₀.target at hx
      exact hx.2
    exact ((wj2.contMDiffAt (e₀.open_target.mem_nhds hx₀)).comp
      x ((Ψ (G.subsequence i)).symm.contMDiff x)).contMDiffWithinAt
  have agO : e '' (univ ×ˢ ({0} : Set ℝ)) ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    apply e.map_source
    rw [hsource]
    have hpos := inv_pos.mpr hε
    exact ⟨hz.1, by simpa only [mem_singleton_iff.mp hz.2] using
      (show          (0 : ℝ) ∈ Ioo (-ε⁻¹) ε⁻¹ from ⟨neg_neg_of_pos hpos, hpos⟩)⟩
  refine ⟨{
    epsilon := ε
    epsilon_pos := hε
    aiJ := aHu
    scale := 1
    iO := zero_lt_one
    center := Ψ (G.subsequence i) (S.flow (G.subsequence i)).base
    connection := (F (G.subsequence i)).connection 0
    aiy := by rw [aC5]; exact zero_lt_one
    aye := by rw [aC5, Real.one_rpow]
    carrier := e.target
    rO := e.open_target
    coordinate := dS6 e hsource
    cO := e
    cO_eq := fun z => rfl
    acz := hsmooth
    dD := e.symm
    aa3 := fun x hx => eu3 e hsource hx
    dD_left := eR6 e hsource
    dD_right := fjQ e hsource
    afX := yQ
    lK := e '' (univ ×ˢ ({0} : Set ℝ))
    amF := rfl
    aay := ?_
    abQ := agO
    aj0 := ⟨by
      simpa only [inv_one, one_pow, one_mul, b52] using hc⟩
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨(q, 0), ⟨mem_univ _, mem_singleton _⟩, ?_⟩
  change Ψ (G.subsequence i) (G.evn hzero Φ ε i (q, 0)) = _
  rw [G.wjG hzero Φ ε i q hq]
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.d9
theorem lnu
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qi (𝓡 3) ∞ M] [Qr M] [Qw M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (N : d9 g) {y : M}
    (hy : y ∈ closure (N.region 0 N.epsilon⁻¹))
    (aoF : y ∉ N.carrier) {a : ℝ} (ha : a < N.epsilon⁻¹) :
    y ∈ closure (N.region a N.epsilon⁻¹) := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  by_cases ha0 : a ≤ 0
  · have hsub : N.region 0 N.epsilon⁻¹ ⊆ N.region a N.epsilon⁻¹ := by
      intro x hx
      exact ⟨hx.1, ha0.trans_lt hx.2.1, hx.2.2⟩
    exact closure_mono hsub hy
  have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  let K := N.cO '' (univ ×ˢ Icc 0 a)
  have hK : Qe K := N.aOz (neg_lt_zero.mpr hL) ha
  have hKsub : K ⊆ N.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact N.acj ⟨mem_univ _, (neg_lt_zero.mpr hL).trans_le hz.2.1,
      hz.2.2.trans_lt ha⟩
  have hcover : N.region 0 N.epsilon⁻¹ ⊆ K ∪ N.region a N.epsilon⁻¹ := by
    intro x hx
    by_cases hxa : (N.dD x).2 ≤ a
    · exact Or.inl ⟨N.dD x, ⟨mem_univ _, hx.2.1.le, hxa⟩,
        N.aif hx.1⟩
    · exact Or.inr ⟨hx.1, lt_of_not_ge hxa, hx.2.2⟩
  have hmem := closure_mono hcover hy
  rw [closure_union, hK.isClosed.closure_eq] at hmem
  exact hmem.resolve_left (fun hx => aoF (hKsub hx))
theorem dRq
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qi (𝓡 3) ∞ M] [Qr M] [Qw M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (N : d9 g) {x y : M} (hx : x ∈ N.carrier)
    (hy : y ∈ closure (N.region 0 N.epsilon⁻¹))
    (aoF : y ∉ N.carrier) :
    g.edist x y ≤ ENNReal.ofReal
      (N.scale * Real.sqrt (1 + N.epsilon) *
        (N.epsilon⁻¹ - (N.dD x).2 +
          Real.sqrt 2 * (Real.pi + 1))) := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Bundle.RiemannianBundle (Qk (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qk (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let a := (max 0 (N.dD x).2 + N.epsilon⁻¹) / 2
  have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hm : max 0 (N.dD x).2 < N.epsilon⁻¹ :=
    max_lt hL (N.aa3 x hx).2.2
  have ha : a < N.epsilon⁻¹ := by dsimp only [a]; linarith
  have hxa : (N.dD x).2 < a := by
    dsimp only [a]
    linarith [le_max_right 0 (N.dD x).2]
  have htail := N.lnu hy aoF ha
  let R := ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) *
    (N.epsilon⁻¹ - (N.dD x).2 + Real.sqrt 2 * (Real.pi + 1)))
  have hbound : N.region a N.epsilon⁻¹ ⊆ {z | g.edist x z ≤ R} := by
    intro z hz
    have h := N.dnD hx hz.1
    have hdiff : 0 ≤ (N.dD z).2 - (N.dD x).2 :=
      sub_nonneg.mpr (hxa.trans hz.2.1).le
    rw [abs_of_nonneg hdiff] at h
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (add_le_add (sub_le_sub_right hz.2.2.le _) le_rfl)
      (mul_nonneg N.iO.le (Real.sqrt_nonneg _))
  have hclosed : IsClosed {z | g.edist x z ≤ R} :=
    isClosed_le (continuous_const.edist continuous_id) continuous_const
  exact closure_minimal hbound hclosed htail
theorem lmX :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qi (𝓡 3) ∞ M] [Qr M] [Qw M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon = N.epsilon →
      N'.center ∈ closure (N.region 0 N.epsilon⁻¹) →
      N'.center ∉ N.carrier →
      N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ N'.carrier ∧
      ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤
        g.edist N.center N'.center ∧
      g.edist N.center N'.center ≤
        ENNReal.ofReal ((1.01 : ℝ) * N.scale * N.epsilon⁻¹) := by
  obtain ⟨avU, hS, cIk, jg⟩ :=
    b1i.{u} (α := 1 / 100) (by norm_num)
  let C := Real.sqrt 2 * (Real.pi + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hden : 0 < 1000 * (C + 1) := by positivity
  refine ⟨min avU (1 / (1000 * (C + 1))),
    lt_min hS (div_pos zero_lt_one hden), (min_le_left _ _).trans cIk, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hepsilon hy aoF
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := N.epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr N.epsilon_pos
  have aqp : 0 < N.epsilon := N.epsilon_pos
  have hr : 0 < N.scale := N.iO
  have hr' : 0 < N'.scale := N'.iO
  have hNs : N.epsilon ≤ avU := hN.trans (min_le_left _ _)
  have lnv : N'.epsilon ≤ avU := by rw [hepsilon]; exact hNs
  have hcap : N.epsilon ≤ 1 / 200 := hNs.trans cIk
  have cQ : N.epsilon ≤ 1 / (1000 * (C + 1)) := hN.trans (min_le_right _ _)
  have hCe : (C + 1) * N.epsilon ≤ 1 / 1000 := by
    have h := (le_div_iff₀ hden).mp cQ
    nlinarith
  have lnw : C * N.epsilon ≤ 1 / 1000 := by nlinarith [N.epsilon_pos]
  have hCL : C ≤ L / 1000 := by
    calc
      C ≤ (1 / 1000) / N.epsilon := (le_div_iff₀ N.epsilon_pos).mpr lnw
      _ = L / 1000 := by dsimp only [L]; ring
  have hb : (99 : ℝ) / 100 ≤ Real.sqrt (1 - N.epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hp : Real.sqrt (1 + N.epsilon) ≤ (101 : ℝ) / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hc' := (N'.aDr N'.center).mp N'.aay
  have hinter : (N.carrier ∩ N'.carrier).Nonempty := by
    obtain ⟨z, hz', hz⟩ := mem_closure_iff.mp hy N'.carrier N'.rO hc'.1
    exact ⟨z, hz.1, hz'⟩
  have hratio := (jg N N' hNs lnv hinter).2
  have lnx : (99 : ℝ) / 100 < N'.scale / N.scale := by
    linarith [(abs_lt.mp hratio).1]
  have b5Z : (99 : ℝ) / 100 * N.scale ≤ N'.scale :=
    ((lt_div_iff₀ N.iO).mp lnx).le
  have gx9 : N'.center ∈ closure N.carrier :=
    closure_mono (fun _ hx => hx.1) hy
  have akf := N.jBW gx9 aoF
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_contra atQ
    have j4 := N.dRq hx.1 hy aoF
    have lny : N.scale * Real.sqrt (1 + N.epsilon) *
        (L - (N.dD x).2 + C) ≤
        (50601 : ℝ) / 100000 * N.scale * L := by
      calc
        _ ≤ N.scale * Real.sqrt (1 + N.epsilon) * (L / 2 + C) :=
          mul_le_mul_of_nonneg_left (by linarith [hx.2.1])
            (mul_nonneg N.iO.le (Real.sqrt_nonneg _))
        _ ≤ N.scale * (101 / 100) * (L / 2 + C) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp N.iO.le) (by positivity)
        _ ≤ N.scale * (101 / 100) * (L / 2 + L / 1000) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hCL)
            (by positivity)
        _ = _ := by ring
    have hu : g.edist x N'.center ≤
        ENNReal.ofReal ((50601 : ℝ) / 100000 * N.scale * L) :=
      j4.trans (ENNReal.ofReal_le_ofReal lny)
    have hd : ENNReal.ofReal (N'.scale * Real.sqrt (1 - N.epsilon) * L) ≤
        g.edist x N'.center := by
      simpa only [aDE, if_neg atQ, if_pos hc'.1, hc'.2, abs_zero,
        sub_zero, zero_sub, abs_neg, hepsilon,
        abs_of_pos (inv_pos.mpr N.epsilon_pos)] using
        N'.ctK x N'.center
    have lnz : (9801 : ℝ) / 10000 * N.scale * L ≤
        N'.scale * Real.sqrt (1 - N.epsilon) * L := by
      calc
        _ = ((99 / 100) * N.scale) * (99 / 100) * L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul b5Z hb (by norm_num) N'.iO.le) hL.le
    have hbad := ((ENNReal.ofReal_le_ofReal lnz).trans hd).trans hu
    have hstrict : ENNReal.ofReal ((50601 : ℝ) / 100000 * N.scale * L) <
        ENNReal.ofReal ((9801 : ℝ) / 10000 * N.scale * L) := by
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      nlinarith [mul_pos N.iO hL]
    exact (not_le_of_gt hstrict) hbad
  · apply (ENNReal.ofReal_le_ofReal ?_).trans akf.1
    calc
      (0.99 : ℝ) * N.scale * N.epsilon⁻¹ = N.scale * (99 / 100) * L := by
        dsimp only [L]
        ring
      _ ≤ N.scale * Real.sqrt (1 - N.epsilon) * L :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb N.iO.le) hL.le
  · apply akf.2.trans
    apply ENNReal.ofReal_le_ofReal
    have fg3 : N.epsilon ≤ 1 := hcap.trans (by norm_num)
    have hp' : Real.sqrt (1 + N.epsilon) ≤ 1 + N.epsilon :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [N.epsilon_pos]⟩
    have lnA : N.epsilon ^ 2 ≤ N.epsilon := by nlinarith [N.epsilon_pos]
    have xg : Real.sqrt (1 + N.epsilon) * (1 + C * N.epsilon) ≤
        (1.01 : ℝ) := by
      calc
        _ ≤ (1 + N.epsilon) * (1 + C * N.epsilon) :=
          mul_le_mul_of_nonneg_right hp' (by positivity)
        _ ≤ 1 + 2 * (C + 1) * N.epsilon := by
          nlinarith [mul_le_mul_of_nonneg_left lnA hC.le, N.epsilon_pos]
        _ ≤ _ := by nlinarith
    have hLe : L * N.epsilon = 1 := inv_mul_cancel₀ N.epsilon_pos.ne'
    have hsum : L + C = L * (1 + C * N.epsilon) := by
      calc
        L + C = L + C * (L * N.epsilon) := by rw [hLe]; ring
        _ = _ := by ring
    change N.scale * Real.sqrt (1 + N.epsilon) * (L + C) ≤
      (1.01 : ℝ) * N.scale * L
    calc
      _ = N.scale * L * (Real.sqrt (1 + N.epsilon) * (1 + C * N.epsilon)) := by
        rw [hsum]
        ring
      _ ≤ N.scale * L * (1.01 : ℝ) :=
        mul_le_mul_of_nonneg_left xg (mul_nonneg N.iO.le hL.le)
      _ = _ := by ring
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option linter.style.haveILetI false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
noncomputable section
abbrev dnN
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) :
    TopologicalSpace.Opens (F.slice t).carrier :=
  ak9 S
def baF
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) :
    (dnN S).carrier :=
  ⟨S.center, S.abQ S.aay⟩
def lox
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) :
    (dnN S).carrier ≃ₜ
      (Set.univ : Set (dnN S).carrier) where
  toFun x := ⟨x, mem_univ x⟩
  invFun x := x.1
  left_inv x := rfl
  right_inv x := Subtype.ext (by rfl)
  continuous_toFun := continuous_id.subtype_mk (fun _ => mem_univ _)
  continuous_invFun := continuous_subtype_val
def ifw
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) :
    axX epsilon ≃ₜ
      (Set.univ : Set (dnN S).carrier) :=
  S.coordinate.trans (lox S)
def aPR
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) :
    e8 → (dnN S).carrier := by
  classical
  let c := baF S
  exact fun z ↦ if hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ then
    ⟨S.cO z, by
      have hz' := S.cO_eq (z.1, ⟨z.2, hz⟩)
      rw [← hz']
      exact (S.coordinate (z.1, ⟨z.2, hz⟩)).property⟩
    else c
theorem ePG
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) (z : e8)
    (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    (aPR S z).val = S.cO z := by
  unfold aPR
  dsimp
  rw [dif_pos hz]
theorem vgm
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) (z : axX epsilon) :
    (aPR S (z.1, (z.2 : ℝ))).val =
      S.coordinate z := by
  rw [ePG S (z.1, (z.2 : ℝ)) z.2.property]
  simpa using (S.cO_eq z).symm
def gyp
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) :
    (dnN S).carrier → e8 :=
  fun x ↦ S.dD x.val
theorem oSQ
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon)
    (x : (dnN S).carrier) :
    gyp S x ∈
      Set.univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
  exact ⟨mem_univ _, S.aa3 x.val x.property⟩
theorem lon
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (dnN S).carrier :=
      TopologicalSpace.Opens.instChartedSpace (dnN S)
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (aPR S)
      (Set.univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) := by
  intro z hz
  apply (ContMDiffWithinAt.subtypeVal_comp_iff
    (dnN S) (aPR S)
    (Set.univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) z).mp
  have h := S.acz z hz
  apply h.congr
  · intro y hy
    change (aPR S y).val = S.cO y
    exact ePG S y hy.2
  · change (aPR S z).val = S.cO z
    exact ePG S z hz.2
theorem vgn
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) (z : axX epsilon) :
    gyp S
        ((ifw S z).val) =
      (z.1, (z.2 : ℝ)) := by
  dsimp [gyp, ifw,
    lox]
  exact S.dD_left z
theorem oSH
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon)
    (x : (dnN S).carrier) :
    (aPR S (gyp S x)).val = x.val := by
  have hxmem : x.val ∈ S.carrier := x.property
  have hi := S.aa3 x.val hxmem
  change (aPR S (S.dD x.val)).val = x.val
  rw [ePG S _ hi]
  exact S.dD_right x.val hxmem
theorem vgo
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (dnN S).carrier :=
      TopologicalSpace.Opens.instChartedSpace (dnN S)
    ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (gyp S) (Set.univ : Set (dnN S).carrier) := by
  intro x hx
  exact S.afX.comp contMDiff_subtype_val.contMDiffOn
    (fun y hy ↦ y.property) x hx
theorem vgp
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) :
    baF S ∈
    aPR S '' (Set.univ ×ˢ ({0} : Set ℝ)) := by
  have hcenter : S.center ∈ S.lK := S.aay
  rw [S.amF] at hcenter
  rcases hcenter with ⟨z, hz, hzc⟩
  have hz0 : z.2 = 0 := by simpa using hz.2
  have hz' : (z.1, (0 : ℝ)) ∈ Set.univ ×ˢ ({0} : Set ℝ) :=
    ⟨mem_univ _, by simp⟩
  refine ⟨(z.1, (0 : ℝ)), hz', ?_⟩
  apply Subtype.ext
  rw [ePG S _]
  · rw [← hz0, hzc]
    rfl
  · exact ⟨by
      have he : 0 < epsilon⁻¹ := inv_pos.mpr S.epsilon_pos
      linarith, by
      have he : 0 < epsilon⁻¹ := inv_pos.mpr S.epsilon_pos
      linarith⟩
theorem vgq
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon)
    (H : btv (C := F.slice t)
      (U := ak9 S) (J := bfO)
      (a7Y S) (zS.bqX S))
    (z : e8)
    (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (v w : aiK z) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (ak9 S).carrier :=
      TopologicalSpace.Opens.instChartedSpace (ak9 S)
    oP (H.rescaling.flow.metric 0)
        (aPR S) z v w =
      S.scale⁻¹ ^ 2 * oP (F.metric t)
        S.cO z v w := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (ak9 S).carrier :=
    TopologicalSpace.Opens.instChartedSpace (ak9 S)
  have hz' : z ∈ Set.univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    ⟨mem_univ _, hz⟩
  have aa9 : Set.univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ ∈ 𝓝 z :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds hz'
  have heq : (Subtype.val ∘ aPR S) =ᶠ[𝓝 z]
      S.cO := by
    filter_upwards [aa9] with y hy
    exact ePG S y hy.2
  have fOz :
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          (Subtype.val ∘ aPR S) z v =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          S.cO z v := by
    exact congrArg
      (fun L : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z →L[ℝ]
        TangentSpace (𝓡 3) ((Subtype.val ∘ aPR S) z) => L v)
      (heq.mfderiv_eq (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (I' := 𝓡 3))
  have ifn :
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          (Subtype.val ∘ aPR S) z w =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          S.cO z w := by
    exact congrArg
      (fun L : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z →L[ℝ]
        TangentSpace (𝓡 3) ((Subtype.val ∘ aPR S) z) => L w)
      (heq.mfderiv_eq (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (I' := 𝓡 3))
  have hf : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (aPR S) z := by
    exact (lon S z hz').contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz')
  have ifo := mfderiv_comp_apply z
    ((contMDiff_subtype_val (U := ak9 S)
      (aPR S z)).mdifferentiableAt (n := ∞) (by simp))
    (hf.mdifferentiableAt (n := ∞) (by simp)) v
  have ifq := mfderiv_comp_apply z
    ((contMDiff_subtype_val (U := ak9 S)
      (aPR S z)).mdifferentiableAt (n := ∞) (by simp))
    (hf.mdifferentiableAt (n := ∞) (by simp)) w
  have hm := zS.fOD S H
    (aPR S z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (aPR S) z v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (aPR S) z w)
  change (H.rescaling.flow.metric 0).inner (aPR S z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        (aPR S) z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        (aPR S) z w) = _
  calc
    _ = S.scale⁻¹ ^ 2 * (F.metric t).inner (aPR S z).val
        (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : ak9 S → (F.slice t).carrier)
          (aPR S z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
            (aPR S) z v))
        (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : ak9 S → (F.slice t).carrier)
          (aPR S z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
            (aPR S) z w)) := hm
    _ = S.scale⁻¹ ^ 2 * (F.metric t).inner (aPR S z).val
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          (Subtype.val ∘ aPR S) z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          (Subtype.val ∘ aPR S) z w) := by
      rw [← ifo, ← ifq]
      rfl
    _ = S.scale⁻¹ ^ 2 * (F.metric t).inner (S.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          S.cO z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          S.cO z w) := by
      rw [fOz, ifn,
        ePG S z hz]
    _ = S.scale⁻¹ ^ 2 * oP (F.metric t)
        S.cO z v w := by rfl
noncomputable def zS.gyo
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2)
    (H : btv (C := F.slice t)
      (U := ak9 S) (J := bfO)
      (a7Y S) (zS.bqX S)) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (ak9 S).carrier :=
      TopologicalSpace.Opens.instChartedSpace (ak9 S)
    d9 (H.rescaling.flow.metric 0) := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (ak9 S).carrier :=
    TopologicalSpace.Opens.instChartedSpace (ak9 S)
  have hscalar :
      (H.rescaling.flow.connection 0).aF
          (baF S) = 1 := by
    simpa [baF] using
      (zS.oSR S H)
  have oSS : ∀ z : axX epsilon,
      ifw S z =
        aPR S (z.1, (z.2 : ℝ)) := by
    intro z
    apply Subtype.ext
    simpa [ifw, lox] using
      (vgm S z).symm
  have lZ : acF epsilon 0
      (fun z v w ↦ (1 : ℝ)⁻¹ ^ 2 *
        oP (H.rescaling.flow.metric 0)
          (aPR S) z v w) := by
    have htop := (oST S).close
    have hEq : ∀ z : e8,
        z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ → ∀ v w,
        (S.scale⁻¹ ^ 2 * oP (F.metric t)
          S.cO z v w) =
          (1 : ℝ)⁻¹ ^ 2 * oP
            (H.rescaling.flow.metric 0) (aPR S) z v w := by
      intro z hz v w
      rw [vgq S H z hz v w]
      norm_num
    simpa using (jCL htop hEq)
  refine {
    epsilon := epsilon
    epsilon_pos := S.epsilon_pos
    aiJ := hepsilon
    scale := 1
    iO := by norm_num
    center := baF S
    connection := H.rescaling.flow.connection 0
    aiy := by rw [hscalar]; norm_num
    aye := by rw [hscalar]; norm_num
    carrier := Set.univ
    rO := isOpen_univ
    coordinate := ifw S
    cO := aPR S
    cO_eq := oSS
    acz := lon S
    dD := gyp S
    aa3 := by
      intro x hx
      exact oSQ S x
    dD_left := vgn S
    dD_right := by
      intro x hx
      have hi := oSQ S x
      apply Subtype.ext
      rw [oSS]
      exact Subtype.ext (oSH S x)
    afX := vgo S
    lK := aPR S ''
      (Set.univ ×ˢ ({0} : Set ℝ))
    amF := rfl
    aay := vgp S
    abQ := by
      intro x hx
      exact mem_univ x
    aj0 := ⟨by
      simpa using lZ⟩ }
end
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
private theorem vG7 {q r : G.Point} (h : q = r)
    (A Y : G.Horizontal q) (W : G.Horizontal r) (hY : HEq Y W) :
    G.e9.q8.inner q A Y =
      G.e9.q8.inner r (h ▸ A) W := by
  cases h
  cases hY
  rfl
theorem jGb (E : acB G T x)
    (Z W : G.Horizontal x) {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s)
    (V : aoo G (E.path Z s hs hpos) (E.adZ Z s hs hpos))
    (hmem : ∀ u ∈ V.afZ, (Z + u • W, s) ∈ E.domain)
    (hV : ∀ r ∈ nU 0 (s ^ 2), ∀ u,
      V.wJ r u = E.gamma (Z + u • W) r)
    {u : ℝ} (hu : u ∈ V.afZ) :
    a5G V u = E.action (Z + u • W) s := by
  rw [E.bPp _ _ (hmem u hu) hpos]
  apply oZL V (E.adZ _ _ (hmem u hu) hpos) hu
  intro r hr
  exact (hV r hr u).trans (cmx E _ (hmem u hu) hpos hr).symm
theorem oYb
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (Z : G.Horizontal x) (s : ℝ)
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) :
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨G.e9.q8.toRiemannianMetric⟩
    MDifferentiableAt (𝓘(ℝ, G.Horizontal x)) (𝓘(ℝ, ℝ)) (fun A => E.action A s) Z ∧
      ∀ W : G.Horizontal x,
        ∃ h : (E.adZ Z s hs hpos).curve s = E.gamma Z s,
          mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓘(ℝ, ℝ)) (fun A => E.action A s) Z W =
            G.e9.q8.inner (E.gamma Z s)
              (h ▸ (E.adZ Z s hs hpos).zP s)
              (E.differential Z s hs W) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  have hdiff := (vG8 jo j5 E hs hpos).mdifferentiableAt
    (by simp)
  refine ⟨hdiff, ?_⟩
  intro W
  let dA : G.Horizontal x →L[ℝ] ℝ :=
    mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓘(ℝ, ℝ)) (fun A => E.action A s) Z
  change ∃ h : (E.adZ Z s hs hpos).curve s = E.gamma Z s,
    dA W = G.e9.q8.inner (E.gamma Z s)
      (h ▸ (E.adZ Z s hs hpos).zP s) (E.differential Z s hs W)
  obtain ⟨V, hmem, hV⟩ := lwq jo j5 E Z W hs hpos
  set_option backward.isDefEq.respectTransparency false in
    have vG9 : axO V (Real.sqrt (0 : ℝ)) = 0 :=
      Eq.mpr (congrArg (fun r : ℝ => axO V r = 0) Real.sqrt_zero)
        (jF6 E Z W hs hpos V hV)
    have cIQ := fP1 v8 j5
      (E.c0O Z s hs hpos) (E.da5 Z s hs hpos) V vG9
    have fO : HasDerivAt (a5G V)
        (G.e9.q8.inner ((E.adZ Z s hs hpos).curve s)
          ((E.adZ Z s hs hpos).zP s) (axO V s)) 0 :=
      Eq.mp (congrArg (fun r : ℝ => HasDerivAt (a5G V)
        (G.e9.q8.inner ((E.adZ Z s hs hpos).curve r)
          ((E.adZ Z s hs hpos).zP r) (axO V r)) 0)
            (Real.sqrt_sq hpos.le)) cIQ
    have hsC : s ∈ nU 0 (s ^ 2) := by
      simp only [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le, mem_Icc]
      exact ⟨hpos.le, le_rfl⟩
    let h := cmx E Z hs hpos hsC
    have aaL := vGl E Z W hs hpos V hV
    rw [vG7 h _ _ _ aaL] at fO
    have hzero : (0 : ℝ) ∈ V.afZ := by
      rw [V.afZ_eq]
      exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
    have apA : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
    have a1l : HasDerivAt (fun u : ℝ => E.action (Z + u • W) s)
        (G.e9.q8.inner (E.gamma Z s)
          (h ▸ (E.adZ Z s hs hpos).zP s) (E.differential Z s hs W)) 0 := by
      apply fO.congr_of_eventuallyEq
      filter_upwards [apA.mem_nhds hzero] with u hu
      exact (jGb E Z W hs hpos V hmem hV hu).symm
    have w8 : HasDerivAt (fun u : ℝ => Z + u • W) W 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add Z
    have adD := hdiff.hasMFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 w8
      (by simp only [zero_smul, add_zero])
    exact ⟨h, adD.unique a1l⟩
theorem vHa
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n) :
    oXE G := by
  intro T x E
  exact ⟨ih8 jo j5 E,
    oYb v8 jo j5 E⟩
end PoincareMT.k6
end
