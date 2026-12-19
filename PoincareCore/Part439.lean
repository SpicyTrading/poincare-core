/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.List.Chain
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Order.WellFounded
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import PoincareCore.Part437
import PoincareCore.Part438
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => MeasurableSpace
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => OpenPartialHomeomorph
local notation:max "Qh" => BorelSpace
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => IsCompact
local notation:max "Qk" => Diffeomorph
local notation:max "Ql" => TangentSpace
local notation:max "Qm" => Continuous
local notation:max "Qn" => ContDiff
local notation:max "Qo" => PartialDiffeomorph
local notation:max "Qp" => ContMDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped ContDiff SchwartzMap
namespace PoincareMT
theorem ueR {N : ℕ} {U : Set aW}
    (hU : IsOpen U)
    (X : atO (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) U)
    (hX : ContDiffOn ℝ 2 X.value U)
    (hD : ∀ i, MemLp (X.derivative i) 2 (volume.restrict U)) {C : ℝ}
    (hgrowth : ∀ z ∈ U,
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤
        C * ∑ i : Fin 2, ‖fderiv ℝ X.value z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ 2) :
    let f := fun k z => (∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) k
    (∀ k, IntegrableOn (f k) U) ∧
      (∀ k, ∀ᵐ z ∂volume.restrict U,
        |f k z| ≤ C * ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) ∧
      ∀ k (test : 𝓢(aW, ℝ)), HasCompactSupport test → tsupport test ⊆ U →
        (∫ z in U, ∑ i : Fin 2, X.derivative i z k *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
            -(∫ z in U, f k z * test z) := by
  classical
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let f := fun k z => (∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z (b i) (b i)) k
  have hX1 : ContDiffOn ℝ 1 (id ∘ X.value) U := hX.of_le (by norm_num)
  have hcol (i : Fin 2) : (fun z => fderiv ℝ X.value z (b i))
      =ᵐ[volume.restrict U] X.derivative i :=
    aLT.jsE hU X X.value hX1 (ae_of_all _ fun _ => rfl) i
  have dmg : IntegrableOn (fun z => ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) U :=
    integrable_finsetSum _ (fun i _ => (hD i).norm.integrable_sq)
  have hDX : ContDiffOn ℝ 1 (fderiv ℝ X.value) U :=
    hX.fderiv_of_isOpen hU (by norm_num)
  have hfc (k : Fin N) : ContinuousOn (f k) U := by
    have h2 := hDX.fderiv_of_isOpen (m := 0) hU (by norm_num)
    change ContinuousOn ((EuclideanSpace.proj (𝕜 := ℝ) k) ∘
      fun z => ∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z (b i) (b i)) U
    apply (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn
    apply continuousOn_finsetSum
    intro i _
    exact (h2.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hfg (k : Fin N) : ∀ᵐ z ∂volume.restrict U,
      |f k z| ≤ C * ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2 := by
    filter_upwards [ae_all_iff.mpr hcol, ae_restrict_mem hU.measurableSet] with z hd hz
    have hp := PiLp.norm_apply_le
      (∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z (b i) (b i)) k
    rw [Real.norm_eq_abs] at hp
    exact hp.trans (by simpa only [b, hd] using hgrowth z hz)
  refine ⟨(fun k => (dmg.const_mul C).mono'
    ((hfc k).aestronglyMeasurable hU.measurableSet)
      (by simpa only [Real.norm_eq_abs] using hfg k)), hfg, ?_⟩
  intro k test hc hs
  let row := fun i z => (fderiv ℝ X.value z (b i)) k
  have hrow (i : Fin 2) : ContDiffOn ℝ 1 (row i) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn
      (hDX.clm_apply contDiffOn_const)
  have fJI (i : Fin 2) (z : aW) (hz : z ∈ U) :
      fderiv ℝ (row i) z (b i) = (fderiv ℝ (fderiv ℝ X.value) z (b i) (b i)) k := by
    have hDf : DifferentiableAt ℝ (fderiv ℝ X.value) z :=
      (hDX.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z
      (hDf.clm_apply (differentiableAt_const (b i))).hasFDerivAt
    have hh := congrArg (fun L : aW →L[ℝ] ℝ => L (b i)) hd.fderiv
    change fderiv ℝ (row i) z (b i) =
      (fderiv ℝ (fun z => fderiv ℝ X.value z (b i)) z (b i)) k at hh
    rw [fderiv_clm_apply hDf (differentiableAt_const (b i))] at hh
    simpa only [ContinuousLinearMap.comp_apply, fderiv_fun_const, Pi.zero_apply, zero_apply,
      map_zero, add_apply, zero_add, ContinuousLinearMap.flip_apply] using hh
  have hi (i : Fin 2) := aLT.jsD hU (hrow i) test hc hs (b i)
  have aaj : (∫ z in U, ∑ i : Fin 2, row i z * fderiv ℝ test z (b i)) =
      -(∫ z in U, f k z * test z) := by
    rw [integral_finsetSum _ (fun i _ => (hi i).2.1)]
    have k4Y : (fun z => f k z * test z) =ᵐ[volume.restrict U]
        fun z => ∑ i : Fin 2, fderiv ℝ (row i) z (b i) * test z := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      simp only [fJI _ z hz, f, Fin.sum_univ_two, PiLp.add_apply, add_mul]
    rw [integral_congr_ae k4Y, integral_finsetSum _ (fun i _ => (hi i).1)]
    simp_rw [(hi _).2.2]
    rw [Finset.sum_neg_distrib, neg_neg]
  calc
    _ = ∫ z in U, ∑ i : Fin 2, row i z * fderiv ℝ test z (b i) := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hcol] with z hz
      simp only [row, hz, b]
    _ = _ := aaj
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped Topology ContDiff ENNReal Manifold
namespace PoincareMT.ah9
variable {n m : ℕ} {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin n)) M]
  {e : M → Qb ℝ (Fin m)}
  {R : Qb ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem upG
    (A : ah9 (n := n) (m := m) e R c0 c1 H0 H1 k D)
    (hc0 : Qm (e ∘ c0)) (hc1 : Qm (e ∘ c1))
    (hH0 : ∀ x, H0 (x + c9) = H0 x + D)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + D)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Qm Q)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖Q q‖ ≤ K) (r : ℝ)
    (hmin : ∀ B : ah9 (n := n) (m := m) e R c0 c1 H0 H1 k D,
      A.annulus.anI Q r ≤ B.annulus.anI Q r)
    {eta rho : ℝ → ℝ} (jh : Qn ℝ ∞ eta)
    (p8 : Function.Periodic eta c9) (hzero : eta 0 = 0)
    (jD : Qn ℝ ∞ rho) (hcompact : HasCompactSupport rho) :
    (∫ p in S, deriv eta (p 0) * rho (p 1) *
      (r * Q (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) -
        r⁻¹ * Q (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)) +
      r⁻¹ * eta (p 0) * deriv rho (p 1) *
        (Q (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 1 p) +
          Q (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 0 p))) = 0 := by
  classical
  obtain ⟨delta, hd, aRK⟩ := uqJ
    jh p8 hzero jD hcompact
  let T : ℝ → aW ≃ₜ aW := fun t =>
    if ht : |t| < delta then (aRK t ht).choose else Homeomorph.refl aW
  have aDX (t : ℝ) (ht : |t| < delta) :
      (∀ x s, T t (g8 x s) = g8 (x + t * eta x * rho s) s) ∧
      Qn ℝ ∞ (T t) ∧ Qn ℝ ∞ (T t).symm ∧
      (∀ p, ‖fderiv ℝ (T t) p - ContinuousLinearMap.id ℝ aW‖ ≤ 1 / 2) ∧
      T t ⁻¹' S = S ∧
      (∀ s, StrictMono (fun x => T t (g8 x s) 0)) ∧
      (∀ s, T t (g8 0 s) = g8 0 s) ∧
      (∀ s, T t (g8 c9 s) = g8 c9 s) ∧
      ∀ x s, T t (g8 (x + c9) s) =
        T t (g8 x s) + g8 c9 0 := by
    simpa only [T, dif_pos ht] using (aRK t ht).choose_spec
  have kJ (t : ℝ) (p : aW) : T t p 1 = p 1 := by
    by_cases ht : |t| < delta
    · have hpoint : g8 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
      have hp := congrArg (fun q : aW => q 1) ((aDX t ht).1 (p 0) (p 1))
      rw [hpoint] at hp
      exact hp
    · simp only [T, dif_neg ht, Homeomorph.refl_apply, id_eq]
  have iJ : ∀ᶠ t : ℝ in 𝓝 0, |t| < delta := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hd] with t ht
    simpa only [mem_ball, Real.dist_eq, sub_zero] using ht
  have adD : ∀ᶠ t : ℝ in 𝓝 0, ∀ x s,
      T t (g8 x s) = g8 (x + t * eta x * rho s) s :=
    iJ.mono fun t ht => (aDX t ht).1
  let f := fun p : aW =>
    Q (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p)
  let g := fun p : aW =>
    Q (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 1 p) +
      Q (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 0 p)
  let h := fun p : aW =>
    Q (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)
  have ig : Integrable g mu := by
    have h01 : Integrable (fun p =>
        Q (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 1 p)) mu :=
      A.annulus.fKq Q hQ hei hb 0 1
    have h10 : Integrable (fun p =>
        Q (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 0 p)) mu :=
      A.annulus.fKq Q hQ hei hb 1 0
    convert! h01.add h10 using 1
  let J := fun (t : ℝ) (p : aW) =>
    (r * (1 + t * (deriv eta ((T t).symm p 0) * rho (p 1))) * f p +
      r⁻¹ * (1 + t * (deriv eta ((T t).symm p 0) * rho (p 1)))⁻¹ *
        ((t * (eta ((T t).symm p 0) * deriv rho (p 1))) ^ 2 * f p +
          (t * (eta ((T t).symm p 0) * deriv rho (p 1))) * g p + h p)) / 2
  have hdiff := uqK T kJ jh p8 jD
    hcompact adD (A.annulus.czS Q hQ hei hb 0) ig
      (A.annulus.czS Q hQ hei hb 1) r
  have hcenter : (∫ p in S, J 0 p) = A.annulus.anI Q r := by
    simp only [J, zero_mul, add_zero, inv_one, mul_one, zero_pow (by norm_num : 2 ≠ 0),
      zero_add, amP.anI, f, h]
  have hlocal : IsLocalMin (fun t => ∫ p in S, J t p) 0 := by
    filter_upwards [iJ] with t ht
    obtain ⟨oA, hs, hi, lZ, hpre, -, hz, hP, hshift⟩ := aDX t ht
    have hpos := ozj lZ
    have hda (p : aW) : fderiv ℝ (T t) ((T t).symm p) e0 0 =
        1 + t * (deriv eta ((T t).symm p 0) * rho (p 1)) := by
      rw [uqL (hs.differentiable (by simp))
        (jh.differentiable (by simp)) oA,
        guF (T t) (kJ t)]
      ring
    have hdb (p : aW) : fderiv ℝ (T t) ((T t).symm p) e1 0 =
        t * (eta ((T t).symm p 0) * deriv rho (p 1)) := by
      rw [uqM (hs.differentiable (by simp))
        (jD.differentiable (by simp)) oA,
        guF (T t) (kJ t)]
      ring
    rw [hcenter]
    have ai4 := A.uqN hc0 hc1 hH0 hH1 Q r hmin
      (T t) hs hi (kJ t) hpos hpre hz hP hshift
    convert! ai4 using 1
    apply integral_congr_ae
    filter_upwards [] with p
    rw [hda, hdb]
    dsimp only [J, f, g, h, h7Q]
    ring
  have hz := hlocal.hasDerivAt_eq_zero hdiff
  rw [integral_div] at hz
  have hnum : (∫ p in S, (r * ((deriv eta (p 0) * rho (p 1)) * f p) +
      r⁻¹ * ((eta (p 0) * deriv rho (p 1)) * g p -
        (deriv eta (p 0) * rho (p 1)) * h p))) = 0 := by linarith
  convert! hnum using 1
  apply integral_congr_ae
  filter_upwards [] with p
  dsimp only [f, g, h]
  ring
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qa M] [T2Space M] [CompactSpace M]
  [Qc (Qb ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "S" => Set.ofPred (fun p : aW => p 1 ∈ Icc (0 : ℝ) 1)
theorem ugJ
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (hn : 1 ≤ n)
    (c : Bool → ℝ → ℝ → Q.charts.Point)
    (hc : ∀ u, akG Q.flow (c u) (Icc a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (sigma : Bool → aZI)
    (oO : ∀ u, Qn ℝ 1 (sigma u).map)
    (A : agw (Q.flow.metric t)
      ((fun x => c false x t) ∘ (sigma false).map)
      ((fun x => c true x t) ∘ (sigma true).map))
    {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt (Q.flow.metric t)
      (fun x => c false x t) (fun x => c true x t))
    (hAc : Qf (𝓡 2) (𝓡 ((n + 1) + 1)) 1 A.map S)
    (hAi : Qf (𝓡 2) (𝓡 ((n + 1) + 1)) ∞ A.map aHP)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ (Q.flow.metric t) A.map p 0 0 =
        r⁻¹ * xZ (Q.flow.metric t) A.map p 1 1 ∧
      xZ (Q.flow.metric t) A.map p 0 1 = 0)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 ((n + 1) + 1)) A.map pJ p))
    {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ x : M, (F.connection t).iQ x ≤ K) :
    ∀ eta : ℝ, 0 < eta → ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ B : agw (Q.flow.metric (t + h))
          (fun x => c false x (t + h)) (fun x => c true x (t + h)),
        B.area ≤ A.area + h * ((2 * (n : ℝ) - 1) * K * A.area + eta) := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  have yI := ovs Q.flow c hc ht sigma oO A hr
    ai4 hAc hAi aD2 hinj hK
    (fun p _ => (le_abs_self _).trans
      ((ufX P Q t (A.map p) _ _).trans (kq (A.map p).1.1)))
    (R := ((n : ℝ) - 1) * K)
    (fun q v => (neg_le_abs _).trans
      (ugL P Q hn t hK q (kq q.1.1) v))
  have hcoef : K + 2 * (((n : ℝ) - 1) * K) = (2 * (n : ℝ) - 1) * K := by ring
  simpa only [hcoef] using yI
theorem ugK
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (hn : 1 ≤ n)
    (c : Bool → ℝ → ℝ → Q.charts.Point)
    (hc : ∀ u, akG Q.flow (c u) (Icc a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (sigma : Bool → aZI)
    (oO : ∀ u, Qn ℝ 1 (sigma u).map)
    (A : agw (Q.flow.metric t)
      ((fun x => c false x t) ∘ (sigma false).map)
      ((fun x => c true x t) ∘ (sigma true).map))
    {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt (Q.flow.metric t)
      (fun x => c false x t) (fun x => c true x t))
    (hAc : Qf (𝓡 2) (𝓡 ((n + 1) + 1)) 1 A.map S)
    (hAi : Qf (𝓡 2) (𝓡 ((n + 1) + 1)) ∞ A.map aHP)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ (Q.flow.metric t) A.map p 0 0 =
        r⁻¹ * xZ (Q.flow.metric t) A.map p 1 1 ∧
      xZ (Q.flow.metric t) A.map p 0 1 = 0)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 ((n + 1) + 1)) A.map pJ p))
    {K0 K1 K2 : ℝ} (hK0 : 0 ≤ K0) (af6 : awg F K0 K1 K2) :
    ∀ eta : ℝ, 0 < eta → ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ B : agw (Q.flow.metric (t + h))
          (fun x => c false x (t + h)) (fun x => c true x (t + h)),
        B.area ≤ A.area + h * ((2 * (n : ℝ) - 1) * K0 * A.area + eta) := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  have ht' := Ioo_subset_Icc_self ht
  have yI := ovs Q.flow c hc ht sigma oO A hr
    ai4 hAc hAi aD2 hinj hK0
    (fun p _ => (le_abs_self _).trans
      (ove P Q hK0 af6 ht' (A.map p) _ _))
    (R := ((n : ℝ) - 1) * K0)
    (fun q v => (neg_le_abs _).trans
      (ufV P Q hn t hK0 q
        (af6.cPK t ht' q.1.1) v))
  have hcoef : K0 + 2 * (((n : ℝ) - 1) * K0) = (2 * (n : ℝ) - 1) * K0 := by ring
  simpa only [hcoef] using yI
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
variable {n m : ℕ} {M : Type*} [Qa M] [CompactSpace M] [T2Space M]
  [Qc (Qb ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem ugX
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (ad9 : ℝ → P.charts.Point)
    (axj : Qp 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (a5p : aKM P ad9 time) (q0 : Q.circle.Point)
    {e : Q.charts.Point → E}
    (he : Qp (𝓡 ((n + 1) + 1)) (𝓡 m) ∞ e) (hei : IsClosedEmbedding e)
    (yA : q6.aKE (n := (n + 1) + 1) e)
    {axK : E →L[ℝ] aW}
    (bb9 : ∀ q, axK (e q) = aSK q.1.2)
    {c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {D : ℝ}
    (A : ah9 (n := (n + 1) + 1) e axK
      (anB Q q0 ∘ ad9) c1 H0 H1 (c9 / circumference) D)
    (hA : Qf (𝓡 2) (𝓡 ((n + 1) + 1)) 1 A.annulus.map S)
    (hc1 : Qm (e ∘ c1))
    (hH0 : ∀ y, H0 (y + c9) = H0 y + D)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + D)
    (hquot : ∀ y, P.circle.quotient (H0 y) = (ad9 y).2)
    (B : Q.charts.Point → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : Qm B) {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hpos : ∀ q v, 0 ≤ B q v v) {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : Q.charts.Point) (v : E),
      v ∈ range (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q) → ‖v‖ ^ 2 ≤ C * B q v v)
    {modulus : ℝ} (hmod : 0 < modulus)
    (ai4 : ∀ W : ah9 (n := (n + 1) + 1) e axK
        (anB Q q0 ∘ ad9) c1 H0 H1 (c9 / circumference) D,
      A.annulus.anI B modulus ≤ W.annulus.anI B modulus)
    {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) c9) :
    ∃ rho : ℝ, 0 < rho ∧
      closedBall (g8 x0 0) (2 * rho) ⊆ bWu ∧
      ∃ beta : ℝ, 0 < beta ∧ ∃ K : ℝ, 0 ≤ K ∧
        ∀ z ∈ closedBall (g8 x0 0) rho, ∀ r ∈ Ioc (0 : ℝ) rho,
          (∫ p in closedBall z r ∩ S, ∑ i : Fin 2, ‖A.annulus.column i p‖ ^ 2) ≤
            K * r ^ beta := by
  obtain ⟨width, beta, K0, hw, aam, hK0, ko, hw1, u6⟩ :=
    ugY P Q time ad9 axj a5p q0
      he hei yA bb9 A hA hc1 hH0 hH1 hquot B hB hb hpos hC atg hmod ai4 hx0
  obtain ⟨C0, hC0, hcomp⟩ := ovB P Q
    (he.of_le (by simp)) hei yA bb9 A (Q.flow.metric time) B hB hpos hmod ai4
  obtain ⟨q, hq, hq1, ate⟩ := A.annulus.ufU B hB
    hei.isEmbedding hb hpos hC atg hC0 hcomp
  let density := fun p => (B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) +
    B (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)) / 2
  have aj9 (z : aW) (r : ℝ) : A.annulus.b5w B z r =
      ∫ p in closedBall z r, density p :=
    setIntegral_congr_set (q6.cYd volume z r)
  have hw0 := ko x0 ⟨by linarith, by linarith⟩
  obtain ⟨gamma, kN, K, hK, aoK⟩ := ugZ density
    (A.annulus.boa B hB hei.isEmbedding hb)
    (fun p => div_nonneg (add_nonneg (hpos _ _) (hpos _ _)) (by norm_num))
    hw hw0.1 hw0.2 hw1 aam hK0 hq hq1
    (fun x hx r hr => (u6 x hx r hr).1)
    (fun z r hr hball => by simpa only [aj9] using ate z r hr hball)
  refine ⟨width / 8, by positivity, ?_, gamma, kN, 2 * C * K, by positivity, ?_⟩
  · exact (closedBall_subset_closedBall (by linarith : 2 * (width / 8) ≤ width / 2)).trans
      (ovC hw hw0.1 hw0.2 hw1)
  · intro z hz r hr
    calc
      _ ≤ 2 * C * ∫ p in closedBall z r ∩ S, density p :=
        A.annulus.ug0 B hB hei.isEmbedding hb atg inter_subset_right
      _ ≤ 2 * C * (K * r ^ gamma) :=
        mul_le_mul_of_nonneg_left (aoK z hz r hr) (by positivity)
      _ = _ := by ring
end PoincareMT.M64
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
theorem erb :
    closure ajY = {z : Cover | z.1 ∈ Icc (1 : ℝ) 2} := by
  have hprod : ajY = Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ) := by
    ext z
    simp [ajY]
  rw [hprod, closure_prod_eq, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2), closure_univ]
  ext z
  simp
def eMU (g : RiemannianMetric 2 Plane)
    (J : Plane → Plane →L[ℝ] ℝ) (x : Plane) : Plane →L[ℝ] ℝ :=
  q6.crh
    (fun y => g.zR id y * ((g.jd y).inverse (J y)) 0)
    (fun y => g.zR id y * ((g.jd y).inverse (J y)) 1) x
def clA (g : RiemannianMetric 2 Plane)
    (J : Plane → Plane →L[ℝ] ℝ) (z : Cover) : Cover →L[ℝ] ℝ :=
  (eMU g J (afM z)).comp (fderiv ℝ afM z)
theorem ukR
    (g : RiemannianMetric 2 Plane) {J : Plane → Plane →L[ℝ] ℝ} {S : Set Plane}
    (hJ : Qi J S) : Qi (eMU g J) S := by
  have hIc : Qm (fun x : Plane => (g.jd x).inverse) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hi : (g.jd x).IsInvertible := by
      convert! g.akx x
    exact (hi.contDiffAt_map_inverse.comp x (g.afL x)).continuousAt
  have hZ : Qi (fun x : Plane => (g.jd x).inverse (J x)) S :=
    hIc.continuousOn.clm_apply hJ
  have jD : Qm (g.zR id) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (g.aFq (f := id) (x := x)
      contMDiffAt_id (by simpa using Function.injective_id)).1.continuousAt
  have jU (i : Fin 2) :
      Qi (fun x : Plane => ((g.jd x).inverse (J x)) i) S :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hZ
  exact ((jD.continuousOn.mul (jU 1)).neg.smul continuousOn_const).add
    ((jD.continuousOn.mul (jU 0)).smul continuousOn_const)
theorem ukS (g : RiemannianMetric 2 Plane)
    (J : Plane → Plane →L[ℝ] ℝ) (z : Cover) :
    clA g J (z + (0, 1)) = clA g J z := by
  have heq : (fun y : Cover => afM (y + (0, 1))) = afM :=
    funext d6s
  have hd := ((bfx.differentiable (by simp) (z + (0, 1))).hasFDerivAt.comp
    z ((hasFDerivAt_id z).add_const (0, 1))).fderiv
  simp only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id, heq] at hd
  simp only [clA, d6s, ← hd]
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ukT
    {H : Plane → ℝ} {J : Plane → Plane →L[ℝ] ℝ} {x : Plane}
    (hJ : J x = fderiv ℝ H x) :
    eMU g J x = bqy D H x := by
  have oR : D.gradient H x = (g.jd x).inverse (J x) := by
    change (g.jd x).inverse (mvfderiv (𝓡 2) H x) = _
    rw [hJ]
    simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    rfl
  simp only [eMU, bqy, q6.crh,
    cQw, oR]
theorem ukU
    {H : Plane → ℝ} (hHc : Qm H)
    (hHs : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1) :
    ∃ J : Plane → Plane →L[ℝ] ℝ,
      Qi J (closure aaP) ∧ EqOn J (fderiv ℝ H) aaP ∧
      (∀ x ∈ closure aaP, x ∉ aaP → J x ≠ 0) ∧
      Qi (clA g J) (closure ajY) ∧
      EqOn (clA g J) (aVH D H) ajY := by
  obtain ⟨J, hJc, bi1, hJn⟩ :=
    k7Z D hHc hHs ab7 hinner o9
  have hmaps : MapsTo afM (closure ajY) (closure aaP) :=
    (show MapsTo afM ajY aaP from
      fun _ hz => bWw hz).closure_of_continuousOn
        bfx.continuous.continuousOn
  have hBc : Qi (clA g J) (closure ajY) :=
    ((ukR g hJc).comp
      bfx.continuous.continuousOn hmaps).clm_comp
        (bfx.continuous_fderiv (by simp)).continuousOn
  refine ⟨J, hJc, bi1, hJn, hBc, ?_⟩
  intro z hz
  unfold clA aVH
  rw [ukT D (bi1 (bWw hz))]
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
theorem oD2
    (H : Qg (ℝ × ℝ) d6) {r : ℝ} (hr : 0 < r)
    (face : auq d6) (i : Bool × Bool)
    (hsub : face.carrier ⊆ H '' (H.source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (ahd : ∀ t, (face.boundary 0).map t =
      (1 - t) • H (aey 0 i (r, 0)) +
        t • H (aey 0 i (0, r)))
    (hsource : (r, 0) ∈ H.source ∧ (0, r) ∈ H.source) :
    ({H (r, 0), H (0, r)} : Set d6) ∩ face.carrier ⊆
      (face.boundary 0).map '' Icc (0 : ℝ) 1 := by
  rintro x ⟨hx, aGG⟩
  obtain ⟨z, ⟨bWP, q, hq, hqz⟩, hzx⟩ := hsub aGG
  rcases hx with hx | hx
  · have hz : z = (r, 0) := H.injOn bWP hsource.1 (hzx.trans hx)
    have hi : i.1 = true := by
      have h := congrArg Prod.fst (hqz.trans hz)
      rcases i with ⟨i, j⟩
      cases i
      · simp only [awP, Bool.false_eq_true, ↓reduceIte] at h
        dsimp at h
        linarith [hq.1]
      · rfl
    refine ⟨0, by simp, ?_⟩
    rw [ahd]
    simpa [hi, awP] using hx.symm
  · have hx' := mem_singleton_iff.mp hx
    have hz : z = (0, r) := H.injOn bWP hsource.2 (hzx.trans hx')
    have hi : i.2 = true := by
      have h := congrArg Prod.snd (hqz.trans hz)
      rcases i with ⟨i, j⟩
      cases j
      · simp only [awP, Bool.false_eq_true, ↓reduceIte] at h
        dsimp at h
        linarith [hq.2]
      · rfl
    refine ⟨1, by simp, ?_⟩
    rw [ahd]
    simpa [hi, awP] using hx'.symm
theorem uPf
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6) {r T : ℝ}
    (hr : 0 < r) (hrT : r < T)
    (face : Bool × Bool → auq d6) (positive : Bool)
    (hsource : (r, 0) ∈ H.source ∧ (0, r) ∈ H.source)
    (hsub : ∀ i, (face i).carrier ⊆ H '' (H.source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (kJ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((face i).boundary 1).map t =
      H (aey 0 i (0, t * r)))
    (fO : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((face i).boundary 2).map t =
      H (aey 0 i (t * r, 0)))
    (ahd : ∀ i t, ((face i).boundary 0).map t =
      (1 - t) • H (aey 0 i (r, 0)) +
        t • H (aey 0 i (0, r)))
    (aM4 : ∀ i, ∃ (C : OpenPartialHomeomorph d6 d6)
      (b : AffineBasis (Fin 3) ℝ d6),
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
      convexHull ℝ (range b) ⊆ C.source ∧
      (face i).carrier = C '' convexHull ℝ (range b) ∧
      ∀ k, ((face i).boundary k).map = C ∘
        adz (b (k.succAbove 0)) (b (k.succAbove 1)))
    {gamma : ℝ → d6}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (mJ : ∀ s : ℝ, H (s, 0) = gamma s)
    (aEv : ∀ s : ℝ, H (0, s) = gamma (T - s))
    {G : OpenPartialHomeomorph d6 d6}
    {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc G lo a b ua wa ub wb ra rb)
    {U : Set d6} (hdisj : Disjoint U (gamma '' Icc 0 T))
    (jG : B.akz ⊆ gamma '' Icc r (T - r))
    (wD : B.carrier \ B.akz ⊆ U) :
    let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
    let A := ⋃ i, ⋃ (_ : occupied i), (face i).carrier
    A ∩ gamma '' Icc 0 T ⊆ gamma '' Icc 0 r ∪ gamma '' Icc (T - r) T →
    A ∩ B.carrier ⊆ B.akV ∪ B.ajW →
    ∀ i, occupied i → (face i).carrier ∩ B.carrier ⊆
      ((face i).boundary 0).map '' Icc (0 : ℝ) 1 := by
  classical
  dsimp only
  let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
  let A := ⋃ i, ⋃ (_ : occupied i), (face i).carrier
  intro kS hinter i hi x hx
  have uPg : (face i).carrier ⊆ A := fun z hz =>
    mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hz⟩⟩
  have hxA := uPg hx.1
  have ag8 : x ∈ frontier A :=
    h9k B (Subset.refl A) hinter ⟨hxA, hx.2⟩
  have lcC := lcB H r face positive
    hsub kJ fO ahd aM4 i hi ⟨ag8, hx.1⟩
  rcases lcC with gwf | uPh
  · have uPi : x ∈ gamma '' Icc (0 : ℝ) T := by
      rcases gwf with ⟨s, hs, hsx⟩ | ⟨s, hs, hsx⟩
      · refine ⟨T - s * r, ?_, ?_⟩
        · constructor <;> nlinarith [mul_nonneg hs.1 hr.le,
            mul_le_of_le_one_left hr.le hs.2]
        · simpa only [aEv] using hsx
      · refine ⟨s * r, ?_, ?_⟩
        · exact ⟨mul_nonneg hs.1 hr.le, (mul_le_of_le_one_left hr.le hs.2).trans hrT.le⟩
        · simpa only [mJ] using hsx
    have lcF : x ∈ B.akz := by
      by_contra hn
      exact disjoint_left.mp hdisj (wD ⟨hx.2, hn⟩) uPi
    obtain ⟨t, ht, htx⟩ := jG lcF
    have htends : t = r ∨ t = T - r := by
      by_cases htr : t = r
      · exact Or.inl htr
      by_cases htT : t = T - r
      · exact Or.inr htT
      exact False.elim (oDJ hr hrT j6 hinj kS t
        ⟨lt_of_le_of_ne ht.1 (Ne.symm htr), lt_of_le_of_ne ht.2 htT⟩ (htx.symm ▸ hxA))
    apply oD2 H hr (face i) i (hsub i) (ahd i) hsource
    refine ⟨?_, hx.1⟩
    rcases htends with rfl | rfl
    · left
      rw [mJ]
      exact htx.symm
    · right
      rw [mem_singleton_iff, aEv]
      exact htx.symm
  · exact uPh
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem oHd
    (e : ℝ → d6)
    (he : ∀ t : ℝ, e t = (1 - t) • e 0 + t • e 1)
    {a b : ℝ} (hab : a ≤ b) :
    e '' Icc a b = segment ℝ (e a) (e b) := by
  let L : ℝ →ᵃ[ℝ] d6 := AffineMap.lineMap (e 0) (e 1)
  have hL : (L : ℝ → d6) = e := by
    funext t
    rw [he t]
    dsimp [L, AffineMap.lineMap_apply]
    module
  rw [← hL, ← segment_eq_Icc hab]
  exact image_segment ℝ L a b
theorem oFz
    (e f : ℝ → d6)
    (he : ∀ t : ℝ, e t = (1 - t) • e 0 + t • e 1)
    (gvL : InjOn e (Icc (0 : ℝ) 1)) (erP : InjOn f (Icc (0 : ℝ) 1))
    (ahG : f '' Icc (0 : ℝ) 1 = segment ℝ (f 0) (f 1))
    (aLO : f '' Icc (0 : ℝ) 1 ⊆ e '' Icc (0 : ℝ) 1)
    (terminal : Bool) (hbase : f 0 = e (if terminal then 1 else 0))
    (acH : f 1 ≠ e (if terminal then 0 else 1)) :
    ∃ N : Set d6, IsOpen N ∧ f 0 ∈ N ∧
      N ∩ (e '' Icc (0 : ℝ) 1) ⊆ f '' Icc (0 : ℝ) 1 ∧ f 1 ∉ N := by
  have bZ3 : Qm e := by
    have h : e = fun t : ℝ => (1 - t) • e 0 + t • e 1 := funext he
    rw [h]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  obtain ⟨t, ht, htf⟩ := aLO ⟨1, by norm_num, rfl⟩
  have hfne : f 1 ≠ f 0 := by
    intro heq
    have h := erP (by norm_num) (by norm_num) heq
    norm_num at h
  cases terminal
  · change f 0 = e 0 at hbase
    change f 1 ≠ e 1 at acH
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
      intro ht0
      apply hfne
      rw [← htf, ← ht0]
      exact hbase.symm)
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
      intro ht1
      exact acH (htf.symm.trans (congrArg e ht1)))
    let tail := e '' Icc t 1
    have hcompact : Qj tail := isCompact_Icc.image bZ3
    have lgf : f 0 ∉ tail := by
      rintro ⟨s, hs, hsf⟩
      have hs0 := gvL ⟨ht0.le.trans hs.1, hs.2⟩ (by norm_num) (hsf.trans hbase)
      linarith [hs.1]
    have j8 : e '' Icc 0 t = f '' Icc (0 : ℝ) 1 := by
      rw [oHd e he ht0.le, ahG, hbase, htf]
    refine ⟨tailᶜ, hcompact.isClosed.isOpen_compl, lgf, ?_, ?_⟩
    · rintro z ⟨hzN, s, hs, rfl⟩
      have hst : s < t := by
        by_contra hn
        exact hzN ⟨s, ⟨le_of_not_gt hn, hs.2⟩, rfl⟩
      rw [← j8]
      exact ⟨s, ⟨hs.1, hst.le⟩, rfl⟩
    · intro hnot
      exact hnot ⟨t, ⟨le_rfl, ht1.le⟩, htf⟩
  · change f 0 = e 1 at hbase
    change f 1 ≠ e 0 at acH
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
      intro ht0
      exact acH (htf.symm.trans (congrArg e ht0.symm)))
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
      intro ht1
      apply hfne
      rw [← htf, ht1]
      exact hbase.symm)
    let tail := e '' Icc 0 t
    have hcompact : Qj tail := isCompact_Icc.image bZ3
    have lgf : f 0 ∉ tail := by
      rintro ⟨s, hs, hsf⟩
      have hs1 := gvL ⟨hs.1, hs.2.trans ht1.le⟩ (by norm_num) (hsf.trans hbase)
      linarith [hs.2]
    have j8 : e '' Icc t 1 = f '' Icc (0 : ℝ) 1 := by
      rw [oHd e he ht1.le, ahG, hbase, htf]
      exact segment_symm ℝ _ _
    refine ⟨tailᶜ, hcompact.isClosed.isOpen_compl, lgf, ?_, ?_⟩
    · rintro z ⟨hzN, s, hs, rfl⟩
      have hst : t < s := by
        by_contra hn
        exact hzN ⟨s, ⟨hs.1, le_of_not_gt hn⟩, rfl⟩
      rw [← j8]
      exact ⟨s, ⟨hst.le, hs.2⟩, rfl⟩
    · intro hnot
      exact hnot ⟨t, ⟨ht0.le, le_rfl⟩, htf⟩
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
private theorem uPN
    {F : Qg d6 d6}
    {f : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc F f a b ua wa ub wb ra rb) (right : Bool) :
    (B.ajE right).map 1 ∈ B.bqG := by
  rw [← B.dNJ]
  refine ⟨if right then 1 else 0, by cases right <;> simp, ?_⟩
  rw [B.bSf]
  cases right <;> simp only [Bool.false_eq_true, if_false, if_true, one_mul] <;> rfl
private theorem oIK
    {F : Qg d6 d6}
    {f : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc F f a b ua wa ub wb ra rb) (right : Bool)
    {p z : d6} (hbase : (B.ajE right).map 0 = p)
    (hz : z ∈ (B.ajE right).map '' Icc (0 : ℝ) 1)
    (hzp : z ≠ p) (hzt : z ∉ B.bqG) :
    z ∈ (B.ajE right).map '' Ioo (0 : ℝ) 1 := by
  obtain ⟨s, hs, hsz⟩ := hz
  have hs0 : s ≠ 0 := fun h => hzp (hsz.symm.trans (h ▸ hbase))
  have hs1 : s ≠ 1 := fun h => hzt (hsz ▸ (h.symm ▸ uPN B right))
  exact ⟨s, ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩, hsz⟩
theorem uHY
    {F F' : Qg d6 d6}
    {f g : ℝ → ℝ} {a b ua wa ub wb ra rb a' b' ua' wa' ub' wb' ra' rb' : ℝ}
    (B : ajc F f a b ua wa ub wb ra rb)
    (C : ajc F' g a' b' ua' wa' ub' wb' ra' rb')
    (right right' : Bool) {p : d6}
    (hbase : (B.ajE right).map 0 = p)
    (aYT : (C.ajE right').map 0 = p)
    (j8 : (B.ajE right).map '' Icc (0 : ℝ) 1 =
      (C.ajE right').map '' Icc (0 : ℝ) 1)
    (hinter : B.carrier ∩ C.carrier ⊆ frontier B.carrier) :
    ∃ N : Set d6, IsOpen N ∧ p ∈ N ∧
      N ∩ frontier (B.carrier ∪ C.carrier) ⊆ B.akz ∪ C.akz := by
  have hpB : p ∈ B.akz := by
    rw [← hbase]
    exact (eNB B right (by norm_num)).mpr rfl
  have hpC : p ∈ C.akz := by
    rw [← aYT]
    exact (eNB C right' (by norm_num)).mpr rfl
  obtain ⟨J, hJ, hpJ, a6D⟩ := gvO B right
  obtain ⟨J', hJ', lgm, dA3⟩ := gvO C right'
  let N := (J ∩ J') ∩ (B.bqG ∪ C.bqG)ᶜ
  refine ⟨N, (hJ.inter hJ').inter
    (B.eNT.union C.eNT).isClosed.isOpen_compl,
    ⟨⟨hbase ▸ hpJ, aYT ▸ lgm⟩, ?_⟩, ?_⟩
  · rintro (hz | hz)
    · exact disjoint_left.mp (gvS B) hz hpB
    · exact disjoint_left.mp (gvS C) hz hpC
  · intro z hz
    have aLO (hzc : z ∈ (B.ajE right).map '' Icc (0 : ℝ) 1) :
        z ∈ B.akz ∪ C.akz := by
      by_cases hzp : z = p
      · exact Or.inl (hzp.symm ▸ hpB)
      have hzB := oIK B right hbase hzc hzp (fun h => hz.1.2 (Or.inl h))
      have hzC := oIK C right' aYT (j8 ▸ hzc) hzp
        (fun h => hz.1.2 (Or.inr h))
      exact (hz.2.2 (B.jyq C right right'
        j8 hinter ⟨hzB, hzC⟩)).elim
    rcases frontier_union_subset B.carrier C.carrier hz.2 with hf | hf
    · exact (a6D ⟨hz.1.1.1, hf.1⟩).elim Or.inl aLO
    · exact (dA3 ⟨hz.1.1.2, hf.2⟩).elim Or.inr (fun h => aLO (j8.symm ▸ h))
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
theorem uF9
    (L R : (ℝ × ℝ) ≃L[ℝ] d6)
    {f g : ℝ → ℝ} {a b c d ua wa ub wb uc wc ud wd ra r rb : ℝ}
    (hab : a < b) (hcd : c < d)
    (B : ajc
      (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
      f a b ua wa ub wb ra r)
    (C : ajc
      (m8.trans R).toHomeomorph.toOpenPartialHomeomorph
      g c d uc wc ud wd r rb)
    {p w : d6}
    (aO8 : L (b, f b) = p) (b0P : R (c, g c) = p)
    (oET : L (ub, wb) = w) (jxk : R (uc, wc) = w)
    (hinter : B.carrier ∩ C.carrier = segment ℝ p (p + r • w)) :
    ∃ cutoff > 0, ∀ sa ∈ Ioo (0 : ℝ) cutoff, ∀ s ∈ Ioo (0 : ℝ) cutoff,
      ∀ sb ∈ Ioo (0 : ℝ) cutoff,
        ∃ (B' : ajc
          (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
          f a b ua wa ub wb sa s)
          (C' : ajc
          (m8.trans R).toHomeomorph.toOpenPartialHomeomorph
          g c d uc wc ud wd s sb),
          (∀ q, B'.coordinates q = B.coordinates q) ∧
          (∀ q, C'.coordinates q = C.coordinates q) ∧
          B'.akz = B.akz ∧ C'.akz = C.akz ∧
          B'.rE ⊆ B.rE ∧ C'.rE ⊆ C.rE ∧
          B'.carrier ⊆ B.carrier ∧ C'.carrier ⊆ C.carrier ∧
          B'.carrier ∩ B.akV = B'.akV ∧
          C'.carrier ∩ C.ajW = C'.ajW ∧
          B'.ajW = segment ℝ p (p + s • w) ∧
          C'.akV = segment ℝ p (p + s • w) ∧
          B'.carrier ∩ C'.carrier = segment ℝ p (p + s • w) := by
  obtain ⟨bPd, heB, hB⟩ := oEU L hab B
  obtain ⟨bg9, heC, hC⟩ := oEU R hcd C
  refine ⟨min bPd bg9, lt_min heB heC, ?_⟩
  intro sa hsa s hs sb hsb
  obtain ⟨B', _, _, hBc, hBl, hBb, hBk, _, hBr⟩ :=
    hB sa ⟨hsa.1, hsa.2.trans_le (min_le_left _ _)⟩
      s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  obtain ⟨C', _, _, hCc, hCl, hCb, hCk, hCa, _⟩ :=
    hC s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
      sb ⟨hsb.1, hsb.2.trans_le (min_le_right _ _)⟩
  have h9E : B.ajW = segment ℝ p (p + r • w) := by
    simpa only [aO8, oET] using dau L B
  have lds : B'.ajW = segment ℝ p (p + s • w) := by
    simpa only [aO8, oET] using hBr
  have oEV : C'.akV = segment ℝ p (p + s • w) := by
    simpa only [b0P, jxk] using hCa
  have kS : B'.carrier ∩ B.ajW = B'.ajW :=
    ldt B B' hBc hBb true
  refine ⟨B', C', hBc, hCc, hBl, hCl, hBb, hCb, hBk, hCk,
    ldt B B' hBc hBb false,
    ldt C C' hCc hCb true, lds, oEV, ?_⟩
  apply subset_antisymm
  · intro z hz
    have a9M : z ∈ B.ajW := h9E.symm ▸ hinter ▸ ⟨hBk hz.1, hCk hz.2⟩
    exact lds ▸ kS ▸ ⟨hz.1, a9M⟩
  · intro z hz
    constructor
    · apply B'.aoL.frontier_subset
      apply B'.cPt true
      rw [B'.aVu true]
      exact lds.symm ▸ hz
    · apply C'.aoL.frontier_subset
      apply C'.cPt false
      rw [C'.aVu false]
      exact oEV.symm ▸ hz
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
section Faces
variable {I : Type*} [Finite I] (face : I → auq d6)
  (F : I → Qg d6 d6)
  (b : I → AffineBasis (Fin 3) ℝ d6)
  (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
  (fq : ∀ i k, ((face i).boundary k).map = F i ∘
    adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
  (hinter : ∀ i j, i ≠ j →
    (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
      ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
        ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
    ∃ v : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i v)})
include hsource fq hinter
theorem uKg
    (e : aSA face)
    (he : Nat.card {p : I × Fin 3 // au9 face p.1 p.2 = e} = 1) :
    (Euler.bx8 face F b e).1.1 ∈ frontier (⋃ i, (face i).carrier) ∧
      (Euler.bx8 face F b e).2.1 ∈ frontier (⋃ i, (face i).carrier) := by
  have hsub := (Nat.card_eq_one_iff_unique.mp he).1
  have hrep : au9 face e.out.1 e.out.2 = e := Quotient.out_eq e
  have dak (q : I × Fin 3)
      (hq : au9 face q.1 q.2 = au9 face e.out.1 e.out.2) :
      q = e.out := congrArg Subtype.val (hsub.elim
        (⟨q, hq.trans hrep⟩ : {p : I × Fin 3 // au9 face p.1 p.2 = e})
        ⟨e.out, hrep⟩)
  have h := gvt face F b hsource fq
    hinter e.out dak
  constructor
  · have hzero := h (mem_image_of_mem _ (by simp : (0 : ℝ) ∈ Icc 0 1))
    simpa [Euler.bx8, Euler.crz, fq,
      Function.comp_apply, adz] using hzero
  · have hone := h (mem_image_of_mem _ (by simp : (1 : ℝ) ∈ Icc 0 1))
    simpa [Euler.bx8, Euler.crz, fq,
      Function.comp_apply, adz] using hone
theorem uKh
    (v : Euler.ali F b)
    (hv : v.1 ∈ interior (⋃ i, (face i).carrier)) :
    Nat.card {e : {e : aSA face // Nat.card {p : I × Fin 3 //
      au9 face p.1 p.2 = e} = 1} //
      (Euler.bx8 face F b e.1).1 = v ∨
        (Euler.bx8 face F b e.1).2 = v} = 0 := by
  apply Nat.card_eq_zero.mpr
  refine Or.inl ⟨?_⟩
  rintro ⟨e, he⟩
  have rP := uKg face F b hsource
    fq hinter e.1 e.2
  rcases he with he | he
  · exact (he ▸ rP.1).2 hv
  · exact (he ▸ rP.2).2 hv
end Faces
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
theorem uMD
    (L L' : (ℝ × ℝ) ≃L[ℝ] d6)
    {lo lo' : ℝ → ℝ} {a b ua wa ub wb ra r a' b' ua' wa' ub' wb' rb' : ℝ}
    (B : ajc
      (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
      lo a b ua wa ub wb ra r)
    (B' : ajc
      (m8.trans L').toHomeomorph.toOpenPartialHomeomorph
      lo' a' b' ua' wa' ub' wb' r rb')
    {p d : d6}
    (hbase : L (b, lo b) = p) (aYT : L' (a', lo' a') = p)
    (hdir : L (ub, wb) = d) (ffq : L' (ua', wa') = d)
    (hinter : B.carrier ∩ B'.carrier = segment ℝ p (p + r • d)) :
    ∃ N : Set d6, IsOpen N ∧ p ∈ N ∧
      N ∩ frontier (B.carrier ∪ B'.carrier) ⊆ B.akz ∪ B'.akz := by
  have j8 : B.ajW = segment ℝ p (p + r • d) := by
    simpa only [hbase, hdir] using dau L B
  have dm6 : B'.akV = segment ℝ p (p + r • d) := by
    simpa only [aYT, ffq] using dmT L' B'
  have hzero : (B.ajE true).map 0 = p := by
    rw [d65]
    exact hbase
  have hzero' : (B'.ajE false).map 0 = p := by
    rw [erC]
    exact aYT
  have oHo : p ∈ B.akz := by
    rw [← hzero]
    exact (eNB B true (by norm_num)).mpr rfl
  have uME : p ∉ B.bqG := fun hp =>
    disjoint_left.mp (gvS B) hp oHo
  obtain ⟨J, hJ, hpJ, cW⟩ := gvO B true
  obtain ⟨J', hJ', lgm, arA⟩ := gvO B' false
  have hcancel := uMF L L' B B'
    hbase aYT hdir ffq j8 dm6 hinter
  have htip : p + r • d ∈ B.bqG := by
    simpa only [hbase, hdir] using oHp L B
  let N := (J ∩ J') ∩ B.bqGᶜ
  refine ⟨N, (hJ.inter hJ').inter B.eNT.isClosed.isOpen_compl,
    ⟨⟨hzero ▸ hpJ, hzero' ▸ lgm⟩, uME⟩, ?_⟩
  intro z hz
  have aLO (hzc : z ∈ segment ℝ p (p + r • d)) :
      z ∈ B.akz ∪ B'.akz := by
    rw [← d66 p d B.erL.le] at hzc
    obtain ⟨s, hs, hsz⟩ := hzc
    by_cases hs0 : s = 0
    · have hpz : p = z := by simpa only [hs0, zero_smul, add_zero] using hsz
      exact Or.inl (hpz ▸ oHo)
    by_cases hsr : s = r
    · have htz : p + r • d = z := by simpa only [hsr] using hsz
      exact False.elim (hz.1.2 (htz ▸ htip))
    exact False.elim (hz.2.2 (hcancel ⟨s,
      ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hsr⟩, hsz⟩))
  rcases frontier_union_subset B.carrier B'.carrier hz.2 with hf | hf
  · rcases cW ⟨hz.1.1.1, hf.1⟩ with jG | lgn
    · exact Or.inl jG
    · apply aLO
      simpa only [B.aVu, ↓reduceIte, j8] using lgn
  · rcases arA ⟨hz.1.1.2, hf.2⟩ with jG | lgn
    · exact Or.inr jG
    · apply aLO
      simpa only [B'.aVu, Bool.false_eq_true, ↓reduceIte, dm6] using lgn
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
open agK
variable {n : ℕ} {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem uxU (A : agw g c0 c1)
    (hAc : Qf (𝓡 2) (𝓡 n) 1 A.map {p : aW | p 1 ∈ Icc (0 : ℝ) 1})
    (hAi : Qf (𝓡 2) (𝓡 n) ∞ A.map aHP)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p))
    {eps : ℝ} (hpos : 0 < eps) (cQ : eps < 1 / 2) :
    ∃ (N : ajz) (F : aW → M),
      (∀ z : ℝ × ℝ, 0 < z.1 →
        F (afM z) = A.map (bO6 eps z)) ∧
      Qf (𝓡 2) (𝓡 n) ∞ F (eNh eps) ∧
      (∀ p ∈ eNh eps,
        Function.Injective (mfderiv (𝓡 2) (𝓡 n) F p)) ∧
      (∀ p ∈ ap4, ∀ᶠ q in 𝓝 p, ∀ u v,
        N.metric.inner q u v = g.inner (F q) (mfderiv (𝓡 2) (𝓡 n) F q u)
          (mfderiv (𝓡 2) (𝓡 n) F q v)) ∧
      (∀ theta : ℝ, F (r9 1 theta) = A.map (g8 theta eps)) ∧
      ∀ theta : ℝ, F (r9 2 theta) =
        A.map (g8 theta (1 - eps)) := by
  have aa9 : ∀ p ∈ aHP,
      Function.Injective (mfderiv (𝓡 2) (𝓡 n) A.map p) := by
    intro p hp
    have hsub : aHP ⊆ {q : aW | q 1 ∈ Icc (0 : ℝ) 1} :=
      fun _ hq => ⟨hq.1.le, hq.2.le⟩
    have h := M64.h8p A hAc hinj p (hsub hp)
    rw [mfderivWithin_of_mem_nhds
      (mem_of_superset (bWt.mem_nhds hp) hsub)] at h
    exact h
  obtain ⟨F, hdesc, hU, hSU, hF, hFi, hlo, hhi⟩ :=
    uxS A.periodic hAi aa9 hpos cQ
  have hS : IsClosed ap4 :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  obtain ⟨h, D, d7⟩ := oBU g hS hU hSU hF hFi
  exact ⟨⟨h, D⟩, F, hdesc, hF, hFi, d7, hlo, hhi⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT
open agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
local notation "Strip" => Set.preimage (fun p : Plane => p 1) (Ioo (0 : ℝ) 1)
def cZ4 (eps : ℝ) (p : Plane) : Plane :=
  g8 (p 0) (eps + (1 - 2 * eps) * p 1)
def gu2 (eps : ℝ) : Set Plane :=
  {p | p 1 ∈ Ioo eps (1 - eps) ∧ p 0 ∈ Ico (0 : ℝ) c9}
private theorem jwj (eps : ℝ) : Qn ℝ ∞ (cZ4 eps) := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact contDiff_const.add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
private theorem oBV {eps : ℝ} (cQ : eps < 1 / 2) :
    Function.Injective (cZ4 eps) := by
  have ha : 1 - 2 * eps ≠ 0 := by linarith
  intro p q hpq
  have h0 := congrArg (fun x : Plane => x 0) hpq
  have h1 := congrArg (fun x : Plane => x 1) hpq
  change eps + (1 - 2 * eps) * p 1 = eps + (1 - 2 * eps) * q 1 at h1
  ext i
  fin_cases i
  · exact h0
  · exact mul_left_cancel₀ ha (add_left_cancel h1)
private theorem oBW {eps : ℝ} (cQ : eps < 1 / 2) (p : Plane) :
    (fderiv ℝ (cZ4 eps) p).IsInvertible := by
  have ha : 1 - 2 * eps ≠ 0 := by linarith
  let S : Plane → Plane := fun q => g8 (q 0) ((q 1 - eps) / (1 - 2 * eps))
  have hS : Qn ℝ ∞ S := by
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).div_const
        (1 - 2 * eps)
  have hleft : S ∘ cZ4 eps = id := by
    funext q
    ext i
    fin_cases i
    · rfl
    · change (eps + (1 - 2 * eps) * q 1 - eps) / (1 - 2 * eps) = q 1
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ha]
  let L := fderiv ℝ (cZ4 eps) p
  have hD := fderiv_comp p (hS.differentiable (by simp) _)
    ((jwj eps).differentiable (by simp) p)
  have hinj : Function.Injective L := by
    intro u v huv
    have heq : fderiv ℝ (S ∘ cZ4 eps) p u =
        fderiv ℝ (S ∘ cZ4 eps) p v := by
      rw [hD]
      exact congrArg (fderiv ℝ S (cZ4 eps p)) huv
    simpa only [hleft, fderiv_id, ContinuousLinearMap.id_apply] using heq
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp hinj
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, rfl⟩
private theorem oBX {eps : ℝ} (cQ : eps < 1 / 2) :
    cZ4 eps '' bqA = gu2 eps := by
  have ha : 0 < 1 - 2 * eps := by linarith
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    change (eps < eps + (1 - 2 * eps) * p 1 ∧
      eps + (1 - 2 * eps) * p 1 < 1 - eps) ∧ p 0 ∈ Ico (0 : ℝ) c9
    refine ⟨⟨?_, ?_⟩, hp.2⟩
    · exact lt_add_of_pos_right _ (mul_pos ha hp.1.1)
    · nlinarith [mul_lt_mul_of_pos_left hp.1.2 ha]
  · intro p hp
    let q := g8 (p 0) ((p 1 - eps) / (1 - 2 * eps))
    have hq : q ∈ bqA := by
      change ((0 < (p 1 - eps) / (1 - 2 * eps)) ∧
        (p 1 - eps) / (1 - 2 * eps) < 1) ∧ p 0 ∈ Ico (0 : ℝ) c9
      exact ⟨⟨div_pos (sub_pos.mpr hp.1.1) ha,
        (div_lt_iff₀ ha).mpr (by nlinarith [hp.1.2])⟩, hp.2⟩
    refine ⟨q, hq, ?_⟩
    ext i
    fin_cases i
    · rfl
    · change eps + (1 - 2 * eps) * ((p 1 - eps) / (1 - 2 * eps)) = p 1
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ ha.ne', add_sub_cancel]
private theorem oBY {eps : ℝ} (hpos : 0 < eps) :
    gu2 eps ⊆ pJ := by
  intro p hp
  exact ⟨hp.2.1, hp.2.2.le, (hpos.trans hp.1.1).le, by linarith [hp.1.2]⟩
private theorem oBZ :
    aaP =ᵐ[volume] ap4 := by
  simpa only [dPU, ap4] using owW
variable {n : ℕ} {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
private theorem oB0
    (g : RiemannianMetric n M) {f : Plane → M} {F : Plane → M} {eps : ℝ}
    (hdesc : ∀ z : Cover, 0 < z.1 → F (afM z) = f (bO6 eps z))
    {p : Plane} (hp : p ∈ Strip) :
    |(fderiv ℝ caz p).det| *
      abV g F (caz p) =
        abV g (f ∘ cZ4 eps) p := by
  rw [← jvb g F
    (ju8.contDiffAt.of_le (by simp))
    (oxg hp)]
  apply cOx
  filter_upwards [(isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous).mem_nhds hp] with q hq
  have hq0 : 0 < q 1 := hq.1
  exact uxP hdesc (by linarith)
theorem ux1
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1)
    {F : Plane → M} {eps : ℝ} (hpos : 0 < eps) (cQ : eps < 1 / 2)
    (hdesc : ∀ z : Cover, 0 < z.1 →
      F (afM z) = A.map (bO6 eps z)) :
    IntegrableOn (abV g F) ap4 ∧
      (∫ p in ap4, abV g F p) =
        ∫ p in gu2 eps, abV g A.map p ∧
      (∫ p in ap4, abV g F p) ≤ A.area := by
  have hTD (p : Plane) : HasFDerivAt (cZ4 eps)
      (fderiv ℝ (cZ4 eps) p) p :=
    ((jwj eps).differentiable (by simp) p).hasFDerivAt
  have oB1 := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    csO (fun p _ => (hTD p).hasFDerivWithinAt)
    (oBV cQ).injOn (abV g A.map)
  rw [oBX cQ] at oB1
  have hAI : IntegrableOn (abV g A.map) (gu2 eps) :=
    A.a2y.mono_set (oBY hpos)
  have hCI : IntegrableOn (abV g (A.map ∘ cZ4 eps))
      bqA := by
    apply (oB1.mp hAI).congr_fun _ csO
    intro p _
    simpa only [smul_eq_mul] using (jvb g A.map
      ((jwj eps).contDiffAt.of_le (by simp))
      (oBW cQ p)).symm
  have hCD (p : Plane) : HasFDerivAt caz
      (fderiv ℝ caz p) p :=
    (ju8.differentiable (by simp) p).hasFDerivAt
  have oB2 := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    csO (fun p _ => (hCD p).hasFDerivWithinAt)
    ju9 (abV g F)
  rw [jva] at oB2
  have hFI : IntegrableOn (abV g F) aaP := by
    apply oB2.mpr
    apply hCI.congr_fun _ csO
    intro p hp
    simpa only [smul_eq_mul] using (oB0 g hdesc hp.1).symm
  have enT := integral_image_eq_integral_abs_det_fderiv_smul volume
    csO (fun p _ => (hCD p).hasFDerivWithinAt)
    ju9 (abV g F)
  rw [jva] at enT
  have bO7 := integral_image_eq_integral_abs_det_fderiv_smul volume
    csO (fun p _ => (hTD p).hasFDerivWithinAt)
    (oBV cQ).injOn (abV g A.map)
  rw [oBX cQ] at bO7
  have aeW : (∫ p in aaP, abV g F p) =
      ∫ p in gu2 eps, abV g A.map p := by
    calc
      _ = ∫ p in bqA,
          |(fderiv ℝ caz p).det| *
            abV g F (caz p) := by
        simpa only [smul_eq_mul] using enT
      _ = ∫ p in bqA,
          abV g (A.map ∘ cZ4 eps) p :=
        setIntegral_congr_fun csO
          (fun _ hp => oB0 g hdesc hp.1)
      _ = ∫ p in bqA,
          |(fderiv ℝ (cZ4 eps) p).det| *
            abV g A.map (cZ4 eps p) :=
        setIntegral_congr_fun csO (fun p _ =>
          jvb g A.map
            ((jwj eps).contDiffAt.of_le (by simp))
            (oBW cQ p))
      _ = _ := by simpa only [smul_eq_mul] using bO7.symm
  have hclosed : (∫ p in ap4, abV g F p) =
      ∫ p in gu2 eps, abV g A.map p :=
    (setIntegral_congr_set oBZ).symm.trans aeW
  refine ⟨(integrableOn_congr_set_ae oBZ).mp hFI, hclosed, ?_⟩
  rw [hclosed]
  exact setIntegral_mono_set A.a2y
    (Eventually.of_forall (ckn g A.map))
    (Eventually.of_forall (oBY hpos))
theorem uxY
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1)
    {F : Plane → M} {eps : ℝ} (hpos : 0 < eps) (cQ : eps < 1 / 2)
    (hdesc : ∀ z : Cover, 0 < z.1 →
      F (afM z) = A.map (bO6 eps z))
    (h : RiemannianMetric 2 Plane)
    (d7 : ∀ p ∈ ap4, ∀ u v : Plane,
      h.inner p u v = g.inner (F p) (mfderiv (𝓡 2) (𝓡 n) F p u)
        (mfderiv (𝓡 2) (𝓡 n) F p v)) :
    aAU h ≤ A.area := by
  have hS : MeasurableSet ap4 :=
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  have heq : aAU h = ∫ p in ap4, abV g F p := by
    apply setIntegral_congr_fun hS
    intro p hp
    have acN : (fun i j : Fin 2 => h.inner p (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j)) = xZ g F p := by
      ext i j
      exact d7 p hp _ _
    change Real.sqrt (max 0 (Matrix.det _)) = Real.sqrt (max 0 (Matrix.det _))
    rw [acN]
  exact heq.trans_le (ux1 A hpos cQ hdesc).2.2
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap
namespace PoincareMT.avb
private def cfK (j : Fin 3) : lQ →L[ℝ] lQ :=
  ContinuousLinearMap.id ℝ lQ -
    (EuclideanSpace.proj j).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ j)
private theorem gtv (j : Fin 3) (v : lQ) (a : Fin 3) :
    cfK j v a = if a = j then 0 else v a := by
  change v a - v j * (EuclideanSpace.basisFun (Fin 3) ℝ j) a = _
  by_cases haj : a = j
  · subst a; simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, haj]
private theorem k5c (j : Fin 3) (v : lQ) :
    ‖cfK j v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro a _
  rw [gtv]
  split_ifs
  · simpa only [zero_pow two_ne_zero] using sq_nonneg (v a)
  · exact le_rfl
private def t4F {U : Set aW}
    (X : atO (id : lQ → lQ) U) (j : Fin 3) :
    atO (id : lQ → lQ) U where
  value z := cfK j (X.value z)
  derivative i z := cfK j (X.derivative i z)
  bmw K hc hs := (cfK j).comp_memLp' (X.bmw K hc hs)
  a0B i K hc hs :=
    (cfK j).comp_memLp' (X.a0B i K hc hs)
  aUg test hc hs i a := by
    by_cases haj : a = j
    · simp only [gtv, if_pos haj, id_eq, mul_zero,
        integral_zero, neg_zero]
    · simpa only [gtv, if_neg haj, id_eq] using
        X.aUg test hc hs i a
private theorem oqt (j : Fin 3) {f : aW → lQ}
    {z : aW} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (cfK j ∘ f) z = (cfK j).comp (fderiv ℝ f z) :=
  ((cfK j).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
private theorem t4G (j : Fin 3) {f : aW → lQ}
    {U : Set aW} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {z : aW} (hz : z ∈ U) (u v : aW) :
    fderiv ℝ (fderiv ℝ (cfK j ∘ f)) z u v =
      cfK j (fderiv ℝ (fderiv ℝ f) z u v) := by
  have iJ : fderiv ℝ (cfK j ∘ f) =ᶠ[𝓝 z]
      fun w => (cfK j).comp (fderiv ℝ f w) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact oqt j ((hf.contDiffAt (hU.mem_nhds hw)).differentiableAt
      (by simp))
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_of_isOpen (m := ∞) hU (by simp)).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  rw [iJ.fderiv_eq]
  have hh := (ContinuousLinearMap.compL ℝ aW lQ lQ
    (cfK j)).hasFDerivAt.comp z hD.hasFDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply] using
      congrArg (fun A : aW →L[ℝ] aW →L[ℝ] lQ => A u v) hh.fderiv
private theorem t4H (j : Fin 3) (v : Fin 2 → lQ) :
    (∑ i : Fin 2, ‖cfK j (v i)‖ ^ 2) =
      ∑ a : Fin 3, if a = j then 0 else ∑ i : Fin 2, (v i a) ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, gtv]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases haj : a = j
  · simp only [if_pos haj, zero_pow two_ne_zero, Finset.sum_const_zero]
  · simp only [if_neg haj]
private theorem t4I {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}) := by
  let K := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
  let U := ball (0 : aW) r ∩ {z | 0 < z 1}
  have hK : Convex ℝ K := (convex_closedBall _ _).inter
    ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hU : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  have hUK : U ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  apply uniqueDiffOn_convex hK
  let z := (r / 2) • EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hz : z ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      change ‖(r / 2) • EuclideanSpace.basisFun (Fin 2) ℝ 1‖ < r
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr),
        (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one]
      exact half_lt_self hr
    · change 0 < z 1
      simpa [z, EuclideanSpace.single] using half_pos hr
  exact ⟨z, mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (hU.mem_nhds hz) hUK)⟩
theorem t4J {R C H beta Λ : ℝ} (hR : 0 < R)
    (X : atO (id : lQ → lQ) (ball (0 : aW) R))
    (hX : ContDiffOn ℝ ∞ X.value (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (hXc : Qi X.value (closedBall (0 : aW) (R / 2)))
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hb : 0 < beta) (hΛ : 0 ≤ Λ)
    (aru : ∀ x ∈ closedBall (0 : aW) (R / 2),
      ∀ z ∈ closedBall (0 : aW) (R / 2),
      ‖X.value z - X.value x‖ ≤ H * dist z x ^ beta)
    (avF : ∀ x ∈ closedBall (0 : aW) (R / 4), ∀ r : ℝ, 0 < r → r ≤ R / 4 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) ≤
        Λ * r ^ (2 * beta))
    (j : Fin 3)
    (hzero : ∀ z ∈ closedBall (0 : aW) (R / 2), z 1 = 0 →
      ∀ a : Fin 3, a ≠ j → X.value z a = 0)
    (G : aW → lQ →L[ℝ] lQ →L[ℝ] ℝ)
    (hG : Qi G (closedBall 0 (R / 2) ∩ {z | 0 ≤ z 1}))
    (hsymm : ∀ z ∈ closedBall 0 (R / 2) ∩ {z | 0 ≤ z 1},
      ∀ v w, G z v w = G z w v)
    (hpos : ∀ z ∈ closedBall 0 (R / 2) ∩ {z | 0 ≤ z 1},
      ∀ v : lQ, v ≠ 0 → 0 < G z v v)
    (hdiag : ∀ z ∈ ball 0 (R / 2) ∩ {z | 0 < z 1},
      G z (fderiv ℝ X.value z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (fderiv ℝ X.value z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
        G z (fderiv ℝ X.value z (EuclideanSpace.basisFun (Fin 2) ℝ 1))
          (fderiv ℝ X.value z (EuclideanSpace.basisFun (Fin 2) ℝ 1)))
    (aIE : ∀ z ∈ ball 0 (R / 2) ∩ {z | 0 < z 1},
      G z (fderiv ℝ X.value z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (fderiv ℝ X.value z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = 0)
    (hgrowth : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1},
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤
        C * ∑ a : Fin 3, if a = j then 0 else ∑ i : Fin 2,
          (fderiv ℝ X.value z (EuclideanSpace.basisFun (Fin 2) ℝ i) a) ^ 2) :
    ContDiffOn ℝ 1 X.value
      (closedBall (0 : aW) (R / 256) ∩ {z | 0 ≤ z 1}) := by
  classical
  let Y := t4F X j
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hU : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  have t4K : ContDiffOn ℝ ∞ Y.value U :=
    (cfK j).contDiff.comp_contDiffOn hX
  have t4L : Qi Y.value (closedBall (0 : aW) (R / 2)) :=
    (cfK j).continuous.comp_continuousOn hXc
  have fJJ : ∀ x ∈ closedBall (0 : aW) (R / 2),
      ∀ z ∈ closedBall (0 : aW) (R / 2),
      ‖Y.value z - Y.value x‖ ≤ H * dist z x ^ beta := by
    intro x hx z hz
    calc
      _ = ‖cfK j (X.value z - X.value x)‖ := by rw [map_sub]; rfl
      _ ≤ ‖X.value z - X.value x‖ := k5c j _
      _ ≤ _ := aru x hx z hz
  have d6g : ∀ z ∈ closedBall (0 : aW) (R / 2), z 1 = 0 → Y.value z = 0 := by
    intro z hz he
    ext a
    change cfK j (X.value z) a = 0
    rw [gtv]
    split_ifs with ha
    · rfl
    · exact hzero z hz he a ha
  have fO (z : aW) (hz : z ∈ U) :
      fderiv ℝ Y.value z = (cfK j).comp (fderiv ℝ X.value z) :=
    oqt j ((hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
  have k5d (z : aW) (hz : z ∈ U) :
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ Y.value) z (b i) (b i)‖ ≤
        C * ∑ i : Fin 2, ‖fderiv ℝ Y.value z (b i)‖ ^ 2 := by
    have kJ (i : Fin 2) : fderiv ℝ (fderiv ℝ Y.value) z (b i) (b i) =
        cfK j (fderiv ℝ (fderiv ℝ X.value) z (b i) (b i)) :=
      t4G j hU hX hz (b i) (b i)
    calc
      _ = ‖cfK j (∑ i : Fin 2,
          fderiv ℝ (fderiv ℝ X.value) z (b i) (b i))‖ := by rw [map_sum]; simp only [kJ]
      _ ≤ ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z (b i) (b i)‖ :=
        k5c j _
      _ ≤ C * ∑ a : Fin 3, if a = j then 0 else ∑ i : Fin 2,
          (fderiv ℝ X.value z (b i) a) ^ 2 := hgrowth z hz
      _ = _ := by
        simp only [fO z hz, ContinuousLinearMap.comp_apply]
        rw [t4H]
  have fJK : ∀ x ∈ closedBall (0 : aW) (R / 4),
      ∀ r : ℝ, 0 < r → r ≤ R / 4 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖Y.derivative i z‖ ^ 2) ≤
        Λ * r ^ (2 * beta) := by
    intro x hx r hr hrr
    have hsub : closedBall x r ⊆ ball (0 : aW) R := by
      apply closedBall_subset_ball'
      rw [dist_zero_right]
      have hxn := mem_closedBall_zero_iff.mp hx
      linarith
    have hXI := integrable_finsetSum Finset.univ (fun i _ =>
      (X.a0B i _ (isCompact_closedBall _ _) hsub).norm.integrable_sq)
    have hYI := integrable_finsetSum Finset.univ (fun i _ =>
      (Y.a0B i _ (isCompact_closedBall _ _) hsub).norm.integrable_sq)
    apply (setIntegral_mono_on hYI hXI measurableSet_closedBall ?_).trans (avF x hx r hr hrr)
    intro z _
    apply Finset.sum_le_sum
    intro i _
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (k5c j (X.derivative i z))
  have t4M := t4x hR Y t4K t4L hC hH hb hΛ
    fJJ d6g k5d fJK
  let r := R / 64
  let K := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
  let V := ball (0 : aW) r ∩ {z | 0 < z 1}
  have hr : 0 < r := by dsimp only [r]; positivity
  have a9N : r ≤ R / 2 := by dsimp only [r]; linarith
  have hrR : r ≤ R := by dsimp only [r]; linarith
  have hVU : V ⊆ U := fun z hz => ⟨ball_subset_ball hrR hz.1, hz.2⟩
  have hVK : V ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  have csC : K ⊆ closedBall (0 : aW) (R / 2) ∩ {z | 0 ≤ z 1} :=
    fun z hz => ⟨closedBall_subset_closedBall a9N hz.1, hz.2⟩
  have fJM : V ⊆ ball (0 : aW) (R / 2) ∩ {z | 0 < z 1} :=
    fun z hz => ⟨ball_subset_ball a9N hz.1, hz.2⟩
  have hV : IsOpen V := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  have hDY : Qi (fderivWithin ℝ Y.value K) K :=
    t4M.continuousOn_fderivWithin (t4I hr) le_rfl
  let T := fun z a => (fderivWithin ℝ Y.value K z (b 0) a : ℂ) -
    I * (fderivWithin ℝ Y.value K z (b 1) a : ℂ)
  have hT : Qi T K := by
    apply continuousOn_pi.mpr
    intro a
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp_continuousOn
      (hDY.clm_apply (continuousOn_const (c := b 0)))
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp_continuousOn
      (hDY.clm_apply (continuousOn_const (c := b 1)))
    exact (continuous_ofReal.comp_continuousOn h0).sub
      (continuousOn_const.mul (continuous_ofReal.comp_continuousOn h1))
  have hTeq (z : aW) (hz : z ∈ V) (a : Fin 3) (haj : a ≠ j) :
      T z a = (fderiv ℝ X.value z (b 0) a : ℂ) -
        I * (fderiv ℝ X.value z (b 1) a : ℂ) := by
    have hn : K ∈ 𝓝 z := mem_of_superset (hV.mem_nhds hz) hVK
    simp only [T, fderivWithin_of_mem_nhds hn, fO z (hVU hz),
      ContinuousLinearMap.comp_apply, gtv, if_neg haj]
  obtain ⟨D, hD, b90⟩ := k46 hr X.value
    ((hX.mono hVU).of_le (by simp)) G (hG.mono csC)
    (fun z hz => hsymm z (csC hz)) (fun z hz => hpos z (csC hz))
    (fun z hz => hdiag z (fJM hz)) (fun z hz => aIE z (fJM hz)) j T hT hTeq
  have ax8 := k4z hr X.value
    (hXc.mono (fun z hz => (csC hz).1)) ((hX.mono hVU).of_le (by simp)) D hD b90
  have aiw : r / 4 = R / 256 := by dsimp only [r]; ring
  simpa only [aiw] using ax8
end PoincareMT.avb
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.avb
open atB
theorem t2y
    {M : Type*} [Qa M] [Qc lQ M]
    [Qd (𝓡 3) ∞ M] (gamma : q9 → M)
    (hsmooth : Qp (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7))
    (l7 : ∀ t, jV (n := 3) (gamma ∘ al7) t ≠ 0)
    (beta : C(q9, q9)) {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ (C : ℝ → M) (b : ℝ → ℝ) (R : ℝ),
      Qp (𝓘(ℝ, ℝ)) (𝓡 3) ∞ C ∧ jV (n := 3) C 0 ≠ 0 ∧
      ContinuousAt b 0 ∧ b 0 = 0 ∧ 0 < R ∧
      ∀ t ∈ Icc (-R) R, C (b t) = gamma (beta (aNK hp t)) := by
  let u := beta (aNK hp 0)
  let puncture : q9 := ⟨-(u : aW), by simp only [norm_neg, u.property]⟩
  have hcenter : aKb puncture 0 = u := by
    apply Subtype.ext
    change Complex.orthonormalBasisOneI.repr
      (awh (-Complex.orthonormalBasisOneI.repr.symm (-(u : aW))) 0) = u
    simp only [map_neg, neg_neg, awh, mul_zero, Complex.exp_zero,
      mul_one, LinearIsometryEquiv.apply_symm_apply]
  let E := gto puncture
  have h0 : (0 : ℝ) ∈ E.target :=
    ⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩
  have hu : u ∈ E.source := by
    have hh := E.map_target h0
    change aKb puncture 0 ∈ E.source at hh
    rwa [hcenter] at hh
  have hEu : E u = 0 := by
    have hh := E.right_inv h0
    change E (aKb puncture 0) = 0 at hh
    rwa [hcenter] at hh
  let b := fun t => E (beta (aNK hp t))
  have hpoint : Qm (aNK hp) := by
    exact ((bWn p).continuous.comp
      (continuous_id.smul continuous_const)).subtype_mk _
  have hb : ContinuousAt b 0 := by
    have hpre : ContinuousAt (fun t => beta (aNK hp t)) 0 :=
      (beta.continuous.comp hpoint).continuousAt
    have hpost : ContinuousAt E (beta (aNK hp 0)) :=
      E.continuousOn.continuousAt (E.open_source.mem_nhds hu)
    exact ContinuousAt.comp (f := fun t => beta (aNK hp t)) (x := 0) hpost hpre
  have hcap : ∀ᶠ t in 𝓝 (0 : ℝ), beta (aNK hp t) ∈ E.source :=
    (beta.continuous.comp hpoint).continuousAt.eventually (E.open_source.mem_nhds hu)
  obtain ⟨r, hr, eLs⟩ := Metric.mem_nhds_iff.mp hcap
  obtain ⟨hC, hC0⟩ := opL gamma hsmooth l7 puncture
  refine ⟨gamma ∘ aKb puncture, b, r / 2, hC, hC0, hb, hEu, by positivity, ?_⟩
  intro t ht
  have bxE : t ∈ ball (0 : ℝ) r := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩).trans_lt (half_lt_self hr)
  exact congrArg gamma (E.left_inv (eLs bxE))
theorem t2z
    {M : Type*} [TopologicalSpace M] [ChartedSpace lQ M]
    [IsManifold (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
    (D : aO g) {f q : aW → M} {R : ℝ} (hR : 0 < R)
    (hf : ContMDiffOn (𝓡 2) (𝓡 3) ∞ f (ball (0 : aW) 1))
    (ai3 : ∀ z ∈ ball (0 : aW) 1, b91 D f z = 0)
    (abP : ∀ z ∈ ball (0 : aW) 1,
      ∃ a : ℝ, xZ g f z = a • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hq : ContinuousOn q (closedBall (0 : aW) R))
    {p : ℂ} (hp : ‖p‖ = 1)
    (heq : EqOn q (f ∘ aoX p)
      (ball (0 : aW) R ∩ {z | 0 < z 1})) :
    let c := chartAt lQ (q 0)
    let H := c ∘ q
    ∃ (gE : RiemannianMetric 3 lQ) (DE : aO gE) (r : ℝ),
      0 < r ∧ r ≤ R ∧ MapsTo q (closedBall (0 : aW) r) c.source ∧
      ContinuousOn H (closedBall (0 : aW) r) ∧
      ContDiffOn ℝ ∞ H (ball (0 : aW) r ∩ {z | 0 < z 1}) ∧
      (∀ z ∈ ball (0 : aW) r ∩ {z | 0 < z 1},
        (∑ i : Fin 2, fderiv ℝ (fderiv ℝ H) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) +
        ∑ i : Fin 2, ak2.ajw DE (H z)
          (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0) ∧
      ∀ z ∈ ball (0 : aW) r ∩ {z | 0 < z 1},
        gE.inner (H z) (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
        gE.inner (H z) (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 1))
          (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ∧
        gE.inner (H z) (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = 0 := by
  obtain ⟨gE, DE, r, hr, hrR, hsource, hHc, hHs, d7, hh⟩ :=
    t2A D hR hf ai3 hq hp heq
  have hc := t2B g gE hp hf abP
    (heq.mono (inter_subset_inter_left _ (ball_subset_ball hrR))) hsource
      (fun z hz => (d7 z hz).self_of_nhds)
  let H := (chartAt lQ (q 0)) ∘ q
  let U := ball (0 : aW) r ∩ {z | 0 < z 1}
  have hU : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  have hzC (z : aW) (hz : z ∈ U) :
      Complex.orthonormalBasisOneI.repr.symm z ∈ ball (0 : ℂ) r ∩ {w | 0 < w.im} := by
    refine ⟨?_, ?_⟩
    · simpa only [mem_ball_zero_iff, LinearIsometryEquiv.norm_map] using hz.1
    · change 0 < (Complex.orthonormalBasisOneI.repr.symm z).im
      simpa only [Complex.orthonormalBasisOneI_repr_symm_apply, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
        Complex.ofReal_re, mul_one, zero_mul, add_zero, zero_add] using (show 0 < z 1 from hz.2)
  refine ⟨gE, DE, r, hr, hrR, hsource, hHc, hHs, ?_, ?_⟩
  · intro z hz
    have hcont := hHs.contDiffAt (hU.mem_nhds hz)
    have hcont' : ContDiffAt ℝ ∞ H
        (Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm z)) := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using hcont
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      t2D DE hcont' (hh _ (hzC z hz))
  · intro z hz
    obtain ⟨a, ha⟩ := hc _ (hzC z hz)
    have hdiff : DifferentiableAt ℝ H
        (Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm z)) := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        (hHs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hh := t2E gE hdiff ha
    let x := Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm z)
    let v := fun w => fderiv ℝ H w (EuclideanSpace.basisFun (Fin 2) ℝ 0)
    let w := fun y => fderiv ℝ H y (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    change gE.jd (H x) (v x) (v x) =
        gE.jd (H x) (w x) (w x) ∧
      gE.jd (H x) (v x) (w x) = 0 at hh
    change gE.jd (H z) (v z) (v z) =
        gE.jd (H z) (w z) (w z) ∧
      gE.jd (H z) (v z) (w z) = 0
    simpa only [x, LinearIsometryEquiv.apply_symm_apply] using hh
end PoincareMT.avb
end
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
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem yNF
    (hC : kD.{u})
    {S : aew.{u}} {T aHx : ℝ}
    {epsilon C kappa r0 mu : ℝ}
    (H : bf6 S epsilon C kappa r0 mu)
    (G : ab9 S (Ioc (-T) 0))
    (hT : 0 < T) (bQj : T < aHx)
    (aJO : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      Nonempty (bAW S k A aHx kappa r0))
    (hscalar : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ioc (-T) 0, ∀ x,
      (G.limit.flow.connection s).aF x ≤ B) :
    ∃ delta : ℝ, 0 < delta ∧ T + delta < aHx ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
        ∀ᶠ k : ℕ in atTop,
          Nonempty (iDg
            (bGt S G.subsequence G.ahP)
            k A (T + delta) B eta kappa r0) := by
  obtain ⟨D, hD, hprefix⟩ := yNG
    G hT bQj aJO hscalar
  let H' := gLz H G.subsequence G.ahP
  let delta := min (T / 4)
    (min ((aHx - T) / 4) (1 / (32 * H'.awW * D)))
  have hdelta : 0 < delta := by
    apply lt_min (div_pos hT (by norm_num))
    apply lt_min (div_pos (sub_pos.mpr bQj) (by norm_num))
    apply one_div_pos.mpr
    have aNG : 0 < D := by linarith
    positivity [H'.bGd]
  have adr : T + delta < aHx := by
    have hle : delta ≤ (aHx - T) / 4 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  refine ⟨delta, hdelta, adr, 26 * D, by linarith, ?_⟩
  intro A hA eta jh
  obtain ⟨_hdelta, c7m, acg⟩ :=
    p8q hC H'
      A T aHx D hA hT bQj hD (hprefix A hA)
  filter_upwards [acg eta jh] with k hk
  obtain ⟨e, acn, aDz⟩ := hk
  exact ⟨mf7 e c7m
    (fun s hs x _hx => acn s hs x)
    (fun s hs x _hx => aDz s hs x)⟩
theorem yNH
    (P : b6R.{u})
    {S : aew.{u}} {T : ℝ} {T0 : ℝ≥0∞}
    {epsilon C kappa r0 mu : ℝ}
    (H : cS5 S epsilon C kappa r0 mu T0)
    (hbound : bDu S)
    (G : ab9 S (Ioc (-T) 0))
    (hT : 0 < T) (b9P : ENNReal.ofReal T < T0)
    (hscalar : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ioc (-T) 0, ∀ x,
      (G.limit.flow.connection s).aF x ≤ B) :
    ∃ T' : ℝ, T < T' ∧ ENNReal.ofReal T' < T0 ∧
      Nonempty (ab9 S (Ioc (-T') 0)) := by
  obtain ⟨aHx, _hTplusNonneg, bQj, eW1⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp b9P
  have cvz : 0 < aHx := ENNReal.ofReal_pos.mp (lt_of_le_of_lt
    (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal T) bQj)
  have eW2 : T < aHx := (ENNReal.ofReal_lt_ofReal_iff cvz).mp bQj
  obtain ⟨delta, hdelta, adr, B, hB, acg⟩ :=
    yNF P.m04
      H.tobf6 G hT eW2
      (H.aHW aHx (hT.trans eW2) eW1) hscalar
  let S' := bGt S G.subsequence G.ahP
  let H' := gLz H.tobf6
    G.subsequence G.ahP
  obtain ⟨rho, v, jD, hv, z9⟩ :=
    gLB P.m04 H'
      (j0Q hbound G.subsequence G.ahP)
  have hT' : 0 < T + delta := add_pos hT hdelta
  have aAA : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < ENNReal.ofReal (T + delta) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
        ∀ᶠ k : ℕ in atTop, Nonempty (aJN S' k A t B eta) := by
    intro t _ht ht
    have ht' : t < T + delta := (ENNReal.ofReal_lt_ofReal_iff hT').mp ht
    have hI : Icc (-t) 0 ⊆ Icc (-(T + delta)) 0 :=
      Icc_subset_Icc (neg_le_neg ht'.le) le_rfl
    refine ⟨B, hB, ?_⟩
    intro A hA eta jh
    filter_upwards [acg A hA eta jh] with k hk
    obtain ⟨E⟩ := hk
    exact ⟨{
      embedding := Cylinder.restrict E.toaJN.embedding hI Subset.rfl
      aL2 := fun hs x hx => E.aL2 (hI hs) x hx
      apC := fun s hs x hx => E.apC s (hI hs) x hx
      bA1 := fun s hs x hx =>
        E.bA1 s (hI hs) x hx }⟩
  obtain ⟨G'⟩ := iDf
    P.m04.local_derivative_estimates_small j0F.{0, 0}
    j0G.{0} j0H.{0, 0, 0, 0, 0}
    S' (ENNReal.ofReal_pos.mpr hT') jD hv H'.bXL aAA z9
  refine ⟨T + delta, by linarith,
    (ENNReal.ofReal_le_ofReal adr.le).trans_lt eW1, ?_⟩
  exact ⟨iDe (gLC hT' ▸ G')⟩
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
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
private theorem yOg
    {Q t U T s : ℝ} (hQ : 0 ≤ Q) (ht : 0 ≤ t)
    (htU : t < U) (hUT : U ≤ T) (hs : -t ≤ s) :
    Q * T / (s + T) ≤ Q * U / (U - t) := by
  have hU : 0 < U := ht.trans_lt htU
  have hden : 0 < s + T := by linarith
  apply (div_le_div_iff₀ hden (sub_pos.mpr htU)).mpr
  have fO : 0 ≤ Q * U * (s + t) :=
    mul_nonneg (mul_nonneg hQ hU.le) (by linarith)
  have kJ : 0 ≤ Q * t * (T - U) :=
    mul_nonneg (mul_nonneg hQ ht) (sub_nonneg.mpr hUT)
  nlinarith only [fO, kJ]
theorem yOh
    (P : b6R.{u})
    {S : aew.{u}} {T0 aJH : ℝ≥0∞}
    {epsilon C kappa r0 mu : ℝ}
    (H : cS5 S epsilon C kappa r0 mu T0)
    (bww : eWV S kappa r0)
    (hbound : bDu S)
    (ab8 : 0 < aJH) (yOi : aJH ≤ T0)
    (eaA : ∀ r : ℝ, 0 < r → ENNReal.ofReal r < aJH →
      ∃ T : ℝ, r < T ∧ ENNReal.ofReal T < aJH ∧
        Nonempty (ab9 S (Ioc (-T) 0))) :
    Nonempty (ab9 S (acV aJH)) := by
  obtain ⟨T, ccm, hT, aV7, _hcompactTime⟩ :=
    mgn ab8
  let Q : ℝ := 9 * bww.apC
  have hQ : 0 ≤ Q := mul_nonneg (by norm_num) bww.mfe
  let cIr (j : ℕ) : ℝ := Q * T (j + 1) / (T (j + 1) - T j)
  let B (j : ℕ) : ℝ := 13 * max 4 (cIr j + 1)
  have hB (j : ℕ) : 0 ≤ B j :=
    mul_nonneg (by norm_num) ((by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _))
  have hprefix : ∀ n : ℕ, ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ j : ℕ, j ≤ n → ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
        ∀ᶠ k : ℕ in atTop,
          Nonempty (aJN S (phi k) A (T j) (B j) eta) := by
    intro n
    obtain ⟨V, hTV, yOj, ⟨G⟩⟩ := eaA (T (n + 1))
      (hT (n + 1)).1 (hT (n + 1)).2
    have hV : 0 < V := (hT (n + 1)).1.trans hTV
    have yOk : ENNReal.ofReal V < T0 := yOj.trans_le yOi
    obtain ⟨aHx, _hTplusNonneg, p8y, eW1⟩ :=
      ENNReal.lt_iff_exists_real_btwn.mp yOk
    have cvz : 0 < aHx := ENNReal.ofReal_pos.mp
      ((ENNReal.ofReal_pos.mpr hV).trans p8y)
    have yOl : V < aHx :=
      (ENNReal.ofReal_lt_ofReal_iff cvz).mp p8y
    have yP : ∀ x, (G.limit.flow.connection 0).aF x ≤ Q :=
      yOm bww G
    refine ⟨G.subsequence, G.ahP, ?_⟩
    intro j hj
    have b53 : T j < T (j + 1) := ccm (Nat.lt_succ_self j)
    have hjV : T (j + 1) ≤ V :=
      (ccm.monotone (Nat.add_le_add_right hj 1)).trans hTV.le
    have hscalar : ∀ s ∈ Icc (-(T j)) 0, ∀ x,
        (G.limit.flow.connection s).aF x ≤ cIr j := by
      intro s hs x
      have hsG : s ∈ Ioc (-V) 0 :=
        ⟨(neg_lt_neg (b53.trans_le hjV)).trans_le hs.1, hs.2⟩
      exact (yOn P.m04 P.m06
        G.limit yP s hsG x).trans
          (yOg hQ (hT j).1.le b53 hjV hs.1)
    exact yOo P.m04
      H.tobf6 G yOl
      (H.aHW aHx cvz eW1) (hT j).1 (b53.trans_le hjV) hscalar
  obtain ⟨rho, v, jD, hv, z9⟩ :=
    gLB P.m04 H.tobf6 hbound
  apply yN7
    P.m04.local_derivative_estimates_small j0F.{0, 0}
    j0G.{0} j0H.{0, 0, 0, 0, 0}
    S ab8 jD hv H.bXL z9 T B hB ?_ hprefix
  intro t _ht bcP
  obtain ⟨j, hj⟩ := (aV7 t bcP).exists
  exact ⟨j, hj.le⟩
theorem yOp
    (P : b6R.{u})
    {S : aew.{u}} {T0 : ℝ≥0∞}
    {epsilon C kappa r0 mu : ℝ}
    (H : cS5 S epsilon C kappa r0 mu T0)
    (bww : eWV S kappa r0)
    (hbound : bDu S)
    (hstep : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T0 →
      ∀ _G : ab9 S (Ioc (-T) 0),
        ∃ T' : ℝ, T < T' ∧ ENNReal.ofReal T' < T0 ∧
          Nonempty (ab9 S (Ioc (-T') 0))) :
    Nonempty (ab9 S (acV T0)) := by
  classical
  apply yOa
    (fun U => Nonempty (ab9 S (acV U)))
  · obtain ⟨T, hT, b9P, hG⟩ :=
      yNK P S
        H.tobf6 hbound bww H.cSP
    refine ⟨ENNReal.ofReal T, ENNReal.ofReal_pos.mpr hT, b9P.le, ?_⟩
    simpa only [gLC hT] using hG
  · intro U hU gLD aV7
    by_cases lDZ : Nonempty (ab9 S (acV U))
    · exact lDZ
    apply yOh
      P H bww hbound hU gLD
    intro r hr hrU
    obtain ⟨V, hrV, hVU, hGV⟩ := aV7 (ENNReal.ofReal r) hrU
    have hVU' : V < U := lt_of_le_of_ne hVU (by
      intro heq
      subst V
      exact lDZ hGV)
    have ecn : V ≠ ⊤ := (hVU'.trans_le le_top).ne
    have bB7 : 0 < V := (ENNReal.ofReal_pos.mpr hr).trans hrV
    have hT : 0 < V.toReal := ENNReal.toReal_pos bB7.ne' ecn
    have hvalue : ENNReal.ofReal V.toReal = V := ENNReal.ofReal_toReal ecn
    refine ⟨V.toReal, ?_, hvalue.trans_lt hVU', ?_⟩
    · exact (ENNReal.ofReal_lt_ofReal_iff hT).mp (hrV.trans_eq hvalue.symm)
    · have hdomain : acV V = Ioc (-V.toReal) 0 :=
        (congrArg acV hvalue.symm).trans
          (gLC hT)
      exact hdomain ▸ hGV
  · intro U hU gLD hGU
    have jHc : U ≠ ⊤ := (gLD.trans_le le_top).ne
    have hT : 0 < U.toReal := ENNReal.toReal_pos hU.ne' jHc
    have hvalue : ENNReal.ofReal U.toReal = U := ENNReal.ofReal_toReal jHc
    have hG : Nonempty (ab9 S (Ioc (-U.toReal) 0)) := by
      have hdomain : acV U = Ioc (-U.toReal) 0 :=
        (congrArg acV hvalue.symm).trans
          (gLC hT)
      exact hdomain ▸ hGU
    obtain ⟨G⟩ := hG
    obtain ⟨T', hTT', yOq, hG'⟩ :=
      hstep U.toReal hT (hvalue.trans_lt gLD) G
    have hT' : 0 < T' := hT.trans hTT'
    refine ⟨ENNReal.ofReal T', ?_, yOq.le, ?_⟩
    · exact hvalue.symm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hT').mpr hTT')
    · simpa only [gLC hT'] using hG'
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a0P
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
theorem wbL
    (P : aXn.{u}) :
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
              (∀ k, ¬ cbF (S.term k).flow epsilon C (S.term k).base) →
              ∃ G : aFe S,
                bdZ G ∧
                ¬ Qj (univ : Set G.limit.carrier.carrier) ∧
                aRm G.limit.flow ∧
                (¬ ∃ N : amh G.limit.flow 0 epsilon,
                  N.center = G.limit.base) ∧
                ¬ eSn G.limit.flow epsilon C₀ G.limit.base := by
  obtain ⟨l8, aIk, cQ, aeF⟩ :=
    aqw.wbM P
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
  · rintro ⟨delta, _, hdelta, A, clY, cSv, hbase, ad6⟩
    obtain ⟨e, he, nT, hconv⟩ := L.cmU.dTg
    have inE : A.epsilon ≤ l8 := clY ▸ hepsilon
    obtain ⟨k, B, inF, hBC, _, lP, _, _, _, _, gC8⟩ :=
      (inC hconv (fun k t ht x hx => nT k t 0 x ht le_rfl hx)
        A inE cSv delta (clY ▸ hdelta)
        (fun x hx => ad6 x hx.2)).exists
    apply cSu (L.convergence.subsequence k)
    refine ⟨B, inF.trans clY, hBC.le, ?_, ?_⟩
    · rw [lP]
      exact ⟨L.convergence.limit.base, hbase, congrArg Prod.snd (he k).2⟩
    · intro x hx hxc
      exact clY ▸ gC8 x ⟨hx, hxc⟩
end PoincareMT.a0P
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal Topology
namespace PoincareMT.nF
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
theorem u9f
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M) (p q : U)
    {r : ℝ} (hball : g.ball (p : M) r ⊆ (U : Set M))
    (hq : g.edist (p : M) (q : M) < ENNReal.ofReal r) :
    (ag0 g U).edist p q = g.edist (p : M) (q : M) := by
  apply le_antisymm
  · by_contra hnot
    have hlt : g.edist (p : M) (q : M) <
        min ((ag0 g U).edist p q) (ENNReal.ofReal r) :=
      lt_min (lt_of_not_ge hnot) hq
    obtain ⟨s, _, hs, dax⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    have cQ : g.ball (p : M) s ⊆ (U : Set M) := by
      intro z hz
      exact hball (hz.trans (lt_of_lt_of_le dax (min_le_right _ _)))
    have bkF : q ∈ (ag0 g U).ball p s := by
      rw [fgC g U p cQ]
      exact hs
    exact (not_lt_of_ge (lt_of_lt_of_le dax (min_le_left _ _)).le) bkF
  · rw [a2Z]
    exact g.bqQ _ _ _
variable [T2Space M]
theorem u9g
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M) (p q : U)
    {r : ℝ} (hp : p ∈ baB (ag0 g U) r)
    (hq : (ag0 g U).edist p q < ENNReal.ofReal r) :
    (ag0 g U).edist p q = g.edist (p : M) (q : M) := by
  apply u9f g U p q
    (jBi g U p hp)
  rw [a2Z] at hq
  exact (g.bqQ _ _ _).trans_lt hq
theorem u8s
    (g : RiemannianMetric 3 M) (U W : TopologicalSpace.Opens M)
    (hWU : (W : Set M) ⊆ (U : Set M)) (p q : W)
    {r : ℝ} (hp : p ∈ baB (ag0 g W) r)
    (hq : (ag0 g W).edist p q < ENNReal.ofReal r) :
    (ag0 g U).edist ⟨p, hWU p.property⟩ ⟨q, hWU q.property⟩ =
      (ag0 g W).edist p q := by
  have heq := u9g g W p q hp hq
  rw [a2Z] at heq
  rw [a2Z, a2Z]
  apply le_antisymm (dnx hWU)
  rw [heq]
  exact g.bqQ _ _ _
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.axp
theorem vbo :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qc (Qb ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      (∀ N ∈ H.vP, N.IsSeparating) →
      ∃ (a b : ℕ → ℤ) (C : ℕ → aaz g H.epsilon),
        a 0 = 0 ∧ b 0 = 0 ∧
        (∀ n, (C n).shape = ae6.finite (a n) (b n)) ∧
        (∀ n, (C n).axq = H.vP) ∧
        Antitone a ∧ Monotone b ∧
        (∀ n, ∀ i ∈ (C n).shape.active,
          (C (n + 1)).b9 i = (C n).b9 i) ∧
        (∀ n, ∀ i ∈ (C n).shape.active, ((C n).b9 i).center ∈ H.X) ∧
        (∀ n, ∀ i ∈ (C n).shape.active, i + 1 ∈ (C n).shape.active →
          closure (((C n).b9 i).region (H.epsilon⁻¹ / 2) H.epsilon⁻¹) ⊆
              ((C n).b9 (i + 1)).carrier ∧
            closure (((C n).b9 (i + 1)).region
                (-H.epsilon⁻¹) (-H.epsilon⁻¹ / 2)) ⊆
              ((C n).b9 i).carrier) ∧
        (∀ n, ∀ i ∈ (C n).shape.active, i + 1 ∈ (C n).shape.active →
          (((C n).b9 (i + 1)).center ∈
                closure (((C n).b9 i).region 0 H.epsilon⁻¹) ∧
              ((C n).b9 (i + 1)).center ∉ ((C n).b9 i).carrier) ∨
            (((C n).b9 i).center ∈
                closure (((C n).b9 (i + 1)).region (-H.epsilon⁻¹) 0) ∧
              ((C n).b9 i).center ∉ ((C n).b9 (i + 1)).carrier)) ∧
        (∀ n, a (n + 1) = a n →
          H.X ∩ closure (((C n).b9 (a n)).region (-H.epsilon⁻¹) 0) ⊆
            ⋃ i ∈ (C (n + 1)).shape.active, ((C (n + 1)).b9 i).carrier) ∧
        (∀ n, b (n + 1) = b n →
          H.X ∩ closure (((C n).b9 (b n)).region 0 H.epsilon⁻¹) ⊆
            ⋃ i ∈ (C (n + 1)).shape.active, ((C (n + 1)).b9 i).carrier) := by
  classical
  obtain ⟨bPd, hB, fCB, aEm⟩ :=
    aaz.vbp.{u}
  obtain ⟨bFO, hF, _, yI⟩ :=
    aaz.oQB.{u}
  refine ⟨min bPd bFO, lt_min hB hF, (min_le_left _ _).trans fCB, ?_⟩
  intro M _ _ _ _ _ _ g H he vbq
  have heB : H.epsilon ≤ bPd := he.trans (min_le_left _ _)
  have heF : H.epsilon ≤ bFO := he.trans (min_le_right _ _)
  let U (C : aaz g H.epsilon) : Set M :=
    ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let Good (a b : ℤ) (C : aaz g H.epsilon) : Prop :=
    C.shape = ae6.finite a b ∧ C.axq = H.vP ∧
      (∀ i ∈ C.shape.active, (C.b9 i).center ∈ H.X) ∧
      (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
        closure ((C.b9 i).region (H.epsilon⁻¹ / 2) H.epsilon⁻¹) ⊆
            (C.b9 (i + 1)).carrier ∧
          closure ((C.b9 (i + 1)).region (-H.epsilon⁻¹) (-H.epsilon⁻¹ / 2)) ⊆
            (C.b9 i).carrier) ∧
      (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
        ((C.b9 (i + 1)).center ∈ closure ((C.b9 i).region 0 H.epsilon⁻¹) ∧
            (C.b9 (i + 1)).center ∉ (C.b9 i).carrier) ∨
          ((C.b9 i).center ∈
              closure ((C.b9 (i + 1)).region (-H.epsilon⁻¹) 0) ∧
            (C.b9 i).center ∉ (C.b9 (i + 1)).carrier))
  have aaD {a b : ℤ} {C : aaz g H.epsilon}
      (adX : Good a b C) (i : ℤ) : i ∈ C.shape.active ↔ a ≤ i ∧ i ≤ b := by
    rw [adX.1]
    rfl
  have hbounds {a b : ℤ} {C : aaz g H.epsilon}
      (adX : Good a b C) : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD adX i).mp hi).1.trans ((aaD adX i).mp hi).2
  have hsep {a b : ℤ} {C : aaz g H.epsilon}
      (adX : Good a b C) : ∀ i ∈ C.shape.active, (C.b9 i).IsSeparating := by
    intro i hi
    obtain ⟨N, hN, aeG⟩ := C.selected i hi
    rw [adX.2.1] at hN
    unfold d9.IsSeparating
    rw [aeG.2.2.1, aeG.2.2.2.2.1]
    exact vbq N hN
  have hunion {C D : aaz g H.epsilon}
      (hinc : C.shape.active ⊆ D.shape.active)
      (alI : ∀ i ∈ C.shape.active, D.b9 i = C.b9 i) : U C ⊆ U D := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, hinc hi, by simpa only [alI i hi] using hx⟩
  have abH (a b : ℤ) (C : aaz g H.epsilon)
      (adX : Good a b C) :
      ∃ (a' : ℤ) (D : aaz g H.epsilon),
        Good a' b D ∧ a' ≤ a ∧
          (∀ i ∈ C.shape.active, D.b9 i = C.b9 i) ∧
          (a' = a → H.X ∩ closure ((C.b9 a).region (-H.epsilon⁻¹) 0) ⊆ U D) := by
    by_cases ePh : ∃ y ∈ H.X,
        y ∈ closure ((C.b9 a).region (-H.epsilon⁻¹) 0) ∧ y ∉ U C
    · obtain ⟨y, hyX, hy, aoF⟩ := ePh
      obtain ⟨N', hN', hNc⟩ := H.bCK y hyX
      obtain ⟨R, D, _, aeG, cRy, bkJ, bS5, fN7⟩ :=
        aEm C adX.1 heB (hsep adX) adX.2.2.2.1 N'
          (by rw [adX.2.1]; exact hN') (H.aR8 N' hN')
          (by simpa only [hNc] using hy) (by simpa only [hNc] using aoF)
      have hab : a ≤ b := hbounds adX
      have ha : a ∈ C.shape.active := (aaD adX a).mpr ⟨le_rfl, hab⟩
      have hRc : R.center = y := aeG.2.2.1.trans hNc
      have cAD : D.b9 (a - 1) = R := by rw [bS5, Function.update_self]
      have bIP (i : ℤ) (hi : i ∈ C.shape.active) : D.b9 i = C.b9 i := by
        have hia := ((aaD adX i).mp hi).1
        have hne : i ≠ a - 1 := by omega
        rw [bS5, Function.update_of_ne hne]
      have lmG : Good (a - 1) b D := by
        refine ⟨cRy, bkJ.trans adX.2.1, ?_, fN7, ?_⟩
        · intro i hi
          rw [cRy] at hi
          change a - 1 ≤ i ∧ i ≤ b at hi
          by_cases hie : i = a - 1
          · simpa only [hie, cAD, hRc] using hyX
          · have hio : i ∈ C.shape.active := (aaD adX i).mpr ⟨by omega, hi.2⟩
            rw [bIP i hio]
            exact adX.2.2.1 i hio
        · intro i hi hi1
          rw [cRy] at hi hi1
          change a - 1 ≤ i ∧ i ≤ b at hi
          change a - 1 ≤ i + 1 ∧ i + 1 ≤ b at hi1
          by_cases hie : i = a - 1
          · rw [hie, show a - 1 + 1 = a by omega, cAD, bIP a ha, hRc]
            exact Or.inr ⟨hy, fun hx => aoF (mem_iUnion₂.mpr ⟨a, ha, hx⟩)⟩
          · have hio : i ∈ C.shape.active := (aaD adX i).mpr ⟨by omega, hi.2⟩
            have aOy : i + 1 ∈ C.shape.active :=
              (aaD adX _).mpr ⟨by omega, hi1.2⟩
            rw [bIP i hio, bIP (i + 1) aOy]
            exact adX.2.2.2.2 i hio aOy
      refine ⟨a - 1, D, lmG, by omega, bIP, ?_⟩
      intro heq
      have hfalse : False := by omega
      exact hfalse.elim
    · refine ⟨a, C, adX, le_rfl, fun _ _ => rfl, ?_⟩
      intro _ x hx
      by_contra hnot
      exact ePh ⟨x, hx.1, hx.2, hnot⟩
  have mo (a b : ℤ) (C : aaz g H.epsilon)
      (adX : Good a b C) :
      ∃ (b' : ℤ) (D : aaz g H.epsilon),
        Good a b' D ∧ b ≤ b' ∧
          (∀ i ∈ C.shape.active, D.b9 i = C.b9 i) ∧
          (b' = b → H.X ∩ closure ((C.b9 b).region 0 H.epsilon⁻¹) ⊆ U D) := by
    by_cases ePh : ∃ y ∈ H.X,
        y ∈ closure ((C.b9 b).region 0 H.epsilon⁻¹) ∧ y ∉ U C
    · obtain ⟨y, hyX, hy, aoF⟩ := ePh
      obtain ⟨N', hN', hNc⟩ := H.bCK y hyX
      obtain ⟨R, D, _, aeG, cRy, bkJ, bS5, fN7⟩ :=
        yI C adX.1 heF (hsep adX) adX.2.2.2.1 N'
          (by rw [adX.2.1]; exact hN') (H.aR8 N' hN')
          (by simpa only [hNc] using hy) (by simpa only [hNc] using aoF)
      have hab : a ≤ b := hbounds adX
      have hb : b ∈ C.shape.active := (aaD adX b).mpr ⟨hab, le_rfl⟩
      have hRc : R.center = y := aeG.2.2.1.trans hNc
      have cAD : D.b9 (b + 1) = R := by rw [bS5, Function.update_self]
      have bIP (i : ℤ) (hi : i ∈ C.shape.active) : D.b9 i = C.b9 i := by
        have hib := ((aaD adX i).mp hi).2
        have hne : i ≠ b + 1 := by omega
        rw [bS5, Function.update_of_ne hne]
      have lmG : Good a (b + 1) D := by
        refine ⟨cRy, bkJ.trans adX.2.1, ?_, fN7, ?_⟩
        · intro i hi
          rw [cRy] at hi
          change a ≤ i ∧ i ≤ b + 1 at hi
          by_cases hie : i = b + 1
          · simpa only [hie, cAD, hRc] using hyX
          · have hio : i ∈ C.shape.active := (aaD adX i).mpr ⟨hi.1, by omega⟩
            rw [bIP i hio]
            exact adX.2.2.1 i hio
        · intro i hi hi1
          rw [cRy] at hi hi1
          change a ≤ i ∧ i ≤ b + 1 at hi
          change a ≤ i + 1 ∧ i + 1 ≤ b + 1 at hi1
          by_cases hie : i = b
          · rw [hie, bIP b hb, cAD, hRc]
            exact Or.inl ⟨hy, fun hx => aoF (mem_iUnion₂.mpr ⟨b, hb, hx⟩)⟩
          · have hio : i ∈ C.shape.active := (aaD adX i).mpr ⟨hi.1, by omega⟩
            have aOy : i + 1 ∈ C.shape.active :=
              (aaD adX _).mpr ⟨hi1.1, by omega⟩
            rw [bIP i hio, bIP (i + 1) aOy]
            exact adX.2.2.2.2 i hio aOy
      refine ⟨b + 1, D, lmG, by omega, bIP, ?_⟩
      intro heq
      have hfalse : False := by omega
      exact hfalse.elim
    · refine ⟨b, C, adX, le_rfl, fun _ _ => rfl, ?_⟩
      intro _ x hx
      by_contra hnot
      exact ePh ⟨x, hx.1, hx.2, hnot⟩
  let State := {s : ℤ × ℤ × aaz g H.epsilon // Good s.1 s.2.1 s.2.2}
  let Step (s t : State) : Prop :=
    t.1.1 ≤ s.1.1 ∧ s.1.2.1 ≤ t.1.2.1 ∧
      (∀ i ∈ s.1.2.2.shape.active, t.1.2.2.b9 i = s.1.2.2.b9 i) ∧
      (t.1.1 = s.1.1 → H.X ∩
        closure ((s.1.2.2.b9 s.1.1).region (-H.epsilon⁻¹) 0) ⊆ U t.1.2.2) ∧
      (t.1.2.1 = s.1.2.1 → H.X ∩
        closure ((s.1.2.2.b9 s.1.2.1).region 0 H.epsilon⁻¹) ⊆ U t.1.2.2)
  have aeV (s : State) : ∃ t : State, Step s t := by
    obtain ⟨a', P, hP, ha', hPC, hneg⟩ := abH s.1.1 s.1.2.1 s.1.2.2 s.2
    obtain ⟨b', D, hD, hb', hDP, hpos⟩ := mo a' s.1.2.1 P hP
    have hCP : s.1.2.2.shape.active ⊆ P.shape.active := by
      intro i hi
      have hii := (aaD s.2 i).mp hi
      exact (aaD hP i).mpr ⟨ha'.trans hii.1, hii.2⟩
    have hPD : P.shape.active ⊆ D.shape.active := by
      intro i hi
      have hii := (aaD hP i).mp hi
      exact (aaD hD i).mpr ⟨hii.1, hii.2.trans hb'⟩
    have hPU : U P ⊆ U D := hunion hPD hDP
    refine ⟨⟨(a', b', D), hD⟩, ha', hb', ?_, ?_, ?_⟩
    · intro i hi
      exact (hDP i (hCP hi)).trans (hPC i hi)
    · intro heq x hx
      exact hPU (hneg heq hx)
    · intro heq x hx
      have hb : s.1.2.1 ∈ s.1.2.2.shape.active :=
        (aaD s.2 _).mpr ⟨hbounds s.2, le_rfl⟩
      apply hpos heq
      simpa only [hPC _ hb] using hx
  obtain ⟨x0, hx0⟩ := H.bho.nonempty
  obtain ⟨N0, hN0, oQC⟩ := H.bCK x0 hx0
  have af9 {i : ℤ} (hi : i ∈ (ae6.finite 0 0).active)
      (hi1 : i + 1 ∈ (ae6.finite 0 0).active) : False := by
    change 0 ≤ i ∧ i ≤ 0 at hi
    change 0 ≤ i + 1 ∧ i + 1 ≤ 0 at hi1
    omega
  let C0 : aaz g H.epsilon := {
    shape := .finite 0 0
    b9 := fun _ => N0
    axq := H.vP
    selected := by
      intro _ _
      refine ⟨N0, hN0, rfl, rfl, rfl, rfl, rfl, 1, Or.inl rfl, ?_⟩
      intro z _
      simp only [one_mul]
    aBj := ⟨0, le_rfl, le_rfl⟩
    aaX := fun _ _ => H.aR8 N0 hN0
    boJ := by
      intro i hi j hj hij
      change 0 ≤ i ∧ i ≤ 0 at hi
      change 0 ≤ j ∧ j ≤ 0 at hj
      omega
    aX5 := fun _ hi hi1 => (af9 hi hi1).elim
    aBY := fun _ hi hi1 => (af9 hi hi1).elim
    aGi := fun _ hi hi1 => (af9 hi hi1).elim
    bcp := by
      intro i hi j hj hij
      change 0 ≤ i ∧ i ≤ 0 at hi
      change 0 ≤ j ∧ j ≤ 0 at hj
      omega
    bkI := fun _ hi hi1 => (af9 hi hi1).elim }
  have hC0 : Good 0 0 C0 := by
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · intro i _
      change N0.center ∈ H.X
      simpa only [oQC] using hx0
    · intro _ hi hi1
      exact (af9 hi hi1).elim
    · intro _ hi hi1
      exact (af9 hi hi1).elim
  let seed : State := ⟨(0, 0, C0), hC0⟩
  choose step hstep using aeV
  let S : ℕ → State := fun n => step^[n] seed
  have hsucc (n : ℕ) : S (n + 1) = step (S n) :=
    Function.iterate_succ_apply' step n seed
  have hS (n : ℕ) : Step (S n) (S (n + 1)) := by
    rw [hsucc]
    exact hstep (S n)
  refine ⟨fun n => (S n).1.1, fun n => (S n).1.2.1, fun n => (S n).1.2.2,
    rfl, rfl, fun n => (S n).2.1, fun n => (S n).2.2.1,
    antitone_nat_of_succ_le (fun n => (hS n).1),
    monotone_nat_of_le_succ (fun n => (hS n).2.1),
    fun n => (hS n).2.2.1, fun n => (S n).2.2.2.1,
    fun n => (S n).2.2.2.2.1, fun n => (S n).2.2.2.2.2,
    fun n => (hS n).2.2.2.1, fun n => (hS n).2.2.2.2⟩
end PoincareMT.axp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qa M] [T2Space M]
  [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
theorem vlX
    (g : RiemannianMetric 3 M) (T : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens T) (z : T) (x : V)
    {R : Set M} {γ : ℝ → M} {c v delta e L : ℝ}
    (hTR : (T : Set M) ⊆ R)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1))
    (hγR : MapsTo γ (Icc (0 : ℝ) 1) R)
    (hfinite : g.pathELength γ 0 1 ≠ ⊤)
    (hmin : g.pathELength γ 0 1 = adk g R (γ 0) (γ 1))
    (hzero : γ 0 ∉ (T : Set M)) (hone : γ 1 ∉ (T : Set M))
    (hc : c ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hbase : γ c = (z : M)) (hvT : γ v ∈ (T : Set M))
    (jDk : MapsTo γ (Icc (min c v) (max c v)) (T : Set M))
    (l7 : x ∈ baB (ag0 (ag0 g T) V) delta)
    (he : 0 ≤ e) (hL : 0 < L) (aed : e + L < delta)
    (dRF : (ag0 g T).edist (x : T) ⟨γ v, hvT⟩ ≤
      ENNReal.ofReal e) :
    ∃ y : V,
      (ag0 g T).edist z (x : T) + ENNReal.ofReal L ≤
        (ag0 g T).edist z (y : T) + ENNReal.ofReal e := by
  let : Bundle.RiemannianBundle (Ql (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Ql (𝓡 3) : T → Type _) :=
    ⟨(ag0 g T).toRiemannianMetric⟩
  let q : T := ⟨γ v, hvT⟩
  have himage := u9o g T V x l7
  have w7 : g.ball ((x : T) : M) delta ⊆ (T : Set M) := by
    intro p hp
    rw [← himage] at hp
    obtain ⟨y, _, rfl⟩ := hp
    exact (y : T).property
  have hstart : g.edist ((x : T) : M) (γ v) ≤ ENNReal.ofReal e := by
    have hle := RiemannianMetric.bqQ g (T : Set M)
      ((x : T) : M) (γ v)
    rw [← a2Z g T (x : T) q] at hle
    exact hle.trans dRF
  have jDX (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
      (abf : MapsTo γ (Icc a b) (T : Set M)) :
      g.pathELength γ a b = adk g (T : Set M) (γ a) (γ b) := by
    have hrY := etC g ha hab hb
      hγ hγR hfinite hmin
    apply le_antisymm
    · rw [hrY]
      exact dnx (g := g) hTR
    · exact bIS g hab
        (hγ.mono (Icc_subset_Icc ha hb)) abf
  have hcomm (p q : T) : (ag0 g T).edist p q =
      (ag0 g T).edist q p := Manifold.riemannianEDist_comm
  have adp : (ag0 g T).edist z (x : T) ≤
      (ag0 g T).edist z q + ENNReal.ofReal e := by
    calc
      _ ≤ (ag0 g T).edist z q +
          (ag0 g T).edist q (x : T) :=
        Manifold.riemannianEDist_triangle
      _ ≤ _ := add_le_add (le_refl _) (by
        simpa only [hcomm q (x : T), q] using dRF)
  have bsp (y : V)
      (ads : (ag0 g T).edist z q + ENNReal.ofReal L =
        (ag0 g T).edist z (y : T)) :
      (ag0 g T).edist z (x : T) + ENNReal.ofReal L ≤
        (ag0 g T).edist z (y : T) + ENNReal.ofReal e := by
    calc
      _ ≤ ((ag0 g T).edist z q + ENNReal.ofReal e) +
          ENNReal.ofReal L := add_le_add adp (le_refl _)
      _ = ((ag0 g T).edist z q + ENNReal.ofReal L) +
          ENNReal.ofReal e := by ac_rfl
      _ = _ := by rw [ads]
  by_cases hcv : c ≤ v
  · have hv1 : v < 1 := lt_of_le_of_ne hv.2 (by
      intro h
      exact hone (h ▸ hvT))
    obtain ⟨b, hb, uj, hball⟩ := vdZ g hv1
      (hγ.mono (Icc_subset_Icc hv.1 le_rfl)) he hL aed hstart hone w7
    have azk := hball (right_mem_Icc.mpr hb.1.le)
    rw [← himage] at azk
    obtain ⟨y, _, hy⟩ := azk
    change ((y : T) : M) = γ b at hy
    have hprefix : MapsTo γ (Icc c v) (T : Set M) := by
      simpa only [min_eq_left hcv, max_eq_right hcv] using jDk
    have oL : MapsTo γ (Icc c b) (T : Set M) := by
      intro t ht
      by_cases htv : t ≤ v
      · exact hprefix ⟨ht.1, htv⟩
      · exact w7 (hball ⟨(lt_of_not_ge htv).le, ht.2⟩)
    have lrD : (ag0 g T).edist z q = g.pathELength γ c v := by
      rw [a2Z]
      change adk g (T : Set M) (z : M) (γ v) = _
      rw [← hbase]
      exact (jDX c v hc.1 hcv hv.2 hprefix).symm
    have vqE : (ag0 g T).edist z (y : T) =
        g.pathELength γ c b := by
      rw [a2Z]
      rw [← hbase, hy]
      exact (jDX c b hc.1 (hcv.trans hb.1.le) hb.2.le oL).symm
    refine ⟨y, bsp y ?_⟩
    rw [lrD, vqE, ← uj]
    exact Manifold.pathELength_add hcv hb.1.le
  · have hvc : v ≤ c := (lt_of_not_ge hcv).le
    have hv0 : 0 < v := lt_of_le_of_ne hv.1 (by
      intro h
      exact hzero (h ▸ hvT))
    obtain ⟨a, ha, uj, hball⟩ := vd0 g hv0
      (hγ.mono (Icc_subset_Icc le_rfl hv.2)) he hL aed hstart hzero w7
    have azk := hball (left_mem_Icc.mpr ha.2.le)
    rw [← himage] at azk
    obtain ⟨y, _, hy⟩ := azk
    change ((y : T) : M) = γ a at hy
    have hprefix : MapsTo γ (Icc v c) (T : Set M) := by
      simpa only [min_eq_right hvc, max_eq_left hvc] using jDk
    have oL : MapsTo γ (Icc a c) (T : Set M) := by
      intro t ht
      by_cases hvt : v ≤ t
      · exact hprefix ⟨hvt, ht.2⟩
      · exact w7 (hball ⟨ht.1, (lt_of_not_ge hvt).le⟩)
    have lrD : (ag0 g T).edist z q = g.pathELength γ v c := by
      rw [hcomm z q, a2Z]
      change adk g (T : Set M) (γ v) (z : M) = _
      rw [← hbase]
      exact (jDX v c hv.1 hvc hc.2 hprefix).symm
    have vqF : (ag0 g T).edist z (y : T) =
        g.pathELength γ a c := by
      rw [hcomm z (y : T), a2Z]
      rw [← hbase, hy]
      exact (jDX a c ha.1.le (ha.2.le.trans hvc) hc.2 oL).symm
    refine ⟨y, bsp y ?_⟩
    rw [lrD, vqF, ← uj, add_comm]
    exact Manifold.pathELength_add ha.2.le hvc
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
def etW : List (d9 g) → Opens M
  | [] => ⊥
  | N :: xs => N.aeb ⊔ etW xs
@[simp] theorem vsm : etW ([] : List (d9 g)) = ⊥ := rfl
@[simp] theorem oWk (N : d9 g) (xs : List (d9 g)) :
    etW (N :: xs) = N.aeb ⊔ etW xs := rfl
theorem vsi (xs : List (d9 g)) :
    (etW xs : Set M) = ⋃ N ∈ xs, N.carrier := by
  induction xs with
  | nil => simp
  | cons N xs ih =>
    rw [oWk]
    ext x
    simp only [Opens.coe_sup, mem_union, ih, mem_iUnion, List.mem_cons]
    aesop
theorem vsn :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A : d9 g) (xs : List (d9 g)),
        (∀ N ∈ A :: xs, N.epsilon ≤ ε₀) →
        ∀ b ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹, b < -A.epsilon⁻¹ / 2 →
        ∀ (U : Opens M) (L K S : Set M), A.carrier ⊆ U →
        ∀ (F : Qk CylModel (𝓡 3) e8 U ∞)
          (T : Qk CylModel (𝓡 3) e8 A.aeb ∞),
        (∀ p : e8, 0 < p.2 → (F p : M) = T p) →
        (∀ p : e8, b < (A.dD (T p)).2 ↔ 0 < p.2) →
        Qj K →
        frontier K ⊆ S ∪ range (fun q : aZ => A.cO (q, b)) →
        (U : Set M) = (L ∪ K) ∪ A.region b A.epsilon⁻¹ →
        Disjoint (A.region b A.epsilon⁻¹) K →
        ∀ r : ℝ, 0 < r →
        (∀ q t, t ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
          b - r < t → t ≤ b → A.cO (q, t) ∈ K) →
        List.IsChain (fun A B : d9 g =>
          (B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier) ∧
          A.carrier ∩ B.carrier ⊆
            A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
              B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2)) (A :: xs) →
        (∀ B ∈ xs, Disjoint B.carrier S ∧ Disjoint B.carrier L) →
        ∃ (N : d9 g) (c : ℝ)
          (D : Qk CylModel (𝓡 3)
            e8 ↥(U ⊔ etW xs) ∞)
          (T' : Qk CylModel (𝓡 3) e8 N.aeb ∞),
          N ∈ A :: xs ∧ c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
          (∀ p : e8, 0 < p.2 → (D p : M) = T' p) ∧
          (∀ p : e8, c < (N.dD (T' p)).2 ↔ 0 < p.2) ∧
          N = (A :: xs).getLast (by simp) ∧
          (xs ≠ [] → Disjoint (U : Set M) (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) := by
  obtain ⟨ε₀, hε₀, bvP, hstep⟩ := vsf.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g A xs cQ b hb hbq U L K S hAU F T cgF aX6
    hK cW hdecomp j4 r hr ad6 hchain kO
  induction xs generalizing A b U K r with
  | nil =>
    have hU : U = U ⊔ etW (g := g) [] := by rw [vsm, sup_bot_eq]
    have hout : ∃ (N : d9 g) (c : ℝ)
        (D : Qk CylModel (𝓡 3) e8 U ∞)
        (T' : Qk CylModel (𝓡 3) e8 N.aeb ∞),
        N ∈ [A] ∧ c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
        (∀ p : e8, 0 < p.2 → (D p : M) = T' p) ∧
        (∀ p : e8, c < (N.dD (T' p)).2 ↔ 0 < p.2) ∧
        N = [A].getLast (by simp) ∧
        (([] : List (d9 g)) ≠ [] →
          Disjoint (U : Set M) (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) :=
      ⟨A, b, F, T, by simp, hb, cgF, aX6, rfl, by simp⟩
    exact hU ▸ hout
  | cons B xs ih =>
    obtain ⟨hAB, hrest⟩ := List.isChain_cons_cons.mp hchain
    let s := -(3 / 4 : ℝ) * B.epsilon⁻¹
    have hi := inv_pos.mpr B.epsilon_pos
    have hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
      dsimp [s]
      constructor <;> linarith
    have hsq : s < -B.epsilon⁻¹ / 2 := by dsimp [s]; linarith
    obtain ⟨D, T', K', r', _, hr', hK', arA, dbB, bp0, cgE,
      bMb, igX, _, _, dbC⟩ :=
      hstep A B (cQ A (by simp)) (cQ B (by simp)) hAB.1 hAB.2 b s hb hs hbq hsq
        U L K S hAU F T cgF aX6 hK cW hdecomp
        (kO B (by simp)).1 (kO B (by simp)).2 j4 r hr ad6
    obtain ⟨N, c, D', T'', hN, hc, igY, igZ, hlast, bfI⟩ :=
      ih B (fun N hN => cQ N (List.mem_cons_of_mem A hN))
      s hs hsq (U ⊔ B.aeb) K' subset_union_right D T' bMb igX
      hK' arA dbB bp0 r' hr' cgE hrest
      (fun N hN => kO N (List.mem_cons_of_mem B hN))
    rw [oWk, ← sup_assoc]
    refine ⟨N, c, D', T'', List.mem_cons_of_mem A hN, hc, igY, igZ,
      by simpa only [List.getLast_cons_cons] using hlast, ?_⟩
    intro _
    by_cases hxs : xs = []
    · subst xs
      have hNB : N = B := by simpa using hlast
      rw [hNB]
      exact dbC
    · exact (bfI hxs).mono_left subset_union_left
theorem vsh :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A : d9 g) (xs : List (d9 g)),
        (∀ N ∈ A :: xs, N.epsilon ≤ ε₀) →
        ∀ a b : ℝ, a ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
        b ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ → a < b → b < -A.epsilon⁻¹ / 2 →
        List.IsChain (fun A B : d9 g =>
          (B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier) ∧
          A.carrier ∩ B.carrier ⊆
            A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
              B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2)) (A :: xs) →
        (∀ B ∈ xs, Disjoint B.carrier (A.region (-A.epsilon⁻¹) a)) →
        ∃ (D : Qk CylModel (𝓡 3)
          e8 (etW (A :: xs)) ∞)
          (N : d9 g) (c : ℝ), N ∈ A :: xs ∧
          c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
          range (fun q : aZ => (D (q, 0) : M)) =
            range (fun q : aZ => N.cO (q, c)) ∧
          N = (A :: xs).getLast (by simp) ∧
          (xs ≠ [] → Disjoint A.carrier (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) := by
  obtain ⟨ε₀, hε₀, bvP, bLA⟩ := vsn.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g A xs cQ a b ha hb hab hbq hchain kO
  let K := A.cIx (fun _ => a) (fun _ => b)
  let L := A.region (-A.epsilon⁻¹) a
  let S := range (fun q : aZ => A.cO (q, a))
  have hK : Qj K := A.lr4 (fun _ => a) (fun _ => b)
    continuous_const continuous_const (fun _ => ha) (fun _ => hb) (fun _ => hab)
  have cW : frontier K ⊆ S ∪ range (fun q : aZ => A.cO (q, b)) :=
    A.oWf (fun _ => a) (fun _ => b)
      continuous_const continuous_const (fun _ => ha) (fun _ => hb) (fun _ => hab)
  have hdecomp : A.carrier = (L ∪ K) ∪ A.region b A.epsilon⁻¹ := by
    ext x
    constructor
    · intro hx
      have ht := (A.aa3 x hx).2
      by_cases nW : (A.dD x).2 < a
      · exact Or.inl (Or.inl ⟨hx, ht.1, nW⟩)
      by_cases tW : b < (A.dD x).2
      · exact Or.inr ⟨hx, tW, ht.2⟩
      exact Or.inl (Or.inr ⟨hx, le_of_not_gt nW, le_of_not_gt tW⟩)
    · rintro ((hx | hx) | hx) <;> exact hx.1
  have j4 : Disjoint (A.region b A.epsilon⁻¹) K := by
    apply disjoint_left.mpr
    exact fun x hx hk => not_lt_of_ge hk.2.2 hx.2.1
  have ad6 (q : aZ) (t : ℝ) (ht : t ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
      (nW : b - (b - a) < t) (tW : t ≤ b) : A.cO (q, t) ∈ K :=
    (A.oWg (fun _ => a) (fun _ => b) ht).mpr
      ⟨by linarith, tW⟩
  obtain ⟨_, T, _, _, _, aX6⟩ := A.dRT (fun _ => b)
    contMDiff_const (fun _ => hb)
  have aIi (p : e8) : b < (A.dD (T p)).2 ↔ 0 < p.2 := by
    simpa only [not_le] using not_congr (aX6 p)
  have dmP : ∀ B ∈ xs, Disjoint B.carrier S ∧ Disjoint B.carrier L := by
    intro B hB
    refine ⟨((kO B hB).closure_right B.rO).mono_right ?_, kO B hB⟩
    rintro x ⟨q, rfl⟩
    have h := A.igx (fun _ => a) (fun _ => ha) q
    have hEq : A.avK (fun _ => a) = A.region (-A.epsilon⁻¹) a := by
      ext x
      exact ⟨fun hx => ⟨hx.1, (A.aa3 x hx.1).2.1, hx.2⟩,
        fun hx => ⟨hx.1, hx.2.2⟩⟩
    rwa [hEq] at h
  obtain ⟨N, c, D, T', hN, hc, bMb, ig0, hlast, bfI⟩ :=
    bLA A xs cQ b hb hbq A.aeb L K S subset_rfl T T
    (fun _ _ => rfl) aIi hK cW hdecomp j4 (b - a) (sub_pos.mpr hab)
      ad6 hchain dmP
  exact ⟨D, N, c, hN, hc, N.ig1 _ c hc D T' bMb ig0,
    hlast, bfI⟩
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
theorem vrE :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → ∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active,
          at2 (C.aeA : Set M)
            (C.b9 i).lK (C.b9 j).lK := by
  obtain ⟨ε₀, hε₀, cQ, hpair⟩ := d9.vrF.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε
  have hsub (i : ℤ) (hi : i ∈ C.shape.active) :
      (C.b9 i).carrier ⊆ (C.aeA : Set M) :=
    fun x hx => mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
  have hadj (i : ℤ) (hi : i ∈ C.shape.active) (hi' : i + 1 ∈ C.shape.active) :
      at2 (C.aeA : Set M)
        (C.b9 i).lK (C.b9 (i + 1)).lK := by
    have he := C.aaX i hi
    have he' := C.aaX (i + 1) hi'
    obtain ⟨_, hleft, hright⟩ := hpair (C.b9 i) (C.b9 (i + 1))
      (he.symm ▸ hε) (he'.symm ▸ hε)
      (by simpa only [he'] using (C.aBY i hi hi').2)
      (by simpa only [he, he'] using C.aGi i hi hi')
    exact (hleft.trans hright.symm).ePZ (union_subset (hsub i hi) (hsub (i + 1) hi'))
  have hle (i j : ℤ) (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active) (hij : i ≤ j) :
      at2 (C.aeA : Set M)
        (C.b9 i).lK (C.b9 j).lK := by
    have hn : ∀ n : ℕ, i + (n : ℤ) ∈ C.shape.active →
        at2 (C.aeA : Set M)
          (C.b9 i).lK (C.b9 (i + (n : ℤ))).lK := by
      intro n
      induction n with
      | zero =>
        intro _
        simpa using ((C.b9 i).oV9).ePZ (hsub i hi)
      | succ n ih =>
        intro hn
        have hmid : i + (n : ℤ) ∈ C.shape.active :=
          C.shape.cIw.out hi hn ⟨by omega, by omega⟩
        have hnext : i + (n : ℤ) + 1 ∈ C.shape.active := by simpa [add_assoc] using hn
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
          (ih hmid).trans (hadj (i + (n : ℤ)) hmid hnext)
    have heq : i + ((j - i).toNat : ℤ) = j := by omega
    simpa only [heq] using hn (j - i).toNat (heq.symm ▸ hj)
  intro i hi j hj
  obtain hij | hji := le_total i j
  · exact hle i j hi hj hij
  · exact (hle j i hj hi hji).symm
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qa M] [T2Space M]
  [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private theorem vvy (W : d9 g)
    {r : ℝ} (hr : 0 < r) (hrA : r < W.epsilon⁻¹)
    {γ : ℝ → M} {a b t : ℝ} (hat : a < t) (htb : t < b)
    (hγ : Qi γ (Icc a b)) (hcenter : γ t = W.center)
    (dbx : γ a ∉ W.carrier) (bLM : γ b ∉ W.carrier) :
    ∃ c ∈ Ioo a t, ∃ d ∈ Ioo t b, MapsTo γ (Icc c d) W.carrier ∧
      |(W.dD (γ c)).2| = r ∧
      |(W.dD (γ d)).2| = r := by
  have dod : γ t ∈ W.lK := by
    rw [hcenter]
    exact W.aay
  have aBR : (W.dD (γ t)).2 = 0 :=
    (W.bqW
      (W.abQ dod)).mp dod
  obtain ⟨d, htd, hdb, hdW, fPJ⟩ := W.gzs hr hrA
    htb.le (hγ.mono (Icc_subset_Icc hat.le le_rfl)) dod
    (fun h => bLM h.1)
  have d8S : d < b := lt_of_le_of_ne hdb (by
    intro heq
    subst d
    exact bLM (hdW (right_mem_Icc.mpr htd.le)))
  let η : ℝ → M := fun s => γ (-s)
  have hneg : MapsTo (fun s : ℝ => -s) (Icc (-t) (-a)) (Icc a b) := by
    intro s hs
    constructor <;> linarith only [hs.1, hs.2, htb]
  have hη : Qi η (Icc (-t) (-a)) :=
    hγ.comp (show Continuous (fun s : ℝ => -s) from continuous_neg).continuousOn hneg
  have ihK : η (-t) ∈ W.lK := by
    simpa only [η, neg_neg] using dod
  have ls9 : η (-a) ∉ W.region (-r) r := by
    intro h
    apply dbx
    simpa only [η, neg_neg] using h.1
  obtain ⟨e, hte, hea, heW, dLY⟩ := W.gzs hr hrA
    (neg_le_neg hat.le) hη ihK ls9
  have hac : a ≤ -e := by linarith only [hea]
  have hct : -e < t := by linarith only [hte]
  have hleft : MapsTo γ (Icc (-e) t) W.carrier := by
    intro s hs
    have hs' : -s ∈ Icc (-t) e := ⟨neg_le_neg hs.2, by linarith only [hs.1]⟩
    simpa only [η, neg_neg] using heW hs'
  have cAX : a < -e := lt_of_le_of_ne hac (by
    intro heq
    apply dbx
    rw [heq]
    exact hleft (left_mem_Icc.mpr hct.le))
  refine ⟨-e, ⟨cAX, hct⟩, d, ⟨htd, d8S⟩, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hst : s ≤ t
    · exact hleft ⟨hs.1, hst⟩
    · exact hdW ⟨(lt_of_not_ge hst).le, hs.2⟩
  · simpa only [η, neg_neg, aBR, sub_zero] using dLY
  · simpa only [aBR, sub_zero] using fPJ
variable [Qe M] [Qh M] [T3Space M]
theorem vvz (W : d9 g)
    (hε : W.epsilon ≤ 1 / 1000) {U : Set M} (hWU : W.carrier ⊆ U)
    {γ : ℝ → M} {a b t : ℝ} (hat : a < t) (htb : t < b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hmin : g.pathELength γ a b = adk g U (γ a) (γ b))
    (hcenter : γ t = W.center)
    (dbx : γ a ∉ W.carrier) (bLM : γ b ∉ W.carrier) :
    ∃ c ∈ Ioo a t, ∃ d ∈ Ioo t b, MapsTo γ (Icc c d) W.carrier ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        σ * (W.dD (γ c)).2 = -(9 * W.epsilon⁻¹ / 10) ∧
        σ * (W.dD (γ d)).2 = 9 * W.epsilon⁻¹ / 10 := by
  let : Bundle.RiemannianBundle (Ql (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have agt : 0 < W.epsilon⁻¹ := inv_pos.mpr W.epsilon_pos
  have hA : (1000 : ℝ) ≤ W.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hε agt.le
    rw [mul_inv_cancel₀ W.epsilon_pos.ne'] at h
    linarith only [h]
  have hr : 0 < 9 * W.epsilon⁻¹ / 10 := by positivity
  have hrA : 9 * W.epsilon⁻¹ / 10 < W.epsilon⁻¹ := by linarith only [agt]
  obtain ⟨c, hc, d, hd, cRQ, cxY, cID⟩ :=
    vvy W hr hrA hat htb hγ.continuousOn
      hcenter dbx bLM
  have hfinite : g.pathELength γ a b ≠ ⊤ := by
    rw [jCr g hγ le_rfl
      (hat.trans htb).le le_rfl]
    exact ENNReal.ofReal_ne_top
  have hcd : c < d := hc.2.trans hd.1
  have ai4 := etC g hc.1.le hcd.le hd.2.le
    hγ hγU hfinite hmin
  have hneq : (W.dD (γ c)).2 ≠ (W.dD (γ d)).2 := by
    intro ayt
    have hcW : γ c ∈ W.carrier := cRQ (left_mem_Icc.mpr hcd.le)
    have hdW : γ d ∈ W.carrier := cRQ (right_mem_Icc.mpr hcd.le)
    have j4 := (dnx (g := g) hWU).trans
      (W.cma hcW hdW)
    rw [← ayt, sub_self, abs_zero, zero_add] at j4
    have hroot : Real.sqrt (1 + W.epsilon) ≤ (2 : ℝ) := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · norm_num
      · linarith only [W.aiJ]
    have c09 : Real.sqrt 2 ≤ (2 : ℝ) :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have aaW : Real.sqrt 2 * (Real.pi + 1) ≤ (10 : ℝ) := by
      calc
        _ ≤ 2 * (Real.pi + 1) :=
          mul_le_mul_of_nonneg_right c09 (by positivity)
        _ ≤ 10 := by linarith only [Real.pi_le_four]
    have aB6 : Real.sqrt (1 + W.epsilon) *
        (Real.sqrt 2 * (Real.pi + 1)) ≤ (20 : ℝ) := by
      have h := mul_le_mul hroot aaW
        (by positivity : 0 ≤ Real.sqrt 2 * (Real.pi + 1)) (by norm_num)
      norm_num at h
      exact h
    have abK : W.scale * Real.sqrt (1 + W.epsilon) *
        (Real.sqrt 2 * (Real.pi + 1)) ≤ 20 * W.scale := by
      have h := mul_le_mul_of_nonneg_left aB6 W.iO.le
      nlinarith only [h]
    have tO : adk g U (γ c) (γ d) ≤ ENNReal.ofReal (20 * W.scale) :=
      j4.trans (ENNReal.ofReal_le_ofReal abK)
    have aBR : (W.dD (γ t)).2 = 0 := by
      rw [hcenter]
      exact (W.bqW
        (W.abQ W.aay)).mp W.aay
    have aUe := fhi W hc.2.le
      (hγ.mono (Icc_subset_Icc hc.1.le htb.le))
      (fun s hs => cRQ ⟨hs.1, hs.2.trans hd.1.le⟩)
    rw [aBR, zero_sub, abs_neg, cxY] at aUe
    have atN : ENNReal.ofReal ((W.scale / 2) * (9 * W.epsilon⁻¹ / 10)) ≤
        g.pathELength γ c d :=
      aUe.trans (Manifold.pathELength_mono le_rfl hd.1.le)
    rw [ai4] at atN
    have o8 : 20 * W.scale < (W.scale / 2) * (9 * W.epsilon⁻¹ / 10) := by
      have h : (20 : ℝ) < (1 / 2 : ℝ) * (9 * W.epsilon⁻¹ / 10) := by
        linarith only [hA]
      have hs := mul_lt_mul_of_pos_left h W.iO
      nlinarith only [hs]
    have mo : 0 < (W.scale / 2) * (9 * W.epsilon⁻¹ / 10) :=
      mul_pos (div_pos W.iO (by norm_num)) hr
    exact (not_lt_of_ge (atN.trans tO))
      ((ENNReal.ofReal_lt_ofReal_iff mo).mpr o8)
  refine ⟨c, hc, d, hd, cRQ, ?_⟩
  rcases (abs_eq hr.le).mp cxY with hcpos | a9Y
  · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · simp only [neg_one_mul, hcpos]
    · rcases (abs_eq hr.le).mp cID with akF | cmm
      · exact False.elim (hneq (hcpos.trans akF.symm))
      · simp only [neg_one_mul, cmm, neg_neg]
  · refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · simp only [one_mul, a9Y]
    · rcases (abs_eq hr.le).mp cID with akF | cmm
      · simp only [one_mul, akF]
      · exact False.elim (hneq (a9Y.trans cmm.symm))
theorem vph (W : d9 g)
    (hε : W.epsilon ≤ 1 / 1000) {U : Set M} (hWU : W.carrier ⊆ U)
    {γ : ℝ → M} {a b t : ℝ} (hat : a < t) (htb : t < b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hmin : g.pathELength γ a b = adk g U (γ a) (γ b))
    (hcenter : γ t = W.center)
    (dbx : γ a ∉ W.carrier) (bLM : γ b ∉ W.carrier)
    {f : aZ → ℝ} (hf : Qp (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hfb : ∀ p, |f p| < 7 * W.epsilon⁻¹ / 8) :
    ∃ v ∈ Ioo a b,
      γ v ∈ range (fun p : aZ => W.cO (p, f p)) := by
  obtain ⟨c, hc, d, hd, cRQ, σ, hσ, vvA, lth⟩ :=
    vvz W hε hWU hat htb hγ hγU hmin
      hcenter dbx bLM
  have agt : 0 < W.epsilon⁻¹ := inv_pos.mpr W.epsilon_pos
  have adr : 7 * W.epsilon⁻¹ / 8 < W.epsilon⁻¹ := by linarith only [agt]
  have hdom (p : aZ) : f p ∈ Ioo (-W.epsilon⁻¹) W.epsilon⁻¹ :=
    abs_lt.mp ((hfb p).trans adr)
  have oXe (p : aZ) : |σ * f p| < 7 * W.epsilon⁻¹ / 8 := by
    rcases hσ with rfl | rfl
    · simpa only [one_mul] using hfb p
    · simpa only [neg_one_mul, abs_neg] using hfb p
  have hleft : σ * a1L W f (γ c) < 0 := by
    change σ * ((W.dD (γ c)).2 - f (W.dD (γ c)).1) < 0
    rw [mul_sub, vvA]
    have h := (abs_lt.mp (oXe (W.dD (γ c)).1)).1
    linarith only [h, agt]
  have hright : 0 < σ * a1L W f (γ d) := by
    change 0 < σ * ((W.dD (γ d)).2 - f (W.dD (γ d)).1)
    rw [mul_sub, lth]
    have h := (abs_lt.mp (oXe (W.dD (γ d)).1)).2
    linarith only [h, agt]
  obtain ⟨v, hv, r7⟩ := oW4 W hf hdom
    (hc.2.trans hd.1).le
    (hγ.continuousOn.mono (Icc_subset_Icc hc.1.le hd.2.le)) cRQ hσ hleft hright
  exact ⟨v, ⟨hc.1.trans hv.1, hv.2.trans hd.2⟩, r7⟩
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.nF
variable {M : Type*} [Qa M] [T2Space M]
  [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem vv9 (N : d9 g)
    (V : TopologicalSpace.Opens M) (hSV : N.lK ⊆ (V : Set M))
    {P : Set M} (hPV : P ⊆ (V : Set M))
    (xO : ∀ q ∈ P, connectedComponentIn N.lKᶜ q ⊆ P)
    {q : M} (hq : q ∈ P) {B : ℝ} (hB : 0 < B)
    (hdist : g.edist N.center q < ENNReal.ofReal B) :
    adk g (V : Set M) N.center q ≤
      ENNReal.ofReal ((4 * aJe) * N.scale + B) := by
  let : Bundle.RiemannianBundle (Ql (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have jEy : Qj N.lK := by
    rw [N.amF]
    apply (isCompact_univ.prod isCompact_singleton).image_of_continuousOn
    apply N.acz.continuousOn.mono
    intro z hz
    have hz0 : z.2 = 0 := hz.2
    exact ⟨mem_univ _, hz0 ▸ ⟨neg_lt_zero.mpr hA, hA⟩⟩
  obtain ⟨gamma, h0, h1, kN, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hdist
  obtain ⟨t, ht, htS, aw7⟩ := Poincare.oRG
    jEy.isClosed zero_le_one kN.continuousOn
    (fun _ _ => mem_univ _) (by simpa only [h0] using N.aay)
  have hcompl : (univ : Set M) \ N.lK = N.lKᶜ := by
    ext x
    simp
  have hpost (s : ℝ) (hs : s ∈ Ioc t 1) : gamma s ∈ P := by
    apply xO q hq
    simpa only [hcompl, h1] using aw7 s hs
  have d8U : MapsTo gamma (Icc t 1) (V : Set M) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with heq | hlt
    · subst s
      exact hSV htS
    · exact hPV (hpost s ⟨hlt, hs.2⟩)
  have htail := bIS g ht.2
    (kN.mono (Icc_subset_Icc ht.1 le_rfl)) d8U
  rw [h1] at htail
  have jtF : adk g (V : Set M) (gamma t) q ≤ ENNReal.ofReal B :=
    htail.trans ((Manifold.pathELength_mono ht.1 le_rfl).trans uj.le)
  obtain ⟨alpha, ha0, ha1, aal, a4l, vwb, _, _⟩ :=
    fht N N.aay htS
  have oXl := bIS g zero_le_one aal.contMDiffOn
    (fun s _ => hSV (a4l (mem_univ s)))
  rw [ha0, ha1] at oXl
  have mo : 0 < (4 * aJe) * N.scale :=
    mul_pos (mul_pos (by norm_num) cgh) N.iO
  calc
    adk g (V : Set M) N.center q ≤
        adk g (V : Set M) N.center (gamma t) +
          adk g (V : Set M) (gamma t) q := jDw _
    _ ≤ ENNReal.ofReal ((4 * aJe) * N.scale) +
        ENNReal.ofReal B := add_le_add (oXl.trans vwb.le) jtF
    _ = ENNReal.ofReal ((4 * aJe) * N.scale + B) :=
      (ENNReal.ofReal_add mo.le hB.le).symm
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qa M] [T2Space M]
  [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {U : TopologicalSpace.Opens M}
theorem vkE
    (N : d9 g) (T : ae2 (U : Set M))
    (hNU : N.carrier ⊆ U)
    (bvO : at2 (U : Set M) N.lK T.asu)
    {P : Set M} (hPU : P ⊆ U) (hPo : IsOpen P) (hPc : IsConnected P)
    (c1b : closure P = P ∪ N.lK)
    (habove : N.aOA (fun _ => 0) ⊆ P)
    (hbelow : Disjoint (N.avK (fun _ => 0)) P)
    {a b : ℝ} (ha : -N.epsilon⁻¹ < a) (ha0 : a < 0)
    (hb0 : 0 < b) (hb : b < N.epsilon⁻¹) :
    let W := P ∪ N.region a b
    ∃ A : ae2 (U : Set M),
      A.asu = N.cO '' (univ ×ˢ ({a} : Set ℝ)) ∧
      W = A.tail true (1 / 2) ∧
      ∃ R : ae2 W,
        R.coordinate = (fun z => A.coordinate (z.1, 1 / 2 + (1 - 1 / 2) * z.2)) ∧
        R.inverse =
          (fun x => ((A.inverse x).1, ((A.inverse x).2 - 1 / 2) / (1 - 1 / 2))) := by
  let W := P ∪ N.region a b
  let S := N.cO '' (univ ×ˢ ({a} : Set ℝ))
  obtain ⟨hWo, hWc, _hSW, cW, _hclosure, xO, _hslab⟩ :=
    N.oT4 hPo hPc c1b habove hbelow ha ha0 hb0 hb
  have hWU : W ⊆ (U : Set M) := union_subset hPU (fun _ hx => hNU hx.1)
  have hWS : W ⊆ Sᶜ := by
    intro x hx hxS
    have hf : x ∈ frontier W := cW.symm ▸ hxS
    exact (hWo.frontier_eq ▸ hf).2 hx
  have ihS : S = range (fun q : aZ => N.cO (q, a)) := by
    ext x
    constructor
    · rintro ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
      have hs' : s = a := hs
      exact ⟨q, by rw [hs']⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(q, a), ⟨mem_univ _, rfl⟩, rfl⟩
  have hS : at2 (U : Set M) S T.asu := by
    rw [ihS]
    exact ((gyJ N (fun _ => a) contMDiff_const
      (fun _ => ⟨ha, ha0.trans (hb0.trans hb)⟩)).ePZ hNU).trans bvO
  obtain ⟨A, hAS, hWA⟩ := T.vtl hS hWc
    (fun _ hx => ⟨hWU hx, hWS hx⟩) xO
  refine ⟨A, hAS, hWA, ?_⟩
  have hR := A.oWV (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  rwa [← hWA] at hR
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem vjA
    (N : d9 g) (hε : N.epsilon ≤ 1 / 1000)
    {U : Set M} (hNU : N.carrier ⊆ U)
    {γ : ℝ → M} {a b t₁ tN v : ℝ}
    (ha₁ : a ≤ t₁) (h₁ : t₁ < tN) (hNv : tN < v) (hvb : v ≤ b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hfinite : g.pathELength γ a b ≠ ⊤)
    (hmin : g.pathELength γ a b = adk g U (γ a) (γ b))
    (hcN : γ tN = N.center)
    (hγN : MapsTo γ (Icc tN v) N.carrier)
    (oW : (N.dD (γ v)).2 =
      (509 : ℝ) * N.epsilon⁻¹ / 512)
    (axB : g.pathELength γ t₁ tN =
      ENNReal.ofReal ((0.3 : ℝ) * N.scale * N.epsilon⁻¹)) :
    γ t₁ ∈ N.carrier ∧
      (N.dD (γ t₁)).2 ≤ -(0.292 : ℝ) * N.epsilon⁻¹ := by
  let : Bundle.RiemannianBundle (Ql (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have jg : 0 < N.scale := N.iO
  have agt : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hA : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hε agt.le
    rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at h
    linarith
  have hdist : g.edist N.center (γ t₁) ≤ g.pathELength γ t₁ tN := by
    rw [← hcN]
    change Manifold.riemannianEDist (𝓡 3) (γ tN) (γ t₁) ≤ _
    rw [Manifold.riemannianEDist_comm]
    exact Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc ha₁ (hNv.le.trans hvb))) rfl rfl h₁.le
  rw [axB] at hdist
  have abC := ifO N hε hdist
  have vjB : ENNReal.ofReal ((0.3 : ℝ) * N.scale * N.epsilon⁻¹) =
      adk g U (γ t₁) N.center := by
    calc
      _ = g.pathELength γ t₁ tN := axB.symm
      _ = adk g U (γ t₁) N.center := by
        simpa only [hcN] using etC g
          ha₁ h₁.le (hNv.le.trans hvb) hγ hγU hfinite hmin
  have ju : (0.292 : ℝ) * N.epsilon⁻¹ ≤
      |(N.dD (γ t₁)).2| := by
    apply lpz N hε hA hNU abC.1
    rw [lpA]
    exact vjB.le
  have abH : (N.dD (γ t₁)).2 < 0 := by
    by_contra hnot
    have hpos : 0 ≤ (N.dD (γ t₁)).2 := le_of_not_gt hnot
    have o8 : |(N.dD (γ v)).2 -
        (N.dD (γ t₁)).2| ≤ (509 : ℝ) * N.epsilon⁻¹ / 512 := by
      rw [oW, abs_of_nonneg (by nlinarith only [abC.2.2, agt])]
      linarith only [hpos]
    have j4 : adk g U (γ t₁) (γ v) ≤ ENNReal.ofReal
        (N.scale * Real.sqrt (1 + N.epsilon) *
          (|(N.dD (γ v)).2 - (N.dD (γ t₁)).2| +
            Real.sqrt 2 * (Real.pi + 1))) := by
      apply (dnx (g := g) hNU).trans
      exact N.cma abC.1 (hγN ⟨hNv.le, le_rfl⟩)
    have ePU : Real.sqrt (1 + N.epsilon) ≤ (1.001 : ℝ) := by
      have aek := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by
        linarith [N.epsilon_pos])
      nlinarith only [aek, Real.sqrt_nonneg (1 + N.epsilon), hε]
    have c09 : Real.sqrt 2 ≤ (2 : ℝ) :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have aaW : Real.sqrt 2 * (Real.pi + 1) ≤ (10 : ℝ) := by
      have h := mul_le_mul_of_nonneg_right c09
        (by positivity : 0 ≤ Real.pi + 1)
      nlinarith only [h, Real.pi_le_four]
    have aB6 : Real.sqrt (1 + N.epsilon) *
        (|(N.dD (γ v)).2 - (N.dD (γ t₁)).2| +
          Real.sqrt 2 * (Real.pi + 1)) <
        (0.3 : ℝ) * N.epsilon⁻¹ + (0.999 : ℝ) *
          ((509 : ℝ) * N.epsilon⁻¹ / 512) := by
      calc
        _ ≤ (1.001 : ℝ) * ((509 : ℝ) * N.epsilon⁻¹ / 512 + 10) :=
          mul_le_mul ePU (add_le_add o8 aaW) (by positivity) (by norm_num)
        _ < _ := by linarith only [hA]
    have aed : N.scale * Real.sqrt (1 + N.epsilon) *
        (|(N.dD (γ v)).2 - (N.dD (γ t₁)).2| +
          Real.sqrt 2 * (Real.pi + 1)) <
        (0.3 : ℝ) * N.scale * N.epsilon⁻¹ +
          N.scale * (0.999 : ℝ) * ((509 : ℝ) * N.epsilon⁻¹ / 512) := by
      have h := mul_lt_mul_of_pos_left aB6 jg
      nlinarith only [h]
    have tO : adk g U (γ t₁) (γ v) < ENNReal.ofReal
        ((0.3 : ℝ) * N.scale * N.epsilon⁻¹ +
          N.scale * (0.999 : ℝ) * ((509 : ℝ) * N.epsilon⁻¹ / 512)) :=
      j4.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr aed)
    have ifP : (0.999 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith only [hε]
    have hzero : (N.dD N.center).2 = 0 :=
      (N.bqW
        (N.abQ N.aay)).mp
        N.aay
    have aWY := N.ifQ hNv.le
      (hγ.mono (Icc_subset_Icc (ha₁.trans h₁.le) hvb)) hγN
    rw [hcN, hzero, sub_zero, oW, abs_of_pos (by positivity)] at aWY
    have vjC : ENNReal.ofReal
        (N.scale * (0.999 : ℝ) * ((509 : ℝ) * N.epsilon⁻¹ / 512)) ≤
        g.pathELength γ tN v := by
      apply le_trans (ENNReal.ofReal_le_ofReal ?_) aWY
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ifP jg.le) (by positivity)
    have jC3 : ENNReal.ofReal
        ((0.3 : ℝ) * N.scale * N.epsilon⁻¹ +
          N.scale * (0.999 : ℝ) * ((509 : ℝ) * N.epsilon⁻¹ / 512)) ≤
        g.pathELength γ t₁ v := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (add_le_add axB.symm.le vjC).trans_eq
        (Manifold.pathELength_add h₁.le hNv.le)
    have ai4 := etC g ha₁
      (h₁.trans hNv).le hvb hγ hγU hfinite hmin
    rw [ai4] at jC3
    exact (not_lt_of_ge jC3) tO
  refine ⟨abC.1, ?_⟩
  rw [abs_of_neg abH] at ju
  linarith only [ju]
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe v
namespace PoincareMT.nF
variable {M : Type v} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
set_option maxHeartbeats 1000000 in
theorem vnz
    (N Q : d9 g) (hε : N.epsilon ≤ 1 / 1000)
    (heq : Q.epsilon = N.epsilon)
    (jg : (0.999 : ℝ) * N.scale < Q.scale ∧
      Q.scale < (1.001 : ℝ) * N.scale)
    (hcenter : Q.center ∈
      closure (N.region ((255 : ℝ) * N.epsilon⁻¹ / 256) N.epsilon⁻¹))
    (hout : Q.center ∉ N.carrier)
    (yI : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆
      Q.region (-N.epsilon⁻¹) (N.epsilon⁻¹ / 2))
    (bOQ : Q.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆
      N.region (-(0.2 : ℝ) * N.epsilon⁻¹)
        ((0.6 : ℝ) * N.epsilon⁻¹))
    (sW : ∀ y ∈ Q.region (-(0.31 : ℝ) * N.epsilon⁻¹)
        (-(0.29 : ℝ) * N.epsilon⁻¹),
      y ∈ N.region ((0.59 : ℝ) * N.epsilon⁻¹)
        ((0.76 : ℝ) * N.epsilon⁻¹))
    {γ : ℝ → M} {t₁ tN tP t₂ : ℝ}
    (aNA : Q.center ∈ frontier N.carrier →
      ∃ σ : ℝ, σ = 1 ∧
      ∃ v ∈ Ioo tN tP,
        σ * (N.dD (γ v)).2 =
          (509 : ℝ) * N.epsilon⁻¹ / 512 ∧
        (∀ t ∈ Ioo v tP,
          (509 : ℝ) * N.epsilon⁻¹ / 512 <
            σ * (N.dD (γ t)).2) ∧
        b1v N σ ((127 : ℝ) * N.epsilon⁻¹ / 128)
          N.epsilon⁻¹ ⊆ Q.carrier)
    {U : Set M} (hNU : N.carrier ⊆ U) (hQU : Q.carrier ⊆ U)
    (h₁ : t₁ < tN) (hNP : tN < tP) (h₂ : tP < t₂)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc t₁ t₂))
    (_hγU : MapsTo γ (Icc t₁ t₂) U)
    (hcN : γ tN = N.center) (hcQ : γ tP = Q.center)
    (u6 : MapsTo γ (Ico tN tP) N.carrier)
    (hmin : ∀ a b, t₁ ≤ a → a ≤ b → b ≤ t₂ →
      g.pathELength γ a b = adk g U (γ a) (γ b))
    (hadd : ∀ a b c, t₁ ≤ a → a ≤ b → b ≤ c → c ≤ t₂ →
      g.pathELength γ a c = g.pathELength γ a b + g.pathELength γ b c)
    (fhz : g.pathELength γ t₁ tN =
      ENNReal.ofReal ((0.3 : ℝ) * N.scale * N.epsilon⁻¹))
    (fhA : g.pathELength γ tP t₂ =
      ENNReal.ofReal ((0.3 : ℝ) * Q.scale * N.epsilon⁻¹)) :
    N.carrier ∩ Q.carrier ⊆
      N.region (-N.epsilon⁻¹ / 2) N.epsilon⁻¹ ∩
        Q.region (-N.epsilon⁻¹) (N.epsilon⁻¹ / 2) := by
  let A : ℝ := N.epsilon⁻¹
  let : Bundle.RiemannianBundle (Ql (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have oUZ : g.edist N.center Q.center ≤
      g.pathELength γ tN tP := by
    rw [← hcN, ← hcQ]
    exact Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc h₁.le h₂.le)) rfl rfl hNP.le
  have agt : 0 < A := inv_pos.mpr N.epsilon_pos
  have hA : (1000 : ℝ) ≤ A := by
    change (1000 : ℝ) ≤ N.epsilon⁻¹
    rw [inv_eq_one_div]
    apply (le_div_iff₀ N.epsilon_pos).mpr
    norm_num at hε ⊢
    nlinarith [hε]
  have ifP : (0.999 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    apply Real.le_sqrt_of_sq_le
    have he : N.epsilon ≤ (0.001 : ℝ) := by
      norm_num at hε ⊢
      exact hε
    nlinarith [N.epsilon_pos, he]
  have ePU : Real.sqrt (1 + N.epsilon) ≤ (1.0005 : ℝ) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos])
    nlinarith [Real.sqrt_nonneg (1 + N.epsilon)]
  have cW : Q.center ∈ frontier N.carrier := by
    rw [N.rO.frontier_eq]
    exact ⟨closure_mono (N.bW9 _ _) hcenter, hout⟩
  obtain ⟨σ, hσ, v, hv, etO, aw7, igc⟩ := aNA cW
  subst σ
  have hγN (t : ℝ) (ht : t ∈ Icc tN v) : γ t ∈ N.carrier := by
    exact u6 ⟨ht.1, lt_of_le_of_lt ht.2 hv.2⟩
  have hγQ : MapsTo γ (Icc v tP) Q.carrier := by
    intro t ht
    by_cases htv : t = tP
    · subst t
      rw [hcQ]
      exact Q.abQ Q.aay
    · have oU0 : t < tP := lt_of_le_of_ne ht.2 htv
      have vnA : t ∈ Ico tN tP := ⟨hv.1.le.trans ht.1, oU0⟩
      have hN := u6 vnA
      have jU := (N.aa3 (γ t) hN).2
      have hsig : (N.dD (γ t)).2 ∈ Ioo (-A) A := by
        simpa [A] using jU
      have bj3 : (127 : ℝ) * A / 128 <
          (N.dD (γ t)).2 := by
        by_cases vnB : t = v
        · subst t
          linarith [etO]
        · have hlt : v < t := lt_of_le_of_ne ht.1 (Ne.symm vnB)
          linarith [aw7 t ⟨hlt, oU0⟩]
      exact igc ⟨hN, by simpa [A] using bj3,
        by simpa [A] using hsig.2⟩
  let z₁ := γ t₁
  let z₂ := γ t₂
  have jDA : z₁ ∈ N.carrier := by
    have hd : g.edist N.center z₁ ≤ g.pathELength γ t₁ tN := by
      rw [← hcN]
      rw [show g.edist (γ tN) (γ t₁) = g.edist (γ t₁) (γ tN) from
        Manifold.riemannianEDist_comm]
      have lqq : tN ≤ t₂ := hNP.le.trans h₂.le
      exact Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc le_rfl lqq)) rfl rfl h₁.le
    have hs : g.pathELength γ t₁ tN =
        ENNReal.ofReal ((0.3 : ℝ) * N.scale * A) := by
      simpa [A] using fhz
    have hz := ifO N hε (hs ▸ hd)
    exact hz.1
  have gyU : z₁ ∈ N.region (-(0.31 : ℝ) * A) ((0.31 : ℝ) * A) := by
    have hd : g.edist N.center z₁ ≤ g.pathELength γ t₁ tN := by
      rw [← hcN]
      rw [show g.edist (γ tN) (γ t₁) = g.edist (γ t₁) (γ tN) from
        Manifold.riemannianEDist_comm]
      have lqq : tN ≤ t₂ := hNP.le.trans h₂.le
      exact Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc le_rfl lqq)) rfl rfl h₁.le
    simpa [A] using (ifO N hε (fhz ▸ hd))
  have jDB : z₂ ∈ Q.carrier := by
    have abf : g.edist Q.center z₂ ≤ g.pathELength γ tP t₂ := by
      rw [← hcQ]
      have lqr : t₁ ≤ tP := h₁.le.trans hNP.le
      exact Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc lqr le_rfl)) rfl rfl h₂.le
    have hs : g.pathELength γ tP t₂ =
        ENNReal.ofReal ((0.3 : ℝ) * Q.scale * A) := by
      simpa [A] using fhA
    exact (ifO Q
      (heq ▸ hε) (by simpa [heq] using (fhA ▸ abf))).1
  have lqs : z₂ ∈ Q.region (-(0.31 : ℝ) * A) ((0.31 : ℝ) * A) := by
    have abf : g.edist Q.center z₂ ≤ g.pathELength γ tP t₂ := by
      rw [← hcQ]
      have lqr : t₁ ≤ tP := h₁.le.trans hNP.le
      exact Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc lqr le_rfl)) rfl rfl h₂.le
    simpa [A, heq] using (ifO Q (heq ▸ hε)
      (by simpa [heq] using (fhA ▸ abf)))
  have g9I : ENNReal.ofReal ((0.3 : ℝ) * N.scale * A) ≤
      adk g U z₁ N.center := by
    have hdist : g.pathELength γ t₁ tN =
        adk g U z₁ N.center := by
      simpa [z₁, hcN] using hmin t₁ tN le_rfl h₁.le
        (hNP.le.trans h₂.le)
    have lqt : ENNReal.ofReal ((0.3 : ℝ) * N.scale * A) =
        adk g U z₁ N.center := by
      calc
        _ = g.pathELength γ t₁ tN := by simpa [A] using fhz.symm
        _ = adk g U z₁ N.center := hdist
    exact lqt.le
  have g9J : ENNReal.ofReal ((0.3 : ℝ) * Q.scale * A) ≤
      adk g U Q.center z₂ := by
    have hdist : g.pathELength γ tP t₂ =
        adk g U Q.center z₂ := by
      simpa [z₂, hcQ] using hmin tP t₂ (h₁.le.trans hNP.le) h₂.le le_rfl
    have lqt : ENNReal.ofReal ((0.3 : ℝ) * Q.scale * A) =
        adk g U Q.center z₂ := by
      calc
        _ = g.pathELength γ tP t₂ := by simpa [A] using fhA.symm
        _ = adk g U Q.center z₂ := hdist
    exact lqt.le
  have dBZ : (0.292 : ℝ) * A ≤
      |(N.dD z₁).2| := by
    apply lpz N hε (by simpa [A] using hA) hNU jDA
    have vnC : ENNReal.ofReal ((0.3 : ℝ) * N.scale * A) ≤
        adk g U N.center z₁ := by
      rw [lpA]
      simpa [A] using g9I
    exact vnC
  have hAq : (1000 : ℝ) ≤ Q.epsilon⁻¹ := by
    simpa [heq] using hA
  have gyV : (0.292 : ℝ) * A ≤
      |(Q.dD z₂).2| := by
    have aKC : ENNReal.ofReal ((0.3 : ℝ) * Q.scale * Q.epsilon⁻¹) ≤
        adk g U Q.center z₂ := by
      simpa [heq] using g9J
    have hq := lpz Q (heq ▸ hε) hAq hQU jDB aKC
    simpa [heq] using hq
  have c1c : (N.dD N.center).2 = 0 :=
    (N.bqW
      (N.abQ N.aay)).mp
      N.aay
  have oU1 : (N.dD z₁).2 < 0 := by
    by_contra hnot
    have hpos : 0 ≤ (N.dD z₁).2 := le_of_not_gt hnot
    have ae3j : (0.292 : ℝ) * A ≤
        (N.dD z₁).2 := by
      simpa [abs_of_nonneg hpos] using dBZ
    have hzl : -(0.31 : ℝ) * A < (N.dD z₁).2 :=
      gyU.2.1
    have hzu : (N.dD z₁).2 < (0.31 : ℝ) * A :=
      gyU.2.2
    have fhB : (N.dD (γ v)).2 =
        (509 : ℝ) * A / 512 := by
      simpa [A] using etO
    have dAY : |(N.dD (γ v)).2| =
        (509 : ℝ) * A / 512 := by
      rw [fhB, abs_of_pos (by positivity)]
    have aWY := N.ifQ hv.1.le
      (hγ.mono (Icc_subset_Icc h₁.le (hv.2.le.trans h₂.le))) hγN
    rw [hcN, c1c, sub_zero, dAY] at aWY
    have lqu : ENNReal.ofReal
        (N.scale * (0.999 : ℝ) * ((509 : ℝ) * A / 512)) ≤
        g.pathELength γ tN v := by
      calc
        _ ≤ ENNReal.ofReal
            (N.scale * Real.sqrt (1 - N.epsilon) *
              ((509 : ℝ) * A / 512)) := by
          apply ENNReal.ofReal_le_ofReal
          have hnonneg : 0 ≤ N.scale * ((509 : ℝ) * A / 512) := by
            exact mul_nonneg N.iO.le (by positivity)
          have hmul := mul_le_mul_of_nonneg_right ifP hnonneg
          simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul
        _ ≤ g.pathELength γ tN v := aWY
    have hprefix := hadd t₁ tN v le_rfl h₁.le hv.1.le
      (hv.2.le.trans h₂.le)
    have jC3 : ENNReal.ofReal
        ((0.3 : ℝ) * N.scale * A +
          N.scale * (0.999 : ℝ) * ((509 : ℝ) * A / 512)) ≤
        g.pathELength γ t₁ v := by
      calc
        _ = ENNReal.ofReal ((0.3 : ℝ) * N.scale * A) +
            ENNReal.ofReal
              (N.scale * (0.999 : ℝ) * ((509 : ℝ) * A / 512)) := by
          have vnD : 0 ≤ (0.3 : ℝ) * N.scale * A := by
            exact mul_nonneg (mul_nonneg (by norm_num) N.iO.le) agt.le
          have vnE : 0 ≤ N.scale * (0.999 : ℝ) *
              ((509 : ℝ) * A / 512) := by
            have hK : 0 ≤ (509 : ℝ) * A / 512 := by
              nlinarith [agt]
            exact mul_nonneg (mul_nonneg N.iO.le (by norm_num)) hK
          rw [ENNReal.ofReal_add vnD vnE]
        _ ≤ g.pathELength γ t₁ tN + g.pathELength γ tN v :=
          add_le_add fhz.symm.le lqu
        _ = g.pathELength γ t₁ v := by
          simpa only [fhz] using hprefix.symm
    have hdiff : |(N.dD (γ v)).2 -
        (N.dD z₁).2| ≤ (0.7047 : ℝ) * A := by
      rw [fhB, abs_of_nonneg (by nlinarith)]
      nlinarith
    have hconst : Real.sqrt 2 * (Real.pi + 1) ≤ (7.1 : ℝ) := by
      have hs2 : Real.sqrt 2 ≤ (1.415 : ℝ) := by
        have jDv : (Real.sqrt 2) ^ 2 = 2 := by norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have gyW : 0 ≤ Real.pi := Real.pi_pos.le
      have hmul := mul_le_mul hs2
        (show Real.pi + 1 ≤ (5 : ℝ) by nlinarith [Real.pi_le_four])
        (by positivity) (by positivity)
      nlinarith [hmul]
    have hreal : N.scale * Real.sqrt (1 + N.epsilon) *
          (|(N.dD (γ v)).2 -
            (N.dD z₁).2| + Real.sqrt 2 * (Real.pi + 1)) ≤
        N.scale * (1.0005 : ℝ) * ((0.7047 : ℝ) * A + 7.1) := by
      have hsum : |(N.dD (γ v)).2 -
            (N.dD z₁).2| + Real.sqrt 2 * (Real.pi + 1) ≤
          (0.7047 : ℝ) * A + 7.1 := by linarith [hconst, hdiff]
      have ckR : 0 ≤ |(N.dD (γ v)).2 -
          (N.dD z₁).2| + Real.sqrt 2 * (Real.pi + 1) := by
        positivity
      have hstep := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ePU ckR) N.iO.le
      have eM7 : N.scale * Real.sqrt (1 + N.epsilon) *
          (|(N.dD (γ v)).2 -
            (N.dD z₁).2| + Real.sqrt 2 * (Real.pi + 1)) ≤
          N.scale * (1.0005 : ℝ) *
            (|(N.dD (γ v)).2 -
              (N.dD z₁).2| + Real.sqrt 2 * (Real.pi + 1)) := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hstep
      have fO9 := mul_le_mul_of_nonneg_left hsum
        (mul_nonneg N.iO.le (by norm_num : (0 : ℝ) ≤ 1.0005))
      have fPa : N.scale * (1.0005 : ℝ) *
          (|(N.dD (γ v)).2 -
            (N.dD z₁).2| + Real.sqrt 2 * (Real.pi + 1)) ≤
          N.scale * (1.0005 : ℝ) * ((0.7047 : ℝ) * A + 7.1) := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using fO9
      exact eM7.trans fPa
    have aUe : adk g U z₁ (γ v) ≤
        ENNReal.ofReal
          (N.scale * (1.0005 : ℝ) * ((0.7047 : ℝ) * A + 7.1)) := by
      apply (dnx (g := g) hNU).trans
      apply (N.cma jDA
        (hγN v ⟨hv.1.le, le_rfl⟩)).trans
      exact ENNReal.ofReal_le_ofReal hreal
    have eP4 : g.pathELength γ t₁ v ≤
        ENNReal.ofReal
          (N.scale * (1.0005 : ℝ) * ((0.7047 : ℝ) * A + 7.1)) := by
      rw [hmin t₁ v le_rfl (h₁.trans hv.1).le
        (hv.2.le.trans h₂.le)]
      exact aUe
    have hbad := jC3.trans eP4
    have ctZ : (0.3 : ℝ) * N.scale * A +
          N.scale * (0.999 : ℝ) * ((509 : ℝ) * A / 512) ≤
        N.scale * (1.0005 : ℝ) * ((0.7047 : ℝ) * A + 7.1) := by
      have hcoef : 0 ≤ N.scale * (1.0005 : ℝ) :=
        mul_nonneg N.iO.le (by norm_num)
      have mo : 0 ≤ (0.7047 : ℝ) * A + 7.1 := by
        nlinarith [agt]
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hcoef mo)).mp hbad
    nlinarith only [ctZ, N.iO, hA]
  have oU2 : 0 < (Q.dD z₂).2 := by
    by_contra hnot
    have atw : (Q.dD z₂).2 ≤ 0 := le_of_not_gt hnot
    have vnF : (Q.dD z₂).2 ≤ -(0.292 : ℝ) * A := by
      rw [abs_of_nonpos atw] at gyV
      have hh := neg_le_neg gyV
      simpa only [neg_neg, neg_mul] using hh
    have vnG : z₂ ∈ Q.region (-(0.31 : ℝ) * A) (-(0.29 : ℝ) * A) := by
      refine ⟨jDB, lqs.2.1, ?_⟩
      linarith only [vnF, agt]
    have lqv : z₂ ∈ N.region ((0.59 : ℝ) * A) ((0.76 : ℝ) * A) := by
      have vnH : z₂ ∈ Q.region (-(0.31 : ℝ) * N.epsilon⁻¹)
          (-(0.29 : ℝ) * N.epsilon⁻¹) := by
        change z₂ ∈ Q.region (-(0.31 : ℝ) * A) (-(0.29 : ℝ) * A)
        exact vnG
      change z₂ ∈ N.region ((0.59 : ℝ) * N.epsilon⁻¹)
        ((0.76 : ℝ) * N.epsilon⁻¹)
      exact sW z₂ vnH
    have jDC : ENNReal.ofReal ((0.99 : ℝ) * N.scale * A) ≤
        g.pathELength γ tN tP := by
      have hdist := N.dbv hε hout
      have eMg : ENNReal.ofReal ((0.99 : ℝ) * N.scale * A) ≤
          g.edist N.center Q.center := by
        change ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤
          g.edist N.center Q.center
        exact hdist
      exact eMg.trans oUZ
    have jDD : ENNReal.ofReal ((0.3 : ℝ) * Q.scale * A) ≤
        g.pathELength γ tP t₂ := by
      exact fhA.symm.le
    have vnI : ENNReal.ofReal
          ((0.99 : ℝ) * N.scale * A + (0.3 : ℝ) * Q.scale * A) ≤
        g.pathELength γ tN t₂ := by
      have ha : 0 ≤ (0.99 : ℝ) * N.scale * A := by
        exact mul_nonneg (mul_nonneg (by norm_num) N.iO.le) agt.le
      have hb : 0 ≤ (0.3 : ℝ) * Q.scale * A := by
        exact mul_nonneg (mul_nonneg (by norm_num) Q.iO.le) agt.le
      rw [ENNReal.ofReal_add ha hb]
      calc
        ENNReal.ofReal ((0.99 : ℝ) * N.scale * A) +
              ENNReal.ofReal ((0.3 : ℝ) * Q.scale * A) ≤
            g.pathELength γ tN tP + g.pathELength γ tP t₂ :=
          add_le_add jDC jDD
        _ = g.pathELength γ tN t₂ :=
          (hadd tN tP t₂ h₁.le hNP.le h₂.le le_rfl).symm
    have vnJ : z₂ ∈ N.carrier := lqv.1
    have baI : N.center ∈ N.carrier :=
      N.abQ N.aay
    have jDE : |(N.dD z₂).2 -
        (N.dD N.center).2| ≤ (0.76 : ℝ) * A := by
      rw [c1c, sub_zero, abs_of_nonneg]
      · exact lqv.2.2.le
      · nlinarith [lqv.2.1, agt]
    have vnM : N.scale * Real.sqrt (1 + N.epsilon) *
          (|(N.dD z₂).2 -
            (N.dD N.center).2| + Real.sqrt 2 * (Real.pi + 1)) ≤
        N.scale * (1.0005 : ℝ) * ((0.76 : ℝ) * A + 7.1) := by
      have hs2 : Real.sqrt 2 ≤ (1.415 : ℝ) := by
        have jDv : (Real.sqrt 2) ^ 2 = 2 := by norm_num
        nlinarith only [jDv, Real.sqrt_nonneg 2]
      have gyW : 0 ≤ Real.pi := Real.pi_pos.le
      have hconst : Real.sqrt 2 * (Real.pi + 1) ≤ (7.1 : ℝ) := by
        have hmul := mul_le_mul hs2
          (show Real.pi + 1 ≤ (5 : ℝ) by linarith only [Real.pi_le_four])
          (add_nonneg Real.pi_pos.le (by norm_num))
          (by norm_num : (0 : ℝ) ≤ 1.415)
        nlinarith only [hmul]
      have hsum : |(N.dD z₂).2 -
            (N.dD N.center).2| +
            Real.sqrt 2 * (Real.pi + 1) ≤ (0.76 : ℝ) * A + 7.1 := by
        linarith only [jDE, hconst]
      have ckR : 0 ≤ |(N.dD z₂).2 -
          (N.dD N.center).2| + Real.sqrt 2 * (Real.pi + 1) := by
        exact add_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
          (add_nonneg Real.pi_pos.le (by norm_num)))
      have hstep := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ePU ckR) N.iO.le
      have eM7 : N.scale * Real.sqrt (1 + N.epsilon) *
          (|(N.dD z₂).2 -
            (N.dD N.center).2| + Real.sqrt 2 * (Real.pi + 1)) ≤
          N.scale * (1.0005 : ℝ) *
            (|(N.dD z₂).2 -
              (N.dD N.center).2| + Real.sqrt 2 * (Real.pi + 1)) := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hstep
      have fO9 := mul_le_mul_of_nonneg_left hsum
        (mul_nonneg N.iO.le (by norm_num : (0 : ℝ) ≤ 1.0005))
      have fPa : N.scale * (1.0005 : ℝ) *
          (|(N.dD z₂).2 -
            (N.dD N.center).2| + Real.sqrt 2 * (Real.pi + 1)) ≤
          N.scale * (1.0005 : ℝ) * ((0.76 : ℝ) * A + 7.1) := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using fO9
      exact eM7.trans fPa
    have igd : adk g U N.center z₂ ≤
        ENNReal.ofReal
          (N.scale * (1.0005 : ℝ) * ((0.76 : ℝ) * A + 7.1)) := by
      apply (dnx (g := g) hNU).trans
      apply (N.cma baI vnJ).trans
      exact ENNReal.ofReal_le_ofReal vnM
    have eP4 : g.pathELength γ tN t₂ ≤
        ENNReal.ofReal
          (N.scale * (1.0005 : ℝ) * ((0.76 : ℝ) * A + 7.1)) := by
      rw [hmin tN t₂ h₁.le (hNP.le.trans h₂.le) le_rfl]
      simpa [hcN, z₂] using igd
    have hbad := vnI.trans eP4
    have vnN : (0.999 : ℝ) * N.scale * A ≤ Q.scale * A := by
      have hq := mul_le_mul_of_nonneg_right jg.1.le agt.le
      simpa only [mul_assoc] using hq
    have ctZ : (0.99 : ℝ) * N.scale * A +
          (0.3 : ℝ) * Q.scale * A ≤
        N.scale * (1.0005 : ℝ) * ((0.76 : ℝ) * A + 7.1) := by
      have hleft : 0 ≤ (0.99 : ℝ) * N.scale * A +
          (0.3 : ℝ) * Q.scale * A := by
        exact add_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) N.iO.le) agt.le)
          (mul_nonneg (mul_nonneg (by norm_num) Q.iO.le) agt.le)
      have hright : 0 ≤ N.scale * (1.0005 : ℝ) *
          ((0.76 : ℝ) * A + 7.1) := by
        have hpos : 0 ≤ (0.76 : ℝ) * A + 7.1 := by
          have : 0 ≤ (0.76 : ℝ) * A := mul_nonneg (by norm_num) agt.le
          linarith
        exact mul_nonneg (mul_nonneg N.iO.le (by norm_num)) hpos
      exact (ENNReal.ofReal_le_ofReal_iff hright).mp hbad
    have hSA : 0 < N.scale * A := mul_pos N.iO agt
    nlinarith only [ctZ, vnN, hSA, hA]
  have oU3 : Real.sqrt (1 + Q.epsilon) ≤ (1.0005 : ℝ) := by
    simpa only [heq] using ePU
  have hconst : Real.sqrt 2 * (Real.pi + 1) ≤ (7.1 : ℝ) := by
    have hs2 : Real.sqrt 2 ≤ (1.415 : ℝ) := by
      have jDv : (Real.sqrt 2) ^ 2 = 2 := by norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have gyW : 0 ≤ Real.pi := Real.pi_pos.le
    have hmul := mul_le_mul hs2
      (show Real.pi + 1 ≤ (5 : ℝ) by nlinarith [Real.pi_le_four])
      (by positivity) (by positivity)
    nlinarith [hmul]
  have fO8 (R : d9 g) (hRU : R.carrier ⊆ U)
      (hroot : Real.sqrt (1 + R.epsilon) ≤ (1.0005 : ℝ))
      {x y : M} (hx : x ∈ R.carrier) (hy : y ∈ R.carrier)
      {C : ℝ} (jU : |(R.dD y).2 -
        (R.dD x).2| ≤ C * A) :
      adk g U x y ≤
        ENNReal.ofReal (R.scale * (1.0005 : ℝ) * (C * A + 7.1)) := by
    have hsum : |(R.dD y).2 -
          (R.dD x).2| + Real.sqrt 2 * (Real.pi + 1) ≤
        C * A + 7.1 := by
      linarith [jU, hconst]
    have ckR : 0 ≤ |(R.dD y).2 -
        (R.dD x).2| + Real.sqrt 2 * (Real.pi + 1) := by
      positivity
    have hreal : R.scale * Real.sqrt (1 + R.epsilon) *
          (|(R.dD y).2 -
            (R.dD x).2| + Real.sqrt 2 * (Real.pi + 1)) ≤
        R.scale * (1.0005 : ℝ) * (C * A + 7.1) := by
      have hstep := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hroot ckR) R.iO.le
      have eM7 : R.scale * Real.sqrt (1 + R.epsilon) *
          (|(R.dD y).2 -
            (R.dD x).2| + Real.sqrt 2 * (Real.pi + 1)) ≤
          R.scale * (1.0005 : ℝ) *
            (|(R.dD y).2 -
              (R.dD x).2| + Real.sqrt 2 * (Real.pi + 1)) := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hstep
      have fO9 := mul_le_mul_of_nonneg_left hsum
        (mul_nonneg R.iO.le (by norm_num : (0 : ℝ) ≤ 1.0005))
      have fPa : R.scale * (1.0005 : ℝ) *
          (|(R.dD y).2 -
            (R.dD x).2| + Real.sqrt 2 * (Real.pi + 1)) ≤
          R.scale * (1.0005 : ℝ) * (C * A + 7.1) := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using fO9
      exact eM7.trans fPa
    apply (dnx (g := g) hRU).trans
    apply (R.cma hx hy).trans
    exact ENNReal.ofReal_le_ofReal hreal
  have jDC : ENNReal.ofReal ((0.99 : ℝ) * N.scale * A) ≤
      g.pathELength γ tN tP := by
    have hdist := N.dbv hε hout
    have eMg : ENNReal.ofReal ((0.99 : ℝ) * N.scale * A) ≤
        g.edist N.center Q.center := by
      change ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤
        g.edist N.center Q.center
      exact hdist
    exact eMg.trans oUZ
  have oU4 : ENNReal.ofReal ((0.3 : ℝ) * N.scale * A) ≤
      g.pathELength γ t₁ tN := fhz.symm.le
  have jDD : ENNReal.ofReal ((0.3 : ℝ) * Q.scale * A) ≤
      g.pathELength γ tP t₂ := fhA.symm.le
  intro y hy
  have hyN := hy.1
  have hyQ := hy.2
  have ige := N.aa3 y hyN
  have jDF := Q.aa3 y hyQ
  have epY : -(A / 2) < (N.dD y).2 := by
    by_contra hnot
    have oU5 : (N.dD y).2 ≤ -(A / 2) := le_of_not_gt hnot
    have lmb : -(A / 2) ≤ (Q.dD y).2 := by
      by_contra bEZ
      have lqw : (Q.dD y).2 < -(A / 2) :=
        lt_of_not_ge bEZ
      have vnO : y ∈ Q.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) := by
        refine ⟨hyQ, ?_, ?_⟩
        · simpa [heq] using jDF.2.1
        · have vnP : (Q.dD y).2 < -N.epsilon⁻¹ / 2 := by
            convert lqw using 1; ring
          exact vnP
      have vnQ := bOQ vnO
      have vnR : -(0.2 : ℝ) * A <
          (N.dD y).2 := by
        simpa [A] using vnQ.2.1
      nlinarith only [vnR, oU5, agt]
    have jDG : (N.dD z₁).2 ≤ -(0.292 : ℝ) * A := by
      rw [abs_of_neg oU1] at dBZ
      have hh : (N.dD z₁).2 ≤ -((0.292 : ℝ) * A) := by
        linarith only [dBZ]
      convert hh using 1; ring
    have lqx : (0.292 : ℝ) * A ≤
        (Q.dD z₂).2 := by
      rw [abs_of_pos oU2] at gyV
      exact gyV
    have iga : |(N.dD y).2 -
        (N.dD z₁).2| ≤ (0.708 : ℝ) * A := by
      rw [abs_le]
      constructor <;> nlinarith only [ige.2.1, oU5,
        gyU.2.1, jDG, agt]
    have fPd : |(Q.dD z₂).2 -
        (Q.dD y).2| ≤ (0.81 : ℝ) * A := by
      have lqy : (Q.dD y).2 < A := by
        simpa [A, heq] using jDF.2.2
      rw [abs_le]
      constructor
      · nlinarith only [lqy, lqx, agt]
      · nlinarith only [lqs.2.2, lmb, agt]
    have igd := fO8 N hNU ePU jDA hyN iga
    have lqz := fO8 Q hQU oU3 hyQ jDB fPd
    have adp := jDw (g := g) (U := U)
      (p := z₁) (q := y) (r := z₂)
    have hcomp : adk g U z₁ z₂ ≤
        ENNReal.ofReal (N.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1)) +
          ENNReal.ofReal (Q.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1)) := by
      exact adp.trans (add_le_add igd lqz)
    have eP4 : g.pathELength γ t₁ t₂ ≤
        ENNReal.ofReal (N.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1)) +
          ENNReal.ofReal (Q.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1)) := by
      rw [hmin t₁ t₂ le_rfl (h₁.le.trans (hNP.le.trans h₂.le)) le_rfl]
      simpa [z₁, z₂] using hcomp
    have if9 : ENNReal.ofReal
          ((0.3 : ℝ) * N.scale * A + (0.99 : ℝ) * N.scale * A +
            (0.3 : ℝ) * Q.scale * A) ≤ g.pathELength γ t₁ t₂ := by
      have ha : 0 ≤ (0.3 : ℝ) * N.scale * A :=
        mul_nonneg (mul_nonneg (by norm_num) N.iO.le) agt.le
      have hb : 0 ≤ (0.99 : ℝ) * N.scale * A :=
        mul_nonneg (mul_nonneg (by norm_num) N.iO.le) agt.le
      have hc : 0 ≤ (0.3 : ℝ) * Q.scale * A :=
        mul_nonneg (mul_nonneg (by norm_num) Q.iO.le) agt.le
      rw [ENNReal.ofReal_add (add_nonneg ha hb) hc,
        ENNReal.ofReal_add ha hb]
      calc
        (ENNReal.ofReal ((0.3 : ℝ) * N.scale * A) +
            ENNReal.ofReal ((0.99 : ℝ) * N.scale * A)) +
            ENNReal.ofReal ((0.3 : ℝ) * Q.scale * A) ≤
          (g.pathELength γ t₁ tN + g.pathELength γ tN tP) +
            g.pathELength γ tP t₂ := by
          exact add_le_add (add_le_add oU4 jDC) jDD
        _ = g.pathELength γ t₁ t₂ := by
          rw [← hadd t₁ tN tP le_rfl h₁.le hNP.le h₂.le,
            ← hadd t₁ tP t₂ le_rfl (h₁.le.trans hNP.le) h₂.le le_rfl]
    have hbad := if9.trans eP4
    have lqA : Q.scale * A ≤ (1.001 : ℝ) * N.scale * A := by
      have hq := mul_le_mul_of_nonneg_right jg.2.le agt.le
      nlinarith only [hq]
    have ctZ : (0.3 : ℝ) * N.scale * A + (0.99 : ℝ) * N.scale * A +
          (0.3 : ℝ) * Q.scale * A ≤
        N.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1) +
          Q.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1) := by
      have hR : 0 ≤ N.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1) +
          Q.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1) := by
        have hN : 0 ≤ N.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1) :=
          mul_nonneg (mul_nonneg N.iO.le (by norm_num)) (by nlinarith [agt])
        have hQ : 0 ≤ Q.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1) :=
          mul_nonneg (mul_nonneg Q.iO.le (by norm_num)) (by nlinarith [agt])
        exact add_nonneg hN hQ
      have dm5 : 0 ≤ (0.3 : ℝ) * N.scale * A +
          (0.99 : ℝ) * N.scale * A + (0.3 : ℝ) * Q.scale * A := by
        exact add_nonneg
          (add_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) N.iO.le) agt.le)
            (mul_nonneg (mul_nonneg (by norm_num) N.iO.le) agt.le))
          (mul_nonneg (mul_nonneg (by norm_num) Q.iO.le) agt.le)
      have hR1 : 0 ≤ N.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1) := by
        exact mul_nonneg (mul_nonneg N.iO.le (by norm_num)) (by nlinarith [agt])
      have hR2 : 0 ≤ Q.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1) := by
        exact mul_nonneg (mul_nonneg Q.iO.le (by norm_num)) (by nlinarith [agt])
      have lqB : ENNReal.ofReal
          ((0.3 : ℝ) * N.scale * A + (0.99 : ℝ) * N.scale * A +
            (0.3 : ℝ) * Q.scale * A) ≤ ENNReal.ofReal
          (N.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1) +
            Q.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1)) := by
        rw [← ENNReal.ofReal_add hR1 hR2] at hbad
        exact hbad
      exact (ENNReal.ofReal_le_ofReal_iff hR).mp lqB
    have lqC : (1000 : ℝ) * N.scale ≤ N.scale * A := by
      have h := mul_le_mul_of_nonneg_left hA N.iO.le
      simpa [mul_assoc, mul_left_comm, mul_comm] using h
    have lqD : (1000 : ℝ) * Q.scale ≤ Q.scale * A := by
      have h := mul_le_mul_of_nonneg_left (show (1000 : ℝ) ≤ Q.epsilon⁻¹ by
        simpa [heq] using hA) Q.iO.le
      rw [heq] at h
      simpa [A, mul_assoc, mul_left_comm, mul_comm] using h
    have lqE : (7.1 : ℝ) * N.scale ≤ (0.0071 : ℝ) * N.scale * A := by
      nlinarith only [lqC]
    have lqF : (7.1 : ℝ) * Q.scale ≤ (0.0071 : ℝ) * Q.scale * A := by
      nlinarith only [lqD]
    have gyS : N.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1) ≤
        (1.0005 : ℝ) * (0.7151 : ℝ) * N.scale * A := by
      nlinarith only [lqE]
    have lqG : Q.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1) ≤
        (1.0005 : ℝ) * (0.8171 : ℝ) * Q.scale * A := by
      nlinarith only [lqF]
    nlinarith only [ctZ, gyS, lqG, lqA, N.iO,
      Q.iO, agt]
  have oU6 : (Q.dD y).2 < A / 2 := by
    by_contra hnot
    have oU7 : A / 2 ≤ (Q.dD y).2 := le_of_not_gt hnot
    have gx5 : (N.dD y).2 ≤ A / 2 := by
      by_contra igf
      have jDH : A / 2 < (N.dD y).2 := lt_of_not_ge igf
      have vnS : y ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
        refine ⟨hyN, ?_, ige.2.2⟩
        simpa [A] using jDH
      have vnT := yI vnS
      have lqw : (Q.dD y).2 < A / 2 := by
        simpa [A] using vnT.2.2
      exact (not_lt_of_ge oU7) lqw
    have jDG : (N.dD z₁).2 ≤ -(0.292 : ℝ) * A := by
      rw [abs_of_neg oU1] at dBZ
      have hh : (N.dD z₁).2 ≤ -((0.292 : ℝ) * A) := by
        linarith only [dBZ]
      convert hh using 1; ring
    have lqx : (0.292 : ℝ) * A ≤
        (Q.dD z₂).2 := by
      rw [abs_of_pos oU2] at gyV
      exact gyV
    have iga : |(N.dD y).2 -
        (N.dD z₁).2| ≤ (0.81 : ℝ) * A := by
      rw [abs_le]
      constructor
      · nlinarith only [ige.2.1, gx5, gyU.2.1,
          jDG, agt]
      · nlinarith only [ige.2.2, gx5, gyU.2.1,
          gyU.2.2, jDG, agt]
    have fPd : |(Q.dD z₂).2 -
        (Q.dD y).2| ≤ (0.708 : ℝ) * A := by
      have lqy : (Q.dD y).2 < A := by
        simpa [A, heq] using jDF.2.2
      rw [abs_le]
      constructor
      · nlinarith only [lqy, lqx, agt]
      · nlinarith only [lqs.2.2, oU7, agt]
    have igd := fO8 N hNU ePU jDA hyN iga
    have lqz := fO8 Q hQU oU3 hyQ jDB fPd
    have adp := jDw (g := g) (U := U)
      (p := z₁) (q := y) (r := z₂)
    have hcomp : adk g U z₁ z₂ ≤
        ENNReal.ofReal (N.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1)) +
          ENNReal.ofReal (Q.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1)) := by
      exact adp.trans (add_le_add igd lqz)
    have eP4 : g.pathELength γ t₁ t₂ ≤
        ENNReal.ofReal (N.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1)) +
          ENNReal.ofReal (Q.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1)) := by
      rw [hmin t₁ t₂ le_rfl (h₁.le.trans (hNP.le.trans h₂.le)) le_rfl]
      simpa [z₁, z₂] using hcomp
    have if9 : ENNReal.ofReal
          ((0.3 : ℝ) * N.scale * A + (0.99 : ℝ) * N.scale * A +
            (0.3 : ℝ) * Q.scale * A) ≤ g.pathELength γ t₁ t₂ := by
      have ha : 0 ≤ (0.3 : ℝ) * N.scale * A := by
        exact mul_nonneg (mul_nonneg (by norm_num) N.iO.le) agt.le
      have hb : 0 ≤ (0.99 : ℝ) * N.scale * A := by
        exact mul_nonneg (mul_nonneg (by norm_num) N.iO.le) agt.le
      have hc : 0 ≤ (0.3 : ℝ) * Q.scale * A := by
        exact mul_nonneg (mul_nonneg (by norm_num) Q.iO.le) agt.le
      rw [ENNReal.ofReal_add (add_nonneg ha hb) hc,
        ENNReal.ofReal_add ha hb]
      calc
        (ENNReal.ofReal ((0.3 : ℝ) * N.scale * A) +
            ENNReal.ofReal ((0.99 : ℝ) * N.scale * A)) +
            ENNReal.ofReal ((0.3 : ℝ) * Q.scale * A) ≤
          (g.pathELength γ t₁ tN + g.pathELength γ tN tP) +
            g.pathELength γ tP t₂ := by
          exact add_le_add (add_le_add oU4 jDC) jDD
        _ = g.pathELength γ t₁ t₂ := by
          rw [← hadd t₁ tN tP le_rfl h₁.le hNP.le h₂.le,
            ← hadd t₁ tP t₂ le_rfl (h₁.le.trans hNP.le) h₂.le le_rfl]
    have hbad := if9.trans eP4
    have lqA : Q.scale * A ≤ (1.001 : ℝ) * N.scale * A := by
      have hq := mul_le_mul_of_nonneg_right jg.2.le agt.le
      nlinarith only [hq]
    have ctZ : (0.3 : ℝ) * N.scale * A + (0.99 : ℝ) * N.scale * A +
          (0.3 : ℝ) * Q.scale * A ≤
        N.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1) +
          Q.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1) := by
      have hR : 0 ≤ N.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1) +
          Q.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1) := by
        have hN : 0 ≤ N.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1) :=
          mul_nonneg (mul_nonneg N.iO.le (by norm_num)) (by nlinarith [agt])
        have hQ : 0 ≤ Q.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1) :=
          mul_nonneg (mul_nonneg Q.iO.le (by norm_num)) (by nlinarith [agt])
        exact add_nonneg hN hQ
      have dm5 : 0 ≤ (0.3 : ℝ) * N.scale * A +
          (0.99 : ℝ) * N.scale * A + (0.3 : ℝ) * Q.scale * A := by
        exact add_nonneg
          (add_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) N.iO.le) agt.le)
            (mul_nonneg (mul_nonneg (by norm_num) N.iO.le) agt.le))
          (mul_nonneg (mul_nonneg (by norm_num) Q.iO.le) agt.le)
      have hR1 : 0 ≤ N.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1) := by
        exact mul_nonneg (mul_nonneg N.iO.le (by norm_num)) (by nlinarith [agt])
      have hR2 : 0 ≤ Q.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1) := by
        exact mul_nonneg (mul_nonneg Q.iO.le (by norm_num)) (by nlinarith [agt])
      have lqB : ENNReal.ofReal
          ((0.3 : ℝ) * N.scale * A + (0.99 : ℝ) * N.scale * A +
            (0.3 : ℝ) * Q.scale * A) ≤ ENNReal.ofReal
          (N.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1) +
            Q.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1)) := by
        rw [← ENNReal.ofReal_add hR1 hR2] at hbad
        exact hbad
      exact (ENNReal.ofReal_le_ofReal_iff hR).mp lqB
    have lqC : (1000 : ℝ) * N.scale ≤ N.scale * A := by
      have h := mul_le_mul_of_nonneg_left hA N.iO.le
      simpa [mul_assoc, mul_left_comm, mul_comm] using h
    have lqD : (1000 : ℝ) * Q.scale ≤ Q.scale * A := by
      have h := mul_le_mul_of_nonneg_left (show (1000 : ℝ) ≤ Q.epsilon⁻¹ by
        simpa [heq] using hA) Q.iO.le
      rw [heq] at h
      simpa [A, mul_assoc, mul_left_comm, mul_comm] using h
    have lqE : (7.1 : ℝ) * N.scale ≤ (0.0071 : ℝ) * N.scale * A := by
      nlinarith only [lqC]
    have lqF : (7.1 : ℝ) * Q.scale ≤ (0.0071 : ℝ) * Q.scale * A := by
      nlinarith only [lqD]
    have gyS : N.scale * (1.0005 : ℝ) * ((0.81 : ℝ) * A + 7.1) ≤
        (1.0005 : ℝ) * (0.8171 : ℝ) * N.scale * A := by
      nlinarith only [lqE]
    have lqG : Q.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1) ≤
        (1.0005 : ℝ) * (0.7151 : ℝ) * Q.scale * A := by
      nlinarith only [lqF]
    nlinarith only [ctZ, gyS, lqG, lqA, N.iO,
      Q.iO, agt]
  have vnU : -N.epsilon⁻¹ / 2 < (N.dD y).2 := by
    have h := epY
    dsimp [A] at h
    convert h using 1; ring
  have vnV : -N.epsilon⁻¹ < (Q.dD y).2 := by
    simpa [A, heq] using jDF.2.1
  have vnW : (Q.dD y).2 < N.epsilon⁻¹ / 2 := by
    simpa [A] using oU6
  exact ⟨⟨hyN, vnU, ige.2.2⟩,
    ⟨hyQ, vnV, vnW⟩⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe v
namespace PoincareMT.nF
open PoincareMT.d9
theorem vmN :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ (1 / 10000 : ℝ) ∧
      ∀ {M : Type v} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon = N.epsilon →
      P.center ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) →
      P.center ∉ N.carrier →
      ∃ Q : d9 g,
        (Q = P ∨ Q = P.reversed) ∧
        N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ Q.carrier ∧
        N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆
          Q.region (-N.epsilon⁻¹) (N.epsilon⁻¹ / 2) ∧
        (Q.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆
          N.region (-(0.2 : ℝ) * N.epsilon⁻¹) ((0.6 : ℝ) * N.epsilon⁻¹) ∧
        (∀ y ∈ Q.carrier, ∀ u, u = (Q.dD y).2 →
          -N.epsilon⁻¹ < u → u < -(0.07 : ℝ) * N.epsilon⁻¹ →
          y ∈ N.carrier ∧
          (0.9 : ℝ) * N.epsilon⁻¹ -
              (1.1 : ℝ) * (-u - (0.03 : ℝ) * N.epsilon⁻¹) ≤
            (N.dD y).2 ∧
            (N.dD y).2 ≤ (0.99 : ℝ) * N.epsilon⁻¹ -
              (0.9 : ℝ) * (-u - (0.03 : ℝ) * N.epsilon⁻¹))) := by
  obtain ⟨εT, aIi, _, hT⟩ :=
    oU8.{v}
  obtain ⟨εC, hCpos, _, hC⟩ :=
    lqH.{v}
  obtain ⟨εB, am1, fOQ, hB⟩ :=
    vnZ.{v}
  let ε₀ := min εT (min εC εB)
  refine ⟨ε₀, lt_min aIi (lt_min hCpos am1),
    (min_le_right _ _).trans ((min_le_right _ _).trans fOQ), ?_⟩
  intro M _ _ _ _ _ _ _ g N P hε heq hcenter hout
  have hεT : N.epsilon ≤ εT := hε.trans (min_le_left _ _)
  have hεC : N.epsilon ≤ εC :=
    hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεB : N.epsilon ≤ εB :=
    hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have cW : P.center ∈ frontier N.carrier := by
    rw [N.rO.frontier_eq]
    exact ⟨closure_mono (N.bW9 _ _) hcenter, hout⟩
  obtain ⟨σT, hσT, ju⟩ := hT N P hεT heq P.center cW hcenter
    P.aay
  have mo := hC N P hεC heq
    ⟨P.center, hcenter, P.aay⟩
  have agt : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have vn0 : N.epsilon ≤ (1 / 10000 : ℝ) := by
    exact hε.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans fOQ))
  have vn1 : N.epsilon ≤ (1 / 1000 : ℝ) := vn0.trans (by norm_num)
  have oVb : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right vn1 agt.le
    rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at h
    linarith
  rcases hσT with hσT | hσT
  · subst σT
    refine ⟨P, Or.inl rfl, ?_, ?_, ?_⟩
    · intro y hy; exact mo (subset_closure hy)
    · intro y hy
      have ha : (N.dD y).2 ∈
          Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := hy.2
      have hh := ju (N.dD y).1
        (N.dD y).2 ha
      rw [N.aif hy.1] at hh
      exact ⟨mo (subset_closure hy), by
        nlinarith [hh.1, Real.pi_le_four, ha.1, ha.2], by
        nlinarith [hh.2, Real.pi_le_four, ha.1, ha.2]⟩
    · obtain ⟨σB, hσB, sW⟩ := hB N P hεB heq P.center cW hcenter
          P.aay
      have lqJ : σB = 1 := by
        let q : aZ := Classical.choice (inferInstance : Nonempty aZ)
        let u₀ : ℝ := -(0.3 : ℝ) * N.epsilon⁻¹
        let z : e8 := (q, σB * u₀)
        have hz : z ∈ P.acG := by
          refine ⟨mem_univ _, ?_⟩
          rw [heq]
          dsimp [z, u₀]
          rcases hσB with hσB | hσB <;> rw [hσB] <;>
            constructor <;> nlinarith [agt]
        let y : M := P.cO z
        have hy : y ∈ P.carrier := P.acj hz
        have hsq : σB * (σB * u₀) = u₀ := by
          rcases hσB with hσB | hσB <;> rw [hσB] <;> ring
        have hu : σB * (P.dD y).2 = u₀ := by
          dsimp only [y, z]
          rw [P.aib hz]
          exact hsq
        have fPe := sW y hy u₀ hu.symm (by dsimp [u₀]; linarith)
          (by dsimp [u₀]; nlinarith [agt])
        have hyN := fPe.1
        have ha := fPe.2.1
        have hau := fPe.2.2
        have lqK : (N.epsilon⁻¹ / 2) < (N.dD y).2 := by
          dsimp [u₀] at ha; nlinarith [agt]
        have lqL : (N.dD y).2 < N.epsilon⁻¹ := by
          dsimp [u₀] at hau; linarith [hau, agt]
        have hh := ju (N.dD y).1
          (N.dD y).2 ⟨lqK, lqL⟩
        have hmap : N.cO
            ((N.dD y).1, (N.dD y).2) = y :=
          N.aif hyN
        rw [hmap] at hh
        have j4 : -(0.9 : ℝ) *
            (N.epsilon⁻¹ - (N.dD y).2) + 5 * Real.pi < 0 := by
          have o8 : (0.253 : ℝ) * N.epsilon⁻¹ ≤
              N.epsilon⁻¹ - (N.dD y).2 := by
            dsimp [u₀] at hau
            linarith [hau]
          linarith [o8, oVb, Real.pi_le_four]
        have hneg : (P.dD y).2 < 0 := by
          have igg : (P.dD y).2 ≤
              -(0.9 : ℝ) * (N.epsilon⁻¹ - (N.dD y).2) +
                5 * Real.pi := by
            simpa only [one_mul] using hh.2
          exact lt_of_le_of_lt igg j4
        rcases hσB with hσB | hσB
        · exact hσB
        · exfalso
          have bHz : (P.dD y).2 = -u₀ := by
            dsimp only [y, z]
            rw [P.aib hz]
            change σB * u₀ = -u₀
            rw [hσB]
            ring
          rw [bHz] at hneg
          dsimp [u₀] at hneg
          linarith [agt]
      rw [lqJ] at sW
      have bOQ : P.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆
          N.region (-(0.2 : ℝ) * N.epsilon⁻¹) ((0.6 : ℝ) * N.epsilon⁻¹) := by
        intro y hy
        have h := sW y hy.1 ((P.dD y).2) (by ring)
          hy.2.1 (by nlinarith [hy.2.2, agt])
        refine ⟨h.1, ?_, ?_⟩
        · nlinarith [h.2.1, hy.2.1, hy.2.2, agt]
        · nlinarith [h.2.2, hy.2.1, hy.2.2, agt]
      exact ⟨bOQ, by simpa only [one_mul] using sW⟩
  · subst σT
    refine ⟨P.reversed, Or.inr rfl, ?_, ?_, ?_⟩
    · intro y hy; simpa only [bkQ] using mo (subset_closure hy)
    · intro y hy
      have ha : (N.dD y).2 ∈
          Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := hy.2
      have hh := ju (N.dD y).1
        (N.dD y).2 ha
      rw [N.aif hy.1] at hh
      have hh' := hh
      have nW : -N.epsilon⁻¹ < (P.reversed.dD y).2 := by
        have h := hh'.1
        simp only [neg_one_mul] at h
        rw [bL8]
        nlinarith [h, Real.pi_le_four, ha.1, ha.2]
      have apz : (P.reversed.dD y).2 < N.epsilon⁻¹ / 2 := by
        have h := hh'.2
        simp only [neg_one_mul] at h
        rw [bL8]
        nlinarith [h, Real.pi_le_four, ha.1, ha.2]
      exact ⟨mo (subset_closure hy), nW, apz⟩
    · have vn2 : P.reversed.epsilon = N.epsilon := by
        simpa only [a26] using heq
      have vn3 : P.center ∈ P.reversed.lK := by
        simpa only [gyD, oVc] using
          P.aay
      obtain ⟨σB, hσB, sW⟩ := hB N P.reversed hεB vn2 P.center
        cW hcenter vn3
      have lqJ : σB = 1 := by
        let q : aZ := Classical.choice (inferInstance : Nonempty aZ)
        let u₀ : ℝ := -(0.3 : ℝ) * N.epsilon⁻¹
        let z : e8 := (q, σB * u₀)
        have hz : z ∈ P.reversed.acG := by
          refine ⟨mem_univ _, ?_⟩
          simp only [a26, heq]
          dsimp [z, u₀]
          rcases hσB with hσB | hσB <;> rw [hσB] <;>
            constructor <;> nlinarith [agt]
        let y : M := P.reversed.cO z
        have hy := P.reversed.acj hz
        have hsq : σB * (σB * u₀) = u₀ := by
          rcases hσB with hσB | hσB <;> rw [hσB] <;> ring
        have hu : σB * (P.reversed.dD y).2 = u₀ := by
          dsimp only [y, z]
          rw [P.reversed.aib hz]
          exact hsq
        have fPe := sW y hy u₀ hu.symm (by dsimp [u₀]; linarith)
          (by dsimp [u₀]; nlinarith [agt])
        have hyN := fPe.1
        have ha := fPe.2.1
        have hau := fPe.2.2
        have lqK : (N.epsilon⁻¹ / 2) < (N.dD y).2 := by
          dsimp [u₀] at ha; nlinarith [agt]
        have lqL : (N.dD y).2 < N.epsilon⁻¹ := by
          dsimp [u₀] at hau; linarith [hau, agt]
        have hh := ju (N.dD y).1
          (N.dD y).2 ⟨lqK, lqL⟩
        have hmap : N.cO
            ((N.dD y).1, (N.dD y).2) = y :=
          N.aif hyN
        rw [hmap] at hh
        have j4 : -(0.9 : ℝ) *
            (N.epsilon⁻¹ - (N.dD y).2) + 5 * Real.pi < 0 := by
          have o8 : (0.253 : ℝ) * N.epsilon⁻¹ ≤
              N.epsilon⁻¹ - (N.dD y).2 := by
            dsimp [u₀] at hau
            linarith [hau]
          linarith [o8, oVb, Real.pi_le_four]
        have hneg : -(P.dD y).2 < 0 := by
          have igg : -(P.dD y).2 ≤
              -(0.9 : ℝ) * (N.epsilon⁻¹ - (N.dD y).2) +
                5 * Real.pi := by
            simpa only [one_mul, neg_one_mul] using hh.2
          exact lt_of_le_of_lt igg j4
        rcases hσB with hσB | hσB
        · exact hσB
        · exfalso
          have bHz : (P.reversed.dD y).2 = -u₀ := by
            dsimp only [y, z]
            rw [P.reversed.aib hz]
            change σB * u₀ = -u₀
            rw [hσB]
            ring
          have hrel : -(P.dD y).2 =
              (P.reversed.dD y).2 := by
            simp only [bL8]
          rw [hrel, bHz] at hneg
          have vn4 : 0 < -u₀ := by
            dsimp [u₀]
            have hpos : 0 < (0.3 : ℝ) * N.epsilon⁻¹ :=
              mul_pos (by norm_num) agt
            simpa only [neg_mul, neg_neg] using hpos
          exact (not_lt_of_ge vn4.le) hneg
      rw [lqJ] at sW
      have bOQ : P.reversed.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆
          N.region (-(0.2 : ℝ) * N.epsilon⁻¹) ((0.6 : ℝ) * N.epsilon⁻¹) := by
        intro y hy
        have oVd : -N.epsilon⁻¹ <
            (P.reversed.dD y).2 := hy.2.1
        have oVe : (P.reversed.dD y).2 <
            -N.epsilon⁻¹ / 2 := hy.2.2
        have h := sW y hy.1 ((P.reversed.dD y).2) (by ring)
          oVd (by linarith [oVe, agt])
        have vn5 : N.epsilon⁻¹ / 2 <
            -(P.reversed.dD y).2 := by
          linarith [oVe]
        have vn6 : -(P.reversed.dD y).2 <
            N.epsilon⁻¹ := by
          linarith [oVd]
        refine ⟨h.1, ?_, ?_⟩
        · linarith only [h.2.1, vn6, agt]
        · linarith only [h.2.2, vn5, agt]
      exact ⟨bOQ, by simpa only [one_mul] using sW⟩
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem vnw
    (N Q : d9 g) (hε : N.epsilon ≤ 1 / 1000)
    (heq : Q.epsilon = N.epsilon)
    (hout : Q.center ∉ N.carrier)
    (bOQ : Q.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆
      N.region (-(0.2 : ℝ) * N.epsilon⁻¹) ((0.6 : ℝ) * N.epsilon⁻¹))
    {U : Set M} (hNU : N.carrier ⊆ U)
    {γ : ℝ → M} {a b tN tQ v σ : ℝ}
    (haN : a ≤ tN) (hNQ : tN < tQ) (hQv : tQ < v) (hvb : v ≤ b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hfinite : g.pathELength γ a b ≠ ⊤)
    (hmin : g.pathELength γ a b = adk g U (γ a) (γ b))
    (hcN : γ tN = N.center) (hcQ : γ tQ = Q.center)
    (hvQ : γ v ∈ Q.carrier) (hσ : σ = 1 ∨ σ = -1)
    (oW : σ * (Q.dD (γ v)).2 = 509 * Q.epsilon⁻¹ / 512) :
    σ = 1 := by
  rcases hσ with hσ | rfl
  · exact hσ
  exfalso
  rw [heq] at oW
  let : Bundle.RiemannianBundle (Ql (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have agt : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hA : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hε agt.le
    rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at h
    linarith
  have vor : γ v ∈ Q.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) := by
    refine ⟨hvQ, ?_, ?_⟩ <;> linarith only [oW, agt]
  have hvN := bOQ vor
  have ju : |(N.dD (γ v)).2| ≤ (0.6 : ℝ) * N.epsilon⁻¹ := by
    apply abs_le.mpr
    constructor <;> linarith only [hvN.2.1, hvN.2.2, agt]
  have oVj := N.abQ N.aay
  have hzero : (N.dD N.center).2 = 0 :=
    (N.bqW oVj).mp N.aay
  have j4 : adk g U N.center (γ v) ≤ ENNReal.ofReal
      (N.scale * Real.sqrt (1 + N.epsilon) *
        (|(N.dD (γ v)).2| + Real.sqrt 2 * (Real.pi + 1))) := by
    apply (dnx (g := g) hNU).trans
    simpa only [hzero, sub_zero] using N.cma oVj hvN.1
  have hroot : Real.sqrt (1 + N.epsilon) ≤ (1.001 : ℝ) := by
    have aek := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos])
    nlinarith only [aek, Real.sqrt_nonneg (1 + N.epsilon), hε]
  have c09 : Real.sqrt 2 ≤ (2 : ℝ) := by
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have aaW : Real.sqrt 2 * (Real.pi + 1) ≤ (10 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right c09 (by positivity : 0 ≤ Real.pi + 1)
    nlinarith only [h, Real.pi_le_four]
  have aB6 : Real.sqrt (1 + N.epsilon) *
      (|(N.dD (γ v)).2| + Real.sqrt 2 * (Real.pi + 1)) <
        (0.99 : ℝ) * N.epsilon⁻¹ := by
    calc
      _ ≤ (1.001 : ℝ) * ((0.6 : ℝ) * N.epsilon⁻¹ + 10) :=
        mul_le_mul hroot (add_le_add ju aaW) (by positivity) (by norm_num)
      _ < _ := by linarith only [hA]
  have aed : N.scale * Real.sqrt (1 + N.epsilon) *
      (|(N.dD (γ v)).2| + Real.sqrt 2 * (Real.pi + 1)) <
        (0.99 : ℝ) * N.scale * N.epsilon⁻¹ := by
    have h := mul_lt_mul_of_pos_left aB6 N.iO
    nlinarith only [h]
  have tO : adk g U N.center (γ v) <
      ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) :=
    j4.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (mul_pos (mul_pos (by norm_num) N.iO) agt)).mpr aed)
  have fO : ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      g.pathELength γ tN tQ := by
    apply (N.dbv hε hout).trans
    exact Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc haN (hQv.le.trans hvb))) hcN hcQ hNQ.le
  have ai4 := etC g haN
    (hNQ.trans hQv).le hvb hγ hγU hfinite hmin
  rw [hcN] at ai4
  have atN : ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      g.pathELength γ tN v :=
    fO.trans (Manifold.pathELength_mono le_rfl hQv.le)
  rw [ai4] at atN
  exact (not_lt_of_ge atN) tO
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem o2s
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (v : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (horth : ∀ i j, G.e9.q8.inner x (v i) (v j) =
      if i = j then 1 else 0)
    {Z : G.Horizontal x} {b : ℝ} (hb : (Z, b) ∈ E.domain) (hpos : 0 < b) :
    Tendsto (dCH E v Z) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.rpow (2 : ℝ) (n : ℝ) *
        Real.exp (-G.e9.q8.inner x Z Z))) := by
  have hJ := vKJ jo j5 E v horth hb hpos
  have hl := o0G jo j5 E hb hpos
  have hlim := hJ.mul (Real.continuous_exp.continuousAt.tendsto.comp hl.neg)
  rw [← Real.rpow_natCast (2 : ℝ) n] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change dbV E v Z s / s ^ n * Real.exp (-E.bmG Z s) =
    s ^ (-(n : ℝ)) * Real.exp (-E.bmG Z s) * dbV E v Z s
  rw [Real.rpow_neg (le_of_lt hs), Real.rpow_natCast]
  ring
theorem o2r
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (v : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (horth : ∀ i j, G.e9.q8.inner x (v i) (v j) =
      if i = j then 1 else 0)
    {τ : ℝ} (H : alT G T τ x E) {Z : G.Horizontal x} (hZ : Z ∈ H.carrier) :
    dCH E v Z (Real.sqrt τ) ≤
      Real.rpow (2 : ℝ) (n : ℝ) * Real.exp (-G.e9.q8.inner x Z Z) :=
  vKK
    (o2t v8 jo j5 E v H hZ)
    (o2s jo j5 E v horth (H.awG Z hZ)
      (Real.sqrt_pos.mpr H.ai5)) ⟨Real.sqrt_pos.mpr H.ai5, le_rfl⟩
theorem jGA
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {τ : ℝ} (H : alT G T τ x E)
    (D : cmE G T τ x E H) {Z : G.Horizontal x} (hZ : Z ∈ H.carrier) :
    bXh H (H.ahe Z) * D.jacobian Z ≤
      Real.rpow (2 : ℝ) (n : ℝ) * Real.exp (-G.e9.q8.inner x Z Z) := by
  rw [ijY E H D hZ]
  exact o2r v8 jo j5 E D.bcm
    D.fNA H hZ
end PoincareMT.k6
end
section
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter PoincareMT Poincare.Gluing Poincare.air.alU
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace Poincare.air.alU
private theorem wvu
    {n : ℕ} {X : Type*} [Qa X]
    [Qc (Qb ℝ (Fin n)) X] [Qd (𝓡 n) ∞ X]
    (aa1 : ℕ → RiemannianMetric n X) (g : RiemannianMetric n X)
    (c : ℝ) (hc : 0 < c) (a : Qb ℝ (Fin n) → X)
    {U C : Set (Qb ℝ (Fin n))} (hU : IsOpen U)
    (ha : Qf (𝓡 n) (𝓡 n) ∞ a U) (hCU : C ⊆ U) (m : ℕ)
    (hlim : TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m ((aa1 k).c7 a))
      (iteratedFDeriv ℝ m (g.c7 a)) atTop C) :
    TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m ((ac3 (aa1 k) c hc).c7 a))
      (iteratedFDeriv ℝ m ((ac3 g c hc).c7 a)) atTop C := by
  have hcoeff (g : RiemannianMetric n X) :
      (ac3 g c hc).c7 a =
        fun x => c • g.c7 a x := by
    funext x
    ext v w
    exact a0l g c hc _ _ _
  have nQ (g : RiemannianMetric n X) (x) (hx : x ∈ U) :
      iteratedFDeriv ℝ m ((ac3 g c hc).c7 a) x =
        c • iteratedFDeriv ℝ m (g.c7 a) x := by
    rw [hcoeff]
    exact iteratedFDeriv_const_smul_apply'
      ((g.aii
        (ha.contMDiffAt (hU.mem_nhds hx))).of_le (by exact_mod_cast le_top))
  apply (((uniformContinuous_const_smul c).comp_tendstoUniformlyOn hlim).congr ?_).congr_right
  · exact fun x hx => (nQ g x (hCU hx)).symm
  · exact Eventually.of_forall fun k x hx => (nQ (aa1 k) x (hCU hx)).symm
end Poincare.air.alU
namespace PoincareMT.bY
private theorem wvv
    {n : ℕ} {M : Type u} [Qa M] [T3Space M] [ConnectedSpace M]
    [Qc (Qb ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (x y : M) :
    ((F.metric 0).edist x y).toReal ≤ ((F.metric (-1)).edist x y).toReal := by
  have hinner (z : M) (v : Ql (𝓡 n) z) :
      (F.metric 0).inner z v v ≤ (F.metric (-1)).inner z v v :=
    F.jL7 z v
      (fun t ht => ((F.connection t).aH9
        (hC.acO n M (F.metric t) (F.connection t)) z
        (yZ t ht z) v).1) (by norm_num) (by norm_num) (by norm_num)
  have hdist : (F.metric 0).edist x y ≤ (F.metric (-1)).edist x y := by
    simpa only [id_eq, ENNReal.ofReal_one, one_mul] using
      (F.metric (-1)).bSm (F.metric 0)
        (F := id) contMDiff_id zero_lt_one (fun z v => by
          simpa only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq, one_pow, one_mul]
            using hinner z v) x y
  exact ENNReal.toReal_mono ((F.metric (-1)).edist_ne_top x y) hdist
theorem wu1
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 2))) M] [IsManifold (𝓡 (n + 2)) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (hC : ai0.{u}) (F : bY (n + 2) M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ (n + 2)) ≤ (F.metric t).e6 ((F.metric t).ball x r))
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
    let hcover := F.jMj hC hcomplete yZ
      hK hbound hκ ark t₀ ht₀ p hzero
    letI := aZX hc (n + 1) hcover
    letI := a4t hc (n + 1) hcover
    ∃ f N : at4 p hc → EuclideanSpace ℝ (Fin (n + 2)),
      ContMDiff (𝓡 (n + 1)) (𝓡 (n + 2)) ∞ f ∧
      ContMDiff (𝓡 (n + 1)) (𝓡 (n + 2)) ∞ N ∧
      (∀ z, Function.Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + 2)) f z)) ∧
      (∀ z, ‖N z‖ = 1) ∧
      (∀ z, mfderiv (𝓡 (n + 1)) (𝓡 (n + 2)) N z =
        mfderiv (𝓡 (n + 1)) (𝓡 (n + 2)) f z) ∧
      (∀ x y, dist x y ≤ dist (f x) (f y)) ∧
      ∀ z (v w : TangentSpace (𝓡 (n + 1)) z),
        (btO hcover).inner z v w =
          inner ℝ (mfderiv (𝓡 (n + 1)) (𝓡 (n + 2)) f z v)
            (mfderiv (𝓡 (n + 1)) (𝓡 (n + 2)) f z w) := by
  classical
  let := (F.metric t₀).toMetricSpace
  let := (F.metric t₀).a0j (hcomplete t₀ ht₀)
  let hsec : (F.connection t₀).ahW := fun x v w =>
    (F.connection t₀).aLF
      x (yZ t₀ ht₀ x) v w
  let hc := (F.metric t₀).a4u
    (F.connection t₀) (hcomplete t₀ ht₀) hsec p
  let hcover := F.jMj hC hcomplete yZ
    hK hbound hκ ark t₀ ht₀ p hzero
  let hne := ws5 hc
    (pjT hc
      ((F.metric t₀).fTN (hcomplete t₀ ht₀) p))
  let := aZX hc (n + 1) hcover
  let := a4t hc (n + 1) hcover
  let := a6R hc (n + 1) hne hcover
  let := baU hc (n + 1) hne hcover
  letI : PathConnectedSpace (at4 p hc) :=
    F.ws2 (by omega) hC hcomplete yZ
      hK hbound hκ ark t₀ ht₀ p hzero
  let z₀ : at4 p hc := Classical.choice inferInstance
  obtain ⟨r, hr, σ, hσ, h, D, hnorm, hflat, O, hO, f, hfopen, hfpos, lIM,
    ckq, dwX, V, hV, cze, hKV, A, hA, d7, hrad, aYz, aqI⟩ :=
    F.wvw hC hcomplete yZ
      hK hbound hκ ark (by omega) t₀ ht₀ p hzero
  let U := fun _ : ℕ => Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 2))) r
  let hU : ∀ i, IsOpen (U i) := fun _ => Metric.isOpen_ball
  let : ∀ i, Nonempty (Piece U i) := fun _ => ⟨⟨0, Metric.mem_ball_self hr⟩⟩
  let := atE U hU O
  let := hO
  let fP := gDZ hc f hfpos
  have hfP : Topology.IsOpenEmbedding fP :=
    wvx hc f hfpos hfopen
  have hunit : {a : aLt p hc | alk hc a.val = 1} ⊆
      range fP := wvy hc f hfpos ckq
  have hdist : ∀ j (x y : Piece U j), dist (fP (O.include j x)) (fP (O.include j y)) =
      ((h j).edist x y).toReal := lIM
  have hlocal := (jMB hc hne hcover
    U hU O h fP hfP hdist).2
  let : T2Space (Quotient O.setoid) := hfP.isEmbedding.t2Space
  let : SecondCountableTopology (Quotient O.setoid) := O.gxI
  let V' : TopologicalSpace.Opens (Quotient O.setoid) := ⟨V, hV⟩
  let Q := fun k : ℕ => ((σ k : ℝ) + 1)⁻¹ ^ 2
  let hQ : ∀ k, 0 < Q k := fun k => by dsimp [Q]; positivity
  let G := fun k => F.aCg (Q k) (hQ k) t₀ ht₀
  let g0 := fTQ hc hne hcover U hU O h fP hfP hdist
  let gV := g0.atF Subtype.val
    (Poincare.auM (𝓡 (n + 2)) V')
  let u0 := c2h hc ∘ fP
  let uV := fun x : V' => u0 x
  let b := eaF hc fP hunit V' hKV
  have hb := pkV
    (hc := hc) (hne := hne) (hcover := hcover) (f := fP) (hf := hfP)
    (hunit := hunit) (V := V') (hKV := hKV) hlocal
  have hu0 := wvz hc hne hcover U hU O h fP hfP hdist
  have huV := RiemannianMetric.pkW g0 u0 hu0.1 hu0.2.1 hu0.2.2 V'
  let AV : ℕ → V' → M := fun k x => A k x
  have hAV : ∀ᶠ k in atTop,
      IsLocalDiffeomorph (𝓡 (n + 2)) (𝓡 (n + 2)) ∞ (AV k) := by
    filter_upwards [hA] with k hk x
    exact (Poincare.auM (𝓡 (n + 2)) V' x).comp
      (𝓡 (n + 2)) M (hk.2 x)
  have g9n : ∀ z, gV.abj.aiZ uV (b z) = 1 := by
    intro z
    rw [huV.2.2]
    change 2 * c2h hc (fP (b z)) = 1
    rw [hb.2.2.2]
    norm_num
  have pkX (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) :
      ∀ z ∈ V, ∃ j, ∃ W : Set (Piece U j), IsOpen W ∧
      z ∈ O.include j '' W ∧ O.include j '' W ⊆ V ∧
      ∀ m C, IsCompact C → C ⊆ Subtype.val '' W → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m (((G k).metric s).c7
          (adN.aeT U hU (A k ∘ O.include j))))
        (iteratedFDeriv ℝ m (h j).jd) atTop C := by
    intro z hz
    obtain ⟨j, W, hW, hzW, hWV, hj⟩ := d7 z hz
    refine ⟨j, W, hW, hzW, hWV, ?_⟩
    intro m C hC hCW
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hj m C hC hCW) ε hε]
      with k hk x hx
    exact hk (s, x) ⟨hs, hx⟩
  obtain ⟨aa1, lIN, abp⟩ :=
    wvA
      hc hne hcover U hU O h fP hfP hdist (fun k => (G k).metric (-1)) V' A
      (hA.mono fun _ hk => hk.2) (pkX (-1) (by norm_num))
  obtain ⟨d, hd, hdiam⟩ :=
    RiemannianMetric.tpA
      (RiemannianMetric.Induced.aOU gV b hb.1 hb.2.1)
      gV aa1 (fun k => (G k).metric (-1)) hb.1 (fun _ _ _ => rfl)
      (hAV.mono fun _ hk => hk.contMDiff) (lIN.mono fun _ hk => hk.2)
      (fun q _ => by
        obtain ⟨c, hqc, hcd, _, hc0, _⟩ := abp q
        exact ⟨c, hqc, hcd, hc0⟩)
  obtain ⟨W, hW, hbW, C, hCpos, wvB⟩ :=
    RiemannianMetric.tpy gV aa1
      (fun k => (G k).metric (-1)) AV (fun k => AV k (b z₀)) hb.2.2.1
      (hAV.mono fun _ hk => hk.contMDiff) (lIN.mono fun _ hk => hk.2)
      (fun q _ => by
        obtain ⟨c, hqc, hcd, _, hc0, _⟩ := abp q
        exact ⟨c, hqc, hcd, hc0⟩) (by
        filter_upwards [hdiam] with k hk x hx
        obtain ⟨z, rfl⟩ := hx
        exact hk z z₀)
  have avF := adN.wvC
    U hU O (fun k => (G k).connection 0) h D hflat A
      (pkX 0 (by norm_num)) dwX hKV hO (hA.mono fun _ hk => hk.2)
  have hbmem (z : at4 p hc) :
      (b z : Quotient O.setoid) ∈ f ⁻¹' {a | alk hc a = 1} := by
    change alk hc (f (c2j hc fP hunit z)) = 1
    rw [show f (c2j hc fP hunit z) = z.val from
      congrArg Subtype.val (fTR hc fP hunit z)]
    exact z.property
  have hscalar : Tendsto (fun k => ((G k).connection 0).aF (AV k (b z₀)))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hdim : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
    filter_upwards [avF (ε / ((n + 2 : ℕ) : ℝ) ^ 2) (div_pos hε hdim)] with k hk
    rw [Real.dist_eq, sub_zero]
    calc
      |((G k).connection 0).aF (AV k (b z₀))| ≤
          ((n + 2 : ℕ) : ℝ) ^ 2 * ((G k).connection 0).iQ (AV k (b z₀)) :=
        ((G k).connection 0).bkD _
      _ < ((n + 2 : ℕ) : ℝ) ^ 2 * (ε / ((n + 2 : ℕ) : ℝ) ^ 2) :=
        mul_lt_mul_of_pos_left (hk _ (hbmem z₀)) hdim
      _ = ε := by field_simp
  obtain ⟨c, hcpos, hcd, τ, hτ, L, Φ, lC, wvD⟩ :=
    F.wu5 hC hcomplete yZ hK hbound
      hκ ark (by omega) t₀ ht₀ Q hQ (fun k => AV k (b z₀))
      (fun k => AV k '' W) hscalar (by
        filter_upwards [wvB] with k hk x hx
        obtain ⟨z, hz, rfl⟩ := hx
        exact hk z hz)
  let ρ := RiemannianMetric.bz2 (n + 2) 1 1 κ
  have hρ : 0 < ρ := RiemannianMetric.dyU (n + 2) 1
    (by norm_num) κ
  let W' : TopologicalSpace.Opens V' := ⟨W, hW⟩
  letI : Nonempty W' := ⟨⟨b z₀, hbW (mem_range_self z₀)⟩⟩
  let heW := Poincare.auM (𝓡 (n + 2)) W'
  let gW := gV.atF Subtype.val heW
  let jMz := fun k => (aa1 k).atF Subtype.val heW
  let bW : at4 p hc → W' := fun z => ⟨b z, hbW (mem_range_self z)⟩
  let uW : W' → ℝ := fun x => uV x
  have pkY : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 2)) ∞ bW := by
    intro z
    exact (ContMDiffAt.subtypeVal_comp_iff W' bW z).mp (hb.1 z)
  have pkZ (z) :
      (mfderiv (𝓡 (n + 2)) (𝓡 (n + 2)) (Subtype.val : W' → V') (bW z)).comp
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 2)) bW z) =
          mfderiv (𝓡 (n + 1)) (𝓡 (n + 2)) b z := by
    rw [← mfderiv_comp z (heW.mdifferentiable (by simp) (bW z))
      (pkY.mdifferentiable (by simp) z)]
    rfl
  have wvE : ∀ z, Function.Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + 2)) bW z) := by
    intro z v w hvw
    apply hb.2.1 z
    have h := congrArg (mfderiv (𝓡 (n + 2)) (𝓡 (n + 2))
      (Subtype.val : W' → V') (bW z)) hvw
    simpa only [← ContinuousLinearMap.comp_apply, pkZ] using h
  have huW := RiemannianMetric.pkW gV uV
    huV.1 huV.2.1 huV.2.2 W'
  have kHx : ∀ z, gW.inner (bW z)
      (gW.abj.gradient uW (bW z)) (gW.abj.gradient uW (bW z)) = 1 := by
    intro z
    change gW.abj.aiZ uW (bW z) = 1
    rw [huW.2.2]
    change 2 * c2h hc (fP (b z)) = 1
    rw [hb.2.2.2]
    norm_num
  have wvF : ∀ z (v w : TangentSpace (𝓡 (n + 1)) z),
      (btO hcover).inner z v w = gW.inner (bW z)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 2)) bW z v)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 2)) bW z w) := by
    intro z v w
    have hh := wvG hc hne hcover fP hfP hunit V' hKV hlocal z v w
    change (btO hcover).inner z v w = gV.inner (b z)
      (((mfderiv (𝓡 (n + 2)) (𝓡 (n + 2)) (Subtype.val : W' → V') (bW z)).comp
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 2)) bW z)) v)
      (((mfderiv (𝓡 (n + 2)) (𝓡 (n + 2)) (Subtype.val : W' → V') (bW z)).comp
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 2)) bW z)) w)
    rw [pkZ]
    exact hh
  have wvH := wvm gV aa1
    (fun x => by
      obtain ⟨e, hxe, he, hj, _, _⟩ := abp x
      exact ⟨e, hxe, he, hj⟩) W'
  let gC := ac3 gW c hcpos
  let lIP := fun k => ac3 (jMz (τ k)) c hcpos
  let gM := fun k => ac3 ((G (τ k)).metric (-1)) c hcpos
  have jg (k : ℕ) :
      (F.aCg (c * Q (τ k)) (mul_pos hcpos (hQ (τ k)))
        (t₀ - 1 / Q (τ k))
        (sub_nonpos.mpr (ht₀.trans (one_div_nonneg.mpr (hQ (τ k)).le)))).metric 0 =
        gM k :=
    F.wvj c hcpos (Q (τ k)) (hQ (τ k)) t₀ ht₀ _
  have pk0 : ∀ m T, IsCompact T → T ⊆ Metric.ball 0 (ρ / 4) → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m ((gM k).c7 (Φ k)))
      (iteratedFDeriv ℝ m (fun _ : EuclideanSpace ℝ (Fin (n + 2)) => innerSL ℝ))
      atTop T := by
    intro m T hT hsub
    simpa only [jg] using wvD m T hT hsub
  let AW : ℕ → W' → M := fun k x => AV (τ k) x
  have hAW : ∀ᶠ k in atTop, ContMDiff (𝓡 (n + 2)) (𝓡 (n + 2)) ∞ (AW k) := by
    filter_upwards [hτ.tendsto_atTop.eventually hAV] with k hk
    exact hk.contMDiff.comp heW.contMDiff
  have wvI : ∀ᶠ k in atTop, ∀ x v w,
      (lIP k).inner x v w = (gM k).inner (AW k x)
        (mfderiv (𝓡 (n + 2)) (𝓡 (n + 2)) (AW k) x v)
        (mfderiv (𝓡 (n + 2)) (𝓡 (n + 2)) (AW k) x w) := by
    filter_upwards [hτ.tendsto_atTop.eventually lIN] with k hk x v w
    rw [show AW k = AV (τ k) ∘ Subtype.val from rfl,
      mfderiv_comp x (hk.1.mdifferentiable (by simp) x.val)
        (heW.mdifferentiable (by simp) x)]
    change c * (aa1 (τ k)).inner x.val
      (mfderiv (𝓡 (n + 2)) (𝓡 (n + 2)) (Subtype.val : W' → V') x v)
      (mfderiv (𝓡 (n + 2)) (𝓡 (n + 2)) (Subtype.val : W' → V') x w) = _
    rw [hk.2]
    rfl
  have wvJ : ∀ x : W', ∃ e : OpenPartialHomeomorph W' (EuclideanSpace ℝ (Fin (n + 2))),
      x ∈ e.source ∧ IsLocalDiffeomorphOn (𝓡 (n + 2)) (𝓡 (n + 2)) ∞ e.symm e.target ∧
      ∀ m T, IsCompact T → T ⊆ e.target → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m ((lIP k).c7 e.symm))
        (iteratedFDeriv ℝ m (gC.c7 e.symm)) atTop T := by
    intro x
    obtain ⟨e, hxe, he, hj⟩ := wvH x
    refine ⟨e, hxe, he, ?_⟩
    intro m T hT hTe
    apply wvu (fun k => jMz (τ k)) gW c hcpos e.symm
      e.open_target he.contMDiffOn hTe m
    exact fun u hu => hτ.tendsto_atTop.eventually (hj m T hT hTe u hu)
  have hsource : ∀ k, (Φ k).source = Metric.ball 0 ρ := fun k => (lC k).1
  have htarget : ∀ k, (Φ k).target = (gM k).ball (AV (τ k) (b z₀)) ρ :=
    by
      intro k
      rw [← jg k]
      exact (lC k).2.1
  have pk1 : ∀ k x, x ∈ Metric.ball 0 ρ →
      (gM k).edist (AV (τ k) (b z₀)) (Φ k x) = ENNReal.ofReal ‖x‖ :=
    by
      intro k
      rw [← jg k]
      exact (lC k).2.2.2.2.2.2.2.1
  have lU : ∀ k (x : W'), AW k x ∈ (gM k).ball (AV (τ k) (b z₀)) (ρ / 8) := by
    intro k x
    rw [← jg k]
    exact (lC k).2.2.2.1 (mem_image_of_mem _ x.property)
  have pk2 (k : ℕ) (x : W') : AW k x ∈ (Φ k).target := by
    rw [htarget k]
    exact (lU k x).trans_le (ENNReal.ofReal_le_ofReal (by linarith : ρ / 8 ≤ ρ))
  have lIQ (k : ℕ) (x : W') : Φ k ((Φ k).symm (AW k x)) = AW k x :=
    (Φ k).right_inv (pk2 k x)
  have pk3 (k : ℕ) (x : W') : (Φ k).symm (AW k x) ∈ Metric.ball 0 (ρ / 8) := by
    have he := pk1 k ((Φ k).symm (AW k x))
      (hsource k ▸ (Φ k).map_target (pk2 k x))
    rw [lIQ] at he
    have hh := lU k x
    change (gM k).edist (AV (τ k) (b z₀)) (AW k x) < ENNReal.ofReal (ρ / 8) at hh
    rw [he, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)] at hh
    simpa only [Metric.mem_ball, dist_zero_right] using hh
  obtain ⟨υ, hυ, J, hJ, hJi, gqa, fai, dli⟩ :=
    wvn gC lIP gM AW (fun k => AV (τ k) (b z₀))
      hAW wvI wvJ Φ (by linarith : ρ / 8 < ρ / 4)
      (by linarith : ρ / 4 < ρ) hsource htarget pk1
      (Eventually.of_forall lU) pk0
  obtain ⟨fE, N, pk4, hfE, hN, wvK, kTD, kTE, wvL⟩ :=
    Poincare.Geometry.Riemannian.aIX.toa
      gW.abj hcpos hJ gqa huW.1 huW.2.1 pkY wvE kHx
  refine ⟨fE, N, hfE, hN, wvK, kTD, kTE, ?_, ?_⟩
  · intro x y
    have dMe (z : at4 p hc) : f (b z) = z.val :=
      congrArg Subtype.val (fTR hc fP hunit z)
    have hpair : Tendsto
        (fun k => (((G k).metric 0).edist (AV k (b x)) (AV k (b y))).toReal)
        atTop (𝓝 (dist x y)) := by
      have wvM : dist x y = dist (x.val : AsymptoticCone p hc) y.val := rfl
      rw [wvM]
      have hh := (aqI _ dwX hKV).tendsto_at (x := ((b x).val, (b y).val))
        ⟨hbmem x, hbmem y⟩
      change Tendsto
        (fun k => (((G k).metric 0).edist (AV k (b x)) (AV k (b y))).toReal)
        atTop (𝓝 (dist (f (b x)) (f (b y)))) at hh
      simpa only [dMe, Subtype.dist_eq] using hh
    have cgg : ∀ k t, t ≤ 0 → ∀ z,
        ((G k).connection t).aaO z := by
      intro k t ht z
      apply F.cJk
      exact yZ _
        ((add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg ht (hQ k).le)).trans ht₀) z
    have hcoeff : TendstoUniformlyOn
        (fun k => (gM (υ k)).c7 (Φ (υ k)))
        (fun _ : EuclideanSpace ℝ (Fin (n + 2)) => innerSL ℝ)
        atTop (Metric.closedBall 0 (ρ / 6)) := by
      have hh := pk0 0 (Metric.closedBall 0 (ρ / 6)) (isCompact_closedBall _ _)
        (Metric.closedBall_subset_ball (by linarith : ρ / 6 < ρ / 4))
      have hz := (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → EuclideanSpace ℝ (Fin (n + 2)))).comp_tendstoUniformlyOn hh
      have hz' : TendstoUniformlyOn
          (fun k => (gM k).c7 (Φ k))
          (fun _ : EuclideanSpace ℝ (Fin (n + 2)) => innerSL ℝ)
          atTop (Metric.closedBall 0 (ρ / 6)) := by
        simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using hz
      exact fun u hu => hυ.tendsto_atTop.eventually (hz' u hu)
    have hd : Tendsto
        (fun k => Real.sqrt c * (((G (τ (υ k))).metric 0).edist
          (AV (τ (υ k)) (b x)) (AV (τ (υ k)) (b y))).toReal)
        atTop (𝓝 (Real.sqrt c * dist x y)) :=
      tendsto_const_nhds.mul (hpair.comp (hτ.tendsto_atTop.comp hυ.tendsto_atTop))
    have hsep : Real.sqrt c * dist x y ≤ dist (J (bW x)) (J (bW y)) := by
      apply wvN
        (fun k => gM (υ k)) (fun k => Φ (υ k))
        (r := ρ / 6) (fun k => (Φ (υ k)).contMDiffOn.mono (by
          rw [hsource]
          exact Metric.ball_subset_ball (by linarith : ρ / 6 ≤ ρ)))
        hcoeff (dli (bW x)) (dli (bW y))
        (Eventually.of_forall fun k =>
          ⟨Metric.ball_subset_ball (by linarith : ρ / 8 ≤ ρ / 6) (pk3 (υ k) (bW x)),
            Metric.ball_subset_ball (by linarith : ρ / 8 ≤ ρ / 6) (pk3 (υ k) (bW y))⟩)
        hd
      refine Eventually.of_forall fun k => ?_
      rw [lIQ, lIQ]
      have hh := wvv hC
        (G (τ (υ k))) (cgg (τ (υ k)))
        (AV (τ (υ k)) (b x)) (AV (τ (υ k)) (b y))
      simpa only [gM, beT, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using
          mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg c)
    rw [pk4 x, pk4 y, dist_smul₀, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hcpos))]
    have yT := (Real.sqrt_pos.mpr hcpos).ne'
    simpa only [← mul_assoc, inv_mul_cancel₀ yT, one_mul] using
      mul_le_mul_of_nonneg_left hsep (inv_nonneg.mpr (Real.sqrt_nonneg c))
  · intro z v w
    exact (wvF z v w).trans (wvL z v w)
end PoincareMT.bY
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
theorem apL.qiT
    {S : akq 3 M} (G : apL S)
    (hP : byO.{u}) :
    Nonempty (ezd S G) := by
  classical
  by_cases hc : CompactSpace M
  · letI : CompactSpace M := hc
    obtain ⟨C⟩ := G.qjy hP.curvature
    exact ⟨.edK C⟩
  · obtain ⟨x, v, w, hv, hw, hvw, hzero⟩ := S.zez hP hc
    exact zhK
      (G.zhL hP x v w hv hw hvw hzero)
theorem akq.zi8
    (S : akq 3 M)
    (hP : byO.{u}) :
    Nonempty (qh2 S) := by
  obtain ⟨G⟩ := gMT S
  obtain ⟨model⟩ := G.qiT hP
  exact ⟨⟨⟨G, model⟩⟩⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
theorem xDp
    {F : kW.{u}} {T q : ℝ} (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6)
    {I : Set ℝ} {V : Set (F.event T hT).terminal.carrier}
    (e : rJ F (F.event T hT).terminal T q I V)
    (hV : IsOpen V) (hzero : (0 : ℝ) ∈ I)
    (abH : V ⊆ ((F.event T hT).vP i).b9.region
      (-((F.event T hT).vP i).b9.epsilon⁻¹) 0)
    (hmap : ∀ x, HEq (e.forward 0 hzero x)
      ((F.event T hT).abT.map ((F.event T hT).aaA.inverse x))) :
    ∃ D : Qo (𝓡 3) (𝓡 3)
        (F.event T hT).terminal.carrier (F.slice T).carrier ∞,
      D.source = V ∧
      (∀ x, HEq (D x) (e.forward 0 hzero x)) ∧
      (∀ x, D x = (F.event T hT).abT.map ((F.event T hT).aaA.inverse x)) ∧
      ∀ x ∈ V, ∀ v w : Ql (𝓡 3) x,
        (F.metric T).inner (D x)
          (mfderiv (𝓡 3) (𝓡 3) D x v) (mfderiv (𝓡 3) (𝓡 3) D x w) =
            (F.event T hT).ani.inner x v w := by
  let chart := rH.aWD e hV 0 hzero
  let lZ1 (t : ℝ) (ht : T + 0 / q = t) :
      Qo (𝓡 3) (𝓡 3)
        (F.event T hT).terminal.carrier (F.slice t).carrier ∞ :=
    Eq.ndrec (motive := fun r => Qo (𝓡 3) (𝓡 3)
      (F.event T hT).terminal.carrier (F.slice r).carrier ∞) chart ht
  have hsource (t : ℝ) (ht : T + 0 / q = t) : (lZ1 t ht).source = V := by
    cases ht
    rfl
  have hpoint (t : ℝ) (ht : T + 0 / q = t) (x : (F.event T hT).terminal.carrier) :
      HEq (lZ1 t ht x) (e.forward 0 hzero x) := by
    cases ht
    rfl
  let D := lZ1 T (by simp only [zero_div, add_zero])
  have hD (x : (F.event T hT).terminal.carrier) :
      D x = (F.event T hT).abT.map ((F.event T hT).aaA.inverse x) :=
    eq_of_heq ((hpoint T _ x).trans (hmap x))
  refine ⟨D, hsource T _, hpoint T _, hD, ?_⟩
  intro x hx v w
  have hfun : (D : (F.event T hT).terminal.carrier → (F.slice T).carrier) =
      (F.event T hT).abT.map ∘ (F.event T hT).aaA.inverse := funext hD
  rw [hfun]
  exact pJ2 hT i (abH hx) v w
theorem xDt
    {F : kW.{u}} {T A : ℝ} (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6)
    (initial : asT F T hT i A)
    {U : Set cZ} (hU : IsOpen U)
    (hsource : U ⊆ F.n5.metric.ball 0 A)
    (kO : ∀ x ∈ U, initial.chart x ∉ ((F.event T hT).caps i).carrier)
    (D : Qo (𝓡 3) (𝓡 3)
      (F.event T hT).terminal.carrier (F.slice T).carrier ∞)
    (hD : ∀ x, D x = (F.event T hT).abT.map
      ((F.event T hT).aaA.inverse x))
    (w7 : MapsTo (a0Y initial) U D.source) :
    IsOpen (initial.chart '' U) ∧ initial.chart '' U ⊆ D.target ∧
      ∀ x ∈ U, D (a0Y initial x) = initial.chart x ∧
        D.symm (initial.chart x) = a0Y initial x := by
  have hopen : IsOpen (initial.chart '' U) :=
    Poincare.ev4 hU
      (initial.a4n.mono hsource)
      (initial.yF.mono (image_subset_range _ _))
      (initial.tA.mono hsource)
  have hpoint (x : cZ) (hx : x ∈ U) :
      D (a0Y initial x) = initial.chart x := by
    have hr := eU7 hT i initial (hsource hx) (kO x hx)
    have hreg := (F.event T hT).bjp (interior_subset hr.2.1)
    rw [hD, a0Y, (F.event T hT).aaA.tA hreg,
      (F.event T hT).abT.z7 (interior_subset hr.1)]
  refine ⟨hopen, ?_, fun x hx => ⟨hpoint x hx, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [← hpoint x hx]
    exact D.map_source (w7 hx)
  · rw [← hpoint x hx]
    exact D.left_inv (w7 hx)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
theorem xAf
    (g0 : k5) (gamma : ℝ)
    (kN : 0 < gamma) (cQ : gamma ≤ 1 / 1200) :
    ∃ Lambda adu aeY : ℝ,
      1 < Lambda ∧ Lambda < 1001 / 1000 ∧ 0 < adu ∧ 0 < aeY ∧
      (∀ delta : ℝ, 0 ≤ delta → delta ≤ aeY →
        Real.sqrt (1 + delta) ≤ Lambda ∧ 1 ≤ (1 - delta) * Lambda ^ 2) ∧
      (∀ eta : ℝ, eta ≤ adu → 1 ≤ (1 - eta) * Lambda ^ 2) ∧
      ∀ (F : kW.{u}), F.n5 = g0 →
      ∀ (t : ℝ) (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
      ∀ (i : Fin (F.event t hT).w6)
        (S : anL F.n5) (A eta : ℝ) (J : Set ℝ)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
          ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
        (initial : asT F t hT i A),
        atT F S A eta e initial.chart →
        ∀ hzero : (0 : ℝ) ∈ J,
          (∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
            HEq (e.forward 0 hzero y) y) →
          0 < eta → eta ≤ adu → ((F.event t hT).vP i).b9.epsilon ≤ aeY →
        ∀ (atlas : a4w) (v : ℝ) (z : cZ)
          (N : a6W atlas S v gamma z
            (Icc (-v * (S.connection v).aF z) 0)),
          Disjoint N.patch.carrier
            {y | F.n5.metric.edist 0 y ≤
              ENNReal.ofReal (F.n5.s9.radius + 4)} →
          v * (S.connection v).aF z < 1 + gamma →
        ∀ x ∈ F.n5.metric.ball 0 A, x ∈ N.patch.carrier →
          |(N.patch.inverse x).2| ≤ 1 →
          initial.chart x ∉ ((F.event t hT).caps i).carrier ∧
          (((F.event t hT).vP i).b9.dD
            (a0Y initial x)).2 + 2 * gamma⁻¹ / 3 < 0 := by
  have hL : (1200 : ℝ) ≤ gamma⁻¹ := by
    have h := inv_anti₀ kN cQ
    norm_num at h
    exact h
  obtain ⟨Lambda, xGX, aeY, aA9, gHT, xGY, aPB,
    hdelta, jh, o8⟩ := xD0
      g0.s9.radius gamma⁻¹ g0.s9.radius_pos hL
  obtain ⟨lYz, lYA, xGZ⟩ :=
    pJb g0
  let adu := min xGX lYz
  have aqQ : 0 < adu := lt_min xGY lYA
  refine ⟨Lambda, adu, aeY, aA9, gHT, aqQ, aPB, hdelta,
    (fun eta he => jh eta (he.trans (min_le_left _ _))), ?_⟩
  intro F z5 t hT hn i S A eta J e initial comparison hzero hbase
    pLj auU aGb atlas v z N hdisjoint tO x hx hxN ju
  let old := ((F.event t hT).vP i).b9
  let c := (old.dD (a0Y initial x)).2
  have hh : 0 < F.parameters.h t := (F.event t hT).chg i ▸ old.iO
  have exa : 0 < Lambda := zero_lt_one.trans aA9
  have aed := jh eta (auU.trans (min_le_left _ _))
  have yT := (hdelta old.epsilon old.epsilon_pos.le aGb).1
  have hrad : F.n5.s9.radius = g0.s9.radius :=
    congrArg (fun g : k5 => g.s9.radius) z5
  have acH := pI8 N cQ hdisjoint tO hxN ju
  have xG0 : ENNReal.ofReal (F.n5.s9.radius + 104) ≤
      F.n5.metric.edist 0 x :=
    (ENNReal.ofReal_le_ofReal (by linarith only [hL])).trans acH
  have kO := xGZ F z5 t hT i S A eta J e initial comparison
    hzero hbase hh pLj (auU.trans (min_le_right _ _)) x hx xG0
  have hret := eU7 hT i initial hx kO
  have hc : c < 0 := hret.2.2.2.2
  have aar := xET hT i initial hx kO
  have yQ := pKJ initial.A_pos e initial comparison
    hzero hbase hh pLj exa aed hx
  have pLk := ENNReal.toReal_mono ENNReal.ofReal_ne_top aar
  rw [ENNReal.toReal_ofReal (mul_nonneg hh.le
    (show 0 ≤ F.n5.s9.radius + 5 +
        Real.sqrt (1 + old.epsilon) * |c| by
      have h := mul_nonneg (Real.sqrt_nonneg (1 + old.epsilon)) (abs_nonneg c)
      linarith only [h, F.n5.s9.radius_pos]))] at pLk
  have fXP := ENNReal.toReal_mono (F.n5.metric.edist_ne_top 0 x) acH
  rw [ENNReal.toReal_ofReal (by linarith only
    [hL, F.n5.s9.radius_pos]), hrad] at fXP
  refine ⟨kO, ?_⟩
  change c + 2 * gamma⁻¹ / 3 < 0
  by_contra hnot
  have habs : |c| ≤ 2 * gamma⁻¹ / 3 := by
    rw [abs_of_neg hc]
    linarith only [le_of_not_gt hnot]
  have j4 : (F.n5.metric.edist 0 x).toReal ≤
      Lambda * (g0.s9.radius + 5 + Lambda * (2 * gamma⁻¹ / 3)) := by
    calc
      _ ≤ Lambda * (F.parameters.h t)⁻¹ *
          ((F.metric t).edist ((F.event t hT).caps i).tip (initial.chart x)).toReal := yQ
      _ ≤ Lambda * (F.parameters.h t)⁻¹ *
          (F.parameters.h t * (F.n5.s9.radius + 5 +
            Real.sqrt (1 + old.epsilon) * |c|)) :=
        mul_le_mul_of_nonneg_left pLk
          (mul_nonneg exa.le (inv_pos.mpr hh).le)
      _ = Lambda * (g0.s9.radius + 5 + Real.sqrt (1 + old.epsilon) * |c|) := by
        rw [hrad]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul yT habs (abs_nonneg c) exa.le) _)
        exa.le
  exact (not_lt_of_ge (fXP.trans j4)) o8
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem pJR
    {F : kW.{u}} {t : ℝ} (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    {A r W : ℝ} (initial : asT F t hT i A)
    (hr : 0 < r) (hW : 0 < W) (hA : r + 2 < A)
    {x : cZ} (hx : x ∈ F.n5.metric.ball 0 r)
    (kO : initial.chart x ∉ ((F.event t hT).caps i).carrier)
    (aby : (((F.event t hT).vP i).b9.dD
      (a0Y initial x)).2 + W < 0)
    (hdelta : 4 * r + W + 4 < ((F.event t hT).vP i).b9.epsilon⁻¹) :
    let N := ((F.event t hT).vP i).b9
    let y := a0Y initial x
    let c := (N.dD y).2
    let R := 4 * r + W + 3
    let V := N.region (c - W) (c + W)
    IsOpen V ∧ y ∈ V ∧ V.Nonempty ∧
      V ⊆ N.region (-N.epsilon⁻¹) 0 ∧ V ⊆ N.region (-R) R := by
  let N := ((F.event t hT).vP i).b9
  let y := a0Y initial x
  let c := (N.dD y).2
  let R := 4 * r + W + 3
  let V := N.region (c - W) (c + W)
  have hxA : x ∈ F.n5.metric.ball 0 A :=
    hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hA]))
  have hy : y ∈ N.region (-N.epsilon⁻¹) 0 :=
    (eU7 hT i initial hxA kO).2.2
  have ju : |c| < 4 * r := pKP hT i initial hr hA hx kO
  have rP := abs_lt.mp ju
  have hyV : y ∈ V := ⟨hy.1, by dsimp only [c]; constructor <;> linarith only [hW]⟩
  refine ⟨M36.bXK N _ _, hyV, ⟨y, hyV⟩, ?_, ?_⟩
  · intro p hp
    refine ⟨hp.1, ?_, hp.2.2.trans aby⟩
    change -N.epsilon⁻¹ < (N.dD p).2
    have hlo : -N.epsilon⁻¹ < c - W := by linarith only [rP.1, hdelta]
    exact hlo.trans hp.2.1
  · intro p hp
    refine ⟨hp.1, ?_, ?_⟩
    · change -R < (N.dD p).2
      have hlo : -R < c - W := by dsimp only [R]; linarith only [rP.1]
      exact hlo.trans hp.2.1
    · change (N.dD p).2 < R
      have hhi : c + W < R := by dsimp only [R]; linarith only [rP.2]
      exact hp.2.2.trans hhi
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Filter Set
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {S : aew.{u}} {H : ℝ≥0∞}
  (G : ab9 S (acV H))
private local instance afik :
    Qa G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance afil :
    Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afim :
    Qd (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
private local instance afin :
    T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
local notation "U" => (fun m : ℕ => TopologicalSpace.Opens.mk
  (G.exhaustion.space m) (G.exhaustion.ak0 m))
theorem xPA (h04 : kD.{u})
    (t : ℝ) (ht : t ∈ acV H)
    (x : G.limit.rS.carrier) (v : E) :
    (G.limit.flow.metric 0).inner x v v ≤ (G.limit.flow.metric t).inner x v v := by
  have hJ : Icc t 0 ⊆ acV H :=
    G.limit.flow.interval.out ht G.limit.zero_mem
  have hanti := G.limit.flow.irG
    (convex_Icc t 0) hJ x v
    (fun s hs => (jVb h04 G.limit s (hJ hs) x v).1)
  exact hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
theorem xOO (h04 : kD.{u})
    (hfinite : H ≠ ⊤) (d : ℕ → ℝ) (hd : ∀ m, 0 < d m)
    (A : ∀ m, bY 3 (U m) (Ioo (-H.toReal - d m / 8) (-H.toReal + d m / 4)))
    (gE : RiemannianMetric 3 G.limit.rS.carrier)
    (ao4 : ∀ m (x : U m) (v w : E),
      ((A m).metric (-H.toReal)).inner x v w =
        gE.inner x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x w))
    (hold : ∀ m t, t ∈ Ioo (-H.toReal - d m / 8) (-H.toReal + d m / 4) →
      t ∈ acV H → ∀ (x : U m) (v w : E),
        ((A m).metric t).inner x v w =
          (G.limit.flow.metric t).inner x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x w)) :
    (∀ (x : G.limit.rS.carrier) (v : E),
      (G.limit.flow.metric 0).inner x v v ≤ gE.inner x v v) ∧ mC gE := by
  have hH : 0 < H := by simpa using G.limit.zero_mem.2
  have hT := ecM hH hfinite
  have afR (x : G.limit.rS.carrier) (v : E) :
      (G.limit.flow.metric 0).inner x v v ≤ gE.inner x v v := by
    have hx : x ∈ ⋃ m, G.exhaustion.space m := by
      rw [G.exhaustion.bDj]
      exact mem_univ x
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    let y : U m := ⟨x, hm⟩
    have ht0 : -H.toReal ∈ Ioo (-H.toReal - d m / 8) (-H.toReal + d m / 4) :=
      ⟨by linarith [hd m], by linarith [hd m]⟩
    have hcont := ((A m).equation (-H.toReal) ht0 y v v).hasDerivAt
      (isOpen_Ioo.mem_nhds ht0)
    have hlim : Tendsto (fun t => ((A m).metric t).inner y v v) (𝓝[>] (-H.toReal))
        (𝓝 (((A m).metric (-H.toReal)).inner y v v)) :=
      hcont.continuousAt.mono_left nhdsWithin_le_nhds
    have hbound : ∀ᶠ t in 𝓝[>] (-H.toReal),
        (G.limit.flow.metric 0).inner x v v ≤ ((A m).metric t).inner y v v := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht0),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (neg_lt_zero.mpr hT)),
        self_mem_nhdsWithin] with t htJ aOw dUZ
      have aR4 : t ∈ acV H := by
        rw [chS hfinite]
        exact ⟨dUZ, aOw.le⟩
      have yA := hold m t htJ aR4 y v v
      simp only [Poincare.Geometry.Manifold.ahV.bVA]
        at yA
      rw [yA]
      exact xPA G h04 t aR4 x v
    have h := ge_of_tendsto hlim hbound
    have yA := ao4 m y v v
    simp only [Poincare.Geometry.Manifold.ahV.bVA]
      at yA
    exact h.trans_eq yA
  refine ⟨afR, RiemannianMetric.lRE
    (G.limit.flow.metric 0) gE (G.limit.complete 0 G.limit.zero_mem)
    (C := 1) zero_lt_one ?_⟩
  intro x v
  change Real.sqrt ((G.limit.flow.metric 0).inner x v v) ≤
    1 * Real.sqrt (gE.inner x v v)
  simpa only [one_mul] using Real.sqrt_le_sqrt (afR x v)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je wI
private theorem xJX
    (S : afB.{u}) (p : afC S.constants)
    {A nO : ℝ} (hA : 1 ≤ A) (aqL : 0 < nO)
    (params : dqM S p (nO / (8 * A))) :
    3 * params.bXV < nO ^ 2 / (32 * A) := by
  have agt : 0 < A := zero_lt_one.trans_le hA
  have id0 : params.bXV ≤ nO ^ 2 / (256 * A ^ 2) := by
    convert params.jUU using 1
    field_simp
    ring
  have abK := (le_div_iff₀ (by positivity : 0 < 256 * A ^ 2)).mp id0
  have hAA : A ≤ A ^ 2 := by nlinarith only [hA]
  have acM := mul_le_mul_of_nonneg_left hAA params.cvc.le
  have hprod := mul_pos params.cvc agt
  apply (lt_div_iff₀ (by positivity : 0 < 32 * A)).mpr
  nlinarith only [abK, acM, hprod, sq_pos_of_pos aqL]
theorem xJO
    (P : alX.{u}) (S : afB.{u})
    (N : aKm S)
    (p : afC S.constants) (hp : S.avL p) :
    ∃ k : ℝ, 0 < k ∧ ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        cutoff ≤ (Classical.choice (N.induction p hp)).cutoff nO ∧
        ∀ (F : kW.{u}) (O : adG F),
          a4C p nO cutoff F O →
          ∀ T : ℝ, T ∈ Ico (wO p.i) O.H →
            ∀ x : (F.slice T).carrier, ∀ r : ℝ, 0 < r → r ≤ p.setup.epsilon →
              ∀ test : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
                ((F.metric T).ball x r),
                (∀ hs y, y ∈ (F.metric T).ball x r → HEq (test.forward 0 hs y) y) →
                (∀ s hs y, y ∈ (F.metric T).ball x r →
                  (F.connection (T + s / 1)).iQ
                    (test.forward s hs y) ≤ r⁻¹ ^ 2) →
                ENNReal.ofReal (k * r ^ 3) ≤
                  m7 (F.metric T) ((F.metric T).ball x r) := by
  classical
  obtain ⟨k0, hk0, l04⟩ := xJY P S N p hp
  obtain ⟨A, fnB, hA, ixB, ixC⟩ := xJZ P S N p hp
  obtain ⟨pMK, xJ0, retained⟩ := xJE P S p hp
  let k := min k0 (min fnB pMK)
  refine ⟨k, lt_min hk0 (lt_min ixB xJ0), ?_⟩
  intro nO aqL akr
  let rho := nO / (8 * A)
  have agt : 0 < A := zero_lt_one.trans_le hA
  have jD : 0 < rho := div_pos aqL (mul_pos (by norm_num) agt)
  obtain ⟨params⟩ := jUT S p jD
  have xJ1 := xJX S p hA aqL params
  obtain ⟨aeY, aPB, d7j, l05, xJ2⟩ := l04 nO aqL akr
  obtain ⟨pML, xJ3, _hlastYoung, ixD⟩ := ixC nO aqL akr
  obtain ⟨pMM, xJ4, _hlastRetained, xJ5⟩ :=
    retained nO rho aqL akr jD params
  let cutoff := min aeY (min pML pMM)
  have ceI : cutoff ≤ aeY := min_le_left _ _
  have xJ6 : cutoff ≤ pML := (min_le_right _ _).trans (min_le_left _ _)
  have xJ7 : cutoff ≤ pMM := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cutoff, lt_min aPB (lt_min xJ3 xJ4),
    ceI.trans d7j, ceI.trans l05, ?_⟩
  intro F O inputs T hTO x r hr b61 test agZ kq
  have hT : 0 < T := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 32)
    (bro p.i)).trans_le hTO.1
  have fYv : T ∈ abg O := ⟨hT.le, hTO.2⟩
  have hTF := O.adn fYv
  have hmono (k' : ℝ) (hle : k ≤ k')
      (hv : ENNReal.ofReal (k' * r ^ 3) ≤
        m7 (F.metric T) ((F.metric T).ball x r)) :
      ENNReal.ofReal (k * r ^ 3) ≤
        m7 (F.metric T) ((F.metric T).ball x r) :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle (pow_nonneg hr.le 3))).trans hv
  rcases xJ2 F O (inputs.cb3 ceI) T fYv hTO.1 x r hr b61
      test agZ kq with z9 | ⟨_hrSmall, _hhigh, _hcomponent, mo⟩
  · exact hmono k0 (min_le_left _ _) z9
  · have apn : x ∈ (F.metric T).ball x r := by
      let : Bundle.RiemannianBundle (Ql (𝓡 3) : (F.slice T).carrier → Type _) :=
        ⟨(F.metric T).toRiemannianMetric⟩
      change Manifold.riemannianEDist (𝓡 3) x x < ENNReal.ofReal r
      simpa only [Manifold.riemannianEDist_self] using ENNReal.ofReal_pos.mpr hr
    have hs0 : -r ^ 2 / 8 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hr))
      (by norm_num)
    have hsub : Icc (-r ^ 2 / 8) 0 ⊆ Icc (-r ^ 2) 0 :=
      Icc_subset_Icc (by nlinarith [sq_nonneg r]) le_rfl
    have ko : Icc (T + (-r ^ 2 / 8)) T ⊆ abg O := by
      intro t ht
      have u7 : t - T ∈ Icc (-r ^ 2 / 8) 0 :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have htF : t ∈ F.vO := by
        simpa only [div_one, add_sub_cancel] using
          test.afN (mem_image_of_mem _ (hsub u7))
      exact ⟨F.ao7 htF, ht.2.trans_lt hTO.2⟩
    have gIp : auT F T x := by
      have ecI : (0 : ℝ) ∈ Icc (-r ^ 2) 0 := ⟨by nlinarith [sq_nonneg r], le_rfl⟩
      have h := mo 0 ecI (by linarith only [hs0])
      have hx := agZ ecI x apn
      have hpoint : (⟨T + 0 / 1, test.forward 0 ecI x⟩ :
          (t : ℝ) × (F.slice t).carrier) = ⟨T, x⟩ :=
        Sigma.ext (by simp) hx
      exact (congrArg (fun q : (t : ℝ) × (F.slice t).carrier =>
        auT F q.1 q.2) hpoint).mp h
    have dUV := mo (-r ^ 2 / 8) (hsub ⟨le_rfl, hs0.le⟩) le_rfl
    obtain ⟨U, _hU, hcompact, hconnected, hxU, b, hb, e, dFg, birth⟩ :=
      jUR F hTF x
    have fnC := l0T P.m04 inputs.a6U
      hsub ko test agZ x apn hs0.le dUV U hcompact hconnected hxU
      e hb.2 dFg birth
    obtain ⟨a, ha, G, d, agree, fnD, cnP, nonnegative, before, dUU⟩ :=
      jUV P (fnC.trans_lt hs0) U hcompact hconnected
        ⟨x, hxU⟩ e dFg gIp
    have ixE := l0V hsub test agZ x apn
      hs0.le dUV U hxU e dFg fnC before
    by_cases aRM : -a ≤ nO ^ 2 / (32 * A)
    · have auN : Icc (T + a) T ⊆ abg O := by
        intro t ht
        exact ⟨by linarith [hb.1, ha.1, ht.1], ht.2.trans_lt hTO.2⟩
      have hbound : -a ≤ nO ^ 2 / 32 := aRM.trans
        (div_le_div_of_nonneg_left (sq_nonneg nO) (by norm_num) (by linarith only [hA]))
      have azm : nO ≤ 1 / 200 := akr.trans
        ((p.bd5 _).trans (p.setup.a3g.trans (min_le_left _ _)))
      have ixF : 0 < T + a / 1 := by
        have hTi := bro p.i
        simp only [div_one]
        nlinarith only [hbound, azm, aqL, hTi, hTO.1]
      have eVp := jUW U hcompact hconnected e d hb.2
        agree dUU birth
      have ahL := fun y : U => (eVp ⟨le_rfl, ha.2.le⟩ y).resolve_left
        (ne_of_gt ixF)
      exact hmono fnB ((min_le_right _ _).trans (min_le_left _ _))
        (ixD F O (inputs.cb3 xJ6) T a ha.2 aRM hTO auN U
          hcompact hconnected d fnD G (fun s hs y => (cnP s hs y).1)
          (fun s hs y => (cnP s hs y).2.1) (fun s hs y => (cnP s hs y).2.2)
          nonnegative ⟨le_rfl, ha.2.le⟩ ahL ⟨x, hxU⟩ r hr
          (by linarith only [ixE]) test agZ kq)
    · have aoM : a < -3 * params.bXV := by
        linarith only [lt_of_not_ge aRM, xJ1]
      exact hmono pMK ((min_le_right _ _).trans (min_le_right _ _))
        (xJ5 F O (inputs.cb3 xJ7) T hT hTF fYv hTO.1
          x gIp r hr b61 test agZ kq a
          ⟨hb.1.trans ha.1, ha.2.le⟩ U hcompact hxU d fnD aoM)
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
private theorem ydh (N : d9 g)
    {a b : ℝ} (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹)
    {S : Set M} (hS : IsPreconnected S) (nZ : (S ∩ N.region a b).Nonempty)
    (q7 : ∀ q : aZ,
      N.cO (q, a) ∉ S ∧ N.cO (q, b) ∉ S) : S ⊆ N.region a b := by
  let K := N.cO '' (univ ×ˢ Icc a b)
  have hK : Qj K := N.aOz ha hb
  have hreg : N.region a b ⊆ K := by
    intro x hx
    exact ⟨N.dD x, ⟨mem_univ _, hx.2.1.le, hx.2.2.le⟩,
      N.aif hx.1⟩
  apply hS.subset_of_closure_inter_subset (N.a5F a b) nZ
  rintro x ⟨hx, hxS⟩
  obtain ⟨z, hz, rfl⟩ := closure_minimal hreg hK.isClosed hx
  have aVF : z ∈ N.acG :=
    ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
  have hza : a < z.2 := lt_of_le_of_ne hz.2.1 (by
    intro heq
    have bgZ : z = (z.1, a) := Prod.ext rfl heq.symm
    exact (q7 z.1).1 (bgZ ▸ hxS))
  have hzb : z.2 < b := lt_of_le_of_ne hz.2.2 (by
    intro heq
    have bgZ : z = (z.1, b) := Prod.ext rfl heq
    exact (q7 z.1).2 (bgZ ▸ hxS))
  refine ⟨N.acj aVF, ?_⟩
  simpa only [N.aib aVF] using And.intro hza hzb
theorem ydi
    (N P : d9 g) (hN : N.epsilon ≤ 1 / 200) (heq : P.epsilon = N.epsilon)
    {x : M} (ag8 : x ∈ frontier N.carrier)
    (hx : x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹))
    (hxP : x ∈ P.lK) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      {y : M | y ∈ P.carrier ∧ -(3 / 40 : ℝ) * N.epsilon⁻¹ < σ * (P.dD y).2 ∧
        σ * (P.dD y).2 < -(13 / 200 : ℝ) * N.epsilon⁻¹} ⊆
          N.region ((51 / 100 : ℝ) * N.epsilon⁻¹) ((99 / 100 : ℝ) * N.epsilon⁻¹) := by
  obtain ⟨σ, hσ, ju⟩ := N.yda
    P hN heq ag8 hx hxP
  have aiw := N.l70
    P hN heq ⟨x, hx, hxP⟩
  let R := N.epsilon⁻¹
  have hR : 0 < R := inv_pos.mpr N.epsilon_pos
  have pef : (200 : ℝ) ≤ R := by
    change 200 ≤ N.epsilon⁻¹
    rw [inv_eq_one_div]
    apply (le_div_iff₀ N.epsilon_pos).mpr
    linarith
  let A := (51 / 100 : ℝ) * R
  let B := (99 / 100 : ℝ) * R
  let S : Set M := {y | y ∈ P.carrier ∧ -(3 / 40 : ℝ) * R < σ * (P.dD y).2 ∧
    σ * (P.dD y).2 < -(13 / 200 : ℝ) * R}
  have hA : A ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
    change R / 2 < (51 / 100 : ℝ) * R ∧ (51 / 100 : ℝ) * R < R
    constructor <;> linarith
  have hB : B ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
    change R / 2 < (99 / 100 : ℝ) * R ∧ (99 / 100 : ℝ) * R < R
    constructor <;> linarith
  have hAB : A < B := by dsimp [A, B]; linarith
  have gJV (q : aZ) :
      σ * (P.dD (N.cO (q, A))).2 < -(3 / 40 : ℝ) * R := by
    have h := (ju q A hA).2
    change _ ≤ -(1 / 4 : ℝ) * (R - (51 / 100 : ℝ) * R) + 9 at h
    linarith
  have jjr (q : aZ) :
      -(13 / 200 : ℝ) * R < σ * (P.dD (N.cO (q, B))).2 := by
    have h := (ju q B hB).1
    change -(3 / 2 : ℝ) * (R - (99 / 100 : ℝ) * R) - 9 ≤ _ at h
    linarith
  have hS : IsPreconnected S := by
    rcases hσ with rfl | rfl
    · have hSe : S = P.region (-(3 / 40 : ℝ) * R) (-(13 / 200 : ℝ) * R) := by
        ext y
        simp only [S, region, mem_ofPred_eq, one_mul]
      rw [hSe]
      apply (P.aXh ?_ ?_ ?_).2
      · rw [heq]; change -R ≤ -(3 / 40 : ℝ) * R; linarith
      · rw [heq]; change -(13 / 200 : ℝ) * R ≤ R; linarith
      · linarith
    · have hSe : S = P.region ((13 / 200 : ℝ) * R) ((3 / 40 : ℝ) * R) := by
        ext y
        simp only [S, region, mem_ofPred_eq, neg_one_mul]
        constructor <;> rintro ⟨hy, h₁, h₂⟩ <;> refine ⟨hy, ?_, ?_⟩ <;> linarith
      rw [hSe]
      apply (P.aXh ?_ ?_ ?_).2
      · rw [heq]; change -R ≤ (13 / 200 : ℝ) * R; linarith
      · rw [heq]; change (3 / 40 : ℝ) * R ≤ R; linarith
      · linarith
  refine ⟨σ, hσ, ?_⟩
  apply N.ydh
    (by change -R < (51 / 100 : ℝ) * R; linarith) hB.2 hS
  · let q := (N.dD N.center).1
    let f : ℝ → ℝ := fun t => σ * (P.dD (N.cO (q, t))).2
    have hdom (s : ℝ) (hs : s ∈ Icc A B) : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      exact ⟨by change -R < s; linarith [hA.1, hs.1], hs.2.trans_lt hB.2⟩
    have hmem (s : ℝ) (hs : s ∈ Icc A B) : N.cO (q, s) ∈ P.carrier := by
      apply aiw
      apply subset_closure
      have hd : (q, s) ∈ N.acG := ⟨mem_univ _, hdom s hs⟩
      refine ⟨N.acj hd, ?_⟩
      rw [N.aib hd]
      exact ⟨hA.1.trans_le hs.1, hs.2.trans_lt hB.2⟩
    have hf : Qi f (Icc A B) := continuousOn_const.mul
      (fun s hs => (P.iof N q (hdom s hs)
        (hmem s hs)).continuousAt.continuousWithinAt)
    have hfa : f A < -(7 / 100 : ℝ) * R := by
      have h := gJV q
      change σ * (P.dD (N.cO (q, A))).2 < _
      linarith
    have hfb : -(7 / 100 : ℝ) * R < f B := by
      have h := jjr q
      change _ < σ * (P.dD (N.cO (q, B))).2
      linarith
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hAB.le hf ⟨hfa.le, hfb.le⟩
    have hAs : A < s := lt_of_le_of_ne hs.1 (by
      intro he
      subst s
      exact hfa.ne hfs)
    have hsB : s < B := lt_of_le_of_ne hs.2 (by
      intro he
      subst s
      exact hfb.ne' hfs)
    refine ⟨N.cO (q, s), ⟨hmem s hs, ?_, ?_⟩,
      N.acj ⟨mem_univ _, hdom s hs⟩, ?_⟩
    · change -(3 / 40 : ℝ) * R < f s
      rw [hfs]
      linarith
    · change f s < -(13 / 200 : ℝ) * R
      rw [hfs]
      linarith
    · rw [N.aib ⟨mem_univ _, hdom s hs⟩]
      exact ⟨hAs, hsB⟩
  · intro q
    exact ⟨fun hy => (gJV q).not_gt hy.2.1,
      fun hy => (jjr q).not_gt hy.2.2⟩
theorem yc2
    (N P : d9 g) (hN : N.epsilon ≤ 1 / 200) (heq : P.epsilon = N.epsilon)
    {x : M} (ag8 : x ∈ frontier N.carrier)
    (hx : x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹))
    (hxP : x ∈ P.lK) :
    ∃ a : ℝ, |a| = (7 / 100 : ℝ) * N.epsilon⁻¹ ∧
      a ∈ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹ ∧
      range (fun q : aZ => P.cO (q, a)) ⊆
        N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
  obtain ⟨σ, hσ, hsub⟩ := N.ydi
    P hN heq ag8 hx hxP
  have hR : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  let a := -σ * (7 / 100 : ℝ) * N.epsilon⁻¹
  have ha : a ∈ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹ := by
    rw [heq]
    dsimp [a]
    rcases hσ with rfl | rfl <;> constructor <;> nlinarith
  refine ⟨a, ?_, ha, ?_⟩
  · dsimp [a]
    rcases hσ with rfl | rfl <;>
      simp [abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 7 / 100) hR)]
  · rintro y ⟨q, rfl⟩
    have hd : (q, a) ∈ P.acG := ⟨mem_univ _, ha⟩
    have ju : σ * a = -(7 / 100 : ℝ) * N.epsilon⁻¹ := by
      dsimp [a]
      rcases hσ with rfl | rfl <;> ring
    have hy := hsub (show P.cO (q, a) ∈
        {y | y ∈ P.carrier ∧ -(3 / 40 : ℝ) * N.epsilon⁻¹ < σ * (P.dD y).2 ∧
          σ * (P.dD y).2 < -(13 / 200 : ℝ) * N.epsilon⁻¹} from by
      refine ⟨P.acj hd, ?_⟩
      rw [P.aib hd, ju]
      constructor <;> linarith)
    exact ⟨hy.1, (by linarith : N.epsilon⁻¹ / 2 < (51 / 100 : ℝ) * N.epsilon⁻¹).trans hy.2.1,
      hy.2.2.trans (by linarith)⟩
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
universe u
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private theorem igH
    (A B : d9 g)
    (s : ℝ) (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (f : aZ → ℝ)
    (hf : Qp (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hfd : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    (G : Qk CylModel CylModel e8 e8 ∞)
    (R : ℝ) (hR : 0 < R)
    (bCT : ∀ p : e8, (G p).2 ≤ 0 ↔ p.2 ≤ 0)
    (aoQ : ∀ p : e8, (G p).2 = 0 ↔ p.2 = 0)
    (a6r : ∀ (q : aZ) (t : ℝ), |t| < R →
      A.cO ((G (q, t)).1, f (G (q, t)).1 + (G (q, t)).2) =
        B.cO (q, s + t)) :
    ∃ (r : ℝ)
      (DA : Qk CylModel (𝓡 3) e8 A.aeb ∞)
      (T : Qk CylModel (𝓡 3) e8 B.aeb ∞),
      0 < r ∧
      (∀ p, (A.dD (DA p)).1 = p.1) ∧
      (∀ q, A.dD (DA (q, 0)) = (q, f q)) ∧
      (∀ p, (A.dD (DA p)).2 ≤ f p.1 ↔ p.2 ≤ 0) ∧
      (∀ p, s < (B.dD (T p)).2 ↔ 0 < p.2) ∧
      (∀ p, |p.2| < r → (DA p : M) = T p) := by
  obtain ⟨rA, DA, hrA, ct2, fhL, bXc⟩ :=
    A.dRT f hf hfd
  obtain ⟨rB, DB, hrB, oWc, igI, igJ⟩ :=
    B.dRT (fun _ => s)
      contMDiff_const (fun _ => hs)
  let T := G.symm.trans DB
  have aX6 (p : e8) :
      s < (B.dD (T p)).2 ↔ 0 < p.2 := by
    have h1 := igJ (G.symm p)
    have h2 := bCT (G.symm p)
    rw [G.apply_symm_apply] at h2
    change (B.dD (DB (G.symm p))).2 ≤ s ↔ (G.symm p).2 ≤ 0 at h1
    have h3 : (B.dD (T p)).2 ≤ s ↔ p.2 ≤ 0 := h1.trans h2.symm
    simpa only [not_le] using not_congr h3
  let U : Set e8 :=
    {p | |p.2| < rA ∧ |(G.symm p).2| < min R rB}
  have hU : IsOpen U :=
    (isOpen_lt continuous_snd.abs continuous_const).inter
      (isOpen_lt (continuous_snd.comp G.symm.continuous).abs continuous_const)
  have b5p (q : aZ) : (q, (0 : ℝ)) ∈ U := by
    have hz := aoQ (G.symm (q, 0))
    rw [G.apply_symm_apply] at hz
    have hz' : (G.symm (q, 0)).2 = 0 := hz.mp rfl
    exact ⟨by simpa using hrA, by simpa [hz'] using lt_min hR hrB⟩
  obtain ⟨r, hr, igK⟩ := aOB.dn3 ⟨U, hU⟩ b5p
  have hagree (p : e8) (hp : |p.2| < r) :
      (DA p : M) = T p := by
    obtain ⟨hpA, hpB⟩ := igK p hp
    let z := G.symm p
    have hmap := a6r z.1 z.2 (hpB.trans_le (min_le_left _ _))
    have hz : G z = p := G.apply_symm_apply p
    rw [hz] at hmap
    have hDB : (DB z : M) = B.cO (z.1, s + z.2) := by
      have fhM := igI z (hpB.trans_le (min_le_right _ _))
      change B.dD (DB z) = (z.1, s + z.2) at fhM
      have jU := B.aif (DB z).property
      rw [fhM] at jU
      exact jU.symm
    have hDA : (DA p : M) = A.cO (p.1, f p.1 + p.2) := by
      have fhN := fhL p hpA
      change A.dD (DA p) = (p.1, f p.1 + p.2) at fhN
      have jU := A.aif (DA p).property
      rw [fhN] at jU
      exact jU.symm
    exact hDA.trans (hmap.trans hDB.symm)
  refine ⟨r, DA, T, hr, ct2, ?_, ?_, aX6, hagree⟩
  · intro q
    simpa using fhL (q, 0) (by simpa using hrA)
  · exact bXc
theorem ycl :
    ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ 1 / 200 → B.epsilon ≤ 1 / 200 →
        ∀ s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹,
        (∀ q : aZ, B.cO (q, s) ∈ A.carrier) →
        ∀ f : aZ → ℝ,
        Qp (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
        (∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹) →
        range (fun q => A.cO (q, f q)) =
          range (fun q => B.cO (q, s)) →
        (∀ x ∈ A.carrier ∩ B.carrier,
          s < (B.dD x).2 ↔
            f (A.dD x).1 < (A.dD x).2) →
        ∃ (r : ℝ)
          (DA : Qk CylModel (𝓡 3) e8 A.aeb ∞)
          (T : Qk CylModel (𝓡 3) e8 B.aeb ∞),
          0 < r ∧
          (∀ p, (A.dD (DA p)).1 = p.1) ∧
          (∀ q, A.dD (DA (q, 0)) = (q, f q)) ∧
          (∀ p, (A.dD (DA p)).2 ≤ f p.1 ↔ p.2 ≤ 0) ∧
          (∀ p, s < (B.dD (T p)).2 ↔ 0 < p.2) ∧
          (∀ p, |p.2| < r → (DA p : M) = T p) := by
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc f hf hfd hrange kH
  obtain ⟨r, G, hr, bCT, aoQ, hagree⟩ :=
    ycj A B hA hB s hs hc f hf hfd hrange kH
  apply igH A B s hs f hf hfd G r hr bCT aoQ
  intro q t ht
  obtain ⟨_, hct, heq⟩ := hagree t ht
  rw [heq q]
  dsimp only
  have hcancel : f (A.dD (B.cO (q, s + t))).1 +
      ((A.dD (B.cO (q, s + t))).2 -
        f (A.dD (B.cO (q, s + t))).1) =
      (A.dD (B.cO (q, s + t))).2 := by ring
  rw [hcancel]
  exact A.aif (hct q)
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
def pWf (Q : arM H)
    (A : aKf.{u}) (hA : anJ * H.epsilon ≤ A.l8)
    (X : Set (Q.extension.extended.slice T).carrier) (hX : IsConnected X)
    (awx : ∀ x ∈ X,
      ∃ N : aIR Q.extension (anJ * H.epsilon), N.center = x) :
    axp (Q.extension.extended.metric T) where
  epsilon := anJ * H.epsilon
  epsilon_pos := mul_pos cf6 H.epsilon_pos
  bIU := A.l8
  cgC := A.dn2
  ca8 := A.b2j
  aBZ := hA
  X := X
  bho := hX
  vP := {N | ∃ S : aIR Q.extension (anJ * H.epsilon),
    N = S.atU ((hA.trans A.b2j).trans_lt (by norm_num)) ∧
      S.center ∈ X}
  bCK := by
    intro x hx
    obtain ⟨N, hcenter⟩ := awx x hx
    exact ⟨N.atU ((hA.trans A.b2j).trans_lt (by norm_num)),
      ⟨N, rfl, hcenter ▸ hx⟩, hcenter⟩
  aR8 := by rintro N ⟨S, rfl, _⟩; rfl
theorem l7z (Q : arM H)
    (A : aKf.{u}) (hA : anJ * H.epsilon ≤ A.l8)
    (K : aRs Q.extension) (e : av6 K)
    (X : Set (Q.extension.extended.slice T).carrier) (hX : IsConnected X)
    (n : ℕ) (htail : Subtype.val '' e.tail n ⊆ X)
    (awx : ∀ x ∈ X,
      ∃ N : aIR Q.extension (anJ * H.epsilon), N.center = x) :
    Nonempty (etJ (Q.extension.extended.metric T)
      (Q.pWf A hA X hX awx)) := by
  have hε : anJ * H.epsilon ≤ 1 / 200 := hA.trans A.b2j
  have kF : anJ * H.epsilon < 1 / 2 := hε.trans_lt (by norm_num)
  obtain ⟨horn, _, m, hm⟩ := Q.l2H K e
  obtain ⟨x, hx⟩ := (e.jWq (max n m)).nonempty
  have hxX : (x : (Q.extension.extended.slice T).carrier) ∈ X :=
    htail ⟨x, e.nested (le_max_left _ _) hx, rfl⟩
  have pWg : (x : (Q.extension.extended.slice T).carrier) ∈ horn.carrier :=
    hm ⟨x, e.nested (le_max_right _ _) hx, rfl⟩
  obtain ⟨N₀, aKi⟩ := horn.cKc x pWg
  let P := N₀.atU kF
  obtain ⟨_, _, _, _, _, fZP⟩ := horn.l7u
    hε P hε (show N₀.center ∈ horn.carrier from aKi.symm ▸ pWg)
  have hcover : ∀ x ∈ X, ∃ N : d9 (Q.extension.extended.metric T),
      N.epsilon ≤ 1 / 200 ∧ N.center = x := by
    intro x hx
    obtain ⟨N, hN⟩ := awx x hx
    exact ⟨N.atU kF, hε, hN⟩
  apply A.a19 (Q.extension.extended.metric T) (Q.pWf A hA X hX awx) hA
  rintro N ⟨S, rfl, hSX⟩
  let N := S.atU kF
  obtain ⟨D, L, _, _, aaW⟩ :=
    d9.pWc X hX.isPreconnected
      hcover P N hε hε (show N₀.center ∈ X from aKi.symm ▸ hxX) hSX
  have xO : D '' connectedComponent P.center = connectedComponent N.center := by
    have h := D.toHomeomorph.image_connectedComponentIn (s := univ) (x := P.center) (mem_univ _)
    simp only [connectedComponentIn_univ, image_univ, D.toHomeomorph.surjective.range_eq] at h
    apply h.trans
    symm
    apply connectedComponent_eq
    apply N.bhJ
    apply N.abQ
    rw [← aaW]
    exact mem_image_of_mem D P.aay
  exact (P.dqT N D.toHomeomorph xO aaW).mp fZP
end PoincareMT.arM
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
local macro "stage[" S:term "," T:term "," M:term "," B:term "]" : term =>
  `(∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
    ∃ e : aJN $S k A $T $B eta,
      (∀ s hs y, y ∈ ($S).aj2 k A →
        (($S).flow k).scalar (e.embedding.aaF s hs y) ≤ $M * ($S).scale k) ∧
      (∀ s hs y, y ∈ ($S).aj2 k A → chx
        (($S).flow k) (e.embedding.aaF s hs y) bMH 1))
theorem xU9
    (P : c2Y.{u}) :
    ∃ ddP : ℝ, 0 < ddP ∧ ddP ≤ 1 / 200 ∧
      ∀ {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
        [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M k)]
        [∀ k, IsManifold (𝓡 3) ∞ (M k)] [∀ k, MeasurableSpace (M k)]
        [∀ k, BorelSpace (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
        [∀ k, SecondCountableTopology (M k)]
        {F : ℕ → uO.{u}} {terminal : ℕ → ℝ}
        (H : ∀ k, zX (F k) (terminal k) (M k))
        (Q : ∀ k, arM (H k))
        (x : ∀ k, ((Q k).extension.extended.slice (terminal k)).carrier)
        (hpos : ∀ k, 0 < ((Q k).extension.extended.connection
          (terminal k)).aF (x k))
        (hdiv : Tendsto (fun k => ((Q k).extension.extended.connection
          (terminal k)).aF (x k)) atTop atTop)
        (cnR : aKf.{u}) {bA4 cnS bMJ : ℝ},
        0 < bA4 → 0 < cnS → 0 < bMJ →
        (∀ k, (H k).r₀⁻¹ ^ 2 < bA4) →
        (∀ k, (H k).awW = cnS) →
        (∀ k, (H k).constant ≤ bMJ) →
        (∀ k, anJ * (H k).epsilon ≤ ddP) →
        (∀ k, anJ * (H k).epsilon ≤ cnR.l8) →
      ∀ horn : ∀ k, apt (Q k).extension (anJ * (H k).epsilon),
        (∀ k, x k ∈ (horn k).carrier) →
        (∀ k, ∀ y ∈ (horn k).aa4,
          ((Q k).extension.extended.connection (terminal k)).aF y ≤ bA4) →
        bT0 (a10 H Q x hpos hdiv) →
      ∀ {J0 : Set ℝ} (G0 : ab9
        (a10 H Q x hpos hdiv) J0),
        let S0 := dU7 (a10 H Q x hpos hdiv)
          G0.subsequence G0.ahP
        ∃ bA5 B c : ℝ, 0 < bA5 ∧ 0 < B ∧ 0 < c ∧ c = 1 / (4 * bA5) ∧
          ∀ n : ℕ, stage[S0, (n : ℝ) * c, bA5, B] := by
  obtain ⟨fYY, fY0, hStep, xVB, hM4, hstep⟩ :=
    xVC P
  obtain ⟨dqU, ddQ, xVD, _hSeedSmall, xVE, aqD⟩ :=
    xVF P.m04
  refine ⟨min fYY dqU, lt_min hStep xVD,
    (min_le_left _ _).trans xVB, ?_⟩
  intro M _ _ _ _ _ _ _ _ F terminal H Q x hpos hdiv cnR bA4 cnS bMJ
    b64 baZ ddO aix aVy hconstant hepsilon htop horn hx fq
    ahJ J0 G0
  let S := a10 H Q x hpos hdiv
  let S0 := dU7 S G0.subsequence G0.ahP
  obtain ⟨bA5, hM, hscalar⟩ := xVG G0
  let B := max ddQ fY0 * bA5
  let c := 1 / (4 * bA5)
  have hB : 0 < B := mul_pos (xVE.trans_le (le_max_left _ _)) hM
  have hc : 0 < c := by dsimp [c]; positivity
  have xVH : ddQ * bA5 ≤ B := mul_le_mul_of_nonneg_right (le_max_left _ _) hM.le
  have xVI : fY0 * bA5 ≤ B := mul_le_mul_of_nonneg_right (le_max_right _ _) hM.le
  have pQw : bT0 S0 :=
    fun A hA => G0.ahP.tendsto_atTop.eventually (ahJ A hA)
  have ajQ : ∀ k, da2 (S0.flow k) := fun k =>
    l3I P.m04 (H (G0.subsequence k)) (Q (G0.subsequence k)).extension
  have xVJ : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      ∀ y ∈ closure (S0.aj2 k A), ∃ epsilon, epsilon ≤ dqU ∧
        ∃ N : zS (S0.flow k) (S0.base k).1 epsilon, N.center = y := by
    intro A hA
    filter_upwards [G0.ahP.tendsto_atTop.eventually
      (xVK H Q x hpos hdiv P.m04
        b64 baZ aix aVy horn hx fq A hA)] with k hk y hy
    obtain ⟨N, hcenter⟩ := hk y hy
    exact ⟨anJ * (H (G0.subsequence k)).epsilon,
      (hepsilon _).trans (min_le_right _ _), N, hcenter⟩
  have pQx : stage[S0, c, bA5, B] := by
    intro A hA eta jh
    exact (aqD hM hB.le xVH hc le_rfl ajQ pQw hscalar xVJ A hA eta jh).mono
      fun _ hk => hk.1
  have hnext (T : ℝ) (hcT : c ≤ T) (agz : stage[S0, T, bA5, B]) :
      stage[S0, T + c, bA5, B] := by
    exact hstep hM hB.le xVI hc le_rfl hcT
      (M := fun k => M (G0.subsequence k)) (F := fun k => F (G0.subsequence k))
      (terminal := fun k => terminal (G0.subsequence k))
      (fun k => H (G0.subsequence k)) (fun k => Q (G0.subsequence k))
      (fun k => x (G0.subsequence k)) (fun k => hpos (G0.subsequence k))
      (hdiv.comp G0.ahP.tendsto_atTop) cnR b64 baZ ddO
      (fun k => aix (G0.subsequence k)) (fun k => aVy (G0.subsequence k))
      (fun k => hconstant (G0.subsequence k))
      (fun k => (hepsilon _).trans (min_le_left _ _)) (fun k => htop (G0.subsequence k))
      (fun k => horn (G0.subsequence k)) (fun k => hx (G0.subsequence k))
      (fun k => fq (G0.subsequence k)) pQw agz
  have xVL : ∀ n : ℕ, stage[S0, ((n + 1 : ℕ) : ℝ) * c, bA5, B] := by
    intro n
    induction n with
    | zero =>
      have heq : ((0 + 1 : ℕ) : ℝ) * c = c := by norm_num
      rw [heq]
      exact pQx
    | succ n ih =>
      have hcT : c ≤ ((n + 1 : ℕ) : ℝ) * c := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        push_cast
        nlinarith
      have h := hnext (((n + 1 : ℕ) : ℝ) * c) hcT ih
      have heq : ((n + 1 : ℕ) : ℝ) * c + c = ((n.succ + 1 : ℕ) : ℝ) * c := by
        push_cast
        ring
      rwa [heq] at h
  have fY1 : stage[S0, 0, bA5, B] := by
    intro A hA eta jh
    filter_upwards [pQx A hA eta jh] with k hk
    obtain ⟨e, iwh, xVM⟩ := hk
    let e0 := pQv (T' := 0) e hc.le
    have htime : Icc (-(0 : ℝ)) 0 ⊆ Icc (-c) 0 :=
      Icc_subset_Icc (neg_le_neg hc.le) le_rfl
    exact ⟨e0, fun s hs y hy => iwh s (htime hs) y hy,
      fun s hs y hy => xVM s (htime hs) y hy⟩
  refine ⟨bA5, B, c, hM, hB, hc, rfl, ?_⟩
  intro n
  cases n with
  | zero =>
    have heq : ((0 : ℕ) : ℝ) * c = 0 := by norm_num
    rw [heq]
    exact fY1
  | succ n => exact xVL n
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aho
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M]
theorem x4X
    (g : RiemannianMetric 3 M) (D : aO g)
    {ε C : ℝ} (hε : ε ≤ 1 / 200) (hC : 0 < C)
    (kind : bkU) (p : akp) (U K core B : Set M)
    (a5K dpd : d9 g)
    (pTs : a5K.epsilon = ε) (x4Y : dpd.epsilon = ε)
    (x4Z : a5K.connection = D) (x41 : dpd.connection = D)
    (x42 : dpd.carrier ⊆ U)
    (fS0 : B = dpd.lK)
    (cuB : l5B kind p U K core B a5K.carrier
      (a5K.region (-ε⁻¹) (-ε⁻¹ / 2)))
    (dq1 : izH g D C U core) :
    ∃ N : nJ g,
      N.epsilon = ε ∧ N.aan = C ∧ N.connection = D ∧
      N.carrier = U ∧ N.core = core ∧ N.vQ = K ∧
      N.aa4 = B ∧ N.aqJ = kind ∧
      N.j9 = a5K ∧ N.tZ = dpd := by
  let N : nJ g := {
    epsilon := ε
    epsilon_pos := pTs ▸ a5K.epsilon_pos
    aBZ := hε
    aan := C
    axN := hC
    carrier := U
    rO := cuB.rO
    vQ := K
    aCB := cuB.aCB
    core := core
    aA1 := cuB.aA1
    ar6 := cuB.jWM
    puncture := p
    aqJ := kind
    aIN := cuB.aIN
    connection := D
    j9 := a5K
    afa := pTs
    aoh := cuB.eSd
    baK := x4Z
    al8 := cuB.al8
    aa4 := B
    tZ := dpd
    aA0 := x4Y
    aEz := x42
    bq1 := x41
    ar5 := fS0
    a87 := cuB.a87
    aUy := cuB.aUy
    aoY := cuB.aoY
    aFw := cuB.aFw
    bdR := cuB.bdR
    ahx := dq1.ahx
    aPT := dq1.aPT
    aKj := dq1.aKj
    aUB := dq1.aUB
    ajj := dq1.ajj
    aOC := dq1.aOC
    a28 := dq1.a28
    aZP := dq1.aZP
    boL := dq1.boL
    bkV := dq1.bkV
    aND := dq1.aND
    aUC := dq1.aUC }
  exact ⟨N, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end PoincareMT.aho
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Manifold
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem x4d (N : d9 g)
    {a w : ℝ} (hw : 0 < w) (ha : -N.epsilon⁻¹ < a - w)
    (hb : a + w < N.epsilon⁻¹) {p y : M}
    (hp : p ∈ N.carrier) (hpa : (N.dD p).2 = a)
    (hy : y ∉ N.cO '' (univ ×ˢ Icc (a - w) (a + w))) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * w) ≤ g.edist p y := by
  let : Bundle.RiemannianBundle (Ql (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  by_contra h
  obtain ⟨γ, h0, h1, hγ, uj, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt
      (show Manifold.riemannianEDist (𝓡 3) p y <
        ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * w) from lt_of_not_ge h)
      (by norm_num : (0 : ℝ) < 1)
  have hstart : γ 0 ∈ N.region (a - w) (a + w) := by
    rw [h0]
    exact ⟨hp, by rw [hpa]; constructor <;> linarith⟩
  obtain ⟨t, ht, o7, fq, -⟩ := N.dCd
    (by norm_num : (0 : ℝ) ≤ 1) ha hb hγ.continuous.continuousOn hstart
    (h1.symm ▸ hy)
  have hvalue : |(N.dD (γ t)).2 -
      (N.dD (γ 0)).2| = w := by
    rw [h0, hpa]
    rcases fq with hneg | hpos
    · rw [hneg, sub_sub_cancel_left, abs_neg, abs_of_pos hw]
    · rw [hpos, add_sub_cancel_left, abs_of_pos hw]
  have hax := N.fTj ht.1.le hγ o7
  rw [hvalue] at hax
  exact (not_lt_of_ge (hax.trans (Manifold.pathELength_mono le_rfl ht.2))) uj
end PoincareMT.d9
namespace PoincareMT.nJ
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
omit [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M] in
private theorem x4e {K S : Set M} (hK : IsClosed K)
    (hS : IsPreconnected S) (hin : (S ∩ interior K).Nonempty)
    (hout : (S \ K).Nonempty) : (S ∩ frontier K).Nonempty := by
  by_contra h
  have hdisjoint : Disjoint S (frontier K) :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
  have hcover : S ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hxK : x ∈ K
    · left
      by_contra hxi
      exact disjoint_left.mp hdisjoint hx
        (by rw [frontier, hK.closure_eq]; exact ⟨hxK, hxi⟩)
    · exact Or.inr hxK
  rcases hS.subset_or_subset isOpen_interior hK.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover with hleft | hright
  · obtain ⟨x, hx, hxK⟩ := hout
    exact hxK (interior_subset (hleft hx))
  · obtain ⟨x, hx, hxK⟩ := hin
    exact hright hx (interior_subset hxK)
theorem x4f (C : nJ g)
    (hinterior : interior (C.vQ ∪
      closure (C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ + 20))) =
        C.vQ ∪ C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ + 20))
    (afW : frontier (C.vQ ∪
      closure (C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ + 20))) =
        range (fun q : aZ =>
          C.j9.cO (q, -C.epsilon⁻¹ + 20)))
    (hscalar : ∀ q : aZ, (1 / 2 : ℝ) < C.j9.scale ^ 2 *
      C.connection.aF (C.j9.cO (q, -C.epsilon⁻¹ + 20)))
    {p y : M} {r b : ℝ} (hr : 0 < r) (hp : p ∈ C.vQ)
    (hb : -C.epsilon⁻¹ + 40 ≤ b)
    (hy : y ∉ C.vQ ∪ C.j9.region (-C.epsilon⁻¹) b)
    (hball : g.ball p r ⊆ C.carrier)
    (atI : aem g C.connection (g.ball p r) = r⁻¹ ^ 2) :
    ENNReal.ofReal (r + C.j9.scale) ≤ g.edist p y := by
  let : Bundle.RiemannianBundle (Ql (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let a : ℝ := -C.epsilon⁻¹ + 20
  let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) a)
  have hK : IsClosed K := C.aCB.isClosed.union isClosed_closure
  have hinv : 200 ≤ C.epsilon⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ C.epsilon_pos).mpr (by linarith [C.aBZ])
  have ha : -C.epsilon⁻¹ < a := by dsimp [a]; linarith
  have haN : a < C.epsilon⁻¹ := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a]; linarith
  have hroot : (0.99 : ℝ) ≤ Real.sqrt (1 - C.j9.epsilon) := by
    rw [C.afa]
    have hh := Real.sq_sqrt (show 0 ≤ 1 - C.epsilon by linarith [C.aBZ])
    nlinarith [Real.sqrt_nonneg (1 - C.epsilon), C.aBZ]
  have hyK : y ∉ K := by
    rintro (aMC | a3k)
    · exact hy (Or.inl aMC)
    · by_cases hyN : y ∈ C.j9.carrier
      · have ju := (C.x4g ha hyN).mp (Or.inr a3k)
        have hlo := (C.j9.aa3 y hyN).2.1
        rw [C.afa] at hlo
        exact hy (Or.inr ⟨hyN, hlo, ju.trans_lt hab⟩)
      · have bqO : y ∈ C.carrier := by
          have jKq : y ∈ interior K := by
            by_contra hnot
            have hyf : y ∈ frontier K := by
              rw [frontier, hK.closure_eq]
              exact ⟨Or.inr a3k, hnot⟩
            rw [afW] at hyf
            obtain ⟨q, rfl⟩ := hyf
            exact hyN (C.j9.acj
              ⟨mem_univ _, by rw [C.afa]; exact ⟨ha, haN⟩⟩)
          rw [hinterior] at jKq
          exact jKq.elim (fun h => C.a3e h)
            (fun h => C.aoh h.1)
        exact hy (Or.inl (C.al8.symm ▸ ⟨bqO, hyN⟩))
  by_contra h
  obtain ⟨γ, h0, h1, hγ, uj⟩ := Manifold.exists_lt_of_riemannianEDist_lt
    (show Manifold.riemannianEDist (𝓡 3) p y <
      ENNReal.ofReal (r + C.j9.scale) from lt_of_not_ge h)
  have hconn : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hγ.continuousOn
  obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := x4e hK hconn
    ⟨p, ⟨0, by simp, h0⟩, hinterior.symm ▸ Or.inl hp⟩
    ⟨y, ⟨1, by simp, h1⟩, hyK⟩
  rw [afW] at hz
  obtain ⟨q, hq⟩ := hz
  have aVF : (q, a) ∈ C.j9.acG := by
    refine ⟨mem_univ _, ?_⟩
    simpa only [C.afa, mem_Ioo] using And.intro ha haN
  have hzN : γ t ∈ C.j9.carrier := hq ▸ C.j9.acj aVF
  have c3b : (C.j9.dD (γ t)).2 = a := by
    rw [← hq, C.j9.aib aVF]
  have hleft : -C.j9.epsilon⁻¹ < a - 10 := by
    rw [C.afa]; dsimp [a]; linarith
  have hright : a + 10 < C.j9.epsilon⁻¹ := by
    rw [C.afa]; dsimp [a]; linarith
  have x4h : y ∉ C.j9.cO '' (univ ×ˢ Icc (a - 10) (a + 10)) := by
    intro hymem
    have hh := (C.j9.bPx hleft hright).mp hymem
    exact hy (Or.inr ⟨hh.1, by dsimp [a] at hh; linarith [hh.2.1],
      by dsimp [a] at hh; linarith [hh.2.2]⟩)
  have hdist := C.j9.x4d (by norm_num : (0 : ℝ) < 10)
    hleft hright hzN c3b x4h
  have bvc : 9 * C.j9.scale ≤
      C.j9.scale * Real.sqrt (1 - C.j9.epsilon) * 10 := by
    have hm := mul_le_mul_of_nonneg_left hroot C.j9.iO.le
    nlinarith [C.j9.iO]
  have ahG : ENNReal.ofReal (9 * C.j9.scale) ≤
      Manifold.pathELength (𝓡 3) γ t 1 :=
    ((ENNReal.ofReal_le_ofReal bvc).trans hdist).trans
      (Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc_left ht.1)) rfl h1 ht.2)
  by_cases aYy : γ t ∈ g.ball p r
  · have cQ := C.x4i hr
      C.j9.iO hball atI aYy (hq ▸ hscalar q)
    have hnum : r + C.j9.scale ≤ 9 * C.j9.scale := by
      linarith [C.j9.iO]
    exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal hnum).trans
      (ahG.trans (Manifold.pathELength_mono ht.1 le_rfl)))) uj
  · have hleft : ENNReal.ofReal r ≤ Manifold.pathELength (𝓡 3) γ 0 t :=
      (le_of_not_gt aYy).trans (Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc_right ht.2)) h0 rfl ht.1)
    have adr : ENNReal.ofReal C.j9.scale ≤
        Manifold.pathELength (𝓡 3) γ t 1 :=
      (ENNReal.ofReal_le_ofReal (by linarith [C.j9.iO])).trans ahG
    have ajC := (add_le_add hleft adr).trans_eq (Manifold.pathELength_add ht.1 ht.2)
    rw [← ENNReal.ofReal_add hr.le C.j9.iO.le] at ajC
    exact (not_lt_of_ge ajC) uj
theorem l5z :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
      ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ p ∈ C.vQ, ∀ r : ℝ, 0 < r → g.ball p r ⊆ C.carrier →
          aem g C.connection (g.ball p r) = r⁻¹ ^ 2 →
        ∀ b : ℝ, -C.epsilon⁻¹ + 40 ≤ b →
        ∀ y ∉ C.vQ ∪ C.j9.region (-C.epsilon⁻¹) b,
          ENNReal.ofReal (r + C.j9.scale) ≤ g.edist p y := by
  obtain ⟨ε₁, hε₁, cQ, hdomain⟩ := dTm.{u}
  obtain ⟨ε₂, hε₂, _, hscalar⟩ :=
    d9.eac.{u} (α := 1 / 2) (by norm_num)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε p hp r hr hball atI b hb y hy
  have hinv : 200 ≤ C.epsilon⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ C.epsilon_pos).mpr (by linarith [C.aBZ])
  have ha : -C.epsilon⁻¹ + 20 ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ := by
    constructor <;> linarith
  obtain ⟨_, _, hi, hf, _⟩ := hdomain C (hε.trans (min_le_left _ _)) _ ha
  apply C.x4f hi hf ?_ hr hp hb hy hball atI
  intro q
  have hh := (hscalar C.j9 C.connection
    (C.afa.trans_le (hε.trans (min_le_right _ _))) q
    (by simpa only [C.afa] using ha)).1
  linarith [(abs_lt.mp hh).1]
noncomputable def gJi : ℝ :=
  Classical.choose l5z.{u}
theorem x4j : 0 < gJi.{u} :=
  (Classical.choose_spec l5z.{u}).1
theorem x4k (C : nJ g)
    (hε : C.epsilon ≤ gJi.{u})
    {p y : M} {r b : ℝ} (hr : 0 < r) (hp : p ∈ C.vQ)
    (hb : -C.epsilon⁻¹ + 40 ≤ b)
    (hy : y ∉ C.vQ ∪ C.j9.region (-C.epsilon⁻¹) b)
    (hball : g.ball p r ⊆ C.carrier)
    (atI : aem g C.connection (g.ball p r) = r⁻¹ ^ 2) :
    ENNReal.ofReal (r + C.j9.scale) ≤ g.edist p y :=
  (Classical.choose_spec l5z.{u}).2.2
    C hε p hp r hr hball atI b hb y hy
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.nJ
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem x4o (C : nJ g)
    {d : ℝ} (hd : -C.epsilon⁻¹ < d) :
    C.aa4 ⊆ closure (C.j9.region (-C.epsilon⁻¹) d) := by
  intro x hx
  have aiw : x ∈ closure (C.j9.reversed.region
      (C.j9.reversed.epsilon⁻¹ / 2) C.j9.reversed.epsilon⁻¹) := by
    simpa only [d9.a26, d9.b1u,
      C.afa, neg_div] using C.aUy hx
  have hout : x ∉ C.j9.reversed.carrier :=
    fun h => disjoint_left.mp C.byD (C.boX hx) h
  have h := C.j9.reversed.jLn aiw hout
    (b := -d) (by rw [d9.a26, C.afa]; linarith)
  simpa only [d9.a26, d9.b1u,
    C.afa, neg_neg] using h
omit [T2Space M] in
theorem x4p (C : nJ g) (b : ℝ) :
    C.vQ = (C.vQ ∪ C.j9.region (-C.epsilon⁻¹) b) \
      C.j9.region (-C.epsilon⁻¹) b := by
  ext x
  constructor
  · intro hx
    exact ⟨Or.inl hx, fun h => disjoint_left.mp C.byD hx h.1⟩
  · rintro ⟨hx | hx, hn⟩
    · exact hx
    · exact (hn hx).elim
theorem x4q :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
      ∀ C : nJ g, C.epsilon ≤ ε₀ →
      ∀ b d : ℝ, -C.epsilon⁻¹ < b → b < C.epsilon⁻¹ → -C.epsilon⁻¹ < d →
        Nonempty (aho.l5B C.aqJ C.puncture
          (C.vQ ∪ C.j9.region (-C.epsilon⁻¹) b)
          C.vQ C.core C.aa4
          (C.j9.region (-C.epsilon⁻¹) b)
          (C.j9.region (-C.epsilon⁻¹) d)) := by
  obtain ⟨ε₀, hε₀, cQ, aeF⟩ := x4r.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε b d hb hb' hd
  obtain ⟨J, hsource, htarget, hJ, hJi, _⟩ := aeF C hε b ⟨hb, hb'⟩
  let U := C.vQ ∪ C.j9.region (-C.epsilon⁻¹) b
  let E := C.j9.region (-C.epsilon⁻¹) b
  have hUopen : IsOpen U := by
    change IsOpen (C.vQ ∪ C.j9.region (-C.epsilon⁻¹) b)
    rw [← htarget]
    exact J.open_target
  have hBU : C.aa4 ⊆ U := fun _ hx => Or.inl (C.boX hx)
  have bQc : C.vQ = U \ E := C.x4p b
  have cO9 : E = C.vQᶜ ∩ U := by
    rw [bQc]
    ext x
    constructor
    · intro hx
      exact ⟨fun h => h.2 hx, Or.inr hx⟩
    · rintro ⟨hn, hU⟩
      by_contra h
      exact hn ⟨hU, h⟩
  have oq := C.lEu J (by rw [hsource]) hJ hJi
  have himage : J '' C.carrier = U := by
    rw [← hsource, J.image_source_eq_target, htarget]
  refine ⟨{
    rO := hUopen
    aCB := C.aCB
    aA1 := C.aA1
    jWM := C.ar6
    aIN := by
      change aRl C.aqJ C.puncture U
      rw [← himage]
      exact oq
    eSd := subset_union_right
    al8 := bQc
    a87 := ?_
    aUy := C.x4o hd
    aoY := hBU
    aFw := C.aFw
    bdR := ?_ }⟩
  · change C.aa4 = U ∩ frontier E
    rw [cO9, inter_comm U, frontier_inter_open_inter hUopen, frontier_compl,
      C.aFw, inter_eq_left.mpr hBU]
  · intro x hx
    obtain ⟨W, f, hW, hxW, _, oW, hfzero, hf, hdf⟩ := C.bdR x hx
    exact ⟨W ∩ U, f, hW.inter hUopen, ⟨hxW, hBU hx⟩, inter_subset_right,
      fun y hy => oW y hy.1, hfzero, hf.mono inter_subset_left, hdf⟩
end PoincareMT.nJ
namespace PoincareMT.aho
theorem x4s :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ}
        (H : zX F T M) (g9 : kD.{u})
        {t : ℝ} (ht : t ∈ Ico H.reference.kQ T)
        (C : nJ (F.metric t)), C.epsilon ≤ ε₀ →
        H.reference.inverse t ht '' C.carrier ⊆ H.reference.anV →
        ∀ x₀ : H.aej g9, H.reference.forward t ht x₀ ∈ C.core →
        ∀ b d : ℝ, -C.epsilon⁻¹ < b → b < C.epsilon⁻¹ → -C.epsilon⁻¹ < d →
          Nonempty (l5B C.aqJ C.puncture
            (H.aWF g9 t ht
              (C.vQ ∪ C.j9.region (-C.epsilon⁻¹) b))
            (H.aWF g9 t ht C.vQ)
            (H.aWF g9 t ht C.core)
            (H.aWF g9 t ht C.aa4)
            (H.aWF g9 t ht (C.j9.region (-C.epsilon⁻¹) b))
            (H.aWF g9 t ht (C.j9.region (-C.epsilon⁻¹) d))) := by
  obtain ⟨ε₀, hε₀, cQ, htop⟩ :=
    nJ.x4q.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H g9 t ht C hε w7 x₀ hx₀ b d hb hb' hd
  obtain ⟨D⟩ := htop C hε b d hb hb' hd
  let U := C.vQ ∪ C.j9.region (-C.epsilon⁻¹) b
  have hUsub : U ⊆ C.carrier := union_subset C.a3e
    (fun _ hx => C.aoh hx.1)
  have pTe : H.reference.inverse t ht '' U ⊆ H.reference.anV :=
    (image_mono hUsub).trans w7
  refine ⟨{
    rO := H.x4t g9 ht D.rO
    aCB := H.x4u g9 ht x₀ D.aCB
      ((image_mono C.a3e).trans w7)
    aA1 := ⟨x₀, hx₀⟩
    jWM := ?_
    aIN := H.x4v g9 ht x₀ pTe D.aIN
    eSd := preimage_mono D.eSd
    al8 := ?_
    a87 := ?_
    aUy := ?_
    aoY := preimage_mono D.aoY
    aFw := ?_
    bdR := H.x4w
      g9 ht x₀ subset_union_left pTe D.bdR }⟩
  · rw [← H.x4x g9 ht, ← D.jWM]
  · exact congrArg (H.aWF g9 t ht) D.al8
  · rw [D.a87, ← H.pTf g9 ht]
    rfl
  · rw [← H.x4y g9 ht]
    exact preimage_mono D.aUy
  · rw [← H.pTf g9 ht, D.aFw]
end PoincareMT.aho
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x4c
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qj A)
    (t : ℝ) (ht : t ∈ Ico H.reference.kQ T) (x : H.aej g9)
    {r R c : ℝ} (hR : 0 < R) (hc : 0 < c) (hcr : c * r ≤ R)
    (S : Set (F.slice t).carrier)
    (w7 : H.reference.inverse t ht '' S ⊆ Subtype.val '' A)
    (hclosed : closure ((F.metric t).ball (H.reference.forward t ht x) R) ⊆ S)
    (hnorm : ∀ y ∈ A, ∀ v : Ql (𝓡 3) y,
      ((H.am8 g9).metric t).cV y v ≤
        c * (H.awp g9).cV y v) :
    closure ((H.awp g9).ball x r) ⊆ H.aWF g9 t ht S ∧
      Qj (closure ((H.awp g9).ball x r)) := by
  let B := (F.metric t).ball (H.reference.forward t ht x) R
  have hBS : B ⊆ S := fun _ hy => hclosed (subset_closure hy)
  have foa : H.reference.inverse t ht '' B ⊆ Subtype.val '' A :=
    (image_mono hBS).trans w7
  have exZ : H.reference.inverse t ht '' B ⊆ H.reference.anV := by
    rintro y hy
    obtain ⟨a, _, rfl⟩ := foa hy
    exact a.property
  have bxk := H.l5h g9 t ht x R exZ
  have hsubset : ((H.am8 g9).metric t).ball x R ⊆ A := by
    rw [← bxk]
    exact H.dq0 g9 t ht B foa
  have x4D : closure (((H.am8 g9).metric t).ball x R) ⊆ A :=
    closure_minimal hsubset hA.isClosed
  let f : H.aej g9 → (F.slice t).carrier :=
    fun y => H.reference.forward t ht y
  have hf : Qm f :=
    (H.reference.aa6 t ht).continuous.comp continuous_subtype_val
  have izG : closure (((H.am8 g9).metric t).ball x R) ⊆
      f ⁻¹' closure B := by
    apply closure_minimal ?_ (isClosed_closure.preimage hf)
    intro y hy
    apply subset_closure
    change y ∈ H.aWF g9 t ht
      ((F.metric t).ball (H.reference.forward t ht x) R)
    rwa [bxk]
  have gk9 := RiemannianMetric.l5f
    ((H.am8 g9).metric t) (H.awp g9) x hR hc hcr
    (fun y hy v => hnorm y (x4D (by
      rwa [RiemannianMetric.gJd _ x hR])) v)
  have lU : closure ((H.awp g9).ball x r) ⊆
      H.aWF g9 t ht S := fun y hy =>
    hclosed (izG (closure_mono gk9 hy))
  exact ⟨lU, hA.of_isClosed_subset isClosed_closure
    (lU.trans (H.dq0 g9 t ht S w7))⟩
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  (H : zX F T M) (g9 : kD.{u})
  (hΩ : H.reference.anV.Nonempty)
  {t : ℝ} (ht : t ∈ Ioo H.reference.kQ T)
  (N : zS F t H.epsilon) (x₀ : H.aej g9)
  (hR : (F.connection t).aF N.center <
    (H.agV g9).aF x₀)
  {δ : ℝ} (hεδ : H.epsilon ≤ δ)
def eVX : ℝ → abl :=
  avJ
    (H.fZn g9 hΩ ht N x₀ hR hεδ)
    (H.ddX g9 ⟨ht.1.le, ht.2⟩ (N.ba1 hεδ) x₀)
theorem x5I
    (w7 : MapsTo (H.reference.inverse t ⟨ht.1.le, ht.2⟩)
      N.carrier H.reference.anV)
    {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 0)
    (aBW : T + s / (H.agV g9).aF x₀ ≤ t)
    (z : e8) (hz : z.2 ∈ Ioo (-δ⁻¹) δ⁻¹)
    (v w : aiK z) :
    H.eVX g9 hΩ ht N x₀ hR hεδ s z v w =
      ((H.agV g9).aF x₀ / (N.scale⁻¹ ^ 2)) *
        avJ N.alC N.cO
          ((T + s / (H.agV g9).aF x₀ - t) * N.scale⁻¹ ^ 2)
          z v w := by
  let E := H.bA6 g9 hΩ
  let d := E.c2r N.alC ⟨N.center⟩
  let e := H.fZn g9 hΩ ht N x₀ hR hεδ
  let f := H.ddX g9 ⟨ht.1.le, ht.2⟩ (N.ba1 hεδ) x₀
  have ddW : MapsTo (H.reference.inverse t ⟨ht.1.le, ht.2⟩)
      (N.ba1 hεδ).carrier H.reference.anV :=
    fun _ hy => w7 (N.iy4 hεδ hy)
  have aEP : MapsTo f (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹)
      (H.ec9 g9 ⟨ht.1.le, ht.2⟩ (N.ba1 hεδ)) := by
    intro y hy
    change H.ddX g9 ⟨ht.1.le, ht.2⟩
      (N.ba1 hεδ) x₀ y ∈ _
    erw [← H.pTD g9 ⟨ht.1.le, ht.2⟩
      (N.ba1 hεδ) x₀ ddW (y.1, ⟨y.2, hy.2⟩)]
    exact (H.jWP g9 ⟨ht.1.le, ht.2⟩
      (N.ba1 hεδ) x₀ ddW _).property
  have aQG : MapsTo N.cO (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹) N.carrier := by
    intro y hy
    have hy' := aEd.bC8 H.epsilon_pos hεδ hy.2
    exact N.cO_eq (y.1, ⟨y.2, hy'⟩) ▸ (N.coordinate (y.1, ⟨y.2, hy'⟩)).property
  have hr := H.x5J g9 ht N x₀ hR hs aBW
  have hpoint (y : e8) (hy : y.2 ∈ Ioo (-δ⁻¹) δ⁻¹) :
      e.aaF s hs (f y) =
        d.aaF ((T + s / (H.agV g9).aF x₀ - t) *
          N.scale⁻¹ ^ 2) hr (N.cO y) := by
    rw [E.l4r]
    exact H.x5K
      g9 hΩ ht N x₀ hR hεδ w7 hs aBW hr y hy
  have d7 := e.x5L d
    (H.l5P g9 ⟨ht.1.le, ht.2⟩ (N.ba1 hεδ)) N.rO
    (H.l5Q g9 ⟨ht.1.le, ht.2⟩
      (N.ba1 hεδ) x₀ ddW)
    (N.ba1 hεδ).acz aEP aQG hs hr
    (N.alC.eVY _).symm hpoint z hz v w
  change avJ e f s z v w = _
  rw [d7]
  congr 1
  simp only [avJ, dif_pos hr]
  exact E.eaX N.alC ⟨N.center⟩ N.rO
    _ hr _ (aQG ⟨mem_univ _, hz⟩) _ _
theorem x5l
    (w7 : MapsTo (H.reference.inverse t ⟨ht.1.le, ht.2⟩)
      N.carrier H.reference.anV)
    (hc : 1 ≤ (H.agV g9).aF x₀ /
      (F.connection t).aF N.center)
    (aNQ : (H.agV g9).aF x₀ /
      (F.connection t).aF N.center ≤ 6 / 5)
    (hcε : (H.agV g9).aF x₀ /
      (F.connection t).aF N.center - 1 ≤ H.epsilon / 4)
    (hdε : (H.agV g9).aF x₀ * (T - t) ≤ H.epsilon / 4) :
    aiP (2 * H.epsilon)
      (Ioc (-1 : ℝ) 0 ∩ Iic (-((H.agV g9).aF x₀ * (T - t))))
      (H.eVX g9 hΩ ht N x₀ hR
        (show H.epsilon ≤ 2 * H.epsilon by linarith [H.epsilon_pos])) := by
  let Q := (H.agV g9).aF x₀
  let q := (F.connection t).aF N.center
  have hq : 0 < q := N.aiy
  have hQ : 0 < Q := N.aiy.trans hR
  have hbase := aho.x5F
    H.epsilon_pos hc aNQ hcε
    (mul_nonneg hQ.le (sub_nonneg.mpr ht.2.le)) hdε N.aj0
  apply aiP.congr (B' := fun s z v w =>
    (Q / q) * avJ N.alC N.cO
      ((Q * (T - t) + s) / (Q / q)) z v w) _ hbase
  intro s hs z hz v w
  have aBW : T + s / Q ≤ t := by
    have j8 : s ≤ -(Q * (T - t)) := hs.2
    have hdiv : s / Q ≤ t - T := (div_le_iff₀ hQ).2 (by nlinarith)
    linarith
  rw [H.x5I g9 hΩ ht N x₀ hR _ w7 hs.1 aBW z hz]
  apply congrArg₂ (fun a b : ℝ => a * b)
  · exact congrArg (fun a => Q / a) N.izL
  · apply congrArg (fun r => avJ N.alC N.cO r z v w)
    rw [N.izL]
    change (T + s / Q - t) * q = (Q * (T - t) + s) / (Q / q)
    field_simp
    ring
end PoincareMT.zX
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set PoincareMT TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.dfy
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type*} [Qa M] [Qc E3 M]
private theorem z1M (U V : Opens M)
    (f : Qg M E3) (hfs : f.source = V) (hft : f.target = univ)
    (hf : Qf (𝓡 3) (𝓡 3) ∞ f f.source)
    (hfi : Qf (𝓡 3) (𝓡 3) ∞ f.symm f.target)
    (hcompact : Qj ((U : Set M) ∪ V)) :
    ∃ b : Qg E3 M,
      b.source = univ ∧ b.target = V ∧
      Qf (𝓡 3) (𝓡 3) ∞ b b.source ∧
      Qf (𝓡 3) (𝓡 3) ∞ b.symm b.target ∧
      ((U : Set M) ∪ V) \ U ⊆ b '' Metric.ball 0 1 := by
  let A := ((U : Set M) ∪ V) \ U
  have hA : Qj A := hcompact.diff U.isOpen
  have hAV : A ⊆ V := fun x hx => hx.1.resolve_left hx.2
  have hfA : Qj (f '' A) :=
    hA.image_of_continuousOn (f.continuousOn.mono (hfs.symm ▸ hAV))
  obtain ⟨r, hr⟩ := hfA.isBounded.subset_ball 0
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let d := (Homeomorph.smulOfNeZero R hR.ne' : E3 ≃ₜ E3).toOpenPartialHomeomorph
  let b := d.trans f.symm
  have hbs : b.source = univ := by simp [b, d, hft]
  have hbt : b.target = V := by simp [b, d, hfs]
  have hd : Qp (𝓡 3) (𝓡 3) ∞ d := by
    change ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : E3 => R • x)
    exact ((contDiff_const : Qn ℝ ∞ (fun _ : E3 => R)).smul
      (contDiff_id : Qn ℝ ∞ (fun x : E3 => x))).contMDiff
  have hdi : Qp (𝓡 3) (𝓡 3) ∞ d.symm := by
    change ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : E3 => R⁻¹ • x)
    exact ((contDiff_const : Qn ℝ ∞ (fun _ : E3 => R⁻¹)).smul
      (contDiff_id : Qn ℝ ∞ (fun x : E3 => x))).contMDiff
  refine ⟨b, hbs, hbt, hfi.comp hd.contMDiffOn inter_subset_right,
    hdi.comp_contMDiffOn (hf.mono inter_subset_left), ?_⟩
  intro x hx
  have hxR : ‖f x‖ < R :=
    (mem_ball_zero_iff.mp (hr (mem_image_of_mem f hx))).trans_le (le_max_left _ _)
  refine ⟨R⁻¹ • f x, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), inv_mul_lt_iff₀ hR]
    simpa using hxR
  · change f.symm (R • (R⁻¹ • f x)) = x
    rw [smul_inv_smul₀ hR.ne']
    exact f.left_inv (hfs.symm ▸ hAV hx)
private theorem z1N [T2Space M]
    (U V : Opens M) (e f : Qg M E3)
    (hes : e.source = U) (het : e.target = univ)
    (hfs : f.source = V) (hft : f.target = univ)
    (he : Qf (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : Qf (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hf : Qf (𝓡 3) (𝓡 3) ∞ f f.source)
    (hfi : Qf (𝓡 3) (𝓡 3) ∞ f.symm f.target)
    (hcompact : Qj ((U : Set M) ∪ V)) :
    ∃ (r : ℝ) (b d : Qg E3 M),
      0 < r ∧ Metric.ball 0 (Real.exp r) ⊆ b.source ∧
      Metric.ball 0 (Real.exp r) ⊆ d.source ∧
      b.target ⊆ (U : Set M) ∪ V ∧ d.target ⊆ (U : Set M) ∪ V ∧
      Qf (𝓡 3) (𝓡 3) ∞ b b.source ∧
      Qf (𝓡 3) (𝓡 3) ∞ d d.source ∧
      Qf (𝓡 3) (𝓡 3) ∞ b.symm b.target ∧
      Qf (𝓡 3) (𝓡 3) ∞ d.symm d.target ∧
      b '' Metric.closedBall 0 1 ∪ d '' Metric.closedBall 0 1 = (U : Set M) ∪ V ∧
      b '' Metric.closedBall 0 1 ∩ d '' Metric.closedBall 0 1 = b '' Metric.sphere 0 1 ∧
      ∀ (q : aZ) (t : ℝ), |t| < r →
        b (Real.exp t • (q : E3)) = d (Real.exp (-t) • (q : E3)) := by
  obtain ⟨b, hbs, hbt, hb, hbi, f2D⟩ :=
    z1M U V f hfs hft hf hfi hcompact
  let Y := (U : Set M) ∪ V
  let K := b '' Metric.closedBall 0 1
  let L := Y \ b '' Metric.ball 0 1
  have chN : Metric.closedBall (0 : E3) 1 ⊆ b.source := hbs.symm ▸ subset_univ _
  have hbV (x : E3) : b x ∈ V := hbt.subset (b.map_source (hbs.symm ▸ mem_univ _))
  have hKY : K ⊆ Y := by
    rintro y ⟨x, _, rfl⟩
    exact Or.inr (hbV x)
  have hK : Qj K :=
    (isCompact_closedBall 0 1).image_of_continuousOn (b.continuousOn.mono chN)
  have hKi : interior K = b '' Metric.ball 0 1 :=
    (b.cbD chN rfl).symm
  have hKf : frontier K = b '' Metric.sphere 0 1 :=
    (b.bF5 chN rfl).symm
  have l7 : closure (interior K) = K := by
    rw [hKi]
    obtain ⟨_, _, hclosure, _⟩ := b.fqD
      (D := Metric.ball (0 : E3) 1) Metric.isOpen_ball
      (by simpa only [closure_ball _ one_ne_zero] using (isCompact_closedBall (0 : E3) 1))
      (by simpa only [closure_ball _ one_ne_zero] using chN)
    simpa only [closure_ball _ one_ne_zero] using hclosure
  obtain ⟨hL, _, drQ, hLf⟩ := Poincare.Topology.j47
    ⟨hcompact.isClosed, U.isOpen.union V.isOpen⟩ hcompact hK hKY l7
  rw [hKi] at hL drQ hLf
  have hLU : L ⊆ U := by
    intro x hx
    by_contra hxU
    exact hx.2 (f2D ⟨hx.1, hxU⟩)
  have f4v : Function.Injective b := (b.isOpenEmbedding hbs).injective
  have dTd (x : E3) : b x ∈ b '' Metric.ball 0 1 ↔ ‖x‖ < 1 := by
    constructor
    · rintro ⟨y, hy, heq⟩
      exact mem_ball_zero_iff.mp (f4v heq ▸ hy)
    · intro hx
      exact ⟨x, mem_ball_zero_iff.mpr hx, rfl⟩
  let R : Qk CylModel CylModel e8 e8 ∞ := {
    toEquiv := (Equiv.refl aZ).prodCongr (Equiv.neg ℝ)
    contMDiff_toFun := contMDiff_fst.prodMk contMDiff_snd.neg
    contMDiff_invFun := contMDiff_fst.prodMk contMDiff_snd.neg }
  let c₀ := (R.toHomeomorph.toOpenPartialHomeomorph.trans
    Poincare.bDJ.toOpenPartialHomeomorph).trans b
  have qBY : c₀.source = univ := by
    ext z
    change (z ∈ univ ∧ R z ∈ Poincare.bDJ.source) ∧
      Poincare.bDJ (R z) ∈ b.source ↔ z ∈ univ
    simp [hbs]
  have hc₀ : Qf CylModel (𝓡 3) ∞ c₀ c₀.source :=
    hb.comp (Poincare.bDJ.contMDiffOn.comp
      R.contMDiff.contMDiffOn (fun _ hz => hz.1.2)) (fun _ hz => hz.2)
  have cUH : Qf (𝓡 3) CylModel ∞ c₀.symm c₀.target :=
    R.symm.contMDiff.comp_contMDiffOn
      (Poincare.bDJ.symm.contMDiffOn.comp
        (hbi.mono inter_subset_left) (fun _ hz => hz.2.1))
  have mya (z : e8) : c₀ z = b (Real.exp (-z.2) • (z.1 : E3)) := rfl
  have qBZ (q : aZ) : c₀ (q, 0) = b q := by simp [mya]
  have qB0 (z : e8) : c₀ z ∈ L ↔ z.2 ≤ 0 := by
    change (c₀ z ∈ Y ∧ ¬c₀ z ∈ b '' Metric.ball 0 1) ↔ _
    rw [mya, dTd]
    have hnorm : ‖Real.exp (-z.2) • (z.1 : E3)‖ = Real.exp (-z.2) := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hnorm, Real.exp_lt_one_iff]
    simp only [show b (Real.exp (-z.2) • (z.1 : E3)) ∈ Y from Or.inr (hbV _), true_and]
    simp only [not_lt, neg_nonneg]
  have z1O : Qm c₀ := continuousOn_univ.mp (qBY ▸ c₀.continuousOn)
  let W : Opens e8 := ⟨c₀ ⁻¹' e.source, e.open_source.preimage z1O⟩
  have aTp (q : aZ) : (q, (0 : ℝ)) ∈ W := by
    have hxL : c₀ (q, 0) ∈ L := (qB0 (q, 0)).mpr le_rfl
    exact hes.symm.subset (hLU hxL)
  obtain ⟨δ, hδ, hδW⟩ := aOB.dn3 W aTp
  let c := c₀.restrOpen W W.isOpen
  have hcs : univ ×ˢ Ioo (-δ) δ ⊆ c.source := by
    intro z hz
    exact ⟨qBY.symm ▸ mem_univ _, hδW z (abs_lt.mpr hz.2)⟩
  have hct : c.target ⊆ e.source := by
    intro y hy
    have h := hy.2
    change c₀ (c₀.symm y) ∈ e.source at h
    rwa [c₀.right_inv hy.1] at h
  have bJs : frontier L = range (fun q : aZ => c (q, 0)) := by
    rw [hLf, hKf]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, qBZ ⟨x, hx⟩⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, q.property, (qBZ q).symm⟩
  have dTn (y : M) (hy : y ∈ c.target) : y ∈ L ↔ (c.symm y).2 ≤ 0 := by
    have h := qB0 (c.symm y)
    change c (c.symm y) ∈ L ↔ (c.symm y).2 ≤ 0 at h
    rwa [c.right_inv hy] at h
  obtain ⟨r, d, hr, _, hds, hdt, hd, hdi, hdL, hmatch⟩ :=
    Poincare.Manifold.kG.moT
      e het he hei hL (hLU.trans hes.symm.subset) drQ c
      (hc₀.mono inter_subset_left) (cUH.mono inter_subset_left)
      hδ hcs hct bJs dTn
  have a8z : Metric.ball (0 : E3) (Real.exp r) ⊆ d.source := by
    intro x hx
    by_cases hle : ‖x‖ ≤ 1
    · exact hds (by simpa using hle)
    · have hx1 : 1 < ‖x‖ := lt_of_not_ge hle
      have hx0 : x ≠ 0 := by intro h; norm_num [h] at hx1
      let J := Poincare.bBi
      let p := J.symm ⟨x, hx0⟩
      have hp : Real.exp p.2 • (p.1 : E3) = x :=
        congrArg Subtype.val (J.apply_symm_apply ⟨x, hx0⟩)
      have hnorm : Real.exp p.2 = ‖x‖ := by
        rw [← hp, norm_smul]
        simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hp0 : 0 < p.2 := Real.exp_lt_exp.mp (by simpa only [Real.exp_zero, hnorm] using hx1)
      have hpr : p.2 < r := Real.exp_lt_exp.mp (by simpa only [hnorm, mem_ball_zero_iff] using hx)
      exact hp ▸ (hmatch p (by simpa only [abs_of_pos hp0] using hpr)).1
  refine ⟨r, b, d, hr, hbs.symm ▸ subset_univ _, a8z,
    hbt.symm ▸ subset_union_right, (hdt.trans hes.subset).trans subset_union_left,
    hb, hd, hbi, hdi, ?_, ?_, ?_⟩
  · rw [hdL]
    apply Subset.antisymm
    · exact union_subset hKY sdiff_subset
    · intro x hx
      by_cases hxi : x ∈ b '' Metric.ball 0 1
      · exact Or.inl (image_mono Metric.ball_subset_closedBall hxi)
      · exact Or.inr ⟨hx, hxi⟩
  · rw [hdL, ← hKf, hK.isClosed.frontier_eq, hKi]
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hKY hx.1, hx.2⟩⟩
  · intro q t ht
    have hm := (hmatch (q, -t) (by simpa only [abs_neg] using ht)).2
    change d (Real.exp (-t) • (q : E3)) = c₀ (q, -t) at hm
    simpa only [mya, neg_neg] using hm.symm
theorem z1P [Qd (𝓡 3) ∞ M] [T2Space M]
    (U V : Opens M) (e f : Qg M E3)
    (hes : e.source = U) (het : e.target = univ)
    (hfs : f.source = V) (hft : f.target = univ)
    (he : Qf (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : Qf (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hf : Qf (𝓡 3) (𝓡 3) ∞ f f.source)
    (hfi : Qf (𝓡 3) (𝓡 3) ∞ f.symm f.target)
    (hcompact : Qj ((U : Set M) ∪ V))
    (xO : ∃ x : M, (U : Set M) ∪ V = connectedComponent x) :
    Nonempty (aDp .bFK ((U : Set M) ∪ V)) := by
  classical
  obtain ⟨r, b, d, hr, hbs, hds, hbt, hdt, hb, hd, hbi, hdi,
      hcover, a8f, hmatch⟩ :=
    z1N U V e f hes het hfs hft he hei hf hfi hcompact
  let W : Opens M := ⟨(U : Set M) ∪ V, U.isOpen.union V.isOpen⟩
  have hW : Nonempty W := by
    obtain ⟨x, hx⟩ := xO
    exact ⟨⟨x, hx.symm.subset mem_connectedComponent⟩⟩
  obtain ⟨F⟩ := bUE.z1Q
    W hW b d hr hbs hds hbt hdt hb hd hbi hdi hcover a8f hmatch
  let inv : M → W := fun x => if hx : x ∈ W then ⟨x, hx⟩ else Classical.choice hW
  have hinv (x : M) (hx : x ∈ W) : (inv x : M) = x := by simp [inv, hx]
  have fOu : Qf (𝓡 3) (𝓡 3) ∞ inv (W : Set M) := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff W inv (W : Set M) x).mp
    apply contMDiffWithinAt_id.congr
    · intro y hy
      exact hinv y hy
    · exact hinv x hx
  let S : bvX .bFK ((U : Set M) ∪ V) := {
    model := W
    az6 := inferInstance
    aEV := inferInstance
    aKT := inferInstance
    aXi := F.toHomeomorph
    aZO := ⟨F⟩
    forward := Subtype.val
    inverse := inv
    cBp := fun x => x.property
    tA := hinv
    z7 := fun x => Subtype.ext (hinv x x.property)
    aa6 := contMDiff_subtype_val
    yF := fOu }
  exact S.frO hcompact xO
end PoincareMT.dfy
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.dfy
local notation "E3" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qa M] [Qc E3 M]
  [Qd (𝓡 3) ∞ M] [T2Space M]
theorem qB7
    (U V : Opens M) {p : akp}
    (S : ata M p (U : Set M))
    (e : Qg M E3) (hes : e.source = (V : Set M))
    (het : e.target = univ)
    (he : Qf (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : Qf (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hcompact : Qj ((U : Set M) ∪ V))
    (xO : ∃ x : M, (U : Set M) ∪ V = connectedComponent x) :
    Nonempty (aDp .boG ((U : Set M) ∪ V)) := by
  classical
  obtain ⟨a, ha⟩ := Quotient.mk'_surjective p
  obtain ⟨δ, b, c, hδ, hbs, hb0, hb, hbi, hBB, hcs, hct, hc, hci, hcf,
    eyK, hLV, drQ, brD, efw, _⟩ :=
    qB2 U V S a ha hcompact
  let K := S.cover '' bYr.a2a b
  let Y : Opens M := ⟨(U : Set M) ∪ V, U.isOpen.union V.isOpen⟩
  let L := (Y : Set M) \ interior K
  have eZq : Metric.closedBall (0 : E3) 1 ⊆ b.source := by rw [hbs]; exact subset_univ _
  obtain ⟨hKcompact, _, bSL, _, _, _⟩ :=
    bYr.iJX S a ha b eZq hb0 hBB
  have hKY : K ⊆ Y := by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inl (S.image_eq.subset ⟨x,
      bYr.iJY a ha b hb0 hx, rfl⟩)
  obtain ⟨_, hLi, _, _⟩ := Poincare.Topology.j47
    (show IsClopen (Y : Set M) from ⟨hcompact.isClosed, Y.isOpen⟩)
    hcompact hKcompact hKY bSL
  obtain ⟨r, v, hr, hrδ, hvs, _, hv, hvi, hvL, hmatch⟩ :=
    Poincare.Manifold.kG.moT e het he hei
      eyK (hes.symm ▸ hLV) drQ c hc hci hδ hcs.ge
      (fun y hy => hes.symm ▸ (hct hy).2) brD efw
  change v '' Metric.closedBall 0 1 = L at hvL
  have hdis : Disjoint (v '' Metric.ball 0 1) K := by
    rw [v.cbD hvs hvL, hLi]
    exact disjoint_left.mpr (fun _ hx hy => hx.2 hy)
  have hcover : (Y : Set M) = K ∪ v '' Metric.closedBall 0 1 := by
    rw [hvL]
    apply Subset.antisymm
    · intro x hx
      by_cases hxK : x ∈ K
      · exact Or.inl hxK
      · exact Or.inr ⟨hx, fun hi => hxK (interior_subset hi)⟩
    · exact union_subset hKY sdiff_subset
  have h7V (q : aZ) (t : ℝ) (ht : |t| < r) :
      Real.exp t • (q : E3) ∈ b.source ∧ Real.exp t • (q : E3) ∈ v.source ∧
      S.cover (b (Real.exp t • (q : E3))) = v (Real.exp t • (q : E3)) := by
    have hz : (q, t) ∈ c.source := hcs.symm ▸ ⟨mem_univ _, abs_lt.mp (ht.trans hrδ)⟩
    exact ⟨hbs.symm ▸ mem_univ _, (hmatch (q, t) ht).1,
      (hcf (q, t) hz).symm.trans (hmatch (q, t) ht).2.symm⟩
  obtain ⟨P, _, _⟩ := bYr.qB5 S a ha b
    eZq hb hbi hb0 hBB v hvs hv hvi hr h7V hdis Y hcover
  exact P.frO Y hcompact xO
end PoincareMT.dfy
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.dfy
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type u} [Qa M] [Qc E3 M]
  [Qd (𝓡 3) ∞ M] [T2Space M]
theorem z1T
    (U V : Opens M) {p q : akp}
    (S : ata M p (U : Set M))
    (T : ata M q (V : Set M))
    (hcompact : Qj ((U : Set M) ∪ V))
    (xO : ∃ x : M, (U : Set M) ∪ V = connectedComponent x) :
    ∃ kind : bay,
      Nonempty (aDp kind ((U : Set M) ∪ V)) := by
  classical
  obtain ⟨a, ha⟩ := Quotient.mk'_surjective p
  obtain ⟨δ, b, c, hδ, hbs, hb0, hb, hbi, hBB, hcs, hct, hc, hci, hcf,
    eyK, hLV, drQ, brD, efw, z1U⟩ :=
    qB2 U V S a ha hcompact
  let K := S.cover '' bYr.a2a b
  let Y : Opens M := ⟨(U : Set M) ∪ V, U.isOpen.union V.isOpen⟩
  let L := (Y : Set M) \ interior K
  change frontier L = range (fun q : aZ => c (q, 0)) at brD
  change ∀ y ∈ c.target, y ∈ L ↔ (c.symm y).2 ≤ 0 at efw
  have eZq : Metric.closedBall (0 : E3) 1 ⊆ b.source := by rw [hbs]; exact subset_univ _
  obtain ⟨hKcompact, _, bSL, _, _, _⟩ :=
    bYr.iJX S a ha b eZq hb0 hBB
  have hKY : K ⊆ Y := by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inl (S.image_eq.subset ⟨x,
      bYr.iJY a ha b hb0 hx, rfl⟩)
  obtain ⟨_, hLi, _, hLf⟩ := Poincare.Topology.j47
    (show IsClopen (Y : Set M) from ⟨hcompact.isClosed, Y.isOpen⟩)
    hcompact hKcompact hKY bSL
  have hzero (q : aZ) : (q, (0 : ℝ)) ∈ c.source :=
    hcs.symm ▸ ⟨mem_univ _, neg_lt_zero.mpr hδ, hδ⟩
  have eZr : c '' (univ ×ˢ ({0} : Set ℝ)) = frontier L := by
    rw [brD]
    ext x
    constructor
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      exact mem_range_self q
    · rintro ⟨q, rfl⟩
      exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have hLY : L ⊆ Y := sdiff_subset
  have hYL : (Y : Set M) = K ∪ L := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxK : x ∈ K
      · exact Or.inl hxK
      · exact Or.inr ⟨hx, fun hi => hxK (interior_subset hi)⟩
    · exact union_subset hKY hLY
  rcases bYr.z1V T eyK hLV drQ
      (fun q : aZ => c (q, 0))
      (Poincare.qnr c hc hci hzero) brD.symm with hball | bLX
  · obtain ⟨v, hvs, hv, hvi, hvL⟩ := hball
    have eWW : c '' (univ ×ˢ ({0} : Set ℝ)) = v '' Metric.sphere 0 1 := by
      rw [v.bF5 hvs hvL]
      exact eZr
    have mo (q : aZ) (t : ℝ) (ht : 0 < t) (htδ : t < δ) :
        c (q, t) ∉ v '' Metric.closedBall 0 1 := by
      rw [hvL]
      have hz : (q, t) ∈ c.source := hcs.symm ▸ ⟨mem_univ _, by constructor <;> linarith⟩
      intro hmem
      have h := (efw _ (c.map_source hz)).mp hmem
      rw [c.left_inv hz] at h
      exact (not_le_of_gt ht) h
    obtain ⟨r, v', hr, hrδ, hvs', _, hv', eXb, z1W, hmatch⟩ :=
      Poincare.qB3 v hvs hv hvi c hc hci
        hδ hcs.ge eWW mo
    have qB4 : v' '' Metric.closedBall 0 1 = L := z1W.trans hvL
    have hdis : Disjoint (v' '' Metric.ball 0 1) K := by
      rw [v'.cbD hvs' qB4, hLi]
      exact disjoint_left.mpr (fun _ hx hy => hx.2 hy)
    have hcover : (Y : Set M) = K ∪ v' '' Metric.closedBall 0 1 := by rw [qB4]; exact hYL
    have h7V (q : aZ) (t : ℝ) (ht : |t| < r) :
        Real.exp t • (q : E3) ∈ b.source ∧ Real.exp t • (q : E3) ∈ v'.source ∧
        S.cover (b (Real.exp t • (q : E3))) = v' (Real.exp t • (q : E3)) := by
      have hz : (q, t) ∈ c.source := hcs.symm ▸ ⟨mem_univ _, abs_lt.mp (ht.trans hrδ)⟩
      exact ⟨hbs.symm ▸ mem_univ _, (hmatch (q, t) ht).1,
        (hcf (q, t) hz).symm.trans (hmatch (q, t) ht).2.symm⟩
    obtain ⟨P, _, _⟩ := bYr.qB5 S a ha b
      eZq hb hbi hb0 hBB v' hvs' hv' eXb hr h7V hdis Y hcover
    exact ⟨.boG, P.frO Y hcompact xO⟩
  · obtain ⟨SL⟩ := bLX
    obtain ⟨_, _, SK, _⟩ :=
      bYr.qB6 S a ha b eZq hb hbi hb0 hBB
    have hdis : Disjoint (interior L) (interior K) := by
      rw [hLi]
      exact disjoint_left.mpr (fun _ hx hy => hx.2 (interior_subset hy))
    have d8K (y : M) (hy : y ∈ c.target) : y ∈ interior K ↔ 0 < (c.symm y).2 := by
      have hyY : y ∈ Y := Or.inl (hct hy).1
      have heq : y ∈ interior K ↔ y ∉ L := by
        change y ∈ interior K ↔ ¬ (y ∈ Y ∧ y ∉ interior K)
        simp only [hyY, true_and, not_not]
      rw [heq, efw y hy, not_le]
    have hcover : interior L ∪ interior K ∪ c '' (univ ×ˢ ({0} : Set ℝ)) = (Y : Set M) := by
      rw [eZr, hLi, hLf, hKcompact.isClosed.frontier_eq]
      apply Subset.antisymm
      · exact union_subset (union_subset sdiff_subset (interior_subset.trans hKY))
          (sdiff_subset.trans hKY)
      · intro x hx
        by_cases hxK : x ∈ K
        · by_cases hxi : x ∈ interior K
          · exact Or.inl (Or.inr hxi)
          · exact Or.inr ⟨hxK, hxi⟩
        · exact Or.inl (Or.inl ⟨hx, hxK⟩)
    exact ⟨.cmQ,
      bhy.z1X
        Y hcompact xO SL SK (interior_subset.trans hLY) (interior_subset.trans hKY)
        hdis c hc hci hδ hcs.ge (fun _ hy => Or.inl (hct hy).1) z1U d8K hcover⟩
end PoincareMT.dfy
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Metric PoincareMT
open scoped Manifold ContDiff Topology
namespace Poincare
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem z1c
    (b : Qg E3 E3) (hs : closedBall 0 1 ⊆ b.source)
    (hb : Qf (𝓡 3) (𝓡 3) ∞ b b.source)
    (hbi : Qf (𝓡 3) (𝓡 3) ∞ b.symm b.target) :
    ∃ F : Qk (𝓡 3) (𝓡 3) E3 E3 ∞,
      ∀ x ∈ closedBall (0 : E3) 1, F x = b x := by
  let D : Qo (𝓡 3) (𝓡 3) E3 E3 ∞ := {
    toPartialEquiv := b.toPartialEquiv
    open_source := b.open_source
    open_target := b.open_target
    contMDiffOn_toFun := hb
    contMDiffOn_invFun := hbi }
  obtain ⟨f, V, hf, hV, hball, hVs, hfb⟩ :=
    Analysis.do3 (isCompact_closedBall 0 1)
      b.open_source hs b (fun x hx =>
        (hb.contMDiffAt (b.open_source.mem_nhds hx)).contDiffAt.contDiffWithinAt)
  have hder (x : E3) (hx : x ∈ closedBall 0 1) :
      Function.Bijective (fderiv ℝ f x) := by
    have heq : f =ᶠ[𝓝 x] b := Filter.eventuallyEq_of_mem (hV.mem_nhds (hball hx)) hfb
    rw [heq.fderiv_eq]
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ b x :=
      ⟨D, hs hx, fun _ _ => rfl⟩
    have H := (hl.mfderivToContinuousLinearEquiv (by simp)).bijective
    change Function.Bijective (mfderiv (𝓡 3) (𝓡 3) b x) at H
    simpa only [mfderiv_eq_fderiv, TangentSpace] using H
  have hinj : InjOn f (closedBall 0 1) := by
    intro x hx y hy hxy
    apply b.injOn (hs hx) (hs hy)
    simpa only [hfb (hball hx), hfb (hball hy)] using hxy
  obtain ⟨F, hF⟩ := Manifold.kG.qta
    zero_lt_one f hf hinj hder
  exact ⟨F, fun x hx => (hF x hx).trans (hfb (hball hx))⟩
private theorem qBM
    {K : Set E3} (hK : Qj K) (l7 : closure (interior K) = K)
    (c : Qg e8 E3)
    (hc : Qf CylModel (𝓡 3) ∞ c c.source)
    (hci : Qf (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ) (hsource : univ ×ˢ Ioo (-δ) δ ⊆ c.source)
    (cW : frontier K = range (fun q : aZ => c (q, 0)))
    (kH : ∀ y ∈ c.target, y ∈ K ↔ (c.symm y).2 ≤ 0) :
    ∃ F : Qk (𝓡 3) (𝓡 3) E3 E3 ∞,
      ∀ q : aZ, F q = c (q, 0) := by
  obtain ⟨r, b, hr, _, hbs, _, hb, hbi, _, hmatch⟩ :=
    Manifold.kG.moT
      (OpenPartialHomeomorph.refl E3) rfl contMDiffOn_id contMDiffOn_id
      hK (subset_univ _) l7 c hc hci hδ hsource (subset_univ _) cW kH
  obtain ⟨F, hF⟩ := z1c b hbs hb hbi
  refine ⟨F, fun q => ?_⟩
  rw [hF q (sphere_subset_closedBall q.property)]
  simpa using (hmatch (q, 0) (by simpa using hr)).2
theorem mx0
    (c : Qg e8 E3)
    (hc : Qf CylModel (𝓡 3) ∞ c c.source)
    (hci : Qf (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ) (hsource : c.source = univ ×ˢ Ioo (-δ) δ) :
    ∃ F : Qk (𝓡 3) (𝓡 3) E3 E3 ∞,
      ∀ q : aZ, F q = c (q, 0) := by
  let e : (aZ × Ioo (-δ) δ) ≃ₜ c.target := {
    toFun := fun p => ⟨c (p.1, p.2), c.map_source (hsource.symm ▸ ⟨mem_univ _, p.2.property⟩)⟩
    invFun := fun y => ((c.symm y).1, ⟨(c.symm y).2, (hsource ▸ c.map_target y.property).2⟩)
    left_inv := by
      intro p
      have hp : (p.1, (p.2 : ℝ)) ∈ c.source := hsource.ge ⟨mem_univ _, p.2.property⟩
      apply Prod.ext
      · change (c.symm (c (p.1, p.2))).1 = p.1
        exact congrArg Prod.fst (c.left_inv hp)
      · apply Subtype.ext
        change (c.symm (c (p.1, p.2))).2 = p.2
        exact congrArg Prod.snd (c.left_inv hp)
    right_inv := fun y => Subtype.ext (c.right_inv y.property)
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply c.continuousOn.comp_continuous (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))
      intro p
      exact hsource.symm ▸ ⟨mem_univ _, p.2.property⟩
    continuous_invFun := by
      have h := c.continuousOn_symm.comp_continuous continuous_subtype_val
        (fun y : c.target => y.property)
      exact h.fst.prodMk (h.snd.subtype_mk _) }
  let S := range (fun q : aZ => c (q, 0))
  let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := E3) (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one)
  obtain ⟨A, B, hA, hB, _, _, hdis, hcover, hAf, hBf, hneg, hpos⟩ :=
    Topology.fkq hδ c.open_target e
  change A ∪ B = Sᶜ at hcover
  change frontier A = S at hAf
  change frontier B = S at hBf
  have hAB : closure A = Bᶜ := by
    rw [closure_eq_self_union_frontier, hAf]
    have := Set.disjoint_left.mp hdis
    ext x
    have := Set.ext_iff.mp hcover x
    simp only [mem_union, mem_compl_iff] at *
    tauto
  have hBA : closure B = Aᶜ := by
    rw [closure_eq_self_union_frontier, hBf]
    have := Set.disjoint_left.mp hdis
    ext x
    have := Set.ext_iff.mp hcover x
    simp only [mem_union, mem_compl_iff] at *
    tauto
  have abH (y : E3) (hy : y ∈ c.target) : y ∈ A ↔ (c.symm y).2 < 0 := by
    let hp := e.symm ⟨y, hy⟩
    have heq : (e hp : E3) = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    constructor
    · intro hyA
      by_contra hn
      have ht : 0 ≤ (c.symm y).2 := le_of_not_gt hn
      rcases ht.eq_or_lt with hz | hz
      · have hyS : y ∈ S := ⟨(c.symm y).1, by
          change c ((c.symm y).1, 0) = y
          rw [show ((c.symm y).1, (0 : ℝ)) = c.symm y from Prod.ext rfl hz]
          exact c.right_inv hy⟩
        exact (hcover.subset (mem_union_left B hyA)) hyS
      · exact Set.disjoint_left.mp hdis hyA
          (heq ▸ hpos ⟨hp, hz, rfl⟩)
    · intro hz
      exact heq ▸ hneg ⟨hp, hz, rfl⟩
  have mo (y : E3) (hy : y ∈ c.target) : y ∈ B ↔ 0 < (c.symm y).2 := by
    constructor
    · intro hyB
      by_contra hn
      have ht : (c.symm y).2 ≤ 0 := le_of_not_gt hn
      rcases ht.lt_or_eq with hz | hz
      · exact Set.disjoint_left.mp hdis ((abH y hy).mpr hz) hyB
      · have hyS : y ∈ S := ⟨(c.symm y).1, by
          change c ((c.symm y).1, 0) = y
          rw [show ((c.symm y).1, (0 : ℝ)) = c.symm y from Prod.ext rfl hz.symm]
          exact c.right_inv hy⟩
        exact (hcover.subset (mem_union_right A hyB)) hyS
    · intro hz
      have heq : (e (e.symm ⟨y, hy⟩) : E3) = y :=
        congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
      exact heq ▸ hpos ⟨e.symm ⟨y, hy⟩, hz, rfl⟩
  have hS : Qj S := isCompact_range
    (c.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun q => hsource.ge ⟨mem_univ q, neg_lt_zero.mpr hδ, hδ⟩))
  rcases Topology.ioj
      hS hA hB hdis hcover with ⟨hAb, _⟩ | ⟨hBb, _⟩
  · apply qBM
      (K := closure A) (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hAb.closure⟩)
      (by rw [hAB, interior_compl, hBA, compl_compl, hAB]) c hc hci hδ hsource.ge
      (by rw [hAB, frontier_compl, hBf])
    intro y hy
    rw [hAB, mem_compl_iff, mo y hy, not_lt]
  · let R : Qk CylModel CylModel e8 e8 ∞ := {
      toEquiv := (Equiv.refl aZ).prodCongr (Equiv.neg ℝ)
      contMDiff_toFun := contMDiff_fst.prodMk contMDiff_snd.neg
      contMDiff_invFun := contMDiff_fst.prodMk contMDiff_snd.neg }
    let d := R.toHomeomorph.toOpenPartialHomeomorph.trans c
    have hd0 (q : aZ) : d (q, 0) = c (q, 0) := by
      change c (q, -(0 : ℝ)) = c (q, 0)
      rw [neg_zero]
    have hds : univ ×ˢ Ioo (-δ) δ ⊆ d.source := by
      intro z hz
      refine ⟨mem_univ _, hsource.symm ▸ ⟨mem_univ _, ?_⟩⟩
      change -δ < -z.2 ∧ -z.2 < δ
      constructor <;> linarith [hz.2.1, hz.2.2]
    obtain ⟨F, hF⟩ := qBM
      (K := closure B) (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hBb.closure⟩)
      (by rw [hBA, interior_compl, hAB, compl_compl, hBA]) d
      (hc.comp R.contMDiff.contMDiffOn inter_subset_right)
      (R.symm.contMDiff.comp_contMDiffOn (hci.mono inter_subset_left)) hδ hds
      (by rw [hBA, frontier_compl, hAf]; simp only [hd0]; rfl)
      (fun y hy => by
        change y ∈ closure B ↔ -(c.symm y).2 ≤ 0
        rw [hBA, mem_compl_iff, abH y hy.1, not_lt, neg_nonpos])
    exact ⟨F, fun q => (hF q).trans (hd0 q)⟩
end Poincare
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem adtq :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ (U : Set M) (T : ae2 U),
          C.j9.carrier ⊆ U → Disjoint C.vQ U →
          ∃ side : Bool, ∃ a ∈ Ioo (0 : ℝ) 1, T.tail side a ⊆ C.carrier := by
  obtain ⟨ε₀, hε₀, cQ, bTE⟩ := dTm.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε U T j6 hdisj
  have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  obtain ⟨hK, hKC, -, cW, -, -⟩ := bTE C hε 0 ⟨neg_neg_of_pos hR, hR⟩
  let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) 0)
  have aB9 : IsClosed K := hK.isClosed
  have arA : frontier K = C.j9.lK :=
    cW.trans C.j9.bkT
  obtain ⟨a, ha, hneg, hpos, abC, agG⟩ := T.cSx
    C.j9.ctY (C.j9.abQ.trans j6)
  have ha01 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
  have hb01 : 1 - a ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [ha.1, ha.2]
  have kH (V : Set M) (hV : IsPreconnected V)
      (kO : Disjoint V C.j9.lK) :
      V ⊆ interior K ∨ V ⊆ Kᶜ := by
    apply hV.subset_or_subset isOpen_interior aB9.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset)
    intro x hx
    by_cases hxK : x ∈ K
    · left
      by_contra hnot
      exact disjoint_left.mp kO hx (arA ▸
        (show x ∈ frontier K from ⟨subset_closure hxK, hnot⟩))
    · exact Or.inr hxK
  rcases kH (T.tail false a) (T.bJe false ha01).isPreconnected hneg with
      adtr | adts
  · exact ⟨false, a, ha01, adtr.trans (interior_subset.trans hKC)⟩
  rcases kH (T.tail true (1 - a)) (T.bJe true hb01).isPreconnected hpos with
      adtt | adtu
  · exact ⟨true, 1 - a, hb01, adtt.trans (interior_subset.trans hKC)⟩
  have crW : K ∩ U ⊆ T.coordinate '' (univ ×ˢ Icc a (1 - a)) := by
    rintro x ⟨hxK, hxU⟩
    apply agG
    exact ⟨hxU, fun h => h.elim (fun gWt => adts gWt hxK)
      (fun adtv => adtu adtv hxK)⟩
  have hclosure : closure (K ∩ U) ⊆ U :=
    (closure_minimal crW abC.isClosed).trans
      (T.eSt ha.1 hb01.2)
  have fq : C.tZ.center ∈ C.aa4 :=
    C.ar5.symm ▸ C.tZ.aay
  have adtw : C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2) ⊆ K ∩ U := by
    intro x hx
    refine ⟨Or.inr (subset_closure ⟨hx.1, hx.2.1, ?_⟩), j6 hx.1⟩
    linarith [hx.2.2]
  have daZ : C.tZ.center ∈ closure (K ∩ U) :=
    closure_mono adtw (C.aUy fq)
  exact False.elim (disjoint_left.mp hdisj (C.boX fq)
    (hclosure daZ))
theorem rWy :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ (T : aaz g C.epsilon) (a : ℤ), a ∈ T.shape.active →
          T.b9 a = C.j9 →
          (∀ j ∈ T.shape.active, a ≤ j) →
          (∀ j ∈ T.shape.active, a < j → (T.b9 j).center ∉ C.carrier) →
          ∀ {X : Set M} (iG : auu g X),
            iG.carrier = (T.aeA : Set M) →
            ∃ side : Bool, Nonempty (baL C iG side) := by
  obtain ⟨ε₁, hε₁, cQ, hinter⟩ := jKk.{u}
  obtain ⟨ε₂, hε₂, -, htail⟩ := adtq.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε T a ha fO asM akf X iG o7
  obtain ⟨heq, hdisj, model, -⟩ := hinter C (hε.trans (min_le_left _ _))
    T a ha fO asM akf
  rw [← o7] at heq hdisj
  have oq : ae2 (C.carrier ∩ iG.carrier) := by
    rw [o7]
    exact model
  have j6 : C.j9.carrier ⊆ iG.carrier := by
    intro x hx
    exact (heq.symm ▸ hx).2
  obtain ⟨side, s, hs, hsub⟩ := htail C (hε.trans (min_le_right _ _))
    iG.carrier iG.cylinder j6 hdisj
  refine ⟨side, ⟨⟨oq, ⟨s, hs, hsub⟩, ?_⟩⟩⟩
  have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  exact ⟨C.epsilon⁻¹ / 2, ⟨by linarith, by linarith⟩,
    (C.j9.bW9 _ _).trans j6⟩
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem adtx :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (C : nJ g), C.epsilon ≤ ε₀ →
          ∀ {U : Set M}, IsOpen U → U ⊆ C.carrier →
            ae2 U →
            (∃ a ∈ Ioo 0 C.epsilon⁻¹, C.j9.region a C.epsilon⁻¹ ⊆ U) →
            ∃ s ∈ Ioo 0 C.epsilon⁻¹, ∃ δ : ℝ,
              0 < δ ∧ 0 < s - δ ∧ s + δ < C.epsilon⁻¹ ∧
              C.j9.region (s - δ) C.epsilon⁻¹ ⊆ U ∧
              let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) s)
              IsCompact K ∧ K ⊆ C.carrier ∧
                interior K = C.vQ ∪ C.j9.region (-C.epsilon⁻¹) s ∧
                frontier K = range (fun q : aZ => C.j9.cO (q, s)) ∧
                C.vQ ⊆ interior K ∧
                U \ K = C.j9.region s C.epsilon⁻¹ ∧
                IsConnected (U ∩ interior K) ∧ IsConnected (U \ K) ∧
                (U ∩ interior K) ∪ (U \ K) = U \ frontier K ∧
                (∀ x ∈ U ∩ interior K,
                  connectedComponentIn (U \ frontier K) x = U ∩ interior K) ∧
                (∀ x ∈ U \ K, connectedComponentIn (U \ frontier K) x = U \ K) ∧
                ∀ L : Set M, IsCompact L → L ⊆ U →
                  ¬ U ∩ interior K ⊆ L ∧ ¬ U \ K ⊆ L := by
  obtain ⟨ε₁, hε₁, cQ, bTE⟩ := dTm.{u}
  obtain ⟨ε₂, hε₂, _, kO⟩ := rWD.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε U hU hUC T htail
  obtain ⟨a, ha, haU⟩ := htail
  let S := T.coordinate '' (univ ×ˢ Icc (1 / 2 : ℝ) (1 / 2))
  have hS : IsCompact S := T.aOz (by norm_num) (by norm_num)
  have hSU : S ⊆ U := T.eSt (by norm_num) (by norm_num)
  obtain ⟨b, hb, hbS⟩ := kO C (hε.trans (min_le_right _ _)) hS (hSU.trans hUC)
  let c := max a b
  have hc : c ∈ Ioo 0 C.epsilon⁻¹ :=
    ⟨ha.1.trans_le (le_max_left _ _), max_lt ha.2 hb.2⟩
  let s := (c + C.epsilon⁻¹) / 2
  let δ := (C.epsilon⁻¹ - c) / 4
  have hs : s ∈ Ioo 0 C.epsilon⁻¹ := by dsimp [s]; constructor <;> linarith [hc.1, hc.2]
  have hδ : 0 < δ := by dsimp [δ]; linarith [hc.2]
  have hcs : c < s - δ := by dsimp [s, δ]; linarith [hc.2]
  have hlo : 0 < s - δ := hc.1.trans hcs
  have hhi : s + δ < C.epsilon⁻¹ := by dsimp [s, δ]; linarith [hc.2]
  have eDX : C.j9.region (s - δ) C.epsilon⁻¹ ⊆ U := by
    intro x hx
    exact haU ⟨hx.1, ((le_max_left _ _).trans_lt hcs).trans hx.2.1, hx.2.2⟩
  have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  obtain ⟨hK, hKC, hint, cW, _, lP⟩ := bTE C
    (hε.trans (min_le_left _ _)) s ⟨(neg_lt_zero.mpr hR).trans hs.1, hs.2⟩
  let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) s)
  let P := C.j9.region s C.epsilon⁻¹
  have hPU : P ⊆ U := fun x hx => eDX ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
  have ntf : C.carrier \ K = P := by
    ext x
    constructor
    · rintro ⟨hxC, hxK⟩
      have arW := (C.b1R ▸ hxC).resolve_left
        (fun hx => hxK (Or.inl hx))
      have hz := (C.j9.aa3 x arW).2
      rw [C.afa] at hz
      refine ⟨arW, ?_, hz.2⟩
      by_contra h
      rcases lt_or_eq_of_le (le_of_not_gt h) with hlt | heq
      · exact hxK (interior_subset (hint.symm ▸ Or.inr ⟨arW, hz.1, hlt⟩))
      · apply hxK
        apply hK.isClosed.frontier_subset
        rw [cW]
        refine ⟨(C.j9.dD x).1, ?_⟩
        rw [← heq]
        exact C.j9.aif arW
    · intro hx
      refine ⟨C.aoh hx.1, ?_⟩
      intro hxK
      by_cases hxi : x ∈ interior K
      · rcases hint ▸ hxi with aj8 | hxneg
        · exact disjoint_left.mp C.byD aj8 hx.1
        · exact lt_asymm hxneg.2.2 hx.2.1
      · have hxf : x ∈ frontier K := hK.isClosed.frontier_eq.symm ▸ ⟨hxK, hxi⟩
        obtain ⟨q, hq⟩ := cW.subset hxf
        have hdom : (q, s) ∈ C.j9.acG := by
          rw [d9.acG, C.afa]
          exact ⟨mem_univ _, (neg_lt_zero.mpr hR).trans hs.1, hs.2⟩
        have hh := hx.2.1
        rw [← hq, C.j9.aib hdom] at hh
        exact lt_irrefl _ hh
  have e6G : U \ K = P := by
    apply Subset.antisymm
    · exact fun x hx => ntf.subset ⟨hUC hx.1, hx.2⟩
    · exact fun x hx => ⟨hPU hx, (ntf.superset hx).2⟩
  have ad6 : C.j9.region (s - δ) (s + δ) ⊆ U := by
    intro x hx
    exact eDX ⟨hx.1, hx.2.1, hx.2.2.trans hhi⟩
  obtain ⟨hcA, hcB, hcover, adty, adtz⟩ := C.lEY
    hU T.aNT hK.isClosed hδ ((neg_lt_zero.mpr hR).trans hlo)
    hhi ad6 hint cW
  have hPS : Disjoint P S := by
    apply disjoint_left.mpr
    intro x hx hxS
    exact disjoint_left.mp hbS hxS ⟨hx.1,
      ((le_max_right _ _).trans_lt hcs).trans (by linarith [hx.2.1]), hx.2.2⟩
  have bUU : IsConnected P := by
    apply C.j9.aXh
    · rw [C.afa]; linarith [hs.1]
    · rw [C.afa]
    · exact hs.2
  have kF :
      (∀ x ∈ P, (T.inverse x).2 < 1 / 2) ∨
        (∀ x ∈ P, 1 / 2 < (T.inverse x).2) := by
    have adtA : IsPreconnected ((fun x => (T.inverse x).2) '' P) :=
      bUU.isPreconnected.image _ (T.yF.continuousOn.snd.mono hPU)
    have lZt : (fun x => (T.inverse x).2) '' P ⊆ Iio (1 / 2) ∪ Ioi (1 / 2) := by
      rintro t ⟨x, hx, rfl⟩
      have hne : (T.inverse x).2 ≠ 1 / 2 := by
        intro heq
        exact disjoint_left.mp hPS hx
          ⟨T.inverse x, ⟨mem_univ _, heq.ge, heq.le⟩, T.z7 (hPU hx)⟩
      exact lt_or_gt_of_ne hne
    rcases adtA.subset_or_subset isOpen_Iio isOpen_Ioi
      (disjoint_left.mpr fun _ hl hr => lt_asymm hl hr) lZt with hh | hh
    · exact Or.inl fun x hx => hh (mem_image_of_mem _ hx)
    · exact Or.inr fun x hx => hh (mem_image_of_mem _ hx)
  refine ⟨s, hs, δ, hδ, hlo, hhi, eDX, hK, hKC, hint, cW, lP,
    e6G, hcA, hcB, hcover, adty, adtz, ?_⟩
  intro L hL hLU
  constructor
  · intro hAL
    have hfU : frontier K ⊆ U := by
      rw [cW]
      rintro x ⟨q, rfl⟩
      have hdom : (q, s) ∈ C.j9.acG := by
        rw [d9.acG, C.afa]
        exact ⟨mem_univ _, (neg_lt_zero.mpr hR).trans hs.1, hs.2⟩
      apply ad6
      refine ⟨C.j9.acj hdom, ?_⟩
      rw [C.j9.aib hdom]
      constructor <;> dsimp <;> linarith
    obtain ⟨r, hr, hn, hp, _, _⟩ := T.cSx
      (hL.union (hK.of_isClosed_subset isClosed_frontier
        hK.isClosed.frontier_subset)) (union_subset hLU hfU)
    have fTa : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
    have hrc : 1 - r ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hr.1, hr.2]
    have hpoint (x : M) (hxU : x ∈ U) (hxP : x ∉ P)
        (i7x : x ∉ L ∪ frontier K) : False := by
      have hxK : x ∈ K := by
        by_contra h
        exact hxP (e6G.subset ⟨hxU, h⟩)
      have hxi : x ∈ interior K := by
        by_contra h
        exact i7x (Or.inr (hK.isClosed.frontier_eq.symm ▸ ⟨hxK, h⟩))
      exact i7x (Or.inl (hAL ⟨hxU, hxi⟩))
    rcases kF with hh | hh
    · obtain ⟨x, hx⟩ := (T.bJe true hrc).nonempty
      have hxt := (T.a3d true hrc).mp hx
      exact hpoint x hxt.1 (fun hxP => by have h := hh x hxP; dsimp at hxt; linarith [hr.2])
        (fun hxL => disjoint_left.mp hp hx hxL)
    · obtain ⟨x, hx⟩ := (T.bJe false fTa).nonempty
      have hxt := (T.a3d false fTa).mp hx
      exact hpoint x hxt.1 (fun hxP => by have h := hh x hxP; dsimp at hxt; linarith [hr.2])
        (fun hxL => disjoint_left.mp hn hx hxL)
  · intro hBL
    have hEq : C.carrier = K ∪ L := by
      apply Subset.antisymm
      · intro x hxC
        by_cases hxK : x ∈ K
        · exact Or.inl hxK
        · exact Or.inr (hBL (e6G.superset (ntf.subset ⟨hxC, hxK⟩)))
      · exact union_subset hKC (hLU.trans hUC)
    exact C.dcu (hEq ▸ hK.union hL)
end PoincareMT.nJ
namespace PoincareMT.baL
theorem adtl :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {X : Set M},
        ∀ {C : nJ g} {T : auu g X} {side : Bool},
          baL C T side → C.epsilon ≤ ε₀ →
          let U := C.carrier ∩ T.carrier
          ∃ s ∈ Ioo 0 C.epsilon⁻¹, ∃ δ : ℝ,
            0 < δ ∧ 0 < s - δ ∧ s + δ < C.epsilon⁻¹ ∧
            C.j9.region (s - δ) C.epsilon⁻¹ ⊆ U ∧
            let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) s)
            IsCompact K ∧ K ⊆ C.carrier ∧
              interior K = C.vQ ∪ C.j9.region (-C.epsilon⁻¹) s ∧
              frontier K = range (fun q : aZ => C.j9.cO (q, s)) ∧
              C.vQ ⊆ interior K ∧
              U \ K = C.j9.region s C.epsilon⁻¹ ∧
              IsConnected (U ∩ interior K) ∧ IsConnected (U \ K) ∧
              (U ∩ interior K) ∪ (U \ K) = U \ frontier K ∧
              (∀ x ∈ U ∩ interior K,
                connectedComponentIn (U \ frontier K) x = U ∩ interior K) ∧
              (∀ x ∈ U \ K, connectedComponentIn (U \ frontier K) x = U \ K) ∧
              ∀ L : Set M, IsCompact L → L ⊆ U →
                ¬ U ∩ interior K ⊆ L ∧ ¬ U \ K ⊆ L := by
  obtain ⟨ε₀, hε₀, cQ, sO⟩ :=
    nJ.adtx.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g X C T side A hC
  apply sO C hC (C.rO.inter T.rO) inter_subset_left A.b1q
  obtain ⟨a, ha, htail⟩ := A.cl8
  exact ⟨a, ha, fun x hx => ⟨C.aoh hx.1, htail hx⟩⟩
end PoincareMT.baL
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem adsB :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
        ∀ (C D : nJ g), C.epsilon ≤ ε₀ → D.epsilon = C.epsilon →
          (frontier C.carrier ∩ D.core).Nonempty →
          (¬ C.carrier ⊆ D.carrier) →
          C.carrier ∪ D.carrier = connectedComponent C.tZ.center ∧
            Qj (C.carrier ∪ D.carrier) := by
  obtain ⟨ε₀, hε₀, cQ, aIE⟩ := adsE.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C D hC hDC kS g1F
  by_cases nZ : (D.aa4 ∩ C.carrier).Nonempty
  · by_cases aRG : D.aa4 ⊆ C.carrier
    · apply C.pWG D aRG
      obtain ⟨x, hx, hxD⟩ := kS
      exact ⟨x, hx, D.aUF hxD⟩
    · exact (aIE C D hC hDC nZ aRG).resolve_left g1F
  · have hdis : Disjoint C.carrier D.aa4 :=
      (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp nZ)).symm
    have lP := D.pWF
      C.aNT.isPreconnected hdis kS
    exact False.elim (g1F (lP.trans D.aWy))
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem jKY :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {B ε : ℝ},
        0 < ε → ε ≤ ε₀ → ∀ A : Set (nJ g),
        (∀ C ∈ A, C.aan ≤ B) → (∀ C ∈ A, C.epsilon = ε) →
        ∀ C₀ ∈ A, ∃ C ∈ A, C₀.carrier ⊆ C.carrier ∧
          ∀ D ∈ A, C.carrier ⊆ D.carrier → Disjoint (frontier C.carrier) D.vQ := by
  obtain ⟨ε₀, hε₀, cQ, adtG⟩ := adtB.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g B ε hεpos hε A hB aap C₀ hC₀
  let R : A → A → Prop := fun D C =>
    C.val.carrier ⊆ D.val.carrier ∧ (frontier C.val.carrier ∩ D.val.vQ).Nonempty
  have hwf : WellFounded R := by
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    refine ⟨?_⟩
    rintro ⟨S, hS⟩
    exact adtG hεpos hε (fun n => (S n).val)
      (fun n => hB _ (S n).property) (fun n => aap _ (S n).property) hS
  let T : Set A := {C | C₀.carrier ⊆ C.val.carrier}
  obtain ⟨C, hC, hmax⟩ := hwf.has_min T ⟨⟨C₀, hC₀⟩, Subset.rfl⟩
  refine ⟨C.val, C.property, hC, ?_⟩
  intro D hD hCD
  apply disjoint_iff_inter_eq_empty.mpr
  apply not_nonempty_iff_eq_empty.mp
  intro kS
  exact hmax ⟨D, hD⟩ (hC.trans hCD) ⟨hCD, kS⟩
end PoincareMT.nJ
namespace PoincareMT.avV
theorem jKY :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ H : avV g, H.epsilon ≤ ε₀ →
        ∀ C₀ ∈ H.caps, ∃ C ∈ H.caps, C₀.carrier ⊆ C.carrier ∧
          ∀ D ∈ H.caps, C.carrier ⊆ D.carrier →
            Disjoint (frontier C.carrier) D.vQ := by
  obtain ⟨ε₀, hε₀, cQ, hmax⟩ := nJ.jKY.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g H hε C₀ hC₀
  exact hmax H.epsilon_pos hε H.caps H.bFU H.aPS C₀ hC₀
end PoincareMT.avV
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
theorem adtW :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → ∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active,
          at2 (C.aeA : Set M)
            (C.b9 i).lK (C.b9 j).lK := by
  obtain ⟨ε₀, hε₀, cQ, hpair⟩ := d9.adtX.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε
  have hsub (i : ℤ) (hi : i ∈ C.shape.active) :
      (C.b9 i).carrier ⊆ (C.aeA : Set M) :=
    fun x hx => mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
  have hadj (i : ℤ) (hi : i ∈ C.shape.active) (hi' : i + 1 ∈ C.shape.active) :
      at2 (C.aeA : Set M)
        (C.b9 i).lK (C.b9 (i + 1)).lK := by
    have he := C.aaX i hi
    have he' := C.aaX (i + 1) hi'
    obtain ⟨_, hleft, hright⟩ := hpair (C.b9 i) (C.b9 (i + 1))
      (he.symm ▸ hε) (he'.symm ▸ hε)
      (by simpa only [he'] using (C.aBY i hi hi').2)
      (by simpa only [he, he'] using C.aGi i hi hi')
    exact (hleft.trans hright.symm).mono (union_subset (hsub i hi) (hsub (i + 1) hi'))
  have hle (i j : ℤ) (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active) (hij : i ≤ j) :
      at2 (C.aeA : Set M)
        (C.b9 i).lK (C.b9 j).lK := by
    have hn : ∀ n : ℕ, i + (n : ℤ) ∈ C.shape.active →
        at2 (C.aeA : Set M)
          (C.b9 i).lK (C.b9 (i + (n : ℤ))).lK := by
      intro n
      induction n with
      | zero =>
        intro _
        simpa using ((C.b9 i).oV9).mono (hsub i hi)
      | succ n ih =>
        intro hn
        have hmid : i + (n : ℤ) ∈ C.shape.active :=
          C.shape.cIw.out hi hn ⟨by omega, by omega⟩
        have hnext : i + (n : ℤ) + 1 ∈ C.shape.active := by simpa [add_assoc] using hn
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
          (ih hmid).trans (hadj (i + (n : ℤ)) hmid hnext)
    have heq : i + ((j - i).toNat : ℤ) = j := by omega
    simpa only [heq] using hn (j - i).toNat (heq.symm ▸ hj)
  intro i hi j hj
  obtain hij | hji := le_total i j
  · exact hle i j hi hj hij
  · exact (hle j i hj hi hji).symm
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
theorem aaz.kwl :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qc (Qb ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) {a b : ℤ},
      C.shape = ae6.finite a b → epsilon ≤ oB →
      ∀ (N' : d9 g), N' ∈ C.axq →
      N'.epsilon = epsilon →
      N'.center ∈ closure ((C.b9 b).region 0 epsilon⁻¹) →
      N'.center ∉ (⋃ i ∈ C.shape.active, (C.b9 i).carrier) →
      (∃ (R : d9 g) (D : aaz g epsilon),
        (R = N' ∨ R = N'.reverse) ∧ R.btt N' ∧
        D.shape = ae6.finite a (b + 1) ∧
        D.axq = C.axq ∧
        D.b9 = Function.update C.b9 (b + 1) R ∧
        closure ((C.b9 b).region (epsilon⁻¹ / 2) epsilon⁻¹) ⊆
          R.carrier ∧
        closure (R.region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) ⊆
          (C.b9 b).carrier) ∨
      (∀ c ∈ Ioo (-epsilon⁻¹) 0,
        ¬ Disjoint N'.carrier ((C.b9 a).region (-epsilon⁻¹) c)) := by
  classical
  obtain ⟨et, htpos, fhX, aeF⟩ :=
    d9.i6K.{u}
  obtain ⟨el, bsA, _, jG⟩ := d9.rTt.{u}
  obtain ⟨eo, ggi, _, aAg⟩ := d9.gxT.{u}
  obtain ⟨ep, hppos, _, cW⟩ := d9.lmX.{u}
  obtain ⟨ec, hcpos, _, hclosed⟩ :=
    d9.lnl.{u}
  obtain ⟨es, agR, _, jg⟩ :=
    d9.b1i.{u} (α := (1 / 1000 : ℝ))
      (by norm_num)
  obtain ⟨ea, hapos, _, _⟩ :=
    d9.ieC.{u}
      (η := (1 / 1000 : ℝ)) (by norm_num)
  let B0 : ℝ := Real.sqrt 2 * (Real.pi + 1)
  have hB0 : 0 < B0 := by dsimp only [B0]; positivity
  have hden : 0 < 10000 * (B0 + 1) := by positivity
  refine ⟨min et (min el (min eo (min ep (min ec (min es (min ea
    (min (1 / 10000) (1 / (10000 * (B0 + 1)))))))))),
    lt_min htpos (lt_min bsA (lt_min ggi (lt_min hppos (lt_min hcpos
      (lt_min agR (lt_min hapos (lt_min (by norm_num) (div_pos zero_lt_one hden)))))))),
    (min_le_left _ _).trans fhX, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a b hshape hepsilon N' hsource fzR hy aoF
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let L : ℝ := epsilon⁻¹
  let N := C.b9 a
  let B := C.b9 b
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  change N'.center ∈ closure (B.region 0 L) at hy
  change N'.center ∉ U at aoF
  by_cases aqe : ∀ c ∈ Ioo (-L) 0, ¬ Disjoint N'.carrier (N.region (-L) c)
  · exact Or.inr aqe
  push Not at aqe
  obtain ⟨c, hc, j8⟩ := aqe
  rcases le_min_iff.mp hepsilon with ⟨het, hrest⟩
  rcases le_min_iff.mp hrest with ⟨hel, hrest⟩
  rcases le_min_iff.mp hrest with ⟨heo, hrest⟩
  rcases le_min_iff.mp hrest with ⟨hep, hrest⟩
  rcases le_min_iff.mp hrest with ⟨hec, hrest⟩
  rcases le_min_iff.mp hrest with ⟨hes, hrest⟩
  rcases le_min_iff.mp hrest with ⟨_, hrest⟩
  rcases le_min_iff.mp hrest with ⟨eET, i6Y⟩
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha : a ∈ C.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb : b ∈ C.shape.active := (aaD b).mpr ⟨hab, le_rfl⟩
  have heN : N.epsilon = epsilon := C.aaX a ha
  have heB : B.epsilon = epsilon := C.aaX b hb
  have aqp : 0 < epsilon := heN ▸ N.epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have lxH : 0 < B.scale := B.iO
  have hNU (i : ℤ) (hi : i ∈ C.shape.active) : (C.b9 i).carrier ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨i, hi, hx⟩
  have hyB : N'.center ∉ B.carrier := fun hx => aoF (hNU b hb hx)
  have cl5 : N'.center ∈ closure (B.region 0 B.epsilon⁻¹) := by
    simpa only [heB] using hy
  obtain ⟨R, f, atG, hfs, avs, adiu, r7⟩ :=
    aAg B N' (by rw [heB]; exact heo) (fzR.trans heB.symm) cl5 hyB
  have heR : R.epsilon = epsilon := by rcases atG with rfl | rfl <;> exact fzR
  have hRc : R.center = N'.center := by rcases atG with rfl | rfl <;> rfl
  have hRu : R.carrier = N'.carrier := by rcases atG with rfl | rfl <;> rfl
  have aeG : R.btt N' := by
    rcases atG with rfl | rfl
    · refine ⟨rfl, rfl, rfl, rfl, rfl, 1, Or.inl rfl, ?_⟩
      intro z _
      simp
    · refine ⟨rfl, rfl, rfl, rfl, rfl, -1, Or.inr rfl, ?_⟩
      intro z _
      change N'.cO (z.1, -z.2) = N'.cO (z.1, -1 * z.2)
      simp
  have hyR : R.center ∉ U := by rw [hRc]; exact aoF
  have kxI : R.center ∈ closure (B.region 0 B.epsilon⁻¹) := by rw [hRc]; exact cl5
  have nrr : R.center ∉ B.carrier := by rw [hRc]; exact hyB
  have gO5 : Disjoint R.carrier (N.region (-L) c) := by rw [hRu]; exact j8
  have hcR := (R.aDr R.center).mp R.aay
  let W : Set M := U ∪ R.carrier
  have hUW : U ⊆ W := subset_union_left
  have hRW : R.carrier ⊆ W := subset_union_right
  have hNW (i : ℤ) (hi : i ∈ C.shape.active) : (C.b9 i).carrier ⊆ W :=
    (hNU i hi).trans hUW
  have cFv : IsOpen U :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (C.b9 i).rO
  let P : ℤ → Prop := fun i => ∃ F : M → ℝ,
    Qi F W ∧
      (∀ x ∈ (C.b9 i).carrier, F x = ((C.b9 i).dD x).2) ∧
      (∀ x ∈ W, x ∉ (C.b9 i).carrier → F x = -L ∨ F x = L) ∧
      (∀ x ∈ W, x ∉ U → F x = L)
  have hbase : P a := by
    let F : M → ℝ := fun x => if x ∈ N.carrier then (N.dD x).2 else L
    have aL7 (x : M) (hx : x ∈ N.carrier) : F x = (N.dD x).2 := by
      simp only [F, if_pos hx]
    have ayo (x : M) (hx : x ∉ N.carrier) : F x = L := by
      simp only [F, if_neg hx]
    have dMp (x : M) : F x ≤ L := by
      by_cases hx : x ∈ N.carrier
      · rw [aL7 x hx]
        simpa only [heN] using (N.aa3 x hx).2.2.le
      · rw [ayo x hx]
    have hFU : Qi F U := (C.eFl hshape).1
    have hcont (x : M) (hx : x ∈ W) : ContinuousAt F x := by
      by_cases hxU : x ∈ U
      · exact hFU.continuousAt (cFv.mem_nhds hxU)
      have hxR : x ∈ R.carrier := hx.resolve_left hxU
      by_cases hxN : x ∈ N.carrier
      · have hd := N.afX.continuousOn.continuousAt
          (N.rO.mem_nhds hxN)
        apply hd.snd.congr_of_eventuallyEq
        filter_upwards [N.rO.mem_nhds hxN] with z hz
        exact aL7 z hz
      · change Filter.Tendsto F (nhds x) (nhds (F x))
        rw [ayo x hxN]
        apply tendsto_order.mpr
        constructor
        · intro d hd
          let K := N.cO '' (univ ×ˢ Icc c d)
          have aB9 : IsClosed K :=
            (N.aOz (by rw [heN]; exact hc.1)
              (by rw [heN]; exact hd)).isClosed
          have hKsub : K ⊆ N.carrier := by
            rintro z ⟨w, hw, rfl⟩
            apply N.acj
            refine ⟨mem_univ _, ?_, ?_⟩ <;> rw [heN]
            · exact hc.1.trans_le hw.2.1
            · exact hw.2.2.trans_lt hd
          have hxK : x ∉ K := fun h => hxN (hKsub h)
          filter_upwards [(R.rO.inter aB9.isOpen_compl).mem_nhds
            ⟨hxR, hxK⟩] with z hz
          by_cases hzN : z ∈ N.carrier
          · rw [aL7 z hzN]
            have hcz : c ≤ (N.dD z).2 := by
              by_contra h
              have hh := (N.aa3 z hzN).2.1
              rw [heN] at hh
              exact Set.disjoint_left.mp gO5 hz.1 ⟨hzN, hh, lt_of_not_ge h⟩
            by_contra h
            exact hz.2 ⟨N.dD z, ⟨mem_univ _, hcz, le_of_not_gt h⟩,
              N.an7 hzN⟩
          · rw [ayo z hzN]
            exact hd
        · intro d hd
          exact Filter.Eventually.of_forall fun z => (dMp z).trans_lt hd
    refine ⟨F, continuousOn_of_forall_continuousAt hcont, aL7, ?_, ?_⟩
    · intro x _ hx
      exact Or.inr (ayo x hx)
    · intro x _ hx
      exact ayo x (fun h => hx (hNU a ha h))
  have hstep (i : ℤ) (hi : i ∈ C.shape.active) (hi1 : i + 1 ∈ C.shape.active)
      (hPi : P i) : P (i + 1) := by
    obtain ⟨F, hFc, aL7, bu5, abY⟩ := hPi
    let G : M → ℝ := fun x => if x ∈ (C.b9 (i + 1)).carrier then
      ((C.b9 (i + 1)).dD x).2 else if F x < 3 * L / 4 then -L else L
    have adx := aeF (C.b9 i) (C.b9 (i + 1))
      (by rw [C.aaX i hi]; exact het)
      ((C.aaX (i + 1) hi1).trans (C.aaX i hi).symm)
    simp only [C.aaX i hi] at adx
    have hGc : Qi G W := adx
      (C.aBY i hi hi1).1
      (C.aGi i hi hi1) W (hNW i hi) (hNW (i + 1) hi1)
      F hFc aL7 bu5
    refine ⟨G, hGc, ?_, ?_, ?_⟩
    · intro x hx
      simp only [G, if_pos hx]
    · intro x _ hx
      by_cases ht : F x < 3 * L / 4
      · exact Or.inl (by simp only [G, if_neg hx, if_pos ht])
      · exact Or.inr (by simp only [G, if_neg hx, if_neg ht])
    · intro x hx atQ
      have aPb : x ∉ (C.b9 (i + 1)).carrier := fun h => atQ (hNU (i + 1) hi1 h)
      have hFx := abY x hx atQ
      simp only [G, if_neg aPb, hFx, if_neg (by linarith only [hL] : ¬ L < 3 * L / 4)]
  have g1m (i : ℤ) (hi : i ∈ C.shape.active) : P i := by
    refine Int.leInduction (motive := fun j _ => j ≤ b → P j)
      (fun _ => hbase) ?_ i ((aaD i).mp hi).1 ((aaD i).mp hi).2
    intro j haj ih hjb
    have hj : j ∈ C.shape.active := (aaD j).mpr ⟨haj, by omega⟩
    have hj1 : j + 1 ∈ C.shape.active := (aaD (j + 1)).mpr ⟨by omega, hjb⟩
    exact hstep j hj hj1 (ih (by omega))
  have adh (i : ℤ) (hi : i ∈ C.shape.active) (F : M → ℝ)
      (hFc : Qi F W)
      (aL7 : ∀ x ∈ (C.b9 i).carrier, F x = ((C.b9 i).dD x).2)
      (bu5 : ∀ x ∈ W, x ∉ (C.b9 i).carrier → F x = -L ∨ F x = L)
      (abY : ∀ x ∈ W, x ∉ U → F x = L) :
      ∀ x ∈ R.carrier, -L / 5 < F x := by
    have h := jG (C.b9 i) R (by rw [C.aaX i hi]; exact hel)
      (heR.trans (C.aaX i hi).symm)
    simp only [C.aaX i hi] at h
    exact h W hRW F hFc aL7 bu5 (abY R.center (hRW hcR.1) hyR)
  have fOl (i : ℤ) (hi : i ∈ C.shape.active) :
      Disjoint R.carrier ((C.b9 i).region (-L) (-L / 2)) := by
    obtain ⟨F, hFc, aL7, bu5, abY⟩ := g1m i hi
    apply Set.disjoint_left.mpr
    intro x hxR hxi
    have hlo := adh i hi F hFc aL7 bu5 abY x hxR
    rw [aL7 x hxi.1] at hlo
    linarith only [hlo, hxi.2.2, hL]
  obtain ⟨F, hFc, aL7, bu5, abY⟩ := g1m b hb
  have daA := adh b hb F hFc aL7 bu5 abY
  have djD : F R.center = L := abY R.center (hRW hcR.1) hyR
  have aiw : B.region (L / 2) L ⊆ R.carrier ∧
      ENNReal.ofReal ((0.99 : ℝ) * B.scale * L) ≤ g.edist B.center R.center ∧
      g.edist B.center R.center ≤ ENNReal.ofReal ((1.01 : ℝ) * B.scale * L) := by
    simpa only [heB] using cW B R (by rw [heB]; exact hep)
      (heR.trans heB.symm) kxI nrr
  have kxH : closure (B.region (L / 2) L) ⊆ R.carrier := by
    simpa only [heB] using hclosed B R (by rw [heB]; exact hec)
      (heR.trans heB.symm) kxI nrr
  have hinter : (B.carrier ∩ R.carrier).Nonempty := by
    obtain ⟨z, hzR, hzB⟩ := mem_closure_iff.mp kxI R.carrier R.rO hcR.1
    exact ⟨z, hzB.1, hzR⟩
  let T : ℝ := 3 * L / 4
  let S : Set M := range (fun q : aZ => B.cO (q, T))
  have hT : T ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
    rw [heB]
    change -L < T ∧ T < L
    dsimp only [T]
    constructor <;> linarith only [hL]
  have hf : Qm f := hfs.continuous
  have kxJ (q : aZ) : -L < f q ∧ f q < L := by
    simpa only [heR, Set.mem_Ioo, L] using avs q
  have nrt (q : aZ) : -(3 * L / 10) < f q ∧ f q < -(L / 5) := by
    simpa only [heB] using adiu q
  have kwR : S = range (fun q : aZ => R.cO (q, f q)) := by
    simpa only [S, T, heB] using r7
  have oW (x : M) (hx : x ∈ R.carrier) : F x = T ↔ x ∈ S := by
    by_cases hxB : x ∈ B.carrier
    · rw [aL7 x hxB]
      constructor
      · intro heq
        refine ⟨(B.dD x).1, ?_⟩
        rw [← heq]
        exact B.an7 hxB
      · rintro ⟨q, rfl⟩
        rw [B.aon (q, T) hT]
    · have hne : F x ≠ T := by
        rcases bu5 x (hRW hx) hxB with h | h <;>
          dsimp only [T] <;> linarith only [h, hL]
      refine iff_of_false hne ?_
      rintro ⟨q, hq⟩
      exact hxB (hq ▸ B.acj ⟨mem_univ _, hT⟩)
  have ayt (x : M) (hx : x ∈ R.carrier) :
      x ∈ S ↔ (R.dD x).2 = f (R.dD x).1 := by
    rw [kwR]
    constructor
    · rintro ⟨q, rfl⟩
      rw [R.aon (q, f q) (avs q)]
    · intro heq
      refine ⟨(R.dD x).1, ?_⟩
      change R.cO ((R.dD x).1,
        f (R.dD x).1) = x
      rw [← heq]
      exact R.an7 hx
  let ctL : Set e8 := {z | -L < z.2 ∧ z.2 < f z.1}
  let ca1 : Set e8 := {z | f z.1 < z.2 ∧ z.2 < L}
  let a23 := R.cO '' ctL
  let a5E := R.cO '' ca1
  have bS7 : ctL ⊆ R.acG := by
    intro z hz
    exact ⟨mem_univ _, by simpa only [heR] using
      (show                z.2 ∈ Ioo (-L) L from ⟨hz.1, hz.2.trans (kxJ z.1).2⟩)⟩
  have bW1 : ca1 ⊆ R.acG := by
    intro z hz
    exact ⟨mem_univ _, by simpa only [heR] using
      (show                z.2 ∈ Ioo (-L) L from ⟨(kxJ z.1).1.trans hz.1, hz.2⟩)⟩
  have aec : IsConnected a23 :=
    (bW2 continuous_const hf
      (fun q => (kxJ q).1)).image _ (R.acz.continuousOn.mono bS7)
  have aeB : IsConnected a5E :=
    (bW2 hf continuous_const
      (fun q => (kxJ q).2)).image _ (R.acz.continuousOn.mono bW1)
  have rTw : a23 ⊆ R.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact R.acj (bS7 hz)
  have rTx : a5E ⊆ R.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact R.acj (bW1 hz)
  have bL3 (x : M) (hx : x ∈ R.carrier) :
      x ∈ a23 ↔ (R.dD x).2 < f (R.dD x).1 := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [R.aon z (bS7 hz).2] using hz.2
    · intro hlt
      have hd := (R.aa3 x hx).2.1
      rw [heR] at hd
      exact ⟨R.dD x, ⟨hd, hlt⟩, R.an7 hx⟩
  have bL4 (x : M) (hx : x ∈ R.carrier) :
      x ∈ a5E ↔ f (R.dD x).1 < (R.dD x).2 := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [R.aon z (bW1 hz).2] using hz.1
    · intro hlt
      have hd := (R.aa3 x hx).2.2
      rw [heR] at hd
      exact ⟨R.dD x, ⟨hlt, hd⟩, R.an7 hx⟩
  have kxK (x : M) (hx : x ∈ a5E) : T < F x := by
    apply aeB.isPreconnected.lt_of_ne (hFc.mono (rTx.trans hRW)) ?_ ?_ hx
    · intro z hz heq
      have hzR := rTx hz
      have he := (ayt z hzR).mp ((oW z hzR).mp heq)
      exact ((bL4 z hzR).mp hz).ne he.symm
    · refine ⟨R.center, (bL4 _ hcR.1).mpr ?_, ?_⟩
      · rw [hcR.2]
        have h := (nrt (R.dD R.center).1).2
        linarith only [h, hL]
      · rw [djD]
        dsimp only [T]
        linarith only [hL]
  let q0 := (B.dD B.center).1
  let x0 := B.cO (q0, 5 * L / 8)
  have hr0 : 5 * L / 8 ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
    rw [heB]
    change -L < 5 * L / 8 ∧ 5 * L / 8 < L
    constructor <;> linarith only [hL]
  have rTy : x0 ∈ B.carrier := B.acj ⟨mem_univ _, hr0⟩
  have rTz : (B.dD x0).2 = 5 * L / 8 :=
    congrArg Prod.snd (B.aon (q0, 5 * L / 8) hr0)
  have d09 : x0 ∈ R.carrier := aiw.1
    ⟨rTy, by rw [rTz]; constructor <;> linarith only [hL]⟩
  have nru : F x0 < T := by
    rw [aL7 x0 rTy, rTz]
    dsimp only [T]
    linarith only [hL]
  have i6V : x0 ∈ a23 := by
    apply (bL3 x0 d09).mpr
    by_contra h
    rcases eq_or_lt_of_le (le_of_not_gt h) with heq | hgt
    · exact nru.ne ((oW x0 d09).mpr ((ayt x0 d09).mpr heq.symm))
    · exact (not_lt_of_gt nru) (kxK x0 ((bL4 x0 d09).mpr hgt))
  have nrv (x : M) (hx : x ∈ a23) : F x < T := by
    apply aec.isPreconnected.gt_of_ne (hFc.mono (rTw.trans hRW)) ?_ ?_ hx
    · intro z hz heq
      have hzR := rTw hz
      exact ((bL3 z hzR).mp hz).ne ((ayt z hzR).mp ((oW z hzR).mp heq))
    · exact ⟨x0, i6V, nru⟩
  let K := B.cO '' (univ ×ˢ Icc (-L / 5) T)
  have aB9 : IsClosed K :=
    (B.aOz (by rw [heB]; change -L < -L / 5; linarith only [hL])
      hT.2).isClosed
  have hKsub : K ⊆ B.carrier := by
    rintro x ⟨z, hz, rfl⟩
    apply B.acj
    refine ⟨mem_univ _, ?_, hz.2.2.trans_lt hT.2⟩
    rw [heB]
    change -L < z.2
    linarith only [hz.2.1, hL]
  have adiv : R.region (-L) (-L / 2) ⊆ K := by
    intro x hx
    have es8 : x ∈ a23 := (bL3 x hx.1).mpr (by
      have h := (nrt (R.dD x).1).1
      linarith only [h, hx.2.2, hL])
    have nW := daA x hx.1
    have tW := nrv x es8
    have hxB : x ∈ B.carrier := by
      by_contra hout
      rcases bu5 x (hRW hx.1) hout with h | h <;>
        dsimp only [T] at tW <;> linarith only [nW, tW, h, hL]
    rw [aL7 x hxB] at nW tW
    exact ⟨B.dD x, ⟨mem_univ _, nW.le, tW.le⟩,
      B.an7 hxB⟩
  have g1n : closure (R.region (-L) (-L / 2)) ⊆ B.carrier :=
    (closure_minimal adiv aB9).trans hKsub
  have dvP : B0 ≤ L / 1000 := by
    have h := (le_div_iff₀ hden).mp i6Y
    have he : B0 * epsilon ≤ 1 / 1000 := by nlinarith only [h, aqp]
    calc
      B0 ≤ (1 / 1000) / epsilon := (le_div_iff₀ aqp).mpr he
      _ = L / 1000 := by dsimp only [L]; ring
  have csM : (99 : ℝ) / 100 ≤ Real.sqrt (1 - epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [eET])
  have cZW : Real.sqrt (1 + epsilon) ≤ (101 : ℝ) / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [eET]⟩
  have hratio := (jg B R (by rw [heB]; exact hes)
    (by rw [heR]; exact hes) hinter).2
  have b5Z : (99 : ℝ) / 100 * B.scale ≤ R.scale := by
    apply (le_div_iff₀ B.iO).mp
    linarith only [(abs_lt.mp hratio).1]
  have c9h : (9801 : ℝ) / 10000 * B.scale ≤ R.scale * Real.sqrt (1 - epsilon) := by
    calc
      _ = ((99 / 100 : ℝ) * B.scale) * (99 / 100) := by ring
      _ ≤ _ := mul_le_mul b5Z csM (by norm_num) R.iO.le
  have dRp (x : M) (hx : x ∈ R.carrier) :
      ENNReal.ofReal ((9801 : ℝ) / 10000 * B.scale * |(R.dD x).2|) ≤
        g.edist x R.center := by
    have hdiff : R.aDE x - R.aDE R.center =
        -|(R.dD x).2| := by
      simp only [d9.aDE, if_pos hx, if_pos hcR.1, hcR.2, abs_zero, sub_zero]
      ring
    have hd := R.ctK x R.center
    rw [hdiff, abs_neg, abs_abs, heR] at hd
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right c9h (abs_nonneg _))).trans hd
  have lmZ (x : M) (hx : x ∈ B.carrier) (tW : T < (B.dD x).2) :
      g.edist x R.center ≤ ENNReal.ofReal ((25351 : ℝ) / 100000 * B.scale * L) := by
    have hu := B.dRq hx kxI nrr
    rw [heB] at hu
    apply hu.trans (ENNReal.ofReal_le_ofReal ?_)
    change B.scale * Real.sqrt (1 + epsilon) *
      (L - (B.dD x).2 + B0) ≤ _
    calc
      _ ≤ B.scale * Real.sqrt (1 + epsilon) * (L / 4 + B0) :=
        mul_le_mul_of_nonneg_left (by dsimp only [T] at tW; linarith only [tW])
          (mul_nonneg B.iO.le (Real.sqrt_nonneg _))
      _ ≤ B.scale * (101 / 100) * (L / 4 + B0) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cZW B.iO.le)
          (by positivity)
      _ ≤ B.scale * (101 / 100) * (L / 4 + L / 1000) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl dvP) (by positivity)
      _ = _ := by ring
  have adq : B.carrier ∩ R.carrier ⊆
      B.region (-L / 2) L ∩ R.region (-L) (L / 2) := by
    intro x hx
    have aFd : -L / 2 < (B.dD x).2 := by
      have h := daA x hx.2
      rw [aL7 x hx.1] at h
      linarith only [h, hL]
    have hNew : (R.dD x).2 < L / 2 := by
      by_contra hn
      have ju := le_of_not_gt hn
      have dbe : x ∈ a5E := (bL4 x hx.2).mpr (by
        have h := (nrt (R.dD x).1).2
        linarith only [h, ju, hL])
      have tW := kxK x dbe
      rw [aL7 x hx.1] at tW
      have hu := lmZ x hx.1 tW
      have o8 : L / 2 ≤ |(R.dD x).2| := ju.trans (le_abs_self _)
      have hd : ENNReal.ofReal ((49005 : ℝ) / 100000 * B.scale * L) ≤
          g.edist x R.center := by
        apply (ENNReal.ofReal_le_ofReal ?_).trans (dRp x hx.2)
        calc
          _ = ((9801 : ℝ) / 10000 * B.scale) * (L / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left o8 (by positivity)
      have hstrict : ENNReal.ofReal ((25351 : ℝ) / 100000 * B.scale * L) <
          ENNReal.ofReal ((49005 : ℝ) / 100000 * B.scale * L) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        nlinarith only [mul_pos B.iO hL]
      exact (not_le_of_gt hstrict) (hd.trans hu)
    exact ⟨⟨hx.1, aFd, by simpa only [heB] using
      (B.aa3               x hx.1).2.2⟩,
      ⟨hx.2, by simpa only [heR] using (R.aa3 x hx.2).2.1, hNew⟩⟩
  have akf {i : ℤ} (hi : i ∈ C.shape.active) : (C.b9 i).center ≠ R.center := by
    intro heq
    apply hyR
    apply hNU i hi
    rw [← heq]
    exact (C.b9 i).abQ (C.b9 i).aay
  let V := Function.update C.b9 (b + 1) R
  have bhp : V (b + 1) = R := Function.update_self _ _ _
  have aC6 {i : ℤ} (hi : i ∈ C.shape.active) : V i = C.b9 i := by
    have gx6 := ((aaD i).mp hi).2
    exact Function.update_of_ne (by omega : i ≠ b + 1) R C.b9
  have hold {i : ℤ} (hi : i ∈ Icc a (b + 1)) (hne : i ≠ b + 1) :
      i ∈ C.shape.active := (aaD i).mpr ⟨hi.1, by have h := hi.2; omega⟩
  have ctN {i : ℤ} (hi : i ∈ Icc a (b + 1)) (hi1 : i + 1 ∈ Icc a (b + 1))
      (hne : i ≠ b) : i ∈ C.shape.active ∧ i + 1 ∈ C.shape.active := by
    rcases hi with ⟨hia, hib⟩
    rcases hi1 with ⟨gx7, jCc⟩
    exact ⟨(aaD i).mpr ⟨hia, by omega⟩,
      (aaD (i + 1)).mpr ⟨gx7, by omega⟩⟩
  let D : aaz g epsilon := {
    shape := .finite a (b + 1)
    b9 := V
    axq := C.axq
    selected := by
      intro i hi
      change i ∈ Icc a (b + 1) at hi
      by_cases hin : i = b + 1
      · subst i
        exact ⟨N', hsource, bhp ▸ aeG⟩
      · have hio := hold hi hin
        simpa only [aC6 hio] using C.selected i hio
    aBj := ⟨a, le_rfl, by omega⟩
    aaX := by
      intro i hi
      change i ∈ Icc a (b + 1) at hi
      by_cases hin : i = b + 1
      · subst i
        rw [bhp]
        exact heR
      · rw [aC6 (hold hi hin)]
        exact C.aaX i (hold hi hin)
    boJ := by
      intro i hi j hj hij
      change i ∈ Icc a (b + 1) at hi
      change j ∈ Icc a (b + 1) at hj
      by_cases hin : i = b + 1
      · subst i
        have hjo := hold hj (Ne.symm hij)
        rw [bhp, aC6 hjo]
        exact (akf hjo).symm
      · have hio := hold hi hin
        by_cases hjn : j = b + 1
        · subst j
          rw [aC6 hio, bhp]
          exact akf hio
        · have hjo := hold hj hjn
          rw [aC6 hio, aC6 hjo]
          exact C.boJ hio hjo hij
    aX5 := by
      intro i hi hi1
      change i ∈ Icc a (b + 1) at hi
      change i + 1 ∈ Icc a (b + 1) at hi1
      by_cases hib : i = b
      · subst i
        rw [aC6 hb, bhp]
        exact hinter
      · obtain ⟨hio, aOy⟩ := ctN hi hi1 hib
        rw [aC6 hio, aC6 aOy]
        exact C.aX5 i hio aOy
    aBY := by
      intro i hi hi1
      change i ∈ Icc a (b + 1) at hi
      change i + 1 ∈ Icc a (b + 1) at hi1
      by_cases hib : i = b
      · subst i
        rw [aC6 hb, bhp]
        exact ⟨aiw.1, fun _ hx => g1n (subset_closure hx)⟩
      · obtain ⟨hio, aOy⟩ := ctN hi hi1 hib
        rw [aC6 hio, aC6 aOy]
        exact C.aBY i hio aOy
    aGi := by
      intro i hi hi1
      change i ∈ Icc a (b + 1) at hi
      change i + 1 ∈ Icc a (b + 1) at hi1
      by_cases hib : i = b
      · subst i
        rw [aC6 hb, bhp]
        exact adq
      · obtain ⟨hio, aOy⟩ := ctN hi hi1 hib
        rw [aC6 hio, aC6 aOy]
        exact C.aGi i hio aOy
    bcp := by
      intro i hi j hj hij
      change i ∈ Icc a (b + 1) at hi
      change j ∈ Icc a (b + 1) at hj
      have hio : i ∈ C.shape.active := by
        apply (aaD i).mpr
        rcases hi with ⟨hia, hib⟩
        rcases hj with ⟨hja, hjb⟩
        exact ⟨hia, by omega⟩
      by_cases hjn : j = b + 1
      · subst j
        refine ⟨-L / 2, ⟨by linarith only [hL], by linarith only [hL]⟩, ?_⟩
        rw [bhp, aC6 hio]
        exact fOl i hio
      · have hjo := hold hj hjn
        simpa only [aC6 hio, aC6 hjo] using
          C.bcp i hio j hjo hij
    bkI := by
      intro i hi hi1
      change i ∈ Icc a (b + 1) at hi
      change i + 1 ∈ Icc a (b + 1) at hi1
      by_cases hib : i = b
      · subst i
        rw [aC6 hb, bhp]
        exact aiw.2
      · obtain ⟨hio, aOy⟩ := ctN hi hi1 hib
        rw [aC6 hio, aC6 aOy]
        exact C.bkI i hio aOy }
  exact Or.inl ⟨R, D, atG, aeG, rfl, rfl, rfl, kxH, g1n⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
open Classical in
theorem i5o :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) {a0 b0 : ℤ},
      C.shape = ae6.finite a0 b0 → epsilon ≤ oB →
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
        connectedComponentIn (U \ S i t)
          ((C.b9 i).cO (q0 i, (t - L) / 2))
      let bmJ : ℤ → ℝ → Set M := fun i t =>
        connectedComponentIn (U \ S i t)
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
  obtain ⟨oB, aqp, cgi, bIQ⟩ :=
    adhu.{u}
  refine ⟨oB, aqp, cgi, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a0 b0 hshape hepsilon k hk
  let L : ℝ := epsilon⁻¹
  let a : ℝ := 23 * L / 32
  let b : ℝ := 25 * L / 32
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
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
  obtain ⟨e, F, B, lmH⟩ := bIQ C hshape hepsilon k hk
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
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
theorem axp.rS5 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      H.X = Set.univ →
      ∀ (C : aaz g H.epsilon),
      ∀ a b : ℤ, C.shape = ae6.finite a b →
        let L := H.epsilon⁻¹
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        let q0 := ((C.b9 a).dD (C.b9 a).center).1
        ∀ (R : d9 g), R.epsilon = H.epsilon →
          R.center ∈ closure ((C.b9 b).region 0 L) →
          R.center ∉ U →
          (∀ c ∈ Set.Ioo (-L) 0,
            ¬ Disjoint R.carrier ((C.b9 a).region (-L) c)) →
          ∃ (P Q : d9 g) (lo : ℤ → ℝ) (rlo rhi : ℝ),
            P ∈ H.vP ∧ (Q = P ∨ Q = P.reverse) ∧
            Q.epsilon = H.epsilon ∧
            Q.center = (C.b9 a).cO (q0, -(17 * L / 20)) ∧
            (∀ i ∈ C.shape.active, -L < lo i ∧ lo i ≤ -L / 2) ∧
            lo a = -L / 2 ∧
            -L < rlo ∧ rlo ≤ rhi ∧ rhi < L ∧
            (U ∪ R.carrier) ∪ Q.carrier =
              ((⋃ i ∈ C.shape.active,
                (C.b9 i).cO ''
                  (Set.univ ×ˢ Set.Icc (lo i) (3 * L / 4))) ∪
                R.cO '' (Set.univ ×ˢ Set.Icc rlo rhi)) ∪
                Q.cO ''
                  (Set.univ ×ˢ Set.Icc (-L / 2) (19 * L / 20)) := by
  obtain ⟨ej, hjp, gfO, hj⟩ :=
    aaz.gfP.{u}
  obtain ⟨ek, hkp, _, hk⟩ := aaz.kwo.{u}
  obtain ⟨eg, hgp, _, hg⟩ := d9.gxT.{u}
  obtain ⟨el, hlp, _, cNg⟩ := d9.e55.{u}
  obtain ⟨ev, hvp, _, d04⟩ := d9.i5l.{u}
  obtain ⟨ep, hpp, _, cxx⟩ := d9.gfQ.{u}
  obtain ⟨es, hsp, _, jg⟩ :=
    d9.b1i.{u} (α := (1 / 1000 : ℝ)) (by norm_num)
  obtain ⟨eo, hop, _, aAg⟩ :=
    d9.e56.{u} (η := (1 / 1000 : ℝ))
      (by constructor <;> norm_num)
  obtain ⟨eh, hhp, _, aPC⟩ :=
    d9.nq9.{u}
      (α := (1 : ℝ)) (by norm_num)
  let B0 : ℝ := Real.sqrt 2 * (Real.pi + 1)
  have hB0 : 0 < B0 := by dsimp only [B0]; positivity
  refine ⟨min ej (min ek (min eg (min el (min ev (min ep (min es
    (min eo (min eh (min (1 / 10000) (1 / (10000 * (B0 + Real.pi + 1)))))))))))),
    by positivity, (min_le_left _ _).trans gfO, ?_⟩
  intro M _ _ _ _ _ _ g H hepsilon oL C a b hshape
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  rcases le_min_iff.mp hepsilon with ⟨hej, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hek, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨heg, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hel, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hev, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hep, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hes, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨heo, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨heh, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨aZV, c6k⟩
  let L : ℝ := H.epsilon⁻¹
  let N := C.b9 a
  let B := C.b9 b
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let q0 := (N.dD N.center).1
  let height (A : d9 g) (x : M) : ℝ := (A.dD x).2
  let cross (A D : d9 g) (x : M) : ℝ := D.scale *
    mvfderiv (𝓡 3) (fun y => (D.dD y).2) x (A.aMA x)
  let slab (A : d9 g) (c d : ℝ) : Set M :=
    A.cO '' (univ ×ˢ Icc c d)
  let F : M → ℝ := fun x => if x ∈ N.carrier then height N x else L
  dsimp only
  intro R heR hy hout aqe
  have hL : 0 < L := inv_pos.mpr H.epsilon_pos
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha : a ∈ C.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb : b ∈ C.shape.active := (aaD b).mpr ⟨hab, le_rfl⟩
  have heN : N.epsilon = H.epsilon := C.aaX a ha
  have heB : B.epsilon = H.epsilon := C.aaX b hb
  have small (A : d9 g) (heA : A.epsilon = H.epsilon)
      {e : ℝ} (h : H.epsilon ≤ e) : A.epsilon ≤ e := by rw [heA]; exact h
  have dom (A : d9 g) (heA : A.epsilon = H.epsilon)
      {q : aZ} {s : ℝ} (hs : s ∈ Ioo (-L) L) : (q, s) ∈ A.acG :=
    ⟨mem_univ _, by simpa only [heA] using hs⟩
  have interval (A : d9 g) (heA : A.epsilon = H.epsilon)
      {s : ℝ} (hs : s ∈ Ioo (-L) L) : s ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ := by
    simpa only [heA] using hs
  have coord (A : d9 g) (heA : A.epsilon = H.epsilon)
      {x : M} (hx : x ∈ A.carrier) : height A x ∈ Ioo (-L) L := by
    simpa only [heA] using (A.aa3 x hx).2
  have b8m (A : d9 g) {x : M} (hx : x ∈ A.carrier)
      {c d : ℝ} (hs : height A x ∈ Icc c d) : x ∈ slab A c d :=
    ⟨A.dD x, ⟨mem_univ _, hs⟩, A.an7 hx⟩
  have d05 (A : d9 g) (heA : A.epsilon = H.epsilon)
      {c d : ℝ} (hc : -L < c) (hd : d < L) : slab A c d ⊆ A.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact A.acj (dom A heA ⟨hc.trans_le hz.2.1, hz.2.2.trans_lt hd⟩)
  have aed : (B0 + Real.pi + 1) * H.epsilon ≤ 1 / 10000 := by
    have h := (le_div_iff₀ (by positivity : 0 < 10000 * (B0 + Real.pi + 1))).mp c6k
    nlinarith only [h]
  have bvc : B0 ≤ L / 10000 ∧ Real.pi ≤ L / 10000 := by
    have h := (le_div_iff₀ H.epsilon_pos).mpr aed
    have heq : (1 / 10000 : ℝ) / H.epsilon = L / 10000 := by dsimp only [L]; ring
    rw [heq] at h
    constructor <;> linarith only [h, hB0, Real.pi_pos]
  have cNh (A D : d9 g) (heA : A.epsilon = H.epsilon)
      (heD : D.epsilon = H.epsilon) (x : M) (hxA : x ∈ A.carrier) (hxD : x ∈ D.carrier) :
      ∃ sigma : ℝ, (sigma = 1 ∨ sigma = -1) ∧ 0 < sigma * cross A D x := by
    obtain ⟨sigma, oO, hc⟩ := aAg A D (small A heA heo) (small D heD heo)
      {A.dD x} isPreconnected_singleton (by
        intro z hz
        rw [mem_singleton_iff.mp hz]
        refine ⟨A.aa3 x hxA, ?_⟩
        change A.cO (A.dD x) ∈ D.carrier
        rw [A.an7 hxA]
        exact hxD)
    have h := hc (A.dD x) (mem_singleton _)
    rw [A.an7 hxA] at h
    change |1 - sigma * D.scale * _| < (1 / 1000 : ℝ) at h
    have hh : |1 - sigma * cross A D x| < (1 / 1000 : ℝ) := by
      simpa only [cross, mul_assoc] using h
    exact ⟨sigma, oO, by linarith only [hL, (abs_lt.mp hh).2]⟩
  have ggj {sigma v : ℝ} (oO : sigma = 1 ∨ sigma = -1)
      (hv : 0 < v) (hsv : 0 < sigma * v) : sigma = 1 := by
    rcases oO with rfl | rfl
    · rfl
    · norm_num at hsv
      linarith only [hv, hsv]
  have c6l (A D : d9 g) (heA : A.epsilon = H.epsilon)
      (heD : D.epsilon = H.epsilon) (p : aZ) (s : ℝ)
      (hs : s ∈ Ioo (-L) L) (hx : A.cO (p, s) ∈ D.carrier)
      (hh : |height D (A.cO (p, s))| ≤ (99 / 100 : ℝ) * L)
      (hp : 0 < cross A D (A.cO (p, s))) :
      ∀ q : aZ, A.cO (q, s) ∈ D.carrier ∧
        |height D (A.cO (q, s)) - height D (A.cO (p, s))| ≤
          Real.pi ∧ 0 < cross A D (A.cO (q, s)) := by
    obtain ⟨hm, ho, sigma, oO, hc⟩ := d04 A D (small A heA hev)
      (heD.trans heA.symm) p s (interval A heA hs) hx (by simpa only [heD] using hh)
    have hsig : sigma = 1 := ggj oO hp (hc p).2
    subst sigma
    exact fun q => ⟨hm q, ho p q, by simpa only [one_mul] using (hc q).2⟩
  let line (A D : d9 g) (heA : A.epsilon = H.epsilon)
      (heD : D.epsilon = H.epsilon) := cNg A D (small A heA hel) (heD.trans heA.symm)
  have hBU : B.carrier ⊆ U := fun _ hx => mem_iUnion₂.mpr ⟨b, hb, hx⟩
  obtain ⟨Rh, f, hRh, _, avs, hf0, nrb⟩ := hg B R (small B heB heg)
    (heR.trans heB.symm) (by simpa only [heB] using hy) (fun hx => hout (hBU hx))
  have amY : Rh.epsilon = H.epsilon := by rcases hRh with rfl | rfl <;> exact heR
  have gfR : Rh.carrier = R.carrier := by rcases hRh with rfl | rfl <;> rfl
  have c6m : Rh.center = R.center := by rcases hRh with rfl | rfl <;> rfl
  have hf (q : aZ) : -(3 * L / 10) < f q ∧ f q < -(L / 5) := by
    simpa only [heB] using hf0 q
  have r7 : range (fun q => B.cO (q, 3 * L / 4)) =
      range (fun q => Rh.cO (q, f q)) := by simpa only [heB] using nrb
  have hJ := hj C hej a b hshape Rh amY (by rw [c6m]; exact hy)
    (by rw [c6m]; exact hout) f hf r7
  change (∀ q, 7 * L / 10 < F (B.cO (q, 3 * L / 4))) ∧
    (∀ q s, -L < s → s ≤ -(L / 20) →
      Rh.cO (q, s) ∈ U ∧ -(L / 5) < F (Rh.cO (q, s))) at hJ
  have e57 (q : aZ) : 7 * L / 10 < F (Rh.cO (q, f q)) := by
    have hm : Rh.cO (q, f q) ∈ range (fun p => B.cO (p, 3 * L / 4)) := by
      rw [r7]
      exact mem_range_self q
    obtain ⟨p, hp⟩ := hm
    rw [← hp]
    exact hJ.1 p
  obtain ⟨lo, hlo, c6n, _, hcover⟩ := hk C hek a b hshape
  let K : Set M := ⋃ i ∈ C.shape.active, slab (C.b9 i) (lo i) (3 * L / 4)
  change U = (K ∪ N.region (-L) (lo a)) ∪ B.region (3 * L / 4) L at hcover
  rw [c6n] at hcover
  have hKsub : K ⊆ U := by intro x hx; rw [hcover]; exact Or.inl (Or.inl hx)
  obtain ⟨w, hwR, hwN, hu0, hu1⟩ := Set.not_disjoint_iff.mp
    (aqe (-(199 * L / 200))
      ⟨by linarith only [hL], by linarith only [hL]⟩)
  change w ∈ N.carrier at hwN
  have bNR : w ∈ Rh.carrier := gfR.symm ▸ hwR
  let r0 := height Rh w
  let qr := (Rh.dD w).1
  let u := height N w
  change -L < u at hu0
  change u < -(199 * L / 200) at hu1
  have hRw : Rh.cO (qr, r0) = w := Rh.an7 bNR
  have hr0 : r0 ∈ Ioo (-(L / 20)) L := by
    refine ⟨?_, (coord Rh amY bNR).2⟩
    by_contra hnot
    have hh := (hJ.2 qr r0 (coord Rh amY bNR).1 (le_of_not_gt hnot)).2
    rw [hRw] at hh
    simp only [F, if_pos hwN] at hh
    linarith only [hh, hu1, hL]
  have gfS : 0 < cross Rh N w := by
    obtain ⟨sigma, oO, hs⟩ := cNh Rh N amY heN w bNR hwN
    rcases oO with rfl | rfl
    · simpa only [one_mul] using hs
    · have nrc : f qr ≤ r0 := by linarith only [(hf qr).2, hr0.1, hL]
      have ht0 := coord Rh amY bNR
      have w8 := line Rh N amY heN qr r0 (f qr) (-1) u (8 * L / 25)
        (interval Rh amY ht0) (avs qr) (Or.inr rfl) (by rw [hRw]; exact hwN)
        (by
          change 0 < (-1 : ℝ) * cross Rh N (Rh.cO (qr, r0))
          rw [hRw]
          exact hs) (by rw [heN]; exact hu0)
        (by rw [heN]; change _ < L; linarith only [hL]) (by
          intro t ht
          rw [uIcc_of_ge nrc] at ht
          rw [hRw]
          change u ≤ u + (-1) * (t - r0) - (1 / 100 : ℝ) * |t - r0| ∧
            u + (-1) * (t - r0) + (1 / 100 : ℝ) * |t - r0| ≤ 8 * L / 25
          rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
          constructor <;> nlinarith only [(hf qr).1, hr0.2, ht.1, ht.2, hu1, hL])
      have j6 := w8 (f qr) right_mem_uIcc
      have hh := e57 qr
      simp only [F, if_pos j6.1] at hh
      linarith only [hh, j6.2.1.2, hL]
  let z := N.cO (q0, -(17 * L / 20))
  have hz0 : -(17 * L / 20) ∈ Ioo (-L) L :=
    ⟨by linarith only [hL], by linarith only [hL]⟩
  have hzN : z ∈ N.carrier := N.acj (dom N heN hz0)
  obtain ⟨P, hP, cP5⟩ := H.bCK z (by rw [oL]; exact mem_univ _)
  have heP : P.epsilon = H.epsilon := H.aR8 P hP
  have hzP : z ∈ P.carrier := cP5 ▸ P.abQ P.aay
  obtain ⟨sigma, oO, hsig⟩ := cNh N P heN heP z hzN hzP
  obtain ⟨Q, hQP, heQ, bTi, fzE⟩ :
      ∃ Q : d9 g, (Q = P ∨ Q = P.reverse) ∧ Q.epsilon = H.epsilon ∧
        Q.center = z ∧ 0 < cross N Q z := by
    rcases oO with rfl | rfl
    · exact ⟨P, Or.inl rfl, heP, cP5, by simpa only [one_mul] using hsig⟩
    · refine ⟨P.reverse, Or.inr rfl, heP, cP5, ?_⟩
      have hneg : cross N P.reverse z = -(cross N P z) := by
        change P.scale * mvfderiv (𝓡 3) (fun y => -(P.dD y).2) z
          (N.aMA z) = _
        rw [mvfderiv_fun_neg]
        simp only [neg_apply, mul_neg, cross]
      rw [hneg]
      simpa only [neg_one_mul] using hsig
  have hzQ : z ∈ Q.carrier := bTi ▸ Q.abQ Q.aay
  have hQ0 : height Q z = 0 := by
    rw [← bTi]
    exact ((Q.aDr _).mp Q.aay).2
  have hNz : height N z = -(17 * L / 20) :=
    congrArg Prod.snd (N.aon (q0, -(17 * L / 20)) (interval N heN hz0))
  have aiz (t : ℝ) (ht : t ∈ Ioo (-L) (-(2 * L / 5))) :
      ∀ q : aZ, N.cO (q, t) ∈ Q.carrier ∧
        0 < cross N Q (N.cO (q, t)) ∧
        |height Q (N.cO (q, t)) - (t + 17 * L / 20)| ≤
          (1 / 100 : ℝ) * |t + 17 * L / 20| + Real.pi := by
    have htL : t ∈ Ioo (-L) L := ⟨ht.1, by linarith only [hL, ht.2]⟩
    have hbase := line N Q heN heQ q0 (-(17 * L / 20)) t 1 (-L / 2) (L / 2)
      (interval N heN hz0) (interval N heN htL) (Or.inl rfl) hzQ
      (by simpa only [cross, one_mul] using fzE)
      (by rw [heQ]; change -L < -L / 2; linarith only [hL])
      (by rw [heQ]; change L / 2 < L; linarith only [hL]) (by
        intro r hr
        have hrange : -L < r ∧ r < -(2 * L / 5) := by
          rcases le_total (-(17 * L / 20)) t with hst | hts
          · rw [uIcc_of_le hst] at hr
            constructor <;> linarith only [hL, hr.1, hr.2, ht.2]
          · rw [uIcc_of_ge hts] at hr
            constructor <;> linarith only [hL, hr.1, hr.2, ht.1]
        change -L / 2 ≤ height Q z + 1 * (r - -(17 * L / 20)) - _ ∧
          height Q z + 1 * (r - -(17 * L / 20)) + _ ≤ L / 2
        rw [hQ0]
        by_cases hnonneg : 0 ≤ r - -(17 * L / 20)
        · rw [abs_of_nonneg hnonneg]
          constructor <;> linarith only [hL, hrange.1, hrange.2]
        · rw [abs_of_neg (lt_of_not_ge hnonneg)]
          constructor <;> linarith only [hL, hrange.1, hrange.2])
    have hb := hbase t right_mem_uIcc
    have habs : |height Q (N.cO (q0, t))| ≤ (99 / 100 : ℝ) * L := by
      apply abs_le.mpr
      constructor <;> linarith only [hL, hb.2.1.1, hb.2.1.2]
    have hs := c6l N Q heN heQ q0 t htL hb.1 habs
      (by simpa only [one_mul] using hb.2.2.2)
    have zL : |height Q (N.cO (q0, t)) - (t + 17 * L / 20)| ≤
        (1 / 100 : ℝ) * |t + 17 * L / 20| := by
      have h := hb.2.2.1
      change |height Q (N.cO (q0, t)) - height Q z -
        1 * (t - -(17 * L / 20))| ≤ _ at h
      simpa only [hQ0, sub_zero, one_mul, sub_neg_eq_add] using h
    intro q
    have aE5 : |height Q (N.cO (q, t)) -
        height Q (N.cO (q0, t))| ≤ Real.pi := by
      simpa only [one_mul] using d9.nrd
        (N.nre Q (interval N heN htL) (fun p => (hs p).1))
        (α := (1 : ℝ)) (by norm_num) (fun p v =>
          aPC               N Q (small N heN heh) (small Q heQ heh)
            (p, t) (dom N heN htL) (hs p).1 v) q0 q
    refine ⟨(hs q).1, (hs q).2.2, ?_⟩
    exact (abs_sub_le (height Q (N.cO (q, t)))
      (height Q (N.cO (q0, t))) (t + 17 * L / 20)).trans
        (by linarith only [aE5, zL])
  have cIU : N.region (-L) (-L / 2) ⊆ slab Q (-L / 2) (19 * L / 20) := by
    intro x hx
    have hc := aiz (height N x) ⟨hx.2.1, by linarith only [hL, hx.2.2]⟩
      (N.dD x).1
    rw [N.an7 hx.1] at hc
    have ht : |height N x + 17 * L / 20| ≤ 7 * L / 20 := by
      apply abs_le.mpr
      constructor <;> linarith only [hL, hx.2.1, hx.2.2]
    apply b8m Q hc.1
    have he := abs_le.mp hc.2.2
    constructor <;> nlinarith only [hL, he.1, he.2, ht, bvc.2, hx.2.1, hx.2.2]
  have cXm := aiz u ⟨hu0, by linarith only [hL, hu1]⟩ (N.dD w).1
  rw [N.an7 hwN] at cXm
  have hwQ : w ∈ Q.carrier := cXm.1
  let t0 := height Q w
  have ht0 : -(4 * L / 25) < t0 ∧ t0 < -(7 * L / 50) := by
    have ht : |u + 17 * L / 20| ≤ 3 * L / 20 := by
      apply abs_le.mpr
      constructor <;> linarith only [hu0, hu1, hL]
    have he := abs_le.mp cXm.2.2
    constructor <;> nlinarith only [hL, he.1, he.2, ht, hu0, hu1, bvc.2]
  have ajv := cxx Rh N Q (small Rh amY hep) (small N heN hep)
    (small Q heQ hep) w bNR hwN hwQ gfS cXm.2.1
  have nrf := (cxx N N Q (small N heN hep) (small N heN hep)
    (small Q heQ hep) z hzN hzN hzQ
    (by simpa only [N.ePq hzN] using
      (zero_lt_one : (0 : ℝ) < 1)) fzE).2
  let qz := (Q.dD z).1
  have hQz : Q.cO (qz, 0) = z := by
    change Q.cO ((Q.dD z).1, 0) = z
    rw [← hQ0]
    exact Q.an7 hzQ
  have agO := c6l Q N heQ heN qz 0 ⟨by linarith only [hL], hL⟩
    (by rw [hQz]; exact hzN)
    (by
      rw [hQz, hNz, abs_neg, abs_of_pos (by positivity : 0 < 17 * L / 20)]
      linarith only [hL])
    (by rw [hQz]; exact nrf)
  have eAq (q : aZ) :
      -(43 * L / 50) < height N (Q.cO (q, 0)) ∧
        height N (Q.cO (q, 0)) < -(21 * L / 25) := by
    have hh := (agO q).2.1
    rw [hQz, hNz] at hh
    constructor <;> linarith only [hL, (abs_le.mp hh).1, (abs_le.mp hh).2, bvc.2]
  have a3W : Q.region (L / 2) L ⊆ K := by
    intro x hx
    let q := (Q.dD x).1
    let s := height Q x
    have hmap : Q.cO (q, s) = x := Q.an7 hx.1
    have w8 := line Q N heQ heN q 0 s 1 (-(43 * L / 50)) (9 * L / 50)
      (interval Q heQ ⟨by linarith only [hL], hL⟩) (interval Q heQ (coord Q heQ hx.1))
      (Or.inl rfl) (agO q).1 (by simpa only [one_mul] using (agO q).2.2)
      (by rw [heN]; change -L < _; linarith only [hL])
      (by rw [heN]; change _ < L; linarith only [hL]) (by
        intro r hr
        rw [uIcc_of_le (by linarith only [hL, hx.2.1] : 0 ≤ s)] at hr
        rw [sub_zero, one_mul, abs_of_nonneg hr.1]
        constructor <;> linarith only [hL, (eAq q).1,
          (eAq q).2, hr.1, hr.2, hx.2.2])
    have hh := w8 s right_mem_uIcc
    rw [hmap] at hh
    have zL := abs_le.mp hh.2.2.1
    have hs : height N x ∈ Icc (-L / 2) (3 * L / 4) := by
      have habs : |s - 0| = s := by
        rw [sub_zero, abs_of_pos (by linarith only [hL, hx.2.1] : 0 < s)]
      rw [habs] at zL
      constructor <;> linarith only [hL, zL.1, zL.2, (eAq q).1, hx.2.1, hh.2.1.2]
    apply mem_iUnion₂.mpr
    refine ⟨a, ha, ?_⟩
    rw [c6n]
    exact b8m N hh.1 hs
  have ddM := c6l Rh Q amY heQ qr r0 (coord Rh amY bNR)
    (by rw [hRw]; exact hwQ)
    (by rw [hRw]; apply abs_le.mpr; constructor <;> linarith only [hL, ht0.1, ht0.2])
    (by rw [hRw]; exact ajv.1)
  have rS6 (q : aZ) :
      -(17 * L / 100) < height Q (Rh.cO (q, r0)) ∧
        height Q (Rh.cO (q, r0)) < -(13 * L / 100) := by
    have hh := (ddM q).2.1
    rw [hRw] at hh
    constructor <;> linarith only [hL, (abs_le.mp hh).1, (abs_le.mp hh).2, ht0.1, ht0.2, bvc.2]
  have aja (x : M) (hx : x ∈ Rh.carrier) (hxs : r0 ≤ height Rh x) :
      x ∈ slab Q (-L / 2) (19 * L / 20) := by
    let q := (Rh.dD x).1
    let s := height Rh x
    have hmap : Rh.cO (q, s) = x := Rh.an7 hx
    have w8 := line Rh Q amY heQ q r0 s 1 (-(9 * L / 50)) (19 * L / 20)
      (interval Rh amY (coord Rh amY bNR)) (interval Rh amY (coord Rh amY hx))
      (Or.inl rfl) (ddM q).1 (by simpa only [one_mul] using (ddM q).2.2)
      (by rw [heQ]; change -L < _; linarith only [hL])
      (by rw [heQ]; change _ < L; linarith only [hL]) (by
        intro r hr
        rw [uIcc_of_le hxs] at hr
        rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hr.1)]
        constructor <;> linarith only [hL, (rS6 q).1, (rS6 q).2,
          hr.1, hr.2, hr0.1, (coord Rh amY hx).2])
    have hh := w8 s right_mem_uIcc
    rw [hmap] at hh
    exact b8m Q hh.1 ⟨by linarith only [hL, hh.2.1.1], hh.2.1.2⟩
  let qw := (Q.dD w).1
  have hQw : Q.cO (qw, t0) = w := Q.an7 hwQ
  have hdown := line Q Rh heQ amY qw t0 (-L / 4) 1 (-(17 * L / 100)) r0
    (interval Q heQ (coord Q heQ hwQ))
    (interval Q heQ ⟨by linarith only [hL], by linarith only [hL]⟩)
    (Or.inl rfl) (by rw [hQw]; exact bNR)
    (by
      change 0 < (1 : ℝ) * cross Q Rh (Q.cO (qw, t0))
      rw [hQw, one_mul]
      exact ajv.2)
    (by rw [amY]; change -L < _; linarith only [hL])
    (by rw [amY]; exact hr0.2) (by
      intro r hr
      rw [uIcc_of_ge (by linarith only [hL, ht0.1] : -L / 4 ≤ t0)] at hr
      rw [hQw, one_mul, abs_of_nonpos (sub_nonpos.mpr hr.2)]
      constructor <;> linarith only [hL, hr.1, hr.2, hr0.1, ht0.2])
  let v := Q.cO (qw, -L / 4)
  have hv := hdown (-L / 4) right_mem_uIcc
  have e6w : -(17 * L / 100) < height Rh v ∧ height Rh v < 23 * L / 25 := by
    have hh := hv.2.2.1
    rw [hQw, one_mul, abs_of_neg (by linarith only [hL, ht0.1] : -L / 4 - t0 < 0)] at hh
    constructor <;> linarith only [hL, (abs_le.mp hh).1, (abs_le.mp hh).2,
      ht0.1, ht0.2, hr0.1, hr0.2]
  have dSB := c6l Q Rh heQ amY qw (-L / 4)
    ⟨by linarith only [hL], by linarith only [hL]⟩ hv.1
    (by apply abs_le.mpr; constructor <;> linarith only [hL, e6w.1, e6w.2])
    (by simpa only [one_mul] using hv.2.2.2)
  have i6P (q : aZ) :
      -(9 * L / 50) < height Rh (Q.cO (q, -L / 4)) ∧
        height Rh (Q.cO (q, -L / 4)) < 93 * L / 100 := by
    have hh := (dSB q).2.1
    constructor <;> linarith only [hL, (abs_le.mp hh).1, (abs_le.mp hh).2,
      e6w.1, e6w.2, bvc.2]
  let m := max (19 * L / 20) r0
  have hm : m < L := max_lt (by linarith only [hL]) hr0.2
  have ekE : 19 * L / 20 ≤ m := le_max_left _ _
  have hmr : r0 ≤ m := le_max_right _ _
  have bog : Q.region (-L) (-L / 2) ⊆ slab Rh (-(24 * L / 25)) m := by
    intro x hx
    let q := (Q.dD x).1
    let s := height Q x
    have hmap : Q.cO (q, s) = x := Q.an7 hx.1
    have w8 := line Q Rh heQ amY q (-L / 4) s 1 (-(19 * L / 20)) (47 * L / 50)
      (interval Q heQ ⟨by linarith only [hL], by linarith only [hL]⟩)
      (interval Q heQ (coord Q heQ hx.1))
      (Or.inl rfl) (dSB q).1 (by simpa only [one_mul] using (dSB q).2.2)
      (by rw [amY]; change -L < _; linarith only [hL])
      (by rw [amY]; change _ < L; linarith only [hL]) (by
        intro r hr
        rw [uIcc_of_ge (by linarith only [hL, hx.2.2] : s ≤ -L / 4)] at hr
        rw [one_mul, abs_of_nonpos (sub_nonpos.mpr hr.2)]
        constructor <;> linarith only [hL, (i6P q).1, (i6P q).2,
          hr.1, hr.2, hx.2.1])
    have hh := w8 s right_mem_uIcc
    rw [hmap] at hh
    exact b8m Rh hh.1
      ⟨by linarith only [hL, hh.2.1.1], by linarith only [ekE, hL, hh.2.1.2]⟩
  have nrg := (Rh.aDr Rh.center).mp Rh.aay
  have hyB : Rh.center ∈ closure (B.region 0 B.epsilon⁻¹) := by
    simpa only [c6m, heB] using hy
  have nnk : Rh.center ∉ B.carrier := by rw [c6m]; exact fun hx => hout (hBU hx)
  have hinter : (Rh.carrier ∩ B.carrier).Nonempty := by
    obtain ⟨x, b3W, hxB⟩ := mem_closure_iff.mp hyB Rh.carrier Rh.rO nrg.1
    exact ⟨x, b3W, hxB.1⟩
  have hratio := (jg Rh B (small Rh amY hes) (small B heB hes) hinter).2
  have nnl : B.scale ≤ (1001 / 1000 : ℝ) * Rh.scale := by
    apply (div_le_iff₀ Rh.iO).mp
    linarith only [hL, (abs_lt.mp hratio).2]
  have csM : (999 : ℝ) / 1000 ≤ Real.sqrt (1 - H.epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [aZV])
  have cZW : Real.sqrt (1 + H.epsilon) ≤ (1001 : ℝ) / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [aZV]⟩
  have hcoef : B.scale * Real.sqrt (1 + H.epsilon) ≤
      (101 / 100 : ℝ) * (Rh.scale * Real.sqrt (1 - H.epsilon)) := by
    calc
      _ ≤ ((1001 / 1000 : ℝ) * Rh.scale) * (1001 / 1000) :=
        mul_le_mul nnl cZW (Real.sqrt_nonneg _)
          (mul_nonneg (by norm_num) Rh.iO.le)
      _ ≤ _ := by nlinarith only [hL, mul_le_mul_of_nonneg_left csM Rh.iO.le, Rh.iO]
  have hlast (x : M) (hx : x ∈ B.region (3 * L / 4) L) :
      x ∈ Rh.carrier ∧ |height Rh x| < 27 * L / 100 := by
    let T := L - height B x + B0
    have hT : 0 < T := by dsimp only [T]; linarith only [hB0, hx.2.2]
    have dlR : (101 / 100 : ℝ) * T < 27 * L / 100 := by
      dsimp only [T]
      linarith only [hL, hx.2.1, bvc.1]
    have hu := B.dRq hx.1 hyB nnk
    have hu' : g.edist x Rh.center ≤
        ENNReal.ofReal (B.scale * Real.sqrt (1 + H.epsilon) * T) := by
      simpa only [heB, L, T, height, B0] using hu
    have hd := Rh.ctK x Rh.center
    have hdc : Rh.aDE Rh.center = L := by
      simp only [d9.aDE, if_pos nrg.1, nrg.2,
        abs_zero, sub_zero, amY, L]
    rw [amY, hdc] at hd
    have hr := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg B.iO.le (Real.sqrt_nonneg _)) hT.le)).mp (hd.trans hu')
    have hmul := mul_le_mul_of_nonneg_right hcoef hT.le
    have hc : 0 < Rh.scale * Real.sqrt (1 - H.epsilon) :=
      mul_pos Rh.iO (by linarith only [csM])
    have hb : |Rh.aDE x - L| ≤ (101 / 100 : ℝ) * T := by
      apply (mul_le_mul_iff_left₀ hc).mp
      nlinarith only [hr, hmul]
    have b3W : x ∈ Rh.carrier := by
      by_contra atQ
      simp only [d9.aDE, if_neg atQ, zero_sub, abs_neg,
        abs_of_pos hL] at hb
      linarith only [hb, dlR, hL]
    refine ⟨b3W, ?_⟩
    have hh : Rh.aDE x - L = -|height Rh x| := by
      simp only [d9.aDE, if_pos b3W, amY]
      change L - |height Rh x| - L = _
      ring
    rw [hh, abs_neg, abs_abs] at hb
    exact hb.trans_lt dlR
  have kws : Rh.region (-L) (-L / 2) ⊆ K := by
    intro x hx
    have hh := hJ.2 (Rh.dD x).1 (height Rh x) hx.2.1
      (by linarith only [hL, hx.2.2])
    rw [Rh.an7 hx.1] at hh
    rw [hcover] at hh
    rcases hh.1 with (hxK | hxN) | hxB
    · exact hxK
    · have hb := hh.2
      simp only [F, if_pos hxN.1] at hb
      linarith only [hL, hb, hxN.2.2]
    · have hb := (hlast x hxB).2
      linarith only [hL, (abs_lt.mp hb).1, hx.2.2]
  have ana : (U ∪ Rh.carrier) ∪ Q.carrier =
      (K ∪ slab Rh (-(24 * L / 25)) m) ∪ slab Q (-L / 2) (19 * L / 20) := by
    apply Subset.antisymm
    · intro x hx
      rcases hx with (hxU | b3W) | hxQ
      · rw [hcover] at hxU
        rcases hxU with (hxK | hxN) | hxB
        · exact Or.inl (Or.inl hxK)
        · exact Or.inr (cIU hxN)
        · have hh := hlast x hxB
          exact Or.inl (Or.inr (b8m Rh hh.1
            ⟨by linarith only [hL, (abs_lt.mp hh.2).1],
              by linarith only [ekE, hL, (abs_lt.mp hh.2).2]⟩))
      · by_cases nW : height Rh x < -L / 2
        · exact Or.inl (Or.inl (kws ⟨b3W, (coord Rh amY b3W).1, nW⟩))
        · by_cases tW : height Rh x ≤ r0
          · exact Or.inl (Or.inr (b8m Rh b3W
              ⟨by linarith only [hL, le_of_not_gt nW], tW.trans hmr⟩))
          · exact Or.inr (aja x b3W (le_of_not_ge tW))
      · by_cases nW : height Q x < -L / 2
        · exact Or.inl (Or.inr (bog ⟨hxQ, (coord Q heQ hxQ).1, nW⟩))
        · by_cases tW : height Q x ≤ L / 2
          · exact Or.inr (b8m Q hxQ
              ⟨le_of_not_gt nW, by linarith only [tW, hL]⟩)
          · exact Or.inl (Or.inl (a3W ⟨hxQ, lt_of_not_ge tW, (coord Q heQ hxQ).2⟩))
    · intro x hx
      rcases hx with (hxK | b3W) | hxQ
      · exact Or.inl (Or.inl (hKsub hxK))
      · exact Or.inl (Or.inr (d05 Rh amY (by linarith only [hL]) hm b3W))
      · exact Or.inr (d05 Q heQ (by linarith only [hL]) (by linarith only [hL]) hxQ)
  rcases hRh with hRh | hRh
  · refine ⟨P, Q, lo, -(24 * L / 25), m, hP, hQP, heQ, bTi,
      hlo, c6n, by linarith only [hL], by linarith only [ekE, hL], hm, ?_⟩
    simpa only [hRh] using ana
  · have abC : slab Rh (-(24 * L / 25)) m = slab R (-m) (24 * L / 25) := by
      rw [hRh]
      apply Subset.antisymm
      · rintro x ⟨⟨q, s⟩, hs, rfl⟩
        exact ⟨(q, -s), ⟨mem_univ _, by linarith only [hL, hs.2.2],
          by linarith only [hL, hs.2.1]⟩, rfl⟩
      · rintro x ⟨⟨q, s⟩, hs, rfl⟩
        refine ⟨(q, -s), ⟨mem_univ _, by linarith only [hL, hs.2.2],
          by linarith only [hL, hs.2.1]⟩, ?_⟩
        change R.cO (q, - -s) = R.cO (q, s)
        rw [neg_neg]
    refine ⟨P, Q, lo, -m, 24 * L / 25, hP, hQP, heQ, bTi,
      hlo, c6n, by linarith only [hm], by linarith only [ekE, hL],
      by linarith only [hL], ?_⟩
    rw [abC, gfR] at ana
    exact ana
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.rO0 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qc (Qb ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (C : nJ g) (D : aaz g C.epsilon) {a : ℤ},
      C.epsilon ≤ oB →
      a ∈ D.shape.active →
      (∀ i ∈ D.shape.active, a ≤ i) →
      D.b9 a = C.j9 →
      (∀ i ∈ D.shape.active, (D.b9 i).IsSeparating) →
      (∀ i ∈ D.shape.active, a < i → (D.b9 i).center ∉ C.carrier) →
      ∃ K : aKh g,
        K.cap = C ∧ K.iG.epsilon = C.epsilon ∧ HEq K.iG.chain D ∧
        K.iG.carrier = (⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∧
        K.carrier = C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier) := by
  classical
  obtain ⟨oB, hpos, hcap, ajU⟩ :=
    aaz.oQ3.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g C D a he ha fO hstart hsep hout
  obtain ⟨T, ac7p, ac7q, f7x⟩ :=
    ajU D (∅ : Set M) he hsep (empty_subset _)
  have hinter : C.carrier ∩ T.carrier = C.j9.carrier := by
    rw [f7x]
    exact C.i5i D ha fO hstart hout
  obtain ⟨side, ⟨aJb⟩⟩ := C.ac7r T hinter
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  have himage : T.cylinder.coordinate '' (univ ×ˢ Ioo (0 : ℝ) 1) = T.carrier := by
    apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      have hm := (T.cylinder.homeomorph (z.1, ⟨z.2, hz.2⟩)).property
      rwa [T.cylinder.aLn] at hm
    · intro x hx
      exact ⟨T.cylinder.inverse x, T.cylinder.auh x hx,
        T.cylinder.z7 hx⟩
  have hdomain : IsConnected ((univ : Set aZ) ×ˢ Ioo (0 : ℝ) 1) :=
    isConnected_univ.prod (isConnected_Ioo (by norm_num))
  have gfM : IsConnected T.carrier := by
    rw [← himage]
    exact hdomain.image T.cylinder.coordinate T.cylinder.av5.continuousOn
  have nZ : (C.carrier ∩ T.carrier).Nonempty := by
    rw [hinter]
    exact ⟨C.j9.center,
      C.j9.abQ C.j9.aay⟩
  let K : aKh g :=
    { carrier := C.carrier ∪ T.carrier
      cap := C
      iG := T
      dbn := subset_union_left
      iG_subset := subset_union_right
      aCZ_union := rfl
      connected := IsConnected.union nZ C.ekD gfM
      aJb_side := side
      aJb := aJb }
  exact ⟨K, rfl, ac7p, ac7q, f7x,
    congrArg (fun U : Set M => C.carrier ∪ U) f7x⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem ac6V :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon = N.epsilon →
        P.center ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) →
        P.center ∉ N.carrier →
          ∃ Q : d9 g, (Q = P ∨ Q = P.reversed) ∧
            N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ Q.carrier ∧
            Q.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆
              N.region (-(0.2 : ℝ) * N.epsilon⁻¹) ((0.6 : ℝ) * N.epsilon⁻¹) ∧
            (Q.IsSeparating ↔ N.IsSeparating) ∧
            (Q.bAz ↔ N.bAz) := by
  obtain ⟨ε₁, hε₁, cQ, bOQ⟩ := whz.{u}
  obtain ⟨ε₂, hε₂, _, aor⟩ :=
    gDq.{u}
  obtain ⟨ε₃, hε₃, _, hagree⟩ := nmZ.{u}
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃),
    ((min_le_left _ _).trans cQ).trans (by norm_num), ?_⟩
  intro M _ _ _ _ _ _ _ g N P hε heq hx hout
  have cW : P.center ∈ frontier N.carrier := by
    rw [N.rO.frontier_eq]
    exact ⟨closure_mono (N.bW9 _ _) hx, hout⟩
  obtain ⟨σ, hσ, abH⟩ := bOQ N P (hε.trans (min_le_left _ _)) heq
    P.center cW hx P.aay
  have mo := aor N P (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    heq ⟨P.center, hx, P.aay⟩
  have loW : ∃ Q : d9 g, (Q = P ∨ Q = P.reversed) ∧
      Q.carrier = P.carrier ∧ Q.epsilon = N.epsilon ∧
      Q.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆
        N.region (-(0.2 : ℝ) * N.epsilon⁻¹) ((0.6 : ℝ) * N.epsilon⁻¹) := by
    rcases hσ with rfl | rfl
    · refine ⟨P, Or.inl rfl, rfl, heq, ?_⟩
      intro y hy
      apply abH
      simpa only [region, mem_ofPred_eq, one_mul] using hy
    · refine ⟨P.reversed, Or.inr rfl, rfl, heq, ?_⟩
      intro y hy
      apply abH
      simpa only [region, mem_ofPred_eq, bkQ,
        bL8, neg_one_mul] using hy
  obtain ⟨Q, hQ, o7, hQε, rOR⟩ := loW
  have hR : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have ha : -(0.75 : ℝ) * N.epsilon⁻¹ ∈ Ioo (-Q.epsilon⁻¹) Q.epsilon⁻¹ := by
    rw [hQε]
    constructor <;> linarith
  have sO (q : aZ) :
      Q.cO (q, -(0.75 : ℝ) * N.epsilon⁻¹) ∈ N.carrier := by
    apply (rOR ?_).1
    refine ⟨Q.acj ⟨mem_univ _, ha⟩, ?_⟩
    rw [Q.aib ⟨mem_univ _, ha⟩]
    constructor <;> linarith
  have hNε := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsep := hagree N Q hNε (hQε.trans_le hNε) ha sO
  refine ⟨Q, hQ, ?_, rOR, hsep⟩
  rw [o7]
  exact subset_closure.trans mo
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
noncomputable local instance returningArcExclusionDecidableEq : DecidableEq P2 :=
  fun _ _ => Classical.propDecidable _
theorem oG.aaGz
    {X α : Type*} [MetricSpace X]
    {e : α → Qg X V3} {R : Set X}
    (hR : Qj R) (he : j3 e R)
    (J K : SimplicialComplex ℝ P2) (hJ : J.faces.Finite) (hK : K.faces.Finite)
    {q rim : Set P2} (bmC : c8 P2 J.space q)
    {f g : P2 → X}
    (hf : e5 e f J.space) (hg : e5 e g K.space)
    (hfi : InjOn f J.space) (hgi : InjOn g K.space)
    (hfR : MapsTo f J.space R) (hgR : MapsTo g K.space R)
    (aBq : ∀ x ∈ J.space,f x ∈ frontier R ↔ x ∈ q)
    (aQQ : ∀ x ∈ K.space,g x ∈ frontier R ↔ x ∈ rim)
    (cVm : ¬∃ F : C(J.space,frontier R),∀ x : q,
      (F ⟨x,bmC.1 x.property⟩ : X) = f x)
    (fq : ∀ x ∈ J.space,f x ∈ g '' K.space → f x ∈ frontier R →
      ∃ B : aes e (f '' J.space) (g '' K.space) (f x) true,
        (∀ z ∈ B.coordinates.source,B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source,B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ J.space,f x ∈ g '' K.space → f x ∈ interior R →
      Nonempty (aes e (f '' J.space) (g '' K.space) (f x) false))
    (ai4 : ∀ k : P2 → X,
      e5 e k J.space → IsEmbedding (fun x : J.space => k x) →
      MapsTo k J.space R → (∀ x ∈ J.space,k x ∈ frontier R ↔ x ∈ q) →
      (¬∃ F : C(J.space,frontier R),∀ x : q,
        (F ⟨x,bmC.1 x.property⟩ : X) = k x) →
      (∀ x ∈ J.space,k x ∈ g '' K.space → k x ∈ frontier R →
        ∃ B : aes e (k '' J.space) (g '' K.space) (k x) true,
          (∀ z ∈ B.coordinates.source,B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
          ∀ z ∈ B.coordinates.source,B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0) →
      (∀ x ∈ J.space,k x ∈ g '' K.space → k x ∈ interior R →
        Nonempty (aes e (k '' J.space) (g '' K.space) (k x) false)) →
      Nat.card (ConnectedComponents (J.space ∩ f ⁻¹' (g '' K.space) : Set P2)) ≤
        Nat.card (ConnectedComponents (J.space ∩ k ⁻¹' (g '' K.space) : Set P2)))
    (C : aIt J.space K.space f g rim)
    (M : aIt K.space J.space g f q)
    (awT : ∀ j,c8 ℝ (M.pieces j) (M.pieces j ∩ q))
    {S : Set X} (s : oG e S)
    (hgs : g '' K.space = S ∩ R)
    (mD : ∀ x ∈ S ∩ frontier R, ∃ H : Qg X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i,(e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source,y ∈ frontier R ↔ H y 0 = 0) :
    ¬∃ i,∃ D U : Set P2,
      c8 P2 D (U ∪ C.pieces i) ∧
      c8 ℝ U (U ∩ C.pieces i) ∧
      D ⊆ K.space ∧ D ∩ rim = U := by
  classical
  rintro ⟨i,D,U,hD,hU,hDK,dtB⟩
  have apy : ∀ x ∈ J.space,∀ y ∈ K.space,f x = g y → (x ∈ q ↔ y ∈ rim) := by
    intro x hx y hy hxy
    rw [←aBq x hx,←aQQ y hy,hxy]
  have aaGA := C.qSf M hfi hgi apy awT
  obtain ⟨j,A,V,T,hA,hV,hAK,eAw,kS,hT,hcover,agh⟩ :=
    s.aaGB he K hK g hg hgi hgs aQQ
      mD C aaGA i hD hU hDK dtB
  exact aaFs hR he J K hJ hK
    bmC hf hg hfi hgi hfR hgR aBq aQQ cVm fq hinterior
    ai4 C M awT j hA hV hAK eAw kS hT hcover.symm.subset agh
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
theorem ab3O
    (c : C(Ann, unitInterval × C0)) (hc : IsCoveringMap c) :
    Function.Surjective c := by
  let : Fact (0 < (4 * (8 : ℝ))) := ⟨by norm_num⟩
  let : CompactSpace Ann := dO.axd.compactSpace
  have hrange : (range c).Nonempty :=
    ⟨c ⟨(0, 0), by norm_num [m9]⟩, ⟨⟨(0, 0), by norm_num [m9]⟩, rfl⟩⟩
  exact range_eq_univ.mp (IsClopen.eq_univ
    ⟨(isCompact_range c.continuous).isClosed, hc.isOpenMap.isOpen_range⟩ hrange)
theorem ab3P
    (phi : C(H0, H0)) {R : Set X0}
    (j : ℝ × ℝ → X0) (hj : j '' Ann ⊆ frontier R)
    (c : C(Ann, unitInterval × C0)) (hc : IsCoveringMap c)
    (aeY awi : ℝ) (theta : C0)
    (hvalue : ∀ z : Ann, q5 phi (j z) =
      bw4 aeY awi theta (c z)) :
    ∀ xi : C0, (frontier R ∩ aau phi ⁻¹' {xi}).Nonempty := by
  intro xi
  obtain ⟨z, hz⟩ := ab3O c hc (0, xi)
  refine ⟨j z, hj ⟨z, z.property, rfl⟩, ?_⟩
  change aau phi (j z) = xi
  rw [bBy, hvalue, hz,
    c52]
end PoincareMT.aY
end
